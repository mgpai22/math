#!/usr/bin/env python3
"""Checks a certificate in modules (excert_shard.py) with many processes at the same time.

usage: check_shards.py DIR --lean-bin DIR [--jobs N] [--steps lean,leanchecker,leanexport,statement,nanoda,con-leche] [--kernel-jobs N] [--keep] [--free GiB]

  lean          `lean -j1 -DwarningAsError=true` for every module, in the order of the imports. Cert must name only the three standard axioms
  leanchecker   replays every compiled module in the kernel, each one on top of its imports. All modules are replayed, so no part is taken on trust
  leanexport    writes the final theorems and everything that they need into one file
  statement     excert/verify/statement_check.py on this file and on the text of all modules
  nanoda        a checker written in Rust, on the same file
  con-leche     `con-leche --verified`, a checker with a soundness proof of its own, on the same file

It writes DIR/check.json: exit code, seconds and peak memory of every process. A step without `lean` before it uses the compiled modules on
disk, and only if the text did not change since then. Exit code 0 only if every step passed. verify_shards.py compares the numbers with the MPS text, this program does not. No new process starts while less than
--free GiB of memory are available."""
import argparse, glob, hashlib, json, os, re, subprocess, sys, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def imports(path):
    """the imports of a module, from its text"""
    out = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            if line.startswith("import "): out.append(line.split()[1])
            elif out and line.strip(): break
    return [m for m in out if m != "Init"]


def available():
    with open("/proc/meminfo") as f: return next(int(l.split()[1]) for l in f if l.startswith("MemAvailable")) / 2**20


def own(pid):
    """memory of a process that it shares with no other one, in kB. The compiled modules are files that all processes share"""
    try:
        with open(f"/proc/{pid}/status") as f: return next((int(l.split()[1]) for l in f if l.startswith("RssAnon")), 0)
    except OSError: return 0


class Pool:
    """runs commands when the ones before them are done"""

    def __init__(self, jobs, free, env, cwd): self.jobs, self.free, self.env, self.cwd, self.top = jobs, free, env, cwd, 0

    def run(self, tasks, show):
        """tasks: name -> (command, names that come first). Returns name -> result. Stops to start new ones after a failure"""
        done, todo, live, bad, last = {}, dict(tasks), {}, False, 0.0
        while live or (todo and not bad):
            for name in list(todo):
                if bad or len(live) >= self.jobs or live and available() < self.free: break
                command, before = todo[name]
                if all(b in done for b in before if b in tasks):
                    out = open(os.path.join(self.cwd, name + ".log"), "w+b"); live[name] = [subprocess.Popen(command, cwd=self.cwd, env=self.env, stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT), time.time(), out, 0]; del todo[name]
            time.sleep(0.02)
            if time.time() - last > 0.5:
                last = time.time(); now = 0
                for v in live.values(): q = own(v[0].pid); v[3] = max(v[3], q); now += q
                self.top = max(self.top, now)
            for name, (p, start, out, most) in list(live.items()):
                pid, status, use = os.wait4(p.pid, os.WNOHANG)
                if not pid: continue
                p.returncode = os.waitstatus_to_exitcode(status); out.seek(0); text = out.read().decode("utf-8", "replace"); out.close(); os.unlink(out.name); del live[name]
                r = done[name] = dict(exit=p.returncode, seconds=round(time.time() - start, 2), cpu=round(use.ru_utime + use.ru_stime, 2), peak_rss_mib=use.ru_maxrss >> 10, own_mib=most >> 10, output=text[:4000]); show(name, r, len(done), len(tasks)); bad = bad or p.returncode != 0
        return done


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(1 << 22): h.update(b)
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); ap.add_argument("dir"); ap.add_argument("--jobs", type=int, default=os.cpu_count()); ap.add_argument("--kernel-jobs", type=int); ap.add_argument("--free", type=float, default=4)
    ap.add_argument("--steps", default="lean,leanchecker,leanexport,statement,nanoda,con-leche"); ap.add_argument("--lean-bin", required=True, help="directory containing the Lean 4.36.0 executables"); ap.add_argument("--keep", action="store_true", help="keep the export and the text of all modules")
    a = ap.parse_args(); d, tools = os.path.abspath(a.dir), os.path.abspath(a.lean_bin); lean = lambda n: os.path.join(tools, n); env = dict(os.environ, LEAN_PATH=d, PATH=tools + ":" + os.environ["PATH"])
    names = sorted(os.path.basename(f)[:-5] for f in glob.glob(os.path.join(d, "*.lean"))); need = {n: imports(os.path.join(d, n + ".lean")) for n in names}; report = os.path.join(d, "check.json"); r = {}; good = True
    if os.path.exists(report): r = json.load(open(report))
    missing = {m for v in need.values() for m in v} - set(names)
    if missing or "Cert" not in need: print("missing modules:", missing or "Cert"); return 1
    other = {os.path.basename(f)[:-6] for f in glob.glob(os.path.join(d, "*.olean"))} - set(names)
    if other: print("compiled modules without a text:", sorted(other)[:5]); return 1
    sources = {n: sha256(os.path.join(d, n + ".lean")) for n in names}
    if a.steps.split(",")[0] != "lean" and r.get("sources") != sources: print("the modules changed after the step `lean`, or it did not run"); return 1

    def show(name, q, k, n):
        if q["exit"] or time.time() - show.last > 5 or k == n: show.last = time.time(); print(f"  {k}/{n} {name}: exit {q['exit']}, {q['seconds']} s, peak {q['peak_rss_mib']} MiB, own {q['own_mib']} MiB" + ("\n" + q["output"][:3000] if q["exit"] else ""), flush=True)
    show.last = 0

    def step(name, tasks, jobs=a.jobs):
        pool, t = Pool(jobs, a.free, env, d), time.time(); q = pool.run(tasks, show); ok = len(q) == len(tasks) and not any(v["exit"] for v in q.values()); slow = max(q, key=lambda n: q[n]["seconds"])
        r[name] = dict(ok=ok, seconds=round(time.time() - t, 1), cpu_seconds=round(sum(v["cpu"] for v in q.values()), 1), jobs=jobs, processes=len(tasks), longest=[slow, q[slow]["seconds"]], peak_rss_mib=max(v["peak_rss_mib"] for v in q.values()), peak_own_mib=max(v["own_mib"] for v in q.values()),
                       own_mib_all_processes=pool.top >> 10, modules=q); json.dump(r, open(report, "w"), indent=1)
        print(f"{name:12s} {'ok  ' if ok else 'FAIL'} {r[name]['seconds']} s, {r[name]['cpu_seconds']} s of CPU time, {len(tasks)} processes, at most {jobs} at a time, longest {q[slow]['seconds']} s ({slow}), peak of one process {r[name]['peak_rss_mib']} MiB ({r[name]['peak_own_mib']} MiB of its own), "
              f"own memory of all processes together {pool.top >> 10} MiB", flush=True); return ok
    for s in a.steps.split(","):
        if not good: break
        if s == "lean":
            r = dict(sources=sources); good = step(s, {n: ([lean("lean"), "-j1", "-DwarningAsError=true", "-o", n + ".olean", n + ".lean"], need[n]) for n in names})
            if good:
                out = r[s]["modules"]["Cert"]["output"]; found = dict(re.findall(r"'Cert\.(\S+)' depends on axioms: \[([^\]]*)\]", out)); r["axioms"] = found; asked = re.findall(r"^#print axioms (\S+)", open(os.path.join(d, "Cert.lean")).read(), re.M)
                good = sorted(asked) == sorted(found) and "certified" in found and all({q.strip() for q in v.split(",")} <= AXIOMS for v in found.values()); print(out.strip()); noise = [n for n, q in r[s]["modules"].items() if n != "Cert" and q["output"].strip()]; good = good and not noise
                if noise: print("output of other modules:", noise[:5])
        elif s == "leanchecker": good = step(s, {n: ([lean("leanchecker"), n], []) for n in names})
        elif s == "leanexport":
            theorems = ["Cert." + k for k in r.get("axioms", {"certified": 0})]; good = step(s, {"export": (["sh", "-c", f"exec leanexport Cert -- {' '.join(theorems)} > export.ndjson"], [])}); r["export"] = dict(theorems=theorems, bytes=os.path.getsize(os.path.join(d, "export.ndjson")), sha256=sha256(os.path.join(d, "export.ndjson")))
        elif s == "statement":
            with open(os.path.join(d, "All.txt"), "wb") as f:       # the text of all modules, the libraries first. No program compiles this file
                for n in ["ExcertCore", "ExcertShard"] + [n for n in names if n not in ("ExcertCore", "ExcertShard")]:
                    with open(os.path.join(d, n + ".lean"), "rb") as g: f.write(g.read() + b"\n")
            good = step(s, {"statement": ([sys.executable, os.path.join(ROOT, "excert", "verify", "statement_check.py"), "export.ndjson", "All.txt", "--json", "statement_check.json"], [])}); print("\n".join(l[:300] for l in r[s]["modules"]["statement"]["output"].splitlines()))
        elif s == "nanoda":
            json.dump(dict(export_file_path="export.ndjson", use_stdin=False, permitted_axioms=sorted(AXIOMS), unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True, pp_declars=[], print_success_message=True, num_threads=a.kernel_jobs or a.jobs), open(os.path.join(d, "nanoda.json"), "w"))
            good = step(s, {"nanoda": ([lean("nanoda_bin"), "nanoda.json"], [])}); out = r[s]["modules"]["nanoda"]["output"]; print(out.strip()[:200]); good = good and "with no typechecker errors" in out; os.unlink(os.path.join(d, "nanoda.json"))
        elif s == "con-leche": good = step(s, {"con-leche": ([lean("con-leche"), "--verified", f"--jobs={a.kernel_jobs or a.jobs}", "export.ndjson"], [])}); print(r[s]["modules"]["con-leche"]["output"].strip()[-300:])
        else: print("unknown step", s); return 2
        r["ok"] = good; json.dump(r, open(report, "w"), indent=1)
    if not a.keep:
        for n in ("All.txt",) + (("export.ndjson",) if "con-leche" in a.steps else ()):
            if os.path.exists(os.path.join(d, n)): os.unlink(os.path.join(d, n))
    print("CHECK:", "PASS" if good else "FAIL"); return 0 if good else 1


if __name__ == "__main__": sys.exit(main())
