#!/usr/bin/env python3
"""Check the distributed evidence, Lean sources and papers without a GPU or network."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / 'results'


def run(*args, cwd=ROOT, **kwargs):
    return subprocess.run(args, cwd=cwd, check=True, **kwargs)


def evidence():
    run('sha256sum', '--quiet', '-c', 'SHA256SUMS')
    solver = RESULTS / 'mw-pdhg/mw_pdhg'
    for line in (solver / 'FROZEN_SHA256SUMS').read_text().splitlines():
        digest, name = line.split()
        if name != 'mps_to_gpu' and hashlib.sha256((solver / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f'Frozen source mismatch: {name}')
    for item in json.loads((ROOT / 'catalog.json').read_text())['results']:
        result = RESULTS / item['id']
        for field in ('paper', 'source', 'lean', 'figure', 'review_notes', 'audit'):
            if not (result / item[field]).is_file():
                raise SystemExit(f"{item['id']}: missing {item[field]}")
        if 'card' in item and not (result / item['card']).is_file():
            raise SystemExit(f"{item['id']}: missing {item['card']}")
        run(sys.executable, '-B', item['audit'], cwd=result)


def lean():
    version = (ROOT / 'lean-toolchain').read_text().strip().split(':v')[1]
    actual = run('lean', '--version', capture_output=True, text=True).stdout
    if f'version {version},' not in actual:
        raise SystemExit(f'Expected Lean {version}, got {actual}')
    # Resolve elan's proxies before moving to a temporary directory.
    prefix = run('lean', '--print-prefix', capture_output=True, text=True).stdout.strip()
    tools = Path(prefix) / 'bin'
    env = dict(os.environ, PATH=f"{tools}:{os.environ['PATH']}", LEAN=str(tools / 'lean'))
    run('bash', 'lean/verify.sh', cwd=RESULTS / 'mw-pdhg', env=env)
    result = RESULTS / 'excert-lean'
    with tempfile.TemporaryDirectory() as tmp:
        env['LEAN_PATH'] = tmp
        for name in ('LPCore', 'InteriorDualLift', 'GeneralFarkas', 'CertTemplate', 'ExcertCore', 'TimesInfeasible'):
            source = 'excert/lean' if name == 'ExcertCore' else 'lean'
            shutil.copyfile(result / source / f'{name}.lean', Path(tmp) / f'{name}.lean')
            run('lean', '-j1', '-DwarningAsError=true', '-o', f'{name}.olean', f'{name}.lean', cwd=tmp, env=env)
        run('leanchecker', 'TimesInfeasible', cwd=tmp, env=env)


def papers():
    for folder in sorted(RESULTS.glob('*/paper')):
        with tempfile.TemporaryDirectory() as tmp:
            for _ in range(3):
                run('pdflatex', '-halt-on-error', '-interaction=nonstopmode', '-jobname=paper',
                    f'-output-directory={tmp}', 'main.tex', cwd=folder, stdout=subprocess.DEVNULL)
            log = (Path(tmp) / 'paper.log').read_text(errors='replace')
            errors = [line for line in log.splitlines() if 'Overfull' in line or 'Warning:' in line]
            if errors:
                raise SystemExit(f'{folder}: ' + '\n'.join(errors))
            built, supplied = (run('pdftotext', '-layout', path / 'paper.pdf', '-', capture_output=True).stdout
                               for path in (Path(tmp), folder))
            if built != supplied:
                raise SystemExit(f'{folder}: extracted PDF text differs')
            print(f'{folder.parent.name}: PDF text matches')


if __name__ == '__main__':
    checks = {'evidence': evidence, 'lean': lean, 'papers': papers}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('check', choices=['all', *checks])
    mode = parser.parse_args().check
    for name, check in checks.items():
        if mode in ('all', name):
            check()
            print(f'{name}: pass', flush=True)
