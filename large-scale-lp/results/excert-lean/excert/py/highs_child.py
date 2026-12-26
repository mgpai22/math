#!/usr/bin/env python3
"""One HiGHS solve in a process of its own. HiGHS can ignore its time limit, so the caller must be able to kill it.
usage: highs_child.py IN.npz OUT.npz      IN: LP arrays, options as JSON, start basis if there is one. OUT: status, x, y, basis

The process starts with exec, not with fork: the caller has threads (BLAS), and a forked copy of a process with threads can stop
in a lock that no thread of the copy will ever release."""
import json, sys
import highspy
import numpy as np


def main(source, target):
    with np.load(source) as z: d = {k: z[k] for k in z.files}
    h, q = highspy.Highs(), highspy.HighsLp()
    q.num_col_, q.num_row_, q.offset_ = len(d["c"]), len(d["rl"]), float(d["off"])
    q.col_cost_, q.col_lower_, q.col_upper_, q.row_lower_, q.row_upper_ = d["c"], d["cl"], d["cu"], d["rl"], d["ru"]
    q.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    q.a_matrix_.start_, q.a_matrix_.index_, q.a_matrix_.value_ = d["start"].astype(np.int32), d["index"].astype(np.int32), d["value"]
    for k, v in json.loads(str(d["options"])).items(): h.setOptionValue(k, v)
    h.passModel(q); del q
    if "cs" in d:
        b, E = highspy.HighsBasis(), [highspy.HighsBasisStatus(k) for k in range(5)]
        b.col_status, b.row_status, b.valid = [E[v] for v in d["cs"]], [E[v] for v in d["rs"]], True; h.setBasis(b)
    h.run(); sol, b = h.getSolution(), h.getBasis()
    r = dict(st=str(h.getModelStatus()).split(".k")[1], x=np.array(sol.col_value), y=np.array(sol.row_dual))
    if b.valid: r.update(cs=np.array([int(v) for v in b.col_status], np.int8), rs=np.array([int(v) for v in b.row_status], np.int8))
    with open(target, "wb") as o: np.savez(o, **r)


if __name__ == "__main__": main(*sys.argv[1:])
