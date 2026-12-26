// Exact search for a contradiction that needs no LP solve: crossed column bounds, empty rows, one row against the
// column bounds, two parallel rows. O(nnz + m log m).
#pragma once
#include "witness.hpp"

namespace excert {
struct Finding {
    const char* kind;
    u32 col = NOID;                              // crossed column bounds
    std::vector<std::pair<u32, mpq_class>> ray{};  // row multipliers: y > 0 pays the lower side, y < 0 the upper side
    mpq_class value{};                           // exact Farkas value, positive
    mpq_class eps{};                             // value / norm1(ray): least widening of the rows that removes this contradiction
};
struct ScanStats {
    u64 suspicious = 0, groups = 0, grouped_rows = 0, split = 0;
};

inline std::vector<Finding> scan(const Model& M, ScanStats& st, size_t keep = 1000) {
    const Literals& L = M.lit;
    const u32 m = M.m(), n = M.n();
    std::vector<Finding> out;
    auto note = [&](Finding f) {
        if (f.col == NOID) {
            mpq_class s;
            for (auto& [i, v] : f.ray) s += abs(v);
            f.eps = f.value / s;
        }
        out.push_back(std::move(f));
        if (out.size() > 4 * keep) {
            std::stable_sort(out.begin(), out.end(), [](auto& a, auto& b) { return (a.col != NOID) > (b.col != NOID) || (a.col == NOID && b.col == NOID && a.eps > b.eps); });
            out.resize(keep);
        }
    };
    for (u32 j = 0; j < n; j++)
        if (M.cl[j] != NOID && M.cu[j] != NOID && M.cl[j] != M.cu[j] && L.value[M.cl[j]] > L.value[M.cu[j]]) {
            Finding f{"column_bounds"};
            f.col = j, f.value = L.value[M.cl[j]] - L.value[M.cu[j]];
            note(f);
        }
    // one pass: activity range of every row and a key that parallel rows share
    std::vector<double> lo(m, 0), hi(m, 0), w(m, 0);
    std::vector<uint8_t> inf(m, 0);  // 1: least activity is -inf, 2: greatest is +inf, 4: residue 0 occurs
    std::vector<u64> key(m, 0), linv(L.size(), 0);
    std::vector<Id> lead(m, NOID);
    std::vector<u32> deg(m, 0);
    for (u32 j = 0; j < n; j++) {
        const Id l = M.cl[j], u = M.cu[j];
        const double dl = l == NOID ? -DINF : L.near[l], du = u == NOID ? DINF : L.near[u];
        const u64 wj = red61(splitmix(u64(j) + 0x51ed270b));
        for (u64 p = M.A.start[j]; p < M.A.start[j + 1]; p++) {
            const u32 i = M.A.idx[p];
            const Id a = M.A.val[p];
            const double v = L.near[a];
            const Id bl = v > 0 ? l : u, bh = v > 0 ? u : l;
            const double xl = v > 0 ? dl : du, xh = v > 0 ? du : dl;
            if (bl == NOID) inf[i] |= 1; else lo[i] += v * xl, w[i] += std::fabs(v * xl);
            if (bh == NOID) inf[i] |= 2; else hi[i] += v * xh, w[i] += std::fabs(v * xh);
            if (lead[i] == NOID) {
                lead[i] = a;
                if (!linv[a]) linv[a] = inv61(L.res[a]);
            }
            if (!L.res[a]) inf[i] |= 4;
            key[i] = add61(key[i], mul61(wj, mul61(L.res[a], linv[lead[i]])));
            deg[i]++;
        }
    }
    // rows whose range may miss their sides are computed exactly
    std::vector<u32> sus;
    auto far = [&](double gap, double err) { return gap < -err || (err == 0 && gap <= 0); };  // certainly no contradiction
    for (u32 i = 0; i < m; i++) {
        if (!deg[i]) {
            Finding f{"empty_row"};
            if (M.rl[i] != NOID && sgn(L.value[M.rl[i]]) > 0) f.value = L.value[M.rl[i]], f.ray = {{i, 1}}, note(f);
            else if (M.ru[i] != NOID && sgn(L.value[M.ru[i]]) < 0) f.value = -L.value[M.ru[i]], f.ray = {{i, -1}}, note(f);
            continue;
        }
        double e = w[i] * ULP * (deg[i] + 8);
        bool a = M.rl[i] != NOID && !(inf[i] & 2) && !far(L.near[M.rl[i]] - hi[i], e + (e > 0) * std::fabs(L.near[M.rl[i]]) * ULP);
        bool b = M.ru[i] != NOID && !(inf[i] & 1) && !far(lo[i] - L.near[M.ru[i]], e + (e > 0) * std::fabs(L.near[M.ru[i]]) * ULP);
        if (a || b) sus.push_back(i);
    }
    st.suspicious = sus.size();
    std::vector<double>().swap(lo), std::vector<double>().swap(hi), std::vector<double>().swap(w);
    for (size_t b = 0; b < sus.size(); b += 1 << 20) {
        size_t e = std::min(sus.size(), b + (1 << 20));
        std::vector<Acc> al(e - b), ah(e - b);
        std::vector<u32> at(m, NOID);
        for (size_t k = b; k < e; k++) at[sus[k]] = u32(k - b);
        for (u32 j = 0; j < n; j++)
            for (u64 p = M.A.start[j]; p < M.A.start[j + 1]; p++) {
                u32 k = at[M.A.idx[p]];
                if (k == NOID) continue;
                Id a = M.A.val[p];
                bool pos = L.near[a] > 0;
                Id x = pos ? M.cl[j] : M.cu[j], y = pos ? M.cu[j] : M.cl[j];
                if (x != NOID) al[k].add(L.parts[a], L.parts[x]);
                if (y != NOID) ah[k].add(L.parts[a], L.parts[y]);
            }
        mpq_class v;
        for (size_t k = b; k < e; k++) {
            u32 i = sus[k];
            Finding f{"one_row"};
            ah[k - b].get(v);
            if (M.rl[i] != NOID && !(inf[i] & 2) && L.value[M.rl[i]] > v) { f.value = L.value[M.rl[i]] - v, f.ray = {{i, 1}}, note(f); continue; }
            al[k - b].get(v);
            if (M.ru[i] != NOID && !(inf[i] & 1) && L.value[M.ru[i]] < v) f.value = v - L.value[M.ru[i]], f.ray = {{i, -1}}, note(f);
        }
    }
    // rows with equal keys
    std::vector<std::pair<u64, u32>> ord;
    ord.reserve(m);
    for (u32 i = 0; i < m; i++) if (deg[i]) ord.push_back({inf[i] & 4 ? 0 : key[i], i});
    std::vector<u64>().swap(key);
    std::sort(ord.begin(), ord.end());
    std::vector<u32> at(m, NOID), grp;  // rows that share a key, compact numbering
    std::vector<size_t> gs{0};
    for (size_t b = 0, e; b < ord.size(); b = e) {
        for (e = b + 1; e < ord.size() && ord[e].first == ord[b].first; e++) {}
        if (e - b < 2) continue;
        for (size_t k = b; k < e; k++) at[ord[k].second] = u32(grp.size()), grp.push_back(ord[k].second);
        gs.push_back(grp.size());
    }
    std::vector<std::pair<u64, u32>>().swap(ord);
    std::vector<u64> rs(grp.size() + 1, 0);
    for (size_t k = 0; k < grp.size(); k++) rs[k + 1] = rs[k] + deg[grp[k]];
    std::vector<u32> ci(rs.back());
    std::vector<Id> cv(rs.back());
    {
        std::vector<u64> pos(rs.begin(), rs.end() - 1);
        for (u32 j = 0; j < n; j++)
            for (u64 p = M.A.start[j]; p < M.A.start[j + 1]; p++) {
                u32 k = at[M.A.idx[p]];
                if (k != NOID) ci[pos[k]] = j, cv[pos[k]++] = M.A.val[p];
            }
    }
    struct Member { u32 row; mpq_class k; };  // row = k * representative
    for (size_t g = 0; g + 1 < gs.size(); g++) {
        std::vector<std::pair<u32, std::vector<Member>>> cls;  // hash collisions split a group
        for (size_t r = gs[g]; r < gs[g + 1]; r++) {
            bool hit = false;
            for (auto& [rep, mem] : cls) {
                u64 len = rs[r + 1] - rs[r];
                if (len != rs[rep + 1] - rs[rep] || !std::equal(ci.begin() + rs[r], ci.begin() + rs[r + 1], ci.begin() + rs[rep])) continue;
                mpq_class k = L.value[cv[rs[r]]] / L.value[cv[rs[rep]]];
                bool same = true;
                Id la = NOID, lb = NOID;
                for (u64 t = 0; same && t < len; t++) {
                    Id a = cv[rs[r] + t], b = cv[rs[rep] + t];
                    if ((a == la && b == lb) || (a == b && k == 1)) continue;
                    same = L.value[a] == k * L.value[b];
                    la = a, lb = b;
                }
                if (!same) continue;
                mem.push_back({grp[r], k});
                hit = true;
                break;
            }
            if (!hit) cls.push_back({u32(r), {{grp[r], mpq_class(1)}}});
        }
        st.split += cls.size() - 1;
        for (auto& [rep, mem] : cls) {
            if (mem.size() < 2) continue;
            st.groups++, st.grouped_rows += mem.size();
            struct Bnd { mpq_class v, w; u32 row; mpq_class k; };  // side in units of the representative, and its shift per unit of widening
            std::vector<Bnd> L1, U1;
            for (auto& q : mem) {
                Id a = q.k > 0 ? M.rl[q.row] : M.ru[q.row], b = q.k > 0 ? M.ru[q.row] : M.rl[q.row];
                mpq_class s = 1 / abs(q.k);
                if (a != NOID) L1.push_back({L.value[a] / q.k, s, q.row, q.k});
                if (b != NOID) U1.push_back({L.value[b] / q.k, s, q.row, q.k});
            }
            if (L1.empty() || U1.empty()) continue;
            auto less = [](const Bnd& x, const Bnd& y) { return x.v < y.v; };
            auto bl = std::max_element(L1.begin(), L1.end(), less), bu = std::min_element(U1.begin(), U1.end(), less);
            if (bl->v <= bu->v) continue;
            const Bnd *pl = &*bl, *pu = &*bu;
            if (L1.size() * U1.size() <= 4000000) {  // the pair that needs the largest widening
                mpq_class best = -1;
                for (auto& x : L1)
                    for (auto& y : U1) {
                        if (x.v <= y.v || x.row == y.row) continue;
                        mpq_class e = (x.v - y.v) / (x.w + y.w);
                        if (e > best) best = e, pl = &x, pu = &y;
                    }
            }
            Finding f{"parallel_rows"};
            mpq_class scale = abs(pl->k);
            f.value = (pl->v - pu->v) * scale;
            f.ray = {{pl->row, scale / pl->k}, {pu->row, -scale / pu->k}};
            note(f);
        }
    }
    std::stable_sort(out.begin(), out.end(), [](auto& a, auto& b) { return (a.col != NOID) > (b.col != NOID) || (a.col == NOID && b.col == NOID && a.eps > b.eps); });
    return out;
}
}  // namespace excert
