// Streaming MPS reader of the lifter. Plain, gzip and bzip2 input (magic bytes, multi-member files), free and fixed format.
// Every number stays an exact decimal. Anything on which readers disagree is rejected unless the dialect decides it.
#pragma once
#include <bzlib.h>
#include <fcntl.h>
#include <unistd.h>
#include <zlib.h>
#include <condition_variable>
#include <map>
#include "decimal.hpp"

namespace excert {
struct Dialect {
    std::map<std::string, std::string> v{{"format", "auto"}, {"negup", "reject"}, {"dup", "reject"}, {"sets", "reject"},
                                         {"nrows", "drop"}, {"intdef", "reject"}, {"inf", "1e20"}};
    void set(const std::string& kv) {
        static const std::map<std::string, std::vector<std::string>> ok{
            {"format", {"auto", "free", "fixed"}}, {"negup", {"reject", "zero", "minf"}}, {"dup", {"reject", "first", "sum"}},
            {"sets", {"reject", "first"}}, {"nrows", {"drop", "reject"}}, {"intdef", {"reject", "one", "inf"}}, {"inf", {"1e20", "never"}}};
        size_t e = kv.find('=');
        auto k = ok.find(kv.substr(0, e));
        if (e == std::string::npos || k == ok.end() || std::find(k->second.begin(), k->second.end(), kv.substr(e + 1)) == k->second.end())
            throw Rejected("unknown dialect option '" + kv + "'");
        v[k->first] = kv.substr(e + 1);
    }
    bool is(const char* k, const char* val) const { return v.at(k) == val; }
    std::string text() const {
        std::string s;
        for (auto& [k, x] : v) s += (s.empty() ? "" : ",") + k + "=" + x;
        return s;
    }
};

struct Sparse {  // compressed by "major" index
    std::vector<u64> start;
    std::vector<u32> idx;
    std::vector<Id> val;
    u32 size() const { return u32(start.size() - 1); }
};
inline Sparse transpose(const Sparse& a, u32 minor) {
    Sparse t;
    t.start.assign(size_t(minor) + 1, 0);
    for (u32 i : a.idx) t.start[i + 1]++;
    for (u32 i = 0; i < minor; i++) t.start[i + 1] += t.start[i];
    t.idx.resize(a.idx.size());
    t.val.resize(a.idx.size());
    std::vector<u64> at(t.start.begin(), t.start.end() - 1);
    for (u32 j = 0; j < a.size(); j++)
        for (u64 p = a.start[j]; p < a.start[j + 1]; p++) {
            u64 q = at[a.idx[p]]++;
            t.idx[q] = j;
            t.val[q] = a.val[p];
        }
    return t;
}

struct Model {  // minimisation; for OBJSENSE MAX the cost and the offset carry the opposite sign
    std::string name;
    Literals lit;
    Names rows, cols;
    Sparse A;  // by column
    std::vector<Id> cost, rl, ru, cl, cu;
    mpq_class offset;
    bool maximise = false;
    std::map<std::string, u64> count;
    std::vector<std::string> notes;
    std::string format;
    u32 m() const { return u32(rl.size()); }
    u32 n() const { return u32(cl.size()); }
};

/// decompressed text in blocks, produced by a second thread
class Source {
    static constexpr size_t BLK = 1 << 22, DEPTH = 6;
    int fd_;
    std::vector<char> in_ = std::vector<char>(1 << 20);
    std::deque<std::vector<char>> q_;
    std::mutex mu_;
    std::condition_variable cv_;
    bool done_ = false, stop_ = false;
    std::string err_;
    std::thread th_;
    size_t fill(size_t have = 0) {
        for (;;) {
            ssize_t k = ::read(fd_, in_.data() + have, in_.size() - have);
            if (k >= 0) return size_t(k);
            if (errno != EINTR) throw Rejected(std::string("read error: ") + strerror(errno));
        }
    }
    bool emit(std::vector<char>& b, size_t len) {
        b.resize(len);
        std::unique_lock<std::mutex> g(mu_);
        cv_.wait(g, [&] { return stop_ || q_.size() < DEPTH; });
        if (stop_) return false;
        q_.push_back(std::move(b));
        cv_.notify_all();
        b = std::vector<char>(BLK);
        return true;
    }
    void run() {
        std::vector<char> out(BLK);
        size_t have = 0;
        while (have < 4) {
            size_t k = fill(have);
            if (!k) break;
            have += k;
        }
        auto* p = reinterpret_cast<unsigned char*>(in_.data());
        if (have >= 2 && p[0] == 0x1f && p[1] == 0x8b) {
            z_stream z{};
            if (inflateInit2(&z, 15 + 16) != Z_OK) throw Rejected("zlib init");
            struct End { z_stream* z; ~End() { inflateEnd(z); } } end{&z};
            z.next_in = p, z.avail_in = have, z.next_out = (Bytef*)out.data(), z.avail_out = BLK;
            bool open = true;
            for (;;) {
                if (!z.avail_in) {
                    z.avail_in = fill(), z.next_in = p;
                    if (!z.avail_in) break;
                }
                if (!open) {  // next member, or zero padding
                    if (*z.next_in == 0) { z.next_in++, z.avail_in--; continue; }
                    if (*z.next_in != 0x1f) throw Rejected("gzip: data after the last member");
                    inflateReset(&z), open = true;
                }
                int r = inflate(&z, Z_NO_FLUSH);
                if (r == Z_STREAM_END) open = false;
                else if (r != Z_OK && r != Z_BUF_ERROR) throw Rejected(std::string("gzip: ") + (z.msg ? z.msg : "damaged data"));
                if (!z.avail_out) {
                    if (!emit(out, BLK)) return;
                    z.next_out = (Bytef*)out.data(), z.avail_out = BLK;
                }
            }
            if (open) throw Rejected("gzip: truncated file");
            emit(out, BLK - z.avail_out);
        } else if (have >= 3 && p[0] == 'B' && p[1] == 'Z' && p[2] == 'h') {
            bz_stream z{};
            if (BZ2_bzDecompressInit(&z, 0, 0) != BZ_OK) throw Rejected("bzip2 init");
            struct End { bz_stream* z; ~End() { BZ2_bzDecompressEnd(z); } } end{&z};
            z.next_in = in_.data(), z.avail_in = have, z.next_out = out.data(), z.avail_out = BLK;
            bool open = true;
            for (;;) {
                if (!z.avail_in) {
                    z.avail_in = fill(), z.next_in = in_.data();
                    if (!z.avail_in) break;
                }
                if (!open) {
                    if (*z.next_in != 'B') throw Rejected("bzip2: data after the last member");
                    char *ni = z.next_in, *no = z.next_out;
                    unsigned ai = z.avail_in, ao = z.avail_out;
                    BZ2_bzDecompressEnd(&z);
                    z = bz_stream{};
                    if (BZ2_bzDecompressInit(&z, 0, 0) != BZ_OK) throw Rejected("bzip2 init");
                    z.next_in = ni, z.avail_in = ai, z.next_out = no, z.avail_out = ao, open = true;
                }
                int r = BZ2_bzDecompress(&z);
                if (r == BZ_STREAM_END) open = false;
                else if (r != BZ_OK) throw Rejected("bzip2: damaged data");
                if (!z.avail_out) {
                    if (!emit(out, BLK)) return;
                    z.next_out = out.data(), z.avail_out = BLK;
                }
            }
            if (open) throw Rejected("bzip2: truncated file");
            emit(out, BLK - z.avail_out);
        } else {
            while (have) {
                out.assign(in_.begin(), in_.begin() + have);
                if (!emit(out, have)) return;
                have = fill();
            }
        }
    }
    std::vector<char> cur_;
    size_t pos_ = 0;
    std::string carry_;
    bool block() {
        std::unique_lock<std::mutex> g(mu_);
        cv_.wait(g, [&] { return done_ || !q_.empty(); });
        if (q_.empty()) {
            if (!err_.empty()) throw Rejected(err_);
            return false;
        }
        cur_ = std::move(q_.front());
        q_.pop_front();
        pos_ = 0;
        cv_.notify_all();
        return true;
    }
public:
    u64 line = 0;
    explicit Source(const std::string& path) {
        fd_ = path == "-" ? dup(0) : ::open(path.c_str(), O_RDONLY);
        if (fd_ < 0) throw Rejected("cannot open " + path + ": " + strerror(errno));
        th_ = std::thread([this] {
            std::string e;
            try { run(); } catch (std::exception& x) { e = x.what(); }
            std::lock_guard<std::mutex> g(mu_);
            err_ = e, done_ = true;
            cv_.notify_all();
        });
    }
    ~Source() {
        { std::lock_guard<std::mutex> g(mu_); stop_ = true; cv_.notify_all(); }
        th_.join();
        ::close(fd_);
    }
    /// the view is valid until the next call
    bool next(sv& s) {
        carry_.clear();
        for (;;) {
            if (pos_ < cur_.size()) {
                const char* b = cur_.data() + pos_;
                if (auto* e = (const char*)memchr(b, '\n', cur_.size() - pos_)) {
                    pos_ = e - cur_.data() + 1;
                    line++;
                    if (carry_.empty()) s = {b, size_t(e - b)};
                    else carry_.append(b, e - b), s = carry_;
                    return true;
                }
                carry_.append(b, cur_.size() - pos_);
                pos_ = cur_.size();
            }
            if (!block()) {
                if (carry_.empty()) return false;
                line++;
                s = carry_;
                return true;
            }
        }
    }
    /// reads to the end, so that checksums and truncation are tested
    void drain() { while (block()) {} }
};

class MpsParser {
    Model& M;
    const Dialect& D;
    Source in;
    bool fixed;
    enum Sec { NONE, NAME, OBJSENSE, OBJNAME, ROWS, COLUMNS, RHS, RANGES, BOUNDS } sec = NONE;
    static constexpr Id UNSET = NOID;
    static constexpr u32 DROP = NOID - 1, OBJ = NOID - 2;
    std::vector<char> type;
    std::vector<Id> rhs, rng;
    std::vector<uint8_t> flag;  // 1 lower set, 2 upper set, 4 integer, 8 some bound record
    std::vector<u32> seen;      // last column with an entry in this row, plus 1
    std::vector<u32> rowof;     // name index -> row number, OBJ or DROP
    std::string objname;
    bool haveobj = false, integer = false, offset_set = false;
    std::string setname[3];
    bool setseen[3] = {false, false, false};
    unsigned done = 0;
    u64 zeros = 0;
    u32 objseen = 0;
    u32 lastcol = 0;

    [[noreturn]] void fail(const std::string& why) { throw Rejected("line " + std::to_string(in.line) + ": " + why); }
    static std::string q(sv s) { return "'" + std::string(s.substr(0, 80)) + (s.size() > 80 ? "...'" : "'"); }
    static bool eqi(sv a, const char* b) {
        size_t n = strlen(b);
        return a.size() == n && !strncasecmp(a.data(), b, n);
    }
    sv tok[8];
    int nt = 0;
    void tokens(sv s) {
        nt = 0;
        size_t i = 0, n = s.size();
        for (;;) {
            while (i < n && (s[i] == ' ' || s[i] == '\t' || s[i] == '\r')) i++;
            if (i == n || nt == 8) return;
            size_t b = i;
            while (i < n && s[i] != ' ' && s[i] != '\t' && s[i] != '\r') i++;
            tok[nt++] = s.substr(b, i - b);
        }
    }
    bool cmt(sv t) {  // start of a comment after a complete record
        if (t.empty() || (t[0] != '$' && t[0] != '*')) return false;
        if (M.rows.find(t) != NOID || (sec != COLUMNS && M.cols.find(t) != NOID)) fail(q(t) + " can be a comment or a name");
        return true;
    }
    /// fixed columns 2-3, 5-12, 15-22, 25-36, 40-47, 50-61. Names may hold blanks.
    void fields(sv s) {
        static const int at[6][2] = {{1, 2}, {4, 8}, {14, 8}, {24, 12}, {39, 8}, {49, 12}};
        if (s.find('\t') != sv::npos) fail("tab in a fixed-format file");
        static const int gap[6][2] = {{0, 1}, {3, 1}, {12, 2}, {22, 2}, {36, 3}, {47, 2}};
        size_t dollar = s.size() > 14 && s[14] == '$' ? 14 : s.size() > 39 && s[39] == '$' ? 39 : s.size();
        for (auto& g : gap)
            for (int k = g[0]; k < g[0] + g[1]; k++)
                if (size_t(k) < dollar && s[k] != ' ' && s[k] != '\r') fail("text between the fields of a fixed-format record");
        sv f[6];
        for (int k = 0; k < 6; k++) {
            if (s.size() > size_t(at[k][0])) f[k] = s.substr(at[k][0], at[k][1]);
            while (!f[k].empty() && (f[k].back() == ' ' || f[k].back() == '\r')) f[k].remove_suffix(1);
            if (k == 0 || k == 3 || k == 5) while (!f[k].empty() && f[k][0] == ' ') f[k].remove_prefix(1);
        }
        if (sec != ROWS && cmt(f[2])) f[2] = f[3] = f[4] = f[5] = {};
        if (sec != ROWS && cmt(f[4])) f[4] = f[5] = {};
        nt = 0;
        if (sec == ROWS) { tok[nt++] = f[0]; tok[nt++] = f[1]; return; }
        if (sec == BOUNDS) {
            for (int k = 0; k < 3; k++) tok[nt++] = f[k];
            if (!f[3].empty()) tok[nt++] = f[3];
            return;
        }
        for (int k = 1; k < 4; k++) tok[nt++] = f[k];
        if (!f[4].empty()) tok[nt++] = f[4], tok[nt++] = f[5];
    }
    Id number(sv s) {
        Id v = M.lit.id(s);
        if (v == NOID) fail("not a number (or an exponent beyond 100000): " + q(s));
        return v;
    }
    /// finite id, or NOID with sgn = +-1 for an infinite one
    Id side(sv s, int& sg) {
        sg = 0;
        sv t = s;
        bool neg = !t.empty() && t[0] == '-';
        if (!t.empty() && (t[0] == '-' || t[0] == '+')) t.remove_prefix(1);
        if (eqi(t, "inf") || eqi(t, "infinity")) { sg = neg ? -1 : 1; M.count["bounds or sides read as infinite"]++; return NOID; }
        Id v = number(s);
        if (std::fabs(M.lit.near[v]) >= 1e20 && D.is("inf", "1e20")) {
            static const mpq_class lim(mpz_class("100000000000000000000"));
            if (abs(M.lit.value[v]) >= lim) { sg = sgn(M.lit.value[v]); M.count["bounds or sides read as infinite"]++; return NOID; }
        }
        return v;
    }
    bool duplicate(sv what) {  // true: keep the first value
        if (D.is("dup", "first")) { M.count["duplicate records dropped"]++; return true; }
        fail("second value for " + std::string(what) + " (dialect dup=first keeps the first one)");
    }
    void set_bound(u32 j, int which, Id v) {  // which: 1 lower, 2 upper
        Id& s = which == 1 ? M.cl[j] : M.cu[j];
        if (flag[j] & which)
            fail("second record for one side of column " + q(M.cols.at(j)));
        flag[j] |= which;
        s = v;
    }
    bool set_ok(int k, sv name) {
        if (!setseen[k]) { setseen[k] = true; setname[k] = std::string(name); return true; }
        if (setname[k] == name) return true;
        if (D.is("sets", "first")) { M.count["records of further sets dropped"]++; return false; }
        fail("second set " + q(name) + " (dialect sets=first keeps the first set)");
    }
    void header(sv s) {
        tokens(s);
        sv h = tok[0];
        if (nt > 1 && cmt(tok[1])) nt = 1;
        static const std::pair<const char*, Sec> names[] = {{"NAME", NAME}, {"OBJSENSE", OBJSENSE}, {"OBJNAME", OBJNAME}, {"ROWS", ROWS},
            {"COLUMNS", COLUMNS}, {"RHS", RHS}, {"RANGES", RANGES}, {"BOUNDS", BOUNDS}};
        if (sec == OBJSENSE && nt == 1 && (eqi(h, "MAX") || eqi(h, "MIN") || eqi(h, "MAXIMIZE") || eqi(h, "MINIMIZE"))) { sense(h); return; }
        for (auto& [n, v] : names) {
            if (!eqi(h, n)) continue;
            if (done >> v & 1) fail("second section " + std::string(n));
            done |= 1u << v;
            sec = v;
            if (v == COLUMNS && !(done >> ROWS & 1)) fail("COLUMNS before ROWS");
            if (v >= RHS && !(done >> COLUMNS & 1)) fail(std::string(n) + " before COLUMNS");
            if (v == NAME) { M.name = nt > 1 ? std::string(tok[1]) : ""; return; }
            if (v == OBJSENSE && nt == 2) { sense(tok[1]); return; }
            if (v == OBJNAME && nt == 2) { objname = std::string(tok[1]); return; }
            if (nt > 1) fail("text after the section name " + std::string(n));
            if (v == COLUMNS) {
                if (!objname.empty() && !haveobj) fail("OBJNAME " + q(objname) + " is not an N row");
                seen.assign(type.size(), 0);
                rhs.assign(type.size(), UNSET);
                rng.assign(type.size(), UNSET);
                M.A.start.assign(1, 0);
            }
            return;
        }
        fail("section " + q(h) + " is not part of a linear program");
    }
    void sense(sv t) {
        if (eqi(t, "MAX") || eqi(t, "MAXIMIZE") || eqi(t, "MAXIMISE")) M.maximise = true;
        else if (eqi(t, "MIN") || eqi(t, "MINIMIZE") || eqi(t, "MINIMISE")) M.maximise = false;
        else fail("unknown objective sense " + q(t));
    }
    void row_record() {
        if (nt > 2 && cmt(tok[2])) nt = 2;
        if (nt != 2 || tok[0].size() != 1 || tok[1].empty()) fail("ROWS record needs a type and a name");
        char t = toupper(tok[0][0]);
        if (!strchr("NLGE", t)) fail("unknown row type " + q(tok[0]));
        bool fresh;
        M.rows.add(tok[1], fresh);
        if (!fresh) fail("second row " + q(tok[1]));
        if (t == 'N') {
            if (!haveobj && (objname.empty() || objname == tok[1])) { haveobj = true; rowof.push_back(OBJ); }
            else {
                if (D.is("nrows", "reject")) fail("further N row " + q(tok[1]));
                M.count["further N rows dropped"]++;
                rowof.push_back(DROP);
            }
        } else {
            if (type.size() >= OBJ) fail("too many rows");
            rowof.push_back(u32(type.size()));
            type.push_back(t);
        }
        M.count[std::string("rows ") + t]++;
    }
    u32 row(sv s) {
        u32 r = M.rows.find(s);
        if (r == NOID) fail("unknown row " + q(s));
        return rowof[r];
    }
    void col_record() {
        if (nt >= 3 && tok[1] == "'MARKER'") {
            if (tok[2] == "'INTORG'") integer = true;
            else if (tok[2] == "'INTEND'") integer = false;
            else fail("unknown marker " + q(tok[2]));
            return;
        }
        if (nt > 3 && cmt(tok[3])) nt = 3;
        if (nt > 5 && cmt(tok[5])) nt = 5;
        if (nt != 3 && nt != 5) fail("COLUMNS record needs 3 or 5 fields");
        u32 n = M.n();
        if (!n || M.cols.at(n - 1) != tok[0]) {
            if (tok[0].empty()) fail("empty column name");
            bool fresh;
            M.cols.add(tok[0], fresh);
            if (!fresh) fail("column " + q(tok[0]) + " occurs in two separate blocks");
            if (n) M.A.start.push_back(M.A.idx.size());
            M.cost.push_back(0), M.cl.push_back(0), M.cu.push_back(NOID), flag.push_back(integer ? 4 : 0);
            n++;
        }
        for (int k = 1; k < nt; k += 2) {
            Id v = number(tok[k + 1]);
            u32 r = row(tok[k]);
            if (r == DROP) continue;
            if (r == OBJ) {
                zeros += v == 0;
                if (objseen == n) {
                    if (D.is("dup", "sum")) { v = M.lit.intern(M.lit.value[M.cost.back()] + M.lit.value[v]); M.count["duplicate entries added"]++; }
                    else if (duplicate("the cost of " + q(tok[0]))) continue;
                }
                objseen = n;
                M.cost.back() = v;
                continue;
            }
            if (seen[r] == n) {
                if (!D.is("dup", "sum")) { duplicate("row " + q(tok[k]) + " in column " + q(tok[0])); continue; }
                M.count["duplicate entries added"]++;
                for (u64 p = M.A.start[n - 1];; p++) if (M.A.idx[p] == r) { M.A.val[p] = M.lit.intern(M.lit.value[M.A.val[p]] + M.lit.value[v]); break; }
                continue;
            }
            seen[r] = n;
            M.A.idx.push_back(r);
            M.A.val.push_back(v);
        }
    }
    void side_record() {
        int k = sec == RHS ? 0 : 1;
        for (int i = 2; i < nt; i++) if (cmt(tok[i])) nt = i;
        sv name;
        int b = 0;
        if (nt % 2) name = tok[0], b = 1;
        if (nt < 2 || nt > 5) fail(std::string(k ? "RANGES" : "RHS") + " record needs a row and a value");
        if (!set_ok(k, name)) return;
        for (; b < nt; b += 2) {
            u32 r = row(tok[b]);
            Id v = r < OBJ ? NOID : number(tok[b + 1]);
            if (r == DROP) continue;
            if (r == OBJ) {
                if (k) { if (v != 0) fail("RANGES on the objective"); continue; }
                if (offset_set && !(M.offset == -M.lit.value[v]) && duplicate("the objective constant")) continue;
                offset_set = true;
                M.offset = -M.lit.value[v];
                continue;
            }
            int sg;
            v = side(tok[b + 1], sg);
            if (k && sg) v = NOID - (sg > 0 ? 1 : 2);
            if (!k) {
                if (sg) {  // an infinite side of the open kind leaves the row free
                    if ((type[r] == 'L' && sg > 0) || (type[r] == 'G' && sg < 0)) v = NOID - 1;
                    else fail("infinite right-hand side on row " + q(tok[b]));
                }
            }
            Id& s = k ? rng[r] : rhs[r];
            if (s != UNSET && s != v && duplicate("row " + q(tok[b]))) continue;
            s = v;
        }
    }
    void bound_record() {
        for (int i = 2; i < nt; i++) if (cmt(tok[i])) nt = i;
        if (!nt || tok[0].size() != 2) fail("unknown bound type");
        char t[3] = {char(toupper(tok[0][0])), char(toupper(tok[0][1])), 0};
        auto is = [&](const char* s) { return !strcmp(t, s); };
        bool need = is("LO") || is("UP") || is("FX") || is("LI") || is("UI");
        if (t[0] != tok[0][0] || t[1] != tok[0][1]) fail("bound type " + q(tok[0]) + " is not in upper case");
        if (is("SC") || is("SI") || is("SV")) fail(std::string("bound type ") + t + " (semi-continuous) is not part of a linear program");
        if (!need && !is("FR") && !is("MI") && !is("PL") && !is("BV")) fail("unknown bound type " + q(tok[0]));
        sv set, col, val;
        if (need) {
            if (nt == 4) set = tok[1], col = tok[2], val = tok[3];
            else if (nt == 3) col = tok[1], val = tok[2];
            else fail("bound record needs a column and a value");
        } else {
            if (nt == 2) col = tok[1];
            else if (nt == 3 || nt == 4) set = tok[1], col = tok[2];
            else fail("bound record needs a column");
        }
        if (!set_ok(2, set)) return;
        u32 j = lastcol + 1 < M.n() && M.cols.at(lastcol + 1) == col ? lastcol + 1 : M.cols.find(col);
        if (j == NOID) fail("unknown column " + q(col));
        lastcol = j;
        flag[j] |= 8;
        int sg = 0;
        Id v = need ? side(val, sg) : NOID;
        if (is("LI") || is("UI") || is("BV")) flag[j] |= 4;
        if (is("LO") || is("LI")) { if (sg > 0) fail("lower bound +infinity"); set_bound(j, 1, v); }
        else if (is("UP") || is("UI")) {
            if (sg < 0) fail("upper bound -infinity");
            set_bound(j, 2, v);
        } else if (is("FX")) { if (sg) fail("fixed at infinity"); set_bound(j, 1, v), set_bound(j, 2, v); }
        else if (is("FR")) set_bound(j, 1, NOID), set_bound(j, 2, NOID);
        else if (is("MI")) set_bound(j, 1, NOID);
        else if (is("PL")) set_bound(j, 2, NOID);
        else set_bound(j, 1, 0), set_bound(j, 2, 1);
    }
    void finish() {
        u32 m = u32(type.size()), n = M.n();
        if (!haveobj) M.notes.push_back("no objective row, cost 0");
        if (integer) M.notes.push_back("integer marker section not closed");
        M.A.start.push_back(M.A.idx.size());
        if (!n) M.A.start.assign(1, 0);
        // rows
        M.rl.assign(m, NOID), M.ru.assign(m, NOID);
        for (u32 i = 0; i < m; i++) {
            Id b = rhs[i] == UNSET ? 0 : rhs[i], R = rng[i];
            if (b == NOID - 1) {
                if (R != UNSET) throw Rejected("RANGES on a row with infinite right-hand side");
                continue;
            }
            char t = type[i];
            if (t != 'L') M.rl[i] = b;
            if (t != 'G') M.ru[i] = b;
            if (R == UNSET) continue;
            M.count["ranges"]++;
            if (R >= NOID - 2) {  // an infinite range opens the other side
                if (t == 'E') (R == NOID - 1 ? M.ru[i] : M.rl[i]) = NOID;
                continue;
            }
            const mpq_class v = M.lit.value[R];
            if (t == 'L') M.rl[i] = M.lit.intern(M.lit.value[b] - abs(v));
            else if (t == 'G') M.ru[i] = M.lit.intern(M.lit.value[b] + abs(v));
            else if (v > 0) M.ru[i] = M.lit.intern(M.lit.value[b] + v);
            else if (v < 0) M.rl[i] = M.lit.intern(M.lit.value[b] + v);
        }
        // row names: keep only those of real rows
        if (M.rows.size() != m) {
            Names r;
            bool f;
            for (size_t i = 0; i < M.rows.size(); i++) if (rowof[i] < OBJ) r.add(M.rows.at(i), f);
            M.rows = std::move(r);
        }
        // columns
        for (u32 j = 0; j < n; j++) {
            uint8_t f = flag[j];
            if (f & 4) M.count["integer columns"]++;
            if ((f & 4) && !(f & 8)) {
                if (D.is("intdef", "reject")) throw Rejected("integer column " + q(M.cols.at(j)) + " has no bound record (dialect intdef=one or intdef=inf decides its upper bound)");
                M.count["integer columns with default bounds"]++;
                if (D.is("intdef", "one")) M.cu[j] = 1;
            }
            if ((f & 2) && !(f & 1) && M.cu[j] != NOID && sgn(M.lit.value[M.cu[j]]) < 0) {
                if (D.is("negup", "reject")) throw Rejected("column " + q(M.cols.at(j)) + " has a negative upper bound and no lower bound (dialect negup=zero or negup=minf decides)");
                M.count["negative upper bounds without a lower bound"]++;
                if (D.is("negup", "minf")) M.cl[j] = NOID;
            }
        }
        if (M.count.count("integer columns")) M.notes.push_back("relaxation of a mixed-integer model");
        // explicit zeros
        u64 w = 0;
        for (u32 j = 0; j < n; j++) {
            u64 b = M.A.start[j], e = M.A.start[j + 1];
            M.A.start[j] = w;
            for (u64 p = b; p < e; p++) if (M.A.val[p] != 0) M.A.idx[w] = M.A.idx[p], M.A.val[w++] = M.A.val[p];
        }
        if (n) M.A.start[n] = w;
        if (zeros += M.A.idx.size() - w) M.count["explicit zeros"] = zeros;
        M.A.idx.resize(w), M.A.val.resize(w);
        std::vector<std::pair<u32, Id>> tmp;  // row indices of a column increase
        for (u32 j = 0; j < n; j++) {
            auto b = M.A.idx.begin() + M.A.start[j], e = M.A.idx.begin() + M.A.start[j + 1];
            if (std::is_sorted(b, e)) continue;
            tmp.clear();
            for (u64 p = M.A.start[j]; p < M.A.start[j + 1]; p++) tmp.push_back({M.A.idx[p], M.A.val[p]});
            std::sort(tmp.begin(), tmp.end());
            for (size_t k = 0; k < tmp.size(); k++) M.A.idx[M.A.start[j] + k] = tmp[k].first, M.A.val[M.A.start[j] + k] = tmp[k].second;
        }
        if (M.maximise) {
            M.offset = -M.offset;
            for (auto& c : M.cost) if (c) c = M.lit.intern(-M.lit.value[c]);
        }
        for (size_t i = 0; i < M.lit.size(); i++) if (!std::isfinite(M.lit.near[i]) || (M.lit.near[i] == 0 && i)) M.count["numbers outside binary64"]++;
        M.format = fixed ? "fixed" : "free";
    }
public:
    MpsParser(Model& model, const std::string& path, const Dialect& d, bool fix) : M(model), D(d), in(path), fixed(fix) {}
    void run() {
        sv s;
        bool end = false;
        while (in.next(s)) {
            if (s.empty() || s[0] == '*' || s[0] == '\r') continue;
            if (s[0] != ' ' && s[0] != '\t') {
                size_t e = s.find_first_of(" \t\r");
                if (eqi(s.substr(0, e), "ENDATA")) { end = true; break; }
                header(s);
                continue;
            }
            tokens(s);
            if (!nt) continue;
            if (sec == OBJSENSE) { sense(tok[0]); continue; }
            if (sec == OBJNAME) { objname = std::string(tok[0]); continue; }
            if (fixed && !(sec == COLUMNS && nt >= 3 && tok[1] == "'MARKER'")) fields(s);
            switch (sec) {
                case ROWS: row_record(); break;
                case COLUMNS: col_record(); break;
                case RHS: case RANGES: side_record(); break;
                case BOUNDS: bound_record(); break;
                default: fail("data outside a section");
            }
        }
        if (!end) throw Rejected("no ENDATA");
        if (!(done >> COLUMNS & 1)) throw Rejected("no COLUMNS section");
        in.drain();
        finish();
    }
};

inline void read_mps(Model& M, const std::string& path, const Dialect& d) {
    if (d.is("format", "fixed")) { MpsParser(M, path, d, true).run(); return; }
    try {
        MpsParser(M, path, d, false).run();
    } catch (Rejected& e) {
        if (!d.is("format", "auto") || path == "-") throw;
        Model F;
        try { MpsParser(F, path, d, true).run(); }
        catch (Rejected& f) { throw Rejected(std::string("free format: ") + e.what() + "; fixed format: " + f.what()); }
        M = std::move(F);
    }
    M.lit.drop_text();
}

/// 61-bit fingerprint of the parsed model. It shows a different reading of the file. It is not a security hash.
inline u64 fingerprint(const Model& M) {
    auto s = [](u64 v) { return splitmix(v + 0x9e3779b97f4a7c15ull); };
    auto w = [&](u64 tag, u64 i, u64 j) { return red61(s(s(s(tag) ^ i) ^ j)); };
    u64 h = 0;
    auto rec = [&](u64 tag, u64 i, u64 j, Id v) { h = add61(h, v == NOID ? w(tag + 16, i, j) : mul61(w(tag, i, j), M.lit.res[v])); };
    for (u32 j = 0; j < M.n(); j++) {
        for (u64 p = M.A.start[j]; p < M.A.start[j + 1]; p++) rec(1, M.A.idx[p], j, M.A.val[p]);
        rec(2, 0, j, M.cost[j]), rec(5, 0, j, M.cl[j]), rec(6, 0, j, M.cu[j]);
    }
    for (u32 i = 0; i < M.m(); i++) rec(3, i, 0, M.rl[i]), rec(4, i, 0, M.ru[i]);
    return add61(h, mul61(w(7, 0, 0), res61(M.offset)));
}

// ---- cache of the parsed model, so that later stages do not read the text again
namespace io {
template <class T> void put(FILE* f, const std::vector<T>& v) {
    u64 n = v.size();
    if (fwrite(&n, 8, 1, f) != 1 || (n && fwrite(v.data(), sizeof(T), n, f) != n)) throw std::runtime_error("write error (disk full?)");
}
template <class T> void get(FILE* f, std::vector<T>& v) {
    u64 n;
    if (fread(&n, 8, 1, f) != 1) throw std::runtime_error("cache truncated");
    v.resize(n);
    if (n && fread(v.data(), sizeof(T), n, f) != n) throw std::runtime_error("cache truncated");
}
}  // namespace io
inline void save_model(Model& M, const std::string& path) {
    FILE* f = fopen(path.c_str(), "wb");
    if (!f) throw std::runtime_error("cannot write " + path);
    std::string meta = M.name + "\n" + M.format + "\n" + (M.maximise ? "1" : "0") + "\n" + M.offset.get_str() + "\n";
    for (auto& [k, v] : M.count) meta += "c" + k + "\t" + std::to_string(v) + "\n";
    for (auto& s : M.notes) meta += "n" + s + "\n";
    io::put(f, std::vector<char>(meta.begin(), meta.end()));
    u64 n = M.lit.size();
    fwrite(&n, 8, 1, f);
    for (auto& q : M.lit.value) mpz_out_raw(f, q.get_num_mpz_t()), mpz_out_raw(f, q.get_den_mpz_t());
    io::put(f, M.A.start), io::put(f, M.A.idx), io::put(f, M.A.val);
    for (auto* v : {&M.cost, &M.rl, &M.ru, &M.cl, &M.cu}) io::put(f, *v);
    for (auto* v : {&M.rows, &M.cols}) io::put(f, v->arena()), io::put(f, v->offsets());
    if (fclose(f)) throw std::runtime_error("write error on " + path);
}
inline void load_model(Model& M, const std::string& path) {
    FILE* f = fopen(path.c_str(), "rb");
    if (!f) throw std::runtime_error("cannot read " + path);
    setvbuf(f, nullptr, _IOFBF, 1 << 20);
    std::vector<char> meta;
    io::get(f, meta);
    std::vector<std::string> l(1);
    for (char ch : meta) if (ch == '\n') l.emplace_back(); else l.back() += ch;
    M.name = l[0], M.format = l[1], M.maximise = l[2] == "1", M.offset = mpq_class(l[3]);
    for (size_t i = 4; i < l.size(); i++) {
        if (l[i][0] == 'n') M.notes.push_back(l[i].substr(1));
        if (l[i][0] == 'c') { size_t t = l[i].find('\t'); M.count[l[i].substr(1, t - 1)] = std::stoull(l[i].substr(t + 1)); }
    }
    u64 n;
    if (fread(&n, 8, 1, f) != 1) throw std::runtime_error("cache truncated");
    for (u64 i = 0; i < n; i++) {
        mpq_class q;
        if (!mpz_inp_raw(q.get_num_mpz_t(), f) || !mpz_inp_raw(q.get_den_mpz_t(), f) || M.lit.intern(q) != i) throw std::runtime_error("cache damaged");
    }
    io::get(f, M.A.start), io::get(f, M.A.idx), io::get(f, M.A.val);
    for (auto* v : {&M.cost, &M.rl, &M.ru, &M.cl, &M.cu}) io::get(f, *v);
    for (auto* v : {&M.rows, &M.cols}) io::get(f, v->arena()), io::get(f, v->offsets());
    fclose(f);
}
}  // namespace excert
