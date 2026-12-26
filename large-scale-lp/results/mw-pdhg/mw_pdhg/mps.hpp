// General MPS reader. Plain, gzip and bzip2 input (chosen by magic bytes), blank-separated fields, free or fixed form.
// One thread decompresses, `threads` threads split lines into tokens and look up names, one thread assigns indices.
// Result: min c'x + off, rl <= Ax <= ru, l <= x <= u, with A by rows and columns in file order. MAX problems are negated.
#pragma once
#include <algorithm>
#include <bzlib.h>
#include <charconv>
#include <cmath>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <future>
#include <memory>
#include <mutex>
#include <omp.h>
#include <openssl/evp.h>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
#include <vector>
#include <zlib.h>

namespace mps {
using sv = std::string_view;
using std::string;
using std::vector;
constexpr double inf = INFINITY;

struct Error : std::runtime_error { using std::runtime_error::runtime_error; };

struct LP {
    int m = 0, n = 0;
    vector<int> Ap, Ai; // rows, columns ascending inside a row
    vector<double> Ax, c, l, u, rl, ru;
    double off = 0;
    bool max = false; // the file maximises; c and off are already negated
    int64_t zeros = 0, integers = 0;
    string name, sha;
};

enum class NegUp { error, zero, minusinf };

class Sha256 {
    EVP_MD_CTX *c = EVP_MD_CTX_new();
public:
    Sha256() { EVP_DigestInit_ex(c, EVP_sha256(), nullptr); }
    ~Sha256() { EVP_MD_CTX_free(c); }
    Sha256(const Sha256 &) = delete;
    Sha256 &operator=(const Sha256 &) = delete;
    void add(const void *p, size_t k) { EVP_DigestUpdate(c, p, k); }
    string hex() {
        unsigned char d[32]; char s[65]; EVP_DigestFinal_ex(c, d, nullptr);
        for (int i = 0; i < 32; i++) snprintf(s + 2 * i, 3, "%02x", d[i]);
        return s;
    }
};

inline string sha256_file(const string &path) {
    FILE *f = fopen(path.c_str(), "rb"); if (!f) throw Error("cannot open " + path);
    Sha256 h; vector<char> b(1 << 22);
    for (size_t k; (k = fread(b.data(), 1, b.size(), f)) > 0;) h.add(b.data(), k);
    fclose(f); return h.hex();
}

namespace detail {

struct Bad { const char *at; string why; }; // error at a position of the current block

// decompressed text in blocks that end with a newline
class Source {
    static constexpr size_t BLOCK = 1 << 25, MAXLINE = 1 << 20;
    FILE *f = nullptr; gzFile g = nullptr; BZFILE *b = nullptr; string path, err; bool done = false, quit = false;
    std::deque<vector<char>> q; std::mutex mu; std::condition_variable cv; std::thread th;

    size_t raw(char *p, size_t k) {
        if (g) {
            int r = gzread(g, p, (unsigned) k), e = 0; const char *s = r < 0 || (size_t) r < k ? gzerror(g, &e) : "";
            if (r < 0 || (e != Z_OK && e != Z_STREAM_END)) throw Error(path + ": gzip data is damaged or cut off: " + s);
            return r;
        }
        size_t got = 0;
        while (got < k && b) { // concatenated bzip2 streams
            int e; got += BZ2_bzRead(&e, b, p + got, (int) (k - got));
            if (e == BZ_OK) continue;
            if (e != BZ_STREAM_END) throw Error(path + ": bzip2 data is damaged or cut off (code " + std::to_string(e) + ")");
            void *u; int nu; BZ2_bzReadGetUnused(&e, b, &u, &nu); vector<char> rest((char *) u, (char *) u + nu); BZ2_bzReadClose(&e, b); b = nullptr;
            int ch; if (rest.empty() && (ch = fgetc(f)) != EOF) ungetc(ch, f);
            if (!rest.empty() || !feof(f)) b = BZ2_bzReadOpen(&e, f, 0, 0, rest.data(), (int) rest.size());
        }
        return got;
    }
    void run() {
        try {
            vector<char> tail;
            for (bool eof = false; !eof;) {
                vector<char> v(tail.size() + BLOCK + 1); std::copy(tail.begin(), tail.end(), v.begin()); size_t k = tail.size(), r = raw(v.data() + k, BLOCK); eof = r < BLOCK; k += r;
                if (eof && k && v[k - 1] != '\n') v[k++] = '\n';
                size_t e = k; while (e && v[e - 1] != '\n') e--;
                if (k - e > MAXLINE) throw Error(path + ": line longer than 1 MiB, not an MPS file");
                tail.assign(v.begin() + e, v.begin() + k); v.resize(e);
                std::unique_lock<std::mutex> lk(mu); cv.wait(lk, [&] { return q.size() < 3 || quit; }); if (quit) return;
                if (e) q.push_back(std::move(v));
                cv.notify_all();
            }
        } catch (const std::exception &x) { std::lock_guard<std::mutex> lk(mu); err = x.what(); }
        std::lock_guard<std::mutex> lk(mu); done = true; cv.notify_all();
    }
public:
    explicit Source(const string &p) : path(p) {
        f = fopen(p.c_str(), "rb"); if (!f) throw Error("cannot open " + p);
        unsigned char h[6] = {0}; size_t k = fread(h, 1, 6, f); rewind(f);
        auto is = [&](const char *s, size_t l) { return k >= l && !memcmp(h, s, l); };
        if (is("\xFD" "7zXZ", 5) || is("PK\3\4", 4) || is("\x28\xB5\x2F\xFD", 4)) { fclose(f); throw Error(p + ": xz, zip and zstd files are not supported; use gzip, bzip2 or plain text"); }
        if (is("BZh", 3)) { int e; b = BZ2_bzReadOpen(&e, f, 0, 0, nullptr, 0); if (!b) throw Error(p + ": bzip2 open failed"); }
        else { fclose(f); f = nullptr; g = gzopen(p.c_str(), "rb"); if (!g) throw Error("cannot open " + p); gzbuffer(g, 1 << 20); } // gzread passes plain text through
        th = std::thread([this] { run(); });
    }
    ~Source() {
        { std::lock_guard<std::mutex> lk(mu); quit = true; } cv.notify_all(); th.join();
        int e; if (b) BZ2_bzReadClose(&e, b);
        if (g) gzclose(g);
        if (f) fclose(f);
    }
    bool next(vector<char> &v) {
        std::unique_lock<std::mutex> lk(mu); cv.wait(lk, [&] { return !q.empty() || done; });
        if (q.empty()) { if (!err.empty()) throw Error(err); return false; }
        v = std::move(q.front()); q.pop_front(); cv.notify_all(); return true;
    }
};

// name -> index. A hash match is always confirmed by comparing the full name.
class Names {
    vector<char> pool; vector<uint64_t> off{0}, slot = vector<uint64_t>(1 << 12, 0); // slot: 32 hash bits, index + 1
    static uint64_t mix(uint64_t a, uint64_t b) { unsigned __int128 p = (unsigned __int128) a * b; return (uint64_t) p ^ (uint64_t) (p >> 64); }
    static uint64_t hash(sv s) {
        uint64_t h = 0x9E3779B97F4A7C15ull ^ s.size(), w; const char *p = s.data(); size_t k = s.size();
        for (; k >= 8; k -= 8, p += 8) { memcpy(&w, p, 8); h = mix(h ^ w, 0xA0761D6478BD642Full); }
        w = 0; memcpy(&w, p, k); return mix(h ^ w, 0xE7037ED1A0B428DBull);
    }
    size_t probe(sv s, uint64_t h) const {
        size_t k = h & (slot.size() - 1); uint64_t tag = h >> 32;
        while (slot[k] && !(slot[k] >> 32 == tag && at((int) (uint32_t) slot[k] - 1) == s)) k = (k + 1) & (slot.size() - 1);
        return k;
    }
public:
    int size() const { return (int) off.size() - 1; }
    sv at(int i) const { return {pool.data() + off[i], off[i + 1] - off[i]}; }
    int find(sv s) const { return (int) (uint32_t) slot[probe(s, hash(s))] - 1; }
    bool add(sv s) { // false if the name exists
        if (2 * (off.size() + 1) > slot.size()) {
            slot.assign(slot.size() * 4, 0);
            for (int i = 0; i < size(); i++) { uint64_t h = hash(at(i)); size_t k = h & (slot.size() - 1); while (slot[k]) k = (k + 1) & (slot.size() - 1); slot[k] = h >> 32 << 32 | (uint32_t) (i + 1); }
        }
        uint64_t h = hash(s); size_t k = probe(s, h); if (slot[k]) return false;
        pool.insert(pool.end(), s.begin(), s.end()); off.push_back(pool.size()); slot[k] = h >> 32 << 32 | (uint32_t) size(); return true;
    }
};

struct Line { int k; sv t[7]; }; // k = 7 means "more than 6 fields"
inline const char *tokens(const char *p, Line &L) { // the block ends with '\n'
    L.k = 0; bool skip = *p == '*';
    if (skip) { while (*p != '\n') p++; return p + 1; }
    for (;;) {
        while ((unsigned char) *p <= ' ' && *p != '\n') p++;
        if (*p == '\n') return p + 1;
        const char *s = p; while ((unsigned char) *p > ' ') p++;
        if (L.k < 6) L.t[L.k++] = sv(s, p - s); else { L.k = 7; L.t[6] = sv(s, p - s); }
    }
}

inline double number(sv t, bool sides) { // sides: values beyond 1e20 mean infinity
    const char *b = t.data(), *e = b + t.size(); double x;
    if (t.size() == 1 && *b >= '0' && *b <= '9') return *b - '0';
    if (*b == '+' && t.size() > 1 && b[1] != '-') b++;
    auto r = std::from_chars(b, e, x);
    if (r.ec != std::errc() || r.ptr != e) { // Fortran exponent
        string s(b, e); size_t d = s.find_first_of("Dd"); bool ok = false;
        if (d != string::npos && s.find_first_of("nN") == string::npos) { s[d] = 'e'; if (d + 1 < s.size() && s[d + 1] == '+') s.erase(d + 1, 1); auto q = std::from_chars(s.data(), s.data() + s.size(), x); ok = q.ec == std::errc() && q.ptr == s.data() + s.size(); }
        if (!ok) throw Bad{t.data(), "'" + string(t) + "' is not a number that fits a double"};
    }
    if (std::isnan(x) || (!sides && !(std::fabs(x) < 1e20))) throw Bad{t.data(), "coefficient '" + string(t) + "' is not finite or is beyond 1e20"};
    return x >= 1e20 ? inf : x <= -1e20 ? -inf : x;
}

inline string upper(sv s) { string r(s); for (char &c : r) if (c >= 'a' && c <= 'z') c -= 32; return r; }

class Parser {
    enum Sec { NONE, NAME, SENSE, ROWS, COLS, RHS, RANGES, BOUNDS, END } sec = NONE;
    enum { OBJ = -2, DROPPED = -3 };
    enum Type : uint8_t { LO, UP, FX, FR, MI, PL, BV, LI, UI };
    struct Run { sv name; int at; int marker; };
    struct Chunk { vector<int> row, col, start; vector<double> val; };
    struct Rec { const char *at; int id; Type t; double v; };

    const int T; NegUp neg; LP lp; int64_t lines = 0; const char *blk = nullptr;
    Names rn, cn; vector<int> rid; vector<char> sense; vector<double> rhs, rng; vector<uint8_t> hasrhs; bool offset = false, objective = false;
    vector<Chunk> chunks; vector<uint8_t> isint; vector<uint16_t> seen; bool intOn = false; int lastobj = -1;
    string sets[3]; bool started[END + 1] = {};

    static bool blank(char c) { return c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '*'; }
    // A section line starts in column 1 with a section word. RHS, BOUNDS, ... must stand alone, because free-form data lines may also start in column 1.
    static bool header(const char *p) {
        if (blank(*p)) return false;
        static const char *const alone[] = {"ROWS", "COLUMNS", "RHS", "RANGES", "BOUNDS", "ENDATA", "OBJNAME", "SOS", "SOS1", "SOS2", "SETS", "QUADOBJ", "QMATRIX", "INDICATORS", "GENCONS", "PWLOBJ", "LAZYCONS", "USERCUTS", "SEMI-CONT", "OBJECT", "BRANCH", "START"};
        Line L; tokens(p, L); if (!L.k) return false;
        string w = upper(L.t[0]); if (w == "NAME" || w == "OBJSENSE") return true;
        if (w == "QSECTION" || w == "QCMATRIX" || w == "CSECTION") return L.k <= 4;
        return L.k == 1 && std::any_of(std::begin(alone), std::end(alone), [&](const char *a) { return w == a; });
    }
    // run f(piece, begin, end) on pieces that start and end at line boundaries; the first error in file order wins
    template <class F> void pieces(const char *b, const char *e, F f) {
        int k = e - b < (1 << 16) ? 1 : T; vector<const char *> p(k + 1, e); p[0] = b;
        for (int i = 1; i < k; i++) { const char *q = b + (e - b) * (int64_t) i / k; q = (const char *) memchr(q, '\n', e - q); p[i] = std::max(p[i - 1], q ? q + 1 : e); }
        vector<std::unique_ptr<Bad>> bad(k); std::exception_ptr other;
#pragma omp parallel for num_threads(k) schedule(static, 1)
        for (int i = 0; i < k; i++) try { f(i, p[i], p[i + 1]); } catch (const Bad &x) { bad[i] = std::make_unique<Bad>(x); } catch (...) {
#pragma omp critical
            other = std::current_exception(); }
        if (other) std::rethrow_exception(other);
        for (auto &x : bad) if (x) throw *x;
    }
    int npieces(const char *b, const char *e) const { return e - b < (1 << 16) ? 1 : T; }
    template <class F> static void each(const char *b, const char *e, F f) { Line L; while (b < e) { b = tokens(b, L); if (L.k) f(L); } }
    [[noreturn]] static void bad(sv t, const string &why) { throw Bad{t.data(), why}; }
    int row(sv t) const { int k = rn.find(t); if (k < 0) bad(t, "unknown row '" + string(t) + "'"); return rid[k]; }

    void set(int which, const string &s, const char *at) { // RHS, RANGES, BOUNDS sets: only one is accepted
        static const char *const nm[] = {"RHS", "RANGES", "BOUNDS"}; if (s.empty()) return;
        if (sets[which].empty()) sets[which] = s; else if (sets[which] != s) throw Bad{at, string("second ") + nm[which] + " set '" + s + "' (first is '" + sets[which] + "'); keep one set in the file"};
    }
    static void same(string &have, sv s) { if (have.empty()) have = s; else if (have != s) bad(s, "second set '" + string(s) + "' in this section (first is '" + have + "'); keep one set in the file"); }

    void doSense(sv t) {
        string w = upper(t); if (w == "MAX" || w == "MAXIMIZE" || w == "MAXIMISE") lp.max = true; else if (w == "MIN" || w == "MINIMIZE" || w == "MINIMISE") lp.max = false; else bad(t, "OBJSENSE must be MIN or MAX, not '" + string(t) + "'");
    }
    void doRows(const char *b, const char *e) {
        vector<vector<std::pair<char, sv>>> z(npieces(b, e));
        pieces(b, e, [&](int k, const char *p, const char *q) { each(p, q, [&](Line &L) {
            if (L.k != 2) bad(L.t[0], "a ROWS line needs a type and a name without blanks");
            string w = upper(L.t[0]); if (w.size() != 1 || !strchr("NLGE", w[0])) bad(L.t[0], "row type '" + string(L.t[0]) + "' is not N, L, G or E");
            z[k].push_back({w[0], L.t[1]}); }); });
        for (auto &v : z) for (auto &r : v) {
            if (!rn.add(r.second)) bad(r.second, "row '" + string(r.second) + "' is defined twice");
            if (r.first == 'N') { rid.push_back(objective ? DROPPED : OBJ); objective = true; } else { rid.push_back(lp.m); if (lp.m == INT32_MAX) bad(r.second, "2^31 rows or more"); lp.m++; sense.push_back(r.first); } }
    }
    void doCols(const char *b, const char *e) {
        struct Out { vector<Run> run; vector<std::pair<int, double>> obj; Chunk c; int64_t zeros = 0; }; vector<Out> z(npieces(b, e));
        pieces(b, e, [&](int k, const char *p, const char *q) { Out &o = z[k]; size_t guess = (q - p) / 28; o.c.row.reserve(guess); o.c.val.reserve(guess); each(p, q, [&](Line &L) {
            if (L.k >= 3 && L.t[1] == "'MARKER'") { sv t = L.t[2]; if (t == "'INTORG'") o.run.push_back({t, 0, 1}); else if (t == "'INTEND'") o.run.push_back({t, 0, 2}); else bad(t, "marker " + string(t) + " is not supported"); return; }
            if (L.k != 3 && L.k != 5) bad(L.t[0], "a COLUMNS line needs a column and one or two (row, value) pairs, found " + std::to_string(L.k) + " fields; names with blanks are not supported");
            if (o.run.empty() || o.run.back().marker || o.run.back().name != L.t[0]) o.run.push_back({L.t[0], (int) o.c.row.size(), 0});
            for (int i = 1; i < L.k; i += 2) { int r = row(L.t[i]); double v = number(L.t[i + 1], false);
                if (r == OBJ) o.obj.push_back({(int) o.run.size() - 1, v}); else if (r >= 0) { if (v != 0) { o.c.row.push_back(r); o.c.val.push_back(v); } else o.zeros++; } } }); });
        for (auto &o : z) { size_t w = 0;
            for (size_t s = 0; s < o.run.size(); s++) { Run &r = o.run[s]; if (r.marker) { intOn = r.marker == 1; continue; }
                if (!lp.n || cn.at(lp.n - 1) != r.name) { if (!cn.add(r.name)) bad(r.name, "entries of column '" + string(r.name) + "' are not contiguous"); if (lp.n == INT32_MAX - 1) bad(r.name, "2^31 columns or more"); lp.n++; lp.c.push_back(0); isint.push_back(intOn); }
                o.c.col.push_back(lp.n - 1); o.c.start.push_back(r.at);
                for (; w < o.obj.size() && o.obj[w].first == (int) s; w++) { if (lastobj == lp.n - 1) bad(r.name, "column '" + string(r.name) + "' has two objective entries"); lastobj = lp.n - 1; lp.c.back() = o.obj[w].second; } }
            o.c.start.push_back((int) o.c.row.size()); lp.zeros += o.zeros; o.c.row.shrink_to_fit(); o.c.val.shrink_to_fit(); chunks.push_back(std::move(o.c)); }
    }
    void doSides(const char *b, const char *e, bool range) {
        vector<vector<Rec>> z(npieces(b, e)); vector<string> nm(z.size());
        pieces(b, e, [&](int k, const char *p, const char *q) { each(p, q, [&](Line &L) {
            if (L.k < 2 || L.k > 5) bad(L.t[0], "a line of this section needs an optional set name and one or two (row, value) pairs");
            int s = L.k & 1; if (s) same(nm[k], L.t[0]);
            for (int i = s; i < L.k; i += 2) z[k].push_back({L.t[i].data(), row(L.t[i]), LO, number(L.t[i + 1], !range)}); }); });
        for (size_t k = 0; k < z.size(); k++) { set(range, nm[k], z[k].empty() ? b : z[k][0].at);
            for (Rec &r : z[k]) { if (r.id == DROPPED || (range && r.id == OBJ)) continue;
                if (r.id == OBJ) { if (offset) throw Bad{r.at, "two RHS records for the objective"}; if (!std::isfinite(r.v)) throw Bad{r.at, "infinite objective offset"}; offset = true; lp.off = -r.v; continue; }
                uint8_t f = range ? 2 : 1; if (hasrhs[r.id] & f) throw Bad{r.at, "two records for row '" + string(rn.at(nameOf(r.id))) + "' in this section"};
                hasrhs[r.id] |= f; (range ? rng : rhs)[r.id] = r.v; } }
    }
    int nameOf(int r) const { int k = 0; for (int i = 0; i < (int) rid.size(); i++) if (rid[i] == r) k = i; return k; } // error paths only
    void doBounds(const char *b, const char *e) {
        static const char *const ty[] = {"LO", "UP", "FX", "FR", "MI", "PL", "BV", "LI", "UI"}; vector<vector<Rec>> z(npieces(b, e)); vector<string> nm(z.size());
        pieces(b, e, [&](int k, const char *p, const char *q) { each(p, q, [&](Line &L) {
            int t = 0; string w = L.t[0].size() == 2 ? upper(L.t[0]) : ""; while (t < 9 && w != ty[t]) t++;
            if (t == 9) bad(L.t[0], "bound type '" + string(L.t[0]) + "' is not one of LO UP FX FR MI PL BV LI UI");
            bool val = t <= UP || t == FX || t >= LI; int s = 0, c = 0; // s: set field, c: column field
            if (val) { if (L.k == 4) s = 1, c = 2; else if (L.k == 3) c = 1; else bad(L.t[0], "this bound needs [set] column value"); }
            else { if (L.k == 2) c = 1; else if (L.k == 4) s = 1, c = 2; else if (L.k == 3) { if (cn.find(L.t[2]) >= 0) s = 1, c = 2; else c = 1; } else bad(L.t[0], "this bound needs [set] column"); }
            if (s) same(nm[k], L.t[1]);
            int j = cn.find(L.t[c]); if (j < 0) bad(L.t[c], "unknown column '" + string(L.t[c]) + "'");
            z[k].push_back({L.t[c].data(), j, (Type) t, val ? number(L.t[c + 1], true) : 0.}); }); });
        for (size_t k = 0; k < z.size(); k++) { set(2, nm[k], z[k].empty() ? b : z[k][0].at);
            for (Rec &r : z[k]) { int j = r.id; uint16_t f = 1 << r.t; double &l = lp.l[j], &u = lp.u[j];
                if (seen[j] & f) throw Bad{r.at, "column '" + string(cn.at(j)) + "' has two " + ty[r.t] + " bounds"};
                if (!seen[j] && isint[j]) u = inf; // [0,1] is the default of an integer column without any bound record
                seen[j] |= f;
                switch (r.t) { case LO: case LI: l = r.v; break; case UP: case UI: u = r.v; break; case FX: l = u = r.v; break; case FR: l = -inf; u = inf; break; case MI: l = -inf; break; case PL: u = inf; break; case BV: l = 0; u = 1; } } }
    }
    void open(Sec s, sv at) { // sizes are final when the next section starts
        if (started[s]) bad(at, "section " + string(at) + " appears twice");
        started[s] = true; sec = s;
        if (s == COLS || s == RHS || s == RANGES || s == BOUNDS) { if (!started[ROWS]) bad(at, "section " + string(at) + " before ROWS"); if (rhs.empty()) { rhs.assign(lp.m, 0); rng.assign(lp.m, 0); hasrhs.assign(lp.m, 0); } }
        if (s == BOUNDS || s == END) { if (!started[COLS]) bad(at, "section " + string(at) + " before COLUMNS"); if (lp.l.empty()) { lp.l.assign(lp.n, 0); lp.u.resize(lp.n); for (int j = 0; j < lp.n; j++) lp.u[j] = isint[j] ? 1 : inf; seen.assign(lp.n, 0); } }
    }
    const char *head(const char *p) {
        Line L; const char *q = tokens(p, L); string w = upper(L.t[0]);
        if (w == "NAME") { sec = NAME; if (L.k > 1) lp.name = L.t[1]; }
        else if (w == "OBJSENSE") { sec = SENSE; if (L.k > 1) doSense(L.t[1]); }
        else if (w == "ROWS") open(ROWS, L.t[0]); else if (w == "COLUMNS") open(COLS, L.t[0]); else if (w == "RHS") open(RHS, L.t[0]); else if (w == "RANGES") open(RANGES, L.t[0]);
        else if (w == "BOUNDS") open(BOUNDS, L.t[0]); else if (w == "ENDATA") open(END, L.t[0]); else bad(L.t[0], "section " + w + " is not supported (linear programs only)");
        return q;
    }
    void body(const char *b, const char *e) {
        if (b == e) return;
        switch (sec) {
        case NONE: case NAME: each(b, e, [&](Line &L) { bool num = L.k >= 3; for (int i = 0; i < std::min(L.k, 3); i++) num = num && L.t[i].find_first_not_of("0123456789") == sv::npos;
            bad(L.t[0], num ? "this looks like netlib's compressed MPC format; expand it with emps first" : "expected a section line, found '" + string(L.t[0]) + "'"); }); break;
        case SENSE: each(b, e, [&](Line &L) { doSense(L.t[0]); }); break;
        case ROWS: doRows(b, e); break; case COLS: doCols(b, e); break; case RHS: doSides(b, e, false); break; case RANGES: doSides(b, e, true); break; case BOUNDS: doBounds(b, e); break; case END: break; }
    }
    const char *findHeader(const char *b, const char *e) {
        vector<const char *> h(npieces(b, e), nullptr);
        pieces(b, e, [&](int k, const char *p, const char *q) { while (p < q) { if (!blank(*p) && header(p)) { h[k] = p; return; } p = (const char *) memchr(p, '\n', q - p) + 1; } });
        for (auto p : h) if (p) return p;
        return e;
    }
public:
    Parser(int threads, NegUp n) : T(threads), neg(n) {}
    bool block(const vector<char> &v, const string &path) { // false after ENDATA
        const char *b = v.data(), *e = b + v.size(); blk = b;
        try { while (b < e && sec != END) { const char *h = findHeader(b, e); body(b, h); b = h < e ? head(h) : h; } }
        catch (const Bad &x) { throw Error(path + ", line " + std::to_string(lines + 1 + std::count(blk, x.at, '\n')) + ": " + x.why); }
        lines += std::count(blk, e, '\n'); return sec != END;
    }
    LP finish(const string &path) {
        if (sec != END) throw Error(path + ": no ENDATA line; the file is cut off or is not MPS");
        int m = lp.m, n = lp.n; if (!objective) fprintf(stderr, "note: no N row, the objective is 0\n");
        for (uint8_t z : isint) lp.integers += z;
        for (int j = 0; j < n; j++) {
            if ((seen[j] & (1 << UP | 1 << UI)) && lp.u[j] < 0 && !(seen[j] & (1 << LO | 1 << FX | 1 << FR | 1 << MI | 1 << BV | 1 << LI))) {
                if (neg == NegUp::error) throw Error(path + ": column '" + string(cn.at(j)) + "' has a negative UP bound and no lower bound. Some readers use 0 as lower bound, others -inf. Choose --neg-up zero or --neg-up minusinf");
                if (neg == NegUp::minusinf) lp.l[j] = -inf; }
            if (lp.l[j] > lp.u[j] || lp.l[j] == inf || lp.u[j] == -inf) throw Error(path + ": INFEASIBLE, column '" + string(cn.at(j)) + "' has lower bound > upper bound"); }
        lp.rl.resize(m); lp.ru.resize(m);
        for (int i = 0; i < m; i++) { double b = rhs[i], r = rng[i], &lo = lp.rl[i], &hi = lp.ru[i]; bool R = hasrhs[i] & 2;
            if (sense[i] == 'E') { lo = R && r < 0 ? b + r : b; hi = R && r > 0 ? b + r : b; } else if (sense[i] == 'L') { hi = b; lo = R ? b - std::fabs(r) : -inf; } else { lo = b; hi = R ? b + std::fabs(r) : inf; }
            if (lo == inf || hi == -inf || std::isnan(lo) || std::isnan(hi)) throw Error(path + ": INFEASIBLE, row '" + string(rn.at(nameOf(i))) + "' has an infinite right-hand side on the wrong side"); }
        // rows from the column chunks; every thread owns a range of rows, so the columns inside a row stay sorted
        vector<int64_t> p(m + 1, 0); for (auto &c : chunks) for (int r : c.row) p[r + 1]++;
        for (int i = 0; i < m; i++) p[i + 1] += p[i];
        if (p[m] > INT32_MAX) throw Error(path + ": " + std::to_string(p[m]) + " nonzeros; the limit is 2^31 - 1");
        lp.Ap.assign(p.begin(), p.end()); lp.Ai.resize(p[m]); lp.Ax.resize(p[m]); std::pair<int, int> dup{-1, -1};
#pragma omp parallel num_threads(T)
        { int t = omp_get_thread_num(), N = omp_get_num_threads(); auto cut = [&](int k) { return (int) (std::lower_bound(p.begin(), p.end(), p[m] * k / N) - p.begin()); }; int lo = t ? cut(t) : 0, hi = t + 1 < N ? cut(t + 1) : m;
            vector<int> w(lp.Ap.begin() + lo, lp.Ap.begin() + hi);
            for (auto &c : chunks) for (size_t s = 0; s < c.col.size(); s++) for (int k = c.start[s], j = c.col[s]; k < c.start[s + 1]; k++) { int r = c.row[k]; if (r < lo || r >= hi) continue;
                int &q = w[r - lo]; if (q > lp.Ap[r] && lp.Ai[q - 1] == j) {
#pragma omp critical
                    if (dup.first < 0 || std::make_pair(j, r) < dup) dup = {j, r}; }
                lp.Ai[q] = j; lp.Ax[q++] = c.val[k]; } }
        if (dup.first >= 0) throw Error(path + ": column '" + string(cn.at(dup.first)) + "' has two entries in row '" + string(rn.at(nameOf(dup.second))) + "'");
        if (lp.max) { for (double &x : lp.c) x = x ? -x : 0; lp.off = -lp.off; }
        return std::move(lp);
    }
};
} // namespace detail

inline LP read(const string &path, int threads, NegUp neg) {
    auto sha = std::async(std::launch::async, sha256_file, path);
    LP lp; { detail::Parser p(threads, neg); { detail::Source s(path); vector<char> v; while (s.next(v) && p.block(v, path)); } lp = p.finish(path); }
    lp.sha = sha.get(); return lp;
}
} // namespace mps
