/*
 * Stage 13 Probe B2: FULL GNW t = 8 PPT SDP including ALL FOUR partial transposes:
 *                    (Sym^8 >= 0, tau_1 >= 0, tau_2 >= 0, tau_3 >= 0, tau_4 >= 0)
 *                    at d = 4, 8, 16 (n=4), 32 (n=5), 64 (n=6)!
 *
 * Triggered by Probe B's discovery that at the tau_2+3+4 optimum, tau_1 was violated by
 * -2.23e-2 at d=16 (n=4) and -6.34e-3 at d=32 (n=5)!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

static inline int popc(int x) { return __builtin_popcount(x); }
typedef struct { uint16_t r[8]; } Sub8;

static Sub8 rref8(const uint16_t *vecs, int nv) {
    uint16_t rows[16]; for (int i = 0; i < nv; i++) rows[i] = vecs[i];
    int r = 0;
    for (int col = 15; col >= 0 && r < nv; col--) {
        int piv = -1; for (int i = r; i < nv; i++) if ((rows[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        uint16_t tmp = rows[r]; rows[r] = rows[piv]; rows[piv] = tmp;
        for (int i = 0; i < nv; i++) if (i != r && ((rows[i] >> col) & 1)) rows[i] ^= rows[r];
        r++;
    }
    Sub8 out; for (int i = 0; i < 8; i++) out.r[i] = (i < r) ? rows[i] : 0;
    return out;
}
static inline uint8_t perm_byte(uint8_t x, const uint8_t p[8]) {
    uint8_t nx = 0; for (int i = 0; i < 8; i++) if ((x >> i) & 1) nx |= (1u << p[i]); return nx;
}
static Sub8 left_perm_sub(Sub8 s, const uint8_t p[8]) {
    uint16_t v[8]; for (int i = 0; i < 8; i++) v[i] = ((uint16_t)perm_byte(s.r[i]>>8, p)<<8)|(s.r[i]&0xFF);
    return rref8(v, 8);
}
static Sub8 lr_perm_sub(Sub8 s, const uint8_t pl[8], const uint8_t pr[8]) {
    uint16_t v[8]; for (int i = 0; i < 8; i++) v[i] = ((uint16_t)perm_byte(s.r[i]>>8, pl)<<8)|perm_byte(s.r[i]&0xFF, pr);
    return rref8(v, 8);
}
static Sub8 transpose_sub(Sub8 s) {
    uint16_t v[8]; for (int i = 0; i < 8; i++) v[i] = ((s.r[i]&0xFF)<<8)|(s.r[i]>>8);
    return rref8(v, 8);
}
static Sub8 tauk_sub(Sub8 s, int k) {
    uint8_t hi = (uint8_t)(((1u<<k)-1u)<<(8-k)), lo = (uint8_t)(~hi);
    uint16_t v[8];
    for (int i = 0; i < 8; i++) {
        uint8_t x = s.r[i]>>8, y = s.r[i]&0xFF;
        v[i] = ((uint16_t)((x&lo)|(y&hi))<<8)|((y&lo)|(x&hi));
    }
    return rref8(v, 8);
}
static Sub8 compose_sub(Sub8 U, Sub8 V, int *out_k) {
    uint32_t mat[8];
    for (int bit = 0; bit < 8; bit++) {
        uint32_t row = 0;
        for (int i = 0; i < 8; i++) if ((U.r[i]>>bit)&1) row |= (1u<<i);
        for (int j = 0; j < 8; j++) if ((V.r[j]>>(8+bit))&1) row |= (1u<<(8+j));
        mat[bit] = row;
    }
    int piv_col[8], is_piv[16] = {0}, r = 0;
    for (int col = 0; col < 16 && r < 8; col++) {
        int p = -1; for (int i = r; i < 8; i++) if ((mat[i]>>col)&1) { p = i; break; }
        if (p == -1) continue;
        uint32_t t = mat[r]; mat[r] = mat[p]; mat[p] = t;
        for (int i = 0; i < 8; i++) if (i != r && ((mat[i]>>col)&1)) mat[i] ^= mat[r];
        piv_col[r] = col; is_piv[col] = 1; r++;
    }
    uint16_t out_vecs[16]; int n_null = 0;
    for (int col = 0; col < 16; col++) {
        if (is_piv[col]) continue;
        uint32_t sol = (1u<<col);
        for (int i = 0; i < r; i++) if ((mat[i]>>col)&1) sol |= (1u<<piv_col[i]);
        uint8_t x = 0, z = 0;
        for (int i = 0; i < 8; i++) if ((sol>>i)&1) x ^= (U.r[i]>>8);
        for (int j = 0; j < 8; j++) if ((sol>>(8+j))&1) z ^= (V.r[j]&0xFF);
        out_vecs[n_null++] = ((uint16_t)x<<8)|z;
    }
    *out_k = n_null - 8;
    return rref8(out_vecs, n_null);
}
static int dim_inter_perm(Sub8 T, const uint8_t p[8]) {
    uint8_t rows[8]; for (int i = 0; i < 8; i++) rows[i] = (T.r[i]&0xFF)^perm_byte(T.r[i]>>8, p);
    int r = 0;
    for (int col = 0; col < 8 && r < 8; col++) {
        int piv = -1; for (int i = r; i < 8; i++) if ((rows[i]>>col)&1) { piv = i; break; }
        if (piv == -1) continue;
        uint8_t t = rows[r]; rows[r] = rows[piv]; rows[piv] = t;
        for (int i = r+1; i < 8; i++) if ((rows[i]>>col)&1) rows[i] ^= rows[r];
        r++;
    }
    return 8 - r;
}

static void sym_eigs_fast(int n, const double *Ain, double *d_out, double *V_out) {
    double *z = (double *)malloc((size_t)n * n * sizeof(double));
    double *e = (double *)calloc(n, sizeof(double));
    double scale = 0.0;
    for (int i = 0; i < n * n; i++) if (fabs(Ain[i]) > scale) scale = fabs(Ain[i]);
    if (scale == 0.0) scale = 1.0;
    double inv_s = 1.0 / scale;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) z[i * n + j] = 0.5 * (Ain[i * n + j] + Ain[j * n + i]) * inv_s;

    for (int i = n - 1; i >= 1; i--) {
        int l = i - 1; double h = 0.0, sc = 0.0;
        if (l > 0) {
            for (int k = 0; k <= l; k++) sc += fabs(z[i * n + k]);
            if (sc == 0.0) e[i] = z[i * n + l];
            else {
                for (int k = 0; k <= l; k++) { z[i * n + k] /= sc; h += z[i * n + k] * z[i * n + k]; }
                double f = z[i * n + l], g = (f >= 0.0) ? -sqrt(h) : sqrt(h);
                e[i] = sc * g; h -= f * g; z[i * n + l] = f - g; f = 0.0;
                for (int j = 0; j <= l; j++) {
                    if (V_out) z[j * n + i] = z[i * n + j] / h;
                    g = 0.0;
                    for (int k = 0; k <= j; k++) g += z[j * n + k] * z[i * n + k];
                    for (int k = j + 1; k <= l; k++) g += z[k * n + j] * z[i * n + k];
                    e[j] = g / h; f += e[j] * z[i * n + j];
                }
                double hh = f / (h + h);
                for (int j = 0; j <= l; j++) {
                    f = z[i * n + j]; g = e[j] - hh * f; e[j] = g;
                    for (int k = 0; k <= j; k++) z[j * n + k] -= (f * e[k] + g * z[i * n + k]);
                }
            }
        } else e[i] = z[i * n + l];
        d_out[i] = h;
    }
    d_out[0] = 0.0; e[0] = 0.0;
    if (V_out) {
        for (int i = 0; i < n; i++) {
            int l = i - 1;
            if (d_out[i] != 0.0) {
                for (int j = 0; j <= l; j++) {
                    double g = 0.0;
                    for (int k = 0; k <= l; k++) g += z[i * n + k] * z[k * n + j];
                    for (int k = 0; k <= l; k++) z[k * n + j] -= g * z[k * n + i];
                }
            }
            d_out[i] = z[i * n + i]; z[i * n + i] = 1.0;
            for (int j = 0; j <= l; j++) z[j * n + i] = z[i * n + j] = 0.0;
        }
    } else for (int i = 0; i < n; i++) d_out[i] = z[i * n + i];

    for (int i = 1; i < n; i++) e[i - 1] = e[i];
    e[n - 1] = 0.0;
    for (int l = 0; l < n; l++) {
        int iter = 0;
        while (1) {
            int m;
            for (m = l; m < n - 1; m++) {
                double dd = fabs(d_out[m]) + fabs(d_out[m + 1]);
                if (fabs(e[m]) <= 1e-15 * dd) break;
            }
            if (m == l || ++iter > 100) break;
            double g = (d_out[l + 1] - d_out[l]) / (2.0 * e[l]);
            double r = hypot(g, 1.0);
            g = d_out[m] - d_out[l] + e[l] / (g + (g >= 0.0 ? fabs(r) : -fabs(r)));
            double s = 1.0, c = 1.0, p = 0.0; int i;
            for (i = m - 1; i >= l; i--) {
                double f = s * e[i], b = c * e[i];
                r = hypot(f, g); e[i + 1] = r;
                if (r == 0.0) { d_out[i + 1] -= p; e[m] = 0.0; break; }
                s = f / r; c = g / r; g = d_out[i + 1] - p;
                r = (d_out[i] - g) * s + 2.0 * c * b;
                p = s * r; d_out[i + 1] = g + p; g = c * r - b;
                if (V_out) for (int k = 0; k < n; k++) {
                    double f2 = z[k * n + i + 1];
                    z[k * n + i + 1] = s * z[k * n + i] + c * f2;
                    z[k * n + i] = c * z[k * n + i] - s * f2;
                }
            }
            if (r == 0.0 && i >= l) continue;
            d_out[l] -= p; e[l] = g; e[m] = 0.0;
        }
    }
    for (int i = 0; i < n - 1; i++) {
        int k = i; double p = d_out[i];
        for (int j = i + 1; j < n; j++) if (d_out[j] < p) { k = j; p = d_out[j]; }
        if (k != i) {
            d_out[k] = d_out[i]; d_out[i] = p;
            if (V_out) for (int j = 0; j < n; j++) { double t = z[j * n + i]; z[j * n + i] = z[j * n + k]; z[j * n + k] = t; }
        }
    }
    for (int i = 0; i < n; i++) d_out[i] *= scale;
    if (V_out) memcpy(V_out, z, (size_t)n * n * sizeof(double));
    free(z); free(e);
}

static uint8_t all_perms[40320][8]; static int n_perms = 0;
static void gen_perms(uint8_t cur[8], int used, int pos) {
    if (pos == 8) { memcpy(all_perms[n_perms++], cur, 8); return; }
    for (int i = 0; i < 8; i++) if (!(used & (1<<i))) { cur[pos] = i; gen_perms(cur, used|(1<<i), pos+1); }
}

typedef struct { int w[9][9]; int wL[9], wR[9]; } Sig8;
static void compute_sig8(Sub8 T, Sig8 *sig) {
    memset(sig, 0, sizeof(*sig));
    uint16_t cur = 0; sig->w[0][0] = 1; sig->wL[0] = 1; sig->wR[0] = 1;
    for (int m = 1; m < 256; m++) {
        cur ^= T.r[__builtin_ctz(m)]; uint8_t x = cur>>8, y = cur&0xFF;
        sig->w[popc(x)][popc(y)]++; if (y==0) sig->wL[popc(x)]++; if (x==0) sig->wR[popc(y)]++;
    }
}
static Sub8 build_T_code(int k, const uint8_t gens[4]) {
    uint16_t vecs[16]; int nv = 0;
    for (int i = 0; i < k; i++) vecs[nv++] = gens[i];
    for (int x = 1; x < 256; x++) {
        int ok = 1; for (int i = 0; i < k; i++) if (popc(x & gens[i]) & 1) { ok = 0; break; }
        if (ok) vecs[nv++] = ((uint16_t)x<<8)|x;
        if (nv >= 16) { Sub8 t = rref8(vecs, nv); for (int j = 0; j < 8; j++) vecs[j] = t.r[j]; nv = 8; }
    }
    return rref8(vecs, nv);
}
static Sub8 build_T_anti6(void) {
    uint8_t v = 0x3F; uint16_t vecs[8];
    for (int i = 0; i < 8; i++) { uint8_t x = 1u<<i, y = x^((popc(x&v)&1)?v:0); vecs[i] = ((uint16_t)x<<8)|y; }
    return rref8(vecs, 8);
}

static Sub8 orb8[16]; static Sig8 sig8[16]; static int n_orb8 = 0;
static long long mult8[16][16][16][9], tr8[16][9];
static int find_orb8(Sub8 T) {
    Sig8 s; compute_sig8(T, &s);
    for (int i = 0; i < n_orb8; i++) if (memcmp(&s, &sig8[i], sizeof(Sig8)) == 0) return i;
    orb8[n_orb8] = T; sig8[n_orb8] = s; return n_orb8++;
}

typedef struct { uint64_t h1, h2; } FastSig;
static inline FastSig fast_sig_k(Sub8 T, int k_cut) {
    int nlo = 8 - k_cut, nhi = k_cut;
    uint8_t hi_mask = (uint8_t)(((1u << k_cut) - 1u) << nlo);
    uint8_t lo_mask = (uint8_t)(~hi_mask);
    uint16_t wtab[1024]; memset(wtab, 0, sizeof(wtab));
    uint16_t wL[64] = {0}, wR[64] = {0};
    uint16_t cur = 0; wtab[0] = 1; wL[0] = 1; wR[0] = 1;
    uint32_t xprof[8] = {0}, yprof[8] = {0};
    int slo = nlo + 1, shi = nhi + 1;
    for (int m = 1; m < 256; m++) {
        cur ^= T.r[__builtin_ctz(m)]; uint8_t x = cur>>8, y = cur&0xFF;
        int xl = popc(x&lo_mask), xh = popc(x&hi_mask), yl = popc(y&lo_mask), yh = popc(y&hi_mask);
        wtab[((xl*shi + xh)*slo + yl)*shi + yh]++;
        if (y==0) wL[xl*shi + xh]++; if (x==0) wR[yl*shi + yh]++;
        uint32_t tag = (uint32_t)((xl<<9)|(xh<<6)|(yl<<3)|yh) * 2654435761u + 17u;
        for (int b = 0; b < 8; b++) { if ((x>>b)&1) xprof[b] += tag; if ((y>>b)&1) yprof[b] += tag; }
    }
    for (int i = 0; i < nlo; i++) for (int j = i+1; j < nlo; j++) {
        if (xprof[j] < xprof[i]) { uint32_t t = xprof[i]; xprof[i] = xprof[j]; xprof[j] = t; }
        if (yprof[j] < yprof[i]) { uint32_t t = yprof[i]; yprof[i] = yprof[j]; yprof[j] = t; }
    }
    for (int i = nlo; i < 8; i++) for (int j = i+1; j < 8; j++) {
        if (xprof[j] < xprof[i]) { uint32_t t = xprof[i]; xprof[i] = xprof[j]; xprof[j] = t; }
        if (yprof[j] < yprof[i]) { uint32_t t = yprof[i]; yprof[i] = yprof[j]; yprof[j] = t; }
    }
    uint64_t h1 = 14695981039346656037ULL, h2 = 0x9E3779B97F4A7C15ULL;
    int max_idx = slo * shi * slo * shi;
    for (int i = 0; i < max_idx; i++) if (wtab[i]) h1 = (h1 ^ ((uint64_t)i*1000003ULL + wtab[i]))*1099511628211ULL;
    for (int i = 0; i < slo * shi; i++) {
        if (wL[i]) h2 = (h2 ^ ((uint64_t)i*65537ULL + wL[i]))*1099511628211ULL;
        if (wR[i]) h2 = (h2 ^ ((uint64_t)i*131071ULL + wR[i] + 55555ULL))*1099511628211ULL;
    }
    for (int b = 0; b < 8; b++) {
        h1 = (h1 ^ ((uint64_t)xprof[b]*0xBF58476D1CE4E5B9ULL + b))*1099511628211ULL;
        h2 = (h2 ^ ((uint64_t)yprof[b]*0x94D049BB133111EBULL + b))*1099511628211ULL;
    }
    FastSig fs = {h1, h2}; return fs;
}

#define MAX_B 512
#define HT_SZ 2048
typedef struct { uint16_t w; uint8_t k; uint16_t cnt; } MEntry;

typedef struct {
    int k_cut, n_b, ngk;
    Sub8 b_rep[MAX_B]; FastSig b_sig[MAX_B]; int adj[MAX_B];
    double tau_map[13][MAX_B]; long long trB[MAX_B][9];
    MEntry **pair_list; int *pair_cnt;
} TauAlg;

static void build_tau_alg(TauAlg *A, int k_cut) {
    memset(A, 0, sizeof(*A));
    A->k_cut = k_cut; int nlo = 8 - k_cut;
    uint8_t gk[5040][8]; int ngk = 0;
    for (int pi = 0; pi < n_perms; pi++) {
        int ok = 1; for (int i = 0; i < nlo; i++) if (all_perms[pi][i] >= nlo) { ok = 0; break; }
        if (ok) memcpy(gk[ngk++], all_perms[pi], 8);
    }
    A->ngk = ngk;
    uint8_t cosk[72][8]; int nck = 0;
    for (int mask = 0; mask < 256; mask++) if (popc(mask) == k_cut) {
        int lo = 0, hi = nlo;
        for (int i = 0; i < 8; i++) { if ((mask>>i)&1) cosk[nck][hi++] = i; else cosk[nck][lo++] = i; }
        uint8_t inv[8]; for (int i = 0; i < 8; i++) inv[cosk[nck][i]] = i;
        memcpy(cosk[nck], inv, 8); nck++;
    }
    int ht_idx[HT_SZ]; for (int i = 0; i < HT_SZ; i++) ht_idx[i] = -1;
    auto int ht_ins(Sub8 T, FastSig s) {
        uint32_t sl = (uint32_t)((s.h1 ^ (s.h2 >> 17)) & (HT_SZ - 1));
        while (ht_idx[sl] != -1) { int id = ht_idx[sl]; if (A->b_sig[id].h1 == s.h1 && A->b_sig[id].h2 == s.h2) return id; sl = (sl+1)&(HT_SZ-1); }
        int id = A->n_b++; A->b_rep[id] = T; A->b_sig[id] = s; ht_idx[sl] = id; return id;
    }
    auto int ht_get(FastSig s) {
        uint32_t sl = (uint32_t)((s.h1 ^ (s.h2 >> 17)) & (HT_SZ - 1));
        while (ht_idx[sl] != -1) { int id = ht_idx[sl]; if (A->b_sig[id].h1 == s.h1 && A->b_sig[id].h2 == s.h2) return id; sl = (sl+1)&(HT_SZ-1); }
        return -1;
    }
    for (int a = 0; a < 13; a++) for (int ci = 0; ci < nck; ci++) for (int cj = 0; cj < nck; cj++) {
        Sub8 T = tauk_sub(lr_perm_sub(orb8[a], cosk[ci], cosk[cj]), k_cut);
        int id = ht_ins(T, fast_sig_k(T, k_cut));
        A->tau_map[a][id] += 1.0 / ((double)nck * nck);
    }
    int init_nb = A->n_b;
    for (int u = 0; u < init_nb; u++) { Sub8 Td = transpose_sub(A->b_rep[u]); A->adj[u] = ht_ins(Td, fast_sig_k(Td, k_cut)); }
    for (int u = init_nb; u < A->n_b; u++) { Sub8 Td = transpose_sub(A->b_rep[u]); A->adj[u] = ht_get(fast_sig_k(Td, k_cut)); }
    int nb = A->n_b;
    A->pair_list = (MEntry **)calloc((size_t)nb * nb, sizeof(MEntry *));
    A->pair_cnt = (int *)calloc((size_t)nb * nb, sizeof(int));
    #pragma omp parallel for schedule(dynamic)
    for (int u = 0; u < nb; u++) {
        uint16_t cnt[MAX_B][9];
        for (int v = 0; v < nb; v++) {
            memset(cnt, 0, sizeof(cnt));
            for (int gi = 0; gi < ngk; gi++) {
                int kd = 0; Sub8 W = compose_sub(A->b_rep[u], left_perm_sub(A->b_rep[v], gk[gi]), &kd);
                int w = ht_get(fast_sig_k(W, k_cut)); if (w >= 0) cnt[w][kd]++;
            }
            int nz = 0; for (int w = 0; w < nb; w++) for (int k = 0; k <= 8; k++) if (cnt[w][k]) nz++;
            MEntry *arr = (MEntry *)malloc(nz * sizeof(MEntry)); int p = 0;
            for (int w = 0; w < nb; w++) for (int k = 0; k <= 8; k++) if (cnt[w][k]) { arr[p].w = w; arr[p].k = k; arr[p].cnt = cnt[w][k]; p++; }
            A->pair_list[u * nb + v] = arr; A->pair_cnt[u * nb + v] = nz;
        }
    }
    #pragma omp parallel for schedule(dynamic)
    for (int u = 0; u < nb; u++) for (int gi = 0; gi < ngk; gi++) A->trB[u][dim_inter_perm(A->b_rep[u], gk[gi])]++;
}

typedef struct { int rk; double **M_r; } ConeRep;

static void build_cone_rep(const TauAlg *A, double d, int rk8, double c_irrep[13][13], ConeRep *C) {
    int nb = A->n_b;
    double dpow[9]; dpow[0] = 1.0; for (int k = 1; k <= 8; k++) dpow[k] = dpow[k-1]*d;
    double trB_val[MAX_B];
    for (int u = 0; u < nb; u++) { double v = 0; for (int k = 0; k <= 8; k++) v += A->trB[u][k]*dpow[k]; trB_val[u] = v/(double)A->ngk; }
    double *Tr2 = (double *)calloc((size_t)nb*nb, sizeof(double));
    double *G_mat = (double *)calloc((size_t)nb*nb, sizeof(double));
    #pragma omp parallel for schedule(dynamic)
    for (int u = 0; u < nb; u++) for (int v = 0; v < nb; v++) {
        double s = 0; MEntry *arr = A->pair_list[u*nb+v]; int nz = A->pair_cnt[u*nb+v];
        for (int t = 0; t < nz; t++) s += arr[t].cnt * dpow[arr[t].k] * trB_val[arr[t].w];
        Tr2[u*nb+v] = s/(double)A->ngk;
    }
    for (int u = 0; u < nb; u++) for (int v = 0; v < nb; v++) G_mat[u*nb+v] = Tr2[A->adj[u]*nb+v];
    double ge[MAX_B], *gV = (double *)malloc((size_t)nb*nb*sizeof(double));
    sym_eigs_fast(nb, G_mat, ge, gV);
    double max_g = ge[nb - 1];
    int active[MAX_B], rk = 0;
    for (int i = 0; i < nb; i++) if (ge[i] > 1e-12 * max_g) active[rk++] = i;
    double *U = (double *)malloc((size_t)nb*rk*sizeof(double));
    for (int i = 0; i < nb; i++) for (int j = 0; j < rk; j++) U[i*rk+j] = gV[i*nb+active[j]]/sqrt(ge[active[j]]);
    C->rk = rk;
    C->M_r = (double **)malloc(rk8 * sizeof(double *));
    for (int r = 0; r < rk8; r++) {
        double x_coef[MAX_B], yX[MAX_B];
        for (int u = 0; u < nb; u++) { double s = 0; for (int a = 0; a < 13; a++) s += c_irrep[r][a]*A->tau_map[a][u]; x_coef[u] = s; }
        for (int w = 0; w < nb; w++) { double s = 0; for (int a = 0; a < nb; a++) s += x_coef[a]*Tr2[a*nb+w]; yX[w] = s; }
        double *GLX = (double *)calloc((size_t)nb*nb, sizeof(double));
        #pragma omp parallel for schedule(dynamic)
        for (int v = 0; v < nb; v++) for (int u = 0; u < nb; u++) {
            double s = 0; MEntry *arr = A->pair_list[v*nb+A->adj[u]]; int nz = A->pair_cnt[v*nb+A->adj[u]];
            for (int t = 0; t < nz; t++) s += arr[t].cnt * dpow[arr[t].k] * yX[arr[t].w];
            GLX[u*nb+v] = s/(double)A->ngk;
        }
        double *tmp = (double *)calloc((size_t)nb*rk, sizeof(double));
        #pragma omp parallel for
        for (int i = 0; i < nb; i++) for (int t = 0; t < nb; t++) {
            double gv = GLX[i*nb+t]; for (int j = 0; j < rk; j++) tmp[i*rk+j] += gv * U[t*rk+j];
        }
        C->M_r[r] = (double *)calloc((size_t)rk*rk, sizeof(double));
        #pragma omp parallel for
        for (int i = 0; i < rk; i++) for (int j = 0; j < rk; j++) {
            double s = 0; for (int t = 0; t < nb; t++) s += U[t*rk+i] * tmp[t*rk+j];
            C->M_r[r][i*rk+j] = s;
        }
        free(GLX); free(tmp);
    }
    free(Tr2); free(G_mat); free(gV); free(U);
}
static void free_cone_rep(ConeRep *C, int rk8) { for (int r = 0; r < rk8; r++) free(C->M_r[r]); free(C->M_r); }

#define MAX_CUTS 1500
static double solve_dual_lp(int R, const double *F4, int K, double cuts[MAX_CUTS][13],
                            double *w_out, double *c_out) {
    int ncols = 1 + K + R, stride = ncols + 1;
    double *T = (double *)calloc((size_t)(R + 1) * stride, sizeof(double));
    int basis[16];
    for (int r = 0; r < R; r++) {
        T[r * stride + 0] = 1.0;
        for (int j = 0; j < K; j++) T[r * stride + 1 + j] = cuts[j][r];
        T[r * stride + 1 + K + r] = 1.0;
        T[r * stride + ncols] = F4[r] < 0.0 ? 0.0 : F4[r];
        basis[r] = 1 + K + r;
    }
    T[R * stride + 0] = -1.0;
    for (int piv = 0; piv < 5000; piv++) {
        int enter = -1;
        if (piv < 600) {
            double best = -1e-11;
            for (int col = 0; col < ncols; col++) if (T[R * stride + col] < best) { best = T[R * stride + col]; enter = col; }
        } else {
            for (int col = 0; col < ncols; col++) if (T[R * stride + col] < -1e-11) { enter = col; break; }
        }
        if (enter == -1) break;
        int leave = -1; double min_rat = 1e300;
        for (int r = 0; r < R; r++) {
            double a = T[r * stride + enter];
            if (a > 1e-12) {
                double rat = T[r * stride + ncols] / a;
                if (rat < min_rat - 1e-13 || (fabs(rat - min_rat) <= 1e-13 && leave != -1 && basis[r] < basis[leave])) {
                    min_rat = rat; leave = r;
                }
            }
        }
        if (leave == -1) break;
        basis[leave] = enter;
        double pv = T[leave * stride + enter];
        for (int col = 0; col <= ncols; col++) T[leave * stride + col] /= pv;
        for (int r = 0; r <= R; r++) {
            if (r == leave) continue;
            double f = T[r * stride + enter]; if (fabs(f) < 1e-18) continue;
            for (int col = 0; col <= ncols; col++) T[r * stride + col] -= f * T[leave * stride + col];
        }
    }
    double t_opt = T[R * stride + ncols];
    for (int r = 0; r < R; r++) { double wr = T[R * stride + 1 + K + r]; w_out[r] = (wr < 0.0) ? 0.0 : wr; }
    double wsum = 0.0; for (int r = 0; r < R; r++) wsum += w_out[r];
    if (wsum > 0.0) for (int r = 0; r < R; r++) w_out[r] /= wsum;
    for (int j = 0; j < K; j++) c_out[j] = 0.0;
    for (int r = 0; r < R; r++) if (basis[r] >= 1 && basis[r] <= K) { double val = T[r * stride + ncols]; c_out[basis[r] - 1] = (val < 0.0) ? 0.0 : val; }
    free(T);
    return t_opt;
}

int main(void) {
    printf("=== Stage 13 Probe B2: FULL GNW t=8 PPT SDP (Sym^8 + tau_1 + tau_2 + tau_3 + tau_4) ===\n");
    uint8_t cur[8]; gen_perms(cur, 0, 0);
    const uint8_t c_gens[8][4] = {{0},{0xF0},{0xFF},{0xF0,0x0F},{0xF0,0xCC},{0xF0,0xCC,0xAA},{0xF0,0x0F,0xCC},{0xF0,0x0F,0xCC,0xAA}};
    const int c_ks[8] = {0,1,1,2,2,3,3,4};
    for (int i = 0; i < 8; i++) find_orb8(build_T_code(c_ks[i], c_gens[i]));
    find_orb8(build_T_anti6());
    int done[16][16] = {{0}}, ch = 1;
    while (ch) {
        ch = 0; int cn = n_orb8;
        for (int a = 0; a < cn; a++) for (int b = 0; b < cn; b++) if (!done[a][b]) {
            done[a][b] = 1;
            for (int pi = 0; pi < n_perms; pi++) {
                int kd = 0; Sub8 W = compose_sub(orb8[a], left_perm_sub(orb8[b], all_perms[pi]), &kd);
                int c = find_orb8(W); if (c >= cn) { ch = 1; cn = n_orb8; } mult8[a][b][c][kd]++;
            }
        }
    }
    for (int a = 0; a < 13; a++) for (int pi = 0; pi < n_perms; pi++) tr8[a][dim_inter_perm(orb8[a], all_perms[pi])]++;

    TauAlg algs[4];
    for (int k = 1; k <= 4; k++) build_tau_alg(&algs[k - 1], k);

    double ds[3] = {16.0, 32.0, 64.0};
    for (int di = 0; di < 3; di++) {
        double d = ds[di], dpow[9]; dpow[0] = 1.0; for (int k = 1; k <= 8; k++) dpow[k] = dpow[k-1]*d;
        double trA8[13], M8[13][13][13], G8[13*13];
        for (int a = 0; a < 13; a++) { double v = 0; for (int k = 0; k <= 8; k++) v += tr8[a][k]*dpow[k]; trA8[a] = v/40320.0; }
        for (int a = 0; a < 13; a++) for (int b = 0; b < 13; b++) for (int c = 0; c < 13; c++) {
            double v = 0; for (int k = 0; k <= 8; k++) v += mult8[a][b][c][k]*dpow[k]; M8[a][b][c] = v/40320.0;
        }
        for (int a = 0; a < 13; a++) for (int b = 0; b < 13; b++) {
            double s = 0; for (int c = 0; c < 13; c++) s += M8[a][b][c]*trA8[c]; G8[a*13+b] = s;
        }
        double ge8[13], gV8[13*13]; sym_eigs_fast(13, G8, ge8, gV8);
        int act8[13], rk8 = 0; for (int i = 0; i < 13; i++) if (ge8[i] > 1e-11*ge8[12]) act8[rk8++] = i;
        double U8[13][13]; for (int i = 0; i < 13; i++) for (int j = 0; j < rk8; j++) U8[i][j] = gV8[i*13+act8[j]]/sqrt(ge8[act8[j]]);
        double R8[13*13]; memset(R8, 0, sizeof(R8));
        for (int a = 0; a < 13; a++) {
            double wa = sin((a+1)*1.234567) + 0.3*cos((a+1)*2.71828);
            for (int i = 0; i < rk8; i++) for (int j = 0; j < rk8; j++) {
                double sa = 0; for (int p = 0; p < 13; p++) for (int q = 0; q < 13; q++) {
                    double gpq = 0; for (int x = 0; x < 13; x++) gpq += M8[a][q][x]*G8[p*13+x];
                    sa += U8[p][i]*gpq*U8[q][j];
                }
                R8[i*rk8+j] += wa*sa;
            }
        }
        double re8[13], rV8[13*13]; sym_eigs_fast(rk8, R8, re8, rV8);
        double W8[13][13];
        for (int p = 0; p < 13; p++) for (int j = 0; j < rk8; j++) {
            double s = 0; for (int t = 0; t < rk8; t++) s += U8[p][t]*rV8[t*rk8+j]; W8[p][j] = s;
        }
        double c_irrep[13][13], F4_r[13];
        for (int r = 0; r < rk8; r++) {
            double cr = 0; for (int p = 0; p < 13; p++) cr += W8[p][r] * trA8[p];
            for (int p = 0; p < 13; p++) c_irrep[r][p] = W8[p][r] / cr;
            double y1 = 0; for (int p = 0; p < 13; p++) y1 += c_irrep[r][p] * G8[1*13 + p];
            F4_r[r] = d * y1;
        }

        ConeRep cones[4];
        for (int ci = 0; ci < 4; ci++) build_cone_rep(&algs[ci], d, rk8, c_irrep, &cones[ci]);

        static double cuts[MAX_CUTS][13]; static int cut_cone[MAX_CUTS]; static double c_dual[MAX_CUTS];
        double w[13], best_cert = 0.0, rel_neg[4] = {0};
        int K = 0, iters = 0;
        for (int it = 0; it < 350; it++) {
            iters = it + 1;
            solve_dual_lp(rk8, F4_r, K, cuts, w, c_dual);
            double cert = 1e9;
            for (int r = 0; r < rk8; r++) {
                double v = F4_r[r]; for (int j = 0; j < K; j++) v -= c_dual[j] * cuts[j][r];
                if (v < cert) cert = v;
            }
            if (cert > best_cert) best_cert = cert;

            double worst_rel = 0.0; int added = 0;
            for (int ci = 0; ci < 4; ci++) { /* ALL FOUR: tau_1, tau_2, tau_3, tau_4! */
                int rk = cones[ci].rk;
                double *H = (double *)calloc((size_t)rk * rk, sizeof(double));
                for (int r = 0; r < rk8; r++) if (w[r] > 0.0) {
                    const double *Mr = cones[ci].M_r[r]; double wr = w[r];
                    for (int i = 0; i < rk * rk; i++) H[i] += wr * Mr[i];
                }
                double *he = (double *)malloc(rk * sizeof(double));
                double *hV = (double *)malloc((size_t)rk * rk * sizeof(double));
                sym_eigs_fast(rk, H, he, hV);
                double max_e = fmax(fabs(he[0]), fabs(he[rk - 1]));
                double rn = (max_e > 0.0) ? (he[0] / max_e) : 0.0;
                rel_neg[ci] = rn; if (rn < worst_rel) worst_rel = rn;
                int cone_add = 0;
                for (int idx = 0; idx < rk && cone_add < 3 && K < MAX_CUTS; idx++) {
                    if (he[idx] >= -1e-10 * max_e) break;
                    double gr[13], gmax = 0.0;
                    for (int r = 0; r < rk8; r++) {
                        const double *Mr = cones[ci].M_r[r]; double g = 0.0;
                        for (int i = 0; i < rk; i++) {
                            double vi = hV[i * rk + idx], row = 0.0;
                            const double *Mrow = Mr + (size_t)i * rk;
                            for (int j = 0; j < rk; j++) row += Mrow[j] * hV[j * rk + idx];
                            g += vi * row;
                        }
                        gr[r] = g; if (fabs(g) > gmax) gmax = fabs(g);
                    }
                    if (gmax > 0.0) {
                        for (int r = 0; r < rk8; r++) cuts[K][r] = gr[r] / gmax;
                        cut_cone[K] = ci + 1; K++; added++; cone_add++;
                    }
                }
                free(H); free(he); free(hV);
            }
            if (worst_rel >= -1e-10 || added == 0 || K >= MAX_CUTS - 12) break;
        }
        double primal_F = 0.0; for (int r = 0; r < rk8; r++) primal_F += w[r] * F4_r[r];
        double welch = 2.0 * d / (d + 1.0), mub = 2.0 - 1.0 / d;
        int act_cnt[5] = {0}; double act_wt[5] = {0};
        for (int j = 0; j < K; j++) if (c_dual[j] > 1e-10) { act_cnt[cut_cone[j]]++; act_wt[cut_cone[j]] += c_dual[j]; }
        int act_irrep = 0; for (int r = 0; r < rk8; r++) if (w[r] > 1e-8) act_irrep++;

        printf("\n--- d = %2.0f (n = %d | Welch = %.8f, MUB = %.8f) ---\n", d, (int)round(log2(d)), welch, mub);
        printf("  FULL tau_1+2+3+4 | CERT_LB=%.8f | PRIMAL=%.8f | gap=%.1e | +Welch=%+.8f | vs_MUB=%+.8f | it=%d cuts=%d\n",
               best_cert, primal_F, primal_F - best_cert, best_cert - welch, best_cert - mub, iters, K);
        printf("  rel_neg: tau1=%+.2e  tau2=%+.2e  tau3=%+.2e  tau4=%+.2e\n", rel_neg[0], rel_neg[1], rel_neg[2], rel_neg[3]);
        printf("  active dual cuts (total=%d, active_irreps=%d/%d): tau1=%d (%.2f), tau2=%d (%.2f), tau3=%d (%.2f), tau4=%d (%.2f)\n",
               act_cnt[1]+act_cnt[2]+act_cnt[3]+act_cnt[4], act_irrep, rk8,
               act_cnt[1], act_wt[1], act_cnt[2], act_wt[2], act_cnt[3], act_wt[3], act_cnt[4], act_wt[4]);
        fflush(stdout);
        for (int ci = 0; ci < 4; ci++) free_cone_rep(&cones[ci], rk8);
    }
    return 0;
}
