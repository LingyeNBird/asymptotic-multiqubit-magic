#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static inline int popc(int x) { return __builtin_popcount(x); }

/* Canonical RREF of t=8 subspace T subset F_2^8 x F_2^8 (16-bit vectors) */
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
static int find_orb8(Sub8 T) {
    Sig8 s; compute_sig8(T, &s);
    for (int i = 0; i < n_orb8; i++) if (memcmp(&s, &sig8[i], sizeof(Sig8)) == 0) return i;
    orb8[n_orb8] = T; sig8[n_orb8] = s; return n_orb8++;
}
static uint8_t all_perms[40320][8]; static int n_perms = 0;
static void gen_perms(uint8_t cur[8], int used, int pos) {
    if (pos == 8) { memcpy(all_perms[n_perms++], cur, 8); return; }
    for (int i = 0; i < 8; i++) if (!(used & (1<<i))) { cur[pos] = i; gen_perms(cur, used|(1<<i), pos+1); }
}

/* Basis of V_8 = E_8 / <1^8>: represent [x] by the unique x in E_8 with bit 0 = 0 and bit 7 = parity(x[1..6]) -> wait:
 * Just pick representatives x in E_8 with bit 0 = 0 (since 1^8 flips bit 0!).
 * Wait: x in E_8 with bit 0 = 0 has bits 1..7 with even weight! There are 2^6 = 64 of them!
 * Let's encode v in 0..63 -> 8-bit x in E_8 with bit 0 = 0:
 * bits 1..6 = v (6 bits), bit 7 = parity(v)! */
static inline uint8_t v2x(int v) {
    int p = popc(v) & 1;
    return (uint8_t)((p << 7) | (v << 1));
}
static inline int x2v(uint8_t x) {
    if (x & 1) x ^= 0xFF;
    return (x >> 1) & 0x3F;
}
static int qk_val(int v, int k_cut) {
    uint8_t x = v2x(v);
    uint8_t hi = (uint8_t)(((1u<<k_cut)-1u)<<(8-k_cut));
    int wL = popc(x & ~hi), wH = popc(x & hi);
    return (((wL - wH) >> 1) & 1);
}
static int b_val(int u, int v) {
    return popc(v2x(u) & v2x(v)) & 1;
}

/* Enumerate ALL Lagrangians of kernel dim j in (V_8, q_k) by generating the orthogonal group O(V_8, q_k)
 * on basis vectors e_0..e_5 (v = 1, 2, 4, 8, 16, 32)! */
static int qtab[64], btab[64][64];

static int count_orb_j(int k_cut, int j_dim, long long cnt[13]) {
    memset(cnt, 0, 13 * sizeof(long long));
    for (int v = 0; v < 64; v++) qtab[v] = qk_val(v, k_cut);
    for (int u = 0; u < 64; u++) for (int v = 0; v < 64; v++) btab[u][v] = b_val(u, v);

    /* Find all totally singular subspaces of dim j_dim (as sorted basis tuples -> canonical mask of elements) */
    uint64_t subs[256]; int nsub = 0;
    int sub_basis[256][4];
    if (j_dim == 0) {
        subs[0] = 1ULL; nsub = 1;
    } else {
        /* recursive enumeration */
        int cur[4];
        void rec(int depth, uint64_t span_mask) {
            if (depth == j_dim) {
                for (int i = 0; i < nsub; i++) if (subs[i] == span_mask) return;
                subs[nsub] = span_mask;
                for (int i = 0; i < j_dim; i++) sub_basis[nsub][i] = cur[i];
                nsub++; return;
            }
            for (int v = 1; v < 64; v++) {
                if (qtab[v] != 0) continue;
                if ((span_mask >> v) & 1) continue;
                int ok = 1;
                for (int i = 0; i < depth; i++) if (btab[v][cur[i]]) { ok = 0; break; }
                if (!ok) continue;
                cur[depth] = v;
                uint64_t nmask = span_mask;
                for (int u = 0; u < 64; u++) if ((span_mask >> u) & 1) nmask |= (1ULL << (u ^ v));
                rec(depth + 1, nmask);
            }
        }
        rec(0, 1ULL);
    }

    /* For each pair (L, R) in subs x subs, enumerate all isometries L^perp/L -> R^perp/R!
     * Wait: for j_dim = 0, nsub = 1, enumerating all 51840 isometries of V_8 is fast by backtracking on 6 basis vectors! */
    long long total = 0;
    for (int li = 0; li < nsub; li++) {
        /* Build quotient basis of L^perp / L (dim = 6 - 2*j_dim) */
        int qdim = 6 - 2 * j_dim;
        uint64_t Lmask = subs[li];
        int Lperp_list[64], nLp = 0;
        for (int v = 0; v < 64; v++) {
            int ok = 1; for (int i = 0; i < j_dim; i++) if (btab[v][sub_basis[li][i]]) { ok = 0; break; }
            if (ok) Lperp_list[nLp++] = v;
        }
        int Lb[6], nLb = 0; uint64_t curL = Lmask;
        for (int idx = 0; idx < nLp && nLb < qdim; idx++) {
            int v = Lperp_list[idx];
            if ((curL >> v) & 1) continue;
            Lb[nLb++] = v;
            uint64_t nm = curL;
            for (int u = 0; u < 64; u++) if ((curL >> u) & 1) nm |= (1ULL << (u ^ v));
            curL = nm;
        }
        for (int ri = 0; ri < nsub; ri++) {
            uint64_t Rmask = subs[ri];
            /* Canonical coset representatives of R^perp / R */
            int Rreps[64], nR = 0;
            uint64_t seenR = 0;
            for (int v = 0; v < 64; v++) {
                if ((seenR >> v) & 1) continue;
                int ok = 1; for (int i = 0; i < j_dim; i++) if (btab[v][sub_basis[ri][i]]) { ok = 0; break; }
                if (!ok) continue;
                Rreps[nR++] = v;
                for (int u = 0; u < 64; u++) if ((Rmask >> u) & 1) seenR |= (1ULL << (v ^ u));
            }
            /* Backtrack isometries phi: Lb[0..qdim-1] -> Rreps */
            int img[6];
            void iso_rec(int d) {
                if (d == qdim) {
                    /* Build Sub8 T from L, R, and (Lb[i], img[i]) + (1^8, 0) + (0, 1^8) */
                    uint16_t vecs[16]; int nv = 0;
                    vecs[nv++] = 0xFF00; vecs[nv++] = 0x00FF;
                    for (int i = 0; i < j_dim; i++) {
                        vecs[nv++] = ((uint16_t)v2x(sub_basis[li][i]) << 8);
                        vecs[nv++] = v2x(sub_basis[ri][i]);
                    }
                    for (int i = 0; i < qdim; i++) {
                        vecs[nv++] = ((uint16_t)v2x(Lb[i]) << 8) | v2x(img[i]);
                    }
                    Sub8 T = rref8(vecs, nv);
                    Sub8 S = tauk_sub(T, k_cut);
                    int o = find_orb8(S);
                    cnt[o]++;
                    total++;
                    return;
                }
                int lv = Lb[d];
                for (int k = 0; k < nR; k++) {
                    int rv = Rreps[k];
                    if (rv == 0) continue;
                    if (qtab[rv] != qtab[lv]) continue;
                    int ok = 1;
                    for (int prev = 0; prev < d; prev++) {
                        if (btab[rv][img[prev]] != btab[lv][Lb[prev]]) { ok = 0; break; }
                    }
                    if (!ok) continue;
                    img[d] = rv;
                    iso_rec(d + 1);
                }
            }
            iso_rec(0);
        }
    }
    return (int)total;
}

int main(void) {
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
                int c = find_orb8(W); if (c >= cn) { ch = 1; cn = n_orb8; }
            }
        }
    }
    printf("Built %d Sym^8 orbits.\n", n_orb8);
    for (int k_cut = 2; k_cut <= 4; k_cut += 2) {
        int nu = (k_cut == 2) ? 2 : 3;
        printf("\n=== t=8, tau_%d: EXACT Sym^8 orbit decomposition of tau_k(M_j) ===\n", k_cut);
        for (int j = 0; j <= nu; j++) {
            long long cnt[13];
            int tot = count_orb_j(k_cut, j, cnt);
            printf("  j=%d (|L_j|=%d):", j, tot);
            for (int a = 0; a < 13; a++) if (cnt[a]) printf(" orb[%d]:%lld", a, cnt[a]);
            printf("\n");
        }
    }
    return 0;
}
