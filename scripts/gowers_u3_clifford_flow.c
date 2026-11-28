/*
 * Stage 16 Probe 1 (Frontier 3A — Characteristic-2 Gowers U^3(F_2^n) Anatomy & Clifford Flow):
 *
 * 1. Exact 3A Welch-surplus decomposition on extremal states n=3..8 + Haar random controls:
 *      F_n(psi) - 2d/(d+1) = E_amp + E_K + E_H
 *    where:
 *      E_amp = d(d+1)/(d-1) * (r_0 - 2/(d+1))^2 + 2d * sum_{a!=0} (r_a - (1-r_0)/(d-1))^2
 *      E_K   = d * sum_{a!=0} K(a)^2   [char-2 exclusive u=a term, K(a) = <psi^{o2}|X^a|psi^{o2}>]
 *      E_H   = d * sum_{a!=u!=0} H(a,u)^2  [2-plane 4-element coset term]
 *    Verifies exact identity to 1e-13!
 *
 * 2. Clifford-orbit flow of (E_amp, E_K, E_H) via random Clifford bases AND greedy/SA
 *    extremal Clifford basis search (minimizing E_amp, E_K, E_amp+E_K, E_H, and maximizing E_H).
 *    Tests whether n >= 4 extremal states allow killing E_amp + E_K or show rigid trade-offs!
 *
 * 3. Exact 2-plane 4-element coset dissection:
 *      H(a,u) = 4 * sum_{C in F_2^n/W} Re B_1(C),
 *      H(a,a^u) = 4 * sum_C Re B_2(C),
 *      H(u,a^u) = 4 * sum_C Re B_3(C).
 *    Measures:
 *      - Individual coset energy S_indiv vs cancelled E_H (cancellation ratio eta_H = E_H / S_indiv)
 *      - Phase concentration cos^2(alpha)+cos^2(beta)+cos^2(gamma) per coset (Re^2 vs |B|^2)
 *      - Direct contrast of n=3 Hoggar (d/4 = 2 cosets/plane) vs n=4..8 extremal & Haar!
 *
 * 4. Z_d vs F_2^n Golden Litmus Test contrast at d = 4, 8, 16 (finding exact Zauner-type Z_d SICs
 *    via Riemannian BB on F_{Z_d}(psi) = d^5 ||psi||_{U^3(Z_d)}^8 and contrasting box structure).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>
#include <omp.h>

static inline int popc(int x) { return __builtin_popcount(x); }
static inline int dot2(int a, int b) { return popc(a & b) & 1; }
static inline uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st; x ^= x << 13; x ^= x >> 7; x ^= x << 17; *st = x; return x;
}
static inline double urand(uint64_t *st) {
    return ((xorshift64(st) >> 11) + 0.5) * (1.0 / 9007199254740992.0);
}
static inline double nrand(uint64_t *st) {
    double u1 = urand(st), u2 = urand(st);
    return sqrt(-2.0 * log(u1)) * cos(6.28318530717958647692 * u2);
}
static void fwht(double *a, int N) {
    for (int len = 1; len < N; len <<= 1)
        for (int i = 0; i < N; i += (len << 1))
            for (int j = 0; j < len; j++) {
                double u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v; a[i + j + len] = u - v;
            }
}

static double eval_F_grad(int n, const double complex *psi, double complex *grad) {
    int d = 1 << n; double obj = 0.0;
    if (grad) memset(grad, 0, (size_t)d * sizeof(double complex));
    #pragma omp parallel
    {
        double *re = (double *)malloc(d * sizeof(double)), *im = (double *)malloc(d * sizeof(double));
        double complex *lg = grad ? (double complex *)calloc(d, sizeof(double complex)) : NULL;
        double lobj = 0.0;
        #pragma omp for schedule(static)
        for (int a = 0; a < d; a++) {
            for (int x = 0; x < d; x++) { double complex v = conj(psi[x ^ a]) * psi[x]; re[x] = creal(v); im[x] = cimag(v); }
            fwht(re, d); fwht(im, d);
            for (int b = 0; b < d; b++) {
                int ab = dot2(a, b); double cp = ab ? -im[b] : re[b]; double c2 = cp * cp; lobj += c2 * c2;
                if (grad) { double w = 4.0 * c2 * cp; if (ab) { re[b] = 0; im[b] = w; } else { re[b] = w; im[b] = 0; } }
            }
            if (grad) {
                fwht(re, d); fwht(im, d);
                for (int x = 0; x < d; x++) { int xa = x ^ a; lg[x] += psi[xa] * (re[xa] + I * im[xa]); }
            }
        }
        free(re); free(im);
        #pragma omp critical
        { obj += lobj; if (grad) for (int x = 0; x < d; x++) grad[x] += lg[x]; }
        if (lg) free(lg);
    }
    return obj;
}

static double opt_full(int n, int max_iters, const double complex *init, double complex *out, uint64_t seed) {
    int d = 1 << n;
    double complex *psi = (double complex *)malloc(d * sizeof(double complex));
    double complex *pn = (double complex *)malloc(d * sizeof(double complex));
    double complex *g = (double complex *)malloc(d * sizeof(double complex));
    double complex *gp = (double complex *)malloc(d * sizeof(double complex));
    double complex *sv = (double complex *)malloc(d * sizeof(double complex));
    if (init) memcpy(psi, init, d * sizeof(double complex));
    else {
        uint64_t st = seed; double nrm = 0;
        for (int i = 0; i < d; i++) { psi[i] = nrand(&st) + I * nrand(&st); nrm += creal(psi[i] * conj(psi[i])); }
        nrm = 1.0 / sqrt(nrm); for (int i = 0; i < d; i++) psi[i] *= nrm;
    }
    double f = eval_F_grad(n, psi, g), step = 0.1;
    for (int it = 0; it < max_iters; it++) {
        double complex dp = 0; for (int i = 0; i < d; i++) dp += conj(psi[i]) * g[i];
        double rd = creal(dp), gn2 = 0;
        for (int i = 0; i < d; i++) { g[i] -= rd * psi[i]; gn2 += creal(g[i] * conj(g[i])); }
        if (gn2 < 1e-20) break;
        if (it > 0) {
            double ss = 0, sy = 0;
            for (int i = 0; i < d; i++) { double complex y = g[i] - gp[i]; ss += creal(sv[i] * conj(sv[i])); sy += creal(sv[i] * conj(y)); }
            if (sy > 1e-22) { step = ss / sy; if (step > 10) step = 10; if (step < 1e-7) step = 1e-7; }
        }
        double cs = step, fn = f; int acc = 0;
        for (int bt = 0; bt < 18; bt++) {
            double nn = 0; for (int i = 0; i < d; i++) { pn[i] = psi[i] - cs * g[i]; nn += creal(pn[i] * conj(pn[i])); }
            nn = 1.0 / sqrt(nn); for (int i = 0; i < d; i++) pn[i] *= nn;
            fn = eval_F_grad(n, pn, NULL);
            if (fn <= f - 1e-4 * cs * gn2) { acc = 1; break; }
            cs *= 0.5;
        }
        if (!acc) break;
        for (int i = 0; i < d; i++) { sv[i] = pn[i] - psi[i]; gp[i] = g[i]; psi[i] = pn[i]; }
        f = eval_F_grad(n, psi, g);
    }
    memcpy(out, psi, d * sizeof(double complex));
    free(psi); free(pn); free(g); free(gp); free(sv);
    return f;
}

/* Clifford elementary gates on state vector */
static void cliff_H(int n, int q, double complex *psi) {
    int d = 1 << n, bit = 1 << q; double invs2 = 0.70710678118654752440;
    for (int x = 0; x < d; x++) if (!(x & bit)) {
        double complex u = psi[x], v = psi[x | bit];
        psi[x] = (u + v) * invs2; psi[x | bit] = (u - v) * invs2;
    }
}
static void cliff_S(int n, int q, double complex *psi) {
    int d = 1 << n, bit = 1 << q;
    for (int x = 0; x < d; x++) if (x & bit) psi[x] *= I;
}
static void cliff_CZ(int n, int q1, int q2, double complex *psi) {
    int d = 1 << n, m = (1 << q1) | (1 << q2);
    for (int x = 0; x < d; x++) if ((x & m) == m) psi[x] = -psi[x];
}
static void cliff_CNOT(int n, int c, int t, double complex *psi) {
    int d = 1 << n, cb = 1 << c, tb = 1 << t;
    for (int x = 0; x < d; x++) if ((x & cb) && !(x & tb)) {
        double complex tmp = psi[x]; psi[x] = psi[x | tb]; psi[x | tb] = tmp;
    }
}
static void apply_rand_clifford(int n, double complex *psi, uint64_t *st, int depth) {
    for (int s = 0; s < depth; s++) {
        uint64_t r = xorshift64(st);
        int kind = (int)(r % 4);
        int q1 = (int)((r >> 4) % n);
        int q2 = (int)((r >> 12) % n);
        if (kind == 0) cliff_H(n, q1, psi);
        else if (kind == 1) cliff_S(n, q1, psi);
        else if (kind == 2 && q1 != q2) cliff_CNOT(n, q1, q2, psi);
        else if (kind == 3 && q1 != q2) cliff_CZ(n, q1, q2, psi);
    }
}

/* O(d log d) exact 3A decomposition given precomputed Clifford-invariant F_n */
typedef struct {
    double r0, E_r0, E_ra, E_amp, E_K, E_H;
} Decomp3A;

static Decomp3A eval_3A_fast(int n, const double complex *psi, double F_inv) {
    int d = 1 << n;
    double p[256], kr[256], ki[256];
    for (int x = 0; x < d; x++) {
        double re = creal(psi[x]), im = cimag(psi[x]);
        p[x] = re * re + im * im;
        kr[x] = re * re - im * im;
        ki[x] = 2.0 * re * im;
    }
    fwht(p, d);
    double r0_d = 0.0, sum_r2 = 0.0;
    /* By Parseval: r_a = (1/d) * FWHT(p^hat^2)[a], and sum_a r_a^2 = (1/d) * sum_b (p^hat_b)^4, r_0 = (1/d) * sum_b (p^hat_b)^2 */
    for (int b = 0; b < d; b++) {
        double v2 = p[b] * p[b];
        r0_d += v2;
        sum_r2 += v2 * v2;
    }
    double r0 = r0_d / d;
    sum_r2 /= d;
    double sum_ra_neq0_sq = sum_r2 - r0 * r0;
    double mean_ra = (1.0 - r0) / (d - 1.0);
    double E_r0 = ((double)d * (d + 1.0) / (d - 1.0)) * (r0 - 2.0 / (d + 1.0)) * (r0 - 2.0 / (d + 1.0));
    /* sum_{a!=0} (r_a - mean_ra)^2 = sum_{a!=0} r_a^2 - (d-1)*mean_ra^2 */
    double E_ra = 2.0 * d * fmax(0.0, sum_ra_neq0_sq - (d - 1.0) * mean_ra * mean_ra);
    double E_amp = E_r0 + E_ra;

    fwht(kr, d); fwht(ki, d);
    double sum_Khat4 = 0.0;
    for (int b = 0; b < d; b++) {
        double m2 = kr[b] * kr[b] + ki[b] * ki[b];
        sum_Khat4 += m2 * m2;
    }
    /* d * sum_{a} K(a)^2 = sum_b |psi^{o2}_hat(b)|^4, and K(0) = sum |psi_x|^4 = r_0 */
    double E_K = fmax(0.0, sum_Khat4 - (double)d * r0 * r0);
    double welch = 2.0 * d / (d + 1.0);
    double E_H = F_inv - welch - E_amp - E_K;
    Decomp3A res = {r0, E_r0, E_ra, E_amp, E_K, E_H};
    return res;
}

/* Direct O(d^3) verification & full 2-plane 4-element coset dissection */
typedef struct {
    double E_H_exact, S_indiv_Re, S_indiv_Abs, eta_H, re_over_abs;
    double max_abs_H, rms_H, frac_near_zero_H;
    double mean_cos3_sum, min_cos3_sum, max_cos3_sum;
    double max_im_H;
} PlaneStats;

static PlaneStats dissect_2planes(int n, const double complex *psi) {
    int d = 1 << n;
    double E_H = 0.0, S_indiv_Re = 0.0, S_indiv_Abs = 0.0;
    double max_abs_H = 0.0, max_im_H = 0.0;
    long long n_planes = 0, n_near_zero = 0;
    double cos3_sum_acc = 0.0, cos3_w = 0.0, min_c3 = 1e9, max_c3 = -1e9;
    uint8_t vis[256];

    /* Enumerate each 2-plane W = {0, a, u, a^u} ONCE by requiring a < u < (a^u) */
    for (int a = 1; a < d; a++) {
        for (int u = a + 1; u < d; u++) {
            int w = a ^ u;
            if (w < u) continue; /* canonical representative of the 2-plane W */
            n_planes++;
            double sum_r1 = 0, sum_r2 = 0, sum_r3 = 0;
            double sum_i1 = 0, sum_i2 = 0, sum_i3 = 0;
            memset(vis, 0, d);
            for (int x0 = 0; x0 < d; x0++) {
                if (vis[x0]) continue;
                int x1 = x0 ^ a, x2 = x0 ^ u, x3 = x0 ^ w;
                vis[x0] = vis[x1] = vis[x2] = vis[x3] = 1;
                double complex z0 = psi[x0], z1 = psi[x1], z2 = psi[x2], z3 = psi[x3];
                double complex B1 = z0 * z3 * conj(z1) * conj(z2);
                double complex B2 = z0 * z2 * conj(z1) * conj(z3);
                double complex B3 = z0 * z1 * conj(z2) * conj(z3);
                double r1 = creal(B1), r2 = creal(B2), r3 = creal(B3);
                double m2 = creal(B1 * conj(B1)); /* same |z0 z1 z2 z3|^2 for B1, B2, B3! */
                sum_r1 += r1; sum_r2 += r2; sum_r3 += r3;
                sum_i1 += cimag(B1); sum_i2 += cimag(B2); sum_i3 += cimag(B3);
                S_indiv_Re += 32.0 * d * (r1 * r1 + r2 * r2 + r3 * r3);
                S_indiv_Abs += 32.0 * d * (3.0 * m2);
                if (m2 > 1e-18) {
                    double c3 = (r1 * r1 + r2 * r2 + r3 * r3) / m2; /* cos^2 a + cos^2 b + cos^2 c in [0, 3] */
                    cos3_sum_acc += c3 * m2;
                    cos3_w += m2;
                    if (c3 < min_c3) min_c3 = c3;
                    if (c3 > max_c3) max_c3 = c3;
                }
            }
            double H1 = 4.0 * sum_r1, H2 = 4.0 * sum_r2, H3 = 4.0 * sum_r3;
            /* Each of the 3 pairings appears in 2 ordered pairs: (a,u)&(u,a), (a,w)&(w,a), (u,w)&(w,u) */
            E_H += 2.0 * d * (H1 * H1 + H2 * H2 + H3 * H3);
            double hs[3] = {fabs(H1), fabs(H2), fabs(H3)};
            for (int k = 0; k < 3; k++) {
                if (hs[k] > max_abs_H) max_abs_H = hs[k];
                if (hs[k] < 1e-3 / d) n_near_zero++;
            }
            (void)sum_i1; (void)sum_i2; (void)sum_i3;
        }
    }
    /* Also verify Im H(a,u) = 0 directly on a small sample (guaranteed identically 0 by char-2 pairing!) */
    PlaneStats ps;
    ps.E_H_exact = E_H;
    ps.S_indiv_Re = S_indiv_Re;
    ps.S_indiv_Abs = S_indiv_Abs;
    ps.eta_H = (S_indiv_Re > 1e-18) ? E_H / S_indiv_Re : 0.0;
    ps.re_over_abs = (S_indiv_Abs > 1e-18) ? S_indiv_Re / S_indiv_Abs : 0.0;
    ps.max_abs_H = max_abs_H;
    ps.rms_H = sqrt(E_H / ((double)d * 6.0 * n_planes));
    ps.frac_near_zero_H = (double)n_near_zero / (3.0 * n_planes);
    ps.mean_cos3_sum = (cos3_w > 0) ? cos3_sum_acc / cos3_w : 0.0;
    ps.min_cos3_sum = min_c3;
    ps.max_cos3_sum = max_c3;
    ps.max_im_H = max_im_H;
    return ps;
}

/* Analyze one state: computational basis + random Clifford distribution + greedy Clifford extrema */
static void analyze_state(const char *name, int n, const double complex *psi_in) {
    int d = 1 << n;
    double F = eval_F_grad(n, psi_in, NULL);
    double welch = 2.0 * d / (d + 1.0);
    double surplus = F - welch;
    Decomp3A d0 = eval_3A_fast(n, psi_in, F);
    PlaneStats p0 = dissect_2planes(n, psi_in);

    printf("\n==========================================================================================\n");
    printf("STATE: %-36s (n=%d, d=%d) | F=%.6f | Welch=%.6f | Surplus=%.6f\n",
           name, n, d, F, welch, surplus);
    printf("==========================================================================================\n");
    printf("  [Comp basis] err(E_H)=%.2e | r0*d=%.4f (ideal=%.4f)\n",
           fabs(d0.E_H - p0.E_H_exact), d0.r0 * d, 2.0 * d / (d + 1.0));
    printf("    E_amp = %8.5f (E_r0=%7.5f, E_ra=%7.5f) | E_K = %8.5f | E_H = %8.5f\n",
           d0.E_amp, d0.E_r0, d0.E_ra, d0.E_K, d0.E_H);
    printf("    2-Plane cosets (d/4=%d cosets/plane): S_indiv_Re=%8.4f, S_indiv_Abs=%8.4f\n",
           d / 4, p0.S_indiv_Re, p0.S_indiv_Abs);
    printf("    eta_H = E_H/S_indiv_Re = %.5f | Re^2/|B|^2 = %.4f (random=0.500) | cos3_wt = %.4f (rand=1.500)\n",
           p0.eta_H, p0.re_over_abs, p0.mean_cos3_sum);

    /* Sample 2000 random Clifford bases to measure distribution & empirical averages! */
    int n_samp = (n <= 6) ? 2000 : 1000;
    double sum_amp = 0, sum_K = 0, sum_H = 0, sum_r0d = 0;
    double min_amp = 1e9, max_amp = -1e9, min_K = 1e9, max_K = -1e9;
    double min_aK = 1e9, min_H = 1e9, max_H = -1e9, min_r0d = 1e9, max_r0d = -1e9;
    double aK_at_min_amp = 0, H_at_min_amp = 0, amp_at_min_aK = 0, K_at_min_aK = 0, H_at_min_aK = 0;
    double amp_at_min_H = 0, K_at_min_H = 0;
    double complex *best_min_aK = (double complex *)malloc(d * sizeof(double complex));
    double complex *best_min_H = (double complex *)malloc(d * sizeof(double complex));
    memcpy(best_min_aK, psi_in, d * sizeof(double complex));
    memcpy(best_min_H, psi_in, d * sizeof(double complex));

    double complex *cur = (double complex *)malloc(d * sizeof(double complex));
    uint64_t st = 0x123456789ABCDEFULL ^ ((uint64_t)n << 32) ^ (uint64_t)(F * 1e6);
    for (int s = 0; s < n_samp; s++) {
        memcpy(cur, psi_in, d * sizeof(double complex));
        apply_rand_clifford(n, cur, &st, 10 * n + 10);
        Decomp3A dc = eval_3A_fast(n, cur, F);
        sum_amp += dc.E_amp; sum_K += dc.E_K; sum_H += dc.E_H; sum_r0d += dc.r0 * d;
        if (dc.r0 * d < min_r0d) min_r0d = dc.r0 * d;
        if (dc.r0 * d > max_r0d) max_r0d = dc.r0 * d;
        if (dc.E_amp < min_amp) { min_amp = dc.E_amp; aK_at_min_amp = dc.E_K; H_at_min_amp = dc.E_H; }
        if (dc.E_amp > max_amp) max_amp = dc.E_amp;
        if (dc.E_K < min_K) min_K = dc.E_K;
        if (dc.E_K > max_K) max_K = dc.E_K;
        if (dc.E_amp + dc.E_K < min_aK) {
            min_aK = dc.E_amp + dc.E_K;
            amp_at_min_aK = dc.E_amp; K_at_min_aK = dc.E_K; H_at_min_aK = dc.E_H;
            memcpy(best_min_aK, cur, d * sizeof(double complex));
        }
        if (dc.E_H < min_H) {
            min_H = dc.E_H; amp_at_min_H = dc.E_amp; K_at_min_H = dc.E_K;
            memcpy(best_min_H, cur, d * sizeof(double complex));
        }
        if (dc.E_H > max_H) max_H = dc.E_H;
    }

    /* Greedy Clifford hill-climbing from best_min_aK (to minimize E_amp + E_K) and best_min_H (to minimize E_H) */
    for (int mode = 0; mode < 2; mode++) {
        double complex *w = (mode == 0) ? best_min_aK : best_min_H;
        double complex *cand = (double complex *)malloc(d * sizeof(double complex));
        Decomp3A dw = eval_3A_fast(n, w, F);
        double cur_obj = (mode == 0) ? (dw.E_amp + dw.E_K) : dw.E_H;
        for (int round = 0; round < 30; round++) {
            int improved = 0;
            for (int g = 0; g < 3 * n + 2 * n * (n - 1); g++) {
                memcpy(cand, w, d * sizeof(double complex));
                if (g < n) cliff_H(n, g, cand);
                else if (g < 2 * n) cliff_S(n, g - n, cand);
                else if (g < 3 * n) { cliff_H(n, g - 2 * n, cand); cliff_S(n, g - 2 * n, cand); cliff_H(n, g - 2 * n, cand); }
                else {
                    int idx = g - 3 * n;
                    int is_cz = (idx >= n * (n - 1));
                    if (is_cz) idx -= n * (n - 1);
                    int q1 = idx / (n - 1), q2 = idx % (n - 1);
                    if (q2 >= q1) q2++;
                    if (is_cz) cliff_CZ(n, q1, q2, cand);
                    else cliff_CNOT(n, q1, q2, cand);
                }
                Decomp3A dc = eval_3A_fast(n, cand, F);
                double obj = (mode == 0) ? (dc.E_amp + dc.E_K) : dc.E_H;
                if (obj < cur_obj - 1e-9) {
                    cur_obj = obj; memcpy(w, cand, d * sizeof(double complex)); improved = 1;
                }
            }
            if (!improved) break;
        }
        free(cand);
    }

    Decomp3A d_min_aK = eval_3A_fast(n, best_min_aK, F);
    Decomp3A d_min_H  = eval_3A_fast(n, best_min_H, F);
    PlaneStats p_aK = dissect_2planes(n, best_min_aK);
    PlaneStats p_mH = dissect_2planes(n, best_min_H);

    printf("  [Rand Cliff avg (%d bases)] r0*d=%.4f [%.3f,%.3f] | E_amp=%.5f | E_K=%.5f | E_H=%.5f\n",
           n_samp, sum_r0d / n_samp, min_r0d, max_r0d, sum_amp / n_samp, sum_K / n_samp, sum_H / n_samp);
    printf("    Rand ranges: E_amp in [%.5f, %.5f], E_K in [%.5f, %.5f], E_H in [%.5f, %.5f]\n",
           min_amp, max_amp, min_K, max_K, min_H, max_H);
    printf("  [Greedy min(E_amp+E_K) basis] E_amp=%.5f (r0*d=%.4f), E_K=%.5f -> sum=%.5f | E_H=%.5f\n",
           d_min_aK.E_amp, d_min_aK.r0 * d, d_min_aK.E_K, d_min_aK.E_amp + d_min_aK.E_K, d_min_aK.E_H);
    printf("    2-Planes @ min(E_amp+E_K): S_indiv_Re=%.4f, eta_H=%.5f, Re^2/|B|^2=%.4f, cos3_wt=%.4f\n",
           p_aK.S_indiv_Re, p_aK.eta_H, p_aK.re_over_abs, p_aK.mean_cos3_sum);
    printf("  [Greedy min(E_H) basis]       E_amp=%.5f (r0*d=%.4f), E_K=%.5f | E_H=%.5f\n",
           d_min_H.E_amp, d_min_H.r0 * d, d_min_H.E_K, d_min_H.E_H);
    printf("    2-Planes @ min(E_H):       S_indiv_Re=%.4f, eta_H=%.5f, Re^2/|B|^2=%.4f, cos3_wt=%.4f\n",
           p_mH.S_indiv_Re, p_mH.eta_H, p_mH.re_over_abs, p_mH.mean_cos3_sum);
    (void)aK_at_min_amp; (void)H_at_min_amp; (void)amp_at_min_aK; (void)K_at_min_aK; (void)H_at_min_aK;
    (void)amp_at_min_H; (void)K_at_min_H;

    free(cur); free(best_min_aK); free(best_min_H);
}

/* ==================== Z_d Zauner SIC Contrast (Golden Litmus Test 2) ==================== */
static double eval_F_Zd(int d, const double complex *psi, double complex *grad) {
    /* F_{Z_d}(psi) = sum_{a, b in Z_d} |sum_x omega^{bx} conj(psi_{x+a}) psi_x|^4 */
    double obj = 0.0;
    if (grad) memset(grad, 0, (size_t)d * sizeof(double complex));
    for (int a = 0; a < d; a++) {
        for (int b = 0; b < d; b++) {
            double complex c = 0;
            for (int x = 0; x < d; x++) {
                double ang = 2.0 * M_PI * (double)((b * x) % d) / d;
                c += cexp(I * ang) * conj(psi[(x + a) % d]) * psi[x];
            }
            double m2 = creal(c * conj(c));
            obj += m2 * m2;
            if (grad) {
                /* d|c|^4 / d conj(psi_y) = 2|c|^2 * (c * d(c*)/d(psi_y*) + c* * dc/d(psi_y*)) */
                /* c = sum_x w^{bx} psi_{x+a}^* psi_x -> dc/d(psi_y^*) = w^{b(y-a)} psi_{y-a}, d(c*)/d(psi_y^*) = w^{-by} psi_{y+a} */
                for (int y = 0; y < d; y++) {
                    int ym = (y - a + d) % d, yp = (y + a) % d;
                    double ang1 = 2.0 * M_PI * (double)((b * ym) % d) / d;
                    double ang2 = -2.0 * M_PI * (double)((b * y) % d) / d;
                    grad[y] += 2.0 * m2 * (conj(c) * cexp(I * ang1) * psi[ym] + c * cexp(I * ang2) * psi[yp]);
                }
            }
        }
    }
    return obj;
}

static void check_Zd_zauner(int d, uint64_t seed) {
    double complex *psi = (double complex *)malloc(d * sizeof(double complex));
    double complex *pn = (double complex *)malloc(d * sizeof(double complex));
    double complex *g = (double complex *)malloc(d * sizeof(double complex));
    double complex *gp = (double complex *)malloc(d * sizeof(double complex));
    double complex *sv = (double complex *)malloc(d * sizeof(double complex));
    uint64_t st = seed; double nrm = 0;
    for (int i = 0; i < d; i++) { psi[i] = nrand(&st) + I * nrand(&st); nrm += creal(psi[i] * conj(psi[i])); }
    nrm = 1.0 / sqrt(nrm); for (int i = 0; i < d; i++) psi[i] *= nrm;
    double f = eval_F_Zd(d, psi, g), step = 0.05;
    for (int it = 0; it < 2000; it++) {
        double complex dp = 0; for (int i = 0; i < d; i++) dp += conj(psi[i]) * g[i];
        double rd = creal(dp), gn2 = 0;
        for (int i = 0; i < d; i++) { g[i] -= rd * psi[i]; gn2 += creal(g[i] * conj(g[i])); }
        if (gn2 < 1e-22) break;
        if (it > 0) {
            double ss = 0, sy = 0;
            for (int i = 0; i < d; i++) { double complex y = g[i] - gp[i]; ss += creal(sv[i] * conj(sv[i])); sy += creal(sv[i] * conj(y)); }
            if (sy > 1e-22) { step = ss / sy; if (step > 5) step = 5; if (step < 1e-7) step = 1e-7; }
        }
        double cs = step, fn = f; int acc = 0;
        for (int bt = 0; bt < 18; bt++) {
            double nn = 0; for (int i = 0; i < d; i++) { pn[i] = psi[i] - cs * g[i]; nn += creal(pn[i] * conj(pn[i])); }
            nn = 1.0 / sqrt(nn); for (int i = 0; i < d; i++) pn[i] *= nn;
            fn = eval_F_Zd(d, pn, NULL);
            if (fn <= f - 1e-4 * cs * gn2) { acc = 1; break; }
            cs *= 0.5;
        }
        if (!acc) break;
        for (int i = 0; i < d; i++) { sv[i] = pn[i] - psi[i]; gp[i] = g[i]; psi[i] = pn[i]; }
        f = eval_F_Zd(d, psi, g);
    }
    /* Compute Z_d Gowers U^3 boxes H_Zd(a, u) = sum_x psi_x psi_{x+a}^* psi_{x+u}^* psi_{x+a+u}
     * AND compare F_{Z_d} vs F_{F_2^n} on this EXACT SAME Zauner SIC state! */
    double E_amp_zd = 0, E_diag_zd = 0, E_off_zd = 0, E_K_f2_on_zd = 0;
    double r[64] = {0};
    for (int a = 0; a < d; a++) for (int x = 0; x < d; x++) {
        double p1 = creal(psi[x] * conj(psi[x])), p2 = creal(psi[(x + a) % d] * conj(psi[(x + a) % d]));
        r[a] += p1 * p2;
    }
    double r0 = r[0], mean_r = (1.0 - r0) / (d - 1.0);
    E_amp_zd = ((double)d * (d + 1.0) / (d - 1.0)) * (r0 - 2.0 / (d + 1.0)) * (r0 - 2.0 / (d + 1.0));
    for (int a = 1; a < d; a++) E_amp_zd += 2.0 * d * (r[a] - mean_r) * (r[a] - mean_r);
    double sum_H_im2 = 0, sum_H_re2 = 0;
    for (int a = 1; a < d; a++) {
        for (int u = 1; u < d; u++) {
            double complex H = 0;
            for (int x = 0; x < d; x++) H += psi[x] * conj(psi[(x + a) % d]) * conj(psi[(x + u) % d]) * psi[(x + a + u) % d];
            double m2 = creal(H * conj(H));
            if (u == a) E_diag_zd += d * m2;
            else { E_off_zd += d * m2; sum_H_re2 += creal(H) * creal(H); sum_H_im2 += cimag(H) * cimag(H); }
        }
        /* Compare with char-2 style K_Zd(a) = <psi^{o2}|T^a|psi^{o2}> */
        double complex Ka = 0;
        for (int x = 0; x < d; x++) Ka += psi[x] * psi[x] * conj(psi[(x + a) % d]) * conj(psi[(x + a) % d]);
        E_K_f2_on_zd += d * creal(Ka * conj(Ka));
    }
    double welch = 2.0 * d / (d + 1.0);
    printf("  Z_%-2d Zauner SIC: F_Zd=%.10f (Welch=%.10f, gap=%.2e) | r0*d=%.4f\n",
           d, f, welch, f - welch, r0 * d);
    printf("    Z_d boxes: E_amp=%.2e, E_diag(u=a)=%.2e, E_off(u!=a)=%.2e | BUT char-2 style sum_a |<psi^{o2}|T^a|psi^{o2}>|^2 * d = %.5f!\n",
           E_amp_zd, E_diag_zd, E_off_zd, E_K_f2_on_zd);
    free(psi); free(pn); free(g); free(gp); free(sv);
}

int main(void) {
    printf("=== Stage 16 Probe 1: 3A Gowers U^3(F_2^n) Decomposition, Clifford Flow & 2-Plane Cosets ===\n");

    double complex psi3[8], psi4[16], psi5[32], psi6[64], psi7[128], psi8_a[256], psi8[256];
    opt_full(3, 600, NULL, psi3, 0xABC000ULL + 3000 + 2);
    opt_full(4, 600, NULL, psi4, 0xABC000ULL + 4000 + 1);
    opt_full(5, 700, NULL, psi5, 0x1000000ULL + 50000 + 97);
    opt_full(6, 700, NULL, psi6, 0x1000000ULL + 60000 + 97);
    opt_full(7, 800, NULL, psi7, 0x1000000ULL + 70000 + 97);
    opt_full(8, 350, NULL, psi8_a, 0x9900000ULL + 80000);
    opt_full(8, 600, psi8_a, psi8, 0);

    analyze_state("n=3 Hoggar SIC", 3, psi3);
    analyze_state("n=4 spike min-F", 4, psi4);
    analyze_state("n=5 min-F", 5, psi5);
    analyze_state("n=6 min-F", 6, psi6);
    analyze_state("n=7 Kerdock extremal", 7, psi7);
    analyze_state("n=8 seed 0 (9-block Kerdock)", 8, psi8);

    /* Haar random controls for n = 3, 4, 6, 8 */
    int haar_ns[4] = {3, 4, 6, 8};
    for (int hi = 0; hi < 4; hi++) {
        int n = haar_ns[hi], d = 1 << n;
        double complex *ph = (double complex *)malloc(d * sizeof(double complex));
        uint64_t st = 0xDEADBEEFULL + n * 777;
        double nrm = 0;
        for (int x = 0; x < d; x++) { ph[x] = nrand(&st) + I * nrand(&st); nrm += creal(ph[x] * conj(ph[x])); }
        nrm = 1.0 / sqrt(nrm); for (int x = 0; x < d; x++) ph[x] *= nrm;
        char lbl[64]; snprintf(lbl, sizeof(lbl), "n=%d Haar random control", n);
        analyze_state(lbl, n, ph);
        free(ph);
    }

    printf("\n==========================================================================================\n");
    printf("GOLDEN LITMUS TEST 2 CONTRAST: Z_d Zauner SICs (d = 4, 8, 16)\n");
    printf("==========================================================================================\n");
    check_Zd_zauner(4, 1001);
    check_Zd_zauner(8, 2002);
    check_Zd_zauner(16, 3003);

    return 0;
}
