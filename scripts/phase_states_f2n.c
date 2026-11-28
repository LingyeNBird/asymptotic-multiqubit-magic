/*
 * Stage 16 Probe 4 (3A Diagnostic):
 * 1. For constant-amplitude PHASE STATES psi_x = (1/sqrt(d)) e^{i theta_x} on F_2^n (n = 2..7),
 *    F_n(psi_theta) = (2 - 1/d) + E_K(theta) + E_H(theta).
 *    Optimize theta in [0, 2pi)^d to minimize F_n(psi_theta) -> determine min (E_K + E_H) for phase states!
 *    (Recall: on Z_p for odd prime p >= 5, Alltop cubic hits E_K + E_H = 0 identically!
 *     What happens on F_2^n at n = 2, 3, 4, 5, 6, 7?!)
 * 2. Inspect the exact distribution of H(a, u)^2 across ALL 2-planes W of n = 4, 5, 6, 7, 8 extremal states:
 *    Is E_H concentrated in a few outlier 2-planes, or spread uniformly as a bulk floor across all 2-planes?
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
    #pragma omp parallel if (d >= 64)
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

/* Optimize constant-amplitude phase state psi_x = (1/sqrt(d)) e^{i theta_x} via BB on torus T^d */
static double opt_phase_state(int n, int max_iters, double *th_out, double *EK_out, double *EH_out, uint64_t seed) {
    int d = 1 << n; double invs = 1.0 / sqrt((double)d);
    double *th = (double *)malloc(d * sizeof(double));
    double *thn = (double *)malloc(d * sizeof(double));
    double *g = (double *)malloc(d * sizeof(double));
    double *gp = (double *)malloc(d * sizeof(double));
    double *sv = (double *)malloc(d * sizeof(double));
    double complex *psi = (double complex *)malloc(d * sizeof(double complex));
    double complex *gc = (double complex *)malloc(d * sizeof(double complex));
    uint64_t st = seed;
    for (int x = 0; x < d; x++) { th[x] = 2.0 * M_PI * urand(&st); psi[x] = invs * cexp(I * th[x]); }

    double f = eval_F_grad(n, psi, gc);
    /* dF/d(theta_x) = 2 * Re(conj(gc_x) * i * psi_x) = 2 * Im(gc_x * conj(psi_x))! Wait: check sign!
     * If dF = 2 Re(conj(gc) dpsi) and dpsi = i psi dth, then 2 Re(conj(gc) i psi) = -2 Im(conj(gc) psi) = +2 Im(gc conj(psi)).
     * Wait: in eval_F_grad, g_x = dF/d(psi_x^*), so dF = 2 Re(g_x dpsi_x^*) = 2 Re(g_x (-i psi_x^*) dth) = +2 Im(g_x psi_x^*) dth! */
    for (int x = 0; x < d; x++) g[x] = 2.0 * cimag(gc[x] * conj(psi[x]));
    double step = 0.2;
    for (int it = 0; it < max_iters; it++) {
        double gn2 = 0; for (int x = 0; x < d; x++) gn2 += g[x] * g[x];
        if (gn2 < 1e-20) break;
        if (it > 0) {
            double ss = 0, sy = 0;
            for (int x = 0; x < d; x++) { double y = g[x] - gp[x]; ss += sv[x] * sv[x]; sy += sv[x] * y; }
            if (sy > 1e-22) { step = ss / sy; if (step > 10) step = 10; if (step < 1e-7) step = 1e-7; }
        }
        double cs = step, fn = f; int acc = 0;
        for (int bt = 0; bt < 18; bt++) {
            for (int x = 0; x < d; x++) { thn[x] = th[x] - cs * g[x]; psi[x] = invs * cexp(I * thn[x]); }
            fn = eval_F_grad(n, psi, NULL);
            if (fn <= f - 1e-4 * cs * gn2) { acc = 1; break; }
            cs *= 0.5;
        }
        if (!acc) break;
        for (int x = 0; x < d; x++) { sv[x] = thn[x] - th[x]; gp[x] = g[x]; th[x] = thn[x]; }
        f = eval_F_grad(n, psi, gc);
        for (int x = 0; x < d; x++) g[x] = 2.0 * cimag(gc[x] * conj(psi[x]));
    }
    /* Compute exact E_K and E_H */
    double kr[256], ki[256];
    for (int x = 0; x < d; x++) { double complex z2 = psi[x] * psi[x]; kr[x] = creal(z2); ki[x] = cimag(z2); }
    fwht(kr, d); fwht(ki, d);
    double sk4 = 0; for (int b = 0; b < d; b++) { double m2 = kr[b] * kr[b] + ki[b] * ki[b]; sk4 += m2 * m2; }
    double EK = sk4 - 1.0 / d;
    double EH = f - (2.0 - 1.0 / d) - EK;
    if (EK_out) *EK_out = EK;
    if (EH_out) *EH_out = EH;
    if (th_out) memcpy(th_out, th, d * sizeof(double));
    free(th); free(thn); free(g); free(gp); free(sv); free(psi); free(gc);
    return f;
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

static int cmp_desc(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (db > da) - (db < da);
}

static void inspect_H_distribution(const char *tag, int n, const double complex *psi) {
    int d = 1 << n;
    long long max_entries = (long long)(d - 1) * (d - 2) / 2;
    double *h2 = (double *)malloc((size_t)max_entries * sizeof(double));
    long long cnt = 0;
    double sum = 0.0, sum4 = 0.0;
    uint8_t vis[256];
    for (int a = 1; a < d; a++) for (int u = a + 1; u < d; u++) {
        int w = a ^ u; if (w < u) continue;
        double r1 = 0, r2 = 0, r3 = 0;
        memset(vis, 0, d);
        for (int x0 = 0; x0 < d; x0++) if (!vis[x0]) {
            int x1 = x0 ^ a, x2 = x0 ^ u, x3 = x0 ^ w;
            vis[x0] = vis[x1] = vis[x2] = vis[x3] = 1;
            double complex z0 = psi[x0], z1 = psi[x1], z2 = psi[x2], z3 = psi[x3];
            r1 += creal(z0 * z3 * conj(z1) * conj(z2));
            r2 += creal(z0 * z2 * conj(z1) * conj(z3));
            r3 += creal(z0 * z1 * conj(z2) * conj(z3));
        }
        double v1 = 32.0 * d * r1 * r1, v2 = 32.0 * d * r2 * r2, v3 = 32.0 * d * r3 * r3;
        h2[cnt++] = v1; h2[cnt++] = v2; h2[cnt++] = v3;
        sum += v1 + v2 + v3;
        sum4 += v1 * v1 + v2 * v2 + v3 * v3;
    }
    qsort(h2, (size_t)cnt, sizeof(double), cmp_desc);
    double top1pct = 0, top10pct = 0, top50pct = 0;
    long long k1 = (cnt / 100 > 0) ? cnt / 100 : 1, k10 = (cnt / 10 > 0) ? cnt / 10 : 1, k50 = cnt / 2;
    for (long long i = 0; i < cnt; i++) {
        if (i < k1) top1pct += h2[i];
        if (i < k10) top10pct += h2[i];
        if (i < k50) top50pct += h2[i];
    }
    double eff_frac = (sum * sum / sum4) / (double)cnt; /* participation ratio of H(a,u)^2 across all pairs! (Gaussian chi^2_1 = 1/3 = 0.333) */
    printf("  %-24s (n=%d, %6lld pairs): E_H=%7.4f | PR_frac=%.4f (Gauss=0.333) | top1%%=%.1f%% top10%%=%.1f%% top50%%=%.1f%%\n",
           tag, n, cnt, sum, eff_frac, 100.0 * top1pct / sum, 100.0 * top10pct / sum, 100.0 * top50pct / sum);
    free(h2);
}

int main(void) {
    printf("=== Stage 16 Probe 4: Phase-State Minimum (E_K + E_H) & 2-Plane H(a,u)^2 Distribution ===\n\n");
    printf("[Part 1] Constant-amplitude phase states psi_x = (1/sqrt(d)) e^{i theta_x} (F_n = 2 - 1/d + E_K + E_H):\n");
    int restarts[6] = {20, 20, 15, 10, 6, 4};
    int iters[6]    = {400, 400, 400, 350, 300, 250};
    for (int n = 2; n <= 7; n++) {
        int d = 1 << n;
        double best_F = 1e9, best_EK = 0, best_EH = 0;
        for (int r = 0; r < restarts[n - 2]; r++) {
            double ek, eh;
            double F = opt_phase_state(n, iters[n - 2], NULL, &ek, &eh, 0x314159ULL + n * 10000 + r * 97);
            if (F < best_F) { best_F = F; best_EK = ek; best_EH = eh; }
        }
        printf("  n=%d (d=%3d): min F_phase = %.6f (MUB=2-1/d=%.6f) | gap = %.6f (E_K=%.6f, E_H=%.6f)\n",
               n, d, best_F, 2.0 - 1.0 / d, best_F - (2.0 - 1.0 / d), best_EK, best_EH);
        fflush(stdout);
    }

    printf("\n[Part 2] Distribution of 2-plane energy H(a,u)^2 across all (d-1)(d-2)/2 unordered pairs:\n");
    double complex psi4[16], psi5[32], psi6[64], psi7[128], psi8a[256], psi8[256];
    opt_full(4, 500, NULL, psi4, 0xABC000ULL + 4000 + 1);
    opt_full(5, 600, NULL, psi5, 0x1000000ULL + 50000 + 97);
    opt_full(6, 600, NULL, psi6, 0x1000000ULL + 60000 + 97);
    opt_full(7, 700, NULL, psi7, 0x1000000ULL + 70000 + 97);
    opt_full(8, 350, NULL, psi8a, 0x9900000ULL + 80000);
    opt_full(8, 450, psi8a, psi8, 0);

    inspect_H_distribution("n=4 spike min-F", 4, psi4);
    inspect_H_distribution("n=5 min-F", 5, psi5);
    inspect_H_distribution("n=6 min-F", 6, psi6);
    inspect_H_distribution("n=7 Kerdock extremal", 7, psi7);
    inspect_H_distribution("n=8 seed 0 (9-blk Kerd)", 8, psi8);

    double complex ph8[256]; uint64_t st = 0xDEADBEEF; double nrm = 0;
    for (int x = 0; x < 256; x++) { ph8[x] = nrand(&st) + I * nrand(&st); nrm += creal(ph8[x] * conj(ph8[x])); }
    nrm = 1.0 / sqrt(nrm); for (int x = 0; x < 256; x++) ph8[x] *= nrm;
    inspect_H_distribution("n=8 Haar control", 8, ph8);

    return 0;
}
