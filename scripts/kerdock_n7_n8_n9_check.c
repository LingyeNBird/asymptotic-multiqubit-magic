/*
 * Stage 16 Probe 3b (3B Follow-up):
 * Test whether exact analytic CCKS Kerdock seeds + n=8 seed 0 + sparse-spike perturbations
 * refined directly for MAX alpha_n(psi) and MAX c_n(sigma) can beat c_7 = 1.7967 at n = 8 or n = 9!
 * Also compute alpha_tilde on n=9 (3+6) Kerdock!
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
static const int prim_poly[9] = { 0, 0b11, 0b111, 0b1011, 0b10011, 0b100101, 0b1000011, 0b10000011, 0b100011101 };
static int gf_mul(int deg, int a, int b) {
    int res = 0, mod = prim_poly[deg], hi = 1 << deg;
    while (b) { if (b & 1) res ^= a; a <<= 1; if (a & hi) a ^= mod; b >>= 1; }
    return res;
}
static int gf_tr(int deg, int a) {
    int s = 0, x = a; for (int i = 0; i < deg; i++) { s ^= x; x = gf_mul(deg, x, x); } return s & 1;
}
static void build_kerdock_mub(int m, int y, double complex *out) {
    int D = 1 << m, half = 1 << (m - 1), deg = m - 1, r = m / 2;
    if (y == half) { for (int x = 0; x < D; x++) out[x] = (x == 0) ? 1.0 : 0.0; return; }
    double inv_sD = 1.0 / sqrt((double)D);
    for (int x = 0; x < D; x++) {
        int u = x & (half - 1), t = (x >> deg) & 1;
        int yu = gf_mul(deg, y, u), acc = t ? yu : 0, p2 = yu;
        for (int j = 1; j <= r - 1; j++) { p2 = gf_mul(deg, p2, p2); acc ^= gf_mul(deg, p2, yu); }
        out[x] = (gf_tr(deg, acc) ? -1.0 : 1.0) * inv_sD;
    }
}

static void compute_c_and_tc(int n, const double complex *psi, double *c, double complex *tc) {
    int d = 1 << n;
    #pragma omp parallel if (d >= 128)
    {
        double *re = (double *)malloc(d * sizeof(double)), *im = (double *)malloc(d * sizeof(double));
        double *tre = tc ? (double *)malloc(d * sizeof(double)) : NULL;
        double *tim = tc ? (double *)malloc(d * sizeof(double)) : NULL;
        #pragma omp for schedule(static)
        for (int a = 0; a < d; a++) {
            for (int x = 0; x < d; x++) {
                double complex v = conj(psi[x ^ a]) * psi[x]; re[x] = creal(v); im[x] = cimag(v);
                if (tc) { double complex v2 = psi[x ^ a] * psi[x]; tre[x] = creal(v2); tim[x] = cimag(v2); }
            }
            fwht(re, d); fwht(im, d);
            if (tc) { fwht(tre, d); fwht(tim, d); }
            long long base = (long long)a << n;
            for (int b = 0; b < d; b++) {
                int ab = dot2(a, b);
                c[base | b] = ab ? -im[b] : re[b];
                if (tc) tc[base | b] = ab ? 0.0 : (tre[b] + I * tim[b]);
            }
        }
        free(re); free(im); if (tre) free(tre); if (tim) free(tim);
    }
}

static void build_S(int n, const int8_t *sgn, double *Sr, double *Si) {
    int d = 1 << n;
    #pragma omp parallel if (d >= 128)
    {
        double *re = (double *)malloc(d * sizeof(double)), *im = (double *)malloc(d * sizeof(double));
        #pragma omp for schedule(static)
        for (int a = 0; a < d; a++) {
            long long base = (long long)a << n;
            for (int b = 0; b < d; b++) {
                double s = (double)sgn[base | b];
                if (dot2(a, b)) { re[b] = 0; im[b] = s; } else { re[b] = s; im[b] = 0; }
            }
            fwht(re, d); fwht(im, d);
            for (int x = 0; x < d; x++) { size_t pos = (size_t)(x ^ a) * d + x; Sr[pos] = re[x]; Si[pos] = im[x]; }
        }
        free(re); free(im);
    }
}

static void eval_S_moments(int n, const double *Sr, const double *Si, double *cn_out, double *t4_out, double *Ar_out) {
    int d = 1 << n; long long N = (long long)d * d;
    double *S2r = (double *)calloc((size_t)d * d, sizeof(double));
    double *S2i = (double *)calloc((size_t)d * d, sizeof(double));
    double T3 = 0.0, T4 = 0.0;
    #pragma omp parallel for schedule(static) reduction(+:T3, T4)
    for (int i = 0; i < d; i++) {
        const double *ri = Sr + (size_t)i * d, *ii = Si + (size_t)i * d;
        double *o2r = S2r + (size_t)i * d, *o2i = S2i + (size_t)i * d;
        for (int j = 0; j < d; j++) {
            const double *rj = Sr + (size_t)j * d, *ij = Si + (size_t)j * d;
            double sr = 0, si = 0;
            for (int k = 0; k < d; k++) {
                double a = ri[k], b = ii[k], c = rj[k], e = -ij[k];
                sr += a * c - b * e; si += a * e + b * c;
            }
            o2r[j] = sr; o2i[j] = si;
            T3 += ri[j] * sr + ii[j] * si;
            T4 += sr * sr + si * si;
        }
    }
    double T2 = (double)d * (double)(N - 1);
    *cn_out = (T3 / ((double)d * (double)(N - 1) * (double)(N / 2 - 2))) * sqrt((double)d);
    *t4_out = T4 / (T2 * T2);
    if (Ar_out) {
        #pragma omp parallel if (d >= 128)
        {
            double *re = (double *)malloc(d * sizeof(double)), *im = (double *)malloc(d * sizeof(double));
            #pragma omp for schedule(static)
            for (int a = 0; a < d; a++) {
                for (int x = 0; x < d; x++) { size_t pos = (size_t)(x ^ a) * d + x; re[x] = S2r[pos]; im[x] = S2i[pos]; }
                fwht(re, d); fwht(im, d);
                long long base = (long long)a << n;
                for (int b = 0; b < d; b++) Ar_out[base | b] = (dot2(a, b) ? im[b] : re[b]) / (double)d;
            }
            free(re); free(im);
        }
    }
    free(S2r); free(S2i);
}

static void top_eigvec_S(int d, const double *Sr, const double *Si, double complex *v, int iters) {
    double shift = 0.6 * (double)d * sqrt((double)d);
    double complex *w = (double complex *)malloc(d * sizeof(double complex));
    for (int it = 0; it < iters; it++) {
        #pragma omp parallel for schedule(static) if (d >= 128)
        for (int i = 0; i < d; i++) {
            const double *ri = Sr + (size_t)i * d, *ii = Si + (size_t)i * d;
            double sr = shift * creal(v[i]), si = shift * cimag(v[i]);
            for (int j = 0; j < d; j++) {
                double vr = creal(v[j]), vi = cimag(v[j]);
                sr += ri[j] * vr - ii[j] * vi; si += ri[j] * vi + ii[j] * vr;
            }
            w[i] = sr + I * si;
        }
        double nrm = 0; for (int i = 0; i < d; i++) nrm += creal(w[i] * conj(w[i]));
        nrm = 1.0 / sqrt(nrm); for (int i = 0; i < d; i++) v[i] = w[i] * nrm;
    }
    free(w);
}

static double eval_L1_grad(int n, const double complex *psi, double eps2, double complex *grad) {
    int d = 1 << n; double obj = 0.0;
    if (grad) memset(grad, 0, (size_t)d * sizeof(double complex));
    #pragma omp parallel if (d >= 128)
    {
        double *re = (double *)malloc(d * sizeof(double)), *im = (double *)malloc(d * sizeof(double));
        double complex *lg = grad ? (double complex *)calloc(d, sizeof(double complex)) : NULL;
        double lobj = 0.0;
        #pragma omp for schedule(static)
        for (int a = 0; a < d; a++) {
            for (int x = 0; x < d; x++) { double complex v = conj(psi[x ^ a]) * psi[x]; re[x] = creal(v); im[x] = cimag(v); }
            fwht(re, d); fwht(im, d);
            for (int b = 0; b < d; b++) {
                int ab = dot2(a, b); double cp = ab ? -im[b] : re[b];
                if (a == 0 && b == 0) { if (grad) { re[b] = 0; im[b] = 0; } continue; }
                double s = sqrt(cp * cp + eps2); lobj += s;
                if (grad) { double w = cp / s; if (ab) { re[b] = 0; im[b] = w; } else { re[b] = w; im[b] = 0; } }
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

static void refine_and_report(const char *tag, int n, const double complex *init, int bb_iters, int alt_iters) {
    int d = 1 << n; long long N = (long long)d * d;
    double complex *psi = (double complex *)malloc(d * sizeof(double complex));
    double complex *pn = (double complex *)malloc(d * sizeof(double complex));
    double complex *g = (double complex *)malloc(d * sizeof(double complex));
    double complex *gp = (double complex *)malloc(d * sizeof(double complex));
    double complex *sv = (double complex *)malloc(d * sizeof(double complex));
    double *c = (double *)malloc((size_t)N * sizeof(double));
    double complex *tc = (double complex *)malloc((size_t)N * sizeof(double complex));
    int8_t *sgn = (int8_t *)malloc((size_t)N);
    double *Sr = (double *)malloc((size_t)d * d * sizeof(double));
    double *Si = (double *)malloc((size_t)d * d * sizeof(double));
    memcpy(psi, init, d * sizeof(double complex));

    /* Report BEFORE refinement */
    compute_c_and_tc(n, psi, c, tc);
    double F0 = 0, L10 = 0, tL10 = 0; sgn[0] = 0;
    for (long long p = 0; p < N; p++) {
        double c2 = c[p] * c[p]; F0 += c2 * c2;
        if (p > 0) { L10 += fabs(c[p]); sgn[p] = (c[p] >= 0) ? 1 : -1; }
        if (!dot2((int)(p >> n), (int)(p & (d - 1)))) tL10 += cabs(tc[p]);
    }
    double al0 = L10 / sqrt((double)d * (double)(N - 1));
    double at0 = tL10 / ((double)d * sqrt((double)(d + 1) / 2.0));
    build_S(n, sgn, Sr, Si);
    double cn0, t40; eval_S_moments(n, Sr, Si, &cn0, &t40, NULL);

    /* Smoothed L1 ascent */
    double eps_s[2] = {0.15 / sqrt((double)d), 0.005 / sqrt((double)d)};
    for (int stg = 0; stg < 2; stg++) {
        double eps2 = eps_s[stg] * eps_s[stg];
        double f = eval_L1_grad(n, psi, eps2, g), step = 0.05 / sqrt((double)d);
        for (int it = 0; it < bb_iters; it++) {
            double complex dp = 0; for (int i = 0; i < d; i++) dp += conj(psi[i]) * g[i];
            double rd = creal(dp), gn2 = 0;
            for (int i = 0; i < d; i++) { g[i] -= rd * psi[i]; gn2 += creal(g[i] * conj(g[i])); }
            if (gn2 < 1e-18) break;
            if (it > 0) {
                double ss = 0, sy = 0;
                for (int i = 0; i < d; i++) { double complex y = g[i] - gp[i]; ss += creal(sv[i] * conj(sv[i])); sy += creal(sv[i] * conj(y)); }
                if (sy < -1e-22) { step = -ss / sy; if (step > 5) step = 5; if (step < 1e-7) step = 1e-7; }
            }
            double cs = step, fn = f; int acc = 0;
            for (int bt = 0; bt < 16; bt++) {
                double nn = 0; for (int i = 0; i < d; i++) { pn[i] = psi[i] + cs * g[i]; nn += creal(pn[i] * conj(pn[i])); }
                nn = 1.0 / sqrt(nn); for (int i = 0; i < d; i++) pn[i] *= nn;
                fn = eval_L1_grad(n, pn, eps2, NULL);
                if (fn >= f + 1e-4 * cs * gn2) { acc = 1; break; }
                cs *= 0.5;
            }
            if (!acc) break;
            for (int i = 0; i < d; i++) { sv[i] = pn[i] - psi[i]; gp[i] = g[i]; psi[i] = pn[i]; }
            f = eval_L1_grad(n, psi, eps2, g);
        }
    }
    /* Alternating projection */
    for (int it = 0; it < alt_iters; it++) {
        compute_c_and_tc(n, psi, c, NULL);
        sgn[0] = 0; for (long long p = 1; p < N; p++) sgn[p] = (c[p] >= 0) ? 1 : -1;
        build_S(n, sgn, Sr, Si);
        top_eigvec_S(d, Sr, Si, psi, 25);
    }
    compute_c_and_tc(n, psi, c, tc);
    double F1 = 0, L11 = 0, tL11 = 0; sgn[0] = 0;
    for (long long p = 0; p < N; p++) {
        double c2 = c[p] * c[p]; F1 += c2 * c2;
        if (p > 0) { L11 += fabs(c[p]); sgn[p] = (c[p] >= 0) ? 1 : -1; }
        if (!dot2((int)(p >> n), (int)(p & (d - 1)))) tL11 += cabs(tc[p]);
    }
    double al1 = L11 / sqrt((double)d * (double)(N - 1));
    double at1 = tL11 / ((double)d * sqrt((double)(d + 1) / 2.0));
    build_S(n, sgn, Sr, Si);
    double cn1, t41;
    double *Ar = (double *)malloc((size_t)N * sizeof(double));
    eval_S_moments(n, Sr, Si, &cn1, &t41, Ar);

    /* Discrete c_n polish */
    for (int pit = 0; pit < 10; pit++) {
        long long n_bad = 0;
        for (long long p = 1; p < N; p++) if ((double)sgn[p] * Ar[p] < -1e-6) n_bad++;
        if (n_bad == 0) break;
        int8_t *stry = (int8_t *)malloc((size_t)N); memcpy(stry, sgn, (size_t)N);
        double thr = 0.0;
        if (n_bad > 2000) {
            double mb = 0; for (long long p = 1; p < N; p++) if ((double)sgn[p] * Ar[p] < 0 && fabs(Ar[p]) > mb) mb = fabs(Ar[p]);
            thr = 0.5 * mb;
        }
        for (long long p = 1; p < N; p++) if ((double)sgn[p] * Ar[p] < -thr - 1e-6) stry[p] = -stry[p];
        build_S(n, stry, Sr, Si);
        double cn2, t42; eval_S_moments(n, Sr, Si, &cn2, &t42, Ar);
        if (cn2 > cn1 + 1e-8) { cn1 = cn2; t41 = t42; memcpy(sgn, stry, (size_t)N); }
        else { free(stry); break; }
        free(stry);
    }

    printf("  %-28s (n=%d):\n", tag, n);
    printf("    INIT : F=%7.4f | alpha=%.6f | atilde=%.6f | c_n=%.6f | Tr(S^4)/T2^2=%.5f\n", F0, al0, at0, cn0, t40);
    printf("    OPT  : F=%7.4f | alpha=%.6f | atilde=%.6f | c_n=%.6f | Tr(S^4)/T2^2=%.5f\n", F1, al1, at1, cn1, t41);
    fflush(stdout);
    free(psi); free(pn); free(g); free(gp); free(sv); free(c); free(tc); free(sgn); free(Sr); free(Si); free(Ar);
}

/* Build Kerdock (K/2 + 1) spike-block state on (k, m) with m even */
static void build_kerdock_K3(int k, int m, double complex *psi, double phase_rot, double w_rot) {
    int K = 1 << k, D = 1 << m, d = K * D, half = 1 << (m - 1);
    memset(psi, 0, (size_t)d * sizeof(double complex));
    double complex *kb = (double complex *)malloc(D * sizeof(double complex));
    double complex *kb2 = (double complex *)malloc(D * sizeof(double complex));
    int n_stab = K / 2; /* e.g. 4 for k=3, 8 for k=4 */
    double w_st = sqrt((1.0 - w_rot * w_rot) / n_stab);
    /* Put |0..0> at y=0, and Kerdock y=0..n_stab-2 at y=1..n_stab-1 */
    build_kerdock_mub(m, half, kb);
    for (int x = 0; x < D; x++) psi[(0 << m) | x] = w_st * kb[x];
    for (int j = 1; j < n_stab; j++) {
        build_kerdock_mub(m, j - 1, kb);
        double complex ph = (j == 1) ? I : 1.0;
        for (int x = 0; x < D; x++) psi[(j << m) | x] = w_st * ph * kb[x];
    }
    /* Rotated 2-Kerdock block at y = n_stab */
    build_kerdock_mub(m, n_stab - 1, kb);
    build_kerdock_mub(m, n_stab, kb2);
    double nrm = 0;
    for (int x = 0; x < D; x++) {
        double complex z = kb[x] + cexp(I * phase_rot) * kb2[x];
        nrm += creal(z * conj(z));
    }
    nrm = 1.0 / sqrt(nrm);
    for (int x = 0; x < D; x++) psi[(n_stab << m) | x] = w_rot * nrm * (kb[x] + cexp(I * phase_rot) * kb2[x]);
    free(kb); free(kb2);
}

/* Also recreate n=8 seed 0 min-F state quickly (350 iters BB) */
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
static void opt_F(int n, int max_iters, double complex *out, uint64_t seed) {
    int d = 1 << n;
    double complex *psi = (double complex *)malloc(d * sizeof(double complex));
    double complex *pn = (double complex *)malloc(d * sizeof(double complex));
    double complex *g = (double complex *)malloc(d * sizeof(double complex));
    double complex *gp = (double complex *)malloc(d * sizeof(double complex));
    double complex *sv = (double complex *)malloc(d * sizeof(double complex));
    uint64_t st = seed; double nrm = 0;
    for (int i = 0; i < d; i++) { psi[i] = nrand(&st) + I * nrand(&st); nrm += creal(psi[i] * conj(psi[i])); }
    nrm = 1.0 / sqrt(nrm); for (int i = 0; i < d; i++) psi[i] *= nrm;
    double f = eval_F_grad(n, psi, g), step = 0.1;
    for (int it = 0; it < max_iters; it++) {
        double complex dp = 0; for (int i = 0; i < d; i++) dp += conj(psi[i]) * g[i];
        double rd = creal(dp), gn2 = 0;
        for (int i = 0; i < d; i++) { g[i] -= rd * psi[i]; gn2 += creal(g[i] * conj(g[i])); }
        if (gn2 < 1e-18) break;
        if (it > 0) {
            double ss = 0, sy = 0;
            for (int i = 0; i < d; i++) { double complex y = g[i] - gp[i]; ss += creal(sv[i] * conj(sv[i])); sy += creal(sv[i] * conj(y)); }
            if (sy > 1e-22) { step = ss / sy; if (step > 10) step = 10; if (step < 1e-7) step = 1e-7; }
        }
        double cs = step, fn = f; int acc = 0;
        for (int bt = 0; bt < 16; bt++) {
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
}

int main(void) {
    printf("=== Stage 16 Probe 3b: Exact Analytic CCKS Kerdock & Seed-0 Max-alpha / Max-c_n Test (n=7,8,9) ===\n\n");

    double complex psi7[128], psi8_s0[256], psi8_k[256], psi9_k[512], psi9_k2[512];

    /* n=7: Kerdock (3,4) K3 */
    build_kerdock_K3(3, 4, psi7, M_PI / 2.0, 0.48);
    refine_and_report("n=7 Kerdock (3+4) K3", 7, psi7, 100, 30);

    /* n=8: seed 0 min-F refined for max alpha_n & max c_n! */
    opt_F(8, 500, psi8_s0, 0x9900000ULL + 80000);
    refine_and_report("n=8 seed 0 -> max alpha/c_n", 8, psi8_s0, 120, 35);

    /* n=8: Kerdock (4,4) K3 (9-block exact!) */
    build_kerdock_K3(4, 4, psi8_k, M_PI / 2.0, 0.36);
    refine_and_report("n=8 Kerdock (4+4) K3", 8, psi8_k, 120, 35);

    /* n=9: Kerdock (3,6) K3 (5-block exact!) */
    build_kerdock_K3(3, 6, psi9_k, M_PI / 2.0, 0.48);
    refine_and_report("n=9 Kerdock (3+6) K3", 9, psi9_k, 80, 30);

    /* n=9: Kerdock (3,6) K3 with small perturbation to escape block subspace! */
    memcpy(psi9_k2, psi9_k, 512 * sizeof(double complex));
    uint64_t st = 0x1234999ULL; double nrm = 0;
    for (int i = 0; i < 512; i++) { psi9_k2[i] += 0.08 * (nrand(&st) + I * nrand(&st)) / sqrt(512.0); nrm += creal(psi9_k2[i] * conj(psi9_k2[i])); }
    nrm = 1.0 / sqrt(nrm); for (int i = 0; i < 512; i++) psi9_k2[i] *= nrm;
    refine_and_report("n=9 Kerdock (3+6)+pert", 9, psi9_k2, 80, 30);

    return 0;
}
