/*
 * Stage 14 Probe 2 (Hard Battle B):
 *   1. Exact full eigenvalue spectra of S(sigma_n^*) for n = 3, 4, 5, 6, 7 (F_7=2.37235, c_7=1.7967, d=128)
 *      and n = 8 seed 0 (0x9900000ULL + 80000, F_8=2.79173, c_8=1.6173, d=256), plus analytic Kerdock n=7 & n=9(3+6)!
 *   2. Check bulk eigenvalue quantization (-3 vs -sqrt(d+1)), shifted r_t top eigenvalue & Frobenius proximity
 *      ||r_t - |psi_1><psi_1|||_F^2, sign self-consistency, Tr(S^4)/T_2^2, Gaussian-integer parity (S+I)/2 in M_d(Z[i]),
 *      and row Walsh-Hadamard amplitude distribution |S_{x^a, x}| vs S_ideal!
 *   3. Full Clifford-canonical block anatomy of n = 8 seed 0 (F_8 = 2.79173) — checking whether it is a Kerdock
 *      variant or a genuinely new block structure!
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
static inline int symp_n(int n, int p, int q) {
    int m = (1 << n) - 1;
    return dot2(p >> n, q & m) ^ dot2(p & m, q >> n);
}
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

/* Fast Householder + QL symmetric eigensolver (returns eigenvalues sorted ascending) */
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
            if (m == l || ++iter > 120) break;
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

/* Exact Riemannian BB optimizer (matching stage13_probeA2_n7_generalize.c exactly!) */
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

/* Compute all Pauli expectations c_p = <psi | P_p | psi> */
static void compute_paulis(int n, const double complex *psi, double *c) {
    int d = 1 << n;
    #pragma omp parallel
    {
        double *re = (double *)malloc(d * sizeof(double)), *im = (double *)malloc(d * sizeof(double));
        #pragma omp for schedule(static)
        for (int a = 0; a < d; a++) {
            for (int x = 0; x < d; x++) { double complex v = conj(psi[x ^ a]) * psi[x]; re[x] = creal(v); im[x] = cimag(v); }
            fwht(re, d); fwht(im, d);
            for (int b = 0; b < d; b++) c[((long long)a << n) | b] = dot2(a, b) ? -im[b] : re[b];
        }
        free(re); free(im);
    }
}

/* Full spectral & row-Walsh anatomy of S(sigma) for a given state |psi> */
static void dissect_S_spectrum(const char *label, int n, const double complex *psi) {
    int d = 1 << n;
    long long N = (long long)d * d;
    double *c = (double *)malloc((size_t)N * sizeof(double));
    int8_t *sgn = (int8_t *)malloc((size_t)N);
    compute_paulis(n, psi, c);
    double F = 0, L1 = 0;
    for (long long p = 0; p < N; p++) {
        double c2 = c[p] * c[p]; F += c2 * c2;
        if (p > 0) { L1 += fabs(c[p]); sgn[p] = (c[p] >= 0.0) ? 1 : -1; }
        else sgn[p] = 0;
    }
    double alpha = L1 / sqrt((double)d * (double)(N - 1));

    /* Build exact Hermitian matrix S(sigma) = Sr + i Si */
    double *Sr = (double *)calloc((size_t)d * d, sizeof(double));
    double *Si = (double *)calloc((size_t)d * d, sizeof(double));
    #pragma omp parallel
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

    /* Verify Gaussian-integer parity: diag S_{x,x} odd int, off-diag Sr, Si even ints! */
    int bad_par = 0;
    for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) {
        long long rr = llround(Sr[i * d + j]), ii = llround(Si[i * d + j]);
        if (fabs(Sr[i * d + j] - rr) > 1e-9 || fabs(Si[i * d + j] - ii) > 1e-9) bad_par++;
        if (i == j) { if ((rr & 1) == 0 || ii != 0) bad_par++; }
        else { if ((rr & 1) != 0 || (ii & 1) != 0) bad_par++; }
    }

    /* Real 2d x 2d representation M = [[Sr, -Si], [Si, Sr]] -> eigenvalues appear in exact pairs! */
    int d2 = 2 * d;
    double *M = (double *)malloc((size_t)d2 * d2 * sizeof(double));
    for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) {
        double a = Sr[i * d + j], b = Si[i * d + j];
        M[i * d2 + j] = a;             M[i * d2 + (d + j)] = -b;
        M[(d + i) * d2 + j] = b;       M[(d + i) * d2 + (d + j)] = a;
    }
    double *e2 = (double *)malloc(d2 * sizeof(double));
    double *V2 = (double *)malloc((size_t)d2 * d2 * sizeof(double));
    sym_eigs_fast(d2, M, e2, V2);

    /* Extract d distinct eigenvalues (descending: eigs[0] >= eigs[1] >= ... >= eigs[d-1]) and check pairing! */
    double *eigs = (double *)malloc(d * sizeof(double));
    double max_pair_err = 0.0;
    for (int i = 0; i < d; i++) {
        double a = e2[d2 - 1 - 2 * i], b = e2[d2 - 2 - 2 * i];
        if (fabs(a - b) > max_pair_err) max_pair_err = fabs(a - b);
        eigs[i] = 0.5 * (a + b);
    }

    /* Extract top eigenvector |psi_1> from last column of V2 */
    double complex *psi1 = (double complex *)malloc(d * sizeof(double complex));
    double nrm1 = 0;
    for (int i = 0; i < d; i++) {
        psi1[i] = V2[i * d2 + (d2 - 1)] + I * V2[(d + i) * d2 + (d2 - 1)];
        nrm1 += creal(psi1[i] * conj(psi1[i]));
    }
    nrm1 = 1.0 / sqrt(nrm1);
    for (int i = 0; i < d; i++) psi1[i] *= nrm1;
    double complex ov_psi = 0;
    for (int i = 0; i < d; i++) ov_psi += conj(psi[i]) * psi1[i];
    double *c1 = (double *)malloc((size_t)N * sizeof(double));
    compute_paulis(n, psi1, c1);
    long long sgn_match = 0; double F1 = 0;
    for (long long p = 0; p < N; p++) {
        F1 += c1[p] * c1[p] * c1[p] * c1[p];
        if (p > 0 && ((c1[p] >= 0.0 ? 1 : -1) == sgn[p])) sgn_match++;
    }

    double T1 = 0, T2 = 0, T3 = 0, T4 = 0, T2_ex = (double)d * (double)(N - 1);
    for (int i = 0; i < d; i++) {
        double x = eigs[i], x2 = x * x;
        T1 += x; T2 += x2; T3 += x2 * x; T4 += x2 * x2;
    }
    double sqdp = sqrt((double)(d + 1));
    double c_n = (T3 / ((double)d * (double)(N - 1) * (double)(N / 2 - 2))) * sqrt((double)d);
    double lam1_rt = 1.0 / d + eigs[0] / (d * sqdp);
    double frob2_rt = 2.0 * (1.0 - lam1_rt);
    double s_ideal_top = (d - 1.0) * sqdp, s_ideal_bulk = -sqdp;

    printf("\n================================================================================\n");
    printf("S(sigma) SPECTRUM: %s (n=%d, d=%d, sqrt(d+1)=%.4f)\n", label, n, d, sqdp);
    printf("================================================================================\n");
    printf("  F_n(psi)=%.6f | alpha=%.6f | c_n=%.6f | F_n(psi1)=%.6f | |<psi|psi1>|=%.6f | sgn_match=%lld/%lld (%.3f%%)\n",
           F, alpha, c_n, F1, cabs(ov_psi), sgn_match, N - 1, 100.0 * sgn_match / (N - 1));
    printf("  Checks: pair_err=%.1e, bad_parity=%d, Tr(S)=%+.2e, Tr(S^2)/T2_ex=%.12f\n",
           max_pair_err, bad_par, T1, T2 / T2_ex);
    printf("  Ideal rank-1 S_ideal: lambda_1 = %+9.3f, bulk (x%d) = %+8.4f\n", s_ideal_top, d - 1, s_ideal_bulk);
    printf("  Shifted r_t: lambda_1(r_t)=%.6f, ||r_t - |psi1><psi1|||_F^2 = %.6f\n", lam1_rt, frob2_rt);
    printf("  4th moment: Tr(S^4)/T2^2 = %.6f (ideal=1.000, Cauchy-Schwarz T3^2/(T2*T4) = %.6f -> c_CS=%.4f)\n",
           T4 / (T2 * T2), (T3 * T3) / (T2 * T4), 2.0 * sqrt(T4 / (T2 * T2)));

    /* Cluster eigenvalues with tolerance 1e-3 to show exact multiplicities & structure! */
    printf("  Full clustered eigenvalue spectrum of S(sigma) (descending):\n");
    int i = 0, lines = 0;
    while (i < d) {
        int j = i + 1;
        while (j < d && fabs(eigs[j] - eigs[i]) < 1e-3) j++;
        double avg = 0; for (int k = i; k < j; k++) avg += eigs[k]; avg /= (j - i);
        printf("    %s%+10.4f (x%3d)", (lines % 4 == 0) ? "" : " | ", avg, j - i);
        lines++;
        if (lines % 4 == 0) printf("\n");
        i = j;
    }
    if (lines % 4 != 0) printf("\n");

    /* Bulk summary (excluding top 1 and checking stats of remaining d-1 eigenvalues) */
    double b_sum = 0, b_sq = 0, b_min = eigs[d - 1], b_max = eigs[1];
    int n_pos_rest = 0, n_near_m3 = 0, n_near_ideal = 0;
    for (int k = 1; k < d; k++) {
        b_sum += eigs[k]; b_sq += eigs[k] * eigs[k];
        if (eigs[k] > 0) n_pos_rest++;
        if (fabs(eigs[k] + 3.0) < 0.5) n_near_m3++;
        if (fabs(eigs[k] - s_ideal_bulk) < 2.0) n_near_ideal++;
    }
    double b_mean = b_sum / (d - 1), b_std = sqrt(fmax(0.0, b_sq / (d - 1) - b_mean * b_mean));
    printf("  Bulk (d-1=%d eigs): mean=%+.4f (ideal=%+.4f), std=%.4f, range=[%+.4f, %+.4f]\n",
           d - 1, b_mean, s_ideal_bulk, b_std, b_min, b_max);
    printf("  Bulk counts: >0: %d | within 0.5 of -3: %d | within 2.0 of -sqrt(d+1): %d | median=%+.4f\n",
           n_pos_rest, n_near_m3, n_near_ideal, eigs[d / 2]);

    /* Row Walsh-Hadamard amplitude distribution |S_{x^a, x}| (a = 0 diagonal vs a != 0 off-diagonal)! */
    double diag_abs = 0, diag_sq = 0, diag_4 = 0, diag_max = 0;
    double off_abs = 0, off_sq = 0, off_4 = 0, off_max = 0;
    long long off_z = 0, off_cnt = (long long)d * (d - 1);
    int hist_off[10] = {0}; /* bins in units of sqrt(d) = 1.0: [0], (0,0.5], (0.5,1], (1,1.5], (1.5,2], (2,3], (3,5], (5,10], (10,20], >20 */
    double sqd = sqrt((double)d);
    /* Also check row-wise kurtosis of |S_{x^a, x}| for each fixed a != 0! */
    double row_k_sum = 0, row_k_min = 1e9, row_k_max = 0;
    double ideal_off_4 = 0, ideal_off_sq = 0;
    for (int a = 0; a < d; a++) {
        double r2 = 0, r4 = 0;
        for (int x = 0; x < d; x++) {
            size_t pos = (size_t)(x ^ a) * d + x;
            double m2 = Sr[pos] * Sr[pos] + Si[pos] * Si[pos], m1 = sqrt(m2);
            if (a == 0) {
                diag_abs += m1; diag_sq += m2; diag_4 += m2 * m2;
                if (m1 > diag_max) diag_max = m1;
            } else {
                off_abs += m1; off_sq += m2; off_4 += m2 * m2;
                if (m1 > off_max) off_max = m1;
                if (m2 < 1e-12) off_z++;
                r2 += m2; r4 += m2 * m2;
                double u = m1 / sqd;
                int b = (m2 < 1e-12) ? 0 : (u <= 0.5 ? 1 : (u <= 1.0 ? 2 : (u <= 1.5 ? 3 : (u <= 2.0 ? 4 :
                        (u <= 3.0 ? 5 : (u <= 5.0 ? 6 : (u <= 10.0 ? 7 : (u <= 20.0 ? 8 : 9))))))));
                hist_off[b]++;
                /* Compare with S_ideal = sqrt(d+1) * d * psi_{x^a} conj(psi_x) */
                double id2 = (double)(d + 1) * (double)d * (double)d *
                             creal(psi[x ^ a] * conj(psi[x ^ a])) * creal(psi[x] * conj(psi[x]));
                ideal_off_sq += id2; ideal_off_4 += id2 * id2;
            }
        }
        if (a > 0) {
            double rk = (r4 / d) / ((r2 / d) * (r2 / d)); /* Parseval guarantees r2/d = d! */
            row_k_sum += rk; if (rk < row_k_min) row_k_min = rk; if (rk > row_k_max) row_k_max = rk;
        }
    }
    double diag_kurt = (diag_4 / d) / ((diag_sq / d) * (diag_sq / d));
    double off_kurt = (off_4 / off_cnt) / ((off_sq / off_cnt) * (off_sq / off_cnt));
    double id_kurt = (ideal_off_4 / off_cnt) / ((ideal_off_sq / off_cnt) * (ideal_off_sq / off_cnt));
    printf("  Row WHT |S_{x^a,x}| (Parseval RMS = sqrt(d) = %.3f; uniform flat = 1.000*sqrt(d)):\n", sqd);
    printf("    Diag (a=0):  max/sqrt(d)=%6.2f | mean/sqrt(d)=%.4f | RMS/sqrt(d)=%.4f | kurt=%.3f\n",
           diag_max / sqd, (diag_abs / d) / sqd, sqrt(diag_sq / d) / sqd, diag_kurt);
    printf("    Off (a!=0):  max/sqrt(d)=%6.2f | mean/sqrt(d)=%.4f | RMS/sqrt(d)=%.4f | kurt=%.3f (S_ideal kurt=%.3f) | zeros=%.2f%%\n",
           off_max / sqd, (off_abs / off_cnt) / sqd, sqrt(off_sq / off_cnt) / sqd, off_kurt, id_kurt, 100.0 * off_z / off_cnt);
    printf("    Row-wise kurt (across d-1 rows a!=0): avg=%.3f, min=%.3f, max=%.3f\n",
           row_k_sum / (d - 1), row_k_min, row_k_max);
    printf("    Off-diag |S|/sqrt(d) hist: [=0]:%.1f%% (0,.5]:%.1f%% (.5,1]:%.1f%% (1,1.5]:%.1f%% (1.5,2]:%.1f%% (2,3]:%.1f%% (3,5]:%.1f%% (5,10]:%.1f%% >10:%.1f%%\n",
           100.0*hist_off[0]/off_cnt, 100.0*hist_off[1]/off_cnt, 100.0*hist_off[2]/off_cnt,
           100.0*hist_off[3]/off_cnt, 100.0*hist_off[4]/off_cnt, 100.0*hist_off[5]/off_cnt,
           100.0*hist_off[6]/off_cnt, 100.0*hist_off[7]/off_cnt, 100.0*(hist_off[8]+hist_off[9])/off_cnt);
    fflush(stdout);

    free(c); free(c1); free(sgn); free(Sr); free(Si); free(M); free(e2); free(V2); free(eigs); free(psi1);
}

/* ======================== Clifford Canonicalizer (for n = 8 seed 0) ======================== */
static void gate_H(int n, int q, double complex *psi, int *ps, int np) {
    int d = 1 << n, bit = 1 << q; double invs2 = 1.0 / sqrt(2.0);
    for (int x = 0; x < d; x++) if (!(x & bit)) {
        double complex u = psi[x], v = psi[x | bit];
        psi[x] = (u + v) * invs2; psi[x | bit] = (u - v) * invs2;
    }
    for (int i = 0; i < np; i++) {
        int a = ps[i] >> n, b = ps[i] & (d - 1);
        int aq = (a >> q) & 1, bq = (b >> q) & 1;
        a = (a & ~bit) | (bq << q); b = (b & ~bit) | (aq << q);
        ps[i] = (a << n) | b;
    }
}
static void gate_S(int n, int q, double complex *psi, int *ps, int np) {
    int d = 1 << n, bit = 1 << q;
    for (int x = 0; x < d; x++) if (x & bit) psi[x] *= I;
    for (int i = 0; i < np; i++) {
        int a = ps[i] >> n, b = ps[i] & (d - 1);
        if (a & bit) b ^= bit;
        ps[i] = (a << n) | b;
    }
}
static void gate_CNOT(int n, int ctrl, int targ, double complex *psi, int *ps, int np) {
    int d = 1 << n, cb = 1 << ctrl, tb = 1 << targ;
    for (int x = 0; x < d; x++) if ((x & cb) && !(x & tb)) {
        double complex t = psi[x]; psi[x] = psi[x | tb]; psi[x | tb] = t;
    }
    for (int i = 0; i < np; i++) {
        int a = ps[i] >> n, b = ps[i] & (d - 1);
        if (a & cb) a ^= tb;
        if (b & tb) b ^= cb;
        ps[i] = (a << n) | b;
    }
}
static void diagonalize_isotropic(int n, int k, int *g, double complex *psi) {
    for (int j = 0; j < k; j++) {
        int piv = -1;
        for (int q = j; q < n; q++) if (((g[j] >> (n + q)) & 1) || ((g[j] >> q) & 1)) { piv = q; break; }
        if (piv < 0) return;
        if (piv != j) {
            gate_CNOT(n, piv, j, psi, g, k); gate_CNOT(n, j, piv, psi, g, k); gate_CNOT(n, piv, j, psi, g, k);
        }
        int aj = (g[j] >> (n + j)) & 1, bj = (g[j] >> j) & 1;
        if (aj && bj) { gate_S(n, j, psi, g, k); gate_H(n, j, psi, g, k); }
        else if (aj && !bj) { gate_H(n, j, psi, g, k); }
        for (int q = j + 1; q < n; q++) {
            int aq = (g[j] >> (n + q)) & 1, bq = (g[j] >> q) & 1;
            if (aq && bq) { gate_S(n, q, psi, g, k); gate_H(n, q, psi, g, k); }
            else if (aq && !bq) { gate_H(n, q, psi, g, k); }
        }
        for (int q = j + 1; q < n; q++) if ((g[j] >> q) & 1) gate_CNOT(n, q, j, psi, g, k);
        for (int q = 0; q < j; q++) if ((g[j] >> q) & 1) g[j] ^= g[q];
    }
}

typedef struct { int p; double val; } PVal;
static int cmp_pval_desc(const void *a, const void *b) {
    double da = fabs(((const PVal *)a)->val), db = fabs(((const PVal *)b)->val);
    return (db > da) - (db < da);
}

static void dissect_n8_blocks(const char *tag, const double complex *psi_in) {
    int n = 8, d = 256, N = d * d;
    double complex *psi = (double complex *)malloc(d * sizeof(double complex));
    memcpy(psi, psi_in, d * sizeof(double complex));
    double *c = (double *)malloc(N * sizeof(double));
    compute_paulis(n, psi, c);
    PVal *pv = (PVal *)malloc((N - 1) * sizeof(PVal));
    for (int p = 1; p < N; p++) { pv[p - 1].p = p; pv[p - 1].val = c[p]; }
    qsort(pv, N - 1, sizeof(PVal), cmp_pval_desc);

    printf("\n================================================================================\n");
    printf("CLIFFORD CANONICAL BLOCK ANATOMY: %s\n", tag);
    printf("================================================================================\n");
    printf("  Top 40 Pauli |c_p| (clustered within 0.005):\n    ");
    int idx = 0, shown = 0;
    while (idx < 500 && shown < 16) {
        int j = idx + 1;
        while (j < N - 1 && fabs(fabs(pv[j].val) - fabs(pv[idx].val)) < 0.005) j++;
        printf("%.4f(x%d) ", fabs(pv[idx].val), j - idx);
        shown++; idx = j;
        if (shown % 6 == 0) printf("\n    ");
    }
    printf("\n");

    /* Check pairwise commutativity of top 32 Paulis and extract maximal isotropic subspace! */
    int gens[10], k = 0;
    for (int i = 0; i < 128 && k < n; i++) {
        int p = pv[i].p;
        if (fabs(pv[i].val) < 0.14) break;
        int ok = 1;
        for (int j = 0; j < k; j++) if (symp_n(n, p, gens[j])) { ok = 0; break; }
        if (!ok) continue;
        int sub[256]; sub[0] = 0;
        for (int j = 0; j < k; j++) for (int m = 0; m < (1 << j); m++) sub[m | (1 << j)] = sub[m] ^ gens[j];
        int dup = 0; for (int m = 0; m < (1 << k); m++) if (sub[m] == p) dup = 1;
        if (!dup) {
            printf("  Picked gen[%d] = 0x%04x (|c_p| = %.5f)\n", k, p, fabs(pv[i].val));
            gens[k++] = p;
        }
    }
    /* Check all 2^k - 1 elements in <gens> */
    int sub[256]; sub[0] = 0;
    for (int j = 0; j < k; j++) for (int m = 0; m < (1 << j); m++) sub[m | (1 << j)] = sub[m] ^ gens[j];
    printf("  Values |c_p| on extracted I_%d (size %d): ", k, 1 << k);
    for (int m = 1; m < (1 << k) && m < 32; m++) printf("%.3f ", fabs(c[sub[m]]));
    printf("\n");

    /* Try BOTH full k AND smaller k_try = 2, 3, 4! */
    int k_list[3] = {k, (k > 4 ? 4 : 0), (k > 3 ? 3 : 0)};
    for (int ki = 0; ki < 3; ki++) {
        int kt = k_list[ki];
        if (kt <= 0) continue;
        double complex *pt = (double complex *)malloc(d * sizeof(double complex));
        memcpy(pt, psi_in, d * sizeof(double complex));
        int gt[10]; memcpy(gt, gens, kt * sizeof(int));
        diagonalize_isotropic(n, kt, gt, pt);
        int K = 1 << kt, M = 1 << (n - kt);
        printf("\n  --- Decomposition at k = %d (%d blocks of %d-qubit states, M=%d) ---\n", kt, K, n - kt, M);
        double qy[256] = {0};
        double complex **phi = (double complex **)malloc(K * sizeof(double complex *));
        int act[256], nact = 0;
        for (int y = 0; y < K; y++) {
            phi[y] = (double complex *)malloc(M * sizeof(double complex));
            for (int x = 0; x < M; x++) { double complex v = pt[(x << kt) | y]; qy[y] += creal(v * conj(v)); }
            double inv = (qy[y] > 1e-10) ? 1.0 / sqrt(qy[y]) : 0.0;
            for (int x = 0; x < M; x++) phi[y][x] = pt[(x << kt) | y] * inv;
            if (qy[y] > 1e-5) act[nact++] = y;
        }
        printf("  Active blocks: %d/%d\n", nact, K);
        for (int ai = 0; ai < nact; ai++) {
            int y = act[ai];
            double Fred = (n - kt >= 1) ? eval_F_grad(n - kt, phi[y], NULL) : 1.0;
            int nz = 0; for (int x = 0; x < M; x++) if (cabs(phi[y][x]) > 1e-3) nz++;
            printf("    y=%2d (bin=%d%d%d%d): q_y=%.6f | F_%d(|phi_y>)=%8.5f | nz=%2d/%2d\n",
                   y, (y>>3)&1, (y>>2)&1, (y>>1)&1, y&1, qy[y], n - kt, Fred, nz, M);
        }
        if (nact <= 16) {
            printf("  Overlap matrix |<phi_y | phi_z>| (M=%d, MUB = 1/sqrt(M) = %.4f):\n", M, 1.0 / sqrt((double)M));
            for (int ai = 0; ai < nact; ai++) {
                printf("    y=%2d:", act[ai]);
                for (int bi = 0; bi < nact; bi++) {
                    double complex ov = 0;
                    for (int x = 0; x < M; x++) ov += conj(phi[act[ai]][x]) * phi[act[bi]][x];
                    printf(" %.3f", cabs(ov));
                }
                printf("\n");
            }
        }
        /* If there are stabilizer blocks (F_{n-kt} ~ M), diagonalize the first stabilizer block to |0...0>
         * and inspect the quadratic form / Kerdock diagonal of the other stabilizer blocks! */
        int stabs[32], nst = 0;
        for (int ai = 0; ai < nact; ai++) {
            double Fred = (n - kt >= 1) ? eval_F_grad(n - kt, phi[act[ai]], NULL) : 1.0;
            if (fabs(Fred - M) < 0.05) stabs[nst++] = act[ai];
        }
        if (nst >= 2 && (n - kt) <= 6) {
            int m = n - kt;
            double *cm = (double *)malloc((size_t)M * M * sizeof(double));
            compute_paulis(m, phi[stabs[0]], cm);
            int sgens[8], sk = 0;
            for (int p = 1; p < M * M && sk < m; p++) {
                if (fabs(fabs(cm[p]) - 1.0) > 1e-3) continue;
                int ssub[64]; ssub[0] = 0;
                for (int j = 0; j < sk; j++) for (int u = 0; u < (1 << j); u++) ssub[u | (1 << j)] = ssub[u] ^ sgens[j];
                int dup = 0; for (int u = 0; u < (1 << sk); u++) if (ssub[u] == p) dup = 1;
                if (!dup) sgens[sk++] = p;
            }
            /* Apply diagonalizing Clifford of stabs[0] to ALL active blocks! */
            double complex **rot = (double complex **)malloc(nact * sizeof(double complex *));
            for (int ai = 0; ai < nact; ai++) {
                rot[ai] = (double complex *)malloc(M * sizeof(double complex));
                memcpy(rot[ai], phi[act[ai]], M * sizeof(double complex));
                int sg_tmp[8]; memcpy(sg_tmp, sgens, sk * sizeof(int));
                diagonalize_isotropic(m, sk, sg_tmp, rot[ai]);
            }
            int x0 = 0, st0_idx = 0;
            for (int ai = 0; ai < nact; ai++) if (act[ai] == stabs[0]) st0_idx = ai;
            for (int x = 0; x < M; x++) if (cabs(rot[st0_idx][x]) > 0.5) x0 = x;
            for (int ai = 0; ai < nact; ai++) {
                double complex *tmp = (double complex *)malloc(M * sizeof(double complex));
                for (int x = 0; x < M; x++) tmp[x] = rot[ai][x ^ x0];
                memcpy(rot[ai], tmp, M * sizeof(double complex)); free(tmp);
            }
            printf("  Found %d stabilizer blocks among %d active blocks (m=%d)! After mapping y=%d -> |0..0>:\n",
                   nst, nact, m, stabs[0]);
            for (int ai = 0; ai < nact; ai++) {
                double max_a = 0, min_a = 1e9;
                int n_real = 0, n_imag = 0, n_45 = 0, n_nz = 0;
                double complex g0 = 0;
                for (int x = 0; x < M; x++) if (cabs(rot[ai][x]) > 1e-3) { g0 = conj(rot[ai][x]) / cabs(rot[ai][x]); break; }
                for (int x = 0; x < M; x++) {
                    double complex z = rot[ai][x] * g0;
                    double r = cabs(z);
                    if (r > 1e-3) {
                        n_nz++; if (r > max_a) max_a = r; if (r < min_a) min_a = r;
                        double ang = fmod(fabs(carg(z) * 180.0 / M_PI), 180.0);
                        if (ang < 2.0 || fabs(ang - 180.0) < 2.0) n_real++;
                        else if (fabs(ang - 90.0) < 2.0) n_imag++;
                        else if (fabs(ang - 45.0) < 2.0 || fabs(ang - 135.0) < 2.0) n_45++;
                    }
                }
                /* If stabilizer block with full support, extract its binary quadratic form diagonal! */
                printf("    y=%2d (q=%.5f): nz=%2d/%2d | |amp| in [%.4f,%.4f] | phases(0/180:%2d, +-90:%2d, +-45:%2d)",
                       act[ai], qy[act[ai]], n_nz, M, min_a, max_a, n_real, n_imag, n_45);
                if (n_nz == M && fabs(max_a - min_a) < 1e-2) {
                    /* Print phase mod 4 at weight-1 basis vectors x = 1<<q (the quadratic form diagonal!) */
                    printf(" | diag_ang(x=e_q): [");
                    for (int q = 0; q < m; q++) {
                        double ang = carg(rot[ai][1 << q] * g0) * 180.0 / M_PI;
                        printf("%+.0f%s", ang, q + 1 < m ? "," : "");
                    }
                    printf("]");
                }
                printf("\n");
            }
            for (int ai = 0; ai < nact; ai++) free(rot[ai]);
            free(rot); free(cm);
        }
        for (int y = 0; y < K; y++) free(phi[y]);
        free(phi); free(pt);
    }
    free(psi); free(c); free(pv);
}

int main(void) {
    printf("=== Stage 14 Probe 2: S(sigma) Full Spectra (n=3..8) & n=8 seed 0 Clifford Anatomy ===\n");

    /* Baselines n=3, 4, 5, 6 */
    double complex psi3[8], psi4[16], psi5[32], psi6[64], psi7[128], psi8_350[256], psi8_900[256];
    opt_full(3, 600, NULL, psi3, 0xABC000ULL + 3000 + 2);
    opt_full(4, 600, NULL, psi4, 0xABC000ULL + 4000 + 1);
    opt_full(5, 700, NULL, psi5, 0x1000000ULL + 50000 + 97);
    opt_full(6, 700, NULL, psi6, 0x1000000ULL + 60000 + 97);
    opt_full(7, 800, NULL, psi7, 0x1000000ULL + 70000 + 97);
    /* Exact n=8 seed 0 from Stage 13 Probe A2 Part 3: 0x9900000ULL + 8 * 10000 + 0 * 137 = 0x9900000ULL + 80000! */
    opt_full(8, 350, NULL, psi8_350, 0x9900000ULL + 80000);
    opt_full(8, 900, psi8_350, psi8_900, 0);

    dissect_S_spectrum("n=3 Hoggar SIC", 3, psi3);
    dissect_S_spectrum("n=4 spike min-F", 4, psi4);
    dissect_S_spectrum("n=5 min-F", 5, psi5);
    dissect_S_spectrum("n=6 min-F", 6, psi6);
    dissect_S_spectrum("n=7 Kerdock extremal (F_7=2.37235)", 7, psi7);
    dissect_S_spectrum("n=8 seed 0 @ 350 iters", 8, psi8_350);
    dissect_S_spectrum("n=8 seed 0 @ 1250 iters (converged)", 8, psi8_900);

    /* Dissect n=8 seed 0 Clifford canonical blocks! */
    dissect_n8_blocks("n=8 seed 0 @ 1250 iters", psi8_900);

    /* Also compare against a typical n=8 random start (seed 1: 0x9900000ULL + 80000 + 137) */
    double complex psi8_s1[256];
    opt_full(8, 500, NULL, psi8_s1, 0x9900000ULL + 80000 + 137);
    dissect_S_spectrum("n=8 seed 1 (typical local min)", 8, psi8_s1);

    return 0;
}
