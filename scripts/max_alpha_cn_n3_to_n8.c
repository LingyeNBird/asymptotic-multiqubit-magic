/*
 * Stage 16 Probe 3 (Step 3 — Lightweight 3B Reverse-Boundary Reconnaissance):
 *
 * Directly MAXIMIZE alpha_n(psi) and c_n(sigma) (NOT minimizing F_n!) on n = 4, 5, 6, 7, 8, 9
 * to test whether c_n^* can push past c_7 = 1.7967 toward 2 (possibly via sparse-spike states
 * with large F_n >> 2), or hits a genuine asymptotic ceiling below 2!
 *
 * Methods:
 *   1. Smoothed-L1 Riemannian BB ascent (maximizing sum_{p!=0} (c_p^2 + eps^2)^{1/2} with
 *      continuation eps: 0.5/sqrt(d) -> 0.05/sqrt(d) -> 1e-4/sqrt(d)), followed by exact
 *      Hermitian alternating projection (psi -> sigma = sgn(c(psi)) -> top eigvec of S(sigma)).
 *   2. Direct discrete hypercube ascent on c_n(sigma) via Tr(S^3) = d * sum_{r!=0} sigma_r A_r(sigma):
 *      exact gradient A_r(sigma) from FWHT(S^2), greedy sign-flip ascent on sigma in {+-1}^{d^2-1}.
 *   3. Structured initializations:
 *      (a) Random Haar starts;
 *      (b) Min-F extremal starts (n=7 Kerdock, n=8 seed 0);
 *      (c) Generalized multi-block Kerdock / Desarguesian MUB superpositions at n = 7, 8, 9
 *          (k + m splits: 3+4, 3+5, 4+4, 3+6, 4+5) directly refined for max alpha_n & max c_n!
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

/* Evaluate smoothed L1: obj = sum_{p!=0} sqrt(c_p^2 + eps^2) (to MAXIMIZE) and its Euclidean gradient */
static double eval_L1_grad(int n, const double complex *psi, double eps2, double complex *grad, double *F_out, double *L1_out) {
    int d = 1 << n;
    double obj = 0.0, F = 0.0, L1 = 0.0;
    if (grad) memset(grad, 0, (size_t)d * sizeof(double complex));
    #pragma omp parallel
    {
        double *re = (double *)malloc(d * sizeof(double)), *im = (double *)malloc(d * sizeof(double));
        double complex *lg = grad ? (double complex *)calloc(d, sizeof(double complex)) : NULL;
        double lobj = 0.0, lF = 0.0, lL1 = 0.0;
        #pragma omp for schedule(static)
        for (int a = 0; a < d; a++) {
            for (int x = 0; x < d; x++) { double complex v = conj(psi[x ^ a]) * psi[x]; re[x] = creal(v); im[x] = cimag(v); }
            fwht(re, d); fwht(im, d);
            for (int b = 0; b < d; b++) {
                int ab = dot2(a, b); double cp = ab ? -im[b] : re[b];
                double c2 = cp * cp; lF += c2 * c2;
                if (a == 0 && b == 0) {
                    if (grad) { re[b] = 0.0; im[b] = 0.0; }
                    continue;
                }
                double s = sqrt(c2 + eps2);
                lobj += s; lL1 += fabs(cp);
                if (grad) {
                    /* d(sqrt(cp^2 + eps^2))/d(cp) = cp / s; note factor 2 vs eval_F_grad (4*c^3 -> 2*d/dpsi^*) */
                    double w = cp / s;
                    if (ab) { re[b] = 0; im[b] = w; } else { re[b] = w; im[b] = 0; }
                }
            }
            if (grad) {
                fwht(re, d); fwht(im, d);
                for (int x = 0; x < d; x++) { int xa = x ^ a; lg[x] += psi[xa] * (re[xa] + I * im[xa]); }
            }
        }
        free(re); free(im);
        #pragma omp critical
        { obj += lobj; F += lF; L1 += lL1; if (grad) for (int x = 0; x < d; x++) grad[x] += lg[x]; }
        if (lg) free(lg);
    }
    if (F_out) *F_out = F;
    if (L1_out) *L1_out = L1;
    return obj;
}

static void compute_paulis(int n, const double complex *psi, double *c) {
    int d = 1 << n;
    #pragma omp parallel
    {
        double *re = (double *)malloc(d * sizeof(double)), *im = (double *)malloc(d * sizeof(double));
        #pragma omp for schedule(static)
        for (int a = 0; a < d; a++) {
            for (int x = 0; x < d; x++) { double complex v = conj(psi[x ^ a]) * psi[x]; re[x] = creal(v); im[x] = cimag(v); }
            fwht(re, d); fwht(im, d);
            long long base = (long long)a << n;
            for (int b = 0; b < d; b++) c[base | b] = dot2(a, b) ? -im[b] : re[b];
        }
        free(re); free(im);
    }
}

/* Build Hermitian S(sigma) = Sr + i Si in O(d^2 log d) */
static void build_S(int n, const int8_t *sgn, double *Sr, double *Si) {
    int d = 1 << n;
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
}

/* Exact c_n(sigma), Tr(S^4)/T2^2, and optionally A_r(sigma) = (1/d) Tr(P_r S^2) via S^2! */
static void eval_S_moments(int n, const double *Sr, const double *Si, double *cn_out, double *t4_ratio_out, double *Ar_out) {
    int d = 1 << n;
    long long N = (long long)d * d;
    double *S2r = (double *)calloc((size_t)d * d, sizeof(double));
    double *S2i = (double *)calloc((size_t)d * d, sizeof(double));
    double T3 = 0.0, T4 = 0.0;
    #pragma omp parallel for schedule(static) reduction(+:T3, T4)
    for (int i = 0; i < d; i++) {
        const double *ri = Sr + (size_t)i * d, *ii = Si + (size_t)i * d;
        double *o2r = S2r + (size_t)i * d, *o2i = S2i + (size_t)i * d;
        for (int j = 0; j < d; j++) {
            /* S is Hermitian: S_{k,j} = Sr[j,k] - i Si[j,k] */
            const double *rj = Sr + (size_t)j * d, *ij = Si + (size_t)j * d;
            double sr = 0.0, si = 0.0;
            for (int k = 0; k < d; k++) {
                double a = ri[k], b = ii[k], c = rj[k], e = -ij[k];
                sr += a * c - b * e;
                si += a * e + b * c;
            }
            o2r[j] = sr; o2i[j] = si;
            /* Tr(S^3) = sum_{i,j} S_{i,j} (S^2)_{j,i} = Re sum_{i,j} conj(S_{i,j}) (S^2)_{i,j} */
            T3 += ri[j] * sr + ii[j] * si;
            T4 += sr * sr + si * si;
        }
    }
    double T2 = (double)d * (double)(N - 1);
    *cn_out = (T3 / ((double)d * (double)(N - 1) * (double)(N / 2 - 2))) * sqrt((double)d);
    *t4_ratio_out = T4 / (T2 * T2);
    if (Ar_out) {
        #pragma omp parallel
        {
            double *re = (double *)malloc(d * sizeof(double)), *im = (double *)malloc(d * sizeof(double));
            #pragma omp for schedule(static)
            for (int a = 0; a < d; a++) {
                for (int x = 0; x < d; x++) {
                    size_t pos = (size_t)(x ^ a) * d + x;
                    re[x] = S2r[pos]; im[x] = S2i[pos];
                }
                fwht(re, d); fwht(im, d);
                long long base = (long long)a << n;
                for (int b = 0; b < d; b++) {
                    /* Tr(P_{a,b} S^2) = sum_x i^{a.b} (-1)^{b.x} (S^2)_{x, x^a} = sum_x i^{a.b} (-1)^{b.x} conj((S^2)_{x^a, x}) */
                    /* Since S^2 is Hermitian, Tr(P_{a,b} S^2) is real: if a.b=0 -> re[b], if a.b=1 -> im[b] */
                    Ar_out[base | b] = (dot2(a, b) ? im[b] : re[b]) / (double)d;
                }
            }
            free(re); free(im);
        }
    }
    free(S2r); free(S2i);
}

/* Shifted power iteration for top eigenvector of Hermitian S(sigma) */
static double top_eigvec_S(int d, const double *Sr, const double *Si, double complex *v, int iters) {
    double shift = 0.6 * (double)d * sqrt((double)d);
    double complex *w = (double complex *)malloc(d * sizeof(double complex));
    double lam = 0.0;
    for (int it = 0; it < iters; it++) {
        #pragma omp parallel for schedule(static) if (d >= 128)
        for (int i = 0; i < d; i++) {
            const double *ri = Sr + (size_t)i * d, *ii = Si + (size_t)i * d;
            double sr = shift * creal(v[i]), si = shift * cimag(v[i]);
            for (int j = 0; j < d; j++) {
                double vr = creal(v[j]), vi = cimag(v[j]);
                sr += ri[j] * vr - ii[j] * vi;
                si += ri[j] * vi + ii[j] * vr;
            }
            w[i] = sr + I * si;
        }
        double nrm = 0.0;
        for (int i = 0; i < d; i++) nrm += creal(w[i] * conj(w[i]));
        nrm = 1.0 / sqrt(nrm);
        for (int i = 0; i < d; i++) v[i] = w[i] * nrm;
    }
    double ray = 0.0;
    for (int i = 0; i < d; i++) {
        const double *ri = Sr + (size_t)i * d, *ii = Si + (size_t)i * d;
        double sr = 0, si = 0;
        for (int j = 0; j < d; j++) {
            double vr = creal(v[j]), vi = cimag(v[j]);
            sr += ri[j] * vr - ii[j] * vi;
            si += ri[j] * vi + ii[j] * vr;
        }
        ray += creal(v[i]) * sr + cimag(v[i]) * si;
    }
    lam = ray;
    free(w);
    return lam;
}

/* Maximize alpha_n(psi) via smoothed-L1 Riemannian BB ascent + exact alternating projection + discrete c_n polish */
static void optimize_max_alpha(int n, const double complex *init, double complex *out,
                               double *alpha_out, double *F_out, double *cn_out, double *t4_out,
                               int bb_iters, int alt_iters, int do_cn_polish) {
    int d = 1 << n; long long N = (long long)d * d;
    double complex *psi = (double complex *)malloc(d * sizeof(double complex));
    double complex *pn  = (double complex *)malloc(d * sizeof(double complex));
    double complex *g   = (double complex *)malloc(d * sizeof(double complex));
    double complex *gp  = (double complex *)malloc(d * sizeof(double complex));
    double complex *sv  = (double complex *)malloc(d * sizeof(double complex));
    memcpy(psi, init, d * sizeof(double complex));

    double eps_sched[3] = {0.4 / sqrt((double)d), 0.05 / sqrt((double)d), 0.002 / sqrt((double)d)};
    for (int stage = 0; stage < 3; stage++) {
        double eps2 = eps_sched[stage] * eps_sched[stage];
        int iters = (stage == 0) ? bb_iters : (stage == 1 ? bb_iters : bb_iters / 2);
        double f = eval_L1_grad(n, psi, eps2, g, NULL, NULL), step = 0.05 / sqrt((double)d);
        for (int it = 0; it < iters; it++) {
            double complex dp = 0; for (int i = 0; i < d; i++) dp += conj(psi[i]) * g[i];
            double rd = creal(dp), gn2 = 0;
            for (int i = 0; i < d; i++) { g[i] -= rd * psi[i]; gn2 += creal(g[i] * conj(g[i])); }
            if (gn2 < 1e-18) break;
            if (it > 0) {
                double ss = 0, sy = 0;
                for (int i = 0; i < d; i++) {
                    double complex y = g[i] - gp[i];
                    ss += creal(sv[i] * conj(sv[i]));
                    sy += creal(sv[i] * conj(y));
                }
                if (sy < -1e-22) { step = -ss / sy; if (step > 5.0) step = 5.0; if (step < 1e-7) step = 1e-7; }
            }
            double cs = step, fn = f; int acc = 0;
            for (int bt = 0; bt < 16; bt++) {
                double nn = 0; for (int i = 0; i < d; i++) { pn[i] = psi[i] + cs * g[i]; nn += creal(pn[i] * conj(pn[i])); }
                nn = 1.0 / sqrt(nn); for (int i = 0; i < d; i++) pn[i] *= nn;
                fn = eval_L1_grad(n, pn, eps2, NULL, NULL, NULL);
                if (fn >= f + 1e-4 * cs * gn2) { acc = 1; break; }
                cs *= 0.5;
            }
            if (!acc) break;
            for (int i = 0; i < d; i++) { sv[i] = pn[i] - psi[i]; gp[i] = g[i]; psi[i] = pn[i]; }
            f = eval_L1_grad(n, psi, eps2, g, NULL, NULL);
        }
    }

    /* Exact Hermitian Alternating Projection: psi -> sgn(c(psi)) -> top eigvec of S(sigma) */
    double *c = (double *)malloc((size_t)N * sizeof(double));
    int8_t *sgn = (int8_t *)malloc((size_t)N);
    double *Sr = (double *)malloc((size_t)d * d * sizeof(double));
    double *Si = (double *)malloc((size_t)d * d * sizeof(double));
    double prev_al = -1.0;
    for (int it = 0; it < alt_iters; it++) {
        compute_paulis(n, psi, c);
        double L1 = 0.0;
        sgn[0] = 0;
        for (long long p = 1; p < N; p++) { L1 += fabs(c[p]); sgn[p] = (c[p] >= 0.0) ? 1 : -1; }
        double al = L1 / sqrt((double)d * (double)(N - 1));
        if (it > 3 && fabs(al - prev_al) < 1e-9) break;
        prev_al = al;
        build_S(n, sgn, Sr, Si);
        top_eigvec_S(d, Sr, Si, psi, 25);
    }

    compute_paulis(n, psi, c);
    double F = 0, L1 = 0;
    sgn[0] = 0;
    for (long long p = 0; p < N; p++) {
        double c2 = c[p] * c[p]; F += c2 * c2;
        if (p > 0) { L1 += fabs(c[p]); sgn[p] = (c[p] >= 0.0) ? 1 : -1; }
    }
    double alpha = L1 / sqrt((double)d * (double)(N - 1));
    build_S(n, sgn, Sr, Si);
    double cn = 0.0, t4 = 0.0;
    double *Ar = do_cn_polish ? (double *)malloc((size_t)N * sizeof(double)) : NULL;
    eval_S_moments(n, Sr, Si, &cn, &t4, Ar);

    /* Optional discrete hypercube polish on c_n(sigma) via damped sgn(A_r) flips! */
    if (do_cn_polish) {
        for (int pit = 0; pit < 8; pit++) {
            /* Count violated signs sigma_r * A_r < 0 */
            long long n_bad = 0;
            for (long long p = 1; p < N; p++) if ((double)sgn[p] * Ar[p] < -1e-6) n_bad++;
            if (n_bad == 0) break;
            int8_t *sgn_try = (int8_t *)malloc((size_t)N);
            memcpy(sgn_try, sgn, (size_t)N);
            /* Flip all violated signs (if <= 2000) or top-magnitude violated ones */
            double thr = 0.0;
            if (n_bad > 2000) {
                /* Flip top ~25% largest |A_r| among bad ones */
                double max_bad = 0;
                for (long long p = 1; p < N; p++) if ((double)sgn[p] * Ar[p] < 0 && fabs(Ar[p]) > max_bad) max_bad = fabs(Ar[p]);
                thr = 0.5 * max_bad;
            }
            for (long long p = 1; p < N; p++) if ((double)sgn[p] * Ar[p] < -thr - 1e-6) sgn_try[p] = -sgn_try[p];
            build_S(n, sgn_try, Sr, Si);
            double cn_new = 0, t4_new = 0;
            eval_S_moments(n, Sr, Si, &cn_new, &t4_new, Ar);
            if (cn_new > cn + 1e-8) {
                cn = cn_new; t4 = t4_new; memcpy(sgn, sgn_try, (size_t)N);
            } else { free(sgn_try); break; }
            free(sgn_try);
        }
        free(Ar);
    }

    if (out) memcpy(out, psi, d * sizeof(double complex));
    *alpha_out = alpha; *F_out = F; *cn_out = cn; *t4_out = t4;
    free(psi); free(pn); free(g); free(gp); free(sv); free(c); free(sgn); free(Sr); free(Si);
}

/* Build a Kerdock-like / random-quadratic MUB k+m multi-block seed state */
static void make_mub_block_seed(int n, int k, int n_blocks, double complex *psi, uint64_t *st) {
    int d = 1 << n, m = n - k, M = 1 << m;
    memset(psi, 0, (size_t)d * sizeof(double complex));
    for (int blk = 0; blk < n_blocks; blk++) {
        int y = blk;
        double w = 1.0 / sqrt((double)n_blocks);
        double complex gph = cexp(I * 2.0 * M_PI * urand(st));
        if (blk == 0) {
            /* |0...0> block */
            psi[(0 << k) | y] = w * gph;
        } else {
            /* Random symmetric Z_4 quadratic phase state (stabilizer MUB element!) */
            int Q[10][10] = {{0}}, lin[10] = {0};
            for (int i = 0; i < m; i++) {
                Q[i][i] = (int)(xorshift64(st) & 3);
                lin[i] = (int)(xorshift64(st) & 3);
                for (int j = i + 1; j < m; j++) Q[i][j] = (int)(xorshift64(st) & 1) * 2;
            }
            for (int x = 0; x < M; x++) {
                int ph = 0;
                for (int i = 0; i < m; i++) if ((x >> i) & 1) {
                    ph += lin[i] + Q[i][i];
                    for (int j = i + 1; j < m; j++) if ((x >> j) & 1) ph += Q[i][j];
                }
                double complex z = cexp(I * 0.5 * M_PI * (ph & 3));
                psi[(x << k) | y] = (w / sqrt((double)M)) * gph * z;
            }
        }
    }
    /* Small random perturbation to break symmetry */
    double nrm = 0;
    for (int i = 0; i < d; i++) {
        psi[i] += 0.03 * (nrand(st) + I * nrand(st)) / sqrt((double)d);
        nrm += creal(psi[i] * conj(psi[i]));
    }
    nrm = 1.0 / sqrt(nrm);
    for (int i = 0; i < d; i++) psi[i] *= nrm;
}

/* Tensor product of Hoggar n=3 (exact) with a random (n-3)-qubit state! */
static void make_hoggar_tensor_seed(int n, double complex *psi, uint64_t *st) {
    static const double complex hog[8] = {1+I, 0, -1, 1, -1, -I, 0, 0};
    int d = 1 << n, r = 1 << (n - 3);
    double complex *sub = (double complex *)malloc(r * sizeof(double complex));
    double nrm = 0;
    for (int j = 0; j < r; j++) sub[j] = nrand(st) + I * nrand(st);
    for (int j = 0; j < r; j++) for (int i = 0; i < 8; i++) {
        int idx = (j << 3) | i;
        psi[idx] = hog[i] * sub[j] + 0.08 * (nrand(st) + I * nrand(st));
        nrm += creal(psi[idx] * conj(psi[idx]));
    }
    nrm = 1.0 / sqrt(nrm);
    for (int i = 0; i < d; i++) psi[i] *= nrm;
    free(sub);
}

int main(void) {
    printf("=== Stage 16 Probe 3 (3B Reverse-Boundary Recon): Directly Maximizing alpha_n(psi) & c_n(sigma) ===\n\n");

    /* Run across n = 4, 5, 6, 7, 8, 9 */
    int ns[6] = {4, 5, 6, 7, 8, 9};
    int n_haar[6]  = {12, 10, 8, 6, 4, 2};
    int n_block[6] = { 0,  4, 6, 8, 6, 4};
    int bb_it[6]   = {180, 180, 160, 140, 100, 70};
    int alt_it[6]  = {40, 40, 40, 35, 30, 25};

    for (int ni = 0; ni < 6; ni++) {
        int n = ns[ni], d = 1 << n;
        double best_al = 0, best_cn = 0, best_t4 = 0, F_at_best_al = 0, cn_at_best_al = 0, F_at_best_cn = 0, al_at_best_cn = 0;
        char src_al[64] = "", src_cn[64] = "";
        double complex *init = (double complex *)malloc(d * sizeof(double complex));
        double complex *out  = (double complex *)malloc(d * sizeof(double complex));

        /* 1. Random Haar starts */
        for (int r = 0; r < n_haar[ni]; r++) {
            uint64_t st = 0x55550000ULL + (uint64_t)n * 10000 + r * 313;
            double nrm = 0;
            for (int i = 0; i < d; i++) { init[i] = nrand(&st) + I * nrand(&st); nrm += creal(init[i] * conj(init[i])); }
            nrm = 1.0 / sqrt(nrm); for (int i = 0; i < d; i++) init[i] *= nrm;
            double al, F, cn, t4;
            optimize_max_alpha(n, init, out, &al, &F, &cn, &t4, bb_it[ni], alt_it[ni], 1);
            if (al > best_al) { best_al = al; F_at_best_al = F; cn_at_best_al = cn; snprintf(src_al, sizeof(src_al), "Haar#%d", r); }
            if (cn > best_cn) { best_cn = cn; best_t4 = t4; F_at_best_cn = F; al_at_best_cn = al; snprintf(src_cn, sizeof(src_cn), "Haar#%d", r); }
        }

        /* 2. Multi-block MUB / Kerdock seeds + Hoggar tensor seeds */
        for (int r = 0; r < n_block[ni]; r++) {
            uint64_t st = 0x88880000ULL + (uint64_t)n * 10000 + r * 733;
            if (r == 0 && n >= 6) {
                make_hoggar_tensor_seed(n, init, &st);
            } else {
                int k = (n <= 7) ? 3 : ((r & 1) ? 3 : 4);
                int nb = (k == 3) ? (5 + (r % 4)) : (5 + (r % 6) * 2);
                if (nb > (1 << k)) nb = (1 << k);
                make_mub_block_seed(n, k, nb, init, &st);
            }
            double al, F, cn, t4;
            optimize_max_alpha(n, init, out, &al, &F, &cn, &t4, bb_it[ni], alt_it[ni], 1);
            if (al > best_al) { best_al = al; F_at_best_al = F; cn_at_best_al = cn; snprintf(src_al, sizeof(src_al), "Struct#%d", r); }
            if (cn > best_cn) { best_cn = cn; best_t4 = t4; F_at_best_cn = F; al_at_best_cn = al; snprintf(src_cn, sizeof(src_cn), "Struct#%d", r); }
        }

        printf("n=%d (d=%3d):\n", n, d);
        printf("  BEST alpha_n = %.6f (c_n = %.6f, F_n = %.5f) [%s]\n", best_al, cn_at_best_al, F_at_best_al, src_al);
        printf("  BEST c_n     = %.6f (alpha = %.6f, F_n = %.5f, Tr(S^4)/T2^2 = %.5f) [%s]\n",
               best_cn, al_at_best_cn, F_at_best_cn, best_t4, src_cn);
        fflush(stdout);
        free(init); free(out);
    }
    return 0;
}
