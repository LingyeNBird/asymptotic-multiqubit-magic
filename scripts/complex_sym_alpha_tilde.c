/*
 * Stage 16 Probe 2 (3A Weapon 2 — Complex-Symmetric Rank-1 Coupling Sigma = |psi><psi^*|):
 *
 * 1. For every pure state |psi>, let tc_p = <psi^* | P_p | psi> (supported on Q_0(p) = 0, size d(d+1)/2),
 *    w_p = |tc_p|^2, and define the complex-symmetric flatness ratio:
 *      alpha_tilde(psi) = (1/d) * sqrt(2/(d+1)) * sum_{Q_0(p)=0} |tc_p|  in (0, 1].
 *    Exact Parseval identity: sum_{Q_0(p)=0} (w_p - 2/(d+1))^2 = F_n(psi) - 2d/(d+1).
 *    Consequence: F_n(psi) - 2d/(d+1) >= (4d/(d+1)) * (1 - alpha_tilde(psi))!
 *    And: alpha_tilde_n^* = (1 / (d * sqrt((d+1)/2))) * max_{theta} || sum_{Q_0(p)=0} e^{i theta_p} P_p ||_op.
 *
 * 2. Evaluate (F_n, alpha_n, alpha_tilde_n, min/max w_p/(2/(d+1))) on n=2..8 min-F states & Haar controls,
 *    AND verify the exact S_indiv_Re characteristic-2 floor identity to 1e-14!
 *
 * 3. Directly MAXIMIZE alpha_tilde_n(psi) via exact Takagi alternating projection
 *      |psi> -> tc_p = <psi^*|P_p|psi> -> u_p = tc_p/|tc_p| -> M = sum_{Q_0(p)=0} u_p P_p
 *            -> top Takagi vector |psi_new> (M |psi^*> = sigma_1 |psi>)
 *    across n = 2, 3, 4, 5, 6, 7, 8 (multiple restarts) to test whether alpha_tilde_n^* stays
 *    bounded away from 1 OR approaches 1 (and compare with alpha_n^* and F_n)!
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

/* Compute c_p = <psi|P_p|psi> and tc_p = <psi^*|P_p|psi> for all p = (a,b) in O(d^2 log d) */
static void compute_c_and_tc(int n, const double complex *psi, double *c_out, double complex *tc_out) {
    int d = 1 << n;
    #pragma omp parallel if (d >= 128)
    {
        double *re = (double *)malloc(d * sizeof(double)), *im = (double *)malloc(d * sizeof(double));
        double *tre = (double *)malloc(d * sizeof(double)), *tim = (double *)malloc(d * sizeof(double));
        #pragma omp for schedule(static)
        for (int a = 0; a < d; a++) {
            for (int x = 0; x < d; x++) {
                double complex v1 = conj(psi[x ^ a]) * psi[x];
                re[x] = creal(v1); im[x] = cimag(v1);
                double complex v2 = psi[x ^ a] * psi[x]; /* <psi^*| = psi^T, so (psi^T Z^b X^a psi) = sum_x (-1)^{b.x} psi_{x^a} psi_x */
                tre[x] = creal(v2); tim[x] = cimag(v2);
            }
            fwht(re, d); fwht(im, d);
            fwht(tre, d); fwht(tim, d);
            long long base = (long long)a << n;
            for (int b = 0; b < d; b++) {
                int ab = dot2(a, b);
                c_out[base | b] = ab ? -im[b] : re[b];
                /* P_{a,b} = i^{a.b} Z^b X^a; for ab=0, P_{a,b} is symmetric; for ab=1, antisymmetric -> tc = 0 */
                if (ab) tc_out[base | b] = 0.0;
                else tc_out[base | b] = tre[b] + I * tim[b];
            }
        }
        free(re); free(im); free(tre); free(tim);
    }
}

/* Given unit-modulus phases u_p on Q_0(p)=0, apply complex-symmetric M = sum_{Q_0(p)=0} u_p P_p to v^* in O(d^2 log d)
 * Note: (M v^*)_y = sum_a (sum_{b: a.b=0} u_{a,b} (-1)^{b.y}) v^*_{y^a} */
static void build_M_from_u(int n, const double complex *u, double complex *M) {
    int d = 1 << n;
    #pragma omp parallel if (d >= 128)
    {
        double *re = (double *)malloc(d * sizeof(double)), *im = (double *)malloc(d * sizeof(double));
        #pragma omp for schedule(static)
        for (int a = 0; a < d; a++) {
            long long base = (long long)a << n;
            for (int b = 0; b < d; b++) {
                if (dot2(a, b)) { re[b] = 0.0; im[b] = 0.0; }
                else { re[b] = creal(u[base | b]); im[b] = cimag(u[base | b]); }
            }
            fwht(re, d); fwht(im, d);
            for (int y = 0; y < d; y++) M[(size_t)y * d + (y ^ a)] = re[y] + I * im[y];
        }
        free(re); free(im);
    }
}

/* Power iteration for top Takagi vector of complex-symmetric M: iterate v <- M v^* / ||M v^*|| (with phase alignment!) */
static double top_takagi_vec(int d, const double complex *M, double complex *v, int iters) {
    double complex *w = (double complex *)malloc(d * sizeof(double complex));
    double complex *w2 = (double complex *)malloc(d * sizeof(double complex));
    double sigma = 0.0;
    for (int it = 0; it < iters; it++) {
        /* w = M v^* */
        for (int i = 0; i < d; i++) {
            double complex s = 0;
            const double complex *row = M + (size_t)i * d;
            for (int j = 0; j < d; j++) s += row[j] * conj(v[j]);
            w[i] = s;
        }
        /* Wait: M (M v^*)^* = M M^* v = (M M^dagger) v! Standard power iteration on M M^dagger gives top right/left singular vector! */
        for (int i = 0; i < d; i++) {
            double complex s = 0;
            const double complex *row = M + (size_t)i * d;
            for (int j = 0; j < d; j++) s += row[j] * conj(w[j]);
            w2[i] = s;
        }
        double nrm = 0;
        for (int i = 0; i < d; i++) nrm += creal(w2[i] * conj(w2[i]));
        nrm = 1.0 / sqrt(nrm);
        for (int i = 0; i < d; i++) v[i] = w2[i] * nrm;
    }
    /* Align Takagi global phase: M v^* = e^{i phi} sigma v -> rotate v by e^{i phi/2} so v^T M^* v = sigma > 0 */
    double complex ray = 0;
    double nrm_w = 0;
    for (int i = 0; i < d; i++) {
        double complex s = 0;
        const double complex *row = M + (size_t)i * d;
        for (int j = 0; j < d; j++) s += row[j] * conj(v[j]);
        w[i] = s;
        ray += conj(v[i]) * s;
        nrm_w += creal(s * conj(s));
    }
    sigma = sqrt(nrm_w);
    if (cabs(ray) > 1e-12) {
        double phi = carg(ray);
        double complex rot = cexp(0.5 * I * phi);
        for (int i = 0; i < d; i++) v[i] *= rot;
    }
    free(w); free(w2);
    return sigma;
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

static double opt_F(int n, int max_iters, const double complex *init, double complex *out, uint64_t seed) {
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

static void inspect_state(const char *lbl, int n, const double complex *psi) {
    int d = 1 << n; long long N = (long long)d * d;
    double *c = (double *)malloc((size_t)N * sizeof(double));
    double complex *tc = (double complex *)malloc((size_t)N * sizeof(double complex));
    compute_c_and_tc(n, psi, c, tc);

    double F = 0, L1 = 0, tL1 = 0, w_sum = 0, w_var = 0, w_min = 1e9, w_max = 0;
    double w_ideal = 2.0 / (d + 1.0);
    for (long long p = 0; p < N; p++) {
        double c2 = c[p] * c[p];
        F += c2 * c2;
        if (p > 0) L1 += fabs(c[p]);
        int a = (int)(p >> n), b = (int)(p & (d - 1));
        if (!dot2(a, b)) {
            double m = cabs(tc[p]), w = m * m;
            tL1 += m; w_sum += w;
            w_var += (w - w_ideal) * (w - w_ideal);
            if (w < w_min) w_min = w;
            if (w > w_max) w_max = w;
        }
    }
    double welch = 2.0 * d / (d + 1.0);
    double alpha = L1 / sqrt((double)d * (double)(N - 1));
    double alpha_t = tL1 / ((double)d * sqrt((double)(d + 1) / 2.0));

    /* Also verify exact S_indiv_Re identity! */
    double p_arr[256], kr[256], ki[256];
    double sum_p4 = 0; double complex sum_psi4 = 0;
    for (int x = 0; x < d; x++) {
        double re = creal(psi[x]), im = cimag(psi[x]);
        double px = re * re + im * im;
        p_arr[x] = px; kr[x] = re * re - im * im; ki[x] = 2.0 * re * im;
        sum_p4 += px * px * px * px;
        double complex z2 = psi[x] * psi[x];
        sum_psi4 += z2 * z2;
    }
    fwht(p_arr, d); fwht(kr, d); fwht(ki, d);
    double sum_r2 = 0, r0 = 0, sum_Khat4 = 0;
    for (int b = 0; b < d; b++) {
        double v2 = p_arr[b] * p_arr[b]; r0 += v2; sum_r2 += v2 * v2;
        double m2 = kr[b] * kr[b] + ki[b] * ki[b]; sum_Khat4 += m2 * m2;
    }
    r0 /= d; sum_r2 /= d;
    double E_K = sum_Khat4 - (double)d * r0 * r0;
    double S_Re_formula = 2.0 * d * sum_r2 + 2.0 * E_K - 8.0 * d * r0 * r0 + 8.0 * d * sum_p4 - 2.0 * d * creal(sum_psi4 * conj(sum_psi4));

    /* Direct S_Re for n <= 6 to confirm 1e-14 match! */
    double S_Re_err = 0.0;
    if (n <= 6) {
        double S_Re_dir = 0.0;
        uint8_t vis[64];
        for (int a = 1; a < d; a++) for (int u = a + 1; u < d; u++) {
            int w = a ^ u; if (w < u) continue;
            memset(vis, 0, d);
            for (int x0 = 0; x0 < d; x0++) if (!vis[x0]) {
                int x1 = x0 ^ a, x2 = x0 ^ u, x3 = x0 ^ w;
                vis[x0] = vis[x1] = vis[x2] = vis[x3] = 1;
                double complex z0 = psi[x0], z1 = psi[x1], z2 = psi[x2], z3 = psi[x3];
                double r1 = creal(z0 * z3 * conj(z1) * conj(z2));
                double r2 = creal(z0 * z2 * conj(z1) * conj(z3));
                double r3 = creal(z0 * z1 * conj(z2) * conj(z3));
                S_Re_dir += 32.0 * d * (r1 * r1 + r2 * r2 + r3 * r3);
            }
        }
        S_Re_err = fabs(S_Re_formula - S_Re_dir);
    }

    printf("  %-24s (n=%d): F=%7.4f | alpha=%7.5f | alpha_tilde=%7.5f | parseval_err=%.1e | S_Re=%.4f (err=%.1e) | w/w_id in [%.2f, %.2f]\n",
           lbl, n, F, alpha, alpha_t, fabs(w_var - (F - welch)), S_Re_formula, S_Re_err, w_min / w_ideal, w_max / w_ideal);
    free(c); free(tc);
}

/* Direct maximization of alpha_tilde via Takagi alternating projection! */
static void maximize_alpha_tilde(int n, int n_restarts, int max_iters) {
    int d = 1 << n; long long N = (long long)d * d;
    double best_at = -1.0, best_F = 0.0, best_alpha = 0.0, best_c = 0.0;
    double complex *best_psi = (double complex *)malloc(d * sizeof(double complex));
    double *c = (double *)malloc((size_t)N * sizeof(double));
    double complex *tc = (double complex *)malloc((size_t)N * sizeof(double complex));
    double complex *u = (double complex *)malloc((size_t)N * sizeof(double complex));
    double complex *M = (double complex *)malloc((size_t)d * d * sizeof(double complex));
    double complex *psi = (double complex *)malloc(d * sizeof(double complex));
    double denom = (double)d * sqrt((double)(d + 1) / 2.0);

    for (int r = 0; r < n_restarts; r++) {
        uint64_t st = 0x77770000ULL + (uint64_t)n * 100000 + (uint64_t)r * 997;
        double nrm = 0;
        for (int i = 0; i < d; i++) { psi[i] = nrand(&st) + I * nrand(&st); nrm += creal(psi[i] * conj(psi[i])); }
        nrm = 1.0 / sqrt(nrm); for (int i = 0; i < d; i++) psi[i] *= nrm;

        double prev_at = -1.0;
        for (int it = 0; it < max_iters; it++) {
            compute_c_and_tc(n, psi, c, tc);
            double tL1 = 0;
            for (long long p = 0; p < N; p++) {
                int a = (int)(p >> n), b = (int)(p & (d - 1));
                if (!dot2(a, b)) {
                    double m = cabs(tc[p]);
                    tL1 += m;
                    u[p] = (m > 1e-14) ? (tc[p] / m) : 1.0;
                } else u[p] = 0.0;
            }
            double at = tL1 / denom;
            if (it > 10 && fabs(at - prev_at) < 1e-10) break;
            prev_at = at;
            build_M_from_u(n, u, M);
            top_takagi_vec(d, M, psi, 12);
        }
        compute_c_and_tc(n, psi, c, tc);
        double F = 0, L1 = 0, tL1 = 0;
        for (long long p = 0; p < N; p++) {
            F += c[p] * c[p] * c[p] * c[p];
            if (p > 0) L1 += fabs(c[p]);
            int a = (int)(p >> n), b = (int)(p & (d - 1));
            if (!dot2(a, b)) tL1 += cabs(tc[p]);
        }
        double at = tL1 / denom;
        double al = L1 / sqrt((double)d * (double)(N - 1));
        if (at > best_at) {
            best_at = at; best_F = F; best_alpha = al;
            memcpy(best_psi, psi, d * sizeof(double complex));
        }
    }
    (void)best_c;
    printf("  n=%d (d=%3d, %2d restarts): max alpha_tilde = %.6f | at max: alpha = %.6f, F_n = %.6f (Welch=%.4f)\n",
           n, d, n_restarts, best_at, best_alpha, best_F, 2.0 * d / (d + 1.0));
    free(best_psi); free(c); free(tc); free(u); free(M); free(psi);
}

int main(void) {
    printf("=== Stage 16 Probe 2: Complex-Symmetric alpha_tilde, S_indiv_Re Exactness & Takagi Maximization ===\n\n");
    printf("[Part 1] alpha vs alpha_tilde & S_indiv_Re identity on extremal states (n=2..8) and Haar controls:\n");
    double complex psi2[4], psi3[8], psi4[16], psi5[32], psi6[64], psi7[128], psi8a[256], psi8[256];
    opt_F(2, 500, NULL, psi2, 0xABC000ULL + 2001);
    opt_F(3, 600, NULL, psi3, 0xABC000ULL + 3000 + 2);
    opt_F(4, 600, NULL, psi4, 0xABC000ULL + 4000 + 1);
    opt_F(5, 700, NULL, psi5, 0x1000000ULL + 50000 + 97);
    opt_F(6, 700, NULL, psi6, 0x1000000ULL + 60000 + 97);
    opt_F(7, 800, NULL, psi7, 0x1000000ULL + 70000 + 97);
    opt_F(8, 350, NULL, psi8a, 0x9900000ULL + 80000);
    opt_F(8, 500, psi8a, psi8, 0);

    inspect_state("n=2 min-F (7/4)", 2, psi2);
    inspect_state("n=3 Hoggar SIC", 3, psi3);
    inspect_state("n=4 spike min-F", 4, psi4);
    inspect_state("n=5 min-F", 5, psi5);
    inspect_state("n=6 min-F", 6, psi6);
    inspect_state("n=7 Kerdock extremal", 7, psi7);
    inspect_state("n=8 seed 0 (9-blk Kerd)", 8, psi8);

    int hns[4] = {3, 4, 6, 8};
    for (int i = 0; i < 4; i++) {
        int n = hns[i], d = 1 << n;
        double complex *ph = (double complex *)malloc(d * sizeof(double complex));
        uint64_t st = 0xCAFEBABEULL + n * 313; double nrm = 0;
        for (int x = 0; x < d; x++) { ph[x] = nrand(&st) + I * nrand(&st); nrm += creal(ph[x] * conj(ph[x])); }
        nrm = 1.0 / sqrt(nrm); for (int x = 0; x < d; x++) ph[x] *= nrm;
        char lbl[32]; snprintf(lbl, sizeof(lbl), "n=%d Haar control", n);
        inspect_state(lbl, n, ph);
        free(ph);
    }

    printf("\n[Part 2] Direct Takagi Alternating-Projection Maximization of alpha_tilde_n^* (n=2..7):\n");
    maximize_alpha_tilde(2, 40, 300);
    maximize_alpha_tilde(3, 40, 400);
    maximize_alpha_tilde(4, 30, 300);
    maximize_alpha_tilde(5, 20, 250);
    maximize_alpha_tilde(6, 12, 200);
    maximize_alpha_tilde(7, 8, 150);

    return 0;
}
