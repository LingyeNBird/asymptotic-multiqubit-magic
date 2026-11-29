#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

/* ============================================================================
 * Stage 18 Quick Surgical Probe for OA / Anthropic Proof Techniques:
 *   Exp 1 (Anthropic zeta23): Indefinite (1,1)-inertia Boolean Pauli spread
 *         beta_m* = max_{tau in {+-1}^{D^2-1}} (lam_max(S(tau)) - lam_min(S(tau))) / sqrt(2*D*(D^2-1))
 *         plus middle-eigenvalue bulk energy sum_{j=2..D-1} lam_j^2 / T_2
 *         and comparison with 1-state alpha_m* = max lam_max / sqrt(T_2).
 *         Tested on F_2^m (m = 1..6, D = 2..64) and Z_p (p = 5, 7, 11, 13, 17, 19).
 *   Exp 2 (OpenAI EPnI): Shannon entropy deficits Delta H_1(p+), Delta H_1(p-), Delta H_1(q)
 *         and qubit-wise depolarizing semigroup flow t -> (H_1(p+(t)), H_1(p-(t)), H_1(q(t)))
 *         with 1st & 2nd derivatives (entropy Hessian) on J_m minimizers vs half-MUB polytope.
 * ============================================================================ */

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}
static inline double randu(void) { return (xorshift64() >> 11) * (1.0 / 9007199254740992.0); }
static inline double randn(void) {
    double u1 = randu(); if (u1 < 1e-15) u1 = 1e-15;
    double u2 = randu();
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
}

static void random_unit_state(double complex *psi, int D) {
    double n2 = 0.0;
    for (int i = 0; i < D; i++) {
        double r = randn(), im = randn();
        psi[i] = r + I * im;
        n2 += r*r + im*im;
    }
    double inv = 1.0 / sqrt(n2);
    for (int i = 0; i < D; i++) psi[i] *= inv;
}

static void fwht_double(double *a, int D) {
    for (int len = 1; len < D; len <<= 1) {
        for (int i = 0; i < D; i += (len << 1)) {
            for (int j = 0; j < len; j++) {
                double u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
    }
}

static void fwht_complex(double complex *a, int D) {
    for (int len = 1; len < D; len <<= 1) {
        for (int i = 0; i < D; i += (len << 1)) {
            for (int j = 0; j < len; j++) {
                double complex u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
    }
}

/* Compute all D^2 real Pauli expectations c_{a,b} = <psi| i^{a.b} X^a Z^b |psi> */
static void pauli_expect_f2(const double complex *psi, double *c, int D) {
    double complex tmp[128];
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) {
            tmp[x] = conj(psi[x ^ a]) * psi[x];
        }
        fwht_complex(tmp, D);
        for (int b = 0; b < D; b++) {
            int ab = __builtin_popcount(a & b) & 3;
            double complex ph = (ab == 0) ? 1.0 : (ab == 1) ? I : (ab == 2) ? -1.0 : -I;
            c[a * D + b] = creal(ph * tmp[b]);
        }
    }
}

/* Compute all D^2 complex cross overlaps z_{a,b} = <phi+| i^{a.b} X^a Z^b |phi-> */
static void pauli_cross_f2(const double complex *p1, const double complex *p2, double complex *z, int D) {
    double complex tmp[128];
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) {
            tmp[x] = conj(p1[x ^ a]) * p2[x];
        }
        fwht_complex(tmp, D);
        for (int b = 0; b < D; b++) {
            int ab = __builtin_popcount(a & b) & 3;
            double complex ph = (ab == 0) ? 1.0 : (ab == 1) ? I : (ab == 2) ? -1.0 : -I;
            z[a * D + b] = ph * tmp[b];
        }
    }
}

/* Build D x D Hermitian matrix S(tau) = sum_{(a,b)!=(0,0)} tau_{a,b} P_{a,b} */
static void build_S_f2(const double *tau, double complex *S, int D) {
    double complex tmp[128];
    memset(S, 0, sizeof(double complex) * D * D);
    /* P_{a,b} |x> = i^{a.b} (-1)^{b.x} |x^a>
     * So S[x^a, x] = sum_b tau_{a,b} i^{a.b} (-1)^{b.x} */
    for (int a = 0; a < D; a++) {
        for (int b = 0; b < D; b++) {
            if (a == 0 && b == 0) { tmp[b] = 0.0; continue; }
            int ab = __builtin_popcount(a & b) & 3;
            double complex ph = (ab == 0) ? 1.0 : (ab == 1) ? I : (ab == 2) ? -1.0 : -I;
            tmp[b] = tau[a * D + b] * ph;
        }
        fwht_complex(tmp, D);
        for (int x = 0; x < D; x++) {
            S[(x ^ a) * D + x] = tmp[x];
        }
    }
}

/* Hermitian Jacobi eigensolver for D x D matrix A (D <= 64).
 * Outputs sorted eigenvalues evals[0] >= evals[1] >= ... >= evals[D-1]
 * and eigenvectors as columns of V (V[row*D + col]). */
static void hermitian_eigen(const double complex *A_in, int D, double *evals, double complex *V) {
    double complex A[64 * 64];
    memcpy(A, A_in, sizeof(double complex) * D * D);
    memset(V, 0, sizeof(double complex) * D * D);
    for (int i = 0; i < D; i++) V[i * D + i] = 1.0;

    for (int sweep = 0; sweep < 60; sweep++) {
        double off = 0.0;
        for (int p = 0; p < D; p++)
            for (int q = p + 1; q < D; q++) {
                double complex apq = A[p * D + q];
                off += creal(apq)*creal(apq) + cimag(apq)*cimag(apq);
            }
        if (off < 1e-24) break;
        for (int p = 0; p < D; p++) {
            for (int q = p + 1; q < D; q++) {
                double complex apq = A[p * D + q];
                double r = cabs(apq);
                if (r < 1e-14) continue;
                double app = creal(A[p * D + p]);
                double aqq = creal(A[q * D + q]);
                double complex ph = apq / r; /* A[p,q] = r * ph */
                double tau_val = (aqq - app) / (2.0 * r);
                double t = (tau_val >= 0.0) ? (1.0 / (tau_val + sqrt(1.0 + tau_val * tau_val)))
                                            : (-1.0 / (-tau_val + sqrt(1.0 + tau_val * tau_val)));
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = t * c;
                double complex sph = s * ph;
                double complex sph_c = conj(sph);

                /* Update rows/cols of A: U = [c, -s*ph; s*conj(ph), c], A <- U^H A U */
                A[p * D + p] = app - t * r;
                A[q * D + q] = aqq + t * r;
                A[p * D + q] = 0.0;
                A[q * D + p] = 0.0;
                for (int k = 0; k < D; k++) {
                    if (k == p || k == q) continue;
                    double complex akp = A[k * D + p];
                    double complex akq = A[k * D + q];
                    double complex nkp = c * akp - sph_c * akq;
                    double complex nkq = sph * akp + c * akq;
                    A[k * D + p] = nkp; A[p * D + k] = conj(nkp);
                    A[k * D + q] = nkq; A[q * D + k] = conj(nkq);
                }
                for (int k = 0; k < D; k++) {
                    double complex vkp = V[k * D + p];
                    double complex vkq = V[k * D + q];
                    V[k * D + p] = c * vkp - sph_c * vkq;
                    V[k * D + q] = sph * vkp + c * vkq;
                }
            }
        }
    }
    int order[64];
    for (int i = 0; i < D; i++) { evals[i] = creal(A[i * D + i]); order[i] = i; }
    for (int i = 0; i < D; i++) {
        for (int j = i + 1; j < D; j++) {
            if (evals[order[j]] > evals[order[i]]) {
                int tmp = order[i]; order[i] = order[j]; order[j] = tmp;
            }
        }
    }
    double e_sorted[64];
    double complex V_sorted[64 * 64];
    for (int j = 0; j < D; j++) {
        e_sorted[j] = evals[order[j]];
        for (int i = 0; i < D; i++) V_sorted[i * D + j] = V[i * D + order[j]];
    }
    memcpy(evals, e_sorted, sizeof(double) * D);
    memcpy(V, V_sorted, sizeof(double complex) * D * D);
}

/* Power / shifted-power iteration for D = 64 (fast alternating maximization) */
static void extreme_eigs_fast(const double complex *S, int D,
                              double *lam_max, double complex *v_max,
                              double *lam_min, double complex *v_min) {
    /* For D <= 32, exact Jacobi is super fast; for D = 64 use shifted power iteration */
    if (D <= 32) {
        double evals[64];
        double complex V[64 * 64];
        hermitian_eigen(S, D, evals, V);
        *lam_max = evals[0];
        *lam_min = evals[D - 1];
        for (int i = 0; i < D; i++) {
            v_max[i] = V[i * D + 0];
            v_min[i] = V[i * D + (D - 1)];
        }
        return;
    }
    double shift = sqrt((double)D * (D * D - 1));
    double complex w[64], u[64];
    /* max eig via S + shift*I */
    for (int i = 0; i < D; i++) u[i] = v_max[i];
    for (int it = 0; it < 40; it++) {
        double n2 = 0.0;
        for (int i = 0; i < D; i++) {
            double complex acc = shift * u[i];
            for (int j = 0; j < D; j++) acc += S[i * D + j] * u[j];
            w[i] = acc;
            n2 += creal(acc)*creal(acc) + cimag(acc)*cimag(acc);
        }
        double inv = 1.0 / sqrt(n2);
        for (int i = 0; i < D; i++) u[i] = w[i] * inv;
    }
    double rq = 0.0;
    for (int i = 0; i < D; i++) {
        double complex acc = 0.0;
        for (int j = 0; j < D; j++) acc += S[i * D + j] * u[j];
        rq += creal(conj(u[i]) * acc);
    }
    *lam_max = rq;
    for (int i = 0; i < D; i++) v_max[i] = u[i];

    /* min eig via shift*I - S */
    for (int i = 0; i < D; i++) u[i] = v_min[i];
    for (int it = 0; it < 40; it++) {
        double n2 = 0.0;
        for (int i = 0; i < D; i++) {
            double complex acc = shift * u[i];
            for (int j = 0; j < D; j++) acc -= S[i * D + j] * u[j];
            w[i] = acc;
            n2 += creal(acc)*creal(acc) + cimag(acc)*cimag(acc);
        }
        double inv = 1.0 / sqrt(n2);
        for (int i = 0; i < D; i++) u[i] = w[i] * inv;
    }
    rq = 0.0;
    for (int i = 0; i < D; i++) {
        double complex acc = 0.0;
        for (int j = 0; j < D; j++) acc += S[i * D + j] * u[j];
        rq += creal(conj(u[i]) * acc);
    }
    *lam_min = rq;
    for (int i = 0; i < D; i++) v_min[i] = u[i];
}

/* ==================== EXP 1A: F_2^m beta_m* & alpha_m* ==================== */
static void run_exp1_f2(void) {
    printf("=== EXP 1A: F_2^m Indefinite (1,1) Spread beta_m* (Exact Rank-2 Arrowhead + Local Search) vs 1-state alpha_m* ===\n");
    printf("  m   D  | beta_arrow  bulk_arrow  J_arrow  C_arrow | beta_rand   bulk_rand  | best_beta*  best_bulk  Tr(S^4)/T2^2 |  alpha_m*\n");
    printf("---------+------------------------------------------+------------------------+--------------------------------------+----------\n");
    /* Store best lower-m Boolean sign operators (tau for beta_m*, sigma & state for alpha_m*)
     * so higher m can also test explicit tensor-product seeds:
     *   S_{m1+m2}(tau) = (I_{D1} + S_{m1}(sigma_1)) (x) S_{m2}(tau_2) + S_{m1}(sigma_1) (x) I_{D2}. */
    static double saved_tau[7][4096];
    static double saved_sig[7][4096];
    static double complex saved_alpha_psi[7][64];

    for (int m = 1; m <= 6; m++) {
        int D = 1 << m;
        double T2 = (double)D * (D * D - 1);
        double norm_beta = sqrt(2.0 * T2);
        double norm_alpha = sqrt(T2);

        /* 1. Exact Rank-2 Arrowhead Boolean operator tau^arrow (Theorem 5.9 / Meta-Obstruction #14):
         *    tau_{0,b} = +1 (b != 0), tau_{a,b} = Re((1-i) i^{a.b}) = (-1)^{floor((a.b mod 4)/2)} (a != 0).
         *    S(tau^arrow) + I has exact rank 2 with spectrum (D/2)(1 +- sqrt(2D-1)) and 0 (x(D-2)). */
        double tau_arr[4096];
        tau_arr[0] = 0.0;
        for (int a = 0; a < D; a++) {
            for (int b = 0; b < D; b++) {
                if (a == 0 && b == 0) continue;
                int ab = __builtin_popcount(a & b) & 3;
                tau_arr[a * D + b] = (a == 0) ? 1.0 : ((ab <= 1) ? 1.0 : -1.0);
            }
        }
        double complex S_arr[64 * 64], V_arr[64 * 64], ep_arr[64], em_arr[64];
        double ev_arr[64], c1_arr[4096], c2_arr[4096];
        build_S_f2(tau_arr, S_arr, D);
        hermitian_eigen(S_arr, D, ev_arr, V_arr);
        double beta_arr = (ev_arr[0] - ev_arr[D - 1]) / norm_beta;
        double bulk_arr = 0.0, tr4_arr = 0.0;
        for (int j = 0; j < D; j++) {
            tr4_arr += pow(ev_arr[j], 4);
            if (j >= 1 && j <= D - 2) bulk_arr += ev_arr[j] * ev_arr[j];
        }
        for (int i = 0; i < D; i++) { ep_arr[i] = V_arr[i * D + 0]; em_arr[i] = V_arr[i * D + (D - 1)]; }
        pauli_expect_f2(ep_arr, c1_arr, D);
        pauli_expect_f2(em_arr, c2_arr, D);
        double F1_arr = 0, F2_arr = 0, G_arr = 0;
        for (int r = 0; r < D * D; r++) {
            F1_arr += pow(c1_arr[r], 4); F2_arr += pow(c2_arr[r], 4);
            G_arr += c1_arr[r]*c1_arr[r]*c2_arr[r]*c2_arr[r];
        }
        double J_arr = (F1_arr + F2_arr) / 8.0 + 1.25 * G_arr;

        /* 2. Random-initialization alternating maximization (measures diffuse-basin local max) */
        double best_rand = 0.0;
        double rand_tau[4096];
        double best_beta = beta_arr;
        double best_tau[4096];
        memcpy(best_tau, tau_arr, sizeof(double) * D * D);

        int trials = (m <= 3) ? 120 : (m == 4) ? 60 : (m == 5) ? 30 : 12;
        for (int tr = 0; tr < trials; tr++) {
            double complex p1[64], p2[64];
            random_unit_state(p1, D);
            random_unit_state(p2, D);
            if (tr % 3 == 1) {
                /* Real states initialization */
                for (int i = 0; i < D; i++) { p1[i] = creal(p1[i]); p2[i] = creal(p2[i]); }
                double n1=0, n2=0;
                for (int i = 0; i < D; i++) { n1 += creal(p1[i])*creal(p1[i]); n2 += creal(p2[i])*creal(p2[i]); }
                for (int i = 0; i < D; i++) { p1[i] /= sqrt(n1); p2[i] /= sqrt(n2); }
            }
            double c1[4096], c2[4096], tau[4096];
            double complex S[64 * 64];
            double prev = -1.0;
            int max_it = (m <= 5) ? 60 : 35;
            for (int it = 0; it < max_it; it++) {
                pauli_expect_f2(p1, c1, D);
                pauli_expect_f2(p2, c2, D);
                tau[0] = 0.0;
                for (int r = 1; r < D * D; r++) {
                    double diff = c1[r] - c2[r];
                    tau[r] = (diff >= 0.0) ? 1.0 : -1.0;
                }
                build_S_f2(tau, S, D);
                double l1, lD;
                extreme_eigs_fast(S, D, &l1, p1, &lD, p2);
                double beta = (l1 - lD) / norm_beta;
                if (beta > best_rand) {
                    best_rand = beta;
                    memcpy(rand_tau, tau, sizeof(double) * D * D);
                }
                if (beta > best_beta) {
                    best_beta = beta;
                    memcpy(best_tau, tau, sizeof(double) * D * D);
                }
                if (fabs(beta - prev) < 1e-10 && it > 3) break;
                prev = beta;
            }
        }
        /* Exact spectrum of random-basin best */
        double complex S_rnd[64 * 64], V_rnd[64 * 64];
        double ev_rnd[64];
        build_S_f2(rand_tau, S_rnd, D);
        hermitian_eigen(S_rnd, D, ev_rnd, V_rnd);
        best_rand = (ev_rnd[0] - ev_rnd[D - 1]) / norm_beta;
        double bulk_rnd = 0.0;
        for (int j = 1; j <= D - 2; j++) bulk_rnd += ev_rnd[j] * ev_rnd[j];

        /* 3. Explicit tensor-product Boolean seeds: S_{m1+m2} = (I + S_{m1}(sig)) (x) S_{m2}(tau) + S_{m1}(sig) (x) I */
        for (int m1 = 1; m1 < m; m1++) {
            int m2 = m - m1;
            int D1 = 1 << m1, D2 = 1 << m2;
            double tau[4096], c1[4096], c2[4096];
            double complex S[64 * 64], V[64 * 64], p1[64], p2[64];
            double evals[64];
            memset(tau, 0, sizeof(double) * D * D);
            for (int a1 = 0; a1 < D1; a1++)
              for (int b1 = 0; b1 < D1; b1++)
                for (int a2 = 0; a2 < D2; a2++)
                  for (int b2 = 0; b2 < D2; b2++) {
                      int a = (a1 << m2) | a2;
                      int b = (b1 << m2) | b2;
                      int idx1 = a1 * D1 + b1, idx2 = a2 * D2 + b2;
                      if (idx1 == 0 && idx2 == 0) tau[0] = 0.0;
                      else if (idx1 == 0) tau[a * D + b] = saved_tau[m2][idx2];
                      else if (idx2 == 0) tau[a * D + b] = saved_sig[m1][idx1];
                      else tau[a * D + b] = saved_sig[m1][idx1] * saved_tau[m2][idx2];
                  }
            double prev = -1.0;
            for (int it = 0; it < 20; it++) {
                build_S_f2(tau, S, D);
                hermitian_eigen(S, D, evals, V);
                double beta = (evals[0] - evals[D - 1]) / norm_beta;
                for (int i = 0; i < D; i++) { p1[i] = V[i * D + 0]; p2[i] = V[i * D + (D - 1)]; }
                if (beta > best_beta) {
                    best_beta = beta;
                    memcpy(best_tau, tau, sizeof(double) * D * D);
                }
                if (fabs(beta - prev) < 1e-10 && it > 2) break;
                prev = beta;
                pauli_expect_f2(p1, c1, D);
                pauli_expect_f2(p2, c2, D);
                tau[0] = 0.0;
                for (int r = 1; r < D * D; r++) tau[r] = (c1[r] - c2[r] >= 0.0) ? 1.0 : -1.0;
            }
        }
        memcpy(saved_tau[m], best_tau, sizeof(double) * D * D);

        /* Exact spectrum of overall best_tau */
        double complex S_best[64 * 64], V[64 * 64];
        double evals[64];
        build_S_f2(best_tau, S_best, D);
        hermitian_eigen(S_best, D, evals, V);
        best_beta = (evals[0] - evals[D - 1]) / norm_beta;
        double bulk = 0.0, tr4 = 0.0;
        for (int j = 0; j < D; j++) {
            tr4 += evals[j]*evals[j]*evals[j]*evals[j];
            if (j >= 1 && j <= D - 2) bulk += evals[j]*evals[j];
        }

        /* 4. 1-state alpha_m* alternating max + tensor seeds (e.g. |Hoggar>^{x2} at m=6) */
        double best_alpha = 0.0;
        double best_sig[4096];
        double complex best_apsi[64];
        for (int tr = 0; tr < trials; tr++) {
            double complex p1[64], dummy[64];
            random_unit_state(p1, D);
            random_unit_state(dummy, D);
            double c1a[4096], sig[4096];
            double complex S[64 * 64];
            double prev = -1.0;
            for (int it = 0; it < 40; it++) {
                pauli_expect_f2(p1, c1a, D);
                sig[0] = 0.0;
                for (int r = 1; r < D * D; r++) sig[r] = (c1a[r] >= 0.0) ? 1.0 : -1.0;
                build_S_f2(sig, S, D);
                double l1, lD;
                extreme_eigs_fast(S, D, &l1, p1, &lD, dummy);
                double a = l1 / norm_alpha;
                if (a > best_alpha) {
                    best_alpha = a;
                    memcpy(best_sig, sig, sizeof(double) * D * D);
                    memcpy(best_apsi, p1, sizeof(double complex) * D);
                }
                if (fabs(a - prev) < 1e-10 && it > 3) break;
                prev = a;
            }
        }
        for (int m1 = 1; m1 < m; m1++) {
            int m2 = m - m1;
            int D1 = 1 << m1, D2 = 1 << m2;
            double complex p1[64], S[64 * 64], Va[64 * 64];
            double c1a[4096], sig[4096], ev[64];
            for (int x1 = 0; x1 < D1; x1++)
              for (int x2 = 0; x2 < D2; x2++)
                p1[(x1 << m2) | x2] = saved_alpha_psi[m1][x1] * saved_alpha_psi[m2][x2];
            double prev = -1.0;
            for (int it = 0; it < 20; it++) {
                pauli_expect_f2(p1, c1a, D);
                double l1_state = 0.0;
                sig[0] = 0.0;
                for (int r = 1; r < D * D; r++) {
                    l1_state += fabs(c1a[r]);
                    sig[r] = (c1a[r] >= 0.0) ? 1.0 : -1.0;
                }
                double a_st = l1_state / norm_alpha;
                if (a_st > best_alpha) {
                    best_alpha = a_st;
                    memcpy(best_sig, sig, sizeof(double) * D * D);
                    memcpy(best_apsi, p1, sizeof(double complex) * D);
                }
                build_S_f2(sig, S, D);
                hermitian_eigen(S, D, ev, Va);
                for (int i = 0; i < D; i++) p1[i] = Va[i * D + 0];
                double a = ev[0] / norm_alpha;
                if (a > best_alpha) {
                    best_alpha = a;
                    memcpy(best_sig, sig, sizeof(double) * D * D);
                    memcpy(best_apsi, p1, sizeof(double complex) * D);
                }
                if (fabs(a - prev) < 1e-10 && it > 2) break;
                prev = a;
            }
        }
        memcpy(saved_sig[m], best_sig, sizeof(double) * D * D);
        memcpy(saved_alpha_psi[m], best_apsi, sizeof(double complex) * D);
        printf("  %d  %2d  |  %.6f   %.6f   %6.3f   %6.3f  |  %.6f   %.5f  |   %.6f   %.6f    %.5f     |  %.6f\n",
               m, D, beta_arr, bulk_arr / T2, J_arr, G_arr - 1.0,
               best_rand, bulk_rnd / T2,
               best_beta, bulk / T2, tr4 / (T2 * T2), best_alpha);
    }
    printf("\n");
}

/* ==================== EXP 1B: Z_p Indefinite (1,1) Spread beta_{Z_p}* ==================== */
static void wh_expect_zp(const double complex *psi, double complex *c, int p) {
    /* W_{a,b} |x> = omega^{b*x + a*b*(p+1)/2} |x+a mod p> */
    int inv2 = (p + 1) / 2;
    for (int a = 0; a < p; a++) {
        for (int b = 0; b < p; b++) {
            double complex acc = 0.0;
            int shift = (a * b * inv2) % p;
            for (int x = 0; x < p; x++) {
                int y = (x + a) % p;
                int ph = (b * x + shift) % p;
                double ang = 2.0 * M_PI * ph / p;
                acc += conj(psi[y]) * psi[x] * (cos(ang) + I * sin(ang));
            }
            c[a * p + b] = acc;
        }
    }
}

static void build_S_zp(const double complex *tau, double complex *S, int p) {
    int inv2 = (p + 1) / 2;
    memset(S, 0, sizeof(double complex) * p * p);
    for (int a = 0; a < p; a++) {
        for (int b = 0; b < p; b++) {
            if (a == 0 && b == 0) continue;
            double complex t = tau[a * p + b];
            int shift = (a * b * inv2) % p;
            for (int x = 0; x < p; x++) {
                int y = (x + a) % p;
                int ph = (b * x + shift) % p;
                double ang = 2.0 * M_PI * ph / p;
                S[y * p + x] += t * (cos(ang) + I * sin(ang));
            }
        }
    }
}

static void run_exp1_zp(void) {
    printf("=== EXP 1B: Prime Z_p Indefinite (1,1) Spread beta_{Z_p}* (unimodular Hermitian tau) ===\n");
    printf("   p  |  beta_Zp*  (lam1/s, -lamD/s)  bulk_frac |  J(e+,e-)   C(e+,e-)  F+/F-\n");
    printf("------+-----------------------------------------+------------------------------\n");
    int primes[] = {3, 5, 7, 11, 13, 17, 19};
    int np = 7;
    for (int ip = 0; ip < np; ip++) {
        int p = primes[ip];
        double T2 = (double)p * (p * p - 1);
        double norm_beta = sqrt(2.0 * T2);
        double norm_half = sqrt(0.5 * T2);
        double best_beta = 0.0;
        double complex best_tau[64 * 64];

        int trials = (p <= 11) ? 40 : 15;
        for (int tr = 0; tr < trials; tr++) {
            double complex p1[64], p2[64], c1[4096], c2[4096], tau[4096], S[64 * 64], V[64 * 64];
            double evals[64];
            random_unit_state(p1, p);
            random_unit_state(p2, p);
            double prev = -1.0;
            for (int it = 0; it < 40; it++) {
                wh_expect_zp(p1, c1, p);
                wh_expect_zp(p2, c2, p);
                tau[0] = 0.0;
                for (int a = 0; a < p; a++) {
                    for (int b = 0; b < p; b++) {
                        if (a == 0 && b == 0) continue;
                        double complex diff = c1[a * p + b] - c2[a * p + b];
                        /* Note: Tr(S Delta) = sum tau_r * conj(c1_r - c2_r) ? Wait:
                         * Tr(W_{a,b} Delta) = c1_{a,b} - c2_{a,b}, so to maximize Tr(S Delta),
                         * set tau_{a,b} = conj(c1_{a,b} - c2_{a,b}) / |...| (which satisfies tau_{-r} = conj(tau_r)!) */
                        double r = cabs(diff);
                        tau[a * p + b] = (r > 1e-15) ? (conj(diff) / r) : 1.0;
                    }
                }
                build_S_zp(tau, S, p);
                /* Symmetrize numerically */
                for (int i = 0; i < p; i++)
                    for (int j = i + 1; j < p; j++) {
                        double complex avg = 0.5 * (S[i*p + j] + conj(S[j*p + i]));
                        S[i*p + j] = avg; S[j*p + i] = conj(avg);
                    }
                hermitian_eigen(S, p, evals, V);
                for (int i = 0; i < p; i++) {
                    p1[i] = V[i * p + 0];
                    p2[i] = V[i * p + (p - 1)];
                }
                double beta = (evals[0] - evals[p - 1]) / norm_beta;
                if (beta > best_beta) {
                    best_beta = beta;
                    memcpy(best_tau, tau, sizeof(double complex) * p * p);
                }
                if (fabs(beta - prev) < 1e-10 && it > 3) break;
                prev = beta;
            }
        }
        double complex S[64 * 64], V[64 * 64], p1[64], p2[64], c1[4096], c2[4096];
        double evals[64];
        build_S_zp(best_tau, S, p);
        hermitian_eigen(S, p, evals, V);
        double bulk = 0.0;
        for (int j = 1; j <= p - 2; j++) bulk += evals[j] * evals[j];
        for (int i = 0; i < p; i++) { p1[i] = V[i * p + 0]; p2[i] = V[i * p + (p - 1)]; }
        wh_expect_zp(p1, c1, p);
        wh_expect_zp(p2, c2, p);
        double F1 = 0, F2 = 0, G = 0;
        for (int r = 0; r < p * p; r++) {
            double u1 = creal(c1[r])*creal(c1[r]) + cimag(c1[r])*cimag(c1[r]);
            double u2 = creal(c2[r])*creal(c2[r]) + cimag(c2[r])*cimag(c2[r]);
            F1 += u1 * u1; F2 += u2 * u2; G += u1 * u2;
        }
        double J = (F1 + F2) / 8.0 + 1.25 * G;
        printf("  %2d  |  %.6f  (%.4f, %.4f)   %.5f   |  %.5f   %.5f  %.2f/%.2f\n",
               p, best_beta, evals[0]/norm_half, -evals[p-1]/norm_half, bulk / T2, J, G - 1.0, F1, F2);
    }
    printf("\n");
}

/* ==================== EXP 2: OpenAI EPnI Shannon Entropy & Qubit Depolarizing Flow ==================== */
static double shannon_deficit_f2(const double *p, int N) {
    /* returns log(N) - H_1(p) = sum p_i log(N * p_i) >= 0 */
    double kl = 0.0;
    for (int i = 0; i < N; i++) {
        if (p[i] > 1e-18) kl += p[i] * log((double)N * p[i]);
    }
    return kl;
}

static void eval_entropic_f2(const double complex *p1, const double complex *p2, int m,
                             double *dH1, double *dH2, double *dHq, double *J_out, double *C_out) {
    int D = 1 << m;
    int N = D * D;
    double c1[1024], c2[1024], prob1[1024], prob2[1024], probq[1024];
    double complex z[1024];
    pauli_expect_f2(p1, c1, D);
    pauli_expect_f2(p2, c2, D);
    pauli_cross_f2(p1, p2, z, D);
    double F1 = 0, F2 = 0, G = 0;
    for (int r = 0; r < N; r++) {
        double u1 = c1[r]*c1[r], u2 = c2[r]*c2[r];
        double uq = creal(z[r])*creal(z[r]) + cimag(z[r])*cimag(z[r]);
        prob1[r] = u1 / D;
        prob2[r] = u2 / D;
        probq[r] = uq / D;
        F1 += u1 * u1; F2 += u2 * u2; G += u1 * u2;
    }
    *dH1 = shannon_deficit_f2(prob1, N);
    *dH2 = shannon_deficit_f2(prob2, N);
    *dHq = shannon_deficit_f2(probq, N);
    *J_out = (F1 + F2) / 8.0 + 1.25 * G;
    *C_out = G - 1.0;
}

/* Compute depolarizing semigroup flow t -> (dH1(t), dH2(t), dHq(t)) and von Neumann S(t) */
static void flow_probe_f2(const double complex *p1, const double complex *p2, int m) {
    int D = 1 << m;
    int N = D * D;
    double c1[1024], c2[1024];
    pauli_expect_f2(p1, c1, D);
    pauli_expect_f2(p2, c2, D);
    int wt[1024];
    for (int a = 0; a < D; a++)
        for (int b = 0; b < D; b++)
            wt[a * D + b] = __builtin_popcount(a | b);

    double ts[] = {0.0, 0.01, 0.02, 0.05, 0.15, 0.40};
    double dH_avg[6], dHq_arr[6];
    for (int it = 0; it < 6; it++) {
        double t = ts[it];
        double prob1[1024], prob2[1024], probq[1024], fhat[1024];
        double s1 = 0, s2 = 0;
        for (int r = 0; r < N; r++) {
            double damp = exp(-2.0 * t * wt[r]);
            prob1[r] = damp * c1[r] * c1[r];
            prob2[r] = damp * c2[r] * c2[r];
            s1 += prob1[r]; s2 += prob2[r];
            /* q(r;t) = (1/D^2) sum_s (-1)^{omega(r,s)} e^{-2t wt(s)} c1_s c2_s */
            fhat[r] = damp * c1[r] * c2[r];
        }
        for (int r = 0; r < N; r++) { prob1[r] /= s1; prob2[r] /= s2; }
        /* Symplectic WHT of fhat: swap a<->b then standard 2m-bit FWHT */
        double tmp[1024];
        for (int a = 0; a < D; a++)
            for (int b = 0; b < D; b++)
                tmp[b * D + a] = fhat[a * D + b];
        fwht_double(tmp, N);
        for (int r = 0; r < N; r++) probq[r] = tmp[r] / (double)N;
        dH_avg[it] = 0.5 * (shannon_deficit_f2(prob1, N) + shannon_deficit_f2(prob2, N));
        dHq_arr[it] = shannon_deficit_f2(probq, N);
    }
    double dt = 0.01;
    double d1_avg = (dH_avg[1] - dH_avg[0]) / dt;
    double d2_avg = (dH_avg[2] - 2*dH_avg[1] + dH_avg[0]) / (dt * dt);
    double d1_q = (dHq_arr[1] - dHq_arr[0]) / dt;
    double d2_q = (dHq_arr[2] - 2*dHq_arr[1] + dHq_arr[0]) / (dt * dt);
    printf("    Depol flow (m=%d): t=0: (dH_self=%.4f, dH_q=%.4f) | d/dt=(%.3f, %.3f) | d2/dt2=(%.2f, %.2f) | t=0.15: (%.4f, %.4f)\n",
           m, dH_avg[0], dHq_arr[0], d1_avg, d1_q, d2_avg, d2_q, dH_avg[4], dHq_arr[4]);
}

/* Simple finite-diff / coordinate gradient optimizer for entropic objective on F_2^m */
static void run_exp2_entropy(void) {
    printf("=== EXP 2: OpenAI EPnI — Shannon Entropy Deficits & Qubit Depolarizing Flow (F_2^m) ===\n");
    printf("  Reference: Half-MUB classical polytope has dH_self = ln(2) + ln(D/2)/D -> ln(2) = 0.6931, dH_q = 0.0000\n");
    printf("  Reference: Haar independent pair on F_2^m has dH_self ~ 0.7296, dH_q ~ 0.4228 (sum ~ 1.1524)\n");
    printf("  m   D  |  min (dH_self + 1*dH_q)  [self, cross, J, C]  |  min (dH_self + 5*dH_q)  [self, cross, J, C]\n");
    printf("---------+-----------------------------------------------+-----------------------------------------------\n");

    double lambdas[2] = {1.0, 5.0};
    for (int m = 2; m <= 4; m++) {
        int D = 1 << m;
        double best_val[2] = {1e9, 1e9};
        double b_self[2], b_q[2], b_J[2], b_C[2];
        double complex best_p1[2][32], best_p2[2][32];

        for (int il = 0; il < 2; il++) {
            double lam = lambdas[il];
            int trials = (m <= 3) ? 16 : 8;
            for (int tr = 0; tr < trials; tr++) {
                double complex p1[32], p2[32], g1[32], g2[32];
                random_unit_state(p1, D);
                random_unit_state(p2, D);
                double step = 0.25;
                for (int it = 0; it < 220; it++) {
                    double d1, d2, dq, J, C;
                    eval_entropic_f2(p1, p2, m, &d1, &d2, &dq, &J, &C);
                    double f0 = 0.5 * (d1 + d2) + lam * dq;
                    if (f0 < best_val[il]) {
                        best_val[il] = f0;
                        b_self[il] = 0.5 * (d1 + d2);
                        b_q[il] = dq; b_J[il] = J; b_C[il] = C;
                        memcpy(best_p1[il], p1, sizeof(double complex) * D);
                        memcpy(best_p2[il], p2, sizeof(double complex) * D);
                    }
                    /* Finite-difference Riemannian gradient */
                    double eps = 1e-6;
                    for (int k = 0; k < D; k++) {
                        double gr, gi;
                        p1[k] += eps;
                        double a1, a2, aq, aJ, aC;
                        eval_entropic_f2(p1, p2, m, &a1, &a2, &aq, &aJ, &aC);
                        gr = (0.5*(a1+a2) + lam*aq - f0) / eps;
                        p1[k] -= eps;
                        p1[k] += eps * I;
                        eval_entropic_f2(p1, p2, m, &a1, &a2, &aq, &aJ, &aC);
                        gi = (0.5*(a1+a2) + lam*aq - f0) / eps;
                        p1[k] -= eps * I;
                        g1[k] = gr + I * gi;

                        p2[k] += eps;
                        eval_entropic_f2(p1, p2, m, &a1, &a2, &aq, &aJ, &aC);
                        gr = (0.5*(a1+a2) + lam*aq - f0) / eps;
                        p2[k] -= eps;
                        p2[k] += eps * I;
                        eval_entropic_f2(p1, p2, m, &a1, &a2, &aq, &aJ, &aC);
                        gi = (0.5*(a1+a2) + lam*aq - f0) / eps;
                        p2[k] -= eps * I;
                        g2[k] = gr + I * gi;
                    }
                    /* Project tangent & line step */
                    double complex ip1 = 0, ip2 = 0;
                    for (int k = 0; k < D; k++) { ip1 += conj(p1[k])*g1[k]; ip2 += conj(p2[k])*g2[k]; }
                    double gn = 0;
                    for (int k = 0; k < D; k++) {
                        g1[k] -= creal(ip1) * p1[k];
                        g2[k] -= creal(ip2) * p2[k];
                        gn += creal(g1[k])*creal(g1[k]) + cimag(g1[k])*cimag(g1[k])
                            + creal(g2[k])*creal(g2[k]) + cimag(g2[k])*cimag(g2[k]);
                    }
                    if (gn < 1e-14) break;
                    double scale = step / sqrt(gn);
                    double complex t1[32], t2[32];
                    double n1 = 0, n2 = 0;
                    for (int k = 0; k < D; k++) {
                        t1[k] = p1[k] - scale * g1[k]; n1 += creal(t1[k])*creal(t1[k]) + cimag(t1[k])*cimag(t1[k]);
                        t2[k] = p2[k] - scale * g2[k]; n2 += creal(t2[k])*creal(t2[k]) + cimag(t2[k])*cimag(t2[k]);
                    }
                    for (int k = 0; k < D; k++) { t1[k] /= sqrt(n1); t2[k] /= sqrt(n2); }
                    double a1, a2, aq, aJ, aC;
                    eval_entropic_f2(t1, t2, m, &a1, &a2, &aq, &aJ, &aC);
                    if (0.5*(a1+a2) + lam*aq < f0) {
                        memcpy(p1, t1, sizeof(double complex)*D);
                        memcpy(p2, t2, sizeof(double complex)*D);
                        step *= 1.05; if (step > 0.5) step = 0.5;
                    } else {
                        step *= 0.5; if (step < 1e-6) break;
                    }
                }
            }
        }
        printf("  %d  %2d  |  %.5f [%.4f, %.4f, J=%.3f, C=%.3f] |  %.5f [%.4f, %.4f, J=%.3f, C=%.3f]\n",
               m, D, best_val[0], b_self[0], b_q[0], b_J[0], b_C[0],
               best_val[1], b_self[1], b_q[1], b_J[1], b_C[1]);
        flow_probe_f2(best_p1[1], best_p2[1], m);
    }
}

int main(void) {
    run_exp1_f2();
    run_exp1_zp();
    run_exp2_entropy();
    return 0;
}
