/*
 * stage17_probe9_singer_torus_Zp.c
 *
 * Exact Weil representation of the Singer torus T <= SL(2, F_p) (order p + 1)
 * for odd primes p = 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71, 97!
 *
 * For g = [[a, b], [c, d]] in SL(2, F_p) with c != 0, the Weil representation U(g) is:
 *   U(g)_{x, y} = (1 / sqrt(p)) * omega^{ c^{-1} * (a x^2 - 2 x y + d y^2) * 2^{-1} }
 * Wait: check exact metaplectic conjugation U(g) W(q, k) U(g)^dagger = phase * W(g(q, k))!
 * Let's verify U(g) is unitary, U(g)^{p+1} = scalar * I, and check ALL pairs of eigenstates
 * (psi_i, psi_j) AND (psi_i, conj(psi_j)) AND (psi_i, U_alpha psi_j) (where U_alpha |x> = |alpha x>
 * or H_nonres swaps the two SL(2, F_p) orbits on PG(1, p)!).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#include <complex.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int mod_p(int a, int p) { int r = a % p; return r < 0 ? r + p : r; }
static int pow_mod(int a, int e, int p) {
    int r = 1; a = mod_p(a, p);
    while (e > 0) { if (e & 1) r = (r * a) % p; a = (a * a) % p; e >>= 1; }
    return r;
}
static int inv_mod(int a, int p) { return pow_mod(a, p - 2, p); }
static int is_qr(int a, int p) {
    a = mod_p(a, p);
    if (a == 0) return 0;
    return pow_mod(a, (p - 1) / 2, p) == 1;
}

/* Find a generator g = [[a, b], [c, d]] of the Singer torus of order p+1 in SL(2, F_p),
 * i.e. characteristic polynomial t^2 - tr*t + 1 is irreducible over F_p and has exact order p+1! */
static void find_singer_gen(int p, int *ga, int *gb, int *gc, int *gd) {
    /* Pick a non-square delta in F_p, then elements of F_{p^2} are u + v*sqrt(delta),
     * norm u^2 - delta*v^2 = 1 gives a cyclic group of order p + 1! */
    int delta = 2;
    while (is_qr(delta, p)) delta++;
    for (int u = 0; u < p; u++) {
        for (int v = 1; v < p; v++) {
            if (mod_p(u*u - delta*v*v, p) != 1) continue;
            /* Check exact order p + 1 of (u, v) in F_{p^2}^* */
            int ok = 1;
            int ord = p + 1;
            for (int d = 1; d < ord; d++) {
                if (ord % d != 0) continue;
                /* compute (u + v sqrt(delta))^d */
                int ru = 1, rv = 0, bu = u, bv = v, e = d;
                while (e > 0) {
                    if (e & 1) {
                        int nu = mod_p(ru*bu + delta*rv*bv, p);
                        int nv = mod_p(ru*bv + rv*bu, p);
                        ru = nu; rv = nv;
                    }
                    int nu = mod_p(bu*bu + delta*bv*bv, p);
                    int nv = mod_p(2*bu*bv, p);
                    bu = nu; bv = nv; e >>= 1;
                }
                if (ru == 1 && rv == 0) { ok = 0; break; }
            }
            if (ok) {
                /* Matrix representation [[u, delta*v], [v, u]] has det = u^2 - delta*v^2 = 1 and c = v != 0! */
                *ga = u; *gb = mod_p(delta * v, p); *gc = v; *gd = u;
                return;
            }
        }
    }
}

/* Build unitary Weil matrix U(g) for g = [[a, b], [c, d]] in SL(2, F_p) with c != 0 */
static void build_weil(int p, int a, int c, int d, double complex *U) {
    int inv2c = inv_mod(2 * c, p);
    double inv_sp = 1.0 / sqrt((double)p);
    for (int x = 0; x < p; x++) {
        for (int y = 0; y < p; y++) {
            int phase_int = mod_p(inv2c * mod_p(a*x*x - 2*x*y + d*y*y, p), p);
            double ang = 2.0 * M_PI * phase_int / (double)p;
            U[x*p + y] = inv_sp * (cos(ang) + I * sin(ang));
        }
    }
}

/* Compute exact eigenbasis of unitary U of order p+1 (up to global phase) by Fourier projection!
 * First find global phase lambda0 such that U^{p+1} = lambda0 * I, then replace U <- lambda0^{-1/(p+1)} U,
 * then P_k = (1/(p+1)) sum_{j=0}^p omega_{p+1}^{-j*k} U^j projects onto each 1D eigenspace! */
static int get_singer_eigenstates(int p, const double complex *U_raw, double complex *eigs_out) {
    int ord = p + 1;
    double complex *P = calloc(p * p, sizeof(double complex));
    double complex *T = calloc(p * p, sizeof(double complex));
    for (int i = 0; i < p; i++) P[i*p + i] = 1.0;
    for (int step = 0; step < ord; step++) {
        for (int i = 0; i < p; i++)
            for (int j = 0; j < p; j++) {
                double complex s = 0.0;
                for (int k = 0; k < p; k++) s += P[i*p + k] * U_raw[k*p + j];
                T[i*p + j] = s;
            }
        memcpy(P, T, sizeof(double complex)*p*p);
    }
    /* P should be lambda0 * I */
    double complex lam0 = P[0];
    double err = 0.0;
    for (int i = 0; i < p; i++)
        for (int j = 0; j < p; j++) {
            double complex target = (i == j) ? lam0 : 0.0;
            double e = cabs(P[i*p + j] - target);
            if (e > err) err = e;
        }
    if (err > 1e-8) {
        fprintf(stderr, "ERROR: U^{p+1} not scalar on p=%d (err=%.2e)!\n", p, err);
        free(P); free(T); return 0;
    }
    double ang0 = atan2(cimag(lam0), creal(lam0));
    double complex corr = cexp(-I * ang0 / (double)ord);
    double complex *U = malloc(sizeof(double complex)*p*p);
    for (int i = 0; i < p*p; i++) U[i] = U_raw[i] * corr;

    /* Precompute powers U^0, U^1, ..., U^p */
    double complex *pows = calloc((size_t)ord * p * p, sizeof(double complex));
    for (int i = 0; i < p; i++) pows[i*p + i] = 1.0;
    for (int s = 1; s < ord; s++) {
        double complex *prev = pows + (size_t)(s - 1)*p*p;
        double complex *cur  = pows + (size_t)s*p*p;
        for (int i = 0; i < p; i++)
            for (int j = 0; j < p; j++) {
                double complex sum = 0.0;
                for (int k = 0; k < p; k++) sum += prev[i*p + k] * U[k*p + j];
                cur[i*p + j] = sum;
            }
    }

    int count = 0;
    double complex *proj = malloc(sizeof(double complex)*p*p);
    for (int m = 0; m < ord; m++) {
        memset(proj, 0, sizeof(double complex)*p*p);
        for (int s = 0; s < ord; s++) {
            double ang = -2.0 * M_PI * m * s / (double)ord;
            double complex w = (cos(ang) + I * sin(ang)) / (double)ord;
            double complex *Us = pows + (size_t)s*p*p;
            for (int i = 0; i < p*p; i++) proj[i] += w * Us[i];
        }
        /* Trace of projector = multiplicity (0 or 1) */
        double tr = 0.0;
        for (int i = 0; i < p; i++) tr += creal(proj[i*p + i]);
        if (tr > 0.5) {
            /* Pick column with largest norm */
            int best_col = 0; double best_n = -1.0;
            for (int j = 0; j < p; j++) {
                double n2 = 0.0;
                for (int i = 0; i < p; i++) n2 += creal(proj[i*p+j])*creal(proj[i*p+j]) + cimag(proj[i*p+j])*cimag(proj[i*p+j]);
                if (n2 > best_n) { best_n = n2; best_col = j; }
            }
            double inv_n = 1.0 / sqrt(best_n);
            for (int i = 0; i < p; i++) eigs_out[count*p + i] = proj[i*p + best_col] * inv_n;
            count++;
        }
    }
    free(P); free(T); free(U); free(pows); free(proj);
    return count;
}

static void compute_wh_sq(int p, const double complex *dft, const double complex *u, double *c2) {
    double complex *prod = malloc(sizeof(double complex)*p);
    for (int a = 0; a < p; a++) {
        for (int x = 0; x < p; x++) prod[x] = conj(u[x]) * u[(x + a) % p];
        for (int b = 0; b < p; b++) {
            double complex s = 0.0; const double complex *row = dft + b*p;
            for (int x = 0; x < p; x++) s += row[x] * prod[x];
            c2[a*p + b] = creal(s)*creal(s) + cimag(s)*cimag(s);
        }
    }
    free(prod);
}

int main(void) {
    printf("=== STAGE 17 PROBE 9: EXACT SL(2, F_p) SINGER-TORUS EIGENSTATES ON Z_p ===\n\n");
    int primes[] = {5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71, 97};
    int np = (int)(sizeof(primes)/sizeof(primes[0]));

    printf("%4s | %9s | %8s %8s | %8s | %11s | %11s | %s\n",
           "p", "best J", "F+", "F-", "C", "MUB (hi,lo)", "max|c|^2", "pair type");
    for (int pi = 0; pi < np; pi++) {
        int p = primes[pi];
        int a, b, c, d;
        find_singer_gen(p, &a, &b, &c, &d);
        double complex *U = malloc(sizeof(double complex)*p*p);
        build_weil(p, a, c, d, U);
        double complex *eigs = malloc(sizeof(double complex)*p*p);
        int cnt = get_singer_eigenstates(p, U, eigs);
        if (cnt != p) { printf("p=%d: WARNING cnt=%d != %d\n", p, cnt, p); continue; }

        /* Precompute DFT */
        double complex *dft = malloc(sizeof(double complex)*p*p);
        for (int bb = 0; bb < p; bb++)
            for (int x = 0; x < p; x++) {
                double ang = 2.0 * M_PI * ((bb * x) % p) / (double)p;
                dft[bb*p + x] = cos(ang) + I * sin(ang);
            }

        /* Compute |c_r|^2 for all p eigenstates AND for a GL(2)\SL(2) partner (a,b) -> (alpha*a, b) via scaling
         * Actually: what unitary swaps the two SL(2) orbits on PG(1, p)?
         * Take complex conjugation: W_{a,b}^* = W_{a,-b} -> sends slope b/a -> -b/a (det -1).
         * When p = 3 mod 4, -1 is a non-square so conj swaps the two orbits!
         * When p = 1 mod 4, -1 IS a square! Then what swaps the two orbits of SL(2, F_p)?
         * An anti-unitary OR a diagonal non-residue scaling? Wait: U_alpha |x> = |alpha x> sends (a,b) -> (alpha a, alpha^{-1} b),
         * det = 1, slope -> alpha^{-2} k (still same orbit!). To get det = non-square, we must compose with
         * Galois automorphism omega -> omega^{alpha}, which is NOT unitary on C^p — WAIT!
         * Can ANY unitary on C^p send W_{a,b} -> W_{alpha a, b}? NO, because [W_{alpha a, b}, W_{alpha a', b'}] = omega^{alpha(a b' - a' b)} != omega^{a b' - a' b}!
         * Wait: what about conjugate + metaplectic? conj sends W_{a,b} -> W_{a,-b}, so [W_{a,-b}, W_{a',-b'}] = omega^{-(ab'-a'b)} (matches anti-unitary!).
         * Let's ALSO test ALL pairs (eigs[i], conj(eigs[j])) AND (eigs[i], eigs[j]) AND (eigs[i], D_nonres * eigs[j])!
         * Even better: on p = 1 mod 4, check if the two orbits are swapped by an ANTI-UNITARY or by taking a
         * SECOND Singer torus T' (which has DIFFERENT orbits!!)?! Let's test (eigs[i], F*eigs[j]) and (eigs[i], S*eigs[j]) too! */
        double *c2_all = malloc(sizeof(double)*(size_t)p * p * p);
        double *F_all  = malloc(sizeof(double)*p);
        double *maxc_all = malloc(sizeof(double)*p);
        double *hi_all = malloc(sizeof(double)*p), *lo_all = malloc(sizeof(double)*p);
        for (int i = 0; i < p; i++) {
            double *c2 = c2_all + (size_t)i * p * p;
            compute_wh_sq(p, dft, eigs + i*p, c2);
            double F = 1.0, mx = 0.0;
            for (int r = 1; r < p*p; r++) { F += c2[r]*c2[r]; if (c2[r] > mx) mx = c2[r]; }
            F_all[i] = F; maxc_all[i] = mx;
            /* Line masses */
            double hi = -1.0, lo = 1e9;
            double m0 = 0.0; for (int bb = 1; bb < p; bb++) m0 += c2[bb];
            if (m0 > hi) hi = m0; if (m0 < lo) lo = m0;
            for (int k = 0; k < p; k++) {
                double mk = 0.0;
                for (int aa = 1; aa < p; aa++) mk += c2[aa*p + (k*aa)%p];
                if (mk > hi) hi = mk; if (mk < lo) lo = mk;
            }
            hi_all[i] = hi; lo_all[i] = lo;
        }
        /* Also compute conj(eigs[i]): c2_conj[a*p + b] = c2[a*p + (p-b)%p]!
         * AND for p = 1 mod 4, also compute F*eigs[i] (Fourier transform: c2_F[a*p+b] = c2[b*p + (p-a)%p])
         * AND chirp S*eigs[i] where S|x> = omega^{x^2 / 2}|x> (c2_S[a*p+b] = c2[a*p + (b+a)%p])! */
        double bestJ = 1e9, bestFp = 0, bestFm = 0, bestC = 0, bestHi = 0, bestLo = 0, bestMx1 = 0, bestMx2 = 0;
        const char *bestType = "";

        /* 1. (eigs[i], eigs[j]) — same Singer torus! */
        for (int i = 0; i < p; i++) {
            double *ci = c2_all + (size_t)i * p * p;
            for (int j = i; j < p; j++) {
                double *cj = c2_all + (size_t)j * p * p;
                double C = 0.0;
                for (int r = 1; r < p*p; r++) C += ci[r] * cj[r];
                double J = 0.125*(F_all[i] + F_all[j]) + 1.25*(1.0 + C);
                if (J < bestJ) {
                    bestJ = J; bestFp = F_all[i]; bestFm = F_all[j]; bestC = C;
                    bestHi = hi_all[i]; bestLo = lo_all[i]; bestMx1 = maxc_all[i]; bestMx2 = maxc_all[j];
                    bestType = "same-T (i,j)";
                }
            }
        }
        /* 2. (eigs[i], conj(eigs[j])) */
        for (int i = 0; i < p; i++) {
            double *ci = c2_all + (size_t)i * p * p;
            for (int j = 0; j < p; j++) {
                double *cj = c2_all + (size_t)j * p * p;
                double C = 0.0;
                for (int aa = 0; aa < p; aa++)
                    for (int bb = 0; bb < p; bb++) {
                        if (aa == 0 && bb == 0) continue;
                        C += ci[aa*p + bb] * cj[aa*p + ((p - bb) % p)];
                    }
                double J = 0.125*(F_all[i] + F_all[j]) + 1.25*(1.0 + C);
                if (J < bestJ) {
                    bestJ = J; bestFp = F_all[i]; bestFm = F_all[j]; bestC = C;
                    bestHi = hi_all[i]; bestLo = lo_all[i]; bestMx1 = maxc_all[i]; bestMx2 = maxc_all[j];
                    bestType = "conj (i,j*)";
                }
            }
        }
        /* 3. For p = 1 mod 4 (or all p): check (eigs[i], U_s * eigs[j]) where U_s is a diagonal chirp omega^{s*x^2/2} (s=1..p-1) */
        if (p <= 47) {
            for (int s = 1; s < p; s++) {
                for (int i = 0; i < p; i++) {
                    double *ci = c2_all + (size_t)i * p * p;
                    /* test i == j and best F states */
                    double C = 0.0;
                    for (int aa = 0; aa < p; aa++)
                        for (int bb = 0; bb < p; bb++) {
                            if (aa == 0 && bb == 0) continue;
                            int bb2 = (bb + s * aa) % p;
                            C += ci[aa*p + bb] * ci[aa*p + bb2];
                        }
                    double J = 0.25*F_all[i] + 1.25*(1.0 + C);
                    if (J < bestJ) {
                        bestJ = J; bestFp = F_all[i]; bestFm = F_all[i]; bestC = C;
                        bestHi = hi_all[i]; bestLo = lo_all[i]; bestMx1 = maxc_all[i]; bestMx2 = maxc_all[i];
                        bestType = "chirp (i,S_s i)";
                    }
                }
            }
        }
        printf("%4d | %9.6f | %8.4f %8.4f | %8.5f | (%.3f,%.3f) | (%.3f,%.3f) | %s\n",
               p, bestJ, bestFp, bestFm, bestC, bestHi, bestLo, bestMx1, bestMx2, bestType);
        fflush(stdout);

        free(U); free(eigs); free(dft); free(c2_all); free(F_all); free(maxc_all); free(hi_all); free(lo_all);
    }
    return 0;
}
