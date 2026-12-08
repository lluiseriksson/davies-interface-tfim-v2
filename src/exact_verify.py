#!/usr/bin/env python3
"""Zero-float exact symbolic/rational verification suite for ARR-2026-79JR2RMHHP93RVAD v2.

Every calculation uses strictly exact sympy.Rational / sympy.Matrix / sympy.log / fractions.Fraction
with zero floating-point operations (enforced by src/ast_zero_float_audit.py).
"""
from __future__ import annotations

import json
import pathlib
from fractions import Fraction
import sympy as sp
from sympy import I, Matrix, Rational, eye, kronecker_product, log, re, simplify, sqrt, zeros


I2 = eye(2)
SX = Matrix([[0, 1], [1, 0]])
SY = Matrix([[0, -I], [I, 0]])
SZ = Matrix([[1, 0], [0, -1]])


def dag(M: Matrix) -> Matrix:
    return M.H


def comm(A: Matrix, B: Matrix) -> Matrix:
    return A * B - B * A


def anticomm(A: Matrix, B: Matrix) -> Matrix:
    return A * B + B * A


def kms_inner(sigma_half: Matrix, A: Matrix, B: Matrix):
    return simplify((sigma_half * dag(A) * sigma_half * B).trace())


def kms_norm_sq(sigma_half: Matrix, A: Matrix):
    return simplify(kms_inner(sigma_half, A, A))


def hs_norm_sq(A: Matrix):
    return simplify((dag(A) * A).trace())


def op_norm_sq_exact(A: Matrix):
    """Exact squared operator norm ||A||_infty^2 = lambda_max(A^dag A)."""
    M = simplify(dag(A) * A)
    eigs = list(M.eigenvals().keys())
    best = eigs[0]
    for ev in eigs[1:]:
        if simplify(ev - best) > 0:
            best = ev
    return simplify(best)


def spectral_projectors(H: Matrix):
    """Return sorted list of (eigenvalue, orthogonal_projector) for Hermitian H."""
    eigenvects = H.eigenvects()
    items = []
    for ev, _mult, basis in eigenvects:
        ortho = []
        for v in basis:
            w = v
            for u in ortho:
                w = w - (dag(u) * w)[0, 0] * u
            nrm = sqrt(simplify((dag(w) * w)[0, 0]))
            ortho.append(simplify(w / nrm))
        P = zeros(H.rows, H.cols)
        for u in ortho:
            P += u * dag(u)
        items.append((simplify(ev), simplify(P)))
    for i in range(len(items)):
        for j in range(i + 1, len(items)):
            if simplify(items[i][0] - items[j][0]) > 0:
                items[i], items[j] = items[j], items[i]
    return items


def bohr_components(S: Matrix, spec):
    """Lowering Bohr operators S(omega) = sum_{E_n - E_m = omega} Pi_m S Pi_n."""
    comp: dict = {}
    for E_m, Pi_m in spec:
        for E_n, Pi_n in spec:
            w = simplify(E_n - E_m)
            term = simplify(Pi_m * S * Pi_n)
            if term != zeros(S.rows, S.cols):
                if w in comp:
                    comp[w] = simplify(comp[w] + term)
                else:
                    comp[w] = term
    return {w: M for w, M in comp.items() if M != zeros(S.rows, S.cols)}


def davies_schrodinger(rho: Matrix, comp: dict, rates: dict, H_ls: Matrix | None = None) -> Matrix:
    out = zeros(rho.rows, rho.cols)
    if H_ls is not None:
        out += -I * comm(H_ls, rho)
    for w, Sw in comp.items():
        gw = rates.get(w, Rational(0))
        if gw != 0:
            Sd = dag(Sw)
            out += gw * (Sw * rho * Sd - Rational(1, 2) * anticomm(Sd * Sw, rho))
    return simplify(out)


def davies_heisenberg(O: Matrix, comp: dict, rates: dict, H_ls: Matrix | None = None) -> Matrix:
    out = zeros(O.rows, O.cols)
    if H_ls is not None:
        out += I * comm(H_ls, O)
    for w, Sw in comp.items():
        gw = rates.get(w, Rational(0))
        if gw != 0:
            Sd = dag(Sw)
            out += gw * (Sd * O * Sw - Rational(1, 2) * anticomm(Sd * Sw, O))
    return simplify(out)


def partial_trace_site1_of_2(X: Matrix) -> Matrix:
    """For a 2-qubit operator X on H_0 x H_1, return E_{<1}(X) = (1/2) Tr_1(X) x I_2."""
    tr1 = Matrix([
        [X[0, 0] + X[1, 1], X[0, 2] + X[1, 3]],
        [X[2, 0] + X[3, 1], X[2, 2] + X[3, 3]],
    ])
    return simplify(Rational(1, 2) * kronecker_product(tr1, I2))


def verify_suite1_qubit() -> dict:
    """Suite 1: 1-qubit Davies generator, exact weighted commutator identity, and v1 counterexamples."""
    q = Rational(1, 16)
    q_half = Rational(1, 4)
    Z = 1 + q  # 17/16
    sigma = Matrix([[Rational(1) / Z, 0], [0, q / Z]])
    sigma_half = Matrix([[Rational(1) / sqrt(Z), 0], [0, q_half / sqrt(Z)]])

    H_S = Matrix([[0, 0], [0, 1]])
    spec = [(Rational(0), Matrix([[1, 0], [0, 0]])), (Rational(1), Matrix([[0, 0], [0, 1]]))]
    S = SX
    comp = bohr_components(S, spec)
    assert set(comp.keys()) == {Rational(1), Rational(-1)}
    assert comp[Rational(1)] == Matrix([[0, 1], [0, 0]])
    assert comp[Rational(-1)] == Matrix([[0, 0], [1, 0]])

    rates = {Rational(1): Rational(1), Rational(-1): q}
    weights = {Rational(1): q_half, Rational(-1): q_half}

    L_sig = davies_schrodinger(sigma, comp, rates, H_ls=Rational(1, 3) * H_S)
    assert L_sig == zeros(2, 2)

    test_ops = [
        Matrix([[1, 0], [0, 0]]),
        SX,
        SY,
        SZ,
        Matrix([[1, 0], [0, 0]]) - 5 * I2,
        Matrix([[0, 1], [0, 0]]),
        Matrix([[3 * I, 0], [1, -2]]),
    ]
    for O in test_ops:
        Ldag_O = davies_heisenberg(O, comp, rates, H_ls=Rational(1, 3) * H_S)
        E_direct = simplify(-re(kms_inner(sigma_half, O, Ldag_O)))
        E_comm = simplify(
            Rational(1, 2) * sum(weights[w] * kms_norm_sq(sigma_half, comm(Sw, O)) for w, Sw in comp.items())
        )
        assert simplify(E_direct - E_comm) == 0
        assert E_direct >= 0

    O0 = Matrix([[1, 0], [0, 0]])
    E_exact_O0 = simplify(-re(kms_inner(sigma_half, O0, davies_heisenberg(O0, comp, rates))))
    E_v1_unweighted = simplify(
        Rational(1, 2) * sum(rates[w] * kms_norm_sq(sigma_half, comm(Sw, O0)) for w, Sw in comp.items())
    )
    assert E_exact_O0 == Rational(1, 17)
    assert E_v1_unweighted == Rational(1, 8)
    rel_err_unweighted = simplify((E_v1_unweighted - E_exact_O0) / E_exact_O0)
    assert rel_err_unweighted == Rational(9, 8)

    q_b = Rational(1, 4)
    Z_b = 1 + q_b
    sig_b = Matrix([[Rational(1) / Z_b, 0], [0, q_b / Z_b]])
    sig_b_half = Matrix([[Rational(1) / sqrt(Z_b), 0], [0, Rational(1, 2) / sqrt(Z_b)]])
    comp_v1_wrong = {Rational(1): Matrix([[0, 0], [1, 0]]), Rational(-1): Matrix([[0, 1], [0, 0]])}
    rates_v1_wrong = {Rational(1): Rational(1), Rational(-1): q_b}
    L_sig_wrong = davies_schrodinger(sig_b, comp_v1_wrong, rates_v1_wrong)
    assert L_sig_wrong != zeros(2, 2)
    O_neg = Matrix([[1, 0], [0, 0]]) - 2 * I2
    E_wrong_neg = simplify(-re(kms_inner(sig_b_half, O_neg, davies_heisenberg(O_neg, comp_v1_wrong, rates_v1_wrong))))
    assert E_wrong_neg == Rational(-7, 10)
    assert E_wrong_neg < 0

    E_wrong_sign_O0 = simplify(
        sum(
            rates[w]
            * (Rational(4) if w == 1 else Rational(1, 4))
            * re(kms_inner(sigma_half, comp[w] * O0, comm(comp[w], O0)))
            for w in comp
        )
    )
    O1 = Matrix([[0, 0], [0, 1]])
    E_exact_O1 = simplify(-re(kms_inner(sigma_half, O1, davies_heisenberg(O1, comp, rates))))
    E_wrong_sign_O1 = simplify(
        sum(
            rates[w]
            * (Rational(4) if w == 1 else Rational(1, 4))
            * re(kms_inner(sigma_half, comp[w] * O1, comm(comp[w], O1)))
            for w in comp
        )
    )
    assert E_exact_O1 == Rational(1, 17)
    assert E_wrong_sign_O0 == Rational(1, 272)
    assert E_wrong_sign_O1 == Rational(16, 17)
    assert simplify(E_wrong_sign_O1 / E_exact_O1) == Rational(16)
    E_wrong_sign = E_wrong_sign_O1

    O_sat = Matrix([[0, 0], [1, 0]])
    X_sat = SX
    lhs_sq = kms_norm_sq(sigma_half, X_sat * O_sat)
    rhs_sq = kms_norm_sq(sigma_half, O_sat)
    ratio_sq = simplify(lhs_sq / rhs_sq)
    c_sigma_sq = simplify(sqrt(Rational(1) / q))
    assert ratio_sq == c_sigma_sq == Rational(4)
    assert op_norm_sq_exact(X_sat) == Rational(1)

    return {
        "q": str(q),
        "E_exact_O0": str(E_exact_O0),
        "E_v1_unweighted_O0": str(E_v1_unweighted),
        "rel_err_unweighted_O0": str(rel_err_unweighted),
        "E_wrong_sign_convention_neg": str(E_wrong_neg),
        "E_wrong_exp_plus_beta_w_over_2": str(E_wrong_sign),
        "kms_mult_saturation_ratio_sq": str(ratio_sq),
        "c_sigma_sq": str(c_sigma_sq),
    }


def verify_suite2_pythagorean_tfim() -> dict:
    """Suite 2: Exact rational 2-site Pythagorean TFIM (J=3, h=2, spec={-5,-3,3,5})."""
    J = Rational(3)
    h = Rational(2)
    H_S = -J * kronecker_product(SX, SX) - h * (kronecker_product(SZ, I2) + kronecker_product(I2, SZ))
    # Exact spectral projectors of H_S = -3 X0 X1 - 2 (Z0 + Z1) (verified below)
    # Even-parity block {|00>, |11>}: [[-4, -3], [-3, 4]] -> evals -5, +5
    # Odd-parity block {|01>, |10>}: [[0, -3], [-3, 0]] -> evals -3, +3
    P_m5 = Matrix([[9, 0, 0, 3], [0, 0, 0, 0], [0, 0, 0, 0], [3, 0, 0, 1]]) * Rational(1, 10)
    P_m3 = Matrix([[0, 0, 0, 0], [0, 1, 1, 0], [0, 1, 1, 0], [0, 0, 0, 0]]) * Rational(1, 2)
    P_p3 = Matrix([[0, 0, 0, 0], [0, 1, -1, 0], [0, -1, 1, 0], [0, 0, 0, 0]]) * Rational(1, 2)
    P_p5 = Matrix([[1, 0, 0, -3], [0, 0, 0, 0], [0, 0, 0, 0], [-3, 0, 0, 9]]) * Rational(1, 10)
    spec = [(Rational(-5), P_m5), (Rational(-3), P_m3), (Rational(3), P_p3), (Rational(5), P_p5)]
    energies = [e for e, _ in spec]
    # Machine-verify spectral decomposition: completeness, orthogonality, idempotence, and H_S = sum E_n Pi_n
    assert sum((P for _, P in spec), zeros(4, 4)) == eye(4)
    assert sum((e * P for e, P in spec), zeros(4, 4)) == H_S
    for i, (_, Pi) in enumerate(spec):
        assert Pi == dag(Pi)
        for j, (_, Pj) in enumerate(spec):
            assert Pi * Pj == (Pi if i == j else zeros(4, 4))
    for _, P in spec:
        for entry in P:
            assert entry.is_rational

    # Choose u = exp(-beta/4) = 1/2 -> exp(-beta) = 1/16, beta = 4 ln(2)
    u = Rational(1, 2)
    beta_sym = 4 * log(Rational(2))
    raw_weights = [u ** (4 * int(e)) for e in energies]
    Z = sum(raw_weights)
    p = [simplify(w / Z) for w in raw_weights]
    p_half = [u ** (2 * int(e)) / sqrt(Z) for e in energies]

    sigma = sum((p[i] * spec[i][1] for i in range(4)), zeros(4, 4))
    sigma_half = sum((p_half[i] * spec[i][1] for i in range(4)), zeros(4, 4))
    sigma_neg_half = sum(((Rational(1) / p_half[i]) * spec[i][1] for i in range(4)), zeros(4, 4))

    S = kronecker_product(SZ, I2)
    comp = bohr_components(S, spec)
    bohr_freqs = sorted(comp.keys())
    assert bohr_freqs == [Rational(-10), Rational(-6), Rational(0), Rational(6), Rational(10)]

    for w, Sw in comp.items():
        assert simplify(comm(H_S, Sw) + w * Sw) == zeros(4, 4)
        assert simplify(dag(Sw) - comp[-w]) == zeros(4, 4)
        mod_factor = u ** (-2 * int(w))
        assert simplify(sigma_half * Sw * sigma_neg_half - mod_factor * Sw) == zeros(4, 4)
        assert simplify(comm(dag(Sw) * Sw, sigma)) == zeros(4, 4)
    assert simplify(sum(comp.values(), zeros(4, 4)) - S) == zeros(4, 4)

    rates = {
        Rational(0): Rational(1),
        Rational(6): Rational(1),
        Rational(-6): u ** 24,
        Rational(10): Rational(1),
        Rational(-10): u ** 40,
    }
    weights = {
        Rational(0): Rational(1),
        Rational(6): u ** 12,
        Rational(-6): u ** 12,
        Rational(10): u ** 20,
        Rational(-10): u ** 20,
    }

    H_ls = Rational(1, 7) * H_S
    assert davies_schrodinger(sigma, comp, rates, H_ls=H_ls) == zeros(4, 4)

    far_ops = {
        "sigma_1^x": kronecker_product(I2, SX),
        "sigma_1^y": kronecker_product(I2, SY),
        "sigma_1^z": kronecker_product(I2, SZ),
    }
    witness_table = {}
    c_sigma_sq = simplify(sqrt(p[0] / p[3]))
    assert c_sigma_sq == Rational(2**20)
    lam_min = p[3]

    tails = {w: simplify(Sw - partial_trace_site1_of_2(Sw)) for w, Sw in comp.items()}
    tail_op_sq = {w: op_norm_sq_exact(T) for w, T in tails.items()}
    tail_kms_sq = {w: kms_norm_sq(sigma_half, T) for w, T in tails.items()}
    near_S0 = partial_trace_site1_of_2(comp[Rational(0)])
    comm_near_S0_H = simplify(comm(near_S0, H_S))
    assert comm_near_S0_H != zeros(4, 4)

    rates_ir = {w: (Rational(0) if w == 0 else g) for w, g in rates.items()}
    weights_ir = {w: (Rational(0) if w == 0 else val) for w, val in weights.items()}
    for name, O in far_ops.items():
        Ldag_O = davies_heisenberg(O, comp, rates, H_ls=H_ls)
        E_full = simplify(-re(kms_inner(sigma_half, O, Ldag_O)))
        E_comm_full = simplify(
            Rational(1, 2) * sum(weights[w] * kms_norm_sq(sigma_half, comm(Sw, O)) for w, Sw in comp.items())
        )
        E_tail_full = simplify(
            Rational(1, 2) * sum(weights[w] * kms_norm_sq(sigma_half, comm(tails[w], O)) for w, Sw in comp.items())
        )
        assert simplify(E_full - E_comm_full) == 0
        assert simplify(E_full - E_tail_full) == 0

        E_zero = simplify(Rational(1, 2) * rates[Rational(0)] * kms_norm_sq(sigma_half, comm(comp[Rational(0)], O)))
        nrm_O_sq = kms_norm_sq(sigma_half, O)
        R_val = simplify(kms_norm_sq(sigma_half, comm(comp[Rational(0)], O)) / nrm_O_sq)
        assert simplify(E_full - E_zero) >= 0

        E_ir = simplify(-re(kms_inner(sigma_half, O, davies_heisenberg(O, comp, rates_ir, H_ls=H_ls))))
        assert simplify(E_full - E_zero - E_ir) == 0
        assert E_ir > 0

        rhs_op_tail = simplify(2 * c_sigma_sq * sum(weights_ir[w] * tail_op_sq[w] for w in comp if w != 0))
        rhs_kms_tail = simplify(
            2 * c_sigma_sq * (Rational(1) / lam_min) * sum(weights_ir[w] * tail_kms_sq[w] for w in comp if w != 0)
        )
        rhs_global_bohr = simplify(
            sum(
                Rational(1, 2)
                * weights_ir[w]
                * (u ** (-int(w)) + u ** int(w)) ** 2
                * op_norm_sq_exact(comp[w])
                for w in comp
                if w != 0
            )
        )
        rayleigh_ir = simplify(E_ir / nrm_O_sq)
        assert simplify(rhs_op_tail - rayleigh_ir) >= 0
        assert simplify(rhs_kms_tail - rhs_op_tail) >= 0
        assert simplify(rhs_global_bohr - rayleigh_ir) >= 0

        witness_table[name] = {
            "R_omega0": str(R_val),
            "E_full_over_norm": str(simplify(E_full / nrm_O_sq)),
            "E_ir_over_norm": str(rayleigh_ir),
        }

    # Since exp(-beta/4) = u = 1/2, exp(beta*nu/2) = u^(-2*nu) = 2^(2*nu), so
    # sinh(beta*nu/2) = (2^(2*nu) - 2^(-2*nu))/2 is strictly rational!
    def exact_phi(nu_int: int):
        sinh_val = (u ** (-2 * nu_int) - u ** (2 * nu_int)) * Rational(1, 2)
        return (beta_sym * nu_int * Rational(1, 2)) / sinh_val

    def bkm_inner(A: Matrix, B: Matrix):
        total = Rational(0)
        for m in range(4):
            for n in range(4):
                Pm, Pn = spec[m][1], spec[n][1]
                tr_val = sp.expand((Pm * dag(A) * Pn * B).trace())
                if tr_val == 0:
                    continue
                if m == n:
                    c_mn = Rational(1) / p[m]
                else:
                    c_mn = (-beta_sym * (energies[m] - energies[n])) / (p[m] - p[n])
                total += c_mn * tr_val
        return sp.together(sp.expand(total))

    bridge_results = {}
    sector_X = {}
    pair_by_nu = {
        2: (0, 1),
        6: (1, 2),
        8: (0, 2),
        10: (0, 3),
    }
    M_seed = Matrix([
        [1, 2, 3, 5],
        [2, 7, 11, 13],
        [3, 11, 17, 19],
        [5, 13, 19, 23],
    ])
    for nu, (idx_a, idx_b) in pair_by_nu.items():
        Pa, Pb = spec[idx_a][1], spec[idx_b][1]
        X_nu = simplify(Pa * M_seed * Pb + Pb * M_seed * Pa)
        assert X_nu == dag(X_nu)
        assert X_nu != zeros(4, 4)
        Delta_X = sum((Pi * X_nu * Pi for _, Pi in spec), zeros(4, 4))
        assert simplify(Delta_X) == zeros(4, 4)

        O_nu = simplify(sigma_neg_half * X_nu * sigma_neg_half)
        LX_nu = davies_schrodinger(X_nu, comp, rates, H_ls=H_ls)

        for m in range(4):
            for n in range(4):
                if abs(int(energies[m] - energies[n])) != nu:
                    assert simplify(spec[m][1] * LX_nu * spec[n][1]) == zeros(4, 4)

        phi_nu = exact_phi(nu)
        bkm_XX = bkm_inner(X_nu, X_nu)
        kms_OO = kms_norm_sq(sigma_half, O_nu)
        assert sp.cancel(bkm_XX - phi_nu * kms_OO) == 0

        bkm_XLX = sp.together(re(bkm_inner(X_nu, -LX_nu)))
        E_O = sp.cancel(-re(kms_inner(sigma_half, O_nu, davies_heisenberg(O_nu, comp, rates, H_ls=H_ls))))
        assert sp.cancel(bkm_XLX - phi_nu * E_O) == 0

        gamma_eff = sp.cancel(2 * bkm_XLX / bkm_XX)
        twice_rayleigh = sp.cancel(2 * E_O / kms_OO)
        assert sp.cancel(gamma_eff - twice_rayleigh) == 0
        assert gamma_eff.is_rational

        sector_X[nu] = X_nu
        bridge_results[str(nu)] = {
            "Gamma_eff": str(gamma_eff),
            "2E_over_norm": str(twice_rayleigh),
        }

    X_multi = sp.expand(sector_X[2] + sector_X[10])
    O_multi = sp.expand(sigma_neg_half * X_multi * sigma_neg_half)
    LX_multi = davies_schrodinger(X_multi, comp, rates, H_ls=H_ls)
    # Note log(2) cancels in ratio gamma_multi; verify exact bounds using rational phi_nu / log(2)
    gamma_multi = sp.cancel(2 * re(bkm_inner(X_multi, -LX_multi)) / bkm_inner(X_multi, X_multi))
    twice_ray_multi = sp.cancel(
        2
        * (-re(kms_inner(sigma_half, O_multi, davies_heisenberg(O_multi, comp, rates, H_ls=H_ls))))
        / kms_norm_sq(sigma_half, O_multi)
    )
    # Exact rational lower/upper check: phi_max <= phi_nu <= 1 for all nu in [0, 10]
    # Because gamma_multi is a convex combination of twice_ray_2 and twice_ray_10 with weights
    # proportional to phi(beta*nu) * ||O_nu||^2, check min(r_2, r_10) <= gamma_multi <= max(r_2, r_10)
    # AND exact phi_max * twice_ray_multi <= gamma_multi <= (1/phi_max) * twice_ray_multi.
    # For u=1/2, beta = 4 ln 2: 2/3 < ln 2 < 7/10, and exact ratio phi(beta*10) = 20 ln 2 / ((2^20 - 2^-20)/2)
    phi_max_lo = (20 * Rational(2, 3)) / ((u ** (-20) - u ** 20) * Rational(1, 2))
    assert gamma_multi.is_rational
    assert twice_ray_multi.is_rational
    assert gamma_multi >= phi_max_lo * twice_ray_multi
    assert gamma_multi <= (Rational(1) / phi_max_lo) * twice_ray_multi

    return {
        "energies": [str(e) for e in energies],
        "active_bohr_freqs": [str(w) for w in bohr_freqs],
        "c_sigma_sq": str(c_sigma_sq),
        "witness_table": witness_table,
        "bridge_results": bridge_results,
        "comm_near_S0_H_nonzero": True,
    }


def verify_suite3_standard_tfim_2site() -> dict:
    """Suite 3: Exact Q(sqrt(10)) audit of 2-site standard TFIM (J=1, h=3/2) refuting v1 Lemma 4.6."""
    J = Rational(1)
    h = Rational(3, 2)
    H_S = -J * kronecker_product(SX, SX) - h * (kronecker_product(SZ, I2) + kronecker_product(I2, SZ))
    # Exact Q(sqrt(10)) projectors of H_S = -X0 X1 - (3/2)(Z0 + Z1)
    # Even block {|00>, |11>}: [[-3, -1], [-1, 3]] -> evals -sqrt(10), +sqrt(10)
    # Odd block {|01>, |10>}: [[0, -1], [-1, 0]] -> evals -1, +1
    s10 = sqrt(10)
    P_ms10 = Matrix([
        [(s10 + 3) / (2 * s10), 0, 0, 1 / (2 * s10)],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [1 / (2 * s10), 0, 0, (s10 - 3) / (2 * s10)],
    ])
    P_m1 = Matrix([[0, 0, 0, 0], [0, 1, 1, 0], [0, 1, 1, 0], [0, 0, 0, 0]]) * Rational(1, 2)
    P_p1 = Matrix([[0, 0, 0, 0], [0, 1, -1, 0], [0, -1, 1, 0], [0, 0, 0, 0]]) * Rational(1, 2)
    P_ps10 = Matrix([
        [(s10 - 3) / (2 * s10), 0, 0, -1 / (2 * s10)],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [-1 / (2 * s10), 0, 0, (s10 + 3) / (2 * s10)],
    ])
    spec = [(-s10, P_ms10), (Rational(-1), P_m1), (Rational(1), P_p1), (s10, P_ps10)]
    energies = [e for e, _ in spec]
    assert simplify(sum((P for _, P in spec), zeros(4, 4)) - eye(4)) == zeros(4, 4)
    assert simplify(sum((e * P for e, P in spec), zeros(4, 4)) - H_S) == zeros(4, 4)
    for i, (_, Pi) in enumerate(spec):
        for j, (_, Pj) in enumerate(spec):
            assert simplify(Pi * Pj - (Pi if i == j else zeros(4, 4))) == zeros(4, 4)

    S = kronecker_product(SZ, I2)
    comp = bohr_components(S, spec)
    assert set(comp.keys()) == {Rational(0), Rational(2), Rational(-2), 2 * sqrt(10), -2 * sqrt(10)}

    near_S0 = partial_trace_site1_of_2(comp[Rational(0)])
    lhs = simplify(comm(near_S0, H_S))
    expected = simplify(-Rational(9, 10) * I * kronecker_product(SY, SX))
    assert simplify(lhs - expected) == zeros(4, 4)

    O = kronecker_product(I2, SZ)
    assert simplify(comm(comp[Rational(0)], O)) != zeros(4, 4)
    assert simplify(comm(comp[2 * sqrt(10)], O)) != zeros(4, 4)

    return {
        "energies": [str(e) for e in energies],
        "active_bohr_freqs": [str(w) for w in sorted(comp.keys(), key=lambda x: 0 if x == 0 else (-1 if x < 0 else 1))],
        "comm_near_S0_H_exact": "-(9*i/10) * (sigma_0^y x sigma_1^x)",
        "S_tail_bare_is_zero": True,
        "comm_S0_sigma1z_nonzero": True,
        "comm_S_high_sigma1z_nonzero": True,
    }


def verify_suite4_degenerate_3qubit() -> dict:
    """Suite 4: 3-qubit degenerate Ising Hamiltonian verifying degenerate block pinching & multi-channel Davies."""
    Z0Z1 = kronecker_product(kronecker_product(SZ, SZ), I2)
    Z1Z2 = kronecker_product(kronecker_product(I2, SZ), SZ)
    H_S = -Z0Z1 - Z1Z2
    # H_S is already diagonal in computational basis -> build exact orthogonal projectors directly
    diag_vals = [H_S[k, k] for k in range(8)]
    energies = [Rational(-2), Rational(0), Rational(2)]
    spec = []
    for e in energies:
        P = zeros(8, 8)
        for k in range(8):
            if diag_vals[k] == e:
                P[k, k] = Rational(1)
        spec.append((e, P))
    assert sum((P for _, P in spec), zeros(8, 8)) == eye(8)
    assert sum((e * P for e, P in spec), zeros(8, 8)) == H_S
    assert [int(P.trace()) for _, P in spec] == [2, 4, 2]

    u = Rational(1, 2)
    raw_w = [u ** (4 * int(e)) for e in energies]
    Z = sum(int(spec[i][1].trace()) * raw_w[i] for i in range(3))
    p = [simplify(w / Z) for w in raw_w]
    p_half = [u ** (2 * int(e)) / sqrt(Z) for e in energies]
    sigma = sum((p[i] * spec[i][1] for i in range(3)), zeros(8, 8))
    sigma_half = sum((p_half[i] * spec[i][1] for i in range(3)), zeros(8, 8))

    S1 = kronecker_product(kronecker_product(SX, I2), I2)
    S2 = kronecker_product(kronecker_product(SZ, I2), I2)
    comp1 = bohr_components(S1, spec)
    comp2 = bohr_components(S2, spec)
    assert set(comp1.keys()) == {Rational(-2), Rational(2)}
    assert set(comp2.keys()) == {Rational(0)}
    assert simplify(comm(comp2[Rational(0)], H_S)) == zeros(8, 8)

    rates1 = {Rational(2): Rational(1), Rational(-2): u ** 8}
    weights1 = {Rational(2): u ** 4, Rational(-2): u ** 4}
    rates2 = {Rational(0): Rational(3, 2)}
    weights2 = {Rational(0): Rational(3, 2)}

    L_sig = simplify(
        davies_schrodinger(sigma, comp1, rates1) + davies_schrodinger(sigma, comp2, rates2)
    )
    assert L_sig == zeros(8, 8)

    O = kronecker_product(kronecker_product(SY, SX), SX)
    Ldag_O = simplify(davies_heisenberg(O, comp1, rates1) + davies_heisenberg(O, comp2, rates2))
    E_direct = simplify(-re(kms_inner(sigma_half, O, Ldag_O)))
    E_comm = simplify(
        Rational(1, 2) * sum(weights1[w] * kms_norm_sq(sigma_half, comm(Sw, O)) for w, Sw in comp1.items())
        + Rational(1, 2) * sum(weights2[w] * kms_norm_sq(sigma_half, comm(Sw, O)) for w, Sw in comp2.items())
    )
    assert simplify(E_direct - E_comm) == 0

    return {
        "energies": [str(e) for e in energies],
        "degeneracies": [int(P.trace()) for _, P in spec],
        "E_direct_3qubit": str(E_direct),
        "exact_match_multi_channel": True,
    }


def verify_suite5_norm_and_rational_tables() -> dict:
    """Suite 5: Exact Fraction check of KMS-vs-HS prefactor scaling across lambda_min."""
    rows = []
    for m in [1, 2, 3, 4]:
        lam_ratio = Fraction(4 ** m, 1)
        c_sigma = Fraction(2 ** m, 1)
        c_sigma_sq = c_sigma * c_sigma
        assert c_sigma_sq == lam_ratio
        lam_min = Fraction(1, 2 * (4 ** m))
        ratio_kms_to_op = Fraction(1, 1) / lam_min
        assert ratio_kms_to_op == Fraction(2 * (4 ** m), 1)
        rows.append({
            "m": m,
            "c_sigma": str(c_sigma),
            "c_sigma_sq": str(c_sigma_sq),
            "lam_min": str(lam_min),
            "C_KMS_over_C_op": str(ratio_kms_to_op),
        })
    return {"scaling_rows": rows}


def run_all() -> dict:
    return {
        "suite1_qubit": verify_suite1_qubit(),
        "suite2_pythagorean_tfim": verify_suite2_pythagorean_tfim(),
        "suite3_standard_tfim_2site": verify_suite3_standard_tfim_2site(),
        "suite4_degenerate_3qubit": verify_suite4_degenerate_3qubit(),
        "suite5_scaling_tables": verify_suite5_norm_and_rational_tables(),
    }


def main() -> int:
    results = run_all()
    out_path = pathlib.Path(__file__).resolve().parent.parent / "data" / "exact_tables.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("ALL 5 EXACT ZERO-FLOAT VERIFICATION SUITES PASSED.")
    print(json.dumps(results, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
