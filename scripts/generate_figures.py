#!/usr/bin/env python3
"""Generate publication-grade TFIM ED witness & Davies Dirichlet diagnostic figures.

Note: Exact algebraic/rational verification lives in src/exact_verify.py (strictly zero-float).
This script computes finite-size exact-diagonalization (ED) TFIM diagnostics (N = 4..12)
exploiting exact Z2 spin-flip parity blocks (halving matrix dimension) and renders Figures 1-2.
"""
from __future__ import annotations

import json
import pathlib
import time
import numpy as np
from scipy.linalg import eigh
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def compute_tfim_witness(N: int, J: float, h: float, betas: list[float], tol: float = 1e-10) -> dict:
    t0 = time.time()
    dim = 2 ** N
    idx = np.arange(dim, dtype=np.int64)
    parity = np.zeros(dim, dtype=np.int64)
    for j in range(N):
        parity ^= (idx >> j) & 1
    even_idx = idx[parity == 0]
    odd_idx = idx[parity == 1]
    m = len(even_idx)

    pos_e = np.full(dim, -1, dtype=np.int64)
    pos_e[even_idx] = np.arange(m, dtype=np.int64)
    pos_o = np.full(dim, -1, dtype=np.int64)
    pos_o[odd_idx] = np.arange(m, dtype=np.int64)

    def build_block(bidx, pos_map):
        H = np.zeros((m, m), dtype=np.float64)
        diag = np.zeros(m, dtype=np.float64)
        for j in range(N):
            bit = (bidx >> (N - 1 - j)) & 1
            diag += -h * (1.0 - 2.0 * bit)
        H[np.arange(m), np.arange(m)] = diag
        for j in range(N - 1):
            mask = (1 << (N - 1 - j)) | (1 << (N - 2 - j))
            tgt = pos_map[bidx ^ mask]
            H[np.arange(m), tgt] += -J
        return H

    ev_e, V_e = eigh(build_block(even_idx, pos_e))
    ev_o, V_o = eigh(build_block(odd_idx, pos_o))

    # Minimum gap within each sector and across sectors (confirm degeneracy handling)
    j0 = N // 2
    s_e_diag = 1.0 - 2.0 * ((even_idx >> (N - 1 - j0)) & 1)
    s_o_diag = 1.0 - 2.0 * ((odd_idx >> (N - 1 - j0)) & 1)

    # Energy-block pinching S(0) in even and odd sectors (S = sigma_{j0}^z preserves parity!)
    # Check if any within-sector degeneracy <= tol exists
    def block_pinch_diag(ev, V, s_diag):
        # Diagonal entries <n|S|n> = sum_i V_{in}^2 s_i
        d = np.einsum("ij,i,ij->j", V, s_diag, V)
        # Check if any off-diagonal pair has |ev[a] - ev[b]| <= tol
        has_deg = bool(np.any(np.diff(ev) <= tol))
        if not has_deg:
            return d, None, 0.0
        # Rare degenerate cluster: store sparse off-diagonal blocks
        S_blk = np.diag(d)
        start = 0
        comm_err = 0.0
        while start < m:
            end = start + 1
            while end < m and (ev[end] - ev[start]) <= tol:
                end += 1
            if end - start > 1:
                Vb = V[:, start:end]
                B = (Vb.T * s_diag) @ Vb
                S_blk[start:end, start:end] = B
                for a in range(end - start):
                    for b in range(end - start):
                        comm_err += (B[a, b] * (ev[start + b] - ev[start + a])) ** 2
            start = end
        return d, S_blk, float(np.sqrt(comm_err))

    d_e, S0_e_full, err_e = block_pinch_diag(ev_e, V_e, s_e_diag)
    d_o, S0_o_full, err_o = block_pinch_diag(ev_o, V_o, s_o_diag)

    # Gibbs weights in even and odd sectors
    E_min = min(float(ev_e[0]), float(ev_o[0]))
    weights_by_beta = {}
    for beta in betas:
        we = np.exp(-beta * (ev_e - E_min))
        wo = np.exp(-beta * (ev_o - E_min))
        Z = float(np.sum(we) + np.sum(wo))
        pe_h = np.sqrt(we / Z)
        po_h = np.sqrt(wo / Z)
        weights_by_beta[beta] = (pe_h, po_h)

    max_eps = max(j0, N - 1 - j0)
    out = {
        "N": N,
        "j0": j0,
        "comm_S0_H_F": float(np.hypot(err_e, err_o)),
        "betas": {str(b): {} for b in betas},
    }

    for eps in range(1, min(max_eps, 5) + 1):
        cands = [k for k in (j0 - eps, j0 + eps) if 0 <= k < N]
        best_by_beta = {b: (-1.0, None) for b in betas}
        for k in cands:
            bit_mask = 1 << (N - 1 - k)
            # 1) Z_k (parity-preserving: even-even + odd-odd)
            zk_e = 1.0 - 2.0 * ((even_idx >> (N - 1 - k)) & 1)
            zk_o = 1.0 - 2.0 * ((odd_idx >> (N - 1 - k)) & 1)
            Zk_ee = (V_e.T * zk_e) @ V_e
            Zk_oo = (V_o.T * zk_o) @ V_o
            if S0_e_full is None:
                C_ee = (d_e[:, None] - d_e[None, :]) * Zk_ee
            else:
                C_ee = S0_e_full @ Zk_ee - Zk_ee @ S0_e_full
            if S0_o_full is None:
                C_oo = (d_o[:, None] - d_o[None, :]) * Zk_oo
            else:
                C_oo = S0_o_full @ Zk_oo - Zk_oo @ S0_o_full
            C_ee2, Z_ee2 = C_ee * C_ee, Zk_ee * Zk_ee
            C_oo2, Z_oo2 = C_oo * C_oo, Zk_oo * Zk_oo
            for b in betas:
                pe_h, po_h = weights_by_beta[b]
                num = float(pe_h @ C_ee2 @ pe_h + po_h @ C_oo2 @ po_h)
                den = float(pe_h @ Z_ee2 @ pe_h + po_h @ Z_oo2 @ po_h)
                R = num / den
                if R > best_by_beta[b][0]:
                    best_by_beta[b] = (R, {"R_opt": R, "site": k, "pauli": "Z"})

            # 2) X_k and iY_k (parity-flipping: even-odd block O_eo, and O_oe = +/- O_eo^T!)
            # Note: since S(0) is real symmetric, |[S(0), O]_{oe}|^2 = |[S(0), O]_{eo}|^2 for both X and iY!
            tgt_o = pos_o[even_idx ^ bit_mask]
            Xk_eo = V_e.T @ V_o[tgt_o, :]
            yk_sign = np.where(((even_idx >> (N - 1 - k)) & 1) == 0, 1.0, -1.0)
            iYk_eo = (V_e.T * yk_sign) @ V_o[tgt_o, :]

            for label, O_eo in (("X", Xk_eo), ("Y", iYk_eo)):
                if S0_e_full is None and S0_o_full is None:
                    C_eo = (d_e[:, None] - d_o[None, :]) * O_eo
                else:
                    Se = np.diag(d_e) if S0_e_full is None else S0_e_full
                    So = np.diag(d_o) if S0_o_full is None else S0_o_full
                    C_eo = Se @ O_eo - O_eo @ So
                C_eo2 = C_eo * C_eo
                O_eo2 = O_eo * O_eo
                for b in betas:
                    pe_h, po_h = weights_by_beta[b]
                    # Factor of 2 cancels between numerator and denominator (eo and oe blocks are equal!)
                    num = float(pe_h @ C_eo2 @ po_h)
                    den = float(pe_h @ O_eo2 @ po_h)
                    R = num / den
                    if R > best_by_beta[b][0]:
                        best_by_beta[b] = (R, {"R_opt": R, "site": k, "pauli": label})

        for b in betas:
            out["betas"][str(b)][str(eps)] = best_by_beta[b][1]
    print(f"TFIM N={N} done in {time.time() - t0:.2f}s", flush=True)
    return out


def make_figures(repo_root: pathlib.Path, recompute: bool = False) -> None:
    J, h = 1.0, 1.5
    betas = [0.5, 1.0]
    Ns = [4, 6, 8, 10, 12]
    data_path = repo_root / "data" / "tfim_ed_diagnostics.json"
    if data_path.exists() and not recompute:
        ed_data = json.loads(data_path.read_text(encoding="utf-8"))
    else:
        ed_data = {}
        for N in Ns:
            ed_data[str(N)] = compute_tfim_witness(N, J, h, betas)
        data_path.parent.mkdir(parents=True, exist_ok=True)
        data_path.write_text(json.dumps(ed_data, indent=2) + "\n", encoding="utf-8")

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.0,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
    })

    # ---- Figure 1: TFIM Witness Sweep & Finite-Size Scaling ----
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.8), dpi=300)

    colors = {6: "#1f77b4", 8: "#ff7f0e", 10: "#2ca02c", 12: "#d62728"}
    markers = {0.5: "o", 1.0: "s"}
    linestyles = {0.5: "--", 1.0: "-"}

    for N in [6, 8, 10, 12]:
        for beta in betas:
            eps_dict = ed_data[str(N)]["betas"][str(beta)]
            xs = sorted(int(e) for e in eps_dict.keys() if int(e) <= 5)
            ys = [eps_dict[str(e)]["R_opt"] for e in xs]
            ax1.plot(
                xs,
                ys,
                color=colors[N],
                marker=markers[beta],
                linestyle=linestyles[beta],
                linewidth=1.5,
                markersize=4.5,
                label=rf"$N={N},\,\beta={beta}$",
            )
    ax1.set_yscale("log")
    ax1.set_xticks([1, 2, 3, 4, 5])
    ax1.set_xlabel(r"Site separation $\varepsilon = |k - j_0|$")
    ax1.set_ylabel(r"Optimal $\omega=0$ witness ratio $R_{\mathrm{opt}}(\varepsilon)$")
    ax1.set_title(r"(a) Open-chain TFIM witness sweep ($J=1,\,h=1.5$)")
    ax1.grid(True, which="both", alpha=0.25)
    ax1.legend(ncol=2, frameon=True, loc="lower left")

    eps_colors = {1: "#1f77b4", 2: "#2ca02c", 3: "#d62728"}
    for eps in [1, 2, 3]:
        for beta in betas:
            xs_N = [N for N in Ns if str(eps) in ed_data[str(N)]["betas"][str(beta)]]
            ys_R = [ed_data[str(N)]["betas"][str(beta)][str(eps)]["R_opt"] for N in xs_N]
            ax2.plot(
                xs_N,
                ys_R,
                color=eps_colors[eps],
                marker=markers[beta],
                linestyle=linestyles[beta],
                linewidth=1.6,
                markersize=5,
                label=rf"$\varepsilon={eps},\,\beta={beta}$",
            )
    ax2.set_yscale("log")
    ax2.set_xticks(Ns)
    ax2.set_xlabel(r"Chain length $N$ ($j_0 = \lfloor N/2 \rfloor$)")
    ax2.set_ylabel(r"$R_{\mathrm{opt}}(\varepsilon)$")
    ax2.set_title(r"(b) Finite-size decay of $\omega=0$ witness floor")
    ax2.grid(True, which="both", alpha=0.25)
    ax2.legend(ncol=2, frameon=True, loc="lower left")

    fig.tight_layout()
    fig1_path = repo_root / "figures" / "fig1_tfim_witness_sweep.pdf"
    fig1_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(fig1_path, bbox_inches="tight")
    plt.close(fig)

    # ---- Figure 2: Weighted vs v1 Unweighted/Wrong-Sign Dirichlet Form & KMS-BKM phi(x) ----
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.8), dpi=300)

    beta_grid = np.linspace(0.05, 3.5, 250)
    q = np.exp(-beta_grid)
    E_exact = q / (1.0 + q)
    E_v1_unweighted = 0.5 * np.sqrt(q)
    E_v1_wrong_sign_O1 = 1.0 / (1.0 + q)
    E_v1_wrong_sign_O0 = (q ** 2) / (1.0 + q)

    ax1.plot(beta_grid, E_exact, color="#1f77b4", linewidth=2.2, label=r"Exact $\mathcal{E}_\sigma(|0\rangle\langle 0|) = \frac{e^{-\beta\Delta}}{1+e^{-\beta\Delta}}$")
    ax1.plot(beta_grid, E_v1_unweighted, color="#d62728", linestyle="--", linewidth=1.7, label=r"v1 unweighted $\frac{1}{2}\sum_\omega \gamma(\omega)\|[S(\omega),O]\|_{2,\sigma}^2$")
    ax1.plot(beta_grid, E_v1_wrong_sign_O1, color="#ff7f0e", linestyle=":", linewidth=1.8, label=r"v1 wrong-sign $e^{+\beta\omega/2}$ on $|1\rangle\langle 1|$")
    ax1.plot(beta_grid, E_v1_wrong_sign_O0, color="#9467bd", linestyle="-.", linewidth=1.6, label=r"v1 wrong-sign $e^{+\beta\omega/2}$ on $|0\rangle\langle 0|$")
    ax1.set_yscale("log")
    ax1.set_xlabel(r"Dimensionless inverse temperature $\beta\Delta$")
    ax1.set_ylabel(r"Dirichlet form value")
    ax1.set_title(r"(a) Exact weighted identity vs. v1 defects (1-qubit)")
    ax1.grid(True, which="both", alpha=0.25)
    ax1.legend(loc="lower left", frameon=True)

    x_grid = np.linspace(0.001, 6.0, 300)
    phi = (0.5 * x_grid) / np.sinh(0.5 * x_grid)
    ax2.plot(x_grid, phi, color="#1f77b4", linewidth=2.2, label=r"$\phi(x) = \frac{x/2}{\sinh(x/2)}$ (lower ratio bound)")
    ax2.plot(x_grid, np.ones_like(x_grid), color="#2ca02c", linestyle="--", linewidth=1.8, label=r"Single Bohr sector $\mathcal{X}_\nu$: ratio $= 1$")
    ax2.plot(x_grid, np.minimum(1.0 / phi, 10.0), color="#d62728", linestyle=":", linewidth=1.8, label=r"$\phi(x)^{-1}$ (upper multi-sector bound)")
    ax2.fill_between(x_grid, phi, np.minimum(1.0 / phi, 10.0), color="#1f77b4", alpha=0.10, label=r"Multi-sector admissible envelope")
    ax2.set_ylim(0.0, 5.2)
    ax2.set_xlabel(r"Bohr gap parameter $x = \beta\nu$ (or $\beta\Delta_{\max}$)")
    ax2.set_ylabel(r"Rate ratio $\Gamma_{\mathrm{eff}}(X) / (2\mathcal{E}_\sigma(O)/\|O\|_{2,\sigma}^2)$")
    ax2.set_title(r"(b) Exact KMS--BKM bridge factor and envelope")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper left", frameon=True)

    fig.tight_layout()
    fig2_path = repo_root / "figures" / "fig2_bohr_and_kms_bkm.pdf"
    fig.savefig(fig2_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Generated {fig1_path} and {fig2_path}, saved {data_path}.", flush=True)


if __name__ == "__main__":
    root = pathlib.Path(__file__).resolve().parent.parent
    make_figures(root)
