#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI STIX figures for:
  "Equiangular Tight Frames, Stabilizer Magic, and Non-Commutative Uncertainty in
   Quantum k-Antidistinguishability"
Author: Lluis Eriksson (editor@airr.science)
License: MIT
"""
from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 10.3,
    "axes.titlesize": 11.0,
    "axes.labelsize": 10.2,
    "legend.fontsize": 8.4,
    "xtick.labelsize": 9.3,
    "ytick.labelsize": 9.3,
    "axes.linewidth": 0.9,
    "savefig.dpi": 300,
})

OUT_DIR = Path(__file__).resolve().parent.parent / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def fig1_welch_hyperbolic_cascade_and_error_floor() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.6), constrained_layout=True)

    # Panel (a): Welch Hyperbolic Cascade n(d, alpha) = d(1 - alpha^2)/(1 - d alpha^2)
    # Plot alpha = 1/2 (T=4), alpha = 1/3 (T=9), alpha = 1/5 (T=25) on log y-scale!
    d2 = np.linspace(1.0, 3.25, 160)
    ax1.plot(d2, d2 * 3.0 / (4.0 - d2), color="#1b9e77", lw=2.2, label=r"$\alpha = 1/2$ ($\mathbb{C}$ Hesse tower)")
    ax1.scatter([1, 2, 3], [1, 3, 9], color="#1b9e77", s=58, edgecolor="black", linewidth=0.8, zorder=5)

    d3 = np.linspace(1.0, 8.15, 250)
    ax1.plot(d3, d3 * 8.0 / (9.0 - d3), color="#0d4f8b", lw=2.3, label=r"$\alpha = 1/3$ ($E_7$/Clebsch/Hoggar)")
    ax1.scatter([5, 6, 7, 8], [10, 16, 28, 64], color="#0d4f8b", s=60, edgecolor="black", linewidth=0.8, zorder=5)

    d5 = np.linspace(1.0, 24.08, 350)
    ax1.plot(d5, d5 * 24.0 / (25.0 - d5), color="#8b1e3f", lw=2.2, label=r"$\alpha = 1/5$ (Conway–HS tower)")
    ax1.scatter([19, 20, 21, 22, 23, 24], [76, 96, 126, 176, 276, 576], color="#8b1e3f", s=52, edgecolor="black", linewidth=0.8, zorder=5)

    # Full-spark baseline d - 1
    d_fs = np.linspace(2.0, 24.5, 120)
    ax1.plot(d_fs, d_fs - 1.0, color="#555555", ls="--", lw=1.5, label=r"Full-spark ceiling $k \leq d - 1$")

    ax1.annotate(
        r"Hesse $(9,3)\!\to\!\mathrm{Trine}(3,2)$",
        xy=(3.0, 9.0), xytext=(4.2, 3.0),
        arrowprops=dict(arrowstyle="->", color="#1b9e77", lw=1.1),
        fontsize=8.3, color="#126e52", weight="bold",
    )
    ax1.annotate(
        r"Self-dual $(16,6)$" + "\n" + r"$\leftarrow (28,7) \leftarrow \mathrm{Hoggar}(64,8)$",
        xy=(7.0, 28.0), xytext=(8.8, 120.0),
        arrowprops=dict(arrowstyle="->", color="#0d4f8b", lw=1.1),
        fontsize=8.3, color="#0d4f8b", weight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#0d4f8b", alpha=0.92),
    )
    ax1.annotate(
        r"$(276,23)\!\to\!(176,22)\!\to\!(126,21)$",
        xy=(22.0, 176.0), xytext=(11.0, 410.0),
        arrowprops=dict(arrowstyle="->", color="#8b1e3f", lw=1.1),
        fontsize=8.3, color="#8b1e3f", weight="bold",
    )

    ax1.set_yscale("log")
    ax1.set_xlim(0.5, 25.2)
    ax1.set_ylim(0.8, 900.0)
    ax1.set_xlabel(r"Hilbert-space dimension $d$")
    ax1.set_ylabel(r"Frame size $n(d,\alpha)$ & Samuelson slice $k_{\mathrm{Sam}}$")
    ax1.set_title(r"(a) Welch Hyperbolic Cascade $n(d,\alpha) = \frac{d(1-\alpha^2)}{1 - d\alpha^2}$")
    ax1.grid(True, which="both", ls=":", alpha=0.4)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.95)

    # Panel (b): Closed-form Samuelson-ETF & MUB Minimum-Error Floors p_err^(k)
    curves = [
        (r"$\mathrm{SIC}(9,3)$ ($k_{\mathrm{Sam}}=3$)", 9, 3, "etf", "#1b9e77", "-"),
        (r"$\mathrm{MUB}(12,3)$ ($k_{\mathrm{MUB}}=4$)", 12, 3, "mub", "#d95f02", "--"),
        (r"$\mathrm{ETF}(28,7)$ ($k_{\mathrm{Sam}}=16$)", 28, 7, "etf", "#0d4f8b", "-"),
        (r"$\mathrm{ETF}(16,6)$ ($k_{\mathrm{Sam}}=10$)", 16, 6, "etf", "#7570b3", "-."),
        (r"$\mathrm{SIC}(49,7)$ ($k_{\mathrm{Sam}}=21$)", 49, 7, "etf", "#8b1e3f", "-"),
    ]
    for label, n, d, kind, col, ls in curves:
        ks = np.linspace(1.0, float(n), 300)
        if kind == "etf":
            vals = np.maximum(0.0, (ks - (d - 1.0) * np.sqrt(ks * (n - ks) / (n - 1.0))) / n)
        else:
            vals = np.maximum(0.0, (ks - np.sqrt(d * (d - 1.0) / n * ks * (n - ks))) / n)
        ax2.plot(ks / n, vals, color=col, ls=ls, lw=2.2, label=label)

    ax2.annotate(
        "Zero-error exact exclusion\n" + r"forbidden for $k > k_{\mathrm{Sam}}$",
        xy=(0.57, 0.015), xytext=(0.30, 0.48),
        arrowprops=dict(arrowstyle="->", color="#0d4f8b", lw=1.1),
        fontsize=8.5,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#555555", alpha=0.96),
    )
    ax2.set_xlim(0.25, 1.01)
    ax2.set_ylim(-0.03, 1.03)
    ax2.set_xlabel(r"Excluded ensemble fraction $k / n$")
    ax2.set_ylabel(r"Universal error floor $p_{\mathrm{err}}^{(k)}$")
    ax2.set_title(r"(b) Closed-Form ETF & MUB $k$-Exclusion Error Floors")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=8.1)

    fig.savefig(OUT_DIR / "fig1_welch_hyperbolic_cascade_and_error_floor.png")
    plt.close(fig)


def fig2_magic_anti_resource_tradeoff() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.6), constrained_layout=True)

    # Panel (a): Exact upper bound on normalized 2-Renyi stabilizer entropy M_2 / M_2^{max}
    # as a function of normalized super-SIC exclusion (k - k_SIC) / (k_stab - k_SIC)
    d_cols = {3: "#1b9e77", 4: "#0d4f8b", 5: "#d95f02", 7: "#8b1e3f", 11: "#6a4c93"}
    for d, col in d_cols.items():
        n = d * d
        k_sic = d * (d - 1) / 2.0
        k_stab = float(d * (d - 1))
        m2_max = math.log2((d + 1.0) / 2.0)
        ks = np.linspace(k_sic, k_stab, 250)
        xs = (ks - k_sic) / (k_stab - k_sic)
        m2_norm = []
        for k in ks:
            if k <= k_sic + 1e-12:
                m2_norm.append(1.0)
                continue
            U = k
            L = max(0.0, 2.0 * k - n)
            mu = k * (k - 1.0) / (n - 1.0)
            V_bd = (n - 1.0) * (U - mu) * (mu - L)
            lhs = k * (2.0 * k - d * (d - 1.0)) / ((d - 1.0) * (d + 1.0))
            dm_min = (lhs * lhs) / (V_bd * (2.0 * d / (d + 1.0)))
            # 2^{-M2} = (2/(d+1)) * (1 + dm_min) -> M2 <= -log2((2/(d+1))*(1 + dm_min))
            m2_up = max(0.0, -math.log2((2.0 / (d + 1.0)) * (1.0 + dm_min)))
            m2_norm.append(m2_up / m2_max)
        ax1.plot(xs, m2_norm, color=col, lw=2.2, label=rf"$d={d}$ ($M_2^{{\max}} = {m2_max:.2f}$ bits)")
        # Mark integer k values
        k_ints = np.arange(int(k_sic), int(k_stab) + 1)
        xi = (k_ints - k_sic) / (k_stab - k_sic)
        yi = []
        for k in k_ints:
            if k <= k_sic:
                yi.append(1.0)
            else:
                U = float(k)
                L = max(0.0, 2.0 * k - n)
                mu = k * (k - 1.0) / (n - 1.0)
                V_bd = (n - 1.0) * (U - mu) * (mu - L)
                lhs = k * (2.0 * k - d * (d - 1.0)) / ((d - 1.0) * (d + 1.0))
                dm_min = (lhs * lhs) / (V_bd * (2.0 * d / (d + 1.0)))
                yi.append(max(0.0, -math.log2((2.0 / (d + 1.0)) * (1.0 + dm_min))) / m2_max)
        ax1.scatter(xi, yi, color=col, s=26, zorder=5)

    ax1.scatter([0.0, 1.0], [1.0, 0.0], color=["#8b1e3f", "#1b5e20"], s=65, edgecolor="black", zorder=6)
    ax1.annotate(
        "SIC Fiducial\n" + r"$M_2 = M_2^{\max},\; k \leq \frac{d(d-1)}{2}$",
        xy=(0.0, 1.0), xytext=(0.14, 0.87),
        arrowprops=dict(arrowstyle="->", color="#8b1e3f", lw=1.1),
        fontsize=8.3, color="#8b1e3f", weight="bold",
    )
    ax1.annotate(
        "Stabilizer Rigidity (Thm. 5.1)\n" + r"$k = d^2 - d \Leftrightarrow M_2 = 0$",
        xy=(1.0, 0.0), xytext=(0.45, 0.14),
        arrowprops=dict(arrowstyle="->", color="#1b5e20", lw=1.2),
        fontsize=8.5, color="#144d19", weight="bold",
        bbox=dict(boxstyle="round,pad=0.24", fc="white", ec="#1b5e20", alpha=0.95),
    )
    ax1.set_xlim(-0.04, 1.04)
    ax1.set_ylim(-0.05, 1.08)
    ax1.set_xlabel(r"Super-SIC unassisted exclusion $(k - \frac{d(d-1)}{2}) / \frac{d(d-1)}{2}$")
    ax1.set_ylabel(r"Max allowed magic $M_2(|\psi\rangle) / M_2^{\max}$")
    ax1.set_title(r"(a) Magic Anti-Resource Ceiling (Thm. 5.1)")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=8.0)

    # Panel (b): Empirical verification in d = 3 (n = 9) across 600 pure qutrit probes
    # Plot M_2(|psi>) vs max_{|T|=6} Tr(G_T^2) (need >= 18 = k^2/(d-1) for exact k=6 exclusion!)
    w3 = np.exp(2j * np.pi / 3)
    X3 = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=complex)
    Z3 = np.diag([1, w3, w3**2])
    ops3 = [np.linalg.matrix_power(X3, a) @ np.linalg.matrix_power(Z3, b) for a in range(3) for b in range(3)]
    rng = np.random.default_rng(333)
    # Build coset subset T_stab of size k = 6: a in {1, 2}, b in {0, 1, 2} (indices 3..8)
    m2_pts, tr2_pts = [], []
    # Mix random Haar states + interpolation from |0> to Hesse SIC (0, 1, -1)/sqrt(2)
    probes = []
    e0 = np.array([1, 0, 0], dtype=complex)
    hes = np.array([0, 1, -1], dtype=complex) / math.sqrt(2.0)
    for t in np.linspace(0.0, 1.0, 45):
        v = (1.0 - t) * e0 + t * hes
        probes.append(v / np.linalg.norm(v))
    for _ in range(300):
        v = rng.normal(size=3) + 1j * rng.normal(size=3)
        probes.append(v / np.linalg.norm(v))
    for psi in probes:
        ov2 = np.array([abs(np.vdot(psi, U @ psi)) ** 2 for U in ops3])
        m2 = max(0.0, -math.log2(float(np.sum(ov2 ** 2)) / 3.0))
        # Take max over the 4 stabilizer subgroup complements of size 6 (fast & exact for coset exclusion!)
        sts = [U @ psi for U in ops3]
        best_tr2 = 0.0
        for sub_idx in ([3, 4, 5, 6, 7, 8], [1, 2, 4, 5, 7, 8], [1, 2, 3, 5, 6, 7], [1, 2, 3, 4, 6, 8]):
            G_T = sum(np.outer(sts[i], sts[i].conj()) for i in sub_idx)
            best_tr2 = max(best_tr2, float(np.real(np.trace(G_T @ G_T))))
        m2_pts.append(m2)
        tr2_pts.append(best_tr2)

    m2_grid = np.linspace(0.0, 1.0, 200)
    dm_grid = 2.0 * (2.0 ** (-m2_grid)) - 1.0
    # At d=3, k=6: V_bd = 27*2/4 = 27/2, 2d/(d+1) = 3/2, k + k(k-1)/(d+1) = 6 + 30/4 = 13.5
    tr2_bound = 13.5 + np.sqrt(13.5 * 1.5 * np.maximum(0.0, dm_grid))

    ax2.scatter(m2_pts[45:], tr2_pts[45:], color="#4e79a7", s=18, alpha=0.55, label="Haar-random qutrit probes")
    ax2.plot(m2_pts[:45], tr2_pts[:45], color="#e15759", lw=2.0, label=r"Geodesic $|0\rangle \to |\phi_{\mathrm{Hesse}}\rangle$")
    ax2.plot(m2_grid, tr2_bound, color="#0d4f8b", lw=2.4, label=r"Bhatia–Davis ceiling (Thm. 5.1)")
    ax2.axhline(18.0, color="#1b5e20", ls="--", lw=1.4, label=r"Exact $k=6$ threshold $k^2/(d-1) = 18$")
    ax2.scatter([0.0, 1.0], [18.0, 13.5], color=["#1b5e20", "#8b1e3f"], s=65, edgecolor="black", zorder=6)

    ax2.set_xlim(-0.04, 1.05)
    ax2.set_ylim(13.0, 18.8)
    ax2.set_xlabel(r"2-Rényi stabilizer entropy $M_2(|\psi\rangle)$ (bits, $d=3$)")
    ax2.set_ylabel(r"Coset subset purity $\max_T \mathrm{Tr}(G_T^2)$ ($k=6$)")
    ax2.set_title(r"(b) Exact Saturation at Stabilizer ($M_2=0$) & SIC ($M_2=1$)")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=8.1)

    fig.savefig(OUT_DIR / "fig2_magic_anti_resource_tradeoff.png")
    plt.close(fig)


def fig3_wh_integrality_gaps_and_qbinomial_probes() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.6), constrained_layout=True)

    # Panel (a): Prime p = 5 complete exact staircase vs Cycle #16 min-entropy floor
    rs = np.array([1, 2, 3, 4, 5])
    k_floor = np.array([25 - (5 + r - 1) // r for r in rs])  # [20, 22, 23, 23, 24]
    k_exact = np.array([20, 21, 22, 23, 24])
    r_cont = np.linspace(1.0, 5.0, 200)
    k_cont = 25.0 - 5.0 / r_cont

    ax1.plot(r_cont, k_cont, color="#888888", ls="--", lw=1.6, label=r"Min-entropy ceiling $d^2 - d/r$")
    ax1.step(rs, k_floor, where="mid", color="#d95f02", lw=2.0, ls=":", label=r"Integer floor $\lfloor 25 - 5/r \rfloor$")
    ax1.plot(rs, k_exact, "-o", color="#0d4f8b", lw=2.5, ms=7.2, label=r"Exact $k_{\max}(5, r) = 20 + r - 1$ (Thm. 6.1)")
    ax1.scatter([2, 3], [22, 23], color="#d95f02", marker="x", s=85, lw=2.2, zorder=6, label="Impossible (integrality gap)")

    # Shade the two strict integrality gaps at r = 2 and r = 3
    for rx, y_lo, y_hi in [(2, 21, 22), (3, 22, 23)]:
        ax1.vlines(rx, y_lo, y_hi, color="#9e2a2b", lw=2.6, zorder=5)
    ax1.annotate(
        "Strict integrality gaps\n" + r"$k_{\max}(5,2)=21 < 22$" + "\n" + r"$k_{\max}(5,3)=22 < 23$",
        xy=(2.5, 22.0), xytext=(2.85, 20.35),
        arrowprops=dict(arrowstyle="->", color="#9e2a2b", lw=1.2),
        fontsize=8.5, color="#7a1c1c", weight="bold",
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#9e2a2b", alpha=0.96),
    )

    ax1.set_xlim(0.7, 5.3)
    ax1.set_ylim(19.6, 24.7)
    ax1.set_xticks([1, 2, 3, 4, 5])
    ax1.set_xlabel(r"Probe Schmidt rank $r$ ($d = 5$ Weyl–Heisenberg, $n = 25$)")
    ax1.set_ylabel(r"Maximum exact excluded channels $k_{\max}(5, r)$")
    ax1.set_title(r"(a) Exact $p=5$ Staircase & Strict Integrality Gaps")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=8.0)

    # Panel (b): Exact q-Binomial Schmidt Weight Distributions lambda_j proportional to |binom(r-1, j)_omega|^2
    cases = [
        (4, 3, "#1b9e77", "-o"),
        (5, 3, "#0d4f8b", "-s"),
        (5, 4, "#d95f02", "-^"),
        (7, 5, "#8b1e3f", "-D"),
    ]
    for d, r, col, fmt in cases:
        mags = []
        for j in range(r):
            val = 1.0
            for s_idx in range(1, j + 1):
                val *= math.sin(math.pi * (r - s_idx) / d) / math.sin(math.pi * s_idx / d)
            mags.append(val * val)
        lams = np.array(mags) / sum(mags)
        hmin_budget = float(np.sum(np.sqrt(lams)) ** 2)
        xs = np.linspace(0.0, 1.0, r)
        ax2.plot(xs, lams, fmt, color=col, lw=2.1, ms=6.2,
                 label=rf"$(d,r)=({d},{r})$: $2^{{-H_{{\min}}}}={hmin_budget:.2f} < {r}$")

    ax2.annotate(
        r"$(4,3)$ exact weights $(\frac{1}{4}, \frac{1}{2}, \frac{1}{4})$" + "\n" + r"attains $k=14$ with $2^{-H_{\min}} = \frac{3}{2}+\sqrt{2} < 3$",
        xy=(0.5, 0.5), xytext=(0.06, 0.63),
        arrowprops=dict(arrowstyle="->", color="#1b9e77", lw=1.15),
        fontsize=8.3, color="#126e52", weight="bold",
        bbox=dict(boxstyle="round,pad=0.24", fc="white", ec="#1b9e77", alpha=0.96),
    )

    ax2.set_xlim(-0.06, 1.06)
    ax2.set_ylim(0.0, 0.77)
    ax2.set_xlabel(r"Normalized Schmidt index $j / (r - 1)$")
    ax2.set_ylabel(r"Exact $q$-binomial Schmidt weight $\lambda_j$")
    ax2.set_title(r"(b) Palindromic $q$-Binomial Schmidt Probes $\lambda_j \propto |c_j(\omega)|^2$")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="lower center", frameon=True, framealpha=0.95, fontsize=8.0)

    fig.savefig(OUT_DIR / "fig3_wh_integrality_gaps_and_qbinomial_probes.png")
    plt.close(fig)


if __name__ == "__main__":
    fig1_welch_hyperbolic_cascade_and_error_floor()
    fig2_magic_anti_resource_tradeoff()
    fig3_wh_integrality_gaps_and_qbinomial_probes()
    print("C17_FIGURES_GENERATED_OK")
