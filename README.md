# Equiangular Tight Frames, Stabilizer Magic, and Non-Commutative Uncertainty in Quantum $k$-Antidistinguishability

**Author:** Lluis Eriksson (`editor@airr.science`)  
**License:** MIT

## Overview

This repository contains the complete LaTeX manuscript, standalone zero-import Lean 4.36.0 formalization (`31` theorems), AST-pure zero-float exact-$\mathbb{Q}$ verifier (`16` checks), adversarial `pytest` suite (`32` tests), and 300-DPI STIX figure generator for:

> **Equiangular Tight Frames, Stabilizer Magic, and Non-Commutative Uncertainty in Quantum $k$-Antidistinguishability: The Samuelson–Welch Hyperbolic Cascade, Self-Dual Sub-ETF Saturation, Exact Magic–Exclusion Tradeoffs, and Prime-Dimension Weyl–Heisenberg Integrality Gaps**

### Core Theorems
1. **Theorem 3.1 (Samuelson–ETF Ceiling, Sub-ETF Rigidity & Welch Hyperbolic Cascade):** Exact subset-invariant variance $\operatorname{Var}(\lambda(G_T)) = \frac{(d-1)k(n-k)}{d^2(n-1)}$ for every $(n,d)$ real/complex ETF, universal ceiling $k_{\mathrm{Sam}}(n,d) = \frac{n(d-1)^2}{n + d^2 - 2d}$ ($=\frac{d(d-1)}{2}$ for SIC-POVMs), closed-form minimum-error floor above $k_{\mathrm{Sam}}$, iff sub-ETF equality rigidity ($d \ge 3$) tracing the Welch hyperbola $n(d,\alpha) = \frac{d(1-\alpha^2)}{1 - d\alpha^2}$ ($d < 1/\alpha^2$), exact saturation along Hesse–Trine ($\alpha = 1/2$) and $\mathrm{ETF}(28,7) \to \mathrm{ETF}(16,6)$ [self-dual] $\to \mathrm{ETF}(10,5)$ ($\alpha = 1/3$), and exact $24$-exclusion of the $64$-state Hoggar SIC in $\mathbb{C}^8$ contrasted with full-spark frames (regular simplices $k_{\max} = d - 1$) and empirical affine-line full rank of the $p = 7$ Yu–Wang argument-Legendre SIC (`arXiv:2612.07706`).
2. **Theorem 4.1 (Universal MUB Ceiling & Bi-Directional $(9_4, 12_3)$ Hesse–MUB Duality):** Universal ceiling $k_{\max}(\mathrm{MUB}_{d,m}) \le \frac{md(d-1)}{m+d-1}$ ($\frac{d^2-1}{2}$ for complete MUBs) and exact mutual saturation in $d = 3$ between the $9$ Hesse SIC states and $12$ complete MUBs.
3. **Theorem 5.1 (Stabilizer Magic Anti-Resource Law & Rigidity):** Exact centered-SIC + Bhatia–Davis tradeoff linking unassisted Weyl--Heisenberg $k$-exclusion to $2$-Rényi stabilizer entropy $M_2(\ket{\psi})$, saturated identically at both extremes (SIC fiducials $k = \frac{d(d-1)}{2}$ and stabilizer states $k = d^2 - d$) and proving $k = d^2 - d \iff M_2(\ket{\psi}) = 0$.
4. **Theorem 6.1 (Non-Divisor Schmidt Ranks, Operator-Rank Uncertainty & $q$-Binomial Probes):** Addresses Open Problem 8.2 of `ARR-2026-2GYT4A8PWX9XJB5S`: exact operator-rank / Pauli-sparsity duality, universal $2$-term rank floor $d(1 - 1/p_{\min}(d))$ yielding strict integrality gaps below $\lfloor d^2 - d/r \rfloor$ for every odd $d \ge 5$, universal palindromic $q$-binomial probes achieving $k = d(d-1) + r - 1$ for all $(d, r)$, and complete exact determination $k_{\max}(5, 1..5) = (20, 21, 22, 23, 24)$ for prime $p = 5$.

## Reproducibility
```bash
lean -DwarningAsError=true lean/EtfMagicUncertaintyAntidistinguishability.lean
python3 verify_etf_magic_uncertainty.py
pytest -q tests/test_adversarial.py
python3 scripts/generate_figures.py
cd paper && pdflatex -interaction=nonstopmode main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```
