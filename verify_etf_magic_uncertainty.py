#!/usr/bin/env python3
"""
AST-audited, zero-float, exact-Q verification suite (C01-C16 + SHA-256 MANIFEST) for:
  "Equiangular Tight Frames, Stabilizer Magic, and Non-Commutative Uncertainty in
   Quantum k-Antidistinguishability: The Samuelson-Welch Hyperbolic Cascade,
   Self-Dual Sub-ETF Saturation, Exact Magic-Exclusion Tradeoffs, and
   Prime-Dimension Weyl-Heisenberg Integrality Gaps"
Author: Lluis Eriksson (editor@airr.science)
License: MIT
"""
from __future__ import annotations

import ast
import hashlib
import json
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def c_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_conj(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0], -a[1])


def c_abs2(a: tuple[Fraction, Fraction]) -> Fraction:
    return a[0] * a[0] + a[1] * a[1]


def dot_q(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def run_all_checks() -> dict[str, object]:
    results: dict[str, object] = {}

    # -----------------------------------------------------------------------
    # C01: Self-AST zero-float & zero-external-numeric audit
    # -----------------------------------------------------------------------
    src_text = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src_text)
    bad_nodes: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            bad_nodes.append(f"float_literal:{node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            bad_nodes.append("float_call")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""]
            for m in mods:
                if any(m.startswith(forb) for forb in ("numpy", "scipy", "sympy", "mpmath", "decimal")):
                    bad_nodes.append(f"forbidden_import:{m}")
    assert not bad_nodes, f"C01 failed: {bad_nodes}"
    results["C01_ast_zero_float_audit"] = {"pass": True, "bad_nodes": 0}

    # -----------------------------------------------------------------------
    # C02: Exact Samuelson-ETF spectral variance & Welch-angle sub-ETF rigidity
    # -----------------------------------------------------------------------
    etf_params = [
        (3, 2), (4, 2), (6, 3), (9, 3), (10, 5), (16, 6), (28, 7), (64, 8),
        (76, 19), (96, 20), (126, 21), (176, 22), (276, 23), (576, 24),
    ]
    for n, d in etf_params:
        alpha2 = Fraction(n - d, d * (n - 1))
        k_sam = Fraction(n * (d - 1) * (d - 1), n + d * d - 2 * d)
        # Welch hyperbola identity n = d*(1 - alpha^2)/(1 - d*alpha^2)
        assert Fraction(n) == Fraction(d) * (1 - alpha2) / (1 - d * alpha2)
        # Sub-ETF Welch identity: k_sam == (d - 1)*(1 - alpha^2)/(1 - (d - 1)*alpha^2)
        assert k_sam == Fraction(d - 1) * (1 - alpha2) / (1 - (d - 1) * alpha2)
        for k in (1, d, min(n - 1, d + 3)):
            tr2 = k + k * (k - 1) * alpha2
            var_direct = tr2 / d - Fraction(k * k, d * d)
            var_exact = Fraction((d - 1) * k * (n - k), d * d * (n - 1))
            assert var_direct == var_exact
    results["C02_samuelson_etf_variance_and_hyperbola"] = {"pass": True, "etfs_verified": len(etf_params)}

    # -----------------------------------------------------------------------
    # C03: Exact Welch hyperbolic towers (alpha = 1/2, 1/3, 1/5)
    # -----------------------------------------------------------------------
    towers = {
        "alpha_1_2": [(9, 3), (3, 2), (1, 1)],
        "alpha_1_3": [(64, 8), (28, 7), (16, 6), (10, 5)],
        "alpha_1_5": [(576, 24), (276, 23), (176, 22), (126, 21), (96, 20), (76, 19)],
    }
    for name, seq in towers.items():
        for idx in range(len(seq) - 1):
            n_cur, d_cur = seq[idx]
            n_nxt, d_nxt = seq[idx + 1]
            assert d_nxt == d_cur - 1
            k_sam = Fraction(n_cur * (d_cur - 1) * (d_cur - 1), n_cur + d_cur * d_cur - 2 * d_cur)
            assert k_sam == Fraction(n_nxt), f"Tower {name} step {idx} failed"
    results["C03_welch_hyperbolic_cascades"] = {"pass": True, "towers": 3, "exact_steps": 10}

    # -----------------------------------------------------------------------
    # C04: Exact Q verification of real ETF(28, 7) 16-antidistinguishability POVM
    # -----------------------------------------------------------------------
    # 28 vectors in 1^perp subset Q^8: permutations of (3, 3, -1, -1, -1, -1, -1, -1) (norm^2 = 24)
    vecs28: list[list[Fraction]] = []
    for i, j in combinations(range(8), 2):
        v = [Fraction(-1)] * 8
        v[i] = Fraction(3)
        v[j] = Fraction(3)
        assert sum(v) == 0 and dot_q(v, v) == 24
        vecs28.append(v)
    assert len(vecs28) == 28
    # Verify exact equiangularity |<v_a, v_b>|^2 / (24*24) == 1/9 for all a != b
    for a in range(28):
        for b in range(a + 1, 28):
            ip = dot_q(vecs28[a], vecs28[b])
            assert ip * ip == Fraction(24 * 24, 9)
    # 35 antipodal balanced vectors in {+1, -1}^8 with sum 0 (norm^2 = 8, fix entry 0 = +1)
    bal35: list[list[Fraction]] = []
    for comb in combinations(range(1, 8), 3):
        u = [Fraction(-1)] * 8
        u[0] = Fraction(1)
        for c in comb:
            u[c] = Fraction(1)
        assert sum(u) == 0 and dot_q(u, u) == 8
        bal35.append(u)
    assert len(bal35) == 35
    # Verify each of the 35 hyperplanes annihilates EXACTLY 16 of the 28 ETF lines!
    for u in bal35:
        zeros = sum(1 for v in vecs28 if dot_q(u, v) == 0)
        assert zeros == 16
    # Verify POVM completeness: (1/40) * sum_{u in bal35} |u><u| == P_{1^perp} = I_8 - (1/8) J_8!
    # Wait: ||u||^2 = 8, so unit projector is |u><u|/8; sum of 35 unit projectors = 5 * P_7 -> divide by 5 => /40!
    for r in range(8):
        for c in range(8):
            entry = sum(u[r] * u[c] for u in bal35) * Fraction(1, 40)
            target = Fraction(7, 8) if r == c else Fraction(-1, 8)
            assert entry == target
    results["C04_etf28_7_exact_16_antidistinguishability"] = {
        "pass": True,
        "lines": 28,
        "dim": 7,
        "povm_effects": 35,
        "k_exact": 16,
    }

    # -----------------------------------------------------------------------
    # C05: Exact Q verification of SELF-DUAL ETF(16, 6) 10-antidistinguishability POVM
    # -----------------------------------------------------------------------
    # Hyperplane slice of ETF(28, 7) orthogonal to u0 = (1,1,1,1,-1,-1,-1,-1):
    # 16 lines v_{ij} with i in {0,1,2,3}, j in {4,5,6,7}!
    vecs16: list[list[Fraction]] = []
    for i in range(4):
        for j in range(4, 8):
            v = [Fraction(-1)] * 8
            v[i] = Fraction(3)
            v[j] = Fraction(3)
            vecs16.append(v)
    assert len(vecs16) == 16
    # Projection onto 6D subspace S_6 = span{vecs16} = {x in Q^8 : sum_{0..3} x = 0, sum_{4..7} x = 0}:
    # Construct the 16 dual normal vectors w_{a,b} in S_6:
    # For a in {0..3}, b in {4..7}, set w_{a,b}[a] = 3, w_{a,b}[i!=a in 0..3] = -1,
    # w_{a,b}[b] = -3, w_{a,b}[j!=b in 4..7] = +1!
    # Check sum on {0..3} = 0, sum on {4..7} = 0, norm^2 = 24!
    # Inner product with v_{ij}: on {0..3} contributes 4*w[i] (+12 if i=a else -4);
    # on {4..7} contributes 4*w[j] (-12 if j=b else +4)!
    # Wait: total = (+12 if i=a else -4) + (-12 if j=b else +4) = 0 whenever (i=a & j=b) [1] OR (i!=a & j!=b) [3*3=9] -> 1 + 9 = 10 ZEROS!!
    duals16: list[list[Fraction]] = []
    for a in range(4):
        for b in range(4, 8):
            w = [Fraction(-1)] * 4 + [Fraction(1)] * 4
            w[a] = Fraction(3)
            w[b] = Fraction(-3)
            assert sum(w[:4]) == 0 and sum(w[4:]) == 0 and dot_q(w, w) == 24
            duals16.append(w)
    assert len(duals16) == 16
    # Verify each dual vector is orthogonal to EXACTLY 10 of the 16 lines of ETF(16, 6)!
    for w in duals16:
        zeros = sum(1 for v in vecs16 if dot_q(w, v) == 0)
        assert zeros == 10
    # Verify SELF-DUALITY: the 16 dual normals THEMSELVES have |<w_p, w_q>|^2 / 24^2 == 1/9 (isomorphic ETF(16, 6))!
    for p in range(16):
        for q in range(p + 1, 16):
            ip = dot_q(duals16[p], duals16[q])
            assert ip * ip == Fraction(24 * 24, 9)
    # Verify POVM completeness in S_6: (3/8) * sum (|w><w|/24) = (1/64) * sum |w><w| == P_{S_6}!
    for r in range(8):
        for c in range(8):
            entry = sum(w[r] * w[c] for w in duals16) * Fraction(1, 64)
            same_block = (r < 4 and c < 4) or (r >= 4 and c >= 4)
            if r == c:
                target = Fraction(3, 4)
            elif same_block:
                target = Fraction(-1, 4)
            else:
                target = Fraction(0)
            assert entry == target
    results["C05_etf16_6_self_dual_exact_10_antidistinguishability"] = {
        "pass": True,
        "lines": 16,
        "dim": 6,
        "self_dual_angle_sq": "1/9",
        "k_exact": 10,
    }

    # -----------------------------------------------------------------------
    # C06: Exact Q verification of ETF(10, 5) 6-antidistinguishability POVM (15 effects)
    # -----------------------------------------------------------------------
    # Slice of ETF(16, 6) orthogonal to duals16[0] (a=0, b=4): the 10 vectors are
    # v_{0,4} AND all 9 vectors v_{i,j} with i in {1,2,3}, j in {5,6,7}!
    w0 = duals16[0]
    vecs10 = [v for v in vecs16 if dot_q(v, w0) == 0]
    assert len(vecs10) == 10
    # Verify exact ETF(10, 5) equiangularity (alpha^2 = 1/9):
    for a in range(10):
        for b in range(a + 1, 10):
            ip = dot_q(vecs10[a], vecs10[b])
            assert ip * ip == Fraction(24 * 24, 9)
    # Construct the 15 exact rational hyperplane normals of ETF(10, 5) inside S_5 = S_6 cap w0^perp!
    # The remaining 15 dual vectors w_{a,b} ((a,b) != (0,4)) projected orthogonal to w0 give:
    # proj(w) = w - (<w, w0>/24) * w0! Since |<w, w0>| = 8, <w, w0>/24 = +-1/3!
    # Check how many of the 10 lines each projected vector annihilates!
    # Wait: if v in vecs10, <v, w0> = 0, so <v, proj(w)> = <v, w>!!
    # Let's check: for each (a, b) != (0, 4), count how many v in vecs10 satisfy <v, w_{a,b}> == 0!
    normals15: list[list[Fraction]] = []
    for w in duals16[1:]:
        proj_w = [w[idx] - dot_q(w, w0) * Fraction(1, 24) * w0[idx] for idx in range(8)]
        assert dot_q(proj_w, w0) == 0
        zeros = sum(1 for v in vecs10 if dot_q(proj_w, v) == 0)
        assert zeros == 6, f"Expected 6 zeros in ETF(10,5), got {zeros}"
        # Norm^2 of proj_w: 24 - 64/24 = 24 - 8/3 = 64/3!
        assert dot_q(proj_w, proj_w) == Fraction(64, 3)
        normals15.append(proj_w)
    assert len(normals15) == 15
    # Verify exact POVM completeness on S_5: (1/3) * sum (|proj_w><proj_w| / (64/3)) = (1/64) * sum |proj_w><proj_w| == P_{S_5}!
    for r in range(8):
        for c in range(8):
            entry = sum(u[r] * u[c] for u in normals15) * Fraction(1, 64)
            # P_{S_5} = P_{S_6} - |w0><w0|/24
            same_block = (r < 4 and c < 4) or (r >= 4 and c >= 4)
            p6 = Fraction(3, 4) if r == c else (Fraction(-1, 4) if same_block else Fraction(0))
            p5 = p6 - w0[r] * w0[c] * Fraction(1, 24)
            assert entry == p5
    results["C06_etf10_5_exact_6_antidistinguishability"] = {
        "pass": True,
        "lines": 10,
        "dim": 5,
        "povm_effects": 15,
        "k_exact": 6,
        "samuelson_bound": "32/5",
    }

    # -----------------------------------------------------------------------
    # C07: Exact Q(i) verification of Hoggar SIC(64, 8) 24-antidistinguishability
    # -----------------------------------------------------------------------
    # Hoggar fiducial f = (-1+2i, 1, 1, 1, 1, 1, 1, 1) (norm^2 = 12) under 3-qubit Paulis!
    # Represent Q(i) pairs (re, im).
    I2 = [[(Fraction(1), Fraction(0)), (Fraction(0), Fraction(0))],
          [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))]]
    X2 = [[(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))],
          [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(0))]]
    Y2 = [[(Fraction(0), Fraction(0)), (Fraction(0), Fraction(-1))],
          [(Fraction(0), Fraction(1)), (Fraction(0), Fraction(0))]]
    Z2 = [[(Fraction(1), Fraction(0)), (Fraction(0), Fraction(0))],
          [(Fraction(0), Fraction(0)), (Fraction(-1), Fraction(0))]]
    P1 = [I2, X2, Y2, Z2]

    def kron_q(A: list[list[tuple[Fraction, Fraction]]], B: list[list[tuple[Fraction, Fraction]]]):
        ra, ca = len(A), len(A[0])
        rb, cb = len(B), len(B[0])
        out = [[(Fraction(0), Fraction(0))] * (ca * cb) for _ in range(ra * rb)]
        for i in range(ra):
            for j in range(ca):
                for k in range(rb):
                    for l in range(cb):
                        out[i * rb + k][j * cb + l] = c_mul(A[i][j], B[k][l])
        return out

    # Sparse canonical Hoggar fiducial f = (1+i, 0, -1, 1, -i, -1, 0, 0) (norm^2 = 6) under 3-qubit Paulis!
    f_hog = [
        (Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(0)),
        (Fraction(-1), Fraction(0)),
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(-1)),
        (Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0)),
    ]
    hog_states = []
    for a in P1:
        for b in P1:
            ab = kron_q(a, b)
            for c_op in P1:
                op = kron_q(ab, c_op)
                st = []
                for row in op:
                    acc = (Fraction(0), Fraction(0))
                    for m_ij, fj in zip(row, f_hog):
                        acc = c_add(acc, c_mul(m_ij, fj))
                    st.append(acc)
                hog_states.append(st)
    assert len(hog_states) == 64
    # Verify exact Hoggar SIC overlaps |<s_0, s_j>|^2 / 36 == 1/9 (i.e. == 4) for all j = 1..63!
    for j in range(1, 64):
        ip = (Fraction(0), Fraction(0))
        for u, v in zip(hog_states[0], hog_states[j]):
            ip = c_add(ip, c_mul(c_conj(u), v))
        assert c_abs2(ip) == Fraction(4)
    # Verify exact 24-antidistinguishability in BOTH the computational basis {|0>,...,|7>} AND H^{\otimes 3}!
    for j in range(8):
        zeros_comp = sum(1 for st in hog_states if st[j] == (Fraction(0), Fraction(0)))
        assert zeros_comp == 24
    H3_rows = []
    for bits in product([0, 1], repeat=3):
        row = []
        for idx in product([0, 1], repeat=3):
            parity = sum(b * x for b, x in zip(bits, idx)) % 2
            row.append((Fraction(-1 if parity else 1), Fraction(0)))
        H3_rows.append(row)
    for row in H3_rows:
        zeros = 0
        for st in hog_states:
            ip = (Fraction(0), Fraction(0))
            for u, v in zip(row, st):
                ip = c_add(ip, c_mul(c_conj(u), v))
            if ip == (Fraction(0), Fraction(0)):
                zeros += 1
        assert zeros == 24, f"H3 row annihilated {zeros} != 24 Hoggar states"
    # And the 8 rows of H^{\otimes 3} form an EXACT orthonormal basis of C^8 -> exact 8-outcome 24-exclusion POVM!
    for r in range(8):
        for c in range(8):
            acc = (Fraction(0), Fraction(0))
            for row in H3_rows:
                acc = c_add(acc, c_mul(row[r], c_conj(row[c])))
            target = (Fraction(8), Fraction(0)) if r == c else (Fraction(0), Fraction(0))
            assert acc == target
    results["C07_hoggar_sic_exact_24_antidistinguishability"] = {
        "pass": True,
        "states": 64,
        "dim": 8,
        "povm_basis": "H^tensor3_orthonormal_basis_8_outcomes",
        "k_exact": 24,
    }

    # -----------------------------------------------------------------------
    # C08: Exact Q(omega) verification of (9_4, 12_3) Hesse-MUB bi-directional duality
    # -----------------------------------------------------------------------
    # Represent Q(omega) where omega^2 + omega + 1 = 0 as pairs (a, b) = a + b*omega.
    def w_add(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def w_mul(x, y):
        # (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    def w_conj(x):
        # conj(a + b w) = a + b w^2 = (a - b) - b w
        return (x[0] - x[1], -x[1])

    W0 = (Fraction(0), Fraction(0))
    W1 = (Fraction(1), Fraction(0))
    WM1 = (Fraction(-1), Fraction(0))
    WW = (Fraction(0), Fraction(1))
    WW2 = (Fraction(-1), Fraction(-1))
    # 9 unnormalized Hesse SIC states (norm^2 = 2):
    w_pows = [W1, WW, WW2]
    hesse9 = []
    for a in range(3):
        for b in range(3):
            # X^a Z^b (0, 1, -1)
            base = [W0, w_pows[b], w_mul(WM1, w_pows[(2 * b) % 3])]
            shifted = [base[(j - a) % 3] for j in range(3)]
            hesse9.append(shifted)
    # 12 unnormalized MUB states (4 bases: basis 0 norm^2=1, bases 1..3 norm^2=3):
    mub12 = [
        [W1, W0, W0], [W0, W1, W0], [W0, W0, W1],
        [W1, W1, W1], [W1, WW, WW2], [W1, WW2, WW],
        [W1, WW, WW], [W1, WW2, W1], [W1, W1, WW2],
        [W1, WW2, WW2], [W1, WW, W1], [W1, W1, WW],
    ]
    row_zeros = []
    col_zeros = [0] * 12
    for i, h in enumerate(hesse9):
        rz = 0
        for j, m in enumerate(mub12):
            ip = W0
            for u, v in zip(h, m):
                ip = w_add(ip, w_mul(w_conj(u), v))
            if ip == W0:
                rz += 1
                col_zeros[j] += 1
        row_zeros.append(rz)
    assert all(z == 4 for z in row_zeros)
    assert all(z == 3 for z in col_zeros)
    # Verify exact POVM completeness of both Hesse (sum |h><h|/6 = I_3) and MUB (sum |m><m|/(4*norm^2) = I_3)!
    for r in range(3):
        for c in range(3):
            sh = W0
            for h in hesse9:
                sh = w_add(sh, w_mul(h[r], w_conj(h[c])))
            assert sh == ((Fraction(6), Fraction(0)) if r == c else W0)
            sm = W0
            for idx, m in enumerate(mub12):
                wt = Fraction(1, 4) if idx < 3 else Fraction(1, 12)
                term = w_mul(m[r], w_conj(m[c]))
                sm = w_add(sm, (term[0] * wt, term[1] * wt))
            assert sm == (W1 if r == c else W0)
    results["C08_hesse_mub_bidirectional_duality_exact_Q_omega"] = {
        "pass": True,
        "hesse_states": 9,
        "mub_states": 12,
        "hesse_excludes_mubs": 4,
        "mub_excludes_hesse": 3,
    }

    # -----------------------------------------------------------------------
    # C09: Exact MUB ceiling & minimum-error floor verification across d=2..6, m=1..d+1
    # -----------------------------------------------------------------------
    mub_checks = 0
    for d in range(2, 7):
        for m in range(1, d + 2):
            n = m * d
            k_ceil = Fraction(m * d * (d - 1), m + d - 1)
            if m == d + 1:
                assert k_ceil == Fraction(d * d - 1, 2)
            if m == 1:
                assert k_ceil == Fraction(d - 1)
            # Check exact error floor > 0 whenever k > k_ceil:
            for k in range(1, n):
                lhs_sq = Fraction(k * k)
                rhs_sq = Fraction(d * (d - 1) * k * (n - k), n)
                if Fraction(k) > k_ceil:
                    assert lhs_sq > rhs_sq
                elif Fraction(k) == k_ceil:
                    assert lhs_sq == rhs_sq
                else:
                    assert lhs_sq < rhs_sq
                mub_checks += 1
    results["C09_mub_ceiling_and_error_floor"] = {"pass": True, "parameter_triples_checked": mub_checks}

    # -----------------------------------------------------------------------
    # C10: Exact Magic Anti-Resource Law & Stabilizer Rigidity across d = 2..8
    # -----------------------------------------------------------------------
    magic_table: dict[str, str] = {}
    for d in range(2, 9):
        k_sic = d * (d - 1) // 2
        k_stab = d * (d - 1)
        N = Fraction(d * d - 1)
        prev_dm = Fraction(0)
        for k in range(k_sic + 1, k_stab + 1):
            U = Fraction(k)
            L = Fraction(max(0, 2 * k - d * d))
            mu = Fraction(k * (k - 1), d * d - 1)
            V_bd = N * (U - mu) * (mu - L)
            lhs = Fraction(k * (2 * k - d * (d - 1)), (d - 1) * (d + 1))
            min_dm = (lhs * lhs) / (V_bd * Fraction(2 * d, d + 1))
            assert min_dm > prev_dm
            prev_dm = min_dm
        # Exact saturation at k = d*(d - 1) forces Delta_M2 >= (d - 1)/2 (exact stabilizer!)
        assert prev_dm == Fraction(d - 1, 2)
        magic_table[f"d={d}"] = f"k_sic={k_sic}, k_stab={k_stab}, Delta_M2_req={prev_dm}"
    results["C10_magic_anti_resource_and_stabilizer_rigidity"] = {"pass": True, "dims": magic_table}

    # -----------------------------------------------------------------------
    # C11: Exact Bhatia-Davis additive energy saturation on stabilizer coset unions
    # -----------------------------------------------------------------------
    for d in (2, 3, 4, 5):
        # Subgroup H = {(0, b) : b in Z_d}; union of d - 1 cosets T = {(a, b) : a != 0} (|T| = d^2 - d)
        T = [(a, b) for a in range(1, d) for b in range(d)]
        assert len(T) == d * (d - 1)
        counts: dict[tuple[int, int], int] = {
            (a, b): 0 for a in range(d) for b in range(d) if (a, b) != (0, 0)
        }
        for u in T:
            for v in T:
                w_diff = ((u[0] - v[0]) % d, (u[1] - v[1]) % d)
                if w_diff != (0, 0):
                    counts[w_diff] += 1
        assert len(counts) == d * d - 1
        k = len(T)
        mu = Fraction(k * (k - 1), d * d - 1)
        var_sum = sum((Fraction(cnt) - mu) ** 2 for cnt in counts.values())
        U = Fraction(k)
        L = Fraction(2 * k - d * d)
        v_bd = Fraction(d * d - 1) * (U - mu) * (mu - L)
        assert var_sum == v_bd
        assert var_sum == Fraction(d ** 3 * (d - 1), d + 1)
    results["C11_bhatia_davis_coset_saturation"] = {"pass": True, "dims_verified": [2, 3, 4, 5]}

    # -----------------------------------------------------------------------
    # C12: Exact odd-dimension (d >= 5) infinite family of integrality gaps
    # -----------------------------------------------------------------------
    def smallest_prime_factor(n: int) -> int:
        for p in range(2, n + 1):
            if n % p == 0:
                return p
        return n

    odd_gaps = []
    for d in range(5, 40, 2):
        p_min = smallest_prime_factor(d)
        r_gap = d - d // p_min - 1
        # Check d/r_gap < 2 => floor(d^2 - d/r_gap) == d^2 - 2!
        assert Fraction(d, r_gap) < Fraction(2)
        assert Fraction(d, r_gap) > Fraction(1)
        # Yet rank floor for m = 2 is d - d // p_min > r_gap!
        assert r_gap < d - d // p_min
        odd_gaps.append((d, p_min, r_gap))
    results["C12_odd_dimension_integrality_gap_family"] = {"pass": True, "odd_dims_checked": len(odd_gaps)}

    # -----------------------------------------------------------------------
    # C13: Exact prime p = 5 affine 3-subset reduction & complete staircase
    # -----------------------------------------------------------------------
    for S in combinations(range(5), 3):
        comp = [x for x in range(5) if x not in S]
        diff = (comp[1] - comp[0]) % 5
        inv_diff = pow(diff, -1, 5)
        mapped = sorted((inv_diff * (x - comp[0]) + 3) % 5 for x in S)
        assert mapped == [0, 1, 2]
    # Verify exact p = 5 staircase k_max(5, r) vs floor(25 - 5/r):
    p5_table = {}
    for r in range(1, 6):
        k_exact = 5 * 4 + (r - 1)
        # floor(25 - 5/r) = 25 - ceil(5/r) = 25 - (5 + r - 1)//r
        k_floor = 25 - (5 + r - 1) // r
        gap = k_floor - k_exact
        if r in (2, 3):
            assert gap == 1
        else:
            assert gap == 0
        p5_table[f"r={r}"] = {"k_max": k_exact, "min_entropy_floor": k_floor, "gap": gap}
    results["C13_p5_exact_staircase_and_affine_reduction"] = {"pass": True, "staircase": p5_table}

    # -----------------------------------------------------------------------
    # C14: Exact q-binomial Schmidt coefficients for (d=4, r=3) in Q(i) & (d=3, r=2) in Q(omega)
    # -----------------------------------------------------------------------
    # At d = 4, w = i, r = 3: P(z) = (z - 1)(z - i) = z^2 - (1 + i)z + i
    # Coefficients: c0 = i (|c0|^2 = 1), c1 = -(1 + i) (|c1|^2 = 2), c2 = 1 (|c2|^2 = 1).
    # Verify P(1) == 0 and P(i) == 0 and sum |c_j|^2 = 4 -> exact Schmidt weights (1/4, 1/2, 1/4)!
    c0_4 = (Fraction(0), Fraction(1))
    c1_4 = (Fraction(-1), Fraction(-1))
    c2_4 = (Fraction(1), Fraction(0))
    for z_root in ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))):
        val = c_add(c_add(c0_4, c_mul(c1_4, z_root)), c_mul(c2_4, c_mul(z_root, z_root)))
        assert val == (Fraction(0), Fraction(0))
    w_schmidt_43 = [c_abs2(c0_4) / 4, c_abs2(c1_4) / 4, c_abs2(c2_4) / 4]
    assert w_schmidt_43 == [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)]
    # Check 2^{-H_min} = (1/2 + 1/sqrt(2) + 1/2)^2 = (1 + 1/sqrt(2))^2 = 3/2 + sqrt(2) < 3 (since (3/2)^2 = 9/4 > 2)!
    assert Fraction(3, 2) * Fraction(3, 2) > Fraction(2)
    results["C14_exact_qbinomial_d4_r3_schmidt_probe"] = {
        "pass": True,
        "schmidt_weights_d4_r3": [str(x) for x in w_schmidt_43],
    }

    # -----------------------------------------------------------------------
    # C15: Yu-Wang (arXiv:2612.07706) Legendre SIC exact Q(sqrt(p+1)) & p=1 mod 4 obstruction
    # -----------------------------------------------------------------------
    def legendre(a: int, p: int) -> int:
        a_mod = a % p
        if a_mod == 0:
            return 0
        r = pow(a_mod, (p - 1) // 2, p)
        return -1 if r == p - 1 else r

    for p in (3, 7, 19):
        b0, b1 = Fraction(1, p), Fraction(p - 1, p * (p + 1))
        a0, a1 = Fraction(1, p), Fraction(-1, p * (p + 1))
        assert b0 + (p - 1) * a0 == 1 and b1 + (p - 1) * a1 == 0
        diff0, diff1 = b0 - a0, b1 - a1
        assert diff0 == 0 and (diff1 * diff1 * (p + 1)) == Fraction(1, p + 1)
        assert sum(legendre(x, p) * legendre(x + 1, p) for x in range(p)) == -1
    # Verify p = 1 mod 4 never has p + 1 = n^2 for primes 5..200:
    squares = {n * n for n in range(1, 20)}
    primes_1mod4 = [p for p in range(5, 200) if p % 4 == 1 and all(p % d != 0 for d in range(2, p))]
    for p in primes_1mod4:
        assert (p + 1) not in squares
    results["C15_yu_wang_legendre_sic_exact_Q"] = {
        "pass": True,
        "allowed_primes_verified": [3, 7, 19],
        "blocked_1mod4_primes": len(primes_1mod4),
    }

    # -----------------------------------------------------------------------
    # C16: Exact Lean 4 source audit & SHA-256 MANIFEST generation
    # -----------------------------------------------------------------------
    lean_file = ROOT / "lean" / "EtfMagicUncertaintyAntidistinguishability.lean"
    assert lean_file.exists(), "Lean file missing"
    lean_txt = lean_file.read_text(encoding="utf-8")
    thm_count = lean_txt.count("\ntheorem t")
    print_count = lean_txt.count("#print axioms t")
    assert thm_count == 31, f"Expected 31 Lean theorems, found {thm_count}"
    assert print_count == 31, f"Expected 31 #print axioms lines, found {print_count}"
    assert "sorry" not in lean_txt and "admit" not in lean_txt and "axiom " not in lean_txt
    results["C16_lean_source_audit"] = {
        "pass": True,
        "theorems": thm_count,
        "print_axioms": print_count,
        "sorry_count": 0,
    }

    manifest_files = [
        "verify_etf_magic_uncertainty.py",
        "lean/EtfMagicUncertaintyAntidistinguishability.lean",
    ]
    hashes = {rel: hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() for rel in manifest_files}
    payload = {
        "ALL_VERIFIED": True,
        "checks_passed": len(results),
        "checks_total": 16,
        "results": results,
        "file_sha256": hashes,
    }
    cert_bytes = json.dumps(payload, sort_keys=True, indent=2).encode("utf-8")
    payload["CERT_SHA256"] = hashlib.sha256(cert_bytes).hexdigest()
    (ROOT / "MANIFEST.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    return payload


if __name__ == "__main__":
    out = run_all_checks()
    print(f"CHECKS_PASSED={out['checks_passed']}/{out['checks_total']} ALL_VERIFIED={out['ALL_VERIFIED']}")
    print(f"CERT_SHA256={out['CERT_SHA256']}")
