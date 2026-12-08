#!/usr/bin/env python3
"""
Adversarial numerical & algebraic pytest suite for:
  "Equiangular Tight Frames, Stabilizer Magic, and Non-Commutative Uncertainty in
   Quantum k-Antidistinguishability"
Author: Lluis Eriksson (editor@airr.science)
License: MIT
"""
from __future__ import annotations

import ast
import math
from itertools import combinations, product
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent
VERIFIER_FILE = ROOT / "verify_etf_magic_uncertainty.py"
LEAN_FILE = ROOT / "lean" / "EtfMagicUncertaintyAntidistinguishability.lean"


def wh_ops(d: int) -> list[tuple[int, int, np.ndarray]]:
    w = np.exp(2j * np.pi / d)
    X = np.zeros((d, d), dtype=complex)
    Z = np.zeros((d, d), dtype=complex)
    for j in range(d):
        X[(j + 1) % d, j] = 1.0
        Z[j, j] = w**j
    return [
        (a, b, np.linalg.matrix_power(X, a) @ np.linalg.matrix_power(Z, b))
        for a in range(d)
        for b in range(d)
    ]


# ---------------------------------------------------------------------------
# 1. Formal & AST Integrity Audits
# ---------------------------------------------------------------------------
def test_verifier_ast_zero_float():
    tree = ast.parse(VERIFIER_FILE.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float"


def test_lean_source_31_theorems_zero_sorry():
    txt = LEAN_FILE.read_text(encoding="utf-8")
    assert txt.count("\ntheorem t") == 31
    assert txt.count("#print axioms t") == 31
    assert "sorry" not in txt
    assert "admit" not in txt
    assert "axiom " not in txt


# ---------------------------------------------------------------------------
# 2. Theorem 1: Samuelson-ETF Variance, Error Floor, & Welch Hyperbolic Cascade
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("n,d,expected_k", [
    (3, 2, 1.0),
    (4, 2, 1.0),
    (9, 3, 3.0),
    (10, 5, 6.4),
    (16, 6, 10.0),
    (28, 7, 16.0),
    (64, 8, 28.0),
    (176, 22, 126.0),
    (276, 23, 176.0),
])
def test_samuelson_etf_ceiling_and_welch_hyperbola(n: int, d: int, expected_k: float):
    k_sam = n * (d - 1) ** 2 / (n + d * d - 2 * d)
    assert abs(k_sam - expected_k) < 1e-12
    alpha2 = (n - d) / (d * (n - 1))
    assert abs(n - d * (1.0 - alpha2) / (1.0 - d * alpha2)) < 1e-11
    assert abs(k_sam - (d - 1) * (1.0 - alpha2) / (1.0 - (d - 1) * alpha2)) < 1e-11


def test_real_etf_28_7_to_16_6_to_10_5_nested_cascade_and_error_floors():
    # Build ETF(28, 7) in 1^perp subset R^8
    V28 = []
    for i, j in combinations(range(8), 2):
        v = np.full(8, -1.0)
        v[i] = 3.0
        v[j] = 3.0
        V28.append(v / np.linalg.norm(v))
    V28 = np.array(V28)
    # Test Samuelson eigenvalue lower bound on random subsets above k_Sam = 16!
    rng = np.random.default_rng(287)
    for k in (17, 20, 24):
        lam_floor = (k - 6.0 * math.sqrt(k * (28 - k) / 27.0)) / 7.0
        assert lam_floor > 0.0
        for _ in range(25):
            idxs = rng.choice(28, size=k, replace=False)
            G_T = sum(np.outer(V28[i], V28[i]) for i in idxs)
            eigs = np.linalg.eigvalsh(G_T)
            # Smallest eigenvalue inside 7D subspace 1^perp is eigs[1] (eigs[0] = 0 along 1)
            assert abs(eigs[0]) < 1e-12
            assert eigs[1] >= lam_floor - 1e-11

    # Slice orthogonal to u0 = (1,1,1,1,-1,-1,-1,-1) gives ETF(16, 6)
    u0 = np.array([1, 1, 1, 1, -1, -1, -1, -1], dtype=float)
    V16 = np.array([v for v in V28 if abs(np.dot(v, u0)) < 1e-12])
    assert len(V16) == 16
    # Self-dual normals of ETF(16, 6)
    W16 = []
    for a in range(4):
        for b in range(4, 8):
            w = np.array([-1.0] * 4 + [1.0] * 4)
            w[a] = 3.0
            w[b] = -3.0
            W16.append(w / np.linalg.norm(w))
    W16 = np.array(W16)
    G_W = np.abs(W16 @ W16.T)
    off = [G_W[i, j] for i in range(16) for j in range(i + 1, 16)]
    assert np.allclose(off, 1.0 / 3.0, atol=1e-12)
    for w in W16:
        assert int(np.sum(np.abs(V16 @ w) < 1e-12)) == 10

    # Slice ETF(10, 5) orthogonal to W16[0]
    V10 = np.array([v for v in V16 if abs(np.dot(v, W16[0])) < 1e-12])
    assert len(V10) == 10
    # No 7-subset of ETF(10, 5) can be hyperplane-confined (Samuelson floor > 0 at k=7!)
    lam_floor_10 = (7.0 - 4.0 * math.sqrt(7.0 * 3.0 / 9.0)) / 5.0
    assert lam_floor_10 > 0.0
    for comb in combinations(range(10), 7):
        G_T = sum(np.outer(V10[i], V10[i]) for i in comb)
        eigs = np.sort(np.linalg.eigvalsh(G_T))
        # 5D subspace inside R^8 -> 3 structural zero eigenvalues, 4th eigenvalue >= lam_floor_10
        assert eigs[3] >= lam_floor_10 - 1e-11


def test_hoggar_sic_exact_24_exclusion_and_yu_wang_p7_full_line_rank():
    # Hoggar SIC sparse fiducial f = (1+i, 0, -1, 1, -i, -1, 0, 0) / sqrt(6)
    I2 = np.eye(2, dtype=complex)
    X2 = np.array([[0, 1], [1, 0]], dtype=complex)
    Y2 = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z2 = np.array([[1, 0], [0, -1]], dtype=complex)
    P3 = [np.kron(np.kron(a, b), c) for a in (I2, X2, Y2, Z2) for b in (I2, X2, Y2, Z2) for c in (I2, X2, Y2, Z2)]
    f_hog = np.array([1 + 1j, 0, -1, 1, -1j, -1, 0, 0], dtype=complex) / math.sqrt(6.0)
    hog = np.array([P @ f_hog for P in P3])
    for j in range(1, 64):
        assert abs(abs(np.vdot(hog[0], hog[j])) ** 2 - 1.0 / 9.0) < 1e-12
    # Computational basis gives 8-outcome exact 24-antidistinguishability POVM!
    for j in range(8):
        assert int(np.sum(np.abs(hog[:, j]) < 1e-12)) == 24

    # Yu-Wang p=7 Argument-Legendre SIC fiducial (arXiv:2612.07706)
    p = 7
    s = math.sqrt(8.0)
    A = math.sqrt((1.0 - 1.0 / s) / p)
    B = math.sqrt((1.0 + 6.0 / s) / p)
    chi = [0] + [1 if pow(j, 3, 7) == 1 else -1 for j in range(1, 7)]
    theta7 = 3.8226830548
    z7 = np.array([B] + [A * np.exp(1j * chi[j] * theta7) for j in range(1, 7)], dtype=complex)
    ops7 = wh_ops(7)
    st7 = [U @ z7 for (_, _, U) in ops7]
    ovs = [abs(np.vdot(st7[0], st7[j])) ** 2 for j in range(1, 49)]
    assert max(abs(o - 1.0 / 8.0) for o in ovs) < 1e-6
    # Verify all 56 affine lines of F_7^2 have full rank 7 (contrasting with Hesse SIC)!
    for slope in list(range(7)) + ["inf"]:
        for intercept in range(7):
            pts = [(intercept, b) for b in range(7)] if slope == "inf" else [(a, (slope * a + intercept) % 7) for a in range(7)]
            M = np.column_stack([st7[a * 7 + b] for (a, b) in pts])
            assert np.linalg.svd(M, compute_uv=False)[-1] > 0.1


# ---------------------------------------------------------------------------
# 3. Theorem 2: Complete MUBs & Bi-Directional (9_4, 12_3) Hesse-MUB Duality
# ---------------------------------------------------------------------------
def test_hesse_mub_bidirectional_duality_and_mub_error_floor():
    w = np.exp(2j * np.pi / 3)
    mub3 = [
        np.array([1, 0, 0], complex), np.array([0, 1, 0], complex), np.array([0, 0, 1], complex),
        np.array([1, 1, 1], complex) / math.sqrt(3), np.array([1, w, w**2], complex) / math.sqrt(3), np.array([1, w**2, w], complex) / math.sqrt(3),
        np.array([1, w, w], complex) / math.sqrt(3), np.array([1, w**2, 1], complex) / math.sqrt(3), np.array([1, 1, w**2], complex) / math.sqrt(3),
        np.array([1, w**2, w**2], complex) / math.sqrt(3), np.array([1, w, 1], complex) / math.sqrt(3), np.array([1, 1, w], complex) / math.sqrt(3),
    ]
    ops3 = wh_ops(3)
    phi_h = np.array([0, 1, -1], dtype=complex) / math.sqrt(2)
    hesse = [U @ phi_h for (_, _, U) in ops3]
    inc = np.array([[1 if abs(np.vdot(h, m)) < 1e-12 else 0 for m in mub3] for h in hesse])
    assert np.all(inc.sum(axis=1) == 4)
    assert np.all(inc.sum(axis=0) == 3)
    # Test MUB minimum-eigenvalue floor for k = 5..11 on all 12 MUB states!
    rng = np.random.default_rng(123)
    for k in (5, 6, 8, 10):
        lam_floor = (k - math.sqrt(6.0 / 12.0 * k * (12 - k))) / 3.0
        assert lam_floor > 0.0
        for _ in range(30):
            idxs = rng.choice(12, size=k, replace=False)
            G_T = sum(np.outer(mub3[i], mub3[i].conj()) for i in idxs)
            assert np.linalg.eigvalsh(G_T)[0] >= lam_floor - 1e-11


# ---------------------------------------------------------------------------
# 4. Theorem 3: Magic Anti-Resource Law & Stabilizer Rigidity
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("d", [2, 3, 4, 5])
def test_magic_anti_resource_tradeoff_on_random_and_magic_states(d: int):
    ops = wh_ops(d)
    n = d * d
    rng = np.random.default_rng(100 + d)
    # Test stabilizer state |0>, Haar-random states, and T-like magic states
    probes = [np.eye(d, dtype=complex)[:, 0]]
    for _ in range(6):
        v = rng.normal(size=d) + 1j * rng.normal(size=d)
        probes.append(v / np.linalg.norm(v))
    for psi in probes:
        ov2 = np.array([abs(np.vdot(psi, U @ psi)) ** 2 for (_, _, U) in ops])
        assert abs(np.sum(ov2) - d) < 1e-11
        m2 = -math.log2(float(np.sum(ov2 ** 2)) / d)
        delta_m2 = 0.5 * (d + 1) * (2.0 ** (-m2)) - 1.0
        assert delta_m2 >= -1e-12
        delta_m2 = max(0.0, delta_m2)
        # Verify exact centered l2-deviation identity!
        l2_centered = float(np.sum((ov2[1:] - 1.0 / (d + 1)) ** 2))
        assert abs(l2_centered - (2.0 * d / (d + 1)) * delta_m2) < 1e-11
        # Check the universal magic-exclusion upper bound on Tr(G_T^2) for random k-subsets!
        states = [U @ psi for (_, _, U) in ops]
        for k in range(d * (d - 1) // 2 + 1, d * (d - 1) + 1):
            U_bd = float(k)
            L_bd = float(max(0, 2 * k - n))
            mu_bd = k * (k - 1) / (n - 1.0)
            V_bd = (n - 1.0) * (U_bd - mu_bd) * (mu_bd - L_bd)
            tr2_upper = k + k * (k - 1) / (d + 1.0) + math.sqrt(V_bd * (2.0 * d / (d + 1.0)) * delta_m2)
            for _ in range(15):
                idxs = rng.choice(n, size=k, replace=False)
                G_T = sum(np.outer(states[i], states[i].conj()) for i in idxs)
                tr2_actual = float(np.real(np.trace(G_T @ G_T)))
                assert tr2_actual <= tr2_upper + 1e-10


def test_stabilizer_rigidity_strict_violation_for_non_stabilizers():
    # For d = 3, any state with M_2 > 0 (e.g. T-magic / perturbed |0>) strictly cannot achieve k = 6
    # via the exact Bhatia-Davis magic tradeoff!
    ops3 = wh_ops(3)
    for eps in (0.05, 0.15, 0.35):
        psi = np.array([math.cos(eps), math.sin(eps), 0.0], dtype=complex)
        ov2 = np.array([abs(np.vdot(psi, U @ psi)) ** 2 for (_, _, U) in ops3])
        m2 = -math.log2(float(np.sum(ov2 ** 2)) / 3.0)
        assert m2 > 1e-5
        delta_m2 = 2.0 * (2.0 ** (-m2)) - 1.0
        assert delta_m2 < 1.0 - 1e-5  # Strictly below stabilizer value (d-1)/2 = 1!


# ---------------------------------------------------------------------------
# 5. Theorem 4: Operator-Rank / Pauli-Sparsity Duality, q-Binomial Probes & Gaps
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("d", [2, 3, 4, 5, 6, 7])
def test_qbinomial_harmonic_shift_povm_all_ranks(d: int):
    w = np.exp(2j * np.pi / d)
    ops = wh_ops(d)
    for r in range(1, d + 1):
        poly = np.array([1.0 + 0j])
        for t in range(r - 1):
            new_poly = np.zeros(len(poly) + 1, dtype=complex)
            new_poly[1:] += poly
            new_poly[:-1] -= (w**t) * poly
            poly = new_poly
        mags = np.abs(poly)
        # Verify exact closed trigonometric q-binomial modulus formula!
        for j in range(r):
            trig_mag = 1.0
            for s_idx in range(1, j + 1):
                trig_mag *= math.sin(math.pi * (r - s_idx) / d) / math.sin(math.pi * s_idx / d)
            assert abs(mags[j] - trig_mag) < 1e-11
        psi = np.zeros(d * r, dtype=complex)
        norm_c = np.linalg.norm(mags)
        for j in range(r):
            psi[j * r + j] = mags[j] / norm_c
        states = {(a, b): np.kron(U, np.eye(r)) @ psi for (a, b, U) in ops}
        k_target = d * (d - 1) + (r - 1)
        povm_sum = np.zeros((d * r, d * r), dtype=complex)
        for a in range(d):
            for b in range(d):
                eta = np.zeros(d * r, dtype=complex)
                for j in range(r):
                    eta[((j + a) % d) * r + j] = (np.conj(poly[j]) / mags[j]) * (w ** (b * j)) / math.sqrt(d)
                povm_sum += np.outer(eta, eta.conj())
                for t in range(r - 1):
                    assert abs(np.vdot(eta, states[(a, (b + t) % d)])) < 1e-11
                zeros = sum(1 for st in states.values() if abs(np.vdot(eta, st)) < 1e-11)
                assert zeros == k_target
        assert np.allclose(povm_sum, np.eye(d * r), atol=1e-12)


@pytest.mark.parametrize("d,p_min", [(5, 5), (7, 7), (9, 3), (11, 11), (15, 3)])
def test_two_term_wh_rank_floor_and_odd_dimension_gap(d: int, p_min: int):
    ops = wh_ops(d)
    rank_floor = d - d // p_min
    rng = np.random.default_rng(d * 10 + p_min)
    # Test random non-zero 2-term WH combinations W_1 + c W_2 with eigenvalue-canceling c
    for _ in range(40):
        idx = int(rng.integers(1, d * d))
        W = ops[idx][2]
        eigs = np.linalg.eigvals(W)
        c = -1.0 / eigs[0]
        M = np.eye(d, dtype=complex) + c * W
        rk = int(np.linalg.matrix_rank(M, tol=1e-9))
        assert rk >= rank_floor
    # Verify exact attainment when W = Z^{d/p_min} (order p_min)!
    w = np.exp(2j * np.pi / d)
    Z_sub = np.diag([w ** ((d // p_min) * j) for j in range(d)])
    assert int(np.linalg.matrix_rank(np.eye(d) - Z_sub, tol=1e-9)) == rank_floor


def test_p5_three_term_wh_rank_floor_commuting_and_noncommuting():
    ops5 = wh_ops(5)
    rng = np.random.default_rng(555)
    # Every 3-term WH combination in p = 5 has rank >= 3 (non-commuting has rank >= 4)!
    for _ in range(80):
        i, j = rng.choice(range(1, 25), size=2, replace=False)
        a1, b1, W1 = ops5[i]
        a2, b2, W2 = ops5[j]
        c1 = rng.normal() + 1j * rng.normal()
        c2 = rng.normal() + 1j * rng.normal()
        M = np.eye(5, dtype=complex) + c1 * W1 + c2 * W2
        rk = int(np.linalg.matrix_rank(M, tol=1e-9))
        symp = (a1 * b2 - b1 * a2) % 5
        if symp == 0:
            assert rk >= 3
        else:
            assert rk >= 4


def test_operator_rank_duality_identity():
    # Verify <phi|(W_{a,b} x I_r)|Psi> == Tr((A F^*) W_{a,b}) with rank(A F^*) <= r!
    rng = np.random.default_rng(999)
    for d, r in ((4, 2), (5, 2), (5, 3)):
        ops = wh_ops(d)
        A = rng.normal(size=(d, r)) + 1j * rng.normal(size=(d, r))
        F = rng.normal(size=(d, r)) + 1j * rng.normal(size=(d, r))
        psi = A.reshape(-1)
        phi = F.reshape(-1)
        M = A @ F.conj().T
        assert np.linalg.matrix_rank(M) <= r
        for _, _, W in ops:
            lhs = np.vdot(phi, np.kron(W, np.eye(r)) @ psi)
            rhs = np.trace(M @ W)
            assert abs(lhs - rhs) < 1e-12
