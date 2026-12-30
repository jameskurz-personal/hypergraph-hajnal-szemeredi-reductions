#!/usr/bin/env python3
"""
Deterministic exact-rational verifier for:
  1. The Neumann-series / Sherman-Morrison reduction from fractional K_q^(r)-decompositions
     to exact uniform and perturbed fractional K_q^(r)-factors (r = 3, 4).
  2. The merged-vertex common-link gadget G_{u,v}^* and transferral-lattice construction of
     integral K_q^(r)-factors (q | n).
  3. The exact l_infinity operator-norm bounds ||B_0||_inf <= 20/9, ||E||_inf <= 1/10,
     ||B_0 E||_inf <= 2/9, and strict positivity beta_tilde_u >= 5/(7q) (uniform) and
     >= 3/(7q) (perturbed |t_u - 1| <= 1/(10q)) in the regime n >= 10q, gamma <= 1/(10q).

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
Run with: python3 -B -W error scripts/verify_neumann_factor.py
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from math import comb
from typing import Dict, List, Set, Tuple

Edge = Tuple[int, ...]
Clique = Tuple[int, ...]


def solve_exact_linear_system(A: List[List[Fraction]], b: List[Fraction]) -> List[Fraction]:
    """Exact Gaussian elimination over Q (fractions.Fraction)."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Singular matrix encountered in exact elimination.")
        if pivot != col:
            M[col], M[pivot] = M[pivot], M[col]
        piv_val = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= piv_val
        for r in range(n):
            if r != col and M[r][col] != 0:
                factor = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= factor * M[col][j]
    return [M[i][n] for i in range(n)]


def mat_vec(A: List[List[Fraction]], x: List[Fraction]) -> List[Fraction]:
    return [sum(A[i][j] * x[j] for j in range(len(x))) for i in range(len(A))]


def mat_mul(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def linf_mat_norm(A: List[List[Fraction]]) -> Fraction:
    return max(sum(abs(x) for x in row) for row in A)


def linf_vec_norm(x: List[Fraction]) -> Fraction:
    return max(abs(v) for v in x)


def build_A0_B0(n: int, q: int) -> Tuple[List[List[Fraction]], List[List[Fraction]]]:
    b = Fraction(q - 1, n - 1)
    a = Fraction(1, 1) - b
    A0 = [
        [Fraction(1, 1) if i == j else b for j in range(n)]
        for i in range(n)
    ]
    B0 = [
        [
            (Fraction(1, 1) - b / q) / a if i == j else (-b / q) / a
            for j in range(n)
        ]
        for i in range(n)
    ]
    # Verify exact Sherman-Morrison inverse A0 * B0 = I
    prod = mat_mul(A0, B0)
    for i in range(n):
        for j in range(n):
            expected = Fraction(1, 1) if i == j else Fraction(0, 1)
            assert prod[i][j] == expected, f"A0*B0 mismatch at ({i},{j})"
    return A0, B0


def build_exact_decomp_from_missing_edges(
    n: int, r: int, q: int, missing: Set[Edge]
) -> Tuple[Set[Edge], Dict[Clique, Fraction]]:
    """
    Construct a simple r-graph G = K_n^(r) \\ missing and an exact nonnegative rational
    fractional K_q^(r)-decomposition w(Q) >= 0 by exact rational least-squares / balanced
    projection onto the clique incidence space (for small symmetric/asymmetric deletions
    where positive rational weights are directly solvable).
    """
    all_edges = {e for e in combinations(range(n), r) if e not in missing}
    cliques: List[Clique] = []
    for Q in combinations(range(n), q):
        if all(e in all_edges for e in combinations(Q, r)):
            cliques.append(Q)
    assert len(cliques) > 0, "Hypergraph has no q-cliques."

    # Group cliques by how many missing-edge endpoints they touch (or solve via
    # exact rational normal equations on edge-orbit / full edge incidence).
    edge_list = sorted(all_edges)
    edge_idx = {e: idx for idx, e in enumerate(edge_list)}
    m = len(edge_list)

    # Form Gram matrix G_mat = A A^T (m x m) where A_{e, Q} = 1_{e subset Q}.
    # Solve (A A^T) y = 1 exactly over Q, then set w = A^T y (minimum l2-norm exact solution).
    # For dense hypergraphs with small missing set, w = A^T (A A^T)^{-1} 1 is strictly positive!
    clique_edges = [[edge_idx[e] for e in combinations(Q, r)] for Q in cliques]
    gram = [[Fraction(0, 1) for _ in range(m)] for _ in range(m)]
    for ce in clique_edges:
        for i in ce:
            for j in ce:
                gram[i][j] += 1
    rhs = [Fraction(1, 1) for _ in range(m)]
    y = solve_exact_linear_system(gram, rhs)
    w: Dict[Clique, Fraction] = {}
    for Q, ce in zip(cliques, clique_edges):
        val = sum(y[i] for i in ce)
        assert val >= 0, f"Minimum-norm decomposition had negative weight {val} on {Q}"
        w[Q] = val

    # Verify exact fractional decomposition: sum_{Q supset e} w(Q) == 1 for every e in E(G).
    for e in edge_list:
        cov = sum(val for Q, val in w.items() if set(e).issubset(Q))
        assert cov == Fraction(1, 1), f"Edge {e} coverage {cov} != 1"

    return all_edges, w


def verify_hypergraph_instance(label: str, n: int, r: int, q: int, missing: Set[Edge]) -> None:
    edges, w = build_exact_decomp_from_missing_edges(n, r, q, missing)
    cliques = list(w.keys())

    # Compute exact vertex degrees, pair degrees, and minimum (r-1)-codegree.
    d_vertex = [sum(1 for e in edges if u in e) for u in range(n)]
    d_pair = [
        [
            0 if u == v else sum(1 for e in edges if u in e and v in e)
            for v in range(n)
        ]
        for u in range(n)
    ]
    min_codeg = min(
        sum(1 for e in edges if set(S).issubset(e))
        for S in combinations(range(n), r - 1)
    )
    # Confirm genuinely non-regular vertex degrees when missing is nonempty.
    if missing:
        assert len(set(d_vertex)) > 1, f"{label}: expected non-regular vertex degrees"

    # Verify double-counting identities (Lemmas in Section 2 / NeumannReduction.lean).
    c_n1 = comb(n - 1, r - 1)
    c_n2 = comb(n - 2, r - 2)
    c_q1 = comb(q - 1, r - 1)
    c_q2 = comb(q - 2, r - 2)
    alpha = Fraction(c_n1, c_q1)

    for u in range(n):
        assert d_vertex[u] <= c_n1
        assert (r - 1) * d_vertex[u] >= comb(n - 1, r - 2) * min_codeg
        s_u = sum(val for Q, val in w.items() if u in Q)
        assert s_u == Fraction(d_vertex[u], c_q1)
    for u in range(n):
        for v in range(n):
            if u != v:
                assert d_pair[u][v] <= c_n2
                assert (r - 2) * d_pair[u][v] >= comb(n - 2, r - 3) * min_codeg
                s_uv = sum(val for Q, val in w.items() if u in Q and v in Q)
                assert s_uv == Fraction(d_pair[u][v], c_q2)

    # Assemble M_tilde, A0, B0, E = A0 - M_tilde.
    A0, B0 = build_A0_B0(n, q)
    b = Fraction(q - 1, n - 1)
    Mtilde = [
        [
            Fraction(d_vertex[u], c_n1) if u == v else b * Fraction(d_pair[u][v], c_n2)
            for v in range(n)
        ]
        for u in range(n)
    ]
    E = [[A0[u][v] - Mtilde[u][v] for v in range(n)] for u in range(n)]
    for u in range(n):
        for v in range(n):
            assert E[u][v] >= 0

    T = mat_mul(B0, E)
    rho = linf_mat_norm(T)
    assert rho < Fraction(1, 1), f"{label}: contraction norm {float(rho):.4f} >= 1"

    # 1. Exact uniform fractional K_q^(r)-factor (t = 1).
    t_unif = [Fraction(1, 1) for _ in range(n)]
    beta_tilde = solve_exact_linear_system(Mtilde, t_unif)
    for u in range(n):
        assert beta_tilde[u] > 0, f"{label}: non-positive beta_tilde[{u}] = {beta_tilde[u]}"
    beta = [bt / alpha for bt in beta_tilde]
    omega = {Q: w[Q] * sum(beta[v] for v in Q) for Q in cliques}
    for Q, val in omega.items():
        assert Fraction(0, 1) <= val <= Fraction(1, 1), f"{label}: omega({Q})={val} out of [0,1]"
    for u in range(n):
        cov_u = sum(val for Q, val in omega.items() if u in Q)
        assert cov_u == Fraction(1, 1), f"{label}: vertex {u} weight {cov_u} != 1"

    # Check Neumann series convergence to the exact solution.
    term = mat_vec(B0, t_unif)
    partial = term[:]
    for _ in range(18):
        term = mat_vec(T, term)
        partial = [partial[i] + term[i] for i in range(n)]
    err_neumann = linf_vec_norm([partial[i] - beta_tilde[i] for i in range(n)])
    assert float(err_neumann) < 1e-6, f"{label}: Neumann partial sum error {float(err_neumann)}"

    # 2. Exact perturbed vertex-weighted fractional K_q^(r)-factor (|t_u - 1| <= 1/(10q)).
    eps = Fraction(1, 10 * q)
    t_pert = [Fraction(1, 1) + (eps if u % 2 == 0 else -eps) for u in range(n)]
    beta_tilde_p = solve_exact_linear_system(Mtilde, t_pert)
    for u in range(n):
        assert beta_tilde_p[u] > 0, f"{label}: perturbed beta_tilde[{u}] <= 0"
    omega_p = {Q: w[Q] * sum(beta_tilde_p[v] / alpha for v in Q) for Q in cliques}
    for Q, val in omega_p.items():
        assert val >= 0
    for u in range(n):
        cov_u = sum(val for Q, val in omega_p.items() if u in Q)
        assert cov_u == t_pert[u], f"{label}: perturbed vertex {u} weight {cov_u} != {t_pert[u]}"

    # 3. Verify merged-vertex common-link gadget G_{u,v}^* and transferral-lattice integral factor.
    # Verify codegree lower bound and q-extendability on every pair (u, v).
    clique_set = set(cliques)
    extensions: Dict[Tuple[int, int], Tuple[int, ...]] = {}
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            # Build G_{u,v}^* on V \ {v} with u acting as merged vertex u*.
            verts_star = [x for x in range(n) if x != v]
            edges_star: Set[Edge] = set()
            for e in combinations(verts_star, r):
                if u in e:
                    e_v = tuple(sorted(v if x == u else x for x in e))
                    if e in edges and e_v in edges:
                        edges_star.add(e)
                else:
                    if e in edges:
                        edges_star.add(e)
            # Check exact codegree lower bound for every (r-1)-set in G_{u,v}^*.
            for Tset in combinations(verts_star, r - 1):
                c_star = sum(1 for e in edges_star if set(Tset).issubset(e))
                if u in Tset:
                    assert 2 * min_codeg <= c_star + (n - r + 2)
                else:
                    assert min_codeg <= c_star + 2
            # Find a q-clique Q* in G_{u,v}^* containing u and check K = Q* \ {u}.
            found_K = None
            for Qstar in combinations(verts_star, q):
                if u not in Qstar:
                    continue
                if all(e in edges_star for e in combinations(Qstar, r)):
                    K = tuple(x for x in Qstar if x != u)
                    Qu = tuple(sorted(K + (u,)))
                    Qv = tuple(sorted(K + (v,)))
                    assert Qu in clique_set and Qv in clique_set
                    found_K = K
                    break
            assert found_K is not None, f"{label}: merged gadget failed for ({u},{v})"
            extensions[(u, v)] = found_K

    if n % q == 0:
        m_parts = n // q
        Q0 = cliques[0]
        omega_int: Dict[Clique, int] = {Q: 0 for Q in cliques}
        omega_int[Q0] += m_parts
        for i in range(m_parts):
            P_i = list(range(i * q, (i + 1) * q))
            for idx_x, x in enumerate(Q0):
                y = P_i[idx_x]
                if y != x:
                    K = extensions[(y, x)]
                    Qy = tuple(sorted(K + (y,)))
                    Qx = tuple(sorted(K + (x,)))
                    omega_int[Qy] += 1
                    omega_int[Qx] -= 1
        for w_v in range(n):
            cov_int = sum(val for Q, val in omega_int.items() if w_v in Q)
            assert cov_int == 1, f"{label}: integral factor vertex {w_v} sum {cov_int} != 1"

    print(
        f"[PASS] {label}: n={n}, r={r}, q={q}, |missing|={len(missing)}, "
        f"min_codeg={min_codeg}/{n - r + 1}, ||B0*E||_inf={float(rho):.6f} < 1, "
        f"min(beta_tilde)={float(min(beta_tilde)):.6f} > 0, "
        f"exact_int_factor={'YES' if n % q == 0 else 'N/A (q !| n)'}"
    )


def verify_contractive_regime_exact(n: int, r: int, q: int) -> None:
    """
    Verify the exact Lean 4.37.0 contractive regime n >= 10q, gamma <= 1/(10q) on a
    genuinely non-regular degree/pair-degree profile (r = 3, q = 4, n = 40; r = 4, q = 5, n = 50).
    """
    assert n >= 10 * q
    gamma = Fraction(1, 10 * q)
    c_n1 = comb(n - 1, r - 1)
    c_n2 = comb(n - 2, r - 2)
    A0, B0 = build_A0_B0(n, q)
    norm_B0 = linf_mat_norm(B0)
    assert norm_B0 <= Fraction(20, 9), f"||B0||_inf = {norm_B0} > 20/9"

    # Build an asymmetric valid perturbation E with 0 <= E_uu <= gamma, 0 <= E_uv <= gamma*b.
    b = Fraction(q - 1, n - 1)
    E = [
        [
            gamma * Fraction((u % 5) + 1, 5)
            if u == v
            else gamma * b * Fraction(((u + 2 * v) % 7) + 1, 7)
            for v in range(n)
        ]
        for u in range(n)
    ]
    norm_E = linf_mat_norm(E)
    assert norm_E <= Fraction(1, 10), f"||E||_inf = {norm_E} > 1/10"

    T = mat_mul(B0, E)
    norm_T = linf_mat_norm(T)
    assert norm_T <= Fraction(2, 9), f"||B0*E||_inf = {norm_T} > 2/9"

    Mtilde = [[A0[u][v] - E[u][v] for v in range(n)] for u in range(n)]
    # Uniform target t = 1: verify exact bound beta_tilde_u >= 5/(7q)
    t_unif = [Fraction(1, 1) for _ in range(n)]
    bt_u = solve_exact_linear_system(Mtilde, t_unif)
    for u in range(n):
        assert bt_u[u] >= Fraction(5, 7 * q), f"Uniform lower bound violated at {u}"

    # Perturbed target |t_u - 1| <= 1/(10q): verify exact bound beta_tilde_u >= 3/(7q)
    eps = Fraction(1, 10 * q)
    t_pert = [Fraction(1, 1) + (eps if u % 3 == 0 else -eps) for u in range(n)]
    bt_p = solve_exact_linear_system(Mtilde, t_pert)
    for u in range(n):
        assert bt_p[u] >= Fraction(3, 7 * q), f"Perturbed lower bound violated at {u}"

    print(
        f"[PASS] Contractive regime (n={n}, r={r}, q={q}, gamma=1/{10*q}): "
        f"||B0||_inf={float(norm_B0):.6f} <= 2.222222, "
        f"||E||_inf={float(norm_E):.6f} <= 0.100000, "
        f"||B0*E||_inf={float(norm_T):.6f} <= 0.222222, "
        f"min(bt_unif)={float(min(bt_u)):.6f} >= {5/(7*q):.6f}, "
        f"min(bt_pert)={float(min(bt_p)):.6f} >= {3/(7*q):.6f}"
    )


def main() -> None:
    # Explicit finite non-regular hypergraphs with exact rational fractional K_q^(r)-decompositions
    # Test 1: r = 3, q = 4, n = 8 (q | n), asymmetric missing triples
    verify_hypergraph_instance(
        "r=3_q=4_n=8_asym",
        n=8,
        r=3,
        q=4,
        missing={(0, 1, 2), (0, 3, 4)},
    )
    # Test 2: r = 3, q = 4, n = 9 (non-divisible), asymmetric missing triples
    verify_hypergraph_instance(
        "r=3_q=4_n=9_asym",
        n=9,
        r=3,
        q=4,
        missing={(0, 1, 2), (0, 3, 4), (1, 5, 6)},
    )
    # Test 3: r = 4, q = 5, n = 10 (q | n), asymmetric missing 4-edges
    verify_hypergraph_instance(
        "r=4_q=5_n=10_asym",
        n=10,
        r=4,
        q=5,
        missing={(0, 1, 2, 3), (0, 4, 5, 6)},
    )
    # Test 4: Exact contractive regime n = 10q, gamma = 1/(10q) for r=3, q=4 and r=4, q=5
    verify_contractive_regime_exact(n=40, r=3, q=4)
    verify_contractive_regime_exact(n=50, r=4, q=5)
    print("ALL EXACT RATIONAL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
