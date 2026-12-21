#!/usr/bin/env python3
"""Deux tests exacts et indépendants du scindage en dimension d=2.

Usage : python3 dual.py > resultats.json
Aucune entrée, aucune dépendance externe. Indices à partir de zéro.
"""
from itertools import combinations_with_replacement, product
import json

MOD, N = 1024, 16
IND = range(N)
LEVELS = range(4)
WEIGHT = [MOD >> (4 + 2 * (u // 4)) for u in IND]
ORD = [MOD // q for q in WEIGHT]
PAIRS = list(combinations_with_replacement(IND, 2))
I2 = ((1, 0), (0, 1))
Z2 = ((0, -1), (1, -1))
J2 = ((0, 1), (-1, 0))
SPECIAL = {(1, 2): ((1, 0), (0, 0)),  # E11
           (1, 3): ((0, 1), (0, 0)),  # E12
           (2, 3): ((0, 0), (1, 0))}  # E21


def check(ok, *message):
    if not ok:
        raise ArithmeticError(*message)


def mat(f):
    return [[f(u, v) for v in IND] for u in IND]


def tr(a):
    return list(zip(*a))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def mul(a, b):
    cols = tr(b)
    return [[dot(row, col) for col in cols] for row in a]


def add(a, b, sign=1):
    return mat(lambda i, j: a[i][j] + sign * b[i][j])


def flat(a):
    return [c for row in a for c in row]


def zero_mod(a):
    return all(not (c % MOD) for c in flat(a))


def check_endo(a):
    check(all((a[i][j] * ORD[j]) % ORD[i] == 0 for i in IND for j in IND),
          "ordre cyclique non respecté")


def rank2(a):
    pivots = {}
    for row in a:
        x = sum((v & 1) << j for j, v in enumerate(row))
        while x:
            k = x.bit_length() - 1
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def sharp(m):
    (a, b), (c, d) = m
    return ((d, -b), (-c, a))


def make_t(special):
    # La coordonnée 4i+2p+h correspond à ζ^h dans la composante p au niveau i.
    z = mat(lambda u, v: Z2[u % 2][v % 2] if u // 2 == v // 2 else 0)

    def off(u, v):
        i, j = u // 4, v // 4
        if i == j or (u ^ v) & 1:
            return 0
        m = special.get((min(i, j), max(i, j)), I2)
        if i > j:
            m = sharp(m)
        return (1 << (3 + i - j)) * m[(u // 2) % 2][(v // 2) % 2]

    u = mat(off)
    t = add(z, u)
    check_endo(t)
    check(rank2(t) == rank2(add(ID, t, -1)) == N, "inversibilité modulo deux")
    check(zero_mod(add(mul(OMEGA, t), mul(tr(t), OMEGA), -1)), "adjonction")
    ot = mul(OMEGA, t)
    check(all(ot[i][i] % MOD == 0 for i in IND), "diagonale de ΩT")
    u2 = mul(u, u)
    check(all(x % ORD[i] == 0 for i, row in enumerate(mul(u2, u2)) for x in row),
          "U^4")
    power = t
    for _ in range(12):
        power = [[x % ORD[i] for x in row] for i, row in enumerate(mul(power, power))]
    check(all((power[i][j] - z[i][j]) % ORD[i] == 0 for i in IND for j in IND),
          "T^4096")
    return t


ID = mat(lambda i, j: int(i == j))
OMEGA = mat(lambda u, v: WEIGHT[u] * J2[(u // 2) % 2][(v // 2) % 2] * (-1)**(u % 2)
            if u // 4 == v // 4 and u % 2 == v % 2 else 0)
C0 = mat(lambda u, v: OMEGA[u][v] if u < v else 0)
D0 = mat(lambda u, v: int(u == v and (u // 2) % 2 == 0))


def defect(c, t):
    return add(mul(c, t), mul(tr(t), c), -1)


def forms_system(t):
    # C = C0 + Σ x_ab S_ab. Ligne 16u+v de A x = -défaut(C0).
    # Dériver chaque colonne à partir des entrées de T, puis la recalculer
    # par substitution intégrale de C0 + S_ab dans les deux produits.
    base = defect(C0, t)
    columns = []
    for a, b in PAIRS:
        scale = max(WEIGHT[a], WEIGHT[b])
        col = [scale * ((u == a) * t[b][v] - t[a][u] * (v == b)
                        + ((u == b) * t[a][v] - t[b][u] * (v == a)) * (a != b))
               for u in IND for v in IND]
        c = [row[:] for row in C0]
        c[a][b] += scale
        if a != b:
            c[b][a] += scale
        check(col == flat(add(defect(c, t), base, -1)), "colonne", a, b)
        columns.append(col)
    return tr(columns), [-x for x in flat(base)]


def verify_dual(a, b, y):
    check(len(a) == len(b) == len(y), "longueur du dual")
    lhs = [dot(y, col) % MOD for col in tr(a)]
    rhs = dot(y, b) % MOD
    check(not any(lhs) and rhs == 512, "mauvais certificat", lhs, rhs)
    return {"lignes_et_poids": [[i, c] for i, c in enumerate(y) if c],
            "colonnes_nulles": len(lhs), "second_membre": rhs}


def hand_dual():
    # φ(B) = B01 + B10 + B11. Trois blocs de taille 2 × 2.
    y = [0] * (N * N)
    for u, v, coeff in ((0, 6, 2), (0, 14, 8), (6, 14, 16)):
        for h, k in ((0, 1), (1, 0), (1, 1)):
            y[N * (u + h) + v + k] = coeff
    return y


def endo_equations(d, t):
    # Lecture par lignes, d'abord DᵗΩ + ΩD, puis q_u(DT−TD)_uv.
    first = add(mul(tr(d), OMEGA), mul(OMEGA, d))
    comm = add(mul(d, t), mul(t, d), -1)
    return flat(first) + [WEIGHT[u] * v for u, row in enumerate(comm) for v in row]


def decode_endo(x):
    return mat(lambda i, j: max(1, ORD[i] // ORD[j]) * x[N * i + j])


def endo_system(t):
    columns = []
    for j in range(N * N):
        d = decode_endo([int(k == j) for k in range(N * N)])
        check_endo(d)
        columns.append(endo_equations(d, t))
    return tr(columns), flat(OMEGA) + [0] * (N * N)


def check_positive(d, t):
    check_endo(d)
    check(zero_mod(add(add(mul(tr(d), OMEGA), mul(OMEGA, d)), OMEGA, -1)),
          "D + D*")
    check(all(x % ORD[u] == 0 for u, row in enumerate(add(mul(d, t), mul(t, d), -1))
              for x in row), "DT - TD")
    c = mul(tr(d), OMEGA)
    check(zero_mod(add(add(c, tr(c), -1), OMEGA, -1)), "C − Cᵗ")
    check(zero_mod(defect(c, t)), "CT − TᵗC")


def solve(a, b):
    """Élimination sur Z/2^10. Retourne (solution, None) ou (None, dual).

    Le pivot de plus faible valuation divise toutes les entrées restantes.
    On ne divise dans l'anneau que par une unité. Chaque ligne garde sa
    combinaison des lignes initiales. Aucun pivot de colonne n'est réutilisé.
    """
    m, n = len(a), len(a[0])
    rows = [{j: x % MOD for j, x in enumerate(r) if x % MOD} for r in a]
    comb = [{i: 1} for i in range(m)]
    rhs = [x % MOD for x in b]
    pivots = []

    def reduce_row(dst, src, f):
        for j, v in src.items():
            w = (dst.get(j, 0) - f * v) % MOD
            if w:
                dst[j] = w
            else:
                dst.pop(j, None)

    def impossible(i):
        # Si ν₂(second membre) < ν₂(pivot), cette multiplication donne 0=512.
        f = (MOD // 2) // (rhs[i] & -rhs[i])
        return None, [f * comb[i].get(k, 0) % MOD for k in range(m)]

    for k in range(m):
        candidate = min(((x & -x, i, j) for i in range(k, m)
                         for j, x in rows[i].items()), default=None)
        if candidate is None:
            for i in range(k, m):
                if rhs[i]:
                    return impossible(i)
            break
        d, i, j = candidate
        for array in rows, comb, rhs:
            array[k], array[i] = array[i], array[k]
        inv = pow(rows[k][j] // d, -1, MOD)
        for mapping in rows[k], comb[k]:
            for h in mapping:
                mapping[h] = mapping[h] * inv % MOD
        rhs[k] = rhs[k] * inv % MOD
        check(rows[k][j] == d, "normalisation du pivot")
        if rhs[k] % d:
            return impossible(k)
        pivots.append((j, d))
        for i in range(k + 1, m):
            if j in rows[i]:
                f = rows[i][j] // d
                reduce_row(rows[i], rows[k], f)
                reduce_row(comb[i], comb[k], f)
                rhs[i] = (rhs[i] - f * rhs[k]) % MOD
    x = [0] * n
    for k in reversed(range(len(pivots))):
        j, d = pivots[k]
        w = (rhs[k] - sum(x[h] * v for h, v in rows[k].items())) % MOD
        check(not w % d, "substitution arrière")
        x[j] = w // d
    check(all((dot(row, x) - y) % MOD == 0 for row, y in zip(a, b)),
          "solution invalide")
    return x, None


def main():
    report = {}
    check(len(PAIRS) == 136 and mul(tr(D0), OMEGA) == C0, "initialisation")
    for name, special in (("obstruction", SPECIAL), ("identites", {})):
        t = make_t(special)
        a, b = forms_system(t)
        e, r = endo_system(t)
        check((len(a), len(a[0]), len(e), len(e[0])) == (256, 136, 512, 256),
              "dimensions")
        x, y = solve(a, b)
        z, w = solve(e, r)
        if special:
            check(x is None and z is None, "contre-exemple")
            report[name] = {"C_manuel": verify_dual(a, b, hand_dual()),
                            "C_elimination": verify_dual(a, b, y),
                            "D_elimination": verify_dual(e, r, w)}
        else:
            check(y is None and w is None and not any(x), "échec témoin positif")
            check_positive(decode_endo(z), t)
            check_positive(D0, t)
            check(not any(b), "la solution triangulaire devrait être exacte")
            report[name] = {"x_nuls": len(x),
                            "D0_diagonale": [D0[i][i] for i in IND],
                            "C0_non_nuls": [[i, j, C0[i][j]] for i in IND for j in IND
                                            if C0[i][j]]}
    # Recherche d'un cas limite en retirant successivement les arêtes spéciales.
    variants = []
    for mask in product((0, 1), repeat=3):
        choice = {ij: SPECIAL[ij] for bit, ij in zip(mask, SPECIAL) if bit}
        t = make_t(choice)
        a, b = forms_system(t)
        x, y = solve(a, b)
        if x is None:
            verify_dual(a, b, y)
        else:
            check_positive(D0, t)
        variants.append({"M12_M13_M23": "".join(map(str, mask)), "solution": x is not None})
    report["variantes"] = variants
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
