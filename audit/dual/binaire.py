#!/usr/bin/env python3
"""Section 7, Lemma 12 : deux recherches exhaustives de contre-exemples."""
from collections import Counter
from itertools import combinations
import json


def solve2(eqs):
    """Résout (masque · x = bit) sur F₂ par élimination et vérifie le témoin."""
    rows = {}
    for u, t in eqs:
        while u:
            k = u.bit_length() - 1
            if k not in rows:
                rows[k] = (u, t)
                break
            v, s = rows[k]
            u, t = u ^ v, t ^ s
        if not u and t:
            raise ArithmeticError("pas de solution", eqs)
    x = 0
    for k in sorted(rows):
        u, t = rows[k]
        x |= (t ^ ((u & x).bit_count() & 1)) << k
    if any((u & x).bit_count() % 2 != t for u, t in eqs):
        raise ArithmeticError("solution incorrecte")
    return x


def supports2():
    # L ⊂ (F₂²)^4 a les six projections doubles surjectives ssi les
    # vecteurs non nuls de L^⊥ ont au moins trois blocs non nuls.
    good = {v for v in range(256) if sum(bool(v & (3 << k)) for k in range(0, 8, 2)) >= 3}

    def enum(rows=(), span=(0,), pivots=0):
        # Base réduite à pivots de poids croissants dans L^⊥.
        yield [(1 << j) | sum(1 << (u.bit_length() - 1) for u in rows if u & (1 << j))
               for j in range(8) if not pivots & (1 << j)]
        if len(rows) == 4:
            return
        for v in range(1 << pivots.bit_length(), 256):
            if v & pivots or v not in good:
                continue
            extra = tuple(v ^ u for u in span)
            if all(w in good for w in extra):
                yield from enum(rows + (v,), span + extra, pivots | (1 << (v.bit_length() - 1)))

    def tensor(u, v):
        return sum(1 << (4 * i + 2 * a + b) for i in range(4)
                   for a in range(2) for b in range(2)
                   if (u >> (2*i+a)) & (v >> (2*i+b)) & 1)

    counts, nonzero = Counter(), Counter()
    for basis in enum():
        counts[len(basis)] += 1
        # Quatre formes alternées en dimension deux = quatre bits.
        masks = {((u & (v >> 1)) ^ (v & (u >> 1))) & 0x55
                 for u, v in combinations(basis, 2)}
        for p in range(1, 16):
            c = sum(((p >> i) & 1) << (2*i) for i in range(4))
            if any((m & c).bit_count() % 2 for m in masks):
                continue
            nonzero[len(basis)] += 1
            # 16 coefficients b_i, insertion sur une base de L × L.
            eqs = [(6 << (4*i), (p >> i) & 1) for i in range(4)]
            eqs += [(tensor(u, v), 0) for u in basis for v in basis]
            solve2(eqs)
    return {"supports_par_dimension": dict(counts), "familles_c_non_nulles": dict(nonzero)}


def symplectic(n):
    # Toutes les matrices alternées S = JT, J échange les deux moitiés.
    # D est cherché directement comme solution d'un système linéaire.
    edges = list(combinations(range(n), 2))
    swap = lambda i: (i + n//2) % n
    bit = lambda i, j: 1 << (i * n + j)
    adj = [(bit(i, j) ^ bit(swap(j), swap(i)), int(i == j))
           for i in range(n) for j in range(n)]
    count = 0
    for code in range(1 << len(edges)):
        rows, cols = [0] * n, [0] * n
        for k, (i, j) in enumerate(edges):
            if code & (1 << k):
                rows[swap(i)] |= 1 << j
                rows[swap(j)] |= 1 << i
                cols[j] |= 1 << swap(i)
                cols[i] |= 1 << swap(j)
        # Rejeter les T non inversibles ou admettant un point fixe non nul.
        images = [0]
        for c in cols:
            images += [x ^ c for x in images]
        if any(images[x] in (0, x) for x in range(1, 1 << n)):
            continue
        count += 1
        row_masks = [sum(1 << (k*n) for k in range(n) if (r >> k) & 1) for r in rows]
        comm = [((cols[j] << (n*i)) ^ (row_masks[i] << j), 0)
                for i in range(n) for j in range(n)]
        solve2(adj + comm)
    return {"S_alternees": 1 << len(edges), "T_admissibles_et_scindes": count}


if __name__ == "__main__":
    print(json.dumps({"blocs_de_dimension_2": supports2(),
                      "apres_normalisation": {n: symplectic(n) for n in (2, 4, 6)}},
                     indent=2))
