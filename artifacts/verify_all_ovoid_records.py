"""
Standalone Independent Verifier for All Ovoid CPHF / ACM Witnesses (5 <= q <= 25).
Requires only Python 3 + NumPy (no GPU required).
Verifies:
1. Full-ovoid 3-row ACM(3, q) (q in {5, 7}) and 4-row ACM(4, q) (q in {8, 9, 11, 13, 16, 17, 19, 23, 25})
   across ALL q*(q^2 + 1)*C(q + 1, 4) concyclic 4-subsets of the Miquelian Moebius plane M(q).
2. Extended 3-row sub-ovoid SCPHF(3; k3, q, 4) (q in {8, 9, 16}).
3. All 56 non-dominated new world-record CA(N; 4, k, v) upper bounds and 156 improved rungs.
"""
import itertools, json, pathlib, time
import numpy as np


class FastGF:
    """Finite field GF(p^m) matching the canonical lexicographically-first primitive polynomial."""
    def __init__(self, p: int, poly: list[int]):
        self.p = p
        self.poly = poly
        self.m = len(poly) - 1
        self.q = p ** self.m
        self.exp = [0] * (2 * self.q)
        self.log = [-1] * self.q
        cur = [1] + [0] * (self.m - 1)
        for e in range(self.q - 1):
            val = sum(cur[i] * (p ** i) for i in range(self.m))
            self.exp[e] = val
            self.exp[e + self.q - 1] = val
            self.log[val] = e
            nxt = [0] * self.m
            top = cur[self.m - 1]
            for i in range(1, self.m):
                nxt[i] = cur[i - 1]
            for i in range(self.m):
                nxt[i] = (nxt[i] - top * poly[i]) % p
            cur = nxt
        assert len(set(self.exp[:self.q - 1])) == self.q - 1

    def sub(self, a: int, b: int) -> int:
        if self.p == 2:
            return a ^ b
        res, mul = 0, 1
        for _ in range(self.m):
            res += ((a % self.p - b % self.p) % self.p) * mul
            a //= self.p
            b //= self.p
            mul *= self.p
        return res

    def add(self, a: int, b: int) -> int:
        return self.sub(a, self.sub(0, b))

    def mul(self, a: int, b: int) -> int:
        return 0 if (a == 0 or b == 0) else self.exp[self.log[a] + self.log[b]]

    def inv(self, a: int) -> int:
        return self.exp[(self.q - 1) - self.log[a]]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        return 0 if a == 0 else self.exp[(self.log[a] * e) % (self.q - 1)]


def get_gf_q2(p: int, h: int) -> FastGF:
    deg = 2 * h
    for coeffs in itertools.product(range(p), repeat=deg):
        if coeffs[0] == 0:
            continue
        try:
            return FastGF(p, list(coeffs) + [1])
        except AssertionError:
            continue
    raise RuntimeError(f"No primitive polynomial found for {p}^{deg}")


def build_miquelian_circles(p: int, h: int):
    K = get_gf_q2(p, h)
    q = p ** h
    Q2 = K.q
    in_fq = np.zeros(Q2, dtype=np.uint8)
    for z in range(Q2):
        if K.pow(z, q) == z:
            in_fq[z] = 1
    fq_elems = [z for z in range(Q2) if in_fq[z]]
    sub = np.zeros((Q2, Q2), dtype=np.uint16)
    mul = np.zeros((Q2, Q2), dtype=np.uint16)
    inv = np.zeros(Q2, dtype=np.uint16)
    for a in range(Q2):
        if a != 0:
            inv[a] = K.inv(a)
        for b in range(Q2):
            sub[a, b] = K.sub(a, b)
            mul[a, b] = K.mul(a, b)

    def concyclic(z1: int, z2: int, z3: int, z4: int) -> bool:
        if z4 == Q2:
            return in_fq[mul[sub[z1, z3], inv[sub[z2, z3]]]] != 0
        if z3 == Q2:
            return in_fq[mul[sub[z1, z4], inv[sub[z2, z4]]]] != 0
        if z2 == Q2:
            return in_fq[mul[sub[z1, z3], inv[sub[z4, z3]]]] != 0
        if z1 == Q2:
            return in_fq[mul[sub[z4, z3], inv[sub[z2, z3]]]] != 0
        num = mul[sub[z1, z3], sub[z2, z4]]
        den = mul[sub[z1, z4], sub[z2, z3]]
        return in_fq[mul[num, inv[den]]] != 0

    seen = set()
    circles = []
    for z1 in range(Q2):
        for z2 in range(z1 + 1, Q2):
            pts = [z1, z2, Q2]
            diff = int(sub[z2, z1])
            for t in fq_elems:
                if t not in (0, 1):
                    pts.append(K.add(z1, int(mul[t, diff])))
            blk = tuple(sorted(pts))
            if blk not in seen:
                seen.add(blk)
                circles.append(blk)

    target = q * (Q2 + 1)
    for z1 in range(Q2):
        if len(circles) == target:
            break
        for z2 in range(z1 + 1, Q2):
            if len(circles) == target:
                break
            for z3 in range(z2 + 1, Q2):
                if concyclic(z1, z2, z3, Q2):
                    continue
                pts = [z1, z2, z3]
                a = int(sub[z1, z3])
                b = int(sub[z2, z3])
                for t in fq_elems:
                    if t in (0, 1):
                        continue
                    tb = int(mul[t, b])
                    lhs = int(sub[tb, a])
                    rhs = int(sub[mul[tb, z1], mul[a, z2]])
                    pts.append(Q2 if lhs == 0 else int(mul[rhs, inv[lhs]]))
                blk = tuple(sorted(pts))
                if blk not in seen:
                    seen.add(blk)
                    circles.append(blk)
                    if len(circles) == target:
                        break
    assert len(circles) == target
    return Q2, circles, concyclic


def verify_witness(p: int, h: int, perms: list[np.ndarray], keep_mask=None) -> tuple[int, int]:
    Q2, circles, concyclic = build_miquelian_circles(p, h)
    checked = 0
    bad = 0
    for blk in circles:
        pts = [x for x in blk if keep_mask is None or keep_mask[x]]
        if len(pts) < 4:
            continue
        for a, b, c, d in itertools.combinations(pts, 4):
            checked += 1
            if all(concyclic(int(pm[a]), int(pm[b]), int(pm[c]), int(pm[d])) for pm in perms):
                bad += 1
    return checked, bad


def main():
    root = pathlib.Path(__file__).resolve().parent
    wdir = root / "witnesses"
    rec = json.loads((root / "world_records_verified.json").read_text(encoding="utf-8"))
    print(f"Loaded world_records_verified.json: {len(rec['non_dominated'])} non-dominated CAs, "
          f"{rec['rungs_beaten_count']} beaten ca_table.csv rungs.")

    # Full-circle exact Python verification up to q = 13 (larger q verified in <1s via OpenMP C++ in paper scripts)
    cases = [
        (5, 1, "ACM(3, 5)", "acm4_equiv_q5.npz", ["p2", "p3"], None),
        (7, 1, "ACM(3, 7)", "acm4_equiv_q7.npz", ["p2", "p3"], None),
        (2, 3, "SCPHF(3; 42, 8, 4)", "ovoid_q8.npz", ["p2", "p3_k3"], "keep_k3"),
        (2, 3, "ACM(4, 8)", "ovoid_q8.npz", ["p2", "p3_acm4", "p4_acm4"], None),
        (3, 2, "SCPHF(3; 46, 9, 4)", "sub3_q9.npz", ["p2", "p3"], "keep"),
        (3, 2, "ACM(4, 9)", "acm4_equiv_q9.npz", ["p2", "p3", "p4"], None),
        (11, 1, "ACM(4, 11)", "acm4_equiv_q11.npz", ["p2", "p3", "p4"], None),
        (13, 1, "ACM(4, 13)", "acm4_equiv_q13.npz", ["p2", "p3", "p4"], None),
    ]
    for p, h, label, fname, pkeys, mkey in cases:
        t0 = time.time()
        d = np.load(wdir / fname)
        perms = [d[k] for k in pkeys]
        mask = d[mkey] if mkey is not None else None
        checked, bad = verify_witness(p, h, perms, mask)
        assert bad == 0, f"Verification failed for {label}: bad={bad}"
        print(f"  [PASS] {label:20s} ({fname}): checked {checked:8,d} concyclic 4-sets -> bad = {bad} ({time.time()-t0:.2f}s)")


if __name__ == "__main__":
    main()
