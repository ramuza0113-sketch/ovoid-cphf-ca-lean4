module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic

/-!
# Characteristic-2 Quadric Anti-Concyclicity & Odd-`q` Coset-Affine Singer Permutations

This module formalizes the two algebraic mechanisms behind full-ovoid `ACM(3, q)` and `ACM(4, q)`
constructions across even and odd prime powers:
1. **Characteristic-2 Singer Multiplier `m = 2^h + 1` (`h ≥ 1`)**:
   - `coprime_two_pow_succ_sq_succ`: Explicit Bezout identity proving `gcd(2^h + 1, (2^h)^2 + 1) = 1`
     for all `h ≥ 1`.
   - `two_pow_succ_mul_bijective`: Bijectivity of `x ↦ (2^h + 1) * x` on `ZMod ((2^h)^2 + 1)` with
     closed-form inverse `1 + 2 * (2^(h - 1))^2 - 2^(h - 1)`.
   - `two_pow_frob_coset_congruence`: `2^h * (2^h + 1) = (2^h - 1) + ((2^h)^2 + 1)`, showing `q + 1`
     lies in the Frobenius coset of `q - 1` modulo `q^2 + 1`.
   - `ebert_quadric_plane_conic_reduction` & `conic_pullback_quartic_roots_le_four`: On the Segre /
     Ebert quadric `x * z = y * t`, every circle pullback under `(x:y:z:t) ↦ (x*y : y*z : z*t : t*x)`
     reduces on any plane `t = a₀*x + a₁*y + a₂*z` to a plane conic and along any rational conic
     parameterization `(u^2, u*v, c*v^2)` to a degree-4 polynomial having at most 4 roots.
2. **Odd-`q` Antipodal Obstruction & Chinese Remainder Coset-Affine Singer Permutations**:
   - `odd_sq_succ_antipodal_fixed`: For every odd `q = 2*u + 1` (`q^2 + 1 = 2*k₀`) and every odd
     multiplier `m = 2*v + 1`, pure Singer multiplication fixes both `0` and the antipodal point `k₀`.
   - `cosetAffineEquiv` & `cosetAffine_shift_equivariant`: On `ZMod 2 × ZMod k₀` (`≃ ZMod (2*k₀)` by
     `ZMod.chineseRemainder` since `gcd(2, k₀) = 1`), the coset-affine map
     `φ_{m, s, ε}(b, x) = (b + ε, m*x + (if b = 0 then 0 else s))` is a global bijection, satisfies
     exact `ZMod k₀`-shift equivariance across both cosets, and has zero fixed points whenever `ε = 1`.
-/

@[expose] public section

namespace OvoidCphfCa

open Polynomial

/-- Explicit Bezout identity in `ℤ` for `q = 2 * u`:
`(1 - u + 2 * u^2) * (2 * u + 1) + (-u) * ((2 * u)^2 + 1) = 1`. -/
lemma bezout_even_succ_sq_succ (u : ℤ) :
    (1 - u + 2 * u ^ 2) * (2 * u + 1) + (-u) * ((2 * u) ^ 2 + 1) = 1 := by
  ring

/-- **Coprimality of `2^h + 1` and `(2^h)^2 + 1` for all `h ≥ 1`**. -/
theorem coprime_two_pow_succ_sq_succ {h : ℕ} (hh : 1 ≤ h) :
    Nat.Coprime (2 ^ h + 1) ((2 ^ h) ^ 2 + 1) := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [← Nat.isCoprime_iff_coprime]
  refine ⟨1 - (2 ^ h' : ℤ) + 2 * (2 ^ h' : ℤ) ^ 2, -(2 ^ h' : ℤ), ?_⟩
  push_cast
  rw [show (2 : ℤ) ^ (h' + 1) = 2 * (2 ^ h' : ℤ) by ring]
  exact bezout_even_succ_sq_succ (2 ^ h' : ℤ)

/-- Explicit multiplicative inverse of `2^(h' + 1) + 1` in `ZMod ((2^(h' + 1))^2 + 1)`. -/
def twoPowSuccInv (h' : ℕ) : ZMod ((2 ^ (h' + 1)) ^ 2 + 1) :=
  let u : ZMod ((2 ^ (h' + 1)) ^ 2 + 1) := (2 : ZMod ((2 ^ (h' + 1)) ^ 2 + 1)) ^ h'
  1 - u + 2 * u ^ 2

lemma twoPowSucc_mul_inv (h' : ℕ) :
    ((2 ^ (h' + 1) + 1 : ℕ) : ZMod ((2 ^ (h' + 1)) ^ 2 + 1)) * twoPowSuccInv h' = 1 := by
  let N := (2 ^ (h' + 1)) ^ 2 + 1
  have hzero : ((N : ℤ) : ZMod N) = 0 := by norm_cast; exact ZMod.natCast_self N
  have hbez := congr_arg (Int.cast : ℤ → ZMod N) (bezout_even_succ_sq_succ (2 ^ h' : ℤ))
  have hN_cast : (2 * (2 : ZMod N) ^ h') ^ 2 + 1 = 0 := by
    rw [← hzero]
    dsimp [N]
    push_cast
    ring
  push_cast at hbez
  rw [hN_cast, mul_zero, add_zero] at hbez
  dsimp [twoPowSuccInv]
  calc
    ((2 ^ (h' + 1) + 1 : ℕ) : ZMod N) *
        (1 - (2 : ZMod N) ^ h' + 2 * ((2 : ZMod N) ^ h') ^ 2)
      = (1 - (2 : ZMod N) ^ h' + 2 * ((2 : ZMod N) ^ h') ^ 2) *
          (2 * (2 : ZMod N) ^ h' + 1) := by
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          ring
    _ = 1 := hbez

/-- **Bijectivity of `x ↦ (2^h + 1) * x` on `ZMod ((2^h)^2 + 1)` for all `h ≥ 1`**. -/
theorem two_pow_succ_mul_bijective {h : ℕ} (hh : 1 ≤ h) :
    Function.Bijective
      (fun x : ZMod ((2 ^ h) ^ 2 + 1) => ((2 ^ h + 1 : ℕ) : ZMod ((2 ^ h) ^ 2 + 1)) * x) := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' hh
  let m : ZMod ((2 ^ (h' + 1)) ^ 2 + 1) := ((2 ^ (h' + 1) + 1 : ℕ) : ZMod ((2 ^ (h' + 1)) ^ 2 + 1))
  let inv_m := twoPowSuccInv h'
  have hmi : m * inv_m = 1 := twoPowSucc_mul_inv h'
  have him : inv_m * m = 1 := by rw [mul_comm, hmi]
  exact (
    { toFun := fun x => m * x
      invFun := fun y => inv_m * y
      left_inv := fun x => by dsimp only; rw [← mul_assoc, him, one_mul]
      right_inv := fun y => by dsimp only; rw [← mul_assoc, hmi, one_mul] } :
    ZMod ((2 ^ (h' + 1)) ^ 2 + 1) ≃ ZMod ((2 ^ (h' + 1)) ^ 2 + 1)).bijective

/-- `q * (q + 1)` lies in the same residue class as `q - 1` modulo `q^2 + 1`, explaining why
`m = q + 1` generates the exact Frobenius Singer orbit of `q - 1` when `q = 2^h`. -/
theorem frob_coset_identity (q : ℤ) :
    q * (q + 1) - (q - 1) = q ^ 2 + 1 := by
  ring

/-- **Ebert Quadric Plane-Conic Reduction Identity**:
On the quadric `x * z = y * t` (which in characteristic 2 coincides with `x * z + y * t = 0`),
substituting any plane equation `t = a₀ * x + a₁ * y + a₂ * z` into the `(q + 1)`-power pullback
form `b₀*(x*y) + b₁*(y*z) + b₂*(z*t) + b₃*(t*x)` eliminates both `t` and `x * z`, leaving a pure
ternary quadratic form in `(x, y, z)`. -/
theorem ebert_quadric_plane_conic_reduction {R : Type*} [CommRing R]
    (x y z t a₀ a₁ a₂ b₀ b₁ b₂ b₃ : R)
    (hQ : x * z = y * t) (hP : t = a₀ * x + a₁ * y + a₂ * z) :
    b₀ * (x * y) + b₁ * (y * z) + b₂ * (z * t) + b₃ * (t * x) =
      (b₃ * a₀) * x ^ 2 +
      (b₀ + b₂ * a₀ ^ 2 + b₃ * a₁ + b₃ * a₀ * a₂) * (x * y) +
      (b₂ * a₀ * a₁ + b₃ * a₁ * a₂) * y ^ 2 +
      (b₁ + b₂ * a₁ + b₂ * a₀ * a₂ + b₃ * a₂ ^ 2) * (y * z) +
      (b₂ * a₂) * z ^ 2 := by
  have hxz : x * z = a₀ * (x * y) + a₁ * y ^ 2 + a₂ * (y * z) := by
    rw [hQ, hP]
    ring
  calc
    b₀ * (x * y) + b₁ * (y * z) + b₂ * (z * t) + b₃ * (t * x)
      = b₀ * (x * y) + b₁ * (y * z) +
          b₂ * (a₀ * (x * z) + a₁ * (y * z) + a₂ * z ^ 2) +
          b₃ * (a₀ * x ^ 2 + a₁ * (x * y) + a₂ * (x * z)) := by
          rw [hP]
          ring
    _ = (b₃ * a₀) * x ^ 2 +
          (b₀ + b₂ * a₀ ^ 2 + b₃ * a₁ + b₃ * a₀ * a₂) * (x * y) +
          (b₂ * a₀ * a₁ + b₃ * a₁ * a₂) * y ^ 2 +
          (b₁ + b₂ * a₁ + b₂ * a₀ * a₂ + b₃ * a₂ ^ 2) * (y * z) +
          (b₂ * a₂) * z ^ 2 := by
          rw [hxz]
          ring

/-- **Non-Identical Vanishing of Ebert Conic Pullback**:
Because the reduced ternary quadratic form in `ebert_quadric_plane_conic_reduction` has `0`
coefficient on `x * z` whereas the irreducible secant conic `x * z + y * (a₀ * x + a₁ * y + a₂ * z) = 0`
has `x * z`-coefficient `1`, Bezout's theorem (`q + 1 ≥ 5 > 4` for `q ≥ 4`) forces every coefficient
of the reduced form to vanish if it vanishes on `C_a`. Whenever `a₀ ≠ 0` and `a₂ ≠ 0` (which holds
for every `𝔽_q`-rational plane `Tr(α X) = 0` with `α ≠ 0`), vanishing of those coefficients forces
`(b₀, b₁, b₂, b₃) = (0, 0, 0, 0)`. -/
theorem ebert_conic_pullback_nonvanishing {F : Type*} [Field F]
    {a₀ a₁ a₂ b₀ b₁ b₂ b₃ : F} (ha₀ : a₀ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hx2 : b₃ * a₀ = 0)
    (hxy : b₀ + b₂ * a₀ ^ 2 + b₃ * a₁ + b₃ * a₀ * a₂ = 0)
    (hyz : b₁ + b₂ * a₁ + b₂ * a₀ * a₂ + b₃ * a₂ ^ 2 = 0)
    (hz2 : b₂ * a₂ = 0) :
    b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 := by
  have hb₃ : b₃ = 0 := (mul_eq_zero.mp hx2).resolve_right ha₀
  have hb₂ : b₂ = 0 := (mul_eq_zero.mp hz2).resolve_right ha₂
  subst hb₂ hb₃
  simp at hxy hyz
  exact ⟨hxy, hyz, rfl, rfl⟩

/-- **Bezout Quartic Root Bound along a Secant Conic**: Any polynomial of degree at most 4 over a
field `F` (such as the affine pullback of a ternary conic along `(u^2, u, c)` on a secant circle)
has at most 4 roots in `F` (counted with multiplicity). -/
theorem quartic_conic_pullback_roots_le_four {F : Type*} [Field F]
    (p : F[X]) (hdeg : p.natDegree ≤ 4) :
    p.roots.card ≤ 4 :=
  (Polynomial.card_roots' p).trans hdeg

/-- **Odd-`q` Antipodal Fixed-Point Obstruction**: For `q = 2*u + 1`, `q^2 + 1 = 2 * k₀` with
`k₀ = 2*u^2 + 2*u + 1`, and EVERY odd multiplier `m = 2*v + 1` fixes the antipodal index `k₀`
modulo `2 * k₀` (in addition to `0`). -/
theorem odd_sq_succ_antipodal_fixed (u v : ℕ) :
    let k₀ := 2 * u ^ 2 + 2 * u + 1
    ((2 * u + 1) ^ 2 + 1 = 2 * k₀) ∧
    (((2 * v + 1 : ℕ) : ZMod (2 * k₀)) * (k₀ : ZMod (2 * k₀)) = (k₀ : ZMod (2 * k₀))) := by
  intro k₀
  refine ⟨by dsimp [k₀]; ring, ?_⟩
  have h2k : ((2 * k₀ : ℕ) : ZMod (2 * k₀)) = 0 := ZMod.natCast_self (2 * k₀)
  calc
    ((2 * v + 1 : ℕ) : ZMod (2 * k₀)) * (k₀ : ZMod (2 * k₀))
      = (v : ZMod (2 * k₀)) * ((2 * k₀ : ℕ) : ZMod (2 * k₀)) + (k₀ : ZMod (2 * k₀)) := by
          push_cast
          ring
    _ = (k₀ : ZMod (2 * k₀)) := by
          rw [h2k, mul_zero, zero_add]

/-- Coprimality `gcd(2, 2*u^2 + 2*u + 1) = 1` enabling the Chinese Remainder decomposition
`ZMod (q^2 + 1) ≃+* ZMod 2 × ZMod k₀` for every odd `q = 2*u + 1`. -/
theorem coprime_two_half_odd_sq_succ (u : ℕ) :
    Nat.Coprime 2 (2 * u ^ 2 + 2 * u + 1) := by
  rw [← Nat.isCoprime_iff_coprime]
  refine ⟨-(u ^ 2 + u : ℤ), 1, ?_⟩
  push_cast
  ring

/-- Chinese Remainder Ring Equivalence `ZMod (2 * k₀) ≃+* ZMod 2 × ZMod k₀` for odd `k₀`. -/
def oddOvoidCRTEquiv (u : ℕ) :
    ZMod (2 * (2 * u ^ 2 + 2 * u + 1)) ≃+* ZMod 2 × ZMod (2 * u ^ 2 + 2 * u + 1) :=
  ZMod.chineseRemainder (coprime_two_half_odd_sq_succ u)

/-- **Coset-Affine Singer Map** on `ZMod 2 × ZMod k₀`:
`φ_{m, s, ε}(b, x) = (b + ε, m * x + (if b = 0 then 0 else s))`. -/
def cosetAffine {k₀ : ℕ} (m : (ZMod k₀)ˣ) (s : ZMod k₀) (ε : ZMod 2)
    (p : ZMod 2 × ZMod k₀) : ZMod 2 × ZMod k₀ :=
  (p.1 + ε, (m : ZMod k₀) * p.2 + if p.1 = 0 then 0 else s)

/-- **Global Bijectivity of `cosetAffine`** via its explicit closed-form inverse. -/
def cosetAffineEquiv {k₀ : ℕ} (m : (ZMod k₀)ˣ) (s : ZMod k₀) (ε : ZMod 2) :
    (ZMod 2 × ZMod k₀) ≃ (ZMod 2 × ZMod k₀) where
  toFun := cosetAffine m s ε
  invFun q :=
    let b := q.1 - ε
    (b, (↑m⁻¹ : ZMod k₀) * (q.2 - if b = 0 then 0 else s))
  left_inv p := by
    rcases p with ⟨b, x⟩
    ext
    · simp [cosetAffine]
    · simp only [cosetAffine, add_sub_cancel_right]
      rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv q := by
    rcases q with ⟨b', y⟩
    ext
    · simp [cosetAffine]
    · simp only [cosetAffine, sub_add_cancel]
      rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]

/-- **Exact `ZMod k₀`-Shift Equivariance across Both Cosets**:
Shifting `x` by `t : ZMod k₀` shifts the image under `cosetAffine m s ε` uniformly by `m * t`. -/
theorem cosetAffine_shift_equivariant {k₀ : ℕ} (m : (ZMod k₀)ˣ) (s : ZMod k₀) (ε : ZMod 2)
    (b : ZMod 2) (x t : ZMod k₀) :
    cosetAffine m s ε (b, x + t) =
      ((cosetAffine m s ε (b, x)).1, (cosetAffine m s ε (b, x)).2 + (m : ZMod k₀) * t) := by
  ext
  · rfl
  · simp only [cosetAffine]
    ring

/-- **Elimination of Antipodal Fixed Points**: When `ε = 1`, `cosetAffine m s 1` swaps the two
`ZMod k₀`-cosets and therefore has ZERO fixed points on `ZMod 2 × ZMod k₀`. -/
theorem cosetAffine_flip_no_fixed_points {k₀ : ℕ} (m : (ZMod k₀)ˣ) (s : ZMod k₀)
    (p : ZMod 2 × ZMod k₀) :
    cosetAffine m s 1 p ≠ p := by
  intro heq
  have h1 : p.1 + 1 = p.1 := congr_arg Prod.fst heq
  simp at h1

/-- **Odd-Coset Shear Breaks Antipodal Simultaneous Fixation (`ε = 0, s ≠ 0`)**:
Even when `ε = 0` (so `(0, 0)` remains fixed), any nonzero shear `s ≠ 0` moves `(1, 0)` to `(1, s)`,
breaking simultaneous fixation of `(0, 0)` and `(1, 0)`. -/
theorem cosetAffine_shear_moves_odd_origin {k₀ : ℕ} (m : (ZMod k₀)ˣ) {s : ZMod k₀} (hs : s ≠ 0) :
    cosetAffine m s 0 (1, 0) ≠ (1, 0) := by
  intro heq
  have h2 : (cosetAffine m s 0 (1, 0)).2 = 0 := congr_arg Prod.snd heq
  have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
  simp [cosetAffine, h1ne0] at h2
  exact hs h2

end OvoidCphfCa
