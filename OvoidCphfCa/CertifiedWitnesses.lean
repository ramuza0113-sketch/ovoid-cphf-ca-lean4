module

public import OvoidCphfCa.Basic
public import OvoidCphfCa.TangentSherwood
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Pure-Kernel Certified Witnesses (`ACM(3, 5)`, `SCPHF(3; 25, 5, 4)`, and `SCPHF(2; 12, 5, 6)`)

This module certifies three concrete covering perfect hash families over `𝔽₅ = ZMod 5` purely inside
the Lean 4 kernel (`by decide`, with zero `native_decide` and zero `Lean.ofReduceBool`), using
subtraction-free `Nat` Laplace expansion (`-1 ≡ 4 (mod 5)`) and zero-allocation sublist recursion:
1. `acm3_q5_isCPHF` & `ca_1873_4_26_5_exists`: The first full-ovoid 3-row anti-cocircular
   Moebius-plane family `ACM(3, 5) = CPHF(3; 26, 5, 4)` (`14,950` 4-subsets checked in kernel) and
   its induced covering array `CA(1873; 4, 26, 5)`.
2. `scphf3_q5_k25_isCPHF`, `scphf3_q5_k25_isSherwood`, `ca_1865_4_25_5_exists`, and
   `ca_1863_4_25_4_exists`: Its tangent-plane Sherwoodized puncturing `SCPHF(3; 25, 5, 4)`
   (`12,650` 4-subsets checked in kernel) and induced covering arrays `CA(1865; 4, 25, 5)` and
   symbol-fused `CA(1863; 4, 25, 4)`.
3. `scphf2_q5_k12_t6_isCPHF`, `scphf2_q5_k12_t6_isSherwood`, and `ca_31245_6_12_5_exists`:
   Two-row centralizer-twisted normal-rational-curve Sherwood `SCPHF(2; 12, 5, 6)` (`924` 6-subsets
   checked in kernel) and its induced strength-6 covering array `CA(31245; 6, 12, 5)`.
-/

@[expose] public section

namespace OvoidCphfCa

open scoped BigOperators Matrix

instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Direct Zero-Allocation Sublist Combinators `allChoose1` .. `allChoose6` -/

def allChoose1 {α : Type*} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: xs => p a && allChoose1 p xs

def allChoose2 {α : Type*} (p : α → α → Bool) : List α → Bool
  | [] => true
  | a :: xs => allChoose1 (p a) xs && allChoose2 p xs

def allChoose3 {α : Type*} (p : α → α → α → Bool) : List α → Bool
  | [] => true
  | a :: xs => allChoose2 (p a) xs && allChoose3 p xs

def allChoose4 {α : Type*} (p : α → α → α → α → Bool) : List α → Bool
  | [] => true
  | a :: xs => allChoose3 (p a) xs && allChoose4 p xs

def allChoose5 {α : Type*} (p : α → α → α → α → α → Bool) : List α → Bool
  | [] => true
  | a :: xs => allChoose4 (p a) xs && allChoose5 p xs

def allChoose6 {α : Type*} (p : α → α → α → α → α → α → Bool) : List α → Bool
  | [] => true
  | a :: xs => allChoose5 (p a) xs && allChoose6 p xs

theorem allChoose1_sound {α : Type*} (p : α → Bool) :
    ∀ (xs : List α), allChoose1 p xs = true → ∀ i : Fin xs.length, p (xs.get i) = true
  | [], _, i => Fin.elim0 i
  | _ :: xs, h, i => by
      simp only [allChoose1, Bool.and_eq_true] at h
      refine Fin.cases ?_ ?_ i
      · exact h.1
      · intro j
        exact allChoose1_sound p xs h.2 j

theorem allChoose2_sound {α : Type*} (p : α → α → Bool) :
    ∀ (xs : List α), allChoose2 p xs = true →
      ∀ (i₀ i₁ : Fin xs.length), i₀ < i₁ → p (xs.get i₀) (xs.get i₁) = true
  | [], _, i₀, _, _ => Fin.elim0 i₀
  | a :: xs, h, i₀, i₁, h01 => by
      simp only [allChoose2, Bool.and_eq_true] at h
      revert i₁
      refine Fin.cases ?_ ?_ i₀
      · intro i₁ hlt
        obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hlt)
        exact allChoose1_sound (p a) xs h.1 j₁
      · intro j₀ i₁ hlt
        obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt ((Fin.succ_pos j₀).trans hlt))
        exact allChoose2_sound p xs h.2 j₀ j₁ (Fin.succ_lt_succ_iff.mp hlt)

theorem allChoose3_sound {α : Type*} (p : α → α → α → Bool) :
    ∀ (xs : List α), allChoose3 p xs = true →
      ∀ (i₀ i₁ i₂ : Fin xs.length), i₀ < i₁ → i₁ < i₂ →
        p (xs.get i₀) (xs.get i₁) (xs.get i₂) = true
  | [], _, i₀, _, _, _, _ => Fin.elim0 i₀
  | a :: xs, h, i₀, i₁, i₂, h01, h12 => by
      simp only [allChoose3, Bool.and_eq_true] at h
      revert i₁ i₂
      refine Fin.cases ?_ ?_ i₀
      · intro i₁ i₂ hlt01 hlt12
        obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hlt01)
        obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (hlt01.trans hlt12))
        exact allChoose2_sound (p a) xs h.1 j₁ j₂ (Fin.succ_lt_succ_iff.mp hlt12)
      · intro j₀ i₁ i₂ hlt01 hlt12
        have hpos1 : 0 < i₁ := (Fin.succ_pos j₀).trans hlt01
        obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hpos1)
        obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (hpos1.trans hlt12))
        exact allChoose3_sound p xs h.2 j₀ j₁ j₂
          (Fin.succ_lt_succ_iff.mp hlt01) (Fin.succ_lt_succ_iff.mp hlt12)

theorem allChoose4_sound {α : Type*} (p : α → α → α → α → Bool) :
    ∀ (xs : List α), allChoose4 p xs = true →
      ∀ (i₀ i₁ i₂ i₃ : Fin xs.length), i₀ < i₁ → i₁ < i₂ → i₂ < i₃ →
        p (xs.get i₀) (xs.get i₁) (xs.get i₂) (xs.get i₃) = true
  | [], _, i₀, _, _, _, _, _, _ => Fin.elim0 i₀
  | a :: xs, h, i₀, i₁, i₂, i₃, h01, h12, h23 => by
      simp only [allChoose4, Bool.and_eq_true] at h
      revert i₁ i₂ i₃
      refine Fin.cases ?_ ?_ i₀
      · intro i₁ i₂ i₃ hlt01 hlt12 hlt23
        have h02 := hlt01.trans hlt12
        obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hlt01)
        obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt h02)
        obtain ⟨j₃, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (h02.trans hlt23))
        exact allChoose3_sound (p a) xs h.1 j₁ j₂ j₃
          (Fin.succ_lt_succ_iff.mp hlt12) (Fin.succ_lt_succ_iff.mp hlt23)
      · intro j₀ i₁ i₂ i₃ hlt01 hlt12 hlt23
        have hpos1 : 0 < i₁ := (Fin.succ_pos j₀).trans hlt01
        have hpos2 : 0 < i₂ := hpos1.trans hlt12
        obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hpos1)
        obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hpos2)
        obtain ⟨j₃, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (hpos2.trans hlt23))
        exact allChoose4_sound p xs h.2 j₀ j₁ j₂ j₃
          (Fin.succ_lt_succ_iff.mp hlt01) (Fin.succ_lt_succ_iff.mp hlt12)
          (Fin.succ_lt_succ_iff.mp hlt23)

theorem allChoose5_sound {α : Type*} (p : α → α → α → α → α → Bool) :
    ∀ (xs : List α), allChoose5 p xs = true →
      ∀ (i₀ i₁ i₂ i₃ i₄ : Fin xs.length),
        i₀ < i₁ → i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
        p (xs.get i₀) (xs.get i₁) (xs.get i₂) (xs.get i₃) (xs.get i₄) = true
  | [], _, i₀, _, _, _, _, _, _, _, _ => Fin.elim0 i₀
  | a :: xs, h, i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34 => by
      simp only [allChoose5, Bool.and_eq_true] at h
      revert i₁ i₂ i₃ i₄
      refine Fin.cases ?_ ?_ i₀
      · intro i₁ i₂ i₃ i₄ hlt01 hlt12 hlt23 hlt34
        have h02 := hlt01.trans hlt12
        have h03 := h02.trans hlt23
        obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hlt01)
        obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt h02)
        obtain ⟨j₃, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt h03)
        obtain ⟨j₄, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (h03.trans hlt34))
        exact allChoose4_sound (p a) xs h.1 j₁ j₂ j₃ j₄
          (Fin.succ_lt_succ_iff.mp hlt12) (Fin.succ_lt_succ_iff.mp hlt23)
          (Fin.succ_lt_succ_iff.mp hlt34)
      · intro j₀ i₁ i₂ i₃ i₄ hlt01 hlt12 hlt23 hlt34
        have hpos1 : 0 < i₁ := (Fin.succ_pos j₀).trans hlt01
        have hpos2 : 0 < i₂ := hpos1.trans hlt12
        have hpos3 : 0 < i₃ := hpos2.trans hlt23
        obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hpos1)
        obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hpos2)
        obtain ⟨j₃, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hpos3)
        obtain ⟨j₄, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (hpos3.trans hlt34))
        exact allChoose5_sound p xs h.2 j₀ j₁ j₂ j₃ j₄
          (Fin.succ_lt_succ_iff.mp hlt01) (Fin.succ_lt_succ_iff.mp hlt12)
          (Fin.succ_lt_succ_iff.mp hlt23) (Fin.succ_lt_succ_iff.mp hlt34)

theorem allChoose6_sound {α : Type*} (p : α → α → α → α → α → α → Bool) :
    ∀ (xs : List α), allChoose6 p xs = true →
      ∀ (i₀ i₁ i₂ i₃ i₄ i₅ : Fin xs.length),
        i₀ < i₁ → i₁ < i₂ → i₂ < i₃ → i₃ < i₄ → i₄ < i₅ →
        p (xs.get i₀) (xs.get i₁) (xs.get i₂) (xs.get i₃) (xs.get i₄) (xs.get i₅) = true
  | [], _, i₀, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 i₀
  | a :: xs, h, i₀, i₁, i₂, i₃, i₄, i₅, h01, h12, h23, h34, h45 => by
      simp only [allChoose6, Bool.and_eq_true] at h
      revert i₁ i₂ i₃ i₄ i₅
      refine Fin.cases ?_ ?_ i₀
      · intro i₁ i₂ i₃ i₄ i₅ hlt01 hlt12 hlt23 hlt34 hlt45
        have h02 := hlt01.trans hlt12
        have h03 := h02.trans hlt23
        have h04 := h03.trans hlt34
        obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hlt01)
        obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt h02)
        obtain ⟨j₃, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt h03)
        obtain ⟨j₄, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt h04)
        obtain ⟨j₅, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (h04.trans hlt45))
        exact allChoose5_sound (p a) xs h.1 j₁ j₂ j₃ j₄ j₅
          (Fin.succ_lt_succ_iff.mp hlt12) (Fin.succ_lt_succ_iff.mp hlt23)
          (Fin.succ_lt_succ_iff.mp hlt34) (Fin.succ_lt_succ_iff.mp hlt45)
      · intro j₀ i₁ i₂ i₃ i₄ i₅ hlt01 hlt12 hlt23 hlt34 hlt45
        have hpos1 : 0 < i₁ := (Fin.succ_pos j₀).trans hlt01
        have hpos2 : 0 < i₂ := hpos1.trans hlt12
        have hpos3 : 0 < i₃ := hpos2.trans hlt23
        have hpos4 : 0 < i₄ := hpos3.trans hlt34
        obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hpos1)
        obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hpos2)
        obtain ⟨j₃, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hpos3)
        obtain ⟨j₄, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hpos4)
        obtain ⟨j₅, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (hpos4.trans hlt45))
        exact allChoose6_sound p xs h.2 j₀ j₁ j₂ j₃ j₄ j₅
          (Fin.succ_lt_succ_iff.mp hlt01) (Fin.succ_lt_succ_iff.mp hlt12)
          (Fin.succ_lt_succ_iff.mp hlt23) (Fin.succ_lt_succ_iff.mp hlt34)
          (Fin.succ_lt_succ_iff.mp hlt45)

/-- Reduction of `IsCPHF` from arbitrary injective `t`-tuples to strictly increasing `t`-tuples. -/
lemma isCPHF_of_strictMono {F : Type*} [Field F] {n k t : ℕ}
    (C : Fin n → Fin k → Fin t → F)
    (hOrd : ∀ g : Fin t → Fin k, StrictMono g → ∃ l : Fin n, (cphfSubmatrix C l g).det ≠ 0) :
    IsCPHF F n k t C := by
  intro cols
  let σ : Equiv.Perm (Fin t) := Tuple.sort cols
  let g : Fin t → Fin k := cols ∘ σ
  have hmono : Monotone g := Tuple.monotone_sort cols
  have hinj : Function.Injective g := cols.injective.comp σ.injective
  have hstrict : StrictMono g := hmono.strictMono_of_injective hinj
  obtain ⟨l, hl⟩ := hOrd g hstrict
  refine ⟨l, ?_⟩
  have hsub : cphfSubmatrix C l g = (cphfSubmatrix C l cols).submatrix σ id := by
    ext i m
    rfl
  rw [hsub, Matrix.det_permute] at hl
  intro hzero
  rw [hzero, mul_zero] at hl
  exact hl rfl

/-! ### Explicit `4 × 4` and `6 × 6` Determinant Polynomials & Subtraction-Free `Nat` Evaluators -/

def det3Explicit {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

lemma det_fin3_eq {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det = det3Explicit M := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
  simp only [Matrix.det_fin_two]
  simp [det3Explicit, Fin.succAbove, Fin.lt_def, -Fin.val_fin_lt]
  ring

def det4Explicit {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  let u01 := M 0 0 * M 1 1 - M 0 1 * M 1 0
  let u02 := M 0 0 * M 1 2 - M 0 2 * M 1 0
  let u03 := M 0 0 * M 1 3 - M 0 3 * M 1 0
  let u12 := M 0 1 * M 1 2 - M 0 2 * M 1 1
  let u13 := M 0 1 * M 1 3 - M 0 3 * M 1 1
  let u23 := M 0 2 * M 1 3 - M 0 3 * M 1 2
  let l01 := M 2 0 * M 3 1 - M 2 1 * M 3 0
  let l02 := M 2 0 * M 3 2 - M 2 2 * M 3 0
  let l03 := M 2 0 * M 3 3 - M 2 3 * M 3 0
  let l12 := M 2 1 * M 3 2 - M 2 2 * M 3 1
  let l13 := M 2 1 * M 3 3 - M 2 3 * M 3 1
  let l23 := M 2 2 * M 3 3 - M 2 3 * M 3 2
  u01 * l23 - u02 * l13 + u03 * l12 + u12 * l03 - u13 * l02 + u23 * l01

lemma det_fin4_eq {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = det4Explicit M := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin3_eq]
  simp [det3Explicit, det4Explicit, Fin.succAbove, Fin.lt_def, -Fin.val_fin_lt]
  ring

def det5Explicit {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) : R :=
  M 0 0 * det4Explicit (M.submatrix Fin.succ (Fin.succAbove 0)) -
  M 0 1 * det4Explicit (M.submatrix Fin.succ (Fin.succAbove 1)) +
  M 0 2 * det4Explicit (M.submatrix Fin.succ (Fin.succAbove 2)) -
  M 0 3 * det4Explicit (M.submatrix Fin.succ (Fin.succAbove 3)) +
  M 0 4 * det4Explicit (M.submatrix Fin.succ (Fin.succAbove 4))

lemma det_fin5_eq {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) :
    M.det = det5Explicit M := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [det_fin4_eq]
  simp [det5Explicit]
  ring

def minor3 {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R)
    (r0 r1 r2 c0 c1 c2 : Fin 6) : R :=
  M r0 c0 * (M r1 c1 * M r2 c2 - M r1 c2 * M r2 c1) -
  M r0 c1 * (M r1 c0 * M r2 c2 - M r1 c2 * M r2 c0) +
  M r0 c2 * (M r1 c0 * M r2 c1 - M r1 c1 * M r2 c0)

def det6Explicit {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R) : R :=
  minor3 M 0 1 2 0 1 2 * minor3 M 3 4 5 3 4 5 -
  minor3 M 0 1 2 0 1 3 * minor3 M 3 4 5 2 4 5 +
  minor3 M 0 1 2 0 1 4 * minor3 M 3 4 5 2 3 5 -
  minor3 M 0 1 2 0 1 5 * minor3 M 3 4 5 2 3 4 +
  minor3 M 0 1 2 0 2 3 * minor3 M 3 4 5 1 4 5 -
  minor3 M 0 1 2 0 2 4 * minor3 M 3 4 5 1 3 5 +
  minor3 M 0 1 2 0 2 5 * minor3 M 3 4 5 1 3 4 +
  minor3 M 0 1 2 0 3 4 * minor3 M 3 4 5 1 2 5 -
  minor3 M 0 1 2 0 3 5 * minor3 M 3 4 5 1 2 4 +
  minor3 M 0 1 2 0 4 5 * minor3 M 3 4 5 1 2 3 -
  minor3 M 0 1 2 1 2 3 * minor3 M 3 4 5 0 4 5 +
  minor3 M 0 1 2 1 2 4 * minor3 M 3 4 5 0 3 5 -
  minor3 M 0 1 2 1 2 5 * minor3 M 3 4 5 0 3 4 -
  minor3 M 0 1 2 1 3 4 * minor3 M 3 4 5 0 2 5 +
  minor3 M 0 1 2 1 3 5 * minor3 M 3 4 5 0 2 4 -
  minor3 M 0 1 2 1 4 5 * minor3 M 3 4 5 0 2 3 +
  minor3 M 0 1 2 2 3 4 * minor3 M 3 4 5 0 1 5 -
  minor3 M 0 1 2 2 3 5 * minor3 M 3 4 5 0 1 4 +
  minor3 M 0 1 2 2 4 5 * minor3 M 3 4 5 0 1 3 -
  minor3 M 0 1 2 3 4 5 * minor3 M 3 4 5 0 1 2

lemma det_fin6_eq {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R) :
    M.det = det6Explicit M := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  simp only [det_fin5_eq]
  simp [det5Explicit, det4Explicit, det6Explicit, minor3,
    Fin.succAbove, Fin.lt_def, -Fin.val_fin_lt]
  ring

abbrev Vec4N := ℕ × ℕ × ℕ × ℕ
abbrev Vec6N := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def vec4NAt (v : Vec4N) : Fin 4 → ℕ
  | ⟨0, _⟩ => v.1
  | ⟨1, _⟩ => v.2.1
  | ⟨2, _⟩ => v.2.2.1
  | ⟨3, _⟩ => v.2.2.2

def vec6NAt (v : Vec6N) : Fin 6 → ℕ
  | ⟨0, _⟩ => v.1
  | ⟨1, _⟩ => v.2.1
  | ⟨2, _⟩ => v.2.2.1
  | ⟨3, _⟩ => v.2.2.2.1
  | ⟨4, _⟩ => v.2.2.2.2.1
  | ⟨5, _⟩ => v.2.2.2.2.2

/-- Pure built-in `Nat` mod-5 `4 × 4` determinant test (`-1 ≡ 4 (mod 5)`, zero subtractions). -/
def det4NatMod5Nz (v0 v1 v2 v3 : Vec4N) : Bool :=
  let u01 := (v0.1 * v1.2.1 + 4 * (v0.2.1 * v1.1)) % 5
  let u02 := (v0.1 * v1.2.2.1 + 4 * (v0.2.2.1 * v1.1)) % 5
  let u03 := (v0.1 * v1.2.2.2 + 4 * (v0.2.2.2 * v1.1)) % 5
  let u12 := (v0.2.1 * v1.2.2.1 + 4 * (v0.2.2.1 * v1.2.1)) % 5
  let u13 := (v0.2.1 * v1.2.2.2 + 4 * (v0.2.2.2 * v1.2.1)) % 5
  let u23 := (v0.2.2.1 * v1.2.2.2 + 4 * (v0.2.2.2 * v1.2.2.1)) % 5
  let l01 := (v2.1 * v3.2.1 + 4 * (v2.2.1 * v3.1)) % 5
  let l02 := (v2.1 * v3.2.2.1 + 4 * (v2.2.2.1 * v3.1)) % 5
  let l03 := (v2.1 * v3.2.2.2 + 4 * (v2.2.2.2 * v3.1)) % 5
  let l12 := (v2.2.1 * v3.2.2.1 + 4 * (v2.2.2.1 * v3.2.1)) % 5
  let l13 := (v2.2.1 * v3.2.2.2 + 4 * (v2.2.2.2 * v3.2.1)) % 5
  let l23 := (v2.2.2.1 * v3.2.2.2 + 4 * (v2.2.2.2 * v3.2.2.1)) % 5
  !((u01 * l23 + 4 * (u02 * l13) + u03 * l12 + u12 * l03 + 4 * (u13 * l02) + u23 * l01) % 5 == 0)

def minor3Nat5 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℕ) : ℕ :=
  (a0 * ((b1 * c2 + 4 * (b2 * c1)) % 5) +
   4 * (a1 * ((b0 * c2 + 4 * (b2 * c0)) % 5)) +
   a2 * ((b0 * c1 + 4 * (b1 * c0)) % 5)) % 5

/-- Pure built-in `Nat` mod-5 `6 × 6` determinant test (`-1 ≡ 4 (mod 5)`, zero subtractions). -/
def det6NatMod5Nz (v0 v1 v2 v3 v4 v5 : Vec6N) : Bool :=
  let a0 := v0.1; let a1 := v0.2.1; let a2 := v0.2.2.1
  let a3 := v0.2.2.2.1; let a4 := v0.2.2.2.2.1; let a5 := v0.2.2.2.2.2
  let b0 := v1.1; let b1 := v1.2.1; let b2 := v1.2.2.1
  let b3 := v1.2.2.2.1; let b4 := v1.2.2.2.2.1; let b5 := v1.2.2.2.2.2
  let c0 := v2.1; let c1 := v2.2.1; let c2 := v2.2.2.1
  let c3 := v2.2.2.2.1; let c4 := v2.2.2.2.2.1; let c5 := v2.2.2.2.2.2
  let d0 := v3.1; let d1 := v3.2.1; let d2 := v3.2.2.1
  let d3 := v3.2.2.2.1; let d4 := v3.2.2.2.2.1; let d5 := v3.2.2.2.2.2
  let e0 := v4.1; let e1 := v4.2.1; let e2 := v4.2.2.1
  let e3 := v4.2.2.2.1; let e4 := v4.2.2.2.2.1; let e5 := v4.2.2.2.2.2
  let f0 := v5.1; let f1 := v5.2.1; let f2 := v5.2.2.1
  let f3 := v5.2.2.2.1; let f4 := v5.2.2.2.2.1; let f5 := v5.2.2.2.2.2
  let tot :=
    (minor3Nat5 a0 a1 a2 b0 b1 b2 c0 c1 c2 * minor3Nat5 d3 d4 d5 e3 e4 e5 f3 f4 f5 +
     4 * (minor3Nat5 a0 a1 a3 b0 b1 b3 c0 c1 c3 * minor3Nat5 d2 d4 d5 e2 e4 e5 f2 f4 f5) +
     minor3Nat5 a0 a1 a4 b0 b1 b4 c0 c1 c4 * minor3Nat5 d2 d3 d5 e2 e3 e5 f2 f3 f5 +
     4 * (minor3Nat5 a0 a1 a5 b0 b1 b5 c0 c1 c5 * minor3Nat5 d2 d3 d4 e2 e3 e4 f2 f3 f4) +
     minor3Nat5 a0 a2 a3 b0 b2 b3 c0 c2 c3 * minor3Nat5 d1 d4 d5 e1 e4 e5 f1 f4 f5 +
     4 * (minor3Nat5 a0 a2 a4 b0 b2 b4 c0 c2 c4 * minor3Nat5 d1 d3 d5 e1 e3 e5 f1 f3 f5) +
     minor3Nat5 a0 a2 a5 b0 b2 b5 c0 c2 c5 * minor3Nat5 d1 d3 d4 e1 e3 e4 f1 f3 f4 +
     minor3Nat5 a0 a3 a4 b0 b3 b4 c0 c3 c4 * minor3Nat5 d1 d2 d5 e1 e2 e5 f1 f2 f5 +
     4 * (minor3Nat5 a0 a3 a5 b0 b3 b5 c0 c3 c5 * minor3Nat5 d1 d2 d4 e1 e2 e4 f1 f2 f4) +
     minor3Nat5 a0 a4 a5 b0 b4 b5 c0 c4 c5 * minor3Nat5 d1 d2 d3 e1 e2 e3 f1 f2 f3 +
     4 * (minor3Nat5 a1 a2 a3 b1 b2 b3 c1 c2 c3 * minor3Nat5 d0 d4 d5 e0 e4 e5 f0 f4 f5) +
     minor3Nat5 a1 a2 a4 b1 b2 b4 c1 c2 c4 * minor3Nat5 d0 d3 d5 e0 e3 e5 f0 f3 f5 +
     4 * (minor3Nat5 a1 a2 a5 b1 b2 b5 c1 c2 c5 * minor3Nat5 d0 d3 d4 e0 e3 e4 f0 f3 f4) +
     4 * (minor3Nat5 a1 a3 a4 b1 b3 b4 c1 c3 c4 * minor3Nat5 d0 d2 d5 e0 e2 e5 f0 f2 f5) +
     minor3Nat5 a1 a3 a5 b1 b3 b5 c1 c3 c5 * minor3Nat5 d0 d2 d4 e0 e2 e4 f0 f2 f4 +
     4 * (minor3Nat5 a1 a4 a5 b1 b4 b5 c1 c4 c5 * minor3Nat5 d0 d2 d3 e0 e2 e3 f0 f2 f3) +
     minor3Nat5 a2 a3 a4 b2 b3 b4 c2 c3 c4 * minor3Nat5 d0 d1 d5 e0 e1 e5 f0 f1 f5 +
     4 * (minor3Nat5 a2 a3 a5 b2 b3 b5 c2 c3 c5 * minor3Nat5 d0 d1 d4 e0 e1 e4 f0 f1 f4) +
     minor3Nat5 a2 a4 a5 b2 b4 b5 c2 c4 c5 * minor3Nat5 d0 d1 d3 e0 e1 e3 f0 f1 f3 +
     4 * (minor3Nat5 a3 a4 a5 b3 b4 b5 c3 c4 c5 * minor3Nat5 d0 d1 d2 e0 e1 e2 f0 f1 f2)) % 5
  !(tot == 0)

def matOf4N (v0 v1 v2 v3 : Vec4N) : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  Matrix.of fun i m =>
    match i with
    | ⟨0, _⟩ => (vec4NAt v0 m : ZMod 5)
    | ⟨1, _⟩ => (vec4NAt v1 m : ZMod 5)
    | ⟨2, _⟩ => (vec4NAt v2 m : ZMod 5)
    | ⟨3, _⟩ => (vec4NAt v3 m : ZMod 5)

def matOf6N (v0 v1 v2 v3 v4 v5 : Vec6N) : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  Matrix.of fun i m =>
    match i with
    | ⟨0, _⟩ => (vec6NAt v0 m : ZMod 5)
    | ⟨1, _⟩ => (vec6NAt v1 m : ZMod 5)
    | ⟨2, _⟩ => (vec6NAt v2 m : ZMod 5)
    | ⟨3, _⟩ => (vec6NAt v3 m : ZMod 5)
    | ⟨4, _⟩ => (vec6NAt v4 m : ZMod 5)
    | ⟨5, _⟩ => (vec6NAt v5 m : ZMod 5)

lemma four_eq_neg_one_mod5 : (4 : ZMod 5) = -1 := by decide

lemma nat_mod5_ne_zero_cast {n : ℕ} (h : n % 5 ≠ 0) : ((n % 5 : ℕ) : ZMod 5) ≠ 0 := by
  intro hz
  have hval := congr_arg ZMod.val hz
  rw [ZMod.val_natCast, Nat.mod_mod, ZMod.val_zero] at hval
  exact h hval

lemma det4NatMod5Nz_sound (v0 v1 v2 v3 : Vec4N) (h : det4NatMod5Nz v0 v1 v2 v3 = true) :
    (matOf4N v0 v1 v2 v3).det ≠ 0 := by
  dsimp [det4NatMod5Nz] at h
  rw [Bool.not_eq_true', beq_eq_false_iff_ne] at h
  have hnz := nat_mod5_ne_zero_cast h
  rw [det_fin4_eq]
  convert hnz using 1
  dsimp [det4Explicit, matOf4N, vec4NAt]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, four_eq_neg_one_mod5]
  ring

lemma minor3Nat5_cast (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℕ) :
    ((minor3Nat5 a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℕ) : ZMod 5) =
      (a0 : ZMod 5) * ((b1 : ZMod 5) * c2 - (b2 : ZMod 5) * c1) -
      (a1 : ZMod 5) * ((b0 : ZMod 5) * c2 - (b2 : ZMod 5) * c0) +
      (a2 : ZMod 5) * ((b0 : ZMod 5) * c1 - (b1 : ZMod 5) * c0) := by
  dsimp [minor3Nat5]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, four_eq_neg_one_mod5]
  ring

lemma det6NatMod5Nz_sound (v0 v1 v2 v3 v4 v5 : Vec6N)
    (h : det6NatMod5Nz v0 v1 v2 v3 v4 v5 = true) :
    (matOf6N v0 v1 v2 v3 v4 v5).det ≠ 0 := by
  dsimp [det6NatMod5Nz] at h
  rw [Bool.not_eq_true', beq_eq_false_iff_ne] at h
  have hnz := nat_mod5_ne_zero_cast h
  rw [det_fin6_eq]
  convert hnz using 1
  dsimp [det6Explicit, minor3, matOf6N, vec6NAt]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    minor3Nat5_cast, four_eq_neg_one_mod5]
  ring

/-- Build a 3-row strength-4 `ZMod 5` vector array from a column list of triples. -/
def cphf3Of4List (xs : List (Vec4N × Vec4N × Vec4N)) :
    Fin 3 → Fin xs.length → Fin 4 → ZMod 5 :=
  fun l j m =>
    let col := xs.get j
    match l with
    | ⟨0, _⟩ => (vec4NAt col.1 m : ZMod 5)
    | ⟨1, _⟩ => (vec4NAt col.2.1 m : ZMod 5)
    | ⟨2, _⟩ => (vec4NAt col.2.2 m : ZMod 5)

def checkCPHF3Of4Mod5 (xs : List (Vec4N × Vec4N × Vec4N)) : Bool :=
  allChoose4
    (fun c0 c1 c2 c3 =>
      det4NatMod5Nz c0.1 c1.1 c2.1 c3.1 ||
      det4NatMod5Nz c0.2.1 c1.2.1 c2.2.1 c3.2.1 ||
      det4NatMod5Nz c0.2.2 c1.2.2 c2.2.2 c3.2.2)
    xs

theorem checkCPHF3Of4Mod5_sound (xs : List (Vec4N × Vec4N × Vec4N))
    (h : checkCPHF3Of4Mod5 xs = true) :
    IsCPHF (ZMod 5) 3 xs.length 4 (cphf3Of4List xs) := by
  refine isCPHF_of_strictMono _ fun g hg => ?_
  have h01 : g 0 < g 1 := hg (by decide)
  have h12 : g 1 < g 2 := hg (by decide)
  have h23 : g 2 < g 3 := hg (by decide)
  have hsub := allChoose4_sound _ xs h (g 0) (g 1) (g 2) (g 3) h01 h12 h23
  simp only [Bool.or_eq_true] at hsub
  rcases hsub with (h0 | h1) | h2
  · refine ⟨⟨0, by decide⟩, ?_⟩
    have hdet := det4NatMod5Nz_sound (xs.get (g 0)).1 (xs.get (g 1)).1
      (xs.get (g 2)).1 (xs.get (g 3)).1 h0
    have heq : cphfSubmatrix (cphf3Of4List xs) ⟨0, by decide⟩ g =
        matOf4N (xs.get (g 0)).1 (xs.get (g 1)).1 (xs.get (g 2)).1 (xs.get (g 3)).1 := by
      ext i m
      fin_cases i <;> rfl
    rwa [heq]
  · refine ⟨⟨1, by decide⟩, ?_⟩
    have hdet := det4NatMod5Nz_sound (xs.get (g 0)).2.1 (xs.get (g 1)).2.1
      (xs.get (g 2)).2.1 (xs.get (g 3)).2.1 h1
    have heq : cphfSubmatrix (cphf3Of4List xs) ⟨1, by decide⟩ g =
        matOf4N (xs.get (g 0)).2.1 (xs.get (g 1)).2.1 (xs.get (g 2)).2.1 (xs.get (g 3)).2.1 := by
      ext i m
      fin_cases i <;> rfl
    rwa [heq]
  · refine ⟨⟨2, by decide⟩, ?_⟩
    have hdet := det4NatMod5Nz_sound (xs.get (g 0)).2.2 (xs.get (g 1)).2.2
      (xs.get (g 2)).2.2 (xs.get (g 3)).2.2 h2
    have heq : cphfSubmatrix (cphf3Of4List xs) ⟨2, by decide⟩ g =
        matOf4N (xs.get (g 0)).2.2 (xs.get (g 1)).2.2 (xs.get (g 2)).2.2 (xs.get (g 3)).2.2 := by
      ext i m
      fin_cases i <;> rfl
    rwa [heq]

def checkSherwood3Of4 (xs : List (Vec4N × Vec4N × Vec4N)) : Bool :=
  xs.all fun c => (c.1.1 == 1) && (c.2.1.1 == 1) && (c.2.2.1 == 1)

theorem checkSherwood3Of4_sound (xs : List (Vec4N × Vec4N × Vec4N))
    (h : checkSherwood3Of4 xs = true) :
    IsSherwood (cphf3Of4List xs) := by
  intro l j
  have hall := List.all_eq_true.mp h (xs.get j) (List.get_mem xs j)
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  rcases hall with ⟨⟨h0, h1⟩, h2⟩
  rw [List.get_eq_getElem] at h0 h1 h2
  fin_cases l
  · dsimp [cphf3Of4List, vec4NAt]; rw [h0]; rfl
  · dsimp [cphf3Of4List, vec4NAt]; rw [h1]; rfl
  · dsimp [cphf3Of4List, vec4NAt]; rw [h2]; rfl

def cphf2Of6List (xs : List (Vec6N × Vec6N)) :
    Fin 2 → Fin xs.length → Fin 6 → ZMod 5 :=
  fun l j m =>
    let col := xs.get j
    match l with
    | ⟨0, _⟩ => (vec6NAt col.1 m : ZMod 5)
    | ⟨1, _⟩ => (vec6NAt col.2 m : ZMod 5)

def checkCPHF2Of6Mod5 (xs : List (Vec6N × Vec6N)) : Bool :=
  allChoose6
    (fun c0 c1 c2 c3 c4 c5 =>
      det6NatMod5Nz c0.1 c1.1 c2.1 c3.1 c4.1 c5.1 ||
      det6NatMod5Nz c0.2 c1.2 c2.2 c3.2 c4.2 c5.2)
    xs

theorem checkCPHF2Of6Mod5_sound (xs : List (Vec6N × Vec6N))
    (h : checkCPHF2Of6Mod5 xs = true) :
    IsCPHF (ZMod 5) 2 xs.length 6 (cphf2Of6List xs) := by
  refine isCPHF_of_strictMono _ fun g hg => ?_
  have hsub := allChoose6_sound _ xs h (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
    (hg (by decide)) (hg (by decide)) (hg (by decide)) (hg (by decide)) (hg (by decide))
  simp only [Bool.or_eq_true] at hsub
  rcases hsub with h0 | h1
  · refine ⟨⟨0, by decide⟩, ?_⟩
    have hdet := det6NatMod5Nz_sound (xs.get (g 0)).1 (xs.get (g 1)).1 (xs.get (g 2)).1
      (xs.get (g 3)).1 (xs.get (g 4)).1 (xs.get (g 5)).1 h0
    have heq : cphfSubmatrix (cphf2Of6List xs) ⟨0, by decide⟩ g =
        matOf6N (xs.get (g 0)).1 (xs.get (g 1)).1 (xs.get (g 2)).1
          (xs.get (g 3)).1 (xs.get (g 4)).1 (xs.get (g 5)).1 := by
      ext i m
      fin_cases i <;> rfl
    rwa [heq]
  · refine ⟨⟨1, by decide⟩, ?_⟩
    have hdet := det6NatMod5Nz_sound (xs.get (g 0)).2 (xs.get (g 1)).2 (xs.get (g 2)).2
      (xs.get (g 3)).2 (xs.get (g 4)).2 (xs.get (g 5)).2 h1
    have heq : cphfSubmatrix (cphf2Of6List xs) ⟨1, by decide⟩ g =
        matOf6N (xs.get (g 0)).2 (xs.get (g 1)).2 (xs.get (g 2)).2
          (xs.get (g 3)).2 (xs.get (g 4)).2 (xs.get (g 5)).2 := by
      ext i m
      fin_cases i <;> rfl
    rwa [heq]

def checkSherwood2Of6 (xs : List (Vec6N × Vec6N)) : Bool :=
  xs.all fun c => (c.1.1 == 1) && (c.2.1 == 1)

theorem checkSherwood2Of6_sound (xs : List (Vec6N × Vec6N))
    (h : checkSherwood2Of6 xs = true) :
    IsSherwood (cphf2Of6List xs) := by
  intro l j
  have hall := List.all_eq_true.mp h (xs.get j) (List.get_mem xs j)
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  rcases hall with ⟨h0, h1⟩
  rw [List.get_eq_getElem] at h0 h1
  fin_cases l
  · dsimp [cphf2Of6List, vec6NAt]; rw [h0]; rfl
  · dsimp [cphf2Of6List, vec6NAt]; rw [h1]; rfl

/-! ### 1. Full-Ovoid 3-Row `ACM(3, 5)` (`k = 26 = 5^2 + 1`) -/

def acm3Q5Data : List (Vec4N × Vec4N × Vec4N) :=
  [((1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0)),
   ((1, 1, 0, 1), (0, 0, 0, 1), (1, 3, 2, 1)),
   ((1, 2, 0, 4), (1, 0, 4, 2), (1, 4, 3, 2)),
   ((1, 3, 0, 4), (1, 3, 3, 3), (1, 1, 1, 2)),
   ((1, 4, 0, 1), (1, 1, 1, 2), (1, 3, 4, 4)),
   ((1, 0, 1, 2), (1, 1, 4, 4), (1, 3, 1, 3)),
   ((1, 1, 1, 2), (1, 4, 4, 2), (1, 2, 0, 4)),
   ((1, 2, 1, 4), (1, 4, 2, 1), (1, 0, 2, 3)),
   ((1, 3, 1, 3), (1, 3, 1, 3), (1, 1, 0, 1)),
   ((1, 4, 1, 4), (1, 0, 2, 3), (1, 4, 1, 4)),
   ((1, 0, 2, 3), (1, 2, 3, 1), (1, 4, 2, 1)),
   ((1, 1, 2, 2), (1, 1, 0, 1), (1, 2, 4, 3)),
   ((1, 2, 2, 3), (1, 3, 0, 4), (1, 4, 0, 1)),
   ((1, 3, 2, 1), (1, 0, 1, 2), (1, 2, 3, 1)),
   ((1, 4, 2, 1), (1, 2, 4, 3), (0, 0, 0, 1)),
   ((1, 0, 3, 3), (1, 1, 3, 1), (1, 3, 0, 4)),
   ((1, 1, 3, 1), (1, 4, 3, 2), (1, 3, 3, 3)),
   ((1, 2, 3, 1), (1, 4, 1, 4), (1, 2, 1, 4)),
   ((1, 3, 3, 3), (1, 2, 2, 3), (1, 4, 4, 2)),
   ((1, 4, 3, 2), (1, 0, 3, 3), (1, 2, 2, 3)),
   ((1, 0, 4, 2), (1, 3, 4, 4), (1, 0, 3, 3)),
   ((1, 1, 4, 4), (1, 3, 2, 1), (1, 0, 1, 2)),
   ((1, 2, 4, 3), (1, 2, 1, 4), (1, 1, 4, 4)),
   ((1, 3, 4, 4), (1, 2, 0, 4), (1, 1, 3, 1)),
   ((1, 4, 4, 2), (1, 4, 0, 1), (1, 0, 4, 2)),
   ((0, 0, 0, 1), (1, 1, 2, 2), (1, 1, 2, 2))]

/-- Pure-kernel verification of all `C(26, 4) = 14,950` 4-column determinants of `ACM(3, 5)`. -/
theorem acm3_q5_isCPHF :
    IsCPHF (ZMod 5) 3 26 4 (cphf3Of4List acm3Q5Data) :=
  checkCPHF3Of4Mod5_sound acm3Q5Data (by decide)

/-- Induced covering array `CA(1873; 4, 26, 5)` from full-ovoid `ACM(3, 5)`. -/
theorem ca_1873_4_26_5_exists :
    ∃ A : Fin 1873 → Fin 26 → Fin 5, IsCoveringArray 1873 4 26 5 A := by
  have h := cphf_to_ca (ZMod 5) (s := 3) (cphf3Of4List acm3Q5Data) acm3_q5_isCPHF
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  rw [hcard] at h
  exact h

/-! ### 2. Tangent-Plane Sherwoodized `SCPHF(3; 25, 5, 4)` (`k = 25 = 5^2`) -/

def scphf3Q5K25Data : List (Vec4N × Vec4N × Vec4N) :=
  [((1, 0, 0, 0), (1, 3, 1, 3), (1, 3, 1, 3)),
   ((1, 1, 0, 1), (1, 0, 0, 0), (1, 3, 0, 4)),
   ((1, 2, 0, 4), (1, 2, 3, 1), (1, 4, 3, 2)),
   ((1, 3, 0, 4), (1, 4, 1, 4), (1, 3, 3, 3)),
   ((1, 4, 0, 1), (1, 3, 3, 3), (1, 0, 1, 2)),
   ((1, 0, 1, 2), (1, 1, 1, 2), (1, 1, 2, 2)),
   ((1, 1, 1, 2), (1, 1, 3, 1), (1, 3, 2, 1)),
   ((1, 2, 1, 4), (1, 2, 0, 4), (1, 4, 0, 1)),
   ((1, 3, 1, 3), (1, 1, 2, 2), (1, 4, 4, 2)),
   ((1, 4, 1, 4), (1, 4, 0, 1), (1, 1, 4, 4)),
   ((1, 0, 2, 3), (1, 0, 2, 3), (1, 2, 0, 4)),
   ((1, 1, 2, 2), (1, 4, 4, 2), (1, 2, 4, 3)),
   ((1, 2, 2, 3), (1, 4, 2, 1), (1, 0, 4, 2)),
   ((1, 3, 2, 1), (1, 0, 3, 3), (1, 0, 2, 3)),
   ((1, 4, 2, 1), (1, 2, 4, 3), (1, 0, 0, 0)),
   ((1, 0, 3, 3), (1, 2, 2, 3), (1, 4, 2, 1)),
   ((1, 1, 3, 1), (1, 4, 3, 2), (1, 4, 1, 4)),
   ((1, 2, 3, 1), (1, 1, 4, 4), (1, 3, 4, 4)),
   ((1, 3, 3, 3), (1, 1, 0, 1), (1, 1, 3, 1)),
   ((1, 4, 3, 2), (1, 2, 1, 4), (1, 1, 0, 1)),
   ((1, 0, 4, 2), (1, 0, 1, 2), (1, 2, 1, 4)),
   ((1, 1, 4, 4), (1, 3, 0, 4), (1, 0, 3, 3)),
   ((1, 2, 4, 3), (1, 3, 4, 4), (1, 1, 1, 2)),
   ((1, 3, 4, 4), (1, 3, 2, 1), (1, 2, 2, 3)),
   ((1, 4, 4, 2), (1, 0, 4, 2), (1, 2, 3, 1))]

theorem scphf3_q5_k25_isCPHF :
    IsCPHF (ZMod 5) 3 25 4 (cphf3Of4List scphf3Q5K25Data) :=
  checkCPHF3Of4Mod5_sound scphf3Q5K25Data (by decide)

theorem scphf3_q5_k25_isSherwood :
    IsSherwood (cphf3Of4List scphf3Q5K25Data) :=
  checkSherwood3Of4_sound scphf3Q5K25Data (by decide)

/-- Induced Sherwood covering array `CA(1865; 4, 25, 5)` (`3 * 5^4 - 2 * 5 = 1865`). -/
theorem ca_1865_4_25_5_exists :
    ∃ A : Fin 1865 → Fin 25 → Fin 5, IsCoveringArray 1865 4 25 5 A := by
  have h := sherwood_cphf_to_ca (ZMod 5) (s := 3) (cphf3Of4List scphf3Q5K25Data)
    scphf3_q5_k25_isCPHF scphf3_q5_k25_isSherwood
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  rw [hcard] at h
  exact h

/-- Symbol-fused covering array `CA(1863; 4, 25, 4)` (`1865 - 2 = 1863`). -/
theorem ca_1863_4_25_4_exists :
    ∃ B : Fin 1863 → Fin 25 → Fin 4, IsCoveringArray 1863 4 25 4 B := by
  obtain ⟨A, hA⟩ := ca_1865_4_25_5_exists
  exact ca_symbol_fusion (by decide : 2 ≤ 4) (by decide : 2 ≤ 4) A hA

/-! ### 3. Two-Row Centralizer Normal-Rational-Curve `SCPHF(2; 12, 5, 6)` (`t = 6`) -/

def scphf2Q5K12T6Data : List (Vec6N × Vec6N) :=
  [((1, 1, 3, 3, 3, 1), (1, 3, 4, 3, 4, 3)),
   ((1, 2, 0, 2, 3, 4), (1, 2, 2, 1, 3, 4)),
   ((1, 4, 3, 1, 1, 0), (1, 3, 2, 2, 2, 0)),
   ((1, 4, 0, 0, 0, 4), (1, 4, 0, 1, 0, 4)),
   ((1, 0, 3, 1, 1, 4), (1, 0, 4, 4, 4, 1)),
   ((1, 4, 0, 3, 2, 2), (1, 3, 1, 2, 4, 4)),
   ((1, 3, 3, 1, 2, 2), (1, 3, 3, 1, 3, 0)),
   ((1, 4, 0, 2, 1, 2), (1, 1, 4, 0, 0, 1)),
   ((1, 4, 3, 4, 3, 4), (1, 4, 0, 4, 2, 3)),
   ((1, 1, 0, 4, 2, 0), (1, 0, 1, 0, 2, 2)),
   ((1, 3, 3, 0, 0, 4), (1, 2, 4, 2, 3, 1)),
   ((1, 0, 0, 4, 2, 3), (1, 4, 2, 0, 2, 1))]

/-- Pure-kernel verification of all `C(12, 6) = 924` 6-column determinants of `SCPHF(2; 12, 5, 6)`. -/
theorem scphf2_q5_k12_t6_isCPHF :
    IsCPHF (ZMod 5) 2 12 6 (cphf2Of6List scphf2Q5K12T6Data) :=
  checkCPHF2Of6Mod5_sound scphf2Q5K12T6Data (by decide)

theorem scphf2_q5_k12_t6_isSherwood :
    IsSherwood (cphf2Of6List scphf2Q5K12T6Data) :=
  checkSherwood2Of6_sound scphf2Q5K12T6Data (by decide)

/-- Induced strength-6 Sherwood covering array `CA(31245; 6, 12, 5)` (`2 * (5^6 - 5) + 5 = 31245`). -/
theorem ca_31245_6_12_5_exists :
    ∃ A : Fin 31245 → Fin 12 → Fin 5, IsCoveringArray 31245 6 12 5 A := by
  have h := sherwood_cphf_to_ca (ZMod 5) (s := 5) (cphf2Of6List scphf2Q5K12T6Data)
    scphf2_q5_k12_t6_isCPHF scphf2_q5_k12_t6_isSherwood
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  rw [hcard] at h
  exact h

end OvoidCphfCa
