import OMAStatements.S_mo_503900
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Proof of mo-503900

Complete Lean 4 proof for problem `mo-503900`:
1. Yoneda mapping cone differential `d_Cone² = 0`, chain-map equations for Seidel's `Φ¹` and `Ψ¹`,
   and cocycle property of the three cyclic Massey products `M₀, M₁, M₂`.
2. Seidel's Lemma 3.7: Massey product unit criterion implies `Φ¹` is a quasi-isomorphism on every
   Yoneda test object `X` and every degree `k : ℤ`.
3. Sharp necessity of `μ³`: explicit 3-object `A_∞`-categories `A₀, A₁` over any nontrivial
   commutative ring `R` with identical `(Ob, Hom, μ¹, μ², e)` and identical triangle data
   `(c₁, c₂, c₃, h₁, h₂, h₃)` having opposite exactness outcomes solely due to `μ³`.
-/

namespace OMA.P_mo_503900

open OMA.S_mo_503900

section SignAndLinearity

variable {R : Type*} [CommRing R]

private lemma sgn_zero : sgn R 0 = 1 := by simp [sgn]

private lemma sgn_neg_one : sgn R (-1) = -1 := by simp [sgn]

private lemma sgn_sq (k : ℤ) : sgn R k * sgn R k = 1 := by
  unfold sgn
  split_ifs <;> ring

private lemma sgn_mul (a b : ℤ) : sgn R (a + b) = sgn R a * sgn R b := by
  unfold sgn
  have h1 : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
  have h2 : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
  rcases h1 with ha | ha <;> rcases h2 with hb | hb
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 1 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 1 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]

private lemma sgn_add_neg_one (k : ℤ) : sgn R (k + -1) = -sgn R k := by
  rw [sgn_mul, sgn_neg_one]
  ring

private lemma sgn_add_zero (k : ℤ) : sgn R (k + 0) = sgn R k := by simp

variable {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
  [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]

private lemma μ₁_zero (A : AInfCat R Ob Hom) {X Y : Ob} {k l : ℤ} (hl : l = k + 1) :
    A.μ₁ hl (0 : Hom X Y k) = 0 := by
  have h := A.μ₁_smul hl (0 : R) (0 : Hom X Y k)
  simpa using h

private lemma μ₁_neg (A : AInfCat R Ob Hom) {X Y : Ob} {k l : ℤ} (hl : l = k + 1)
    (a : Hom X Y k) : A.μ₁ hl (-a) = -A.μ₁ hl a := by
  have h := A.μ₁_smul hl (-1 : R) a
  simpa using h

private lemma μ₁_sub (A : AInfCat R Ob Hom) {X Y : Ob} {k l : ℤ} (hl : l = k + 1)
    (a b : Hom X Y k) : A.μ₁ hl (a - b) = A.μ₁ hl a - A.μ₁ hl b := by
  rw [sub_eq_add_neg, A.μ₁_add, μ₁_neg, ← sub_eq_add_neg]

private lemma μ₂_zero_left (A : AInfCat R Ob Hom) {X Y Z : Ob} {k₂ k₁ l : ℤ} (hl : l = k₂ + k₁)
    (b : Hom X Y k₁) : A.μ₂ hl (0 : Hom Y Z k₂) b = 0 := by
  have h := A.μ₂_smul_left hl (0 : R) (0 : Hom Y Z k₂) b
  simpa using h

private lemma μ₂_zero_right (A : AInfCat R Ob Hom) {X Y Z : Ob} {k₂ k₁ l : ℤ} (hl : l = k₂ + k₁)
    (a : Hom Y Z k₂) : A.μ₂ hl a (0 : Hom X Y k₁) = 0 := by
  have h := A.μ₂_smul_right hl (0 : R) a (0 : Hom X Y k₁)
  simpa using h

private lemma μ₂_neg_left (A : AInfCat R Ob Hom) {X Y Z : Ob} {k₂ k₁ l : ℤ} (hl : l = k₂ + k₁)
    (a : Hom Y Z k₂) (b : Hom X Y k₁) : A.μ₂ hl (-a) b = -A.μ₂ hl a b := by
  have h := A.μ₂_smul_left hl (-1 : R) a b
  simpa using h

private lemma μ₂_neg_right (A : AInfCat R Ob Hom) {X Y Z : Ob} {k₂ k₁ l : ℤ} (hl : l = k₂ + k₁)
    (a : Hom Y Z k₂) (b : Hom X Y k₁) : A.μ₂ hl a (-b) = -A.μ₂ hl a b := by
  have h := A.μ₂_smul_right hl (-1 : R) a b
  simpa using h

private lemma μ₂_sub_left (A : AInfCat R Ob Hom) {X Y Z : Ob} {k₂ k₁ l : ℤ} (hl : l = k₂ + k₁)
    (a b : Hom Y Z k₂) (c : Hom X Y k₁) : A.μ₂ hl (a - b) c = A.μ₂ hl a c - A.μ₂ hl b c := by
  rw [sub_eq_add_neg, A.μ₂_add_left, μ₂_neg_left, ← sub_eq_add_neg]

private lemma μ₃_zero₁ (A : AInfCat R Ob Hom) {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ}
    (hl : l = k₃ + k₂ + k₁ - 1) (b : Hom X Y k₂) (c : Hom W X k₁) :
    A.μ₃ hl (0 : Hom Y Z k₃) b c = 0 := by
  have h := A.μ₃_smul₁ hl (0 : R) (0 : Hom Y Z k₃) b c
  simpa using h

private lemma μ₃_zero₂ (A : AInfCat R Ob Hom) {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ}
    (hl : l = k₃ + k₂ + k₁ - 1) (a : Hom Y Z k₃) (c : Hom W X k₁) :
    A.μ₃ hl a (0 : Hom X Y k₂) c = 0 := by
  have h := A.μ₃_smul₂ hl (0 : R) a (0 : Hom X Y k₂) c
  simpa using h

private lemma μ₃_zero₃ (A : AInfCat R Ob Hom) {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ}
    (hl : l = k₃ + k₂ + k₁ - 1) (a : Hom Y Z k₃) (b : Hom X Y k₂) :
    A.μ₃ hl a b (0 : Hom W X k₁) = 0 := by
  have h := A.μ₃_smul₃ hl (0 : R) a b (0 : Hom W X k₁)
  simpa using h

private lemma μ₃_neg₁ (A : AInfCat R Ob Hom) {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ}
    (hl : l = k₃ + k₂ + k₁ - 1) (a : Hom Y Z k₃) (b : Hom X Y k₂) (c : Hom W X k₁) :
    A.μ₃ hl (-a) b c = -A.μ₃ hl a b c := by
  have h := A.μ₃_smul₁ hl (-1 : R) a b c
  simpa using h

private lemma μ₃_neg₂ (A : AInfCat R Ob Hom) {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ}
    (hl : l = k₃ + k₂ + k₁ - 1) (a : Hom Y Z k₃) (b : Hom X Y k₂) (c : Hom W X k₁) :
    A.μ₃ hl a (-b) c = -A.μ₃ hl a b c := by
  have h := A.μ₃_smul₂ hl (-1 : R) a b c
  simpa using h

private lemma μ₃_neg₃ (A : AInfCat R Ob Hom) {W X Y Z : Ob} {k₃ k₂ k₁ l : ℤ}
    (hl : l = k₃ + k₂ + k₁ - 1) (a : Hom Y Z k₃) (b : Hom X Y k₂) (c : Hom W X k₁) :
    A.μ₃ hl a b (-c) = -A.μ₃ hl a b c := by
  have h := A.μ₃_smul₃ hl (-1 : R) a b c
  simpa using h

private lemma μ₄_zero₁ (A : AInfCat R Ob Hom) {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ l : ℤ}
    (hl : l = k₄ + k₃ + k₂ + k₁ - 2) (b : Hom X Y k₃) (c : Hom W X k₂) (d : Hom V W k₁) :
    A.μ₄ hl (0 : Hom Y Z k₄) b c d = 0 := by
  have h := A.μ₄_smul₁ hl (0 : R) (0 : Hom Y Z k₄) b c d
  simpa using h

private lemma μ₄_zero₂ (A : AInfCat R Ob Hom) {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ l : ℤ}
    (hl : l = k₄ + k₃ + k₂ + k₁ - 2) (a : Hom Y Z k₄) (c : Hom W X k₂) (d : Hom V W k₁) :
    A.μ₄ hl a (0 : Hom X Y k₃) c d = 0 := by
  have h := A.μ₄_smul₂ hl (0 : R) a (0 : Hom X Y k₃) c d
  simpa using h

private lemma μ₄_zero₃ (A : AInfCat R Ob Hom) {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ l : ℤ}
    (hl : l = k₄ + k₃ + k₂ + k₁ - 2) (a : Hom Y Z k₄) (b : Hom X Y k₃) (d : Hom V W k₁) :
    A.μ₄ hl a b (0 : Hom W X k₂) d = 0 := by
  have h := A.μ₄_smul₃ hl (0 : R) a b (0 : Hom W X k₂) d
  simpa using h

private lemma μ₄_zero₄ (A : AInfCat R Ob Hom) {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ l : ℤ}
    (hl : l = k₄ + k₃ + k₂ + k₁ - 2) (a : Hom Y Z k₄) (b : Hom X Y k₃) (c : Hom W X k₂) :
    A.μ₄ hl a b c (0 : Hom V W k₁) = 0 := by
  have h := A.μ₄_smul₄ hl (0 : R) a b c (0 : Hom V W k₁)
  simpa using h

private lemma μ₂_left_cohom_unit (A : AInfCat R Ob Hom) {X Y : Ob} {k : ℤ}
    {M : Hom Y Y 0} {b : Hom Y Y (-1)}
    (hM : M - A.e Y = A.μ₁ (by omega) b)
    (a : Hom X Y k) (ha : A.μ₁ rfl a = 0) :
    ∃ w : Hom X Y (k - 1),
      sgn R (k - 1) • A.μ₂ (by omega : k = 0 + k) M a + a = A.μ₁ (by omega : k = (k - 1) + 1) w := by
  obtain ⟨u, hu⟩ := A.e_left_unit a ha
  have hst := A.stasheff₂ (l := k) (by omega) b a
  rw [ha, μ₂_zero_right, add_zero] at hst
  have hmul : A.μ₂ (by omega : k = 0 + k) (A.μ₁ (by omega : (0 : ℤ) = (-1) + 1) b) a =
      A.μ₁ (by omega : k = (k - 1) + 1) (-sgn R (k - 1) • A.μ₂ (by omega : k - 1 = (-1) + k) b a) := by
    have h1 := congrArg (fun z => (-sgn R (k - 1)) • z) hst
    simp only [smul_add, smul_zero, smul_smul, neg_mul, sgn_sq, neg_smul, one_smul] at h1
    rw [← neg_add] at h1
    have h2 := eq_neg_of_add_eq_zero_right (neg_eq_zero.mp h1)
    rw [A.μ₁_smul, neg_smul]
    have hcast : ∀ (m : ℤ) (hm : m = (-1) + k) (hl : k = m + 1),
        A.μ₁ hl (A.μ₂ hm b a) = A.μ₁ (by omega : k = ((-1) + k) + 1) (A.μ₂ rfl b a) := by
      intro m hm hl; subst hm; rfl
    rw [hcast (k - 1) (by omega) (by omega)]
    exact h2
  have hbase : A.μ₂ (by omega : k = 0 + k) M a + sgn R (k - 1) • a =
      A.μ₁ (by omega : k = (k - 1) + 1) (u + (-sgn R (k - 1)) • A.μ₂ (by omega : k - 1 = (-1) + k) b a) := by
    have hMe : A.μ₂ (by omega : k = 0 + k) M a =
        A.μ₂ (by omega : k = 0 + k) (A.e Y) a +
        A.μ₂ (by omega : k = 0 + k) (A.μ₁ (by omega : (0 : ℤ) = (-1) + 1) b) a := by
      have hsub := μ₂_sub_left A (by omega : k = 0 + k) M (A.e Y) a
      rw [hM] at hsub
      exact eq_add_of_sub_eq' hsub.symm
    rw [A.μ₁_add, hMe, hmul, ← hu]
    abel
  refine ⟨sgn R (k - 1) • (u + (-sgn R (k - 1)) • A.μ₂ (by omega : k - 1 = (-1) + k) b a), ?_⟩
  rw [A.μ₁_smul, ← hbase, smul_add, smul_smul, sgn_sq, one_smul]

private lemma μ₂_left_cohom_unit_deg (A : AInfCat R Ob Hom) {X Y : Ob} {k k' : ℤ}
    (hk : k = k' + 1) {M : Hom Y Y 0} {b : Hom Y Y (-1)}
    (hM : M - A.e Y = A.μ₁ (by omega) b)
    (a : Hom X Y k) (ha : A.μ₁ rfl a = 0) :
    ∃ w : Hom X Y k',
      sgn R k' • A.μ₂ (by omega : k = 0 + k) M a + a = A.μ₁ hk w := by
  obtain ⟨w, hw⟩ := μ₂_left_cohom_unit A hM a ha
  have hkk : k - 1 = k' := by omega
  subst hkk
  exact ⟨w, hw⟩

private lemma μ₁_eq_of_heq (A : AInfCat R Ob Hom) {X Y : Ob} {k k' l : ℤ}
    (hdeg : k = k') (hl : l = k + 1) (x : Hom X Y k) (x' : Hom X Y k') (hx : HEq x x') :
    A.μ₁ hl x = A.μ₁ (hdeg ▸ hl) x' := by
  subst hdeg; cases hx; rfl

private lemma μ₂_eq_of_heq (A : AInfCat R Ob Hom) {X Y Z : Ob} {k₂ k₁ k₁' l : ℤ}
    (hdeg : k₁ = k₁') (hl : l = k₂ + k₁) (x : Hom Y Z k₂)
    (y : Hom X Y k₁) (y' : Hom X Y k₁') (hy : HEq y y') :
    A.μ₂ hl x y = A.μ₂ (hdeg ▸ hl) x y' := by
  subst hdeg; cases hy; rfl

private lemma μ₃_eq_of_heq (A : AInfCat R Ob Hom) {W X Y Z : Ob} {k₃ k₂ k₁ k₁' l : ℤ}
    (hdeg : k₁ = k₁') (hl : l = k₃ + k₂ + k₁ - 1) (x₃ : Hom Y Z k₃) (x₂ : Hom X Y k₂)
    (y : Hom W X k₁) (y' : Hom W X k₁') (hy : HEq y y') :
    A.μ₃ hl x₃ x₂ y = A.μ₃ (hdeg ▸ hl) x₃ x₂ y' := by
  subst hdeg; cases hy; rfl

private lemma μ₁_heq (A : AInfCat R Ob Hom) {X Y : Ob} {k l₁ l₂ : ℤ}
    (h : l₁ = l₂) (hl₁ : l₁ = k + 1) (x : Hom X Y k) :
    HEq (A.μ₁ hl₁ x) (A.μ₁ (h ▸ hl₁) x) := by
  subst h; rfl

private lemma μ₂_heq (A : AInfCat R Ob Hom) {X Y Z : Ob} {k₂ k₁ l₁ l₂ : ℤ}
    (h : l₁ = l₂) (hl₁ : l₁ = k₂ + k₁) (x : Hom Y Z k₂) (y : Hom X Y k₁) :
    HEq (A.μ₂ hl₁ x y) (A.μ₂ (h ▸ hl₁) x y) := by
  subst h; rfl

private lemma neg_heq {X Y : Ob} {k₁ k₂ : ℤ}
    (h : k₁ = k₂) (x : Hom X Y k₁) (y : Hom X Y k₂) (hxy : HEq x y) :
    HEq (-x) (-y) := by
  subst h; cases hxy; rfl

private lemma μ₃_heq (A : AInfCat R Ob Hom) {W X Y Z : Ob} {k₃ k₂ k₁ l₁ l₂ : ℤ}
    (h : l₁ = l₂) (hl₁ : l₁ = k₃ + k₂ + k₁ - 1) (x₃ : Hom Y Z k₃) (x₂ : Hom X Y k₂) (x₁ : Hom W X k₁) :
    HEq (A.μ₃ hl₁ x₃ x₂ x₁) (A.μ₃ (h ▸ hl₁) x₃ x₂ x₁) := by
  subst h; rfl

private lemma μ₄_heq (A : AInfCat R Ob Hom) {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ l₁ l₂ : ℤ}
    (h : l₁ = l₂) (hl₁ : l₁ = k₄ + k₃ + k₂ + k₁ - 2)
    (x₄ : Hom Y Z k₄) (x₃ : Hom X Y k₃) (x₂ : Hom W X k₂) (x₁ : Hom V W k₁) :
    HEq (A.μ₄ hl₁ x₄ x₃ x₂ x₁) (A.μ₄ (h ▸ hl₁) x₄ x₃ x₂ x₁) := by
  subst h; rfl

private lemma μ₁_μ₂_deg (A : AInfCat R Ob Hom) {X Y Z : Ob} {k₂ k₁ m l : ℤ}
    (hm : m = k₂ + k₁) (hl : l = m + 1) (x : Hom Y Z k₂) (y : Hom X Y k₁) :
    A.μ₁ hl (A.μ₂ hm x y) = A.μ₁ (by omega) (A.μ₂ rfl x y) :=
  μ₁_eq_of_heq A hm hl (A.μ₂ hm x y) (A.μ₂ rfl x y) (μ₂_heq A hm hm x y)

private lemma μ₁_μ₃_deg (A : AInfCat R Ob Hom) {W X Y Z : Ob} {k₃ k₂ k₁ m l : ℤ}
    (hm : m = k₃ + k₂ + k₁ - 1) (hl : l = m + 1) (x₃ : Hom Y Z k₃) (x₂ : Hom X Y k₂) (x₁ : Hom W X k₁) :
    A.μ₁ hl (A.μ₃ hm x₃ x₂ x₁) = A.μ₁ (by omega) (A.μ₃ rfl x₃ x₂ x₁) :=
  μ₁_eq_of_heq A hm hl (A.μ₃ hm x₃ x₂ x₁) (A.μ₃ rfl x₃ x₂ x₁) (μ₃_heq A hm hm x₃ x₂ x₁)

private lemma μ₁_μ₄_deg (A : AInfCat R Ob Hom) {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ m l : ℤ}
    (hm : m = k₄ + k₃ + k₂ + k₁ - 2) (hl : l = m + 1)
    (x₄ : Hom Y Z k₄) (x₃ : Hom X Y k₃) (x₂ : Hom W X k₂) (x₁ : Hom V W k₁) :
    A.μ₁ hl (A.μ₄ hm x₄ x₃ x₂ x₁) = A.μ₁ (by omega) (A.μ₄ rfl x₄ x₃ x₂ x₁) :=
  μ₁_eq_of_heq A hm hl (A.μ₄ hm x₄ x₃ x₂ x₁) (A.μ₄ rfl x₄ x₃ x₂ x₁) (μ₄_heq A hm hm x₄ x₃ x₂ x₁)

private lemma μ₂_μ₂_deg (A : AInfCat R Ob Hom) {W X Y Z : Ob} {k₃ k₂ k₁ m l : ℤ}
    (hm : m = k₂ + k₁) (hl : l = k₃ + m) (x₃ : Hom Y Z k₃) (x₂ : Hom X Y k₂) (x₁ : Hom W X k₁) :
    A.μ₂ hl x₃ (A.μ₂ hm x₂ x₁) = A.μ₂ (by omega) x₃ (A.μ₂ rfl x₂ x₁) :=
  μ₂_eq_of_heq A hm hl x₃ (A.μ₂ hm x₂ x₁) (A.μ₂ rfl x₂ x₁) (μ₂_heq A hm hm x₂ x₁)

private lemma μ₂_μ₃_deg (A : AInfCat R Ob Hom) {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ m l : ℤ}
    (hm : m = k₃ + k₂ + k₁ - 1) (hl : l = k₄ + m)
    (x₄ : Hom Y Z k₄) (x₃ : Hom X Y k₃) (x₂ : Hom W X k₂) (x₁ : Hom V W k₁) :
    A.μ₂ hl x₄ (A.μ₃ hm x₃ x₂ x₁) = A.μ₂ (by omega) x₄ (A.μ₃ rfl x₃ x₂ x₁) :=
  μ₂_eq_of_heq A hm hl x₄ (A.μ₃ hm x₃ x₂ x₁) (A.μ₃ rfl x₃ x₂ x₁) (μ₃_heq A hm hm x₃ x₂ x₁)

private lemma μ₃_μ₂_deg (A : AInfCat R Ob Hom) {V W X Y Z : Ob} {k₄ k₃ k₂ k₁ m l : ℤ}
    (hm : m = k₂ + k₁) (hl : l = k₄ + k₃ + m - 1)
    (x₄ : Hom Y Z k₄) (x₃ : Hom X Y k₃) (x₂ : Hom W X k₂) (x₁ : Hom V W k₁) :
    A.μ₃ hl x₄ x₃ (A.μ₂ hm x₂ x₁) = A.μ₃ (by omega) x₄ x₃ (A.μ₂ rfl x₂ x₁) :=
  μ₃_eq_of_heq A hm hl x₄ x₃ (A.μ₂ hm x₂ x₁) (A.μ₂ rfl x₂ x₁) (μ₂_heq A hm hm x₂ x₁)

end SignAndLinearity

section Part1And2

variable {R : Type} [CommRing R] {Ob : Type} {Hom : Ob → Ob → ℤ → Type}
  [∀ X Y k, AddCommGroup (Hom X Y k)] [∀ X Y k, Module R (Hom X Y k)]

private lemma coneDiff_sq (A : AInfCat R Ob Hom) (T : TriangleData A)
    (X : Ob) (k : ℤ) (c : ConeObj T X k) :
    coneDiff T (by omega : k + 2 = (k + 1) + 1) (coneDiff T rfl c) = (0, 0) := by
  ext
  · exact A.stasheff₁ (by omega) c.1
  · simp only [coneDiff, A.μ₁_add]
    have h1 : A.μ₁ (by omega : k + 2 = (k + 1) + 1) (A.μ₁ rfl c.2) = 0 := A.stasheff₁ (by omega) c.2
    have h2 := A.stasheff₂ (l := k + 2) (by omega) T.c₁ c.1
    rw [T.μ₁_c₁, μ₂_zero_left, smul_zero, add_zero] at h2
    rw [h1, zero_add, μ₁_μ₂_deg A _ _ T.c₁ c.1]
    exact h2

private lemma coneMap_chain (A : AInfCat R Ob Hom) (T : TriangleData A)
    (X : Ob) (k : ℤ) (c : ConeObj T X k) :
    A.μ₁ rfl (coneMap T c) + coneMap T (coneDiff T rfl c) = 0 := by
  simp only [coneMap, coneDiff, A.μ₁_add, A.μ₂_add_right]
  have h2_c2 := A.stasheff₂ (l := k + 1) (by omega) T.c₂ c.2
  rw [T.μ₁_c₂, μ₂_zero_left, smul_zero, add_zero] at h2_c2
  have h2_h1 := A.stasheff₂ (l := k + 1) (by omega) T.h₁ c.1
  have hdh1 : A.μ₁ (by omega : (0 : ℤ) = (-1) + 1) T.h₁ = -A.μ₂ (by omega) T.c₂ T.c₁ :=
    eq_neg_of_add_eq_zero_left T.dh₁
  rw [show A.μ₁ rfl T.h₁ = -A.μ₂ rfl T.c₂ T.c₁ from hdh1, μ₂_neg_left, smul_neg] at h2_h1
  have h3 := A.stasheff₃ (l := k + 1) (by omega) T.c₂ T.c₁ c.1
  rw [T.μ₁_c₁, T.μ₁_c₂, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero, add_zero, add_zero] at h3
  have hsum : (A.μ₁ (l := k + 1) (by omega) (A.μ₂ rfl T.c₂ c.2) + A.μ₂ (by omega) T.c₂ (A.μ₁ rfl c.2)) +
      (A.μ₁ (by omega) (A.μ₂ rfl T.h₁ c.1) + A.μ₂ (by omega) T.h₁ (A.μ₁ rfl c.1) +
        -(sgn R (k + 1 - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₂ T.c₁) c.1)) +
      (A.μ₁ (by omega) (A.μ₃ rfl T.c₂ T.c₁ c.1) + A.μ₃ (by omega) T.c₂ T.c₁ (A.μ₁ rfl c.1) +
        A.μ₂ (by omega) T.c₂ (A.μ₂ rfl T.c₁ c.1) +
        sgn R (k + 1 - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₂ T.c₁) c.1) = 0 := by
    rw [h2_c2, h2_h1, h3, zero_add, zero_add]
  rw [μ₁_μ₂_deg A _ _ T.c₂ c.2, μ₁_μ₂_deg A _ _ T.h₁ c.1,
    μ₁_μ₃_deg A _ _ T.c₂ T.c₁ c.1, μ₂_μ₂_deg A _ _ T.c₂ T.c₁ c.1]
  rw [← hsum]
  abel

private lemma coneInv_chain (A : AInfCat R Ob Hom) (T : TriangleData A)
    (X : Ob) (k : ℤ) (a₂ : Hom X T.Y₂ k) :
    (coneDiff T rfl (coneInv T a₂)).1 + (coneInv T (A.μ₁ rfl a₂)).1 = 0 ∧
    (coneDiff T rfl (coneInv T a₂)).2 + (coneInv T (A.μ₁ rfl a₂)).2 = 0 := by
  constructor
  · simp only [coneDiff, coneInv]
    have h2 := A.stasheff₂ (l := (k + 1) + 1) (by omega) T.c₃ a₂
    rw [T.μ₁_c₃, μ₂_zero_left, smul_zero, add_zero] at h2
    rw [μ₁_μ₂_deg A _ _ T.c₃ a₂]
    exact h2
  · simp only [coneDiff, coneInv, A.μ₁_add]
    have h2 := A.stasheff₂ (l := k + 1) (by omega) T.h₂ a₂
    have hdh2 : A.μ₁ rfl T.h₂ = -A.μ₂ (by omega) T.c₁ T.c₃ := eq_neg_of_add_eq_zero_left T.dh₂
    rw [hdh2, μ₂_neg_left, smul_neg] at h2
    have h3 := A.stasheff₃ (l := k + 1) (by omega) T.c₁ T.c₃ a₂
    rw [T.μ₁_c₃, T.μ₁_c₁, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero, add_zero, add_zero] at h3
    have hsum : (A.μ₁ (l := k + 1) (by omega) (A.μ₂ rfl T.h₂ a₂) + A.μ₂ (by omega) T.h₂ (A.μ₁ rfl a₂) +
        -(sgn R (k - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₁ T.c₃) a₂)) +
      (A.μ₁ (by omega) (A.μ₃ rfl T.c₁ T.c₃ a₂) + A.μ₃ (by omega) T.c₁ T.c₃ (A.μ₁ rfl a₂) +
        A.μ₂ (by omega) T.c₁ (A.μ₂ rfl T.c₃ a₂) +
        sgn R (k - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₁ T.c₃) a₂) = 0 := by
      rw [h2, h3, zero_add]
    rw [μ₁_μ₂_deg A _ _ T.h₂ a₂, μ₁_μ₃_deg A _ _ T.c₁ T.c₃ a₂, μ₂_μ₂_deg A _ _ T.c₁ T.c₃ a₂]
    rw [← hsum]
    abel

private lemma massey0_cocycle (A : AInfCat R Ob Hom) (T : TriangleData A) :
    A.μ₁ rfl (massey0 T) = 0 := by
  simp only [massey0, A.μ₁_add]
  have h1 := A.stasheff₂ (l := 1) (by omega) T.c₃ T.h₁
  have hdh1 : A.μ₁ rfl T.h₁ = -A.μ₂ rfl T.c₂ T.c₁ := eq_neg_of_add_eq_zero_left T.dh₁
  rw [T.μ₁_c₃, μ₂_zero_left, smul_zero, add_zero, hdh1, μ₂_neg_right] at h1
  have h2 := A.stasheff₂ (l := 1) (by omega) T.h₃ T.c₁
  have hdh3 : A.μ₁ rfl T.h₃ = -A.μ₂ rfl T.c₃ T.c₂ := eq_neg_of_add_eq_zero_left T.dh₃
  rw [T.μ₁_c₁, μ₂_zero_right, add_zero, hdh3, μ₂_neg_left, smul_neg,
    show (0 : ℤ) - 1 = -1 by omega, sgn_neg_one, neg_smul, one_smul, neg_neg] at h2
  have h3 := A.stasheff₃ (l := 1) (by omega) T.c₃ T.c₂ T.c₁
  rw [T.μ₁_c₁, T.μ₁_c₂, T.μ₁_c₃, μ₃_zero₃, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero,
    add_zero, add_zero, add_zero, show (0 : ℤ) - 1 = -1 by omega, sgn_neg_one, neg_smul, one_smul] at h3
  have hsum : (A.μ₁ (l := 1) (by omega) (A.μ₂ rfl T.c₃ T.h₁) + -A.μ₂ (by omega) T.c₃ (A.μ₂ rfl T.c₂ T.c₁)) +
      (A.μ₁ (by omega) (A.μ₂ rfl T.h₃ T.c₁) + A.μ₂ (by omega) (A.μ₂ rfl T.c₃ T.c₂) T.c₁) +
      (A.μ₁ (by omega) (A.μ₃ rfl T.c₃ T.c₂ T.c₁) + A.μ₂ (by omega) T.c₃ (A.μ₂ rfl T.c₂ T.c₁) +
        -A.μ₂ (by omega) (A.μ₂ rfl T.c₃ T.c₂) T.c₁) = 0 := by
    rw [h1, h2, h3, zero_add, zero_add]
  rw [← hsum]
  abel

private lemma massey1_cocycle (A : AInfCat R Ob Hom) (T : TriangleData A) :
    A.μ₁ rfl (massey1 T) = 0 := by
  simp only [massey1, A.μ₁_add]
  have h1 := A.stasheff₂ (l := 1) (by omega) T.c₁ T.h₃
  have hdh3 : A.μ₁ rfl T.h₃ = -A.μ₂ rfl T.c₃ T.c₂ := eq_neg_of_add_eq_zero_left T.dh₃
  rw [T.μ₁_c₁, μ₂_zero_left, smul_zero, add_zero, hdh3, μ₂_neg_right] at h1
  have h2 := A.stasheff₂ (l := 1) (by omega) T.h₂ T.c₂
  have hdh2 : A.μ₁ rfl T.h₂ = -A.μ₂ rfl T.c₁ T.c₃ := eq_neg_of_add_eq_zero_left T.dh₂
  rw [T.μ₁_c₂, μ₂_zero_right, add_zero, hdh2, μ₂_neg_left, smul_neg,
    show (0 : ℤ) - 1 = -1 by omega, sgn_neg_one, neg_smul, one_smul, neg_neg] at h2
  have h3 := A.stasheff₃ (l := 1) (by omega) T.c₁ T.c₃ T.c₂
  rw [T.μ₁_c₂, T.μ₁_c₃, T.μ₁_c₁, μ₃_zero₃, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero,
    add_zero, add_zero, add_zero, show (0 : ℤ) - 1 = -1 by omega, sgn_neg_one, neg_smul, one_smul] at h3
  have hsum : (A.μ₁ (l := 1) (by omega) (A.μ₂ rfl T.c₁ T.h₃) + -A.μ₂ (by omega) T.c₁ (A.μ₂ rfl T.c₃ T.c₂)) +
      (A.μ₁ (by omega) (A.μ₂ rfl T.h₂ T.c₂) + A.μ₂ (by omega) (A.μ₂ rfl T.c₁ T.c₃) T.c₂) +
      (A.μ₁ (by omega) (A.μ₃ rfl T.c₁ T.c₃ T.c₂) + A.μ₂ (by omega) T.c₁ (A.μ₂ rfl T.c₃ T.c₂) +
        -A.μ₂ (by omega) (A.μ₂ rfl T.c₁ T.c₃) T.c₂) = 0 := by
    rw [h1, h2, h3, zero_add, zero_add]
  rw [← hsum]
  abel

private lemma massey2_cocycle (A : AInfCat R Ob Hom) (T : TriangleData A) :
    A.μ₁ rfl (massey2 T) = 0 := by
  simp only [massey2, A.μ₁_add]
  have h1 := A.stasheff₂ (l := 1) (by omega) T.c₂ T.h₂
  have hdh2 : A.μ₁ rfl T.h₂ = -A.μ₂ rfl T.c₁ T.c₃ := eq_neg_of_add_eq_zero_left T.dh₂
  rw [T.μ₁_c₂, μ₂_zero_left, smul_zero, add_zero, hdh2, μ₂_neg_right] at h1
  have h2 := A.stasheff₂ (l := 1) (by omega) T.h₁ T.c₃
  have hdh1 : A.μ₁ rfl T.h₁ = -A.μ₂ rfl T.c₂ T.c₁ := eq_neg_of_add_eq_zero_left T.dh₁
  rw [T.μ₁_c₃, μ₂_zero_right, add_zero, hdh1, μ₂_neg_left, smul_neg,
    show (1 : ℤ) - 1 = 0 by omega, sgn_zero, one_smul] at h2
  have h3 := A.stasheff₃ (l := 1) (by omega) T.c₂ T.c₁ T.c₃
  rw [T.μ₁_c₃, T.μ₁_c₁, T.μ₁_c₂, μ₃_zero₃, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero,
    add_zero, add_zero, add_zero, show (1 : ℤ) - 1 = 0 by omega, sgn_zero, one_smul] at h3
  have hsum : (A.μ₁ (l := 1) (by omega) (A.μ₂ rfl T.c₂ T.h₂) + -A.μ₂ (by omega) T.c₂ (A.μ₂ rfl T.c₁ T.c₃)) +
      (A.μ₁ (by omega) (A.μ₂ rfl T.h₁ T.c₃) + -A.μ₂ (by omega) (A.μ₂ rfl T.c₂ T.c₁) T.c₃) +
      (A.μ₁ (by omega) (A.μ₃ rfl T.c₂ T.c₁ T.c₃) + A.μ₂ (by omega) T.c₂ (A.μ₂ rfl T.c₁ T.c₃) +
        A.μ₂ (by omega) (A.μ₂ rfl T.c₂ T.c₁) T.c₃) = 0 := by
    rw [h1, h2, h3, zero_add, zero_add]
  rw [← hsum]
  abel

/-- Core homotopy identity for `Φ¹ ∘ Ψ¹` in terms of `massey2`. -/
private lemma homotopy_massey2 (A : AInfCat R Ob Hom) (T : TriangleData A)
    {X : Ob} {k : ℤ} (a₂ : Hom X T.Y₂ k) (ha₂ : A.μ₁ rfl a₂ = 0) :
    let H₂ : Hom X T.Y₂ (k - 1) :=
      A.μ₃ (by omega) T.c₂ T.h₂ a₂ + A.μ₃ (by omega) T.h₁ T.c₃ a₂ + A.μ₄ (by omega) T.c₂ T.c₁ T.c₃ a₂
    A.μ₁ (by omega) H₂ + coneMap T (coneInv T a₂) + sgn R (k - 1) • A.μ₂ (by omega) (massey2 T) a₂ = 0 := by
  intro H₂
  have hdh1 : A.μ₁ rfl T.h₁ = -A.μ₂ rfl T.c₂ T.c₁ := eq_neg_of_add_eq_zero_left T.dh₁
  have hdh2 : A.μ₁ rfl T.h₂ = -A.μ₂ rfl T.c₁ T.c₃ := eq_neg_of_add_eq_zero_left T.dh₂
  have s1 := A.stasheff₃ (l := k) (by omega) T.c₂ T.h₂ a₂
  rw [ha₂, T.μ₁_c₂, μ₃_zero₃, μ₃_zero₁, smul_zero, add_zero, add_zero, hdh2, μ₃_neg₂, smul_neg] at s1
  have s2 := A.stasheff₃ (l := k) (by omega) T.h₁ T.c₃ a₂
  rw [ha₂, T.μ₁_c₃, μ₃_zero₃, μ₃_zero₂, smul_zero, add_zero, add_zero, hdh1, μ₃_neg₁, smul_neg,
    show (1 : ℤ) - 1 = 0 by omega, sgn_add_zero] at s2
  have s3 := A.stasheff₄ (l := k) (by omega) T.c₂ T.c₁ T.c₃ a₂
  rw [ha₂, T.μ₁_c₃, T.μ₁_c₁, T.μ₁_c₂, μ₄_zero₄, μ₄_zero₃, μ₄_zero₂, μ₄_zero₁,
    smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero, add_zero,
    show (1 : ℤ) - 1 = 0 by omega, sgn_add_zero] at s3
  have hsum :
      (A.μ₁ (l := k) (by omega) (A.μ₃ rfl T.c₂ T.h₂ a₂) +
        -(sgn R (k - 1) • A.μ₃ (by omega) T.c₂ (A.μ₂ rfl T.c₁ T.c₃) a₂) +
        A.μ₂ (by omega) T.c₂ (A.μ₂ rfl T.h₂ a₂) +
        sgn R (k - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₂ T.h₂) a₂) +
      (A.μ₁ (by omega) (A.μ₃ rfl T.h₁ T.c₃ a₂) +
        -(sgn R (k - 1) • A.μ₃ (by omega) (A.μ₂ rfl T.c₂ T.c₁) T.c₃ a₂) +
        A.μ₂ (by omega) T.h₁ (A.μ₂ rfl T.c₃ a₂) +
        sgn R (k - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.h₁ T.c₃) a₂) +
      (A.μ₁ (by omega) (A.μ₄ rfl T.c₂ T.c₁ T.c₃ a₂) +
        A.μ₃ (by omega) T.c₂ T.c₁ (A.μ₂ rfl T.c₃ a₂) +
        sgn R (k - 1) • A.μ₃ (by omega) T.c₂ (A.μ₂ rfl T.c₁ T.c₃) a₂ +
        sgn R (k - 1) • A.μ₃ (by omega) (A.μ₂ rfl T.c₂ T.c₁) T.c₃ a₂ +
        A.μ₂ (by omega) T.c₂ (A.μ₃ rfl T.c₁ T.c₃ a₂) +
        sgn R (k - 1) • A.μ₂ (by omega) (A.μ₃ rfl T.c₂ T.c₁ T.c₃) a₂) = 0 := by
    rw [s1, s2, s3, zero_add, zero_add]
  simp only [H₂, coneMap, coneInv, massey2, A.μ₁_add, A.μ₂_add_left, A.μ₂_add_right, smul_add]
  rw [μ₁_μ₃_deg A _ _ T.c₂ T.h₂ a₂, μ₁_μ₃_deg A _ _ T.h₁ T.c₃ a₂, μ₁_μ₄_deg A _ _ T.c₂ T.c₁ T.c₃ a₂,
    μ₂_μ₂_deg A _ _ T.c₂ T.h₂ a₂, μ₂_μ₃_deg A _ _ T.c₂ T.c₁ T.c₃ a₂,
    μ₂_μ₂_deg A _ _ T.h₁ T.c₃ a₂, μ₃_μ₂_deg A _ _ T.c₂ T.c₁ T.c₃ a₂]
  rw [← hsum]
  abel

/-- Core homotopy identity for the `Y₀`-component in terms of `massey0`. -/
private lemma homotopy_massey0 (A : AInfCat R Ob Hom) (T : TriangleData A)
    {X : Ob} {k : ℤ} (c : ConeObj T X k) (hc : coneDiff T rfl c = (0, 0)) :
    let K₀ : Hom X T.Y₀ k :=
      A.μ₃ (by omega) T.c₃ T.c₂ c.2 + A.μ₂ (by omega) T.h₃ c.2 +
      A.μ₃ (by omega) T.c₃ T.h₁ c.1 + A.μ₃ (by omega) T.h₃ T.c₁ c.1 +
      A.μ₄ (by omega) T.c₃ T.c₂ T.c₁ c.1
    A.μ₁ (l := k + 1) (by omega) K₀ + A.μ₂ (by omega) T.c₃ (coneMap T c) + sgn R k • A.μ₂ (by omega) (massey0 T) c.1 = 0 := by
  intro K₀
  have hc1 : A.μ₁ rfl c.1 = 0 := congrArg Prod.fst hc
  have hc2 : A.μ₁ rfl c.2 = -A.μ₂ (by omega) T.c₁ c.1 := eq_neg_of_add_eq_zero_left (congrArg Prod.snd hc)
  have hdh1 : A.μ₁ rfl T.h₁ = -A.μ₂ rfl T.c₂ T.c₁ := eq_neg_of_add_eq_zero_left T.dh₁
  have hdh3 : A.μ₁ rfl T.h₃ = -A.μ₂ rfl T.c₃ T.c₂ := eq_neg_of_add_eq_zero_left T.dh₃
  have s_a1_3 := A.stasheff₃ (l := k + 1) (by omega) T.c₃ T.c₂ c.2
  rw [T.μ₁_c₂, T.μ₁_c₃, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero, add_zero, add_zero,
    hc2, μ₃_neg₃, μ₃_μ₂_deg A _ _ T.c₃ T.c₂ T.c₁ c.1] at s_a1_3
  have s_a1_2 := A.stasheff₂ (l := k + 1) (by omega) T.h₃ c.2
  rw [hc2, μ₂_neg_right, μ₂_μ₂_deg A _ _ T.h₃ T.c₁ c.1, hdh3, μ₂_neg_left, smul_neg] at s_a1_2
  have s1 := A.stasheff₃ (l := k + 1) (by omega) T.c₃ T.h₁ c.1
  rw [hc1, T.μ₁_c₃, μ₃_zero₃, μ₃_zero₁, smul_zero, add_zero, add_zero, hdh1, μ₃_neg₂, smul_neg,
    show k + 1 - 1 = k by omega] at s1
  have s2 := A.stasheff₃ (l := k + 1) (by omega) T.h₃ T.c₁ c.1
  rw [hc1, T.μ₁_c₁, μ₃_zero₃, μ₃_zero₂, smul_zero, add_zero, add_zero, hdh3, μ₃_neg₁, smul_neg,
    show k + 1 - 1 = k by omega, show (0 : ℤ) - 1 = -1 by omega, sgn_add_neg_one, neg_smul, neg_neg] at s2
  have s3 := A.stasheff₄ (l := k + 1) (by omega) T.c₃ T.c₂ T.c₁ c.1
  rw [hc1, T.μ₁_c₁, T.μ₁_c₂, T.μ₁_c₃, μ₄_zero₄, μ₄_zero₃, μ₄_zero₂, μ₄_zero₁,
    smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero, add_zero,
    show k + 1 - 1 = k by omega, show (0 : ℤ) - 1 = -1 by omega, sgn_add_neg_one, neg_smul] at s3
  have hsum :
      (A.μ₁ (l := k + 1) (by omega) (A.μ₃ rfl T.c₃ T.c₂ c.2) + -A.μ₃ (by omega) T.c₃ T.c₂ (A.μ₂ rfl T.c₁ c.1) +
        A.μ₂ (by omega) T.c₃ (A.μ₂ rfl T.c₂ c.2) +
        sgn R (k - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₃ T.c₂) c.2) +
      (A.μ₁ (by omega) (A.μ₂ rfl T.h₃ c.2) + -A.μ₂ (by omega) T.h₃ (A.μ₂ rfl T.c₁ c.1) +
        -(sgn R (k - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₃ T.c₂) c.2)) +
      (A.μ₁ (by omega) (A.μ₃ rfl T.c₃ T.h₁ c.1) +
        -(sgn R k • A.μ₃ (by omega) T.c₃ (A.μ₂ rfl T.c₂ T.c₁) c.1) +
        A.μ₂ (by omega) T.c₃ (A.μ₂ rfl T.h₁ c.1) +
        sgn R k • A.μ₂ (by omega) (A.μ₂ rfl T.c₃ T.h₁) c.1) +
      (A.μ₁ (by omega) (A.μ₃ rfl T.h₃ T.c₁ c.1) +
        sgn R k • A.μ₃ (by omega) (A.μ₂ rfl T.c₃ T.c₂) T.c₁ c.1 +
        A.μ₂ (by omega) T.h₃ (A.μ₂ rfl T.c₁ c.1) +
        sgn R k • A.μ₂ (by omega) (A.μ₂ rfl T.h₃ T.c₁) c.1) +
      (A.μ₁ (by omega) (A.μ₄ rfl T.c₃ T.c₂ T.c₁ c.1) +
        A.μ₃ (by omega) T.c₃ T.c₂ (A.μ₂ rfl T.c₁ c.1) +
        sgn R k • A.μ₃ (by omega) T.c₃ (A.μ₂ rfl T.c₂ T.c₁) c.1 +
        -(sgn R k • A.μ₃ (by omega) (A.μ₂ rfl T.c₃ T.c₂) T.c₁ c.1) +
        A.μ₂ (by omega) T.c₃ (A.μ₃ rfl T.c₂ T.c₁ c.1) +
        sgn R k • A.μ₂ (by omega) (A.μ₃ rfl T.c₃ T.c₂ T.c₁) c.1) = 0 := by
    rw [s_a1_3, s_a1_2, s1, s2, s3, zero_add, zero_add, zero_add, zero_add]
  simp only [K₀, coneMap, massey0, A.μ₁_add, A.μ₂_add_left, A.μ₂_add_right, smul_add]
  rw [μ₁_μ₃_deg A _ _ T.c₃ T.c₂ c.2, μ₁_μ₂_deg A _ _ T.h₃ c.2,
    μ₁_μ₃_deg A _ _ T.c₃ T.h₁ c.1, μ₁_μ₃_deg A _ _ T.h₃ T.c₁ c.1,
    μ₁_μ₄_deg A _ _ T.c₃ T.c₂ T.c₁ c.1,
    μ₂_μ₂_deg A _ _ T.c₃ T.c₂ c.2, μ₂_μ₂_deg A _ _ T.c₃ T.h₁ c.1,
    μ₂_μ₃_deg A _ _ T.c₃ T.c₂ T.c₁ c.1]
  rw [← hsum]
  abel

/-- Core homotopy identity for the `Y₁`-component in terms of `massey1`. -/
private lemma homotopy_massey1 (A : AInfCat R Ob Hom) (T : TriangleData A)
    {X : Ob} {k : ℤ} (a₁ : Hom X T.Y₁ k) (ha₁ : A.μ₁ rfl a₁ = 0)
    (b₂ : Hom X T.Y₂ (k - 1)) (hb₂ : A.μ₁ (by omega : k = (k - 1) + 1) b₂ = -A.μ₂ (by omega) T.c₂ a₁) :
    let v₀ : Hom X T.Y₀ k :=
      A.μ₂ (by omega) T.c₃ b₂ + A.μ₂ (by omega) T.h₃ a₁ + A.μ₃ (by omega) T.c₃ T.c₂ a₁
    let v₁ : Hom X T.Y₁ (k - 1) :=
      A.μ₃ (by omega) T.c₁ T.c₃ b₂ + A.μ₂ (by omega) T.h₂ b₂ +
      A.μ₃ (by omega) T.c₁ T.h₃ a₁ + A.μ₃ (by omega) T.h₂ T.c₂ a₁ +
      A.μ₄ (by omega) T.c₁ T.c₃ T.c₂ a₁
    A.μ₁ (by omega : k + 1 = k + 1) v₀ = 0 ∧
    A.μ₁ (l := k) (by omega) v₁ + A.μ₂ (by omega) T.c₁ v₀ + sgn R (k - 1) • A.μ₂ (by omega) (massey1 T) a₁ = 0 := by
  intro v₀ v₁
  have hdh2 : A.μ₁ rfl T.h₂ = -A.μ₂ rfl T.c₁ T.c₃ := eq_neg_of_add_eq_zero_left T.dh₂
  have hdh3 : A.μ₁ rfl T.h₃ = -A.μ₂ rfl T.c₃ T.c₂ := eq_neg_of_add_eq_zero_left T.dh₃
  have hb₂_heq : HEq (A.μ₁ rfl b₂) (-A.μ₂ rfl T.c₂ a₁) := by
    have h1 := μ₁_heq A (by omega : (k - 1) + 1 = k) rfl b₂
    have h2 : HEq (A.μ₁ (by omega : k = (k - 1) + 1) b₂) (-A.μ₂ (by omega : k = 0 + k) T.c₂ a₁) :=
      heq_of_eq hb₂
    have h3 := neg_heq (by omega : k = 0 + k) (A.μ₂ (by omega : k = 0 + k) T.c₂ a₁) (A.μ₂ rfl T.c₂ a₁)
      (μ₂_heq A (by omega : k = 0 + k) (by omega) T.c₂ a₁)
    exact (h1.trans h2).trans h3
  constructor
  · simp only [v₀, A.μ₁_add]
    have h1 := A.stasheff₂ (l := k + 1) (by omega) T.c₃ b₂
    have h1_rw := μ₂_eq_of_heq A (by omega : (k - 1) + 1 = 0 + k) (by omega : k + 1 = 1 + ((k - 1) + 1))
      T.c₃ (A.μ₁ rfl b₂) (-A.μ₂ rfl T.c₂ a₁) hb₂_heq
    rw [T.μ₁_c₃, μ₂_zero_left, smul_zero, add_zero, h1_rw, μ₂_neg_right] at h1
    have h2 := A.stasheff₂ (l := k + 1) (by omega) T.h₃ a₁
    rw [ha₁, μ₂_zero_right, add_zero, hdh3, μ₂_neg_left, smul_neg] at h2
    have h3 := A.stasheff₃ (l := k + 1) (by omega) T.c₃ T.c₂ a₁
    rw [ha₁, T.μ₁_c₂, T.μ₁_c₃, μ₃_zero₃, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero,
      add_zero, add_zero, add_zero] at h3
    have hsum :
        (A.μ₁ (l := k + 1) (by omega) (A.μ₂ rfl T.c₃ b₂) + -A.μ₂ (by omega) T.c₃ (A.μ₂ rfl T.c₂ a₁)) +
        (A.μ₁ (by omega) (A.μ₂ rfl T.h₃ a₁) + -(sgn R (k - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₃ T.c₂) a₁)) +
        (A.μ₁ (by omega) (A.μ₃ rfl T.c₃ T.c₂ a₁) + A.μ₂ (by omega) T.c₃ (A.μ₂ rfl T.c₂ a₁) +
          sgn R (k - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₃ T.c₂) a₁) = 0 := by
      rw [h1, h2, h3, zero_add, zero_add]
    rw [μ₁_μ₂_deg A _ _ T.c₃ b₂, μ₁_μ₂_deg A _ _ T.h₃ a₁, μ₁_μ₃_deg A _ _ T.c₃ T.c₂ a₁]
    rw [← hsum]
    abel
  · have s_b2_3 := A.stasheff₃ (l := k) (by omega) T.c₁ T.c₃ b₂
    have hs3_rw := μ₃_eq_of_heq A (by omega : (k - 1) + 1 = 0 + k) (by omega : k = 0 + 1 + ((k - 1) + 1) - 1)
      T.c₁ T.c₃ (A.μ₁ rfl b₂) (-A.μ₂ rfl T.c₂ a₁) hb₂_heq
    rw [T.μ₁_c₃, T.μ₁_c₁, μ₃_zero₂, μ₃_zero₁, smul_zero, smul_zero, add_zero, add_zero,
      hs3_rw, μ₃_neg₃] at s_b2_3
    have s_b2_2 := A.stasheff₂ (l := k) (by omega) T.h₂ b₂
    have hs2_rw := μ₂_eq_of_heq A (by omega : (k - 1) + 1 = 0 + k) (by omega : k = 0 + ((k - 1) + 1))
      T.h₂ (A.μ₁ rfl b₂) (-A.μ₂ rfl T.c₂ a₁) hb₂_heq
    rw [hs2_rw, μ₂_neg_right, hdh2, μ₂_neg_left, smul_neg] at s_b2_2
    have s1 := A.stasheff₃ (l := k) (by omega) T.c₁ T.h₃ a₁
    rw [ha₁, T.μ₁_c₁, μ₃_zero₃, μ₃_zero₁, smul_zero, add_zero, add_zero, hdh3, μ₃_neg₂, smul_neg] at s1
    have s2 := A.stasheff₃ (l := k) (by omega) T.h₂ T.c₂ a₁
    rw [ha₁, T.μ₁_c₂, μ₃_zero₃, μ₃_zero₂, smul_zero, add_zero, add_zero, hdh2, μ₃_neg₁, smul_neg,
      show (0 : ℤ) - 1 = -1 by omega, sgn_add_neg_one, neg_smul, neg_neg] at s2
    have s3 := A.stasheff₄ (l := k) (by omega) T.c₁ T.c₃ T.c₂ a₁
    rw [ha₁, T.μ₁_c₂, T.μ₁_c₃, T.μ₁_c₁, μ₄_zero₄, μ₄_zero₃, μ₄_zero₂, μ₄_zero₁,
      smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero, add_zero,
      show (0 : ℤ) - 1 = -1 by omega, sgn_add_neg_one, neg_smul] at s3
    have hsum :
        (A.μ₁ (l := k) (by omega) (A.μ₃ rfl T.c₁ T.c₃ b₂) + -A.μ₃ (by omega) T.c₁ T.c₃ (A.μ₂ rfl T.c₂ a₁) +
          A.μ₂ (by omega) T.c₁ (A.μ₂ rfl T.c₃ b₂) +
          sgn R (k - 1 - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₁ T.c₃) b₂) +
        (A.μ₁ (by omega) (A.μ₂ rfl T.h₂ b₂) + -A.μ₂ (by omega) T.h₂ (A.μ₂ rfl T.c₂ a₁) +
          -(sgn R (k - 1 - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₁ T.c₃) b₂)) +
        (A.μ₁ (by omega) (A.μ₃ rfl T.c₁ T.h₃ a₁) +
          -(sgn R (k - 1) • A.μ₃ (by omega) T.c₁ (A.μ₂ rfl T.c₃ T.c₂) a₁) +
          A.μ₂ (by omega) T.c₁ (A.μ₂ rfl T.h₃ a₁) +
          sgn R (k - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.c₁ T.h₃) a₁) +
        (A.μ₁ (by omega) (A.μ₃ rfl T.h₂ T.c₂ a₁) +
          sgn R (k - 1) • A.μ₃ (by omega) (A.μ₂ rfl T.c₁ T.c₃) T.c₂ a₁ +
          A.μ₂ (by omega) T.h₂ (A.μ₂ rfl T.c₂ a₁) +
          sgn R (k - 1) • A.μ₂ (by omega) (A.μ₂ rfl T.h₂ T.c₂) a₁) +
        (A.μ₁ (by omega) (A.μ₄ rfl T.c₁ T.c₃ T.c₂ a₁) +
          A.μ₃ (by omega) T.c₁ T.c₃ (A.μ₂ rfl T.c₂ a₁) +
          sgn R (k - 1) • A.μ₃ (by omega) T.c₁ (A.μ₂ rfl T.c₃ T.c₂) a₁ +
          -(sgn R (k - 1) • A.μ₃ (by omega) (A.μ₂ rfl T.c₁ T.c₃) T.c₂ a₁) +
          A.μ₂ (by omega) T.c₁ (A.μ₃ rfl T.c₃ T.c₂ a₁) +
          sgn R (k - 1) • A.μ₂ (by omega) (A.μ₃ rfl T.c₁ T.c₃ T.c₂) a₁) = 0 := by
      rw [s_b2_3, s_b2_2, s1, s2, s3, zero_add, zero_add, zero_add, zero_add]
    simp only [v₀, v₁, massey1, A.μ₁_add, A.μ₂_add_left, A.μ₂_add_right, smul_add]
    rw [μ₁_μ₃_deg A _ _ T.c₁ T.c₃ b₂, μ₁_μ₂_deg A _ _ T.h₂ b₂,
      μ₁_μ₃_deg A _ _ T.c₁ T.h₃ a₁, μ₁_μ₃_deg A _ _ T.h₂ T.c₂ a₁,
      μ₁_μ₄_deg A _ _ T.c₁ T.c₃ T.c₂ a₁,
      μ₂_μ₂_deg A _ _ T.c₁ T.c₃ b₂, μ₂_μ₂_deg A _ _ T.c₁ T.h₃ a₁,
      μ₂_μ₃_deg A _ _ T.c₁ T.c₃ T.c₂ a₁]
    rw [← hsum]
    abel

private lemma coneMap_fst_eq_of_heq (A : AInfCat R Ob Hom) (T : TriangleData A)
    {X : Ob} {k k' : ℤ} (hk : k' + 1 = k) (u : Hom X T.Y₀ k)
    (u' : Hom X T.Y₀ (k' + 1)) (hu : HEq u' u) :
    A.μ₁ (by omega : k = k' + 1) (coneMap T (u', (0 : Hom X T.Y₁ k'))) +
      coneMap T (A.μ₁ (by omega : k + 1 = k + 1) u, A.μ₂ (by omega : k = 0 + k) T.c₁ u) = 0 := by
  subst hk; cases hu
  have hch := coneMap_chain A T X k' (u', (0 : Hom X T.Y₁ k'))
  simpa [coneDiff, μ₁_zero] using hch

private lemma coneDiff_eq_of_heq (A : AInfCat R Ob Hom) (T : TriangleData A)
    {X : Ob} {k k' : ℤ} (hk : k' + 1 = k)
    (u : Hom X T.Y₀ k) (u' : Hom X T.Y₀ (k' + 1)) (hu : HEq u' u)
    (w : Hom X T.Y₁ k') :
    coneDiff T (by omega : k = k' + 1) (u', w) =
      (A.μ₁ (by omega : k + 1 = k + 1) u, A.μ₁ (by omega : k = k' + 1) w + A.μ₂ (by omega : k = 0 + k) T.c₁ u) := by
  subst hk; cases hu; rfl

/-- Part 2: Seidel's Lemma 3.7 (Massey product criterion implies `IsQuasiIsoOnCone`). -/
private lemma seidel_lemma_3_7 (A : AInfCat R Ob Hom) (T : TriangleData A)
    (hM₀ : ∃ b₀ : Hom T.Y₀ T.Y₀ (-1), massey0 T - A.e T.Y₀ = A.μ₁ (by omega) b₀)
    (hM₁ : ∃ b₁ : Hom T.Y₁ T.Y₁ (-1), massey1 T - A.e T.Y₁ = A.μ₁ (by omega) b₁)
    (hM₂ : ∃ b₂ : Hom T.Y₂ T.Y₂ (-1), massey2 T - A.e T.Y₂ = A.μ₁ (by omega) b₂) :
    IsQuasiIsoOnCone A T := by
  rcases hM₀ with ⟨b₀, hb₀⟩
  rcases hM₁ with ⟨b₁, hb₁⟩
  rcases hM₂ with ⟨b₂, hb₂⟩
  intro X k
  constructor
  · -- Surjectivity on cohomology
    intro a₂ ha₂
    refine ⟨coneInv T a₂, ?_, ?_⟩
    · have hch := coneInv_chain A T X k a₂
      have hzero : coneInv T (A.μ₁ rfl a₂) = (0, 0) := by
        rw [ha₂]
        ext <;> simp [coneInv, μ₂_zero_right, μ₃_zero₃]
      ext
      · have h1 := hch.1
        rw [hzero] at h1
        simpa using h1
      · have h2 := hch.2
        rw [hzero] at h2
        simpa using h2
    · obtain ⟨w, hw⟩ := μ₂_left_cohom_unit A hb₂ a₂ ha₂
      have hH := homotopy_massey2 A T a₂ ha₂
      dsimp only at hH
      let H₂ : Hom X T.Y₂ (k - 1) :=
        A.μ₃ (by omega) T.c₂ T.h₂ a₂ + A.μ₃ (by omega) T.h₁ T.c₃ a₂ + A.μ₄ (by omega) T.c₂ T.c₁ T.c₃ a₂
      refine ⟨-H₂ - w, ?_⟩
      rw [μ₁_sub, μ₁_neg, ← hw]
      have hH' : A.μ₁ (by omega) H₂ + coneMap T (coneInv T a₂) + sgn R (k - 1) • A.μ₂ (by omega) (massey2 T) a₂ = 0 := hH
      have hdiff : coneMap T (coneInv T a₂) - a₂ - (-A.μ₁ (by omega) H₂ - (sgn R (k - 1) • A.μ₂ (by omega) (massey2 T) a₂ + a₂)) =
          A.μ₁ (by omega) H₂ + coneMap T (coneInv T a₂) + sgn R (k - 1) • A.μ₂ (by omega) (massey2 T) a₂ := by abel
      exact sub_eq_zero.mp (hdiff.trans hH')
  · -- Injectivity on cohomology
    intro c hc ⟨b, hb⟩
    have hc1 : A.μ₁ rfl c.1 = 0 := congrArg Prod.fst hc
    have hc2 : A.μ₁ rfl c.2 + A.μ₂ (by omega) T.c₁ c.1 = 0 := congrArg Prod.snd hc
    obtain ⟨w₀, hw₀⟩ := μ₂_left_cohom_unit_deg A (rfl : k + 1 = k + 1) hb₀ c.1 hc1
    have hK := homotopy_massey0 A T c hc
    dsimp only at hK
    let K₀ : Hom X T.Y₀ k :=
      A.μ₃ (by omega) T.c₃ T.c₂ c.2 + A.μ₂ (by omega) T.h₃ c.2 +
      A.μ₃ (by omega) T.c₃ T.h₁ c.1 + A.μ₃ (by omega) T.h₃ T.c₁ c.1 +
      A.μ₄ (by omega) T.c₃ T.c₂ T.c₁ c.1
    have hc3_b : A.μ₂ (by omega : k + 1 = 1 + k) T.c₃ (coneMap T c) =
        -A.μ₁ (by omega : k + 1 = k + 1) (A.μ₂ (by omega : k = 1 + (k - 1)) T.c₃ b) := by
      rw [hb]
      have hst := A.stasheff₂ (l := k + 1) (by omega) T.c₃ b
      rw [T.μ₁_c₃, μ₂_zero_left, smul_zero, add_zero] at hst
      have hμ₁_eq : A.μ₁ (by omega : k + 1 = (1 + (k - 1)) + 1) (A.μ₂ rfl T.c₃ b) =
          A.μ₁ (by omega : k + 1 = k + 1) (A.μ₂ (by omega : k = 1 + (k - 1)) T.c₃ b) :=
        μ₁_eq_of_heq A (by omega : 1 + (k - 1) = k) (by omega)
          (A.μ₂ rfl T.c₃ b) (A.μ₂ (by omega : k = 1 + (k - 1)) T.c₃ b)
          (μ₂_heq A (by omega : 1 + (k - 1) = k) rfl T.c₃ b)
      have hμ₂_eq : A.μ₂ (by omega : k + 1 = 1 + ((k - 1) + 1)) T.c₃ (A.μ₁ rfl b) =
          A.μ₂ (by omega : k + 1 = 1 + k) T.c₃ (A.μ₁ (by omega : k = (k - 1) + 1) b) :=
        μ₂_eq_of_heq A (by omega : (k - 1) + 1 = k) (by omega) T.c₃ (A.μ₁ rfl b)
          (A.μ₁ (by omega : k = (k - 1) + 1) b) (μ₁_heq A (by omega : (k - 1) + 1 = k) rfl b)
      rw [hμ₁_eq, hμ₂_eq] at hst
      exact eq_neg_of_add_eq_zero_right hst
    let u₀ : Hom X T.Y₀ k := w₀ + K₀ - A.μ₂ (by omega) T.c₃ b
    have hu₀ : c.1 = A.μ₁ (by omega : k + 1 = k + 1) u₀ := by
      have hK' : A.μ₁ (by omega : k + 1 = k + 1) K₀ +
          (-A.μ₁ (by omega : k + 1 = k + 1) (A.μ₂ (by omega) T.c₃ b)) +
          sgn R k • A.μ₂ (by omega : k + 1 = 0 + (k + 1)) (massey0 T) c.1 = 0 := by
        rw [← hc3_b]
        exact hK
      simp only [u₀, μ₁_sub, A.μ₁_add]
      have hsub : c.1 - (A.μ₁ (by omega) w₀ + A.μ₁ (by omega) K₀ - A.μ₁ (by omega) (A.μ₂ (l := k) (by omega) T.c₃ b)) =
          (sgn R k • A.μ₂ (by omega) (massey0 T) c.1 + c.1 - A.μ₁ (by omega) w₀) -
          (A.μ₁ (by omega) K₀ + (-A.μ₁ (by omega) (A.μ₂ (l := k) (by omega) T.c₃ b)) +
            sgn R k • A.μ₂ (by omega) (massey0 T) c.1) := by abel
      rw [hw₀, sub_self, hK', sub_zero] at hsub
      exact sub_eq_zero.mp hsub
    let a₁' : Hom X T.Y₁ k := c.2 - A.μ₂ (by omega) T.c₁ u₀
    have ha₁' : A.μ₁ rfl a₁' = 0 := by
      simp only [a₁', μ₁_sub]
      have hst := A.stasheff₂ (l := k + 1) (by omega) T.c₁ u₀
      rw [T.μ₁_c₁, μ₂_zero_left, smul_zero, add_zero] at hst
      have hμ₁_eq : A.μ₁ (by omega : k + 1 = (0 + k) + 1) (A.μ₂ rfl T.c₁ u₀) =
          A.μ₁ rfl (A.μ₂ (by omega : k = 0 + k) T.c₁ u₀) :=
        μ₁_eq_of_heq A (by omega : (0 : ℤ) + k = k) (by omega)
          (A.μ₂ rfl T.c₁ u₀) (A.μ₂ (by omega : k = 0 + k) T.c₁ u₀)
          (μ₂_heq A (by omega : (0 : ℤ) + k = k) rfl T.c₁ u₀)
      rw [hμ₁_eq] at hst
      have h1 : A.μ₁ rfl (A.μ₂ (by omega : k = 0 + k) T.c₁ u₀) = -A.μ₂ (by omega) T.c₁ (A.μ₁ rfl u₀) :=
        eq_neg_of_add_eq_zero_left hst
      have h2 : A.μ₁ rfl (A.μ₂ (by omega : k = 0 + k) T.c₁ u₀) = -A.μ₂ (by omega) T.c₁ c.1 := by
        rw [hu₀]
        exact h1
      rw [h2, sub_neg_eq_add]
      exact hc2
    let u₀' : Hom X T.Y₀ ((k - 1) + 1) := cast (by congr 1; omega) u₀
    let b₂' : Hom X T.Y₂ (k - 1) := -(b + coneMap T (u₀', (0 : Hom X T.Y₁ (k - 1))))
    have hb₂' : A.μ₁ (by omega : k = (k - 1) + 1) b₂' = -A.μ₂ (by omega) T.c₂ a₁' := by
      have hcm_eq := coneMap_fst_eq_of_heq A T (by omega : (k - 1) + 1 = k) u₀ u₀' (cast_heq _ u₀)
      rw [← hu₀] at hcm_eq
      have hcm_split : coneMap T (c.1, A.μ₂ (by omega) T.c₁ u₀) + A.μ₂ (by omega) T.c₂ a₁' = coneMap T c := by
        simp only [coneMap, a₁', A.μ₂_add_right, sub_eq_add_neg, μ₂_neg_right]
        abel
      simp only [b₂', μ₁_neg, A.μ₁_add]
      have hgoal : -(A.μ₁ (by omega) b + A.μ₁ (by omega) (coneMap T (u₀', (0 : Hom X T.Y₁ (k - 1))))) -
          (-A.μ₂ (by omega) T.c₂ a₁') =
          (coneMap T (c.1, A.μ₂ (by omega) T.c₁ u₀) + A.μ₂ (by omega) T.c₂ a₁' - A.μ₁ (by omega) b) -
          (A.μ₁ (by omega) (coneMap T (u₀', (0 : Hom X T.Y₁ (k - 1)))) + coneMap T (c.1, A.μ₂ (by omega) T.c₁ u₀)) := by
        abel
      rw [hcm_split, hb, sub_self, hcm_eq, sub_zero] at hgoal
      exact sub_eq_zero.mp hgoal
    obtain ⟨w₁, hw₁⟩ := μ₂_left_cohom_unit A hb₁ a₁' ha₁'
    have ⟨hv₀_coc, hv₁_eq⟩ := homotopy_massey1 A T a₁' ha₁' b₂' hb₂'
    let v₀ : Hom X T.Y₀ k :=
      A.μ₂ (by omega) T.c₃ b₂' + A.μ₂ (by omega) T.h₃ a₁' + A.μ₃ (by omega) T.c₃ T.c₂ a₁'
    let v₁ : Hom X T.Y₁ (k - 1) :=
      A.μ₃ (by omega) T.c₁ T.c₃ b₂' + A.μ₂ (by omega) T.h₂ b₂' +
      A.μ₃ (by omega) T.c₁ T.h₃ a₁' + A.μ₃ (by omega) T.h₂ T.c₂ a₁' +
      A.μ₄ (by omega) T.c₁ T.c₃ T.c₂ a₁'
    let uv₀' : Hom X T.Y₀ ((k - 1) + 1) := cast (by congr 1; omega) (u₀ + v₀)
    refine ⟨(uv₀', w₁ + v₁), ?_⟩
    rw [coneDiff_eq_of_heq A T (by omega : (k - 1) + 1 = k) (u₀ + v₀) uv₀' (cast_heq _ _) (w₁ + v₁)]
    ext
    · rw [A.μ₁_add]
      have hv₀_zero : A.μ₁ (by omega : k + 1 = k + 1) v₀ = 0 := hv₀_coc
      rw [hv₀_zero, add_zero]
      exact hu₀
    · simp only [A.μ₁_add, A.μ₂_add_right]
      have hdiff : c.2 - (A.μ₁ (by omega) w₁ + A.μ₁ (by omega) v₁ +
          (A.μ₂ (by omega) T.c₁ u₀ + A.μ₂ (by omega) T.c₁ v₀)) =
          (sgn R (k - 1) • A.μ₂ (by omega) (massey1 T) a₁' + a₁' - A.μ₁ (by omega) w₁) -
          (A.μ₁ (by omega) v₁ + A.μ₂ (by omega) T.c₁ v₀ +
            sgn R (k - 1) • A.μ₂ (by omega) (massey1 T) a₁') := by
        simp only [a₁']
        abel
      rw [hw₁, sub_self, hv₁_eq, sub_zero] at hdiff
      exact sub_eq_zero.mp hdiff

end Part1And2

section Part3

variable (R : Type) [CommRing R]

private abbrev edgeProp (X Y : Fin 3) (k : ℤ) : Prop :=
  (X = Y ∧ k = 0) ∨ (X = 0 ∧ Y = 1 ∧ k = 0) ∨ (X = 1 ∧ Y = 2 ∧ k = 0) ∨ (X = 2 ∧ Y = 0 ∧ k = 1)

private def QHom (X Y : Fin 3) (k : ℤ) : Type :=
  { r : R // ¬ edgeProp X Y k → r = 0 }

private local instance qHomAddCommGroup (X Y : Fin 3) (k : ℤ) : AddCommGroup (QHom R X Y k) where
  add a b := ⟨a.1 + b.1, fun h => by rw [a.2 h, b.2 h, add_zero]⟩
  zero := ⟨0, fun _ => rfl⟩
  neg a := ⟨-a.1, fun h => by rw [a.2 h, neg_zero]⟩
  sub a b := ⟨a.1 - b.1, fun h => by rw [a.2 h, b.2 h, sub_zero]⟩
  nsmul n a := ⟨n • a.1, fun h => by rw [a.2 h, smul_zero]⟩
  zsmul n a := ⟨n • a.1, fun h => by rw [a.2 h, smul_zero]⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  nsmul_zero a := Subtype.ext (zero_smul ℕ a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' a := Subtype.ext (zero_smul ℤ a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)

private local instance qHomModule (X Y : Fin 3) (k : ℤ) : Module R (QHom R X Y k) where
  smul r a := ⟨r * a.1, fun h => by rw [a.2 h, mul_zero]⟩
  one_smul a := Subtype.ext (one_mul a.1)
  mul_smul r s a := Subtype.ext (mul_assoc r s a.1)
  smul_zero r := Subtype.ext (mul_zero r)
  smul_add r a b := Subtype.ext (mul_add r a.1 b.1)
  add_smul r s a := Subtype.ext (add_mul r s a.1)
  zero_smul a := Subtype.ext (zero_mul a.1)

private lemma qHom_add_val {R : Type} [CommRing R] {X Y : Fin 3} {k : ℤ} (a b : QHom R X Y k) :
    (a + b).1 = a.1 + b.1 := rfl

private lemma qHom_zero_val {R : Type} [CommRing R] {X Y : Fin 3} {k : ℤ} :
    (0 : QHom R X Y k).1 = 0 := rfl

private lemma qHom_sub_val {R : Type} [CommRing R] {X Y : Fin 3} {k : ℤ} (a b : QHom R X Y k) :
    (a - b).1 = a.1 - b.1 := rfl

private lemma qHom_smul_val {R : Type} [CommRing R] {X Y : Fin 3} {k : ℤ} (r : R) (a : QHom R X Y k) :
    (r • a).1 = r * a.1 := rfl

private def qμ₂ {X Y Z : Fin 3} {k₂ k₁ l : ℤ} (hl : l = k₂ + k₁)
    (x : QHom R Y Z k₂) (y : QHom R X Y k₁) : QHom R X Z l :=
  ⟨if Y = Z ∧ k₂ = 0 then -sgn R (k₁ - 1) * x.1 * y.1
   else if X = Y ∧ k₁ = 0 then x.1 * y.1
   else 0, by
    intro hne
    split_ifs with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩
      have hl' : l = k₁ := by omega
      subst hl'
      rw [y.2 hne, mul_zero]
    · rcases h2 with ⟨rfl, rfl⟩
      have hl' : l = k₂ := by omega
      subst hl'
      rw [x.2 hne, zero_mul]
    · rfl⟩

private abbrev tripleProp (W X Y Z : Fin 3) (k₃ k₂ k₁ : ℤ) : Prop :=
  (W = 2 ∧ X = 0 ∧ Y = 1 ∧ Z = 2 ∧ k₃ = 0 ∧ k₂ = 0 ∧ k₁ = 1) ∨
  (W = 0 ∧ X = 1 ∧ Y = 2 ∧ Z = 0 ∧ k₃ = 1 ∧ k₂ = 0 ∧ k₁ = 0) ∨
  (W = 1 ∧ X = 2 ∧ Y = 0 ∧ Z = 1 ∧ k₃ = 0 ∧ k₂ = 1 ∧ k₁ = 0)

private def qμ₃_nonzero {W X Y Z : Fin 3} {k₃ k₂ k₁ l : ℤ} (hl : l = k₃ + k₂ + k₁ - 1)
    (x₃ : QHom R Y Z k₃) (x₂ : QHom R X Y k₂) (x₁ : QHom R W X k₁) : QHom R W Z l :=
  ⟨if tripleProp W X Y Z k₃ k₂ k₁ then x₃.1 * x₂.1 * x₁.1 else 0, by
    intro hne
    split_ifs with ht
    · exfalso
      apply hne
      rcases ht with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · left; exact ⟨rfl, by omega⟩
      · left; exact ⟨rfl, by omega⟩
      · left; exact ⟨rfl, by omega⟩
    · rfl⟩

private lemma qμ₂_stasheff₃ {W X Y Z : Fin 3} {k₃ k₂ k₁ l : ℤ} (hl : l = k₃ + k₂ + k₁)
    (x₃ : QHom R Y Z k₃) (x₂ : QHom R X Y k₂) (x₁ : QHom R W X k₁) :
    (qμ₂ R (by omega : l = k₃ + (k₂ + k₁)) x₃ (qμ₂ R rfl x₂ x₁)).1 +
      sgn R (k₁ - 1) * (qμ₂ R (by omega : l = (k₃ + k₂) + k₁) (qμ₂ R rfl x₃ x₂) x₁).1 = 0 := by
  by_cases h3 : edgeProp Y Z k₃
  · by_cases h2 : edgeProp X Y k₂
    · by_cases h1 : edgeProp W X k₁
      · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, h2y, rfl⟩ | ⟨rfl, h2y, rfl⟩ | ⟨rfl, h2y, rfl⟩ <;>
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, h1x, rfl⟩ | ⟨rfl, h1x, rfl⟩ | ⟨rfl, h1x, rfl⟩ <;>
        simp_all only [qμ₂, sgn, Int.zero_sub, Int.sub_self, Int.add_zero, Int.zero_add,
          and_self, and_true, ↓reduceIte,
          Fin.isValue, Fin.reduceEq, one_ne_zero] <;>
        (try norm_num) <;>
        try ring
      · simp only [qμ₂, x₁.2 h1, mul_zero, ite_self, add_zero]
    · simp only [qμ₂, x₂.2 h2, mul_zero, zero_mul, ite_self, add_zero]
  · simp only [qμ₂, x₃.2 h3, mul_zero, zero_mul, ite_self, add_zero]

private lemma qμ₃_stasheff₄ {V W X Y Z : Fin 3} {k₄ k₃ k₂ k₁ l : ℤ}
    (hl : l = k₄ + k₃ + k₂ + k₁ - 1)
    (x₄ : QHom R Y Z k₄) (x₃ : QHom R X Y k₃) (x₂ : QHom R W X k₂) (x₁ : QHom R V W k₁) :
    (qμ₃_nonzero R (by omega : l = k₄ + k₃ + (k₂ + k₁) - 1) x₄ x₃ (qμ₂ R rfl x₂ x₁)).1 +
    sgn R (k₁ - 1) * (qμ₃_nonzero R (by omega : l = k₄ + (k₃ + k₂) + k₁ - 1) x₄ (qμ₂ R rfl x₃ x₂) x₁).1 +
    sgn R ((k₁ - 1) + (k₂ - 1)) * (qμ₃_nonzero R (by omega : l = (k₄ + k₃) + k₂ + k₁ - 1) (qμ₂ R rfl x₄ x₃) x₂ x₁).1 +
    (qμ₂ R (by omega : l = k₄ + (k₃ + k₂ + k₁ - 1)) x₄ (qμ₃_nonzero R rfl x₃ x₂ x₁)).1 +
    sgn R (k₁ - 1) * (qμ₂ R (by omega : l = (k₄ + k₃ + k₂ - 1) + k₁) (qμ₃_nonzero R rfl x₄ x₃ x₂) x₁).1 = 0 := by
  by_cases h4 : edgeProp Y Z k₄
  · by_cases h3 : edgeProp X Y k₃
    · by_cases h2 : edgeProp W X k₂
      · by_cases h1 : edgeProp V W k₁
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, h3y, rfl⟩ | ⟨rfl, h3y, rfl⟩ | ⟨rfl, h3y, rfl⟩ <;>
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, h2x, rfl⟩ | ⟨rfl, h2x, rfl⟩ | ⟨rfl, h2x, rfl⟩ <;>
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, h1w, rfl⟩ | ⟨rfl, h1w, rfl⟩ | ⟨rfl, h1w, rfl⟩ <;>
          simp_all only [qμ₂, qμ₃_nonzero, tripleProp, sgn, Int.zero_sub, Int.sub_self, Int.add_zero,
            Int.zero_add, and_self, and_true, true_and, and_false, false_and, or_false,
            or_true, ↓reduceIte, Fin.isValue, Fin.reduceEq, one_ne_zero, zero_ne_one] <;>
          (try norm_num) <;>
          try ring
        · simp only [qμ₂, qμ₃_nonzero, x₁.2 h1, mul_zero, ite_self, add_zero]
      · simp only [qμ₂, qμ₃_nonzero, x₂.2 h2, mul_zero, zero_mul, ite_self, add_zero]
    · simp only [qμ₂, qμ₃_nonzero, x₃.2 h3, mul_zero, zero_mul, ite_self, add_zero]
  · simp only [qμ₂, qμ₃_nonzero, x₄.2 h4, mul_zero, zero_mul, ite_self, add_zero]

private def mkAInfCat0 : AInfCat R (Fin 3) (QHom R) where
  μ₁ _ _ := 0
  μ₂ hl x y := qμ₂ R hl x y
  μ₃ _ _ _ _ := 0
  μ₄ _ _ _ _ _ := 0
  μ₁_add _ _ _ := by simp
  μ₁_smul _ _ _ := by simp
  μ₂_add_left _ a b c := Subtype.ext (by simp only [qHom_add_val]; simp only [qμ₂, qHom_add_val]; split_ifs <;> ring)
  μ₂_add_right _ a b c := Subtype.ext (by simp only [qHom_add_val]; simp only [qμ₂, qHom_add_val]; split_ifs <;> ring)
  μ₂_smul_left _ r a b := Subtype.ext (by simp only [qHom_smul_val]; simp only [qμ₂, qHom_smul_val]; split_ifs <;> ring)
  μ₂_smul_right _ r a b := Subtype.ext (by simp only [qHom_smul_val]; simp only [qμ₂, qHom_smul_val]; split_ifs <;> ring)
  μ₃_add₃ _ _ _ _ _ := by simp
  μ₃_smul₁ _ _ _ _ _ := by simp
  μ₃_smul₂ _ _ _ _ _ := by simp
  μ₃_smul₃ _ _ _ _ _ := by simp
  μ₄_smul₁ _ _ _ _ _ _ := by simp
  μ₄_smul₂ _ _ _ _ _ _ := by simp
  μ₄_smul₃ _ _ _ _ _ _ := by simp
  μ₄_smul₄ _ _ _ _ _ _ := by simp
  μ₄_add₄ _ _ _ _ _ _ := by simp
  stasheff₁ _ _ := rfl
  stasheff₂ _ _ _ := Subtype.ext (by
    simp only [qHom_add_val, qHom_zero_val, qHom_smul_val]
    simp only [qμ₂, qHom_zero_val]; split_ifs <;> ring)
  stasheff₃ hl x₃ x₂ x₁ := Subtype.ext (by
    simp only [qHom_add_val, qHom_zero_val, qHom_smul_val, zero_add, mul_zero]
    exact qμ₂_stasheff₃ R hl x₃ x₂ x₁)
  stasheff₄ _ _ _ _ _ := Subtype.ext (by
    simp only [qHom_add_val, qHom_zero_val, qHom_smul_val]
    simp only [qμ₂, qHom_zero_val]; split_ifs <;> ring)
  e X := ⟨1, fun h => False.elim (h (Or.inl ⟨rfl, rfl⟩))⟩
  μ₁_e _ := rfl
  e_left_unit a _ := ⟨0, Subtype.ext (by
    simp only [qHom_add_val, qHom_zero_val, qHom_smul_val]
    simp only [qμ₂, and_self, ↓reduceIte]; ring)⟩

private def mkAInfCat1 : AInfCat R (Fin 3) (QHom R) where
  μ₁ _ _ := 0
  μ₂ hl x y := qμ₂ R hl x y
  μ₃ hl x₃ x₂ x₁ := qμ₃_nonzero R hl x₃ x₂ x₁
  μ₄ _ _ _ _ _ := 0
  μ₁_add _ _ _ := by simp
  μ₁_smul _ _ _ := by simp
  μ₂_add_left _ a b c := Subtype.ext (by simp only [qHom_add_val]; simp only [qμ₂, qHom_add_val]; split_ifs <;> ring)
  μ₂_add_right _ a b c := Subtype.ext (by simp only [qHom_add_val]; simp only [qμ₂, qHom_add_val]; split_ifs <;> ring)
  μ₂_smul_left _ r a b := Subtype.ext (by simp only [qHom_smul_val]; simp only [qμ₂, qHom_smul_val]; split_ifs <;> ring)
  μ₂_smul_right _ r a b := Subtype.ext (by simp only [qHom_smul_val]; simp only [qμ₂, qHom_smul_val]; split_ifs <;> ring)
  μ₃_add₃ _ a b c d := Subtype.ext (by simp only [qHom_add_val]; simp only [qμ₃_nonzero, qHom_add_val]; split_ifs <;> ring)
  μ₃_smul₁ _ r a b c := Subtype.ext (by simp only [qHom_smul_val]; simp only [qμ₃_nonzero, qHom_smul_val]; split_ifs <;> ring)
  μ₃_smul₂ _ r a b c := Subtype.ext (by simp only [qHom_smul_val]; simp only [qμ₃_nonzero, qHom_smul_val]; split_ifs <;> ring)
  μ₃_smul₃ _ r a b c := Subtype.ext (by simp only [qHom_smul_val]; simp only [qμ₃_nonzero, qHom_smul_val]; split_ifs <;> ring)
  μ₄_smul₁ _ _ _ _ _ _ := by simp
  μ₄_smul₂ _ _ _ _ _ _ := by simp
  μ₄_smul₃ _ _ _ _ _ _ := by simp
  μ₄_smul₄ _ _ _ _ _ _ := by simp
  μ₄_add₄ _ _ _ _ _ _ := by simp
  stasheff₁ _ _ := rfl
  stasheff₂ _ _ _ := Subtype.ext (by
    simp only [qHom_add_val, qHom_zero_val, qHom_smul_val]
    simp only [qμ₂, qHom_zero_val]; split_ifs <;> ring)
  stasheff₃ hl x₃ x₂ x₁ := Subtype.ext (by
    simp only [qHom_add_val, qHom_zero_val, qHom_smul_val]
    simp only [qμ₃_nonzero, qHom_zero_val, mul_zero, zero_mul, ite_self, zero_add]
    exact qμ₂_stasheff₃ R hl x₃ x₂ x₁)
  stasheff₄ hl x₄ x₃ x₂ x₁ := Subtype.ext (by
    simp only [qHom_add_val, qHom_zero_val, qHom_smul_val, zero_add, mul_zero]
    exact qμ₃_stasheff₄ R hl x₄ x₃ x₂ x₁)
  e X := ⟨1, fun h => False.elim (h (Or.inl ⟨rfl, rfl⟩))⟩
  μ₁_e _ := rfl
  e_left_unit a _ := ⟨0, Subtype.ext (by
    simp only [qHom_add_val, qHom_zero_val, qHom_smul_val]
    simp only [qμ₂, and_self, ↓reduceIte]; ring)⟩

private def mkTriangle0 : TriangleData (mkAInfCat0 R) where
  Y₀ := 0
  Y₁ := 1
  Y₂ := 2
  c₁ := ⟨1, fun h => False.elim (h (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
  c₂ := ⟨1, fun h => False.elim (h (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
  c₃ := ⟨1, fun h => False.elim (h (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
  h₁ := 0
  h₂ := 0
  h₃ := 0
  μ₁_c₁ := rfl
  μ₁_c₂ := rfl
  μ₁_c₃ := rfl
  dh₁ := by dsimp only [mkAInfCat0]; rw [zero_add]; exact Subtype.ext (by simp [qμ₂, qHom_zero_val])
  dh₂ := by dsimp only [mkAInfCat0]; rw [zero_add]; exact Subtype.ext (by simp [qμ₂, qHom_zero_val])
  dh₃ := by dsimp only [mkAInfCat0]; rw [zero_add]; exact Subtype.ext (by simp [qμ₂, qHom_zero_val])

private def mkTriangle1 : TriangleData (mkAInfCat1 R) where
  Y₀ := 0
  Y₁ := 1
  Y₂ := 2
  c₁ := ⟨1, fun h => False.elim (h (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
  c₂ := ⟨1, fun h => False.elim (h (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
  c₃ := ⟨1, fun h => False.elim (h (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
  h₁ := 0
  h₂ := 0
  h₃ := 0
  μ₁_c₁ := rfl
  μ₁_c₂ := rfl
  μ₁_c₃ := rfl
  dh₁ := by dsimp only [mkAInfCat1]; rw [zero_add]; exact Subtype.ext (by simp [qμ₂, qHom_zero_val])
  dh₂ := by dsimp only [mkAInfCat1]; rw [zero_add]; exact Subtype.ext (by simp [qμ₂, qHom_zero_val])
  dh₃ := by dsimp only [mkAInfCat1]; rw [zero_add]; exact Subtype.ext (by simp [qμ₂, qHom_zero_val])

private lemma part3 [Nontrivial R] :
    ∃ (Ob : Type) (Hom : Ob → Ob → ℤ → Type)
      (_instG : ∀ X Y k, AddCommGroup (Hom X Y k))
      (_instM : ∀ X Y k, Module R (Hom X Y k))
      (A₀ A₁ : AInfCat R Ob Hom) (T₀ : TriangleData A₀) (T₁ : TriangleData A₁),
      (∀ X Y k l hl x, A₀.μ₁ (X := X) (Y := Y) (k := k) (l := l) hl x = A₁.μ₁ hl x) ∧
      (∀ X Y Z k₂ k₁ l hl x y, A₀.μ₂ (X := X) (Y := Y) (Z := Z) (k₂ := k₂) (k₁ := k₁) (l := l) hl x y = A₁.μ₂ hl x y) ∧
      (∀ X, A₀.e X = A₁.e X) ∧
      (T₀.Y₀ = T₁.Y₀ ∧ T₀.Y₁ = T₁.Y₁ ∧ T₀.Y₂ = T₁.Y₂) ∧
      (∀ W X Y Z k₃ k₂ k₁ l hl x₃ x₂ x₁,
        A₀.μ₃ (W := W) (X := X) (Y := Y) (Z := Z) (k₃ := k₃) (k₂ := k₂) (k₁ := k₁) (l := l) hl x₃ x₂ x₁ = 0) ∧
      (∃ W X Y Z k₃ k₂ k₁ l hl x₃ x₂ x₁,
        A₁.μ₃ (W := W) (X := X) (Y := Y) (Z := Z) (k₃ := k₃) (k₂ := k₂) (k₁ := k₁) (l := l) hl x₃ x₂ x₁ ≠ 0) ∧
      ¬ IsQuasiIsoOnCone A₀ T₀ ∧
      IsQuasiIsoOnCone A₁ T₁ := by
  let A₀ := mkAInfCat0 R
  let A₁ := mkAInfCat1 R
  let T₀ := mkTriangle0 R
  let T₁ := mkTriangle1 R
  refine ⟨Fin 3, QHom R, qHomAddCommGroup R, qHomModule R, A₀, A₁, T₀, T₁,
    fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ => rfl,
    fun _ => rfl,
    ⟨rfl, rfl, rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
    ?_, ?_, ?_⟩
  · refine ⟨2, 0, 1, 2, 0, 0, 1, 0, by omega, T₁.c₂, T₁.c₁, T₁.c₃, ?_⟩
    intro h0
    have hval := congrArg Subtype.val h0
    simp [A₁, mkAInfCat1, qμ₃_nonzero, T₁, mkTriangle1, qHom_zero_val] at hval
  · intro hqi
    obtain ⟨c, _, b, hb⟩ := (hqi T₀.Y₂ 0).1 (A₀.e T₀.Y₂) rfl
    have hval : (coneMap T₀ c - A₀.e T₀.Y₂).1 = (A₀.μ₁ (by omega : (0 : ℤ) = (0 - 1) + 1) b).1 :=
      congrArg Subtype.val hb
    rw [qHom_sub_val] at hval
    simp only [coneMap, qHom_add_val] at hval
    simp [A₀, mkAInfCat0, T₀, mkTriangle0, qμ₂, qHom_zero_val] at hval
  · apply seidel_lemma_3_7 A₁ T₁
    · refine ⟨0, Subtype.ext ?_⟩
      simp only [massey0, qHom_add_val, qHom_sub_val]
      simp [A₁, mkAInfCat1, T₁, mkTriangle1, qμ₂, qμ₃_nonzero, tripleProp, qHom_zero_val]
    · refine ⟨0, Subtype.ext ?_⟩
      simp only [massey1, qHom_add_val, qHom_sub_val]
      simp [A₁, mkAInfCat1, T₁, mkTriangle1, qμ₂, qμ₃_nonzero, tripleProp, qHom_zero_val]
    · refine ⟨0, Subtype.ext ?_⟩
      simp only [massey2, qHom_add_val, qHom_sub_val]
      simp [A₁, mkAInfCat1, T₁, mkTriangle1, qμ₂, qμ₃_nonzero, tripleProp, qHom_zero_val]

end Part3

end OMA.P_mo_503900

theorem OMA.solution : type_of% @OMA.S_mo_503900.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ Ob Hom _ _ A T
    exact ⟨OMA.P_mo_503900.coneDiff_sq A T,
      OMA.P_mo_503900.coneMap_chain A T,
      OMA.P_mo_503900.coneInv_chain A T,
      OMA.P_mo_503900.massey0_cocycle A T,
      OMA.P_mo_503900.massey1_cocycle A T,
      OMA.P_mo_503900.massey2_cocycle A T⟩
  · intro R _ Ob Hom _ _ A T h₀ h₁ h₂
    refine ⟨OMA.P_mo_503900.seidel_lemma_3_7 A T h₀ h₁ h₂, ?_, ?_⟩
    · intro X k a₁
      simp [OMA.S_mo_503900.coneMap, OMA.P_mo_503900.μ₂_zero_right, OMA.P_mo_503900.μ₃_zero₃]
    · intro X k a₂
      rfl
  · intro R _ _
    exact OMA.P_mo_503900.part3 R
