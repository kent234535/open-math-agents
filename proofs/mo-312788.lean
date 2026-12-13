import OMAStatements.S_mo_312788
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace OMA.P_mo_312788

private def mulHom : ℤ →+ ℤ →+ ℤ where
  toFun a :=
    { toFun := fun b => a * b
      map_zero' := mul_zero a
      map_add' := mul_add a }
  map_zero' := AddMonoidHom.ext fun b => zero_mul b
  map_add' a1 a2 := AddMonoidHom.ext fun b => add_mul a1 a2 b

private def s2xs2Cup : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ where
  toFun a :=
    { toFun := fun b => a.1 * b.2 + a.2 * b.1
      map_zero' := by simp
      map_add' := fun b1 b2 => by dsimp; ring }
  map_zero' := AddMonoidHom.ext fun b => by simp
  map_add' a1 a2 := AddMonoidHom.ext fun b => by dsimp; ring

private def doubleHom : ℤ →+ ℤ where
  toFun a := 2 * a
  map_zero' := mul_zero 2
  map_add' := mul_add 2

private lemma two_mul_mod4_cast (m : ℤ) :
    let q : ZMod 4 := ((2 * m : ℤ) : ZMod 4)
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) q = 0 ∧
      ∃ k : ZMod 2, q = 2 * (k.val : ZMod 4) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [Int.cast_mul, map_mul]
    have h2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) ((2 : ℤ) : ZMod 4) = 0 := by decide
    rw [h2, zero_mul]
  · refine ⟨(m : ZMod 2), ?_⟩
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := Int.emod_two_eq_zero_or_one m
    have hdiv : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
    have h4 : (4 : ZMod 4) = 0 := by decide
    have h2z : (2 : ZMod 2) = 0 := by decide
    rcases hmod with h0 | h1
    · have hm : m = 2 * (m / 2) := by omega
      have hmz : (m : ZMod 2) = 0 := by
        rw [hm]; push_cast; rw [h2z, zero_mul]
      rw [hmz]
      change ((2 * m : ℤ) : ZMod 4) = 2 * ((0 : ℕ) : ZMod 4)
      rw [hm]
      have h4m : (2 * (2 * (m / 2)) : ℤ) = 4 * (m / 2) := by ring
      rw [h4m]
      push_cast
      rw [h4, zero_mul, mul_zero]
    · have hm : m = 2 * (m / 2) + 1 := by omega
      have hmz : (m : ZMod 2) = 1 := by
        rw [hm]; push_cast; rw [h2z, zero_mul, zero_add]
      rw [hmz]
      have hv : ((1 : ZMod 2).val : ℕ) = 1 := by decide
      rw [hv]
      rw [hm]
      have h4m : (2 * (2 * (m / 2) + 1) : ℤ) = 4 * (m / 2) + 2 := by ring
      rw [h4m]
      push_cast
      rw [h4, zero_mul, zero_add, mul_one]

private lemma part1
    (C1 C2 C3 C4 C5 : Type)
    [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3] [AddCommGroup C4] [AddCommGroup C5]
    (δ1 : C1 →+ C2) (δ2 : C2 →+ C3) (δ3 : C3 →+ C4) (δ4 : C4 →+ C5)
    (cup12 : C1 →+ C2 →+ C3) (cup21 : C2 →+ C1 →+ C3)
    (cup13 : C1 →+ C3 →+ C4) (cup31 : C3 →+ C1 →+ C4)
    (cup22 : C2 →+ C2 →+ C4)
    (cup23 : C2 →+ C3 →+ C5) (cup32 : C3 →+ C2 →+ C5)
    (cup1_22 : C2 →+ C2 →+ C3) (cup1_13 : C1 →+ C3 →+ C3)
    (cup1_23 : C2 →+ C3 →+ C4) (cup1_32 : C3 →+ C2 →+ C4)
    (cup1_33 : C3 →+ C3 →+ C5)
    (hδ21 : ∀ z : C1, δ2 (δ1 z) = 0)
    (hδ32 : ∀ x : C2, δ3 (δ2 x) = 0)
    (hcup12 : ∀ z : C1, ∀ x : C2, δ3 (cup12 z x) = cup22 (δ1 z) x - cup13 z (δ2 x))
    (hcup21 : ∀ x : C2, ∀ z : C1, δ3 (cup21 x z) = cup31 (δ2 x) z + cup22 x (δ1 z))
    (hcup22 : ∀ x y : C2, δ4 (cup22 x y) = cup32 (δ2 x) y + cup23 x (δ2 y))
    (hcup1_22 : ∀ x y : C2,
      δ3 (cup1_22 x y) = cup22 y x - cup22 x y + cup1_32 (δ2 x) y - cup1_23 x (δ2 y))
    (hcup1_13 : ∀ z : C1, ∀ b : C3, δ3 b = 0 →
      δ3 (cup1_13 z b) = -cup13 z b - cup31 b z + cup1_23 (δ1 z) b)
    (hcup1_23 : ∀ x : C2, ∀ b : C3, δ3 b = 0 →
      δ4 (cup1_23 x b) = cup23 x b - cup32 b x + cup1_33 (δ2 x) b) :
    let P : C2 → C4 := fun x => cup22 x x + cup1_23 x (δ2 x)
    (∀ x : C2, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) → ∃ w : C5, δ4 (P x) = 4 • w) ∧
    (∀ x y : C2, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) →
      ∃ c : C3, ∃ d : C4, P (x + 2 • y) - P x = δ3 c + 4 • d) ∧
    (∀ x : C2, ∀ z : C1, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) →
      ∃ c : C3, ∃ d : C4, P (x + δ1 z) - P x = δ3 c + 4 • d) ∧
    (∀ x : C2, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) →
      ∃ d : C4, P x - cup22 x x = 2 • d) ∧
    (∀ x y : C2, δ2 x = 0 → δ2 y = 0 →
      P (x + y) - P x - P y - 2 • cup22 x y = δ3 (cup1_22 x y)) := by
  intro P
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨b, hb, _⟩
    refine ⟨cup23 x b + cup1_33 b b, ?_⟩
    show δ4 (cup22 x x + cup1_23 x (δ2 x)) = 4 • (cup23 x b + cup1_33 b b)
    rw [map_add, hcup22, hcup1_23 x (δ2 x) (hδ32 x), hb]
    simp only [map_nsmul, AddMonoidHom.nsmul_apply]
    abel
  · rintro x y ⟨b, hb, _⟩
    refine ⟨-(2 • cup1_22 x y),
      cup22 y x + cup22 y y + cup1_23 y b + cup1_23 y (δ2 y) + cup1_32 b y, ?_⟩
    show (cup22 (x + 2 • y) (x + 2 • y) + cup1_23 (x + 2 • y) (δ2 (x + 2 • y))) -
        (cup22 x x + cup1_23 x (δ2 x)) =
      δ3 (-(2 • cup1_22 x y)) +
        4 • (cup22 y x + cup22 y y + cup1_23 y b + cup1_23 y (δ2 y) + cup1_32 b y)
    rw [map_neg, map_nsmul, hcup1_22]
    simp only [map_add, AddMonoidHom.add_apply, map_nsmul, AddMonoidHom.nsmul_apply, hb]
    abel
  · rintro x z ⟨b, hb, _⟩
    refine ⟨cup12 z (δ1 z) + cup12 z x + cup21 x z + cup1_13 z (δ2 x), cup13 z b, ?_⟩
    show (cup22 (x + δ1 z) (x + δ1 z) + cup1_23 (x + δ1 z) (δ2 (x + δ1 z))) -
        (cup22 x x + cup1_23 x (δ2 x)) =
      δ3 (cup12 z (δ1 z) + cup12 z x + cup21 x z + cup1_13 z (δ2 x)) + 4 • cup13 z b
    simp only [map_add, AddMonoidHom.add_apply, hδ21, add_zero, hcup12, hcup21,
      hcup1_13 z (δ2 x) (hδ32 x), map_zero]
    simp only [hb, map_nsmul]
    abel
  · rintro x ⟨b, hb, _⟩
    refine ⟨cup1_23 x b, ?_⟩
    show (cup22 x x + cup1_23 x (δ2 x)) - cup22 x x = 2 • cup1_23 x b
    rw [hb, map_nsmul]
    abel
  · intro x y hx hy
    show (cup22 (x + y) (x + y) + cup1_23 (x + y) (δ2 (x + y))) -
        (cup22 x x + cup1_23 x (δ2 x)) - (cup22 y y + cup1_23 y (δ2 y)) -
        2 • cup22 x y = δ3 (cup1_22 x y)
    rw [hcup1_22]
    simp only [map_add, AddMonoidHom.add_apply, hx, hy, add_zero, map_zero, AddMonoidHom.zero_apply]
    abel

private lemma part2
    (C2 C3 C4 : Type) [AddCommGroup C2] [AddCommGroup C3] [AddCommGroup C4]
    (δ2 : C2 →+ C3) (δ3 : C3 →+ C4)
    (cup22 : C2 →+ C2 →+ C4) (cup1_23 : C2 →+ C3 →+ C4)
    (ev : C4 →+ ℤ) (ν2 : C2)
    (hev : ∀ c : C3, ev (δ3 c) = 0)
    (hν2 : ∃ u : C2, ν2 = 2 • u)
    (hwu : ∀ x : C2, (∃ b : C3, δ2 x = 2 • b) →
      ∃ c : C3, ∃ d : C4, cup22 x x - cup22 x ν2 = δ3 c + 2 • d)
    (x : C2) (hx : ∃ b : C3, δ2 x = 2 • b) :
    let q : ZMod 4 := (ev (cup22 x x + cup1_23 x (δ2 x)) : ZMod 4)
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) q = 0 ∧
      ∃ k : ZMod 2, q = 2 * (k.val : ZMod 4) := by
  rcases hν2 with ⟨u, hu⟩
  rcases hx with ⟨b, hb⟩
  rcases hwu x ⟨b, hb⟩ with ⟨c, d, hcd⟩
  have hcc : cup22 x x = (cup22 x x - cup22 x ν2) + cup22 x ν2 := by abel
  have heq : ev (cup22 x x + cup1_23 x (δ2 x)) =
      2 * (ev d + ev (cup22 x u) + ev (cup1_23 x b)) := by
    rw [map_add, hcc, hcd, hu, hb]
    simp only [map_add, map_nsmul, hev, zero_add, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  dsimp only
  rw [heq]
  exact two_mul_mod4_cast (ev d + ev (cup22 x u) + ev (cup1_23 x b))

private lemma part3_s2xs2 :
    ∃ (C1 C2 C3 C4 C5 : Type)
      (_ : AddCommGroup C1) (_ : AddCommGroup C2) (_ : AddCommGroup C3)
      (_ : AddCommGroup C4) (_ : AddCommGroup C5)
      (δ1 : C1 →+ C2) (δ2 : C2 →+ C3) (δ3 : C3 →+ C4) (δ4 : C4 →+ C5)
      (cup12 : C1 →+ C2 →+ C3) (cup21 : C2 →+ C1 →+ C3)
      (cup13 : C1 →+ C3 →+ C4) (cup31 : C3 →+ C1 →+ C4)
      (cup22 : C2 →+ C2 →+ C4)
      (cup23 : C2 →+ C3 →+ C5) (cup32 : C3 →+ C2 →+ C5)
      (cup1_22 : C2 →+ C2 →+ C3) (cup1_13 : C1 →+ C3 →+ C3)
      (cup1_23 : C2 →+ C3 →+ C4) (cup1_32 : C3 →+ C2 →+ C4)
      (cup1_33 : C3 →+ C3 →+ C5) (ev : C4 →+ ℤ),
      (∀ z : C1, δ2 (δ1 z) = 0) ∧
      (∀ x : C2, δ3 (δ2 x) = 0) ∧
      (∀ z : C1, ∀ x : C2, δ3 (cup12 z x) = cup22 (δ1 z) x - cup13 z (δ2 x)) ∧
      (∀ x : C2, ∀ z : C1, δ3 (cup21 x z) = cup31 (δ2 x) z + cup22 x (δ1 z)) ∧
      (∀ x y : C2, δ4 (cup22 x y) = cup32 (δ2 x) y + cup23 x (δ2 y)) ∧
      (∀ x y : C2, δ3 (cup1_22 x y) = cup22 y x - cup22 x y + cup1_32 (δ2 x) y - cup1_23 x (δ2 y)) ∧
      (∀ z : C1, ∀ b : C3, δ3 b = 0 →
        δ3 (cup1_13 z b) = -cup13 z b - cup31 b z + cup1_23 (δ1 z) b) ∧
      (∀ x : C2, ∀ b : C3, δ3 b = 0 →
        δ4 (cup1_23 x b) = cup23 x b - cup32 b x + cup1_33 (δ2 x) b) ∧
      (∀ c : C3, ev (δ3 c) = 0) ∧
      (∀ x : C2, δ2 x = 0) ∧
      (∀ x : C2, (ev (cup22 x x) : ZMod 2) = 0) ∧
      ∃ e1 e2 : C2,
        (ev (cup22 e1 e1 + cup1_23 e1 (δ2 e1)) : ZMod 4) = 0 ∧
        (ev (cup22 e2 e2 + cup1_23 e2 (δ2 e2)) : ZMod 4) = 0 ∧
        (ev (cup22 (e1 + e2) (e1 + e2) + cup1_23 (e1 + e2) (δ2 (e1 + e2))) : ZMod 4) = 2 ∧
        (ev (cup22 (e1 + e2) 0 + cup1_23 (e1 + e2) (δ2 (e1 + e2))) : ZMod 4) = 0 := by
  refine ⟨ℤ, ℤ × ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 0, 0, 0, 0, 0, 0, 0, 0, s2xs2Cup, 0, 0, 0, 0, 0, 0, 0, AddMonoidHom.id ℤ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rfl
  · intro _; rfl
  · intro _ _; simp
  · intro _ _; simp
  · intro _ _; simp
  · intro x y
    change (0 : ℤ) = (y.1 * x.2 + y.2 * x.1) - (x.1 * y.2 + x.2 * y.1) + 0 - 0
    ring
  · intro _ _ _; simp
  · intro _ _ _; simp
  · intro _; rfl
  · intro _; rfl
  · intro x
    have h2 : x.1 * x.2 + x.2 * x.1 = 2 * (x.1 * x.2) := by ring
    change ((x.1 * x.2 + x.2 * x.1 : ℤ) : ZMod 2) = 0
    rw [h2]
    push_cast
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [hz, zero_mul]
  · refine ⟨(1, 0), (0, 1), ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide

private lemma part4_cp2 :
    ∃ (C2 C4 : Type) (_ : AddCommGroup C2) (_ : AddCommGroup C4)
      (cup22 : C2 →+ C2 →+ C4) (ev : C4 →+ ℤ) (ν2 h : C2),
      (∀ x : C2, (ev (cup22 x x) : ZMod 2) = (ev (cup22 x ν2) : ZMod 2)) ∧
      (ev (cup22 h h) : ZMod 4) = 1 ∧
      ∀ k : ZMod 2, (ev (cup22 h h) : ZMod 4) ≠ 2 * (k.val : ZMod 4) := by
  refine ⟨ℤ, ℤ, inferInstance, inferInstance, mulHom, AddMonoidHom.id ℤ, 1, 1, ?_, ?_, ?_⟩
  · intro x
    change ((x * x : ℤ) : ZMod 2) = ((x * 1 : ℤ) : ZMod 2)
    rw [mul_one]
    have hmod : x % 2 = 0 ∨ x % 2 = 1 := Int.emod_two_eq_zero_or_one x
    have h2z : (2 : ZMod 2) = 0 := by decide
    rcases hmod with h0 | h1
    · have hx : x = 2 * (x / 2) := by omega
      rw [hx]; push_cast; rw [h2z, zero_mul, zero_mul]
    · have hx : x = 2 * (x / 2) + 1 := by omega
      rw [hx]; push_cast; rw [h2z, zero_mul, zero_add, mul_one]
  · decide
  · exact (by decide : ∀ k : ZMod 2, (1 : ZMod 4) ≠ 2 * (k.val : ZMod 4))

private lemma part5_torsion :
    ∃ (C1 C2 C3 C4 C5 : Type)
      (_ : AddCommGroup C1) (_ : AddCommGroup C2) (_ : AddCommGroup C3)
      (_ : AddCommGroup C4) (_ : AddCommGroup C5)
      (δ1 : C1 →+ C2) (δ2 : C2 →+ C3) (δ3 : C3 →+ C4) (δ4 : C4 →+ C5)
      (cup12 : C1 →+ C2 →+ C3) (cup21 : C2 →+ C1 →+ C3)
      (cup13 : C1 →+ C3 →+ C4) (cup31 : C3 →+ C1 →+ C4)
      (cup22 : C2 →+ C2 →+ C4)
      (cup23 : C2 →+ C3 →+ C5) (cup32 : C3 →+ C2 →+ C5)
      (cup1_22 : C2 →+ C2 →+ C3) (cup1_13 : C1 →+ C3 →+ C3)
      (cup1_23 : C2 →+ C3 →+ C4) (cup1_32 : C3 →+ C2 →+ C4)
      (cup1_33 : C3 →+ C3 →+ C5) (ev : C4 →+ ℤ),
      (∀ z : C1, δ2 (δ1 z) = 0) ∧
      (∀ x : C2, δ3 (δ2 x) = 0) ∧
      (∀ z : C1, ∀ x : C2, δ3 (cup12 z x) = cup22 (δ1 z) x - cup13 z (δ2 x)) ∧
      (∀ x : C2, ∀ z : C1, δ3 (cup21 x z) = cup31 (δ2 x) z + cup22 x (δ1 z)) ∧
      (∀ x y : C2, δ4 (cup22 x y) = cup32 (δ2 x) y + cup23 x (δ2 y)) ∧
      (∀ x y : C2, δ3 (cup1_22 x y) = cup22 y x - cup22 x y + cup1_32 (δ2 x) y - cup1_23 x (δ2 y)) ∧
      (∀ z : C1, ∀ b : C3, δ3 b = 0 →
        δ3 (cup1_13 z b) = -cup13 z b - cup31 b z + cup1_23 (δ1 z) b) ∧
      (∀ x : C2, ∀ b : C3, δ3 b = 0 →
        δ4 (cup1_23 x b) = cup23 x b - cup32 b x + cup1_33 (δ2 x) b) ∧
      (∀ c : C3, ev (δ3 c) = 0) ∧
      (∀ x y : C2, cup22 x y = 0) ∧
      ∃ x : C2, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) ∧
        (ev (cup22 x x + cup1_23 x (δ2 x)) : ZMod 4) = 2 := by
  refine ⟨ℤ, ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 0, doubleHom, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, mulHom, mulHom, 0,
    AddMonoidHom.id ℤ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rfl
  · intro _; rfl
  · intro _ _; simp
  · intro _ _; simp
  · intro _ _; simp
  · intro x y
    change (0 : ℤ) = 0 - 0 + (2 * x) * y - x * (2 * y)
    ring
  · intro _ _ _; simp
  · intro _ _ _; simp
  · intro _; rfl
  · intro _ _; rfl
  · refine ⟨1, ⟨1, rfl, rfl⟩, ?_⟩
    decide

end OMA.P_mo_312788

open OMA.P_mo_312788 in
theorem OMA.solution : type_of% @OMA.S_mo_312788.main :=
  ⟨part1, part2, part3_s2xs2, part4_cp2, part5_torsion⟩
