import OMAStatements.S_mo_339690
import Mathlib.FieldTheory.Finite.Basic

open OMA.S_mo_339690

-- Part 1: Dual 4-torsion lifting theorem

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private theorem embed2_eq_zero_iff (x : ZMod 2) : embed2 x = 0 ↔ x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
    have h2 : (2 : ZMod 4) = 0 := h
    exact absurd h2 (by decide)

private theorem vanishes_of_dual4Lift {G : Type} [AddCommGroup G]
    (ψ : G →+ ZMod 2) (χ : G →+ ZMod 4) (h : IsDual4Lift ψ χ) :
    VanishesOnTwoTorsion ψ := by
  intro g hg
  have h1 : embed2 (ψ g) = 0 := by
    rw [← h g, ← map_add, hg, map_zero]
  exact (embed2_eq_zero_iff (ψ g)).mp h1

private theorem zmod_eq_val_nsmul {m : ℕ} [NeZero m] (g : ZMod m) :
    g = g.val • (1 : ZMod m) := by
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private theorem cyclic_dual4Lift_iff (m : ℕ) (hm : 1 ≤ m) (ψ : ZMod m →+ ZMod 2) :
    (∃ χ : ZMod m →+ ZMod 4, IsDual4Lift ψ χ) ↔ VanishesOnTwoTorsion ψ := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨χ, hχ⟩
    exact vanishes_of_dual4Lift ψ χ hχ
  · intro hvan
    rcases zmod2_eq_zero_or_one (ψ 1) with h0 | h1
    · refine ⟨0, fun g => ?_⟩
      have hg : ψ g = 0 := by
        rw [zmod_eq_val_nsmul g, map_nsmul, h0, smul_zero]
      simp [hg]
    · have hm0 : (m : ZMod 2) = 0 := by
        have hsum : ψ (m • (1 : ZMod m)) = 0 := by
          have : m • (1 : ZMod m) = 0 := by simp
          rw [this, map_zero]
        rw [map_nsmul, h1, nsmul_eq_mul, mul_one] at hsum
        exact hsum
      have h2m : 2 ∣ m := (ZMod.natCast_eq_zero_iff m 2).mp hm0
      rcases h2m with ⟨k, rfl⟩
      have hgk : (k : ZMod (2 * k)) + (k : ZMod (2 * k)) = 0 := by
        have : (k : ZMod (2 * k)) + (k : ZMod (2 * k)) = ((2 * k : ℕ) : ZMod (2 * k)) := by
          push_cast; ring
        rw [this, ZMod.natCast_self]
      have hk0 : (k : ZMod 2) = 0 := by
        have hvk := hvan (k : ZMod (2 * k)) hgk
        have hksmul : (k : ZMod (2 * k)) = k • (1 : ZMod (2 * k)) := by
          rw [nsmul_eq_mul, mul_one]
        rw [hksmul, map_nsmul, h1, nsmul_eq_mul, mul_one] at hvk
        exact hvk
      have h2k : 2 ∣ k := (ZMod.natCast_eq_zero_iff k 2).mp hk0
      have h4m : 4 ∣ 2 * k := by
        rcases h2k with ⟨j, rfl⟩
        exact ⟨j, by ring⟩
      let χ : ZMod (2 * k) →+ ZMod 4 := (ZMod.castHom h4m (ZMod 4)).toAddMonoidHom
      refine ⟨χ, fun g => ?_⟩
      rw [zmod_eq_val_nsmul g, map_nsmul, map_nsmul, map_nsmul, h1]
      have hχ1 : χ 1 = 1 := map_one (ZMod.castHom h4m (ZMod 4))
      rw [hχ1, ← smul_add]
      rfl

private theorem prod_dual4Lift_iff {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    (ψ : G₁ × G₂ →+ ZMod 2) :
    (∃ χ : G₁ × G₂ →+ ZMod 4, IsDual4Lift ψ χ) ↔
      (∃ χ₁ : G₁ →+ ZMod 4, IsDual4Lift (ψ.comp (AddMonoidHom.inl G₁ G₂)) χ₁) ∧
      (∃ χ₂ : G₂ →+ ZMod 4, IsDual4Lift (ψ.comp (AddMonoidHom.inr G₁ G₂)) χ₂) := by
  constructor
  · rintro ⟨χ, hχ⟩
    exact ⟨⟨χ.comp (AddMonoidHom.inl G₁ G₂), fun g₁ => hχ (g₁, 0)⟩,
      ⟨χ.comp (AddMonoidHom.inr G₁ G₂), fun g₂ => hχ (0, g₂)⟩⟩
  · rintro ⟨⟨χ₁, h₁⟩, ⟨χ₂, h₂⟩⟩
    refine ⟨χ₁.coprod χ₂, fun ⟨g₁, g₂⟩ => ?_⟩
    simp only [AddMonoidHom.coprod_apply]
    have hsplit : (g₁, g₂) = (g₁, (0 : G₂)) + ((0 : G₁), g₂) := by ext <;> simp
    calc χ₁ g₁ + χ₂ g₂ + (χ₁ g₁ + χ₂ g₂)
        = (χ₁ g₁ + χ₁ g₁) + (χ₂ g₂ + χ₂ g₂) := by ring
      _ = embed2 (ψ (g₁, 0)) + embed2 (ψ (0, g₂)) := by rw [h₁ g₁, h₂ g₂]; rfl
      _ = embed2 (ψ (g₁, 0) + ψ (0, g₂)) := (map_add embed2 _ _).symm
      _ = embed2 (ψ (g₁, g₂)) := by rw [← map_add, ← hsplit]

private theorem cyclic_surj_dual4_iff (m : ℕ) (_hm : 1 ≤ m) :
    (∃ χ : ZMod m →+ ZMod 4, Function.Surjective χ) ↔ 4 ∣ m := by
  constructor
  · rintro ⟨χ, hsurj⟩
    rcases hsurj 1 with ⟨g, hg⟩
    have hm0 : (m : ZMod 4) = 0 := by
      have hmg : m • g = 0 := by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have h1 : m • χ g = 0 := by rw [← map_nsmul, hmg, map_zero]
      rwa [hg, nsmul_eq_mul, mul_one] at h1
    exact (ZMod.natCast_eq_zero_iff m 4).mp hm0
  · intro h4
    refine ⟨(ZMod.castHom h4 (ZMod 4)).toAddMonoidHom, fun y => ?_⟩
    refine ⟨(y.val : ZMod m), ?_⟩
    simp

-- Part 2: General Rédei matrix kernel & second-kind splitting equivalence

private theorem redei_row_sum {t : ℕ} (R : Matrix (Fin t) (Fin t) (ZMod 2))
    (hR : IsRedeiMatrix R) (i : Fin t) :
    ∑ j : Fin t, R i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hR i]
  exact zmod2_add_self (R i i)

private theorem redei_mulVec_eq_filter_one {t : ℕ} (R : Matrix (Fin t) (Fin t) (ZMod 2))
    (v : Fin t → ZMod 2) (i : Fin t) :
    Matrix.mulVec R v i = ∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases zmod2_eq_zero_or_one (v j) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem redei_filter_zero_eq_filter_one {t : ℕ} (R : Matrix (Fin t) (Fin t) (ZMod 2))
    (hR : IsRedeiMatrix R) (v : Fin t → ZMod 2) (i : Fin t) :
    ∑ j ∈ Finset.univ.filter (fun j => v j = 0), R i j =
      ∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j := by
  have hpart :
      (∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j) +
      (∑ j ∈ Finset.univ.filter (fun j => v j = 0), R i j) =
      ∑ j : Fin t, R i j := by
    have hcomp : Finset.univ.filter (fun j : Fin t => v j = 0) =
        Finset.univ.filter (fun j : Fin t => ¬ (v j = 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_eq_zero_or_one (v j) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcomp]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => v j = 1) (fun j => R i j)
  rw [redei_row_sum R hR i] at hpart
  have hadd : (∑ j ∈ Finset.univ.filter (fun j => v j = 0), R i j) =
      (∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j) +
      ((∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j) +
        (∑ j ∈ Finset.univ.filter (fun j => v j = 0), R i j)) := by
    rw [← add_assoc, zmod2_add_self, zero_add]
  rw [hpart, add_zero] at hadd
  exact hadd

private theorem redei_splitting_iff {t : ℕ} (R : Matrix (Fin t) (Fin t) (ZMod 2))
    (hR : IsRedeiMatrix R) (v : Fin t → ZMod 2) :
    IsRedeiSplitting R v ↔ Matrix.mulVec R v = 0 := by
  constructor
  · rintro ⟨h0, h1⟩
    ext i
    simp only [Pi.zero_apply]
    rw [redei_mulVec_eq_filter_one]
    rcases zmod2_eq_zero_or_one (v i) with hvi | hvi
    · exact h0 i hvi
    · rw [← redei_filter_zero_eq_filter_one R hR v i]
      exact h1 i hvi
  · intro hmv
    constructor
    · intro i _
      have hi := congrFun hmv i
      simp only [Pi.zero_apply] at hi
      rwa [redei_mulVec_eq_filter_one] at hi
    · intro i _
      rw [redei_filter_zero_eq_filter_one R hR v i]
      have hi := congrFun hmv i
      simp only [Pi.zero_apply] at hi
      rwa [redei_mulVec_eq_filter_one] at hi

-- Part 3: Concrete reduced binary quadratic forms for D = 15, 20, 39, 56

private theorem reduced_bound_sq {D a b c : ℤ} (h : IsReducedForm D a b c) :
    3 * a ^ 2 ≤ D := by
  rcases h with ⟨hdisc, ha, hac, hlb, hub, _⟩
  have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
  nlinarith

private theorem reduced_15 (a b c : ℤ) :
    IsReducedForm 15 a b c ↔ (a, b, c) = (1, 1, 4) ∨ (a, b, c) = (2, 1, 2) := by
  constructor
  · intro h
    have h3 := reduced_bound_sq h
    rcases h with ⟨hdisc, ha, hac, hlb, hub, hbd⟩
    have ha2 : a ≤ 2 := by nlinarith
    have hcases : a = 1 ∨ a = 2 := by omega
    rcases hcases with rfl | rfl
    · have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl <;> (norm_num at hdisc; simp; omega)
    · have hb : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases hb with rfl | rfl | rfl | rfl <;> (norm_num at hdisc; simp; omega)
  · rintro (h | h) <;>
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      unfold IsReducedForm
      norm_num

private theorem reduced_20 (a b c : ℤ) :
    IsReducedForm 20 a b c ↔ (a, b, c) = (1, 0, 5) ∨ (a, b, c) = (2, 2, 3) := by
  constructor
  · intro h
    have h3 := reduced_bound_sq h
    rcases h with ⟨hdisc, ha, hac, hlb, hub, hbd⟩
    have ha2 : a ≤ 2 := by nlinarith
    have hcases : a = 1 ∨ a = 2 := by omega
    rcases hcases with rfl | rfl
    · have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl <;> (norm_num at hdisc; simp; omega)
    · have hb : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases hb with rfl | rfl | rfl | rfl <;> (norm_num at hdisc; simp; omega)
  · rintro (h | h) <;>
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      unfold IsReducedForm
      norm_num

private theorem reduced_39 (a b c : ℤ) :
    IsReducedForm 39 a b c ↔
      (a, b, c) = (1, 1, 10) ∨ (a, b, c) = (2, -1, 5) ∨
      (a, b, c) = (2, 1, 5) ∨ (a, b, c) = (3, 3, 4) := by
  constructor
  · intro h
    have h3 := reduced_bound_sq h
    rcases h with ⟨hdisc, ha, hac, hlb, hub, hbd⟩
    have ha3 : a ≤ 3 := by nlinarith
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl <;> (norm_num at hdisc; simp; omega)
    · have hb : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases hb with rfl | rfl | rfl | rfl <;> (norm_num at hdisc; simp; omega)
    · have hb : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> (norm_num at hdisc; simp; omega)
  · rintro (h | h | h | h) <;>
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      unfold IsReducedForm
      norm_num

private theorem reduced_56 (a b c : ℤ) :
    IsReducedForm 56 a b c ↔
      (a, b, c) = (1, 0, 14) ∨ (a, b, c) = (2, 0, 7) ∨
      (a, b, c) = (3, -2, 5) ∨ (a, b, c) = (3, 2, 5) := by
  constructor
  · intro h
    have h3 := reduced_bound_sq h
    rcases h with ⟨hdisc, ha, hac, hlb, hub, hbd⟩
    have ha4 : a ≤ 4 := by nlinarith
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl <;> (norm_num at hdisc; simp; omega)
    · have hb : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases hb with rfl | rfl | rfl | rfl <;> (norm_num at hdisc; simp; omega)
    · have hb : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> (norm_num at hdisc; simp; omega)
    · have hb : b = -3 ∨ b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (norm_num at hdisc; simp; omega)
  · rintro (h | h | h | h) <;>
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      unfold IsReducedForm
      norm_num

-- Part 4: Euler 4th-power residue criterion

private theorem euler_fourth_power_criterion (p : ℕ) [Fact (Nat.Prime p)]
    (hp4 : p % 4 = 1) (a : ZMod p) (ha : a ≠ 0) (h4 : ∃ x : ZMod p, x ^ 4 = a) :
    a ^ ((p - 1) / 4) = 1 := by
  rcases h4 with ⟨x, rfl⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact ha (by simp)
  rw [← pow_mul]
  have hexp : 4 * ((p - 1) / 4) = p - 1 := by omega
  rw [hexp]
  exact ZMod.pow_card_sub_one_eq_one hx0

theorem OMA.solution : type_of% @OMA.S_mo_339690.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun G _ ψ χ h => vanishes_of_dual4Lift ψ χ h,
      fun m hm ψ => cyclic_dual4Lift_iff m hm ψ,
      fun G₁ G₂ _ _ ψ => prod_dual4Lift_iff ψ,
      fun m hm => cyclic_surj_dual4_iff m hm⟩
  · intro t R hR
    refine ⟨redei_row_sum R hR, ?_, redei_splitting_iff R hR⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
    exact redei_row_sum R hR i
  · refine ⟨reduced_15, by decide, by decide, reduced_20, by decide,
      reduced_39, ⟨6, by decide⟩, ⟨1, by decide⟩,
      reduced_56, ⟨1, by decide⟩, by decide⟩
  · refine ⟨fun p _ hp4 a ha h4 => euler_fourth_power_criterion p hp4 a ha h4,
      ⟨by decide, by decide⟩, ⟨by decide, ⟨18, by decide⟩⟩⟩
