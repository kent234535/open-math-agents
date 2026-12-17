import OMAStatements.S_mo_476921

namespace OMA.P_mo_476921

open OMA.S_mo_476921

private lemma omega_zero {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) : S.omega 0 = 1 := by
  have h : S.omega 0 = S.omega 0 * S.omega 0 := by
    have h0 := S.omega_add 0 0
    rw [add_zero] at h0
    exact h0
  have hpos : S.omega 0 ≠ 0 := (S.omega_pos 0).ne'
  have h1 : S.omega 0 * 1 = S.omega 0 * S.omega 0 := by rw [mul_one]; exact h
  exact (mul_left_cancel₀ hpos h1).symm

private lemma omega_neg {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) (x : F) : S.omega (-x) = (S.omega x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← S.omega_add, neg_add_cancel, omega_zero]

private lemma omega_strictMono {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) : StrictMono S.omega := by
  intro x y hxy
  have h := S.omega_dom x y hxy 1
  simpa using h

private lemma omega_laws (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) :
    S.omega 0 = 1 ∧
    (∀ x, S.omega (-x) = (S.omega x)⁻¹) ∧
    StrictMono S.omega ∧
    Function.Injective S.omega :=
  ⟨omega_zero S, omega_neg S, omega_strictMono S, (omega_strictMono S).injective⟩

private lemma fixedPoint_unique_and_infinitesimal
    (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) (c : F) (hc : 0 < c) :
    (∀ x₁ x₂, x₁ = S.omega (-c * x₁) → x₂ = S.omega (-c * x₂) → x₁ = x₂) ∧
    (∀ x, x = S.omega (-c * x) → 0 < x ∧ ∀ n : ℕ, (n : F) * x < 1) := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hx₁ hx₂
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · have h1 : -c * x₂ < -c * x₁ := by
        rw [neg_mul, neg_mul]
        exact neg_lt_neg (mul_lt_mul_of_pos_left hlt hc)
      have h2 : S.omega (-c * x₂) < S.omega (-c * x₁) := omega_strictMono S h1
      rw [← hx₁, ← hx₂] at h2
      exact absurd h2 (not_lt_of_gt hlt)
    · rfl
    · have h1 : -c * x₁ < -c * x₂ := by
        rw [neg_mul, neg_mul]
        exact neg_lt_neg (mul_lt_mul_of_pos_left hgt hc)
      have h2 : S.omega (-c * x₁) < S.omega (-c * x₂) := omega_strictMono S h1
      rw [← hx₁, ← hx₂] at h2
      exact absurd h2 (not_lt_of_gt hgt)
  · intro x hx
    have hxpos : 0 < x := by rw [hx]; exact S.omega_pos _
    refine ⟨hxpos, fun n => ?_⟩
    have hneg : -c * x < 0 := by
      rw [neg_mul]
      exact neg_lt_zero.mpr (mul_pos hc hxpos)
    have hdom := S.omega_dom (-c * x) 0 hneg n
    rw [← hx, omega_zero] at hdom
    exact hdom

private lemma rat_le_nat_mul {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    ∃ N : ℕ, q₂ ≤ (N : ℚ) * q₁ := by
  let r : ℚ := q₂ / q₁
  have hr_pos : 0 < r := div_pos hq₂ hq₁
  have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr_pos.le
  refine ⟨r.num.toNat, ?_⟩
  have hnum_eq : (r.num.toNat : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
  have hden_ge1 : (1 : ℚ) ≤ (r.den : ℚ) := by
    exact_mod_cast r.den_pos
  have hr_le : r ≤ (r.num.toNat : ℚ) := by
    rw [hnum_eq]
    have hdef : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    conv_lhs => rw [hdef]
    exact (div_le_iff₀ (by exact_mod_cast r.den_pos)).mpr
      (le_mul_of_one_le_right (by exact_mod_cast hnum_nonneg : (0 : ℚ) ≤ (r.num : ℚ)) hden_ge1)
  have hmul := mul_le_mul_of_nonneg_right hr_le hq₁.le
  rwa [div_mul_cancel₀ _ hq₁.ne'] at hmul

private lemma fixedPointSpec_not_lt {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hlt : q₁ < q₂)
    {x₁ x₂ : F} (hx₁ : x₁ = S.omega (-(q₁ : F) * x₁)) (hx₂ : x₂ = S.omega (-(q₂ : F) * x₂)) :
    False := by
  have hx₁_pos : 0 < x₁ := by rw [hx₁]; exact S.omega_pos _
  have hx₂_pos : 0 < x₂ := by rw [hx₂]; exact S.omega_pos _
  have hq₁F : (0 : F) < (q₁ : F) := Rat.cast_pos.mpr hq₁
  have hltF : (q₁ : F) < (q₂ : F) := Rat.cast_lt.mpr hlt
  rcases rat_le_nat_mul hq₁ hq₂ with ⟨N, hN⟩
  have hNF : (q₂ : F) ≤ (N : F) * (q₁ : F) := by
    have h := (Rat.cast_le (K := F)).mpr hN
    simpa [Rat.cast_mul, Rat.cast_natCast] using h
  rcases lt_trichotomy ((q₁ : F) * x₁) ((q₂ : F) * x₂) with h1 | heq | h2
  · have hneg : -(q₂ : F) * x₂ < -(q₁ : F) * x₁ := by
      rw [neg_mul, neg_mul]
      exact neg_lt_neg h1
    have hdom := S.omega_dom (-(q₂ : F) * x₂) (-(q₁ : F) * x₁) hneg N
    rw [← hx₁, ← hx₂] at hdom
    have hcontra : (q₂ : F) * x₂ < (q₁ : F) * x₁ := by
      calc
        (q₂ : F) * x₂ ≤ ((N : F) * (q₁ : F)) * x₂ := mul_le_mul_of_nonneg_right hNF hx₂_pos.le
        _ = (q₁ : F) * ((N : F) * x₂) := by rw [mul_comm (N : F) (q₁ : F), mul_assoc]
        _ < (q₁ : F) * x₁ := mul_lt_mul_of_pos_left hdom hq₁F
    exact not_lt_of_gt h1 hcontra
  · have hx_eq : x₁ = x₂ := by
      rw [hx₁, hx₂, neg_mul, neg_mul, heq]
    rw [hx_eq] at heq
    have hq_eq : (q₁ : F) = (q₂ : F) := mul_right_cancel₀ hx₂_pos.ne' heq
    exact hlt.ne (Rat.cast_injective hq_eq)
  · have hneg : -(q₁ : F) * x₁ < -(q₂ : F) * x₂ := by
      rw [neg_mul, neg_mul]
      exact neg_lt_neg h2
    have hdom : x₁ < x₂ := by
      rw [hx₁, hx₂]
      exact omega_strictMono S hneg
    have hcontra : (q₁ : F) * x₁ < (q₂ : F) * x₂ := by
      calc
        (q₁ : F) * x₁ < (q₁ : F) * x₂ := mul_lt_mul_of_pos_left hdom hq₁F
        _ < (q₂ : F) * x₂ := mul_lt_mul_of_pos_right hltF hx₂_pos
    exact not_lt_of_gt h2 hcontra

private lemma fixedPointSpec_subsingleton
    (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) (q₁ q₂ : ℚ)
    (h₁ : InFixedPointSpec S q₁) (h₂ : InFixedPointSpec S q₂) : q₁ = q₂ := by
  rcases h₁ with ⟨hq₁, x₁, hx₁⟩
  rcases h₂ with ⟨hq₂, x₂, hx₂⟩
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · exact absurd (fixedPointSpec_not_lt S hq₁ hq₂ hlt hx₁ hx₂) id
  · rfl
  · exact absurd (fixedPointSpec_not_lt S hq₂ hq₁ hgt hx₂ hx₁) id

private lemma iso_map_zero {F₁ F₂ : Type}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) : e.toEquiv 0 = 0 := by
  have h : e.toEquiv 0 + e.toEquiv 0 = e.toEquiv 0 + 0 := by
    rw [← e.map_add, add_zero, add_zero]
  exact add_left_cancel h

private lemma iso_map_one {F₁ F₂ : Type}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) : e.toEquiv 1 = 1 := by
  have hne : e.toEquiv 1 ≠ 0 := by
    intro h0
    have : e.toEquiv 1 = e.toEquiv 0 := by rw [h0, iso_map_zero]
    exact one_ne_zero (e.toEquiv.injective this)
  have h : e.toEquiv 1 * e.toEquiv 1 = e.toEquiv 1 * 1 := by
    rw [← e.map_mul, mul_one, mul_one]
  exact mul_left_cancel₀ hne h

private lemma iso_map_neg {F₁ F₂ : Type}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) (x : F₁) : e.toEquiv (-x) = -e.toEquiv x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← e.map_add, neg_add_cancel, iso_map_zero]

private lemma iso_map_nat {F₁ F₂ : Type}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) : ∀ n : ℕ, e.toEquiv (n : F₁) = (n : F₂)
  | 0 => by simpa using iso_map_zero e
  | n + 1 => by
      rw [Nat.cast_succ, Nat.cast_succ, e.map_add, iso_map_nat e n, iso_map_one]

private lemma iso_map_int {F₁ F₂ : Type}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) (z : ℤ) : e.toEquiv (z : F₁) = (z : F₂) := by
  cases z with
  | ofNat n => simpa using iso_map_nat e n
  | negSucc n =>
      rw [Int.cast_negSucc, Int.cast_negSucc, iso_map_neg, iso_map_nat e (n + 1)]

private lemma iso_map_inv {F₁ F₂ : Type}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) (x : F₁) : e.toEquiv x⁻¹ = (e.toEquiv x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, iso_map_zero, inv_zero]
  · apply eq_inv_of_mul_eq_one_left
    rw [← e.map_mul, inv_mul_cancel₀ hx, iso_map_one]

private lemma iso_map_rat {F₁ F₂ : Type}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) (q : ℚ) : e.toEquiv (q : F₁) = (q : F₂) := by
  rw [Rat.cast_def, Rat.cast_def, div_eq_mul_inv, div_eq_mul_inv,
      e.map_mul, iso_map_int, iso_map_inv, iso_map_nat]

private def iso_symm {F₁ F₂ : Type}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) : SurrealLikeIso S₂ S₁ where
  toEquiv := e.toEquiv.symm
  map_add := fun x y => by
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_add, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
  map_mul := fun x y => by
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_mul, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
  map_lt := fun x y hxy => by
    by_contra hle
    have h1 : e.toEquiv.symm y ≤ e.toEquiv.symm x := not_lt.mp hle
    rcases lt_or_eq_of_le h1 with hlt | heq
    · have h2 := e.map_lt _ _ hlt
      rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h2
      exact not_lt_of_gt hxy h2
    · exact hxy.ne (e.toEquiv.symm.injective heq).symm
  map_omega := fun x => by
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_omega, e.toEquiv.apply_symm_apply]

private lemma iso_preserves_spec_mp {F₁ F₂ : Type}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) {q : ℚ} (h : InFixedPointSpec S₁ q) :
    InFixedPointSpec S₂ q := by
  rcases h with ⟨hq, x, hx⟩
  refine ⟨hq, e.toEquiv x, ?_⟩
  calc
    e.toEquiv x = e.toEquiv (S₁.omega (-(q : F₁) * x)) := congrArg e.toEquiv hx
    _ = S₂.omega (e.toEquiv (-(q : F₁) * x)) := e.map_omega _
    _ = S₂.omega (-(q : F₂) * e.toEquiv x) := by
      rw [e.map_mul, iso_map_neg, iso_map_rat]

private lemma iso_preserves_spec (F₁ F₂ : Type)
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    (S₁ : SurrealLikeField F₁) (S₂ : SurrealLikeField F₂)
    (e : SurrealLikeIso S₁ S₂) (q : ℚ) :
    InFixedPointSpec S₁ q ↔ InFixedPointSpec S₂ q :=
  ⟨iso_preserves_spec_mp e, iso_preserves_spec_mp (iso_symm e)⟩

private lemma aut_rigidity (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) (e : SurrealLikeIso S S) :
    (∀ (q : ℚ) (x : F), 0 < q → x = S.omega (-(q : F) * x) → e.toEquiv x = x) ∧
    (∀ n : ℕ, e.toEquiv (iterOmega S n 0) = iterOmega S n 0) := by
  refine ⟨?_, ?_⟩
  · intro q x hq hx
    have hex : e.toEquiv x = S.omega (-(q : F) * e.toEquiv x) := by
      calc
        e.toEquiv x = e.toEquiv (S.omega (-(q : F) * x)) := congrArg e.toEquiv hx
        _ = S.omega (e.toEquiv (-(q : F) * x)) := e.map_omega _
        _ = S.omega (-(q : F) * e.toEquiv x) := by
          rw [e.map_mul, iso_map_neg, iso_map_rat]
    exact (fixedPoint_unique_and_infinitesimal F S (q : F) (Rat.cast_pos.mpr hq)).1
      (e.toEquiv x) x hex hx
  · intro n
    induction n with
    | zero => exact iso_map_zero e
    | succ n ih =>
        change e.toEquiv (S.omega (iterOmega S n 0)) = S.omega (iterOmega S n 0)
        rw [e.map_omega, ih]

private lemma rescale_bifurcation (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : SurrealLikeField F) (hConway : InFixedPointSpec S 1) :
    (∀ (r : ℚ) (hr : 0 < r) (q : ℚ), InFixedPointSpec (S.rescale r hr) q ↔ q = r⁻¹) ∧
    (∀ (r₁ r₂ : ℚ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂), r₁ ≠ r₂ →
      IsEmpty (SurrealLikeIso (S.rescale r₁ hr₁) (S.rescale r₂ hr₂))) := by
  rcases hConway with ⟨_, x₀, hx₀⟩
  have hspec : ∀ (r : ℚ) (hr : 0 < r) (q : ℚ), InFixedPointSpec (S.rescale r hr) q ↔ q = r⁻¹ := by
    intro r hr q
    have hmem : InFixedPointSpec (S.rescale r hr) r⁻¹ := by
      refine ⟨inv_pos.mpr hr, x₀, ?_⟩
      change x₀ = S.omega ((r : F) * (-((r⁻¹ : ℚ) : F) * x₀))
      have hrF : (r : F) ≠ 0 := (Rat.cast_pos.mpr hr).ne'
      have hmul : (r : F) * (-((r⁻¹ : ℚ) : F) * x₀) = -(1 : F) * x₀ := by
        rw [Rat.cast_inv, neg_mul, mul_neg, neg_mul, ← mul_assoc, mul_inv_cancel₀ hrF]
      rw [hmul]
      simpa using hx₀
    constructor
    · intro hq
      exact fixedPointSpec_subsingleton F (S.rescale r hr) q r⁻¹ hq hmem
    · intro hq
      rw [hq]
      exact hmem
  refine ⟨hspec, ?_⟩
  intro r₁ r₂ hr₁ hr₂ hne
  refine ⟨fun e => ?_⟩
  have h1 : InFixedPointSpec (S.rescale r₁ hr₁) r₁⁻¹ := (hspec r₁ hr₁ r₁⁻¹).mpr rfl
  have h2 : InFixedPointSpec (S.rescale r₂ hr₂) r₁⁻¹ :=
    (iso_preserves_spec F F (S.rescale r₁ hr₁) (S.rescale r₂ hr₂) e r₁⁻¹).mp h1
  have hinv : r₁⁻¹ = r₂⁻¹ := (hspec r₂ hr₂ r₁⁻¹).mp h2
  exact hne (inv_injective hinv)

end OMA.P_mo_476921

theorem OMA.solution : type_of% @OMA.S_mo_476921.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ S
    exact OMA.P_mo_476921.omega_laws F S
  · intro F _ _ _ S c hc
    exact OMA.P_mo_476921.fixedPoint_unique_and_infinitesimal F S c hc
  · intro F _ _ _ S q₁ q₂ h₁ h₂
    exact OMA.P_mo_476921.fixedPointSpec_subsingleton F S q₁ q₂ h₁ h₂
  · intro F₁ F₂ _ _ _ _ _ _ S₁ S₂ e q
    exact OMA.P_mo_476921.iso_preserves_spec F₁ F₂ S₁ S₂ e q
  · intro F _ _ _ S e
    exact OMA.P_mo_476921.aut_rigidity F S e
  · intro F _ _ _ S hConway
    exact OMA.P_mo_476921.rescale_bifurcation F S hConway
