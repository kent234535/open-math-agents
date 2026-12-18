import OMAStatements.S_mo_437215
import Mathlib.Init

/-!
# Proof of MO-437215: Uncomputable Cantor Staircase in Constructive Logic

Complete, self-contained proof for MO-437215 using only
`Mathlib.Init`:
- Section 1: Basic `Rat`, `ratAbs`, `ratMin`, and `Rat` numerator/denominator utilities.
- Section 2: Irrationality of `sqrt(2)` (`2 * q * q ≠ 1`) and full analysis of `cutStep`.
- Section 3: Exact ordered-field algebra on `Q(sqrt(2))` (`posQS2`, `ltQS2`, `posMargin`).
- Section 4: Structural invariant `ValidStair` for `stairStep`, stabilization, totality,
  local constancy, pointwise zero derivative, monotonicity, boundary and midpoint values.
- Section 5: Constructive pairing inverse `unpairAux (pairNat a b) 0 = (a, b)` and `ratEnum`/`ratIdx`.
- Section 6: Constructive Mean-Value Constant Theorem and uniform-differentiability obstructions.
-/

open OMA.S_mo_437215

/-! ### Section 1: Basic `Rat`, `ratAbs`, and `ratMin` utilities -/

private lemma rat_lt_or_eq {a b : Rat} (h : a ≤ b) : a < b ∨ a = b := by
  by_cases hlt : a < b
  · exact Or.inl hlt
  · exact Or.inr (by grind)

private lemma rat_lt_or_ge (a b : Rat) : a < b ∨ b ≤ a := by
  by_cases hlt : a < b
  · exact Or.inl hlt
  · exact Or.inr (by grind)

private lemma rat_lt_or_gt {a b : Rat} (h : a ≠ b) : a < b ∨ b < a := by
  by_cases hlt : a < b
  · exact Or.inl hlt
  · exact Or.inr (by grind)

private lemma rat_trich (a b : Rat) : a < b ∨ a = b ∨ b < a := by
  by_cases h1 : a < b
  · exact Or.inl h1
  · by_cases h2 : a = b
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by grind))

private lemma rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  grind

private lemma rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  grind

private lemma ratAbs_nonneg (q : Rat) : 0 ≤ ratAbs q := by
  unfold ratAbs
  split <;> grind

private lemma ratAbs_zero : ratAbs 0 = 0 := by
  decide

private lemma ratAbs_self_nonneg {q : Rat} (hq : 0 ≤ q) : ratAbs q = q := by
  unfold ratAbs
  simp [hq]

private lemma ratAbs_le_iff {q r : Rat} : ratAbs q ≤ r ↔ -r ≤ q ∧ q ≤ r := by
  unfold ratAbs
  split <;> grind

private lemma ratAbs_lt_iff {q r : Rat} : ratAbs q < r ↔ -r < q ∧ q < r := by
  unfold ratAbs
  split <;> grind

private lemma ratAbs_add_le (a b : Rat) : ratAbs (a + b) ≤ ratAbs a + ratAbs b := by
  unfold ratAbs
  split <;> split <;> split <;> grind

private lemma ratAbs_eq_zero_iff (q : Rat) : ratAbs q = 0 ↔ q = 0 := by
  unfold ratAbs
  split <;> grind

private lemma ratMin_le_left (x y : Rat) : ratMin x y ≤ x := by
  unfold ratMin
  split <;> grind

private lemma ratMin_le_right (x y : Rat) : ratMin x y ≤ y := by
  unfold ratMin
  split <;> grind

private lemma ratMin_pos {x y : Rat} (hx : 0 < x) (hy : 0 < y) : 0 < ratMin x y := by
  unfold ratMin
  split <;> grind

private lemma rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases rat_lt_or_eq ha with ha' | rfl
  · rcases rat_lt_or_eq hb with hb' | rfl
    · exact Rat.le_of_lt (Rat.mul_pos ha' hb')
    · grind
  · grind

private lemma rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hbi : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  rw [Rat.div_def]
  exact Rat.mul_pos ha hbi

private lemma rat_div_le_of_le_mul {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have hbi : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have h1 : a * b⁻¹ ≤ (c * b) * b⁻¹ := by
    have hdiff : 0 ≤ (c * b - a) * b⁻¹ := rat_mul_nonneg (by grind) (Rat.le_of_lt hbi)
    grind
  have hb0 : b ≠ 0 := by grind
  rw [Rat.div_def]
  have h2 : (c * b) * b⁻¹ = c := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb0, Rat.mul_one]
  grind

private lemma rat_div_lt_of_lt_mul {a b c : Rat} (hb : 0 < b) (h : a < c * b) : a / b < c := by
  have hbi : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hdiff : 0 < (c * b - a) * b⁻¹ := Rat.mul_pos (by grind) hbi
  have hb0 : b ≠ 0 := by grind
  have h2 : (c * b) * b⁻¹ = c := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb0, Rat.mul_one]
  rw [Rat.div_def]
  grind

private lemma rat_lt_div_of_mul_lt {a b c : Rat} (hb : 0 < b) (h : c * b < a) : c < a / b := by
  have hbi : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hdiff : 0 < (a - c * b) * b⁻¹ := Rat.mul_pos (by grind) hbi
  have hb0 : b ≠ 0 := by grind
  have h2 : (c * b) * b⁻¹ = c := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb0, Rat.mul_one]
  rw [Rat.div_def]
  grind

private lemma rat_mul_lt_mul_of_pos_left {a b c : Rat} (ha : 0 < a) (hbc : b < c) :
    a * b < a * c := by
  have h : 0 < a * (c - b) := Rat.mul_pos ha (by grind)
  grind

private lemma rat_mul_lt_mul_of_pos_right {a b c : Rat} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h : 0 < (b - a) * c := Rat.mul_pos (by grind) hc
  grind

private lemma rat_mul_le_mul_of_nonneg_left {a b c : Rat} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  have h : 0 ≤ a * (c - b) := rat_mul_nonneg ha (by grind)
  grind

private lemma rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := rat_mul_nonneg (by grind) hc
  grind

private lemma rat_sq_lt_sq {a b : Rat} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a < b) :
    a * a < b * b := by
  have h1 : 0 < b - a := by grind
  have h2 : 0 < a + b := by grind
  have h3 : 0 < (b - a) * (a + b) := Rat.mul_pos h1 h2
  grind

private lemma rat_lt_of_sq_lt_sq {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a < b * b) :
    a < b := by
  rcases rat_lt_or_ge a b with hlt | hge
  · exact hlt
  · exfalso
    have h1 : b * b ≤ a * a := by
      have hdiff : 0 ≤ (a - b) * (a + b) := rat_mul_nonneg (by grind) (by grind)
      grind
    grind

private lemma rat_num_div_den (q : Rat) : (q.num : Rat) / (q.den : Rat) = q := by
  rw [← Rat.intCast_natCast, ← Rat.divInt_eq_div]
  exact Rat.num_divInt_den q

private lemma rat_mul_den_eq_num (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  have hden0 : (q.den : Rat) ≠ 0 := by
    intro h0
    have h1 : ((q.den : Int) : Rat) = ((0 : Int) : Rat) := by
      simpa [Rat.intCast_natCast] using h0
    have h2 : (q.den : Int) = 0 := Rat.intCast_inj.mp h1
    have := q.den_pos
    omega
  calc
    q * (q.den : Rat) = ((q.num : Rat) / (q.den : Rat)) * (q.den : Rat) := by rw [rat_num_div_den]
    _ = (q.num : Rat) := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hden0, Rat.mul_one]

private lemma rat_inv_nat_lt_of_pos {δ : Rat} (hδ : 0 < δ) :
    (1 : Rat) / ((δ.den + 1 : Nat) : Rat) < δ := by
  have hnum_nn : 0 ≤ δ.num := Rat.num_nonneg.mpr (Rat.le_of_lt hδ)
  have hnum_ne : δ.num ≠ 0 := by
    intro h0
    have hδ0 : δ = 0 := by
      rw [← rat_num_div_den δ, h0]
      simp [Rat.div_def]
    grind
  have hnum_pos : 0 < δ.num := by omega
  have hnum_ge : (1 : Int) ≤ δ.num := by omega
  have hnum_rat : (1 : Rat) ≤ (δ.num : Rat) := by
    exact Rat.intCast_le_intCast.mpr hnum_ge
  have hden_pos : (0 : Rat) < (δ.den : Rat) := by
    have : (0 : Int) < (δ.den : Int) := by have := δ.den_pos; omega
    simpa [Rat.intCast_natCast] using (Rat.intCast_lt_intCast.mpr this)
  have hden1_pos : (0 : Rat) < ((δ.den + 1 : Nat) : Rat) := by
    have : (0 : Int) < ((δ.den + 1 : Nat) : Int) := by omega
    simpa [Rat.intCast_natCast] using (Rat.intCast_lt_intCast.mpr this)
  have hden_lt : (δ.den : Rat) < ((δ.den + 1 : Nat) : Rat) := by
    have : (δ.den : Int) < ((δ.den + 1 : Nat) : Int) := by omega
    simpa [Rat.intCast_natCast] using (Rat.intCast_lt_intCast.mpr this)
  have hmul : (1 : Rat) * (δ.den : Rat) < (δ.num : Rat) * ((δ.den + 1 : Nat) : Rat) := by
    have h1 : (1 : Rat) * (δ.den : Rat) ≤ (δ.num : Rat) * (δ.den : Rat) :=
      rat_mul_le_mul_of_nonneg_right hnum_rat (Rat.le_of_lt hden_pos)
    have h2 : (δ.num : Rat) * (δ.den : Rat) < (δ.num : Rat) * ((δ.den + 1 : Nat) : Rat) :=
      rat_mul_lt_mul_of_pos_left (by grind) hden_lt
    grind
  apply rat_div_lt_of_lt_mul hden1_pos
  have hmul2 : (1 : Rat) < ((δ.num : Rat) / (δ.den : Rat)) * ((δ.den + 1 : Nat) : Rat) := by
    have heq : ((δ.num : Rat) / (δ.den : Rat)) * ((δ.den + 1 : Nat) : Rat) =
        ((δ.num : Rat) * ((δ.den + 1 : Nat) : Rat)) / (δ.den : Rat) := by
      rw [Rat.div_def, Rat.div_def]; grind
    rw [heq]
    exact rat_lt_div_of_mul_lt hden_pos hmul
  rwa [rat_num_div_den δ] at hmul2

/-! ### Section 2: Irrationality of `sqrt(2)` and properties of `cutStep` -/

private lemma nat_sq_ne_two_mul_sq_of_coprime {a b : Nat} (hcop : Nat.Coprime a b) :
    2 * a * a ≠ b * b := by
  intro h
  have hb_even : b % 2 = 0 := by
    have hmod : (b * b) % 2 = (2 * a * a) % 2 := by rw [h]
    have h2 : (2 * a * a) % 2 = 0 := by rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 (a * a)
    have hsq : (b * b) % 2 = (b % 2) * (b % 2) % 2 := by rw [Nat.mul_mod]
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb0 | hb1
    · exact hb0
    · rw [hb1] at hsq; omega
  have ha_even : a % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    rw [hk] at h
    have h' : a * a = 2 * k * k := by grind
    have hmod : (a * a) % 2 = (2 * k * k) % 2 := by rw [h']
    have h2 : (2 * k * k) % 2 = 0 := by rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 (k * k)
    have hsq : (a * a) % 2 = (a % 2) * (a % 2) % 2 := by rw [Nat.mul_mod]
    rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha0 | ha1
    · exact ha0
    · rw [ha1] at hsq; omega
  have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha_even
  have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero hb_even
  have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
  rw [hcop] at h2g
  omega

private lemma two_mul_sq_ne_one (q : Rat) : 2 * q * q ≠ 1 := by
  intro h
  have hmul : q * (q.den : Rat) = (q.num : Rat) := rat_mul_den_eq_num q
  have hrat : (2 : Rat) * (q.num : Rat) * (q.num : Rat) = (q.den : Rat) * (q.den : Rat) := by
    calc
      (2 : Rat) * (q.num : Rat) * (q.num : Rat)
          = (2 * q * q) * ((q.den : Rat) * (q.den : Rat)) := by rw [← hmul]; grind
      _ = 1 * ((q.den : Rat) * (q.den : Rat)) := by rw [h]
      _ = (q.den : Rat) * (q.den : Rat) := by grind
  have hint : (2 : Int) * q.num * q.num = (q.den : Int) * (q.den : Int) := by
    apply Rat.intCast_inj.mp
    simpa [Rat.intCast_mul, Rat.intCast_natCast] using hrat
  have hnat : 2 * q.num.natAbs * q.num.natAbs = q.den * q.den := by
    have hsq : (q.num.natAbs : Int) * (q.num.natAbs : Int) = q.num * q.num := Int.natAbs_mul_self
    have h1 : ((2 * q.num.natAbs * q.num.natAbs : Nat) : Int) = ((q.den * q.den : Nat) : Int) := by
      simp only [Int.natCast_mul]
      change (2 : Int) * (q.num.natAbs : Int) * (q.num.natAbs : Int) = (q.den : Int) * (q.den : Int)
      have h2 : (2 : Int) * (q.num.natAbs : Int) * (q.num.natAbs : Int) =
          (2 : Int) * ((q.num.natAbs : Int) * (q.num.natAbs : Int)) := by grind
      rw [h2, hsq]
      grind
    exact Int.ofNat.inj h1
  exact nat_sq_ne_two_mul_sq_of_coprime q.reduced hnat

private lemma locallyConst_implies_zeroDeriv {f : Rat → Rat} (hlc : LocallyConstOnUnit f) :
    ∀ x : Rat, 0 ≤ x → x ≤ 1 → PointwiseZeroDerivAt f x := by
  intro x hx0 hx1 ε hε
  obtain ⟨δ, hδ, hconst⟩ := hlc x hx0 hx1
  refine ⟨δ, hδ, fun y hy0 hy1 hyx => ?_⟩
  have heq : f y = f x := hconst y hy0 hy1 hyx
  rw [heq]
  have h0 : ratAbs (f x - f x) = 0 := by
    have : f x - f x = 0 := by grind
    rw [this, ratAbs_zero]
  rw [h0]
  exact rat_mul_nonneg (Rat.le_of_lt hε) (ratAbs_nonneg (y - x))

private lemma cutStep_locallyConst : LocallyConstOnUnit cutStep := by
  intro x hx0 hx1
  have hne : 2 * x * x ≠ 1 := two_mul_sq_ne_one x
  rcases rat_lt_or_gt hne with hlt | hgt
  · refine ⟨(1 - 2 * x * x) / 6, rat_div_pos (by grind) (by decide), fun y hy0 hy1 hyx => ?_⟩
    have hdiff_lt : ratAbs (y - x) < (1 - 2 * x * x) / 6 := hyx
    have hxy : y - x < (1 - 2 * x * x) / 6 := (ratAbs_lt_iff.mp hdiff_lt).2
    have hy_plus_x : 0 ≤ y + x := by grind
    have hy_plus_x_le : y + x ≤ 2 := by grind
    have hbound : 2 * y * y - 2 * x * x < 1 - 2 * x * x := by
      have hfac : 2 * y * y - 2 * x * x = 2 * (y - x) * (y + x) := by grind
      rw [hfac]
      have h1 : 2 * (y - x) * (y + x) ≤ 2 * ratAbs (y - x) * (y + x) := by
        have hle : y - x ≤ ratAbs (y - x) := (ratAbs_le_iff.mp (Rat.le_refl)).2
        have h2 : 2 * (y - x) ≤ 2 * ratAbs (y - x) := by grind
        exact rat_mul_le_mul_of_nonneg_right h2 hy_plus_x
      have h2 : 2 * ratAbs (y - x) * (y + x) ≤ 2 * ratAbs (y - x) * 2 :=
        rat_mul_le_mul_of_nonneg_left (by have := ratAbs_nonneg (y - x); grind) hy_plus_x_le
      have h3 : 4 * ratAbs (y - x) < 1 - 2 * x * x := by
        have : 6 * ratAbs (y - x) < 1 - 2 * x * x := by
          have := rat_mul_lt_mul_of_pos_left (by decide : (0 : Rat) < 6) hdiff_lt
          grind
        have := ratAbs_nonneg (y - x)
        grind
      grind
    have hylt : 2 * y * y < 1 := by grind
    simp [cutStep, hlt, hylt]
  · refine ⟨(2 * x * x - 1) / 6, rat_div_pos (by grind) (by decide), fun y hy0 hy1 hyx => ?_⟩
    have hdiff_lt : ratAbs (y - x) < (2 * x * x - 1) / 6 := hyx
    have hy_plus_x : 0 ≤ x + y := by grind
    have hy_plus_x_le : x + y ≤ 2 := by grind
    have hbound : 2 * x * x - 2 * y * y < 2 * x * x - 1 := by
      have hfac : 2 * x * x - 2 * y * y = 2 * (x - y) * (x + y) := by grind
      rw [hfac]
      have hle : x - y ≤ ratAbs (y - x) := by
        unfold ratAbs; split <;> grind
      have h1 : 2 * (x - y) * (x + y) ≤ 2 * ratAbs (y - x) * (x + y) :=
        rat_mul_le_mul_of_nonneg_right (by grind) hy_plus_x
      have h2 : 2 * ratAbs (y - x) * (x + y) ≤ 2 * ratAbs (y - x) * 2 :=
        rat_mul_le_mul_of_nonneg_left (by have := ratAbs_nonneg (y - x); grind) hy_plus_x_le
      have h3 : 4 * ratAbs (y - x) < 2 * x * x - 1 := by
        have : 6 * ratAbs (y - x) < 2 * x * x - 1 := by
          have := rat_mul_lt_mul_of_pos_left (by decide : (0 : Rat) < 6) hdiff_lt
          grind
        have := ratAbs_nonneg (y - x)
        grind
      grind
    have hygt : 1 < 2 * y * y := by grind
    have hxnot : ¬ (2 * x * x < 1) := by grind
    have hynot : ¬ (2 * y * y < 1) := by grind
    simp [cutStep, hxnot, hynot]

private lemma cutStep_monotone : MonotoneOnUnit cutStep := by
  intro x y hx0 hxy _
  unfold cutStep
  split
  · split
    · exact Rat.le_refl
    · decide
  · next hxnot =>
    split
    · next hylt =>
      exfalso
      have hsq : x * x ≤ y * y := by
        have hdiff : 0 ≤ (y - x) * (y + x) := rat_mul_nonneg (by grind) (by grind)
        grind
      grind
    · exact Rat.le_refl

private lemma cutStep_zero : cutStep 0 = 0 := by unfold cutStep; rw [if_pos (by grind)]

private lemma cutStep_one : cutStep 1 = 1 := by unfold cutStep; rw [if_neg (by grind)]

private lemma cutStep_not_uniformCont : ¬ UniformContOnUnit cutStep := by
  intro huc
  obtain ⟨δ, hδ, hstep⟩ := huc (1 / 2) (by grind)
  let N : Nat := δ.den + 1
  have hNpos : (0 : Rat) < (N : Rat) := by
    have : (0 : Int) < (N : Int) := by omega
    simpa [Rat.intCast_natCast] using (Rat.intCast_lt_intCast.mpr this)
  have hinv_lt : (1 : Rat) / (N : Rat) < δ := rat_inv_nat_lt_of_pos hδ
  have hgrid : ∀ k : Nat, k ≤ N → cutStep ((k : Rat) / (N : Rat)) = 0 := by
    intro k hk
    induction k with
    | zero =>
      have hz : ((0 : Nat) : Rat) / (N : Rat) = 0 := by
        simp [Rat.div_def]
      rw [hz]
      exact cutStep_zero
    | succ k ih =>
      have hkN : k ≤ N := by omega
      have ihk : cutStep ((k : Rat) / (N : Rat)) = 0 := ih hkN
      let xk : Rat := (k : Rat) / (N : Rat)
      let xk1 : Rat := ((k + 1 : Nat) : Rat) / (N : Rat)
      have hxk0 : 0 ≤ xk := by
        have hk0 : (0 : Rat) ≤ (k : Rat) := by
          have : (0 : Int) ≤ (k : Int) := by omega
          simpa [Rat.intCast_natCast] using (Rat.intCast_le_intCast.mpr this)
        dsimp only [xk]
        rw [Rat.div_def]
        exact rat_mul_nonneg hk0 (Rat.le_of_lt (Rat.inv_pos.mpr hNpos))
      have hxk1_le : xk1 ≤ 1 := by
        apply rat_div_le_of_le_mul hNpos
        have : ((k + 1 : Nat) : Int) ≤ (N : Int) := by omega
        have hcast : ((k + 1 : Nat) : Rat) ≤ (N : Rat) := by
          simpa [Rat.intCast_natCast] using (Rat.intCast_le_intCast.mpr this)
        grind
      have hxk_le : xk ≤ 1 := by
        apply rat_div_le_of_le_mul hNpos
        have : (k : Int) ≤ (N : Int) := by omega
        have hcast : (k : Rat) ≤ (N : Rat) := by
          simpa [Rat.intCast_natCast] using (Rat.intCast_le_intCast.mpr this)
        grind
      have hxk1_0 : 0 ≤ xk1 := by
        have : (0 : Int) ≤ ((k + 1 : Nat) : Int) := by omega
        have hcast : (0 : Rat) ≤ ((k + 1 : Nat) : Rat) := by
          simpa [Rat.intCast_natCast] using (Rat.intCast_le_intCast.mpr this)
        dsimp only [xk1]
        rw [Rat.div_def]
        exact rat_mul_nonneg hcast (Rat.le_of_lt (Rat.inv_pos.mpr hNpos))
      have hdiff : xk1 - xk = (1 : Rat) / (N : Rat) := by
        have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
          have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
          rw [← Rat.intCast_natCast, ← Rat.intCast_natCast, this, Rat.intCast_add]
          rfl
        dsimp only [xk1, xk]
        rw [hcast, Rat.div_def, Rat.div_def, Rat.div_def]
        grind
      have habs_lt : ratAbs (xk1 - xk) < δ := by
        rw [hdiff, ratAbs_self_nonneg (Rat.le_of_lt (rat_div_pos (by decide) hNpos))]
        exact hinv_lt
      have hval_lt : ratAbs (cutStep xk1 - cutStep xk) < 1 / 2 :=
        hstep xk xk1 hxk0 hxk_le hxk1_0 hxk1_le habs_lt
      rw [ihk] at hval_lt
      change cutStep xk1 = 0
      unfold cutStep at hval_lt ⊢
      by_cases hlt : 2 * xk1 * xk1 < 1
      · simp [hlt]
      · exfalso
        simp [hlt] at hval_lt
        have : ratAbs ((1 : Rat) - 0) = 1 := by unfold ratAbs; grind
        rw [this] at hval_lt
        grind
  have h1 : cutStep 1 = 0 := by
    have hNN : (N : Rat) / (N : Rat) = 1 := by
      have hN0 : (N : Rat) ≠ 0 := by grind
      rw [Rat.div_def, Rat.mul_inv_cancel _ hN0]
    have hN := hgrid N (Nat.le_refl N)
    rw [hNN] at hN
    exact hN
  rw [cutStep_one] at h1
  grind

/-! ### Section 3: Exact ordered-field algebra on `Q(sqrt(2))` -/

private def posQS2 (a b : Rat) : Prop :=
  (0 < a ∧ 0 ≤ b) ∨
  (0 ≤ a ∧ 0 < b) ∨
  (0 < a ∧ b < 0 ∧ 2 * b * b < a * a) ∨
  (a < 0 ∧ 0 < b ∧ a * a < 2 * b * b)

private def ltQS2 (x y : QSqrt2) : Prop :=
  posQS2 (y.a - x.a) (y.b - x.b)

private lemma posQS2Bool_eq_true_iff (a b : Rat) :
    posQS2Bool a b = true ↔ posQS2 a b := by
  simp [posQS2Bool, posQS2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc, or_assoc]

private lemma posQS2_asymm {a b : Rat} (h : posQS2 a b) : ¬ posQS2 (-a) (-b) := by
  unfold posQS2 at h ⊢
  grind

private lemma sq_ne_two_mul_sq {a b : Rat} (hne : a ≠ 0 ∨ b ≠ 0) : a * a ≠ 2 * b * b := by
  intro h
  rcases hne with ha | hb
  · have hq := two_mul_sq_ne_one (b / a)
    apply hq
    have : 2 * (b / a) * (b / a) = (2 * b * b) / (a * a) := by
      rw [Rat.div_def]; grind
    rw [this, ← h]
    have haa : a * a ≠ 0 := by
      intro h0
      rcases Rat.mul_eq_zero.mp h0 with h1 | h1 <;> exact ha h1
    rw [Rat.div_def, Rat.mul_inv_cancel _ haa]
  · have ha : a ≠ 0 := by
      intro h0
      rw [h0] at h
      have : b * b = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h1 | h1 <;> exact hb h1
    have hq := two_mul_sq_ne_one (b / a)
    apply hq
    have : 2 * (b / a) * (b / a) = (2 * b * b) / (a * a) := by
      rw [Rat.div_def]; grind
    rw [this, ← h]
    have haa : a * a ≠ 0 := by
      intro h0
      rcases Rat.mul_eq_zero.mp h0 with h1 | h1 <;> exact ha h1
    rw [Rat.div_def, Rat.mul_inv_cancel _ haa]

private lemma posQS2_total {a b : Rat} (hne : a ≠ 0 ∨ b ≠ 0) :
    posQS2 a b ∨ posQS2 (-a) (-b) := by
  have hsq : a * a ≠ 2 * b * b := sq_ne_two_mul_sq hne
  unfold posQS2
  rcases rat_trich a 0 with ha | rfl | ha
  · rcases rat_trich b 0 with hb | rfl | hb
    · right; left; grind
    · right; left; grind
    · rcases rat_lt_or_gt hsq with hlt | hgt
      · left; right; right; right; exact ⟨ha, hb, hlt⟩
      · right; right; right; left; refine ⟨by grind, by grind, by grind⟩
  · rcases rat_trich b 0 with hb | rfl | hb
    · right; right; left; grind
    · exfalso; rcases hne with h | h <;> exact h rfl
    · left; right; left; grind
  · rcases rat_trich b 0 with hb | rfl | hb
    · rcases rat_lt_or_gt hsq with hlt | hgt
      · right; right; right; right; refine ⟨by grind, by grind, by grind⟩
      · left; right; right; left; exact ⟨ha, hb, hgt⟩
    · left; left; grind
    · left; left; grind

private lemma posQS2_add_sq_gt {x y u v : Rat}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (h1 : 2 * y * y < x * x) (h2 : 2 * v * v < u * u) :
    2 * (y + v) * (y + v) < (x + u) * (x + u) := by
  have hprod : (2 * y * y) * (2 * v * v) < (x * x) * (u * u) := by
    have h1' : (2 * y * y) * (2 * v * v) < (x * x) * (2 * v * v) :=
      rat_mul_lt_mul_of_pos_right h1 (Rat.mul_pos (Rat.mul_pos (by decide) hv) hv)
    have h2' : (x * x) * (2 * v * v) < (x * x) * (u * u) :=
      rat_mul_lt_mul_of_pos_left (Rat.mul_pos hx hx) h2
    grind
  have hcross_sq : (2 * y * v) * (2 * y * v) < (x * u) * (x * u) := by grind
  have hcross : 2 * y * v < x * u :=
    rat_lt_of_sq_lt_sq (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (by decide) hy) hv))
      (Rat.le_of_lt (Rat.mul_pos hx hu)) hcross_sq
  grind

private lemma posQS2_add_sq_lt {x y u v : Rat}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (h1 : x * x < 2 * y * y) (h2 : u * u < 2 * v * v) :
    (x + u) * (x + u) < 2 * (y + v) * (y + v) := by
  have hprod : (x * x) * (u * u) < (2 * y * y) * (2 * v * v) := by
    have h1' : (x * x) * (u * u) < (2 * y * y) * (u * u) :=
      rat_mul_lt_mul_of_pos_right h1 (Rat.mul_pos hu hu)
    have h2' : (2 * y * y) * (u * u) < (2 * y * y) * (2 * v * v) :=
      rat_mul_lt_mul_of_pos_left (Rat.mul_pos (Rat.mul_pos (by decide) hy) hy) h2
    grind
  have hcross_sq : (x * u) * (x * u) < (2 * y * v) * (2 * y * v) := by grind
  have hcross : x * u < 2 * y * v :=
    rat_lt_of_sq_lt_sq (Rat.le_of_lt (Rat.mul_pos hx hu))
      (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (by decide) hy) hv)) hcross_sq
  grind

private lemma posQS2_opp_add {x y u v : Rat}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (h1 : 2 * y * y < x * x) (h2 : u * u < 2 * v * v) :
    posQS2 (x - u) (v - y) := by
  have hxv_sq : (y * u) * (y * u) < (x * v) * (x * v) := by
    have h1' : (2 * y * y) * (u * u) < (x * x) * (u * u) :=
      rat_mul_lt_mul_of_pos_right h1 (Rat.mul_pos hu hu)
    have h2' : (x * x) * (u * u) < (x * x) * (2 * v * v) :=
      rat_mul_lt_mul_of_pos_left (Rat.mul_pos hx hx) h2
    grind
  have hxv : y * u < x * v :=
    rat_lt_of_sq_lt_sq (Rat.le_of_lt (Rat.mul_pos hy hu))
      (Rat.le_of_lt (Rat.mul_pos hx hv)) hxv_sq
  unfold posQS2
  rcases rat_lt_or_ge u x with hux | hxu
  · rcases rat_lt_or_ge v y with hvy | hyv
    · right; right; left
      refine ⟨by grind, by grind, ?_⟩
      have hlin : x * (y - v) < y * (x - u) := by grind
      have hsq1 : (x * (y - v)) * (x * (y - v)) < (y * (x - u)) * (y * (x - u)) :=
        rat_sq_lt_sq (Rat.le_of_lt (Rat.mul_pos hx (by grind)))
          (Rat.le_of_lt (Rat.mul_pos hy (by grind))) hlin
      have hsq2 : (2 * y * y) * ((y - v) * (y - v)) < (x * x) * ((y - v) * (y - v)) :=
        rat_mul_lt_mul_of_pos_right h1 (Rat.mul_pos (by grind) (by grind))
      have hcomb : (y * y) * (2 * (v - y) * (v - y)) < (y * y) * ((x - u) * (x - u)) := by grind
      have hyy : 0 < y * y := Rat.mul_pos hy hy
      have hdiff : 0 < (y * y) * ((x - u) * (x - u) - 2 * (v - y) * (v - y)) := by grind
      rcases rat_lt_or_ge (2 * (v - y) * (v - y)) ((x - u) * (x - u)) with hlt | hge
      · exact hlt
      · exfalso
        have : (y * y) * ((x - u) * (x - u) - 2 * (v - y) * (v - y)) ≤ 0 := by
          have := rat_mul_nonneg (Rat.le_of_lt hyy) (by grind : 0 ≤ 2 * (v - y) * (v - y) - (x - u) * (x - u))
          grind
        grind
    · left; exact ⟨by grind, by grind⟩
  · rcases rat_lt_or_ge y v with hyv | hvy
    · rcases rat_lt_or_eq hxu with hlt | rfl
      · right; right; right
        refine ⟨by grind, by grind, ?_⟩
        have hlin : v * (u - x) < u * (v - y) := by grind
        have hsq1 : (v * (u - x)) * (v * (u - x)) < (u * (v - y)) * (u * (v - y)) :=
          rat_sq_lt_sq (Rat.le_of_lt (Rat.mul_pos hv (by grind)))
            (Rat.le_of_lt (Rat.mul_pos hu (by grind))) hlin
        have hsq2 : (u * u) * ((v - y) * (v - y)) < (2 * v * v) * ((v - y) * (v - y)) :=
          rat_mul_lt_mul_of_pos_right h2 (Rat.mul_pos (by grind) (by grind))
        have hcomb : (v * v) * ((x - u) * (x - u)) < (v * v) * (2 * (v - y) * (v - y)) := by grind
        have hvv : 0 < v * v := Rat.mul_pos hv hv
        rcases rat_lt_or_ge ((x - u) * (x - u)) (2 * (v - y) * (v - y)) with hlt2 | hge
        · exact hlt2
        · exfalso
          have : (v * v) * (2 * (v - y) * (v - y) - (x - u) * (x - u)) ≤ 0 := by
            have := rat_mul_nonneg (Rat.le_of_lt hvv) (by grind : 0 ≤ (x - u) * (x - u) - 2 * (v - y) * (v - y))
            grind
          grind
      · right; left; exact ⟨by grind, by grind⟩
    · exfalso
      have h1' : v * v ≤ y * y := by
        have := rat_mul_nonneg (by grind : 0 ≤ y - v) (by grind : 0 ≤ y + v); grind
      have h2' : x * x ≤ u * u := by
        have := rat_mul_nonneg (by grind : 0 ≤ u - x) (by grind : 0 ≤ u + x); grind
      grind

private lemma posQS2_add_nonneg {a b c d : Rat} (h : posQS2 a b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    posQS2 (a + c) (b + d) := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · left; exact ⟨by grind, by grind⟩
  · right; left; exact ⟨by grind, by grind⟩
  · rcases rat_lt_or_ge (b + d) 0 with hbd | hbd
    · right; right; left
      refine ⟨by grind, hbd, ?_⟩
      have h1 : (b + d) * (b + d) ≤ b * b := by
        have := rat_mul_nonneg hd (by grind : 0 ≤ -(b + d) - b); grind
      have h2 : a * a ≤ (a + c) * (a + c) := by
        have := rat_mul_nonneg hc (by grind : 0 ≤ a + (a + c)); grind
      grind
    · left; exact ⟨by grind, hbd⟩
  · rcases rat_lt_or_ge (a + c) 0 with hac | hac
    · right; right; right
      refine ⟨hac, by grind, ?_⟩
      have h1 : (a + c) * (a + c) ≤ a * a := by
        have := rat_mul_nonneg hc (by grind : 0 ≤ -(a + c) - a); grind
      have h2 : b * b ≤ (b + d) * (b + d) := by
        have := rat_mul_nonneg hd (by grind : 0 ≤ b + (b + d)); grind
      grind
    · right; left; exact ⟨hac, by grind⟩

private lemma posQS2_add {a₁ b₁ a₂ b₂ : Rat} (h1 : posQS2 a₁ b₁) (h2 : posQS2 a₂ b₂) :
    posQS2 (a₁ + a₂) (b₁ + b₂) := by
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1, hsq1⟩ | ⟨ha1, hb1, hsq1⟩
  · have := posQS2_add_nonneg h2 (Rat.le_of_lt ha1) hb1
    rwa [Rat.add_comm a₂ a₁, Rat.add_comm b₂ b₁] at this
  · have := posQS2_add_nonneg h2 ha1 (Rat.le_of_lt hb1)
    rwa [Rat.add_comm a₂ a₁, Rat.add_comm b₂ b₁] at this
  · rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2, hsq2⟩ | ⟨ha2, hb2, hsq2⟩
    · exact posQS2_add_nonneg (Or.inr (Or.inr (Or.inl ⟨ha1, hb1, hsq1⟩))) (Rat.le_of_lt ha2) hb2
    · exact posQS2_add_nonneg (Or.inr (Or.inr (Or.inl ⟨ha1, hb1, hsq1⟩))) ha2 (Rat.le_of_lt hb2)
    · right; right; left
      refine ⟨by grind, by grind, ?_⟩
      have h := posQS2_add_sq_gt ha1 (by grind : 0 < -b₁) ha2 (by grind : 0 < -b₂)
        (by grind) (by grind)
      grind
    · have h := posQS2_opp_add ha1 (by grind : 0 < -b₁) (by grind : 0 < -a₂) hb2
        (by grind) (by grind)
      have heq1 : a₁ - -a₂ = a₁ + a₂ := by grind
      have heq2 : b₂ - -b₁ = b₁ + b₂ := by grind
      rwa [heq1, heq2] at h
  · rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2, hsq2⟩ | ⟨ha2, hb2, hsq2⟩
    · exact posQS2_add_nonneg (Or.inr (Or.inr (Or.inr ⟨ha1, hb1, hsq1⟩))) (Rat.le_of_lt ha2) hb2
    · exact posQS2_add_nonneg (Or.inr (Or.inr (Or.inr ⟨ha1, hb1, hsq1⟩))) ha2 (Rat.le_of_lt hb2)
    · have h := posQS2_opp_add ha2 (by grind : 0 < -b₂) (by grind : 0 < -a₁) hb1
        (by grind) (by grind)
      have heq1 : a₂ - -a₁ = a₁ + a₂ := by grind
      have heq2 : b₁ - -b₂ = b₁ + b₂ := by grind
      rwa [heq1, heq2] at h
    · right; right; right
      refine ⟨by grind, by grind, ?_⟩
      have h := posQS2_add_sq_lt (by grind : 0 < -a₁) hb1 (by grind : 0 < -a₂) hb2
        (by grind) (by grind)
      grind

private lemma ltQS2_trans {x y z : QSqrt2} (hxy : ltQS2 x y) (hyz : ltQS2 y z) :
    ltQS2 x z := by
  unfold ltQS2 at hxy hyz ⊢
  have h := posQS2_add hxy hyz
  have ha : (y.a - x.a) + (z.a - y.a) = z.a - x.a := by grind
  have hb : (y.b - x.b) + (z.b - y.b) = z.b - x.b := by grind
  rwa [ha, hb] at h

private lemma ltQS2_ofRat_iff (p q : Rat) : ltQS2 (ofRat p) (ofRat q) ↔ p < q := by
  unfold ltQS2 ofRat posQS2
  grind

private lemma posMargin_pos {a b : Rat} (h : posQS2 a b) : 0 < posMargin a b := by
  unfold posMargin
  split
  · next h1 => exact rat_div_pos h1.1 (by decide)
  · split
    · next h2 => exact h2.2
    · split
      · next h3 =>
        have hsq : 2 * b * b < a * a := by
          rcases h with h' | h' | h' | h' <;> grind
        exact rat_div_pos (by grind) (by grind)
      · next h1 h2 h3 =>
        have h4 : a < 0 ∧ 0 < b ∧ a * a < 2 * b * b := by
          rcases h with h' | h' | h' | h' <;> grind
        exact rat_div_pos (by grind) (by grind)

private lemma posMargin_lt {a b : Rat} (h : posQS2 a b) :
    posQS2 (a - posMargin a b) b := by
  unfold posMargin
  split
  · next h1 =>
    left
    refine ⟨?_, h1.2⟩
    have : a - a / 2 = a / 2 := by grind
    rw [this]
    exact rat_div_pos h1.1 (by decide)
  · split
    · next h1 h2 =>
      have ha0 : a = 0 := by grind
      subst ha0
      right; right; right
      refine ⟨by grind, h2.2, ?_⟩
      have hbb : 0 < b * b := Rat.mul_pos h2.2 h2.2
      grind
    · split
      · next h1 h2 h3 =>
        have hsq : 2 * b * b < a * a := by
          rcases h with h' | h' | h' | h' <;> grind
        right; right; left
        have h2a : 0 < 2 * a := by grind
        have h2a0 : 2 * a ≠ 0 := by grind
        have hsub : a - (a * a - 2 * b * b) / (2 * a) = (a * a + 2 * b * b) / (2 * a) := by
          rw [Rat.div_def, Rat.div_def]
          have : a = (a * (2 * a)) * (2 * a)⁻¹ := by
            rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h2a0, Rat.mul_one]
          grind
        rw [hsub]
        refine ⟨rat_div_pos (by have := Rat.mul_pos h3.1 h3.1; have := rat_mul_nonneg (by grind : 0 ≤ -b) (by grind : 0 ≤ -b); grind) h2a, h3.2, ?_⟩
        have hdiff : ((a * a + 2 * b * b) / (2 * a)) * ((a * a + 2 * b * b) / (2 * a)) - 2 * b * b =
            ((a * a - 2 * b * b) / (2 * a)) * ((a * a - 2 * b * b) / (2 * a)) := by
          rw [Rat.div_def, Rat.div_def]
          have hinv : (2 * a) * (2 * a)⁻¹ = 1 := Rat.mul_inv_cancel _ h2a0
          have hinv2 : (2 * a * (2 * a)) * ((2 * a)⁻¹ * (2 * a)⁻¹) = 1 := by
            calc
              (2 * a * (2 * a)) * ((2 * a)⁻¹ * (2 * a)⁻¹)
                  = ((2 * a) * (2 * a)⁻¹) * ((2 * a) * (2 * a)⁻¹) := by grind
              _ = 1 * 1 := by rw [hinv]
              _ = 1 := by grind
          grind
        have hpos_m : 0 < (a * a - 2 * b * b) / (2 * a) := rat_div_pos (by grind) h2a
        have hpos_sq : 0 < ((a * a - 2 * b * b) / (2 * a)) * ((a * a - 2 * b * b) / (2 * a)) :=
          Rat.mul_pos hpos_m hpos_m
        grind
      · next h1 h2 h3 =>
        have h4 : a < 0 ∧ 0 < b ∧ a * a < 2 * b * b := by
          rcases h with h' | h' | h' | h' <;> grind
        right; right; right
        let m := (2 * b * b - a * a) / (4 * b - 2 * a)
        have hden : 0 < 4 * b - 2 * a := by grind
        have hden0 : 4 * b - 2 * a ≠ 0 := by grind
        have hmpos : 0 < m := rat_div_pos (by grind) hden
        have hm_mul : m * (4 * b - 2 * a) = 2 * b * b - a * a := by
          dsimp only [m]
          rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hden0, Rat.mul_one]
        have hm_lt : m < 4 * b := by
          dsimp only [m]
          apply rat_div_lt_of_lt_mul hden
          have haa : 0 < (-a) * (-a) := Rat.mul_pos (by grind : 0 < -a) (by grind : 0 < -a)
          have hbb : 0 < b * b := Rat.mul_pos h4.2.1 h4.2.1
          have hab : 0 < (-a) * b := Rat.mul_pos (by grind : 0 < -a) h4.2.1
          grind
        have hmsq : m * m < 4 * b * m := by
          have := rat_mul_lt_mul_of_pos_right hm_lt hmpos
          grind
        refine ⟨by grind, h4.2.1, ?_⟩
        change (a - m) * (a - m) < 2 * b * b
        grind

private lemma posQS2_rat_sub_sqrt2 {r δ : Rat} (hδ : 0 < δ) (h : 2 * δ ≤ r) :
    posQS2 r (-δ) := by
  right; right; left
  refine ⟨by grind, by grind, ?_⟩
  have h1 : (2 * δ) * (2 * δ) ≤ r * r := by
    have := rat_mul_nonneg (by grind : 0 ≤ r - 2 * δ) (by grind : 0 ≤ r + 2 * δ)
    grind
  have hdd : 0 < δ * δ := Rat.mul_pos hδ hδ
  grind

/-! ### Section 4: Structural invariant `ValidStair` and properties of `stairStep` / `stairLimit` -/

private def PairwiseGap : List StairSeg → Prop
  | [] => True
  | [_] => True
  | s₁ :: s₂ :: rest =>
      ltQS2 s₁.hi s₂.lo ∧ s₁.val ≤ s₂.val ∧ s₁.hi.b ≠ 0 ∧ s₂.lo.b ≠ 0 ∧
      PairwiseGap (s₂ :: rest)

private def AllSegValid : List StairSeg → Prop
  | [] => True
  | s :: rest => ltQS2 s.lo s.hi ∧ AllSegValid rest

private def ValidStair (segs : List StairSeg) : Prop :=
  AllSegValid segs ∧
  PairwiseGap segs ∧
  (∃ s0 rest, segs = s0 :: rest ∧ s0.lo = ofRat 0 ∧ s0.val = 0) ∧
  (∃ init sl, segs = init ++ [sl] ∧ sl.hi = ofRat 1 ∧ sl.val = 1)

private lemma inSegBool_eq_true_iff (q : Rat) (s : StairSeg) :
    inSegBool q s = true ↔ ¬ ltQS2 (ofRat q) s.lo ∧ ¬ ltQS2 s.hi (ofRat q) := by
  unfold inSegBool ltQS2 ofRat
  have h1 : s.lo.b - 0 = s.lo.b := by grind
  have h2 : (0 : Rat) - s.hi.b = -s.hi.b := by grind
  rw [h1, h2]
  simp [Bool.and_eq_true, ← posQS2Bool_eq_true_iff]

private lemma inSegBool_of_hi_lt {q : Rat} {s : StairSeg} (h : ltQS2 s.hi (ofRat q)) :
    inSegBool q s = false := by
  cases hb : inSegBool q s with
  | false => rfl
  | true => exact absurd h ((inSegBool_eq_true_iff q s).mp hb).2

private lemma validStair_init : ValidStair stairInit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, trivial⟩
    · unfold ltQS2 ofRat posQS2; right; left; grind
    · unfold ltQS2 ofRat posQS2; right; left; grind
  · refine ⟨?_, by grind, by grind, by grind, trivial⟩
    unfold ltQS2 posQS2
    right; right; left
    grind
  · exact ⟨⟨ofRat 0, ⟨0, 1 / 4⟩, 0⟩, [⟨⟨1, -(1 / 4)⟩, ofRat 1, 1⟩], rfl, rfl, rfl⟩
  · exact ⟨[⟨ofRat 0, ⟨0, 1 / 4⟩, 0⟩], ⟨⟨1, -(1 / 4)⟩, ofRat 1, 1⟩, rfl, rfl, rfl⟩

private lemma insertGap_preserves_valid {u : Rat} :
    ∀ segs : List StairSeg,
      AllSegValid segs → PairwiseGap segs →
      AllSegValid (insertGap u segs) ∧ PairwiseGap (insertGap u segs)
  | [], _, _ => ⟨trivial, trivial⟩
  | [s], hv, _ => ⟨hv, trivial⟩
  | s₁ :: s₂ :: rest, ⟨hv1, hv2, hvr⟩, ⟨hgap, hval, hb1, hb2, hpr⟩ => by
    unfold insertGap
    split
    · next hcond =>
      have h1 : posQS2 (u - s₁.hi.a) (-s₁.hi.b) := by
        have := (Bool.and_eq_true _ _).mp hcond
        exact (posQS2Bool_eq_true_iff _ _).mp this.1
      have h2 : posQS2 (s₂.lo.a - u) s₂.lo.b := by
        have := (Bool.and_eq_true _ _).mp hcond
        exact (posQS2Bool_eq_true_iff _ _).mp this.2
      let r₁ := posMargin (u - s₁.hi.a) (-s₁.hi.b)
      let r₂ := posMargin (s₂.lo.a - u) s₂.lo.b
      let δ := ratMin r₁ r₂ / 2
      have hr₁ : 0 < r₁ := posMargin_pos h1
      have hr₂ : 0 < r₂ := posMargin_pos h2
      have hδ : 0 < δ := rat_div_pos (ratMin_pos hr₁ hr₂) (by decide)
      have h2δ1 : 2 * δ ≤ r₁ := by
        have hle := ratMin_le_left r₁ r₂
        dsimp only [δ]; grind
      have h2δ2 : 2 * δ ≤ r₂ := by
        have hle := ratMin_le_right r₁ r₂
        dsimp only [δ]; grind
      have hmid_valid : ltQS2 ⟨u, -δ⟩ ⟨u, δ⟩ := by
        unfold ltQS2 posQS2
        right; left
        exact ⟨by grind, by grind⟩
      have hs1_mid : ltQS2 s₁.hi ⟨u, -δ⟩ := by
        unfold ltQS2
        have ha : posQS2 ((u - s₁.hi.a) - r₁) (-s₁.hi.b) := posMargin_lt h1
        have hb : posQS2 r₁ (-δ) := posQS2_rat_sub_sqrt2 hδ h2δ1
        have hsum := posQS2_add ha hb
        have heq1 : ((u - s₁.hi.a) - r₁) + r₁ = u - s₁.hi.a := by grind
        have heq2 : -s₁.hi.b + -δ = -δ - s₁.hi.b := by grind
        rwa [heq1, heq2] at hsum
      have hmid_s2 : ltQS2 ⟨u, δ⟩ s₂.lo := by
        unfold ltQS2
        have ha : posQS2 ((s₂.lo.a - u) - r₂) s₂.lo.b := posMargin_lt h2
        have hb : posQS2 r₂ (-δ) := posQS2_rat_sub_sqrt2 hδ h2δ2
        have hsum := posQS2_add ha hb
        have heq1 : ((s₂.lo.a - u) - r₂) + r₂ = s₂.lo.a - u := by grind
        have heq2 : s₂.lo.b + -δ = s₂.lo.b - δ := by grind
        rwa [heq1, heq2] at hsum
      refine ⟨⟨hv1, hmid_valid, hv2, hvr⟩, ?_⟩
      refine ⟨hs1_mid, by grind, hb1, by grind, ?_⟩
      exact ⟨hmid_s2, by grind, by grind, hb2, hpr⟩
    · next _ =>
      have ih := insertGap_preserves_valid (u := u) (s₂ :: rest) ⟨hv2, hvr⟩ hpr
      refine ⟨⟨hv1, ih.1⟩, ?_⟩
      cases hrest : rest with
      | nil =>
        simp [insertGap]
        exact ⟨hgap, hval, hb1, hb2, trivial⟩
      | cons s₃ rest' =>
        subst hrest
        unfold insertGap
        split
        · exact ⟨hgap, hval, hb1, hb2, by simpa [insertGap, *] using ih.2⟩
        · exact ⟨hgap, hval, hb1, hb2, by simpa [insertGap, *] using ih.2⟩

private lemma insertGap_head_eq (u : Rat) (s₀ : StairSeg) (rest : List StairSeg) :
    ∃ rest', insertGap u (s₀ :: rest) = s₀ :: rest' := by
  cases rest with
  | nil => exact ⟨[], rfl⟩
  | cons s₂ rest' =>
    unfold insertGap
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

private lemma insertGap_last_eq (u : Rat) :
    ∀ (init : List StairSeg) (sl : StairSeg),
      ∃ init', insertGap u (init ++ [sl]) = init' ++ [sl]
  | [], sl => ⟨[], rfl⟩
  | [s₁], sl => by
    simp only [List.cons_append, List.nil_append]
    unfold insertGap
    split
    · exact ⟨[s₁, _], rfl⟩
    · exact ⟨[s₁], rfl⟩
  | s₁ :: s₂ :: rest, sl => by
    simp only [List.cons_append]
    unfold insertGap
    split
    · exact ⟨s₁ :: _ :: s₂ :: rest, rfl⟩
    · obtain ⟨init', hinit'⟩ := insertGap_last_eq u (s₂ :: rest) sl
      refine ⟨s₁ :: init', ?_⟩
      simpa [List.cons_append] using congrArg (List.cons s₁) hinit'

private lemma validStair_insertGap {u : Rat} {segs : List StairSeg} (hv : ValidStair segs) :
    ValidStair (insertGap u segs) := by
  rcases hv with ⟨hav, hpg, ⟨s0, rest, hhead, hlo, hv0⟩, ⟨init, sl, hlast, hhi, hv1⟩⟩
  have h1 := insertGap_preserves_valid (u := u) segs hav hpg
  refine ⟨h1.1, h1.2, ?_, ?_⟩
  · subst hhead
    obtain ⟨rest', hr'⟩ := insertGap_head_eq u s0 rest
    exact ⟨s0, rest', hr', hlo, hv0⟩
  · rw [hlast]
    obtain ⟨init', hi'⟩ := insertGap_last_eq u init sl
    exact ⟨init', sl, hi', hhi, hv1⟩

private lemma validStair_stairStep (enum : Nat → Rat) :
    ∀ n : Nat, ValidStair (stairStep enum n)
  | 0 => validStair_init
  | n + 1 => by
    have ih := validStair_stairStep enum n
    unfold stairStep
    dsimp only
    split
    · split
      · exact ih
      · exact validStair_insertGap ih
    · exact ih

private lemma lookupSeg_insertGap_stable {u q v : Rat} :
    ∀ segs : List StairSeg,
      AllSegValid segs → PairwiseGap segs →
      lookupSeg q segs = some v →
      lookupSeg q (insertGap u segs) = some v
  | [], _, _, h => by simp [lookupSeg] at h
  | [s], _, _, h => by simpa [insertGap] using h
  | s₁ :: s₂ :: rest, ⟨hv1, hv2, hvr⟩, ⟨hgap, hval, hb1, hb2, hpr⟩, h => by
    unfold insertGap
    split
    · next hcond =>
      have h1 : posQS2 (u - s₁.hi.a) (-s₁.hi.b) :=
        (posQS2Bool_eq_true_iff _ _).mp ((Bool.and_eq_true _ _).mp hcond).1
      have h2 : posQS2 (s₂.lo.a - u) s₂.lo.b :=
        (posQS2Bool_eq_true_iff _ _).mp ((Bool.and_eq_true _ _).mp hcond).2
      let r₁ := posMargin (u - s₁.hi.a) (-s₁.hi.b)
      let r₂ := posMargin (s₂.lo.a - u) s₂.lo.b
      let δ := ratMin r₁ r₂ / 2
      have hr₁ : 0 < r₁ := posMargin_pos h1
      have hr₂ : 0 < r₂ := posMargin_pos h2
      have hδ : 0 < δ := rat_div_pos (ratMin_pos hr₁ hr₂) (by decide)
      have h2δ2 : 2 * δ ≤ r₂ := by have := ratMin_le_right r₁ r₂; dsimp only [δ]; grind
      have hmid_s2 : ltQS2 ⟨u, δ⟩ s₂.lo := by
        unfold ltQS2
        have ha : posQS2 ((s₂.lo.a - u) - r₂) s₂.lo.b := posMargin_lt h2
        have hb : posQS2 r₂ (-δ) := posQS2_rat_sub_sqrt2 hδ h2δ2
        have hsum := posQS2_add ha hb
        have heq1 : ((s₂.lo.a - u) - r₂) + r₂ = s₂.lo.a - u := by grind
        have heq2 : s₂.lo.b + -δ = s₂.lo.b - δ := by grind
        rwa [heq1, heq2] at hsum
      unfold lookupSeg at h ⊢
      cases hq1 : inSegBool q s₁ with
      | true =>
        simp [hq1] at h ⊢
        exact h
      | false =>
        simp [hq1] at h ⊢
        -- q is in s₂ :: rest, so s₂.lo ≤ q, hence mid.hi < s₂.lo ≤ q, so q is not in mid!
        have hq_not_lt_s2 : ¬ ltQS2 (ofRat q) s₂.lo := by
          -- prove by induction on (s₂ :: rest) that lookupSeg q = some v implies ¬ q < head.lo
          have hge_head : ∀ (l : List StairSeg), AllSegValid l → PairwiseGap l →
              lookupSeg q l = some v → ¬ ltQS2 (ofRat q) (l.head?.map StairSeg.lo |>.getD (ofRat 0)) := by
            intro l
            induction l with
            | nil => intro _ _ hl; simp [lookupSeg] at hl
            | cons a tl ihl =>
              intro ⟨hva, hvtl⟩ hpg_l hl
              simp only [List.head?_cons, Option.map_some, Option.getD_some]
              unfold lookupSeg at hl
              cases hqa : inSegBool q a with
              | true =>
                exact ((inSegBool_eq_true_iff q a).mp hqa).1
              | false =>
                simp [hqa] at hl
                cases tl with
                | nil => simp [lookupSeg] at hl
                | cons b tl' =>
                  rcases hpg_l with ⟨hgab, _, _, _, hp_tl⟩
                  have hnb : ¬ ltQS2 (ofRat q) b.lo := by
                    simpa using ihl hvtl hp_tl hl
                  intro hq_lt_a
                  exact hnb (ltQS2_trans hq_lt_a (ltQS2_trans hva hgab))
          simpa using hge_head (s₂ :: rest) ⟨hv2, hvr⟩ hpr h
        have hmid_lt_q : ltQS2 ⟨u, δ⟩ (ofRat q) := by
          have hne : s₂.lo.a - q ≠ 0 ∨ s₂.lo.b - 0 ≠ 0 := Or.inr (by grind)
          rcases posQS2_total hne with hlt | hgt
          · exact absurd hlt hq_not_lt_s2
          · have hs2_lt_q : ltQS2 s₂.lo (ofRat q) := by
              unfold ltQS2 ofRat
              have ha : -(s₂.lo.a - q) = q - s₂.lo.a := by grind
              have hb : -(s₂.lo.b - 0) = 0 - s₂.lo.b := by grind
              rwa [ha, hb] at hgt
            exact ltQS2_trans hmid_s2 hs2_lt_q
        have hq_not_mid : inSegBool q ⟨⟨u, -δ⟩, ⟨u, δ⟩, (s₁.val + s₂.val) / 2⟩ = false :=
          inSegBool_of_hi_lt hmid_lt_q
        dsimp only [δ, r₁, r₂] at hq_not_mid
        simp [lookupSeg, hq_not_mid]
        exact h
    · next _ =>
      unfold lookupSeg at h ⊢
      cases hq1 : inSegBool q s₁ with
      | true =>
        simp [hq1] at h ⊢
        exact h
      | false =>
        simp [hq1] at h ⊢
        exact lookupSeg_insertGap_stable (s₂ :: rest) ⟨hv2, hvr⟩ hpr h

private lemma stairStep_stable_one (enum : Nat → Rat) (n : Nat) (q v : Rat)
    (h : lookupSeg q (stairStep enum n) = some v) :
    lookupSeg q (stairStep enum (n + 1)) = some v := by
  have hv := validStair_stairStep enum n
  unfold stairStep
  dsimp only
  split
  · split
    · exact h
    · exact lookupSeg_insertGap_stable (stairStep enum n) hv.1 hv.2.1 h
  · exact h

private lemma stairStep_stable (enum : Nat → Rat) {n m : Nat} (hnm : n ≤ m) (q v : Rat)
    (h : lookupSeg q (stairStep enum n) = some v) :
    lookupSeg q (stairStep enum m) = some v := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact stairStep_stable_one enum _ q v ih

private lemma lookupSeg_insertGap_hits {u : Rat} :
    ∀ segs : List StairSeg,
      AllSegValid segs → PairwiseGap segs →
      (∃ s0 rest, segs = s0 :: rest ∧ ¬ ltQS2 (ofRat u) s0.lo) →
      (∃ init sl, segs = init ++ [sl] ∧ ¬ ltQS2 sl.hi (ofRat u)) →
      lookupSeg u segs = none →
      ∃ v, lookupSeg u (insertGap u segs) = some v
  | [], _, _, ⟨_, _, h, _⟩, _, _ => by cases h
  | [s], _, _, ⟨s0, _, hhead, hlo⟩, ⟨init, sl, hlast, hhi⟩, hnone => by
    have hs0 : s0 = s := by cases hhead; rfl
    rw [hs0] at hlo
    have hsl : sl = s := by
      cases init with
      | nil => cases hlast; rfl
      | cons _ tl => cases tl <;> simp at hlast
    rw [hsl] at hhi
    have hin : inSegBool u s = true := (inSegBool_eq_true_iff u s).mpr ⟨hlo, hhi⟩
    simp [lookupSeg, hin] at hnone
  | s₁ :: s₂ :: rest, ⟨_, hv2, hvr⟩, ⟨_, _, hb1, hb2, hpr⟩,
      ⟨s0, _, hhead, hlo⟩, ⟨init, sl, hlast, hhi⟩, hnone => by
    have hs0 : s0 = s₁ := by cases hhead; rfl
    rw [hs0] at hlo
    have hu_not_s1 : inSegBool u s₁ = false := by
      unfold lookupSeg at hnone
      cases hb : inSegBool u s₁ with
      | false => rfl
      | true => simp [hb] at hnone
    have hu_gt_s1 : ltQS2 s₁.hi (ofRat u) := by
      have hnot : ¬ (¬ ltQS2 (ofRat u) s₁.lo ∧ ¬ ltQS2 s₁.hi (ofRat u)) := by
        intro h
        have := (inSegBool_eq_true_iff u s₁).mpr h
        rw [hu_not_s1] at this; cases this
      have hne : (u - s₁.hi.a) ≠ 0 ∨ (0 - s₁.hi.b) ≠ 0 := Or.inr (by grind)
      rcases posQS2_total hne with hlt | hgt
      · exact hlt
      · exfalso
        apply hnot
        refine ⟨hlo, fun hlt2 => posQS2_asymm hlt2 hgt⟩
    have hnone_tail : lookupSeg u (s₂ :: rest) = none := by
      unfold lookupSeg at hnone
      simpa [hu_not_s1] using hnone
    have hne2 : (s₂.lo.a - u) ≠ 0 ∨ (s₂.lo.b - 0) ≠ 0 := Or.inr (by grind)
    rcases posQS2_total hne2 with hu_lt_s2 | hs2_lt_u
    · -- u falls in the gap (s₁.hi, s₂.lo)!
      have hgt1' : posQS2 (u - s₁.hi.a) (-s₁.hi.b) := by
        have h0s : (0 : Rat) - s₁.hi.b = -s₁.hi.b := by grind
        unfold ltQS2 ofRat at hu_gt_s1
        rwa [h0s] at hu_gt_s1
      have hlt2' : posQS2 (s₂.lo.a - u) s₂.lo.b := by
        have hs0' : s₂.lo.b - 0 = s₂.lo.b := by grind
        rwa [hs0'] at hu_lt_s2
      have hcond : (posQS2Bool (u - s₁.hi.a) (-s₁.hi.b) && posQS2Bool (s₂.lo.a - u) s₂.lo.b) = true := by
        apply (Bool.and_eq_true _ _).mpr
        exact ⟨(posQS2Bool_eq_true_iff _ _).mpr hgt1', (posQS2Bool_eq_true_iff _ _).mpr hlt2'⟩
      unfold insertGap
      rw [if_pos hcond]
      let r₁ := posMargin (u - s₁.hi.a) (-s₁.hi.b)
      let r₂ := posMargin (s₂.lo.a - u) s₂.lo.b
      let δ := ratMin r₁ r₂ / 2
      have hδ : 0 < δ := rat_div_pos (ratMin_pos (posMargin_pos hgt1') (posMargin_pos hlt2')) (by decide)
      have hin_mid : inSegBool u ⟨⟨u, -δ⟩, ⟨u, δ⟩, (s₁.val + s₂.val) / 2⟩ = true := by
        apply (inSegBool_eq_true_iff _ _).mpr
        constructor
        · unfold ltQS2 ofRat posQS2; grind
        · unfold ltQS2 ofRat posQS2; grind
      dsimp only [δ, r₁, r₂] at hin_mid
      refine ⟨(s₁.val + s₂.val) / 2, ?_⟩
      simp [lookupSeg, hu_not_s1, hin_mid]
    · -- u > s₂.lo, recurse into s₂ :: rest
      have hnot_lt_s2 : ¬ ltQS2 (ofRat u) s₂.lo := fun hlt => posQS2_asymm hlt hs2_lt_u
      have hcond_false : (posQS2Bool (u - s₁.hi.a) (-s₁.hi.b) && posQS2Bool (s₂.lo.a - u) s₂.lo.b) = false := by
        cases hc : posQS2Bool (s₂.lo.a - u) s₂.lo.b with
        | false => simp
        | true =>
          exfalso
          have : ltQS2 (ofRat u) s₂.lo := by
            have hs0' : s₂.lo.b - 0 = s₂.lo.b := by grind
            unfold ltQS2 ofRat
            rw [hs0']
            exact (posQS2Bool_eq_true_iff _ _).mp hc
          exact hnot_lt_s2 this
      have hlast_tail : ∃ init', s₂ :: rest = init' ++ [sl] := by
        cases init with
        | nil => simp at hlast
        | cons _ init' =>
          simp only [List.cons_append, List.cons.injEq] at hlast
          exact ⟨init', hlast.2⟩
      obtain ⟨init', hi'⟩ := hlast_tail
      obtain ⟨v, hv⟩ := lookupSeg_insertGap_hits (s₂ :: rest) ⟨hv2, hvr⟩ hpr
        ⟨s₂, rest, rfl, hnot_lt_s2⟩ ⟨init', sl, hi', hhi⟩ hnone_tail
      refine ⟨v, ?_⟩
      unfold insertGap
      rw [if_neg (by simp [hcond_false])]
      simp [lookupSeg, hu_not_s1, hv]

private lemma stairStep_covers_at_succ (enum : Nat → Rat) (n : Nat)
    (h0 : 0 ≤ enum n) (h1 : enum n ≤ 1) :
    ∃ v, lookupSeg (enum n) (stairStep enum (n + 1)) = some v := by
  have hv := validStair_stairStep enum n
  unfold stairStep
  have hcond : (decide (0 ≤ enum n) && decide (enum n ≤ 1)) = true := by
    simp [h0, h1]
  rw [if_pos hcond]
  cases hl : lookupSeg (enum n) (stairStep enum n) with
  | some v => exact ⟨v, hl⟩
  | none =>
    rcases hv with ⟨hav, hpg, ⟨s0, rest, hhead, hlo, _⟩, ⟨init, sl, hlast, hhi, _⟩⟩
    apply lookupSeg_insertGap_hits (stairStep enum n) hav hpg
    · refine ⟨s0, rest, hhead, ?_⟩
      rw [hlo, ltQS2_ofRat_iff]
      grind
    · refine ⟨init, sl, hlast, ?_⟩
      rw [hhi, ltQS2_ofRat_iff]
      grind
    · exact hl

private lemma stairLimit_covered (enum : Nat → Rat) (idx : Rat → Nat)
    (hcov : ∀ q : Rat, 0 ≤ q → q ≤ 1 → enum (idx q) = q)
    (q : Rat) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    lookupSeg q (stairStep enum (idx q + 1)) = some (stairLimit enum idx q) := by
  have heq : enum (idx q) = q := hcov q hq0 hq1
  obtain ⟨v, hv⟩ := stairStep_covers_at_succ enum (idx q) (by rwa [heq]) (by rwa [heq])
  rw [heq] at hv
  unfold stairLimit
  rw [hv]

private lemma lookupSeg_disjoint_unique {q : Rat} {s : StairSeg} :
    ∀ segs : List StairSeg,
      AllSegValid segs → PairwiseGap segs →
      s ∈ segs → inSegBool q s = true →
      lookupSeg q segs = some s.val
  | [], _, _, hmem, _ => by cases hmem
  | [a], _, _, hmem, hin => by
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp [lookupSeg, hin]
  | a :: b :: rest, ⟨_, hvb, hvr⟩, ⟨hgap, _, _, hb2, hpr⟩, hmem, hin => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [lookupSeg, hin]
    · have ha_false : inSegBool q a = false := by
        have hnot_lt_b : ∀ l : List StairSeg, AllSegValid l → PairwiseGap l →
            s ∈ l → inSegBool q s = true →
            ¬ ltQS2 (ofRat q) (l.head?.map StairSeg.lo |>.getD (ofRat 0)) := by
          intro l
          induction l with
          | nil => intro _ _ hm; cases hm
          | cons c tl ihl =>
            intro ⟨hvc, hvtl⟩ hpgl hm hin'
            simp only [List.head?_cons, Option.map_some, Option.getD_some]
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ((inSegBool_eq_true_iff q s).mp hin').1
            · cases tl with
              | nil => cases hm'
              | cons d tl' =>
                rcases hpgl with ⟨hgcd, _, _, _, hptl⟩
                have hnd : ¬ ltQS2 (ofRat q) d.lo := by simpa using ihl hvtl hptl hm' hin'
                intro hq_lt_c
                exact hnd (ltQS2_trans hq_lt_c (ltQS2_trans hvc hgcd))
        have hnb : ¬ ltQS2 (ofRat q) b.lo := by
          simpa using hnot_lt_b (b :: rest) ⟨hvb, hvr⟩ hpr hmem' hin
        have hne : b.lo.a - q ≠ 0 ∨ b.lo.b - 0 ≠ 0 := Or.inr (by grind)
        have hb_lt_q : ltQS2 b.lo (ofRat q) := by
          rcases posQS2_total hne with hlt | hgt
          · exact absurd hlt hnb
          · unfold ltQS2 ofRat
            have ha' : -(b.lo.a - q) = q - b.lo.a := by grind
            have hb' : -(b.lo.b - 0) = 0 - b.lo.b := by grind
            rwa [ha', hb'] at hgt
        exact inSegBool_of_hi_lt (ltQS2_trans hgap hb_lt_q)
      simp [lookupSeg, ha_false]
      exact lookupSeg_disjoint_unique (b :: rest) ⟨hvb, hvr⟩ hpr hmem' hin

private lemma lookupSeg_monotone {x y vx vy : Rat} (hxy : x ≤ y) :
    ∀ segs : List StairSeg,
      AllSegValid segs → PairwiseGap segs →
      lookupSeg x segs = some vx → lookupSeg y segs = some vy →
      vx ≤ vy
  | [], _, _, hx, _ => by simp [lookupSeg] at hx
  | [s], _, _, hx, hy => by
    unfold lookupSeg at hx hy
    cases hx1 : inSegBool x s <;> cases hy1 : inSegBool y s <;> simp [lookupSeg, hx1, hy1] at hx hy
    subst hx; subst hy; exact Rat.le_refl
  | s₁ :: s₂ :: rest, ⟨hv1, hv2, hvr⟩, ⟨hgap, hval, _, hb2, hpr⟩, hx, hy => by
    unfold lookupSeg at hx hy
    cases hx1 : inSegBool x s₁ with
    | true =>
      simp [hx1] at hx
      subst hx
      cases hy1 : inSegBool y s₁ with
      | true =>
        simp [hy1] at hy
        subst hy
        exact Rat.le_refl
      | false =>
        simp [hy1] at hy
        have htail_ge : ∀ l : List StairSeg, PairwiseGap l → ∀ s ∈ l,
            (l.head?.map StairSeg.val |>.getD 0) ≤ s.val := by
          intro l
          induction l with
          | nil => intro _ _ hm; cases hm
          | cons a tl ihl =>
            intro hpg_l s hm
            simp only [List.head?_cons, Option.map_some, Option.getD_some]
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact Rat.le_refl
            · cases tl with
              | nil => cases hm'
              | cons b tl' =>
                rcases hpg_l with ⟨_, hvab, _, _, hptl⟩
                have := ihl hptl s hm'
                simp only [List.head?_cons, Option.map_some, Option.getD_some] at this
                grind
        have hmem_y : ∃ s ∈ (s₂ :: rest), s.val = vy := by
          have aux : ∀ l : List StairSeg, lookupSeg y l = some vy → ∃ s ∈ l, s.val = vy := by
            intro l
            induction l with
            | nil => intro h; simp [lookupSeg] at h
            | cons a tl ihl =>
              intro h
              unfold lookupSeg at h
              cases ha : inSegBool y a with
              | true =>
                simp [ha] at h
                exact ⟨a, List.mem_cons_self, h⟩
              | false =>
                simp [ha] at h
                obtain ⟨s, hm, hsv⟩ := ihl h
                exact ⟨s, List.mem_cons_of_mem a hm, hsv⟩
          exact aux (s₂ :: rest) hy
        obtain ⟨sy, hsy_mem, hsy_val⟩ := hmem_y
        have hge := htail_ge (s₂ :: rest) hpr sy hsy_mem
        simp only [List.head?_cons, Option.map_some, Option.getD_some] at hge
        grind
    | false =>
      simp [hx1] at hx
      cases hy1 : inSegBool y s₁ with
      | true =>
        exfalso
        have hy_le_s1 : ¬ ltQS2 s₁.hi (ofRat y) := ((inSegBool_eq_true_iff y s₁).mp hy1).2
        -- x is in s₂ :: rest, so ¬ x < s₂.lo, hence s₁.hi < s₂.lo ≤ x ≤ y, so s₁.hi < y, contradiction!
        have hnot_lt_s2 : ∀ l : List StairSeg, AllSegValid l → PairwiseGap l →
            lookupSeg x l = some vx →
            ¬ ltQS2 (ofRat x) (l.head?.map StairSeg.lo |>.getD (ofRat 0)) := by
          intro l
          induction l with
          | nil => intro _ _ hl; simp [lookupSeg] at hl
          | cons a tl ihl =>
            intro ⟨hva, hvtl⟩ hpgl hl
            simp only [List.head?_cons, Option.map_some, Option.getD_some]
            unfold lookupSeg at hl
            cases ha : inSegBool x a with
            | true => exact ((inSegBool_eq_true_iff x a).mp ha).1
            | false =>
              simp [ha] at hl
              cases tl with
              | nil => simp [lookupSeg] at hl
              | cons b tl' =>
                rcases hpgl with ⟨hgab, _, _, _, hptl⟩
                have hnb : ¬ ltQS2 (ofRat x) b.lo := by simpa using ihl hvtl hptl hl
                intro hx_lt_a
                exact hnb (ltQS2_trans hx_lt_a (ltQS2_trans hva hgab))
        have hns2 : ¬ ltQS2 (ofRat x) s₂.lo := by
          simpa using hnot_lt_s2 (s₂ :: rest) ⟨hv2, hvr⟩ hpr hx
        have hne : s₂.lo.a - x ≠ 0 ∨ s₂.lo.b - 0 ≠ 0 := Or.inr (by grind)
        have hs2_lt_x : ltQS2 s₂.lo (ofRat x) := by
          rcases posQS2_total hne with hlt | hgt
          · exact absurd hlt hns2
          · unfold ltQS2 ofRat
            have ha : -(s₂.lo.a - x) = x - s₂.lo.a := by grind
            have hb : -(s₂.lo.b - 0) = 0 - s₂.lo.b := by grind
            rwa [ha, hb] at hgt
        have hs1_lt_x : ltQS2 s₁.hi (ofRat x) := ltQS2_trans hgap hs2_lt_x
        have hs1_lt_y : ltQS2 s₁.hi (ofRat y) := by
          rcases rat_lt_or_eq hxy with hlt | rfl
          · exact ltQS2_trans hs1_lt_x ((ltQS2_ofRat_iff x y).mpr hlt)
          · exact hs1_lt_x
        exact hy_le_s1 hs1_lt_y
      | false =>
        simp [hy1] at hy
        exact lookupSeg_monotone hxy (s₂ :: rest) ⟨hv2, hvr⟩ hpr hx hy

private lemma inSegBool_locally_const_radius {x : Rat} {s : StairSeg}
    (hin : inSegBool x s = true)
    (hlo_cond : s.lo = ofRat 0 ∨ s.lo.b ≠ 0)
    (hhi_cond : s.hi = ofRat 1 ∨ s.hi.b ≠ 0) :
    ∃ δ : Rat, 0 < δ ∧
      ∀ y : Rat, 0 ≤ y → y ≤ 1 → ratAbs (y - x) < δ → inSegBool y s = true := by
  have h1 : ∃ r₁ : Rat, 0 < r₁ ∧
      ∀ y : Rat, 0 ≤ y → ratAbs (y - x) < r₁ → ¬ ltQS2 (ofRat y) s.lo := by
    rcases hlo_cond with hlo0 | hlob
    · refine ⟨1, by decide, fun y hy0 _ => ?_⟩
      rw [hlo0, ltQS2_ofRat_iff]
      grind
    · have hnot : ¬ ltQS2 (ofRat x) s.lo := ((inSegBool_eq_true_iff x s).mp hin).1
      have hne : s.lo.a - x ≠ 0 ∨ s.lo.b - 0 ≠ 0 := Or.inr (by grind)
      have hpos : posQS2 (x - s.lo.a) (-s.lo.b) := by
        rcases posQS2_total hne with hlt | hgt
        · exact absurd hlt hnot
        · have ha : -(s.lo.a - x) = x - s.lo.a := by grind
          have hb : -(s.lo.b - 0) = -s.lo.b := by grind
          rwa [ha, hb] at hgt
      let r₁ := posMargin (x - s.lo.a) (-s.lo.b)
      refine ⟨r₁, posMargin_pos hpos, fun y _ hyx => ?_⟩
      have hsub : posQS2 ((x - s.lo.a) - r₁) (-s.lo.b) := posMargin_lt hpos
      have hy_gt : r₁ + (y - x) > 0 := by
        have := (ratAbs_lt_iff.mp hyx).1
        grind
      have hpos_y : posQS2 (y - s.lo.a) (-s.lo.b) := by
        have h := posQS2_add_nonneg hsub (Rat.le_of_lt hy_gt) (Rat.le_refl)
        have heq1 : ((x - s.lo.a) - r₁) + (r₁ + (y - x)) = y - s.lo.a := by grind
        have heq2 : -s.lo.b + 0 = -s.lo.b := by grind
        rwa [heq1, heq2] at h
      intro hlt
      have h' : posQS2 (-(y - s.lo.a)) (-(-s.lo.b)) := by
        have ha : -(y - s.lo.a) = s.lo.a - y := by grind
        have hb : -(-s.lo.b) = s.lo.b - 0 := by grind
        rw [ha, hb]
        exact hlt
      exact posQS2_asymm hpos_y h'
  have h2 : ∃ r₂ : Rat, 0 < r₂ ∧
      ∀ y : Rat, y ≤ 1 → ratAbs (y - x) < r₂ → ¬ ltQS2 s.hi (ofRat y) := by
    rcases hhi_cond with hhi1 | hhib
    · refine ⟨1, by decide, fun y hy1 _ => ?_⟩
      rw [hhi1, ltQS2_ofRat_iff]
      grind
    · have hnot : ¬ ltQS2 s.hi (ofRat x) := ((inSegBool_eq_true_iff x s).mp hin).2
      have hne : x - s.hi.a ≠ 0 ∨ 0 - s.hi.b ≠ 0 := Or.inr (by grind)
      have hpos : posQS2 (s.hi.a - x) s.hi.b := by
        rcases posQS2_total hne with hlt | hgt
        · exact absurd hlt hnot
        · have ha : -(x - s.hi.a) = s.hi.a - x := by grind
          have hb : -(0 - s.hi.b) = s.hi.b := by grind
          rwa [ha, hb] at hgt
      let r₂ := posMargin (s.hi.a - x) s.hi.b
      refine ⟨r₂, posMargin_pos hpos, fun y _ hyx => ?_⟩
      have hsub : posQS2 ((s.hi.a - x) - r₂) s.hi.b := posMargin_lt hpos
      have hy_lt : r₂ - (y - x) > 0 := by
        have := (ratAbs_lt_iff.mp hyx).2
        grind
      have hpos_y : posQS2 (s.hi.a - y) s.hi.b := by
        have h := posQS2_add_nonneg hsub (Rat.le_of_lt hy_lt) (Rat.le_refl)
        have heq1 : ((s.hi.a - x) - r₂) + (r₂ - (y - x)) = s.hi.a - y := by grind
        have heq2 : s.hi.b + 0 = s.hi.b := by grind
        rwa [heq1, heq2] at h
      intro hlt
      have h' : posQS2 (-(s.hi.a - y)) (-s.hi.b) := by
        have ha : -(s.hi.a - y) = y - s.hi.a := by grind
        have hb : -s.hi.b = 0 - s.hi.b := by grind
        rw [ha, hb]
        exact hlt
      exact posQS2_asymm hpos_y h'
  obtain ⟨r₁, hr₁, h1'⟩ := h1
  obtain ⟨r₂, hr₂, h2'⟩ := h2
  refine ⟨ratMin r₁ r₂, ratMin_pos hr₁ hr₂, fun y hy0 hy1 hyx => ?_⟩
  apply (inSegBool_eq_true_iff y s).mpr
  exact ⟨h1' y hy0 (rat_lt_of_lt_of_le hyx (ratMin_le_left r₁ r₂)),
    h2' y hy1 (rat_lt_of_lt_of_le hyx (ratMin_le_right r₁ r₂))⟩

private lemma validStair_seg_endpoints {segs : List StairSeg} (hv : ValidStair segs)
    {s : StairSeg} (hmem : s ∈ segs) :
    (s.lo = ofRat 0 ∨ s.lo.b ≠ 0) ∧ (s.hi = ofRat 1 ∨ s.hi.b ≠ 0) := by
  rcases hv with ⟨_, hpg, ⟨s0, rest, hhead, hlo0, _⟩, ⟨init, sl, hlast, hhi1, _⟩⟩
  constructor
  · have aux_lo : ∀ l : List StairSeg, PairwiseGap l →
        (∃ a r, l = a :: r ∧ a.lo = ofRat 0) →
        ∀ t ∈ l, t.lo = ofRat 0 ∨ t.lo.b ≠ 0 := by
      intro l
      induction l with
      | nil => intro _ ⟨_, _, h, _⟩; cases h
      | cons a tl ihl =>
        intro hpgl ⟨a', r', heq, ha0⟩ t ht
        have : a' = a := by cases heq; rfl
        subst this
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl ha0
        · cases tl with
          | nil => cases ht'
          | cons b tl' =>
            rcases hpgl with ⟨_, _, _, hbb, hptl⟩
            have aux2 : ∀ l' : List StairSeg, PairwiseGap l' →
                (∀ c r'', l' = c :: r'' → c.lo.b ≠ 0) →
                ∀ u ∈ l', u.lo.b ≠ 0 := by
              intro l'
              induction l' with
              | nil => intro _ _ _ hu; cases hu
              | cons c tl'' ihl' =>
                intro hp' hc u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact hc u tl'' rfl
                · cases tl'' with
                  | nil => cases hu'
                  | cons d tl''' =>
                    rcases hp' with ⟨_, _, _, hdb, hp''⟩
                    exact ihl' hp'' (fun _ _ he => by cases he; exact hdb) u hu'
            exact Or.inr (aux2 (b :: tl') hptl (fun _ _ he => by cases he; exact hbb) t ht')
    exact aux_lo segs hpg ⟨s0, rest, hhead, hlo0⟩ s hmem
  · have aux_hi : ∀ l : List StairSeg, PairwiseGap l →
        (∃ ini z, l = ini ++ [z] ∧ z.hi = ofRat 1) →
        ∀ t ∈ l, t.hi = ofRat 1 ∨ t.hi.b ≠ 0 := by
      intro l
      induction l with
      | nil => intro _ ⟨ini, z, h, _⟩; cases ini <;> simp at h
      | cons a tl ihl =>
        intro hpgl ⟨ini, z, heq, hz1⟩ t ht
        cases tl with
        | nil =>
          have hta : t = a := by simpa using ht
          subst hta
          have haz : t = z := by
            cases ini with
            | nil => cases heq; rfl
            | cons _ tl' => cases tl' <;> simp at heq
          subst haz
          exact Or.inl hz1
        | cons b tl' =>
          rcases hpgl with ⟨_, _, hab, _, hptl⟩
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact Or.inr hab
          · cases ini with
            | nil => simp at heq
            | cons _ ini' =>
              simp only [List.cons_append, List.cons.injEq] at heq
              exact ihl hptl ⟨ini', z, heq.2, hz1⟩ t ht'
    exact aux_hi segs hpg ⟨init, sl, hlast, hhi1⟩ s hmem

private lemma lookupSeg_some_mem {q v : Rat} :
    ∀ segs : List StairSeg, lookupSeg q segs = some v →
      ∃ s ∈ segs, inSegBool q s = true ∧ s.val = v
  | [], h => by simp [lookupSeg] at h
  | a :: rest, h => by
    unfold lookupSeg at h
    cases ha : inSegBool q a with
    | true =>
      simp [ha] at h
      exact ⟨a, List.mem_cons_self, ha, h⟩
    | false =>
      simp [ha] at h
      obtain ⟨s, hm, hin, hv⟩ := lookupSeg_some_mem rest h
      exact ⟨s, List.mem_cons_of_mem a hm, hin, hv⟩

private lemma stairLimit_locallyConst (enum : Nat → Rat) (idx : Rat → Nat)
    (hcov : ∀ q : Rat, 0 ≤ q → q ≤ 1 → enum (idx q) = q) :
    LocallyConstOnUnit (stairLimit enum idx) := by
  intro x hx0 hx1
  let n := idx x + 1
  have hcov_x : lookupSeg x (stairStep enum n) = some (stairLimit enum idx x) :=
    stairLimit_covered enum idx hcov x hx0 hx1
  have hvn := validStair_stairStep enum n
  obtain ⟨s, hsmem, hsin, hsval⟩ := lookupSeg_some_mem (stairStep enum n) hcov_x
  obtain ⟨hlo_c, hhi_c⟩ := validStair_seg_endpoints hvn hsmem
  obtain ⟨δ, hδ, hrad⟩ := inSegBool_locally_const_radius hsin hlo_c hhi_c
  refine ⟨δ, hδ, fun y hy0 hy1 hyx => ?_⟩
  have hy_in : inSegBool y s = true := hrad y hy0 hy1 hyx
  have hlookup_y_n : lookupSeg y (stairStep enum n) = some s.val :=
    lookupSeg_disjoint_unique (stairStep enum n) hvn.1 hvn.2.1 hsmem hy_in
  have hcov_y : lookupSeg y (stairStep enum (idx y + 1)) = some (stairLimit enum idx y) :=
    stairLimit_covered enum idx hcov y hy0 hy1
  let M := max n (idx y + 1)
  have h1 : lookupSeg y (stairStep enum M) = some s.val :=
    stairStep_stable enum (Nat.le_max_left n (idx y + 1)) y s.val hlookup_y_n
  have h2 : lookupSeg y (stairStep enum M) = some (stairLimit enum idx y) :=
    stairStep_stable enum (Nat.le_max_right n (idx y + 1)) y (stairLimit enum idx y) hcov_y
  rw [h1] at h2
  have : s.val = stairLimit enum idx y := Option.some.inj h2
  rw [← this, hsval]

private lemma stairLimit_monotone (enum : Nat → Rat) (idx : Rat → Nat)
    (hcov : ∀ q : Rat, 0 ≤ q → q ≤ 1 → enum (idx q) = q) :
    MonotoneOnUnit (stairLimit enum idx) := by
  intro x y hx0 hxy hy1
  have hx1 : x ≤ 1 := by grind
  have hy0 : 0 ≤ y := by grind
  let M := max (idx x + 1) (idx y + 1)
  have hxM : lookupSeg x (stairStep enum M) = some (stairLimit enum idx x) :=
    stairStep_stable enum (Nat.le_max_left _ _) x _ (stairLimit_covered enum idx hcov x hx0 hx1)
  have hyM : lookupSeg y (stairStep enum M) = some (stairLimit enum idx y) :=
    stairStep_stable enum (Nat.le_max_right _ _) y _ (stairLimit_covered enum idx hcov y hy0 hy1)
  have hvM := validStair_stairStep enum M
  exact lookupSeg_monotone hxy (stairStep enum M) hvM.1 hvM.2.1 hxM hyM

private lemma stairLimit_zero (enum : Nat → Rat) (idx : Rat → Nat)
    (hcov : ∀ q : Rat, 0 ≤ q → q ≤ 1 → enum (idx q) = q) :
    stairLimit enum idx 0 = 0 := by
  have h0 : lookupSeg 0 (stairStep enum 0) = some 0 := by
    change lookupSeg 0 stairInit = some 0
    unfold stairInit lookupSeg
    have hin : inSegBool 0 ⟨ofRat 0, ⟨0, 1 / 4⟩, 0⟩ = true := by
      apply (inSegBool_eq_true_iff _ _).mpr
      unfold ltQS2 ofRat posQS2
      grind
    simp [hin]
  have h1 : lookupSeg 0 (stairStep enum (idx 0 + 1)) = some 0 :=
    stairStep_stable enum (Nat.zero_le _) 0 0 h0
  have h2 : lookupSeg 0 (stairStep enum (idx 0 + 1)) = some (stairLimit enum idx 0) :=
    stairLimit_covered enum idx hcov 0 (by grind) (by grind)
  rw [h1] at h2
  exact (Option.some.inj h2).symm

private lemma stairLimit_one (enum : Nat → Rat) (idx : Rat → Nat)
    (hcov : ∀ q : Rat, 0 ≤ q → q ≤ 1 → enum (idx q) = q) :
    stairLimit enum idx 1 = 1 := by
  have h0 : lookupSeg 1 (stairStep enum 0) = some 1 := by
    change lookupSeg 1 stairInit = some 1
    unfold stairInit lookupSeg
    have hnot1 : inSegBool 1 ⟨ofRat 0, ⟨0, 1 / 4⟩, 0⟩ = false := by
      apply inSegBool_of_hi_lt
      unfold ltQS2 ofRat posQS2
      right; right; left
      grind
    have hin2 : inSegBool 1 ⟨⟨1, -(1 / 4)⟩, ofRat 1, 1⟩ = true := by
      apply (inSegBool_eq_true_iff _ _).mpr
      unfold ltQS2 ofRat posQS2
      grind
    simp [lookupSeg, hnot1, hin2]
  have h1 : lookupSeg 1 (stairStep enum (idx 1 + 1)) = some 1 :=
    stairStep_stable enum (Nat.zero_le _) 1 1 h0
  have h2 : lookupSeg 1 (stairStep enum (idx 1 + 1)) = some (stairLimit enum idx 1) :=
    stairLimit_covered enum idx hcov 1 (by grind) (by grind)
  rw [h1] at h2
  exact (Option.some.inj h2).symm

private lemma stairLimit_half (enum : Nat → Rat) (idx : Rat → Nat)
    (hcov : ∀ q : Rat, 0 ≤ q → q ≤ 1 → enum (idx q) = q)
    (he0 : enum 0 = 1 / 2) :
    stairLimit enum idx (1 / 2) = 1 / 2 := by
  have h1 : lookupSeg (1 / 2) (stairStep enum 1) = some (1 / 2) := by
    unfold stairStep
    rw [he0]
    have hcond : (decide ((0 : Rat) ≤ 1 / 2) && decide ((1 / 2 : Rat) ≤ 1)) = true := by
      simp [Bool.and_eq_true, decide_eq_true_eq]
      grind
    rw [if_pos hcond]
    change lookupSeg (1 / 2) (match lookupSeg (1 / 2) stairInit with
      | some _ => stairInit
      | none => insertGap (1 / 2) stairInit) = some (1 / 2)
    have hgt1 : posQS2 ((1 / 2 : Rat) - 0) (-(1 / 4 : Rat)) := by
      unfold posQS2; right; right; left; grind
    have hlt2 : posQS2 ((1 : Rat) - 1 / 2) (-(1 / 4 : Rat)) := by
      unfold posQS2; right; right; left; grind
    have hnot1 : inSegBool (1 / 2) ⟨ofRat 0, ⟨0, 1 / 4⟩, 0⟩ = false := by
      apply inSegBool_of_hi_lt
      unfold ltQS2 ofRat
      have h0s : (0 : Rat) - 1 / 4 = -(1 / 4) := by grind
      rw [h0s]
      exact hgt1
    have hnot2 : inSegBool (1 / 2) ⟨⟨1, -(1 / 4)⟩, ofRat 1, 1⟩ = false := by
      cases hb : inSegBool (1 / 2) ⟨⟨1, -(1 / 4)⟩, ofRat 1, 1⟩ with
      | false => rfl
      | true =>
        exfalso
        have h' := ((inSegBool_eq_true_iff _ _).mp hb).1
        apply h'
        unfold ltQS2 ofRat
        have hs0 : -(1 / 4 : Rat) - 0 = -(1 / 4) := by grind
        rw [hs0]
        exact hlt2
    have hnone : lookupSeg (1 / 2) stairInit = none := by
      simp [stairInit, lookupSeg, hnot1, hnot2]
    rw [hnone]
    dsimp only
    unfold stairInit insertGap
    have hgap : (posQS2Bool ((1 / 2 : Rat) - 0) (-(1 / 4 : Rat)) &&
        posQS2Bool ((1 : Rat) - 1 / 2) (-(1 / 4 : Rat))) = true := by
      apply (Bool.and_eq_true _ _).mpr
      exact ⟨(posQS2Bool_eq_true_iff _ _).mpr hgt1, (posQS2Bool_eq_true_iff _ _).mpr hlt2⟩
    rw [if_pos hgap]
    let r₁ := posMargin ((1 / 2 : Rat) - 0) (-(1 / 4 : Rat))
    let r₂ := posMargin ((1 : Rat) - 1 / 2) (-(1 / 4 : Rat))
    let δ := ratMin r₁ r₂ / 2
    have hδ : 0 < δ := rat_div_pos (ratMin_pos (posMargin_pos hgt1) (posMargin_pos hlt2)) (by decide)
    have hin_mid : inSegBool (1 / 2) ⟨⟨1 / 2, -δ⟩, ⟨1 / 2, δ⟩, ((0 : Rat) + 1) / 2⟩ = true := by
      apply (inSegBool_eq_true_iff _ _).mpr
      unfold ltQS2 ofRat posQS2
      grind
    dsimp only [δ, r₁, r₂] at hin_mid
    simp [lookupSeg, hnot1, hin_mid]
    grind
  let M := max 1 (idx (1 / 2) + 1)
  have hM1 : lookupSeg (1 / 2) (stairStep enum M) = some (1 / 2) :=
    stairStep_stable enum (Nat.le_max_left _ _) (1 / 2) (1 / 2) h1
  have hM2 : lookupSeg (1 / 2) (stairStep enum M) = some (stairLimit enum idx (1 / 2)) :=
    stairStep_stable enum (Nat.le_max_right _ _) (1 / 2) _
      (stairLimit_covered enum idx hcov (1 / 2) (by grind) (by grind))
  rw [hM1] at hM2
  exact (Option.some.inj hM2).symm

/-! ### Section 5: Constructive enumeration `ratEnum` / `ratIdx` -/

private lemma tri_succ (k : Nat) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by grind
  rw [h]
  omega

private lemma tri_mono {k s : Nat} (h : k ≤ s) : k * (k + 1) / 2 ≤ s * (s + 1) / 2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hle ih =>
    rw [tri_succ]
    omega

private lemma unpairAux_tri (s b : Nat) (hbs : b ≤ s) :
    ∀ d k : Nat, k + d = s →
      unpairAux (s * (s + 1) / 2 - k * (k + 1) / 2 + b) k = (s - b, b) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hks : k = s := by omega
    subst hks
    rw [Nat.sub_self, Nat.zero_add]
    unfold unpairAux
    rw [if_pos (by omega)]
  | succ d ih =>
    intro k hk
    have hle1 : k + 1 ≤ s := by omega
    have htri : k * (k + 1) / 2 + (k + 1) ≤ s * (s + 1) / 2 := by
      have := tri_mono hle1
      rw [tri_succ] at this
      exact this
    have hge : k + 1 ≤ s * (s + 1) / 2 - k * (k + 1) / 2 + b := by omega
    unfold unpairAux
    rw [if_neg (by omega)]
    have hsub : s * (s + 1) / 2 - k * (k + 1) / 2 + b - (k + 1) =
        s * (s + 1) / 2 - (k + 1) * (k + 2) / 2 + b := by
      rw [tri_succ]
      omega
    rw [hsub]
    exact ih (k + 1) (by omega)

private lemma unpairAux_pairNat (a b : Nat) : unpairAux (pairNat a b) 0 = (a, b) := by
  have h := unpairAux_tri (a + b) b (by omega) (a + b) 0 (by omega)
  simp only [Nat.zero_mul, Nat.zero_div, Nat.sub_zero] at h
  have hab : a + b - b = a := by omega
  rw [hab] at h
  simpa [pairNat] using h

private lemma ratEnum_ratIdx (q : Rat) (hq0 : 0 ≤ q) : ratEnum (ratIdx q) = q := by
  dsimp only [ratIdx, ratEnum]
  rw [unpairAux_pairNat]
  have hnum : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
  have hden : q.den - 1 + 1 = q.den := by have := q.den_pos; omega
  rw [hden]
  have hcast : ((q.num.toNat : Nat) : Rat) = (q.num : Rat) := by
    rw [← Rat.intCast_natCast, hnum]
  rw [hcast]
  exact rat_num_div_den q

/-! ### Section 6: Constructive Mean-Value Constant Theorem & Uniform Obstructions -/

private lemma uniformZeroDeriv_const {f : Rat → Rat} (huf : UniformZeroDerivOnUnit f)
    {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : f x = f 0 := by
  by_cases hne : f x = f 0
  · exact hne
  · exfalso
    let d := ratAbs (f x - f 0)
    have hd_pos : 0 < d := by
      have hnn := ratAbs_nonneg (f x - f 0)
      rcases rat_lt_or_eq hnn with hlt | heq
      · exact hlt
      · exfalso
        have : f x - f 0 = 0 := (ratAbs_eq_zero_iff _).mp heq.symm
        exact hne (by grind)
    obtain ⟨δ, hδ, hstep⟩ := huf (d / 2) (rat_div_pos hd_pos (by decide))
    let N : Nat := δ.den + 1
    have hNpos : (0 : Rat) < (N : Rat) := by
      have : (0 : Int) < (N : Int) := by omega
      simpa [Rat.intCast_natCast] using (Rat.intCast_lt_intCast.mpr this)
    have hinv_lt : (1 : Rat) / (N : Rat) < δ := rat_inv_nat_lt_of_pos hδ
    have hgrid : ∀ k : Nat, k ≤ N →
        ratAbs (f (((k : Rat) * x) / (N : Rat)) - f 0) ≤
          (d / 2) * (((k : Rat) * x) / (N : Rat)) := by
      intro k hk
      induction k with
      | zero =>
        have hz : (((0 : Nat) : Rat) * x) / (N : Rat) = 0 := by
          simp [Rat.div_def]
        rw [hz]
        have h0 : f 0 - f 0 = 0 := by grind
        rw [h0, ratAbs_zero]
        grind
      | succ k ih =>
        have hkN : k ≤ N := by omega
        have ihk := ih hkN
        let pk : Rat := ((k : Rat) * x) / (N : Rat)
        let pk1 : Rat := (((k + 1 : Nat) : Rat) * x) / (N : Rat)
        have hk_nn : (0 : Rat) ≤ (k : Rat) := by
          have : (0 : Int) ≤ (k : Int) := by omega
          simpa [Rat.intCast_natCast] using (Rat.intCast_le_intCast.mpr this)
        have hk1_nn : (0 : Rat) ≤ ((k + 1 : Nat) : Rat) := by
          have : (0 : Int) ≤ ((k + 1 : Nat) : Int) := by omega
          simpa [Rat.intCast_natCast] using (Rat.intCast_le_intCast.mpr this)
        have hpk0 : 0 ≤ pk := by
          dsimp only [pk]
          rw [Rat.div_def]
          exact rat_mul_nonneg (rat_mul_nonneg hk_nn hx0) (Rat.le_of_lt (Rat.inv_pos.mpr hNpos))
        have hpk1_0 : 0 ≤ pk1 := by
          dsimp only [pk1]
          rw [Rat.div_def]
          exact rat_mul_nonneg (rat_mul_nonneg hk1_nn hx0) (Rat.le_of_lt (Rat.inv_pos.mpr hNpos))
        have hpk_le : pk ≤ 1 := by
          apply rat_div_le_of_le_mul hNpos
          have hk_le_N : (k : Rat) ≤ (N : Rat) := by
            have : (k : Int) ≤ (N : Int) := by omega
            simpa [Rat.intCast_natCast] using (Rat.intCast_le_intCast.mpr this)
          have h1 : (k : Rat) * x ≤ (k : Rat) * 1 := rat_mul_le_mul_of_nonneg_left hk_nn hx1
          grind
        have hpk1_le : pk1 ≤ 1 := by
          apply rat_div_le_of_le_mul hNpos
          have hk1_le_N : ((k + 1 : Nat) : Rat) ≤ (N : Rat) := by
            have : ((k + 1 : Nat) : Int) ≤ (N : Int) := by omega
            simpa [Rat.intCast_natCast] using (Rat.intCast_le_intCast.mpr this)
          have h1 : ((k + 1 : Nat) : Rat) * x ≤ ((k + 1 : Nat) : Rat) * 1 :=
            rat_mul_le_mul_of_nonneg_left hk1_nn hx1
          grind
        have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
          have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
          rw [← Rat.intCast_natCast, ← Rat.intCast_natCast, this, Rat.intCast_add]
          rfl
        have hdiff : pk1 - pk = x / (N : Rat) := by
          dsimp only [pk1, pk]
          rw [hcast, Rat.div_def, Rat.div_def, Rat.div_def]
          grind
        have hxN_nn : 0 ≤ x / (N : Rat) := by
          rw [Rat.div_def]
          exact rat_mul_nonneg hx0 (Rat.le_of_lt (Rat.inv_pos.mpr hNpos))
        have hxN_le : x / (N : Rat) ≤ (1 : Rat) / (N : Rat) := by
          rw [Rat.div_def, Rat.div_def]
          exact rat_mul_le_mul_of_nonneg_right hx1 (Rat.le_of_lt (Rat.inv_pos.mpr hNpos))
        have habs_lt : ratAbs (pk1 - pk) < δ := by
          rw [hdiff, ratAbs_self_nonneg hxN_nn]
          exact rat_lt_of_le_of_lt hxN_le hinv_lt
        have hstep_k : ratAbs (f pk1 - f pk) ≤ (d / 2) * ratAbs (pk1 - pk) :=
          hstep pk pk1 hpk0 hpk_le hpk1_0 hpk1_le habs_lt
        rw [hdiff, ratAbs_self_nonneg hxN_nn] at hstep_k
        have htri : ratAbs (f pk1 - f 0) ≤ ratAbs (f pk1 - f pk) + ratAbs (f pk - f 0) := by
          have : f pk1 - f 0 = (f pk1 - f pk) + (f pk - f 0) := by grind
          rw [this]
          exact ratAbs_add_le _ _
        have hsum_eq : (d / 2) * (x / (N : Rat)) + (d / 2) * pk = (d / 2) * pk1 := by
          dsimp only [pk1, pk]
          rw [hcast, Rat.div_def, Rat.div_def, Rat.div_def]
          grind
        change ratAbs (f pk1 - f 0) ≤ (d / 2) * pk1
        grind
    have hN := hgrid N (Nat.le_refl N)
    have hNx : ((N : Rat) * x) / (N : Rat) = x := by
      have hN0 : (N : Rat) ≠ 0 := by grind
      rw [Rat.div_def]
      calc
        ((N : Rat) * x) * (N : Rat)⁻¹ = x * ((N : Rat) * (N : Rat)⁻¹) := by grind
        _ = x * 1 := by rw [Rat.mul_inv_cancel _ hN0]
        _ = x := by grind
    rw [hNx] at hN
    have hdx : (d / 2) * x ≤ (d / 2) * 1 :=
      rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt (rat_div_pos hd_pos (by decide))) hx1
    change d ≤ (d / 2) * x at hN
    grind

/-- Complete verified proof for MO-437215. -/
theorem OMA.solution : type_of% @OMA.S_mo_437215.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨two_mul_sq_ne_one, cutStep_locallyConst,
      locallyConst_implies_zeroDeriv cutStep_locallyConst,
      cutStep_monotone, cutStep_zero, cutStep_one, cutStep_not_uniformCont⟩
  · intro enum idx hcov
    refine ⟨fun n m hnm q v h => stairStep_stable enum hnm q v h,
      fun q hq0 hq1 => stairLimit_covered enum idx hcov q hq0 hq1,
      stairLimit_locallyConst enum idx hcov,
      locallyConst_implies_zeroDeriv (stairLimit_locallyConst enum idx hcov),
      stairLimit_monotone enum idx hcov,
      stairLimit_zero enum idx hcov,
      stairLimit_one enum idx hcov,
      fun he0 => stairLimit_half enum idx hcov he0⟩
  · exact ⟨rfl, fun q hq0 _ => ratEnum_ratIdx q hq0⟩
  · refine ⟨fun f huf x hx0 hx1 => uniformZeroDeriv_const huf hx0 hx1, ?_, ?_⟩
    · intro huf
      have h := uniformZeroDeriv_const huf (by decide : (0 : Rat) ≤ 1) (Rat.le_refl)
      rw [cutStep_one, cutStep_zero] at h
      grind
    · intro enum idx hcov huf
      have h := uniformZeroDeriv_const huf (by decide : (0 : Rat) ≤ 1) (Rat.le_refl)
      rw [stairLimit_one enum idx hcov, stairLimit_zero enum idx hcov] at h
      grind

