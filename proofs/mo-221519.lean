import OMAStatements.S_mo_221519

/-!
# Proof of `OMA.S_mo_221519.main`

We prove all three parts constructively without `Classical.choice` or cocycle formulas:
1. Commutator lift-independence and non-splitting criterion for any central extension
   `1 → A → E → G → 1`.
2. Equivariant line-bundle fiber-character obstruction: if commuting `g, t ∈ G` with
   `t · x₀ = x₀` have a lift `et` acting by distinct scalars `χ₀ ≠ χ₁` on the fibers
   over `x₀` and `g · x₀`, then every pair of lifts of `(g, t)` has commutator
   `ι (χ₀ * χ₁⁻¹) ≠ 1`, obstructing any splitting.
3. Explicit central extension `LoopExt A → LoopBase A` acting on the determinant line
   bundle `ℤ × A` over the `SL₂` affine Grassmannian lattice orbit `{Λₙ = tⁿ𝒪 ⊕ t⁻ⁿ𝒪}`,
   where `g_loop = (1, 1)` shifts `n ↦ n + 1` and `t_const = (0, c)` fixes every `Λₙ`
   with fiber character `c ^ (-2 * n)`.
-/

namespace OMA.S_mo_221519.Proof

open OMA.S_mo_221519

private lemma lift_diff_central {A E G : Type*} [CommGroup A] [Group E] [Group G]
    {ι : A →* E} {π : E →* G} (hce : IsCentralExt ι π)
    {e₁ e₂ : E} (h : π e₁ = π e₂) :
    ∃ a : A, e₁ = ι a * e₂ := by
  have hker : π (e₁ * e₂⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  rcases (hce.2.2.1 (e₁ * e₂⁻¹)).mp hker with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [ha, inv_mul_cancel_right]

private lemma comm_indep {A E G : Type*} [CommGroup A] [Group E] [Group G]
    {ι : A →* E} {π : E →* G} (hce : IsCentralExt ι π)
    {g t : G} {eg₁ eg₂ et₁ et₂ : E}
    (hg₁ : π eg₁ = g) (hg₂ : π eg₂ = g) (ht₁ : π et₁ = t) (ht₂ : π et₂ = t) :
    eg₁ * et₁ * eg₁⁻¹ * et₁⁻¹ = eg₂ * et₂ * eg₂⁻¹ * et₂⁻¹ := by
  rcases lift_diff_central hce (hg₁.trans hg₂.symm) with ⟨a, rfl⟩
  rcases lift_diff_central hce (ht₁.trans ht₂.symm) with ⟨b, rfl⟩
  have hcent := hce.2.2.2
  have hinv : ∀ (c : A) (x : E), (ι c * x)⁻¹ = x⁻¹ * ι c⁻¹ := by
    intro c x
    rw [mul_inv_rev, map_inv]
  rw [hinv a eg₂, hinv b et₂]
  have h1 : ι a * eg₂ * (ι b * et₂) = ι a * ι b * (eg₂ * et₂) := by
    calc
      ι a * eg₂ * (ι b * et₂) = ι a * (eg₂ * ι b) * et₂ := by simp only [mul_assoc]
      _ = ι a * (ι b * eg₂) * et₂ := by rw [← hcent b eg₂]
      _ = ι a * ι b * (eg₂ * et₂) := by simp only [mul_assoc]
  have h2 : eg₂⁻¹ * ι a⁻¹ * (et₂⁻¹ * ι b⁻¹) = ι a⁻¹ * ι b⁻¹ * (eg₂⁻¹ * et₂⁻¹) := by
    calc
      eg₂⁻¹ * ι a⁻¹ * (et₂⁻¹ * ι b⁻¹) = (eg₂⁻¹ * ι a⁻¹) * et₂⁻¹ * ι b⁻¹ := by
        simp only [mul_assoc]
      _ = (ι a⁻¹ * eg₂⁻¹) * et₂⁻¹ * ι b⁻¹ := by rw [← hcent a⁻¹ eg₂⁻¹]
      _ = ι a⁻¹ * ((eg₂⁻¹ * et₂⁻¹) * ι b⁻¹) := by simp only [mul_assoc]
      _ = ι a⁻¹ * (ι b⁻¹ * (eg₂⁻¹ * et₂⁻¹)) := by rw [← hcent b⁻¹ (eg₂⁻¹ * et₂⁻¹)]
      _ = ι a⁻¹ * ι b⁻¹ * (eg₂⁻¹ * et₂⁻¹) := by simp only [mul_assoc]
  calc
    ι a * eg₂ * (ι b * et₂) * (eg₂⁻¹ * ι a⁻¹) * (et₂⁻¹ * ι b⁻¹)
        = (ι a * eg₂ * (ι b * et₂)) * (eg₂⁻¹ * ι a⁻¹ * (et₂⁻¹ * ι b⁻¹)) := by
          simp only [mul_assoc]
    _ = (ι a * ι b * (eg₂ * et₂)) * (ι a⁻¹ * ι b⁻¹ * (eg₂⁻¹ * et₂⁻¹)) := by
          rw [h1, h2]
    _ = ι a * ι b * ((eg₂ * et₂) * ι a⁻¹) * ι b⁻¹ * (eg₂⁻¹ * et₂⁻¹) := by
          simp only [mul_assoc]
    _ = ι a * ι b * (ι a⁻¹ * (eg₂ * et₂)) * ι b⁻¹ * (eg₂⁻¹ * et₂⁻¹) := by
          rw [← hcent a⁻¹ (eg₂ * et₂)]
    _ = ι a * (ι b * ι a⁻¹) * ((eg₂ * et₂) * ι b⁻¹) * (eg₂⁻¹ * et₂⁻¹) := by
          simp only [mul_assoc]
    _ = ι a * (ι b * ι a⁻¹) * (ι b⁻¹ * (eg₂ * et₂)) * (eg₂⁻¹ * et₂⁻¹) := by
          rw [← hcent b⁻¹ (eg₂ * et₂)]
    _ = (ι a * ι b * ι a⁻¹ * ι b⁻¹) * (eg₂ * et₂ * eg₂⁻¹ * et₂⁻¹) := by
          simp only [mul_assoc]
    _ = 1 * (eg₂ * et₂ * eg₂⁻¹ * et₂⁻¹) := by
          have htriv : ι a * ι b * ι a⁻¹ * ι b⁻¹ = 1 := by
            rw [← map_mul, ← map_mul, ← map_mul]
            have hA : a * b * a⁻¹ * b⁻¹ = 1 := by
              rw [mul_comm a b, mul_assoc b a a⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
            rw [hA, map_one]
          rw [htriv]
    _ = eg₂ * et₂ * eg₂⁻¹ * et₂⁻¹ := one_mul _

private lemma no_splitting_of_noncomm {A E G : Type*} [CommGroup A] [Group E] [Group G]
    {ι : A →* E} {π : E →* G} (hce : IsCentralExt ι π)
    {g t : G} (hgt : g * t = t * g) {eg et : E}
    (hg : π eg = g) (ht : π et = t) (hne : eg * et ≠ et * eg) :
    ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x := by
  rintro ⟨s, hs⟩
  have hcomm := comm_indep hce hg (hs g) ht (hs t)
  have hscomm : s g * s t * (s g)⁻¹ * (s t)⁻¹ = 1 := by
    have hst : s g * s t = s t * s g := by
      rw [← map_mul, hgt, map_mul]
    rw [hst, mul_assoc (s t) (s g) (s g)⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
  rw [hscomm] at hcomm
  apply hne
  have h1 : eg * et * eg⁻¹ = et := by
    have := congrArg (fun x => x * et) hcomm
    simpa [mul_assoc] using this
  have h2 := congrArg (fun x => x * eg) h1
  simpa [mul_assoc] using h2

private lemma fiber_char_obstruction {A E G X : Type*} [CommGroup A] [Group E] [Group G]
    {ι : A →* E} {π : E →* G}
    {gAct : G → X → X} {eAct : E → X × A → X × A}
    (hce : IsCentralExt ι π) (hlb : IsLineBundleAction ι π gAct eAct)
    {x₀ : X} {g t : G} {et : E} {χ₀ χ₁ : A}
    (hgt : g * t = t * g) (hfix : gAct t x₀ = x₀) (het : π et = t)
    (hχ₀ : (eAct et (x₀, 1)).2 = χ₀) (hχ₁ : (eAct et (gAct g x₀, 1)).2 = χ₁)
    (hχne : χ₀ ≠ χ₁) :
    (∀ eg et' : E, π eg = g → π et' = t →
      eg * et' * eg⁻¹ * et'⁻¹ = ι (χ₀ * χ₁⁻¹)) ∧
    ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x := by
  have hcomm_eq : ∀ eg : E, π eg = g → eg * et * eg⁻¹ * et⁻¹ = ι (χ₀ * χ₁⁻¹) := by
    intro eg heg
    have hker : π (eg * et * eg⁻¹ * et⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, heg, het, hgt,
        mul_assoc t g g⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
    rcases (hce.2.2.1 _).mp hker with ⟨z, hz⟩
    have heq_mul : eg * et = ι z * (et * eg) := by
      calc
        eg * et = (eg * et * eg⁻¹ * et⁻¹) * (et * eg) := by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
        _ = ι z * (et * eg) := by rw [hz]
    let u : A := (eAct eg (x₀, 1)).2
    have h_et_x0 : eAct et (x₀, 1) = (x₀, χ₀) := by
      apply Prod.ext
      · rw [hlb.2.2.2.2.1 et x₀ 1, het, hfix]
      · exact hχ₀
    have h_eg_x0 : eAct eg (x₀, 1) = (gAct g x₀, u) := by
      apply Prod.ext
      · rw [hlb.2.2.2.2.1 eg x₀ 1, heg]
      · rfl
    have hlhs : (eAct (eg * et) (x₀, 1)).2 = u * χ₀ := by
      rw [hlb.2.2.2.1 eg et (x₀, 1), h_et_x0]
      have h1 := hlb.2.2.2.2.2.1 eg x₀ 1 χ₀
      simpa [u] using h1
    have hrhs : (eAct (ι z * (et * eg)) (x₀, 1)).2 = z * (χ₁ * u) := by
      rw [hlb.2.2.2.1 (ι z) (et * eg) (x₀, 1)]
      have hbase : eAct (et * eg) (x₀, 1) = ((eAct (et * eg) (x₀, 1)).1, (eAct (et * eg) (x₀, 1)).2) :=
        (Prod.eta _).symm
      rw [hbase, hlb.2.2.2.2.2.2 z]
      dsimp only
      congr 1
      rw [hlb.2.2.2.1 et eg (x₀, 1), h_eg_x0]
      have h1 := hlb.2.2.2.2.2.1 et (gAct g x₀) 1 u
      simpa [hχ₁] using h1
    have hEq2 : u * χ₀ = z * (χ₁ * u) := by
      have := congrArg (fun e => (eAct e (x₀, 1)).2) heq_mul
      rw [hlhs, hrhs] at this
      exact this
    have hz_eq : z = χ₀ * χ₁⁻¹ := by
      have h1 : u * χ₀ = u * (z * χ₁) := by
        rw [hEq2]
        rw [mul_comm χ₁ u, ← mul_assoc, mul_comm z u, mul_assoc]
      have h2 : χ₀ = z * χ₁ := mul_left_cancel h1
      rw [h2, mul_inv_cancel_right]
    rw [← hz, hz_eq]
  refine ⟨?_, ?_⟩
  · intro eg et' heg het'
    rw [comm_indep hce heg heg het' het]
    exact hcomm_eq eg heg
  · rcases hce.2.1 g with ⟨eg, heg⟩
    have hcomm := hcomm_eq eg heg
    have hne : eg * et ≠ et * eg := by
      intro hEq
      have h1 : eg * et * eg⁻¹ * et⁻¹ = 1 := by
        rw [hEq, mul_assoc et eg eg⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
      rw [h1] at hcomm
      have hz1 : χ₀ * χ₁⁻¹ = 1 := hce.1 (by rw [← hcomm, map_one])
      apply hχne
      have := congrArg (fun a => a * χ₁) hz1
      simpa [mul_assoc] using this
    exact no_splitting_of_noncomm hce hgt heg het hne

/-- Base group `ℤ × A` representing the loop cocharacter `g_loop` and constant torus `A`. -/
private abbrev LoopBase (A : Type*) : Type _ := ℤ × A

/-- Central extension `ℤ × A × A` acting on the determinant line bundle `ℤ × A`. -/
private abbrev LoopExt (A : Type*) : Type _ := ℤ × A × A

universe u in
private lemma sl2_orbit_realization {A : Type u} [CommGroup A] (c : A) (hc : c * c ≠ 1) :
    ∃ (G E : Type u) (_ : Group G) (_ : Group E)
      (ι : A →* E) (π : E →* G)
      (gAct : G → ℤ → ℤ) (eAct : E → ℤ × A → ℤ × A)
      (g_loop t_const : G),
      IsCentralExt ι π ∧
      IsLineBundleAction ι π gAct eAct ∧
      g_loop * t_const = t_const * g_loop ∧
      (∀ n : ℤ, gAct g_loop n = n + 1) ∧
      (∀ n : ℤ, gAct t_const n = n) ∧
      (∃ et : E, π et = t_const ∧ ∀ n : ℤ, (eAct et (n, 1)).2 = c ^ (-2 * n)) ∧
      ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x := by
  let gBase : Group (LoopBase A) :=
    { mul := fun p q => (p.1 + q.1, p.2 * q.2)
      one := (0, 1)
      inv := fun p => (-p.1, p.2⁻¹)
      mul_assoc := fun p q r => by
        apply Prod.ext
        · exact Int.add_assoc p.1 q.1 r.1
        · exact mul_assoc p.2 q.2 r.2
      one_mul := fun p => by
        apply Prod.ext
        · exact Int.zero_add p.1
        · exact one_mul p.2
      mul_one := fun p => by
        apply Prod.ext
        · exact Int.add_zero p.1
        · exact mul_one p.2
      inv_mul_cancel := fun p => by
        apply Prod.ext
        · exact Int.add_left_neg p.1
        · exact inv_mul_cancel p.2 }
  let gExt : Group (LoopExt A) :=
    { mul := fun p q => (p.1 + q.1, p.2.1 * q.2.1, p.2.2 * q.2.2 * p.2.1 ^ (-2 * q.1))
      one := (0, 1, 1)
      inv := fun p => (-p.1, p.2.1⁻¹, p.2.2⁻¹ * p.2.1 ^ (-2 * p.1))
      mul_assoc := fun p q r => by
        apply Prod.ext
        · exact Int.add_assoc p.1 q.1 r.1
        · apply Prod.ext
          · exact mul_assoc p.2.1 q.2.1 r.2.1
          · change (p.2.2 * q.2.2 * p.2.1 ^ (-2 * q.1)) * r.2.2 * (p.2.1 * q.2.1) ^ (-2 * r.1) =
              p.2.2 * (q.2.2 * r.2.2 * q.2.1 ^ (-2 * r.1)) * p.2.1 ^ (-2 * (q.1 + r.1))
            have hpow : (p.2.1 * q.2.1) ^ (-2 * r.1) = p.2.1 ^ (-2 * r.1) * q.2.1 ^ (-2 * r.1) :=
              mul_zpow p.2.1 q.2.1 (-2 * r.1)
            have hadd : -2 * (q.1 + r.1) = -2 * q.1 + -2 * r.1 := Int.mul_add (-2) q.1 r.1
            rw [hpow, hadd, zpow_add]
            ac_rfl
      one_mul := fun p => by
        apply Prod.ext
        · exact Int.zero_add p.1
        · apply Prod.ext
          · exact one_mul p.2.1
          · change 1 * p.2.2 * (1 : A) ^ (-2 * p.1) = p.2.2
            rw [one_mul, one_zpow, mul_one]
      mul_one := fun p => by
        apply Prod.ext
        · exact Int.add_zero p.1
        · apply Prod.ext
          · exact mul_one p.2.1
          · change p.2.2 * 1 * p.2.1 ^ ((-2 : ℤ) * 0) = p.2.2
            rw [Int.mul_zero, zpow_zero, mul_one, mul_one]
      inv_mul_cancel := fun p => by
        apply Prod.ext
        · exact Int.add_left_neg p.1
        · apply Prod.ext
          · exact inv_mul_cancel p.2.1
          · change (p.2.2⁻¹ * p.2.1 ^ (-2 * p.1)) * p.2.2 * (p.2.1⁻¹) ^ (-2 * p.1) = 1
            rw [inv_zpow, ← zpow_neg]
            have hneg : -(-2 * p.1) = 2 * p.1 := by
              have : -(-2 * p.1) = -(-2) * p.1 := (Int.neg_mul (-2) p.1).symm
              rw [this]
              rfl
            rw [mul_comm (p.2.2⁻¹ * p.2.1 ^ (-2 * p.1)) p.2.2,
              ← mul_assoc p.2.2, mul_inv_cancel, one_mul,
              ← zpow_add, hneg]
            have h0 : -2 * p.1 + 2 * p.1 = 0 := by
              rw [← Int.add_mul]
              exact Int.zero_mul p.1
            rw [h0, zpow_zero] }
  let ι : A →* LoopExt A :=
    { toFun := fun a => (0, 1, a)
      map_one' := rfl
      map_mul' := fun a₁ a₂ => by
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · exact (one_mul (1 : A)).symm
          · have h0 : (-2 : ℤ) * 0 = 0 := Int.mul_zero (-2)
            change a₁ * a₂ = a₁ * a₂ * (1 : A) ^ ((-2 : ℤ) * 0)
            rw [h0, zpow_zero, mul_one] }
  let π : LoopExt A →* LoopBase A :=
    { toFun := fun p => (p.1, p.2.1)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let gAct : LoopBase A → ℤ → ℤ := fun g n => g.1 + n
  let eAct : LoopExt A → ℤ × A → ℤ × A :=
    fun e p => (e.1 + p.1, e.2.2 * e.2.1 ^ (-2 * p.1) * p.2)
  let g_loop : LoopBase A := (1, 1)
  let t_const : LoopBase A := (0, c)
  have hce : IsCentralExt ι π := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a₁ a₂ h
      exact congrArg (fun p : LoopExt A => p.2.2) h
    · intro g
      exact ⟨(g.1, g.2, 1), rfl⟩
    · intro e
      constructor
      · intro h
        have h1 : e.1 = 0 := congrArg Prod.fst h
        have h2 : e.2.1 = 1 := congrArg Prod.snd h
        refine ⟨e.2.2, ?_⟩
        apply Prod.ext
        · exact h1.symm
        · apply Prod.ext
          · exact h2.symm
          · rfl
      · rintro ⟨a, rfl⟩
        rfl
    · intro a e
      apply Prod.ext
      · change 0 + e.1 = e.1 + 0
        rw [Int.zero_add, Int.add_zero]
      · apply Prod.ext
        · change 1 * e.2.1 = e.2.1 * 1
          rw [one_mul, mul_one]
        · change a * e.2.2 * (1 : A) ^ (-2 * e.1) = e.2.2 * a * e.2.1 ^ ((-2 : ℤ) * 0)
          rw [one_zpow, mul_one, Int.mul_zero, zpow_zero, mul_one, mul_comm]
  have hlb : IsLineBundleAction ι π gAct eAct := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      exact Int.zero_add n
    · intro g₁ g₂ n
      exact Int.add_assoc g₁.1 g₂.1 n
    · intro p
      apply Prod.ext
      · exact Int.zero_add p.1
      · change 1 * (1 : A) ^ (-2 * p.1) * p.2 = p.2
        rw [one_zpow, one_mul, one_mul]
    · intro e₁ e₂ p
      apply Prod.ext
      · exact Int.add_assoc e₁.1 e₂.1 p.1
      · change (e₁.2.2 * e₂.2.2 * e₁.2.1 ^ (-2 * e₂.1)) *
            (e₁.2.1 * e₂.2.1) ^ (-2 * p.1) * p.2 =
          e₁.2.2 * e₁.2.1 ^ (-2 * (e₂.1 + p.1)) * (e₂.2.2 * e₂.2.1 ^ (-2 * p.1) * p.2)
        have hadd : -2 * (e₂.1 + p.1) = -2 * e₂.1 + -2 * p.1 := Int.mul_add (-2) e₂.1 p.1
        rw [mul_zpow, hadd, zpow_add]
        simp only [mul_assoc]
        congr 1
        rw [← mul_assoc e₂.2.2, mul_comm e₂.2.2 (e₁.2.1 ^ (-2 * e₂.1)), mul_assoc]
        congr 1
        rw [← mul_assoc e₂.2.2, mul_comm e₂.2.2 (e₁.2.1 ^ (-2 * p.1)), mul_assoc]
    · intro _ _ _
      rfl
    · intro e n a₁ a₂
      exact (mul_assoc _ a₁ a₂).symm
    · intro a n v
      apply Prod.ext
      · exact Int.zero_add n
      · change a * (1 : A) ^ (-2 * n) * v = a * v
        rw [one_zpow, mul_one]
  have hcomm_gt : g_loop * t_const = t_const * g_loop := by
    apply Prod.ext
    · change (1 : ℤ) + 0 = 0 + 1
      rw [Int.add_zero, Int.zero_add]
    · change (1 : A) * c = c * 1
      rw [one_mul, mul_one]
  have hg_shift : ∀ n : ℤ, gAct g_loop n = n + 1 := by
    intro n
    exact Int.add_comm 1 n
  have ht_fix : ∀ n : ℤ, gAct t_const n = n := by
    intro n
    exact Int.zero_add n
  let et : LoopExt A := (0, c, 1)
  have het_pi : π et = t_const := rfl
  have het_char : ∀ n : ℤ, (eAct et (n, 1)).2 = c ^ (-2 * n) := by
    intro n
    change 1 * c ^ (-2 * n) * 1 = c ^ (-2 * n)
    rw [one_mul, mul_one]
  have hχne : (1 : A) ≠ c ^ ((-2 : ℤ) * 1) := by
    intro hEq
    apply hc
    have h1 : (c * c)⁻¹ = 1 := by
      have h2 : c ^ ((-2 : ℤ) * 1) = (c * c)⁻¹ := by
        have hmul : (-2 : ℤ) * 1 = -((2 : ℕ) : ℤ) := rfl
        rw [hmul, zpow_neg, zpow_natCast, pow_two]
      rw [← h2, ← hEq]
    exact inv_eq_one.mp h1
  have hnosplit : ¬ ∃ s : LoopBase A →* LoopExt A, ∀ x : LoopBase A, π (s x) = x := by
    have h0 : (eAct et (0, 1)).2 = (1 : A) := by
      rw [het_char 0, Int.mul_zero, zpow_zero]
    have h1 : (eAct et (gAct g_loop 0, 1)).2 = c ^ ((-2 : ℤ) * 1) := by
      rw [hg_shift 0, Int.zero_add, het_char 1]
    exact (fiber_char_obstruction hce hlb hcomm_gt (ht_fix 0) het_pi h0 h1 hχne).2
  exact ⟨LoopBase A, LoopExt A, gBase, gExt,
    ι, π, gAct, eAct, g_loop, t_const,
    hce, hlb, hcomm_gt, hg_shift, ht_fix, ⟨et, het_pi, het_char⟩, hnosplit⟩

end OMA.S_mo_221519.Proof

theorem OMA.solution : type_of% @OMA.S_mo_221519.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ E _ G _ ι π hce g t hgt
    refine ⟨?_, ?_⟩
    · intro eg₁ eg₂ et₁ et₂ hg₁ hg₂ ht₁ ht₂
      exact OMA.S_mo_221519.Proof.comm_indep hce hg₁ hg₂ ht₁ ht₂
    · intro eg et hg ht hne
      exact OMA.S_mo_221519.Proof.no_splitting_of_noncomm hce hgt hg ht hne
  · intro A _ E _ G _ X ι π gAct eAct hce hlb x₀ g t et χ₀ χ₁ hgt hfix het hχ₀ hχ₁ hχne
    exact OMA.S_mo_221519.Proof.fiber_char_obstruction hce hlb hgt hfix het hχ₀ hχ₁ hχne
  · intro A _ c hc
    exact OMA.S_mo_221519.Proof.sl2_orbit_realization c hc
