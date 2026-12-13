import OMAStatements.S_mo_446921

open OMA.S_mo_446921

namespace OMA.P_mo_446921

/-! ### Part 1: Isotypic Čech cochain preservation and `δ^{p+1} ∘ δ^p = 0` -/

private theorem mem_isotypicSections {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {d r : Nat} (u : Fin r → Fin d → Int)
    (F : Fin r → Int → Submodule R V) (S : Finset (Fin r)) (χ : Fin d → Int) (x : V) :
    x ∈ isotypicSections u F S χ ↔ ∀ ρ ∈ S, x ∈ F ρ (latticePair χ (u ρ)) := by
  unfold isotypicSections
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.inf_cons, Submodule.mem_inf, ih]
    constructor
    · rintro ⟨h1, h2⟩ ρ hρ
      rcases Finset.mem_cons.mp hρ with rfl | hρs
      · exact h1
      · exact h2 ρ hρs
    · intro h
      exact ⟨h a (Finset.mem_cons_self a s), fun ρ hρ => h ρ (Finset.mem_cons_of_mem hρ)⟩

private theorem cechDiff_mem {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {d r m p : Nat} (u : Fin r → Fin d → Int) (cones : Fin m → Finset (Fin r))
    (F : Fin r → Int → Submodule R V) (χ : Fin d → Int)
    (c : (Fin (p + 1) → Fin m) → V) (hc : IsCechCochain u cones F χ c) :
    IsCechCochain u cones F χ (cechDiff p c) := by
  intro f
  unfold cechDiff
  refine Submodule.sum_mem _ fun q _ => zsmul_mem ?_ _
  rw [mem_isotypicSections]
  intro ρ hρ
  have hρ' : ρ ∈ coneInter cones (fun t => f (q.succAbove t)) := by
    simp only [coneInter, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    intro t
    exact hρ (q.succAbove t)
  exact (mem_isotypicSections u F _ χ _).mp (hc (fun t => f (q.succAbove t))) ρ hρ'

private theorem succAbove_comm_val {p : Nat} (q : Fin (p + 3)) (r : Fin (p + 2))
    (hqr : q.1 ≤ r.1) (t : Fin (p + 1)) :
    q.succAbove (r.succAbove t) =
      r.succ.succAbove ((⟨q.1, by omega⟩ : Fin (p + 2)).succAbove t) := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

private theorem cechDiff_sq {V : Type*} [AddCommGroup V] {m : Nat} (p : Nat)
    (c : (Fin (p + 1) → Fin m) → V) :
    cechDiff (p + 1) (cechDiff p c) = 0 := by
  funext f
  change cechDiff (p + 1) (cechDiff p c) f = 0
  unfold cechDiff
  have hexp :
      (∑ q : Fin (p + 3), ((-1 : Int) ^ q.1) •
        ∑ r : Fin (p + 2), ((-1 : Int) ^ r.1) •
          c (fun t => f (q.succAbove (r.succAbove t)))) =
      ∑ x : Fin (p + 3) × Fin (p + 2),
        ((-1 : Int) ^ (x.1.1 + x.2.1)) •
          c (fun t => f (x.1.succAbove (x.2.succAbove t))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, ← pow_add]
  rw [hexp]
  let term : Fin (p + 3) × Fin (p + 2) → V := fun x =>
    ((-1 : Int) ^ (x.1.1 + x.2.1)) • c (fun t => f (x.1.succAbove (x.2.succAbove t)))
  change ∑ x : Fin (p + 3) × Fin (p + 2), term x = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Fin (p + 3) × Fin (p + 2) => x.1.1 ≤ x.2.1)]
  have hbij :
      (∑ x ∈ Finset.univ.filter (fun x : Fin (p + 3) × Fin (p + 2) => ¬ x.1.1 ≤ x.2.1), term x) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin (p + 3) × Fin (p + 2) => x.1.1 ≤ x.2.1),
        -term x := by
    refine Finset.sum_bij
      (fun x hx => (x.2.castSucc, ⟨x.1.1 - 1, by
        have hlt : x.2.1 < x.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
        omega⟩))
      ?_ ?_ ?_ ?_
    · intro x hx
      have hlt : x.2.1 < x.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have hlt₁ : x₁.2.1 < x₁.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hx₁).2
      have hlt₂ : x₂.2.1 < x₂.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hx₂).2
      have h1 : x₁.2.1 = x₂.2.1 := congrArg (fun y => y.1.1) heq
      have h2 : x₁.1.1 - 1 = x₂.1.1 - 1 := congrArg (fun y => y.2.1) heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h1)
    · intro y hy
      have hle : y.1.1 ≤ y.2.1 := (Finset.mem_filter.mp hy).2
      refine ⟨(y.2.succ, ⟨y.1.1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
        omega
      · exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp))
    · intro x hx
      have hlt : x.2.1 < x.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
      let q : Fin (p + 3) := x.2.castSucc
      let r : Fin (p + 2) := ⟨x.1.1 - 1, by omega⟩
      have hqr : q.1 ≤ r.1 := by simp [q, r]; omega
      have hxr : r.succ = x.1 := Fin.ext (by simp [r]; omega)
      have hxq : (⟨q.1, by omega⟩ : Fin (p + 2)) = x.2 := Fin.ext rfl
      have harg : (fun t => f (x.1.succAbove (x.2.succAbove t))) =
          (fun t => f (q.succAbove (r.succAbove t))) := by
        funext t
        rw [succAbove_comm_val q r hqr t, hxr, hxq]
      change term x = -term (q, r)
      simp only [term]
      rw [harg]
      have hpow : x.1.1 + x.2.1 = (q.1 + r.1) + 1 := by simp [q, r]; omega
      rw [hpow, pow_succ, mul_neg_one, neg_smul]
  rw [hbij, ← Finset.sum_add_distrib]
  simp

/-! ### Part 2: Exact `H^0` bounding polytope -/

private theorem h0_vanish_outside_polytope
    (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (d r m : Nat) (u : Fin r → Fin d → Int) (cones : Fin m → Finset (Fin r))
    (F : Fin r → Int → Submodule R V) (b : Fin r → Int)
    (hcov : ∀ ρ : Fin r, ∃ j : Fin m, ρ ∈ cones j)
    (hb : ∀ (ρ : Fin r) (j : Int), b ρ < j → F ρ j = ⊥)
    (χ : Fin d → Int) (hex : ∃ ρ : Fin r, b ρ < latticePair χ (u ρ))
    (c : (Fin 1 → Fin m) → V)
    (hc : IsCechCochain u cones F χ c) (hdiff : cechDiff 0 c = 0) : c = 0 := by
  rcases hex with ⟨ρ₀, hρ₀⟩
  rcases hcov ρ₀ with ⟨j₀, hj₀⟩
  have hc0 : c (fun _ => j₀) = 0 := by
    have hmem := (mem_isotypicSections u F _ χ _).mp (hc (fun _ => j₀)) ρ₀
    have hρin : ρ₀ ∈ coneInter cones (fun _ : Fin 1 => j₀) := by
      simp only [coneInter, Finset.mem_filter, Finset.mem_univ, true_and]
      intro _
      exact hj₀
    have hbot := hmem hρin
    rw [hb ρ₀ _ hρ₀] at hbot
    exact (Submodule.mem_bot R).mp hbot
  funext f
  have hstep : cechDiff 0 c (fun t : Fin 2 => if t.1 = 0 then j₀ else f 0) = 0 := by
    rw [hdiff]; rfl
  unfold cechDiff at hstep
  rw [Fin.sum_univ_two] at hstep
  have h1 : (fun t : Fin 1 => if ((0 : Fin 2).succAbove t).1 = 0 then j₀ else f 0) = f := by
    funext t
    have ht : t = 0 := Fin.eq_zero t
    subst ht
    simp [Fin.succAbove]
  have h2 : (fun t : Fin 1 => if ((1 : Fin 2).succAbove t).1 = 0 then j₀ else f 0) =
      (fun _ => j₀) := by
    funext t
    have ht : t = 0 := Fin.eq_zero t
    subst ht
    simp [Fin.succAbove]
  simp only [h1, h2, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    hc0, neg_zero, add_zero] at hstep
  exact hstep

/-! ### Part 3: Contracting homotopy for `H^{p+1}` -/

private theorem cons_succAbove_succ {m p : Nat} (j₀ : Fin m) (f : Fin (p + 2) → Fin m)
    (r : Fin (p + 2)) (t : Fin (p + 2)) :
    (Fin.cons (α := fun _ => Fin m) j₀ f) (r.succ.succAbove t) =
      (Fin.cons (α := fun _ => Fin m) j₀ (fun s : Fin (p + 1) => f (r.succAbove s))) t := by
  refine Fin.cases ?_ ?_ t
  · have hz : r.succ.succAbove (0 : Fin (p + 2)) = 0 := by
      apply Fin.ext
      simp [Fin.succAbove]
    rw [hz]
    simp
  · intro s
    have hs : r.succ.succAbove s.succ = (r.succAbove s).succ := by
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
    rw [hs]
    simp

private theorem higher_cohomology_vanish
    (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (d r m : Nat) (u : Fin r → Fin d → Int) (cones : Fin m → Finset (Fin r))
    (F : Fin r → Int → Submodule R V) (a : Fin r → Int)
    (ha : ∀ (ρ : Fin r) (j : Int), j ≤ a ρ → F ρ j = ⊤)
    (χ : Fin d → Int) (j₀ : Fin m)
    (hj₀ : ∀ ρ : Fin r, ρ ∉ cones j₀ → latticePair χ (u ρ) ≤ a ρ)
    (p : Nat) (c : (Fin (p + 2) → Fin m) → V)
    (hc : IsCechCochain u cones F χ c) (hdiff : cechDiff (p + 1) c = 0) :
    ∃ b : (Fin (p + 1) → Fin m) → V,
      IsCechCochain u cones F χ b ∧ cechDiff p b = c := by
  let b : (Fin (p + 1) → Fin m) → V := fun f => c (Fin.cons j₀ f)
  refine ⟨b, ?_, ?_⟩
  · intro f
    rw [mem_isotypicSections]
    intro ρ hρ
    by_cases hmem : ρ ∈ cones j₀
    · have hρ' : ρ ∈ coneInter cones (Fin.cons j₀ f) := by
        simp only [coneInter, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        intro q
        refine Fin.cases ?_ ?_ q
        · exact hmem
        · intro s
          exact hρ s
      exact (mem_isotypicSections u F _ χ _).mp (hc (Fin.cons j₀ f)) ρ hρ'
    · rw [ha ρ _ (hj₀ ρ hmem)]
      trivial
  · funext f
    have hstep : cechDiff (p + 1) c (Fin.cons j₀ f) = 0 := by
      rw [hdiff]; rfl
    unfold cechDiff at hstep ⊢
    rw [Fin.sum_univ_succ] at hstep
    have h0 : (fun t : Fin (p + 2) => Fin.cons (α := fun _ => Fin m) j₀ f ((0 : Fin (p + 3)).succAbove t)) = f := by
      funext t
      simp
    have htail :
        (∑ r : Fin (p + 2), ((-1 : Int) ^ r.succ.1) •
          c (fun t => Fin.cons (α := fun _ => Fin m) j₀ f (r.succ.succAbove t))) =
        -(∑ r : Fin (p + 2), ((-1 : Int) ^ r.1) • b (fun s => f (r.succAbove s))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have harg : (fun t => Fin.cons (α := fun _ => Fin m) j₀ f (r.succ.succAbove t)) =
          Fin.cons j₀ (fun s => f (r.succAbove s)) := by
        funext t
        exact cons_succAbove_succ j₀ f r t
      rw [harg, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    rw [h0, Fin.val_zero, pow_zero, one_zsmul, htail] at hstep
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hstep)).symm

/-! ### Part 4: Finite bounding box on complete fans -/

private theorem weighted_pair_sum_zero {d r : Nat}
    (u : Fin r → Fin d → Int) (w : Fin r → Int)
    (hrel : ∀ t : Fin d, ∑ ρ : Fin r, w ρ * u ρ t = 0)
    (χ : Fin d → Int) :
    ∑ ρ : Fin r, w ρ * latticePair χ (u ρ) = 0 := by
  simp only [latticePair, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  have h1 : (∑ ρ : Fin r, w ρ * (χ t * u ρ t)) =
      χ t * ∑ ρ : Fin r, w ρ * u ρ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← mul_assoc, mul_comm (w ρ) (χ t), mul_assoc]
  rw [h1, hrel t, mul_zero]

private theorem complete_fan_bounding_box
    (d r : Nat) (hr : 2 ≤ r) (u : Fin r → Fin d → Int) (w a b : Fin r → Int)
    (hw : ∀ ρ : Fin r, 0 < w ρ)
    (hrel : ∀ t : Fin d, ∑ ρ : Fin r, w ρ * u ρ t = 0) :
    (∀ χ : Fin d → Int,
      (∀ ρ : Fin r, latticePair χ (u ρ) ≤ b ρ) →
      ∀ ρ₀ : Fin r,
        -(∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * b ρ) ≤ w ρ₀ * latticePair χ (u ρ₀)) ∧
    (∀ χ : Fin d → Int,
      (∀ ρ : Fin r, a ρ < latticePair χ (u ρ)) →
      ∀ ρ₀ : Fin r,
        w ρ₀ * latticePair χ (u ρ₀) < -(∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * a ρ)) := by
  constructor
  · intro χ hle ρ₀
    have hsum : w ρ₀ * latticePair χ (u ρ₀) +
        ∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * latticePair χ (u ρ) = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun ρ => w ρ * latticePair χ (u ρ))
            (Finset.mem_univ ρ₀)]
      exact weighted_pair_sum_zero u w hrel χ
    have hbound :
        ∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * latticePair χ (u ρ) ≤
          ∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * b ρ := by
      refine Finset.sum_le_sum fun ρ _ => ?_
      exact Int.mul_le_mul_of_nonneg_left (hle ρ) (Int.le_of_lt (hw ρ))
    omega
  · intro χ hlt ρ₀
    have hsum : w ρ₀ * latticePair χ (u ρ₀) +
        ∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * latticePair χ (u ρ) = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun ρ => w ρ * latticePair χ (u ρ))
            (Finset.mem_univ ρ₀)]
      exact weighted_pair_sum_zero u w hrel χ
    have hne : (Finset.univ.erase ρ₀).Nonempty := by
      by_cases h0 : ρ₀.1 = 0
      · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        intro heq
        have : (1 : Nat) = 0 := by rw [← h0]; exact congrArg Fin.val heq
        omega
      · refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        intro heq
        exact h0 (congrArg Fin.val heq).symm
    have hbound :
        ∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * a ρ <
          ∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * latticePair χ (u ρ) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun ρ _ => ?_
      exact Int.mul_lt_mul_of_pos_left (hlt ρ) (hw ρ)
    omega

/-! ### Part 5: Non-locally-free Klyachko reflexive sheaf witness on `ℙ³` -/

private theorem p3_latticePair_0 (χ : Fin 3 → Int) :
    latticePair χ (p3Rays 0) = χ 0 := by
  rw [latticePair, Fin.sum_univ_three]
  change χ 0 * 1 + χ 1 * 0 + χ 2 * 0 = χ 0
  omega

private theorem p3_latticePair_1 (χ : Fin 3 → Int) :
    latticePair χ (p3Rays 1) = χ 1 := by
  rw [latticePair, Fin.sum_univ_three]
  change χ 0 * 0 + χ 1 * 1 + χ 2 * 0 = χ 1
  omega

private theorem p3_latticePair_2 (χ : Fin 3 → Int) :
    latticePair χ (p3Rays 2) = χ 2 := by
  rw [latticePair, Fin.sum_univ_three]
  change χ 0 * 0 + χ 1 * 0 + χ 2 * 1 = χ 2
  omega

private theorem p3_latticePair_3 (χ : Fin 3 → Int) :
    latticePair χ (p3Rays 3) = -(χ 0 + χ 1 + χ 2) := by
  rw [latticePair, Fin.sum_univ_three]
  change χ 0 * (-1) + χ 1 * (-1) + χ 2 * (-1) = -(χ 0 + χ 1 + χ 2)
  omega

private theorem witness_not_locally_free (R : Type) [CommRing R] [Nontrivial R] :
    ¬ ∃ e₁ e₂ : Fin 2 → R, ∀ ρ ∈ p3Cones 3,
      witnessFiltration R ρ 0 = ⊥ ∨ witnessFiltration R ρ 0 = ⊤ ∨
      witnessFiltration R ρ 0 = lineSubmodule e₁ ∨
      witnessFiltration R ρ 0 = lineSubmodule e₂ := by
  let v₀ : Fin 2 → R := fun i => if i.1 = 0 then 1 else 0
  let v₁ : Fin 2 → R := fun i => if i.1 = 1 then 1 else 0
  let v₂ : Fin 2 → R := fun _ => 1
  have h0nebot : lineSubmodule v₀ ≠ ⊥ := by
    intro h
    have hv : v₀ ∈ (⊥ : Submodule R (Fin 2 → R)) := by
      rw [← h]; exact ⟨1, (one_smul R v₀).symm⟩
    have h0 : v₀ 0 = 0 := congrFun ((Submodule.mem_bot R).mp hv) 0
    simp [v₀] at h0
  have h1nebot : lineSubmodule v₁ ≠ ⊥ := by
    intro h
    have hv : v₁ ∈ (⊥ : Submodule R (Fin 2 → R)) := by
      rw [← h]; exact ⟨1, (one_smul R v₁).symm⟩
    have h1 : v₁ 1 = 0 := congrFun ((Submodule.mem_bot R).mp hv) 1
    simp [v₁] at h1
  have h2nebot : lineSubmodule v₂ ≠ ⊥ := by
    intro h
    have hv : v₂ ∈ (⊥ : Submodule R (Fin 2 → R)) := by
      rw [← h]; exact ⟨1, (one_smul R v₂).symm⟩
    have h0 : v₂ 0 = 0 := congrFun ((Submodule.mem_bot R).mp hv) 0
    simp [v₂] at h0
  have h0netop : lineSubmodule v₀ ≠ ⊤ := by
    intro h
    have hv : v₁ ∈ lineSubmodule v₀ := by rw [h]; trivial
    rcases hv with ⟨t, ht⟩
    have h1 := congrFun ht 1
    simp [v₀, v₁] at h1
  have h1netop : lineSubmodule v₁ ≠ ⊤ := by
    intro h
    have hv : v₀ ∈ lineSubmodule v₁ := by rw [h]; trivial
    rcases hv with ⟨t, ht⟩
    have h0 := congrFun ht 0
    simp [v₀, v₁] at h0
  have h2netop : lineSubmodule v₂ ≠ ⊤ := by
    intro h
    have hv : v₀ ∈ lineSubmodule v₂ := by rw [h]; trivial
    rcases hv with ⟨t, ht⟩
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp [v₀, v₂] at h0 h1
    exact one_ne_zero (h0.trans h1.symm)
  have h01 : lineSubmodule v₀ ≠ lineSubmodule v₁ := by
    intro h
    have hv : v₀ ∈ lineSubmodule v₁ := by
      rw [← h]; exact ⟨1, (one_smul R v₀).symm⟩
    rcases hv with ⟨t, ht⟩
    have h0 := congrFun ht 0
    simp [v₀, v₁] at h0
  have h02 : lineSubmodule v₀ ≠ lineSubmodule v₂ := by
    intro h
    have hv : v₀ ∈ lineSubmodule v₂ := by
      rw [← h]; exact ⟨1, (one_smul R v₀).symm⟩
    rcases hv with ⟨t, ht⟩
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp [v₀, v₂] at h0 h1
    exact one_ne_zero (h0.trans h1.symm)
  have h12 : lineSubmodule v₁ ≠ lineSubmodule v₂ := by
    intro h
    have hv : v₁ ∈ lineSubmodule v₂ := by
      rw [← h]; exact ⟨1, (one_smul R v₁).symm⟩
    rcases hv with ⟨t, ht⟩
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp [v₁, v₂] at h0 h1
    exact one_ne_zero (h1.trans h0.symm)
  rintro ⟨e₁, e₂, hcomp⟩
  have hc0 := hcomp 0 (by simp [p3Cones])
  have hc1 := hcomp 1 (by simp [p3Cones])
  have hc2 := hcomp 2 (by simp [p3Cones])
  have hw0 : witnessFiltration R 0 0 = lineSubmodule v₀ := by simp [witnessFiltration, v₀]
  have hw1 : witnessFiltration R 1 0 = lineSubmodule v₁ := by simp [witnessFiltration, v₁]
  have hw2 : witnessFiltration R 2 0 = lineSubmodule v₂ := by simp [witnessFiltration, v₂]
  rw [hw0] at hc0
  rw [hw1] at hc1
  rw [hw2] at hc2
  rcases hc0 with h | h | h0e | h0e
  · exact h0nebot h
  · exact h0netop h
  · rcases hc1 with h | h | h1e | h1e
    · exact h1nebot h
    · exact h1netop h
    · exact h01 (h0e.trans h1e.symm)
    · rcases hc2 with h | h | h2e | h2e
      · exact h2nebot h
      · exact h2netop h
      · exact h02 (h0e.trans h2e.symm)
      · exact h12 (h1e.trans h2e.symm)
  · rcases hc1 with h | h | h1e | h1e
    · exact h1nebot h
    · exact h1netop h
    · rcases hc2 with h | h | h2e | h2e
      · exact h2nebot h
      · exact h2netop h
      · exact h12 (h1e.trans h2e.symm)
      · exact h02 (h0e.trans h2e.symm)
    · exact h01 (h0e.trans h1e.symm)

private theorem witness_p3_cohomology (R : Type) [CommRing R] [Nontrivial R] :
    (¬ ∃ e₁ e₂ : Fin 2 → R, ∀ ρ ∈ p3Cones 3,
      witnessFiltration R ρ 0 = ⊥ ∨ witnessFiltration R ρ 0 = ⊤ ∨
      witnessFiltration R ρ 0 = lineSubmodule e₁ ∨
      witnessFiltration R ρ 0 = lineSubmodule e₂) ∧
    (∀ (χ : Fin 3 → Int) (c : (Fin 1 → Fin 4) → Fin 2 → R),
      IsCechCochain p3Rays p3Cones (witnessFiltration R) χ c →
      cechDiff 0 c = 0 → c = 0) ∧
    (∀ (χ : Fin 3 → Int), χ ≠ 0 →
      ∀ (p : Nat) (c : (Fin (p + 2) → Fin 4) → Fin 2 → R),
        IsCechCochain p3Rays p3Cones (witnessFiltration R) χ c →
        cechDiff (p + 1) c = 0 →
        ∃ b : (Fin (p + 1) → Fin 4) → Fin 2 → R,
          IsCechCochain p3Rays p3Cones (witnessFiltration R) χ b ∧
          cechDiff p b = c) := by
  refine ⟨witness_not_locally_free R, ?_, ?_⟩
  · intro χ c hc hdiff
    let b : Fin 4 → Int := fun ρ => if ρ.1 = 3 then -1 else 0
    have hcov : ∀ ρ : Fin 4, ∃ j : Fin 4, ρ ∈ p3Cones j := by
      intro ρ
      fin_cases ρ
      · exact ⟨1, by simp [p3Cones]⟩
      · exact ⟨0, by simp [p3Cones]⟩
      · exact ⟨0, by simp [p3Cones]⟩
      · exact ⟨0, by simp [p3Cones]⟩
    have hb : ∀ (ρ : Fin 4) (j : Int), b ρ < j → witnessFiltration R ρ j = ⊥ := by
      intro ρ j hj
      fin_cases ρ <;> simp only [b, witnessFiltration] at hj ⊢ <;> split_ifs <;> try rfl
      all_goals omega
    have hex : ∃ ρ : Fin 4, b ρ < latticePair χ (p3Rays ρ) := by
      by_cases h0 : 0 < χ 0
      · exact ⟨0, by rw [p3_latticePair_0]; simpa [b] using h0⟩
      · by_cases h1 : 0 < χ 1
        · exact ⟨1, by rw [p3_latticePair_1]; simpa [b] using h1⟩
        · by_cases h2 : 0 < χ 2
          · exact ⟨2, by rw [p3_latticePair_2]; simpa [b] using h2⟩
          · exact ⟨3, by rw [p3_latticePair_3]; simp [b]; omega⟩
    exact h0_vanish_outside_polytope R (Fin 2 → R) 3 4 4 p3Rays p3Cones
      (witnessFiltration R) b hcov hb χ hex c hc hdiff
  · intro χ hχ p c hc hdiff
    let a : Fin 4 → Int := fun _ => -1
    have ha : ∀ (ρ : Fin 4) (j : Int), j ≤ a ρ → witnessFiltration R ρ j = ⊤ := by
      intro ρ j hj
      fin_cases ρ <;> simp only [a, witnessFiltration] at hj ⊢ <;> rw [if_pos hj]
    have hj : ∃ j₀ : Fin 4, latticePair χ (p3Rays j₀) ≤ -1 := by
      by_cases h0 : χ 0 ≤ -1
      · exact ⟨0, by rw [p3_latticePair_0]; exact h0⟩
      · by_cases h1 : χ 1 ≤ -1
        · exact ⟨1, by rw [p3_latticePair_1]; exact h1⟩
        · by_cases h2 : χ 2 ≤ -1
          · exact ⟨2, by rw [p3_latticePair_2]; exact h2⟩
          · by_cases h3 : -(χ 0 + χ 1 + χ 2) ≤ -1
            · exact ⟨3, by rw [p3_latticePair_3]; exact h3⟩
            · exfalso
              apply hχ
              funext t
              fin_cases t <;> dsimp <;> omega
    rcases hj with ⟨j₀, hj₀⟩
    have hcone : ∀ ρ : Fin 4, ρ ∉ p3Cones j₀ → latticePair χ (p3Rays ρ) ≤ a ρ := by
      intro ρ hρ
      have heq : ρ = j₀ := by
        by_contra hne
        exact hρ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ ρ⟩)
      rw [heq]
      exact hj₀
    exact higher_cohomology_vanish R (Fin 2 → R) 3 4 4 p3Rays p3Cones
      (witnessFiltration R) a ha χ j₀ hcone p c hc hdiff

end OMA.P_mo_446921

theorem OMA.solution : type_of% @OMA.S_mo_446921.main :=
  ⟨fun _ _ _ _ _ _ _ _ u cones F χ p c hc =>
      ⟨OMA.P_mo_446921.cechDiff_mem u cones F χ c hc, OMA.P_mo_446921.cechDiff_sq p c⟩,
   OMA.P_mo_446921.h0_vanish_outside_polytope,
   OMA.P_mo_446921.higher_cohomology_vanish,
   OMA.P_mo_446921.complete_fan_bounding_box,
   OMA.P_mo_446921.witness_p3_cohomology⟩
