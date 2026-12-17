import OMAStatements.S_mo_403982

/-!
# Proof for `mo-403982`: Local Cohomology via Derived Endomorphisms of the Residue Field
-/

namespace OMA.P_mo_403982

open OMA.S_mo_403982

/-! ## Section 1: Part 1 — Natural evaluation map & `𝔪`-torsion factorization -/

private lemma residue_smul_eq {R : Type} [CommRing R] [IsLocalRing R]
    (r : R) (y : IsLocalRing.ResidueField R) :
    (IsLocalRing.residue R r) * y = r • y := by
  rw [Algebra.smul_def]
  rfl

private lemma socle_le_localCohomZero (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] :
    socle R M ≤ localCohomZero R M := by
  intro x hx
  refine ⟨1, fun r hr => ?_⟩
  rw [pow_one] at hr
  exact hx r hr

private lemma evalMap_injective (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] :
    Function.Injective (evalMap R M) := by
  intro f g hfg
  ext y
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  have hy : IsLocalRing.residue R r = r • (1 : IsLocalRing.ResidueField R) := by
    rw [← residue_smul_eq, mul_one]
  calc f (IsLocalRing.residue R r)
      = f (r • 1) := by rw [hy]
    _ = r • f 1 := f.map_smul r 1
    _ = r • g 1 := by rw [show f 1 = g 1 from hfg]
    _ = g (r • 1) := (g.map_smul r 1).symm
    _ = g (IsLocalRing.residue R r) := by rw [← hy]

private lemma socle_lift (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    {x : M} (hx : x ∈ socle R M) :
    ∃ f : IsLocalRing.ResidueField R →ₗ[R] M, evalMap R M f = x := by
  let φ : R →ₗ[R] M :=
    { toFun := fun r : R => r • x
      map_add' := fun a b => add_smul a b x
      map_smul' := fun c a => by simp [smul_smul] }
  have hker : IsLocalRing.maximalIdeal R ≤ LinearMap.ker φ := by
    intro r hr
    rw [LinearMap.mem_ker]
    exact hx r hr
  let g : IsLocalRing.ResidueField R →ₗ[R] M :=
    (IsLocalRing.maximalIdeal R).liftQ φ hker
  refine ⟨g, ?_⟩
  change (IsLocalRing.maximalIdeal R).liftQ φ hker (Submodule.Quotient.mk 1) = x
  rw [Submodule.liftQ_apply]
  exact one_smul R x

private lemma evalMap_range (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] :
    LinearMap.range (evalMap R M) = socle R M := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩ r hr
    have hres : IsLocalRing.residue R r = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff]
      exact hr
    have hr1 : r • (1 : IsLocalRing.ResidueField R) = 0 := by
      rw [← residue_smul_eq, hres, zero_mul]
    change r • f 1 = 0
    rw [← f.map_smul, hr1, f.map_zero]
  · intro x hx
    exact socle_lift R M hx

private lemma part1_eval_factorization :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (M : Type) [AddCommGroup M] [Module R M],
      socle R M ≤ localCohomZero R M ∧
      Function.Injective (evalMap R M) ∧
      LinearMap.range (evalMap R M) = socle R M ∧
      (∀ f : IsLocalRing.ResidueField R →ₗ[R] M, evalMap R M f ∈ localCohomZero R M) ∧
      ((∀ x ∈ localCohomZero R M, ∃ f : IsLocalRing.ResidueField R →ₗ[R] M, evalMap R M f = x) ↔
        localCohomZero R M = socle R M) := by
  intro R _ _ M _ _
  have hle := socle_le_localCohomZero R M
  have hinj := evalMap_injective R M
  have hrange := evalMap_range R M
  have hmem : ∀ f : IsLocalRing.ResidueField R →ₗ[R] M, evalMap R M f ∈ localCohomZero R M := by
    intro f
    apply hle
    rw [← hrange]
    exact ⟨f, rfl⟩
  refine ⟨hle, hinj, hrange, hmem, ?_⟩
  constructor
  · intro hsurj
    apply le_antisymm _ hle
    intro x hx
    obtain ⟨f, rfl⟩ := hsurj x hx
    rw [← hrange]
    exact ⟨f, rfl⟩
  · intro heq x hx
    rw [heq, ← hrange] at hx
    exact hx

private lemma part1_residue_end :
    ∀ (R : Type) [CommRing R] [IsLocalRing R],
      Nonempty ((IsLocalRing.ResidueField R →ₗ[R] IsLocalRing.ResidueField R) ≃+*
        IsLocalRing.ResidueField R) ∧
      Function.Bijective (evalMap R (IsLocalRing.ResidueField R)) := by
  intro R _ _
  let κ := IsLocalRing.ResidueField R
  have hinj := evalMap_injective R κ
  have hsoc : socle R κ = ⊤ := by
    rw [eq_top_iff]
    intro y _ r hr
    have hres : IsLocalRing.residue R r = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff]
      exact hr
    rw [← residue_smul_eq, hres, zero_mul]
  have hsurj : Function.Surjective (evalMap R κ) := by
    intro y
    have hy : y ∈ LinearMap.range (evalMap R κ) := by
      rw [evalMap_range, hsoc]
      trivial
    exact hy
  let ev : (κ →ₗ[R] κ) ≃+* κ :=
    { toFun := evalMap R κ
      invFun := fun c =>
        { toFun := fun y => y * c
          map_add' := fun y₁ y₂ => add_mul y₁ y₂ c
          map_smul' := fun r y => by
            dsimp
            rw [← residue_smul_eq, ← residue_smul_eq, mul_assoc] }
      left_inv := fun f => by
        apply hinj
        change 1 * f 1 = f 1
        rw [one_mul]
      right_inv := fun c => by
        change 1 * c = c
        rw [one_mul]
      map_mul' := fun f g => by
        change f (g 1) = f 1 * g 1
        obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (g 1)
        rw [← hr]
        have hr1 : IsLocalRing.residue R r = r • (1 : κ) := by rw [← residue_smul_eq, mul_one]
        rw [hr1, f.map_smul, ← residue_smul_eq, mul_comm (IsLocalRing.residue R r) (f 1), hr1]
      map_add' := fun f g => rfl }
  exact ⟨⟨ev⟩, ⟨hinj, hsurj⟩⟩

/-! ## Section 2: Part 2 — Koszul complex in arbitrary dimension `d : ℕ` & compactness -/

private lemma filter_erase_lt_of_lt {d : ℕ} {I : Finset (Fin d)} {i j : Fin d}
    (hij : i < j) :
    ((I.erase i).filter (· < j)).card + 1 = (I.filter (· < j)).card +
      (if i ∈ I then 0 else 1) := by
  by_cases hi : i ∈ I
  · rw [if_pos hi]
    have hsub : (I.erase i).filter (· < j) = (I.filter (· < j)).erase i := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hsub]
    have him : i ∈ I.filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
    exact Finset.card_erase_add_one him
  · rw [if_neg hi, Finset.erase_eq_of_notMem hi]

private lemma filter_erase_lt_of_gt {d : ℕ} {I : Finset (Fin d)} {i j : Fin d}
    (hij : i < j) :
    (I.erase j).filter (· < i) = I.filter (· < i) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hkI⟩, hki⟩
    exact ⟨hkI, hki⟩
  · rintro ⟨hkI, hki⟩
    exact ⟨⟨ne_of_lt (lt_trans hki hij), hkI⟩, hki⟩

private lemma koszulSign_pair_cancel {d : ℕ} {I : Finset (Fin d)} {i j : Fin d}
    (hi : i ∈ I) (_hj : j ∈ I) (hij : i < j) :
    koszulSign i I * koszulSign j (I.erase i) +
      koszulSign j I * koszulSign i (I.erase j) = 0 := by
  unfold koszulSign
  have h1 : ((I.erase i).filter (· < j)).card + 1 = (I.filter (· < j)).card := by
    have := filter_erase_lt_of_lt (I := I) hij
    simpa [hi] using this
  have h2 : (I.erase j).filter (· < i) = I.filter (· < i) := filter_erase_lt_of_gt hij
  rw [h2]
  have hpow : (-1 : ℤ) ^ (I.filter (· < j)).card =
      -((-1 : ℤ) ^ ((I.erase i).filter (· < j)).card) := by
    rw [← h1, pow_succ]
    ring
  rw [hpow]
  ring

private lemma koszul_d_sq :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsLocalRing R] (x : Fin d → R)
      (M : Type) [AddCommGroup M] [Module R M] (p : ℕ) (f : KoszulCochain d M p),
      koszulCodiff x M (p + 1) (koszulCodiff x M p f) = 0 := by
  intro d R _ _ x M _ _ p f
  funext I
  have hIcard : I.1.card = p + 2 := I.2
  let T : Fin d → Fin d → M := fun i j =>
    if h : i ∈ I.1 ∧ j ∈ I.1.erase i then
      (koszulSign i I.1 * koszulSign j (I.1.erase i)) •
        ((x i * x j) • f ⟨(I.1.erase i).erase j, by
          have hc1 : (I.1.erase i).card = p + 1 := by
            have := Finset.card_erase_of_mem h.1
            omega
          have hc2 := Finset.card_erase_of_mem h.2
          omega⟩)
    else 0
  have hexpand : koszulCodiff x M (p + 1) (koszulCodiff x M p f) I =
      ∑ i ∈ I.1, ∑ j ∈ I.1.erase i, T i j := by
    have hstep1 : koszulCodiff x M (p + 1) (koszulCodiff x M p f) I =
        ∑ i ∈ I.1.attach, ∑ j ∈ I.1.erase i.1, T i.1 j := by
      change (∑ i ∈ I.1.attach, koszulSign i.1 I.1 • (x i.1 •
        ∑ j ∈ (I.1.erase i.1).attach, koszulSign j.1 (I.1.erase i.1) •
          (x j.1 • f ⟨(I.1.erase i.1).erase j.1, _⟩))) =
        ∑ i ∈ I.1.attach, ∑ j ∈ I.1.erase i.1, T i.1 j
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum, Finset.smul_sum]
      have hstep2 : (∑ j ∈ (I.1.erase i.1).attach,
          koszulSign i.1 I.1 • (x i.1 • (koszulSign j.1 (I.1.erase i.1) •
            (x j.1 • f ⟨(I.1.erase i.1).erase j.1, by
              have hc1 := Finset.card_erase_of_mem i.2
              have hc2 := Finset.card_erase_of_mem j.2
              omega⟩)))) =
          ∑ j ∈ (I.1.erase i.1).attach, T i.1 j.1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [T, dif_pos (And.intro i.2 j.2)]
        rw [smul_comm (x i.1) (koszulSign j.1 (I.1.erase i.1)), ← mul_smul, ← mul_smul]
      rw [hstep2, Finset.sum_attach (s := I.1.erase i.1) (f := fun j => T i.1 j)]
    rw [hstep1, Finset.sum_attach (s := I.1) (f := fun i => ∑ j ∈ I.1.erase i, T i j)]
  rw [hexpand]
  let P : Finset (Fin d × Fin d) := (I.1 ×ˢ I.1).filter (fun q => q.1 ≠ q.2)
  have hprod : ∑ i ∈ I.1, ∑ j ∈ I.1.erase i, T i j = ∑ q ∈ P, T q.1 q.2 := by
    have h1 : ∀ i ∈ I.1, ∑ j ∈ I.1.erase i, T i j =
        ∑ j ∈ I.1, if j ≠ i then T i j else 0 := by
      intro i _
      rw [← Finset.sum_filter, Finset.filter_ne']
    rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hne : q.1 ≠ q.2
    · rw [if_pos hne.symm, if_pos hne]
    · rw [if_neg (by intro h; exact hne h.symm), if_neg hne]
  rw [hprod]
  let P_lt : Finset (Fin d × Fin d) := (I.1 ×ˢ I.1).filter (fun q => q.1 < q.2)
  let P_gt : Finset (Fin d × Fin d) := (I.1 ×ˢ I.1).filter (fun q => q.2 < q.1)
  have hsplit : P = P_lt ∪ P_gt := by
    ext ⟨i, j⟩
    simp only [P, P_lt, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hij, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · left; exact ⟨hij, h⟩
      · right; exact ⟨hij, h⟩
    · rintro (⟨hij, h⟩ | ⟨hij, h⟩)
      · exact ⟨hij, ne_of_lt h⟩
      · exact ⟨hij, ne_of_gt h⟩
  have hdisj : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  rw [hsplit, Finset.sum_union hdisj]
  have hswap : ∑ q ∈ P_gt, T q.1 q.2 = ∑ q ∈ P_lt, T q.2 q.1 := by
    refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hq
      simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h
      rfl
    · intro ⟨i, j⟩ hq
      refine ⟨(j, i), ?_, rfl⟩
      simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro ⟨i, j⟩ _
      rfl
  rw [hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro ⟨i, j⟩ hq
  simp only [P_lt, Finset.mem_filter, Finset.mem_product] at hq
  rcases hq with ⟨⟨hi, hj⟩, hij⟩
  have hji_er : j ∈ I.1.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
  have hij_er : i ∈ I.1.erase j := Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩
  have her : (I.1.erase i).erase j = (I.1.erase j).erase i := Finset.erase_right_comm
  simp only [T, dif_pos (And.intro hi hji_er), dif_pos (And.intro hj hij_er)]
  have heq_f : f ⟨(I.1.erase i).erase j, by
      have hc1 : (I.1.erase i).card = p + 1 := by
        have := Finset.card_erase_of_mem hi; omega
      have hc2 := Finset.card_erase_of_mem hji_er; omega⟩ =
    f ⟨(I.1.erase j).erase i, by
      have hc1 : (I.1.erase j).card = p + 1 := by
        have := Finset.card_erase_of_mem hj; omega
      have hc2 := Finset.card_erase_of_mem hij_er; omega⟩ := by
    congr 1
    exact Subtype.ext her
  rw [heq_f, mul_comm (x j) (x i), ← add_smul, koszulSign_pair_cancel hi hj hij, zero_smul]

private lemma not_linearIndependent_fin_succ {κ : Type} [Field κ] :
    ∀ (n : ℕ) (v : Fin (n + 1) → (Fin n → κ)), ¬ LinearIndependent κ v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have h0 : v 0 = 0 := Subsingleton.elim _ _
    exact hv.ne_zero 0 h0
  | succ n ih =>
    intro v hv
    let a : Fin (n + 2) → κ := fun i => v i ⟨n, Nat.lt_succ_self n⟩
    by_cases hzero : ∀ i, a i = 0
    · let w : Fin (n + 1) → (Fin n → κ) := fun i j => v i.castSucc j.castSucc
      apply ih w
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hsum : ∑ j : Fin (n + 1), c j • v j.castSucc = 0 := by
        ext k
        by_cases hk : k.1 < n
        · have := congrFun hc ⟨k.1, hk⟩
          simpa [w, Fin.castSucc] using this
        · have hklt : k.1 < n + 1 := k.isLt
          have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
          rw [hk']
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          apply Finset.sum_eq_zero
          intro j _
          rw [show v j.castSucc ⟨n, Nat.lt_succ_self n⟩ = a j.castSucc from rfl, hzero, mul_zero]
      have hfull : ∑ i : Fin (n + 2),
          (if h : i.1 < n + 1 then c ⟨i.1, h⟩ else 0) • v i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.eta, Fin.val_last,
          lt_self_iff_false, dite_false, zero_smul, add_zero]
        exact hsum
      have hc0 := (Fintype.linearIndependent_iff.mp hv) _ hfull i.castSucc
      have hlt : (i.castSucc : Fin (n + 2)).1 < n + 1 := i.isLt
      rw [dif_pos hlt] at hc0
      exact hc0
    · push Not at hzero
      obtain ⟨i₀, hi₀⟩ := hzero
      let u : Fin (n + 1) → (Fin n → κ) := fun j k =>
        v (i₀.succAbove j) k.castSucc - (a (i₀.succAbove j) / a i₀) * v i₀ k.castSucc
      apply ih u
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hsum : ∑ m : Fin (n + 1), c m • (v (i₀.succAbove m) -
            (a (i₀.succAbove m) / a i₀) • v i₀) = 0 := by
        ext k
        by_cases hk : k.1 < n
        · have := congrFun hc ⟨k.1, hk⟩
          simpa [u, Fin.castSucc, smul_eq_mul] using this
        · have hklt : k.1 < n + 1 := k.isLt
          have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
          rw [hk']
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
          apply Finset.sum_eq_zero
          intro m _
          change c m * (a (i₀.succAbove m) - a (i₀.succAbove m) / a i₀ * a i₀) = 0
          rw [div_mul_cancel₀ _ hi₀, sub_self, mul_zero]
      have hsplit : ∑ i : Fin (n + 2),
          (if i = i₀ then -∑ m : Fin (n + 1), c m * (a (i₀.succAbove m) / a i₀)
           else ∑ m : Fin (n + 1), if i₀.succAbove m = i then c m else 0) • v i = 0 := by
          have h1 : ∀ i : Fin (n + 2),
              (if i = i₀ then -∑ m : Fin (n + 1), c m * (a (i₀.succAbove m) / a i₀)
               else ∑ m : Fin (n + 1), if i₀.succAbove m = i then c m else 0) • v i =
              (if i = i₀ then (-∑ m : Fin (n + 1), c m * (a (i₀.succAbove m) / a i₀)) • v i₀
               else (∑ m : Fin (n + 1), if i₀.succAbove m = i then c m • v (i₀.succAbove m) else 0)) := by
            intro i
            split_ifs with hi
            · subst hi; rfl
            · rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun m _ => ?_
              split_ifs with hm
              · subst hm; rfl
              · rw [zero_smul]
          simp_rw [h1]
          rw [Finset.sum_ite]
          have hA : ∑ i ∈ Finset.univ.filter (· = i₀),
              (-∑ m : Fin (n + 1), c m * (a (i₀.succAbove m) / a i₀)) • v i₀ =
              (-∑ m : Fin (n + 1), c m * (a (i₀.succAbove m) / a i₀)) • v i₀ := by
            rw [Finset.filter_eq', if_pos (Finset.mem_univ i₀), Finset.sum_singleton]
          have hB : ∑ i ∈ Finset.univ.filter (fun x => ¬ x = i₀),
              ∑ m : Fin (n + 1), (if i₀.succAbove m = i then c m • v (i₀.succAbove m) else 0) =
              ∑ m : Fin (n + 1), c m • v (i₀.succAbove m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.sum_filter]
            have hne : i₀.succAbove m ≠ i₀ := Fin.succAbove_ne i₀ m
            have hf : (Finset.univ.filter (fun x => ¬ x = i₀)).filter (fun x => i₀.succAbove m = x) =
                {i₀.succAbove m} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨_, hx⟩; exact hx.symm
              · rintro rfl; exact ⟨hne, rfl⟩
            rw [hf, Finset.sum_singleton]
          rw [hA, hB, add_comm ((-∑ m, c m * (a (i₀.succAbove m) / a i₀)) • v i₀)]
          have hrew : (∑ m : Fin (n + 1), c m • v (i₀.succAbove m)) +
              (-∑ m : Fin (n + 1), c m * (a (i₀.succAbove m) / a i₀)) • v i₀ =
              ∑ m : Fin (n + 1), c m • (v (i₀.succAbove m) - (a (i₀.succAbove m) / a i₀) • v i₀) := by
            symm
            rw [Finset.sum_congr rfl fun m _ =>
              smul_sub (c m) (v (i₀.succAbove m)) ((a (i₀.succAbove m) / a i₀) • v i₀)]
            rw [Finset.sum_sub_distrib, sub_eq_add_neg, neg_smul, Finset.sum_smul]
            congr 2
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [smul_smul]
          rw [hrew]
          exact hsum
      have hc0 := (Fintype.linearIndependent_iff.mp hv) _ hsplit (i₀.succAbove j)
      simp only [if_neg (Fin.succAbove_ne i₀ j)] at hc0
      have hinj : ∀ m : Fin (n + 1), i₀.succAbove m = i₀.succAbove j ↔ m = j :=
        fun m => (Fin.succAbove_right_injective.eq_iff)
      simp_rw [hinj] at hc0
      simpa using hc0

private lemma finrank_fintype_fun_eq_card {κ α : Type} [Field κ] [Fintype α] :
    Module.finrank κ (α → κ) = Fintype.card α := by
  let n := Fintype.card α
  have hle : (n : Cardinal) ≤ Module.rank κ (α → κ) := by
    have hcard : (Fintype.card α : Cardinal) = Cardinal.mk α := (Cardinal.mk_fintype α).symm
    rw [show (n : Cardinal) = Fintype.card α from rfl, hcard]
    exact (Pi.basisFun κ α).linearIndependent.cardinal_le_rank
  have hlt_rank : Module.rank κ (α → κ) < ((n + 1 : ℕ) : Cardinal) := by
    by_contra hge_rank
    rw [not_lt, Module.le_rank_iff] at hge_rank
    obtain ⟨v, hv⟩ := hge_rank
    let e := Fintype.equivFin α
    let eLin : (α → κ) ≃ₗ[κ] (Fin n → κ) := LinearEquiv.funCongrLeft κ κ e.symm
    exact not_linearIndependent_fin_succ n (eLin ∘ v) (hv.map' eLin.toLinearMap eLin.ker)
  have hlt_aleph0 : Module.rank κ (α → κ) < Cardinal.aleph0 :=
    hlt_rank.trans (Cardinal.natCast_lt_aleph0 (n := n + 1))
  have hcast : ((Module.finrank κ (α → κ) : ℕ) : Cardinal) = Module.rank κ (α → κ) :=
    Cardinal.cast_toNat_of_lt_aleph0 hlt_aleph0
  have h1 : n ≤ Module.finrank κ (α → κ) := by
    rw [← Nat.cast_le (α := Cardinal), hcast]
    exact hle
  have h2 : Module.finrank κ (α → κ) < n + 1 := by
    rw [← Nat.cast_lt (α := Cardinal), hcast]
    exact hlt_rank
  omega

private lemma part2_koszul_residue :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsLocalRing R] (x : Fin d → R),
      (∀ i : Fin d, x i ∈ IsLocalRing.maximalIdeal R) →
      (∀ (p : ℕ) (f : KoszulCochain d (IsLocalRing.ResidueField R) p),
        koszulCodiff x (IsLocalRing.ResidueField R) p f = 0) ∧
      (∀ p : ℕ,
        Module.finrank (IsLocalRing.ResidueField R)
          (KoszulCochain d (IsLocalRing.ResidueField R) p) = Nat.choose d p) ∧
      ∑ p ∈ Finset.range (d + 1),
        Module.finrank (IsLocalRing.ResidueField R)
          (KoszulCochain d (IsLocalRing.ResidueField R) p) = 2 ^ d := by
  intro d R _ _ x hx
  let κ := IsLocalRing.ResidueField R
  have hdiff : ∀ (p : ℕ) (f : KoszulCochain d κ p), koszulCodiff x κ p f = 0 := by
    intro p f
    funext I
    change (∑ i ∈ I.1.attach, koszulSign i.1 I.1 • (x i.1 • f ⟨I.1.erase i.1, _⟩)) = 0
    apply Finset.sum_eq_zero
    intro i _
    have hres : IsLocalRing.residue R (x i.1) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff]
      exact hx i.1
    have hsm : x i.1 • f ⟨I.1.erase i.1, by
        have hc := Finset.card_erase_of_mem i.2; rw [I.2] at hc; exact hc⟩ = 0 := by
      rw [← residue_smul_eq, hres, zero_mul]
    rw [hsm, smul_zero]
  have hfin : ∀ p : ℕ, Module.finrank κ (KoszulCochain d κ p) = Nat.choose d p := by
    intro p
    change Module.finrank κ ({ I : Finset (Fin d) // I.card = p } → κ) = Nat.choose d p
    rw [finrank_fintype_fun_eq_card, Fintype.card_finset_len, Fintype.card_fin]
  have hsum : ∑ p ∈ Finset.range (d + 1), Module.finrank κ (KoszulCochain d κ p) = 2 ^ d := by
    simp_rw [hfin]
    exact Nat.sum_range_choose d
  exact ⟨hdiff, hfin, hsum⟩

private lemma part2_koszul_ker_zero :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsLocalRing R] (x : Fin d → R)
      (M : Type) [AddCommGroup M] [Module R M],
      IsLocalRing.maximalIdeal R = Ideal.span (Set.range x) →
      LinearMap.ker (koszulCodiff x M 0) =
        Submodule.comap (LinearMap.proj (R := R)
          (φ := fun _ : { I : Finset (Fin d) // I.card = 0 } => M)
          ⟨∅, Finset.card_empty⟩) (socle R M) := by
  intro d R _ _ x M _ _ hm
  ext f
  change koszulCodiff x M 0 f = 0 ↔
    ∀ r ∈ IsLocalRing.maximalIdeal R, r • f ⟨∅, Finset.card_empty⟩ = 0
  constructor
  · intro hf r hr
    rw [hm] at hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨i, rfl⟩
      have hI := congrFun hf ⟨{i}, Finset.card_singleton i⟩
      change (∑ j ∈ ({i} : Finset (Fin d)).attach,
        koszulSign j.1 {i} • (x j.1 • f ⟨({i} : Finset (Fin d)).erase j.1, _⟩)) = 0 at hI
      have hj_eq : ∀ j ∈ ({i} : Finset (Fin d)).attach,
          koszulSign j.1 {i} • (x j.1 • f ⟨({i} : Finset (Fin d)).erase j.1, by
            have hc := Finset.card_erase_of_mem j.2
            rw [Finset.card_singleton] at hc
            exact hc⟩) = x i • f ⟨∅, Finset.card_empty⟩ := by
        intro j _
        have hjmem : j.1 = i := Finset.mem_singleton.mp j.2
        have hsign : koszulSign j.1 ({i} : Finset (Fin d)) = 1 := by
          rw [hjmem]; simp [koszulSign, Finset.filter_singleton]
        have her : ({i} : Finset (Fin d)).erase j.1 = ∅ := by
          rw [hjmem]; simp
        have hf_eq : f ⟨({i} : Finset (Fin d)).erase j.1, by
            have hc := Finset.card_erase_of_mem j.2
            rw [Finset.card_singleton] at hc
            exact hc⟩ = f ⟨∅, Finset.card_empty⟩ := by
          congr 1; exact Subtype.ext her
        rw [hsign, one_smul, hf_eq, hjmem]
      rw [Finset.sum_congr rfl hj_eq, Finset.sum_const, Finset.card_attach,
        Finset.card_singleton, one_smul] at hI
      exact hI
    · exact zero_smul R _
    · intro a b _ _ ha hb; rw [add_smul, ha, hb, add_zero]
    · intro c a _ ha; rw [smul_eq_mul, mul_smul, ha, smul_zero]
  · intro hsoc
    funext I
    have hcard : I.1.card = 1 := I.2
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    change (∑ j ∈ I.1.attach, koszulSign j.1 I.1 • (x j.1 • f ⟨I.1.erase j.1, _⟩)) = 0
    apply Finset.sum_eq_zero
    intro j _
    have hxmem : x j.1 ∈ IsLocalRing.maximalIdeal R := by
      rw [hm]
      exact Ideal.subset_span ⟨j.1, rfl⟩
    have her : I.1.erase j.1 = ∅ := by
      have hj_mem : j.1 ∈ ({i} : Finset (Fin d)) := hi ▸ j.2
      rw [Finset.mem_singleton] at hj_mem
      rw [← Finset.subset_empty]
      intro y hy
      have hyI : y ∈ I.1 := Finset.mem_of_mem_erase hy
      have hyne : y ≠ j.1 := Finset.ne_of_mem_erase hy
      rw [hi, Finset.mem_singleton] at hyI
      exact (hyne (hyI.trans hj_mem.symm)).elim
    have hf_eq : f ⟨I.1.erase j.1, by
        have hc := Finset.card_erase_of_mem j.2; rw [I.2] at hc; exact hc⟩ =
        f ⟨∅, Finset.card_empty⟩ := by
      congr 1; exact Subtype.ext her
    rw [hf_eq, hsoc (x j.1) hxmem, smul_zero]

private lemma part2_koszul_directSum :
    ∀ (d p : ℕ) (R ι : Type) [CommRing R] [DecidableEq ι]
      (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
      Nonempty ((Π₀ i : ι, KoszulCochain d (M i) p) ≃ₗ[R]
        KoszulCochain d (Π₀ i : ι, M i) p) := by
  classical
  intro d p R ι _ _ M _ _
  let J := { I : Finset (Fin d) // I.card = p }
  let toFun : (Π₀ i : ι, KoszulCochain d (M i) p) → KoszulCochain d (Π₀ i : ι, M i) p :=
    fun F I =>
      DFinsupp.mk (F.support) (fun i => F i.1 I)
  have hmem : ∀ (F : Π₀ i : ι, KoszulCochain d (M i) p) (I : J) (i : ι),
      toFun F I i = F i I := by
    intro F I i
    dsimp [toFun]
    split_ifs with hi
    · rfl
    · rw [DFinsupp.notMem_support_iff] at hi
      simp [hi]; rfl
  let invFun : KoszulCochain d (Π₀ i : ι, M i) p → Π₀ i : ι, KoszulCochain d (M i) p :=
    fun G =>
      let S : Finset ι := Finset.univ.biUnion (fun I : J => (G I).support)
      DFinsupp.mk S (fun i I => G I i.1)
  have hinv_mem : ∀ (G : KoszulCochain d (Π₀ i : ι, M i) p) (i : ι) (I : J),
      invFun G i I = G I i := by
    intro G i I
    dsimp [invFun]
    erw [DFinsupp.mk_apply]
    by_cases hi : i ∈ Finset.univ.biUnion (fun I : J => (G I).support)
    · erw [dif_pos hi]
    · erw [dif_neg hi]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists,
        DFinsupp.mem_support_iff, not_not] at hi
      exact (hi I).symm
  refine ⟨{
    toFun := toFun
    invFun := invFun
    map_add' := fun F₁ F₂ => by
      funext I
      ext i
      change toFun (F₁ + F₂) I i = (toFun F₁ I + toFun F₂ I) i
      rw [DFinsupp.add_apply, hmem, hmem, hmem]
      rfl
    map_smul' := fun r F => by
      funext I
      ext i
      change toFun (r • F) I i = (r • toFun F I) i
      rw [DFinsupp.smul_apply, hmem, hmem]
      rfl
    left_inv := fun F => by
      ext i
      funext I
      rw [hinv_mem, hmem]
    right_inv := fun G => by
      funext I
      ext i
      rw [hmem, hinv_mem]
  }⟩

/-! ## Section 3: Part 3 — Regular (`d = 0`) vs. Artinian necessity criterion -/

private lemma part3_dim_zero_regular :
    ∀ (R : Type) [CommRing R] [IsLocalRing R],
      IsLocalRing.maximalIdeal R = ⊥ →
      ∀ (M : Type) [AddCommGroup M] [Module R M],
        localCohomZero R M = ⊤ ∧ Function.Bijective (evalMap R M) := by
  intro R _ _ hm M _ _
  have hsoc : socle R M = ⊤ := by
    rw [eq_top_iff]
    intro x _ r hr
    rw [hm, Submodule.mem_bot] at hr
    rw [hr, zero_smul]
  have hloc : localCohomZero R M = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => socle_le_localCohomZero R M (by rw [hsoc]; trivial)
  have hbij : Function.Bijective (evalMap R M) := by
    refine ⟨evalMap_injective R M, ?_⟩
    intro x
    have hx : x ∈ LinearMap.range (evalMap R M) := by
      rw [evalMap_range, hsoc]; trivial
    exact hx
  exact ⟨hloc, hbij⟩

private lemma part3_artinian_necessity :
    ∀ (R : Type) [CommRing R] [IsLocalRing R],
      localCohomZero R R = ⊤ →
      (∀ x : R, ∃ f : IsLocalRing.ResidueField R →ₗ[R] R, evalMap R R f = x) →
      IsLocalRing.maximalIdeal R = ⊥ := by
  intro R _ _ _ hsurj
  rw [eq_bot_iff]
  intro r hr
  obtain ⟨f, hf⟩ := hsurj 1
  have h1 : (1 : R) ∈ socle R R := by
    rw [← evalMap_range]
    exact ⟨f, hf⟩
  have h0 := h1 r hr
  rw [smul_eq_mul, mul_one] at h0
  exact h0

/-! ## Section 4: Part 4 — Sharp `0`-dim Gorenstein / CI counterexample `DualNum k = k[ε]/(ε²)` -/

private lemma dualNum_isUnit_iff {k : Type} [Field k] (a : DualNum k) :
    IsUnit a ↔ a.re ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩ hre
    have h1 := congrArg DualNum.re u.val_inv
    change u.val.re * u.inv.re = 1 at h1
    rw [hu, hre, zero_mul] at h1
    exact zero_ne_one h1
  · intro hre
    refine IsUnit.of_mul_eq_one ⟨a.re⁻¹, -(a.im * (a.re⁻¹ * a.re⁻¹))⟩ ?_
    refine congrArg₂ DualNum.mk (mul_inv_cancel₀ hre) ?_
    calc a.re * -(a.im * (a.re⁻¹ * a.re⁻¹)) + a.im * a.re⁻¹
        = -(a.re * a.re⁻¹) * (a.im * a.re⁻¹) + a.im * a.re⁻¹ := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hre]; ring

private lemma part4_dual_num_counterexample :
    ∀ (k : Type) [Field k],
      let ε : DualNum k := ⟨0, 1⟩
      ε ^ 2 = 0 ∧
      IsLocalRing.maximalIdeal (DualNum k) = Ideal.span {ε} ∧
      localCohomZero (DualNum k) (DualNum k) = ⊤ ∧
      socle (DualNum k) (DualNum k) = Ideal.span {ε} ∧
      Module.finrank k (DualNum k) = 2 ∧
      Module.finrank k (DualNum k →ₗ[DualNum k] DualNum k) = 2 ∧
      Module.finrank k (IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k) = 1 ∧
      ¬ (∀ x : DualNum k, ∃ f : IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k,
        evalMap (DualNum k) (DualNum k) f = x) ∧
      (let diff : ℕ → (DualNum k →ₗ[DualNum k] DualNum k) :=
        fun _ => LinearMap.mul (DualNum k) (DualNum k) ε
       (∀ i : ℕ, LinearMap.ker (diff (i + 1)) = LinearMap.range (diff i)) ∧
       Module.finrank k (IsLocalRing.ResidueField (DualNum k)) = 1) := by
  intro k _
  let ε : DualNum k := ⟨0, 1⟩
  have hε2 : ε ^ 2 = 0 := by
    rw [sq]
    exact congrArg₂ DualNum.mk (by change (0 : k) * 0 = 0; ring)
      (by change (0 : k) * 1 + 1 * 0 = 0; ring)
  have hm : IsLocalRing.maximalIdeal (DualNum k) = Ideal.span {ε} := by
    ext a
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, dualNum_isUnit_iff, not_not,
      Ideal.mem_span_singleton]
    constructor
    · intro hre
      refine ⟨⟨a.im, 0⟩, ?_⟩
      exact congrArg₂ DualNum.mk (by change a.re = 0 * a.im; rw [hre, zero_mul])
        (by change a.im = 0 * 0 + 1 * a.im; ring)
    · rintro ⟨c, rfl⟩
      change 0 * c.re = 0
      ring
  have hloc : localCohomZero (DualNum k) (DualNum k) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine ⟨2, fun r hr => ?_⟩
    rw [hm, Ideal.span_singleton_pow, hε2, Ideal.span_singleton_zero, Submodule.mem_bot] at hr
    rw [hr, zero_smul]
  have hsoc : socle (DualNum k) (DualNum k) = Ideal.span {ε} := by
    ext a
    rw [← hm]
    change (∀ r ∈ IsLocalRing.maximalIdeal (DualNum k), r * a = 0) ↔
      a ∈ IsLocalRing.maximalIdeal (DualNum k)
    constructor
    · intro h
      have hεa := h ε (hm ▸ Ideal.subset_span (Set.mem_singleton ε))
      have him : (ε * a).im = 0 := congrArg DualNum.im hεa
      change 0 * a.im + 1 * a.re = 0 at him
      have ha_re : a.re = 0 := by simpa using him
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, dualNum_isUnit_iff, not_not]
      exact ha_re
    · intro ha r hr
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, dualNum_isUnit_iff, not_not] at ha hr
      exact congrArg₂ DualNum.mk
        (by change r.re * a.re = 0; rw [hr, zero_mul])
        (by change r.re * a.im + r.im * a.re = 0; rw [hr, ha]; ring)
  have hfin_R : Module.finrank k (DualNum k) = 2 := by
    let e : DualNum k ≃ₗ[k] (Fin 2 → k) :=
      { toFun := fun a => ![a.re, a.im]
        invFun := fun v => ⟨v 0, v 1⟩
        map_add' := fun a b => by ext i; fin_cases i <;> rfl
        map_smul' := fun c a => by ext i; fin_cases i <;> rfl
        left_inv := fun a => by cases a; rfl
        right_inv := fun v => by ext i; fin_cases i <;> rfl }
    rw [e.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hfin_end : Module.finrank k (DualNum k →ₗ[DualNum k] DualNum k) = 2 := by
    let e : (DualNum k →ₗ[DualNum k] DualNum k) ≃ₗ[k] DualNum k :=
      { toFun := fun f => f 1
        invFun := fun a => LinearMap.mul (DualNum k) (DualNum k) a
        map_add' := fun f g => rfl
        map_smul' := fun c f => rfl
        left_inv := fun f => by
          apply LinearMap.ext
          intro x
          change f 1 * x = f x
          rw [mul_comm, ← smul_eq_mul, ← f.map_smul, smul_eq_mul, mul_one]
        right_inv := fun a => by
          change a * 1 = a
          rw [mul_one] }
    rw [e.finrank_eq, hfin_R]
  have hfin_hom : Module.finrank k (IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k) = 1 := by
    let e : (IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k) ≃ₗ[k] k :=
      { toFun := fun f => (f 1).im
        invFun := fun c =>
          (socle_lift (DualNum k) (DualNum k) (x := ⟨0, c⟩) (by
            rw [hsoc, Ideal.mem_span_singleton]
            exact ⟨⟨c, 0⟩, congrArg₂ DualNum.mk (by change 0 = 0 * c; ring)
              (by change c = 0 * 0 + 1 * c; ring)⟩)).choose
        map_add' := fun f g => rfl
        map_smul' := fun c f => rfl
        left_inv := fun f => by
          apply evalMap_injective
          have hmem : evalMap (DualNum k) (DualNum k) f ∈ socle (DualNum k) (DualNum k) := by
            rw [← evalMap_range]; exact ⟨f, rfl⟩
          rw [hsoc, Ideal.mem_span_singleton] at hmem
          rcases hmem with ⟨c, hc⟩
          have hre : (f 1).re = 0 := by
            have h1 := congrArg DualNum.re hc
            change (f 1).re = 0 * c.re at h1
            simpa using h1
          have hspec := (socle_lift (DualNum k) (DualNum k) (x := ⟨0, (f 1).im⟩) (by
            rw [hsoc, Ideal.mem_span_singleton]
            exact ⟨⟨(f 1).im, 0⟩, congrArg₂ DualNum.mk (by change 0 = 0 * _; ring)
              (by change (f 1).im = 0 * 0 + 1 * (f 1).im; ring)⟩)).choose_spec
          change _ = f 1
          rw [show evalMap (DualNum k) (DualNum k) _ = ⟨0, (f 1).im⟩ from hspec]
          exact congrArg₂ DualNum.mk hre.symm rfl
        right_inv := fun c => by
          have hspec := (socle_lift (DualNum k) (DualNum k) (x := ⟨0, c⟩) (by
            rw [hsoc, Ideal.mem_span_singleton]
            exact ⟨⟨c, 0⟩, congrArg₂ DualNum.mk (by change 0 = 0 * c; ring)
              (by change c = 0 * 0 + 1 * c; ring)⟩)).choose_spec
          exact congrArg DualNum.im hspec }
    rw [e.finrank_eq, CommSemiring.finrank_self]
  have hnot_surj : ¬ (∀ x : DualNum k,
      ∃ f : IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k,
        evalMap (DualNum k) (DualNum k) f = x) := by
    intro hsurj
    obtain ⟨f, hf⟩ := hsurj 1
    have h1 : (1 : DualNum k) ∈ socle (DualNum k) (DualNum k) := by
      rw [← evalMap_range]; exact ⟨f, hf⟩
    rw [hsoc, Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨c, hc⟩
    have hre := congrArg DualNum.re hc
    change (1 : k) = 0 * c.re at hre
    rw [zero_mul] at hre
    exact one_ne_zero hre
  have hexact : ∀ i : ℕ,
      LinearMap.ker (LinearMap.mul (DualNum k) (DualNum k) ε) =
        LinearMap.range (LinearMap.mul (DualNum k) (DualNum k) ε) := by
    intro _
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro ha
      have him : (ε * a).im = 0 := congrArg DualNum.im ha
      change 0 * a.im + 1 * a.re = 0 at him
      have ha_re : a.re = 0 := by simpa using him
      refine ⟨⟨a.im, 0⟩, ?_⟩
      exact congrArg₂ DualNum.mk
        (by change 0 * a.im = a.re; rw [ha_re, zero_mul])
        (by change 0 * 0 + 1 * a.im = a.im; ring)
    · rintro ⟨b, rfl⟩
      exact congrArg₂ DualNum.mk
        (by change 0 * (0 * b.re) = 0; ring)
        (by change 0 * (0 * b.im + 1 * b.re) + 1 * (0 * b.re) = 0; ring)
  have hfin_res : Module.finrank k (IsLocalRing.ResidueField (DualNum k)) = 1 := by
    let reHom : DualNum k →ₗ[k] k :=
      { toFun := fun a => a.re
        map_add' := fun a b => rfl
        map_smul' := fun c a => rfl }
    have hker : Submodule.restrictScalars k (IsLocalRing.maximalIdeal (DualNum k)) ≤
        LinearMap.ker reHom := by
      intro a ha
      rw [LinearMap.mem_ker]
      change a.re = 0
      change a ∈ IsLocalRing.maximalIdeal (DualNum k) at ha
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, dualNum_isUnit_iff, not_not] at ha
      exact ha
    let qHom : IsLocalRing.ResidueField (DualNum k) →ₗ[k] k :=
      (Submodule.restrictScalars k (IsLocalRing.maximalIdeal (DualNum k))).liftQ reHom hker
    have hq_bij : Function.Bijective qHom := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro y hy
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
        change a.re = 0 at hy
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          dualNum_isUnit_iff, not_not]
        exact hy
      · intro c
        refine ⟨IsLocalRing.residue (DualNum k) ⟨c, 0⟩, ?_⟩
        change c = c
        rfl
    rw [(LinearEquiv.ofBijective qHom hq_bij).finrank_eq, CommSemiring.finrank_self]
  exact ⟨hε2, hm, hloc, hsoc, hfin_R, hfin_end, hfin_hom, hnot_surj, hexact, hfin_res⟩

end OMA.P_mo_403982

theorem OMA.solution : type_of% @OMA.S_mo_403982.main :=
  ⟨OMA.P_mo_403982.part1_eval_factorization,
   OMA.P_mo_403982.part1_residue_end,
   OMA.P_mo_403982.koszul_d_sq,
   OMA.P_mo_403982.part2_koszul_residue,
   OMA.P_mo_403982.part2_koszul_ker_zero,
   OMA.P_mo_403982.part2_koszul_directSum,
   OMA.P_mo_403982.part3_dim_zero_regular,
   OMA.P_mo_403982.part3_artinian_necessity,
   OMA.P_mo_403982.part4_dual_num_counterexample⟩
