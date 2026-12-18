import OMAStatements.S_mo_354087

namespace OMA.P_mo_354087

open OMA.S_mo_354087

/-! ### Section 1: Renaming and Soundness of the Barwise Infinitary Proof Calculus -/

private theorem sat_renInf (M : Struct) (φ : InfFormula) :
    ∀ (σ : Nat → Nat) (ρ : Nat → M.Dom),
      Sat M ρ (renInf σ φ) ↔ Sat M (fun i => ρ (σ i)) φ := by
  induction φ with
  | eq i j =>
    intro σ ρ; rfl
  | mem i j =>
    intro σ ρ; rfl
  | bot =>
    intro σ ρ; rfl
  | imp φ ψ ih₁ ih₂ =>
    intro σ ρ
    simp only [renInf, Sat, ih₁ σ ρ, ih₂ σ ρ]
  | bigConj f ih =>
    intro σ ρ
    simp only [renInf, Sat]
    constructor
    · intro h n; exact (ih n σ ρ).mp (h n)
    · intro h n; exact (ih n σ ρ).mpr (h n)
  | all φ ih =>
    intro σ ρ
    simp only [renInf, Sat]
    constructor
    · intro h a
      have ha := (ih (liftRen σ) (consEnv a ρ)).mp (h a)
      have heq : (fun i => consEnv a ρ (liftRen σ i)) = consEnv a (fun i => ρ (σ i)) := by
        funext i; cases i <;> rfl
      rw [heq] at ha
      exact ha
    · intro h a
      have ha := h a
      have heq : (fun i => consEnv a ρ (liftRen σ i)) = consEnv a (fun i => ρ (σ i)) := by
        funext i; cases i <;> rfl
      rw [← heq] at ha
      exact (ih (liftRen σ) (consEnv a ρ)).mpr ha

private theorem sat_liftInf (M : Struct) (a : M.Dom) (ρ : Nat → M.Dom) (φ : InfFormula) :
    Sat M (consEnv a ρ) (liftInf φ) ↔ Sat M ρ φ := by
  unfold liftInf
  rw [sat_renInf]
  rfl

private theorem sat_subst0Inf (M : Struct) (v : Nat) (ρ : Nat → M.Dom) (φ : InfFormula) :
    Sat M ρ (subst0Inf v φ) ↔ Sat M (consEnv (ρ v) ρ) φ := by
  unfold subst0Inf
  rw [sat_renInf]
  exact (congrArg (fun env => Sat M env φ) (by funext i; cases i <;> rfl)).to_iff

private theorem provable_sound {A : InfFormula → Prop} {φ : InfFormula}
    (h : Provable A φ) : Valid φ := by
  induction h with
  | axK _ _ =>
    intro M ρ hφ _
    exact hφ
  | axS _ _ _ =>
    intro M ρ h₁ h₂ hφ
    exact h₁ hφ (h₂ hφ)
  | axDNE _ =>
    intro M ρ hnn
    exact Classical.byContradiction hnn
  | axEqRefl _ _ =>
    intro M ρ
    rfl
  | axEqSymm _ _ _ _ =>
    intro M ρ hij
    exact hij.symm
  | axEqTrans _ _ _ _ _ _ =>
    intro M ρ hij hjk
    exact hij.trans hjk
  | axEqMemL _ _ _ _ _ _ =>
    intro M ρ hij hik
    simp only [Sat] at hij hik ⊢
    rw [← hij]
    exact hik
  | axEqMemR _ _ _ _ _ _ =>
    intro M ρ hij hki
    simp only [Sat] at hij hki ⊢
    rw [← hij]
    exact hki
  | axAllInst v _ _ =>
    intro M ρ hall
    exact (sat_subst0Inf M v ρ _).mpr (hall (ρ v))
  | axBigConjElim n _ _ =>
    intro M ρ hconj
    exact hconj n
  | mp _ _ ih₁ ih₂ =>
    intro M ρ
    exact ih₁ M ρ (ih₂ M ρ)
  | allIntro _ _ _ ih =>
    intro M ρ hψ a
    exact ih M (consEnv a ρ) ((sat_liftInf M a ρ _).mpr hψ)
  | bigConjIntro _ _ _ ih =>
    intro M ρ hψ n
    exact ih n M ρ hψ

/-! ### Section 2: Exact `Sigma_1` Proof-Witness Equivalence and Limits of Admissibles -/

private theorem provable_of_proofChecks {A : InfFormula → Prop} :
    ∀ (p : InfProof) (φ : InfFormula), ProofChecks A p φ → Provable A φ := by
  intro p
  induction p with
  | axK φ ψ =>
    intro goal ⟨hφ, hψ, hg⟩; subst hg; exact Provable.axK hφ hψ
  | axS φ ψ χ =>
    intro goal ⟨hφ, hψ, hχ, hg⟩; subst hg; exact Provable.axS hφ hψ hχ
  | axDNE φ =>
    intro goal ⟨hφ, hg⟩; subst hg; exact Provable.axDNE hφ
  | axEqRefl i =>
    intro goal ⟨hi, hg⟩; subst hg; exact Provable.axEqRefl i hi
  | axEqSymm i j =>
    intro goal ⟨h1, h2, hg⟩; subst hg; exact Provable.axEqSymm i j h1 h2
  | axEqTrans i j k =>
    intro goal ⟨h1, h2, h3, hg⟩; subst hg; exact Provable.axEqTrans i j k h1 h2 h3
  | axEqMemL i j k =>
    intro goal ⟨h1, h2, h3, hg⟩; subst hg; exact Provable.axEqMemL i j k h1 h2 h3
  | axEqMemR i j k =>
    intro goal ⟨h1, h2, h3, hg⟩; subst hg; exact Provable.axEqMemR i j k h1 h2 h3
  | axAllInst φ v =>
    intro goal ⟨h1, h2, hg⟩; subst hg; exact Provable.axAllInst v h1 h2
  | axBigConjElim f n =>
    intro goal ⟨h1, h2, hg⟩; subst hg; exact Provable.axBigConjElim n h1 h2
  | mp φ ψ p₁ p₂ ih₁ ih₂ =>
    intro goal ⟨hg, hp₁, hp₂⟩
    subst hg
    exact Provable.mp (ih₁ _ hp₁) (ih₂ _ hp₂)
  | allIntro ψ φ p ih =>
    intro goal ⟨hψ, hφ, hg, hp⟩
    subst hg
    exact Provable.allIntro hψ hφ (ih _ hp)
  | bigConjIntro ψ f ps ih =>
    intro goal ⟨hψ, hf, hg, hps⟩
    subst hg
    exact Provable.bigConjIntro hψ hf (fun n => ih n _ (hps n))

private theorem proofChecks_of_provable {A : InfFormula → Prop} {φ : InfFormula}
    (h : Provable A φ) : ∃ p : InfProof, ProofChecks A p φ := by
  induction h with
  | axK hφ hψ => exact ⟨InfProof.axK _ _, hφ, hψ, rfl⟩
  | axS hφ hψ hχ => exact ⟨InfProof.axS _ _ _, hφ, hψ, hχ, rfl⟩
  | axDNE hφ => exact ⟨InfProof.axDNE _, hφ, rfl⟩
  | axEqRefl i hi => exact ⟨InfProof.axEqRefl i, hi, rfl⟩
  | axEqSymm i j h1 h2 => exact ⟨InfProof.axEqSymm i j, h1, h2, rfl⟩
  | axEqTrans i j k h1 h2 h3 => exact ⟨InfProof.axEqTrans i j k, h1, h2, h3, rfl⟩
  | axEqMemL i j k h1 h2 h3 => exact ⟨InfProof.axEqMemL i j k, h1, h2, h3, rfl⟩
  | axEqMemR i j k h1 h2 h3 => exact ⟨InfProof.axEqMemR i j k, h1, h2, h3, rfl⟩
  | axAllInst v h1 h2 => exact ⟨InfProof.axAllInst _ v, h1, h2, rfl⟩
  | axBigConjElim n h1 h2 => exact ⟨InfProof.axBigConjElim _ n, h1, h2, rfl⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨p₁, hp₁⟩
    rcases ih₂ with ⟨p₂, hp₂⟩
    exact ⟨InfProof.mp _ _ p₁ p₂, rfl, hp₁, hp₂⟩
  | allIntro hψ hφ _ ih =>
    rcases ih with ⟨p, hp⟩
    exact ⟨InfProof.allIntro _ _ p, hψ, hφ, rfl, hp⟩
  | bigConjIntro hψ hf _ ih =>
    let ps : Nat → InfProof := fun n => Classical.choose (ih n)
    have hps : ∀ n, ProofChecks A (ps n) (InfFormula.imp _ _) :=
      fun n => Classical.choose_spec (ih n)
    exact ⟨InfProof.bigConjIntro _ _ ps, hψ, hf, rfl, hps⟩

private theorem provable_iff_exists_proof (A : InfFormula → Prop) (φ : InfFormula) :
    Provable A φ ↔ ∃ p, ProofChecks A p φ :=
  ⟨proofChecks_of_provable, fun ⟨p, hp⟩ => provable_of_proofChecks p φ hp⟩

private theorem limit_admissibles_sigma1 (I : Type) (Fs : I → InfFormula → Prop)
    (hcomp : ∀ i, IsBarwiseComplete (Fs i))
    (φ : InfFormula) (hmem : ∃ i, Fs i φ) :
    Valid φ ↔ ∃ i p, Fs i φ ∧ ProofChecks (Fs i) p φ := by
  constructor
  · intro hval
    rcases hmem with ⟨i, hi⟩
    have hprov : Provable (Fs i) φ := (hcomp i φ hi).mp hval
    rcases (provable_iff_exists_proof (Fs i) φ).mp hprov with ⟨p, hp⟩
    exact ⟨i, p, hi, hp⟩
  · rintro ⟨i, p, _, hp⟩
    exact provable_sound (provable_of_proofChecks p φ hp)

/-! ### Section 3: First-Order Renaming and Definability Transfer Along Interpretations -/

private def renFO (σ : Nat → Nat) : FOFormula → FOFormula
  | FOFormula.eq i j => FOFormula.eq (σ i) (σ j)
  | FOFormula.mem i j => FOFormula.mem (σ i) (σ j)
  | FOFormula.bot => FOFormula.bot
  | FOFormula.imp φ ψ => FOFormula.imp (renFO σ φ) (renFO σ ψ)
  | FOFormula.all φ => FOFormula.all (renFO (liftRen σ) φ)

private theorem fosat_renFO (M : Struct) (φ : FOFormula) :
    ∀ (σ : Nat → Nat) (ρ : Nat → M.Dom),
      FOSat M ρ (renFO σ φ) ↔ FOSat M (fun i => ρ (σ i)) φ := by
  induction φ with
  | eq i j => intro _ _; rfl
  | mem i j => intro _ _; rfl
  | bot => intro _ _; rfl
  | imp φ ψ ih₁ ih₂ =>
    intro σ ρ
    simp only [renFO, FOSat, ih₁ σ ρ, ih₂ σ ρ]
  | all φ ih =>
    intro σ ρ
    simp only [renFO, FOSat]
    constructor
    · intro h a
      have ha := (ih (liftRen σ) (consEnv a ρ)).mp (h a)
      have heq : (fun i => consEnv a ρ (liftRen σ i)) = consEnv a (fun i => ρ (σ i)) := by
        funext i; cases i <;> rfl
      rw [heq] at ha
      exact ha
    · intro h a
      have ha := h a
      have heq : (fun i => consEnv a ρ (liftRen σ i)) = consEnv a (fun i => ρ (σ i)) := by
        funext i; cases i <;> rfl
      rw [← heq] at ha
      exact (ih (liftRen σ) (consEnv a ρ)).mpr ha

private theorem fosat_closedAt (M : Struct) (φ : FOFormula) :
    ∀ (k : Nat) (ρ₁ ρ₂ : Nat → M.Dom),
      FOClosedAt k φ → (∀ i, i < k → ρ₁ i = ρ₂ i) →
      (FOSat M ρ₁ φ ↔ FOSat M ρ₂ φ) := by
  induction φ with
  | eq i j =>
    intro k ρ₁ ρ₂ ⟨hi, hj⟩ h
    simp only [FOSat, h i hi, h j hj]
  | mem i j =>
    intro k ρ₁ ρ₂ ⟨hi, hj⟩ h
    simp only [FOSat, h i hi, h j hj]
  | bot =>
    intro _ _ _ _ _; rfl
  | imp φ ψ ih₁ ih₂ =>
    intro k ρ₁ ρ₂ ⟨h1, h2⟩ h
    simp only [FOSat, ih₁ k ρ₁ ρ₂ h1 h, ih₂ k ρ₁ ρ₂ h2 h]
  | all φ ih =>
    intro k ρ₁ ρ₂ hcl h
    simp only [FOSat]
    constructor
    · intro hall a
      refine (ih (k + 1) (consEnv a ρ₁) (consEnv a ρ₂) hcl ?_).mp (hall a)
      intro i hi
      cases i with
      | zero => rfl
      | succ m => exact h m (by omega)
    · intro hall a
      refine (ih (k + 1) (consEnv a ρ₁) (consEnv a ρ₂) hcl ?_).mpr (hall a)
      intro i hi
      cases i with
      | zero => rfl
      | succ m => exact h m (by omega)

private def translateFO (domF relF : FOFormula) : FOFormula → FOFormula
  | FOFormula.eq i j => FOFormula.eq i j
  | FOFormula.mem i j => renFO (fun k => match k with | 0 => i | _ => j) relF
  | FOFormula.bot => FOFormula.bot
  | FOFormula.imp φ ψ => FOFormula.imp (translateFO domF relF φ) (translateFO domF relF ψ)
  | FOFormula.all φ =>
      FOFormula.all (FOFormula.imp domF (translateFO domF relF φ))

private theorem translateFO_sat {M N : Struct} (I : Interp M N) (φ : FOFormula) :
    ∀ (ρ : Nat → N.Dom),
      FOSat N ρ φ ↔ FOSat M (fun i => I.map (ρ i)) (translateFO I.domF I.relF φ) := by
  induction φ with
  | eq i j =>
    intro ρ
    simp only [translateFO, FOSat]
    exact ⟨fun h => congrArg I.map h, I.map_inj (ρ i) (ρ j)⟩
  | mem i j =>
    intro ρ
    simp only [translateFO, FOSat]
    rw [fosat_renFO, I.rel_spec (ρ i) (ρ j)]
    refine fosat_closedAt M I.relF 2 _ _ I.rel_closed ?_
    intro k hk
    cases k with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ _ => omega
  | bot =>
    intro _; rfl
  | imp φ ψ ih₁ ih₂ =>
    intro ρ
    simp only [translateFO, FOSat, ih₁ ρ, ih₂ ρ]
  | all φ ih =>
    intro ρ
    simp only [translateFO, FOSat]
    constructor
    · intro hall a ha
      have hdom : FOSat M (consEnv a (fun _ => M.d₀)) I.domF := by
        refine (fosat_closedAt M I.domF 1 (consEnv a (fun i => I.map (ρ i)))
          (consEnv a (fun _ => M.d₀)) I.dom_closed ?_).mp ha
        intro i hi
        cases i with
        | zero => rfl
        | succ _ => omega
      rcases (I.dom_spec a).mpr hdom with ⟨x, hx⟩
      subst hx
      have hsat := (ih (consEnv x ρ)).mp (hall x)
      have heq : (fun i => I.map (consEnv x ρ i)) = consEnv (I.map x) (fun i => I.map (ρ i)) := by
        funext i; cases i <;> rfl
      rw [heq] at hsat
      exact hsat
    · intro hall x
      have hdom0 : FOSat M (consEnv (I.map x) (fun _ => M.d₀)) I.domF :=
        (I.dom_spec (I.map x)).mp ⟨x, rfl⟩
      have hdom : FOSat M (consEnv (I.map x) (fun i => I.map (ρ i))) I.domF := by
        refine (fosat_closedAt M I.domF 1 (consEnv (I.map x) (fun _ => M.d₀))
          (consEnv (I.map x) (fun i => I.map (ρ i))) I.dom_closed ?_).mp hdom0
        intro i hi
        cases i with
        | zero => rfl
        | succ _ => omega
      have hsat := hall (I.map x) hdom
      have heq : (fun i => I.map (consEnv x ρ i)) = consEnv (I.map x) (fun i => I.map (ρ i)) := by
        funext i; cases i <;> rfl
      rw [← heq] at hsat
      exact (ih (consEnv x ρ)).mpr hsat

private def foConj (φ ψ : FOFormula) : FOFormula :=
  FOFormula.imp (FOFormula.imp φ (FOFormula.imp ψ FOFormula.bot)) FOFormula.bot

private theorem fosat_foConj (M : Struct) (ρ : Nat → M.Dom) (φ ψ : FOFormula) :
    FOSat M ρ (foConj φ ψ) ↔ (FOSat M ρ φ ∧ FOSat M ρ ψ) := by
  simp only [foConj, FOSat]
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction (fun h1 => h (fun hp _ => h1 hp))
    · exact Classical.byContradiction (fun h2 => h (fun _ hq => h2 hq))
  · rintro ⟨h1, h2⟩ himp
    exact himp h1 h2

private theorem interp_definability_transfer (M N : Struct) (I : Interp M N) (S : N.Dom → Prop)
    (hdef : IsDefinable N S) :
    IsDefinable M (fun a => ∃ x : N.Dom, I.map x = a ∧ S x) := by
  rcases hdef with ⟨ψ, p, hψ⟩
  refine ⟨foConj I.domF (translateFO I.domF I.relF ψ), fun i => I.map (p i), fun a => ?_⟩
  rw [fosat_foConj]
  constructor
  · rintro ⟨x, hx, hsx⟩
    subst hx
    have hdom0 : FOSat M (consEnv (I.map x) (fun _ => M.d₀)) I.domF :=
      (I.dom_spec (I.map x)).mp ⟨x, rfl⟩
    have hdom : FOSat M (consEnv (I.map x) (fun i => I.map (p i))) I.domF := by
      refine (fosat_closedAt M I.domF 1 _ _ I.dom_closed ?_).mp hdom0
      intro i hi; cases i with | zero => rfl | succ _ => omega
    have htr := (translateFO_sat I ψ (consEnv x p)).mp ((hψ x).mp hsx)
    have heq : (fun i => I.map (consEnv x p i)) = consEnv (I.map x) (fun i => I.map (p i)) := by
      funext i; cases i <;> rfl
    rw [heq] at htr
    exact ⟨hdom, htr⟩
  · rintro ⟨hdom, htr⟩
    have hdom0 : FOSat M (consEnv a (fun _ => M.d₀)) I.domF := by
      refine (fosat_closedAt M I.domF 1 _ _ I.dom_closed ?_).mp hdom
      intro i hi; cases i with | zero => rfl | succ _ => omega
    rcases (I.dom_spec a).mpr hdom0 with ⟨x, hx⟩
    subst hx
    have heq : (fun i => I.map (consEnv x p i)) = consEnv (I.map x) (fun i => I.map (p i)) := by
      funext i; cases i <;> rfl
    rw [← heq] at htr
    exact ⟨x, rfl, (hψ x).mpr ((translateFO_sat I ψ (consEnv x p)).mpr htr)⟩

/-! ### Section 4: Diagonal/Tarski Obstruction and Concrete Definable Separation -/

private def interleaveEnv {α : Type} (p₁ p₂ : Nat → α) : Nat → α :=
  fun n => if n % 2 = 0 then p₁ (n / 2) else p₂ (n / 2)

private theorem validity_undefinable_of_diag
    (M : Struct) (D : DiagSystem M) (A : InfFormula → Prop)
    (infCode : InfFormula → M.Dom) (σ_M : InfFormula)
    (hinf_inj : ∀ φ ψ, infCode φ = infCode ψ → φ = ψ)
    (hA : ∀ ψ : FOFormula, A (InfFormula.imp σ_M (embedFO ψ)))
    (hchar : ∀ ψ : FOFormula, FOSat M (fun _ => M.d₀) ψ ↔ Valid (InfFormula.imp σ_M (embedFO ψ)))
    (hmap : HasDefinableImpCode M D.code infCode σ_M) :
    ¬ IsDefinable M (fun x => ∃ φ, A φ ∧ infCode φ = x ∧ Valid φ) := by
  rintro ⟨vF, p₂, hvF⟩
  rcases hmap with ⟨fF, p₁, hfF⟩
  let p : Nat → M.Dom := interleaveEnv p₁ p₂
  let fF' : FOFormula := renFO (fun i => match i with | 0 => 1 | 1 => 0 | k + 2 => 2 * k + 2) fF
  let vF' : FOFormula := renFO (fun i => match i with | 0 => 0 | k + 1 => 2 * k + 3) vF
  let ψ : FOFormula := FOFormula.all (FOFormula.imp fF' (FOFormula.imp vF' FOFormula.bot))
  rcases D.diag ψ p with ⟨σ, hσ⟩
  have hψ_iff : FOSat M (consEnv (D.code σ) p) ψ ↔
      ¬ (∃ φ, A φ ∧ infCode φ = infCode (InfFormula.imp σ_M (embedFO σ)) ∧ Valid φ) := by
    simp only [ψ, FOSat]
    constructor
    · intro hall hval
      let y₀ := infCode (InfFormula.imp σ_M (embedFO σ))
      have hf1 : FOSat M (consEnv (D.code σ) (consEnv y₀ p₁)) fF :=
        (hfF σ y₀).mp rfl
      have hf2 : FOSat M (consEnv y₀ (consEnv (D.code σ) p)) fF' := by
        dsimp only [fF']
        rw [fosat_renFO]
        have heq : (fun i => consEnv y₀ (consEnv (D.code σ) p)
            (match i with | 0 => 1 | 1 => 0 | k + 2 => 2 * k + 2)) =
            consEnv (D.code σ) (consEnv y₀ p₁) := by
          funext i
          cases i with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => rfl
            | succ k => simp [consEnv, p, interleaveEnv]
        rw [heq]; exact hf1
      have hv1 : FOSat M (consEnv y₀ p₂) vF := (hvF y₀).mp hval
      have hv2 : FOSat M (consEnv y₀ (consEnv (D.code σ) p)) vF' := by
        dsimp only [vF']
        rw [fosat_renFO]
        have heq : (fun i => consEnv y₀ (consEnv (D.code σ) p)
            (match i with | 0 => 0 | k + 1 => 2 * k + 3)) =
            consEnv y₀ p₂ := by
          funext i
          cases i with
          | zero => rfl
          | succ k =>
            simp only [consEnv, p, interleaveEnv]
            have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
            have h2 : (2 * k + 1) / 2 = k := by omega
            rw [if_neg h1, h2]
        rw [heq]; exact hv1
      exact hall y₀ hf2 hv2
    · intro hnot y hf2 hv2
      have hf1 : FOSat M (consEnv (D.code σ) (consEnv y p₁)) fF := by
        dsimp only [fF'] at hf2
        rw [fosat_renFO] at hf2
        have heq : (fun i => consEnv y (consEnv (D.code σ) p)
            (match i with | 0 => 1 | 1 => 0 | k + 2 => 2 * k + 2)) =
            consEnv (D.code σ) (consEnv y p₁) := by
          funext i
          cases i with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => rfl
            | succ k => simp [consEnv, p, interleaveEnv]
        rw [heq] at hf2; exact hf2
      have hy : y = infCode (InfFormula.imp σ_M (embedFO σ)) := (hfF σ y).mpr hf1
      have hv1 : FOSat M (consEnv y p₂) vF := by
        dsimp only [vF'] at hv2
        rw [fosat_renFO] at hv2
        have heq : (fun i => consEnv y (consEnv (D.code σ) p)
            (match i with | 0 => 0 | k + 1 => 2 * k + 3)) =
            consEnv y p₂ := by
          funext i
          cases i with
          | zero => rfl
          | succ k =>
            simp only [consEnv, p, interleaveEnv]
            have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
            have h2 : (2 * k + 1) / 2 = k := by omega
            rw [if_neg h1, h2]
        rw [heq] at hv2; exact hv2
      have hval : ∃ φ, A φ ∧ infCode φ = y ∧ Valid φ := (hvF y).mpr hv1
      rw [hy] at hval
      exact hnot hval
  have hval_iff : (∃ φ, A φ ∧ infCode φ = infCode (InfFormula.imp σ_M (embedFO σ)) ∧ Valid φ) ↔
      Valid (InfFormula.imp σ_M (embedFO σ)) := by
    constructor
    · rintro ⟨φ, _, hcode, hvalid⟩
      have heq := hinf_inj φ (InfFormula.imp σ_M (embedFO σ)) hcode
      subst heq; exact hvalid
    · intro hvalid
      exact ⟨InfFormula.imp σ_M (embedFO σ), hA σ, rfl, hvalid⟩
  have hcontra : FOSat M (fun _ => M.d₀) σ ↔ ¬ FOSat M (fun _ => M.d₀) σ :=
    ⟨fun h _ => (hψ_iff.mp (hσ.mp h)) (hval_iff.mpr ((hchar σ).mp h)),
     fun h => hσ.mpr (hψ_iff.mpr (fun hv => h ((hchar σ).mpr (hval_iff.mp hv))))⟩
  exact (fun h => hcontra.mp h h) (hcontra.mpr (fun h => hcontra.mp h h))

private theorem boolStruct_all_definable (S : boolStruct.Dom → Prop) :
    IsDefinable boolStruct S := by
  by_cases hf : S false
  · by_cases ht : S true
    · refine ⟨FOFormula.eq 0 0, fun _ => false, fun x => ?_⟩
      cases x <;> simp [FOSat, hf, ht]
    · refine ⟨FOFormula.eq 0 1, fun _ => false, fun x => ?_⟩
      cases x <;> simp [FOSat, consEnv, hf, ht]
      rfl
  · by_cases ht : S true
    · refine ⟨FOFormula.eq 0 1, fun _ => true, fun x => ?_⟩
      cases x <;> simp [FOSat, consEnv, hf, ht]
      rfl
    · refine ⟨FOFormula.bot, fun _ => false, fun x => ?_⟩
      cases x <;> simp [FOSat, hf, ht]

end OMA.P_mo_354087

open OMA.P_mo_354087 in
theorem OMA.solution : type_of% @OMA.S_mo_354087.main :=
  ⟨fun _ _ h => provable_sound h,
   fun A φ => provable_iff_exists_proof A φ,
   fun I Fs hc φ hm => limit_admissibles_sigma1 I Fs hc φ hm,
   fun M N I S hd => interp_definability_transfer M N I S hd,
   fun M D A ic σ hinj hA hch hmap => validity_undefinable_of_diag M D A ic σ hinj hA hch hmap,
   boolStruct_all_definable⟩
