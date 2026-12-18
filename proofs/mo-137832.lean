import OMAStatements.S_mo_137832

namespace OMA.S_mo_137832

/-! ### Part 1: Class-Quantifier Hierarchy and Comprehension Equivalences -/

private theorem classRank_le {b : Bool} {n m : Nat} {φ : Form2}
    (h : ClassRank b n φ) (hnm : n ≤ m) : ClassRank b m φ := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ClassRank.mono ih

private theorem exists_isPi1 (φ : Form2) : ∃ n : Nat, IsPi1 n φ := by
  induction φ with
  | eqSet _ _ => exact ⟨0, ClassRank.pred trivial⟩
  | memSet _ _ => exact ⟨0, ClassRank.pred trivial⟩
  | memClass _ _ => exact ⟨0, ClassRank.pred trivial⟩
  | bot => exact ⟨0, ClassRank.pred trivial⟩
  | imp φ ψ ihφ ihψ =>
      rcases ihφ with ⟨n₁, h₁⟩
      rcases ihψ with ⟨n₂, h₂⟩
      let m := max n₁ n₂
      have hm₁ : ClassRank true m φ := classRank_le h₁ (Nat.le_max_left n₁ n₂)
      have hm₂ : ClassRank true m ψ := classRank_le h₂ (Nat.le_max_right n₁ n₂)
      have hφ' : ClassRank (!true) (m + 1) φ := ClassRank.lift hm₁
      have hψ' : ClassRank true (m + 1) ψ := ClassRank.mono hm₂
      exact ⟨m + 1, ClassRank.imp hφ' hψ'⟩
  | allSet φ ih =>
      rcases ih with ⟨n, h⟩
      exact ⟨n, ClassRank.allSet h⟩
  | allClass φ ih =>
      rcases ih with ⟨n, h⟩
      exact ⟨n + 1, ClassRank.allClass (ClassRank.mono h)⟩

private theorem satPi1Comp_mono (n : Nat) (M : Model2) (h : SatPi1Comp (n + 1) M) :
    SatPi1Comp n M := by
  intro φ hφ ρ σ hσ
  exact h φ (ClassRank.mono hφ) ρ σ hσ

private theorem satPi1Comp_iff_satSigma1Comp (n : Nat) (M : Model2) :
    SatPi1Comp n M ↔ SatSigma1Comp n M := by
  constructor
  · intro hPi φ hφ ρ σ hσ
    have hnot : IsPi1 n (notF φ) := ClassRank.imp hφ (ClassRank.pred trivial)
    rcases hPi (notF φ) hnot ρ σ hσ with ⟨Y, hYC, hY⟩
    have hnegC : IsPi1 n (notF (.memClass 0 0)) := ClassRank.pred ⟨trivial, trivial⟩
    have hσ' : ∀ k, M.Classes (consEnv Y σ k) := by
      intro k
      cases k with
      | zero => exact hYC
      | succ k => exact hσ k
    rcases hPi (notF (.memClass 0 0)) hnegC ρ (consEnv Y σ) hσ' with ⟨X, hXC, hX⟩
    refine ⟨X, hXC, fun a => ?_⟩
    have hXa : X a ↔ ¬ Y a := hX a
    have hYa : Y a ↔ ¬ Sat2 M (consEnv a ρ) σ φ := hY a
    constructor
    · intro hx
      exact Classical.byContradiction (fun hns => (hXa.mp hx) (hYa.mpr hns))
    · intro hs
      exact hXa.mpr (fun hy => (hYa.mp hy) hs)
  · intro hSig φ hφ ρ σ hσ
    have hnot : IsSigma1 n (notF φ) := ClassRank.imp hφ (ClassRank.pred trivial)
    rcases hSig (notF φ) hnot ρ σ hσ with ⟨Y, hYC, hY⟩
    have hnegC : IsSigma1 n (notF (.memClass 0 0)) := ClassRank.pred ⟨trivial, trivial⟩
    have hσ' : ∀ k, M.Classes (consEnv Y σ k) := by
      intro k
      cases k with
      | zero => exact hYC
      | succ k => exact hσ k
    rcases hSig (notF (.memClass 0 0)) hnegC ρ (consEnv Y σ) hσ' with ⟨X, hXC, hX⟩
    refine ⟨X, hXC, fun a => ?_⟩
    have hXa : X a ↔ ¬ Y a := hX a
    have hYa : Y a ↔ ¬ Sat2 M (consEnv a ρ) σ φ := hY a
    constructor
    · intro hx
      exact Classical.byContradiction (fun hns => (hXa.mp hx) (hYa.mpr hns))
    · intro hs
      exact hXa.mpr (fun hy => (hYa.mp hy) hs)

private theorem satFullMKComp_iff_forall_pi1 (M : Model2) :
    SatFullMKComp M ↔ ∀ n : Nat, SatPi1Comp n M := by
  constructor
  · intro hFull n φ _ ρ σ hσ
    exact hFull φ ρ σ hσ
  · intro hAll φ ρ σ hσ
    rcases exists_isPi1 φ with ⟨n, hn⟩
    exact hAll n φ hn ρ σ hσ

/-! ### Part 2: Environment Lemmas, Soundness, and Fragment Compactness -/

private def insertEnv {α : Type} (c : Nat) (a : α) (env : Nat → α) : Nat → α :=
  fun i => if i < c then env i else if i = c then a else env (i - 1)

private theorem insertEnv_zero {α : Type} (a : α) (env : Nat → α) :
    insertEnv 0 a env = consEnv a env := by
  funext i
  cases i with
  | zero => rfl
  | succ k => rfl

private theorem insertEnv_succ_cons {α : Type} (c : Nat) (a b : α) (env : Nat → α) :
    insertEnv (c + 1) a (consEnv b env) = consEnv b (insertEnv c a env) := by
  funext i
  cases i with
  | zero => rfl
  | succ k =>
      dsimp only [insertEnv, consEnv]
      by_cases hk : k < c
      · have h1 : k + 1 < c + 1 := Nat.succ_lt_succ hk
        rw [if_pos h1, if_pos hk]
      · have h1 : ¬ (k + 1 < c + 1) := fun h => hk (Nat.lt_of_succ_lt_succ h)
        by_cases he : k = c
        · have h2 : k + 1 = c + 1 := congrArg Nat.succ he
          rw [if_neg h1, if_pos h2, if_neg hk, if_pos he]
        · have h2 : ¬ (k + 1 = c + 1) := fun h => he (Nat.succ.inj h)
          rw [if_neg h1, if_neg h2, if_neg hk, if_neg he]
          cases k with
          | zero =>
              exfalso
              cases c with
              | zero => exact he rfl
              | succ c' => exact hk (Nat.zero_lt_succ c')
          | succ k' => rfl

private theorem insertEnv_lift_lookup {α : Type} (c : Nat) (a : α) (env : Nat → α) (i : Nat) :
    insertEnv c a env (if i < c then i else i + 1) = env i := by
  dsimp only [insertEnv]
  by_cases h : i < c
  · rw [if_pos h, if_pos h]
  · have h1 : ¬ (i + 1 < c) := fun hlt => h (Nat.lt_trans (Nat.lt_succ_self i) hlt)
    have h2 : ¬ (i + 1 = c) := fun heq => h (by rw [← heq]; exact Nat.lt_succ_self i)
    rw [if_neg h, if_neg h1, if_neg h2, Nat.add_sub_cancel]

private theorem sat2_liftSet (M : Model2) (φ : Form2) :
    ∀ (c : Nat) (a : M.SetDom) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)),
      Sat2 M (insertEnv c a ρ) σ (liftSet c φ) ↔ Sat2 M ρ σ φ := by
  induction φ with
  | eqSet i j =>
      intro c a ρ σ
      simp only [liftSet, Sat2, insertEnv_lift_lookup]
  | memSet i j =>
      intro c a ρ σ
      simp only [liftSet, Sat2, insertEnv_lift_lookup]
  | memClass i k =>
      intro c a ρ σ
      simp only [liftSet, Sat2, insertEnv_lift_lookup]
  | bot =>
      intro _ _ _ _
      exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      intro c a ρ σ
      simp only [liftSet, Sat2, ihφ, ihψ]
  | allSet φ ih =>
      intro c a ρ σ
      simp only [liftSet, Sat2]
      constructor
      · intro h b
        have hb := h b
        rw [← insertEnv_succ_cons] at hb
        exact (ih (c + 1) a (consEnv b ρ) σ).mp hb
      · intro h b
        rw [← insertEnv_succ_cons]
        exact (ih (c + 1) a (consEnv b ρ) σ).mpr (h b)
  | allClass φ ih =>
      intro c a ρ σ
      simp only [liftSet, Sat2]
      constructor
      · intro h X hX
        exact (ih c a ρ (consEnv X σ)).mp (h X hX)
      · intro h X hX
        exact (ih c a ρ (consEnv X σ)).mpr (h X hX)

private theorem sat2_liftClass (M : Model2) (φ : Form2) :
    ∀ (c : Nat) (X : M.SetDom → Prop) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)),
      Sat2 M ρ (insertEnv c X σ) (liftClass c φ) ↔ Sat2 M ρ σ φ := by
  induction φ with
  | eqSet _ _ => intro _ _ _ _; exact Iff.rfl
  | memSet _ _ => intro _ _ _ _; exact Iff.rfl
  | memClass i k =>
      intro c X ρ σ
      simp only [liftClass, Sat2, insertEnv_lift_lookup]
  | bot => intro _ _ _ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      intro c X ρ σ
      simp only [liftClass, Sat2, ihφ, ihψ]
  | allSet φ ih =>
      intro c X ρ σ
      simp only [liftClass, Sat2]
      constructor
      · intro h b
        exact (ih c X (consEnv b ρ) σ).mp (h b)
      · intro h b
        exact (ih c X (consEnv b ρ) σ).mpr (h b)
  | allClass φ ih =>
      intro c X ρ σ
      simp only [liftClass, Sat2]
      constructor
      · intro h Y hY
        have h' := h Y hY
        rw [← insertEnv_succ_cons] at h'
        exact (ih (c + 1) X ρ (consEnv Y σ)).mp h'
      · intro h Y hY
        rw [← insertEnv_succ_cons]
        exact (ih (c + 1) X ρ (consEnv Y σ)).mpr (h Y hY)

private theorem insertEnv_subst_lookup {α : Type} (c t : Nat) (env : Nat → α) (i : Nat) :
    env (if i < c then i else if i = c then t + c else i - 1) =
      insertEnv c (env (t + c)) env i := by
  dsimp only [insertEnv]
  split
  · rfl
  · split
    · rfl
    · rfl

private theorem sat2_substSetVar (M : Model2) (φ : Form2) :
    ∀ (c t : Nat) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)),
      Sat2 M ρ σ (substSetVar c t φ) ↔ Sat2 M (insertEnv c (ρ (t + c)) ρ) σ φ := by
  induction φ with
  | eqSet i j =>
      intro c t ρ σ
      dsimp only [substSetVar, Sat2]
      rw [insertEnv_subst_lookup c t ρ i, insertEnv_subst_lookup c t ρ j]
  | memSet i j =>
      intro c t ρ σ
      dsimp only [substSetVar, Sat2]
      rw [insertEnv_subst_lookup c t ρ i, insertEnv_subst_lookup c t ρ j]
  | memClass i k =>
      intro c t ρ σ
      dsimp only [substSetVar, Sat2]
      rw [insertEnv_subst_lookup c t ρ i]
  | bot => intro _ _ _ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      intro c t ρ σ
      simp only [substSetVar, Sat2, ihφ, ihψ]
  | allSet φ ih =>
      intro c t ρ σ
      simp only [substSetVar, Sat2]
      constructor
      · intro h b
        have hb := (ih (c + 1) t (consEnv b ρ) σ).mp (h b)
        have hlu : consEnv b ρ (t + (c + 1)) = ρ (t + c) := by
          rw [Nat.add_succ]
          rfl
        rw [hlu, insertEnv_succ_cons] at hb
        exact hb
      · intro h b
        have hb := h b
        have hlu : consEnv b ρ (t + (c + 1)) = ρ (t + c) := by
          rw [Nat.add_succ]
          rfl
        rw [← insertEnv_succ_cons, ← hlu] at hb
        exact (ih (c + 1) t (consEnv b ρ) σ).mpr hb
  | allClass φ ih =>
      intro c t ρ σ
      simp only [substSetVar, Sat2]
      constructor
      · intro h X hX
        exact (ih c t ρ (consEnv X σ)).mp (h X hX)
      · intro h X hX
        exact (ih c t ρ (consEnv X σ)).mpr (h X hX)

private theorem sat2_substClassVar (M : Model2) (φ : Form2) :
    ∀ (c k : Nat) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)),
      Sat2 M ρ σ (substClassVar c k φ) ↔ Sat2 M ρ (insertEnv c (σ (k + c)) σ) φ := by
  induction φ with
  | eqSet _ _ => intro _ _ _ _; exact Iff.rfl
  | memSet _ _ => intro _ _ _ _; exact Iff.rfl
  | memClass i m =>
      intro c k ρ σ
      dsimp only [substClassVar, Sat2]
      rw [insertEnv_subst_lookup c k σ m]
  | bot => intro _ _ _ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      intro c k ρ σ
      simp only [substClassVar, Sat2, ihφ, ihψ]
  | allSet φ ih =>
      intro c k ρ σ
      simp only [substClassVar, Sat2]
      constructor
      · intro h b
        exact (ih c k (consEnv b ρ) σ).mp (h b)
      · intro h b
        exact (ih c k (consEnv b ρ) σ).mpr (h b)
  | allClass φ ih =>
      intro c k ρ σ
      simp only [substClassVar, Sat2]
      constructor
      · intro h X hX
        have h' := (ih (c + 1) k ρ (consEnv X σ)).mp (h X hX)
        have hlu : consEnv X σ (k + (c + 1)) = σ (k + c) := by
          rw [Nat.add_succ]
          rfl
        rw [hlu, insertEnv_succ_cons] at h'
        exact h'
      · intro h X hX
        have h' := h X hX
        have hlu : consEnv X σ (k + (c + 1)) = σ (k + c) := by
          rw [Nat.add_succ]
          rfl
        rw [← insertEnv_succ_cons, ← hlu] at h'
        exact (ih (c + 1) k ρ (consEnv X σ)).mpr h'

private theorem sat2_andF (M : Model2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)) (φ ψ : Form2) :
    Sat2 M ρ σ (andF φ ψ) ↔ (Sat2 M ρ σ φ ∧ Sat2 M ρ σ ψ) := by
  dsimp only [andF, notF, Sat2]
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction (fun hn => h (fun hp _ => hn hp))
    · exact Classical.byContradiction (fun hn => h (fun _ hq => hn hq))
  · rintro ⟨hp, hq⟩ hf
    exact hf hp hq

private theorem sat2_orF (M : Model2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)) (φ ψ : Form2) :
    Sat2 M ρ σ (orF φ ψ) ↔ (Sat2 M ρ σ φ ∨ Sat2 M ρ σ ψ) := by
  dsimp only [orF, notF, Sat2]
  constructor
  · intro h
    by_cases hp : Sat2 M ρ σ φ
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · rintro (hp | hq) hnp
    · exact False.elim (hnp hp)
    · exact hq

private theorem sat2_iffF (M : Model2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)) (φ ψ : Form2) :
    Sat2 M ρ σ (iffF φ ψ) ↔ (Sat2 M ρ σ φ ↔ Sat2 M ρ σ ψ) := by
  rw [iffF, sat2_andF]
  dsimp only [Sat2]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private theorem sat2_exSetF (M : Model2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)) (φ : Form2) :
    Sat2 M ρ σ (exSetF φ) ↔ ∃ a : M.SetDom, Sat2 M (consEnv a ρ) σ φ := by
  dsimp only [exSetF, notF, Sat2]
  constructor
  · intro h
    exact Classical.byContradiction (fun hne => h (fun a ha => hne ⟨a, ha⟩))
  · rintro ⟨a, ha⟩ hall
    exact hall a ha

private theorem sat2_exClassF (M : Model2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)) (φ : Form2) :
    Sat2 M ρ σ (exClassF φ) ↔ ∃ X : M.SetDom → Prop, M.Classes X ∧ Sat2 M ρ (consEnv X σ) φ := by
  dsimp only [exClassF, notF, Sat2]
  constructor
  · intro h
    exact Classical.byContradiction (fun hne => h (fun X hX hsat => hne ⟨X, hX, hsat⟩))
  · rintro ⟨X, hX, hsat⟩ hall
    exact hall X hX hsat

private theorem prov2_sound (n : Nat) (M : Model2)
    (hBase : ∀ φ, BaseSetAxioms φ → Valid2 M φ)
    (hComp : SatPi1Comp n M) :
    ∀ φ, Prov2 (Pi1MKAxioms n) φ → Valid2 M φ := by
  intro φ hProv
  induction hProv with
  | ax hax =>
      rcases hax with hb | ⟨ψ, hψ, rfl⟩
      · exact hBase _ hb
      · intro ρ σ hσ
        rw [compAxiom, sat2_exClassF]
        rcases hComp ψ hψ ρ σ hσ with ⟨X, hXC, hX⟩
        refine ⟨X, hXC, ?_⟩
        intro a
        rw [sat2_iffF]
        have hlift : Sat2 M (consEnv a ρ) (consEnv X σ) (liftClass 0 ψ) ↔ Sat2 M (consEnv a ρ) σ ψ := by
          rw [← insertEnv_zero X σ]
          exact sat2_liftClass M ψ 0 X (consEnv a ρ) σ
        rw [hlift]
        exact hX a
  | k =>
      intro ρ σ _ hp _
      exact hp
  | s =>
      intro ρ σ _ h1 h2 hp
      exact h1 hp (h2 hp)
  | dne =>
      intro ρ σ _ hnn
      exact Classical.byContradiction hnn
  | mp _ _ ih1 ih2 =>
      intro ρ σ hσ
      exact ih1 ρ σ hσ (ih2 ρ σ hσ)
  | @setInst φ t =>
      intro ρ σ _ hall
      rw [sat2_substSetVar, Nat.add_zero, insertEnv_zero]
      exact hall (ρ t)
  | @setGen φ ψ _ ih =>
      intro ρ σ hσ hφ a
      have hlift : Sat2 M (consEnv a ρ) σ (liftSet 0 φ) := by
        rw [← insertEnv_zero]
        exact (sat2_liftSet M φ 0 a ρ σ).mpr hφ
      exact ih (consEnv a ρ) σ hσ hlift
  | @classInst φ k =>
      intro ρ σ hσ hall
      rw [sat2_substClassVar, Nat.add_zero, insertEnv_zero]
      exact hall (σ k) (hσ k)
  | @classGen φ ψ _ ih =>
      intro ρ σ hσ hφ X hX
      have hlift : Sat2 M ρ (consEnv X σ) (liftClass 0 φ) := by
        rw [← insertEnv_zero]
        exact (sat2_liftClass M φ 0 X ρ σ).mpr hφ
      have hσ' : ∀ k, M.Classes (consEnv X σ k) := by
        intro k
        cases k with
        | zero => exact hX
        | succ k => exact hσ k
      exact ih ρ (consEnv X σ) hσ' hlift

private theorem prov2_mono {Γ₁ Γ₂ : Form2 → Prop} (hsub : ∀ φ, Γ₁ φ → Γ₂ φ) {φ : Form2}
    (h : Prov2 Γ₁ φ) : Prov2 Γ₂ φ := by
  induction h with
  | ax hax => exact Prov2.ax (hsub _ hax)
  | k => exact Prov2.k
  | s => exact Prov2.s
  | dne => exact Prov2.dne
  | mp _ _ ih1 ih2 => exact Prov2.mp ih1 ih2
  | setInst => exact Prov2.setInst
  | setGen _ ih => exact Prov2.setGen ih
  | classInst => exact Prov2.classInst
  | classGen _ ih => exact Prov2.classGen ih

private theorem pi1MKAxioms_le {n m : Nat} (hnm : n ≤ m) :
    ∀ φ, Pi1MKAxioms n φ → Pi1MKAxioms m φ := by
  intro φ h
  rcases h with hb | ⟨ψ, hψ, rfl⟩
  · exact Or.inl hb
  · exact Or.inr ⟨ψ, classRank_le hψ hnm, rfl⟩

private theorem prov2_mk_iff_exists_pi1 (φ : Form2) :
    Prov2 MKAxioms φ ↔ ∃ n : Nat, Prov2 (Pi1MKAxioms n) φ := by
  constructor
  · intro h
    induction h with
    | ax hax =>
        rcases hax with hb | ⟨ψ, rfl⟩
        · exact ⟨0, Prov2.ax (Or.inl hb)⟩
        · rcases exists_isPi1 ψ with ⟨n, hn⟩
          exact ⟨n, Prov2.ax (Or.inr ⟨ψ, hn, rfl⟩)⟩
    | k => exact ⟨0, Prov2.k⟩
    | s => exact ⟨0, Prov2.s⟩
    | dne => exact ⟨0, Prov2.dne⟩
    | mp _ _ ih1 ih2 =>
        rcases ih1 with ⟨n₁, h₁⟩
        rcases ih2 with ⟨n₂, h₂⟩
        have h₁' := prov2_mono (pi1MKAxioms_le (Nat.le_max_left n₁ n₂)) h₁
        have h₂' := prov2_mono (pi1MKAxioms_le (Nat.le_max_right n₁ n₂)) h₂
        exact ⟨max n₁ n₂, Prov2.mp h₁' h₂'⟩
    | setInst => exact ⟨0, Prov2.setInst⟩
    | setGen _ ih =>
        rcases ih with ⟨n, hn⟩
        exact ⟨n, Prov2.setGen hn⟩
    | classInst => exact ⟨0, Prov2.classInst⟩
    | classGen _ ih =>
        rcases ih with ⟨n, hn⟩
        exact ⟨n, Prov2.classGen hn⟩
  · rintro ⟨n, hn⟩
    refine prov2_mono ?_ hn
    intro ψ hψ
    rcases hψ with hb | ⟨χ, _, rfl⟩
    · exact Or.inl hb
    · exact Or.inr ⟨χ, rfl⟩

/-! ### Part 3: Concrete Full Model `VOmegaFull` and Consistency -/

private theorem nat_lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_lt_two_pow n
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      omega

private theorem testBit_true_lt {y x : Nat} (h : y.testBit x = true) : x < y := by
  have hge : 2 ^ x ≤ y := by
    have hdiv : y / 2 ^ x ≠ 0 := by
      intro hz
      have : y.testBit x = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hz]
        rfl
      rw [h] at this
      exact Bool.noConfusion this
    exact Nat.le_of_not_lt (fun hlt => hdiv (Nat.div_eq_of_lt hlt))
  exact Nat.lt_of_lt_of_le (nat_lt_two_pow x) hge

private theorem testBit_eq_of_iff {x y : Nat}
    (h : ∀ z : Nat, x.testBit z = true ↔ y.testBit z = true) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro z
  cases hx : x.testBit z <;> cases hy : y.testBit z
  · rfl
  · exfalso
    have := (h z).mpr hy
    rw [hx] at this
    exact Bool.noConfusion this
  · exfalso
    have := (h z).mp hx
    rw [hy] at this
    exact Bool.noConfusion this
  · rfl

private theorem testBit_one_shiftLeft (a z : Nat) :
    ((1 <<< a).testBit z = true) ↔ z = a := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ z
  · have hge : (decide (a ≤ z)) = true := decide_eq_true h
    rw [hge, Bool.true_and]
    cases hd : z - a with
    | zero =>
        have hza : z = a := by omega
        subst hza
        exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k =>
        have hne : z ≠ a := by omega
        have h1 : (1 : Nat).testBit (k + 1) = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have h2 : 1 < 2 ^ (k + 1) := by
            have := nat_lt_two_pow (k + 1)
            omega
          rw [Nat.div_eq_of_lt h2]
          rfl
        rw [h1]
        exact ⟨fun hf => Bool.noConfusion hf, fun he => False.elim (hne he)⟩
  · have hge : (decide (a ≤ z)) = false := decide_eq_false h
    rw [hge, Bool.false_and]
    exact ⟨fun hf => Bool.noConfusion hf, fun he => False.elim (h (by omega))⟩

private def bitUnionAux (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let rest := bitUnionAux a k
      if a.testBit k = true then rest ||| k else rest

private theorem bitUnionAux_testBit (a : Nat) :
    ∀ k z : Nat, (bitUnionAux a k).testBit z = true ↔
      ∃ b : Nat, b < k ∧ a.testBit b = true ∧ b.testBit z = true := by
  intro k
  induction k with
  | zero =>
      intro z
      simp only [bitUnionAux, Nat.zero_testBit]
      exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hlt, _, _⟩ => False.elim (Nat.not_lt_zero _ hlt)⟩
  | succ k ih =>
      intro z
      dsimp only [bitUnionAux]
      by_cases hk : a.testBit k = true
      · rw [if_pos hk, Nat.testBit_or, Bool.or_eq_true, ih z]
        constructor
        · rintro (⟨b, hb, hab, hbz⟩ | hkz)
          · exact ⟨b, Nat.lt_succ_of_lt hb, hab, hbz⟩
          · exact ⟨k, Nat.lt_succ_self k, hk, hkz⟩
        · rintro ⟨b, hb, hab, hbz⟩
          by_cases hbk : b < k
          · exact Or.inl ⟨b, hbk, hab, hbz⟩
          · have heq : b = k := by omega
            subst heq
            exact Or.inr hbz
      · rw [if_neg hk, ih z]
        constructor
        · rintro ⟨b, hb, hab, hbz⟩
          exact ⟨b, Nat.lt_succ_of_lt hb, hab, hbz⟩
        · rintro ⟨b, hb, hab, hbz⟩
          have hne : b ≠ k := fun heq => hk (heq ▸ hab)
          exact ⟨b, by omega, hab, hbz⟩

private theorem subset_le_of_testBit {z a : Nat}
    (h : ∀ w : Nat, z.testBit w = true → a.testBit w = true) : z ≤ a := by
  have hor : z ||| a = a := by
    apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.testBit_or]
    cases hz : z.testBit w
    · simp
    · rw [h w hz]
      rfl
  have hle : ∀ n m : Nat, n ≤ n ||| m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro m
        by_cases hn : n = 0
        · subst hn; exact Nat.zero_le _
        · have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
          have hrec := ih (n / 2) hdiv (m / 2)
          have hor_div : (n ||| m) / 2 = n / 2 ||| m / 2 := by
            apply Nat.eq_of_testBit_eq
            intro k
            have hdiv2 : ∀ x : Nat, (x / 2).testBit k = x.testBit (1 + k) := fun x => by
              rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
            rw [Nat.testBit_or, hdiv2, hdiv2, hdiv2, Nat.testBit_or]
          have hor_mod : n % 2 ≤ (n ||| m) % 2 := by
            by_cases hodd : n % 2 = 0
            · omega
            · have hn1 : n % 2 = 1 := by omega
              have hnt : n.testBit 0 = true := by
                rw [Nat.testBit_zero]
                exact decide_eq_true hn1
              have hor0 : (n ||| m).testBit 0 = true := by
                rw [Nat.testBit_or, hnt, Bool.true_or]
              rw [Nat.testBit_zero] at hor0
              have hnm1 : (n ||| m) % 2 = 1 := of_decide_eq_true hor0
              omega
          omega
  have := hle z a
  rw [hor] at this
  exact this

private def bitPowerAux (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let rest := bitPowerAux a k
      if (k &&& a) = k then rest ||| (1 <<< k) else rest

private theorem and_eq_self_iff_subset (z a : Nat) :
    (z &&& a) = z ↔ ∀ w : Nat, z.testBit w = true → a.testBit w = true := by
  constructor
  · intro h w hzw
    have := congrArg (fun n => n.testBit w) h
    rw [Nat.testBit_and, hzw, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.testBit_and]
    cases hz : z.testBit w
    · rfl
    · rw [h w hz]
      rfl

private theorem bitPowerAux_testBit (a : Nat) :
    ∀ k z : Nat, (bitPowerAux a k).testBit z = true ↔
      z < k ∧ ∀ w : Nat, z.testBit w = true → a.testBit w = true := by
  intro k
  induction k with
  | zero =>
      intro z
      simp only [bitPowerAux, Nat.zero_testBit]
      exact ⟨fun h => Bool.noConfusion h, fun ⟨hlt, _⟩ => False.elim (Nat.not_lt_zero _ hlt)⟩
  | succ k ih =>
      intro z
      dsimp only [bitPowerAux]
      by_cases hk : (k &&& a) = k
      · rw [if_pos hk, Nat.testBit_or, Bool.or_eq_true, ih z, testBit_one_shiftLeft]
        constructor
        · rintro (⟨hlt, hsub⟩ | heq)
          · exact ⟨Nat.lt_succ_of_lt hlt, hsub⟩
          · rw [heq]
            exact ⟨Nat.lt_succ_self k, (and_eq_self_iff_subset k a).mp hk⟩
        · rintro ⟨hlt, hsub⟩
          by_cases hzk : z < k
          · exact Or.inl ⟨hzk, hsub⟩
          · exact Or.inr (by omega)
      · rw [if_neg hk, ih z]
        constructor
        · rintro ⟨hlt, hsub⟩
          exact ⟨Nat.lt_succ_of_lt hlt, hsub⟩
        · rintro ⟨hlt, hsub⟩
          have hne : z ≠ k := fun heq => hk ((and_eq_self_iff_subset k a).mpr (heq ▸ hsub))
          exact ⟨by omega, hsub⟩

private theorem nat_exists_min (P : Nat → Prop) :
    ∀ y : Nat, P y → ∃ m : Nat, P m ∧ ∀ z : Nat, z < m → ¬ P z := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
      intro hy
      by_cases hlt : ∃ z : Nat, z < y ∧ P z
      · rcases hlt with ⟨z, hzy, hz⟩
        exact ih z hzy hz
      · exact ⟨y, hy, fun z hzy hz => hlt ⟨z, hzy, hz⟩⟩

private theorem vOmegaFull_baseAxioms :
    ∀ φ, BaseSetAxioms φ → Valid2 VOmegaFull φ := by
  intro φ hφ ρ σ _
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · -- axExt
    intro x y hxy
    apply testBit_eq_of_iff
    intro z
    exact (sat2_iffF VOmegaFull (consEnv z (consEnv y (consEnv x ρ))) σ (.memSet 0 2) (.memSet 0 1)).mp (hxy z)
  · -- axEmpty
    rw [axEmpty, sat2_exSetF]
    refine ⟨(0 : Nat), fun (z : Nat) hz => ?_⟩
    have hz' : Nat.testBit 0 z = true := hz
    rw [Nat.zero_testBit] at hz'
    exact Bool.noConfusion hz'
  · -- axPair
    intro (x : Nat) (y : Nat)
    rw [sat2_exSetF]
    refine ⟨((1 <<< x) ||| (1 <<< y) : Nat), fun (z : Nat) => ?_⟩
    rw [sat2_iffF, sat2_orF]
    change (((1 <<< x) ||| (1 <<< y)).testBit z = true) ↔ (z = x ∨ z = y)
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, testBit_one_shiftLeft]
  · -- axUnion
    intro (a : Nat)
    rw [sat2_exSetF]
    refine ⟨(bitUnionAux a a : Nat), fun (z : Nat) => ?_⟩
    rw [sat2_iffF, sat2_exSetF]
    change (bitUnionAux a a).testBit z = true ↔
      ∃ b : Nat, Sat2 VOmegaFull (consEnv b (consEnv z (consEnv (bitUnionAux a a) (consEnv a ρ)))) σ
        (andF (.memSet 0 3) (.memSet 1 0))
    rw [bitUnionAux_testBit]
    constructor
    · rintro ⟨b, _, hab, hbz⟩
      refine ⟨b, ?_⟩
      rw [sat2_andF]
      exact ⟨hab, hbz⟩
    · rintro ⟨b, hb⟩
      rw [sat2_andF] at hb
      exact ⟨b, testBit_true_lt hb.1, hb.1, hb.2⟩
  · -- axPower
    intro (a : Nat)
    rw [sat2_exSetF]
    refine ⟨(bitPowerAux a (a + 1) : Nat), fun (z : Nat) => ?_⟩
    rw [sat2_iffF]
    change (bitPowerAux a (a + 1)).testBit z = true ↔
      ∀ w : Nat, z.testBit w = true → a.testBit w = true
    rw [bitPowerAux_testBit]
    constructor
    · rintro ⟨_, hsub⟩
      exact hsub
    · intro hsub
      exact ⟨Nat.lt_succ_of_le (subset_le_of_testBit hsub), hsub⟩
  · -- axClassFound
    intro X _ hne
    rw [sat2_exSetF] at hne
    rcases hne with ⟨y₀, hy₀⟩
    rw [sat2_exSetF]
    rcases nat_exists_min X y₀ hy₀ with ⟨m, hm, hmin⟩
    refine ⟨m, ?_⟩
    rw [sat2_andF]
    refine ⟨hm, fun z hz hXz => hmin z (testBit_true_lt hz) hXz⟩

private theorem vOmegaFull_fullMKComp : SatFullMKComp VOmegaFull := by
  intro φ ρ σ _
  exact ⟨fun a => Sat2 VOmegaFull (consEnv a ρ) σ φ, trivial, fun _ => Iff.rfl⟩

private theorem pi1MK_consistent (n : Nat) : ¬ Prov2 (Pi1MKAxioms n) .bot := by
  intro h
  have hval := prov2_sound n VOmegaFull vOmegaFull_baseAxioms
    ((satFullMKComp_iff_forall_pi1 VOmegaFull).mp vOmegaFull_fullMKComp n) .bot h
  exact hval (fun _ => (0 : Nat)) (fun _ _ => True) (fun _ => trivial)

private theorem mk_consistent : ¬ Prov2 MKAxioms .bot := by
  intro h
  rcases (prov2_mk_iff_exists_pi1 .bot).mp h with ⟨n, hn⟩
  exact pi1MK_consistent n hn

/-! ### Part 4: Strict Separation of `Π¹_0`-Comprehension from `Π¹_1`-Comprehension -/

private theorem evenPi1Form_isPi1 : IsPi1 1 evenPi1Form := by
  apply ClassRank.allClass
  apply ClassRank.pred
  simp only [andF, notF, exSetF, IsPredicative]
  trivial

private theorem classRank_zero_predicative {b : Bool} {φ : Form2} (h : ClassRank b 0 φ) :
    IsPredicative φ := by
  generalize hn : (0 : Nat) = n at h
  induction h with
  | pred hp => exact hp
  | mono _ _ => exact Nat.noConfusion hn
  | lift _ _ => exact Nat.noConfusion hn
  | imp _ _ ih1 ih2 => exact ⟨ih1 hn, ih2 hn⟩
  | allSet _ ih => exact ih hn
  | allClass _ _ => exact Nat.noConfusion hn

private def qDepth : Form2 → Nat
  | .eqSet _ _ => 0
  | .memSet _ _ => 0
  | .memClass _ _ => 0
  | .bot => 0
  | .imp φ ψ => max (qDepth φ) (qDepth ψ)
  | .allSet φ => qDepth φ + 1
  | .allClass φ => qDepth φ + 1

private def setVarBound : Form2 → Nat
  | .eqSet i j => max (i + 1) (j + 1)
  | .memSet i j => max (i + 1) (j + 1)
  | .memClass i _ => i + 1
  | .bot => 0
  | .imp φ ψ => max (setVarBound φ) (setVarBound ψ)
  | .allSet φ => setVarBound φ - 1
  | .allClass φ => setVarBound φ

private def classVarBound : Form2 → Nat
  | .eqSet _ _ => 0
  | .memSet _ _ => 0
  | .memClass _ k => k + 1
  | .bot => 0
  | .imp φ ψ => max (classVarBound φ) (classVarBound ψ)
  | .allSet φ => classVarBound φ
  | .allClass φ => classVarBound φ - 1

private def maxOver (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => max (ρ m) (maxOver ρ m)

private theorem le_maxOver (ρ : Nat → Nat) : ∀ {m i : Nat}, i < m → ρ i ≤ maxOver ρ m
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | m + 1, i, h => by
      dsimp only [maxOver]
      by_cases him : i = m
      · subst him
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxOver ρ (by omega)) (Nat.le_max_right _ _)

private theorem exists_common_threshold (σ : Nat → (Nat → Prop))
    (hσ : ∀ k, succFinCofinModel.Classes (σ k)) :
    ∀ C : Nat, ∃ T : Nat, ∀ c : Nat, c < C → ∀ x y : Nat, T ≤ x → T ≤ y → (σ c x ↔ σ c y) := by
  intro C
  induction C with
  | zero => exact ⟨0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ C ih =>
      rcases ih with ⟨T₁, hT₁⟩
      rcases hσ C with ⟨T₂, hfin⟩ | ⟨T₂, hcof⟩
      · refine ⟨max T₁ T₂, fun c hc x y hx hy => ?_⟩
        by_cases hlt : c < C
        · exact hT₁ c hlt x y (Nat.le_trans (Nat.le_max_left _ _) hx)
            (Nat.le_trans (Nat.le_max_left _ _) hy)
        · have heq : c = C := by omega
          rw [heq]
          have hx' : ¬ σ C x := hfin x (Nat.le_trans (Nat.le_max_right _ _) hx)
          have hy' : ¬ σ C y := hfin y (Nat.le_trans (Nat.le_max_right _ _) hy)
          exact ⟨fun h => False.elim (hx' h), fun h => False.elim (hy' h)⟩
      · refine ⟨max T₁ T₂, fun c hc x y hx hy => ?_⟩
        by_cases hlt : c < C
        · exact hT₁ c hlt x y (Nat.le_trans (Nat.le_max_left _ _) hx)
            (Nat.le_trans (Nat.le_max_left _ _) hy)
        · have heq : c = C := by omega
          rw [heq]
          have hx' : σ C x := hcof x (Nat.le_trans (Nat.le_max_right _ _) hx)
          have hy' : σ C y := hcof y (Nat.le_trans (Nat.le_max_right _ _) hy)
          exact ⟨fun _ => hy', fun _ => hx'⟩

private def EFRel (k T M : Nat) (ρ₁ ρ₂ : Nat → Nat) : Prop :=
  (∀ i : Nat, i < M → (ρ₁ i < T + 2 ^ k ↔ ρ₂ i < T + 2 ^ k) ∧ (ρ₁ i < T + 2 ^ k → ρ₁ i = ρ₂ i)) ∧
  (∀ i j : Nat, i < M → j < M →
    ((ρ₁ i ≤ ρ₁ j + 2 ^ k ∧ ρ₁ j ≤ ρ₁ i + 2 ^ k) → ρ₁ i + ρ₂ j = ρ₂ i + ρ₁ j) ∧
    ((ρ₂ i ≤ ρ₂ j + 2 ^ k ∧ ρ₂ j ≤ ρ₂ i + 2 ^ k) → ρ₁ i + ρ₂ j = ρ₂ i + ρ₁ j))

private theorem efRel_mono {k₁ k₂ T M₁ M₂ : Nat} {ρ₁ ρ₂ : Nat → Nat}
    (hk : k₁ ≤ k₂) (hM : M₁ ≤ M₂) (h : EFRel k₂ T M₂ ρ₁ ρ₂) :
    EFRel k₁ T M₁ ρ₁ ρ₂ := by
  have hpow : 2 ^ k₁ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) hk
  refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
  · rcases h.1 i (Nat.lt_of_lt_of_le hi hM) with ⟨hiff, heq⟩
    constructor
    · constructor
      · intro h1
        have h12 : ρ₁ i < T + 2 ^ k₂ := by omega
        rw [← heq h12]
        exact h1
      · intro h2
        have h22 : ρ₂ i < T + 2 ^ k₂ := by omega
        have h12 : ρ₁ i < T + 2 ^ k₂ := hiff.mpr h22
        rw [heq h12]
        exact h2
    · intro h1
      exact heq (by omega)
  · rcases h.2 i j (Nat.lt_of_lt_of_le hi hM) (Nat.lt_of_lt_of_le hj hM) with ⟨h1, h2⟩
    exact ⟨fun ⟨a, b⟩ => h1 ⟨by omega, by omega⟩, fun ⟨a, b⟩ => h2 ⟨by omega, by omega⟩⟩

private theorem efRel_symm {k T M : Nat} {ρ₁ ρ₂ : Nat → Nat} (h : EFRel k T M ρ₁ ρ₂) :
    EFRel k T M ρ₂ ρ₁ := by
  refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
  · rcases h.1 i hi with ⟨hiff, heq⟩
    exact ⟨hiff.symm, fun h2 => (heq (hiff.mpr h2)).symm⟩
  · rcases h.2 i j hi hj with ⟨h1, h2⟩
    exact ⟨fun ha => by have := h2 ha; omega, fun ha => by have := h1 ha; omega⟩

private theorem efRel_step {k T M : Nat} {ρ₁ ρ₂ : Nat → Nat}
    (h : EFRel (k + 1) T M ρ₁ ρ₂) (a₁ : Nat) :
    ∃ a₂ : Nat, EFRel k T (M + 1) (consEnv a₁ ρ₁) (consEnv a₂ ρ₂) := by
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [Nat.pow_succ]
    omega
  by_cases hsmall : a₁ < T + 2 ^ k
  · refine ⟨a₁, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
          dsimp only [consEnv]
          exact ⟨Iff.rfl, fun _ => rfl⟩
      | succ i' =>
          have hi' : i' < M := Nat.lt_of_succ_lt_succ hi
          exact (efRel_mono (Nat.le_succ k) (Nat.le_refl M) h).1 i' hi'
    · intro i j hi hj
      cases i with
      | zero =>
          cases j with
          | zero =>
              dsimp only [consEnv]
              exact ⟨fun _ => rfl, fun _ => rfl⟩
          | succ j' =>
              have hj' : j' < M := Nat.lt_of_succ_lt_succ hj
              rcases h.1 j' hj' with ⟨hiff, heq⟩
              dsimp only [consEnv]
              constructor
              · rintro ⟨_, h2⟩
                have hlt : ρ₁ j' < T + 2 ^ (k + 1) := by omega
                rw [heq hlt]
              · rintro ⟨_, h2⟩
                have hlt2 : ρ₂ j' < T + 2 ^ (k + 1) := by omega
                rw [heq (hiff.mpr hlt2)]
      | succ i' =>
          cases j with
          | zero =>
              have hi' : i' < M := Nat.lt_of_succ_lt_succ hi
              rcases h.1 i' hi' with ⟨hiff, heq⟩
              dsimp only [consEnv]
              constructor
              · rintro ⟨h1, _⟩
                have hlt : ρ₁ i' < T + 2 ^ (k + 1) := by omega
                rw [heq hlt]
              · rintro ⟨h1, _⟩
                have hlt2 : ρ₂ i' < T + 2 ^ (k + 1) := by omega
                rw [heq (hiff.mpr hlt2)]
          | succ j' =>
              have hi' : i' < M := Nat.lt_of_succ_lt_succ hi
              have hj' : j' < M := Nat.lt_of_succ_lt_succ hj
              exact (efRel_mono (Nat.le_succ k) (Nat.le_refl M) h).2 i' j' hi' hj'
  · by_cases hnear : ∃ p : Nat, p < M ∧ a₁ ≤ ρ₁ p + 2 ^ k ∧ ρ₁ p ≤ a₁ + 2 ^ k
    · rcases hnear with ⟨p, hp, hpa1, hpa2⟩
      have ha2_ge : ρ₁ p ≤ a₁ + ρ₂ p := by
        rcases h.1 p hp with ⟨hiff, heq⟩
        by_cases hplt : ρ₁ p < T + 2 ^ (k + 1)
        · rw [heq hplt]; omega
        · have hp2 : ¬ (ρ₂ p < T + 2 ^ (k + 1)) := fun h2 => hplt (hiff.mpr h2)
          omega
      let a₂ := a₁ + ρ₂ p - ρ₁ p
      have ha2_eq : a₁ + ρ₂ p = a₂ + ρ₁ p := by omega
      have ha2_big : ¬ (a₂ < T + 2 ^ k) := by
        rcases h.1 p hp with ⟨hiff, heq⟩
        by_cases hplt : ρ₁ p < T + 2 ^ (k + 1)
        · have := heq hplt; omega
        · have hp2 : ¬ (ρ₂ p < T + 2 ^ (k + 1)) := fun h2 => hplt (hiff.mpr h2)
          omega
      refine ⟨a₂, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
            dsimp only [consEnv]
            exact ⟨⟨fun h1 => False.elim (hsmall h1), fun h2 => False.elim (ha2_big h2)⟩,
              fun h1 => False.elim (hsmall h1)⟩
        | succ i' =>
            exact (efRel_mono (Nat.le_succ k) (Nat.le_refl M) h).1 i' (Nat.lt_of_succ_lt_succ hi)
      · intro i j hi hj
        cases i with
        | zero =>
            cases j with
            | zero =>
                dsimp only [consEnv]
                exact ⟨fun _ => by omega, fun _ => by omega⟩
            | succ j' =>
                have hj' : j' < M := Nat.lt_of_succ_lt_succ hj
                rcases h.2 p j' hp hj' with ⟨hpj1, hpj2⟩
                dsimp only [consEnv]
                constructor
                · rintro ⟨h1, h2⟩
                  have hrel := hpj1 ⟨by omega, by omega⟩
                  omega
                · rintro ⟨h1, h2⟩
                  have hrel := hpj2 ⟨by omega, by omega⟩
                  omega
        | succ i' =>
            cases j with
            | zero =>
                have hi' : i' < M := Nat.lt_of_succ_lt_succ hi
                rcases h.2 p i' hp hi' with ⟨hpi1, hpi2⟩
                dsimp only [consEnv]
                constructor
                · rintro ⟨h1, h2⟩
                  have hrel := hpi1 ⟨by omega, by omega⟩
                  omega
                · rintro ⟨h1, h2⟩
                  have hrel := hpi2 ⟨by omega, by omega⟩
                  omega
            | succ j' =>
                exact (efRel_mono (Nat.le_succ k) (Nat.le_refl M) h).2 i' j'
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
    · let a₂ := max (T + 2 ^ k) (maxOver ρ₂ M + 2 ^ k + 1)
      have ha2_big : ¬ (a₂ < T + 2 ^ k) := by omega
      refine ⟨a₂, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
            dsimp only [consEnv]
            exact ⟨⟨fun h1 => False.elim (hsmall h1), fun h2 => False.elim (ha2_big h2)⟩,
              fun h1 => False.elim (hsmall h1)⟩
        | succ i' =>
            exact (efRel_mono (Nat.le_succ k) (Nat.le_refl M) h).1 i' (Nat.lt_of_succ_lt_succ hi)
      · intro i j hi hj
        cases i with
        | zero =>
            cases j with
            | zero =>
                dsimp only [consEnv]
                exact ⟨fun _ => by omega, fun _ => by omega⟩
            | succ j' =>
                have hj' : j' < M := Nat.lt_of_succ_lt_succ hj
                have hle := le_maxOver ρ₂ hj'
                dsimp only [consEnv]
                exact ⟨fun ⟨h1, h2⟩ => False.elim (hnear ⟨j', hj', h1, h2⟩),
                  fun ⟨h1, _⟩ => by omega⟩
        | succ i' =>
            cases j with
            | zero =>
                have hi' : i' < M := Nat.lt_of_succ_lt_succ hi
                have hle := le_maxOver ρ₂ hi'
                dsimp only [consEnv]
                exact ⟨fun ⟨h1, h2⟩ => False.elim (hnear ⟨i', hi', h2, h1⟩),
                  fun ⟨_, h2⟩ => by omega⟩
            | succ j' =>
                exact (efRel_mono (Nat.le_succ k) (Nat.le_refl M) h).2 i' j'
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)

private theorem efRel_preserves_predicative (σ : Nat → (Nat → Prop)) (T C : Nat)
    (hT : ∀ c : Nat, c < C → ∀ x y : Nat, T ≤ x → T ≤ y → (σ c x ↔ σ c y)) :
    ∀ (φ : Form2), IsPredicative φ →
      ∀ (k M : Nat), qDepth φ ≤ k → setVarBound φ ≤ M → classVarBound φ ≤ C →
        ∀ (ρ₁ ρ₂ : Nat → Nat), EFRel k T M ρ₁ ρ₂ →
          (Sat2 succFinCofinModel ρ₁ σ φ ↔ Sat2 succFinCofinModel ρ₂ σ φ) := by
  intro φ
  induction φ with
  | eqSet i j =>
      intro _ k M _ hM _ ρ₁ ρ₂ hef
      have hi : i < M := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left _ _)) hM
      have hj : j < M := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right _ _)) hM
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rcases hef.2 i j hi hj with ⟨h12, h21⟩
      change ρ₁ i = ρ₁ j ↔ ρ₂ i = ρ₂ j
      constructor
      · intro heq
        have := h12 ⟨by omega, by omega⟩
        omega
      · intro heq
        have := h21 ⟨by omega, by omega⟩
        omega
  | memSet i j =>
      intro _ k M _ hM _ ρ₁ ρ₂ hef
      have hi : i < M := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left _ _)) hM
      have hj : j < M := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right _ _)) hM
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rcases hef.2 i j hi hj with ⟨h12, h21⟩
      change ρ₁ j = ρ₁ i + 1 ↔ ρ₂ j = ρ₂ i + 1
      constructor
      · intro heq
        have := h12 ⟨by omega, by omega⟩
        omega
      · intro heq
        have := h21 ⟨by omega, by omega⟩
        omega
  | memClass i c =>
      intro _ k M _ hM hC ρ₁ ρ₂ hef
      have hi : i < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hM
      have hc : c < C := Nat.lt_of_lt_of_le (Nat.lt_succ_self c) hC
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rcases hef.1 i hi with ⟨hiff, heq⟩
      change σ c (ρ₁ i) ↔ σ c (ρ₂ i)
      by_cases hlt : ρ₁ i < T + 2 ^ k
      · rw [heq hlt]
      · have hlt2 : ¬ (ρ₂ i < T + 2 ^ k) := fun h2 => hlt (hiff.mpr h2)
        exact hT c hc (ρ₁ i) (ρ₂ i) (by omega) (by omega)
  | bot =>
      intro _ _ _ _ _ _ _ _ _
      exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      intro ⟨hpφ, hpψ⟩ k M hk hM hC ρ₁ ρ₂ hef
      have h1 := ihφ hpφ k M (Nat.le_trans (Nat.le_max_left _ _) hk)
        (Nat.le_trans (Nat.le_max_left _ _) hM) (Nat.le_trans (Nat.le_max_left _ _) hC) ρ₁ ρ₂ hef
      have h2 := ihψ hpψ k M (Nat.le_trans (Nat.le_max_right _ _) hk)
        (Nat.le_trans (Nat.le_max_right _ _) hM) (Nat.le_trans (Nat.le_max_right _ _) hC) ρ₁ ρ₂ hef
      simp only [Sat2, h1, h2]
  | allSet φ ih =>
      intro hp k M hk hM hC ρ₁ ρ₂ hef
      cases k with
      | zero =>
          simp only [qDepth] at hk
          omega
      | succ k' =>
          have hk' : qDepth φ ≤ k' := by simp only [qDepth] at hk; omega
          have hM' : setVarBound φ ≤ M + 1 := by simp only [setVarBound] at hM; omega
          simp only [Sat2]
          constructor
          · intro hall a₂
            rcases efRel_step (efRel_symm hef) a₂ with ⟨a₁, hstep⟩
            exact (ih hp k' (M + 1) hk' hM' hC (consEnv a₁ ρ₁) (consEnv a₂ ρ₂) (efRel_symm hstep)).mp (hall a₁)
          · intro hall a₁
            rcases efRel_step hef a₁ with ⟨a₂, hstep⟩
            exact (ih hp k' (M + 1) hk' hM' hC (consEnv a₁ ρ₁) (consEnv a₂ ρ₂) hstep).mpr (hall a₂)
  | allClass _ =>
      intro hp
      exact False.elim hp

private theorem succFinCofin_satPi1Comp0 : SatPi1Comp 0 succFinCofinModel := by
  intro φ hφ ρ σ hσ
  have hpred : IsPredicative φ := classRank_zero_predicative hφ
  let k := qDepth φ
  let M := setVarBound φ
  let C := classVarBound φ
  rcases exists_common_threshold σ hσ C with ⟨T, hT⟩
  let B := max (T + 2 ^ k) (maxOver ρ M + 2 ^ k + 1)
  have hconst : ∀ a b : Nat, B ≤ a → B ≤ b →
      (Sat2 succFinCofinModel (consEnv a ρ) σ φ ↔ Sat2 succFinCofinModel (consEnv b ρ) σ φ) := by
    intro a b ha hb
    apply efRel_preserves_predicative σ T C hT φ hpred k (M + 1) (Nat.le_refl k)
      (Nat.le_succ M) (Nat.le_refl C)
    refine ⟨fun i _ => ?_, fun i j hi hj => ?_⟩
    · cases i with
      | zero =>
          dsimp only [consEnv]
          exact ⟨⟨fun h1 => by omega, fun h2 => by omega⟩, fun h1 => by omega⟩
      | succ i' =>
          dsimp only [consEnv]
          exact ⟨Iff.rfl, fun _ => rfl⟩
    · cases i with
      | zero =>
          cases j with
          | zero =>
              dsimp only [consEnv]
              exact ⟨fun _ => by omega, fun _ => by omega⟩
          | succ j' =>
              have hj' : j' < M := Nat.lt_of_succ_lt_succ hj
              have hle := le_maxOver ρ hj'
              dsimp only [consEnv]
              exact ⟨fun ⟨h1, _⟩ => by omega, fun ⟨h1, _⟩ => by omega⟩
      | succ i' =>
          cases j with
          | zero =>
              have hi' : i' < M := Nat.lt_of_succ_lt_succ hi
              have hle := le_maxOver ρ hi'
              dsimp only [consEnv]
              exact ⟨fun ⟨_, h2⟩ => by omega, fun ⟨_, h2⟩ => by omega⟩
          | succ j' =>
              dsimp only [consEnv]
              exact ⟨fun _ => by omega, fun _ => by omega⟩
  refine ⟨fun a => Sat2 succFinCofinModel (consEnv a ρ) σ φ, ?_, fun _ => Iff.rfl⟩
  by_cases hB : Sat2 succFinCofinModel (consEnv B ρ) σ φ
  · exact Or.inr ⟨B, fun n hn => (hconst B n (Nat.le_refl B) hn).mp hB⟩
  · exact Or.inl ⟨B, fun n hn hSat => hB ((hconst B n (Nat.le_refl B) hn).mpr hSat)⟩

private theorem evenPi1Form_sat_iff (ρ : Nat → Nat) (σ : Nat → (Nat → Prop)) (a : Nat) :
    Sat2 succFinCofinModel (consEnv a ρ) σ evenPi1Form ↔ a % 2 = 0 := by
  constructor
  · intro hsat
    exact Classical.byContradiction (fun hodd => by
      let X : Nat → Prop := fun n => a < n ∨ n % 2 = 0
      have hXC : succFinCofinModel.Classes X := Or.inr ⟨a + 1, fun n hn => Or.inl (by omega)⟩
      have hX := hsat X hXC
      have hprem : Sat2 succFinCofinModel (consEnv a ρ) (consEnv X σ)
          (andF
            (.allSet (.imp (notF (exSetF (.memSet 0 1))) (.memClass 0 0)))
            (.allSet (.allSet (.allSet
              (.imp (andF (.memSet 2 1) (andF (.memSet 1 0) (.memClass 2 0))) (.memClass 0 0)))))) := by
        rw [sat2_andF]
        constructor
        · intro (z : Nat) hz
          have hz0 : z = 0 := by
            cases z with
            | zero => rfl
            | succ z' =>
                exfalso
                apply hz
                rw [sat2_exSetF]
                exact ⟨(z' : Nat), rfl⟩
          subst hz0
          exact Or.inr rfl
        · intro (y : Nat) (z : Nat) (w : Nat) hyzw
          rw [sat2_andF] at hyzw
          rcases hyzw with ⟨hyz, hzw⟩
          rw [sat2_andF] at hzw
          rcases hzw with ⟨hzw', hyX⟩
          have h1 : z = y + 1 := hyz
          have h2 : w = z + 1 := hzw'
          change X y at hyX
          change X w
          rcases hyX with hgt | hev
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
      have hXa : X a := hX hprem
      rcases hXa with hlt | hev
      · exact Nat.lt_irrefl a hlt
      · exact hodd hev)
  · intro hev X _ hprem
    rw [sat2_andF] at hprem
    rcases hprem with ⟨hbase, hstep⟩
    have h0 : X (0 : Nat) := by
      apply hbase (0 : Nat)
      intro hex
      rw [sat2_exSetF] at hex
      rcases hex with ⟨(w : Nat), hw⟩
      exact Nat.succ_ne_zero w hw.symm
    have hplus2 : ∀ n : Nat, X n → X (n + 2) := by
      intro n hn
      apply hstep n (n + 1) (n + 2)
      rw [sat2_andF]
      refine ⟨rfl, ?_⟩
      rw [sat2_andF]
      exact ⟨rfl, hn⟩
    have heven : ∀ k : Nat, X (2 * k) := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih => exact hplus2 (2 * k) ih
    have ha : a = 2 * (a / 2) := by omega
    rw [ha]
    exact heven (a / 2)

private theorem succFinCofin_not_satPi1Comp1 : ¬ SatPi1Comp 1 succFinCofinModel := by
  intro hComp
  rcases hComp evenPi1Form evenPi1Form_isPi1 (fun _ => (0 : Nat)) (fun _ _ => False)
    (fun _ => Or.inl ⟨0, fun _ _ h => h⟩) with ⟨E, hEC, hE⟩
  have hEeven : ∀ a : Nat, E a ↔ a % 2 = 0 := fun a =>
    (hE a).trans (evenPi1Form_sat_iff (fun _ => (0 : Nat)) (fun _ _ => False) a)
  rcases hEC with ⟨N, hfin⟩ | ⟨N, hcof⟩
  · have h1 : E (2 * N) := (hEeven (2 * N)).mpr (by omega)
    exact hfin (2 * N) (by omega) h1
  · have h1 : E (2 * N + 1) := hcof (2 * N + 1) (by omega)
    have h2 : (2 * N + 1) % 2 = 0 := (hEeven (2 * N + 1)).mp h1
    omega

/-! ### Part 5: Coded Submodels, Diagonalization, and Concrete Realization -/

private theorem codedModel_not_diag (M : Model2) (E : M.SetDom → M.SetDom → Prop) :
    ¬ (codedModel M E).Classes (diagClass E) := by
  rintro ⟨a, ha⟩
  have h := ha a
  dsimp only [diagClass] at h
  have hea : E a a := h.mp (fun h1 => (h.mpr h1) h1)
  exact (h.mpr hea) hea

private theorem codedModel_strict_separation (n : Nat) (M : Model2) (E : M.SetDom → M.SetDom → Prop)
    (hComp : SatPi1Comp (n + 1) M)
    (hDef : ∃ (φ : Form2) (ρ : Nat → M.SetDom) (σ : Nat → (M.SetDom → Prop)),
      IsSigma1 (n + 1) φ ∧ (∀ k, M.Classes (σ k)) ∧
      ∀ x : M.SetDom, E x x ↔ Sat2 M (consEnv x ρ) σ φ) :
    M.Classes (diagClass E) ∧ ¬ (codedModel M E).Classes (diagClass E) := by
  refine ⟨?_, codedModel_not_diag M E⟩
  rcases hDef with ⟨φ, ρ, σ, hφ, hσ, hE⟩
  have hnot : IsPi1 (n + 1) (notF φ) := ClassRank.imp hφ (ClassRank.pred trivial)
  rcases hComp (notF φ) hnot ρ σ hσ with ⟨X, hXC, hX⟩
  have heq : X = diagClass E := by
    funext x
    exact propext ((hX x).trans (not_congr (hE x).symm))
  rw [← heq]
  exact hXC

private noncomputable def maskOfPred (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let rest := maskOfPred P k
      open Classical in
      if P k then rest ||| (1 <<< k) else rest

private theorem maskOfPred_testBit (P : Nat → Prop) :
    ∀ k x : Nat, (maskOfPred P k).testBit x = true ↔ x < k ∧ P x := by
  intro k
  induction k with
  | zero =>
      intro x
      simp only [maskOfPred, Nat.zero_testBit]
      exact ⟨fun h => Bool.noConfusion h, fun ⟨hlt, _⟩ => False.elim (Nat.not_lt_zero _ hlt)⟩
  | succ k ih =>
      intro x
      dsimp only [maskOfPred]
      by_cases hPk : P k
      · rw [if_pos hPk, Nat.testBit_or, Bool.or_eq_true, ih x, testBit_one_shiftLeft]
        constructor
        · rintro (⟨hlt, hPx⟩ | heq)
          · exact ⟨Nat.lt_succ_of_lt hlt, hPx⟩
          · rw [heq]
            exact ⟨Nat.lt_succ_self k, hPk⟩
        · rintro ⟨hlt, hPx⟩
          by_cases hxk : x < k
          · exact Or.inl ⟨hxk, hPx⟩
          · exact Or.inr (by omega)
      · rw [if_neg hPk, ih x]
        constructor
        · rintro ⟨hlt, hPx⟩
          exact ⟨Nat.lt_succ_of_lt hlt, hPx⟩
        · rintro ⟨hlt, hPx⟩
          have hne : x ≠ k := fun heq => hPk (heq ▸ hPx)
          exact ⟨by omega, hPx⟩

private theorem coded_finCofin_eq_succFinCofin :
    codedModel succFullModel finCofinCode = succFinCofinModel := by
  dsimp only [codedModel, succFullModel, succFinCofinModel]
  congr 1
  funext X
  apply propext
  constructor
  · rintro ⟨code, hcode⟩
    by_cases hev : code % 2 = 0
    · left
      refine ⟨code / 2 + 1, fun n hn hXn => ?_⟩
      have hbit : (code / 2).testBit n = true := by
        have := (hcode n).mp hXn
        dsimp only [finCofinCode] at this
        rw [if_pos hev] at this
        exact this
      have hlt := testBit_true_lt hbit
      omega
    · right
      refine ⟨code / 2 + 1, fun n hn => ?_⟩
      apply (hcode n).mpr
      dsimp only [finCofinCode]
      rw [if_neg hev]
      cases hb : (code / 2).testBit n
      · rfl
      · exfalso
        have hlt := testBit_true_lt hb
        omega
  · rintro (⟨N, hfin⟩ | ⟨N, hcof⟩)
    · let m := maskOfPred X N
      refine ⟨2 * m, fun x => ?_⟩
      dsimp only [finCofinCode]
      have hmod : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      rw [if_pos hmod, hdiv, maskOfPred_testBit]
      constructor
      · intro hX
        have hlt : x < N := Nat.lt_of_not_ge (fun hge => hfin x hge hX)
        exact ⟨hlt, hX⟩
      · exact fun ⟨_, hX⟩ => hX
    · let m := maskOfPred (fun n => ¬ X n) N
      refine ⟨2 * m + 1, fun x => ?_⟩
      dsimp only [finCofinCode]
      have hmod : ¬ ((2 * m + 1) % 2 = 0) := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [if_neg hmod, hdiv]
      constructor
      · intro hX
        cases hb : m.testBit x
        · rfl
        · exfalso
          have ⟨_, hnX⟩ := (maskOfPred_testBit (fun n => ¬ X n) N x).mp hb
          exact hnX hX
      · intro hbf
        by_cases hlt : x < N
        · exact Classical.byContradiction (fun hnX => by
            have hbt := (maskOfPred_testBit (fun n => ¬ X n) N x).mpr ⟨hlt, hnX⟩
            rw [hbf] at hbt
            exact Bool.noConfusion hbt)
        · exact hcof x (Nat.le_of_not_lt hlt)

private theorem succFullModel_fullMKComp : SatFullMKComp succFullModel := by
  intro φ ρ σ _
  exact ⟨fun a => Sat2 succFullModel (consEnv a ρ) σ φ, trivial, fun _ => Iff.rfl⟩

end OMA.S_mo_137832

theorem OMA.solution : type_of% @OMA.S_mo_137832.main := by
  refine ⟨⟨OMA.S_mo_137832.exists_isPi1,
           OMA.S_mo_137832.satPi1Comp_mono,
           OMA.S_mo_137832.satPi1Comp_iff_satSigma1Comp,
           OMA.S_mo_137832.satFullMKComp_iff_forall_pi1⟩,
          ⟨OMA.S_mo_137832.prov2_sound,
           OMA.S_mo_137832.prov2_mk_iff_exists_pi1⟩,
          ⟨OMA.S_mo_137832.vOmegaFull_baseAxioms,
           OMA.S_mo_137832.vOmegaFull_fullMKComp,
           OMA.S_mo_137832.mk_consistent,
           OMA.S_mo_137832.pi1MK_consistent⟩,
          ⟨OMA.S_mo_137832.evenPi1Form_isPi1,
           OMA.S_mo_137832.succFinCofin_satPi1Comp0,
           OMA.S_mo_137832.succFinCofin_not_satPi1Comp1⟩,
          ⟨OMA.S_mo_137832.codedModel_not_diag,
           OMA.S_mo_137832.codedModel_strict_separation,
           ⟨OMA.S_mo_137832.succFullModel_fullMKComp, ?_, ?_⟩⟩⟩
  · rw [OMA.S_mo_137832.coded_finCofin_eq_succFinCofin]
    exact OMA.S_mo_137832.succFinCofin_satPi1Comp0
  · rw [OMA.S_mo_137832.coded_finCofin_eq_succFinCofin]
    exact OMA.S_mo_137832.succFinCofin_not_satPi1Comp1
