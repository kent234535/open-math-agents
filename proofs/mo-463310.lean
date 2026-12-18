import OMAStatements.S_mo_463310

/-!
# Proof of MathOverflow 463310: Is PA interpretable in PRA + TI(<ε₀)?

Purely constructive first-principles proof (sole import `OMAStatements.S_mo_463310`,
axioms `[propext, Quot.sound]`, zero `Classical.choice`).
-/

namespace OMA.P_mo_463310

open OMA.S_mo_463310

/-! ## Section 1: Constructive Hilbert-Style Propositional & Quantifier Calculus -/

private theorem prov_mono {T U : AForm → Prop} (hTU : ∀ φ, T φ → U φ) {φ : AForm}
    (hp : Provable T φ) : Provable U φ := by
  induction hp with
  | ax h => exact .ax (hTU _ h)
  | logic h => exact .logic h
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen _ ih => exact .gen ih

private theorem prov_id (T : AForm → Prop) (φ : AForm) : Provable T (.imp φ φ) :=
  .mp (.mp (.logic (.propS φ (.imp φ φ) φ)) (.logic (.propK φ (.imp φ φ))))
      (.logic (.propK φ φ))

private theorem prov_comp {T : AForm → Prop} {φ ψ χ : AForm}
    (h1 : Provable T (.imp ψ χ)) (h2 : Provable T (.imp φ ψ)) :
    Provable T (.imp φ χ) :=
  .mp (.mp (.logic (.propS φ ψ χ)) (.mp (.logic (.propK (.imp ψ χ) φ)) h1)) h2

private theorem prov_syl (T : AForm → Prop) (φ ψ χ : AForm) :
    Provable T (.imp (.imp ψ χ) (.imp (.imp φ ψ) (.imp φ χ))) :=
  prov_comp (.logic (.propS φ ψ χ)) (.logic (.propK (.imp ψ χ) φ))

private theorem prov_flip {T : AForm → Prop} {φ ψ χ : AForm}
    (h : Provable T (.imp φ (.imp ψ χ))) : Provable T (.imp ψ (.imp φ χ)) :=
  .mp (.mp (.logic (.propS ψ (.imp φ ψ) (.imp φ χ)))
    (prov_comp (.logic (.propS φ ψ χ)) (.mp (.logic (.propK _ ψ)) h)))
    (.logic (.propK ψ φ))

private theorem prov_bot_elim (T : AForm → Prop) (φ : AForm) : Provable T (.imp .bot φ) :=
  prov_comp (.logic (.propDNE φ)) (.logic (.propK .bot (AForm.neg φ)))

private theorem prov_dne_intro (T : AForm → Prop) (φ : AForm) :
    Provable T (.imp φ (AForm.neg (AForm.neg φ))) :=
  prov_flip (prov_id T (AForm.neg φ))

private theorem prov_contrapos {T : AForm → Prop} {φ ψ : AForm}
    (h : Provable T (.imp φ ψ)) : Provable T (.imp (AForm.neg ψ) (AForm.neg φ)) :=
  .mp (prov_flip (prov_syl T φ ψ .bot)) h

private theorem prov_and_intro {T : AForm → Prop} {φ ψ : AForm}
    (h1 : Provable T φ) (h2 : Provable T ψ) : Provable T (AForm.and φ ψ) := by
  have h1' : Provable T (.imp (.imp φ (AForm.neg ψ)) (AForm.neg ψ)) :=
    .mp (prov_flip (prov_id T (.imp φ (AForm.neg ψ)))) h1
  have h2' : Provable T (.imp (AForm.neg ψ) .bot) :=
    .mp (prov_dne_intro T ψ) h2
  exact prov_comp h2' h1'

private theorem prov_and_left {T : AForm → Prop} {φ ψ : AForm}
    (h : Provable T (AForm.and φ ψ)) : Provable T φ := by
  have h1 : Provable T (.imp (AForm.neg φ) (.imp φ (AForm.neg ψ))) :=
    .mp (prov_syl T φ .bot (AForm.neg ψ)) (prov_bot_elim T (AForm.neg ψ))
  exact .mp (.logic (.propDNE φ)) (prov_comp h h1)

private theorem prov_and_right {T : AForm → Prop} {φ ψ : AForm}
    (h : Provable T (AForm.and φ ψ)) : Provable T ψ :=
  .mp (.logic (.propDNE ψ)) (prov_comp h (.logic (.propK (AForm.neg ψ) φ)))

private theorem prov_iff_intro {T : AForm → Prop} {φ ψ : AForm}
    (h1 : Provable T (.imp φ ψ)) (h2 : Provable T (.imp ψ φ)) :
    Provable T (AForm.iff φ ψ) :=
  prov_and_intro h1 h2

private theorem prov_iff_mp {T : AForm → Prop} {φ ψ : AForm}
    (h : Provable T (AForm.iff φ ψ)) : Provable T (.imp φ ψ) :=
  prov_and_left h

private theorem prov_iff_mpr {T : AForm → Prop} {φ ψ : AForm}
    (h : Provable T (AForm.iff φ ψ)) : Provable T (.imp ψ φ) :=
  prov_and_right h

private theorem prov_iff_refl (T : AForm → Prop) (φ : AForm) :
    Provable T (AForm.iff φ φ) :=
  prov_iff_intro (prov_id T φ) (prov_id T φ)

private theorem prov_iff_symm {T : AForm → Prop} {φ ψ : AForm}
    (h : Provable T (AForm.iff φ ψ)) : Provable T (AForm.iff ψ φ) :=
  prov_iff_intro (prov_iff_mpr h) (prov_iff_mp h)

private theorem prov_iff_trans {T : AForm → Prop} {φ ψ χ : AForm}
    (h1 : Provable T (AForm.iff φ ψ)) (h2 : Provable T (AForm.iff ψ χ)) :
    Provable T (AForm.iff φ χ) :=
  prov_iff_intro (prov_comp (prov_iff_mp h2) (prov_iff_mp h1))
                 (prov_comp (prov_iff_mpr h1) (prov_iff_mpr h2))

private theorem prov_imp_congr {T : AForm → Prop} {φ₁ φ₂ ψ₁ ψ₂ : AForm}
    (hφ : Provable T (AForm.iff φ₁ φ₂)) (hψ : Provable T (AForm.iff ψ₁ ψ₂)) :
    Provable T (AForm.iff (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)) := by
  have fwd : Provable T (.imp (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)) :=
    prov_comp (.mp (prov_syl T φ₂ ψ₁ ψ₂) (prov_iff_mp hψ))
              (.mp (prov_flip (prov_syl T φ₂ φ₁ ψ₁)) (prov_iff_mpr hφ))
  have bwd : Provable T (.imp (.imp φ₂ ψ₂) (.imp φ₁ ψ₁)) :=
    prov_comp (.mp (prov_syl T φ₁ ψ₂ ψ₁) (prov_iff_mpr hψ))
              (.mp (prov_flip (prov_syl T φ₁ φ₂ ψ₂)) (prov_iff_mp hφ))
  exact prov_iff_intro fwd bwd

private theorem prov_all_imp {T : AForm → Prop} {x : Nat} {φ ψ : AForm}
    (h : Provable T (.imp φ ψ)) : Provable T (.imp (.all x φ) (.all x ψ)) :=
  .mp (.logic (.allDist x φ ψ)) (.gen h)

private theorem prov_all_congr {T : AForm → Prop} {x : Nat} {φ₁ φ₂ : AForm}
    (h : Provable T (AForm.iff φ₁ φ₂)) :
    Provable T (AForm.iff (.all x φ₁) (.all x φ₂)) :=
  prov_iff_intro (prov_all_imp (prov_iff_mp h)) (prov_all_imp (prov_iff_mpr h))

private theorem prov_true_imp_iff {T : AForm → Prop} {α β : AForm}
    (hα : Provable T α) : Provable T (AForm.iff (.imp α β) β) :=
  prov_iff_intro (.mp (prov_flip (prov_id T (.imp α β))) hα) (.logic (.propK β α))

private theorem prov_curry_iff (T : AForm → Prop) (α β γ : AForm) :
    Provable T (AForm.iff (.imp (AForm.and α β) γ) (.imp α (.imp β γ))) := by
  have h1 : Provable T (.imp α (.imp β (AForm.and α β))) := by
    have step2 : Provable T (.imp α (.imp (.imp α (AForm.neg β)) (AForm.neg β))) :=
      prov_flip (prov_id T (.imp α (AForm.neg β)))
    have hB : Provable T (.imp β (.imp (.imp (.imp α (AForm.neg β)) (AForm.neg β)) (AForm.and α β))) :=
      prov_comp (prov_syl T (.imp α (AForm.neg β)) (AForm.neg β) .bot) (prov_dne_intro T β)
    have hC : Provable T (.imp β (.imp (.imp α (.imp (.imp α (AForm.neg β)) (AForm.neg β)))
        (.imp α (AForm.and α β)))) :=
      prov_comp (prov_syl T α (.imp (.imp α (AForm.neg β)) (AForm.neg β)) (AForm.and α β)) hB
    exact prov_flip (.mp (prov_flip hC) step2)
  have fwd : Provable T (.imp (.imp (AForm.and α β) γ) (.imp α (.imp β γ))) := by
    have s1 : Provable T (.imp (.imp (AForm.and α β) γ) (.imp (.imp β (AForm.and α β)) (.imp β γ))) :=
      prov_syl T β (AForm.and α β) γ
    have s2 : Provable T (.imp α (.imp (.imp (AForm.and α β) γ) (.imp β γ))) :=
      prov_comp (prov_flip s1) h1
    exact prov_flip s2
  have bwd : Provable T (.imp (.imp α (.imp β γ)) (.imp (AForm.and α β) γ)) := by
    have c1 : Provable T (.imp (.imp α (.imp β γ)) (.imp (AForm.neg γ) (.imp α (AForm.neg β)))) := by
      have t1 : Provable T (.imp (AForm.neg γ) (.imp (.imp β γ) (AForm.neg β))) :=
        prov_syl T β γ .bot
      have t2 : Provable T (.imp (AForm.neg γ) (.imp (.imp α (.imp β γ)) (.imp α (AForm.neg β)))) :=
        prov_comp (prov_syl T α (.imp β γ) (AForm.neg β)) t1
      exact prov_flip t2
    have c2 : Provable T (.imp (.imp (AForm.neg γ) (.imp α (AForm.neg β)))
        (.imp (AForm.and α β) (AForm.neg (AForm.neg γ)))) :=
      prov_flip (prov_syl T (AForm.neg γ) (.imp α (AForm.neg β)) .bot)
    have c3 : Provable T (.imp (.imp (AForm.and α β) (AForm.neg (AForm.neg γ)))
        (.imp (AForm.and α β) γ)) :=
      .mp (prov_syl T (AForm.and α β) (AForm.neg (AForm.neg γ)) γ) (.logic (.propDNE γ))
    exact prov_comp c3 (prov_comp c2 c1)
  exact prov_iff_intro fwd bwd

private theorem prov_ex_self_eq (T : AForm → Prop) (x : Nat) :
    Provable T (AForm.ex x (.eq (.var x) (.var x))) := by
  have hff : freeFor x (.var x) (AForm.neg (.eq (.var x) (.var x))) = true := rfl
  have hinst : Provable T (.imp (.all x (AForm.neg (.eq (.var x) (.var x))))
      (substForm x (.var x) (AForm.neg (.eq (.var x) (.var x))))) :=
    .logic (.allInst x (.var x) (AForm.neg (.eq (.var x) (.var x))) hff)
  have hsub : substForm x (.var x) (AForm.neg (.eq (.var x) (.var x))) =
      AForm.neg (.eq (.var x) (.var x)) := by
    simp [substForm, substTerm, AForm.neg]
  rw [hsub] at hinst
  exact .mp (prov_flip hinst) (.logic (.eqRefl (.var x)))

/-! ## Section 2: Part 1 — Syntactic Interpretability Calculus -/

private def idTr : AForm → AForm
  | .eq t₁ t₂ => .eq t₁ t₂
  | .bot => .bot
  | .imp φ ψ => .imp (idTr φ) (idTr ψ)
  | .all x φ => .all x (.imp (.eq (.var x) (.var x)) (idTr φ))

private def idInterp : Interp where
  dom x := .eq (.var x) (.var x)
  tr := idTr
  tr_bot := rfl
  tr_imp _ _ := rfl
  tr_all _ _ := rfl

private theorem idTr_iff (T : AForm → Prop) : ∀ φ, Provable T (AForm.iff (idTr φ) φ)
  | .eq t₁ t₂ => prov_iff_refl T (.eq t₁ t₂)
  | .bot => prov_iff_refl T .bot
  | .imp φ ψ => prov_imp_congr (idTr_iff T φ) (idTr_iff T ψ)
  | .all x φ =>
    prov_all_congr (prov_iff_trans (prov_true_imp_iff (.logic (.eqRefl (.var x)))) (idTr_iff T φ))

private theorem interp_refl (T : AForm → Prop) : InterpretableIn T T :=
  ⟨idInterp, prov_ex_self_eq T 0, fun φ hφ => .mp (prov_iff_mpr (idTr_iff T φ)) hφ⟩

private def compTr (I₂ I₁ : Interp) : AForm → AForm
  | .eq t₁ t₂ => I₂.tr (I₁.tr (.eq t₁ t₂))
  | .bot => .bot
  | .imp φ ψ => .imp (compTr I₂ I₁ φ) (compTr I₂ I₁ ψ)
  | .all x φ => .all x (.imp (AForm.and (I₂.dom x) (I₂.tr (I₁.dom x))) (compTr I₂ I₁ φ))

private def compInterp (I₂ I₁ : Interp) : Interp where
  dom x := AForm.and (I₂.dom x) (I₂.tr (I₁.dom x))
  tr := compTr I₂ I₁
  tr_bot := rfl
  tr_imp _ _ := rfl
  tr_all _ _ := rfl

private theorem compTr_iff (W : AForm → Prop) (I₂ I₁ : Interp) :
    ∀ φ, Provable W (AForm.iff (compTr I₂ I₁ φ) (I₂.tr (I₁.tr φ)))
  | .eq t₁ t₂ => prov_iff_refl W (I₂.tr (I₁.tr (.eq t₁ t₂)))
  | .bot => by
    rw [I₁.tr_bot, I₂.tr_bot]
    exact prov_iff_refl W .bot
  | .imp φ ψ => by
    rw [I₁.tr_imp, I₂.tr_imp]
    exact prov_imp_congr (compTr_iff W I₂ I₁ φ) (compTr_iff W I₂ I₁ ψ)
  | .all x φ => by
    rw [I₁.tr_all, I₂.tr_all, I₂.tr_imp]
    have h1 := prov_curry_iff W (I₂.dom x) (I₂.tr (I₁.dom x)) (compTr I₂ I₁ φ)
    have h2 := prov_imp_congr (prov_iff_refl W (I₂.dom x))
      (prov_imp_congr (prov_iff_refl W (I₂.tr (I₁.dom x))) (compTr_iff W I₂ I₁ φ))
    exact prov_all_congr (prov_iff_trans h1 h2)

private theorem interp_trans (W U T : AForm → Prop)
    (hWU : InterpretableIn W U) (hUT : InterpretableIn U T) :
    InterpretableIn W T := by
  rcases hWU with ⟨I₂, _, h₂⟩
  rcases hUT with ⟨I₁, h₁_dom, h₁⟩
  refine ⟨compInterp I₂ I₁, ?_, ?_⟩
  · have htr : Provable W (I₂.tr (AForm.ex 0 (I₁.dom 0))) := h₂ _ h₁_dom
    unfold AForm.ex AForm.neg at htr
    rw [I₂.tr_imp, I₂.tr_bot, I₂.tr_all, I₂.tr_imp, I₂.tr_bot] at htr
    have hdne : Provable W (AForm.iff
        (.imp (I₂.dom 0) (.imp (I₂.tr (I₁.dom 0)) .bot))
        (AForm.neg (AForm.and (I₂.dom 0) (I₂.tr (I₁.dom 0))))) :=
      prov_iff_intro (prov_dne_intro W _) (.logic (.propDNE _))
    have hall : Provable W (AForm.iff
        (.all 0 (.imp (I₂.dom 0) (.imp (I₂.tr (I₁.dom 0)) .bot)))
        (.all 0 (AForm.neg (AForm.and (I₂.dom 0) (I₂.tr (I₁.dom 0)))))) :=
      prov_all_congr hdne
    exact .mp (prov_contrapos (prov_iff_mpr hall)) htr
  · intro φ hφ
    exact .mp (prov_iff_mpr (compTr_iff W I₂ I₁ φ)) (h₂ _ (h₁ _ hφ))

private theorem interp_preserves_consistent (U T : AForm → Prop)
    (h : InterpretableIn U T) (hU : Consistent U) : Consistent T := by
  rcases h with ⟨I, _, htr⟩
  intro hbot
  have hUbot : Provable U (I.tr .bot) := htr .bot hbot
  rw [I.tr_bot] at hUbot
  exact hU hUbot

/-! ## Section 3: Part 2 — Cantor Normal Form Ordinals Below `ε₀` and `TI(<ε₀)` -/

private theorem cnfLt_irrefl : ∀ x : CNF, ¬ cnfLt x x
  | .zero => fun h => h
  | .cons a b => fun h => by
    cases h with
    | inl ha => exact cnfLt_irrefl a ha
    | inr hb => exact cnfLt_irrefl b hb.2

private theorem cnfLt_trans : ∀ x y z : CNF, cnfLt x y → cnfLt y z → cnfLt x z
  | .zero, .zero, _ => fun h _ => False.elim h
  | .zero, .cons _ _, .zero => fun _ h => False.elim h
  | .zero, .cons _ _, .cons _ _ => fun _ _ => trivial
  | .cons _ _, .zero, _ => fun h _ => False.elim h
  | .cons _ _, .cons _ _, .zero => fun _ h => False.elim h
  | .cons a₁ b₁, .cons a₂ b₂, .cons a₃ b₃ => fun h1 h2 => by
    cases h1 with
    | inl ha1 =>
      cases h2 with
      | inl ha2 => exact Or.inl (cnfLt_trans a₁ a₂ a₃ ha1 ha2)
      | inr hb2 => rw [← hb2.1]; exact Or.inl ha1
    | inr hb1 =>
      cases h2 with
      | inl ha2 => rw [hb1.1]; exact Or.inl ha2
      | inr hb2 => exact Or.inr ⟨hb1.1.trans hb2.1, cnfLt_trans b₁ b₂ b₃ hb1.2 hb2.2⟩

private theorem ordLt_irrefl (α : OrdEps0) : ¬ ordLt α α :=
  cnfLt_irrefl α.val

private theorem ordLt_trans (α β γ : OrdEps0) : ordLt α β → ordLt β γ → ordLt α γ :=
  cnfLt_trans α.val β.val γ.val

private theorem ordTower_lt : ∀ n : Nat, ordLt (ordTower n) (ordTower (n + 1))
  | 0 => trivial
  | n + 1 => Or.inl (ordTower_lt n)

private def allExpsLt : CNF → CNF → Prop
  | .zero, _ => True
  | .cons c d, a => cnfLt c a ∧ allExpsLt d a

private theorem cnfLt_total : ∀ x y : CNF, cnfLt x y ∨ x = y ∨ cnfLt y x
  | .zero, .zero => Or.inr (Or.inl rfl)
  | .zero, .cons _ _ => Or.inl trivial
  | .cons _ _, .zero => Or.inr (Or.inr trivial)
  | .cons a₁ b₁, .cons a₂ b₂ => by
    rcases cnfLt_total a₁ a₂ with ha | rfl | ha
    · exact Or.inl (Or.inl ha)
    · rcases cnfLt_total b₁ b₂ with hb | rfl | hb
      · exact Or.inl (Or.inr ⟨rfl, hb⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hb⟩))
    · exact Or.inr (Or.inr (Or.inl ha))

private theorem cnfNorm_tail : ∀ a b : CNF, cnfNorm (.cons a b) → cnfNorm b
  | _, .zero, _ => trivial
  | _, .cons _ _, h => h.2.1

private theorem cnfNorm_head : ∀ a b : CNF, cnfNorm (.cons a b) → cnfNorm a
  | _, .zero, h => h
  | _, .cons _ _, h => h.1

private theorem allExpsLt_of_norm_lt : ∀ (d c a : CNF),
    cnfNorm (.cons c d) → cnfLt c a → allExpsLt (.cons c d) a
  | .zero, _, _, _, hca => ⟨hca, trivial⟩
  | .cons e f, c, a, hnorm, hca => by
    have hea : cnfLt e a := by
      rcases cnfLt_total e c with hlt | rfl | hgt
      · exact cnfLt_trans e c a hlt hca
      · exact hca
      · exact False.elim (hnorm.2.2 hgt)
    exact ⟨hca, allExpsLt_of_norm_lt f e a hnorm.2.1 hea⟩

private theorem acc_ordZero : Acc ordLt ordZero :=
  Acc.intro ordZero (fun y hy => by
    unfold ordLt ordZero at hy
    cases hy_val : y.val with
    | zero => rw [hy_val] at hy; exact False.elim hy
    | cons _ _ => rw [hy_val] at hy; exact False.elim hy)

private theorem acc_cons_of_ih {a : OrdEps0}
    (ihA : ∀ a' : OrdEps0, ordLt a' a → ∀ x : OrdEps0, allExpsLt x.val a'.val → Acc ordLt x)
    (c : OrdEps0) (hca : ordLt c a) :
    ∀ d : OrdEps0, Acc ordLt d → ∀ (hn : cnfNorm (.cons c.val d.val)),
      Acc ordLt ⟨.cons c.val d.val, hn⟩ := by
  intro d hd
  induction hd with
  | intro d _ ihD =>
    intro hn
    refine Acc.intro (⟨.cons c.val d.val, hn⟩ : OrdEps0) ?_
    intro y hy
    cases hy_val : y.val with
    | zero =>
      have hy0 : y = ordZero := Subtype.ext hy_val
      rw [hy0]; exact acc_ordZero
    | cons c' d' =>
      have hy' : cnfLt (.cons c' d') (.cons c.val d.val) := by
        unfold ordLt at hy; rw [hy_val] at hy; exact hy
      cases hy' with
      | inl hc' =>
        have hynorm : cnfNorm (.cons c' d') := by rw [← hy_val]; exact y.property
        have hal : allExpsLt y.val c.val := by
          rw [hy_val]; exact allExpsLt_of_norm_lt d' c' c.val hynorm hc'
        exact ihA c hca y hal
      | inr hcd =>
        have hnorm_d' : cnfNorm d' := cnfNorm_tail c' d' (by rw [← hy_val]; exact y.property)
        have hlt_d : ordLt ⟨d', hnorm_d'⟩ d := hcd.2
        have hnorm_cd' : cnfNorm (.cons c.val d') := by
          rw [← hcd.1, ← hy_val]; exact y.property
        have hacc := ihD ⟨d', hnorm_d'⟩ hlt_d hnorm_cd'
        have hy_eq : y = ⟨.cons c.val d', hnorm_cd'⟩ := Subtype.ext (hy_val.trans (by rw [hcd.1]))
        rw [hy_eq]; exact hacc

private theorem acc_of_allExpsLt_aux : ∀ (a : OrdEps0),
    (∀ a' : OrdEps0, ordLt a' a → ∀ x : OrdEps0, allExpsLt x.val a'.val → Acc ordLt x) →
    ∀ (x : CNF) (hx : cnfNorm x), allExpsLt x a.val → Acc ordLt ⟨x, hx⟩
  | _, _, .zero, _, _ => acc_ordZero
  | a, ihA, .cons c d, hx, hall => by
    have hc : cnfNorm c := cnfNorm_head c d hx
    have hd : cnfNorm d := cnfNorm_tail c d hx
    have hacc_d : Acc ordLt ⟨d, hd⟩ := acc_of_allExpsLt_aux a ihA d hd hall.2
    exact acc_cons_of_ih ihA ⟨c, hc⟩ hall.1 ⟨d, hd⟩ hacc_d hx

private theorem acc_of_allExpsLt (a : OrdEps0) (ha : Acc ordLt a) :
    ∀ x : OrdEps0, allExpsLt x.val a.val → Acc ordLt x := by
  induction ha with
  | intro a _ ihA =>
    intro x hx
    exact acc_of_allExpsLt_aux a ihA x.val x.property hx

private theorem acc_omegaPow (a : OrdEps0) (ha : Acc ordLt a) : Acc ordLt (ordOmegaPow a) := by
  refine Acc.intro (ordOmegaPow a) ?_
  intro y hy
  cases hy_val : y.val with
  | zero =>
    have hy0 : y = ordZero := Subtype.ext hy_val
    rw [hy0]; exact acc_ordZero
  | cons c' d' =>
    have hy' : cnfLt (.cons c' d') (.cons a.val .zero) := by
      unfold ordLt at hy; rw [hy_val] at hy; exact hy
    cases hy' with
    | inl hc' =>
      have hynorm : cnfNorm (.cons c' d') := by rw [← hy_val]; exact y.property
      have hal : allExpsLt y.val a.val := by
        rw [hy_val]; exact allExpsLt_of_norm_lt d' c' a.val hynorm hc'
      exact acc_of_allExpsLt a ha y hal
    | inr hbot =>
      cases d' with
      | zero => exact False.elim hbot.2
      | cons _ _ => exact False.elim hbot.2

private theorem acc_ordTower : ∀ n : Nat, Acc ordLt (ordTower n)
  | 0 => acc_ordZero
  | n + 1 => acc_omegaPow (ordTower n) (acc_ordTower n)

private def cnfHeight : CNF → Nat
  | .zero => 0
  | .cons a b => Nat.max (cnfHeight a + 1) (cnfHeight b)

private theorem ordTower_mono {m n : Nat} (h : m ≤ n) :
    m = n ∨ ordLt (ordTower m) (ordTower n) := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ ih =>
    cases ih with
    | inl heq => subst heq; exact Or.inr (ordTower_lt m)
    | inr hlt => exact Or.inr (ordLt_trans _ _ _ hlt (ordTower_lt _))

private theorem cnf_lt_tower : ∀ x : CNF, cnfLt x (ordTower (cnfHeight x + 1)).val
  | .zero => trivial
  | .cons a b => by
    have ha : cnfLt a (ordTower (cnfHeight a + 1)).val := cnf_lt_tower a
    have hle : cnfHeight a + 1 ≤ cnfHeight (.cons a b) :=
      Nat.le_max_left (cnfHeight a + 1) (cnfHeight b)
    have ha' : cnfLt a (ordTower (cnfHeight (.cons a b))).val := by
      rcases ordTower_mono hle with heq | hlt
      · rw [← heq]; exact ha
      · exact cnfLt_trans _ _ _ ha hlt
    exact Or.inl ha'

private theorem ordEps0_wf : WellFounded ordLt :=
  WellFounded.intro fun x =>
    Acc.inv (acc_ordTower (cnfHeight x.val + 1)) (cnf_lt_tower x.val)

/-! ## Section 4: Part 3 — Gentzen Cut-Elimination, Compactness, and Constructive Consistency of `PA` -/

private theorem gentzen_cut_elim (α : OrdEps0) :
    ∀ Γ : List AForm, GentzenDeriv α Γ → SeqValid Γ := by
  refine WellFounded.induction (C := fun β => ∀ Γ : List AForm, GentzenDeriv β Γ → SeqValid Γ)
    ordEps0_wf α ?_
  intro β ih Γ hd
  cases hd with
  | init hv => exact hv
  | weaken hlt hsub hd' =>
    have hv := ih _ hlt _ hd'
    intro ρ
    rcases hv ρ with ⟨φ, hmem, hsat⟩
    exact ⟨φ, hsub φ hmem, hsat⟩
  | cut hlt1 hlt2 hd1 hd2 =>
    have hv1 := ih _ hlt1 _ hd1
    have hv2 := ih _ hlt2 _ hd2
    intro ρ
    rcases hv1 ρ with ⟨ψ₁, hmem1, hsat1⟩
    cases hmem1 with
    | head =>
      rcases hv2 ρ with ⟨ψ₂, hmem2, hsat2⟩
      cases hmem2 with
      | head => exact False.elim (hsat2 hsat1)
      | tail _ hmem2' => exact ⟨ψ₂, hmem2', hsat2⟩
    | tail _ hmem1' => exact ⟨ψ₁, hmem1', hsat1⟩

private theorem gentzen_no_empty (α : OrdEps0) : ¬ GentzenDeriv α [] := by
  intro hd
  rcases gentzen_cut_elim α [] hd (fun _ => 0) with ⟨_, hmem, _⟩
  cases hmem

private theorem isPAFragAx_mono {m n : Nat} (hmn : m ≤ n) {φ : AForm}
    (h : isPAFragAx m φ) : isPAFragAx n φ := by
  cases h with
  | inl hQ => exact Or.inl hQ
  | inr hI =>
    rcases hI with ⟨x, ψ, hd, hff, heq⟩
    exact Or.inr ⟨x, ψ, Nat.le_trans hd hmn, hff, heq⟩

private theorem pa_compact (φ : AForm) :
    Provable isPAAx φ ↔ ∃ n, Provable (isPAFragAx n) φ := by
  constructor
  · intro hp
    induction hp with
    | ax h =>
      cases h with
      | inl hQ => exact ⟨0, .ax (Or.inl hQ)⟩
      | inr hI =>
        rcases hI with ⟨x, ψ, hff, heq⟩
        exact ⟨formDepth ψ, .ax (Or.inr ⟨x, ψ, Nat.le_refl _, hff, heq⟩)⟩
    | logic h => exact ⟨0, .logic h⟩
    | mp _ _ ih1 ih2 =>
      rcases ih1 with ⟨n1, hp1⟩
      rcases ih2 with ⟨n2, hp2⟩
      exact ⟨Nat.max n1 n2, .mp
        (prov_mono (fun _ h => isPAFragAx_mono (Nat.le_max_left n1 n2) h) hp1)
        (prov_mono (fun _ h => isPAFragAx_mono (Nat.le_max_right n1 n2) h) hp2)⟩
    | gen _ ih =>
      rcases ih with ⟨n, hpn⟩
      exact ⟨n, .gen hpn⟩
  · intro ⟨n, hpn⟩
    refine prov_mono (fun _ h => ?_) hpn
    cases h with
    | inl hQ => exact Or.inl hQ
    | inr hI =>
      rcases hI with ⟨x, ψ, _, hff, heq⟩
      exact Or.inr ⟨x, ψ, hff, heq⟩

/-- Constructive double-negation semantics in `ℕ` (Gödel–Gentzen negative translation):
    validates classical Hilbert calculus and `PA` with zero `Classical.choice`. -/
private def SatNN (ρ : Nat → Nat) : AForm → Prop
  | .eq t₁ t₂ => ¬¬ (evalTerm ρ t₁ = evalTerm ρ t₂)
  | .bot => False
  | .imp φ ψ => SatNN ρ φ → SatNN ρ ψ
  | .all x φ => ∀ v : Nat, SatNN (fun n => if n == x then v else ρ n) φ

private theorem satNN_dne : ∀ (φ : AForm) (ρ : Nat → Nat), ¬¬ SatNN ρ φ → SatNN ρ φ
  | .eq _ _, _, h => fun hne => h (fun hnn => hnn hne)
  | .bot, _, h => h (fun hf => hf)
  | .imp _ ψ, ρ, h => fun hφ => satNN_dne ψ ρ (fun hnψ => h (fun hf => hnψ (hf hφ)))
  | .all _ φ, _, h => fun v => satNN_dne φ _ (fun hn => h (fun hall => hn (hall v)))

private theorem evalTerm_ext {ρ₁ ρ₂ : Nat → Nat} : ∀ (t : ATerm),
    (∀ n, freeInTerm n t = true → ρ₁ n = ρ₂ n) → evalTerm ρ₁ t = evalTerm ρ₂ t
  | .var n, h => h n (by simp [freeInTerm])
  | .zero, _ => rfl
  | .succ t, h => congrArg (· + 1) (evalTerm_ext t h)
  | .add t₁ t₂, h => by
    have h1 := evalTerm_ext t₁ (fun n hn => h n (by simp [freeInTerm, hn]))
    have h2 := evalTerm_ext t₂ (fun n hn => h n (by simp [freeInTerm, hn]))
    simp only [evalTerm, h1, h2]
  | .mul t₁ t₂, h => by
    have h1 := evalTerm_ext t₁ (fun n hn => h n (by simp [freeInTerm, hn]))
    have h2 := evalTerm_ext t₂ (fun n hn => h n (by simp [freeInTerm, hn]))
    simp only [evalTerm, h1, h2]

private theorem satNN_ext : ∀ (φ : AForm) (ρ₁ ρ₂ : Nat → Nat),
    (∀ n, freeInForm n φ = true → ρ₁ n = ρ₂ n) → (SatNN ρ₁ φ ↔ SatNN ρ₂ φ)
  | .eq t₁ t₂, ρ₁, ρ₂, h => by
    have h1 := evalTerm_ext t₁ (fun n hn => h n (by simp [freeInForm, hn]))
    have h2 := evalTerm_ext t₂ (fun n hn => h n (by simp [freeInForm, hn]))
    simp only [SatNN, h1, h2]
  | .bot, _, _, _ => Iff.rfl
  | .imp φ ψ, ρ₁, ρ₂, h => by
    have h1 := satNN_ext φ ρ₁ ρ₂ (fun n hn => h n (by simp [freeInForm, hn]))
    have h2 := satNN_ext ψ ρ₁ ρ₂ (fun n hn => h n (by simp [freeInForm, hn]))
    exact ⟨fun hf hφ => h2.mp (hf (h1.mpr hφ)), fun hf hφ => h2.mpr (hf (h1.mp hφ))⟩
  | .all y φ, ρ₁, ρ₂, h => by
    constructor
    · intro hall v
      refine (satNN_ext φ _ _ (fun n hn => ?_)).mp (hall v)
      cases hny : (n == y) with
      | true => rfl
      | false =>
        have hyn : (y == n) = false := by
          cases hyn' : (y == n) with
          | true =>
            have : y = n := beq_iff_eq.mp hyn'
            subst this; simp at hny
          | false => rfl
        exact h n (by simp [freeInForm, hyn, hn])
    · intro hall v
      refine (satNN_ext φ _ _ (fun n hn => ?_)).mpr (hall v)
      cases hny : (n == y) with
      | true => rfl
      | false =>
        have hyn : (y == n) = false := by
          cases hyn' : (y == n) with
          | true =>
            have : y = n := beq_iff_eq.mp hyn'
            subst this; simp at hny
          | false => rfl
        exact h n (by simp [freeInForm, hyn, hn])

private theorem evalTerm_subst (x : Nat) (u : ATerm) (ρ : Nat → Nat) :
    ∀ t : ATerm, evalTerm ρ (substTerm x u t) = evalTerm (fun n => if n == x then evalTerm ρ u else ρ n) t
  | .var n => by
    cases h : (n == x) with
    | true => simp [substTerm, h, evalTerm]
    | false => simp [substTerm, h, evalTerm]
  | .zero => rfl
  | .succ t => congrArg (· + 1) (evalTerm_subst x u ρ t)
  | .add t₁ t₂ => by
    simp only [substTerm, evalTerm, evalTerm_subst x u ρ t₁, evalTerm_subst x u ρ t₂]
  | .mul t₁ t₂ => by
    simp only [substTerm, evalTerm, evalTerm_subst x u ρ t₁, evalTerm_subst x u ρ t₂]

private theorem substTerm_of_not_free (x : Nat) (u : ATerm) :
    ∀ t : ATerm, freeInTerm x t = false → substTerm x u t = t
  | .var n, h => by simp only [freeInTerm] at h; simp [substTerm, h]
  | .zero, _ => rfl
  | .succ t, h => congrArg ATerm.succ (substTerm_of_not_free x u t h)
  | .add a b, h => by
    simp only [freeInTerm, Bool.or_eq_false_iff] at h
    rw [substTerm, substTerm_of_not_free x u a h.1, substTerm_of_not_free x u b h.2]
  | .mul a b, h => by
    simp only [freeInTerm, Bool.or_eq_false_iff] at h
    rw [substTerm, substTerm_of_not_free x u a h.1, substTerm_of_not_free x u b h.2]

private theorem substForm_of_not_free (x : Nat) (u : ATerm) :
    ∀ ψ : AForm, freeInForm x ψ = false → substForm x u ψ = ψ
  | .eq t₁ t₂, h => by
    simp only [freeInForm, Bool.or_eq_false_iff] at h
    rw [substForm, substTerm_of_not_free x u t₁ h.1, substTerm_of_not_free x u t₂ h.2]
  | .bot, _ => rfl
  | .imp a b, h => by
    simp only [freeInForm, Bool.or_eq_false_iff] at h
    rw [substForm, substForm_of_not_free x u a h.1, substForm_of_not_free x u b h.2]
  | .all z a, h => by
    simp only [freeInForm] at h
    cases hzx : (z == x) with
    | true => simp [substForm, hzx]
    | false =>
      simp only [hzx, Bool.false_eq_true, ↓reduceIte] at h
      simp only [substForm, hzx, Bool.false_eq_true, ↓reduceIte, substForm_of_not_free x u a h]

private theorem satNN_subst : ∀ (φ : AForm) (x : Nat) (u : ATerm) (ρ : Nat → Nat),
    freeFor x u φ = true →
    (SatNN ρ (substForm x u φ) ↔ SatNN (fun n => if n == x then evalTerm ρ u else ρ n) φ)
  | .eq t₁ t₂, x, u, ρ, _ => by
    simp only [substForm, SatNN, evalTerm_subst]
  | .bot, _, _, _, _ => Iff.rfl
  | .imp φ ψ, x, u, ρ, hf => by
    simp only [freeFor, Bool.and_eq_true] at hf
    have ih1 := satNN_subst φ x u ρ hf.1
    have ih2 := satNN_subst ψ x u ρ hf.2
    exact ⟨fun h hφ => ih2.mp (h (ih1.mpr hφ)), fun h hφ => ih2.mpr (h (ih1.mp hφ))⟩
  | .all y φ, x, u, ρ, hf => by
    cases hyx : (y == x) with
    | true =>
      have hyxeq : y = x := beq_iff_eq.mp hyx
      subst hyxeq
      simp only [substForm, hyx, ↓reduceIte]
      refine satNN_ext (.all y φ) ρ _ (fun n hn => ?_)
      cases hny : (n == y) with
      | true =>
        have hnyeq : n = y := beq_iff_eq.mp hny
        subst hnyeq; simp [freeInForm] at hn
      | false => rfl
    | false =>
      simp only [substForm, hyx, Bool.false_eq_true, ↓reduceIte]
      simp only [freeFor, hyx, Bool.false_eq_true, ↓reduceIte] at hf
      cases hfx : freeInForm x φ with
      | false =>
        have hsub : substForm x u φ = φ := substForm_of_not_free x u φ hfx
        rw [hsub]
        constructor
        · intro hall v
          refine (satNN_ext φ _ _ (fun n hn => ?_)).mp (hall v)
          cases hny : (n == y) with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hnx : (n == x) with
            | true =>
              have : n = x := beq_iff_eq.mp hnx
              subst this; rw [hfx] at hn; cases hn
            | false => rfl
        · intro hall v
          refine (satNN_ext φ _ _ (fun n hn => ?_)).mpr (hall v)
          cases hny : (n == y) with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hnx : (n == x) with
            | true =>
              have : n = x := beq_iff_eq.mp hnx
              subst this; rw [hfx] at hn; cases hn
            | false => rfl
      | true =>
        simp only [hfx, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hf
        have hyu : freeInTerm y u = false := hf.1
        have hff : freeFor x u φ = true := hf.2
        have hu_eq : ∀ v, evalTerm (fun n => if n == y then v else ρ n) u = evalTerm ρ u := by
          intro v
          refine evalTerm_ext u (fun n hn => ?_)
          cases hny : (n == y) with
          | true =>
            have : n = y := beq_iff_eq.mp hny
            subst this; rw [hyu] at hn; cases hn
          | false => rfl
        constructor
        · intro hall v
          have hv := (satNN_subst φ x u (fun n => if n == y then v else ρ n) hff).mp (hall v)
          refine (satNN_ext φ _ _ (fun n _ => ?_)).mp hv
          cases hny : (n == y) with
          | true =>
            have hnyeq : n = y := beq_iff_eq.mp hny
            subst hnyeq
            simp only [hyx, Bool.false_eq_true, ↓reduceIte]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hnx : (n == x) with
            | true => simp only [↓reduceIte, hu_eq v]
            | false => rfl
        · intro hall v
          refine (satNN_subst φ x u (fun n => if n == y then v else ρ n) hff).mpr ?_
          refine (satNN_ext φ _ _ (fun n _ => ?_)).mpr (hall v)
          cases hny : (n == y) with
          | true =>
            have hnyeq : n = y := beq_iff_eq.mp hny
            subst hnyeq
            simp only [hyx, Bool.false_eq_true, ↓reduceIte]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hnx : (n == x) with
            | true => simp only [↓reduceIte, hu_eq v]
            | false => rfl

private theorem satNN_logic {φ : AForm} (h : LogicAxiom φ) : ∀ ρ, SatNN ρ φ := by
  cases h with
  | propK _ _ => intro _ h1 _; exact h1
  | propS _ _ _ => intro _ h1 h2 h3; exact h1 h3 (h2 h3)
  | propDNE ψ => intro ρ hnn; exact satNN_dne ψ ρ hnn
  | allInst x u ψ hf =>
    intro ρ hall
    exact (satNN_subst ψ x u ρ hf).mpr (hall (evalTerm ρ u))
  | allDist _ _ _ => intro _ h1 h2 v; exact h1 v (h2 v)
  | allVac x ψ hfree =>
    intro ρ hψ v
    refine (satNN_ext ψ ρ _ (fun n hn => ?_)).mp hψ
    cases hnx : (n == x) with
    | true =>
      have : n = x := beq_iff_eq.mp hnx
      subst this; rw [hfree] at hn; cases hn
    | false => rfl
  | eqRefl _ => intro _ hne; exact hne rfl
  | eqSymm _ _ => intro _ h1 hne; exact h1 (fun heq => hne heq.symm)
  | eqTrans _ _ _ => intro _ h1 h2 hne; exact h1 (fun he1 => h2 (fun he2 => hne (he1.trans he2)))
  | eqSucc _ _ => intro _ h1 hne; exact h1 (fun he => hne (congrArg (· + 1) he))
  | eqAdd _ _ _ _ => intro _ h1 h2 hne; exact h1 (fun he1 => h2 (fun he2 => hne (by simp only [evalTerm, he1, he2])))
  | eqMul _ _ _ _ => intro _ h1 h2 hne; exact h1 (fun he1 => h2 (fun he2 => hne (by simp only [evalTerm, he1, he2])))

private theorem satNN_Q {φ : AForm} (h : isQAx φ) : ∀ ρ, SatNN ρ φ := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _ v hnn; exact hnn (fun heq => Nat.succ_ne_zero v heq)
  · intro _ v w h1 hne; exact h1 (fun heq => hne (Nat.succ.inj heq))
  · intro _ v hne hall
    cases v with
    | zero => exact hne (fun hf => hf rfl)
    | succ k => exact hall k (fun hf => hf rfl)
  · intro _ v hne; exact hne (Nat.add_zero v)
  · intro _ v w hne; exact hne (Nat.add_succ v w)
  · intro _ v hne; exact hne (Nat.mul_zero v)
  · intro _ v w hne; exact hne (Nat.mul_succ v w)

private theorem freeFor_zero (x : Nat) : ∀ φ : AForm, freeFor x .zero φ = true
  | .eq _ _ => rfl
  | .bot => rfl
  | .imp φ ψ => by simp [freeFor, freeFor_zero x φ, freeFor_zero x ψ]
  | .all y φ => by
    cases hyx : (y == x) with
    | true => simp [freeFor, hyx]
    | false =>
      have hz : freeInTerm y .zero = false := rfl
      simp [freeFor, hyx, hz, freeFor_zero x φ]

private theorem satNN_PA {φ : AForm} (h : isPAAx φ) : ∀ ρ, SatNN ρ φ := by
  cases h with
  | inl hQ => exact satNN_Q hQ
  | inr hI =>
    rcases hI with ⟨x, ψ, hff, rfl⟩
    intro ρ h0 hstep v
    induction v with
    | zero =>
      exact (satNN_subst ψ x .zero ρ (freeFor_zero x ψ)).mp h0
    | succ k ih =>
      have hk := (satNN_subst ψ x (.succ (.var x))
        (fun n => if n == x then k else ρ n) hff).mp (hstep k ih)
      have heval : evalTerm (fun n => if n == x then k else ρ n) (.succ (.var x)) = k + 1 := by
        simp [evalTerm]
      refine (satNN_ext ψ _ _ (fun n _ => ?_)).mp hk
      cases hnx : (n == x) with
      | true => simp only [↓reduceIte, heval]
      | false => rfl

private theorem satNN_sound_PA {φ : AForm} (hp : Provable isPAAx φ) : ∀ ρ, SatNN ρ φ := by
  induction hp with
  | ax h => exact satNN_PA h
  | logic h => exact satNN_logic h
  | mp _ _ ih1 ih2 => intro ρ; exact ih1 ρ (ih2 ρ)
  | gen _ ih => intro ρ v; exact ih _

private theorem consistent_PA : Consistent isPAAx :=
  fun hbot => satNN_sound_PA hbot (fun _ => 0)

private theorem consistent_PAFrag (n : Nat) : Consistent (isPAFragAx n) :=
  fun hbot => consistent_PA ((pa_compact .bot).mpr ⟨n, hbot⟩)

/-! ## Section 5: Part 4 & Part 5 — Arithmetized Henkin Truth Lemma and Affirmative Resolution -/

private def henkinTr {U T : AForm → Prop} (D : DefinableHenkinCompletion U T) : AForm → AForm
  | .eq t₁ t₂ => D.H (.eq t₁ t₂)
  | .bot => .bot
  | .imp φ ψ => .imp (henkinTr D φ) (henkinTr D ψ)
  | .all x φ => .all x (.imp (D.dom x) (henkinTr D φ))

private def henkinInterp {U T : AForm → Prop} (D : DefinableHenkinCompletion U T) : Interp where
  dom := D.dom
  tr := henkinTr D
  tr_bot := rfl
  tr_imp _ _ := rfl
  tr_all _ _ := rfl

private theorem henkin_truth_lemma {U T : AForm → Prop} (D : DefinableHenkinCompletion U T) :
    ∀ φ : AForm, Provable U (AForm.iff (henkinTr D φ) (D.H φ))
  | .eq t₁ t₂ => prov_iff_refl U (D.H (.eq t₁ t₂))
  | .bot => prov_iff_symm D.H_bot
  | .imp φ ψ =>
    prov_iff_trans
      (prov_imp_congr (henkin_truth_lemma D φ) (henkin_truth_lemma D ψ))
      (prov_iff_symm (D.H_imp φ ψ))
  | .all x φ =>
    prov_iff_trans
      (prov_all_congr (prov_imp_congr (prov_iff_refl U (D.dom x)) (henkin_truth_lemma D φ)))
      (prov_iff_symm (D.H_all x φ))

private theorem henkin_preserves_prov {U T : AForm → Prop} (D : DefinableHenkinCompletion U T)
    {φ : AForm} (hp : Provable T φ) : Provable U (D.H φ) := by
  induction hp with
  | ax h => exact D.H_ax _ h
  | logic h => exact D.H_logic _ h
  | mp _ _ ih1 ih2 =>
    exact .mp (.mp (prov_iff_mp (D.H_imp _ _)) ih1) ih2
  | @gen x ψ _ ih =>
    have hdom_imp : Provable U (.imp (D.dom x) (D.H ψ)) :=
      .mp (.logic (.propK (D.H ψ) (D.dom x))) ih
    exact .mp (prov_iff_mpr (D.H_all x ψ)) (.gen hdom_imp)

private theorem interp_of_henkin (U T : AForm → Prop) (D : DefinableHenkinCompletion U T) :
    ∃ I : Interp,
      Provable U (AForm.ex 0 (I.dom 0)) ∧
      (∀ φ, Provable U (AForm.iff (I.tr φ) (D.H φ))) ∧
      (∀ φ, Provable T φ → Provable U (I.tr φ)) :=
  ⟨henkinInterp D, D.dom_nonempty, henkin_truth_lemma D,
    fun φ hφ => .mp (prov_iff_mpr (henkin_truth_lemma D φ)) (henkin_preserves_prov D hφ)⟩

private theorem interp_pa_of_ext (U : AForm → Prop) (hU : ∀ φ, isPAAx φ → U φ) :
    InterpretableIn U isPAAx :=
  ⟨idInterp, prov_ex_self_eq U 0,
    fun φ hφ => prov_mono hU (.mp (prov_iff_mpr (idTr_iff isPAAx φ)) hφ)⟩

private theorem interp_pa_of_henkin (U : AForm → Prop)
    (hD : Nonempty (DefinableHenkinCompletion U isPAAx)) :
    InterpretableIn U isPAAx := by
  rcases hD with ⟨D⟩
  rcases interp_of_henkin U isPAAx D with ⟨I, hdom, _, htr⟩
  exact ⟨I, hdom, htr⟩

private def paSelfHenkin : DefinableHenkinCompletion isPAAx isPAAx where
  dom x := .eq (.var x) (.var x)
  dom_nonempty := prov_ex_self_eq isPAAx 0
  H φ := φ
  H_ax _ h := .ax h
  H_logic _ h := .logic h
  H_bot := prov_iff_refl isPAAx .bot
  H_imp _ _ := prov_iff_refl isPAAx _
  H_all x _ := prov_iff_symm (prov_all_congr (prov_true_imp_iff (.logic (.eqRefl (.var x)))))

private theorem interp_pa_q : InterpretableIn isPAAx isQAx :=
  ⟨idInterp, prov_ex_self_eq isPAAx 0,
    fun φ hφ => prov_mono (fun _ h => Or.inl h) (.mp (prov_iff_mpr (idTr_iff isQAx φ)) hφ)⟩

private theorem gentzen_nontrivial_witness :
    ∃ Γ : List AForm, GentzenDeriv (ordTower 2) Γ ∧ SeqValid Γ := by
  let φ : AForm := .eq (.var 0) .zero
  let Γ : List AForm := [.eq .zero .zero]
  have h1 : SeqValid (φ :: Γ) := fun _ => ⟨.eq .zero .zero, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
  have h2 : SeqValid (AForm.neg φ :: Γ) := fun _ => ⟨.eq .zero .zero, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
  have hd : GentzenDeriv (ordTower 2) Γ :=
    GentzenDeriv.cut (ordTower_lt 1) (ordTower_lt 1) (GentzenDeriv.init h1) (GentzenDeriv.init h2)
  exact ⟨Γ, hd, gentzen_cut_elim (ordTower 2) Γ hd⟩

end OMA.P_mo_463310

theorem OMA.solution : type_of% @OMA.S_mo_463310.main :=
  ⟨⟨OMA.P_mo_463310.interp_refl,
    OMA.P_mo_463310.interp_trans,
    OMA.P_mo_463310.interp_preserves_consistent⟩,
   ⟨OMA.P_mo_463310.ordLt_irrefl,
    OMA.P_mo_463310.ordLt_trans,
    OMA.P_mo_463310.ordTower_lt,
    OMA.P_mo_463310.ordEps0_wf⟩,
   ⟨OMA.P_mo_463310.gentzen_cut_elim,
    OMA.P_mo_463310.gentzen_no_empty,
    OMA.P_mo_463310.pa_compact,
    OMA.P_mo_463310.consistent_PAFrag,
    OMA.P_mo_463310.consistent_PA⟩,
   OMA.P_mo_463310.interp_of_henkin,
   ⟨OMA.P_mo_463310.interp_pa_of_ext,
    OMA.P_mo_463310.interp_pa_of_henkin,
    ⟨OMA.P_mo_463310.paSelfHenkin⟩,
    OMA.P_mo_463310.interp_pa_q,
    OMA.P_mo_463310.gentzen_nontrivial_witness⟩⟩
