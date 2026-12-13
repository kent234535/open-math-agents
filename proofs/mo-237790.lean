import OMAStatements.S_mo_237790

open OMA.S_mo_237790

namespace OMA_mo_237790_Proof

/-! ### Part 1: Löb's Theorem and Gödel's Second Incompleteness Theorem from D1–D3 -/

private lemma lob_theorem (T : Form → Prop) (hT : satisfiesLobDerivability T)
    (φ ψ : Form)
    (h1 : T (Form.imp φ (Form.imp (Form.box φ) ψ)))
    (h2 : T (Form.imp (Form.imp (Form.box φ) ψ) φ))
    (h3 : T (Form.imp (Form.box ψ) ψ)) :
    T ψ := by
  rcases hT with ⟨hpl1, hpl2, _, hmp, hnec, hK, h4⟩
  have syl : ∀ {a b c : Form}, T (Form.imp a b) → T (Form.imp b c) → T (Form.imp a c) := by
    intro a b c hab hbc
    exact hmp _ _ (hmp _ _ (hpl2 a b c) (hmp _ _ (hpl1 (Form.imp b c) a) hbc)) hab
  have hstep1 : T (Form.box (Form.imp φ (Form.imp (Form.box φ) ψ))) := hnec _ h1
  have hstep2 : T (Form.imp (Form.box φ) (Form.box (Form.imp (Form.box φ) ψ))) :=
    hmp _ _ (hK φ (Form.imp (Form.box φ) ψ)) hstep1
  have hstep3 : T (Form.imp (Form.box (Form.imp (Form.box φ) ψ))
      (Form.imp (Form.box (Form.box φ)) (Form.box ψ))) :=
    hK (Form.box φ) ψ
  have hstep4 : T (Form.imp (Form.box φ) (Form.imp (Form.box (Form.box φ)) (Form.box ψ))) :=
    syl hstep2 hstep3
  have hstep5 : T (Form.imp (Form.box φ) (Form.box ψ)) :=
    hmp _ _ (hmp _ _ (hpl2 (Form.box φ) (Form.box (Form.box φ)) (Form.box ψ)) hstep4) (h4 φ)
  have hstep6 : T (Form.imp (Form.box φ) ψ) := syl hstep5 h3
  have hstep7 : T φ := hmp _ _ h2 hstep6
  have hstep8 : T (Form.box φ) := hnec φ hstep7
  exact hmp _ _ hstep6 hstep8

/-! ### Part 2a: Minimality of `K4` -/

private lemma prov_ax_satisfiesLob {ax : Form → Prop}
    (hK : ∀ a b, ax (Form.imp (Form.box (Form.imp a b)) (Form.imp (Form.box a) (Form.box b))))
    (h4 : ∀ a, ax (Form.imp (Form.box a) (Form.box (Form.box a)))) :
    satisfiesLobDerivability (Prov true ax) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ ψ; exact Prov.pl1
  · intro φ ψ χ; exact Prov.pl2
  · intro φ; exact Prov.pl3
  · intro φ ψ hpq hp; exact Prov.mp hpq hp
  · intro φ hp; exact Prov.nec_rule rfl hp
  · intro φ ψ; exact Prov.ax_rule (hK φ ψ)
  · intro φ; exact Prov.ax_rule (h4 φ)

private lemma k4_minimal (T : Form → Prop) (hT : satisfiesLobDerivability T)
    (φ : Form) (h : Prov true axK4 φ) : T φ := by
  rcases hT with ⟨hpl1, hpl2, hpl3, hmp, hnec, hK, h4⟩
  induction h with
  | ax_rule hax =>
      rcases hax with ⟨a, b, rfl⟩ | ⟨a, rfl⟩
      · exact hK a b
      · exact h4 a
  | pl1 => exact hpl1 _ _
  | pl2 => exact hpl2 _ _ _
  | pl3 => exact hpl3 _
  | mp _ _ ih1 ih2 => exact hmp _ _ ih1 ih2
  | nec_rule _ _ ih => exact hnec _ ih

/-! ### Part 2b & 3: Computable Finite Kripke Semantics & Countermodels -/

private def forcesBool {k : Nat} (R : Fin k → Fin k → Bool) (V : Fin k → Nat → Bool) :
    Form → Fin k → Bool
  | Form.bot, _ => false
  | Form.atom p, w => V w p
  | Form.imp φ ψ, w => !forcesBool R V φ w || forcesBool R V ψ w
  | Form.box φ, w => (List.finRange k).all fun v => !R w v || forcesBool R V φ v

private lemma forcesBool_imp_iff {k : Nat} (R : Fin k → Fin k → Bool) (V : Fin k → Nat → Bool)
    (φ ψ : Form) (w : Fin k) :
    forcesBool R V (Form.imp φ ψ) w = true ↔
      (forcesBool R V φ w = true → forcesBool R V ψ w = true) := by
  simp only [forcesBool]
  cases forcesBool R V φ w <;> cases forcesBool R V ψ w <;> simp

private lemma forcesBool_box_iff {k : Nat} (R : Fin k → Fin k → Bool) (V : Fin k → Nat → Bool)
    (φ : Form) (w : Fin k) :
    forcesBool R V (Form.box φ) w = true ↔
      (∀ v : Fin k, R w v = true → forcesBool R V φ v = true) := by
  simp only [forcesBool, List.all_eq_true]
  constructor
  · intro h v hv
    have hmem := h v (List.mem_finRange v)
    rw [hv] at hmem
    simpa using hmem
  · intro h v _
    cases hrv : R w v with
    | false => simp
    | true => simp [h v hrv]

private lemma forcesBool_pl1 {k : Nat} (R : Fin k → Fin k → Bool) (V : Fin k → Nat → Bool)
    (φ ψ : Form) (w : Fin k) :
    forcesBool R V (Form.imp φ (Form.imp ψ φ)) w = true := by
  simp only [forcesBool]
  cases forcesBool R V φ w <;> cases forcesBool R V ψ w <;> rfl

private lemma forcesBool_pl2 {k : Nat} (R : Fin k → Fin k → Bool) (V : Fin k → Nat → Bool)
    (φ ψ χ : Form) (w : Fin k) :
    forcesBool R V
      (Form.imp (Form.imp φ (Form.imp ψ χ)) (Form.imp (Form.imp φ ψ) (Form.imp φ χ))) w = true := by
  simp only [forcesBool]
  cases forcesBool R V φ w <;> cases forcesBool R V ψ w <;> cases forcesBool R V χ w <;> rfl

private lemma forcesBool_pl3 {k : Nat} (R : Fin k → Fin k → Bool) (V : Fin k → Nat → Bool)
    (φ : Form) (w : Fin k) :
    forcesBool R V (Form.imp (Form.imp (Form.imp φ Form.bot) Form.bot) φ) w = true := by
  simp only [forcesBool]
  cases forcesBool R V φ w <;> rfl

private lemma forcesBool_K {k : Nat} (R : Fin k → Fin k → Bool) (V : Fin k → Nat → Bool)
    (a b : Form) (w : Fin k) :
    forcesBool R V (Form.imp (Form.box (Form.imp a b)) (Form.imp (Form.box a) (Form.box b))) w = true := by
  rw [forcesBool_imp_iff, forcesBool_imp_iff, forcesBool_box_iff, forcesBool_box_iff, forcesBool_box_iff]
  intro hab ha v hrv
  exact (forcesBool_imp_iff R V a b v).mp (hab v hrv) (ha v hrv)

private lemma forcesBool_4 {k : Nat} (R : Fin k → Fin k → Bool) (V : Fin k → Nat → Bool)
    (htrans : ∀ u v w : Fin k, R u v = true → R v w = true → R u w = true)
    (a : Form) (w : Fin k) :
    forcesBool R V (Form.imp (Form.box a) (Form.box (Form.box a))) w = true := by
  rw [forcesBool_imp_iff, forcesBool_box_iff, forcesBool_box_iff]
  intro ha v hrv
  rw [forcesBool_box_iff]
  intro u hvu
  exact ha u (htrans w v u hrv hvu)

private lemma sound_frame {k : Nat} (R : Fin k → Fin k → Bool) (V : Fin k → Nat → Bool)
    (ax : Form → Prop)
    (hax : ∀ φ, ax φ → ∀ w, forcesBool R V φ w = true)
    (φ : Form) (h : Prov true ax φ) :
    ∀ w : Fin k, forcesBool R V φ w = true := by
  induction h with
  | ax_rule ha => exact hax _ ha
  | pl1 => intro w; exact forcesBool_pl1 R V _ _ w
  | pl2 => intro w; exact forcesBool_pl2 R V _ _ _ w
  | pl3 => intro w; exact forcesBool_pl3 R V _ w
  | mp _ _ ih1 ih2 =>
      intro w
      exact (forcesBool_imp_iff R V _ _ w).mp (ih1 w) (ih2 w)
  | nec_rule _ _ ih =>
      intro w
      rw [forcesBool_box_iff]
      intro v _
      exact ih v

/-! #### Independence of `D3` (Axiom `4`) from `D1 + D2` (`K`) -/

private def R_nonTrans (u v : Fin 3) : Bool := decide (u.1 + 1 = v.1)
private def V_nonTrans (w : Fin 3) (_ : Nat) : Bool := decide (w.1 = 1)

private lemma d3_independent :
    ¬ Prov true isAxiomK (Form.imp (Form.box (Form.atom 0)) (Form.box (Form.box (Form.atom 0)))) := by
  intro h
  have hval := sound_frame R_nonTrans V_nonTrans isAxiomK
    (fun φ hφ w => by rcases hφ with ⟨a, b, rfl⟩; exact forcesBool_K _ _ a b w)
    _ h ⟨0, by decide⟩
  have hfalse : forcesBool R_nonTrans V_nonTrans
      (Form.imp (Form.box (Form.atom 0)) (Form.box (Form.box (Form.atom 0)))) ⟨0, by decide⟩ = false := by
    decide
  rw [hfalse] at hval
  exact Bool.noConfusion hval

/-! #### Independence of `D2` (Axiom `K`) from `D1 + D3` via 2-world neighborhood model -/

private def evalNoK (V : Fin 2 → Nat → Bool) : Form → Fin 2 → Bool
  | Form.bot, _ => false
  | Form.atom p, w => V w p
  | Form.imp φ ψ, w => !evalNoK V φ w || evalNoK V ψ w
  | Form.box φ, _ => evalNoK V φ ⟨0, by decide⟩ || evalNoK V φ ⟨1, by decide⟩

private def V_noK (w : Fin 2) (p : Nat) : Bool := decide (w.1 = 0 ∧ p = 0)

private lemma sound_noK (V : Fin 2 → Nat → Bool) (φ : Form) (h : Prov true isAxiom4 φ) :
    ∀ w : Fin 2, evalNoK V φ w = true := by
  induction h with
  | ax_rule ha =>
      rcases ha with ⟨a, rfl⟩
      intro w
      simp only [evalNoK]
      cases evalNoK V a ⟨0, by decide⟩ <;> cases evalNoK V a ⟨1, by decide⟩ <;> rfl
  | pl1 =>
      intro w; simp only [evalNoK]
      cases evalNoK V _ w <;> cases evalNoK V _ w <;> rfl
  | pl2 =>
      intro w; simp only [evalNoK]
      cases evalNoK V _ w <;> cases evalNoK V _ w <;> cases evalNoK V _ w <;> rfl
  | pl3 =>
      intro w; simp only [evalNoK]
      cases evalNoK V _ w <;> rfl
  | mp _ _ ih1 ih2 =>
      intro w
      have h1 := ih1 w
      have h2 := ih2 w
      simp only [evalNoK] at h1
      rw [h2] at h1
      simpa using h1
  | nec_rule _ _ ih =>
      intro w
      simp only [evalNoK, ih ⟨0, by decide⟩, Bool.true_or]

private lemma d2_independent :
    ¬ Prov true isAxiom4
      (Form.imp (Form.box (Form.imp (Form.atom 0) (Form.atom 1)))
        (Form.imp (Form.box (Form.atom 0)) (Form.box (Form.atom 1)))) := by
  intro h
  have hval := sound_noK V_noK _ h ⟨0, by decide⟩
  have hfalse : evalNoK V_noK
      (Form.imp (Form.box (Form.imp (Form.atom 0) (Form.atom 1)))
        (Form.imp (Form.box (Form.atom 0)) (Form.box (Form.atom 1)))) ⟨0, by decide⟩ = false := by
    decide
  rw [hfalse] at hval
  exact Bool.noConfusion hval

/-! #### Independence of `D1` (Necessitation) from `D2 + D3` -/

private def evalNoD1 : Form → Bool
  | Form.bot => false
  | Form.atom _ => false
  | Form.imp φ ψ => !evalNoD1 φ || evalNoD1 ψ
  | Form.box _ => false

private lemma sound_noD1 (φ : Form) (h : Prov false axK4 φ) : evalNoD1 φ = true := by
  induction h with
  | ax_rule ha =>
      rcases ha with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ <;> rfl
  | pl1 =>
      simp only [evalNoD1]
      cases evalNoD1 _ <;> cases evalNoD1 _ <;> rfl
  | pl2 =>
      simp only [evalNoD1]
      cases evalNoD1 _ <;> cases evalNoD1 _ <;> cases evalNoD1 _ <;> rfl
  | pl3 =>
      simp only [evalNoD1]
      cases evalNoD1 _ <;> rfl
  | mp _ _ ih1 ih2 =>
      simp only [evalNoD1] at ih1
      rw [ih2] at ih1
      simpa using ih1
  | nec_rule hne _ _ => exact Bool.noConfusion hne

private lemma d1_independent : ¬ Prov false axK4 (Form.box (Form.imp Form.bot Form.bot)) := by
  intro h
  have hval := sound_noD1 _ h
  exact Bool.noConfusion hval

/-! #### Independence of Löb's axiom `GL` and `¬Con` from `K4` (1-world reflexive frame) -/

private def R_refl (_ _ : Fin 1) : Bool := true
private def V_false (_ : Fin 1) (_ : Nat) : Bool := false

private lemma sound_k4_refl (φ : Form) (h : Prov true axK4 φ) :
    ∀ w : Fin 1, forcesBool R_refl V_false φ w = true := by
  refine sound_frame R_refl V_false axK4 (fun ψ hψ w => ?_) φ h
  rcases hψ with ⟨a, b, rfl⟩ | ⟨a, rfl⟩
  · exact forcesBool_K _ _ a b w
  · exact forcesBool_4 R_refl V_false (fun _ _ _ _ _ => rfl) a w

private lemma gl_independent_of_k4 :
    ¬ Prov true axK4
      (Form.imp (Form.box (Form.imp (Form.box (Form.atom 0)) (Form.atom 0)))
        (Form.box (Form.atom 0))) := by
  intro h
  have hval := sound_k4_refl _ h ⟨0, by decide⟩
  have hfalse : forcesBool R_refl V_false
      (Form.imp (Form.box (Form.imp (Form.box (Form.atom 0)) (Form.atom 0)))
        (Form.box (Form.atom 0))) ⟨0, by decide⟩ = false := by
    decide
  rw [hfalse] at hval
  exact Bool.noConfusion hval

private lemma not_con_independent_of_k4 :
    ¬ Prov true axK4 (Form.imp (Form.imp (Form.box Form.bot) Form.bot) Form.bot) := by
  intro h
  have hval := sound_k4_refl _ h ⟨0, by decide⟩
  have hfalse : forcesBool R_refl V_false
      (Form.imp (Form.imp (Form.box Form.bot) Form.bot) Form.bot) ⟨0, by decide⟩ = false := by
    decide
  rw [hfalse] at hval
  exact Bool.noConfusion hval

/-! ### Part 3: Consistency of `GL` and Strictly Descending Chain `GL₁ ⊋ GL₂ ⊋ ⋯ ⊋ GL` -/

private def R_chain (n : Nat) (u v : Fin (n + 1)) : Bool := decide (u.1 < v.1)
private def V_chain (n : Nat) (_ : Fin (n + 1)) (_ : Nat) : Bool := false

private lemma forcesBool_GL_chain (n : Nat) (a : Form) :
    ∀ d : Nat, ∀ w : Fin (n + 1), n - w.1 ≤ d →
      forcesBool (R_chain n) (V_chain n) (Form.box (Form.imp (Form.box a) a)) w = true →
      forcesBool (R_chain n) (V_chain n) (Form.box a) w = true := by
  intro d
  induction d with
  | zero =>
      intro w hw _
      rw [forcesBool_box_iff]
      intro v hrv
      have hlt : w.1 < v.1 := of_decide_eq_true hrv
      have hw' : w.1 < n + 1 := w.2
      have hv' : v.1 < n + 1 := v.2
      omega
  | succ d ih =>
      intro w hw hbox
      rw [forcesBool_box_iff] at hbox ⊢
      intro v hrv
      have hlt : w.1 < v.1 := of_decide_eq_true hrv
      have hv_imp : forcesBool (R_chain n) (V_chain n) (Form.imp (Form.box a) a) v = true :=
        hbox v hrv
      have hv_box_imp : forcesBool (R_chain n) (V_chain n)
          (Form.box (Form.imp (Form.box a) a)) v = true := by
        rw [forcesBool_box_iff]
        intro u hvu
        have hlt2 : v.1 < u.1 := of_decide_eq_true hvu
        exact hbox u (decide_eq_true (Nat.lt_trans hlt hlt2))
      have hv_dist : n - v.1 ≤ d := by
        have hw' : w.1 < n + 1 := w.2
        have hv' : v.1 < n + 1 := v.2
        omega
      have hv_boxa : forcesBool (R_chain n) (V_chain n) (Form.box a) v = true :=
        ih v hv_dist hv_box_imp
      exact (forcesBool_imp_iff _ _ _ _ v).mp hv_imp hv_boxa

private lemma forcesBool_boxIter_chain (n : Nat) :
    ∀ (k : Nat) (w : Fin (n + 1)),
      forcesBool (R_chain n) (V_chain n) (boxIter k Form.bot) w = true ↔ n < w.1 + k := by
  intro k
  induction k with
  | zero =>
      intro w
      simp only [boxIter, forcesBool, Nat.add_zero]
      constructor
      · intro h; exact Bool.noConfusion h
      · intro h; have := w.2; omega
  | succ k ih =>
      intro w
      simp only [boxIter]
      rw [forcesBool_box_iff]
      constructor
      · intro h
        by_cases hlt : n < w.1 + (k + 1)
        · exact hlt
        · have hv_lt : w.1 + 1 < n + 1 := by omega
          have hv := (ih ⟨w.1 + 1, hv_lt⟩).mp
            (h ⟨w.1 + 1, hv_lt⟩ (decide_eq_true (Nat.lt_succ_self w.1)))
          dsimp only at hv; omega
      · intro h v hrv
        have hlt : w.1 < v.1 := of_decide_eq_true hrv
        exact (ih v).mpr (by omega)

private lemma sound_GL_chain (n : Nat) (φ : Form) (h : Prov true axGL φ) :
    ∀ w : Fin (n + 1), forcesBool (R_chain n) (V_chain n) φ w = true := by
  refine sound_frame (R_chain n) (V_chain n) axGL (fun ψ hψ w => ?_) φ h
  rcases hψ with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact forcesBool_K _ _ a b w
  · exact forcesBool_4 (R_chain n) (V_chain n)
      (fun u v t huv hvt => decide_eq_true (Nat.lt_trans (of_decide_eq_true huv) (of_decide_eq_true hvt)))
      a w
  · rw [forcesBool_imp_iff]
    exact forcesBool_GL_chain n a (n - w.1) w (Nat.le_refl _)

private lemma sound_GLn_chain (n : Nat) (φ : Form) (h : Prov true (axGLn (n + 1)) φ) :
    ∀ w : Fin (n + 1), forcesBool (R_chain n) (V_chain n) φ w = true := by
  refine sound_frame (R_chain n) (V_chain n) (axGLn (n + 1)) (fun ψ hψ w => ?_) φ h
  rcases hψ with hgl | rfl
  · exact sound_GL_chain n ψ (Prov.ax_rule hgl) w
  · exact (forcesBool_boxIter_chain n (n + 1) w).mpr (by omega)

private lemma prov_mono {ax1 ax2 : Form → Prop} (hsub : ∀ φ, ax1 φ → Prov true ax2 φ)
    (φ : Form) (h : Prov true ax1 φ) : Prov true ax2 φ := by
  induction h with
  | ax_rule ha => exact hsub _ ha
  | pl1 => exact Prov.pl1
  | pl2 => exact Prov.pl2
  | pl3 => exact Prov.pl3
  | mp _ _ ih1 ih2 => exact Prov.mp ih1 ih2
  | nec_rule _ _ ih => exact Prov.nec_rule rfl ih

private lemma gl_hierarchy :
    satisfiesLobDerivability (Prov true axGL) ∧
    ¬ Prov true axGL Form.bot ∧
    (∀ n : Nat,
      satisfiesLobDerivability (Prov true (axGLn (n + 1))) ∧
      ¬ Prov true (axGLn (n + 1)) Form.bot ∧
      (∀ φ, Prov true axGL φ → Prov true (axGLn (n + 1)) φ) ∧
      (∀ φ, Prov true (axGLn (n + 1)) φ → Prov true (axGLn n) φ) ∧
      Prov true (axGLn n) (boxIter n Form.bot) ∧
      ¬ Prov true (axGLn (n + 1)) (boxIter n Form.bot) ∧
      ¬ Prov true axGL (boxIter n Form.bot)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact prov_ax_satisfiesLob
      (fun a b => Or.inl ⟨a, b, rfl⟩)
      (fun a => Or.inr (Or.inl ⟨a, rfl⟩))
  · intro hbot
    have h := sound_GL_chain 0 Form.bot hbot ⟨0, by decide⟩
    exact Bool.noConfusion h
  · intro n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact prov_ax_satisfiesLob
        (fun a b => Or.inl (Or.inl ⟨a, b, rfl⟩))
        (fun a => Or.inl (Or.inr (Or.inl ⟨a, rfl⟩)))
    · intro hbot
      have h := sound_GLn_chain n Form.bot hbot ⟨0, by omega⟩
      exact Bool.noConfusion h
    · intro φ hφ
      exact prov_mono (fun ψ hψ => Prov.ax_rule (Or.inl hψ)) φ hφ
    · intro φ hφ
      refine prov_mono (fun ψ hψ => ?_) φ hφ
      rcases hψ with hgl | rfl
      · exact Prov.ax_rule (Or.inl hgl)
      · exact Prov.nec_rule rfl (Prov.ax_rule (Or.inr rfl))
    · exact Prov.ax_rule (Or.inr rfl)
    · intro h
      have hval := (forcesBool_boxIter_chain n n ⟨0, by omega⟩).mp
        (sound_GLn_chain n (boxIter n Form.bot) h ⟨0, by omega⟩)
      dsimp only at hval; omega
    · intro h
      have hval := (forcesBool_boxIter_chain n n ⟨0, by omega⟩).mp
        (sound_GL_chain n (boxIter n Form.bot) h ⟨0, by omega⟩)
      dsimp only at hval; omega

end OMA_mo_237790_Proof

theorem OMA.solution : type_of% @OMA.S_mo_237790.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT φ ψ h1 h2 h3
    exact OMA_mo_237790_Proof.lob_theorem T hT φ ψ h1 h2 h3
  · intro T hT γ h1 h2 hcon
    exact OMA_mo_237790_Proof.lob_theorem T hT γ Form.bot h1 h2 hcon
  · refine ⟨OMA_mo_237790_Proof.prov_ax_satisfiesLob
        (fun a b => Or.inl ⟨a, b, rfl⟩)
        (fun a => Or.inr ⟨a, rfl⟩),
      OMA_mo_237790_Proof.k4_minimal⟩
  · exact OMA_mo_237790_Proof.d3_independent
  · exact OMA_mo_237790_Proof.d2_independent
  · exact OMA_mo_237790_Proof.d1_independent
  · exact OMA_mo_237790_Proof.gl_independent_of_k4
  · exact OMA_mo_237790_Proof.not_con_independent_of_k4
  · exact OMA_mo_237790_Proof.gl_hierarchy
