import OMAStatements.S_mo_484505

open OMA.S_mo_484505

theorem OMA.solution : type_of% @OMA.S_mo_484505.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Atom I φ
    refine ⟨?_, ?_⟩
    · intro h
      exact IPrv.mp h (IPrv.mp (IPrv.ax_lob φ) (IPrv.nec h))
    · intro h
      exact IPrv.mp h (IPrv.mp (IPrv.ax_lob (.bot : IForm Atom I)) (IPrv.nec h))
  · intro Atom I φ
    apply IPrv.r_conj_intro
    intro i
    exact IPrv.mp (IPrv.ax_K (.conj φ) (φ i)) (IPrv.nec (IPrv.ax_conj_elim φ i))
  · intro Atom I W R htrans hwf V φ w
    refine ⟨?_, ?_⟩
    · intro hprv
      induction hprv generalizing w with
      | ax_k φ ψ =>
          intro hφ _
          exact hφ
      | ax_s φ ψ χ =>
          intro h1 h2 hφ
          exact h1 hφ (h2 hφ)
      | ax_dne φ =>
          intro hn
          exact Classical.byContradiction fun h => hn fun hφ => h hφ
      | ax_conj_elim φ i =>
          intro h
          exact h i
      | r_conj_intro ψ φ _ ih =>
          intro hψ i
          exact ih i w hψ
      | ax_K φ ψ =>
          intro h1 h2 v hv
          exact h1 v hv (h2 v hv)
      | ax_4 φ =>
          intro h v hv u hu
          exact h u (htrans w v u hv hu)
      | ax_lob φ =>
          intro h v hwv
          have hind : ∀ x : W, R w x → eval V R φ x := by
            intro x
            refine hwf.induction x (C := fun x => R w x → eval V R φ x) ?_
            intro y ih hwy
            exact h y hwy fun z hyz => ih z hyz (htrans w y z hwy hyz)
          exact hind v hwv
      | mp _ _ ih1 ih2 =>
          exact ih1 w (ih2 w)
      | nec _ ih =>
          intro v _
          exact ih v
    · intro ψ
      exact ⟨fun h i v hv => h v hv i, fun h v hv i => h i v hv⟩
  · intro Atom I W a R hvalid
    refine ⟨?_, ?_⟩
    · intro x y z hxy hyz
      apply Classical.byContradiction
      intro hnxz
      let V : Atom → W → Prop := fun _ u => u ≠ y ∧ u ≠ z
      have hbox : eval V R (.box (.imp (.box (.var a)) (.var a)) : IForm Atom I) x := by
        intro v hxv hbv
        by_cases hvy : v = y
        · exfalso
          subst hvy
          exact (hbv z hyz).2 rfl
        · refine ⟨hvy, ?_⟩
          intro hvz
          subst hvz
          exact hnxz hxv
      have hres : eval V R (.box (.var a) : IForm Atom I) x :=
        hvalid V x hbox
      exact (hres y hxy).1 rfl
    · rintro ⟨f, hf⟩
      let V : Atom → W → Prop := fun _ u => ∀ n : Nat, u ≠ f n
      have hbox : eval V R (.box (.imp (.box (.var a)) (.var a)) : IForm Atom I) (f 0) := by
        intro v _ hbv n hvn
        subst hvn
        exact hbv (f (n + 1)) (hf n) (n + 1) rfl
      have hres : eval V R (.box (.var a) : IForm Atom I) (f 0) :=
        hvalid V (f 0) hbox
      exact hres (f 1) (hf 0) 1 rfl
  · intro L imp Pr Thm hmp hnec hK h4 hS hKp hdiag φ hφ
    have hcomp : ∀ p q r, Thm (imp q r) → Thm (imp p q) → Thm (imp p r) := by
      intro p q r hqr hpq
      exact hmp _ _ (hS p q r (hmp _ _ (hKp (imp q r) p) hqr)) hpq
    rcases hdiag φ with ⟨ψ, hψ1, hψ2⟩
    have hPr1 : Thm (imp (Pr ψ) (Pr (imp (Pr ψ) φ))) :=
      hmp _ _ (hK ψ (imp (Pr ψ) φ)) (hnec _ hψ1)
    have hPr2 : Thm (imp (Pr ψ) (imp (Pr (Pr ψ)) (Pr φ))) :=
      hcomp (Pr ψ) (Pr (imp (Pr ψ) φ)) (imp (Pr (Pr ψ)) (Pr φ)) (hK (Pr ψ) φ) hPr1
    have hPr3 : Thm (imp (Pr ψ) (Pr φ)) :=
      hmp _ _ (hS (Pr ψ) (Pr (Pr ψ)) (Pr φ) hPr2) (h4 ψ)
    have hPrφ : Thm (imp (Pr ψ) φ) :=
      hcomp (Pr ψ) (Pr φ) φ hφ hPr3
    have hψ : Thm ψ := hmp _ _ hψ2 hPrφ
    exact hmp _ _ hPrφ (hnec _ hψ)
