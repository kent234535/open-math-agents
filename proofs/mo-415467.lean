import OMAStatements.S_mo_415467

open OMA.S_mo_415467

/-! ### Section 0: Constructive Quotient Utilities -/

private def quotLift₂ {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a b₁ b₂, rb b₁ b₂ → f a b₁ = f a b₂)
    (hl : ∀ a₁ a₂ b, ra a₁ a₂ → f a₁ b = f a₂ b) :
    Quot ra → Quot rb → γ :=
  fun x y =>
    Quot.lift (fun a => Quot.lift (f a) (hr a) y)
      (fun a₁ a₂ h => Quot.inductionOn y (fun b => hl a₁ a₂ b h)) x

private theorem quot_exact_of_equiv {α : Type} {r : α → α → Prop}
    (hrefl : ∀ a, r a a) (hsymm : ∀ {a b}, r a b → r b a)
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop :=
    Quot.lift (fun x => r a x)
      (fun _ _ hxy => propext ⟨fun hax => htrans hax hxy, fun hay => htrans hay (hsymm hxy)⟩)
  have ha : P (Quot.mk r a) := hrefl a
  rw [h] at ha
  exact ha

/-! ### Section 1: Barycentric Path Algebra and $\pi_1(\mathrm{Sd}(M), c_0)$ -/

private def baryPathRev {M : StratifiedComplex} {a b : M.Cell} :
    BaryPath M a b → BaryPath M b a
  | .nil a => .nil a
  | .cons e p => (baryPathRev p).append (.cons e.rev (.nil a))

private theorem baryEdge_rev_rev {M : StratifiedComplex} {a b : M.Cell}
    (e : BaryEdge M a b) : e.rev.rev = e := by
  cases e <;> rfl

private theorem baryPath_append_nil {M : StratifiedComplex} {a b : M.Cell}
    (p : BaryPath M a b) : p.append (.nil b) = p := by
  induction p with
  | nil _ => rfl
  | cons e p ih => simp only [BaryPath.append, ih]

private theorem baryPath_append_assoc {M : StratifiedComplex} {a b c d : M.Cell}
    (p : BaryPath M a b) (q : BaryPath M b c) (r : BaryPath M c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | cons e p ih => simp only [BaryPath.append, ih]

private theorem baryHomotopy_cancel_left {M : StratifiedComplex} {a b c : M.Cell}
    (e : BaryEdge M a b) (p : BaryPath M a c) :
    BaryHomotopy M (.cons e (.cons e.rev p)) p := by
  have h1 : BaryPath.cons e (.cons e.rev p) =
      (BaryPath.cons e (.cons e.rev (.nil a))).append p := rfl
  rw [h1]
  exact BaryHomotopy.append_congr (BaryHomotopy.backtrack e) (BaryHomotopy.refl p)

private theorem baryHomotopy_rev_cancel_right {M : StratifiedComplex} {a b : M.Cell}
    (p : BaryPath M a b) :
    BaryHomotopy M (p.append (baryPathRev p)) (.nil a) := by
  induction p with
  | nil a => exact BaryHomotopy.refl _
  | cons e p ih =>
    dsimp only [BaryPath.append, baryPathRev]
    rw [← baryPath_append_assoc]
    have h1 : BaryHomotopy M (.cons e ((p.append (baryPathRev p)).append (.cons e.rev (.nil _))))
        (.cons e ((BaryPath.nil _).append (.cons e.rev (.nil _)))) :=
      BaryHomotopy.cons_congr e (BaryHomotopy.append_congr ih (BaryHomotopy.refl _))
    exact BaryHomotopy.trans h1 (BaryHomotopy.backtrack e)

private theorem baryHomotopy_rev_cancel_left {M : StratifiedComplex} {a b : M.Cell}
    (p : BaryPath M a b) :
    BaryHomotopy M ((baryPathRev p).append p) (.nil b) := by
  induction p with
  | nil a => exact BaryHomotopy.refl _
  | cons e p ih =>
    dsimp only [baryPathRev]
    rw [baryPath_append_assoc]
    have h1 : BaryHomotopy M (.cons e.rev (.cons e p)) p := by
      have h' := baryHomotopy_cancel_left e.rev p
      rw [baryEdge_rev_rev] at h'
      exact h'
    exact BaryHomotopy.trans (BaryHomotopy.append_congr (BaryHomotopy.refl _) h1) ih

private theorem baryHomotopy_rev {M : StratifiedComplex} {a b : M.Cell}
    {p q : BaryPath M a b} (h : BaryHomotopy M p q) :
    BaryHomotopy M (baryPathRev p) (baryPathRev q) := by
  have h1 : BaryHomotopy M (baryPathRev p) ((baryPathRev p).append (q.append (baryPathRev q))) := by
    have hr := BaryHomotopy.symm (baryHomotopy_rev_cancel_right q)
    have ha := BaryHomotopy.append_congr (BaryHomotopy.refl (baryPathRev p)) hr
    rw [baryPath_append_nil] at ha
    exact ha
  have h2 : BaryHomotopy M ((baryPathRev p).append (q.append (baryPathRev q)))
      ((baryPathRev p).append (p.append (baryPathRev q))) :=
    BaryHomotopy.append_congr (BaryHomotopy.refl _)
      (BaryHomotopy.append_congr (BaryHomotopy.symm h) (BaryHomotopy.refl _))
  have h3 : BaryHomotopy M (((baryPathRev p).append p).append (baryPathRev q)) (baryPathRev q) :=
    BaryHomotopy.append_congr (baryHomotopy_rev_cancel_left p) (BaryHomotopy.refl _)
  rw [baryPath_append_assoc] at h3
  exact BaryHomotopy.trans (BaryHomotopy.trans h1 h2) h3

private abbrev baryPi1Group (M : StratifiedComplex) (c₀ : M.Cell) : Group (BaryPi1 M c₀) where
  mul := quotLift₂ (fun p q => Quot.mk _ (p.append q))
    (fun _ _ _ h => Quot.sound (BaryHomotopy.append_congr (BaryHomotopy.refl _) h))
    (fun _ _ _ h => Quot.sound (BaryHomotopy.append_congr h (BaryHomotopy.refl _)))
  mul_assoc := fun x y z =>
    Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => Quot.inductionOn z (fun r =>
      congrArg (Quot.mk _) (baryPath_append_assoc p q r))))
  one := Quot.mk _ (.nil c₀)
  one_mul := fun x => Quot.inductionOn x (fun _ => rfl)
  mul_one := fun x => Quot.inductionOn x (fun p => congrArg (Quot.mk _) (baryPath_append_nil p))
  inv := Quot.lift (fun p => Quot.mk _ (baryPathRev p))
    (fun _ _ h => Quot.sound (baryHomotopy_rev h))
  inv_mul_cancel := fun x => Quot.inductionOn x (fun p =>
    Quot.sound (baryHomotopy_rev_cancel_left p))

/-! ### Section 2: Transverse Walk Algebra, $\pi_1^{\mathrm{trans}}(M, c_0)$, and Soundness -/

private def twRev {M : StratifiedComplex} {c₁ c₂ : M.Cell} :
    TransverseWalk M c₁ c₂ → TransverseWalk M c₂ c₁
  | .nil c hc => .nil c hc
  | .cons e p => (twRev p).append (.cons e.rev (.nil c₁ e.hc₁))

private theorem wallCrossing_rev_rev {M : StratifiedComplex} {c₁ c₂ : M.Cell}
    (e : WallCrossing M c₁ c₂) : e.rev.rev = e := by
  cases e; rfl

private theorem tw_append_nil {M : StratifiedComplex} {c₁ c₂ : M.Cell}
    (p : TransverseWalk M c₁ c₂) (hc₂ : M.codim c₂ = 0) :
    p.append (.nil c₂ hc₂) = p := by
  induction p with
  | nil _ _ => rfl
  | cons e p ih => simp only [TransverseWalk.append, ih]

private theorem tw_append_assoc {M : StratifiedComplex} {c₁ c₂ c₃ c₄ : M.Cell}
    (p : TransverseWalk M c₁ c₂) (q : TransverseWalk M c₂ c₃) (r : TransverseWalk M c₃ c₄) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ _ => rfl
  | cons e p ih => simp only [TransverseWalk.append, ih]

private theorem tw_start_codim {M : StratifiedComplex} {c₁ c₂ : M.Cell}
    (p : TransverseWalk M c₁ c₂) : M.codim c₁ = 0 := by
  cases p with
  | nil _ hc => exact hc
  | cons e _ => exact e.hc₁

private theorem tw_end_codim {M : StratifiedComplex} {c₁ c₂ : M.Cell}
    (p : TransverseWalk M c₁ c₂) : M.codim c₂ = 0 := by
  induction p with
  | nil _ hc => exact hc
  | cons _ _ ih => exact ih

private theorem tw_cancel_left {M : StratifiedComplex} {c₁ c₂ c₃ : M.Cell}
    (e : WallCrossing M c₁ c₂) (p : TransverseWalk M c₁ c₃) :
    TransverseHomotopy M (.cons e (.cons e.rev p)) p := by
  have h1 : TransverseWalk.cons e (.cons e.rev p) =
      (TransverseWalk.cons e (.cons e.rev (.nil c₁ e.hc₁))).append p := rfl
  rw [h1]
  exact TransverseHomotopy.append_congr (TransverseHomotopy.backtrack e) (TransverseHomotopy.refl p)

private theorem tw_rev_cancel_right {M : StratifiedComplex} {c₁ c₂ : M.Cell}
    (p : TransverseWalk M c₁ c₂) :
    TransverseHomotopy M (p.append (twRev p)) (.nil c₁ (tw_start_codim p)) := by
  induction p with
  | nil c hc => exact TransverseHomotopy.refl _
  | cons e p ih =>
    dsimp only [TransverseWalk.append, twRev, tw_start_codim]
    rw [← tw_append_assoc]
    have h1 : TransverseHomotopy M (.cons e ((p.append (twRev p)).append (.cons e.rev (.nil _ e.hc₁))))
        (.cons e ((TransverseWalk.nil _ (tw_start_codim p)).append (.cons e.rev (.nil _ e.hc₁)))) :=
      TransverseHomotopy.cons_congr e (TransverseHomotopy.append_congr ih (TransverseHomotopy.refl _))
    exact TransverseHomotopy.trans h1 (TransverseHomotopy.backtrack e)

private theorem tw_rev_cancel_left {M : StratifiedComplex} {c₁ c₂ : M.Cell}
    (p : TransverseWalk M c₁ c₂) :
    TransverseHomotopy M ((twRev p).append p) (.nil c₂ (tw_end_codim p)) := by
  induction p with
  | nil c hc => exact TransverseHomotopy.refl _
  | cons e p ih =>
    dsimp only [twRev, tw_end_codim]
    rw [tw_append_assoc]
    have h1 : TransverseHomotopy M (.cons e.rev (.cons e p)) p := by
      have h' := tw_cancel_left e.rev p
      rw [wallCrossing_rev_rev] at h'
      exact h'
    exact TransverseHomotopy.trans (TransverseHomotopy.append_congr (TransverseHomotopy.refl _) h1) ih

private theorem tw_homotopy_rev {M : StratifiedComplex} {c₁ c₂ : M.Cell}
    {p q : TransverseWalk M c₁ c₂} (h : TransverseHomotopy M p q) :
    TransverseHomotopy M (twRev p) (twRev q) := by
  have h1 : TransverseHomotopy M (twRev p) ((twRev p).append (q.append (twRev q))) := by
    have hr := TransverseHomotopy.symm (tw_rev_cancel_right q)
    have ha := TransverseHomotopy.append_congr (TransverseHomotopy.refl (twRev p)) hr
    rw [tw_append_nil] at ha
    exact ha
  have h2 : TransverseHomotopy M ((twRev p).append (q.append (twRev q)))
      ((twRev p).append (p.append (twRev q))) :=
    TransverseHomotopy.append_congr (TransverseHomotopy.refl _)
      (TransverseHomotopy.append_congr (TransverseHomotopy.symm h) (TransverseHomotopy.refl _))
  have h3 : TransverseHomotopy M (((twRev p).append p).append (twRev q)) (twRev q) :=
    TransverseHomotopy.append_congr (tw_rev_cancel_left p) (TransverseHomotopy.refl _)
  rw [tw_append_assoc] at h3
  exact TransverseHomotopy.trans (TransverseHomotopy.trans h1 h2) h3

private theorem tw_inStar_append {M : StratifiedComplex} {σ c₁ c₂ c₃ : M.Cell}
    {p : TransverseWalk M c₁ c₂} {q : TransverseWalk M c₂ c₃}
    (hp : p.InStarOf σ) (hq : q.InStarOf σ) : (p.append q).InStarOf σ := by
  induction p with
  | nil _ _ => exact hq
  | cons e p ih => exact ⟨hp.1, hp.2.1, ih hp.2.2 hq⟩

private theorem tw_inStar_end {M : StratifiedComplex} {σ c₁ c₂ : M.Cell}
    {p : TransverseWalk M c₁ c₂} (hp : p.InStarOf σ) : M.InStar σ c₂ := by
  induction p with
  | nil _ _ => exact hp
  | cons _ _ ih => exact ih hp.2.2

private theorem tw_inStar_rev {M : StratifiedComplex} {σ c₁ c₂ : M.Cell}
    {p : TransverseWalk M c₁ c₂} (hp : p.InStarOf σ) : (twRev p).InStarOf σ := by
  induction p with
  | nil _ _ => exact hp
  | cons e p ih =>
    dsimp only [twRev]
    exact tw_inStar_append (ih hp.2.2) ⟨hp.1,
      (by cases p with | nil _ _ => exact hp.2.2 | cons _ _ => exact hp.2.2.2.1), hp.2.1⟩

private theorem tw_inStar_mono {M : StratifiedComplex} {ρ σ c₁ c₂ : M.Cell}
    (hρσ : M.inc ρ σ) {p : TransverseWalk M c₁ c₂} (hp : p.InStarOf σ) :
    p.InStarOf ρ := by
  have step : ∀ {x : M.Cell}, M.InStar σ x → M.InStar ρ x := fun h => by
    rcases h with rfl | hinc
    · exact Or.inr hρσ
    · exact Or.inr (M.inc_trans hρσ hinc)
  induction p with
  | nil _ _ => exact step hp
  | cons e p ih => exact ⟨step hp.1, step hp.2.1, ih hp.2.2⟩

private theorem tw_toBaryPath_append {M : StratifiedComplex} {c₁ c₂ c₃ : M.Cell}
    (p : TransverseWalk M c₁ c₂) (q : TransverseWalk M c₂ c₃) :
    (p.append q).toBaryPath = p.toBaryPath.append q.toBaryPath := by
  induction p with
  | nil _ _ => rfl
  | cons e p ih => simp only [TransverseWalk.append, TransverseWalk.toBaryPath, BaryPath.append, ih]

/-- Core cone-contraction lemma in $\mathrm{Sd}(M)$: any transverse walk staying
in $\mathrm{Star}(\sigma)$ contracts to $\sigma$ via 2-simplex flag moves. -/
private theorem tw_inStar_cone_contract {M : StratifiedComplex} {σ c₁ c₂ : M.Cell}
    (w : TransverseWalk M c₁ c₂) (hstar : w.InStarOf σ)
    (h₁ : M.inc σ c₁) (h₂ : M.inc σ c₂) :
    BaryHomotopy M ((BaryPath.cons (.up h₁) w.toBaryPath).append (.cons (.down h₂) (.nil σ))) (.nil σ) := by
  induction w with
  | nil c _ =>
    dsimp only [TransverseWalk.toBaryPath, BaryPath.append]
    exact BaryHomotopy.backtrack (.up h₁)
  | cons e p ih =>
    rename_i c₁ c₂ c₃
    have h₁_step : BaryHomotopy M
        (.cons (.up h₁) (.cons (.down e.inc₁) (.cons (.up e.inc₂) (p.toBaryPath.append (.cons (.down h₂) (.nil σ))))))
        (.cons (.up (match hstar.1 with
          | Or.inl heq => heq ▸ e.inc₂
          | Or.inr hσw => M.inc_trans hσw e.inc₂))
          (p.toBaryPath.append (.cons (.down h₂) (.nil σ)))) := by
      rcases hstar.1 with rfl | hσw
      · exact baryHomotopy_cancel_left (.up e.inc₁) _
      · have htri1 : BaryHomotopy M (.cons (.up h₁) (.nil c₁))
            (.cons (.up hσw) (.cons (.up e.inc₁) (.nil c₁))) :=
          BaryHomotopy.symm (BaryHomotopy.tri_up hσw e.inc₁)
        have hstep1 := BaryHomotopy.append_congr htri1
          (BaryHomotopy.refl (.cons (.down e.inc₁) (.cons (.up e.inc₂) (p.toBaryPath.append (.cons (.down h₂) (.nil σ))))))
        dsimp only [BaryPath.append] at hstep1
        have hstep2 : BaryHomotopy M
            (.cons (.up hσw) (.cons (.up e.inc₁) (.cons (.down e.inc₁) (.cons (.up e.inc₂) (p.toBaryPath.append (.cons (.down h₂) (.nil σ)))))))
            (.cons (.up hσw) (.cons (.up e.inc₂) (p.toBaryPath.append (.cons (.down h₂) (.nil σ))))) :=
          BaryHomotopy.cons_congr (.up hσw) (baryHomotopy_cancel_left (.up e.inc₁) _)
        have hstep3 := BaryHomotopy.append_congr (BaryHomotopy.tri_up hσw e.inc₂)
          (BaryHomotopy.refl (p.toBaryPath.append (.cons (.down h₂) (.nil σ))))
        dsimp only [BaryPath.append] at hstep3
        exact BaryHomotopy.trans (BaryHomotopy.trans hstep1 hstep2) hstep3
    have h₂_inc : M.inc σ c₂ := by
      rcases hstar.1 with rfl | hσw
      · exact e.inc₂
      · exact M.inc_trans hσw e.inc₂
    dsimp only [TransverseWalk.toBaryPath, BaryPath.append]
    exact BaryHomotopy.trans h₁_step (ih hstar.2.2 h₂_inc h₂)

private theorem tw_inStar_loop_bary_null {M : StratifiedComplex} {r c : M.Cell}
    (hrc : M.inc r c) (w : TransverseWalk M c c) (hstar : w.InStarOf r) :
    BaryHomotopy M w.toBaryPath (.nil c) := by
  have h1 : BaryHomotopy M w.toBaryPath
      ((BaryPath.cons (.down hrc) (.cons (.up hrc) (.nil c))).append w.toBaryPath) :=
    BaryHomotopy.symm (BaryHomotopy.append_congr (BaryHomotopy.backtrack (.down hrc)) (BaryHomotopy.refl _))
  have h2 : BaryHomotopy M
      (((BaryPath.cons (.down hrc) (.cons (.up hrc) (.nil c))).append w.toBaryPath).append (.nil c))
      (((BaryPath.cons (.down hrc) (.cons (.up hrc) (.nil c))).append w.toBaryPath).append
        (.cons (.down hrc) (.cons (.up hrc) (.nil c)))) :=
    BaryHomotopy.append_congr (BaryHomotopy.refl _) (BaryHomotopy.symm (BaryHomotopy.backtrack (.down hrc)))
  rw [baryPath_append_nil] at h2
  have hcone := tw_inStar_cone_contract w hstar hrc hrc
  have h3 : BaryHomotopy M
      (.cons (.down hrc) (((BaryPath.cons (.up hrc) w.toBaryPath).append (.cons (.down hrc) (.nil r))).append (.cons (.up hrc) (.nil c))))
      (.cons (.down hrc) ((BaryPath.nil r).append (.cons (.up hrc) (.nil c)))) :=
    BaryHomotopy.cons_congr (.down hrc) (BaryHomotopy.append_congr hcone (BaryHomotopy.refl _))
  have hassoc :
      (((BaryPath.cons (.down hrc) (.cons (.up hrc) (.nil c))).append w.toBaryPath).append
        (.cons (.down hrc) (.cons (.up hrc) (.nil c)))) =
      .cons (.down hrc) (((BaryPath.cons (.up hrc) w.toBaryPath).append (.cons (.down hrc) (.nil r))).append (.cons (.up hrc) (.nil c))) := by
    dsimp only [BaryPath.append]
    rw [baryPath_append_assoc]
    rfl
  rw [hassoc] at h2
  exact BaryHomotopy.trans (BaryHomotopy.trans h1 h2) (BaryHomotopy.trans h3 (BaryHomotopy.backtrack (.down hrc)))

private theorem tw_homotopy_sound {M : StratifiedComplex} {c₁ c₂ : M.Cell}
    {w₁ w₂ : TransverseWalk M c₁ c₂} (h : TransverseHomotopy M w₁ w₂) :
    BaryHomotopy M w₁.toBaryPath w₂.toBaryPath := by
  induction h with
  | refl p => exact BaryHomotopy.refl _
  | symm _ ih => exact BaryHomotopy.symm ih
  | trans _ _ ih₁ ih₂ => exact BaryHomotopy.trans ih₁ ih₂
  | cons_congr e _ ih =>
    dsimp only [TransverseWalk.toBaryPath]
    exact BaryHomotopy.cons_congr (.down e.inc₁) (BaryHomotopy.cons_congr (.up e.inc₂) ih)
  | append_congr _ _ ih₁ ih₂ =>
    rw [tw_toBaryPath_append, tw_toBaryPath_append]
    exact BaryHomotopy.append_congr ih₁ ih₂
  | backtrack e =>
    dsimp only [TransverseWalk.toBaryPath, WallCrossing.rev]
    have h1 : BaryHomotopy M
        (.cons (.down e.inc₁) (.cons (.up e.inc₂) (.cons (.down e.inc₂) (.cons (.up e.inc₁) (.nil _)))))
        (.cons (.down e.inc₁) (.cons (.up e.inc₁) (.nil _))) :=
      BaryHomotopy.cons_congr (.down e.inc₁) (baryHomotopy_cancel_left (.up e.inc₂) _)
    exact BaryHomotopy.trans h1 (BaryHomotopy.backtrack (.down e.inc₁))
  | ridge_contract hr hc w hstar =>
    rename_i r c
    have hrc : M.inc r c := by
      rcases tw_inStar_end hstar with heq | hinc
      · rw [heq] at hr; omega
      · exact hinc
    exact tw_inStar_loop_bary_null hrc w hstar

private abbrev transversePi1Group (M : StratifiedComplex) (c₀ : M.Cell) (hc₀ : M.codim c₀ = 0) :
    Group (TransversePi1 M c₀) where
  mul := quotLift₂ (fun p q => Quot.mk _ (p.append q))
    (fun _ _ _ h => Quot.sound (TransverseHomotopy.append_congr (TransverseHomotopy.refl _) h))
    (fun _ _ _ h => Quot.sound (TransverseHomotopy.append_congr h (TransverseHomotopy.refl _)))
  mul_assoc := fun x y z =>
    Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => Quot.inductionOn z (fun r =>
      congrArg (Quot.mk _) (tw_append_assoc p q r))))
  one := Quot.mk _ (.nil c₀ hc₀)
  one_mul := fun x => Quot.inductionOn x (fun _ => rfl)
  mul_one := fun x => Quot.inductionOn x (fun p => congrArg (Quot.mk _) (tw_append_nil p hc₀))
  inv := Quot.lift (fun p => Quot.mk _ (twRev p))
    (fun _ _ h => Quot.sound (tw_homotopy_rev h))
  inv_mul_cancel := fun x => Quot.inductionOn x (fun p =>
    Quot.sound (tw_rev_cancel_left p))

private def transverseToBaryHom (M : StratifiedComplex) (c₀ : M.Cell) (hc₀ : M.codim c₀ = 0) :
    @MonoidHom (TransversePi1 M c₀) (BaryPi1 M c₀)
      (transversePi1Group M c₀ hc₀).toMulOneClass.toMulOne
      (baryPi1Group M c₀).toMulOneClass.toMulOne :=
  @MonoidHom.mk (TransversePi1 M c₀) (BaryPi1 M c₀)
    (transversePi1Group M c₀ hc₀).toMulOneClass.toMulOne
    (baryPi1Group M c₀).toMulOneClass.toMulOne
    (@OneHom.mk (TransversePi1 M c₀) (BaryPi1 M c₀)
      (transversePi1Group M c₀ hc₀).toMulOneClass.toOne
      (baryPi1Group M c₀).toMulOneClass.toOne
      (Quot.lift (fun w => Quot.mk _ w.toBaryPath) (fun _ _ h => Quot.sound (tw_homotopy_sound h))) rfl)
    (fun x y => Quot.inductionOn x (fun p => Quot.inductionOn y (fun q =>
      congrArg (Quot.mk _) (tw_toBaryPath_append p q))))

/-! ### Section 3: Part (1) — Path Transversality from Connected Dual Links -/

private def edgeToWalk {M : StratifiedComplex} (L : ConnectedDualLinks M) {a b : M.Cell} :
    BaryEdge M a b → TransverseWalk M (L.chamberOf a) (L.chamberOf b)
  | .up h => L.linkWalk h
  | .down h => twRev (L.linkWalk h)

private def pathToWalk {M : StratifiedComplex} (L : ConnectedDualLinks M) {a b : M.Cell} :
    BaryPath M a b → TransverseWalk M (L.chamberOf a) (L.chamberOf b)
  | .nil a => .nil (L.chamberOf a) (L.chamber_codim a)
  | .cons e p => (edgeToWalk L e).append (pathToWalk L p)

private theorem pathToWalk_append {M : StratifiedComplex} (L : ConnectedDualLinks M)
    {a b c : M.Cell} (p : BaryPath M a b) (q : BaryPath M b c) :
    pathToWalk L (p.append q) = (pathToWalk L p).append (pathToWalk L q) := by
  induction p with
  | nil _ => rfl
  | cons e p ih => simp only [BaryPath.append, pathToWalk, ih, tw_append_assoc]

private def spoke {M : StratifiedComplex} (L : ConnectedDualLinks M) (a : M.Cell) :
    BaryPath M a (L.chamberOf a) :=
  if h0 : M.codim a = 0 then
    (L.chamber_self a h0).symm ▸ BaryPath.nil a
  else
    have hinc : M.inc a (L.chamberOf a) := by
      rcases L.chamber_star a with heq | hinc
      · exfalso; exact h0 (heq ▸ L.chamber_codim a)
      · exact hinc
    .cons (.up hinc) (.nil (L.chamberOf a))

private theorem spoke_of_codim_zero {M : StratifiedComplex} (L : ConnectedDualLinks M)
    (a : M.Cell) (h0 : M.codim a = 0) :
    spoke L a = ((L.chamber_self a h0).symm ▸ BaryPath.nil a) := by
  unfold spoke
  exact dif_pos h0

private theorem edge_up_square {M : StratifiedComplex} (L : ConnectedDualLinks M)
    {a b : M.Cell} (h : M.inc a b) :
    BaryHomotopy M (.cons (.up h) (spoke L b)) ((spoke L a).append (L.linkWalk h).toBaryPath) := by
  have ha0 : M.codim a ≠ 0 := by
    have := M.inc_codim h
    omega
  have ha_inc : M.inc a (L.chamberOf a) := by
    rcases L.chamber_star a with heq | hinc
    · exfalso; exact ha0 (heq ▸ L.chamber_codim a)
    · exact hinc
  have hspoke_a : spoke L a = .cons (.up ha_inc) (.nil (L.chamberOf a)) := by
    unfold spoke; exact dif_neg ha0
  rw [hspoke_a]
  dsimp only [BaryPath.append]
  have hb_inc : M.inc a (L.chamberOf b) := by
    rcases L.chamber_star b with heq | hinc
    · exact heq ▸ h
    · exact M.inc_trans h hinc
  have hleft : BaryHomotopy M (.cons (.up h) (spoke L b)) (.cons (.up hb_inc) (.nil (L.chamberOf b))) := by
    by_cases hb0 : M.codim b = 0
    · rw [spoke_of_codim_zero L b hb0]
      have hcast : ∀ (cb : M.Cell) (heq : cb = b) (hb_inc' : M.inc a cb),
          BaryHomotopy M (.cons (.up h) (heq.symm ▸ BaryPath.nil b)) (.cons (.up hb_inc') (.nil cb)) := by
        intro cb heq hb_inc'; cases heq; exact BaryHomotopy.refl _
      exact hcast (L.chamberOf b) (L.chamber_self b hb0) hb_inc
    · have hb_inc' : M.inc b (L.chamberOf b) := by
        rcases L.chamber_star b with heq | hinc
        · exfalso; exact hb0 (heq ▸ L.chamber_codim b)
        · exact hinc
      have hsb : spoke L b = .cons (.up hb_inc') (.nil (L.chamberOf b)) := by
        unfold spoke; exact dif_neg hb0
      rw [hsb]
      exact BaryHomotopy.tri_up h hb_inc'
  have hcone := tw_inStar_cone_contract (L.linkWalk h) (L.linkWalk_star h) ha_inc hb_inc
  have hright : BaryHomotopy M (.cons (.up hb_inc) (.nil (L.chamberOf b)))
      (.cons (.up ha_inc) (L.linkWalk h).toBaryPath) := by
    have hstep1 : BaryHomotopy M (.cons (.up hb_inc) (.nil (L.chamberOf b)))
        ((BaryPath.nil a).append (.cons (.up hb_inc) (.nil (L.chamberOf b)))) :=
      BaryHomotopy.refl _
    have hstep2 : BaryHomotopy M ((BaryPath.nil a).append (.cons (.up hb_inc) (.nil (L.chamberOf b))))
        ((((BaryPath.cons (.up ha_inc) (L.linkWalk h).toBaryPath).append (.cons (.down hb_inc) (.nil a)))).append
          (.cons (.up hb_inc) (.nil (L.chamberOf b)))) :=
      BaryHomotopy.append_congr (BaryHomotopy.symm hcone) (BaryHomotopy.refl _)
    rw [baryPath_append_assoc] at hstep2
    have hstep3 : BaryHomotopy M
        ((BaryPath.cons (.up ha_inc) (L.linkWalk h).toBaryPath).append
          (.cons (.down hb_inc) (.cons (.up hb_inc) (.nil (L.chamberOf b)))))
        ((BaryPath.cons (.up ha_inc) (L.linkWalk h).toBaryPath).append (.nil (L.chamberOf b))) :=
      BaryHomotopy.append_congr (BaryHomotopy.refl _) (BaryHomotopy.backtrack (.down hb_inc))
    rw [baryPath_append_nil] at hstep3
    exact BaryHomotopy.trans (BaryHomotopy.trans hstep1 hstep2) hstep3
  exact BaryHomotopy.trans hleft hright

private theorem edge_square {M : StratifiedComplex} (L : ConnectedDualLinks M)
    {a b : M.Cell} (e : BaryEdge M a b) :
    BaryHomotopy M (.cons e (spoke L b)) ((spoke L a).append (edgeToWalk L e).toBaryPath) := by
  cases e with
  | up h => exact edge_up_square L h
  | down h =>
    dsimp only [edgeToWalk]
    have hup := edge_up_square L h
    have h1 : BaryHomotopy M (BaryPath.cons (.down h) (spoke L b))
        ((BaryPath.cons (.down h) (spoke L b)).append
          ((L.linkWalk h).toBaryPath.append (twRev (L.linkWalk h)).toBaryPath)) := by
      have hcancel : BaryHomotopy M ((L.linkWalk h).toBaryPath.append (twRev (L.linkWalk h)).toBaryPath)
          (.nil (L.chamberOf b)) := by
        rw [← tw_toBaryPath_append]
        exact tw_homotopy_sound (tw_rev_cancel_right (L.linkWalk h))
      have ha := BaryHomotopy.append_congr (BaryHomotopy.refl (BaryPath.cons (.down h) (spoke L b)))
        (BaryHomotopy.symm hcancel)
      rw [baryPath_append_nil] at ha
      exact ha
    have h2 : BaryHomotopy M
        ((BaryPath.cons (.down h) (spoke L b)).append
          ((L.linkWalk h).toBaryPath.append (twRev (L.linkWalk h)).toBaryPath))
        ((BaryPath.cons (.down h) (.cons (.up h) (spoke L a))).append (twRev (L.linkWalk h)).toBaryPath) := by
      rw [← baryPath_append_assoc]
      have hcons : BaryPath.cons (.down h) ((spoke L b).append (L.linkWalk h).toBaryPath) =
          (BaryPath.cons (.down h) (spoke L b)).append (L.linkWalk h).toBaryPath := rfl
      rw [← hcons]
      exact BaryHomotopy.append_congr
        (BaryHomotopy.cons_congr (.down h) (BaryHomotopy.symm hup))
        (BaryHomotopy.refl _)
    have h3 : BaryHomotopy M
        ((BaryPath.cons (.down h) (.cons (.up h) (spoke L a))).append (twRev (L.linkWalk h)).toBaryPath)
        ((spoke L a).append (twRev (L.linkWalk h)).toBaryPath) :=
      BaryHomotopy.append_congr (baryHomotopy_cancel_left (.down h) (spoke L a)) (BaryHomotopy.refl _)
    exact BaryHomotopy.trans (BaryHomotopy.trans h1 h2) h3

private theorem path_square {M : StratifiedComplex} (L : ConnectedDualLinks M)
    {a b : M.Cell} (γ : BaryPath M a b) :
    BaryHomotopy M (γ.append (spoke L b)) ((spoke L a).append (pathToWalk L γ).toBaryPath) := by
  induction γ with
  | nil a =>
    dsimp only [BaryPath.append, pathToWalk, TransverseWalk.toBaryPath]
    rw [baryPath_append_nil]
    exact BaryHomotopy.refl _
  | cons e p ih =>
    dsimp only [BaryPath.append, pathToWalk]
    rw [tw_toBaryPath_append]
    have h1 : BaryHomotopy M (BaryPath.cons e (p.append (spoke L _)))
        (BaryPath.cons e ((spoke L _).append (pathToWalk L p).toBaryPath)) :=
      BaryHomotopy.cons_congr e ih
    have h2 : BaryHomotopy M (BaryPath.cons e ((spoke L _).append (pathToWalk L p).toBaryPath))
        (((spoke L _).append (edgeToWalk L e).toBaryPath).append (pathToWalk L p).toBaryPath) := by
      have hassoc : BaryPath.cons e ((spoke L _).append (pathToWalk L p).toBaryPath) =
          (BaryPath.cons e (spoke L _)).append (pathToWalk L p).toBaryPath := rfl
      rw [hassoc]
      exact BaryHomotopy.append_congr (edge_square L e) (BaryHomotopy.refl _)
    rw [baryPath_append_assoc] at h2
    exact BaryHomotopy.trans h1 h2

private def castWalk {M : StratifiedComplex} {a₁ a₂ b₁ b₂ : M.Cell}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (w : TransverseWalk M a₁ b₁) : TransverseWalk M a₂ b₂ :=
  ha ▸ hb ▸ w

private theorem path_transversality {M : StratifiedComplex} (L : ConnectedDualLinks M)
    {c₁ c₂ : M.Cell} (hc₁ : M.codim c₁ = 0) (hc₂ : M.codim c₂ = 0)
    (γ : BaryPath M c₁ c₂) :
    BaryHomotopy M γ (castWalk (L.chamber_self c₁ hc₁) (L.chamber_self c₂ hc₂) (pathToWalk L γ)).toBaryPath := by
  have hsq := path_square L γ
  rw [spoke_of_codim_zero L c₁ hc₁, spoke_of_codim_zero L c₂ hc₂] at hsq
  have haux : ∀ (ca cb : M.Cell) (h1 : ca = c₁) (h2 : cb = c₂) (w : TransverseWalk M ca cb),
      BaryHomotopy M
        (γ.append (@Eq.rec M.Cell c₂ (fun x _ => BaryPath M c₂ x) (BaryPath.nil c₂) cb h2.symm))
        ((@Eq.rec M.Cell c₁ (fun x _ => BaryPath M c₁ x) (BaryPath.nil c₁) ca h1.symm).append w.toBaryPath) →
      BaryHomotopy M γ (castWalk h1 h2 w).toBaryPath := by
    intro ca cb h1 h2 w hsq'
    cases h1; cases h2
    dsimp only [castWalk, BaryPath.append] at hsq' ⊢
    rw [baryPath_append_nil] at hsq'
    exact hsq'
  exact haux (L.chamberOf c₁) (L.chamberOf c₂) (L.chamber_self c₁ hc₁) (L.chamber_self c₂ hc₂) (pathToWalk L γ) hsq

/-! ### Section 4: Part (2) — Homotopy Transversality and Isomorphism -/

private theorem pathToWalk_homotopy {M : StratifiedComplex} (L : ConnectedDualLinks M)
    (hSC : SimplyConnectedDualLinks M) {a b : M.Cell} {p q : BaryPath M a b}
    (h : BaryHomotopy M p q) :
    TransverseHomotopy M (pathToWalk L p) (pathToWalk L q) := by
  induction h with
  | refl _ => exact TransverseHomotopy.refl _
  | symm _ ih => exact TransverseHomotopy.symm ih
  | trans _ _ ih₁ ih₂ => exact TransverseHomotopy.trans ih₁ ih₂
  | cons_congr e _ ih =>
    dsimp only [pathToWalk]
    exact TransverseHomotopy.append_congr (TransverseHomotopy.refl _) ih
  | append_congr _ _ ih₁ ih₂ =>
    rw [pathToWalk_append, pathToWalk_append]
    exact TransverseHomotopy.append_congr ih₁ ih₂
  | backtrack e =>
    dsimp only [pathToWalk, BaryEdge.rev]
    rw [tw_append_nil]
    cases e with
    | up h =>
      dsimp only [edgeToWalk]
      exact tw_rev_cancel_right (L.linkWalk h)
    | down h =>
      dsimp only [edgeToWalk]
      exact tw_rev_cancel_left (L.linkWalk h)
  | tri_up h₁ h₂ =>
    rename_i ρ σ τ
    dsimp only [pathToWalk, edgeToWalk]
    rw [tw_append_nil, tw_append_nil]
    have hρ_codim : 1 ≤ M.codim ρ := by
      have := M.inc_codim h₁
      omega
    let w1 := (L.linkWalk h₁).append (L.linkWalk h₂)
    let w2 := L.linkWalk (M.inc_trans h₁ h₂)
    have hw1_star : w1.InStarOf ρ :=
      tw_inStar_append (L.linkWalk_star h₁) (tw_inStar_mono h₁ (L.linkWalk_star h₂))
    have hw2_star : w2.InStarOf ρ := L.linkWalk_star (M.inc_trans h₁ h₂)
    have hloop : TransverseHomotopy M (w1.append (twRev w2)) (.nil (L.chamberOf ρ) (L.chamber_codim ρ)) :=
      hSC ρ (L.chamberOf ρ) hρ_codim (L.chamber_codim ρ) (w1.append (twRev w2))
        (tw_inStar_append hw1_star (tw_inStar_rev hw2_star))
    have hstep1 : TransverseHomotopy M w1 (w1.append ((twRev w2).append w2)) := by
      have hc := TransverseHomotopy.append_congr (TransverseHomotopy.refl w1)
        (TransverseHomotopy.symm (tw_rev_cancel_left w2))
      rw [tw_append_nil] at hc
      exact hc
    rw [← tw_append_assoc] at hstep1
    have hstep2 : TransverseHomotopy M ((w1.append (twRev w2)).append w2) w2 :=
      TransverseHomotopy.append_congr hloop (TransverseHomotopy.refl w2)
    exact TransverseHomotopy.trans hstep1 hstep2
  | tri_down h₁ h₂ =>
    rename_i ρ σ τ
    dsimp only [pathToWalk, edgeToWalk]
    rw [tw_append_nil, tw_append_nil]
    have hρ_codim : 1 ≤ M.codim ρ := by
      have := M.inc_codim h₁
      omega
    let w1 := (twRev (L.linkWalk h₂)).append (twRev (L.linkWalk h₁))
    let w2 := twRev (L.linkWalk (M.inc_trans h₁ h₂))
    have hw1_star : w1.InStarOf ρ :=
      tw_inStar_append (tw_inStar_rev (tw_inStar_mono h₁ (L.linkWalk_star h₂)))
        (tw_inStar_rev (L.linkWalk_star h₁))
    have hw2_star : w2.InStarOf ρ := tw_inStar_rev (L.linkWalk_star (M.inc_trans h₁ h₂))
    have hloop : TransverseHomotopy M (w1.append (twRev w2)) (.nil (L.chamberOf τ) (L.chamber_codim τ)) :=
      hSC ρ (L.chamberOf τ) hρ_codim (L.chamber_codim τ) (w1.append (twRev w2))
        (tw_inStar_append hw1_star (tw_inStar_rev hw2_star))
    have hstep1 : TransverseHomotopy M w1 (w1.append ((twRev w2).append w2)) := by
      have hc := TransverseHomotopy.append_congr (TransverseHomotopy.refl w1)
        (TransverseHomotopy.symm (tw_rev_cancel_left w2))
      rw [tw_append_nil] at hc
      exact hc
    rw [← tw_append_assoc] at hstep1
    have hstep2 : TransverseHomotopy M ((w1.append (twRev w2)).append w2) w2 :=
      TransverseHomotopy.append_congr hloop (TransverseHomotopy.refl w2)
    exact TransverseHomotopy.trans hstep1 hstep2

private theorem castWalk_homotopy {M : StratifiedComplex} {a₁ a₂ b₁ b₂ : M.Cell}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {w₁ w₂ : TransverseWalk M a₁ b₁}
    (h : TransverseHomotopy M w₁ w₂) :
    TransverseHomotopy M (castWalk ha hb w₁) (castWalk ha hb w₂) := by
  cases ha; cases hb; exact h

private theorem castWalk_inStar {M : StratifiedComplex} {σ a₁ a₂ b₁ b₂ : M.Cell}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {w : TransverseWalk M a₁ b₁}
    (h : w.InStarOf σ) : (castWalk ha hb w).InStarOf σ := by
  cases ha; cases hb; exact h

private theorem castWalk_nil {M : StratifiedComplex} {a₁ a₂ : M.Cell}
    (ha : a₁ = a₂) (h1 : M.codim a₁ = 0) (h2 : M.codim a₂ = 0) :
    castWalk ha ha (.nil a₁ h1) = .nil a₂ h2 := by
  cases ha; rfl

private theorem castWalk_append_split {M : StratifiedComplex}
    {a₁ a₂ b₁ b₂ c₁ c₂ : M.Cell} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (w1 : TransverseWalk M a₁ b₁) (w2 : TransverseWalk M b₁ c₁) :
    castWalk ha hc (w1.append w2) = (castWalk ha hb w1).append (castWalk hb hc w2) := by
  cases ha; cases hb; cases hc; rfl

private theorem pathToWalk_toBaryPath {M : StratifiedComplex} (L : ConnectedDualLinks M)
    (hSC : SimplyConnectedDualLinks M) {c₁ c₂ : M.Cell} (w : TransverseWalk M c₁ c₂) :
    TransverseHomotopy M
      (castWalk (L.chamber_self c₁ (tw_start_codim w)) (L.chamber_self c₂ (tw_end_codim w))
        (pathToWalk L w.toBaryPath)) w := by
  induction w with
  | nil c hc =>
    dsimp only [TransverseWalk.toBaryPath, pathToWalk]
    rw [castWalk_nil]
    exact TransverseHomotopy.refl _
  | cons e p ih =>
    rename_i c₁ c₂ c₃
    have h1 := L.chamber_self c₁ e.hc₁
    have h2 := L.chamber_self c₂ e.hc₂
    have h3 := L.chamber_self c₃ (tw_end_codim p)
    have hedge : TransverseHomotopy M
        (castWalk h1 h2 ((twRev (L.linkWalk e.inc₁)).append (L.linkWalk e.inc₂)))
        (.cons e (.nil c₂ e.hc₂)) := by
      let u : TransverseWalk M c₁ c₂ :=
        castWalk h1 h2 ((twRev (L.linkWalk e.inc₁)).append (L.linkWalk e.inc₂))
      have hu_star : u.InStarOf e.wall :=
        castWalk_inStar h1 h2
          (tw_inStar_append (tw_inStar_rev (L.linkWalk_star e.inc₁)) (L.linkWalk_star e.inc₂))
      have herev_star : (TransverseWalk.cons e.rev (.nil c₁ e.hc₁)).InStarOf e.wall :=
        ⟨Or.inl rfl, Or.inr e.inc₂, Or.inr e.inc₁⟩
      have hloop : TransverseHomotopy M (u.append (.cons e.rev (.nil c₁ e.hc₁))) (.nil c₁ e.hc₁) :=
        hSC e.wall c₁ (by rw [e.hw]; exact Nat.le_refl 1) e.hc₁ _
          (tw_inStar_append hu_star herev_star)
      have hstep1 : TransverseHomotopy M u (u.append (.cons e.rev (.cons e (.nil c₂ e.hc₂)))) := by
        have hb : TransverseHomotopy M (.cons e.rev (.cons e (.nil c₂ e.hc₂))) (.nil c₂ e.hc₂) := by
          have h' := TransverseHomotopy.backtrack e.rev
          rw [wallCrossing_rev_rev] at h'
          exact h'
        have ha := TransverseHomotopy.append_congr (TransverseHomotopy.refl u) (TransverseHomotopy.symm hb)
        rw [tw_append_nil] at ha
        exact ha
      have hassoc : u.append (.cons e.rev (.cons e (.nil c₂ e.hc₂))) =
          (u.append (.cons e.rev (.nil c₁ e.hc₁))).append (.cons e (.nil c₂ e.hc₂)) := by
        rw [tw_append_assoc]; rfl
      rw [hassoc] at hstep1
      exact TransverseHomotopy.trans hstep1
        (TransverseHomotopy.append_congr hloop (TransverseHomotopy.refl _))
    have hsplit : castWalk h1 h3 (pathToWalk L (TransverseWalk.cons e p).toBaryPath) =
        (castWalk h1 h2 ((twRev (L.linkWalk e.inc₁)).append (L.linkWalk e.inc₂))).append
          (castWalk h2 h3 (pathToWalk L p.toBaryPath)) := by
      dsimp only [TransverseWalk.toBaryPath, pathToWalk, edgeToWalk]
      rw [← tw_append_assoc]
      exact castWalk_append_split h1 h2 h3 _ _
    rw [hsplit]
    exact TransverseHomotopy.append_congr hedge ih

private theorem homotopy_transversality {M : StratifiedComplex} (L : ConnectedDualLinks M)
    (hSC : SimplyConnectedDualLinks M) {c₁ c₂ : M.Cell} (w₁ w₂ : TransverseWalk M c₁ c₂) :
    BaryHomotopy M w₁.toBaryPath w₂.toBaryPath ↔ TransverseHomotopy M w₁ w₂ := by
  constructor
  · intro hb
    have h1 := pathToWalk_toBaryPath L hSC w₁
    have h2 := pathToWalk_toBaryPath L hSC w₂
    have hmid := castWalk_homotopy (L.chamber_self c₁ (tw_start_codim w₁))
      (L.chamber_self c₂ (tw_end_codim w₁)) (pathToWalk_homotopy L hSC hb)
    exact TransverseHomotopy.trans (TransverseHomotopy.symm h1) (TransverseHomotopy.trans hmid h2)
  · exact tw_homotopy_sound

/-! ### Section 5: Part (3a) & (3b) — Explicit Sharpness Counterexamples -/

private theorem pinched_no_walk :
    TransverseWalk pinchedComplex PinchedCell.c0 PinchedCell.c1 → False
  | .cons e _ => by
    have hw := e.hw
    cases hcell : e.wall <;> rw [hcell] at hw <;> simp [pinchedComplex] at hw

private theorem pinched_counterexample :
    Nonempty (BaryPath pinchedComplex .c0 .c1) ∧
      IsEmpty (TransverseWalk pinchedComplex .c0 .c1) := by
  constructor
  · exact ⟨.cons (.down (M := pinchedComplex) (σ := PinchedCell.v) (τ := PinchedCell.c0) trivial)
      (.cons (.up (M := pinchedComplex) (σ := PinchedCell.v) (τ := PinchedCell.c1) trivial)
        (BaryPath.nil (M := pinchedComplex) PinchedCell.c1))⟩
  · exact ⟨pinched_no_walk⟩

private def coneCircle_wc01 : WallCrossing coneCircleComplex ConeCircleCell.c0 ConeCircleCell.c1 where
  wall := .w01; hc₁ := rfl; hc₂ := rfl; hw := rfl; inc₁ := trivial; inc₂ := trivial

private def coneCircle_wc12 : WallCrossing coneCircleComplex ConeCircleCell.c1 ConeCircleCell.c2 where
  wall := .w12; hc₁ := rfl; hc₂ := rfl; hw := rfl; inc₁ := trivial; inc₂ := trivial

private def coneCircle_wc20 : WallCrossing coneCircleComplex ConeCircleCell.c2 ConeCircleCell.c0 where
  wall := .w20; hc₁ := rfl; hc₂ := rfl; hw := rfl; inc₁ := trivial; inc₂ := trivial

private def coneCircle_connectedLinks : ConnectedDualLinks coneCircleComplex where
  chamberOf
    | .c0 => .c0
    | .c1 => .c1
    | .c2 => .c2
    | .w01 => .c0
    | .w12 => .c1
    | .w20 => .c2
    | .p => .c0
  chamber_codim := fun σ => by cases σ <;> rfl
  chamber_self := fun σ h => by cases σ <;> first | rfl | exact absurd h (by decide)
  chamber_star := fun σ => by cases σ <;> first | exact Or.inl rfl | exact Or.inr trivial
  linkWalk := fun {σ τ} h =>
    match σ, τ, h with
    | .w01, .c0, _ => TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c0 rfl
    | .w01, .c1, _ => .cons coneCircle_wc01 (TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c1 rfl)
    | .w12, .c1, _ => TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c1 rfl
    | .w12, .c2, _ => .cons coneCircle_wc12 (TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c2 rfl)
    | .w20, .c2, _ => TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c2 rfl
    | .w20, .c0, _ => .cons coneCircle_wc20 (TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c0 rfl)
    | .p, .c0, _ => TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c0 rfl
    | .p, .c1, _ => .cons coneCircle_wc01 (TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c1 rfl)
    | .p, .c2, _ => .cons coneCircle_wc01 (.cons coneCircle_wc12 (TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c2 rfl))
    | .p, .w01, _ => TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c0 rfl
    | .p, .w12, _ => .cons coneCircle_wc01 (TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c1 rfl)
    | .p, .w20, _ => .cons coneCircle_wc01 (.cons coneCircle_wc12 (TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c2 rfl))
  linkWalk_star := fun {σ τ} h => by
    cases σ <;> cases τ
    all_goals first
      | exact False.elim h
      | exact Or.inr trivial
      | exact ⟨Or.inl rfl, Or.inr trivial, Or.inr trivial⟩
      | exact ⟨Or.inr trivial, Or.inr trivial, Or.inr trivial⟩
      | exact ⟨Or.inr trivial, Or.inr trivial, Or.inr trivial, Or.inr trivial, Or.inr trivial⟩

private def coneCircle_edgeWind : coneCircleComplex.Cell → coneCircleComplex.Cell → Int
  | .c0, .c1 => 1
  | .c1, .c0 => -1
  | .c1, .c2 => 1
  | .c2, .c1 => -1
  | .c2, .c0 => 1
  | .c0, .c2 => -1
  | _, _ => 0

private def coneCircle_wind {a b : coneCircleComplex.Cell} :
    TransverseWalk coneCircleComplex a b → Int
  | .nil _ _ => 0
  | .cons (c₁ := c₁) (c₂ := c₂) _ p => coneCircle_edgeWind c₁ c₂ + coneCircle_wind p

private theorem coneCircle_wind_append :
    ∀ {a b c : coneCircleComplex.Cell}
      (p : TransverseWalk coneCircleComplex a b) (q : TransverseWalk coneCircleComplex b c),
      coneCircle_wind (p.append q) = coneCircle_wind p + coneCircle_wind q
  | _, _, _, .nil _ _, _ => by simp [TransverseWalk.append, coneCircle_wind]
  | _, _, _, .cons _ p, q => by
    simp only [TransverseWalk.append, coneCircle_wind, coneCircle_wind_append p q, Int.add_assoc]

private theorem coneCircle_edgeWind_rev (a b : coneCircleComplex.Cell) :
    coneCircle_edgeWind a b + coneCircle_edgeWind b a = 0 := by
  cases a <;> cases b <;> decide

private theorem coneCircle_wind_homotopy :
    ∀ {a b : coneCircleComplex.Cell} {p q : TransverseWalk coneCircleComplex a b},
      TransverseHomotopy coneCircleComplex p q → coneCircle_wind p = coneCircle_wind q
  | _, _, _, _, .refl _ => rfl
  | _, _, _, _, .symm h => (coneCircle_wind_homotopy h).symm
  | _, _, _, _, .trans h₁ h₂ => (coneCircle_wind_homotopy h₁).trans (coneCircle_wind_homotopy h₂)
  | _, _, _, _, .cons_congr _ h => by simp only [coneCircle_wind, coneCircle_wind_homotopy h]
  | _, _, _, _, .append_congr h₁ h₂ => by
    rw [coneCircle_wind_append, coneCircle_wind_append,
      coneCircle_wind_homotopy h₁, coneCircle_wind_homotopy h₂]
  | _, _, _, _, .backtrack e => by
    dsimp only [coneCircle_wind, WallCrossing.rev]
    rw [Int.add_zero]
    exact coneCircle_edgeWind_rev _ _
  | _, _, _, _, .ridge_contract (r := r) hr _ _ _ => by
    cases r <;> simp [coneCircleComplex] at hr

private theorem coneCircle_counterexample :
    Nonempty (ConnectedDualLinks coneCircleComplex) ∧
      ∃ (w : TransverseWalk coneCircleComplex .c0 .c0),
        BaryHomotopy coneCircleComplex w.toBaryPath (BaryPath.nil (M := coneCircleComplex) ConeCircleCell.c0) ∧
        ¬ TransverseHomotopy coneCircleComplex w (TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c0 rfl) := by
  refine ⟨⟨coneCircle_connectedLinks⟩,
    .cons coneCircle_wc01 (.cons coneCircle_wc12 (.cons coneCircle_wc20
      (TransverseWalk.nil (M := coneCircleComplex) ConeCircleCell.c0 rfl))), ?_, ?_⟩
  · exact tw_inStar_loop_bary_null (M := coneCircleComplex) (r := ConeCircleCell.p) (c := ConeCircleCell.c0) trivial _
      ⟨Or.inr trivial, Or.inr trivial, Or.inr trivial, Or.inr trivial, Or.inr trivial, Or.inr trivial, Or.inr trivial⟩
  · intro h
    have hw := coneCircle_wind_homotopy h
    simp [coneCircle_wind, coneCircle_edgeWind] at hw

/-! ### Section 6: Part (4a) & (4b) — Dual 2-Complex Presentations ($B_3$ and $J_3$) -/

private def dualWalkUnitToList {D : DualComplex} {c₀ : D.Chamber}
    (_hU : ∀ c : D.Chamber, c = c₀) : {a b : D.Chamber} → DualWalk D a b → List D.Wall
  | _, _, .nil _ => []
  | _, _, .cons e p => e :: dualWalkUnitToList _hU p

private theorem dualWalk_rec_collapse {D : DualComplex} {a b : D.Chamber}
    (h1 : b = a) (h2 : a = b) (w : DualWalk D a b) :
    (@Eq.rec D.Chamber a (fun x _ => DualWalk D x x)
      (@Eq.rec D.Chamber b (fun x _ => DualWalk D a x) w a h1) b h2) =
    (@Eq.rec D.Chamber a (fun x _ => DualWalk D x b) w b h2) := by
  cases h2; rfl

private theorem dualWalk_ofUnitList_cons {D : DualComplex} {c₀ : D.Chamber}
    (hU : ∀ c : D.Chamber, c = c₀) (e : D.Wall) (es : List D.Wall) :
    DualWalk.ofUnitList hU (e :: es) =
      @Eq.rec D.Chamber (D.src e) (fun x _ => DualWalk D x c₀)
        (DualWalk.cons e (@Eq.rec D.Chamber c₀ (fun x _ => DualWalk D x c₀)
          (DualWalk.ofUnitList hU es) (D.tgt e) (hU (D.tgt e)).symm))
        c₀ (hU (D.src e)) := by
  dsimp only [DualWalk.ofUnitList]
  exact dualWalk_rec_collapse _ _ _

private theorem dualWalk_rec_symm_rec {D : DualComplex} {a b c : D.Chamber}
    (h : a = b) (w : DualWalk D a c) :
    (@Eq.rec D.Chamber b (fun x _ => DualWalk D x c)
      (@Eq.rec D.Chamber a (fun x _ => DualWalk D x c) w b h) a h.symm) = w := by
  cases h; rfl

private theorem dualWalk_rec_append {D : DualComplex} {a₁ a₂ b c : D.Chamber}
    (h : a₁ = a₂) (p : DualWalk D a₁ b) (q : DualWalk D b c) :
    (@Eq.rec D.Chamber a₁ (fun x _ => DualWalk D x b) p a₂ h).append q =
      @Eq.rec D.Chamber a₁ (fun x _ => DualWalk D x c) (p.append q) a₂ h := by
  cases h; rfl

private theorem dualWalk_ofUnitList_toList_aux {D : DualComplex} {c₀ : D.Chamber}
    (hU : ∀ c : D.Chamber, c = c₀) {a b : D.Chamber} (w : DualWalk D a b) :
    ∀ (ha : a = c₀) (hb : b = c₀),
      DualWalk.ofUnitList hU (dualWalkUnitToList hU w) =
        @Eq.rec D.Chamber a (fun x _ => DualWalk D x c₀)
          (@Eq.rec D.Chamber b (fun y _ => DualWalk D a y) w c₀ hb) c₀ ha := by
  induction w with
  | nil c =>
    intro ha hb
    cases ha
    rfl
  | cons e p ih =>
    intro ha hb
    cases hb
    dsimp only [dualWalkUnitToList]
    rw [dualWalk_ofUnitList_cons, ih (hU (D.tgt e)) rfl, dualWalk_rec_symm_rec]

private theorem dualWalk_ofUnitList_toList {D : DualComplex} {c₀ : D.Chamber}
    (hU : ∀ c : D.Chamber, c = c₀) {a : D.Chamber} (ha : a = c₀) (w : DualWalk D a c₀) :
    DualWalk.ofUnitList hU (dualWalkUnitToList hU w) =
      @Eq.rec D.Chamber a (fun x _ => DualWalk D x c₀) w c₀ ha :=
  dualWalk_ofUnitList_toList_aux hU w ha rfl

private theorem dualWalk_ofUnitList_append {D : DualComplex} {c₀ : D.Chamber}
    (hU : ∀ c : D.Chamber, c = c₀) (l₁ l₂ : List D.Wall) :
    DualWalk.ofUnitList hU (l₁ ++ l₂) =
      (DualWalk.ofUnitList hU l₁).append (DualWalk.ofUnitList hU l₂) := by
  induction l₁ with
  | nil => rfl
  | cons e es ih =>
    dsimp only [List.cons_append]
    rw [dualWalk_ofUnitList_cons, dualWalk_ofUnitList_cons, ih,
      dualWalk_rec_append, DualWalk.append, dualWalk_rec_append]

private theorem dualWalk_append_nil {D : DualComplex} {a b : D.Chamber}
    (p : DualWalk D a b) : p.append (.nil b) = p := by
  induction p with
  | nil _ => rfl
  | cons e p ih => simp only [DualWalk.append, ih]

private theorem dualWalk_append_assoc {D : DualComplex} {a b c d : D.Chamber}
    (p : DualWalk D a b) (q : DualWalk D b c) (r : DualWalk D c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | cons e p ih => simp only [DualWalk.append, ih]

private def dualRevList {D : DualComplex} : List D.Wall → List D.Wall
  | [] => []
  | e :: es => dualRevList es ++ [D.rev e]

private theorem dualHomotopy_rev_cancel_left {D : DualComplex} {c₀ : D.Chamber}
    (hU : ∀ c : D.Chamber, c = c₀) (l : List D.Wall) :
    DualHomotopy c₀ hU
      ((DualWalk.ofUnitList hU (dualRevList l)).append (DualWalk.ofUnitList hU l)) (.nil c₀) := by
  induction l with
  | nil => exact DualHomotopy.refl _
  | cons e es ih =>
    dsimp only [dualRevList]
    rw [dualWalk_ofUnitList_append, dualWalk_append_assoc]
    have hmid : (DualWalk.ofUnitList hU [D.rev e]).append (DualWalk.ofUnitList hU (e :: es)) =
        (DualWalk.ofUnitList hU [D.rev e, D.rev (D.rev e)]).append (DualWalk.ofUnitList hU es) := by
      rw [D.rev_rev, ← dualWalk_ofUnitList_append, ← dualWalk_ofUnitList_append]
      rfl
    rw [hmid]
    have h1 : DualHomotopy c₀ hU
        ((DualWalk.ofUnitList hU (dualRevList es)).append
          ((DualWalk.ofUnitList hU [D.rev e, D.rev (D.rev e)]).append (DualWalk.ofUnitList hU es)))
        ((DualWalk.ofUnitList hU (dualRevList es)).append
          ((DualWalk.nil c₀).append (DualWalk.ofUnitList hU es))) :=
      DualHomotopy.append_congr (DualHomotopy.refl _)
        (DualHomotopy.append_congr (DualHomotopy.backtrack (D.rev e)) (DualHomotopy.refl _))
    exact DualHomotopy.trans h1 ih

private theorem dualHomotopy_rev_cancel_right {D : DualComplex} {c₀ : D.Chamber}
    (hU : ∀ c : D.Chamber, c = c₀) (l : List D.Wall) :
    DualHomotopy c₀ hU
      ((DualWalk.ofUnitList hU l).append (DualWalk.ofUnitList hU (dualRevList l))) (.nil c₀) := by
  induction l with
  | nil => exact DualHomotopy.refl _
  | cons e es ih =>
    dsimp only [dualRevList]
    rw [dualWalk_ofUnitList_append]
    have hcons : DualWalk.ofUnitList hU (e :: es) =
        (DualWalk.ofUnitList hU [e]).append (DualWalk.ofUnitList hU es) := by
      rw [← dualWalk_ofUnitList_append]; rfl
    rw [hcons, dualWalk_append_assoc, ← dualWalk_append_assoc (DualWalk.ofUnitList hU es)]
    have h1 : DualHomotopy c₀ hU
        ((DualWalk.ofUnitList hU [e]).append
          (((DualWalk.ofUnitList hU es).append (DualWalk.ofUnitList hU (dualRevList es))).append
            (DualWalk.ofUnitList hU [D.rev e])))
        ((DualWalk.ofUnitList hU [e]).append ((DualWalk.nil c₀).append (DualWalk.ofUnitList hU [D.rev e]))) :=
      DualHomotopy.append_congr (DualHomotopy.refl _)
        (DualHomotopy.append_congr ih (DualHomotopy.refl _))
    have h2 : (DualWalk.ofUnitList hU [e]).append ((DualWalk.nil c₀).append (DualWalk.ofUnitList hU [D.rev e])) =
        DualWalk.ofUnitList hU [e, D.rev e] := by
      dsimp only [DualWalk.append]
      rw [← dualWalk_ofUnitList_append]; rfl
    rw [h2] at h1
    exact DualHomotopy.trans h1 (DualHomotopy.backtrack e)

private def dualWalkUnitRev {D : DualComplex} {c₀ : D.Chamber}
    (hU : ∀ c : D.Chamber, c = c₀) (w : DualWalk D c₀ c₀) : DualWalk D c₀ c₀ :=
  DualWalk.ofUnitList hU (dualRevList (dualWalkUnitToList hU w))

private theorem dualHomotopy_unit_rev {D : DualComplex} {c₀ : D.Chamber}
    (hU : ∀ c : D.Chamber, c = c₀) {p q : DualWalk D c₀ c₀} (h : DualHomotopy c₀ hU p q) :
    DualHomotopy c₀ hU (dualWalkUnitRev hU p) (dualWalkUnitRev hU q) := by
  have hp_eq : DualWalk.ofUnitList hU (dualWalkUnitToList hU p) = p :=
    dualWalk_ofUnitList_toList hU rfl p
  have hq_eq : DualWalk.ofUnitList hU (dualWalkUnitToList hU q) = q :=
    dualWalk_ofUnitList_toList hU rfl q
  have hcancel_r : DualHomotopy c₀ hU (q.append (dualWalkUnitRev hU q)) (.nil c₀) := by
    have := dualHomotopy_rev_cancel_right hU (dualWalkUnitToList hU q)
    rwa [hq_eq] at this
  have hcancel_l : DualHomotopy c₀ hU ((dualWalkUnitRev hU p).append p) (.nil c₀) := by
    have := dualHomotopy_rev_cancel_left hU (dualWalkUnitToList hU p)
    rwa [hp_eq] at this
  have h1 : DualHomotopy c₀ hU (dualWalkUnitRev hU p)
      ((dualWalkUnitRev hU p).append (q.append (dualWalkUnitRev hU q))) := by
    have ha := DualHomotopy.append_congr (DualHomotopy.refl (dualWalkUnitRev hU p))
      (DualHomotopy.symm hcancel_r)
    rw [dualWalk_append_nil] at ha
    exact ha
  have h2 : DualHomotopy c₀ hU ((dualWalkUnitRev hU p).append (q.append (dualWalkUnitRev hU q)))
      ((dualWalkUnitRev hU p).append (p.append (dualWalkUnitRev hU q))) :=
    DualHomotopy.append_congr (DualHomotopy.refl _)
      (DualHomotopy.append_congr (DualHomotopy.symm h) (DualHomotopy.refl _))
  have h3 := DualHomotopy.append_congr hcancel_l (DualHomotopy.refl (dualWalkUnitRev hU q))
  rw [dualWalk_append_assoc] at h3
  exact DualHomotopy.trans (DualHomotopy.trans h1 h2) h3

private abbrev dualPi1Group {D : DualComplex} (c₀ : D.Chamber) (hU : ∀ c : D.Chamber, c = c₀) :
    Group (DualPi1 c₀ hU) where
  mul := quotLift₂ (fun p q => Quot.mk _ (p.append q))
    (fun _ _ _ h => Quot.sound (DualHomotopy.append_congr (DualHomotopy.refl _) h))
    (fun _ _ _ h => Quot.sound (DualHomotopy.append_congr h (DualHomotopy.refl _)))
  mul_assoc := fun x y z =>
    Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => Quot.inductionOn z (fun r =>
      congrArg (Quot.mk _) (dualWalk_append_assoc p q r))))
  one := Quot.mk _ (.nil c₀)
  one_mul := fun x => Quot.inductionOn x (fun _ => rfl)
  mul_one := fun x => Quot.inductionOn x (fun p => congrArg (Quot.mk _) (dualWalk_append_nil p))
  inv := Quot.lift (fun p => Quot.mk _ (dualWalkUnitRev hU p))
    (fun _ _ h => Quot.sound (dualHomotopy_unit_rev hU h))
  inv_mul_cancel := fun x => Quot.inductionOn x (fun p => by
    have hcancel := dualHomotopy_rev_cancel_left hU (dualWalkUnitToList hU p)
    rw [dualWalk_ofUnitList_toList hU rfl p] at hcancel
    exact Quot.sound hcancel)

private def evalWallList {D : DualComplex} {G : Type} [Group G] (f : D.Wall → G) : List D.Wall → G
  | [] => 1
  | e :: es => f e * evalWallList f es

private def evalDualWalk {D : DualComplex} {G : Type} [Group G] (f : D.Wall → G) :
    {a b : D.Chamber} → DualWalk D a b → G
  | _, _, .nil _ => 1
  | _, _, .cons e p => f e * evalDualWalk f p

private theorem evalDualWalk_append {D : DualComplex} {G : Type} [Group G]
    (f : D.Wall → G) {a b c : D.Chamber} (p : DualWalk D a b) (q : DualWalk D b c) :
    evalDualWalk f (p.append q) = evalDualWalk f p * evalDualWalk f q := by
  induction p with
  | nil _ => simp [DualWalk.append, evalDualWalk]
  | cons e p ih => simp only [DualWalk.append, evalDualWalk, ih, mul_assoc]

private theorem evalDualWalk_rec {D : DualComplex} {G : Type} [Group G]
    (f : D.Wall → G) {a₁ a₂ b : D.Chamber} (h : a₁ = a₂) (w : DualWalk D a₁ b) :
    evalDualWalk f (@Eq.rec D.Chamber a₁ (fun x _ => DualWalk D x b) w a₂ h) =
      evalDualWalk f w := by
  cases h; rfl

private theorem evalDualWalk_ofUnitList {D : DualComplex} {c₀ : D.Chamber}
    (hU : ∀ c : D.Chamber, c = c₀) {G : Type} [Group G] (f : D.Wall → G) (l : List D.Wall) :
    evalDualWalk f (DualWalk.ofUnitList hU l) = evalWallList f l := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    dsimp only [evalWallList]
    rw [dualWalk_ofUnitList_cons, evalDualWalk_rec, evalDualWalk, evalDualWalk_rec, ih]

private def dualPi1Lift {D : DualComplex} (c₀ : D.Chamber) (hU : ∀ c : D.Chamber, c = c₀)
    {G : Type} [Group G] (f : D.Wall → G)
    (hrev : ∀ e : D.Wall, f e * f (D.rev e) = 1)
    (hridge : ∀ r : D.Ridge, evalWallList f (D.ridgeLoop r) = 1) :
    @MonoidHom (DualPi1 c₀ hU) G (dualPi1Group c₀ hU).toMulOneClass.toMulOne _ :=
  @MonoidHom.mk (DualPi1 c₀ hU) G (dualPi1Group c₀ hU).toMulOneClass.toMulOne _
    (@OneHom.mk (DualPi1 c₀ hU) G (dualPi1Group c₀ hU).toMulOneClass.toOne _
      (Quot.lift (evalDualWalk f) (fun _ _ h => by
        induction h with
        | refl _ => rfl
        | symm _ ih => exact ih.symm
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        | append_congr _ _ ih₁ ih₂ => rw [evalDualWalk_append, evalDualWalk_append, ih₁, ih₂]
        | backtrack e =>
          rw [evalDualWalk_ofUnitList]
          simp only [evalWallList, mul_one, hrev e]
          rfl
        | ridge r =>
          rw [evalDualWalk_ofUnitList, hridge r]
          rfl)) rfl)
    (fun x y => Quot.inductionOn x (fun p => Quot.inductionOn y (fun q =>
      evalDualWalk_append f p q)))

/-- Explicit 6-element symmetric group $S_3$ (constructive, zero `Classical.choice`)
used to witness non-abelianity of both $B_3$ and $J_3$. -/
private inductive Perm3 : Type where
  | id | s12 | s23 | s13 | c123 | c132

private def perm3Mul : Perm3 → Perm3 → Perm3
  | .id, x => x
  | x, .id => x
  | .s12, .s12 => .id
  | .s12, .s23 => .c123
  | .s12, .s13 => .c132
  | .s12, .c123 => .s23
  | .s12, .c132 => .s13
  | .s23, .s12 => .c132
  | .s23, .s23 => .id
  | .s23, .s13 => .c123
  | .s23, .c123 => .s13
  | .s23, .c132 => .s12
  | .s13, .s12 => .c123
  | .s13, .s23 => .c132
  | .s13, .s13 => .id
  | .s13, .c123 => .s12
  | .s13, .c132 => .s23
  | .c123, .s12 => .s13
  | .c123, .s23 => .s12
  | .c123, .s13 => .s23
  | .c123, .c123 => .c132
  | .c123, .c132 => .id
  | .c132, .s12 => .s23
  | .c132, .s23 => .s13
  | .c132, .s13 => .s12
  | .c132, .c123 => .id
  | .c132, .c132 => .c123

private def perm3Inv : Perm3 → Perm3
  | .id => .id
  | .s12 => .s12
  | .s23 => .s23
  | .s13 => .s13
  | .c123 => .c132
  | .c132 => .c123

private abbrev perm3Group : Group Perm3 where
  mul := perm3Mul
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one := .id
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv := perm3Inv
  inv_mul_cancel := fun a => by cases a <;> rfl

private theorem eq_inv_of_mul_eq_one {G : Type} [Group G] {a b : G} (h : a * b = 1) :
    b = a⁻¹ := by
  have h1 := congrArg (a⁻¹ * ·) h
  simpa [mul_assoc] using h1

private theorem braid3_presentation :
    ∃ (inst : Group (DualPi1 (D := braid3Complex) () (fun _ => rfl))),
      (∀ (G : Type) [Group G],
        ∃ (eval : (@MonoidHom _ G inst.toMulOneClass.toMulOne _) →
            { p : G × G // p.1 * p.2 * p.1 = p.2 * p.1 * p.2 }),
          Function.Bijective eval) ∧
      (∃ x y : DualPi1 (D := braid3Complex) () (fun _ => rfl),
        inst.mul x y ≠ inst.mul y x) := by
  let _ : Group (DualPi1 (D := braid3Complex) () (fun _ => rfl)) :=
    dualPi1Group (D := braid3Complex) () (fun _ => rfl)
  let gen : Braid3Wall → DualPi1 (D := braid3Complex) () (fun _ => rfl) :=
    fun e => Quot.mk _ (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) [e])
  refine ⟨dualPi1Group (D := braid3Complex) () (fun _ => rfl), ?_, ?_⟩
  · intro G _
    let eval : (@MonoidHom _ G (dualPi1Group (D := braid3Complex) () (fun _ => rfl)).toMulOneClass.toMulOne _) →
        { p : G × G // p.1 * p.2 * p.1 = p.2 * p.1 * p.2 } := fun φ =>
      ⟨(φ (gen .s1), φ (gen .s2)), by
        have hrel : Quot.mk (DualHomotopy (D := braid3Complex) () (fun _ => rfl))
            (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl)
              [.s1, .s2, .s1, .s2Inv, .s1Inv, .s2Inv]) =
            Quot.mk (DualHomotopy (D := braid3Complex) () (fun _ => rfl))
              (DualWalk.nil (D := braid3Complex) ()) :=
          Quot.sound (DualHomotopy.ridge (D := braid3Complex) (c₀ := ()) (hU := fun _ => rfl) ())
        have hmul_list : ∀ l : List braid3Complex.Wall,
            φ (Quot.mk _ (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) l)) =
              evalWallList (D := braid3Complex) (fun e => φ (gen e)) l := by
          intro l
          induction l with
          | nil => exact φ.map_one
          | cons e es ih =>
            have hcons : DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) (e :: es) =
                (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) [e]).append
                  (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) es) :=
              dualWalk_ofUnitList_append (D := braid3Complex) (c₀ := ()) (fun _ => rfl) [e] es
            rw [hcons]
            have hmp := φ.map_mul (gen e)
              (Quot.mk _ (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) es))
            exact hmp.trans (congrArg (φ (gen e) * ·) ih)
        have hinv1 : φ (gen .s1) * φ (gen .s1Inv) = 1 := by
          have hb : Quot.mk (DualHomotopy (D := braid3Complex) () (fun _ => rfl))
              (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) [.s1, .s1Inv]) =
              Quot.mk (DualHomotopy (D := braid3Complex) () (fun _ => rfl))
                (DualWalk.nil (D := braid3Complex) ()) :=
            Quot.sound (DualHomotopy.backtrack (D := braid3Complex) (c₀ := ()) (hU := fun _ => rfl) .s1)
          have h : evalWallList (D := braid3Complex) (fun e => φ (gen e)) [.s1, .s1Inv] = 1 :=
            (hmul_list [.s1, .s1Inv]).symm.trans ((congrArg φ hb).trans φ.map_one)
          simpa [evalWallList] using h
        have hinv2 : φ (gen .s2) * φ (gen .s2Inv) = 1 := by
          have hb : Quot.mk (DualHomotopy (D := braid3Complex) () (fun _ => rfl))
              (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) [.s2, .s2Inv]) =
              Quot.mk (DualHomotopy (D := braid3Complex) () (fun _ => rfl))
                (DualWalk.nil (D := braid3Complex) ()) :=
            Quot.sound (DualHomotopy.backtrack (D := braid3Complex) (c₀ := ()) (hU := fun _ => rfl) .s2)
          have h : evalWallList (D := braid3Complex) (fun e => φ (gen e)) [.s2, .s2Inv] = 1 :=
            (hmul_list [.s2, .s2Inv]).symm.trans ((congrArg φ hb).trans φ.map_one)
          simpa [evalWallList] using h
        have hs1i : φ (gen .s1Inv) = (φ (gen .s1))⁻¹ := eq_inv_of_mul_eq_one hinv1
        have hs2i : φ (gen .s2Inv) = (φ (gen .s2))⁻¹ := eq_inv_of_mul_eq_one hinv2
        have hprod : evalWallList (D := braid3Complex) (fun e => φ (gen e))
            [.s1, .s2, .s1, .s2Inv, .s1Inv, .s2Inv] = 1 :=
          (hmul_list [.s1, .s2, .s1, .s2Inv, .s1Inv, .s2Inv]).symm.trans ((congrArg φ hrel).trans φ.map_one)
        simp only [evalWallList, mul_one, hs1i, hs2i] at hprod
        have hstep := congrArg (· * (φ (gen .s2) * φ (gen .s1) * φ (gen .s2))) hprod
        simp only [one_mul, mul_assoc, inv_mul_cancel_left] at hstep
        simpa [mul_assoc] using hstep⟩
    refine ⟨eval, ?_, ?_⟩
    · intro φ₁ φ₂ heq
      have h1 : φ₁ (gen .s1) = φ₂ (gen .s1) := congrArg (fun x => x.1.1) heq
      have h2 : φ₁ (gen .s2) = φ₂ (gen .s2) := congrArg (fun x => x.1.2) heq
      have hinv : ∀ (φ : @MonoidHom _ G (dualPi1Group (D := braid3Complex) () (fun _ => rfl)).toMulOneClass.toMulOne _)
          (w : Braid3Wall), φ (gen w) * φ (gen (braid3Complex.rev w)) = 1 := fun φ w => by
        have hb : Quot.mk (DualHomotopy (D := braid3Complex) () (fun _ => rfl))
            (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) [w, braid3Complex.rev w]) =
            Quot.mk (DualHomotopy (D := braid3Complex) () (fun _ => rfl))
              (DualWalk.nil (D := braid3Complex) ()) :=
          Quot.sound (DualHomotopy.backtrack (D := braid3Complex) (c₀ := ()) (hU := fun _ => rfl) w)
        have hcons : DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) [w, braid3Complex.rev w] =
            (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) [w]).append
              (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) [braid3Complex.rev w]) :=
          dualWalk_ofUnitList_append (D := braid3Complex) (c₀ := ()) (fun _ => rfl) [w] [braid3Complex.rev w]
        have h := congrArg φ hb
        rw [hcons] at h
        have hm := φ.map_mul (gen w) (gen (braid3Complex.rev w))
        exact hm.symm.trans (h.trans φ.map_one)
      have hgen_eq : ∀ e : Braid3Wall, φ₁ (gen e) = φ₂ (gen e) := by
        intro e
        cases e with
        | s1 => exact h1
        | s2 => exact h2
        | s1Inv =>
          have ha : φ₁ (gen .s1Inv) = (φ₁ (gen .s1))⁻¹ := eq_inv_of_mul_eq_one (hinv φ₁ .s1)
          have hb : φ₂ (gen .s1Inv) = (φ₂ (gen .s1))⁻¹ := eq_inv_of_mul_eq_one (hinv φ₂ .s1)
          rw [ha, hb, h1]
        | s2Inv =>
          have ha : φ₁ (gen .s2Inv) = (φ₁ (gen .s2))⁻¹ := eq_inv_of_mul_eq_one (hinv φ₁ .s2)
          have hb : φ₂ (gen .s2Inv) = (φ₂ (gen .s2))⁻¹ := eq_inv_of_mul_eq_one (hinv φ₂ .s2)
          rw [ha, hb, h2]
      apply MonoidHom.ext
      intro x
      refine Quot.inductionOn x (fun w => ?_)
      have hw : w = DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl)
          (dualWalkUnitToList (D := braid3Complex) (c₀ := ()) (fun _ => rfl) w) :=
        (dualWalk_ofUnitList_toList (D := braid3Complex) (c₀ := ()) (fun _ => rfl) rfl w).symm
      rw [hw]
      generalize dualWalkUnitToList (D := braid3Complex) (c₀ := ()) (fun _ => rfl) w = l
      induction l with
      | nil => exact φ₁.map_one.trans φ₂.map_one.symm
      | cons e es ih =>
        have hcons : DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) (e :: es) =
            (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) [e]).append
              (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) es) :=
          dualWalk_ofUnitList_append (D := braid3Complex) (c₀ := ()) (fun _ => rfl) [e] es
        rw [hcons]
        have hm1 := φ₁.map_mul (gen e)
          (Quot.mk _ (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) es))
        have hm2 := φ₂.map_mul (gen e)
          (Quot.mk _ (DualWalk.ofUnitList (D := braid3Complex) (fun _ => rfl) es))
        exact hm1.trans ((congrArg₂ (· * ·) (hgen_eq e) ih).trans hm2.symm)
    · rintro ⟨⟨a, b⟩, hab⟩
      let f : braid3Complex.Wall → G := fun e =>
        match e with
        | .s1 => a
        | .s1Inv => a⁻¹
        | .s2 => b
        | .s2Inv => b⁻¹
      refine ⟨dualPi1Lift (D := braid3Complex) () (fun _ => rfl) f
        (fun e => by cases e <;> simp [f, braid3Complex]) (fun _ => by
          dsimp only [braid3Complex, evalWallList, f]
          rw [mul_one, ← mul_assoc, ← mul_assoc, hab]
          simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel]), ?_⟩
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact (evalDualWalk_ofUnitList (D := braid3Complex) (c₀ := ()) (fun _ => rfl) f [.s1]).trans (mul_one a)
      · exact (evalDualWalk_ofUnitList (D := braid3Complex) (c₀ := ()) (fun _ => rfl) f [.s2]).trans (mul_one b)
  · let _ : Group Perm3 := perm3Group
    let f : braid3Complex.Wall → Perm3 := fun e =>
      match e with
      | .s1 | .s1Inv => .s12
      | .s2 | .s2Inv => .s23
    let φ := dualPi1Lift (D := braid3Complex) () (fun _ => rfl) f
      (fun e => by cases e <;> rfl) (fun _ => rfl)
    refine ⟨gen .s1, gen .s2, fun h => ?_⟩
    have h1 := congrArg φ h
    have hL : φ (gen .s1 * gen .s2) = perm3Mul .s12 .s23 := by
      rw [φ.map_mul]
      have h1' : φ (gen .s1) = .s12 :=
        (evalDualWalk_ofUnitList (D := braid3Complex) (c₀ := ()) (fun _ => rfl) f [.s1]).trans rfl
      have h2' : φ (gen .s2) = .s23 :=
        (evalDualWalk_ofUnitList (D := braid3Complex) (c₀ := ()) (fun _ => rfl) f [.s2]).trans rfl
      rw [h1', h2']; rfl
    have hR : φ (gen .s2 * gen .s1) = perm3Mul .s23 .s12 := by
      rw [φ.map_mul]
      have h1' : φ (gen .s1) = .s12 :=
        (evalDualWalk_ofUnitList (D := braid3Complex) (c₀ := ()) (fun _ => rfl) f [.s1]).trans rfl
      have h2' : φ (gen .s2) = .s23 :=
        (evalDualWalk_ofUnitList (D := braid3Complex) (c₀ := ()) (fun _ => rfl) f [.s2]).trans rfl
      rw [h1', h2']; rfl
    have hneq : perm3Mul .s12 .s23 = perm3Mul .s23 .s12 := hL.symm.trans (h1.trans hR)
    exact Perm3.noConfusion hneq

private theorem cactus3_presentation :
    ∃ (inst : Group (DualPi1 (D := cactus3Complex) () (fun _ => rfl))),
      (∀ (G : Type) [Group G],
        ∃ (eval : (@MonoidHom _ G inst.toMulOneClass.toMulOne _) →
            { t : G × G × G //
              t.1 * t.1 = 1 ∧ t.2.1 * t.2.1 = 1 ∧ t.2.2 * t.2.2 = 1 ∧
              t.2.2 * t.1 * t.2.2 = t.2.1 }),
          Function.Bijective eval) ∧
      (∃ x y : DualPi1 (D := cactus3Complex) () (fun _ => rfl),
        inst.mul x y ≠ inst.mul y x) := by
  let _ : Group (DualPi1 (D := cactus3Complex) () (fun _ => rfl)) :=
    dualPi1Group (D := cactus3Complex) () (fun _ => rfl)
  let gen : Cactus3Wall → DualPi1 (D := cactus3Complex) () (fun _ => rfl) :=
    fun e => Quot.mk _ (DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) [e])
  refine ⟨dualPi1Group (D := cactus3Complex) () (fun _ => rfl), ?_, ?_⟩
  · intro G _
    let eval : (@MonoidHom _ G (dualPi1Group (D := cactus3Complex) () (fun _ => rfl)).toMulOneClass.toMulOne _) →
        { t : G × G × G //
          t.1 * t.1 = 1 ∧ t.2.1 * t.2.1 = 1 ∧ t.2.2 * t.2.2 = 1 ∧
          t.2.2 * t.1 * t.2.2 = t.2.1 } := fun φ =>
      ⟨(φ (gen .s12), φ (gen .s23), φ (gen .s13)), by
        have hmul_list : ∀ l : List cactus3Complex.Wall,
            φ (Quot.mk _ (DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) l)) =
              evalWallList (D := cactus3Complex) (fun e => φ (gen e)) l := by
          intro l
          induction l with
          | nil => exact φ.map_one
          | cons e es ih =>
            have hcons : DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) (e :: es) =
                (DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) [e]).append
                  (DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) es) :=
              dualWalk_ofUnitList_append (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) [e] es
            rw [hcons]
            have hmp := φ.map_mul (gen e)
              (Quot.mk _ (DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) es))
            exact hmp.trans (congrArg (φ (gen e) * ·) ih)
        have hinv : ∀ e : Cactus3Wall, φ (gen e) * φ (gen e) = 1 := fun e => by
          have hb : Quot.mk (DualHomotopy (D := cactus3Complex) () (fun _ => rfl))
              (DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) [e, e]) =
              Quot.mk (DualHomotopy (D := cactus3Complex) () (fun _ => rfl))
                (DualWalk.nil (D := cactus3Complex) ()) :=
            Quot.sound (DualHomotopy.backtrack (D := cactus3Complex) (c₀ := ()) (hU := fun _ => rfl) e)
          have h : evalWallList (D := cactus3Complex) (fun e => φ (gen e)) [e, e] = 1 :=
            (hmul_list [e, e]).symm.trans ((congrArg φ hb).trans φ.map_one)
          simpa [evalWallList] using h
        have hnest : φ (gen .s13) * φ (gen .s12) * φ (gen .s13) = φ (gen .s23) := by
          have hr : Quot.mk (DualHomotopy (D := cactus3Complex) () (fun _ => rfl))
              (DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) [.s13, .s12, .s13, .s23]) =
              Quot.mk (DualHomotopy (D := cactus3Complex) () (fun _ => rfl))
                (DualWalk.nil (D := cactus3Complex) ()) :=
            Quot.sound (DualHomotopy.ridge (D := cactus3Complex) (c₀ := ()) (hU := fun _ => rfl)
              Cactus3Ridge.nested)
          have h : evalWallList (D := cactus3Complex) (fun e => φ (gen e)) [.s13, .s12, .s13, .s23] = 1 :=
            (hmul_list [.s13, .s12, .s13, .s23]).symm.trans ((congrArg φ hr).trans φ.map_one)
          simp only [evalWallList, mul_one] at h
          have hstep := congrArg (· * φ (gen .s23)) h
          rw [one_mul, mul_assoc, mul_assoc, mul_assoc, hinv .s23, mul_one, ← mul_assoc] at hstep
          exact hstep
        exact ⟨hinv .s12, hinv .s23, hinv .s13, hnest⟩⟩
    refine ⟨eval, ?_, ?_⟩
    · intro φ₁ φ₂ heq
      have h12 : φ₁ (gen .s12) = φ₂ (gen .s12) := congrArg (fun x => x.1.1) heq
      have h23 : φ₁ (gen .s23) = φ₂ (gen .s23) := congrArg (fun x => x.1.2.1) heq
      have h13 : φ₁ (gen .s13) = φ₂ (gen .s13) := congrArg (fun x => x.1.2.2) heq
      have hgen_eq : ∀ e : Cactus3Wall, φ₁ (gen e) = φ₂ (gen e) := fun e => by
        cases e with
        | s12 => exact h12
        | s23 => exact h23
        | s13 => exact h13
      apply MonoidHom.ext
      intro x
      refine Quot.inductionOn x (fun w => ?_)
      have hw : w = DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl)
          (dualWalkUnitToList (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) w) :=
        (dualWalk_ofUnitList_toList (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) rfl w).symm
      rw [hw]
      generalize dualWalkUnitToList (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) w = l
      induction l with
      | nil => exact φ₁.map_one.trans φ₂.map_one.symm
      | cons e es ih =>
        have hcons : DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) (e :: es) =
            (DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) [e]).append
              (DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) es) :=
          dualWalk_ofUnitList_append (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) [e] es
        rw [hcons]
        have hm1 := φ₁.map_mul (gen e)
          (Quot.mk _ (DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) es))
        have hm2 := φ₂.map_mul (gen e)
          (Quot.mk _ (DualWalk.ofUnitList (D := cactus3Complex) (fun _ => rfl) es))
        exact hm1.trans ((congrArg₂ (· * ·) (hgen_eq e) ih).trans hm2.symm)
    · rintro ⟨⟨a, b, c⟩, ha, hb, hc, hnest⟩
      let f : cactus3Complex.Wall → G := fun e =>
        match e with
        | .s12 => a
        | .s23 => b
        | .s13 => c
      refine ⟨dualPi1Lift (D := cactus3Complex) () (fun _ => rfl) f
        (fun e => by cases e <;> assumption) (fun r => by
          cases r with
          | inv12 => simpa [cactus3Complex, evalWallList, f] using ha
          | inv23 => simpa [cactus3Complex, evalWallList, f] using hb
          | inv13 => simpa [cactus3Complex, evalWallList, f] using hc
          | nested =>
            dsimp only [cactus3Complex, evalWallList, f]
            rw [mul_one, ← mul_assoc, ← mul_assoc, hnest, hb]), ?_⟩
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact (evalDualWalk_ofUnitList (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) f [.s12]).trans (mul_one a)
      · exact (evalDualWalk_ofUnitList (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) f [.s23]).trans (mul_one b)
      · exact (evalDualWalk_ofUnitList (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) f [.s13]).trans (mul_one c)
  · let _ : Group Perm3 := perm3Group
    let f : cactus3Complex.Wall → Perm3 := fun e =>
      match e with
      | .s12 => .s12
      | .s23 => .s23
      | .s13 => .s13
    let φ := dualPi1Lift (D := cactus3Complex) () (fun _ => rfl) f
      (fun e => by cases e <;> rfl) (fun r => by cases r <;> rfl)
    refine ⟨gen .s12, gen .s23, fun h => ?_⟩
    have h1 := congrArg φ h
    have hL : φ (gen .s12 * gen .s23) = perm3Mul .s12 .s23 := by
      rw [φ.map_mul]
      have h1' : φ (gen .s12) = .s12 :=
        (evalDualWalk_ofUnitList (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) f [.s12]).trans rfl
      have h2' : φ (gen .s23) = .s23 :=
        (evalDualWalk_ofUnitList (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) f [.s23]).trans rfl
      rw [h1', h2']; rfl
    have hR : φ (gen .s23 * gen .s12) = perm3Mul .s23 .s12 := by
      rw [φ.map_mul]
      have h1' : φ (gen .s12) = .s12 :=
        (evalDualWalk_ofUnitList (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) f [.s12]).trans rfl
      have h2' : φ (gen .s23) = .s23 :=
        (evalDualWalk_ofUnitList (D := cactus3Complex) (c₀ := ()) (fun _ => rfl) f [.s23]).trans rfl
      rw [h1', h2']; rfl
    have hneq : perm3Mul .s12 .s23 = perm3Mul .s23 .s12 := hL.symm.trans (h1.trans hR)
    exact Perm3.noConfusion hneq

/-! ### Main Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_415467.main := by
  refine ⟨?_, ?_, pinched_counterexample, coneCircle_counterexample,
    braid3_presentation, cactus3_presentation⟩
  · -- (1) Path Transversality
    intro M L
    refine ⟨fun c₁ c₂ hc₁ hc₂ γ =>
      ⟨castWalk (L.chamber_self c₁ hc₁) (L.chamber_self c₂ hc₂) (pathToWalk L γ),
        path_transversality L hc₁ hc₂ γ⟩, ?_⟩
    intro c₀ hc₀
    refine ⟨transversePi1Group M c₀ hc₀, baryPi1Group M c₀, transverseToBaryHom M c₀ hc₀,
      fun _ => rfl, ?_⟩
    intro x
    refine Quot.inductionOn x (fun γ => ?_)
    exact ⟨Quot.mk _ (castWalk (L.chamber_self c₀ hc₀) (L.chamber_self c₀ hc₀) (pathToWalk L γ)),
      Quot.sound (BaryHomotopy.symm (path_transversality L hc₀ hc₀ γ))⟩
  · -- (2) Homotopy Transversality & Isomorphism
    intro M L hSC
    refine ⟨fun _ _ w₁ w₂ => homotopy_transversality L hSC w₁ w₂, ?_⟩
    intro c₀ hc₀
    refine ⟨transversePi1Group M c₀ hc₀, baryPi1Group M c₀, transverseToBaryHom M c₀ hc₀,
      fun _ => rfl, ?_, ?_⟩
    · -- Injectivity of Φ
      intro x y hxy
      refine Quot.inductionOn x (fun w₁ => Quot.inductionOn y (fun w₂ => ?_)) hxy
      intro heq
      have hb : BaryHomotopy M w₁.toBaryPath w₂.toBaryPath :=
        quot_exact_of_equiv BaryHomotopy.refl BaryHomotopy.symm BaryHomotopy.trans heq
      exact Quot.sound ((homotopy_transversality L hSC w₁ w₂).mp hb)
    · -- Surjectivity of Φ
      intro x
      refine Quot.inductionOn x (fun γ => ?_)
      exact ⟨Quot.mk _ (castWalk (L.chamber_self c₀ hc₀) (L.chamber_self c₀ hc₀) (pathToWalk L γ)),
        Quot.sound (BaryHomotopy.symm (path_transversality L hc₀ hc₀ γ))⟩
