import OMAStatements.S_mo_374889

open OMA.S_mo_374889

/-!
# Proof of MathOverflow 374889: Finiteness of `π_n(Top/O)`

All helper definitions and lemmas are `private` and proved constructively without
`Classical.choice` (depending only on `[propext, Quot.sound]`).
-/

private lemma quot_exact {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsymm : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop :=
    Quot.lift (fun x => r a x)
      (fun x y hxy => propext ⟨fun hax => htrans a x y hax hxy,
        fun hay => htrans a y x hay (hsymm x y hxy)⟩)
  have ha : P (Quot.mk r a) := hrefl a
  rw [h] at ha
  exact ha

private lemma diffeo_refl (S : SmoothingSystem) (s : S.Smooth) : Diffeo S s s :=
  ⟨S.one, S.one_act s⟩

private lemma diffeo_symm (S : SmoothingSystem) {s₁ s₂ : S.Smooth}
    (h : Diffeo S s₁ s₂) : Diffeo S s₂ s₁ := by
  rcases h with ⟨g, hg⟩
  refine ⟨S.inv g, ?_⟩
  rw [← hg, ← S.mul_act, S.inv_mul, S.one_act]

private lemma diffeo_trans (S : SmoothingSystem) {s₁ s₂ s₃ : S.Smooth}
    (h₁ : Diffeo S s₁ s₂) (h₂ : Diffeo S s₂ s₃) : Diffeo S s₁ s₃ := by
  rcases h₁ with ⟨g₁, hg₁⟩
  rcases h₂ with ⟨g₂, hg₂⟩
  refine ⟨S.mul g₂ g₁, ?_⟩
  rw [S.mul_act, hg₁, hg₂]

private lemma unoriented_refl (S : SmoothingSystem) (R : OrientationReversal S)
    (s : S.Smooth) : UnorientedDiffeo S R s s :=
  Or.inl (diffeo_refl S s)

private lemma unoriented_symm (S : SmoothingSystem) (R : OrientationReversal S)
    {s₁ s₂ : S.Smooth} (h : UnorientedDiffeo S R s₁ s₂) :
    UnorientedDiffeo S R s₂ s₁ := by
  rcases h with hd | ⟨g, hg⟩
  · exact Or.inl (diffeo_symm S hd)
  · rcases R.rev_diffeo (S.inv g) s₂ with ⟨g', hg'⟩
    refine Or.inr ⟨g', ?_⟩
    rw [hg', ← hg, ← S.mul_act, S.inv_mul, S.one_act, R.rev_involution]

private lemma unoriented_trans (S : SmoothingSystem) (R : OrientationReversal S)
    {s₁ s₂ s₃ : S.Smooth}
    (h₁ : UnorientedDiffeo S R s₁ s₂) (h₂ : UnorientedDiffeo S R s₂ s₃) :
    UnorientedDiffeo S R s₁ s₃ := by
  rcases h₁ with hd₁ | ⟨g₁, hg₁⟩
  · rcases h₂ with hd₂ | ⟨g₂, hg₂⟩
    · exact Or.inl (diffeo_trans S hd₁ hd₂)
    · rcases hd₁ with ⟨g₁, hg₁⟩
      rcases R.rev_diffeo g₁ s₁ with ⟨g₁', hg₁'⟩
      refine Or.inr ⟨S.mul g₂ g₁', ?_⟩
      rw [S.mul_act, hg₁', hg₁, hg₂]
  · rcases h₂ with hd₂ | ⟨g₂, hg₂⟩
    · exact Or.inr (diffeo_trans S ⟨g₁, hg₁⟩ hd₂)
    · rcases R.rev_diffeo g₁ (R.rev s₁) with ⟨g₁', hg₁'⟩
      rw [R.rev_involution] at hg₁'
      refine Or.inl ⟨S.mul g₂ g₁', ?_⟩
      rw [S.mul_act, hg₁', hg₁, hg₂]

private lemma concToDiffeo_surj (S : SmoothingSystem) (hHC : HCobordism S)
    (d : DiffeoClasses S) : ∃ c : ConcClasses S, concToDiffeo S hHC c = d := by
  induction d using Quot.ind with
  | _ s => exact ⟨Quot.mk S.Concordant s, rfl⟩

private lemma concToDiffeo_fiber_iff (S : SmoothingSystem) (hHC : HCobordism S)
    (c₁ c₂ : ConcClasses S) :
    concToDiffeo S hHC c₁ = concToDiffeo S hHC c₂ ↔
      ∃ m : TopMCG S, mcgAct S m c₁ = c₂ := by
  induction c₁ using Quot.ind with
  | _ s₁ =>
      induction c₂ using Quot.ind with
      | _ s₂ =>
          constructor
          · intro h
            have hd : Diffeo S s₁ s₂ :=
              quot_exact (diffeo_refl S) (fun _ _ => diffeo_symm S)
                (fun _ _ _ => diffeo_trans S) h
            rcases hd with ⟨g, hg⟩
            refine ⟨Quot.mk (TopMCGEq S) g, ?_⟩
            change Quot.mk S.Concordant (S.act g s₁) = Quot.mk S.Concordant s₂
            rw [hg]
          · intro h
            rcases h with ⟨m, hm⟩
            induction m using Quot.ind with
            | _ g =>
                have hc : S.Concordant (S.act g s₁) s₂ :=
                  quot_exact S.conc_refl S.conc_symm S.conc_trans hm
                have hd : Diffeo S s₁ s₂ :=
                  diffeo_trans S ⟨g, rfl⟩ (hHC _ _ hc)
                exact Quot.sound hd

private lemma conc_iff_diffeo_of_trivialMCG (S : SmoothingSystem)
    (hHC : HCobordism S) (hMCG : TrivialTopMCG S) (s₁ s₂ : S.Smooth) :
    S.Concordant s₁ s₂ ↔ Diffeo S s₁ s₂ := by
  constructor
  · exact hHC s₁ s₂
  · intro hd
    rcases hd with ⟨g, hg⟩
    rw [← hg]
    exact S.conc_of_topConc g s₁ (hMCG g)

private lemma concToDiffeo_bijective_of_trivialMCG (S : SmoothingSystem)
    (hHC : HCobordism S) (hMCG : TrivialTopMCG S) :
    IsBijective (concToDiffeo S hHC) := by
  constructor
  · intro c₁ c₂ h
    induction c₁ using Quot.ind with
    | _ s₁ =>
        induction c₂ using Quot.ind with
        | _ s₂ =>
            have hd : Diffeo S s₁ s₂ :=
              quot_exact (diffeo_refl S) (fun _ _ => diffeo_symm S)
                (fun _ _ _ => diffeo_trans S) h
            exact Quot.sound ((conc_iff_diffeo_of_trivialMCG S hHC hMCG s₁ s₂).2 hd)
  · exact concToDiffeo_surj S hHC

private lemma fin_choice {α : Type} :
    ∀ (k : Nat) (P : Fin k → α → Prop),
      (∀ i : Fin k, ∃ x : α, P i x) → ∃ f : Fin k → α, ∀ i : Fin k, P i (f i)
  | 0, _, _ => ⟨(fun i => nomatch i), (fun i => nomatch i)⟩
  | k + 1, P, h => by
      rcases h ⟨k, Nat.lt_succ_self k⟩ with ⟨xk, hxk⟩
      rcases fin_choice k (fun i x => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ x)
          (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨fk, hfk⟩
      refine ⟨fun i => if hi : i.val < k then fk ⟨i.val, hi⟩ else xk, ?_⟩
      intro i
      dsimp only
      split
      · rename_i hi
        exact hfk ⟨i.val, hi⟩
      · rename_i hi
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := by apply Fin.ext; dsimp only; omega
        rw [heq]
        exact hxk

private lemma hasCard_conc_of_diffeo (S : SmoothingSystem)
    (hHC : HCobordism S) (hMCG : TrivialTopMCG S) (k : Nat)
    (hcard : HasCard (DiffeoClasses S) k) : HasCard (ConcClasses S) k := by
  rcases hcard with ⟨e, he_inj, he_surj⟩
  have hbij := concToDiffeo_bijective_of_trivialMCG S hHC hMCG
  rcases fin_choice k (fun i c => concToDiffeo S hHC c = e i)
      (fun i => hbij.2 (e i)) with ⟨e', he'⟩
  refine ⟨e', ?_, ?_⟩
  · intro i j hij
    apply he_inj
    rw [← he' i, ← he' j, hij]
  · intro c
    rcases he_surj (concToDiffeo S hHC c) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    apply hbij.1
    rw [he' i, hi]

private lemma isFiniteCovered_conc_of_unoriented (S : SmoothingSystem)
    (hHC : HCobordism S) (hMCG : TrivialTopMCG S)
    (R : OrientationReversal S) (k : Nat)
    (hcov : IsFiniteCovered (UnorientedDiffeoClasses S R) k) :
    IsFiniteCovered (ConcClasses S) (2 * k) := by
  rcases hcov with ⟨f, hf⟩
  have hex : ∀ i : Fin k, ∃ s : S.Smooth, Quot.mk (UnorientedDiffeo S R) s = f i := by
    intro i
    have hq : ∀ q : UnorientedDiffeoClasses S R, ∃ s : S.Smooth,
        Quot.mk (UnorientedDiffeo S R) s = q := by
      intro q
      induction q using Quot.ind with
      | _ s => exact ⟨s, rfl⟩
    exact hq (f i)
  rcases fin_choice k (fun i s => Quot.mk (UnorientedDiffeo S R) s = f i) hex with ⟨rep, hrep⟩
  let g : Fin (2 * k) → ConcClasses S := fun j =>
    if hj : j.val < k then
      Quot.mk S.Concordant (rep ⟨j.val, hj⟩)
    else
      Quot.mk S.Concordant (R.rev (rep ⟨j.val - k, by omega⟩))
  refine ⟨g, ?_⟩
  intro c
  induction c using Quot.ind with
  | _ s =>
      rcases hf (Quot.mk (UnorientedDiffeo S R) s) with ⟨i, hi⟩
      have hu : UnorientedDiffeo S R (rep i) s :=
        quot_exact (unoriented_refl S R) (fun _ _ => unoriented_symm S R)
          (fun _ _ _ => unoriented_trans S R) ((hrep i).trans hi)
      rcases hu with hd | hd
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        dsimp only [g, ConcClasses]
        rw [dif_pos i.isLt]
        exact Quot.sound ((conc_iff_diffeo_of_trivialMCG S hHC hMCG (rep i) s).2 hd)
      · refine ⟨⟨i.val + k, by omega⟩, ?_⟩
        have hnot : ¬ (i.val + k < k) := by omega
        dsimp only [g, ConcClasses]
        rw [dif_neg hnot]
        have hidx : (⟨i.val + k - k, by omega⟩ : Fin k) = i := by
          apply Fin.ext
          dsimp only
          omega
        rw [hidx]
        exact Quot.sound ((conc_iff_diffeo_of_trivialMCG S hHC hMCG (R.rev (rep i)) s).2 hd)

/-! ### Concrete Model 1: Exotic 7-Sphere Benchmark (`Θ₇ ≅ ℤ/28ℤ`) -/

private def S7Model : SmoothingSystem where
  Smooth := Fin 28
  Homeo := Unit
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul := fun _ => rfl
  mul_inv := fun _ => rfl
  act := fun _ s => s
  one_act := fun _ => rfl
  mul_act := fun _ _ _ => rfl
  IsTopConcordant := fun _ => True
  topConc_one := trivial
  topConc_mul := fun _ _ _ _ => trivial
  topConc_inv := fun _ _ => trivial
  topConc_conj := fun _ _ _ => trivial
  Concordant := fun s₁ s₂ => s₁ = s₂
  conc_refl := fun _ => rfl
  conc_symm := fun _ _ h => h.symm
  conc_trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  conc_of_topConc := fun _ _ _ => rfl
  conc_act := fun _ _ _ h => h

private def S7Rev : OrientationReversal S7Model where
  rev := fun x => ⟨(28 - x.val) % 28, Nat.mod_lt _ (by decide)⟩
  rev_involution := by
    intro x
    apply Fin.ext
    have hx := x.isLt
    dsimp only
    omega
  rev_conc := fun _ _ h => by subst h; rfl
  rev_diffeo := fun _ _ => ⟨(), rfl⟩

private lemma S7Model_hCobordism : HCobordism S7Model :=
  fun _ _ h => ⟨(), h⟩

private lemma S7Model_trivialMCG : TrivialTopMCG S7Model :=
  fun _ => trivial

private lemma S7Model_hasCard_conc : HasCard (ConcClasses S7Model) 28 := by
  refine ⟨fun i => Quot.mk S7Model.Concordant i, ?_, ?_⟩
  · intro i j hij
    exact quot_exact S7Model.conc_refl S7Model.conc_symm S7Model.conc_trans hij
  · intro c
    induction c using Quot.ind with
    | _ s => exact ⟨s, rfl⟩

private lemma S7Model_hasCard_diffeo : HasCard (DiffeoClasses S7Model) 28 := by
  refine ⟨fun i => Quot.mk (Diffeo S7Model) i, ?_, ?_⟩
  · intro i j hij
    have hd : Diffeo S7Model i j :=
      quot_exact (diffeo_refl S7Model) (fun _ _ => diffeo_symm S7Model)
        (fun _ _ _ => diffeo_trans S7Model) hij
    rcases hd with ⟨_, h⟩
    exact h
  · intro d
    induction d using Quot.ind with
    | _ s => exact ⟨s, rfl⟩

private lemma S7Model_unoriented_covered :
    IsFiniteCovered (UnorientedDiffeoClasses S7Model S7Rev) 15 := by
  refine ⟨fun i => Quot.mk (UnorientedDiffeo S7Model S7Rev) ⟨i.val, by omega⟩, ?_⟩
  intro q
  induction q using Quot.ind with
  | _ x =>
      by_cases hx : x.val < 15
      · exact ⟨⟨x.val, hx⟩, rfl⟩
      · refine ⟨⟨28 - x.val, by omega⟩, ?_⟩
        apply Quot.sound
        refine Or.inr ⟨(), ?_⟩
        apply Fin.ext
        have hlt := x.isLt
        change (28 - (28 - x.val)) % 28 = x.val
        omega

private lemma S7Model_unoriented_separates :
    ∃ s₁ s₂ : S7Model.Smooth, UnorientedDiffeo S7Model S7Rev s₁ s₂ ∧ ¬ S7Model.Concordant s₁ s₂ := by
  refine ⟨⟨1, by decide⟩, ⟨27, by decide⟩, Or.inr ⟨(), ?_⟩, ?_⟩
  · apply Fin.ext
    decide
  · intro h
    have hv := congrArg Fin.val h
    simp at hv

/-! ### Concrete Model 2: General Manifold with Non-Trivial `TopMCG` -/

private def CounterModel : SmoothingSystem where
  Smooth := Bool
  Homeo := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl
  act := xor
  one_act := fun s => by cases s <;> rfl
  mul_act := fun g h s => by cases g <;> cases h <;> cases s <;> rfl
  IsTopConcordant := fun g => g = false
  topConc_one := rfl
  topConc_mul := fun _ _ hg hh => by subst hg; subst hh; rfl
  topConc_inv := fun _ hg => hg
  topConc_conj := fun g _ hh => by subst hh; cases g <;> rfl
  Concordant := fun s₁ s₂ => s₁ = s₂
  conc_refl := fun _ => rfl
  conc_symm := fun _ _ h => h.symm
  conc_trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  conc_of_topConc := fun _ s hg => by subst hg; cases s <;> rfl
  conc_act := fun _ _ _ h => by subst h; rfl

private lemma CounterModel_hCobordism : HCobordism CounterModel :=
  fun s₁ _ h => ⟨false, by cases s₁ <;> exact h⟩

private lemma CounterModel_not_trivialMCG : ¬ TrivialTopMCG CounterModel := by
  intro h
  have ht : true = false := h true
  cases ht

private lemma CounterModel_separates :
    ∃ s₁ s₂ : CounterModel.Smooth, Diffeo CounterModel s₁ s₂ ∧ ¬ CounterModel.Concordant s₁ s₂ :=
  ⟨false, true, ⟨true, rfl⟩, fun h => by cases h⟩

theorem OMA.solution : type_of% @OMA.S_mo_374889.main :=
  ⟨fun S hHC => ⟨concToDiffeo_surj S hHC, concToDiffeo_fiber_iff S hHC⟩,
   fun S hHC hMCG =>
     ⟨conc_iff_diffeo_of_trivialMCG S hHC hMCG,
      concToDiffeo_bijective_of_trivialMCG S hHC hMCG⟩,
   fun S hHC hMCG =>
     ⟨hasCard_conc_of_diffeo S hHC hMCG,
      isFiniteCovered_conc_of_unoriented S hHC hMCG⟩,
   ⟨S7Model, S7Rev, S7Model_hCobordism, S7Model_trivialMCG,
    S7Model_hasCard_conc, S7Model_hasCard_diffeo,
    S7Model_unoriented_covered, S7Model_unoriented_separates⟩,
   ⟨CounterModel, CounterModel_hCobordism, CounterModel_not_trivialMCG,
    CounterModel_separates⟩⟩
