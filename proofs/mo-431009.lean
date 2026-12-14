import OMAStatements.S_mo_431009

namespace OMA.P_mo_431009

open OMA.S_mo_431009

section BicategoryCoherence

variable {Obj : Type} (B : BicatOn Obj)

theorem vcomp_cancel_left {A B' : Obj} {f g h : B.Hom A B'}
    (i : TwoIso B.TwoMor B.id₂ B.vcomp g h) {α β : B.TwoMor f g}
    (heq : B.vcomp i.to α = B.vcomp i.to β) : α = β := by
  have h1 := congrArg (B.vcomp i.inv) heq
  rw [← B.vcomp_assoc, ← B.vcomp_assoc, i.inv_to, B.vcomp_id_left, B.vcomp_id_left] at h1
  exact h1

theorem vcomp_cancel_right {A B' : Obj} {f g h : B.Hom A B'}
    (i : TwoIso B.TwoMor B.id₂ B.vcomp f g) {α β : B.TwoMor g h}
    (heq : B.vcomp α i.to = B.vcomp β i.to) : α = β := by
  have h1 := congrArg (fun x => B.vcomp x i.inv) heq
  rw [B.vcomp_assoc, B.vcomp_assoc, i.to_inv, B.vcomp_id_right, B.vcomp_id_right] at h1
  exact h1

theorem twoIso_inv_eq {A B' : Obj} {f g : B.Hom A B'}
    (i j : TwoIso B.TwoMor B.id₂ B.vcomp f g) (hto : i.to = j.to) : i.inv = j.inv := by
  apply vcomp_cancel_left B i
  rw [i.to_inv, hto, j.to_inv]

def twoIso_vcomp {A B' : Obj} {f g h : B.Hom A B'}
    (j : TwoIso B.TwoMor B.id₂ B.vcomp g h)
    (i : TwoIso B.TwoMor B.id₂ B.vcomp f g) :
    TwoIso B.TwoMor B.id₂ B.vcomp f h where
  to := B.vcomp j.to i.to
  inv := B.vcomp i.inv j.inv
  to_inv := by
    rw [B.vcomp_assoc, ← B.vcomp_assoc i.to, i.to_inv, B.vcomp_id_left, j.to_inv]
  inv_to := by
    rw [B.vcomp_assoc, ← B.vcomp_assoc j.inv, j.inv_to, B.vcomp_id_left, i.inv_to]

def twoIso_symm {A B' : Obj} {f g : B.Hom A B'}
    (i : TwoIso B.TwoMor B.id₂ B.vcomp f g) :
    TwoIso B.TwoMor B.id₂ B.vcomp g f where
  to := i.inv
  inv := i.to
  to_inv := i.inv_to
  inv_to := i.to_inv

def twoIso_id {A B' : Obj} (f : B.Hom A B') :
    TwoIso B.TwoMor B.id₂ B.vcomp f f where
  to := B.id₂ f
  inv := B.id₂ f
  to_inv := B.vcomp_id_left (B.id₂ f)
  inv_to := B.vcomp_id_left (B.id₂ f)

def twoIso_hcomp {A B' C : Obj} {g g' : B.Hom B' C} {f f' : B.Hom A B'}
    (j : TwoIso B.TwoMor B.id₂ B.vcomp g g')
    (i : TwoIso B.TwoMor B.id₂ B.vcomp f f') :
    TwoIso B.TwoMor B.id₂ B.vcomp (B.hcomp g f) (B.hcomp g' f') where
  to := B.hcomp₂ j.to i.to
  inv := B.hcomp₂ j.inv i.inv
  to_inv := by
    rw [← B.interchange, j.to_inv, i.to_inv, B.hcomp₂_id]
  inv_to := by
    rw [← B.interchange, j.inv_to, i.inv_to, B.hcomp₂_id]

def stdUnit (A : Obj) : AltUnit B A where
  e := B.id₁ A
  lunit' := fun f => B.lunit f
  runit' := fun g => B.runit g
  lunit'_nat := fun α => B.lunit_nat α
  runit'_nat := fun α => B.runit_nat α
  triangle' := fun g f => B.triangle g f

theorem alt_whisker_left_cancel {X A : Obj} (U : AltUnit B A)
    {f g : B.Hom X A} {α β : B.TwoMor f g}
    (heq : B.hcomp₂ (B.id₂ U.e) α = B.hcomp₂ (B.id₂ U.e) β) : α = β := by
  apply vcomp_cancel_right B (U.lunit' f)
  rw [← U.lunit'_nat α, ← U.lunit'_nat β, heq]

theorem alt_whisker_right_cancel {A Y : Obj} (U : AltUnit B A)
    {f g : B.Hom A Y} {α β : B.TwoMor f g}
    (heq : B.hcomp₂ α (B.id₂ U.e) = B.hcomp₂ β (B.id₂ U.e)) : α = β := by
  apply vcomp_cancel_right B (U.runit' f)
  rw [← U.runit'_nat α, ← U.runit'_nat β, heq]

/-- Kelly's left outer triangle identity for any coherent unit `U` on `C`. -/
theorem alt_left_triangle {A B' C : Obj} (U : AltUnit B C)
    (g : B.Hom B' C) (f : B.Hom A B') :
    B.vcomp (U.lunit' (B.hcomp g f)).to (B.assoc U.e g f).to =
      B.hcomp₂ (U.lunit' g).to (B.id₂ f) := by
  apply alt_whisker_left_cancel B U
  let iso : TwoIso B.TwoMor B.id₂ B.vcomp
      (B.hcomp (B.hcomp (B.hcomp U.e U.e) g) f)
      (B.hcomp U.e (B.hcomp (B.hcomp U.e g) f)) :=
    twoIso_vcomp B (B.assoc U.e (B.hcomp U.e g) f)
      (twoIso_hcomp B (B.assoc U.e U.e g) (twoIso_id B f))
  apply vcomp_cancel_right B iso
  change B.vcomp (B.hcomp₂ (B.id₂ U.e) (B.vcomp (U.lunit' (B.hcomp g f)).to (B.assoc U.e g f).to))
      (B.vcomp (B.assoc U.e (B.hcomp U.e g) f).to (B.hcomp₂ (B.assoc U.e U.e g).to (B.id₂ f))) =
    B.vcomp (B.hcomp₂ (B.id₂ U.e) (B.hcomp₂ (U.lunit' g).to (B.id₂ f)))
      (B.vcomp (B.assoc U.e (B.hcomp U.e g) f).to (B.hcomp₂ (B.assoc U.e U.e g).to (B.id₂ f)))
  have hlhs :
      B.vcomp (B.hcomp₂ (B.id₂ U.e) (B.vcomp (U.lunit' (B.hcomp g f)).to (B.assoc U.e g f).to))
        (B.vcomp (B.assoc U.e (B.hcomp U.e g) f).to (B.hcomp₂ (B.assoc U.e U.e g).to (B.id₂ f))) =
      B.vcomp (B.hcomp₂ (U.runit' U.e).to (B.id₂ (B.hcomp g f)))
        (B.assoc (B.hcomp U.e U.e) g f).to := by
    have hsplit :
        B.hcomp₂ (B.id₂ U.e) (B.vcomp (U.lunit' (B.hcomp g f)).to (B.assoc U.e g f).to) =
        B.vcomp (B.hcomp₂ (B.id₂ U.e) (U.lunit' (B.hcomp g f)).to)
          (B.hcomp₂ (B.id₂ U.e) (B.assoc U.e g f).to) := by
      rw [← B.interchange, B.vcomp_id_left]
    rw [hsplit, B.vcomp_assoc, B.pentagon U.e U.e g f, ← B.vcomp_assoc,
      U.triangle' U.e (B.hcomp g f)]
  have hrhs :
      B.vcomp (B.hcomp₂ (B.id₂ U.e) (B.hcomp₂ (U.lunit' g).to (B.id₂ f)))
        (B.vcomp (B.assoc U.e (B.hcomp U.e g) f).to (B.hcomp₂ (B.assoc U.e U.e g).to (B.id₂ f))) =
      B.vcomp (B.hcomp₂ (U.runit' U.e).to (B.id₂ (B.hcomp g f)))
        (B.assoc (B.hcomp U.e U.e) g f).to := by
    rw [← B.vcomp_assoc, ← B.assoc_nat (B.id₂ U.e) (U.lunit' g).to (B.id₂ f),
      B.vcomp_assoc, ← B.interchange, B.vcomp_id_left, U.triangle' U.e g,
      B.assoc_nat (U.runit' U.e).to (B.id₂ g) (B.id₂ f), B.hcomp₂_id]
  rw [hlhs, hrhs]

/-- Kelly's right outer triangle identity for any coherent unit `U` on `A`. -/
theorem alt_right_triangle {A B' C : Obj} (U : AltUnit B A)
    (g : B.Hom B' C) (f : B.Hom A B') :
    B.vcomp (B.hcomp₂ (B.id₂ g) (U.runit' f).to) (B.assoc g f U.e).to =
      (U.runit' (B.hcomp g f)).to := by
  apply alt_whisker_right_cancel B U
  apply vcomp_cancel_left B (B.assoc g f U.e)
  have h1 := congrArg (B.vcomp (B.hcomp₂ (B.id₂ g) (B.hcomp₂ (B.id₂ f) (U.lunit' U.e).to)))
    (B.pentagon g f U.e U.e)
  have hlhs :
      B.vcomp (B.hcomp₂ (B.id₂ g) (B.hcomp₂ (B.id₂ f) (U.lunit' U.e).to))
        (B.vcomp (B.hcomp₂ (B.id₂ g) (B.assoc f U.e U.e).to)
          (B.vcomp (B.assoc g (B.hcomp f U.e) U.e).to
            (B.hcomp₂ (B.assoc g f U.e).to (B.id₂ U.e)))) =
      B.vcomp (B.assoc g f U.e).to
        (B.hcomp₂ (B.vcomp (B.hcomp₂ (B.id₂ g) (U.runit' f).to) (B.assoc g f U.e).to)
          (B.id₂ U.e)) := by
    rw [← B.vcomp_assoc, ← B.interchange, B.vcomp_id_left, U.triangle' f U.e,
      ← B.vcomp_assoc, ← B.assoc_nat (B.id₂ g) (U.runit' f).to (B.id₂ U.e),
      B.vcomp_assoc, ← B.interchange, B.vcomp_id_left]
  have hrhs :
      B.vcomp (B.hcomp₂ (B.id₂ g) (B.hcomp₂ (B.id₂ f) (U.lunit' U.e).to))
        (B.vcomp (B.assoc g f (B.hcomp U.e U.e)).to (B.assoc (B.hcomp g f) U.e U.e).to) =
      B.vcomp (B.assoc g f U.e).to (B.hcomp₂ (U.runit' (B.hcomp g f)).to (B.id₂ U.e)) := by
    rw [← B.vcomp_assoc, ← B.assoc_nat (B.id₂ g) (B.id₂ f) (U.lunit' U.e).to,
      B.hcomp₂_id, B.vcomp_assoc, U.triangle' (B.hcomp g f) U.e]
  rw [hlhs, hrhs] at h1
  exact h1

/-- Kelly's identity `lunit' e = runit' e` for any coherent unit `U` on `A`. -/
theorem alt_lunit_eq_runit {A : Obj} (U : AltUnit B A) :
    (U.lunit' U.e).to = (U.runit' U.e).to := by
  have hnat := U.lunit'_nat (U.lunit' U.e).to
  have hstep : B.hcomp₂ (B.id₂ U.e) (U.lunit' U.e).to = (U.lunit' (B.hcomp U.e U.e)).to := by
    apply vcomp_cancel_left B (U.lunit' U.e)
    exact hnat
  have hcomp := congrArg (fun x => B.vcomp x (B.assoc U.e U.e U.e).to) hstep
  rw [U.triangle' U.e U.e, alt_left_triangle B U U.e U.e] at hcomp
  exact (alt_whisker_right_cancel B U hcomp).symm

/-- Uniqueness of identity 1-morphisms up to a unique coherent 2-isomorphism. -/
theorem alt_unit_unique (A : Obj) (U : AltUnit B A) :
    ∃ (φ : TwoIso B.TwoMor B.id₂ B.vcomp (B.id₁ A) U.e),
      (∀ {X : Obj} (f : B.Hom X A),
        B.vcomp (U.lunit' f).to (B.hcomp₂ φ.to (B.id₂ f)) = (B.lunit f).to) ∧
      (∀ {Y : Obj} (g : B.Hom A Y),
        B.vcomp (U.runit' g).to (B.hcomp₂ (B.id₂ g) φ.to) = (B.runit g).to) ∧
      (∀ (ψ : B.TwoMor (B.id₁ A) U.e),
        B.vcomp (U.lunit' (B.id₁ A)).to (B.hcomp₂ ψ (B.id₂ (B.id₁ A))) =
          (B.lunit (B.id₁ A)).to →
        ψ = φ.to) := by
  let φ : TwoIso B.TwoMor B.id₂ B.vcomp (B.id₁ A) U.e :=
    twoIso_vcomp B (B.runit U.e) (twoIso_symm B (U.lunit' (B.id₁ A)))
  have hφ_lunit : B.vcomp φ.to (U.lunit' (B.id₁ A)).to = (B.runit U.e).to := by
    change B.vcomp (B.vcomp (B.runit U.e).to (U.lunit' (B.id₁ A)).inv)
      (U.lunit' (B.id₁ A)).to = (B.runit U.e).to
    rw [B.vcomp_assoc, (U.lunit' (B.id₁ A)).inv_to, B.vcomp_id_right]
  have hl : ∀ {X : Obj} (f : B.Hom X A),
      B.vcomp (U.lunit' f).to (B.hcomp₂ φ.to (B.id₂ f)) = (B.lunit f).to := by
    intro X f
    apply vcomp_cancel_right B (twoIso_hcomp B (U.lunit' (B.id₁ A)) (twoIso_id B f))
    change B.vcomp (B.vcomp (U.lunit' f).to (B.hcomp₂ φ.to (B.id₂ f)))
        (B.hcomp₂ (U.lunit' (B.id₁ A)).to (B.id₂ f)) =
      B.vcomp (B.lunit f).to (B.hcomp₂ (U.lunit' (B.id₁ A)).to (B.id₂ f))
    rw [B.vcomp_assoc, ← B.interchange, B.vcomp_id_left, hφ_lunit,
      ← B.triangle U.e f, ← B.vcomp_assoc, U.lunit'_nat (B.lunit f).to,
      B.vcomp_assoc, alt_left_triangle B U (B.id₁ A) f]
  have hφ_runit : B.vcomp φ.to (U.runit' (B.id₁ A)).to = (B.lunit U.e).to := by
    have h1 := hl U.e
    rw [alt_lunit_eq_runit B U, U.runit'_nat φ.to] at h1
    exact h1
  have hr : ∀ {Y : Obj} (g : B.Hom A Y),
      B.vcomp (U.runit' g).to (B.hcomp₂ (B.id₂ g) φ.to) = (B.runit g).to := by
    intro Y g
    let iso : TwoIso B.TwoMor B.id₂ B.vcomp
        (B.hcomp (B.hcomp g (B.id₁ A)) U.e) (B.hcomp g (B.id₁ A)) :=
      twoIso_vcomp B (twoIso_hcomp B (twoIso_id B g) (U.runit' (B.id₁ A)))
        (B.assoc g (B.id₁ A) U.e)
    apply vcomp_cancel_right B iso
    change B.vcomp (B.vcomp (U.runit' g).to (B.hcomp₂ (B.id₂ g) φ.to))
        (B.vcomp (B.hcomp₂ (B.id₂ g) (U.runit' (B.id₁ A)).to) (B.assoc g (B.id₁ A) U.e).to) =
      B.vcomp (B.runit g).to
        (B.vcomp (B.hcomp₂ (B.id₂ g) (U.runit' (B.id₁ A)).to) (B.assoc g (B.id₁ A) U.e).to)
    rw [← B.vcomp_assoc (B.vcomp (U.runit' g).to _), B.vcomp_assoc (U.runit' g).to,
      ← B.interchange, B.vcomp_id_left, hφ_runit, B.vcomp_assoc, B.triangle g U.e,
      U.runit'_nat (B.runit g).to, alt_right_triangle B U g (B.id₁ A)]
  refine ⟨φ, hl, hr, ?_⟩
  intro ψ hψ
  have hEq : B.vcomp (U.lunit' (B.id₁ A)).to (B.hcomp₂ ψ (B.id₂ (B.id₁ A))) =
      B.vcomp (U.lunit' (B.id₁ A)).to (B.hcomp₂ φ.to (B.id₂ (B.id₁ A))) := by
    rw [hψ, hl (B.id₁ A)]
  have hwh := vcomp_cancel_left B (U.lunit' (B.id₁ A)) hEq
  exact alt_whisker_right_cancel B (stdUnit B A) hwh

end BicategoryCoherence

section WeakDoubleBicatModel

/-- Syntactic binary-tree expressions for weak 1-morphisms in a non-strict
monoidal/bicategory model. -/
inductive Expr : Type where
  | one : Expr
  | gen : Expr
  | mul : Expr → Expr → Expr

def eval : Expr → Nat
  | Expr.one => 0
  | Expr.gen => 1
  | Expr.mul a b => eval a + eval b

def weakBicat : BicatOn Unit where
  Hom _ _ := Expr
  TwoMor f g := PLift (eval f = eval g)
  id₂ _ := ⟨rfl⟩
  vcomp β α := ⟨α.down.trans β.down⟩
  vcomp_id_left _ := rfl
  vcomp_id_right _ := rfl
  vcomp_assoc _ _ _ := rfl
  id₁ _ := Expr.one
  hcomp g f := Expr.mul g f
  hcomp₂ β α := ⟨by simp [eval, α.down, β.down]⟩
  hcomp₂_id _ _ := rfl
  interchange _ _ _ _ := rfl
  assoc h g f := {
    to := ⟨by simp [eval, Nat.add_assoc]⟩
    inv := ⟨by simp [eval, Nat.add_assoc]⟩
    to_inv := rfl
    inv_to := rfl
  }
  assoc_nat _ _ _ := rfl
  pentagon _ _ _ _ := rfl
  lunit f := {
    to := ⟨by simp [eval]⟩
    inv := ⟨by simp [eval]⟩
    to_inv := rfl
    inv_to := rfl
  }
  runit f := {
    to := ⟨by simp [eval]⟩
    inv := ⟨by simp [eval]⟩
    to_inv := rfl
    inv_to := rfl
  }
  lunit_nat _ := rfl
  runit_nat _ := rfl
  triangle _ _ := rfl

def weakDoubleBicat : DoubleBicat where
  Obj := Unit
  H := weakBicat
  V := weakBicat
  Sq h₁ h₂ v₁ v₂ := PLift (eval h₁ + eval v₂ = eval v₁ + eval h₂)
  hSqComp σ₂ σ₁ := ⟨by
    have h2 := σ₂.down
    have h1 := σ₁.down
    simp only [weakBicat, eval]
    omega⟩
  vSqComp σ₂ σ₁ := ⟨by
    have h2 := σ₂.down
    have h1 := σ₁.down
    simp only [weakBicat, eval]
    omega⟩
  hSqId v := ⟨by simp [weakBicat, eval]⟩
  vSqId h := ⟨by simp [weakBicat, eval]⟩
  act α₁ α₂ β₁ β₂ σ := ⟨by
    have hσ := σ.down
    rw [← α₁.down, ← α₂.down, ← β₁.down, ← β₂.down]
    exact hσ⟩
  act_id _ := rfl
  act_comp _ _ _ _ _ _ _ _ _ := rfl
  sq_interchange _ _ _ _ := rfl
  hSq_lunit _ := rfl
  hSq_runit _ := rfl
  vSq_lunit _ := rfl
  vSq_runit _ := rfl
  id_sq_compat _ := rfl

end WeakDoubleBicatModel

end OMA.P_mo_431009

open OMA.S_mo_431009 OMA.P_mo_431009 in
theorem OMA.solution : type_of% @OMA.S_mo_431009.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Kelly coherence for unitors in any bicategory
    intro Obj B
    refine ⟨?_, ?_, ?_⟩
    · intro A B' C g f
      exact alt_left_triangle B (stdUnit B C) g f
    · intro A B' C g f
      exact alt_right_triangle B (stdUnit B A) g f
    · intro A
      exact alt_lunit_eq_runit B (stdUnit B A)
  · -- 2. Uniqueness of identity 1-morphisms up to unique coherent 2-isomorphism
    intro Obj B A U
    exact alt_unit_unique B A U
  · -- 3. Double bicategory square unit restoration, identity compatibility,
    --    globular embedding functoriality, and interchange with identity squares
    intro D
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A B C D' h₁ h₂ v₁ v₂ σ
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [D.hSq_lunit σ, D.act_comp,
          (D.H.lunit h₁).to_inv, (D.H.lunit h₂).to_inv,
          D.V.vcomp_id_left, D.V.vcomp_id_left, D.act_id]
      · rw [D.hSq_runit σ, D.act_comp,
          (D.H.runit h₁).to_inv, (D.H.runit h₂).to_inv,
          D.V.vcomp_id_left, D.V.vcomp_id_left, D.act_id]
      · rw [D.vSq_lunit σ, D.act_comp,
          D.H.vcomp_id_left, D.H.vcomp_id_left,
          (D.V.lunit v₁).to_inv, (D.V.lunit v₂).to_inv, D.act_id]
      · rw [D.vSq_runit σ, D.act_comp,
          D.H.vcomp_id_left, D.H.vcomp_id_left,
          (D.V.runit v₁).to_inv, (D.V.runit v₂).to_inv, D.act_id]
    · intro A
      rw [D.hSq_lunit (D.vSqId (D.H.id₁ A)), D.hSq_runit (D.vSqId (D.H.id₁ A))]
      have hlr := alt_lunit_eq_runit D.H (stdUnit D.H A)
      have hinv := twoIso_inv_eq D.H (D.H.lunit (D.H.id₁ A)) (D.H.runit (D.H.id₁ A)) hlr
      rw [hinv]
    · intro A B h
      exact D.act_id (D.vSqId h)
    · intro A B h h' h'' β α
      change D.act (D.H.id₂ h) β (D.V.id₂ (D.V.id₁ A)) (D.V.id₂ (D.V.id₁ B))
        (D.act (D.H.id₂ h) α (D.V.id₂ (D.V.id₁ A)) (D.V.id₂ (D.V.id₁ B)) (D.vSqId h)) = _
      rw [D.act_comp, D.H.vcomp_id_left, D.V.vcomp_id_left, D.V.vcomp_id_left]
      rfl
    · intro A B C D' E F h m k v₁ v₂ w₁ w₂ σ₂ σ₁
      exact D.sq_interchange (D.hSqId w₂) σ₂ (D.hSqId v₂) σ₁
  · -- 4. Non-strict double bicategory witness
    refine ⟨weakDoubleBicat, (), (), Expr.gen, Expr.gen, ?_, ?_⟩
    · intro heq
      cases heq
    · intro heq
      cases heq

