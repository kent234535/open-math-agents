import OMAStatements.S_mo_476353

open OMA.S_mo_476353

namespace OMA.P_mo_476353

private lemma add_zero_of_complex (T : TopSpace) (D : DeRhamComplex T) (k : Nat) (a : D.Form k) :
    D.add k a (D.zero k) = a := by
  rw [D.add_comm k a (D.zero k), D.zero_add k a]

private lemma neg_add_cancel_of_complex (T : TopSpace) (D : DeRhamComplex T) (k : Nat) (a : D.Form k) :
    D.add k (D.neg k a) a = D.zero k := by
  rw [D.add_comm k (D.neg k a) a, D.add_neg_cancel k a]

private lemma vanishesNear_zero (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) :
    VanishesNearNbhd T D N k (D.zero k) :=
  ⟨fun _ => True, ⟨T.isOpen_univ, fun _ _ => trivial⟩, D.vanishes_zero k _⟩

private lemma vanishesNear_add (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat)
    (ω₁ ω₂ : D.Form k) (h₁ : VanishesNearNbhd T D N k ω₁) (h₂ : VanishesNearNbhd T D N k ω₂) :
    VanishesNearNbhd T D N k (D.add k ω₁ ω₂) := by
  rcases h₁ with ⟨U₁, ⟨hOpen₁, hSub₁⟩, hV₁⟩
  rcases h₂ with ⟨U₂, ⟨hOpen₂, hSub₂⟩, hV₂⟩
  refine ⟨fun x => U₁ x ∧ U₂ x, ⟨T.isOpen_inter U₁ U₂ hOpen₁ hOpen₂, fun x hx => ⟨hSub₁ x hx, hSub₂ x hx⟩⟩, ?_⟩
  exact D.vanishes_add k ω₁ ω₂ _
    (D.vanishes_mono k ω₁ U₁ _ (fun _ h => h.1) hV₁)
    (D.vanishes_mono k ω₂ U₂ _ (fun _ h => h.2) hV₂)

private lemma vanishesNear_neg (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat)
    (ω : D.Form k) (h : VanishesNearNbhd T D N k ω) :
    VanishesNearNbhd T D N k (D.neg k ω) := by
  rcases h with ⟨U, hNbhd, hV⟩
  exact ⟨U, hNbhd, D.vanishes_neg k ω U hV⟩

private lemma vanishesNear_d (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat)
    (ω : D.Form k) (h : VanishesNearNbhd T D N k ω) :
    VanishesNearNbhd T D N (k + 1) (D.d k ω) := by
  rcases h with ⟨U, ⟨hOpen, hSub⟩, hV⟩
  exact ⟨U, ⟨hOpen, hSub⟩, D.vanishes_d k ω U hOpen hV⟩

private def relD (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop)
    (m : Nat) (x : RelForm T D N m) : RelForm T D N (m + 1) :=
  ⟨D.d m x.1, vanishesNear_d T D N m x.1 x.2⟩

private lemma vanishesNear_iff_of_germRel (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop)
    (k : Nat) (ω₁ ω₂ : D.Form k) (h : GermRel T D N k ω₁ ω₂) :
    VanishesNearNbhd T D N k ω₁ = VanishesNearNbhd T D N k ω₂ := by
  apply propext
  constructor
  · intro h1
    have heq : ω₂ = D.add k (D.neg k (D.add k ω₁ (D.neg k ω₂))) ω₁ := by
      let c := D.add k ω₁ (D.neg k ω₂)
      have hsum : D.add k c ω₂ = ω₁ := by
        dsimp only [c]
        rw [D.add_assoc k ω₁ (D.neg k ω₂) ω₂, neg_add_cancel_of_complex T D k ω₂,
          add_zero_of_complex T D k ω₁]
      calc
        ω₂ = D.add k (D.zero k) ω₂ := (D.zero_add k ω₂).symm
        _ = D.add k (D.add k (D.neg k c) c) ω₂ := by rw [neg_add_cancel_of_complex T D k c]
        _ = D.add k (D.neg k c) (D.add k c ω₂) := D.add_assoc k (D.neg k c) c ω₂
        _ = D.add k (D.neg k c) ω₁ := by rw [hsum]
    rw [heq]
    exact vanishesNear_add T D N k _ _ (vanishesNear_neg T D N k _ h) h1
  · intro h2
    have heq : ω₁ = D.add k (D.add k ω₁ (D.neg k ω₂)) ω₂ := by
      rw [D.add_assoc k ω₁ (D.neg k ω₂) ω₂, neg_add_cancel_of_complex T D k ω₂,
        add_zero_of_complex T D k ω₁]
    rw [heq]
    exact vanishesNear_add T D N k _ _ h h2

private def germVanishes (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) :
    GermForm T D N k → Prop :=
  Quot.lift (VanishesNearNbhd T D N k) (vanishesNear_iff_of_germRel T D N k)

private def germD (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop) (m : Nat) :
    GermForm T D N m → GermForm T D N (m + 1) :=
  Quot.lift
    (fun ω => Quot.mk (GermRel T D N (m + 1)) (D.d m ω))
    (fun ω₁ ω₂ h => by
      apply Quot.sound
      unfold GermRel at h ⊢
      have hd := vanishesNear_d T D N m _ h
      rw [D.d_add m ω₁ (D.neg m ω₂), D.d_neg m ω₂] at hd
      exact hd)

private def discreteBoolSpace : TopSpace where
  X := Bool
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial

private def discreteForm : Nat → Type
  | 0 => Bool → Int
  | _ + 1 => Unit

private def discreteZero : ∀ k, discreteForm k
  | 0 => fun _ => 0
  | _ + 1 => ()

private def discreteAdd : ∀ k, discreteForm k → discreteForm k → discreteForm k
  | 0, f, g => fun x => f x + g x
  | _ + 1, _, _ => ()

private def discreteNeg : ∀ k, discreteForm k → discreteForm k
  | 0, f => fun x => -f x
  | _ + 1, _ => ()

private def discreteVanishes : ∀ k, discreteForm k → (Bool → Prop) → Prop
  | 0, f, U => ∀ x, U x → f x = 0
  | _ + 1, _, _ => True

private def discreteComplex : DeRhamComplex discreteBoolSpace where
  Form := discreteForm
  zero := discreteZero
  add := discreteAdd
  neg := discreteNeg
  add_assoc := fun k a b c => by
    cases k with
    | zero => funext x; exact Int.add_assoc (a x) (b x) (c x)
    | succ _ => rfl
  add_comm := fun k a b => by
    cases k with
    | zero => funext x; exact Int.add_comm (a x) (b x)
    | succ _ => rfl
  zero_add := fun k a => by
    cases k with
    | zero => funext x; exact Int.zero_add (a x)
    | succ _ => rfl
  add_neg_cancel := fun k a => by
    cases k with
    | zero => funext x; exact Int.add_right_neg (a x)
    | succ _ => rfl
  d := fun _ _ => ()
  d_add := fun _ _ _ => rfl
  d_neg := fun _ _ => rfl
  d_comp := fun _ _ => rfl
  VanishesOn := discreteVanishes
  vanishes_zero := fun k U => by
    cases k with
    | zero => intro _ _; rfl
    | succ _ => trivial
  vanishes_add := fun k a b U ha hb => by
    cases k with
    | zero =>
      intro x hx
      dsimp only [discreteAdd]
      rw [ha x hx, hb x hx]
      rfl
    | succ _ => trivial
  vanishes_neg := fun k a U ha => by
    cases k with
    | zero =>
      intro x hx
      dsimp only [discreteNeg]
      rw [ha x hx]
      rfl
    | succ _ => trivial
  vanishes_mono := fun k a U V hVU ha => by
    cases k with
    | zero => intro x hx; exact ha x (hVU x hx)
    | succ _ => trivial
  vanishes_d := fun _ _ _ _ _ => trivial

end OMA.P_mo_476353

theorem OMA.solution : type_of% @OMA.S_mo_476353.main := by
  refine ⟨?_, ?_⟩
  · intro T D N k
    refine ⟨OMA.P_mo_476353.vanishesNear_zero T D N k,
      OMA.P_mo_476353.vanishesNear_add T D N k,
      OMA.P_mo_476353.vanishesNear_neg T D N k,
      OMA.P_mo_476353.vanishesNear_d T D N k,
      ⟨OMA.P_mo_476353.relD T D N, fun _ _ => rfl, fun m x => D.d_comp m x.1⟩,
      ?_, ?_⟩
    · refine ⟨fun _ _ h => Subtype.ext h, ?_, ?_⟩
      · intro c
        induction c using Quot.ind with
        | _ ω => exact ⟨ω, rfl⟩
      · intro ω
        constructor
        · intro hq
          have hlift := congrArg (OMA.P_mo_476353.germVanishes T D N k) hq
          change VanishesNearNbhd T D N k ω = VanishesNearNbhd T D N k (D.zero k) at hlift
          have h0 : VanishesNearNbhd T D N k (D.zero k) :=
            OMA.P_mo_476353.vanishesNear_zero T D N k
          have hω : VanishesNearNbhd T D N k ω := hlift.symm ▸ h0
          exact ⟨⟨ω, hω⟩, rfl⟩
        · rintro ⟨⟨ω', hω'⟩, rfl⟩
          apply Quot.sound
          unfold GermRel
          have hneg0 : D.neg k (D.zero k) = D.zero k := by
            have h := D.add_neg_cancel k (D.zero k)
            rw [D.zero_add k] at h
            exact h
          rw [hneg0, OMA.P_mo_476353.add_zero_of_complex T D k ω']
          exact hω'
    · refine ⟨OMA.P_mo_476353.germD T D N, fun _ _ => rfl, ?_⟩
      intro m z
      induction z using Quot.ind with
      | _ ω =>
        change Quot.mk (GermRel T D N (m + 2)) (D.d (m + 1) (D.d m ω)) = _
        rw [D.d_comp m ω]
  · refine ⟨OMA.P_mo_476353.discreteBoolSpace, OMA.P_mo_476353.discreteComplex,
      fun b => b = true, ?_, ?_⟩
    · refine ⟨⟨fun b => if b then 0 else 1, ⟨fun b => b = true, ⟨trivial, fun _ h => h⟩, ?_⟩⟩, ?_⟩
      · intro x hx
        rw [hx]
        rfl
      · intro h
        have hfalse := congrFun h false
        cases hfalse
    · refine ⟨fun _ => 1, ?_⟩
      rintro ⟨U, ⟨_, hSub⟩, hV⟩
      have h1 : (1 : Int) = 0 := hV true (hSub true rfl)
      cases h1
