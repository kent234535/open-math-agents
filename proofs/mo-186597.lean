import OMAStatements.S_mo_186597

namespace OMA.S_mo_186597

private lemma lt_mono {X : Type} {j : Set X → Set X} (hj : IsLTOperator j)
    {A B : Set X} (hAB : A ⊆ B) : j A ⊆ j B := by
  have hinter : A ∩ B = A := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hAB hx⟩⟩
  intro x hx
  have hx' : x ∈ j (A ∩ B) := hinter.symm ▸ hx
  rw [hj.2.2 A B] at hx'
  exact hx'.2

private lemma lt_eq_union_empty {X : Type} {j : Set X → Set X} (hj : IsLTOperator j)
    (S : Set X) : j S = S ∪ j ∅ := by
  ext x
  constructor
  · intro hx
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · right
      have hcompl : x ∈ j Sᶜ := hj.1 Sᶜ hxS
      have hbot : S ∩ Sᶜ = ∅ := by
        ext y
        exact ⟨fun hy => hy.2 hy.1, fun hy => False.elim hy⟩
      have hxinter : x ∈ j S ∩ j Sᶜ := ⟨hx, hcompl⟩
      rw [← hj.2.2 S Sᶜ, hbot] at hxinter
      exact hxinter
  · rintro (hx | hx)
    · exact hj.1 S hx
    · exact lt_mono hj (fun _ h => False.elim h) hx

private lemma lt_union {X : Type} {j : Set X → Set X} (hj : IsLTOperator j)
    (S T : Set X) : j (S ∪ T) = j S ∪ j T := by
  rw [lt_eq_union_empty hj (S ∪ T), lt_eq_union_empty hj S, lt_eq_union_empty hj T]
  ext x
  constructor
  · rintro ((hxS | hxT) | hx0)
    · exact Or.inl (Or.inl hxS)
    · exact Or.inr (Or.inl hxT)
    · exact Or.inl (Or.inr hx0)
  · rintro ((hxS | hx0) | (hxT | hx0))
    · exact Or.inl (Or.inl hxS)
    · exact Or.inr hx0
    · exact Or.inl (Or.inr hxT)
    · exact Or.inr hx0

private lemma isLTOperator_union_const {X : Type} (B : Set X) :
    IsLTOperator (fun S : Set X => S ∪ B) := by
  refine ⟨fun _ _ hx => Or.inl hx, fun S => ?_, fun S T => ?_⟩
  · ext x
    exact ⟨fun hx => hx.elim id Or.inr, fun hx => Or.inl hx⟩
  · ext x
    constructor
    · rintro (⟨hxS, hxT⟩ | hxB)
      · exact ⟨Or.inl hxS, Or.inl hxT⟩
      · exact ⟨Or.inr hxB, Or.inr hxB⟩
    · rintro ⟨hxS | hxB, hxT | hxB'⟩
      · exact Or.inl ⟨hxS, hxT⟩
      · exact Or.inr hxB'
      · exact Or.inr hxB
      · exact Or.inr hxB

private lemma ltOperator_equiv_set (X : Type) :
    Nonempty ({j : Set X → Set X // IsLTOperator j} ≃ Set X) := by
  refine ⟨{
    toFun := fun j => j.1 ∅
    invFun := fun B => ⟨fun S => S ∪ B, isLTOperator_union_const B⟩
    left_inv := fun ⟨j, hj⟩ => by
      apply Subtype.ext
      funext S
      exact (lt_eq_union_empty hj S).symm
    right_inv := fun B => by
      ext x
      exact ⟨fun hx => hx.elim False.elim id, fun hx => Or.inr hx⟩
  }⟩

private lemma interior_mono {X : Type} {int : Set X → Set X} (hint : IsInteriorOp int)
    {A B : Set X} (hAB : A ⊆ B) : int A ⊆ int B := by
  have hinter : A ∩ B = A := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hAB hx⟩⟩
  intro x hx
  have hx' : x ∈ int (A ∩ B) := hinter.symm ▸ hx
  rw [hint.2.2.2 A B] at hx'
  exact hx'.2

private lemma isTopology_of_interior {X : Type} {int : Set X → Set X} (hint : IsInteriorOp int) :
    IsTopology {U : Set X | int U = U} := by
  refine ⟨hint.2.2.1, fun U V hU hV => ?_, fun F hF => ?_⟩
  · show int (U ∩ V) = U ∩ V
    rw [hint.2.2.2 U V, hU, hV]
  · show int {x : X | ∃ U ∈ F, x ∈ U} = {x : X | ∃ U ∈ F, x ∈ U}
    ext x
    constructor
    · exact fun hx => hint.1 _ hx
    · rintro ⟨U, hUF, hxU⟩
      have hUopen : int U = U := hF U hUF
      have hsub : U ⊆ {y : X | ∃ V ∈ F, y ∈ V} := fun y hy => ⟨U, hUF, hy⟩
      exact interior_mono hint hsub (hUopen.symm ▸ hxU)

private lemma isInteriorOp_of_topology {X : Type} {O : Set (Set X)} (hO : IsTopology O) :
    IsInteriorOp (fun S : Set X => {x : X | ∃ U ∈ O, U ⊆ S ∧ x ∈ U}) := by
  refine ⟨fun S x ⟨U, _, hUS, hxU⟩ => hUS hxU, fun S => ?_, ?_, fun S T => ?_⟩
  · ext x
    constructor
    · rintro ⟨U, _, hU, hxU⟩
      exact hU hxU
    · rintro ⟨U, hUO, hUS, hxU⟩
      exact ⟨U, hUO, fun y hy => ⟨U, hUO, hUS, hy⟩, hxU⟩
  · ext x
    exact ⟨fun _ => trivial, fun _ => ⟨Set.univ, hO.1, fun _ _ => trivial, trivial⟩⟩
  · ext x
    constructor
    · rintro ⟨U, hUO, hUST, hxU⟩
      exact ⟨⟨U, hUO, fun y hy => (hUST hy).1, hxU⟩,
        ⟨U, hUO, fun y hy => (hUST hy).2, hxU⟩⟩
    · rintro ⟨⟨U₁, hU₁O, hU₁S, hxU₁⟩, ⟨U₂, hU₂O, hU₂T, hxU₂⟩⟩
      exact ⟨U₁ ∩ U₂, hO.2.1 U₁ U₂ hU₁O hU₂O,
        fun y hy => ⟨hU₁S hy.1, hU₂T hy.2⟩, ⟨hxU₁, hxU₂⟩⟩

private lemma interiorOp_equiv_topology (X : Type) :
    Nonempty ({int : Set X → Set X // IsInteriorOp int} ≃
      {O : Set (Set X) // IsTopology O}) := by
  refine ⟨{
    toFun := fun ⟨int, hint⟩ => ⟨{U : Set X | int U = U}, isTopology_of_interior hint⟩
    invFun := fun ⟨O, hO⟩ =>
      ⟨fun S => {x : X | ∃ U ∈ O, U ⊆ S ∧ x ∈ U}, isInteriorOp_of_topology hO⟩
    left_inv := fun ⟨int, hint⟩ => by
      apply Subtype.ext
      funext S
      ext x
      constructor
      · rintro ⟨U, hU, hUS, hxU⟩
        exact interior_mono hint hUS (hU.symm ▸ hxU)
      · intro hx
        exact ⟨int S, hint.2.1 S, hint.1 S, hx⟩
    right_inv := fun ⟨O, hO⟩ => by
      apply Subtype.ext
      ext U
      constructor
      · intro hEq
        have hopen : {x : X | ∃ V ∈ {V : Set X | V ∈ O ∧ V ⊆ U}, x ∈ V} ∈ O :=
          hO.2.2 {V : Set X | V ∈ O ∧ V ⊆ U} (fun _ hV => hV.1)
        have hset : {x : X | ∃ V ∈ {V : Set X | V ∈ O ∧ V ⊆ U}, x ∈ V} = U := by
          ext x
          have hx := Set.ext_iff.mp hEq x
          exact ⟨fun ⟨V, ⟨hVO, hVU⟩, hxV⟩ => hx.mp ⟨V, hVO, hVU, hxV⟩,
            fun hxU => let ⟨V, hVO, hVU, hxV⟩ := hx.mpr hxU; ⟨V, ⟨hVO, hVU⟩, hxV⟩⟩
        exact hset ▸ hopen
      · intro hUO
        ext x
        exact ⟨fun ⟨V, _, hVU, hxV⟩ => hVU hxV, fun hxU => ⟨U, hUO, fun _ h => h, hxU⟩⟩
  }⟩

private lemma sierpinskiInt_isInteriorOp {X : Type} (x₀ : X) :
    IsInteriorOp (sierpinskiInt x₀) := by
  refine ⟨fun S x hx => ?_, fun S => ?_, ?_, fun S T => ?_⟩
  · rcases hx with hall | ⟨rfl, hx₀⟩
    · exact hall x
    · exact hx₀
  · ext x
    constructor
    · rintro (hall | ⟨rfl, hx₀⟩)
      · exact hall x
      · exact hx₀
    · rintro (hall | ⟨rfl, hx₀⟩)
      · exact Or.inl (fun y => Or.inl hall)
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, hx₀⟩⟩
  · ext x
    exact ⟨fun _ => trivial, fun _ => Or.inl (fun _ => trivial)⟩
  · ext x
    constructor
    · rintro (hall | ⟨rfl, hx₀⟩)
      · exact ⟨Or.inl (fun y => (hall y).1), Or.inl (fun y => (hall y).2)⟩
      · exact ⟨Or.inr ⟨rfl, hx₀.1⟩, Or.inr ⟨rfl, hx₀.2⟩⟩
    · rintro ⟨hS, hT⟩
      rcases hS with hallS | ⟨hxeq, hx₀S⟩
      · rcases hT with hallT | ⟨hxeq, hx₀T⟩
        · exact Or.inl (fun y => ⟨hallS y, hallT y⟩)
        · exact Or.inr ⟨hxeq, ⟨hallS x₀, hx₀T⟩⟩
      · rcases hT with hallT | ⟨_, hx₀T⟩
        · exact Or.inr ⟨hxeq, ⟨hx₀S, hallT x₀⟩⟩
        · exact Or.inr ⟨hxeq, ⟨hx₀S, hx₀T⟩⟩

private lemma sierpinskiInt_not_union {X : Type} {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    ∃ S T : Set X,
      sierpinskiInt x₀ (S ∪ T) ≠ sierpinskiInt x₀ S ∪ sierpinskiInt x₀ T := by
  refine ⟨{x₀}, {x : X | x ≠ x₀}, fun heq => ?_⟩
  have hmem : x₁ ∈ sierpinskiInt x₀ ({x₀} ∪ {x : X | x ≠ x₀}) := by
    left
    intro y
    by_cases hy : y = x₀
    · exact Or.inl hy
    · exact Or.inr hy
  rw [heq] at hmem
  rcases hmem with (hall | ⟨heq₁, _⟩) | (hall | ⟨heq₁, _⟩)
  · exact hne (hall x₁).symm
  · exact hne heq₁.symm
  · exact hall x₀ rfl
  · exact hne heq₁.symm

private lemma sierpinskiInt_not_inter_const {X : Type} {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    (A : Set X) : ∃ S : Set X, sierpinskiInt x₀ S ≠ S ∩ A := by
  by_cases hx₁A : x₁ ∈ A
  · refine ⟨{x₁}, fun heq => ?_⟩
    have hmem : x₁ ∈ ({x₁} : Set X) ∩ A := ⟨rfl, hx₁A⟩
    rw [← heq] at hmem
    rcases hmem with hall | ⟨heq₁, _⟩
    · exact hne (hall x₀)
    · exact hne heq₁.symm
  · refine ⟨Set.univ, fun heq => ?_⟩
    have hmem : x₁ ∈ sierpinskiInt x₀ Set.univ := Or.inl (fun _ => trivial)
    rw [heq] at hmem
    exact hx₁A hmem.2

private lemma germ_comonad_laws {X : Type} (int : Set X → Set X) (hint : IsInteriorOp int)
    (F : X → Type) (x : X) (g : GermCarrier int hint F x) :
    germCounit hint x (germComult hint x g) = g ∧
    germMap hint (germCounit hint) x (germComult hint x g) = g ∧
    germComult hint x (germComult hint x g) =
      germMap hint (germComult hint) x (germComult hint x g) := by
  refine Quotient.inductionOn g (fun _ => ⟨rfl, rfl, rfl⟩)

private lemma germ_unit_equiv {X : Type} (int : Set X → Set X) (hint : IsInteriorOp int)
    (x : X) : Nonempty (GermCarrier int hint (fun _ => Unit) x ≃ Unit) := by
  refine ⟨{
    toFun := fun _ => ()
    invFun := fun _ =>
      Quotient.mk (germSetoid int hint (fun _ => Unit) x)
        ⟨⟨Set.univ, hint.2.2.1, trivial⟩, fun _ _ => ()⟩
    left_inv := fun g => Quotient.inductionOn g (fun p =>
      Quotient.sound ⟨p.1.1, p.1.2.1, p.1.2.2, fun _ _ => trivial, fun _ h => h,
        fun _ _ => rfl⟩)
    right_inv := fun _ => rfl
  }⟩

private lemma germ_prod_equiv {X : Type} (int : Set X → Set X) (hint : IsInteriorOp int)
    (F₁ F₂ : X → Type) (x : X) :
    Nonempty (GermCarrier int hint (fun y => F₁ y × F₂ y) x ≃
      GermCarrier int hint F₁ x × GermCarrier int hint F₂ x) := by
  let pairFn : GermCarrier int hint F₁ x → GermCarrier int hint F₂ x →
      GermCarrier int hint (fun y => F₁ y × F₂ y) x :=
    Quotient.lift₂
      (fun p₁ p₂ => Quotient.mk (germSetoid int hint (fun y => F₁ y × F₂ y) x)
        ⟨⟨p₁.1.1 ∩ p₂.1.1, by rw [hint.2.2.2, p₁.1.2.1, p₂.1.2.1], ⟨p₁.1.2.2, p₂.1.2.2⟩⟩,
          fun y hy => (p₁.2 y hy.1, p₂.2 y hy.2)⟩)
      (fun _ _ _ _ ⟨W₁, hW₁, hx₁, hW₁a, hW₁b, heq₁⟩ ⟨W₂, hW₂, hx₂, hW₂a, hW₂b, heq₂⟩ =>
        Quotient.sound ⟨W₁ ∩ W₂, by rw [hint.2.2.2, hW₁, hW₂], ⟨hx₁, hx₂⟩,
          fun _ hy => ⟨hW₁a hy.1, hW₂a hy.2⟩,
          fun _ hy => ⟨hW₁b hy.1, hW₂b hy.2⟩,
          fun y hy => Prod.ext (heq₁ y hy.1) (heq₂ y hy.2)⟩)
  refine ⟨{
    toFun := fun g =>
      (germMap hint (fun _ p => p.1) x g, germMap hint (fun _ p => p.2) x g)
    invFun := fun fg => pairFn fg.1 fg.2
    left_inv := fun g => Quotient.inductionOn g (fun p =>
      Quotient.sound ⟨p.1.1, p.1.2.1, p.1.2.2,
        fun _ hy => ⟨hy, hy⟩, fun _ hy => hy, fun _ _ => rfl⟩)
    right_inv := fun ⟨g₁, g₂⟩ =>
      Quotient.inductionOn₂ g₁ g₂ (fun p₁ p₂ =>
        Prod.ext
          (Quotient.sound ⟨p₁.1.1 ∩ p₂.1.1, by rw [hint.2.2.2, p₁.1.2.1, p₂.1.2.1],
            ⟨p₁.1.2.2, p₂.1.2.2⟩, fun _ hy => hy, fun _ hy => hy.1, fun _ _ => rfl⟩)
          (Quotient.sound ⟨p₁.1.1 ∩ p₂.1.1, by rw [hint.2.2.2, p₁.1.2.1, p₂.1.2.1],
            ⟨p₁.1.2.2, p₂.1.2.2⟩, fun _ hy => hy, fun _ hy => hy.2, fun _ _ => rfl⟩))
  }⟩

private lemma germ_subobject_recovers_interior {X : Type} (int : Set X → Set X)
    (hint : IsInteriorOp int) (S : Set X) :
    {x : X | Nonempty (GermCarrier int hint (fun y => PLift (y ∈ S)) x)} = int S := by
  ext x
  constructor
  · rintro ⟨g⟩
    rcases Quotient.exists_rep g with ⟨⟨⟨U, hU, hxU⟩, s⟩, _⟩
    have hUS : U ⊆ S := fun y hy => (s y hy).down
    exact interior_mono hint hUS (hU.symm ▸ hxU)
  · intro hx
    exact ⟨Quotient.mk (germSetoid int hint (fun y => PLift (y ∈ S)) x)
      ⟨⟨int S, hint.2.1 S, hx⟩, fun _ hy => ⟨hint.1 S hy⟩⟩⟩

end OMA.S_mo_186597

open OMA.S_mo_186597 in
theorem OMA.solution : type_of% @OMA.S_mo_186597.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    exact ⟨ltOperator_equiv_set X, fun j hj => ⟨lt_eq_union_empty hj, lt_union hj⟩⟩
  · intro X
    exact interiorOp_equiv_topology X
  · intro X x₀ x₁ hne
    exact ⟨sierpinskiInt_isInteriorOp x₀,
      sierpinskiInt_not_union hne,
      sierpinskiInt_not_inter_const hne⟩
  · intro X int hint
    exact ⟨germ_comonad_laws int hint,
      germ_unit_equiv int hint,
      germ_prod_equiv int hint,
      germ_subobject_recovers_interior int hint⟩
