import OMAStatements.S_mo_310893

-- Problem: Self-additive posets
-- Upstream: formal-conjectures statements/mo-310893.lean:0 (declaration OMA.S_mo_310893.main)
-- Credit: @kent234535

open OMA.S_mo_310893
open FirstOrder FirstOrder.Language

namespace OMA.P_mo_310893

/-! ## Section 1: Basic properties of elementary embeddings in Language.order -/

/-- Helper to attach Language.orderStructure locally. -/
local instance instOrderStruct (A : Type*) [PartialOrder A] : Language.order.Structure A :=
  Language.orderStructure A

lemma isElementary_of_orderIso {A B : Type*} [PartialOrder A] [PartialOrder B] (e : A ≃o B) :
    IsElementary e := by
  let iso : A ≃[Language.order] B :=
    { toEquiv := e.toEquiv
      map_fun' := fun {n} f => by cases f
      map_rel' := fun {n} r x => by
        cases r
        change e (x 0) ≤ e (x 1) ↔ x 0 ≤ x 1
        exact e.le_iff_le }
  exact ⟨iso.toElementaryEmbedding, fun _ => rfl⟩

lemma isElementary_comp {A B C : Type*} [PartialOrder A] [PartialOrder B] [PartialOrder C]
    {f : A → B} {g : B → C} (hf : IsElementary f) (hg : IsElementary g) :
    IsElementary (g ∘ f) := by
  rcases hf with ⟨ef, hef⟩
  rcases hg with ⟨eg, heg⟩
  exact ⟨eg.comp ef, fun a => by simp [hef, heg]⟩

lemma isElementary_congr {A B : Type*} [PartialOrder A] [PartialOrder B]
    {f g : A → B} (h : ∀ a, f a = g a) (hf : IsElementary f) : IsElementary g := by
  rcases hf with ⟨e, he⟩
  exact ⟨e, fun a => (he a).trans (h a)⟩

/-- An elementary embedding between posets preserves nonemptiness. -/
lemma nonempty_iff_of_elementary {A B : Type*} [PartialOrder A] [PartialOrder B]
    (e : A ↪ₑ[Language.order] B) : Nonempty A ↔ Nonempty B := by
  constructor
  · rintro ⟨a⟩; exact ⟨e a⟩
  · rintro ⟨b⟩
    by_contra hA
    let s : Language.order.Sentence :=
      ∼ (∀' (∼ (Term.var (Sum.inr (0 : Fin 1)) =' Term.var (Sum.inr 0))))
    have hfalse : ¬ (A ⊨ s) := by
      simp only [s, Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
        BoundedFormula.realize_all, BoundedFormula.realize_bdEqual, Term.realize_var,
        not_forall, not_not]
      rintro ⟨a, _⟩
      exact hA ⟨a⟩
    have htrue : B ⊨ s := by
      simp only [s, Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
        BoundedFormula.realize_all, BoundedFormula.realize_bdEqual, Term.realize_var,
        not_forall, not_not]
      exact ⟨b, by simp⟩
    exact hfalse ((e.map_sentence s).mpr htrue)

/-! ## Section 2: Feferman–Vaught theorem for ordered sums (`A ⊕ₗ C`) -/

lemma toLex_inl_le_inl_iff {A C : Type*} [PartialOrder A] [PartialOrder C] (a₁ a₂ : A) :
    (toLex (Sum.inl a₁) : A ⊕ₗ C) ≤ toLex (Sum.inl a₂) ↔ a₁ ≤ a₂ := by
  change Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inl a₁) (Sum.inl a₂) ↔ a₁ ≤ a₂
  exact Sum.lex_inl_inl

lemma toLex_inr_le_inr_iff {A C : Type*} [PartialOrder A] [PartialOrder C] (c₁ c₂ : C) :
    (toLex (Sum.inr c₁) : A ⊕ₗ C) ≤ toLex (Sum.inr c₂) ↔ c₁ ≤ c₂ := by
  change Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inr c₁) (Sum.inr c₂) ↔ c₁ ≤ c₂
  exact Sum.lex_inr_inr

lemma toLex_inl_le_inr {A C : Type*} [PartialOrder A] [PartialOrder C] (a : A) (c : C) :
    (toLex (Sum.inl a) : A ⊕ₗ C) ≤ toLex (Sum.inr c) :=
  Sum.Lex.sep a c

lemma not_toLex_inr_le_inl {A C : Type*} [PartialOrder A] [PartialOrder C] (c : C) (a : A) :
    ¬ ((toLex (Sum.inr c) : A ⊕ₗ C) ≤ toLex (Sum.inl a)) :=
  fun h => by cases h

/-- Combine an A-assignment and a C-assignment according to a boolean side mask. -/
def combine {ι A C : Type*} (s : ι → Bool) (fA : ι → A) (fC : ι → C) : ι → A ⊕ₗ C :=
  fun i => if s i then toLex (Sum.inr (fC i)) else toLex (Sum.inl (fA i))

/-- Finite conjunction of bounded formulas. -/
def conjList {α : Type*} {n : ℕ} :
    List (Language.order.BoundedFormula α n) → Language.order.BoundedFormula α n
  | [] => ⊤
  | φ :: rest => φ ⊓ conjList rest

/-- Finite disjunction of bounded formulas. -/
def disjList {α : Type*} {n : ℕ} :
    List (Language.order.BoundedFormula α n) → Language.order.BoundedFormula α n
  | [] => ⊥
  | φ :: rest => φ ⊔ disjList rest

lemma realize_conjList {α : Type*} {n : ℕ} {M : Type*} [PartialOrder M]
    (L : List (Language.order.BoundedFormula α n)) (v : α → M) (xs : Fin n → M) :
    (conjList L).Realize v xs ↔ ∀ φ ∈ L, φ.Realize v xs := by
  induction L with
  | nil => simp [conjList]
  | cons φ rest ih => simp [conjList, ih]

lemma realize_disjList {α : Type*} {n : ℕ} {M : Type*} [PartialOrder M]
    (L : List (Language.order.BoundedFormula α n)) (v : α → M) (xs : Fin n → M) :
    (disjList L).Realize v xs ↔ ∃ φ ∈ L, φ.Realize v xs := by
  induction L with
  | nil => simp [disjList]
  | cons φ rest ih => simp [disjList, ih]

/-- Negate a disjunction of pairs (ψ_i ∧ θ_i) into a disjunction of pairs. -/
def negPairList {α : Type*} {n : ℕ} :
    List (Language.order.BoundedFormula α n × Language.order.BoundedFormula α n) →
      List (Language.order.BoundedFormula α n × Language.order.BoundedFormula α n)
  | [] => [(⊤, ⊤)]
  | (ψ, θ) :: rest =>
      (negPairList rest).map (fun p => (∼ψ ⊓ p.1, p.2)) ++
      (negPairList rest).map (fun p => (p.1, ∼θ ⊓ p.2))

lemma realize_negPairList {α : Type*} {n : ℕ} {A C : Type*} [PartialOrder A] [PartialOrder C]
    (D : List (Language.order.BoundedFormula α n × Language.order.BoundedFormula α n))
    (vA : α → A) (vC : α → C) (xA : Fin n → A) (xC : Fin n → C) :
    (∃ p ∈ negPairList D, p.1.Realize vA xA ∧ p.2.Realize vC xC) ↔
      ¬ (∃ p ∈ D, p.1.Realize vA xA ∧ p.2.Realize vC xC) := by
  induction D with
  | nil => simp [negPairList]
  | cons hd rest ih =>
    rcases hd with ⟨ψ, θ⟩
    simp only [negPairList, List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · rintro ⟨q, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩), h1, h2⟩
      · simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not] at h1
        rintro ⟨r, rfl | hr, hr1, hr2⟩
        · exact h1.1 hr1
        · exact (ih.mp ⟨p, hp, h1.2, h2⟩) ⟨r, hr, hr1, hr2⟩
      · simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not] at h2
        rintro ⟨r, rfl | hr, hr1, hr2⟩
        · exact h2.1 hr2
        · exact (ih.mp ⟨p, hp, h1, h2.2⟩) ⟨r, hr, hr1, hr2⟩
    · intro hnot
      have hrest : ¬ (∃ p ∈ rest, p.1.Realize vA xA ∧ p.2.Realize vC xC) :=
        fun ⟨p, hp, h1, h2⟩ => hnot ⟨p, Or.inr hp, h1, h2⟩
      obtain ⟨p, hp, hp1, hp2⟩ := ih.mpr hrest
      by_cases hψ : ψ.Realize vA xA
      · have hθ : ¬ θ.Realize vC xC := fun h => hnot ⟨(ψ, θ), Or.inl rfl, hψ, h⟩
        refine ⟨(p.1, ∼θ ⊓ p.2), Or.inr ⟨p, hp, rfl⟩, hp1, ?_⟩
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not]
        exact ⟨hθ, hp2⟩
      · refine ⟨(∼ψ ⊓ p.1, p.2), Or.inl ⟨p, hp, rfl⟩, ?_, hp2⟩
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not]
        exact ⟨hψ, hp1⟩

/-- Conjunction of two disjunctions of pairs. -/
def andPairList {α : Type*} {n : ℕ}
    (D₁ D₂ : List (Language.order.BoundedFormula α n × Language.order.BoundedFormula α n)) :
    List (Language.order.BoundedFormula α n × Language.order.BoundedFormula α n) :=
  D₁.flatMap fun p => D₂.map fun q => (p.1 ⊓ q.1, p.2 ⊓ q.2)

lemma realize_andPairList {α : Type*} {n : ℕ} {A C : Type*} [PartialOrder A] [PartialOrder C]
    (D₁ D₂ : List (Language.order.BoundedFormula α n × Language.order.BoundedFormula α n))
    (vA : α → A) (vC : α → C) (xA : Fin n → A) (xC : Fin n → C) :
    (∃ r ∈ andPairList D₁ D₂, r.1.Realize vA xA ∧ r.2.Realize vC xC) ↔
      (∃ p ∈ D₁, p.1.Realize vA xA ∧ p.2.Realize vC xC) ∧
      (∃ q ∈ D₂, q.1.Realize vA xA ∧ q.2.Realize vC xC) := by
  simp only [andPairList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, h1, h2⟩
    simp only [BoundedFormula.realize_inf] at h1 h2
    exact ⟨⟨p, hp, h1.1, h2.1⟩, ⟨q, hq, h1.2, h2.2⟩⟩
  · rintro ⟨⟨p, hp, hp1, hp2⟩, ⟨q, hq, hq1, hq2⟩⟩
    refine ⟨(p.1 ⊓ q.1, p.2 ⊓ q.2), ⟨p, hp, q, hq, rfl⟩, ?_, ?_⟩
    · simp only [BoundedFormula.realize_inf]; exact ⟨hp1, hq1⟩
    · simp only [BoundedFormula.realize_inf]; exact ⟨hp2, hq2⟩

/-- Every term in Language.order is a variable. -/
lemma order_term_eq_var {α : Type*} (t : Language.order.Term α) : ∃ k : α, t = Term.var k := by
  cases t with
  | var k => exact ⟨k, rfl⟩
  | func f _ => cases f

/-- Predicate expressing that a BoundedFormula only depends on variables where mask = side,
polymorphic in universe `u`. -/
def OnlyUses.{u, w} {α : Type w} {n : ℕ} (side : Bool) (sV : α → Bool) (sX : Fin n → Bool)
    (φ : Language.order.BoundedFormula α n) : Prop :=
  ∀ (M : Type u) [PartialOrder M] (v₁ v₂ : α → M) (x₁ x₂ : Fin n → M),
    (∀ i, sV i = side → v₁ i = v₂ i) → (∀ j, sX j = side → x₁ j = x₂ j) →
    (φ.Realize v₁ x₁ ↔ φ.Realize v₂ x₂)

lemma onlyUses_top.{u, w} {α : Type w} {n : ℕ} (side : Bool) (sV : α → Bool) (sX : Fin n → Bool) :
    OnlyUses.{u} side sV sX (⊤ : Language.order.BoundedFormula α n) := by
  intro M _ v₁ v₂ x₁ x₂ _ _; simp

lemma onlyUses_bot.{u, w} {α : Type w} {n : ℕ} (side : Bool) (sV : α → Bool) (sX : Fin n → Bool) :
    OnlyUses.{u} side sV sX (⊥ : Language.order.BoundedFormula α n) := by
  intro M _ v₁ v₂ x₁ x₂ _ _; simp

lemma onlyUses_not.{u, w} {α : Type w} {n : ℕ} {side : Bool} {sV : α → Bool} {sX : Fin n → Bool}
    {φ : Language.order.BoundedFormula α n} (h : OnlyUses.{u} side sV sX φ) :
    OnlyUses.{u} side sV sX (∼φ) := by
  intro M _ v₁ v₂ x₁ x₂ hv hx
  simp only [BoundedFormula.realize_not]
  exact not_congr (h M v₁ v₂ x₁ x₂ hv hx)

lemma onlyUses_inf.{u, w} {α : Type w} {n : ℕ} {side : Bool} {sV : α → Bool} {sX : Fin n → Bool}
    {φ ψ : Language.order.BoundedFormula α n}
    (hφ : OnlyUses.{u} side sV sX φ) (hψ : OnlyUses.{u} side sV sX ψ) :
    OnlyUses.{u} side sV sX (φ ⊓ ψ) := by
  intro M _ v₁ v₂ x₁ x₂ hv hx
  simp only [BoundedFormula.realize_inf]
  exact and_congr (hφ M v₁ v₂ x₁ x₂ hv hx) (hψ M v₁ v₂ x₁ x₂ hv hx)

lemma onlyUses_sup.{u, w} {α : Type w} {n : ℕ} {side : Bool} {sV : α → Bool} {sX : Fin n → Bool}
    {φ ψ : Language.order.BoundedFormula α n}
    (hφ : OnlyUses.{u} side sV sX φ) (hψ : OnlyUses.{u} side sV sX ψ) :
    OnlyUses.{u} side sV sX (φ ⊔ ψ) := by
  intro M _ v₁ v₂ x₁ x₂ hv hx
  simp only [BoundedFormula.realize_sup]
  exact or_congr (hφ M v₁ v₂ x₁ x₂ hv hx) (hψ M v₁ v₂ x₁ x₂ hv hx)

lemma onlyUses_conjList.{u, w} {α : Type w} {n : ℕ} {side : Bool} {sV : α → Bool} {sX : Fin n → Bool}
    {L : List (Language.order.BoundedFormula α n)} (hL : ∀ φ ∈ L, OnlyUses.{u} side sV sX φ) :
    OnlyUses.{u} side sV sX (conjList L) := by
  induction L with
  | nil => exact onlyUses_top.{u} _ _ _
  | cons φ rest ih =>
    exact onlyUses_inf.{u} (hL φ List.mem_cons_self)
      (ih fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ))

lemma onlyUses_disjList.{u, w} {α : Type w} {n : ℕ} {side : Bool} {sV : α → Bool} {sX : Fin n → Bool}
    {L : List (Language.order.BoundedFormula α n)} (hL : ∀ φ ∈ L, OnlyUses.{u} side sV sX φ) :
    OnlyUses.{u} side sV sX (disjList L) := by
  induction L with
  | nil => exact onlyUses_bot.{u} _ _ _
  | cons φ rest ih =>
    exact onlyUses_sup.{u} (hL φ List.mem_cons_self)
      (ih fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ))

lemma onlyUses_all.{u, w} {α : Type w} {n : ℕ} {side : Bool} {sV : α → Bool} {sX : Fin n → Bool}
    {b : Bool} {φ : Language.order.BoundedFormula α (n + 1)}
    (hφ : OnlyUses.{u} side sV (Fin.snoc sX b) φ) :
    OnlyUses.{u} side sV sX (∀' φ) := by
  intro M _ v₁ v₂ x₁ x₂ hv hx
  simp only [BoundedFormula.realize_all]
  refine forall_congr' fun a => hφ M v₁ v₂ (Fin.snoc x₁ a) (Fin.snoc x₂ a) hv ?_
  intro j hj
  revert hj
  refine Fin.lastCases ?_ (fun i => ?_) j
  · intro _; simp
  · intro hj
    simp only [Fin.snoc_castSucc] at hj ⊢
    exact hx i hj

lemma onlyUses_negPairList.{u, v, w} {α : Type w} {n : ℕ} {sV : α → Bool} {sX : Fin n → Bool}
    {D : List (Language.order.BoundedFormula α n × Language.order.BoundedFormula α n)}
    (hD : ∀ p ∈ D, OnlyUses.{u} false sV sX p.1 ∧ OnlyUses.{v} true sV sX p.2) :
    ∀ p ∈ negPairList D, OnlyUses.{u} false sV sX p.1 ∧ OnlyUses.{v} true sV sX p.2 := by
  induction D with
  | nil =>
    intro p hp; simp [negPairList] at hp; subst hp
    exact ⟨onlyUses_top.{u} _ _ _, onlyUses_top.{v} _ _ _⟩
  | cons hd rest ih =>
    rcases hd with ⟨ψ, θ⟩
    have hhd := hD (ψ, θ) List.mem_cons_self
    have hrest := ih fun p hp => hD p (List.mem_cons_of_mem _ hp)
    intro q hq
    simp only [negPairList, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨onlyUses_inf.{u} (onlyUses_not.{u} hhd.1) (hrest p hp).1, (hrest p hp).2⟩
    · exact ⟨(hrest p hp).1, onlyUses_inf.{v} (onlyUses_not.{v} hhd.2) (hrest p hp).2⟩

lemma onlyUses_andPairList.{u, v, w} {α : Type w} {n : ℕ} {sV : α → Bool} {sX : Fin n → Bool}
    {D₁ D₂ : List (Language.order.BoundedFormula α n × Language.order.BoundedFormula α n)}
    (hD₁ : ∀ p ∈ D₁, OnlyUses.{u} false sV sX p.1 ∧ OnlyUses.{v} true sV sX p.2)
    (hD₂ : ∀ p ∈ D₂, OnlyUses.{u} false sV sX p.1 ∧ OnlyUses.{v} true sV sX p.2) :
    ∀ r ∈ andPairList D₁ D₂, OnlyUses.{u} false sV sX r.1 ∧ OnlyUses.{v} true sV sX r.2 := by
  intro r hr
  simp only [andPairList, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨p, hp, q, hq, rfl⟩
  exact ⟨onlyUses_inf.{u} (hD₁ p hp).1 (hD₂ q hq).1, onlyUses_inf.{v} (hD₁ p hp).2 (hD₂ q hq).2⟩

lemma exists_sublist_filter {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P] :
    ∃ S ∈ L.sublists, ∀ x, x ∈ S ↔ x ∈ L ∧ P x := by
  refine ⟨L.filter (fun x => decide (P x)), List.mem_sublists.mpr List.filter_sublist, fun x => ?_⟩
  simp [List.mem_filter]

/-- Feferman–Vaught decomposition for ordered sums `A ⊕ₗ C` of nonempty posets. -/
theorem feferman_vaught.{u, v, w} {α : Type w} :
    ∀ {n : ℕ} (φ : Language.order.BoundedFormula α n) (sV : α → Bool) (sX : Fin n → Bool),
      ∃ D : List (Language.order.BoundedFormula α n × Language.order.BoundedFormula α n),
        (∀ p ∈ D, OnlyUses.{u} false sV sX p.1 ∧ OnlyUses.{v} true sV sX p.2) ∧
        ∀ (A : Type u) (C : Type v) [PartialOrder A] [PartialOrder C] [Nonempty A] [Nonempty C]
          (vA : α → A) (vC : α → C) (xA : Fin n → A) (xC : Fin n → C),
          φ.Realize (combine sV vA vC) (combine sX xA xC) ↔
            ∃ p ∈ D, p.1.Realize vA xA ∧ p.2.Realize vC xC := by
  intro n φ
  induction φ with
  | falsum =>
    intro sV sX
    refine ⟨[], (fun _ h => nomatch h), fun A C _ _ _ _ _ _ _ _ => ?_⟩
    simp only [BoundedFormula.Realize, List.not_mem_nil, false_and, exists_false]
  | equal t₁ t₂ =>
    intro sV sX
    obtain ⟨k₁, rfl⟩ := order_term_eq_var t₁
    obtain ⟨k₂, rfl⟩ := order_term_eq_var t₂
    have heval : ∀ (A : Type u) (C : Type v) [PartialOrder A] [PartialOrder C]
        (vA : α → A) (vC : α → C) (xA : Fin _ → A) (xC : Fin _ → C) (k : α ⊕ Fin _),
        Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k : Language.order.Term _) =
          if Sum.elim sV sX k then toLex (Sum.inr (Sum.elim vC xC k))
          else toLex (Sum.inl (Sum.elim vA xA k)) := by
      intro A C _ _ vA vC xA xC k
      cases k <;> rfl
    cases h1 : Sum.elim sV sX k₁ <;> cases h2 : Sum.elim sV sX k₂
    · -- both false (in A)
      refine ⟨[(Term.var k₁ =' Term.var k₂, ⊤)], ?_, ?_⟩
      · intro p hp; simp at hp; subst hp
        refine ⟨?_, onlyUses_top.{v} _ _ _⟩
        intro M _ v₁ v₂ x₁ x₂ hv hx
        simp only [BoundedFormula.realize_bdEqual, Term.realize_var]
        have hk : ∀ k, Sum.elim sV sX k = false → Sum.elim v₁ x₁ k = Sum.elim v₂ x₂ k := by
          intro k hk; cases k with
          | inl i => exact hv i hk
          | inr j => exact hx j hk
        rw [hk k₁ h1, hk k₂ h2]
      · intro A C _ _ _ _ vA vC xA xC
        simp only [List.mem_singleton, exists_eq_left, BoundedFormula.realize_top, and_true,
          BoundedFormula.realize_bdEqual, Term.realize_var]
        change Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₁ : Language.order.Term _) =
            Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₂ : Language.order.Term _) ↔
          Sum.elim vA xA k₁ = Sum.elim vA xA k₂
        rw [heval, heval, h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => Sum.inl.inj (ofLex.injective h), fun h => by rw [h]⟩
    · -- k₁ in A, k₂ in C -> false
      refine ⟨[], (fun _ h => nomatch h), fun A C _ _ _ _ vA vC xA xC => ?_⟩
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      change ¬ (Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₁ : Language.order.Term _) =
          Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₂ : Language.order.Term _))
      rw [heval, heval, h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro h
      exact Sum.inl_ne_inr (congrArg ofLex h)
    · -- k₁ in C, k₂ in A -> false
      refine ⟨[], (fun _ h => nomatch h), fun A C _ _ _ _ vA vC xA xC => ?_⟩
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      change ¬ (Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₁ : Language.order.Term _) =
          Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₂ : Language.order.Term _))
      rw [heval, heval, h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro h
      exact Sum.inr_ne_inl (congrArg ofLex h)
    · -- both true (in C)
      refine ⟨[(⊤, Term.var k₁ =' Term.var k₂)], ?_, ?_⟩
      · intro p hp; simp at hp; subst hp
        refine ⟨onlyUses_top.{u} _ _ _, ?_⟩
        intro M _ v₁ v₂ x₁ x₂ hv hx
        simp only [BoundedFormula.realize_bdEqual, Term.realize_var]
        have hk : ∀ k, Sum.elim sV sX k = true → Sum.elim v₁ x₁ k = Sum.elim v₂ x₂ k := by
          intro k hk; cases k with
          | inl i => exact hv i hk
          | inr j => exact hx j hk
        rw [hk k₁ h1, hk k₂ h2]
      · intro A C _ _ _ _ vA vC xA xC
        simp only [List.mem_singleton, exists_eq_left, BoundedFormula.realize_top, true_and,
          BoundedFormula.realize_bdEqual, Term.realize_var]
        change Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₁ : Language.order.Term _) =
            Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₂ : Language.order.Term _) ↔
          Sum.elim vC xC k₁ = Sum.elim vC xC k₂
        rw [heval, heval, h1, h2]
        simp only [↓reduceIte]
        exact ⟨fun h => Sum.inr.inj (ofLex.injective h), fun h => by rw [h]⟩
  | rel R ts =>
    intro sV sX
    cases R
    obtain ⟨k₁, hk₁⟩ := order_term_eq_var (ts 0)
    obtain ⟨k₂, hk₂⟩ := order_term_eq_var (ts 1)
    have hts : ts = ![Term.var k₁, Term.var k₂] := by
      ext i
      match i with
      | ⟨0, _⟩ => exact hk₁
      | ⟨1, _⟩ => exact hk₂
    subst hts
    have heval : ∀ (A : Type u) (C : Type v) [PartialOrder A] [PartialOrder C]
        (vA : α → A) (vC : α → C) (xA : Fin _ → A) (xC : Fin _ → C) (k : α ⊕ Fin _),
        Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k : Language.order.Term _) =
          if Sum.elim sV sX k then toLex (Sum.inr (Sum.elim vC xC k))
          else toLex (Sum.inl (Sum.elim vA xA k)) := by
      intro A C _ _ vA vC xA xC k
      cases k <;> rfl
    cases h1 : Sum.elim sV sX k₁ <;> cases h2 : Sum.elim sV sX k₂
    · -- both in A
      refine ⟨[(BoundedFormula.rel orderRel.le ![Term.var k₁, Term.var k₂], ⊤)], ?_, ?_⟩
      · intro p hp; simp at hp; subst hp
        refine ⟨?_, onlyUses_top.{v} _ _ _⟩
        intro M _ v₁ v₂ x₁ x₂ hv hx
        have hk : ∀ k, Sum.elim sV sX k = false → Sum.elim v₁ x₁ k = Sum.elim v₂ x₂ k := by
          intro k hk; cases k with
          | inl i => exact hv i hk
          | inr j => exact hx j hk
        change Sum.elim v₁ x₁ k₁ ≤ Sum.elim v₁ x₁ k₂ ↔ Sum.elim v₂ x₂ k₁ ≤ Sum.elim v₂ x₂ k₂
        rw [hk k₁ h1, hk k₂ h2]
      · intro A C _ _ _ _ vA vC xA xC
        simp only [List.mem_singleton, exists_eq_left, BoundedFormula.realize_top, and_true]
        change Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₁ : Language.order.Term _) ≤
            Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₂ : Language.order.Term _) ↔
          Sum.elim vA xA k₁ ≤ Sum.elim vA xA k₂
        rw [heval, heval, h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact toLex_inl_le_inl_iff _ _
    · -- k₁ in A, k₂ in C: ALWAYS TRUE!
      refine ⟨[(⊤, ⊤)], fun p hp => by
        simp at hp; subst hp; exact ⟨onlyUses_top.{u} _ _ _, onlyUses_top.{v} _ _ _⟩, ?_⟩
      intro A C _ _ _ _ vA vC xA xC
      simp only [List.mem_singleton, exists_eq_left, BoundedFormula.realize_top, and_self, iff_true]
      change Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₁ : Language.order.Term _) ≤
          Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₂ : Language.order.Term _)
      rw [heval, heval, h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact toLex_inl_le_inr _ _
    · -- k₁ in C, k₂ in A: ALWAYS FALSE!
      refine ⟨[], (fun _ h => nomatch h), ?_⟩
      intro A C _ _ _ _ vA vC xA xC
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      change ¬ (Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₁ : Language.order.Term _) ≤
          Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₂ : Language.order.Term _))
      rw [heval, heval, h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact not_toLex_inr_le_inl _ _
    · -- both in C
      refine ⟨[(⊤, BoundedFormula.rel orderRel.le ![Term.var k₁, Term.var k₂])], ?_, ?_⟩
      · intro p hp; simp at hp; subst hp
        refine ⟨onlyUses_top.{u} _ _ _, ?_⟩
        intro M _ v₁ v₂ x₁ x₂ hv hx
        have hk : ∀ k, Sum.elim sV sX k = true → Sum.elim v₁ x₁ k = Sum.elim v₂ x₂ k := by
          intro k hk; cases k with
          | inl i => exact hv i hk
          | inr j => exact hx j hk
        change Sum.elim v₁ x₁ k₁ ≤ Sum.elim v₁ x₁ k₂ ↔ Sum.elim v₂ x₂ k₁ ≤ Sum.elim v₂ x₂ k₂
        rw [hk k₁ h1, hk k₂ h2]
      · intro A C _ _ _ _ vA vC xA xC
        simp only [List.mem_singleton, exists_eq_left, BoundedFormula.realize_top, true_and]
        change Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₁ : Language.order.Term _) ≤
            Term.realize (Sum.elim (combine sV vA vC) (combine sX xA xC)) (Term.var k₂ : Language.order.Term _) ↔
          Sum.elim vC xC k₁ ≤ Sum.elim vC xC k₂
        rw [heval, heval, h1, h2]
        simp only [↓reduceIte]
        exact toLex_inr_le_inr_iff _ _
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro sV sX
    obtain ⟨D₁, hU₁, hR₁⟩ := ih₁ sV sX
    obtain ⟨D₂, hU₂, hR₂⟩ := ih₂ sV sX
    refine ⟨negPairList D₁ ++ D₂, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact onlyUses_negPairList.{u, v} hU₁ p hp1
      · exact hU₂ p hp2
    · intro A C _ _ _ _ vA vC xA xC
      simp only [BoundedFormula.realize_imp, hR₁, hR₂, List.mem_append]
      rw [imp_iff_not_or, ← realize_negPairList D₁ vA vC xA xC]
      constructor
      · rintro (⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩)
        · exact ⟨p, Or.inl hp, h1, h2⟩
        · exact ⟨p, Or.inr hp, h1, h2⟩
      · rintro ⟨p, hp | hp, h1, h2⟩
        · exact Or.inl ⟨p, hp, h1, h2⟩
        · exact Or.inr ⟨p, hp, h1, h2⟩
  | all φ ih =>
    intro sV sX
    obtain ⟨D_A, hU_A, hR_A⟩ := ih sV (Fin.snoc sX false)
    obtain ⟨D_C, hU_C, hR_C⟩ := ih sV (Fin.snoc sX true)
    let L_A := D_A.sublists.map fun S => (∀' disjList (S.map Prod.fst), conjList (S.map (fun p => ∀' p.2)))
    let L_C := D_C.sublists.map fun S => (conjList (S.map (fun p => ∀' p.1)), ∀' disjList (S.map Prod.snd))
    refine ⟨andPairList L_A L_C, ?_, ?_⟩
    · refine onlyUses_andPairList.{u, v} ?_ ?_
      · intro q hq
        rcases List.mem_map.mp hq with ⟨S, hS, rfl⟩
        have hSsub := List.mem_sublists.mp hS
        refine ⟨onlyUses_all.{u} (b := false) (onlyUses_disjList.{u} fun ψ hψ => ?_),
                onlyUses_conjList.{v} fun θ hθ => ?_⟩
        · rcases List.mem_map.mp hψ with ⟨p, hp, rfl⟩
          exact (hU_A p (hSsub.subset hp)).1
        · rcases List.mem_map.mp hθ with ⟨p, hp, rfl⟩
          exact onlyUses_all.{v} (b := false) (hU_A p (hSsub.subset hp)).2
      · intro q hq
        rcases List.mem_map.mp hq with ⟨S, hS, rfl⟩
        have hSsub := List.mem_sublists.mp hS
        refine ⟨onlyUses_conjList.{u} fun ψ hψ => ?_,
                onlyUses_all.{v} (b := true) (onlyUses_disjList.{v} fun θ hθ => ?_)⟩
        · rcases List.mem_map.mp hψ with ⟨p, hp, rfl⟩
          exact onlyUses_all.{u} (b := true) (hU_C p (hSsub.subset hp)).1
        · rcases List.mem_map.mp hθ with ⟨p, hp, rfl⟩
          exact (hU_C p (hSsub.subset hp)).2
    · intro A C _ _ hneA hneC vA vC xA xC
      rw [realize_andPairList]
      simp only [BoundedFormula.realize_all]
      have hsplit : (∀ z : A ⊕ₗ C, φ.Realize (combine sV vA vC) (Fin.snoc (combine sX xA xC) z)) ↔
          (∀ a : A, φ.Realize (combine sV vA vC) (Fin.snoc (combine sX xA xC) (toLex (Sum.inl a)))) ∧
          (∀ c : C, φ.Realize (combine sV vA vC) (Fin.snoc (combine sX xA xC) (toLex (Sum.inr c)))) := by
        constructor
        · intro h; exact ⟨fun a => h (toLex (Sum.inl a)), fun c => h (toLex (Sum.inr c))⟩
        · rintro ⟨hA, hC⟩ z
          cases h : ofLex z with
          | inl a =>
            have hz : z = toLex (Sum.inl a) := ofLex.injective h
            rw [hz]; exact hA a
          | inr c =>
            have hz : z = toLex (Sum.inr c) := ofLex.injective h
            rw [hz]; exact hC c
      rw [hsplit]
      have hsnocA : ∀ (a : A) (c₀ : C),
          Fin.snoc (combine sX xA xC) (toLex (Sum.inl a)) = combine (Fin.snoc sX false) (Fin.snoc xA a) (Fin.snoc xC c₀) := by
        intro a c₀; ext j; refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [combine]
        · simp [combine]
      have hsnocC : ∀ (a₀ : A) (c : C),
          Fin.snoc (combine sX xA xC) (toLex (Sum.inr c)) = combine (Fin.snoc sX true) (Fin.snoc xA a₀) (Fin.snoc xC c) := by
        intro a₀ c; ext j; refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [combine]
        · simp [combine]
      let c₀ : C := Classical.choice hneC
      let a₀ : A := Classical.choice hneA
      refine and_congr ?_ ?_
      · -- A-part
        have hirrel : ∀ p ∈ D_A, (∀ c : C, p.2.Realize vC (Fin.snoc xC c)) ↔ p.2.Realize vC (Fin.snoc xC c₀) := by
          intro p hp
          refine ⟨fun h => h c₀, fun h c => ?_⟩
          exact ((hU_A p hp).2 C vC vC (Fin.snoc xC c₀) (Fin.snoc xC c) (fun _ _ => rfl) fun j hj => by
            revert hj
            refine Fin.lastCases ?_ (fun i _ => by simp) j
            intro hj; simp at hj).mp h
        classical
        constructor
        · intro hall
          obtain ⟨S, hSmem, hSiff⟩ := exists_sublist_filter D_A (fun p => p.2.Realize vC (Fin.snoc xC c₀))
          refine ⟨(∀' disjList (S.map Prod.fst), conjList (S.map (fun p => ∀' p.2))),
            List.mem_map.mpr ⟨S, hSmem, rfl⟩, ?_, ?_⟩
          · simp only [BoundedFormula.realize_all, realize_disjList, List.mem_map]
            intro a
            have ha := (hR_A A C vA vC (Fin.snoc xA a) (Fin.snoc xC c₀)).mp (by rw [← hsnocA]; exact hall a)
            rcases ha with ⟨p, hp, hp1, hp2⟩
            exact ⟨p.1, ⟨p, (hSiff p).mpr ⟨hp, hp2⟩, rfl⟩, hp1⟩
          · rw [realize_conjList]
            intro θ hθ
            rcases List.mem_map.mp hθ with ⟨p, hp, rfl⟩
            have hp' := (hSiff p).mp hp
            simp only [BoundedFormula.realize_all]
            exact (hirrel p hp'.1).mpr hp'.2
        · rintro ⟨q, hq, hq1, hq2⟩ a
          rcases List.mem_map.mp hq with ⟨S, hSmem, rfl⟩
          have hSsub := List.mem_sublists.mp hSmem
          rw [hsnocA a c₀, hR_A]
          simp only [BoundedFormula.realize_all, realize_disjList, List.mem_map] at hq1
          obtain ⟨_, ⟨p, hpS, rfl⟩, hp1⟩ := hq1 a
          rw [realize_conjList] at hq2
          have hp2 := hq2 (∀' p.2) (List.mem_map.mpr ⟨p, hpS, rfl⟩)
          simp only [BoundedFormula.realize_all] at hp2
          exact ⟨p, hSsub.subset hpS, hp1, hp2 c₀⟩
      · -- C-part
        have hirrel : ∀ p ∈ D_C, (∀ a : A, p.1.Realize vA (Fin.snoc xA a)) ↔ p.1.Realize vA (Fin.snoc xA a₀) := by
          intro p hp
          refine ⟨fun h => h a₀, fun h a => ?_⟩
          exact ((hU_C p hp).1 A vA vA (Fin.snoc xA a₀) (Fin.snoc xA a) (fun _ _ => rfl) fun j hj => by
            revert hj
            refine Fin.lastCases ?_ (fun i _ => by simp) j
            intro hj; simp at hj).mp h
        classical
        constructor
        · intro hall
          obtain ⟨S, hSmem, hSiff⟩ := exists_sublist_filter D_C (fun p => p.1.Realize vA (Fin.snoc xA a₀))
          refine ⟨(conjList (S.map (fun p => ∀' p.1)), ∀' disjList (S.map Prod.snd)),
            List.mem_map.mpr ⟨S, hSmem, rfl⟩, ?_, ?_⟩
          · rw [realize_conjList]
            intro ψ hψ
            rcases List.mem_map.mp hψ with ⟨p, hp, rfl⟩
            have hp' := (hSiff p).mp hp
            simp only [BoundedFormula.realize_all]
            exact (hirrel p hp'.1).mpr hp'.2
          · simp only [BoundedFormula.realize_all, realize_disjList, List.mem_map]
            intro c
            have hc := (hR_C A C vA vC (Fin.snoc xA a₀) (Fin.snoc xC c)).mp (by rw [← hsnocC]; exact hall c)
            rcases hc with ⟨p, hp, hp1, hp2⟩
            exact ⟨p.2, ⟨p, (hSiff p).mpr ⟨hp, hp1⟩, rfl⟩, hp2⟩
        · rintro ⟨q, hq, hq1, hq2⟩ c
          rcases List.mem_map.mp hq with ⟨S, hSmem, rfl⟩
          have hSsub := List.mem_sublists.mp hSmem
          rw [hsnocC a₀ c, hR_C]
          simp only [BoundedFormula.realize_all, realize_disjList, List.mem_map] at hq2
          obtain ⟨_, ⟨p, hpS, rfl⟩, hp2⟩ := hq2 c
          rw [realize_conjList] at hq1
          have hp1 := hq1 (∀' p.1) (List.mem_map.mpr ⟨p, hpS, rfl⟩)
          simp only [BoundedFormula.realize_all] at hp1
          exact ⟨p, hSsub.subset hpS, hp1 a₀, hp2⟩

/-- Lifting an elementary embedding to the left summand of an ordered sum `A ⊕ₗ C → B ⊕ₗ C`. -/
lemma isElementary_sumLex_left.{u, v} {A B : Type u} {C : Type v}
    [PartialOrder A] [PartialOrder B] [PartialOrder C]
    {f : A → B} (hf : IsElementary f) :
    IsElementary (fun z : A ⊕ₗ C => match ofLex z with
      | Sum.inl a => toLex (Sum.inl (f a))
      | Sum.inr c => toLex (Sum.inr c)) := by
  rcases hf with ⟨e, he⟩
  by_cases hA : Nonempty A
  · have hB : Nonempty B := (nonempty_iff_of_elementary e).mp hA
    by_cases hC : Nonempty C
    · let g : A ⊕ₗ C → B ⊕ₗ C := fun z => match ofLex z with
        | Sum.inl a => toLex (Sum.inl (e a))
        | Sum.inr c => toLex (Sum.inr c)
      refine ⟨⟨g, fun {n} φ v => ?_⟩, fun z => by
        change g z = _
        cases h : ofLex z with
        | inl a => simp [g, h, he]
        | inr c => simp [g, h]⟩
      let a₀ : A := Classical.choice hA
      let c₀ : C := Classical.choice hC
      let sV : Fin n → Bool := fun i => match ofLex (v i) with | Sum.inl _ => false | Sum.inr _ => true
      let vA : Fin n → A := fun i => match ofLex (v i) with | Sum.inl a => a | Sum.inr _ => a₀
      let vC : Fin n → C := fun i => match ofLex (v i) with | Sum.inl _ => c₀ | Sum.inr c => c
      have hv : v = combine sV vA vC := by
        ext i; cases h : ofLex (v i) with
        | inl a =>
          have hi : v i = toLex (Sum.inl a) := ofLex.injective h
          simp [combine, sV, vA, hi]
        | inr c =>
          have hi : v i = toLex (Sum.inr c) := ofLex.injective h
          simp [combine, sV, vC, hi]
      have hgv : g ∘ v = combine sV (e ∘ vA) vC := by
        ext i; simp only [Function.comp_apply, g, combine, sV, vA, vC]
        cases h : ofLex (v i) <;> simp
      obtain ⟨D, -, hFV⟩ := feferman_vaught.{u, v} φ sV Fin.elim0
      have h1 := hFV B C (e ∘ vA) vC Fin.elim0 Fin.elim0
      have h2 := hFV A C vA vC Fin.elim0 Fin.elim0
      simp only [Formula.Realize]
      have helimB : combine (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → B) (Fin.elim0 : Fin 0 → C) = default := by
        ext i; exact Fin.elim0 i
      have helimA : combine (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → C) = default := by
        ext i; exact Fin.elim0 i
      have hdefA : (Fin.elim0 : Fin 0 → A) = default := by ext i; exact Fin.elim0 i
      have hdefB : (Fin.elim0 : Fin 0 → B) = default := by ext i; exact Fin.elim0 i
      rw [hgv, hv, ← helimB, h1, ← helimA, h2]
      refine exists_congr fun p => and_congr_right fun _ => and_congr_left fun _ => ?_
      rw [hdefB, hdefA]
      exact e.map_formula p.1 vA
    · have hC_empty : IsEmpty C := not_nonempty_iff.mp hC
      let isoA : A ⊕ₗ C ≃o A :=
        { toFun := fun z => match ofLex z with | Sum.inl a => a | Sum.inr c => hC_empty.elim c
          invFun := fun a => toLex (Sum.inl a)
          left_inv := fun z => by
            cases h : ofLex z with
            | inl a =>
              have hz : z = toLex (Sum.inl a) := ofLex.injective h
              rw [hz]; rfl
            | inr c => exact hC_empty.elim c
          right_inv := fun _ => rfl
          map_rel_iff' := fun {x y} => by
            cases hx : ofLex x with
            | inl a => cases hy : ofLex y with
              | inl b =>
                have hx' : x = toLex (Sum.inl a) := ofLex.injective hx
                have hy' : y = toLex (Sum.inl b) := ofLex.injective hy
                subst hx' hy'
                exact (toLex_inl_le_inl_iff a b).symm
              | inr c => exact hC_empty.elim c
            | inr c => exact hC_empty.elim c }
      let isoB : B ≃o B ⊕ₗ C :=
        { toFun := fun b => toLex (Sum.inl b)
          invFun := fun z => match ofLex z with | Sum.inl b => b | Sum.inr c => hC_empty.elim c
          left_inv := fun _ => rfl
          right_inv := fun z => by
            cases h : ofLex z with
            | inl b =>
              have hz : z = toLex (Sum.inl b) := ofLex.injective h
              rw [hz]; rfl
            | inr c => exact hC_empty.elim c
          map_rel_iff' := fun {x y} => toLex_inl_le_inl_iff x y }
      have hcomp := isElementary_comp (isElementary_comp (isElementary_of_orderIso isoA) ⟨e, he⟩)
        (isElementary_of_orderIso isoB)
      refine isElementary_congr (fun z => ?_) hcomp
      cases h : ofLex z with
      | inl a =>
        have hz : z = toLex (Sum.inl a) := ofLex.injective h
        rw [hz]; rfl
      | inr c => exact hC_empty.elim c
  · have hA_empty : IsEmpty A := not_nonempty_iff.mp hA
    have hB_empty : IsEmpty B := not_nonempty_iff.mp (mt (nonempty_iff_of_elementary e).mpr hA)
    let iso : A ⊕ₗ C ≃o B ⊕ₗ C :=
      { toFun := fun z => match ofLex z with | Sum.inl a => hA_empty.elim a | Sum.inr c => toLex (Sum.inr c)
        invFun := fun z => match ofLex z with | Sum.inl b => hB_empty.elim b | Sum.inr c => toLex (Sum.inr c)
        left_inv := fun z => by
          cases h : ofLex z with
          | inl a => exact hA_empty.elim a
          | inr c =>
            have hz : z = toLex (Sum.inr c) := ofLex.injective h
            rw [hz]; rfl
        right_inv := fun z => by
          cases h : ofLex z with
          | inl b => exact hB_empty.elim b
          | inr c =>
            have hz : z = toLex (Sum.inr c) := ofLex.injective h
            rw [hz]; rfl
        map_rel_iff' := fun {x y} => by
          cases hx : ofLex x with
          | inl a => exact hA_empty.elim a
          | inr c₁ => cases hy : ofLex y with
            | inl a => exact hA_empty.elim a
            | inr c₂ =>
              have hx' : x = toLex (Sum.inr c₁) := ofLex.injective hx
              have hy' : y = toLex (Sum.inr c₂) := ofLex.injective hy
              subst hx' hy'
              exact (toLex_inr_le_inr_iff c₁ c₂).trans (toLex_inr_le_inr_iff c₁ c₂).symm }
    refine isElementary_congr (fun z => ?_) (isElementary_of_orderIso iso)
    cases h : ofLex z with
    | inl a => exact hA_empty.elim a
    | inr c =>
      have hz : z = toLex (Sum.inr c) := ofLex.injective h
      rw [hz]; rfl

/-- Lifting an elementary embedding to the right summand of an ordered sum `C ⊕ₗ A → C ⊕ₗ B`. -/
lemma isElementary_sumLex_right.{u, v} {A B : Type u} {C : Type v}
    [PartialOrder A] [PartialOrder B] [PartialOrder C]
    {f : A → B} (hf : IsElementary f) :
    IsElementary (fun z : C ⊕ₗ A => match ofLex z with
      | Sum.inl c => toLex (Sum.inl c)
      | Sum.inr a => toLex (Sum.inr (f a))) := by
  rcases hf with ⟨e, he⟩
  by_cases hA : Nonempty A
  · have hB : Nonempty B := (nonempty_iff_of_elementary e).mp hA
    by_cases hC : Nonempty C
    · let g : C ⊕ₗ A → C ⊕ₗ B := fun z => match ofLex z with
        | Sum.inl c => toLex (Sum.inl c)
        | Sum.inr a => toLex (Sum.inr (e a))
      refine ⟨⟨g, fun {n} φ v => ?_⟩, fun z => by
        change g z = _
        cases h : ofLex z with
        | inl c => simp [g, h]
        | inr a => simp [g, h, he]⟩
      let a₀ : A := Classical.choice hA
      let c₀ : C := Classical.choice hC
      let sV : Fin n → Bool := fun i => match ofLex (v i) with | Sum.inl _ => false | Sum.inr _ => true
      let vC : Fin n → C := fun i => match ofLex (v i) with | Sum.inl c => c | Sum.inr _ => c₀
      let vA : Fin n → A := fun i => match ofLex (v i) with | Sum.inl _ => a₀ | Sum.inr a => a
      have hv : v = combine sV vC vA := by
        ext i; cases h : ofLex (v i) with
        | inl c =>
          have hi : v i = toLex (Sum.inl c) := ofLex.injective h
          simp [combine, sV, vC, hi]
        | inr a =>
          have hi : v i = toLex (Sum.inr a) := ofLex.injective h
          simp [combine, sV, vA, hi]
      have hgv : g ∘ v = combine sV vC (e ∘ vA) := by
        ext i; simp only [Function.comp_apply, g, combine, sV, vA, vC]
        cases h : ofLex (v i) <;> simp
      obtain ⟨D, -, hFV⟩ := feferman_vaught.{v, u} φ sV Fin.elim0
      have h1 := hFV C B vC (e ∘ vA) Fin.elim0 Fin.elim0
      have h2 := hFV C A vC vA Fin.elim0 Fin.elim0
      simp only [Formula.Realize]
      have helimB : combine (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → C) (Fin.elim0 : Fin 0 → B) = default := by
        ext i; exact Fin.elim0 i
      have helimA : combine (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → C) (Fin.elim0 : Fin 0 → A) = default := by
        ext i; exact Fin.elim0 i
      have hdefA : (Fin.elim0 : Fin 0 → A) = default := by ext i; exact Fin.elim0 i
      have hdefB : (Fin.elim0 : Fin 0 → B) = default := by ext i; exact Fin.elim0 i
      rw [hgv, hv, ← helimB, h1, ← helimA, h2]
      refine exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [hdefB, hdefA]
      exact e.map_formula p.2 vA
    · have hC_empty : IsEmpty C := not_nonempty_iff.mp hC
      let isoA : C ⊕ₗ A ≃o A :=
        { toFun := fun z => match ofLex z with | Sum.inl c => hC_empty.elim c | Sum.inr a => a
          invFun := fun a => toLex (Sum.inr a)
          left_inv := fun z => by
            cases h : ofLex z with
            | inl c => exact hC_empty.elim c
            | inr a =>
              have hz : z = toLex (Sum.inr a) := ofLex.injective h
              rw [hz]; rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {x y} => by
            cases hx : ofLex x with
            | inl c => exact hC_empty.elim c
            | inr a => cases hy : ofLex y with
              | inl c => exact hC_empty.elim c
              | inr b =>
                have hx' : x = toLex (Sum.inr a) := ofLex.injective hx
                have hy' : y = toLex (Sum.inr b) := ofLex.injective hy
                subst hx' hy'
                exact (toLex_inr_le_inr_iff a b).symm }
      let isoB : B ≃o C ⊕ₗ B :=
        { toFun := fun b => toLex (Sum.inr b)
          invFun := fun z => match ofLex z with | Sum.inl c => hC_empty.elim c | Sum.inr b => b
          left_inv := fun _ => rfl
          right_inv := fun z => by
            cases h : ofLex z with
            | inl c => exact hC_empty.elim c
            | inr b =>
              have hz : z = toLex (Sum.inr b) := ofLex.injective h
              rw [hz]; rfl
          map_rel_iff' := fun {x y} => toLex_inr_le_inr_iff x y }
      have hcomp := isElementary_comp (isElementary_comp (isElementary_of_orderIso isoA) ⟨e, he⟩)
        (isElementary_of_orderIso isoB)
      refine isElementary_congr (fun z => ?_) hcomp
      cases h : ofLex z with
      | inl c => exact hC_empty.elim c
      | inr a =>
        have hz : z = toLex (Sum.inr a) := ofLex.injective h
        rw [hz]; rfl
  · have hA_empty : IsEmpty A := not_nonempty_iff.mp hA
    have hB_empty : IsEmpty B := not_nonempty_iff.mp (mt (nonempty_iff_of_elementary e).mpr hA)
    let iso : C ⊕ₗ A ≃o C ⊕ₗ B :=
      { toFun := fun z => match ofLex z with | Sum.inl c => toLex (Sum.inl c) | Sum.inr a => hA_empty.elim a
        invFun := fun z => match ofLex z with | Sum.inl c => toLex (Sum.inl c) | Sum.inr b => hB_empty.elim b
        left_inv := fun z => by
          cases h : ofLex z with
          | inl c =>
            have hz : z = toLex (Sum.inl c) := ofLex.injective h
            rw [hz]; rfl
          | inr a => exact hA_empty.elim a
        right_inv := fun z => by
          cases h : ofLex z with
          | inl c =>
            have hz : z = toLex (Sum.inl c) := ofLex.injective h
            rw [hz]; rfl
          | inr b => exact hB_empty.elim b
        map_rel_iff' := fun {x y} => by
          cases hx : ofLex x with
          | inl c₁ => cases hy : ofLex y with
            | inl c₂ =>
              have hx' : x = toLex (Sum.inl c₁) := ofLex.injective hx
              have hy' : y = toLex (Sum.inl c₂) := ofLex.injective hy
              subst hx' hy'
              exact (toLex_inl_le_inl_iff c₁ c₂).trans (toLex_inl_le_inl_iff c₁ c₂).symm
            | inr a => exact hA_empty.elim a
          | inr a => exact hA_empty.elim a }
    refine isElementary_congr (fun z => ?_) (isElementary_of_orderIso iso)
    cases h : ofLex z with
    | inl c =>
      have hz : z = toLex (Sum.inl c) := ofLex.injective h
      rw [hz]; rfl
    | inr a => exact hA_empty.elim a

/-! ## Section 3: Finite 1-point insertion and finite subset elementary embeddings -/

/-- Canonical inclusion of `↥(F₁ : Set X) ×ₗ P` into `↥(F₂ : Set X) ×ₗ P` when `F₁ ⊆ F₂`. -/
def inclFin {X P : Type*} {F₁ F₂ : Finset X} (h : F₁ ⊆ F₂) :
    ↥(F₁ : Set X) ×ₗ P → ↥(F₂ : Set X) ×ₗ P :=
  fun z => toLex (⟨(ofLex z).1.1, h (ofLex z).1.2⟩, (ofLex z).2)

/-- Split `↥(F : Set X) ×ₗ P` at a cut into `(L ×ₗ P) ⊕ₗ (R ×ₗ P)` when every element of L < R. -/
def splitOrderIso {X P : Type*} [LinearOrder X] [PartialOrder P]
    (L R F : Finset X) (hLR : ∀ a ∈ L, ∀ b ∈ R, a < b)
    (hU : ∀ x, x ∈ F ↔ x ∈ L ∨ x ∈ R) :
    ↥(F : Set X) ×ₗ P ≃o (↥(L : Set X) ×ₗ P) ⊕ₗ (↥(R : Set X) ×ₗ P) where
  toFun z :=
    if hL : (ofLex z).1.1 ∈ L then
      toLex (Sum.inl (toLex (⟨(ofLex z).1.1, hL⟩, (ofLex z).2)))
    else
      toLex (Sum.inr (toLex (⟨(ofLex z).1.1, ((hU _).mp (ofLex z).1.2).resolve_left hL⟩, (ofLex z).2)))
  invFun w := match ofLex w with
    | Sum.inl z => toLex (⟨(ofLex z).1.1, (hU _).mpr (Or.inl (ofLex z).1.2)⟩, (ofLex z).2)
    | Sum.inr z => toLex (⟨(ofLex z).1.1, (hU _).mpr (Or.inr (ofLex z).1.2)⟩, (ofLex z).2)
  left_inv z := by
    by_cases hL : (ofLex z).1.1 ∈ L <;> simp [hL]
  right_inv w := by
    cases h : ofLex w with
    | inl z =>
      have hw : w = toLex (Sum.inl z) := ofLex.injective h
      rw [hw]; simp
    | inr z =>
      have hw : w = toLex (Sum.inr z) := ofLex.injective h
      have hnotL : (ofLex z).1.1 ∉ L := fun h => lt_irrefl _ (hLR _ h _ (ofLex z).1.2)
      rw [hw]; simp [hnotL]
  map_rel_iff' := fun {z₁ z₂} => by
    change (if hL : (ofLex z₁).1.1 ∈ L then
        (toLex (Sum.inl (toLex ((⟨(ofLex z₁).1.1, hL⟩ : ↥(L : Set X)), (ofLex z₁).2))) :
          (↥(L : Set X) ×ₗ P) ⊕ₗ (↥(R : Set X) ×ₗ P))
      else
        toLex (Sum.inr (toLex ((⟨(ofLex z₁).1.1, ((hU _).mp (ofLex z₁).1.2).resolve_left hL⟩ : ↥(R : Set X)), (ofLex z₁).2)))) ≤
      (if hL : (ofLex z₂).1.1 ∈ L then
        toLex (Sum.inl (toLex ((⟨(ofLex z₂).1.1, hL⟩ : ↥(L : Set X)), (ofLex z₂).2)))
      else
        toLex (Sum.inr (toLex ((⟨(ofLex z₂).1.1, ((hU _).mp (ofLex z₂).1.2).resolve_left hL⟩ : ↥(R : Set X)), (ofLex z₂).2)))) ↔
      z₁ ≤ z₂
    by_cases h1 : (ofLex z₁).1.1 ∈ L <;> by_cases h2 : (ofLex z₂).1.1 ∈ L
    · simp only [h1, h2, ↓reduceDIte, toLex_inl_le_inl_iff, Prod.Lex.le_iff, Subtype.ext_iff]
      rfl
    · have hr2 : (ofLex z₂).1.1 ∈ R := ((hU _).mp (ofLex z₂).1.2).resolve_left h2
      have hlt : (ofLex z₁).1.1 < (ofLex z₂).1.1 := hLR _ h1 _ hr2
      simp only [h1, h2, ↓reduceDIte, toLex_inl_le_inr, true_iff]
      exact Prod.Lex.le_iff.mpr (Or.inl hlt)
    · have hr1 : (ofLex z₁).1.1 ∈ R := ((hU _).mp (ofLex z₁).1.2).resolve_left h1
      have hlt : (ofLex z₂).1.1 < (ofLex z₁).1.1 := hLR _ h2 _ hr1
      simp only [h1, h2, ↓reduceDIte, not_toLex_inr_le_inl, false_iff]
      intro hle
      rcases Prod.Lex.le_iff.mp hle with h | ⟨heq, _⟩
      · exact lt_asymm hlt h
      · exact ne_of_gt hlt (congrArg Subtype.val heq)
    · simp only [h1, h2, ↓reduceDIte, toLex_inr_le_inr_iff, Prod.Lex.le_iff, Subtype.ext_iff]
      rfl

/-- Order isomorphism `{y₀} ×ₗ P ≃o P`. -/
def singletonProdIso {X P : Type*} [LinearOrder X] [PartialOrder P] (y₀ : X) :
    ↥(({y₀} : Finset X) : Set X) ×ₗ P ≃o P where
  toFun z := (ofLex z).2
  invFun p := toLex (⟨y₀, Finset.mem_singleton_self y₀⟩, p)
  left_inv z := by
    apply ofLex.injective
    apply Prod.ext
    · apply Subtype.ext; exact (Finset.mem_singleton.mp (ofLex z).1.2).symm
    · rfl
  right_inv _ := rfl
  map_rel_iff' := fun {z₁ z₂} => by
    have h1 : (ofLex z₁).1.1 = y₀ := Finset.mem_singleton.mp (ofLex z₁).1.2
    have h2 : (ofLex z₂).1.1 = y₀ := Finset.mem_singleton.mp (ofLex z₂).1.2
    have heq : (ofLex z₁).1 = (ofLex z₂).1 := Subtype.ext (h1.trans h2.symm)
    simp [Prod.Lex.le_iff, heq]

/-- Order isomorphism `{a, b} ×ₗ P ≃o Fin 2 ×ₗ P` when `a < b`. -/
def pairProdIso {X P : Type*} [LinearOrder X] [PartialOrder P] {a b : X} (hab : a < b) :
    ↥(({a, b} : Finset X) : Set X) ×ₗ P ≃o Fin 2 ×ₗ P where
  toFun z := toLex (if (ofLex z).1.1 = a then (0 : Fin 2) else 1, (ofLex z).2)
  invFun w := toLex (if (ofLex w).1 = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩, (ofLex w).2)
  left_inv z := by
    apply ofLex.injective
    have hz : (ofLex z).1.1 = a ∨ (ofLex z).1.1 = b := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using (ofLex z).1.2
    rcases hz with h | h
    · apply Prod.ext
      · apply Subtype.ext; simp [h]
      · rfl
    · have hba : b ≠ a := ne_of_gt hab
      apply Prod.ext
      · apply Subtype.ext; simp [h, hba]
      · rfl
  right_inv w := by
    apply ofLex.injective
    have hne : b ≠ a := ne_of_gt hab
    match h : (ofLex w).1 with
    | ⟨0, _⟩ => apply Prod.ext <;> simp [h]
    | ⟨1, _⟩ => apply Prod.ext <;> simp [h, hne]
  map_rel_iff' := fun {z₁ z₂} => by
    change toLex (if (ofLex z₁).1.1 = a then (0 : Fin 2) else 1, (ofLex z₁).2) ≤
      toLex (if (ofLex z₂).1.1 = a then (0 : Fin 2) else 1, (ofLex z₂).2) ↔ z₁ ≤ z₂
    have hz1 : (ofLex z₁).1.1 = a ∨ (ofLex z₁).1.1 = b := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using (ofLex z₁).1.2
    have hz2 : (ofLex z₂).1.1 = a ∨ (ofLex z₂).1.1 = b := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using (ofLex z₂).1.2
    have hne : b ≠ a := ne_of_gt hab
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
    · have heq : (ofLex z₁).1 = (ofLex z₂).1 := Subtype.ext (h1.trans h2.symm)
      simp [Prod.Lex.le_iff, heq]
    · simp only [h1, h2, hne, ↓reduceIte, Prod.Lex.le_iff, ofLex_toLex]
      constructor
      · intro _; left; change (ofLex z₁).1.1 < (ofLex z₂).1.1; rw [h1, h2]; exact hab
      · intro _; left; decide
    · simp only [h1, h2, hne, ↓reduceIte, Prod.Lex.le_iff, ofLex_toLex]
      constructor
      · rintro (h | ⟨h, _⟩) <;> exact absurd h (by decide)
      · rintro (h | ⟨h, _⟩)
        · change (ofLex z₁).1.1 < (ofLex z₂).1.1 at h
          rw [h1, h2] at h
          exact (lt_asymm hab h).elim
        · have h' := congrArg Subtype.val h
          rw [h1, h2] at h'
          exact (hne h').elim
    · have heq : (ofLex z₁).1 = (ofLex z₂).1 := Subtype.ext (h1.trans h2.symm)
      simp [Prod.Lex.le_iff, heq]

/-- Step 2: Inserting one point into a nonempty finite subset induces an elementary embedding. -/
lemma isElementary_insert {P X : Type*} [PartialOrder P] [LinearOrder X]
    (hP : SelfAdditive P) (F : Finset X) (hF : F.Nonempty) (x : X) (hx : x ∉ F) :
    IsElementary (inclFin (P := P) (Finset.subset_insert x F)) := by
  classical
  let L := F.filter (· < x)
  let R := F.filter (x < ·)
  have hLR_union : ∀ y, y ∈ F ↔ y ∈ L ∨ y ∈ R := fun y => by
    simp only [L, R, Finset.mem_filter]
    constructor
    · intro hy
      rcases lt_trichotomy y x with h | rfl | h
      · exact Or.inl ⟨hy, h⟩
      · exact absurd hy hx
      · exact Or.inr ⟨hy, h⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  by_cases hLne : L.Nonempty
  · let y₀ := L.max' hLne
    have hy₀L : y₀ ∈ L := Finset.max'_mem L hLne
    have hy₀x : y₀ < x := (Finset.mem_filter.mp hy₀L).2
    let L' := L.erase y₀
    have hL'_lt_y₀ : ∀ a ∈ L', a < y₀ := fun a ha =>
      lt_of_le_of_ne (Finset.le_max' L a (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
    have hL'_lt_x : ∀ a ∈ L', a < x := fun a ha => lt_trans (hL'_lt_y₀ a ha) hy₀x
    have hx_lt_R : ∀ b ∈ R, x < b := fun b hb => (Finset.mem_filter.mp hb).2
    let iso1 : ↥(F : Set X) ×ₗ P ≃o (↥(L : Set X) ×ₗ P) ⊕ₗ (↥(R : Set X) ×ₗ P) :=
      splitOrderIso L R F (fun a ha b hb => lt_trans (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2) hLR_union
    let iso2 : ↥(L : Set X) ×ₗ P ≃o (↥(L' : Set X) ×ₗ P) ⊕ₗ (↥(({y₀} : Finset X) : Set X) ×ₗ P) :=
      splitOrderIso L' {y₀} L (fun a ha b hb => (Finset.mem_singleton.mp hb) ▸ hL'_lt_y₀ a ha)
        (fun a => by
          by_cases ha : a = y₀
          · subst ha; simp [L', hy₀L]
          · simp [L', ha])
    let iso3 : ↥((insert x F : Finset X) : Set X) ×ₗ P ≃o (↥((insert x L : Finset X) : Set X) ×ₗ P) ⊕ₗ (↥(R : Set X) ×ₗ P) :=
      splitOrderIso (insert x L) R (insert x F)
        (fun a ha b hb => by
          rcases Finset.mem_insert.mp ha with rfl | haL
          · exact hx_lt_R b hb
          · exact lt_trans (Finset.mem_filter.mp haL).2 (hx_lt_R b hb))
        (fun a => by
          simp only [Finset.mem_insert, hLR_union]
          exact ⟨fun h => by rcases h with rfl | hL | hR; exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr hL); exact Or.inr hR,
                 fun h => by rcases h with (rfl | hL) | hR; exact Or.inl rfl; exact Or.inr (Or.inl hL); exact Or.inr (Or.inr hR)⟩)
    let iso4 : ↥((insert x L : Finset X) : Set X) ×ₗ P ≃o (↥(L' : Set X) ×ₗ P) ⊕ₗ (↥(({y₀, x} : Finset X) : Set X) ×ₗ P) :=
      splitOrderIso L' {y₀, x} (insert x L)
        (fun a ha b hb => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact hL'_lt_y₀ a ha
          · exact hL'_lt_x a ha)
        (fun a => by
          simp only [Finset.mem_insert, Finset.mem_singleton, L', Finset.mem_erase]
          by_cases hax : a = x
          · subst hax; simp
          · by_cases hay : a = y₀
            · subst hay; simp [hy₀L]
            · simp [hax, hay])
    have hmid1 := isElementary_comp (isElementary_of_orderIso (singletonProdIso (P := P) y₀)) (hP 0)
    have hmid2 := isElementary_of_orderIso (pairProdIso (P := P) hy₀x).symm
    have hmid := isElementary_comp hmid1 hmid2
    have hL_emb := isElementary_sumLex_right (C := ↥(L' : Set X) ×ₗ P) hmid
    have hL_full := isElementary_comp (isElementary_comp (isElementary_of_orderIso iso2) hL_emb)
      (isElementary_of_orderIso iso4.symm)
    have hF_emb := isElementary_sumLex_left (C := ↥(R : Set X) ×ₗ P) hL_full
    have hF_full := isElementary_comp (isElementary_comp (isElementary_of_orderIso iso1) hF_emb)
      (isElementary_of_orderIso iso3.symm)
    refine isElementary_congr (fun z => ?_) hF_full
    apply ofLex.injective
    by_cases hzL : (ofLex z).1.1 ∈ L
    · by_cases hzL' : (ofLex z).1.1 ∈ L'
      · simp [iso1, iso2, iso3, iso4, splitOrderIso, inclFin, hzL, hzL']
      · have hzy : (ofLex z).1.1 = y₀ := by
          by_contra hne; exact hzL' (Finset.mem_erase.mpr ⟨hne, hzL⟩)
        have hnotL' : y₀ ∉ L' := Finset.notMem_erase y₀ L
        simp [iso1, iso2, iso3, iso4, splitOrderIso, singletonProdIso, pairProdIso, inclFin,
          hzy, hy₀L, hnotL']
    · simp [iso1, iso3, splitOrderIso, inclFin, hzL]
  · have hLempty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLne
    have hRF : R = F := by
      ext y; have := hLR_union y; simp [hLempty] at this; exact this.symm
    have hRne : R.Nonempty := hRF ▸ hF
    let y₀ := R.min' hRne
    have hy₀R : y₀ ∈ R := Finset.min'_mem R hRne
    have hxy₀ : x < y₀ := (Finset.mem_filter.mp hy₀R).2
    let R' := R.erase y₀
    have hy₀_lt_R' : ∀ b ∈ R', y₀ < b := fun b hb =>
      lt_of_le_of_ne (Finset.min'_le R b (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm
    have hx_lt_R' : ∀ b ∈ R', x < b := fun b hb => lt_trans hxy₀ (hy₀_lt_R' b hb)
    let iso1 : ↥(F : Set X) ×ₗ P ≃o (↥(({y₀} : Finset X) : Set X) ×ₗ P) ⊕ₗ (↥(R' : Set X) ×ₗ P) :=
      splitOrderIso {y₀} R' F (fun a ha b hb => (Finset.mem_singleton.mp ha) ▸ hy₀_lt_R' b hb)
        (fun a => by
          rw [← hRF]
          by_cases ha : a = y₀
          · subst ha; simp [R', hy₀R]
          · simp [R', ha])
    let iso2 : ↥((insert x F : Finset X) : Set X) ×ₗ P ≃o (↥(({x, y₀} : Finset X) : Set X) ×ₗ P) ⊕ₗ (↥(R' : Set X) ×ₗ P) :=
      splitOrderIso {x, y₀} R' (insert x F)
        (fun a ha b hb => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hx_lt_R' b hb
          · exact hy₀_lt_R' b hb)
        (fun a => by
          rw [← hRF]
          simp only [Finset.mem_insert, Finset.mem_singleton, R', Finset.mem_erase]
          by_cases hax : a = x
          · subst hax; simp
          · by_cases hay : a = y₀
            · subst hay; simp [hy₀R]
            · simp [hax, hay])
    have hmid1 := isElementary_comp (isElementary_of_orderIso (singletonProdIso (P := P) y₀)) (hP 1)
    have hmid2 := isElementary_of_orderIso (pairProdIso (P := P) hxy₀).symm
    have hmid := isElementary_comp hmid1 hmid2
    have hF_emb := isElementary_sumLex_left (C := ↥(R' : Set X) ×ₗ P) hmid
    have hF_full := isElementary_comp (isElementary_comp (isElementary_of_orderIso iso1) hF_emb)
      (isElementary_of_orderIso iso2.symm)
    refine isElementary_congr (fun z => ?_) hF_full
    apply ofLex.injective
    by_cases hzy : (ofLex z).1.1 = y₀
    · simp [iso1, iso2, splitOrderIso, singletonProdIso, pairProdIso, inclFin, hzy]
    · simp [iso1, iso2, splitOrderIso, inclFin, hzy]

/-- Order isomorphism between `↥(A : Set X) ×ₗ P` and `↥(B : Set X) ×ₗ P` when `A = B`. -/
def finsetEqIso {X P : Type*} [LinearOrder X] [PartialOrder P] {A B : Finset X} (h : A = B) :
    ↥(A : Set X) ×ₗ P ≃o ↥(B : Set X) ×ₗ P where
  toFun z := toLex (⟨(ofLex z).1.1, h ▸ (ofLex z).1.2⟩, (ofLex z).2)
  invFun z := toLex (⟨(ofLex z).1.1, h.symm ▸ (ofLex z).1.2⟩, (ofLex z).2)
  left_inv _ := by subst h; rfl
  right_inv _ := by subst h; rfl
  map_rel_iff' := fun {a b} => by subst h; rfl

/-- Any inclusion `F₁ ⊆ F₂` of finite nonempty subsets induces an elementary embedding `F₁ ×ₗ P ↪ₑ F₂ ×ₗ P`. -/
lemma isElementary_finset_subset {P X : Type*} [PartialOrder P] [LinearOrder X]
    (hP : SelfAdditive P) {F₁ F₂ : Finset X} (hF₁ : F₁.Nonempty) (hsub : F₁ ⊆ F₂) :
    IsElementary (inclFin (P := P) hsub) := by
  classical
  have hgen : ∀ (D : Finset X), Disjoint F₁ D →
      IsElementary (inclFin (P := P) (Finset.subset_union_left (s₁ := F₁) (s₂ := D))) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      have heq : F₁ = F₁ ∪ ∅ := (Finset.union_empty F₁).symm
      exact isElementary_congr (fun z => ofLex.injective (Prod.ext (Subtype.ext rfl) rfl))
        (isElementary_of_orderIso (finsetEqIso (P := P) heq))
    | insert a s ha ih =>
      intro hdisj
      have hdisj_s : Disjoint F₁ s := Disjoint.mono_right (Finset.subset_insert a s) hdisj
      have haF₁ : a ∉ F₁ := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a s)
      have haU : a ∉ F₁ ∪ s := by simp [haF₁, ha]
      have hU_ne : (F₁ ∪ s).Nonempty := hF₁.mono Finset.subset_union_left
      have hstep1 := ih hdisj_s
      have hstep2 := isElementary_insert hP (F₁ ∪ s) hU_ne a haU
      have heq : insert a (F₁ ∪ s) = F₁ ∪ insert a s := by ext x; simp
      have hcomp := isElementary_comp (isElementary_comp hstep1 hstep2)
        (isElementary_of_orderIso (finsetEqIso (P := P) heq))
      exact isElementary_congr (fun z => ofLex.injective (Prod.ext (Subtype.ext rfl) rfl)) hcomp
  have h1 := hgen (F₂ \ F₁) disjoint_sdiff_self_right
  have heq : F₁ ∪ (F₂ \ F₁) = F₂ := Finset.union_sdiff_of_subset hsub
  have hcomp := isElementary_comp h1 (isElementary_of_orderIso (finsetEqIso (P := P) heq))
  exact isElementary_congr (fun z => ofLex.injective (Prod.ext (Subtype.ext rfl) rfl)) hcomp

/-! ## Section 4: Tarski–Vaught directed union & Final Conclusion -/

/-- Canonical inclusion of `↥(F : Set L) ×ₗ P` into `L ×ₗ P`. -/
def inclAmbient {L P : Type*} (F : Finset L) : ↥(F : Set L) ×ₗ P → L ×ₗ P :=
  fun z => toLex ((ofLex z).1.1, (ofLex z).2)

/-- Step 3: For any linear order L and any finite nonempty F ⊆ L, `F ×ₗ P ↪ₑ L ×ₗ P`. -/
lemma finset_realize_iff_ambient {P L : Type*} [PartialOrder P] [LinearOrder L]
    (hP : SelfAdditive P) {α : Type*} :
    ∀ {n : ℕ} (φ : Language.order.BoundedFormula α n)
      (F : Finset L) (_hF : F.Nonempty)
      (v : α → ↥(F : Set L) ×ₗ P) (xs : Fin n → ↥(F : Set L) ×ₗ P),
      φ.Realize v xs ↔ φ.Realize (inclAmbient F ∘ v) (inclAmbient F ∘ xs) := by
  intro n φ
  induction φ with
  | falsum =>
    intro F _ v xs
    rfl
  | equal t₁ t₂ =>
    intro F _ v xs
    obtain ⟨k₁, rfl⟩ := order_term_eq_var t₁
    obtain ⟨k₂, rfl⟩ := order_term_eq_var t₂
    have hinj : Function.Injective (inclAmbient (P := P) F) := fun z₁ z₂ h => by
      apply ofLex.injective
      have h' : ((ofLex z₁).1.1, (ofLex z₁).2) = ((ofLex z₂).1.1, (ofLex z₂).2) := congrArg ofLex h
      exact Prod.ext (Subtype.ext (Prod.mk.inj h').1) (Prod.mk.inj h').2
    change Sum.elim v xs k₁ = Sum.elim v xs k₂ ↔
      Sum.elim (inclAmbient F ∘ v) (inclAmbient F ∘ xs) k₁ =
      Sum.elim (inclAmbient F ∘ v) (inclAmbient F ∘ xs) k₂
    cases k₁ <;> cases k₂ <;> exact hinj.eq_iff.symm
  | rel R ts =>
    intro F _ v xs
    cases R
    obtain ⟨k₁, hk₁⟩ := order_term_eq_var (ts 0)
    obtain ⟨k₂, hk₂⟩ := order_term_eq_var (ts 1)
    have hts : ts = ![Term.var k₁, Term.var k₂] := by
      ext i
      match i with
      | ⟨0, _⟩ => exact hk₁
      | ⟨1, _⟩ => exact hk₂
    subst hts
    have hle : ∀ z₁ z₂ : ↥(F : Set L) ×ₗ P, inclAmbient F z₁ ≤ inclAmbient F z₂ ↔ z₁ ≤ z₂ :=
      fun z₁ z₂ => by
        simp only [inclAmbient, Prod.Lex.le_iff]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Subtype.ext h1, h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨congrArg Subtype.val h1, h2⟩
    change Sum.elim v xs k₁ ≤ Sum.elim v xs k₂ ↔
      Sum.elim (inclAmbient F ∘ v) (inclAmbient F ∘ xs) k₁ ≤
      Sum.elim (inclAmbient F ∘ v) (inclAmbient F ∘ xs) k₂
    cases k₁ <;> cases k₂ <;> exact (hle _ _).symm
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro F hF v xs
    simp only [BoundedFormula.realize_imp]
    exact imp_congr (ih₁ F hF v xs) (ih₂ F hF v xs)
  | all φ ih =>
    intro F hF v xs
    classical
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h z₀
      let x₀ := (ofLex z₀).1
      let F' := insert x₀ F
      have hsub : F ⊆ F' := Finset.subset_insert x₀ F
      have hF' : F'.Nonempty := hF.mono hsub
      obtain ⟨e, he⟩ := isElementary_finset_subset hP hF hsub
      have hF'_all : (∀' φ).Realize (inclFin hsub ∘ v) (inclFin hsub ∘ xs) := by
        have hcomp_v : e ∘ v = inclFin hsub ∘ v := funext fun i => he (v i)
        have hcomp_xs : e ∘ xs = inclFin hsub ∘ xs := funext fun i => he (xs i)
        rw [← hcomp_v, ← hcomp_xs]
        exact (e.map_boundedFormula (∀' φ) v xs).mpr (by simpa [BoundedFormula.realize_all] using h)
      simp only [BoundedFormula.realize_all] at hF'_all
      let z₀' : ↥(F' : Set L) ×ₗ P := toLex (⟨x₀, Finset.mem_insert_self x₀ F⟩, (ofLex z₀).2)
      have hz₀'_sat := hF'_all z₀'
      have htrans := (ih F' hF' (inclFin hsub ∘ v) (Fin.snoc (inclFin hsub ∘ xs) z₀')).mp hz₀'_sat
      have hv_eq : inclAmbient F' ∘ (inclFin hsub ∘ v) = inclAmbient F ∘ v := rfl
      have hxs_eq : inclAmbient F' ∘ Fin.snoc (inclFin hsub ∘ xs) z₀' =
          Fin.snoc (inclAmbient F ∘ xs) z₀ := by
        ext j; refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [inclAmbient, z₀', x₀]
        · simp [inclAmbient, inclFin]
      rw [hv_eq, hxs_eq] at htrans
      exact htrans
    · intro h z
      have h1 := h (inclAmbient F z)
      have hsnoc : inclAmbient F ∘ Fin.snoc xs z = Fin.snoc (inclAmbient F ∘ xs) (inclAmbient F z) := by
        ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      rw [← hsnoc] at h1
      exact (ih F hF v (Fin.snoc xs z)).mpr h1

theorem main_proof : type_of% @OMA.S_mo_310893.main := by
  intro P _ hP X _ Y hY
  classical
  let f : ↥Y ×ₗ P → X ×ₗ P := fun z => toLex (((ofLex z).1 : X), (ofLex z).2)
  refine ⟨⟨f, fun {n} φ v => ?_⟩, fun _ => rfl⟩
  obtain ⟨y₀, hy₀⟩ := hY
  let F : Finset ↥Y := insert ⟨y₀, hy₀⟩ (Finset.univ.image fun i => (ofLex (v i)).1)
  have hF : F.Nonempty := ⟨⟨y₀, hy₀⟩, Finset.mem_insert_self _ _⟩
  let F_X : Finset X := F.image Subtype.val
  have hFX : F_X.Nonempty := hF.image Subtype.val
  let v₀ : Fin n → ↥(F : Set ↥Y) ×ₗ P := fun i =>
    toLex (⟨(ofLex (v i)).1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
      (ofLex (v i)).2)
  have hv_eq : inclAmbient F ∘ v₀ = v := by
    ext i; rfl
  let iso : ↥(F : Set ↥Y) ×ₗ P ≃o ↥(F_X : Set X) ×ₗ P :=
    { toFun := fun z => toLex (⟨(ofLex z).1.1.1, Finset.mem_image_of_mem Subtype.val (ofLex z).1.2⟩, (ofLex z).2)
      invFun := fun z =>
        let hy : (ofLex z).1.1 ∈ Y := by
          rcases Finset.mem_image.mp (ofLex z).1.2 with ⟨y, _, hy⟩
          exact hy ▸ y.2
        let hmem : (⟨(ofLex z).1.1, hy⟩ : ↥Y) ∈ F := by
          rcases Finset.mem_image.mp (ofLex z).1.2 with ⟨y, hyF, hyeq⟩
          have : (⟨(ofLex z).1.1, hy⟩ : ↥Y) = y := Subtype.ext hyeq.symm
          exact this ▸ hyF
        toLex (⟨⟨(ofLex z).1.1, hy⟩, hmem⟩, (ofLex z).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {a b} => by
        change (toLex ((⟨(ofLex a).1.1.1, Finset.mem_image_of_mem Subtype.val (ofLex a).1.2⟩ : ↥(F_X : Set X)),
            (ofLex a).2) : ↥(F_X : Set X) ×ₗ P) ≤
          toLex ((⟨(ofLex b).1.1.1, Finset.mem_image_of_mem Subtype.val (ofLex b).1.2⟩ : ↥(F_X : Set X)),
            (ofLex b).2) ↔ a ≤ b
        simp only [Prod.Lex.le_iff, ofLex_toLex]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Subtype.ext (Subtype.ext (Subtype.mk.inj h1)), h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Subtype.ext (congrArg (fun u => u.1.1) h1), h2⟩ }
  have hfv_eq : inclAmbient F_X ∘ (iso ∘ v₀) = f ∘ v := by
    ext i; rfl
  obtain ⟨e_iso, he_iso⟩ := isElementary_of_orderIso iso
  have h1 := finset_realize_iff_ambient hP φ F hF v₀ default
  have h2 := finset_realize_iff_ambient hP φ F_X hFX (iso ∘ v₀) default
  have hdef1 : (inclAmbient (P := P) F ∘ (default : Fin 0 → _)) = default := by
    ext i; exact Fin.elim0 i
  have hdef2 : (inclAmbient (P := P) F_X ∘ (default : Fin 0 → _)) = default := by
    ext i; exact Fin.elim0 i
  have h3 : φ.Realize (iso ∘ v₀) ↔ φ.Realize v₀ := by
    have hev : e_iso ∘ v₀ = iso ∘ v₀ := funext fun i => he_iso (v₀ i)
    rw [← hev]
    exact e_iso.map_formula φ v₀
  simp only [Formula.Realize] at h3 ⊢
  rw [hv_eq, hdef1] at h1
  rw [hfv_eq, hdef2] at h2
  exact h2.symm.trans (h3.trans h1)

end OMA.P_mo_310893

theorem OMA.solution : type_of% @OMA.S_mo_310893.main := OMA.P_mo_310893.main_proof
