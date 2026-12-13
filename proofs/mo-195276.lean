import OMAStatements.S_mo_195276

/-!
# Proof of MathOverflow 195276: Sufficient Conditions for a Sub-Simplicial Set of a Nerve to be a Joyal Equivalence

Complete self-contained proof of all four parts of `OMA.S_mo_195276.main` with zero extra imports:
1. Joyal's Pushout-Product Theorem `(Λ^m_k ↪ Δ^m) □ (∂Δ^n ↪ Δ^n)` via an explicit finite
   combinatorial inner-horn filtration on chains in `[m] × [n]`, skeletal induction on the
   walking isomorphism `J = N(I)` to prove `eval01 : Q^J → Q × Q` is an inner fibration,
   and deduction of `IsInnerAnodyne i → IsJoyalEquiv i`.
2. Exact pushout lifting for `IsSingleInnerHornStep` and finite induction for `InnerHornFiltration`.
3. Joyal's Spine Theorem: explicit finite inner-horn filtration from `segalSpine n` to `N([n])`
   for every `n ≥ 1`.
4. Sharp obstruction for `∂Δ³ ↪ N([3])`: bijectivity in degrees `≤ 2` and explicit construction
   of the Eilenberg–MacLane quasicategory `K(ℤ/2, 2)` with a Joyal-homotopy-invariant `ℤ/2`
   2-cocycle obstruction witnessing `¬ IsJoyalEquiv (nerveBoundary 3).incl`.
-/

namespace OMA.P_mo_195276

open OMA.S_mo_195276

/-! ### Section 0: Core Simplicial Set & Sub-Simplicial Set Helpers -/

section CoreHelpers

private theorem MonoMap.ext {m n : Nat} {α β : MonoMap m n}
    (h : ∀ i, α.toFun i = β.toFun i) : α = β := by
  cases α; cases β; congr; funext i; exact h i

private theorem SSetHom.ext {X Y : SSet} {f g : SSetHom X Y}
    (h : ∀ {n : Nat} (x : X.obj n), f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext n x; exact h x

private theorem NerveSimplex.ext {C : SmallCat} {n : Nat} {σ τ : NerveSimplex C n}
    (hobj : σ.obj = τ.obj)
    (hhom : ∀ (i j : Fin (n + 1)) (hij : i ≤ j),
      HEq (σ.hom hij) (τ.hom hij)) : σ = τ := by
  cases σ with
  | mk o1 h1 hi1 hc1 =>
    cases τ with
    | mk o2 h2 hi2 hc2 =>
      cases hobj
      have hh : @h1 = @h2 := by
        funext i j hij
        exact eq_of_heq (hhom i j hij)
      cases hh
      rfl

private theorem posetNerveSimplex_ext {n m : Nat} {σ τ : (nerve (posetCat n)).obj m}
    (h : ∀ i, σ.obj i = τ.obj i) : σ = τ := by
  apply NerveSimplex.ext
  · funext i; exact h i
  · intro i j hij
    cases σ with
    | mk o1 h1 hi1 hc1 =>
      cases τ with
      | mk o2 h2 hi2 hc2 =>
        have ho : o1 = o2 := funext h
        cases ho
        exact heq_of_eq (by dsimp only; cases h1 hij; cases h2 hij; rfl)

private def SSetHom.id (X : SSet) : SSetHom X X where
  toFun := fun x => x
  naturality := fun _ _ => rfl

private theorem SSetHom.comp_assoc {W X Y Z : SSet}
    (h : SSetHom Y Z) (g : SSetHom X Y) (f : SSetHom W X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

private theorem SSetHom.id_comp {X Y : SSet} (f : SSetHom X Y) :
    (SSetHom.id Y).comp f = f := by
  cases f; rfl

private theorem SSetHom.comp_id {X Y : SSet} (f : SSetHom X Y) :
    f.comp (SSetHom.id X) = f := by
  cases f; rfl

private theorem SubSSet.incl_isMono {Y : SSet} (S : SubSSet Y) : IsMono S.incl :=
  fun h => Subtype.ext h

private def SubSSet.le {Y : SSet} (S T : SubSSet Y) : Prop :=
  ∀ {n : Nat} (x : Y.obj n), S.mem x → T.mem x

private def SubSSet.inclLe {Y : SSet} {S T : SubSSet Y} (h : SubSSet.le S T) :
    SSetHom S.toSSet T.toSSet where
  toFun := fun x => ⟨x.1, h x.1 x.2⟩
  naturality := fun _ _ => rfl

private theorem SubSSet.le_of_singleStep {Y : SSet} {S T : SubSSet Y}
    (h : IsSingleInnerHornStep S T) : SubSSet.le S T := by
  rcases h with ⟨_, _, _, _, _, _, _, hT⟩
  intro _ x hx
  exact (hT x).mpr (Or.inl hx)

private theorem SubSSet.le_of_filtration {Y : SSet} {S T : SubSSet Y}
    (h : InnerHornFiltration S T) : SubSSet.le S T := by
  induction h with
  | refl => intro _ _ hx; exact hx
  | step _ hstep ih => intro _ x hx; exact SubSSet.le_of_singleStep hstep x (ih x hx)

private theorem hasLLP_id {A E X : SSet} (p : SSetHom E X) : HasLLP (SSetHom.id A) p := by
  intro f g hfg
  refine ⟨f, SSetHom.comp_id f, ?_⟩
  rw [hfg, SSetHom.comp_id]

private theorem hasLLP_comp {A B C E X : SSet} {i : SSetHom A B} {j : SSetHom B C}
    {p : SSetHom E X} (hi : HasLLP i p) (hj : HasLLP j p) : HasLLP (j.comp i) p := by
  intro f g hfg
  obtain ⟨h1, h1i, h1p⟩ := hi f (g.comp j) (by rw [hfg, SSetHom.comp_assoc])
  obtain ⟨h2, h2j, h2p⟩ := hj h1 g h1p
  refine ⟨h2, ?_, h2p⟩
  rw [← SSetHom.comp_assoc, h2j, h1i]

/-- Exact pushout lifting for a single inner-horn attachment `S ⊆ T` inside `Y`. -/
private theorem hasLLP_singleStep {Y E X : SSet} {S T : SubSSet Y}
    (hstep : IsSingleInnerHornStep S T) {p : SSetHom E X} (hp : IsInnerFibration p) :
    HasLLP (SubSSet.inclLe (SubSSet.le_of_singleStep hstep)) p := by
  rcases hstep with ⟨n, k, hk0, hkn, σ, hhorn_iff, hunique, hT_iff⟩
  intro f g hfg
  let σMap : SSetHom (stdSimplex n) T.toSSet :=
    { toFun := fun α => ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩
      naturality := fun γ α => Subtype.ext (Y.map_comp γ α σ) }
  let fHorn : SSetHom (horn n k).toSSet E :=
    { toFun := fun α => f.toFun ⟨Y.map α.1 σ, (hhorn_iff α.1).mpr α.2⟩
      naturality := fun γ α => by
        have hnat := f.naturality γ ⟨Y.map α.1 σ, (hhorn_iff α.1).mpr α.2⟩
        rw [← hnat]
        congr 1
        exact Subtype.ext (Y.map_comp γ α.1 σ) }
  have hsq : p.comp fHorn = (g.comp σMap).comp (horn n k).incl := by
    apply SSetHom.ext
    intro m α
    have h1 := congrArg (fun φ : SSetHom S.toSSet X => φ.toFun ⟨Y.map α.1 σ, (hhorn_iff α.1).mpr α.2⟩) hfg
    exact h1
  obtain ⟨hσ, hhσ_horn, hhσ_p⟩ := hp n k hk0 hkn fHorn (g.comp σMap) hsq
  -- Glue `f` and `hσ` on `T` using uniqueness outside `horn n k`
  let := Classical.propDecidable
  let hval : ∀ {m : Nat} (y : T.toSSet.obj m), E.obj m := fun {m} y =>
    if hs : S.mem y.1 then f.toFun ⟨y.1, hs⟩
    else
      have hex : ∃ α : MonoMap m n, y.1 = Y.map α σ :=
        ((hT_iff y.1).mp y.2).resolve_left hs
      hσ.toFun (Classical.choose hex)
  have hval_S : ∀ {m : Nat} (x : Y.obj m) (hs : S.mem x) (ht : T.mem x),
      hval ⟨x, ht⟩ = f.toFun ⟨x, hs⟩ := by
    intro m x hs ht
    dsimp only [hval]
    rw [dif_pos hs]
  have hval_σ : ∀ {m : Nat} (α : MonoMap m n),
      hval ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩ = hσ.toFun α := by
    intro m α
    dsimp only [hval]
    by_cases hs : S.mem (Y.map α σ)
    · rw [dif_pos hs]
      have hα : (horn n k).mem α := (hhorn_iff α).mp hs
      have h1 := congrArg (fun φ : SSetHom (horn n k).toSSet E => φ.toFun ⟨α, hα⟩) hhσ_horn
      exact h1.symm
    · rw [dif_neg hs]
      apply congrArg hσ.toFun
      have hβ_eq := Classical.choose_spec (((hT_iff (Y.map α σ)).mp ((hT_iff _).mpr (Or.inr ⟨α, rfl⟩))).resolve_left hs)
      have hα_nh : ¬ (horn n k).mem α := fun h => hs ((hhorn_iff α).mpr h)
      have hβ_nh : ¬ (horn n k).mem _ := fun h => hs (hβ_eq.symm ▸ (hhorn_iff _).mpr h)
      exact hunique _ α hβ_nh hα_nh hβ_eq.symm
  let h : SSetHom T.toSSet E :=
    { toFun := fun y => hval y
      naturality := fun γ y => by
        by_cases hs : S.mem y.1
        · have hs' : S.mem (Y.map γ y.1) := S.closed γ hs
          rcases y with ⟨yv, hy⟩
          change hval ⟨Y.map γ yv, _⟩ = E.map γ (hval ⟨yv, hy⟩)
          rw [hval_S _ hs' _, hval_S _ hs _]
          exact f.naturality γ ⟨yv, hs⟩
        · have hex : ∃ α : MonoMap _ n, y.1 = Y.map α σ :=
            ((hT_iff y.1).mp y.2).resolve_left hs
          rcases hex with ⟨α, hα⟩
          have hy : y = ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩ := Subtype.ext hα
          rw [hy]
          have hy' : T.toSSet.map γ ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩ =
              ⟨Y.map (α.comp γ) σ, (hT_iff _).mpr (Or.inr ⟨α.comp γ, rfl⟩)⟩ :=
            Subtype.ext (Y.map_comp γ α σ).symm
          rw [hy', hval_σ (α.comp γ), hval_σ α]
          exact hσ.naturality γ α }
  refine ⟨h, ?_, ?_⟩
  · apply SSetHom.ext
    intro m x
    exact hval_S x.1 x.2 _
  · apply SSetHom.ext
    intro m y
    by_cases hs : S.mem y.1
    · rcases y with ⟨yv, hy⟩
      change p.toFun (hval ⟨yv, hy⟩) = g.toFun ⟨yv, hy⟩
      rw [hval_S yv hs hy]
      have h1 := congrArg (fun φ : SSetHom S.toSSet X => φ.toFun ⟨yv, hs⟩) hfg
      exact h1
    · have hex : ∃ α : MonoMap m n, y.1 = Y.map α σ :=
        ((hT_iff y.1).mp y.2).resolve_left hs
      rcases hex with ⟨α, hα⟩
      have hy : y = ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩ := Subtype.ext hα
      rw [hy]
      change p.toFun (hval ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩) = _
      rw [hval_σ α]
      exact congrArg (fun φ : SSetHom (stdSimplex n) X => φ.toFun α) hhσ_p

/-- Any finite inner-horn filtration `S ⊆ T` has the left lifting property against all inner fibrations. -/
private theorem isInnerAnodyne_of_filtrationLe {Y : SSet} {S T : SubSSet Y}
    (h : InnerHornFiltration S T) :
    IsInnerAnodyne (SubSSet.inclLe (SubSSet.le_of_filtration h)) := by
  induction h with
  | refl =>
    intro E X p _
    exact hasLLP_id p
  | step hSM hMT ih =>
    intro E X p hp
    have hcomp : SubSSet.inclLe (SubSSet.le_of_filtration (InnerHornFiltration.step hSM hMT)) =
        (SubSSet.inclLe (SubSSet.le_of_singleStep hMT)).comp
          (SubSSet.inclLe (SubSSet.le_of_filtration hSM)) := rfl
    rw [hcomp]
    exact hasLLP_comp (ih E X p hp) (hasLLP_singleStep hMT hp)

/-- Any finite inner-horn filtration from `X` to `top Y` makes `X.incl` inner anodyne. -/
private theorem isInnerAnodyne_of_filtrationTop {Y : SSet} {X : SubSSet Y}
    (h : InnerHornFiltration X (SubSSet.top Y)) : IsInnerAnodyne X.incl := by
  intro E Z p hp f g hfg
  let toTop : SSetHom Y (SubSSet.top Y).toSSet :=
    { toFun := fun y => ⟨y, trivial⟩
      naturality := fun _ _ => rfl }
  have h1 := isInnerAnodyne_of_filtrationLe h E Z p hp f (g.comp (SubSSet.top Y).incl) hfg
  obtain ⟨h', h'X, h'p⟩ := h1
  refine ⟨h'.comp toTop, ?_, ?_⟩
  · apply SSetHom.ext
    intro m x
    exact congrArg (fun φ : SSetHom X.toSSet E => φ.toFun x) h'X
  · apply SSetHom.ext
    intro m y
    exact congrArg (fun φ : SSetHom (SubSSet.top Y).toSSet Z => φ.toFun ⟨y, trivial⟩) h'p

private theorem filtration_trans {Y : SSet} {A B C : SubSSet Y}
    (h1 : InnerHornFiltration A B) (h2 : InnerHornFiltration B C) :
    InnerHornFiltration A C := by
  induction h2 with
  | refl => exact h1
  | step _ hstep ih => exact InnerHornFiltration.step ih hstep

private theorem SubSSet.ext {Y : SSet} {S T : SubSSet Y}
    (h : ∀ {n : Nat} (x : Y.obj n), S.mem x ↔ T.mem x) : S = T := by
  cases S with
  | mk m1 c1 =>
    cases T with
    | mk m2 c2 =>
      have hm : @m1 = @m2 := by
        funext n x
        exact propext (h x)
      cases hm
      rfl

end CoreHelpers

/-! ### Section 1: Finite Sublist / Chain Combinatorics for Inner-Horn Filtrations -/

section ChainCombinatorics

/-- All sublists of a list `l` (preserving order). -/
private def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l =>
    let rest := allSublists l
    rest ++ rest.map (a :: ·)

private theorem mem_allSublists_of_sublist {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ → l₁ ∈ allSublists l₂
  | _, _, List.Sublist.slnil => List.Mem.head _
  | _, _, List.Sublist.cons _ h =>
    List.mem_append_left _ (mem_allSublists_of_sublist h)
  | _, _, List.Sublist.cons_cons a h =>
    List.mem_append_right _ (List.mem_map_of_mem (f := (a :: ·)) (mem_allSublists_of_sublist h))

/-- Deduplicate consecutive equal elements in a list. -/
private def dedupAdj {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then dedupAdj (b :: l) else a :: dedupAdj (b :: l)

private theorem dedupAdj_ne_nil {α : Type} [DecidableEq α] {l : List α} (hl : l ≠ []) :
    dedupAdj l ≠ [] := by
  match l with
  | [] => exact (hl rfl).elim
  | [_] => simp [dedupAdj]
  | a :: b :: t =>
    simp only [dedupAdj]
    split
    · exact dedupAdj_ne_nil (List.cons_ne_nil _ _)
    · exact List.cons_ne_nil _ _

private theorem mem_dedupAdj {α : Type} [DecidableEq α] {l : List α} {x : α} :
    x ∈ dedupAdj l ↔ x ∈ l := by
  match l with
  | [] => simp [dedupAdj]
  | [a] => simp [dedupAdj]
  | a :: b :: t =>
    simp only [dedupAdj]
    split
    · next h =>
      rw [mem_dedupAdj, h]
      simp [List.mem_cons]
    · simp only [List.mem_cons, mem_dedupAdj]

private theorem dedupAdj_sublist {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedupAdj l).Sublist l
  | [] => List.Sublist.slnil
  | [_] => List.Sublist.refl _
  | a :: b :: t => by
    simp only [dedupAdj]
    split
    · exact List.Sublist.cons a (dedupAdj_sublist (b :: t))
    · exact List.Sublist.cons_cons a (dedupAdj_sublist (b :: t))

/-- Strictly increasing predicate on a list with respect to a strict relation `lt`. -/
private def IsStrictChain {α : Type} (lt : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => lt a b ∧ IsStrictChain lt (b :: t)

private theorem isStrictChain_tail {α : Type} {lt : α → α → Prop} {a : α} {t : List α}
    (h : IsStrictChain lt (a :: t)) : IsStrictChain lt t := by
  cases t with
  | nil => trivial
  | cons b t' => exact h.2

private theorem isStrictChain_of_trans_head {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z) :
    ∀ {a : α} {t : List α}, IsStrictChain lt (a :: t) → ∀ x ∈ t, lt a x
  | _, [], _, _, hx => nomatch hx
  | _, b :: t, ⟨hab, hbt⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hab
    · exact htrans hab (isStrictChain_of_trans_head htrans hbt x hxt)

private theorem isStrictChain_sublist {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z) :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ → IsStrictChain lt l₂ → IsStrictChain lt l₁
  | _, _, List.Sublist.slnil, _ => trivial
  | _, _, List.Sublist.cons _ h, h2 => isStrictChain_sublist htrans h (isStrictChain_tail h2)
  | _, _, List.Sublist.cons_cons a h, h2 => by
    cases h with
    | slnil => trivial
    | cons c h' =>
      rename_i l₁' l₂'
      cases l₁' with
      | nil => trivial
      | cons b t' =>
        have htail := isStrictChain_sublist htrans (List.Sublist.cons c h') (isStrictChain_tail h2)
        have hb : b ∈ c :: l₂' := (List.Sublist.cons c h').subset (List.Mem.head _)
        exact ⟨isStrictChain_of_trans_head htrans h2 b hb, htail⟩
    | cons_cons b h' =>
      exact ⟨h2.1, isStrictChain_sublist htrans (List.Sublist.cons_cons b h') (isStrictChain_tail h2)⟩

private theorem isStrictChain_nodup {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (hirr : ∀ x, ¬ lt x x) :
    ∀ {l : List α}, IsStrictChain lt l → l.Nodup
  | [], _ => List.nodup_nil
  | a :: _, h =>
    List.nodup_cons.mpr
      ⟨fun ha => hirr a (isStrictChain_of_trans_head htrans h a ha),
       isStrictChain_nodup htrans hirr (isStrictChain_tail h)⟩

private theorem isStrictChain_eq_of_subset {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (hirr : ∀ x, ¬ lt x x) :
    ∀ {l₁ l₂ : List α}, IsStrictChain lt l₁ → IsStrictChain lt l₂ →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => nomatch (h b).mpr (List.Mem.head _)
  | a :: _, [], _, _, h => nomatch (h a).mp (List.Mem.head _)
  | a :: t₁, b :: t₂, h1, h2, hiff => by
    have ha : a = b := by
      have ha2 : a ∈ b :: t₂ := (hiff a).mp (List.Mem.head _)
      have hb1 : b ∈ a :: t₁ := (hiff b).mpr (List.Mem.head _)
      cases ha2 with
      | head => rfl
      | tail _ hat2 =>
        cases hb1 with
        | head => rfl
        | tail _ hbt1 =>
          have hba : lt b a := isStrictChain_of_trans_head htrans h2 a hat2
          have hab : lt a b := isStrictChain_of_trans_head htrans h1 b hbt1
          exact (hirr a (htrans hab hba)).elim
    subst ha
    congr 1
    apply isStrictChain_eq_of_subset htrans hirr (isStrictChain_tail h1) (isStrictChain_tail h2)
    intro x
    have hnd1 := (List.nodup_cons.mp (isStrictChain_nodup htrans hirr h1)).1
    have hnd2 := (List.nodup_cons.mp (isStrictChain_nodup htrans hirr h2)).1
    constructor
    · intro hx
      have hmem := (hiff x).mp (List.Mem.tail a hx)
      cases hmem with
      | head => exact (hnd1 hx).elim
      | tail _ h' => exact h'
    · intro hx
      have hmem := (hiff x).mpr (List.Mem.tail a hx)
      cases hmem with
      | head => exact (hnd2 hx).elim
      | tail _ h' => exact h'

private theorem isStrictChain_sublist_of_subset {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (hirr : ∀ x, ¬ lt x x) :
    ∀ {l₁ l₂ : List α}, IsStrictChain lt l₁ → IsStrictChain lt l₂ →
      (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.Sublist l₂
  | [], _, _, _, _ => List.nil_sublist _
  | a :: _, [], _, _, hsub => nomatch hsub a (List.Mem.head _)
  | a :: t₁, b :: t₂, h1, h2, hsub => by
    have ha : a ∈ b :: t₂ := hsub a (List.Mem.head _)
    cases ha with
    | head =>
      apply List.Sublist.cons_cons
      apply isStrictChain_sublist_of_subset htrans hirr (isStrictChain_tail h1) (isStrictChain_tail h2)
      intro x hx
      have hx2 := hsub x (List.Mem.tail a hx)
      cases hx2 with
      | head =>
        exact (hirr a (isStrictChain_of_trans_head htrans h1 a hx)).elim
      | tail _ h' => exact h'
    | tail _ hat2 =>
      apply List.Sublist.cons
      apply isStrictChain_sublist_of_subset htrans hirr h1 (isStrictChain_tail h2)
      intro x hx
      rcases List.mem_cons.mp (hsub x hx) with hxb | h'
      · subst hxb
        rcases List.mem_cons.mp hx with hba_eq | hbt1
        · subst hba_eq
          exact (hirr x (isStrictChain_of_trans_head htrans h2 x hat2)).elim
        · have hab : lt a x := isStrictChain_of_trans_head htrans h1 x hbt1
          have hba : lt x a := isStrictChain_of_trans_head htrans h2 a hat2
          exact (hirr a (htrans hab hba)).elim
      · exact h'

private theorem isStrictChain_get_lt {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z) :
    ∀ {l : List α}, IsStrictChain lt l → ∀ {i j : Fin l.length},
      i.val < j.val → lt (l.get i) (l.get j)
  | [], _, i, _, _ => i.elim0
  | [_], _, i, j, _ => by
    exfalso; have hi := i.isLt; have hj := j.isLt; simp only [List.length_singleton] at hi hj; omega
  | a :: b :: t, ⟨hab, hbt⟩, i, j, hij => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        simp only [List.get_eq_getElem]
        exact isStrictChain_of_trans_head htrans (a := a) (t := b :: t) ⟨hab, hbt⟩ _ (List.getElem_mem _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        simp only [List.get_eq_getElem]
        exact isStrictChain_get_lt htrans hbt (i := i') (j := j') (by simpa using hij)

/-- Non-empty strict chain `l` induces a canonical map `Fin l.length → α`. -/
private theorem isStrictChain_get_inj {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (hirr : ∀ x, ¬ lt x x)
    {l : List α} (hl : IsStrictChain lt l) {i j : Fin l.length}
    (heq : l.get i = l.get j) : i = j := by
  apply Fin.ext
  by_cases hlt : i.val < j.val
  · have := isStrictChain_get_lt htrans hl hlt
    rw [heq] at this
    exact (hirr _ this).elim
  · by_cases hgt : j.val < i.val
    · have := isStrictChain_get_lt htrans hl hgt
      rw [heq] at this
      exact (hirr _ this).elim
    · omega

/-- Insert an element `p` into a strict chain `l` at its unique sorted position (assuming `p` is
comparable to all elements of `l` and not already in `l`). -/
private def insertChain {α : Type} (lt : α → α → Prop) [DecidableRel lt] (p : α) :
    List α → List α
  | [] => [p]
  | a :: t => if lt p a then p :: a :: t else a :: insertChain lt p t

private theorem mem_insertChain {α : Type} {lt : α → α → Prop} [DecidableRel lt]
    (p : α) : ∀ (l : List α) (x : α), x ∈ insertChain lt p l ↔ x = p ∨ x ∈ l
  | [], x => by simp [insertChain]
  | a :: t, x => by
    simp only [insertChain]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, mem_insertChain p t x]
      exact ⟨fun h => by rcases h with rfl | rfl | h' <;> simp [*],
             fun h => by rcases h with rfl | rfl | h' <;> simp [*]⟩

private theorem length_insertChain {α : Type} {lt : α → α → Prop} [DecidableRel lt]
    (p : α) : ∀ (l : List α), (insertChain lt p l).length = l.length + 1
  | [] => rfl
  | a :: t => by
    simp only [insertChain]
    split
    · rfl
    · simp [length_insertChain p t]

private theorem isStrictChain_insertChain {α : Type} {lt : α → α → Prop} [DecidableRel lt]
    (p : α) :
    ∀ {l : List α}, IsStrictChain lt l →
      (∀ x ∈ l, lt x p ∨ lt p x) →
      IsStrictChain lt (insertChain lt p l)
  | [], _, _ => trivial
  | a :: t, hl, hcomp => by
    simp only [insertChain]
    split
    · next hpa => exact ⟨hpa, hl⟩
    · next hnpa =>
      have hap : lt a p := (hcomp a (List.Mem.head _)).resolve_right hnpa
      cases t with
      | nil => exact ⟨hap, trivial⟩
      | cons b t' =>
        simp only [insertChain]
        split
        · next hpb => exact ⟨hap, hpb, hl.2⟩
        · next hnpb =>
          have hrec := isStrictChain_insertChain p (l := b :: t') hl.2 (fun x hx => hcomp x (List.Mem.tail a hx))
          simp only [insertChain, if_neg hnpb] at hrec
          exact ⟨hl.1, hrec⟩

/-- Remove an element `v` from a list (first occurrence). -/
private def eraseOne {α : Type} [DecidableEq α] (v : α) : List α → List α
  | [] => []
  | a :: t => if a = v then t else a :: eraseOne v t

private theorem eraseOne_sublist {α : Type} [DecidableEq α] (v : α) :
    ∀ (l : List α), (eraseOne v l).Sublist l
  | [] => List.Sublist.slnil
  | a :: t => by
    simp only [eraseOne]
    split
    · exact List.Sublist.cons a (List.Sublist.refl t)
    · exact List.Sublist.cons_cons a (eraseOne_sublist v t)

private theorem mem_eraseOne_of_nodup {α : Type} [DecidableEq α] {v : α} :
    ∀ {l : List α}, l.Nodup → ∀ {x : α}, x ∈ eraseOne v l ↔ x ∈ l ∧ x ≠ v
  | [], _, x => by simp [eraseOne]
  | a :: t, hnd, x => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    simp only [eraseOne]
    split
    · next hav =>
      subst hav
      constructor
      · intro hx; exact ⟨List.Mem.tail a hx, fun h => ha (h ▸ hx)⟩
      · rintro ⟨hx, hne⟩
        cases hx with
        | head => exact (hne rfl).elim
        | tail _ h' => exact h'
    · next hne =>
      simp only [List.mem_cons, mem_eraseOne_of_nodup ht]
      constructor
      · rintro (rfl | ⟨hxt, hxv⟩)
        · exact ⟨Or.inl rfl, hne⟩
        · exact ⟨Or.inr hxt, hxv⟩
      · rintro ⟨rfl | hxt, hxv⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxt, hxv⟩

private theorem length_eraseOne_of_mem {α : Type} [DecidableEq α] {v : α} :
    ∀ {l : List α}, v ∈ l → (eraseOne v l).length + 1 = l.length
  | [], hv => nomatch hv
  | a :: t, hv => by
    simp only [eraseOne]
    split
    · rfl
    · next hne =>
      cases hv with
      | head => exact (hne rfl).elim
      | tail _ hvt =>
        simp only [List.length_cons]
        have := length_eraseOne_of_mem hvt
        omega

end ChainCombinatorics

/-! ### Section 2: Joyal's Pushout-Product Theorem `(Λ^m_k ↪ Δ^m) □ (∂Δ^n ↪ Δ^n)` -/

section PushoutProduct

/-- Strict product order on `Fin (m + 1) × Fin (n + 1)`. -/
private def prodLt {m n : Nat} (p q : Fin (m + 1) × Fin (n + 1)) : Prop :=
  p.1.val ≤ q.1.val ∧ p.2.val ≤ q.2.val ∧ p ≠ q

private instance instDecidableProdLt {m n : Nat} : DecidableRel (@prodLt m n) :=
  fun p q =>
    if h1 : p.1.val ≤ q.1.val then
      if h2 : p.2.val ≤ q.2.val then
        if h3 : p ≠ q then isTrue ⟨h1, h2, h3⟩
        else isFalse (fun h => h3 h.2.2)
      else isFalse (fun h => h2 h.2.1)
    else isFalse (fun h => h1 h.1)

private theorem prodLt_trans {m n : Nat} ⦃p q r : Fin (m + 1) × Fin (n + 1)⦄
    (hpq : prodLt p q) (hqr : prodLt q r) : prodLt p r := by
  refine ⟨Nat.le_trans hpq.1 hqr.1, Nat.le_trans hpq.2.1 hqr.2.1, fun heq => ?_⟩
  subst heq
  apply hpq.2.2
  exact Prod.ext (Fin.ext (Nat.le_antisymm hpq.1 hqr.1)) (Fin.ext (Nat.le_antisymm hpq.2.1 hqr.2.1))

private theorem prodLt_irrefl {m n : Nat} (p : Fin (m + 1) × Fin (n + 1)) : ¬ prodLt p p :=
  fun h => h.2.2 rfl

/-- All pairs in `Fin (m + 1) × Fin (n + 1)` in lexicographic order. -/
private def allGridPairs (m n : Nat) : List (Fin (m + 1) × Fin (n + 1)) :=
  (List.finRange (m + 1)).flatMap fun a =>
    (List.finRange (n + 1)).map fun b => (a, b)

private def lexLt {m n : Nat} (p q : Fin (m + 1) × Fin (n + 1)) : Prop :=
  p.1.val < q.1.val ∨ (p.1.val = q.1.val ∧ p.2.val < q.2.val)

private theorem lexLt_trans {m n : Nat} ⦃p q r : Fin (m + 1) × Fin (n + 1)⦄
    (h1 : lexLt p q) (h2 : lexLt q r) : lexLt p r := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.lt_trans h1 h2⟩

private theorem lexLt_irrefl {m n : Nat} (p : Fin (m + 1) × Fin (n + 1)) : ¬ lexLt p p := by
  rintro (h | ⟨_, h⟩) <;> exact Nat.lt_irrefl _ h

private theorem lexLt_of_prodLt {m n : Nat} {p q : Fin (m + 1) × Fin (n + 1)}
    (h : prodLt p q) : lexLt p q := by
  by_cases h1 : p.1.val < q.1.val
  · exact Or.inl h1
  · have he1 : p.1.val = q.1.val := Nat.le_antisymm h.1 (Nat.le_of_not_lt h1)
    by_cases h2 : p.2.val < q.2.val
    · exact Or.inr ⟨he1, h2⟩
    · have he2 : p.2.val = q.2.val := Nat.le_antisymm h.2.1 (Nat.le_of_not_lt h2)
      exact (h.2.2 (Prod.ext (Fin.ext he1) (Fin.ext he2))).elim

private theorem mem_allGridPairs {m n : Nat} (p : Fin (m + 1) × Fin (n + 1)) :
    p ∈ allGridPairs m n := by
  simp only [allGridPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨p.1, p.2, rfl⟩

private theorem isStrictChain_finRange (k : Nat) :
    IsStrictChain (fun a b : Fin k => a.val < b.val) (List.finRange k) := by
  suffices ∀ (i : Nat) (hi : i ≤ k),
      IsStrictChain (fun a b : Fin k => a.val < b.val)
        ((List.finRange k).drop (k - i)) by
    simpa using this k (Nat.le_refl k)
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.sub_zero, List.drop_of_length_le (by simp)]
    trivial
  | succ i ih =>
    intro hi
    have hlt : k - (i + 1) < (List.finRange k).length := by simp; omega
    have hdrop : (List.finRange k).drop (k - (i + 1)) =
        (List.finRange k)[k - (i + 1)] :: (List.finRange k).drop (k - i) := by
      rw [List.drop_eq_getElem_cons hlt]
      congr 2; omega
    rw [hdrop]
    have htail := ih (by omega)
    cases hcase : (List.finRange k).drop (k - i) with
    | nil => trivial
    | cons b t =>
      rw [hcase] at htail
      refine ⟨?_, htail⟩
      have hki : k - i < (List.finRange k).length := by
        apply Classical.byContradiction; intro hge
        have : (List.finRange k).drop (k - i) = [] := List.drop_of_length_le (by omega)
        rw [this] at hcase
        cases hcase
      have hb : b = (List.finRange k)[k - i] := by
        have := List.drop_eq_getElem_cons hki
        rw [hcase] at this
        exact (List.cons.inj this).1
      rw [hb]
      simp only [List.getElem_finRange, Fin.val_cast]
      omega

private theorem isStrictChain_allGridPairs (m n : Nat) :
    IsStrictChain (@lexLt m n) (allGridPairs m n) := by
  suffices ∀ (la : List (Fin (m + 1))),
      IsStrictChain (fun a₁ a₂ : Fin (m + 1) => a₁.val < a₂.val) la →
      IsStrictChain (@lexLt m n)
        (la.flatMap fun a => (List.finRange (n + 1)).map fun b => (a, b)) from
    this (List.finRange (m + 1)) (isStrictChain_finRange (m + 1))
  intro la hla
  induction la with
  | nil => trivial
  | cons a la' ih =>
    simp only [List.flatMap_cons]
    have hrow : IsStrictChain (@lexLt m n) ((List.finRange (n + 1)).map fun b => (a, b)) := by
      have hfin := isStrictChain_finRange (n + 1)
      generalize List.finRange (n + 1) = lb at hfin
      induction lb with
      | nil => trivial
      | cons b lb' ihb =>
        cases lb' with
        | nil => trivial
        | cons c lb'' => exact ⟨Or.inr ⟨rfl, hfin.1⟩, ihb hfin.2⟩
    have hrest := ih (isStrictChain_tail hla)
    -- Append two strict chains where every element of the first is lex-less than every element of the second
    have happ : ∀ {L₁ L₂ : List (Fin (m + 1) × Fin (n + 1))},
        IsStrictChain (@lexLt m n) L₁ → IsStrictChain (@lexLt m n) L₂ →
        (∀ p ∈ L₁, ∀ q ∈ L₂, lexLt p q) → IsStrictChain (@lexLt m n) (L₁ ++ L₂) := by
      intro L₁ L₂ h1 h2 hlt
      induction L₁ with
      | nil => exact h2
      | cons x xs ihx =>
        cases xs with
        | nil =>
          cases L₂ with
          | nil => trivial
          | cons y ys => exact ⟨hlt x (List.Mem.head _) y (List.Mem.head _), h2⟩
        | cons x' xs' =>
          exact ⟨h1.1, ihx h1.2 (fun p hp q hq => hlt p (List.Mem.tail x hp) q hq)⟩
    apply happ hrow hrest
    intro p hp q hq
    simp only [List.mem_map, List.mem_flatMap] at hp hq
    rcases hp with ⟨b, _, rfl⟩
    rcases hq with ⟨a', ha', b', _, rfl⟩
    exact Or.inl (isStrictChain_of_trans_head (lt := fun x y : Fin _ => x.val < y.val) (fun ⦃_ _ _⦄ h1 h2 => Nat.lt_trans h1 h2) hla a' ha')

private theorem chain_mem_allSublists {m n : Nat} {A : List (Fin (m + 1) × Fin (n + 1))}
    (hA : IsStrictChain (@prodLt m n) A) : A ∈ allSublists (allGridPairs m n) := by
  have hlex : IsStrictChain (@lexLt m n) A := by
    induction A with
    | nil => trivial
    | cons p t ih =>
      cases t with
      | nil => trivial
      | cons q t' => exact ⟨lexLt_of_prodLt hA.1, ih hA.2⟩
  exact mem_allSublists_of_sublist
    (isStrictChain_sublist_of_subset lexLt_trans lexLt_irrefl hlex
      (isStrictChain_allGridPairs m n) (fun x _ => mem_allGridPairs x))

/-- The pushout-product sub-simplicial set
`(Λ^m_k × Δ^n) ∪ (Δ^m × ∂Δ^n) ⊆ Δ^m × Δ^n`. -/
private def pushoutProdSub (m : Nat) (k : Fin (m + 1)) (n : Nat) :
    SubSSet (prodSSet (stdSimplex m) (stdSimplex n)) where
  mem := fun p =>
    (horn m k).mem p.1 ∨ ∃ j : Fin (n + 1), ∀ i, p.2.toFun i ≠ j
  closed := fun {_ _} γ {_} hp => by
    rcases hp with h1 | ⟨j, hj⟩
    · exact Or.inl ((horn m k).closed γ h1)
    · exact Or.inr ⟨j, fun i => hj (γ.toFun i)⟩

/-- Convert a non-empty strict chain `A` in `Fin (m + 1) × Fin (n + 1)` to a simplex
of `Δ^m × Δ^n` of dimension `A.length - 1`. -/
private def chainToGridSimplex {m n : Nat} (A : List (Fin (m + 1) × Fin (n + 1)))
    (hA : IsStrictChain (@prodLt m n) A) (hne : A ≠ []) :
    (prodSSet (stdSimplex m) (stdSimplex n)).obj (A.length - 1) :=
  have hlen : A.length - 1 + 1 = A.length := by
    cases A with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  ({ toFun := fun i => (A.get ⟨i.val, by omega⟩).1
     monotone := fun {i j} hij => by
       by_cases hlt : i.val < j.val
       · exact (isStrictChain_get_lt prodLt_trans hA hlt).1
       · have heq : i.val = j.val := Nat.le_antisymm hij (Nat.le_of_not_lt hlt)
         simp [heq] },
   { toFun := fun i => (A.get ⟨i.val, by omega⟩).2
     monotone := fun {i j} hij => by
       by_cases hlt : i.val < j.val
       · exact (isStrictChain_get_lt prodLt_trans hA hlt).2.1
       · have heq : i.val = j.val := Nat.le_antisymm hij (Nat.le_of_not_lt hlt)
         simp [heq] })

/-- Non-degenerate core of a `q`-simplex `(α, β)` of `Δ^m × Δ^n`. -/
private def gridCore {m n q : Nat} (x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q) :
    List (Fin (m + 1) × Fin (n + 1)) :=
  dedupAdj ((List.finRange (q + 1)).map fun i => (x.1.toFun i, x.2.toFun i))

private theorem gridCore_ne_nil {m n q : Nat}
    (x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q) : gridCore x ≠ [] :=
  dedupAdj_ne_nil (by intro h; have := congrArg List.length h; simp at this)

private theorem mem_gridCore {m n q : Nat}
    (x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q) (p : Fin (m + 1) × Fin (n + 1)) :
    p ∈ gridCore x ↔ ∃ i : Fin (q + 1), (x.1.toFun i, x.2.toFun i) = p := by
  simp only [gridCore, mem_dedupAdj, List.mem_map, List.mem_finRange, true_and]

private theorem isStrictChain_gridCore {m n q : Nat}
    (x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q) :
    IsStrictChain (@prodLt m n) (gridCore x) := by
  have hmono : ∀ (l : List (Fin (q + 1))),
      IsStrictChain (fun i j : Fin (q + 1) => i.val < j.val) l →
      IsStrictChain (@prodLt m n) (dedupAdj (l.map fun i => (x.1.toFun i, x.2.toFun i))) := by
    intro l hl
    induction l with
    | nil => trivial
    | cons i l' ih =>
      cases l' with
      | nil => trivial
      | cons j l'' =>
        simp only [List.map_cons, dedupAdj]
        split
        · exact ih hl.2
        · next hne =>
          have htail := ih hl.2
          have hij : i ≤ j := Nat.le_of_lt hl.1
          have hlt : prodLt (x.1.toFun i, x.2.toFun i) (x.1.toFun j, x.2.toFun j) :=
            ⟨x.1.monotone hij, x.2.monotone hij, hne⟩
          cases hcase : dedupAdj ((x.1.toFun j, x.2.toFun j) :: l''.map fun r => (x.1.toFun r, x.2.toFun r)) with
          | nil => exact (dedupAdj_ne_nil (List.cons_ne_nil _ _) hcase).elim
          | cons u us =>
            simp only [List.map_cons] at htail
            rw [hcase] at htail
            refine ⟨?_, htail⟩
            -- `u` is in `(x j) :: l''`, so either `u = x j` or `x j < u`
            have hu_mem : u ∈ (x.1.toFun j, x.2.toFun j) :: l''.map fun r => (x.1.toFun r, x.2.toFun r) :=
              (dedupAdj_sublist _).subset (hcase ▸ List.Mem.head _)
            rcases List.mem_cons.mp hu_mem with rfl | hu'
            · exact hlt
            · simp only [List.mem_map] at hu'
              rcases hu' with ⟨r, hr, rfl⟩
              have hjr : j.val < r.val :=
                isStrictChain_of_trans_head (lt := fun x y : Fin _ => x.val < y.val) (fun ⦃_ _ _⦄ h1 h2 => Nat.lt_trans h1 h2) hl.2 r hr
              by_cases hxr : (x.1.toFun j, x.2.toFun j) = (x.1.toFun r, x.2.toFun r)
              · rw [← hxr]; exact hlt
              · exact prodLt_trans hlt ⟨x.1.monotone (Nat.le_of_lt hjr), x.2.monotone (Nat.le_of_lt hjr), hxr⟩
  -- Cleanly handle `x j = x r` without contradiction:
  exact hmono (List.finRange (q + 1)) (isStrictChain_finRange (q + 1))

private theorem gridCore_factor_iff {m n q : Nat}
    {x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q}
    {B : List (Fin (m + 1) × Fin (n + 1))} (hB : IsStrictChain (@prodLt m n) B) (hne : B ≠ []) :
    (∃ α : MonoMap q (B.length - 1),
      x = (prodSSet (stdSimplex m) (stdSimplex n)).map α (chainToGridSimplex B hB hne)) ↔
    (∀ p, p ∈ gridCore x → p ∈ B) := by
  have hlen : B.length - 1 + 1 = B.length := by
    cases B with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  constructor
  · rintro ⟨α, rfl⟩ p hp
    rw [mem_gridCore] at hp
    rcases hp with ⟨i, rfl⟩
    exact List.get_mem B ⟨(α.toFun i).val, by omega⟩
  · intro hsub
    have hex : ∀ i : Fin (q + 1), ∃ idx : Fin (B.length - 1 + 1),
        B.get ⟨idx.val, by omega⟩ = (x.1.toFun i, x.2.toFun i) := by
      intro i
      have hmem : (x.1.toFun i, x.2.toFun i) ∈ B :=
        hsub _ ((mem_gridCore x _).mpr ⟨i, rfl⟩)
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
      exact ⟨⟨idx.val, by omega⟩, hidx⟩
    let αFun : Fin (q + 1) → Fin (B.length - 1 + 1) := fun i => Classical.choose (hex i)
    have hαSpec : ∀ i, B.get ⟨(αFun i).val, by omega⟩ = (x.1.toFun i, x.2.toFun i) :=
      fun i => Classical.choose_spec (hex i)
    have hαMono : ∀ {i j : Fin (q + 1)}, i ≤ j → αFun i ≤ αFun j := by
      intro i j hij
      apply Classical.byContradiction; intro hgt
      have hlt : (αFun j).val < (αFun i).val := Nat.lt_of_not_le hgt
      have hplt := isStrictChain_get_lt prodLt_trans hB (i := ⟨(αFun j).val, by omega⟩)
        (j := ⟨(αFun i).val, by omega⟩) hlt
      rw [hαSpec j, hαSpec i] at hplt
      apply hplt.2.2
      exact Prod.ext
        (Fin.ext (Nat.le_antisymm hplt.1 (x.1.monotone hij)))
        (Fin.ext (Nat.le_antisymm hplt.2.1 (x.2.monotone hij)))
    refine ⟨⟨αFun, hαMono⟩, Prod.ext ?_ ?_⟩
    · apply MonoMap.ext; intro i
      exact (congrArg Prod.fst (hαSpec i)).symm
    · apply MonoMap.ext; intro i
      exact (congrArg Prod.snd (hαSpec i)).symm

private theorem chainToGridSimplex_map_inj {m n q : Nat}
    {B : List (Fin (m + 1) × Fin (n + 1))} (hB : IsStrictChain (@prodLt m n) B) (hne : B ≠ [])
    {α β : MonoMap q (B.length - 1)}
    (heq : (prodSSet (stdSimplex m) (stdSimplex n)).map α (chainToGridSimplex B hB hne) =
           (prodSSet (stdSimplex m) (stdSimplex n)).map β (chainToGridSimplex B hB hne)) :
    α = β := by
  have hlen : B.length - 1 + 1 = B.length := by
    cases B with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  apply MonoMap.ext
  intro i
  have h1 : (B.get ⟨(α.toFun i).val, by omega⟩).1 = (B.get ⟨(β.toFun i).val, by omega⟩).1 :=
    congrArg (fun p => p.1.toFun i) heq
  have h2 : (B.get ⟨(α.toFun i).val, by omega⟩).2 = (B.get ⟨(β.toFun i).val, by omega⟩).2 :=
    congrArg (fun p => p.2.toFun i) heq
  have hpair : B.get ⟨(α.toFun i).val, by omega⟩ = B.get ⟨(β.toFun i).val, by omega⟩ :=
    Prod.ext h1 h2
  have hfin := isStrictChain_get_inj prodLt_trans prodLt_irrefl hB hpair
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

/-- A chain `A` is outside `pushoutProdSub m k n` iff `pr₁(A)` covers `[m] \ {k}` and `pr₂(A)` covers `[n]`. -/
private def ChainOutsideU (m : Nat) (k : Fin (m + 1)) (n : Nat)
    (A : List (Fin (m + 1) × Fin (n + 1))) : Prop :=
  (∀ a : Fin (m + 1), a ≠ k → ∃ p ∈ A, p.1 = a) ∧
  (∀ b : Fin (n + 1), ∃ p ∈ A, p.2 = b)

private instance instDecidableChainOutsideU (m : Nat) (k : Fin (m + 1)) (n : Nat)
    (A : List (Fin (m + 1) × Fin (n + 1))) : Decidable (ChainOutsideU m k n A) := by
  unfold ChainOutsideU
  infer_instance

private theorem not_mem_pushoutProdSub_iff {m n q : Nat} (k : Fin (m + 1))
    (x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q) :
    ¬ (pushoutProdSub m k n).mem x ↔ ChainOutsideU m k n (gridCore x) := by
  constructor
  · intro hnot
    constructor
    · intro a hak
      apply Classical.byContradiction; intro hall
      apply hnot
      left
      refine ⟨a, hak, fun i hi => hall ⟨(x.1.toFun i, x.2.toFun i), (mem_gridCore x _).mpr ⟨i, rfl⟩, hi⟩⟩
    · intro b
      apply Classical.byContradiction; intro hall
      apply hnot
      right
      refine ⟨b, fun i hi => hall ⟨(x.1.toFun i, x.2.toFun i), (mem_gridCore x _).mpr ⟨i, rfl⟩, hi⟩⟩
  · rintro ⟨h1, h2⟩ (⟨a, hak, hmiss⟩ | ⟨b, hmiss⟩)
    · rcases h1 a hak with ⟨p, hp, rfl⟩
      rcases (mem_gridCore x p).mp hp with ⟨i, rfl⟩
      exact hmiss i rfl
    · rcases h2 b with ⟨p, hp, rfl⟩
      rcases (mem_gridCore x p).mp hp with ⟨i, rfl⟩
      exact hmiss i rfl

/-- Largest second coordinate `j` among pairs `(k - 1, j) ∈ A`. -/
private def maxSecondAt {m n : Nat} (k : Fin (m + 1))
    (A : List (Fin (m + 1) × Fin (n + 1))) : Nat :=
  A.foldl (fun acc p => if p.1.val + 1 = k.val then max acc p.2.val else acc) 0

private theorem maxSecondAt_le_of_all {m n : Nat} (k : Fin (m + 1)) :
    ∀ (A : List (Fin (m + 1) × Fin (n + 1))) (acc b : Nat),
      acc ≤ b → (∀ p ∈ A, p.1.val + 1 = k.val → p.2.val ≤ b) →
      A.foldl (fun acc p => if p.1.val + 1 = k.val then max acc p.2.val else acc) acc ≤ b
  | [], _, _, hacc, _ => hacc
  | p :: t, acc, b, hacc, hall => by
    simp only [List.foldl_cons]
    apply maxSecondAt_le_of_all k t _ b
    · split
      · next hp => exact Nat.max_le.mpr ⟨hacc, hall p (List.Mem.head _) hp⟩
      · exact hacc
    · intro q hq; exact hall q (List.Mem.tail p hq)

private theorem le_maxSecondAt_foldl {m n : Nat} (k : Fin (m + 1)) :
    ∀ (A : List (Fin (m + 1) × Fin (n + 1))) (acc : Nat),
      acc ≤ A.foldl (fun acc p => if p.1.val + 1 = k.val then max acc p.2.val else acc) acc
  | [], acc => Nat.le_refl acc
  | p :: t, acc => by
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (le_maxSecondAt_foldl k t _)
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _

private theorem mem_le_maxSecondAt {m n : Nat} (k : Fin (m + 1)) :
    ∀ (A : List (Fin (m + 1) × Fin (n + 1))) (acc : Nat) (p : Fin (m + 1) × Fin (n + 1)),
      p ∈ A → p.1.val + 1 = k.val →
      p.2.val ≤ A.foldl (fun acc q => if q.1.val + 1 = k.val then max acc q.2.val else acc) acc
  | [], _, _, hp, _ => nomatch hp
  | q :: t, acc, p, hp, hpk => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hpt
    · rw [if_pos hpk]
      exact Nat.le_trans (Nat.le_max_right acc p.2.val) (le_maxSecondAt_foldl k t _)
    · exact mem_le_maxSecondAt k t _ p hpt hpk

private theorem maxSecondAt_mem_or_acc {m n : Nat} (k : Fin (m + 1)) :
    ∀ (A : List (Fin (m + 1) × Fin (n + 1))) (acc : Nat),
      (A.foldl (fun acc q => if q.1.val + 1 = k.val then max acc q.2.val else acc) acc = acc) ∨
      ∃ p ∈ A, p.1.val + 1 = k.val ∧
        p.2.val = A.foldl (fun acc q => if q.1.val + 1 = k.val then max acc q.2.val else acc) acc
  | [], acc => Or.inl rfl
  | q :: t, acc => by
    simp only [List.foldl_cons]
    rcases maxSecondAt_mem_or_acc k t (if q.1.val + 1 = k.val then max acc q.2.val else acc) with heq | ⟨p, hp, hpk, hpeq⟩
    · by_cases hqk : q.1.val + 1 = k.val
      · rw [if_pos hqk] at heq ⊢
        by_cases hle : q.2.val ≤ acc
        · left; rw [heq, Nat.max_eq_left hle]
        · right; refine ⟨q, List.Mem.head _, hqk, ?_⟩
          rw [heq, Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_le hle))]
      · rw [if_neg hqk] at heq ⊢
        exact Or.inl heq
    · exact Or.inr ⟨p, List.Mem.tail q hp, hpk, hpeq⟩

private theorem maxSecondAt_spec {m n : Nat} {k : Fin (m + 1)} {A : List (Fin (m + 1) × Fin (n + 1))}
    (hex : ∃ p ∈ A, p.1.val + 1 = k.val) :
    (∀ p ∈ A, p.1.val + 1 = k.val → p.2.val ≤ maxSecondAt k A) ∧
    (∃ p ∈ A, p.1.val + 1 = k.val ∧ p.2.val = maxSecondAt k A) := by
  refine ⟨fun p hp hpk => mem_le_maxSecondAt k A 0 p hp hpk, ?_⟩
  rcases maxSecondAt_mem_or_acc k A 0 with h0 | h1
  · rcases hex with ⟨p, hp, hpk⟩
    have hle := mem_le_maxSecondAt k A 0 p hp hpk
    rw [h0] at hle
    exact ⟨p, hp, hpk, by rw [maxSecondAt, h0]; omega⟩
  · exact h1

private theorem maxSecondAt_lt {m n : Nat} {k : Fin (m + 1)} {A : List (Fin (m + 1) × Fin (n + 1))}
    (hex : ∃ p ∈ A, p.1.val + 1 = k.val) : maxSecondAt k A < n + 1 := by
  rcases (maxSecondAt_spec hex).2 with ⟨p, _, _, hpeq⟩
  rw [← hpeq]; exact p.2.isLt

/-- The critical vertex `(k, j₀(A))` associated to a chain `A` (when `j₀(A) < n + 1`). -/
private def critVertex {m n : Nat} (k : Fin (m + 1)) (A : List (Fin (m + 1) × Fin (n + 1))) :
    Fin (m + 1) × Fin (n + 1) :=
  (k, ⟨min (maxSecondAt k A) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)

private theorem critVertex_snd {m n : Nat} {k : Fin (m + 1)} {A : List (Fin (m + 1) × Fin (n + 1))}
    (hex : ∃ p ∈ A, p.1.val + 1 = k.val) : (critVertex k A).2.val = maxSecondAt k A := by
  have hlt := maxSecondAt_lt hex
  simp only [critVertex]
  exact Nat.min_eq_left (Nat.le_of_lt_succ hlt)

private theorem critVertex_comparable {m n : Nat} {k : Fin (m + 1)}
    {A : List (Fin (m + 1) × Fin (n + 1))}
    (hA : IsStrictChain (@prodLt m n) A)
    (hex : ∃ p ∈ A, p.1.val + 1 = k.val)
    (hnot : critVertex k A ∉ A) :
    ∀ x ∈ A, prodLt x (critVertex k A) ∨ prodLt (critVertex k A) x := by
  rcases maxSecondAt_spec hex with ⟨hmax, p₀, hp₀, hp₀k, hp₀val⟩
  have hcsnd : (critVertex k A).2.val = maxSecondAt k A := critVertex_snd hex
  intro x hx
  have hxne : x ≠ critVertex k A := fun heq => hnot (heq ▸ hx)
  by_cases hxa : x.1.val < k.val
  · left
    refine ⟨Nat.le_of_lt hxa, ?_, hxne⟩
    rw [hcsnd]
    by_cases hxk : x.1.val + 1 = k.val
    · exact hmax x hx hxk
    · -- `x.1.val < k.val - 1 = p₀.1.val`, so `x < p₀` in chain `A`, hence `x.2 ≤ p₀.2 = maxSecondAt`
      have hxp : x.1.val < p₀.1.val := by omega
      -- Since `x, p₀ ∈ A` and `A` is a strict chain, `x < p₀` in `prodLt`
      have hrel : prodLt x p₀ := by
        obtain ⟨ix, rfl⟩ := List.mem_iff_get.mp hx
        obtain ⟨ip, rfl⟩ := List.mem_iff_get.mp hp₀
        by_cases hilt : ix.val < ip.val
        · exact isStrictChain_get_lt prodLt_trans hA hilt
        · by_cases higt : ip.val < ix.val
          · have hgt := (isStrictChain_get_lt prodLt_trans hA higt).1
            omega
          · have : ix = ip := Fin.ext (by omega)
            rw [this] at hxp; omega
      rw [← hp₀val]; exact hrel.2.1
  · right
    have hk_le : k.val ≤ x.1.val := Nat.le_of_not_lt hxa
    refine ⟨hk_le, ?_, fun heq => hxne heq.symm⟩
    rw [hcsnd, ← hp₀val]
    have hpx : p₀.1.val < x.1.val := by omega
    obtain ⟨ix, rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨ip, rfl⟩ := List.mem_iff_get.mp hp₀
    by_cases hlt : ip.val < ix.val
    · exact (isStrictChain_get_lt prodLt_trans hA hlt).2.1
    · by_cases hgt : ix.val < ip.val
      · have hgt' := (isStrictChain_get_lt prodLt_trans hA hgt).1
        omega
      · have : ip = ix := Fin.ext (by omega)
        rw [this] at hpx; omega

private theorem maxSecondAt_insert_critVertex {m n : Nat} {k : Fin (m + 1)}
    (A : List (Fin (m + 1) × Fin (n + 1))) (hex : ∃ p ∈ A, p.1.val + 1 = k.val) :
    maxSecondAt k (insertChain (@prodLt m n) (critVertex k A) A) = maxSecondAt k A := by
  have hne : (critVertex k A).1.val + 1 ≠ k.val := by simp [critVertex]
  have hex' : ∃ p ∈ insertChain (@prodLt m n) (critVertex k A) A, p.1.val + 1 = k.val := by
    rcases hex with ⟨p, hp, hpk⟩
    exact ⟨p, (mem_insertChain _ _ _).mpr (Or.inr hp), hpk⟩
  rcases maxSecondAt_spec hex with ⟨hmaxA, pA, hpA, hpAk, hpAval⟩
  rcases maxSecondAt_spec hex' with ⟨hmaxB, pB, hpB, hpBk, hpBval⟩
  apply Nat.le_antisymm
  · rw [← hpBval]
    rcases (mem_insertChain _ _ _).mp hpB with rfl | hpBA
    · exact (hne hpBk).elim
    · exact hmaxA pB hpBA hpBk
  · rw [← hpAval]
    exact hmaxB pA ((mem_insertChain _ _ _).mpr (Or.inr hpA)) hpAk

private theorem maxSecondAt_erase_critVertex {m n : Nat} {k : Fin (m + 1)}
    {B : List (Fin (m + 1) × Fin (n + 1))} (hnd : B.Nodup)
    (hex : ∃ p ∈ B, p.1.val + 1 = k.val) :
    maxSecondAt k (eraseOne (critVertex k B) B) = maxSecondAt k B := by
  have hne : (critVertex k B).1.val + 1 ≠ k.val := by simp [critVertex]
  have hex' : ∃ p ∈ eraseOne (critVertex k B) B, p.1.val + 1 = k.val := by
    rcases hex with ⟨p, hp, hpk⟩
    exact ⟨p, (mem_eraseOne_of_nodup hnd).mpr ⟨hp, fun h => hne (h ▸ hpk)⟩, hpk⟩
  rcases maxSecondAt_spec hex with ⟨hmaxB, pB, hpB, hpBk, hpBval⟩
  rcases maxSecondAt_spec hex' with ⟨hmaxA, pA, hpA, hpAk, hpAval⟩
  apply Nat.le_antisymm
  · rw [← hpAval]
    exact hmaxB pA ((mem_eraseOne_of_nodup hnd).mp hpA).1 hpAk
  · rw [← hpBval]
    exact hmaxA pB ((mem_eraseOne_of_nodup hnd).mpr ⟨hpB, fun h => hne (h ▸ hpBk)⟩) hpBk

/-- Rank of a bottom chain `A`: `(A.length, maxSecondAt k A)` encoded as a single `Nat`. -/
private def ppRank {m n : Nat} (k : Fin (m + 1)) (A : List (Fin (m + 1) × Fin (n + 1))) : Nat :=
  A.length * (n + 2) + maxSecondAt k A

/-- Predicate for a bottom chain `A` of the pushout-product pairing:
strictly increasing, outside `U`, and missing its critical vertex `(k, j₀(A))`. -/
private def IsPPBottom (m : Nat) (k : Fin (m + 1)) (n : Nat)
    (A : List (Fin (m + 1) × Fin (n + 1))) : Prop :=
  IsStrictChain (@prodLt m n) A ∧ ChainOutsideU m k n A ∧ critVertex k A ∉ A

/-- Explicit finite list of all bottom chains of `(Λ^m_k ↪ Δ^m) □ (∂Δ^n ↪ Δ^n)`, ordered by
non-decreasing `ppRank k A`. -/
private def decStrictGrid {m n : Nat} : List (Fin (m + 1) × Fin (n + 1)) → Bool
  | [] => true
  | [_] => true
  | p :: q :: t => decide (prodLt p q) && decStrictGrid (q :: t)

private def ppBottomsOrdered (m : Nat) (k : Fin (m + 1)) (n : Nat) :
    List (List (Fin (m + 1) × Fin (n + 1))) :=
  let allB := (allSublists (allGridPairs m n)).filter fun A =>
    decStrictGrid A && decide (ChainOutsideU m k n A) && decide (critVertex k A ∉ A)
  let maxR := (m + n + 3) * (n + 2)
  (List.range maxR).flatMap fun r => allB.filter fun A => decide (ppRank k A = r)

private theorem decStrict_eq_true {m n : Nat} :
    ∀ (A : List (Fin (m + 1) × Fin (n + 1))),
      decStrictGrid A = true ↔ IsStrictChain (@prodLt m n) A
  | [] => by simp [decStrictGrid, IsStrictChain]
  | [_] => by simp [decStrictGrid, IsStrictChain]
  | p :: q :: t => by
    have ih := decStrict_eq_true (q :: t)
    simp only [decStrictGrid, Bool.and_eq_true, decide_eq_true_eq, IsStrictChain]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

private theorem length_le_of_strictChain_grid {m n : Nat} :
    ∀ {A : List (Fin (m + 1) × Fin (n + 1))},
      IsStrictChain (@prodLt m n) A → A.length ≤ m + n + 1
  | [], _ => Nat.zero_le _
  | [p], _ => by simp
  | p :: q :: t, ⟨hpq, hqt⟩ => by
    suffices ∀ (L : List (Fin (m + 1) × Fin (n + 1))) (x : Fin (m + 1) × Fin (n + 1)),
        IsStrictChain (@prodLt m n) (x :: L) → x.1.val + x.2.val + L.length ≤ m + n by
      have := this (q :: t) p ⟨hpq, hqt⟩
      simp only [List.length_cons] at this ⊢
      omega
    intro L
    induction L with
    | nil =>
      intro x _
      simp only [List.length_nil, Nat.add_zero]
      have h1 := x.1.isLt; have h2 := x.2.isLt; omega
    | cons y L' ih =>
      intro x ⟨hxy, hyL⟩
      have hstep : x.1.val + x.2.val + 1 ≤ y.1.val + y.2.val := by
        have h1 := hxy.1; have h2 := hxy.2.1; have h3 := hxy.2.2
        apply Classical.byContradiction; intro hlt
        have he1 : x.1.val = y.1.val := by omega
        have he2 : x.2.val = y.2.val := by omega
        exact h3 (Prod.ext (Fin.ext he1) (Fin.ext he2))
      have := ih y hyL
      simp only [List.length_cons] at this ⊢
      omega

private theorem mem_ppBottomsOrdered_iff {m n : Nat} {k : Fin (m + 1)} (hk0 : 0 < k.val)
    (A : List (Fin (m + 1) × Fin (n + 1))) :
    A ∈ ppBottomsOrdered m k n ↔ IsPPBottom m k n A := by
  simp only [ppBottomsOrdered, List.mem_flatMap, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, decStrict_eq_true]
  constructor
  · rintro ⟨r, _, ⟨⟨_, ⟨hstrict, hout⟩, hnot⟩, _⟩⟩
    exact ⟨hstrict, hout, hnot⟩
  · rintro ⟨hstrict, hout, hnot⟩
    refine ⟨ppRank k A, ?_, ⟨⟨chain_mem_allSublists hstrict, ⟨hstrict, hout⟩, hnot⟩, rfl⟩⟩
    have hlen : A.length ≤ m + n + 1 := length_le_of_strictChain_grid hstrict
    have hex : ∃ p ∈ A, p.1.val + 1 = k.val := by
      rcases hout.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
      exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
    have hms : maxSecondAt k A < n + 1 := maxSecondAt_lt hex
    unfold ppRank
    have hmul : A.length * (n + 2) ≤ (m + n + 1) * (n + 2) := Nat.mul_le_mul_right _ hlen
    have hsum : (m + n + 1) * (n + 2) + (n + 1) < (m + n + 3) * (n + 2) := by
      have h1 : (m + n + 3) * (n + 2) = (m + n + 1) * (n + 2) + 2 * (n + 2) := by
        rw [show m + n + 3 = (m + n + 1) + 2 by omega, Nat.add_mul]
      omega
    omega

/-- The sub-simplicial set of `Δ^m × Δ^n` generated by `U` and a prefix `P` of bottom chains
(each adding its pair `(A, insert (k, j₀(A)) A)`). -/
private def ppStage (m : Nat) (k : Fin (m + 1)) (n : Nat)
    (P : List (List (Fin (m + 1) × Fin (n + 1)))) :
    SubSSet (prodSSet (stdSimplex m) (stdSimplex n)) where
  mem := fun x =>
    (pushoutProdSub m k n).mem x ∨
    ∃ A ∈ P, ∀ p, p ∈ gridCore x → p ∈ insertChain (@prodLt m n) (critVertex k A) A
  closed := fun {_ _} γ {x} hx => by
    rcases hx with hu | ⟨A, hAP, hsub⟩
    · exact Or.inl ((pushoutProdSub m k n).closed γ hu)
    · right
      refine ⟨A, hAP, fun p hp => hsub p ?_⟩
      rw [mem_gridCore] at hp ⊢
      rcases hp with ⟨i, rfl⟩
      exact ⟨γ.toFun i, rfl⟩

/-- Key step: appending a bottom chain `A` (whose strictly smaller-rank predecessors are already
in `P`, and `A ∉ P` with no larger-rank chains in `P`) is a single inner-horn attachment! -/
private theorem ppStage_singleStep {m n : Nat} {k : Fin (m + 1)}
    (hk0 : 0 < k.val) (hkm : k.val < m)
    {P : List (List (Fin (m + 1) × Fin (n + 1)))}
    {A : List (Fin (m + 1) × Fin (n + 1))}
    (hA : IsPPBottom m k n A)
    (hP_bottom : ∀ A' ∈ P, IsPPBottom m k n A')
    (hP_le : ∀ A' ∈ P, ppRank k A' ≤ ppRank k A)
    (hA_notP : A ∉ P)
    (hP_lt : ∀ A', IsPPBottom m k n A' → ppRank k A' < ppRank k A → A' ∈ P) :
    IsSingleInnerHornStep (ppStage m k n P) (ppStage m k n (A :: P)) := by
  rcases hA with ⟨hA_strict, hA_out, hA_notcrit⟩
  have hex_k1 : ∃ p ∈ A, p.1.val + 1 = k.val := by
    rcases hA_out.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
    exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
  have hcomp : ∀ x ∈ A, prodLt x (critVertex k A) ∨ prodLt (critVertex k A) x :=
    critVertex_comparable hA_strict hex_k1 hA_notcrit
  let B := insertChain (@prodLt m n) (critVertex k A) A
  have hB_strict : IsStrictChain (@prodLt m n) B := isStrictChain_insertChain _ hA_strict hcomp
  have hB_nd : B.Nodup := isStrictChain_nodup prodLt_trans prodLt_irrefl hB_strict
  have hB_ne : B ≠ [] := by
    intro hnil
    have hmem : critVertex k A ∈ B := (mem_insertChain (lt := @prodLt m n) (critVertex k A) A (critVertex k A)).mpr (Or.inl rfl)
    rw [hnil] at hmem; cases hmem
  have hB_len : B.length = A.length + 1 := length_insertChain _ A
  -- Find the index `idx_c` of `critVertex k A` in `B`
  have hc_mem : critVertex k A ∈ B := (mem_insertChain _ _ _).mpr (Or.inl rfl)
  obtain ⟨idx_c, hidx_c⟩ := List.mem_iff_get.mp hc_mem
  have hB_len_sub : B.length - 1 + 1 = B.length := by omega
  let kc : Fin (B.length - 1 + 1) := ⟨idx_c.val, by omega⟩
  -- Prove `0 < kc.val` and `kc.val < B.length - 1`
  have hkc0 : 0 < kc.val := by
    rcases maxSecondAt_spec hex_k1 with ⟨_, p₀, hp₀, hp₀k, hp₀val⟩
    have hp₀B : p₀ ∈ B := (mem_insertChain _ _ _).mpr (Or.inr hp₀)
    obtain ⟨ip₀, hip₀⟩ := List.mem_iff_get.mp hp₀B
    have hlt_p : prodLt p₀ (critVertex k A) := by
      refine ⟨by simp [critVertex]; omega, ?_, fun h => hA_notcrit (h ▸ hp₀)⟩
      rw [critVertex_snd hex_k1, ← hp₀val]; exact Nat.le_refl _
    apply Classical.byContradiction; intro hle
    dsimp only [kc] at hle
    have h0 : idx_c.val = 0 := by omega
    by_cases heq : ip₀.val = idx_c.val
    · have : p₀ = critVertex k A := by rw [← hip₀, ← hidx_c]; congr 1; exact Fin.ext heq
      exact hlt_p.2.2 this
    · have hgt : idx_c.val < ip₀.val := by omega
      have hbad := isStrictChain_get_lt prodLt_trans hB_strict hgt
      rw [hidx_c, hip₀] at hbad
      exact prodLt_irrefl _ (prodLt_trans hlt_p hbad)
  have hkc_lt : kc.val < B.length - 1 := by
    rcases hA_out.1 ⟨m, Nat.lt_succ_self m⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨pm, hpm, hpm1⟩
    have hpmB : pm ∈ B := (mem_insertChain _ _ _).mpr (Or.inr hpm)
    obtain ⟨ipm, hipm⟩ := List.mem_iff_get.mp hpmB
    have hlt_m : prodLt (critVertex k A) pm := by
      have hcm := hcomp pm hpm
      rcases hcm with hbad | hok
      · have hle1 : pm.1.val ≤ (critVertex k A).1.val := hbad.1
        simp only [critVertex] at hle1; rw [hpm1] at hle1; dsimp only at hle1; omega
      · exact hok
    apply Classical.byContradiction; intro hge
    dsimp only [kc] at hge
    have hidx_lt := idx_c.isLt
    have hlast : idx_c.val = B.length - 1 := by omega
    by_cases heq : ipm.val = idx_c.val
    · have : pm = critVertex k A := by rw [← hipm, ← hidx_c]; congr 1; exact Fin.ext heq
      exact hlt_m.2.2 this.symm
    · have hipm_lt := ipm.isLt
      have hlt : ipm.val < idx_c.val := by omega
      have hbad := isStrictChain_get_lt prodLt_trans hB_strict hlt
      rw [hipm, hidx_c] at hbad
      exact prodLt_irrefl _ (prodLt_trans hlt_m hbad)
  let σ := chainToGridSimplex B hB_strict hB_ne
  refine ⟨B.length - 1, kc, hkc0, hkc_lt, σ, ?_, ?_, ?_⟩
  · -- `ppStage P` contains `map α σ` iff `α ∈ horn (B.length - 1) kc`
    intro q α
    constructor
    · intro hmem
      apply Classical.byContradiction; intro hnh
      -- `α` hits every vertex `j ≠ kc` of `B`, so `A ⊆ gridCore (map α σ)`
      have hA_sub : ∀ p ∈ A, p ∈ gridCore ((prodSSet (stdSimplex m) (stdSimplex n)).map α σ) := by
        intro p hpA
        have hpB : p ∈ B := (mem_insertChain _ _ _).mpr (Or.inr hpA)
        obtain ⟨ip, hip⟩ := List.mem_iff_get.mp hpB
        have hip_ne : (⟨ip.val, by omega⟩ : Fin (B.length - 1 + 1)) ≠ kc := by
          intro heq
          have : ip = idx_c := Fin.ext (by simpa [kc] using congrArg Fin.val heq)
          rw [this, hidx_c] at hip
          exact hA_notcrit (hip ▸ hpA)
        have hhit : ∃ i : Fin (q + 1), α.toFun i = ⟨ip.val, by omega⟩ := by
          apply Classical.byContradiction; intro hno
          exact hnh ⟨⟨ip.val, by omega⟩, hip_ne, fun i hi => hno ⟨i, hi⟩⟩
        rcases hhit with ⟨i, hi⟩
        rw [mem_gridCore]
        refine ⟨i, ?_⟩
        have hfin_eq : (⟨(α.toFun i).val, by omega⟩ : Fin B.length) = ip :=
          Fin.ext (by simpa using congrArg Fin.val hi)
        change B.get ⟨(α.toFun i).val, by omega⟩ = p
        rw [hfin_eq]; exact hip
      rcases hmem with hu | ⟨A', hA'P, hsub'⟩
      · -- Cannot be in `U` since `A ⊆ gridCore (map α σ)` and `A` is outside `U`
        have hout_x : ChainOutsideU m k n (gridCore ((prodSSet (stdSimplex m) (stdSimplex n)).map α σ)) :=
          ⟨fun a hak => let ⟨p, hp, hpa⟩ := hA_out.1 a hak; ⟨p, hA_sub p hp, hpa⟩,
           fun b => let ⟨p, hp, hpb⟩ := hA_out.2 b; ⟨p, hA_sub p hp, hpb⟩⟩
        exact (not_mem_pushoutProdSub_iff k _).mpr hout_x hu
      · -- `A ⊆ gridCore (map α σ) ⊆ B' = insert (crit A') A'`
        have hA_sub_B' : ∀ p ∈ A, p ∈ insertChain (@prodLt m n) (critVertex k A') A' :=
          fun p hp => hsub' p (hA_sub p hp)
        rcases hP_bottom A' hA'P with ⟨hA'_strict, hA'_out, hA'_notcrit⟩
        have hex'_k1 : ∃ p ∈ A', p.1.val + 1 = k.val := by
          rcases hA'_out.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
          exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
        let B' := insertChain (@prodLt m n) (critVertex k A') A'
        have hB'_strict : IsStrictChain (@prodLt m n) B' :=
          isStrictChain_insertChain _ hA'_strict (critVertex_comparable hA'_strict hex'_k1 hA'_notcrit)
        have hsublist : A.Sublist B' :=
          isStrictChain_sublist_of_subset prodLt_trans prodLt_irrefl hA_strict hB'_strict hA_sub_B'
        have hlen_le : A.length ≤ A'.length + 1 := by
          have := hsublist.length_le
          rw [length_insertChain] at this; exact this
        have hrank_le : ppRank k A' ≤ ppRank k A := hP_le A' hA'P
        have hA'_len_le : A'.length ≤ A.length := by
          unfold ppRank at hrank_le
          have hmsA : maxSecondAt k A < n + 1 := maxSecondAt_lt hex_k1
          apply Classical.byContradiction; intro hgt
          have h1 : (A.length + 1) * (n + 2) ≤ A'.length * (n + 2) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        -- Thus `A'.length = A.length` or `A'.length + 1 = A.length`
        have hA_sub_A'_or : A.length = A'.length ∨ A.length = A'.length + 1 := by omega
        rcases hA_sub_A'_or with heq_len | hgt_len
        · -- `A.length = A'.length`: if `crit A' ∉ A`, then `A ⊆ A'` with same length ⇒ `A = A'`, contradiction!
          by_cases hcr : critVertex k A' ∈ A
          · -- `crit A' ∈ A`: since `A ⊆ B'`, `maxSecondAt k A ≤ maxSecondAt k B' = maxSecondAt k A'`
            have hms_le : maxSecondAt k A ≤ maxSecondAt k A' := by
              rcases maxSecondAt_spec hex_k1 with ⟨_, pA, hpA, hpAk, hpAval⟩
              rw [← hpAval]
              have hpAB' := hA_sub_B' pA hpA
              have hmsB' := maxSecondAt_insert_critVertex A' hex'_k1
              rw [← hmsB']
              have hexB' : ∃ p ∈ B', p.1.val + 1 = k.val :=
                ⟨pA, hpAB', hpAk⟩
              exact (maxSecondAt_spec hexB').1 pA hpAB' hpAk
            have hms_eq : maxSecondAt k A = maxSecondAt k A' := by
              unfold ppRank at hrank_le
              rw [heq_len] at hrank_le
              omega
            have hcr_eq : critVertex k A = critVertex k A' := by
              simp only [critVertex, hms_eq]
            exact hA_notcrit (hcr_eq ▸ hcr)
          · have hA_sub_A' : ∀ p ∈ A, p ∈ A' := fun p hp =>
              ((mem_insertChain _ _ _).mp (hA_sub_B' p hp)).resolve_left (fun h => hcr (h ▸ hp))
            have hsubA' : A.Sublist A' :=
              isStrictChain_sublist_of_subset prodLt_trans prodLt_irrefl hA_strict hA'_strict hA_sub_A'
            have heqA : A = A' := List.Sublist.eq_of_length hsubA' heq_len
            exact hA_notP (heqA ▸ hA'P)
        · -- `A.length = A'.length + 1 = B'.length`: so `A = B'`!
          have heqAB' : A = B' := List.Sublist.eq_of_length hsublist (by rw [length_insertChain]; exact hgt_len)
          have hms_eq : maxSecondAt k A = maxSecondAt k A' := by
            rw [heqAB']; exact maxSecondAt_insert_critVertex A' hex'_k1
          have hcr_eq : critVertex k A = critVertex k A' := by simp only [critVertex, hms_eq]
          have hcr_mem : critVertex k A ∈ A := by
            rw [hcr_eq, heqAB']; exact (mem_insertChain _ _ _).mpr (Or.inl rfl)
          exact hA_notcrit hcr_mem
    · -- Conversely, if `α ∈ horn (B.length - 1) kc`, then `map α σ ∈ ppStage P`!
      rintro ⟨j, hjkc, hmiss⟩
      let v := B.get ⟨j.val, by omega⟩
      have hv_ne : v ≠ critVertex k A := by
        intro heq
        have hfin := isStrictChain_get_inj prodLt_trans prodLt_irrefl hB_strict (heq.trans hidx_c.symm)
        exact hjkc (Fin.ext (by simpa [kc] using congrArg Fin.val hfin))
      have hv_mem : v ∈ B := List.get_mem B _
      let C := eraseOne v B
      have hC_strict : IsStrictChain (@prodLt m n) C :=
        isStrictChain_sublist prodLt_trans (eraseOne_sublist v B) hB_strict
      have hC_len : C.length = A.length := by
        have hlenC : C.length + 1 = B.length := length_eraseOne_of_mem hv_mem
        omega
      have hcore_sub_C : ∀ p, p ∈ gridCore ((prodSSet (stdSimplex m) (stdSimplex n)).map α σ) → p ∈ C := by
        intro p hp
        rw [mem_gridCore] at hp
        rcases hp with ⟨i, rfl⟩
        have hmemB : B.get ⟨(α.toFun i).val, by omega⟩ ∈ B := List.get_mem B _
        have hne_v : B.get ⟨(α.toFun i).val, by omega⟩ ≠ v := by
          intro heq
          have hfin := isStrictChain_get_inj prodLt_trans prodLt_irrefl hB_strict heq
          exact hmiss i (Fin.ext (by simpa using congrArg Fin.val hfin))
        exact (mem_eraseOne_of_nodup hB_nd).mpr ⟨hmemB, hne_v⟩
      by_cases hCu : ChainOutsideU m k n C
      · -- `C` is outside `U`: either `crit C ∈ C` (smaller length) or `crit C ∉ C` (smaller `j₀`)
        have hexC : ∃ p ∈ C, p.1.val + 1 = k.val := by
          rcases hCu.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
          exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
        by_cases hcrC : critVertex k C ∈ C
        · -- `C' := eraseOne (critVertex k C) C` is a bottom chain with `C'.length = A.length - 1 < A.length`!
          let C' := eraseOne (critVertex k C) C
          have hC_nd : C.Nodup := isStrictChain_nodup prodLt_trans prodLt_irrefl hC_strict
          have hC'_strict : IsStrictChain (@prodLt m n) C' :=
            isStrictChain_sublist prodLt_trans (eraseOne_sublist _ C) hC_strict
          have hC'_len : C'.length + 1 = C.length := length_eraseOne_of_mem hcrC
          have hmsC' : maxSecondAt k C' = maxSecondAt k C := maxSecondAt_erase_critVertex hC_nd hexC
          have hcr_eq : critVertex k C' = critVertex k C := by simp only [critVertex, hmsC']
          have hC'_notcr : critVertex k C' ∉ C' := by
            rw [hcr_eq]; intro hm; exact ((mem_eraseOne_of_nodup hC_nd).mp hm).2 rfl
          have hC'_out : ChainOutsideU m k n C' := by
            constructor
            · intro a hak
              rcases hCu.1 a hak with ⟨p, hp, hpa⟩
              refine ⟨p, (mem_eraseOne_of_nodup hC_nd).mpr ⟨hp, fun h => ?_⟩, hpa⟩
              rw [h] at hpa; exact hak hpa.symm
            · intro b
              rcases hCu.2 b with ⟨p, hp, hpb⟩
              by_cases hpc : p = critVertex k C
              · -- `b = (critVertex k C).2 = maxSecondAt k C`, which is ALSO hit by `(k-1, maxSecondAt k C) ∈ C'`!
                rcases (maxSecondAt_spec hexC).2 with ⟨q, hqC, hqk, hqval⟩
                refine ⟨q, (mem_eraseOne_of_nodup hC_nd).mpr ⟨hqC, fun h => ?_⟩, ?_⟩
                · rw [h] at hqk; simp [critVertex] at hqk
                · apply Fin.ext
                  rw [hqval, ← critVertex_snd hexC, ← hpc, hpb]
              · exact ⟨p, (mem_eraseOne_of_nodup hC_nd).mpr ⟨hp, hpc⟩, hpb⟩
          have hC'_rank : ppRank k C' < ppRank k A := by
            unfold ppRank
            have hms_lt : maxSecondAt k C' < n + 1 := maxSecondAt_lt (by
              rcases hC'_out.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
              exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩)
            have hmul : (C'.length + 1) * (n + 2) ≤ A.length * (n + 2) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          have hC'_memP : C' ∈ P := hP_lt C' ⟨hC'_strict, hC'_out, hC'_notcr⟩ hC'_rank
          have hC_eq_ins : C = insertChain (@prodLt m n) (critVertex k C') C' := by
            have hexC' : ∃ p ∈ C', p.1.val + 1 = k.val := by
              rcases hC'_out.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
              exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
            have hins_strict := isStrictChain_insertChain _ hC'_strict
              (critVertex_comparable hC'_strict hexC' hC'_notcr)
            apply isStrictChain_eq_of_subset prodLt_trans prodLt_irrefl hC_strict hins_strict
            intro x
            rw [mem_insertChain, hcr_eq, mem_eraseOne_of_nodup hC_nd]
            constructor
            · intro hx; by_cases hxc : x = critVertex k C
              · exact Or.inl hxc
              · exact Or.inr ⟨hx, hxc⟩
            · rintro (rfl | ⟨hx, _⟩)
              · exact hcrC
              · exact hx
          right
          refine ⟨C', hC'_memP, fun p hp => ?_⟩
          rw [← hC_eq_ins]
          exact hcore_sub_C p hp
        · -- `critVertex k C ∉ C`: since `critVertex k A ∈ C`, we MUST have `maxSecondAt k C < maxSecondAt k A`!
          have hcrA_in_C : critVertex k A ∈ C := (mem_eraseOne_of_nodup hB_nd).mpr ⟨hc_mem, hv_ne.symm⟩
          have hms_le : maxSecondAt k C ≤ maxSecondAt k A := by
            rw [← maxSecondAt_insert_critVertex A hex_k1]
            rcases (maxSecondAt_spec hexC).2 with ⟨p, hpC, hpk, hpval⟩
            rw [← hpval]
            have hpB := ((mem_eraseOne_of_nodup hB_nd).mp hpC).1
            have hexB : ∃ q ∈ B, q.1.val + 1 = k.val := ⟨p, hpB, hpk⟩
            exact (maxSecondAt_spec hexB).1 p hpB hpk
          have hms_lt : maxSecondAt k C < maxSecondAt k A := by
            apply Classical.byContradiction; intro hge
            have heq : maxSecondAt k C = maxSecondAt k A := by omega
            have : critVertex k C = critVertex k A := by simp only [critVertex, heq]
            exact hcrC (this ▸ hcrA_in_C)
          have hC_rank : ppRank k C < ppRank k A := by
            unfold ppRank; rw [hC_len]; omega
          have hC_memP : C ∈ P := hP_lt C ⟨hC_strict, hCu, hcrC⟩ hC_rank
          right
          refine ⟨C, hC_memP, fun p hp => (mem_insertChain _ _ _).mpr (Or.inr (hcore_sub_C p hp))⟩
      · -- `C` is NOT outside `U`, so `gridCore (map α σ)` is also NOT outside `U`, hence in `U`!
        left
        apply Classical.byContradiction; intro hnotu
        have hout_x := (not_mem_pushoutProdSub_iff k _).mp hnotu
        apply hCu
        exact ⟨fun a hak => let ⟨p, hp, hpa⟩ := hout_x.1 a hak; ⟨p, hcore_sub_C p hp, hpa⟩,
               fun b => let ⟨p, hp, hpb⟩ := hout_x.2 b; ⟨p, hcore_sub_C p hp, hpb⟩⟩
  · -- Uniqueness of `α`
    intro q α β _ _ heq
    exact chainToGridSimplex_map_inj hB_strict hB_ne heq
  · -- Membership characterization of `ppStage (A :: P)`
    intro q x
    simp only [ppStage, List.mem_cons]
    constructor
    · rintro (hu | ⟨A', rfl | hA'P, hsub⟩)
      · exact Or.inl (Or.inl hu)
      · exact Or.inr ((gridCore_factor_iff hB_strict hB_ne).mpr hsub)
      · exact Or.inl (Or.inr ⟨A', hA'P, hsub⟩)
    · rintro ((hu | ⟨A', hA'P, hsub⟩) | ⟨α, rfl⟩)
      · exact Or.inl hu
      · exact Or.inr ⟨A', Or.inr hA'P, hsub⟩
      · exact Or.inr ⟨A, Or.inl rfl, (gridCore_factor_iff hB_strict hB_ne).mp ⟨α, rfl⟩⟩

private theorem ppBottomsOrdered_nodup (m : Nat) (k : Fin (m + 1)) (n : Nat) :
    (ppBottomsOrdered m k n).Nodup := by
  have hsub_nd : ∀ {α : Type} {l : List α}, l.Nodup → (allSublists l).Nodup := by
    intro α l hl
    induction l with
    | nil => simp [allSublists]
    | cons a t ih =>
      have ⟨ha, ht⟩ := List.nodup_cons.mp hl
      simp only [allSublists]
      apply List.nodup_append.mpr
      refine ⟨ih ht, List.Pairwise.map (a :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) (ih ht), ?_⟩
      intro x hx y hy heq
      subst heq
      simp only [List.mem_map] at hy
      rcases hy with ⟨z, _, rfl⟩
      have ha_in : a ∈ a :: z := List.Mem.head _
      have hsub_t : ∀ {u v : List α}, u ∈ allSublists v → ∀ w ∈ u, w ∈ v := by
        intro u v huv
        induction v generalizing u with
        | nil =>
          simp only [allSublists, List.mem_singleton] at huv
          subst huv; intro _ hw; cases hw
        | cons b bs ihb =>
          simp only [allSublists, List.mem_append, List.mem_map] at huv
          rcases huv with h1 | ⟨u', hu', rfl⟩
          · intro w hw; exact List.Mem.tail b (ihb h1 w hw)
          · intro w hw
            cases hw with
            | head => exact List.Mem.head _
            | tail _ hw' => exact List.Mem.tail b (ihb hu' w hw')
      exact ha (hsub_t hx a ha_in)
  have hgrid_nd : (allGridPairs m n).Nodup :=
    isStrictChain_nodup lexLt_trans lexLt_irrefl (isStrictChain_allGridPairs m n)
  let allB := (allSublists (allGridPairs m n)).filter fun A =>
    decStrictGrid A && decide (ChainOutsideU m k n A) && decide (critVertex k A ∉ A)
  have hallB_nd : allB.Nodup := (hsub_nd hgrid_nd).filter _
  -- Disjoint buckets by `ppRank k A = r`
  have hflat : ∀ (rs : List Nat), rs.Nodup →
      (rs.flatMap fun r => allB.filter fun A => decide (ppRank k A = r)).Nodup := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r rs' ih =>
      have ⟨hr, hrs'⟩ := List.nodup_cons.mp hrs
      simp only [List.flatMap_cons]
      apply List.nodup_append.mpr
      refine ⟨hallB_nd.filter _, ih hrs', ?_⟩
      intro x hx y hy heq
      subst heq
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hy
      rcases hy with ⟨r', hr', _, hr'eq⟩
      exact hr (hx.2.symm.trans hr'eq ▸ hr')
  exact hflat (List.range ((m + n + 3) * (n + 2))) List.nodup_range

private theorem ppBottomsOrdered_sorted (m : Nat) (k : Fin (m + 1)) (n : Nat) :
    ∀ {L₁ L₂ : List (List (Fin (m + 1) × Fin (n + 1)))} {A : List (Fin (m + 1) × Fin (n + 1))},
      ppBottomsOrdered m k n = L₁ ++ A :: L₂ →
      (∀ A' ∈ L₁, ppRank k A' ≤ ppRank k A) ∧
      (∀ A' ∈ L₂, ppRank k A ≤ ppRank k A') := by
  -- Prove monotonicity of `ppRank k` along `ppBottomsOrdered` directly from `List.range`
  have hmono : ∀ (M : Nat) (allB : List (List (Fin (m + 1) × Fin (n + 1)))),
      (List.range M).flatMap (fun r => allB.filter fun A => decide (ppRank k A = r)) |>.Pairwise
        (fun A₁ A₂ => ppRank k A₁ ≤ ppRank k A₂) := by
    intro M allB
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      apply List.pairwise_append.mpr
      refine ⟨ih, ?_, ?_⟩
      · apply List.pairwise_iff_getElem.mpr
        intro i j hi hj _
        have h1 := (List.mem_filter.mp (List.getElem_mem hi)).2
        have h2 := (List.mem_filter.mp (List.getElem_mem hj)).2
        simp only [decide_eq_true_eq] at h1 h2
        omega
      · intro x hx y hy
        simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq] at hx hy
        rcases hx with ⟨r, hr, _, hrx⟩
        omega
  intro L₁ L₂ A heq
  have hpw := hmono ((m + n + 3) * (n + 2))
    ((allSublists (allGridPairs m n)).filter fun A =>
      decStrictGrid A && decide (ChainOutsideU m k n A) && decide (critVertex k A ∉ A))
  change List.Pairwise (fun A₁ A₂ => ppRank k A₁ ≤ ppRank k A₂) (ppBottomsOrdered m k n) at hpw
  rw [heq, List.pairwise_append] at hpw
  refine ⟨fun A' hA' => hpw.2.2 A' hA' A (List.Mem.head _),
          fun A' hA' => (List.pairwise_cons.mp hpw.2.1).1 A' hA'⟩

/-- **Joyal's Pushout-Product Theorem**: `(Λ^m_k ↪ Δ^m) □ (∂Δ^n ↪ Δ^n)` admits a finite
inner-horn filtration to `Δ^m × Δ^n` for all `0 < k < m` and `n : Nat`. -/
private theorem innerHornFiltration_pushoutProduct (m : Nat) (k : Fin (m + 1))
    (hk0 : 0 < k.val) (hkm : k.val < m) (n : Nat) :
    InnerHornFiltration (pushoutProdSub m k n)
      (SubSSet.top (prodSSet (stdSimplex m) (stdSimplex n))) := by
  let L := ppBottomsOrdered m k n
  -- Build filtration along `L` from `[]` to `L.reverse`
  have hwalk : ∀ (P R : List (List (Fin (m + 1) × Fin (n + 1)))),
      L = P.reverse ++ R →
      InnerHornFiltration (ppStage m k n P) (ppStage m k n (R.reverse ++ P)) := by
    intro P R
    induction R generalizing P with
    | nil =>
      intro _
      simp only [List.reverse_nil, List.nil_append]
      exact InnerHornFiltration.refl _
    | cons A R' ih =>
      intro hsplit
      have hnd : L.Nodup := ppBottomsOrdered_nodup m k n
      have hsort := ppBottomsOrdered_sorted m k n hsplit
      have hA_mem : A ∈ L := by rw [hsplit]; simp
      have hA_bot : IsPPBottom m k n A := (mem_ppBottomsOrdered_iff hk0 A).mp (by exact hA_mem)
      have hP_bot : ∀ A' ∈ P, IsPPBottom m k n A' := fun A' hA' =>
        (mem_ppBottomsOrdered_iff hk0 A').mp (show A' ∈ L by rw [hsplit]; simp [hA'])
      have hP_le : ∀ A' ∈ P, ppRank k A' ≤ ppRank k A := fun A' hA' =>
        hsort.1 A' (List.mem_reverse.mpr hA')
      have hA_notP : A ∉ P := by
        intro hAP
        rw [hsplit, List.nodup_append] at hnd
        exact hnd.2.2 A (List.mem_reverse.mpr hAP) A (List.Mem.head _) rfl
      have hP_lt : ∀ A', IsPPBottom m k n A' → ppRank k A' < ppRank k A → A' ∈ P := by
        intro A' hA' hlt
        have hmemL : A' ∈ L := (mem_ppBottomsOrdered_iff hk0 A').mpr hA'
        change A' ∈ L at hmemL
        rw [hsplit, List.mem_append, List.mem_cons] at hmemL
        rcases hmemL with h1 | rfl | h2
        · exact List.mem_reverse.mp h1
        · exact (Nat.lt_irrefl _ hlt).elim
        · have := hsort.2 A' h2; omega
      have hstep := ppStage_singleStep hk0 hkm hA_bot hP_bot hP_le hA_notP hP_lt
      have hnext := ih (A :: P) (by rw [hsplit]; simp [List.append_assoc])
      have heq_list : (A :: R').reverse ++ P = R'.reverse ++ (A :: P) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [heq_list]
      exact filtration_trans
        (InnerHornFiltration.step (InnerHornFiltration.refl _) hstep) hnext
  have hfull := hwalk [] L (by simp)
  have hbase : ppStage m k n [] = pushoutProdSub m k n := by
    apply SubSSet.ext; intro q x; simp [ppStage]
  have htop : ppStage m k n (L.reverse ++ []) =
      SubSSet.top (prodSSet (stdSimplex m) (stdSimplex n)) := by
    apply SubSSet.ext
    intro q x
    simp only [ppStage, SubSSet.top, iff_true, List.append_nil, List.mem_reverse]
    by_cases hu : (pushoutProdSub m k n).mem x
    · exact Or.inl hu
    · right
      have hout := (not_mem_pushoutProdSub_iff k x).mp hu
      have hstrict := isStrictChain_gridCore x
      have hnd := isStrictChain_nodup prodLt_trans prodLt_irrefl hstrict
      by_cases hcr : critVertex k (gridCore x) ∈ gridCore x
      · let A := eraseOne (critVertex k (gridCore x)) (gridCore x)
        have hex : ∃ p ∈ gridCore x, p.1.val + 1 = k.val := by
          rcases hout.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
          exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
        have hA_strict := isStrictChain_sublist prodLt_trans (eraseOne_sublist (critVertex k (gridCore x)) (gridCore x)) hstrict
        have hmsA := maxSecondAt_erase_critVertex hnd hex
        have hcrA_eq : critVertex k A = critVertex k (gridCore x) := Prod.ext rfl (Fin.ext (by dsimp only [critVertex]; rw [hmsA]))
        have hA_notcr : critVertex k A ∉ A := by
          rw [hcrA_eq]; intro hm; exact ((mem_eraseOne_of_nodup hnd).mp hm).2 rfl
        have hA_out : ChainOutsideU m k n A := by
          constructor
          · intro a hak
            rcases hout.1 a hak with ⟨p, hp, hpa⟩
            refine ⟨p, (mem_eraseOne_of_nodup hnd).mpr ⟨hp, fun h => ?_⟩, hpa⟩
            rw [h] at hpa; exact hak hpa.symm
          · intro b
            rcases hout.2 b with ⟨p, hp, hpb⟩
            by_cases hpc : p = critVertex k (gridCore x)
            · rcases (maxSecondAt_spec hex).2 with ⟨q', hq', hqk, hqval⟩
              refine ⟨q', (mem_eraseOne_of_nodup hnd).mpr ⟨hq', fun h => ?_⟩, ?_⟩
              · rw [h] at hqk; simp [critVertex] at hqk
              · apply Fin.ext; rw [hqval, ← critVertex_snd hex, ← hpc, hpb]
            · exact ⟨p, (mem_eraseOne_of_nodup hnd).mpr ⟨hp, hpc⟩, hpb⟩
        refine ⟨A, (mem_ppBottomsOrdered_iff hk0 A).mpr ⟨hA_strict, hA_out, hA_notcr⟩, fun p hp => ?_⟩
        rw [mem_insertChain, hcrA_eq, mem_eraseOne_of_nodup hnd]
        by_cases hpc : p = critVertex k (gridCore x)
        · exact Or.inl hpc
        · exact Or.inr ⟨hp, hpc⟩
      · refine ⟨gridCore x, (mem_ppBottomsOrdered_iff hk0 _).mpr ⟨hstrict, hout, hcr⟩,
          fun p hp => (mem_insertChain _ _ _).mpr (Or.inr hp)⟩
  rw [hbase, htop] at hfull
  exact hfull

end PushoutProduct

/-! ### Section 3: Part (1) — `IsInnerAnodyne i → IsJoyalEquiv i` via `eval01 : Q^J → Q × Q` -/

section InnerAnodyneToJoyalEquiv

/-- Internal hom simplicial set `Q^K` (`n`-simplices are maps `Δⁿ × K → Q`). -/
private def expSSet (K Q : SSet) : SSet where
  obj := fun n => SSetHom (prodSSet (stdSimplex n) K) Q
  map := fun {m n} α f =>
    { toFun := fun p => f.toFun (α.comp p.1, p.2)
      naturality := fun γ p => by
        have := f.naturality γ (α.comp p.1, p.2)
        exact this }
  map_id := fun f => by
    apply SSetHom.ext; intro r p; rfl
  map_comp := fun _ _ _ => rfl

/-- Evaluation map `eval01 : Q^J → Q × Q` at the two endpoints `false, true` of `J = N(I)`. -/
private theorem terminalHom_eq {A : SSet} (f g : SSetHom A (stdSimplex 0)) : f = g := by
  apply SSetHom.ext; intro _ x; apply MonoMap.ext; intro i
  exact Fin.ext (by have h1 := ((f.toFun x).toFun i).isLt; have h2 := ((g.toFun x).toFun i).isLt; omega)

private def eval01 (Q : SSet) : SSetHom (expSSet walkingIso Q) (prodSSet Q Q) where
  toFun := fun {n} f =>
    (f.toFun (MonoMap.id n, constWalkingIso false n),
     f.toFun (MonoMap.id n, constWalkingIso true n))
  naturality := fun {m n} α f => by
    apply Prod.ext
    · dsimp only [expSSet, prodSSet]
      have h := f.naturality α (MonoMap.id n, constWalkingIso false n)
      rw [← h]; congr 1
    · dsimp only [expSSet, prodSSet]
      have h := f.naturality α (MonoMap.id n, constWalkingIso true n)
      rw [← h]; congr 1

/-- Number of adjacent value changes in a boolean sequence `Fin (q + 1) → Bool`. -/
private def numChangesPrefix {q : Nat} (w : Fin (q + 1) → Bool) : (i : Nat) → i ≤ q → Nat
  | 0, _ => 0
  | i + 1, hi =>
    numChangesPrefix w i (Nat.le_of_succ_le hi) +
      if w ⟨i, by omega⟩ = w ⟨i + 1, by omega⟩ then 0 else 1

private def numChanges {q : Nat} (w : walkingIso.obj q) : Nat :=
  numChangesPrefix w.obj q (Nat.le_refl q)

private theorem numChangesPrefix_mono {q : Nat} (w : Fin (q + 1) → Bool) :
    ∀ {i j : Nat} (hi : i ≤ q) (hj : j ≤ q), i ≤ j →
      numChangesPrefix w i hi ≤ numChangesPrefix w j hj
  | i, 0, hi, _, hij => by
    have : i = 0 := by omega
    subst this; exact Nat.le_refl 0
  | i, j + 1, hi, hj, hij => by
    by_cases heq : i = j + 1
    · subst heq; exact Nat.le_refl _
    · have hle : i ≤ j := by omega
      exact Nat.le_trans (numChangesPrefix_mono w hi (Nat.le_of_succ_le hj) hle)
        (Nat.le_add_right _ _)

private theorem numChangesPrefix_eq_of_const {q : Nat} (w : Fin (q + 1) → Bool)
    {i j : Nat} (hi : i ≤ q) (hj : j ≤ q) (hij : i ≤ j)
    (heq : numChangesPrefix w i hi = numChangesPrefix w j hj) :
    w ⟨i, by omega⟩ = w ⟨j, by omega⟩ := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ j ih =>
    by_cases hij' : i = j + 1
    · subst hij'; rfl
    · have hle : i ≤ j := by omega
      have hm := numChangesPrefix_mono w hi (Nat.le_of_succ_le hj) hle
      simp only [numChangesPrefix] at heq
      have hstep : (if w ⟨j, by omega⟩ = w ⟨j + 1, by omega⟩ then 0 else 1) = 0 := by omega
      have hw : w ⟨j, by omega⟩ = w ⟨j + 1, by omega⟩ := by
        apply Classical.byContradiction; intro hne; rw [if_neg hne] at hstep; omega
      have heq' : numChangesPrefix w i hi = numChangesPrefix w j (Nat.le_of_succ_le hj) := by omega
      exact (ih (Nat.le_of_succ_le hj) hle heq').trans hw

private theorem numChangesPrefix_parity {q : Nat} (w : Fin (q + 1) → Bool) :
    ∀ (i : Nat) (hi : i ≤ q),
      w ⟨i, by omega⟩ = if numChangesPrefix w i hi % 2 = 0 then w ⟨0, Nat.zero_lt_succ q⟩ else !(w ⟨0, Nat.zero_lt_succ q⟩)
  | 0, _ => by simp [numChangesPrefix]
  | i + 1, hi => by
    have ih := numChangesPrefix_parity w i (Nat.le_of_succ_le hi)
    simp only [numChangesPrefix]
    split
    · next h =>
      rw [← h, ih]
      simp only [Nat.add_zero]
    · next h =>
      cases hw0 : w ⟨0, Nat.zero_lt_succ q⟩ <;> cases hwi : w ⟨i, by omega⟩ <;>
        cases hwi1 : w ⟨i + 1, by omega⟩
      all_goals
        rw [hw0, hwi] at ih
        rw [hwi, hwi1] at h
        try exact (h rfl).elim
        try (by_cases hp : numChangesPrefix w i (Nat.le_of_succ_le hi) % 2 = 0
             · have h1 : (numChangesPrefix w i (Nat.le_of_succ_le hi) + 1) % 2 ≠ 0 := by omega
               simp [hp, h1] at ih ⊢
             · have h1 : (numChangesPrefix w i (Nat.le_of_succ_le hi) + 1) % 2 = 0 := by omega
               simp [hp, h1] at ih ⊢)

private theorem numChanges_comp_le {p q : Nat} (α : MonoMap p q) (w : walkingIso.obj q) :
    numChanges (walkingIso.map α w) ≤ numChanges w := by
  suffices ∀ (i : Nat) (hi : i ≤ p),
      numChangesPrefix (fun r => w.obj (α.toFun r)) i hi ≤
        numChangesPrefix w.obj (α.toFun ⟨i, by omega⟩).val (Nat.le_of_lt_succ (α.toFun ⟨i, by omega⟩).isLt) by
    exact Nat.le_trans (this p (Nat.le_refl p))
      (numChangesPrefix_mono w.obj _ (Nat.le_refl q) (Nat.le_of_lt_succ (α.toFun ⟨p, Nat.lt_succ_self p⟩).isLt))
  intro i
  induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ i ih =>
    intro hi
    have hle : (α.toFun ⟨i, by omega⟩).val ≤ (α.toFun ⟨i + 1, by omega⟩).val :=
      α.monotone (show (⟨i, by omega⟩ : Fin (p + 1)) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ i)
    have hstep := ih (Nat.le_of_succ_le hi)
    simp only [numChangesPrefix]
    split
    · next heq =>
      rw [Nat.add_zero]
      exact Nat.le_trans hstep (numChangesPrefix_mono w.obj _ _ hle)
    · next hne =>
      have hlt : numChangesPrefix w.obj (α.toFun ⟨i, by omega⟩).val
            (Nat.le_of_lt_succ (α.toFun ⟨i, by omega⟩).isLt) <
          numChangesPrefix w.obj (α.toFun ⟨i + 1, by omega⟩).val
            (Nat.le_of_lt_succ (α.toFun ⟨i + 1, by omega⟩).isLt) := by
        have hm := numChangesPrefix_mono w.obj
          (Nat.le_of_lt_succ (α.toFun ⟨i, by omega⟩).isLt)
          (Nat.le_of_lt_succ (α.toFun ⟨i + 1, by omega⟩).isLt) hle
        apply Classical.byContradiction; intro hnot
        have heq_nc : numChangesPrefix w.obj (α.toFun ⟨i, by omega⟩).val
              (Nat.le_of_lt_succ (α.toFun ⟨i, by omega⟩).isLt) =
            numChangesPrefix w.obj (α.toFun ⟨i + 1, by omega⟩).val
              (Nat.le_of_lt_succ (α.toFun ⟨i + 1, by omega⟩).isLt) := by omega
        exact hne (numChangesPrefix_eq_of_const w.obj _ _ hle heq_nc)
      omega

/-- Alternating non-degenerate `r`-simplex of `walkingIso` starting at `b : Bool`. -/
private def altWalkingIso (b : Bool) (r : Nat) : walkingIso.obj r where
  obj := fun i => if i.val % 2 = 0 then b else !b
  hom := fun _ => PUnit.unit
  hom_id := fun _ => rfl
  hom_comp := fun _ _ => rfl

/-- The `r`-skeleton `sk_r(J) ⊆ J = walkingIso`. -/
private def skWalkingIso (r : Nat) : SubSSet walkingIso where
  mem := fun w => numChanges w ≤ r
  closed := fun {_ _} α {w} hw => Nat.le_trans (numChanges_comp_le α w) hw

private theorem walkingIso_ext {q : Nat} {w₁ w₂ : walkingIso.obj q}
    (h : ∀ i, w₁.obj i = w₂.obj i) : w₁ = w₂ := by
  apply NerveSimplex.ext (funext h)
  intro i j hij
  cases w₁; cases w₂
  have ho : _ = _ := funext h
  cases ho
  exact heq_of_eq rfl

private theorem factor_through_alt {q r : Nat} (w : walkingIso.obj q) (h : numChanges w = r) :
    ∃ β : MonoMap q r,
      w = walkingIso.map β (altWalkingIso (w.obj ⟨0, Nat.zero_lt_succ q⟩) r) ∧
      (∀ j : Fin (r + 1), ∃ i : Fin (q + 1), β.toFun i = j) := by
  let βFun : Fin (q + 1) → Fin (r + 1) := fun i =>
    ⟨numChangesPrefix w.obj i.val (Nat.le_of_lt_succ i.isLt), by
      have hm := numChangesPrefix_mono w.obj (Nat.le_of_lt_succ i.isLt) (Nat.le_refl q)
        (Nat.le_of_lt_succ i.isLt)
      change numChangesPrefix w.obj i.val _ < r + 1
      have : numChangesPrefix w.obj q (Nat.le_refl q) = r := h
      omega⟩
  let β : MonoMap q r :=
    { toFun := βFun
      monotone := fun hij => numChangesPrefix_mono w.obj _ _ hij }
  refine ⟨β, ?_, ?_⟩
  · apply walkingIso_ext
    intro i
    exact numChangesPrefix_parity w.obj i.val (Nat.le_of_lt_succ i.isLt)
  · intro j
    -- By discrete intermediate value theorem: `numChangesPrefix` starts at `0`, ends at `r`, steps by `0` or `1`
    suffices ∀ (k : Nat) (hk : k ≤ q) (v : Nat), v ≤ numChangesPrefix w.obj k hk →
        ∃ i : Fin (q + 1), (βFun i).val = v by
      rcases this q (Nat.le_refl q) j.val (by change j.val ≤ numChanges w; omega) with ⟨i, hi⟩
      exact ⟨i, Fin.ext hi⟩
    intro k
    induction k with
    | zero =>
      intro hk v hv
      have hv0 : v = 0 := by simp [numChangesPrefix] at hv; omega
      exact ⟨⟨0, Nat.zero_lt_succ q⟩, by simp [βFun, numChangesPrefix, hv0]⟩
    | succ k ih =>
      intro hk v hv
      by_cases hle : v ≤ numChangesPrefix w.obj k (Nat.le_of_succ_le hk)
      · exact ih (Nat.le_of_succ_le hk) v hle
      · have heq : v = numChangesPrefix w.obj (k + 1) hk := by
          dsimp only [numChangesPrefix] at hv ⊢
          split at hv
          · next h => rw [if_pos h]; omega
          · next h => rw [if_neg h]; omega
        exact ⟨⟨k + 1, by omega⟩, by simp [βFun, heq]⟩

private theorem alt_map_eq_imp_eq {q r : Nat} {b : Bool} {β₁ β₂ : MonoMap q r}
    (hsurj1 : ∀ j : Fin (r + 1), ∃ i, β₁.toFun i = j)
    (hsurj2 : ∀ j : Fin (r + 1), ∃ i, β₂.toFun i = j)
    (heq : walkingIso.map β₁ (altWalkingIso b r) = walkingIso.map β₂ (altWalkingIso b r)) :
    β₁ = β₂ := by
  have hnc_alt : ∀ (β : MonoMap q r), (∀ j : Fin (r + 1), ∃ i, β.toFun i = j) →
      ∀ (i : Nat) (hi : i ≤ q),
        numChangesPrefix (walkingIso.map β (altWalkingIso b r)).obj i hi = (β.toFun ⟨i, by omega⟩).val := by
    intro β hsurj i
    induction i with
    | zero =>
      intro hi
      have h0 : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val = 0 := by
        rcases hsurj ⟨0, Nat.zero_lt_succ r⟩ with ⟨i₀, hi₀⟩
        have hm : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val ≤ (β.toFun i₀).val := β.monotone (show (⟨0, Nat.zero_lt_succ q⟩ : Fin (q + 1)) ≤ i₀ from Nat.zero_le i₀.val)
        rw [hi₀] at hm; dsimp only at hm; omega
      simp only [numChangesPrefix]; exact h0.symm
    | succ i ih =>
      intro hi
      have hprev := ih (Nat.le_of_succ_le hi)
      have hstep_le : (β.toFun ⟨i + 1, by omega⟩).val ≤ (β.toFun ⟨i, by omega⟩).val + 1 := by
        apply Classical.byContradiction; intro hgt
        have hmid_lt : (β.toFun ⟨i, by omega⟩).val + 1 < r + 1 := by
          have := (β.toFun ⟨i + 1, by omega⟩).isLt; omega
        rcases hsurj ⟨(β.toFun ⟨i, by omega⟩).val + 1, hmid_lt⟩ with ⟨j, hj⟩
        by_cases hji : j.val ≤ i
        · have hm : (β.toFun j).val ≤ (β.toFun ⟨i, by omega⟩).val := β.monotone (show j ≤ ⟨i, by omega⟩ from hji); rw [hj] at hm; dsimp only at hm; omega
        · have hle_j : i + 1 ≤ j.val := by omega
          have hm : (β.toFun ⟨i + 1, by omega⟩).val ≤ (β.toFun j).val := β.monotone (show (⟨i + 1, by omega⟩ : Fin (q + 1)) ≤ j from hle_j)
          rw [hj] at hm; dsimp only at hm; omega
      have hmono : (β.toFun ⟨i, by omega⟩).val ≤ (β.toFun ⟨i + 1, by omega⟩).val :=
        β.monotone (show (⟨i, by omega⟩ : Fin (q + 1)) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ i)
      simp only [numChangesPrefix, hprev]
      by_cases heq_β : (β.toFun ⟨i, by omega⟩).val = (β.toFun ⟨i + 1, by omega⟩).val
      · have hval : (walkingIso.map β (altWalkingIso b r)).obj ⟨i, by omega⟩ =
            (walkingIso.map β (altWalkingIso b r)).obj ⟨i + 1, by omega⟩ := by
          simp [walkingIso, nerve, altWalkingIso, heq_β]
        split
        · omega
        · next h => exact (h hval).elim
      · have hsucc : (β.toFun ⟨i + 1, by omega⟩).val = (β.toFun ⟨i, by omega⟩).val + 1 := by omega
        have hne_val : (walkingIso.map β (altWalkingIso b r)).obj ⟨i, by omega⟩ ≠
            (walkingIso.map β (altWalkingIso b r)).obj ⟨i + 1, by omega⟩ := by
          intro hcontra
          change (if (β.toFun ⟨i, by omega⟩).val % 2 = 0 then b else !b) =
                 (if (β.toFun ⟨i + 1, by omega⟩).val % 2 = 0 then b else !b) at hcontra
          rw [hsucc] at hcontra
          by_cases hp : (β.toFun ⟨i, by omega⟩).val % 2 = 0
          · have h1 : ((β.toFun ⟨i, by omega⟩).val + 1) % 2 ≠ 0 := by omega
            rw [if_pos hp, if_neg h1] at hcontra; cases b <;> cases hcontra
          · have h1 : ((β.toFun ⟨i, by omega⟩).val + 1) % 2 = 0 := by omega
            rw [if_neg hp, if_pos h1] at hcontra; cases b <;> cases hcontra
        split
        · next h => exact (hne_val h).elim
        · omega
  apply MonoMap.ext
  intro i
  apply Fin.ext
  rw [← hnc_alt β₁ hsurj1 i.val (Nat.le_of_lt_succ i.isLt),
      ← hnc_alt β₂ hsurj2 i.val (Nat.le_of_lt_succ i.isLt), heq]

/-- Extend a map on `Δ^m × sk_r(J)` (agreeing with `f` on `Λ^m_k × J`) to `Δ^m × sk_{r+1}(J)`
by attaching the two non-degenerate `(r+1)`-simplices `alt false (r+1)` and `alt true (r+1)`
via Joyal's Pushout-Product Theorem. -/
private theorem extend_skWalkingIso {Q : SSet} (hQ : IsQuasicat Q)
    {m : Nat} {k : Fin (m + 1)} (hk0 : 0 < k.val) (hkm : k.val < m)
    (f : SSetHom (prodSSet (horn m k).toSSet walkingIso) Q)
    (r : Nat)
    (Hr : SSetHom (prodSSet (stdSimplex m) (skWalkingIso r).toSSet) Q)
    (hHr_f : ∀ {q : Nat} (α : (horn m k).toSSet.obj q) (w : (skWalkingIso r).toSSet.obj q),
      Hr.toFun (α.1, w) = f.toFun (α, w.1)) :
    ∃ Hr1 : SSetHom (prodSSet (stdSimplex m) (skWalkingIso (r + 1)).toSSet) Q,
      (∀ {q : Nat} (α : (stdSimplex m).obj q) (w : (skWalkingIso r).toSSet.obj q),
        Hr1.toFun (α, ⟨w.1, Nat.le_succ_of_le w.2⟩) = Hr.toFun (α, w)) ∧
      (∀ {q : Nat} (α : (horn m k).toSSet.obj q) (w : (skWalkingIso (r + 1)).toSSet.obj q),
        Hr1.toFun (α.1, w) = f.toFun (α, w.1)) := by
  -- For each `b : Bool`, lift `pushoutProdSub m k (r + 1) → Q` to `Δ^m × Δ^(r+1) → Q`
  have hlift_b : ∀ b : Bool,
      ∃ Hb : SSetHom (prodSSet (stdSimplex m) (stdSimplex (r + 1))) Q,
        (∀ {q : Nat} (α : (horn m k).toSSet.obj q) (β : (stdSimplex (r + 1)).obj q),
          Hb.toFun (α.1, β) = f.toFun (α, walkingIso.map β (altWalkingIso b (r + 1)))) ∧
        (∀ {q : Nat} (α : (stdSimplex m).obj q) (β : (stdSimplex (r + 1)).obj q)
          (hbd : ∃ j : Fin (r + 2), ∀ i, β.toFun i ≠ j),
          ∀ (hw : (skWalkingIso r).mem (walkingIso.map β (altWalkingIso b (r + 1)))),
            Hb.toFun (α, β) = Hr.toFun (α, ⟨walkingIso.map β (altWalkingIso b (r + 1)), hw⟩)) := by
    intro b
    have hbd_le : ∀ {q : Nat} (β : MonoMap q (r + 1)),
        (∃ j : Fin (r + 2), ∀ i, β.toFun i ≠ j) →
        numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ r := by
      intro q β ⟨j, hj⟩
      -- Since `β` misses `j`, `β` factors through `Fin (r + 1)` via a monotone map `β' : MonoMap q r`?
      -- Even simpler: `numChangesPrefix` of `alt ∘ β` only increments when `β(i) < β(i+1)`, and there are
      -- at most `r + 1` distinct values in `Fin (r + 2) \ {j}`, so at most `r` strict increases!
      suffices ∀ (i : Nat) (hi : i ≤ q),
          numChangesPrefix (walkingIso.map β (altWalkingIso b (r + 1))).obj i hi ≤
            (β.toFun ⟨i, by omega⟩).val - (if j.val < (β.toFun ⟨i, by omega⟩).val then 1 else 0) by
        have h1 := this q (Nat.le_refl q)
        have h2 := (β.toFun ⟨q, Nat.lt_succ_self q⟩).isLt
        have hne := hj ⟨q, Nat.lt_succ_self q⟩
        change numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ _ at h1
        split at h1
        · omega
        · have : (β.toFun ⟨q, Nat.lt_succ_self q⟩).val < j.val := by
            apply Classical.byContradiction; intro hge
            have : (β.toFun ⟨q, Nat.lt_succ_self q⟩).val = j.val := by omega
            exact hne (Fin.ext this)
          have hjlt := j.isLt
          omega
      intro i
      induction i with
      | zero => intro _; simp [numChangesPrefix]
      | succ i ih =>
        intro hi
        have hprev := ih (Nat.le_of_succ_le hi)
        have hm := β.monotone (show (⟨i, by omega⟩ : Fin (q + 1)) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ i)
        have hne1 := hj ⟨i, by omega⟩
        have hne2 := hj ⟨i + 1, by omega⟩
        simp only [numChangesPrefix]
        split
        · rw [Nat.add_zero]
          have hm' : (β.toFun ⟨i, by omega⟩).val ≤ (β.toFun ⟨i + 1, by omega⟩).val := hm
          refine Nat.le_trans hprev ?_
          split <;> split <;> omega
        · next hne =>
          have hlt : (β.toFun ⟨i, by omega⟩).val < (β.toFun ⟨i + 1, by omega⟩).val := by
            have hm' : (β.toFun ⟨i, by omega⟩).val ≤ (β.toFun ⟨i + 1, by omega⟩).val := hm
            apply Classical.byContradiction; intro hge
            have heq : (β.toFun ⟨i, by omega⟩).val = (β.toFun ⟨i + 1, by omega⟩).val := by omega
            exact hne (by simp [walkingIso, nerve, altWalkingIso, heq]; rfl)
          split at hprev
          · next hj1 =>
            have hj2 : j.val < (β.toFun ⟨i + 1, by omega⟩).val := by omega
            rw [if_pos hj2]; omega
          · next hj1 =>
            have hlt_j : (β.toFun ⟨i, by omega⟩).val < j.val := by
              apply Classical.byContradiction; intro hge; exact hne1 (Fin.ext (by omega))
            split
            · next hj2 => omega
            · next hnj2 =>
              have hlt_j2 : (β.toFun ⟨i + 1, by omega⟩).val < j.val := by
                apply Classical.byContradiction; intro hge; exact hne2 (Fin.ext (by omega))
              omega
    let := Classical.propDecidable
    let baseMap : SSetHom (pushoutProdSub m k (r + 1)).toSSet Q :=
      { toFun := fun ⟨p, hp⟩ =>
          if hh : (horn m k).mem p.1 then
            f.toFun (⟨p.1, hh⟩, walkingIso.map p.2 (altWalkingIso b (r + 1)))
          else
            have hbd : ∃ j : Fin (r + 2), ∀ i, p.2.toFun i ≠ j := hp.resolve_left hh
            Hr.toFun (p.1, ⟨walkingIso.map p.2 (altWalkingIso b (r + 1)), hbd_le p.2 hbd⟩)
        naturality := fun γ ⟨p, hp⟩ => by
          dsimp only [SubSSet.toSSet, prodSSet, stdSimplex]
          by_cases hh : (horn m k).mem p.1
          · have hh' : (horn m k).mem (p.1.comp γ) := (horn m k).closed γ hh
            rw [dif_pos hh', dif_pos hh]
            have hnat := f.naturality γ (⟨p.1, hh⟩, walkingIso.map p.2 (altWalkingIso b (r + 1)))
            simpa [prodSSet, SubSSet.toSSet, stdSimplex, walkingIso.map_comp] using hnat
          · have hbd : ∃ j : Fin (r + 2), ∀ i, p.2.toFun i ≠ j := hp.resolve_left hh
            have hbd' : ∃ j : Fin (r + 2), ∀ i, (p.2.comp γ).toFun i ≠ j :=
              let ⟨j, hj⟩ := hbd; ⟨j, fun i => hj (γ.toFun i)⟩
            by_cases hh' : (horn m k).mem (p.1.comp γ)
            · rw [dif_pos hh', dif_neg hh]
              have hEq := hHr_f ⟨p.1.comp γ, hh'⟩ ⟨walkingIso.map (p.2.comp γ) (altWalkingIso b (r + 1)), hbd_le _ hbd'⟩
              have hnat := Hr.naturality γ (p.1, ⟨walkingIso.map p.2 (altWalkingIso b (r + 1)), hbd_le p.2 hbd⟩)
              exact hEq.symm.trans (by simpa [prodSSet, SubSSet.toSSet, stdSimplex, walkingIso.map_comp] using hnat)
            · rw [dif_neg hh', dif_neg hh]
              have hnat := Hr.naturality γ (p.1, ⟨walkingIso.map p.2 (altWalkingIso b (r + 1)), hbd_le p.2 hbd⟩)
              simpa [prodSSet, SubSSet.toSSet, stdSimplex, walkingIso.map_comp] using hnat }
    have hfilt := innerHornFiltration_pushoutProduct m k hk0 hkm (r + 1)
    have hllp := isInnerAnodyne_of_filtrationTop hfilt Q (stdSimplex 0) (terminalHom Q) hQ
    obtain ⟨Hb, hHb, _⟩ := hllp baseMap (terminalHom _) (terminalHom_eq _ _)
    refine ⟨Hb, ?_, ?_⟩
    · intro q α β
      have h1 := congrArg (fun φ : SSetHom (pushoutProdSub m k (r + 1)).toSSet Q =>
        φ.toFun ⟨(α.1, β), Or.inl α.2⟩) hHb
      dsimp only [SSetHom.comp, SubSSet.incl, baseMap] at h1
      rw [dif_pos α.2] at h1
      exact h1
    · intro q α β hbd hw
      have h1 := congrArg (fun φ : SSetHom (pushoutProdSub m k (r + 1)).toSSet Q =>
        φ.toFun ⟨(α, β), Or.inr hbd⟩) hHb
      dsimp only [SSetHom.comp, SubSSet.incl, baseMap] at h1
      by_cases hh : (horn m k).mem α
      · rw [dif_pos hh] at h1
        rw [h1, ← hHr_f ⟨α, hh⟩ ⟨walkingIso.map β (altWalkingIso b (r + 1)), hw⟩]
      · rw [dif_neg hh] at h1
        exact h1
  obtain ⟨Hfalse, hHf_horn, hHf_bd⟩ := hlift_b false
  obtain ⟨Htrue, hHt_horn, hHt_bd⟩ := hlift_b true
  -- Glue `Hr`, `Hfalse`, `Htrue` on `Δ^m × sk_{r+1}(J)`
  let val : ∀ {q : Nat}, (prodSSet (stdSimplex m) (skWalkingIso (r + 1)).toSSet).obj q → Q.obj q :=
    fun {q} p =>
      if hle : numChanges p.2.1 ≤ r then
        Hr.toFun (p.1, ⟨p.2.1, hle⟩)
      else
        have heq : numChanges p.2.1 = r + 1 := Nat.le_antisymm p.2.2 (Nat.lt_of_not_le hle)
        let β := Classical.choose (factor_through_alt p.2.1 heq)
        match p.2.1.obj ⟨0, Nat.zero_lt_succ q⟩ with
        | false => Hfalse.toFun (p.1, β)
        | true => Htrue.toFun (p.1, β)
  have hval_le : ∀ {q : Nat} (α : MonoMap q m) (w : walkingIso.obj q) (hw : numChanges w ≤ r)
      (hw1 : numChanges w ≤ r + 1),
      val (α, ⟨w, hw1⟩) = Hr.toFun (α, ⟨w, hw⟩) := by
    intro q α w hw hw1
    dsimp only [val]; rw [dif_pos hw]
  have hval_alt : ∀ {q : Nat} (α : MonoMap q m) (b : Bool) (β : MonoMap q (r + 1))
      (hw1 : numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ r + 1),
      val (α, ⟨walkingIso.map β (altWalkingIso b (r + 1)), hw1⟩) =
        (match b with | false => Hfalse | true => Htrue).toFun (α, β) := by
    intro q α b β hw1
    dsimp only [val]
    by_cases hle : numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ r
    · rw [dif_pos hle]
      -- `β` cannot be surjective onto `Fin (r + 2)`, else `numChanges = r + 1`!
      have hbd : ∃ j : Fin (r + 2), ∀ i, β.toFun i ≠ j := by
        apply Classical.byContradiction; intro hsurj
        have hsurj' : ∀ j : Fin (r + 2), ∃ i, β.toFun i = j := fun j => by
          apply Classical.byContradiction; intro hno; exact hsurj ⟨j, fun i hi => hno ⟨i, hi⟩⟩
        have hnc : numChanges (walkingIso.map β (altWalkingIso b (r + 1))) = r + 1 := by
          -- Same calculation as in `alt_map_eq_imp_eq`
          have hnc_aux : ∀ (i : Nat) (hi : i ≤ q),
              numChangesPrefix (walkingIso.map β (altWalkingIso b (r + 1))).obj i hi =
                (β.toFun ⟨i, by omega⟩).val := by
            intro i
            induction i with
            | zero =>
              intro hi
              rcases hsurj' ⟨0, Nat.zero_lt_succ _⟩ with ⟨i₀, hi₀⟩
              have hm : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val ≤ (β.toFun i₀).val := β.monotone (show (⟨0, Nat.zero_lt_succ q⟩ : Fin (q + 1)) ≤ i₀ from Nat.zero_le i₀.val); rw [hi₀] at hm; dsimp only at hm
              have h0 : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val = 0 := by omega
              simp only [numChangesPrefix]; exact h0.symm
            | succ i ih =>
              intro hi
              have hprev := ih (Nat.le_of_succ_le hi)
              have hstep_le : (β.toFun ⟨i + 1, by omega⟩).val ≤ (β.toFun ⟨i, by omega⟩).val + 1 := by
                apply Classical.byContradiction; intro hgt
                have hmid_lt : (β.toFun ⟨i, by omega⟩).val + 1 < r + 2 := by
                  have := (β.toFun ⟨i + 1, by omega⟩).isLt; omega
                rcases hsurj' ⟨(β.toFun ⟨i, by omega⟩).val + 1, hmid_lt⟩ with ⟨j, hj⟩
                by_cases hji : j.val ≤ i
                · have hm : (β.toFun j).val ≤ (β.toFun ⟨i, by omega⟩).val := β.monotone (show j ≤ ⟨i, by omega⟩ from hji); rw [hj] at hm; dsimp only at hm; omega
                · have hle_j : i + 1 ≤ j.val := by omega
                  have hm : (β.toFun ⟨i + 1, by omega⟩).val ≤ (β.toFun j).val := β.monotone (show (⟨i + 1, by omega⟩ : Fin (q + 1)) ≤ j from hle_j)
                  rw [hj] at hm; dsimp only at hm; omega
              have hmono : (β.toFun ⟨i, by omega⟩).val ≤ (β.toFun ⟨i + 1, by omega⟩).val :=
                β.monotone (show (⟨i, by omega⟩ : Fin (q + 1)) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ i)
              simp only [numChangesPrefix, hprev]
              by_cases heq_β : (β.toFun ⟨i, by omega⟩).val = (β.toFun ⟨i + 1, by omega⟩).val
              · have hval : (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨i, by omega⟩ =
                    (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨i + 1, by omega⟩ := by
                  simp [walkingIso, nerve, altWalkingIso, heq_β]
                split
                · omega
                · next h => exact (h hval).elim
              · have hsucc : (β.toFun ⟨i + 1, by omega⟩).val = (β.toFun ⟨i, by omega⟩).val + 1 := by omega
                have hne_val : (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨i, by omega⟩ ≠
                    (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨i + 1, by omega⟩ := by
                  intro hcontra
                  change (if (β.toFun ⟨i, by omega⟩).val % 2 = 0 then b else !b) =
                         (if (β.toFun ⟨i + 1, by omega⟩).val % 2 = 0 then b else !b) at hcontra
                  rw [hsucc] at hcontra
                  by_cases hp : (β.toFun ⟨i, by omega⟩).val % 2 = 0
                  · have h1 : ((β.toFun ⟨i, by omega⟩).val + 1) % 2 ≠ 0 := by omega
                    rw [if_pos hp, if_neg h1] at hcontra; cases b <;> cases hcontra
                  · have h1 : ((β.toFun ⟨i, by omega⟩).val + 1) % 2 = 0 := by omega
                    rw [if_neg hp, if_pos h1] at hcontra; cases b <;> cases hcontra
                split
                · next h => exact (hne_val h).elim
                · omega
          have hq_val : (β.toFun ⟨q, Nat.lt_succ_self q⟩).val = r + 1 := by
            rcases hsurj' ⟨r + 1, Nat.lt_succ_self _⟩ with ⟨iq, hiq⟩
            have hm : (β.toFun iq).val ≤ (β.toFun ⟨q, Nat.lt_succ_self q⟩).val := β.monotone (show iq ≤ ⟨q, Nat.lt_succ_self q⟩ from Nat.le_of_lt_succ iq.isLt); rw [hiq] at hm; dsimp only at hm
            have hlt := (β.toFun ⟨q, Nat.lt_succ_self q⟩).isLt; omega
          exact (hnc_aux q (Nat.le_refl q)).trans hq_val
        omega
      cases b
      · exact (hHf_bd α β hbd hle).symm
      · exact (hHt_bd α β hbd hle).symm
    · rw [dif_neg hle]
      have heq : numChanges (walkingIso.map β (altWalkingIso b (r + 1))) = r + 1 :=
        Nat.le_antisymm hw1 (Nat.lt_of_not_le hle)
      have hspec := Classical.choose_spec (factor_through_alt (walkingIso.map β (altWalkingIso b (r + 1))) heq)
      have hsurj_β : ∀ j : Fin (r + 2), ∃ i, β.toFun i = j := by
        intro j; apply Classical.byContradiction; intro hno
        -- If `β` misses `j`, then `numChanges ≤ r`, contradicting `heq`!
        have hbd : ∃ j' : Fin (r + 2), ∀ i, β.toFun i ≠ j' := ⟨j, fun i hi => hno ⟨i, hi⟩⟩
        -- Reuse the bound from above
        have hle_r : numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ r := by
          rcases hbd with ⟨j', hj'⟩
          suffices ∀ (i : Nat) (hi : i ≤ q),
              numChangesPrefix (walkingIso.map β (altWalkingIso b (r + 1))).obj i hi ≤
                (β.toFun ⟨i, by omega⟩).val - (if j'.val < (β.toFun ⟨i, by omega⟩).val then 1 else 0) by
            have h1 := this q (Nat.le_refl q)
            have h2 := (β.toFun ⟨q, Nat.lt_succ_self q⟩).isLt
            have hne := hj' ⟨q, Nat.lt_succ_self q⟩
            change numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ _ at h1
            split at h1
            · omega
            · have : (β.toFun ⟨q, Nat.lt_succ_self q⟩).val < j'.val := by
                apply Classical.byContradiction; intro hge; exact hne (Fin.ext (by omega))
              have := j'.isLt; omega
          intro i
          induction i with
          | zero => intro _; simp [numChangesPrefix]
          | succ i ih =>
            intro hi
            have hprev := ih (Nat.le_of_succ_le hi)
            have hm := β.monotone (show (⟨i, by omega⟩ : Fin (q + 1)) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ i)
            have hne1 := hj' ⟨i, by omega⟩
            simp only [numChangesPrefix]
            split
            · rw [Nat.add_zero]; have hm' : (β.toFun ⟨i, by omega⟩).val ≤ (β.toFun ⟨i + 1, by omega⟩).val := hm; have hne1v : (β.toFun ⟨i, by omega⟩).val ≠ j'.val := fun h => hne1 (Fin.ext h); refine Nat.le_trans hprev ?_; split <;> split <;> omega
            · next hne =>
              have hlt : (β.toFun ⟨i, by omega⟩).val < (β.toFun ⟨i + 1, by omega⟩).val := by
                apply Classical.byContradiction; intro hge; exact hne (by simp [walkingIso, nerve, altWalkingIso, show (β.toFun ⟨i, by omega⟩).val = (β.toFun ⟨i + 1, by omega⟩).val by omega]; rfl)
              split at hprev
              · next hj1 => rw [if_pos (by omega)]; omega
              · next hj1 =>
                have hne2 := hj' ⟨i + 1, by omega⟩
                have hlt1 : (β.toFun ⟨i, by omega⟩).val < j'.val := by apply Classical.byContradiction; intro hge; exact hne1 (Fin.ext (by omega))
                split
                · next hj2 => omega
                · next hnj2 =>
                  have hlt2 : (β.toFun ⟨i + 1, by omega⟩).val < j'.val := by apply Classical.byContradiction; intro hge; exact hne2 (Fin.ext (by omega))
                  omega
        omega
      have hb0 : (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨0, Nat.zero_lt_succ q⟩ = b := by
        rcases hsurj_β ⟨0, Nat.zero_lt_succ _⟩ with ⟨i₀, hi₀⟩
        have hm : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val ≤ (β.toFun i₀).val := β.monotone (show (⟨0, Nat.zero_lt_succ q⟩ : Fin (q + 1)) ≤ i₀ from Nat.zero_le i₀.val); rw [hi₀] at hm; dsimp only at hm
        have h0 : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val = 0 := by omega
        change (if (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val % 2 = 0 then b else !b) = b; rw [h0]; rfl
      let β' := Classical.choose (factor_through_alt (walkingIso.map β (altWalkingIso b (r + 1))) heq)
      have hβ_eq : β' = β := by
        have h1 : walkingIso.map β' (altWalkingIso ((walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨0, Nat.zero_lt_succ q⟩) (r + 1)) =
            walkingIso.map β (altWalkingIso b (r + 1)) := hspec.1.symm
        rw [hb0] at h1
        exact alt_map_eq_imp_eq hspec.2 hsurj_β h1
      change (match (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨0, Nat.zero_lt_succ q⟩ with
        | false => Hfalse.toFun (α, β')
        | true => Htrue.toFun (α, β')) = _
      rw [hb0, hβ_eq]; cases b <;> rfl
  let Hr1 : SSetHom (prodSSet (stdSimplex m) (skWalkingIso (r + 1)).toSSet) Q :=
    { toFun := fun p => val p
      naturality := fun γ ⟨p1, ⟨w, hw⟩⟩ => by
        dsimp only [prodSSet, SubSSet.toSSet, stdSimplex]
        by_cases hle : numChanges w ≤ r
        · have hle' : numChanges (walkingIso.map γ w) ≤ r :=
            Nat.le_trans (numChanges_comp_le γ w) hle
          rw [hval_le (p1.comp γ) (walkingIso.map γ w) hle' (Nat.le_succ_of_le hle'), hval_le p1 w hle hw]
          exact Hr.naturality γ (p1, ⟨w, hle⟩)
        · have heq : numChanges w = r + 1 := Nat.le_antisymm hw (Nat.lt_of_not_le hle)
          rcases factor_through_alt w heq with ⟨β, hβ, _⟩
          have hw1' : numChanges (walkingIso.map (β.comp γ) (altWalkingIso (w.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1))) ≤ r + 1 := by
            rw [walkingIso.map_comp, ← hβ]; exact (skWalkingIso (r + 1)).closed γ hw
          have h1 := hval_alt (p1.comp γ) (w.obj ⟨0, Nat.zero_lt_succ _⟩) (β.comp γ) hw1'
          have h2 := hval_alt p1 (w.obj ⟨0, Nat.zero_lt_succ _⟩) β (hβ ▸ hw)
          have hmap_w : walkingIso.map γ w = walkingIso.map (β.comp γ) (altWalkingIso (w.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1)) :=
            (congrArg (walkingIso.map γ) hβ).trans (walkingIso.map_comp γ β _).symm
          have hpair1 : (p1.comp γ, (⟨walkingIso.map γ w, (skWalkingIso (r + 1)).closed γ hw⟩ : (skWalkingIso (r + 1)).toSSet.obj _)) =
              (p1.comp γ, ⟨walkingIso.map (β.comp γ) (altWalkingIso (w.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1)), hw1'⟩) :=
            Prod.ext rfl (Subtype.ext hmap_w)
          have hpair2 : (p1, (⟨w, hw⟩ : (skWalkingIso (r + 1)).toSSet.obj _)) =
              (p1, ⟨walkingIso.map β (altWalkingIso (w.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1)), hβ ▸ hw⟩) :=
            Prod.ext rfl (Subtype.ext hβ)
          have hlhs : val (p1.comp γ, ⟨walkingIso.map γ w, (skWalkingIso (r + 1)).closed γ hw⟩) =
              (match w.obj ⟨0, Nat.zero_lt_succ _⟩ with | false => Hfalse | true => Htrue).toFun (p1.comp γ, β.comp γ) :=
            (congrArg val hpair1).trans h1
          have hrhs : val (p1, ⟨w, hw⟩) =
              (match w.obj ⟨0, Nat.zero_lt_succ _⟩ with | false => Hfalse | true => Htrue).toFun (p1, β) :=
            (congrArg val hpair2).trans h2
          change val (p1.comp γ, ⟨walkingIso.map γ w, (skWalkingIso (r + 1)).closed γ hw⟩) = Q.map γ (val (p1, ⟨w, hw⟩))
          rw [hlhs, hrhs]
          cases w.obj ⟨0, Nat.zero_lt_succ _⟩
          · exact Hfalse.naturality γ (p1, β)
          · exact Htrue.naturality γ (p1, β) }
  refine ⟨Hr1, fun α w => hval_le α w.1 w.2 _, fun α w => ?_⟩
  by_cases hle : numChanges w.1 ≤ r
  · rw [show Hr1.toFun (α.1, w) = val (α.1, w) from rfl, hval_le α.1 w.1 hle w.2]
    exact hHr_f α ⟨w.1, hle⟩
  · have heq : numChanges w.1 = r + 1 := Nat.le_antisymm w.2 (Nat.lt_of_not_le hle)
    rcases factor_through_alt w.1 heq with ⟨β, hβ, _⟩
    have hw_eq : w = ⟨walkingIso.map β (altWalkingIso (w.1.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1)), hβ ▸ w.2⟩ :=
      Subtype.ext hβ
    have h1 := hval_alt α.1 (w.1.obj ⟨0, Nat.zero_lt_succ _⟩) β (hβ ▸ w.2)
    have hlhs : Hr1.toFun (α.1, w) = (match w.1.obj ⟨0, Nat.zero_lt_succ _⟩ with
        | false => Hfalse
        | true => Htrue).toFun (α.1, β) :=
      (congrArg (fun u => val (α.1, u)) hw_eq).trans h1
    have hrhs : f.toFun (α, w.1) = f.toFun (α, walkingIso.map β (altWalkingIso (w.1.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1))) :=
      congrArg (fun u => f.toFun (α, u)) hβ
    rw [hlhs, hrhs]
    cases w.1.obj ⟨0, Nat.zero_lt_succ _⟩
    · exact hHf_horn α β
    · exact hHt_horn α β

/-- For every quasicategory `Q`, `eval01 : Q^J → Q × Q` is an inner fibration. -/
private theorem isInnerFibration_eval01 (Q : SSet) (hQ : IsQuasicat Q) :
    IsInnerFibration (eval01 Q) := by
  intro m k hk0 hkm f g hfg
  -- Uncurry `f : Λ^m_k → Q^J` to `f_unc : Λ^m_k × J → Q`
  let f_unc : SSetHom (prodSSet (horn m k).toSSet walkingIso) Q :=
    { toFun := fun {q} p => (f.toFun p.1).toFun (MonoMap.id q, p.2)
      naturality := fun {p q} γ x => by
        dsimp only [prodSSet]
        have h1 := f.naturality γ x.1
        have h2 := congrArg (fun φ : SSetHom (prodSSet (stdSimplex p) walkingIso) Q =>
          φ.toFun (MonoMap.id p, walkingIso.map γ x.2)) h1
        rw [h2]
        have h3 := (f.toFun x.1).naturality γ (MonoMap.id q, x.2)
        rw [← h3]
        exact congrArg (f.toFun x.1).toFun (Prod.ext (MonoMap.ext fun _ => rfl) rfl) }
  -- Base `r = 0`: `sk_0(J)` consists of constant `false` and constant `true`
  have hconst_0 : ∀ {q : Nat} (w : walkingIso.obj q), numChanges w ≤ 0 →
      w = constWalkingIso (w.obj ⟨0, Nat.zero_lt_succ q⟩) q := by
    intro q w hw
    apply walkingIso_ext
    intro i
    have hle := numChangesPrefix_mono w.obj (Nat.le_of_lt_succ i.isLt) (Nat.le_refl q)
      (Nat.le_of_lt_succ i.isLt)
    have h0 : numChangesPrefix w.obj 0 (Nat.zero_le q) = numChangesPrefix w.obj i.val (Nat.le_of_lt_succ i.isLt) := by
      simp only [numChangesPrefix]
      change numChangesPrefix w.obj q (Nat.le_refl q) ≤ 0 at hw
      omega
    exact (numChangesPrefix_eq_of_const w.obj (Nat.zero_le q) (Nat.le_of_lt_succ i.isLt) (Nat.zero_le i.val) h0).symm
  let H0 : SSetHom (prodSSet (stdSimplex m) (skWalkingIso 0).toSSet) Q :=
    { toFun := fun {q} p =>
        match p.2.1.obj ⟨0, Nat.zero_lt_succ q⟩ with
        | false => (g.toFun p.1).1
        | true => (g.toFun p.1).2
      naturality := fun {p q} γ x => by
        dsimp only [prodSSet, SubSSet.toSSet]
        have hc := hconst_0 x.2.1 x.2.2
        have h0 : (walkingIso.map γ x.2.1).obj ⟨0, Nat.zero_lt_succ p⟩ = x.2.1.obj ⟨0, Nat.zero_lt_succ q⟩ := by
          conv => lhs; rw [hc]
          rfl
        rw [h0]
        cases x.2.1.obj ⟨0, Nat.zero_lt_succ q⟩
        · exact congrArg Prod.fst (g.naturality γ x.1)
        · exact congrArg Prod.snd (g.naturality γ x.1) }
  have hH0_f : ∀ {q : Nat} (α : (horn m k).toSSet.obj q) (w : (skWalkingIso 0).toSSet.obj q),
      H0.toFun (α.1, w) = f_unc.toFun (α, w.1) := by
    intro q α w
    have hc := hconst_0 w.1 w.2
    have hfg_α := congrArg (fun φ : SSetHom (horn m k).toSSet (prodSSet Q Q) => φ.toFun α) hfg
    cases hb : w.1.obj ⟨0, Nat.zero_lt_succ q⟩
    · simp only [H0, hb]
      have h1 := congrArg Prod.fst hfg_α
      dsimp only [SSetHom.comp, eval01, SubSSet.incl] at h1
      rw [← h1]
      change (f.toFun α).toFun (MonoMap.id q, constWalkingIso false q) = (f.toFun α).toFun (MonoMap.id q, w.1)
      rw [hc, hb]
    · simp only [H0, hb]
      have h2 := congrArg Prod.snd hfg_α
      dsimp only [SSetHom.comp, eval01, SubSSet.incl] at h2
      rw [← h2]
      change (f.toFun α).toFun (MonoMap.id q, constWalkingIso true q) = (f.toFun α).toFun (MonoMap.id q, w.1)
      rw [hc, hb]
  -- Countable skeletal induction using `extend_skWalkingIso`
  let State (r : Nat) :=
    { Hr : SSetHom (prodSSet (stdSimplex m) (skWalkingIso r).toSSet) Q //
      ∀ {q : Nat} (α : (horn m k).toSSet.obj q) (w : (skWalkingIso r).toSSet.obj q),
        Hr.toFun (α.1, w) = f_unc.toFun (α, w.1) }
  let stepState : ∀ r : Nat, State r → State (r + 1) := fun r s =>
    let hex := extend_skWalkingIso hQ hk0 hkm f_unc r s.1 s.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  let seq : ∀ r : Nat, State r := Nat.rec ⟨H0, hH0_f⟩ stepState
  have hseq_compat : ∀ {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) {q : Nat} (α : MonoMap q m)
      (w : walkingIso.obj q) (hw1 : numChanges w ≤ r₁),
      (seq r₂).1.toFun (α, ⟨w, Nat.le_trans hw1 hle⟩) = (seq r₁).1.toFun (α, ⟨w, hw1⟩) := by
    intro r₁ r₂ hle
    induction hle with
    | refl => intro _ _ _ _; rfl
    | @step r₂ hle' ih =>
      intro q α w hw1
      exact ((Classical.choose_spec (extend_skWalkingIso hQ hk0 hkm f_unc r₂ (seq r₂).1 (seq r₂).2)).1 α ⟨w, Nat.le_trans hw1 hle'⟩).trans (ih α w hw1)
  -- Assemble `H_unc : Δ^m × J → Q`
  let H_unc : SSetHom (prodSSet (stdSimplex m) walkingIso) Q :=
    { toFun := fun p => (seq (numChanges p.2)).1.toFun (p.1, ⟨p.2, Nat.le_refl _⟩)
      naturality := fun γ p => by
        dsimp only [prodSSet, stdSimplex]
        have hle := numChanges_comp_le γ p.2
        have h1 := hseq_compat hle (p.1.comp γ) (walkingIso.map γ p.2) (Nat.le_refl _)
        exact h1.symm.trans ((seq (numChanges p.2)).1.naturality γ (p.1, ⟨p.2, Nat.le_refl _⟩)) }
  -- Curry `H_unc` into `h : Δ^m → Q^J`
  let h : SSetHom (stdSimplex m) (expSSet walkingIso Q) :=
    { toFun := fun {q} α =>
        { toFun := fun p => H_unc.toFun (α.comp p.1, p.2)
          naturality := fun γ p => H_unc.naturality γ (α.comp p.1, p.2) }
      naturality := fun _ _ => rfl }
  refine ⟨h, ?_, ?_⟩
  · apply SSetHom.ext
    intro q α
    apply SSetHom.ext
    intro r p
    change (seq (numChanges p.2)).1.toFun (α.1.comp p.1, ⟨p.2, Nat.le_refl _⟩) = (f.toFun α).toFun p
    have h1 := (seq (numChanges p.2)).2 ⟨α.1.comp p.1, (horn m k).closed p.1 α.2⟩ ⟨p.2, Nat.le_refl _⟩
    rw [h1]
    change (f.toFun ((horn m k).toSSet.map p.1 α)).toFun (MonoMap.id r, p.2) = (f.toFun α).toFun p
    rw [f.naturality p.1 α]
    change (f.toFun α).toFun (p.1.comp (MonoMap.id r), p.2) = (f.toFun α).toFun p
    congr 1
  · apply SSetHom.ext
    intro q α
    have hnc0 : ∀ b : Bool, numChanges (constWalkingIso b q) = 0 := by
      intro b
      suffices ∀ (i : Nat) (hi : i ≤ q), numChangesPrefix (constWalkingIso b q).obj i hi = 0 from
        this q (Nat.le_refl q)
      intro i; induction i with
      | zero => intro _; rfl
      | succ i ih => intro hi; dsimp only [numChangesPrefix]; rw [ih (Nat.le_of_succ_le hi)]; change 0 + (if b = b then 0 else 1) = 0; simp
    apply Prod.ext
    · change (seq (numChanges (constWalkingIso false q))).1.toFun (α.comp (MonoMap.id q), ⟨constWalkingIso false q, _⟩) = (g.toFun α).1
      have h1 := hseq_compat (Nat.zero_le (numChanges (constWalkingIso false q)))
        (α.comp (MonoMap.id q)) (constWalkingIso false q) (Nat.le_of_eq (hnc0 false))
      rw [h1]
      change (g.toFun (α.comp (MonoMap.id q))).1 = (g.toFun α).1
      congr 1
    · change (seq (numChanges (constWalkingIso true q))).1.toFun (α.comp (MonoMap.id q), ⟨constWalkingIso true q, _⟩) = (g.toFun α).2
      have h1 := hseq_compat (Nat.zero_le (numChanges (constWalkingIso true q)))
        (α.comp (MonoMap.id q)) (constWalkingIso true q) (Nat.le_of_eq (hnc0 true))
      rw [h1]
      change (g.toFun (α.comp (MonoMap.id q))).2 = (g.toFun α).2
      congr 1

private theorem joyalHomotopic_refl {X Q : SSet} (f : SSetHom X Q) : JoyalHomotopic f f :=
  ⟨{ toFun := fun p => f.toFun p.1
     naturality := fun γ p => f.naturality γ p.1 },
   fun _ => rfl, fun _ => rfl⟩

/-- Lifting a single `JoyalHomotopic` step along an inner anodyne map `i : X → Y`. -/
private theorem lift_joyalHomotopic {X Y Q : SSet} {i : SSetHom X Y}
    (hi : IsInnerAnodyne i) (hQ : IsQuasicat Q)
    {f₁ f₂ : SSetHom Y Q} (h : JoyalHomotopic (f₁.comp i) (f₂.comp i)) :
    JoyalHomotopic f₁ f₂ := by
  rcases h with ⟨H, h0, h1⟩
  let H_curr : SSetHom X (expSSet walkingIso Q) :=
    { toFun := fun {n} x =>
        { toFun := fun p => H.toFun (X.map p.1 x, p.2)
          naturality := fun γ p => by
            have := H.naturality γ (X.map p.1 x, p.2)
            rw [← this]; congr 1; exact Prod.ext (X.map_comp γ p.1 x) rfl }
      naturality := fun {m n} α x => by
        apply SSetHom.ext; intro r p
        change H.toFun (X.map p.1 (X.map α x), p.2) = H.toFun (X.map (α.comp p.1) x, p.2)
        congr 1; exact Prod.ext (X.map_comp p.1 α x).symm rfl }
  let pairF : SSetHom Y (prodSSet Q Q) :=
    { toFun := fun y => (f₁.toFun y, f₂.toFun y)
      naturality := fun γ y => Prod.ext (f₁.naturality γ y) (f₂.naturality γ y) }
  have hsq : (eval01 Q).comp H_curr = pairF.comp i := by
    apply SSetHom.ext; intro n x
    apply Prod.ext
    · change H.toFun (X.map (MonoMap.id n) x, constWalkingIso false n) = f₁.toFun (i.toFun x)
      rw [X.map_id, h0 x]; rfl
    · change H.toFun (X.map (MonoMap.id n) x, constWalkingIso true n) = f₂.toFun (i.toFun x)
      rw [X.map_id, h1 x]; rfl
  obtain ⟨H_lift, _, hHp⟩ := hi (expSSet walkingIso Q) (prodSSet Q Q) (eval01 Q)
    (isInnerFibration_eval01 Q hQ) H_curr pairF hsq
  let H_out : SSetHom (prodSSet Y walkingIso) Q :=
    { toFun := fun {n} p => (H_lift.toFun p.1).toFun (MonoMap.id n, p.2)
      naturality := fun {m n} γ p => by
        dsimp only [prodSSet]
        have h1 := H_lift.naturality γ p.1
        have h2 := congrArg (fun φ : SSetHom (prodSSet (stdSimplex m) walkingIso) Q =>
          φ.toFun (MonoMap.id m, walkingIso.map γ p.2)) h1
        rw [h2]
        have h3 := (H_lift.toFun p.1).naturality γ (MonoMap.id n, p.2)
        rw [← h3]
        exact congrArg (H_lift.toFun p.1).toFun (Prod.ext (MonoMap.ext fun _ => rfl) rfl) }
  refine ⟨H_out, ?_, ?_⟩
  · intro n y
    exact congrArg (fun φ : SSetHom Y (prodSSet Q Q) => (φ.toFun y).1) hHp
  · intro n y
    exact congrArg (fun φ : SSetHom Y (prodSSet Q Q) => (φ.toFun y).2) hHp

/-- **Part (1)**: Every inner anodyne simplicial map is a Joyal equivalence. -/
private theorem part1_innerAnodyne_implies_joyalEquiv (X Y : SSet) (i : SSetHom X Y)
    (hi : IsInnerAnodyne i) : IsJoyalEquiv i := by
  intro Q hQ
  have hsurj : ∀ g : SSetHom X Q, ∃ f : SSetHom Y Q, f.comp i = g := fun g =>
    let ⟨f, hfi, _⟩ := hi Q (stdSimplex 0) (terminalHom Q) hQ g (terminalHom Y)
      (terminalHom_eq _ _)
    ⟨f, hfi⟩
  refine ⟨fun g => let ⟨f, hf⟩ := hsurj g; ⟨f, hf ▸ JoyalEquivRel.refl g⟩, ?_⟩
  intro f₁ f₂ hrel
  -- Induction on `JoyalEquivRel (f₁.comp i) h`
  suffices ∀ (h : SSetHom X Q), JoyalEquivRel (f₁.comp i) h →
      ∀ (f : SSetHom Y Q), f.comp i = h → JoyalEquivRel f₁ f from
    this (f₂.comp i) hrel f₂ rfl
  intro h hrel'
  induction hrel' with
  | refl =>
    intro f hfi
    have hhom : JoyalHomotopic (f₁.comp i) (f.comp i) := by
      rw [hfi]; exact joyalHomotopic_refl _
    exact JoyalEquivRel.step (JoyalEquivRel.refl f₁) (lift_joyalHomotopic hi hQ hhom)
  | @step g h _ hgh ih =>
    intro f hfi
    obtain ⟨f_mid, hf_mid⟩ := hsurj g
    have h1 := ih f_mid hf_mid
    have hhom : JoyalHomotopic (f_mid.comp i) (f.comp i) := by
      rw [hf_mid, hfi]; exact hgh
    exact JoyalEquivRel.step h1 (lift_joyalHomotopic hi hQ hhom)

/-- **Part (2)**: Finite inner-horn filtration criterion for sub-simplicial sets of a nerve. -/
private theorem part2_filtration_criterion (C : SmallCat) (X : SubSSet (nerve C))
    (h : InnerHornFiltration X (SubSSet.top (nerve C))) :
    IsMono X.incl ∧ IsInnerAnodyne X.incl ∧ IsJoyalEquiv X.incl :=
  have han : IsInnerAnodyne X.incl := isInnerAnodyne_of_filtrationTop h
  ⟨SubSSet.incl_isMono X, han, part1_innerAnodyne_implies_joyalEquiv _ _ X.incl han⟩

end InnerAnodyneToJoyalEquiv

/-! ### Section 4: Part (3) — Joyal's Spine Theorem (`segalSpine n ↪ N([n])`) -/

section SpineTheorem

private def finLt {n : Nat} (a b : Fin (n + 1)) : Prop := a.val < b.val

private instance instDecidableFinLt {n : Nat} : DecidableRel (@finLt n) :=
  fun a b => inferInstanceAs (Decidable (a.val < b.val))

private theorem finLt_trans {n : Nat} ⦃a b c : Fin (n + 1)⦄ (h1 : finLt a b) (h2 : finLt b c) :
    finLt a c := Nat.lt_trans h1 h2

private theorem finLt_irrefl {n : Nat} (a : Fin (n + 1)) : ¬ finLt a a := Nat.lt_irrefl a.val

/-- Non-degenerate core of a simplex `σ` in `N([n])`: the strictly increasing list of its vertices. -/
private def posetObj {n m : Nat} (σ : (nerve (posetCat n)).obj m) (i : Fin (m + 1)) : Fin (n + 1) :=
  σ.obj i

private def posetCore {n m : Nat} (σ : (nerve (posetCat n)).obj m) : List (Fin (n + 1)) :=
  dedupAdj ((List.finRange (m + 1)).map (posetObj σ))

private theorem posetCore_ne_nil {n m : Nat} (σ : (nerve (posetCat n)).obj m) :
    posetCore σ ≠ [] :=
  dedupAdj_ne_nil (by intro h; have hlen := congrArg List.length h; simp at hlen)

private theorem mem_posetCore {n m : Nat} (σ : (nerve (posetCat n)).obj m) (a : Fin (n + 1)) :
    a ∈ posetCore σ ↔ ∃ i : Fin (m + 1), σ.obj i = a := by
  rw [posetCore, mem_dedupAdj, List.mem_map]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi⟩⟩

private theorem isStrictChain_posetCore {n m : Nat} (σ : (nerve (posetCat n)).obj m) :
    IsStrictChain (@finLt n) (posetCore σ) := by
  have hmono : ∀ (l : List (Fin (m + 1))),
      IsStrictChain (fun i j : Fin (m + 1) => i.val < j.val) l →
      IsStrictChain (@finLt n) (dedupAdj (l.map (posetObj σ))) := by
    intro l hl
    induction l with
    | nil => trivial
    | cons i l' ih =>
      cases l' with
      | nil => trivial
      | cons j l'' =>
        simp only [List.map_cons, dedupAdj]
        split
        · exact ih hl.2
        · next hne =>
          have htail := ih hl.2
          have hij : (posetObj σ i).val < (posetObj σ j).val := by
            have hle := (σ.hom (Nat.le_of_lt hl.1)).down
            apply Classical.byContradiction; intro hge
            exact hne (Fin.ext (Nat.le_antisymm hle (Nat.le_of_not_lt hge)))
          cases hcase : dedupAdj (posetObj σ j :: l''.map (posetObj σ)) with
          | nil => exact (dedupAdj_ne_nil (List.cons_ne_nil _ _) hcase).elim
          | cons u us =>
            simp only [List.map_cons] at htail
            rw [hcase] at htail
            refine ⟨?_, htail⟩
            have hu_mem : u ∈ posetObj σ j :: l''.map (posetObj σ) :=
              (dedupAdj_sublist _).subset (hcase ▸ List.Mem.head _)
            rcases List.mem_cons.mp hu_mem with rfl | hu'
            · exact hij
            · rw [List.mem_map] at hu'
              rcases hu' with ⟨r, hr, rfl⟩
              have hjr : j.val < r.val :=
                isStrictChain_of_trans_head (lt := fun x y : Fin _ => x.val < y.val) (fun ⦃_ _ _⦄ h1 h2 => Nat.lt_trans h1 h2) hl.2 r hr
              have hle := (σ.hom (Nat.le_of_lt hjr)).down
              exact Nat.lt_of_lt_of_le hij hle
  exact hmono (List.finRange (m + 1)) (isStrictChain_finRange (m + 1))

private def chainToPosetSimplex {n : Nat} (B : List (Fin (n + 1)))
    (hB : IsStrictChain (@finLt n) B) (hne : B ≠ []) :
    (nerve (posetCat n)).obj (B.length - 1) :=
  have hlen : B.length - 1 + 1 = B.length := by
    cases B with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  { obj := fun i => B.get ⟨i.val, by omega⟩
    hom := fun {i j} hij => ⟨by
      by_cases hlt : i.val < j.val
      · exact Nat.le_of_lt (isStrictChain_get_lt finLt_trans hB hlt)
      · have heq : i.val = j.val := Nat.le_antisymm hij (Nat.le_of_not_lt hlt)
        simp [heq]⟩
    hom_id := fun _ => rfl
    hom_comp := fun _ _ => rfl }

private theorem posetCore_factor_iff {n m : Nat} {σ : (nerve (posetCat n)).obj m}
    {B : List (Fin (n + 1))} (hB : IsStrictChain (@finLt n) B) (hne : B ≠ []) :
    (∃ α : MonoMap m (B.length - 1),
      σ = (nerve (posetCat n)).map α (chainToPosetSimplex B hB hne)) ↔
    (∀ a, a ∈ posetCore σ → a ∈ B) := by
  have hlen : B.length - 1 + 1 = B.length := by
    cases B with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  constructor
  · rintro ⟨α, rfl⟩ a ha
    rw [mem_posetCore] at ha
    rcases ha with ⟨i, rfl⟩
    exact List.get_mem B ⟨(α.toFun i).val, by omega⟩
  · intro hsub
    have hex : ∀ i : Fin (m + 1), ∃ idx : Fin (B.length - 1 + 1),
        B.get ⟨idx.val, by omega⟩ = σ.obj i := by
      intro i
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (hsub _ ((mem_posetCore σ _).mpr ⟨i, rfl⟩))
      exact ⟨⟨idx.val, by omega⟩, hidx⟩
    let αFun : Fin (m + 1) → Fin (B.length - 1 + 1) := fun i => Classical.choose (hex i)
    have hαSpec : ∀ i, B.get ⟨(αFun i).val, by omega⟩ = σ.obj i :=
      fun i => Classical.choose_spec (hex i)
    have hαMono : ∀ {i j : Fin (m + 1)}, i ≤ j → αFun i ≤ αFun j := by
      intro i j hij
      apply Classical.byContradiction; intro hgt
      have hlt : (αFun j).val < (αFun i).val := Nat.lt_of_not_le hgt
      have hflt := isStrictChain_get_lt finLt_trans hB (i := ⟨(αFun j).val, by omega⟩)
        (j := ⟨(αFun i).val, by omega⟩) hlt
      rw [hαSpec j, hαSpec i] at hflt
      have hle := (σ.hom hij).down
      exact Nat.not_lt_of_ge hle hflt
    refine ⟨⟨αFun, hαMono⟩, posetNerveSimplex_ext fun i => (hαSpec i).symm⟩

private theorem chainToPosetSimplex_map_inj {n m : Nat}
    {B : List (Fin (n + 1))} (hB : IsStrictChain (@finLt n) B) (hne : B ≠ [])
    {α β : MonoMap m (B.length - 1)}
    (heq : (nerve (posetCat n)).map α (chainToPosetSimplex B hB hne) =
           (nerve (posetCat n)).map β (chainToPosetSimplex B hB hne)) :
    α = β := by
  have hlen : B.length - 1 + 1 = B.length := by
    cases B with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  apply MonoMap.ext
  intro i
  have h1 : B.get ⟨(α.toFun i).val, by omega⟩ = B.get ⟨(β.toFun i).val, by omega⟩ :=
    congrArg (fun τ => τ.obj i) heq
  exact Fin.ext (by simpa using congrArg Fin.val (isStrictChain_get_inj finLt_trans finLt_irrefl hB h1))

/-- First and last values of a list of `Fin (n + 1)` (0 if empty). -/
private def firstVal {n : Nat} : List (Fin (n + 1)) → Nat
  | [] => 0
  | a :: _ => a.val

private def lastVal {n : Nat} : List (Fin (n + 1)) → Nat
  | [] => 0
  | [a] => a.val
  | _ :: t => lastVal t

private theorem firstVal_le_mem {n : Nat} :
    ∀ {A : List (Fin (n + 1))}, IsStrictChain (@finLt n) A →
      ∀ a ∈ A, firstVal A ≤ a.val
  | [], _, _, ha => nomatch ha
  | x :: t, hA, a, ha => by
    cases ha with
    | head => exact Nat.le_refl _
    | tail _ hat => exact Nat.le_of_lt (isStrictChain_of_trans_head finLt_trans hA a hat)

private theorem mem_le_lastVal {n : Nat} :
    ∀ {A : List (Fin (n + 1))}, IsStrictChain (@finLt n) A →
      ∀ a ∈ A, a.val ≤ lastVal A
  | [], _, _, ha => nomatch ha
  | [x], _, a, ha => by
    cases ha with
    | head => exact Nat.le_refl _
    | tail _ h => cases h
  | x :: y :: t, hA, a, ha => by
    simp only [lastVal]
    cases ha with
    | head => exact Nat.le_trans (Nat.le_of_lt hA.1) (mem_le_lastVal hA.2 y (List.Mem.head _))
    | tail _ hat => exact mem_le_lastVal hA.2 a hat

private theorem firstVal_mem {n : Nat} :
    ∀ {A : List (Fin (n + 1))}, A ≠ [] → ∃ a ∈ A, a.val = firstVal A
  | [], h => (h rfl).elim
  | a :: _, _ => ⟨a, List.Mem.head _, rfl⟩

private theorem lastVal_mem {n : Nat} :
    ∀ {A : List (Fin (n + 1))}, A ≠ [] → ∃ a ∈ A, a.val = lastVal A
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.Mem.head _, rfl⟩
  | _ :: b :: t, _ =>
    let ⟨a, ha, hval⟩ := lastVal_mem (A := b :: t) (List.cons_ne_nil _ _)
    ⟨a, List.Mem.tail _ ha, hval⟩

private theorem spine_iff_span_le_one {n m : Nat} (σ : (nerve (posetCat n)).obj m) :
    (segalSpine n).mem σ ↔ lastVal (posetCore σ) ≤ firstVal (posetCore σ) + 1 := by
  have hstrict := isStrictChain_posetCore σ
  have hne := posetCore_ne_nil σ
  have h0_mem : σ.obj ⟨0, Nat.zero_lt_succ m⟩ ∈ posetCore σ := (mem_posetCore σ _).mpr ⟨⟨0, _⟩, rfl⟩
  have hm_mem : σ.obj ⟨m, Nat.lt_succ_self m⟩ ∈ posetCore σ := (mem_posetCore σ _).mpr ⟨⟨m, _⟩, rfl⟩
  have hfirst_eq : firstVal (posetCore σ) = (σ.obj ⟨0, Nat.zero_lt_succ m⟩).val := by
    apply Nat.le_antisymm
    · exact firstVal_le_mem hstrict _ h0_mem
    · rcases firstVal_mem hne with ⟨a, ha, hval⟩
      rw [← hval]
      rcases (mem_posetCore σ a).mp ha with ⟨i, rfl⟩
      exact (σ.hom (Nat.zero_le i.val)).down
  have hlast_eq : lastVal (posetCore σ) = (σ.obj ⟨m, Nat.lt_succ_self m⟩).val := by
    apply Nat.le_antisymm
    · rcases lastVal_mem hne with ⟨a, ha, hval⟩
      rw [← hval]
      rcases (mem_posetCore σ a).mp ha with ⟨i, rfl⟩
      exact (σ.hom (Nat.le_of_lt_succ i.isLt)).down
    · exact mem_le_lastVal hstrict _ hm_mem
  simp only [segalSpine, hfirst_eq, hlast_eq]

/-- Critical vertex `min(A) + 1` for a chain `A` with span `≥ 2`. -/
private def spineCrit {n : Nat} (A : List (Fin (n + 1))) : Fin (n + 1) :=
  ⟨min (firstVal A + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem spineCrit_val {n : Nat} {A : List (Fin (n + 1))} (hne : A ≠ [])
    (hspan : firstVal A + 2 ≤ lastVal A) : (spineCrit A).val = firstVal A + 1 := by
  rcases lastVal_mem hne with ⟨b, _, hb⟩
  have hblt := b.isLt
  simp only [spineCrit]
  exact Nat.min_eq_left (by omega)

/-- Rank `(lastVal A - firstVal A, A.length)` of a spine bottom chain `A`. -/
private def spineRank {n : Nat} (A : List (Fin (n + 1))) : Nat :=
  (lastVal A - firstVal A) * (n + 2) + A.length

/-- Bottom chain for the Segal spine filtration: strict chain with span `≥ 2` missing `min(A) + 1`. -/
private def IsSpineBottom (n : Nat) (A : List (Fin (n + 1))) : Prop :=
  IsStrictChain (@finLt n) A ∧ firstVal A + 2 ≤ lastVal A ∧ spineCrit A ∉ A

private def spineBottomsOrdered (n : Nat) : List (List (Fin (n + 1))) :=
  let allB := (allSublists (List.finRange (n + 1))).filter fun A =>
    decide (firstVal A + 2 ≤ lastVal A) && decide (spineCrit A ∉ A)
  let maxR := (n + 2) * (n + 2)
  (List.range maxR).flatMap fun r => allB.filter fun A => decide (spineRank A = r)

private theorem allSublists_finRange_strict {n : Nat} {A : List (Fin (n + 1))}
    (hA : A ∈ allSublists (List.finRange (n + 1))) : IsStrictChain (@finLt n) A := by
  have hsub : ∀ {α : Type} {u v : List α}, u ∈ allSublists v → u.Sublist v := by
    intro α u v huv
    induction v generalizing u with
    | nil =>
      simp only [allSublists, List.mem_singleton] at huv; subst huv; exact List.Sublist.slnil
    | cons a t ih =>
      simp only [allSublists, List.mem_append, List.mem_map] at huv
      rcases huv with h1 | ⟨u', hu', rfl⟩
      · exact List.Sublist.cons a (ih h1)
      · exact List.Sublist.cons_cons a (ih hu')
  exact isStrictChain_sublist finLt_trans (hsub hA) (isStrictChain_finRange (n + 1))

private theorem mem_spineBottomsOrdered_iff {n : Nat} (A : List (Fin (n + 1))) :
    A ∈ spineBottomsOrdered n ↔ IsSpineBottom n A := by
  simp only [spineBottomsOrdered, List.mem_flatMap, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, ⟨hmem, hspan, hnot⟩, _⟩
    exact ⟨allSublists_finRange_strict hmem, hspan, hnot⟩
  · rintro ⟨hstrict, hspan, hnot⟩
    have hsub : A.Sublist (List.finRange (n + 1)) :=
      isStrictChain_sublist_of_subset finLt_trans finLt_irrefl hstrict (isStrictChain_finRange (n + 1))
        (fun x _ => List.mem_finRange x)
    refine ⟨spineRank A, ?_, ⟨⟨mem_allSublists_of_sublist hsub, hspan, hnot⟩, rfl⟩⟩
    have hlen : A.length ≤ n + 1 := by
      have := hsub.length_le; simpa using this
    have hlast : lastVal A ≤ n := by
      cases A with
      | nil => simp [lastVal] at hspan
      | cons a t =>
        rcases lastVal_mem (List.cons_ne_nil a t) with ⟨b, _, hb⟩
        rw [← hb]; exact Nat.le_of_lt_succ b.isLt
    unfold spineRank
    have hmul : (lastVal A - firstVal A) * (n + 2) ≤ n * (n + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have hsum : n * (n + 2) + (n + 1) < (n + 2) * (n + 2) := by
      rw [Nat.add_mul]; omega
    omega

private def spineStage (n : Nat) (P : List (List (Fin (n + 1)))) :
    SubSSet (nerve (posetCat n)) where
  mem := fun σ =>
    (segalSpine n).mem σ ∨
    ∃ A ∈ P, ∀ a, a ∈ posetCore σ → a ∈ insertChain (@finLt n) (spineCrit A) A
  closed := fun {_ _} α {σ} hσ => by
    rcases hσ with hs | ⟨A, hAP, hsub⟩
    · exact Or.inl ((segalSpine n).closed α hs)
    · right
      refine ⟨A, hAP, fun a ha => hsub a ?_⟩
      rw [mem_posetCore] at ha ⊢
      rcases ha with ⟨i, rfl⟩
      exact ⟨α.toFun i, rfl⟩

private theorem firstVal_insert_spineCrit {n : Nat} {A : List (Fin (n + 1))}
    (hA : IsStrictChain (@finLt n) A) (hspan : firstVal A + 2 ≤ lastVal A) :
    firstVal (insertChain (@finLt n) (spineCrit A) A) = firstVal A := by
  cases A with
  | nil => simp [firstVal, lastVal] at hspan
  | cons a t =>
    have hc := spineCrit_val (List.cons_ne_nil a t) hspan
    simp only [insertChain, firstVal] at hc ⊢
    have hnot : ¬ finLt (spineCrit (a :: t)) a := by
      simp only [finLt, hc]; omega
    rw [if_neg hnot]

private theorem lastVal_insert_spineCrit {n : Nat} {A : List (Fin (n + 1))}
    (hA : IsStrictChain (@finLt n) A) (hspan : firstVal A + 2 ≤ lastVal A) :
    lastVal (insertChain (@finLt n) (spineCrit A) A) = lastVal A := by
  have hne : A ≠ [] := by intro h; subst h; simp [firstVal, lastVal] at hspan
  have hc := spineCrit_val hne hspan
  -- Prove directly without `hcomp` by showing `B` has same max element `lastVal A`
  have hB_strict : ∀ (L : List (Fin (n + 1))), IsStrictChain (@finLt n) L →
      ∀ (p : Fin (n + 1)), p.val < lastVal L → lastVal (insertChain (@finLt n) p L) = lastVal L := by
    intro L hL p hp
    induction L with
    | nil => simp [lastVal] at hp
    | cons a t ih =>
      cases t with
      | nil =>
        simp only [insertChain]
        split
        · rfl
        · next hnot => simp [finLt, lastVal] at hnot hp; omega
      | cons b t' =>
        simp only [insertChain]
        split
        · rfl
        · simp only [lastVal] at hp ⊢
          have := ih hL.2 hp
          cases hcase : insertChain (@finLt n) p (b :: t') with
          | nil =>
            have := (mem_insertChain (lt := @finLt n) p (b :: t') p).mpr (Or.inl rfl)
            rw [hcase] at this; cases this
          | cons u us =>
            change lastVal (a :: insertChain (@finLt n) p (b :: t')) = lastVal (b :: t')
            rw [hcase]; change lastVal (u :: us) = lastVal (b :: t'); rw [← hcase]; exact this
  exact hB_strict A hA (spineCrit A) (by rw [hc]; omega)

private theorem spineStage_singleStep {n : Nat}
    {P : List (List (Fin (n + 1)))} {A : List (Fin (n + 1))}
    (hA : IsSpineBottom n A)
    (hP_bot : ∀ A' ∈ P, IsSpineBottom n A')
    (hP_le : ∀ A' ∈ P, spineRank A' ≤ spineRank A)
    (hA_notP : A ∉ P)
    (hP_lt : ∀ A', IsSpineBottom n A' → spineRank A' < spineRank A → A' ∈ P) :
    IsSingleInnerHornStep (spineStage n P) (spineStage n (A :: P)) := by
  rcases hA with ⟨hA_strict, hA_span, hA_notcrit⟩
  have hA_ne : A ≠ [] := by intro h; subst h; simp [firstVal, lastVal] at hA_span
  have hc_val : (spineCrit A).val = firstVal A + 1 := spineCrit_val hA_ne hA_span
  have hcomp : ∀ x ∈ A, finLt x (spineCrit A) ∨ finLt (spineCrit A) x := by
    intro x hx
    have hle := firstVal_le_mem hA_strict x hx
    have hne : x ≠ spineCrit A := fun h => hA_notcrit (h ▸ hx)
    simp only [finLt, hc_val]
    by_cases h1 : x.val < firstVal A + 1
    · exact Or.inl h1
    · right
      have : x.val ≠ firstVal A + 1 := fun h => hne (Fin.ext (h.trans hc_val.symm))
      omega
  let B := insertChain (@finLt n) (spineCrit A) A
  have hB_strict : IsStrictChain (@finLt n) B := isStrictChain_insertChain _ hA_strict hcomp
  have hB_nd : B.Nodup := isStrictChain_nodup finLt_trans finLt_irrefl hB_strict
  have hB_ne : B ≠ [] := by
    intro h; have hmem : spineCrit A ∈ B := (mem_insertChain (lt := @finLt n) (spineCrit A) A (spineCrit A)).mpr (Or.inl rfl)
    rw [h] at hmem; cases hmem
  have hB_len : B.length = A.length + 1 := length_insertChain _ A
  have hc_mem : spineCrit A ∈ B := (mem_insertChain _ _ _).mpr (Or.inl rfl)
  obtain ⟨idx_c, hidx_c⟩ := List.mem_iff_get.mp hc_mem
  have hB_first : firstVal B = firstVal A := firstVal_insert_spineCrit hA_strict hA_span
  have hB_last : lastVal B = lastVal A := lastVal_insert_spineCrit hA_strict hA_span
  let kc : Fin (B.length - 1 + 1) := ⟨idx_c.val, by omega⟩
  have hkc0 : 0 < kc.val := by
    rcases firstVal_mem hA_ne with ⟨a₀, ha₀, ha₀v⟩
    obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp ((mem_insertChain (lt := @finLt n) (spineCrit A) A a₀).mpr (Or.inr ha₀))
    apply Classical.byContradiction; intro hle
    dsimp only [kc] at hle
    have h0 : idx_c.val = 0 := by omega
    by_cases heq : i₀.val = idx_c.val
    · have heq' : i₀ = idx_c := Fin.ext heq
      have : a₀ = spineCrit A := hi₀.symm.trans (by rw [heq']; exact hidx_c)
      have := congrArg Fin.val this; omega
    · have hlt : idx_c.val < i₀.val := by omega
      have hbad := isStrictChain_get_lt finLt_trans hB_strict hlt
      rw [hidx_c, hi₀] at hbad; simp only [finLt, hc_val, ha₀v] at hbad; omega
  have hkc_lt : kc.val < B.length - 1 := by
    rcases lastVal_mem hA_ne with ⟨b₀, hb₀, hb₀v⟩
    obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp ((mem_insertChain (lt := @finLt n) (spineCrit A) A b₀).mpr (Or.inr hb₀))
    apply Classical.byContradiction; intro hge
    dsimp only [kc] at hge
    have hidx_lt := idx_c.isLt
    have hlast : idx_c.val = B.length - 1 := by omega
    by_cases heq : i₀.val = idx_c.val
    · have heq' : i₀ = idx_c := Fin.ext heq
      have : b₀ = spineCrit A := hi₀.symm.trans (by rw [heq']; exact hidx_c)
      have := congrArg Fin.val this; omega
    · have hi0_lt : i₀.val < B.length := i₀.isLt
      have hlt : i₀.val < idx_c.val := by omega
      have hbad := isStrictChain_get_lt finLt_trans hB_strict hlt
      rw [hi₀, hidx_c] at hbad; simp only [finLt, hc_val, hb₀v] at hbad; omega
  let σ := chainToPosetSimplex B hB_strict hB_ne
  refine ⟨B.length - 1, kc, hkc0, hkc_lt, σ, ?_, ?_, ?_⟩
  · intro q α
    constructor
    · intro hmem
      apply Classical.byContradiction; intro hnh
      have hA_sub : ∀ a ∈ A, a ∈ posetCore ((nerve (posetCat n)).map α σ) := by
        intro a haA
        obtain ⟨ia, hia⟩ := List.mem_iff_get.mp ((mem_insertChain (lt := @finLt n) (spineCrit A) A a).mpr (Or.inr haA))
        have hia_lt : ia.val < B.length := ia.isLt
        have hia_ne : (⟨ia.val, by omega⟩ : Fin (B.length - 1 + 1)) ≠ kc := by
          intro heq
          have : ia = idx_c := Fin.ext (by simpa [kc] using congrArg Fin.val heq)
          rw [this, hidx_c] at hia; exact hA_notcrit (hia ▸ haA)
        have hhit : ∃ i : Fin (q + 1), α.toFun i = ⟨ia.val, by omega⟩ := by
          apply Classical.byContradiction; intro hno; exact hnh ⟨⟨ia.val, by omega⟩, hia_ne, fun i hi => hno ⟨i, hi⟩⟩
        rcases hhit with ⟨i, hi⟩
        rw [mem_posetCore]; refine ⟨i, ?_⟩
        have hfin_eq : (⟨(α.toFun i).val, by omega⟩ : Fin B.length) = ia :=
          Fin.ext (by simpa using congrArg Fin.val hi)
        change B.get ⟨(α.toFun i).val, by omega⟩ = a
        rw [hfin_eq]; exact hia
      rcases hmem with hs | ⟨A', hA'P, hsub'⟩
      · rw [spine_iff_span_le_one] at hs
        rcases firstVal_mem hA_ne with ⟨a₀, ha₀, ha₀v⟩
        rcases lastVal_mem hA_ne with ⟨b₀, hb₀, hb₀v⟩
        have h1 := firstVal_le_mem (isStrictChain_posetCore _) a₀ (hA_sub a₀ ha₀)
        have h2 := mem_le_lastVal (isStrictChain_posetCore _) b₀ (hA_sub b₀ hb₀)
        omega
      · rcases hP_bot A' hA'P with ⟨hA'_strict, hA'_span, hA'_notcrit⟩
        have hA'_ne : A' ≠ [] := by intro h; subst h; simp [firstVal, lastVal] at hA'_span
        have hcomp' : ∀ x ∈ A', finLt x (spineCrit A') ∨ finLt (spineCrit A') x := by
          intro x hx
          have hle := firstVal_le_mem hA'_strict x hx
          have hne : x ≠ spineCrit A' := fun h => hA'_notcrit (h ▸ hx)
          simp only [finLt, spineCrit_val hA'_ne hA'_span]
          by_cases h1 : x.val < firstVal A' + 1
          · exact Or.inl h1
          · right; have : x.val ≠ firstVal A' + 1 := fun h => hne (Fin.ext (h.trans (spineCrit_val hA'_ne hA'_span).symm)); omega
        let B' := insertChain (@finLt n) (spineCrit A') A'
        have hB'_strict := isStrictChain_insertChain _ hA'_strict hcomp'
        have hA_sub_B' : ∀ a ∈ A, a ∈ B' := fun a ha => hsub' a (hA_sub a ha)
        have hsublist : A.Sublist B' := isStrictChain_sublist_of_subset finLt_trans finLt_irrefl hA_strict hB'_strict hA_sub_B'
        have hB'_first := firstVal_insert_spineCrit hA'_strict hA'_span
        have hB'_last := lastVal_insert_spineCrit hA'_strict hA'_span
        rcases firstVal_mem hA_ne with ⟨a₀, ha₀, ha₀v⟩
        rcases lastVal_mem hA_ne with ⟨b₀, hb₀, hb₀v⟩
        have hfirst_le : firstVal A' ≤ firstVal A := by
          rw [← hB'_first, ← ha₀v]; exact firstVal_le_mem hB'_strict a₀ (hA_sub_B' a₀ ha₀)
        have hlast_le : lastVal A ≤ lastVal A' := by
          rw [← hB'_last, ← hb₀v]; exact mem_le_lastVal hB'_strict b₀ (hA_sub_B' b₀ hb₀)
        have hspan_le : lastVal A - firstVal A ≤ lastVal A' - firstVal A' := by omega
        have hrank_le : spineRank A' ≤ spineRank A := hP_le A' hA'P
        have hA'_len_le : A'.length ≤ n + 1 := by
          have := (isStrictChain_sublist_of_subset finLt_trans finLt_irrefl hA'_strict (isStrictChain_finRange (n + 1)) (fun x _ => List.mem_finRange x)).length_le
          simpa using this
        have hA_len_le : A.length ≤ n + 1 := by
          have := (isStrictChain_sublist_of_subset finLt_trans finLt_irrefl hA_strict (isStrictChain_finRange (n + 1)) (fun x _ => List.mem_finRange x)).length_le
          simpa using this
        have hspan_eq : lastVal A' - firstVal A' = lastVal A - firstVal A := by
          unfold spineRank at hrank_le
          apply Classical.byContradiction; intro hne
          have hlt : lastVal A - firstVal A + 1 ≤ lastVal A' - firstVal A' := by omega
          have hmul := Nat.mul_le_mul_right (n + 2) hlt
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        have hfirst_eq : firstVal A' = firstVal A := by omega
        have hcr_eq : spineCrit A' = spineCrit A := by simp only [spineCrit, hfirst_eq]
        have hlen_le : A'.length ≤ A.length := by
          unfold spineRank at hrank_le; rw [hspan_eq] at hrank_le; omega
        have hsub_A' : ∀ a ∈ A, a ∈ A' := fun a ha =>
          ((mem_insertChain _ _ _).mp (hA_sub_B' a ha)).resolve_left (fun h => hA_notcrit (hcr_eq ▸ h ▸ ha))
        have hsublist' := isStrictChain_sublist_of_subset finLt_trans finLt_irrefl hA_strict hA'_strict hsub_A'
        have heq_len : A.length = A'.length := Nat.le_antisymm hsublist'.length_le hlen_le
        have heqA : A = A' := List.Sublist.eq_of_length hsublist' heq_len
        exact hA_notP (heqA ▸ hA'P)
    · -- Conversely, `α ∈ horn (B.length - 1) kc` implies `map α σ ∈ spineStage P`
      rintro ⟨j, hjkc, hmiss⟩
      let v := B.get ⟨j.val, by omega⟩
      have hv_ne : v ≠ spineCrit A := by
        intro heq
        have hfin := isStrictChain_get_inj finLt_trans finLt_irrefl hB_strict (heq.trans hidx_c.symm)
        exact hjkc (Fin.ext (by simpa [kc] using congrArg Fin.val hfin))
      have hv_mem : v ∈ B := List.get_mem B _
      let C := eraseOne v B
      have hC_strict := isStrictChain_sublist finLt_trans (eraseOne_sublist v B) hB_strict
      have hC_nd := isStrictChain_nodup finLt_trans finLt_irrefl hC_strict
      have hC_len : C.length = A.length := by have hlenC : C.length + 1 = B.length := length_eraseOne_of_mem hv_mem; omega
      have hcore_sub_C : ∀ a, a ∈ posetCore ((nerve (posetCat n)).map α σ) → a ∈ C := by
        intro a ha
        rw [mem_posetCore] at ha; rcases ha with ⟨i, rfl⟩
        refine (mem_eraseOne_of_nodup hB_nd).mpr ⟨List.get_mem B _, fun heq => ?_⟩
        exact hmiss i (Fin.ext (by simpa using congrArg Fin.val (isStrictChain_get_inj finLt_trans finLt_irrefl hB_strict heq)))
      by_cases hC_span : firstVal C + 2 ≤ lastVal C
      · have hC_ne : C ≠ [] := by intro h; rw [h] at hC_span; simp [firstVal, lastVal] at hC_span
        have hC_first_ge : firstVal A ≤ firstVal C := by
          rcases firstVal_mem hC_ne with ⟨a, ha, hav⟩
          rw [← hav, ← hB_first]
          exact firstVal_le_mem hB_strict a ((mem_eraseOne_of_nodup hB_nd).mp ha).1
        have hC_last_le : lastVal C ≤ lastVal A := by
          rcases lastVal_mem hC_ne with ⟨b, hb, hbv⟩
          rw [← hbv, ← hB_last]
          exact mem_le_lastVal hB_strict b ((mem_eraseOne_of_nodup hB_nd).mp hb).1
        by_cases hspan_lt : lastVal C - firstVal C < lastVal A - firstVal A
        · -- Strictly smaller span! Either `spineCrit C ∈ C` or `spineCrit C ∉ C`
          by_cases hcrC : spineCrit C ∈ C
          · let C' := eraseOne (spineCrit C) C
            have hC'_strict := isStrictChain_sublist finLt_trans (eraseOne_sublist (spineCrit C) C) hC_strict
            have hC'_len : C'.length + 1 = C.length := length_eraseOne_of_mem hcrC
            have hcC := spineCrit_val hC_ne hC_span
            have hC'_first : firstVal C' = firstVal C := by
              rcases firstVal_mem hC_ne with ⟨a, ha, hav⟩
              have ha' : a ∈ C' := (mem_eraseOne_of_nodup hC_nd).mpr ⟨ha, fun h => by have := congrArg Fin.val h; omega⟩
              have hC'_ne : C' ≠ [] := fun h => by rw [h] at ha'; cases ha'
              apply Nat.le_antisymm
              · rw [← hav]; exact firstVal_le_mem hC'_strict a ha'
              · rcases firstVal_mem hC'_ne with ⟨x, hx, hxv⟩
                rw [← hxv]; exact firstVal_le_mem hC_strict x ((mem_eraseOne_of_nodup hC_nd).mp hx).1
            have hC'_last : lastVal C' = lastVal C := by
              rcases lastVal_mem hC_ne with ⟨b, hb, hbv⟩
              have hb' : b ∈ C' := (mem_eraseOne_of_nodup hC_nd).mpr ⟨hb, fun h => by have := congrArg Fin.val h; omega⟩
              have hC'_ne : C' ≠ [] := fun h => by rw [h] at hb'; cases hb'
              apply Nat.le_antisymm
              · rcases lastVal_mem hC'_ne with ⟨x, hx, hxv⟩
                rw [← hxv]; exact mem_le_lastVal hC_strict x ((mem_eraseOne_of_nodup hC_nd).mp hx).1
              · rw [← hbv]; exact mem_le_lastVal hC'_strict b hb'
            have hcr_eq : spineCrit C' = spineCrit C := by simp only [spineCrit, hC'_first]
            have hC'_notcr : spineCrit C' ∉ C' := by
              rw [hcr_eq]; intro hm; exact ((mem_eraseOne_of_nodup hC_nd).mp hm).2 rfl
            have hC'_bot : IsSpineBottom n C' := ⟨hC'_strict, by rw [hC'_first, hC'_last]; exact hC_span, hC'_notcr⟩
            have hC'_rank : spineRank C' < spineRank A := by
              unfold spineRank; rw [hC'_first, hC'_last]
              have hmul : (lastVal C - firstVal C + 1) * (n + 2) ≤ (lastVal A - firstVal A) * (n + 2) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hmul
              have hlen_le : C'.length ≤ n + 1 := by
                have := (isStrictChain_sublist_of_subset finLt_trans finLt_irrefl hC'_strict (isStrictChain_finRange (n + 1)) (fun x _ => List.mem_finRange x)).length_le
                simpa using this
              omega
            have hC'_memP := hP_lt C' hC'_bot hC'_rank
            have hC_eq_ins : C = insertChain (@finLt n) (spineCrit C') C' := by
              have hC'_ne : C' ≠ [] := by intro h; rw [h] at hC'_bot; simp [IsSpineBottom, firstVal, lastVal] at hC'_bot
              have hcomp' : ∀ x ∈ C', finLt x (spineCrit C') ∨ finLt (spineCrit C') x := by
                intro x hx
                have hle := firstVal_le_mem hC'_strict x hx
                have hne : x ≠ spineCrit C' := fun h => hC'_notcr (h ▸ hx)
                simp only [finLt, spineCrit_val hC'_ne hC'_bot.2.1]
                by_cases h1 : x.val < firstVal C' + 1
                · exact Or.inl h1
                · right; have : x.val ≠ firstVal C' + 1 := fun h => hne (Fin.ext (h.trans (spineCrit_val hC'_ne hC'_bot.2.1).symm)); omega
              apply isStrictChain_eq_of_subset finLt_trans finLt_irrefl hC_strict
                (isStrictChain_insertChain _ hC'_strict hcomp')
              intro x; rw [mem_insertChain, hcr_eq, mem_eraseOne_of_nodup hC_nd]
              constructor
              · intro hx; by_cases hxc : x = spineCrit C
                · exact Or.inl hxc
                · exact Or.inr ⟨hx, hxc⟩
              · rintro (rfl | ⟨hx, _⟩)
                · exact hcrC
                · exact hx
            right; refine ⟨C', hC'_memP, fun a ha => ?_⟩
            rw [← hC_eq_ins]; exact hcore_sub_C a ha
          · have hC_rank : spineRank C < spineRank A := by
              unfold spineRank; rw [hC_len]
              have hmul : (lastVal C - firstVal C + 1) * (n + 2) ≤ (lastVal A - firstVal A) * (n + 2) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hmul; omega
            right
            exact ⟨C, hP_lt C ⟨hC_strict, hC_span, hcrC⟩ hC_rank,
              fun a ha => (mem_insertChain _ _ _).mpr (Or.inr (hcore_sub_C a ha))⟩
        · -- Same span: `firstVal C = firstVal A` and `lastVal C = lastVal A`, and `spineCrit A ∈ C`!
          have hfirst_eq : firstVal C = firstVal A := by omega
          have hlast_eq : lastVal C = lastVal A := by omega
          have hcrC : spineCrit C ∈ C := by
            have heq : spineCrit C = spineCrit A := by simp only [spineCrit, hfirst_eq]
            rw [heq]; exact (mem_eraseOne_of_nodup hB_nd).mpr ⟨hc_mem, hv_ne.symm⟩
          let C' := eraseOne (spineCrit C) C
          have hC'_strict := isStrictChain_sublist finLt_trans (eraseOne_sublist (spineCrit C) C) hC_strict
          have hC'_len : C'.length + 1 = C.length := length_eraseOne_of_mem hcrC
          have hcC := spineCrit_val hC_ne hC_span
          have hC'_first : firstVal C' = firstVal C := by
            rcases firstVal_mem hC_ne with ⟨a, ha, hav⟩
            have ha' : a ∈ C' := (mem_eraseOne_of_nodup hC_nd).mpr ⟨ha, fun h => by have := congrArg Fin.val h; omega⟩
            have hC'_ne : C' ≠ [] := fun h => by rw [h] at ha'; cases ha'
            apply Nat.le_antisymm
            · rw [← hav]; exact firstVal_le_mem hC'_strict a ha'
            · rcases firstVal_mem hC'_ne with ⟨x, hx, hxv⟩
              rw [← hxv]; exact firstVal_le_mem hC_strict x ((mem_eraseOne_of_nodup hC_nd).mp hx).1
          have hC'_last : lastVal C' = lastVal C := by
            rcases lastVal_mem hC_ne with ⟨b, hb, hbv⟩
            have hb' : b ∈ C' := (mem_eraseOne_of_nodup hC_nd).mpr ⟨hb, fun h => by have := congrArg Fin.val h; omega⟩
            have hC'_ne : C' ≠ [] := fun h => by rw [h] at hb'; cases hb'
            apply Nat.le_antisymm
            · rcases lastVal_mem hC'_ne with ⟨x, hx, hxv⟩
              rw [← hxv]; exact mem_le_lastVal hC_strict x ((mem_eraseOne_of_nodup hC_nd).mp hx).1
            · rw [← hbv]; exact mem_le_lastVal hC'_strict b hb'
          have hcr_eq : spineCrit C' = spineCrit C := by simp only [spineCrit, hC'_first]
          have hC'_notcr : spineCrit C' ∉ C' := by
            rw [hcr_eq]; intro hm; exact ((mem_eraseOne_of_nodup hC_nd).mp hm).2 rfl
          have hC'_bot : IsSpineBottom n C' := ⟨hC'_strict, by rw [hC'_first, hC'_last]; exact hC_span, hC'_notcr⟩
          have hC'_rank : spineRank C' < spineRank A := by
            unfold spineRank; rw [hC'_first, hC'_last, hfirst_eq, hlast_eq]; omega
          have hC'_memP := hP_lt C' hC'_bot hC'_rank
          have hC_eq_ins : C = insertChain (@finLt n) (spineCrit C') C' := by
            have hC'_ne : C' ≠ [] := by intro h; rw [h] at hC'_bot; simp [IsSpineBottom, firstVal, lastVal] at hC'_bot
            have hcomp' : ∀ x ∈ C', finLt x (spineCrit C') ∨ finLt (spineCrit C') x := by
              intro x hx
              have hle := firstVal_le_mem hC'_strict x hx
              have hne : x ≠ spineCrit C' := fun h => hC'_notcr (h ▸ hx)
              simp only [finLt, spineCrit_val hC'_ne hC'_bot.2.1]
              by_cases h1 : x.val < firstVal C' + 1
              · exact Or.inl h1
              · right; have : x.val ≠ firstVal C' + 1 := fun h => hne (Fin.ext (h.trans (spineCrit_val hC'_ne hC'_bot.2.1).symm)); omega
            apply isStrictChain_eq_of_subset finLt_trans finLt_irrefl hC_strict
              (isStrictChain_insertChain _ hC'_strict hcomp')
            intro x; rw [mem_insertChain, hcr_eq, mem_eraseOne_of_nodup hC_nd]
            constructor
            · intro hx; by_cases hxc : x = spineCrit C
              · exact Or.inl hxc
              · exact Or.inr ⟨hx, hxc⟩
            · rintro (rfl | ⟨hx, _⟩)
              · exact hcrC
              · exact hx
          right; refine ⟨C', hC'_memP, fun a ha => ?_⟩
          rw [← hC_eq_ins]; exact hcore_sub_C a ha
      · -- `C` has span `≤ 1`, so `map α σ ∈ segalSpine n`!
        left
        rw [spine_iff_span_le_one]
        rcases firstVal_mem (posetCore_ne_nil ((nerve (posetCat n)).map α σ)) with ⟨a₀, ha₀, ha₀v⟩
        rcases lastVal_mem (posetCore_ne_nil ((nerve (posetCat n)).map α σ)) with ⟨b₀, hb₀, hb₀v⟩
        have h1 : firstVal C ≤ a₀.val := firstVal_le_mem hC_strict a₀ (hcore_sub_C a₀ ha₀)
        have h2 : b₀.val ≤ lastVal C := mem_le_lastVal hC_strict b₀ (hcore_sub_C b₀ hb₀)
        omega
  · intro q α β _ _ heq
    exact chainToPosetSimplex_map_inj hB_strict hB_ne heq
  · intro q τ
    simp only [spineStage, List.mem_cons]
    constructor
    · rintro (hs | ⟨A', rfl | hA'P, hsub⟩)
      · exact Or.inl (Or.inl hs)
      · exact Or.inr ((posetCore_factor_iff hB_strict hB_ne).mpr hsub)
      · exact Or.inl (Or.inr ⟨A', hA'P, hsub⟩)
    · rintro ((hs | ⟨A', hA'P, hsub⟩) | ⟨α, rfl⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨A', Or.inr hA'P, hsub⟩
      · exact Or.inr ⟨A, Or.inl rfl, (posetCore_factor_iff hB_strict hB_ne).mp ⟨α, rfl⟩⟩

private theorem spineBottomsOrdered_nodup (n : Nat) : (spineBottomsOrdered n).Nodup := by
  have hsub_nd : ∀ {α : Type} {l : List α}, l.Nodup → (allSublists l).Nodup := by
    intro α l hl
    induction l with
    | nil => simp [allSublists]
    | cons a t ih =>
      have ⟨ha, ht⟩ := List.nodup_cons.mp hl
      simp only [allSublists]
      apply List.nodup_append.mpr
      refine ⟨ih ht, List.Pairwise.map (a :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) (ih ht), ?_⟩
      intro x hx y hy heq; subst heq
      simp only [List.mem_map] at hy; rcases hy with ⟨z, _, rfl⟩
      have hsub_t : ∀ {u v : List α}, u ∈ allSublists v → ∀ w ∈ u, w ∈ v := by
        intro u v huv
        induction v generalizing u with
        | nil => simp only [allSublists, List.mem_singleton] at huv; subst huv; intro _ hw; cases hw
        | cons b bs ihb =>
          simp only [allSublists, List.mem_append, List.mem_map] at huv
          rcases huv with h1 | ⟨u', hu', rfl⟩
          · intro w hw; exact List.Mem.tail b (ihb h1 w hw)
          · intro w hw; cases hw with | head => exact List.Mem.head _ | tail _ hw' => exact List.Mem.tail b (ihb hu' w hw')
      exact ha (hsub_t hx a (List.Mem.head _))
  let allB := (allSublists (List.finRange (n + 1))).filter fun A =>
    decide (firstVal A + 2 ≤ lastVal A) && decide (spineCrit A ∉ A)
  have hallB_nd : allB.Nodup := (hsub_nd (List.nodup_finRange (n + 1))).filter _
  have hflat : ∀ (rs : List Nat), rs.Nodup →
      (rs.flatMap fun r => allB.filter fun A => decide (spineRank A = r)).Nodup := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r rs' ih =>
      have ⟨hr, hrs'⟩ := List.nodup_cons.mp hrs
      simp only [List.flatMap_cons]
      apply List.nodup_append.mpr
      refine ⟨hallB_nd.filter _, ih hrs', ?_⟩
      intro x hx y hy heq; subst heq
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hy
      rcases hy with ⟨r', hr', _, hr'eq⟩
      exact hr (hx.2.symm.trans hr'eq ▸ hr')
  exact hflat (List.range ((n + 2) * (n + 2))) List.nodup_range

private theorem spineBottomsOrdered_sorted (n : Nat) :
    ∀ {L₁ L₂ : List (List (Fin (n + 1)))} {A : List (Fin (n + 1))},
      spineBottomsOrdered n = L₁ ++ A :: L₂ →
      (∀ A' ∈ L₁, spineRank A' ≤ spineRank A) ∧
      (∀ A' ∈ L₂, spineRank A ≤ spineRank A') := by
  have hmono : ∀ (M : Nat) (allB : List (List (Fin (n + 1)))),
      (List.range M).flatMap (fun r => allB.filter fun A => decide (spineRank A = r)) |>.Pairwise
        (fun A₁ A₂ => spineRank A₁ ≤ spineRank A₂) := by
    intro M allB
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      apply List.pairwise_append.mpr
      refine ⟨ih, ?_, ?_⟩
      · apply List.pairwise_iff_getElem.mpr
        intro i j hi hj _
        have h1 := (List.mem_filter.mp (List.getElem_mem hi)).2
        have h2 := (List.mem_filter.mp (List.getElem_mem hj)).2
        simp only [decide_eq_true_eq] at h1 h2; omega
      · intro x hx y hy
        simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq] at hx hy
        rcases hx with ⟨r, hr, _, hrx⟩; omega
  intro L₁ L₂ A heq
  have hpw := hmono ((n + 2) * (n + 2))
    ((allSublists (List.finRange (n + 1))).filter fun A =>
      decide (firstVal A + 2 ≤ lastVal A) && decide (spineCrit A ∉ A))
  change List.Pairwise (fun A₁ A₂ => spineRank A₁ ≤ spineRank A₂) (spineBottomsOrdered n) at hpw
  rw [heq, List.pairwise_append] at hpw
  refine ⟨fun A' hA' => hpw.2.2 A' hA' A (List.Mem.head _),
          fun A' hA' => (List.pairwise_cons.mp hpw.2.1).1 A' hA'⟩

/-- **Part (3)**: Joyal's Spine Theorem for all `n ≥ 1`. -/
private theorem part3_segalSpine (n : Nat) (_ : 1 ≤ n) :
    InnerHornFiltration (segalSpine n) (SubSSet.top (nerve (posetCat n))) ∧
    IsInnerAnodyne (segalSpine n).incl ∧
    IsJoyalEquiv (segalSpine n).incl := by
  let L := spineBottomsOrdered n
  have hwalk : ∀ (P R : List (List (Fin (n + 1)))),
      L = P.reverse ++ R →
      InnerHornFiltration (spineStage n P) (spineStage n (R.reverse ++ P)) := by
    intro P R
    induction R generalizing P with
    | nil => intro _; simp; exact InnerHornFiltration.refl _
    | cons A R' ih =>
      intro hsplit
      have hnd : L.Nodup := spineBottomsOrdered_nodup n
      have hsort := spineBottomsOrdered_sorted n hsplit
      have hA_bot := (mem_spineBottomsOrdered_iff A).mp (show A ∈ L by rw [hsplit]; simp)
      have hP_bot : ∀ A' ∈ P, IsSpineBottom n A' := fun A' hA' =>
        (mem_spineBottomsOrdered_iff A').mp (show A' ∈ L by rw [hsplit]; simp [hA'])
      have hP_le : ∀ A' ∈ P, spineRank A' ≤ spineRank A := fun A' hA' =>
        hsort.1 A' (List.mem_reverse.mpr hA')
      have hA_notP : A ∉ P := by
        intro hAP; rw [hsplit, List.nodup_append] at hnd
        exact hnd.2.2 A (List.mem_reverse.mpr hAP) A (List.Mem.head _) rfl
      have hP_lt : ∀ A', IsSpineBottom n A' → spineRank A' < spineRank A → A' ∈ P := by
        intro A' hA' hlt
        have hmemL : A' ∈ L := (mem_spineBottomsOrdered_iff A').mpr hA'
        rw [hsplit, List.mem_append, List.mem_cons] at hmemL
        rcases hmemL with h1 | rfl | h2
        · exact List.mem_reverse.mp h1
        · exact (Nat.lt_irrefl _ hlt).elim
        · have := hsort.2 A' h2; omega
      have hstep := spineStage_singleStep hA_bot hP_bot hP_le hA_notP hP_lt
      have hnext := ih (A :: P) (by rw [hsplit]; simp [List.append_assoc])
      rw [show (A :: R').reverse ++ P = R'.reverse ++ (A :: P) by simp [List.reverse_cons, List.append_assoc]]
      exact filtration_trans (InnerHornFiltration.step (InnerHornFiltration.refl _) hstep) hnext
  have hfull := hwalk [] L (by simp)
  have hbase : spineStage n [] = segalSpine n := by
    apply SubSSet.ext; intro q σ; simp [spineStage]
  have htop : spineStage n (L.reverse ++ []) = SubSSet.top (nerve (posetCat n)) := by
    apply SubSSet.ext; intro q σ
    simp only [spineStage, SubSSet.top, iff_true, List.append_nil, List.mem_reverse]
    by_cases hs : (segalSpine n).mem σ
    · exact Or.inl hs
    · right
      rw [spine_iff_span_le_one] at hs
      have hspan : firstVal (posetCore σ) + 2 ≤ lastVal (posetCore σ) := by omega
      have hstrict := isStrictChain_posetCore σ
      have hnd := isStrictChain_nodup finLt_trans finLt_irrefl hstrict
      have hne := posetCore_ne_nil σ
      by_cases hcr : spineCrit (posetCore σ) ∈ posetCore σ
      · let A := eraseOne (spineCrit (posetCore σ)) (posetCore σ)
        have hA_strict := isStrictChain_sublist finLt_trans (eraseOne_sublist (spineCrit (posetCore σ)) (posetCore σ)) hstrict
        have hc_val := spineCrit_val hne hspan
        have hA_first : firstVal A = firstVal (posetCore σ) := by
          rcases firstVal_mem hne with ⟨a, ha, hav⟩
          have ha' : a ∈ A := (mem_eraseOne_of_nodup hnd).mpr ⟨ha, fun h => by have := congrArg Fin.val h; omega⟩
          have hA_ne : A ≠ [] := fun h => by rw [h] at ha'; cases ha'
          apply Nat.le_antisymm
          · rw [← hav]; exact firstVal_le_mem hA_strict a ha'
          · rcases firstVal_mem hA_ne with ⟨x, hx, hxv⟩
            rw [← hxv]; exact firstVal_le_mem hstrict x ((mem_eraseOne_of_nodup hnd).mp hx).1
        have hA_last : lastVal A = lastVal (posetCore σ) := by
          rcases lastVal_mem hne with ⟨b, hb, hbv⟩
          have hb' : b ∈ A := (mem_eraseOne_of_nodup hnd).mpr ⟨hb, fun h => by have := congrArg Fin.val h; omega⟩
          have hA_ne : A ≠ [] := fun h => by rw [h] at hb'; cases hb'
          apply Nat.le_antisymm
          · rcases lastVal_mem hA_ne with ⟨x, hx, hxv⟩
            rw [← hxv]; exact mem_le_lastVal hstrict x ((mem_eraseOne_of_nodup hnd).mp hx).1
          · rw [← hbv]; exact mem_le_lastVal hA_strict b hb'
        have hcr_eq : spineCrit A = spineCrit (posetCore σ) := by simp only [spineCrit, hA_first]
        have hA_notcr : spineCrit A ∉ A := by
          rw [hcr_eq]; intro hm; exact ((mem_eraseOne_of_nodup hnd).mp hm).2 rfl
        refine ⟨A, (mem_spineBottomsOrdered_iff A).mpr ⟨hA_strict, by rw [hA_first, hA_last]; exact hspan, hA_notcr⟩,
          fun a ha => ?_⟩
        rw [mem_insertChain, hcr_eq, mem_eraseOne_of_nodup hnd]
        by_cases hac : a = spineCrit (posetCore σ)
        · exact Or.inl hac
        · exact Or.inr ⟨ha, hac⟩
      · refine ⟨posetCore σ, (mem_spineBottomsOrdered_iff _).mpr ⟨hstrict, hspan, hcr⟩,
          fun a ha => (mem_insertChain _ _ _).mpr (Or.inr ha)⟩
  rw [hbase, htop] at hfull
  have han := isInnerAnodyne_of_filtrationTop hfull
  exact ⟨hfull, han, part1_innerAnodyne_implies_joyalEquiv _ _ _ han⟩

end SpineTheorem

/-! ### Section 5: Part (4) — Sharp Failure of the `π₀` / Homotopy-Category Condition Alone (`∂Δ³ ↪ N([3])`) -/

section Boundary3Obstruction

/-- Symmetric normalized `ℤ/2`-valued 2-cocycles on `Fin (n + 1)`. -/
private structure Cocycle2 (n : Nat) where
  val : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Bool
  symm12 : ∀ i j k, val i j k = val j i k
  symm23 : ∀ i j k, val i j k = val i k j
  deg : ∀ i j, val i i j = false
  cocycle : ∀ i j k l, xor (xor (val j k l) (val i k l)) (xor (val i j l) (val i j k)) = false

private theorem Cocycle2.ext {n : Nat} {c₁ c₂ : Cocycle2 n}
    (h : ∀ i j k, c₁.val i j k = c₂.val i j k) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; funext i j k; exact h i j k

private theorem Cocycle2.deg_of_eq {n : Nat} (c : Cocycle2 n) {i j k : Fin (n + 1)}
    (h : i = j ∨ j = k ∨ i = k) : c.val i j k = false := by
  rcases h with rfl | rfl | rfl
  · exact c.deg _ _
  · rw [c.symm12, c.symm23, c.symm12]; exact c.deg _ _
  · rw [c.symm23]; exact c.deg _ _

/-- Eilenberg–MacLane simplicial set `K(ℤ/2, 2)`. -/
private def KZ2_2 : SSet where
  obj := Cocycle2
  map := fun α c =>
    { val := fun i j k => c.val (α.toFun i) (α.toFun j) (α.toFun k)
      symm12 := fun i j k => c.symm12 _ _ _
      symm23 := fun i j k => c.symm23 _ _ _
      deg := fun i j => c.deg _ _
      cocycle := fun i j k l => c.cocycle _ _ _ _ }
  map_id := fun c => by cases c; rfl
  map_comp := fun _ _ _ => rfl

/-- Coface map `d^r : [m] → [m + 1]` skipping vertex `r`. -/
private def coface {m : Nat} (r : Fin (m + 2)) : MonoMap m (m + 1) where
  toFun := fun i => if i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  monotone := fun {i j} hij => by
    change i.val ≤ j.val at hij
    show (if i.val < r.val then (⟨i.val, by omega⟩ : Fin (m + 2)) else ⟨i.val + 1, by omega⟩).val ≤
      (if j.val < r.val then (⟨j.val, by omega⟩ : Fin (m + 2)) else ⟨j.val + 1, by omega⟩).val
    split <;> split <;> dsimp only <;> omega

private theorem coface_ne {m : Nat} (r : Fin (m + 2)) (i : Fin (m + 1)) :
    (coface r).toFun i ≠ r := by
  dsimp only [coface]
  split
  · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega

private theorem coface_mem_horn {m : Nat} {k r : Fin (m + 2)} (hrk : r ≠ k) :
    (horn (m + 1) k).mem (coface r) :=
  ⟨r, hrk, coface_ne r⟩

private theorem pred_of_ne {m : Nat} (r x : Fin (m + 2)) (hx : x ≠ r) :
    ∃ i : Fin (m + 1), (coface r).toFun i = x := by
  by_cases hlt : x.val < r.val
  · refine ⟨⟨x.val, by have := r.isLt; omega⟩, Fin.ext ?_⟩
    dsimp only [coface]
    rw [if_pos hlt]
  · have hgt : r.val < x.val := by
      apply Classical.byContradiction; intro hle; exact hx (Fin.ext (by omega))
    refine ⟨⟨x.val - 1, by have := x.isLt; omega⟩, Fin.ext ?_⟩
    dsimp only [coface]
    rw [if_neg (by omega)]; dsimp only; omega

/-- Helper: given any `i, j, l : Fin (m + 1)`, sort them into a `MonoMap 2 m` hitting `{i, j, l}`. -/
private theorem eval_via_sorted_triple {n m : Nat} {k : Fin (n + 1)}
    (f : SSetHom (horn n k).toSSet KZ2_2) (α : (horn n k).toSSet.obj m) (i j l : Fin (m + 1)) :
    ∃ (γ : MonoMap 2 m) (p q r : Fin 3),
      γ.toFun p = i ∧ γ.toFun q = j ∧ γ.toFun r = l ∧
      (f.toFun α).val i j l = (f.toFun ((horn n k).toSSet.map γ α)).val p q r := by
  -- Sort `i, j, l` into `a ≤ b ≤ c`
  -- Clean 6-way sort of `(i, j, l)` into `(a, b, c)` with `a ≤ b ≤ c`
  let sorted : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) :=
    if i.val ≤ j.val then
      if j.val ≤ l.val then (i, j, l)
      else if i.val ≤ l.val then (i, l, j)
      else (l, i, j)
    else
      if i.val ≤ l.val then (j, i, l)
      else if j.val ≤ l.val then (j, l, i)
      else (l, j, i)
  let a := sorted.1
  let b := sorted.2.1
  let c := sorted.2.2
  have hab : a.val ≤ b.val := by
    dsimp only [a, b, sorted]
    by_cases h1 : i.val ≤ j.val
    · rw [if_pos h1]; by_cases h2 : j.val ≤ l.val
      · rw [if_pos h2]; exact h1
      · rw [if_neg h2]; by_cases h3 : i.val ≤ l.val
        · rw [if_pos h3]; exact h3
        · rw [if_neg h3]; dsimp only; omega
    · rw [if_neg h1]; by_cases h2 : i.val ≤ l.val
      · rw [if_pos h2]; dsimp only; omega
      · rw [if_neg h2]; by_cases h3 : j.val ≤ l.val
        · rw [if_pos h3]; exact h3
        · rw [if_neg h3]; dsimp only; omega
  have hbc : b.val ≤ c.val := by
    dsimp only [b, c, sorted]
    by_cases h1 : i.val ≤ j.val
    · rw [if_pos h1]; by_cases h2 : j.val ≤ l.val
      · rw [if_pos h2]; exact h2
      · rw [if_neg h2]; by_cases h3 : i.val ≤ l.val
        · rw [if_pos h3]; dsimp only; omega
        · rw [if_neg h3]; exact h1
    · rw [if_neg h1]; by_cases h2 : i.val ≤ l.val
      · rw [if_pos h2]; exact h2
      · rw [if_neg h2]; by_cases h3 : j.val ≤ l.val
        · rw [if_pos h3]; dsimp only; omega
        · rw [if_neg h3]; dsimp only; omega
  have hhit_all : (a = i ∨ b = i ∨ c = i) ∧ (a = j ∨ b = j ∨ c = j) ∧ (a = l ∨ b = l ∨ c = l) := by
    dsimp only [a, b, c, sorted]
    by_cases h1 : i.val ≤ j.val
    · rw [if_pos h1]; by_cases h2 : j.val ≤ l.val
      · rw [if_pos h2]; simp
      · rw [if_neg h2]; by_cases h3 : i.val ≤ l.val
        · rw [if_pos h3]; simp
        · rw [if_neg h3]; simp
    · rw [if_neg h1]; by_cases h2 : i.val ≤ l.val
      · rw [if_pos h2]; simp
      · rw [if_neg h2]; by_cases h3 : j.val ≤ l.val
        · rw [if_pos h3]; simp
        · rw [if_neg h3]; simp
  let γ : MonoMap 2 m :=
    { toFun := fun t => match t.val with | 0 => a | 1 => b | _ => c
      monotone := fun {t₁ t₂} ht => by
        rcases t₁ with ⟨v₁, hv₁⟩; rcases t₂ with ⟨v₂, hv₂⟩
        change v₁ ≤ v₂ at ht
        have : v₁ = 0 ∨ v₁ = 1 ∨ v₁ = 2 := by omega
        have : v₂ = 0 ∨ v₂ = 1 ∨ v₂ = 2 := by omega
        rcases ‹v₁ = 0 ∨ _› with rfl | rfl | rfl <;> rcases ‹v₂ = 0 ∨ _› with rfl | rfl | rfl
        all_goals first | exact Nat.le_refl _ | exact hab | exact hbc | exact Nat.le_trans hab hbc | omega }
  have hit : ∀ x : Fin (m + 1), (a = x ∨ b = x ∨ c = x) → ∃ t : Fin 3, γ.toFun t = x := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · exact ⟨⟨2, by omega⟩, rfl⟩
  obtain ⟨p, hp⟩ := hit i hhit_all.1
  obtain ⟨q, hq⟩ := hit j hhit_all.2.1
  obtain ⟨r, hr⟩ := hit l hhit_all.2.2
  refine ⟨γ, p, q, r, hp, hq, hr, ?_⟩
  rw [f.naturality γ α]
  change (f.toFun α).val i j l = (f.toFun α).val (γ.toFun p) (γ.toFun q) (γ.toFun r)
  rw [hp, hq, hr]

private theorem fin3_exhaustive (t a b c : Fin 3) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    t = a ∨ t = b ∨ t = c := by
  revert t a b c; decide

private theorem horn_eval_unique' {n : Nat} {k : Fin (n + 1)}
    (f : SSetHom (horn n k).toSSet KZ2_2) {m₁ m₂ : Nat}
    (α₁ : (horn n k).toSSet.obj m₁) (α₂ : (horn n k).toSSet.obj m₂)
    {i₁ j₁ l₁ : Fin (m₁ + 1)} {i₂ j₂ l₂ : Fin (m₂ + 1)}
    (hi : α₁.1.toFun i₁ = α₂.1.toFun i₂)
    (hj : α₁.1.toFun j₁ = α₂.1.toFun j₂)
    (hl : α₁.1.toFun l₁ = α₂.1.toFun l₂) :
    (f.toFun α₁).val i₁ j₁ l₁ = (f.toFun α₂).val i₂ j₂ l₂ := by
  obtain ⟨γ₁, p₁, q₁, r₁, hp₁, hq₁, hr₁, heq₁⟩ := eval_via_sorted_triple f α₁ i₁ j₁ l₁
  obtain ⟨γ₂, p₂, q₂, r₂, hp₂, hq₂, hr₂, heq₂⟩ := eval_via_sorted_triple f α₂ i₂ j₂ l₂
  rw [heq₁, heq₂]
  -- If any two of `{α₁ i₁, α₁ j₁, α₁ l₁}` are equal, both sides vanish (because `α₁ ∘ γ₁` factors through a 1-simplex!)
  have hvanish : ∀ (β : (horn n k).toSSet.obj 2) (p q r : Fin 3),
      (β.1.toFun p = β.1.toFun q ∨ β.1.toFun q = β.1.toFun r ∨ β.1.toFun p = β.1.toFun r) →
      (f.toFun β).val p q r = false := by
    intro β p q r hEq
    -- If `p, q, r` are not distinct, `deg_of_eq` applies directly
    by_cases hdp : p = q ∨ q = r ∨ p = r
    · exact (f.toFun β).deg_of_eq hdp
    · -- `p, q, r` is a permutation of `{0, 1, 2}`, so two elements of `{β 0, β 1, β 2}` are equal;
      -- since `β` is monotone, either `β 0 = β 1` or `β 1 = β 2`, so `β` factors through `stdSimplex 1`!
      have h012 : β.1.toFun ⟨0, by omega⟩ = β.1.toFun ⟨1, by omega⟩ ∨
          β.1.toFun ⟨1, by omega⟩ = β.1.toFun ⟨2, by omega⟩ := by
        have hle01 : (β.1.toFun ⟨0, by omega⟩).val ≤ (β.1.toFun ⟨1, by omega⟩).val := β.1.monotone (show (⟨0, by omega⟩ : Fin 3) ≤ ⟨1, by omega⟩ from Nat.zero_le 1)
        have hle12 : (β.1.toFun ⟨1, by omega⟩).val ≤ (β.1.toFun ⟨2, by omega⟩).val := β.1.monotone (show (⟨1, by omega⟩ : Fin 3) ≤ ⟨2, by omega⟩ from Nat.le_succ 1)
        rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩; rcases r with ⟨rv, hrv⟩
        rcases hEq with h | h | h
        all_goals
          have hv := congrArg Fin.val h
          have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
          have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
          have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
          rcases ‹pv = 0 ∨ _› with rfl | rfl | rfl <;>
            rcases ‹qv = 0 ∨ _› with rfl | rfl | rfl <;>
            rcases ‹rv = 0 ∨ _› with rfl | rfl | rfl <;>
            first | exact (hdp (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))).elim | (left; exact Fin.ext (by omega)) | (right; exact Fin.ext (by omega))
      rcases h012 with h01 | h12
      · let s0 : MonoMap 2 1 := ⟨fun t => if t.val ≤ 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun {a b} hab => by simp; split <;> split <;> omega⟩
        let d0 : MonoMap 1 2 := ⟨fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩, fun {a b} hab => by simp; split <;> split <;> omega⟩
        have hfac : β = (horn n k).toSSet.map s0 ((horn n k).toSSet.map d0 β) := by
          apply Subtype.ext; apply MonoMap.ext; intro t
          rcases t with ⟨tv, htv⟩
          have : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
          rcases this with rfl | rfl | rfl
          · rfl
          · exact h01.symm
          · rfl
        rw [hfac, f.naturality s0]
        apply (f.toFun _).deg_of_eq
        -- `s0 p, s0 q, s0 r ∈ Fin 2`, so by pigeonhole two are equal!
        rcases s0.toFun p with ⟨a, ha⟩; rcases s0.toFun q with ⟨b, hb⟩; rcases s0.toFun r with ⟨c, hc⟩
        have : a = b ∨ b = c ∨ a = c := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      · let s1 : MonoMap 2 1 := ⟨fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun {a b} hab => by simp; split <;> split <;> omega⟩
        let d1 : MonoMap 1 2 := ⟨fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun {a b} hab => by simp; split <;> split <;> omega⟩
        have hfac : β = (horn n k).toSSet.map s1 ((horn n k).toSSet.map d1 β) := by
          apply Subtype.ext; apply MonoMap.ext; intro t
          rcases t with ⟨tv, htv⟩
          have : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
          rcases this with rfl | rfl | rfl
          · rfl
          · rfl
          · exact h12.symm
        rw [hfac, f.naturality s1]
        apply (f.toFun _).deg_of_eq
        rcases s1.toFun p with ⟨a, ha⟩; rcases s1.toFun q with ⟨b, hb⟩; rcases s1.toFun r with ⟨c, hc⟩
        have : a = b ∨ b = c ∨ a = c := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
  -- Now compare `β₁ := α₁ ∘ γ₁` and `β₂ := α₂ ∘ γ₂`!
  let β₁ := (horn n k).toSSet.map γ₁ α₁
  let β₂ := (horn n k).toSSet.map γ₂ α₂
  by_cases hEq : α₁.1.toFun i₁ = α₁.1.toFun j₁ ∨ α₁.1.toFun j₁ = α₁.1.toFun l₁ ∨ α₁.1.toFun i₁ = α₁.1.toFun l₁
  · have h1 : β₁.1.toFun p₁ = β₁.1.toFun q₁ ∨ β₁.1.toFun q₁ = β₁.1.toFun r₁ ∨ β₁.1.toFun p₁ = β₁.1.toFun r₁ := by
      simpa [β₁, SubSSet.toSSet, stdSimplex, MonoMap.comp, hp₁, hq₁, hr₁] using hEq
    have h2 : β₂.1.toFun p₂ = β₂.1.toFun q₂ ∨ β₂.1.toFun q₂ = β₂.1.toFun r₂ ∨ β₂.1.toFun p₂ = β₂.1.toFun r₂ := by
      simpa [β₂, SubSSet.toSSet, stdSimplex, MonoMap.comp, hp₂, hq₂, hr₂, ← hi, ← hj, ← hl] using hEq
    rw [hvanish β₁ p₁ q₁ r₁ h1, hvanish β₂ p₂ q₂ r₂ h2]
  · -- All three values `x := α₁ i₁, y := α₁ j₁, z := α₁ l₁` are distinct!
    -- Since `β₁` and `β₂` are monotone `Fin 3 → Fin (n+1)` with the EXACT same 3-element image `{x, y, z}`,
    -- `β₁ = β₂`! And `(f β₁).val p₁ q₁ r₁ = (f β₁).val 0 1 2 = (f β₂).val p₂ q₂ r₂` by symmetry!
    have hsymm_012 : ∀ (c : Cocycle2 2) (p q r : Fin 3),
        p ≠ q → q ≠ r → p ≠ r → c.val p q r = c.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
      intro c p q r hpq hqr hpr
      rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩; rcases r with ⟨rv, hrv⟩
      have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
      have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
      have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
      rcases ‹pv = 0 ∨ _› with rfl | rfl | rfl <;>
        rcases ‹qv = 0 ∨ _› with rfl | rfl | rfl <;>
        rcases ‹rv = 0 ∨ _› with rfl | rfl | rfl
      all_goals
        try exact (hpq rfl).elim
        try exact (hqr rfl).elim
        try exact (hpr rfl).elim
      · rfl
      · exact c.symm23 _ _ _
      · exact c.symm12 _ _ _
      · rw [c.symm23, c.symm12]
      · rw [c.symm12, c.symm23]
      · rw [c.symm12, c.symm23, c.symm12]
    have hβeq : β₁ = β₂ := by
      -- Both `β₁.1` and `β₂.1` are strictly increasing on `Fin 3` with image `{x, y, z}`!
      have hdist1 : p₁ ≠ q₁ ∧ q₁ ≠ r₁ ∧ p₁ ≠ r₁ :=
        ⟨fun h => hEq (Or.inl (by rw [← hp₁, ← hq₁, h])),
         fun h => hEq (Or.inr (Or.inl (by rw [← hq₁, ← hr₁, h]))),
         fun h => hEq (Or.inr (Or.inr (by rw [← hp₁, ← hr₁, h])))⟩
      have hdist2 : p₂ ≠ q₂ ∧ q₂ ≠ r₂ ∧ p₂ ≠ r₂ :=
        ⟨fun h => hEq (Or.inl (by rw [hi, hj, ← hp₂, ← hq₂, h])),
         fun h => hEq (Or.inr (Or.inl (by rw [hj, hl, ← hq₂, ← hr₂, h]))),
         fun h => hEq (Or.inr (Or.inr (by rw [hi, hl, ← hp₂, ← hr₂, h])))⟩
      have himg : ∀ t : Fin 3, ∃ s : Fin 3, β₁.1.toFun t = β₂.1.toFun s := by
        intro t
        have ht : t = p₁ ∨ t = q₁ ∨ t = r₁ := fin3_exhaustive t p₁ q₁ r₁ hdist1.1 hdist1.2.1 hdist1.2.2
        rcases ht with ht | ht | ht <;> rw [ht]
        · exact ⟨p₂, by change α₁.1.toFun (γ₁.toFun p₁) = α₂.1.toFun (γ₂.toFun p₂); rw [hp₁, hp₂, hi]⟩
        · exact ⟨q₂, by change α₁.1.toFun (γ₁.toFun q₁) = α₂.1.toFun (γ₂.toFun q₂); rw [hq₁, hq₂, hj]⟩
        · exact ⟨r₂, by change α₁.1.toFun (γ₁.toFun r₁) = α₂.1.toFun (γ₂.toFun r₂); rw [hr₁, hr₂, hl]⟩
      have himg2 : ∀ s : Fin 3, ∃ t : Fin 3, β₂.1.toFun s = β₁.1.toFun t := by
        intro s
        have hs : s = p₂ ∨ s = q₂ ∨ s = r₂ := fin3_exhaustive s p₂ q₂ r₂ hdist2.1 hdist2.2.1 hdist2.2.2
        rcases hs with hs | hs | hs <;> rw [hs]
        · exact ⟨p₁, by change α₂.1.toFun (γ₂.toFun p₂) = α₁.1.toFun (γ₁.toFun p₁); rw [hp₁, hp₂, hi]⟩
        · exact ⟨q₁, by change α₂.1.toFun (γ₂.toFun q₂) = α₁.1.toFun (γ₁.toFun q₁); rw [hq₁, hq₂, hj]⟩
        · exact ⟨r₁, by change α₂.1.toFun (γ₂.toFun r₂) = α₁.1.toFun (γ₁.toFun r₁); rw [hr₁, hr₂, hl]⟩
      have hstr1 : (β₁.1.toFun ⟨0, by omega⟩).val < (β₁.1.toFun ⟨1, by omega⟩).val ∧
          (β₁.1.toFun ⟨1, by omega⟩).val < (β₁.1.toFun ⟨2, by omega⟩).val := by
        have hle01 : (β₁.1.toFun ⟨0, by omega⟩).val ≤ (β₁.1.toFun ⟨1, by omega⟩).val := β₁.1.monotone (show (⟨0, by omega⟩ : Fin 3) ≤ ⟨1, by omega⟩ from Nat.zero_le 1)
        have hle12 : (β₁.1.toFun ⟨1, by omega⟩).val ≤ (β₁.1.toFun ⟨2, by omega⟩).val := β₁.1.monotone (show (⟨1, by omega⟩ : Fin 3) ≤ ⟨2, by omega⟩ from Nat.le_succ 1)
        have hinj : ∀ t₁ t₂ : Fin 3, β₁.1.toFun t₁ = β₁.1.toFun t₂ → t₁ = t₂ := by
          intro t₁ t₂ heq
          have h1 := fin3_exhaustive t₁ p₁ q₁ r₁ hdist1.1 hdist1.2.1 hdist1.2.2
          have h2 := fin3_exhaustive t₂ p₁ q₁ r₁ hdist1.1 hdist1.2.1 hdist1.2.2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
          all_goals try rfl
          all_goals
            change α₁.1.toFun (γ₁.toFun _) = α₁.1.toFun (γ₁.toFun _) at heq
            simp only [hp₁, hq₁, hr₁] at heq
            first | exact (hEq (Or.inl heq)).elim | exact (hEq (Or.inl heq.symm)).elim
                  | exact (hEq (Or.inr (Or.inl heq))).elim | exact (hEq (Or.inr (Or.inl heq.symm))).elim
                  | exact (hEq (Or.inr (Or.inr heq))).elim | exact (hEq (Or.inr (Or.inr heq.symm))).elim
        exact ⟨by apply Classical.byContradiction; intro hge; exact (fun h => by cases h) (hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext (by omega))),
               by apply Classical.byContradiction; intro hge; exact (fun h => by cases h) (hinj ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ext (by omega)))⟩
      have hstr2 : (β₂.1.toFun ⟨0, by omega⟩).val < (β₂.1.toFun ⟨1, by omega⟩).val ∧
          (β₂.1.toFun ⟨1, by omega⟩).val < (β₂.1.toFun ⟨2, by omega⟩).val := by
        have hle01 : (β₂.1.toFun ⟨0, by omega⟩).val ≤ (β₂.1.toFun ⟨1, by omega⟩).val := β₂.1.monotone (show (⟨0, by omega⟩ : Fin 3) ≤ ⟨1, by omega⟩ from Nat.zero_le 1)
        have hle12 : (β₂.1.toFun ⟨1, by omega⟩).val ≤ (β₂.1.toFun ⟨2, by omega⟩).val := β₂.1.monotone (show (⟨1, by omega⟩ : Fin 3) ≤ ⟨2, by omega⟩ from Nat.le_succ 1)
        have hinj : ∀ t₁ t₂ : Fin 3, β₂.1.toFun t₁ = β₂.1.toFun t₂ → t₁ = t₂ := by
          intro t₁ t₂ heq
          have h1 := fin3_exhaustive t₁ p₂ q₂ r₂ hdist2.1 hdist2.2.1 hdist2.2.2
          have h2 := fin3_exhaustive t₂ p₂ q₂ r₂ hdist2.1 hdist2.2.1 hdist2.2.2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
          all_goals try rfl
          all_goals
            change α₂.1.toFun (γ₂.toFun _) = α₂.1.toFun (γ₂.toFun _) at heq
            simp only [hp₂, hq₂, hr₂, ← hi, ← hj, ← hl] at heq
            first | exact (hEq (Or.inl heq)).elim | exact (hEq (Or.inl heq.symm)).elim
                  | exact (hEq (Or.inr (Or.inl heq))).elim | exact (hEq (Or.inr (Or.inl heq.symm))).elim
                  | exact (hEq (Or.inr (Or.inr heq))).elim | exact (hEq (Or.inr (Or.inr heq.symm))).elim
        exact ⟨by apply Classical.byContradiction; intro hge; exact (fun h => by cases h) (hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext (by omega))),
               by apply Classical.byContradiction; intro hge; exact (fun h => by cases h) (hinj ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ext (by omega)))⟩
      -- Two strictly increasing functions `Fin 3 → Fin (n+1)` with the same image are equal!
      have heq0 : β₁.1.toFun ⟨0, by omega⟩ = β₂.1.toFun ⟨0, by omega⟩ := by
        rcases himg ⟨0, by omega⟩ with ⟨s, hs⟩
        rcases himg2 ⟨0, by omega⟩ with ⟨t, ht⟩
        have h1 : (β₂.1.toFun ⟨0, by omega⟩).val ≤ (β₁.1.toFun ⟨0, by omega⟩).val := by
          rw [hs]; exact β₂.1.monotone (Nat.zero_le s.val)
        have h2 : (β₁.1.toFun ⟨0, by omega⟩).val ≤ (β₂.1.toFun ⟨0, by omega⟩).val := by
          rw [ht]; exact β₁.1.monotone (Nat.zero_le t.val)
        exact Fin.ext (Nat.le_antisymm h2 h1)
      have heq2 : β₁.1.toFun ⟨2, by omega⟩ = β₂.1.toFun ⟨2, by omega⟩ := by
        rcases himg ⟨2, by omega⟩ with ⟨s, hs⟩
        rcases himg2 ⟨2, by omega⟩ with ⟨t, ht⟩
        have h1 : (β₁.1.toFun ⟨2, by omega⟩).val ≤ (β₂.1.toFun ⟨2, by omega⟩).val := by
          rw [hs]; exact β₂.1.monotone (Nat.le_of_lt_succ s.isLt)
        have h2 : (β₂.1.toFun ⟨2, by omega⟩).val ≤ (β₁.1.toFun ⟨2, by omega⟩).val := by
          rw [ht]; exact β₁.1.monotone (Nat.le_of_lt_succ t.isLt)
        exact Fin.ext (Nat.le_antisymm h1 h2)
      have heq1 : β₁.1.toFun ⟨1, by omega⟩ = β₂.1.toFun ⟨1, by omega⟩ := by
        rcases himg ⟨1, by omega⟩ with ⟨s, hs⟩
        rcases s with ⟨sv, hsv⟩
        have : sv = 0 ∨ sv = 1 ∨ sv = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rw [← heq0] at hs; have := congrArg Fin.val hs; omega
        · exact hs
        · rw [← heq2] at hs; have := congrArg Fin.val hs; omega
      apply Subtype.ext; apply MonoMap.ext; intro t
      rcases t with ⟨tv, htv⟩
      have : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact heq0
      · exact heq1
      · exact heq2
    have hdist1 : p₁ ≠ q₁ ∧ q₁ ≠ r₁ ∧ p₁ ≠ r₁ :=
      ⟨fun h => hEq (Or.inl (by rw [← hp₁, ← hq₁, h])),
       fun h => hEq (Or.inr (Or.inl (by rw [← hq₁, ← hr₁, h]))),
       fun h => hEq (Or.inr (Or.inr (by rw [← hp₁, ← hr₁, h])))⟩
    have hdist2 : p₂ ≠ q₂ ∧ q₂ ≠ r₂ ∧ p₂ ≠ r₂ :=
      ⟨fun h => hEq (Or.inl (by rw [hi, hj, ← hp₂, ← hq₂, h])),
       fun h => hEq (Or.inr (Or.inl (by rw [hj, hl, ← hq₂, ← hr₂, h]))),
       fun h => hEq (Or.inr (Or.inr (by rw [hi, hl, ← hp₂, ← hr₂, h])))⟩
    exact (hsymm_012 (f.toFun β₁) p₁ q₁ r₁ hdist1.1 hdist1.2.1 hdist1.2.2).trans
      ((congrArg (fun x => (f.toFun x).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) hβeq).trans
        (hsymm_012 (f.toFun β₂) p₂ q₂ r₂ hdist2.1 hdist2.2.1 hdist2.2.2).symm)

/-- `KZ2_2` is a quasicategory (in fact a Kan complex). -/
private theorem isQuasicat_KZ2_2 : IsQuasicat KZ2_2 := by
  intro n k hk0 hkn f g _
  -- Build the top `n`-simplex `c : Cocycle2 n` extending `f : Λ^n_k → KZ2_2`
  have hex_c : ∃ c : Cocycle2 n, ∀ {m : Nat} (α : (horn n k).toSSet.obj m),
      KZ2_2.map α.1 c = f.toFun α := by
    by_cases hn2 : n = 2
    · -- `n = 2`: all faces of `Λ^2_k` are 1-simplices, on which every `Cocycle2 1` is identically `false`!
      refine ⟨⟨fun _ _ _ => false, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_⟩
      intro m α
      apply Cocycle2.ext
      intro i j l
      change false = (f.toFun α).val i j l
      rcases α.2 with ⟨r, _, hmiss⟩
      -- Since `n = 2`, `Fin (n + 1)` has 3 elements and `α` misses `r`, so `α` takes at most 2 distinct values!
      have hdup : α.1.toFun i = α.1.toFun j ∨ α.1.toFun j = α.1.toFun l ∨ α.1.toFun i = α.1.toFun l := by
        have hi := (α.1.toFun i).isLt; have hj := (α.1.toFun j).isLt; have hl := (α.1.toFun l).isLt
        have hri := hmiss i; have hrj := hmiss j; have hrl := hmiss l
        have h1 : (α.1.toFun i).val ≠ r.val := fun h => hri (Fin.ext h)
        have h2 : (α.1.toFun j).val ≠ r.val := fun h => hrj (Fin.ext h)
        have h3 : (α.1.toFun l).val ≠ r.val := fun h => hrl (Fin.ext h)
        have hrlt := r.isLt
        have : (α.1.toFun i).val = (α.1.toFun j).val ∨ (α.1.toFun j).val = (α.1.toFun l).val ∨ (α.1.toFun i).val = (α.1.toFun l).val := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      -- Pull back along a constant-0 0-simplex? Use `horn_eval_unique'` against a degenerate simplex!
      have h0 : (f.toFun α).val i j l = (f.toFun α).val i j l := rfl
      rcases hdup with hij | hjl | hil
      · exact (horn_eval_unique' f α α (i₁ := i) (j₁ := j) (l₁ := l) (i₂ := i) (j₂ := i) (l₂ := l) rfl hij.symm rfl).trans ((f.toFun α).deg i l) |>.symm
      · exact (horn_eval_unique' f α α (i₁ := i) (j₁ := j) (l₁ := l) (i₂ := i) (j₂ := j) (l₂ := j) rfl rfl hjl.symm).trans ((f.toFun α).deg_of_eq (Or.inr (Or.inl rfl))) |>.symm
      · exact (horn_eval_unique' f α α (i₁ := i) (j₁ := j) (l₁ := l) (i₂ := i) (j₂ := j) (l₂ := i) rfl rfl hil.symm).trans ((f.toFun α).deg_of_eq (Or.inr (Or.inr rfl))) |>.symm
    · have hn3 : 3 ≤ n := by omega
      -- For `n ≥ 3`, define `cval a b c`:
      -- If there exists `r ≠ k` with `r ∉ {a, b, c}`, evaluate `f` on `coface r`!
      -- Otherwise (`n = 3` and `{a, b, c} = Fin 4 \ {k}`), set `cval a b c` to the XOR of the other 3 faces!
      have hex_miss_ne : ∀ (a b c : Fin (n + 1)),
          (∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c) ∨
          (n = 3 ∧ a ≠ k ∧ b ≠ k ∧ c ≠ k ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c) := by
        intro a b c
        by_cases h4 : 4 ≤ n
        · left
          -- Among `0, 1, 2, 3, 4` (`5` distinct elements in `Fin (n + 1)`), at least one avoids `{k, a, b, c}`!
          by_cases h0 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ k ∧ ⟨0, by omega⟩ ≠ a ∧ ⟨0, by omega⟩ ≠ b ∧ ⟨0, by omega⟩ ≠ c
          · exact ⟨⟨0, by omega⟩, h0⟩
          · by_cases h1 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ k ∧ ⟨1, by omega⟩ ≠ a ∧ ⟨1, by omega⟩ ≠ b ∧ ⟨1, by omega⟩ ≠ c
            · exact ⟨⟨1, by omega⟩, h1⟩
            · by_cases h2 : (⟨2, by omega⟩ : Fin (n + 1)) ≠ k ∧ ⟨2, by omega⟩ ≠ a ∧ ⟨2, by omega⟩ ≠ b ∧ ⟨2, by omega⟩ ≠ c
              · exact ⟨⟨2, by omega⟩, h2⟩
              · by_cases h3 : (⟨3, by omega⟩ : Fin (n + 1)) ≠ k ∧ ⟨3, by omega⟩ ≠ a ∧ ⟨3, by omega⟩ ≠ b ∧ ⟨3, by omega⟩ ≠ c
                · exact ⟨⟨3, by omega⟩, h3⟩
                · refine ⟨⟨4, by omega⟩, ?_⟩
                  have : ∀ x : Fin (n + 1), (⟨0, by omega⟩ : Fin (n + 1)) = x → x.val = 0 := fun x h => (congrArg Fin.val h).symm
                  apply Classical.byContradiction; intro hbad
                  have hklt := k.isLt; have halt := a.isLt; have hblt := b.isLt; have hclt := c.isLt
                  -- Pure finite pigeonhole on `{0, 1, 2, 3, 4}` vs `{k, a, b, c}` (5 vs 4)!
                  have e0 : k.val = 0 ∨ a.val = 0 ∨ b.val = 0 ∨ c.val = 0 := by
                    apply Classical.byContradiction; intro hh; apply h0
                    exact ⟨fun heq => hh (Or.inl (congrArg Fin.val heq).symm),
                           fun heq => hh (Or.inr (Or.inl (congrArg Fin.val heq).symm)),
                           fun heq => hh (Or.inr (Or.inr (Or.inl (congrArg Fin.val heq).symm))),
                           fun heq => hh (Or.inr (Or.inr (Or.inr (congrArg Fin.val heq).symm)))⟩
                  have e1 : k.val = 1 ∨ a.val = 1 ∨ b.val = 1 ∨ c.val = 1 := by
                    apply Classical.byContradiction; intro hh; apply h1
                    exact ⟨fun heq => hh (Or.inl (congrArg Fin.val heq).symm),
                           fun heq => hh (Or.inr (Or.inl (congrArg Fin.val heq).symm)),
                           fun heq => hh (Or.inr (Or.inr (Or.inl (congrArg Fin.val heq).symm))),
                           fun heq => hh (Or.inr (Or.inr (Or.inr (congrArg Fin.val heq).symm)))⟩
                  have e2 : k.val = 2 ∨ a.val = 2 ∨ b.val = 2 ∨ c.val = 2 := by
                    apply Classical.byContradiction; intro hh; apply h2
                    exact ⟨fun heq => hh (Or.inl (congrArg Fin.val heq).symm),
                           fun heq => hh (Or.inr (Or.inl (congrArg Fin.val heq).symm)),
                           fun heq => hh (Or.inr (Or.inr (Or.inl (congrArg Fin.val heq).symm))),
                           fun heq => hh (Or.inr (Or.inr (Or.inr (congrArg Fin.val heq).symm)))⟩
                  have e3 : k.val = 3 ∨ a.val = 3 ∨ b.val = 3 ∨ c.val = 3 := by
                    apply Classical.byContradiction; intro hh; apply h3
                    exact ⟨fun heq => hh (Or.inl (congrArg Fin.val heq).symm),
                           fun heq => hh (Or.inr (Or.inl (congrArg Fin.val heq).symm)),
                           fun heq => hh (Or.inr (Or.inr (Or.inl (congrArg Fin.val heq).symm))),
                           fun heq => hh (Or.inr (Or.inr (Or.inr (congrArg Fin.val heq).symm)))⟩
                  have e4 : k.val = 4 ∨ a.val = 4 ∨ b.val = 4 ∨ c.val = 4 := by
                    apply Classical.byContradiction; intro hh; apply hbad
                    exact ⟨fun heq => hh (Or.inl (congrArg Fin.val heq).symm),
                           fun heq => hh (Or.inr (Or.inl (congrArg Fin.val heq).symm)),
                           fun heq => hh (Or.inr (Or.inr (Or.inl (congrArg Fin.val heq).symm))),
                           fun heq => hh (Or.inr (Or.inr (Or.inr (congrArg Fin.val heq).symm)))⟩
                  omega
        · have hn_eq : n = 3 := by omega
          by_cases hex : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c
          · exact Or.inl hex
          · right
            refine ⟨hn_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
            all_goals
              intro heq
              apply hex
              -- If `a = k` or `a = b`, then `{k, a, b, c}` has at most 3 elements in `Fin 4`, so one of `0, 1, 2, 3` avoids them!
              have hmiss4 : ∀ x y z : Fin (n + 1), ∃ r : Fin (n + 1), r ≠ x ∧ r ≠ y ∧ r ≠ z := by
                intro x y z
                by_cases h0 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ x ∧ ⟨0, by omega⟩ ≠ y ∧ ⟨0, by omega⟩ ≠ z
                · exact ⟨⟨0, by omega⟩, h0⟩
                · by_cases h1 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ x ∧ ⟨1, by omega⟩ ≠ y ∧ ⟨1, by omega⟩ ≠ z
                  · exact ⟨⟨1, by omega⟩, h1⟩
                  · by_cases h2 : (⟨2, by omega⟩ : Fin (n + 1)) ≠ x ∧ ⟨2, by omega⟩ ≠ y ∧ ⟨2, by omega⟩ ≠ z
                    · exact ⟨⟨2, by omega⟩, h2⟩
                    · refine ⟨⟨3, by omega⟩, ?_⟩
                      have e0 : x.val = 0 ∨ y.val = 0 ∨ z.val = 0 := by
                        apply Classical.byContradiction; intro hh; apply h0
                        exact ⟨fun h => hh (Or.inl (congrArg Fin.val h).symm),
                               fun h => hh (Or.inr (Or.inl (congrArg Fin.val h).symm)),
                               fun h => hh (Or.inr (Or.inr (congrArg Fin.val h).symm))⟩
                      have e1 : x.val = 1 ∨ y.val = 1 ∨ z.val = 1 := by
                        apply Classical.byContradiction; intro hh; apply h1
                        exact ⟨fun h => hh (Or.inl (congrArg Fin.val h).symm),
                               fun h => hh (Or.inr (Or.inl (congrArg Fin.val h).symm)),
                               fun h => hh (Or.inr (Or.inr (congrArg Fin.val h).symm))⟩
                      have e2 : x.val = 2 ∨ y.val = 2 ∨ z.val = 2 := by
                        apply Classical.byContradiction; intro hh; apply h2
                        exact ⟨fun h => hh (Or.inl (congrArg Fin.val h).symm),
                               fun h => hh (Or.inr (Or.inl (congrArg Fin.val h).symm)),
                               fun h => hh (Or.inr (Or.inr (congrArg Fin.val h).symm))⟩
                      refine ⟨?_, ?_, ?_⟩ <;> (intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
              first
              | (rcases hmiss4 k b c with ⟨r, hrk, hrb, hrc⟩; exact ⟨r, hrk, heq ▸ hrk, hrb, hrc⟩)
              | (rcases hmiss4 k a c with ⟨r, hrk, hra, hrc⟩; exact ⟨r, hrk, hra, heq ▸ hrk, hrc⟩)
              | (rcases hmiss4 k a b with ⟨r, hrk, hra, hrb⟩; exact ⟨r, hrk, hra, hrb, heq ▸ hrk⟩)
              | (rcases hmiss4 k b c with ⟨r, hrk, hrb, hrc⟩; exact ⟨r, hrk, heq ▸ hrb, hrb, hrc⟩)
              | (rcases hmiss4 k a c with ⟨r, hrk, hra, hrc⟩; exact ⟨r, hrk, hra, heq ▸ hrc, hrc⟩)
              | (rcases hmiss4 k b c with ⟨r, hrk, hrb, hrc⟩; exact ⟨r, hrk, heq ▸ hrc, hrb, hrc⟩)
      -- Helper to evaluate `f` on any triple `(a, b, c)` avoiding some `r ≠ k`
      let evalHorn : ∀ (a b c : Fin (n + 1)),
          (∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c) → Bool := fun a b c h =>
        let r := Classical.choose h
        have hr := Classical.choose_spec h
        let r' : Fin ((n - 1) + 2) := ⟨r.val, by omega⟩
        let α : (horn n k).toSSet.obj (n - 1) :=
          ⟨⟨fun i => ⟨((coface r').toFun i).val, by omega⟩, fun {_ _} hij => (coface r').monotone hij⟩,
           ⟨r, hr.1, fun i heq => coface_ne r' i (Fin.ext (show ((coface r').toFun i).val = r'.val from congrArg (Fin.val : Fin (n + 1) → Nat) heq))⟩⟩
        let ia := Classical.choose (pred_of_ne r' ⟨a.val, by omega⟩ (fun heq => hr.2.1 (Fin.ext (congrArg Fin.val heq).symm)))
        let ib := Classical.choose (pred_of_ne r' ⟨b.val, by omega⟩ (fun heq => hr.2.2.1 (Fin.ext (congrArg Fin.val heq).symm)))
        let ic := Classical.choose (pred_of_ne r' ⟨c.val, by omega⟩ (fun heq => hr.2.2.2 (Fin.ext (congrArg Fin.val heq).symm)))
        (f.toFun α).val ia ib ic
      have evalHorn_eq : ∀ {m : Nat} (α : (horn n k).toSSet.obj m) (i j l : Fin (m + 1))
          (h : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ α.1.toFun i ∧ r ≠ α.1.toFun j ∧ r ≠ α.1.toFun l),
          evalHorn (α.1.toFun i) (α.1.toFun j) (α.1.toFun l) h = (f.toFun α).val i j l := by
        intro m α i j l h
        dsimp only [evalHorn]
        apply horn_eval_unique' f _ α
        · exact Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) (Classical.choose_spec (pred_of_ne ⟨(Classical.choose h).val, by omega⟩ ⟨(α.1.toFun i).val, by omega⟩ (fun heq => (Classical.choose_spec h).2.1 (Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) heq).symm)))))
        · exact Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) (Classical.choose_spec (pred_of_ne ⟨(Classical.choose h).val, by omega⟩ ⟨(α.1.toFun j).val, by omega⟩ (fun heq => (Classical.choose_spec h).2.2.1 (Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) heq).symm)))))
        · exact Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) (Classical.choose_spec (pred_of_ne ⟨(Classical.choose h).val, by omega⟩ ⟨(α.1.toFun l).val, by omega⟩ (fun heq => (Classical.choose_spec h).2.2.2 (Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) heq).symm)))))
      have evalHorn_irrel : ∀ (a b c : Fin (n + 1))
          (h₁ h₂ : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c),
          evalHorn a b c h₁ = evalHorn a b c h₂ := by
        intro a b c h₁ h₂
        rfl
      let cval' : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Bool := fun a b c =>
        if h : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c then
          evalHorn a b c h
        else
          have h3 := (hex_miss_ne a b c).resolve_left h
          have hak : a ≠ k := h3.2.1
          have hbk : b ≠ k := h3.2.2.1
          have hck : c ≠ k := h3.2.2.2.1
          have hab : a ≠ b := h3.2.2.2.2.1
          have hbc : b ≠ c := h3.2.2.2.2.2.1
          have hac : a ≠ c := h3.2.2.2.2.2.2
          xor (evalHorn k b c ⟨a, hak, hak, hab, hac⟩)
            (xor (evalHorn a k c ⟨b, hbk, hab.symm, hbk, hbc⟩)
                 (evalHorn a b k ⟨c, hck, hac.symm, hbc.symm, hck⟩))
      have hsymm_eval : ∀ (a b c : Fin (n + 1))
          (h1 : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c)
          (h2 : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ b ∧ r ≠ a ∧ r ≠ c),
          evalHorn a b c h1 = evalHorn b a c h2 := by
        intro a b c h1 h2
        rcases h1 with ⟨r, hrk, hra, hrb, hrc⟩
        let r' : Fin ((n - 1) + 2) := ⟨r.val, by omega⟩
        let α : (horn n k).toSSet.obj (n - 1) :=
          ⟨⟨fun i => ⟨((coface r').toFun i).val, by omega⟩, fun {_ _} hij => (coface r').monotone hij⟩,
           ⟨r, hrk, fun i heq => coface_ne r' i (Fin.ext (show ((coface r').toFun i).val = r'.val from congrArg (Fin.val : Fin (n + 1) → Nat) heq))⟩⟩
        obtain ⟨ia, hia⟩ := pred_of_ne r' ⟨a.val, by omega⟩ (fun heq => hra (Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) heq).symm))
        obtain ⟨ib, hib⟩ := pred_of_ne r' ⟨b.val, by omega⟩ (fun heq => hrb (Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) heq).symm))
        obtain ⟨ic, hic⟩ := pred_of_ne r' ⟨c.val, by omega⟩ (fun heq => hrc (Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) heq).symm))
        have ea : α.1.toFun ia = a := Fin.ext (show ((coface r').toFun ia).val = a.val from congrArg Fin.val hia)
        have eb : α.1.toFun ib = b := Fin.ext (show ((coface r').toFun ib).val = b.val from congrArg Fin.val hib)
        have ec : α.1.toFun ic = c := Fin.ext (show ((coface r').toFun ic).val = c.val from congrArg Fin.val hic)
        subst ea; subst eb; subst ec
        exact (evalHorn_eq α ia ib ic _).trans (((f.toFun α).symm12 ia ib ic).trans (evalHorn_eq α ib ia ic _).symm)
      have hsymm23_eval : ∀ (a b c : Fin (n + 1))
          (h1 : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c)
          (h2 : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ c ∧ r ≠ b),
          evalHorn a b c h1 = evalHorn a c b h2 := by
        intro a b c h1 h2
        rcases h1 with ⟨r, hrk, hra, hrb, hrc⟩
        let r' : Fin ((n - 1) + 2) := ⟨r.val, by omega⟩
        let α : (horn n k).toSSet.obj (n - 1) :=
          ⟨⟨fun i => ⟨((coface r').toFun i).val, by omega⟩, fun {_ _} hij => (coface r').monotone hij⟩,
           ⟨r, hrk, fun i heq => coface_ne r' i (Fin.ext (show ((coface r').toFun i).val = r'.val from congrArg (Fin.val : Fin (n + 1) → Nat) heq))⟩⟩
        obtain ⟨ia, hia⟩ := pred_of_ne r' ⟨a.val, by omega⟩ (fun heq => hra (Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) heq).symm))
        obtain ⟨ib, hib⟩ := pred_of_ne r' ⟨b.val, by omega⟩ (fun heq => hrb (Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) heq).symm))
        obtain ⟨ic, hic⟩ := pred_of_ne r' ⟨c.val, by omega⟩ (fun heq => hrc (Fin.ext (congrArg (Fin.val : Fin ((n - 1) + 2) → Nat) heq).symm))
        have ea : α.1.toFun ia = a := Fin.ext (show ((coface r').toFun ia).val = a.val from congrArg Fin.val hia)
        have eb : α.1.toFun ib = b := Fin.ext (show ((coface r').toFun ib).val = b.val from congrArg Fin.val hib)
        have ec : α.1.toFun ic = c := Fin.ext (show ((coface r').toFun ic).val = c.val from congrArg Fin.val hic)
        subst ea; subst eb; subst ec
        exact (evalHorn_eq α ia ib ic _).trans (((f.toFun α).symm23 ia ib ic).trans (evalHorn_eq α ia ic ib _).symm)
      have hcval_eq_eval : ∀ (a b c : Fin (n + 1))
          (h : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c),
          cval' a b c = evalHorn a b c h := by
        intro a b c h; dsimp only [cval']; rw [dif_pos h]
      have hcval_symm12 : ∀ a b c, cval' a b c = cval' b a c := by
        intro a b c
        by_cases h1 : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c
        · have h2 : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ b ∧ r ≠ a ∧ r ≠ c :=
            let ⟨r, hrk, hra, hrb, hrc⟩ := h1; ⟨r, hrk, hrb, hra, hrc⟩
          rw [hcval_eq_eval a b c h1, hcval_eq_eval b a c h2]
          exact hsymm_eval a b c h1 h2
        · have h2 : ¬ ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ b ∧ r ≠ a ∧ r ≠ c := fun ⟨r, hrk, hrb, hra, hrc⟩ =>
            h1 ⟨r, hrk, hra, hrb, hrc⟩
          dsimp only [cval']; rw [dif_neg h1, dif_neg h2]
          rcases (hex_miss_ne a b c).resolve_left h1 with ⟨_, hak, hbk, hck, hab, hbc, hac⟩
          have hx1 : ∀ p q, evalHorn k b c p = evalHorn b k c q := fun p q => hsymm_eval k b c p q
          have hx2 : ∀ p q, evalHorn a k c p = evalHorn k a c q := fun p q => hsymm_eval a k c p q
          have hx3 : ∀ p q, evalHorn a b k p = evalHorn b a k q := fun p q => hsymm_eval a b k p q
          rw [hx1 _ ⟨a, hak, hab, hak, hac⟩, hx2 _ ⟨b, hbk, hbk, hab.symm, hbc⟩, hx3 _ ⟨c, hck, hbc.symm, hac.symm, hck⟩]
          cases evalHorn b k c ⟨a, hak, hab, hak, hac⟩ <;>
            cases evalHorn k a c ⟨b, hbk, hbk, hab.symm, hbc⟩ <;>
            cases evalHorn b a k ⟨c, hck, hbc.symm, hac.symm, hck⟩ <;> rfl
      have hcval_symm23 : ∀ a b c, cval' a b c = cval' a c b := by
        intro a b c
        by_cases h1 : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c
        · have h2 : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ c ∧ r ≠ b :=
            let ⟨r, hrk, hra, hrb, hrc⟩ := h1; ⟨r, hrk, hra, hrc, hrb⟩
          rw [hcval_eq_eval a b c h1, hcval_eq_eval a c b h2]
          exact hsymm23_eval a b c h1 h2
        · have h2 : ¬ ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ c ∧ r ≠ b := fun ⟨r, hrk, hra, hrc, hrb⟩ =>
            h1 ⟨r, hrk, hra, hrb, hrc⟩
          dsimp only [cval']; rw [dif_neg h1, dif_neg h2]
          rcases (hex_miss_ne a b c).resolve_left h1 with ⟨_, hak, hbk, hck, hab, hbc, hac⟩
          have hx1 : ∀ p q, evalHorn k b c p = evalHorn k c b q := fun p q => hsymm23_eval k b c p q
          have hx2 : ∀ p q, evalHorn a k c p = evalHorn a c k q := fun p q => hsymm23_eval a k c p q
          have hx3 : ∀ p q, evalHorn a b k p = evalHorn a k b q := fun p q => hsymm23_eval a b k p q
          rw [hx1 _ ⟨a, hak, hak, hac, hab⟩, hx2 _ ⟨b, hbk, hab.symm, hbc, hbk⟩, hx3 _ ⟨c, hck, hac.symm, hck, hbc.symm⟩]
          cases evalHorn k c b ⟨a, hak, hak, hac, hab⟩ <;>
            cases evalHorn a c k ⟨b, hbk, hab.symm, hbc, hbk⟩ <;>
            cases evalHorn a k b ⟨c, hck, hac.symm, hck, hbc.symm⟩ <;> rfl
      have hcval_deg : ∀ a b, cval' a a b = false := by
        intro a b
        have hex : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ a ∧ r ≠ b := by
          -- `{k, a, b}` has at most 3 elements in `Fin (n + 1)` (size `≥ 4`)!
          by_cases h0 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ k ∧ ⟨0, by omega⟩ ≠ a ∧ ⟨0, by omega⟩ ≠ b
          · exact ⟨⟨0, by omega⟩, h0.1, h0.2.1, h0.2.1, h0.2.2⟩
          · by_cases h1 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ k ∧ ⟨1, by omega⟩ ≠ a ∧ ⟨1, by omega⟩ ≠ b
            · exact ⟨⟨1, by omega⟩, h1.1, h1.2.1, h1.2.1, h1.2.2⟩
            · by_cases h2 : (⟨2, by omega⟩ : Fin (n + 1)) ≠ k ∧ ⟨2, by omega⟩ ≠ a ∧ ⟨2, by omega⟩ ≠ b
              · exact ⟨⟨2, by omega⟩, h2.1, h2.2.1, h2.2.1, h2.2.2⟩
              · refine ⟨⟨3, by omega⟩, ?_⟩
                have e0 : k.val = 0 ∨ a.val = 0 ∨ b.val = 0 := by
                  apply Classical.byContradiction; intro hh; apply h0
                  exact ⟨fun h => hh (Or.inl (congrArg Fin.val h).symm),
                         fun h => hh (Or.inr (Or.inl (congrArg Fin.val h).symm)),
                         fun h => hh (Or.inr (Or.inr (congrArg Fin.val h).symm))⟩
                have e1 : k.val = 1 ∨ a.val = 1 ∨ b.val = 1 := by
                  apply Classical.byContradiction; intro hh; apply h1
                  exact ⟨fun h => hh (Or.inl (congrArg Fin.val h).symm),
                         fun h => hh (Or.inr (Or.inl (congrArg Fin.val h).symm)),
                         fun h => hh (Or.inr (Or.inr (congrArg Fin.val h).symm))⟩
                have e2 : k.val = 2 ∨ a.val = 2 ∨ b.val = 2 := by
                  apply Classical.byContradiction; intro hh; apply h2
                  exact ⟨fun h => hh (Or.inl (congrArg Fin.val h).symm),
                         fun h => hh (Or.inr (Or.inl (congrArg Fin.val h).symm)),
                         fun h => hh (Or.inr (Or.inr (congrArg Fin.val h).symm))⟩
                refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        rw [hcval_eq_eval a a b hex]
        dsimp only [evalHorn]
        exact (f.toFun _).deg _ _
      have hcval_cocycle_of_avoid : ∀ (a b c d r : Fin (n + 1)),
          r ≠ k → r ≠ a → r ≠ b → r ≠ c → r ≠ d →
          xor (xor (cval' b c d) (cval' a c d)) (xor (cval' a b d) (cval' a b c)) = false := by
        intro a b c d r hrk hra hrb hrc hrd
        have h1 : ∃ r' : Fin (n + 1), r' ≠ k ∧ r' ≠ b ∧ r' ≠ c ∧ r' ≠ d := ⟨r, hrk, hrb, hrc, hrd⟩
        have h2 : ∃ r' : Fin (n + 1), r' ≠ k ∧ r' ≠ a ∧ r' ≠ c ∧ r' ≠ d := ⟨r, hrk, hra, hrc, hrd⟩
        have h3 : ∃ r' : Fin (n + 1), r' ≠ k ∧ r' ≠ a ∧ r' ≠ b ∧ r' ≠ d := ⟨r, hrk, hra, hrb, hrd⟩
        have h4 : ∃ r' : Fin (n + 1), r' ≠ k ∧ r' ≠ a ∧ r' ≠ b ∧ r' ≠ c := ⟨r, hrk, hra, hrb, hrc⟩
        let r' : Fin ((n - 1) + 2) := ⟨r.val, by omega⟩
        let α : (horn n k).toSSet.obj (n - 1) :=
          ⟨⟨fun i => ⟨((coface r').toFun i).val, by omega⟩, fun {_ _} hij => (coface r').monotone hij⟩,
           ⟨r, hrk, fun i heq => coface_ne r' i (Fin.ext (show ((coface r').toFun i).val = r'.val from congrArg (Fin.val : Fin (n + 1) → Nat) heq))⟩⟩
        obtain ⟨ia, hia⟩ := pred_of_ne r' ⟨a.val, by omega⟩ (fun heq => hra (Fin.ext (congrArg Fin.val heq).symm))
        obtain ⟨ib, hib⟩ := pred_of_ne r' ⟨b.val, by omega⟩ (fun heq => hrb (Fin.ext (congrArg Fin.val heq).symm))
        obtain ⟨ic, hic⟩ := pred_of_ne r' ⟨c.val, by omega⟩ (fun heq => hrc (Fin.ext (congrArg Fin.val heq).symm))
        obtain ⟨id_, hid⟩ := pred_of_ne r' ⟨d.val, by omega⟩ (fun heq => hrd (Fin.ext (congrArg Fin.val heq).symm))
        have ea : α.1.toFun ia = a := Fin.ext (show ((coface r').toFun ia).val = a.val from congrArg Fin.val hia)
        have eb : α.1.toFun ib = b := Fin.ext (show ((coface r').toFun ib).val = b.val from congrArg Fin.val hib)
        have ec : α.1.toFun ic = c := Fin.ext (show ((coface r').toFun ic).val = c.val from congrArg Fin.val hic)
        have ed : α.1.toFun id_ = d := Fin.ext (show ((coface r').toFun id_).val = d.val from congrArg Fin.val hid)
        have eq1 : cval' b c d = (f.toFun α).val ib ic id_ := by
          rw [← eb, ← ec, ← ed]; exact (hcval_eq_eval _ _ _ (by rw [eb, ec, ed]; exact h1)).trans (evalHorn_eq α ib ic id_ _)
        have eq2 : cval' a c d = (f.toFun α).val ia ic id_ := by
          rw [← ea, ← ec, ← ed]; exact (hcval_eq_eval _ _ _ (by rw [ea, ec, ed]; exact h2)).trans (evalHorn_eq α ia ic id_ _)
        have eq3 : cval' a b d = (f.toFun α).val ia ib id_ := by
          rw [← ea, ← eb, ← ed]; exact (hcval_eq_eval _ _ _ (by rw [ea, eb, ed]; exact h3)).trans (evalHorn_eq α ia ib id_ _)
        have eq4 : cval' a b c = (f.toFun α).val ia ib ic := by
          rw [← ea, ← eb, ← ec]; exact (hcval_eq_eval _ _ _ (by rw [ea, eb, ec]; exact h4)).trans (evalHorn_eq α ia ib ic _)
        rw [eq1, eq2, eq3, eq4]
        exact (f.toFun α).cocycle ia ib ic id_
      have hcval_cocycle : ∀ a b c d : Fin (n + 1),
          xor (xor (cval' b c d) (cval' a c d)) (xor (cval' a b d) (cval' a b c)) = false := by
        intro a b c d
        by_cases hdup : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
        · have hdeg13 : ∀ x y, cval' x y x = false := fun x y => by rw [hcval_symm23, hcval_deg]
          have hdeg23 : ∀ x y, cval' x y y = false := fun x y => by rw [hcval_symm12, hcval_symm23, hcval_deg]
          rcases hdup with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hcval_deg, hcval_deg]; cases cval' a c d <;> rfl
          · rw [hcval_deg, hdeg13, hcval_symm12 b a d]; cases cval' a b d <;> rfl
          · rw [hdeg13, hdeg13, hcval_symm23 b c a, hcval_symm12 b a c]; cases cval' a b c <;> rfl
          · rw [hcval_deg, hdeg23]; cases cval' a b d <;> rfl
          · rw [hdeg13, hdeg23, hcval_symm23 a c b]; cases cval' a b c <;> rfl
          · rw [hdeg23, hdeg23]; cases cval' a b c <;> rfl
        · by_cases havoid : ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ d
          · rcases havoid with ⟨r, hrk, hra, hrb, hrc, hrd⟩
            exact hcval_cocycle_of_avoid a b c d r hrk hra hrb hrc hrd
          · -- Either `k ∈ {a, b, c, d}` (when `n = 3`) or `k ∉ {a, b, c, d}` (when `n = 4` and `{a, b, c, d} = Fin 5 \ {k}`)!
            by_cases hk_in : k = a ∨ k = b ∨ k = c ∨ k = d
            · -- `n = 3` and `{a, b, c, d} = Fin 4` with `k` one of them! Follows directly from the `else` branch of `cval'`!
              have hcval_else : ∀ x y z : Fin (n + 1),
                  (¬ ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ x ∧ r ≠ y ∧ r ≠ z) →
                  cval' x y z = xor (cval' k y z) (xor (cval' x k z) (cval' x y k)) := by
                intro x y z hnot
                have h3 := (hex_miss_ne x y z).resolve_left hnot
                have hxk : x ≠ k := h3.2.1
                have hyk : y ≠ k := h3.2.2.1
                have hzk : z ≠ k := h3.2.2.2.1
                have hxy : x ≠ y := h3.2.2.2.2.1
                have hyz : y ≠ z := h3.2.2.2.2.2.1
                have hxz : x ≠ z := h3.2.2.2.2.2.2
                rw [hcval_eq_eval k y z ⟨x, hxk, hxk, hxy, hxz⟩,
                    hcval_eq_eval x k z ⟨y, hyk, hxy.symm, hyk, hyz⟩,
                    hcval_eq_eval x y k ⟨z, hzk, hxz.symm, hyz.symm, hzk⟩]
                dsimp only [cval']; rw [dif_neg hnot]
              rcases hk_in with rfl | rfl | rfl | rfl
              · have hnot : ¬ ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ b ∧ r ≠ c ∧ r ≠ d := fun ⟨r, hrk, hrb, hrc, hrd⟩ =>
                  havoid ⟨r, hrk, hrk, hrb, hrc, hrd⟩
                rw [hcval_else b c d hnot, hcval_symm12 b k d, hcval_symm23 b c k, hcval_symm12 b k c]
                cases cval' k c d <;> cases cval' k b d <;> cases cval' k b c <;> rfl
              · have hnot : ¬ ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ c ∧ r ≠ d := fun ⟨r, hrk, hra, hrc, hrd⟩ =>
                  havoid ⟨r, hrk, hra, hrk, hrc, hrd⟩
                rw [hcval_else a c d hnot, hcval_symm23 a c k]
                cases cval' k c d <;> cases cval' a k d <;> cases cval' a k c <;> rfl
              · have hnot : ¬ ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ d := fun ⟨r, hrk, hra, hrb, hrd⟩ =>
                  havoid ⟨r, hrk, hra, hrb, hrk, hrd⟩
                rw [hcval_else a b d hnot, hcval_symm12 k b d]
                cases cval' b k d <;> cases cval' a k d <;> cases cval' a b k <;> rfl
              · have hnot : ¬ ∃ r : Fin (n + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c := fun ⟨r, hrk, hra, hrb, hrc⟩ =>
                  havoid ⟨r, hrk, hra, hrb, hrc, hrk⟩
                rw [hcval_else a b c hnot, hcval_symm12 k b c, hcval_symm23 b k c, hcval_symm23 a k c]
                cases cval' b c k <;> cases cval' a c k <;> cases cval' a b k <;> rfl
            · -- `k ∉ {a, b, c, d}` (so `a, b, c, d ≠ k` and pairwise distinct):
              -- Sum the 4 cocycle identities for `(k,b,c,d)` (avoiding `a`), `(a,k,c,d)` (avoiding `b`),
              -- `(a,b,k,d)` (avoiding `c`), `(a,b,c,k)` (avoiding `d`)!
              have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
                ⟨fun h => hdup (Or.inl h), fun h => hdup (Or.inr (Or.inl h)),
                 fun h => hdup (Or.inr (Or.inr (Or.inl h))),
                 fun h => hdup (Or.inr (Or.inr (Or.inr (Or.inl h)))),
                 fun h => hdup (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                 fun h => hdup (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))⟩
              have hka : a ≠ k := fun h => hk_in (Or.inl h.symm)
              have hkb : b ≠ k := fun h => hk_in (Or.inr (Or.inl h.symm))
              have hkc : c ≠ k := fun h => hk_in (Or.inr (Or.inr (Or.inl h.symm)))
              have hkd : d ≠ k := fun h => hk_in (Or.inr (Or.inr (Or.inr h.symm)))
              have e1 := hcval_cocycle_of_avoid k b c d a hka hka hne.1 hne.2.1 hne.2.2.1
              have e2 := hcval_cocycle_of_avoid a k c d b hkb hne.1.symm hkb hne.2.2.2.1 hne.2.2.2.2.1
              have e3 := hcval_cocycle_of_avoid a b k d c hkc hne.2.1.symm hne.2.2.2.1.symm hkc hne.2.2.2.2.2
              have e4 := hcval_cocycle_of_avoid a b c k d hkd hne.2.2.1.symm hne.2.2.2.2.1.symm hne.2.2.2.2.2.symm hkd
              -- Align symmetric triples in `e1..e4`
              rw [hcval_symm12 a k d, hcval_symm12 a k c] at e2
              rw [hcval_symm12 b k d, hcval_symm12 a k d, hcval_symm23 a b k, hcval_symm12 a k b] at e3
              rw [hcval_symm23 b c k, hcval_symm12 b k c, hcval_symm23 a c k, hcval_symm12 a k c, hcval_symm23 a b k, hcval_symm12 a k b] at e4
              -- Now XOR all four equations in `Bool`!
              generalize cval' b c d = x1 at e1 ⊢
              generalize cval' a c d = x2 at e2 ⊢
              generalize cval' a b d = x3 at e3 ⊢
              generalize cval' a b c = x4 at e4 ⊢
              generalize cval' k c d = y1 at e1 e2
              generalize cval' k b d = y2 at e1 e3
              generalize cval' k b c = y3 at e1 e4
              generalize cval' k a d = y4 at e2 e3
              generalize cval' k a c = y5 at e2 e4
              generalize cval' k a b = y6 at e3 e4
              have hsol : ∀ p q r s : Bool, xor (xor p q) (xor r s) = false → p = xor q (xor r s) := by decide
              have hsol2 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = false → q = xor p (xor r s) := by decide
              have hsol3 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = false → r = xor (xor p q) s := by decide
              have hsol4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = false → s = xor (xor p q) r := by decide
              rw [hsol _ _ _ _ e1, hsol2 _ _ _ _ e2, hsol3 _ _ _ _ e3, hsol4 _ _ _ _ e4]
              cases y1 <;> cases y2 <;> cases y3 <;> cases y4 <;> cases y5 <;> cases y6 <;> rfl
      refine ⟨⟨cval', hcval_symm12, hcval_symm23, hcval_deg, hcval_cocycle⟩, ?_⟩
      intro m α
      apply Cocycle2.ext
      intro i j l
      rcases α.2 with ⟨r, hrk, hmiss⟩
      have h : ∃ r' : Fin (n + 1), r' ≠ k ∧ r' ≠ α.1.toFun i ∧ r' ≠ α.1.toFun j ∧ r' ≠ α.1.toFun l :=
        ⟨r, hrk, (hmiss i).symm, (hmiss j).symm, (hmiss l).symm⟩
      change cval' (α.1.toFun i) (α.1.toFun j) (α.1.toFun l) = (f.toFun α).val i j l
      rw [hcval_eq_eval _ _ _ h]
      exact evalHorn_eq α i j l h
  obtain ⟨c, hc⟩ := hex_c
  refine ⟨{ toFun := fun α => KZ2_2.map α c, naturality := fun _ _ => rfl }, ?_, ?_⟩
  · apply SSetHom.ext; intro m α; exact hc α
  · apply SSetHom.ext; intro _ _; apply MonoMap.ext; intro _; exact Fin.ext (by omega)

/-- The `r`-th 2-face of `∂Δ³ ⊆ N([3])` as a 2-simplex of `(nerveBoundary 3).toSSet`. -/
private def bd3Face (r : Fin 4) : (nerveBoundary 3).toSSet.obj 2 :=
  ⟨{ obj := (coface r).toFun
     hom := fun hij => ⟨(coface r).monotone hij⟩
     hom_id := fun _ => rfl
     hom_comp := fun _ _ => rfl },
   ⟨r, coface_ne r⟩⟩

/-- `ℤ/2` 2-cocycle obstruction `obs(g) ∈ Bool` for a map `g : ∂Δ³ → K(ℤ/2, 2)`. -/
private def obs (g : SSetHom (nerveBoundary 3).toSSet KZ2_2) : Bool :=
  xor (xor ((g.toFun (bd3Face 0)).val 0 1 2) ((g.toFun (bd3Face 1)).val 0 1 2))
      (xor ((g.toFun (bd3Face 2)).val 0 1 2) ((g.toFun (bd3Face 3)).val 0 1 2))

private theorem obs_of_extends (f : SSetHom (nerve (posetCat 3)) KZ2_2) :
    obs (f.comp (nerveBoundary 3).incl) = false := by
  let id3 : (nerve (posetCat 3)).obj 3 :=
    { obj := fun i => i
      hom := fun hij => ⟨hij⟩
      hom_id := fun _ => rfl
      hom_comp := fun _ _ => rfl }
  have hface : ∀ r : Fin 4, (bd3Face r).1 = (nerve (posetCat 3)).map (coface r) id3 := fun _ => rfl
  have hval : ∀ r : Fin 4,
      ((f.comp (nerveBoundary 3).incl).toFun (bd3Face r)).val 0 1 2 =
        (f.toFun id3).val ((coface r).toFun 0) ((coface r).toFun 1) ((coface r).toFun 2) := by
    intro r
    change (f.toFun ((nerve (posetCat 3)).map (coface r) id3)).val 0 1 2 = _
    rw [f.naturality (coface r) id3]; rfl
  unfold obs
  rw [hval 0, hval 1, hval 2, hval 3]
  exact (f.toFun id3).cocycle 0 1 2 3

/-- The 3-simplex `prismSimplex r s` of `∂Δ³ × J` corresponding to the `s`-th tetrahedron (`s ∈ {0, 1, 2}`)
of the triangular prism `(bd3Face r) × Δ¹`. -/
private def prismSimplex (r : Fin 4) (s : Fin 3) :
    (prodSSet (nerveBoundary 3).toSSet walkingIso).obj 3 :=
  let α : MonoMap 3 2 :=
    match s.val with
    | 0 => ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 2, by decide⟩
    | 1 => ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 2, by decide⟩
    | _ => ⟨fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 2, by decide⟩
  let w : walkingIso.obj 3 :=
    { obj := fun i =>
        match s.val with
        | 0 => decide (3 ≤ i.val)
        | 1 => decide (2 ≤ i.val)
        | _ => decide (1 ≤ i.val)
      hom := fun _ => PUnit.unit
      hom_id := fun _ => rfl
      hom_comp := fun _ _ => rfl }
  ((nerveBoundary 3).toSSet.map α (bd3Face r), w)

/-- For any `H : ∂Δ³ × J → KZ2_2`, the prism difference on face `r` equals the XOR of its 3 vertical
side rectangles (6 triangles), which cancel pairwise across the 4 faces of `∂Δ³`! -/
private theorem obs_invariant_joyalHomotopic {g₁ g₂ : SSetHom (nerveBoundary 3).toSSet KZ2_2}
    (h : JoyalHomotopic g₁ g₂) : obs g₁ = obs g₂ := by
  rcases h with ⟨H, h0, h1⟩
  -- For any two `3`-simplices `p₁, p₂` of `∂Δ³ × J` and 2-faces `d^a p₁ = d^b p₂`, `H p₁` and `H p₂`
  -- agree on that 2-face by naturality of `H`!
  have hface_eq : ∀ (r₁ r₂ : Fin 4) (s₁ s₂ : Fin 3) (d₁ d₂ : Fin 4),
      (prodSSet (nerveBoundary 3).toSSet walkingIso).map (coface d₁) (prismSimplex r₁ s₁) =
      (prodSSet (nerveBoundary 3).toSSet walkingIso).map (coface d₂) (prismSimplex r₂ s₂) →
      (H.toFun (prismSimplex r₁ s₁)).val ((coface d₁).toFun 0) ((coface d₁).toFun 1) ((coface d₁).toFun 2) =
      (H.toFun (prismSimplex r₂ s₂)).val ((coface d₂).toFun 0) ((coface d₂).toFun 1) ((coface d₂).toFun 2) := by
    intro r₁ r₂ s₁ s₂ d₁ d₂ heq
    have hnat1 := congrArg (fun c : Cocycle2 2 => c.val 0 1 2) (H.naturality (coface d₁) (prismSimplex r₁ s₁))
    have hnat2 := congrArg (fun c : Cocycle2 2 => c.val 0 1 2) (H.naturality (coface d₂) (prismSimplex r₂ s₂))
    exact hnat1.symm.trans ((congrArg (fun x => (H.toFun x).val 0 1 2) heq).trans hnat2)
  -- Helper to check equality of 2-simplices in `∂Δ³ × J` by vertex coordinates
  have hsimp2_eq : ∀ {x₁ x₂ : (prodSSet (nerveBoundary 3).toSSet walkingIso).obj 2},
      (∀ i : Fin 3, x₁.1.1.obj i = x₂.1.1.obj i) →
      (∀ i : Fin 3, x₁.2.obj i = x₂.2.obj i) → x₁ = x₂ := by
    intro x₁ x₂ h1 h2
    exact Prod.ext (Subtype.ext (posetNerveSimplex_ext h1)) (walkingIso_ext h2)
  -- Bottom and top caps of prism `r`
  have hbot : ∀ r : Fin 4,
      (H.toFun (prismSimplex r 0)).val 0 1 2 = (g₁.toFun (bd3Face r)).val 0 1 2 := by
    intro r
    have hmap : (prodSSet (nerveBoundary 3).toSSet walkingIso).map (coface 3) (prismSimplex r 0) =
        (bd3Face r, constWalkingIso false 2) := by
      apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;>
        (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl)
    have hnat := congrArg (fun c : Cocycle2 2 => c.val 0 1 2) (H.naturality (coface 3) (prismSimplex r 0))
    rw [hmap, h0 (bd3Face r)] at hnat
    exact hnat.symm
  have htop : ∀ r : Fin 4,
      (H.toFun (prismSimplex r 2)).val 1 2 3 = (g₂.toFun (bd3Face r)).val 0 1 2 := by
    intro r
    have hmap : (prodSSet (nerveBoundary 3).toSSet walkingIso).map (coface 0) (prismSimplex r 2) =
        (bd3Face r, constWalkingIso true 2) := by
      apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;>
        (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl)
    have hnat := congrArg (fun c : Cocycle2 2 => c.val 0 1 2) (H.naturality (coface 0) (prismSimplex r 2))
    rw [hmap, h1 (bd3Face r)] at hnat
    exact hnat.symm
  -- Interior diagonals inside each prism `r`
  have hdiag01 : ∀ r : Fin 4,
      (H.toFun (prismSimplex r 0)).val 0 1 3 = (H.toFun (prismSimplex r 1)).val 0 1 3 := by
    intro r
    exact hface_eq r r 0 1 2 2 (by
      apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;>
        (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  have hdiag12 : ∀ r : Fin 4,
      (H.toFun (prismSimplex r 1)).val 0 2 3 = (H.toFun (prismSimplex r 2)).val 0 2 3 := by
    intro r
    exact hface_eq r r 1 2 1 1 (by
      apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;>
        (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  -- 12 pairs of shared vertical side triangles (6 edges × 2 triangles per rectangle)!
  -- Edge (0,1): shared by faces r=2 (vertices 0,1,3 -> local 0,1) and r=3 (vertices 0,1,2 -> local 0,1)
  have he01_a : (H.toFun (prismSimplex 2 1)).val 0 1 2 = (H.toFun (prismSimplex 3 1)).val 0 1 2 :=
    hface_eq 2 3 1 1 3 3 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  have he01_b : (H.toFun (prismSimplex 2 2)).val 0 1 2 = (H.toFun (prismSimplex 3 2)).val 0 1 2 :=
    hface_eq 2 3 2 2 3 3 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  -- Edge (0,2): shared by faces r=1 (vertices 0,2,3 -> local 0,1) and r=3 (vertices 0,1,2 -> local 0,2)
  have he02_a : (H.toFun (prismSimplex 1 1)).val 0 1 2 = (H.toFun (prismSimplex 3 0)).val 0 2 3 :=
    hface_eq 1 3 1 0 3 1 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  have he02_b : (H.toFun (prismSimplex 1 2)).val 0 1 2 = (H.toFun (prismSimplex 3 2)).val 0 1 3 :=
    hface_eq 1 3 2 2 3 2 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  -- Edge (0,3): shared by faces r=1 (vertices 0,2,3 -> local 0,2) and r=2 (vertices 0,1,3 -> local 0,2)
  have he03_a : (H.toFun (prismSimplex 1 0)).val 0 2 3 = (H.toFun (prismSimplex 2 0)).val 0 2 3 :=
    hface_eq 1 2 0 0 1 1 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  have he03_b : (H.toFun (prismSimplex 1 2)).val 0 1 3 = (H.toFun (prismSimplex 2 2)).val 0 1 3 :=
    hface_eq 1 2 2 2 2 2 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  -- Edge (1,2): shared by faces r=0 (vertices 1,2,3 -> local 0,1) and r=3 (vertices 0,1,2 -> local 1,2)
  have he12_a : (H.toFun (prismSimplex 0 1)).val 0 1 2 = (H.toFun (prismSimplex 3 0)).val 1 2 3 :=
    hface_eq 0 3 1 0 3 0 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  have he12_b : (H.toFun (prismSimplex 0 2)).val 0 1 2 = (H.toFun (prismSimplex 3 1)).val 1 2 3 :=
    hface_eq 0 3 2 1 3 0 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  -- Edge (1,3): shared by faces r=0 (vertices 1,2,3 -> local 0,2) and r=2 (vertices 0,1,3 -> local 1,2)
  have he13_a : (H.toFun (prismSimplex 0 0)).val 0 2 3 = (H.toFun (prismSimplex 2 0)).val 1 2 3 :=
    hface_eq 0 2 0 0 1 0 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  have he13_b : (H.toFun (prismSimplex 0 2)).val 0 1 3 = (H.toFun (prismSimplex 2 1)).val 1 2 3 :=
    hface_eq 0 2 2 1 2 0 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  -- Edge (2,3): shared by faces r=0 (vertices 1,2,3 -> local 1,2) and r=1 (vertices 0,2,3 -> local 1,2)
  have he23_a : (H.toFun (prismSimplex 0 0)).val 1 2 3 = (H.toFun (prismSimplex 1 0)).val 1 2 3 :=
    hface_eq 0 1 0 0 0 0 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  have he23_b : (H.toFun (prismSimplex 0 1)).val 1 2 3 = (H.toFun (prismSimplex 1 1)).val 1 2 3 :=
    hface_eq 0 1 1 1 0 0 (by apply hsimp2_eq <;> intro i <;> rcases i with ⟨iv, hiv⟩ <;> (have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := (by omega); rcases hi with rfl | rfl | rfl <;> rfl))
  -- Combine the 3 cocycle equations for each prism `r`:
  -- `g₁(r) ^^ g₂(r) = side01_a(r) ^^ side01_b(r) ^^ side02_a(r) ^^ side02_b(r) ^^ side12_a(r) ^^ side12_b(r)`
  have hprism : ∀ r : Fin 4,
      xor ((g₁.toFun (bd3Face r)).val 0 1 2) ((g₂.toFun (bd3Face r)).val 0 1 2) =
        xor (xor ((H.toFun (prismSimplex r 0)).val 1 2 3) ((H.toFun (prismSimplex r 0)).val 0 2 3))
            (xor (xor ((H.toFun (prismSimplex r 1)).val 1 2 3) ((H.toFun (prismSimplex r 1)).val 0 1 2))
                 (xor ((H.toFun (prismSimplex r 2)).val 0 1 3) ((H.toFun (prismSimplex r 2)).val 0 1 2))) := by
    intro r
    have c0 := (H.toFun (prismSimplex r 0)).cocycle 0 1 2 3
    have c1 := (H.toFun (prismSimplex r 1)).cocycle 0 1 2 3
    have c2 := (H.toFun (prismSimplex r 2)).cocycle 0 1 2 3
    rw [hbot r] at c0
    rw [htop r] at c2
    rw [← hdiag01 r] at c1
    rw [← hdiag12 r] at c2
    generalize (g₁.toFun (bd3Face r)).val 0 1 2 = b0 at c0 ⊢
    generalize (g₂.toFun (bd3Face r)).val 0 1 2 = t0 at c2 ⊢
    generalize (H.toFun (prismSimplex r 0)).val 0 1 3 = d1 at c0 c1
    generalize (H.toFun (prismSimplex r 1)).val 0 2 3 = d2 at c1 c2
    generalize (H.toFun (prismSimplex r 0)).val 1 2 3 = s1 at c0 ⊢
    generalize (H.toFun (prismSimplex r 0)).val 0 2 3 = s2 at c0 ⊢
    generalize (H.toFun (prismSimplex r 1)).val 1 2 3 = s3 at c1 ⊢
    generalize (H.toFun (prismSimplex r 1)).val 0 1 2 = s4 at c1 ⊢
    generalize (H.toFun (prismSimplex r 2)).val 0 1 3 = s5 at c2 ⊢
    generalize (H.toFun (prismSimplex r 2)).val 0 1 2 = s6 at c2 ⊢
    have hsol4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = false → s = xor (xor p q) r := by decide
    have hsol3 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = false → r = xor (xor p q) s := by decide
    have hsol1 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = false → p = xor q (xor r s) := by decide
    rw [hsol4 _ _ _ _ c0, hsol1 _ _ _ _ c2, hsol3 _ _ _ _ c1]
    have hkill : ∀ a b c d e f g : Bool,
        xor (xor (xor a b) (xor (xor c g) d)) (xor g (xor e f)) =
        xor (xor a b) (xor (xor c d) (xor e f)) := by
      intro a b c d e f g
      cases g <;> cases xor a b <;> cases c <;> cases d <;> cases xor e f <;> rfl
    exact hkill s1 s2 s3 s4 s5 s6 d2
  -- Now XOR `hprism 0, 1, 2, 3` using the 12 edge cancellations!
  have h0' := hprism 0
  have h1' := hprism 1
  have h2' := hprism 2
  have h3' := hprism 3
  rw [he23_a, he13_a, he23_b, he12_a, he13_b, he12_b] at h0'
  rw [he03_a, he02_a, he03_b, he02_b] at h1'
  rw [he01_a, he01_b] at h2'
  -- All 12 side variables appear in pairs across `h0', h1', h2', h3'`!
  have hxor_cancel : ∀ a b : Bool, xor a b = false → a = b := by
    intro a b; cases a <;> cases b <;> decide
  apply hxor_cancel
  -- `obs g₁ ^^ obs g₂ = (g₁ 0 ^^ g₂ 0) ^^ (g₁ 1 ^^ g₂ 1) ^^ (g₁ 2 ^^ g₂ 2) ^^ (g₁ 3 ^^ g₂ 3)`
  have hrearr : xor (obs g₁) (obs g₂) =
      xor (xor (xor ((g₁.toFun (bd3Face 0)).val 0 1 2) ((g₂.toFun (bd3Face 0)).val 0 1 2))
               (xor ((g₁.toFun (bd3Face 1)).val 0 1 2) ((g₂.toFun (bd3Face 1)).val 0 1 2)))
          (xor (xor ((g₁.toFun (bd3Face 2)).val 0 1 2) ((g₂.toFun (bd3Face 2)).val 0 1 2))
               (xor ((g₁.toFun (bd3Face 3)).val 0 1 2) ((g₂.toFun (bd3Face 3)).val 0 1 2))) := by
    unfold obs
    have h4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor p r) (xor q s) := by decide
    have ha := h4 ((g₁.toFun (bd3Face 0)).val 0 1 2) ((g₁.toFun (bd3Face 1)).val 0 1 2) ((g₂.toFun (bd3Face 0)).val 0 1 2) ((g₂.toFun (bd3Face 1)).val 0 1 2)
    have hb := h4 ((g₁.toFun (bd3Face 2)).val 0 1 2) ((g₁.toFun (bd3Face 3)).val 0 1 2) ((g₂.toFun (bd3Face 2)).val 0 1 2) ((g₂.toFun (bd3Face 3)).val 0 1 2)
    exact (h4 _ _ _ _).trans (by rw [ha, hb])
  rw [hrearr, h0', h1', h2', h3']
  -- Cancel the 12 matching pairs by associativity/commutativity of `xor`!
  have hcancel12 : ∀ a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : Bool,
      xor (xor (xor (xor a1 a2) (xor (xor a3 a4) (xor a5 a6)))
               (xor (xor a1 b1) (xor (xor a3 b2) (xor b3 b4))))
          (xor (xor (xor a2 b1) (xor (xor a5 b5) (xor b3 b6)))
               (xor (xor a4 b2) (xor (xor a6 b5) (xor b4 b6)))) = false := by
    intro a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
    have hleft : xor (xor (xor a1 a2) (xor (xor a3 a4) (xor a5 a6)))
                     (xor (xor a1 b1) (xor (xor a3 b2) (xor b3 b4))) =
                 xor (xor a2 b1) (xor (xor a4 b2) (xor (xor a5 a6) (xor b3 b4))) := by
      have h1 : ∀ x y z w : Bool, xor (xor x y) (xor x z) = xor y z := by decide
      have h2 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor p r) (xor q s) := by decide
      rw [h2 (xor a1 a2) _ (xor a1 b1) _, h1 a1 a2 b1 b1, h2 (xor a3 a4) _ (xor a3 b2) _, h1 a3 a4 b2 b2]
    have hright : xor (xor (xor a2 b1) (xor (xor a5 b5) (xor b3 b6)))
                      (xor (xor a4 b2) (xor (xor a6 b5) (xor b4 b6))) =
                  xor (xor a2 b1) (xor (xor a4 b2) (xor (xor a5 a6) (xor b3 b4))) := by
      have h1 : ∀ x y z : Bool, xor (xor y x) (xor z x) = xor y z := by decide
      have h2 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor p r) (xor q s) := by decide
      have ha : ∀ x y z : Bool, xor (xor x y) z = xor x (xor y z) := by decide
      rw [h2 (xor a2 b1) _ (xor a4 b2) _, h2 (xor a5 b5) _ (xor a6 b5) _, h1 b5 a5 a6, h1 b6 b3 b4, ha]
    rw [hleft, hright]
    cases xor (xor a2 b1) (xor (xor a4 b2) (xor (xor a5 a6) (xor b3 b4))) <;> rfl
  exact hcancel12 _ _ _ _ _ _ _ _ _ _ _ _

private theorem obs_invariant_joyalEquivRel {g₁ g₂ : SSetHom (nerveBoundary 3).toSSet KZ2_2}
    (h : JoyalEquivRel g₁ g₂) : obs g₁ = obs g₂ := by
  induction h with
  | refl => rfl
  | step _ hstep ih => exact ih.trans (obs_invariant_joyalHomotopic hstep)

/-- Explicit non-extendable `ℤ/2` 2-cocycle `g_bad : ∂Δ³ → K(ℤ/2, 2)` with `obs g_bad = true`. -/
private def gBad : SSetHom (nerveBoundary 3).toSSet KZ2_2 where
  toFun := fun {m} σ =>
    { val := fun i j l =>
        decide ((σ.1.obj i).val ≠ 0 ∧ (σ.1.obj j).val ≠ 0 ∧ (σ.1.obj l).val ≠ 0 ∧
                (σ.1.obj i).val ≠ (σ.1.obj j).val ∧ (σ.1.obj j).val ≠ (σ.1.obj l).val ∧ (σ.1.obj i).val ≠ (σ.1.obj l).val)
      symm12 := fun i j l => by
        simp only [decide_eq_decide]
        exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h2, h1, h3, h4.symm, h6, h5⟩,
               fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h2, h1, h3, h4.symm, h6, h5⟩⟩
      symm23 := fun i j l => by
        simp only [decide_eq_decide]
        exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h3, h2, h6, h5.symm, h4⟩,
               fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h3, h2, h6, h5.symm, h4⟩⟩
      deg := fun i j => by simp
      cocycle := fun i j l p => by
        rcases σ.2 with ⟨r, hr⟩
        by_cases hr0 : r = 0
        · subst hr0
          have hi : (σ.1.obj i).val < 4 := (σ.1.obj i).isLt
          have hj : (σ.1.obj j).val < 4 := (σ.1.obj j).isLt
          have hl : (σ.1.obj l).val < 4 := (σ.1.obj l).isLt
          have hp : (σ.1.obj p).val < 4 := (σ.1.obj p).isLt
          have hi0 : (σ.1.obj i).val ≠ 0 := fun h => hr i (Fin.ext h)
          have hj0 : (σ.1.obj j).val ≠ 0 := fun h => hr j (Fin.ext h)
          have hl0 : (σ.1.obj l).val ≠ 0 := fun h => hr l (Fin.ext h)
          have hp0 : (σ.1.obj p).val ≠ 0 := fun h => hr p (Fin.ext h)
          generalize (σ.1.obj i).val = av at hi hi0 ⊢
          generalize (σ.1.obj j).val = bv at hj hj0 ⊢
          generalize (σ.1.obj l).val = cv at hl hl0 ⊢
          generalize (σ.1.obj p).val = dv at hp hp0 ⊢
          have : av = 1 ∨ av = 2 ∨ av = 3 := by omega
          have : bv = 1 ∨ bv = 2 ∨ bv = 3 := by omega
          have : cv = 1 ∨ cv = 2 ∨ cv = 3 := by omega
          have : dv = 1 ∨ dv = 2 ∨ dv = 3 := by omega
          rcases ‹av = 1 ∨ _› with rfl | rfl | rfl <;>
            rcases ‹bv = 1 ∨ _› with rfl | rfl | rfl <;>
            rcases ‹cv = 1 ∨ _› with rfl | rfl | rfl <;>
            rcases ‹dv = 1 ∨ _› with rfl | rfl | rfl <;> decide
        · have hall_false : ∀ x y z : Fin (m + 1),
              decide ((σ.1.obj x).val ≠ 0 ∧ (σ.1.obj y).val ≠ 0 ∧ (σ.1.obj z).val ≠ 0 ∧
                      (σ.1.obj x).val ≠ (σ.1.obj y).val ∧ (σ.1.obj y).val ≠ (σ.1.obj z).val ∧ (σ.1.obj x).val ≠ (σ.1.obj z).val) = false := by
            intro x y z
            rw [decide_eq_false_iff_not]
            rintro ⟨h0x, h0y, h0z, h12, h23, h13⟩
            have hx := (σ.1.obj x).isLt; have hy := (σ.1.obj y).isLt; have hz := (σ.1.obj z).isLt
            have hrx : (σ.1.obj x).val ≠ r.val := fun h => hr x (Fin.ext h)
            have hry : (σ.1.obj y).val ≠ r.val := fun h => hr y (Fin.ext h)
            have hrz : (σ.1.obj z).val ≠ r.val := fun h => hr z (Fin.ext h)
            have hr0' : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
            have hrlt := r.isLt
            omega
          rw [hall_false j l p, hall_false i l p, hall_false i j p, hall_false i j l]
          rfl }
  naturality := fun _ _ => rfl

private theorem obs_gBad : obs gBad = true := by
  decide

/-- **Part (4)**: `∂Δ³ ↪ N([3])` is bijective in degrees `≤ 2` yet NOT a Joyal equivalence. -/
private theorem part4_boundary3_obstruction :
    (IsMono (nerveBoundary 3).incl ∧
      ∀ {m : Nat}, m ≤ 2 → ∀ σ : (nerve (posetCat 3)).obj m, ∃ x, (nerveBoundary 3).incl.toFun x = σ) ∧
    ¬ IsJoyalEquiv (nerveBoundary 3).incl := by
  refine ⟨⟨SubSSet.incl_isMono (nerveBoundary 3), ?_⟩, ?_⟩
  · intro m hm σ
    have hmem : (nerveBoundary 3).mem σ := by
      -- `σ.obj : Fin (m + 1) → Fin 4` has at most 3 values (`m ≤ 2`), so it misses at least one vertex in `Fin 4`
      by_cases h0 : ∀ i : Fin (m + 1), σ.obj i ≠ (0 : Fin 4)
      · exact ⟨0, h0⟩
      · by_cases h1 : ∀ i : Fin (m + 1), σ.obj i ≠ (1 : Fin 4)
        · exact ⟨1, h1⟩
        · by_cases h2 : ∀ i : Fin (m + 1), σ.obj i ≠ (2 : Fin 4)
          · exact ⟨2, h2⟩
          · refine ⟨3, fun i hi3 => ?_⟩
            -- `σ` hits `0, 1, 2, 3`, impossible since `m + 1 ≤ 3`!
            have e0 : ∃ i0 : Fin (m + 1), σ.obj i0 = (0 : Fin 4) := by
              apply Classical.byContradiction; intro hno; exact h0 (fun i hi => hno ⟨i, hi⟩)
            have e1 : ∃ i1 : Fin (m + 1), σ.obj i1 = (1 : Fin 4) := by
              apply Classical.byContradiction; intro hno; exact h1 (fun i hi => hno ⟨i, hi⟩)
            have e2 : ∃ i2 : Fin (m + 1), σ.obj i2 = (2 : Fin 4) := by
              apply Classical.byContradiction; intro hno; exact h2 (fun i hi => hno ⟨i, hi⟩)
            rcases e0 with ⟨i0, hi0⟩; rcases e1 with ⟨i1, hi1⟩; rcases e2 with ⟨i2, hi2⟩
            have h01 : i0.val ≠ i1.val := fun h => by have := Fin.ext h; rw [this, hi1] at hi0; cases hi0
            have h02 : i0.val ≠ i2.val := fun h => by have := Fin.ext h; rw [this, hi2] at hi0; cases hi0
            have h12 : i1.val ≠ i2.val := fun h => by have := Fin.ext h; rw [this, hi2] at hi1; cases hi1
            have h03 : i0.val ≠ i.val := fun h => by have := Fin.ext h; rw [this, hi3] at hi0; cases hi0
            have h13 : i1.val ≠ i.val := fun h => by have := Fin.ext h; rw [this, hi3] at hi1; cases hi1
            have h23 : i2.val ≠ i.val := fun h => by have := Fin.ext h; rw [this, hi3] at hi2; cases hi2
            have := i0.isLt; have := i1.isLt; have := i2.isLt; have := i.isLt
            omega
    exact ⟨⟨σ, hmem⟩, rfl⟩
  · intro hjoy
    obtain ⟨hsurj, _⟩ := hjoy KZ2_2 isQuasicat_KZ2_2
    obtain ⟨f, hf⟩ := hsurj gBad
    have heq := obs_invariant_joyalEquivRel hf
    rw [obs_of_extends f, obs_gBad] at heq
    cases heq

end Boundary3Obstruction

end OMA.P_mo_195276

/-- Official solution theorem matching `OMA.S_mo_195276.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_195276.main :=
  ⟨OMA.P_mo_195276.part1_innerAnodyne_implies_joyalEquiv,
   OMA.P_mo_195276.part2_filtration_criterion,
   OMA.P_mo_195276.part3_segalSpine,
   OMA.P_mo_195276.part4_boundary3_obstruction⟩
