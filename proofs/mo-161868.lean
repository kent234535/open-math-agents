import OMAStatements.S_mo_161868

namespace OMA.P_mo_161868

open OMA.S_mo_161868
open Classical

/-! ### 1. Basic Order and Tree Lemmas -/

private theorem lt_asymm (K : CardinalOrder) {a b : K.Idx}
    (hab : K.lt a b) (hba : K.lt b a) : False :=
  K.lt_irrefl a (K.lt_trans hab hba)

private theorem lt_ne (K : CardinalOrder) {a b : K.Idx} (h : K.lt a b) : a ≠ b :=
  fun heq => K.lt_irrefl a (heq ▸ h)

private theorem wf_min (K : CardinalOrder) (P : K.Idx → Prop) (hne : ∃ a, P a) :
    ∃ m : K.Idx, P m ∧ ∀ y : K.Idx, K.lt y m → ¬ P y := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x : K.Idx, ¬ P x := by
    intro x
    refine K.wf.induction (C := fun x => ¬ P x) x ?_
    intro z ih hz
    apply hno
    exact ⟨z, hz, fun y hy => ih y hy⟩
  rcases hne with ⟨a, ha⟩
  exact hall a ha

private theorem hasSizeLt_mono (K : CardinalOrder) {α : Type} {S₁ S₂ : α → Prop}
    (hsub : ∀ x, S₁ x → S₂ x) (h : HasSizeLt K S₂) : HasSizeLt K S₁ := by
  rcases h with ⟨β, f, hf⟩
  refine ⟨β, fun x => f ⟨x.val, hsub x.val x.property⟩, ?_⟩
  intro x y hxy
  have heq : (⟨x.val, hsub x.val x.property⟩ : { z : α // S₂ z }) = ⟨y.val, hsub y.val y.property⟩ := hf hxy
  exact Subtype.ext (congrArg (fun z : { z : α // S₂ z } => z.val) heq)

private theorem pred_unique {K : CardinalOrder} (T : KTree K) {x₁ x₂ y : T.Node}
    (h1 : T.tlt x₁ y) (h2 : T.tlt x₂ y) (hl : T.level x₁ = T.level x₂) : x₁ = x₂ := by
  rcases T.pred_linear h1 h2 with heq | hlt | hgt
  · exact heq
  · exfalso; have hm := T.level_mono hlt; rw [hl] at hm; exact K.lt_irrefl _ hm
  · exfalso; have hm := T.level_mono hgt; rw [hl] at hm; exact K.lt_irrefl _ hm

private noncomputable def predAt {K : CardinalOrder} (T : KTree K) (y : T.Node)
    (α : K.Idx) (h : K.lt α (T.level y)) : T.Node :=
  Classical.choose (T.pred_level y α h)

private theorem predAt_tlt {K : CardinalOrder} (T : KTree K) (y : T.Node)
    (α : K.Idx) (h : K.lt α (T.level y)) : T.tlt (predAt T y α h) y :=
  (Classical.choose_spec (T.pred_level y α h)).1

private theorem predAt_level {K : CardinalOrder} (T : KTree K) (y : T.Node)
    (α : K.Idx) (h : K.lt α (T.level y)) : T.level (predAt T y α h) = α :=
  (Classical.choose_spec (T.pred_level y α h)).2

private theorem predAt_eq {K : CardinalOrder} (T : KTree K) {x y : T.Node}
    (hxy : T.tlt x y) (α : K.Idx) (hl : T.level x = α) (h : K.lt α (T.level y)) :
    predAt T y α h = x :=
  pred_unique T (predAt_tlt T y α h) hxy ((predAt_level T y α h).trans hl.symm)

private theorem predAt_trans {K : CardinalOrder} (T : KTree K) {y z : T.Node}
    (hyz : T.tlt y z) (α : K.Idx) (hy : K.lt α (T.level y)) :
    predAt T y α hy = predAt T z α (K.lt_trans hy (T.level_mono hyz)) :=
  (predAt_eq T (T.tlt_trans (predAt_tlt T y α hy) hyz) α (predAt_level T y α hy) _).symm

private noncomputable def ancOrSelf {K : CardinalOrder} (T : KTree K) (y : T.Node)
    (α : K.Idx) (_ : K.lt α (T.level y) ∨ α = T.level y) : T.Node :=
  if hlt : K.lt α (T.level y) then predAt T y α hlt else y

private theorem ancOrSelf_level {K : CardinalOrder} (T : KTree K) (y : T.Node)
    (α : K.Idx) (h : K.lt α (T.level y) ∨ α = T.level y) :
    T.level (ancOrSelf T y α h) = α := by
  dsimp only [ancOrSelf]
  split
  · exact predAt_level T y α _
  · rcases h with hlt | heq
    · contradiction
    · exact heq.symm

private theorem ancOrSelf_predAt {K : CardinalOrder} (T : KTree K) (y : T.Node)
    {α γ : K.Idx} (hγ : K.lt γ (T.level y))
    (hαγ : K.lt α (T.level (predAt T y γ hγ)) ∨ α = T.level (predAt T y γ hγ))
    (hαy : K.lt α (T.level y) ∨ α = T.level y) :
    ancOrSelf T (predAt T y γ hγ) α hαγ = ancOrSelf T y α hαy := by
  have hαlt : K.lt α (T.level y) := by
    rw [predAt_level] at hαγ
    rcases hαγ with h | h
    · exact K.lt_trans h hγ
    · exact h ▸ hγ
  dsimp only [ancOrSelf]
  rw [dif_pos hαlt]
  split
  · exact predAt_trans T (predAt_tlt T y γ hγ) α _
  · rcases hαγ with h | h
    · contradiction
    · exact (predAt_eq T (predAt_tlt T y γ hγ) α h.symm hαlt).symm

/-! ### 2. Souslin Trees, Aronszajn Trees, and the Tree Property -/

private theorem cofinalBranch_not_small (K : CardinalOrder) (T : KTree K)
    (B : T.Node → Prop) (hB : IsCofinalBranch K T B) : ¬ HasSizeLt K B := by
  rintro ⟨β, f, hf⟩
  apply K.no_inj_below β
  let pick : K.Idx → { x : T.Node // B x } := fun α =>
    ⟨Classical.choose (hB.2 α), (Classical.choose_spec (hB.2 α)).1⟩
  refine ⟨fun α => f (pick α), ?_⟩
  intro α₁ α₂ heq
  have hp : pick α₁ = pick α₂ := hf heq
  have h1 : T.level (pick α₁).val = α₁ := (Classical.choose_spec (hB.2 α₁)).2
  have h2 : T.level (pick α₂).val = α₂ := (Classical.choose_spec (hB.2 α₂)).2
  rw [← h1, ← h2, hp]

private theorem souslin_is_aronszajn (K : CardinalOrder) (T : KTree K)
    (hS : IsSouslinTree K T) : IsAronszajnTree K T :=
  ⟨hS.1, fun ⟨B, hB⟩ => cofinalBranch_not_small K T B hB (hS.2.1 B hB.1)⟩

private theorem treeProperty_implies_noSouslin (K : CardinalOrder)
    (hTP : HasTreeProperty K) : NoSouslinTrees K := by
  intro T hS
  have hA := souslin_is_aronszajn K T hS
  exact hA.2 (hTP T hA.1)

/-! ### 3. Erdős–Tarski (⇒): Weak Compactness Implies the Tree Property -/

private noncomputable def levelInj {K : CardinalOrder} (T : KTree K)
    (hT : IsKappaTree K T) (α : K.Idx) :
    { x : T.Node // T.level x = α } → { γ : K.Idx // K.lt γ (Classical.choose (hT.2 α)) } :=
  Classical.choose (Classical.choose_spec (hT.2 α))

private theorem levelInj_injective {K : CardinalOrder} (T : KTree K)
    (hT : IsKappaTree K T) (α : K.Idx) : Function.Injective (levelInj T hT α) :=
  Classical.choose_spec (Classical.choose_spec (hT.2 α))

private def DiffAt {K : CardinalOrder} (T : KTree K) (x y : T.Node) (α : K.Idx) : Prop :=
  ∃ (hx : K.lt α (T.level x) ∨ α = T.level x)
    (hy : K.lt α (T.level y) ∨ α = T.level y),
    ancOrSelf T x α hx ≠ ancOrSelf T y α hy

private theorem diffAt_symm {K : CardinalOrder} (T : KTree K) {x y : T.Node} {α : K.Idx}
    (h : DiffAt T x y α) : DiffAt T y x α := by
  rcases h with ⟨hx, hy, hne⟩
  exact ⟨hy, hx, fun heq => hne heq.symm⟩

private theorem diffAt_of_incomp {K : CardinalOrder} (T : KTree K) {x y : T.Node}
    (hne : x ≠ y) (hxy : ¬ T.tlt x y) (hyx : ¬ T.tlt y x) :
    ∃ α : K.Idx, DiffAt T x y α := by
  rcases K.lt_trichotomy (T.level x) (T.level y) with hlt | heq | hgt
  · refine ⟨T.level x, Or.inr rfl, Or.inl hlt, ?_⟩
    intro heqa
    have hx : ancOrSelf T x (T.level x) (Or.inr rfl) = x := by
      dsimp only [ancOrSelf]
      rw [dif_neg (K.lt_irrefl _)]
    have hy : T.tlt (ancOrSelf T y (T.level x) (Or.inl hlt)) y := by
      dsimp only [ancOrSelf]
      rw [dif_pos hlt]
      exact predAt_tlt T y (T.level x) hlt
    rw [hx] at heqa
    exact hxy (heqa ▸ hy)
  · refine ⟨T.level x, Or.inr rfl, Or.inr heq, ?_⟩
    intro heqa
    have hx : ancOrSelf T x (T.level x) (Or.inr rfl) = x := by
      dsimp only [ancOrSelf]; rw [dif_neg (K.lt_irrefl _)]
    have hy : ancOrSelf T y (T.level x) (Or.inr heq) = y := by
      dsimp only [ancOrSelf]; rw [dif_neg (heq ▸ K.lt_irrefl _)]
    rw [hx, hy] at heqa
    exact hne heqa
  · refine ⟨T.level y, Or.inl hgt, Or.inr rfl, ?_⟩
    intro heqa
    have hy : ancOrSelf T y (T.level y) (Or.inr rfl) = y := by
      dsimp only [ancOrSelf]; rw [dif_neg (K.lt_irrefl _)]
    have hx : T.tlt (ancOrSelf T x (T.level y) (Or.inl hgt)) x := by
      dsimp only [ancOrSelf]; rw [dif_pos hgt]; exact predAt_tlt T x (T.level y) hgt
    rw [hy] at heqa
    exact hyx (heqa.symm ▸ hx)

private def TreeLex {K : CardinalOrder} (T : KTree K) (hT : IsKappaTree K T)
    (x y : T.Node) : Prop :=
  T.tlt x y ∨
  ∃ γ : K.Idx,
    DiffAt T x y γ ∧
    (∀ δ : K.Idx, K.lt δ γ → ¬ DiffAt T x y δ) ∧
    ∀ (hx : K.lt γ (T.level x) ∨ γ = T.level x)
      (hy : K.lt γ (T.level y) ∨ γ = T.level y),
      K.lt
        (levelInj T hT γ ⟨ancOrSelf T x γ hx, ancOrSelf_level T x γ hx⟩).val
        (levelInj T hT γ ⟨ancOrSelf T y γ hy, ancOrSelf_level T y γ hy⟩).val

private theorem not_diffAt_of_tlt {K : CardinalOrder} (T : KTree K) {x y : T.Node}
    (hxy : T.tlt x y) (α : K.Idx) : ¬ DiffAt T x y α := by
  rintro ⟨hx, hy, hne⟩
  apply hne
  have hαy : K.lt α (T.level y) := by
    rcases hx with h | h
    · exact K.lt_trans h (T.level_mono hxy)
    · exact h ▸ T.level_mono hxy
  dsimp only [ancOrSelf]
  rw [dif_pos hαy]
  split
  · exact predAt_trans T hxy α _
  · rcases hx with h | h
    · contradiction
    · exact (predAt_eq T hxy α h.symm hαy).symm

private theorem treeLex_asymm {K : CardinalOrder} (T : KTree K) (hT : IsKappaTree K T)
    {x y : T.Node} (h1 : TreeLex T hT x y) (h2 : TreeLex T hT y x) : False := by
  rcases h1 with hxy | ⟨γ₁, hd1, hmin1, hlt1⟩
  · rcases h2 with hyx | ⟨γ₂, hd2, _, _⟩
    · exact T.tlt_irrefl x (T.tlt_trans hxy hyx)
    · exact not_diffAt_of_tlt T hxy γ₂ (diffAt_symm T hd2)
  · rcases h2 with hyx | ⟨γ₂, hd2, hmin2, hlt2⟩
    · exact not_diffAt_of_tlt T hyx γ₁ (diffAt_symm T hd1)
    · have hγ : γ₁ = γ₂ := by
        rcases K.lt_trichotomy γ₁ γ₂ with hlt | heq | hgt
        · exact False.elim (hmin2 γ₁ hlt (diffAt_symm T hd1))
        · exact heq
        · exact False.elim (hmin1 γ₂ hgt (diffAt_symm T hd2))
      subst hγ
      rcases hd1 with ⟨hx, hy, _⟩
      exact lt_asymm K (hlt1 hx hy) (hlt2 hy hx)

private theorem treeLex_total {K : CardinalOrder} (T : KTree K) (hT : IsKappaTree K T)
    {x y : T.Node} (hne : x ≠ y) : TreeLex T hT x y ∨ TreeLex T hT y x := by
  by_cases hxy : T.tlt x y
  · exact Or.inl (Or.inl hxy)
  · by_cases hyx : T.tlt y x
    · exact Or.inr (Or.inl hyx)
    · rcases wf_min K (DiffAt T x y) (diffAt_of_incomp T hne hxy hyx) with ⟨γ, hd, hmin⟩
      rcases hd with ⟨hx0, hy0, hne0⟩
      let ix := levelInj T hT γ ⟨ancOrSelf T x γ hx0, ancOrSelf_level T x γ hx0⟩
      let iy := levelInj T hT γ ⟨ancOrSelf T y γ hy0, ancOrSelf_level T y γ hy0⟩
      rcases K.lt_trichotomy ix.val iy.val with hlt | heq | hgt
      · refine Or.inl (Or.inr ⟨γ, ⟨hx0, hy0, hne0⟩, hmin, fun hx hy => ?_⟩)
        exact hlt
      · exfalso
        have hsub : (⟨ancOrSelf T x γ hx0, ancOrSelf_level T x γ hx0⟩ :
            { z : T.Node // T.level z = γ }) =
            ⟨ancOrSelf T y γ hy0, ancOrSelf_level T y γ hy0⟩ :=
          levelInj_injective T hT γ (Subtype.ext heq)
        exact hne0 (congrArg Subtype.val hsub)
      · refine Or.inr (Or.inr ⟨γ, diffAt_symm T ⟨hx0, hy0, hne0⟩,
            fun δ hδ hd' => hmin δ hδ (diffAt_symm T hd'), fun hy hx => ?_⟩)
        exact hgt

private theorem treeLex_predAt_mono {K : CardinalOrder} (T : KTree K) (hT : IsKappaTree K T)
    {x y : T.Node} {γ : K.Idx} (hx : K.lt γ (T.level x)) (hy : K.lt γ (T.level y))
    (hlex : TreeLex T hT x y) :
    predAt T x γ hx = predAt T y γ hy ∨
    TreeLex T hT (predAt T x γ hx) (predAt T y γ hy) := by
  by_cases heq : predAt T x γ hx = predAt T y γ hy
  · exact Or.inl heq
  · right
    have hdγ : DiffAt T x y γ := by
      refine ⟨Or.inl hx, Or.inl hy, ?_⟩
      dsimp only [ancOrSelf]
      rw [dif_pos hx, dif_pos hy]
      exact heq
    rcases hlex with hxy | ⟨δ, hdδ, hminδ, hltδ⟩
    · exact False.elim (not_diffAt_of_tlt T hxy γ hdγ)
    · have hδle : K.lt δ γ ∨ δ = γ := by
        rcases K.lt_trichotomy δ γ with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hminδ γ h hdγ)
      have hδx : K.lt δ (T.level (predAt T x γ hx)) ∨ δ = T.level (predAt T x γ hx) := by
        rw [predAt_level]; exact hδle
      have hδy : K.lt δ (T.level (predAt T y γ hy)) ∨ δ = T.level (predAt T y γ hy) := by
        rw [predAt_level]; exact hδle
      refine Or.inr ⟨δ, ?_, ?_, ?_⟩
      · rcases hdδ with ⟨hdx, hdy, hne⟩
        refine ⟨hδx, hδy, ?_⟩
        rw [ancOrSelf_predAt T x hx hδx hdx, ancOrSelf_predAt T y hy hδy hdy]
        exact hne
      · intro η hη ⟨hηx, hηy, hηne⟩
        have hηlt : K.lt η γ := by
          rcases hδle with h | h
          · exact K.lt_trans hη h
          · exact h ▸ hη
        have hηx' : K.lt η (T.level x) ∨ η = T.level x := Or.inl (K.lt_trans hηlt hx)
        have hηy' : K.lt η (T.level y) ∨ η = T.level y := Or.inl (K.lt_trans hηlt hy)
        apply hminδ η hη
        refine ⟨hηx', hηy', ?_⟩
        rw [← ancOrSelf_predAt T x hx hηx hηx', ← ancOrSelf_predAt T y hy hηy hηy']
        exact hηne
      · intro h1 h2
        have h1' : K.lt δ (T.level x) ∨ δ = T.level x := by
          rcases hδle with h | h
          · exact Or.inl (K.lt_trans h hx)
          · exact Or.inl (h ▸ hx)
        have h2' : K.lt δ (T.level y) ∨ δ = T.level y := by
          rcases hδle with h | h
          · exact Or.inl (K.lt_trans h hy)
          · exact Or.inl (h ▸ hy)
        have ha1 : ancOrSelf T (predAt T x γ hx) δ h1 = ancOrSelf T x δ h1' :=
          ancOrSelf_predAt T x hx h1 h1'
        have ha2 : ancOrSelf T (predAt T y γ hy) δ h2 = ancOrSelf T y δ h2' :=
          ancOrSelf_predAt T y hy h2 h2'
        have hsub1 : (⟨ancOrSelf T (predAt T x γ hx) δ h1,
            ancOrSelf_level T (predAt T x γ hx) δ h1⟩ : { z // T.level z = δ }) =
            ⟨ancOrSelf T x δ h1', ancOrSelf_level T x δ h1'⟩ := Subtype.ext ha1
        have hsub2 : (⟨ancOrSelf T (predAt T y γ hy) δ h2,
            ancOrSelf_level T (predAt T y γ hy) δ h2⟩ : { z // T.level z = δ }) =
            ⟨ancOrSelf T y δ h2', ancOrSelf_level T y δ h2'⟩ := Subtype.ext ha2
        rw [hsub1, hsub2]
        exact hltδ h1' h2'

private theorem weaklyCompact_implies_treeProperty (K : CardinalOrder)
    (hWC : IsWeaklyCompact K) : HasTreeProperty K := by
  rcases hWC with ⟨⟨hNoMax, hReg, _⟩, hPart⟩
  intro T hT
  let nodeAt : K.Idx → T.Node := fun α => Classical.choose (hT.1 α)
  have hnodeLevel : ∀ α, T.level (nodeAt α) = α := fun α => Classical.choose_spec (hT.1 α)
  let c : K.Idx → K.Idx → Bool := fun α β =>
    @decide (TreeLex T hT (nodeAt α) (nodeAt β)) (Classical.propDecidable _)
  rcases hPart c with ⟨H, hHunb, b, hHom⟩
  have hmonoH : ∀ α β : K.Idx, H α → H β → K.lt α β →
      (b = true → TreeLex T hT (nodeAt α) (nodeAt β)) ∧
      (b = false → TreeLex T hT (nodeAt β) (nodeAt α)) := by
    intro α β hα hβ hlt
    have hcab := hHom α β hα hβ hlt
    constructor
    · intro hb
      rw [hb] at hcab
      dsimp only [c] at hcab
      exact of_decide_eq_true hcab
    · intro hb
      rw [hb] at hcab
      dsimp only [c] at hcab
      have hnot : ¬ TreeLex T hT (nodeAt α) (nodeAt β) := of_decide_eq_false hcab
      have hne : nodeAt α ≠ nodeAt β := by
        intro heq
        exact lt_ne K hlt ((hnodeLevel α).symm.trans ((congrArg T.level heq).trans (hnodeLevel β)))
      rcases treeLex_total T hT hne with h1 | h2
      · exact False.elim (hnot h1)
      · exact h2
  have hstab : ∀ γ : K.Idx,
      ∃ u : T.Node, T.level u = γ ∧
        ∃ α₀ : K.Idx, ∀ α : K.Idx, H α → K.lt α₀ α →
          ∀ hγα : K.lt γ (T.level (nodeAt α)), predAt T (nodeAt α) γ hγα = u := by
    intro γ
    have hcof : ∃ u : T.Node, T.level u = γ ∧
        ∀ δ : K.Idx, ∃ α : K.Idx, H α ∧ K.lt δ α ∧ K.lt γ α ∧
          ∀ hγα : K.lt γ (T.level (nodeAt α)), predAt T (nodeAt α) γ hγα = u := by
      apply Classical.byContradiction
      intro hno
      rcases hT.2 γ with ⟨β, e, he⟩
      let boundOf : { ξ : K.Idx // K.lt ξ β } → K.Idx := fun ξ =>
        if hex : ∃ u : { z : T.Node // T.level z = γ }, e u = ξ then
          let u := Classical.choose hex
          Classical.choose (Classical.not_forall.mp (fun hall =>
            hno ⟨u.val, u.property, hall⟩))
        else γ
      rcases hReg β boundOf with ⟨δ₀, hδ₀⟩
      have hmax : ∃ δ₁ : K.Idx, K.lt γ δ₁ ∧ K.lt δ₀ δ₁ := by
        rcases K.lt_trichotomy γ δ₀ with h | h | h
        · rcases hNoMax δ₀ with ⟨δ₁, h1⟩
          exact ⟨δ₁, K.lt_trans h h1, h1⟩
        · rcases hNoMax δ₀ with ⟨δ₁, h1⟩
          exact ⟨δ₁, h ▸ h1, h1⟩
        · rcases hNoMax γ with ⟨δ₁, h1⟩
          exact ⟨δ₁, h1, K.lt_trans h h1⟩
      rcases hmax with ⟨δ₁, hγδ₁, hδ₀δ₁⟩
      rcases hHunb δ₁ with ⟨α, hHα, hδ₁α⟩
      have hγα : K.lt γ α := K.lt_trans hγδ₁ hδ₁α
      have hγα' : K.lt γ (T.level (nodeAt α)) := (hnodeLevel α).symm ▸ hγα
      let u : { z : T.Node // T.level z = γ } :=
        ⟨predAt T (nodeAt α) γ hγα', predAt_level T (nodeAt α) γ hγα'⟩
      let ξ := e u
      have hex : ∃ u' : { z : T.Node // T.level z = γ }, e u' = ξ := ⟨u, rfl⟩
      have hu_eq : Classical.choose hex = u := he (Classical.choose_spec hex)
      have hnot_ex : ¬ ∃ α' : K.Idx, H α' ∧ K.lt (boundOf ξ) α' ∧ K.lt γ α' ∧
          ∀ h' : K.lt γ (T.level (nodeAt α')), predAt T (nodeAt α') γ h' = (Classical.choose hex).val := by
        dsimp only [boundOf]
        rw [dif_pos hex]
        exact Classical.choose_spec (Classical.not_forall.mp (fun hall =>
          hno ⟨(Classical.choose hex).val, (Classical.choose hex).property, hall⟩))
      rw [hu_eq] at hnot_ex
      apply hnot_ex
      refine ⟨α, hHα, K.lt_trans (hδ₀ ξ.val ξ.property) (K.lt_trans hδ₀δ₁ hδ₁α), hγα, ?_⟩
      intro h'
      exact rfl
    rcases hcof with ⟨u, huL, hucof⟩
    rcases hucof γ with ⟨α₀, hHα₀, hγα₀, _, hα₀eq⟩
    refine ⟨u, huL, α₀, fun α hHα hα₀α hγα => ?_⟩
    rcases hucof α with ⟨α₂, hHα₂, hαα₂, hγα₂, hα₂eq⟩
    have hγα₀' : K.lt γ (T.level (nodeAt α₀)) := (hnodeLevel α₀).symm ▸ hγα₀
    have hγα₂' : K.lt γ (T.level (nodeAt α₂)) := (hnodeLevel α₂).symm ▸ hγα₂
    have heq0 : predAt T (nodeAt α₀) γ hγα₀' = u := hα₀eq hγα₀'
    have heq2 : predAt T (nodeAt α₂) γ hγα₂' = u := hα₂eq hγα₂'
    by_cases hpu : predAt T (nodeAt α) γ hγα = u
    · exact hpu
    · exfalso
      cases hb : b with
      | true =>
          have h1 := treeLex_predAt_mono T hT hγα₀' hγα ((hmonoH α₀ α hHα₀ hHα hα₀α).1 hb)
          have h2 := treeLex_predAt_mono T hT hγα hγα₂' ((hmonoH α α₂ hHα hHα₂ hαα₂).1 hb)
          rw [heq0] at h1
          rw [heq2] at h2
          rcases h1 with h1eq | h1lt
          · exact hpu h1eq.symm
          · rcases h2 with h2eq | h2lt
            · exact hpu h2eq
            · exact treeLex_asymm T hT h1lt h2lt
      | false =>
          have h1 := treeLex_predAt_mono T hT hγα hγα₀' ((hmonoH α₀ α hHα₀ hHα hα₀α).2 hb)
          have h2 := treeLex_predAt_mono T hT hγα₂' hγα ((hmonoH α α₂ hHα hHα₂ hαα₂).2 hb)
          rw [heq0] at h1
          rw [heq2] at h2
          rcases h1 with h1eq | h1lt
          · exact hpu h1eq
          · rcases h2 with h2eq | h2lt
            · exact hpu h2eq.symm
            · exact treeLex_asymm T hT h1lt h2lt
  let branchAt : K.Idx → T.Node := fun γ => Classical.choose (hstab γ)
  have hbrL : ∀ γ, T.level (branchAt γ) = γ := fun γ => (Classical.choose_spec (hstab γ)).1
  have hbrS : ∀ γ, ∃ α₀, ∀ α, H α → K.lt α₀ α →
      ∀ hγα : K.lt γ (T.level (nodeAt α)), predAt T (nodeAt α) γ hγα = branchAt γ :=
    fun γ => (Classical.choose_spec (hstab γ)).2
  refine ⟨fun x => ∃ γ, x = branchAt γ, ?_, fun γ => ⟨branchAt γ, ⟨γ, rfl⟩, hbrL γ⟩⟩
  rintro x y ⟨γ₁, rfl⟩ ⟨γ₂, rfl⟩
  rcases K.lt_trichotomy γ₁ γ₂ with hlt | heq | hgt
  · right; left
    rcases hbrS γ₁ with ⟨α₁, h1⟩
    rcases hbrS γ₂ with ⟨α₂, h2⟩
    have htop : ∃ δ, K.lt α₁ δ ∧ K.lt α₂ δ ∧ K.lt γ₂ δ := by
      have h12 : ∃ δ₁, K.lt α₁ δ₁ ∧ K.lt α₂ δ₁ := by
        rcases K.lt_trichotomy α₁ α₂ with h | h | h
        · rcases hNoMax α₂ with ⟨d, hd⟩; exact ⟨d, K.lt_trans h hd, hd⟩
        · rcases hNoMax α₂ with ⟨d, hd⟩; exact ⟨d, h ▸ hd, hd⟩
        · rcases hNoMax α₁ with ⟨d, hd⟩; exact ⟨d, hd, K.lt_trans h hd⟩
      rcases h12 with ⟨δ₁, hd1, hd2⟩
      rcases K.lt_trichotomy δ₁ γ₂ with h | h | h
      · rcases hNoMax γ₂ with ⟨d, hd⟩
        exact ⟨d, K.lt_trans hd1 (K.lt_trans h hd), K.lt_trans hd2 (K.lt_trans h hd), hd⟩
      · rcases hNoMax γ₂ with ⟨d, hd⟩
        exact ⟨d, K.lt_trans (h ▸ hd1) hd, K.lt_trans (h ▸ hd2) hd, hd⟩
      · exact ⟨δ₁, hd1, hd2, h⟩
    rcases htop with ⟨δ, hα₁δ, hα₂δ, hγ₂δ⟩
    rcases hHunb δ with ⟨α, hHα, hδα⟩
    have hγ₂α : K.lt γ₂ (T.level (nodeAt α)) := (hnodeLevel α).symm ▸ K.lt_trans hγ₂δ hδα
    have hγ₁α : K.lt γ₁ (T.level (nodeAt α)) := K.lt_trans hlt hγ₂α
    have hp1 : predAt T (nodeAt α) γ₁ hγ₁α = branchAt γ₁ :=
      h1 α hHα (K.lt_trans hα₁δ hδα) hγ₁α
    have hp2 : predAt T (nodeAt α) γ₂ hγ₂α = branchAt γ₂ :=
      h2 α hHα (K.lt_trans hα₂δ hδα) hγ₂α
    have hlin := T.pred_linear (hp1 ▸ predAt_tlt T (nodeAt α) γ₁ hγ₁α)
      (hp2 ▸ predAt_tlt T (nodeAt α) γ₂ hγ₂α)
    rcases hlin with heq' | h12 | h21
    · exfalso; exact lt_ne K hlt ((hbrL γ₁).symm.trans ((congrArg T.level heq').trans (hbrL γ₂)))
    · exact h12
    · exfalso; exact lt_asymm K hlt (hbrL γ₁ ▸ hbrL γ₂ ▸ T.level_mono h21)
  · left; rw [heq]
  · right; right
    rcases hbrS γ₁ with ⟨α₁, h1⟩
    rcases hbrS γ₂ with ⟨α₂, h2⟩
    have htop : ∃ δ, K.lt α₁ δ ∧ K.lt α₂ δ ∧ K.lt γ₁ δ := by
      have h12 : ∃ δ₁, K.lt α₁ δ₁ ∧ K.lt α₂ δ₁ := by
        rcases K.lt_trichotomy α₁ α₂ with h | h | h
        · rcases hNoMax α₂ with ⟨d, hd⟩; exact ⟨d, K.lt_trans h hd, hd⟩
        · rcases hNoMax α₂ with ⟨d, hd⟩; exact ⟨d, h ▸ hd, hd⟩
        · rcases hNoMax α₁ with ⟨d, hd⟩; exact ⟨d, hd, K.lt_trans h hd⟩
      rcases h12 with ⟨δ₁, hd1, hd2⟩
      rcases K.lt_trichotomy δ₁ γ₁ with h | h | h
      · rcases hNoMax γ₁ with ⟨d, hd⟩
        exact ⟨d, K.lt_trans hd1 (K.lt_trans h hd), K.lt_trans hd2 (K.lt_trans h hd), hd⟩
      · rcases hNoMax γ₁ with ⟨d, hd⟩
        exact ⟨d, K.lt_trans (h ▸ hd1) hd, K.lt_trans (h ▸ hd2) hd, hd⟩
      · exact ⟨δ₁, hd1, hd2, h⟩
    rcases htop with ⟨δ, hα₁δ, hα₂δ, hγ₁δ⟩
    rcases hHunb δ with ⟨α, hHα, hδα⟩
    have hγ₁α : K.lt γ₁ (T.level (nodeAt α)) := (hnodeLevel α).symm ▸ K.lt_trans hγ₁δ hδα
    have hγ₂α : K.lt γ₂ (T.level (nodeAt α)) := K.lt_trans hgt hγ₁α
    have hp1 : predAt T (nodeAt α) γ₁ hγ₁α = branchAt γ₁ :=
      h1 α hHα (K.lt_trans hα₁δ hδα) hγ₁α
    have hp2 : predAt T (nodeAt α) γ₂ hγ₂α = branchAt γ₂ :=
      h2 α hHα (K.lt_trans hα₂δ hδα) hγ₂α
    have hlin := T.pred_linear (hp2 ▸ predAt_tlt T (nodeAt α) γ₂ hγ₂α)
      (hp1 ▸ predAt_tlt T (nodeAt α) γ₁ hγ₁α)
    rcases hlin with heq' | h21 | h12
    · exfalso; exact lt_ne K hgt ((hbrL γ₂).symm.trans ((congrArg T.level heq').trans (hbrL γ₁)))
    · exact h21
    · exfalso; exact lt_asymm K hgt (hbrL γ₁ ▸ hbrL γ₂ ▸ T.level_mono h12)

/-! ### 4. Erdős–Tarski (⇐) via the Ramsey Tree: Inaccessible + Tree Property ⇒ κ → (κ)²₂ -/

private noncomputable def ramseyPredAux (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) :
    (α : K.Idx) → K.Idx → Prop :=
  K.wf.fix (fun α ih β =>
    K.lt α β ∧ ∀ (γ : K.Idx) (hγ : K.lt γ α), ih γ hγ α → c γ α = c γ β)

private theorem ramseyPredAux_eq (K : CardinalOrder) (c : K.Idx → K.Idx → Bool)
    (α β : K.Idx) :
    ramseyPredAux K c α β =
      (K.lt α β ∧ ∀ (γ : K.Idx), K.lt γ α → ramseyPredAux K c γ α → c γ α = c γ β) := by
  exact congrFun (WellFounded.fix_eq K.wf (C := fun _ => K.Idx → Prop) (fun α ih β =>
    K.lt α β ∧ ∀ (γ : K.Idx) (hγ : K.lt γ α), ih γ hγ α → c γ α = c γ β) α) β

private theorem ramseyLt_lt (K : CardinalOrder) (c : K.Idx → K.Idx → Bool)
    {α β : K.Idx} (h : ramseyPredAux K c α β) : K.lt α β := by
  rw [ramseyPredAux_eq] at h; exact h.1

private theorem ramseyLt_irrefl (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) (α : K.Idx) :
    ¬ ramseyPredAux K c α α :=
  fun h => K.lt_irrefl α (ramseyLt_lt K c h)

private theorem ramseyLt_trans (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) :
    ∀ {α β δ : K.Idx}, ramseyPredAux K c α β → ramseyPredAux K c β δ →
      ramseyPredAux K c α δ := by
  intro α
  refine K.wf.induction (C := fun α => ∀ {β δ : K.Idx}, ramseyPredAux K c α β → ramseyPredAux K c β δ → ramseyPredAux K c α δ) α ?_
  intro α ih β δ hab hbd
  rw [ramseyPredAux_eq] at hab hbd ⊢
  refine ⟨K.lt_trans hab.1 hbd.1, fun γ hγα hγα_r => ?_⟩
  have hγβ : ramseyPredAux K c γ β := ih γ hγα hγα_r (by rw [ramseyPredAux_eq]; exact hab)
  have h1 : c γ α = c γ β := hab.2 γ hγα hγα_r
  have h2 : c γ β = c γ δ := hbd.2 γ (K.lt_trans hγα hab.1) hγβ
  exact h1.trans h2

private theorem ramseyLt_pred_linear_aux (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) :
    ∀ {α β δ : K.Idx}, K.lt α β →
      ramseyPredAux K c α δ → ramseyPredAux K c β δ → ramseyPredAux K c α β := by
  intro α
  refine K.wf.induction (C := fun α => ∀ {β δ : K.Idx}, K.lt α β → ramseyPredAux K c α δ → ramseyPredAux K c β δ → ramseyPredAux K c α β) α ?_
  intro α ih β δ hab had hbd
  rw [ramseyPredAux_eq] at had hbd ⊢
  refine ⟨hab, fun γ hγα hγα_r => ?_⟩
  have hγδ : ramseyPredAux K c γ δ :=
    ramseyLt_trans K c hγα_r (by rw [ramseyPredAux_eq]; exact had)
  have hγβ : ramseyPredAux K c γ β :=
    ih γ hγα (K.lt_trans hγα hab) hγδ (by rw [ramseyPredAux_eq]; exact hbd)
  have h1 : c γ α = c γ δ := had.2 γ hγα hγα_r
  have h2 : c γ β = c γ δ := hbd.2 γ (K.lt_trans hγα hab) hγβ
  exact h1.trans h2.symm

private theorem ramseyLt_pred_linear (K : CardinalOrder) (c : K.Idx → K.Idx → Bool)
    {α β δ : K.Idx} (had : ramseyPredAux K c α δ) (hbd : ramseyPredAux K c β δ) :
    α = β ∨ ramseyPredAux K c α β ∨ ramseyPredAux K c β α := by
  rcases K.lt_trichotomy α β with hlt | heq | hgt
  · exact Or.inr (Or.inl (ramseyLt_pred_linear_aux K c hlt had hbd))
  · exact Or.inl heq
  · exact Or.inr (Or.inr (ramseyLt_pred_linear_aux K c hgt hbd had))

private noncomputable def ramseyHeight (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) :
    K.Idx → K.Idx :=
  K.wf.fix (fun α ih =>
    if hex : ∃ μ : K.Idx,
        (∀ (γ : K.Idx) (hγ : K.lt γ α), ramseyPredAux K c γ α → K.lt (ih γ hγ) μ) ∧
        (∀ ν : K.Idx, K.lt ν μ →
          ¬ ∀ (γ : K.Idx) (hγ : K.lt γ α), ramseyPredAux K c γ α → K.lt (ih γ hγ) ν)
    then Classical.choose hex
    else α)

private theorem ramseyHeight_spec (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) :
    ∀ α : K.Idx,
      (K.lt (ramseyHeight K c α) α ∨ ramseyHeight K c α = α) ∧
      (∀ γ : K.Idx, ramseyPredAux K c γ α → K.lt (ramseyHeight K c γ) (ramseyHeight K c α)) ∧
      (∀ ν : K.Idx, K.lt ν (ramseyHeight K c α) →
        ∃ γ : K.Idx, ramseyPredAux K c γ α ∧ ¬ K.lt (ramseyHeight K c γ) ν) := by
  intro α
  refine K.wf.induction (C := fun α => (K.lt (ramseyHeight K c α) α ∨ ramseyHeight K c α = α) ∧ (∀ γ : K.Idx, ramseyPredAux K c γ α → K.lt (ramseyHeight K c γ) (ramseyHeight K c α)) ∧ (∀ ν : K.Idx, K.lt ν (ramseyHeight K c α) → ∃ γ : K.Idx, ramseyPredAux K c γ α ∧ ¬ K.lt (ramseyHeight K c γ) ν)) α ?_
  intro α ih
  have hα_ub : ∀ (γ : K.Idx) (hγ : K.lt γ α),
      ramseyPredAux K c γ α → K.lt (ramseyHeight K c γ) α := by
    intro γ hγ _
    rcases (ih γ hγ).1 with hlt | heq
    · exact K.lt_trans hlt hγ
    · rw [heq]; exact hγ
  have hex : ∃ μ : K.Idx,
      (∀ (γ : K.Idx) (hγ : K.lt γ α), ramseyPredAux K c γ α → K.lt (ramseyHeight K c γ) μ) ∧
      (∀ ν : K.Idx, K.lt ν μ →
        ¬ ∀ (γ : K.Idx) (hγ : K.lt γ α), ramseyPredAux K c γ α → K.lt (ramseyHeight K c γ) ν) :=
    wf_min K (fun μ => ∀ (γ : K.Idx) (hγ : K.lt γ α),
      ramseyPredAux K c γ α → K.lt (ramseyHeight K c γ) μ) ⟨α, hα_ub⟩
  have hfix : ramseyHeight K c α = Classical.choose hex := by
    have h1 := WellFounded.fix_eq K.wf (fun α ih =>
      if hex : ∃ μ : K.Idx,
          (∀ (γ : K.Idx) (hγ : K.lt γ α), ramseyPredAux K c γ α → K.lt (ih γ hγ) μ) ∧
          (∀ ν : K.Idx, K.lt ν μ →
            ¬ ∀ (γ : K.Idx) (hγ : K.lt γ α), ramseyPredAux K c γ α → K.lt (ih γ hγ) ν)
      then Classical.choose hex
      else α) α
    exact h1.trans (dif_pos hex)
  have hspec := Classical.choose_spec hex
  rw [← hfix] at hspec
  refine ⟨?_, ?_, ?_⟩
  · rcases K.lt_trichotomy (ramseyHeight K c α) α with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hspec.2 α h hα_ub)
  · intro γ hγα
    exact hspec.1 γ (ramseyLt_lt K c hγα) hγα
  · intro ν hν
    apply Classical.byContradiction
    intro hno
    apply hspec.2 ν hν
    intro γ _ hγα
    apply Classical.byContradiction
    intro hnlt
    exact hno ⟨γ, hγα, hnlt⟩

private theorem ramseyHeight_pred_level (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) :
    ∀ (y : K.Idx) (μ : K.Idx), K.lt μ (ramseyHeight K c y) →
      ∃ x : K.Idx, ramseyPredAux K c x y ∧ ramseyHeight K c x = μ := by
  intro y
  refine K.wf.induction (C := fun y => ∀ (μ : K.Idx), K.lt μ (ramseyHeight K c y) → ∃ x : K.Idx, ramseyPredAux K c x y ∧ ramseyHeight K c x = μ) y ?_
  intro y ih μ hμ
  rcases (ramseyHeight_spec K c y).2.2 μ hμ with ⟨γ, hγy, hnlt⟩
  rcases K.lt_trichotomy (ramseyHeight K c γ) μ with hlt | heq | hgt
  · exact False.elim (hnlt hlt)
  · exact ⟨γ, hγy, heq⟩
  · rcases ih γ (ramseyLt_lt K c hγy) μ hgt with ⟨x, hxγ, hxμ⟩
    exact ⟨x, ramseyLt_trans K c hxγ hγy, hxμ⟩

private noncomputable def ramseyTree (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) :
    KTree K where
  Node := K.Idx
  tlt := ramseyPredAux K c
  level := ramseyHeight K c
  tlt_irrefl := ramseyLt_irrefl K c
  tlt_trans := ramseyLt_trans K c
  level_mono := fun h => (ramseyHeight_spec K c _).2.1 _ h
  pred_linear := ramseyLt_pred_linear K c
  pred_level := ramseyHeight_pred_level K c

private theorem ramseyTree_sig_inj (K : CardinalOrder) (c : K.Idx → K.Idx → Bool)
    (lam : K.Idx) {α β : K.Idx}
    (hα : (ramseyTree K c).level α = lam) (hβ : (ramseyTree K c).level β = lam)
    (hsig : ∀ (μ : K.Idx) (hμ : K.lt μ lam),
      c (predAt (ramseyTree K c) α μ (hα.symm ▸ hμ)) α =
      c (predAt (ramseyTree K c) β μ (hβ.symm ▸ hμ)) β) : α = β := by
  have hpred_eq : ∀ (μ : K.Idx) (hμ : K.lt μ lam),
      predAt (ramseyTree K c) α μ (hα.symm ▸ hμ) =
      predAt (ramseyTree K c) β μ (hβ.symm ▸ hμ) := by
    intro μ
    refine K.wf.induction (C := fun μ => ∀ (hμ : K.lt μ lam), predAt (ramseyTree K c) α μ (hα.symm ▸ hμ) = predAt (ramseyTree K c) β μ (hβ.symm ▸ hμ)) μ ?_
    intro μ ih hμ
    let pα : K.Idx := predAt (ramseyTree K c) α μ (hα.symm ▸ hμ)
    let pβ : K.Idx := predAt (ramseyTree K c) β μ (hβ.symm ▸ hμ)
    have hpαL : ramseyHeight K c pα = μ := predAt_level (ramseyTree K c) α μ _
    have hpβL : ramseyHeight K c pβ = μ := predAt_level (ramseyTree K c) β μ _
    have hpα_tlt : ramseyPredAux K c pα α := predAt_tlt (ramseyTree K c) α μ _
    have hpβ_tlt : ramseyPredAux K c pβ β := predAt_tlt (ramseyTree K c) β μ _
    rcases K.lt_trichotomy pα pβ with hlt | heq | hgt
    · exfalso
      have hrel : ramseyPredAux K c pα pβ := by
        rw [ramseyPredAux_eq]
        refine ⟨hlt, fun γ _ hγpα => ?_⟩
        have hν : K.lt (ramseyHeight K c γ) μ :=
          hpαL ▸ (ramseyHeight_spec K c pα).2.1 γ hγpα
        have hνl : K.lt (ramseyHeight K c γ) lam := K.lt_trans hν hμ
        have hγeqα : predAt (ramseyTree K c) α (ramseyHeight K c γ) (hα.symm ▸ hνl) = γ :=
          predAt_eq (ramseyTree K c) (ramseyLt_trans K c hγpα hpα_tlt) _ rfl _
        have hγeqβ : predAt (ramseyTree K c) β (ramseyHeight K c γ) (hβ.symm ▸ hνl) = γ :=
          (ih (ramseyHeight K c γ) hν hνl).symm.trans hγeqα
        have hγpβ : ramseyPredAux K c γ pβ := by
          have hγβ : ramseyPredAux K c γ β :=
            hγeqβ ▸ predAt_tlt (ramseyTree K c) β (ramseyHeight K c γ) (hβ.symm ▸ hνl)
          rcases ramseyLt_pred_linear K c hγβ hpβ_tlt with heq' | h1 | h2
          · exfalso; exact lt_ne K hν (heq' ▸ hpβL)
          · exact h1
          · exfalso
            exact lt_asymm K hν (hpβL ▸ (ramseyHeight_spec K c γ).2.1 pβ h2)
        have hc1 : c γ pα = c γ α := by
          rw [ramseyPredAux_eq] at hpα_tlt
          exact hpα_tlt.2 γ (ramseyLt_lt K c hγpα) hγpα
        have hc2 : c γ pβ = c γ β := by
          rw [ramseyPredAux_eq] at hpβ_tlt
          exact hpβ_tlt.2 γ (ramseyLt_lt K c hγpβ) hγpβ
        have hc3 : c γ α = c γ β := by
          have hs := hsig (ramseyHeight K c γ) hνl
          rw [hγeqα, hγeqβ] at hs
          exact hs
        exact hc1.trans (hc3.trans hc2.symm)
      exact lt_ne K ((ramseyHeight_spec K c pβ).2.1 pα hrel) (hpαL.trans hpβL.symm)
    · exact heq
    · exfalso
      have hrel : ramseyPredAux K c pβ pα := by
        rw [ramseyPredAux_eq]
        refine ⟨hgt, fun γ _ hγpβ => ?_⟩
        have hν : K.lt (ramseyHeight K c γ) μ :=
          hpβL ▸ (ramseyHeight_spec K c pβ).2.1 γ hγpβ
        have hνl : K.lt (ramseyHeight K c γ) lam := K.lt_trans hν hμ
        have hγeqβ : predAt (ramseyTree K c) β (ramseyHeight K c γ) (hβ.symm ▸ hνl) = γ :=
          predAt_eq (ramseyTree K c) (ramseyLt_trans K c hγpβ hpβ_tlt) _ rfl _
        have hγeqα : predAt (ramseyTree K c) α (ramseyHeight K c γ) (hα.symm ▸ hνl) = γ :=
          (ih (ramseyHeight K c γ) hν hνl).trans hγeqβ
        have hγpα : ramseyPredAux K c γ pα := by
          have hγα : ramseyPredAux K c γ α :=
            hγeqα ▸ predAt_tlt (ramseyTree K c) α (ramseyHeight K c γ) (hα.symm ▸ hνl)
          rcases ramseyLt_pred_linear K c hγα hpα_tlt with heq' | h1 | h2
          · exfalso; exact lt_ne K hν (heq' ▸ hpαL)
          · exact h1
          · exfalso
            exact lt_asymm K hν (hpαL ▸ (ramseyHeight_spec K c γ).2.1 pα h2)
        have hc1 : c γ pβ = c γ β := by
          rw [ramseyPredAux_eq] at hpβ_tlt
          exact hpβ_tlt.2 γ (ramseyLt_lt K c hγpβ) hγpβ
        have hc2 : c γ pα = c γ α := by
          rw [ramseyPredAux_eq] at hpα_tlt
          exact hpα_tlt.2 γ (ramseyLt_lt K c hγpα) hγpα
        have hc3 : c γ α = c γ β := by
          have hs := hsig (ramseyHeight K c γ) hνl
          rw [hγeqα, hγeqβ] at hs
          exact hs
        exact hc1.trans (hc3.symm.trans hc2.symm)
      exact lt_ne K ((ramseyHeight_spec K c pα).2.1 pβ hrel) (hpβL.trans hpαL.symm)
  rcases K.lt_trichotomy α β with hlt | heq | hgt
  · exfalso
    have hrel : ramseyPredAux K c α β := by
      rw [ramseyPredAux_eq]
      refine ⟨hlt, fun γ _ hγα => ?_⟩
      have hμ : K.lt (ramseyHeight K c γ) lam := hα ▸ (ramseyHeight_spec K c α).2.1 γ hγα
      have hγeqα : predAt (ramseyTree K c) α (ramseyHeight K c γ) (hα.symm ▸ hμ) = γ :=
        predAt_eq (ramseyTree K c) hγα _ rfl _
      have hγeqβ : predAt (ramseyTree K c) β (ramseyHeight K c γ) (hβ.symm ▸ hμ) = γ :=
        (hpred_eq (ramseyHeight K c γ) hμ).symm.trans hγeqα
      have hs := hsig (ramseyHeight K c γ) hμ
      rw [hγeqα, hγeqβ] at hs
      exact hs
    exact lt_ne K ((ramseyHeight_spec K c β).2.1 α hrel) (hα.trans hβ.symm)
  · exact heq
  · exfalso
    have hrel : ramseyPredAux K c β α := by
      rw [ramseyPredAux_eq]
      refine ⟨hgt, fun γ _ hγβ => ?_⟩
      have hμ : K.lt (ramseyHeight K c γ) lam := hβ ▸ (ramseyHeight_spec K c β).2.1 γ hγβ
      have hγeqβ : predAt (ramseyTree K c) β (ramseyHeight K c γ) (hβ.symm ▸ hμ) = γ :=
        predAt_eq (ramseyTree K c) hγβ _ rfl _
      have hγeqα : predAt (ramseyTree K c) α (ramseyHeight K c γ) (hα.symm ▸ hμ) = γ :=
        (hpred_eq (ramseyHeight K c γ) hμ).trans hγeqβ
      have hs := hsig (ramseyHeight K c γ) hμ
      rw [hγeqα, hγeqβ] at hs
      exact hs.symm
    exact lt_ne K ((ramseyHeight_spec K c α).2.1 β hrel) (hβ.trans hα.symm)

private theorem ramseyTree_isKappaTree (K : CardinalOrder) (hInacc : IsInaccessible K)
    (c : K.Idx → K.Idx → Bool) : IsKappaTree K (ramseyTree K c) := by
  rcases hInacc with ⟨hNoMax, _, hSL⟩
  constructor
  · intro lam
    apply Classical.byContradiction
    intro hno
    have hbound : ∀ α : K.Idx, K.lt (ramseyHeight K c α) lam := by
      intro α
      rcases K.lt_trichotomy (ramseyHeight K c α) lam with hlt | heq | hgt
      · exact hlt
      · exact False.elim (hno ⟨α, heq⟩)
      · rcases ramseyHeight_pred_level K c α lam hgt with ⟨x, _, hx⟩
        exact False.elim (hno ⟨x, hx⟩)
    rcases hNoMax lam with ⟨lam', hllam'⟩
    rcases hSL lam' with ⟨β, e, he⟩
    let encode : K.Idx → ({ γ : K.Idx // K.lt γ lam' } → Prop) := fun α γ =>
      if hlt : K.lt γ.val (ramseyHeight K c α) then
        c (predAt (ramseyTree K c) α γ.val hlt) α = true
      else γ.val = ramseyHeight K c α
    apply K.no_inj_below β
    refine ⟨fun α => e (encode α), ?_⟩
    intro α₁ α₂ heq
    have hfun : encode α₁ = encode α₂ := he heq
    have hL : ramseyHeight K c α₁ = ramseyHeight K c α₂ := by
      rcases K.lt_trichotomy (ramseyHeight K c α₁) (ramseyHeight K c α₂) with hlt | heql | hgt
      · exfalso
        have h1 : encode α₁ ⟨ramseyHeight K c α₂, K.lt_trans (hbound α₂) hllam'⟩ := by
          rw [hfun]
          dsimp only [encode]
          rw [dif_neg (K.lt_irrefl _)]
        dsimp only [encode] at h1
        rw [dif_neg (fun h => lt_asymm K hlt h)] at h1
        exact lt_ne K hlt h1.symm
      · exact heql
      · exfalso
        have h2 : encode α₂ ⟨ramseyHeight K c α₁, K.lt_trans (hbound α₁) hllam'⟩ := by
          rw [← hfun]
          dsimp only [encode]
          rw [dif_neg (K.lt_irrefl _)]
        dsimp only [encode] at h2
        rw [dif_neg (fun h => lt_asymm K hgt h)] at h2
        exact lt_ne K hgt h2.symm
    apply ramseyTree_sig_inj K c (ramseyHeight K c α₁) rfl hL.symm
    intro μ hμ
    have hμlam' : K.lt μ lam' := K.lt_trans (K.lt_trans hμ (hbound α₁)) hllam'
    have hpt : encode α₁ ⟨μ, hμlam'⟩ = encode α₂ ⟨μ, hμlam'⟩ :=
      congrFun hfun ⟨μ, hμlam'⟩
    dsimp only [encode] at hpt
    have hμ₂ : K.lt μ (ramseyHeight K c α₂) := hL ▸ hμ
    rw [dif_pos hμ, dif_pos hμ₂] at hpt
    cases hb1 : c (predAt (ramseyTree K c) α₁ μ hμ) α₁ <;>
    cases hb2 : c (predAt (ramseyTree K c) α₂ μ hμ₂) α₂
    · rfl
    · rw [hb1, hb2] at hpt; exact False.elim (Bool.noConfusion (of_eq_true (hpt.symm ▸ eq_true rfl)))
    · rw [hb1, hb2] at hpt; exact False.elim (Bool.noConfusion (of_eq_true (hpt ▸ eq_true rfl)))
    · rfl
  · intro lam
    rcases hSL lam with ⟨β, e, he⟩
    let encode : { α : K.Idx // (ramseyTree K c).level α = lam } →
        ({ γ : K.Idx // K.lt γ lam } → Prop) := fun α γ =>
      c (predAt (ramseyTree K c) α.val γ.val (α.property.symm ▸ γ.property)) α.val = true
    refine ⟨β, fun α => e (encode α), ?_⟩
    intro α₁ α₂ heq
    have hfun : encode α₁ = encode α₂ := he heq
    apply Subtype.ext
    apply ramseyTree_sig_inj K c lam α₁.property α₂.property
    intro μ hμ
    have hpt : encode α₁ ⟨μ, hμ⟩ = encode α₂ ⟨μ, hμ⟩ := congrFun hfun ⟨μ, hμ⟩
    dsimp only [encode] at hpt
    cases hb1 : c (predAt (ramseyTree K c) α₁.val μ (α₁.property.symm ▸ hμ)) α₁.val <;>
    cases hb2 : c (predAt (ramseyTree K c) α₂.val μ (α₂.property.symm ▸ hμ)) α₂.val
    · rfl
    · rw [hb1, hb2] at hpt; exact False.elim (Bool.noConfusion (of_eq_true (hpt.symm ▸ eq_true rfl)))
    · rw [hb1, hb2] at hpt; exact False.elim (Bool.noConfusion (of_eq_true (hpt ▸ eq_true rfl)))
    · rfl

private theorem treeProperty_implies_partition (K : CardinalOrder)
    (hInacc : IsInaccessible K) (hTP : HasTreeProperty K) : HasPartitionProp K := by
  intro c
  rcases hTP (ramseyTree K c) (ramseyTree_isKappaTree K hInacc c) with ⟨B, hBchain, hBcof⟩
  let bAt : K.Idx → K.Idx := fun lam => Classical.choose (hBcof lam)
  have hbIn : ∀ lam, B (bAt lam) := fun lam => (Classical.choose_spec (hBcof lam)).1
  have hbLv : ∀ lam, ramseyHeight K c (bAt lam) = lam := fun lam => (Classical.choose_spec (hBcof lam)).2
  have hbMono : ∀ {l₁ l₂ : K.Idx}, K.lt l₁ l₂ → ramseyPredAux K c (bAt l₁) (bAt l₂) := by
    intro l₁ l₂ hlt
    rcases hBchain (bAt l₁) (bAt l₂) (hbIn l₁) (hbIn l₂) with heq | h12 | h21
    · exfalso; exact lt_ne K hlt ((hbLv l₁).symm.trans ((congrArg (ramseyHeight K c) heq).trans (hbLv l₂)))
    · exact h12
    · exfalso; exact lt_asymm K hlt (hbLv l₁ ▸ hbLv l₂ ▸ (ramseyHeight_spec K c _).2.1 _ h21)
  have hbColor : ∀ {l₁ l₂ l₃ : K.Idx}, K.lt l₁ l₂ → K.lt l₂ l₃ →
      c (bAt l₁) (bAt l₂) = c (bAt l₁) (bAt l₃) := by
    intro l₁ l₂ l₃ h12 h23
    have h12' := hbMono h12
    have h23' := hbMono h23
    rw [ramseyPredAux_eq] at h23'
    exact h23'.2 (bAt l₁) (ramseyLt_lt K c h12') h12'
  let colorOf : K.Idx → Bool := fun lam =>
    c (bAt lam) (bAt (Classical.choose (hInacc.1 lam)))
  have hcolorOf_spec : ∀ {l₁ l₂ : K.Idx}, K.lt l₁ l₂ →
      c (bAt l₁) (bAt l₂) = colorOf l₁ := by
    intro l₁ l₂ h12
    let lam' := Classical.choose (hInacc.1 l₁)
    have h1' : K.lt l₁ lam' := Classical.choose_spec (hInacc.1 l₁)
    rcases K.lt_trichotomy l₂ lam' with h | h | h
    · exact hbColor h12 h
    · exact h ▸ rfl
    · exact (hbColor h1' h).symm
  let Htrue : K.Idx → Prop := fun x => ∃ lam, x = bAt lam ∧ colorOf lam = true
  let Hfalse : K.Idx → Prop := fun x => ∃ lam, x = bAt lam ∧ colorOf lam = false
  have hbunb : ∀ α : K.Idx, ∃ lam, K.lt α (bAt lam) := by
    intro α
    rcases hInacc.1 α with ⟨lam, hαl⟩
    refine ⟨lam, ?_⟩
    rcases (ramseyHeight_spec K c (bAt lam)).1 with hlt | heq
    · rw [hbLv lam] at hlt; exact K.lt_trans hαl hlt
    · rw [hbLv lam] at heq; exact heq ▸ hαl
  by_cases ht : IsUnbounded K Htrue
  · refine ⟨Htrue, ht, true, ?_⟩
    rintro _ _ ⟨l₁, rfl, hc1⟩ ⟨l₂, rfl, _⟩ hlt
    have hllt : K.lt l₁ l₂ := by
      rcases K.lt_trichotomy l₁ l₂ with h | h | h
      · exact h
      · exfalso; exact lt_ne K hlt (h ▸ rfl)
      · exfalso; exact lt_asymm K hlt (ramseyLt_lt K c (hbMono h))
    exact (hcolorOf_spec hllt).trans hc1
  · have hf : IsUnbounded K Hfalse := by
      rcases Classical.not_forall.mp ht with ⟨δ₀, hδ₀⟩
      intro α
      have htop : ∃ δ, (K.lt α δ ∨ α = δ) ∧ (K.lt δ₀ δ ∨ δ₀ = δ) := by
        rcases K.lt_trichotomy α δ₀ with h | h | h
        · exact ⟨δ₀, Or.inl h, Or.inr rfl⟩
        · exact ⟨δ₀, Or.inr h, Or.inr rfl⟩
        · exact ⟨α, Or.inr rfl, Or.inl h⟩
      rcases htop with ⟨δ, hαδ, hδ₀δ⟩
      rcases hbunb δ with ⟨lam, hδb⟩
      have hαb : K.lt α (bAt lam) := by
        rcases hαδ with h | h
        · exact K.lt_trans h hδb
        · exact h ▸ hδb
      have hδ₀b : K.lt δ₀ (bAt lam) := by
        rcases hδ₀δ with h | h
        · exact K.lt_trans h hδb
        · exact h ▸ hδb
      cases hc : colorOf lam with
      | true =>
          exact False.elim (hδ₀ ⟨bAt lam, ⟨lam, rfl, hc⟩, hδ₀b⟩)
      | false =>
          exact ⟨bAt lam, ⟨lam, rfl, hc⟩, hαb⟩
    refine ⟨Hfalse, hf, false, ?_⟩
    rintro _ _ ⟨l₁, rfl, hc1⟩ ⟨l₂, rfl, _⟩ hlt
    have hllt : K.lt l₁ l₂ := by
      rcases K.lt_trichotomy l₁ l₂ with h | h | h
      · exact h
      · exfalso; exact lt_ne K hlt (h ▸ rfl)
      · exfalso; exact lt_asymm K hlt (ramseyLt_lt K c (hbMono h))
    exact (hcolorOf_spec hllt).trans hc1

private theorem inaccessible_weaklyCompact_iff_treeProperty (K : CardinalOrder)
    (hInacc : IsInaccessible K) : IsWeaklyCompact K ↔ HasTreeProperty K :=
  ⟨weaklyCompact_implies_treeProperty K,
   fun hTP => ⟨hInacc, treeProperty_implies_partition K hInacc hTP⟩⟩

/-! ### 5. Jensen–Kunen Ineffability Theorem (Remark C) -/

private theorem club_tail_clean (K : CardinalOrder) (hNoMax : NoMax K) (γ : K.Idx) :
    IsClub K (fun α => K.lt γ α) := by
  constructor
  · intro α
    rcases K.lt_trichotomy α γ with h | h | h
    · rcases hNoMax γ with ⟨β, hβ⟩
      exact ⟨β, hβ, K.lt_trans h hβ⟩
    · rcases hNoMax γ with ⟨β, hβ⟩
      exact ⟨β, hβ, h ▸ hβ⟩
    · rcases hNoMax α with ⟨β, hβ⟩
      exact ⟨β, K.lt_trans h hβ, hβ⟩
  · intro α ⟨η, hηα⟩ hlim
    rcases hlim η hηα with ⟨δ, hγδ, _, hδα⟩
    exact K.lt_trans hγδ hδα

private theorem stationary_unbounded (K : CardinalOrder) (hNoMax : NoMax K)
    {S : K.Idx → Prop} (hS : IsStationary K S) : IsUnbounded K S := by
  intro α
  exact hS (fun β => K.lt α β) (club_tail_clean K hNoMax α)

private theorem ineffable_implies_partition (K : CardinalOrder) (hNoMax : NoMax K)
    (hIneff : IsIneffablePair K) : HasPartitionProp K := by
  intro c
  let A : (α : K.Idx) → { γ : K.Idx // K.lt γ α } → Prop := fun α γ => c γ.val α = true
  let B : (α : K.Idx) → { γ : K.Idx // K.lt γ α } → Prop := fun _ _ => False
  rcases hIneff A B with ⟨X, _, hStat⟩
  have hSunb : IsUnbounded K (fun α =>
      ∀ (γ : K.Idx) (hγ : K.lt γ α), X γ ↔ c γ α = true) := by
    intro α
    rcases stationary_unbounded K hNoMax hStat α with ⟨β, hβ, hαβ⟩
    exact ⟨β, hβ.1, hαβ⟩
  let S1 : K.Idx → Prop := fun α =>
    (∀ (γ : K.Idx) (hγ : K.lt γ α), X γ ↔ c γ α = true) ∧ X α
  let S0 : K.Idx → Prop := fun α =>
    (∀ (γ : K.Idx) (hγ : K.lt γ α), X γ ↔ c γ α = true) ∧ ¬ X α
  by_cases h1 : IsUnbounded K S1
  · refine ⟨S1, h1, true, ?_⟩
    intro α β hα hβ hlt
    exact (hβ.1 α hlt).mp hα.2
  · have h0 : IsUnbounded K S0 := by
      rcases Classical.not_forall.mp h1 with ⟨δ₀, hδ₀⟩
      intro α
      have htop : ∃ δ, (K.lt α δ ∨ α = δ) ∧ (K.lt δ₀ δ ∨ δ₀ = δ) := by
        rcases K.lt_trichotomy α δ₀ with h | h | h
        · exact ⟨δ₀, Or.inl h, Or.inr rfl⟩
        · exact ⟨δ₀, Or.inr h, Or.inr rfl⟩
        · exact ⟨α, Or.inr rfl, Or.inl h⟩
      rcases htop with ⟨δ, hαδ, hδ₀δ⟩
      rcases hSunb δ with ⟨β, hβS, hδβ⟩
      have hαβ : K.lt α β := by rcases hαδ with h | h; exact K.lt_trans h hδβ; exact h ▸ hδβ
      have hδ₀β : K.lt δ₀ β := by rcases hδ₀δ with h | h; exact K.lt_trans h hδβ; exact h ▸ hδβ
      by_cases hXβ : X β
      · exact False.elim (hδ₀ ⟨β, ⟨hβS, hXβ⟩, hδ₀β⟩)
      · exact ⟨β, ⟨hβS, hXβ⟩, hαβ⟩
    refine ⟨S0, h0, false, ?_⟩
    intro α β hα hβ hlt
    cases hcab : c α β with
    | false => rfl
    | true => exact False.elim (hα.2 ((hβ.1 α hlt).mpr hcab))

private noncomputable def altClubSeq (K : CardinalOrder) {C₁ C₂ : K.Idx → Prop}
    (h1 : IsUnbounded K C₁) (h2 : IsUnbounded K C₂) (α : K.Idx) : Nat → K.Idx
  | 0 => Classical.choose (h1 α)
  | n + 1 =>
      if n % 2 = 0 then Classical.choose (h2 (altClubSeq K h1 h2 α n))
      else Classical.choose (h1 (altClubSeq K h1 h2 α n))

private theorem club_inter (K : CardinalOrder) (hUnc : IsUncountable K)
    {C₁ C₂ : K.Idx → Prop} (h1 : IsClub K C₁) (h2 : IsClub K C₂) :
    IsClub K (fun α => C₁ α ∧ C₂ α) := by
  constructor
  · intro α
    let seq := altClubSeq K h1.1 h2.1 α
    have hseq_gt0 : K.lt α (seq 0) := (Classical.choose_spec (h1.1 α)).2
    have hseq_c0 : C₁ (seq 0) := (Classical.choose_spec (h1.1 α)).1
    have hseq_step : ∀ n, K.lt (seq n) (seq (n + 1)) := by
      intro n
      dsimp only [seq, altClubSeq]
      split
      · exact (Classical.choose_spec (h2.1 (altClubSeq K h1.1 h2.1 α n))).2
      · exact (Classical.choose_spec (h1.1 (altClubSeq K h1.1 h2.1 α n))).2
    have hseq_even : ∀ k, C₁ (seq (2 * k)) := by
      intro k
      cases k with
      | zero => exact hseq_c0
      | succ k =>
          have hmod : ¬ (2 * k + 1) % 2 = 0 := by omega
          have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [heq]
          dsimp only [seq, altClubSeq]
          rw [if_neg hmod]
          exact (Classical.choose_spec (h1.1 (altClubSeq K h1.1 h2.1 α (2 * k + 1)))).1
    have hseq_odd : ∀ k, C₂ (seq (2 * k + 1)) := by
      intro k
      have hmod : (2 * k) % 2 = 0 := by omega
      dsimp only [seq, altClubSeq]
      rw [if_pos hmod]
      exact (Classical.choose_spec (h2.1 (altClubSeq K h1.1 h2.1 α (2 * k)))).1
    have hseq_mono : ∀ {m n : Nat}, m < n → K.lt (seq m) (seq n) := by
      intro m n hmn
      induction hmn with
      | refl => exact hseq_step m
      | @step k _ ih => exact K.lt_trans ih (hseq_step k)
    rcases wf_min K (fun δ => ∀ n, K.lt (seq n) δ) (hUnc.2 seq) with ⟨lam, hlamub, hlammin⟩
    have hαlam : K.lt α lam := K.lt_trans hseq_gt0 (hlamub 0)
    have hC1lam : C₁ lam := by
      apply h1.2 lam ⟨seq 0, hlamub 0⟩
      intro γ hγlam
      have hnotub : ¬ ∀ n, K.lt (seq n) γ := hlammin γ hγlam
      rcases Classical.not_forall.mp hnotub with ⟨n, hn⟩
      refine ⟨seq (2 * (n + 1)), hseq_even (n + 1), ?_, hlamub (2 * (n + 1))⟩
      have hlt : K.lt (seq n) (seq (2 * (n + 1))) := hseq_mono (by omega)
      rcases K.lt_trichotomy (seq n) γ with h | h | h
      · exact False.elim (hn h)
      · exact h ▸ hlt
      · exact K.lt_trans h hlt
    have hC2lam : C₂ lam := by
      apply h2.2 lam ⟨seq 0, hlamub 0⟩
      intro γ hγlam
      have hnotub : ¬ ∀ n, K.lt (seq n) γ := hlammin γ hγlam
      rcases Classical.not_forall.mp hnotub with ⟨n, hn⟩
      refine ⟨seq (2 * (n + 1) + 1), hseq_odd (n + 1), ?_, hlamub (2 * (n + 1) + 1)⟩
      have hlt : K.lt (seq n) (seq (2 * (n + 1) + 1)) := hseq_mono (by omega)
      rcases K.lt_trichotomy (seq n) γ with h | h | h
      · exact False.elim (hn h)
      · exact h ▸ hlt
      · exact K.lt_trans h hlt
    exact ⟨lam, ⟨hC1lam, hC2lam⟩, hαlam⟩
  · intro α hne hlim
    refine ⟨h1.2 α hne (fun γ hγ => ?_), h2.2 α hne (fun γ hγ => ?_)⟩
    · rcases hlim γ hγ with ⟨δ, ⟨hd1, _⟩, h1', h2'⟩; exact ⟨δ, hd1, h1', h2'⟩
    · rcases hlim γ hγ with ⟨δ, ⟨_, hd2⟩, h1', h2'⟩; exact ⟨δ, hd2, h1', h2'⟩

private def IsLimitOf (K : CardinalOrder) (C : K.Idx → Prop) (α : K.Idx) : Prop :=
  (∃ γ : K.Idx, K.lt γ α) ∧
  ∀ γ : K.Idx, K.lt γ α → ∃ δ : K.Idx, C δ ∧ K.lt γ δ ∧ K.lt δ α

private noncomputable def iterClubSeq (K : CardinalOrder) {C : K.Idx → Prop}
    (hC : IsUnbounded K C) (α : K.Idx) : Nat → K.Idx
  | 0 => Classical.choose (hC α)
  | n + 1 => Classical.choose (hC (iterClubSeq K hC α n))

private theorem club_derived (K : CardinalOrder) (hUnc : IsUncountable K)
    {C : K.Idx → Prop} (hC : IsClub K C) :
    IsClub K (fun α => C α ∧ IsLimitOf K C α) := by
  constructor
  · intro α
    let seq := iterClubSeq K hC.1 α
    have hseq_gt0 : K.lt α (seq 0) := (Classical.choose_spec (hC.1 α)).2
    have hseq_in : ∀ n, C (seq n) := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (hC.1 α)).1
      | succ n => exact (Classical.choose_spec (hC.1 (iterClubSeq K hC.1 α n))).1
    have hseq_step : ∀ n, K.lt (seq n) (seq (n + 1)) := fun n =>
      (Classical.choose_spec (hC.1 (iterClubSeq K hC.1 α n))).2
    rcases wf_min K (fun δ => ∀ n, K.lt (seq n) δ) (hUnc.2 seq) with ⟨lam, hlamub, hlammin⟩
    have hlim : IsLimitOf K C lam := by
      refine ⟨⟨seq 0, hlamub 0⟩, fun γ hγlam => ?_⟩
      rcases Classical.not_forall.mp (hlammin γ hγlam) with ⟨n, hn⟩
      refine ⟨seq (n + 1), hseq_in (n + 1), ?_, hlamub (n + 1)⟩
      rcases K.lt_trichotomy (seq n) γ with h | h | h
      · exact False.elim (hn h)
      · exact h ▸ hseq_step n
      · exact K.lt_trans h (hseq_step n)
    exact ⟨lam, ⟨hC.2 lam hlim.1 hlim.2, hlim⟩, K.lt_trans hseq_gt0 (hlamub 0)⟩
  · intro α hne hlim
    have hlimC : IsLimitOf K C α := by
      refine ⟨hne, fun γ hγα => ?_⟩
      rcases hlim γ hγα with ⟨δ, ⟨hCδ, _⟩, h1, h2⟩
      exact ⟨δ, hCδ, h1, h2⟩
    exact ⟨hC.2 α hlimC.1 hlimC.2, hlimC⟩

private def IsLocalClub (K : CardinalOrder) (α : K.Idx)
    (C : { γ : K.Idx // K.lt γ α } → Prop) : Prop :=
  (∃ γ : K.Idx, K.lt γ α) ∧
  (∀ (γ : K.Idx), K.lt γ α → ∃ (δ : K.Idx) (hδ : K.lt δ α), C ⟨δ, hδ⟩ ∧ K.lt γ δ) ∧
  (∀ (lam : K.Idx) (hl : K.lt lam α),
    (∃ γ : K.Idx, K.lt γ lam) →
    (∀ γ : K.Idx, K.lt γ lam → ∃ (δ : K.Idx) (hδ : K.lt δ α), C ⟨δ, hδ⟩ ∧ K.lt γ δ ∧ K.lt δ lam) →
    C ⟨lam, hl⟩)

private noncomputable def diamondPairAux (K : CardinalOrder) :
    (α : K.Idx) →
      ({ γ : K.Idx // K.lt γ α } → Prop) × ({ γ : K.Idx // K.lt γ α } → Prop) :=
  K.wf.fix (fun α ih =>
    if hex : ∃ (X C : { γ : K.Idx // K.lt γ α } → Prop),
        IsLocalClub K α C ∧
        ∀ (γ : K.Idx) (hγ : K.lt γ α), C ⟨γ, hγ⟩ →
          ¬ ∀ (δ : K.Idx) (hδ : K.lt δ γ),
              X ⟨δ, K.lt_trans hδ hγ⟩ ↔ (ih γ hγ).1 ⟨δ, hδ⟩
    then
      let X := Classical.choose hex
      let C := Classical.choose (Classical.choose_spec hex)
      (X, C)
    else (fun _ => False, fun _ => True))

private theorem diamondPairAux_eq (K : CardinalOrder) (α : K.Idx) :
    diamondPairAux K α =
      if hex : ∃ (X C : { γ : K.Idx // K.lt γ α } → Prop),
          IsLocalClub K α C ∧
          ∀ (γ : K.Idx) (hγ : K.lt γ α), C ⟨γ, hγ⟩ →
            ¬ ∀ (δ : K.Idx) (hδ : K.lt δ γ),
                X ⟨δ, K.lt_trans hδ hγ⟩ ↔ (diamondPairAux K γ).1 ⟨δ, hδ⟩
      then
        (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
      else (fun _ => False, fun _ => True) := by
  change WellFounded.fix K.wf _ α = _
  rw [WellFounded.fix_eq]
  rfl

private theorem ineffable_implies_diamond (K : CardinalOrder)
    (hUnc : IsUncountable K) (hNoMax : NoMax K) (hIneff : IsIneffablePair K) :
    HasDiamond K := by
  let D : (α : K.Idx) → { γ : K.Idx // K.lt γ α } → Prop := fun α => (diamondPairAux K α).1
  let E : (α : K.Idx) → { γ : K.Idx // K.lt γ α } → Prop := fun α => (diamondPairAux K α).2
  refine ⟨D, fun X => ?_⟩
  apply Classical.byContradiction
  intro hnotStat
  rcases Classical.not_forall.mp hnotStat with ⟨C, hCnot⟩
  have hC : IsClub K C := Classical.byContradiction (fun h => hCnot (fun hC' => False.elim (h hC')))
  have hmiss : ∀ α : K.Idx, C α → ¬ ∀ (γ : K.Idx) (hγ : K.lt γ α), X γ ↔ D α ⟨γ, hγ⟩ := by
    intro α hCα heq
    apply hCnot
    intro _
    exact ⟨α, heq, hCα⟩
  let C' : K.Idx → Prop := fun α => C α ∧ IsLimitOf K C α
  have hC' : IsClub K C' := club_derived K hUnc hC
  have hcounter : ∀ α : K.Idx, C' α →
      IsLocalClub K α (E α) ∧
      ∀ (γ : K.Idx) (hγ : K.lt γ α), E α ⟨γ, hγ⟩ →
        ¬ ∀ (δ : K.Idx) (hδ : K.lt δ γ), D α ⟨δ, K.lt_trans hδ hγ⟩ ↔ D γ ⟨δ, hδ⟩ := by
    intro α ⟨_, hlimα⟩
    have hex : ∃ (X0 C0 : { γ : K.Idx // K.lt γ α } → Prop),
        IsLocalClub K α C0 ∧
        ∀ (γ : K.Idx) (hγ : K.lt γ α), C0 ⟨γ, hγ⟩ →
          ¬ ∀ (δ : K.Idx) (hδ : K.lt δ γ),
              X0 ⟨δ, K.lt_trans hδ hγ⟩ ↔ (diamondPairAux K γ).1 ⟨δ, hδ⟩ := by
      refine ⟨fun γ => X γ.val, fun γ => C γ.val, ?_, ?_⟩
      · refine ⟨hlimα.1, ?_, ?_⟩
        · intro γ hγα
          rcases hlimα.2 γ hγα with ⟨δ, hCδ, hγδ, hδα⟩
          exact ⟨δ, hδα, hCδ, hγδ⟩
        · intro lam hlα hnel hliml
          apply hC.2 lam hnel
          intro γ hγl
          rcases hliml γ hγl with ⟨δ, _, hCδ, hγδ, hδl⟩
          exact ⟨δ, hCδ, hγδ, hδl⟩
      · intro γ hγα hCγ
        exact hmiss γ hCγ
    have heq := diamondPairAux_eq K α
    rw [dif_pos hex] at heq
    have hD : D α = Classical.choose hex := congrArg Prod.fst heq
    have hE : E α = Classical.choose (Classical.choose_spec hex) := congrArg Prod.snd heq
    rw [hD, hE]
    exact Classical.choose_spec (Classical.choose_spec hex)
  rcases hIneff D E with ⟨Dstar, Estar, hStat⟩
  have hSC'_unb : ∀ β : K.Idx, ∃ α : K.Idx,
      ((∀ (γ : K.Idx) (hγ : K.lt γ α), Dstar γ ↔ D α ⟨γ, hγ⟩) ∧
       (∀ (γ : K.Idx) (hγ : K.lt γ α), Estar γ ↔ E α ⟨γ, hγ⟩)) ∧
      C' α ∧ K.lt β α := by
    intro β
    have hcl := club_inter K hUnc hC' (club_tail_clean K hNoMax β)
    rcases hStat _ hcl with ⟨α, hSα, hC'α, hβα⟩
    exact ⟨α, hSα, hC'α, hβα⟩
  have hEstar_club : IsClub K Estar := by
    constructor
    · intro β
      rcases hSC'_unb β with ⟨α, ⟨_, hEα⟩, hC'α, hβα⟩
      rcases (hcounter α hC'α).1.2.1 β hβα with ⟨δ, hδα, hEδ, hβδ⟩
      exact ⟨δ, (hEα δ hδα).mpr hEδ, hβδ⟩
    · intro lam hnel hliml
      rcases hSC'_unb lam with ⟨α, ⟨_, hEα⟩, hC'α, hlα⟩
      have hEl : E α ⟨lam, hlα⟩ := by
        apply (hcounter α hC'α).1.2.2 lam hlα hnel
        intro γ hγl
        rcases hliml γ hγl with ⟨δ, hEstarδ, hγδ, hδl⟩
        have hδα : K.lt δ α := K.lt_trans hδl hlα
        exact ⟨δ, hδα, (hEα δ hδα).mp hEstarδ, hγδ, hδl⟩
      exact (hEα lam hlα).mpr hEl
  rcases hStat Estar hEstar_club with ⟨γ, ⟨hDγ, _⟩, hEstarγ⟩
  rcases hSC'_unb γ with ⟨α, ⟨hDα, hEα⟩, hC'α, hγα⟩
  have hEαγ : E α ⟨γ, hγα⟩ := (hEα γ hγα).mp hEstarγ
  apply (hcounter α hC'α).2 γ hγα hEαγ
  intro δ hδγ
  exact (hDα δ (K.lt_trans hδγ hγα)).symm.trans (hDγ δ hδγ)

/-! ### 6. Concrete Non-Vacuity Witness at ω (`natCardinal`) -/

private theorem natCardinal_regular : IsRegular natCardinal := by
  intro β f
  have haux : ∀ (m : Nat) (g : { γ : Nat // γ < m } → Nat),
      ∃ δ : Nat, ∀ γ (hγ : γ < m), g ⟨γ, hγ⟩ < δ := by
    intro m
    induction m with
    | zero =>
        intro g
        exact ⟨0, fun γ hγ => False.elim (Nat.not_lt_zero γ hγ)⟩
    | succ m ih =>
        intro g
        rcases ih (fun x => g ⟨x.val, Nat.lt_succ_of_lt x.property⟩) with ⟨δ, hδ⟩
        refine ⟨max δ (g ⟨m, Nat.lt_succ_self m⟩) + 1, fun γ hγ => ?_⟩
        by_cases hlt : γ < m
        · have h1 : g ⟨γ, hγ⟩ < δ := hδ γ hlt
          omega
        · have heq : γ = m := by omega
          subst heq
          omega
  exact haux β f

private noncomputable def bitEncode :
    ∀ (m : Nat), ({ γ : Nat // γ < m } → Prop) → Nat
  | 0, _ => 0
  | m + 1, P =>
      bitEncode m (fun x => P ⟨x.val, Nat.lt_succ_of_lt x.property⟩) +
      (if @decide (P ⟨m, Nat.lt_succ_self m⟩) (Classical.propDecidable _) then 2 ^ m else 0)

private theorem bitEncode_lt :
    ∀ (m : Nat) (P : { γ : Nat // γ < m } → Prop), bitEncode m P < 2 ^ m
  | 0, _ => Nat.lt_succ_self 0
  | m + 1, P => by
      have ih := bitEncode_lt m (fun x => P ⟨x.val, Nat.lt_succ_of_lt x.property⟩)
      dsimp only [bitEncode]
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
        rw [Nat.pow_succ]; omega
      split <;> omega

private theorem bitEncode_inj :
    ∀ (m : Nat) (P Q : { γ : Nat // γ < m } → Prop),
      bitEncode m P = bitEncode m Q → P = Q
  | 0, P, Q, _ => by
      funext x
      exact False.elim (Nat.not_lt_zero x.val x.property)
  | m + 1, P, Q, heq => by
      let P' : { γ : Nat // γ < m } → Prop := fun x => P ⟨x.val, Nat.lt_succ_of_lt x.property⟩
      let Q' : { γ : Nat // γ < m } → Prop := fun x => Q ⟨x.val, Nat.lt_succ_of_lt x.property⟩
      have hP' := bitEncode_lt m P'
      have hQ' := bitEncode_lt m Q'
      change bitEncode m P' +
          (if @decide (P ⟨m, Nat.lt_succ_self m⟩) (Classical.propDecidable _) then 2 ^ m else 0) =
        bitEncode m Q' +
          (if @decide (Q ⟨m, Nat.lt_succ_self m⟩) (Classical.propDecidable _) then 2 ^ m else 0) at heq
      have hiff : P ⟨m, Nat.lt_succ_self m⟩ ↔ Q ⟨m, Nat.lt_succ_self m⟩ := by
        by_cases hp : P ⟨m, Nat.lt_succ_self m⟩ <;> by_cases hq : Q ⟨m, Nat.lt_succ_self m⟩
        · exact ⟨fun _ => hq, fun _ => hp⟩
        · exfalso
          rw [@decide_eq_true _ (Classical.propDecidable _) hp,
              @decide_eq_false _ (Classical.propDecidable _) hq] at heq
          simp only [↓reduceIte, Bool.false_eq_true] at heq
          omega
        · exfalso
          rw [@decide_eq_false _ (Classical.propDecidable _) hp,
              @decide_eq_true _ (Classical.propDecidable _) hq] at heq
          simp only [↓reduceIte, Bool.false_eq_true] at heq
          omega
        · exact ⟨fun h => False.elim (hp h), fun h => False.elim (hq h)⟩
      have hlow : bitEncode m P' = bitEncode m Q' := by
        by_cases hp : P ⟨m, Nat.lt_succ_self m⟩
        · have hq : Q ⟨m, Nat.lt_succ_self m⟩ := hiff.mp hp
          rw [@decide_eq_true _ (Classical.propDecidable _) hp,
              @decide_eq_true _ (Classical.propDecidable _) hq] at heq
          simp only [↓reduceIte] at heq
          omega
        · have hq : ¬ Q ⟨m, Nat.lt_succ_self m⟩ := fun h => hp (hiff.mpr h)
          rw [@decide_eq_false _ (Classical.propDecidable _) hp,
              @decide_eq_false _ (Classical.propDecidable _) hq] at heq
          simp only [Bool.false_eq_true, ↓reduceIte] at heq
          omega
      have hsub : P' = Q' := bitEncode_inj m P' Q' hlow
      funext ⟨γ, hγ⟩
      by_cases hlt : γ < m
      · exact congrFun hsub ⟨γ, hlt⟩
      · have hgm : γ = m := by omega
        subst hgm
        exact propext hiff

private theorem natCardinal_inaccessible : IsInaccessible natCardinal := by
  refine ⟨fun (n : Nat) => ⟨(n + 1 : Nat), by change n < n + 1; omega⟩, natCardinal_regular, fun (α : Nat) => ?_⟩
  refine ⟨(2 ^ α : Nat), fun P => ⟨bitEncode α P, bitEncode_lt α P⟩, ?_⟩
  intro P Q heq
  exact bitEncode_inj α P Q (congrArg Subtype.val heq)

private theorem finite_pigeonhole {α : Type} {S : α → Prop} (hfin : HasSizeLt natCardinal S)
    (R : Nat → α → Prop) (hdown : ∀ x m n, S x → m ≤ n → R n x → R m x)
    (hex : ∀ n : Nat, ∃ x, S x ∧ R n x) :
    ∃ x, S x ∧ ∀ n : Nat, R n x := by
  classical
  apply Classical.byContradiction
  intro hno
  rcases hfin with ⟨β, e, he⟩
  let f : { γ : Nat // γ < β } → Nat := fun γ =>
    if h : ∃ x : { z : α // S z }, e x = γ then
      let x := Classical.choose h
      Classical.choose (Classical.not_forall.mp (fun hall => hno ⟨x.val, x.property, hall⟩))
    else 0
  rcases natCardinal_regular β f with ⟨N, hN⟩
  rcases hex N with ⟨x, hxS, hxR⟩
  let γ : { γ : Nat // γ < β } := e ⟨x, hxS⟩
  have h : ∃ x' : { z : α // S z }, e x' = γ := ⟨⟨x, hxS⟩, rfl⟩
  have hxeq : Classical.choose h = ⟨x, hxS⟩ := he (Classical.choose_spec h)
  have hfail : ¬ R (f γ) (Classical.choose h).val := by
    dsimp only [f]
    rw [dif_pos h]
    exact Classical.choose_spec (Classical.not_forall.mp (fun hall =>
      hno ⟨(Classical.choose h).val, (Classical.choose h).property, hall⟩))
  rw [hxeq] at hfail
  exact hfail (hdown x (f γ) N hxS (Nat.le_of_lt (hN γ.val γ.property)) hxR)

private def natLevel (T : KTree natCardinal) (x : T.Node) : Nat := T.level x

private def HasInfDesc (T : KTree natCardinal) (x : T.Node) : Prop :=
  ∀ m : Nat, ∃ y : T.Node, T.tlt x y ∧ natLevel T y = natLevel T x + m + 1

private noncomputable def natBranchAux (T : KTree natCardinal)
    (hroot : ∃ r : T.Node, natLevel T r = 0 ∧ HasInfDesc T r)
    (hstep : ∀ x : T.Node, HasInfDesc T x →
      ∃ y : T.Node, T.tlt x y ∧ natLevel T y = natLevel T x + 1 ∧ HasInfDesc T y) :
    Nat → { x : T.Node // HasInfDesc T x }
  | 0 => ⟨Classical.choose hroot, (Classical.choose_spec hroot).2⟩
  | n + 1 =>
      let prev := natBranchAux T hroot hstep n
      ⟨Classical.choose (hstep prev.val prev.property),
       (Classical.choose_spec (hstep prev.val prev.property)).2.2⟩

private theorem natCardinal_treeProperty : HasTreeProperty natCardinal := by
  intro T hT
  have hroot : ∃ r : T.Node, natLevel T r = 0 ∧ HasInfDesc T r := by
    have h0fin : HasSizeLt natCardinal (fun r : T.Node => natLevel T r = 0) := hT.2 (0 : Nat)
    exact finite_pigeonhole h0fin
      (fun m r => ∃ y : T.Node, T.tlt r y ∧ natLevel T y = natLevel T r + m + 1)
      (by
        intro r m n _ hmn ⟨y, hry, hyL⟩
        by_cases hlt : natLevel T r + m + 1 < natLevel T r + n + 1
        · have hlt' : natCardinal.lt (natLevel T r + m + 1) (T.level y) := by
            change natLevel T r + m + 1 < natLevel T y
            omega
          let z := predAt T y (natLevel T r + m + 1) hlt'
          have hzL : natLevel T z = natLevel T r + m + 1 := predAt_level T y _ hlt'
          have hzy : T.tlt z y := predAt_tlt T y (natLevel T r + m + 1) hlt'
          have hrz : T.tlt r z := by
            rcases T.pred_linear hry hzy with heq | h1 | h2
            · exfalso; rw [heq] at hzL; omega
            · exact h1
            · exfalso
              have hlt2 : natLevel T z < natLevel T r := T.level_mono h2
              omega
          exact ⟨z, hrz, hzL⟩
        · have heq : m = n := by omega
          subst heq; exact ⟨y, hry, hyL⟩)
      (by
        intro m
        rcases hT.1 (m + 1) with ⟨y, hyL⟩
        have hyL' : natLevel T y = m + 1 := hyL
        have h0lt : natCardinal.lt (0 : Nat) (T.level y) := by
          change 0 < natLevel T y; omega
        have hr0 : natLevel T (predAt T y (0 : Nat) h0lt) = 0 := predAt_level T y (0 : Nat) h0lt
        refine ⟨predAt T y (0 : Nat) h0lt, hr0, y, predAt_tlt T y (0 : Nat) h0lt, ?_⟩
        omega)
  have hstep : ∀ x : T.Node, HasInfDesc T x →
      ∃ y : T.Node, T.tlt x y ∧ natLevel T y = natLevel T x + 1 ∧ HasInfDesc T y := by
    intro x hx
    let S : T.Node → Prop := fun y => T.tlt x y ∧ natLevel T y = natLevel T x + 1
    have hSfin : HasSizeLt natCardinal S :=
      hasSizeLt_mono natCardinal (fun _ hy => hy.2) (hT.2 (natLevel T x + 1))
    have hres := finite_pigeonhole hSfin
      (fun m y => ∃ z : T.Node, T.tlt y z ∧ natLevel T z = natLevel T y + m + 1)
      (by
        intro y m n _ hmn ⟨z, hyz, hzL⟩
        by_cases hlt : natLevel T y + m + 1 < natLevel T y + n + 1
        · have hlt' : natCardinal.lt (natLevel T y + m + 1) (T.level z) := by
            change natLevel T y + m + 1 < natLevel T z; omega
          let w := predAt T z (natLevel T y + m + 1) hlt'
          have hwL : natLevel T w = natLevel T y + m + 1 := predAt_level T z _ hlt'
          have hwz : T.tlt w z := predAt_tlt T z (natLevel T y + m + 1) hlt'
          have hyw : T.tlt y w := by
            rcases T.pred_linear hyz hwz with heq | h1 | h2
            · exfalso; rw [heq] at hwL; omega
            · exact h1
            · exfalso
              have hlt2 : natLevel T w < natLevel T y := T.level_mono h2
              omega
          exact ⟨w, hyw, hwL⟩
        · have heq : m = n := by omega
          subst heq; exact ⟨z, hyz, hzL⟩)
      (by
        intro m
        rcases hx (m + 1) with ⟨z, hxz, hzL⟩
        have hlt1 : natCardinal.lt (natLevel T x + 1) (T.level z) := by
          change natLevel T x + 1 < natLevel T z; omega
        let y := predAt T z (natLevel T x + 1) hlt1
        have hyL : natLevel T y = natLevel T x + 1 := predAt_level T z _ hlt1
        have hyz : T.tlt y z := predAt_tlt T z (natLevel T x + 1) hlt1
        have hxy : T.tlt x y := by
          rcases T.pred_linear hxz hyz with heq | h1 | h2
          · exfalso; rw [heq] at hyL; omega
          · exact h1
          · exfalso
            have hlt2 : natLevel T y < natLevel T x := T.level_mono h2
            omega
        refine ⟨y, ⟨hxy, hyL⟩, z, hyz, ?_⟩
        omega)
    rcases hres with ⟨y, ⟨hxy, hyL⟩, hyinf⟩
    exact ⟨y, hxy, hyL, hyinf⟩
  let branch := natBranchAux T hroot hstep
  have hbrL : ∀ n : Nat, natLevel T (branch n).val = n := by
    intro n
    induction n with
    | zero => exact (Classical.choose_spec hroot).1
    | succ n ih =>
        have h := (Classical.choose_spec (hstep (branch n).val (branch n).property)).2.1
        change natLevel T (Classical.choose (hstep (branch n).val (branch n).property)) = n + 1
        rw [h, ih]
  have hbrStep : ∀ n : Nat, T.tlt (branch n).val (branch (n + 1)).val := fun n =>
    (Classical.choose_spec (hstep (branch n).val (branch n).property)).1
  have hbrMono : ∀ {m n : Nat}, m < n → T.tlt (branch m).val (branch n).val := by
    intro m n hmn
    induction hmn with
    | refl => exact hbrStep m
    | @step k _ ih => exact T.tlt_trans ih (hbrStep k)
  refine ⟨fun x => ∃ n : Nat, x = (branch n).val, ?_, fun (n : Nat) => ⟨(branch n).val, ⟨n, rfl⟩, hbrL n⟩⟩
  rintro x y ⟨m, rfl⟩ ⟨n, rfl⟩
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · exact Or.inr (Or.inl (hbrMono hlt))
  · exact Or.inl (heq ▸ rfl)
  · exact Or.inr (Or.inr (hbrMono hgt))

/-! ### 7. Assembly of `OMA.solution` -/

private theorem main_proof : type_of% @OMA.S_mo_161868.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact souslin_is_aronszajn
  · exact treeProperty_implies_noSouslin
  · exact inaccessible_weaklyCompact_iff_treeProperty
  · intro K hWC
    exact treeProperty_implies_noSouslin K (weaklyCompact_implies_treeProperty K hWC)
  · intro K hInacc
    have hiff := inaccessible_weaklyCompact_iff_treeProperty K hInacc
    constructor
    · rintro ⟨hnWC, hNoS⟩
      refine ⟨?_, hNoS⟩
      have hnTP : ¬ HasTreeProperty K := fun hTP => hnWC (hiff.mpr hTP)
      rcases Classical.not_forall.mp hnTP with ⟨T, hTnot⟩
      refine ⟨T, Classical.byContradiction (fun h => hTnot (fun hKT => False.elim (h hKT))), ?_⟩
      intro hbr
      apply hTnot
      intro _
      exact hbr
    · rintro ⟨⟨T, hKT, hNoB⟩, hNoS⟩
      refine ⟨fun hWC => hNoB (hiff.mp hWC T hKT), hNoS⟩
  · intro K hUnc hInacc hIneff
    have hPart := ineffable_implies_partition K hInacc.1 hIneff
    have hWC : IsWeaklyCompact K := ⟨hInacc, hPart⟩
    have hTP := weaklyCompact_implies_treeProperty K hWC
    have hNoS := treeProperty_implies_noSouslin K hTP
    have hDiam := ineffable_implies_diamond K hUnc hInacc.1 hIneff
    exact ⟨hWC, hTP, hNoS, hDiam⟩
  · have hInacc := natCardinal_inaccessible
    have hTP := natCardinal_treeProperty
    have hPart := treeProperty_implies_partition natCardinal hInacc hTP
    have hWC : IsWeaklyCompact natCardinal := ⟨hInacc, hPart⟩
    have hNoS := treeProperty_implies_noSouslin natCardinal hTP
    exact ⟨hInacc, hTP, hPart, hWC, hNoS⟩

end OMA.P_mo_161868

theorem OMA.solution : type_of% @OMA.S_mo_161868.main :=
  OMA.P_mo_161868.main_proof
