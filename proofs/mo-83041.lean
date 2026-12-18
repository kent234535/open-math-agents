import OMAStatements.S_mo_83041

open OMA.S_mo_83041

/-!
# Proof of MO 83041: Local Finite Presentability of QCoh on a Concentrated Stack

We prove all three parts of `OMA.S_mo_83041.main`:
1. Closure of `IsFinitelyPresented` under `zeroObj`, `biprod`, and `cokerObj`.
2. Rydh's LFP descent theorem via an affine Noetherian approximation `h : NoetherianApprox C C₀`:
   - `h.pullObj` preserves finite presentation;
   - `IsLocallyFinitelyPresentable C₀ → IsLocallyFinitelyPresentable C`;
   - every finitely generated object of `C` is a quotient of a finitely presented object.
3. Concrete non-vacuous non-Noetherian instantiation by the Boolean ring `R = F_2^N`
   over `F_2`, with `Mod_R` and `Mod_{F_2}` as Grothendieck abelian categories.
-/

/-! ## Section 1: Closure of Finitely Presented Objects -/

private theorem add_zero_right (C : AbCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.addMor f (C.zeroMor X Y) = f := by
  rw [C.add_comm, C.zero_add]

private theorem fp_zero (C : GrothAbCat) : IsFinitelyPresented C C.cat.zeroObj := by
  intro I D Y c _hc
  constructor
  · intro f
    refine ⟨I.base, C.cat.zeroMor C.cat.zeroObj (D.obj I.base), ?_⟩
    rw [C.cat.comp_zero, C.cat.zero_unique_from f]
  · intro i g₁ g₂ _heq
    refine ⟨i, I.le_refl i, ?_⟩
    rw [C.cat.zero_unique_from g₁, C.cat.zero_unique_from g₂]

private theorem fp_biprod (C : GrothAbCat) (X Y : C.cat.Obj)
    (hX : IsFinitelyPresented C X) (hY : IsFinitelyPresented C Y) :
    IsFinitelyPresented C (C.cat.biprod X Y) := by
  intro I D Z c hc
  obtain ⟨hXfac, hXuniq⟩ := hX I D Z c hc
  obtain ⟨hYfac, hYuniq⟩ := hY I D Z c hc
  constructor
  · intro f
    obtain ⟨i₁, g₁, hg₁⟩ := hXfac (C.cat.comp f (C.cat.inl X Y))
    obtain ⟨i₂, g₂, hg₂⟩ := hYfac (C.cat.comp f (C.cat.inr X Y))
    let i := I.upper i₁ i₂
    have h₁ : I.le i₁ i := I.le_upper_left i₁ i₂
    have h₂ : I.le i₂ i := I.le_upper_right i₁ i₂
    let g : C.cat.Hom (C.cat.biprod X Y) (D.obj i) :=
      C.cat.addMor
        (C.cat.comp (C.cat.comp (D.map h₁) g₁) (C.cat.fst X Y))
        (C.cat.comp (C.cat.comp (D.map h₂) g₂) (C.cat.snd X Y))
    refine ⟨i, g, ?_⟩
    show C.cat.comp (c.inj i) _ = f
    rw [C.cat.comp_add]
    rw [← C.cat.comp_assoc, ← C.cat.comp_assoc, c.comm h₁, hg₁]
    rw [← C.cat.comp_assoc, ← C.cat.comp_assoc, c.comm h₂, hg₂]
    rw [C.cat.comp_assoc, C.cat.comp_assoc, ← C.cat.comp_add, C.cat.biprod_id, C.cat.comp_id]
  · intro i g₁ g₂ heq
    have heqX : C.cat.comp (c.inj i) (C.cat.comp g₁ (C.cat.inl X Y)) =
        C.cat.comp (c.inj i) (C.cat.comp g₂ (C.cat.inl X Y)) := by
      rw [← C.cat.comp_assoc, ← C.cat.comp_assoc, heq]
    have heqY : C.cat.comp (c.inj i) (C.cat.comp g₁ (C.cat.inr X Y)) =
        C.cat.comp (c.inj i) (C.cat.comp g₂ (C.cat.inr X Y)) := by
      rw [← C.cat.comp_assoc, ← C.cat.comp_assoc, heq]
    obtain ⟨j₁, h₁, hXeq⟩ := hXuniq i _ _ heqX
    obtain ⟨j₂, h₂, hYeq⟩ := hYuniq i _ _ heqY
    let j := I.upper j₁ j₂
    have hj₁ : I.le j₁ j := I.le_upper_left j₁ j₂
    have hj₂ : I.le j₂ j := I.le_upper_right j₁ j₂
    have hij : I.le i j := I.le_trans h₁ hj₁
    refine ⟨j, hij, ?_⟩
    have hX' : C.cat.comp (C.cat.comp (D.map hij) g₁) (C.cat.inl X Y) =
        C.cat.comp (C.cat.comp (D.map hij) g₂) (C.cat.inl X Y) := by
      rw [C.cat.comp_assoc, C.cat.comp_assoc]
      have hd : D.map hij = C.cat.comp (D.map hj₁) (D.map h₁) := (D.map_comp h₁ hj₁).symm
      rw [hd, C.cat.comp_assoc, C.cat.comp_assoc, hXeq]
    have hY' : C.cat.comp (C.cat.comp (D.map hij) g₁) (C.cat.inr X Y) =
        C.cat.comp (C.cat.comp (D.map hij) g₂) (C.cat.inr X Y) := by
      rw [C.cat.comp_assoc, C.cat.comp_assoc]
      have hd : D.map hij = C.cat.comp (D.map hj₂) (D.map h₂) := (D.map_comp h₂ hj₂).symm
      rw [hd, C.cat.comp_assoc, C.cat.comp_assoc, hYeq]
    calc
      C.cat.comp (D.map hij) g₁
          = C.cat.comp (C.cat.comp (D.map hij) g₁) (C.cat.id (C.cat.biprod X Y)) :=
            (C.cat.comp_id _).symm
      _ = C.cat.comp (C.cat.comp (D.map hij) g₁)
            (C.cat.addMor (C.cat.comp (C.cat.inl X Y) (C.cat.fst X Y))
              (C.cat.comp (C.cat.inr X Y) (C.cat.snd X Y))) := by
            rw [C.cat.biprod_id]
      _ = C.cat.addMor
            (C.cat.comp (C.cat.comp (C.cat.comp (D.map hij) g₁) (C.cat.inl X Y)) (C.cat.fst X Y))
            (C.cat.comp (C.cat.comp (C.cat.comp (D.map hij) g₁) (C.cat.inr X Y)) (C.cat.snd X Y)) := by
            rw [C.cat.comp_add, ← C.cat.comp_assoc, ← C.cat.comp_assoc]
      _ = C.cat.addMor
            (C.cat.comp (C.cat.comp (C.cat.comp (D.map hij) g₂) (C.cat.inl X Y)) (C.cat.fst X Y))
            (C.cat.comp (C.cat.comp (C.cat.comp (D.map hij) g₂) (C.cat.inr X Y)) (C.cat.snd X Y)) := by
            rw [hX', hY']
      _ = C.cat.comp (C.cat.comp (D.map hij) g₂)
            (C.cat.addMor (C.cat.comp (C.cat.inl X Y) (C.cat.fst X Y))
              (C.cat.comp (C.cat.inr X Y) (C.cat.snd X Y))) := by
            rw [C.cat.comp_add, ← C.cat.comp_assoc, ← C.cat.comp_assoc]
      _ = C.cat.comp (D.map hij) g₂ := by
            rw [C.cat.biprod_id, C.cat.comp_id]

private theorem fp_coker (C : GrothAbCat) {Q P : C.cat.Obj} (u : C.cat.Hom Q P)
    (hQ : IsFinitelyPresented C Q) (hP : IsFinitelyPresented C P) :
    IsFinitelyPresented C (C.cat.cokerObj u) := by
  intro I D Y c hc
  obtain ⟨hQfac, hQuniq⟩ := hQ I D Y c hc
  obtain ⟨hPfac, hPuniq⟩ := hP I D Y c hc
  let _ := hQfac
  constructor
  · intro f
    obtain ⟨i, g, hg⟩ := hPfac (C.cat.comp f (C.cat.cokerProj u))
    have hgu : C.cat.comp (c.inj i) (C.cat.comp g u) =
        C.cat.comp (c.inj i) (C.cat.zeroMor Q (D.obj i)) := by
      rw [← C.cat.comp_assoc, hg, C.cat.comp_assoc, C.cat.coker_comp,
          C.cat.comp_zero, C.cat.comp_zero]
    obtain ⟨j, hij, hju⟩ := hQuniq i (C.cat.comp g u) (C.cat.zeroMor Q (D.obj i)) hgu
    have hzero : C.cat.comp (C.cat.comp (D.map hij) g) u = C.cat.zeroMor Q (D.obj j) := by
      rw [C.cat.comp_assoc, hju, C.cat.comp_zero]
    let g' := C.cat.cokerDesc u (C.cat.comp (D.map hij) g) hzero
    refine ⟨j, g', ?_⟩
    apply C.cat.cokerProj_epi u
    rw [C.cat.comp_assoc, C.cat.cokerDesc_proj, ← C.cat.comp_assoc, c.comm hij, hg]
  · intro i g₁ g₂ heq
    have heqP : C.cat.comp (c.inj i) (C.cat.comp g₁ (C.cat.cokerProj u)) =
        C.cat.comp (c.inj i) (C.cat.comp g₂ (C.cat.cokerProj u)) := by
      rw [← C.cat.comp_assoc, ← C.cat.comp_assoc, heq]
    obtain ⟨j, hij, hPeq⟩ := hPuniq i _ _ heqP
    refine ⟨j, hij, ?_⟩
    apply C.cat.cokerProj_epi u
    rw [C.cat.comp_assoc, C.cat.comp_assoc, hPeq]

/-! ## Section 2: Rydh's LFP Descent Theorem -/

private theorem adjTo_nat_right {C C₀ : GrothAbCat} (h : NoetherianApprox C C₀)
    {A : C₀.cat.Obj} {X Y : C.cat.Obj} (u : C.cat.Hom X Y) (f : C.cat.Hom (h.pullObj A) X) :
    h.adjTo (C.cat.comp u f) = C₀.cat.comp (h.pushMap u) (h.adjTo f) := by
  have h1 : h.adjFrom (C₀.cat.comp (h.pushMap u) (h.adjTo f)) = C.cat.comp u f := by
    rw [h.adj_nat_right, h.adj_left_inv]
  rw [← h1, h.adj_right_inv]

private theorem adjTo_nat_left {C C₀ : GrothAbCat} (h : NoetherianApprox C C₀)
    {A B : C₀.cat.Obj} {X : C.cat.Obj} (v : C₀.cat.Hom A B) (f : C.cat.Hom (h.pullObj B) X) :
    h.adjTo (C.cat.comp f (h.pullMap v)) = C₀.cat.comp (h.adjTo f) v := by
  have h1 : h.adjFrom (C₀.cat.comp (h.adjTo f) v) = C.cat.comp f (h.pullMap v) := by
    rw [h.adj_nat_left, h.adj_left_inv]
  rw [← h1, h.adj_right_inv]

private def pullDiag {C C₀ : GrothAbCat} (h : NoetherianApprox C C₀)
    {I : DirectedPoset} (D₀ : DirectedDiagram C₀.cat I) : DirectedDiagram C.cat I where
  obj := fun i => h.pullObj (D₀.obj i)
  map := fun hij => h.pullMap (D₀.map hij)
  map_id := fun i => by rw [D₀.map_id, h.pull_id]
  map_comp := fun hij hjk => by rw [← h.pull_comp, D₀.map_comp]

private def pullCocone {C C₀ : GrothAbCat} (h : NoetherianApprox C C₀)
    {I : DirectedPoset} {D₀ : DirectedDiagram C₀.cat I} {A : C₀.cat.Obj}
    (c₀ : Cocone D₀ A) : Cocone (pullDiag h D₀) (h.pullObj A) where
  inj := fun i => h.pullMap (c₀.inj i)
  comm := fun hij => by
    show C.cat.comp (h.pullMap (c₀.inj _)) (h.pullMap (D₀.map hij)) = h.pullMap (c₀.inj _)
    rw [← h.pull_comp, c₀.comm hij]

private theorem pull_preserves_colim {C C₀ : GrothAbCat} (h : NoetherianApprox C C₀)
    {I : DirectedPoset} (D₀ : DirectedDiagram C₀.cat I) {A : C₀.cat.Obj}
    (c₀ : Cocone D₀ A) (hc₀ : IsColimitCocone D₀ c₀) :
    IsColimitCocone (pullDiag h D₀) (pullCocone h c₀) := by
  intro Z w
  let w₀ : Cocone D₀ (h.pushObj Z) :=
    { inj := fun i => h.adjTo (w.inj i)
      comm := fun hij => by
        rw [← adjTo_nat_left h (D₀.map hij) (w.inj _)]
        exact congrArg h.adjTo (w.comm hij) }
  obtain ⟨⟨φ₀, hφ₀⟩, huniq₀⟩ := hc₀ (h.pushObj Z) w₀
  constructor
  · refine ⟨h.adjFrom φ₀, ?_⟩
    intro i
    show C.cat.comp (h.adjFrom φ₀) (h.pullMap (c₀.inj i)) = w.inj i
    rw [← h.adj_nat_left, hφ₀ i]
    exact h.adj_left_inv (w.inj i)
  · intro φ₁ φ₂ h₁ h₂
    have ha₁ : ∀ i, C₀.cat.comp (h.adjTo φ₁) (c₀.inj i) = w₀.inj i := fun i => by
      rw [← adjTo_nat_left h (c₀.inj i) φ₁]
      exact congrArg h.adjTo (h₁ i)
    have ha₂ : ∀ i, C₀.cat.comp (h.adjTo φ₂) (c₀.inj i) = w₀.inj i := fun i => by
      rw [← adjTo_nat_left h (c₀.inj i) φ₂]
      exact congrArg h.adjTo (h₂ i)
    have haeq : h.adjTo φ₁ = h.adjTo φ₂ := huniq₀ (h.adjTo φ₁) (h.adjTo φ₂) ha₁ ha₂
    calc
      φ₁ = h.adjFrom (h.adjTo φ₁) := (h.adj_left_inv φ₁).symm
      _ = h.adjFrom (h.adjTo φ₂) := congrArg h.adjFrom haeq
      _ = φ₂ := h.adj_left_inv φ₂

private theorem pull_preserves_fp (C C₀ : GrothAbCat) (h : NoetherianApprox C C₀)
    (A : C₀.cat.Obj) (hA : IsFinitelyPresented C₀ A) :
    IsFinitelyPresented C (h.pullObj A) := by
  intro I D Y c hc
  let pushD : DirectedDiagram C₀.cat I :=
    { obj := fun i => h.pushObj (D.obj i)
      map := fun hij => h.pushMap (D.map hij)
      map_id := fun i => by rw [D.map_id, h.push_id]
      map_comp := fun hij hjk => by rw [← h.push_comp, D.map_comp] }
  let pushC : Cocone pushD (h.pushObj Y) :=
    { inj := fun i => h.pushMap (c.inj i)
      comm := fun hij => by rw [← h.push_comp, c.comm] }
  have hpushColim : IsColimitCocone pushD pushC := h.push_preserves_colim D c hc
  obtain ⟨hAfac, hAuniq⟩ := hA I pushD (h.pushObj Y) pushC hpushColim
  constructor
  · intro f
    obtain ⟨i, g₀, hg₀⟩ := hAfac (h.adjTo f)
    refine ⟨i, h.adjFrom g₀, ?_⟩
    rw [← h.adj_nat_right, hg₀, h.adj_left_inv]
  · intro i g₁ g₂ heq
    have hpeq : C₀.cat.comp (pushC.inj i) (h.adjTo g₁) =
        C₀.cat.comp (pushC.inj i) (h.adjTo g₂) := by
      show C₀.cat.comp (h.pushMap (c.inj i)) (h.adjTo g₁) =
           C₀.cat.comp (h.pushMap (c.inj i)) (h.adjTo g₂)
      rw [← adjTo_nat_right, ← adjTo_nat_right, heq]
    obtain ⟨j, hij, hjeq⟩ := hAuniq i (h.adjTo g₁) (h.adjTo g₂) hpeq
    refine ⟨j, hij, ?_⟩
    have h1 : h.adjFrom (C₀.cat.comp (h.pushMap (D.map hij)) (h.adjTo g₁)) =
        h.adjFrom (C₀.cat.comp (h.pushMap (D.map hij)) (h.adjTo g₂)) :=
      congrArg h.adjFrom hjeq
    rw [h.adj_nat_right, h.adj_nat_right, h.adj_left_inv, h.adj_left_inv] at h1
    exact h1

/-- An element of the finite relation set attached to stage `i` in Rydh's presentation. -/
private structure RelItem (I₀ : DirectedPoset) (J : I₀.Idx → DirectedPoset) (i : I₀.Idx) : Type 0 where
  src : I₀.Idx
  le : I₀.le src i
  idx : (J src).Idx

private def pushRelItem {I₀ : DirectedPoset} {J : I₀.Idx → DirectedPoset}
    {i j : I₀.Idx} (hij : I₀.le i j) (t : RelItem I₀ J i) : RelItem I₀ J j :=
  ⟨t.src, I₀.le_trans t.le hij, t.idx⟩

private theorem pushRelItem_refl {I₀ : DirectedPoset} {J : I₀.Idx → DirectedPoset}
    {i : I₀.Idx} (t : RelItem I₀ J i) :
    pushRelItem (I₀.le_refl i) t = t := by
  cases t
  rfl

private theorem pushRelItem_trans {I₀ : DirectedPoset} {J : I₀.Idx → DirectedPoset}
    {i j k : I₀.Idx} (hij : I₀.le i j) (hjk : I₀.le j k) (t : RelItem I₀ J i) :
    pushRelItem hjk (pushRelItem hij t) = pushRelItem (I₀.le_trans hij hjk) t := by
  cases t
  rfl

private def relPoset (I₀ : DirectedPoset) (J : I₀.Idx → DirectedPoset) : DirectedPoset where
  Idx := Σ i : I₀.Idx, List (RelItem I₀ J i)
  le := fun e₁ e₂ =>
    I₀.le e₁.1 e₂.1 ∧ ∀ (hij : I₀.le e₁.1 e₂.1) (t : RelItem I₀ J e₁.1),
      t ∈ e₁.2 → pushRelItem hij t ∈ e₂.2
  base := ⟨I₀.base, []⟩
  le_refl := fun e => ⟨I₀.le_refl e.1, fun _ t ht => by rw [pushRelItem_refl]; exact ht⟩
  le_trans := fun h₁₂ h₂₃ =>
    ⟨I₀.le_trans h₁₂.1 h₂₃.1, fun _ t ht => by
      have h1 := h₁₂.2 h₁₂.1 t ht
      have h2 := h₂₃.2 h₂₃.1 (pushRelItem h₁₂.1 t) h1
      rw [pushRelItem_trans] at h2
      exact h2⟩
  upper := fun e₁ e₂ =>
    ⟨I₀.upper e₁.1 e₂.1,
      e₁.2.map (pushRelItem (I₀.le_upper_left e₁.1 e₂.1)) ++
      e₂.2.map (pushRelItem (I₀.le_upper_right e₁.1 e₂.1))⟩
  le_upper_left := fun e₁ e₂ =>
    ⟨I₀.le_upper_left e₁.1 e₂.1, fun _ t ht =>
      List.mem_append_left _ (List.mem_map_of_mem ht)⟩
  le_upper_right := fun e₁ e₂ =>
    ⟨I₀.le_upper_right e₁.1 e₂.1, fun _ t ht =>
      List.mem_append_right _ (List.mem_map_of_mem ht)⟩

private def finSumObj (C : AbCat) {I₀ : DirectedPoset} {J : I₀.Idx → DirectedPoset}
    (Q : ∀ i, (J i).Idx → C.Obj) {i : I₀.Idx} : List (RelItem I₀ J i) → C.Obj
  | [] => C.zeroObj
  | t :: ts => C.biprod (Q t.src t.idx) (finSumObj C Q ts)

private def finSumMap (C : AbCat) {I₀ : DirectedPoset} {J : I₀.Idx → DirectedPoset}
    (P : I₀.Idx → C.Obj) (Pmap : ∀ {i j}, I₀.le i j → C.Hom (P i) (P j))
    (Q : ∀ i, (J i).Idx → C.Obj) (r : ∀ i (α : (J i).Idx), C.Hom (Q i α) (P i))
    {i : I₀.Idx} : (L : List (RelItem I₀ J i)) → C.Hom (finSumObj C Q L) (P i)
  | [] => C.zeroMor C.zeroObj (P i)
  | t :: ts =>
    C.addMor
      (C.comp (C.comp (Pmap t.le) (r t.src t.idx)) (C.fst (Q t.src t.idx) (finSumObj C Q ts)))
      (C.comp (finSumMap C P Pmap Q r ts) (C.snd (Q t.src t.idx) (finSumObj C Q ts)))

private theorem finSumObj_fp (C : GrothAbCat) {I₀ : DirectedPoset} {J : I₀.Idx → DirectedPoset}
    (Q : ∀ i, (J i).Idx → C.cat.Obj) (hQ : ∀ i α, IsFinitelyPresented C (Q i α))
    {i : I₀.Idx} (L : List (RelItem I₀ J i)) :
    IsFinitelyPresented C (finSumObj C.cat Q L) := by
  induction L with
  | nil => exact fp_zero C
  | cons t ts ih => exact fp_biprod C (Q t.src t.idx) (finSumObj C.cat Q ts) (hQ t.src t.idx) ih

private theorem comp_finSumMap_eq_zero (C : AbCat) {I₀ : DirectedPoset}
    {J : I₀.Idx → DirectedPoset}
    (P : I₀.Idx → C.Obj) (Pmap : ∀ {i j}, I₀.le i j → C.Hom (P i) (P j))
    (Q : ∀ i, (J i).Idx → C.Obj) (r : ∀ i (α : (J i).Idx), C.Hom (Q i α) (P i))
    {i : I₀.Idx} {Z : C.Obj} (g : C.Hom (P i) Z) (L : List (RelItem I₀ J i))
    (hL : ∀ t, t ∈ L → C.comp g (C.comp (Pmap t.le) (r t.src t.idx)) = C.zeroMor (Q t.src t.idx) Z) :
    C.comp g (finSumMap C P Pmap Q r L) = C.zeroMor (finSumObj C Q L) Z := by
  induction L with
  | nil =>
    exact C.comp_zero g
  | cons t ts ih =>
    have ht : C.comp g (C.comp (Pmap t.le) (r t.src t.idx)) = C.zeroMor (Q t.src t.idx) Z :=
      hL t List.mem_cons_self
    have hts : C.comp g (finSumMap C P Pmap Q r ts) = C.zeroMor (finSumObj C Q ts) Z :=
      ih (fun s hs => hL s (List.mem_cons_of_mem t hs))
    dsimp only [finSumMap, finSumObj]
    rw [C.comp_add, ← C.comp_assoc, ht, C.zero_comp, ← C.comp_assoc, hts, C.zero_comp, C.zero_add]

private theorem comp_item_eq_zero_of_finSumMap (C : AbCat) {I₀ : DirectedPoset}
    {J : I₀.Idx → DirectedPoset}
    (P : I₀.Idx → C.Obj) (Pmap : ∀ {i j}, I₀.le i j → C.Hom (P i) (P j))
    (Q : ∀ i, (J i).Idx → C.Obj) (r : ∀ i (α : (J i).Idx), C.Hom (Q i α) (P i))
    {i : I₀.Idx} {Z : C.Obj} (g : C.Hom (P i) Z) (L : List (RelItem I₀ J i))
    (h0 : C.comp g (finSumMap C P Pmap Q r L) = C.zeroMor (finSumObj C Q L) Z) :
    ∀ t, t ∈ L → C.comp g (C.comp (Pmap t.le) (r t.src t.idx)) = C.zeroMor (Q t.src t.idx) Z := by
  induction L with
  | nil =>
    intro t ht
    cases ht
  | cons s ts ih =>
    intro t ht
    cases ht with
    | head =>
      have h1 := congrArg (fun m => C.comp m (C.inl (Q s.src s.idx) (finSumObj C Q ts))) h0
      dsimp only [finSumMap, finSumObj] at h1
      rw [C.zero_comp] at h1
      rw [C.comp_assoc, C.add_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc,
          C.fst_inl, C.snd_inl, C.comp_id, C.comp_zero, add_zero_right] at h1
      exact h1
    | tail _ hmem =>
      have h1 := congrArg (fun m => C.comp m (C.inr (Q s.src s.idx) (finSumObj C Q ts))) h0
      dsimp only [finSumMap, finSumObj] at h1
      rw [C.zero_comp] at h1
      rw [C.comp_assoc, C.add_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc,
          C.fst_inr, C.snd_inr, C.comp_zero, C.comp_zero, C.comp_id, C.zero_add] at h1
      exact ih h1 t hmem

private theorem lfp_descent (C C₀ : GrothAbCat) (h : NoetherianApprox C C₀)
    (hLFP₀ : IsLocallyFinitelyPresentable C₀) :
    IsLocallyFinitelyPresentable C := by
  intro X
  obtain ⟨I₀, D₀, c₀, hD₀_fp, hc₀⟩ := hLFP₀ (h.pushObj X)
  let P : I₀.Idx → C.cat.Obj := fun i => h.pullObj (D₀.obj i)
  let Pmap : ∀ {i j}, I₀.le i j → C.cat.Hom (P i) (P j) := fun hij => h.pullMap (D₀.map hij)
  let p : ∀ i, C.cat.Hom (P i) (h.pullObj (h.pushObj X)) := fun i => h.pullMap (c₀.inj i)
  let ε : C.cat.Hom (h.pullObj (h.pushObj X)) X := h.adjFrom (C₀.cat.id (h.pushObj X))
  let u : ∀ i, C.cat.Hom (P i) X := fun i => C.cat.comp ε (p i)
  have hp_colim : IsColimitCocone (pullDiag h D₀) (pullCocone h c₀) :=
    pull_preserves_colim h D₀ c₀ hc₀
  have hP_fp : ∀ i, IsFinitelyPresented C (P i) := fun i =>
    pull_preserves_fp C C₀ h (D₀.obj i) (hD₀_fp i)
  -- For each stage i, choose a presentation of h_*(ker u_i) in C₀
  let K : I₀.Idx → C.cat.Obj := fun i => C.cat.kerObj (u i)
  let kInc : ∀ i, C.cat.Hom (K i) (P i) := fun i => C.cat.kerInc (u i)
  let J : I₀.Idx → DirectedPoset := fun i => Classical.choose (hLFP₀ (h.pushObj (K i)))
  let E : ∀ i, DirectedDiagram C₀.cat (J i) := fun i =>
    Classical.choose (Classical.choose_spec (hLFP₀ (h.pushObj (K i))))
  let d : ∀ i, Cocone (E i) (h.pushObj (K i)) := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hLFP₀ (h.pushObj (K i)))))
  have hEd : ∀ i, (∀ α, IsFinitelyPresented C₀ ((E i).obj α)) ∧ IsColimitCocone (E i) (d i) :=
    fun i =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hLFP₀ (h.pushObj (K i)))))
  let Q : ∀ i, (J i).Idx → C.cat.Obj := fun i α => h.pullObj ((E i).obj α)
  have hQ_fp : ∀ i α, IsFinitelyPresented C (Q i α) := fun i α =>
    pull_preserves_fp C C₀ h ((E i).obj α) ((hEd i).1 α)
  let εK : ∀ i, C.cat.Hom (h.pullObj (h.pushObj (K i))) (K i) :=
    fun i => h.adjFrom (C₀.cat.id (h.pushObj (K i)))
  let r : ∀ i (α : (J i).Idx), C.cat.Hom (Q i α) (P i) :=
    fun i α => C.cat.comp (kInc i) (C.cat.comp (εK i) (h.pullMap ((d i).inj α)))
  have hu_r : ∀ i α, C.cat.comp (u i) (r i α) = C.cat.zeroMor (Q i α) X := fun i α => by
    show C.cat.comp (u i) (C.cat.comp (kInc i) _) = _
    rw [← C.cat.comp_assoc, C.cat.ker_comp, C.cat.zero_comp]
  have hker_of_r : ∀ (i : I₀.Idx) (Z : C.cat.Obj) (w : C.cat.Hom (P i) Z),
      (∀ α, C.cat.comp w (r i α) = C.cat.zeroMor (Q i α) Z) →
      C.cat.comp w (kInc i) = C.cat.zeroMor (K i) Z := by
    intro i Z w hw
    have hcol : IsColimitCocone (pullDiag h (E i)) (pullCocone h (d i)) :=
      pull_preserves_colim h (E i) (d i) (hEd i).2
    let zCoc : Cocone (pullDiag h (E i)) Z :=
      { inj := fun α => C.cat.zeroMor (Q i α) Z
        comm := fun hij => C.cat.zero_comp _ }
    have huniq := (hcol Z zCoc).2
    have h1 : ∀ α, C.cat.comp (C.cat.comp (C.cat.comp w (kInc i)) (εK i))
        ((pullCocone h (d i)).inj α) = zCoc.inj α := fun α => by
      show C.cat.comp (C.cat.comp (C.cat.comp w (kInc i)) (εK i)) (h.pullMap ((d i).inj α)) = _
      rw [C.cat.comp_assoc, C.cat.comp_assoc]
      exact hw α
    have h2 : ∀ α, C.cat.comp (C.cat.zeroMor (h.pullObj (h.pushObj (K i))) Z)
        ((pullCocone h (d i)).inj α) = zCoc.inj α := fun α => C.cat.zero_comp _
    have heq : C.cat.comp (C.cat.comp w (kInc i)) (εK i) =
        C.cat.zeroMor (h.pullObj (h.pushObj (K i))) Z :=
      huniq _ _ h1 h2
    apply h.counit_epi (K i)
    rw [heq, C.cat.zero_comp]
  -- Build the directed poset and diagram of finitely presented cokernels
  let I : DirectedPoset := relPoset I₀ J
  let relMap : ∀ e : I.Idx, C.cat.Hom (finSumObj C.cat Q e.2) (P e.1) :=
    fun e => finSumMap C.cat P Pmap Q r e.2
  have hmap_zero : ∀ {e₁ e₂ : I.Idx} (hle : I.le e₁ e₂),
      C.cat.comp (C.cat.comp (C.cat.cokerProj (relMap e₂)) (Pmap hle.1)) (relMap e₁) =
        C.cat.zeroMor (finSumObj C.cat Q e₁.2) (C.cat.cokerObj (relMap e₂)) := by
    intro e₁ e₂ hle
    apply comp_finSumMap_eq_zero C.cat P Pmap Q r
    intro t ht
    have hmem : pushRelItem hle.1 t ∈ e₂.2 := hle.2 hle.1 t ht
    have hitem := comp_item_eq_zero_of_finSumMap C.cat P Pmap Q r
      (C.cat.cokerProj (relMap e₂)) e₂.2 (C.cat.coker_comp (relMap e₂))
      (pushRelItem hle.1 t) hmem
    rw [C.cat.comp_assoc, ← C.cat.comp_assoc (Pmap hle.1) (Pmap t.le)]
    have hcomp : C.cat.comp (Pmap hle.1) (Pmap t.le) = Pmap (I₀.le_trans t.le hle.1) := by
      show C.cat.comp (h.pullMap (D₀.map hle.1)) (h.pullMap (D₀.map t.le)) =
        h.pullMap (D₀.map (I₀.le_trans t.le hle.1))
      rw [← h.pull_comp, D₀.map_comp]
    rw [hcomp]
    exact hitem
  let D : DirectedDiagram C.cat I :=
    { obj := fun e => C.cat.cokerObj (relMap e)
      map := fun hle =>
        C.cat.cokerDesc (relMap _) (C.cat.comp (C.cat.cokerProj (relMap _)) (Pmap hle.1))
          (hmap_zero hle)
      map_id := fun e => by
        apply C.cat.cokerProj_epi (relMap e)
        rw [C.cat.cokerDesc_proj, C.cat.id_comp]
        have hid : Pmap (I₀.le_refl e.1) = C.cat.id (P e.1) := by
          show h.pullMap (D₀.map (I₀.le_refl e.1)) = C.cat.id (h.pullObj (D₀.obj e.1))
          rw [D₀.map_id, h.pull_id]
        rw [hid, C.cat.comp_id]
      map_comp := fun h₁₂ h₂₃ => by
        apply C.cat.cokerProj_epi (relMap _)
        rw [C.cat.comp_assoc, C.cat.cokerDesc_proj, ← C.cat.comp_assoc,
            C.cat.cokerDesc_proj, C.cat.cokerDesc_proj, C.cat.comp_assoc]
        have hcomp : C.cat.comp (Pmap h₂₃.1) (Pmap h₁₂.1) = Pmap (I₀.le_trans h₁₂.1 h₂₃.1) := by
          show C.cat.comp (h.pullMap (D₀.map h₂₃.1)) (h.pullMap (D₀.map h₁₂.1)) =
            h.pullMap (D₀.map (I₀.le_trans h₁₂.1 h₂₃.1))
          rw [← h.pull_comp, D₀.map_comp]
        rw [hcomp] }
  have hu_zero : ∀ e : I.Idx,
      C.cat.comp (u e.1) (relMap e) = C.cat.zeroMor (finSumObj C.cat Q e.2) X := by
    intro e
    apply comp_finSumMap_eq_zero C.cat P Pmap Q r
    intro t _ht
    rw [← C.cat.comp_assoc]
    have hup : C.cat.comp (u e.1) (Pmap t.le) = u t.src := by
      show C.cat.comp (C.cat.comp ε (h.pullMap (c₀.inj e.1))) (h.pullMap (D₀.map t.le)) =
        C.cat.comp ε (h.pullMap (c₀.inj t.src))
      rw [C.cat.comp_assoc, ← h.pull_comp, c₀.comm t.le]
    rw [hup]
    exact hu_r t.src t.idx
  let v : Cocone D X :=
    { inj := fun e => C.cat.cokerDesc (relMap e) (u e.1) (hu_zero e)
      comm := fun {e₁ e₂} hle => by
        apply C.cat.cokerProj_epi (relMap e₁)
        rw [C.cat.comp_assoc, C.cat.cokerDesc_proj, ← C.cat.comp_assoc,
            C.cat.cokerDesc_proj, C.cat.cokerDesc_proj]
        show C.cat.comp (C.cat.comp ε (h.pullMap (c₀.inj e₂.1))) (h.pullMap (D₀.map hle.1)) =
          C.cat.comp ε (h.pullMap (c₀.inj e₁.1))
        rw [C.cat.comp_assoc, ← h.pull_comp, c₀.comm hle.1] }
  refine ⟨I, D, v, ?_, ?_⟩
  · intro e
    exact fp_coker C (relMap e) (finSumObj_fp C Q hQ_fp e.2) (hP_fp e.1)
  · intro Z w
    let e0 : I₀.Idx → I.Idx := fun i => ⟨i, []⟩
    have he0_le : ∀ {i j : I₀.Idx} (hij : I₀.le i j), I.le (e0 i) (e0 j) :=
      fun hij => ⟨hij, fun _ _ hmem => nomatch hmem⟩
    have he0_to : ∀ (e : I.Idx), I.le (e0 e.1) e :=
      fun e => ⟨I₀.le_refl e.1, fun _ _ hmem => nomatch hmem⟩
    let wP : Cocone (pullDiag h D₀) Z :=
      { inj := fun i => C.cat.comp (w.inj (e0 i)) (C.cat.cokerProj (relMap (e0 i)))
        comm := fun {i j} hij => by
          change C.cat.comp (C.cat.comp (w.inj (e0 j)) (C.cat.cokerProj (relMap (e0 j)))) (Pmap hij) = _
          rw [C.cat.comp_assoc]
          have h1 := w.comm (he0_le hij)
          have h2 := congrArg (fun m => C.cat.comp m (C.cat.cokerProj (relMap (e0 i)))) h1
          rw [C.cat.comp_assoc, C.cat.cokerDesc_proj] at h2
          exact h2 }
    obtain ⟨⟨ψ, hψ⟩, hψ_uniq⟩ := hp_colim Z wP
    have hψ_r : ∀ i α, C.cat.comp (C.cat.comp ψ (p i)) (r i α) = C.cat.zeroMor (Q i α) Z := by
      intro i α
      change C.cat.comp (C.cat.comp ψ ((pullCocone h c₀).inj i)) (r i α) = _
      rw [hψ i]
      let t : RelItem I₀ J i := ⟨i, I₀.le_refl i, α⟩
      let e1 : I.Idx := ⟨i, [t]⟩
      have hle01 : I.le (e0 i) e1 := he0_to e1
      have hcomm := congrArg (fun m => C.cat.comp m (C.cat.cokerProj (relMap (e0 i))))
        (w.comm hle01)
      rw [C.cat.comp_assoc, C.cat.cokerDesc_proj] at hcomm
      have hid : Pmap (I₀.le_refl i) = C.cat.id (P i) := by
        show h.pullMap (D₀.map (I₀.le_refl i)) = C.cat.id (h.pullObj (D₀.obj i))
        rw [D₀.map_id, h.pull_id]
      rw [hid, C.cat.comp_id] at hcomm
      change C.cat.comp (C.cat.comp (w.inj (e0 i)) (C.cat.cokerProj (relMap (e0 i)))) (r i α) = _
      rw [← hcomm]
      have hzero1 : C.cat.comp (C.cat.comp (w.inj e1) (C.cat.cokerProj (relMap e1))) (relMap e1) =
          C.cat.zeroMor (finSumObj C.cat Q e1.2) Z := by
        rw [C.cat.comp_assoc, C.cat.coker_comp, C.cat.comp_zero]
      have hitem := comp_item_eq_zero_of_finSumMap C.cat P Pmap Q r
        (C.cat.comp (w.inj e1) (C.cat.cokerProj (relMap e1))) e1.2 hzero1 t List.mem_cons_self
      rw [hid, C.cat.id_comp] at hitem
      exact hitem
    have hψ_ker_i : ∀ i,
        C.cat.comp (C.cat.comp ψ ((pullCocone h c₀).inj i))
          (C.cat.kerInc (C.cat.comp ε ((pullCocone h c₀).inj i))) =
          C.cat.zeroMor (C.cat.kerObj (C.cat.comp ε ((pullCocone h c₀).inj i))) Z :=
      fun i => hker_of_r i Z (C.cat.comp ψ (p i)) (hψ_r i)
    have hψ_ker : C.cat.comp ψ (C.cat.kerInc ε) = C.cat.zeroMor (C.cat.kerObj ε) Z :=
      C.ab5_ker_jointly_epi (pullDiag h D₀) (pullCocone h c₀) hp_colim ε ψ hψ_ker_i
    obtain ⟨φ, hφε⟩ := C.cat.epi_desc_of_ker ε (h.counit_epi X) ψ hψ_ker
    constructor
    · refine ⟨φ, ?_⟩
      intro e
      apply C.cat.cokerProj_epi (relMap e)
      rw [C.cat.comp_assoc, C.cat.cokerDesc_proj]
      have hlhs : C.cat.comp φ (u e.1) = wP.inj e.1 := by
        show C.cat.comp φ (C.cat.comp ε ((pullCocone h c₀).inj e.1)) = wP.inj e.1
        rw [← C.cat.comp_assoc, hφε, hψ e.1]
      rw [hlhs]
      have hcomm := congrArg (fun m => C.cat.comp m (C.cat.cokerProj (relMap (e0 e.1))))
        (w.comm (he0_to e))
      rw [C.cat.comp_assoc, C.cat.cokerDesc_proj] at hcomm
      have hid : Pmap (I₀.le_refl e.1) = C.cat.id (P e.1) := by
        show h.pullMap (D₀.map (I₀.le_refl e.1)) = C.cat.id (h.pullObj (D₀.obj e.1))
        rw [D₀.map_id, h.pull_id]
      rw [hid, C.cat.comp_id] at hcomm
      exact hcomm.symm
    · intro φ₁ φ₂ h₁ h₂
      have h1P : ∀ i, C.cat.comp (C.cat.comp φ₁ ε) ((pullCocone h c₀).inj i) = wP.inj i := by
        intro i
        show C.cat.comp (C.cat.comp φ₁ ε) (p i) = _
        rw [C.cat.comp_assoc]
        have heq := congrArg (fun m => C.cat.comp m (C.cat.cokerProj (relMap (e0 i)))) (h₁ (e0 i))
        rw [C.cat.comp_assoc, C.cat.cokerDesc_proj] at heq
        exact heq
      have h2P : ∀ i, C.cat.comp (C.cat.comp φ₂ ε) ((pullCocone h c₀).inj i) = wP.inj i := by
        intro i
        show C.cat.comp (C.cat.comp φ₂ ε) (p i) = _
        rw [C.cat.comp_assoc]
        have heq := congrArg (fun m => C.cat.comp m (C.cat.cokerProj (relMap (e0 i)))) (h₂ (e0 i))
        rw [C.cat.comp_assoc, C.cat.cokerDesc_proj] at heq
        exact heq
      have hεeq : C.cat.comp φ₁ ε = C.cat.comp φ₂ ε := hψ_uniq _ _ h1P h2P
      exact h.counit_epi X φ₁ φ₂ hεeq

private theorem fg_quotient_of_fp (C C₀ : GrothAbCat) (h : NoetherianApprox C C₀)
    (hLFP₀ : IsLocallyFinitelyPresentable C₀) (X : C.cat.Obj) (hFG : IsFinitelyGenerated C X) :
    ∃ (P : C.cat.Obj) (e : C.cat.Hom P X), IsFinitelyPresented C P ∧ IsEpi C.cat e := by
  obtain ⟨I, D, c, hfp, hcol⟩ := lfp_descent C C₀ h hLFP₀ X
  obtain ⟨i, hepi⟩ := hFG I D c hcol
  exact ⟨D.obj i, c.inj i, hfp i, hepi⟩

/-! ## Section 3: Concrete Non-Vacuous Non-Noetherian Instantiation (`R = F_2^N` over `F_2`) -/

private structure BoolRing : Type 1 where
  R : Type 0
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

private def f2Ring : BoolRing where
  R := Bool
  zero := false
  one := true
  add := xor
  mul := and
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_self := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_add := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

private def boolSeqRing : BoolRing where
  R := Nat → Bool
  zero := fun _ => false
  one := fun _ => true
  add := fun f g n => xor (f n) (g n)
  mul := fun f g n => and (f n) (g n)
  add_comm := fun f g => funext fun n => f2Ring.add_comm (f n) (g n)
  add_assoc := fun f g h => funext fun n => f2Ring.add_assoc (f n) (g n) (h n)
  zero_add := fun f => funext fun n => f2Ring.zero_add (f n)
  add_self := fun f => funext fun n => f2Ring.add_self (f n)
  mul_comm := fun f g => funext fun n => f2Ring.mul_comm (f n) (g n)
  mul_assoc := fun f g h => funext fun n => f2Ring.mul_assoc (f n) (g n) (h n)
  one_mul := fun f => funext fun n => f2Ring.one_mul (f n)
  zero_mul := fun f => funext fun n => f2Ring.zero_mul (f n)
  mul_add := fun f g h => funext fun n => f2Ring.mul_add (f n) (g n) (h n)

private def boolSeqNonNoetherianRing : NonNoetherianRing where
  carrier := boolSeqRing.R
  zero := boolSeqRing.zero
  one := boolSeqRing.one
  add := boolSeqRing.add
  mul := boolSeqRing.mul
  ideal := fun n f => ∀ k, n ≤ k → f k = false
  ideal_zero := fun _ _ _ => rfl
  ideal_add := fun n a b ha hb k hk => by
    show xor (a k) (b k) = false
    rw [ha k hk, hb k hk]
    rfl
  ideal_mul := fun n r a ha k hk => by
    show and (r k) (a k) = false
    rw [ha k hk]
    cases r k <;> rfl
  ideal_mono := fun n a ha k hk => ha k (Nat.le_of_succ_le hk)
  ideal_strict := fun n => by
    refine ⟨fun k => decide (k = n), ?_, ?_⟩
    · intro k hk
      have hne : k ≠ n := Nat.ne_of_gt hk
      simp [hne]
    · intro h
      have h0 := h n (Nat.le_refl n)
      simp at h0

private structure BMod (R : BoolRing) : Type 1 where
  carrier : Type 0
  zero : carrier
  add : carrier → carrier → carrier
  smul : R.R → carrier → carrier
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_self : ∀ x, add x x = zero
  smul_zero : ∀ r, smul r zero = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  one_smul : ∀ x, smul R.one x = x
  zero_smul : ∀ x, smul R.zero x = zero
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)

private theorem bmod_add_zero {R : BoolRing} (M : BMod R) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem bmod_eq_of_add_zero {R : BoolRing} (M : BMod R) {x y : M.carrier}
    (h : M.add x y = M.zero) : x = y := by
  calc
    x = M.add x M.zero := (bmod_add_zero M x).symm
    _ = M.add x (M.add y y) := by rw [M.add_self]
    _ = M.add (M.add x y) y := (M.add_assoc x y y).symm
    _ = M.add M.zero y := by rw [h]
    _ = y := M.zero_add y

private theorem bmod_add_four {R : BoolRing} (M : BMod R) (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private structure BHom {R : BoolRing} (M N : BMod R) : Type 0 where
  toFun : M.carrier → N.carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

private theorem bhom_ext {R : BoolRing} {M N : BMod R} {f g : BHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private def bhomId {R : BoolRing} (M : BMod R) : BHom M M where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def bhomComp {R : BoolRing} {M N P : BMod R} (g : BHom N P) (f : BHom M N) : BHom M P where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

private def bhomZero {R : BoolRing} (M N : BMod R) : BHom M N where
  toFun := fun _ => N.zero
  map_zero := rfl
  map_add := fun _ _ => (N.zero_add N.zero).symm
  map_smul := fun r _ => (N.smul_zero r).symm

private def bhomAdd {R : BoolRing} {M N : BMod R} (f g : BHom M N) : BHom M N where
  toFun := fun x => N.add (f.toFun x) (g.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero, N.zero_add]
  map_add := fun x y => by rw [f.map_add, g.map_add, bmod_add_four]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul, N.smul_add]

private def bmodZeroObj (R : BoolRing) : BMod R where
  carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_comm := fun _ _ => rfl
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_self := fun _ => rfl
  smul_zero := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl
  zero_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl

private def bmodBiprod {R : BoolRing} (M N : BMod R) : BMod R where
  carrier := M.carrier × N.carrier
  zero := (M.zero, N.zero)
  add := fun p q => (M.add p.1 q.1, N.add p.2 q.2)
  smul := fun r p => (M.smul r p.1, N.smul r p.2)
  add_comm := fun p q => Prod.ext (M.add_comm p.1 q.1) (N.add_comm p.2 q.2)
  add_assoc := fun p q s => Prod.ext (M.add_assoc p.1 q.1 s.1) (N.add_assoc p.2 q.2 s.2)
  zero_add := fun p => Prod.ext (M.zero_add p.1) (N.zero_add p.2)
  add_self := fun p => Prod.ext (M.add_self p.1) (N.add_self p.2)
  smul_zero := fun r => Prod.ext (M.smul_zero r) (N.smul_zero r)
  smul_add := fun r p q => Prod.ext (M.smul_add r p.1 q.1) (N.smul_add r p.2 q.2)
  add_smul := fun r s p => Prod.ext (M.add_smul r s p.1) (N.add_smul r s p.2)
  one_smul := fun p => Prod.ext (M.one_smul p.1) (N.one_smul p.2)
  zero_smul := fun p => Prod.ext (M.zero_smul p.1) (N.zero_smul p.2)
  mul_smul := fun r s p => Prod.ext (M.mul_smul r s p.1) (N.mul_smul r s p.2)

private def bmodKer {R : BoolRing} {M N : BMod R} (f : BHom M N) : BMod R where
  carrier := { x : M.carrier // f.toFun x = N.zero }
  zero := ⟨M.zero, f.map_zero⟩
  add := fun x y => ⟨M.add x.1 y.1, by rw [f.map_add, x.2, y.2, N.zero_add]⟩
  smul := fun r x => ⟨M.smul r x.1, by rw [f.map_smul, x.2, N.smul_zero]⟩
  add_comm := fun x y => Subtype.ext (M.add_comm x.1 y.1)
  add_assoc := fun x y z => Subtype.ext (M.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (M.zero_add x.1)
  add_self := fun x => Subtype.ext (M.add_self x.1)
  smul_zero := fun r => Subtype.ext (M.smul_zero r)
  smul_add := fun r x y => Subtype.ext (M.smul_add r x.1 y.1)
  add_smul := fun r s x => Subtype.ext (M.add_smul r s x.1)
  one_smul := fun x => Subtype.ext (M.one_smul x.1)
  zero_smul := fun x => Subtype.ext (M.zero_smul x.1)
  mul_smul := fun r s x => Subtype.ext (M.mul_smul r s x.1)

private def cokerSetoid {R : BoolRing} {M N : BMod R} (f : BHom M N) : Setoid N.carrier where
  r := fun y₁ y₂ => ∃ x : M.carrier, N.add y₁ y₂ = f.toFun x
  iseqv :=
    { refl := fun y => ⟨M.zero, by rw [N.add_self, f.map_zero]⟩
      symm := fun ⟨x, hx⟩ => ⟨x, by rw [N.add_comm, hx]⟩
      trans := fun {y₁ y₂ y₃} ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ =>
        ⟨M.add x₁ x₂, by
          calc
            N.add y₁ y₃ = N.add (N.add y₁ y₃) N.zero := (bmod_add_zero N _).symm
            _ = N.add (N.add y₁ y₃) (N.add y₂ y₂) := by rw [N.add_self]
            _ = N.add (N.add y₁ y₂) (N.add y₃ y₂) := bmod_add_four N y₁ y₃ y₂ y₂
            _ = N.add (N.add y₁ y₂) (N.add y₂ y₃) := by rw [N.add_comm y₃ y₂]
            _ = N.add (f.toFun x₁) (f.toFun x₂) := by rw [h₁, h₂]
            _ = f.toFun (M.add x₁ x₂) := (f.map_add x₁ x₂).symm⟩ }

private def bmodCoker {R : BoolRing} {M N : BMod R} (f : BHom M N) : BMod R where
  carrier := Quotient (cokerSetoid f)
  zero := Quotient.mk (cokerSetoid f) N.zero
  add := Quotient.lift₂
    (fun y₁ y₂ => Quotient.mk (cokerSetoid f) (N.add y₁ y₂))
    (fun a₁ b₁ a₂ b₂ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ => Quotient.sound
      ⟨M.add x₁ x₂, by rw [f.map_add, ← h₁, ← h₂, bmod_add_four]⟩)
  smul := fun r => Quotient.lift
    (fun y => Quotient.mk (cokerSetoid f) (N.smul r y))
    (fun y₁ y₂ ⟨x, hx⟩ => Quotient.sound
      ⟨M.smul r x, by rw [f.map_smul, ← hx, N.smul_add]⟩)
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.add_comm a b)
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.add_assoc a b c)
  zero_add := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.zero_add a)
  add_self := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.add_self a)
  smul_zero := fun r => congrArg (Quotient.mk (cokerSetoid f)) (N.smul_zero r)
  smul_add := fun r x y => Quotient.inductionOn₂ x y fun a b =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.smul_add r a b)
  add_smul := fun r s x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.add_smul r s a)
  one_smul := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.one_smul a)
  zero_smul := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.zero_smul a)
  mul_smul := fun r s x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.mul_smul r s a)

private def bmodCokerProj {R : BoolRing} {M N : BMod R} (f : BHom M N) :
    BHom N (bmodCoker f) where
  toFun := Quotient.mk (cokerSetoid f)
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def bmodCokerDesc {R : BoolRing} {M N Z : BMod R} (f : BHom M N) (g : BHom N Z)
    (hg : bhomComp g f = bhomZero M Z) : BHom (bmodCoker f) Z where
  toFun := Quotient.lift g.toFun (fun y₁ y₂ ⟨x, hx⟩ => by
    have h0 : Z.add (g.toFun y₁) (g.toFun y₂) = Z.zero := by
      rw [← g.map_add, hx]
      exact congrArg (fun m => m.toFun x) hg
    exact bmod_eq_of_add_zero Z h0)
  map_zero := g.map_zero
  map_add := fun x y => Quotient.inductionOn₂ x y fun a b => g.map_add a b
  map_smul := fun r x => Quotient.inductionOn x fun a => g.map_smul r a

private def modAbCat (R : BoolRing) : AbCat where
  Obj := BMod R
  Hom := BHom
  id := bhomId
  comp := bhomComp
  id_comp := fun _ => bhom_ext fun _ => rfl
  comp_id := fun _ => bhom_ext fun _ => rfl
  comp_assoc := fun _ _ _ => bhom_ext fun _ => rfl
  zeroMor := bhomZero
  addMor := bhomAdd
  negMor := fun f => f
  zero_add := fun _ => bhom_ext fun x => BMod.zero_add _ _
  add_comm := fun _ _ => bhom_ext fun x => BMod.add_comm _ _ _
  add_assoc := fun _ _ _ => bhom_ext fun x => BMod.add_assoc _ _ _ _
  add_neg := fun _ => bhom_ext fun x => BMod.add_self _ _
  comp_zero := fun f => bhom_ext fun _ => f.map_zero
  zero_comp := fun _ => bhom_ext fun _ => rfl
  comp_add := fun h f g => bhom_ext fun x => h.map_add (f.toFun x) (g.toFun x)
  add_comp := fun _ _ _ => bhom_ext fun _ => rfl
  zeroObj := bmodZeroObj R
  zero_unique_from := fun f => bhom_ext fun x => by
    cases x
    exact f.map_zero
  zero_unique_to := fun _ => bhom_ext fun _ => rfl
  biprod := bmodBiprod
  inl := fun M N =>
    { toFun := fun x => (x, N.zero)
      map_zero := rfl
      map_add := fun _ _ => Prod.ext rfl (N.zero_add N.zero).symm
      map_smul := fun r _ => Prod.ext rfl (N.smul_zero r).symm }
  inr := fun M N =>
    { toFun := fun y => (M.zero, y)
      map_zero := rfl
      map_add := fun _ _ => Prod.ext (M.zero_add M.zero).symm rfl
      map_smul := fun r _ => Prod.ext (M.smul_zero r).symm rfl }
  fst := fun _ _ =>
    { toFun := Prod.fst
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  snd := fun _ _ =>
    { toFun := Prod.snd
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  fst_inl := fun _ _ => bhom_ext fun _ => rfl
  fst_inr := fun _ _ => bhom_ext fun _ => rfl
  snd_inl := fun _ _ => bhom_ext fun _ => rfl
  snd_inr := fun _ _ => bhom_ext fun _ => rfl
  biprod_id := fun M N => bhom_ext fun p =>
    Prod.ext (bmod_add_zero M p.1) (N.zero_add p.2)
  kerObj := bmodKer
  kerInc := fun f =>
    { toFun := Subtype.val
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  ker_comp := fun _ => bhom_ext fun x => x.2
  kerLift := fun f g h =>
    { toFun := fun w => ⟨g.toFun w, congrArg (fun m => m.toFun w) h⟩
      map_zero := Subtype.ext g.map_zero
      map_add := fun x y => Subtype.ext (g.map_add x y)
      map_smul := fun r x => Subtype.ext (g.map_smul r x) }
  kerInc_lift := fun _ _ _ => bhom_ext fun _ => rfl
  kerInc_mono := fun _ _ _ h => bhom_ext fun x => Subtype.ext (congrArg (fun m => m.toFun x) h)
  cokerObj := bmodCoker
  cokerProj := bmodCokerProj
  coker_comp := fun f => bhom_ext fun x =>
    Quotient.sound ⟨x, by rw [bmod_add_zero]⟩
  cokerDesc := bmodCokerDesc
  cokerDesc_proj := fun _ _ _ => bhom_ext fun _ => rfl
  cokerProj_epi := fun f a b h => bhom_ext fun q =>
    Quotient.inductionOn q fun y => congrArg (fun m => m.toFun y) h
  epi_desc_of_ker := fun {X Y Z} e hepi g hker => by
    have hproj : bmodCokerProj e = bhomZero Y (bmodCoker e) := by
      apply hepi
      exact bhom_ext fun x => Quotient.sound ⟨x, by rw [bmod_add_zero]⟩
    have hsurj : ∀ y : Y.carrier, ∃ x : X.carrier, e.toFun x = y := by
      intro y
      have hq : Quotient.mk (cokerSetoid e) y = Quotient.mk (cokerSetoid e) Y.zero :=
        congrArg (fun m => m.toFun y) hproj
      obtain ⟨x, hx⟩ := Quotient.exact hq
      rw [bmod_add_zero] at hx
      exact ⟨x, hx.symm⟩
    have hwell : ∀ x₁ x₂ : X.carrier, e.toFun x₁ = e.toFun x₂ → g.toFun x₁ = g.toFun x₂ := by
      intro x₁ x₂ heq
      have h0 : e.toFun (X.add x₁ x₂) = Y.zero := by
        rw [e.map_add, heq, Y.add_self]
      have hg0 : g.toFun (X.add x₁ x₂) = Z.zero :=
        congrArg (fun m => m.toFun ⟨X.add x₁ x₂, h0⟩) hker
      rw [g.map_add] at hg0
      exact bmod_eq_of_add_zero Z hg0
    let liftFun : Y.carrier → Z.carrier := fun y => g.toFun (Classical.choose (hsurj y))
    have hlift_eq : ∀ x : X.carrier, liftFun (e.toFun x) = g.toFun x := fun x =>
      hwell _ x (Classical.choose_spec (hsurj (e.toFun x)))
    refine ⟨{
      toFun := liftFun
      map_zero := by rw [← e.map_zero, hlift_eq, g.map_zero]
      map_add := fun y₁ y₂ => by
        obtain ⟨x₁, rfl⟩ := hsurj y₁
        obtain ⟨x₂, rfl⟩ := hsurj y₂
        rw [← e.map_add, hlift_eq, hlift_eq, hlift_eq, g.map_add]
      map_smul := fun r y => by
        obtain ⟨x, rfl⟩ := hsurj y
        rw [← e.map_smul, hlift_eq, hlift_eq, g.map_smul]
    }, bhom_ext fun x => hlift_eq x⟩

/-! ### Directed Colimits and AB5 in `BMod R` -/

private def colimSetoid {R : BoolRing} {I : DirectedPoset}
    (D : DirectedDiagram (modAbCat R) I) : Setoid (Σ i : I.Idx, (D.obj i).carrier) where
  r := fun a b =>
    ∃ (k : I.Idx) (ha : I.le a.1 k) (hb : I.le b.1 k),
      (D.map ha).toFun a.2 = (D.map hb).toFun b.2
  iseqv :=
    { refl := fun a => ⟨a.1, I.le_refl a.1, I.le_refl a.1, rfl⟩
      symm := fun ⟨k, ha, hb, heq⟩ => ⟨k, hb, ha, heq.symm⟩
      trans := fun {a b c} ⟨k₁, ha, hb₁, h₁⟩ ⟨k₂, hb₂, hc, h₂⟩ => by
        let k := I.upper k₁ k₂
        have hk₁ : I.le k₁ k := I.le_upper_left k₁ k₂
        have hk₂ : I.le k₂ k := I.le_upper_right k₁ k₂
        refine ⟨k, I.le_trans ha hk₁, I.le_trans hc hk₂, ?_⟩
        have hcomp : ∀ {i j l : I.Idx} (hij : I.le i j) (hjl : I.le j l) (x : (D.obj i).carrier),
            (D.map (I.le_trans hij hjl)).toFun x = (D.map hjl).toFun ((D.map hij).toFun x) :=
          fun hij hjl x => (congrArg (fun m => m.toFun x) (D.map_comp hij hjl)).symm
        rw [hcomp ha hk₁, h₁, ← hcomp hb₁ hk₁, hcomp hc hk₂, ← h₂, ← hcomp hb₂ hk₂] }

private def bmodColimObj {R : BoolRing} {I : DirectedPoset}
    (D : DirectedDiagram (modAbCat R) I) : BMod R where
  carrier := Quotient (colimSetoid D)
  zero := Quotient.mk (colimSetoid D) ⟨I.base, (D.obj I.base).zero⟩
  add := Quotient.lift₂
    (fun a b =>
      let k := I.upper a.1 b.1
      Quotient.mk (colimSetoid D)
        ⟨k, (D.obj k).add ((D.map (I.le_upper_left a.1 b.1)).toFun a.2)
                          ((D.map (I.le_upper_right a.1 b.1)).toFun b.2)⟩)
    (fun a₁ b₁ a₂ b₂ ⟨ka, ha₁, ha₂, ha⟩ ⟨kb, hb₁, hb₂, hb⟩ => by
      apply Quotient.sound
      let k₁ := I.upper a₁.1 b₁.1
      let k₂ := I.upper a₂.1 b₂.1
      let m₁ := I.upper k₁ k₂
      let m₂ := I.upper ka kb
      let m := I.upper m₁ m₂
      have hm₁ : I.le k₁ m := I.le_trans (I.le_upper_left k₁ k₂) (I.le_upper_left m₁ m₂)
      have hm₂ : I.le k₂ m := I.le_trans (I.le_upper_right k₁ k₂) (I.le_upper_left m₁ m₂)
      have hma : I.le ka m := I.le_trans (I.le_upper_left ka kb) (I.le_upper_right m₁ m₂)
      have hmb : I.le kb m := I.le_trans (I.le_upper_right ka kb) (I.le_upper_right m₁ m₂)
      refine ⟨m, hm₁, hm₂, ?_⟩
      have hcomp : ∀ {i j l : I.Idx} (hij : I.le i j) (hjl : I.le j l) (x : (D.obj i).carrier),
          (D.map hjl).toFun ((D.map hij).toFun x) = (D.map (I.le_trans hij hjl)).toFun x :=
        fun hij hjl x => congrArg (fun u => u.toFun x) (D.map_comp hij hjl)
      rw [(D.map hm₁).map_add, (D.map hm₂).map_add]
      rw [hcomp _ hm₁, hcomp _ hm₁, hcomp _ hm₂, hcomp _ hm₂]
      have ha' : (D.map (I.le_trans (I.le_upper_left a₁.1 b₁.1) hm₁)).toFun a₁.2 =
          (D.map (I.le_trans (I.le_upper_left a₂.1 b₂.1) hm₂)).toFun a₂.2 := by
        rw [← hcomp ha₁ hma, ha, hcomp ha₂ hma]
      have hb' : (D.map (I.le_trans (I.le_upper_right a₁.1 b₁.1) hm₁)).toFun b₁.2 =
          (D.map (I.le_trans (I.le_upper_right a₂.1 b₂.1) hm₂)).toFun b₂.2 := by
        rw [← hcomp hb₁ hmb, hb, hcomp hb₂ hmb]
      rw [ha', hb'])
  smul := fun r => Quotient.lift
    (fun a => Quotient.mk (colimSetoid D) ⟨a.1, (D.obj a.1).smul r a.2⟩)
    (fun a b ⟨k, ha, hb, heq⟩ => Quotient.sound
      ⟨k, ha, hb, by rw [(D.map ha).map_smul, (D.map hb).map_smul, heq]⟩)
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    let k₁ := I.upper a.1 b.1
    let k₂ := I.upper b.1 a.1
    let m := I.upper k₁ k₂
    have hm₁ := I.le_upper_left k₁ k₂
    have hm₂ := I.le_upper_right k₁ k₂
    refine ⟨m, hm₁, hm₂, ?_⟩
    have hcomp : ∀ {i j l : I.Idx} (hij : I.le i j) (hjl : I.le j l) (x : (D.obj i).carrier),
        (D.map hjl).toFun ((D.map hij).toFun x) = (D.map (I.le_trans hij hjl)).toFun x :=
      fun hij hjl x => congrArg (fun u => u.toFun x) (D.map_comp hij hjl)
    rw [(D.map hm₁).map_add, (D.map hm₂).map_add, hcomp, hcomp, hcomp, hcomp]
    exact (D.obj m).add_comm _ _
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    let k₁ := I.upper (I.upper a.1 b.1) c.1
    let k₂ := I.upper a.1 (I.upper b.1 c.1)
    let m := I.upper k₁ k₂
    have hm₁ := I.le_upper_left k₁ k₂
    have hm₂ := I.le_upper_right k₁ k₂
    refine ⟨m, hm₁, hm₂, ?_⟩
    have hcomp : ∀ {i j l : I.Idx} (hij : I.le i j) (hjl : I.le j l) (x : (D.obj i).carrier),
        (D.map hjl).toFun ((D.map hij).toFun x) = (D.map (I.le_trans hij hjl)).toFun x :=
      fun hij hjl x => congrArg (fun u => u.toFun x) (D.map_comp hij hjl)
    rw [(D.map hm₁).map_add, (D.map (I.le_upper_left (I.upper a.1 b.1) c.1)).map_add,
        (D.map hm₁).map_add]
    rw [(D.map hm₂).map_add, (D.map (I.le_upper_right a.1 (I.upper b.1 c.1))).map_add,
        (D.map hm₂).map_add]
    repeat rw [hcomp]
    exact (D.obj m).add_assoc _ _ _
  zero_add := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    let k := I.upper I.base a.1
    refine ⟨k, I.le_refl k, I.le_upper_right I.base a.1, ?_⟩
    have hid : ∀ (i : I.Idx) (v : (D.obj i).carrier), (D.map (I.le_refl i)).toFun v = v :=
      fun i v => congrArg (fun u => u.toFun v) (D.map_id i)
    dsimp only
    rw [hid, (D.map (I.le_upper_left I.base a.1)).map_zero]
    exact (D.obj k).zero_add _
  add_self := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    let k := I.upper a.1 a.1
    let m := I.upper k I.base
    refine ⟨m, I.le_upper_left k I.base, I.le_upper_right k I.base, ?_⟩
    have hcomp : ∀ {i j l : I.Idx} (hij : I.le i j) (hjl : I.le j l) (x : (D.obj i).carrier),
        (D.map hjl).toFun ((D.map hij).toFun x) = (D.map (I.le_trans hij hjl)).toFun x :=
      fun hij hjl x => congrArg (fun u => u.toFun x) (D.map_comp hij hjl)
    dsimp only
    rw [(D.map (I.le_upper_left k I.base)).map_add, hcomp, (D.obj m).add_self,
        (D.map (I.le_upper_right k I.base)).map_zero]
  smul_zero := fun r => congrArg (Quotient.mk (colimSetoid D))
    (by dsimp only; rw [(D.obj I.base).smul_zero])
  smul_add := fun r x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    let k := I.upper a.1 b.1
    refine ⟨k, I.le_refl k, I.le_refl k, ?_⟩
    rw [(D.obj k).smul_add, (D.map (I.le_upper_left a.1 b.1)).map_smul,
        (D.map (I.le_upper_right a.1 b.1)).map_smul]
  add_smul := fun r s x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    let k := I.upper a.1 a.1
    refine ⟨k, I.le_upper_left a.1 a.1, I.le_refl k, ?_⟩
    have hid : ∀ (i : I.Idx) (v : (D.obj i).carrier), (D.map (I.le_refl i)).toFun v = v :=
      fun i v => congrArg (fun u => u.toFun v) (D.map_id i)
    rw [hid, (D.obj a.1).add_smul, (D.map (I.le_upper_left a.1 a.1)).map_add]
  one_smul := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    refine ⟨a.1, I.le_refl a.1, I.le_refl a.1, ?_⟩
    rw [(D.obj a.1).one_smul]
  zero_smul := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    let m := I.upper a.1 I.base
    refine ⟨m, I.le_upper_left a.1 I.base, I.le_upper_right a.1 I.base, ?_⟩
    rw [(D.obj a.1).zero_smul, (D.map (I.le_upper_left a.1 I.base)).map_zero,
        (D.map (I.le_upper_right a.1 I.base)).map_zero]
  mul_smul := fun r s x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    refine ⟨a.1, I.le_refl a.1, I.le_refl a.1, ?_⟩
    rw [(D.obj a.1).mul_smul]

private def bmodColimCocone {R : BoolRing} {I : DirectedPoset}
    (D : DirectedDiagram (modAbCat R) I) : Cocone D (bmodColimObj D) where
  inj := fun i =>
    { toFun := fun x => Quotient.mk (colimSetoid D) ⟨i, x⟩
      map_zero := Quotient.sound
        ⟨I.upper i I.base, I.le_upper_left i I.base, I.le_upper_right i I.base, by
          rw [(D.map (I.le_upper_left i I.base)).map_zero,
              (D.map (I.le_upper_right i I.base)).map_zero]⟩
      map_add := fun x y => Quotient.sound
        ⟨I.upper i i, I.le_upper_left i i, I.le_refl (I.upper i i), by
          have hid : ∀ (j : I.Idx) (v : (D.obj j).carrier), (D.map (I.le_refl j)).toFun v = v :=
            fun j v => congrArg (fun u => u.toFun v) (D.map_id j)
          rw [hid, (D.map (I.le_upper_left i i)).map_add]⟩
      map_smul := fun _ _ => rfl }
  comm := fun {i j} hij => bhom_ext fun x =>
    Quotient.sound ⟨j, I.le_refl j, hij,
      congrArg (fun u => u.toFun ((D.map hij).toFun x)) (D.map_id j)⟩

private theorem bmodColim_isColimit {R : BoolRing} {I : DirectedPoset}
    (D : DirectedDiagram (modAbCat R) I) :
    IsColimitCocone D (bmodColimCocone D) := by
  intro Z w
  constructor
  · let φ : BHom (bmodColimObj D) Z :=
      { toFun := Quotient.lift (fun a => (w.inj a.1).toFun a.2)
          (fun a b ⟨k, ha, hb, heq⟩ => by
            have h1 : (w.inj k).toFun ((D.map ha).toFun a.2) = (w.inj a.1).toFun a.2 :=
              congrArg (fun u => u.toFun a.2) (w.comm ha)
            have h2 : (w.inj k).toFun ((D.map hb).toFun b.2) = (w.inj b.1).toFun b.2 :=
              congrArg (fun u => u.toFun b.2) (w.comm hb)
            rw [← h1, ← h2, heq])
        map_zero := (w.inj I.base).map_zero
        map_add := fun x y => Quotient.inductionOn₂ x y fun a b => by
          show (w.inj (I.upper a.1 b.1)).toFun _ = _
          rw [(w.inj (I.upper a.1 b.1)).map_add]
          have h1 : (w.inj (I.upper a.1 b.1)).toFun ((D.map (I.le_upper_left a.1 b.1)).toFun a.2) =
              (w.inj a.1).toFun a.2 :=
            congrArg (fun u => u.toFun a.2) (w.comm (I.le_upper_left a.1 b.1))
          have h2 : (w.inj (I.upper a.1 b.1)).toFun ((D.map (I.le_upper_right a.1 b.1)).toFun b.2) =
              (w.inj b.1).toFun b.2 :=
            congrArg (fun u => u.toFun b.2) (w.comm (I.le_upper_right a.1 b.1))
          rw [h1, h2]
          rfl
        map_smul := fun r x => Quotient.inductionOn x fun a => (w.inj a.1).map_smul r a.2 }
    exact ⟨φ, fun i => bhom_ext fun _ => rfl⟩
  · intro φ₁ φ₂ h₁ h₂
    apply bhom_ext
    intro q
    exact Quotient.inductionOn q fun a => by
      have ha₁ : φ₁.toFun (Quotient.mk (colimSetoid D) a) = (w.inj a.1).toFun a.2 :=
        congrArg (fun u => u.toFun a.2) (h₁ a.1)
      have ha₂ : φ₂.toFun (Quotient.mk (colimSetoid D) a) = (w.inj a.1).toFun a.2 :=
        congrArg (fun u => u.toFun a.2) (h₂ a.1)
      rw [ha₁, ha₂]

private theorem colimit_iso_bmodColim {R : BoolRing} {I : DirectedPoset}
    (D : DirectedDiagram (modAbCat R) I) {Y : BMod R} (c : Cocone D Y)
    (hc : IsColimitCocone D c) :
    ∃ (α : BHom (bmodColimObj D) Y) (β : BHom Y (bmodColimObj D)),
      (∀ i, bhomComp α ((bmodColimCocone D).inj i) = c.inj i) ∧
      (∀ i, bhomComp β (c.inj i) = (bmodColimCocone D).inj i) ∧
      bhomComp α β = bhomId Y ∧ bhomComp β α = bhomId (bmodColimObj D) := by
  obtain ⟨⟨α, hα⟩, hα_uniq⟩ := bmodColim_isColimit D Y c
  obtain ⟨⟨β, hβ⟩, hβ_uniq⟩ := hc (bmodColimObj D) (bmodColimCocone D)
  have hαβ : bhomComp α β = bhomId Y := by
    apply (hc Y c).2
    · intro i
      change bhomComp α ((modAbCat R).comp β (c.inj i)) = c.inj i
      rw [hβ i]
      exact hα i
    · intro i
      exact (modAbCat R).id_comp (c.inj i)
  have hβα : bhomComp β α = bhomId (bmodColimObj D) := by
    apply (bmodColim_isColimit D (bmodColimObj D) (bmodColimCocone D)).2
    · intro i
      change bhomComp β ((modAbCat R).comp α ((bmodColimCocone D).inj i)) = (bmodColimCocone D).inj i
      rw [hα i]
      exact hβ i
    · intro i
      exact (modAbCat R).id_comp ((bmodColimCocone D).inj i)
  let _ := hα_uniq
  let _ := hβ_uniq
  exact ⟨α, β, hα, hβ, hαβ, hβα⟩

private theorem colimit_element_rep {R : BoolRing} {I : DirectedPoset}
    (D : DirectedDiagram (modAbCat R) I) {Y : BMod R} (c : Cocone D Y)
    (hc : IsColimitCocone D c) (y : Y.carrier) :
    ∃ (i : I.Idx) (x : (D.obj i).carrier), (c.inj i).toFun x = y := by
  obtain ⟨α, β, hα, _hβ, hαβ, _hβα⟩ := colimit_iso_bmodColim D c hc
  obtain ⟨⟨i, x⟩, hx⟩ := Quotient.exists_rep (β.toFun y)
  refine ⟨i, x, ?_⟩
  have h1 : (c.inj i).toFun x = α.toFun (Quotient.mk (colimSetoid D) ⟨i, x⟩) :=
    (congrArg (fun u => u.toFun x) (hα i)).symm
  rw [h1, hx]
  exact congrArg (fun u => u.toFun y) hαβ

private theorem colimit_element_eq {R : BoolRing} {I : DirectedPoset}
    (D : DirectedDiagram (modAbCat R) I) {Y : BMod R} (c : Cocone D Y)
    (hc : IsColimitCocone D c) {i : I.Idx} {x₁ x₂ : (D.obj i).carrier}
    (heq : (c.inj i).toFun x₁ = (c.inj i).toFun x₂) :
    ∃ (j : I.Idx) (hij : I.le i j), (D.map hij).toFun x₁ = (D.map hij).toFun x₂ := by
  obtain ⟨_α, β, _hα, hβ, _hαβ, _hβα⟩ := colimit_iso_bmodColim D c hc
  have hq : Quotient.mk (colimSetoid D) ⟨i, x₁⟩ = Quotient.mk (colimSetoid D) ⟨i, x₂⟩ := by
    have h1 : β.toFun ((c.inj i).toFun x₁) = Quotient.mk (colimSetoid D) ⟨i, x₁⟩ :=
      congrArg (fun u => u.toFun x₁) (hβ i)
    have h2 : β.toFun ((c.inj i).toFun x₂) = Quotient.mk (colimSetoid D) ⟨i, x₂⟩ :=
      congrArg (fun u => u.toFun x₂) (hβ i)
    rw [← h1, ← h2, heq]
  obtain ⟨j, h₁, h₂, hj⟩ := Quotient.exact hq
  exact ⟨j, h₁, hj⟩

private def modGrothAbCat (R : BoolRing) : GrothAbCat where
  cat := modAbCat R
  colimObj := bmodColimObj
  colimCocone := bmodColimCocone
  colim_isColimit := bmodColim_isColimit
  ab5_ker_jointly_epi := fun {I} D {Y Z W} c hc f ψ hker => by
    apply bhom_ext
    intro y
    obtain ⟨i, x, hx⟩ := colimit_element_rep D c hc y.1
    have hfx : (bhomComp f (c.inj i)).toFun x = Z.zero := by
      show f.toFun ((c.inj i).toFun x) = Z.zero
      rw [hx]
      exact y.2
    have h0 : ψ.toFun ((c.inj i).toFun x) = W.zero := congrArg (fun u => u.toFun ⟨x, hfx⟩) (hker i)
    show ψ.toFun y.1 = W.zero
    rw [← hx]
    exact h0

/-! ### Local Finite Presentability of `Mod_{F_2}` -/

private theorem finite_bModF2_fp (M : BMod f2Ring)
    (elems : List M.carrier) (hmem : ∀ x : M.carrier, x ∈ elems) :
    IsFinitelyPresented (modGrothAbCat f2Ring) M := by
  intro I D Y c hc
  constructor
  · intro f
    -- Step 1: lift every element of elems to a common index i₀
    have hlift_list : ∀ (L : List M.carrier),
        ∃ (i : I.Idx) (g : M.carrier → (D.obj i).carrier),
          ∀ x, x ∈ L → (c.inj i).toFun (g x) = f.toFun x := by
      intro L
      induction L with
      | nil => exact ⟨I.base, fun _ => (D.obj I.base).zero, fun _ h => nomatch h⟩
      | cons a as ih =>
        obtain ⟨i₁, g₁, hg₁⟩ := ih
        obtain ⟨i₂, y₂, hy₂⟩ := colimit_element_rep D c hc (f.toFun a)
        let i := I.upper i₁ i₂
        have h₁ := I.le_upper_left i₁ i₂
        have h₂ := I.le_upper_right i₁ i₂
        let g : M.carrier → (D.obj i).carrier := fun x =>
          @dite _ (x = a) (Classical.propDecidable _) (fun _ => (D.map h₂).toFun y₂) (fun _ => (D.map h₁).toFun (g₁ x))
        refine ⟨i, g, ?_⟩
        intro x hx
        by_cases hxa : x = a
        · subst hxa
          have hgx : g x = (D.map h₂).toFun y₂ := dif_pos rfl
          rw [hgx]
          have hc2 : (c.inj i).toFun ((D.map h₂).toFun y₂) = (c.inj i₂).toFun y₂ :=
            congrArg (fun u => u.toFun y₂) (c.comm h₂)
          rw [hc2, hy₂]
        · have hgx : g x = (D.map h₁).toFun (g₁ x) := dif_neg hxa
          rw [hgx]
          cases hx with
          | head => exact absurd rfl hxa
          | tail _ hxs =>
            have hc1 : (c.inj i).toFun ((D.map h₁).toFun (g₁ x)) = (c.inj i₁).toFun (g₁ x) :=
              congrArg (fun u => u.toFun (g₁ x)) (c.comm h₁)
            rw [hc1, hg₁ x hxs]
    obtain ⟨i₀, g₀, hg₀⟩ := hlift_list elems
    have hg₀_all : ∀ x, (c.inj i₀).toFun (g₀ x) = f.toFun x := fun x => hg₀ x (hmem x)
    -- Step 2: advance to i₁ where g₀ M.zero = zero
    have hzero_eq : (c.inj i₀).toFun (g₀ M.zero) = (c.inj i₀).toFun (D.obj i₀).zero := by
      rw [hg₀_all M.zero, f.map_zero, (c.inj i₀).map_zero]
    obtain ⟨i₁, h01, hzero₁⟩ := colimit_element_eq D c hc hzero_eq
    let g₁ : M.carrier → (D.obj i₁).carrier := fun x => (D.map h01).toFun (g₀ x)
    have hg₁_all : ∀ x, (c.inj i₁).toFun (g₁ x) = f.toFun x := fun x => by
      have hc01 := congrArg (fun u => u.toFun (g₀ x)) (c.comm h01)
      rw [← hg₀_all x, ← hc01]
      rfl
    have hg₁_zero : g₁ M.zero = (D.obj i₁).zero := by
      show (D.map h01).toFun (g₀ M.zero) = (D.obj i₁).zero
      rw [hzero₁, (D.map h01).map_zero]
    -- Step 3: advance over all finite pairs (x, y) in elems × elems to preserve addition
    let pairs : List (M.carrier × M.carrier) :=
      elems.flatMap (fun x => elems.map (fun y => (x, y)))
    have hadd_list : ∀ (ps : List (M.carrier × M.carrier)),
        ∃ (j : I.Idx) (hij : I.le i₁ j),
          ∀ p, p ∈ ps →
            (D.map hij).toFun (g₁ (M.add p.1 p.2)) =
              (D.obj j).add ((D.map hij).toFun (g₁ p.1)) ((D.map hij).toFun (g₁ p.2)) := by
      intro ps
      induction ps with
      | nil => exact ⟨i₁, I.le_refl i₁, fun _ h => nomatch h⟩
      | cons p rest ih =>
        obtain ⟨j₁, hj₁, hrest⟩ := ih
        have hpeq : (c.inj i₁).toFun (g₁ (M.add p.1 p.2)) =
            (c.inj i₁).toFun ((D.obj i₁).add (g₁ p.1) (g₁ p.2)) := by
          rw [hg₁_all, f.map_add, (c.inj i₁).map_add, hg₁_all, hg₁_all]
        obtain ⟨j₂, hj₂, hp₂⟩ := colimit_element_eq D c hc hpeq
        let j := I.upper j₁ j₂
        have hu₁ := I.le_upper_left j₁ j₂
        have hu₂ := I.le_upper_right j₁ j₂
        refine ⟨j, I.le_trans hj₁ hu₁, ?_⟩
        intro q hq
        have hcomp : ∀ {a b d : I.Idx} (hab : I.le a b) (hbd : I.le b d) (v : (D.obj a).carrier),
            (D.map (I.le_trans hab hbd)).toFun v = (D.map hbd).toFun ((D.map hab).toFun v) :=
          fun hab hbd v => (congrArg (fun u => u.toFun v) (D.map_comp hab hbd)).symm
        cases hq with
        | head =>
          rw [hcomp hj₂ hu₂, hp₂, (D.map hj₂).map_add, (D.map hu₂).map_add,
              ← hcomp hj₂ hu₂, ← hcomp hj₂ hu₂]
        | tail _ hqrest =>
          rw [hcomp hj₁ hu₁, hrest q hqrest, (D.map hu₁).map_add,
              ← hcomp hj₁ hu₁, ← hcomp hj₁ hu₁]
    obtain ⟨j, hij, hadd_j⟩ := hadd_list pairs
    let g : BHom M (D.obj j) :=
      { toFun := fun x => (D.map hij).toFun (g₁ x)
        map_zero := by rw [hg₁_zero, (D.map hij).map_zero]
        map_add := fun x y => by
          apply hadd_j (x, y)
          exact List.mem_flatMap.mpr ⟨x, hmem x, List.mem_map.mpr ⟨y, hmem y, rfl⟩⟩
        map_smul := fun r x => by
          cases r with
          | false =>
            show (D.map hij).toFun (g₁ (M.smul f2Ring.zero x)) = (D.obj j).smul f2Ring.zero _
            rw [M.zero_smul, (D.obj j).zero_smul, hg₁_zero, (D.map hij).map_zero]
          | true =>
            show (D.map hij).toFun (g₁ (M.smul f2Ring.one x)) = (D.obj j).smul f2Ring.one _
            rw [M.one_smul, (D.obj j).one_smul] }
    refine ⟨j, g, bhom_ext fun x => ?_⟩
    show (c.inj j).toFun ((D.map hij).toFun (g₁ x)) = f.toFun x
    have hcj : (c.inj j).toFun ((D.map hij).toFun (g₁ x)) = (c.inj i₁).toFun (g₁ x) :=
      congrArg (fun u => u.toFun (g₁ x)) (c.comm hij)
    rw [hcj, hg₁_all x]
  · intro i g₁ g₂ heq
    have huniq_list : ∀ (L : List M.carrier),
        ∃ (j : I.Idx) (hij : I.le i j),
          ∀ x, x ∈ L → (D.map hij).toFun (g₁.toFun x) = (D.map hij).toFun (g₂.toFun x) := by
      intro L
      induction L with
      | nil => exact ⟨i, I.le_refl i, fun _ h => nomatch h⟩
      | cons a as ih =>
        obtain ⟨j₁, hj₁, has⟩ := ih
        have haeq : (c.inj i).toFun (g₁.toFun a) = (c.inj i).toFun (g₂.toFun a) :=
          congrArg (fun u => u.toFun a) heq
        obtain ⟨j₂, hj₂, ha₂⟩ := colimit_element_eq D c hc haeq
        let j := I.upper j₁ j₂
        have hu₁ := I.le_upper_left j₁ j₂
        have hu₂ := I.le_upper_right j₁ j₂
        refine ⟨j, I.le_trans hj₁ hu₁, ?_⟩
        intro x hx
        have hcomp : ∀ {a b d : I.Idx} (hab : I.le a b) (hbd : I.le b d) (v : (D.obj a).carrier),
            (D.map (I.le_trans hab hbd)).toFun v = (D.map hbd).toFun ((D.map hab).toFun v) :=
          fun hab hbd v => (congrArg (fun u => u.toFun v) (D.map_comp hab hbd)).symm
        cases hx with
        | head => rw [hcomp hj₂ hu₂, ha₂, ← hcomp hj₂ hu₂]
        | tail _ hxs => rw [hcomp hj₁ hu₁, has x hxs, ← hcomp hj₁ hu₁]
    obtain ⟨j, hij, hall⟩ := huniq_list elems
    exact ⟨j, hij, bhom_ext fun x => hall x (hmem x)⟩

private def inSpan (V : BMod f2Ring) : List V.carrier → V.carrier → Prop
  | [], x => x = V.zero
  | v :: vs, x => inSpan V vs x ∨ inSpan V vs (V.add x v)

private theorem inSpan_zero (V : BMod f2Ring) (L : List V.carrier) : inSpan V L V.zero := by
  induction L with
  | nil => rfl
  | cons _ _ ih => exact Or.inl ih

private theorem inSpan_add (V : BMod f2Ring) (L : List V.carrier) {x y : V.carrier}
    (hx : inSpan V L x) (hy : inSpan V L y) : inSpan V L (V.add x y) := by
  induction L generalizing x y with
  | nil =>
    rw [hx, hy, V.zero_add]
    rfl
  | cons v vs ih =>
    cases hx with
    | inl hx' =>
      cases hy with
      | inl hy' => exact Or.inl (ih hx' hy')
      | inr hy' =>
        refine Or.inr ?_
        rw [V.add_assoc]
        exact ih hx' hy'
    | inr hx' =>
      cases hy with
      | inl hy' =>
        refine Or.inr ?_
        rw [V.add_comm (V.add x y) v, ← V.add_assoc, V.add_comm v x]
        exact ih hx' hy'
      | inr hy' =>
        refine Or.inl ?_
        have h := ih hx' hy'
        rw [bmod_add_four, V.add_self, bmod_add_zero] at h
        exact h

private theorem inSpan_smul (V : BMod f2Ring) (L : List V.carrier) (r : f2Ring.R)
    {x : V.carrier} (hx : inSpan V L x) : inSpan V L (V.smul r x) := by
  cases r with
  | false => show inSpan V L (V.smul f2Ring.zero x); rw [V.zero_smul]; exact inSpan_zero V L
  | true => show inSpan V L (V.smul f2Ring.one x); rw [V.one_smul]; exact hx

private theorem inSpan_mem (V : BMod f2Ring) {L : List V.carrier} {v : V.carrier} (hv : v ∈ L) :
    inSpan V L v := by
  induction L with
  | nil => cases hv
  | cons a as ih =>
    cases hv with
    | head => exact Or.inr (by rw [V.add_self]; exact inSpan_zero V as)
    | tail _ hmem => exact Or.inl (ih hmem)

private theorem inSpan_mono (V : BMod f2Ring) {L₁ L₂ : List V.carrier}
    (hsub : ∀ v, v ∈ L₁ → v ∈ L₂) {x : V.carrier} (hx : inSpan V L₁ x) : inSpan V L₂ x := by
  induction L₁ generalizing x with
  | nil => rw [hx]; exact inSpan_zero V L₂
  | cons v vs ih =>
    have hv : v ∈ L₂ := hsub v List.mem_cons_self
    have hvs : ∀ u, u ∈ vs → u ∈ L₂ := fun u hu => hsub u (List.mem_cons_of_mem v hu)
    cases hx with
    | inl hx' => exact ih hvs hx'
    | inr hx' =>
      have h1 := ih hvs hx'
      have h2 := inSpan_add V L₂ h1 (inSpan_mem V hv)
      rw [V.add_assoc, V.add_self, bmod_add_zero] at h2
      exact h2

private def enumSpan (V : BMod f2Ring) :
    (L : List V.carrier) → List { x : V.carrier // inSpan V L x }
  | [] => [⟨V.zero, rfl⟩]
  | v :: vs =>
    let rest := enumSpan V vs
    rest.map (fun p => ⟨p.1, Or.inl p.2⟩) ++
    rest.map (fun p => ⟨V.add p.1 v, Or.inr (by rw [V.add_assoc, V.add_self, bmod_add_zero]; exact p.2)⟩)

private theorem mem_enumSpan (V : BMod f2Ring) (L : List V.carrier)
    (x : { y : V.carrier // inSpan V L y }) : x ∈ enumSpan V L := by
  induction L with
  | nil =>
    cases x with
    | mk val hval =>
      have : val = V.zero := hval
      subst this
      exact List.mem_cons_self
  | cons v vs ih =>
    cases x with
    | mk val hval =>
      cases hval with
      | inl h =>
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨⟨val, h⟩, ih ⟨val, h⟩, rfl⟩
      | inr h =>
        apply List.mem_append_right
        refine List.mem_map.mpr ⟨⟨V.add val v, h⟩, ih ⟨V.add val v, h⟩, ?_⟩
        apply Subtype.ext
        dsimp only
        rw [V.add_assoc, V.add_self, bmod_add_zero]

private def spanMod (V : BMod f2Ring) (L : List V.carrier) : BMod f2Ring where
  carrier := { x : V.carrier // inSpan V L x }
  zero := ⟨V.zero, inSpan_zero V L⟩
  add := fun x y => ⟨V.add x.1 y.1, inSpan_add V L x.2 y.2⟩
  smul := fun r x => ⟨V.smul r x.1, inSpan_smul V L r x.2⟩
  add_comm := fun x y => Subtype.ext (V.add_comm x.1 y.1)
  add_assoc := fun x y z => Subtype.ext (V.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (V.zero_add x.1)
  add_self := fun x => Subtype.ext (V.add_self x.1)
  smul_zero := fun r => Subtype.ext (V.smul_zero r)
  smul_add := fun r x y => Subtype.ext (V.smul_add r x.1 y.1)
  add_smul := fun r s x => Subtype.ext (V.add_smul r s x.1)
  one_smul := fun x => Subtype.ext (V.one_smul x.1)
  zero_smul := fun x => Subtype.ext (V.zero_smul x.1)
  mul_smul := fun r s x => Subtype.ext (V.mul_smul r s x.1)

private theorem modF2_lfp : IsLocallyFinitelyPresentable (modGrothAbCat f2Ring) := by
  intro V
  let I : DirectedPoset :=
    { Idx := List V.carrier
      le := fun L₁ L₂ => ∀ v, v ∈ L₁ → v ∈ L₂
      base := []
      le_refl := fun _ _ h => h
      le_trans := fun h₁₂ h₂₃ v hv => h₂₃ v (h₁₂ v hv)
      upper := fun L₁ L₂ => L₁ ++ L₂
      le_upper_left := fun _ _ _ hv => List.mem_append_left _ hv
      le_upper_right := fun _ _ _ hv => List.mem_append_right _ hv }
  let D : DirectedDiagram (modAbCat f2Ring) I :=
    { obj := fun L => spanMod V L
      map := fun hle =>
        { toFun := fun x => ⟨x.1, inSpan_mono V hle x.2⟩
          map_zero := rfl
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      map_id := fun _ => bhom_ext fun _ => rfl
      map_comp := fun _ _ => bhom_ext fun _ => rfl }
  let c : Cocone D V :=
    { inj := fun _ =>
        { toFun := Subtype.val
          map_zero := rfl
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      comm := fun _ => bhom_ext fun _ => rfl }
  refine ⟨I, D, c, ?_, ?_⟩
  · intro L
    exact finite_bModF2_fp (spanMod V L) (enumSpan V L) (mem_enumSpan V L)
  · intro Z w
    have hcompat : ∀ (L₁ L₂ : List V.carrier) (x : V.carrier)
        (h₁ : inSpan V L₁ x) (h₂ : inSpan V L₂ x),
        (w.inj L₁).toFun ⟨x, h₁⟩ = (w.inj L₂).toFun ⟨x, h₂⟩ := by
      intro L₁ L₂ x h₁ h₂
      have hc₁ : (w.inj (I.upper L₁ L₂)).toFun ⟨x, inSpan_mono V (I.le_upper_left L₁ L₂) h₁⟩ =
          (w.inj L₁).toFun ⟨x, h₁⟩ :=
        congrArg (fun u => u.toFun ⟨x, h₁⟩) (w.comm (I.le_upper_left L₁ L₂))
      have hc₂ : (w.inj (I.upper L₁ L₂)).toFun ⟨x, inSpan_mono V (I.le_upper_right L₁ L₂) h₂⟩ =
          (w.inj L₂).toFun ⟨x, h₂⟩ :=
        congrArg (fun u => u.toFun ⟨x, h₂⟩) (w.comm (I.le_upper_right L₁ L₂))
      rw [← hc₁, ← hc₂]
    let φ : BHom V Z :=
      { toFun := fun v => (w.inj [v]).toFun ⟨v, inSpan_mem V List.mem_cons_self⟩
        map_zero := by
          rw [hcompat [V.zero] [] V.zero _ rfl]
          exact (w.inj []).map_zero
        map_add := fun x y => by
          let L := [x, y]
          have hx : inSpan V L x := inSpan_mem V List.mem_cons_self
          have hy : inSpan V L y := inSpan_mem V (List.mem_cons_of_mem x List.mem_cons_self)
          have hxy : inSpan V L (V.add x y) := inSpan_add V L hx hy
          rw [hcompat [V.add x y] L (V.add x y) _ hxy]
          rw [hcompat [x] L x _ hx]
          rw [hcompat [y] L y _ hy]
          exact (w.inj L).map_add ⟨x, hx⟩ ⟨y, hy⟩
        map_smul := fun r v => by
          cases r with
          | false =>
            have h0 : V.smul f2Ring.zero v = V.zero := V.zero_smul v
            have hc : (w.inj [V.smul f2Ring.zero v]).toFun
                ⟨V.smul f2Ring.zero v, inSpan_mem V List.mem_cons_self⟩ =
                (w.inj []).toFun ⟨V.smul f2Ring.zero v, h0⟩ :=
              hcompat [V.smul f2Ring.zero v] [] (V.smul f2Ring.zero v) _ h0
            have hz : (⟨V.smul f2Ring.zero v, h0⟩ : (spanMod V []).carrier) = (spanMod V []).zero :=
              Subtype.ext h0
            change (w.inj [V.smul f2Ring.zero v]).toFun
                ⟨V.smul f2Ring.zero v, inSpan_mem V List.mem_cons_self⟩ = Z.smul f2Ring.zero _
            rw [hc, hz, (w.inj []).map_zero, Z.zero_smul]
          | true =>
            have h1 : V.smul f2Ring.one v = v := V.one_smul v
            have hmem1 : inSpan V [v] (V.smul f2Ring.one v) := by
              rw [h1]; exact inSpan_mem V List.mem_cons_self
            have hc : (w.inj [V.smul f2Ring.one v]).toFun
                ⟨V.smul f2Ring.one v, inSpan_mem V List.mem_cons_self⟩ =
                (w.inj [v]).toFun ⟨V.smul f2Ring.one v, hmem1⟩ :=
              hcompat [V.smul f2Ring.one v] [v] (V.smul f2Ring.one v) _ hmem1
            change (w.inj [V.smul f2Ring.one v]).toFun
                ⟨V.smul f2Ring.one v, inSpan_mem V List.mem_cons_self⟩ = Z.smul f2Ring.one _
            rw [hc, Z.one_smul]
            congr 1
            exact Subtype.ext h1 }
    constructor
    · refine ⟨φ, fun L => bhom_ext fun x => ?_⟩
      exact hcompat [x.1] L x.1 _ x.2
    · intro φ₁ φ₂ h₁ h₂
      apply bhom_ext
      intro v
      have hv₁ : φ₁.toFun v = (w.inj [v]).toFun ⟨v, inSpan_mem V List.mem_cons_self⟩ :=
        congrArg (fun u => u.toFun ⟨v, inSpan_mem V List.mem_cons_self⟩) (h₁ [v])
      have hv₂ : φ₂.toFun v = (w.inj [v]).toFun ⟨v, inSpan_mem V List.mem_cons_self⟩ :=
        congrArg (fun u => u.toFun ⟨v, inSpan_mem V List.mem_cons_self⟩) (h₂ [v])
      rw [hv₁, hv₂]

/-! ### Affine Noetherian Approximation `Spec(F_2^N) → Spec(F_2)` -/

private def forgetMod (M : BMod boolSeqRing) : BMod f2Ring where
  carrier := M.carrier
  zero := M.zero
  add := M.add
  smul := fun b x => match b with | true => x | false => M.zero
  add_comm := M.add_comm
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_self := M.add_self
  smul_zero := fun b => by cases b <;> rfl
  smul_add := fun b x y => by
    cases b with
    | false => exact (M.zero_add M.zero).symm
    | true => rfl
  add_smul := fun r s x => by
    cases r <;> cases s
    · exact (M.zero_add M.zero).symm
    · exact (M.zero_add x).symm
    · exact (bmod_add_zero M x).symm
    · exact (M.add_self x).symm
  one_smul := fun _ => rfl
  zero_smul := fun _ => rfl
  mul_smul := fun r s x => by cases r <;> cases s <;> rfl

private def forgetHom {M N : BMod boolSeqRing} (f : BHom M N) :
    BHom (forgetMod M) (forgetMod N) where
  toFun := f.toFun
  map_zero := f.map_zero
  map_add := f.map_add
  map_smul := fun b x => by
    cases b with
    | false => exact f.map_zero
    | true => rfl

private def evalList (V : BMod f2Ring) (M : BMod boolSeqRing)
    (f : BHom V (forgetMod M)) : List (boolSeqRing.R × V.carrier) → M.carrier
  | [] => M.zero
  | (r, v) :: ts => M.add (M.smul r (f.toFun v)) (evalList V M f ts)

private def mapSmulList {V : BMod f2Ring} (r : boolSeqRing.R)
    (L : List (boolSeqRing.R × V.carrier)) : List (boolSeqRing.R × V.carrier) :=
  L.map (fun p => (boolSeqRing.mul r p.1, p.2))

private theorem evalList_append (V : BMod f2Ring) (M : BMod boolSeqRing)
    (f : BHom V (forgetMod M)) (L₁ L₂ : List (boolSeqRing.R × V.carrier)) :
    evalList V M f (L₁ ++ L₂) = M.add (evalList V M f L₁) (evalList V M f L₂) := by
  induction L₁ with
  | nil => exact (M.zero_add _).symm
  | cons p ts ih =>
    change M.add (M.smul p.1 (f.toFun p.2)) (evalList V M f (ts ++ L₂)) =
      M.add (M.add (M.smul p.1 (f.toFun p.2)) (evalList V M f ts)) (evalList V M f L₂)
    rw [ih, M.add_assoc]

private theorem evalList_smul (V : BMod f2Ring) (M : BMod boolSeqRing)
    (f : BHom V (forgetMod M)) (r : boolSeqRing.R) (L : List (boolSeqRing.R × V.carrier)) :
    evalList V M f (mapSmulList r L) = M.smul r (evalList V M f L) := by
  induction L with
  | nil => exact (M.smul_zero r).symm
  | cons p ts ih =>
    change M.add (M.smul (boolSeqRing.mul r p.1) (f.toFun p.2)) (evalList V M f (mapSmulList r ts)) =
      M.smul r (M.add (M.smul p.1 (f.toFun p.2)) (evalList V M f ts))
    rw [ih, M.mul_smul r p.1 (f.toFun p.2), M.smul_add]

private theorem evalList_map (V W : BMod f2Ring) (u : BHom V W) (M : BMod boolSeqRing)
    (f : BHom W (forgetMod M)) (L : List (boolSeqRing.R × V.carrier)) :
    evalList W M f (L.map (fun p => (p.1, u.toFun p.2))) =
      evalList V M (bhomComp f u) L := by
  induction L with
  | nil => rfl
  | cons p ts ih =>
    change M.add (M.smul p.1 (f.toFun (u.toFun p.2))) _ =
      M.add (M.smul p.1 (f.toFun (u.toFun p.2))) (evalList V M (bhomComp f u) ts)
    rw [ih]

private def tensorSetoid (V : BMod f2Ring) : Setoid (List (boolSeqRing.R × V.carrier)) where
  r := fun L₁ L₂ =>
    ∀ (M : BMod boolSeqRing) (f : BHom V (forgetMod M)),
      evalList V M f L₁ = evalList V M f L₂
  iseqv :=
    { refl := fun _ _ _ => rfl
      symm := fun h M f => (h M f).symm
      trans := fun h₁ h₂ M f => (h₁ M f).trans (h₂ M f) }

private def tensorMod (V : BMod f2Ring) : BMod boolSeqRing where
  carrier := Quotient (tensorSetoid V)
  zero := Quotient.mk (tensorSetoid V) []
  add := Quotient.lift₂
    (fun L₁ L₂ => Quotient.mk (tensorSetoid V) (L₁ ++ L₂))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound fun M f => by
      rw [evalList_append, evalList_append, ha M f, hb M f])
  smul := fun r => Quotient.lift
    (fun L => Quotient.mk (tensorSetoid V) (mapSmulList r L))
    (fun L₁ L₂ h => Quotient.sound fun M f => by
      rw [evalList_smul, evalList_smul, h M f])
  add_comm := fun x y => Quotient.inductionOn₂ x y fun L₁ L₂ =>
    Quotient.sound fun M f => by
      rw [evalList_append, evalList_append, M.add_comm]
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun L₁ L₂ L₃ =>
    Quotient.sound fun M f => by
      rw [evalList_append, evalList_append, evalList_append, evalList_append, M.add_assoc]
  zero_add := fun x => Quotient.inductionOn x fun L =>
    Quotient.sound fun M f => by rw [evalList_append]; exact M.zero_add _
  add_self := fun x => Quotient.inductionOn x fun L =>
    Quotient.sound fun M f => by rw [evalList_append, M.add_self]; rfl
  smul_zero := fun _ => rfl
  smul_add := fun r x y => Quotient.inductionOn₂ x y fun L₁ L₂ =>
    Quotient.sound fun M f => by
      rw [evalList_smul, evalList_append, evalList_append, evalList_smul, evalList_smul, M.smul_add]
  add_smul := fun r s x => Quotient.inductionOn x fun L =>
    Quotient.sound fun M f => by
      rw [evalList_smul, evalList_append, evalList_smul, evalList_smul, M.add_smul]
  one_smul := fun x => Quotient.inductionOn x fun L =>
    Quotient.sound fun M f => by rw [evalList_smul, M.one_smul]
  zero_smul := fun x => Quotient.inductionOn x fun L =>
    Quotient.sound fun M f => by rw [evalList_smul, M.zero_smul]; rfl
  mul_smul := fun r s x => Quotient.inductionOn x fun L =>
    Quotient.sound fun M f => by rw [evalList_smul, evalList_smul, evalList_smul, M.mul_smul]

private def tensorHom {V W : BMod f2Ring} (u : BHom V W) :
    BHom (tensorMod V) (tensorMod W) where
  toFun := Quotient.lift
    (fun L => Quotient.mk (tensorSetoid W) (L.map (fun p => (p.1, u.toFun p.2))))
    (fun L₁ L₂ h => Quotient.sound fun M f => by
      rw [evalList_map, evalList_map]
      exact h M (bhomComp f u))
  map_zero := rfl
  map_add := fun x y => Quotient.inductionOn₂ x y fun L₁ L₂ =>
    Quotient.sound fun M f => by
      rw [evalList_map, evalList_append, evalList_append, evalList_map, evalList_map]
  map_smul := fun r x => Quotient.inductionOn x fun L =>
    Quotient.sound fun M f => by
      rw [evalList_map, evalList_smul, evalList_smul, evalList_map]

private def tensorAdjFrom {V : BMod f2Ring} {M : BMod boolSeqRing}
    (g : BHom V (forgetMod M)) : BHom (tensorMod V) M where
  toFun := Quotient.lift (evalList V M g) (fun _ _ h => h M g)
  map_zero := rfl
  map_add := fun x y => Quotient.inductionOn₂ x y fun L₁ L₂ => evalList_append V M g L₁ L₂
  map_smul := fun r x => Quotient.inductionOn x fun L => evalList_smul V M g r L

private def tensorAdjTo {V : BMod f2Ring} {M : BMod boolSeqRing}
    (f : BHom (tensorMod V) M) : BHom V (forgetMod M) where
  toFun := fun v => f.toFun (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, v)])
  map_zero := by
    have h0 : Quotient.mk (tensorSetoid V) [(boolSeqRing.one, V.zero)] = (tensorMod V).zero :=
      Quotient.sound fun N g => by
        have gz : g.toFun V.zero = N.zero := g.map_zero
        show N.add (N.smul boolSeqRing.one (g.toFun V.zero)) N.zero = N.zero
        rw [gz, N.smul_zero, N.zero_add]
    show f.toFun (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, V.zero)]) = M.zero
    rw [h0, f.map_zero]
  map_add := fun x y => by
    have ha : Quotient.mk (tensorSetoid V) [(boolSeqRing.one, V.add x y)] =
        (tensorMod V).add
          (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, x)])
          (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, y)]) :=
      Quotient.sound fun N g => by
        have ga : g.toFun (V.add x y) = N.add (g.toFun x) (g.toFun y) := g.map_add x y
        show N.add (N.smul boolSeqRing.one (g.toFun (V.add x y))) N.zero =
          N.add (N.smul boolSeqRing.one (g.toFun x))
            (N.add (N.smul boolSeqRing.one (g.toFun y)) N.zero)
        rw [ga, N.one_smul (N.add (g.toFun x) (g.toFun y)), N.one_smul (g.toFun x),
            N.one_smul (g.toFun y), bmod_add_zero N (N.add (g.toFun x) (g.toFun y)),
            bmod_add_zero N (g.toFun y)]
    show f.toFun (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, V.add x y)]) =
      M.add (f.toFun (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, x)]))
        (f.toFun (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, y)]))
    rw [ha]
    exact f.map_add _ _
  map_smul := fun b v => by
    cases b with
    | false =>
      show f.toFun (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, V.smul f2Ring.zero v)]) = M.zero
      rw [V.zero_smul]
      have h0 : Quotient.mk (tensorSetoid V) [(boolSeqRing.one, V.zero)] = (tensorMod V).zero :=
        Quotient.sound fun N g => by
          have gz : g.toFun V.zero = N.zero := g.map_zero
          show N.add (N.smul boolSeqRing.one (g.toFun V.zero)) N.zero = N.zero
          rw [gz, N.smul_zero, N.zero_add]
      rw [h0, f.map_zero]
    | true =>
      show f.toFun (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, V.smul f2Ring.one v)]) =
        f.toFun (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, v)])
      rw [V.one_smul]

private theorem tensorAdj_left_inv {V : BMod f2Ring} {M : BMod boolSeqRing}
    (f : BHom (tensorMod V) M) : tensorAdjFrom (tensorAdjTo f) = f := by
  apply bhom_ext
  intro q
  exact Quotient.inductionOn q fun L => by
    induction L with
    | nil => exact f.map_zero.symm
    | cons p ts ih =>
      change M.add (M.smul p.1 (f.toFun (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, p.2)])))
          ((tensorAdjFrom (tensorAdjTo f)).toFun (Quotient.mk (tensorSetoid V) ts)) =
        f.toFun (Quotient.mk (tensorSetoid V) (p :: ts))
      have hs : M.smul p.1 (f.toFun (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, p.2)])) =
          f.toFun ((tensorMod V).smul p.1 (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, p.2)])) :=
        (f.map_smul p.1 (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, p.2)])).symm
      have ha : M.add (f.toFun ((tensorMod V).smul p.1 (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, p.2)])))
          (f.toFun (Quotient.mk (tensorSetoid V) ts)) =
          f.toFun ((tensorMod V).add ((tensorMod V).smul p.1 (Quotient.mk (tensorSetoid V) [(boolSeqRing.one, p.2)]))
            (Quotient.mk (tensorSetoid V) ts)) :=
        (f.map_add _ _).symm
      rw [ih, hs, ha]
      congr 1
      apply Quotient.sound
      intro N g
      rw [evalList_append, evalList_smul]
      show N.add (N.smul p.1 (N.add (N.smul boolSeqRing.one (g.toFun p.2)) N.zero))
          (evalList V N g ts) =
        N.add (N.smul p.1 (g.toFun p.2)) (evalList V N g ts)
      rw [bmod_add_zero, N.one_smul (g.toFun p.2)]

private theorem tensorAdj_right_inv {V : BMod f2Ring} {M : BMod boolSeqRing}
    (g : BHom V (forgetMod M)) : tensorAdjTo (tensorAdjFrom g) = g := by
  apply bhom_ext
  intro v
  show M.add (M.smul boolSeqRing.one (g.toFun v)) M.zero = g.toFun v
  rw [bmod_add_zero]
  exact M.one_smul _

private theorem evalList_comp_left (V : BMod f2Ring) {M N : BMod boolSeqRing}
    (u : BHom M N) (g : BHom V (forgetMod M)) (L : List (boolSeqRing.R × V.carrier)) :
    evalList V N (bhomComp (forgetHom u) g) L = u.toFun (evalList V M g L) := by
  induction L with
  | nil => exact u.map_zero.symm
  | cons p ts ih =>
    have hv : (forgetHom u).toFun (g.toFun p.2) = u.toFun (g.toFun p.2) := rfl
    show N.add (N.smul p.1 ((forgetHom u).toFun (g.toFun p.2)))
        (evalList V N (bhomComp (forgetHom u) g) ts) =
      u.toFun (M.add (M.smul p.1 (g.toFun p.2)) (evalList V M g ts))
    rw [hv, ih, u.map_add, ← u.map_smul p.1 (g.toFun p.2)]

private theorem tensorHom_id (V : BMod f2Ring) :
    tensorHom (bhomId V) = bhomId (tensorMod V) :=
  bhom_ext fun q => Quotient.inductionOn q fun L =>
    Quotient.sound fun M f => by
      rw [evalList_map]
      rfl

private theorem tensorHom_comp {A B D : BMod f2Ring} (g : BHom B D) (f : BHom A B) :
    tensorHom (bhomComp g f) = bhomComp (tensorHom g) (tensorHom f) :=
  bhom_ext fun q => Quotient.inductionOn q fun L =>
    Quotient.sound fun M h => by
      rw [evalList_map, evalList_map, evalList_map]
      rfl

private theorem tensor_counit_epi (M : BMod boolSeqRing) :
    IsEpi (modAbCat boolSeqRing) (tensorAdjFrom (bhomId (forgetMod M))) := by
  intro Z a b heq
  apply bhom_ext
  intro x
  let q : (tensorMod (forgetMod M)).carrier :=
    Quotient.mk (tensorSetoid (forgetMod M)) [(boolSeqRing.one, (x : (forgetMod M).carrier))]
  have h1 : a.toFun ((tensorAdjFrom (bhomId (forgetMod M))).toFun q) =
      b.toFun ((tensorAdjFrom (bhomId (forgetMod M))).toFun q) :=
    congrArg (fun u => u.toFun q) heq
  have hx : (tensorAdjFrom (bhomId (forgetMod M))).toFun q = x := by
    show M.add (M.smul boolSeqRing.one x) M.zero = x
    rw [bmod_add_zero, M.one_smul]
  rw [hx] at h1
  exact h1

private theorem forget_preserves_colim {I : DirectedPoset}
    (D : DirectedDiagram (modAbCat boolSeqRing) I) {Y : BMod boolSeqRing}
    (c : Cocone D Y) (hc : IsColimitCocone D c) :
    IsColimitCocone
      ({ obj := fun i => forgetMod (D.obj i)
         map := fun hij => forgetHom (D.map hij)
         map_id := fun i => by rw [D.map_id]; exact bhom_ext fun _ => rfl
         map_comp := fun hij hjk =>
           bhom_ext fun x => congrArg (fun u => u.toFun x) (D.map_comp hij hjk) } :
        DirectedDiagram (modAbCat f2Ring) I)
      ({ inj := fun i => forgetHom (c.inj i)
         comm := fun hij => by
           have hc' := c.comm hij
           exact bhom_ext fun x => congrArg (fun u => u.toFun x) hc' }) := by
  obtain ⟨_α, β, _hα, hβ, _hαβ, _hβα⟩ := colimit_iso_bmodColim D c hc
  intro Z w
  let liftF : Quotient (colimSetoid D) → Z.carrier :=
    Quotient.lift (fun a : Σ i : I.Idx, (D.obj i).carrier => (w.inj a.1).toFun a.2)
      (fun a b ⟨k, ha, hb, heq⟩ => by
        have h1 : (w.inj k).toFun ((D.map ha).toFun a.2) = (w.inj a.1).toFun a.2 :=
          congrArg (fun u => u.toFun a.2) (w.comm ha)
        have h2 : (w.inj k).toFun ((D.map hb).toFun b.2) = (w.inj b.1).toFun b.2 :=
          congrArg (fun u => u.toFun b.2) (w.comm hb)
        rw [← h1, ← h2, heq])
  let ψ : BHom (forgetMod (bmodColimObj D)) Z :=
    { toFun := liftF
      map_zero := (w.inj I.base).map_zero
      map_add := fun x y => by
        change liftF ((bmodColimObj D).add x y) = Z.add (liftF x) (liftF y)
        refine Quotient.inductionOn₂ (s₁ := colimSetoid D) (s₂ := colimSetoid D) x y fun a b => ?_
        change (w.inj (I.upper a.1 b.1)).toFun
            ((forgetMod (D.obj (I.upper a.1 b.1))).add
              ((D.map (I.le_upper_left a.1 b.1)).toFun a.2)
              ((D.map (I.le_upper_right a.1 b.1)).toFun b.2)) =
          Z.add ((w.inj a.1).toFun a.2) ((w.inj b.1).toFun b.2)
        have hadd : (w.inj (I.upper a.1 b.1)).toFun
            ((forgetMod (D.obj (I.upper a.1 b.1))).add
              ((D.map (I.le_upper_left a.1 b.1)).toFun a.2)
              ((D.map (I.le_upper_right a.1 b.1)).toFun b.2)) =
          Z.add ((w.inj (I.upper a.1 b.1)).toFun ((D.map (I.le_upper_left a.1 b.1)).toFun a.2))
                ((w.inj (I.upper a.1 b.1)).toFun ((D.map (I.le_upper_right a.1 b.1)).toFun b.2)) :=
          (w.inj (I.upper a.1 b.1)).map_add _ _
        rw [hadd]
        have h1 : (w.inj (I.upper a.1 b.1)).toFun ((D.map (I.le_upper_left a.1 b.1)).toFun a.2) =
            (w.inj a.1).toFun a.2 :=
          congrArg (fun u => u.toFun a.2) (w.comm (I.le_upper_left a.1 b.1))
        have h2 : (w.inj (I.upper a.1 b.1)).toFun ((D.map (I.le_upper_right a.1 b.1)).toFun b.2) =
            (w.inj b.1).toFun b.2 :=
          congrArg (fun u => u.toFun b.2) (w.comm (I.le_upper_right a.1 b.1))
        rw [h1, h2]
      map_smul := fun b x => by
        cases b with
        | false =>
          show liftF (bmodColimObj D).zero = Z.smul f2Ring.zero (liftF x)
          rw [Z.zero_smul]
          exact (w.inj I.base).map_zero
        | true =>
          show liftF x = Z.smul f2Ring.one (liftF x)
          rw [Z.one_smul] }
  constructor
  · refine ⟨bhomComp ψ (forgetHom β), ?_⟩
    intro i
    apply bhom_ext
    intro x
    have hbi : β.toFun ((c.inj i).toFun x) = Quotient.mk (colimSetoid D) ⟨i, x⟩ :=
      congrArg (fun u => u.toFun x) (hβ i)
    show liftF (β.toFun ((c.inj i).toFun x)) = (w.inj i).toFun x
    rw [hbi]
    rfl
  · intro φ₁ φ₂ h₁ h₂
    apply bhom_ext
    intro y
    obtain ⟨i, x, hx⟩ := colimit_element_rep D c hc y
    rw [← hx]
    have h1 : φ₁.toFun ((c.inj i).toFun x) = (w.inj i).toFun x :=
      congrArg (fun u => u.toFun x) (h₁ i)
    have h2 : φ₂.toFun ((c.inj i).toFun x) = (w.inj i).toFun x :=
      congrArg (fun u => u.toFun x) (h₂ i)
    rw [h1, h2]

private def noetherianApprox_boolSeq :
    NoetherianApprox (modGrothAbCat boolSeqRing) (modGrothAbCat f2Ring) where
  pullObj := tensorMod
  pullMap := tensorHom
  pull_id := tensorHom_id
  pull_comp := fun g f => tensorHom_comp g f
  pushObj := forgetMod
  pushMap := forgetHom
  push_id := fun _ => bhom_ext fun _ => rfl
  push_comp := fun _ _ => bhom_ext fun _ => rfl
  adjTo := tensorAdjTo
  adjFrom := tensorAdjFrom
  adj_left_inv := tensorAdj_left_inv
  adj_right_inv := tensorAdj_right_inv
  adj_nat_right := fun u g => bhom_ext fun q => Quotient.inductionOn q fun L =>
    evalList_comp_left _ u g L
  adj_nat_left := fun v g => bhom_ext fun q => Quotient.inductionOn q fun L =>
    (evalList_map _ _ v _ g L).symm
  counit_epi := tensor_counit_epi
  push_preserves_colim := fun {_I} D {_Y} c hc => forget_preserves_colim D c hc

/-! ## Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_83041.main :=
  ⟨fun C => ⟨fp_zero C, fp_biprod C, fun u hQ hP => fp_coker C u hQ hP⟩,
   fun C C₀ h =>
     ⟨fun A hA => pull_preserves_fp C C₀ h A hA,
      fun hLFP => lfp_descent C C₀ h hLFP,
      fun hLFP X hFG => fg_quotient_of_fp C C₀ h hLFP X hFG⟩,
   ⟨boolSeqNonNoetherianRing, modGrothAbCat boolSeqRing, modGrothAbCat f2Ring,
    noetherianApprox_boolSeq, modF2_lfp,
    lfp_descent (modGrothAbCat boolSeqRing) (modGrothAbCat f2Ring)
      noetherianApprox_boolSeq modF2_lfp⟩⟩
