import OMAStatements.S_mo_27232

open OMA.S_mo_27232

-- ============================================================================
-- Section 1: Basic extensionality and transport lemmas
-- ============================================================================

private theorem deltaHom_ext {m n : Nat} {f g : DeltaHom m n}
    (h : ∀ k : Fin (m + 1), f.toFun k = g.toFun k) : f = g := by
  cases f with
  | mk f1 hf1 =>
      cases g with
      | mk g1 hg1 =>
          have hfun : f1 = g1 := funext h
          subst hfun
          rfl

private def castDeltaHom {a a' b b' : Nat} (ha : a = a') (hb : b = b')
    (f : DeltaHom a b) : DeltaHom a' b' :=
  ha ▸ hb ▸ f

private theorem castDeltaHom_heq {a a' b b' : Nat} (ha : a = a') (hb : b = b')
    (f : DeltaHom a b) : HEq (castDeltaHom ha hb f) f := by
  subst ha; subst hb; exact HEq.rfl

private theorem deltaHom_id_heq {a a' : Nat} (ha : a = a') :
    HEq (DeltaHom.id a) (DeltaHom.id a') := by
  subst ha; exact HEq.rfl

private theorem deltaHom_comp_heq {a a' b b' c c' : Nat}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {g : DeltaHom b c} {f : DeltaHom a b}
    {g' : DeltaHom b' c'} {f' : DeltaHom a' b'}
    (hg : HEq g g') (hf : HEq f f') :
    HEq (DeltaHom.comp g f) (DeltaHom.comp g' f') := by
  subst ha; subst hb; subst hc
  cases eq_of_heq hg; cases eq_of_heq hf; exact HEq.rfl

private theorem revNerve_ext {J : SmallCat} {n : Nat} {σ τ : RevNerve J n}
    (hv : ∀ k : Fin (n + 1), σ.v k = τ.v k)
    (harr : ∀ (a b : Fin (n + 1)) (hab : a.1 ≤ b.1), HEq (σ.arr a b hab) (τ.arr a b hab)) :
    σ = τ := by
  cases σ with
  | mk v1 a1 r1 t1 =>
      cases τ with
      | mk v2 a2 r2 t2 =>
          have hveq : v1 = v2 := funext hv
          subst hveq
          have haeq : a1 = a2 := by
            funext a b hab
            exact eq_of_heq (harr a b hab)
          subst haeq
          rfl

private theorem srepSimplex_ext {J : SmallCat} {D : Diagram J} {n : Nat}
    {s1 s2 : SrepSimplex J D n}
    (hch : s1.chain = s2.chain) (hval : HEq s1.val s2.val) : s1 = s2 := by
  cases s1 with
  | mk c1 v1 =>
      cases s2 with
      | mk c2 v2 =>
          dsimp at hch hval
          subst hch
          have hv : v1 = v2 := eq_of_heq hval
          subst hv
          rfl

-- ============================================================================
-- Section 2: Part 1 — Dugger's explicit face and degeneracy formulas
-- ============================================================================

private theorem srep_map_val_id_heq {J : SmallCat} {D : Diagram J} {n : Nat}
    (σ : RevNerve J n) (x : D.obj (σ.v ⟨n, Nat.lt_succ_self n⟩))
    (a : Fin (n + 1)) (ha : a = ⟨n, Nat.lt_succ_self n⟩) :
    HEq (D.map (σ.arr a ⟨n, Nat.lt_succ_self n⟩ (Nat.le_of_lt_succ a.2)) x) x := by
  subst ha
  rw [σ.arr_refl, D.map_id]

private theorem srep_map_val_eq_heq {J : SmallCat} {D : Diagram J} {n : Nat}
    (σ : RevNerve J (n + 1)) (x : D.obj (σ.v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))
    (a b : Fin (n + 2)) (hab : a = b) (hb : b.1 ≤ n + 1) :
    HEq (D.map (σ.arr a ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ (Nat.le_of_lt_succ a.2)) x)
        (D.map (σ.arr b ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ hb) x) := by
  subst hab
  exact HEq.rfl

private theorem dugger_srep_formulas (J : SmallCat) (D : Diagram J) (n : Nat) :
    (∀ (j : Fin (n + 1)) (s : SrepSimplex J D n),
      HEq ((srep J D).map (codegen n j) s).val s.val) ∧
    (∀ (j : Fin (n + 2)), j.1 ≤ n → ∀ (s : SrepSimplex J D (n + 1)),
      HEq ((srep J D).map (coface n j) s).val s.val) ∧
    (∀ (s : SrepSimplex J D (n + 1)),
      HEq ((srep J D).map (coface n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) s).val
        (D.map (s.chain.arr ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
          ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ (Nat.le_succ n)) s.val)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j s
    dsimp [srep]
    apply srep_map_val_id_heq s.chain s.val ((codegen n j).toFun ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    apply Fin.ext
    dsimp [codegen]
    have hnot : ¬ (n + 1 ≤ j.1) := Nat.not_le_of_gt j.2
    simp only [hnot, ↓reduceDIte]
  · intro j hj s
    dsimp [srep]
    apply srep_map_val_id_heq s.chain s.val ((coface n j).toFun ⟨n, Nat.lt_succ_self n⟩)
    apply Fin.ext
    dsimp [coface]
    have hnot : ¬ (n < j.1) := Nat.not_lt_of_ge hj
    simp only [hnot, ↓reduceIte]
  · intro s
    dsimp [srep]
    apply srep_map_val_eq_heq s.chain s.val
      ((coface n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).toFun ⟨n, Nat.lt_succ_self n⟩)
      ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
    apply Fin.ext
    dsimp [coface]
    have hlt : n < n + 1 := Nat.lt_succ_self n
    simp only [hlt, ↓reduceIte]

-- ============================================================================
-- Section 3: Part 2 — Naturality and 0-simplex formula of lastVertexMap
-- ============================================================================

private theorem lastVertexMap_natural {X Y : SimpSet} (f : SimpMap X Y) (n : Nat)
    (s : (srepSimp X).obj n) :
    (lastVertexMap Y).toFun n ((srepSimpMap f).toFun n s) =
      f.toFun n ((lastVertexMap X).toFun n s) := by
  dsimp [lastVertexMap, srepSimpMap]
  exact (f.comm (lastVertexMapHom s.chain) s.val).symm

private theorem lastVertexMap_zero (X : SimpSet) (s : (srepSimp X).obj 0) :
    (lastVertexMap X).toFun 0 s =
      X.map (lastVertexHom0 (s.chain.v ⟨0, by decide⟩)) s.val := by
  have hhom : lastVertexMapHom s.chain = lastVertexHom0 (s.chain.v ⟨0, Nat.lt_succ_self 0⟩) := by
    apply deltaHom_ext
    intro k
    have hk : k = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by have := k.2; omega)
    subst hk
    have hr : s.chain.arr ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ (Nat.le_refl 0) =
        DeltaHom.id (s.chain.v ⟨0, Nat.lt_succ_self 0⟩) :=
      s.chain.arr_refl ⟨0, Nat.lt_succ_self 0⟩
    show ((s.chain.arr ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩ (Nat.le_refl 0)).toFun
        ⟨s.chain.v ⟨0, Nat.lt_succ_self 0⟩, Nat.lt_succ_self _⟩) =
      ⟨s.chain.v ⟨0, Nat.lt_succ_self 0⟩, Nat.lt_succ_self _⟩
    rw [hr]
    rfl
  exact congrArg (fun α => X.map α s.val) hhom

-- ============================================================================
-- Section 4: Part 3 — Non-existence of any natural map X → srepSimp X
-- ============================================================================

private def vertexIncl0 : SimpMap (stdSimplex 0) (stdSimplex 1) where
  toFun := fun _ α => DeltaHom.comp (coface 0 ⟨1, by decide⟩) α
  comm := fun _ _ => rfl

private def vertexIncl1 : SimpMap (stdSimplex 0) (stdSimplex 1) where
  toFun := fun _ α => DeltaHom.comp (coface 0 ⟨0, by decide⟩) α
  comm := fun _ _ => rfl

private theorem no_natural_section :
    ¬ ∃ (ψ : ∀ X : SimpSet, SimpMap X (srepSimp X)),
      ∀ {X Y : SimpSet} (f : SimpMap X Y) (n : Nat) (x : X.obj n),
        (ψ Y).toFun n (f.toFun n x) = (srepSimpMap f).toFun n ((ψ X).toFun n x) := by
  rintro ⟨ψ, hnat⟩
  let s0 : (srepSimp (stdSimplex 0)).obj 0 := (ψ (stdSimplex 0)).toFun 0 (DeltaHom.id 0)
  let s1 : (srepSimp (stdSimplex 1)).obj 1 := (ψ (stdSimplex 1)).toFun 1 (DeltaHom.id 1)
  have h0 : (ψ (stdSimplex 1)).toFun 0 (coface 0 ⟨1, by decide⟩) =
      (srepSimpMap vertexIncl0).toFun 0 s0 := by
    have hn := hnat vertexIncl0 0 (DeltaHom.id 0)
    have hcomp : vertexIncl0.toFun 0 (DeltaHom.id 0) = coface 0 ⟨1, by decide⟩ :=
      deltaHom_ext (fun _ => rfl)
    rw [hcomp] at hn
    exact hn
  have h1 : (ψ (stdSimplex 1)).toFun 0 (coface 0 ⟨0, by decide⟩) =
      (srepSimpMap vertexIncl1).toFun 0 s0 := by
    have hn := hnat vertexIncl1 0 (DeltaHom.id 0)
    have hcomp : vertexIncl1.toFun 0 (DeltaHom.id 0) = coface 0 ⟨0, by decide⟩ :=
      deltaHom_ext (fun _ => rfl)
    rw [hcomp] at hn
    exact hn
  have hd0 : (srepSimp (stdSimplex 1)).map (coface 0 ⟨0, by decide⟩) s1 =
      (srepSimpMap vertexIncl1).toFun 0 s0 := by
    have hc := (ψ (stdSimplex 1)).comm (coface 0 ⟨0, by decide⟩) (DeltaHom.id 1)
    have hmap : (stdSimplex 1).map (coface 0 ⟨0, by decide⟩) (DeltaHom.id 1) =
        coface 0 ⟨0, by decide⟩ :=
      deltaHom_ext (fun _ => rfl)
    rw [hmap, h1] at hc
    exact hc.symm
  have hd1 : (srepSimp (stdSimplex 1)).map (coface 0 ⟨1, by decide⟩) s1 =
      (srepSimpMap vertexIncl0).toFun 0 s0 := by
    have hc := (ψ (stdSimplex 1)).comm (coface 0 ⟨1, by decide⟩) (DeltaHom.id 1)
    have hmap : (stdSimplex 1).map (coface 0 ⟨1, by decide⟩) (DeltaHom.id 1) =
        coface 0 ⟨1, by decide⟩ :=
      deltaHom_ext (fun _ => rfl)
    rw [hmap, h0] at hc
    exact hc.symm
  let m1 : Nat := s1.chain.v ⟨1, by decide⟩
  have hs1_val_one : ∀ t : Fin (m1 + 1), (s1.val.toFun t).1 = 1 := by
    intro t
    have hval0 : HEq (((srepSimp (stdSimplex 1)).map (coface 0 ⟨0, by decide⟩) s1).val) s1.val :=
      (dugger_srep_formulas deltaOpCat (simpToDiagram (stdSimplex 1)) 0).2.1 ⟨0, by decide⟩ (Nat.le_refl 0) s1
    have hval1 : HEq (((srepSimp (stdSimplex 1)).map (coface 0 ⟨0, by decide⟩) s1).val)
        ((srepSimpMap vertexIncl1).toFun 0 s0).val := by
      rw [hd0]
    have hval_eq : HEq s1.val ((srepSimpMap vertexIncl1).toFun 0 s0).val :=
      hval0.symm.trans hval1
    have hm_eq : s1.chain.v ⟨1, by decide⟩ = s0.chain.v ⟨0, by decide⟩ := by
      have hch := congrArg (fun u => u.chain.v ⟨0, by decide⟩) hd0
      dsimp [srepSimp, srep, RevNerve.reind, coface, srepSimpMap] at hch
      exact hch
    have hgen : ∀ (m1 m2 : Nat) (f1 : DeltaHom m1 1) (f2 : DeltaHom m2 1),
        m1 = m2 → HEq f1 f2 → (∀ x, (f2.toFun x).1 = 1) → ∀ y, (f1.toFun y).1 = 1 := by
      intro m1 m2 f1 f2 hm hf h2 y
      subst hm
      have hfeq : f1 = f2 := eq_of_heq hf
      subst hfeq
      exact h2 y
    refine hgen _ _ s1.val ((srepSimpMap vertexIncl1).toFun 0 s0).val hm_eq hval_eq ?_ t
    intro x
    dsimp [srepSimpMap, vertexIncl1, DeltaHom.comp, coface]
    have hx : (s0.val.toFun x).1 = 0 := by have := (s0.val.toFun x).2; omega
    simp only [hx]
  have hs1_comp_zero :
      ((DeltaHom.comp s1.val (s1.chain.arr ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))).toFun
        ⟨0, Nat.zero_lt_succ _⟩).1 = 0 := by
    have hval0 : HEq (((srepSimp (stdSimplex 1)).map (coface 0 ⟨1, by decide⟩) s1).val)
        (DeltaHom.comp s1.val (s1.chain.arr ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))) :=
      (dugger_srep_formulas deltaOpCat (simpToDiagram (stdSimplex 1)) 0).2.2 s1
    have hval1 : HEq (((srepSimp (stdSimplex 1)).map (coface 0 ⟨1, by decide⟩) s1).val)
        ((srepSimpMap vertexIncl0).toFun 0 s0).val := by
      rw [hd1]
    have hval_eq : HEq (DeltaHom.comp s1.val (s1.chain.arr ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)))
        ((srepSimpMap vertexIncl0).toFun 0 s0).val :=
      hval0.symm.trans hval1
    have hm_eq : s1.chain.v ⟨0, by decide⟩ = s0.chain.v ⟨0, by decide⟩ := by
      have hch := congrArg (fun u => u.chain.v ⟨0, by decide⟩) hd1
      dsimp [srepSimp, srep, RevNerve.reind, coface, srepSimpMap] at hch
      exact hch
    have hgen : ∀ (m1 m2 : Nat) (f1 : DeltaHom m1 1) (f2 : DeltaHom m2 1),
        m1 = m2 → HEq f1 f2 → (∀ x, (f2.toFun x).1 = 0) →
        (f1.toFun ⟨0, Nat.zero_lt_succ _⟩).1 = 0 := by
      intro m1 m2 f1 f2 hm hf h2
      subst hm
      have hfeq : f1 = f2 := eq_of_heq hf
      subst hfeq
      exact h2 ⟨0, Nat.zero_lt_succ _⟩
    refine hgen _ _ _ ((srepSimpMap vertexIncl0).toFun 0 s0).val hm_eq hval_eq ?_
    intro x
    dsimp [srepSimpMap, vertexIncl0, DeltaHom.comp, coface]
    have hx : (s0.val.toFun x).1 = 0 := by have := (s0.val.toFun x).2; omega
    simp only [hx]
    rfl
  have hcontra : (1 : Nat) = 0 := by
    have h_eq := hs1_val_one ((s1.chain.arr ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)).toFun ⟨0, Nat.zero_lt_succ _⟩)
    dsimp [DeltaHom.comp] at hs1_comp_zero
    exact h_eq.symm.trans hs1_comp_zero
  cases hcontra

-- ============================================================================
-- Section 5: Part 4 — Simplicial homotopy equivalence on every Δ^m
-- ============================================================================

/-- Constant reversed nerve at object `m` in `Δ^op`. -/
private def constRevNerve (m n : Nat) : RevNerve deltaOpCat n where
  v := fun _ => m
  arr := fun _ _ _ => DeltaHom.id m
  arr_refl := fun _ => rfl
  arr_trans := fun _ _ _ _ _ => rfl

/-- Constant map `Δ^m → srep_{Δ^op}(Δ^m)` landing at the terminal vertex `([m], id_[m])`. -/
private def constTermMap (m : Nat) : SimpMap (stdSimplex m) (srepSimp (stdSimplex m)) where
  toFun := fun n _ => { chain := constRevNerve m n, val := DeltaHom.id m }
  comm := fun _ _ => rfl

/-- Contraction homotopy on `Δ^m` from `id` to the constant map at vertex `m`. -/
private def stdSimplexContract (m : Nat) :
    SimpHomotopy (SimpMap.id (stdSimplex m))
      (SimpMap.comp (lastVertexMap (stdSimplex m)) (constTermMap m)) where
  hom :=
    { toFun := fun n p =>
        { toFun := fun k =>
            if (p.1.toFun k).1 = 0 then p.2.toFun k else ⟨m, Nat.lt_succ_self m⟩
          monotone := fun a b hab => by
            by_cases ha : (p.1.toFun a).1 = 0 <;> by_cases hb : (p.1.toFun b).1 = 0
            · simp only [ha, hb, ↓reduceIte]; exact p.2.monotone a b hab
            · simp only [ha, hb, ↓reduceIte]; exact Nat.le_of_lt_succ (p.2.toFun a).2
            · have hm := p.1.monotone a b hab; omega
            · simp only [ha, hb, ↓reduceIte]; exact Nat.le_refl m }
      comm := fun α p => by
        apply deltaHom_ext
        intro k
        rfl }
  atZero := fun n β => by
    apply deltaHom_ext
    intro k
    rfl
  atOne := fun n β => by
    apply deltaHom_ext
    intro k
    rfl

/-- Contraction homotopy chain on `srep_{Δ^op}(Δ^m) ≅ N(Δ ↓ [m])`. -/
private def srepContractChain {m n : Nat} (b : DeltaHom n 1)
    (s : SrepSimplex deltaOpCat (simpToDiagram (stdSimplex m)) n) :
    RevNerve deltaOpCat n where
  v := fun k => if (b.toFun k).1 = 0 then s.chain.v k else m
  arr := fun a c hac =>
    if ha : (b.toFun a).1 = 0 then
      if hc : (b.toFun c).1 = 0 then
        castDeltaHom (if_pos ha).symm (if_pos hc).symm (s.chain.arr a c hac)
      else
        castDeltaHom (if_pos ha).symm (if_neg hc).symm
          (DeltaHom.comp s.val (s.chain.arr a ⟨n, Nat.lt_succ_self n⟩ (Nat.le_of_lt_succ a.2)))
    else
      have hc : ¬ ((b.toFun c).1 = 0) := by have hm := b.monotone a c hac; omega
      castDeltaHom (if_neg ha).symm (if_neg hc).symm (DeltaHom.id m)
  arr_refl := fun a => by
    apply eq_of_heq
    by_cases ha : (b.toFun a).1 = 0
    · simp only [ha, ↓reduceDIte]
      exact (castDeltaHom_heq _ _ _).trans
        ((heq_of_eq (s.chain.arr_refl a)).trans (deltaHom_id_heq (if_pos ha).symm))
    · simp only [ha, ↓reduceDIte]
      exact (castDeltaHom_heq _ _ _).trans (deltaHom_id_heq (if_neg ha).symm)
  arr_trans := fun a c d hac hcd => by
    apply eq_of_heq
    by_cases ha : (b.toFun a).1 = 0
    · by_cases hc : (b.toFun c).1 = 0
      · by_cases hd : (b.toFun d).1 = 0
        · simp only [ha, hc, hd, ↓reduceDIte]
          exact (deltaHom_comp_heq (if_pos ha) (if_pos hc) (if_pos hd)
              (castDeltaHom_heq _ _ _) (castDeltaHom_heq _ _ _)).trans
            ((heq_of_eq (s.chain.arr_trans a c d hac hcd)).trans (castDeltaHom_heq _ _ _).symm)
        · simp only [ha, hc, hd, ↓reduceDIte]
          have hcomp : DeltaHom.comp
              (DeltaHom.comp s.val (s.chain.arr c ⟨n, Nat.lt_succ_self n⟩ (Nat.le_of_lt_succ c.2)))
              (s.chain.arr a c hac) =
            DeltaHom.comp s.val (s.chain.arr a ⟨n, Nat.lt_succ_self n⟩ (Nat.le_of_lt_succ a.2)) := by
            have ht := s.chain.arr_trans a c ⟨n, Nat.lt_succ_self n⟩ hac (Nat.le_of_lt_succ c.2)
            apply deltaHom_ext; intro k
            dsimp [DeltaHom.comp]
            exact congrArg (fun h => s.val.toFun (h.toFun k)) ht
          exact (deltaHom_comp_heq (if_pos ha) (if_pos hc) (if_neg hd)
              (castDeltaHom_heq _ _ _) (castDeltaHom_heq _ _ _)).trans
            ((heq_of_eq hcomp).trans (castDeltaHom_heq _ _ _).symm)
      · have hd : ¬ ((b.toFun d).1 = 0) := by have hm := b.monotone c d hcd; omega
        simp only [ha, hc, hd, ↓reduceDIte]
        exact (deltaHom_comp_heq (if_pos ha) (if_neg hc) (if_neg hd)
            (castDeltaHom_heq _ _ _) (castDeltaHom_heq _ _ _)).trans
          (castDeltaHom_heq _ _ _).symm
    · have hc : ¬ ((b.toFun c).1 = 0) := by have hm := b.monotone a c hac; omega
      have hd : ¬ ((b.toFun d).1 = 0) := by have hm := b.monotone a d (Nat.le_trans hac hcd); omega
      simp only [ha, hc, ↓reduceDIte]
      exact (deltaHom_comp_heq (if_neg ha) (if_neg hc) (if_neg hd)
          (castDeltaHom_heq _ _ _) (castDeltaHom_heq _ _ _)).trans
        (castDeltaHom_heq _ _ _).symm

/-- Contraction homotopy payload on `srep_{Δ^op}(Δ^m)`. -/
private def srepContractVal {m n : Nat} (b : DeltaHom n 1)
    (s : SrepSimplex deltaOpCat (simpToDiagram (stdSimplex m)) n) :
    DeltaHom ((srepContractChain b s).v ⟨n, Nat.lt_succ_self n⟩) m :=
  if hn : (b.toFun ⟨n, Nat.lt_succ_self n⟩).1 = 0 then
    castDeltaHom (if_pos hn).symm rfl s.val
  else
    castDeltaHom (if_neg hn).symm rfl (DeltaHom.id m)

/-- Contraction homotopy on `srep_{Δ^op}(Δ^m)` from `id` to `constTermMap m ∘ lastVertexMap`. -/
private def srepStdSimplexContract (m : Nat) :
    SimpHomotopy (SimpMap.id (srepSimp (stdSimplex m)))
      (SimpMap.comp (constTermMap m) (lastVertexMap (stdSimplex m))) where
  hom :=
    { toFun := fun _ p => { chain := srepContractChain p.1 p.2, val := srepContractVal p.1 p.2 }
      comm := fun {k n} α p => by
        apply srepSimplex_ext
        · apply revNerve_ext
          · intro i; rfl
          · intro a c hac
            dsimp [srepContractChain, simpProd, stdSimplex, srepSimp, srep, RevNerve.reind, DeltaHom.comp]
            by_cases ha : (p.1.toFun (α.toFun a)).1 = 0
            · by_cases hc : (p.1.toFun (α.toFun c)).1 = 0
              · simp only [ha, hc, ↓reduceDIte]
                exact (castDeltaHom_heq _ _ _).trans (castDeltaHom_heq _ _ _).symm
              · simp only [ha, hc, ↓reduceDIte]
                have ht := p.2.chain.arr_trans (α.toFun a) (α.toFun ⟨k, Nat.lt_succ_self k⟩)
                  ⟨n, Nat.lt_succ_self n⟩
                  (α.monotone a ⟨k, Nat.lt_succ_self k⟩ (Nat.le_of_lt_succ a.2))
                  (Nat.le_of_lt_succ (α.toFun ⟨k, Nat.lt_succ_self k⟩).2)
                have hcomp : DeltaHom.comp
                    (DeltaHom.comp p.2.val
                      (p.2.chain.arr (α.toFun ⟨k, Nat.lt_succ_self k⟩) ⟨n, Nat.lt_succ_self n⟩
                        (Nat.le_of_lt_succ (α.toFun ⟨k, Nat.lt_succ_self k⟩).2)))
                    (p.2.chain.arr (α.toFun a) (α.toFun ⟨k, Nat.lt_succ_self k⟩)
                      (α.monotone a ⟨k, Nat.lt_succ_self k⟩ (Nat.le_of_lt_succ a.2))) =
                  DeltaHom.comp p.2.val
                    (p.2.chain.arr (α.toFun a) ⟨n, Nat.lt_succ_self n⟩
                      (Nat.le_of_lt_succ (α.toFun a).2)) := by
                  apply deltaHom_ext; intro t
                  dsimp [DeltaHom.comp]
                  exact congrArg (fun h => p.2.val.toFun (h.toFun t)) ht
                exact (castDeltaHom_heq _ _ _).trans
                  ((heq_of_eq hcomp).trans (castDeltaHom_heq _ _ _).symm)
            · simp only [ha, ↓reduceDIte]
              exact (castDeltaHom_heq _ _ _).trans (castDeltaHom_heq _ _ _).symm
        · dsimp [srepContractVal, srepContractChain, simpProd, stdSimplex, srepSimp, srep, simpToDiagram, DeltaHom.comp]
          by_cases hk : (p.1.toFun (α.toFun ⟨k, Nat.lt_succ_self k⟩)).1 = 0
          · by_cases hn : (p.1.toFun ⟨n, Nat.lt_succ_self n⟩).1 = 0
            · simp only [hk, hn, ↓reduceDIte]
              exact (castDeltaHom_heq _ _ _).trans
                (deltaHom_comp_heq (if_pos hk) (if_pos hn) rfl
                  (castDeltaHom_heq _ _ _) (castDeltaHom_heq _ _ _)).symm
            · simp only [hk, hn, ↓reduceDIte]
              let f := DeltaHom.comp p.2.val
                (p.2.chain.arr (α.toFun ⟨k, Nat.lt_succ_self k⟩) ⟨n, Nat.lt_succ_self n⟩
                  (Nat.le_of_lt_succ (α.toFun ⟨k, Nat.lt_succ_self k⟩).2))
              exact (castDeltaHom_heq _ _ f).trans
                (deltaHom_comp_heq (if_pos hk) (if_neg hn) rfl
                  (castDeltaHom_heq _ _ (DeltaHom.id m)) (castDeltaHom_heq _ _ f)).symm
          · have hn : ¬ ((p.1.toFun ⟨n, Nat.lt_succ_self n⟩).1 = 0) := by
              have hm := p.1.monotone (α.toFun ⟨k, Nat.lt_succ_self k⟩) ⟨n, Nat.lt_succ_self n⟩
                (Nat.le_of_lt_succ (α.toFun ⟨k, Nat.lt_succ_self k⟩).2)
              omega
            simp only [hk, hn, ↓reduceDIte]
            exact (castDeltaHom_heq _ _ _).trans
              (deltaHom_comp_heq (if_neg hk) (if_neg hn) rfl
                (castDeltaHom_heq _ _ (DeltaHom.id m)) (castDeltaHom_heq _ _ (DeltaHom.id m))).symm }
  atZero := fun n s => by
    apply srepSimplex_ext
    · apply revNerve_ext
      · intro k; rfl
      · intro a c hac
        dsimp [srepContractChain, constZero]
        exact castDeltaHom_heq _ _ _
    · dsimp [srepContractVal, constZero]
      exact castDeltaHom_heq _ _ _
  atOne := fun n s => by
    apply srepSimplex_ext
    · apply revNerve_ext
      · intro k; rfl
      · intro a c hac
        dsimp [srepContractChain, constOne, constRevNerve, SimpMap.comp, constTermMap]
        exact castDeltaHom_heq _ _ _
    · dsimp [srepContractVal, constOne, SimpMap.comp, constTermMap]
      exact castDeltaHom_heq _ _ _

private theorem lastVertexMap_stdSimplex_homotopyEquiv (m : Nat) :
    IsSimpHomotopyEquiv (lastVertexMap (stdSimplex m)) :=
  ⟨constTermMap m,
    Or.inr ⟨srepStdSimplexContract m⟩,
    Or.inr ⟨stdSimplexContract m⟩⟩

-- ============================================================================
-- Section 6: Part 5 — Global π_0 bijection for every simplicial set X
-- ============================================================================

/-- Embed a `0`-simplex `v ∈ X_0` as the `0`-simplex `([0], v)` in `srepSimp X`. -/
private def srepVertex (X : SimpSet) (v : X.obj 0) : (srepSimp X).obj 0 where
  chain := constRevNerve 0 0
  val := v

/-- Build a `1`-simplex in `Ñ(Δ^op)_1` from a single morphism `α : [m0] → [m1]`. -/
private def edgeRevNerve {m0 m1 : Nat} (α : DeltaHom m0 m1) : RevNerve deltaOpCat 1 where
  v := fun k => if k.1 = 0 then m0 else m1
  arr := fun a b hab =>
    if ha : a.1 = 0 then
      if hb : b.1 = 0 then
        castDeltaHom (if_pos ha).symm (if_pos hb).symm (DeltaHom.id m0)
      else
        castDeltaHom (if_pos ha).symm (if_neg hb).symm α
    else
      have hb : ¬ (b.1 = 0) := by omega
      castDeltaHom (if_neg ha).symm (if_neg hb).symm (DeltaHom.id m1)
  arr_refl := fun a => by
    apply eq_of_heq
    by_cases ha : a.1 = 0
    · simp only [ha, ↓reduceDIte]
      exact (castDeltaHom_heq _ _ _).trans (deltaHom_id_heq (if_pos ha).symm)
    · simp only [ha, ↓reduceDIte]
      exact (castDeltaHom_heq _ _ _).trans (deltaHom_id_heq (if_neg ha).symm)
  arr_trans := fun a b c hab hbc => by
    apply eq_of_heq
    by_cases ha : a.1 = 0
    · by_cases hb : b.1 = 0
      · by_cases hc : c.1 = 0
        · simp only [ha, hb, hc, ↓reduceDIte]
          exact (deltaHom_comp_heq (if_pos ha) (if_pos hb) (if_pos hc)
              (castDeltaHom_heq _ _ _) (castDeltaHom_heq _ _ _)).trans
            (castDeltaHom_heq _ _ _).symm
        · simp only [ha, hb, hc, ↓reduceDIte]
          exact (deltaHom_comp_heq (if_pos ha) (if_pos hb) (if_neg hc)
              (castDeltaHom_heq _ _ _) (castDeltaHom_heq _ _ _)).trans
            (castDeltaHom_heq _ _ _).symm
      · have hc : ¬ (c.1 = 0) := by omega
        simp only [ha, hb, hc, ↓reduceDIte]
        exact (deltaHom_comp_heq (if_pos ha) (if_neg hb) (if_neg hc)
            (castDeltaHom_heq _ _ _) (castDeltaHom_heq _ _ _)).trans
          (castDeltaHom_heq _ _ _).symm
    · have hb : ¬ (b.1 = 0) := by omega
      have hc : ¬ (c.1 = 0) := by omega
      simp only [ha, hb, ↓reduceDIte]
      exact (deltaHom_comp_heq (if_neg ha) (if_neg hb) (if_neg hc)
          (castDeltaHom_heq _ _ _) (castDeltaHom_heq _ _ _)).trans
        (castDeltaHom_heq _ _ _).symm

/-- Any two `0`-chains in `Ñ(Δ^op)_0` with the same vertex `m` are equal. -/
private theorem revNerve_zero_eq (σ : RevNerve deltaOpCat 0) :
    σ = constRevNerve (σ.v ⟨0, by decide⟩) 0 := by
  apply revNerve_ext
  · intro k
    have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.2; omega)
    subst hk; rfl
  · intro a b _
    have ha : a = ⟨0, by decide⟩ := Fin.ext (by have := a.2; omega)
    have hb : b = ⟨0, by decide⟩ := Fin.ext (by have := b.2; omega)
    subst ha; subst hb
    exact heq_of_eq (σ.arr_refl ⟨0, by decide⟩)

/-- Inverse map `π_0(X) → π_0(srepSimp X)` sending `[v] ↦ [([0], v)]`. -/
private def pi0Inv (X : SimpSet) : Pi0 X → Pi0 (srepSimp X) :=
  Quot.lift (fun v => Quot.mk (EdgeRel (srepSimp X)) (srepVertex X v)) (fun u v h => by
    rcases h with ⟨e, h1, h2⟩
    let mid : (srepSimp X).obj 0 := { chain := constRevNerve 1 0, val := e }
    let tau0 : (srepSimp X).obj 1 :=
      { chain := edgeRevNerve (coface 0 ⟨1, by decide⟩), val := e }
    let tau1 : (srepSimp X).obj 1 :=
      { chain := edgeRevNerve (coface 0 ⟨0, by decide⟩), val := e }
    have hstep0 : EdgeRel (srepSimp X) (srepVertex X u) mid := by
      refine ⟨tau0, ?_, ?_⟩
      · apply srepSimplex_ext
        · apply revNerve_ext
          · intro k; have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.2; omega); subst hk; rfl
          · intro a b _
            have ha : a = ⟨0, by decide⟩ := Fin.ext (by have := a.2; omega)
            have hb : b = ⟨0, by decide⟩ := Fin.ext (by have := b.2; omega)
            subst ha; subst hb; rfl
        · dsimp [srepSimp, srep, simpToDiagram, tau0, edgeRevNerve, srepVertex, coface]
          exact heq_of_eq h1
      · apply srepSimplex_ext
        · apply revNerve_ext
          · intro k; have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.2; omega); subst hk; rfl
          · intro a b _
            have ha : a = ⟨0, by decide⟩ := Fin.ext (by have := a.2; omega)
            have hb : b = ⟨0, by decide⟩ := Fin.ext (by have := b.2; omega)
            subst ha; subst hb; rfl
        · dsimp [srepSimp, srep, simpToDiagram, tau0, edgeRevNerve, mid, coface]
          exact heq_of_eq (X.map_id e)
    have hstep1 : EdgeRel (srepSimp X) (srepVertex X v) mid := by
      refine ⟨tau1, ?_, ?_⟩
      · apply srepSimplex_ext
        · apply revNerve_ext
          · intro k; have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.2; omega); subst hk; rfl
          · intro a b _
            have ha : a = ⟨0, by decide⟩ := Fin.ext (by have := a.2; omega)
            have hb : b = ⟨0, by decide⟩ := Fin.ext (by have := b.2; omega)
            subst ha; subst hb; rfl
        · dsimp [srepSimp, srep, simpToDiagram, tau1, edgeRevNerve, srepVertex, coface]
          exact heq_of_eq h2
      · apply srepSimplex_ext
        · apply revNerve_ext
          · intro k; have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.2; omega); subst hk; rfl
          · intro a b _
            have ha : a = ⟨0, by decide⟩ := Fin.ext (by have := a.2; omega)
            have hb : b = ⟨0, by decide⟩ := Fin.ext (by have := b.2; omega)
            subst ha; subst hb; rfl
        · dsimp [srepSimp, srep, simpToDiagram, tau1, edgeRevNerve, mid, coface]
          exact heq_of_eq (X.map_id e)
    exact (Quot.sound hstep0).trans (Quot.sound hstep1).symm)

private theorem pi0_left_inv (X : SimpSet) (a : Pi0 (srepSimp X)) :
    pi0Inv X (pi0Map (lastVertexMap X) a) = a := by
  induction a using Quot.ind with
  | _ s =>
  dsimp [pi0Inv, pi0Map]
  rw [lastVertexMap_zero X s]
  let m := s.chain.v ⟨0, by decide⟩
  let tau : (srepSimp X).obj 1 :=
    { chain := edgeRevNerve (lastVertexHom0 m), val := s.val }
  have hrel : EdgeRel (srepSimp X) (srepVertex X (X.map (lastVertexHom0 m) s.val)) s := by
    refine ⟨tau, ?_, ?_⟩
    · apply srepSimplex_ext
      · apply revNerve_ext
        · intro k; have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.2; omega); subst hk; rfl
        · intro a b _
          have ha : a = ⟨0, by decide⟩ := Fin.ext (by have := a.2; omega)
          have hb : b = ⟨0, by decide⟩ := Fin.ext (by have := b.2; omega)
          subst ha; subst hb; rfl
      · dsimp [srepSimp, srep, simpToDiagram, tau, edgeRevNerve, srepVertex, coface]
        exact HEq.rfl
    · apply srepSimplex_ext
      · calc (tau.chain.reind (coface 0 ⟨0, by decide⟩))
            = constRevNerve m 0 := by
                apply revNerve_ext
                · intro k; have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.2; omega); subst hk; rfl
                · intro a b _
                  have ha : a = ⟨0, by decide⟩ := Fin.ext (by have := a.2; omega)
                  have hb : b = ⟨0, by decide⟩ := Fin.ext (by have := b.2; omega)
                  subst ha; subst hb; rfl
          _ = s.chain := (revNerve_zero_eq s.chain).symm
      · dsimp [srepSimp, srep, simpToDiagram, tau, edgeRevNerve, coface]
        exact heq_of_eq (X.map_id s.val)
  exact Quot.sound hrel

private theorem pi0_right_inv (X : SimpSet) (y : Pi0 X) :
    pi0Map (lastVertexMap X) (pi0Inv X y) = y := by
  induction y using Quot.ind with
  | _ v =>
  dsimp [pi0Map, pi0Inv]
  rw [lastVertexMap_zero X (srepVertex X v)]
  have hid : lastVertexHom0 0 = DeltaHom.id 0 := by
    apply deltaHom_ext
    intro k
    have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.2; omega)
    subst hk; rfl
  dsimp [srepVertex, constRevNerve]
  rw [hid, X.map_id]

private theorem pi0_bijective (X : SimpSet) :
    (∀ a b : Pi0 (srepSimp X),
      pi0Map (lastVertexMap X) a = pi0Map (lastVertexMap X) b → a = b) ∧
    (∀ y : Pi0 X, ∃ a : Pi0 (srepSimp X), pi0Map (lastVertexMap X) a = y) := by
  constructor
  · intro a b h
    calc a = pi0Inv X (pi0Map (lastVertexMap X) a) := (pi0_left_inv X a).symm
         _ = pi0Inv X (pi0Map (lastVertexMap X) b) := congrArg (pi0Inv X) h
         _ = b := pi0_left_inv X b
  · intro y
    exact ⟨pi0Inv X y, pi0_right_inv X y⟩

-- ============================================================================
-- Final Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_27232.main :=
  ⟨dugger_srep_formulas,
   fun f n s => lastVertexMap_natural f n s,
   lastVertexMap_zero,
   no_natural_section,
   lastVertexMap_stdSimplex_homotopyEquiv,
   pi0_bijective⟩
