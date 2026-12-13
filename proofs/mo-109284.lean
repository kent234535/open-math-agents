import OMAStatements.S_mo_109284

open OMA.S_mo_109284

namespace OMA.P_mo_109284

private lemma sign_flip_val (s : Sign) : s.flip.val = -s.val := by
  cases s <;> rfl

private lemma single_crossing_diff1 (c : Crossing) :
    (if sameComp true c.s1 c.s2 then c.sign.val else 0) -
    (if sameComp false c.s1 c.s2 then c.sign.val else 0) =
    match c.s1, c.s2 with
    | Strand.p1, Strand.p2 => c.sign.val
    | Strand.p2, Strand.p1 => c.sign.val
    | _, _ => 0 := by
  cases c with
  | mk s1 s2 sg =>
    cases s1 <;> cases s2 <;> simp [sameComp]

private lemma single_crossing_diff2 (c : Crossing) :
    (if sameComp false c.s1 c.s2 then c.sign.val else 0) -
    (if sameComp true c.s1 c.s2 then
      unorientedFactor c.s1 * unorientedFactor c.s2 * c.sign.val else 0) =
    match c.s1, c.s2 with
    | Strand.p1, Strand.p2 => c.sign.val
    | Strand.p2, Strand.p1 => c.sign.val
    | _, _ => 0 := by
  cases c with
  | mk s1 s2 sg =>
    cases s1 <;> cases s2 <;> simp [sameComp, unorientedFactor]

private lemma othersSelfWrithe_true_false_sub_false_false (cs : List Crossing) :
    othersSelfWrithe true false cs - othersSelfWrithe false false cs = interArcWrithe cs := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    dsimp [othersSelfWrithe, interArcWrithe] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    have hc := single_crossing_diff1 c
    have hlin : ∀ a b x y : Int, (a + x) - (b + y) = (a - b) + (x - y) := by omega
    rw [hlin, hc, ih]; rfl

private lemma othersSelfWrithe_false_false_sub_true_true (cs : List Crossing) :
    othersSelfWrithe false false cs - othersSelfWrithe true true cs = interArcWrithe cs := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    dsimp [othersSelfWrithe, interArcWrithe] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    have hc := single_crossing_diff2 c
    have hlin : ∀ a b x y : Int, (a + x) - (b + y) = (a - b) + (x - y) := by omega
    rw [hlin, hc, ih]; rfl

private lemma linear_dependence (D : FocusedLink) :
    selfWrithe D + selfWrithe D.flipCenter = 2 * meanWrithe D ∧
    (D.isSelf = true →
      meanWrithe D - orientedSmoothWrithe D = interArcWrithe D.others ∧
      orientedSmoothWrithe D - unorientedSmoothWrithe D = interArcWrithe D.others) ∧
    (D.isSelf = false →
      orientedSmoothWrithe D - meanWrithe D = interArcWrithe D.others ∧
      meanWrithe D - unorientedSmoothWrithe D = interArcWrithe D.others) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [selfWrithe, FocusedLink.flipCenter, meanWrithe]
    rw [sign_flip_val]
    cases D.isSelf <;> simp <;> omega
  · intro hself
    dsimp [meanWrithe, orientedSmoothWrithe, unorientedSmoothWrithe]
    rw [hself]
    exact ⟨othersSelfWrithe_true_false_sub_false_false D.others,
           othersSelfWrithe_false_false_sub_true_true D.others⟩
  · intro hlink
    dsimp [meanWrithe, orientedSmoothWrithe, unorientedSmoothWrithe]
    rw [hlink]
    exact ⟨othersSelfWrithe_true_false_sub_false_false D.others,
           othersSelfWrithe_false_false_sub_true_true D.others⟩

private lemma othersSelfWrithe_mirror (sameP12 revP2 : Bool) (cs : List Crossing) :
    othersSelfWrithe sameP12 revP2 (cs.map (fun c => { c with sign := c.sign.flip })) =
      -othersSelfWrithe sameP12 revP2 cs := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    dsimp [othersSelfWrithe] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    have hhead : (if sameComp sameP12 c.s1 c.s2 then
        if revP2 then unorientedFactor c.s1 * unorientedFactor c.s2 * c.sign.flip.val
        else c.sign.flip.val
      else 0) =
      -(if sameComp sameP12 c.s1 c.s2 then
        if revP2 then unorientedFactor c.s1 * unorientedFactor c.s2 * c.sign.val
        else c.sign.val
      else 0) := by
      rw [sign_flip_val]
      cases sameComp sameP12 c.s1 c.s2 <;> cases revP2 <;> simp [Int.mul_neg]
    omega

private lemma interArcWrithe_mirror (cs : List Crossing) :
    interArcWrithe (cs.map (fun c => { c with sign := c.sign.flip })) = -interArcWrithe cs := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    dsimp [interArcWrithe] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    cases c with
    | mk s1 s2 sg =>
      cases s1 <;> cases s2 <;> dsimp only <;> (try rw [sign_flip_val]) <;> omega

private lemma mirror_and_flip (D : FocusedLink) :
    interArcWrithe D.flipCenter.others = interArcWrithe D.others ∧
    selfWrithe D.mirror = -selfWrithe D ∧
    meanWrithe D.mirror = -meanWrithe D ∧
    orientedSmoothWrithe D.mirror = -orientedSmoothWrithe D ∧
    unorientedSmoothWrithe D.mirror = -unorientedSmoothWrithe D ∧
    interArcWrithe D.mirror.others = -interArcWrithe D.others := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [selfWrithe, FocusedLink.mirror]
    rw [sign_flip_val, othersSelfWrithe_mirror]
    cases D.isSelf <;> simp <;> omega
  · dsimp [meanWrithe, FocusedLink.mirror]
    exact othersSelfWrithe_mirror D.isSelf false D.others
  · dsimp [orientedSmoothWrithe, FocusedLink.mirror]
    exact othersSelfWrithe_mirror (!D.isSelf) false D.others
  · dsimp [unorientedSmoothWrithe, FocusedLink.mirror]
    exact othersSelfWrithe_mirror true true D.others
  · dsimp [FocusedLink.mirror]
    exact interArcWrithe_mirror D.others

private lemma interArcWrithe_append (cs extra : List Crossing) :
    interArcWrithe (cs ++ extra) = interArcWrithe cs + interArcWrithe extra := by
  induction cs with
  | nil =>
    dsimp [interArcWrithe]
    simp only [List.map_nil, List.sum_nil]
    omega
  | cons c t ih =>
    dsimp [interArcWrithe] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma disjoint_invariance (cs extra : List Crossing)
    (hextra : ∀ c, c ∈ extra → isDisjointCrossing c = true) :
    interArcWrithe (cs ++ extra) = interArcWrithe cs := by
  rw [interArcWrithe_append]
  have h0 : interArcWrithe extra = 0 := by
    induction extra with
    | nil => rfl
    | cons c t ih =>
      have hc := hextra c (List.Mem.head t)
      have ht := ih (fun x hx => hextra x (List.Mem.tail c hx))
      dsimp [interArcWrithe] at ht ⊢
      simp only [List.map_cons, List.sum_cons]
      cases c with
      | mk s1 s2 sg =>
        cases s1 <;> cases s2 <;> simp [isDisjointCrossing] at hc <;> dsimp only <;> omega
  omega

private lemma reidemeister1_vanishing (D : FocusedLink)
    (hno : ∀ c, c ∈ D.others → ¬((c.s1 = Strand.p1 ∧ c.s2 = Strand.p2) ∨
                                  (c.s1 = Strand.p2 ∧ c.s2 = Strand.p1))) :
    interArcWrithe D.others = 0 ∧
    meanWrithe D = orientedSmoothWrithe D ∧
    orientedSmoothWrithe D = unorientedSmoothWrithe D := by
  have h0 : interArcWrithe D.others = 0 := by
    have hgen : ∀ (L : List Crossing),
        (∀ c, c ∈ L → ¬((c.s1 = Strand.p1 ∧ c.s2 = Strand.p2) ∨
                        (c.s1 = Strand.p2 ∧ c.s2 = Strand.p1))) →
        interArcWrithe L = 0 := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons c t ih =>
        intro hL
        have hc := hL c (List.Mem.head t)
        have ht := ih (fun x hx => hL x (List.Mem.tail c hx))
        dsimp [interArcWrithe] at ht ⊢
        simp only [List.map_cons, List.sum_cons]
        cases c with
        | mk s1 s2 sg =>
          cases s1 <;> cases s2
          · dsimp only; omega
          · exact absurd (Or.inl ⟨rfl, rfl⟩) hc
          · dsimp only; omega
          · exact absurd (Or.inr ⟨rfl, rfl⟩) hc
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
    exact hgen D.others hno
  have hld := linear_dependence D
  cases hself : D.isSelf with
  | true =>
    have ⟨h1, h2⟩ := hld.2.1 hself
    omega
  | false =>
    have ⟨h1, h2⟩ := hld.2.2 hself
    omega

private lemma reidemeister2_pairing (s : Sign) (ext : List Crossing) :
    let c1 : FocusedLink := ⟨true, s, [⟨Strand.p1, Strand.p2, s.flip⟩]⟩
    let c2 : FocusedLink := ⟨true, s.flip, [⟨Strand.p1, Strand.p2, s⟩]⟩
    let l1 : FocusedLink := ⟨false, s, ⟨Strand.p1, Strand.p2, s.flip⟩ :: ext⟩
    let l2 : FocusedLink := ⟨false, s.flip, ⟨Strand.p1, Strand.p2, s⟩ :: ext⟩
    interArcWrithe c1.others + interArcWrithe c2.others = 0 ∧
    l1.sign0.val * (interArcWrithe l1.others + l1.sign0.val) +
    l2.sign0.val * (interArcWrithe l2.others + l2.sign0.val) = 0 := by
  dsimp only [interArcWrithe]
  cases s <;> simp [Sign.val, Sign.flip] <;> omega

private lemma concrete_examples :
    selfWrithe posTrefoil = 3 ∧
    selfWrithe posTrefoil.flipCenter = 1 ∧
    meanWrithe posTrefoil = 2 ∧
    orientedSmoothWrithe posTrefoil = 0 ∧
    unorientedSmoothWrithe posTrefoil = -2 ∧
    interArcWrithe posTrefoil.others = 2 ∧
    selfWrithe negHopfLink = 0 ∧
    selfWrithe negHopfLink.flipCenter = 0 ∧
    meanWrithe negHopfLink = 0 ∧
    orientedSmoothWrithe negHopfLink = -1 ∧
    unorientedSmoothWrithe negHopfLink = 1 ∧
    interArcWrithe negHopfLink.others = -1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end OMA.P_mo_109284

open OMA.P_mo_109284 in
theorem OMA.solution : type_of% @OMA.S_mo_109284.main :=
  ⟨linear_dependence, mirror_and_flip, disjoint_invariance,
   reidemeister1_vanishing, reidemeister2_pairing, concrete_examples⟩
