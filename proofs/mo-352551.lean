import OMAStatements.S_mo_352551

namespace OMA.S_mo_352551

/-! ### Part 1: Exact Group-Theoretic Criterion -/

private theorem g_inv_one (G : GroupData) : G.inv G.one = G.one := by
  have h := G.mul_one (G.inv G.one)
  rw [G.inv_mul] at h
  exact h.symm

private theorem g_inv_inv (G : GroupData) (a : G.carrier) : G.inv (G.inv a) = a := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.inv (G.inv a) := by
    rw [G.inv_mul, G.mul_one]
  rw [← G.mul_assoc, G.inv_mul, G.one_mul] at h1
  exact h1.symm

private theorem g_inv_mul (G : GroupData) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.inv_mul, G.one_mul, G.inv_mul]
  have h2 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul (G.mul a b) (G.inv (G.mul a b))) =
      G.mul (G.inv b) (G.inv a) := by
    rw [G.mul_inv, G.mul_one]
  rw [← G.mul_assoc, h1, G.one_mul] at h2
  exact h2

private theorem w1_inv (G : GroupData) (w1 : OrientHom G) (a : G.carrier) :
    w1.toFun (G.inv a) = w1.toFun a := by
  have h := w1.map_mul (G.inv a) a
  rw [G.inv_mul, w1.map_one] at h
  cases h1 : w1.toFun (G.inv a) <;> cases h2 : w1.toFun a <;> simp [h1, h2] at h ⊢

private theorem inNC_w1_false (G : GroupData) (w1 : OrientHom G) (l : G.carrier)
    (hl : w1.toFun l = true) :
    ∀ a : G.carrier, InNormalClosure G (G.mul l l) a → w1.toFun a = false := by
  intro a ha
  induction ha with
  | one => exact w1.map_one
  | conj_pos x =>
    rw [w1.map_mul, w1.map_mul, w1.map_mul, w1_inv, hl]
    cases w1.toFun x <;> rfl
  | conj_neg x =>
    rw [w1.map_mul, w1.map_mul, w1_inv, w1_inv, w1.map_mul, hl]
    cases w1.toFun x <;> rfl
  | mul _ _ iha ihb =>
    rw [w1.map_mul, iha, ihb]
    rfl

private theorem inNC_H_to_G (G : GroupData) (w1 : OrientHom G) (l : G.carrier)
    (hl : w1.toFun l = true) :
    let H := kerSubgroup G w1
    let l2 : H.carrier := ⟨G.mul l l, by rw [w1.map_mul, hl]; rfl⟩
    ∀ h : H.carrier, InNormalClosure H l2 h → InNormalClosure G (G.mul l l) h.1 := by
  intro H l2 h hh
  induction hh with
  | one => exact InNormalClosure.one
  | conj_pos x => exact InNormalClosure.conj_pos x.1
  | conj_neg x => exact InNormalClosure.conj_neg x.1
  | mul _ _ iha ihb => exact InNormalClosure.mul iha ihb

private theorem conj_pos_shift (G : GroupData) (x l : G.carrier) :
    G.mul (G.mul (G.mul x l) (G.mul l l)) (G.inv (G.mul x l)) =
    G.mul (G.mul x (G.mul l l)) (G.inv x) := by
  rw [g_inv_mul]
  calc
    G.mul (G.mul (G.mul x l) (G.mul l l)) (G.mul (G.inv l) (G.inv x))
      = G.mul (G.mul x (G.mul l (G.mul l l))) (G.mul (G.inv l) (G.inv x)) := by
          rw [G.mul_assoc x l (G.mul l l)]
    _ = G.mul (G.mul (G.mul x (G.mul (G.mul l l) l)) (G.inv l)) (G.inv x) := by
          rw [← G.mul_assoc l l l, ← G.mul_assoc]
    _ = G.mul (G.mul x (G.mul (G.mul l l) (G.mul l (G.inv l)))) (G.inv x) := by
          rw [G.mul_assoc x (G.mul (G.mul l l) l) (G.inv l),
              G.mul_assoc (G.mul l l) l (G.inv l)]
    _ = G.mul (G.mul x (G.mul l l)) (G.inv x) := by
          rw [G.mul_inv, G.mul_one]

private theorem conj_neg_shift (G : GroupData) (x l : G.carrier) :
    G.mul (G.mul (G.mul x l) (G.inv (G.mul l l))) (G.inv (G.mul x l)) =
    G.mul (G.mul x (G.inv (G.mul l l))) (G.inv x) := by
  rw [g_inv_mul G l l, g_inv_mul G x l]
  calc
    G.mul (G.mul (G.mul x l) (G.mul (G.inv l) (G.inv l))) (G.mul (G.inv l) (G.inv x))
      = G.mul (G.mul x (G.mul l (G.mul (G.inv l) (G.inv l)))) (G.mul (G.inv l) (G.inv x)) := by
          rw [G.mul_assoc x l _]
    _ = G.mul (G.mul x (G.inv l)) (G.mul (G.inv l) (G.inv x)) := by
          rw [← G.mul_assoc l (G.inv l) (G.inv l), G.mul_inv, G.one_mul]
    _ = G.mul (G.mul x (G.mul (G.inv l) (G.inv l))) (G.inv x) := by
          rw [← G.mul_assoc, G.mul_assoc x (G.inv l) (G.inv l)]

private theorem inNC_G_to_H (G : GroupData) (w1 : OrientHom G) (l : G.carrier)
    (hl : w1.toFun l = true) :
    let H := kerSubgroup G w1
    let l2 : H.carrier := ⟨G.mul l l, by rw [w1.map_mul, hl]; rfl⟩
    ∀ a : G.carrier, InNormalClosure G (G.mul l l) a →
      ∀ ha : w1.toFun a = false, InNormalClosure H l2 ⟨a, ha⟩ := by
  intro H l2 a hG
  induction hG with
  | one =>
    intro ha
    have heq : (⟨G.one, ha⟩ : H.carrier) = H.one := Subtype.ext rfl
    rw [heq]
    exact InNormalClosure.one
  | conj_pos x =>
    intro ha
    cases hx : w1.toFun x
    · let xH : H.carrier := ⟨x, hx⟩
      have heq : (⟨G.mul (G.mul x (G.mul l l)) (G.inv x), ha⟩ : H.carrier) =
          H.mul (H.mul xH l2) (H.inv xH) := Subtype.ext rfl
      rw [heq]
      exact InNormalClosure.conj_pos xH
    · let xl : H.carrier := ⟨G.mul x l, by rw [w1.map_mul, hx, hl]; rfl⟩
      have heq : (⟨G.mul (G.mul x (G.mul l l)) (G.inv x), ha⟩ : H.carrier) =
          H.mul (H.mul xl l2) (H.inv xl) :=
        Subtype.ext (conj_pos_shift G x l).symm
      rw [heq]
      exact InNormalClosure.conj_pos xl
  | conj_neg x =>
    intro ha
    cases hx : w1.toFun x
    · let xH : H.carrier := ⟨x, hx⟩
      have heq : (⟨G.mul (G.mul x (G.inv (G.mul l l))) (G.inv x), ha⟩ : H.carrier) =
          H.mul (H.mul xH (H.inv l2)) (H.inv xH) := Subtype.ext rfl
      rw [heq]
      exact InNormalClosure.conj_neg xH
    · let xl : H.carrier := ⟨G.mul x l, by rw [w1.map_mul, hx, hl]; rfl⟩
      have heq : (⟨G.mul (G.mul x (G.inv (G.mul l l))) (G.inv x), ha⟩ : H.carrier) =
          H.mul (H.mul xl (H.inv l2)) (H.inv xl) :=
        Subtype.ext (conj_neg_shift G x l).symm
      rw [heq]
      exact InNormalClosure.conj_neg xl
  | mul ha' hb' iha ihb =>
    intro hab
    have ha0 : w1.toFun _ = false := inNC_w1_false G w1 l hl _ ha'
    have hb0 : w1.toFun _ = false := inNC_w1_false G w1 l hl _ hb'
    have heq : (⟨G.mul _ _, hab⟩ : H.carrier) = H.mul ⟨_, ha0⟩ ⟨_, hb0⟩ := Subtype.ext rfl
    rw [heq]
    exact InNormalClosure.mul (iha ha0) (ihb hb0)

private theorem inNC_inv (G : GroupData) (g : G.carrier) :
    ∀ a : G.carrier, InNormalClosure G g a → InNormalClosure G g (G.inv a) := by
  intro a ha
  induction ha with
  | one =>
    rw [g_inv_one]
    exact InNormalClosure.one
  | conj_pos x =>
    rw [g_inv_mul, g_inv_inv, g_inv_mul, ← G.mul_assoc]
    exact InNormalClosure.conj_neg x
  | conj_neg x =>
    rw [g_inv_mul, g_inv_inv, g_inv_mul, g_inv_inv, ← G.mul_assoc]
    exact InNormalClosure.conj_pos x
  | mul _ _ iha ihb =>
    rw [g_inv_mul]
    exact InNormalClosure.mul ihb iha

private theorem normQuotRel_refl (G : GroupData) (g a : G.carrier) :
    NormQuotRel G g a a := by
  dsimp only [NormQuotRel]
  rw [G.inv_mul]
  exact InNormalClosure.one

private theorem normQuotRel_symm (G : GroupData) (g : G.carrier) {a b : G.carrier}
    (h : NormQuotRel G g a b) : NormQuotRel G g b a := by
  dsimp only [NormQuotRel] at h ⊢
  have h1 := inNC_inv G g _ h
  rw [g_inv_mul, g_inv_inv] at h1
  exact h1

private theorem normQuotRel_trans (G : GroupData) (g : G.carrier) {a b c : G.carrier}
    (hab : NormQuotRel G g a b) (hbc : NormQuotRel G g b c) :
    NormQuotRel G g a c := by
  dsimp only [NormQuotRel] at hab hbc ⊢
  have hmul := InNormalClosure.mul hbc hab
  have heq : G.mul (G.mul (G.inv c) b) (G.mul (G.inv b) a) = G.mul (G.inv c) a := by
    rw [G.mul_assoc, ← G.mul_assoc b (G.inv b) a, G.mul_inv, G.one_mul]
  rw [heq] at hmul
  exact hmul

private theorem normQuot_exact (G : GroupData) (g a b : G.carrier)
    (h : Quot.mk (NormQuotRel G g) a = Quot.mk (NormQuotRel G g) b) :
    NormQuotRel G g a b := by
  let P : NormQuot G g → Prop :=
    Quot.lift (fun x => NormQuotRel G g a x) (fun x y hxy =>
      propext ⟨fun hax => normQuotRel_trans G g hax hxy,
               fun hay => normQuotRel_trans G g hay (normQuotRel_symm G g hxy)⟩)
  have ha : P (Quot.mk (NormQuotRel G g) a) := normQuotRel_refl G g a
  rw [h] at ha
  exact ha

private theorem pillar1_group_criterion :
    ∀ (G : GroupData) (w1 : OrientHom G) (l : G.carrier) (hl : w1.toFun l = true),
      let H := kerSubgroup G w1
      let l2 : H.carrier := ⟨G.mul l l, by rw [w1.map_mul, hl]; rfl⟩
      (∀ h : H.carrier, InNormalClosure H l2 h ↔ InNormalClosure G (G.mul l l) h.1) ∧
      ∃ (w1Bar : NormQuot G (G.mul l l) → Bool)
        (toKer : NormQuot H l2 → { q : NormQuot G (G.mul l l) // w1Bar q = false }),
        (∀ g : G.carrier, w1Bar (Quot.mk (NormQuotRel G (G.mul l l)) g) = w1.toFun g) ∧
        Function.Injective toKer ∧ Function.Surjective toKer := by
  intro G w1 l hl H l2
  refine ⟨?_, ?_⟩
  · intro h
    exact ⟨inNC_H_to_G G w1 l hl h, fun hG => inNC_G_to_H G w1 l hl h.1 hG h.2⟩
  · let w1Bar : NormQuot G (G.mul l l) → Bool :=
      Quot.lift w1.toFun (fun a b hab => by
        have h0 := inNC_w1_false G w1 l hl _ hab
        rw [w1.map_mul, w1_inv] at h0
        cases h1 : w1.toFun a <;> cases h2 : w1.toFun b <;> simp [h1, h2] at h0 ⊢)
    let toKer : NormQuot H l2 → { q : NormQuot G (G.mul l l) // w1Bar q = false } :=
      Quot.lift (fun h : H.carrier => ⟨Quot.mk (NormQuotRel G (G.mul l l)) h.1, h.2⟩)
        (fun h1 h2 hrel => Subtype.ext (Quot.sound (inNC_H_to_G G w1 l hl _ hrel)))
    refine ⟨w1Bar, toKer, fun _ => rfl, ?_, ?_⟩
    · intro x y hxy
      refine Quot.inductionOn x (fun h1 => Quot.inductionOn y (fun h2 h12 => ?_)) hxy
      have hq : Quot.mk (NormQuotRel G (G.mul l l)) h1.1 =
          Quot.mk (NormQuotRel G (G.mul l l)) h2.1 := congrArg Subtype.val h12
      have hrelG : NormQuotRel G (G.mul l l) h1.1 h2.1 :=
        normQuot_exact G (G.mul l l) h1.1 h2.1 hq
      have hrelH : NormQuotRel H l2 h1 h2 :=
        inNC_G_to_H G w1 l hl (G.mul (G.inv h2.1) h1.1) hrelG
          (by rw [w1.map_mul, w1_inv, h2.2, h1.2]; rfl)
      exact Quot.sound hrelH
    · intro ⟨q, hq⟩
      refine Quot.inductionOn q (fun g hg => ?_) hq
      exact ⟨Quot.mk (NormQuotRel H l2) ⟨g, hg⟩, rfl⟩

/-! ### Part 2: General Path, `Pi1`, and Cellular Homology Lemmas -/

private theorem fin2_eq (x : Fin 2) : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => left; rfl
  | 1 => right; rfl
  | _ + 2 => omega

private theorem fin3_eq (x : Fin 3) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; rfl
  | _ + 3 => omega

private theorem fin4_eq (x : Fin 4) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; left; rfl
  | 3 => right; right; right; rfl
  | _ + 4 => omega

private theorem isPath_append {V E : Nat} {src tgt : Fin E → Fin V}
    {u v w : Fin V} {p q : List (EdgeStep E)}
    (hp : IsPath src tgt u v p) (hq : IsPath src tgt v w q) :
    IsPath src tgt u w (p ++ q) := by
  induction p generalizing u with
  | nil =>
    dsimp only [IsPath] at hp
    rw [hp]
    exact hq
  | cons s rest ih =>
    rcases hp with ⟨hs, hrest⟩
    exact ⟨hs, ih hrest⟩

private theorem isPath_oneVert {E : Nat} (src tgt : Fin E → Fin 1)
    (w : List (EdgeStep E)) :
    IsPath src tgt ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    refine ⟨?_, ?_⟩
    · apply Fin.ext
      have h := (stepStart src tgt s).isLt
      omega
    · have hend : stepEnd src tgt s = ⟨0, Nat.zero_lt_one⟩ := by
        apply Fin.ext
        have h := (stepEnd src tgt s).isLt
        omega
      rw [hend]
      exact ih

private theorem wordEdgeCoeff_append {E : Nat} (w₁ w₂ : List (EdgeStep E)) (e : Fin E) :
    wordEdgeCoeff (w₁ ++ w₂) e = wordEdgeCoeff w₁ e + wordEdgeCoeff w₂ e := by
  have hfold : ∀ (l : List (EdgeStep E)) (acc : Int),
      l.foldl (fun a s => a + if s.1 = e then (if s.2 then 1 else -1) else 0) acc =
      acc + l.foldl (fun a s => a + if s.1 = e then (if s.2 then 1 else -1) else 0) 0 := by
    intro l
    induction l with
    | nil => intro acc; dsimp only [List.foldl]; omega
    | cons s xs ih =>
      intro acc
      dsimp only [List.foldl]
      rw [ih, ih (0 + if s.1 = e then (if s.2 then 1 else -1) else 0)]
      omega
  dsimp only [wordEdgeCoeff]
  rw [List.foldl_append, hfold]

private theorem wordEdgeCoeff_repeat {E : Nat} (u : List (EdgeStep E)) (m : Nat) (e : Fin E) :
    wordEdgeCoeff (repeatWord u m) e = (m : Int) * wordEdgeCoeff u e := by
  induction m with
  | zero =>
    dsimp only [repeatWord, wordEdgeCoeff, List.foldl]
    omega
  | succ m ih =>
    dsimp only [repeatWord]
    rw [wordEdgeCoeff_append, ih]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul, Int.add_comm]

private theorem pi1_oneVert_cancel {X : Oriented2Complex}
    (v0 : Fin X.numVerts)
    (mk : List (EdgeStep X.numEdges) → Pi1 X v0)
    (hmk : ∀ w, ∃ hw, mk w = Quot.mk (LoopStep X v0) ⟨w, hw⟩)
    (pre suf : List (EdgeStep X.numEdges)) (e : Fin X.numEdges) (b : Bool) :
    mk (pre ++ (e, b) :: (e, !b) :: suf) = mk (pre ++ suf) := by
  rcases hmk (pre ++ (e, b) :: (e, !b) :: suf) with ⟨h1, hm1⟩
  rcases hmk (pre ++ suf) with ⟨h2, hm2⟩
  rw [hm1, hm2]
  exact Quot.sound (LoopStep.cancel pre suf e b h1 h2)

private theorem pi1_oneVert_face {X : Oriented2Complex}
    (v0 : Fin X.numVerts)
    (mk : List (EdgeStep X.numEdges) → Pi1 X v0)
    (hmk : ∀ w, ∃ hw, mk w = Quot.mk (LoopStep X v0) ⟨w, hw⟩)
    (pre suf : List (EdgeStep X.numEdges)) (f : Fin X.numFaces) :
    mk (pre ++ X.faceBdry f ++ suf) = mk (pre ++ suf) := by
  rcases hmk (pre ++ X.faceBdry f ++ suf) with ⟨h1, hm1⟩
  rcases hmk (pre ++ suf) with ⟨h2, hm2⟩
  rw [hm1, hm2]
  exact Quot.sound (LoopStep.face pre suf f h1 h2)

private theorem pi1_oneVert_kill_neg_of_pos {X : Oriented2Complex}
    (v0 : Fin X.numVerts)
    (mk : List (EdgeStep X.numEdges) → Pi1 X v0)
    (hmk : ∀ w, ∃ hw, mk w = Quot.mk (LoopStep X v0) ⟨w, hw⟩)
    (e : Fin X.numEdges) (b : Bool)
    (hpos : ∀ pre suf, mk (pre ++ [(e, b)] ++ suf) = mk (pre ++ suf)) :
    ∀ pre suf, mk (pre ++ [(e, !b)] ++ suf) = mk (pre ++ suf) := by
  intro pre suf
  have h1 := hpos pre ((e, !b) :: suf)
  have h2 : mk (pre ++ (e, b) :: (e, !b) :: suf) = mk (pre ++ suf) := by
    rcases hmk (pre ++ (e, b) :: (e, !b) :: suf) with ⟨hp1, hm1⟩
    rcases hmk (pre ++ suf) with ⟨hp2, hm2⟩
    rw [hm1, hm2]
    exact Quot.sound (LoopStep.cancel pre suf e b hp1 hp2)
  have hlist1 : pre ++ [(e, b)] ++ (e, !b) :: suf = pre ++ (e, b) :: (e, !b) :: suf := by
    simp
  have hlist2 : pre ++ [(e, !b)] ++ suf = pre ++ (e, !b) :: suf := by
    simp
  rw [hlist1] at h1
  rw [hlist2, ← h1, h2]

/-! ### Part 3: Positive Baseline (Solid Klein Bottle `M0` and `M0'`) -/

private theorem pillar2_solidKlein :
    let l0 : List (EdgeStep 1) := [(⟨0, Nat.zero_lt_one⟩, true)]
    let M0 := attachDisk solidKleinSpine ⟨0, Nat.zero_lt_one⟩ l0 ⟨rfl, rfl⟩
    let M0' := attachLiftedSingleDisk solidKleinSpine rfl ⟨0, Nat.zero_lt_one⟩ rfl
    IsSimplyConnected M0 ⟨0, Nat.zero_lt_one⟩ ∧ HasTrivialH1 M0 ∧ HasTrivialH2 M0 ∧
    IsSimplyConnected M0' (coverVert solidKleinSpine ⟨0, Nat.zero_lt_one⟩ false) ∧
    HasTrivialH1 M0' ∧ HasTrivialH2 M0' := by
  intro l0 M0 M0'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsSimplyConnected M0 0
    let v0 : Fin M0.numVerts := ⟨0, Nat.zero_lt_one⟩
    let e0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    let mk : List (EdgeStep 1) → Pi1 M0 v0 := fun w =>
      Quot.mk (LoopStep M0 v0) ⟨w, isPath_oneVert M0.src M0.tgt w⟩
    have hmk : ∀ w, ∃ hw, mk w = Quot.mk (LoopStep M0 v0) ⟨w, hw⟩ := fun w => ⟨_, rfl⟩
    have hpos : ∀ pre suf, mk (pre ++ [(e0, true)] ++ suf) = mk (pre ++ suf) := by
      intro pre suf
      exact pi1_oneVert_face v0 mk hmk pre suf ⟨0, Nat.zero_lt_one⟩
    have hneg : ∀ pre suf, mk (pre ++ [(e0, false)] ++ suf) = mk (pre ++ suf) :=
      pi1_oneVert_kill_neg_of_pos v0 mk hmk e0 true hpos
    intro x
    refine Quot.inductionOn x (fun lp => ?_)
    rcases lp with ⟨w, hw⟩
    have hred : mk w = mk [] := by
      clear hw
      induction w with
      | nil => rfl
      | cons s rest ih =>
        rcases s with ⟨e, b⟩
        have he : e = e0 := Fin.ext (by have : e.val < 1 := e.isLt; dsimp only [e0]; omega)
        subst he
        cases b
        · exact (hneg [] rest).trans ih
        · exact (hpos [] rest).trans ih
    exact hred
  · -- HasTrivialH1 M0
    intro c _
    refine ⟨fun _ => c ⟨0, Nat.zero_lt_one⟩, fun e => ?_⟩
    have he : e = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have : e.val < 1 := e.isLt; dsimp only; omega)
    subst he
    simp [bdry2, M0, l0, attachDisk, solidKleinSpine, wordEdgeCoeff, List.finRange]
  · -- HasTrivialH2 M0
    intro b hb f
    have hf : f = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have : f.val < 1 := f.isLt; dsimp only; omega)
    subst hf
    have h0 := hb ⟨0, Nat.zero_lt_one⟩
    simp [bdry2, M0, l0, attachDisk, solidKleinSpine, wordEdgeCoeff, List.finRange] at h0
    exact h0
  · -- IsSimplyConnected M0' 0
    let v0 : Fin M0'.numVerts := coverVert solidKleinSpine ⟨0, Nat.zero_lt_one⟩ false
    let v1 : Fin M0'.numVerts := ⟨1, by decide⟩
    let e0 : Fin 2 := ⟨0, by decide⟩
    let e1 : Fin 2 := ⟨1, by decide⟩
    have hsrc0 : M0'.src e0 = v0 := rfl
    have htgt0 : M0'.tgt e0 = v1 := by decide
    have hsrc1 : M0'.src e1 = v1 := by decide
    have htgt1 : M0'.tgt e1 = v0 := rfl
    have hlen : ∀ (n : Nat) (w : List (EdgeStep 2)), w.length ≤ n →
        (hw : IsPath M0'.src M0'.tgt v0 v0 w) →
        Quot.mk (LoopStep M0' v0) ⟨w, hw⟩ = pi1One M0' v0 := by
      intro n
      induction n with
      | zero =>
        intro w hle hw
        cases w with
        | nil => rfl
        | cons _ _ => simp at hle
      | succ n ih =>
        intro w hle hw
        cases w with
        | nil => rfl
        | cons s1 rest1 =>
          cases rest1 with
          | nil =>
            rcases hw with ⟨hs1, hend1⟩
            dsimp only [IsPath] at hend1
            rcases s1 with ⟨e, b⟩
            rcases fin2_eq e with rfl | rfl <;> cases b
            · exact absurd (congrArg Fin.val hs1) (by decide)
            · exact absurd (congrArg Fin.val hend1) (by decide)
            · exact absurd (congrArg Fin.val hend1) (by decide)
            · exact absurd (congrArg Fin.val hs1) (by decide)
          | cons s2 rest =>
            rcases hw with ⟨hs1, hs2, hrest⟩
            rcases s1 with ⟨a1, b1⟩
            rcases s2 with ⟨a2, b2⟩
            have hrest_le : rest.length ≤ n := by
              simp only [List.length_cons] at hle
              omega
            rcases fin2_eq a1 with rfl | rfl <;> cases b1
            · exfalso; exact absurd (congrArg Fin.val hs1) (by decide)
            · rcases fin2_eq a2 with rfl | rfl <;> cases b2
              · -- (e0, true), (e0, false) -> cancel
                have hrest0 : IsPath M0'.src M0'.tgt v0 v0 rest := hrest
                have hstep : Quot.mk (LoopStep M0' v0) ⟨(e0, true) :: (e0, false) :: rest, ⟨hs1, hs2, hrest⟩⟩ =
                    Quot.mk (LoopStep M0' v0) ⟨rest, hrest0⟩ :=
                  Quot.sound (LoopStep.cancel (X := M0') (v0 := v0) [] rest e0 true ⟨hs1, hs2, hrest⟩ hrest0)
                exact hstep.trans (ih rest hrest_le hrest0)
              · exfalso; exact absurd (congrArg Fin.val hs2) (by decide)
              · exfalso; exact absurd (congrArg Fin.val hs2) (by decide)
              · -- (e0, true), (e1, true) -> face 0
                have hrest0 : IsPath M0'.src M0'.tgt v0 v0 rest := hrest
                have hstep : Quot.mk (LoopStep M0' v0) ⟨(e0, true) :: (e1, true) :: rest, ⟨hs1, hs2, hrest⟩⟩ =
                    Quot.mk (LoopStep M0' v0) ⟨rest, hrest0⟩ :=
                  Quot.sound (LoopStep.face (X := M0') (v0 := v0) [] rest ⟨0, Nat.zero_lt_one⟩ ⟨hs1, hs2, hrest⟩ hrest0)
                exact hstep.trans (ih rest hrest_le hrest0)
            · rcases fin2_eq a2 with rfl | rfl <;> cases b2
              · -- (e1, false), (e0, false) -> insert face 0, cancel twice
                have hrest0 : IsPath M0'.src M0'.tgt v0 v0 rest := hrest
                have hbig : IsPath M0'.src M0'.tgt v0 v0
                    ((e0, true) :: (e1, true) :: (e1, false) :: (e0, false) :: rest) := by
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  · simp [stepStart, hsrc0]
                  · simp [stepStart, stepEnd, htgt0, hsrc1]
                  · simp [stepStart, stepEnd, htgt1]
                  · simp [stepStart, stepEnd, hsrc1, htgt0]
                  · simp [stepEnd, hsrc0]; exact hrest0
                have hmid : IsPath M0'.src M0'.tgt v0 v0 ((e0, true) :: (e0, false) :: rest) := by
                  refine ⟨?_, ?_, ?_⟩
                  · simp [stepStart, hsrc0]
                  · simp [stepStart, stepEnd, htgt0]
                  · simp [stepEnd, hsrc0]; exact hrest0
                have h1 : Quot.mk (LoopStep M0' v0)
                    ⟨(e0, true) :: (e1, true) :: (e1, false) :: (e0, false) :: rest, hbig⟩ =
                    Quot.mk (LoopStep M0' v0) ⟨(e1, false) :: (e0, false) :: rest, ⟨hs1, hs2, hrest⟩⟩ :=
                  Quot.sound (LoopStep.face (X := M0') (v0 := v0) [] ((e1, false) :: (e0, false) :: rest)
                    ⟨0, Nat.zero_lt_one⟩ hbig ⟨hs1, hs2, hrest⟩)
                have h2 : Quot.mk (LoopStep M0' v0)
                    ⟨(e0, true) :: (e1, true) :: (e1, false) :: (e0, false) :: rest, hbig⟩ =
                    Quot.mk (LoopStep M0' v0) ⟨(e0, true) :: (e0, false) :: rest, hmid⟩ :=
                  Quot.sound (LoopStep.cancel (X := M0') (v0 := v0) [(e0, true)] ((e0, false) :: rest) e1 true hbig hmid)
                have h3 : Quot.mk (LoopStep M0' v0) ⟨(e0, true) :: (e0, false) :: rest, hmid⟩ =
                    Quot.mk (LoopStep M0' v0) ⟨rest, hrest0⟩ :=
                  Quot.sound (LoopStep.cancel (X := M0') (v0 := v0) [] rest e0 true hmid hrest0)
                exact (h1.symm.trans (h2.trans h3)).trans (ih rest hrest_le hrest0)
              · exfalso; exact absurd (congrArg Fin.val hs2) (by decide)
              · exfalso; exact absurd (congrArg Fin.val hs2) (by decide)
              · -- (e1, false), (e1, true) -> cancel
                have hrest0 : IsPath M0'.src M0'.tgt v0 v0 rest := hrest
                have hstep : Quot.mk (LoopStep M0' v0) ⟨(e1, false) :: (e1, true) :: rest, ⟨hs1, hs2, hrest⟩⟩ =
                    Quot.mk (LoopStep M0' v0) ⟨rest, hrest0⟩ :=
                  Quot.sound (LoopStep.cancel (X := M0') (v0 := v0) [] rest e1 false ⟨hs1, hs2, hrest⟩ hrest0)
                exact hstep.trans (ih rest hrest_le hrest0)
            · exfalso; exact absurd (congrArg Fin.val hs1) (by decide)
    intro x
    refine Quot.inductionOn x (fun lp => hlen lp.1.length lp.1 (Nat.le_refl _) lp.2)
  · -- HasTrivialH1 M0'
    intro c hc
    have h0 := hc ⟨0, by decide⟩
    simp [bdry1, M0', attachLiftedSingleDisk, attachDisk, orientDoubleCover, solidKleinSpine,
      coverSrc, coverTgt, coverVert, List.finRange] at h0
    refine ⟨fun _ => c ⟨0, by decide⟩, fun e => ?_⟩
    rcases fin2_eq e with rfl | rfl
    · simp [bdry2, M0', attachLiftedSingleDisk, attachDisk, orientDoubleCover, solidKleinSpine,
        liftDoubleLoop, liftWord, liftStep, wordEdgeCoeff, List.finRange]
    · simp [bdry2, M0', attachLiftedSingleDisk, attachDisk, orientDoubleCover, solidKleinSpine,
        liftDoubleLoop, liftWord, liftStep, wordEdgeCoeff, List.finRange]
      omega
  · -- HasTrivialH2 M0'
    intro b hb f
    have hf : f = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have : f.val < 1 := f.isLt; dsimp only; omega)
    subst hf
    have h0 := hb ⟨0, by decide⟩
    simp [bdry2, M0', attachLiftedSingleDisk, attachDisk, orientDoubleCover, solidKleinSpine,
      liftDoubleLoop, liftWord, liftStep, wordEdgeCoeff, List.finRange] at h0
    exact h0

/-! ### Part 4: Torus-Knot Counterexample Family (`Mk` Contractible, `Mk'` Non-Contractible) -/

private theorem repeatWord_succ_right {E : Nat} (u : List (EdgeStep E)) (m : Nat) :
    repeatWord u (m + 1) = repeatWord u m ++ u := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih =>
    change u ++ repeatWord u (m + 1) = (u ++ repeatWord u m) ++ u
    rw [ih, List.append_assoc]

private theorem torusKnotRelator_coeff_a (k : Nat) :
    wordEdgeCoeff (torusKnotRelator k) ⟨0, by decide⟩ = 1 := by
  let a : Fin 2 := ⟨0, by decide⟩
  let b : Fin 2 := ⟨1, by decide⟩
  change wordEdgeCoeff (repeatWord [(a, true), (b, true)] k ++ [(a, true)] ++
    repeatWord [(b, false), (a, false)] k ++ [(b, false)]) a = 1
  rw [wordEdgeCoeff_append, wordEdgeCoeff_append, wordEdgeCoeff_append,
      wordEdgeCoeff_repeat, wordEdgeCoeff_repeat]
  have h1 : wordEdgeCoeff [(a, true), (b, true)] a = 1 := by decide
  have h2 : wordEdgeCoeff [(a, true)] a = 1 := by decide
  have h3 : wordEdgeCoeff [(b, false), (a, false)] a = -1 := by decide
  have h4 : wordEdgeCoeff [(b, false)] a = 0 := by decide
  rw [h1, h2, h3, h4]
  omega

private theorem torusKnotRelator_coeff_b (k : Nat) :
    wordEdgeCoeff (torusKnotRelator k) ⟨1, by decide⟩ = -1 := by
  let a : Fin 2 := ⟨0, by decide⟩
  let b : Fin 2 := ⟨1, by decide⟩
  change wordEdgeCoeff (repeatWord [(a, true), (b, true)] k ++ [(a, true)] ++
    repeatWord [(b, false), (a, false)] k ++ [(b, false)]) b = -1
  rw [wordEdgeCoeff_append, wordEdgeCoeff_append, wordEdgeCoeff_append,
      wordEdgeCoeff_repeat, wordEdgeCoeff_repeat]
  have h1 : wordEdgeCoeff [(a, true), (b, true)] b = 1 := by decide
  have h2 : wordEdgeCoeff [(a, true)] b = 0 := by decide
  have h3 : wordEdgeCoeff [(b, false), (a, false)] b = -1 := by decide
  have h4 : wordEdgeCoeff [(b, false)] b = -1 := by decide
  rw [h1, h2, h3, h4]
  omega

private theorem pillar3_base_contractible (k : Nat) :
    let a : Fin 2 := ⟨0, by decide⟩
    let la : List (EdgeStep 2) := [(a, true)]
    let Mk := attachDisk (torusKnotSpine k) ⟨0, Nat.zero_lt_one⟩ la ⟨rfl, rfl⟩
    IsSimplyConnected Mk ⟨0, Nat.zero_lt_one⟩ ∧ HasTrivialH1 Mk ∧ HasTrivialH2 Mk := by
  intro a la Mk
  refine ⟨?_, ?_, ?_⟩
  · -- IsSimplyConnected Mk 0
    let v0 : Fin Mk.numVerts := ⟨0, Nat.zero_lt_one⟩
    let b : Fin 2 := ⟨1, by decide⟩
    let mk : List (EdgeStep 2) → Pi1 Mk v0 := fun w =>
      Quot.mk (LoopStep Mk v0) ⟨w, isPath_oneVert Mk.src Mk.tgt w⟩
    have hmk : ∀ w, ∃ hw, mk w = Quot.mk (LoopStep Mk v0) ⟨w, hw⟩ := fun w => ⟨_, rfl⟩
    have ha_pos : ∀ pre suf, mk (pre ++ [(a, true)] ++ suf) = mk (pre ++ suf) := by
      intro pre suf
      let f1 : Fin 2 := ⟨1, by decide⟩
      exact pi1_oneVert_face v0 mk hmk pre suf f1
    have ha_neg : ∀ pre suf, mk (pre ++ [(a, false)] ++ suf) = mk (pre ++ suf) :=
      pi1_oneVert_kill_neg_of_pos v0 mk hmk a true ha_pos
    have hrep_ab : ∀ m pre suf,
        mk (pre ++ repeatWord [(a, true), (b, true)] m ++ suf) =
        mk (pre ++ repeatWord [(b, true)] m ++ suf) := by
      intro m
      induction m with
      | zero => intro pre suf; rfl
      | succ m ih =>
        intro pre suf
        dsimp only [repeatWord]
        have h1 : pre ++ ([(a, true), (b, true)] ++ repeatWord [(a, true), (b, true)] m) ++ suf =
            pre ++ [(a, true)] ++ ((b, true) :: (repeatWord [(a, true), (b, true)] m ++ suf)) := by
          simp [List.append_assoc]
        have h2 : pre ++ ((b, true) :: (repeatWord [(a, true), (b, true)] m ++ suf)) =
            (pre ++ [(b, true)]) ++ repeatWord [(a, true), (b, true)] m ++ suf := by
          simp [List.append_assoc]
        have h3 : (pre ++ [(b, true)]) ++ repeatWord [(b, true)] m ++ suf =
            pre ++ ([(b, true)] ++ repeatWord [(b, true)] m) ++ suf := by
          simp [List.append_assoc]
        rw [h1, ha_pos, h2, ih, h3]
    have hrep_ba : ∀ m pre suf,
        mk (pre ++ repeatWord [(b, false), (a, false)] m ++ suf) =
        mk (pre ++ repeatWord [(b, false)] m ++ suf) := by
      intro m
      induction m with
      | zero => intro pre suf; rfl
      | succ m ih =>
        intro pre suf
        dsimp only [repeatWord]
        have h1 : pre ++ ([(b, false), (a, false)] ++ repeatWord [(b, false), (a, false)] m) ++ suf =
            (pre ++ [(b, false)]) ++ [(a, false)] ++ (repeatWord [(b, false), (a, false)] m ++ suf) := by
          simp [List.append_assoc]
        have h2 : (pre ++ [(b, false)]) ++ (repeatWord [(b, false), (a, false)] m ++ suf) =
            (pre ++ [(b, false)]) ++ repeatWord [(b, false), (a, false)] m ++ suf := by
          simp [List.append_assoc]
        have h3 : (pre ++ [(b, false)]) ++ repeatWord [(b, false)] m ++ suf =
            pre ++ ([(b, false)] ++ repeatWord [(b, false)] m) ++ suf := by
          simp [List.append_assoc]
        rw [h1, ha_neg, h2, ih, h3]
    have hcancel_bb : ∀ m pre suf,
        mk (pre ++ repeatWord [(b, true)] m ++ repeatWord [(b, false)] m ++ suf) =
        mk (pre ++ suf) := by
      intro m
      induction m with
      | zero => intro pre suf; simp [repeatWord]
      | succ m ih =>
        intro pre suf
        rw [repeatWord_succ_right [(b, true)] m]
        dsimp only [repeatWord]
        have h1 : pre ++ (repeatWord [(b, true)] m ++ [(b, true)]) ++
            ([(b, false)] ++ repeatWord [(b, false)] m) ++ suf =
            (pre ++ repeatWord [(b, true)] m) ++ (b, true) :: (b, false) :: (repeatWord [(b, false)] m ++ suf) := by
          simp [List.append_assoc]
        have h2 : (pre ++ repeatWord [(b, true)] m) ++ (repeatWord [(b, false)] m ++ suf) =
            pre ++ repeatWord [(b, true)] m ++ repeatWord [(b, false)] m ++ suf := by
          simp [List.append_assoc]
        have hc := pi1_oneVert_cancel v0 mk hmk (pre ++ repeatWord [(b, true)] m) (repeatWord [(b, false)] m ++ suf) b true
        exact (congrArg mk h1).trans (hc.trans ((congrArg mk h2).trans (ih pre suf)))
    have hb_neg : ∀ pre suf, mk (pre ++ [(b, false)] ++ suf) = mk (pre ++ suf) := by
      intro pre suf
      have hface0 : mk (pre ++ torusKnotRelator k ++ suf) = mk (pre ++ suf) := by
        let f0 : Fin 2 := ⟨0, by decide⟩
        exact pi1_oneVert_face v0 mk hmk pre suf f0
      have hred : mk (pre ++ torusKnotRelator k ++ suf) = mk (pre ++ [(b, false)] ++ suf) := by
        dsimp only [torusKnotRelator]
        have h1 : pre ++ (repeatWord [(a, true), (b, true)] k ++ [(a, true)] ++
            repeatWord [(b, false), (a, false)] k ++ [(b, false)]) ++ suf =
            pre ++ repeatWord [(a, true), (b, true)] k ++
            ([(a, true)] ++ repeatWord [(b, false), (a, false)] k ++ [(b, false)] ++ suf) := by
          simp [List.append_assoc]
        rw [h1, hrep_ab]
        have h2 : pre ++ repeatWord [(b, true)] k ++
            ([(a, true)] ++ repeatWord [(b, false), (a, false)] k ++ [(b, false)] ++ suf) =
            (pre ++ repeatWord [(b, true)] k) ++ [(a, true)] ++
            (repeatWord [(b, false), (a, false)] k ++ [(b, false)] ++ suf) := by
          simp [List.append_assoc]
        rw [h2, ha_pos]
        have h3 : (pre ++ repeatWord [(b, true)] k) ++
            (repeatWord [(b, false), (a, false)] k ++ [(b, false)] ++ suf) =
            (pre ++ repeatWord [(b, true)] k) ++ repeatWord [(b, false), (a, false)] k ++
            ([(b, false)] ++ suf) := by
          simp [List.append_assoc]
        rw [h3, hrep_ba]
        have h4 : (pre ++ repeatWord [(b, true)] k) ++ repeatWord [(b, false)] k ++
            ([(b, false)] ++ suf) =
            pre ++ repeatWord [(b, true)] k ++ repeatWord [(b, false)] k ++
            ([(b, false)] ++ suf) := by
          simp [List.append_assoc]
        rw [h4, hcancel_bb]
        simp [List.append_assoc]
      exact hred.symm.trans hface0
    have hb_pos : ∀ pre suf, mk (pre ++ [(b, true)] ++ suf) = mk (pre ++ suf) :=
      pi1_oneVert_kill_neg_of_pos v0 mk hmk b false hb_neg
    intro x
    refine Quot.inductionOn x (fun lp => ?_)
    rcases lp with ⟨w, hw⟩
    have hred : mk w = mk [] := by
      clear hw
      induction w with
      | nil => rfl
      | cons s rest ih =>
        rcases s with ⟨e, dir⟩
        rcases fin2_eq e with rfl | rfl <;> cases dir
        · exact (ha_neg [] rest).trans ih
        · exact (ha_pos [] rest).trans ih
        · exact (hb_neg [] rest).trans ih
        · exact (hb_pos [] rest).trans ih
    exact hred
  · -- HasTrivialH1 Mk
    let bEdge : Fin 2 := ⟨1, by decide⟩
    intro c _
    refine ⟨fun f => if f.val = 0 then -c bEdge else c a + c bEdge, fun e => ?_⟩
    rcases fin2_eq e with rfl | rfl
    · change 0 + (-c bEdge) * wordEdgeCoeff (torusKnotRelator k) a +
        (c a + c bEdge) * wordEdgeCoeff [(a, true)] a = c a
      rw [torusKnotRelator_coeff_a]
      have haa : wordEdgeCoeff [(a, true)] a = 1 := by decide
      rw [haa]
      omega
    · change 0 + (-c bEdge) * wordEdgeCoeff (torusKnotRelator k) bEdge +
        (c a + c bEdge) * wordEdgeCoeff [(a, true)] bEdge = c bEdge
      rw [torusKnotRelator_coeff_b]
      have hab : wordEdgeCoeff [(a, true)] bEdge = 0 := by decide
      rw [hab]
      omega
  · -- HasTrivialH2 Mk
    let bEdge : Fin 2 := ⟨1, by decide⟩
    let f0 : Fin 2 := ⟨0, by decide⟩
    let f1 : Fin 2 := ⟨1, by decide⟩
    intro b hb f
    have h0 : 0 + b f0 * wordEdgeCoeff (torusKnotRelator k) a +
        b f1 * wordEdgeCoeff [(a, true)] a = 0 := hb a
    have h1 : 0 + b f0 * wordEdgeCoeff (torusKnotRelator k) bEdge +
        b f1 * wordEdgeCoeff [(a, true)] bEdge = 0 := hb bEdge
    rw [torusKnotRelator_coeff_a] at h0
    rw [torusKnotRelator_coeff_b] at h1
    have haa : wordEdgeCoeff [(a, true)] a = 1 := by decide
    have hab : wordEdgeCoeff [(a, true)] bEdge = 0 := by decide
    rw [haa] at h0
    rw [hab] at h1
    dsimp only [f0, f1] at h0 h1
    rcases fin2_eq f with rfl | rfl <;> omega

/-! ### Part 5: `Z / (2k + 1) Z` Invariant on the Orientation Double Cover `Mk'` -/

private def tkWeight (k : Nat) (e : Fin 4) : Int :=
  if e.val = 2 then (k : Int) else if e.val = 3 then (k : Int) + 1 else 0

private def wordWeight (k : Nat) (w : List (EdgeStep 4)) : Int :=
  w.foldl (fun acc s => acc + if s.2 then tkWeight k s.1 else -tkWeight k s.1) 0

private theorem wordWeight_append (k : Nat) (w₁ w₂ : List (EdgeStep 4)) :
    wordWeight k (w₁ ++ w₂) = wordWeight k w₁ + wordWeight k w₂ := by
  have hfold : ∀ (l : List (EdgeStep 4)) (acc : Int),
      l.foldl (fun a s => a + if s.2 then tkWeight k s.1 else -tkWeight k s.1) acc =
      acc + l.foldl (fun a s => a + if s.2 then tkWeight k s.1 else -tkWeight k s.1) 0 := by
    intro l
    induction l with
    | nil => intro acc; dsimp only [List.foldl]; omega
    | cons s xs ih =>
      intro acc
      dsimp only [List.foldl]
      rw [ih, ih (0 + if s.2 then tkWeight k s.1 else -tkWeight k s.1)]
      omega
  dsimp only [wordWeight]
  rw [List.foldl_append, hfold]

private theorem wordWeight_repeat (k : Nat) (u : List (EdgeStep 4)) (m : Nat) :
    wordWeight k (repeatWord u m) = (m : Int) * wordWeight k u := by
  induction m with
  | zero =>
    dsimp only [repeatWord, wordWeight, List.foldl]
    omega
  | succ m ih =>
    dsimp only [repeatWord]
    rw [wordWeight_append, ih]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul, Int.add_comm]

private theorem wordWeight_eq_coeffs (k : Nat) (w : List (EdgeStep 4)) :
    wordWeight k w =
      wordEdgeCoeff w ⟨2, by decide⟩ * (k : Int) +
      wordEdgeCoeff w ⟨3, by decide⟩ * ((k : Int) + 1) := by
  induction w with
  | nil =>
    dsimp only [wordWeight, wordEdgeCoeff, List.foldl]
    omega
  | cons s rest ih =>
    have h1 : s :: rest = [s] ++ rest := rfl
    rw [h1, wordWeight_append, wordEdgeCoeff_append, wordEdgeCoeff_append, ih]
    rcases s with ⟨e, dir⟩
    rcases fin4_eq e with rfl | rfl | rfl | rfl <;> cases dir <;>
      simp [wordWeight, wordEdgeCoeff, tkWeight, Int.add_mul, Int.neg_mul] <;> omega

private theorem liftWord_append (X : Oriented2Complex) (sh : Bool)
    (w₁ w₂ : List (EdgeStep X.numEdges)) :
    liftWord X sh (w₁ ++ w₂) =
      liftWord X sh w₁ ++ liftWord X (xor sh (wordOrient X.orientChar w₁)) w₂ := by
  induction w₁ generalizing sh with
  | nil =>
    simp [liftWord, wordOrient]
  | cons s rest ih =>
    dsimp only [List.cons_append, liftWord]
    rw [ih (liftStep X sh s).2]
    have hwo : xor sh (wordOrient X.orientChar (s :: rest)) =
        xor (xor sh (X.orientChar s.1)) (wordOrient X.orientChar rest) := by
      have hfold : ∀ (l : List (EdgeStep X.numEdges)) (acc : Bool),
          l.foldl (fun a st => xor a (X.orientChar st.1)) acc =
          xor acc (l.foldl (fun a st => xor a (X.orientChar st.1)) false) := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons x xs ihx =>
          intro acc
          dsimp only [List.foldl]
          rw [ihx, ihx (xor false (X.orientChar x.1)), Bool.false_xor, Bool.xor_assoc]
      dsimp only [wordOrient, List.foldl]
      rw [hfold rest (xor false (X.orientChar s.1)), Bool.false_xor, Bool.xor_assoc]
    have hstep2 : (liftStep X sh s).2 = xor sh (X.orientChar s.1) := rfl
    rw [hstep2, hwo]

private theorem liftWord_repeat_even (X : Oriented2Complex) (sh : Bool)
    (u : List (EdgeStep X.numEdges)) (heven : wordOrient X.orientChar u = false) (m : Nat) :
    liftWord X sh (repeatWord u m) = repeatWord (liftWord X sh u) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [repeatWord]
    rw [liftWord_append, heven, Bool.xor_false, ih]

private theorem wordOrient_append {E : Nat} (orientChar : Fin E → Bool)
    (l₁ l₂ : List (EdgeStep E)) :
    wordOrient orientChar (l₁ ++ l₂) =
      xor (wordOrient orientChar l₁) (wordOrient orientChar l₂) := by
  have hf : ∀ (l : List (EdgeStep E)) (acc : Bool),
      l.foldl (fun a st => xor a (orientChar st.1)) acc =
      xor acc (l.foldl (fun a st => xor a (orientChar st.1)) false) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ihx =>
      intro acc
      dsimp only [List.foldl]
      rw [ihx, ihx (xor false (orientChar x.1)), Bool.false_xor, Bool.xor_assoc]
  dsimp only [wordOrient]
  rw [List.foldl_append, hf]

private theorem wordOrient_repeat_even {E : Nat} (orientChar : Fin E → Bool)
    (u : List (EdgeStep E)) (hu : wordOrient orientChar u = false) (m : Nat) :
    wordOrient orientChar (repeatWord u m) = false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [repeatWord]
    rw [wordOrient_append, hu, ih]
    rfl

private theorem wordWeight_face0 (k : Nat) :
    wordWeight k (liftWord (torusKnotSpine k) false (torusKnotRelator k)) = 0 := by
  let X := torusKnotSpine k
  let a0 : Fin 2 := ⟨0, by decide⟩
  let a1 : Fin 2 := ⟨1, by decide⟩
  let u1 : List (EdgeStep X.numEdges) := [(a0, true), (a1, true)]
  let u2 : List (EdgeStep X.numEdges) := [(a0, true)]
  let u3 : List (EdgeStep X.numEdges) := [(a1, false), (a0, false)]
  let u4 : List (EdgeStep X.numEdges) := [(a1, false)]
  have hev1 : wordOrient X.orientChar u1 = false := rfl
  have hev2 : wordOrient X.orientChar u3 = false := rfl
  have hw1 : wordOrient X.orientChar (repeatWord u1 k) = false :=
    wordOrient_repeat_even X.orientChar u1 hev1 k
  have hw2 : wordOrient X.orientChar (repeatWord u1 k ++ u2) = true := by
    rw [wordOrient_append, hw1]; rfl
  have hw3 : wordOrient X.orientChar (repeatWord u1 k ++ u2 ++ repeatWord u3 k) = true := by
    rw [wordOrient_append, hw2, wordOrient_repeat_even X.orientChar u3 hev2 k]; rfl
  have hlift : liftWord X false (repeatWord u1 k ++ u2 ++ repeatWord u3 k ++ u4) =
      repeatWord (liftWord X false u1) k ++ liftWord X false u2 ++
        repeatWord (liftWord X true u3) k ++ liftWord X true u4 := by
    rw [liftWord_append, liftWord_append, liftWord_append]
    rw [hw1, hw2, hw3]
    simp only [Bool.false_xor]
    rw [liftWord_repeat_even X false u1 hev1 k, liftWord_repeat_even X true u3 hev2 k]
  let v1 : List (EdgeStep 4) := liftWord X false u1
  let v2 : List (EdgeStep 4) := liftWord X false u2
  let v3 : List (EdgeStep 4) := liftWord X true u3
  let v4 : List (EdgeStep 4) := liftWord X true u4
  have hlift4 : (liftWord X false (torusKnotRelator k) : List (EdgeStep 4)) =
      repeatWord v1 k ++ v2 ++ repeatWord v3 k ++ v4 := hlift
  rw [hlift4, wordWeight_append, wordWeight_append, wordWeight_append,
      wordWeight_repeat, wordWeight_repeat]
  have hA : wordWeight k v1 = (k : Int) + 1 := by
    simp [v1, X, u1, a0, a1, liftWord, liftStep, torusKnotSpine, wordWeight, tkWeight]; rfl
  have hB : wordWeight k v2 = 0 := by
    simp [v2, X, u2, a0, liftWord, liftStep, torusKnotSpine, wordWeight, tkWeight]
  have hC : wordWeight k v3 = -(k : Int) := by
    simp [v3, X, u3, a0, a1, liftWord, liftStep, torusKnotSpine, wordWeight, tkWeight]
  have hD : wordWeight k v4 = -(k : Int) := by
    simp [v4, X, u4, a1, liftWord, liftStep, torusKnotSpine, wordWeight, tkWeight]
  rw [hA, hB, hC, hD, Int.mul_add, Int.mul_one, Int.mul_neg]
  omega

private theorem wordWeight_face1 (k : Nat) :
    wordWeight k (liftWord (torusKnotSpine k) true (torusKnotRelator k)) = -((2 * k + 1 : Nat) : Int) := by
  let X := torusKnotSpine k
  let a0 : Fin 2 := ⟨0, by decide⟩
  let a1 : Fin 2 := ⟨1, by decide⟩
  let u1 : List (EdgeStep X.numEdges) := [(a0, true), (a1, true)]
  let u2 : List (EdgeStep X.numEdges) := [(a0, true)]
  let u3 : List (EdgeStep X.numEdges) := [(a1, false), (a0, false)]
  let u4 : List (EdgeStep X.numEdges) := [(a1, false)]
  have hev1 : wordOrient X.orientChar u1 = false := rfl
  have hev2 : wordOrient X.orientChar u3 = false := rfl
  have hw1 : wordOrient X.orientChar (repeatWord u1 k) = false :=
    wordOrient_repeat_even X.orientChar u1 hev1 k
  have hw2 : wordOrient X.orientChar (repeatWord u1 k ++ u2) = true := by
    rw [wordOrient_append, hw1]; rfl
  have hw3 : wordOrient X.orientChar (repeatWord u1 k ++ u2 ++ repeatWord u3 k) = true := by
    rw [wordOrient_append, hw2, wordOrient_repeat_even X.orientChar u3 hev2 k]; rfl
  have hlift : liftWord X true (repeatWord u1 k ++ u2 ++ repeatWord u3 k ++ u4) =
      repeatWord (liftWord X true u1) k ++ liftWord X true u2 ++
        repeatWord (liftWord X false u3) k ++ liftWord X false u4 := by
    rw [liftWord_append, liftWord_append, liftWord_append]
    rw [hw1, hw2, hw3]
    simp only [Bool.xor_false, Bool.true_xor, Bool.not_true]
    rw [liftWord_repeat_even X true u1 hev1 k, liftWord_repeat_even X false u3 hev2 k]
  let v1 : List (EdgeStep 4) := liftWord X true u1
  let v2 : List (EdgeStep 4) := liftWord X true u2
  let v3 : List (EdgeStep 4) := liftWord X false u3
  let v4 : List (EdgeStep 4) := liftWord X false u4
  have hlift4 : (liftWord X true (torusKnotRelator k) : List (EdgeStep 4)) =
      repeatWord v1 k ++ v2 ++ repeatWord v3 k ++ v4 := hlift
  rw [hlift4, wordWeight_append, wordWeight_append, wordWeight_append,
      wordWeight_repeat, wordWeight_repeat]
  have hA : wordWeight k v1 = (k : Int) := by
    simp [v1, X, u1, a0, a1, liftWord, liftStep, torusKnotSpine, wordWeight, tkWeight]
  have hB : wordWeight k v2 = 0 := by
    simp [v2, X, u2, a0, liftWord, liftStep, torusKnotSpine, wordWeight, tkWeight]
  have hC : wordWeight k v3 = -((k : Int) + 1) := by
    simp [v3, X, u3, a0, a1, liftWord, liftStep, torusKnotSpine, wordWeight, tkWeight]; rfl
  have hD : wordWeight k v4 = -((k : Int) + 1) := by
    simp [v4, X, u4, a1, liftWord, liftStep, torusKnotSpine, wordWeight, tkWeight]; rfl
  rw [hA, hB, hC, hD, Int.mul_neg, Int.mul_add, Int.mul_one]
  omega

private def intToFin (m : Nat) (hm : 0 < m) (z : Int) : Fin m :=
  ⟨(z % (m : Int)).toNat, by
    have hm_pos : (0 : Int) < (m : Int) := by omega
    have hnonneg : 0 ≤ z % (m : Int) := Int.emod_nonneg z (by omega)
    have hlt : z % (m : Int) < (m : Int) := Int.emod_lt_of_pos z hm_pos
    omega⟩

private theorem intToFin_val (m : Nat) (hm : 0 < m) (z : Int) :
    ((intToFin m hm z).val : Int) = z % (m : Int) := by
  dsimp only [intToFin]
  have hnonneg : 0 ≤ z % (m : Int) := Int.emod_nonneg z (by omega)
  exact Int.toNat_of_nonneg hnonneg

private theorem tk_mult_mod (k : Nat) (hk : 1 ≤ k) (r : Fin (2 * k + 1)) :
    intToFin (2 * k + 1) (by omega) (((r.val * (2 * k - 1) : Nat) : Int) * (k : Int)) = r := by
  apply Fin.ext
  have hval := intToFin_val (2 * k + 1) (by omega) (((r.val * (2 * k - 1) : Nat) : Int) * (k : Int))
  have hident : (((r.val * (2 * k - 1) : Nat) : Int) * (k : Int)) =
      (r.val : Int) + ((r.val * (k - 1) : Nat) : Int) * ((2 * k + 1 : Nat) : Int) := by
    have hk1 : ((2 * k - 1 : Nat) : Int) = 2 * (k : Int) - 1 := by omega
    have hk2 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    have hcast1 : ((r.val * (2 * k - 1) : Nat) : Int) = (r.val : Int) * ((2 * k - 1 : Nat) : Int) :=
      Int.natCast_mul _ _
    have hcast2 : ((r.val * (k - 1) : Nat) : Int) = (r.val : Int) * ((k - 1 : Nat) : Int) :=
      Int.natCast_mul _ _
    have hcast3 : ((2 * k + 1 : Nat) : Int) = 2 * (k : Int) + 1 := by omega
    rw [hcast1, hcast2, hk1, hk2, hcast3]
    rw [Int.mul_assoc, Int.mul_assoc]
    have hsub : (2 * (k : Int) - 1) * (k : Int) = 1 + ((k : Int) - 1) * (2 * (k : Int) + 1) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      have hcomm : (k : Int) * (2 * (k : Int)) = 2 * (k : Int) * (k : Int) := by
        rw [← Int.mul_assoc, Int.mul_comm (k : Int) 2]
      rw [hcomm]
      omega
    rw [hsub, Int.mul_add, Int.mul_one]
  have hmod : (((r.val * (2 * k - 1) : Nat) : Int) * (k : Int)) % ((2 * k + 1 : Nat) : Int) =
      (r.val : Int) := by
    rw [hident, Int.add_mul_emod_self_right]
    have hr : (r.val : Int) < ((2 * k + 1 : Nat) : Int) := by have := r.isLt; omega
    exact Int.emod_eq_of_lt (by omega) hr
  omega

private theorem pillar3_cover_noncontractible (k : Nat) (hk : 1 ≤ k) :
    let a : Fin 2 := ⟨0, by decide⟩
    let Mk' := attachLiftedSingleDisk (torusKnotSpine k) rfl a rfl
    ¬ IsSimplyConnected Mk' (coverVert (torusKnotSpine k) ⟨0, Nat.zero_lt_one⟩ false) ∧
    ¬ HasTrivialH1 Mk' ∧
    Pi1SurjectsOntoZMod Mk' (coverVert (torusKnotSpine k) ⟨0, Nat.zero_lt_one⟩ false)
      (2 * k + 1) (by omega) ∧
    H1SurjectsOntoZMod Mk' (2 * k + 1) (by omega) := by
  intro a Mk'
  let v0 : Fin Mk'.numVerts := coverVert (torusKnotSpine k) ⟨0, Nat.zero_lt_one⟩ false
  let m : Nat := 2 * k + 1
  have hm : 0 < m := by omega
  let e0 : Fin 4 := ⟨0, by decide⟩
  let e1 : Fin 4 := ⟨1, by decide⟩
  let e2 : Fin 4 := ⟨2, by decide⟩
  let e3 : Fin 4 := ⟨3, by decide⟩
  let f0 : Fin 3 := ⟨0, by decide⟩
  let f1 : Fin 3 := ⟨1, by decide⟩
  let f2 : Fin 3 := ⟨2, by decide⟩
  have hface_mod : ∀ f : Fin Mk'.numFaces, wordWeight k (Mk'.faceBdry f) % (m : Int) = 0 := by
    intro f
    rcases fin3_eq f with rfl | rfl | rfl
    · have hf0 : Mk'.faceBdry f0 = liftWord (torusKnotSpine k) false (torusKnotRelator k) := rfl
      change wordWeight k (Mk'.faceBdry f0) % (m : Int) = 0
      rw [hf0, wordWeight_face0]
      simp
    · have hf1 : Mk'.faceBdry f1 = liftWord (torusKnotSpine k) true (torusKnotRelator k) := rfl
      change wordWeight k (Mk'.faceBdry f1) % (m : Int) = 0
      rw [hf1, wordWeight_face1]
      have hneg : (-((2 * k + 1 : Nat) : Int)) = (-1) * (m : Int) := by omega
      rw [hneg]
      exact Int.mul_emod_left (-1) (m : Int)
    · have hf2 : Mk'.faceBdry f2 = [(e0, true), (e1, true)] := rfl
      change wordWeight k (Mk'.faceBdry f2) % (m : Int) = 0
      rw [hf2]
      simp [wordWeight, tkWeight, e0, e1]
  -- Build Pi1SurjectsOntoZMod
  have hpi1_surj : Pi1SurjectsOntoZMod Mk' v0 m hm := by
    let phi : Pi1 Mk' v0 → Fin m :=
      Quot.lift (fun lp : Loop Mk' v0 => intToFin m hm (wordWeight k lp.1)) (by
        intro lp1 lp2 hstep
        cases hstep with
        | cancel pre suf e b h1 h2 =>
          dsimp only
          congr 1
          let pre4 : List (EdgeStep 4) := pre
          let suf4 : List (EdgeStep 4) := suf
          let e4 : Fin 4 := e
          change wordWeight k (pre4 ++ (e4, b) :: (e4, !b) :: suf4) = wordWeight k (pre4 ++ suf4)
          have hl : pre4 ++ (e4, b) :: (e4, !b) :: suf4 = pre4 ++ [(e4, b), (e4, !b)] ++ suf4 := by simp
          rw [hl, wordWeight_append, wordWeight_append, wordWeight_append]
          have h0 : wordWeight k [(e4, b), (e4, !b)] = 0 := by
            cases b <;> simp [wordWeight] <;> omega
          rw [h0]
          omega
        | face pre suf f h1 h2 =>
          dsimp only
          apply Fin.ext
          let pre4 : List (EdgeStep 4) := pre
          let suf4 : List (EdgeStep 4) := suf
          let fb4 : List (EdgeStep 4) := Mk'.faceBdry f
          have h1v := intToFin_val m hm (wordWeight k (pre4 ++ fb4 ++ suf4))
          have h2v := intToFin_val m hm (wordWeight k (pre4 ++ suf4))
          have hsum : wordWeight k (pre4 ++ fb4 ++ suf4) =
              wordWeight k (pre4 ++ suf4) + wordWeight k fb4 := by
            rw [wordWeight_append, wordWeight_append, wordWeight_append]
            omega
          have hmod : wordWeight k (pre4 ++ fb4 ++ suf4) % (m : Int) =
              wordWeight k (pre4 ++ suf4) % (m : Int) := by
            rw [hsum, Int.add_emod, hface_mod f, Int.add_zero, Int.emod_emod]
          rw [hmod] at h1v
          change (intToFin m hm (wordWeight k (pre4 ++ fb4 ++ suf4))).val =
            (intToFin m hm (wordWeight k (pre4 ++ suf4))).val
          omega)
    refine ⟨phi, ?_, ?_⟩
    · apply Fin.ext
      have hv := intToFin_val m hm 0
      rw [Int.zero_emod] at hv
      dsimp only [phi, pi1One, wordWeight, List.foldl]
      omega
    · intro r
      let gen : List (EdgeStep 4) := [(e2, true), (e0, false)]
      have hgen_closed : IsPath Mk'.src Mk'.tgt v0 v0 gen := by
        refine ⟨?_, ?_, ?_⟩
        · apply Fin.ext
          simp [e2, v0, Mk', attachLiftedSingleDisk, attachDisk, orientDoubleCover,
            torusKnotSpine, coverSrc, coverVert, stepStart]
        · apply Fin.ext
          simp [e2, e0, Mk', attachLiftedSingleDisk, attachDisk, orientDoubleCover,
            torusKnotSpine, coverTgt, coverVert, stepStart, stepEnd]
        · apply Fin.ext
          simp [e0, v0, Mk', attachLiftedSingleDisk, attachDisk, orientDoubleCover,
            torusKnotSpine, coverSrc, coverVert, stepEnd]
      have hrep_closed : ∀ n : Nat, IsPath Mk'.src Mk'.tgt v0 v0 (repeatWord gen n) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => exact isPath_append hgen_closed ih
      let lp : Loop Mk' v0 := ⟨repeatWord gen (r.val * (2 * k - 1)), hrep_closed _⟩
      refine ⟨Quot.mk (LoopStep Mk' v0) lp, ?_⟩
      change intToFin m hm (wordWeight k (repeatWord gen (r.val * (2 * k - 1)))) = r
      rw [wordWeight_repeat]
      have hgw : wordWeight k gen = (k : Int) := by
        simp [gen, e2, e0, wordWeight, tkWeight]
      rw [hgw]
      exact tk_mult_mod k hk r
  -- Build H1SurjectsOntoZMod
  have hh1_surj : H1SurjectsOntoZMod Mk' m hm := by
    let psi : (Fin Mk'.numEdges → Int) → Fin m := fun c =>
      intToFin m hm (c e2 * (k : Int) + c e3 * ((k : Int) + 1))
    refine ⟨psi, ?_, ?_, ?_⟩
    · intro c₁ c₂
      have hv12 := intToFin_val m hm
        ((c₁ e2 + c₂ e2) * (k : Int) + (c₁ e3 + c₂ e3) * ((k : Int) + 1))
      have hv1 := intToFin_val m hm (c₁ e2 * (k : Int) + c₁ e3 * ((k : Int) + 1))
      have hv2 := intToFin_val m hm (c₂ e2 * (k : Int) + c₂ e3 * ((k : Int) + 1))
      have hlin : (c₁ e2 + c₂ e2) * (k : Int) + (c₁ e3 + c₂ e3) * ((k : Int) + 1) =
          (c₁ e2 * (k : Int) + c₁ e3 * ((k : Int) + 1)) +
          (c₂ e2 * (k : Int) + c₂ e3 * ((k : Int) + 1)) := by
        rw [Int.add_mul, Int.add_mul]
        omega
      have hmod : (((psi c₁).val + (psi c₂).val : Nat) : Int) % (m : Int) =
          ((c₁ e2 + c₂ e2) * (k : Int) + (c₁ e3 + c₂ e3) * ((k : Int) + 1)) % (m : Int) := by
        rw [hlin, Int.add_emod, ← hv1, ← hv2, Int.natCast_add]
      have hnat : ((((psi c₁).val + (psi c₂).val) % m : Nat) : Int) =
          (((psi c₁).val + (psi c₂).val : Nat) : Int) % (m : Int) := Int.natCast_emod _ _
      dsimp only [psi] at hv12 hmod hnat ⊢
      omega
    · intro b
      apply Fin.ext
      have hv := intToFin_val m hm
        (bdry2 Mk' b e2 * (k : Int) + bdry2 Mk' b e3 * ((k : Int) + 1))
      let fb0 : List (EdgeStep 4) := Mk'.faceBdry f0
      let fb1 : List (EdgeStep 4) := Mk'.faceBdry f1
      let fb2 : List (EdgeStep 4) := Mk'.faceBdry f2
      have hbdry_eval :
          bdry2 Mk' b e2 * (k : Int) + bdry2 Mk' b e3 * ((k : Int) + 1) =
          b f0 * wordWeight k fb0 + b f1 * wordWeight k fb1 + b f2 * wordWeight k fb2 := by
        rw [wordWeight_eq_coeffs, wordWeight_eq_coeffs, wordWeight_eq_coeffs]
        change
          (0 + b f0 * wordEdgeCoeff fb0 e2 +
               b f1 * wordEdgeCoeff fb1 e2 +
               b f2 * wordEdgeCoeff fb2 e2) * (k : Int) +
          (0 + b f0 * wordEdgeCoeff fb0 e3 +
               b f1 * wordEdgeCoeff fb1 e3 +
               b f2 * wordEdgeCoeff fb2 e3) * ((k : Int) + 1) =
          b f0 * (wordEdgeCoeff fb0 e2 * (k : Int) + wordEdgeCoeff fb0 e3 * ((k : Int) + 1)) +
          b f1 * (wordEdgeCoeff fb1 e2 * (k : Int) + wordEdgeCoeff fb1 e3 * ((k : Int) + 1)) +
          b f2 * (wordEdgeCoeff fb2 e2 * (k : Int) + wordEdgeCoeff fb2 e3 * ((k : Int) + 1))
        simp only [Int.zero_add, Int.add_mul, Int.mul_add, Int.mul_assoc]
        omega
      have h0 : wordWeight k fb0 = 0 := wordWeight_face0 k
      have h1 : wordWeight k fb1 = -(m : Int) := wordWeight_face1 k
      have h2 : wordWeight k fb2 = 0 := by
        have hf2 : fb2 = [(e0, true), (e1, true)] := rfl
        rw [hf2]
        simp [wordWeight, tkWeight, e0, e1]
      have hmod0 : (bdry2 Mk' b e2 * (k : Int) + bdry2 Mk' b e3 * ((k : Int) + 1)) % (m : Int) = 0 := by
        rw [hbdry_eval, h0, h1, h2]
        have hsimp : b f0 * 0 + b f1 * -(m : Int) + b f2 * 0 = (-b f1) * (m : Int) := by
          rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_neg, Int.neg_mul]
        rw [hsimp, Int.mul_emod_left]
      rw [hmod0] at hv
      dsimp only [psi]
      omega
    · intro r
      let M : Int := ((r.val * (2 * k - 1) : Nat) : Int)
      let c : Fin Mk'.numEdges → Int := fun e =>
        match e.val with
        | 0 => -M
        | 2 => M
        | _ => 0
      refine ⟨c, ?_, ?_⟩
      · intro v
        rcases fin2_eq v with rfl | rfl <;>
          simp [bdry1, c, Mk', attachLiftedSingleDisk, attachDisk, orientDoubleCover,
            torusKnotSpine, coverSrc, coverTgt, coverVert, List.finRange] <;> omega
      · dsimp only [psi, c, e2, e3]
        simp only [Int.zero_mul, Int.add_zero]
        exact tk_mult_mod k hk r
  -- Deduce ¬ IsSimplyConnected Mk' v0 and ¬ HasTrivialH1 Mk'
  refine ⟨?_, ?_, hpi1_surj, hh1_surj⟩
  · intro hsc
    rcases hpi1_surj with ⟨phi, hphi0, hsurj⟩
    rcases hsurj ⟨1, by omega⟩ with ⟨x, hx⟩
    rw [hsc x, hphi0] at hx
    have hcontra : (0 : Nat) = 1 := congrArg Fin.val hx
    omega
  · intro hh1
    rcases hh1_surj with ⟨psi, _, hpsi_bdry, hsurj⟩
    rcases hsurj ⟨1, by omega⟩ with ⟨c, hc_cyc, hc_val⟩
    rcases hh1 c hc_cyc with ⟨b, hb⟩
    have heq : bdry2 Mk' b = c := funext hb
    rw [← heq, hpsi_bdry b] at hc_val
    have hcontra : (0 : Nat) = 1 := congrArg Fin.val hc_val
    omega

end OMA.S_mo_352551

theorem OMA.solution : type_of% @OMA.S_mo_352551.main := by
  refine ⟨OMA.S_mo_352551.pillar1_group_criterion,
          OMA.S_mo_352551.pillar2_solidKlein,
          fun k hk => ?_⟩
  rcases OMA.S_mo_352551.pillar3_base_contractible k with ⟨h1, h2, h3⟩
  rcases OMA.S_mo_352551.pillar3_cover_noncontractible k hk with ⟨h4, h5, h6, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
