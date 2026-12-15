import OMAStatements.S_mo_364205

open OMA.S_mo_364205

namespace OMA.P_mo_364205

/-! ### Section 1: Abelian group and finite-sum lemmas -/

private theorem ab_add_zero {G : Type} (A : AbGroup G) (x : G) :
    A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg {G : Type} (A : AbGroup G) (x : G) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_left_cancel {G : Type} (A : AbGroup G) {x y z : G}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_add {G : Type} (A : AbGroup G) (x y : G) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply ab_add_left_cancel A (x := A.add x y)
  rw [ab_add_right_neg, A.add_assoc, ← A.add_assoc y (A.neg x) (A.neg y),
      A.add_comm y (A.neg x), A.add_assoc (A.neg x) y (A.neg y),
      ab_add_right_neg, ab_add_zero, ab_add_right_neg]

private theorem ab_neg_neg {G : Type} (A : AbGroup G) (x : G) :
    A.neg (A.neg x) = x := by
  apply ab_add_left_cancel A (x := A.neg x)
  rw [ab_add_right_neg, A.add_left_neg]

private theorem ab_sub_add_cancel {G : Type} (A : AbGroup G) (x y : G) :
    A.add (A.sub x y) y = x := by
  dsimp [AbGroup.sub]
  rw [A.add_assoc, A.add_left_neg, ab_add_zero]

private theorem ab_neg_sub_add_cancel {G : Type} (A : AbGroup G) (x y : G) :
    A.add (A.neg (A.sub x y)) x = y := by
  dsimp [AbGroup.sub]
  rw [ab_neg_add, ab_neg_neg, A.add_comm (A.neg x) y, A.add_assoc,
      A.add_left_neg, ab_add_zero]

private theorem hom_map_zero {At Bt : Type} {A : AbGroup At} {B : AbGroup Bt}
    (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (x := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ab_add_zero]

private theorem hom_map_neg {At Bt : Type} {A : AbGroup At} {B : AbGroup Bt}
    (f : AbHom A B) (x : At) : f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_add_left_cancel B (x := f.toFun x)
  rw [← f.map_add, ab_add_right_neg, hom_map_zero, ab_add_right_neg]

/-! ### Section 2: Constructive support-invariance of `listSum` -/

private def removePlace {Place : Type} (dec : DecidableEq Place) (a : Place) :
    List Place → List Place
  | [] => []
  | x :: xs => match dec x a with | isTrue _ => xs | isFalse _ => x :: removePlace dec a xs

private theorem mem_removePlace_of_ne {Place : Type} (dec : DecidableEq Place)
    {a x : Place} (hne : x ≠ a) :
    ∀ L : List Place, x ∈ removePlace dec a L ↔ x ∈ L := by
  intro L
  induction L with
  | nil =>
    simp [removePlace]
  | cons y ys ih =>
    dsimp [removePlace]
    cases h : dec y a with
    | isTrue hy =>
      subst hy
      constructor
      · intro hx; exact List.mem_cons_of_mem y hx
      · intro hx
        cases hx with
        | head => exact False.elim (hne rfl)
        | tail _ hxs => exact hxs
    | isFalse _ =>
      constructor
      · intro hx
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ hxs => exact List.mem_cons_of_mem y (ih.mp hxs)
      · intro hx
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ hxs => exact List.mem_cons_of_mem y (ih.mpr hxs)

private theorem not_mem_removePlace_self {Place : Type} (dec : DecidableEq Place)
    (a : Place) :
    ∀ L : List Place, L.Nodup → a ∉ removePlace dec a L := by
  intro L hnd
  induction L with
  | nil => simp [removePlace]
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hy_not_mem, hys_nd⟩
    dsimp [removePlace]
    cases h : dec y a with
    | isTrue hy =>
      subst hy
      exact hy_not_mem
    | isFalse hne =>
      intro hmem
      cases hmem with
      | head => exact hne rfl
      | tail _ hxs => exact ih hys_nd hxs

private theorem nodup_removePlace {Place : Type} (dec : DecidableEq Place)
    (a : Place) :
    ∀ L : List Place, L.Nodup → (removePlace dec a L).Nodup := by
  intro L hnd
  induction L with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hy_not_mem, hys_nd⟩
    dsimp [removePlace]
    cases h : dec y a with
    | isTrue _ => exact hys_nd
    | isFalse hne =>
      refine List.nodup_cons.mpr ⟨?_, ih hys_nd⟩
      intro hmem
      exact hy_not_mem ((mem_removePlace_of_ne dec hne ys).mp hmem)

private theorem listSum_congr {Place Qt : Type} (Q : AbGroup Qt)
    (L : List Place) (f g : Place → Qt) (h : ∀ v, v ∈ L → f v = g v) :
    listSum Q L f = listSum Q L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    dsimp [listSum]
    rw [h x List.mem_cons_self, ih (fun v hv => h v (List.mem_cons_of_mem x hv))]

private theorem listSum_zero {Place Qt : Type} (Q : AbGroup Qt)
    (L : List Place) (f : Place → Qt) (h : ∀ v, v ∈ L → f v = Q.zero) :
    listSum Q L f = Q.zero := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    dsimp [listSum]
    rw [h x List.mem_cons_self, Q.zero_add, ih (fun v hv => h v (List.mem_cons_of_mem x hv))]

private theorem listSum_add {Place Qt : Type} (Q : AbGroup Qt)
    (L : List Place) (f g : Place → Qt) :
    listSum Q L (fun v => Q.add (f v) (g v)) =
      Q.add (listSum Q L f) (listSum Q L g) := by
  induction L with
  | nil => exact (Q.zero_add Q.zero).symm
  | cons x xs ih =>
    dsimp [listSum]
    rw [ih, Q.add_assoc, ← Q.add_assoc (g x), Q.add_comm (g x) (listSum Q xs f),
        Q.add_assoc (listSum Q xs f), ← Q.add_assoc]

private theorem listSum_removePlace {Place Qt : Type} (dec : DecidableEq Place)
    (Q : AbGroup Qt) (a : Place) (f : Place → Qt) :
    ∀ L : List Place, L.Nodup → a ∈ L →
      listSum Q L f = Q.add (f a) (listSum Q (removePlace dec a L) f) := by
  intro L hnd ha
  induction L with
  | nil => cases ha
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨_, hys_nd⟩
    dsimp [removePlace, listSum]
    cases h : dec y a with
    | isTrue hy =>
      subst hy
      rfl
    | isFalse hne =>
      have ha_ys : a ∈ ys := by
        cases ha with
        | head => exact False.elim (hne rfl)
        | tail _ hmem => exact hmem
      dsimp [listSum]
      rw [ih hys_nd ha_ys, ← Q.add_assoc, Q.add_comm (f y) (f a), Q.add_assoc]

private def memDec {Place : Type} (dec : DecidableEq Place) (a : Place) :
    (L : List Place) → Decidable (a ∈ L)
  | [] => isFalse (fun h => by cases h)
  | x :: xs =>
    match dec a x with
    | isTrue h => isTrue (h ▸ List.mem_cons_self)
    | isFalse hne =>
      match memDec dec a xs with
      | isTrue hmem => isTrue (List.mem_cons_of_mem x hmem)
      | isFalse hnmem => isFalse (fun h => by
          cases h with
          | head => exact hne rfl
          | tail _ hxs => exact hnmem hxs)

private theorem listSum_eq_of_supp {Place Qt : Type} (dec : DecidableEq Place)
    (Q : AbGroup Qt) :
    ∀ (L1 L2 : List Place) (f : Place → Qt),
      L1.Nodup → L2.Nodup →
      (∀ v, v ∉ L1 → f v = Q.zero) →
      (∀ v, v ∉ L2 → f v = Q.zero) →
      listSum Q L1 f = listSum Q L2 f := by
  intro L1
  induction L1 with
  | nil =>
    intro L2 f _ _ h1 _
    dsimp [listSum]
    exact (listSum_zero Q L2 f (fun v _ => h1 v (fun hm => by cases hm))).symm
  | cons a as ih =>
    intro L2 f hnd1 hnd2 h1 h2
    rcases List.nodup_cons.mp hnd1 with ⟨ha_not_as, has_nd⟩
    let f' : Place → Qt := fun v => match dec v a with | isTrue _ => Q.zero | isFalse _ => f v
    have has_eq : listSum Q as f = listSum Q as f' := by
      apply listSum_congr
      intro v hv
      dsimp [f']
      cases h : dec v a with
      | isTrue hveq => subst hveq; exact False.elim (ha_not_as hv)
      | isFalse _ => rfl
    have h1' : ∀ v, v ∉ as → f' v = Q.zero := by
      intro v hv
      dsimp [f']
      cases h : dec v a with
      | isTrue _ => rfl
      | isFalse hne =>
        apply h1 v
        intro hm
        cases hm with
        | head => exact hne rfl
        | tail _ hmem => exact hv hmem
    cases memDec dec a L2 with
    | isTrue ha_L2 =>
      rw [listSum_removePlace dec Q a f L2 hnd2 ha_L2]
      dsimp [listSum]
      have hrem_nd : (removePlace dec a L2).Nodup := nodup_removePlace dec a L2 hnd2
      have hrem_eq : listSum Q (removePlace dec a L2) f =
          listSum Q (removePlace dec a L2) f' := by
        apply listSum_congr
        intro v hv
        dsimp [f']
        cases h : dec v a with
        | isTrue hveq =>
          subst hveq
          exact False.elim (not_mem_removePlace_self dec v L2 hnd2 hv)
        | isFalse _ => rfl
      have h2' : ∀ v, v ∉ removePlace dec a L2 → f' v = Q.zero := by
        intro v hv
        dsimp [f']
        cases h : dec v a with
        | isTrue _ => rfl
        | isFalse hne =>
          apply h2 v
          intro hm
          exact hv ((mem_removePlace_of_ne dec hne L2).mpr hm)
      rw [has_eq, hrem_eq, ih (removePlace dec a L2) f' has_nd hrem_nd h1' h2']
    | isFalse ha_not_L2 =>
      dsimp [listSum]
      rw [h2 a ha_not_L2, Q.zero_add, has_eq]
      have hL2_eq : listSum Q L2 f = listSum Q L2 f' := by
        apply listSum_congr
        intro v hv
        dsimp [f']
        cases h : dec v a with
        | isTrue hveq => subst hveq; exact False.elim (ha_not_L2 hv)
        | isFalse _ => rfl
      have h2' : ∀ v, v ∉ L2 → f' v = Q.zero := by
        intro v hv
        dsimp [f']
        cases h : dec v a with
        | isTrue _ => rfl
        | isFalse _ => exact h2 v hv
      rw [hL2_eq]
      exact ih L2 f' has_nd hnd2 h1' h2'

private def unionNodup {Place : Type} (dec : DecidableEq Place) :
    List Place → List Place → List Place
  | [], L2 => L2
  | x :: xs, L2 =>
    let rest := unionNodup dec xs L2
    match memDec dec x rest with
    | isTrue _ => rest
    | isFalse _ => x :: rest

private theorem nodup_unionNodup {Place : Type} (dec : DecidableEq Place)
    (L1 L2 : List Place) (hnd2 : L2.Nodup) :
    (unionNodup dec L1 L2).Nodup := by
  induction L1 with
  | nil => exact hnd2
  | cons x xs ih =>
    dsimp [unionNodup]
    cases h : memDec dec x (unionNodup dec xs L2) with
    | isTrue _ => exact ih
    | isFalse hnot => exact List.nodup_cons.mpr ⟨hnot, ih⟩

private theorem mem_unionNodup_left {Place : Type} (dec : DecidableEq Place)
    (L1 L2 : List Place) {v : Place} (hv : v ∈ L1) :
    v ∈ unionNodup dec L1 L2 := by
  induction L1 with
  | nil => cases hv
  | cons x xs ih =>
    dsimp [unionNodup]
    cases hv with
    | head =>
      cases h : memDec dec v (unionNodup dec xs L2) with
      | isTrue hm => exact hm
      | isFalse _ => exact List.mem_cons_self
    | tail _ hxs =>
      cases h : memDec dec x (unionNodup dec xs L2) with
      | isTrue _ => exact ih hxs
      | isFalse _ => exact List.mem_cons_of_mem x (ih hxs)

private theorem mem_unionNodup_right {Place : Type} (dec : DecidableEq Place)
    (L1 L2 : List Place) {v : Place} (hv : v ∈ L2) :
    v ∈ unionNodup dec L1 L2 := by
  induction L1 with
  | nil => exact hv
  | cons x xs ih =>
    dsimp [unionNodup]
    cases h : memDec dec x (unionNodup dec xs L2) with
    | isTrue _ => exact ih
    | isFalse _ => exact List.mem_cons_of_mem x ih

/-! ### Section 3: Part 1 — Brauer-Manin fundamentals and trivial-Brauer collapse -/

private theorem brauerOrthogonal_of_const {D : BrauerReciprocityData}
    {S : BrauerManinSystem D} (P : AdelicPt D S) (A : S.BrVt)
    (hconst : IsConstantBrauer D S A) :
    BrauerOrthogonal D S A P := by
  rcases hconst with ⟨α, rfl⟩
  intro L hnd hsupp
  rcases D.global_reciprocity α with ⟨L0, hnd0, hsupp0, hsum0⟩
  have hsupp' : ∀ v, v ∉ L → (D.inv v).toFun ((D.loc v).toFun α) = D.QmodZ.zero := by
    intro v hv
    rw [← S.eval_const v α (P.1 v)]
    exact hsupp v hv
  rw [listSum_congr D.QmodZ L _ (fun v => (D.inv v).toFun ((D.loc v).toFun α))
        (fun v _ => by rw [S.eval_const]),
      listSum_eq_of_supp D.decPlace D.QmodZ L L0 _ hnd hnd0 hsupp' hsupp0, hsum0]

private theorem brauerOrthogonal_add_const {D : BrauerReciprocityData}
    {S : BrauerManinSystem D} (P : AdelicPt D S) (C B : S.BrVt)
    (hC : IsConstantBrauer D S C) (hB : BrauerOrthogonal D S B P) :
    BrauerOrthogonal D S (S.BrV.add C B) P := by
  intro L hnd hsupp
  rcases S.eval_fin_supp C P with ⟨LC, hndC, hsuppC⟩
  rcases S.eval_fin_supp B P with ⟨LB, hndB, hsuppB⟩
  let U := unionNodup D.decPlace LC LB
  have hndU : U.Nodup := nodup_unionNodup D.decPlace LC LB hndB
  have hUC : ∀ v, v ∉ U → (D.inv v).toFun (S.eval v C (P.1 v)) = D.QmodZ.zero :=
    fun v hv => hsuppC v (fun hm => hv (mem_unionNodup_left D.decPlace LC LB hm))
  have hUB : ∀ v, v ∉ U → (D.inv v).toFun (S.eval v B (P.1 v)) = D.QmodZ.zero :=
    fun v hv => hsuppB v (fun hm => hv (mem_unionNodup_right D.decPlace LC LB hm))
  have hU_add : ∀ v, v ∉ U →
      (D.inv v).toFun (S.eval v (S.BrV.add C B) (P.1 v)) = D.QmodZ.zero := by
    intro v hv
    rw [S.eval_add, (D.inv v).map_add, hUC v hv, hUB v hv, D.QmodZ.zero_add]
  rw [listSum_eq_of_supp D.decPlace D.QmodZ L U _ hnd hndU hsupp hU_add]
  have hcongr : listSum D.QmodZ U (fun v => (D.inv v).toFun (S.eval v (S.BrV.add C B) (P.1 v))) =
      listSum D.QmodZ U (fun v => D.QmodZ.add
        ((D.inv v).toFun (S.eval v C (P.1 v)))
        ((D.inv v).toFun (S.eval v B (P.1 v)))) := by
    apply listSum_congr
    intro v _
    rw [S.eval_add, (D.inv v).map_add]
  rw [hcongr, listSum_add, brauerOrthogonal_of_const P C hC U hndU hUC,
      hB U hndU hUB, D.QmodZ.zero_add]

private theorem prove_part1 : part1_brauer_manin_fundamentals := by
  intro D S
  have h1 : ∀ P : S.RatPt, InBrauerManinSet D S (diagAdelic D S P) := by
    intro P A L hnd hsupp
    rcases S.eval_rat A P with ⟨α, hα⟩
    rcases D.global_reciprocity α with ⟨L0, hnd0, hsupp0, hsum0⟩
    have hsupp' : ∀ v, v ∉ L → (D.inv v).toFun ((D.loc v).toFun α) = D.QmodZ.zero := by
      intro v hv
      rw [← hα v]
      exact hsupp v hv
    rw [listSum_congr D.QmodZ L _ (fun v => (D.inv v).toFun ((D.loc v).toFun α))
          (fun v _ => by dsimp [diagAdelic]; rw [hα v]),
        listSum_eq_of_supp D.decPlace D.QmodZ L L0 _ hnd hnd0 hsupp' hsupp0, hsum0]
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · intro hempty P
    exact hempty (diagAdelic D S P) (h1 P)
  · intro P A hconst
    exact brauerOrthogonal_of_const P A hconst
  · intro P A1 A2 hdiff
    constructor
    · intro hA1
      have hneg_const : IsConstantBrauer D S (S.BrV.neg (S.BrV.sub A1 A2)) := by
        rcases hdiff with ⟨α, hα⟩
        refine ⟨D.BrK.neg α, ?_⟩
        rw [hom_map_neg, hα]
      have hA2_eq : A2 = S.BrV.add (S.BrV.neg (S.BrV.sub A1 A2)) A1 :=
        (ab_neg_sub_add_cancel S.BrV A1 A2).symm
      rw [hA2_eq]
      exact brauerOrthogonal_add_const P (S.BrV.neg (S.BrV.sub A1 A2)) A1 hneg_const hA1
    · intro hA2
      have hA1_eq : A1 = S.BrV.add (S.BrV.sub A1 A2) A2 :=
        (ab_sub_add_cancel S.BrV A1 A2).symm
      rw [hA1_eq]
      exact brauerOrthogonal_add_const P (S.BrV.sub A1 A2) A2 hdiff hA2
  · intro hall P A
    exact brauerOrthogonal_of_const P A (hall A)

/-! ### Section 4: Part 2 — Strict inclusion `V(K) ⊊ V(A_K)^Br = V(A_K)` -/

private theorem prove_part2 : part2_strict_inclusion_vs_rational := by
  intro D S hproper hall v1 v2 P Q hv12 hinj1 hsep2
  let f : ∀ v : D.Place, S.LocPt v := fun v =>
    match D.decPlace v v1 with
    | isTrue h => h.symm ▸ S.embed v1 P
    | isFalse _ => S.embed v Q
  let R : AdelicPt D S := ⟨f, hproper f⟩
  refine ⟨R, ?_, ?_⟩
  · intro A
    exact brauerOrthogonal_of_const R A (hall A)
  · intro T hTR
    have h1 : S.embed v1 T = f v1 := congrArg (fun X => X.1 v1) hTR
    have hf1 : f v1 = S.embed v1 P := by
      dsimp [f]
      cases h : D.decPlace v1 v1 with
      | isTrue _ => rfl
      | isFalse hne => exact False.elim (hne rfl)
    rw [hf1] at h1
    have hTP : T = P := hinj1 T P h1
    have h2 : S.embed v2 T = f v2 := congrArg (fun X => X.1 v2) hTR
    have hf2 : f v2 = S.embed v2 Q := by
      dsimp [f]
      cases h : D.decPlace v2 v1 with
      | isTrue hEq => exact False.elim (hv12 hEq.symm)
      | isFalse _ => rfl
    rw [hf2, hTP] at h2
    exact hsep2 h2

/-! ### Section 5: Concrete Z/2 global reciprocity data (shared by Parts 3 and 4) -/

private def z2AbGroup : AbGroup Bool where
  zero := false
  add := xor
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

private abbrev GlobalBrZ2 : Type :=
  { f : Nat → Bool // (∀ n : Nat, 2 ≤ n → f n = false) ∧ xor (f 0) (f 1) = false }

private def globalBrZ2AbGroup : AbGroup GlobalBrZ2 where
  zero := ⟨fun _ => false, ⟨fun _ _ => rfl, rfl⟩⟩
  add a b := ⟨fun n => xor (a.1 n) (b.1 n),
    ⟨fun n hn => by dsimp only; rw [a.2.1 n hn, b.2.1 n hn]; rfl,
     by
       have ha := a.2.2
       have hb := b.2.2
       cases ha0 : a.1 0 <;> cases ha1 : a.1 1 <;>
         cases hb0 : b.1 0 <;> cases hb1 : b.1 1 <;>
         simp_all⟩⟩
  neg a := a
  add_assoc a b c := Subtype.ext (funext fun n => z2AbGroup.add_assoc (a.1 n) (b.1 n) (c.1 n))
  zero_add a := Subtype.ext (funext fun n => z2AbGroup.zero_add (a.1 n))
  add_left_neg a := Subtype.ext (funext fun n => z2AbGroup.add_left_neg (a.1 n))
  add_comm a b := Subtype.ext (funext fun n => z2AbGroup.add_comm (a.1 n) (b.1 n))

private theorem nodup_zero_one : ([0, 1] : List Nat).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_nil⟩⟩
  · intro h
    cases h with
    | tail _ h' => cases h'
  · intro h
    cases h

private theorem nodup_zero : ([0] : List Nat).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_nil⟩
  intro h
  cases h

private def z2ReciprocityData : BrauerReciprocityData where
  Place := Nat
  decPlace := inferInstance
  BrKt := GlobalBrZ2
  BrK := globalBrZ2AbGroup
  BrKv := fun _ => Bool
  BrKvGrp := fun _ => z2AbGroup
  QZt := Bool
  QmodZ := z2AbGroup
  loc := fun v => {
    toFun := fun α => α.1 v
    map_add := fun _ _ => rfl
  }
  inv := fun _ => {
    toFun := id
    map_add := fun _ _ => rfl
  }
  global_reciprocity := fun α => by
    refine ⟨[0, 1], ?_, ?_, ?_⟩
    · exact nodup_zero_one
    · intro (v : Nat) hv
      apply α.2.1 v
      match v with
      | 0 => exact False.elim (hv List.mem_cons_self)
      | 1 => exact False.elim (hv (List.mem_cons_of_mem (0 : Nat) List.mem_cons_self))
      | k + 2 => exact Nat.le_add_left 2 k
    · dsimp [listSum, z2AbGroup]
      rw [Bool.xor_false]
      exact α.2.2

/-! ### Section 6: Part 3 — Concrete smooth projective quadric `x^2 + y^2 = z^2` -/

private def pythRel (p q : PythagoreanTriple) : Prop :=
  p.x * q.z = q.x * p.z ∧ p.y * q.z = q.y * p.z

private theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) :
    a = b := by
  have hsub : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with hab | hc0
  · exact Int.sub_eq_zero.mp hab
  · exact False.elim (hc hc0)

private def pythSetoid : Setoid PythagoreanTriple where
  r := pythRel
  iseqv := {
    refl := fun _ => ⟨rfl, rfl⟩
    symm := fun h => ⟨h.1.symm, h.2.symm⟩
    trans := fun {p q r} hpq hqr => by
      constructor
      · apply int_mul_right_cancel q.z_ne_zero
        calc
          p.x * r.z * q.z = (p.x * q.z) * r.z := by
            rw [Int.mul_assoc, Int.mul_comm r.z q.z, ← Int.mul_assoc]
          _ = (q.x * p.z) * r.z := by rw [hpq.1]
          _ = (q.x * r.z) * p.z := by
            rw [Int.mul_assoc, Int.mul_comm p.z r.z, ← Int.mul_assoc]
          _ = (r.x * q.z) * p.z := by rw [hqr.1]
          _ = r.x * p.z * q.z := by
            rw [Int.mul_assoc, Int.mul_comm q.z p.z, ← Int.mul_assoc]
      · apply int_mul_right_cancel q.z_ne_zero
        calc
          p.y * r.z * q.z = (p.y * q.z) * r.z := by
            rw [Int.mul_assoc, Int.mul_comm r.z q.z, ← Int.mul_assoc]
          _ = (q.y * p.z) * r.z := by rw [hpq.2]
          _ = (q.y * r.z) * p.z := by
            rw [Int.mul_assoc, Int.mul_comm p.z r.z, ← Int.mul_assoc]
          _ = (r.y * q.z) * p.z := by rw [hqr.2]
          _ = r.y * p.z * q.z := by
            rw [Int.mul_assoc, Int.mul_comm q.z p.z, ← Int.mul_assoc]
  }

private def PythPt : Type := Quotient pythSetoid

private def quadricSystem : BrauerManinSystem z2ReciprocityData where
  RatPt := PythPt
  LocPt := fun _ => PythPt
  embed := fun _ x => x
  isAdelic := fun _ => True
  diag_adelic := fun _ => trivial
  BrVt := GlobalBrZ2
  BrV := globalBrZ2AbGroup
  constMap := {
    toFun := id
    map_add := fun _ _ => rfl
  }
  eval := fun v A _ => A.1 v
  eval_add := fun _ _ _ _ => rfl
  eval_const := fun _ _ _ => rfl
  eval_rat := fun A _ => ⟨A, fun _ => rfl⟩
  eval_fin_supp := fun A _ => by
    refine ⟨([0, 1] : List Nat), ?_, ?_⟩
    · exact nodup_zero_one
    · intro (v : Nat) hv
      apply A.2.1 v
      match v with
      | 0 => exact False.elim (hv List.mem_cons_self)
      | 1 => exact False.elim (hv (List.mem_cons_of_mem (0 : Nat) List.mem_cons_self))
      | k + 2 => exact Nat.le_add_left 2 k

private theorem prove_part3 : part3_concrete_quadric := by
  let ι : PythagoreanTriple → quadricSystem.RatPt := Quotient.mk pythSetoid
  have hall : ∀ A : quadricSystem.BrVt, IsConstantBrauer z2ReciprocityData quadricSystem A :=
    fun A => ⟨A, rfl⟩
  have hBM_all : ∀ P : AdelicPt z2ReciprocityData quadricSystem,
      InBrauerManinSet z2ReciprocityData quadricSystem P :=
    (prove_part1 z2ReciprocityData quadricSystem).2.2.2.2 hall
  let p0 : PythagoreanTriple := ⟨1, 0, 1, by decide, by decide⟩
  let p1 : PythagoreanTriple := ⟨0, 1, 1, by decide, by decide⟩
  have hp01 : ι p0 ≠ ι p1 := by
    intro h
    have hrel : pythRel p0 p1 := Quotient.exact h
    have h10 : (1 : Int) * 1 = 0 * 1 := hrel.1
    exact (by decide : ¬ ((1 : Int) * 1 = 0 * 1)) h10
  have hstrict : ∃ R : AdelicPt z2ReciprocityData quadricSystem,
      InBrauerManinSet z2ReciprocityData quadricSystem R ∧
      ∀ T : quadricSystem.RatPt, diagAdelic z2ReciprocityData quadricSystem T ≠ R :=
    prove_part2 z2ReciprocityData quadricSystem (fun _ => trivial) hall
      (0 : Nat) (1 : Nat) (ι p0) (ι p1) Nat.zero_ne_one (fun _ _ h => h) hp01
  let α1 : GlobalBrZ2 := ⟨fun n => match n with | 0 => true | 1 => true | _ + 2 => false,
    ⟨fun n hn => by
        match n with
        | 0 => cases hn
        | 1 => cases hn with | step h' => cases h'
        | _ + 2 => rfl,
     rfl⟩⟩
  have hα1 : α1 ≠ z2ReciprocityData.BrK.zero := by
    intro h
    have h0 : α1.1 0 = z2ReciprocityData.BrK.zero.1 0 := congrArg (fun x => x.1 0) h
    exact Bool.noConfusion h0
  refine ⟨z2ReciprocityData, quadricSystem, ι, ?_, ?_, ⟨α1, hα1⟩, hall, hBM_all, hstrict⟩
  · intro p q
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  · intro r
    exact Quotient.inductionOn r (fun p => ⟨p, rfl⟩)

/-! ### Section 7: Part 4 — Non-trivial Brauer-Manin obstruction contrast -/

private abbrev LocalBrZ2 : Type :=
  { f : Nat → Bool // ∀ n : Nat, 2 ≤ n → f n = false }

private def localBrZ2AbGroup : AbGroup LocalBrZ2 where
  zero := ⟨fun _ => false, fun _ _ => rfl⟩
  add a b := ⟨fun n => xor (a.1 n) (b.1 n),
    fun n hn => by dsimp only; rw [a.2 n hn, b.2 n hn]; rfl⟩
  neg a := a
  add_assoc a b c := Subtype.ext (funext fun n => z2AbGroup.add_assoc (a.1 n) (b.1 n) (c.1 n))
  zero_add a := Subtype.ext (funext fun n => z2AbGroup.zero_add (a.1 n))
  add_left_neg a := Subtype.ext (funext fun n => z2AbGroup.add_left_neg (a.1 n))
  add_comm a b := Subtype.ext (funext fun n => z2AbGroup.add_comm (a.1 n) (b.1 n))

private def obstructedSystem : BrauerManinSystem z2ReciprocityData where
  RatPt := Empty
  LocPt := fun _ => Unit
  embed := fun _ e => Empty.elim e
  isAdelic := fun _ => True
  diag_adelic := fun e => Empty.elim e
  BrVt := LocalBrZ2
  BrV := localBrZ2AbGroup
  constMap := {
    toFun := fun α => ⟨α.1, α.2.1⟩
    map_add := fun _ _ => rfl
  }
  eval := fun v A _ => A.1 v
  eval_add := fun _ _ _ _ => rfl
  eval_const := fun _ _ _ => rfl
  eval_rat := fun _ e => Empty.elim e
  eval_fin_supp := fun A _ => by
    refine ⟨([0, 1] : List Nat), ?_, ?_⟩
    · exact nodup_zero_one
    · intro (v : Nat) hv
      apply A.2 v
      match v with
      | 0 => exact False.elim (hv List.mem_cons_self)
      | 1 => exact False.elim (hv (List.mem_cons_of_mem (0 : Nat) List.mem_cons_self))
      | k + 2 => exact Nat.le_add_left 2 k

private theorem prove_part4 : part4_nontrivial_brauer_obstruction := by
  let A_obs : LocalBrZ2 := ⟨fun n => match n with | 0 => true | _ + 1 => false,
    fun n hn => by
      match n with
      | 0 => cases hn
      | _ + 1 => rfl⟩
  have hnonconst : ¬ IsConstantBrauer z2ReciprocityData obstructedSystem A_obs := by
    rintro ⟨α, hα⟩
    have h0 : α.1 0 = true := congrArg (fun x => x.1 0) hα
    have h1 : α.1 1 = false := congrArg (fun x => x.1 1) hα
    have hrec := α.2.2
    rw [h0, h1] at hrec
    exact Bool.noConfusion hrec
  have hempty_BM : ∀ P : AdelicPt z2ReciprocityData obstructedSystem,
      ¬ InBrauerManinSet z2ReciprocityData obstructedSystem P := by
    intro P hP
    have horth := hP A_obs ([0] : List Nat)
      nodup_zero
      (fun (v : Nat) hv => by
        match v with
        | 0 => exact False.elim (hv List.mem_cons_self)
        | _ + 1 => rfl)
    dsimp [listSum, z2AbGroup, obstructedSystem, z2ReciprocityData, A_obs] at horth
    exact Bool.noConfusion horth
  exact ⟨z2ReciprocityData, obstructedSystem,
    ⟨⟨fun _ => (), trivial⟩⟩,
    ⟨A_obs, hnonconst⟩,
    hempty_BM,
    (prove_part1 z2ReciprocityData obstructedSystem).2.1 hempty_BM⟩

end OMA.P_mo_364205

theorem OMA.solution : type_of% @OMA.S_mo_364205.main :=
  ⟨OMA.P_mo_364205.prove_part1,
   OMA.P_mo_364205.prove_part2,
   OMA.P_mo_364205.prove_part3,
   OMA.P_mo_364205.prove_part4⟩
