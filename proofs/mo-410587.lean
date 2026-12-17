import OMAStatements.S_mo_410587

open OMA.S_mo_410587

/-! ### Part 0: Basic group, module, and finite-support primitives -/

private theorem grp_mul_inv_cancel (G : Grp) (a : G.Carrier) : G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.inv a) = G.one := G.inv_mul_cancel (G.inv a)
  calc
    G.mul a (G.inv a)
      = G.mul G.one (G.mul a (G.inv a)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by rw [h1]
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) (G.mul a (G.inv a))) := G.mul_assoc _ _ _
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.mul (G.inv a) a) (G.inv a)) := by rw [G.mul_assoc]
    _ = G.mul (G.inv (G.inv a)) (G.mul G.one (G.inv a)) := by rw [G.inv_mul_cancel]
    _ = G.mul (G.inv (G.inv a)) (G.inv a) := by rw [G.one_mul]
    _ = G.one := h1

private theorem grp_mul_left_cancel (G : Grp) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h' := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at h'
  exact h'

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.inv_mul_cancel G.one
  rw [G.mul_one] at h
  exact h

private theorem grp_inv_mul (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_mul_left_cancel G (a := G.mul a b)
  rw [grp_mul_inv_cancel, G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a),
      grp_mul_inv_cancel, G.one_mul, grp_mul_inv_cancel]

private theorem grpHom_map_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  apply grp_mul_left_cancel H (a := f.toFun G.one)
  rw [← f.map_mul, G.mul_one, H.mul_one]

private theorem grpHom_map_inv {G H : Grp} (f : GrpHom G H) (a : G.Carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply grp_mul_left_cancel H (a := f.toFun a)
  rw [← f.map_mul, grp_mul_inv_cancel, grpHom_map_one, grp_mul_inv_cancel]

private theorem mod_add_zero {G : Grp} (M : GModule G) (a : M.Carrier) :
    M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_neg_cancel {G : Grp} (M : GModule G) (a : M.Carrier) :
    M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.neg_add_cancel]

private theorem mod_add_left_cancel {G : Grp} (M : GModule G) {a b c : M.Carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h' := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add_cancel, M.zero_add, M.zero_add] at h'
  exact h'

private theorem mod_add_four {G : Grp} (M : GModule G) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  calc
    M.add (M.add a b) (M.add c d)
      = M.add a (M.add b (M.add c d)) := M.add_assoc a b (M.add c d)
    _ = M.add a (M.add (M.add b c) d) := by rw [← M.add_assoc b c d]
    _ = M.add a (M.add (M.add c b) d) := by rw [M.add_comm b c]
    _ = M.add a (M.add c (M.add b d)) := by rw [M.add_assoc c b d]
    _ = M.add (M.add a c) (M.add b d) := (M.add_assoc a c (M.add b d)).symm

private theorem mod_neg_zero {G : Grp} (M : GModule G) : M.neg M.zero = M.zero := by
  have h := M.neg_add_cancel M.zero
  rw [mod_add_zero] at h
  exact h

private theorem mod_neg_add {G : Grp} (M : GModule G) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  apply mod_add_left_cancel M (a := M.add a b)
  rw [mod_add_neg_cancel, mod_add_four, mod_add_neg_cancel, mod_add_neg_cancel, M.zero_add]

private theorem mod_act_zero {G : Grp} (M : GModule G) (g : G.Carrier) :
    M.act g M.zero = M.zero := by
  apply mod_add_left_cancel M (a := M.act g M.zero)
  rw [← M.act_add, M.zero_add, mod_add_zero]

private theorem mod_act_neg {G : Grp} (M : GModule G) (g : G.Carrier) (x : M.Carrier) :
    M.act g (M.neg x) = M.neg (M.act g x) := by
  apply mod_add_left_cancel M (a := M.act g x)
  rw [← M.act_add, mod_add_neg_cancel, mod_act_zero, mod_add_neg_cancel]

private theorem modHom_map_zero {G : Grp} {M N : GModule G} (f : GModHom M N) :
    f.toFun M.zero = N.zero := by
  apply mod_add_left_cancel N (a := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, mod_add_zero]

private theorem modHom_map_neg {G : Grp} {M N : GModule G} (f : GModHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_add_left_cancel N (a := f.toFun x)
  rw [← f.map_add, mod_add_neg_cancel, modHom_map_zero, mod_add_neg_cancel]

private def modHomComp {G : Grp} {A B C : GModule G}
    (g : GModHom B C) (f : GModHom A B) : GModHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_act r x := by rw [f.map_act, g.map_act]

private def modHomId {G : Grp} (M : GModule G) : GModHom M M where
  toFun x := x
  map_add _ _ := rfl
  map_act _ _ := rfl

private def modHomZero {G : Grp} (M N : GModule G) : GModHom M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add N.zero).symm
  map_act g _ := (mod_act_zero N g).symm

private structure GModIso {G : Grp} (M N : GModule G) where
  toHom : GModHom M N
  invHom : GModHom N M
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

private def gModIsoSymm {G : Grp} {M N : GModule G} (e : GModIso M N) : GModIso N M where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def gModIsoTrans {G : Grp} {A B C : GModule G}
    (e1 : GModIso A B) (e2 : GModIso B C) : GModIso A C where
  toHom := modHomComp e2.toHom e1.toHom
  invHom := modHomComp e1.invHom e2.invHom
  left_inv x := by simp only [modHomComp, e2.left_inv, e1.left_inv]
  right_inv z := by simp only [modHomComp, e1.right_inv, e2.right_inv]

private def zeroMod (G : Grp) : GModule G where
  Carrier := Unit
  add _ _ := ()
  zero := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl
  act _ _ := ()
  one_act _ := rfl
  mul_act _ _ _ := rfl
  act_add _ _ _ := rfl

private theorem zeroMod_isProjective (G : Grp) : IsProjective G (zeroMod G) := by
  intro A B f _ g
  refine ⟨modHomZero (zeroMod G) A, ?_⟩
  intro x
  cases x
  exact (modHom_map_zero f).trans (modHom_map_zero g).symm

private def directSumMod {G : Grp} (M N : GModule G) : GModule G where
  Carrier := M.Carrier × N.Carrier
  add x y := (M.add x.1 y.1, N.add x.2 y.2)
  zero := (M.zero, N.zero)
  neg x := (M.neg x.1, N.neg x.2)
  add_assoc _ _ _ := Prod.ext (M.add_assoc _ _ _) (N.add_assoc _ _ _)
  zero_add _ := Prod.ext (M.zero_add _) (N.zero_add _)
  add_comm _ _ := Prod.ext (M.add_comm _ _) (N.add_comm _ _)
  neg_add_cancel _ := Prod.ext (M.neg_add_cancel _) (N.neg_add_cancel _)
  act g x := (M.act g x.1, N.act g x.2)
  one_act _ := Prod.ext (M.one_act _) (N.one_act _)
  mul_act _ _ _ := Prod.ext (M.mul_act _ _ _) (N.mul_act _ _ _)
  act_add _ _ _ := Prod.ext (M.act_add _ _ _) (N.act_add _ _ _)

private def directSumInl {G : Grp} (M N : GModule G) : GModHom M (directSumMod M N) where
  toFun x := (x, N.zero)
  map_add _ _ := Prod.ext rfl (N.zero_add N.zero).symm
  map_act g _ := Prod.ext rfl (mod_act_zero N g).symm

private def directSumInr {G : Grp} (M N : GModule G) : GModHom N (directSumMod M N) where
  toFun y := (M.zero, y)
  map_add _ _ := Prod.ext (M.zero_add M.zero).symm rfl
  map_act g _ := Prod.ext (mod_act_zero M g).symm rfl

private def directSumFst {G : Grp} (M N : GModule G) : GModHom (directSumMod M N) M where
  toFun x := x.1
  map_add _ _ := rfl
  map_act _ _ := rfl

private def directSumSnd {G : Grp} (M N : GModule G) : GModHom (directSumMod M N) N where
  toFun x := x.2
  map_add _ _ := rfl
  map_act _ _ := rfl

private def directSumPair {G : Grp} {A M N : GModule G}
    (f : GModHom A M) (g : GModHom A N) : GModHom A (directSumMod M N) where
  toFun a := (f.toFun a, g.toFun a)
  map_add x y := Prod.ext (f.map_add x y) (g.map_add x y)
  map_act r x := Prod.ext (f.map_act r x) (g.map_act r x)

private def directSumCopair {G : Grp} {M N B : GModule G}
    (f : GModHom M B) (g : GModHom N B) : GModHom (directSumMod M N) B where
  toFun x := B.add (f.toFun x.1) (g.toFun x.2)
  map_add x y := by
    dsimp only [directSumMod]
    rw [f.map_add, g.map_add, mod_add_four]
  map_act r x := by
    dsimp only [directSumMod]
    rw [f.map_act, g.map_act, B.act_add]

private theorem isProjective_of_iso {G : Grp} {M N : GModule G}
    (e : GModIso M N) (hM : IsProjective G M) : IsProjective G N := by
  intro A B f hf g
  rcases hM A B f hf (modHomComp g e.toHom) with ⟨h, hh⟩
  refine ⟨modHomComp h e.invHom, ?_⟩
  intro y
  have := hh (e.invHom.toFun y)
  dsimp only [modHomComp] at this ⊢
  rw [this, e.right_inv]

private theorem hasProjRes_step {G : Grp} {M : GModule G} {n : Nat}
    (h : HasProjRes G M n) : HasProjRes G M (n + 1) := by
  induction h with
  | @zero M' hP =>
    refine HasProjRes.succ M' (zeroMod G) (modHomZero (zeroMod G) M') (modHomId M') hP ?_
      (HasProjRes.zero (zeroMod_isProjective G))
    refine ⟨?_, ?_, ?_⟩
    · intro x y _; cases x; cases y; rfl
    · intro m; exact ⟨m, rfl⟩
    · intro p
      constructor
      · intro hp; exact ⟨(), hp.symm⟩
      · rintro ⟨_, hk⟩; exact hk.symm
  | succ P K i q hP hEx _ ih =>
    exact HasProjRes.succ P K i q hP hEx ih

private theorem hasProjRes_mono {G : Grp} {M : GModule G} {n m : Nat}
    (h : HasProjRes G M n) (hle : n ≤ m) : HasProjRes G M m := by
  induction hle with
  | refl => exact h
  | step _ ih => exact hasProjRes_step ih

private theorem directSum_isProjective {G : Grp} {P Q : GModule G}
    (hP : IsProjective G P) (hQ : IsProjective G Q) : IsProjective G (directSumMod P Q) := by
  intro A B f hf g
  rcases hP A B f hf (modHomComp g (directSumInl P Q)) with ⟨h1, hh1⟩
  rcases hQ A B f hf (modHomComp g (directSumInr P Q)) with ⟨h2, hh2⟩
  refine ⟨directSumCopair h1 h2, ?_⟩
  intro x
  dsimp only [directSumCopair]
  rw [f.map_add, hh1 x.1, hh2 x.2]
  exact (g.map_add (x.1, Q.zero) (P.zero, x.2)).symm.trans
    (congrArg g.toFun (Prod.ext (mod_add_zero P x.1) (Q.zero_add x.2)))

private theorem directSum_hasProjRes_proj {G : Grp} {M P : GModule G} {n : Nat}
    (hM : HasProjRes G M n) (hP : IsProjective G P) : HasProjRes G (directSumMod M P) n := by
  cases hM with
  | zero hMP => exact HasProjRes.zero (directSum_isProjective hMP hP)
  | succ F K i q hF hEx hK =>
    let i' : GModHom K (directSumMod F P) := modHomComp (directSumInl F P) i
    let q' : GModHom (directSumMod F P) (directSumMod M P) :=
      directSumPair (modHomComp q (directSumFst F P)) (directSumSnd F P)
    refine HasProjRes.succ (directSumMod F P) K i' q' (directSum_isProjective hF hP) ?_ hK
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      exact hEx.inj x y (congrArg Prod.fst hxy)
    · rintro ⟨m, p⟩
      rcases hEx.surj m with ⟨f, hf⟩
      exact ⟨(f, p), Prod.ext hf rfl⟩
    · rintro ⟨f, p⟩
      constructor
      · intro hqp
        have h1 : q.toFun f = M.zero := congrArg Prod.fst hqp
        have h2 : p = P.zero := congrArg Prod.snd hqp
        rcases (hEx.exact f).mp h1 with ⟨k, hk⟩
        exact ⟨k, Prod.ext hk h2.symm⟩
      · rintro ⟨k, hk⟩
        have h1 : i.toFun k = f := congrArg Prod.fst hk
        have h2 : P.zero = p := congrArg Prod.snd hk
        exact Prod.ext ((hEx.exact f).mpr ⟨k, h1⟩) h2.symm

/-! ### Part 1: Finite-support functions, free modules, Schanuel, and Horseshoe lemmas -/

private structure FinSupp (α : Type) (M : Type) (zero : M) where
  fn : α → M
  supp : ∃ l : List α, ∀ a, a ∉ l → fn a = zero

private theorem finSupp_ext {α M : Type} {zero : M} {f g : FinSupp α M zero}
    (h : ∀ a, f.fn a = g.fn a) : f = g := by
  cases f; cases g; congr; funext a; exact h a

private def listSum {G : Grp} (M : GModule G) : List M.Carrier → M.Carrier
  | [] => M.zero
  | x :: xs => M.add x (listSum M xs)

private theorem listSum_map_zero {G : Grp} (M : GModule G) {α : Type}
    (l : List α) (f : α → M.Carrier) (hf : ∀ a ∈ l, f a = M.zero) :
    listSum M (l.map f) = M.zero := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rw [hf a (List.Mem.head _), M.zero_add]
    exact ih (fun b hb => hf b (List.Mem.tail _ hb))

private theorem listSum_map_add {G : Grp} (M : GModule G) {α : Type}
    (l : List α) (f g : α → M.Carrier) :
    listSum M (l.map (fun a => M.add (f a) (g a))) =
      M.add (listSum M (l.map f)) (listSum M (l.map g)) := by
  induction l with
  | nil => exact (M.zero_add M.zero).symm
  | cons a as ih =>
    simp only [List.map_cons, listSum, ih]
    exact mod_add_four M (f a) (g a) (listSum M (as.map f)) (listSum M (as.map g))

private theorem listSum_map_hom {G : Grp} {M N : GModule G} (φ : GModHom M N) {α : Type}
    (l : List α) (f : α → M.Carrier) :
    φ.toFun (listSum M (l.map f)) = listSum N (l.map (fun a => φ.toFun (f a))) := by
  induction l with
  | nil => exact modHom_map_zero φ
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rw [φ.map_add, ih]

private theorem listSum_map_act {G : Grp} (M : GModule G) (g : G.Carrier) {α : Type}
    (l : List α) (f : α → M.Carrier) :
    M.act g (listSum M (l.map f)) = listSum M (l.map (fun a => M.act g (f a))) := by
  induction l with
  | nil => exact mod_act_zero M g
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rw [M.act_add, ih]

private theorem listSum_map_congr {G : Grp} (M : GModule G) {α : Type}
    (l : List α) (f g : α → M.Carrier) (h : ∀ a ∈ l, f a = g a) :
    listSum M (l.map f) = listSum M (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rw [h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]

private noncomputable def dedup {α : Type} : List α → List α
  | [] => []
  | a :: l =>
    let := Classical.propDecidable
    if a ∈ l then dedup l else a :: dedup l

private theorem mem_dedup {α : Type} {a : α} {l : List α} : a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons b bs ih =>
    dsimp only [dedup]
    split
    · next h =>
      rw [ih]
      constructor
      · intro ha; exact List.Mem.tail b ha
      · intro ha
        cases ha with
        | head => exact h
        | tail _ h' => exact h'
    · next h =>
      constructor
      · intro ha
        cases ha with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ (ih.mp h')
      · intro ha
        cases ha with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ (ih.mpr h')

private inductive NoDupList {α : Type} : List α → Prop where
  | nil : NoDupList []
  | cons {a : α} {l : List α} : a ∉ l → NoDupList l → NoDupList (a :: l)

private theorem dedup_nodup {α : Type} (l : List α) : NoDupList (dedup l) := by
  induction l with
  | nil => exact NoDupList.nil
  | cons b bs ih =>
    dsimp only [dedup]
    split
    · exact ih
    · next h =>
      exact NoDupList.cons (fun hb => h (mem_dedup.mp hb)) ih

private theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : NoDupList l) : NoDupList (l.map f) := by
  induction hnd with
  | nil => exact NoDupList.nil
  | @cons a as ha _ ih =>
    apply NoDupList.cons _ ih
    intro hm
    rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
    exact ha ((hf x a hfx) ▸ hx)

private noncomputable def removeElem {α : Type} (x : α) : List α → List α
  | [] => []
  | a :: l =>
    let := Classical.propDecidable
    if a = x then l else a :: removeElem x l

private theorem mem_removeElem {α : Type} {x y : α} {l : List α} (hnd : NoDupList l) :
    y ∈ removeElem x l ↔ y ∈ l ∧ y ≠ x := by
  induction hnd with
  | nil => simp [removeElem]
  | @cons a l ha hnd ih =>
    dsimp only [removeElem]
    split
    · next hax =>
      subst hax
      constructor
      · intro hy; exact ⟨List.Mem.tail _ hy, fun h => ha (h ▸ hy)⟩
      · rintro ⟨hy, hne⟩
        cases hy with
        | head => exact absurd rfl hne
        | tail _ h' => exact h'
    · next hax =>
      constructor
      · intro hy
        cases hy with
        | head => exact ⟨List.Mem.head _, hax⟩
        | tail _ h' =>
          rcases ih.mp h' with ⟨h1, h2⟩
          exact ⟨List.Mem.tail _ h1, h2⟩
      · rintro ⟨hy, hne⟩
        cases hy with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ (ih.mpr ⟨h', hne⟩)

private theorem nodup_removeElem {α : Type} (x : α) {l : List α} (hnd : NoDupList l) :
    NoDupList (removeElem x l) := by
  induction hnd with
  | nil => exact NoDupList.nil
  | @cons a l ha hnd ih =>
    dsimp only [removeElem]
    split
    · exact hnd
    · exact NoDupList.cons (fun h => ha ((mem_removeElem hnd).mp h).1) ih

private theorem listSum_removeElem {G : Grp} (M : GModule G) {α : Type}
    (x : α) (f : α → M.Carrier) {l : List α} (hnd : NoDupList l) (hx : x ∈ l) :
    listSum M (l.map f) = M.add (f x) (listSum M ((removeElem x l).map f)) := by
  induction hnd with
  | nil => cases hx
  | @cons a l ha hnd ih =>
    dsimp only [removeElem]
    split
    · next hax =>
      subst hax
      rfl
    · next hax =>
      have hx' : x ∈ l := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ h' => exact h'
      simp only [List.map_cons, listSum]
      rw [ih hx', ← M.add_assoc, M.add_comm (f a) (f x), M.add_assoc]

private theorem listSum_nodup_eq {G : Grp} (M : GModule G) {α : Type}
    {l1 l2 : List α} (h1 : NoDupList l1) (h2 : NoDupList l2)
    (f : α → M.Carrier)
    (hs1 : ∀ a, a ∉ l1 → f a = M.zero) (hs2 : ∀ a, a ∉ l2 → f a = M.zero) :
    listSum M (l1.map f) = listSum M (l2.map f) := by
  induction h1 generalizing l2 f with
  | nil =>
    symm
    exact listSum_map_zero M l2 f (fun a _ => hs1 a (by simp))
  | @cons a l1 ha hnd1 ih =>
    let := Classical.propDecidable
    by_cases hal2 : a ∈ l2
    · simp only [List.map_cons, listSum]
      rw [listSum_removeElem M a f h2 hal2]
      congr 1
      let g : α → M.Carrier := fun x => if x = a then M.zero else f x
      have hl1 : listSum M (l1.map f) = listSum M (l1.map g) :=
        listSum_map_congr M l1 f g (fun x hx => by
          dsimp only [g]
          by_cases hxa : x = a
          · exact absurd (hxa ▸ hx) ha
          · rw [if_neg hxa])
      have hl2 : listSum M ((removeElem a l2).map f) = listSum M ((removeElem a l2).map g) :=
        listSum_map_congr M (removeElem a l2) f g (fun x hx => by
          dsimp only [g]
          rw [if_neg ((mem_removeElem h2).mp hx).2])
      rw [hl1, hl2]
      apply ih (nodup_removeElem a h2) g
      · intro x hx
        dsimp only [g]
        by_cases hxa : x = a
        · rw [if_pos hxa]
        · rw [if_neg hxa]
          exact hs1 x (fun hx' => by cases hx' with | head => exact hxa rfl | tail _ hm => exact hx hm)
      · intro x hx
        dsimp only [g]
        by_cases hxa : x = a
        · rw [if_pos hxa]
        · rw [if_neg hxa]
          exact hs2 x (fun hx' => hx ((mem_removeElem h2).mpr ⟨hx', hxa⟩))
    · simp only [List.map_cons, listSum]
      rw [hs2 a hal2, M.zero_add]
      apply ih h2 f
      · intro x hx
        by_cases hxa : x = a
        · subst hxa; exact hs2 _ hal2
        · exact hs1 x (fun hx' => by cases hx' with | head => exact hxa rfl | tail _ hm => exact hx hm)
      · exact hs2

private noncomputable def finSuppSum {G : Grp} {α : Type} (M : GModule G)
    (f : FinSupp α M.Carrier M.zero) : M.Carrier :=
  listSum M ((dedup (Classical.choose f.supp)).map f.fn)

private theorem finSuppSum_eq_listSum {G : Grp} {α : Type} (M : GModule G)
    (f : FinSupp α M.Carrier M.zero) (l : List α) (hl : NoDupList l)
    (hsupp : ∀ a, a ∉ l → f.fn a = M.zero) :
    finSuppSum M f = listSum M (l.map f.fn) := by
  apply listSum_nodup_eq M (dedup_nodup _) hl f.fn
  · intro a ha; exact Classical.choose_spec f.supp a (fun h => ha (mem_dedup.mpr h))
  · exact hsupp

private noncomputable def singleFinSupp {α M : Type} (zero : M) (a : α) (m : M) :
    FinSupp α M zero where
  fn x := let := Classical.propDecidable; if x = a then m else zero
  supp := ⟨[a], fun x hx => by
    let := Classical.propDecidable
    by_cases h : x = a
    · exact absurd (h ▸ List.Mem.head _) hx
    · exact if_neg h⟩

private theorem finSuppSum_single {G : Grp} {α : Type} (M : GModule G) (a : α) (m : M.Carrier) :
    finSuppSum M (singleFinSupp M.zero a m) = m := by
  let := Classical.propDecidable
  have h := finSuppSum_eq_listSum M (singleFinSupp M.zero a m) [a]
    (NoDupList.cons (by simp) NoDupList.nil) (fun x hx => by
      dsimp only [singleFinSupp]
      by_cases hxa : x = a
      · exact absurd (hxa ▸ List.Mem.head _) hx
      · exact if_neg hxa)
  rw [h]
  simp only [List.map_cons, List.map_nil, listSum, singleFinSupp, ↓reduceIte, mod_add_zero]

private def finSuppAdd {G : Grp} {α : Type} (M : GModule G)
    (f g : FinSupp α M.Carrier M.zero) : FinSupp α M.Carrier M.zero where
  fn a := M.add (f.fn a) (g.fn a)
  supp := by
    rcases f.supp with ⟨lf, hlf⟩
    rcases g.supp with ⟨lg, hlg⟩
    refine ⟨lf ++ lg, fun a ha => ?_⟩
    have hf : a ∉ lf := fun h => ha (List.mem_append_left lg h)
    have hg : a ∉ lg := fun h => ha (List.mem_append_right lf h)
    rw [hlf a hf, hlg a hg, M.zero_add]

private theorem finSuppSum_add {G : Grp} {α : Type} (M : GModule G)
    (f g : FinSupp α M.Carrier M.zero) :
    finSuppSum M (finSuppAdd M f g) = M.add (finSuppSum M f) (finSuppSum M g) := by
  rcases f.supp with ⟨lf, hlf⟩
  rcases g.supp with ⟨lg, hlg⟩
  let l := dedup (lf ++ lg)
  have hnd : NoDupList l := dedup_nodup _
  have hsf : ∀ a, a ∉ l → f.fn a = M.zero :=
    fun a ha => hlf a (fun h => ha (mem_dedup.mpr (List.mem_append_left lg h)))
  have hsg : ∀ a, a ∉ l → g.fn a = M.zero :=
    fun a ha => hlg a (fun h => ha (mem_dedup.mpr (List.mem_append_right lf h)))
  have hsfg : ∀ a, a ∉ l → (finSuppAdd M f g).fn a = M.zero :=
    fun a ha => by dsimp only [finSuppAdd]; rw [hsf a ha, hsg a ha, M.zero_add]
  rw [finSuppSum_eq_listSum M (finSuppAdd M f g) l hnd hsfg,
      finSuppSum_eq_listSum M f l hnd hsf,
      finSuppSum_eq_listSum M g l hnd hsg]
  exact listSum_map_add M l f.fn g.fn

private theorem finSuppSum_add_eq {G : Grp} {α : Type} (M : GModule G)
    (f1 f2 f12 : FinSupp α M.Carrier M.zero)
    (h : ∀ a, f12.fn a = M.add (f1.fn a) (f2.fn a)) :
    finSuppSum M f12 = M.add (finSuppSum M f1) (finSuppSum M f2) := by
  have heq : f12 = finSuppAdd M f1 f2 := finSupp_ext h
  rw [heq, finSuppSum_add]

private def finSuppMap {α M N : Type} {zM : M} {zN : N}
    (φ : M → N) (hφ : φ zM = zN) (f : FinSupp α M zM) : FinSupp α N zN where
  fn a := φ (f.fn a)
  supp := by
    rcases f.supp with ⟨l, hl⟩
    exact ⟨l, fun a ha => by rw [hl a ha, hφ]⟩

private theorem finSuppSum_map_hom {G : Grp} {α : Type} {M N : GModule G}
    (φ : GModHom M N) (f : FinSupp α M.Carrier M.zero) :
    φ.toFun (finSuppSum M f) = finSuppSum N (finSuppMap φ.toFun (modHom_map_zero φ) f) := by
  rcases f.supp with ⟨l, hl⟩
  let ld := dedup l
  have hnd : NoDupList ld := dedup_nodup l
  have hsf : ∀ a, a ∉ ld → f.fn a = M.zero := fun a ha => hl a (fun h => ha (mem_dedup.mpr h))
  have hsm : ∀ a, a ∉ ld → (finSuppMap φ.toFun (modHom_map_zero φ) f).fn a = N.zero :=
    fun a ha => by dsimp only [finSuppMap]; rw [hsf a ha, modHom_map_zero]
  rw [finSuppSum_eq_listSum M f ld hnd hsf, finSuppSum_eq_listSum N _ ld hnd hsm]
  exact listSum_map_hom φ ld f.fn

private def natScale {G : Grp} (M : GModule G) : Nat → M.Carrier → M.Carrier
  | 0, _ => M.zero
  | n + 1, x => M.add x (natScale M n x)

private def zScale {G : Grp} (M : GModule G) (k : Int) (x : M.Carrier) : M.Carrier :=
  match k with
  | Int.ofNat n => natScale M n x
  | Int.negSucc n => M.neg (natScale M (n + 1) x)

private theorem natScale_add {G : Grp} (M : GModule G) (n m : Nat) (x : M.Carrier) :
    natScale M (n + m) x = M.add (natScale M n x) (natScale M m x) := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    exact (M.zero_add _).symm
  | succ n ih =>
    rw [Nat.succ_add]
    change M.add x (natScale M (n + m) x) = M.add (M.add x (natScale M n x)) (natScale M m x)
    rw [ih, M.add_assoc]

private theorem zScale_neg {G : Grp} (M : GModule G) (k : Int) (x : M.Carrier) :
    zScale M (-k) x = M.neg (zScale M k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (mod_neg_zero M).symm
    | succ n => rfl
  | negSucc n =>
    change natScale M (n + 1) x = M.neg (M.neg (natScale M (n + 1) x))
    apply mod_add_left_cancel M (a := M.neg (natScale M (n + 1) x))
    rw [M.neg_add_cancel, mod_add_neg_cancel]

private theorem zScale_add {G : Grp} (M : GModule G) (k l : Int) (x : M.Carrier) :
    zScale M (k + l) x = M.add (zScale M k x) (zScale M l x) := by
  have sub_nat : ∀ a b : Nat,
      zScale M ((a : Int) - (b : Int)) x =
        M.add (natScale M a x) (M.neg (natScale M b x)) := by
    intro a b
    by_cases h : b ≤ a
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have heq : ((b + d : Nat) : Int) - (b : Int) = (d : Int) := by omega
      rw [heq]
      change natScale M d x = M.add (natScale M (b + d) x) (M.neg (natScale M b x))
      rw [natScale_add, M.add_comm (natScale M b x), M.add_assoc, mod_add_neg_cancel, mod_add_zero]
    · have h' : a ≤ b := by omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
      have heq : (a : Int) - ((a + d : Nat) : Int) = -(d : Int) := by omega
      rw [heq, zScale_neg]
      change M.neg (natScale M d x) = M.add (natScale M a x) (M.neg (natScale M (a + d) x))
      rw [natScale_add, mod_neg_add, ← M.add_assoc, mod_add_neg_cancel, M.zero_add]
  cases k with
  | ofNat a =>
    cases l with
    | ofNat b => exact natScale_add M a b x
    | negSucc b =>
      have heq : (a : Int) + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by omega
      change zScale M ((a : Int) + Int.negSucc b) x = _
      rw [heq, sub_nat a (b + 1)]; rfl
  | negSucc a =>
    cases l with
    | ofNat b =>
      have heq : Int.negSucc a + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int) := by omega
      change zScale M (Int.negSucc a + (b : Int)) x = _
      rw [heq, sub_nat b (a + 1), M.add_comm]; rfl
    | negSucc b =>
      have heq : Int.negSucc a + Int.negSucc b = -(((a + 1) + (b + 1) : Nat) : Int) := by omega
      rw [heq, zScale_neg]
      change M.neg (natScale M ((a + 1) + (b + 1)) x) = _
      rw [natScale_add, mod_neg_add]; rfl

private theorem zScale_act {G : Grp} (M : GModule G) (g : G.Carrier) (k : Int) (x : M.Carrier) :
    M.act g (zScale M k x) = zScale M k (M.act g x) := by
  have hnat : ∀ n : Nat, M.act g (natScale M n x) = natScale M n (M.act g x) := by
    intro n
    induction n with
    | zero => exact mod_act_zero M g
    | succ n ih =>
      change M.act g (M.add x (natScale M n x)) = M.add (M.act g x) (natScale M n (M.act g x))
      rw [M.act_add, ih]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    change M.act g (M.neg (natScale M (n + 1) x)) = M.neg (natScale M (n + 1) (M.act g x))
    rw [mod_act_neg, hnat]

private theorem zScale_hom {G : Grp} {M N : GModule G} (φ : GModHom M N) (k : Int) (x : M.Carrier) :
    φ.toFun (zScale M k x) = zScale N k (φ.toFun x) := by
  have hnat : ∀ n : Nat, φ.toFun (natScale M n x) = natScale N n (φ.toFun x) := by
    intro n
    induction n with
    | zero => exact modHom_map_zero φ
    | succ n ih =>
      change φ.toFun (M.add x (natScale M n x)) = N.add (φ.toFun x) (natScale N n (φ.toFun x))
      rw [φ.map_add, ih]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    change φ.toFun (M.neg (natScale M (n + 1) x)) = N.neg (natScale N (n + 1) (φ.toFun x))
    rw [modHom_map_neg, hnat]

private theorem zScale_one {G : Grp} (M : GModule G) (x : M.Carrier) :
    zScale M 1 x = x := by
  change M.add x M.zero = x
  exact mod_add_zero M x

private theorem zScale_zero {G : Grp} (M : GModule G) (x : M.Carrier) :
    zScale M 0 x = M.zero := rfl

private theorem zScale_trivial_one {G : Grp} (k : Int) :
    (zScale (trivialZModule G) k (1 : Int) : Int) = k := by
  have hnat : ∀ n : Nat, (natScale (trivialZModule G) n (1 : Int) : Int) = (n : Int) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hstep : (natScale (trivialZModule G) (n + 1) (1 : Int) : Int) =
          Int.add (1 : Int) (natScale (trivialZModule G) n (1 : Int)) := rfl
      rw [hstep, ih]
      change (1 : Int) + (n : Int) = ((n + 1 : Nat) : Int)
      omega
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hneg : (zScale (trivialZModule G) (Int.negSucc n) (1 : Int) : Int) =
        Int.neg (natScale (trivialZModule G) (n + 1) (1 : Int)) := rfl
    rw [hneg, hnat]; rfl

/-! ### Free `ℤ[G]`-modules and direct summands -/

private def freeGMod (G : Grp) (I : Type) : GModule G where
  Carrier := FinSupp (I × G.Carrier) Int 0
  add f g := finSuppAdd (trivialZModule G) f g
  zero := ⟨fun _ => 0, ⟨[], fun _ _ => rfl⟩⟩
  neg f := finSuppMap (- ·) rfl f
  add_assoc _ _ _ := finSupp_ext (fun _ => Int.add_assoc _ _ _)
  zero_add _ := finSupp_ext (fun _ => Int.zero_add _)
  add_comm _ _ := finSupp_ext (fun _ => Int.add_comm _ _)
  neg_add_cancel _ := finSupp_ext (fun _ => Int.add_left_neg _)
  act g f :=
    { fn := fun p => f.fn (p.1, G.mul (G.inv g) p.2)
      supp := by
        rcases f.supp with ⟨l, hl⟩
        refine ⟨l.map (fun p => (p.1, G.mul g p.2)), fun p hp => ?_⟩
        apply hl
        intro hmem
        apply hp
        have h' : (p.1, G.mul g (G.mul (G.inv g) p.2)) ∈ l.map (fun q => (q.1, G.mul g q.2)) :=
          List.mem_map_of_mem hmem
        rw [← G.mul_assoc, grp_mul_inv_cancel, G.one_mul] at h'
        exact h' }
  one_act _ := finSupp_ext (fun _ => by dsimp only; rw [grp_inv_one, G.one_mul])
  mul_act _ _ _ := finSupp_ext (fun _ => by dsimp only; rw [grp_inv_mul, G.mul_assoc])
  act_add _ _ _ := finSupp_ext (fun _ => rfl)

private noncomputable def freeEval {G : Grp} {I : Type} (M : GModule G)
    (v : I → M.Carrier) : GModHom (freeGMod G I) M where
  toFun f :=
    finSuppSum M
      { fn := fun p => zScale M (f.fn p) (M.act p.2 (v p.1))
        supp := by
          rcases f.supp with ⟨l, hl⟩
          exact ⟨l, fun p hp => by rw [hl p hp]; exact zScale_zero M _⟩ }
  map_add f1 f2 := finSuppSum_add_eq M _ _ _ (fun p => zScale_add M _ _ _)
  map_act g f := by
    rcases f.supp with ⟨l, hl⟩
    let ld := dedup l
    have hnd : NoDupList ld := dedup_nodup l
    have hnd' : NoDupList (ld.map (fun p => (p.1, G.mul g p.2))) :=
      nodup_map_inj (fun (p : I × G.Carrier) => (p.1, G.mul g p.2))
        (fun x y hxy => by
          rcases Prod.mk.inj hxy with ⟨h1, h2⟩
          exact Prod.ext h1 (grp_mul_left_cancel G h2))
        hnd
    have hsf1 : ∀ p, p ∉ ld.map (fun p => (p.1, G.mul g p.2)) →
        zScale M (f.fn (p.1, G.mul (G.inv g) p.2)) (M.act p.2 (v p.1)) = M.zero := by
      intro p hp
      have hnot : (p.1, G.mul (G.inv g) p.2) ∉ l := by
        intro hmem
        apply hp
        have h' : (p.1, G.mul g (G.mul (G.inv g) p.2)) ∈ ld.map (fun q => (q.1, G.mul g q.2)) :=
          List.mem_map_of_mem (mem_dedup.mpr hmem)
        rw [← G.mul_assoc, grp_mul_inv_cancel, G.one_mul] at h'
        exact h'
      rw [hl _ hnot, zScale_zero]
    have hsf2 : ∀ p, p ∉ ld → zScale M (f.fn p) (M.act p.2 (v p.1)) = M.zero :=
      fun p hp => by rw [hl p (fun h => hp (mem_dedup.mpr h)), zScale_zero]
    change finSuppSum M _ = M.act g (finSuppSum M _)
    rw [finSuppSum_eq_listSum M _ (ld.map (fun p => (p.1, G.mul g p.2))) hnd' hsf1,
        finSuppSum_eq_listSum M _ ld hnd hsf2,
        listSum_map_act, List.map_map]
    apply listSum_map_congr
    intro p _
    dsimp only [Function.comp_def, freeGMod]
    rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul, zScale_act, ← M.mul_act]

private theorem freeEval_single {G : Grp} {I : Type} (M : GModule G)
    (v : I → M.Carrier) (i : I) (g : G.Carrier) :
    (freeEval M v).toFun (singleFinSupp (0 : Int) (i, g) 1) = M.act g (v i) := by
  let := Classical.propDecidable
  dsimp only [freeEval]
  have heq :
      ({ fn := fun p => zScale M ((singleFinSupp (0 : Int) (i, g) 1).fn p) (M.act p.2 (v p.1))
         supp := by
           rcases (singleFinSupp (0 : Int) (i, g) 1).supp with ⟨l, hl⟩
           exact ⟨l, fun p hp => by rw [hl p hp, zScale_zero]⟩ } :
        FinSupp (I × G.Carrier) M.Carrier M.zero) =
      singleFinSupp M.zero (i, g) (M.act g (v i)) := by
    apply finSupp_ext
    intro p
    dsimp only [singleFinSupp]
    by_cases h : p = (i, g)
    · subst h; rw [if_pos rfl, if_pos rfl, zScale_one]
    · rw [if_neg h, if_neg h, zScale_zero]
  rw [heq, finSuppSum_single]

private theorem freeGMod_hom_eq {G : Grp} {I : Type} {M : GModule G}
    (φ ψ : GModHom (freeGMod G I) M)
    (h : ∀ i, φ.toFun (singleFinSupp (0 : Int) (i, G.one) 1) =
              ψ.toFun (singleFinSupp (0 : Int) (i, G.one) 1)) :
    ∀ f, φ.toFun f = ψ.toFun f := by
  let := Classical.propDecidable
  intro f
  have decomp : ∀ (u : FinSupp (I × G.Carrier) Int 0),
      u = finSuppSum (freeGMod G I)
        { fn := fun p => zScale (freeGMod G I) (u.fn p)
            ((freeGMod G I).act p.2 (singleFinSupp (0 : Int) (p.1, G.one) 1))
          supp := by
            rcases u.supp with ⟨l, hl⟩
            exact ⟨l, fun p hp => by rw [hl p hp, zScale_zero]⟩ } := by
    intro u
    rcases u.supp with ⟨l, hl⟩
    let ld := dedup l
    have hnd : NoDupList ld := dedup_nodup l
    have hsu : ∀ p, p ∉ ld →
        zScale (freeGMod G I) (u.fn p)
          ((freeGMod G I).act p.2 (singleFinSupp (0 : Int) (p.1, G.one) 1)) =
          (freeGMod G I).zero :=
      fun p hp => by rw [hl p (fun h => hp (mem_dedup.mpr h)), zScale_zero]
    rw [finSuppSum_eq_listSum (freeGMod G I) _ ld hnd hsu]
    apply finSupp_ext
    intro q
    have eval_at : ∀ (ls : List (I × G.Carrier)),
        (listSum (freeGMod G I) (ls.map fun p =>
          zScale (freeGMod G I) (u.fn p)
            ((freeGMod G I).act p.2 (singleFinSupp (0 : Int) (p.1, G.one) 1)))).fn q =
        listSum (trivialZModule G) (ls.map fun p =>
          if q = p then u.fn p else (0 : Int)) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.map_cons, listSum]
        change (zScale (freeGMod G I) (u.fn p)
          ((freeGMod G I).act p.2 (singleFinSupp (0 : Int) (p.1, G.one) 1))).fn q + _ = _
        rw [ih]
        congr 1
        have hzs : ∀ (k : Int) (w : (freeGMod G I).Carrier),
            (zScale (freeGMod G I) k w).fn q = zScale (trivialZModule G) k (w.fn q) := by
          intro k w
          have hnat : ∀ n : Nat,
              (natScale (freeGMod G I) n w).fn q = natScale (trivialZModule G) n (w.fn q) := by
            intro n; induction n with
            | zero => rfl
            | succ n ih' => exact congrArg (w.fn q + ·) ih'
          cases k with
          | ofNat n => exact hnat n
          | negSucc n => exact congrArg (- ·) (hnat (n + 1))
        rw [hzs]
        dsimp only [freeGMod, singleFinSupp]
        have hcond : (q.1, G.mul (G.inv p.2) q.2) = (p.1, G.one) ↔ q = p := by
          constructor
          · intro heq
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            have h3 : q.2 = p.2 := by
              have h4 := congrArg (G.mul p.2) h2
              rw [← G.mul_assoc, grp_mul_inv_cancel, G.one_mul, G.mul_one] at h4
              exact h4
            exact Prod.ext h1 h3
          · intro heq; rw [heq, G.inv_mul_cancel]
        by_cases hqp : q = p
        · rw [if_pos (hcond.mpr hqp)]
          exact (zScale_trivial_one (u.fn p)).trans (if_pos hqp).symm
        · rw [if_neg (fun hc => hqp (hcond.mp hc))]
          have hz0 : ∀ k : Int, (zScale (trivialZModule G) k (0 : Int) : Int) = (0 : Int) := by
            intro k
            have hnat : ∀ n : Nat, (natScale (trivialZModule G) n (0 : Int) : Int) = (0 : Int) := by
              intro n; induction n with
              | zero => rfl
              | succ n ih' =>
                have hs : (natScale (trivialZModule G) (n + 1) (0 : Int) : Int) =
                    Int.add (0 : Int) (natScale (trivialZModule G) n (0 : Int)) := rfl
                rw [hs, ih']; rfl
            cases k with
            | ofNat n => exact hnat n
            | negSucc n =>
              have hn : (zScale (trivialZModule G) (Int.negSucc n) (0 : Int) : Int) =
                  Int.neg (natScale (trivialZModule G) (n + 1) (0 : Int)) := rfl
              rw [hn, hnat]; rfl
          exact (hz0 (u.fn p)).trans (if_neg hqp).symm
    rw [eval_at ld]
    have hsum_delta : ∀ (ls : List (I × G.Carrier)), NoDupList ls →
        listSum (trivialZModule G) (ls.map fun p => if q = p then u.fn p else (0 : Int)) =
        if q ∈ ls then u.fn q else (0 : Int) := by
      intro ls hls
      induction hls with
      | nil => simp [listSum, trivialZModule]
      | @cons a as ha _ ih =>
        simp only [List.map_cons, listSum, ih]
        change (if q = a then u.fn a else 0) + (if q ∈ as then u.fn q else 0) = _
        by_cases hqa : q = a
        · subst hqa
          rw [if_pos rfl, if_neg ha, if_pos List.mem_cons_self, Int.add_zero]
        · rw [if_neg hqa, Int.zero_add]
          have hmem : q ∈ a :: as ↔ q ∈ as := by
            constructor
            · intro hm; cases hm with | head => exact absurd rfl hqa | tail _ h' => exact h'
            · intro hm; exact List.Mem.tail _ hm
          by_cases hqas : q ∈ as
          · rw [if_pos hqas, if_pos (hmem.mpr hqas)]
          · rw [if_neg hqas, if_neg (fun hm => hqas (hmem.mp hm))]
    rw [hsum_delta ld hnd]
    by_cases hqld : q ∈ ld
    · rw [if_pos hqld]
    · rw [if_neg hqld]
      exact hl q (fun hm => hqld (mem_dedup.mpr hm))
  rw [decomp f, finSuppSum_map_hom φ, finSuppSum_map_hom ψ]
  congr 1
  apply finSupp_ext
  intro p
  dsimp only [finSuppMap]
  have h1 := φ.map_act p.2 (singleFinSupp (0 : Int) (p.1, G.one) 1)
  have h2 := ψ.map_act p.2 (singleFinSupp (0 : Int) (p.1, G.one) 1)
  rw [zScale_hom φ, zScale_hom ψ, h1, h2, h p.1]

private theorem freeGMod_isProjective (G : Grp) (I : Type) : IsProjective G (freeGMod G I) := by
  intro A B f hf g
  let v : I → A.Carrier := fun i => Classical.choose (hf (g.toFun (singleFinSupp (0 : Int) (i, G.one) 1)))
  refine ⟨freeEval A v, ?_⟩
  have hgen : ∀ i, (modHomComp f (freeEval A v)).toFun (singleFinSupp (0 : Int) (i, G.one) 1) =
      g.toFun (singleFinSupp (0 : Int) (i, G.one) 1) := by
    intro i
    dsimp only [modHomComp]
    rw [freeEval_single, A.one_act]
    exact Classical.choose_spec (hf (g.toFun (singleFinSupp (0 : Int) (i, G.one) 1)))
  exact freeGMod_hom_eq (modHomComp f (freeEval A v)) g hgen

private def kerMod {G : Grp} {A B : GModule G} (f : GModHom A B) : GModule G where
  Carrier := { a : A.Carrier // f.toFun a = B.zero }
  add x y := ⟨A.add x.1 y.1, by rw [f.map_add, x.2, y.2, B.zero_add]⟩
  zero := ⟨A.zero, modHom_map_zero f⟩
  neg x := ⟨A.neg x.1, by rw [modHom_map_neg, x.2, mod_neg_zero]⟩
  add_assoc _ _ _ := Subtype.ext (A.add_assoc _ _ _)
  zero_add _ := Subtype.ext (A.zero_add _)
  add_comm _ _ := Subtype.ext (A.add_comm _ _)
  neg_add_cancel _ := Subtype.ext (A.neg_add_cancel _)
  act g x := ⟨A.act g x.1, by rw [f.map_act, x.2, mod_act_zero]⟩
  one_act _ := Subtype.ext (A.one_act _)
  mul_act _ _ _ := Subtype.ext (A.mul_act _ _ _)
  act_add _ _ _ := Subtype.ext (A.act_add _ _ _)

private def kerIncl {G : Grp} {A B : GModule G} (f : GModHom A B) :
    GModHom (kerMod f) A where
  toFun x := x.1
  map_add _ _ := rfl
  map_act _ _ := rfl

private theorem ker_shortExact {G : Grp} {A B : GModule G} (f : GModHom A B)
    (hf : ∀ b, ∃ a, f.toFun a = b) : ShortExactMod (kerIncl f) f := by
  refine ⟨fun _ _ h => Subtype.ext h, hf, fun a => ?_⟩
  constructor
  · intro ha; exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨⟨k, hk⟩, rfl⟩; exact hk

private theorem exists_proj_cover {G : Grp} (M : GModule G) :
    ∃ (P K : GModule G) (i : GModHom K P) (q : GModHom P M),
      IsProjective G P ∧ ShortExactMod i q := by
  let P := freeGMod G M.Carrier
  let q := freeEval M id
  have hq : ∀ m, ∃ p, q.toFun p = m := fun m =>
    ⟨singleFinSupp (0 : Int) (m, G.one) 1, by rw [freeEval_single, M.one_act]; rfl⟩
  exact ⟨P, kerMod q, kerIncl q, q, freeGMod_isProjective G M.Carrier, ker_shortExact q hq⟩

private noncomputable def split_shortExact_iso {G : Grp} {K P M : GModule G}
    (i : GModHom K P) (q : GModHom P M) (hEx : ShortExactMod i q)
    (s : GModHom M P) (hs : ∀ m, q.toFun (s.toFun m) = m) :
    GModIso (directSumMod K M) P := by
  have exists_k : ∀ p, ∃ k, i.toFun k = P.add p (P.neg (s.toFun (q.toFun p))) := by
    intro p
    apply (hEx.exact _).mp
    rw [q.map_add, modHom_map_neg, hs, mod_add_neg_cancel]
  let rFun : P.Carrier → K.Carrier := fun p => Classical.choose (exists_k p)
  have hr : ∀ p, i.toFun (rFun p) = P.add p (P.neg (s.toFun (q.toFun p))) :=
    fun p => Classical.choose_spec (exists_k p)
  let rHom : GModHom P K :=
    { toFun := rFun
      map_add := fun x y => by
        apply hEx.inj
        rw [i.map_add, hr, hr, hr, q.map_add, s.map_add, mod_neg_add, mod_add_four]
      map_act := fun g x => by
        apply hEx.inj
        rw [i.map_act, hr, hr, P.act_add, mod_act_neg, q.map_act, s.map_act] }
  refine ⟨directSumCopair i s, directSumPair rHom q, ?_, ?_⟩
  · rintro ⟨k, m⟩
    dsimp only [directSumCopair, directSumPair]
    have hqkm : q.toFun (P.add (i.toFun k) (s.toFun m)) = m := by
      rw [q.map_add, (hEx.exact (i.toFun k)).mpr ⟨k, rfl⟩, M.zero_add, hs]
    apply Prod.ext _ hqkm
    apply hEx.inj
    rw [hr, hqkm, P.add_assoc, mod_add_neg_cancel, mod_add_zero]
  · intro p
    dsimp only [directSumCopair, directSumPair]
    rw [hr, P.add_assoc, P.neg_add_cancel, mod_add_zero]

private theorem schanuel_lemma {G : Grp} {K1 P1 K2 P2 M : GModule G}
    (i1 : GModHom K1 P1) (q1 : GModHom P1 M) (h1 : ShortExactMod i1 q1) (hP1 : IsProjective G P1)
    (i2 : GModHom K2 P2) (q2 : GModHom P2 M) (h2 : ShortExactMod i2 q2) (hP2 : IsProjective G P2) :
    Nonempty (GModIso (directSumMod K1 P2) (directSumMod K2 P1)) := by
  let PB : GModule G :=
    { Carrier := { x : P1.Carrier × P2.Carrier // q1.toFun x.1 = q2.toFun x.2 }
      add x y := ⟨(P1.add x.1.1 y.1.1, P2.add x.1.2 y.1.2), by
        rw [q1.map_add, q2.map_add, x.2, y.2]⟩
      zero := ⟨(P1.zero, P2.zero), by rw [modHom_map_zero, modHom_map_zero]⟩
      neg x := ⟨(P1.neg x.1.1, P2.neg x.1.2), by
        rw [modHom_map_neg, modHom_map_neg, x.2]⟩
      add_assoc _ _ _ := Subtype.ext (Prod.ext (P1.add_assoc _ _ _) (P2.add_assoc _ _ _))
      zero_add _ := Subtype.ext (Prod.ext (P1.zero_add _) (P2.zero_add _))
      add_comm _ _ := Subtype.ext (Prod.ext (P1.add_comm _ _) (P2.add_comm _ _))
      neg_add_cancel _ := Subtype.ext (Prod.ext (P1.neg_add_cancel _) (P2.neg_add_cancel _))
      act g x := ⟨(P1.act g x.1.1, P2.act g x.1.2), by
        rw [q1.map_act, q2.map_act, x.2]⟩
      one_act _ := Subtype.ext (Prod.ext (P1.one_act _) (P2.one_act _))
      mul_act _ _ _ := Subtype.ext (Prod.ext (P1.mul_act _ _ _) (P2.mul_act _ _ _))
      act_add _ _ _ := Subtype.ext (Prod.ext (P1.act_add _ _ _) (P2.act_add _ _ _)) }
  let j1 : GModHom K1 PB :=
    { toFun := fun k => ⟨(i1.toFun k, P2.zero), by
        rw [(h1.exact _).mpr ⟨k, rfl⟩, modHom_map_zero]⟩
      map_add := fun x y => Subtype.ext (Prod.ext (i1.map_add x y) (P2.zero_add P2.zero).symm)
      map_act := fun g x => Subtype.ext (Prod.ext (i1.map_act g x) (mod_act_zero P2 g).symm) }
  let π2 : GModHom PB P2 :=
    { toFun := fun x => x.1.2
      map_add := fun _ _ => rfl
      map_act := fun _ _ => rfl }
  have hex1 : ShortExactMod j1 π2 := by
    refine ⟨fun x y hxy => h1.inj x y (congrArg (fun z => z.1.1) hxy), ?_, ?_⟩
    · intro p2
      rcases h1.surj (q2.toFun p2) with ⟨p1, hp1⟩
      exact ⟨⟨(p1, p2), hp1⟩, rfl⟩
    · rintro ⟨⟨p1, p2⟩, hp⟩
      constructor
      · intro hp2
        dsimp only [π2] at hp2
        subst hp2
        rw [modHom_map_zero] at hp
        rcases (h1.exact p1).mp hp with ⟨k, hk⟩
        exact ⟨k, Subtype.ext (Prod.ext hk rfl)⟩
      · rintro ⟨k, hk⟩
        exact (congrArg (fun z => z.1.2) hk).symm
  let j2 : GModHom K2 PB :=
    { toFun := fun k => ⟨(P1.zero, i2.toFun k), by
        rw [modHom_map_zero, (h2.exact _).mpr ⟨k, rfl⟩]⟩
      map_add := fun x y => Subtype.ext (Prod.ext (P1.zero_add P1.zero).symm (i2.map_add x y))
      map_act := fun g x => Subtype.ext (Prod.ext (mod_act_zero P1 g).symm (i2.map_act g x)) }
  let π1 : GModHom PB P1 :=
    { toFun := fun x => x.1.1
      map_add := fun _ _ => rfl
      map_act := fun _ _ => rfl }
  have hex2 : ShortExactMod j2 π1 := by
    refine ⟨fun x y hxy => h2.inj x y (congrArg (fun z => z.1.2) hxy), ?_, ?_⟩
    · intro p1
      rcases h2.surj (q1.toFun p1) with ⟨p2, hp2⟩
      exact ⟨⟨(p1, p2), hp2.symm⟩, rfl⟩
    · rintro ⟨⟨p1, p2⟩, hp⟩
      constructor
      · intro hp1
        dsimp only [π1] at hp1
        subst hp1
        rw [modHom_map_zero] at hp
        rcases (h2.exact p2).mp hp.symm with ⟨k, hk⟩
        exact ⟨k, Subtype.ext (Prod.ext rfl hk)⟩
      · rintro ⟨k, hk⟩
        exact (congrArg (fun z => z.1.1) hk).symm
  rcases hP2 PB P2 π2 hex1.surj (modHomId P2) with ⟨s2, hs2⟩
  rcases hP1 PB P1 π1 hex2.surj (modHomId P1) with ⟨s1, hs1⟩
  exact ⟨gModIsoTrans (split_shortExact_iso j1 π2 hex1 s2 hs2)
    (gModIsoSymm (split_shortExact_iso j2 π1 hex2 s1 hs1))⟩

private theorem directSummand_hasProjRes {G : Grp} :
    ∀ {n : Nat} {M R F : GModule G},
      GModIso (directSumMod M R) F → HasProjRes G F n → HasProjRes G M n
  | 0, M, R, F, e, hF => by
    cases hF with
    | zero hPF =>
      apply HasProjRes.zero
      intro A B f hf g
      let g' : GModHom F B := modHomComp (modHomComp g (directSumFst M R)) e.invHom
      rcases hPF A B f hf g' with ⟨h, hh⟩
      refine ⟨modHomComp h (modHomComp e.toHom (directSumInl M R)), ?_⟩
      intro x
      have hx := hh (e.toHom.toFun (x, R.zero))
      have hli : e.invHom.toFun (e.toHom.toFun (x, R.zero)) = (x, R.zero) := e.left_inv (x, R.zero)
      dsimp only [g', modHomComp, directSumFst, directSumInl] at hx ⊢
      rw [hx, hli]
  | n + 1, M, R, F, e, hF => by
    cases hF with
    | succ PF KF iF qF hPF hExF hKF =>
      rcases exists_proj_cover M with ⟨PM, KM, iM, qM, hPM, hExM⟩
      rcases exists_proj_cover R with ⟨PR, KR, iR, qR, hPR, hExR⟩
      let iMR : GModHom (directSumMod KM KR) (directSumMod PM PR) :=
        directSumPair (modHomComp iM (directSumFst KM KR)) (modHomComp iR (directSumSnd KM KR))
      let qMR : GModHom (directSumMod PM PR) F :=
        modHomComp e.toHom
          (directSumPair (modHomComp qM (directSumFst PM PR)) (modHomComp qR (directSumSnd PM PR)))
      have hExMR : ShortExactMod iMR qMR := by
        refine ⟨?_, ?_, ?_⟩
        · intro x y hxy
          exact Prod.ext (hExM.inj _ _ (congrArg Prod.fst hxy)) (hExR.inj _ _ (congrArg Prod.snd hxy))
        · intro z
          rcases hExM.surj (e.invHom.toFun z).1 with ⟨pm, hpm⟩
          rcases hExR.surj (e.invHom.toFun z).2 with ⟨pr, hpr⟩
          refine ⟨(pm, pr), ?_⟩
          dsimp only [qMR, modHomComp, directSumPair, directSumFst, directSumSnd]
          rw [hpm, hpr]
          exact e.right_inv z
        · rintro ⟨pm, pr⟩
          constructor
          · intro hz
            dsimp only [qMR, modHomComp, directSumPair, directSumFst, directSumSnd] at hz
            have hz' := congrArg e.invHom.toFun hz
            have hli : e.invHom.toFun (e.toHom.toFun (qM.toFun pm, qR.toFun pr)) = (qM.toFun pm, qR.toFun pr) :=
              e.left_inv (qM.toFun pm, qR.toFun pr)
            rw [hli, modHom_map_zero] at hz'
            rcases (hExM.exact pm).mp (congrArg Prod.fst hz') with ⟨km, hkm⟩
            rcases (hExR.exact pr).mp (congrArg Prod.snd hz') with ⟨kr, hkr⟩
            exact ⟨(km, kr), Prod.ext hkm hkr⟩
          · rintro ⟨⟨km, kr⟩, hk⟩
            dsimp only [qMR, modHomComp, directSumPair, directSumFst, directSumSnd]
            have h1 : qM.toFun pm = M.zero :=
              (hExM.exact pm).mpr ⟨km, congrArg Prod.fst hk⟩
            have h2 : qR.toFun pr = R.zero :=
              (hExR.exact pr).mpr ⟨kr, congrArg Prod.snd hk⟩
            rw [h1, h2]
            exact modHom_map_zero e.toHom
      rcases schanuel_lemma iMR qMR hExMR (directSum_isProjective hPM hPR) iF qF hExF hPF with ⟨hSch⟩
      let assocIso : GModIso (directSumMod KM (directSumMod KR PF))
          (directSumMod (directSumMod KM KR) PF) :=
        { toHom :=
            { toFun := fun x => ((x.1, x.2.1), x.2.2)
              map_add := fun _ _ => rfl
              map_act := fun _ _ => rfl }
          invHom :=
            { toFun := fun x => (x.1.1, (x.1.2, x.2))
              map_add := fun _ _ => rfl
              map_act := fun _ _ => rfl }
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hTarget : HasProjRes G (directSumMod KF (directSumMod PM PR)) n :=
        directSum_hasProjRes_proj hKF (directSum_isProjective hPM hPR)
      have hKM : HasProjRes G KM n :=
        directSummand_hasProjRes (gModIsoTrans assocIso hSch) hTarget
      exact HasProjRes.succ PM KM iM qM hPM hExM hKM

private theorem ext_hasProjRes {G : Grp} :
    ∀ {n : Nat} {A B C : GModule G} (i : GModHom A B) (q : GModHom B C),
      ShortExactMod i q → HasProjRes G A n → HasProjRes G C n → HasProjRes G B n
  | 0, A, B, C, i, q, hEx, hA, hC => by
    cases hA with
    | zero hPA =>
      cases hC with
      | zero hPC =>
        rcases hPC B C q hEx.surj (modHomId C) with ⟨s, hs⟩
        exact HasProjRes.zero
          (isProjective_of_iso (split_shortExact_iso i q hEx s hs) (directSum_isProjective hPA hPC))
  | n + 1, A, B, C, i, q, hEx, hA, hC => by
    cases hA with
    | succ PA KA iA qA hPA hExA hKA =>
      cases hC with
      | succ PC KC iC qC hPC hExC hKC =>
        rcases hPC B C q hEx.surj qC with ⟨s, hs⟩
        let π : GModHom (directSumMod PA PC) B := directSumCopair (modHomComp i qA) s
        have hπ_surj : ∀ b, ∃ x, π.toFun x = b := by
          intro b
          rcases hExC.surj (q.toFun b) with ⟨pc, hpc⟩
          have hker : q.toFun (B.add b (B.neg (s.toFun pc))) = C.zero := by
            rw [q.map_add, modHom_map_neg, hs, hpc, mod_add_neg_cancel]
          rcases (hEx.exact _).mp hker with ⟨a, ha⟩
          rcases hExA.surj a with ⟨pa, hpa⟩
          refine ⟨(pa, pc), ?_⟩
          dsimp only [π, directSumCopair, modHomComp]
          rw [hpa, ha, B.add_assoc, B.neg_add_cancel, mod_add_zero]
        let KB := kerMod π
        let iB := kerIncl π
        have hExB : ShortExactMod iB π := ker_shortExact π hπ_surj
        have h_exists_ka : ∀ x : KB.Carrier, x.1.2 = PC.zero → ∃ ka, iA.toFun ka = x.1.1 := by
          rintro ⟨⟨pa, pc⟩, hpx⟩ hpc
          dsimp only at hpc
          subst hpc
          dsimp only [π, directSumCopair, modHomComp] at hpx
          rw [modHom_map_zero, mod_add_zero] at hpx
          have hqa : qA.toFun pa = A.zero := hEx.inj _ _ (hpx.trans (modHom_map_zero i).symm)
          exact (hExA.exact pa).mp hqa
        have h_exists_kc : ∀ x : KB.Carrier, ∃ kc, iC.toFun kc = x.1.2 := by
          rintro ⟨⟨pa, pc⟩, hpx⟩
          apply (hExC.exact pc).mp
          have hqpx := congrArg q.toFun hpx
          dsimp only [π, directSumCopair, modHomComp] at hqpx
          rw [q.map_add, (hEx.exact _).mpr ⟨qA.toFun pa, rfl⟩, C.zero_add, hs, modHom_map_zero] at hqpx
          exact hqpx
        let α : GModHom KA KB :=
          { toFun := fun ka => ⟨(iA.toFun ka, PC.zero), by
              dsimp only [π, directSumCopair, modHomComp]
              rw [(hExA.exact _).mpr ⟨ka, rfl⟩, modHom_map_zero, modHom_map_zero, B.zero_add]⟩
            map_add := fun x y => Subtype.ext (Prod.ext (iA.map_add x y) (PC.zero_add PC.zero).symm)
            map_act := fun g x => Subtype.ext (Prod.ext (iA.map_act g x) (mod_act_zero PC g).symm) }
        let β : GModHom KB KC :=
          { toFun := fun x => Classical.choose (h_exists_kc x)
            map_add := fun x y => by
              apply hExC.inj
              rw [iC.map_add, Classical.choose_spec (h_exists_kc _),
                  Classical.choose_spec (h_exists_kc x), Classical.choose_spec (h_exists_kc y)]
              rfl
            map_act := fun g x => by
              apply hExC.inj
              rw [iC.map_act, Classical.choose_spec (h_exists_kc _),
                  Classical.choose_spec (h_exists_kc x)]
              rfl }
        have hExK : ShortExactMod α β := by
          refine ⟨fun x y hxy => hExA.inj x y (congrArg (fun z => z.1.1) hxy), ?_, ?_⟩
          · intro kc
            have hq_skc : q.toFun (s.toFun (iC.toFun kc)) = C.zero := by
              rw [hs, (hExC.exact _).mpr ⟨kc, rfl⟩]
            rcases (hEx.exact _).mp hq_skc with ⟨a, ha⟩
            rcases hExA.surj (A.neg a) with ⟨pa, hpa⟩
            let kb : KB.Carrier := ⟨(pa, iC.toFun kc), by
              dsimp only [π, directSumCopair, modHomComp]
              rw [hpa, modHom_map_neg, ha, B.neg_add_cancel]⟩
            refine ⟨kb, ?_⟩
            apply hExC.inj
            exact Classical.choose_spec (h_exists_kc kb)
          · intro kb
            constructor
            · intro hβ
              have hpc : kb.1.2 = PC.zero := by
                have hspec := Classical.choose_spec (h_exists_kc kb)
                change iC.toFun (β.toFun kb) = kb.1.2 at hspec
                rw [hβ, modHom_map_zero] at hspec
                exact hspec.symm
              rcases h_exists_ka kb hpc with ⟨ka, hka⟩
              exact ⟨ka, Subtype.ext (Prod.ext hka hpc.symm)⟩
            · rintro ⟨ka, hka⟩
              apply hExC.inj
              have hspec := Classical.choose_spec (h_exists_kc kb)
              change iC.toFun (β.toFun kb) = kb.1.2 at hspec
              rw [hspec, ← hka, modHom_map_zero]
        have hKB : HasProjRes G KB n := ext_hasProjRes α β hExK hKA hKC
        exact HasProjRes.succ (directSumMod PA PC) KB iB π (directSum_isProjective hPA hPC) hExB hKB

private theorem coker_hasProjRes {G : Grp} :
    ∀ {a d : Nat} {K P M : GModule G} (i : GModHom K P) (q : GModHom P M),
      ShortExactMod i q → HasProjRes G P a → HasProjRes G K d →
      HasProjRes G M (max a (d + 1))
  | 0, d, K, P, M, i, q, hEx, hP, hK => by
    cases hP with
    | zero hPP =>
      have hmax : max 0 (d + 1) = d + 1 := Nat.max_eq_right (Nat.zero_le _)
      rw [hmax]
      exact HasProjRes.succ P K i q hPP hEx hK
  | a + 1, d, K, P, M, i, q, hEx, hP, hK => by
    cases hP with
    | succ F KP j π hF hExP hKP =>
      let qπ := modHomComp q π
      have hqπ_surj : ∀ m, ∃ f, qπ.toFun f = m := by
        intro m
        rcases hEx.surj m with ⟨p, hp⟩
        rcases hExP.surj p with ⟨f, hf⟩
        exact ⟨f, by dsimp only [qπ, modHomComp]; rw [hf, hp]⟩
      let L := kerMod qπ
      have hExL : ShortExactMod (kerIncl qπ) qπ := ker_shortExact qπ hqπ_surj
      have h_exists_k : ∀ x : L.Carrier, ∃ k, i.toFun k = π.toFun x.1 :=
        fun x => (hEx.exact (π.toFun x.1)).mp x.2
      let α : GModHom KP L :=
        { toFun := fun kp => ⟨j.toFun kp, by
            dsimp only [qπ, modHomComp]
            rw [(hExP.exact _).mpr ⟨kp, rfl⟩, modHom_map_zero]⟩
          map_add := fun x y => Subtype.ext (j.map_add x y)
          map_act := fun g x => Subtype.ext (j.map_act g x) }
      let β : GModHom L K :=
        { toFun := fun x => Classical.choose (h_exists_k x)
          map_add := fun x y => by
            apply hEx.inj
            rw [i.map_add, Classical.choose_spec (h_exists_k _),
                Classical.choose_spec (h_exists_k x), Classical.choose_spec (h_exists_k y)]
            exact π.map_add x.1 y.1
          map_act := fun g x => by
            apply hEx.inj
            rw [i.map_act, Classical.choose_spec (h_exists_k _),
                Classical.choose_spec (h_exists_k x)]
            exact π.map_act g x.1 }
      have hExKL : ShortExactMod α β := by
        refine ⟨fun x y hxy => hExP.inj x y (congrArg Subtype.val hxy), ?_, ?_⟩
        · intro k
          rcases hExP.surj (i.toFun k) with ⟨f, hf⟩
          let lf : L.Carrier := ⟨f, by
            dsimp only [qπ, modHomComp]; rw [hf]; exact (hEx.exact _).mpr ⟨k, rfl⟩⟩
          refine ⟨lf, ?_⟩
          apply hEx.inj
          exact (Classical.choose_spec (h_exists_k lf)).trans hf
        · intro l
          constructor
          · intro hβ
            have hπl : π.toFun l.1 = P.zero := by
              have hspec := Classical.choose_spec (h_exists_k l)
              change i.toFun (β.toFun l) = π.toFun l.1 at hspec
              rw [hβ, modHom_map_zero] at hspec
              exact hspec.symm
            rcases (hExP.exact l.1).mp hπl with ⟨kp, hkp⟩
            exact ⟨kp, Subtype.ext hkp⟩
          · rintro ⟨kp, hkp⟩
            apply hEx.inj
            have hspec := Classical.choose_spec (h_exists_k l)
            change i.toFun (β.toFun l) = π.toFun l.1 at hspec
            rw [hspec, ← hkp, modHom_map_zero]
            exact (hExP.exact _).mpr ⟨kp, rfl⟩
      have hL : HasProjRes G L (max a d) :=
        ext_hasProjRes α β hExKL
          (hasProjRes_mono hKP (Nat.le_max_left a d))
          (hasProjRes_mono hK (Nat.le_max_right a d))
      have hmax : max (a + 1) (d + 1) = max a d + 1 := by omega
      rw [hmax]
      exact HasProjRes.succ F L (kerIncl qπ) qπ hF hExL hL

/-! ### Part 2: Exact direct sums, induction along `1 → N → G → Q → 1`, and subadditivity -/

private def finSuppMod {G : Grp} (I : Type) (M : GModule G) : GModule G where
  Carrier := FinSupp I M.Carrier M.zero
  add := finSuppAdd M
  zero := ⟨fun _ => M.zero, ⟨[], fun _ _ => rfl⟩⟩
  neg := finSuppMap M.neg (mod_neg_zero M)
  add_assoc _ _ _ := finSupp_ext (fun _ => M.add_assoc _ _ _)
  zero_add _ := finSupp_ext (fun _ => M.zero_add _)
  add_comm _ _ := finSupp_ext (fun _ => M.add_comm _ _)
  neg_add_cancel _ := finSupp_ext (fun _ => M.neg_add_cancel _)
  act g := finSuppMap (M.act g) (mod_act_zero M g)
  one_act _ := finSupp_ext (fun _ => M.one_act _)
  mul_act _ _ _ := finSupp_ext (fun _ => M.mul_act _ _ _)
  act_add _ _ _ := finSupp_ext (fun _ => M.act_add _ _ _)

private def finSuppModHom {G : Grp} (I : Type) {M N : GModule G} (φ : GModHom M N) :
    GModHom (finSuppMod I M) (finSuppMod I N) where
  toFun := finSuppMap φ.toFun (modHom_map_zero φ)
  map_add x y := finSupp_ext (fun i => φ.map_add (x.fn i) (y.fn i))
  map_act g x := finSupp_ext (fun i => φ.map_act g (x.fn i))

private theorem finSuppMod_shortExact {G : Grp} (I : Type) {K P M : GModule G}
    (i : GModHom K P) (q : GModHom P M) (hEx : ShortExactMod i q) :
    ShortExactMod (finSuppModHom I i) (finSuppModHom I q) := by
  let := Classical.propDecidable
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    exact finSupp_ext (fun idx => hEx.inj _ _ (congrArg (fun u => u.fn idx) hxy))
  · intro m
    let lift : I → P.Carrier := fun idx =>
      if m.fn idx = M.zero then P.zero else Classical.choose (hEx.surj (m.fn idx))
    have hlift_supp : ∃ l : List I, ∀ idx, idx ∉ l → lift idx = P.zero := by
      rcases m.supp with ⟨l, hl⟩
      exact ⟨l, fun idx hidx => by dsimp only [lift]; rw [if_pos (hl idx hidx)]⟩
    refine ⟨⟨lift, hlift_supp⟩, finSupp_ext (fun idx => ?_)⟩
    dsimp only [finSuppModHom, finSuppMap, lift]
    by_cases hm : m.fn idx = M.zero
    · rw [if_pos hm, modHom_map_zero, hm]
    · rw [if_neg hm]; exact Classical.choose_spec (hEx.surj (m.fn idx))
  · intro p
    constructor
    · intro hp
      have hex : ∀ idx, ∃ k, i.toFun k = p.fn idx :=
        fun idx => (hEx.exact (p.fn idx)).mp (congrArg (fun u => u.fn idx) hp)
      let lift : I → K.Carrier := fun idx =>
        if p.fn idx = P.zero then K.zero else Classical.choose (hex idx)
      have hlift_supp : ∃ l : List I, ∀ idx, idx ∉ l → lift idx = K.zero := by
        rcases p.supp with ⟨l, hl⟩
        exact ⟨l, fun idx hidx => by dsimp only [lift]; rw [if_pos (hl idx hidx)]⟩
      refine ⟨⟨lift, hlift_supp⟩, finSupp_ext (fun idx => ?_)⟩
      dsimp only [finSuppModHom, finSuppMap, lift]
      by_cases hpz : p.fn idx = P.zero
      · rw [if_pos hpz, modHom_map_zero, hpz]
      · rw [if_neg hpz]; exact Classical.choose_spec (hex idx)
    · rintro ⟨k, hk⟩
      apply finSupp_ext
      intro idx
      dsimp only [finSuppModHom, finSuppMap, finSuppMod]
      exact (hEx.exact (p.fn idx)).mpr ⟨k.fn idx, congrArg (fun u => u.fn idx) hk⟩

private theorem finSuppMod_isProjective {G : Grp} (I : Type) {P : GModule G}
    (hP : IsProjective G P) : IsProjective G (finSuppMod I P) := by
  let := Classical.propDecidable
  intro A B f hf g
  let ι : I → GModHom P (finSuppMod I P) := fun i =>
    { toFun := fun x => singleFinSupp P.zero i x
      map_add := fun x y => finSupp_ext (fun j => by
        dsimp only [finSuppMod, finSuppAdd, singleFinSupp]
        by_cases hji : j = i
        · simp only [if_pos hji]
        · simp only [if_neg hji, P.zero_add])
      map_act := fun r x => finSupp_ext (fun j => by
        dsimp only [finSuppMod, finSuppMap, singleFinSupp]
        by_cases hji : j = i
        · simp only [if_pos hji]
        · simp only [if_neg hji, mod_act_zero]) }
  let liftI : I → GModHom P A := fun i =>
    Classical.choose (hP A B f hf (modHomComp g (ι i)))
  have hliftI : ∀ i x, f.toFun ((liftI i).toFun x) = g.toFun (singleFinSupp P.zero i x) :=
    fun i x => Classical.choose_spec (hP A B f hf (modHomComp g (ι i))) x
  let h : GModHom (finSuppMod I P) A :=
    { toFun := fun u =>
        finSuppSum A
          { fn := fun i => (liftI i).toFun (u.fn i)
            supp := by
              rcases u.supp with ⟨l, hl⟩
              exact ⟨l, fun i hi => by rw [hl i hi, modHom_map_zero]⟩ }
      map_add := fun u v => finSuppSum_add_eq A _ _ _ (fun i => (liftI i).map_add (u.fn i) (v.fn i))
      map_act := fun r u => by
        rcases u.supp with ⟨l, hl⟩
        let ld := dedup l
        have hnd : NoDupList ld := dedup_nodup l
        have hs1 : ∀ i, i ∉ ld → (liftI i).toFun (P.act r (u.fn i)) = A.zero :=
          fun i hi => by rw [hl i (fun hm => hi (mem_dedup.mpr hm)), mod_act_zero, modHom_map_zero]
        have hs2 : ∀ i, i ∉ ld → (liftI i).toFun (u.fn i) = A.zero :=
          fun i hi => by rw [hl i (fun hm => hi (mem_dedup.mpr hm)), modHom_map_zero]
        change finSuppSum A _ = A.act r (finSuppSum A _)
        rw [finSuppSum_eq_listSum A _ ld hnd hs1, finSuppSum_eq_listSum A _ ld hnd hs2,
            listSum_map_act]
        exact listSum_map_congr A ld _ _ (fun i _ => (liftI i).map_act r (u.fn i)) }
  refine ⟨h, ?_⟩
  intro u
  rcases u.supp with ⟨l, hl⟩
  let ld := dedup l
  have hnd : NoDupList ld := dedup_nodup l
  have hsu : ∀ i, i ∉ ld → (liftI i).toFun (u.fn i) = A.zero :=
    fun i hi => by rw [hl i (fun hm => hi (mem_dedup.mpr hm)), modHom_map_zero]
  have hde : u = listSum (finSuppMod I P) (ld.map fun i => singleFinSupp P.zero i (u.fn i)) := by
    apply finSupp_ext
    intro j
    have hev : ∀ ls : List I, NoDupList ls →
        (listSum (finSuppMod I P) (ls.map fun i => singleFinSupp P.zero i (u.fn i))).fn j =
        if j ∈ ls then u.fn j else P.zero := by
      intro ls hls
      induction hls with
      | nil =>
        rw [if_neg (by intro hm; cases hm)]
        rfl
      | @cons a as ha _ ih =>
        change P.add ((singleFinSupp P.zero a (u.fn a)).fn j)
          ((listSum (finSuppMod I P) (as.map fun i => singleFinSupp P.zero i (u.fn i))).fn j) = _
        rw [ih]
        dsimp only [singleFinSupp]
        by_cases hja : j = a
        · subst hja
          rw [if_pos rfl, if_neg ha, if_pos List.mem_cons_self, mod_add_zero]
        · rw [if_neg hja, P.zero_add]
          have hm : j ∈ a :: as ↔ j ∈ as := by
            constructor
            · intro h'; cases h' with | head => exact absurd rfl hja | tail _ h'' => exact h''
            · intro h'; exact List.Mem.tail _ h'
          by_cases hjas : j ∈ as
          · rw [if_pos hjas, if_pos (hm.mpr hjas)]
          · rw [if_neg hjas, if_neg (fun h' => hjas (hm.mp h'))]
    rw [hev ld hnd]
    by_cases hj : j ∈ ld
    · rw [if_pos hj]
    · rw [if_neg hj]; exact hl j (fun hm => hj (mem_dedup.mpr hm))
  have hrhs : g.toFun u = listSum B (ld.map fun i => g.toFun (singleFinSupp P.zero i (u.fn i))) := by
    calc
      g.toFun u = g.toFun (listSum (finSuppMod I P) (ld.map fun i => singleFinSupp P.zero i (u.fn i))) :=
        congrArg g.toFun hde
      _ = listSum B (ld.map fun i => g.toFun (singleFinSupp P.zero i (u.fn i))) :=
        listSum_map_hom g ld (fun i => singleFinSupp P.zero i (u.fn i))
  dsimp only [h]
  rw [finSuppSum_eq_listSum A _ ld hnd hsu, listSum_map_hom f, hrhs]
  exact listSum_map_congr B ld _ _ (fun i _ => hliftI i (u.fn i))

private theorem finSuppMod_hasProjRes {G : Grp} (I : Type) :
    ∀ {n : Nat} {M : GModule G}, HasProjRes G M n → HasProjRes G (finSuppMod I M) n
  | 0, _, h => by
    cases h with
    | zero hP => exact HasProjRes.zero (finSuppMod_isProjective I hP)
  | n + 1, _, h => by
    cases h with
    | succ P K i q hP hEx hK =>
      exact HasProjRes.succ (finSuppMod I P) (finSuppMod I K)
        (finSuppModHom I i) (finSuppModHom I q)
        (finSuppMod_isProjective I hP)
        (finSuppMod_shortExact I i q hEx)
        (finSuppMod_hasProjRes I hK)

private noncomputable def sesSection {N G Q : Grp} (ses : ShortExactSeq N G Q) (q : Q.Carrier) :
    G.Carrier :=
  let := Classical.propDecidable
  if q = Q.one then G.one else Classical.choose (ses.proj_surj q)

private theorem sesSection_one {N G Q : Grp} (ses : ShortExactSeq N G Q) :
    sesSection ses Q.one = G.one := by
  dsimp only [sesSection]; rw [if_pos rfl]

private theorem sesSection_proj {N G Q : Grp} (ses : ShortExactSeq N G Q) (q : Q.Carrier) :
    ses.proj.toFun (sesSection ses q) = q := by
  let := Classical.propDecidable
  dsimp only [sesSection]
  by_cases h : q = Q.one
  · subst h; rw [if_pos rfl]; exact grpHom_map_one ses.proj
  · rw [if_neg h]; exact Classical.choose_spec (ses.proj_surj q)

private theorem sesCocycle_exists {N G Q : Grp} (ses : ShortExactSeq N G Q)
    (g : G.Carrier) (q : Q.Carrier) :
    ∃ n : N.Carrier,
      ses.incl.toFun n =
        G.mul (G.inv (sesSection ses (Q.mul (ses.proj.toFun g) q)))
              (G.mul g (sesSection ses q)) := by
  apply (ses.exact _).mp
  rw [ses.proj.map_mul, grpHom_map_inv, sesSection_proj, ses.proj.map_mul, sesSection_proj,
      Q.inv_mul_cancel]

private noncomputable def sesCocycle {N G Q : Grp} (ses : ShortExactSeq N G Q)
    (g : G.Carrier) (q : Q.Carrier) : N.Carrier :=
  Classical.choose (sesCocycle_exists ses g q)

private theorem sesCocycle_spec {N G Q : Grp} (ses : ShortExactSeq N G Q)
    (g : G.Carrier) (q : Q.Carrier) :
    G.mul g (sesSection ses q) =
      G.mul (sesSection ses (Q.mul (ses.proj.toFun g) q)) (ses.incl.toFun (sesCocycle ses g q)) := by
  have h := Classical.choose_spec (sesCocycle_exists ses g q)
  change ses.incl.toFun (sesCocycle ses g q) = _ at h
  rw [h, ← G.mul_assoc, grp_mul_inv_cancel, G.one_mul]

private theorem sesCocycle_one {N G Q : Grp} (ses : ShortExactSeq N G Q) (q : Q.Carrier) :
    sesCocycle ses G.one q = N.one := by
  apply ses.incl_inj
  apply grp_mul_left_cancel G (a := sesSection ses q)
  have h := sesCocycle_spec ses G.one q
  rw [G.one_mul, grpHom_map_one, Q.one_mul] at h
  rw [← h, grpHom_map_one, G.mul_one]

private theorem sesCocycle_mul {N G Q : Grp} (ses : ShortExactSeq N G Q)
    (g1 g2 : G.Carrier) (q : Q.Carrier) :
    sesCocycle ses (G.mul g1 g2) q =
      N.mul (sesCocycle ses g1 (Q.mul (ses.proj.toFun g2) q)) (sesCocycle ses g2 q) := by
  apply ses.incl_inj
  apply grp_mul_left_cancel G (a := sesSection ses (Q.mul (ses.proj.toFun (G.mul g1 g2)) q))
  calc
    G.mul (sesSection ses (Q.mul (ses.proj.toFun (G.mul g1 g2)) q))
          (ses.incl.toFun (sesCocycle ses (G.mul g1 g2) q))
      = G.mul (G.mul g1 g2) (sesSection ses q) := (sesCocycle_spec ses (G.mul g1 g2) q).symm
    _ = G.mul g1 (G.mul g2 (sesSection ses q)) := G.mul_assoc _ _ _
    _ = G.mul g1 (G.mul (sesSection ses (Q.mul (ses.proj.toFun g2) q))
          (ses.incl.toFun (sesCocycle ses g2 q))) := by rw [sesCocycle_spec ses g2 q]
    _ = G.mul (G.mul g1 (sesSection ses (Q.mul (ses.proj.toFun g2) q)))
          (ses.incl.toFun (sesCocycle ses g2 q)) := (G.mul_assoc _ _ _).symm
    _ = G.mul (G.mul (sesSection ses (Q.mul (ses.proj.toFun g1) (Q.mul (ses.proj.toFun g2) q)))
          (ses.incl.toFun (sesCocycle ses g1 (Q.mul (ses.proj.toFun g2) q))))
          (ses.incl.toFun (sesCocycle ses g2 q)) := by
            rw [sesCocycle_spec ses g1 (Q.mul (ses.proj.toFun g2) q)]
    _ = G.mul (sesSection ses (Q.mul (ses.proj.toFun (G.mul g1 g2)) q))
          (ses.incl.toFun (N.mul (sesCocycle ses g1 (Q.mul (ses.proj.toFun g2) q))
            (sesCocycle ses g2 q))) := by
            rw [G.mul_assoc, ← ses.incl.map_mul, ses.proj.map_mul, Q.mul_assoc]

private theorem sesCocycle_incl_one {N G Q : Grp} (ses : ShortExactSeq N G Q) (n : N.Carrier) :
    sesCocycle ses (ses.incl.toFun n) Q.one = n := by
  apply ses.incl_inj
  have h := sesCocycle_spec ses (ses.incl.toFun n) Q.one
  rw [sesSection_one, G.mul_one, (ses.exact _).mpr ⟨n, rfl⟩, Q.one_mul,
      sesSection_one, G.one_mul] at h
  exact h.symm

private noncomputable def indMod {N G Q : Grp} (ses : ShortExactSeq N G Q) (M : GModule N) :
    GModule G where
  Carrier := FinSupp Q.Carrier M.Carrier M.zero
  add := finSuppAdd M
  zero := ⟨fun _ => M.zero, ⟨[], fun _ _ => rfl⟩⟩
  neg := finSuppMap M.neg (mod_neg_zero M)
  add_assoc _ _ _ := finSupp_ext (fun _ => M.add_assoc _ _ _)
  zero_add _ := finSupp_ext (fun _ => M.zero_add _)
  add_comm _ _ := finSupp_ext (fun _ => M.add_comm _ _)
  neg_add_cancel _ := finSupp_ext (fun _ => M.neg_add_cancel _)
  act g f :=
    { fn := fun q =>
        M.act (sesCocycle ses g (Q.mul (Q.inv (ses.proj.toFun g)) q))
          (f.fn (Q.mul (Q.inv (ses.proj.toFun g)) q))
      supp := by
        rcases f.supp with ⟨l, hl⟩
        refine ⟨l.map (Q.mul (ses.proj.toFun g)), fun q hq => ?_⟩
        have hnot : Q.mul (Q.inv (ses.proj.toFun g)) q ∉ l := by
          intro hm
          apply hq
          have h' : Q.mul (ses.proj.toFun g) (Q.mul (Q.inv (ses.proj.toFun g)) q) ∈
              l.map (Q.mul (ses.proj.toFun g)) := List.mem_map_of_mem hm
          rw [← Q.mul_assoc, grp_mul_inv_cancel, Q.one_mul] at h'
          exact h'
        rw [hl _ hnot, mod_act_zero] }
  one_act _ := finSupp_ext (fun _ => by
    dsimp only
    rw [grpHom_map_one, grp_inv_one, Q.one_mul, sesCocycle_one, M.one_act])
  mul_act g1 g2 _ := finSupp_ext (fun q => by
    dsimp only
    have hq : Q.mul (Q.inv (ses.proj.toFun (G.mul g1 g2))) q =
        Q.mul (Q.inv (ses.proj.toFun g2)) (Q.mul (Q.inv (ses.proj.toFun g1)) q) := by
      rw [ses.proj.map_mul, grp_inv_mul, Q.mul_assoc]
    have hq2 : Q.mul (ses.proj.toFun g2)
        (Q.mul (Q.inv (ses.proj.toFun g2)) (Q.mul (Q.inv (ses.proj.toFun g1)) q)) =
        Q.mul (Q.inv (ses.proj.toFun g1)) q := by
      rw [← Q.mul_assoc, grp_mul_inv_cancel, Q.one_mul]
    rw [hq, sesCocycle_mul, hq2, M.mul_act])
  act_add _ _ _ := finSupp_ext (fun _ => M.act_add _ _ _)

private noncomputable def indModHom {N G Q : Grp} (ses : ShortExactSeq N G Q)
    {M1 M2 : GModule N} (φ : GModHom M1 M2) :
    GModHom (indMod ses M1) (indMod ses M2) where
  toFun := finSuppMap φ.toFun (modHom_map_zero φ)
  map_add _ _ := finSupp_ext (fun _ => φ.map_add _ _)
  map_act _ _ := finSupp_ext (fun _ => φ.map_act _ _)

private theorem indMod_shortExact {N G Q : Grp} (ses : ShortExactSeq N G Q)
    {K P M : GModule N} (i : GModHom K P) (q : GModHom P M) (hEx : ShortExactMod i q) :
    ShortExactMod (indModHom ses i) (indModHom ses q) := by
  have h := finSuppMod_shortExact Q.Carrier i q hEx
  exact ⟨h.inj, h.surj, h.exact⟩

private def restrictMod {G H : Grp} (p : GrpHom G H) (M : GModule H) : GModule G where
  Carrier := M.Carrier
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_comm := M.add_comm
  neg_add_cancel := M.neg_add_cancel
  act g x := M.act (p.toFun g) x
  one_act x := by rw [grpHom_map_one, M.one_act]
  mul_act g1 g2 x := by rw [p.map_mul, M.mul_act]
  act_add g x y := M.act_add (p.toFun g) x y

private theorem indMod_isProjective {N G Q : Grp} (ses : ShortExactSeq N G Q)
    {P : GModule N} (hP : IsProjective N P) : IsProjective G (indMod ses P) := by
  let := Classical.propDecidable
  intro A B f hf g
  let resA := restrictMod ses.incl A
  let resB := restrictMod ses.incl B
  let resF : GModHom resA resB :=
    { toFun := f.toFun
      map_add := f.map_add
      map_act := fun n x => f.map_act (ses.incl.toFun n) x }
  let g0 : GModHom P resB :=
    { toFun := fun x => g.toFun (singleFinSupp P.zero Q.one x)
      map_add := fun x y => by
        refine (congrArg g.toFun ?_).trans (g.map_add (singleFinSupp P.zero Q.one x) (singleFinSupp P.zero Q.one y))
        apply finSupp_ext; intro q
        dsimp only [indMod, finSuppAdd, singleFinSupp]
        by_cases hq : q = Q.one
        · simp only [if_pos hq]
        · simp only [if_neg hq, P.zero_add]
      map_act := fun n x => by
        refine (congrArg g.toFun ?_).trans (g.map_act (ses.incl.toFun n) (singleFinSupp P.zero Q.one x))
        apply finSupp_ext; intro q
        dsimp only [indMod, singleFinSupp]
        rw [(ses.exact _).mpr ⟨n, rfl⟩, grp_inv_one, Q.one_mul]
        by_cases hq : q = Q.one
        · subst hq; rw [if_pos rfl, if_pos rfl, sesCocycle_incl_one]
        · rw [if_neg hq, if_neg hq, mod_act_zero] }
  rcases hP resA resB resF hf g0 with ⟨h0, hh0⟩
  have h0_zero : h0.toFun P.zero = A.zero := modHom_map_zero h0
  have h0_add : ∀ x y, h0.toFun (P.add x y) = A.add (h0.toFun x) (h0.toFun y) := h0.map_add
  let h : GModHom (indMod ses P) A :=
    { toFun := fun u =>
        finSuppSum A
          { fn := fun q => A.act (sesSection ses q) (h0.toFun (u.fn q))
            supp := by
              rcases u.supp with ⟨l, hl⟩
              exact ⟨l, fun q hq => by rw [hl q hq, h0_zero, mod_act_zero]⟩ }
      map_add := fun u v =>
        finSuppSum_add_eq A _ _ _ (fun q => by
          exact (congrArg (A.act (sesSection ses q)) (h0_add (u.fn q) (v.fn q))).trans
            (A.act_add (sesSection ses q) (h0.toFun (u.fn q)) (h0.toFun (v.fn q))))
      map_act := fun r u => by
        rcases u.supp with ⟨l, hl⟩
        let ld := dedup l
        have hnd : NoDupList ld := dedup_nodup l
        have hnd' : NoDupList (ld.map (Q.mul (ses.proj.toFun r))) :=
          nodup_map_inj (Q.mul (ses.proj.toFun r)) (fun _ _ h => grp_mul_left_cancel Q h) hnd
        have hs1 : ∀ q, q ∉ ld.map (Q.mul (ses.proj.toFun r)) →
            A.act (sesSection ses q)
              (h0.toFun (P.act (sesCocycle ses r (Q.mul (Q.inv (ses.proj.toFun r)) q))
                (u.fn (Q.mul (Q.inv (ses.proj.toFun r)) q)))) = A.zero := by
          intro q hq
          have hnot : Q.mul (Q.inv (ses.proj.toFun r)) q ∉ l := by
            intro hm; apply hq
            have h' : Q.mul (ses.proj.toFun r) (Q.mul (Q.inv (ses.proj.toFun r)) q) ∈
                ld.map (Q.mul (ses.proj.toFun r)) :=
              List.mem_map_of_mem (mem_dedup.mpr hm)
            rw [← Q.mul_assoc, grp_mul_inv_cancel, Q.one_mul] at h'
            exact h'
          rw [hl _ hnot, mod_act_zero, h0_zero, mod_act_zero]
        have hs2 : ∀ q, q ∉ ld → A.act (sesSection ses q) (h0.toFun (u.fn q)) = A.zero :=
          fun q hq => by rw [hl q (fun hm => hq (mem_dedup.mpr hm)), h0_zero, mod_act_zero]
        change finSuppSum A _ = A.act r (finSuppSum A _)
        rw [finSuppSum_eq_listSum A _ (ld.map (Q.mul (ses.proj.toFun r))) hnd' hs1,
            finSuppSum_eq_listSum A _ ld hnd hs2,
            listSum_map_act, List.map_map]
        apply listSum_map_congr
        intro q _
        dsimp only [Function.comp_def]
        dsimp only [indMod]
        have hcancel : Q.mul (Q.inv (ses.proj.toFun r)) (Q.mul (ses.proj.toFun r) q) = q := by
          rw [← Q.mul_assoc, Q.inv_mul_cancel, Q.one_mul]
        rw [hcancel]
        have hact : h0.toFun (P.act (sesCocycle ses r q) (u.fn q)) =
            A.act (ses.incl.toFun (sesCocycle ses r q)) (h0.toFun (u.fn q)) :=
          h0.map_act (sesCocycle ses r q) (u.fn q)
        rw [hact]
        exact (A.mul_act _ _ (h0.toFun (u.fn q))).symm.trans
          ((congrArg (fun g => A.act g (h0.toFun (u.fn q))) (sesCocycle_spec ses r q).symm).trans
            (A.mul_act _ _ (h0.toFun (u.fn q)))) }
  refine ⟨h, ?_⟩
  intro u
  rcases u.supp with ⟨l, hl⟩
  let ld := dedup l
  have hnd : NoDupList ld := dedup_nodup l
  have hsu : ∀ q, q ∉ ld → A.act (sesSection ses q) (h0.toFun (u.fn q)) = A.zero :=
    fun q hq => by rw [hl q (fun hm => hq (mem_dedup.mpr hm)), h0_zero, mod_act_zero]
  have hde : u = listSum (indMod ses P)
      (ld.map fun q => (indMod ses P).act (sesSection ses q) (singleFinSupp P.zero Q.one (u.fn q))) := by
    apply finSupp_ext
    intro q0
    have hterm : ∀ q,
        ((indMod ses P).act (sesSection ses q) (singleFinSupp P.zero Q.one (u.fn q))).fn q0 =
        if q0 = q then u.fn q else P.zero := by
      intro q
      dsimp only [indMod, singleFinSupp]
      rw [sesSection_proj]
      have hcond : Q.mul (Q.inv q) q0 = Q.one ↔ q0 = q := by
        constructor
        · intro heq
          have h' := congrArg (Q.mul q) heq
          rw [← Q.mul_assoc, grp_mul_inv_cancel, Q.one_mul, Q.mul_one] at h'
          exact h'
        · intro heq; rw [heq, Q.inv_mul_cancel]
      by_cases hq : q0 = q
      · have hq1 : Q.mul (Q.inv q) q0 = Q.one := hcond.mpr hq
        rw [hq1, if_pos rfl, if_pos hq]
        have hcoc : sesCocycle ses (sesSection ses q) Q.one = N.one := by
          apply ses.incl_inj
          have hs := sesCocycle_spec ses (sesSection ses q) Q.one
          rw [sesSection_one, G.mul_one, sesSection_proj, Q.mul_one] at hs
          apply grp_mul_left_cancel G (a := sesSection ses q)
          rw [← hs, grpHom_map_one, G.mul_one]
        rw [hcoc, P.one_act]
      · rw [if_neg (fun hc => hq (hcond.mp hc)), if_neg hq, mod_act_zero]
    have hev : ∀ ls : List Q.Carrier, NoDupList ls →
        (listSum (indMod ses P) (ls.map fun q =>
          (indMod ses P).act (sesSection ses q) (singleFinSupp P.zero Q.one (u.fn q)))).fn q0 =
        if q0 ∈ ls then u.fn q0 else P.zero := by
      intro ls hls
      induction hls with
      | nil =>
        rw [if_neg (by intro hm; cases hm)]
        rfl
      | @cons a as ha _ ih =>
        change P.add (((indMod ses P).act (sesSection ses a) (singleFinSupp P.zero Q.one (u.fn a))).fn q0)
          ((listSum (indMod ses P) (as.map fun q =>
            (indMod ses P).act (sesSection ses q) (singleFinSupp P.zero Q.one (u.fn q)))).fn q0) = _
        rw [hterm a, ih]
        by_cases hqa : q0 = a
        · subst hqa
          have hhead : q0 ∈ q0 :: as := List.Mem.head _
          rw [if_pos rfl, if_neg ha, if_pos hhead, mod_add_zero]
        · rw [if_neg hqa, P.zero_add]
          have hm : q0 ∈ a :: as ↔ q0 ∈ as := by
            constructor
            · intro h'; cases h' with | head => exact absurd rfl hqa | tail _ h'' => exact h''
            · intro h'; exact List.Mem.tail _ h'
          by_cases hqas : q0 ∈ as
          · rw [if_pos hqas, if_pos (hm.mpr hqas)]
          · rw [if_neg hqas, if_neg (fun h' => hqas (hm.mp h'))]
    rw [hev ld hnd]
    by_cases hqld : q0 ∈ ld
    · rw [if_pos hqld]
    · rw [if_neg hqld]; exact hl q0 (fun hm => hqld (mem_dedup.mpr hm))
  have hrhs : g.toFun u =
      listSum B (ld.map fun q => g.toFun ((indMod ses P).act (sesSection ses q)
        (singleFinSupp P.zero Q.one (u.fn q)))) := by
    calc
      g.toFun u = g.toFun (listSum (indMod ses P) (ld.map fun q =>
          (indMod ses P).act (sesSection ses q) (singleFinSupp P.zero Q.one (u.fn q)))) :=
        congrArg g.toFun hde
      _ = listSum B (ld.map fun q => g.toFun ((indMod ses P).act (sesSection ses q)
          (singleFinSupp P.zero Q.one (u.fn q)))) :=
        listSum_map_hom g ld (fun q =>
          (indMod ses P).act (sesSection ses q) (singleFinSupp P.zero Q.one (u.fn q)))
  dsimp only [h]
  rw [finSuppSum_eq_listSum A _ ld hnd hsu, listSum_map_hom f, hrhs]
  apply listSum_map_congr
  intro q _
  dsimp only
  exact (f.map_act (sesSection ses q) (h0.toFun (u.fn q))).trans
    ((congrArg (B.act (sesSection ses q)) (hh0 (u.fn q))).trans
      (g.map_act (sesSection ses q) (singleFinSupp P.zero Q.one (u.fn q))).symm)

private theorem indMod_hasProjRes {N G Q : Grp} (ses : ShortExactSeq N G Q) :
    ∀ {n : Nat} {M : GModule N}, HasProjRes N M n → HasProjRes G (indMod ses M) n
  | 0, _, h => by
    cases h with
    | zero hP => exact HasProjRes.zero (indMod_isProjective ses hP)
  | n + 1, _, h => by
    cases h with
    | succ P K i q hP hEx hK =>
      exact HasProjRes.succ (indMod ses P) (indMod ses K)
        (indModHom ses i) (indModHom ses q)
        (indMod_isProjective ses hP)
        (indMod_shortExact ses i q hEx)
        (indMod_hasProjRes ses hK)

private theorem proj_Q_hasProjRes_G {N G Q : Grp} (ses : ShortExactSeq N G Q) {a : Nat}
    (hN : cdLe N a) {P : GModule Q} (hP : IsProjective Q P) :
    HasProjRes G (restrictMod ses.proj P) a := by
  let := Classical.propDecidable
  let F_N : GModule N := finSuppMod P.Carrier (trivialZModule N)
  have hFN : HasProjRes N F_N a := finSuppMod_hasProjRes P.Carrier hN
  have hInd : HasProjRes G (indMod ses F_N) a := indMod_hasProjRes ses hFN
  let F_Q : GModule Q :=
    { Carrier := (indMod ses F_N).Carrier
      add := (indMod ses F_N).add
      zero := (indMod ses F_N).zero
      neg := (indMod ses F_N).neg
      add_assoc := (indMod ses F_N).add_assoc
      zero_add := (indMod ses F_N).zero_add
      add_comm := (indMod ses F_N).add_comm
      neg_add_cancel := (indMod ses F_N).neg_add_cancel
      act := fun q u => (indMod ses F_N).act (sesSection ses q) u
      one_act := fun u => by rw [sesSection_one, (indMod ses F_N).one_act]
      mul_act := fun q1 q2 u => finSupp_ext (fun q => finSupp_ext (fun x => by
        dsimp only [indMod, F_N, finSuppMod, finSuppMap, trivialZModule]
        rw [sesSection_proj, sesSection_proj, sesSection_proj, grp_inv_mul, Q.mul_assoc]))
      act_add := fun q u v => (indMod ses F_N).act_add (sesSection ses q) u v }
  let isoFQ : GModIso (restrictMod ses.proj F_Q) (indMod ses F_N) :=
    { toHom :=
        { toFun := id
          map_add := fun _ _ => rfl
          map_act := fun g u => finSupp_ext (fun q => finSupp_ext (fun x => by
            dsimp only [restrictMod, F_Q, indMod, F_N, finSuppMod, finSuppMap, trivialZModule, id]
            rw [sesSection_proj])) }
      invHom :=
        { toFun := id
          map_add := fun _ _ => rfl
          map_act := fun g u => finSupp_ext (fun q => finSupp_ext (fun x => by
            dsimp only [restrictMod, F_Q, indMod, F_N, finSuppMod, finSuppMap, trivialZModule, id]
            rw [sesSection_proj])) }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let evalInner : F_N.Carrier → P.Carrier := fun w =>
    finSuppSum P
      { fn := fun x => zScale P (w.fn x) x
        supp := by
          rcases w.supp with ⟨l, hl⟩
          exact ⟨l, fun x hx => by
            have h0 : w.fn x = (0 : Int) := hl x hx
            rw [h0, zScale_zero]⟩ }
  have evalInner_zero : evalInner F_N.zero = P.zero :=
    finSuppSum_eq_listSum P
      { fn := fun x => zScale P (F_N.zero.fn x) x
        supp := ⟨[], fun _ _ => rfl⟩ }
      [] NoDupList.nil (fun _ _ => rfl)
  have evalInner_add : ∀ w1 w2, evalInner (F_N.add w1 w2) = P.add (evalInner w1) (evalInner w2) :=
    fun w1 w2 => finSuppSum_add_eq P _ _ _ (fun x => zScale_add P _ _ _)
  let evalQ : GModHom F_Q P :=
    { toFun := fun u =>
        finSuppSum P
          { fn := fun q => P.act q (evalInner (u.fn q))
            supp := by
              rcases u.supp with ⟨l, hl⟩
              exact ⟨l, fun q hq => by rw [hl q hq, evalInner_zero, mod_act_zero]⟩ }
      map_add := fun u v =>
        finSuppSum_add_eq P _ _ _ (fun q => by
          change P.act q (evalInner (F_N.add (u.fn q) (v.fn q))) =
            P.add (P.act q (evalInner (u.fn q))) (P.act q (evalInner (v.fn q)))
          rw [evalInner_add, P.act_add])
      map_act := fun r u => by
        rcases u.supp with ⟨l, hl⟩
        let ld := dedup l
        have hnd : NoDupList ld := dedup_nodup l
        have hnd' : NoDupList (ld.map (Q.mul r)) :=
          nodup_map_inj (Q.mul r) (fun _ _ h => grp_mul_left_cancel Q h) hnd
        have hact_fn : ∀ q, (F_Q.act r u).fn q = u.fn (Q.mul (Q.inv r) q) := by
          intro q
          apply finSupp_ext; intro x
          dsimp only [F_Q, indMod, F_N, finSuppMod, finSuppMap, trivialZModule]
          rw [sesSection_proj]
        have hs1 : ∀ q, q ∉ ld.map (Q.mul r) → P.act q (evalInner ((F_Q.act r u).fn q)) = P.zero := by
          intro q hq
          rw [hact_fn]
          have hnot : Q.mul (Q.inv r) q ∉ l := by
            intro hm; apply hq
            have h' : Q.mul r (Q.mul (Q.inv r) q) ∈ ld.map (Q.mul r) :=
              List.mem_map_of_mem (mem_dedup.mpr hm)
            rw [← Q.mul_assoc, grp_mul_inv_cancel, Q.one_mul] at h'
            exact h'
          rw [hl _ hnot, evalInner_zero, mod_act_zero]
        have hs2 : ∀ q, q ∉ ld → P.act q (evalInner (u.fn q)) = P.zero :=
          fun q hq => by rw [hl q (fun hm => hq (mem_dedup.mpr hm)), evalInner_zero, mod_act_zero]
        change finSuppSum P _ = P.act r (finSuppSum P _)
        rw [finSuppSum_eq_listSum P _ (ld.map (Q.mul r)) hnd' hs1,
            finSuppSum_eq_listSum P _ ld hnd hs2,
            listSum_map_act, List.map_map]
        apply listSum_map_congr
        intro q _
        dsimp only [Function.comp_def]
        rw [hact_fn, ← Q.mul_assoc, Q.inv_mul_cancel, Q.one_mul, P.mul_act] }
  have heval_surj : ∀ x : P.Carrier, ∃ u : F_Q.Carrier, evalQ.toFun u = x := by
    intro x
    let w : F_N.Carrier := singleFinSupp (0 : Int) x 1
    let u : F_Q.Carrier := singleFinSupp F_N.zero Q.one w
    refine ⟨u, ?_⟩
    have hinner : evalInner w = x := by
      dsimp only [evalInner]
      have heq :
          ({ fn := fun y => zScale P (w.fn y) y
             supp := by
               rcases w.supp with ⟨l, hl⟩
               exact ⟨l, fun y hy => by have h0 : w.fn y = (0 : Int) := hl y hy; rw [h0, zScale_zero]⟩ } :
            FinSupp P.Carrier P.Carrier P.zero) = singleFinSupp P.zero x x := by
        apply finSupp_ext; intro y; dsimp only [w, singleFinSupp]
        by_cases hyx : y = x
        · subst hyx; rw [if_pos rfl, if_pos rfl, zScale_one]
        · rw [if_neg hyx, if_neg hyx, zScale_zero]
      rw [heq, finSuppSum_single]
    dsimp only [evalQ]
    have heq :
        ({ fn := fun q => P.act q (evalInner (u.fn q))
           supp := by rcases u.supp with ⟨l, hl⟩; exact ⟨l, fun q hq => by rw [hl q hq, evalInner_zero, mod_act_zero]⟩ } :
          FinSupp Q.Carrier P.Carrier P.zero) = singleFinSupp P.zero Q.one x := by
      apply finSupp_ext; intro q; dsimp only [u, singleFinSupp]
      by_cases hq1 : q = Q.one
      · subst hq1; rw [if_pos rfl, if_pos rfl, hinner, P.one_act]
      · rw [if_neg hq1, if_neg hq1, evalInner_zero, mod_act_zero]
    rw [heq, finSuppSum_single]
  rcases hP F_Q P evalQ heval_surj (modHomId P) with ⟨sQ, hsQ⟩
  let isoQ := split_shortExact_iso (kerIncl evalQ) evalQ (ker_shortExact evalQ heval_surj) sQ hsQ
  let resIso : GModIso (directSumMod (restrictMod ses.proj P) (restrictMod ses.proj (kerMod evalQ)))
      (indMod ses F_N) :=
    { toHom :=
        { toFun := fun x => isoFQ.toHom.toFun (isoQ.toHom.toFun (x.2, x.1))
          map_add := fun x y => isoQ.toHom.map_add (x.2, x.1) (y.2, y.1)
          map_act := fun g x =>
            (isoQ.toHom.map_act (ses.proj.toFun g) (x.2, x.1)).trans
              (isoFQ.toHom.map_act g (isoQ.toHom.toFun (x.2, x.1))) }
      invHom :=
        { toFun := fun u =>
            let p := isoQ.invHom.toFun (isoFQ.invHom.toFun u)
            (p.2, p.1)
          map_add := fun u v => by
            have h1 := isoQ.invHom.map_add (isoFQ.invHom.toFun u) (isoFQ.invHom.toFun v)
            exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
          map_act := fun g u => by
            have h1 := isoFQ.invHom.map_act g u
            have h2 := isoQ.invHom.map_act (ses.proj.toFun g) (isoFQ.invHom.toFun u)
            have h3 := (congrArg isoQ.invHom.toFun h1).trans h2
            exact Prod.ext (congrArg Prod.snd h3) (congrArg Prod.fst h3) }
      left_inv := fun ⟨p, k⟩ => by
        have h1 : isoFQ.invHom.toFun (isoFQ.toHom.toFun (isoQ.toHom.toFun (k, p))) =
            isoQ.toHom.toFun (k, p) := isoFQ.left_inv _
        have h2 : isoQ.invHom.toFun (isoQ.toHom.toFun (k, p)) = (k, p) := isoQ.left_inv (k, p)
        dsimp only
        rw [h1, h2]
      right_inv := fun u => by
        have h1 : isoQ.toHom.toFun (isoQ.invHom.toFun (isoFQ.invHom.toFun u)) =
            isoFQ.invHom.toFun u := isoQ.right_inv _
        have h2 : isoFQ.toHom.toFun (isoFQ.invHom.toFun u) = u := isoFQ.right_inv u
        exact (congrArg isoFQ.toHom.toFun h1).trans h2 }
  exact directSummand_hasProjRes resIso hInd

private theorem restrict_hasProjRes {N G Q : Grp} (ses : ShortExactSeq N G Q) {a : Nat}
    (hN : cdLe N a) :
    ∀ {b : Nat} {M : GModule Q}, HasProjRes Q M b → HasProjRes G (restrictMod ses.proj M) (a + b)
  | 0, _, hM => by
    cases hM with
    | zero hPM => exact proj_Q_hasProjRes_G ses hN hPM
  | b + 1, M, hM => by
    cases hM with
    | succ P K i q hP hEx hK =>
      let i' : GModHom (restrictMod ses.proj K) (restrictMod ses.proj P) :=
        { toFun := i.toFun
          map_add := i.map_add
          map_act := fun g x => i.map_act (ses.proj.toFun g) x }
      let q' : GModHom (restrictMod ses.proj P) (restrictMod ses.proj M) :=
        { toFun := q.toFun
          map_add := q.map_add
          map_act := fun g x => q.map_act (ses.proj.toFun g) x }
      have hEx' : ShortExactMod i' q' := ⟨hEx.inj, hEx.surj, hEx.exact⟩
      have hPG : HasProjRes G (restrictMod ses.proj P) a := proj_Q_hasProjRes_G ses hN hP
      have hKG : HasProjRes G (restrictMod ses.proj K) (a + b) := restrict_hasProjRes ses hN hK
      have hres := coker_hasProjRes i' q' hEx' hPG hKG
      have hmax : max a (a + b + 1) = a + (b + 1) := by omega
      rw [hmax] at hres
      exact hres

private theorem cd_subadditive {N G Q : Grp} (ses : ShortExactSeq N G Q) {a b : Nat}
    (hN : cdLe N a) (hQ : cdLe Q b) : cdLe G (a + b) :=
  restrict_hasProjRes ses hN hQ

private theorem vcd_subadditive {N G Q : Grp} (ses : ShortExactSeq N G Q) {a b : Nat}
    (hN : cdLe N a) (hQ : vcdLe Q b) : vcdLe G (a + b) := by
  rcases hQ with ⟨HQ, ⟨lQ, hlQ⟩, hcdHQ⟩
  let HG : Subgroup G :=
    { mem := fun g => HQ.mem (ses.proj.toFun g)
      one_mem := by rw [grpHom_map_one]; exact HQ.one_mem
      mul_mem := fun ha hb => by rw [ses.proj.map_mul]; exact HQ.mul_mem ha hb
      inv_mem := fun ha => by rw [grpHom_map_inv]; exact HQ.inv_mem ha }
  have hfi : FiniteIndex HG := by
    refine ⟨lQ.map (sesSection ses), fun g => ?_⟩
    rcases hlQ (ses.proj.toFun g) with ⟨r, hr, hmem⟩
    refine ⟨sesSection ses r, List.mem_map_of_mem hr, ?_⟩
    change HQ.mem (ses.proj.toFun (G.mul (G.inv (sesSection ses r)) g))
    rw [ses.proj.map_mul, grpHom_map_inv, sesSection_proj]
    exact hmem
  let sesH : ShortExactSeq N HG.toGrp HQ.toGrp :=
    { incl :=
        { toFun := fun n => ⟨ses.incl.toFun n, by
            change HQ.mem (ses.proj.toFun (ses.incl.toFun n))
            rw [(ses.exact _).mpr ⟨n, rfl⟩]
            exact HQ.one_mem⟩
          map_mul := fun x y => Subtype.ext (ses.incl.map_mul x y) }
      proj :=
        { toFun := fun g => ⟨ses.proj.toFun g.1, g.2⟩
          map_mul := fun x y => Subtype.ext (ses.proj.map_mul x.1 y.1) }
      incl_inj := fun x y h => ses.incl_inj x y (congrArg Subtype.val h)
      proj_surj := fun ⟨q, hq⟩ => by
        rcases ses.proj_surj q with ⟨g, hg⟩
        exact ⟨⟨g, by change HQ.mem (ses.proj.toFun g); rw [hg]; exact hq⟩, Subtype.ext hg⟩
      exact := fun ⟨g, _⟩ => by
        constructor
        · intro h1
          have h1' : ses.proj.toFun g = Q.one := congrArg Subtype.val h1
          rcases (ses.exact g).mp h1' with ⟨n, hn⟩
          exact ⟨n, Subtype.ext hn⟩
        · rintro ⟨n, hn⟩
          exact Subtype.ext ((ses.exact g).mpr ⟨n, congrArg Subtype.val hn⟩) }
  exact ⟨HG, hfi, cd_subadditive sesH hN hcdHQ⟩

/-! ### Part 3: `cd(ℤ) ≤ 1` and iterated `cd ≤ 1` extensions -/

private def intListSum : List Int → Int
  | [] => 0
  | x :: xs => x + intListSum xs

private theorem intListSum_eq : ∀ l : List Int,
    (listSum (trivialZModule intGrp) l : Int) = intListSum l
  | [] => rfl
  | x :: xs => congrArg (x + ·) (intListSum_eq xs)

private theorem intListSum_append : ∀ l1 l2 : List Int,
    intListSum (l1 ++ l2) = intListSum l1 + intListSum l2
  | [], l2 => by simp [intListSum]
  | x :: xs, l2 => by
    simp only [List.cons_append, intListSum, intListSum_append xs l2]
    omega

private theorem int_cd_le_one : cdLe intGrp 1 := by
  let F := freeGMod intGrp Unit
  have hF : IsProjective intGrp F := freeGMod_isProjective intGrp Unit
  let aug : GModHom F (trivialZModule intGrp) := freeEval (trivialZModule intGrp) (fun _ => (1 : Int))
  let diff : GModHom F F :=
    { toFun := fun f =>
        { fn := fun (p : Unit × Int) => f.fn ((), p.2 - 1) - f.fn ((), p.2)
          supp := by
            rcases f.supp with ⟨l, hl⟩
            let l' : List (Unit × Int) := l
            refine ⟨l' ++ l'.map (fun (p : Unit × Int) => ((), p.2 + 1)), fun p hp => ?_⟩
            rcases p with ⟨⟨⟩, (x : Int)⟩
            have h1 : ((), x) ∉ l' := fun hm => hp (List.mem_append_left _ hm)
            have h2 : ((), x - 1) ∉ l' := by
              intro hm; apply hp
              apply List.mem_append_right
              have h' : ((), x - 1 + 1) ∈ l'.map (fun (q : Unit × Int) => ((), q.2 + 1)) :=
                List.mem_map_of_mem hm
              have hsub : x - 1 + 1 = x := by omega
              rw [hsub] at h'
              exact h'
            have hz1 : f.fn ((), x) = 0 := hl ((), x) h1
            have hz2 : f.fn ((), x - 1) = 0 := hl ((), x - 1) h2
            rw [hz2, hz1]; rfl }
      map_add := fun f1 f2 => finSupp_ext (fun (p : Unit × Int) => by
        change (f1.fn ((), p.2 - 1) + f2.fn ((), p.2 - 1)) - (f1.fn ((), p.2) + f2.fn ((), p.2)) =
          (f1.fn ((), p.2 - 1) - f1.fn ((), p.2)) + (f2.fn ((), p.2 - 1) - f2.fn ((), p.2))
        omega)
      map_act := fun (g : Int) f => finSupp_ext (fun (p : Unit × Int) => by
        change f.fn ((), (-g) + (p.2 - 1)) - f.fn ((), (-g) + p.2) =
          f.fn ((), ((-g) + p.2) - 1) - f.fn ((), (-g) + p.2)
        have h : (-g) + (p.2 - 1) = ((-g) + p.2) - 1 := by omega
        rw [h]; rfl) }
  have hbounds : ∀ (l : List (Unit × Int)),
      ∃ M : Int, 0 ≤ M ∧ ∀ p ∈ l, -M ≤ p.2 ∧ p.2 ≤ M := by
    intro l
    induction l with
    | nil => exact ⟨0, Int.le_refl 0, fun _ h => by cases h⟩
    | cons a as ih =>
      rcases ih with ⟨M, hM0, hM⟩
      let M' : Int := max M (max a.2 (-a.2))
      refine ⟨M', by omega, fun p hp => ?_⟩
      cases hp with
      | head => omega
      | tail _ h' => have := hM p h'; omega
  have intRange_nodup : ∀ (a : Int) (n : Nat),
      NoDupList ((List.range n).map (fun (k : Nat) => ((), a + (k : Int)))) := by
    intro a n
    induction n generalizing a with
    | zero => exact NoDupList.nil
    | succ n ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      apply NoDupList.cons
      · intro hm
        rcases List.mem_map.mp hm with ⟨k, _, hk⟩
        have hk2 := congrArg Prod.snd hk
        dsimp only [Function.comp_def] at hk2
        omega
      · have heq :
            (List.range n).map ((fun (k : Nat) => ((), a + (k : Int))) ∘ Nat.succ) =
            (List.range n).map (fun (k : Nat) => ((), (a + 1) + (k : Int))) := by
          apply List.map_congr_left
          intro k _
          dsimp only [Function.comp_def]
          exact Prod.ext rfl (by omega)
        rw [heq]
        exact ih (a + 1)
  have intRange_mem : ∀ (a : Int) (n : Nat) (x : Int),
      a ≤ x → x < a + (n : Int) →
      ((), x) ∈ (List.range n).map (fun (k : Nat) => ((), a + (k : Int))) := by
    intro a n x h1 h2
    have hnat : (x - a).toNat < n := by omega
    have hmem : (x - a).toNat ∈ List.range n := List.mem_range.mpr hnat
    have h' := List.mem_map_of_mem (f := fun (k : Nat) => ((), a + (k : Int))) hmem
    have heq : a + ((x - a).toNat : Int) = x := by omega
    rw [heq] at h'
    exact h'
  have aug_eq_range : ∀ (f : F.Carrier) (a : Int) (n : Nat),
      (∀ x : Int, x < a ∨ a + (n : Int) ≤ x → f.fn ((), x) = 0) →
      (aug.toFun f : Int) = intListSum
        ((List.range n).map (fun (k : Nat) => f.fn ((), a + (k : Int)))) := by
    intro f a n hsupp
    rw [← intListSum_eq]
    dsimp only [aug, freeEval]
    let rng : List (Unit × intGrp.Carrier) := (List.range n).map (fun (k : Nat) => ((), a + (k : Int)))
    rw [finSuppSum_eq_listSum (trivialZModule intGrp) _ rng (intRange_nodup a n)]
    · dsimp only [rng]
      rw [List.map_map]
      apply listSum_map_congr
      intro k _
      exact zScale_trivial_one _
    · intro p hp
      rcases p with ⟨⟨⟩, (x : Int)⟩
      have hout : x < a ∨ a + (n : Int) ≤ x := by
        by_cases h1 : x < a
        · exact Or.inl h1
        · by_cases h2 : a + (n : Int) ≤ x
          · exact Or.inr h2
          · exact absurd (intRange_mem a n x (by omega) (by omega)) hp
      have hz : f.fn ((), x) = 0 := hsupp x hout
      change (zScale (trivialZModule intGrp) (f.fn ((), x)) (1 : Int) : Int) = (0 : Int)
      rw [hz]; rfl
  have telescope : ∀ (f : Int → Int) (a : Int) (n : Nat),
      intListSum ((List.range n).map (fun (k : Nat) => f (a + (k : Int) - 1) - f (a + (k : Int)))) =
        f (a - 1) - f (a + (n : Int) - 1) := by
    intro f a n
    induction n generalizing a with
    | zero =>
      simp only [List.range_zero, List.map_nil, intListSum]
      have h0 : a + ((0 : Nat) : Int) - 1 = a - 1 := by omega
      rw [h0]; omega
    | succ n ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, intListSum]
      have heq :
          (List.range n).map ((fun (k : Nat) => f (a + (k : Int) - 1) - f (a + (k : Int))) ∘ Nat.succ) =
          (List.range n).map (fun (k : Nat) => f ((a + 1) + (k : Int) - 1) - f ((a + 1) + (k : Int))) := by
        apply List.map_congr_left
        intro k _
        dsimp only [Function.comp_def]
        have h1 : a + ((k + 1 : Nat) : Int) - 1 = (a + 1) + (k : Int) - 1 := by omega
        have h2 : a + ((k + 1 : Nat) : Int) = (a + 1) + (k : Int) := by omega
        rw [h1, h2]
      rw [heq, ih (a + 1)]
      have h1 : a + ((0 : Nat) : Int) - 1 = a - 1 := by omega
      have h2 : a + ((0 : Nat) : Int) = a := by omega
      have h3 : a + 1 - 1 = a := by omega
      have h4 : a + 1 + (n : Int) - 1 = a + ((n + 1 : Nat) : Int) - 1 := by omega
      rw [h1, h2, h3, h4]
      omega
  have hEx : ShortExactMod diff aug := by
    refine ⟨?_, ?_, ?_⟩
    · intro f1 f2 h12
      let f1v : Int → Int := fun y => f1.fn ((), y)
      let f2v : Int → Int := fun y => f2.fn ((), y)
      have hstep : ∀ y : Int, f1v (y - 1) - f2v (y - 1) = f1v y - f2v y := by
        intro y
        have hy := congrArg (fun u => u.fn ((), y)) h12
        dsimp only [diff] at hy
        change f1v (y - 1) - f1v y = f2v (y - 1) - f2v y at hy
        omega
      have hshift : ∀ (n : Nat) (y : Int), f1v y - f2v y = f1v (y + (n : Int)) - f2v (y + (n : Int)) := by
        intro n
        induction n with
        | zero => intro y; simp
        | succ n ih =>
          intro y
          rw [ih y]
          have h' := hstep (y + ((n + 1 : Nat) : Int))
          have hs : y + ((n + 1 : Nat) : Int) - 1 = y + (n : Int) := by omega
          rw [hs] at h'
          exact h'
      apply finSupp_ext
      rintro ⟨⟨⟩, (x : Int)⟩
      rcases f1.supp with ⟨l1, hl1⟩
      rcases f2.supp with ⟨l2, hl2⟩
      rcases hbounds (l1 ++ l2) with ⟨M, _, hM⟩
      let N : Nat := (M + 1 - x).toNat
      have h1not : ((), x + (N : Int)) ∉ l1 := fun hm => by
        have := hM _ (List.mem_append_left l2 hm); omega
      have h2not : ((), x + (N : Int)) ∉ l2 := fun hm => by
        have := hM _ (List.mem_append_right l1 hm); omega
      have h0 := hshift N x
      have h1z : f1v (x + (N : Int)) = 0 := hl1 ((), x + (N : Int)) h1not
      have h2z : f2v (x + (N : Int)) = 0 := hl2 ((), x + (N : Int)) h2not
      rw [h1z, h2z] at h0
      change f1v x = f2v x
      omega
    · intro (m : Int)
      let s0 : F.Carrier := singleFinSupp (0 : Int) ((), (0 : Int)) m
      refine ⟨s0, ?_⟩
      have h := aug_eq_range s0 0 1 (fun x hx => by
        have hne : (((), x) : Unit × Int) ≠ ((), (0 : Int)) := fun heq => by
          have : x = 0 := congrArg Prod.snd heq
          omega
        change (let := Classical.propDecidable; if (((), x) : Unit × Int) = ((), (0 : Int)) then m else (0 : Int)) = 0
        exact if_neg hne)
      change (aug.toFun s0 : Int) = m
      rw [h]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        intListSum]
      have h0 : (0 : Int) + ((0 : Nat) : Int) = 0 := by omega
      rw [h0]
      change (let := Classical.propDecidable; if (((), (0 : Int)) : Unit × Int) = ((), (0 : Int)) then m else (0 : Int)) + (0 : Int) = m
      rw [if_pos rfl, Int.add_zero]
    · intro f
      constructor
      · intro haug
        let fv : Int → Int := fun y => f.fn ((), y)
        rcases f.supp with ⟨l, hl⟩
        rcases hbounds l with ⟨M, hM0, hM⟩
        have hfsupp : ∀ x, x < -M ∨ M + 1 ≤ x → fv x = 0 := by
          intro x hx
          apply hl
          intro hm
          have := hM _ hm
          omega
        let sumR : Nat → Int := fun n =>
          intListSum ((List.range n).map (fun (k : Nat) => fv (-M + (k : Int))))
        have hsumR_one : sumR 1 = fv (-M) := by
          dsimp only [sumR]
          simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
            intListSum]
          have h0 : -M + ((0 : Nat) : Int) = -M := by omega
          rw [h0]; omega
        have hsumR_succ : ∀ n, sumR (n + 1) = sumR n + fv (-M + (n : Int)) := by
          intro n
          dsimp only [sumR]
          rw [List.range_succ, List.map_append, intListSum_append]
          simp only [List.map_cons, List.map_nil, intListSum]
          omega
        let partialSum : Int → Int := fun x =>
          if x < -M then 0 else - sumR (x - (-M) + 1).toNat
        have hps_step : ∀ x : Int, partialSum (x - 1) - partialSum x = fv x := by
          intro x
          by_cases hx1 : x < -M
          · have hx0 : x - 1 < -M := by omega
            dsimp only [partialSum]
            rw [if_pos hx0, if_pos hx1, hfsupp x (Or.inl hx1)]
            rfl
          · by_cases hx2 : x = -M
            · subst hx2
              dsimp only [partialSum]
              rw [if_pos (by omega), if_neg (by omega)]
              have hlen : (-M - -M + 1).toNat = 1 := by omega
              rw [hlen, hsumR_one]
              omega
            · have hx0 : ¬(x - 1 < -M) := by omega
              dsimp only [partialSum]
              rw [if_neg hx0, if_neg hx1]
              have hlen : (x - -M + 1).toNat = (x - 1 - -M + 1).toNat + 1 := by omega
              rw [hlen, hsumR_succ]
              have hlast : -M + (((x - 1 - -M + 1).toNat : Int)) = x := by omega
              rw [hlast]
              omega
        have hps_supp : ∀ x, x < -M ∨ M ≤ x → partialSum x = 0 := by
          intro x hx
          cases hx with
          | inl hlt => dsimp only [partialSum]; rw [if_pos hlt]
          | inr hge =>
            dsimp only [partialSum]
            rw [if_neg (by omega)]
            have ha := aug_eq_range f (-M) ((x - -M + 1).toNat) (fun y hy => by
              cases hy with
              | inl hy1 => exact hfsupp y (Or.inl hy1)
              | inr hy2 => exact hfsupp y (Or.inr (by omega)))
            have haug0 : (aug.toFun f : Int) = (0 : Int) := haug
            dsimp only [sumR, fv]
            rw [← ha, haug0]; rfl
        let g : F.Carrier :=
          { fn := fun p => partialSum p.2
            supp := ⟨(List.range ((2 * M + 1).toNat)).map (fun (k : Nat) => ((), -M + (k : Int))),
              fun p hp => by
                rcases p with ⟨⟨⟩, (x : Int)⟩
                have hout : x < -M ∨ M ≤ x := by
                  by_cases h1 : x < -M
                  · exact Or.inl h1
                  · by_cases h2 : M ≤ x
                    · exact Or.inr h2
                    · exact absurd (intRange_mem (-M) ((2 * M + 1).toNat) x (by omega) (by omega)) hp
                exact hps_supp x hout⟩ }
        exact ⟨g, finSupp_ext (fun p => by
          rcases p with ⟨⟨⟩, (x : Int)⟩
          dsimp only [diff, g]
          exact hps_step x)⟩
      · rintro ⟨g, rfl⟩
        rcases g.supp with ⟨l, hl⟩
        rcases hbounds l with ⟨M, hM0, hM⟩
        let gv : Int → Int := fun y => g.fn ((), y)
        have hgsupp : ∀ x : Int, x < -M ∨ M < x → gv x = 0 := by
          intro x hx
          apply hl
          intro hm; have := hM _ hm; omega
        have hdsupp : ∀ x : Int, x < -M ∨ -M + ((2 * M + 2).toNat : Int) ≤ x →
            (diff.toFun g).fn ((), x) = 0 := by
          intro x hx
          change gv (x - 1) - gv x = 0
          cases hx with
          | inl hlt =>
            rw [hgsupp (x - 1) (Or.inl (by omega)), hgsupp x (Or.inl hlt)]; rfl
          | inr hge =>
            rw [hgsupp (x - 1) (Or.inr (by omega)), hgsupp x (Or.inr (by omega))]; rfl
        change (aug.toFun (diff.toFun g) : Int) = (0 : Int)
        rw [aug_eq_range (diff.toFun g) (-M) ((2 * M + 2).toNat) hdsupp]
        have htel := telescope gv (-M) ((2 * M + 2).toNat)
        change intListSum ((List.range ((2 * M + 2).toNat)).map
          (fun (k : Nat) => gv (-M + (k : Int) - 1) - gv (-M + (k : Int)))) = 0
        rw [htel, hgsupp (-M - 1) (Or.inl (by omega)), hgsupp (-M + ((2 * M + 2).toNat : Int) - 1) (Or.inr (by omega))]
        rfl
  exact HasProjRes.succ F F diff aug hF hEx (HasProjRes.zero hF)

private theorem iteratedCd1Ext_cdLe : ∀ {k : Nat} {G : Grp}, IteratedCd1Ext k G → cdLe G k
  | 0, _, IteratedCd1Ext.base _ h0 => h0
  | k + 1, _, IteratedCd1Ext.step ses hN hQ => by
    have h := cd_subadditive ses hN (iteratedCd1Ext_cdLe hQ)
    rw [Nat.add_comm] at h
    exact h

/-! ### Part 4: Harer vcd and surface braid cd relations for punctured surfaces -/

private theorem harer_punctured_hyperbolic (g n k : Nat) (hn : n ≥ 1)
    (hhyp : surfaceEulerChar g n < 0) (hk : k ≥ 1) :
    harerVcd g (n + k) = surfaceBraidCd g n k + harerVcd g n := by
  dsimp only [surfaceEulerChar] at hhyp
  match g with
  | 0 =>
    have hne0 : ¬(n = 0) := by omega
    have hne1 : ¬(2 * 0 + n = 1) := by omega
    simp only [harerVcd, surfaceBraidCd, hne0, hne1, ↓reduceIte]
    omega
  | 1 =>
    have hne0 : ¬(n = 0) := by omega
    have hnk : ¬(n + k = 0) := by omega
    have hne1 : ¬(2 * 1 + n = 1) := by omega
    simp only [harerVcd, surfaceBraidCd, hnk, hne0, hne1, ↓reduceIte]
    omega
  | g' + 2 =>
    have hne0 : ¬(n = 0) := by omega
    have hnk : ¬(n + k = 0) := by omega
    have hne1 : ¬(2 * (g' + 2) + n = 1) := by omega
    simp only [harerVcd, surfaceBraidCd, hnk, hne0, hne1, ↓reduceIte]
    omega

private theorem harer_closed (g k : Nat) (hg : g ≥ 2) (hk : k ≥ 1) :
    harerVcd g k = surfaceBraidCd g 0 k + harerVcd g 0 := by
  match g with
  | 0 => omega
  | 1 => omega
  | g' + 2 =>
    have hkne0 : ¬(k = 0) := by omega
    have hne0 : ¬(g' + 2 = 0) := by omega
    simp only [harerVcd, surfaceBraidCd, hkne0, hne0, ↓reduceIte]
    omega

private theorem harer_nonhyperbolic_le (n k : Nat) (hn : n ≥ 1)
    (hnonhyp : surfaceEulerChar 0 n ≥ 0) (hk : k ≥ 1) :
    harerVcd 0 (n + k) ≤ surfaceBraidCd 0 n k + harerVcd 0 n := by
  dsimp only [surfaceEulerChar] at hnonhyp
  have hne0 : ¬(n = 0) := by omega
  by_cases h1 : 2 * 0 + n = 1
  · simp only [harerVcd, surfaceBraidCd, hne0, h1, ↓reduceIte]; omega
  · simp only [harerVcd, surfaceBraidCd, hne0, h1, ↓reduceIte]; omega

private theorem harer_plane_strict (k : Nat) (hk : k ≥ 2) :
    harerVcd 0 (1 + k) < surfaceBraidCd 0 1 k + harerVcd 0 1 := by
  have hne0 : ¬(1 = 0) := by omega
  have heq1 : 2 * 0 + 1 = 1 := by omega
  simp only [harerVcd, surfaceBraidCd, hne0, heq1, ↓reduceIte]
  omega

private theorem harer_annulus_strict (k : Nat) (hk : k ≥ 1) :
    harerVcd 0 (2 + k) < surfaceBraidCd 0 2 k + harerVcd 0 2 := by
  have hne0 : ¬(2 = 0) := by omega
  have hne1 : ¬(2 * 0 + 2 = 1) := by omega
  simp only [harerVcd, surfaceBraidCd, hne0, hne1, ↓reduceIte]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_410587.main :=
  ⟨fun _ _ _ ses _ _ => ⟨cd_subadditive ses, vcd_subadditive ses⟩,
   ⟨int_cd_le_one, fun _ _ h => iteratedCd1Ext_cdLe h⟩,
   ⟨harer_punctured_hyperbolic, harer_closed, harer_nonhyperbolic_le,
    harer_plane_strict, harer_annulus_strict⟩⟩
