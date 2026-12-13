import OMAStatements.S_mo_439120

namespace OMA

open OMA.S_mo_439120

section AbGroupHelpers

private theorem ab_add_zero {A : Type} (G : AbGroup A) (a : A) :
    G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_right_neg {A : Type} (G : AbGroup A) (a : A) :
    G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_add_left_cancel {A : Type} (G : AbGroup A) {a b c : A}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

private theorem ab_neg_zero {A : Type} (G : AbGroup A) :
    G.neg G.zero = G.zero := by
  apply ab_add_left_cancel G (a := G.zero)
  rw [ab_add_right_neg, G.zero_add]

private theorem ab_neg_neg {A : Type} (G : AbGroup A) (a : A) :
    G.neg (G.neg a) = a := by
  apply ab_add_left_cancel G (a := G.neg a)
  rw [ab_add_right_neg, G.add_left_neg]

private theorem ab_neg_add {A : Type} (G : AbGroup A) (a b : A) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel G (a := G.add a b)
  rw [ab_add_right_neg]
  symm
  calc G.add (G.add a b) (G.add (G.neg a) (G.neg b))
      = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
        rw [← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc]
    _ = G.add a (G.add (G.neg a) G.zero) := by rw [ab_add_right_neg]
    _ = G.add a (G.neg a) := by rw [ab_add_zero]
    _ = G.zero := ab_add_right_neg G a

private theorem ab_sub_self {A : Type} (G : AbGroup A) (a : A) :
    G.add a (G.neg a) = G.zero := ab_add_right_neg G a

private theorem ab_add4 {A : Type} (G : AbGroup A) (a b c d : A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  calc G.add (G.add a b) (G.add c d)
      = G.add a (G.add b (G.add c d)) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.add b c) d) := by rw [G.add_assoc]
    _ = G.add a (G.add (G.add c b) d) := by rw [G.add_comm b c]
    _ = G.add a (G.add c (G.add b d)) := by rw [G.add_assoc]
    _ = G.add (G.add a c) (G.add b d) := (G.add_assoc _ _ _).symm

private theorem natSmul_zero {A : Type} (G : AbGroup A) (n : Nat) :
    natSmul G n G.zero = G.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [natSmul, ih, G.zero_add]

private theorem natSmul_add {A : Type} (G : AbGroup A) (n : Nat) (x y : A) :
    natSmul G n (G.add x y) = G.add (natSmul G n x) (natSmul G n y) := by
  induction n with
  | zero => simp only [natSmul, G.zero_add]
  | succ k ih =>
    simp only [natSmul, ih]
    exact ab_add4 G x y (natSmul G k x) (natSmul G k y)

private theorem natSmul_neg {A : Type} (G : AbGroup A) (n : Nat) (x : A) :
    natSmul G n (G.neg x) = G.neg (natSmul G n x) := by
  induction n with
  | zero => simp only [natSmul, ab_neg_zero]
  | succ k ih => simp only [natSmul, ih, ab_neg_add]

private theorem zSmul_zero {A : Type} (G : AbGroup A) (m : Int) :
    zSmul G m G.zero = G.zero := by
  cases m with
  | ofNat n => exact natSmul_zero G n
  | negSucc n => simp only [zSmul, natSmul_zero, ab_neg_zero]

private theorem zSmul_add {A : Type} (G : AbGroup A) (m : Int) (x y : A) :
    zSmul G m (G.add x y) = G.add (zSmul G m x) (zSmul G m y) := by
  cases m with
  | ofNat n => exact natSmul_add G n x y
  | negSucc n => simp only [zSmul, natSmul_add, ab_neg_add]

private theorem zSmul_neg {A : Type} (G : AbGroup A) (m : Int) (x : A) :
    zSmul G m (G.neg x) = G.neg (zSmul G m x) := by
  cases m with
  | ofNat n => exact natSmul_neg G n x
  | negSucc n => simp only [zSmul, natSmul_neg, ab_neg_neg]

private theorem listSum_zero {A : Type} (G : AbGroup A) (l : List A)
    (h : ∀ x ∈ l, x = G.zero) : listSum G l = G.zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSum]
    rw [h a List.mem_cons_self, G.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem listSum_map_add {α A : Type} (G : AbGroup A) (l : List α) (f g : α → A) :
    listSum G (l.map (fun x => G.add (f x) (g x))) =
      G.add (listSum G (l.map f)) (listSum G (l.map g)) := by
  induction l with
  | nil => simp only [List.map_nil, listSum, G.zero_add]
  | cons a t ih =>
    simp only [List.map_cons, listSum, ih]
    exact ab_add4 G (f a) (g a) (listSum G (t.map f)) (listSum G (t.map g))

private theorem listSum_map_neg {α A : Type} (G : AbGroup A) (l : List α) (f : α → A) :
    listSum G (l.map (fun x => G.neg (f x))) = G.neg (listSum G (l.map f)) := by
  induction l with
  | nil => simp only [List.map_nil, listSum, ab_neg_zero]
  | cons a t ih =>
    simp only [List.map_cons, listSum, ih, ab_neg_add]

private theorem listSum_z_mul {α : Type} (l : List α) (c : Int) (f : α → Int) :
    listSum zAbGroup (l.map (fun x => c * f x)) = c * listSum zAbGroup (l.map f) := by
  induction l with
  | nil =>
    change (0 : Int) = c * 0
    exact (Int.mul_zero c).symm
  | cons a t ih =>
    change c * f a + listSum zAbGroup (t.map (fun x => c * f x)) =
      c * (f a + listSum zAbGroup (t.map f))
    rw [ih, Int.mul_add]

private theorem boundaryFn_zero {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (y : P.Face) : boundaryFn P G (fun _ => G.zero) y = G.zero := by
  unfold boundaryFn
  apply listSum_zero
  intro a ha
  rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
  exact zSmul_zero G (P.inc x y)

private theorem boundaryFn_add {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (c₁ c₂ : P.Face → A) (y : P.Face) :
    boundaryFn P G (fun x => G.add (c₁ x) (c₂ x)) y =
      G.add (boundaryFn P G c₁ y) (boundaryFn P G c₂ y) := by
  unfold boundaryFn
  have hmap : P.faces.map (fun x => zSmul G (P.inc x y) (G.add (c₁ x) (c₂ x))) =
      P.faces.map (fun x => G.add (zSmul G (P.inc x y) (c₁ x)) (zSmul G (P.inc x y) (c₂ x))) := by
    congr 1; funext x; exact zSmul_add G (P.inc x y) (c₁ x) (c₂ x)
  rw [hmap]
  exact listSum_map_add G P.faces _ _

private theorem boundaryFn_neg {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (c : P.Face → A) (y : P.Face) :
    boundaryFn P G (fun x => G.neg (c x)) y = G.neg (boundaryFn P G c y) := by
  unfold boundaryFn
  have hmap : P.faces.map (fun x => zSmul G (P.inc x y) (G.neg (c x))) =
      P.faces.map (fun x => G.neg (zSmul G (P.inc x y) (c x))) := by
    congr 1; funext x; exact zSmul_neg G (P.inc x y) (c x)
  rw [hmap]
  exact listSum_map_neg G P.faces _

private theorem coboundaryFn_zero {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (x : P.Face) : coboundaryFn P G (fun _ => G.zero) x = G.zero := by
  unfold coboundaryFn
  apply listSum_zero
  intro a ha
  rcases List.mem_map.mp ha with ⟨y, _, rfl⟩
  exact zSmul_zero G (P.inc x y)

private theorem coboundaryFn_add {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (c₁ c₂ : P.Face → A) (x : P.Face) :
    coboundaryFn P G (fun y => G.add (c₁ y) (c₂ y)) x =
      G.add (coboundaryFn P G c₁ x) (coboundaryFn P G c₂ x) := by
  unfold coboundaryFn
  have hmap : P.faces.map (fun y => zSmul G (P.inc x y) (G.add (c₁ y) (c₂ y))) =
      P.faces.map (fun y => G.add (zSmul G (P.inc x y) (c₁ y)) (zSmul G (P.inc x y) (c₂ y))) := by
    congr 1; funext y; exact zSmul_add G (P.inc x y) (c₁ y) (c₂ y)
  rw [hmap]
  exact listSum_map_add G P.faces _ _

private theorem coboundaryFn_neg {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (c : P.Face → A) (x : P.Face) :
    coboundaryFn P G (fun y => G.neg (c y)) x = G.neg (coboundaryFn P G c x) := by
  unfold coboundaryFn
  have hmap : P.faces.map (fun y => zSmul G (P.inc x y) (G.neg (c y))) =
      P.faces.map (fun y => G.neg (zSmul G (P.inc x y) (c y))) := by
    congr 1; funext y; exact zSmul_neg G (P.inc x y) (c y)
  rw [hmap]
  exact listSum_map_neg G P.faces _

private def abGroupIso_trans {A B C : Type} {G : AbGroup A} {H : AbGroup B} {K : AbGroup C}
    (e₁ : AbGroupIso G H) (e₂ : AbGroupIso H K) : AbGroupIso G K where
  toHom :=
    { toFun := fun x => e₂.toHom.toFun (e₁.toHom.toFun x)
      map_add := fun x y => by rw [e₁.toHom.map_add, e₂.toHom.map_add] }
  invHom :=
    { toFun := fun z => e₁.invHom.toFun (e₂.invHom.toFun z)
      map_add := fun z w => by rw [e₂.invHom.map_add, e₁.invHom.map_add] }
  left_inv := fun x => by dsimp only; rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun z => by dsimp only; rw [e₁.right_inv, e₂.right_inv]

private def abGroupIso_symm {A B : Type} {G : AbGroup A} {H : AbGroup B}
    (e : AbGroupIso G H) : AbGroupIso H G where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

end AbGroupHelpers

section QuotientGroups

private def zeroCycle {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A) (k : Int) :
    { c : P.Face → A // IsCycle P G k c } :=
  ⟨fun _ => G.zero, ⟨fun _ _ => rfl, fun y => boundaryFn_zero P G y⟩⟩

private def addCycle {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A) (k : Int)
    (a b : { c : P.Face → A // IsCycle P G k c }) : { c : P.Face → A // IsCycle P G k c } :=
  ⟨fun x => G.add (a.1 x) (b.1 x),
   ⟨fun x hx => by dsimp only; rw [a.2.1 x hx, b.2.1 x hx, G.zero_add],
    fun y => by rw [boundaryFn_add, a.2.2 y, b.2.2 y, G.zero_add]⟩⟩

private def negCycle {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A) (k : Int)
    (a : { c : P.Face → A // IsCycle P G k c }) : { c : P.Face → A // IsCycle P G k c } :=
  ⟨fun x => G.neg (a.1 x),
   ⟨fun x hx => by dsimp only; rw [a.2.1 x hx, ab_neg_zero],
    fun y => by rw [boundaryFn_neg, a.2.2 y, ab_neg_zero]⟩⟩

private theorem homologyRel_of_eq {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) {a b : { c : P.Face → A // IsCycle P G k c }} (h : ∀ x, a.1 x = b.1 x) :
    HomologyRel P G k a b := by
  refine ⟨fun x _ => by dsimp only; rw [h x, ab_sub_self], fun _ => G.zero, fun _ _ => rfl, fun y => ?_⟩
  dsimp only
  rw [boundaryFn_zero, h y, ab_sub_self]

private theorem homologyRel_add_left {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (a₁ a₂ b : { c : P.Face → A // IsCycle P G k c })
    (h : HomologyRel P G k a₁ a₂) :
    HomologyRel P G k (addCycle P G k a₁ b) (addCycle P G k a₂ b) := by
  rcases h with ⟨_, w, hw_ch, hw_eq⟩
  refine ⟨fun x hx => ?_, w, hw_ch, fun y => ?_⟩
  · simp only [addCycle]
    rw [a₁.2.1 x hx, a₂.2.1 x hx, b.2.1 x hx, G.zero_add, ab_neg_zero, G.zero_add]
  · rw [hw_eq y]
    simp only [addCycle]
    rw [ab_neg_add, ab_add4, ab_add_right_neg, ab_add_zero]

private theorem homologyRel_add_right {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (a b₁ b₂ : { c : P.Face → A // IsCycle P G k c })
    (h : HomologyRel P G k b₁ b₂) :
    HomologyRel P G k (addCycle P G k a b₁) (addCycle P G k a b₂) := by
  rcases h with ⟨_, w, hw_ch, hw_eq⟩
  refine ⟨fun x hx => ?_, w, hw_ch, fun y => ?_⟩
  · simp only [addCycle]
    rw [a.2.1 x hx, b₁.2.1 x hx, b₂.2.1 x hx, G.zero_add, ab_neg_zero, G.zero_add]
  · rw [hw_eq y]
    simp only [addCycle]
    rw [ab_neg_add, ab_add4, ab_add_right_neg, G.zero_add]

private theorem homologyRel_neg {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (a₁ a₂ : { c : P.Face → A // IsCycle P G k c })
    (h : HomologyRel P G k a₁ a₂) :
    HomologyRel P G k (negCycle P G k a₁) (negCycle P G k a₂) := by
  rcases h with ⟨_, w, hw_ch, hw_eq⟩
  refine ⟨fun x hx => ?_, fun x => G.neg (w x), fun x hx => by dsimp only; rw [hw_ch x hx, ab_neg_zero], fun y => ?_⟩
  · simp only [negCycle]
    rw [a₁.2.1 x hx, a₂.2.1 x hx, ab_neg_zero, ab_neg_zero, G.zero_add]
  · simp only [negCycle]
    rw [boundaryFn_neg, hw_eq y, ab_neg_add]

private def homologyAbGroup {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) : AbGroup (Homology P G k) where
  zero := Quot.mk _ (zeroCycle P G k)
  add := fun x y =>
    Quot.lift
      (fun a => Quot.lift (fun b => Quot.mk _ (addCycle P G k a b))
        (fun b₁ b₂ h => Quot.sound (homologyRel_add_right P G k a b₁ b₂ h)) y)
      (fun a₁ a₂ h => by
        revert y
        exact Quot.ind (fun b => Quot.sound (homologyRel_add_left P G k a₁ a₂ b h))) x
  neg := Quot.lift (fun a => Quot.mk _ (negCycle P G k a))
    (fun a₁ a₂ h => Quot.sound (homologyRel_neg P G k a₁ a₂ h))
  add_assoc := by
    intro x y z; revert x y z
    exact Quot.ind (fun a => Quot.ind (fun b => Quot.ind (fun c =>
      Quot.sound (homologyRel_of_eq P G k (fun t => G.add_assoc (a.1 t) (b.1 t) (c.1 t))))))
  add_comm := by
    intro x y; revert x y
    exact Quot.ind (fun a => Quot.ind (fun b =>
      Quot.sound (homologyRel_of_eq P G k (fun t => G.add_comm (a.1 t) (b.1 t)))))
  zero_add := by
    intro x; revert x
    exact Quot.ind (fun a =>
      Quot.sound (homologyRel_of_eq P G k (fun t => G.zero_add (a.1 t))))
  add_left_neg := by
    intro x; revert x
    exact Quot.ind (fun a =>
      Quot.sound (homologyRel_of_eq P G k (a := addCycle P G k (negCycle P G k a) a) (b := zeroCycle P G k)
        (fun t => G.add_left_neg (a.1 t))))

private theorem homologyAbGroup_canonical {n : Nat} {A : Type} (P : PolytopalComplex n)
    (G : AbGroup A) (k : Int) :
    IsCanonicalHomologyGroup P G k (homologyAbGroup P G k) := by
  constructor
  · intro z hz
    exact Quot.sound (homologyRel_of_eq P G k (a := zeroCycle P G k) (b := z) (fun t => (hz t).symm))
  · intro a b s hs
    exact Quot.sound (homologyRel_of_eq P G k (a := addCycle P G k a b) (b := s) (fun t => (hs t).symm))

private def zeroCocycle {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A) (k : Int) :
    { c : P.Face → A // IsCocycle P G k c } :=
  ⟨fun _ => G.zero, ⟨fun _ _ => rfl, fun x => coboundaryFn_zero P G x⟩⟩

private def addCocycle {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A) (k : Int)
    (a b : { c : P.Face → A // IsCocycle P G k c }) : { c : P.Face → A // IsCocycle P G k c } :=
  ⟨fun x => G.add (a.1 x) (b.1 x),
   ⟨fun x hx => by dsimp only; rw [a.2.1 x hx, b.2.1 x hx, G.zero_add],
    fun x => by rw [coboundaryFn_add, a.2.2 x, b.2.2 x, G.zero_add]⟩⟩

private def negCocycle {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A) (k : Int)
    (a : { c : P.Face → A // IsCocycle P G k c }) : { c : P.Face → A // IsCocycle P G k c } :=
  ⟨fun x => G.neg (a.1 x),
   ⟨fun x hx => by dsimp only; rw [a.2.1 x hx, ab_neg_zero],
    fun x => by rw [coboundaryFn_neg, a.2.2 x, ab_neg_zero]⟩⟩

private theorem cohomologyRel_of_eq {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) {a b : { c : P.Face → A // IsCocycle P G k c }} (h : ∀ x, a.1 x = b.1 x) :
    CohomologyRel P G k a b := by
  refine ⟨fun x _ => by dsimp only; rw [h x, ab_sub_self], fun _ => G.zero, fun _ _ => rfl, fun x => ?_⟩
  dsimp only
  rw [coboundaryFn_zero, h x, ab_sub_self]

private theorem cohomologyRel_add_left {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (a₁ a₂ b : { c : P.Face → A // IsCocycle P G k c })
    (h : CohomologyRel P G k a₁ a₂) :
    CohomologyRel P G k (addCocycle P G k a₁ b) (addCocycle P G k a₂ b) := by
  rcases h with ⟨_, w, hw_ch, hw_eq⟩
  refine ⟨fun x hx => ?_, w, hw_ch, fun x => ?_⟩
  · simp only [addCocycle]
    rw [a₁.2.1 x hx, a₂.2.1 x hx, b.2.1 x hx, G.zero_add, ab_neg_zero, G.zero_add]
  · rw [hw_eq x]
    simp only [addCocycle]
    rw [ab_neg_add, ab_add4, ab_add_right_neg, ab_add_zero]

private theorem cohomologyRel_add_right {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (a b₁ b₂ : { c : P.Face → A // IsCocycle P G k c })
    (h : CohomologyRel P G k b₁ b₂) :
    CohomologyRel P G k (addCocycle P G k a b₁) (addCocycle P G k a b₂) := by
  rcases h with ⟨_, w, hw_ch, hw_eq⟩
  refine ⟨fun x hx => ?_, w, hw_ch, fun x => ?_⟩
  · simp only [addCocycle]
    rw [a.2.1 x hx, b₁.2.1 x hx, b₂.2.1 x hx, G.zero_add, ab_neg_zero, G.zero_add]
  · rw [hw_eq x]
    simp only [addCocycle]
    rw [ab_neg_add, ab_add4, ab_add_right_neg, G.zero_add]

private theorem cohomologyRel_neg {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (a₁ a₂ : { c : P.Face → A // IsCocycle P G k c })
    (h : CohomologyRel P G k a₁ a₂) :
    CohomologyRel P G k (negCocycle P G k a₁) (negCocycle P G k a₂) := by
  rcases h with ⟨_, w, hw_ch, hw_eq⟩
  refine ⟨fun x hx => ?_, fun x => G.neg (w x), fun x hx => by dsimp only; rw [hw_ch x hx, ab_neg_zero], fun x => ?_⟩
  · simp only [negCocycle]
    rw [a₁.2.1 x hx, a₂.2.1 x hx, ab_neg_zero, ab_neg_zero, G.zero_add]
  · simp only [negCocycle]
    rw [coboundaryFn_neg, hw_eq x, ab_neg_add]

private def cohomologyAbGroup {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) : AbGroup (Cohomology P G k) where
  zero := Quot.mk _ (zeroCocycle P G k)
  add := fun x y =>
    Quot.lift
      (fun a => Quot.lift (fun b => Quot.mk _ (addCocycle P G k a b))
        (fun b₁ b₂ h => Quot.sound (cohomologyRel_add_right P G k a b₁ b₂ h)) y)
      (fun a₁ a₂ h => by
        revert y
        exact Quot.ind (fun b => Quot.sound (cohomologyRel_add_left P G k a₁ a₂ b h))) x
  neg := Quot.lift (fun a => Quot.mk _ (negCocycle P G k a))
    (fun a₁ a₂ h => Quot.sound (cohomologyRel_neg P G k a₁ a₂ h))
  add_assoc := by
    intro x y z; revert x y z
    exact Quot.ind (fun a => Quot.ind (fun b => Quot.ind (fun c =>
      Quot.sound (cohomologyRel_of_eq P G k (fun t => G.add_assoc (a.1 t) (b.1 t) (c.1 t))))))
  add_comm := by
    intro x y; revert x y
    exact Quot.ind (fun a => Quot.ind (fun b =>
      Quot.sound (cohomologyRel_of_eq P G k (fun t => G.add_comm (a.1 t) (b.1 t)))))
  zero_add := by
    intro x; revert x
    exact Quot.ind (fun a =>
      Quot.sound (cohomologyRel_of_eq P G k (fun t => G.zero_add (a.1 t))))
  add_left_neg := by
    intro x; revert x
    exact Quot.ind (fun a =>
      Quot.sound (cohomologyRel_of_eq P G k (a := addCocycle P G k (negCocycle P G k a) a) (b := zeroCocycle P G k)
        (fun t => G.add_left_neg (a.1 t))))

private theorem cohomologyAbGroup_canonical {n : Nat} {A : Type} (P : PolytopalComplex n)
    (G : AbGroup A) (k : Int) :
    IsCanonicalCohomologyGroup P G k (cohomologyAbGroup P G k) := by
  constructor
  · intro z hz
    exact Quot.sound (cohomologyRel_of_eq P G k (a := zeroCocycle P G k) (b := z) (fun t => (hz t).symm))
  · intro a b s hs
    exact Quot.sound (cohomologyRel_of_eq P G k (a := addCocycle P G k a b) (b := s) (fun t => (hs t).symm))

end QuotientGroups

section PoincareDuality

private theorem isChain_dual_iff {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) (c : P.Face → A) :
    IsChain (dualComplex P) G ((n : Int) - k) c ↔ IsChain P G k c := by
  constructor
  · intro h x hx
    have hle := P.dim_le x
    exact h x (by change ((n - P.dim x : Nat) : Int) ≠ (n : Int) - k; omega)
  · intro h x hx
    have hle := P.dim_le x
    exact h x (by
      change ((n - P.dim x : Nat) : Int) ≠ (n : Int) - k at hx
      omega)

private theorem isCycle_iff_dual_isCocycle {n : Nat} {A : Type} (P : PolytopalComplex n)
    (G : AbGroup A) (k : Int) (c : P.Face → A) :
    IsCycle P G k c ↔ IsCocycle (dualComplex P) G ((n : Int) - k) c := by
  constructor
  · intro ⟨hch, hbd⟩
    exact ⟨(isChain_dual_iff P G k c).mpr hch, hbd⟩
  · intro ⟨hch, hcb⟩
    exact ⟨(isChain_dual_iff P G k c).mp hch, hcb⟩

private theorem isBoundary_iff_dual_isCoboundary {n : Nat} {A : Type} (P : PolytopalComplex n)
    (G : AbGroup A) (k : Int) (c : P.Face → A) :
    IsBoundary P G k c ↔ IsCoboundary (dualComplex P) G ((n : Int) - k) c := by
  have hdeg : (n : Int) - k - 1 = (n : Int) - (k + 1) := by omega
  constructor
  · rintro ⟨hch, b, hb_ch, hb_eq⟩
    refine ⟨(isChain_dual_iff P G k c).mpr hch, b, ?_, hb_eq⟩
    rw [hdeg]
    exact (isChain_dual_iff P G (k + 1) b).mpr hb_ch
  · rintro ⟨hch, b, hb_ch, hb_eq⟩
    refine ⟨(isChain_dual_iff P G k c).mp hch, b, ?_, hb_eq⟩
    rw [hdeg] at hb_ch
    exact (isChain_dual_iff P G (k + 1) b).mp hb_ch

private def poincareHomToCohom {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) :
    AbGroupIso (homologyAbGroup P G k) (cohomologyAbGroup (dualComplex P) G ((n : Int) - k)) where
  toHom :=
    { toFun := Quot.lift
        (fun a => Quot.mk _ ⟨a.1, (isCycle_iff_dual_isCocycle P G k a.1).mp a.2⟩)
        (fun a₁ a₂ h => Quot.sound ((isBoundary_iff_dual_isCoboundary P G k _).mp h))
      map_add := by
        intro x y; revert x y
        exact Quot.ind (fun _ => Quot.ind (fun _ => rfl)) }
  invHom :=
    { toFun := Quot.lift
        (fun a => Quot.mk _ ⟨a.1, (isCycle_iff_dual_isCocycle P G k a.1).mpr a.2⟩)
        (fun a₁ a₂ h => Quot.sound ((isBoundary_iff_dual_isCoboundary P G k _).mpr h))
      map_add := by
        intro x y; revert x y
        exact Quot.ind (fun _ => Quot.ind (fun _ => rfl)) }
  left_inv := by intro x; revert x; exact Quot.ind (fun _ => rfl)
  right_inv := by intro y; revert y; exact Quot.ind (fun _ => rfl)

private theorem isCocycle_iff_dual_isCycle {n : Nat} {A : Type} (P : PolytopalComplex n)
    (G : AbGroup A) (k : Int) (c : P.Face → A) :
    IsCocycle P G k c ↔ IsCycle (dualComplex P) G ((n : Int) - k) c := by
  constructor
  · intro ⟨hch, hcb⟩
    exact ⟨(isChain_dual_iff P G k c).mpr hch, hcb⟩
  · intro ⟨hch, hbd⟩
    exact ⟨(isChain_dual_iff P G k c).mp hch, hbd⟩

private theorem isCoboundary_iff_dual_isBoundary {n : Nat} {A : Type} (P : PolytopalComplex n)
    (G : AbGroup A) (k : Int) (c : P.Face → A) :
    IsCoboundary P G k c ↔ IsBoundary (dualComplex P) G ((n : Int) - k) c := by
  have hdeg : (n : Int) - k + 1 = (n : Int) - (k - 1) := by omega
  constructor
  · rintro ⟨hch, b, hb_ch, hb_eq⟩
    refine ⟨(isChain_dual_iff P G k c).mpr hch, b, ?_, hb_eq⟩
    rw [hdeg]
    exact (isChain_dual_iff P G (k - 1) b).mpr hb_ch
  · rintro ⟨hch, b, hb_ch, hb_eq⟩
    refine ⟨(isChain_dual_iff P G k c).mp hch, b, ?_, hb_eq⟩
    rw [hdeg] at hb_ch
    exact (isChain_dual_iff P G (k - 1) b).mp hb_ch

private def poincareCohomToHom {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)
    (k : Int) :
    AbGroupIso (cohomologyAbGroup P G k) (homologyAbGroup (dualComplex P) G ((n : Int) - k)) where
  toHom :=
    { toFun := Quot.lift
        (fun a => Quot.mk _ ⟨a.1, (isCocycle_iff_dual_isCycle P G k a.1).mp a.2⟩)
        (fun a₁ a₂ h => Quot.sound ((isCoboundary_iff_dual_isBoundary P G k _).mp h))
      map_add := by
        intro x y; revert x y
        exact Quot.ind (fun _ => Quot.ind (fun _ => rfl)) }
  invHom :=
    { toFun := Quot.lift
        (fun a => Quot.mk _ ⟨a.1, (isCocycle_iff_dual_isCycle P G k a.1).mpr a.2⟩)
        (fun a₁ a₂ h => Quot.sound ((isCoboundary_iff_dual_isBoundary P G k _).mpr h))
      map_add := by
        intro x y; revert x y
        exact Quot.ind (fun _ => Quot.ind (fun _ => rfl)) }
  left_inv := by intro x; revert x; exact Quot.ind (fun _ => rfl)
  right_inv := by intro y; revert y; exact Quot.ind (fun _ => rfl)

end PoincareDuality

section BarycentricAndEuler

private theorem isStrictChain_concat {n : Nat} (P : PolytopalComplex n) :
    ∀ (l : List P.Face) (a b : P.Face),
      IsStrictChain P (l ++ [a, b]) ↔ IsStrictChain P (l ++ [a]) ∧ P.le a b ∧ a ≠ b
  | [], a, b => by simp only [List.nil_append, IsStrictChain, true_and, and_true]
  | [x], a, b => by
    simp only [List.cons_append, List.nil_append, IsStrictChain, and_true, and_assoc]
  | x :: y :: rest, a, b => by
    have ih := isStrictChain_concat P (y :: rest) a b
    simp only [List.cons_append, IsStrictChain] at ih ⊢
    rw [ih, and_assoc, and_assoc]

private theorem isStrictChain_reverse_mp {n : Nat} (P : PolytopalComplex n) :
    ∀ (l : List P.Face), IsStrictChain P l → IsStrictChain (dualComplex P) l.reverse
  | [], h => False.elim h
  | [x], _ => trivial
  | x :: y :: rest, ⟨hle, hne, htail⟩ => by
    have ih := isStrictChain_reverse_mp P (y :: rest) htail
    have hrev : (x :: y :: rest).reverse = rest.reverse ++ [y, x] := by
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hrev2 : (y :: rest).reverse = rest.reverse ++ [y] := by
      simp only [List.reverse_cons]
    rw [hrev]
    rw [hrev2] at ih
    exact (isStrictChain_concat (dualComplex P) rest.reverse y x).mpr ⟨ih, hle, hne.symm⟩

private theorem isStrictChain_dual_dual {n : Nat} (P : PolytopalComplex n) :
    ∀ (l : List P.Face), IsStrictChain (dualComplex (dualComplex P)) l → IsStrictChain P l
  | [], h => False.elim h
  | [_], _ => trivial
  | _ :: y :: rest, ⟨hle, hne, ht⟩ => ⟨hle, hne, isStrictChain_dual_dual P (y :: rest) ht⟩

private theorem isStrictChain_reverse_iff {n : Nat} (P : PolytopalComplex n) (l : List P.Face) :
    IsStrictChain P l ↔ IsStrictChain (dualComplex P) l.reverse := by
  constructor
  · exact isStrictChain_reverse_mp P l
  · intro h
    have h2 := isStrictChain_dual_dual P l.reverse.reverse
      (isStrictChain_reverse_mp (dualComplex P) l.reverse h)
    rw [List.reverse_reverse] at h2
    exact h2

private theorem dualCell_iff_closedFace {n : Nat} (P : PolytopalComplex n)
    (σ : P.Face) (l : List P.Face) :
    IsDualCellChain P σ l ↔ IsClosedFaceChain (dualComplex P) σ l.reverse := by
  change IsStrictChain P l ∧ l.head? = some σ ↔
    IsStrictChain (dualComplex P) l.reverse ∧ l.reverse.getLast? = some σ
  rw [isStrictChain_reverse_iff P l, List.getLast?_reverse]

private theorem faceCount_dual {n : Nat} (P : PolytopalComplex n) (k : Nat) (hk : k ≤ n) :
    faceCount (dualComplex P) k = faceCount P (n - k) := by
  unfold faceCount
  suffices h : (dualComplex P).faces.filter (fun x => decide ((dualComplex P).dim x = k)) =
      P.faces.filter (fun x => decide (P.dim x = n - k)) by
    exact congrArg List.length h
  have aux : ∀ l : List P.Face, (∀ x ∈ l, P.dim x ≤ n) →
      l.filter (fun x => decide (n - P.dim x = k)) =
      l.filter (fun x => decide (P.dim x = n - k)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha := hl a List.mem_cons_self
      have heq : decide (n - P.dim a = k) = decide (P.dim a = n - k) := by
        by_cases h1 : n - P.dim a = k
        · have h2 : P.dim a = n - k := by omega
          rw [decide_eq_true h1, decide_eq_true h2]
        · have h2 : P.dim a ≠ n - k := by omega
          rw [decide_eq_false h1, decide_eq_false h2]
      simp only [List.filter_cons, heq]
      rw [ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
  exact aux P.faces (fun x _ => P.dim_le x)

private theorem eulerChar_dual {n : Nat} (P : PolytopalComplex n) :
    eulerChar (dualComplex P) = (if n % 2 = 0 then 1 else -1) * eulerChar P := by
  unfold eulerChar
  let s : Int := if n % 2 = 0 then 1 else -1
  have hmap : P.faces.map (fun x => if (n - P.dim x) % 2 = 0 then (1 : Int) else -1) =
      P.faces.map (fun x => s * (if P.dim x % 2 = 0 then (1 : Int) else -1)) := by
    have aux : ∀ l : List P.Face, (∀ x ∈ l, P.dim x ≤ n) →
        l.map (fun x => if (n - P.dim x) % 2 = 0 then (1 : Int) else -1) =
        l.map (fun x => s * (if P.dim x % 2 = 0 then (1 : Int) else -1)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a t ih =>
        have ha := hl a List.mem_cons_self
        have hpt : (if (n - P.dim a) % 2 = 0 then (1 : Int) else -1) =
            s * (if P.dim a % 2 = 0 then (1 : Int) else -1) := by
          dsimp only [s]
          by_cases hn : n % 2 = 0 <;> by_cases hd : P.dim a % 2 = 0
          · have hsub : (n - P.dim a) % 2 = 0 := by omega
            simp only [hn, hd, hsub, ↓reduceIte]; decide
          · have hsub : (n - P.dim a) % 2 ≠ 0 := by omega
            simp only [hn, hd, hsub, ↓reduceIte]; decide
          · have hsub : (n - P.dim a) % 2 ≠ 0 := by omega
            simp only [hn, hd, hsub, ↓reduceIte]; decide
          · have hsub : (n - P.dim a) % 2 = 0 := by omega
            simp only [hn, hd, hsub, ↓reduceIte]; decide
        simp only [List.map_cons, hpt, ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
    exact aux P.faces (fun x _ => P.dim_le x)
  change listSum zAbGroup (P.faces.map (fun x => if (n - P.dim x) % 2 = 0 then 1 else -1)) =
    s * listSum zAbGroup (P.faces.map (fun x => if P.dim x % 2 = 0 then 1 else -1))
  rw [hmap]
  exact listSum_z_mul P.faces s _

end BarycentricAndEuler

section CubeWitness

/-!
### Boundary of the 3-Cube `Q₃` (`Fin 26`)

Faces are triples `(c₁, c₂, c₃) ∈ {0, 1, 2}³ \ {(2, 2, 2)}` where `2` denotes the
interval `I = [0, 1]`:
- `0..7`: 8 vertices `(a, b, c) ∈ {0, 1}³`
- `8..11`: 4 `x`-edges `(I, b, c)`
- `12..15`: 4 `y`-edges `(a, I, c)`
- `16..19`: 4 `z`-edges `(a, b, I)`
- `20..21`: 2 `yz`-faces `(a, I, I)`
- `22..23`: 2 `xz`-faces `(I, b, I)`
- `24..25`: 2 `xy`-faces `(I, I, c)`
-/

private def cubeTriple (i : Fin 26) : Fin 3 × Fin 3 × Fin 3 :=
  match i.val with
  | 0  => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1  => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2  => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 3  => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 4  => (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 5  => (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩)
  | 6  => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 7  => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 8  => (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 9  => (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩)
  | 10 => (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 11 => (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 12 => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 13 => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 14 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 15 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 16 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩)
  | 17 => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩)
  | 18 => (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩)
  | 19 => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩)
  | 20 => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩)
  | 21 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩)
  | 22 => (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩)
  | 23 => (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩)
  | 24 => (⟨2, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | _  => (⟨2, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩)

private def cubeDim (i : Fin 26) : Nat :=
  let t := cubeTriple i
  (if t.1.val = 2 then 1 else 0) +
  (if t.2.1.val = 2 then 1 else 0) +
  (if t.2.2.val = 2 then 1 else 0)

private def coordLe (a b : Fin 3) : Bool :=
  decide (a = b) || decide (b.val = 2)

private def cubeLeBool (i j : Fin 26) : Bool :=
  let a := cubeTriple i
  let b := cubeTriple j
  coordLe a.1 b.1 && coordLe a.2.1 b.2.1 && coordLe a.2.2 b.2.2

private def cubeInc (x y : Fin 26) : Int :=
  let a := cubeTriple x
  let b := cubeTriple y
  if a.1.val = 2 && b.1.val ≠ 2 && a.2.1 = b.2.1 && a.2.2 = b.2.2 then
    if b.1.val = 1 then 1 else -1
  else if a.2.1.val = 2 && b.2.1.val ≠ 2 && a.1 = b.1 && a.2.2 = b.2.2 then
    let s : Int := if a.1.val = 2 then -1 else 1
    if b.2.1.val = 1 then s else -s
  else if a.2.2.val = 2 && b.2.2.val ≠ 2 && a.1 = b.1 && a.2.1 = b.2.1 then
    let s : Int := if (a.1.val = 2) != (a.2.1.val = 2) then -1 else 1
    if b.2.2.val = 1 then s else -s
  else 0

private theorem cube_le_refl : ∀ x : Fin 26, cubeLeBool x x = true := by decide

private theorem cube_le_antisymm :
    ∀ x y : Fin 26, cubeLeBool x y = true → cubeLeBool y x = true → x = y := by decide

private theorem cube_le_trans (x y z : Fin 26)
    (hxy : cubeLeBool x y = true) (hyz : cubeLeBool y z = true) :
    cubeLeBool x z = true := by
  have hc : ∀ a b c : Fin 3, coordLe a b = true → coordLe b c = true → coordLe a c = true := by
    decide
  unfold cubeLeBool at hxy hyz ⊢
  simp only [Bool.and_eq_true] at hxy hyz ⊢
  exact ⟨⟨hc _ _ _ hxy.1.1 hyz.1.1, hc _ _ _ hxy.1.2 hyz.1.2⟩, hc _ _ _ hxy.2 hyz.2⟩

private theorem cube_le_dim :
    ∀ x y : Fin 26, cubeLeBool x y = true → cubeDim x ≤ cubeDim y := by decide

private theorem cube_dim_le : ∀ x : Fin 26, cubeDim x ≤ 2 := by decide

private theorem cube_inc_support :
    ∀ x y : Fin 26, cubeInc x y ≠ 0 → cubeDim x = cubeDim y + 1 ∧ cubeLeBool y x = true := by
  decide

private theorem cube_inc_unit :
    ∀ x y : Fin 26, cubeDim x = cubeDim y + 1 → cubeLeBool y x = true →
      cubeInc x y = 1 ∨ cubeInc x y = -1 := by decide

private theorem cube_inc_sq_zero :
    ∀ x y : Fin 26,
      listSum zAbGroup ((List.finRange 26).map (fun z => cubeInc x z * cubeInc z y)) = 0 := by
  decide

private def cubeMid1 (x y : Fin 26) : Fin 26 :=
  match (List.finRange 26).filter (fun z => decide (cubeDim z = cubeDim y + 1) && cubeLeBool y z && cubeLeBool z x) with
  | z₁ :: _ => z₁
  | [] => y

private def cubeMid2 (x y : Fin 26) : Fin 26 :=
  match (List.finRange 26).filter (fun z => decide (cubeDim z = cubeDim y + 1) && cubeLeBool y z && cubeLeBool z x) with
  | _ :: z₂ :: _ => z₂
  | _ => y

private theorem cube_diamond_check :
    ∀ x y : Fin 26, cubeDim x = cubeDim y + 2 → cubeLeBool y x = true →
      cubeMid1 x y ≠ cubeMid2 x y ∧
      ∀ z : Fin 26,
        (cubeDim z = cubeDim y + 1 ∧ cubeLeBool y z = true ∧ cubeLeBool z x = true) ↔
        (z = cubeMid1 x y ∨ z = cubeMid2 x y) := by decide

private def cubeComplex : PolytopalComplex 2 where
  Face := Fin 26
  faces := List.finRange 26
  faces_nodup := List.nodup_finRange 26
  faces_complete := List.mem_finRange
  dim := cubeDim
  dim_le := cube_dim_le
  le := fun x y => cubeLeBool x y = true
  le_refl := cube_le_refl
  le_antisymm := cube_le_antisymm
  le_trans := cube_le_trans
  le_dim := cube_le_dim
  inc := cubeInc
  inc_support := cube_inc_support
  inc_unit := cube_inc_unit
  inc_sq_zero := cube_inc_sq_zero
  diamond := fun x y hdim hle =>
    ⟨cubeMid1 x y, cubeMid2 x y, cube_diamond_check x y hdim hle⟩

private theorem cube_faceCount_0 : faceCount cubeComplex 0 = 8 := by decide
private theorem cube_faceCount_1 : faceCount cubeComplex 1 = 12 := by decide
private theorem cube_faceCount_2 : faceCount cubeComplex 2 = 6 := by decide
private theorem cube_eulerChar : eulerChar cubeComplex = 2 := by decide

private theorem zSmul_zAbGroup (m x : Int) : zSmul zAbGroup m x = m * x := by
  have hnat : ∀ n : Nat, natSmul zAbGroup n x = (n : Int) * x := by
    intro n
    induction n with
    | zero =>
      change (0 : Int) = (0 : Nat) * x
      rw [Int.natCast_zero, Int.zero_mul]
    | succ k ih =>
      change x + natSmul zAbGroup k x = ((k + 1 : Nat) : Int) * x
      rw [ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
    change -(natSmul zAbGroup (n + 1) x) = Int.negSucc n * x
    rw [hnat (n + 1)]
    have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [hneg, Int.neg_mul]

private theorem cube_boundary_eq (c : Fin 26 → Int) (y : Fin 26) :
    boundaryFn cubeComplex zAbGroup c y =
      listSum zAbGroup ((List.finRange 26).map (fun x => cubeInc x y * c x)) := by
  unfold boundaryFn cubeComplex
  congr 1; congr 1; funext x
  exact zSmul_zAbGroup (cubeInc x y) (c x)

/-! Explicit formulas for `∂₁` on 1-chains and `∂₂` on 2-chains of `cubeComplex`. -/

private theorem cube_finRange :
    List.finRange 26 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩] := by decide

private theorem listSum_z_cons (a : Int) (t : List Int) :
    listSum zAbGroup (a :: t) = a + listSum zAbGroup t := rfl

private theorem listSum_z_nil : listSum zAbGroup [] = 0 := rfl

private theorem cube_bd1_eval (b : Fin 26 → Int) :
    boundaryFn cubeComplex zAbGroup b ⟨0, by decide⟩ = -(b ⟨8, by decide⟩) - b ⟨12, by decide⟩ - b ⟨16, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup b ⟨1, by decide⟩ = -(b ⟨9, by decide⟩) - b ⟨13, by decide⟩ + b ⟨16, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup b ⟨2, by decide⟩ = -(b ⟨10, by decide⟩) + b ⟨12, by decide⟩ - b ⟨17, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup b ⟨3, by decide⟩ = -(b ⟨11, by decide⟩) + b ⟨13, by decide⟩ + b ⟨17, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup b ⟨4, by decide⟩ = b ⟨8, by decide⟩ - b ⟨14, by decide⟩ - b ⟨18, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup b ⟨5, by decide⟩ = b ⟨9, by decide⟩ - b ⟨15, by decide⟩ + b ⟨18, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup b ⟨6, by decide⟩ = b ⟨10, by decide⟩ + b ⟨14, by decide⟩ - b ⟨19, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup b ⟨7, by decide⟩ = b ⟨11, by decide⟩ + b ⟨15, by decide⟩ + b ⟨19, by decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ i : Fin 26, cubeInc i ⟨0, by decide⟩ = (match i.val with | 8 => -1 | 12 => -1 | 16 => -1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨1, by decide⟩ = (match i.val with | 9 => -1 | 13 => -1 | 16 => 1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨2, by decide⟩ = (match i.val with | 10 => -1 | 12 => 1 | 17 => -1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨3, by decide⟩ = (match i.val with | 11 => -1 | 13 => 1 | 17 => 1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨4, by decide⟩ = (match i.val with | 8 => 1 | 14 => -1 | 18 => -1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨5, by decide⟩ = (match i.val with | 9 => 1 | 15 => -1 | 18 => 1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨6, by decide⟩ = (match i.val with | 10 => 1 | 14 => 1 | 19 => -1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨7, by decide⟩ = (match i.val with | 11 => 1 | 15 => 1 | 19 => 1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega

private theorem cube_bd2_eval (f : Fin 26 → Int) :
    boundaryFn cubeComplex zAbGroup f ⟨8, by decide⟩ = f ⟨22, by decide⟩ + f ⟨24, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup f ⟨9, by decide⟩ = -(f ⟨22, by decide⟩) + f ⟨25, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup f ⟨10, by decide⟩ = f ⟨23, by decide⟩ - f ⟨24, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup f ⟨11, by decide⟩ = -(f ⟨23, by decide⟩) - f ⟨25, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup f ⟨12, by decide⟩ = f ⟨20, by decide⟩ - f ⟨24, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup f ⟨13, by decide⟩ = -(f ⟨20, by decide⟩) - f ⟨25, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup f ⟨14, by decide⟩ = f ⟨21, by decide⟩ + f ⟨24, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup f ⟨15, by decide⟩ = -(f ⟨21, by decide⟩) + f ⟨25, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup f ⟨16, by decide⟩ = -(f ⟨20, by decide⟩) - f ⟨22, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup f ⟨17, by decide⟩ = f ⟨20, by decide⟩ - f ⟨23, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup f ⟨18, by decide⟩ = -(f ⟨21, by decide⟩) + f ⟨22, by decide⟩ ∧
    boundaryFn cubeComplex zAbGroup f ⟨19, by decide⟩ = f ⟨21, by decide⟩ + f ⟨23, by decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ i : Fin 26, cubeInc i ⟨8, by decide⟩ = (match i.val with | 22 => 1 | 24 => 1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨9, by decide⟩ = (match i.val with | 22 => -1 | 25 => 1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨10, by decide⟩ = (match i.val with | 23 => 1 | 24 => -1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨11, by decide⟩ = (match i.val with | 23 => -1 | 25 => -1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨12, by decide⟩ = (match i.val with | 20 => 1 | 24 => -1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨13, by decide⟩ = (match i.val with | 20 => -1 | 25 => -1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨14, by decide⟩ = (match i.val with | 21 => 1 | 24 => 1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨15, by decide⟩ = (match i.val with | 21 => -1 | 25 => 1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨16, by decide⟩ = (match i.val with | 20 => -1 | 22 => -1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨17, by decide⟩ = (match i.val with | 20 => 1 | 23 => -1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨18, by decide⟩ = (match i.val with | 21 => -1 | 22 => 1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega
  · have h : ∀ i : Fin 26, cubeInc i ⟨19, by decide⟩ = (match i.val with | 21 => 1 | 23 => 1 | _ => 0) := by decide
    rw [cube_boundary_eq, cube_finRange]
    simp only [List.map, listSum_z_cons, listSum_z_nil, h]
    omega

private theorem cube_bd_on_dim2 (c : Fin 26 → Int) (y : Fin 26) (hy : cubeDim y = 2) :
    boundaryFn cubeComplex zAbGroup c y = 0 := by
  rw [cube_boundary_eq]
  apply listSum_zero
  intro a ha
  rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
  have h0 : cubeInc x y = 0 := by
    by_cases hne : cubeInc x y = 0
    · exact hne
    · exfalso
      have hs := cube_inc_support x y hne
      have hx := cube_dim_le x
      omega
  rw [h0, Int.zero_mul]; rfl

private theorem cube_bd_on_dim0_of_dim2 (f : Fin 26 → Int) (hf : IsChain cubeComplex zAbGroup 2 f)
    (y : Fin 26) (hy : cubeDim y = 0) :
    boundaryFn cubeComplex zAbGroup f y = 0 := by
  rw [cube_boundary_eq]
  apply listSum_zero
  intro a ha
  rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
  by_cases h0 : cubeInc x y = 0
  · rw [h0, Int.zero_mul]; rfl
  · have hs := cube_inc_support x y h0
    have hfx : f x = 0 := hf x (by change (cubeDim x : Int) ≠ 2; omega)
    rw [hfx, Int.mul_zero]; rfl

private theorem cube_bd_on_dim1_of_dim1 (b : Fin 26 → Int) (hb : IsChain cubeComplex zAbGroup 1 b)
    (y : Fin 26) (hy : cubeDim y = 1) :
    boundaryFn cubeComplex zAbGroup b y = 0 := by
  rw [cube_boundary_eq]
  apply listSum_zero
  intro a ha
  rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
  by_cases h0 : cubeInc x y = 0
  · rw [h0, Int.zero_mul]; rfl
  · have hs := cube_inc_support x y h0
    have hbx : b x = 0 := hb x (by change (cubeDim x : Int) ≠ 1; omega)
    rw [hbx, Int.mul_zero]; rfl

/-! ### `H_0(Q₃; ℤ) ≅ ℤ` -/

private def cubeAug (c : Fin 26 → Int) : Int :=
  c ⟨0, by decide⟩ + c ⟨1, by decide⟩ + c ⟨2, by decide⟩ + c ⟨3, by decide⟩ +
  c ⟨4, by decide⟩ + c ⟨5, by decide⟩ + c ⟨6, by decide⟩ + c ⟨7, by decide⟩

private def cubeVertex0 (m : Int) : { c : Fin 26 → Int // IsCycle cubeComplex zAbGroup 0 c } :=
  ⟨fun x => if x.val = 0 then m else 0,
   ⟨fun x hx => by
      have hne : x.val ≠ 0 := by
        intro h0
        have : x = ⟨0, by decide⟩ := Fin.ext h0
        subst this
        exact hx rfl
      change (if x.val = 0 then m else 0) = 0
      simp only [hne, ↓reduceIte],
    fun y => by
      have hbd := cube_boundary_eq (fun x : Fin 26 => if x.val = 0 then m else 0) y
      change boundaryFn cubeComplex zAbGroup (fun x : Fin 26 => if x.val = 0 then m else 0) y = zAbGroup.zero
      rw [hbd]
      apply listSum_zero
      intro a ha
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      by_cases hx0 : x.val = 0
      · have hinc : cubeInc x y = 0 := by
          have : x = ⟨0, by decide⟩ := Fin.ext hx0
          subst this
          by_cases h0 : cubeInc ⟨0, by decide⟩ y = 0
          · exact h0
          · exfalso; have hs := cube_inc_support ⟨0, by decide⟩ y h0
            have hd0 : cubeDim ⟨0, by decide⟩ = 0 := by decide
            omega
        rw [hinc, Int.zero_mul]; rfl
      · simp only [hx0, ↓reduceIte, Int.mul_zero]; rfl⟩⟩

private theorem cube_aug_boundary (b : Fin 26 → Int) :
    cubeAug (boundaryFn cubeComplex zAbGroup b) = 0 := by
  unfold cubeAug
  rcases cube_bd1_eval b with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  omega

private theorem cubeDim_lt8 : ∀ x : Fin 26, x.val < 8 → cubeDim x = 0 := by decide
private theorem cubeDim_8_20 : ∀ x : Fin 26, 8 ≤ x.val → x.val < 20 → cubeDim x = 1 := by decide
private theorem cubeDim_ge20 : ∀ x : Fin 26, 20 ≤ x.val → cubeDim x = 2 := by decide

private def cubeH0Iso : AbGroupIso (homologyAbGroup cubeComplex zAbGroup 0) zAbGroup where
  toHom :=
    { toFun := Quot.lift (fun a => cubeAug a.1) (fun a₁ a₂ h => by
        rcases h with ⟨_, b, _, hb_eq⟩
        have haug := cube_aug_boundary b
        unfold cubeAug at haug ⊢
        have e0 : boundaryFn cubeComplex zAbGroup b ⟨0, by decide⟩ = a₁.1 ⟨0, by decide⟩ + -(a₂.1 ⟨0, by decide⟩) := hb_eq ⟨0, by decide⟩
        have e1 : boundaryFn cubeComplex zAbGroup b ⟨1, by decide⟩ = a₁.1 ⟨1, by decide⟩ + -(a₂.1 ⟨1, by decide⟩) := hb_eq ⟨1, by decide⟩
        have e2 : boundaryFn cubeComplex zAbGroup b ⟨2, by decide⟩ = a₁.1 ⟨2, by decide⟩ + -(a₂.1 ⟨2, by decide⟩) := hb_eq ⟨2, by decide⟩
        have e3 : boundaryFn cubeComplex zAbGroup b ⟨3, by decide⟩ = a₁.1 ⟨3, by decide⟩ + -(a₂.1 ⟨3, by decide⟩) := hb_eq ⟨3, by decide⟩
        have e4 : boundaryFn cubeComplex zAbGroup b ⟨4, by decide⟩ = a₁.1 ⟨4, by decide⟩ + -(a₂.1 ⟨4, by decide⟩) := hb_eq ⟨4, by decide⟩
        have e5 : boundaryFn cubeComplex zAbGroup b ⟨5, by decide⟩ = a₁.1 ⟨5, by decide⟩ + -(a₂.1 ⟨5, by decide⟩) := hb_eq ⟨5, by decide⟩
        have e6 : boundaryFn cubeComplex zAbGroup b ⟨6, by decide⟩ = a₁.1 ⟨6, by decide⟩ + -(a₂.1 ⟨6, by decide⟩) := hb_eq ⟨6, by decide⟩
        have e7 : boundaryFn cubeComplex zAbGroup b ⟨7, by decide⟩ = a₁.1 ⟨7, by decide⟩ + -(a₂.1 ⟨7, by decide⟩) := hb_eq ⟨7, by decide⟩
        omega)
      map_add := by
        intro x y; revert x y
        exact Quot.ind (fun a => Quot.ind (fun b => by
          change cubeAug (fun t => a.1 t + b.1 t) = cubeAug a.1 + cubeAug b.1
          unfold cubeAug; dsimp only; omega)) }
  invHom :=
    { toFun := fun m => Quot.mk _ (cubeVertex0 m)
      map_add := fun m₁ m₂ => Quot.sound (homologyRel_of_eq cubeComplex zAbGroup 0
        (a := cubeVertex0 (m₁ + m₂)) (b := addCycle cubeComplex zAbGroup 0 (cubeVertex0 m₁) (cubeVertex0 m₂))
        (fun t => by
          change (if t.val = 0 then m₁ + m₂ else 0) = (if t.val = 0 then m₁ else 0) + (if t.val = 0 then m₂ else 0)
          by_cases ht : t.val = 0
          · simp only [ht, ↓reduceIte]
          · simp only [ht, ↓reduceIte]; rfl)) }
  left_inv := by
    intro x; revert x
    refine Quot.ind (fun a => ?_)
    apply Quot.sound
    let b : Fin 26 → Int := fun i =>
      match i.val with
      | 8  => a.1 ⟨4, by decide⟩ + a.1 ⟨5, by decide⟩ + a.1 ⟨6, by decide⟩ + a.1 ⟨7, by decide⟩
      | 12 => a.1 ⟨2, by decide⟩ + a.1 ⟨3, by decide⟩
      | 14 => a.1 ⟨6, by decide⟩ + a.1 ⟨7, by decide⟩
      | 16 => a.1 ⟨1, by decide⟩
      | 17 => a.1 ⟨3, by decide⟩
      | 18 => a.1 ⟨5, by decide⟩
      | 19 => a.1 ⟨7, by decide⟩
      | _  => 0
    have hb_ch : IsChain cubeComplex zAbGroup 1 b := by
      intro y hy
      have hdim : cubeDim y ≠ 1 := fun h => hy (by change (cubeDim y : Int) = 1; omega)
      have hnot : y.val < 8 ∨ 20 ≤ y.val := by
        by_cases h1 : y.val < 8
        · exact Or.inl h1
        · by_cases h2 : y.val < 20
          · exact absurd (cubeDim_8_20 y (by omega) h2) hdim
          · exact Or.inr (by omega)
      change b y = 0
      dsimp only [b]
      rcases y with ⟨v, hv⟩
      dsimp only at hnot
      match v with
      | 8 | 12 | 14 | 16 | 17 | 18 | 19 => omega
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 13 | 15 | 20 | 21 | 22 | 23 | 24 | 25 => rfl
      | _ + 26 => omega
    refine ⟨fun y hy => by
      change (if y.val = 0 then cubeAug a.1 else 0) + -(a.1 y) = 0
      rw [a.2.1 y hy]
      have hne : y.val ≠ 0 := by
        intro h0; have : y = ⟨0, by decide⟩ := Fin.ext h0; subst this; exact hy rfl
      simp only [hne, ↓reduceIte]; rfl,
      fun i => -(b i),
      fun y hy => by change -(b y) = 0; rw [hb_ch y hy]; rfl,
      fun y => ?_⟩
    change boundaryFn cubeComplex zAbGroup (fun i => zAbGroup.neg (b i)) y =
      (if y.val = 0 then cubeAug a.1 else 0) + -(a.1 y)
    rw [boundaryFn_neg]
    change -(boundaryFn cubeComplex zAbGroup b y) = (if y.val = 0 then cubeAug a.1 else 0) + -(a.1 y)
    rcases cube_bd1_eval b with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    by_cases hlt : y.val < 8
    · rcases y with ⟨v, hv⟩
      dsimp only at hlt
      match v with
      | 0 => rw [h0]; simp only [cubeAug, b, ↓reduceIte]; omega
      | 1 => rw [h1]; simp only [b]; omega
      | 2 => rw [h2]; simp only [b]; omega
      | 3 => rw [h3]; simp only [b]; omega
      | 4 => rw [h4]; simp only [b]; omega
      | 5 => rw [h5]; simp only [b]; omega
      | 6 => rw [h6]; simp only [b]; omega
      | 7 => rw [h7]; simp only [b]; omega
      | _ + 8 => omega
    · by_cases hlt2 : y.val < 20
      · have hd1 : cubeDim y = 1 := cubeDim_8_20 y (by omega) hlt2
        rw [cube_bd_on_dim1_of_dim1 b hb_ch y hd1]
        have ha0 : a.1 y = 0 := a.2.1 y (by change (cubeDim y : Int) ≠ 0; omega)
        have hne0 : y.val ≠ 0 := by omega
        rw [ha0]; simp only [hne0, ↓reduceIte]; rfl
      · have hd2 : cubeDim y = 2 := cubeDim_ge20 y (by omega)
        rw [cube_bd_on_dim2 b y hd2]
        have ha0 : a.1 y = 0 := a.2.1 y (by change (cubeDim y : Int) ≠ 0; omega)
        have hne0 : y.val ≠ 0 := by omega
        rw [ha0]; simp only [hne0, ↓reduceIte]; rfl
  right_inv := fun m => by
    change cubeAug (cubeVertex0 m).1 = m
    simp only [cubeAug, cubeVertex0, ↓reduceIte]
    omega

/-! ### `H_1(Q₃; ℤ) ≅ 0` -/

private def cubeH1Iso : AbGroupIso (homologyAbGroup cubeComplex zAbGroup 1) unitAbGroup where
  toHom :=
    { toFun := fun _ => ()
      map_add := fun _ _ => rfl }
  invHom :=
    { toFun := fun _ => Quot.mk _ (zeroCycle cubeComplex zAbGroup 1)
      map_add := fun _ _ =>
        Quot.sound (homologyRel_of_eq cubeComplex zAbGroup 1
          (a := zeroCycle cubeComplex zAbGroup 1)
          (b := addCycle cubeComplex zAbGroup 1 (zeroCycle cubeComplex zAbGroup 1) (zeroCycle cubeComplex zAbGroup 1))
          (fun _ => rfl)) }
  left_inv := by
    intro x; revert x
    refine Quot.ind (fun a => ?_)
    apply Quot.sound
    have hv := cube_bd1_eval a.1
    have z0 : boundaryFn cubeComplex zAbGroup a.1 ⟨0, by decide⟩ = 0 := a.2.2 _
    have z1 : boundaryFn cubeComplex zAbGroup a.1 ⟨1, by decide⟩ = 0 := a.2.2 _
    have z2 : boundaryFn cubeComplex zAbGroup a.1 ⟨2, by decide⟩ = 0 := a.2.2 _
    have z3 : boundaryFn cubeComplex zAbGroup a.1 ⟨3, by decide⟩ = 0 := a.2.2 _
    have z4 : boundaryFn cubeComplex zAbGroup a.1 ⟨4, by decide⟩ = 0 := a.2.2 _
    have z5 : boundaryFn cubeComplex zAbGroup a.1 ⟨5, by decide⟩ = 0 := a.2.2 _
    have z6 : boundaryFn cubeComplex zAbGroup a.1 ⟨6, by decide⟩ = 0 := a.2.2 _
    have z7 : boundaryFn cubeComplex zAbGroup a.1 ⟨7, by decide⟩ = 0 := a.2.2 _
    rcases hv with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
    let f : Fin 26 → Int := fun i =>
      match i.val with
      | 20 => 0
      | 21 => -(a.1 ⟨16, by decide⟩) - a.1 ⟨18, by decide⟩
      | 22 => -(a.1 ⟨16, by decide⟩)
      | 23 => -(a.1 ⟨17, by decide⟩)
      | 24 => -(a.1 ⟨12, by decide⟩)
      | 25 => -(a.1 ⟨13, by decide⟩)
      | _  => 0
    have hf_ch : IsChain cubeComplex zAbGroup 2 f := by
      intro y hy
      have hdim : cubeDim y ≠ 2 := fun h => hy (by change (cubeDim y : Int) = 2; omega)
      have hlt20 : y.val < 20 := by
        by_cases h : y.val < 20
        · exact h
        · exact absurd (cubeDim_ge20 y (by omega)) hdim
      change f y = 0
      dsimp only [f]
      rcases y with ⟨v, hv⟩
      dsimp only at hlt20
      match v with
      | 20 | 21 | 22 | 23 | 24 | 25 => omega
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
      | _ + 26 => omega
    refine ⟨fun y hy => by
      change (0 : Int) + -(a.1 y) = 0
      rw [a.2.1 y hy]; rfl,
      fun i => -(f i),
      fun y hy => by change -(f y) = 0; rw [hf_ch y hy]; rfl,
      fun y => ?_⟩
    change boundaryFn cubeComplex zAbGroup (fun i => zAbGroup.neg (f i)) y = (0 : Int) + -(a.1 y)
    rw [boundaryFn_neg]
    change -(boundaryFn cubeComplex zAbGroup f y) = (0 : Int) + -(a.1 y)
    rcases cube_bd2_eval f with ⟨d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19⟩
    by_cases hlt : y.val < 8
    · have hd0 : cubeDim y = 0 := cubeDim_lt8 y hlt
      rw [cube_bd_on_dim0_of_dim2 f hf_ch y hd0]
      have ha0 : a.1 y = 0 := a.2.1 y (by change (cubeDim y : Int) ≠ 1; omega)
      rw [ha0]; rfl
    · by_cases hlt2 : y.val < 20
      · rcases y with ⟨v, hv⟩
        dsimp only at hlt hlt2
        match v with
        | 8  => rw [d8];  simp only [f]; omega
        | 9  => rw [d9];  simp only [f]; omega
        | 10 => rw [d10]; simp only [f]; omega
        | 11 => rw [d11]; simp only [f]; omega
        | 12 => rw [d12]; simp only [f]; omega
        | 13 => rw [d13]; simp only [f]; omega
        | 14 => rw [d14]; simp only [f]; omega
        | 15 => rw [d15]; simp only [f]; omega
        | 16 => rw [d16]; simp only [f]; omega
        | 17 => rw [d17]; simp only [f]; omega
        | 18 => rw [d18]; simp only [f]; omega
        | 19 => rw [d19]; simp only [f]; omega
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
        | _ + 20 => omega
      · have hd2 : cubeDim y = 2 := cubeDim_ge20 y (by omega)
        rw [cube_bd_on_dim2 f y hd2]
        have ha0 : a.1 y = 0 := a.2.1 y (by change (cubeDim y : Int) ≠ 1; omega)
        rw [ha0]; rfl
  right_inv := fun _ => rfl

/-! ### `H_2(Q₃; ℤ) ≅ ℤ` -/

private def cubeFund2 (m : Int) : { c : Fin 26 → Int // IsCycle cubeComplex zAbGroup 2 c } :=
  let g : Fin 26 → Int := fun i =>
    match i.val with
    | 20 => -m
    | 21 => m
    | 22 => m
    | 23 => -m
    | 24 => -m
    | 25 => m
    | _  => 0
  have hg_ch : IsChain cubeComplex zAbGroup 2 g := by
    intro y hy
    have hdim : cubeDim y ≠ 2 := fun h => hy (by change (cubeDim y : Int) = 2; omega)
    have hlt20 : y.val < 20 := by
      by_cases h : y.val < 20
      · exact h
      · exact absurd (cubeDim_ge20 y (by omega)) hdim
    change g y = 0
    dsimp only [g]
    rcases y with ⟨v, hv⟩
    dsimp only at hlt20
    match v with
    | 20 | 21 | 22 | 23 | 24 | 25 => omega
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
    | _ + 26 => omega
  ⟨g, ⟨hg_ch, fun y => by
    change boundaryFn cubeComplex zAbGroup g y = 0
    rcases cube_bd2_eval g with ⟨d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19⟩
    by_cases hlt : y.val < 8
    · exact cube_bd_on_dim0_of_dim2 g hg_ch y (cubeDim_lt8 y hlt)
    · by_cases hlt2 : y.val < 20
      · rcases y with ⟨v, hv⟩
        dsimp only at hlt hlt2
        match v with
        | 8  => rw [d8];  simp only [g]; omega
        | 9  => rw [d9];  simp only [g]; omega
        | 10 => rw [d10]; simp only [g]; omega
        | 11 => rw [d11]; simp only [g]; omega
        | 12 => rw [d12]; simp only [g]; omega
        | 13 => rw [d13]; simp only [g]; omega
        | 14 => rw [d14]; simp only [g]; omega
        | 15 => rw [d15]; simp only [g]; omega
        | 16 => rw [d16]; simp only [g]; omega
        | 17 => rw [d17]; simp only [g]; omega
        | 18 => rw [d18]; simp only [g]; omega
        | 19 => rw [d19]; simp only [g]; omega
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
        | _ + 20 => omega
      · exact cube_bd_on_dim2 g y (cubeDim_ge20 y (by omega))⟩⟩

private def cubeH2Iso : AbGroupIso (homologyAbGroup cubeComplex zAbGroup 2) zAbGroup where
  toHom :=
    { toFun := Quot.lift (fun a => a.1 ⟨21, by decide⟩) (fun a₁ a₂ h => by
        rcases h with ⟨_, b, hb_ch, hb_eq⟩
        have hb0 : ∀ x : Fin 26, b x = 0 := fun x =>
          hb_ch x (by have hx := cube_dim_le x; change (cubeDim x : Int) ≠ 3; omega)
        have hbd : boundaryFn cubeComplex zAbGroup b ⟨21, by decide⟩ = 0 := by
          have : b = fun _ => 0 := funext hb0
          rw [this]
          exact boundaryFn_zero cubeComplex zAbGroup _
        have e21 : boundaryFn cubeComplex zAbGroup b ⟨21, by decide⟩ =
            a₁.1 ⟨21, by decide⟩ + -(a₂.1 ⟨21, by decide⟩) := hb_eq ⟨21, by decide⟩
        rw [hbd] at e21
        omega)
      map_add := by
        intro x y; revert x y
        exact Quot.ind (fun _ => Quot.ind (fun _ => rfl)) }
  invHom :=
    { toFun := fun m => Quot.mk _ (cubeFund2 m)
      map_add := fun m₁ m₂ => Quot.sound (homologyRel_of_eq cubeComplex zAbGroup 2
        (a := cubeFund2 (m₁ + m₂)) (b := addCycle cubeComplex zAbGroup 2 (cubeFund2 m₁) (cubeFund2 m₂))
        (fun t => by
          rcases t with ⟨v, hv⟩
          change (cubeFund2 (m₁ + m₂)).1 ⟨v, hv⟩ = (cubeFund2 m₁).1 ⟨v, hv⟩ + (cubeFund2 m₂).1 ⟨v, hv⟩
          match v with
          | 21 | 22 | 25 => rfl
          | 20 | 23 | 24 => simp only [cubeFund2]; omega
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
          | _ + 26 => omega)) }
  left_inv := by
    intro x; revert x
    refine Quot.ind (fun a => ?_)
    apply Quot.sound
    apply homologyRel_of_eq
    have hd := cube_bd2_eval a.1
    have z8  : boundaryFn cubeComplex zAbGroup a.1 ⟨8,  by decide⟩ = 0 := a.2.2 _
    have z9  : boundaryFn cubeComplex zAbGroup a.1 ⟨9,  by decide⟩ = 0 := a.2.2 _
    have z10 : boundaryFn cubeComplex zAbGroup a.1 ⟨10, by decide⟩ = 0 := a.2.2 _
    have z12 : boundaryFn cubeComplex zAbGroup a.1 ⟨12, by decide⟩ = 0 := a.2.2 _
    have z14 : boundaryFn cubeComplex zAbGroup a.1 ⟨14, by decide⟩ = 0 := a.2.2 _
    have z16 : boundaryFn cubeComplex zAbGroup a.1 ⟨16, by decide⟩ = 0 := a.2.2 _
    have z18 : boundaryFn cubeComplex zAbGroup a.1 ⟨18, by decide⟩ = 0 := a.2.2 _
    rcases hd with ⟨e8, e9, e10, _, e12, _, e14, _, e16, _, e18, _⟩
    intro t
    by_cases hlt20 : t.val < 20
    · have hdim : cubeDim t ≠ 2 := by
        by_cases h8 : t.val < 8
        · have := cubeDim_lt8 t h8; omega
        · have := cubeDim_8_20 t (by omega) hlt20; omega
      have ha0 : a.1 t = 0 := a.2.1 t (by change (cubeDim t : Int) ≠ 2; omega)
      have hg0 : (cubeFund2 (a.1 ⟨21, by decide⟩)).1 t = 0 :=
        (cubeFund2 (a.1 ⟨21, by decide⟩)).2.1 t (by change (cubeDim t : Int) ≠ 2; omega)
      rw [hg0, ha0]
    · rcases t with ⟨v, hv⟩
      dsimp only at hlt20
      match v with
      | 20 => simp only [cubeFund2]; omega
      | 21 => simp only [cubeFund2]
      | 22 => simp only [cubeFund2]; omega
      | 23 => simp only [cubeFund2]; omega
      | 24 => simp only [cubeFund2]; omega
      | 25 => simp only [cubeFund2]; omega
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => omega
      | _ + 26 => omega
  right_inv := fun _ => rfl

end CubeWitness

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_439120.main := by
  open OMA OMA.S_mo_439120 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n P A G k
    exact ⟨⟨homologyAbGroup P G k, cohomologyAbGroup (dualComplex P) G ((n : Int) - k),
            homologyAbGroup_canonical P G k,
            cohomologyAbGroup_canonical (dualComplex P) G ((n : Int) - k),
            ⟨poincareHomToCohom P G k⟩⟩,
           ⟨cohomologyAbGroup P G k, homologyAbGroup (dualComplex P) G ((n : Int) - k),
            cohomologyAbGroup_canonical P G k,
            homologyAbGroup_canonical (dualComplex P) G ((n : Int) - k),
            ⟨poincareCohomToHom P G k⟩⟩⟩
  · intro n P l
    exact ⟨isStrictChain_reverse_iff P l, fun σ => dualCell_iff_closedFace P σ l⟩
  · intro n P
    exact ⟨fun k hk => faceCount_dual P k hk, eulerChar_dual P⟩
  · refine ⟨cubeComplex, cube_faceCount_0, cube_faceCount_1, cube_faceCount_2, ?_, ?_, ?_,
      cube_eulerChar, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [faceCount_dual cubeComplex 0 (by decide)]; exact cube_faceCount_2
    · rw [faceCount_dual cubeComplex 1 (by decide)]; exact cube_faceCount_1
    · rw [faceCount_dual cubeComplex 2 (by decide)]; exact cube_faceCount_0
    · rw [eulerChar_dual cubeComplex, cube_eulerChar]; decide
    · exact ⟨homologyAbGroup cubeComplex zAbGroup 0,
        homologyAbGroup_canonical cubeComplex zAbGroup 0, ⟨cubeH0Iso⟩⟩
    · exact ⟨homologyAbGroup cubeComplex zAbGroup 1,
        homologyAbGroup_canonical cubeComplex zAbGroup 1, ⟨cubeH1Iso⟩⟩
    · exact ⟨homologyAbGroup cubeComplex zAbGroup 2,
        homologyAbGroup_canonical cubeComplex zAbGroup 2, ⟨cubeH2Iso⟩⟩
    · exact ⟨cohomologyAbGroup (dualComplex cubeComplex) zAbGroup 2,
        cohomologyAbGroup_canonical (dualComplex cubeComplex) zAbGroup 2,
        ⟨abGroupIso_trans (abGroupIso_symm (poincareHomToCohom cubeComplex zAbGroup 0)) cubeH0Iso⟩⟩
    · exact ⟨cohomologyAbGroup (dualComplex cubeComplex) zAbGroup 1,
        cohomologyAbGroup_canonical (dualComplex cubeComplex) zAbGroup 1,
        ⟨abGroupIso_trans (abGroupIso_symm (poincareHomToCohom cubeComplex zAbGroup 1)) cubeH1Iso⟩⟩
    · exact ⟨cohomologyAbGroup (dualComplex cubeComplex) zAbGroup 0,
        cohomologyAbGroup_canonical (dualComplex cubeComplex) zAbGroup 0,
        ⟨abGroupIso_trans (abGroupIso_symm (poincareHomToCohom cubeComplex zAbGroup 2)) cubeH2Iso⟩⟩
