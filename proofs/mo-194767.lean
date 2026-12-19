import OMAStatements.S_mo_194767

open OMA.S_mo_194767

/-!
Constructive, zero-`Classical.choice` proof for MathOverflow 194767
(*What is the technical difference between a deformation and a perturbation?
Do they exist in somewhat different categories?*)
in pure `Mathlib.Init`.
-/

/-! ### Section 1: Abelian Group & Linear/Bilinear Operator Algebra Helpers -/

private theorem ab_add_neg_cancel (G : AbGrp) (x : G.Carrier) :
    G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

private theorem ab_add_right_cancel (G : AbGrp) {x y z : G.Carrier}
    (h : G.add x z = G.add y z) : x = y := by
  have h1 := congrArg (fun u => G.add u (G.neg z)) h
  rw [G.add_assoc, G.add_assoc, ab_add_neg_cancel, G.add_zero, G.add_zero] at h1
  exact h1

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h := G.neg_add_cancel G.zero
  rw [G.add_zero] at h
  exact h

private theorem ab_neg_neg (G : AbGrp) (x : G.Carrier) : G.neg (G.neg x) = x := by
  apply ab_add_right_cancel G (z := G.neg x)
  rw [G.neg_add_cancel, ab_add_neg_cancel]

private theorem ab_neg_add (G : AbGrp) (x y : G.Carrier) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  apply ab_add_right_cancel G (z := G.add x y)
  rw [G.neg_add_cancel]
  rw [G.add_assoc, ← G.add_assoc (G.neg y), G.add_comm (G.neg y) x,
      G.add_assoc x, G.neg_add_cancel, G.add_zero, G.neg_add_cancel]

private theorem ab_sub_eq_zero_iff (G : AbGrp) (x y : G.Carrier) :
    G.sub x y = G.zero ↔ x = y := by
  constructor
  · intro h
    apply ab_add_right_cancel G (z := G.neg y)
    rw [ab_add_neg_cancel]
    exact h
  · intro h
    subst h
    exact ab_add_neg_cancel G x

private theorem ab_add4_rearr (G : AbGrp) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b c, G.add_assoc c, ← G.add_assoc]

private theorem lin_map_zero {A B : AbGrp} (f : LinMap A B) :
    f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add B.zero (f.toFun A.zero) := by
    rw [← f.map_add, A.zero_add, B.zero_add]
  exact ab_add_right_cancel B h

private theorem lin_map_neg {A B : AbGrp} (f : LinMap A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_add_right_cancel B (z := f.toFun x)
  rw [← f.map_add, A.neg_add_cancel, lin_map_zero, B.neg_add_cancel]

private theorem bilin_map_zero_left {A B C : AbGrp} (m : BilinMap A B C) (y : B.Carrier) :
    m.toFun A.zero y = C.zero := by
  have h : C.add (m.toFun A.zero y) (m.toFun A.zero y) = C.add C.zero (m.toFun A.zero y) := by
    rw [← m.map_add_left, A.zero_add, C.zero_add]
  exact ab_add_right_cancel C h

private theorem bilin_map_zero_right {A B C : AbGrp} (m : BilinMap A B C) (x : A.Carrier) :
    m.toFun x B.zero = C.zero := by
  have h : C.add (m.toFun x B.zero) (m.toFun x B.zero) = C.add C.zero (m.toFun x B.zero) := by
    rw [← m.map_add_right, B.zero_add, C.zero_add]
  exact ab_add_right_cancel C h

private theorem bilin_map_neg_left {A B C : AbGrp} (m : BilinMap A B C)
    (x : A.Carrier) (y : B.Carrier) :
    m.toFun (A.neg x) y = C.neg (m.toFun x y) := by
  apply ab_add_right_cancel C (z := m.toFun x y)
  rw [← m.map_add_left, A.neg_add_cancel, bilin_map_zero_left, C.neg_add_cancel]

private theorem bilin_map_neg_right {A B C : AbGrp} (m : BilinMap A B C)
    (x : A.Carrier) (y : B.Carrier) :
    m.toFun x (B.neg y) = C.neg (m.toFun x y) := by
  apply ab_add_right_cancel C (z := m.toFun x y)
  rw [← m.map_add_right, B.neg_add_cancel, bilin_map_zero_right, C.neg_add_cancel]

private theorem lin_ext {A B : AbGrp} {f g : LinMap A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk tf mf =>
    cases g with
    | mk tg mg =>
      have hfun : tf = tg := funext h
      subst hfun
      rfl

private theorem lin_comp_assoc {A B C D : AbGrp}
    (h : LinMap C D) (g : LinMap B C) (f : LinMap A B) :
    linComp (linComp h g) f = linComp h (linComp g f) :=
  lin_ext (fun _ => rfl)

private theorem lin_id_comp {A B : AbGrp} (f : LinMap A B) :
    linComp linId f = f :=
  lin_ext (fun _ => rfl)

private theorem lin_comp_id {A B : AbGrp} (f : LinMap A B) :
    linComp f linId = f :=
  lin_ext (fun _ => rfl)

private theorem lin_zero_comp {A B C : AbGrp} (f : LinMap A B) :
    linComp (linZero (A := B) (B := C)) f = linZero :=
  lin_ext (fun _ => rfl)

private theorem lin_comp_zero {A B C : AbGrp} (g : LinMap B C) :
    linComp g (linZero (A := A) (B := B)) = linZero :=
  lin_ext (fun _ => lin_map_zero g)

private theorem lin_add_assoc {A B : AbGrp} (f g h : LinMap A B) :
    linAdd (linAdd f g) h = linAdd f (linAdd g h) :=
  lin_ext (fun _ => B.add_assoc _ _ _)

private theorem lin_add_comm {A B : AbGrp} (f g : LinMap A B) :
    linAdd f g = linAdd g f :=
  lin_ext (fun _ => B.add_comm _ _)

private theorem lin_zero_add {A B : AbGrp} (f : LinMap A B) :
    linAdd linZero f = f :=
  lin_ext (fun _ => B.zero_add _)

private theorem lin_add_zero {A B : AbGrp} (f : LinMap A B) :
    linAdd f linZero = f :=
  lin_ext (fun _ => B.add_zero _)

private theorem lin_neg_add_cancel {A B : AbGrp} (f : LinMap A B) :
    linAdd (linNeg f) f = linZero :=
  lin_ext (fun _ => B.neg_add_cancel _)

private theorem lin_add_neg_cancel {A B : AbGrp} (f : LinMap A B) :
    linAdd f (linNeg f) = linZero :=
  lin_ext (fun _ => ab_add_neg_cancel B _)

private theorem lin_neg_zero {A B : AbGrp} :
    linNeg (linZero (A := A) (B := B)) = linZero :=
  lin_ext (fun _ => ab_neg_zero B)

private theorem lin_neg_neg {A B : AbGrp} (f : LinMap A B) :
    linNeg (linNeg f) = f :=
  lin_ext (fun _ => ab_neg_neg B _)

private theorem lin_neg_add {A B : AbGrp} (f g : LinMap A B) :
    linNeg (linAdd f g) = linAdd (linNeg f) (linNeg g) :=
  lin_ext (fun _ => ab_neg_add B _ _)

private theorem lin_comp_add {A B C : AbGrp} (h : LinMap B C) (f g : LinMap A B) :
    linComp h (linAdd f g) = linAdd (linComp h f) (linComp h g) :=
  lin_ext (fun _ => h.map_add _ _)

private theorem lin_add_comp {A B C : AbGrp} (g h : LinMap B C) (f : LinMap A B) :
    linComp (linAdd g h) f = linAdd (linComp g f) (linComp h f) :=
  lin_ext (fun _ => rfl)

private theorem lin_comp_neg {A B C : AbGrp} (h : LinMap B C) (f : LinMap A B) :
    linComp h (linNeg f) = linNeg (linComp h f) :=
  lin_ext (fun _ => lin_map_neg h _)

private theorem lin_neg_comp {A B C : AbGrp} (g : LinMap B C) (f : LinMap A B) :
    linComp (linNeg g) f = linNeg (linComp g f) :=
  lin_ext (fun _ => rfl)

private theorem lin_comp_sub {A B C : AbGrp} (h : LinMap B C) (f g : LinMap A B) :
    linComp h (linSub f g) = linSub (linComp h f) (linComp h g) := by
  dsimp [linSub]
  rw [lin_comp_add, lin_comp_neg]

private theorem lin_sub_comp {A B C : AbGrp} (g h : LinMap B C) (f : LinMap A B) :
    linComp (linSub g h) f = linSub (linComp g f) (linComp h f) := by
  dsimp [linSub]
  rw [lin_add_comp, lin_neg_comp]

private theorem lin_eq_neg_of_add_eq_zero {A B : AbGrp} {f g : LinMap A B}
    (h : linAdd f g = linZero) : f = linNeg g := by
  calc
    f = linAdd f linZero := (lin_add_zero f).symm
    _ = linAdd f (linAdd g (linNeg g)) := by rw [lin_add_neg_cancel]
    _ = linAdd (linAdd f g) (linNeg g) := (lin_add_assoc f g (linNeg g)).symm
    _ = linAdd linZero (linNeg g) := by rw [h]
    _ = linNeg g := lin_zero_add _

/-! ### Section 2: Pillar 1 — Algebraic Deformations over Truncated Polynomial Rings -/

private theorem hochDelta2_zero_iff (A : AssocAlg) (μ₁ : BilinMap A.G A.G A.G)
    (x y z : A.G.Carrier) :
    hochDelta2 A μ₁ x y z = A.G.zero ↔
      A.G.add (A.mul.toFun (μ₁.toFun x y) z) (μ₁.toFun (A.mul.toFun x y) z) =
        A.G.add (A.mul.toFun x (μ₁.toFun y z)) (μ₁.toFun x (A.mul.toFun y z)) := by
  dsimp [hochDelta2]
  rw [ab_sub_eq_zero_iff]
  constructor
  · intro h
    -- x*μ₁(y,z) - μ₁(x*y,z) + μ₁(x,y*z) = μ₁(x,y)*z
    have h1 := congrArg (fun u => A.G.add u (μ₁.toFun (A.mul.toFun x y) z)) h
    dsimp [AbGrp.sub] at h1
    rw [A.G.add_assoc, A.G.add_comm (μ₁.toFun x (A.mul.toFun y z)),
        A.G.add_assoc (A.mul.toFun x (μ₁.toFun y z)),
        ← A.G.add_assoc (A.G.neg _), A.G.neg_add_cancel, A.G.zero_add] at h1
    exact h1.symm
  · intro h
    apply ab_add_right_cancel A.G (z := μ₁.toFun (A.mul.toFun x y) z)
    dsimp [AbGrp.sub]
    rw [A.G.add_assoc, A.G.add_comm (μ₁.toFun x (A.mul.toFun y z)),
        A.G.add_assoc (A.mul.toFun x (μ₁.toFun y z)),
        ← A.G.add_assoc (A.G.neg _), A.G.neg_add_cancel, A.G.zero_add]
    exact h.symm

private theorem pillar1_firstOrderDef_iff (A : AssocAlg) (μ₁ : BilinMap A.G A.G A.G) :
    IsFirstOrderDef A μ₁ ↔ IsHoch2Cocycle A μ₁ := by
  constructor
  · intro hDef x y z
    have h := congrArg Prod.snd (hDef (x, A.G.zero) (y, A.G.zero) (z, A.G.zero))
    dsimp [dualMul] at h
    rw [bilin_map_zero_right A.mul, bilin_map_zero_left A.mul,
        bilin_map_zero_right A.mul, bilin_map_zero_left A.mul,
        bilin_map_zero_right A.mul, bilin_map_zero_left A.mul,
        A.G.zero_add, A.G.zero_add, A.G.zero_add, A.G.zero_add, A.G.add_zero] at h
    exact (hochDelta2_zero_iff A μ₁ x y z).mpr h
  · intro hCoc ⟨x₀, x₁⟩ ⟨y₀, y₁⟩ ⟨z₀, z₁⟩
    dsimp [dualMul]
    apply Prod.ext
    · exact A.mul_assoc x₀ y₀ z₀
    · rw [A.mul.map_add_left, A.mul.map_add_left, A.mul.map_add_right, A.mul.map_add_right]
      have hc := (hochDelta2_zero_iff A μ₁ x₀ y₀ z₀).mp (hCoc x₀ y₀ z₀)
      -- Both sides have 4 terms:
      -- LHS: ((x₀*y₀)*z₁ + (((x₀*y₁)*z₀ + (x₁*y₀)*z₀) + μ₁(x₀,y₀)*z₀)) + μ₁(x₀*y₀, z₀)
      -- RHS: ((x₀*(y₀*z₁) + x₀*(y₁*z₀)) + x₀*μ₁(y₀,z₀) + x₁*(y₀*z₀)) + μ₁(x₀, y₀*z₀)
      let G := A.G
      have h1 : A.mul.toFun (A.mul.toFun x₀ y₀) z₁ = A.mul.toFun x₀ (A.mul.toFun y₀ z₁) :=
        A.mul_assoc x₀ y₀ z₁
      have h2 : A.mul.toFun (A.mul.toFun x₀ y₁) z₀ = A.mul.toFun x₀ (A.mul.toFun y₁ z₀) :=
        A.mul_assoc x₀ y₁ z₀
      have h3 : A.mul.toFun (A.mul.toFun x₁ y₀) z₀ = A.mul.toFun x₁ (A.mul.toFun y₀ z₀) :=
        A.mul_assoc x₁ y₀ z₀
      rw [h1, h2, h3]
      let t1 := A.mul.toFun x₀ (A.mul.toFun y₀ z₁)
      let t2 := A.mul.toFun x₀ (A.mul.toFun y₁ z₀)
      let t3 := A.mul.toFun x₁ (A.mul.toFun y₀ z₀)
      let t4 := A.mul.toFun (μ₁.toFun x₀ y₀) z₀
      let t5 := μ₁.toFun (A.mul.toFun x₀ y₀) z₀
      let s4 := A.mul.toFun x₀ (μ₁.toFun y₀ z₀)
      let s5 := μ₁.toFun x₀ (A.mul.toFun y₀ z₀)
      change G.add (G.add t1 (G.add (G.add t2 t3) t4)) t5 =
             G.add (G.add (G.add (G.add t1 t2) s4) t3) s5
      have hL : G.add (G.add t1 (G.add (G.add t2 t3) t4)) t5 =
          G.add (G.add (G.add t1 t2) t3) (G.add t4 t5) := by
        rw [G.add_assoc t1, G.add_assoc, G.add_assoc t2, ← G.add_assoc t1 t2,
            ← G.add_assoc (G.add t1 t2) t3]
      have hR : G.add (G.add (G.add (G.add t1 t2) s4) t3) s5 =
          G.add (G.add (G.add t1 t2) t3) (G.add s4 s5) := by
        rw [G.add_assoc (G.add t1 t2) s4 t3, G.add_comm s4 t3,
            ← G.add_assoc (G.add t1 t2) t3 s4, G.add_assoc]
      rw [hL, hR, hc]

private theorem pillar1_gaugeEquiv_iff (A : AssocAlg)
    (μ₁ μ₁' : BilinMap A.G A.G A.G) (f : LinMap A.G A.G) :
    IsGaugeEquiv A μ₁ μ₁' f ↔
      ∀ x y, A.G.sub (μ₁.toFun x y) (μ₁'.toFun x y) = hochDelta1 A f x y := by
  constructor
  · intro hG x y
    have h := congrArg Prod.snd (hG (x, A.G.zero) (y, A.G.zero))
    dsimp [dualGauge, dualMul] at h
    rw [bilin_map_zero_right A.mul, bilin_map_zero_left A.mul,
        A.G.zero_add, A.G.zero_add, A.G.zero_add, A.G.zero_add] at h
    -- h : μ₁(x,y) + f(x*y) = (x*f(y) + f(x)*y) + μ₁'(x,y)
    dsimp [hochDelta1, AbGrp.sub]
    apply ab_add_right_cancel A.G (z := A.G.add (μ₁'.toFun x y) (f.toFun (A.mul.toFun x y)))
    calc
      A.G.add (A.G.add (μ₁.toFun x y) (A.G.neg (μ₁'.toFun x y)))
              (A.G.add (μ₁'.toFun x y) (f.toFun (A.mul.toFun x y)))
          = A.G.add (μ₁.toFun x y)
              (A.G.add (A.G.add (A.G.neg (μ₁'.toFun x y)) (μ₁'.toFun x y))
                       (f.toFun (A.mul.toFun x y))) := by
              rw [A.G.add_assoc, ← A.G.add_assoc (A.G.neg _)]
      _ = A.G.add (μ₁.toFun x y) (f.toFun (A.mul.toFun x y)) := by
              rw [A.G.neg_add_cancel, A.G.zero_add]
      _ = A.G.add (A.G.add (A.mul.toFun x (f.toFun y)) (A.mul.toFun (f.toFun x) y))
                  (μ₁'.toFun x y) := h
      _ = A.G.add (A.G.add (A.G.add (A.mul.toFun x (f.toFun y)) (A.G.neg (f.toFun (A.mul.toFun x y))))
                           (A.mul.toFun (f.toFun x) y))
                  (A.G.add (μ₁'.toFun x y) (f.toFun (A.mul.toFun x y))) := by
              rw [A.G.add_comm (μ₁'.toFun x y) (f.toFun (A.mul.toFun x y)),
                  ← A.G.add_assoc _ (f.toFun (A.mul.toFun x y)) (μ₁'.toFun x y)]
              congr 1
              rw [A.G.add_assoc (A.mul.toFun x (f.toFun y)),
                  A.G.add_comm (A.G.neg _) (A.mul.toFun (f.toFun x) y),
                  ← A.G.add_assoc (A.mul.toFun x (f.toFun y)),
                  A.G.add_assoc _ (A.G.neg _), A.G.neg_add_cancel, A.G.add_zero]
  · intro hSub ⟨x₀, x₁⟩ ⟨y₀, y₁⟩
    dsimp [dualGauge, dualMul]
    apply Prod.ext
    · rfl
    · rw [A.mul.map_add_right, A.mul.map_add_left]
      have hs := hSub x₀ y₀
      dsimp [hochDelta1, AbGrp.sub] at hs
      have hkey : A.G.add (μ₁.toFun x₀ y₀) (f.toFun (A.mul.toFun x₀ y₀)) =
          A.G.add (A.G.add (A.mul.toFun x₀ (f.toFun y₀)) (A.mul.toFun (f.toFun x₀) y₀))
                  (μ₁'.toFun x₀ y₀) := by
        have h1 := congrArg (fun u => A.G.add u (A.G.add (μ₁'.toFun x₀ y₀) (f.toFun (A.mul.toFun x₀ y₀)))) hs
        rw [A.G.add_assoc (μ₁.toFun x₀ y₀), ← A.G.add_assoc (A.G.neg (μ₁'.toFun x₀ y₀)),
            A.G.neg_add_cancel, A.G.zero_add] at h1
        rw [h1]
        rw [A.G.add_comm (μ₁'.toFun x₀ y₀) (f.toFun (A.mul.toFun x₀ y₀)),
            ← A.G.add_assoc _ (f.toFun (A.mul.toFun x₀ y₀)) (μ₁'.toFun x₀ y₀)]
        congr 1
        rw [A.G.add_assoc (A.mul.toFun x₀ (f.toFun y₀)),
            A.G.add_comm (A.G.neg _) (A.mul.toFun (f.toFun x₀) y₀),
            ← A.G.add_assoc (A.mul.toFun x₀ (f.toFun y₀)),
            A.G.add_assoc _ (A.G.neg _), A.G.neg_add_cancel, A.G.add_zero]
      let a := A.mul.toFun x₀ y₁
      let b := A.mul.toFun x₁ y₀
      let c := A.mul.toFun x₀ (f.toFun y₀)
      let d := A.mul.toFun (f.toFun x₀) y₀
      let e := μ₁.toFun x₀ y₀
      let e' := μ₁'.toFun x₀ y₀
      let g := f.toFun (A.mul.toFun x₀ y₀)
      change A.G.add (A.G.add (A.G.add a b) e) g =
             A.G.add (A.G.add (A.G.add a c) (A.G.add b d)) e'
      rw [A.G.add_assoc (A.G.add a b) e g, hkey, ← A.G.add_assoc (A.G.add a b),
          ab_add4_rearr A.G a b c d]

private theorem pillar1_coboundary_is_cocycle (A : AssocAlg) (f : LinMap A.G A.G)
    (x y z : A.G.Carrier) :
    A.G.sub
      (A.G.add (A.G.sub (A.mul.toFun x (hochDelta1 A f y z)) (hochDelta1 A f (A.mul.toFun x y) z))
               (hochDelta1 A f x (A.mul.toFun y z)))
      (A.mul.toFun (hochDelta1 A f x y) z) = A.G.zero := by
  let G := A.G
  let p1 := A.mul.toFun x (A.mul.toFun y (f.toFun z))
  let p2 := A.mul.toFun x (f.toFun (A.mul.toFun y z))
  let p3 := A.mul.toFun x (A.mul.toFun (f.toFun y) z)
  let p4 := f.toFun (A.mul.toFun x (A.mul.toFun y z))
  let p5 := A.mul.toFun (f.toFun (A.mul.toFun x y)) z
  let p6 := A.mul.toFun (A.mul.toFun (f.toFun x) y) z
  have hterm1 : A.mul.toFun x (hochDelta1 A f y z) =
      G.add (G.add p1 (G.neg p2)) p3 := by
    dsimp [hochDelta1, AbGrp.sub, p1, p2, p3]
    rw [A.mul.map_add_right, A.mul.map_add_right, bilin_map_neg_right]
  have hterm2 : hochDelta1 A f (A.mul.toFun x y) z =
      G.add (G.add p1 (G.neg p4)) p5 := by
    dsimp [hochDelta1, AbGrp.sub, p1, p4, p5]
    rw [A.mul_assoc x y (f.toFun z), A.mul_assoc x y z]
  have hterm3 : hochDelta1 A f x (A.mul.toFun y z) =
      G.add (G.add p2 (G.neg p4)) p6 := by
    dsimp [hochDelta1, AbGrp.sub, p2, p4, p6]
    rw [A.mul_assoc (f.toFun x) y z]
  have hterm4 : A.mul.toFun (hochDelta1 A f x y) z =
      G.add (G.add p3 (G.neg p5)) p6 := by
    dsimp [hochDelta1, AbGrp.sub, p3, p5, p6]
    rw [A.mul.map_add_left, A.mul.map_add_left, bilin_map_neg_left, A.mul_assoc x (f.toFun y) z]
  rw [hterm1, hterm2, hterm3, hterm4]
  rw [ab_sub_eq_zero_iff]
  dsimp [AbGrp.sub]
  rw [ab_neg_add G, ab_neg_add G, ab_neg_neg G]
  -- Goal: (((p1 + -p2) + p3) + ((-p1 + p4) + -p5)) + ((p2 + -p4) + p6) = (p3 + -p5) + p6
  have hcancel1 : G.add (G.add (G.add p1 (G.neg p2)) p3) (G.add (G.add (G.neg p1) p4) (G.neg p5)) =
      G.add (G.add (G.neg p2) p4) (G.add p3 (G.neg p5)) := by
    rw [ab_add4_rearr G (G.add p1 (G.neg p2)) p3 (G.add (G.neg p1) p4) (G.neg p5)]
    congr 1
    rw [ab_add4_rearr G p1 (G.neg p2) (G.neg p1) p4, ab_add_neg_cancel, G.zero_add]
  rw [hcancel1]
  rw [G.add_comm (G.add (G.neg p2) p4) (G.add p3 (G.neg p5)), G.add_assoc (G.add p3 (G.neg p5))]
  congr 1
  rw [← G.add_assoc (G.add (G.neg p2) p4) (G.add p2 (G.neg p4)) p6]
  have hcancel2 : G.add (G.add (G.neg p2) p4) (G.add p2 (G.neg p4)) = G.zero := by
    rw [ab_add4_rearr G (G.neg p2) p4 p2 (G.neg p4), G.neg_add_cancel, ab_add_neg_cancel, G.zero_add]
  rw [hcancel2, G.zero_add]

private theorem pillar1_secondOrderDef_iff (A : AssocAlg)
    (μ₁ μ₂ : BilinMap A.G A.G A.G) :
    IsSecondOrderDef A μ₁ μ₂ ↔
      IsHoch2Cocycle A μ₁ ∧
      ∀ x y z, gerstObstruction μ₁ x y z = hochDelta2 A μ₂ x y z := by
  let G := A.G
  constructor
  · intro hDef
    have hCoc : IsHoch2Cocycle A μ₁ := by
      intro x y z
      have h := congrArg (fun p => p.2.1)
        (hDef (x, G.zero, G.zero) (y, G.zero, G.zero) (z, G.zero, G.zero))
      dsimp [trunc3Mul] at h
      rw [bilin_map_zero_right A.mul, bilin_map_zero_left A.mul,
          bilin_map_zero_right A.mul, bilin_map_zero_left A.mul,
          bilin_map_zero_right A.mul, bilin_map_zero_left A.mul,
          G.zero_add, G.zero_add, G.zero_add, G.zero_add, G.add_zero] at h
      exact (hochDelta2_zero_iff A μ₁ x y z).mpr h
    refine ⟨hCoc, fun x y z => ?_⟩
    have h := congrArg (fun p => p.2.2)
      (hDef (x, G.zero, G.zero) (y, G.zero, G.zero) (z, G.zero, G.zero))
    dsimp [trunc3Mul] at h
    dsimp only [G] at h
    simp only [bilin_map_zero_right, bilin_map_zero_left, A.G.zero_add, A.G.add_zero] at h
    -- h : A.mul (μ₂ x y) z + (μ₁ (μ₁ x y) z + μ₂ (A.mul x y) z) =
    --     A.mul x (μ₂ y z) + (μ₁ x (μ₁ y z) + μ₂ x (A.mul y z))
    let a1 := μ₁.toFun (μ₁.toFun x y) z
    let a2 := μ₁.toFun x (μ₁.toFun y z)
    let b1 := A.mul.toFun x (μ₂.toFun y z)
    let b2 := μ₂.toFun (A.mul.toFun x y) z
    let b3 := μ₂.toFun x (A.mul.toFun y z)
    let b4 := A.mul.toFun (μ₂.toFun x y) z
    change G.add b4 (G.add a1 b2) = G.add (G.add b1 a2) b3 at h
    change G.sub a1 a2 = G.sub (G.add (G.sub b1 b2) b3) b4
    apply ab_add_right_cancel G (z := G.add a2 (G.add b4 b2))
    dsimp [AbGrp.sub]
    have hL : G.add (G.add a1 (G.neg a2)) (G.add a2 (G.add b4 b2)) =
        G.add b4 (G.add a1 b2) := by
      rw [G.add_assoc a1 (G.neg a2), ← G.add_assoc (G.neg a2) a2,
          G.neg_add_cancel, G.zero_add, G.add_comm a1 (G.add b4 b2),
          G.add_assoc b4 b2 a1, G.add_comm b2 a1]
    have hR : G.add (G.add (G.add (G.add b1 (G.neg b2)) b3) (G.neg b4)) (G.add a2 (G.add b4 b2)) =
        G.add (G.add b1 a2) b3 := by
      rw [G.add_comm a2 (G.add b4 b2), G.add_assoc _ (G.neg b4),
          ← G.add_assoc (G.neg b4) (G.add b4 b2), ← G.add_assoc (G.neg b4) b4 b2,
          G.neg_add_cancel, G.zero_add, ← G.add_assoc _ b2 a2,
          G.add_assoc (G.add b1 (G.neg b2)) b3 b2, G.add_comm b3 b2,
          ← G.add_assoc (G.add b1 (G.neg b2)) b2 b3, G.add_assoc b1 (G.neg b2) b2,
          G.neg_add_cancel, G.add_zero, G.add_assoc b1 b3 a2, G.add_comm b3 a2,
          ← G.add_assoc b1 a2 b3]
    rw [hL, hR, h]
  · rintro ⟨hCoc, hObs⟩ ⟨x₀, x₁, x₂⟩ ⟨y₀, y₁, y₂⟩ ⟨z₀, z₁, z₂⟩
    dsimp [trunc3Mul]
    apply Prod.ext
    · exact A.mul_assoc x₀ y₀ z₀
    · apply Prod.ext
      · -- degree 1 is identical to firstOrderDef
        have h1 := congrArg Prod.snd ((pillar1_firstOrderDef_iff A μ₁).mpr hCoc (x₀, x₁) (y₀, y₁) (z₀, z₁))
        exact h1
      · -- degree 2: expand both sides and group into 4 matching blocks:
        -- Block M (pure A.mul terms): equal by A.mul_assoc
        -- Block C1 (μ₁ with y₁, z₀, x₀), C2 (μ₁ with x₁, y₀, z₀), C3 (μ₁ with x₀, y₀, z₁): equal by hCoc
        -- Block O (μ₁∘μ₁ and μ₂ with x₀, y₀, z₀): equal by hObs
        dsimp only
        simp only [A.mul.map_add_left, A.mul.map_add_right, μ₁.map_add_left, μ₁.map_add_right]
        -- Rewrite associativity for the 6 pure A.mul terms
        rw [A.mul_assoc x₀ y₀ z₂, A.mul_assoc x₀ y₁ z₁, A.mul_assoc x₁ y₀ z₁,
            A.mul_assoc x₀ y₂ z₀, A.mul_assoc x₁ y₁ z₀, A.mul_assoc x₂ y₀ z₀]
        -- Extract the 3 cocycle equations and 1 obstruction equation
        have hc1 := (hochDelta2_zero_iff A μ₁ x₀ y₀ z₁).mp (hCoc x₀ y₀ z₁)
        have hc2 := (hochDelta2_zero_iff A μ₁ x₀ y₁ z₀).mp (hCoc x₀ y₁ z₀)
        have hc3 := (hochDelta2_zero_iff A μ₁ x₁ y₀ z₀).mp (hCoc x₁ y₀ z₀)
        have hobs : G.add (G.add (A.mul.toFun (μ₂.toFun x₀ y₀) z₀) (μ₁.toFun (μ₁.toFun x₀ y₀) z₀))
                          (μ₂.toFun (A.mul.toFun x₀ y₀) z₀) =
                    G.add (G.add (A.mul.toFun x₀ (μ₂.toFun y₀ z₀)) (μ₁.toFun x₀ (μ₁.toFun y₀ z₀)))
                          (μ₂.toFun x₀ (A.mul.toFun y₀ z₀)) := by
          have ho := hObs x₀ y₀ z₀
          dsimp [gerstObstruction, hochDelta2, AbGrp.sub] at ho
          have h1 := congrArg (fun u => G.add u (G.add (μ₁.toFun x₀ (μ₁.toFun y₀ z₀))
              (G.add (A.mul.toFun (μ₂.toFun x₀ y₀) z₀) (μ₂.toFun (A.mul.toFun x₀ y₀) z₀)))) ho
          have hL : G.add (G.add (μ₁.toFun (μ₁.toFun x₀ y₀) z₀) (G.neg (μ₁.toFun x₀ (μ₁.toFun y₀ z₀))))
              (G.add (μ₁.toFun x₀ (μ₁.toFun y₀ z₀))
                     (G.add (A.mul.toFun (μ₂.toFun x₀ y₀) z₀) (μ₂.toFun (A.mul.toFun x₀ y₀) z₀))) =
              G.add (G.add (A.mul.toFun (μ₂.toFun x₀ y₀) z₀) (μ₁.toFun (μ₁.toFun x₀ y₀) z₀))
                    (μ₂.toFun (A.mul.toFun x₀ y₀) z₀) := by
            rw [G.add_assoc (μ₁.toFun (μ₁.toFun x₀ y₀) z₀), ← G.add_assoc (G.neg _),
                G.neg_add_cancel, G.zero_add,
                G.add_comm (μ₁.toFun (μ₁.toFun x₀ y₀) z₀),
                G.add_assoc (A.mul.toFun (μ₂.toFun x₀ y₀) z₀),
                G.add_comm (μ₂.toFun (A.mul.toFun x₀ y₀) z₀),
                ← G.add_assoc]
          have hR : G.add (G.add (G.add (G.add (A.mul.toFun x₀ (μ₂.toFun y₀ z₀))
                                               (G.neg (μ₂.toFun (A.mul.toFun x₀ y₀) z₀)))
                                        (μ₂.toFun x₀ (A.mul.toFun y₀ z₀)))
                                 (G.neg (A.mul.toFun (μ₂.toFun x₀ y₀) z₀)))
              (G.add (μ₁.toFun x₀ (μ₁.toFun y₀ z₀))
                     (G.add (A.mul.toFun (μ₂.toFun x₀ y₀) z₀) (μ₂.toFun (A.mul.toFun x₀ y₀) z₀))) =
              G.add (G.add (A.mul.toFun x₀ (μ₂.toFun y₀ z₀)) (μ₁.toFun x₀ (μ₁.toFun y₀ z₀)))
                    (μ₂.toFun x₀ (A.mul.toFun y₀ z₀)) := by
            rw [G.add_comm (μ₁.toFun x₀ (μ₁.toFun y₀ z₀)),
                G.add_assoc _ (G.neg (A.mul.toFun (μ₂.toFun x₀ y₀) z₀)),
                ← G.add_assoc (G.neg (A.mul.toFun (μ₂.toFun x₀ y₀) z₀)),
                ← G.add_assoc (G.neg (A.mul.toFun (μ₂.toFun x₀ y₀) z₀)),
                G.neg_add_cancel, G.zero_add,
                ← G.add_assoc _ (μ₂.toFun (A.mul.toFun x₀ y₀) z₀),
                G.add_assoc (G.add (A.mul.toFun x₀ (μ₂.toFun y₀ z₀)) (G.neg _)),
                G.add_comm (μ₂.toFun x₀ (A.mul.toFun y₀ z₀)) (μ₂.toFun (A.mul.toFun x₀ y₀) z₀),
                ← G.add_assoc (G.add (A.mul.toFun x₀ (μ₂.toFun y₀ z₀)) (G.neg _)),
                G.add_assoc (A.mul.toFun x₀ (μ₂.toFun y₀ z₀)),
                G.neg_add_cancel, G.add_zero,
                G.add_assoc (A.mul.toFun x₀ (μ₂.toFun y₀ z₀)),
                G.add_comm (μ₂.toFun x₀ (A.mul.toFun y₀ z₀)),
                ← G.add_assoc]
          rw [hL, hR] at h1
          exact h1
        -- Name the 6 pure mul terms and 4 paired blocks
        let m1 := A.mul.toFun x₀ (A.mul.toFun y₀ z₂)
        let m2 := A.mul.toFun x₀ (A.mul.toFun y₁ z₁)
        let m3 := A.mul.toFun x₁ (A.mul.toFun y₀ z₁)
        let m4 := A.mul.toFun x₀ (A.mul.toFun y₂ z₀)
        let m5 := A.mul.toFun x₁ (A.mul.toFun y₁ z₀)
        let m6 := A.mul.toFun x₂ (A.mul.toFun y₀ z₀)
        let l1a := A.mul.toFun (μ₁.toFun x₀ y₀) z₁
        let l1b := μ₁.toFun (A.mul.toFun x₀ y₀) z₁
        let l2a := A.mul.toFun (μ₁.toFun x₀ y₁) z₀
        let l2b := μ₁.toFun (A.mul.toFun x₀ y₁) z₀
        let l3a := A.mul.toFun (μ₁.toFun x₁ y₀) z₀
        let l3b := μ₁.toFun (A.mul.toFun x₁ y₀) z₀
        let lo1 := A.mul.toFun (μ₂.toFun x₀ y₀) z₀
        let lo2 := μ₁.toFun (μ₁.toFun x₀ y₀) z₀
        let lo3 := μ₂.toFun (A.mul.toFun x₀ y₀) z₀
        let r1a := A.mul.toFun x₀ (μ₁.toFun y₀ z₁)
        let r1b := μ₁.toFun x₀ (A.mul.toFun y₀ z₁)
        let r2a := A.mul.toFun x₀ (μ₁.toFun y₁ z₀)
        let r2b := μ₁.toFun x₀ (A.mul.toFun y₁ z₀)
        let r3a := A.mul.toFun x₁ (μ₁.toFun y₀ z₀)
        let r3b := μ₁.toFun x₁ (A.mul.toFun y₀ z₀)
        let ro1 := A.mul.toFun x₀ (μ₂.toFun y₀ z₀)
        let ro2 := μ₁.toFun x₀ (μ₁.toFun y₀ z₀)
        let ro3 := μ₂.toFun x₀ (A.mul.toFun y₀ z₀)
        let M_all := G.add (G.add (G.add m1 m2) (G.add m3 m4)) (G.add m5 m6)
        have hLHS :
            G.add
              (G.add
                (G.add m1 (G.add (G.add m2 m3) l1a))
                (G.add (G.add (G.add (G.add m4 m5) (G.add m6 l2a)) (G.add l3a lo1)) l1b))
              (G.add (G.add (G.add l2b l3b) lo2) lo3) =
            G.add M_all
              (G.add (G.add (G.add l1a l1b) (G.add l2a l2b))
                     (G.add (G.add l3a l3b) (G.add (G.add lo1 lo2) lo3))) := by
          -- Collapse LHS cleanly by separating M terms and L terms
          have step1 : G.add m1 (G.add (G.add m2 m3) l1a) =
              G.add (G.add (G.add m1 m2) m3) l1a := by
            rw [← G.add_assoc m1, ← G.add_assoc m1 m2 m3]
          have step2 : G.add (G.add (G.add (G.add m4 m5) (G.add m6 l2a)) (G.add l3a lo1)) l1b =
              G.add (G.add m4 (G.add m5 m6)) (G.add (G.add l1b l2a) (G.add l3a lo1)) := by
            rw [← G.add_assoc (G.add m4 m5) m6 l2a, G.add_assoc m4 m5 m6,
                G.add_assoc (G.add m4 (G.add m5 m6)) l2a (G.add l3a lo1),
                G.add_assoc (G.add m4 (G.add m5 m6)),
                G.add_comm (G.add l2a (G.add l3a lo1)) l1b,
                ← G.add_assoc l1b l2a (G.add l3a lo1)]
          rw [step1, step2]
          rw [ab_add4_rearr G (G.add (G.add m1 m2) m3) l1a
                (G.add m4 (G.add m5 m6)) (G.add (G.add l1b l2a) (G.add l3a lo1))]
          have hM : G.add (G.add (G.add m1 m2) m3) (G.add m4 (G.add m5 m6)) = M_all := by
            dsimp [M_all]
            rw [← G.add_assoc (G.add (G.add m1 m2) m3) m4, G.add_assoc (G.add m1 m2) m3 m4]
          rw [hM, G.add_assoc M_all]
          congr 1
          -- Now match the L block:
          -- (l1a + ((l1b + l2a) + (l3a + lo1))) + (((l2b + l3b) + lo2) + lo3)
          rw [← G.add_assoc l1a (G.add l1b l2a), ← G.add_assoc l1a l1b l2a,
              G.add_assoc (G.add l1a l1b) l2a,
              G.add_assoc (G.add l1a l1b)]
          -- Easier: put both sides in right-associated form of 4 pairs
          have hL1 : G.add (G.add l2a (G.add l3a lo1)) (G.add (G.add (G.add l2b l3b) lo2) lo3) =
              G.add (G.add l2a l2b) (G.add (G.add l3a l3b) (G.add (G.add lo1 lo2) lo3)) := by
            rw [G.add_assoc (G.add l2b l3b) lo2 lo3,
                ab_add4_rearr G l2a (G.add l3a lo1) (G.add l2b l3b) (G.add lo2 lo3)]
            rw [← G.add_assoc l2a l2b l3b, G.add_assoc (G.add l2a l2b) l3b]
            congr 1
            rw [G.add_comm l3b, G.add_assoc l3a lo1, G.add_comm lo1,
                G.add_assoc l3a, G.add_comm (G.add (G.add lo2 lo3) lo1) l3b,
                ← G.add_assoc l3a l3b, G.add_comm (G.add lo2 lo3) lo1,
                ← G.add_assoc lo1 lo2 lo3]
          rw [hL1, ← G.add_assoc]
        have hRHS :
            G.add
              (G.add
                (G.add (G.add (G.add (G.add m1 m2) (G.add m4 r1a)) (G.add r2a ro1))
                       (G.add (G.add m3 m5) r3a))
                (G.add m6 (G.add (G.add r1b r2b) ro2)))
              (G.add r3b ro3) =
            G.add M_all
              (G.add (G.add (G.add r1a r1b) (G.add r2a r2b))
                     (G.add (G.add r3a r3b) (G.add (G.add ro1 ro2) ro3))) := by
          have step1 : G.add (G.add (G.add (G.add m1 m2) (G.add m4 r1a)) (G.add r2a ro1))
                             (G.add (G.add m3 m5) r3a) =
              G.add (G.add (G.add (G.add m1 m2) (G.add m3 m4)) m5)
                    (G.add (G.add r1a r2a) (G.add r3a ro1)) := by
            rw [← G.add_assoc (G.add m1 m2) m4 r1a,
                G.add_assoc (G.add (G.add m1 m2) m4) r1a (G.add r2a ro1),
                ab_add4_rearr G (G.add (G.add m1 m2) m4) (G.add r1a (G.add r2a ro1))
                              (G.add m3 m5) r3a]
            congr 1
            · rw [← G.add_assoc (G.add (G.add m1 m2) m4) m3 m5]
              congr 1
              rw [G.add_assoc (G.add m1 m2) m4 m3, G.add_comm m4 m3]
            · rw [← G.add_assoc r1a r2a ro1,
                  G.add_assoc (G.add r1a r2a) ro1 r3a, G.add_comm ro1 r3a]
          rw [step1]
          rw [ab_add4_rearr G (G.add (G.add (G.add m1 m2) (G.add m3 m4)) m5)
                (G.add (G.add r1a r2a) (G.add r3a ro1))
                m6 (G.add (G.add r1b r2b) ro2)]
          have hM : G.add (G.add (G.add (G.add m1 m2) (G.add m3 m4)) m5) m6 = M_all := by
            dsimp [M_all]
            rw [G.add_assoc]
          rw [hM, G.add_assoc M_all]
          congr 1
          rw [G.add_assoc (G.add (G.add r1a r2a) (G.add r3a ro1)),
              G.add_assoc (G.add r1b r2b) ro2 (G.add r3b ro3)]
          rw [ab_add4_rearr G (G.add r1a r2a) (G.add r3a ro1)
                (G.add r1b r2b) (G.add ro2 (G.add r3b ro3))]
          congr 1
          · exact ab_add4_rearr G r1a r2a r1b r2b
          · rw [G.add_comm ro2 (G.add r3b ro3), G.add_assoc r3b ro3 ro2,
                G.add_comm ro3 ro2,
                ab_add4_rearr G r3a ro1 r3b (G.add ro2 ro3),
                ← G.add_assoc ro1 ro2 ro3]
        change
          G.add
            (G.add
              (G.add m1 (G.add (G.add m2 m3) l1a))
              (G.add (G.add (G.add (G.add m4 m5) (G.add m6 l2a)) (G.add l3a lo1)) l1b))
            (G.add (G.add (G.add l2b l3b) lo2) lo3) =
          G.add
            (G.add
              (G.add (G.add (G.add (G.add m1 m2) (G.add m4 r1a)) (G.add r2a ro1))
                     (G.add (G.add m3 m5) r3a))
              (G.add m6 (G.add (G.add r1b r2b) ro2)))
            (G.add r3b ro3)
        rw [hLHS, hRHS, hc1, hc2, hc3, hobs]

/-! ### Section 3: Pillar 2 — Operator Maurer-Cartan & Constructive HPL -/

private theorem pillar2_pert_iff_mc (C : ChainCpx) (δ : LinMap C.G C.G) :
    IsPerturbation C δ ↔ IsMaurerCartan C δ := by
  dsimp [IsPerturbation, IsMaurerCartan]
  have hexp : linComp (linAdd C.d δ) (linAdd C.d δ) =
      linAdd (linAdd (linComp C.d δ) (linComp δ C.d)) (linComp δ δ) := by
    rw [lin_add_comp, lin_comp_add, lin_comp_add, C.d_sq, lin_zero_add, lin_add_assoc]
  rw [hexp]

private def negPow {G : AbGrp} (P : LinMap G G) : Nat → LinMap G G
  | 0 => linId
  | k + 1 => linNeg (linComp P (negPow P k))

private theorem negPow_zero_of_iter_zero {G : AbGrp} (P : LinMap G G) (n : Nat) :
    negPow P n = linIter P n ∨ negPow P n = linNeg (linIter P n) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
    cases ih with
    | inl h =>
      right
      dsimp [negPow, linIter]
      rw [h]
    | inr h =>
      left
      dsimp [negPow, linIter]
      rw [h, lin_comp_neg, lin_neg_neg]

private theorem neumann_comm {G : AbGrp} (P : LinMap G G) (k : Nat) :
    linComp P (neumannSeries G P k) = linComp (neumannSeries G P k) P := by
  induction k with
  | zero =>
    dsimp [neumannSeries]
    rw [lin_comp_zero, lin_zero_comp]
  | succ m ih =>
    dsimp [neumannSeries]
    rw [lin_comp_sub, lin_sub_comp, lin_comp_id, lin_id_comp,
        lin_comp_assoc, ih, ← lin_comp_assoc]

private theorem neumann_inv_step {G : AbGrp} (P : LinMap G G) (k : Nat) :
    linAdd (neumannSeries G P k) (linComp P (neumannSeries G P k)) =
      linSub linId (negPow P k) := by
  induction k with
  | zero =>
    dsimp [neumannSeries, negPow, linSub]
    rw [lin_comp_zero, lin_zero_add, lin_add_neg_cancel]
  | succ m ih =>
    dsimp [neumannSeries, negPow, linSub] at ih ⊢
    rw [lin_comp_add, lin_comp_neg, lin_comp_id]
    -- Goal: (id + -(P o S_m)) + (P + -(P o (P o S_m))) = id + -(-(P o negPow m))
    rw [lin_neg_neg]
    have h1 : linAdd (linAdd linId (linNeg (linComp P (neumannSeries G P m))))
                     (linAdd P (linNeg (linComp P (linComp P (neumannSeries G P m))))) =
        linAdd linId (linComp P (linAdd linId (linNeg (linAdd (neumannSeries G P m)
                                                              (linComp P (neumannSeries G P m)))))) := by
      rw [lin_comp_add, lin_comp_id, lin_comp_neg, lin_comp_add, lin_neg_add]
      rw [lin_add_assoc linId, ← lin_add_assoc (linNeg (linComp P (neumannSeries G P m))) P,
          lin_add_comm (linNeg (linComp P (neumannSeries G P m))) P,
          lin_add_assoc P (linNeg (linComp P (neumannSeries G P m)))]
    rw [h1, ih, lin_neg_add, lin_neg_neg, ← lin_add_assoc, lin_add_neg_cancel, lin_zero_add]

private theorem neumann_left_inv {G : AbGrp} {P : LinMap G G} {n : Nat}
    (hSmall : linIter P n = linZero) :
    linComp (linAdd linId P) (neumannSeries G P n) = linId := by
  rw [lin_add_comp, lin_id_comp, neumann_inv_step]
  have hnp : negPow P n = linZero := by
    cases negPow_zero_of_iter_zero P n with
    | inl h => rw [h, hSmall]
    | inr h => rw [h, hSmall, lin_neg_zero]
  rw [hnp]
  dsimp [linSub]
  rw [lin_neg_zero, lin_add_zero]

private theorem neumann_right_inv {G : AbGrp} {P : LinMap G G} {n : Nat}
    (hSmall : linIter P n = linZero) :
    linComp (neumannSeries G P n) (linAdd linId P) = linId := by
  calc
    linComp (neumannSeries G P n) (linAdd linId P)
        = linAdd (neumannSeries G P n) (linComp (neumannSeries G P n) P) := by
            rw [lin_comp_add, lin_comp_id]
    _ = linAdd (linComp linId (neumannSeries G P n)) (linComp P (neumannSeries G P n)) := by
            rw [lin_id_comp, neumann_comm]
    _ = linComp (linAdd linId P) (neumannSeries G P n) := (lin_add_comp _ _ _).symm
    _ = linId := neumann_left_inv hSmall

private theorem hpl_sigma_left {M N : ChainCpx} (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat)
    (hSmall : IsSmallPert s δ n) :
    linAdd (hplSigma s δ n) (linComp δ (linComp s.h (hplSigma s δ n))) = δ := by
  dsimp [hplSigma]
  calc
    linAdd (linComp (neumannSeries M.G (linComp δ s.h) n) δ)
           (linComp δ (linComp s.h (linComp (neumannSeries M.G (linComp δ s.h) n) δ)))
        = linAdd (linComp (linComp linId (neumannSeries M.G (linComp δ s.h) n)) δ)
                 (linComp (linComp (linComp δ s.h) (neumannSeries M.G (linComp δ s.h) n)) δ) := by
            simp only [lin_id_comp, lin_comp_assoc]
    _ = linComp (linComp (linAdd linId (linComp δ s.h)) (neumannSeries M.G (linComp δ s.h) n)) δ := by
            rw [← lin_add_comp, ← lin_add_comp]
    _ = δ := by rw [neumann_left_inv hSmall, lin_id_comp]

private theorem hpl_sigma_right {M N : ChainCpx} (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat)
    (hSmall : IsSmallPert s δ n) :
    linAdd (hplSigma s δ n) (linComp (hplSigma s δ n) (linComp s.h δ)) = δ := by
  dsimp [hplSigma]
  calc
    linAdd (linComp (neumannSeries M.G (linComp δ s.h) n) δ)
           (linComp (linComp (neumannSeries M.G (linComp δ s.h) n) δ) (linComp s.h δ))
        = linComp (neumannSeries M.G (linComp δ s.h) n)
                  (linAdd (linComp linId δ) (linComp (linComp δ s.h) δ)) := by
            rw [lin_id_comp, lin_comp_add, lin_comp_assoc (neumannSeries M.G (linComp δ s.h) n),
                lin_comp_assoc δ s.h δ]
    _ = linComp (linComp (neumannSeries M.G (linComp δ s.h) n) (linAdd linId (linComp δ s.h))) δ := by
            rw [← lin_add_comp, lin_comp_assoc]
    _ = δ := by rw [neumann_right_inv hSmall, lin_id_comp]

private theorem hpl_master_commutator {M N : ChainCpx} (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat)
    (hPert : IsPerturbation M δ) (hSmall : IsSmallPert s δ n) :
    linAdd (linComp (hplSigma s δ n) M.d) (linComp M.d (hplSigma s δ n)) =
      linNeg (linComp (hplSigma s δ n) (linComp s.i (linComp s.p (hplSigma s δ n)))) := by
  have hLS : linComp (linAdd linId (linComp δ s.h)) (hplSigma s δ n) = δ := by
    rw [lin_add_comp, lin_id_comp, lin_comp_assoc]
    exact hpl_sigma_left s δ n hSmall
  have hSR : linComp (hplSigma s δ n) (linAdd linId (linComp s.h δ)) = δ := by
    rw [lin_comp_add, lin_comp_id]
    exact hpl_sigma_right s δ n hSmall
  have hMC : linAdd (linComp M.d δ) (linComp δ M.d) = linNeg (linComp δ δ) :=
    lin_eq_neg_of_add_eq_zero ((pillar2_pert_iff_mc M δ).mp hPert)
  have hR_Rinv :
      linComp (linAdd linId (linComp s.h δ)) (linSub linId (linComp s.h (hplSigma s δ n))) = linId := by
    dsimp [linSub]
    simp only [lin_comp_add, lin_add_comp, lin_comp_neg, lin_id_comp, lin_comp_id, lin_comp_assoc]
    rw [lin_add_assoc linId, ← lin_comp_add s.h,
        hpl_sigma_left s δ n hSmall, lin_add_neg_cancel, lin_add_zero]
  have hδRinv : linComp δ (linSub linId (linComp s.h (hplSigma s δ n))) = hplSigma s δ n := by
    dsimp [linSub]
    rw [lin_comp_add, lin_comp_id, lin_comp_neg]
    calc
      linAdd δ (linNeg (linComp δ (linComp s.h (hplSigma s δ n))))
          = linAdd (linAdd (hplSigma s δ n) (linComp δ (linComp s.h (hplSigma s δ n))))
                   (linNeg (linComp δ (linComp s.h (hplSigma s δ n)))) := by
              rw [hpl_sigma_left s δ n hSmall]
      _ = linAdd (hplSigma s δ n)
                 (linAdd (linComp δ (linComp s.h (hplSigma s δ n)))
                         (linNeg (linComp δ (linComp s.h (hplSigma s δ n))))) := lin_add_assoc _ _ _
      _ = hplSigma s δ n := by rw [lin_add_neg_cancel, lin_add_zero]
  have hmid :
      linComp (linAdd linId (linComp δ s.h))
              (linComp (linAdd (linComp (hplSigma s δ n) M.d) (linComp M.d (hplSigma s δ n)))
                       (linAdd linId (linComp s.h δ))) =
        linNeg (linComp δ (linComp s.i (linComp s.p δ))) := by
    have hstep :
        linComp (linAdd linId (linComp δ s.h))
                (linComp (linAdd (linComp (hplSigma s δ n) M.d) (linComp M.d (hplSigma s δ n)))
                         (linAdd linId (linComp s.h δ))) =
        linAdd (linComp (linComp δ M.d) (linAdd linId (linComp s.h δ)))
               (linComp (linAdd linId (linComp δ s.h)) (linComp M.d δ)) := by
      conv => lhs; arg 2; rw [lin_add_comp]
      rw [lin_comp_add]
      congr 1
      · rw [← lin_comp_assoc _ (linComp (hplSigma s δ n) M.d),
            ← lin_comp_assoc _ (hplSigma s δ n) M.d, hLS]
      · rw [lin_comp_assoc M.d (hplSigma s δ n), hSR]
    rw [hstep]
    rw [lin_comp_add, lin_comp_id, lin_add_comp, lin_id_comp]
    rw [lin_add_assoc (linComp δ M.d),
        ← lin_add_assoc (linComp (linComp δ M.d) (linComp s.h δ)),
        lin_add_comm (linComp (linComp δ M.d) (linComp s.h δ)) (linComp M.d δ),
        lin_add_assoc (linComp M.d δ), ← lin_add_assoc (linComp δ M.d)]
    rw [lin_add_comm (linComp δ M.d) (linComp M.d δ), hMC]
    have hbr :
        linAdd (linComp (linComp δ M.d) (linComp s.h δ))
               (linComp (linComp δ s.h) (linComp M.d δ)) =
          linComp δ (linComp (linAdd (linComp M.d s.h) (linComp s.h M.d)) δ) := by
      simp only [lin_add_comp, lin_comp_add, lin_comp_assoc]
    rw [hbr, s.h_homotopy]
    dsimp [linSub]
    simp only [lin_add_comp, lin_comp_add, lin_neg_comp, lin_comp_neg, lin_id_comp, lin_comp_assoc]
    rw [← lin_add_assoc, lin_neg_add_cancel, lin_zero_add]
  have hfull := congrArg
    (fun X => linComp (neumannSeries M.G (linComp δ s.h) n)
                      (linComp X (linSub linId (linComp s.h (hplSigma s δ n))))) hmid
  rw [← lin_comp_assoc (neumannSeries M.G (linComp δ s.h) n) _ _,
      ← lin_comp_assoc (neumannSeries M.G (linComp δ s.h) n) (linAdd linId (linComp δ s.h)),
      neumann_right_inv hSmall, lin_id_comp,
      lin_comp_assoc _ (linAdd linId (linComp s.h δ)), hR_Rinv, lin_comp_id] at hfull
  rw [lin_neg_comp, lin_comp_neg, lin_comp_assoc δ, lin_comp_assoc s.i,
      lin_comp_assoc s.p δ, hδRinv, ← lin_comp_assoc (neumannSeries M.G (linComp δ s.h) n) δ] at hfull
  exact hfull

private theorem pillar2_hpl (M N : ChainCpx) (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat)
    (hPert : IsPerturbation M δ) (hSmall : IsSmallPert s δ n) :
    linComp (hplDiffN s δ n) (hplDiffN s δ n) = linZero ∧
    linComp (linAdd M.d δ) (hplIncl s δ n) = linComp (hplIncl s δ n) (hplDiffN s δ n) ∧
    linComp (hplProj s δ n) (linAdd M.d δ) = linComp (hplDiffN s δ n) (hplProj s δ n) ∧
    linComp (hplProj s δ n) (hplIncl s δ n) = linId ∧
    linAdd (linComp (linAdd M.d δ) (hplHomotopy s δ n))
           (linComp (hplHomotopy s δ n) (linAdd M.d δ)) =
      linSub linId (linComp (hplIncl s δ n) (hplProj s δ n)) ∧
    linComp (hplHomotopy s δ n) (hplHomotopy s δ n) = linZero ∧
    linComp (hplProj s δ n) (hplHomotopy s δ n) = linZero ∧
    linComp (hplHomotopy s δ n) (hplIncl s δ n) = linZero := by
  have hL : linAdd (hplSigma s δ n) (linComp δ (linComp s.h (hplSigma s δ n))) = δ :=
    hpl_sigma_left s δ n hSmall
  have hR : linAdd (hplSigma s δ n) (linComp (hplSigma s δ n) (linComp s.h δ)) = δ :=
    hpl_sigma_right s δ n hSmall
  have hM : linAdd (linComp (hplSigma s δ n) M.d) (linComp M.d (hplSigma s δ n)) =
      linNeg (linComp (hplSigma s δ n) (linComp s.i (linComp s.p (hplSigma s δ n)))) :=
    hpl_master_commutator s δ n hPert hSmall
  have hSubL : linAdd δ (linNeg (linComp δ (linComp s.h (hplSigma s δ n)))) = hplSigma s δ n := by
    conv => lhs; lhs; rw [← hL]
    rw [lin_add_assoc, lin_add_neg_cancel, lin_add_zero]
  have hSubR : linAdd δ (linNeg (linComp (hplSigma s δ n) (linComp s.h δ))) = hplSigma s δ n := by
    conv => lhs; lhs; rw [← hR]
    rw [lin_add_assoc, lin_add_neg_cancel, lin_add_zero]
  have hDh : linComp M.d s.h =
      linAdd (linAdd linId (linNeg (linComp s.i s.p))) (linNeg (linComp s.h M.d)) := by
    have hh := s.h_homotopy
    dsimp [linSub] at hh
    rw [← hh, lin_add_assoc, lin_add_neg_cancel, lin_add_zero]
  have hhD : linComp s.h M.d =
      linAdd (linAdd linId (linNeg (linComp s.i s.p))) (linNeg (linComp M.d s.h)) := by
    have hh := s.h_homotopy
    dsimp [linSub] at hh
    rw [← hh, lin_add_comm (linComp M.d s.h), lin_add_assoc, lin_add_neg_cancel, lin_add_zero]
  -- 1. (d_N')^2 = 0
  have h1 : linComp (hplDiffN s δ n) (hplDiffN s δ n) = linZero := by
    dsimp [hplDiffN]
    simp only [lin_add_comp, lin_comp_add, N.d_sq, lin_zero_add]
    have hA : linComp N.d (linComp s.p (linComp (hplSigma s δ n) s.i)) =
        linComp s.p (linComp (linComp M.d (hplSigma s δ n)) s.i) := by
      rw [← lin_comp_assoc N.d s.p, ← s.p_chain, lin_comp_assoc s.p M.d, ← lin_comp_assoc M.d]
    have hB : linComp (linComp s.p (linComp (hplSigma s δ n) s.i)) N.d =
        linComp s.p (linComp (linComp (hplSigma s δ n) M.d) s.i) := by
      rw [lin_comp_assoc s.p, lin_comp_assoc (hplSigma s δ n) s.i N.d, ← s.i_chain,
          ← lin_comp_assoc (hplSigma s δ n) M.d s.i]
    have hC : linComp (linComp s.p (linComp (hplSigma s δ n) s.i))
                      (linComp s.p (linComp (hplSigma s δ n) s.i)) =
        linComp s.p (linComp (linComp (hplSigma s δ n) (linComp s.i (linComp s.p (hplSigma s δ n)))) s.i) := by
      simp only [lin_comp_assoc]
    rw [hA, hB, hC, ← lin_comp_add s.p, ← lin_comp_add s.p,
        ← lin_add_comp _ _ s.i, ← lin_add_comp _ _ s.i,
        ← lin_add_assoc, hM, lin_neg_add_cancel, lin_zero_comp, lin_comp_zero]
  -- 2. (M.d + δ) o i' = i' o d_N'
  have h2 : linComp (linAdd M.d δ) (hplIncl s δ n) = linComp (hplIncl s δ n) (hplDiffN s δ n) := by
    dsimp [hplIncl, hplDiffN, linSub]
    simp only [lin_comp_add, lin_add_comp, lin_comp_neg, lin_neg_comp, lin_neg_add]
    rw [s.i_chain]
    have hL1 : linComp M.d (linComp s.h (linComp (hplSigma s δ n) s.i)) =
        linComp (linComp M.d s.h) (linComp (hplSigma s δ n) s.i) := (lin_comp_assoc _ _ _).symm
    have hL2 : linComp δ (linComp s.h (linComp (hplSigma s δ n) s.i)) =
        linComp (linComp δ (linComp s.h (hplSigma s δ n))) s.i := by simp only [lin_comp_assoc]
    rw [hL1, hDh, hL2]
    simp only [lin_add_comp, lin_neg_comp, lin_id_comp, lin_neg_add, lin_neg_neg]
    have hδS : linAdd (linComp δ s.i) (linNeg (linComp (linComp δ (linComp s.h (hplSigma s δ n))) s.i)) =
        linComp (hplSigma s δ n) s.i := by
      rw [← lin_neg_comp, ← lin_add_comp, hSubL]
    have hLHS :
        linAdd (linAdd (linComp s.i N.d) (linComp δ s.i))
               (linAdd (linAdd (linAdd (linNeg (linComp (hplSigma s δ n) s.i))
                                       (linComp (linComp s.i s.p) (linComp (hplSigma s δ n) s.i)))
                               (linComp (linComp s.h M.d) (linComp (hplSigma s δ n) s.i)))
                       (linNeg (linComp (linComp δ (linComp s.h (hplSigma s δ n))) s.i))) =
        linAdd (linAdd (linComp s.i N.d)
                       (linComp s.i (linComp s.p (linComp (hplSigma s δ n) s.i))))
               (linComp s.h (linComp M.d (linComp (hplSigma s δ n) s.i))) := by
      rw [lin_add_assoc (linComp s.i N.d),
          lin_add_comm _ (linNeg (linComp (linComp δ (linComp s.h (hplSigma s δ n))) s.i)),
          ← lin_add_assoc (linComp δ s.i), hδS,
          ← lin_add_assoc (linComp (hplSigma s δ n) s.i),
          ← lin_add_assoc (linComp (hplSigma s δ n) s.i),
          lin_add_neg_cancel, lin_zero_add, ← lin_add_assoc,
          lin_comp_assoc s.i s.p, lin_comp_assoc s.h M.d]
    rw [hLHS]
    have hcomm :
        linAdd (linComp (hplSigma s δ n) M.d)
               (linComp (hplSigma s δ n) (linComp s.i (linComp s.p (hplSigma s δ n)))) =
          linNeg (linComp M.d (hplSigma s δ n)) := by
      have h0 := congrArg (fun X => linAdd X (linComp (hplSigma s δ n) (linComp s.i (linComp s.p (hplSigma s δ n))))) hM
      rw [lin_neg_add_cancel, lin_add_assoc, lin_add_comm (linComp M.d (hplSigma s δ n)),
          ← lin_add_assoc] at h0
      exact lin_eq_neg_of_add_eq_zero h0
    have hRHS :
        linAdd (linNeg (linComp (linComp s.h (linComp (hplSigma s δ n) s.i)) N.d))
               (linNeg (linComp (linComp s.h (linComp (hplSigma s δ n) s.i))
                                (linComp s.p (linComp (hplSigma s δ n) s.i)))) =
        linComp s.h (linComp M.d (linComp (hplSigma s δ n) s.i)) := by
      rw [← lin_neg_add]
      have hA : linComp (linComp s.h (linComp (hplSigma s δ n) s.i)) N.d =
          linComp s.h (linComp (linComp (hplSigma s δ n) M.d) s.i) := by
        rw [lin_comp_assoc s.h, lin_comp_assoc (hplSigma s δ n) s.i N.d, ← s.i_chain,
            ← lin_comp_assoc (hplSigma s δ n) M.d s.i]
      have hB : linComp (linComp s.h (linComp (hplSigma s δ n) s.i))
                        (linComp s.p (linComp (hplSigma s δ n) s.i)) =
          linComp s.h (linComp (linComp (hplSigma s δ n) (linComp s.i (linComp s.p (hplSigma s δ n)))) s.i) := by
        simp only [lin_comp_assoc]
      rw [hA, hB, ← lin_comp_add s.h, ← lin_add_comp _ _ s.i, hcomm,
          lin_neg_comp, lin_comp_neg, lin_neg_neg, lin_comp_assoc M.d]
    conv => rhs; rw [lin_add_assoc (linComp s.i N.d),
        ← lin_add_assoc (linNeg (linComp (linComp s.h (linComp (hplSigma s δ n) s.i)) N.d)),
        lin_add_comm (linNeg (linComp (linComp s.h (linComp (hplSigma s δ n) s.i)) N.d))
                     (linComp s.i (linComp s.p (linComp (hplSigma s δ n) s.i))),
        lin_add_assoc (linComp s.i (linComp s.p (linComp (hplSigma s δ n) s.i))),
        ← lin_add_assoc (linComp s.i N.d)]
    rw [hRHS]
  -- 3. p' o (M.d + δ) = d_N' o p'
  have h3 : linComp (hplProj s δ n) (linAdd M.d δ) = linComp (hplDiffN s δ n) (hplProj s δ n) := by
    dsimp [hplProj, hplDiffN, linSub]
    simp only [lin_comp_add, lin_add_comp, lin_comp_neg, lin_neg_comp, lin_neg_add]
    rw [s.p_chain]
    have hL1 : linComp (linComp s.p (linComp (hplSigma s δ n) s.h)) M.d =
        linComp s.p (linComp (hplSigma s δ n) (linComp s.h M.d)) := by simp only [lin_comp_assoc]
    have hL2 : linComp (linComp s.p (linComp (hplSigma s δ n) s.h)) δ =
        linComp s.p (linComp (hplSigma s δ n) (linComp s.h δ)) := by simp only [lin_comp_assoc]
    rw [hL1, hhD, hL2]
    simp only [lin_comp_add, lin_comp_neg, lin_comp_id, lin_neg_add, lin_neg_neg]
    rw [lin_add_assoc (linComp N.d s.p),
        ← lin_add_assoc (linAdd (linAdd (linNeg (linComp s.p (hplSigma s δ n)))
                                        (linComp s.p (linComp (hplSigma s δ n) (linComp s.i s.p))))
                                (linComp s.p (linComp (hplSigma s δ n) (linComp M.d s.h)))),
        lin_add_comm (linAdd (linAdd (linNeg (linComp s.p (hplSigma s δ n)))
                                     (linComp s.p (linComp (hplSigma s δ n) (linComp s.i s.p))))
                             (linComp s.p (linComp (hplSigma s δ n) (linComp M.d s.h))))
                     (linComp s.p δ),
        lin_add_assoc (linComp s.p δ),
        ← lin_add_assoc (linComp N.d s.p)]
    have hpS : linAdd (linComp s.p δ)
                      (linNeg (linComp s.p (linComp (hplSigma s δ n) (linComp s.h δ)))) =
        linComp s.p (hplSigma s δ n) := by
      rw [← lin_comp_neg s.p, ← lin_comp_add s.p, hSubR]
    have hLHS :
        linAdd (linAdd (linComp N.d s.p) (linComp s.p δ))
               (linAdd (linAdd (linAdd (linNeg (linComp s.p (hplSigma s δ n)))
                                       (linComp s.p (linComp (hplSigma s δ n) (linComp s.i s.p))))
                               (linComp s.p (linComp (hplSigma s δ n) (linComp M.d s.h))))
                       (linNeg (linComp s.p (linComp (hplSigma s δ n) (linComp s.h δ))))) =
        linAdd (linAdd (linComp N.d s.p)
                       (linComp (linComp s.p (linComp (hplSigma s δ n) s.i)) s.p))
               (linComp s.p (linComp (hplSigma s δ n) (linComp M.d s.h))) := by
      rw [lin_add_assoc (linComp N.d s.p),
          lin_add_comm _ (linNeg (linComp s.p (linComp (hplSigma s δ n) (linComp s.h δ)))),
          ← lin_add_assoc (linComp s.p δ), hpS,
          ← lin_add_assoc (linComp s.p (hplSigma s δ n)),
          ← lin_add_assoc (linComp s.p (hplSigma s δ n)),
          lin_add_neg_cancel, lin_zero_add, ← lin_add_assoc]
      simp only [lin_comp_assoc]
    rw [hLHS]
    have hcomm :
        linAdd (linComp M.d (hplSigma s δ n))
               (linComp (hplSigma s δ n) (linComp s.i (linComp s.p (hplSigma s δ n)))) =
          linNeg (linComp (hplSigma s δ n) M.d) := by
      have h0 := congrArg (fun X => linAdd X (linComp (hplSigma s δ n) (linComp s.i (linComp s.p (hplSigma s δ n))))) hM
      rw [lin_neg_add_cancel, lin_add_assoc, lin_add_comm] at h0
      exact lin_eq_neg_of_add_eq_zero h0
    have hRHS :
        linAdd (linNeg (linComp N.d (linComp s.p (linComp (hplSigma s δ n) s.h))))
               (linNeg (linComp (linComp s.p (linComp (hplSigma s δ n) s.i))
                                (linComp s.p (linComp (hplSigma s δ n) s.h)))) =
        linComp s.p (linComp (hplSigma s δ n) (linComp M.d s.h)) := by
      rw [← lin_neg_add]
      have hA : linComp N.d (linComp s.p (linComp (hplSigma s δ n) s.h)) =
          linComp s.p (linComp (linComp M.d (hplSigma s δ n)) s.h) := by
        rw [← lin_comp_assoc N.d s.p, ← s.p_chain, lin_comp_assoc s.p M.d, ← lin_comp_assoc M.d]
      have hB : linComp (linComp s.p (linComp (hplSigma s δ n) s.i))
                        (linComp s.p (linComp (hplSigma s δ n) s.h)) =
          linComp s.p (linComp (linComp (hplSigma s δ n) (linComp s.i (linComp s.p (hplSigma s δ n)))) s.h) := by
        simp only [lin_comp_assoc]
      rw [hA, hB, ← lin_comp_add s.p, ← lin_add_comp _ _ s.h, hcomm,
          lin_neg_comp, lin_comp_neg, lin_neg_neg, lin_comp_assoc (hplSigma s δ n) M.d s.h]
    rw [hRHS]
  -- 4. p' o i' = id_N
  have h4 : linComp (hplProj s δ n) (hplIncl s δ n) = linId := by
    dsimp [hplProj, hplIncl, linSub]
    simp only [lin_comp_add, lin_add_comp, lin_comp_neg, lin_neg_comp, s.pi_id]
    have ha : linComp s.p (linComp s.h (linComp (hplSigma s δ n) s.i)) = linZero := by
      rw [← lin_comp_assoc s.p s.h, s.ph_zero, lin_zero_comp]
    have hb : linComp (linComp s.p (linComp (hplSigma s δ n) s.h)) s.i = linZero := by
      rw [lin_comp_assoc s.p, lin_comp_assoc (hplSigma s δ n) s.h s.i, s.hi_zero,
          lin_comp_zero, lin_comp_zero]
    have hc : linComp (linComp s.p (linComp (hplSigma s δ n) s.h))
                      (linComp s.h (linComp (hplSigma s δ n) s.i)) = linZero := by
      rw [lin_comp_assoc s.p, lin_comp_assoc (hplSigma s δ n) s.h,
          ← lin_comp_assoc s.h s.h, s.hh_zero, lin_zero_comp, lin_comp_zero, lin_comp_zero]
    rw [ha, hb, hc]
    simp only [lin_neg_zero, lin_add_zero]
  -- 6, 7, 8: side conditions
  have h6 : linComp (hplHomotopy s δ n) (hplHomotopy s δ n) = linZero := by
    dsimp [hplHomotopy, linSub]
    simp only [lin_comp_add, lin_add_comp, lin_comp_neg, lin_neg_comp, s.hh_zero]
    have ha : linComp s.h (linComp s.h (linComp (hplSigma s δ n) s.h)) = linZero := by
      rw [← lin_comp_assoc s.h s.h, s.hh_zero, lin_zero_comp]
    have hb : linComp (linComp s.h (linComp (hplSigma s δ n) s.h)) s.h = linZero := by
      rw [lin_comp_assoc s.h, lin_comp_assoc (hplSigma s δ n) s.h s.h, s.hh_zero,
          lin_comp_zero, lin_comp_zero]
    have hc : linComp (linComp s.h (linComp (hplSigma s δ n) s.h))
                      (linComp s.h (linComp (hplSigma s δ n) s.h)) = linZero := by
      rw [lin_comp_assoc s.h, lin_comp_assoc (hplSigma s δ n) s.h,
          ← lin_comp_assoc s.h s.h, s.hh_zero, lin_zero_comp, lin_comp_zero, lin_comp_zero]
    rw [ha, hb, hc]
    simp only [lin_neg_zero, lin_add_zero]
  have h7 : linComp (hplProj s δ n) (hplHomotopy s δ n) = linZero := by
    dsimp [hplProj, hplHomotopy, linSub]
    simp only [lin_comp_add, lin_add_comp, lin_comp_neg, lin_neg_comp, s.ph_zero]
    have ha : linComp s.p (linComp s.h (linComp (hplSigma s δ n) s.h)) = linZero := by
      rw [← lin_comp_assoc s.p s.h, s.ph_zero, lin_zero_comp]
    have hb : linComp (linComp s.p (linComp (hplSigma s δ n) s.h)) s.h = linZero := by
      rw [lin_comp_assoc s.p, lin_comp_assoc (hplSigma s δ n) s.h s.h, s.hh_zero,
          lin_comp_zero, lin_comp_zero]
    have hc : linComp (linComp s.p (linComp (hplSigma s δ n) s.h))
                      (linComp s.h (linComp (hplSigma s δ n) s.h)) = linZero := by
      rw [lin_comp_assoc s.p, lin_comp_assoc (hplSigma s δ n) s.h,
          ← lin_comp_assoc s.h s.h, s.hh_zero, lin_zero_comp, lin_comp_zero, lin_comp_zero]
    rw [ha, hb, hc]
    simp only [lin_neg_zero, lin_add_zero]
  have h8 : linComp (hplHomotopy s δ n) (hplIncl s δ n) = linZero := by
    dsimp [hplHomotopy, hplIncl, linSub]
    simp only [lin_comp_add, lin_add_comp, lin_comp_neg, lin_neg_comp, s.hi_zero]
    have ha : linComp s.h (linComp s.h (linComp (hplSigma s δ n) s.i)) = linZero := by
      rw [← lin_comp_assoc s.h s.h, s.hh_zero, lin_zero_comp]
    have hb : linComp (linComp s.h (linComp (hplSigma s δ n) s.h)) s.i = linZero := by
      rw [lin_comp_assoc s.h, lin_comp_assoc (hplSigma s δ n) s.h s.i, s.hi_zero,
          lin_comp_zero, lin_comp_zero]
    have hc : linComp (linComp s.h (linComp (hplSigma s δ n) s.h))
                      (linComp s.h (linComp (hplSigma s δ n) s.i)) = linZero := by
      rw [lin_comp_assoc s.h, lin_comp_assoc (hplSigma s δ n) s.h,
          ← lin_comp_assoc s.h s.h, s.hh_zero, lin_zero_comp, lin_comp_zero, lin_comp_zero]
    rw [ha, hb, hc]
    simp only [lin_neg_zero, lin_add_zero]
  -- 5. (M.d + δ) h' + h' (M.d + δ) = id - i' p'
  have h5 : linAdd (linComp (linAdd M.d δ) (hplHomotopy s δ n))
                   (linComp (hplHomotopy s δ n) (linAdd M.d δ)) =
      linSub linId (linComp (hplIncl s δ n) (hplProj s δ n)) := by
    dsimp [hplHomotopy, hplIncl, hplProj, linSub]
    have hL1 : linComp (linAdd M.d δ) (linAdd s.h (linNeg (linComp s.h (linComp (hplSigma s δ n) s.h)))) =
        linAdd (linComp M.d s.h)
               (linAdd (linComp s.i (linComp s.p (linComp (hplSigma s δ n) s.h)))
                       (linComp s.h (linComp M.d (linComp (hplSigma s δ n) s.h)))) := by
      simp only [lin_comp_add, lin_add_comp, lin_comp_neg, lin_neg_add]
      have ha : linComp M.d (linComp s.h (linComp (hplSigma s δ n) s.h)) =
          linComp (linComp M.d s.h) (linComp (hplSigma s δ n) s.h) := (lin_comp_assoc _ _ _).symm
      have hb : linComp δ (linComp s.h (linComp (hplSigma s δ n) s.h)) =
          linComp (linComp δ (linComp s.h (hplSigma s δ n))) s.h := by simp only [lin_comp_assoc]
      rw [ha, hb]
      conv => lhs; arg 2; rw [hDh]
      simp only [lin_add_comp, lin_neg_comp, lin_id_comp, lin_neg_add, lin_neg_neg]
      have hδh : linAdd (linComp δ s.h) (linNeg (linComp (linComp δ (linComp s.h (hplSigma s δ n))) s.h)) =
          linComp (hplSigma s δ n) s.h := by
        rw [← lin_neg_comp, ← lin_add_comp, hSubL]
      rw [lin_add_assoc (linComp M.d s.h),
          lin_add_comm _ (linNeg (linComp (linComp δ (linComp s.h (hplSigma s δ n))) s.h)),
          ← lin_add_assoc (linComp δ s.h), hδh,
          ← lin_add_assoc (linComp (hplSigma s δ n) s.h),
          ← lin_add_assoc (linComp (hplSigma s δ n) s.h),
          lin_add_neg_cancel, lin_zero_add,
          lin_comp_assoc s.i s.p, lin_comp_assoc s.h M.d]
    have hL2 : linComp (linAdd s.h (linNeg (linComp s.h (linComp (hplSigma s δ n) s.h)))) (linAdd M.d δ) =
        linAdd (linComp s.h M.d)
               (linAdd (linComp s.h (linComp (hplSigma s δ n) (linComp s.i s.p)))
                       (linComp s.h (linComp (hplSigma s δ n) (linComp M.d s.h)))) := by
      simp only [lin_comp_add, lin_add_comp, lin_neg_comp]
      have ha : linComp (linComp s.h (linComp (hplSigma s δ n) s.h)) M.d =
          linComp s.h (linComp (hplSigma s δ n) (linComp s.h M.d)) := by simp only [lin_comp_assoc]
      have hb : linComp (linComp s.h (linComp (hplSigma s δ n) s.h)) δ =
          linComp s.h (linComp (hplSigma s δ n) (linComp s.h δ)) := by simp only [lin_comp_assoc]
      rw [ha, hb]
      conv => lhs; arg 1; arg 2; rw [hhD]
      simp only [lin_comp_add, lin_comp_neg, lin_comp_id, lin_neg_add, lin_neg_neg]
      rw [lin_add_assoc (linComp s.h M.d),
          ← lin_add_assoc (linAdd (linAdd (linNeg (linComp s.h (hplSigma s δ n)))
                                          (linComp s.h (linComp (hplSigma s δ n) (linComp s.i s.p))))
                                  (linComp s.h (linComp (hplSigma s δ n) (linComp M.d s.h)))),
          lin_add_comm (linAdd (linAdd (linNeg (linComp s.h (hplSigma s δ n)))
                                       (linComp s.h (linComp (hplSigma s δ n) (linComp s.i s.p))))
                               (linComp s.h (linComp (hplSigma s δ n) (linComp M.d s.h))))
                       (linComp s.h δ),
          lin_add_assoc (linComp s.h δ),
          ← lin_add_assoc (linComp s.h M.d)]
      have hhδ : linAdd (linComp s.h δ)
                        (linNeg (linComp s.h (linComp (hplSigma s δ n) (linComp s.h δ)))) =
          linComp s.h (hplSigma s δ n) := by
        rw [← lin_comp_neg s.h, ← lin_comp_add s.h, hSubR]
      rw [lin_add_assoc (linComp s.h M.d),
          lin_add_comm _ (linNeg (linComp s.h (linComp (hplSigma s δ n) (linComp s.h δ)))),
          ← lin_add_assoc (linComp s.h δ), hhδ,
          ← lin_add_assoc (linComp s.h (hplSigma s δ n)),
          ← lin_add_assoc (linComp s.h (hplSigma s δ n)),
          lin_add_neg_cancel, lin_zero_add]
    rw [hL1, hL2]
    let u1 := linComp M.d s.h
    let u2 := linComp s.h M.d
    let v1 := linComp s.i (linComp s.p (linComp (hplSigma s δ n) s.h))
    let v2 := linComp s.h (linComp (hplSigma s δ n) (linComp s.i s.p))
    let w1 := linComp s.h (linComp M.d (linComp (hplSigma s δ n) s.h))
    let w2 := linComp s.h (linComp (hplSigma s δ n) (linComp M.d s.h))
    have hrearr :
        linAdd (linAdd u1 (linAdd v1 w1)) (linAdd u2 (linAdd v2 w2)) =
        linAdd (linAdd (linAdd (linAdd u1 u2) v1) v2) (linAdd w1 w2) := by
      rw [← lin_add_assoc u1 v1 w1, ← lin_add_assoc u2 v2 w2,
          lin_add_assoc (linAdd u1 v1) w1,
          ← lin_add_assoc w1 (linAdd u2 v2) w2,
          lin_add_comm w1 (linAdd u2 v2),
          lin_add_assoc (linAdd u2 v2) w1 w2,
          ← lin_add_assoc (linAdd u1 v1) (linAdd u2 v2)]
      congr 1
      rw [← lin_add_assoc (linAdd u1 v1) u2 v2]
      congr 1
      rw [lin_add_assoc u1 v1 u2, lin_add_comm v1 u2, ← lin_add_assoc u1 u2 v1]
    rw [hrearr]
    have hu : linAdd u1 u2 = linAdd linId (linNeg (linComp s.i s.p)) := s.h_homotopy
    have hw : linAdd w1 w2 =
        linNeg (linComp s.h (linComp (hplSigma s δ n) (linComp s.i (linComp s.p (linComp (hplSigma s δ n) s.h))))) := by
      dsimp [w1, w2]
      rw [← lin_comp_add s.h, ← lin_comp_assoc M.d (hplSigma s δ n) s.h,
          ← lin_comp_assoc (hplSigma s δ n) M.d s.h,
          ← lin_add_comp _ _ s.h,
          lin_add_comm (linComp M.d (hplSigma s δ n)) (linComp (hplSigma s δ n) M.d),
          hM, lin_neg_comp, lin_comp_neg]
      simp only [lin_comp_assoc]
    rw [hu, hw]
    -- Match RHS
    simp only [lin_comp_add, lin_add_comp, lin_comp_neg, lin_neg_comp, lin_neg_add, lin_neg_neg, lin_comp_assoc]
    dsimp [v1, v2]
    rw [lin_add_assoc (linAdd linId (linNeg (linComp s.i s.p)))
                      (linComp s.i (linComp s.p (linComp (hplSigma s δ n) s.h)))
                      (linComp s.h (linComp (hplSigma s δ n) (linComp s.i s.p))),
        lin_add_comm (linComp s.i (linComp s.p (linComp (hplSigma s δ n) s.h)))
                     (linComp s.h (linComp (hplSigma s δ n) (linComp s.i s.p))),
        lin_add_assoc (linAdd linId (linNeg (linComp s.i s.p))),
        lin_add_assoc linId (linNeg (linComp s.i s.p)),
        ← lin_add_assoc (linNeg (linComp s.i s.p)),
        ← lin_add_assoc (linNeg (linComp s.i s.p)),
        lin_add_assoc (linAdd (linNeg (linComp s.i s.p)) (linComp s.h (linComp (hplSigma s δ n) (linComp s.i s.p)))),
        lin_add_comm (linComp s.i (linComp s.p (linComp (hplSigma s δ n) s.h))),
        ← lin_add_assoc (linAdd (linNeg (linComp s.i s.p)) (linComp s.h (linComp (hplSigma s δ n) (linComp s.i s.p)))),
        lin_add_assoc (linNeg (linComp s.i s.p)),
        lin_add_assoc (linNeg (linComp s.i s.p))]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ### Section 4: Pillar 3 — Categorical Bridge on `C[t]/(t^3)` -/

private theorem pillar3_trunc3_pert_iff (C : ChainCpx) (δ₁ δ₂ : LinMap C.G C.G) :
    IsPerturbation (trunc3Cpx C) (trunc3PertOp C δ₁ δ₂) ↔
      linAdd (linComp C.d δ₁) (linComp δ₁ C.d) = linZero ∧
      linAdd (linAdd (linComp C.d δ₂) (linComp δ₂ C.d)) (linComp δ₁ δ₁) = linZero := by
  refine (pillar2_pert_iff_mc (trunc3Cpx C) (trunc3PertOp C δ₁ δ₂)).trans ?_
  dsimp [IsMaurerCartan]
  constructor
  · intro h
    have hpt : ∀ p : C.G.Carrier × C.G.Carrier × C.G.Carrier,
        (linAdd (linAdd (linComp (trunc3Cpx C).d (trunc3PertOp C δ₁ δ₂))
                        (linComp (trunc3PertOp C δ₁ δ₂) (trunc3Cpx C).d))
                (linComp (trunc3PertOp C δ₁ δ₂) (trunc3PertOp C δ₁ δ₂))).toFun p =
          (C.G.zero, C.G.zero, C.G.zero) :=
      fun p => congrArg (fun f : LinMap (trunc3AbGrp C.G) (trunc3AbGrp C.G) => f.toFun p) h
    constructor
    · apply lin_ext
      intro x
      have hx := congrArg (fun p => p.2.1) (hpt (x, C.G.zero, C.G.zero))
      dsimp [linAdd, linComp, trunc3Cpx, trunc3LiftMap, trunc3PertOp, trunc3AbGrp, linZero] at hx ⊢
      rw [lin_map_zero δ₁, C.G.add_zero] at hx
      exact hx
    · apply lin_ext
      intro x
      have hx := congrArg (fun p => p.2.2) (hpt (x, C.G.zero, C.G.zero))
      dsimp [linAdd, linComp, trunc3Cpx, trunc3LiftMap, trunc3PertOp, trunc3AbGrp, linZero] at hx ⊢
      rw [lin_map_zero δ₁, lin_map_zero δ₂, lin_map_zero C.d, lin_map_zero δ₁,
          C.G.zero_add, C.G.zero_add, C.G.add_zero] at hx
      exact hx
  · rintro ⟨h1, h2⟩
    have h1pt : ∀ x, C.G.add (C.d.toFun (δ₁.toFun x)) (δ₁.toFun (C.d.toFun x)) = C.G.zero :=
      fun x => congrArg (fun f : LinMap C.G C.G => f.toFun x) h1
    have h2pt : ∀ x, C.G.add (C.G.add (C.d.toFun (δ₂.toFun x)) (δ₂.toFun (C.d.toFun x)))
                              (δ₁.toFun (δ₁.toFun x)) = C.G.zero :=
      fun x => congrArg (fun f : LinMap C.G C.G => f.toFun x) h2
    apply lin_ext
    rintro ⟨x₀, x₁, x₂⟩
    dsimp [linAdd, linComp, trunc3Cpx, trunc3LiftMap, trunc3PertOp, trunc3AbGrp, linZero]
    rw [lin_map_zero C.d, lin_map_zero δ₁, lin_map_zero δ₂, C.d.map_add,
        C.G.zero_add, C.G.zero_add, C.G.add_zero, C.G.add_zero, h1pt x₀]
    congr 1
    congr 1
    -- Goal: ((d(δ₁ x₁) + d(δ₂ x₀)) + (δ₁(d x₁) + δ₂(d x₀))) + δ₁(δ₁ x₀) = 0
    rw [ab_add4_rearr C.G (C.d.toFun (δ₁.toFun x₁)) (C.d.toFun (δ₂.toFun x₀))
                          (δ₁.toFun (C.d.toFun x₁)) (δ₂.toFun (C.d.toFun x₀)),
        h1pt x₁, C.G.zero_add, h2pt x₀]

private theorem pillar3_trunc3_unconditionally_small (M N : ChainCpx) (s : SDR M N)
    (δ₁ δ₂ : LinMap M.G M.G) :
    IsSmallPert (trunc3SDR s) (trunc3PertOp M δ₁ δ₂) 3 := by
  dsimp [IsSmallPert, linIter]
  apply lin_ext
  rintro ⟨x₀, x₁, x₂⟩
  dsimp [linComp, linId, linZero, trunc3SDR, trunc3LiftMap, trunc3PertOp, trunc3AbGrp]
  simp only [lin_map_zero]
  rw [M.G.zero_add]; rfl

/-! ### Section 5: Pillar 4 — Examples of obstructions and transfer -/

private theorem pillar4_obs_firstOrder : IsFirstOrderDef obsAlg obsMu1 := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
  dsimp [dualMul, obsAlg, obsMu1, int2AbGrp]
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]

private theorem pillar4_obs_not_gaugeTrivial :
    ¬ ∃ f : LinMap int2AbGrp int2AbGrp, IsGaugeEquiv obsAlg obsAlg.mul obsMu1 f := by
  rintro ⟨f, hG⟩
  have h := (pillar1_gaugeEquiv_iff obsAlg obsAlg.mul obsMu1 f).mp hG (0, 1) (0, 1)
  have hf0 : f.toFun obsAlg.G.zero = obsAlg.G.zero := lin_map_zero f
  dsimp [obsAlg, obsMu1, hochDelta1, AbGrp.sub, int2AbGrp] at h hf0
  rw [hf0] at h
  have h1 := congrArg Prod.fst h
  dsimp at h1
  omega

private theorem pillar4_obs_no_secondOrder :
    ¬ ∃ μ₂ : BilinMap int2AbGrp int2AbGrp int2AbGrp, IsSecondOrderDef obsAlg obsMu1 μ₂ := by
  rintro ⟨μ₂, hDef⟩
  have hObs := ((pillar1_secondOrderDef_iff obsAlg obsMu1 μ₂).mp hDef).2 (1, 0) (0, 1) (0, 1)
  have hz1 : μ₂.toFun int2AbGrp.zero (0, 1) = int2AbGrp.zero := bilin_map_zero_left μ₂ (0, 1)
  have hz2 : μ₂.toFun (1, 0) int2AbGrp.zero = int2AbGrp.zero := bilin_map_zero_right μ₂ (1, 0)
  dsimp [obsAlg, obsMu1, gerstObstruction, hochDelta2, AbGrp.sub, int2AbGrp] at hObs hz1 hz2
  rw [hz1, hz2] at hObs
  have h1 := congrArg Prod.fst hObs
  dsimp at h1
  omega

private theorem pillar4_sep_big_is_pert : IsPerturbation sepCpxM sepDeltaBig := by
  exact sepCpxMBig.d_sq

private theorem sepDeltaBig_h_iter (n : Nat) (hn : 0 < n) :
    (linIter (linComp sepDeltaBig sepSDR.h) n).toFun ((0 : Int), (1 : Int), (0 : Int)) =
      ((0 : Int), (1 : Int), (0 : Int)) ∨
    (linIter (linComp sepDeltaBig sepSDR.h) n).toFun ((0 : Int), (1 : Int), (0 : Int)) =
      ((0 : Int), (-1 : Int), (0 : Int)) := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero => exact Or.inr rfl
    | succ m =>
      cases ih (Nat.succ_pos m) with
      | inl h =>
        right
        change sepDeltaBig.toFun (sepSDR.h.toFun
          ((linIter (linComp sepDeltaBig sepSDR.h) (m + 1)).toFun ((0 : Int), (1 : Int), (0 : Int)))) = _
        rw [h]; rfl
      | inr h =>
        left
        change sepDeltaBig.toFun (sepSDR.h.toFun
          ((linIter (linComp sepDeltaBig sepSDR.h) (m + 1)).toFun ((0 : Int), (1 : Int), (0 : Int)))) = _
        rw [h]; rfl

private theorem pillar4_sep_big_not_small (n : Nat) (hn : 0 < n) :
    ¬ IsSmallPert sepSDR sepDeltaBig n := by
  intro hSmall
  have h1 : (linIter (linComp sepDeltaBig sepSDR.h) n).toFun ((0 : Int), (1 : Int), (0 : Int)) =
      ((0 : Int), (0 : Int), (0 : Int)) :=
    congrArg (fun f : LinMap sepCpxM.G sepCpxM.G =>
      f.toFun ((0 : Int), (1 : Int), (0 : Int))) hSmall
  cases sepDeltaBig_h_iter n hn with
  | inl hp =>
    have h2 : ((0 : Int), (1 : Int), (0 : Int)) = ((0 : Int), (0 : Int), (0 : Int)) := hp.symm.trans h1
    exact absurd (congrArg (fun p : Int × Int × Int => p.2.1) h2) (by decide)
  | inr hm =>
    have h2 : ((0 : Int), (-1 : Int), (0 : Int)) = ((0 : Int), (0 : Int), (0 : Int)) := hm.symm.trans h1
    exact absurd (congrArg (fun p : Int × Int × Int => p.2.1) h2) (by decide)

private def asInt (x : sepCpxN.G.Carrier) : Int := x

private theorem sep_p_int_mul (f : LinMap sepCpxMBig.G sepCpxN.G)
    (u : Int) (x : Int × Int × Int) :
    asInt (f.toFun (u * x.1, u * x.2.1, u * x.2.2)) = u * asInt (f.toFun x) := by
  have hnat : ∀ (k : Nat),
      asInt (f.toFun ((k : Int) * x.1, (k : Int) * x.2.1, (k : Int) * x.2.2)) =
        (k : Int) * asInt (f.toFun x) := by
    intro k
    induction k with
    | zero =>
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      rw [h0, Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul]
      exact lin_map_zero f
    | succ m ih =>
      have hs : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hs, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
          Int.one_mul, Int.one_mul, Int.one_mul, Int.one_mul]
      have hadd := f.map_add ((m : Int) * x.1, (m : Int) * x.2.1, (m : Int) * x.2.2) x
      change asInt (f.toFun ((m : Int) * x.1 + x.1, (m : Int) * x.2.1 + x.2.1, (m : Int) * x.2.2 + x.2.2)) =
             asInt (f.toFun ((m : Int) * x.1, (m : Int) * x.2.1, (m : Int) * x.2.2)) + asInt (f.toFun x) at hadd
      rw [hadd, ih]
  cases u with
  | ofNat k => exact hnat k
  | negSucc k =>
    have hns : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
    rw [hns, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]
    have hneg := lin_map_neg f (((k + 1 : Nat) : Int) * x.1, ((k + 1 : Nat) : Int) * x.2.1,
                                ((k + 1 : Nat) : Int) * x.2.2)
    change asInt (f.toFun (-(((k + 1 : Nat) : Int) * x.1), -(((k + 1 : Nat) : Int) * x.2.1),
                     -(((k + 1 : Nat) : Int) * x.2.2))) =
           -asInt (f.toFun (((k + 1 : Nat) : Int) * x.1, ((k + 1 : Nat) : Int) * x.2.1,
                      ((k + 1 : Nat) : Int) * x.2.2)) at hneg
    rw [hneg, hnat (k + 1)]

private theorem pillar4_sep_big_no_sdr : ¬ Nonempty (SDR sepCpxMBig sepCpxN) := by
  rintro ⟨s⟩
  have hd0 : sepCpxMBig.d = linZero := by
    apply lin_ext
    rintro ⟨a, b, c⟩
    dsimp [sepCpxMBig, linAdd, sepCpxM, sepDeltaBig, int3AbGrp, linZero]
    have ha : a + -a = 0 := by omega
    rw [ha]
  have hip : linComp s.i s.p = linId := by
    have hh := s.h_homotopy
    rw [hd0, lin_zero_comp, lin_comp_zero, lin_zero_add] at hh
    exact ((ab_sub_eq_zero_iff (AbGrp.mk (LinMap sepCpxMBig.G sepCpxMBig.G)
      linZero linAdd linNeg lin_add_assoc lin_zero_add lin_add_zero lin_add_comm
      lin_neg_add_cancel) linId (linComp s.i s.p)).mp hh.symm).symm
  let e1 : Int × Int × Int := (1, 0, 0)
  let e2 : Int × Int × Int := (0, 1, 0)
  let u : Int := s.p.toFun e1
  let v : Int := s.p.toFun e2
  let w : Int × Int × Int := (v, -u, 0)
  have hw_eq : (w : sepCpxMBig.G.Carrier) =
      sepCpxMBig.G.add (v * e1.1, v * e1.2.1, v * e1.2.2)
                       ((-u) * e2.1, (-u) * e2.2.1, (-u) * e2.2.2) := by
    change (v, -u, 0) = (v * 1 + (-u) * 0, v * 0 + (-u) * 1, v * 0 + (-u) * 0)
    have h1 : v = v * 1 + (-u) * 0 := by omega
    have h2 : -u = v * 0 + (-u) * 1 := by omega
    have h3 : (0 : Int) = v * 0 + (-u) * 0 := by omega
    rw [← h1, ← h2, ← h3]
  have hpw : s.p.toFun w = sepCpxN.G.zero := by
    have hadd := s.p.map_add (v * e1.1, v * e1.2.1, v * e1.2.2) ((-u) * e2.1, (-u) * e2.2.1, (-u) * e2.2.2)
    rw [hw_eq, hadd]
    change asInt (s.p.toFun (v * e1.1, v * e1.2.1, v * e1.2.2)) +
           asInt (s.p.toFun ((-u) * e2.1, (-u) * e2.2.1, (-u) * e2.2.2)) = 0
    rw [sep_p_int_mul s.p v e1, sep_p_int_mul s.p (-u) e2]
    change v * u + (-u) * v = 0
    rw [Int.neg_mul, Int.mul_comm u v, Int.add_right_neg]
  have hiw : s.i.toFun (s.p.toFun w) = w :=
    congrArg (fun f : LinMap sepCpxMBig.G sepCpxMBig.G => f.toFun w) hip
  rw [hpw, lin_map_zero s.i] at hiw
  change ((0 : Int), (0 : Int), (0 : Int)) = (v, -u, 0) at hiw
  have hu0 : u = 0 := by
    have h := congrArg (fun p : Int × Int × Int => p.2.1) hiw
    dsimp at h
    omega
  have hie1 : s.i.toFun (s.p.toFun e1) = e1 :=
    congrArg (fun f : LinMap sepCpxMBig.G sepCpxMBig.G => f.toFun e1) hip
  have hpe1 : s.p.toFun e1 = sepCpxN.G.zero := hu0
  rw [hpe1, lin_map_zero s.i] at hie1
  have hbad := congrArg Prod.fst hie1
  exact absurd hbad (by decide)

private theorem pillar4_sep_small_is_pert : IsPerturbation sepCpxM sepDeltaSmall := by
  apply lin_ext
  rintro ⟨a, b, c⟩
  rfl

private theorem pillar4_sep_small_is_small : IsSmallPert sepSDR sepDeltaSmall 1 := by
  apply lin_ext
  rintro ⟨a, b, c⟩
  rfl

private theorem pillar4_sep_small_nontrivial_incl :
    hplIncl sepSDR sepDeltaSmall 1 ≠ sepSDR.i := by
  intro heq
  have h1 := congrArg (fun f : LinMap sepCpxN.G sepCpxM.G => f.toFun (1 : Int)) heq
  dsimp [hplIncl, hplSigma, neumannSeries, linSub, linAdd, linNeg, linComp, linId, linZero,
         sepSDR, sepDeltaSmall, sepCpxM, sepCpxN, int3AbGrp, intAbGrp] at h1
  have h2 := congrArg Prod.fst h1
  dsimp at h2
  omega

/-! ### Section 6: Assembly of OMA.solution -/

theorem OMA.solution : type_of% @OMA.S_mo_194767.main :=
  ⟨by
     let δ : LinMap sepCpxM.G sepCpxM.G :=
       { toFun := fun (v : Int × Int × Int) => ((0 : Int), (0 : Int), v.2.2)
         map_add := fun _ _ => rfl }
     refine ⟨δ, ?_, ?_⟩
     · intro v
       rfl
     · intro h
       have e := congrArg (fun f : LinMap sepCpxM.G sepCpxM.G =>
         (f.toFun ((0 : Int), (0 : Int), (1 : Int))).2.2) h
       exact (by decide : (1 : Int) ≠ 0) e,
   by
     let δ := linSub sepSDR.h sepCpxM.d
     refine ⟨δ, ?_, ?_⟩
     · apply lin_ext
       rintro ⟨a, b, c⟩
       change (0 + (a + (0 + -a) + -0), (0 + (b + -0)) + (0 + -(0 + (b + -0))),
         (0 + (0 + -0) : Int)) = (0, 0, 0)
       exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) rfl)
     · intro h
       have e := congrArg (fun v : (Int × Int × Int) × (Int × Int × Int) => v.2.1)
         (h (((1 : Int), (0 : Int), (0 : Int)), ((0 : Int), (0 : Int), (0 : Int))))
       exact (by decide : (1 : Int) ≠ 0) e,
   pillar1_firstOrderDef_iff,
   pillar1_gaugeEquiv_iff,
   pillar1_coboundary_is_cocycle,
   pillar1_secondOrderDef_iff,
   pillar2_pert_iff_mc,
   pillar2_hpl,
   pillar3_trunc3_pert_iff,
   pillar3_trunc3_unconditionally_small,
   ⟨pillar4_obs_firstOrder, pillar4_obs_not_gaugeTrivial, pillar4_obs_no_secondOrder⟩,
   ⟨pillar4_sep_big_is_pert, pillar4_sep_big_not_small, pillar4_sep_big_no_sdr,
    pillar4_sep_small_is_pert, pillar4_sep_small_is_small, pillar4_sep_small_nontrivial_incl⟩⟩
