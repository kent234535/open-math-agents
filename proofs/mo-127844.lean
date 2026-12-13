import OMAStatements.S_mo_127844

/-!
# Proof of Bisections in Kan Complexes (MathOverflow 127844)

Zero extra imports (`OMAStatements.S_mo_127844` only); explicit horn-filling and quotient group construction.
-/

namespace MO127844Proof

open OMA.S_mo_127844

/-! ### Section 1: Part 1 — Classical Group of Bisections of a Groupoid -/

private theorem bijection_ext {α β : Type} {f g : Bijection α β}
    (h : f.toFun = g.toFun) : f = g := by
  cases f with
  | mk fTo fInv fL fR =>
    cases g with
    | mk gTo gInv gL gR =>
      dsimp only at h
      subst h
      have hinv : fInv = gInv := by
        funext y
        calc fInv y = fInv (fTo (gInv y)) := congrArg fInv (gR y).symm
          _ = gInv y := fL (gInv y)
      subst hinv
      rfl

private theorem groupoidBis_ext {G : Groupoid} {a b : GroupoidBisection G}
    (h : a.sectionMap = b.sectionMap) : a = b := by
  cases a with
  | mk sA srcA bijA tgtA =>
    cases b with
    | mk sB srcB bijB tgtB =>
      dsimp only at h
      subst h
      have hbij : bijA = bijB := bijection_ext (funext fun m => (tgtA m).symm.trans (tgtB m))
      subst hbij
      rfl

private theorem groupoid_comp_congr {G : Groupoid} {g₁ g₂ f₁ f₂ : G.Arr}
    (hg : g₁ = g₂) (hf : f₁ = f₂)
    (h1 : G.src g₁ = G.tgt f₁) (h2 : G.src g₂ = G.tgt f₂) :
    G.comp g₁ f₁ h1 = G.comp g₂ f₂ h2 := by
  subst hg; subst hf; rfl

private theorem groupoid_comp_unit_right_eq {G : Groupoid} {f u : G.Arr}
    (hu : u = G.unit (G.src f)) (h : G.src f = G.tgt u) :
    G.comp f u h = f := by
  subst hu
  exact G.comp_unit_right f

private theorem groupoid_comp_unit_left_eq {G : Groupoid} {u f : G.Arr}
    (hu : u = G.unit (G.tgt f)) (h : G.src u = G.tgt f) :
    G.comp u f h = f := by
  subst hu
  exact G.comp_unit_left f

private theorem groupoid_comp_inv_left_eq {G : Groupoid} {g f : G.Arr}
    (hg : g = G.inv f) (h : G.src g = G.tgt f) :
    G.comp g f h = G.unit (G.src f) := by
  subst hg
  exact G.comp_inv_left f

private theorem groupoid_comp_inv_right_eq {G : Groupoid} {f g : G.Arr}
    (hg : g = G.inv f) (h : G.src f = G.tgt g) :
    G.comp f g h = G.unit (G.tgt f) := by
  subst hg
  exact G.comp_inv_right f

private def groupoidBisGroupStruct (G : Groupoid) : GroupStruct (GroupoidBisection G) where
  mul := groupoidBisMul G
  one := groupoidBisOne G
  inv := groupoidBisInv G
  mul_assoc a b c := by
    apply groupoidBis_ext
    funext m
    dsimp only [groupoidBisMul, autGroupStruct]
    exact G.comp_assoc
      (a.sectionMap (b.tgtBijection.toFun (c.tgtBijection.toFun m)))
      (b.sectionMap (c.tgtBijection.toFun m))
      (c.sectionMap m) _ _
  one_mul a := by
    apply groupoidBis_ext
    funext m
    dsimp only [groupoidBisMul, groupoidBisOne]
    exact groupoid_comp_unit_left_eq (congrArg G.unit (a.tgt_eq m).symm) _
  mul_one a := by
    apply groupoidBis_ext
    funext m
    dsimp only [groupoidBisMul, groupoidBisOne, autGroupStruct, id]
    exact groupoid_comp_unit_right_eq (congrArg G.unit (a.src_eq m).symm) _
  mul_left_inv a := by
    apply groupoidBis_ext
    funext m
    dsimp only [groupoidBisMul, groupoidBisInv, groupoidBisOne]
    have h1 : a.sectionMap (a.tgtBijection.invFun (a.tgtBijection.toFun m)) = a.sectionMap m :=
      congrArg a.sectionMap (a.tgtBijection.left_inv m)
    exact (groupoid_comp_inv_left_eq (congrArg G.inv h1) _).trans (congrArg G.unit (a.src_eq m))
  mul_right_inv a := by
    apply groupoidBis_ext
    funext m
    dsimp only [groupoidBisMul, groupoidBisInv, groupoidBisOne]
    have h1 : a.tgtBijection.toFun (a.tgtBijection.invFun m) = m := a.tgtBijection.right_inv m
    have h2 := groupoid_comp_inv_right_eq (f := a.sectionMap (a.tgtBijection.invFun m)) rfl
      (G.tgt_inv _).symm
    have h3 : G.comp (a.sectionMap (a.tgtBijection.invFun m))
        (G.inv (a.sectionMap (a.tgtBijection.invFun m))) _ =
        G.unit (G.tgt (a.sectionMap (a.tgtBijection.invFun m))) := h2
    exact h3.trans (congrArg G.unit ((a.tgt_eq _).trans h1))

/-! ### Section 2: Part 2 — Weak / Homotopy Group Structure on Kan Bisections -/

private theorem kanBis_ext {X : SimplicialSet} {σ τ : KanBisection X}
    (h : σ.sectionMap = τ.sectionMap) : σ = τ := by
  cases σ with
  | mk sA srcA bijA tgtA =>
    cases τ with
    | mk sB srcB bijB tgtB =>
      dsimp only at h
      subst h
      have hbij : bijA = bijB := bijection_ext (funext fun x => (tgtA x).symm.trans (tgtB x))
      subst hbij
      rfl

-- Specialized low-dimensional simplicial identities for clean rewriting
private theorem d0_d1 (X : SimplicialSet) (x : X.obj 2) :
    X.face 0 ⟨0, by omega⟩ (X.face 1 ⟨1, by omega⟩ x) =
    X.face 0 ⟨0, by omega⟩ (X.face 1 ⟨0, by omega⟩ x) :=
  X.face_face 0 ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0) x

private theorem d0_d2 (X : SimplicialSet) (x : X.obj 2) :
    X.face 0 ⟨0, by omega⟩ (X.face 1 ⟨2, by omega⟩ x) =
    X.face 0 ⟨1, by omega⟩ (X.face 1 ⟨0, by omega⟩ x) :=
  X.face_face 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) x

private theorem d1_d2 (X : SimplicialSet) (x : X.obj 2) :
    X.face 0 ⟨1, by omega⟩ (X.face 1 ⟨2, by omega⟩ x) =
    X.face 0 ⟨1, by omega⟩ (X.face 1 ⟨1, by omega⟩ x) :=
  X.face_face 0 ⟨1, by omega⟩ ⟨1, by omega⟩ (Nat.le_refl 1) x

private theorem d0_d1_3 (X : SimplicialSet) (x : X.obj 3) :
    X.face 1 ⟨0, by omega⟩ (X.face 2 ⟨1, by omega⟩ x) =
    X.face 1 ⟨0, by omega⟩ (X.face 2 ⟨0, by omega⟩ x) :=
  X.face_face 1 ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0) x

private theorem d0_d2_3 (X : SimplicialSet) (x : X.obj 3) :
    X.face 1 ⟨0, by omega⟩ (X.face 2 ⟨2, by omega⟩ x) =
    X.face 1 ⟨1, by omega⟩ (X.face 2 ⟨0, by omega⟩ x) :=
  X.face_face 1 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) x

private theorem d0_d3_3 (X : SimplicialSet) (x : X.obj 3) :
    X.face 1 ⟨0, by omega⟩ (X.face 2 ⟨3, by omega⟩ x) =
    X.face 1 ⟨2, by omega⟩ (X.face 2 ⟨0, by omega⟩ x) :=
  X.face_face 1 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2) x

private theorem d1_d2_3 (X : SimplicialSet) (x : X.obj 3) :
    X.face 1 ⟨1, by omega⟩ (X.face 2 ⟨2, by omega⟩ x) =
    X.face 1 ⟨1, by omega⟩ (X.face 2 ⟨1, by omega⟩ x) :=
  X.face_face 1 ⟨1, by omega⟩ ⟨1, by omega⟩ (Nat.le_refl 1) x

private theorem d1_d3_3 (X : SimplicialSet) (x : X.obj 3) :
    X.face 1 ⟨1, by omega⟩ (X.face 2 ⟨3, by omega⟩ x) =
    X.face 1 ⟨2, by omega⟩ (X.face 2 ⟨1, by omega⟩ x) :=
  X.face_face 1 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1) x

private theorem d2_d3_3 (X : SimplicialSet) (x : X.obj 3) :
    X.face 1 ⟨2, by omega⟩ (X.face 2 ⟨3, by omega⟩ x) =
    X.face 1 ⟨2, by omega⟩ (X.face 2 ⟨2, by omega⟩ x) :=
  X.face_face 1 ⟨2, by omega⟩ ⟨2, by omega⟩ (Nat.le_refl 2) x

private theorem d0_s0_1 (X : SimplicialSet) (x : X.obj 0) :
    X.face 0 ⟨0, by omega⟩ (X.degen 0 ⟨0, by omega⟩ x) = x :=
  X.face_degen_eq_left 0 ⟨0, by omega⟩ x

private theorem d1_s0_1 (X : SimplicialSet) (x : X.obj 0) :
    X.face 0 ⟨1, by omega⟩ (X.degen 0 ⟨0, by omega⟩ x) = x :=
  X.face_degen_eq_right 0 ⟨0, by omega⟩ x

private theorem d0_s0_2 (X : SimplicialSet) (u : X.obj 1) :
    X.face 1 ⟨0, by omega⟩ (X.degen 1 ⟨0, by omega⟩ u) = u :=
  X.face_degen_eq_left 1 ⟨0, by omega⟩ u

private theorem d1_s0_2 (X : SimplicialSet) (u : X.obj 1) :
    X.face 1 ⟨1, by omega⟩ (X.degen 1 ⟨0, by omega⟩ u) = u :=
  X.face_degen_eq_right 1 ⟨0, by omega⟩ u

private theorem d2_s0_2 (X : SimplicialSet) (u : X.obj 1) :
    X.face 1 ⟨2, by omega⟩ (X.degen 1 ⟨0, by omega⟩ u) =
    X.degen 0 ⟨0, by omega⟩ (X.face 0 ⟨1, by omega⟩ u) :=
  X.face_degen_gt 0 ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0) u

private theorem d0_s1_2 (X : SimplicialSet) (u : X.obj 1) :
    X.face 1 ⟨0, by omega⟩ (X.degen 1 ⟨1, by omega⟩ u) =
    X.degen 0 ⟨0, by omega⟩ (X.face 0 ⟨0, by omega⟩ u) :=
  X.face_degen_lt 0 ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0) u

private theorem d1_s1_2 (X : SimplicialSet) (u : X.obj 1) :
    X.face 1 ⟨1, by omega⟩ (X.degen 1 ⟨1, by omega⟩ u) = u :=
  X.face_degen_eq_left 1 ⟨1, by omega⟩ u

private theorem d2_s1_2 (X : SimplicialSet) (u : X.obj 1) :
    X.face 1 ⟨2, by omega⟩ (X.degen 1 ⟨1, by omega⟩ u) = u :=
  X.face_degen_eq_right 1 ⟨1, by omega⟩ u

-- Constructive 2-horn builders
private def mkHorn2_1 (X : SimplicialSet) (f0 f2 : X.obj 1)
    (h02 : X.face 0 ⟨0, by omega⟩ f2 = X.face 0 ⟨1, by omega⟩ f0) :
    Horn X 1 ⟨1, by omega⟩ where
  faceVal i hi :=
    match i with
    | ⟨0, _⟩ => f0
    | ⟨1, _⟩ => absurd rfl hi
    | ⟨2, _⟩ => f2
  compat := by
    intro i j hij hi hj
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hj
    | ⟨0, _⟩, ⟨1, _⟩ => exact h02
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hi

private def mkHorn2_0 (X : SimplicialSet) (f1 f2 : X.obj 1)
    (h12 : X.face 0 ⟨1, by omega⟩ f2 = X.face 0 ⟨1, by omega⟩ f1) :
    Horn X 1 ⟨0, by omega⟩ where
  faceVal i hi :=
    match i with
    | ⟨0, _⟩ => absurd rfl hi
    | ⟨1, _⟩ => f1
    | ⟨2, _⟩ => f2
  compat := by
    intro i j hij hi hj
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hi
    | ⟨0, _⟩, ⟨1, _⟩ => exact absurd rfl hi
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨1, _⟩, ⟨1, _⟩ => exact h12

-- Constructive 3-horn builders
private def mkHorn3_0 (X : SimplicialSet) (f1 f2 f3 : X.obj 2)
    (h12 : X.face 1 ⟨1, by omega⟩ f2 = X.face 1 ⟨1, by omega⟩ f1)
    (h13 : X.face 1 ⟨1, by omega⟩ f3 = X.face 1 ⟨2, by omega⟩ f1)
    (h23 : X.face 1 ⟨2, by omega⟩ f3 = X.face 1 ⟨2, by omega⟩ f2) :
    Horn X 2 ⟨0, by omega⟩ where
  faceVal i hi :=
    match i with
    | ⟨0, _⟩ => absurd rfl hi
    | ⟨1, _⟩ => f1
    | ⟨2, _⟩ => f2
    | ⟨3, _⟩ => f3
  compat := by
    intro i j hij hi hj
    match i, j with
    | ⟨0, _⟩, _ => exact absurd rfl hi
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨1, _⟩, ⟨1, _⟩ => exact h12
    | ⟨1, _⟩, ⟨2, _⟩ => exact h13
    | ⟨2, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨2, _⟩, ⟨1, _⟩ => dsimp only at hij; omega
    | ⟨2, _⟩, ⟨2, _⟩ => exact h23

private def mkHorn3_1 (X : SimplicialSet) (f0 f2 f3 : X.obj 2)
    (h02 : X.face 1 ⟨0, by omega⟩ f2 = X.face 1 ⟨1, by omega⟩ f0)
    (h03 : X.face 1 ⟨0, by omega⟩ f3 = X.face 1 ⟨2, by omega⟩ f0)
    (h23 : X.face 1 ⟨2, by omega⟩ f3 = X.face 1 ⟨2, by omega⟩ f2) :
    Horn X 2 ⟨1, by omega⟩ where
  faceVal i hi :=
    match i with
    | ⟨0, _⟩ => f0
    | ⟨1, _⟩ => absurd rfl hi
    | ⟨2, _⟩ => f2
    | ⟨3, _⟩ => f3
  compat := by
    intro i j hij hi hj
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hj
    | ⟨0, _⟩, ⟨1, _⟩ => exact h02
    | ⟨0, _⟩, ⟨2, _⟩ => exact h03
    | ⟨1, _⟩, _ => exact absurd rfl hi
    | ⟨2, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨2, _⟩, ⟨1, _⟩ => dsimp only at hij; omega
    | ⟨2, _⟩, ⟨2, _⟩ => exact h23

private def mkHorn3_2 (X : SimplicialSet) (f0 f1 f3 : X.obj 2)
    (h01 : X.face 1 ⟨0, by omega⟩ f1 = X.face 1 ⟨0, by omega⟩ f0)
    (h03 : X.face 1 ⟨0, by omega⟩ f3 = X.face 1 ⟨2, by omega⟩ f0)
    (h13 : X.face 1 ⟨1, by omega⟩ f3 = X.face 1 ⟨2, by omega⟩ f1) :
    Horn X 2 ⟨2, by omega⟩ where
  faceVal i hi :=
    match i with
    | ⟨0, _⟩ => f0
    | ⟨1, _⟩ => f1
    | ⟨2, _⟩ => absurd rfl hi
    | ⟨3, _⟩ => f3
  compat := by
    intro i j hij hi hj
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact h01
    | ⟨0, _⟩, ⟨1, _⟩ => exact absurd rfl hj
    | ⟨0, _⟩, ⟨2, _⟩ => exact h03
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hj
    | ⟨1, _⟩, ⟨2, _⟩ => exact h13
    | ⟨2, _⟩, _ => exact absurd rfl hi

-- Equivalence relation properties of BisHomotopic
private theorem bisHomotopic_refl (X : KanComplex) (σ : KanBisection X.toSimplicialSet) :
    BisHomotopic X.toSimplicialSet σ σ := by
  intro x
  refine ⟨X.degen 1 ⟨0, by omega⟩ (σ.sectionMap x), ?_, ?_, ?_⟩
  · rw [d2_s0_2, σ.src_eq]
  · exact d1_s0_2 X.toSimplicialSet (σ.sectionMap x)
  · exact d0_s0_2 X.toSimplicialSet (σ.sectionMap x)

private theorem bisHomotopic_symm (X : KanComplex) (σ τ : KanBisection X.toSimplicialSet)
    (h : BisHomotopic X.toSimplicialSet σ τ) : BisHomotopic X.toSimplicialSet τ σ := by
  intro x
  rcases h x with ⟨α, hα2, hα1, hα0⟩
  let s0x := X.degen 0 ⟨0, by omega⟩ x
  let f1 := X.degen 1 ⟨0, by omega⟩ (σ.sectionMap x)
  let f3 := X.degen 1 ⟨0, by omega⟩ s0x
  have hf1_2 : X.face 1 ⟨2, by omega⟩ f1 = s0x := by
    rw [d2_s0_2, σ.src_eq]
  have hf3_1 : X.face 1 ⟨1, by omega⟩ f3 = s0x := d1_s0_2 X.toSimplicialSet s0x
  have hf3_2 : X.face 1 ⟨2, by omega⟩ f3 = s0x := by
    rw [d2_s0_2, d1_s0_1]
  have hf3_0 : X.face 1 ⟨0, by omega⟩ f3 = s0x := d0_s0_2 X.toSimplicialSet s0x
  let horn := mkHorn3_0 X.toSimplicialSet f1 α f3
    (by rw [hα1, d1_s0_2])
    (by rw [hf3_1, hf1_2])
    (by rw [hf3_2, hα2])
  let fl := X.fill 2 ⟨0, by omega⟩ horn
  let β := fl.simplex
  have hb1 : X.face 2 ⟨1, by omega⟩ β = f1 := fl.fills ⟨1, by omega⟩ (by decide)
  have hb2 : X.face 2 ⟨2, by omega⟩ β = α := fl.fills ⟨2, by omega⟩ (by decide)
  have hb3 : X.face 2 ⟨3, by omega⟩ β = f3 := fl.fills ⟨3, by omega⟩ (by decide)
  refine ⟨X.face 2 ⟨0, by omega⟩ β, ?_, ?_, ?_⟩
  · rw [← d0_d3_3, hb3, hf3_0]
  · rw [← d0_d2_3, hb2, hα0]
  · rw [← d0_d1_3, hb1, d0_s0_2]

private theorem bisHomotopic_trans (X : KanComplex) (σ τ ρ : KanBisection X.toSimplicialSet)
    (h1 : BisHomotopic X.toSimplicialSet σ τ) (h2 : BisHomotopic X.toSimplicialSet τ ρ) :
    BisHomotopic X.toSimplicialSet σ ρ := by
  intro x
  rcases h1 x with ⟨α1, h12, h11, h10⟩
  rcases h2 x with ⟨α2, h22, h21, h20⟩
  let s0x := X.degen 0 ⟨0, by omega⟩ x
  let f3 := X.degen 1 ⟨0, by omega⟩ s0x
  have hf3_0 : X.face 1 ⟨0, by omega⟩ f3 = s0x := d0_s0_2 X.toSimplicialSet s0x
  have hf3_1 : X.face 1 ⟨1, by omega⟩ f3 = s0x := d1_s0_2 X.toSimplicialSet s0x
  have hf3_2 : X.face 1 ⟨2, by omega⟩ f3 = s0x := by
    rw [d2_s0_2, d1_s0_1]
  let horn := mkHorn3_1 X.toSimplicialSet α2 α1 f3
    (by rw [h10, h21])
    (by rw [hf3_0, h22])
    (by rw [hf3_2, h12])
  let fl := X.fill 2 ⟨1, by omega⟩ horn
  let β := fl.simplex
  have hb0 : X.face 2 ⟨0, by omega⟩ β = α2 := fl.fills ⟨0, by omega⟩ (by decide)
  have hb2 : X.face 2 ⟨2, by omega⟩ β = α1 := fl.fills ⟨2, by omega⟩ (by decide)
  have hb3 : X.face 2 ⟨3, by omega⟩ β = f3 := fl.fills ⟨3, by omega⟩ (by decide)
  refine ⟨X.face 2 ⟨1, by omega⟩ β, ?_, ?_, ?_⟩
  · rw [← d1_d3_3, hb3, hf3_1]
  · rw [← d1_d2_3, hb2, h11]
  · rw [d0_d1_3, hb0, h20]

private theorem bisHomotopic_tgt (X : SimplicialSet) (σ τ : KanBisection X)
    (h : BisHomotopic X σ τ) : σ.tgtBijection = τ.tgtBijection := by
  apply bijection_ext
  funext x
  rcases h x with ⟨α, _, h1, h0⟩
  calc σ.tgtBijection.toFun x
      = X.face 0 ⟨0, by omega⟩ (σ.sectionMap x) := (σ.tgt_eq x).symm
    _ = X.face 0 ⟨0, by omega⟩ (X.face 1 ⟨1, by omega⟩ α) := congrArg _ h1.symm
    _ = X.face 0 ⟨0, by omega⟩ (X.face 1 ⟨0, by omega⟩ α) := d0_d1 X α
    _ = X.face 0 ⟨0, by omega⟩ (τ.sectionMap x) := congrArg _ h0
    _ = τ.tgtBijection.toFun x := τ.tgt_eq x

-- Constructive composition and inverse on KanBisection
private def kanBisMulFiller (X : KanComplex) (σ₁ σ₂ : KanBisection X.toSimplicialSet)
    (x : X.obj 0) :
    HornFiller X.toSimplicialSet 1 ⟨1, by omega⟩
      (mkHorn2_1 X.toSimplicialSet
        (σ₁.sectionMap (σ₂.tgtBijection.toFun x))
        (σ₂.sectionMap x)
        (by rw [σ₂.tgt_eq, σ₁.src_eq])) :=
  X.fill 1 ⟨1, by omega⟩ _

private def kanBisMul (X : KanComplex) (σ₁ σ₂ : KanBisection X.toSimplicialSet) :
    KanBisection X.toSimplicialSet where
  sectionMap x := X.face 1 ⟨1, by omega⟩ (kanBisMulFiller X σ₁ σ₂ x).simplex
  src_eq x := by
    have h2 : X.face 1 ⟨2, by omega⟩ (kanBisMulFiller X σ₁ σ₂ x).simplex = σ₂.sectionMap x :=
      (kanBisMulFiller X σ₁ σ₂ x).fills ⟨2, by omega⟩ (by decide)
    rw [← d1_d2, h2, σ₂.src_eq]
  tgtBijection := (autGroupStruct (X.obj 0)).mul σ₁.tgtBijection σ₂.tgtBijection
  tgt_eq x := by
    have h0 : X.face 1 ⟨0, by omega⟩ (kanBisMulFiller X σ₁ σ₂ x).simplex =
        σ₁.sectionMap (σ₂.tgtBijection.toFun x) :=
      (kanBisMulFiller X σ₁ σ₂ x).fills ⟨0, by omega⟩ (by decide)
    rw [d0_d1, h0, σ₁.tgt_eq]
    rfl

private theorem kanBisMul_isComposite (X : KanComplex) (σ₁ σ₂ : KanBisection X.toSimplicialSet) :
    IsComposite X.toSimplicialSet σ₁ σ₂ (kanBisMul X σ₁ σ₂) := by
  intro x
  refine ⟨(kanBisMulFiller X σ₁ σ₂ x).simplex, ?_, ?_, rfl⟩
  · exact (kanBisMulFiller X σ₁ σ₂ x).fills ⟨2, by omega⟩ (by decide)
  · exact (kanBisMulFiller X σ₁ σ₂ x).fills ⟨0, by omega⟩ (by decide)

private def kanBisInvFiller (X : KanComplex) (σ : KanBisection X.toSimplicialSet)
    (y : X.obj 0) :
    HornFiller X.toSimplicialSet 1 ⟨0, by omega⟩
      (mkHorn2_0 X.toSimplicialSet
        (X.degen 0 ⟨0, by omega⟩ (σ.tgtBijection.invFun y))
        (σ.sectionMap (σ.tgtBijection.invFun y))
        (by rw [σ.src_eq, d1_s0_1])) :=
  X.fill 1 ⟨0, by omega⟩ _

private def kanBisInv (X : KanComplex) (σ : KanBisection X.toSimplicialSet) :
    KanBisection X.toSimplicialSet where
  sectionMap y := X.face 1 ⟨0, by omega⟩ (kanBisInvFiller X σ y).simplex
  src_eq y := by
    have h2 : X.face 1 ⟨2, by omega⟩ (kanBisInvFiller X σ y).simplex =
        σ.sectionMap (σ.tgtBijection.invFun y) :=
      (kanBisInvFiller X σ y).fills ⟨2, by omega⟩ (by decide)
    rw [← d0_d2, h2, σ.tgt_eq, σ.tgtBijection.right_inv]
  tgtBijection := (autGroupStruct (X.obj 0)).inv σ.tgtBijection
  tgt_eq y := by
    have h1 : X.face 1 ⟨1, by omega⟩ (kanBisInvFiller X σ y).simplex =
        X.degen 0 ⟨0, by omega⟩ (σ.tgtBijection.invFun y) :=
      (kanBisInvFiller X σ y).fills ⟨1, by omega⟩ (by decide)
    rw [← d0_d1, h1, d0_s0_1]
    rfl

private theorem kanBisInv_isComposite_left (X : KanComplex) (σ : KanBisection X.toSimplicialSet) :
    IsComposite X.toSimplicialSet (kanBisInv X σ) σ (kanBisOne X.toSimplicialSet) := by
  intro x
  let y := σ.tgtBijection.toFun x
  have hxy : σ.tgtBijection.invFun y = x := σ.tgtBijection.left_inv x
  refine ⟨(kanBisInvFiller X σ y).simplex, ?_, rfl, ?_⟩
  · have h2 := (kanBisInvFiller X σ y).fills ⟨2, by omega⟩ (by decide)
    exact h2.trans (congrArg σ.sectionMap hxy)
  · have h1 := (kanBisInvFiller X σ y).fills ⟨1, by omega⟩ (by decide)
    exact h1.trans (congrArg (X.degen 0 ⟨0, by omega⟩) hxy)

-- Core 3-simplex composition lemmas
private theorem comp_unique_pointwise (X : KanComplex) {u v w w' : X.obj 1}
    {γ γ' : X.obj 2}
    (hγ2 : X.face 1 ⟨2, by omega⟩ γ = u)
    (hγ0 : X.face 1 ⟨0, by omega⟩ γ = v)
    (hγ1 : X.face 1 ⟨1, by omega⟩ γ = w)
    (hγ2' : X.face 1 ⟨2, by omega⟩ γ' = u)
    (hγ0' : X.face 1 ⟨0, by omega⟩ γ' = v)
    (hγ1' : X.face 1 ⟨1, by omega⟩ γ' = w') :
    ∃ δ : X.obj 2,
      X.face 1 ⟨2, by omega⟩ δ = X.degen 0 ⟨0, by omega⟩ (X.face 0 ⟨1, by omega⟩ u) ∧
      X.face 1 ⟨1, by omega⟩ δ = w ∧
      X.face 1 ⟨0, by omega⟩ δ = w' := by
  let f3 := X.degen 1 ⟨0, by omega⟩ u
  let horn := mkHorn3_2 X.toSimplicialSet γ' γ f3
    (by rw [hγ0, hγ0'])
    (by rw [d0_s0_2, hγ2'])
    (by rw [d1_s0_2, hγ2])
  let fl := X.fill 2 ⟨2, by omega⟩ horn
  let β := fl.simplex
  have hb0 : X.face 2 ⟨0, by omega⟩ β = γ' := fl.fills ⟨0, by omega⟩ (by decide)
  have hb1 : X.face 2 ⟨1, by omega⟩ β = γ := fl.fills ⟨1, by omega⟩ (by decide)
  have hb3 : X.face 2 ⟨3, by omega⟩ β = f3 := fl.fills ⟨3, by omega⟩ (by decide)
  refine ⟨X.face 2 ⟨2, by omega⟩ β, ?_, ?_, ?_⟩
  · rw [← d2_d3_3, hb3, d2_s0_2]
  · rw [d1_d2_3, hb1, hγ1]
  · rw [d0_d2_3, hb0, hγ1']

private theorem comp_congr_left_pointwise (X : KanComplex) {u v v' w : X.obj 1}
    {γ α : X.obj 2}
    (hγ2 : X.face 1 ⟨2, by omega⟩ γ = u)
    (hγ0 : X.face 1 ⟨0, by omega⟩ γ = v)
    (hγ1 : X.face 1 ⟨1, by omega⟩ γ = w)
    (hα2 : X.face 1 ⟨2, by omega⟩ α = X.degen 0 ⟨0, by omega⟩ (X.face 0 ⟨0, by omega⟩ u))
    (hα1 : X.face 1 ⟨1, by omega⟩ α = v)
    (hα0 : X.face 1 ⟨0, by omega⟩ α = v') :
    ∃ γ' : X.obj 2,
      X.face 1 ⟨2, by omega⟩ γ' = u ∧
      X.face 1 ⟨0, by omega⟩ γ' = v' ∧
      X.face 1 ⟨1, by omega⟩ γ' = w := by
  let f3 := X.degen 1 ⟨1, by omega⟩ u
  let horn := mkHorn3_1 X.toSimplicialSet α γ f3
    (by rw [hγ0, hα1])
    (by rw [d0_s1_2, hα2])
    (by rw [d2_s1_2, hγ2])
  let fl := X.fill 2 ⟨1, by omega⟩ horn
  let β := fl.simplex
  have hb0 : X.face 2 ⟨0, by omega⟩ β = α := fl.fills ⟨0, by omega⟩ (by decide)
  have hb2 : X.face 2 ⟨2, by omega⟩ β = γ := fl.fills ⟨2, by omega⟩ (by decide)
  have hb3 : X.face 2 ⟨3, by omega⟩ β = f3 := fl.fills ⟨3, by omega⟩ (by decide)
  refine ⟨X.face 2 ⟨1, by omega⟩ β, ?_, ?_, ?_⟩
  · rw [← d1_d3_3, hb3, d1_s1_2]
  · rw [d0_d1_3, hb0, hα0]
  · rw [← d1_d2_3, hb2, hγ1]

private theorem comp_congr_right_pointwise (X : KanComplex) {u u' v w : X.obj 1}
    {γ α : X.obj 2}
    (hγ2 : X.face 1 ⟨2, by omega⟩ γ = u)
    (hγ0 : X.face 1 ⟨0, by omega⟩ γ = v)
    (hγ1 : X.face 1 ⟨1, by omega⟩ γ = w)
    (hα2 : X.face 1 ⟨2, by omega⟩ α = X.degen 0 ⟨0, by omega⟩ (X.face 0 ⟨1, by omega⟩ w))
    (hα1 : X.face 1 ⟨1, by omega⟩ α = u)
    (hα0 : X.face 1 ⟨0, by omega⟩ α = u') :
    ∃ γ' : X.obj 2,
      X.face 1 ⟨2, by omega⟩ γ' = u' ∧
      X.face 1 ⟨0, by omega⟩ γ' = v ∧
      X.face 1 ⟨1, by omega⟩ γ' = w := by
  let f2 := X.degen 1 ⟨0, by omega⟩ w
  let horn := mkHorn3_0 X.toSimplicialSet γ f2 α
    (by rw [d1_s0_2, hγ1])
    (by rw [hα1, hγ2])
    (by rw [hα2, d2_s0_2])
  let fl := X.fill 2 ⟨0, by omega⟩ horn
  let β := fl.simplex
  have hb1 : X.face 2 ⟨1, by omega⟩ β = γ := fl.fills ⟨1, by omega⟩ (by decide)
  have hb2 : X.face 2 ⟨2, by omega⟩ β = f2 := fl.fills ⟨2, by omega⟩ (by decide)
  have hb3 : X.face 2 ⟨3, by omega⟩ β = α := fl.fills ⟨3, by omega⟩ (by decide)
  refine ⟨X.face 2 ⟨0, by omega⟩ β, ?_, ?_, ?_⟩
  · rw [← d0_d3_3, hb3, hα0]
  · rw [← d0_d1_3, hb1, hγ0]
  · rw [← d0_d2_3, hb2, d0_s0_2]

private theorem isComposite_congr (X : KanComplex)
    {σ₁ σ₁' σ₂ σ₂' τ τ' : KanBisection X.toSimplicialSet}
    (h1 : BisHomotopic X.toSimplicialSet σ₁ σ₁')
    (h2 : BisHomotopic X.toSimplicialSet σ₂ σ₂')
    (hc : IsComposite X.toSimplicialSet σ₁ σ₂ τ)
    (hc' : IsComposite X.toSimplicialSet σ₁' σ₂' τ') :
    BisHomotopic X.toSimplicialSet τ τ' := by
  have htgt2 : σ₂.tgtBijection = σ₂'.tgtBijection := bisHomotopic_tgt X.toSimplicialSet σ₂ σ₂' h2
  intro x
  rcases hc x with ⟨γ, hγ2, hγ0, hγ1⟩
  rcases hc' x with ⟨γ', hγ2', hγ0', hγ1'⟩
  rcases h1 (σ₂.tgtBijection.toFun x) with ⟨α1, hα12, hα11, hα10⟩
  rcases h2 x with ⟨α2, hα22, hα21, hα20⟩
  have hα12' : X.face 1 ⟨2, by omega⟩ α1 =
      X.degen 0 ⟨0, by omega⟩ (X.face 0 ⟨0, by omega⟩ (σ₂.sectionMap x)) := by
    rw [σ₂.tgt_eq]; exact hα12
  rcases comp_congr_left_pointwise X hγ2 hγ0 hγ1 hα12' hα11 hα10 with ⟨γ1, hγ1_2, hγ1_0, hγ1_1⟩
  have hα22' : X.face 1 ⟨2, by omega⟩ α2 =
      X.degen 0 ⟨0, by omega⟩ (X.face 0 ⟨1, by omega⟩ (τ.sectionMap x)) := by
    rw [τ.src_eq]; exact hα22
  rcases comp_congr_right_pointwise X hγ1_2 hγ1_0 hγ1_1 hα22' hα21 hα20 with ⟨γ2, hγ2_2, hγ2_0, hγ2_1⟩
  have hγ2_0' : X.face 1 ⟨0, by omega⟩ γ2 = σ₁'.sectionMap (σ₂'.tgtBijection.toFun x) := by
    rw [← htgt2]; exact hγ2_0
  rcases comp_unique_pointwise X hγ2_2 hγ2_0' hγ2_1 hγ2' hγ0' hγ1' with ⟨δ, hδ2, hδ1, hδ0⟩
  rw [σ₂'.src_eq] at hδ2
  exact ⟨δ, hδ2, hδ1, hδ0⟩

private theorem kanBisMul_assoc (X : KanComplex)
    (σ₁ σ₂ σ₃ : KanBisection X.toSimplicialSet) :
    BisHomotopic X.toSimplicialSet
      (kanBisMul X (kanBisMul X σ₁ σ₂) σ₃)
      (kanBisMul X σ₁ (kanBisMul X σ₂ σ₃)) := by
  intro x
  let y := σ₃.tgtBijection.toFun x
  let z := σ₂.tgtBijection.toFun y
  -- γ23 : σ₃(x) · σ₂(y) => (σ₂⋆σ₃)(x)
  rcases kanBisMul_isComposite X σ₂ σ₃ x with ⟨γ23, h23_2, h23_0, h23_1⟩
  -- γ12 : σ₂(y) · σ₁(z) => (σ₁⋆σ₂)(y)
  rcases kanBisMul_isComposite X σ₁ σ₂ y with ⟨γ12, h12_2, h12_0, h12_1⟩
  -- γ_lhs : σ₃(x) · (σ₁⋆σ₂)(y) => ((σ₁⋆σ₂)⋆σ₃)(x)
  rcases kanBisMul_isComposite X (kanBisMul X σ₁ σ₂) σ₃ x with ⟨γL, hL_2, hL_0, hL_1⟩
  -- γ_rhs : (σ₂⋆σ₃)(x) · σ₁(z) => (σ₁⋆(σ₂⋆σ₃))(x)
  rcases kanBisMul_isComposite X σ₁ (kanBisMul X σ₂ σ₃) x with ⟨γR, hR_2, hR_0, hR_1⟩
  -- Build Λ³₂ horn with d₀ = γ12, d₁ = γR, d₃ = γ23; wait:
  -- d₀ = γ12 (d₀ = σ₁ z, d₁ = (σ₁⋆σ₂) y, d₂ = σ₂ y)
  -- d₁ = γR  (d₀ = σ₁ z, d₁ = RHS x, d₂ = (σ₂⋆σ₃) x)
  -- d₃ = γ23 (d₀ = σ₂ y, d₁ = (σ₂⋆σ₃) x, d₂ = σ₃ x)
  -- Then d₂ β has d₀ = (σ₁⋆σ₂) y, d₁ = RHS x, d₂ = σ₃ x!
  have hR_0' : X.face 1 ⟨0, by omega⟩ γR = σ₁.sectionMap z := hR_0
  let horn := mkHorn3_2 X.toSimplicialSet γ12 γR γ23
    (by rw [hR_0', h12_0])
    (by rw [h23_0, h12_2])
    (by rw [h23_1, hR_2])
  let fl := X.fill 2 ⟨2, by omega⟩ horn
  let β := fl.simplex
  have hb0 : X.face 2 ⟨0, by omega⟩ β = γ12 := fl.fills ⟨0, by omega⟩ (by decide)
  have hb1 : X.face 2 ⟨1, by omega⟩ β = γR := fl.fills ⟨1, by omega⟩ (by decide)
  have hb3 : X.face 2 ⟨3, by omega⟩ β = γ23 := fl.fills ⟨3, by omega⟩ (by decide)
  have hd2_2 : X.face 1 ⟨2, by omega⟩ (X.face 2 ⟨2, by omega⟩ β) = σ₃.sectionMap x := by
    rw [← d2_d3_3, hb3, h23_2]
  have hd2_0 : X.face 1 ⟨0, by omega⟩ (X.face 2 ⟨2, by omega⟩ β) =
      (kanBisMul X σ₁ σ₂).sectionMap y := by
    rw [d0_d2_3, hb0, h12_1]
  have hd2_1 : X.face 1 ⟨1, by omega⟩ (X.face 2 ⟨2, by omega⟩ β) =
      (kanBisMul X σ₁ (kanBisMul X σ₂ σ₃)).sectionMap x := by
    rw [d1_d2_3, hb1, hR_1]
  rcases comp_unique_pointwise X hL_2 hL_0 hL_1 hd2_2 hd2_0 hd2_1 with ⟨δ, hδ2, hδ1, hδ0⟩
  rw [σ₃.src_eq] at hδ2
  exact ⟨δ, hδ2, hδ1, hδ0⟩

private theorem kanBisOne_isComposite_left (X : SimplicialSet) (σ : KanBisection X) :
    IsComposite X (kanBisOne X) σ σ := by
  intro x
  refine ⟨X.degen 1 ⟨1, by omega⟩ (σ.sectionMap x), ?_, ?_, ?_⟩
  · exact d2_s1_2 X (σ.sectionMap x)
  · rw [d0_s1_2, σ.tgt_eq]; rfl
  · exact d1_s1_2 X (σ.sectionMap x)

private theorem kanBisOne_isComposite_right (X : SimplicialSet) (σ : KanBisection X) :
    IsComposite X σ (kanBisOne X) σ := by
  intro x
  refine ⟨X.degen 1 ⟨0, by omega⟩ (σ.sectionMap x), ?_, ?_, ?_⟩
  · rw [d2_s0_2, σ.src_eq]; rfl
  · exact d0_s0_2 X (σ.sectionMap x)
  · exact d1_s0_2 X (σ.sectionMap x)

private def bisGroupMul (X : KanComplex) : BisGroup X → BisGroup X → BisGroup X :=
  Quot.lift
    (fun σ₁ =>
      Quot.lift
        (fun σ₂ => Quot.mk (BisHomotopic X.toSimplicialSet) (kanBisMul X σ₁ σ₂))
        (fun σ₂ σ₂' h2 =>
          Quot.sound (isComposite_congr X (bisHomotopic_refl X σ₁) h2
            (kanBisMul_isComposite X σ₁ σ₂) (kanBisMul_isComposite X σ₁ σ₂'))))
    (fun σ₁ σ₁' h1 => by
      funext b
      induction b using Quot.ind with
      | _ σ₂ =>
        exact Quot.sound (isComposite_congr X h1 (bisHomotopic_refl X σ₂)
          (kanBisMul_isComposite X σ₁ σ₂) (kanBisMul_isComposite X σ₁' σ₂)))

private def bisGroupOne (X : KanComplex) : BisGroup X :=
  Quot.mk (BisHomotopic X.toSimplicialSet) (kanBisOne X.toSimplicialSet)

private theorem bisGroupMul_assoc (X : KanComplex) (a b c : BisGroup X) :
    bisGroupMul X (bisGroupMul X a b) c = bisGroupMul X a (bisGroupMul X b c) := by
  induction a using Quot.ind with
  | _ σ₁ =>
    induction b using Quot.ind with
    | _ σ₂ =>
      induction c using Quot.ind with
      | _ σ₃ => exact Quot.sound (kanBisMul_assoc X σ₁ σ₂ σ₃)

private theorem bisGroupMul_one_mul (X : KanComplex) (a : BisGroup X) :
    bisGroupMul X (bisGroupOne X) a = a := by
  induction a using Quot.ind with
  | _ σ =>
    exact Quot.sound (isComposite_congr X (bisHomotopic_refl X _) (bisHomotopic_refl X σ)
      (kanBisMul_isComposite X _ σ) (kanBisOne_isComposite_left X.toSimplicialSet σ))

private theorem bisGroupMul_mul_one (X : KanComplex) (a : BisGroup X) :
    bisGroupMul X a (bisGroupOne X) = a := by
  induction a using Quot.ind with
  | _ σ =>
    exact Quot.sound (isComposite_congr X (bisHomotopic_refl X σ) (bisHomotopic_refl X _)
      (kanBisMul_isComposite X σ _) (kanBisOne_isComposite_right X.toSimplicialSet σ))

private theorem bisGroupMul_left_inv_mk (X : KanComplex) (σ : KanBisection X.toSimplicialSet) :
    bisGroupMul X (Quot.mk _ (kanBisInv X σ)) (Quot.mk _ σ) = bisGroupOne X :=
  Quot.sound (isComposite_congr X (bisHomotopic_refl X _) (bisHomotopic_refl X σ)
    (kanBisMul_isComposite X (kanBisInv X σ) σ) (kanBisInv_isComposite_left X σ))

private theorem bisGroupMul_right_inv_mk (X : KanComplex) (σ : KanBisection X.toSimplicialSet) :
    bisGroupMul X (Quot.mk _ σ) (Quot.mk _ (kanBisInv X σ)) = bisGroupOne X := by
  let a : BisGroup X := Quot.mk _ σ
  let b : BisGroup X := Quot.mk _ (kanBisInv X σ)
  let c : BisGroup X := Quot.mk _ (kanBisInv X (kanBisInv X σ))
  calc bisGroupMul X a b
      = bisGroupMul X (bisGroupOne X) (bisGroupMul X a b) := (bisGroupMul_one_mul X _).symm
    _ = bisGroupMul X (bisGroupMul X c b) (bisGroupMul X a b) := by
          rw [← bisGroupMul_left_inv_mk X (kanBisInv X σ)]
    _ = bisGroupMul X c (bisGroupMul X b (bisGroupMul X a b)) := bisGroupMul_assoc X c b _
    _ = bisGroupMul X c (bisGroupMul X (bisGroupMul X b a) b) := by
          rw [bisGroupMul_assoc X b a b]
    _ = bisGroupMul X c (bisGroupMul X (bisGroupOne X) b) := by
          rw [bisGroupMul_left_inv_mk X σ]
    _ = bisGroupMul X c b := by rw [bisGroupMul_one_mul X]
    _ = bisGroupOne X := bisGroupMul_left_inv_mk X (kanBisInv X σ)

private def bisGroupInv (X : KanComplex) : BisGroup X → BisGroup X :=
  Quot.lift
    (fun σ => Quot.mk (BisHomotopic X.toSimplicialSet) (kanBisInv X σ))
    (fun σ σ' h => by
      let qσ : BisGroup X := Quot.mk _ σ
      let qσ' : BisGroup X := Quot.mk _ σ'
      have hq : qσ = qσ' := Quot.sound h
      let qi : BisGroup X := Quot.mk _ (kanBisInv X σ)
      let qi' : BisGroup X := Quot.mk _ (kanBisInv X σ')
      calc qi
          = bisGroupMul X qi (bisGroupOne X) := (bisGroupMul_mul_one X qi).symm
        _ = bisGroupMul X qi (bisGroupMul X qσ' qi') := by rw [bisGroupMul_right_inv_mk X σ']
        _ = bisGroupMul X (bisGroupMul X qi qσ') qi' := (bisGroupMul_assoc X qi qσ' qi').symm
        _ = bisGroupMul X (bisGroupMul X qi qσ) qi' := by rw [← hq]
        _ = bisGroupMul X (bisGroupOne X) qi' := by rw [bisGroupMul_left_inv_mk X σ]
        _ = qi' := bisGroupMul_one_mul X qi')

private def bisGroupStruct (X : KanComplex) : GroupStruct (BisGroup X) where
  mul := bisGroupMul X
  one := bisGroupOne X
  inv := bisGroupInv X
  mul_assoc := bisGroupMul_assoc X
  one_mul := bisGroupMul_one_mul X
  mul_one := bisGroupMul_mul_one X
  mul_left_inv a := by
    induction a using Quot.ind with
    | _ σ => exact bisGroupMul_left_inv_mk X σ
  mul_right_inv a := by
    induction a using Quot.ind with
    | _ σ => exact bisGroupMul_right_inv_mk X σ

private theorem bisGroupMul_of_isComposite (X : KanComplex)
    (σ₁ σ₂ τ : KanBisection X.toSimplicialSet)
    (h : IsComposite X.toSimplicialSet σ₁ σ₂ τ) :
    (bisGroupStruct X).mul (Quot.mk _ σ₁) (Quot.mk _ σ₂) = Quot.mk _ τ :=
  Quot.sound (isComposite_congr X (bisHomotopic_refl X σ₁) (bisHomotopic_refl X σ₂)
    (kanBisMul_isComposite X σ₁ σ₂) h)

private def bisGroupToAut (X : KanComplex) :
    GroupHom (bisGroupStruct X) (autGroupStruct (X.obj 0)) where
  toFun := Quot.lift (fun σ => σ.tgtBijection)
    (fun σ τ h => bisHomotopic_tgt X.toSimplicialSet σ τ h)
  map_mul a b := by
    induction a using Quot.ind with
    | _ σ₁ =>
      induction b using Quot.ind with
      | _ σ₂ => rfl
  map_one := rfl


/-! ### Section 3: Part 3 — Faithful Recovery of the Classical Groupoid Case via the Nerve -/

-- Cosimplicial identities for `cosimpFace` and `cosimpDegen`
private theorem cosimpFace_mono (n : Nat) (r : Fin (n + 2)) {i j : Fin (n + 1)}
    (hij : i.val ≤ j.val) : (cosimpFace n r i).val ≤ (cosimpFace n r j).val := by
  unfold cosimpFace
  split <;> split <;> simp_all <;> omega

private theorem cosimpFace_ne (n : Nat) (r : Fin (n + 2)) (i : Fin (n + 1)) :
    cosimpFace n r i ≠ r := by
  intro h
  have hv := congrArg Fin.val h
  unfold cosimpFace at hv
  split at hv <;> simp_all <;> omega

private theorem cosimpDegen_mono (n : Nat) (r : Fin (n + 1)) {i j : Fin (n + 2)}
    (hij : i.val ≤ j.val) : (cosimpDegen n r i).val ≤ (cosimpDegen n r j).val := by
  unfold cosimpDegen
  split <;> split <;> simp_all <;> omega

private theorem cosimpFace_val (n : Nat) (r : Fin (n + 2)) (i : Fin (n + 1)) :
    (cosimpFace n r i).val = if i.val < r.val then i.val else i.val + 1 := by
  unfold cosimpFace
  split <;> rfl

private theorem cosimpDegen_val (n : Nat) (r : Fin (n + 1)) (i : Fin (n + 2)) :
    (cosimpDegen n r i).val = if i.val ≤ r.val then i.val else i.val - 1 := by
  unfold cosimpDegen
  split <;> rfl

private theorem cosimpFace_face (n : Nat) (i j : Fin (n + 2)) (hij : i.val ≤ j.val)
    (x : Fin (n + 1)) :
    cosimpFace (n + 1) j.succ (cosimpFace n i x) =
    cosimpFace (n + 1) i.castSucc (cosimpFace n j x) := by
  apply Fin.ext
  simp only [cosimpFace_val, Fin.val_castSucc, Fin.val_succ]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem cosimpDegen_degen (n : Nat) (i j : Fin (n + 1)) (hij : i.val ≤ j.val)
    (x : Fin (n + 3)) :
    cosimpDegen n j (cosimpDegen (n + 1) i.castSucc x) =
    cosimpDegen n i (cosimpDegen (n + 1) j.succ x) := by
  apply Fin.ext
  simp only [cosimpDegen_val, Fin.val_castSucc, Fin.val_succ]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem cosimpDegen_face_lt (n : Nat) (i j : Fin (n + 1)) (hij : i.val ≤ j.val)
    (x : Fin (n + 2)) :
    cosimpDegen (n + 1) j.succ (cosimpFace (n + 1) i.castSucc.castSucc x) =
    cosimpFace n i.castSucc (cosimpDegen n j x) := by
  apply Fin.ext
  simp only [cosimpDegen_val, cosimpFace_val, Fin.val_castSucc, Fin.val_succ]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem cosimpDegen_face_eq_left (n : Nat) (i : Fin (n + 1)) (x : Fin (n + 1)) :
    cosimpDegen n i (cosimpFace n i.castSucc x) = x := by
  apply Fin.ext
  simp only [cosimpDegen_val, cosimpFace_val, Fin.val_castSucc]
  split <;> (try split) <;> omega

private theorem cosimpDegen_face_eq_right (n : Nat) (i : Fin (n + 1)) (x : Fin (n + 1)) :
    cosimpDegen n i (cosimpFace n i.succ x) = x := by
  apply Fin.ext
  simp only [cosimpDegen_val, cosimpFace_val, Fin.val_succ]
  split <;> (try split) <;> omega

private theorem cosimpDegen_face_gt (n : Nat) (i j : Fin (n + 1)) (hji : j.val ≤ i.val)
    (x : Fin (n + 2)) :
    cosimpDegen (n + 1) j.castSucc (cosimpFace (n + 1) i.succ.succ x) =
    cosimpFace n i.succ (cosimpDegen n j x) := by
  apply Fin.ext
  simp only [cosimpDegen_val, cosimpFace_val, Fin.val_castSucc, Fin.val_succ]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

-- Preimage of `cosimpFace` away from the skipped index `r`
private def unface (n : Nat) (r x : Fin (n + 2)) (hx : x ≠ r) : Fin (n + 1) :=
  if h : x.val < r.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ r.val := fun heq => hx (Fin.ext heq)
    omega⟩

private theorem unface_val (n : Nat) (r x : Fin (n + 2)) (hx : x ≠ r) :
    (unface n r x hx).val = if x.val < r.val then x.val else x.val - 1 := by
  unfold unface
  split <;> rfl

private theorem cosimpFace_unface (n : Nat) (r x : Fin (n + 2)) (hx : x ≠ r) :
    cosimpFace n r (unface n r x hx) = x := by
  apply Fin.ext
  have hne : x.val ≠ r.val := fun heq => hx (Fin.ext heq)
  simp only [cosimpFace_val, unface_val]
  split <;> (try split) <;> omega

private theorem unface_cosimpFace (n : Nat) (r : Fin (n + 2)) (y : Fin (n + 1)) :
    unface n r (cosimpFace n r y) (cosimpFace_ne n r y) = y := by
  apply Fin.ext
  simp only [unface_val, cosimpFace_val]
  split <;> (try split) <;> omega

private theorem unface_mono (n : Nat) (r x y : Fin (n + 2)) (hx : x ≠ r) (hy : y ≠ r)
    (hxy : x.val ≤ y.val) : (unface n r x hx).val ≤ (unface n r y hy).val := by
  have hnx : x.val ≠ r.val := fun h => hx (Fin.ext h)
  have hny : y.val ≠ r.val := fun h => hy (Fin.ext h)
  unfold unface
  split <;> split <;> simp_all <;> omega

-- Constructive vertex-picker avoiding 3 vertices in `Fin (m + 4)`
private theorem hit_one_of_three {n : Nat} {c k i j : Fin n}
    (h : ¬ (c ≠ k ∧ c ≠ i ∧ c ≠ j)) : c.val = k.val ∨ c.val = i.val ∨ c.val = j.val := by
  if hk : c = k then exact Or.inl (congrArg Fin.val hk)
  else if hi : c = i then exact Or.inr (Or.inl (congrArg Fin.val hi))
  else if hj : c = j then exact Or.inr (Or.inr (congrArg Fin.val hj))
  else exact absurd ⟨hk, hi, hj⟩ h

private def pickOther3 (m : Nat) (k i j : Fin (m + 4)) :
    { r : Fin (m + 4) // r ≠ k ∧ r ≠ i ∧ r ≠ j } :=
  let c0 : Fin (m + 4) := ⟨0, by omega⟩
  let c1 : Fin (m + 4) := ⟨1, by omega⟩
  let c2 : Fin (m + 4) := ⟨2, by omega⟩
  let c3 : Fin (m + 4) := ⟨3, by omega⟩
  if h0 : c0 ≠ k ∧ c0 ≠ i ∧ c0 ≠ j then ⟨c0, h0⟩
  else if h1 : c1 ≠ k ∧ c1 ≠ i ∧ c1 ≠ j then ⟨c1, h1⟩
  else if h2 : c2 ≠ k ∧ c2 ≠ i ∧ c2 ≠ j then ⟨c2, h2⟩
  else ⟨c3, by
    have e0 := hit_one_of_three h0
    have e1 := hit_one_of_three h1
    have e2 := hit_one_of_three h2
    refine ⟨?_, ?_, ?_⟩ <;> intro hc <;>
    have hv := congrArg Fin.val hc <;>
    dsimp only [c0, c1, c2, c3] at e0 e1 e2 hv <;>
    rcases e0 with e0 | e0 | e0 <;> rcases e1 with e1 | e1 | e1 <;>
    rcases e2 with e2 | e2 | e2 <;> omega⟩

-- Nerve simplicial set
private theorem nerveSimplex_ext {G : Groupoid} {n : Nat} {s t : NerveSimplex G n}
    (hv : s.vert = t.vert)
    (he : ∀ i j (hij : i.val ≤ j.val), s.edge i j hij = t.edge i j hij) : s = t := by
  cases s with
  | mk sv se ssrc stgt srefl scomp =>
    cases t with
    | mk tv te tsrc ttgt trefl tcomp =>
      dsimp only at hv he
      subst hv
      have hfun : se = te := by
        funext i j hij
        exact he i j hij
      subst hfun
      rfl

private def nerveSimplicialSet (G : Groupoid) : SimplicialSet where
  obj n := NerveSimplex G n
  face n r s := nerveFace G n r s
  degen n r s := nerveDegen G n r s
  face_face n i j hij s := by
    apply nerveSimplex_ext
    · funext x; exact congrArg s.vert (cosimpFace_face n i j hij x)
    · intro a b hab
      have ha := cosimpFace_face n i j hij a
      have hb := cosimpFace_face n i j hij b
      dsimp only [nerveFace]
      have hproof : ∀ (p q : Fin (n + 3)) (hp : p = cosimpFace (n + 1) i.castSucc (cosimpFace n j a))
          (hq : q = cosimpFace (n + 1) i.castSucc (cosimpFace n j b)) (h1 : p.val ≤ q.val)
          (h2 : (cosimpFace (n + 1) i.castSucc (cosimpFace n j a)).val ≤
                (cosimpFace (n + 1) i.castSucc (cosimpFace n j b)).val),
          s.edge p q h1 = s.edge _ _ h2 := by
        intro p q hp hq _ _; subst hp; subst hq; rfl
      exact hproof _ _ ha hb _ _
  degen_degen n i j hij s := by
    apply nerveSimplex_ext
    · funext x; exact congrArg s.vert (cosimpDegen_degen n i j hij x)
    · intro a b hab
      have ha := cosimpDegen_degen n i j hij a
      have hb := cosimpDegen_degen n i j hij b
      dsimp only [nerveDegen]
      have hproof : ∀ (p q : Fin (n + 1)) (hp : p = cosimpDegen n i (cosimpDegen (n + 1) j.succ a))
          (hq : q = cosimpDegen n i (cosimpDegen (n + 1) j.succ b)) (h1 : p.val ≤ q.val)
          (h2 : (cosimpDegen n i (cosimpDegen (n + 1) j.succ a)).val ≤
                (cosimpDegen n i (cosimpDegen (n + 1) j.succ b)).val),
          s.edge p q h1 = s.edge _ _ h2 := by
        intro p q hp hq _ _; subst hp; subst hq; rfl
      exact hproof _ _ ha hb _ _
  face_degen_lt n i j hij s := by
    apply nerveSimplex_ext
    · funext x; exact congrArg s.vert (cosimpDegen_face_lt n i j hij x)
    · intro a b hab
      have ha := cosimpDegen_face_lt n i j hij a
      have hb := cosimpDegen_face_lt n i j hij b
      dsimp only [nerveFace, nerveDegen]
      have hproof : ∀ (p q : Fin (n + 2)) (hp : p = cosimpFace n i.castSucc (cosimpDegen n j a))
          (hq : q = cosimpFace n i.castSucc (cosimpDegen n j b)) (h1 : p.val ≤ q.val)
          (h2 : (cosimpFace n i.castSucc (cosimpDegen n j a)).val ≤
                (cosimpFace n i.castSucc (cosimpDegen n j b)).val),
          s.edge p q h1 = s.edge _ _ h2 := by
        intro p q hp hq _ _; subst hp; subst hq; rfl
      exact hproof _ _ ha hb _ _
  face_degen_eq_left n i s := by
    apply nerveSimplex_ext
    · funext x; exact congrArg s.vert (cosimpDegen_face_eq_left n i x)
    · intro a b hab
      have ha := cosimpDegen_face_eq_left n i a
      have hb := cosimpDegen_face_eq_left n i b
      dsimp only [nerveFace, nerveDegen]
      have hproof : ∀ (p q : Fin (n + 1)) (hp : p = a) (hq : q = b) (h1 : p.val ≤ q.val),
          s.edge p q h1 = s.edge a b hab := by
        intro p q hp hq _; subst hp; subst hq; rfl
      exact hproof _ _ ha hb _
  face_degen_eq_right n i s := by
    apply nerveSimplex_ext
    · funext x; exact congrArg s.vert (cosimpDegen_face_eq_right n i x)
    · intro a b hab
      have ha := cosimpDegen_face_eq_right n i a
      have hb := cosimpDegen_face_eq_right n i b
      dsimp only [nerveFace, nerveDegen]
      have hproof : ∀ (p q : Fin (n + 1)) (hp : p = a) (hq : q = b) (h1 : p.val ≤ q.val),
          s.edge p q h1 = s.edge a b hab := by
        intro p q hp hq _; subst hp; subst hq; rfl
      exact hproof _ _ ha hb _
  face_degen_gt n i j hji s := by
    apply nerveSimplex_ext
    · funext x; exact congrArg s.vert (cosimpDegen_face_gt n i j hji x)
    · intro a b hab
      have ha := cosimpDegen_face_gt n i j hji a
      have hb := cosimpDegen_face_gt n i j hji b
      dsimp only [nerveFace, nerveDegen]
      have hproof : ∀ (p q : Fin (n + 2)) (hp : p = cosimpFace n i.succ (cosimpDegen n j a))
          (hq : q = cosimpFace n i.succ (cosimpDegen n j b)) (h1 : p.val ≤ q.val)
          (h2 : (cosimpFace n i.succ (cosimpDegen n j a)).val ≤
                (cosimpFace n i.succ (cosimpDegen n j b)).val),
          s.edge p q h1 = s.edge _ _ h2 := by
        intro p q hp hq _ _; subst hp; subst hq; rfl
      exact hproof _ _ ha hb _ _

-- Groupoid cancellation helpers
private theorem groupoid_cancel_right {G : Groupoid} {g₁ g₂ f : G.Arr}
    (h1 : G.src g₁ = G.tgt f) (h2 : G.src g₂ = G.tgt f)
    (heq : G.comp g₁ f h1 = G.comp g₂ f h2) : g₁ = g₂ := by
  have h1' : G.src (G.comp g₁ f h1) = G.tgt (G.inv f) :=
    (G.src_comp g₁ f h1).trans (G.tgt_inv f).symm
  have h2' : G.src (G.comp g₂ f h2) = G.tgt (G.inv f) :=
    (G.src_comp g₂ f h2).trans (G.tgt_inv f).symm
  calc g₁ = G.comp g₁ (G.unit (G.src g₁)) (G.tgt_unit _).symm := (G.comp_unit_right g₁).symm
    _ = G.comp g₁ (G.comp f (G.inv f) (G.tgt_inv f).symm)
          (h1.trans (G.tgt_comp f (G.inv f) (G.tgt_inv f).symm).symm) :=
        groupoid_comp_congr rfl (by rw [G.comp_inv_right, h1]) _ _
    _ = G.comp (G.comp g₁ f h1) (G.inv f) h1' := (G.comp_assoc g₁ f (G.inv f) h1 _).symm
    _ = G.comp (G.comp g₂ f h2) (G.inv f) h2' := groupoid_comp_congr heq rfl _ _
    _ = G.comp g₂ (G.comp f (G.inv f) (G.tgt_inv f).symm)
          (h2.trans (G.tgt_comp f (G.inv f) (G.tgt_inv f).symm).symm) :=
        G.comp_assoc g₂ f (G.inv f) h2 _
    _ = G.comp g₂ (G.unit (G.src g₂)) (G.tgt_unit _).symm :=
        groupoid_comp_congr rfl (by rw [G.comp_inv_right, h2]) _ _
    _ = g₂ := G.comp_unit_right g₂

private theorem groupoid_cancel_left {G : Groupoid} {h f₁ f₂ : G.Arr}
    (h1 : G.src h = G.tgt f₁) (h2 : G.src h = G.tgt f₂)
    (heq : G.comp h f₁ h1 = G.comp h f₂ h2) : f₁ = f₂ := by
  have h1' : G.src (G.inv h) = G.tgt (G.comp h f₁ h1) :=
    (G.src_inv h).trans (G.tgt_comp h f₁ h1).symm
  have h2' : G.src (G.inv h) = G.tgt (G.comp h f₂ h2) :=
    (G.src_inv h).trans (G.tgt_comp h f₂ h2).symm
  calc f₁ = G.comp (G.unit (G.tgt f₁)) f₁ (G.src_unit _) := (G.comp_unit_left f₁).symm
    _ = G.comp (G.comp (G.inv h) h (G.src_inv h)) f₁
          ((G.src_comp (G.inv h) h (G.src_inv h)).trans h1) :=
        groupoid_comp_congr (by rw [G.comp_inv_left, h1]) rfl _ _
    _ = G.comp (G.inv h) (G.comp h f₁ h1) h1' := G.comp_assoc (G.inv h) h f₁ _ h1
    _ = G.comp (G.inv h) (G.comp h f₂ h2) h2' := groupoid_comp_congr rfl heq _ _
    _ = G.comp (G.comp (G.inv h) h (G.src_inv h)) f₂
          ((G.src_comp (G.inv h) h (G.src_inv h)).trans h2) :=
        (G.comp_assoc (G.inv h) h f₂ _ h2).symm
    _ = G.comp (G.unit (G.tgt f₂)) f₂ (G.src_unit _) :=
        groupoid_comp_congr (by rw [G.comp_inv_left, h2]) rfl _ _
    _ = f₂ := G.comp_unit_left f₂

-- Helper: build a 2-simplex in `nerveSimplicialSet G` from two composable arrows
private def nerveSimplex2 (G : Groupoid) (v0 v1 v2 : G.Obj) (u v : G.Arr)
    (hu_s : G.src u = v0) (hu_t : G.tgt u = v1)
    (hv_s : G.src v = v1) (hv_t : G.tgt v = v2) : NerveSimplex G 2 where
  vert i :=
    match i with
    | ⟨0, _⟩ => v0
    | ⟨1, _⟩ => v1
    | ⟨2, _⟩ => v2
  edge i j hij :=
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => G.unit v0
    | ⟨0, _⟩, ⟨1, _⟩ => u
    | ⟨0, _⟩, ⟨2, _⟩ => G.comp v u (hv_s.trans hu_t.symm)
    | ⟨1, _⟩, ⟨0, _⟩ => absurd hij (by dsimp only; omega)
    | ⟨1, _⟩, ⟨1, _⟩ => G.unit v1
    | ⟨1, _⟩, ⟨2, _⟩ => v
    | ⟨2, _⟩, ⟨0, _⟩ => absurd hij (by dsimp only; omega)
    | ⟨2, _⟩, ⟨1, _⟩ => absurd hij (by dsimp only; omega)
    | ⟨2, _⟩, ⟨2, _⟩ => G.unit v2
  src_edge i j hij := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact G.src_unit v0
    | ⟨0, _⟩, ⟨1, _⟩ => exact hu_s
    | ⟨0, _⟩, ⟨2, _⟩ => exact (G.src_comp _ _ _).trans hu_s
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨1, _⟩, ⟨1, _⟩ => exact G.src_unit v1
    | ⟨1, _⟩, ⟨2, _⟩ => exact hv_s
    | ⟨2, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨2, _⟩, ⟨1, _⟩ => dsimp only at hij; omega
    | ⟨2, _⟩, ⟨2, _⟩ => exact G.src_unit v2
  tgt_edge i j hij := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact G.tgt_unit v0
    | ⟨0, _⟩, ⟨1, _⟩ => exact hu_t
    | ⟨0, _⟩, ⟨2, _⟩ => exact (G.tgt_comp _ _ _).trans hv_t
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨1, _⟩, ⟨1, _⟩ => exact G.tgt_unit v1
    | ⟨1, _⟩, ⟨2, _⟩ => exact hv_t
    | ⟨2, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨2, _⟩, ⟨1, _⟩ => dsimp only at hij; omega
    | ⟨2, _⟩, ⟨2, _⟩ => exact G.tgt_unit v2
  edge_refl i := by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  edge_comp i j l hij hjl := by
    match i, j, l with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact groupoid_comp_unit_left_eq (congrArg G.unit (G.tgt_unit v0).symm) _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact groupoid_comp_unit_right_eq (congrArg G.unit hu_s.symm) _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ =>
      exact groupoid_comp_unit_right_eq (congrArg G.unit ((G.src_comp _ _ _).trans hu_s).symm) _
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact groupoid_comp_unit_left_eq (congrArg G.unit hu_t.symm) _
    | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
      exact groupoid_comp_unit_left_eq (congrArg G.unit ((G.tgt_comp _ _ _).trans hv_t).symm) _
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact groupoid_comp_unit_left_eq (congrArg G.unit (G.tgt_unit v1).symm) _
    | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => exact groupoid_comp_unit_right_eq (congrArg G.unit hv_s.symm) _
    | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => exact groupoid_comp_unit_left_eq (congrArg G.unit hv_t.symm) _
    | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => exact groupoid_comp_unit_left_eq (congrArg G.unit (G.tgt_unit v2).symm) _
    | ⟨1, _⟩, ⟨0, _⟩, ⟨_, _⟩ => dsimp only at hij; omega
    | ⟨2, _⟩, ⟨0, _⟩, ⟨_, _⟩ => dsimp only at hij; omega
    | ⟨2, _⟩, ⟨1, _⟩, ⟨_, _⟩ => dsimp only at hij; omega
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hjl; omega
    | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => dsimp only at hjl; omega
    | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => dsimp only at hjl; omega
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hjl; omega
    | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => dsimp only at hjl; omega
    | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => dsimp only at hjl; omega
    | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => dsimp only at hjl; omega
    | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => dsimp only at hjl; omega

-- Shared double-unface lemmas for horn agreement
private theorem horn_faceVal_congr {X : SimplicialSet} {n : Nat} {k : Fin (n + 2)}
    (h : Horn X n k) {a b : Fin (n + 2)} (hab : a = b) (ha : a ≠ k) (hb : b ≠ k) :
    h.faceVal a ha = h.faceVal b hb := by
  subst hab; rfl

private theorem unface_ne_lt {m : Nat} {r₁ r₂ x : Fin (m + 4)}
    (hlt : r₁.val < r₂.val) (hx₁ : x ≠ r₁) (hx₂ : x ≠ r₂) :
    unface (m + 2) r₂ x hx₂ ≠ ⟨r₁.val, by omega⟩ := by
  intro e
  have hv := congrArg Fin.val e
  have hnx1 : x.val ≠ r₁.val := fun eq => hx₁ (Fin.ext eq)
  have hnx2 : x.val ≠ r₂.val := fun eq => hx₂ (Fin.ext eq)
  simp only [unface_val] at hv
  split at hv <;> omega

private theorem cosimpFace_unface_pair {m : Nat} {r₁ r₂ x : Fin (m + 4)}
    (hlt : r₁.val < r₂.val) (hx₁ : x ≠ r₁) (hx₂ : x ≠ r₂) :
    cosimpFace (m + 1) ⟨r₂.val - 1, by omega⟩
      (unface (m + 1) ⟨r₁.val, by omega⟩ (unface (m + 2) r₂ x hx₂) (unface_ne_lt hlt hx₁ hx₂)) =
    unface (m + 2) r₁ x hx₁ := by
  apply Fin.ext
  have hnx1 : x.val ≠ r₁.val := fun eq => hx₁ (Fin.ext eq)
  have hnx2 : x.val ≠ r₂.val := fun eq => hx₂ (Fin.ext eq)
  simp only [cosimpFace_val, unface_val]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

-- Helper: agreement of nerve horn faces at shared vertices/edges
private theorem nerveHorn_vert_agree_lt (G : Groupoid) (m : Nat) (k : Fin (m + 4))
    (h : Horn (nerveSimplicialSet G) (m + 2) k)
    (r₁ r₂ : Fin (m + 4)) (hlt : r₁.val < r₂.val) (hr₁ : r₁ ≠ k) (hr₂ : r₂ ≠ k)
    (x : Fin (m + 4)) (hx₁ : x ≠ r₁) (hx₂ : x ≠ r₂) :
    (h.faceVal r₁ hr₁).vert (unface (m + 2) r₁ x hx₁) =
    (h.faceVal r₂ hr₂).vert (unface (m + 2) r₂ x hx₂) := by
  let i0 : Fin (m + 3) := ⟨r₁.val, by omega⟩
  let j0 : Fin (m + 3) := ⟨r₂.val - 1, by omega⟩
  have hi0 : i0.castSucc = r₁ := Fin.ext rfl
  have hj0 : j0.succ = r₂ := Fin.ext (by simp only [Fin.val_succ, j0]; omega)
  have hc := h.compat i0 j0 (by dsimp only [i0, j0]; omega) (hi0.symm ▸ hr₁) (hj0.symm ▸ hr₂)
  let x2 := unface (m + 2) r₂ x hx₂
  have hx2_ne : x2 ≠ i0 := unface_ne_lt hlt hx₁ hx₂
  let z := unface (m + 1) i0 x2 hx2_ne
  have hvc := congrArg (fun s => s.vert z) hc
  dsimp only [nerveSimplicialSet, nerveFace] at hvc
  have hL : cosimpFace (m + 1) i0 z = x2 := cosimpFace_unface (m + 1) i0 x2 hx2_ne
  have hR : cosimpFace (m + 1) j0 z = unface (m + 2) r₁ x hx₁ := cosimpFace_unface_pair hlt hx₁ hx₂
  have heq1 : h.faceVal j0.succ (hj0.symm ▸ hr₂) = h.faceVal r₂ hr₂ := horn_faceVal_congr h hj0 _ _
  have heq2 : h.faceVal i0.castSucc (hi0.symm ▸ hr₁) = h.faceVal r₁ hr₁ := horn_faceVal_congr h hi0 _ _
  rw [heq1, heq2, hL, hR] at hvc
  exact hvc.symm

private theorem nerveHorn_vert_agree (G : Groupoid) (m : Nat) (k : Fin (m + 4))
    (h : Horn (nerveSimplicialSet G) (m + 2) k)
    (r₁ r₂ : Fin (m + 4)) (hr₁ : r₁ ≠ k) (hr₂ : r₂ ≠ k)
    (x : Fin (m + 4)) (hx₁ : x ≠ r₁) (hx₂ : x ≠ r₂) :
    (h.faceVal r₁ hr₁).vert (unface (m + 2) r₁ x hx₁) =
    (h.faceVal r₂ hr₂).vert (unface (m + 2) r₂ x hx₂) := by
  if heq : r₁ = r₂ then
    subst heq; rfl
  else
    have hne : r₁.val ≠ r₂.val := fun e => heq (Fin.ext e)
    if hlt : r₁.val < r₂.val then
      exact nerveHorn_vert_agree_lt G m k h r₁ r₂ hlt hr₁ hr₂ x hx₁ hx₂
    else
      exact (nerveHorn_vert_agree_lt G m k h r₂ r₁ (by omega) hr₂ hr₁ x hx₂ hx₁).symm

private theorem nerveHorn_edge_agree_lt (G : Groupoid) (m : Nat) (k : Fin (m + 4))
    (h : Horn (nerveSimplicialSet G) (m + 2) k)
    (r₁ r₂ : Fin (m + 4)) (hlt : r₁.val < r₂.val) (hr₁ : r₁ ≠ k) (hr₂ : r₂ ≠ k)
    (x y : Fin (m + 4)) (hxy : x.val ≤ y.val)
    (hx₁ : x ≠ r₁) (hy₁ : y ≠ r₁) (hx₂ : x ≠ r₂) (hy₂ : y ≠ r₂) :
    (h.faceVal r₁ hr₁).edge (unface (m + 2) r₁ x hx₁) (unface (m + 2) r₁ y hy₁)
      (unface_mono (m + 2) r₁ x y hx₁ hy₁ hxy) =
    (h.faceVal r₂ hr₂).edge (unface (m + 2) r₂ x hx₂) (unface (m + 2) r₂ y hy₂)
      (unface_mono (m + 2) r₂ x y hx₂ hy₂ hxy) := by
  let i0 : Fin (m + 3) := ⟨r₁.val, by omega⟩
  let j0 : Fin (m + 3) := ⟨r₂.val - 1, by omega⟩
  have hi0 : i0.castSucc = r₁ := Fin.ext rfl
  have hj0 : j0.succ = r₂ := Fin.ext (by simp only [Fin.val_succ, j0]; omega)
  have hc := h.compat i0 j0 (by dsimp only [i0, j0]; omega) (hi0.symm ▸ hr₁) (hj0.symm ▸ hr₂)
  let x2 := unface (m + 2) r₂ x hx₂
  let y2 := unface (m + 2) r₂ y hy₂
  have hx2_ne : x2 ≠ i0 := unface_ne_lt hlt hx₁ hx₂
  have hy2_ne : y2 ≠ i0 := unface_ne_lt hlt hy₁ hy₂
  let zx := unface (m + 1) i0 x2 hx2_ne
  let zy := unface (m + 1) i0 y2 hy2_ne
  have hzx_zy : zx.val ≤ zy.val :=
    unface_mono (m + 1) i0 x2 y2 hx2_ne hy2_ne (unface_mono (m + 2) r₂ x y hx₂ hy₂ hxy)
  have hvc := congrArg (fun s => s.edge zx zy hzx_zy) hc
  dsimp only [nerveSimplicialSet, nerveFace] at hvc
  have hLx : cosimpFace (m + 1) i0 zx = x2 := cosimpFace_unface (m + 1) i0 x2 hx2_ne
  have hLy : cosimpFace (m + 1) i0 zy = y2 := cosimpFace_unface (m + 1) i0 y2 hy2_ne
  have hRx : cosimpFace (m + 1) j0 zx = unface (m + 2) r₁ x hx₁ := cosimpFace_unface_pair hlt hx₁ hx₂
  have hRy : cosimpFace (m + 1) j0 zy = unface (m + 2) r₁ y hy₁ := cosimpFace_unface_pair hlt hy₁ hy₂
  have hcast : ∀ (s : NerveSimplex G (m + 2)) (a₁ a₂ b₁ b₂ : Fin (m + 3))
      (ha : a₁ = a₂) (hb : b₁ = b₂) (h1 : a₁.val ≤ b₁.val) (h2 : a₂.val ≤ b₂.val),
      s.edge a₁ b₁ h1 = s.edge a₂ b₂ h2 := by
    intro s a₁ a₂ b₁ b₂ ha hb _ _; subst ha; subst hb; rfl
  have heq1 : h.faceVal j0.succ (hj0.symm ▸ hr₂) = h.faceVal r₂ hr₂ := horn_faceVal_congr h hj0 _ _
  have heq2 : h.faceVal i0.castSucc (hi0.symm ▸ hr₁) = h.faceVal r₁ hr₁ := horn_faceVal_congr h hi0 _ _
  rw [heq1, heq2] at hvc
  calc (h.faceVal r₁ hr₁).edge (unface (m + 2) r₁ x hx₁) (unface (m + 2) r₁ y hy₁) _
      = (h.faceVal r₁ hr₁).edge (cosimpFace (m + 1) j0 zx) (cosimpFace (m + 1) j0 zy) _ :=
          hcast _ _ _ _ _ hRx.symm hRy.symm _ _
    _ = (h.faceVal r₂ hr₂).edge (cosimpFace (m + 1) i0 zx) (cosimpFace (m + 1) i0 zy) _ := hvc.symm
    _ = (h.faceVal r₂ hr₂).edge x2 y2 _ := hcast _ _ _ _ _ hLx hLy _ _

private theorem nerveHorn_edge_agree (G : Groupoid) (m : Nat) (k : Fin (m + 4))
    (h : Horn (nerveSimplicialSet G) (m + 2) k)
    (r₁ r₂ : Fin (m + 4)) (hr₁ : r₁ ≠ k) (hr₂ : r₂ ≠ k)
    (x y : Fin (m + 4)) (hxy : x.val ≤ y.val)
    (hx₁ : x ≠ r₁) (hy₁ : y ≠ r₁) (hx₂ : x ≠ r₂) (hy₂ : y ≠ r₂) :
    (h.faceVal r₁ hr₁).edge (unface (m + 2) r₁ x hx₁) (unface (m + 2) r₁ y hy₁)
      (unface_mono (m + 2) r₁ x y hx₁ hy₁ hxy) =
    (h.faceVal r₂ hr₂).edge (unface (m + 2) r₂ x hx₂) (unface (m + 2) r₂ y hy₂)
      (unface_mono (m + 2) r₂ x y hx₂ hy₂ hxy) := by
  if heq : r₁ = r₂ then
    subst heq; rfl
  else
    have hne : r₁.val ≠ r₂.val := fun e => heq (Fin.ext e)
    if hlt : r₁.val < r₂.val then
      exact nerveHorn_edge_agree_lt G m k h r₁ r₂ hlt hr₁ hr₂ x y hxy hx₁ hy₁ hx₂ hy₂
    else
      exact (nerveHorn_edge_agree_lt G m k h r₂ r₁ (by omega) hr₂ hr₁ x y hxy hx₂ hy₂ hx₁ hy₁).symm

private theorem fin_ne_of_val_ne {n : Nat} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun e => h (congrArg Fin.val e)

-- Horn filling for the nerve in ALL dimensions `n` and ALL `k : Fin (n + 2)`
private def nerveFill (G : Groupoid) :
    ∀ (n : Nat) (k : Fin (n + 2)) (h : Horn (nerveSimplicialSet G) n k),
      HornFiller (nerveSimplicialSet G) n k h
  | 0, k, h =>
    match k with
    | ⟨0, _⟩ =>
      let s1 := h.faceVal ⟨1, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))
      { simplex := nerveDegen G 0 ⟨0, by omega⟩ s1
        fills := fun i hi => by
          match i with
          | ⟨0, _⟩ => exact absurd rfl hi
          | ⟨1, _⟩ => exact (nerveSimplicialSet G).face_degen_eq_right 0 ⟨0, by omega⟩ s1 }
    | ⟨1, _⟩ =>
      let s0 := h.faceVal ⟨0, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))
      { simplex := nerveDegen G 0 ⟨0, by omega⟩ s0
        fills := fun i hi => by
          match i with
          | ⟨0, _⟩ => exact (nerveSimplicialSet G).face_degen_eq_left 0 ⟨0, by omega⟩ s0
          | ⟨1, _⟩ => exact absurd rfl hi }
  | 1, k, h =>
    match k with
    | ⟨0, _⟩ =>
      let f1 := h.faceVal ⟨1, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))
      let f2 := h.faceVal ⟨2, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))
      have hc : (nerveFace G 0 ⟨1, by omega⟩ f2).vert ⟨0, by omega⟩ =
          (nerveFace G 0 ⟨1, by omega⟩ f1).vert ⟨0, by omega⟩ :=
        congrArg (fun s => s.vert ⟨0, by omega⟩)
          (h.compat ⟨1, by omega⟩ ⟨1, by omega⟩ (Nat.le_refl 1)
            (fin_ne_of_val_ne (by simp only [Fin.val_castSucc]; omega))
            (fin_ne_of_val_ne (by simp only [Fin.val_succ]; omega)))
      have hv0 : f2.vert ⟨0, by omega⟩ = f1.vert ⟨0, by omega⟩ := hc
      let u := f2.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
      let w := f1.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
      have hu_s : G.src u = f1.vert ⟨0, by omega⟩ := (f2.src_edge _ _ _).trans hv0
      have hu_t : G.tgt u = f2.vert ⟨1, by omega⟩ := f2.tgt_edge _ _ _
      have hw_s : G.src w = f1.vert ⟨0, by omega⟩ := f1.src_edge _ _ _
      have hw_t : G.tgt w = f1.vert ⟨1, by omega⟩ := f1.tgt_edge _ _ _
      let v := G.comp w (G.inv u) (hw_s.trans (hu_s.symm.trans (G.tgt_inv u).symm))
      have hv_s : G.src v = f2.vert ⟨1, by omega⟩ := (G.src_comp _ _ _).trans ((G.src_inv u).trans hu_t)
      have hv_t : G.tgt v = f1.vert ⟨1, by omega⟩ := (G.tgt_comp _ _ _).trans hw_t
      let simp2 := nerveSimplex2 G (f1.vert ⟨0, by omega⟩) (f2.vert ⟨1, by omega⟩)
        (f1.vert ⟨1, by omega⟩) u v hu_s hu_t hv_s hv_t
      { simplex := simp2
        fills := fun i hi => by
          match i with
          | ⟨0, _⟩ => exact absurd rfl hi
          | ⟨1, _⟩ =>
            apply nerveSimplex_ext
            · funext x; match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
            · intro a b hab
              match a, b with
              | ⟨0, _⟩, ⟨0, _⟩ => exact (f1.edge_refl ⟨0, by omega⟩).symm
              | ⟨0, _⟩, ⟨1, _⟩ =>
                dsimp only [nerveSimplicialSet, nerveFace, simp2, nerveSimplex2, v]
                calc G.comp (G.comp w (G.inv u) _) u _
                    = G.comp w (G.comp (G.inv u) u (G.src_inv u)) _ := G.comp_assoc w (G.inv u) u _ _
                  _ = G.comp w (G.unit (G.src w)) (G.tgt_unit _).symm :=
                      groupoid_comp_congr rfl (by rw [G.comp_inv_left, hu_s, hw_s]) _ _
                  _ = w := G.comp_unit_right w
              | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
              | ⟨1, _⟩, ⟨1, _⟩ => exact (f1.edge_refl ⟨1, by omega⟩).symm
          | ⟨2, _⟩ =>
            apply nerveSimplex_ext
            · funext x; match x with | ⟨0, _⟩ => exact hv0.symm | ⟨1, _⟩ => rfl
            · intro a b hab
              match a, b with
              | ⟨0, _⟩, ⟨0, _⟩ => exact (congrArg G.unit hv0.symm).trans (f2.edge_refl ⟨0, by omega⟩).symm
              | ⟨0, _⟩, ⟨1, _⟩ => rfl
              | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
              | ⟨1, _⟩, ⟨1, _⟩ => exact (f2.edge_refl ⟨1, by omega⟩).symm }
    | ⟨1, _⟩ =>
      let f0 := h.faceVal ⟨0, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))
      let f2 := h.faceVal ⟨2, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))
      have hc : (nerveFace G 0 ⟨0, by omega⟩ f2).vert ⟨0, by omega⟩ =
          (nerveFace G 0 ⟨1, by omega⟩ f0).vert ⟨0, by omega⟩ :=
        congrArg (fun s => s.vert ⟨0, by omega⟩)
          (h.compat ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
            (fin_ne_of_val_ne (by simp only [Fin.val_castSucc]; omega))
            (fin_ne_of_val_ne (by simp only [Fin.val_succ]; omega)))
      have hv1 : f2.vert ⟨1, by omega⟩ = f0.vert ⟨0, by omega⟩ := hc
      let u := f2.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
      let v := f0.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
      let simp2 := nerveSimplex2 G (f2.vert ⟨0, by omega⟩) (f0.vert ⟨0, by omega⟩)
        (f0.vert ⟨1, by omega⟩) u v (f2.src_edge _ _ _) ((f2.tgt_edge _ _ _).trans hv1)
        (f0.src_edge _ _ _) (f0.tgt_edge _ _ _)
      { simplex := simp2
        fills := fun i hi => by
          match i with
          | ⟨0, _⟩ =>
            apply nerveSimplex_ext
            · funext x; match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
            · intro a b hab
              match a, b with
              | ⟨0, _⟩, ⟨0, _⟩ => exact (f0.edge_refl ⟨0, by omega⟩).symm
              | ⟨0, _⟩, ⟨1, _⟩ => rfl
              | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
              | ⟨1, _⟩, ⟨1, _⟩ => exact (f0.edge_refl ⟨1, by omega⟩).symm
          | ⟨1, _⟩ => exact absurd rfl hi
          | ⟨2, _⟩ =>
            apply nerveSimplex_ext
            · funext x; match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact hv1.symm
            · intro a b hab
              match a, b with
              | ⟨0, _⟩, ⟨0, _⟩ => exact (f2.edge_refl ⟨0, by omega⟩).symm
              | ⟨0, _⟩, ⟨1, _⟩ => rfl
              | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
              | ⟨1, _⟩, ⟨1, _⟩ => exact (congrArg G.unit hv1.symm).trans (f2.edge_refl ⟨1, by omega⟩).symm }
    | ⟨2, _⟩ =>
      let f0 := h.faceVal ⟨0, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))
      let f1 := h.faceVal ⟨1, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))
      have hc : (nerveFace G 0 ⟨0, by omega⟩ f1).vert ⟨0, by omega⟩ =
          (nerveFace G 0 ⟨0, by omega⟩ f0).vert ⟨0, by omega⟩ :=
        congrArg (fun s => s.vert ⟨0, by omega⟩)
          (h.compat ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0)
            (fin_ne_of_val_ne (by simp only [Fin.val_castSucc]; omega))
            (fin_ne_of_val_ne (by simp only [Fin.val_succ]; omega)))
      have hv2 : f1.vert ⟨1, by omega⟩ = f0.vert ⟨1, by omega⟩ := hc
      let v := f0.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
      let w := f1.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
      have hv_s : G.src v = f0.vert ⟨0, by omega⟩ := f0.src_edge _ _ _
      have hv_t : G.tgt v = f0.vert ⟨1, by omega⟩ := f0.tgt_edge _ _ _
      have hw_s : G.src w = f1.vert ⟨0, by omega⟩ := f1.src_edge _ _ _
      have hw_t : G.tgt w = f0.vert ⟨1, by omega⟩ := (f1.tgt_edge _ _ _).trans hv2
      let u := G.comp (G.inv v) w ((G.src_inv v).trans (hv_t.trans hw_t.symm))
      have hu_s : G.src u = f1.vert ⟨0, by omega⟩ := (G.src_comp _ _ _).trans hw_s
      have hu_t : G.tgt u = f0.vert ⟨0, by omega⟩ := (G.tgt_comp _ _ _).trans ((G.tgt_inv v).trans hv_s)
      let simp2 := nerveSimplex2 G (f1.vert ⟨0, by omega⟩) (f0.vert ⟨0, by omega⟩)
        (f0.vert ⟨1, by omega⟩) u v hu_s hu_t hv_s hv_t
      { simplex := simp2
        fills := fun i hi => by
          match i with
          | ⟨0, _⟩ =>
            apply nerveSimplex_ext
            · funext x; match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
            · intro a b hab
              match a, b with
              | ⟨0, _⟩, ⟨0, _⟩ => exact (f0.edge_refl ⟨0, by omega⟩).symm
              | ⟨0, _⟩, ⟨1, _⟩ => rfl
              | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
              | ⟨1, _⟩, ⟨1, _⟩ => exact (f0.edge_refl ⟨1, by omega⟩).symm
          | ⟨1, _⟩ =>
            apply nerveSimplex_ext
            · funext x; match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact hv2.symm
            · intro a b hab
              match a, b with
              | ⟨0, _⟩, ⟨0, _⟩ => exact (f1.edge_refl ⟨0, by omega⟩).symm
              | ⟨0, _⟩, ⟨1, _⟩ =>
                dsimp only [nerveSimplicialSet, nerveFace, simp2, nerveSimplex2, u]
                calc G.comp v (G.comp (G.inv v) w _) _
                    = G.comp (G.comp v (G.inv v) (G.tgt_inv v).symm) w _ :=
                        (G.comp_assoc v (G.inv v) w _ _).symm
                  _ = G.comp (G.unit (G.tgt w)) w (G.src_unit _) :=
                        groupoid_comp_congr (by rw [G.comp_inv_right, hv_t, hw_t]) rfl _ _
                  _ = w := G.comp_unit_left w
              | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
              | ⟨1, _⟩, ⟨1, _⟩ => exact (congrArg G.unit hv2.symm).trans (f1.edge_refl ⟨1, by omega⟩).symm
          | ⟨2, _⟩ => exact absurd rfl hi }
  | m + 2, k, h =>
    let vertF : Fin (m + 4) → G.Obj := fun i =>
      let r := pickOther3 m k i i
      (h.faceVal r.1 r.2.1).vert (unface (m + 2) r.1 i r.2.2.1.symm)
    let edgeF : ∀ (i j : Fin (m + 4)), i.val ≤ j.val → G.Arr := fun i j hij =>
      let r := pickOther3 m k i j
      (h.faceVal r.1 r.2.1).edge
        (unface (m + 2) r.1 i r.2.2.1.symm)
        (unface (m + 2) r.1 j r.2.2.2.symm)
        (unface_mono (m + 2) r.1 i j r.2.2.1.symm r.2.2.2.symm hij)
    have hedge_at : ∀ (r : Fin (m + 4)) (hr : r ≠ k) (i j : Fin (m + 4)) (hij : i.val ≤ j.val)
        (hi : i ≠ r) (hj : j ≠ r),
        edgeF i j hij = (h.faceVal r hr).edge (unface (m + 2) r i hi) (unface (m + 2) r j hj)
          (unface_mono (m + 2) r i j hi hj hij) := fun r hr i j hij hi hj =>
      nerveHorn_edge_agree G m k h (pickOther3 m k i j).1 r (pickOther3 m k i j).2.1 hr i j hij
        (pickOther3 m k i j).2.2.1.symm (pickOther3 m k i j).2.2.2.symm hi hj
    have hvert_at : ∀ (r : Fin (m + 4)) (hr : r ≠ k) (i : Fin (m + 4)) (hi : i ≠ r),
        vertF i = (h.faceVal r hr).vert (unface (m + 2) r i hi) := fun r hr i hi =>
      nerveHorn_vert_agree G m k h (pickOther3 m k i i).1 r (pickOther3 m k i i).2.1 hr i
        (pickOther3 m k i i).2.2.1.symm hi
    have hsrc : ∀ i j (hij : i.val ≤ j.val), G.src (edgeF i j hij) = vertF i := fun i j hij => by
      let r := pickOther3 m k i j
      exact ((h.faceVal r.1 r.2.1).src_edge _ _ _).trans (hvert_at r.1 r.2.1 i r.2.2.1.symm).symm
    have htgt : ∀ i j (hij : i.val ≤ j.val), G.tgt (edgeF i j hij) = vertF j := fun i j hij => by
      let r := pickOther3 m k i j
      exact ((h.faceVal r.1 r.2.1).tgt_edge _ _ _).trans (hvert_at r.1 r.2.1 j r.2.2.2.symm).symm
    have hrefl : ∀ i, edgeF i i (Nat.le_refl _) = G.unit (vertF i) := fun i => by
      let r := pickOther3 m k i i
      exact (h.faceVal r.1 r.2.1).edge_refl (unface (m + 2) r.1 i r.2.2.1.symm)
    have hcomp_via : ∀ (r : Fin (m + 4)) (hr : r ≠ k) (i j l : Fin (m + 4))
        (hij : i.val ≤ j.val) (hjl : j.val ≤ l.val) (hi : i ≠ r) (hj : j ≠ r) (hl : l ≠ r),
        G.comp (edgeF j l hjl) (edgeF i j hij) ((hsrc j l hjl).trans (htgt i j hij).symm) =
        edgeF i l (Nat.le_trans hij hjl) := by
      intro r hr i j l hij hjl hi hj hl
      have e1 := hedge_at r hr j l hjl hj hl
      have e2 := hedge_at r hr i j hij hi hj
      have e3 := hedge_at r hr i l (Nat.le_trans hij hjl) hi hl
      exact (groupoid_comp_congr e1 e2 _ _).trans
        (((h.faceVal r hr).edge_comp _ _ _ _ _).trans e3.symm)
    have hcomp : ∀ i j l (hij : i.val ≤ j.val) (hjl : j.val ≤ l.val),
        G.comp (edgeF j l hjl) (edgeF i j hij) ((hsrc j l hjl).trans (htgt i j hij).symm) =
        edgeF i l (Nat.le_trans hij hjl) := by
      intro i j l hij hjl
      if heq1 : i = j then
        subst heq1
        exact groupoid_comp_unit_right_eq ((hrefl i).trans (congrArg G.unit (hsrc i l hjl).symm)) _
      else if heq2 : j = l then
        subst heq2
        exact groupoid_comp_unit_left_eq ((hrefl j).trans (congrArg G.unit (htgt i j hij).symm)) _
      else if hik : i = k then
        let r := pickOther3 m k j l
        exact hcomp_via r.1 r.2.1 i j l hij hjl (hik.symm ▸ r.2.1.symm) r.2.2.1.symm r.2.2.2.symm
      else if hjk : j = k then
        let r := pickOther3 m k i l
        exact hcomp_via r.1 r.2.1 i j l hij hjl r.2.2.1.symm (hjk.symm ▸ r.2.1.symm) r.2.2.2.symm
      else if hlk : l = k then
        let r := pickOther3 m k i j
        exact hcomp_via r.1 r.2.1 i j l hij hjl r.2.2.1.symm r.2.2.2.symm (hlk.symm ▸ r.2.1.symm)
      else
        have hij_lt : i.val < j.val := by
          have : i.val ≠ j.val := fun e => heq1 (Fin.ext e); omega
        have hjl_lt : j.val < l.val := by
          have : j.val ≠ l.val := fun e => heq2 (Fin.ext e); omega
        have hil_ne : i ≠ l := fun e => by have := congrArg Fin.val e; omega
        have hk_ne_i : k.val ≠ i.val := fun e => hik (Fin.ext e.symm)
        have hk_ne_j : k.val ≠ j.val := fun e => hjk (Fin.ext e.symm)
        have hk_ne_l : k.val ≠ l.val := fun e => hlk (Fin.ext e.symm)
        if hki : k.val < i.val then
          have t_kij := hcomp_via l hlk k i j (Nat.le_of_lt hki) hij (Ne.symm hlk) hil_ne heq2
          have t_kjl := hcomp_via i hik k j l (Nat.le_of_lt (Nat.lt_trans hki hij_lt)) hjl
            (Ne.symm hik) (Ne.symm heq1) (Ne.symm hil_ne)
          have t_kil := hcomp_via j hjk k i l (Nat.le_of_lt hki) (Nat.le_trans hij hjl)
            (Ne.symm hjk) heq1 (Ne.symm heq2)
          apply groupoid_cancel_right
            ((G.src_comp _ _ _).trans ((hsrc i j hij).trans (htgt k i (Nat.le_of_lt hki)).symm))
            ((hsrc i l (Nat.le_trans hij hjl)).trans (htgt k i (Nat.le_of_lt hki)).symm)
          calc G.comp (G.comp (edgeF j l hjl) (edgeF i j hij) _) (edgeF k i (Nat.le_of_lt hki)) _
              = G.comp (edgeF j l hjl)
                  (G.comp (edgeF i j hij) (edgeF k i (Nat.le_of_lt hki)) _) _ :=
                G.comp_assoc _ _ _ _ _
            _ = G.comp (edgeF j l hjl) (edgeF k j (Nat.le_of_lt (Nat.lt_trans hki hij_lt))) _ :=
                groupoid_comp_congr rfl t_kij _ _
            _ = edgeF k l (Nat.le_of_lt (Nat.lt_trans hki (Nat.lt_trans hij_lt hjl_lt))) := t_kjl
            _ = G.comp (edgeF i l (Nat.le_trans hij hjl)) (edgeF k i (Nat.le_of_lt hki)) _ :=
                t_kil.symm
        else if hkj : k.val < j.val then
          have hik_lt : i.val < k.val := by omega
          have t_ikj := hcomp_via l hlk i k j (Nat.le_of_lt hik_lt) (Nat.le_of_lt hkj)
            hil_ne (Ne.symm hlk) heq2
          have t_kjl := hcomp_via i hik k j l (Nat.le_of_lt hkj) hjl
            (Ne.symm hik) (Ne.symm heq1) (Ne.symm hil_ne)
          have t_ikl := hcomp_via j hjk i k l (Nat.le_of_lt hik_lt)
            (Nat.le_of_lt (Nat.lt_trans hkj hjl_lt)) heq1 (Ne.symm hjk) (Ne.symm heq2)
          calc G.comp (edgeF j l hjl) (edgeF i j hij) _
              = G.comp (edgeF j l hjl)
                  (G.comp (edgeF k j (Nat.le_of_lt hkj)) (edgeF i k (Nat.le_of_lt hik_lt)) _) _ :=
                groupoid_comp_congr rfl t_ikj.symm _ _
            _ = G.comp (G.comp (edgeF j l hjl) (edgeF k j (Nat.le_of_lt hkj)) _)
                  (edgeF i k (Nat.le_of_lt hik_lt)) _ :=
                (G.comp_assoc _ _ _ _ _).symm
            _ = G.comp (edgeF k l (Nat.le_of_lt (Nat.lt_trans hkj hjl_lt)))
                  (edgeF i k (Nat.le_of_lt hik_lt)) _ :=
                groupoid_comp_congr t_kjl rfl _ _
            _ = edgeF i l (Nat.le_trans hij hjl) := t_ikl
        else if hkl : k.val < l.val then
          have hjk_lt : j.val < k.val := by omega
          have t_ijk := hcomp_via l hlk i j k hij (Nat.le_of_lt hjk_lt)
            hil_ne heq2 (Ne.symm hlk)
          have t_jkl := hcomp_via i hik j k l (Nat.le_of_lt hjk_lt) (Nat.le_of_lt hkl)
            (Ne.symm heq1) (Ne.symm hik) (Ne.symm hil_ne)
          have t_ikl := hcomp_via j hjk i k l (Nat.le_of_lt (Nat.lt_trans hij_lt hjk_lt))
            (Nat.le_of_lt hkl) heq1 (Ne.symm hjk) (Ne.symm heq2)
          calc G.comp (edgeF j l hjl) (edgeF i j hij) _
              = G.comp (G.comp (edgeF k l (Nat.le_of_lt hkl)) (edgeF j k (Nat.le_of_lt hjk_lt)) _)
                  (edgeF i j hij) _ :=
                groupoid_comp_congr t_jkl.symm rfl _ _
            _ = G.comp (edgeF k l (Nat.le_of_lt hkl))
                  (G.comp (edgeF j k (Nat.le_of_lt hjk_lt)) (edgeF i j hij) _) _ :=
                G.comp_assoc _ _ _ _ _
            _ = G.comp (edgeF k l (Nat.le_of_lt hkl))
                  (edgeF i k (Nat.le_of_lt (Nat.lt_trans hij_lt hjk_lt))) _ :=
                groupoid_comp_congr rfl t_ijk _ _
            _ = edgeF i l (Nat.le_trans hij hjl) := t_ikl
        else
          have hlk_lt : l.val < k.val := by omega
          have t_ijk := hcomp_via l hlk i j k hij (Nat.le_of_lt (Nat.lt_trans hjl_lt hlk_lt))
            hil_ne heq2 (Ne.symm hlk)
          have t_jlk := hcomp_via i hik j l k hjl (Nat.le_of_lt hlk_lt)
            (Ne.symm heq1) (Ne.symm hil_ne) (Ne.symm hik)
          have t_ilk := hcomp_via j hjk i l k (Nat.le_trans hij hjl) (Nat.le_of_lt hlk_lt)
            heq1 (Ne.symm heq2) (Ne.symm hjk)
          apply groupoid_cancel_left
            ((hsrc l k (Nat.le_of_lt hlk_lt)).trans ((G.tgt_comp _ _ _).trans (htgt j l hjl)).symm)
            ((hsrc l k (Nat.le_of_lt hlk_lt)).trans (htgt i l (Nat.le_trans hij hjl)).symm)
          calc G.comp (edgeF l k (Nat.le_of_lt hlk_lt)) (G.comp (edgeF j l hjl) (edgeF i j hij) _) _
              = G.comp (G.comp (edgeF l k (Nat.le_of_lt hlk_lt)) (edgeF j l hjl) _)
                  (edgeF i j hij) _ :=
                (G.comp_assoc _ _ _ _ _).symm
            _ = G.comp (edgeF j k (Nat.le_of_lt (Nat.lt_trans hjl_lt hlk_lt))) (edgeF i j hij) _ :=
                groupoid_comp_congr t_jlk rfl _ _
            _ = edgeF i k (Nat.le_of_lt (Nat.lt_trans (Nat.lt_trans hij_lt hjl_lt) hlk_lt)) := t_ijk
            _ = G.comp (edgeF l k (Nat.le_of_lt hlk_lt)) (edgeF i l (Nat.le_trans hij hjl)) _ :=
                t_ilk.symm
    let simpN : NerveSimplex G (m + 3) :=
      { vert := vertF
        edge := edgeF
        src_edge := hsrc
        tgt_edge := htgt
        edge_refl := hrefl
        edge_comp := hcomp }
    { simplex := simpN
      fills := fun r hr => by
        apply nerveSimplex_ext
        · funext x
          exact (hvert_at r hr (cosimpFace (m + 2) r x) (cosimpFace_ne (m + 2) r x)).trans
            (congrArg (h.faceVal r hr).vert (unface_cosimpFace (m + 2) r x))
        · intro a b hab
          have h1 := hedge_at r hr (cosimpFace (m + 2) r a) (cosimpFace (m + 2) r b)
            (cosimpFace_mono (m + 2) r hab) (cosimpFace_ne (m + 2) r a) (cosimpFace_ne (m + 2) r b)
          have hcast : ∀ (s : NerveSimplex G (m + 2)) (a₁ a₂ b₁ b₂ : Fin (m + 3))
              (ha : a₁ = a₂) (hb : b₁ = b₂) (h1 : a₁.val ≤ b₁.val) (h2 : a₂.val ≤ b₂.val),
              s.edge a₁ b₁ h1 = s.edge a₂ b₂ h2 := by
            intro s a₁ a₂ b₁ b₂ ha hb _ _; subst ha; subst hb; rfl
          exact h1.trans (hcast _ _ _ _ _ (unface_cosimpFace (m + 2) r a)
            (unface_cosimpFace (m + 2) r b) _ _) }

private def nerveKanComplex (G : Groupoid) : KanComplex where
  toSimplicialSet := nerveSimplicialSet G
  fill := nerveFill G

private theorem nerveKanComplex_isNerve (G : Groupoid) :
    IsGroupoidNerve G (nerveKanComplex G).toSimplicialSet :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

-- Collapse of `BisHomotopic` on the nerve to strict equality
private theorem nerve_bisHomotopic_iff (G : Groupoid)
    (σ τ : KanBisection (nerveKanComplex G).toSimplicialSet) :
    BisHomotopic (nerveKanComplex G).toSimplicialSet σ τ ↔ σ.sectionMap = τ.sectionMap := by
  constructor
  · intro h
    funext x
    rcases h x with ⟨α, hα2, hα1, hα0⟩
    have he01 : α.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) =
        G.unit (α.vert ⟨0, by omega⟩) := by
      have hv0 : α.vert ⟨0, by omega⟩ = x.vert ⟨0, by omega⟩ :=
        congrArg (fun s => s.vert ⟨0, by omega⟩) hα2
      have he := congrArg (fun s => s.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) hα2
      dsimp only [nerveKanComplex, nerveSimplicialSet, nerveFace, nerveDegen] at he
      exact he.trans ((x.edge_refl ⟨0, by omega⟩).trans (congrArg G.unit hv0.symm))
    have hv01 : α.vert ⟨0, by omega⟩ = α.vert ⟨1, by omega⟩ := by
      calc α.vert ⟨0, by omega⟩
          = G.tgt (G.unit (α.vert ⟨0, by omega⟩)) := (G.tgt_unit _).symm
        _ = G.tgt (α.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) := congrArg G.tgt he01.symm
        _ = α.vert ⟨1, by omega⟩ := α.tgt_edge _ _ _
    have he02 : α.edge ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2) =
        α.edge ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1) := by
      have hc := α.edge_comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 1) (Nat.le_succ 1)
      have hst : G.src (α.edge ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) =
          G.tgt (α.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) :=
        (α.src_edge ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)).trans
          (α.tgt_edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).symm
      have hr : G.comp (α.edge ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1))
          (α.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) hst =
          α.edge ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1) :=
        groupoid_comp_unit_right_eq
          (he01.trans (congrArg G.unit (hv01.trans (α.src_edge ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)).symm))) hst
      exact hc.symm.trans hr
    have hd10 : nerveFace G 1 ⟨1, by omega⟩ α = nerveFace G 1 ⟨0, by omega⟩ α := by
      apply nerveSimplex_ext
      · funext i
        match i with
        | ⟨0, _⟩ => exact hv01
        | ⟨1, _⟩ => rfl
      · intro a b hab
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ =>
          exact (α.edge_refl ⟨0, by omega⟩).trans ((congrArg G.unit hv01).trans (α.edge_refl ⟨1, by omega⟩).symm)
        | ⟨0, _⟩, ⟨1, _⟩ => exact he02
        | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
        | ⟨1, _⟩, ⟨1, _⟩ => rfl
    exact hα1.symm.trans (hd10.trans hα0)
  · intro h
    have hbis : σ = τ := kanBis_ext h
    subst hbis
    exact bisHomotopic_refl (nerveKanComplex G) σ

-- Explicit equivalence between `G.Obj` and `NerveSimplex G 0`, and `G.Arr` and `NerveSimplex G 1`
private def mkNerve0 (G : Groupoid) (m : G.Obj) : NerveSimplex G 0 where
  vert _ := m
  edge _ _ _ := G.unit m
  src_edge _ _ _ := G.src_unit m
  tgt_edge _ _ _ := G.tgt_unit m
  edge_refl _ := rfl
  edge_comp _ _ _ _ _ := groupoid_comp_unit_left_eq (congrArg G.unit (G.tgt_unit m).symm) _

private theorem mkNerve0_vert (G : Groupoid) (s : NerveSimplex G 0) :
    mkNerve0 G (s.vert ⟨0, by omega⟩) = s := by
  apply nerveSimplex_ext
  · funext i; match i with | ⟨0, _⟩ => rfl
  · intro a b hab
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (s.edge_refl ⟨0, by omega⟩).symm

private def mkNerve1 (G : Groupoid) (f : G.Arr) : NerveSimplex G 1 where
  vert i := match i with | ⟨0, _⟩ => G.src f | ⟨1, _⟩ => G.tgt f
  edge i j hij :=
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => G.unit (G.src f)
    | ⟨0, _⟩, ⟨1, _⟩ => f
    | ⟨1, _⟩, ⟨0, _⟩ => absurd hij (by dsimp only; omega)
    | ⟨1, _⟩, ⟨1, _⟩ => G.unit (G.tgt f)
  src_edge i j hij := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact G.src_unit (G.src f)
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨1, _⟩, ⟨1, _⟩ => exact G.src_unit (G.tgt f)
  tgt_edge i j hij := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact G.tgt_unit (G.src f)
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
    | ⟨1, _⟩, ⟨1, _⟩ => exact G.tgt_unit (G.tgt f)
  edge_refl i := by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  edge_comp i j l hij hjl := by
    match i, j, l with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact groupoid_comp_unit_left_eq (congrArg G.unit (G.tgt_unit _).symm) _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact G.comp_unit_right f
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact G.comp_unit_left f
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact groupoid_comp_unit_left_eq (congrArg G.unit (G.tgt_unit _).symm) _
    | ⟨1, _⟩, ⟨0, _⟩, ⟨_, _⟩ => dsimp only at hij; omega
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hjl; omega
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hjl; omega

private theorem mkNerve1_edge (G : Groupoid) (s : NerveSimplex G 1) :
    mkNerve1 G (s.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) = s := by
  apply nerveSimplex_ext
  · funext i
    match i with
    | ⟨0, _⟩ => exact s.src_edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
    | ⟨1, _⟩ => exact s.tgt_edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
  · intro a b hab
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      exact (congrArg G.unit (s.src_edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))).trans
        (s.edge_refl ⟨0, by omega⟩).symm
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
    | ⟨1, _⟩, ⟨1, _⟩ =>
      exact (congrArg G.unit (s.tgt_edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))).trans
        (s.edge_refl ⟨1, by omega⟩).symm

private def groupoidToKanBis (G : Groupoid) (b : GroupoidBisection G) :
    KanBisection (nerveKanComplex G).toSimplicialSet where
  sectionMap x := mkNerve1 G (b.sectionMap (x.vert ⟨0, by omega⟩))
  src_eq x := by
    apply nerveSimplex_ext
    · funext i; match i with | ⟨0, _⟩ => exact b.src_eq (x.vert ⟨0, by omega⟩)
    · intro a b' hab
      match a, b' with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        exact (congrArg G.unit (b.src_eq (x.vert ⟨0, by omega⟩))).trans
          (x.edge_refl ⟨0, by omega⟩).symm
  tgtBijection :=
    { toFun := fun x => mkNerve0 G (b.tgtBijection.toFun (x.vert ⟨0, by omega⟩))
      invFun := fun y => mkNerve0 G (b.tgtBijection.invFun (y.vert ⟨0, by omega⟩))
      left_inv := fun x => by
        change mkNerve0 G (b.tgtBijection.invFun (b.tgtBijection.toFun (x.vert ⟨0, by omega⟩))) = x
        rw [b.tgtBijection.left_inv]
        exact mkNerve0_vert G x
      right_inv := fun y => by
        change mkNerve0 G (b.tgtBijection.toFun (b.tgtBijection.invFun (y.vert ⟨0, by omega⟩))) = y
        rw [b.tgtBijection.right_inv]
        exact mkNerve0_vert G y }
  tgt_eq x := by
    apply nerveSimplex_ext
    · funext i; match i with | ⟨0, _⟩ => exact b.tgt_eq (x.vert ⟨0, by omega⟩)
    · intro a b' hab
      match a, b' with
      | ⟨0, _⟩, ⟨0, _⟩ => exact congrArg G.unit (b.tgt_eq (x.vert ⟨0, by omega⟩))

private def kanToGroupoidBis (G : Groupoid)
    (σ : KanBisection (nerveKanComplex G).toSimplicialSet) : GroupoidBisection G where
  sectionMap m := (σ.sectionMap (mkNerve0 G m)).edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
  src_eq m := by
    have h1 := congrArg (fun s => s.vert ⟨0, by omega⟩) (σ.src_eq (mkNerve0 G m))
    exact ((σ.sectionMap (mkNerve0 G m)).src_edge _ _ _).trans h1
  tgtBijection :=
    { toFun := fun m => (σ.tgtBijection.toFun (mkNerve0 G m)).vert ⟨0, by omega⟩
      invFun := fun m => (σ.tgtBijection.invFun (mkNerve0 G m)).vert ⟨0, by omega⟩
      left_inv := fun m => by
        have h1 : mkNerve0 G ((σ.tgtBijection.toFun (mkNerve0 G m)).vert ⟨0, by omega⟩) =
            σ.tgtBijection.toFun (mkNerve0 G m) :=
          mkNerve0_vert G (σ.tgtBijection.toFun (mkNerve0 G m))
        have h2 := congrArg (fun s => (σ.tgtBijection.invFun s).vert ⟨0, by omega⟩) h1
        exact h2.trans (congrArg (fun s => s.vert ⟨0, by omega⟩) (σ.tgtBijection.left_inv (mkNerve0 G m)))
      right_inv := fun m => by
        have h1 : mkNerve0 G ((σ.tgtBijection.invFun (mkNerve0 G m)).vert ⟨0, by omega⟩) =
            σ.tgtBijection.invFun (mkNerve0 G m) :=
          mkNerve0_vert G (σ.tgtBijection.invFun (mkNerve0 G m))
        have h2 := congrArg (fun s => (σ.tgtBijection.toFun s).vert ⟨0, by omega⟩) h1
        exact h2.trans (congrArg (fun s => s.vert ⟨0, by omega⟩) (σ.tgtBijection.right_inv (mkNerve0 G m))) }
  tgt_eq m := by
    have h0 := congrArg (fun s => s.vert ⟨0, by omega⟩) (σ.tgt_eq (mkNerve0 G m))
    exact ((σ.sectionMap (mkNerve0 G m)).tgt_edge _ _ _).trans h0

private theorem kanToGroupoidBis_left_inv (G : Groupoid) (b : GroupoidBisection G) :
    kanToGroupoidBis G (groupoidToKanBis G b) = b := by
  apply groupoidBis_ext
  funext m
  rfl

private theorem groupoidToKanBis_right_inv (G : Groupoid)
    (σ : KanBisection (nerveKanComplex G).toSimplicialSet) :
    groupoidToKanBis G (kanToGroupoidBis G σ) = σ := by
  apply kanBis_ext
  funext x
  dsimp only [groupoidToKanBis, kanToGroupoidBis]
  rw [mkNerve0_vert G x]
  exact mkNerve1_edge G (σ.sectionMap x)

private theorem groupoidToKanBis_isComposite (G : Groupoid) (b₁ b₂ : GroupoidBisection G) :
    IsComposite (nerveKanComplex G).toSimplicialSet
      (groupoidToKanBis G b₁) (groupoidToKanBis G b₂)
      (groupoidToKanBis G (groupoidBisMul G b₁ b₂)) := by
  intro x
  let m := x.vert ⟨0, by omega⟩
  let u := b₂.sectionMap m
  let v := b₁.sectionMap (b₂.tgtBijection.toFun m)
  let simp2 := nerveSimplex2 G m (b₂.tgtBijection.toFun m)
    (b₁.tgtBijection.toFun (b₂.tgtBijection.toFun m)) u v
    (b₂.src_eq m) (b₂.tgt_eq m) (b₁.src_eq _) (b₁.tgt_eq _)
  refine ⟨simp2, ?_, ?_, ?_⟩
  · apply nerveSimplex_ext
    · funext i
      match i with
      | ⟨0, _⟩ => exact (b₂.src_eq m).symm
      | ⟨1, _⟩ => exact (b₂.tgt_eq m).symm
    · intro a b' hab
      match a, b' with
      | ⟨0, _⟩, ⟨0, _⟩ => exact congrArg G.unit (b₂.src_eq m).symm
      | ⟨0, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
      | ⟨1, _⟩, ⟨1, _⟩ => exact congrArg G.unit (b₂.tgt_eq m).symm
  · apply nerveSimplex_ext
    · funext i
      match i with
      | ⟨0, _⟩ => exact (b₁.src_eq _).symm
      | ⟨1, _⟩ => exact (b₁.tgt_eq _).symm
    · intro a b' hab
      match a, b' with
      | ⟨0, _⟩, ⟨0, _⟩ => exact congrArg G.unit (b₁.src_eq _).symm
      | ⟨0, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
      | ⟨1, _⟩, ⟨1, _⟩ => exact congrArg G.unit (b₁.tgt_eq _).symm
  · apply nerveSimplex_ext
    · funext i
      match i with
      | ⟨0, _⟩ => exact ((G.src_comp _ _ _).trans (b₂.src_eq m)).symm
      | ⟨1, _⟩ => exact ((G.tgt_comp _ _ _).trans (b₁.tgt_eq _)).symm
    · intro a b' hab
      match a, b' with
      | ⟨0, _⟩, ⟨0, _⟩ => exact congrArg G.unit ((G.src_comp _ _ _).trans (b₂.src_eq m)).symm
      | ⟨0, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
      | ⟨1, _⟩, ⟨1, _⟩ => exact congrArg G.unit ((G.tgt_comp _ _ _).trans (b₁.tgt_eq _)).symm

private def nerveBisInvFun (G : Groupoid) : BisGroup (nerveKanComplex G) → GroupoidBisection G :=
  Quot.lift (kanToGroupoidBis G)
    (fun σ τ h => congrArg (kanToGroupoidBis G) (kanBis_ext ((nerve_bisHomotopic_iff G σ τ).mp h)))

private def nerveBisGroupIso (G : Groupoid) :
    GroupIso (groupoidBisGroupStruct G) (bisGroupStruct (nerveKanComplex G)) where
  toHom :=
    { toFun := fun b => Quot.mk _ (groupoidToKanBis G b)
      map_mul := fun b₁ b₂ =>
        (bisGroupMul_of_isComposite (nerveKanComplex G) _ _ _
          (groupoidToKanBis_isComposite G b₁ b₂)).symm
      map_one := by
        have hone : groupoidToKanBis G (groupoidBisOne G) =
            kanBisOne (nerveKanComplex G).toSimplicialSet := by
          apply kanBis_ext
          funext x
          apply nerveSimplex_ext
          · funext i
            match i with
            | ⟨0, _⟩ => exact G.src_unit _
            | ⟨1, _⟩ => exact G.tgt_unit _
          · intro a b' hab
            match a, b' with
            | ⟨0, _⟩, ⟨0, _⟩ =>
              exact (congrArg G.unit (G.src_unit _)).trans (x.edge_refl ⟨0, by omega⟩).symm
            | ⟨0, _⟩, ⟨1, _⟩ => exact (x.edge_refl ⟨0, by omega⟩).symm
            | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
            | ⟨1, _⟩, ⟨1, _⟩ =>
              exact (congrArg G.unit (G.tgt_unit _)).trans (x.edge_refl ⟨0, by omega⟩).symm
        exact congrArg (Quot.mk _) hone }
  invHom :=
    { toFun := nerveBisInvFun G
      map_mul := fun x y => by
        induction x using Quot.ind with
        | _ σ₁ =>
          induction y using Quot.ind with
          | _ σ₂ =>
            let b₁ := kanToGroupoidBis G σ₁
            let b₂ := kanToGroupoidBis G σ₂
            have h1 : groupoidToKanBis G b₁ = σ₁ := groupoidToKanBis_right_inv G σ₁
            have h2 : groupoidToKanBis G b₂ = σ₂ := groupoidToKanBis_right_inv G σ₂
            have hcomp : IsComposite (nerveKanComplex G).toSimplicialSet σ₁ σ₂
                (groupoidToKanBis G (groupoidBisMul G b₁ b₂)) := by
              rw [← h1, ← h2]
              exact groupoidToKanBis_isComposite G b₁ b₂
            have hq := bisGroupMul_of_isComposite (nerveKanComplex G) σ₁ σ₂ _ hcomp
            exact (congrArg (nerveBisInvFun G) hq).trans
              (kanToGroupoidBis_left_inv G (groupoidBisMul G b₁ b₂))
      map_one := by
        apply groupoidBis_ext
        funext m
        rfl }
  left_inv b := kanToGroupoidBis_left_inv G b
  right_inv x := by
    induction x using Quot.ind with
    | _ σ => exact congrArg (Quot.mk _) (groupoidToKanBis_right_inv G σ)

/-! ### Section 4: Part 4 — Strictness Obstruction in Genuine Higher Kan Complexes -/

private structure FreeLoopSimplex (n : Nat) where
  val : Fin (n + 1) → Fin (n + 1) → Bool
  diag_false : ∀ (i j : Fin (n + 1)), j.val ≤ i.val → val i j = false

private theorem freeLoopSimplex_ext {n : Nat} {s t : FreeLoopSimplex n}
    (h : ∀ i j, s.val i j = t.val i j) : s = t := by
  cases s with
  | mk sv sd =>
    cases t with
    | mk tv td =>
      have hf : sv = tv := funext fun i => funext fun j => h i j
      subst hf
      rfl

private def freeLoopFace (n : Nat) (r : Fin (n + 2)) (s : FreeLoopSimplex (n + 1)) :
    FreeLoopSimplex n where
  val i j := s.val (cosimpFace n r i) (cosimpFace n r j)
  diag_false _ _ hji := s.diag_false _ _ (cosimpFace_mono n r hji)

private def freeLoopDegen (n : Nat) (r : Fin (n + 1)) (s : FreeLoopSimplex n) :
    FreeLoopSimplex (n + 1) where
  val i j := s.val (cosimpDegen n r i) (cosimpDegen n r j)
  diag_false _ _ hji := s.diag_false _ _ (cosimpDegen_mono n r hji)

private def freeLoopSimplicialSet : SimplicialSet where
  obj := FreeLoopSimplex
  face := freeLoopFace
  degen := freeLoopDegen
  face_face n i j hij s := by
    apply freeLoopSimplex_ext; intro a b
    dsimp only [freeLoopFace]
    rw [cosimpFace_face n i j hij a, cosimpFace_face n i j hij b]
  degen_degen n i j hij s := by
    apply freeLoopSimplex_ext; intro a b
    dsimp only [freeLoopDegen]
    rw [cosimpDegen_degen n i j hij a, cosimpDegen_degen n i j hij b]
  face_degen_lt n i j hij s := by
    apply freeLoopSimplex_ext; intro a b
    dsimp only [freeLoopFace, freeLoopDegen]
    rw [cosimpDegen_face_lt n i j hij a, cosimpDegen_face_lt n i j hij b]
  face_degen_eq_left n i s := by
    apply freeLoopSimplex_ext; intro a b
    dsimp only [freeLoopFace, freeLoopDegen]
    rw [cosimpDegen_face_eq_left n i a, cosimpDegen_face_eq_left n i b]
  face_degen_eq_right n i s := by
    apply freeLoopSimplex_ext; intro a b
    dsimp only [freeLoopFace, freeLoopDegen]
    rw [cosimpDegen_face_eq_right n i a, cosimpDegen_face_eq_right n i b]
  face_degen_gt n i j hji s := by
    apply freeLoopSimplex_ext; intro a b
    dsimp only [freeLoopFace, freeLoopDegen]
    rw [cosimpDegen_face_gt n i j hji a, cosimpDegen_face_gt n i j hji b]

private theorem freeLoopHorn_agree_lt (m : Nat) (k : Fin (m + 4))
    (h : Horn freeLoopSimplicialSet (m + 2) k)
    (r₁ r₂ : Fin (m + 4)) (hlt : r₁.val < r₂.val) (hr₁ : r₁ ≠ k) (hr₂ : r₂ ≠ k)
    (x y : Fin (m + 4)) (hx₁ : x ≠ r₁) (hy₁ : y ≠ r₁) (hx₂ : x ≠ r₂) (hy₂ : y ≠ r₂) :
    (h.faceVal r₁ hr₁).val (unface (m + 2) r₁ x hx₁) (unface (m + 2) r₁ y hy₁) =
    (h.faceVal r₂ hr₂).val (unface (m + 2) r₂ x hx₂) (unface (m + 2) r₂ y hy₂) := by
  let i0 : Fin (m + 3) := ⟨r₁.val, by omega⟩
  let j0 : Fin (m + 3) := ⟨r₂.val - 1, by omega⟩
  have hi0 : i0.castSucc = r₁ := Fin.ext rfl
  have hj0 : j0.succ = r₂ := Fin.ext (by simp only [Fin.val_succ, j0]; omega)
  have hc := h.compat i0 j0 (by dsimp only [i0, j0]; omega) (hi0.symm ▸ hr₁) (hj0.symm ▸ hr₂)
  let x2 := unface (m + 2) r₂ x hx₂
  let y2 := unface (m + 2) r₂ y hy₂
  have hx2_ne : x2 ≠ i0 := unface_ne_lt hlt hx₁ hx₂
  have hy2_ne : y2 ≠ i0 := unface_ne_lt hlt hy₁ hy₂
  let zx := unface (m + 1) i0 x2 hx2_ne
  let zy := unface (m + 1) i0 y2 hy2_ne
  have hvc := congrArg (fun s => s.val zx zy) hc
  dsimp only [freeLoopSimplicialSet, freeLoopFace] at hvc
  have hLx : cosimpFace (m + 1) i0 zx = x2 := cosimpFace_unface (m + 1) i0 x2 hx2_ne
  have hLy : cosimpFace (m + 1) i0 zy = y2 := cosimpFace_unface (m + 1) i0 y2 hy2_ne
  have hRx : cosimpFace (m + 1) j0 zx = unface (m + 2) r₁ x hx₁ := cosimpFace_unface_pair hlt hx₁ hx₂
  have hRy : cosimpFace (m + 1) j0 zy = unface (m + 2) r₁ y hy₁ := cosimpFace_unface_pair hlt hy₁ hy₂
  have heq1 : h.faceVal j0.succ (hj0.symm ▸ hr₂) = h.faceVal r₂ hr₂ := horn_faceVal_congr h hj0 _ _
  have heq2 : h.faceVal i0.castSucc (hi0.symm ▸ hr₁) = h.faceVal r₁ hr₁ := horn_faceVal_congr h hi0 _ _
  rw [heq1, heq2, hLx, hLy, hRx, hRy] at hvc
  exact hvc.symm

private theorem freeLoopHorn_agree (m : Nat) (k : Fin (m + 4))
    (h : Horn freeLoopSimplicialSet (m + 2) k)
    (r₁ r₂ : Fin (m + 4)) (hr₁ : r₁ ≠ k) (hr₂ : r₂ ≠ k)
    (x y : Fin (m + 4)) (hx₁ : x ≠ r₁) (hy₁ : y ≠ r₁) (hx₂ : x ≠ r₂) (hy₂ : y ≠ r₂) :
    (h.faceVal r₁ hr₁).val (unface (m + 2) r₁ x hx₁) (unface (m + 2) r₁ y hy₁) =
    (h.faceVal r₂ hr₂).val (unface (m + 2) r₂ x hx₂) (unface (m + 2) r₂ y hy₂) := by
  if heq : r₁ = r₂ then
    subst heq; rfl
  else
    have hne : r₁.val ≠ r₂.val := fun e => heq (Fin.ext e)
    if hlt : r₁.val < r₂.val then
      exact freeLoopHorn_agree_lt m k h r₁ r₂ hlt hr₁ hr₂ x y hx₁ hy₁ hx₂ hy₂
    else
      exact (freeLoopHorn_agree_lt m k h r₂ r₁ (by omega) hr₂ hr₁ x y hx₂ hy₂ hx₁ hy₁).symm

private def mkFreeLoop2 (e01 e12 e02 : Bool) : FreeLoopSimplex 2 where
  val i j :=
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => e01
    | ⟨1, _⟩, ⟨2, _⟩ => e12
    | ⟨0, _⟩, ⟨2, _⟩ => e02
    | _, _ => false
  diag_false i j hji := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only at hji; omega
    | ⟨0, _⟩, ⟨2, _⟩ => dsimp only at hji; omega
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨2, _⟩ => dsimp only at hji; omega
    | ⟨2, _⟩, ⟨0, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl

private def freeLoopFill :
    ∀ (n : Nat) (k : Fin (n + 2)) (h : Horn freeLoopSimplicialSet n k),
      HornFiller freeLoopSimplicialSet n k h
  | 0, _, h =>
    { simplex := { val := fun _ _ => false, diag_false := fun _ _ _ => rfl }
      fills := fun i hi => by
        apply freeLoopSimplex_ext; intro a b
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ => exact ((h.faceVal i hi).diag_false ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0)).symm }
  | 1, k, h =>
    match k with
    | ⟨0, _⟩ =>
      let e01 := (h.faceVal ⟨2, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))).val ⟨0, by omega⟩ ⟨1, by omega⟩
      let e02 := (h.faceVal ⟨1, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))).val ⟨0, by omega⟩ ⟨1, by omega⟩
      { simplex := mkFreeLoop2 e01 false e02
        fills := fun i hi => by
          match i with
          | ⟨0, _⟩ => exact absurd rfl hi
          | ⟨1, _⟩ =>
            apply freeLoopSimplex_ext; intro a b
            match a, b with
            | ⟨0, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨1, by omega⟩ hi).diag_false _ _ (Nat.le_refl 0)).symm
            | ⟨0, _⟩, ⟨1, _⟩ => rfl
            | ⟨1, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨1, by omega⟩ hi).diag_false _ _ (Nat.zero_le 1)).symm
            | ⟨1, _⟩, ⟨1, _⟩ => exact ((h.faceVal ⟨1, by omega⟩ hi).diag_false _ _ (Nat.le_refl 1)).symm
          | ⟨2, _⟩ =>
            apply freeLoopSimplex_ext; intro a b
            match a, b with
            | ⟨0, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨2, by omega⟩ hi).diag_false _ _ (Nat.le_refl 0)).symm
            | ⟨0, _⟩, ⟨1, _⟩ => rfl
            | ⟨1, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨2, by omega⟩ hi).diag_false _ _ (Nat.zero_le 1)).symm
            | ⟨1, _⟩, ⟨1, _⟩ => exact ((h.faceVal ⟨2, by omega⟩ hi).diag_false _ _ (Nat.le_refl 1)).symm }
    | ⟨1, _⟩ =>
      let e01 := (h.faceVal ⟨2, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))).val ⟨0, by omega⟩ ⟨1, by omega⟩
      let e12 := (h.faceVal ⟨0, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))).val ⟨0, by omega⟩ ⟨1, by omega⟩
      { simplex := mkFreeLoop2 e01 e12 false
        fills := fun i hi => by
          match i with
          | ⟨0, _⟩ =>
            apply freeLoopSimplex_ext; intro a b
            match a, b with
            | ⟨0, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨0, by omega⟩ hi).diag_false _ _ (Nat.le_refl 0)).symm
            | ⟨0, _⟩, ⟨1, _⟩ => rfl
            | ⟨1, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨0, by omega⟩ hi).diag_false _ _ (Nat.zero_le 1)).symm
            | ⟨1, _⟩, ⟨1, _⟩ => exact ((h.faceVal ⟨0, by omega⟩ hi).diag_false _ _ (Nat.le_refl 1)).symm
          | ⟨1, _⟩ => exact absurd rfl hi
          | ⟨2, _⟩ =>
            apply freeLoopSimplex_ext; intro a b
            match a, b with
            | ⟨0, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨2, by omega⟩ hi).diag_false _ _ (Nat.le_refl 0)).symm
            | ⟨0, _⟩, ⟨1, _⟩ => rfl
            | ⟨1, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨2, by omega⟩ hi).diag_false _ _ (Nat.zero_le 1)).symm
            | ⟨1, _⟩, ⟨1, _⟩ => exact ((h.faceVal ⟨2, by omega⟩ hi).diag_false _ _ (Nat.le_refl 1)).symm }
    | ⟨2, _⟩ =>
      let e12 := (h.faceVal ⟨0, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))).val ⟨0, by omega⟩ ⟨1, by omega⟩
      let e02 := (h.faceVal ⟨1, by omega⟩ (fin_ne_of_val_ne (by dsimp only; omega))).val ⟨0, by omega⟩ ⟨1, by omega⟩
      { simplex := mkFreeLoop2 false e12 e02
        fills := fun i hi => by
          match i with
          | ⟨0, _⟩ =>
            apply freeLoopSimplex_ext; intro a b
            match a, b with
            | ⟨0, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨0, by omega⟩ hi).diag_false _ _ (Nat.le_refl 0)).symm
            | ⟨0, _⟩, ⟨1, _⟩ => rfl
            | ⟨1, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨0, by omega⟩ hi).diag_false _ _ (Nat.zero_le 1)).symm
            | ⟨1, _⟩, ⟨1, _⟩ => exact ((h.faceVal ⟨0, by omega⟩ hi).diag_false _ _ (Nat.le_refl 1)).symm
          | ⟨1, _⟩ =>
            apply freeLoopSimplex_ext; intro a b
            match a, b with
            | ⟨0, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨1, by omega⟩ hi).diag_false _ _ (Nat.le_refl 0)).symm
            | ⟨0, _⟩, ⟨1, _⟩ => rfl
            | ⟨1, _⟩, ⟨0, _⟩ => exact ((h.faceVal ⟨1, by omega⟩ hi).diag_false _ _ (Nat.zero_le 1)).symm
            | ⟨1, _⟩, ⟨1, _⟩ => exact ((h.faceVal ⟨1, by omega⟩ hi).diag_false _ _ (Nat.le_refl 1)).symm
          | ⟨2, _⟩ => exact absurd rfl hi }
  | m + 2, k, h =>
    let valF : Fin (m + 4) → Fin (m + 4) → Bool := fun i j =>
      let r := pickOther3 m k i j
      (h.faceVal r.1 r.2.1).val
        (unface (m + 2) r.1 i r.2.2.1.symm)
        (unface (m + 2) r.1 j r.2.2.2.symm)
    { simplex :=
        { val := valF
          diag_false := fun i j hji => by
            let r := pickOther3 m k i j
            exact (h.faceVal r.1 r.2.1).diag_false _ _
              (unface_mono (m + 2) r.1 j i r.2.2.2.symm r.2.2.1.symm hji) }
      fills := fun r hr => by
        apply freeLoopSimplex_ext; intro a b
        dsimp only [freeLoopSimplicialSet, freeLoopFace, valF]
        let p := pickOther3 m k (cosimpFace (m + 2) r a) (cosimpFace (m + 2) r b)
        have h1 := freeLoopHorn_agree m k h p.1 r p.2.1 hr
          (cosimpFace (m + 2) r a) (cosimpFace (m + 2) r b)
          p.2.2.1.symm p.2.2.2.symm (cosimpFace_ne (m + 2) r a) (cosimpFace_ne (m + 2) r b)
        rw [unface_cosimpFace, unface_cosimpFace] at h1
        exact h1 }

private def freeLoopKan : KanComplex where
  toSimplicialSet := freeLoopSimplicialSet
  fill := freeLoopFill

private def mkFreeLoop1 (b : Bool) : FreeLoopSimplex 1 where
  val i j := match i, j with | ⟨0, _⟩, ⟨1, _⟩ => b | _, _ => false
  diag_false i j hji := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only at hji; omega
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl

private def freeLoopBis (b : Bool) : KanBisection freeLoopKan.toSimplicialSet where
  sectionMap _ := mkFreeLoop1 b
  src_eq x := by
    apply freeLoopSimplex_ext; intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (x.diag_false ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0)).symm
  tgtBijection := (autGroupStruct (FreeLoopSimplex 0)).one
  tgt_eq x := by
    apply freeLoopSimplex_ext; intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (x.diag_false ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl 0)).symm

private theorem freeLoop_isComposite (b₁ b₂ b₃ : Bool) :
    IsComposite freeLoopKan.toSimplicialSet (freeLoopBis b₁) (freeLoopBis b₂) (freeLoopBis b₃) := by
  intro _
  refine ⟨mkFreeLoop2 b₂ b₁ b₃, ?_, ?_, ?_⟩
  · apply freeLoopSimplex_ext; intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl
  · apply freeLoopSimplex_ext; intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl
  · apply freeLoopSimplex_ext; intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl

private theorem freeLoop_strictness_obstruction :
    ∃ (K : KanComplex) (σ₁ σ₂ τ₁ τ₂ : KanBisection K.toSimplicialSet),
      IsComposite K.toSimplicialSet σ₁ σ₂ τ₁ ∧
      IsComposite K.toSimplicialSet σ₁ σ₂ τ₂ ∧
      τ₁.sectionMap ≠ τ₂.sectionMap := by
  refine ⟨freeLoopKan, freeLoopBis false, freeLoopBis false, freeLoopBis false, freeLoopBis true,
    freeLoop_isComposite false false false, freeLoop_isComposite false false true, ?_⟩
  intro h
  let x0 : FreeLoopSimplex 0 := { val := fun _ _ => false, diag_false := fun _ _ _ => rfl }
  have h1 := congrArg (fun f => (f x0).val ⟨0, by omega⟩ ⟨1, by omega⟩) h
  exact Bool.noConfusion h1

end MO127844Proof

/-! ### Section 5: Main Theorem Proof -/

theorem OMA.solution : type_of% @OMA.S_mo_127844.main :=
  ⟨fun G => ⟨MO127844Proof.groupoidBisGroupStruct G, rfl, rfl, rfl⟩,
   fun X =>
     ⟨MO127844Proof.bisHomotopic_refl X,
      MO127844Proof.bisHomotopic_symm X,
      MO127844Proof.bisHomotopic_trans X,
      MO127844Proof.bisHomotopic_tgt X.toSimplicialSet,
      fun σ₁ σ₂ => ⟨MO127844Proof.kanBisMul X σ₁ σ₂, MO127844Proof.kanBisMul_isComposite X σ₁ σ₂⟩,
      fun _ _ _ _ _ _ h1 h2 hc hc' => MO127844Proof.isComposite_congr X h1 h2 hc hc',
      ⟨MO127844Proof.bisGroupStruct X, MO127844Proof.bisGroupToAut X, rfl,
       MO127844Proof.bisGroupMul_of_isComposite X, fun _ => rfl⟩⟩,
   fun G =>
     ⟨MO127844Proof.nerveKanComplex G,
      MO127844Proof.groupoidBisGroupStruct G,
      MO127844Proof.bisGroupStruct (MO127844Proof.nerveKanComplex G),
      MO127844Proof.nerveKanComplex_isNerve G,
      rfl, rfl, rfl,
      MO127844Proof.nerve_bisHomotopic_iff G,
      MO127844Proof.bisGroupMul_of_isComposite (MO127844Proof.nerveKanComplex G),
      ⟨MO127844Proof.nerveBisGroupIso G⟩⟩,
   MO127844Proof.freeLoop_strictness_obstruction⟩
