import OMAStatements.S_mo_313189
import Mathlib.Init

/-!
# Proof of `mo-313189`: Homotopy Functor Calculus vs. Functor Calculus in Additive Categories

Constructive proof (sole import `Mathlib.Init`, zero `Classical.choice`, axioms
`[propext, Quot.sound]`) of all four pillars of `OMA.S_mo_313189.main`:
1. Cross-effect idempotent orthogonality and additivity characterization in arbitrary `AddCat`.
2. Non-existence of a cokernel for `2 : ℤ[0] → ℤ[0]` in the homotopy category `Ho(Ch_≥0(ℤ))`.
3. Coincidence of `P₁^JM` and `P₁^G` on (a) additive suspension-commuting functors and
   (b) the concrete non-additive quadratic graded tensor-square functor `T₂(X) = X ⊗_ℤ X`.
4. Sharpness via the additive 0-truncation functor `τ₀` separating `P₁^JM` from `P₁^G`.
-/

namespace OMA.P_mo_313189

open OMA.S_mo_313189

/-! ### Section 0: Abelian Group & Additive Category Toolkit -/

private theorem ab_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_neg_cancel (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

private theorem ab_neg_eq_of_add_zero (G : AbGrp) {a b : G.Carrier} (h : G.add a b = G.zero) :
    a = G.neg b := by
  have h1 := congrArg (fun z => G.add z (G.neg b)) h
  rw [G.add_assoc, ab_add_neg_cancel, ab_add_zero, G.zero_add] at h1
  exact h1

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero :=
  (ab_neg_eq_of_add_zero G (G.zero_add G.zero)).symm

private theorem ab_neg_add (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm
  apply ab_neg_eq_of_add_zero
  calc G.add (G.add (G.neg a) (G.neg b)) (G.add a b)
      = G.add (G.neg a) (G.add (G.neg b) (G.add a b)) := G.add_assoc _ _ _
    _ = G.add (G.neg a) (G.add a (G.add (G.neg b) b)) := by
          rw [← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a, G.add_assoc]
    _ = G.add (G.neg a) (G.add a G.zero) := by rw [G.neg_add_cancel]
    _ = G.add (G.neg a) a := by rw [ab_add_zero]
    _ = G.zero := G.neg_add_cancel a

private theorem ab_eq_of_sub_eq_zero (G : AbGrp) {a b : G.Carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 := congrArg (fun z => G.add z b) h
  rw [G.add_assoc, G.neg_add_cancel, ab_add_zero, G.zero_add] at h1
  exact h1

private theorem abHom_map_zero {A B : AbGrp} (φ : AbHom A B) : φ.toFun A.zero = B.zero := by
  have h0 : B.add (φ.toFun A.zero) (φ.toFun A.zero) = φ.toFun A.zero := by
    rw [← φ.map_add, A.zero_add]
  have h1 := congrArg (B.add (B.neg (φ.toFun A.zero))) h0
  rw [← B.add_assoc, B.neg_add_cancel, B.zero_add] at h1
  exact h1

private theorem abHom_map_neg {A B : AbGrp} (φ : AbHom A B) (a : A.Carrier) :
    φ.toFun (A.neg a) = B.neg (φ.toFun a) := by
  apply ab_neg_eq_of_add_zero
  rw [← φ.map_add, A.neg_add_cancel, abHom_map_zero]

private theorem addCat_comp_zero_left (C : AddCat) {X Y Z : C.Obj} (f : (C.Hom X Y).Carrier) :
    C.comp (C.Hom Y Z).zero f = (C.Hom X Z).zero := by
  have h0 : (C.Hom X Z).add (C.comp (C.Hom Y Z).zero f) (C.comp (C.Hom Y Z).zero f) =
      C.comp (C.Hom Y Z).zero f := by
    rw [← C.comp_add_left, (C.Hom Y Z).zero_add]
  have h1 := congrArg ((C.Hom X Z).add ((C.Hom X Z).neg (C.comp (C.Hom Y Z).zero f))) h0
  rw [← (C.Hom X Z).add_assoc, (C.Hom X Z).neg_add_cancel, (C.Hom X Z).zero_add] at h1
  exact h1

private theorem addCat_comp_zero_right (C : AddCat) {X Y Z : C.Obj} (g : (C.Hom Y Z).Carrier) :
    C.comp g (C.Hom X Y).zero = (C.Hom X Z).zero := by
  have h0 : (C.Hom X Z).add (C.comp g (C.Hom X Y).zero) (C.comp g (C.Hom X Y).zero) =
      C.comp g (C.Hom X Y).zero := by
    rw [← C.comp_add_right, (C.Hom X Y).zero_add]
  have h1 := congrArg ((C.Hom X Z).add ((C.Hom X Z).neg (C.comp g (C.Hom X Y).zero))) h0
  rw [← (C.Hom X Z).add_assoc, (C.Hom X Z).neg_add_cancel, (C.Hom X Z).zero_add] at h1
  exact h1

private theorem addCat_comp_neg_left (C : AddCat) {X Y Z : C.Obj}
    (g : (C.Hom Y Z).Carrier) (f : (C.Hom X Y).Carrier) :
    C.comp ((C.Hom Y Z).neg g) f = (C.Hom X Z).neg (C.comp g f) := by
  apply ab_neg_eq_of_add_zero
  rw [← C.comp_add_left, (C.Hom Y Z).neg_add_cancel, addCat_comp_zero_left]

private theorem addCat_comp_neg_right (C : AddCat) {X Y Z : C.Obj}
    (g : (C.Hom Y Z).Carrier) (f : (C.Hom X Y).Carrier) :
    C.comp g ((C.Hom X Y).neg f) = (C.Hom X Z).neg (C.comp g f) := by
  apply ab_neg_eq_of_add_zero
  rw [← C.comp_add_right, (C.Hom X Y).neg_add_cancel, addCat_comp_zero_right]

private theorem abHom_ext {A B : AbGrp} {f g : AbHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

private theorem chainMap_ext {X Y : ChainCpx} {f g : ChainMap X Y}
    (h : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  cases f
  cases g
  congr
  funext n
  exact abHom_ext (h n)

/-! ### Section 1: Pillar 1 — Cross-Effect Idempotent & Additivity Characterization -/

private theorem pillar1_cross_effect (C D : AddCat) (F : ReducedFunctor C D) :
    (∀ X Y : C.Obj,
      let e := crossEffectIdem F X Y
      let p₁ := F.map (C.comp (C.inl X Y) (C.fst X Y))
      let p₂ := F.map (C.comp (C.inr X Y) (C.snd X Y))
      D.comp e e = e ∧
      D.comp p₁ e = (D.Hom _ _).zero ∧ D.comp e p₁ = (D.Hom _ _).zero ∧
      D.comp p₂ e = (D.Hom _ _).zero ∧ D.comp e p₂ = (D.Hom _ _).zero) ∧
    (IsAdditiveFunctor F ↔ ∀ X Y : C.Obj, crossEffectIdem F X Y = (D.Hom _ _).zero) := by
  constructor
  · intro X Y
    let XY := C.biproduct X Y
    let H := D.Hom (F.obj XY) (F.obj XY)
    let p₁ := F.map (C.comp (C.inl X Y) (C.fst X Y))
    let p₂ := F.map (C.comp (C.inr X Y) (C.snd X Y))
    let e := crossEffectIdem F X Y
    have hp₁₁ : D.comp p₁ p₁ = p₁ := by
      dsimp only [p₁]
      rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.fst X Y), C.fst_inl, C.id_comp]
    have hp₂₂ : D.comp p₂ p₂ = p₂ := by
      dsimp only [p₂]
      rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.snd X Y), C.snd_inr, C.id_comp]
    have hp₁₂ : D.comp p₁ p₂ = H.zero := by
      dsimp only [p₁, p₂, H]
      rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.fst X Y), C.fst_inr,
          addCat_comp_zero_left, addCat_comp_zero_right, F.map_zero]
    have hp₂₁ : D.comp p₂ p₁ = H.zero := by
      dsimp only [p₁, p₂, H]
      rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.snd X Y), C.snd_inl,
          addCat_comp_zero_left, addCat_comp_zero_right, F.map_zero]
    have hp₁e : D.comp p₁ e = H.zero := by
      dsimp only [e, crossEffectIdem]
      rw [D.comp_add_right, D.comp_id, addCat_comp_neg_right, D.comp_add_right,
          hp₁₁, hp₁₂, ab_add_zero, ab_add_neg_cancel]
    have hep₁ : D.comp e p₁ = H.zero := by
      dsimp only [e, crossEffectIdem]
      rw [D.comp_add_left, D.id_comp, addCat_comp_neg_left, D.comp_add_left,
          hp₁₁, hp₂₁, ab_add_zero, ab_add_neg_cancel]
    have hp₂e : D.comp p₂ e = H.zero := by
      dsimp only [e, crossEffectIdem]
      rw [D.comp_add_right, D.comp_id, addCat_comp_neg_right, D.comp_add_right,
          hp₂₁, hp₂₂, H.zero_add, ab_add_neg_cancel]
    have hep₂ : D.comp e p₂ = H.zero := by
      dsimp only [e, crossEffectIdem]
      rw [D.comp_add_left, D.id_comp, addCat_comp_neg_left, D.comp_add_left,
          hp₁₂, hp₂₂, H.zero_add, ab_add_neg_cancel]
    have hee : D.comp e e = e := by
      calc D.comp e e
          = D.comp (H.add (D.id (F.obj XY)) (H.neg (H.add p₁ p₂))) e := rfl
        _ = H.add (D.comp (D.id (F.obj XY)) e) (D.comp (H.neg (H.add p₁ p₂)) e) :=
              D.comp_add_left _ _ _
        _ = H.add e (H.neg (H.add (D.comp p₁ e) (D.comp p₂ e))) := by
              rw [D.id_comp, addCat_comp_neg_left, D.comp_add_left]
        _ = H.add e (H.neg (H.add H.zero H.zero)) := by rw [hp₁e, hp₂e]
        _ = e := by rw [H.zero_add, ab_neg_zero, ab_add_zero]
    exact ⟨hee, hp₁e, hep₁, hp₂e, hep₂⟩
  · constructor
    · intro hadd X Y
      dsimp only [crossEffectIdem]
      rw [← hadd, C.biprod_id, F.map_id, ab_add_neg_cancel]
    · intro hcr X Y f g
      have hid : D.id (F.obj (C.biproduct Y Y)) =
          (D.Hom (F.obj (C.biproduct Y Y)) (F.obj (C.biproduct Y Y))).add
            (F.map (C.comp (C.inl Y Y) (C.fst Y Y)))
            (F.map (C.comp (C.inr Y Y) (C.snd Y Y))) :=
        ab_eq_of_sub_eq_zero _ (hcr Y Y)
      let nabla := (C.Hom (C.biproduct Y Y) Y).add (C.fst Y Y) (C.snd Y Y)
      let pair := (C.Hom X (C.biproduct Y Y)).add (C.comp (C.inl Y Y) f) (C.comp (C.inr Y Y) g)
      have hfst_pair : C.comp (C.fst Y Y) pair = f := by
        dsimp only [pair]
        rw [C.comp_add_right, ← C.comp_assoc, ← C.comp_assoc, C.fst_inl, C.fst_inr,
            C.id_comp, addCat_comp_zero_left, ab_add_zero]
      have hsnd_pair : C.comp (C.snd Y Y) pair = g := by
        dsimp only [pair]
        rw [C.comp_add_right, ← C.comp_assoc, ← C.comp_assoc, C.snd_inl, C.snd_inr,
            C.id_comp, addCat_comp_zero_left, (C.Hom X Y).zero_add]
      have hnabla_inl : C.comp nabla (C.inl Y Y) = C.id Y := by
        dsimp only [nabla]
        rw [C.comp_add_left, C.fst_inl, C.snd_inl, ab_add_zero]
      have hnabla_inr : C.comp nabla (C.inr Y Y) = C.id Y := by
        dsimp only [nabla]
        rw [C.comp_add_left, C.fst_inr, C.snd_inr, (C.Hom Y Y).zero_add]
      have hnabla_pair : C.comp nabla pair = (C.Hom X Y).add f g := by
        dsimp only [nabla]
        rw [C.comp_add_left, hfst_pair, hsnd_pair]
      calc F.map ((C.Hom X Y).add f g)
          = F.map (C.comp nabla pair) := by rw [hnabla_pair]
        _ = D.comp (F.map nabla) (F.map pair) := F.map_comp nabla pair
        _ = D.comp (F.map nabla) (D.comp (D.id (F.obj (C.biproduct Y Y))) (F.map pair)) := by
              rw [D.id_comp]
        _ = D.comp (F.map nabla)
              (D.comp ((D.Hom _ _).add (F.map (C.comp (C.inl Y Y) (C.fst Y Y)))
                                       (F.map (C.comp (C.inr Y Y) (C.snd Y Y))))
                      (F.map pair)) := by rw [hid]
        _ = (D.Hom (F.obj X) (F.obj Y)).add
              (D.comp (F.map nabla) (D.comp (F.map (C.comp (C.inl Y Y) (C.fst Y Y))) (F.map pair)))
              (D.comp (F.map nabla) (D.comp (F.map (C.comp (C.inr Y Y) (C.snd Y Y))) (F.map pair))) := by
              rw [D.comp_add_left, D.comp_add_right]
        _ = (D.Hom (F.obj X) (F.obj Y)).add
              (F.map (C.comp nabla (C.comp (C.comp (C.inl Y Y) (C.fst Y Y)) pair)))
              (F.map (C.comp nabla (C.comp (C.comp (C.inr Y Y) (C.snd Y Y)) pair))) := by
              rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ← F.map_comp]
        _ = (D.Hom (F.obj X) (F.obj Y)).add (F.map f) (F.map g) := by
              have h1 : C.comp nabla (C.comp (C.comp (C.inl Y Y) (C.fst Y Y)) pair) = f := by
                rw [C.comp_assoc (C.inl Y Y), hfst_pair, ← C.comp_assoc, hnabla_inl, C.id_comp]
              have h2 : C.comp nabla (C.comp (C.comp (C.inr Y Y) (C.snd Y Y)) pair) = g := by
                rw [C.comp_assoc (C.inr Y Y), hsnd_pair, ← C.comp_assoc, hnabla_inr, C.id_comp]
              rw [h1, h2]

/-! ### Section 2: Pillar 2 — Obstruction in `Ho(Ch_≥0(ℤ))` -/

/-- `ℤ/2ℤ` as an abelian group on `Bool` with `xor`. -/
private def z2AbGrp : AbGrp where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide

/-- The mapping cone `Cone(2) = (⋯ → 0 → ℤ —(×2)→ ℤ)` of `2 : ℤ[0] → ℤ[0]`. -/
private def coneTwo : ChainCpx where
  obj
    | 0 => intAbGrp
    | 1 => intAbGrp
    | _ + 2 => zeroAbGrp
  d
    | 0 => ⟨fun (x : Int) => Int.add x x, fun (x y : Int) => by
        change (x + y) + (x + y) = (x + x) + (y + y); omega⟩
    | 1 => ⟨fun (_ : Unit) => (0 : Int), fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  d_sq
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

/-- Canonical inclusion `i : ℤ[0] → Cone(2)`. -/
private def coneIncl : ChainMap Z0 coneTwo where
  f
    | 0 => ⟨fun (x : Int) => x, fun _ _ => rfl⟩
    | 1 => ⟨fun (_ : Unit) => (0 : Int), fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  comm
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

/-- The chain complex `ℤ/2[1]` concentrated in degree `1`. -/
private def z2Shift1 : ChainCpx where
  obj
    | 0 => zeroAbGrp
    | 1 => z2AbGrp
    | _ + 2 => zeroAbGrp
  d
    | 0 => ⟨fun _ => (), fun _ _ => rfl⟩
    | 1 => ⟨fun _ => false, fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  d_sq
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

private def intMod2 (x : Int) : Bool :=
  decide (x % 2 ≠ 0)

private theorem intMod2_add (x y : Int) :
    intMod2 (Int.add x y) = xor (intMod2 x) (intMod2 y) := by
  dsimp only [intMod2]
  change decide ((x + y) % 2 ≠ 0) = xor (decide (x % 2 ≠ 0)) (decide (y % 2 ≠ 0))
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
  · have hxy : (x + y) % 2 = 0 := by omega
    simp [hx0, hy0, hxy]
  · have hxy : (x + y) % 2 = 1 := by omega
    simp [hx0, hy1, hxy]
  · have hxy : (x + y) % 2 = 1 := by omega
    simp [hx1, hy0, hxy]
  · have hxy : (x + y) % 2 = 0 := by omega
    simp [hx1, hy1, hxy]

/-- Non-null-homotopic chain map `φ : Cone(2) → ℤ/2[1]` projecting degree `1` mod `2`. -/
private def coneToZ2 : ChainMap coneTwo z2Shift1 where
  f
    | 0 => ⟨fun _ => (), fun _ _ => rfl⟩
    | 1 => ⟨intMod2, intMod2_add⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  comm
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

private theorem chainHomotopic_comp_left {X Y Z : ChainCpx} (k : ChainMap Y Z)
    {f g : ChainMap X Y} (hfg : ChainHomotopic f g) :
    ChainHomotopic (chainComp k f) (chainComp k g) := by
  rcases hfg with ⟨h, h0, hsucc⟩
  refine ⟨fun n => ⟨fun x => (k.f (n + 1)).toFun ((h n).toFun x), fun x y => by
    rw [(h n).map_add, (k.f (n + 1)).map_add]⟩, ?_, ?_⟩
  · intro x
    dsimp only [chainComp]
    rw [← abHom_map_neg (k.f 0), ← (k.f 0).map_add, h0 x, k.comm]
  · intro n x
    dsimp only [chainComp]
    rw [← abHom_map_neg (k.f (n + 1)), ← (k.f (n + 1)).map_add, hsucc n x,
        (k.f (n + 1)).map_add, k.comm]

private theorem coneIncl_mulTwo_null :
    ChainHomotopic (chainComp coneIncl mulTwoZ0) (chainZero Z0 coneTwo) := by
  refine ⟨fun n => match n with
    | 0 => ⟨fun (x : Int) => x, fun _ _ => rfl⟩
    | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩, ?_, ?_⟩
  · intro (x : Int)
    change (x + x) + (-0) = x + x
    omega
  · intro n _
    cases n with
    | zero => rfl
    | succ _ => rfl

private theorem pillar2_no_ho_cokernel :
    ¬ ∃ (Q : ChainCpx) (q : ChainMap Z0 Q), IsHoCokernel mulTwoZ0 q := by
  rintro ⟨Q, q, hq2, huniv⟩
  -- Step 1: Extract the null-homotopy h0 : ℤ → Q_1 witnessing q_0(2x) = d_0(h_0(x))
  rcases hq2 with ⟨h, h0, _⟩
  have hq2_eq : ∀ x : Int, (Q.obj 0).add ((q.f 0).toFun (Int.add x x)) (Q.obj 0).zero =
      (Q.d 0).toFun ((h 0).toFun x) := by
    intro x
    have hx := h0 x
    dsimp only [chainComp, chainZero, mulTwoZ0] at hx
    rw [ab_neg_zero] at hx
    exact hx
  have hd_h0 : ∀ x : Int, (Q.d 0).toFun ((h 0).toFun x) = (q.f 0).toFun (Int.add x x) := by
    intro x
    have hx := hq2_eq x
    rw [ab_add_zero] at hx
    exact hx.symm
  -- Step 2: Build the induced chain map coneToQ : Cone(2) → Q with coneToQ ∘ coneIncl = q
  let coneToQ : ChainMap coneTwo Q := {
    f := fun n => match n with
      | 0 => q.f 0
      | 1 => h 0
      | k + 2 => ⟨fun _ => (Q.obj (k + 2)).zero, fun _ _ => ((Q.obj (k + 2)).zero_add _).symm⟩
    comm := fun n x => match n with
      | 0 => hd_h0 x
      | 1 => by
        have hz1 : (Q.d 1).toFun (Q.obj 2).zero = (Q.obj 1).zero := abHom_map_zero (Q.d 1)
        have hz2 : (h 0).toFun (0 : Int) = (Q.obj 1).zero := abHom_map_zero (h 0)
        change (Q.d 1).toFun (Q.obj 2).zero = (h 0).toFun (0 : Int)
        rw [hz1, hz2]
      | k + 2 => by
        change (Q.d (k + 2)).toFun (Q.obj (k + 3)).zero = (Q.obj (k + 2)).zero
        exact abHom_map_zero (Q.d (k + 2))
  }
  -- Step 3: Universal property of Q applied to coneIncl : ℤ[0] → Cone(2) yields u : Q → Cone(2)
  rcases (huniv coneTwo coneIncl coneIncl_mulTwo_null).1 with ⟨u, huq⟩
  -- Step 4: Analyze e := u ∘ coneToQ : Cone(2) → Cone(2)
  let e : ChainMap coneTwo coneTwo := chainComp u coneToQ
  -- From u ∘ q ~ coneIncl at degree 0 on 1 : ℤ, we get e_0(1) = 1 + 2k (odd)
  have he0_odd : ∃ k : Int, (e.f 0).toFun (1 : Int) = (1 : Int) + (k + k) := by
    rcases huq with ⟨hu, hu0, _⟩
    have h1 := hu0 (1 : Int)
    have hq_eq : (e.f 0).toFun (1 : Int) = ((chainComp u q).f 0).toFun (1 : Int) := rfl
    rw [← hq_eq] at h1
    let e0v : Int := (e.f 0).toFun (1 : Int)
    let kv : Int := (hu 0).toFun (1 : Int)
    refine ⟨kv, ?_⟩
    have h1' : e0v + (-1 : Int) = kv + kv := h1
    change e0v = (1 : Int) + (kv + kv)
    omega
  rcases he0_odd with ⟨k, hk⟩
  -- By chain map commutativity of e at degree 0 on 1 : ℤ, e_1(1) = 1 + 2k is also odd
  have he1_odd : (e.f 1).toFun (1 : Int) = (1 : Int) + (k + k) := by
    have hc := e.comm 0 (1 : Int)
    have hadd : (e.f 0).toFun (Int.add (1 : Int) (1 : Int)) =
        Int.add ((e.f 0).toFun (1 : Int)) ((e.f 0).toFun (1 : Int)) :=
      (e.f 0).map_add (1 : Int) (1 : Int)
    let e0v : Int := (e.f 0).toFun (1 : Int)
    let e1v : Int := (e.f 1).toFun (1 : Int)
    have hc' : e1v + e1v = ((e.f 0).toFun (Int.add (1 : Int) (1 : Int)) : Int) := hc
    rw [hadd] at hc'
    have hc'' : e1v + e1v = e0v + e0v := hc'
    have hk' : e0v = (1 : Int) + (k + k) := hk
    rw [hk'] at hc''
    change e1v = (1 : Int) + (k + k)
    omega
  -- Step 5: Both coneToZ2 ∘ u and 0 map q to ~ 0 in Ho(Ch_≥0(ℤ)), so by uniqueness they are homotopic
  have hcomp_zero : chainComp coneToZ2 coneIncl = chainZero Z0 z2Shift1 := by
    refine chainMap_ext fun n x => ?_
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ _ => rfl
  have hzero_null : ChainHomotopic (chainComp (chainZero Z0 z2Shift1) mulTwoZ0)
      (chainZero Z0 z2Shift1) := by
    refine ⟨fun n => match n with
      | 0 => ⟨fun _ => false, fun _ _ => rfl⟩
      | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩, ?_, ?_⟩
    · intro _; rfl
    · intro n _; cases n <;> rfl
  have hg1 : ChainHomotopic (chainComp (chainComp coneToZ2 u) q) (chainZero Z0 z2Shift1) := by
    have h1 := chainHomotopic_comp_left coneToZ2 huq
    rw [hcomp_zero] at h1
    exact h1
  have hg2 : ChainHomotopic (chainComp (chainZero Q z2Shift1) q) (chainZero Z0 z2Shift1) := by
    refine ⟨fun n => match n with
      | 0 => ⟨fun _ => false, fun _ _ => rfl⟩
      | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩, ?_, ?_⟩
    · intro _; rfl
    · intro n _; cases n <;> rfl
  have huniq := (huniv z2Shift1 (chainZero Z0 z2Shift1) hzero_null).2
    (chainComp coneToZ2 u) (chainZero Q z2Shift1) hg1 hg2
  -- Step 6: Evaluate the homotopy coneToZ2 ∘ u ~ 0 at degree 1 on y = h_0(1) to derive true = false
  rcases huniq with ⟨h', _, h'succ⟩
  have h1 := h'succ 0 ((h 0).toFun (1 : Int))
  have hlhs : ((coneToZ2.f 1).toFun ((u.f 1).toFun ((h 0).toFun (1 : Int))) : Bool) = true := by
    have heq : (u.f 1).toFun ((h 0).toFun (1 : Int)) = (e.f 1).toFun (1 : Int) := rfl
    change intMod2 ((u.f 1).toFun ((h 0).toFun (1 : Int))) = true
    rw [heq, he1_odd]
    dsimp only [intMod2]
    have hm : (1 + (k + k)) % 2 = 1 := by omega
    simp [hm]
  have hrhs : ((h' 0).toFun ((Q.d 0).toFun ((h 0).toFun (1 : Int))) : Bool) = false := by
    rw [hd_h0 (1 : Int)]
    have hqadd : (q.f 0).toFun (Int.add (1 : Int) (1 : Int)) =
        (Q.obj 0).add ((q.f 0).toFun (1 : Int)) ((q.f 0).toFun (1 : Int)) :=
      (q.f 0).map_add (1 : Int) (1 : Int)
    rw [hqadd, (h' 0).map_add]
    change xor ((h' 0).toFun ((q.f 0).toFun (1 : Int))) ((h' 0).toFun ((q.f 0).toFun (1 : Int))) = false
    cases ((h' 0).toFun ((q.f 0).toFun (1 : Int))) <;> rfl
  have h1' : xor ((coneToZ2.f 1).toFun ((u.f 1).toFun ((h 0).toFun (1 : Int)))) false =
      xor false ((h' 0).toFun ((Q.d 0).toFun ((h 0).toFun (1 : Int)))) := h1
  rw [hlhs, hrhs] at h1'
  cases h1'

/-! ### Section 3a: Pillar 3a — Coincidence on Additive Suspension-Commuting Functors -/

private theorem iterLoopMap_bijective :
    ∀ (k : Nat) {X Y : ChainCpx} (g : ChainMap X Y),
      (∀ n, IsBijective (g.f n).toFun) →
      ∀ n, IsBijective ((iterLoopMap k g).f n).toFun
  | 0, _, _, _, hg, n => hg n
  | k + 1, _, _, g, hg, n =>
    iterLoopMap_bijective k (chLoopMap g) (fun m => hg (m + 1)) n

private theorem pillar3a_additive_coincidence (F : ChFunctor) (A : GoodwillieAssembly F)
    (hcr : ∀ X Y, chCrossEffectIdem F X Y = chainZero _ _)
    (hα : ∀ X n, IsBijective ((A.α X).f n).toFun) :
    ∀ X n, JM1IsIdentityAt F X n ∧ G1IsIdentityAt F A X n := by
  intro X n
  constructor
  · intro w
    dsimp only [jmCounit]
    rw [hcr X X]
    dsimp only [chainComp, chainZero]
    exact abHom_map_zero ((F.map (chFold X)).f n)
  · intro k
    exact iterLoopMap_bijective k (A.α (iterSusp k X)) (hα (iterSusp k X)) n

/-! ### Section 3b: Pillar 3b — Constructive Tensor-Square Functor `T₂(X) = X ⊗_ℤ X` -/

/-- Formal tensor expressions for `A ⊗_ℤ B`. -/
private inductive TExpr (A B : AbGrp) where
  | zero : TExpr A B
  | pure : A.Carrier → B.Carrier → TExpr A B
  | add : TExpr A B → TExpr A B → TExpr A B
  | neg : TExpr A B → TExpr A B

/-- Defining relations for `A ⊗_ℤ B`. -/
private inductive TRel (A B : AbGrp) : TExpr A B → TExpr A B → Prop where
  | add_assoc (x y z : TExpr A B) :
      TRel A B (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y : TExpr A B) :
      TRel A B (.add x y) (.add y x)
  | zero_add (x : TExpr A B) :
      TRel A B (.add .zero x) x
  | neg_add_cancel (x : TExpr A B) :
      TRel A B (.add (.neg x) x) .zero
  | add_left (a₁ a₂ : A.Carrier) (b : B.Carrier) :
      TRel A B (.pure (A.add a₁ a₂) b) (.add (.pure a₁ b) (.pure a₂ b))
  | add_right (a : A.Carrier) (b₁ b₂ : B.Carrier) :
      TRel A B (.pure a (B.add b₁ b₂)) (.add (.pure a b₁) (.pure a b₂))
  | congr_add_left {x₁ x₂ : TExpr A B} (y : TExpr A B) :
      TRel A B x₁ x₂ → TRel A B (.add x₁ y) (.add x₂ y)
  | congr_add_right (x : TExpr A B) {y₁ y₂ : TExpr A B} :
      TRel A B y₁ y₂ → TRel A B (.add x y₁) (.add x y₂)
  | congr_neg {x₁ x₂ : TExpr A B} :
      TRel A B x₁ x₂ → TRel A B (.neg x₁) (.neg x₂)

/-- The tensor product `A ⊗_ℤ B` as a bundled abelian group (zero `Classical.choice`). -/
private def tensorAb (A B : AbGrp) : AbGrp where
  Carrier := Quot (TRel A B)
  zero := Quot.mk (TRel A B) .zero
  add := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk (TRel A B) (.add x y))
      (fun _ _ h => Quot.sound (TRel.congr_add_right x h)))
    (fun _ _ h => funext fun b =>
      Quot.inductionOn b (fun y => Quot.sound (TRel.congr_add_left y h)))
  neg := Quot.lift (fun x => Quot.mk (TRel A B) (.neg x))
    (fun _ _ h => Quot.sound (TRel.congr_neg h))
  add_assoc a b c := Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    Quot.inductionOn c fun z => Quot.sound (TRel.add_assoc x y z)
  add_comm a b := Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    Quot.sound (TRel.add_comm x y)
  zero_add a := Quot.inductionOn a fun x => Quot.sound (TRel.zero_add x)
  neg_add_cancel a := Quot.inductionOn a fun x => Quot.sound (TRel.neg_add_cancel x)

private def tPure {A B : AbGrp} (a : A.Carrier) (b : B.Carrier) : (tensorAb A B).Carrier :=
  Quot.mk (TRel A B) (.pure a b)

private theorem tPure_add_left {A B : AbGrp} (a₁ a₂ : A.Carrier) (b : B.Carrier) :
    tPure (A.add a₁ a₂) b = (tensorAb A B).add (tPure a₁ b) (tPure a₂ b) :=
  Quot.sound (TRel.add_left a₁ a₂ b)

private theorem tPure_add_right {A B : AbGrp} (a : A.Carrier) (b₁ b₂ : B.Carrier) :
    tPure a (B.add b₁ b₂) = (tensorAb A B).add (tPure a b₁) (tPure a b₂) :=
  Quot.sound (TRel.add_right a b₁ b₂)

private theorem tPure_zero_left {A B : AbGrp} (b : B.Carrier) :
    tPure A.zero b = (tensorAb A B).zero := by
  have h0 : (tensorAb A B).add (tPure A.zero b) (tPure A.zero b) = tPure A.zero b := by
    rw [← tPure_add_left, A.zero_add]
  have h1 := congrArg ((tensorAb A B).add ((tensorAb A B).neg (tPure A.zero b))) h0
  rw [← (tensorAb A B).add_assoc, (tensorAb A B).neg_add_cancel, (tensorAb A B).zero_add] at h1
  exact h1

private theorem tPure_zero_right {A B : AbGrp} (a : A.Carrier) :
    tPure a B.zero = (tensorAb A B).zero := by
  have h0 : (tensorAb A B).add (tPure a B.zero) (tPure a B.zero) = tPure a B.zero := by
    rw [← tPure_add_right, B.zero_add]
  have h1 := congrArg ((tensorAb A B).add ((tensorAb A B).neg (tPure a B.zero))) h0
  rw [← (tensorAb A B).add_assoc, (tensorAb A B).neg_add_cancel, (tensorAb A B).zero_add] at h1
  exact h1

private def tensorLiftAux {A B C : AbGrp} (f : A.Carrier → B.Carrier → C.Carrier) :
    TExpr A B → C.Carrier
  | .zero => C.zero
  | .pure a b => f a b
  | .add x y => C.add (tensorLiftAux f x) (tensorLiftAux f y)
  | .neg x => C.neg (tensorLiftAux f x)

private theorem tensorLiftAux_rel {A B C : AbGrp} (f : A.Carrier → B.Carrier → C.Carrier)
    (hl : ∀ a₁ a₂ b, f (A.add a₁ a₂) b = C.add (f a₁ b) (f a₂ b))
    (hr : ∀ a b₁ b₂, f a (B.add b₁ b₂) = C.add (f a b₁) (f a b₂))
    {x y : TExpr A B} (h : TRel A B x y) :
    tensorLiftAux f x = tensorLiftAux f y := by
  induction h with
  | add_assoc x y z => exact C.add_assoc _ _ _
  | add_comm x y => exact C.add_comm _ _
  | zero_add x => exact C.zero_add _
  | neg_add_cancel x => exact C.neg_add_cancel _
  | add_left a₁ a₂ b => exact hl a₁ a₂ b
  | add_right a b₁ b₂ => exact hr a b₁ b₂
  | congr_add_left y _ ih => exact congrArg (fun z => C.add z (tensorLiftAux f y)) ih
  | congr_add_right x _ ih => exact congrArg (C.add (tensorLiftAux f x)) ih
  | congr_neg _ ih => exact congrArg C.neg ih

/-- Universal property of `tensorAb`: bilinear maps lift to homomorphisms out of `A ⊗_ℤ B`. -/
private def tensorLift {A B C : AbGrp} (f : A.Carrier → B.Carrier → C.Carrier)
    (hl : ∀ a₁ a₂ b, f (A.add a₁ a₂) b = C.add (f a₁ b) (f a₂ b))
    (hr : ∀ a b₁ b₂, f a (B.add b₁ b₂) = C.add (f a b₁) (f a b₂)) :
    AbHom (tensorAb A B) C where
  toFun := Quot.lift (tensorLiftAux f) (fun _ _ h => tensorLiftAux_rel f hl hr h)
  map_add x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

/-- Functoriality `f ⊗ g : A ⊗ B → A' ⊗ B'`. -/
private def tensorMap {A A' B B' : AbGrp} (f : AbHom A A') (g : AbHom B B') :
    AbHom (tensorAb A B) (tensorAb A' B') :=
  tensorLift (fun a b => tPure (f.toFun a) (g.toFun b))
    (fun a₁ a₂ b => by rw [f.map_add, tPure_add_left])
    (fun a b₁ b₂ => by rw [g.map_add, tPure_add_right])

private theorem tensorMap_ext {A B C : AbGrp} (φ ψ : AbHom (tensorAb A B) C)
    (h : ∀ a b, φ.toFun (tPure a b) = ψ.toFun (tPure a b)) :
    ∀ x, φ.toFun x = ψ.toFun x := by
  intro x
  refine Quot.inductionOn x fun e => ?_
  induction e with
  | zero => exact (abHom_map_zero φ).trans (abHom_map_zero ψ).symm
  | pure a b => exact h a b
  | add e₁ e₂ ih₁ ih₂ =>
    let q₁ : (tensorAb A B).Carrier := Quot.mk (TRel A B) e₁
    let q₂ : (tensorAb A B).Carrier := Quot.mk (TRel A B) e₂
    change φ.toFun ((tensorAb A B).add q₁ q₂) = ψ.toFun ((tensorAb A B).add q₁ q₂)
    rw [φ.map_add, ψ.map_add, ih₁, ih₂]
  | neg e₁ ih₁ =>
    let q₁ : (tensorAb A B).Carrier := Quot.mk (TRel A B) e₁
    change φ.toFun ((tensorAb A B).neg q₁) = ψ.toFun ((tensorAb A B).neg q₁)
    rw [abHom_map_neg, abHom_map_neg, ih₁]

private theorem tensorMap_id (A B : AbGrp) (x : (tensorAb A B).Carrier) :
    (tensorMap ⟨fun a => a, fun _ _ => rfl⟩ ⟨fun b => b, fun _ _ => rfl⟩).toFun x = x :=
  tensorMap_ext
    (tensorMap ⟨fun a => a, fun _ _ => rfl⟩ ⟨fun b => b, fun _ _ => rfl⟩)
    ⟨fun z => z, fun _ _ => rfl⟩ (fun _ _ => rfl) x

private theorem tensorMap_comp {A A' A'' B B' B'' : AbGrp}
    (f₂ : AbHom A' A'') (f₁ : AbHom A A') (g₂ : AbHom B' B'') (g₁ : AbHom B B')
    (x : (tensorAb A B).Carrier) :
    (tensorMap f₂ g₂).toFun ((tensorMap f₁ g₁).toFun x) =
      (tensorMap ⟨fun a => f₂.toFun (f₁.toFun a), fun a₁ a₂ => by rw [f₁.map_add, f₂.map_add]⟩
                 ⟨fun b => g₂.toFun (g₁.toFun b), fun b₁ b₂ => by rw [g₁.map_add, g₂.map_add]⟩).toFun x := by
  let compHom : AbHom (tensorAb A B) (tensorAb A'' B'') :=
    ⟨fun z => (tensorMap f₂ g₂).toFun ((tensorMap f₁ g₁).toFun z),
     fun u v => by rw [(tensorMap f₁ g₁).map_add, (tensorMap f₂ g₂).map_add]⟩
  exact tensorMap_ext compHom
    (tensorMap ⟨fun a => f₂.toFun (f₁.toFun a), fun a₁ a₂ => by rw [f₁.map_add, f₂.map_add]⟩
               ⟨fun b => g₂.toFun (g₁.toFun b), fun b₁ b₂ => by rw [g₁.map_add, g₂.map_add]⟩)
    (fun _ _ => rfl) x

private theorem tensorMap_zero_left {A A' B B' : AbGrp} (g : AbHom B B')
    (x : (tensorAb A B).Carrier) :
    (tensorMap ⟨fun _ => A'.zero, fun _ _ => (A'.zero_add _).symm⟩ g).toFun x =
      (tensorAb A' B').zero := by
  let zHom : AbHom (tensorAb A B) (tensorAb A' B') :=
    ⟨fun _ => (tensorAb A' B').zero, fun _ _ => ((tensorAb A' B').zero_add _).symm⟩
  exact tensorMap_ext
    (tensorMap ⟨fun _ => A'.zero, fun _ _ => (A'.zero_add _).symm⟩ g)
    zHom (fun _ b => @tPure_zero_left A' B' (g.toFun b)) x

private theorem tensorMap_zero_right {A A' B B' : AbGrp} (f : AbHom A A')
    (x : (tensorAb A B).Carrier) :
    (tensorMap f ⟨fun _ => B'.zero, fun _ _ => (B'.zero_add _).symm⟩).toFun x =
      (tensorAb A' B').zero := by
  let zHom : AbHom (tensorAb A B) (tensorAb A' B') :=
    ⟨fun _ => (tensorAb A' B').zero, fun _ _ => ((tensorAb A' B').zero_add _).symm⟩
  exact tensorMap_ext
    (tensorMap f ⟨fun _ => B'.zero, fun _ _ => (B'.zero_add _).symm⟩)
    zHom (fun a _ => @tPure_zero_right A' B' (f.toFun a)) x

private def signNeg (k : Nat) (G : AbGrp) (x : G.Carrier) : G.Carrier :=
  if k % 2 = 0 then x else G.neg x

private theorem signNeg_add (k : Nat) (G : AbGrp) (x y : G.Carrier) :
    signNeg k G (G.add x y) = G.add (signNeg k G x) (signNeg k G y) := by
  dsimp only [signNeg]
  split
  · rfl
  · exact ab_neg_add G x y

private theorem signNeg_succ_cancel (k : Nat) (G : AbGrp) (x : G.Carrier) :
    G.add (signNeg (k + 1) G x) (signNeg k G x) = G.zero := by
  dsimp only [signNeg]
  have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h with h0 | h1
  · have h1' : (k + 1) % 2 ≠ 0 := by omega
    rw [if_neg h1', if_pos h0, G.neg_add_cancel]
  · have h0' : (k + 1) % 2 = 0 := by omega
    have h1' : k % 2 ≠ 0 := by omega
    rw [if_pos h0', if_neg h1', ab_add_neg_cancel]

private theorem signNeg_hom (k : Nat) {A B : AbGrp} (φ : AbHom A B) (x : A.Carrier) :
    φ.toFun (signNeg k A x) = signNeg k B (φ.toFun x) := by
  dsimp only [signNeg]
  split
  · rfl
  · exact abHom_map_neg φ x

/-- Finite direct sum `∏_{i : Fin (n + 1)} F i` as an abelian group. -/
private def finSumAb (n : Nat) (F : Fin (n + 1) → AbGrp) : AbGrp where
  Carrier := ∀ i : Fin (n + 1), (F i).Carrier
  zero := fun i => (F i).zero
  add u v := fun i => (F i).add (u i) (v i)
  neg u := fun i => (F i).neg (u i)
  add_assoc u v w := funext fun i => (F i).add_assoc (u i) (v i) (w i)
  add_comm u v := funext fun i => (F i).add_comm (u i) (v i)
  zero_add u := funext fun i => (F i).zero_add (u i)
  neg_add_cancel u := funext fun i => (F i).neg_add_cancel (u i)

private def abCast {A B : AbGrp} (h : A = B) : AbHom A B where
  toFun a := h ▸ a
  map_add a₁ a₂ := by cases h; rfl

private def chDiffAt (X : ChainCpx) {a b : Nat} (h : a = b + 1) : AbHom (X.obj a) (X.obj b) where
  toFun x := (X.d b).toFun (congrArg X.obj h ▸ x)
  map_add x₁ x₂ := by cases h; exact (X.d b).map_add x₁ x₂

private theorem chDiffAt_sq (X : ChainCpx) {a b c : Nat} (h₁ : a = b + 1) (h₂ : b = c + 1)
    (x : (X.obj a).Carrier) :
    (chDiffAt X h₂).toFun ((chDiffAt X h₁).toFun x) = (X.obj c).zero := by
  cases h₁
  cases h₂
  exact X.d_sq c x

private theorem chDiffAt_cast_comm (X : ChainCpx) {a b c d : Nat}
    (h₁ : a = b + 1) (h₂ : b = c) (h₃ : a = d) (h₄ : d = c + 1)
    (x : (X.obj a).Carrier) :
    (abCast (congrArg X.obj h₂)).toFun ((chDiffAt X h₁).toFun x) =
      (chDiffAt X h₄).toFun ((abCast (congrArg X.obj h₃)).toFun x) := by
  cases h₂
  cases h₃
  rfl

private theorem chDiffAt_map_comm {X Y : ChainCpx} (f : ChainMap X Y) {a b : Nat} (h : a = b + 1)
    (x : (X.obj a).Carrier) :
    (f.f b).toFun ((chDiffAt X h).toFun x) = (chDiffAt Y h).toFun ((f.f a).toFun x) := by
  cases h
  exact (f.comm b x).symm

private theorem abCast_map_comm {X Y : ChainCpx} (f : ChainMap X Y) {a b : Nat} (h : a = b)
    (x : (X.obj a).Carrier) :
    (f.f b).toFun ((abCast (congrArg X.obj h)).toFun x) =
      (abCast (congrArg Y.obj h)).toFun ((f.f a).toFun x) := by
  cases h
  rfl

private theorem signNeg_zero (k : Nat) (G : AbGrp) : signNeg k G G.zero = G.zero := by
  dsimp only [signNeg]
  split
  · rfl
  · exact ab_neg_zero G

/-- Graded tensor square `(X ⊗_ℤ X)_n = ⨁_{i=0}^n X_i ⊗_ℤ X_{n-i}` with Koszul differential. -/
private def tensorSqObj (X : ChainCpx) : ChainCpx where
  obj n := finSumAb n (fun i => tensorAb (X.obj i.1) (X.obj (n - i.1)))
  d n := {
    toFun := fun v k =>
      let G := tensorAb (X.obj k.1) (X.obj (n - k.1))
      let i₁ : Fin (n + 2) := ⟨k.1 + 1, by omega⟩
      let i₂ : Fin (n + 2) := ⟨k.1, by omega⟩
      let hsub₁ : n + 1 - (k.1 + 1) = n - k.1 := by omega
      let hsub₂ : n + 1 - k.1 = (n - k.1) + 1 := by omega
      let term₁ : G.Carrier :=
        (tensorMap (X.d k.1) (abCast (congrArg X.obj hsub₁))).toFun (v i₁)
      let term₂ : G.Carrier :=
        signNeg k.1 G
          ((tensorMap ⟨fun a => a, fun _ _ => rfl⟩ (chDiffAt X hsub₂)).toFun (v i₂))
      G.add term₁ term₂
    map_add := fun u v => by
      funext k
      let G := tensorAb (X.obj k.1) (X.obj (n - k.1))
      dsimp only [finSumAb]
      rw [AbHom.map_add, AbHom.map_add, signNeg_add]
      let a₁ := (tensorMap (X.d k.1) (abCast (congrArg X.obj (by omega : n + 1 - (k.1 + 1) = n - k.1)))).toFun (u ⟨k.1 + 1, by omega⟩)
      let a₂ := (tensorMap (X.d k.1) (abCast (congrArg X.obj (by omega : n + 1 - (k.1 + 1) = n - k.1)))).toFun (v ⟨k.1 + 1, by omega⟩)
      let b₁ := signNeg k.1 G ((tensorMap ⟨fun a => a, fun _ _ => rfl⟩ (chDiffAt X (by omega : n + 1 - k.1 = (n - k.1) + 1))).toFun (u ⟨k.1, by omega⟩))
      let b₂ := signNeg k.1 G ((tensorMap ⟨fun a => a, fun _ _ => rfl⟩ (chDiffAt X (by omega : n + 1 - k.1 = (n - k.1) + 1))).toFun (v ⟨k.1, by omega⟩))
      change G.add (G.add a₁ a₂) (G.add b₁ b₂) = G.add (G.add a₁ b₁) (G.add a₂ b₂)
      calc G.add (G.add a₁ a₂) (G.add b₁ b₂)
          = G.add a₁ (G.add a₂ (G.add b₁ b₂)) := G.add_assoc a₁ a₂ _
        _ = G.add a₁ (G.add (G.add a₂ b₁) b₂) := by rw [← G.add_assoc a₂ b₁ b₂]
        _ = G.add a₁ (G.add (G.add b₁ a₂) b₂) := by rw [G.add_comm a₂ b₁]
        _ = G.add a₁ (G.add b₁ (G.add a₂ b₂)) := by rw [G.add_assoc b₁ a₂ b₂]
        _ = G.add (G.add a₁ b₁) (G.add a₂ b₂) := (G.add_assoc a₁ b₁ _).symm
  }
  d_sq n v := by
    funext k
    let G := tensorAb (X.obj k.1) (X.obj (n - k.1))
    dsimp only [finSumAb]
    rw [AbHom.map_add, AbHom.map_add, signNeg_add]
    have hsub₁₁ : n + 1 - (k.1 + 1) = n - k.1 := by omega
    have hsub₂₁ : n + 2 - (k.1 + 2) = n + 1 - (k.1 + 1) := by omega
    have hsub₂₂ : n + 2 - (k.1 + 1) = (n + 1 - (k.1 + 1)) + 1 := by omega
    have hsub₁₂ : n + 1 - k.1 = (n - k.1) + 1 := by omega
    have hsub₃₂ : n + 2 - k.1 = (n + 1 - k.1) + 1 := by omega
    -- First term: (d_k ⊗ id) ∘ (d_{k+1} ⊗ id) = 0
    have ht1 : (tensorMap (X.d k.1) (abCast (congrArg X.obj hsub₁₁))).toFun
        ((tensorMap (X.d (k.1 + 1)) (abCast (congrArg X.obj hsub₂₁))).toFun
          (v ⟨k.1 + 2, by omega⟩)) = G.zero := by
      rw [tensorMap_comp]
      have hzero : (⟨fun a => (X.d k.1).toFun ((X.d (k.1 + 1)).toFun a),
                     fun a₁ a₂ => by rw [(X.d (k.1 + 1)).map_add, (X.d k.1).map_add]⟩ :
                     AbHom (X.obj (k.1 + 2)) (X.obj k.1)) =
                   ⟨fun _ => (X.obj k.1).zero, fun _ _ => ((X.obj k.1).zero_add _).symm⟩ :=
        abHom_ext (X.d_sq k.1)
      rw [hzero]
      exact tensorMap_zero_left _ _
    -- Fourth term: (id ⊗ d_{n-k}) ∘ (id ⊗ d_{n-k+1}) = 0
    have ht4 : signNeg k.1 G
        ((tensorMap ⟨fun a => a, fun _ _ => rfl⟩ (chDiffAt X hsub₁₂)).toFun
          (signNeg k.1 (tensorAb (X.obj k.1) (X.obj (n + 1 - k.1)))
            ((tensorMap ⟨fun a => a, fun _ _ => rfl⟩ (chDiffAt X hsub₃₂)).toFun
              (v ⟨k.1, by omega⟩)))) = G.zero := by
      rw [signNeg_hom, tensorMap_comp]
      have hzero : (⟨fun b => (chDiffAt X hsub₁₂).toFun ((chDiffAt X hsub₃₂).toFun b),
                     fun b₁ b₂ => by rw [(chDiffAt X hsub₃₂).map_add, (chDiffAt X hsub₁₂).map_add]⟩ :
                     AbHom (X.obj (n + 2 - k.1)) (X.obj (n - k.1))) =
                   ⟨fun _ => (X.obj (n - k.1)).zero, fun _ _ => ((X.obj (n - k.1)).zero_add _).symm⟩ :=
        abHom_ext (chDiffAt_sq X hsub₃₂ hsub₁₂)
      rw [hzero, tensorMap_zero_right, signNeg_zero, signNeg_zero]
    -- Middle two terms cancel: (-1)^{k+1} (d_k ⊗ d_{n-k}) + (-1)^k (d_k ⊗ d_{n-k}) = 0
    have hsubm : n + 2 - (k.1 + 1) = n + 1 - k.1 := by omega
    have hmid :
        (tensorMap (X.d k.1) (abCast (congrArg X.obj hsub₁₁))).toFun
          (signNeg (k.1 + 1) (tensorAb (X.obj (k.1 + 1)) (X.obj (n + 1 - (k.1 + 1))))
            ((tensorMap ⟨fun a => a, fun _ _ => rfl⟩ (chDiffAt X hsub₂₂)).toFun
              (v ⟨k.1 + 1, by omega⟩))) =
        signNeg (k.1 + 1) G
          ((tensorMap ⟨fun a => a, fun _ _ => rfl⟩ (chDiffAt X hsub₁₂)).toFun
            ((tensorMap (X.d k.1) (abCast (congrArg X.obj hsubm))).toFun
              (v ⟨k.1 + 1, by omega⟩))) := by
      rw [signNeg_hom, tensorMap_comp, tensorMap_comp]
      congr 1
      apply tensorMap_ext
      intro a b
      dsimp only [tensorMap, tensorLift, tensorLiftAux, tPure]
      congr 1
      congr 1
      exact chDiffAt_cast_comm X hsub₂₂ hsub₁₁ hsubm hsub₁₂ b
    rw [ht1, ht4, G.zero_add, ab_add_zero, hmid, signNeg_succ_cancel]

/-- Functoriality of `T₂(X) = X ⊗_ℤ X` on chain maps. -/
private def tensorSqMap {X Y : ChainCpx} (f : ChainMap X Y) :
    ChainMap (tensorSqObj X) (tensorSqObj Y) where
  f n := {
    toFun := fun v i => (tensorMap (f.f i.1) (f.f (n - i.1))).toFun (v i)
    map_add := fun u v => funext fun i => (tensorMap (f.f i.1) (f.f (n - i.1))).map_add (u i) (v i)
  }
  comm n v := by
    funext k
    dsimp only [tensorSqObj, finSumAb]
    rw [AbHom.map_add, signNeg_hom]
    congr 1
    · rw [tensorMap_comp, tensorMap_comp]
      apply tensorMap_ext
      intro a b
      dsimp only [tensorMap, tensorLift, tensorLiftAux, tPure]
      rw [f.comm k.1 a, abCast_map_comm f (by omega)]
    · congr 1
      rw [tensorMap_comp, tensorMap_comp]
      apply tensorMap_ext
      intro a b
      dsimp only [tensorMap, tensorLift, tensorLiftAux, tPure]
      rw [chDiffAt_map_comm f]

/-- The quadratic graded tensor-square endofunctor `T₂` on `Ch_≥0(ℤ)`. -/
private def tensorSqFunctor : ChFunctor where
  obj := tensorSqObj
  map := tensorSqMap
  map_id X := chainMap_ext fun n v => funext fun i =>
    tensorMap_id (X.obj i.1) (X.obj (n - i.1)) (v i)
  map_comp g f := chainMap_ext fun n v => funext fun i =>
    (tensorMap_comp (g.f i.1) (f.f i.1) (g.f (n - i.1)) (f.f (n - i.1)) (v i)).symm
  map_zero _ _ := chainMap_ext fun _ v => funext fun i =>
    tensorMap_zero_left _ (v i)

/-- Zero natural Goodwillie assembly on any `ChFunctor`. -/
private def zeroAssembly (F : ChFunctor) : GoodwillieAssembly F where
  α X := chainZero (F.obj X) (chLoop (F.obj (chSusp X)))
  nat {_ _} f := chainMap_ext fun n _ =>
    abHom_map_zero ((chLoopMap (F.map (chSuspMap f))).f n)

private theorem iterSusp_obj_lt :
    ∀ (k : Nat) (X : ChainCpx) (i : Nat), i < k → (iterSusp k X).obj i = zeroAbGrp
  | 0, _, _, hi => nomatch hi
  | k + 1, X, 0, _ => rfl
  | k + 1, X, i + 1, hi => iterSusp_obj_lt k X i (by omega)

private theorem iterLoop_obj :
    ∀ (k : Nat) (X : ChainCpx) (n : Nat), (iterLoop k X).obj n = X.obj (n + k)
  | 0, _, _ => rfl
  | k + 1, X, n => by
    dsimp only [iterLoop]
    rw [iterLoop_obj k (chLoop X) n]
    dsimp only [chLoop]
    have h : n + k + 1 = n + (k + 1) := by omega
    rw [h]

private theorem tensorAb_eq_zero_of_zero_left (A B : AbGrp) (hA : A = zeroAbGrp)
    (x : (tensorAb A B).Carrier) : x = (tensorAb A B).zero := by
  subst hA
  refine Quot.inductionOn x fun e => ?_
  induction e with
  | zero => rfl
  | pure a b =>
    cases a
    exact tPure_zero_left b
  | add e₁ e₂ ih₁ ih₂ =>
    change (tensorAb zeroAbGrp B).add (Quot.mk _ e₁) (Quot.mk _ e₂) = (tensorAb zeroAbGrp B).zero
    rw [ih₁, ih₂, (tensorAb zeroAbGrp B).zero_add]
  | neg e₁ ih₁ =>
    change (tensorAb zeroAbGrp B).neg (Quot.mk _ e₁) = (tensorAb zeroAbGrp B).zero
    rw [ih₁, ab_neg_zero]

private theorem tensorAb_eq_zero_of_zero_right (A B : AbGrp) (hB : B = zeroAbGrp)
    (x : (tensorAb A B).Carrier) : x = (tensorAb A B).zero := by
  subst hB
  refine Quot.inductionOn x fun e => ?_
  induction e with
  | zero => rfl
  | pure a b =>
    cases b
    exact tPure_zero_right a
  | add e₁ e₂ ih₁ ih₂ =>
    change (tensorAb A zeroAbGrp).add (Quot.mk _ e₁) (Quot.mk _ e₂) = (tensorAb A zeroAbGrp).zero
    rw [ih₁, ih₂, (tensorAb A zeroAbGrp).zero_add]
  | neg e₁ ih₁ =>
    change (tensorAb A zeroAbGrp).neg (Quot.mk _ e₁) = (tensorAb A zeroAbGrp).zero
    rw [ih₁, ab_neg_zero]

private theorem tensorSq_susp_vanishes (X : ChainCpx) (n k : Nat) (hk : n < k)
    (y : ((iterLoop k (tensorSqFunctor.obj (iterSusp k X))).obj n).Carrier) :
    y = ((iterLoop k (tensorSqFunctor.obj (iterSusp k X))).obj n).zero := by
  have hobj := iterLoop_obj k (tensorSqFunctor.obj (iterSusp k X)) n
  revert y
  rw [hobj]
  intro y
  funext i
  dsimp only [tensorSqFunctor, tensorSqObj, finSumAb]
  by_cases hi : i.1 < k
  · exact tensorAb_eq_zero_of_zero_left _ _ (iterSusp_obj_lt k X i.1 hi) (y i)
  · have hj : n + k - i.1 < k := by omega
    exact tensorAb_eq_zero_of_zero_right _ _ (iterSusp_obj_lt k X (n + k - i.1) hj) (y i)

private def singleCoord (n : Nat) (F : Fin (n + 1) → AbGrp) (i : Fin (n + 1)) (x : (F i).Carrier) :
    (finSumAb n F).Carrier :=
  fun j => if h : j = i then h ▸ x else (F j).zero

private theorem singleCoord_self (n : Nat) (F : Fin (n + 1) → AbGrp) (i : Fin (n + 1))
    (x : (F i).Carrier) : singleCoord n F i x i = x := by
  dsimp only [singleCoord]
  rw [dif_pos rfl]

private theorem tensorSq_jm_single (X : ChainCpx) (n : Nat) (i : Fin (n + 1))
    (z : (tensorAb (X.obj i.1) (X.obj (n - i.1))).Carrier) :
    ∃ w : ((tensorSqFunctor.obj (chBiprod X X)).obj n).Carrier,
      ((jmCounit tensorSqFunctor X).f n).toFun w =
        singleCoord n (fun j => tensorAb (X.obj j.1) (X.obj (n - j.1))) i z := by
  let F := fun j : Fin (n + 1) => tensorAb (X.obj j.1) (X.obj (n - j.1))
  let F2 := fun j : Fin (n + 1) => tensorAb ((chBiprod X X).obj j.1) ((chBiprod X X).obj (n - j.1))
  refine Quot.inductionOn z fun e => ?_
  induction e with
  | zero =>
    refine ⟨((tensorSqFunctor.obj (chBiprod X X)).obj n).zero, ?_⟩
    rw [abHom_map_zero ((jmCounit tensorSqFunctor X).f n)]
    funext j
    dsimp only [singleCoord, finSumAb]
    split
    · subst_vars; rfl
    · rfl
  | pure a b =>
    let w : ((tensorSqFunctor.obj (chBiprod X X)).obj n).Carrier :=
      singleCoord n F2 i
        (@tPure ((chBiprod X X).obj i.1) ((chBiprod X X).obj (n - i.1))
          (a, (X.obj i.1).zero) ((X.obj (n - i.1)).zero, b))
    refine ⟨w, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      let p : ((chBiprod X X).obj j.1).Carrier := (a, (X.obj j.1).zero)
      let q : ((chBiprod X X).obj (n - j.1)).Carrier := ((X.obj (n - j.1)).zero, b)
      have hp₁ : (tensorMap ((chainComp (chInl X X) (chFst X X)).f j.1)
                            ((chainComp (chInl X X) (chFst X X)).f (n - j.1))).toFun (tPure p q) =
                  (tensorAb ((chBiprod X X).obj j.1) ((chBiprod X X).obj (n - j.1))).zero := by
        dsimp only [tensorMap, tensorLift, tensorLiftAux, tPure, chainComp, chInl, chFst, p, q]
        exact @tPure_zero_right ((chBiprod X X).obj j.1) ((chBiprod X X).obj (n - j.1)) p
      have hp₂ : (tensorMap ((chainComp (chInr X X) (chSnd X X)).f j.1)
                            ((chainComp (chInr X X) (chSnd X X)).f (n - j.1))).toFun (tPure p q) =
                  (tensorAb ((chBiprod X X).obj j.1) ((chBiprod X X).obj (n - j.1))).zero := by
        dsimp only [tensorMap, tensorLift, tensorLiftAux, tPure, chainComp, chInr, chSnd, p, q]
        exact @tPure_zero_left ((chBiprod X X).obj j.1) ((chBiprod X X).obj (n - j.1)) q
      dsimp only [jmCounit, chCrossEffectIdem, chainComp, chainAdd, chainNeg, chainId,
                  tensorSqFunctor, tensorSqMap, tensorSqObj, finSumAb, w]
      simp only [singleCoord_self]
      change (tensorMap ((chFold X).f j.1) ((chFold X).f (n - j.1))).toFun
        ((tensorAb _ _).add (tPure p q)
          ((tensorAb _ _).neg ((tensorAb _ _).add
            ((tensorMap ((chainComp (chInl X X) (chFst X X)).f j.1)
                        ((chainComp (chInl X X) (chFst X X)).f (n - j.1))).toFun (tPure p q))
            ((tensorMap ((chainComp (chInr X X) (chSnd X X)).f j.1)
                        ((chainComp (chInr X X) (chSnd X X)).f (n - j.1))).toFun (tPure p q))))) =
        singleCoord n F j (tPure a b) j
      rw [singleCoord_self]
      rw [hp₁, hp₂, (tensorAb _ _).zero_add, ab_neg_zero, ab_add_zero]
      dsimp only [tensorMap, tensorLift, tensorLiftAux, tPure, chFold, p, q]
      rw [ab_add_zero, (X.obj (n - j.1)).zero_add]
    · dsimp only [jmCounit, chCrossEffectIdem, chainComp, chainAdd, chainNeg, chainId,
                  tensorSqFunctor, tensorSqMap, tensorSqObj, finSumAb, singleCoord, w]
      simp only [dif_neg hji]
      rw [abHom_map_zero, abHom_map_zero, (tensorAb _ _).zero_add, (tensorAb _ _).zero_add,
          ab_neg_zero, abHom_map_zero]
  | add e₁ e₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨w₁, hw₁⟩
    rcases ih₂ with ⟨w₂, hw₂⟩
    refine ⟨((tensorSqFunctor.obj (chBiprod X X)).obj n).add w₁ w₂, ?_⟩
    rw [((jmCounit tensorSqFunctor X).f n).map_add, hw₁, hw₂]
    funext j
    dsimp only [tensorSqFunctor, tensorSqObj, finSumAb]
    by_cases hji : j = i
    · subst hji
      let q₁ : (F j).Carrier := Quot.mk _ e₁
      let q₂ : (F j).Carrier := Quot.mk _ e₂
      change (F j).add (singleCoord n F j q₁ j) (singleCoord n F j q₂ j) =
        singleCoord n F j ((F j).add q₁ q₂) j
      rw [singleCoord_self, singleCoord_self, singleCoord_self]
    · dsimp only [singleCoord]; simp only [dif_neg hji]; exact (F j).zero_add _
  | neg e₁ ih₁ =>
    rcases ih₁ with ⟨w₁, hw₁⟩
    refine ⟨((tensorSqFunctor.obj (chBiprod X X)).obj n).neg w₁, ?_⟩
    rw [abHom_map_neg ((jmCounit tensorSqFunctor X).f n), hw₁]
    funext j
    dsimp only [tensorSqFunctor, tensorSqObj, finSumAb]
    by_cases hji : j = i
    · subst hji
      let q₁ : (F j).Carrier := Quot.mk _ e₁
      change (F j).neg (singleCoord n F j q₁ j) = singleCoord n F j ((F j).neg q₁) j
      rw [singleCoord_self, singleCoord_self]
    · dsimp only [singleCoord]; simp only [dif_neg hji]; exact ab_neg_zero (F j)

private theorem tensorSq_jm_vanishes (X : ChainCpx) (n : Nat) :
    JM1VanishesAt tensorSqFunctor X n := by
  intro y
  let F := fun j : Fin (n + 1) => tensorAb (X.obj j.1) (X.obj (n - j.1))
  let F2 := fun j : Fin (n + 1) => tensorAb ((chBiprod X X).obj j.1) ((chBiprod X X).obj (n - j.1))
  -- Build a preimage covering coordinates 0..m by induction on m ≤ n
  have hprefix : ∀ (m : Nat) (hm : m ≤ n),
      ∃ w : ((tensorSqFunctor.obj (chBiprod X X)).obj n).Carrier,
        ∀ j : Fin (n + 1), j.1 ≤ m → ((jmCounit tensorSqFunctor X).f n).toFun w j = y j := by
    intro m
    induction m with
    | zero =>
      intro _
      rcases tensorSq_jm_single X n ⟨0, Nat.zero_lt_succ n⟩ (y ⟨0, Nat.zero_lt_succ n⟩) with ⟨w, hw⟩
      refine ⟨w, fun j hj => ?_⟩
      have hj0 : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
      subst hj0
      rw [hw]
      dsimp only [singleCoord]
      rw [dif_pos rfl]
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨w₁, hw₁⟩
      let idx : Fin (n + 1) := ⟨m + 1, by omega⟩
      have hdiff := tensorSq_jm_single X n idx
        ((F idx).add (y idx) ((F idx).neg (((jmCounit tensorSqFunctor X).f n).toFun w₁ idx)))
      rcases hdiff with ⟨w₂, hw₂⟩
      refine ⟨((tensorSqFunctor.obj (chBiprod X X)).obj n).add w₁ w₂, fun j hj => ?_⟩
      rw [((jmCounit tensorSqFunctor X).f n).map_add]
      change (F j).add (((jmCounit tensorSqFunctor X).f n).toFun w₁ j)
                       (((jmCounit tensorSqFunctor X).f n).toFun w₂ j) = y j
      rw [hw₂]
      by_cases hjm : j.1 ≤ m
      · have hne : j ≠ idx := by intro heq; subst heq; dsimp only [idx] at hjm; omega
        rw [hw₁ j hjm]
        dsimp only [singleCoord]
        rw [dif_neg hne, ab_add_zero]
      · have heq : j = idx := Fin.ext (by dsimp only [idx]; omega)
        subst heq
        dsimp only [singleCoord]
        rw [dif_pos rfl, (F idx).add_comm (y idx), ← (F idx).add_assoc, ab_add_neg_cancel,
            (F idx).zero_add]
  rcases hprefix n (Nat.le_refl n) with ⟨w, hw⟩
  refine ⟨w, funext fun j => hw j (by omega)⟩

private theorem tensorSq_non_additive :
    chCrossEffectIdem tensorSqFunctor Z0 Z0 ≠ chainZero _ _ := by
  intro heq
  let i0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  let A0 : AbGrp := (chBiprod Z0 Z0).obj 0
  let t0 : (tensorAb A0 A0).Carrier :=
    @tPure A0 A0 ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int))
  let v : ((tensorSqFunctor.obj (chBiprod Z0 Z0)).obj 0).Carrier :=
    singleCoord 0 (fun j => tensorAb ((chBiprod Z0 Z0).obj j.1) ((chBiprod Z0 Z0).obj (0 - j.1))) i0 t0
  have hval : ((chCrossEffectIdem tensorSqFunctor Z0 Z0).f 0).toFun v i0 =
      ((chainZero (tensorSqFunctor.obj (chBiprod Z0 Z0)) (tensorSqFunctor.obj (chBiprod Z0 Z0))).f 0).toFun v i0 := by
    rw [heq]
  -- Left-hand side equals t0
  have hlhs : ((chCrossEffectIdem tensorSqFunctor Z0 Z0).f 0).toFun v i0 = t0 := by
    dsimp only [chCrossEffectIdem, chainAdd, chainNeg, chainId, tensorSqFunctor, tensorSqMap,
                tensorSqObj, finSumAb, v, singleCoord, i0, t0]
    rw [dif_pos rfl]
    have hp₁ : (tensorMap ((chainComp (chInl Z0 Z0) (chFst Z0 Z0)).f 0)
                          ((chainComp (chInl Z0 Z0) (chFst Z0 Z0)).f 0)).toFun t0 =
                (tensorAb A0 A0).zero := by
      dsimp only [tensorMap, tensorLift, tensorLiftAux, chainComp, chInl, chFst, t0]
      exact @tPure_zero_right A0 A0 ((1 : Int), (0 : Int))
    have hp₂ : (tensorMap ((chainComp (chInr Z0 Z0) (chSnd Z0 Z0)).f 0)
                          ((chainComp (chInr Z0 Z0) (chSnd Z0 Z0)).f 0)).toFun t0 =
                (tensorAb A0 A0).zero := by
      dsimp only [tensorMap, tensorLift, tensorLiftAux, chainComp, chInr, chSnd, t0]
      exact @tPure_zero_left A0 A0 ((0 : Int), (1 : Int))
    rw [hp₁, hp₂, (tensorAb A0 A0).zero_add, ab_neg_zero, ab_add_zero]
  rw [hlhs] at hval
  -- Evaluate with the bilinear form (a, b) ⊗ (c, d) ↦ a * d : ℤ
  let evalBilin : AbHom (tensorAb ((chBiprod Z0 Z0).obj 0) ((chBiprod Z0 Z0).obj 0)) intAbGrp :=
    tensorLift (fun p q => Int.mul p.1 q.2)
      (fun p₁ p₂ q => by
        dsimp only [chBiprod, abBiprod, Z0, intAbGrp]
        exact Int.add_mul p₁.1 p₂.1 q.2)
      (fun p q₁ q₂ => by
        dsimp only [chBiprod, abBiprod, Z0, intAbGrp]
        exact Int.mul_add p.1 q₁.2 q₂.2)
  have h10 := congrArg evalBilin.toFun hval
  dsimp only [chainZero, tensorSqFunctor, tensorSqObj, finSumAb, evalBilin,
              tensorLift, tensorLiftAux, t0, tPure] at h10
  change (1 : Int) * (1 : Int) = (0 : Int) at h10
  omega

private theorem pillar3b_quadratic_coincidence :
    ∃ (T₂ : ChFunctor) (A : GoodwillieAssembly T₂),
      chCrossEffectIdem T₂ Z0 Z0 ≠ chainZero _ _ ∧
      ∀ X n, JM1VanishesAt T₂ X n ∧ G1VanishesAt T₂ A X n := by
  refine ⟨tensorSqFunctor, zeroAssembly tensorSqFunctor, tensorSq_non_additive, ?_⟩
  intro X n
  refine ⟨tensorSq_jm_vanishes X n, ?_⟩
  intro k y
  refine ⟨n + 1, ?_⟩
  exact tensorSq_susp_vanishes X n (k + (n + 1)) (by omega)
    (((gwIter tensorSqFunctor (zeroAssembly tensorSqFunctor) k (n + 1) X).f n).toFun y)

/-! ### Section 4: Pillar 4 — Sharpness via Additive 0-Truncation `τ₀` -/

/-- The additive 0-truncation endofunctor `τ_≤0` on `Ch_≥0(ℤ)`. -/
private def trunc0Obj (X : ChainCpx) : ChainCpx where
  obj
    | 0 => X.obj 0
    | _ + 1 => zeroAbGrp
  d
    | 0 => ⟨fun _ => (X.obj 0).zero, fun _ _ => ((X.obj 0).zero_add _).symm⟩
    | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩
  d_sq
    | 0, _ => rfl
    | _ + 1, _ => rfl

private def trunc0Map {X Y : ChainCpx} (f : ChainMap X Y) : ChainMap (trunc0Obj X) (trunc0Obj Y) where
  f
    | 0 => f.f 0
    | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩
  comm
    | 0, _ => (abHom_map_zero (f.f 0)).symm
    | _ + 1, _ => rfl

private def trunc0Functor : ChFunctor where
  obj := trunc0Obj
  map := trunc0Map
  map_id X := chainMap_ext fun n x => by
    cases n with
    | zero => rfl
    | succ _ => rfl
  map_comp g f := chainMap_ext fun n x => by
    cases n with
    | zero => rfl
    | succ _ => rfl
  map_zero X Y := chainMap_ext fun n x => by
    cases n with
    | zero => rfl
    | succ _ => rfl

private theorem trunc0_cross_effect_zero (X Y : ChainCpx) :
    chCrossEffectIdem trunc0Functor X Y = chainZero _ _ := by
  refine chainMap_ext fun n p => ?_
  cases n with
  | zero =>
    dsimp only [chCrossEffectIdem, chainAdd, chainNeg, chainId, chainComp, chainZero,
                trunc0Functor, trunc0Map, trunc0Obj, chBiprod, abBiprod, chInl, chInr, chFst, chSnd]
    exact Prod.ext
      (by rw [ab_add_zero, ab_add_neg_cancel])
      (by rw [(Y.obj 0).zero_add, ab_add_neg_cancel])
  | succ _ => rfl

private theorem trunc0_susp_vanishes (k : Nat)
    (y : ((iterLoop (k + 1) (trunc0Functor.obj (iterSusp (k + 1) Z0))).obj 0).Carrier) :
    y = ((iterLoop (k + 1) (trunc0Functor.obj (iterSusp (k + 1) Z0))).obj 0).zero := by
  have hobj := iterLoop_obj (k + 1) (trunc0Functor.obj (iterSusp (k + 1) Z0)) 0
  revert y
  rw [hobj]
  intro y
  cases y
  rfl

private theorem pillar4_sharpness :
    ∃ (τ₀ : ChFunctor) (A : GoodwillieAssembly τ₀),
      (∀ X Y, chCrossEffectIdem τ₀ X Y = chainZero _ _) ∧
      (∀ X n, JM1IsIdentityAt τ₀ X n) ∧
      ¬ JM1VanishesAt τ₀ Z0 0 ∧
      G1VanishesAt τ₀ A Z0 0 := by
  refine ⟨trunc0Functor, zeroAssembly trunc0Functor, trunc0_cross_effect_zero, ?_, ?_, ?_⟩
  · intro X n w
    dsimp only [jmCounit]
    rw [trunc0_cross_effect_zero X X]
    dsimp only [chainComp, chainZero]
    exact abHom_map_zero ((trunc0Functor.map (chFold X)).f n)
  · intro hvan
    rcases hvan (1 : Int) with ⟨w, hw⟩
    have hz : ((jmCounit trunc0Functor Z0).f 0).toFun w = (0 : Int) := by
      dsimp only [jmCounit]
      rw [trunc0_cross_effect_zero Z0 Z0]
      dsimp only [chainComp, chainZero]
      exact abHom_map_zero ((trunc0Functor.map (chFold Z0)).f 0)
    rw [hz] at hw
    change (0 : Int) = (1 : Int) at hw
    omega
  · intro k y
    refine ⟨1, ?_⟩
    exact trunc0_susp_vanishes k
      (((gwIter trunc0Functor (zeroAssembly trunc0Functor) k 1 Z0).f 0).toFun y)

/-! ### Main Solution Export -/

private theorem main_proof :
    (∀ (C D : AddCat) (F : ReducedFunctor C D),
      (∀ X Y : C.Obj,
        let e := crossEffectIdem F X Y
        let p₁ := F.map (C.comp (C.inl X Y) (C.fst X Y))
        let p₂ := F.map (C.comp (C.inr X Y) (C.snd X Y))
        D.comp e e = e ∧
        D.comp p₁ e = (D.Hom _ _).zero ∧ D.comp e p₁ = (D.Hom _ _).zero ∧
        D.comp p₂ e = (D.Hom _ _).zero ∧ D.comp e p₂ = (D.Hom _ _).zero) ∧
      (IsAdditiveFunctor F ↔ ∀ X Y : C.Obj, crossEffectIdem F X Y = (D.Hom _ _).zero)) ∧
    (¬ ∃ (Q : ChainCpx) (q : ChainMap Z0 Q), IsHoCokernel mulTwoZ0 q) ∧
    (∀ (F : ChFunctor) (A : GoodwillieAssembly F),
      (∀ X Y, chCrossEffectIdem F X Y = chainZero _ _) →
      (∀ X n, IsBijective ((A.α X).f n).toFun) →
      ∀ X n, JM1IsIdentityAt F X n ∧ G1IsIdentityAt F A X n) ∧
    (∃ (T₂ : ChFunctor) (A : GoodwillieAssembly T₂),
      chCrossEffectIdem T₂ Z0 Z0 ≠ chainZero _ _ ∧
      ∀ X n, JM1VanishesAt T₂ X n ∧ G1VanishesAt T₂ A X n) ∧
    (∃ (τ₀ : ChFunctor) (A : GoodwillieAssembly τ₀),
      (∀ X Y, chCrossEffectIdem τ₀ X Y = chainZero _ _) ∧
      (∀ X n, JM1IsIdentityAt τ₀ X n) ∧
      ¬ JM1VanishesAt τ₀ Z0 0 ∧
      G1VanishesAt τ₀ A Z0 0) :=
  ⟨pillar1_cross_effect,
   pillar2_no_ho_cokernel,
   pillar3a_additive_coincidence,
   pillar3b_quadratic_coincidence,
   pillar4_sharpness⟩

end OMA.P_mo_313189

theorem OMA.solution : type_of% @OMA.S_mo_313189.main :=
  OMA.P_mo_313189.main_proof
