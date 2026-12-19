import OMAStatements.S_mo_512589
import Mathlib.Init

/-!
# Proof of MO-512589: $E_\infty$-algebras as associative algebras with coherent braiding

Constructive (zero `Classical.choice`) proof of all four parts of `OMA.S_mo_512589.main`:
1. 0-truncated baseline (`V = Set`): a monoid admits an anti-involution lifting `id` iff it is commutative.
2. Canonical functor `symToC2Fixed : ∀ S : SymMonGrpd, C2FixedStr S.mon` (deriving Kelly's unit
   coherence `leftUnitor X ∘ braid X I = rightUnitor X` and the second hexagon axiom for general
   non-strict symmetric monoidal groupoids).
3. Main counterexample (`V = Grpd`): for every symmetric monoidal groupoid `S`, there is no
   equivalence `C2FixedEquiv (symToC2Fixed S) counterexampleC2` (proved by transporting `S.braid`
   along the inverse monoidal functor to obtain a right-additive map `γt : Fin 4 → Fin 4 → Bool`
   satisfying `γt 0 0 = false = γt 2 2`, whereas compatibility with `counterexampleC2` forces
   `xor (muZ4Z2 2 2) (muZ4Z2 0 0) = xor (γt 2 2) (γt 0 0)`, i.e. `true = false`).
4. Cohomological obstruction on skeletal Picard groupoids `G(A, B)`.
-/

open OMA.S_mo_512589

namespace OMA.P_mo_512589

/-! ### Part 1: 0-Truncated Baseline (Monoids in `Set`) -/

private theorem monoid_id_anti_inv_iff_comm (M : MonoidData) :
    Nonempty (MonoidIdAntiInv M) ↔ ∀ x y : M.carrier, M.mul x y = M.mul y x := by
  constructor
  · rintro ⟨τ⟩ x y
    have h1 := τ.lifts_id (M.mul x y)
    have h2 := τ.map_mul_op x y
    rw [τ.lifts_id x, τ.lifts_id y] at h2
    exact h1.symm.trans h2
  · intro hcomm
    exact ⟨{
      toFun := fun x => x
      map_one := rfl
      map_mul_op := fun x y => hcomm x y
      invol := fun _ => rfl
      lifts_id := fun _ => rfl
    }⟩

/-! ### Groupoid and Monoidal Groupoid Coherence Lemmas -/

private theorem grpd_cancel_left {G : Grpd} {X Y Z : G.Obj}
    (h : G.Hom Y Z) {f g : G.Hom X Y} (heq : G.comp h f = G.comp h g) : f = g := by
  have h1 := congrArg (fun u => G.comp (G.inv h) u) heq
  rw [← G.comp_assoc, ← G.comp_assoc, G.inv_comp, G.id_comp, G.id_comp] at h1
  exact h1

private theorem grpd_cancel_right {G : Grpd} {X Y Z : G.Obj}
    (f : G.Hom X Y) {g h : G.Hom Y Z} (heq : G.comp g f = G.comp h f) : g = h := by
  have h1 := congrArg (fun u => G.comp u (G.inv f)) heq
  rw [G.comp_assoc, G.comp_assoc, G.comp_inv, G.comp_id, G.comp_id] at h1
  exact h1

private theorem grpd_inv_unique {G : Grpd} {X Y : G.Obj}
    (f : G.Hom X Y) (g : G.Hom Y X) (h : G.comp g f = G.id X) : g = G.inv f := by
  apply grpd_cancel_right f
  rw [h, G.inv_comp]

private theorem grpd_inv_id {G : Grpd} (X : G.Obj) : G.inv (G.id X) = G.id X :=
  (grpd_inv_unique (G.id X) (G.id X) (G.id_comp (G.id X))).symm

private theorem grpd_inv_comp {G : Grpd} {X Y Z : G.Obj}
    (g : G.Hom Y Z) (f : G.Hom X Y) : G.inv (G.comp g f) = G.comp (G.inv f) (G.inv g) := by
  symm
  apply grpd_inv_unique
  rw [G.comp_assoc, ← G.comp_assoc (G.inv g) g f, G.inv_comp, G.id_comp, G.inv_comp]

private theorem grpd_inv_tensor {M : MonGrpd} {X1 X2 Y1 Y2 : M.grpd.Obj}
    (f : M.grpd.Hom X1 X2) (g : M.grpd.Hom Y1 Y2) :
    M.grpd.inv (M.tensorHom f g) = M.tensorHom (M.grpd.inv f) (M.grpd.inv g) := by
  symm
  apply grpd_inv_unique
  rw [← M.tensor_comp, M.grpd.inv_comp, M.grpd.inv_comp, M.tensor_id]

private theorem grpd_functor_map_inv {G H : Grpd} (F : GrpdFunctor G H) {X Y : G.Obj}
    (f : G.Hom X Y) : F.map (G.inv f) = H.inv (F.map f) := by
  apply grpd_inv_unique
  rw [← F.map_comp, G.inv_comp, F.map_id]

private theorem mon_tensor_id_left_inj {M : MonGrpd} {X Y : M.grpd.Obj}
    {f g : M.grpd.Hom X Y}
    (h : M.tensorHom (M.grpd.id M.unit) f = M.tensorHom (M.grpd.id M.unit) g) : f = g := by
  have h1 := congrArg (fun u => M.grpd.comp (M.leftUnitor Y) u) h
  rw [M.leftUnitor_nat f, M.leftUnitor_nat g] at h1
  exact grpd_cancel_right (M.leftUnitor X) h1

private theorem mon_tensor_id_right_inj {M : MonGrpd} {X Y : M.grpd.Obj}
    {f g : M.grpd.Hom X Y}
    (h : M.tensorHom f (M.grpd.id M.unit) = M.tensorHom g (M.grpd.id M.unit)) : f = g := by
  have h1 := congrArg (fun u => M.grpd.comp (M.rightUnitor Y) u) h
  rw [M.rightUnitor_nat f, M.rightUnitor_nat g] at h1
  exact grpd_cancel_right (M.rightUnitor X) h1

/-- Kelly's unit coherence lemma for general (non-strict) monoidal groupoids:
    `leftUnitor (A ⊗ B) ∘ assoc I A B = leftUnitor A ⊗ id B`. -/
private theorem mon_leftUnitor_tensor (M : MonGrpd) (A B : M.grpd.Obj) :
    M.grpd.comp (M.leftUnitor (M.tensorObj A B)) (M.assoc M.unit A B) =
    M.tensorHom (M.leftUnitor A) (M.grpd.id B) := by
  apply mon_tensor_id_left_inj
  apply grpd_cancel_right (M.grpd.comp (M.assoc M.unit (M.tensorObj M.unit A) B)
    (M.tensorHom (M.assoc M.unit M.unit A) (M.grpd.id B)))
  have hp := M.pentagon M.unit M.unit A B
  have h1 := congrArg (fun u => M.grpd.comp (M.tensorHom (M.grpd.id M.unit) (M.leftUnitor (M.tensorObj A B))) u) hp
  rw [← M.grpd.comp_assoc, ← M.tensor_comp, M.grpd.id_comp] at h1
  have h2 :
      M.grpd.comp (M.tensorHom (M.grpd.id M.unit) (M.leftUnitor (M.tensorObj A B)))
        (M.grpd.comp (M.assoc M.unit M.unit (M.tensorObj A B)) (M.assoc (M.tensorObj M.unit M.unit) A B)) =
      M.grpd.comp (M.tensorHom (M.grpd.id M.unit) (M.tensorHom (M.leftUnitor A) (M.grpd.id B)))
        (M.grpd.comp (M.assoc M.unit (M.tensorObj M.unit A) B)
          (M.tensorHom (M.assoc M.unit M.unit A) (M.grpd.id B))) := by
    calc
      M.grpd.comp (M.tensorHom (M.grpd.id M.unit) (M.leftUnitor (M.tensorObj A B)))
          (M.grpd.comp (M.assoc M.unit M.unit (M.tensorObj A B)) (M.assoc (M.tensorObj M.unit M.unit) A B))
        = M.grpd.comp (M.grpd.comp (M.tensorHom (M.grpd.id M.unit) (M.leftUnitor (M.tensorObj A B)))
            (M.assoc M.unit M.unit (M.tensorObj A B))) (M.assoc (M.tensorObj M.unit M.unit) A B) := by
          rw [M.grpd.comp_assoc]
      _ = M.grpd.comp (M.tensorHom (M.rightUnitor M.unit) (M.grpd.id (M.tensorObj A B)))
            (M.assoc (M.tensorObj M.unit M.unit) A B) := by
          rw [M.triangle M.unit (M.tensorObj A B)]
      _ = M.grpd.comp (M.tensorHom (M.rightUnitor M.unit) (M.tensorHom (M.grpd.id A) (M.grpd.id B)))
            (M.assoc (M.tensorObj M.unit M.unit) A B) := by
          rw [M.tensor_id]
      _ = M.grpd.comp (M.assoc M.unit A B)
            (M.tensorHom (M.tensorHom (M.rightUnitor M.unit) (M.grpd.id A)) (M.grpd.id B)) := by
          rw [← M.assoc_nat (M.rightUnitor M.unit) (M.grpd.id A) (M.grpd.id B)]
      _ = M.grpd.comp (M.assoc M.unit A B)
            (M.tensorHom (M.grpd.comp (M.tensorHom (M.grpd.id M.unit) (M.leftUnitor A)) (M.assoc M.unit M.unit A))
              (M.grpd.id B)) := by
          rw [← M.triangle M.unit A]
      _ = M.grpd.comp (M.assoc M.unit A B)
            (M.grpd.comp (M.tensorHom (M.tensorHom (M.grpd.id M.unit) (M.leftUnitor A)) (M.grpd.id B))
              (M.tensorHom (M.assoc M.unit M.unit A) (M.grpd.id B))) := by
          rw [← M.tensor_comp, M.grpd.id_comp]
      _ = M.grpd.comp (M.grpd.comp (M.assoc M.unit A B)
            (M.tensorHom (M.tensorHom (M.grpd.id M.unit) (M.leftUnitor A)) (M.grpd.id B)))
            (M.tensorHom (M.assoc M.unit M.unit A) (M.grpd.id B)) := by
          rw [M.grpd.comp_assoc]
      _ = M.grpd.comp (M.grpd.comp (M.tensorHom (M.grpd.id M.unit) (M.tensorHom (M.leftUnitor A) (M.grpd.id B)))
            (M.assoc M.unit (M.tensorObj M.unit A) B))
            (M.tensorHom (M.assoc M.unit M.unit A) (M.grpd.id B)) := by
          rw [M.assoc_nat (M.grpd.id M.unit) (M.leftUnitor A) (M.grpd.id B)]
      _ = M.grpd.comp (M.tensorHom (M.grpd.id M.unit) (M.tensorHom (M.leftUnitor A) (M.grpd.id B)))
            (M.grpd.comp (M.assoc M.unit (M.tensorObj M.unit A) B)
              (M.tensorHom (M.assoc M.unit M.unit A) (M.grpd.id B))) := by
          rw [M.grpd.comp_assoc]
  exact h1.trans h2

/-! ### Part 2: Canonical Functor `SymMonGrpd → C2FixedStr` -/

private theorem sym_inv_braid (S : SymMonGrpd) (X Y : S.mon.grpd.Obj) :
    S.mon.grpd.inv (S.braid X Y) = S.braid Y X :=
  (grpd_inv_unique (S.braid X Y) (S.braid Y X) (S.symm X Y)).symm

private theorem sym_hexagon2 (S : SymMonGrpd) (X Y Z : S.mon.grpd.Obj) :
    S.mon.grpd.comp (S.mon.grpd.inv (S.mon.assoc X Y Z))
      (S.mon.grpd.comp (S.braid (S.mon.tensorObj Y Z) X) (S.mon.grpd.inv (S.mon.assoc Y Z X))) =
    S.mon.grpd.comp (S.mon.tensorHom (S.braid Y X) (S.mon.grpd.id Z))
      (S.mon.grpd.comp (S.mon.grpd.inv (S.mon.assoc Y X Z))
        (S.mon.tensorHom (S.mon.grpd.id Y) (S.braid Z X))) := by
  have h := congrArg S.mon.grpd.inv (S.hexagon1 X Y Z)
  rw [grpd_inv_comp, grpd_inv_comp, grpd_inv_comp, grpd_inv_comp,
      grpd_inv_tensor, grpd_inv_tensor, grpd_inv_id, grpd_inv_id,
      sym_inv_braid, sym_inv_braid, sym_inv_braid,
      S.mon.grpd.comp_assoc, S.mon.grpd.comp_assoc] at h
  exact h

private theorem sym_braid_assoc_compat (S : SymMonGrpd) (X Y Z : S.mon.grpd.Obj) :
    S.mon.grpd.comp (S.mon.assoc X Y Z)
      (S.mon.grpd.comp (S.braid Z (S.mon.tensorObj X Y))
        (S.mon.tensorHom (S.mon.grpd.id Z) (S.braid Y X))) =
    S.mon.grpd.comp (S.braid (S.mon.tensorObj Y Z) X)
      (S.mon.grpd.comp (S.mon.tensorHom (S.braid Z Y) (S.mon.grpd.id X))
        (S.mon.grpd.inv (S.mon.assoc Z Y X))) := by
  apply grpd_cancel_right (S.mon.assoc Z Y X)
  simp only [S.mon.grpd.comp_assoc]
  rw [S.mon.grpd.inv_comp, S.mon.grpd.comp_id]
  have hhex1 :
      S.mon.grpd.comp (S.braid Z (S.mon.tensorObj Y X)) (S.mon.assoc Z Y X) =
      S.mon.grpd.comp (S.mon.grpd.inv (S.mon.assoc Y X Z))
        (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id Y) (S.braid Z X))
          (S.mon.grpd.comp (S.mon.assoc Y Z X) (S.mon.tensorHom (S.braid Z Y) (S.mon.grpd.id X)))) := by
    have h := congrArg (fun u => S.mon.grpd.comp (S.mon.grpd.inv (S.mon.assoc Y X Z)) u) (S.hexagon1 Z Y X)
    rw [← S.mon.grpd.comp_assoc, S.mon.grpd.inv_comp, S.mon.grpd.id_comp] at h
    exact h
  have hhex2 :
      S.mon.grpd.comp (S.mon.assoc X Y Z)
        (S.mon.grpd.comp (S.mon.tensorHom (S.braid Y X) (S.mon.grpd.id Z))
          (S.mon.grpd.comp (S.mon.grpd.inv (S.mon.assoc Y X Z))
            (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id Y) (S.braid Z X))
              (S.mon.assoc Y Z X)))) =
      S.braid (S.mon.tensorObj Y Z) X := by
    have h := congrArg (fun u => S.mon.grpd.comp (S.mon.assoc X Y Z) (S.mon.grpd.comp u (S.mon.assoc Y Z X)))
      (sym_hexagon2 S X Y Z)
    simp only [S.mon.grpd.comp_assoc] at h
    rw [← S.mon.grpd.comp_assoc (S.mon.assoc X Y Z) (S.mon.grpd.inv (S.mon.assoc X Y Z)),
        S.mon.grpd.comp_inv, S.mon.grpd.id_comp,
        S.mon.grpd.inv_comp, S.mon.grpd.comp_id] at h
    exact h.symm
  calc
    S.mon.grpd.comp (S.mon.assoc X Y Z)
        (S.mon.grpd.comp (S.braid Z (S.mon.tensorObj X Y))
          (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id Z) (S.braid Y X))
            (S.mon.assoc Z Y X)))
      = S.mon.grpd.comp (S.mon.assoc X Y Z)
          (S.mon.grpd.comp (S.mon.grpd.comp (S.braid Z (S.mon.tensorObj X Y))
            (S.mon.tensorHom (S.mon.grpd.id Z) (S.braid Y X))) (S.mon.assoc Z Y X)) := by
        simp only [S.mon.grpd.comp_assoc]
    _ = S.mon.grpd.comp (S.mon.assoc X Y Z)
          (S.mon.grpd.comp (S.mon.tensorHom (S.braid Y X) (S.mon.grpd.id Z))
            (S.mon.grpd.comp (S.braid Z (S.mon.tensorObj Y X)) (S.mon.assoc Z Y X))) := by
        rw [S.braid_nat (S.mon.grpd.id Z) (S.braid Y X)]
        simp only [S.mon.grpd.comp_assoc]
    _ = S.mon.grpd.comp (S.mon.grpd.comp (S.mon.assoc X Y Z)
          (S.mon.grpd.comp (S.mon.tensorHom (S.braid Y X) (S.mon.grpd.id Z))
            (S.mon.grpd.comp (S.mon.grpd.inv (S.mon.assoc Y X Z))
              (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id Y) (S.braid Z X))
                (S.mon.assoc Y Z X)))))
          (S.mon.tensorHom (S.braid Z Y) (S.mon.grpd.id X)) := by
        rw [hhex1]
        simp only [S.mon.grpd.comp_assoc]
    _ = S.mon.grpd.comp (S.braid (S.mon.tensorObj Y Z) X)
          (S.mon.tensorHom (S.braid Z Y) (S.mon.grpd.id X)) := by
        rw [hhex2]

private theorem sym_leftUnitor_braid (S : SymMonGrpd) (X : S.mon.grpd.Obj) :
    S.mon.grpd.comp (S.mon.leftUnitor X) (S.braid X S.mon.unit) = S.mon.rightUnitor X := by
  apply mon_tensor_id_right_inj
  apply grpd_cancel_left (S.braid X S.mon.unit)
  have h := congrArg (fun u => S.mon.grpd.comp (S.mon.leftUnitor (S.mon.tensorObj S.mon.unit X)) u)
    (S.hexagon1 X S.mon.unit S.mon.unit)
  have hL :
      S.mon.grpd.comp (S.mon.leftUnitor (S.mon.tensorObj S.mon.unit X))
        (S.mon.grpd.comp (S.mon.assoc S.mon.unit S.mon.unit X)
          (S.mon.grpd.comp (S.braid X (S.mon.tensorObj S.mon.unit S.mon.unit))
            (S.mon.assoc X S.mon.unit S.mon.unit))) =
      S.mon.grpd.comp (S.braid X S.mon.unit)
        (S.mon.tensorHom (S.mon.rightUnitor X) (S.mon.grpd.id S.mon.unit)) := by
    calc
      S.mon.grpd.comp (S.mon.leftUnitor (S.mon.tensorObj S.mon.unit X))
          (S.mon.grpd.comp (S.mon.assoc S.mon.unit S.mon.unit X)
            (S.mon.grpd.comp (S.braid X (S.mon.tensorObj S.mon.unit S.mon.unit))
              (S.mon.assoc X S.mon.unit S.mon.unit)))
        = S.mon.grpd.comp (S.mon.grpd.comp (S.mon.leftUnitor (S.mon.tensorObj S.mon.unit X))
            (S.mon.assoc S.mon.unit S.mon.unit X))
            (S.mon.grpd.comp (S.braid X (S.mon.tensorObj S.mon.unit S.mon.unit))
              (S.mon.assoc X S.mon.unit S.mon.unit)) := by
          simp only [S.mon.grpd.comp_assoc]
      _ = S.mon.grpd.comp (S.mon.grpd.comp (S.mon.tensorHom (S.mon.leftUnitor S.mon.unit) (S.mon.grpd.id X))
            (S.braid X (S.mon.tensorObj S.mon.unit S.mon.unit)))
            (S.mon.assoc X S.mon.unit S.mon.unit) := by
          rw [mon_leftUnitor_tensor S.mon S.mon.unit X]
          simp only [S.mon.grpd.comp_assoc]
      _ = S.mon.grpd.comp (S.braid X S.mon.unit)
            (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id X) (S.mon.leftUnitor S.mon.unit))
              (S.mon.assoc X S.mon.unit S.mon.unit)) := by
          rw [← S.braid_nat (S.mon.grpd.id X) (S.mon.leftUnitor S.mon.unit)]
          simp only [S.mon.grpd.comp_assoc]
      _ = S.mon.grpd.comp (S.braid X S.mon.unit)
            (S.mon.tensorHom (S.mon.rightUnitor X) (S.mon.grpd.id S.mon.unit)) := by
          rw [S.mon.triangle X S.mon.unit]
  have hR :
      S.mon.grpd.comp (S.mon.leftUnitor (S.mon.tensorObj S.mon.unit X))
        (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id S.mon.unit) (S.braid X S.mon.unit))
          (S.mon.grpd.comp (S.mon.assoc S.mon.unit X S.mon.unit)
            (S.mon.tensorHom (S.braid X S.mon.unit) (S.mon.grpd.id S.mon.unit)))) =
      S.mon.grpd.comp (S.braid X S.mon.unit)
        (S.mon.tensorHom (S.mon.grpd.comp (S.mon.leftUnitor X) (S.braid X S.mon.unit))
          (S.mon.grpd.id S.mon.unit)) := by
    calc
      S.mon.grpd.comp (S.mon.leftUnitor (S.mon.tensorObj S.mon.unit X))
          (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id S.mon.unit) (S.braid X S.mon.unit))
            (S.mon.grpd.comp (S.mon.assoc S.mon.unit X S.mon.unit)
              (S.mon.tensorHom (S.braid X S.mon.unit) (S.mon.grpd.id S.mon.unit))))
        = S.mon.grpd.comp (S.mon.grpd.comp (S.mon.leftUnitor (S.mon.tensorObj S.mon.unit X))
            (S.mon.tensorHom (S.mon.grpd.id S.mon.unit) (S.braid X S.mon.unit)))
            (S.mon.grpd.comp (S.mon.assoc S.mon.unit X S.mon.unit)
              (S.mon.tensorHom (S.braid X S.mon.unit) (S.mon.grpd.id S.mon.unit))) := by
          simp only [S.mon.grpd.comp_assoc]
      _ = S.mon.grpd.comp (S.braid X S.mon.unit)
            (S.mon.grpd.comp (S.mon.grpd.comp (S.mon.leftUnitor (S.mon.tensorObj X S.mon.unit))
              (S.mon.assoc S.mon.unit X S.mon.unit))
              (S.mon.tensorHom (S.braid X S.mon.unit) (S.mon.grpd.id S.mon.unit))) := by
          rw [S.mon.leftUnitor_nat (S.braid X S.mon.unit)]
          simp only [S.mon.grpd.comp_assoc]
      _ = S.mon.grpd.comp (S.braid X S.mon.unit)
            (S.mon.grpd.comp (S.mon.tensorHom (S.mon.leftUnitor X) (S.mon.grpd.id S.mon.unit))
              (S.mon.tensorHom (S.braid X S.mon.unit) (S.mon.grpd.id S.mon.unit))) := by
          rw [mon_leftUnitor_tensor S.mon X S.mon.unit]
      _ = S.mon.grpd.comp (S.braid X S.mon.unit)
            (S.mon.tensorHom (S.mon.grpd.comp (S.mon.leftUnitor X) (S.braid X S.mon.unit))
              (S.mon.grpd.id S.mon.unit)) := by
          rw [← S.mon.tensor_comp, S.mon.grpd.id_comp]
  exact hR.symm.trans (h.symm.trans hL)

private theorem sym_rightUnitor_braid (S : SymMonGrpd) (X : S.mon.grpd.Obj) :
    S.mon.grpd.comp (S.mon.rightUnitor X) (S.braid S.mon.unit X) = S.mon.leftUnitor X := by
  rw [← sym_leftUnitor_braid S X, S.mon.grpd.comp_assoc, S.symm S.mon.unit X, S.mon.grpd.comp_id]

/-- Canonical functor `Φ : SymMonGrpd → MonGrpd^{hC_2} ×_{Grpd^{hC_2}} Grpd`. -/
private def symToC2Fixed (S : SymMonGrpd) : C2FixedStr S.mon where
  tau :=
    { toGrpd := idGrpdFunctor S.mon.grpd
      mul_iso := fun X Y => S.braid Y X
      mul_nat := fun f g => S.braid_nat g f
      unit_iso := S.mon.grpd.id S.mon.unit
      assoc_compat := fun X Y Z => by
        dsimp only [MonGrpd.op, idGrpdFunctor]
        exact sym_braid_assoc_compat S X Y Z
      left_unit_compat := fun X => by
        dsimp only [MonGrpd.op, idGrpdFunctor]
        rw [S.mon.tensor_id, S.mon.grpd.comp_id]
        exact sym_leftUnitor_braid S X
      right_unit_compat := fun X => by
        dsimp only [MonGrpd.op, idGrpdFunctor]
        rw [S.mon.tensor_id, S.mon.grpd.comp_id]
        exact sym_rightUnitor_braid S X }
  tau_lifts_obj := fun _ => rfl
  tau_lifts_map := fun _ => rfl
  tau_invol_mul := fun X Y => by
    simp only
    dsimp only [idGrpdFunctor]
    exact S.symm X Y
  tau_invol_unit := by
    simp only
    dsimp only [idGrpdFunctor]
    exact S.mon.grpd.id_comp (S.mon.grpd.id S.mon.unit)

/-! ### Part 3: Main Negative Counterexample on `V = Grpd` -/

private theorem xor_cancel_left {a b c : Bool} (h : xor a b = xor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem xor_cancel_right {a b c : Bool} (h : xor b a = xor c a) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem xor_self_eq_false (a : Bool) : xor a a = false := by
  cases a <;> rfl

/-- Transported braiding morphism on `S.mon` induced by `G : G(Z/4, Z/2) → S.mon`. -/
private def transportedBraid {S : SymMonGrpd}
    (G : MonFunctor (picardMonGrpd ZMod4 ZMod2) S.mon)
    (a b : (picardMonGrpd ZMod4 ZMod2).grpd.Obj) :
    S.mon.grpd.Hom
      (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj a b))
      (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj b a)) :=
  S.mon.grpd.comp (G.mul_iso b a)
    (S.mon.grpd.comp (S.braid (G.toGrpd.obj a) (G.toGrpd.obj b)) (S.mon.grpd.inv (G.mul_iso a b)))

private theorem map_comp_snd {S : SymMonGrpd}
    (F : MonFunctor S.mon (picardMonGrpd ZMod4 ZMod2))
    {X Y Z : S.mon.grpd.Obj} (v : S.mon.grpd.Hom Y Z) (u : S.mon.grpd.Hom X Y) :
    (F.toGrpd.map (S.mon.grpd.comp v u)).2 = xor (F.toGrpd.map v).2 (F.toGrpd.map u).2 := by
  rw [F.toGrpd.map_comp]
  rfl

private theorem map_inv_snd {S : SymMonGrpd}
    (F : MonFunctor S.mon (picardMonGrpd ZMod4 ZMod2))
    {X Y : S.mon.grpd.Obj} (u : S.mon.grpd.Hom X Y) :
    (F.toGrpd.map (S.mon.grpd.inv u)).2 = (F.toGrpd.map u).2 := by
  rw [grpd_functor_map_inv F.toGrpd u]
  rfl

private theorem transportedBraid_right_add {S : SymMonGrpd}
    (F : MonFunctor S.mon (picardMonGrpd ZMod4 ZMod2))
    (G : MonFunctor (picardMonGrpd ZMod4 ZMod2) S.mon)
    (right_iso : MonNatIso (compMonFunctor F G) (idMonFunctor (picardMonGrpd ZMod4 ZMod2)))
    (a b c : (picardMonGrpd ZMod4 ZMod2).grpd.Obj) :
    (F.toGrpd.map (transportedBraid G a ((picardMonGrpd ZMod4 ZMod2).tensorObj b c))).2 =
    xor (F.toGrpd.map (transportedBraid G a b)).2 (F.toGrpd.map (transportedBraid G a c)).2 := by
  have hF_assoc : ∀ x y z : (picardMonGrpd ZMod4 ZMod2).grpd.Obj,
      (F.toGrpd.map (G.toGrpd.map ((picardMonGrpd ZMod4 ZMod2).assoc x y z))).2 = false := by
    intro x y z
    have hnat := congrArg Prod.snd (right_iso.nat ((picardMonGrpd ZMod4 ZMod2).assoc x y z))
    dsimp only [compMonFunctor, compGrpdFunctor, idMonFunctor, idGrpdFunctor] at hnat
    have heq_obj :
        (picardMonGrpd ZMod4 ZMod2).tensorObj ((picardMonGrpd ZMod4 ZMod2).tensorObj x y) z =
        (picardMonGrpd ZMod4 ZMod2).tensorObj x ((picardMonGrpd ZMod4 ZMod2).tensorObj y z) :=
      ZMod4.add_assoc x y z
    have hcomp_eq :
        (right_iso.comp ((picardMonGrpd ZMod4 ZMod2).tensorObj x ((picardMonGrpd ZMod4 ZMod2).tensorObj y z))).2 =
        (right_iso.comp ((picardMonGrpd ZMod4 ZMod2).tensorObj ((picardMonGrpd ZMod4 ZMod2).tensorObj x y) z)).2 := by
      rw [heq_obj]
    change xor (right_iso.comp _).2 (F.toGrpd.map (G.toGrpd.map ((picardMonGrpd ZMod4 ZMod2).assoc x y z))).2 =
      xor false (right_iso.comp _).2 at hnat
    rw [hcomp_eq] at hnat
    have hfalse : xor false (right_iso.comp ((picardMonGrpd ZMod4 ZMod2).tensorObj ((picardMonGrpd ZMod4 ZMod2).tensorObj x y) z)).2 =
        xor (right_iso.comp ((picardMonGrpd ZMod4 ZMod2).tensorObj ((picardMonGrpd ZMod4 ZMod2).tensorObj x y) z)).2 false := by
      cases (right_iso.comp ((picardMonGrpd ZMod4 ZMod2).tensorObj ((picardMonGrpd ZMod4 ZMod2).tensorObj x y) z)).2 <;> rfl
    rw [hfalse] at hnat
    exact xor_cancel_left hnat
  have hF_id_tensor : ∀ x y z : (picardMonGrpd ZMod4 ZMod2).grpd.Obj,
      (F.toGrpd.map (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj x)) (transportedBraid G y z))).2 =
      (F.toGrpd.map (transportedBraid G y z)).2 := by
    intro x y z
    have hnat := congrArg Prod.snd (F.mul_nat (S.mon.grpd.id (G.toGrpd.obj x)) (transportedBraid G y z))
    rw [F.toGrpd.map_id] at hnat
    change xor (F.mul_iso (G.toGrpd.obj x) (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj z y))).2
        (xor false (F.toGrpd.map (transportedBraid G y z)).2) =
      xor (F.toGrpd.map (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj x)) (transportedBraid G y z))).2
        (F.mul_iso (G.toGrpd.obj x) (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj y z))).2 at hnat
    have hcomm : (picardMonGrpd ZMod4 ZMod2).tensorObj y z = (picardMonGrpd ZMod4 ZMod2).tensorObj z y :=
      ZMod4.add_comm y z
    have hmul_eq :
        (F.mul_iso (G.toGrpd.obj x) (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj z y))).2 =
        (F.mul_iso (G.toGrpd.obj x) (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj y z))).2 := by
      rw [hcomm]
    rw [hmul_eq] at hnat
    have hsym : xor (F.mul_iso (G.toGrpd.obj x) (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj y z))).2
          (xor false (F.toGrpd.map (transportedBraid G y z)).2) =
        xor (F.toGrpd.map (transportedBraid G y z)).2
          (F.mul_iso (G.toGrpd.obj x) (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj y z))).2 := by
      cases (F.mul_iso (G.toGrpd.obj x) (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj y z))).2 <;>
        cases (F.toGrpd.map (transportedBraid G y z)).2 <;> rfl
    rw [hsym] at hnat
    exact (xor_cancel_right hnat).symm
  have hF_tensor_id : ∀ x y z : (picardMonGrpd ZMod4 ZMod2).grpd.Obj,
      (F.toGrpd.map (S.mon.tensorHom (transportedBraid G x y) (S.mon.grpd.id (G.toGrpd.obj z)))).2 =
      (F.toGrpd.map (transportedBraid G x y)).2 := by
    intro x y z
    have hnat := congrArg Prod.snd (F.mul_nat (transportedBraid G x y) (S.mon.grpd.id (G.toGrpd.obj z)))
    rw [F.toGrpd.map_id] at hnat
    change xor (F.mul_iso (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj y x)) (G.toGrpd.obj z)).2
        (xor (F.toGrpd.map (transportedBraid G x y)).2 false) =
      xor (F.toGrpd.map (S.mon.tensorHom (transportedBraid G x y) (S.mon.grpd.id (G.toGrpd.obj z)))).2
        (F.mul_iso (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj x y)) (G.toGrpd.obj z)).2 at hnat
    have hcomm : (picardMonGrpd ZMod4 ZMod2).tensorObj x y = (picardMonGrpd ZMod4 ZMod2).tensorObj y x :=
      ZMod4.add_comm x y
    have hmul_eq :
        (F.mul_iso (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj y x)) (G.toGrpd.obj z)).2 =
        (F.mul_iso (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj x y)) (G.toGrpd.obj z)).2 := by
      rw [hcomm]
    rw [hmul_eq] at hnat
    have hsym : xor (F.mul_iso (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj x y)) (G.toGrpd.obj z)).2
          (xor (F.toGrpd.map (transportedBraid G x y)).2 false) =
        xor (F.toGrpd.map (transportedBraid G x y)).2
          (F.mul_iso (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj x y)) (G.toGrpd.obj z)).2 := by
      cases (F.mul_iso (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj x y)) (G.toGrpd.obj z)).2 <;>
        cases (F.toGrpd.map (transportedBraid G x y)).2 <;> rfl
    rw [hsym] at hnat
    exact (xor_cancel_right hnat).symm
  have hM_assoc : ∀ x y z : (picardMonGrpd ZMod4 ZMod2).grpd.Obj,
      S.mon.assoc (G.toGrpd.obj x) (G.toGrpd.obj y) (G.toGrpd.obj z) =
      S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj x)) (S.mon.grpd.inv (G.mul_iso y z)))
        (S.mon.grpd.comp (S.mon.grpd.inv (G.mul_iso x ((picardMonGrpd ZMod4 ZMod2).tensorObj y z)))
          (S.mon.grpd.comp (G.toGrpd.map ((picardMonGrpd ZMod4 ZMod2).assoc x y z))
            (S.mon.grpd.comp (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj x y) z)
              (S.mon.tensorHom (G.mul_iso x y) (S.mon.grpd.id (G.toGrpd.obj z)))))) := by
    intro x y z
    have h1 := congrArg (fun u =>
      S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj x)) (S.mon.grpd.inv (G.mul_iso y z)))
        (S.mon.grpd.comp (S.mon.grpd.inv (G.mul_iso x ((picardMonGrpd ZMod4 ZMod2).tensorObj y z))) u))
      (G.assoc_compat x y z)
    rw [← S.mon.grpd.comp_assoc (S.mon.grpd.inv (G.mul_iso x ((picardMonGrpd ZMod4 ZMod2).tensorObj y z)))
          (G.mul_iso x ((picardMonGrpd ZMod4 ZMod2).tensorObj y z)),
        S.mon.grpd.inv_comp, S.mon.grpd.id_comp,
        ← S.mon.grpd.comp_assoc (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj x)) (S.mon.grpd.inv (G.mul_iso y z)))
          (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj x)) (G.mul_iso y z)),
        ← S.mon.tensor_comp, S.mon.grpd.id_comp, S.mon.grpd.inv_comp, S.mon.tensor_id, S.mon.grpd.id_comp] at h1
    exact h1.symm
  have hhex := congrArg (fun u =>
    S.mon.grpd.comp (G.mul_iso b ((picardMonGrpd ZMod4 ZMod2).tensorObj c a))
      (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj b)) (G.mul_iso c a))
        (S.mon.grpd.comp u
          (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.inv (G.mul_iso a b)) (S.mon.grpd.id (G.toGrpd.obj c)))
            (S.mon.grpd.inv (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c))))))
    (S.hexagon1 (G.toGrpd.obj a) (G.toGrpd.obj b) (G.toGrpd.obj c))
  have hLHS :
      S.mon.grpd.comp (G.mul_iso b ((picardMonGrpd ZMod4 ZMod2).tensorObj c a))
        (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj b)) (G.mul_iso c a))
          (S.mon.grpd.comp (S.mon.grpd.comp (S.mon.assoc (G.toGrpd.obj b) (G.toGrpd.obj c) (G.toGrpd.obj a))
            (S.mon.grpd.comp (S.braid (G.toGrpd.obj a) (S.mon.tensorObj (G.toGrpd.obj b) (G.toGrpd.obj c)))
              (S.mon.assoc (G.toGrpd.obj a) (G.toGrpd.obj b) (G.toGrpd.obj c))))
            (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.inv (G.mul_iso a b)) (S.mon.grpd.id (G.toGrpd.obj c)))
              (S.mon.grpd.inv (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c))))) =
      S.mon.grpd.comp (G.toGrpd.map ((picardMonGrpd ZMod4 ZMod2).assoc b c a))
        (S.mon.grpd.comp (transportedBraid G a ((picardMonGrpd ZMod4 ZMod2).tensorObj b c))
          (G.toGrpd.map ((picardMonGrpd ZMod4 ZMod2).assoc a b c))) := by
    have ha2 :
        S.mon.grpd.comp (S.mon.assoc (G.toGrpd.obj a) (G.toGrpd.obj b) (G.toGrpd.obj c))
          (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.inv (G.mul_iso a b)) (S.mon.grpd.id (G.toGrpd.obj c)))
            (S.mon.grpd.inv (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c))) =
        S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj a)) (S.mon.grpd.inv (G.mul_iso b c)))
          (S.mon.grpd.comp (S.mon.grpd.inv (G.mul_iso a ((picardMonGrpd ZMod4 ZMod2).tensorObj b c)))
            (G.toGrpd.map ((picardMonGrpd ZMod4 ZMod2).assoc a b c))) := by
      have hc :
          S.mon.grpd.comp (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c)
            (S.mon.grpd.comp (S.mon.tensorHom (G.mul_iso a b) (S.mon.grpd.id (G.toGrpd.obj c)))
              (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.inv (G.mul_iso a b)) (S.mon.grpd.id (G.toGrpd.obj c)))
                (S.mon.grpd.inv (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c)))) =
          S.mon.grpd.id (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c)) := by
        rw [← S.mon.grpd.comp_assoc (S.mon.tensorHom (G.mul_iso a b) (S.mon.grpd.id (G.toGrpd.obj c))),
            ← S.mon.tensor_comp, S.mon.grpd.comp_inv, S.mon.grpd.id_comp, S.mon.tensor_id,
            S.mon.grpd.id_comp, S.mon.grpd.comp_inv]
      rw [hM_assoc a b c]
      simp only [S.mon.grpd.comp_assoc]
      rw [hc, S.mon.grpd.comp_id]
    have hstep1 :
        S.mon.grpd.comp (G.mul_iso b ((picardMonGrpd ZMod4 ZMod2).tensorObj c a))
          (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj b)) (G.mul_iso c a))
            (S.mon.grpd.comp (S.mon.grpd.comp (S.mon.assoc (G.toGrpd.obj b) (G.toGrpd.obj c) (G.toGrpd.obj a))
              (S.mon.grpd.comp (S.braid (G.toGrpd.obj a) (S.mon.tensorObj (G.toGrpd.obj b) (G.toGrpd.obj c)))
                (S.mon.assoc (G.toGrpd.obj a) (G.toGrpd.obj b) (G.toGrpd.obj c))))
              (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.inv (G.mul_iso a b)) (S.mon.grpd.id (G.toGrpd.obj c)))
                (S.mon.grpd.inv (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c))))) =
        S.mon.grpd.comp (S.mon.grpd.comp (G.mul_iso b ((picardMonGrpd ZMod4 ZMod2).tensorObj c a))
          (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj b)) (G.mul_iso c a))
            (S.mon.assoc (G.toGrpd.obj b) (G.toGrpd.obj c) (G.toGrpd.obj a))))
          (S.mon.grpd.comp (S.braid (G.toGrpd.obj a) (S.mon.tensorObj (G.toGrpd.obj b) (G.toGrpd.obj c)))
            (S.mon.grpd.comp (S.mon.assoc (G.toGrpd.obj a) (G.toGrpd.obj b) (G.toGrpd.obj c))
              (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.inv (G.mul_iso a b)) (S.mon.grpd.id (G.toGrpd.obj c)))
                (S.mon.grpd.inv (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c))))) := by
      simp only [S.mon.grpd.comp_assoc]
    rw [hstep1, ← G.assoc_compat b c a, ha2]
    simp only [S.mon.grpd.comp_assoc]
    have hbnat :
        S.mon.grpd.comp (S.mon.tensorHom (G.mul_iso b c) (S.mon.grpd.id (G.toGrpd.obj a)))
          (S.mon.grpd.comp (S.braid (G.toGrpd.obj a) (S.mon.tensorObj (G.toGrpd.obj b) (G.toGrpd.obj c)))
            (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj a)) (S.mon.grpd.inv (G.mul_iso b c)))
              (S.mon.grpd.comp (S.mon.grpd.inv (G.mul_iso a ((picardMonGrpd ZMod4 ZMod2).tensorObj b c)))
                (G.toGrpd.map ((picardMonGrpd ZMod4 ZMod2).assoc a b c))))) =
        S.mon.grpd.comp (S.braid (G.toGrpd.obj a) (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj b c)))
          (S.mon.grpd.comp (S.mon.grpd.inv (G.mul_iso a ((picardMonGrpd ZMod4 ZMod2).tensorObj b c)))
            (G.toGrpd.map ((picardMonGrpd ZMod4 ZMod2).assoc a b c))) := by
      rw [← S.mon.grpd.comp_assoc (S.mon.tensorHom (G.mul_iso b c) (S.mon.grpd.id (G.toGrpd.obj a))),
          ← S.braid_nat (S.mon.grpd.id (G.toGrpd.obj a)) (G.mul_iso b c),
          S.mon.grpd.comp_assoc,
          ← S.mon.grpd.comp_assoc (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj a)) (G.mul_iso b c)),
          ← S.mon.tensor_comp, S.mon.grpd.id_comp, S.mon.grpd.comp_inv, S.mon.tensor_id, S.mon.grpd.id_comp]
    rw [hbnat]
    dsimp only [transportedBraid]
    simp only [S.mon.grpd.comp_assoc]
  have hRHS :
      S.mon.grpd.comp (G.mul_iso b ((picardMonGrpd ZMod4 ZMod2).tensorObj c a))
        (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj b)) (G.mul_iso c a))
          (S.mon.grpd.comp (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj b)) (S.braid (G.toGrpd.obj a) (G.toGrpd.obj c)))
            (S.mon.grpd.comp (S.mon.assoc (G.toGrpd.obj b) (G.toGrpd.obj a) (G.toGrpd.obj c))
              (S.mon.tensorHom (S.braid (G.toGrpd.obj a) (G.toGrpd.obj b)) (S.mon.grpd.id (G.toGrpd.obj c)))))
            (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.inv (G.mul_iso a b)) (S.mon.grpd.id (G.toGrpd.obj c)))
              (S.mon.grpd.inv (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c))))) =
      S.mon.grpd.comp (G.mul_iso b ((picardMonGrpd ZMod4 ZMod2).tensorObj c a))
        (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj b)) (transportedBraid G a c))
          (S.mon.grpd.comp (S.mon.grpd.inv (G.mul_iso b ((picardMonGrpd ZMod4 ZMod2).tensorObj a c)))
            (S.mon.grpd.comp (G.toGrpd.map ((picardMonGrpd ZMod4 ZMod2).assoc b a c))
              (S.mon.grpd.comp (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj b a) c)
                (S.mon.grpd.comp (S.mon.tensorHom (transportedBraid G a b) (S.mon.grpd.id (G.toGrpd.obj c)))
                  (S.mon.grpd.inv (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c))))))) := by
    have ht1 :
        S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj b)) (transportedBraid G a c) =
        S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj b)) (G.mul_iso c a))
          (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj b)) (S.braid (G.toGrpd.obj a) (G.toGrpd.obj c)))
            (S.mon.tensorHom (S.mon.grpd.id (G.toGrpd.obj b)) (S.mon.grpd.inv (G.mul_iso a c)))) := by
      dsimp only [transportedBraid]
      rw [← S.mon.tensor_comp, ← S.mon.tensor_comp, S.mon.grpd.id_comp, S.mon.grpd.id_comp]
    have ht2 :
        S.mon.tensorHom (transportedBraid G a b) (S.mon.grpd.id (G.toGrpd.obj c)) =
        S.mon.grpd.comp (S.mon.tensorHom (G.mul_iso b a) (S.mon.grpd.id (G.toGrpd.obj c)))
          (S.mon.grpd.comp (S.mon.tensorHom (S.braid (G.toGrpd.obj a) (G.toGrpd.obj b)) (S.mon.grpd.id (G.toGrpd.obj c)))
            (S.mon.tensorHom (S.mon.grpd.inv (G.mul_iso a b)) (S.mon.grpd.id (G.toGrpd.obj c)))) := by
      dsimp only [transportedBraid]
      rw [← S.mon.tensor_comp, ← S.mon.tensor_comp, S.mon.grpd.id_comp, S.mon.grpd.id_comp]
    rw [ht1, ht2, hM_assoc b a c]
    simp only [S.mon.grpd.comp_assoc]
  have hEq := hLHS.symm.trans (hhex.trans hRHS)
  have hSnd := congrArg (fun u => (F.toGrpd.map u).2) hEq
  simp only [map_comp_snd, map_inv_snd, hF_assoc, hF_id_tensor, hF_tensor_id] at hSnd
  have hca : (picardMonGrpd ZMod4 ZMod2).tensorObj c a = (picardMonGrpd ZMod4 ZMod2).tensorObj a c :=
    ZMod4.add_comm c a
  have hba : (picardMonGrpd ZMod4 ZMod2).tensorObj b a = (picardMonGrpd ZMod4 ZMod2).tensorObj a b :=
    ZMod4.add_comm b a
  have hm1 :
      (F.toGrpd.map (G.mul_iso b ((picardMonGrpd ZMod4 ZMod2).tensorObj c a))).2 =
      (F.toGrpd.map (G.mul_iso b ((picardMonGrpd ZMod4 ZMod2).tensorObj a c))).2 := by
    rw [hca]
  have hm2 :
      (F.toGrpd.map (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj b a) c)).2 =
      (F.toGrpd.map (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c)).2 := by
    rw [hba]
  rw [hm1, hm2] at hSnd
  revert hSnd
  generalize (F.toGrpd.map (G.mul_iso b ((picardMonGrpd ZMod4 ZMod2).tensorObj a c))).2 = u1
  generalize (F.toGrpd.map (G.mul_iso ((picardMonGrpd ZMod4 ZMod2).tensorObj a b) c)).2 = u2
  generalize (F.toGrpd.map (transportedBraid G a ((picardMonGrpd ZMod4 ZMod2).tensorObj b c))).2 = v0
  generalize (F.toGrpd.map (transportedBraid G a b)).2 = v1
  generalize (F.toGrpd.map (transportedBraid G a c)).2 = v2
  cases u1 <;> cases u2 <;> cases v0 <;> cases v1 <;> cases v2 <;> (intro h; first | rfl | cases h)

private theorem compat_diag_eq {S : SymMonGrpd}
    (F : MonFunctor S.mon (picardMonGrpd ZMod4 ZMod2))
    (G : MonFunctor (picardMonGrpd ZMod4 ZMod2) S.mon)
    (right_iso : MonNatIso (compMonFunctor F G) (idMonFunctor (picardMonGrpd ZMod4 ZMod2)))
    (θ : MonNatIso (compMonFunctor counterexampleC2.tau F) (compMonFunctor F.op (symToC2Fixed S).tau))
    (a : (picardMonGrpd ZMod4 ZMod2).grpd.Obj) :
    xor (θ.comp (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj a a))).2 (muZ4Z2 a a) =
    (F.toGrpd.map (transportedBraid G a a)).2 := by
  have hFG_obj : F.toGrpd.obj (G.toGrpd.obj a) = a := (right_iso.comp a).1.down
  have hγ_diag : (F.toGrpd.map (transportedBraid G a a)).2 =
      (F.toGrpd.map (S.braid (G.toGrpd.obj a) (G.toGrpd.obj a))).2 := by
    dsimp only [transportedBraid]
    rw [map_comp_snd, map_comp_snd, map_inv_snd]
    cases (F.toGrpd.map (G.mul_iso a a)).2 <;>
      cases (F.toGrpd.map (S.braid (G.toGrpd.obj a) (G.toGrpd.obj a))).2 <;> rfl
  have hθ_nat := congrArg Prod.snd (θ.nat (G.mul_iso a a))
  change xor (θ.comp (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj a a))).2 (F.toGrpd.map (G.mul_iso a a)).2 =
    xor (F.toGrpd.map (G.mul_iso a a)).2 (θ.comp (S.mon.tensorObj (G.toGrpd.obj a) (G.toGrpd.obj a))).2 at hθ_nat
  have hθ_tensor : (θ.comp (S.mon.tensorObj (G.toGrpd.obj a) (G.toGrpd.obj a))).2 =
      (θ.comp (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj a a))).2 := by
    revert hθ_nat
    generalize (F.toGrpd.map (G.mul_iso a a)).2 = f0
    generalize (θ.comp (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj a a))).2 = t1
    generalize (θ.comp (S.mon.tensorObj (G.toGrpd.obj a) (G.toGrpd.obj a))).2 = t2
    cases f0 <;> cases t1 <;> cases t2 <;> (intro h; first | rfl | cases h)
  have hθ_mul := congrArg Prod.snd (θ.mul_compat (G.toGrpd.obj a) (G.toGrpd.obj a))
  dsimp only [compMonFunctor, compGrpdFunctor, counterexampleC2, symToC2Fixed,
              MonFunctor.op, MonGrpd.op, idGrpdFunctor, picardMonGrpd, picardGrpd, ZMod2] at hθ_mul
  have hmu_eq : muZ4Z2 (F.toGrpd.obj (G.toGrpd.obj a)) (F.toGrpd.obj (G.toGrpd.obj a)) = muZ4Z2 a a := by
    rw [hFG_obj]
  rw [hmu_eq, hθ_tensor, ← hγ_diag] at hθ_mul
  revert hθ_mul
  generalize (θ.comp (G.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj a a))).2 = t1
  generalize (F.mul_iso (G.toGrpd.obj a) (G.toGrpd.obj a)).2 = f1
  generalize muZ4Z2 a a = mu1
  generalize (F.toGrpd.map (transportedBraid G a a)).2 = g1
  generalize (θ.comp (G.toGrpd.obj a)).2 = t2
  cases t1 <;> cases f1 <;> cases mu1 <;> cases g1 <;> cases t2 <;> (intro h; first | rfl | cases h)

private theorem no_sym_refines_counterexample (S : SymMonGrpd) :
    ¬ Nonempty (C2FixedEquiv (symToC2Fixed S) counterexampleC2) := by
  rintro ⟨E⟩
  let z0 : (picardMonGrpd ZMod4 ZMod2).grpd.Obj := (⟨0, by omega⟩ : Fin 4)
  let z1 : (picardMonGrpd ZMod4 ZMod2).grpd.Obj := (⟨1, by omega⟩ : Fin 4)
  let z2 : (picardMonGrpd ZMod4 ZMod2).grpd.Obj := (⟨2, by omega⟩ : Fin 4)
  have hz00 : (picardMonGrpd ZMod4 ZMod2).tensorObj z0 z0 = z0 := Fin.ext rfl
  have hz11 : (picardMonGrpd ZMod4 ZMod2).tensorObj z1 z1 = z2 := Fin.ext rfl
  have hz22 : (picardMonGrpd ZMod4 ZMod2).tensorObj z2 z2 = z0 := Fin.ext (by dsimp only [picardMonGrpd, ZMod4, z0, z2])
  have hγ00 : (E.equiv.toFun.toGrpd.map (transportedBraid E.equiv.invFun z0 z0)).2 = false := by
    have h := transportedBraid_right_add E.equiv.toFun E.equiv.invFun E.equiv.right_iso z0 z0 z0
    have hl : (E.equiv.toFun.toGrpd.map (transportedBraid E.equiv.invFun z0 ((picardMonGrpd ZMod4 ZMod2).tensorObj z0 z0))).2 =
        (E.equiv.toFun.toGrpd.map (transportedBraid E.equiv.invFun z0 z0)).2 :=
      congrArg (fun x => (E.equiv.toFun.toGrpd.map (transportedBraid E.equiv.invFun z0 x)).2) hz00
    exact hl.symm.trans (h.trans (xor_self_eq_false _))
  have hγ22 : (E.equiv.toFun.toGrpd.map (transportedBraid E.equiv.invFun z2 z2)).2 = false := by
    have h := transportedBraid_right_add E.equiv.toFun E.equiv.invFun E.equiv.right_iso z2 z1 z1
    have hl : (E.equiv.toFun.toGrpd.map (transportedBraid E.equiv.invFun z2 ((picardMonGrpd ZMod4 ZMod2).tensorObj z1 z1))).2 =
        (E.equiv.toFun.toGrpd.map (transportedBraid E.equiv.invFun z2 z2)).2 := by
      rw [hz11]
    exact hl.symm.trans (h.trans (xor_self_eq_false _))
  have h0 := compat_diag_eq E.equiv.toFun E.equiv.invFun E.equiv.right_iso E.compat z0
  have h2 := compat_diag_eq E.equiv.toFun E.equiv.invFun E.equiv.right_iso E.compat z2
  have hc0 : (E.compat.comp (E.equiv.invFun.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj z0 z0))).2 =
      (E.compat.comp (E.equiv.invFun.toGrpd.obj z0)).2 := by rw [hz00]
  have hc2 : (E.compat.comp (E.equiv.invFun.toGrpd.obj ((picardMonGrpd ZMod4 ZMod2).tensorObj z2 z2))).2 =
      (E.compat.comp (E.equiv.invFun.toGrpd.obj z0)).2 := by rw [hz22]
  have hm0 : muZ4Z2 z0 z0 = false := rfl
  have hm2 : muZ4Z2 z2 z2 = true := rfl
  rw [hc0, hm0, hγ00] at h0
  rw [hc2, hm2, hγ22] at h2
  revert h0 h2
  generalize (E.compat.comp (E.equiv.invFun.toGrpd.obj z0)).2 = t
  cases t <;> (intro h0 h2; first | exact Bool.noConfusion h0 | exact Bool.noConfusion h2)

/-! ### Part 4: Cohomological Obstruction on Skeletal Picard Groupoids -/

private theorem ab_zero_of_add_self (B : AbData) (x : B.carrier) (h : x = B.add x x) :
    x = B.zero := by
  have h1 := congrArg (B.add (B.neg x)) h
  rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h1
  exact h1.symm

private theorem alt_bichar_to_alt_2cocycle (A B : AbData) (γ : A.carrier → A.carrier → B.carrier)
    (hγ : IsAltBichar A B γ) : IsAlt2Cocycle A B γ := by
  rcases hγ with ⟨hL, hR, halt⟩
  refine ⟨?_, ?_, ?_, halt⟩
  · intro x y z
    rw [hR x y z, hL x y z, B.add_assoc, B.add_comm (γ x y) (B.add (γ x z) (γ y z)),
        B.add_assoc]
  · intro x
    apply ab_zero_of_add_self B
    have h := hL A.zero A.zero x
    rw [A.zero_add] at h
    exact h
  · intro x
    apply ab_zero_of_add_self B
    have h := hR x A.zero A.zero
    rw [A.zero_add] at h
    exact h

private theorem muZ4Z2_is_alt_2cocycle : IsAlt2Cocycle ZMod4 ZMod2 muZ4Z2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    dsimp only [ZMod4, ZMod2, muZ4Z2]
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; rcases z with ⟨z, hz⟩
    revert x y z
    decide
  · intro x
    dsimp only [ZMod4, ZMod2, muZ4Z2]
    rcases x with ⟨x, hx⟩
    revert x
    decide
  · intro x
    dsimp only [ZMod4, ZMod2, muZ4Z2]
    rcases x with ⟨x, hx⟩
    revert x
    decide
  · intro x y
    dsimp only [ZMod4, ZMod2, muZ4Z2]
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    revert x y
    decide

private theorem muZ4Z2_not_cohomologous_alt_bichar
    (γ : Fin 4 → Fin 4 → Bool) (f : Fin 4 → Bool)
    (hγ : IsAltBichar ZMod4 ZMod2 γ) :
    ∃ x y : Fin 4, muZ4Z2 x y ≠ xor (γ x y) (xor (f x) (xor (f y) (f (ZMod4.add x y)))) := by
  rcases hγ with ⟨_, hR, _⟩
  have hγ00 : γ ⟨0, by omega⟩ ⟨0, by omega⟩ = false := by
    have h := hR ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
    have hadd : ZMod4.add ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
    dsimp only [ZMod2] at h
    rw [hadd, xor_self_eq_false] at h
    exact h
  have hγ22 : γ ⟨2, by omega⟩ ⟨2, by omega⟩ = false := by
    have h := hR ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
    have hadd : ZMod4.add ⟨1, by omega⟩ ⟨1, by omega⟩ = ⟨2, by omega⟩ := rfl
    dsimp only [ZMod2] at h
    rw [hadd, xor_self_eq_false] at h
    exact h
  cases hf0 : f ⟨0, by omega⟩
  · refine ⟨⟨2, by omega⟩, ⟨2, by omega⟩, ?_⟩
    have hadd : ZMod4.add ⟨2, by omega⟩ ⟨2, by omega⟩ = ⟨0, by omega⟩ := rfl
    have hmu : muZ4Z2 ⟨2, by omega⟩ ⟨2, by omega⟩ = true := rfl
    rw [hadd, hmu, hγ22, hf0]
    cases f ⟨2, by omega⟩ <;> decide
  · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
    have hadd : ZMod4.add ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
    have hmu : muZ4Z2 ⟨0, by omega⟩ ⟨0, by omega⟩ = false := rfl
    rw [hadd, hmu, hγ00, hf0]
    decide

end OMA.P_mo_512589

theorem OMA.solution : type_of% @OMA.S_mo_512589.main :=
  ⟨OMA.P_mo_512589.monoid_id_anti_inv_iff_comm,
   ⟨OMA.P_mo_512589.symToC2Fixed,
    fun _ _ _ => rfl,
    OMA.P_mo_512589.no_sym_refines_counterexample⟩,
   OMA.P_mo_512589.alt_bichar_to_alt_2cocycle,
   OMA.P_mo_512589.muZ4Z2_is_alt_2cocycle,
   OMA.P_mo_512589.muZ4Z2_not_cohomologous_alt_bichar⟩
