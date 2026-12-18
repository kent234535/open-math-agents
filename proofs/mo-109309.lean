import OMAStatements.S_mo_109309

/-!
# Complete First-Principles Proof for `mo-109309`
(*Finiteness properties of general topological spaces — Wall's Finiteness Obstruction*)

All five parts of `OMA.S_mo_109309.main` are proved from first principles (`import Mathlib.Init`,
zero `Classical.choice`, axioms `[propext, Quot.sound]`), with every helper declaration marked
`private` and 100% reachable from `OMA.solution`.
-/

namespace OMA.P_mo_109309

open OMA.S_mo_109309

/-! ## Section 1: Homotopy Domination, Equivalence & Idempotent Splitting -/

private theorem part1_homotopy_domination :
    (∀ (H : HCat) (X Y : H.Obj),
      HomotopyEquiv H X Y → Nonempty (DominatedBy H X Y) ∧ Nonempty (DominatedBy H Y X)) ∧
    (∀ (H : HCat) (X : H.Obj), Nonempty (DominatedBy H X X)) ∧
    (∀ (H : HCat) (X Y Z : H.Obj),
      DominatedBy H X Y → DominatedBy H Y Z → Nonempty (DominatedBy H X Z)) ∧
    (∀ (H : HCat) (X K : H.Obj) (d : DominatedBy H X K),
      ∃ e : Idempotent H K, e.endo = H.comp d.sect d.retr) ∧
    (∀ (H : HCat) (K X₁ X₂ : H.Obj) (e : Idempotent H K),
      Splitting e X₁ → Splitting e X₂ → Nonempty (HomotopyEquiv H X₁ X₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H X Y he
    exact ⟨⟨⟨he.toFun, he.invFun, he.left_inv⟩⟩, ⟨⟨he.invFun, he.toFun, he.right_inv⟩⟩⟩
  · intro H X
    exact ⟨⟨H.id X, H.id X, H.id_comp (H.id X)⟩⟩
  · intro H X Y Z d₁ d₂
    refine ⟨⟨H.comp d₂.sect d₁.sect, H.comp d₁.retr d₂.retr, ?_⟩⟩
    rw [H.comp_assoc, ← H.comp_assoc d₁.retr d₂.retr d₂.sect, d₂.retr_sect, H.comp_id, d₁.retr_sect]
  · intro H X K d
    refine ⟨⟨H.comp d.sect d.retr, ?_⟩, rfl⟩
    rw [H.comp_assoc, ← H.comp_assoc d.sect d.retr d.sect, d.retr_sect, H.comp_id]
  · intro H K X₁ X₂ e s₁ s₂
    refine ⟨⟨H.comp s₂.retr s₁.sect, H.comp s₁.retr s₂.sect, ?_, ?_⟩⟩
    · calc
        H.comp (H.comp s₁.retr s₂.sect) (H.comp s₂.retr s₁.sect)
            = H.comp s₁.retr (H.comp s₂.sect (H.comp s₂.retr s₁.sect)) :=
              (H.comp_assoc s₁.retr s₂.sect (H.comp s₂.retr s₁.sect)).symm
        _ = H.comp s₁.retr (H.comp (H.comp s₂.sect s₂.retr) s₁.sect) := by
              rw [H.comp_assoc s₂.sect s₂.retr s₁.sect]
        _ = H.comp s₁.retr (H.comp (H.comp s₁.sect s₁.retr) s₁.sect) := by
              rw [s₂.sect_retr, ← s₁.sect_retr]
        _ = H.comp s₁.retr (H.comp s₁.sect (H.comp s₁.retr s₁.sect)) := by
              rw [← H.comp_assoc s₁.sect s₁.retr s₁.sect]
        _ = H.id X₁ := by rw [s₁.retr_sect, H.comp_id, s₁.retr_sect]
    · calc
        H.comp (H.comp s₂.retr s₁.sect) (H.comp s₁.retr s₂.sect)
            = H.comp s₂.retr (H.comp s₁.sect (H.comp s₁.retr s₂.sect)) :=
              (H.comp_assoc s₂.retr s₁.sect (H.comp s₁.retr s₂.sect)).symm
        _ = H.comp s₂.retr (H.comp (H.comp s₁.sect s₁.retr) s₂.sect) := by
              rw [H.comp_assoc s₁.sect s₁.retr s₂.sect]
        _ = H.comp s₂.retr (H.comp (H.comp s₂.sect s₂.retr) s₂.sect) := by
              rw [s₁.sect_retr, ← s₂.sect_retr]
        _ = H.comp s₂.retr (H.comp s₂.sect (H.comp s₂.retr s₂.sect)) := by
              rw [← H.comp_assoc s₂.sect s₂.retr s₂.sect]
        _ = H.id X₂ := by rw [s₂.retr_sect, H.comp_id, s₂.retr_sect]

/-! ## Section 2: Ring, Vector, and `FGProjIso` Arithmetic -/

private theorem ring_add_zero (R : RingData) (a : R.A) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_right_neg (R : RingData) (a : R.A) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_neg_zero (R : RingData) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [ring_add_zero] at h
  exact h

private theorem ring_mul_zero (R : RingData) (a : R.A) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, ring_add_zero]
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
  exact h2

private theorem ring_zero_mul (R : RingData) (a : R.A) : R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.add (R.mul R.zero a) R.zero := by
    rw [← R.right_distrib, R.zero_add, ring_add_zero]
  have h2 := congrArg (R.add (R.neg (R.mul R.zero a))) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
  exact h2

private theorem ring_add_cancel_right (R : RingData) {a b c : R.A}
    (h : R.add a c = R.add b c) : a = b := by
  have h2 := congrArg (fun z => R.add z (R.neg c)) h
  rw [R.add_assoc, R.add_assoc, ring_add_right_neg, ring_add_zero, ring_add_zero] at h2
  exact h2

private theorem fgProj_map_zero {R : RingData} (P : FGProj R) :
    P.p (vecZero R P.n) = vecZero R P.n := by
  have h := P.p_add (vecZero R P.n) (vecZero R P.n)
  have hz : vecAdd R (vecZero R P.n) (vecZero R P.n) = vecZero R P.n := by
    funext i; exact R.zero_add R.zero
  rw [hz] at h
  funext i
  have hi := congrFun h i
  dsimp [vecAdd, vecZero] at hi ⊢
  have hi' : R.add R.zero (P.p (vecZero R P.n) i) =
      R.add (P.p (vecZero R P.n) i) (P.p (vecZero R P.n) i) := by
    rw [R.zero_add]; exact hi
  exact (ring_add_cancel_right R hi').symm

private theorem fgProj_map_neg {R : RingData} (P : FGProj R) (x : Fin P.n → R.A) :
    P.p (vecNeg R x) = vecNeg R (P.p x) := by
  have hsum : vecAdd R (P.p (vecNeg R x)) (P.p x) = vecZero R P.n := by
    rw [← P.p_add]
    have hx : vecAdd R (vecNeg R x) x = vecZero R P.n := by
      funext i; exact R.add_left_neg (x i)
    rw [hx, fgProj_map_zero]
  funext i
  have hi := congrFun hsum i
  dsimp [vecAdd, vecZero, vecNeg] at hi ⊢
  have hi' : R.add (P.p (vecNeg R x) i) (P.p x i) = R.add (R.neg (P.p x i)) (P.p x i) := by
    rw [R.add_left_neg]; exact hi
  exact ring_add_cancel_right R hi'

private theorem vecLeft_concat {α : Type 0} {m n : Nat} (x : Fin m → α) (y : Fin n → α) :
    vecLeft (vecConcat x y) = x := by
  funext i
  dsimp [vecLeft, vecConcat]
  simp [i.isLt]

private theorem vecRight_concat {α : Type 0} {m n : Nat} (x : Fin m → α) (y : Fin n → α) :
    vecRight (vecConcat x y) = y := by
  funext j
  dsimp [vecRight, vecConcat]
  have hnot : ¬ (m + j.val < m) := by omega
  simp [hnot]

private theorem vecConcat_left_right {α : Type 0} {m n : Nat} (v : Fin (m + n) → α) :
    vecConcat (vecLeft v) (vecRight v) = v := by
  funext k
  dsimp [vecConcat, vecLeft, vecRight]
  split
  · rfl
  · rename_i hge
    have hidx : (⟨m + (k.val - m), by omega⟩ : Fin (m + n)) = k := Fin.ext (by dsimp; omega)
    rw [hidx]

private theorem vecConcat_add {R : RingData} {m n : Nat}
    (x₁ x₂ : Fin m → R.A) (y₁ y₂ : Fin n → R.A) :
    vecConcat (vecAdd R x₁ x₂) (vecAdd R y₁ y₂) =
      vecAdd R (vecConcat x₁ y₁) (vecConcat x₂ y₂) := by
  funext k
  dsimp [vecConcat, vecAdd]
  split <;> rfl

private theorem vecConcat_smul {R : RingData} {m n : Nat}
    (r : R.A) (x : Fin m → R.A) (y : Fin n → R.A) :
    vecConcat (vecSmul R r x) (vecSmul R r y) = vecSmul R r (vecConcat x y) := by
  funext k
  dsimp [vecConcat, vecSmul]
  split <;> rfl

private theorem vecLeft_add {R : RingData} {m n : Nat} (x y : Fin (m + n) → R.A) :
    vecLeft (vecAdd R x y) = vecAdd R (vecLeft x) (vecLeft y) := rfl

private theorem vecRight_add {R : RingData} {m n : Nat} (x y : Fin (m + n) → R.A) :
    vecRight (vecAdd R x y) = vecAdd R (vecRight x) (vecRight y) := rfl

private theorem vecLeft_smul {R : RingData} {m n : Nat} (r : R.A) (x : Fin (m + n) → R.A) :
    vecLeft (vecSmul R r x) = vecSmul R r (vecLeft x) := rfl

private theorem vecRight_smul {R : RingData} {m n : Nat} (r : R.A) (x : Fin (m + n) → R.A) :
    vecRight (vecSmul R r x) = vecSmul R r (vecRight x) := rfl

private def fgIsoRefl {R : RingData} (P : FGProj R) : FGProjIso R P P where
  toFun := P.p
  invFun := P.p
  to_add := P.p_add
  to_smul := P.p_smul
  inv_add := P.p_add
  inv_smul := P.p_smul
  to_im := fun x => P.p_idem (P.p x)
  inv_im := fun x => P.p_idem (P.p x)
  left_inv := fun x => by rw [P.p_idem, P.p_idem]
  right_inv := fun x => by rw [P.p_idem, P.p_idem]

private def fgIsoSymm {R : RingData} {P Q : FGProj R} (e : FGProjIso R P Q) :
    FGProjIso R Q P where
  toFun := e.invFun
  invFun := e.toFun
  to_add := e.inv_add
  to_smul := e.inv_smul
  inv_add := e.to_add
  inv_smul := e.to_smul
  to_im := e.inv_im
  inv_im := e.to_im
  left_inv := e.right_inv
  right_inv := e.left_inv

private def fgIsoTrans {R : RingData} {P Q T : FGProj R}
    (e₁ : FGProjIso R P Q) (e₂ : FGProjIso R Q T) : FGProjIso R P T where
  toFun := fun x => e₂.toFun (e₁.toFun x)
  invFun := fun z => e₁.invFun (e₂.invFun z)
  to_add := fun x y => by rw [e₁.to_add, e₂.to_add]
  to_smul := fun r x => by rw [e₁.to_smul, e₂.to_smul]
  inv_add := fun x y => by rw [e₂.inv_add, e₁.inv_add]
  inv_smul := fun r x => by rw [e₂.inv_smul, e₁.inv_smul]
  to_im := fun x => by rw [← e₁.to_im x, e₂.to_im (e₁.toFun (P.p x))]
  inv_im := fun z => by rw [← e₂.inv_im z, e₁.inv_im (e₂.invFun (T.p z))]
  left_inv := fun x => by
    rw [← e₁.to_im x, e₂.left_inv (e₁.toFun (P.p x)), e₁.to_im x, e₁.left_inv x]
  right_inv := fun z => by
    rw [← e₂.inv_im z, e₁.right_inv (e₂.invFun (T.p z)), e₂.inv_im z, e₂.right_inv z]

private def fgIsoCongr {R : RingData} {P₁ P₂ Q₁ Q₂ : FGProj R}
    (e₁ : FGProjIso R P₁ P₂) (e₂ : FGProjIso R Q₁ Q₂) :
    FGProjIso R (P₁.oplus Q₁) (P₂.oplus Q₂) where
  toFun := fun v => vecConcat (e₁.toFun (vecLeft v)) (e₂.toFun (vecRight v))
  invFun := fun w => vecConcat (e₁.invFun (vecLeft w)) (e₂.invFun (vecRight w))
  to_add := fun x y => by
    dsimp [FGProj.oplus]
    rw [← vecConcat_add]
    congr 1
    · exact e₁.to_add (vecLeft x) (vecLeft y)
    · exact e₂.to_add (vecRight x) (vecRight y)
  to_smul := fun r x => by
    dsimp [FGProj.oplus]
    rw [← vecConcat_smul]
    congr 1
    · exact e₁.to_smul r (vecLeft x)
    · exact e₂.to_smul r (vecRight x)
  inv_add := fun x y => by
    dsimp [FGProj.oplus]
    rw [← vecConcat_add]
    congr 1
    · exact e₁.inv_add (vecLeft x) (vecLeft y)
    · exact e₂.inv_add (vecRight x) (vecRight y)
  inv_smul := fun r x => by
    dsimp [FGProj.oplus]
    rw [← vecConcat_smul]
    congr 1
    · exact e₁.inv_smul r (vecLeft x)
    · exact e₂.inv_smul r (vecRight x)
  to_im := fun x => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat, e₁.to_im, e₂.to_im]
  inv_im := fun y => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat, e₁.inv_im, e₂.inv_im]
  left_inv := fun x => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat,
      e₁.left_inv, e₂.left_inv]
  right_inv := fun y => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat,
      e₁.right_inv, e₂.right_inv]

private def fgIsoComm {R : RingData} (P Q : FGProj R) :
    FGProjIso R (P.oplus Q) (Q.oplus P) where
  toFun := fun v => vecConcat (vecRight v) (vecLeft v)
  invFun := fun w => vecConcat (vecRight w) (vecLeft w)
  to_add := fun x y => by
    dsimp [FGProj.oplus]; rw [← vecConcat_add]; rfl
  to_smul := fun r x => by
    dsimp [FGProj.oplus]; rw [← vecConcat_smul]; rfl
  inv_add := fun x y => by
    dsimp [FGProj.oplus]; rw [← vecConcat_add]; rfl
  inv_smul := fun r x => by
    dsimp [FGProj.oplus]; rw [← vecConcat_smul]; rfl
  to_im := fun x => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat, P.p_idem, Q.p_idem]
  inv_im := fun y => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat, P.p_idem, Q.p_idem]
  left_inv := fun x => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat]
  right_inv := fun y => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat]

private def fgIsoAssoc {R : RingData} (P Q T : FGProj R) :
    FGProjIso R ((P.oplus Q).oplus T) (P.oplus (Q.oplus T)) where
  toFun := fun v => vecConcat (vecLeft (vecLeft v)) (vecConcat (vecRight (vecLeft v)) (vecRight v))
  invFun := fun w => vecConcat (vecConcat (vecLeft w) (vecLeft (vecRight w))) (vecRight (vecRight w))
  to_add := fun x y => by dsimp [FGProj.oplus]; rw [← vecConcat_add, ← vecConcat_add]; rfl
  to_smul := fun r x => by dsimp [FGProj.oplus]; rw [← vecConcat_smul, ← vecConcat_smul]; rfl
  inv_add := fun x y => by dsimp [FGProj.oplus]; rw [← vecConcat_add, ← vecConcat_add]; rfl
  inv_smul := fun r x => by dsimp [FGProj.oplus]; rw [← vecConcat_smul, ← vecConcat_smul]; rfl
  to_im := fun x => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat,
      vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat,
      P.p_idem, Q.p_idem, T.p_idem]
  inv_im := fun y => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat,
      vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat,
      P.p_idem, Q.p_idem, T.p_idem]
  left_inv := fun x => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat,
      vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat]
  right_inv := fun y => by
    dsimp [FGProj.oplus]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat,
      vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat]

private def fgIsoZeroLeft {R : RingData} (P : FGProj R) :
    FGProjIso R ((fgFree R 0).oplus P) P where
  toFun := vecRight
  invFun := fun y => vecConcat (vecZero R 0) y
  to_add := fun _ _ => rfl
  to_smul := fun _ _ => rfl
  inv_add := fun x y => by
    dsimp [FGProj.oplus, fgFree]
    rw [← vecConcat_add]
    congr 1
    funext i; exact Fin.elim0 i
  inv_smul := fun r x => by
    dsimp [FGProj.oplus, fgFree]
    rw [← vecConcat_smul]
    congr 1
    funext i; exact Fin.elim0 i
  to_im := fun x => by
    dsimp [FGProj.oplus]
    rw [vecRight_concat, P.p_idem]
  inv_im := fun y => by
    dsimp [FGProj.oplus, fgFree]
    rw [vecLeft_concat, vecRight_concat, P.p_idem]
  left_inv := fun x => by
    dsimp [FGProj.oplus, fgFree]
    rw [vecRight_concat]
    congr 1
    funext i; exact Fin.elim0 i
  right_inv := fun y => by
    dsimp [FGProj.oplus, fgFree]
    rw [vecRight_concat]

private def fgIsoZeroRight {R : RingData} (P : FGProj R) :
    FGProjIso R (P.oplus (fgFree R 0)) P :=
  fgIsoTrans (fgIsoComm P (fgFree R 0)) (fgIsoZeroLeft P)

private def fgIsoFreeAdd (R : RingData) (m n : Nat) :
    FGProjIso R ((fgFree R m).oplus (fgFree R n)) (fgFree R (m + n)) where
  toFun := fun v => v
  invFun := fun v => v
  to_add := fun _ _ => rfl
  to_smul := fun _ _ => rfl
  inv_add := fun _ _ => rfl
  inv_smul := fun _ _ => rfl
  to_im := fun _ => rfl
  inv_im := fun v => by
    dsimp [FGProj.oplus, fgFree]
    exact vecConcat_left_right v
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem proj_comp_compl {R : RingData} (P : FGProj R) (x : Fin P.n → R.A) :
    P.p (P.compl.p x) = vecZero R P.n := by
  dsimp [FGProj.compl]
  rw [P.p_add, fgProj_map_neg, P.p_idem]
  funext i
  exact ring_add_right_neg R (P.p x i)

private theorem compl_comp_proj {R : RingData} (P : FGProj R) (x : Fin P.n → R.A) :
    P.compl.p (P.p x) = vecZero R P.n := by
  dsimp [FGProj.compl]
  rw [P.p_idem]
  funext i
  exact ring_add_right_neg R (P.p x i)

private def fgIsoCompl (R : RingData) (P : FGProj R) :
    FGProjIso R (P.oplus P.compl) (fgFree R P.n) :=
  let q : (Fin P.n → R.A) → (Fin P.n → R.A) := fun x => vecAdd R x (vecNeg R (P.p x))
  have q_add : ∀ x y : Fin P.n → R.A, q (vecAdd R x y) = vecAdd R (q x) (q y) := P.compl.p_add
  have q_smul : ∀ (r : R.A) (x : Fin P.n → R.A), q (vecSmul R r x) = vecSmul R r (q x) := P.compl.p_smul
  have q_idem : ∀ x : Fin P.n → R.A, q (q x) = q x := P.compl.p_idem
  have pq : ∀ x : Fin P.n → R.A, P.p (q x) = vecZero R P.n := proj_comp_compl P
  have qp : ∀ x : Fin P.n → R.A, q (P.p x) = vecZero R P.n := compl_comp_proj P
  { toFun := fun v => vecAdd R (P.p (vecLeft (m := P.n) (n := P.n) v)) (q (vecRight (m := P.n) (n := P.n) v))
    invFun := fun x => vecConcat (m := P.n) (n := P.n) (P.p x) (q x)
    to_add := fun x y => by
      have hx : ∀ (u w : Fin (P.n + P.n) → R.A),
          vecAdd R (P.p (vecLeft (m := P.n) (n := P.n) (vecAdd R u w)))
            (q (vecRight (m := P.n) (n := P.n) (vecAdd R u w))) =
          vecAdd R (vecAdd R (P.p (vecLeft (m := P.n) (n := P.n) u)) (q (vecRight (m := P.n) (n := P.n) u)))
            (vecAdd R (P.p (vecLeft (m := P.n) (n := P.n) w)) (q (vecRight (m := P.n) (n := P.n) w))) := by
        intro u w
        rw [vecLeft_add, vecRight_add, P.p_add, q_add]
        funext i
        dsimp [vecAdd]
        rw [R.add_assoc, ← R.add_assoc (P.p (vecLeft (m := P.n) (n := P.n) w) i) (q (vecRight (m := P.n) (n := P.n) u) i),
          R.add_comm (P.p (vecLeft (m := P.n) (n := P.n) w) i) (q (vecRight (m := P.n) (n := P.n) u) i), R.add_assoc,
          ← R.add_assoc (P.p (vecLeft (m := P.n) (n := P.n) u) i)]
      exact hx x y
    to_smul := fun r x => by
      have hx : ∀ (u : Fin (P.n + P.n) → R.A),
          vecAdd R (P.p (vecLeft (m := P.n) (n := P.n) (vecSmul R r u)))
            (q (vecRight (m := P.n) (n := P.n) (vecSmul R r u))) =
          vecSmul R r (vecAdd R (P.p (vecLeft (m := P.n) (n := P.n) u)) (q (vecRight (m := P.n) (n := P.n) u))) := by
        intro u
        rw [vecLeft_smul, vecRight_smul, P.p_smul, q_smul]
        funext i
        dsimp [vecAdd, vecSmul]
        exact (R.left_distrib r _ _).symm
      exact hx x
    inv_add := fun x y => by
      have hx : ∀ (u w : Fin P.n → R.A),
          vecConcat (m := P.n) (n := P.n) (P.p (vecAdd R u w)) (q (vecAdd R u w)) =
          vecAdd R (vecConcat (m := P.n) (n := P.n) (P.p u) (q u))
            (vecConcat (m := P.n) (n := P.n) (P.p w) (q w)) := by
        intro u w
        rw [P.p_add, q_add, vecConcat_add]
      exact hx x y
    inv_smul := fun r x => by
      have hx : ∀ (u : Fin P.n → R.A),
          vecConcat (m := P.n) (n := P.n) (P.p (vecSmul R r u)) (q (vecSmul R r u)) =
          vecSmul R r (vecConcat (m := P.n) (n := P.n) (P.p u) (q u)) := by
        intro u
        rw [P.p_smul, q_smul, vecConcat_smul]
      exact hx x
    to_im := fun _ => rfl
    inv_im := fun x => by
      have hx : ∀ (u : Fin P.n → R.A),
          vecConcat (m := P.n) (n := P.n) (P.p (vecLeft (m := P.n) (n := P.n) (vecConcat (m := P.n) (n := P.n) (P.p u) (q u))))
            (q (vecRight (m := P.n) (n := P.n) (vecConcat (m := P.n) (n := P.n) (P.p u) (q u)))) =
          vecConcat (m := P.n) (n := P.n) (P.p u) (q u) := by
        intro u
        rw [vecLeft_concat, vecRight_concat, P.p_idem, q_idem]
      exact hx x
    left_inv := fun v => by
      have hx : ∀ (u : Fin (P.n + P.n) → R.A),
          vecConcat (m := P.n) (n := P.n)
            (P.p (vecAdd R (P.p (vecLeft (m := P.n) (n := P.n) (vecConcat (m := P.n) (n := P.n) (P.p (vecLeft (m := P.n) (n := P.n) u)) (q (vecRight (m := P.n) (n := P.n) u)))))
              (q (vecRight (m := P.n) (n := P.n) (vecConcat (m := P.n) (n := P.n) (P.p (vecLeft (m := P.n) (n := P.n) u)) (q (vecRight (m := P.n) (n := P.n) u)))))))
            (q (vecAdd R (P.p (vecLeft (m := P.n) (n := P.n) (vecConcat (m := P.n) (n := P.n) (P.p (vecLeft (m := P.n) (n := P.n) u)) (q (vecRight (m := P.n) (n := P.n) u)))))
              (q (vecRight (m := P.n) (n := P.n) (vecConcat (m := P.n) (n := P.n) (P.p (vecLeft (m := P.n) (n := P.n) u)) (q (vecRight (m := P.n) (n := P.n) u))))))) =
          vecConcat (m := P.n) (n := P.n) (P.p (vecLeft (m := P.n) (n := P.n) u)) (q (vecRight (m := P.n) (n := P.n) u)) := by
        intro u
        rw [vecLeft_concat, vecRight_concat, P.p_idem, q_idem,
          P.p_add, q_add, P.p_idem, pq, qp, q_idem]
        congr 1
        · funext i; exact ring_add_zero R (P.p (vecLeft (m := P.n) (n := P.n) u) i)
        · funext i; exact R.zero_add (q (vecRight (m := P.n) (n := P.n) u) i)
      exact hx v
    right_inv := fun x => by
      have hx : ∀ (u : Fin P.n → R.A),
          vecAdd R (P.p (vecLeft (m := P.n) (n := P.n) (vecConcat (m := P.n) (n := P.n) (P.p u) (q u))))
            (q (vecRight (m := P.n) (n := P.n) (vecConcat (m := P.n) (n := P.n) (P.p u) (q u)))) = u := by
        intro u
        rw [vecLeft_concat, vecRight_concat, P.p_idem, q_idem]
        funext i
        dsimp [q, vecAdd, vecNeg]
        rw [R.add_comm (u i) (R.neg (P.p u i)), ← R.add_assoc, ring_add_right_neg, R.zero_add]
      exact hx x }

/-! ## Section 3: Part 2 (Wall Obstruction), Part 3 (Mather & Swindle), Part 4 (Stably-Free) -/

private theorem k0TildeRel_refl {R : RingData} (P : FGProj R) : K0TildeRel R P P :=
  ⟨0, 0, ⟨fgIsoRefl _⟩⟩

private theorem k0TildeRel_symm {R : RingData} {P Q : FGProj R} (h : K0TildeRel R P Q) :
    K0TildeRel R Q P := by
  rcases h with ⟨m, n, ⟨e⟩⟩
  exact ⟨n, m, ⟨fgIsoSymm e⟩⟩

private theorem k0TildeRel_trans {R : RingData} {P Q T : FGProj R}
    (h1 : K0TildeRel R P Q) (h2 : K0TildeRel R Q T) : K0TildeRel R P T := by
  rcases h1 with ⟨m₁, n₁, ⟨e₁⟩⟩
  rcases h2 with ⟨m₂, n₂, ⟨e₂⟩⟩
  refine ⟨m₁ + m₂, n₂ + n₁, ⟨?_⟩⟩
  have a1 : FGProjIso R (P.oplus (fgFree R (m₁ + m₂))) ((P.oplus (fgFree R m₁)).oplus (fgFree R m₂)) :=
    fgIsoTrans
      (fgIsoCongr (fgIsoRefl P) (fgIsoSymm (fgIsoFreeAdd R m₁ m₂)))
      (fgIsoSymm (fgIsoAssoc P (fgFree R m₁) (fgFree R m₂)))
  have a2 : FGProjIso R ((P.oplus (fgFree R m₁)).oplus (fgFree R m₂))
      ((Q.oplus (fgFree R n₁)).oplus (fgFree R m₂)) :=
    fgIsoCongr e₁ (fgIsoRefl _)
  have a3 : FGProjIso R ((Q.oplus (fgFree R n₁)).oplus (fgFree R m₂))
      ((Q.oplus (fgFree R m₂)).oplus (fgFree R n₁)) :=
    fgIsoTrans (fgIsoAssoc Q (fgFree R n₁) (fgFree R m₂))
      (fgIsoTrans (fgIsoCongr (fgIsoRefl Q) (fgIsoComm (fgFree R n₁) (fgFree R m₂)))
        (fgIsoSymm (fgIsoAssoc Q (fgFree R m₂) (fgFree R n₁))))
  have a4 : FGProjIso R ((Q.oplus (fgFree R m₂)).oplus (fgFree R n₁))
      ((T.oplus (fgFree R n₂)).oplus (fgFree R n₁)) :=
    fgIsoCongr e₂ (fgIsoRefl _)
  have a5 : FGProjIso R ((T.oplus (fgFree R n₂)).oplus (fgFree R n₁))
      (T.oplus (fgFree R (n₂ + n₁))) :=
    fgIsoTrans (fgIsoAssoc T (fgFree R n₂) (fgFree R n₁))
      (fgIsoCongr (fgIsoRefl T) (fgIsoFreeAdd R n₂ n₁))
  exact fgIsoTrans a1 (fgIsoTrans a2 (fgIsoTrans a3 (fgIsoTrans a4 a5)))

private theorem k0Tilde_quot_exact {R : RingData} {P Q : FGProj R}
    (h : Quot.mk (K0TildeRel R) P = Quot.mk (K0TildeRel R) Q) : K0TildeRel R P Q := by
  let Pred : K0Tilde R → Prop :=
    Quot.lift (fun X => K0TildeRel R P X) (fun X Y hXY =>
      propext ⟨fun hPX => k0TildeRel_trans hPX hXY,
        fun hPY => k0TildeRel_trans hPY (k0TildeRel_symm hXY)⟩)
  have hP : Pred (Quot.mk (K0TildeRel R) Q) := h ▸ k0TildeRel_refl P
  exact hP

private theorem free_terms_altPair_free {R : RingData} :
    ∀ ts : List (FGProj R), (∀ P, P ∈ ts → P = fgFree R P.n) →
      ∃ a b : Nat,
        Nonempty (FGProjIso R (altPair ts).1 (fgFree R a)) ∧
        Nonempty (FGProjIso R (altPair ts).2 (fgFree R b))
  | [], _ => ⟨0, 0, ⟨fgIsoRefl _⟩, ⟨fgIsoRefl _⟩⟩
  | P :: Ps, hfree => by
    have hP : P = fgFree R P.n := hfree P (List.Mem.head Ps)
    have hPs : ∀ Q, Q ∈ Ps → Q = fgFree R Q.n :=
      fun Q hQ => hfree Q (List.Mem.tail P hQ)
    rcases free_terms_altPair_free Ps hPs with ⟨a, b, ⟨ea⟩, ⟨eb⟩⟩
    dsimp [altPair]
    refine ⟨P.n + b, a, ⟨?_⟩, ⟨ea⟩⟩
    have eP : FGProjIso R P (fgFree R P.n) := hP ▸ fgIsoRefl P
    exact fgIsoTrans (fgIsoCongr eP eb) (fgIsoFreeAdd R P.n b)

private theorem altPair_oplusTerms_iso {R : RingData} :
    ∀ (ts₁ ts₂ : List (FGProj R)),
      Nonempty (FGProjIso R (altPair (oplusTerms ts₁ ts₂)).1
        ((altPair ts₁).1.oplus (altPair ts₂).1)) ∧
      Nonempty (FGProjIso R (altPair (oplusTerms ts₁ ts₂)).2
        ((altPair ts₁).2.oplus (altPair ts₂).2))
  | [], ts₂ => by
    dsimp [oplusTerms, altPair]
    exact ⟨⟨fgIsoSymm (fgIsoZeroLeft _)⟩, ⟨fgIsoSymm (fgIsoZeroLeft _)⟩⟩
  | x :: xs, [] => by
    dsimp [oplusTerms, altPair]
    exact ⟨⟨fgIsoSymm (fgIsoZeroRight _)⟩, ⟨fgIsoSymm (fgIsoZeroRight _)⟩⟩
  | x :: xs, y :: ys => by
    dsimp [oplusTerms, altPair]
    rcases altPair_oplusTerms_iso xs ys with ⟨⟨e1⟩, ⟨e2⟩⟩
    refine ⟨⟨?_⟩, ⟨e1⟩⟩
    have s1 : FGProjIso R ((x.oplus y).oplus (altPair (oplusTerms xs ys)).2)
        ((x.oplus y).oplus ((altPair xs).2.oplus (altPair ys).2)) :=
      fgIsoCongr (fgIsoRefl _) e2
    have s2 : FGProjIso R ((x.oplus y).oplus ((altPair xs).2.oplus (altPair ys).2))
        ((x.oplus (altPair xs).2).oplus (y.oplus (altPair ys).2)) :=
      fgIsoTrans (fgIsoAssoc x y ((altPair xs).2.oplus (altPair ys).2))
        (fgIsoTrans
          (fgIsoCongr (fgIsoRefl x)
            (fgIsoTrans (fgIsoSymm (fgIsoAssoc y (altPair xs).2 (altPair ys).2))
              (fgIsoTrans (fgIsoCongr (fgIsoComm y (altPair xs).2) (fgIsoRefl _))
                (fgIsoAssoc (altPair xs).2 y (altPair ys).2))))
          (fgIsoSymm (fgIsoAssoc x (altPair xs).2 (y.oplus (altPair ys).2))))
    exact fgIsoTrans s1 s2

private theorem part2_wall_obstruction :
    (∀ (R : RingData) (C : ProjComplex R),
      IsFreeComplex C → wallObstructionTilde C.terms = k0TildeZero R) ∧
    (∀ (R : RingData) (ts₁ ts₂ : List (FGProj R)),
      wallObstruction (oplusTerms ts₁ ts₂) =
        Quot.mk (K0Rel R)
          ((altPair ts₁).1.oplus (altPair ts₂).1, (altPair ts₁).2.oplus (altPair ts₂).2)) ∧
    (∀ (R : RingData) (ts : List (FGProj R)),
      Quot.mk (K0Rel R)
        ((altPair ts).1.oplus (altPair (shiftTerms ts)).1,
         (altPair ts).2.oplus (altPair (shiftTerms ts)).2) = k0Zero R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R C hfree
    rcases free_terms_altPair_free C.terms hfree with ⟨a, b, ⟨ea⟩, ⟨eb⟩⟩
    dsimp [wallObstructionTilde, k0TildeClass, k0TildeZero]
    apply Quot.sound
    refine ⟨b, a + (altPair C.terms).2.n, ⟨?_⟩⟩
    have s1 : FGProjIso R (((altPair C.terms).1.oplus (altPair C.terms).2.compl).oplus (fgFree R b))
        ((altPair C.terms).1.oplus ((altPair C.terms).2.compl.oplus (altPair C.terms).2)) :=
      fgIsoTrans (fgIsoAssoc _ _ _) (fgIsoCongr (fgIsoRefl _) (fgIsoCongr (fgIsoRefl _) (fgIsoSymm eb)))
    have s2 : FGProjIso R ((altPair C.terms).1.oplus ((altPair C.terms).2.compl.oplus (altPair C.terms).2))
        ((fgFree R a).oplus (fgFree R (altPair C.terms).2.n)) :=
      fgIsoCongr ea (fgIsoTrans (fgIsoComm _ _) (fgIsoCompl R (altPair C.terms).2))
    have s3 : FGProjIso R ((fgFree R a).oplus (fgFree R (altPair C.terms).2.n))
        ((fgFree R 0).oplus (fgFree R (a + (altPair C.terms).2.n))) :=
      fgIsoTrans (fgIsoFreeAdd R a (altPair C.terms).2.n) (fgIsoSymm (fgIsoZeroLeft _))
    exact fgIsoTrans s1 (fgIsoTrans s2 s3)
  · intro R ts₁ ts₂
    dsimp [wallObstruction]
    apply Quot.sound
    rcases altPair_oplusTerms_iso ts₁ ts₂ with ⟨⟨e1⟩, ⟨e2⟩⟩
    refine ⟨0, ⟨fgIsoCongr (fgIsoCongr e1 (fgIsoSymm e2)) (fgIsoRefl _)⟩⟩
  · intro R ts
    dsimp [k0Zero, shiftTerms, altPair]
    apply Quot.sound
    refine ⟨0, ⟨fgIsoCongr ?_ (fgIsoRefl _)⟩⟩
    have eL : FGProjIso R (((altPair ts).1.oplus ((fgFree R 0).oplus (altPair ts).2)).oplus (fgFree R 0))
        ((altPair ts).1.oplus (altPair ts).2) :=
      fgIsoTrans (fgIsoZeroRight _) (fgIsoCongr (fgIsoRefl _) (fgIsoZeroLeft _))
    have eR : FGProjIso R ((fgFree R 0).oplus ((altPair ts).2.oplus (altPair ts).1))
        ((altPair ts).1.oplus (altPair ts).2) :=
      fgIsoTrans (fgIsoZeroLeft _) (fgIsoComm _ _)
    exact fgIsoTrans eL (fgIsoSymm eR)

private theorem part3_mather_and_swindle :
    (∀ (R : RingData) (C : ProjComplex R),
      wallObstruction (tensorS1Terms C.terms) = k0Zero R ∧
      wallObstructionTilde (tensorS1Terms C.terms) = k0TildeZero R) ∧
    (∀ (R : RingData) (P : FGProj R),
      Nonempty (FGProjIso R (P.oplus P.compl) (fgFree R P.n)) ∧
      (∀ x, P.p (P.compl.p x) = vecZero R P.n) ∧
      (∀ x, P.compl.p (P.p x) = vecZero R P.n) ∧
      (∀ x, P.p x = vecZero R P.n ↔ ∃ y, P.compl.p y = x) ∧
      (∀ x, P.compl.p x = vecZero R P.n ↔ ∃ y, P.p y = x)) := by
  refine ⟨?_, ?_⟩
  · intro R C
    constructor
    · dsimp [tensorS1Terms]
      rw [part2_wall_obstruction.2.1 R C.terms (shiftTerms C.terms)]
      exact part2_wall_obstruction.2.2 R C.terms
    · dsimp [wallObstructionTilde, tensorS1Terms, k0TildeClass, k0TildeZero]
      apply Quot.sound
      rcases altPair_oplusTerms_iso C.terms (shiftTerms C.terms) with ⟨⟨e1⟩, ⟨e2⟩⟩
      dsimp [shiftTerms, altPair] at e1 e2
      let ev := (altPair (oplusTerms C.terms (fgFree R 0 :: C.terms))).1
      let od := (altPair (oplusTerms C.terms (fgFree R 0 :: C.terms))).2
      have eEvOd : FGProjIso R ev od :=
        fgIsoTrans e1
          (fgIsoTrans (fgIsoCongr (fgIsoRefl _) (fgIsoZeroLeft _))
            (fgIsoTrans (fgIsoComm _ _) (fgIsoSymm e2)))
      refine ⟨0, od.n, ⟨?_⟩⟩
      exact fgIsoTrans (fgIsoZeroRight _)
        (fgIsoTrans (fgIsoCongr eEvOd (fgIsoRefl _))
          (fgIsoTrans (fgIsoCompl R od) (fgIsoSymm (fgIsoZeroLeft _))))
  · intro R P
    refine ⟨⟨fgIsoCompl R P⟩, proj_comp_compl P, compl_comp_proj P, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        refine ⟨x, ?_⟩
        funext i
        dsimp [FGProj.compl, vecAdd, vecNeg]
        have hi := congrFun hx i
        dsimp [vecZero] at hi
        rw [hi, ring_neg_zero, ring_add_zero]
      · rintro ⟨y, rfl⟩
        exact proj_comp_compl P y
    · intro x
      constructor
      · intro hx
        refine ⟨x, ?_⟩
        funext i
        have hi := congrFun hx i
        dsimp [FGProj.compl, vecAdd, vecNeg, vecZero] at hi
        have hi' : R.add (x i) (R.neg (P.p x i)) = R.add (P.p x i) (R.neg (P.p x i)) := by
          rw [ring_add_right_neg]; exact hi
        exact (ring_add_cancel_right R hi').symm
      · rintro ⟨y, rfl⟩
        exact compl_comp_proj P y

private theorem part4_wall_stably_free_criterion :
    ∀ (R : RingData) (P : FGProj R),
      k0TildeClass R P = k0TildeZero R ↔
        ∃ m n : Nat, Nonempty (FGProjIso R (P.oplus (fgFree R m)) (fgFree R n)) := by
  intro R P
  constructor
  · intro h
    rcases k0Tilde_quot_exact h with ⟨m, n, ⟨e⟩⟩
    exact ⟨m, n, ⟨fgIsoTrans e (fgIsoZeroLeft (fgFree R n))⟩⟩
  · rintro ⟨m, n, ⟨e⟩⟩
    dsimp [k0TildeClass, k0TildeZero]
    apply Quot.sound
    exact ⟨m, n, ⟨fgIsoTrans e (fgIsoSymm (fgIsoZeroLeft (fgFree R n)))⟩⟩

/-! ## Section 4: Concrete Separation (`K̃₀(𝔽₂) = 0` vs. `K̃₀(ℤ/6ℤ) ≠ 0`) -/

/-! ### Part 5a: Every `FGProj ringZ2` in every dimension `n : Nat` is free (`K̃₀(𝔽₂) = 0`) -/

private theorem z2_add_self (a : ringZ2.A) : ringZ2.add a a = ringZ2.zero := by
  dsimp [ringZ2] at a ⊢
  revert a
  decide

private theorem z2_eq_zero_or_one (a : ringZ2.A) : a = ringZ2.zero ∨ a = ringZ2.one := by
  dsimp [ringZ2] at a ⊢
  revert a
  decide

private def stdBasisZ2 (n : Nat) (i : Fin n) : Fin n → ringZ2.A :=
  fun k => if k = i then ringZ2.one else ringZ2.zero

private def z2LinearComb : ∀ (n : Nat), (Fin n → ringZ2.A) → ((Fin n → ringZ2.A) → (Fin n → ringZ2.A)) →
    Nat → (Fin n → ringZ2.A)
  | _, _, _, 0 => vecZero ringZ2 _
  | n, x, f, k + 1 =>
    if h : k < n then
      vecAdd ringZ2 (z2LinearComb n x f k) (vecSmul ringZ2 (x ⟨k, h⟩) (f (stdBasisZ2 n ⟨k, h⟩)))
    else z2LinearComb n x f k

private theorem z2LinearComb_id_coord (n : Nat) (x : Fin n → ringZ2.A) :
    ∀ (k : Nat) (j : Fin n),
      z2LinearComb n x id k j = if j.val < k then x j else ringZ2.zero
  | 0, _ => by
    simp [z2LinearComb, vecZero]
  | k + 1, j => by
    dsimp [z2LinearComb]
    by_cases hk : k < n
    · simp only [hk, dite_true]
      dsimp [vecAdd, vecSmul, id, stdBasisZ2]
      rw [z2LinearComb_id_coord n x k j]
      by_cases hjk : j.val < k
      · have hne : j ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hlt : j.val < k + 1 := by omega
        simp [hjk, hne, hlt, ring_mul_zero, ring_add_zero]
      · by_cases heq : j.val = k
        · have hj : j = ⟨k, hk⟩ := Fin.ext heq
          simp [hj, ringZ2.zero_add, ringZ2.mul_one]
        · have hne : j ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hnlt : ¬ (j.val < k + 1) := by omega
          simp [hjk, hne, hnlt, ring_mul_zero, ringZ2.zero_add]
    · simp only [hk, dite_false]
      rw [z2LinearComb_id_coord n x k j]
      have h1 : j.val < k := by omega
      have h2 : j.val < k + 1 := by omega
      simp [h1, h2]

private theorem z2LinearComb_map (P : FGProj ringZ2) (x : Fin P.n → ringZ2.A) :
    ∀ k : Nat, P.p (z2LinearComb P.n x id k) = z2LinearComb P.n x P.p k
  | 0 => fgProj_map_zero P
  | k + 1 => by
    dsimp [z2LinearComb]
    by_cases hk : k < P.n
    · simp only [hk, dite_true]
      rw [P.p_add, P.p_smul, z2LinearComb_map P x k]
    · simp only [hk, dite_false]
      exact z2LinearComb_map P x k

private theorem z2Proj_zero_of_basis_zero (P : FGProj ringZ2)
    (hbasis : ∀ i : Fin P.n, P.p (stdBasisZ2 P.n i) = vecZero ringZ2 P.n)
    (x : Fin P.n → ringZ2.A) : P.p x = vecZero ringZ2 P.n := by
  have hx : z2LinearComb P.n x id P.n = x := by
    funext j
    rw [z2LinearComb_id_coord]
    simp [j.isLt]
  rw [← hx, z2LinearComb_map]
  suffices ∀ k : Nat, z2LinearComb P.n x P.p k = vecZero ringZ2 P.n from this P.n
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [z2LinearComb]
    by_cases hk : k < P.n
    · simp only [hk, dite_true]
      rw [ih, hbasis ⟨k, hk⟩]
      funext i
      dsimp [vecAdd, vecSmul, vecZero]
      rw [ring_mul_zero, ringZ2.zero_add]
    · simp only [hk, dite_false]
      exact ih

private def findOneCoord : ∀ (n : Nat), (Fin n → ringZ2.A) → Option (Fin n)
  | 0, _ => none
  | n + 1, v =>
    if (v 0).val = 1 then some 0
    else (findOneCoord n (fun i => v i.succ)).map Fin.succ

private theorem findOneCoord_some :
    ∀ (n : Nat) (v : Fin n → ringZ2.A) (j : Fin n),
      findOneCoord n v = some j → v j = ringZ2.one
  | 0, _, j, _ => Fin.elim0 j
  | n + 1, v, j, h => by
    dsimp [findOneCoord] at h
    by_cases h0 : (v 0).val = 1
    · simp only [h0, ↓reduceIte] at h
      cases h
      exact Fin.ext h0
    · simp only [h0, ↓reduceIte] at h
      cases hf : findOneCoord n (fun i => v i.succ) with
      | none => rw [hf] at h; cases h
      | some j' =>
        rw [hf] at h
        dsimp [Option.map] at h
        cases h
        exact findOneCoord_some n (fun i => v i.succ) j' hf

private theorem findOneCoord_none :
    ∀ (n : Nat) (v : Fin n → ringZ2.A),
      findOneCoord n v = none → v = vecZero ringZ2 n
  | 0, _, _ => by funext i; exact Fin.elim0 i
  | n + 1, v, h => by
    dsimp [findOneCoord] at h
    by_cases h0 : (v 0).val = 1
    · simp only [h0, ↓reduceIte] at h
      cases h
    · simp only [h0, ↓reduceIte] at h
      cases hf : findOneCoord n (fun i => v i.succ) with
      | some j' => rw [hf] at h; cases h
      | none =>
        have htail := findOneCoord_none n (fun i => v i.succ) hf
        funext i
        cases i using Fin.cases with
        | zero =>
          cases z2_eq_zero_or_one (v 0) with
          | inl hz => exact hz
          | inr ho => exact False.elim (h0 (congrArg Fin.val ho))
        | succ k =>
          exact congrFun htail k

private def findNonzeroBasis :
    ∀ (_ : Nat) (n : Nat), ((Fin n → ringZ2.A) → (Fin n → ringZ2.A)) →
      Option (Fin n × Fin n)
  | 0, _, _ => none
  | m + 1, n, f =>
    if h : m < n then
      match findOneCoord n (f (stdBasisZ2 n ⟨m, h⟩)) with
      | some j => some (⟨m, h⟩, j)
      | none => findNonzeroBasis m n f
    else findNonzeroBasis m n f

private theorem findNonzeroBasis_some (n : Nat) (f : (Fin n → ringZ2.A) → (Fin n → ringZ2.A)) :
    ∀ (m : Nat) (i j : Fin n),
      findNonzeroBasis m n f = some (i, j) → f (stdBasisZ2 n i) j = ringZ2.one
  | 0, _, _, h => by cases h
  | m + 1, i, j, h => by
    dsimp [findNonzeroBasis] at h
    by_cases hm : m < n
    · simp only [hm, dite_true] at h
      cases hc : findOneCoord n (f (stdBasisZ2 n ⟨m, hm⟩)) with
      | some j' =>
        rw [hc] at h
        cases h
        exact findOneCoord_some n (f (stdBasisZ2 n ⟨m, hm⟩)) j hc
      | none =>
        rw [hc] at h
        exact findNonzeroBasis_some n f m i j h
    · simp only [hm, dite_false] at h
      exact findNonzeroBasis_some n f m i j h

private theorem findNonzeroBasis_none (n : Nat) (f : (Fin n → ringZ2.A) → (Fin n → ringZ2.A)) :
    ∀ (m : Nat), findNonzeroBasis m n f = none →
      ∀ i : Fin n, i.val < m → f (stdBasisZ2 n i) = vecZero ringZ2 n
  | 0, _, i, hi => by omega
  | m + 1, h, i, hi => by
    dsimp [findNonzeroBasis] at h
    by_cases hm : m < n
    · simp only [hm, dite_true] at h
      cases hc : findOneCoord n (f (stdBasisZ2 n ⟨m, hm⟩)) with
      | some j' => rw [hc] at h; cases h
      | none =>
        rw [hc] at h
        by_cases heq : i.val = m
        · have hi' : i = ⟨m, hm⟩ := Fin.ext heq
          rw [hi']
          exact findOneCoord_none n (f (stdBasisZ2 n ⟨m, hm⟩)) hc
        · exact findNonzeroBasis_none n f m h i (by omega)
    · simp only [hm, dite_false] at h
      exact findNonzeroBasis_none n f m h i (by omega)

private def succAboveFin {n : Nat} (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if _ : k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

private def dropCoord {n : Nat} (j : Fin (n + 1)) (w : Fin (n + 1) → ringZ2.A) : Fin n → ringZ2.A :=
  fun k => w (succAboveFin j k)

private def insertZero {n : Nat} (j : Fin (n + 1)) (u : Fin n → ringZ2.A) : Fin (n + 1) → ringZ2.A :=
  fun k =>
    if _ : k.val < j.val then u ⟨k.val, by omega⟩
    else if _ : j.val < k.val then u ⟨k.val - 1, by omega⟩
    else ringZ2.zero

private theorem insertZero_dropCoord {n : Nat} (j : Fin (n + 1))
    (w : Fin (n + 1) → ringZ2.A) (hwj : w j = ringZ2.zero) :
    insertZero j (dropCoord j w) = w := by
  funext k
  dsimp [insertZero, dropCoord, succAboveFin]
  by_cases hlt : k.val < j.val
  · simp [hlt]
  · by_cases hgt : j.val < k.val
    · have hnot : ¬ (k.val - 1 < j.val) := by omega
      simp only [hlt, hgt, hnot, ↓reduceDIte]
      have hk : (⟨k.val - 1 + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
      simp [hk]
    · simp only [hlt, hgt, dite_false]
      have hkj : k = j := Fin.ext (by omega)
      rw [hkj, hwj]

private theorem dropCoord_add {n : Nat} (j : Fin (n + 1)) (x y : Fin (n + 1) → ringZ2.A) :
    dropCoord j (vecAdd ringZ2 x y) = vecAdd ringZ2 (dropCoord j x) (dropCoord j y) := rfl

private theorem dropCoord_smul {n : Nat} (j : Fin (n + 1)) (r : ringZ2.A) (x : Fin (n + 1) → ringZ2.A) :
    dropCoord j (vecSmul ringZ2 r x) = vecSmul ringZ2 r (dropCoord j x) := rfl

private theorem insertZero_add {n : Nat} (j : Fin (n + 1)) (x y : Fin n → ringZ2.A) :
    insertZero j (vecAdd ringZ2 x y) = vecAdd ringZ2 (insertZero j x) (insertZero j y) := by
  funext k
  dsimp [insertZero, vecAdd]
  by_cases h1 : k.val < j.val
  · simp [h1]
  · by_cases h2 : j.val < k.val
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceDIte]
      exact (ringZ2.zero_add ringZ2.zero).symm

private theorem insertZero_smul {n : Nat} (j : Fin (n + 1)) (r : ringZ2.A) (x : Fin n → ringZ2.A) :
    insertZero j (vecSmul ringZ2 r x) = vecSmul ringZ2 r (insertZero j x) := by
  funext k
  dsimp [insertZero, vecSmul]
  by_cases h1 : k.val < j.val
  · simp [h1]
  · by_cases h2 : j.val < k.val
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceDIte]
      exact (ring_mul_zero ringZ2 r).symm

private theorem fgProj_z2_free_aux :
    ∀ (n : Nat) (P : FGProj ringZ2), P.n = n →
      ∃ r : Nat, Nonempty (FGProjIso ringZ2 P (fgFree ringZ2 r))
  | 0, P, hn => by
    refine ⟨0, ⟨{ toFun := fun _ => Fin.elim0
                  invFun := fun _ i => Fin.elim0 (hn ▸ i)
                  to_add := fun _ _ => funext fun i => Fin.elim0 i
                  to_smul := fun _ _ => funext fun i => Fin.elim0 i
                  inv_add := fun _ _ => funext fun i => Fin.elim0 (hn ▸ i)
                  inv_smul := fun _ _ => funext fun i => Fin.elim0 (hn ▸ i)
                  to_im := fun _ => funext fun i => Fin.elim0 i
                  inv_im := fun _ => funext fun i => Fin.elim0 (hn ▸ i)
                  left_inv := fun _ => funext fun i => Fin.elim0 (hn ▸ i)
                  right_inv := fun _ => funext fun i => Fin.elim0 i }⟩⟩
  | n + 1, P, hn => by
    rcases P with ⟨pn, p, p_add, p_smul, p_idem⟩
    dsimp at hn
    subst hn
    let P0 : FGProj ringZ2 := ⟨n + 1, p, p_add, p_smul, p_idem⟩
    cases hfind : findNonzeroBasis (n + 1) (n + 1) p with
    | none =>
      have hbasis : ∀ i : Fin (n + 1), p (stdBasisZ2 (n + 1) i) = vecZero ringZ2 (n + 1) :=
        fun i => findNonzeroBasis_none (n + 1) p (n + 1) hfind i i.isLt
      have hp0 : ∀ x, p x = vecZero ringZ2 (n + 1) := z2Proj_zero_of_basis_zero P0 hbasis
      refine ⟨0, ⟨{ toFun := fun _ => Fin.elim0
                    invFun := fun _ => vecZero ringZ2 (n + 1)
                    to_add := fun _ _ => funext fun i => Fin.elim0 i
                    to_smul := fun _ _ => funext fun i => Fin.elim0 i
                    inv_add := fun _ _ => funext fun _ => (ringZ2.zero_add ringZ2.zero).symm
                    inv_smul := fun r _ => funext fun _ => (ring_mul_zero ringZ2 r).symm
                    to_im := fun _ => funext fun i => Fin.elim0 i
                    inv_im := fun _ => hp0 _
                    left_inv := fun x => (hp0 x).symm
                    right_inv := fun _ => funext fun i => Fin.elim0 i }⟩⟩
    | some ij =>
      rcases ij with ⟨i0, j⟩
      let v : Fin (n + 1) → ringZ2.A := p (stdBasisZ2 (n + 1) i0)
      have hvj : v j = ringZ2.one := findNonzeroBasis_some (n + 1) p (n + 1) i0 j hfind
      have hpv : p v = v := p_idem (stdBasisZ2 (n + 1) i0)
      let q : (Fin (n + 1) → ringZ2.A) → (Fin (n + 1) → ringZ2.A) :=
        fun w => vecAdd ringZ2 (p w) (vecSmul ringZ2 (p w j) v)
      have hq_add : ∀ x y, q (vecAdd ringZ2 x y) = vecAdd ringZ2 (q x) (q y) := by
        intro x y
        funext k
        dsimp [q, vecAdd, vecSmul]
        rw [p_add x y]
        dsimp [vecAdd]
        rw [ringZ2.right_distrib, ringZ2.add_assoc,
          ← ringZ2.add_assoc (p y k) (ringZ2.mul (p x j) (v k)),
          ringZ2.add_comm (p y k) (ringZ2.mul (p x j) (v k)),
          ringZ2.add_assoc, ← ringZ2.add_assoc (p x k)]
      have hq_smul : ∀ r x, q (vecSmul ringZ2 r x) = vecSmul ringZ2 r (q x) := by
        intro r x
        funext k
        dsimp [q, vecAdd, vecSmul]
        rw [p_smul r x]
        dsimp [vecSmul]
        rw [ringZ2.mul_assoc, ← ringZ2.left_distrib]
      have hq_j : ∀ w, q w j = ringZ2.zero := by
        intro w
        dsimp [q, vecAdd, vecSmul]
        rw [hvj, ringZ2.mul_one, z2_add_self]
      have hp_q : ∀ w, p (q w) = q w := by
        intro w
        dsimp [q]
        rw [p_add, p_idem, p_smul, hpv]
      have hq_idem : ∀ w, q (q w) = q w := by
        intro w
        dsimp [q]
        rw [hp_q w, hq_j w]
        funext k
        dsimp [vecAdd, vecSmul]
        rw [ring_zero_mul, ring_add_zero]
        rfl
      have hq_v : q v = vecZero ringZ2 (n + 1) := by
        funext k
        dsimp [q, vecAdd, vecSmul, vecZero]
        rw [hpv, hvj, ringZ2.one_mul, z2_add_self]
      let p' : (Fin n → ringZ2.A) → (Fin n → ringZ2.A) := fun u => dropCoord j (q (insertZero j u))
      let P' : FGProj ringZ2 :=
        { n := n
          p := p'
          p_add := fun x y => by
            dsimp [p']
            rw [insertZero_add, hq_add, dropCoord_add]
          p_smul := fun r x => by
            dsimp [p']
            rw [insertZero_smul, hq_smul, dropCoord_smul]
          p_idem := fun u => by
            dsimp [p']
            rw [insertZero_dropCoord j (q (insertZero j u)) (hq_j _), hq_idem] }
      rcases fgProj_z2_free_aux n P' rfl with ⟨r, ⟨e'⟩⟩
      let eSplit : FGProjIso ringZ2 P0 ((fgFree ringZ2 1).oplus P') :=
        { toFun := fun w => vecConcat (fun _ => p w j) (dropCoord j (q w))
          invFun := fun z =>
            vecAdd ringZ2 (vecSmul ringZ2 (vecLeft z ⟨0, Nat.zero_lt_one⟩) v)
              (q (insertZero j (vecRight z)))
          to_add := fun x y => by
            dsimp [P0, FGProj.oplus, fgFree, P']
            rw [← vecConcat_add]
            congr 1
            · funext _; exact congrFun (p_add x y) j
            · rw [hq_add, dropCoord_add]
          to_smul := fun r x => by
            dsimp [P0, FGProj.oplus, fgFree, P']
            rw [← vecConcat_smul]
            congr 1
            · funext _; exact congrFun (p_smul r x) j
            · rw [hq_smul, dropCoord_smul]
          inv_add := fun x y => by
            dsimp [P0, FGProj.oplus, fgFree, P'] at x y ⊢
            funext k
            dsimp [vecAdd, vecSmul]
            rw [vecLeft_add, vecRight_add, insertZero_add, hq_add]
            dsimp [vecAdd]
            rw [ringZ2.right_distrib, ringZ2.add_assoc,
              ← ringZ2.add_assoc (ringZ2.mul _ (v k)) (q (insertZero j (vecRight x)) k),
              ringZ2.add_comm (ringZ2.mul _ (v k)) (q (insertZero j (vecRight x)) k),
              ringZ2.add_assoc, ← ringZ2.add_assoc (ringZ2.mul _ (v k))]
          inv_smul := fun r x => by
            dsimp [P0, FGProj.oplus, fgFree, P'] at x ⊢
            funext k
            dsimp [vecAdd, vecSmul]
            rw [vecLeft_smul, vecRight_smul, insertZero_smul, hq_smul]
            dsimp [vecSmul]
            rw [ringZ2.mul_assoc, ← ringZ2.left_distrib]
          to_im := fun w => by
            dsimp [P0, FGProj.oplus, fgFree, P', p'] at w ⊢
            rw [vecLeft_concat, vecRight_concat, p_idem]
            congr 1
            rw [insertZero_dropCoord j (q (p w)) (hq_j _), hq_idem]
          inv_im := fun z => by
            dsimp [P0, FGProj.oplus, fgFree, P'] at z ⊢
            rw [p_add, p_smul, hpv, hp_q]
          left_inv := fun w => by
            dsimp [P0, FGProj.oplus, fgFree, P'] at w ⊢
            rw [vecLeft_concat, vecRight_concat, p_idem,
              insertZero_dropCoord j (q (p w)) (hq_j _), hq_idem]
            funext k
            dsimp [q, vecAdd, vecSmul]
            rw [p_idem, ringZ2.add_comm (ringZ2.mul (p w j) (v k)),
              ringZ2.add_assoc, z2_add_self, ring_add_zero]
          right_inv := fun z => by
            dsimp [P0, FGProj.oplus, fgFree, P', p'] at z ⊢
            rw [vecLeft_concat, vecRight_concat]
            have hinv : p (vecAdd ringZ2 (vecSmul ringZ2 (vecLeft z 0) v)
                (q (insertZero j (dropCoord j (q (insertZero j (vecRight z))))))) =
                vecAdd ringZ2 (vecSmul ringZ2 (vecLeft z 0) v)
                  (q (insertZero j (vecRight z))) := by
              rw [insertZero_dropCoord j (q (insertZero j (vecRight z))) (hq_j _), hq_idem,
                p_add, p_smul, hpv, hp_q]
            have hqinv : q (vecAdd ringZ2 (vecSmul ringZ2 (vecLeft z 0) v)
                (q (insertZero j (dropCoord j (q (insertZero j (vecRight z))))))) =
                q (insertZero j (vecRight z)) := by
              rw [insertZero_dropCoord j (q (insertZero j (vecRight z))) (hq_j _), hq_idem,
                hq_add, hq_smul, hq_v, hq_idem]
              funext k
              dsimp [vecAdd, vecSmul, vecZero]
              rw [ring_mul_zero, ringZ2.zero_add]
            congr 1
            · funext i
              have hi : i = 0 := Fin.ext (by omega)
              rw [hi, hinv]
              dsimp [vecAdd, vecSmul]
              rw [hvj, ringZ2.mul_one, hq_j, ring_add_zero]
            · rw [hqinv] }
      refine ⟨1 + r, ⟨fgIsoTrans eSplit (fgIsoTrans (fgIsoCongr (fgIsoRefl _) e') (fgIsoFreeAdd ringZ2 1 r))⟩⟩

/-! ### Part 5b: `K̃₀(ℤ/6ℤ) ≠ 0` via Finite Cardinality (`2 · 6^m ≠ 6^n`) -/

private theorem fin_inj_le :
    ∀ {a b : Nat} (f : Fin a → Fin b), (∀ x y, f x = f y → x = y) → a ≤ b
  | 0, _, _, _ => Nat.zero_le _
  | a + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ a⟩)
  | a + 1, b + 1, f, hinj => by
    let last : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
    let y0 : Fin (b + 1) := f last
    let g : Fin a → Fin b := fun i =>
      let y := f i.castSucc
      if hlt : y.val < y0.val then ⟨y.val, by omega⟩
      else ⟨y.val - 1, by
        have hne : y ≠ y0 := fun heq => by
          have := hinj i.castSucc last heq
          have := congrArg Fin.val this
          dsimp [Fin.castSucc, last] at this
          omega
        have : y.val ≠ y0.val := fun hv => hne (Fin.ext hv)
        omega⟩
    have hginj : ∀ i₁ i₂ : Fin a, g i₁ = g i₂ → i₁ = i₂ := by
      intro i₁ i₂ hg
      have hval := congrArg Fin.val hg
      dsimp [g] at hval
      have hne1 : (f i₁.castSucc).val ≠ y0.val := fun hv => by
        have := hinj i₁.castSucc last (Fin.ext hv)
        have := congrArg Fin.val this
        dsimp [Fin.castSucc, last] at this
        omega
      have hne2 : (f i₂.castSucc).val ≠ y0.val := fun hv => by
        have := hinj i₂.castSucc last (Fin.ext hv)
        have := congrArg Fin.val this
        dsimp [Fin.castSucc, last] at this
        omega
      have hfeq : f i₁.castSucc = f i₂.castSucc := by
        apply Fin.ext
        split at hval <;> split at hval <;> dsimp at hval <;> omega
      have hcast := hinj i₁.castSucc i₂.castSucc hfeq
      exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hcast)
    exact Nat.succ_le_succ (fin_inj_le g hginj)

private def finVecEncode : ∀ (n : Nat), (Fin n → ringZ6.A) → Fin (6 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, v =>
    let d := v 0
    let rest := finVecEncode n (fun i => v i.succ)
    ⟨d.val + 6 * rest.val, by
      have hd : d.val < 6 := d.isLt
      have hr : rest.val < 6 ^ n := rest.isLt
      rw [Nat.pow_succ, Nat.mul_comm]
      omega⟩

private def finVecDecode : ∀ (n : Nat), Fin (6 ^ n) → (Fin n → ringZ6.A)
  | 0, _ => Fin.elim0
  | n + 1, k => fun i =>
    if _ : i.val = 0 then ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩
    else
      finVecDecode n ⟨k.val / 6, by
        have hk : k.val < 6 ^ n * 6 := by simpa [Nat.pow_succ] using k.isLt
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)⟩ ⟨i.val - 1, by omega⟩

private theorem finVecDecode_encode :
    ∀ (n : Nat) (v : Fin n → ringZ6.A), finVecDecode n (finVecEncode n v) = v
  | 0, _ => funext fun i => Fin.elim0 i
  | n + 1, v => by
    funext i
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      dsimp [finVecDecode, finVecEncode]
      apply Fin.ext
      dsimp
      have hd : (v 0).val < 6 := (v 0).isLt
      omega
    | succ j =>
      dsimp [finVecDecode, finVecEncode]
      have hdiv : ((v 0).val + 6 * (finVecEncode n (fun i => v i.succ)).val) / 6 =
          (finVecEncode n (fun i => v i.succ)).val := by
        have hd : (v 0).val < 6 := (v 0).isLt
        omega
      have hlt : ((v 0).val + 6 * (finVecEncode n (fun i => v i.succ)).val) / 6 < 6 ^ n := by
        rw [hdiv]
        exact (finVecEncode n (fun i => v i.succ)).isLt
      have hfin : (⟨((v 0).val + 6 * (finVecEncode n (fun i => v i.succ)).val) / 6, hlt⟩ : Fin (6 ^ n)) =
          finVecEncode n (fun i => v i.succ) := Fin.ext hdiv
      rw [hfin]
      exact congrFun (finVecDecode_encode n (fun i => v i.succ)) ⟨j, Nat.lt_of_succ_lt_succ hidx⟩

private theorem finVecEncode_decode :
    ∀ (n : Nat) (k : Fin (6 ^ n)), finVecEncode n (finVecDecode n k) = k
  | 0, k => Fin.ext (by have := k.isLt; simp at this; omega)
  | n + 1, k => by
    apply Fin.ext
    dsimp [finVecEncode]
    have hdivlt : k.val / 6 < 6 ^ n := by
      have hk : k.val < 6 ^ n * 6 := by simpa [Nat.pow_succ] using k.isLt
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
    have htail : (fun i : Fin n => finVecDecode (n + 1) k i.succ) =
        finVecDecode n ⟨k.val / 6, hdivlt⟩ := by
      funext i
      dsimp [finVecDecode, Fin.succ]
    rw [htail, finVecEncode_decode n]
    dsimp [finVecDecode]
    omega

private theorem two_mul_pow_six_ne_pow_six (m n : Nat) : 2 * 6 ^ m ≠ 6 ^ n := by
  have hpos : 0 < 6 ^ m := Nat.pow_pos (by decide)
  by_cases hle : n ≤ m
  · have hpow : 6 ^ n ≤ 6 ^ m := Nat.pow_le_pow_right (by decide) hle
    omega
  · have hsucc : m + 1 ≤ n := by omega
    have hpow : 6 ^ (m + 1) ≤ 6 ^ n := Nat.pow_le_pow_right (by decide) hsucc
    rw [Nat.pow_succ] at hpow
    omega

private theorem z6_three_not_stably_free :
    k0TildeClass ringZ6 projZ6_3 ≠ k0TildeZero ringZ6 := by
  intro heq
  rcases (part4_wall_stably_free_criterion ringZ6 projZ6_3).mp heq with ⟨m, n, ⟨iso⟩⟩
  let P := projZ6_3.oplus (fgFree ringZ6 m)
  let toZ6 : Fin (2 * 6 ^ m) → Fin (1 + m) → ringZ6.A := fun k =>
    let b : ringZ6.A := if k.val % 2 = 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
    let r : Fin (6 ^ m) := ⟨k.val / 2, by have := k.isLt; omega⟩
    vecConcat (fun _ : Fin 1 => b) (finVecDecode m r)
  have htoZ6_im : ∀ k : Fin (2 * 6 ^ m), P.p (toZ6 k) = toZ6 k := by
    intro k
    dsimp [P, FGProj.oplus, fgFree, projZ6_3, toZ6]
    rw [vecLeft_concat, vecRight_concat]
    congr 1
    funext _
    by_cases hk : k.val % 2 = 0 <;> simp only [hk, ↓reduceIte] <;> rfl
  let f : Fin (2 * 6 ^ m) → Fin (6 ^ n) := fun k => finVecEncode n (iso.toFun (toZ6 k))
  have hfinj : ∀ k₁ k₂, f k₁ = f k₂ → k₁ = k₂ := by
    intro k₁ k₂ hfk
    have hto : (iso.toFun (toZ6 k₁) : Fin n → ringZ6.A) = iso.toFun (toZ6 k₂) := by
      have hdec := congrArg (finVecDecode n) hfk
      dsimp [f] at hdec
      have h1 := finVecDecode_encode n (iso.toFun (toZ6 k₁))
      have h2 := finVecDecode_encode n (iso.toFun (toZ6 k₂))
      rw [h1, h2] at hdec
      exact hdec
    have hv : toZ6 k₁ = toZ6 k₂ := by
      have h1 := iso.left_inv (toZ6 k₁)
      have h2 := iso.left_inv (toZ6 k₂)
      rw [htoZ6_im k₁] at h1
      rw [htoZ6_im k₂] at h2
      exact h1.symm.trans ((congrArg iso.invFun hto).trans h2)
    have hL := congrFun (congrArg vecLeft hv) ⟨0, Nat.zero_lt_one⟩
    have hR := congrArg (finVecEncode m) (congrArg vecRight hv)
    dsimp [toZ6] at hL hR
    rw [vecLeft_concat, vecLeft_concat] at hL
    rw [vecRight_concat, vecRight_concat, finVecEncode_decode, finVecEncode_decode] at hR
    have hdiv : k₁.val / 2 = k₂.val / 2 := congrArg Fin.val hR
    have hmod : k₁.val % 2 = k₂.val % 2 := by
      by_cases h1 : k₁.val % 2 = 0 <;> by_cases h2 : k₂.val % 2 = 0
      · omega
      · simp only [h1, h2, ↓reduceIte] at hL
        have hLv := congrArg Fin.val hL
        dsimp at hLv
        omega
      · simp only [h1, h2, ↓reduceIte] at hL
        have hLv := congrArg Fin.val hL
        dsimp at hLv
        omega
      · omega
    exact Fin.ext (by omega)
  let g : Fin (6 ^ n) → Fin (2 * 6 ^ m) := fun k =>
    let w : Fin (1 + m) → ringZ6.A := iso.invFun (finVecDecode n k)
    let bit : Nat := if (vecLeft w ⟨0, Nat.zero_lt_one⟩).val = 0 then 0 else 1
    let r := finVecEncode m (vecRight w)
    ⟨bit + 2 * r.val, by have := r.isLt; dsimp [bit]; split <;> omega⟩
  have hginj : ∀ k₁ k₂, g k₁ = g k₂ → k₁ = k₂ := by
    intro k₁ k₂ hgk
    let w₁ : Fin (1 + m) → ringZ6.A := iso.invFun (finVecDecode n k₁)
    let w₂ : Fin (1 + m) → ringZ6.A := iso.invFun (finVecDecode n k₂)
    have hw1 : P.p w₁ = w₁ := iso.inv_im (finVecDecode n k₁)
    have hw2 : P.p w₂ = w₂ := iso.inv_im (finVecDecode n k₂)
    have hval : (if (vecLeft w₁ ⟨0, Nat.zero_lt_one⟩).val = 0 then 0 else 1) +
          2 * (finVecEncode m (vecRight w₁)).val =
        (if (vecLeft w₂ ⟨0, Nat.zero_lt_one⟩).val = 0 then 0 else 1) +
          2 * (finVecEncode m (vecRight w₂)).val := congrArg Fin.val hgk
    have hbit : (if (vecLeft w₁ ⟨0, Nat.zero_lt_one⟩).val = 0 then 0 else 1) =
        (if (vecLeft w₂ ⟨0, Nat.zero_lt_one⟩).val = 0 then 0 else 1) := by
      by_cases h1 : (vecLeft w₁ ⟨0, Nat.zero_lt_one⟩).val = 0 <;>
        by_cases h2 : (vecLeft w₂ ⟨0, Nat.zero_lt_one⟩).val = 0 <;>
        simp only [h1, h2, ↓reduceIte] at hval ⊢ <;> omega
    have hr : finVecEncode m (vecRight w₁) = finVecEncode m (vecRight w₂) := by
      apply Fin.ext
      split at hval <;> split at hval <;> omega
    have hRight : vecRight w₁ = vecRight w₂ := by
      have := congrArg (finVecDecode m) hr
      rw [finVecDecode_encode, finVecDecode_encode] at this
      exact this
    have h03 : ∀ w : Fin (1 + m) → ringZ6.A, P.p w = w →
        vecLeft w ⟨0, Nat.zero_lt_one⟩ = ⟨0, by decide⟩ ∨
        vecLeft w ⟨0, Nat.zero_lt_one⟩ = ⟨3, by decide⟩ := by
      intro w hw
      have h0 := congrFun (congrArg vecLeft hw) ⟨0, Nat.zero_lt_one⟩
      dsimp [P, FGProj.oplus, projZ6_3] at h0
      rw [vecLeft_concat] at h0
      have hmul3 : ∀ x : Fin 6, ringZ6.mul ⟨3, by decide⟩ x = x →
          x = ⟨0, by decide⟩ ∨ x = ⟨3, by decide⟩ := by
        dsimp [ringZ6]; decide
      exact hmul3 (vecLeft w ⟨0, Nat.zero_lt_one⟩) h0
    have hLeft : vecLeft w₁ = vecLeft w₂ := by
      funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hi]
      rcases h03 w₁ hw1 with h1 | h1 <;> rcases h03 w₂ hw2 with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2] at hbit; simp at hbit
      · rw [h1, h2] at hbit; simp at hbit
      · rw [h1, h2]
    have hweq : w₁ = w₂ := by
      rw [← vecConcat_left_right w₁, ← vecConcat_left_right w₂, hLeft, hRight]
    have hdec : finVecDecode n k₁ = finVecDecode n k₂ := by
      have h1 : iso.toFun w₁ = finVecDecode n k₁ := iso.right_inv (finVecDecode n k₁)
      have h2 : iso.toFun w₂ = finVecDecode n k₂ := iso.right_inv (finVecDecode n k₂)
      exact h1.symm.trans ((congrArg iso.toFun hweq).trans h2)
    have := congrArg (finVecEncode n) hdec
    rw [finVecEncode_decode, finVecEncode_decode] at this
    exact this
  have hle1 : 2 * 6 ^ m ≤ 6 ^ n := fin_inj_le f hfinj
  have hle2 : 6 ^ n ≤ 2 * 6 ^ m := fin_inj_le g hginj
  exact two_mul_pow_six_ne_pow_six m n (Nat.le_antisymm hle1 hle2)

private theorem part5_concrete_separation :
    (∀ P : FGProj ringZ2, ∃ r : Nat, Nonempty (FGProjIso ringZ2 P (fgFree ringZ2 r))) ∧
    (∀ x : K0Tilde ringZ2, x = k0TildeZero ringZ2) ∧
    (k0TildeClass ringZ6 projZ6_3 ≠ k0TildeZero ringZ6) := by
  refine ⟨fun P => fgProj_z2_free_aux P.n P rfl, ?_, z6_three_not_stably_free⟩
  intro x
  induction x using Quot.ind with
  | _ P =>
    rcases fgProj_z2_free_aux P.n P rfl with ⟨r, ⟨e⟩⟩
    exact (part4_wall_stably_free_criterion ringZ2 P).mpr
      ⟨0, r, ⟨fgIsoTrans (fgIsoZeroRight P) e⟩⟩

/-! ## Main Theorem Assembly -/

end OMA.P_mo_109309

theorem OMA.solution : type_of% @OMA.S_mo_109309.main :=
  ⟨OMA.P_mo_109309.part1_homotopy_domination,
   OMA.P_mo_109309.part2_wall_obstruction,
   OMA.P_mo_109309.part3_mather_and_swindle,
   OMA.P_mo_109309.part4_wall_stably_free_criterion,
   OMA.P_mo_109309.part5_concrete_separation⟩
