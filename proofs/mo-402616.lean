import OMAStatements.S_mo_402616

/-!
# Complete Proof for `mo-402616`

Proves `OMA.S_mo_402616.main` from first principles (`import Mathlib.Init`, zero `Classical.choice`):
1. Localizing closure of $C_{\le -\infty}$ under shifts, extensions, finite biproducts,
   arbitrary coproducts, and all small colimits.
2. Colimit preservation of the right-completion adjoint $R : C \to \widehat{C}$ and
   right-completeness of the induced $t$-structure on $\widehat{C}$.
3. Main Reduction Theorem for `mo-402616`: compatibility of $C \otimes D$ with filtered
   colimits deduced from the right-complete case $\widehat{C} \otimes \widehat{D}$ via
   $F_C \otimes F_D \dashv R_C \otimes R_D$.
4. Compact-generator evaluation detection of filtered-colimit compatibility.
5. Concrete non-right-complete instantiation on `GrAb × GrAb` and its tensor square.
6. Sharpness counterexample: constructive divisible/reduced torsion pair on `ZGrAb`,
   constructive `ℚ` via `Quot` as colimit of `ℤ →[·2] ℤ →[·3] ⋯`, proving `¬ IsReduced abRat`.
-/

namespace OMA.P_mo_402616

open OMA.S_mo_402616

/-! ## Section 1: Shift Isomorphisms and Localizing Closure of $C_{\le -\infty}$ -/

private def isoSymm {C : StableCat} {X Y : C.Obj}
    (e : IsoData C.Hom C.id C.comp X Y) : IsoData C.Hom C.id C.comp Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def isoRefl {C : StableCat} (X : C.Obj) : IsoData C.Hom C.id C.comp X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp (C.id X)
  inv_hom := C.id_comp (C.id X)

private def isoShift {C : StableCat} {X Y : C.Obj}
    (e : IsoData C.Hom C.id C.comp X Y) : IsoData C.Hom C.id C.comp (C.shift X) (C.shift Y) where
  hom := C.shiftMap e.hom
  inv := C.shiftMap e.inv
  hom_inv := by rw [← C.shiftMap_comp, e.hom_inv, C.shiftMap_id]
  inv_hom := by rw [← C.shiftMap_comp, e.inv_hom, C.shiftMap_id]

private def isoUnshift {C : StableCat} {X Y : C.Obj}
    (e : IsoData C.Hom C.id C.comp X Y) : IsoData C.Hom C.id C.comp (C.unshift X) (C.unshift Y) where
  hom := C.unshiftMap e.hom
  inv := C.unshiftMap e.inv
  hom_inv := by rw [← C.unshiftMap_comp, e.hom_inv, C.unshiftMap_id]
  inv_hom := by rw [← C.unshiftMap_comp, e.inv_hom, C.unshiftMap_id]

private def shiftNat_shift_iso (C : StableCat) : ∀ (n : Nat) (X : C.Obj),
    IsoData C.Hom C.id C.comp (C.shiftNat n (C.shift X)) (C.shift (C.shiftNat n X))
  | 0, X => isoRefl (C.shift X)
  | n + 1, X => isoShift (shiftNat_shift_iso C n X)

private def unshiftNat_unshift_iso (C : StableCat) : ∀ (n : Nat) (X : C.Obj),
    IsoData C.Hom C.id C.comp (C.unshiftNat n (C.unshift X)) (C.unshift (C.unshiftNat n X))
  | 0, X => isoRefl (C.unshift X)
  | n + 1, X => isoUnshift (unshiftNat_unshift_iso C n X)

private def shiftNat_unshift_iso (C : StableCat) : ∀ (n : Nat) (X : C.Obj),
    IsoData C.Hom C.id C.comp (C.shiftNat (n + 1) (C.unshift X)) (C.shiftNat n X)
  | 0, X => C.shiftUnshift X
  | n + 1, X => isoShift (shiftNat_unshift_iso C n X)

private def unshiftNat_shift_iso (C : StableCat) : ∀ (n : Nat) (X : C.Obj),
    IsoData C.Hom C.id C.comp (C.unshiftNat (n + 1) (C.shift X)) (C.unshiftNat n X)
  | 0, X => C.unshiftShift X
  | n + 1, X => isoUnshift (unshiftNat_shift_iso C n X)

private def shiftInt_shift_iso (C : StableCat) (m : Int) (X : C.Obj) :
    IsoData C.Hom C.id C.comp (C.shiftInt m (C.shift X)) (C.shiftInt (m + 1) X) := by
  cases m with
  | ofNat n =>
    change IsoData C.Hom C.id C.comp (C.shiftNat n (C.shift X)) (C.shift (C.shiftNat n X))
    exact shiftNat_shift_iso C n X
  | negSucc n =>
    cases n with
    | zero =>
      change IsoData C.Hom C.id C.comp (C.unshift (C.shift X)) X
      exact C.unshiftShift X
    | succ k =>
      have h : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
      rw [h]
      change IsoData C.Hom C.id C.comp (C.unshiftNat (k + 2) (C.shift X)) (C.unshiftNat (k + 1) X)
      exact unshiftNat_shift_iso C (k + 1) X

private def shiftInt_unshift_iso (C : StableCat) (m : Int) (X : C.Obj) :
    IsoData C.Hom C.id C.comp (C.shiftInt m (C.unshift X)) (C.shiftInt (m - 1) X) := by
  cases m with
  | ofNat n =>
    cases n with
    | zero =>
      change IsoData C.Hom C.id C.comp (C.unshift X) (C.unshift X)
      exact isoRefl (C.unshift X)
    | succ k =>
      have h : Int.ofNat (k + 1) - 1 = Int.ofNat k := Int.add_sub_cancel (Int.ofNat k) 1
      rw [h]
      change IsoData C.Hom C.id C.comp (C.shiftNat (k + 1) (C.unshift X)) (C.shiftNat k X)
      exact shiftNat_unshift_iso C k X
  | negSucc n =>
    have h : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [h]
    change IsoData C.Hom C.id C.comp (C.unshiftNat (n + 1) (C.unshift X)) (C.unshift (C.unshiftNat (n + 1) X))
    exact unshiftNat_unshift_iso C (n + 1) X

private theorem homZero_of_iso_left {C : StableCat} {W₁ W₂ Y : C.Obj}
    (e : IsoData C.Hom C.id C.comp W₁ W₂) (h : C.HomZero W₁ Y) : C.HomZero W₂ Y := by
  intro f
  have h1 : C.comp f e.hom = C.zeroHom W₁ Y := h (C.comp f e.hom)
  calc
    f = C.comp f (C.id W₂) := (C.comp_id f).symm
    _ = C.comp f (C.comp e.hom e.inv) := by rw [e.hom_inv]
    _ = C.comp (C.comp f e.hom) e.inv := C.comp_assoc f e.hom e.inv
    _ = C.comp (C.zeroHom W₁ Y) e.inv := by rw [h1]
    _ = C.zeroHom W₂ Y := C.zero_comp e.inv

private theorem homZero_of_iso_right {C : StableCat} {W X Y : C.Obj}
    (e : IsoData C.Hom C.id C.comp X Y) (h : C.HomZero W X) : C.HomZero W Y := by
  intro f
  have h1 : C.comp e.inv f = C.zeroHom W X := h (C.comp e.inv f)
  calc
    f = C.comp (C.id Y) f := (C.id_comp f).symm
    _ = C.comp (C.comp e.hom e.inv) f := by rw [e.hom_inv]
    _ = C.comp e.hom (C.comp e.inv f) := (C.comp_assoc e.hom e.inv f).symm
    _ = C.comp e.hom (C.zeroHom W X) := by rw [h1]
    _ = C.zeroHom W Y := C.comp_zero e.hom

private theorem shiftMap_zero_imp {C : StableCat} {X Y : C.Obj} (f : C.Hom X Y)
    (h : C.shiftMap f = C.zeroHom (C.shift X) (C.shift Y)) : f = C.zeroHom X Y := by
  have h1 : C.comp f (C.unshiftShift X).hom = C.zeroHom (C.unshift (C.shift X)) Y := by
    rw [← C.unshiftShift_nat f, h, C.unshiftMap_zero, C.comp_zero]
  calc
    f = C.comp f (C.id X) := (C.comp_id f).symm
    _ = C.comp f (C.comp (C.unshiftShift X).hom (C.unshiftShift X).inv) := by
          rw [(C.unshiftShift X).hom_inv]
    _ = C.comp (C.comp f (C.unshiftShift X).hom) (C.unshiftShift X).inv := C.comp_assoc _ _ _
    _ = C.comp (C.zeroHom (C.unshift (C.shift X)) Y) (C.unshiftShift X).inv := by rw [h1]
    _ = C.zeroHom X Y := C.zero_comp _

private theorem unshiftMap_zero_imp {C : StableCat} {X Y : C.Obj} (f : C.Hom X Y)
    (h : C.unshiftMap f = C.zeroHom (C.unshift X) (C.unshift Y)) : f = C.zeroHom X Y := by
  have h1 : C.comp f (C.shiftUnshift X).hom = C.zeroHom (C.shift (C.unshift X)) Y := by
    rw [← C.shiftUnshift_nat f, h, C.shiftMap_zero, C.comp_zero]
  calc
    f = C.comp f (C.id X) := (C.comp_id f).symm
    _ = C.comp f (C.comp (C.shiftUnshift X).hom (C.shiftUnshift X).inv) := by
          rw [(C.shiftUnshift X).hom_inv]
    _ = C.comp (C.comp f (C.shiftUnshift X).hom) (C.shiftUnshift X).inv := C.comp_assoc _ _ _
    _ = C.comp (C.zeroHom (C.shift (C.unshift X)) Y) (C.shiftUnshift X).inv := by rw [h1]
    _ = C.zeroHom X Y := C.zero_comp _

private theorem homZero_shift_iff {C : StableCat} (W Y : C.Obj) :
    C.HomZero W (C.shift Y) ↔ C.HomZero (C.unshift W) Y := by
  constructor
  · intro h f
    have h' : C.HomZero (C.shift (C.unshift W)) (C.shift Y) :=
      homZero_of_iso_left (isoSymm (C.shiftUnshift W)) h
    exact shiftMap_zero_imp f (h' (C.shiftMap f))
  · intro h f
    have h' : C.HomZero (C.unshift W) (C.unshift (C.shift Y)) :=
      homZero_of_iso_right (isoSymm (C.unshiftShift Y)) h
    exact unshiftMap_zero_imp f (h' (C.unshiftMap f))

private theorem homZero_unshift_iff {C : StableCat} (W Y : C.Obj) :
    C.HomZero W (C.unshift Y) ↔ C.HomZero (C.shift W) Y := by
  constructor
  · intro h f
    have h' : C.HomZero (C.unshift (C.shift W)) (C.unshift Y) :=
      homZero_of_iso_left (isoSymm (C.unshiftShift W)) h
    exact unshiftMap_zero_imp f (h' (C.unshiftMap f))
  · intro h f
    have h' : C.HomZero (C.shift W) (C.shift (C.unshift Y)) :=
      homZero_of_iso_right (isoSymm (C.shiftUnshift Y)) h
    exact shiftMap_zero_imp f (h' (C.shiftMap f))

private theorem homZero_shiftNat_iff (C : StableCat) : ∀ (n : Nat) (W Y : C.Obj),
    C.HomZero W (C.shiftNat n Y) ↔ C.HomZero (C.unshiftNat n W) Y
  | 0, _, _ => Iff.rfl
  | n + 1, W, Y => by
    calc
      C.HomZero W (C.shift (C.shiftNat n Y))
          ↔ C.HomZero (C.unshift W) (C.shiftNat n Y) := homZero_shift_iff W (C.shiftNat n Y)
      _ ↔ C.HomZero (C.unshiftNat n (C.unshift W)) Y := homZero_shiftNat_iff C n (C.unshift W) Y
      _ ↔ C.HomZero (C.unshift (C.unshiftNat n W)) Y :=
            ⟨homZero_of_iso_left (unshiftNat_unshift_iso C n W),
             homZero_of_iso_left (isoSymm (unshiftNat_unshift_iso C n W))⟩

private theorem homZero_unshiftNat_iff (C : StableCat) : ∀ (n : Nat) (W Y : C.Obj),
    C.HomZero W (C.unshiftNat n Y) ↔ C.HomZero (C.shiftNat n W) Y
  | 0, _, _ => Iff.rfl
  | n + 1, W, Y => by
    calc
      C.HomZero W (C.unshift (C.unshiftNat n Y))
          ↔ C.HomZero (C.shift W) (C.unshiftNat n Y) := homZero_unshift_iff W (C.unshiftNat n Y)
      _ ↔ C.HomZero (C.shiftNat n (C.shift W)) Y := homZero_unshiftNat_iff C n (C.shift W) Y
      _ ↔ C.HomZero (C.shift (C.shiftNat n W)) Y :=
            ⟨homZero_of_iso_left (shiftNat_shift_iso C n W),
             homZero_of_iso_left (isoSymm (shiftNat_shift_iso C n W))⟩

private theorem homZero_shiftInt_iff (C : StableCat) (m : Int) (W Y : C.Obj) :
    C.HomZero W (C.shiftInt m Y) ↔ C.HomZero (C.shiftInt (-m) W) Y := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => exact Iff.rfl
    | succ k =>
      have hneg : -(Int.ofNat (k + 1)) = Int.negSucc k := rfl
      rw [hneg]
      exact homZero_shiftNat_iff C (k + 1) W Y
  | negSucc n =>
    have hneg : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
    rw [hneg]
    exact homZero_unshiftNat_iff C (n + 1) W Y

private theorem coconn_iff_orth {C : StableCat} (T : TStructure C) (Y : C.Obj) :
    T.coconn Y ↔ ∀ X : C.Obj, T.conn (C.unshift X) → C.HomZero X Y := by
  constructor
  · intro hY X hX
    exact T.orth X Y hX hY
  · intro hOrth
    let tr := T.trunc 1 Y
    have hge : T.conn (C.unshift tr.geObj) := tr.ge_mem
    have hle : T.coconn tr.leObj := tr.le_mem
    have hi : tr.i = C.zeroHom tr.geObj Y := hOrth tr.geObj hge tr.i
    have htri0 : C.DistTri (C.zeroHom tr.geObj Y) tr.p tr.delta := hi ▸ tr.tri
    obtain ⟨s, hs⟩ := C.distTri_split_zero htri0
    have hconn_ge : T.conn tr.geObj :=
      T.conn_iso (C.shiftUnshift tr.geObj) (T.conn_shift (C.unshift tr.geObj) hge)
    have hconn_ush_sh : T.conn (C.unshift (C.shift tr.geObj)) :=
      T.conn_iso (isoSymm (C.unshiftShift tr.geObj)) hconn_ge
    have hs0 : s = C.zeroHom (C.shift tr.geObj) tr.leObj :=
      T.orth (C.shift tr.geObj) tr.leObj hconn_ush_sh hle s
    have hsh0 : C.id (C.shift tr.geObj) = C.zeroHom (C.shift tr.geObj) (C.shift tr.geObj) := by
      rw [← hs, hs0, C.comp_zero]
    obtain ⟨k, hrot⟩ := C.distTri_rotate tr.tri
    obtain ⟨inv, hinv1, hinv2⟩ := C.distTri_zero_iso hrot hsh0
    exact T.coconn_iso ⟨inv, tr.p, hinv2, hinv1⟩ hle

private theorem coconnAt_iff_orth {C : StableCat} (T : TStructure C) (n : Int) (Y : C.Obj) :
    T.coconnAt n Y ↔ ∀ W : C.Obj, T.conn (C.unshift W) → C.HomZero (C.shiftInt n W) Y := by
  unfold TStructure.coconnAt
  rw [coconn_iff_orth T (C.shiftInt (-n) Y)]
  constructor
  · intro h W hW
    have h1 := h W hW
    rw [homZero_shiftInt_iff C (-n) W Y] at h1
    simpa only [Int.neg_neg] using h1
  · intro h W hW
    rw [homZero_shiftInt_iff C (-n) W Y]
    simpa only [Int.neg_neg] using h W hW

private theorem coconnInf_shift_unshift {C : StableCat} (T : TStructure C) (X : C.Obj)
    (hX : CoconnInf T X) : CoconnInf T (C.shift X) ∧ CoconnInf T (C.unshift X) := by
  constructor
  · intro n
    unfold TStructure.coconnAt
    have h1 : T.coconn (C.shiftInt (-n + 1) X) := by
      have hm : -(n - 1) = -n + 1 := by omega
      rw [← hm]
      exact hX (n - 1)
    exact T.coconn_iso (isoSymm (shiftInt_shift_iso C (-n) X)) h1
  · intro n
    unfold TStructure.coconnAt
    have h1 : T.coconn (C.shiftInt (-n - 1) X) := by
      have hm : -(n + 1) = -n - 1 := by omega
      rw [← hm]
      exact hX (n + 1)
    exact T.coconn_iso (isoSymm (shiftInt_unshift_iso C (-n) X)) h1

private theorem coconnAt_ext {C : StableCat} (T : TStructure C) (n : Int)
    {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)}
    (htri : C.DistTri f g h) (hX : T.coconnAt n X) (hZ : T.coconnAt n Z) :
    T.coconnAt n Y := by
  rw [coconnAt_iff_orth T n Y]
  intro W hW
  exact C.distTri_ext_orth htri
    ((coconnAt_iff_orth T n X).mp hX W hW)
    ((coconnAt_iff_orth T n Z).mp hZ W hW)

private theorem coconnInf_ext {C : StableCat} (T : TStructure C)
    {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)}
    (htri : C.DistTri f g h) (hX : CoconnInf T X) (hZ : CoconnInf T Z) :
    CoconnInf T Y :=
  fun n => coconnAt_ext T n htri (hX n) (hZ n)

private theorem coconnAt_finBiprod {C : StableCat} (T : TStructure C) (n : Int) :
    ClosedUnderFinBiprod (T.coconnAt n) := by
  intro xs S bp hxs
  rw [coconnAt_iff_orth T n S]
  intro W hW f
  apply bp.ext_zero f
  intro k
  exact (coconnAt_iff_orth T n (xs.get k)).mp (hxs k) W hW (C.comp (bp.proj k) f)

private theorem isFiltered_mapShift {C : StableCat} {D : Diagram C} (hD : IsFiltered D) :
    IsFiltered D.mapShift := by
  refine ⟨hD.1, hD.2.1, ?_⟩
  intro i j e₁ e₂
  obtain ⟨k, e, he⟩ := hD.2.2 e₁ e₂
  refine ⟨k, e, ?_⟩
  dsimp [Diagram.mapShift]
  rw [← C.shiftMap_comp, ← C.shiftMap_comp, he]

private theorem isFiltered_mapUnshift {C : StableCat} {D : Diagram C} (hD : IsFiltered D) :
    IsFiltered D.mapUnshift := by
  refine ⟨hD.1, hD.2.1, ?_⟩
  intro i j e₁ e₂
  obtain ⟨k, e, he⟩ := hD.2.2 e₁ e₂
  refine ⟨k, e, ?_⟩
  dsimp [Diagram.mapUnshift]
  rw [← C.unshiftMap_comp, ← C.unshiftMap_comp, he]

private theorem shiftNat_pres_filt {C : StableCat} (hSh : ShiftPreservesColim C)
    (P : C.Obj → Prop) (hP : ClosedUnderFilteredColim P) :
    ∀ (k : Nat), ClosedUnderFilteredColim (fun X => P (C.shiftNat k X))
  | 0 => hP
  | k + 1 => by
    intro D L cc hFilt hColim hObj
    exact shiftNat_pres_filt hSh (fun X => P (C.shift X))
      (fun D' L' cc' hF' hC' hO' => hP D'.mapShift (C.shift L') cc'.mapShift (isFiltered_mapShift hF') (hSh D' L' cc' hC').1 hO')
      k D L cc hFilt hColim hObj

private theorem unshiftNat_pres_filt {C : StableCat} (hSh : ShiftPreservesColim C)
    (P : C.Obj → Prop) (hP : ClosedUnderFilteredColim P) :
    ∀ (k : Nat), ClosedUnderFilteredColim (fun X => P (C.unshiftNat k X))
  | 0 => hP
  | k + 1 => by
    intro D L cc hFilt hColim hObj
    exact unshiftNat_pres_filt hSh (fun X => P (C.unshift X))
      (fun D' L' cc' hF' hC' hO' => hP D'.mapUnshift (C.unshift L') cc'.mapUnshift (isFiltered_mapUnshift hF') (hSh D' L' cc' hC').2 hO')
      k D L cc hFilt hColim hObj

private theorem coconnAt_filteredColim {C : StableCat} (T : TStructure C)
    (hSh : ShiftPreservesColim C) (hCompat : CompatFilteredColim T) (n : Int) :
    ClosedUnderFilteredColim (T.coconnAt n) := by
  unfold TStructure.coconnAt
  cases h : (-n) with
  | ofNat k =>
    exact shiftNat_pres_filt hSh T.coconn hCompat k
  | negSucc k =>
    exact unshiftNat_pres_filt hSh T.coconn hCompat (k + 1)

private theorem coconnInf_finBiprod {C : StableCat} (T : TStructure C) :
    ClosedUnderFinBiprod (CoconnInf T) :=
  fun xs S bp hxs n => coconnAt_finBiprod T n xs S bp (fun k => hxs k n)

private theorem coconnInf_coprod {C : StableCat} (T : TStructure C)
    (hSh : ShiftPreservesColim C) (hCompat : CompatFilteredColim T) :
    ClosedUnderCoprod (CoconnInf T) := by
  intro I objs S cop hobjs n
  apply coconnAt_filteredColim T hSh hCompat n cop.finDiag S cop.colim cop.isFilt cop.isColim
  intro idx
  apply coconnAt_finBiprod T n ((cop.finLists idx).map objs) (cop.finDiag.obj idx) (cop.biprods idx)
  intro k
  have hget : ((cop.finLists idx).map objs).get k =
      objs ((cop.finLists idx).get (Fin.cast (List.length_map _) k)) := by
    simp [List.get_eq_getElem]
  rw [hget]
  exact hobjs _ n

private theorem coconnInf_allColim {C : StableCat} (T : TStructure C)
    (hSh : ShiftPreservesColim C) (hCompat : CompatFilteredColim T) :
    ClosedUnderAllColim (CoconnInf T) := by
  intro D L cv hD
  have hS1 : CoconnInf T cv.S₁ := by
    apply coconnInf_coprod T hSh hCompat cv.I₁ cv.objs₁ cv.S₁ cv.cop₁
    intro a
    obtain ⟨i, hi⟩ := cv.inDiag₁ a
    rw [hi]
    exact hD i
  have hS2 : CoconnInf T cv.S₂ := by
    apply coconnInf_coprod T hSh hCompat cv.I₂ cv.objs₂ cv.S₂ cv.cop₂
    intro b
    obtain ⟨i, hi⟩ := cv.inDiag₂ b
    rw [hi]
    exact hD i
  have hShS1 : CoconnInf T (C.shift cv.S₁) := (coconnInf_shift_unshift T cv.S₁ hS1).1
  obtain ⟨k, hrot⟩ := C.distTri_rotate cv.tri
  exact coconnInf_ext T hrot hS2 hShS1

private theorem part1_proof :
    ∀ (C : StableCat) (T : TStructure C),
      ShiftPreservesColim C →
      CompatFilteredColim T →
      (∀ X, CoconnInf T X → CoconnInf T (C.shift X) ∧ CoconnInf T (C.unshift X)) ∧
      (∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)},
        C.DistTri f g h → CoconnInf T X → CoconnInf T Z → CoconnInf T Y) ∧
      ClosedUnderFinBiprod (CoconnInf T) ∧
      ClosedUnderCoprod (CoconnInf T) ∧
      ClosedUnderAllColim (CoconnInf T) := by
  intro C T hSh hCompat
  exact ⟨coconnInf_shift_unshift T,
         fun htri hX hZ => coconnInf_ext T htri hX hZ,
         coconnInf_finBiprod T,
         coconnInf_coprod T hSh hCompat,
         coconnInf_allColim T hSh hCompat⟩

/-! ## Section 2: Colimit Preservation of Right-Completion Adjoint & Right-Completeness -/

private theorem right_adj_kills_coconnInf {C C_hat : StableCat} {T : TStructure C}
    (rc : RightCompletionData T C_hat) {K : C.Obj} (hK : CoconnInf T K) :
    C_hat.IsZero (rc.R.obj K) := by
  unfold StableCat.IsZero
  have h0 : rc.adj.toLeft (C_hat.id (rc.R.obj K)) = C.zeroHom (rc.F.obj (rc.R.obj K)) K :=
    rc.F_left_orth (rc.R.obj K) K hK _
  calc
    C_hat.id (rc.R.obj K) = rc.adj.toRight (rc.adj.toLeft (C_hat.id (rc.R.obj K))) :=
      (rc.adj.right_inv _).symm
    _ = rc.adj.toRight (C.zeroHom (rc.F.obj (rc.R.obj K)) K) := by rw [h0]
    _ = C_hat.zeroHom (rc.R.obj K) (rc.R.obj K) := rc.adj.toRight_zero _ _

private theorem part2_proof :
    ∀ (C C_hat : StableCat) (T : TStructure C)
      (rc : RightCompletionData T C_hat),
      ShiftPreservesColim C →
      CompatFilteredColim T →
      (∀ (diag : Diagram C) (L : C.Obj) (cc : Cocone diag L)
        (M : C_hat.Obj) (ccM : Cocone (diag.mapFunctor rc.R) M),
        IsColimit cc → IsColimit ccM →
        ∃ (φ : C_hat.Hom M (rc.R.obj L)) (ψ : C_hat.Hom (rc.R.obj L) M),
          C_hat.comp φ ψ = C_hat.id (rc.R.obj L) ∧ C_hat.comp ψ φ = C_hat.id M) ∧
      (∀ (T_hat : TStructure C_hat),
        (∀ Z, CoconnInf T_hat Z → CoconnInf T (rc.F.obj Z)) →
        IsRightComplete T_hat) := by
  intro C C_hat T rc hSh hCompat
  constructor
  · intro diag L cc M ccM hcc hccM
    obtain ⟨K, diagK, cvK, a, b, c, hdiagK, htri⟩ := rc.colim_counit_tri diag L cc M ccM hcc hccM
    have hK : CoconnInf T K := coconnInf_allColim T hSh hCompat diagK K cvK hdiagK
    have hRK : C_hat.id (rc.R.obj K) = C_hat.zeroHom (rc.R.obj K) (rc.R.obj K) :=
      right_adj_kills_coconnInf rc hK
    have hRtri := rc.R.map_distTri htri
    obtain ⟨inv, hinv1, hinv2⟩ := C_hat.distTri_zero_iso hRtri hRK
    let u := rc.unitIso M
    refine ⟨C_hat.comp (rc.R.map a) u.hom, C_hat.comp u.inv inv, ?_, ?_⟩
    · calc
        C_hat.comp (C_hat.comp (rc.R.map a) u.hom) (C_hat.comp u.inv inv)
            = C_hat.comp (rc.R.map a) (C_hat.comp u.hom (C_hat.comp u.inv inv)) :=
              (C_hat.comp_assoc _ _ _).symm
        _ = C_hat.comp (rc.R.map a) (C_hat.comp (C_hat.comp u.hom u.inv) inv) := by
              rw [C_hat.comp_assoc u.hom u.inv inv]
        _ = C_hat.comp (rc.R.map a) (C_hat.comp (C_hat.id (rc.R.obj (rc.F.obj M))) inv) := by
              rw [u.hom_inv]
        _ = C_hat.comp (rc.R.map a) inv := by rw [C_hat.id_comp]
        _ = C_hat.id (rc.R.obj L) := hinv1
    · calc
        C_hat.comp (C_hat.comp u.inv inv) (C_hat.comp (rc.R.map a) u.hom)
            = C_hat.comp u.inv (C_hat.comp inv (C_hat.comp (rc.R.map a) u.hom)) :=
              (C_hat.comp_assoc _ _ _).symm
        _ = C_hat.comp u.inv (C_hat.comp (C_hat.comp inv (rc.R.map a)) u.hom) := by
              rw [C_hat.comp_assoc inv (rc.R.map a) u.hom]
        _ = C_hat.comp u.inv (C_hat.comp (C_hat.id (rc.R.obj (rc.F.obj M))) u.hom) := by
              rw [hinv2]
        _ = C_hat.comp u.inv u.hom := by rw [C_hat.id_comp]
        _ = C_hat.id M := u.inv_hom
  · intro T_hat hRefl Z hZ
    have hFZ : CoconnInf T (rc.F.obj Z) := hRefl Z hZ
    have hIdF : C.id (rc.F.obj Z) = C.zeroHom (rc.F.obj Z) (rc.F.obj Z) :=
      rc.F_left_orth Z (rc.F.obj Z) hFZ (C.id (rc.F.obj Z))
    have hIdRF : C_hat.id (rc.R.obj (rc.F.obj Z)) =
        C_hat.zeroHom (rc.R.obj (rc.F.obj Z)) (rc.R.obj (rc.F.obj Z)) := by
      rw [← rc.R.map_id (rc.F.obj Z), hIdF, rc.R.map_zero]
    let u := rc.unitIso Z
    unfold StableCat.IsZero
    calc
      C_hat.id Z = C_hat.comp u.inv u.hom := u.inv_hom.symm
      _ = C_hat.comp u.inv (C_hat.comp (C_hat.id (rc.R.obj (rc.F.obj Z))) u.hom) := by
            rw [C_hat.id_comp]
      _ = C_hat.comp u.inv (C_hat.comp (C_hat.zeroHom _ _) u.hom) := by rw [hIdRF]
      _ = C_hat.comp u.inv (C_hat.zeroHom _ _) := by rw [C_hat.zero_comp]
      _ = C_hat.zeroHom Z Z := C_hat.comp_zero _

/-! ## Section 3: Main Reduction Theorem for `mo-402616` (Tensor $t$-Structures) -/

private theorem adj_homZero_iff {C D : StableCat} {F : StableFunctor C D} {R : StableFunctor D C}
    (adj : StableAdjunction F R) (X : C.Obj) (Y : D.Obj) :
    D.HomZero (F.obj X) Y ↔ C.HomZero X (R.obj Y) := by
  constructor
  · intro h g
    have h1 : adj.toLeft g = D.zeroHom (F.obj X) Y := h (adj.toLeft g)
    calc
      g = adj.toRight (adj.toLeft g) := (adj.right_inv g).symm
      _ = adj.toRight (D.zeroHom (F.obj X) Y) := by rw [h1]
      _ = C.zeroHom X (R.obj Y) := adj.toRight_zero X Y
  · intro h f
    have h1 : adj.toRight f = C.zeroHom X (R.obj Y) := h (adj.toRight f)
    calc
      f = adj.toLeft (adj.toRight f) := (adj.left_inv f).symm
      _ = adj.toLeft (C.zeroHom X (R.obj Y)) := by rw [h1]
      _ = D.zeroHom (F.obj X) Y := adj.toLeft_zero X Y

private theorem isFiltered_mapFunctor {C D : StableCat} (F : StableFunctor C D)
    {diag : Diagram C} (hFilt : IsFiltered diag) : IsFiltered (diag.mapFunctor F) := by
  refine ⟨hFilt.1, hFilt.2.1, ?_⟩
  intro i j e₁ e₂
  obtain ⟨k, e, he⟩ := hFilt.2.2 e₁ e₂
  refine ⟨k, e, ?_⟩
  dsimp [Diagram.mapFunctor]
  rw [← F.map_comp, ← F.map_comp, he]

private theorem part3_proof :
    ∀ (C D CD C_hat D_hat CD_hat : StableCat)
      (T_C : TStructure C) (T_D : TStructure D) (T_CD : TStructure CD)
      (T_Chat : TStructure C_hat) (T_Dhat : TStructure D_hat) (T_CDhat : TStructure CD_hat)
      (td : TensorTStructureData C D CD C_hat D_hat CD_hat T_C T_D T_CD T_Chat T_Dhat T_CDhat),
      (∀ Y : CD.Obj, T_CD.coconn Y ↔ T_CDhat.coconn (td.R_CD.obj Y)) ∧
      (CompatFilteredColim T_CDhat → CompatFilteredColim T_CD) := by
  intro C D CD C_hat D_hat CD_hat T_C T_D T_CD T_Chat T_Dhat T_CDhat td
  have hIff : ∀ Y : CD.Obj, T_CD.coconn Y ↔ T_CDhat.coconn (td.R_CD.obj Y) := by
    intro Y
    rw [td.coconn_CD_char Y, td.coconn_CDhat_char (td.R_CD.obj Y)]
    constructor
    · intro hY ch dh hch hdh
      rw [← adj_homZero_iff td.adj_CD (td.box_hat ch dh) Y, td.F_CD_box ch dh]
      exact hY (td.F_C.obj ch) (td.F_D.obj dh) (td.F_C_pres_conn ch hch) (td.F_D_pres_conn1 dh hdh)
    · intro hRY c d hc hd
      obtain ⟨ch, hch, rfl⟩ := td.F_C_conn_surj c hc
      obtain ⟨dh, hdh, rfl⟩ := td.F_D_conn1_surj d hd
      rw [← td.F_CD_box ch dh, adj_homZero_iff td.adj_CD (td.box_hat ch dh) Y]
      exact hRY ch dh hch hdh
  refine ⟨hIff, ?_⟩
  intro hCompatHat diag L cc hFilt hColim hObj
  rw [hIff L]
  apply hCompatHat (diag.mapFunctor td.R_CD) (td.R_CD.obj L) (cc.mapFunctor td.R_CD)
    (isFiltered_mapFunctor td.R_CD hFilt)
    (td.R_CD_pres_filt diag L cc hFilt hColim)
  intro i
  exact (hIff (diag.obj i)).mp (hObj i)

/-! ## Section 4: Compact-Generator Detection of Filtered-Colimit Compatibility -/

private theorem part4_proof :
    ∀ (C_CD D : StableCat) (T_CD : TStructure C_CD) (T_D : TStructure D),
      CompactGenDetection T_CD T_D →
      CompatFilteredColim T_D →
      CompatFilteredColim T_CD := by
  intro C_CD D T_CD T_D cg hCompatD diag L cc hFilt hColim hObj
  rw [cg.detect L]
  intro g
  apply hCompatD (diag.mapFunctor (cg.ev g)) ((cg.ev g).obj L) (cc.mapFunctor (cg.ev g))
    (isFiltered_mapFunctor (cg.ev g) hFilt)
    (cg.ev_pres_filt g diag L cc hFilt hColim)
  intro i
  exact (cg.detect (diag.obj i)).mp (hObj i) g

/-! ## Section 5: Concrete Non-Right-Complete Instantiation (`GrAb × GrAb`) -/

private theorem ab_add_right_neg (A : AbGroup) (x : A.G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_zero (A : AbGroup) (x : A.G) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_cancel_left (A : AbGroup) {x y z : A.G} (h : A.add x y = A.add x z) : y = z := by
  have h1 : A.add (A.neg x) (A.add x y) = A.add (A.neg x) (A.add x z) := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem abHom_map_zero {A B : AbGroup} (f : AbHom A B) : f.fn A.zero = B.zero := by
  have h : B.add (f.fn A.zero) (f.fn A.zero) = B.add (f.fn A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, ab_add_zero]
  exact ab_cancel_left B h

private theorem part5_proof :
    (∀ X Y : GrAbPairObj, PairConn (pairUnshift X) → PairCoconn Y →
        ∀ (f : GrAbPairHom X Y) (k : Int),
          (∀ x, (f.fst.deg k).fn x = (Y.fst k).zero) ∧
          (∀ y, (f.snd.deg k).fn y = (Y.snd k).zero)) ∧
     (∀ n : Int, PairCoconn (pairShiftInt (-n) pairWitnessInf)) ∧
     (∃ x : (pairWitnessInf.snd 0).G, x ≠ (pairWitnessInf.snd 0).zero) ∧
     (∀ (I : Type) (D : I → GrAbQuadObj) (L : GrAbQuadObj)
        (ι : ∀ i k, AbHom ((D i).c11 k) (L.c11 k)),
        IsSurjColimQuad D L ι → (∀ i, QuadCoconn (D i)) → QuadCoconn L) ∧
     (∀ X : GrAbPairObj, PairCoconn (pairRightComp X) ↔ PairCoconn X) ∧
     (∀ (X : ZGrAbObj) (Y : ZGrAbObj) (Z : ZGrAbObj)
        (f : ZGrAbHom X Y) (g : ZGrAbHom Y Z) (h : ZGrAbHom Z (fun k => X (k - 1))),
        ZGrAbSplitTri f g h → ZGrAbCoconn X → ZGrAbCoconn Z → ZGrAbCoconn Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y hX hY f k
    constructor
    · intro x
      by_cases hk : k > 0
      · exact hY k hk ((f.fst.deg k).fn x)
      · have hlt : k - 1 < 0 := by omega
        have h1 : (k - 1) + 1 = k := by omega
        have hx0 : x = (X.fst k).zero := by
          have h0 := hX.1 (k - 1) hlt
          dsimp [pairUnshift] at h0
          rw [h1] at h0
          exact h0 x
        rw [hx0, abHom_map_zero]
    · intro y
      have h1 : (k - 1) + 1 = k := by omega
      have hy0 : y = (X.snd k).zero := by
        have h0 := hX.2 (k - 1)
        dsimp [pairUnshift] at h0
        rw [h1] at h0
        exact h0 y
      rw [hy0, abHom_map_zero]
  · intro _ _ _ x
    exact PUnit.ext x PUnit.unit
  · refine ⟨(1 : Int), ?_⟩
    show (1 : Int) ≠ 0
    decide
  · intro I D L ι hSurj hD k hk x
    obtain ⟨i, a, ha⟩ := hSurj k x
    have ha0 : a = ((D i).c11 k).zero := hD i k hk a
    rw [← ha, ha0, abHom_map_zero]
  · intro X
    exact Iff.rfl
  · intro X Y Z f g h htri hX hZ k hk y
    obtain ⟨_, _, r, s, _, _, hsplit⟩ := htri
    have hr0 : (r.deg k).fn y = (X k).zero := hX k hk _
    have hg0 : (g.deg k).fn y = (Z k).zero := hZ k hk _
    calc
      y = (Y k).add ((f.deg k).fn ((r.deg k).fn y)) ((s.deg k).fn ((g.deg k).fn y)) :=
        (hsplit k y).symm
      _ = (Y k).add ((f.deg k).fn (X k).zero) ((s.deg k).fn (Z k).zero) := by rw [hr0, hg0]
      _ = (Y k).add (Y k).zero (Y k).zero := by rw [abHom_map_zero, abHom_map_zero]
      _ = (Y k).zero := (Y k).zero_add _

/-! ## Section 6: Sharpness Counterexample (Divisible / Reduced Torsion Pair & Constructive `ℚ`) -/

private theorem abHom_nsmul {A B : AbGroup} (f : AbHom A B) :
    ∀ (n : Nat) (x : A.G), f.fn (A.nsmul n x) = B.nsmul n (f.fn x)
  | 0, _ => abHom_map_zero f
  | n + 1, x => by
    simp only [AbGroup.nsmul, f.map_add, abHom_nsmul f n x]

private theorem abHom_neg {A B : AbGroup} (f : AbHom A B) (x : A.G) :
    f.fn (A.neg x) = B.neg (f.fn x) := by
  have h : B.add (f.fn x) (f.fn (A.neg x)) = B.add (f.fn x) (B.neg (f.fn x)) := by
    rw [← f.map_add, ab_add_right_neg, abHom_map_zero, ab_add_right_neg]
  exact ab_cancel_left B h

private theorem ab_nsmul_add (A : AbGroup) :
    ∀ (n : Nat) (x y : A.G), A.nsmul n (A.add x y) = A.add (A.nsmul n x) (A.nsmul n y)
  | 0, _, _ => (A.zero_add A.zero).symm
  | n + 1, x, y => by
    simp only [AbGroup.nsmul, ab_nsmul_add A n x y]
    rw [A.add_assoc, ← A.add_assoc (A.nsmul n y) x y, A.add_comm (A.nsmul n y) x,
        A.add_assoc x (A.nsmul n y) y, ← A.add_assoc (A.nsmul n x) x]

private theorem ab_nsmul_int : ∀ (n : Nat) (y : Int), abInt.nsmul n y = Int.ofNat n * y
  | 0, y => by simp [AbGroup.nsmul, abInt]
  | n + 1, y => by
    change abInt.add (abInt.nsmul n y) y = Int.ofNat (n + 1) * y
    rw [ab_nsmul_int n y]
    have h : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    rw [h, Int.add_mul, Int.one_mul]
    rfl

private theorem div_hom_red_zero {A B : AbGroup} (hA : IsDivisible A) (hB : IsReduced B)
    (f : AbHom A B) (x : A.G) : f.fn x = B.zero := by
  let S : DivSubgroup B :=
    { mem := fun b => ∃ a : A.G, f.fn a = b
      mem_zero := ⟨A.zero, abHom_map_zero f⟩
      mem_add := fun ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ => ⟨A.add a₁ a₂, by rw [f.map_add, ha₁, ha₂]⟩
      mem_neg := fun ⟨a, ha⟩ => ⟨A.neg a, by rw [abHom_neg, ha]⟩
      div := fun ⟨a, ha⟩ n hn => by
        obtain ⟨a', ha'⟩ := hA a n hn
        exact ⟨f.fn a', ⟨a', rfl⟩, by rw [← abHom_nsmul, ha', ha]⟩ }
  exact hB S (f.fn x) ⟨x, rfl⟩

private theorem divRed_orth :
    ∀ A B : ZGrAbObj,
      DivRedConn (fun k => A (k + 1)) → DivRedCoconn B →
      ∀ (f : ZGrAbHom A B) (k : Int) (x : (A k).G), (f.deg k).fn x = (B k).zero := by
  intro A B hA hB f k x
  by_cases hgt : k > 1
  · exact hB.1 k hgt ((f.deg k).fn x)
  · by_cases heq : k = 1
    · subst heq
      have hdiv : IsDivisible (A 1) := by
        have h0 := hA.2
        simpa using h0
      exact div_hom_red_zero hdiv hB.2 (f.deg 1) x
    · have hlt : k - 1 < 0 := by omega
      have h1 : (k - 1) + 1 = k := by omega
      have hx0 : x = (A k).zero := by
        have h0 := hA.1 (k - 1) hlt
        dsimp at h0
        rw [h1] at h0
        exact h0 x
      rw [hx0, abHom_map_zero]

private theorem div_closed_ext :
    ∀ (A B C : AbGroup) (i : AbHom A B) (p : AbHom B C),
      (∀ b, p.fn b = C.zero → ∃ a, i.fn a = b) →
      (∀ c, ∃ b, p.fn b = c) →
      IsDivisible A → IsDivisible C → IsDivisible B := by
  intro A B C i p hexact hsurj hA hC b n hn
  obtain ⟨c', hc'⟩ := hC (p.fn b) n hn
  obtain ⟨b', hb'⟩ := hsurj c'
  have hker : p.fn (B.add b (B.neg (B.nsmul n b'))) = C.zero := by
    rw [p.map_add, abHom_neg, abHom_nsmul, hb', hc', ab_add_right_neg]
  obtain ⟨a, ha⟩ := hexact _ hker
  obtain ⟨a', ha'⟩ := hA a n hn
  refine ⟨B.add b' (i.fn a'), ?_⟩
  rw [ab_nsmul_add, ← abHom_nsmul, ha', ha]
  calc
    B.add (B.nsmul n b') (B.add b (B.neg (B.nsmul n b')))
        = B.add (B.nsmul n b') (B.add (B.neg (B.nsmul n b')) b) := by rw [B.add_comm b]
    _ = B.add (B.add (B.nsmul n b') (B.neg (B.nsmul n b'))) b := (B.add_assoc _ _ _).symm
    _ = B.add B.zero b := by rw [ab_add_right_neg]
    _ = b := B.zero_add b

private theorem abInt_isReduced : IsReduced abInt := by
  intro S x hx
  let n : Nat := x.natAbs + 1
  have hn : n > 0 := Nat.succ_pos x.natAbs
  obtain ⟨y, _, hy⟩ := S.div hx n hn
  let y' : Int := y
  have hy' : Int.ofNat n * y' = x := by rw [← ab_nsmul_int n y']; exact hy
  have habs : (Int.ofNat n * y').natAbs = x.natAbs := congrArg Int.natAbs hy'
  rw [Int.natAbs_mul] at habs
  change n * y'.natAbs = Int.natAbs x at habs
  have hy0 : y'.natAbs = 0 := by
    cases hyn : y'.natAbs with
    | zero => rfl
    | succ k =>
      rw [hyn] at habs
      have hge : n * (k + 1) ≥ n := Nat.le_mul_of_pos_right n (Nat.succ_pos k)
      have hlt : Int.natAbs x < n := Nat.lt_succ_self (Int.natAbs x)
      omega
  have hy_eq : y' = 0 := Int.natAbs_eq_zero.mp hy0
  rw [← hy', hy_eq, Int.mul_zero]
  rfl

private theorem zGrIntAt1_coconn : DivRedCoconn (zGrIntAt 1) := by
  constructor
  · intro k hk x
    have hne : k ≠ 1 := by omega
    have hx : ∀ z : (if k = 1 then abInt else abZero).G, z = (if k = 1 then abInt else abZero).zero := by
      rw [if_neg hne]
      intro z
      exact PUnit.ext z PUnit.unit
    exact hx x
  · unfold zGrIntAt
    simp only [ite_true]
    exact abInt_isReduced

/-! ### Constructive `ℚ` (`abRat`) and Colimit of `ℤ →[·2] ℤ →[·3] ⋯` -/

private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem ofNat_ne_zero {n : Nat} (h : n > 0) : Int.ofNat n ≠ 0 := by
  intro h0
  cases h0
  exact Nat.lt_irrefl 0 h

private theorem qRel_trans {p q r : QPair} (h₁ : QRel p q) (h₂ : QRel q r) : QRel p r := by
  unfold QRel at h₁ h₂ ⊢
  have hq0 : Int.ofNat q.2.val ≠ 0 := ofNat_ne_zero q.2.property
  have hmul : (p.1 * Int.ofNat r.2.val) * Int.ofNat q.2.val =
      (r.1 * Int.ofNat p.2.val) * Int.ofNat q.2.val := by
    calc
      p.1 * Int.ofNat r.2.val * Int.ofNat q.2.val
          = (p.1 * Int.ofNat q.2.val) * Int.ofNat r.2.val := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat r.2.val), ← Int.mul_assoc]
      _ = (q.1 * Int.ofNat p.2.val) * Int.ofNat r.2.val := by rw [h₁]
      _ = (q.1 * Int.ofNat r.2.val) * Int.ofNat p.2.val := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.2.val), ← Int.mul_assoc]
      _ = (r.1 * Int.ofNat q.2.val) * Int.ofNat p.2.val := by rw [h₂]
      _ = r.1 * Int.ofNat p.2.val * Int.ofNat q.2.val := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.2.val), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hq0 hmul

private theorem qRel_add_left {p₁ p₂ : QPair} (q : QPair) (h : QRel p₁ p₂) :
    QRel (qPairAdd p₁ q) (qPairAdd p₂ q) := by
  unfold QRel at h ⊢
  unfold qPairAdd
  simp only [ofNat_mul]
  rw [Int.add_mul, Int.add_mul]
  congr 1
  · simp only [Int.mul_assoc]
    rw [int_mul_left_comm (Int.ofNat q.2.val) (Int.ofNat p₂.2.val),
        ← Int.mul_assoc p₁.1 (Int.ofNat p₂.2.val), h,
        Int.mul_assoc p₂.1 (Int.ofNat p₁.2.val),
        int_mul_left_comm (Int.ofNat p₁.2.val) (Int.ofNat q.2.val)]
  · simp only [Int.mul_assoc]
    rw [int_mul_left_comm (Int.ofNat p₁.2.val) (Int.ofNat p₂.2.val)]

private theorem qRel_add_right (p : QPair) {q₁ q₂ : QPair} (h : QRel q₁ q₂) :
    QRel (qPairAdd p q₁) (qPairAdd p q₂) := by
  have hcomm1 : QRel (qPairAdd p q₁) (qPairAdd q₁ p) := by
    unfold QRel qPairAdd
    simp only [ofNat_mul, Int.add_comm, Int.mul_comm]
  have hcomm2 : QRel (qPairAdd q₂ p) (qPairAdd p q₂) := by
    unfold QRel qPairAdd
    simp only [ofNat_mul, Int.add_comm, Int.mul_comm]
  exact qRel_trans hcomm1 (qRel_trans (qRel_add_left p h) hcomm2)

private theorem qRel_neg {p₁ p₂ : QPair} (h : QRel p₁ p₂) :
    QRel (qPairNeg p₁) (qPairNeg p₂) := by
  unfold QRel at h ⊢
  unfold qPairNeg
  rw [Int.neg_mul, Int.neg_mul, h]

private def qAdd (x y : QCarrier) : QCarrier :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk QRel (qPairAdd p q))
      (fun _ _ h => Quot.sound (qRel_add_right p h)) y)
    (fun p₁ p₂ h => by
      induction y using Quot.ind with | _ q => exact Quot.sound (qRel_add_left q h))
    x

private def qNeg (x : QCarrier) : QCarrier :=
  Quot.lift (fun p => Quot.mk QRel (qPairNeg p))
    (fun _ _ h => Quot.sound (qRel_neg h)) x

private def qZero : QCarrier := Quot.mk QRel qPairZero

private def abRatImpl : AbGroup where
  G := QCarrier
  zero := qZero
  add := qAdd
  neg := qNeg
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    apply Quot.sound
    unfold QRel qPairAdd
    simp only [ofNat_mul, Int.add_mul, Int.mul_assoc, Int.add_assoc]
    have h1 : p.1 * (Int.ofNat q.2.val * (Int.ofNat r.2.val * (Int.ofNat p.2.val * (Int.ofNat q.2.val * Int.ofNat r.2.val)))) =
        p.1 * (Int.ofNat q.2.val * (Int.ofNat r.2.val * (Int.ofNat p.2.val * (Int.ofNat q.2.val * Int.ofNat r.2.val)))) := rfl
    have h2 : q.1 * (Int.ofNat p.2.val * (Int.ofNat r.2.val * (Int.ofNat p.2.val * (Int.ofNat q.2.val * Int.ofNat r.2.val)))) =
        q.1 * (Int.ofNat r.2.val * (Int.ofNat p.2.val * (Int.ofNat p.2.val * (Int.ofNat q.2.val * Int.ofNat r.2.val)))) := by
      rw [int_mul_left_comm (Int.ofNat p.2.val) (Int.ofNat r.2.val)]
    have h3 : r.1 * (Int.ofNat p.2.val * (Int.ofNat q.2.val * (Int.ofNat p.2.val * (Int.ofNat q.2.val * Int.ofNat r.2.val)))) =
        r.1 * (Int.ofNat q.2.val * (Int.ofNat p.2.val * (Int.ofNat p.2.val * (Int.ofNat q.2.val * Int.ofNat r.2.val)))) := by
      rw [int_mul_left_comm (Int.ofNat p.2.val) (Int.ofNat q.2.val)]
    rw [h1, h2, h3]
  zero_add := fun x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound
    unfold QRel qPairAdd qPairZero
    simp only [Int.zero_mul, Int.zero_add, ofNat_mul, Int.mul_assoc]
  add_comm := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound
    unfold QRel qPairAdd
    simp only [ofNat_mul, Int.add_comm, Int.mul_comm]
  add_left_neg := fun x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound
    unfold QRel qPairAdd qPairNeg qPairZero
    simp only [Int.neg_mul, Int.add_left_neg, Int.zero_mul]

private theorem abRat_nsmul_mk : ∀ (n : Nat) (p : QPair),
    abRatImpl.nsmul n (Quot.mk QRel p) = Quot.mk QRel (Int.ofNat n * p.1, p.2)
  | 0, p => by
    apply Quot.sound
    unfold QRel qPairZero
    change 0 * Int.ofNat p.2.val = (0 * p.1) * 1
    simp only [Int.zero_mul]
  | n + 1, p => by
    simp only [AbGroup.nsmul, abRat_nsmul_mk n p]
    change qAdd (Quot.mk QRel (Int.ofNat n * p.1, p.2)) (Quot.mk QRel p) = _
    apply Quot.sound
    unfold QRel qPairAdd
    simp only [ofNat_mul]
    have h1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    rw [h1]
    change (Int.ofNat n * p.1 * Int.ofNat p.2.val + p.1 * Int.ofNat p.2.val) * Int.ofNat p.2.val =
      (Int.ofNat n + 1) * p.1 * (Int.ofNat p.2.val * Int.ofNat p.2.val)
    rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.add_mul]
    simp only [Int.mul_assoc]

private theorem abRat_isDivisible : IsDivisible abRatImpl := by
  intro x n hn
  induction x using Quot.ind with | _ p =>
  let q : QPair := (p.1, ⟨n * p.2.val, Nat.mul_pos hn p.2.property⟩)
  refine ⟨Quot.mk QRel q, ?_⟩
  rw [abRat_nsmul_mk n q]
  apply Quot.sound
  unfold QRel
  simp only [q, ofNat_mul]
  rw [Int.mul_comm (Int.ofNat n) p.1, Int.mul_assoc]

private theorem abRat_one_ne_zero : Quot.mk QRel qPairOne ≠ abRatImpl.zero := by
  intro h
  let isZeroQ : QCarrier → Prop :=
    Quot.lift (fun p => p.1 = 0) (fun p q hrel => by
      unfold QRel at hrel
      have hp0 : Int.ofNat p.2.val ≠ 0 := ofNat_ne_zero p.2.property
      have hq0 : Int.ofNat q.2.val ≠ 0 := ofNat_ne_zero q.2.property
      apply propext
      constructor
      · intro hp1
        rw [hp1, Int.zero_mul] at hrel
        have h' : q.1 * Int.ofNat p.2.val = 0 * Int.ofNat p.2.val := by rw [← hrel, Int.zero_mul]
        exact Int.eq_of_mul_eq_mul_right hp0 h'
      · intro hq1
        rw [hq1, Int.zero_mul] at hrel
        have h' : p.1 * Int.ofNat q.2.val = 0 * Int.ofNat q.2.val := by rw [hrel, Int.zero_mul]
        exact Int.eq_of_mul_eq_mul_right hq0 h')
  have h0 : isZeroQ abRatImpl.zero := rfl
  have h1 : isZeroQ (Quot.mk QRel qPairOne) := h ▸ h0
  exact absurd h1 (by decide)

private theorem abRat_not_reduced : ¬ IsReduced abRatImpl := by
  intro hRed
  let S : DivSubgroup abRatImpl :=
    { mem := fun _ => True
      mem_zero := trivial
      mem_add := fun _ _ => trivial
      mem_neg := fun _ => trivial
      div := fun _ n hn => by
        obtain ⟨y, hy⟩ := abRat_isDivisible _ n hn
        exact ⟨y, trivial, hy⟩ }
  exact abRat_one_ne_zero (hRed S (Quot.mk QRel qPairOne) trivial)

private theorem factLeg_comm (n : Nat) (a : Int) :
    factLeg (n + 1) ((factTransition n).fn a) = factLeg n a := by
  unfold factLeg factTransition
  apply Quot.sound
  change (Int.ofNat (n + 1) * a) * Int.ofNat (natFactSub n).val =
    a * Int.ofNat ((n + 1) * (natFactSub n).val)
  rw [ofNat_mul, Int.mul_comm (Int.ofNat (n + 1)) a, Int.mul_assoc,
      Int.mul_comm (Int.ofNat (n + 1)) (Int.ofNat (natFactSub n).val)]

private def factRatio : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => (n + k + 1) * factRatio n k

private theorem natFactSub_add : ∀ (n k : Nat),
    (natFactSub (n + k)).val = factRatio n k * (natFactSub n).val
  | _, 0 => by simp [factRatio]
  | n, k + 1 => by
    have h1 : n + (k + 1) = (n + k) + 1 := by omega
    rw [h1]
    simp only [natFactSub, factRatio, natFactSub_add n k, Nat.mul_assoc]

private theorem cocone_step {Y : AbGroup} (f : Nat → AbHom abInt Y)
    (hcomm : ∀ n a, (f (n + 1)).fn ((factTransition n).fn a) = (f n).fn a) :
    ∀ (n k : Nat) (a : Int), (f (n + k)).fn (Int.ofNat (factRatio n k) * a) = (f n).fn a
  | n, 0, a => by simp [factRatio]
  | n, k + 1, a => by
    have h1 : n + (k + 1) = (n + k) + 1 := by omega
    rw [h1]
    have hmul : Int.ofNat (factRatio n (k + 1)) * a =
        (factTransition (n + k)).fn (Int.ofNat (factRatio n k) * a) := by
      change Int.ofNat ((n + k + 1) * factRatio n k) * a =
        Int.ofNat (n + k + 1) * (Int.ofNat (factRatio n k) * a)
      rw [ofNat_mul, Int.mul_assoc]
    rw [hmul]
    exact (hcomm (n + k) (Int.ofNat (factRatio n k) * a)).trans (cocone_step f hcomm n k a)

private theorem fact_colimit_univ (Y : AbGroup) (f : Nat → AbHom abInt Y)
    (hcomm : ∀ n a, (f (n + 1)).fn ((factTransition n).fn a) = (f n).fn a) :
    ∃ u : QCarrier → Y.G,
      (∀ n a, u (factLeg n a) = (f n).fn a) ∧
      (∀ u' : QCarrier → Y.G,
        (∀ n a, u' (factLeg n a) = (f n).fn a) → ∀ q, u' q = u q) := by
  let uPair : QPair → Y.G :=
    fun p => (f p.2.val).fn (p.1 * Int.ofNat (natFactSub (p.2.val - 1)).val)
  have huRel : ∀ p q : QPair, QRel p q → uPair p = uPair q := by
    intro p q hrel
    let N := Nat.max p.2.val q.2.val
    have hpN : p.2.val ≤ N := Nat.le_max_left _ _
    have hqN : q.2.val ≤ N := Nat.le_max_right _ _
    let kp := N - p.2.val
    let kq := N - q.2.val
    have hpk : p.2.val + kp = N := Nat.add_sub_of_le hpN
    have hqk : q.2.val + kq = N := Nat.add_sub_of_le hqN
    have hp_step : uPair p = (f N).fn (Int.ofNat (factRatio p.2.val kp) * (p.1 * Int.ofNat (natFactSub (p.2.val - 1)).val)) := by
      rw [← hpk]
      exact (cocone_step f hcomm p.2.val kp _).symm
    have hq_step : uPair q = (f N).fn (Int.ofNat (factRatio q.2.val kq) * (q.1 * Int.ofNat (natFactSub (q.2.val - 1)).val)) := by
      rw [← hqk]
      exact (cocone_step f hcomm q.2.val kq _).symm
    rw [hp_step, hq_step]
    congr 1
    have hp_fact : p.2.val * (natFactSub (p.2.val - 1)).val = (natFactSub p.2.val).val := by
      cases hd : p.2.val with
      | zero => exact absurd hd (Nat.ne_of_gt p.2.property)
      | succ m => rfl
    have hq_fact : q.2.val * (natFactSub (q.2.val - 1)).val = (natFactSub q.2.val).val := by
      cases hd : q.2.val with
      | zero => exact absurd hd (Nat.ne_of_gt q.2.property)
      | succ m => rfl
    have hN_p : factRatio p.2.val kp * (natFactSub p.2.val).val = (natFactSub N).val := by
      rw [← natFactSub_add p.2.val kp, hpk]
    have hN_q : factRatio q.2.val kq * (natFactSub q.2.val).val = (natFactSub N).val := by
      rw [← natFactSub_add q.2.val kq, hqk]
    have hpd0 : Int.ofNat p.2.val ≠ 0 := ofNat_ne_zero p.2.property
    have hqd0 : Int.ofNat q.2.val ≠ 0 := ofNat_ne_zero q.2.property
    have hpq0 : Int.ofNat p.2.val * Int.ofNat q.2.val ≠ 0 := Int.mul_ne_zero hpd0 hqd0
    apply Int.eq_of_mul_eq_mul_right hpq0
    have h1 : Int.ofNat (factRatio p.2.val kp) * (p.1 * Int.ofNat (natFactSub (p.2.val - 1)).val) *
        (Int.ofNat p.2.val * Int.ofNat q.2.val) =
        (p.1 * Int.ofNat q.2.val) * Int.ofNat (natFactSub N).val := by
      rw [← hN_p, ← hp_fact, ofNat_mul, ofNat_mul]
      simp only [Int.mul_assoc]
      rw [int_mul_left_comm (Int.ofNat (factRatio p.2.val kp)) p.1]
      congr 1
      rw [int_mul_left_comm (Int.ofNat (natFactSub (p.2.val - 1)).val) (Int.ofNat p.2.val),
          Int.mul_comm (Int.ofNat (natFactSub (p.2.val - 1)).val) (Int.ofNat q.2.val),
          int_mul_left_comm (Int.ofNat p.2.val) (Int.ofNat q.2.val),
          int_mul_left_comm (Int.ofNat (factRatio p.2.val kp)) (Int.ofNat q.2.val)]
    have h2 : Int.ofNat (factRatio q.2.val kq) * (q.1 * Int.ofNat (natFactSub (q.2.val - 1)).val) *
        (Int.ofNat p.2.val * Int.ofNat q.2.val) =
        (q.1 * Int.ofNat p.2.val) * Int.ofNat (natFactSub N).val := by
      rw [← hN_q, ← hq_fact, ofNat_mul, ofNat_mul]
      simp only [Int.mul_assoc]
      rw [int_mul_left_comm (Int.ofNat (factRatio q.2.val kq)) q.1]
      congr 1
      rw [int_mul_left_comm (Int.ofNat (natFactSub (q.2.val - 1)).val) (Int.ofNat p.2.val),
          int_mul_left_comm (Int.ofNat (factRatio q.2.val kq)) (Int.ofNat p.2.val)]
      congr 1
      rw [Int.mul_comm (Int.ofNat (natFactSub (q.2.val - 1)).val) (Int.ofNat q.2.val)]
    rw [h1, h2]
    unfold QRel at hrel
    rw [hrel]
  let u : QCarrier → Y.G := Quot.lift uPair huRel
  have hu_leg : ∀ n a, u (factLeg n a) = (f n).fn a := by
    intro n a
    have hn_le : n ≤ (natFactSub n).val := by
      cases n with
      | zero => exact Nat.zero_le _
      | succ m =>
        have hpos := (natFactSub m).property
        exact Nat.le_mul_of_pos_right (m + 1) hpos
    let k := (natFactSub n).val - n
    have hnk : n + k = (natFactSub n).val := Nat.add_sub_of_le hn_le
    have hstep : (f (natFactSub n).val).fn (Int.ofNat (factRatio n k) * a) = (f n).fn a := by
      rw [← hnk]
      exact cocone_step f hcomm n k a
    change (f (natFactSub n).val).fn (a * Int.ofNat (natFactSub ((natFactSub n).val - 1)).val) = (f n).fn a
    rw [← hstep]
    congr 1
    have hfact_eq : (natFactSub n).val * (natFactSub ((natFactSub n).val - 1)).val =
        (natFactSub (natFactSub n).val).val := by
      cases hd : (natFactSub n).val with
      | zero => exact absurd hd (Nat.ne_of_gt (natFactSub n).property)
      | succ m => rfl
    have hratio_eq : factRatio n k * (natFactSub n).val = (natFactSub (natFactSub n).val).val := by
      rw [← natFactSub_add n k, hnk]
    have hval_eq : (natFactSub ((natFactSub n).val - 1)).val = factRatio n k := by
      have hpos : (natFactSub n).val > 0 := (natFactSub n).property
      have hm : (natFactSub n).val * (natFactSub ((natFactSub n).val - 1)).val =
          (natFactSub n).val * factRatio n k := by
        rw [hfact_eq, ← hratio_eq, Nat.mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hpos hm
    rw [hval_eq, Int.mul_comm]
  refine ⟨u, hu_leg, ?_⟩
  intro u' hu' q
  induction q using Quot.ind with | _ p =>
  have hrel_p : QRel p (p.1 * Int.ofNat (natFactSub (p.2.val - 1)).val, natFactSub p.2.val) := by
    unfold QRel
    have hp_fact : p.2.val * (natFactSub (p.2.val - 1)).val = (natFactSub p.2.val).val := by
      cases hd : p.2.val with
      | zero => exact absurd hd (Nat.ne_of_gt p.2.property)
      | succ m => rfl
    rw [← hp_fact, ofNat_mul, Int.mul_assoc, Int.mul_comm (Int.ofNat p.2.val)]
  have hmk : Quot.mk QRel p = factLeg p.2.val (p.1 * Int.ofNat (natFactSub (p.2.val - 1)).val) :=
    Quot.sound hrel_p
  rw [hmk, hu', hu_leg]

private theorem part6_proof :
    (∀ A B : ZGrAbObj,
        DivRedConn (fun k => A (k + 1)) → DivRedCoconn B →
        ∀ (f : ZGrAbHom A B) (k : Int) (x : (A k).G), (f.deg k).fn x = (B k).zero) ∧
     (∀ (A B C : AbGroup) (i : AbHom A B) (p : AbHom B C),
        (∀ b, p.fn b = C.zero → ∃ a, i.fn a = b) →
        (∀ c, ∃ b, p.fn b = c) →
        IsDivisible A → IsDivisible C → IsDivisible B) ∧
     IsReduced abInt ∧
     DivRedCoconn (zGrIntAt 1) ∧
     (∃ abRat : AbGroup,
        ∃ hG : abRat.G = QCarrier,
        cast hG abRat.zero = Quot.mk QRel qPairZero ∧
        (∀ p q : QPair,
          cast hG (abRat.add (cast hG.symm (Quot.mk QRel p)) (cast hG.symm (Quot.mk QRel q))) =
            Quot.mk QRel (qPairAdd p q)) ∧
        (∀ p : QPair,
          cast hG (abRat.neg (cast hG.symm (Quot.mk QRel p))) = Quot.mk QRel (qPairNeg p)) ∧
        IsDivisible abRat ∧
        ¬ IsReduced abRat ∧
        Quot.mk QRel qPairOne ≠ cast hG abRat.zero ∧
        (∀ n a, factLeg (n + 1) ((factTransition n).fn a) = factLeg n a) ∧
        (∀ (Y : AbGroup) (f : Nat → AbHom abInt Y),
          (∀ n a, (f (n + 1)).fn ((factTransition n).fn a) = (f n).fn a) →
          ∃ u : QCarrier → Y.G,
            (∀ n a, u (factLeg n a) = (f n).fn a) ∧
            (∀ u' : QCarrier → Y.G,
              (∀ n a, u' (factLeg n a) = (f n).fn a) → ∀ q, u' q = u q))) := by
  refine ⟨divRed_orth, div_closed_ext, abInt_isReduced, zGrIntAt1_coconn, ?_⟩
  exact ⟨abRatImpl, rfl, rfl, fun _ _ => rfl, fun _ => rfl,
    abRat_isDivisible, abRat_not_reduced, abRat_one_ne_zero, factLeg_comm, fact_colimit_univ⟩

end OMA.P_mo_402616

theorem OMA.solution : type_of% @OMA.S_mo_402616.main :=
  ⟨OMA.P_mo_402616.part1_proof,
   OMA.P_mo_402616.part2_proof,
   OMA.P_mo_402616.part3_proof,
   OMA.P_mo_402616.part4_proof,
   OMA.P_mo_402616.part5_proof,
   OMA.P_mo_402616.part6_proof⟩
