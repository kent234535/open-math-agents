import OMAStatements.S_mo_309530

/-!
# Proof of MathOverflow 309530: Compact Objects in the Homotopy Category of Diagram Spectra

First-principles proof (zero `sorry`, zero dead code) of all four parts of `OMA.S_mo_309530.main`.
-/

namespace OMA.P_mo_309530

open OMA.S_mo_309530

/-! ## Section 1: Abelian Groups, Direct Sums, and Additive Category Algebra -/

private theorem ab_add_zero (G : AbGrp) (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

private theorem ab_neg_add (G : AbGrp) (x : G.Carrier) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, ab_add_zero]
  have h2 := congrArg (fun t => B.add t (B.neg (f.toFun A.zero))) h1
  rw [B.add_assoc, B.add_neg, ab_add_zero, B.add_neg] at h2
  exact h2

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero
  rw [G.zero_add] at h
  exact h

private theorem ab_sub_eq_zero (G : AbGrp) {x y : G.Carrier}
    (h : G.add x (G.neg y) = G.zero) : x = y := by
  have h2 := congrArg (fun t => G.add t y) h
  rw [G.add_assoc, ab_neg_add, ab_add_zero, G.zero_add] at h2
  exact h2

private theorem ab_hom_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun x) (f.toFun (A.neg x)) = B.zero := by
    rw [← f.map_add, A.add_neg, ab_hom_zero]
  have h2 := congrArg (fun t => B.add (B.neg (f.toFun x)) t) h1
  rw [← B.add_assoc, ab_neg_add, B.zero_add, ab_add_zero] at h2
  exact h2

private theorem comp_zero_left (C : AddCatWithCoprod) {X Y Z : C.Obj}
    (f : (C.Hom X Y).Carrier) :
    C.comp (C.Hom Y Z).zero f = (C.Hom X Z).zero :=
  ab_hom_zero ⟨fun g => C.comp g f, fun g1 g2 => C.comp_add_left g1 g2 f⟩

private theorem comp_zero_right (C : AddCatWithCoprod) {X Y Z : C.Obj}
    (g : (C.Hom Y Z).Carrier) :
    C.comp g (C.Hom X Y).zero = (C.Hom X Z).zero :=
  ab_hom_zero ⟨fun f => C.comp g f, fun f1 f2 => C.comp_add_right g f1 f2⟩

private theorem abDSEval_append {I : Type} (decI : DecidableEq I) (A : I → AbGrp)
    (L1 L2 : List (Sigma fun i : I => (A i).Carrier)) (j : I) :
    abDSEval decI A (L1 ++ L2) j = (A j).add (abDSEval decI A L1 j) (abDSEval decI A L2 j) := by
  induction L1 with
  | nil => dsimp only [List.nil_append, abDSEval]; exact ((A j).zero_add _).symm
  | cons hd tl ih =>
    rcases hd with ⟨i, x⟩
    dsimp only [List.cons_append, abDSEval]
    cases decI i j with
    | isTrue h => rw [ih, (A j).add_assoc]
    | isFalse _ => exact ih

private theorem abDSDesc_add {I : Type} (decI : DecidableEq I) {A : I → AbGrp} {B : AbGrp}
    (u : ∀ i : I, AbHom (A i) B) (a b : (abDirectSum decI A).Carrier) :
    abDSDesc decI u ((abDirectSum decI A).add a b) =
    B.add (abDSDesc decI u a) (abDSDesc decI u b) :=
  Quot.inductionOn a fun L1 => Quot.inductionOn b fun L2 => by
    change abDSDescRaw u (L1 ++ L2) = B.add (abDSDescRaw u L1) (abDSDescRaw u L2)
    induction L1 with
    | nil => exact (B.zero_add _).symm
    | cons hd tl ih => dsimp only [List.cons_append, abDSDescRaw]; rw [ih, B.add_assoc]

private theorem abDSDesc_neg {I : Type} (decI : DecidableEq I) {A : I → AbGrp} {B : AbGrp}
    (u : ∀ i : I, AbHom (A i) B) (a : (abDirectSum decI A).Carrier) :
    abDSDesc decI u ((abDirectSum decI A).neg a) = B.neg (abDSDesc decI u a) :=
  ab_hom_neg (A := abDirectSum decI A) (B := B)
    { toFun := abDSDesc decI u, map_add := abDSDesc_add decI u } a

private def abDSCoord {I : Type} (decI : DecidableEq I) (A : I → AbGrp) (j : I) :
    (abDirectSum decI A).Carrier → (A j).Carrier :=
  Quot.lift (fun L => abDSEval decI A L j) (fun _ _ h => h j)

private def abDSMapEntry {I : Type} {A B : I → AbGrp} (φ : ∀ i : I, AbHom (A i) (B i))
    (p : Sigma fun i : I => (A i).Carrier) : Sigma fun i : I => (B i).Carrier :=
  ⟨p.1, (φ p.1).toFun p.2⟩

private theorem abDSEval_map {I : Type} (decI : DecidableEq I) {A B : I → AbGrp}
    (φ : ∀ i : I, AbHom (A i) (B i)) (L : List (Sigma fun i : I => (A i).Carrier)) (j : I) :
    abDSEval decI B (L.map (abDSMapEntry φ)) j = (φ j).toFun (abDSEval decI A L j) := by
  induction L with
  | nil => dsimp only [List.map, abDSEval]; exact (ab_hom_zero (φ j)).symm
  | cons hd tl ih =>
    rcases hd with ⟨i, x⟩
    dsimp only [List.map, abDSMapEntry, abDSEval]
    cases decI i j with
    | isTrue h => subst h; dsimp only; rw [ih, (φ i).map_add]
    | isFalse _ => exact ih

private def abDSMap {I : Type} (decI : DecidableEq I) {A B : I → AbGrp}
    (φ : ∀ i : I, AbHom (A i) (B i)) :
    (abDirectSum decI A).Carrier → (abDirectSum decI B).Carrier :=
  Quot.lift (fun L => Quot.mk (abDSRel decI B) (L.map (abDSMapEntry φ)))
    (fun _ _ h => Quot.sound fun j => by rw [abDSEval_map, abDSEval_map, h j])

private theorem abDSMap_comp {I : Type} (decI : DecidableEq I) {A B D : I → AbGrp}
    (ψ : ∀ i : I, AbHom (B i) (D i)) (φ : ∀ i : I, AbHom (A i) (B i))
    (a : (abDirectSum decI A).Carrier) :
    abDSMap decI ψ (abDSMap decI φ a) =
    abDSMap decI (fun i =>
      { toFun := fun x => (ψ i).toFun ((φ i).toFun x)
        map_add := fun x y => by rw [(φ i).map_add, (ψ i).map_add] }) a :=
  Quot.inductionOn a fun L => Quot.sound fun j => by
    rw [abDSEval_map, abDSEval_map, abDSEval_map]

private theorem abDSMap_ext {I : Type} (decI : DecidableEq I) {A B : I → AbGrp}
    (φ1 φ2 : ∀ i : I, AbHom (A i) (B i))
    (h : ∀ i x, (φ1 i).toFun x = (φ2 i).toFun x) (a : (abDirectSum decI A).Carrier) :
    abDSMap decI φ1 a = abDSMap decI φ2 a :=
  Quot.inductionOn a fun L => Quot.sound fun j => by
    rw [abDSEval_map, abDSEval_map, h j]

private theorem abDSMap_id {I : Type} (decI : DecidableEq I) {A : I → AbGrp}
    (φ : ∀ i : I, AbHom (A i) (A i)) (h : ∀ i x, (φ i).toFun x = x)
    (a : (abDirectSum decI A).Carrier) :
    abDSMap decI φ a = a :=
  Quot.inductionOn a fun L => Quot.sound fun j => by
    rw [abDSEval_map, h j]

private theorem abDSDesc_comp_abDSMap {I : Type} (decI : DecidableEq I)
    {A B : I → AbGrp} {G H : AbGrp}
    (uA : ∀ i : I, AbHom (A i) G) (uB : ∀ i : I, AbHom (B i) H)
    (φ : ∀ i : I, AbHom (A i) (B i)) (g : AbHom G H)
    (hcomm : ∀ i x, g.toFun ((uA i).toFun x) = (uB i).toFun ((φ i).toFun x))
    (a : (abDirectSum decI A).Carrier) :
    g.toFun (abDSDesc decI uA a) = abDSDesc decI uB (abDSMap decI φ a) :=
  Quot.inductionOn a fun L => by
    change g.toFun (abDSDescRaw uA L) = abDSDescRaw uB (L.map (abDSMapEntry φ))
    induction L with
    | nil => dsimp only [List.map, abDSDescRaw]; exact ab_hom_zero g
    | cons hd tl ih =>
      rcases hd with ⟨i, x⟩
      dsimp only [List.map, abDSMapEntry, abDSDescRaw]
      rw [g.map_add, ih, hcomm i x]

private def precompHom (C : AddCatWithCoprod) {X Y : C.Obj}
    (f : (C.Hom X Y).Carrier) (Z : C.Obj) : AbHom (C.Hom Y Z) (C.Hom X Z) where
  toFun g := C.comp g f
  map_add g1 g2 := C.comp_add_left g1 g2 f

private def abDSPrecomp (C : AddCatWithCoprod) {X Y : C.Obj} (f : (C.Hom X Y).Carrier)
    {I : Type} (decI : DecidableEq I) (Z : I → C.Obj) :
    (abDirectSum decI (fun i => C.Hom Y (Z i))).Carrier →
    (abDirectSum decI (fun i => C.Hom X (Z i))).Carrier :=
  abDSMap decI (fun i => precompHom C f (Z i))

private theorem compactMap_precomp (C : AddCatWithCoprod) {X Y : C.Obj}
    (f : (C.Hom X Y).Carrier) (I : Type) (decI : DecidableEq I) (Z : I → C.Obj)
    (a : (abDirectSum decI (fun i => C.Hom Y (Z i))).Carrier) :
    compactMap C X I decI Z (abDSPrecomp C f decI Z a) =
    C.comp (compactMap C Y I decI Z a) f :=
  (abDSDesc_comp_abDSMap decI
    (fun i => { toFun := fun g => C.comp (C.coprodIn I decI Z i) g
                map_add := fun g1 g2 => C.comp_add_right (C.coprodIn I decI Z i) g1 g2 })
    (fun i => { toFun := fun g => C.comp (C.coprodIn I decI Z i) g
                map_add := fun g1 g2 => C.comp_add_right (C.coprodIn I decI Z i) g1 g2 })
    (fun i => precompHom C f (Z i))
    (precompHom C f (C.coprod I decI Z))
    (fun i g => (C.comp_assoc (C.coprodIn I decI Z i) g f).symm) a).symm

private theorem abDSPrecomp_comp (C : AddCatWithCoprod) {W X Y : C.Obj}
    (g : (C.Hom X Y).Carrier) (f : (C.Hom W X).Carrier)
    {I : Type} (decI : DecidableEq I) (Z : I → C.Obj)
    (a : (abDirectSum decI (fun i => C.Hom Y (Z i))).Carrier) :
    abDSPrecomp C f decI Z (abDSPrecomp C g decI Z a) =
    abDSPrecomp C (C.comp g f) decI Z a := by
  dsimp only [abDSPrecomp]
  rw [abDSMap_comp]
  exact abDSMap_ext decI _ _ (fun _ h => (C.comp_assoc h g f).symm) a

private theorem abDSPrecomp_id (C : AddCatWithCoprod) (X : C.Obj)
    {I : Type} (decI : DecidableEq I) (Z : I → C.Obj)
    (a : (abDirectSum decI (fun i => C.Hom X (Z i))).Carrier) :
    abDSPrecomp C (C.id X) decI Z a = a :=
  abDSMap_id decI _ (fun _ h => C.comp_id h) a

private theorem abDSPrecomp_zero (C : AddCatWithCoprod) {X Y : C.Obj}
    {I : Type} (decI : DecidableEq I) (Z : I → C.Obj)
    (a : (abDirectSum decI (fun i => C.Hom Y (Z i))).Carrier) :
    abDSPrecomp C (C.Hom X Y).zero decI Z a =
    (abDirectSum decI (fun i => C.Hom X (Z i))).zero :=
  Quot.inductionOn a fun L => Quot.sound fun j => by
    rw [abDSEval_map]; exact comp_zero_right C _

private theorem abDSPrecomp_add_mor (C : AddCatWithCoprod) {X Y : C.Obj}
    (f1 f2 : (C.Hom X Y).Carrier)
    {I : Type} (decI : DecidableEq I) (Z : I → C.Obj)
    (a : (abDirectSum decI (fun i => C.Hom Y (Z i))).Carrier) :
    abDSPrecomp C ((C.Hom X Y).add f1 f2) decI Z a =
    (abDirectSum decI (fun i => C.Hom X (Z i))).add
      (abDSPrecomp C f1 decI Z a) (abDSPrecomp C f2 decI Z a) :=
  Quot.inductionOn a fun L => Quot.sound fun j => by
    rw [abDSEval_append, abDSEval_map, abDSEval_map, abDSEval_map]
    exact C.comp_add_right _ f1 f2

/-! ## Section 2: Part 1 — Compactness Closure Properties -/

private theorem compact_zero (C : AddCatWithCoprod) : IsCompact C C.zeroObj := by
  intro I decI X
  constructor
  · intro a b _
    refine Quot.inductionOn a fun L1 => Quot.inductionOn b fun L2 => Quot.sound fun j => ?_
    rw [C.zeroObj_hom (X j) (abDSEval decI _ L1 j), C.zeroObj_hom (X j) (abDSEval decI _ L2 j)]
  · intro h
    refine ⟨(abDirectSum decI (fun i => C.Hom C.zeroObj (X i))).zero, ?_⟩
    rw [C.zeroObj_hom _ (compactMap C C.zeroObj I decI X _), C.zeroObj_hom _ h]

private theorem compact_retract (C : AddCatWithCoprod) (T F : C.Obj)
    (hF : IsCompact C F) (hret : IsRetract C T F) : IsCompact C T := by
  rcases hret with ⟨i, r, hri⟩
  intro I decI X
  rcases hF I decI X with ⟨hinjF, hsurjF⟩
  constructor
  · intro a b hab
    have h1 : compactMap C F I decI X (abDSPrecomp C r decI X a) =
              compactMap C F I decI X (abDSPrecomp C r decI X b) := by
      rw [compactMap_precomp, compactMap_precomp, hab]
    have h2 : abDSPrecomp C r decI X a = abDSPrecomp C r decI X b := hinjF _ _ h1
    have h3 := congrArg (abDSPrecomp C i decI X) h2
    rw [abDSPrecomp_comp, abDSPrecomp_comp, hri, abDSPrecomp_id, abDSPrecomp_id] at h3
    exact h3
  · intro h
    rcases hsurjF (C.comp h r) with ⟨b, hb⟩
    refine ⟨abDSPrecomp C i decI X b, ?_⟩
    rw [compactMap_precomp, hb, ← C.comp_assoc, hri, C.comp_id]

private theorem compact_iso (C : AddCatWithCoprod) (X Y : C.Obj)
    (hX : IsCompact C X) (hiso : IsIso C X Y) : IsCompact C Y := by
  rcases hiso with ⟨f, g, _, hfg⟩
  exact compact_retract C Y X hX ⟨g, f, hfg⟩

private theorem compact_biproduct (C : AddCatWithCoprod) (A B S : C.Obj)
    (hbip : IsBiproduct C A B S) (hA : IsCompact C A) (hB : IsCompact C B) :
    IsCompact C S := by
  rcases hbip with ⟨iA, iB, pA, pB, _, _, _, _, hid⟩
  intro I decI X
  rcases hA I decI X with ⟨hinjA, hsurjA⟩
  rcases hB I decI X with ⟨hinjB, hsurjB⟩
  constructor
  · intro x y hxy
    have hxA : abDSPrecomp C iA decI X x = abDSPrecomp C iA decI X y :=
      hinjA _ _ (by rw [compactMap_precomp, compactMap_precomp, hxy])
    have hxB : abDSPrecomp C iB decI X x = abDSPrecomp C iB decI X y :=
      hinjB _ _ (by rw [compactMap_precomp, compactMap_precomp, hxy])
    have hdecomp : ∀ z : (abDirectSum decI (fun i => C.Hom S (X i))).Carrier,
        (abDirectSum decI (fun i => C.Hom S (X i))).add
          (abDSPrecomp C pA decI X (abDSPrecomp C iA decI X z))
          (abDSPrecomp C pB decI X (abDSPrecomp C iB decI X z)) = z := fun z => by
      rw [abDSPrecomp_comp, abDSPrecomp_comp, ← abDSPrecomp_add_mor, hid, abDSPrecomp_id]
    rw [← hdecomp x, ← hdecomp y, hxA, hxB]
  · intro h
    rcases hsurjA (C.comp h iA) with ⟨a, ha⟩
    rcases hsurjB (C.comp h iB) with ⟨b, hb⟩
    refine ⟨(abDirectSum decI (fun i => C.Hom S (X i))).add
              (abDSPrecomp C pA decI X a) (abDSPrecomp C pB decI X b), ?_⟩
    dsimp only [compactMap]
    rw [abDSDesc_add]
    change (C.Hom S (C.coprod I decI X)).add
      (compactMap C S I decI X (abDSPrecomp C pA decI X a))
      (compactMap C S I decI X (abDSPrecomp C pB decI X b)) = h
    rw [compactMap_precomp, compactMap_precomp, ha, hb, ← C.comp_assoc, ← C.comp_assoc,
        ← C.comp_add_right, hid, C.comp_id]

private theorem part1_all :
    ∀ C : AddCatWithCoprod,
      IsCompact C C.zeroObj ∧
      (∀ X Y : C.Obj, IsCompact C X → IsIso C X Y → IsCompact C Y) ∧
      (∀ T F : C.Obj, IsCompact C F → IsRetract C T F → IsCompact C T) ∧
      (∀ A B S : C.Obj, IsBiproduct C A B S → IsCompact C A → IsCompact C B → IsCompact C S) :=
  fun C => ⟨compact_zero C, compact_iso C, compact_retract C, compact_biproduct C⟩

/-! ## Section 3: Part 2 — Triangulated Cell Systems, 5-Lemma, and Wall Obstruction -/

private theorem shiftMap_faithful {C : AddCatWithCoprod} (S : CellTriangulated C)
    {X Y : C.Obj} {f g : (C.Hom X Y).Carrier}
    (h : S.shiftMap f = S.shiftMap g) : f = g := by
  have h1 := congrArg (fun t => C.comp (S.unitInv Y) (C.comp (S.unshiftMap t) (S.unit X))) h
  rw [S.unit_nat f, S.unit_nat g, C.comp_assoc, C.comp_assoc,
      S.unit_inv Y, C.id_comp, C.id_comp] at h1
  exact h1

private theorem unshiftMap_faithful {C : AddCatWithCoprod} (S : CellTriangulated C)
    {X Y : C.Obj} {f g : (C.Hom X Y).Carrier}
    (h : S.unshiftMap f = S.unshiftMap g) : f = g := by
  have h1 := congrArg (fun t => C.comp (C.comp (S.counit Y) (S.shiftMap t)) (S.counitInv X)) h
  rw [S.counit_nat f, S.counit_nat g, ← C.comp_assoc, ← C.comp_assoc,
      S.inv_counit X, C.comp_id, C.comp_id] at h1
  exact h1

private theorem shift_adj_bij {C : AddCatWithCoprod} (S : CellTriangulated C)
    (X Y : C.Obj) :
    (∀ f g : (C.Hom (S.shift X) Y).Carrier,
      C.comp (S.unshiftMap f) (S.unit X) = C.comp (S.unshiftMap g) (S.unit X) → f = g) ∧
    (∀ k : (C.Hom X (S.unshift Y)).Carrier,
      ∃ f : (C.Hom (S.shift X) Y).Carrier, C.comp (S.unshiftMap f) (S.unit X) = k) := by
  constructor
  · intro f g h
    have h1 := congrArg (fun t => C.comp t (S.unitInv X)) h
    rw [← C.comp_assoc, ← C.comp_assoc, S.inv_unit X, C.comp_id, C.comp_id] at h1
    exact unshiftMap_faithful S h1
  · intro k
    let f : (C.Hom (S.shift X) Y).Carrier :=
      C.comp (S.counit Y) (C.comp (S.shiftMap (C.comp k (S.unitInv X))) (S.counitInv (S.shift X)))
    refine ⟨f, ?_⟩
    apply shiftMap_faithful S
    have hcf : C.comp (S.counit Y) (S.shiftMap (S.unshiftMap f)) =
               C.comp (S.counit Y) (S.shiftMap (C.comp k (S.unitInv X))) := by
      rw [S.counit_nat f]
      dsimp only [f]
      rw [← C.comp_assoc, ← C.comp_assoc, S.counit_inv (S.shift X), C.comp_id]
    have hsf : S.shiftMap (S.unshiftMap f) = S.shiftMap (C.comp k (S.unitInv X)) := by
      have h2 := congrArg (fun t => C.comp (S.counitInv Y) t) hcf
      rw [C.comp_assoc, C.comp_assoc, S.counit_inv Y, C.id_comp, C.id_comp] at h2
      exact h2
    rw [S.shift_comp, hsf, ← S.shift_comp, ← C.comp_assoc, S.unit_inv X, C.comp_id]

private theorem unshift_adj_bij {C : AddCatWithCoprod} (S : CellTriangulated C)
    (X Y : C.Obj) :
    (∀ f g : (C.Hom (S.unshift X) Y).Carrier,
      C.comp (S.shiftMap f) (S.counitInv X) = C.comp (S.shiftMap g) (S.counitInv X) → f = g) ∧
    (∀ k : (C.Hom X (S.shift Y)).Carrier,
      ∃ f : (C.Hom (S.unshift X) Y).Carrier, C.comp (S.shiftMap f) (S.counitInv X) = k) := by
  constructor
  · intro f g h
    have h1 := congrArg (fun t => C.comp t (S.counit X)) h
    rw [← C.comp_assoc, ← C.comp_assoc, S.counit_inv X, C.comp_id, C.comp_id] at h1
    exact shiftMap_faithful S h1
  · intro k
    let f : (C.Hom (S.unshift X) Y).Carrier :=
      C.comp (S.unitInv Y) (C.comp (S.unshiftMap (C.comp k (S.counit X))) (S.unit (S.unshift X)))
    refine ⟨f, ?_⟩
    apply unshiftMap_faithful S
    have huf : C.comp (S.unshiftMap (S.shiftMap f)) (S.unit (S.unshift X)) =
               C.comp (S.unshiftMap (C.comp k (S.counit X))) (S.unit (S.unshift X)) := by
      rw [S.unit_nat f]
      dsimp only [f]
      rw [C.comp_assoc, S.inv_unit Y, C.id_comp]
    have hsf : S.unshiftMap (S.shiftMap f) = S.unshiftMap (C.comp k (S.counit X)) := by
      have h2 := congrArg (fun t => C.comp t (S.unitInv (S.unshift X))) huf
      rw [← C.comp_assoc, ← C.comp_assoc, S.inv_unit (S.unshift X), C.comp_id, C.comp_id] at h2
      exact h2
    rw [S.unshift_comp, hsf, ← S.unshift_comp, ← C.comp_assoc, S.inv_counit X, C.comp_id]

private theorem compact_shift {C : AddCatWithCoprod} (S : CellTriangulated C)
    (X : C.Obj) (hX : IsCompact C X) : IsCompact C (S.shift X) := by
  intro I decI Y
  rcases hX I decI (fun i => S.unshift (Y i)) with ⟨hinjX, hsurjX⟩
  rcases S.unshift_coprod_iso I decI Y with ⟨e, eInv, heInv, he, hfac⟩
  let φ : ∀ i : I, AbHom (C.Hom (S.shift X) (Y i)) (C.Hom X (S.unshift (Y i))) :=
    fun i =>
      { toFun := fun f => C.comp (S.unshiftMap f) (S.unit X)
        map_add := fun f1 f2 => by rw [S.unshift_add, C.comp_add_left] }
  let gTop : AbHom (C.Hom (S.shift X) (C.coprod I decI Y))
                   (C.Hom X (S.unshift (C.coprod I decI Y))) :=
    { toFun := fun f => C.comp (S.unshiftMap f) (S.unit X)
      map_add := fun f1 f2 => by rw [S.unshift_add, C.comp_add_left] }
  let gE : AbHom (C.Hom X (C.coprod I decI (fun i => S.unshift (Y i))))
                 (C.Hom X (S.unshift (C.coprod I decI Y))) :=
    { toFun := fun k => C.comp e k
      map_add := fun k1 k2 => C.comp_add_right e k1 k2 }
  have hsq : ∀ a : (abDirectSum decI (fun i => C.Hom (S.shift X) (Y i))).Carrier,
      gTop.toFun (compactMap C (S.shift X) I decI Y a) =
      gE.toFun (compactMap C X I decI (fun i => S.unshift (Y i)) (abDSMap decI φ a)) := fun a => by
    have h1 := abDSDesc_comp_abDSMap decI
      (fun i => ⟨fun f => C.comp (C.coprodIn I decI Y i) f,
                 fun f1 f2 => C.comp_add_right _ f1 f2⟩)
      (fun i => ⟨fun k => C.comp e (C.comp (C.coprodIn I decI (fun j => S.unshift (Y j)) i) k),
                 fun k1 k2 => by rw [C.comp_add_right, C.comp_add_right]⟩)
      φ gTop
      (fun i f => by
        dsimp only [gTop, φ]
        rw [S.unshift_comp, C.comp_assoc, hfac i, C.comp_assoc]) a
    have h2 := abDSDesc_comp_abDSMap decI
      (fun i => ⟨fun k => C.comp (C.coprodIn I decI (fun j => S.unshift (Y j)) i) k,
                 fun k1 k2 => C.comp_add_right _ k1 k2⟩)
      (fun i => ⟨fun k => C.comp e (C.comp (C.coprodIn I decI (fun j => S.unshift (Y j)) i) k),
                 fun k1 k2 => by rw [C.comp_add_right, C.comp_add_right]⟩)
      (fun i => ⟨fun k => k, fun _ _ => rfl⟩) gE
      (fun _ _ => rfl) (abDSMap decI φ a)
    rw [abDSMap_id decI _ (fun _ _ => rfl)] at h2
    exact h1.trans h2.symm
  constructor
  · intro a b hab
    have h1 : C.comp e (compactMap C X I decI (fun i => S.unshift (Y i)) (abDSMap decI φ a)) =
              C.comp e (compactMap C X I decI (fun i => S.unshift (Y i)) (abDSMap decI φ b)) := by
      change gE.toFun _ = gE.toFun _
      rw [← hsq a, ← hsq b, hab]
    have h2 : compactMap C X I decI (fun i => S.unshift (Y i)) (abDSMap decI φ a) =
              compactMap C X I decI (fun i => S.unshift (Y i)) (abDSMap decI φ b) := by
      have h3 := congrArg (fun t => C.comp eInv t) h1
      rw [C.comp_assoc, C.comp_assoc, heInv, C.id_comp, C.id_comp] at h3
      exact h3
    have h3 : abDSMap decI φ a = abDSMap decI φ b := hinjX _ _ h2
    refine Quot.inductionOn a (fun L1 h3 => Quot.inductionOn b (fun L2 h3 =>
      Quot.sound fun j => by
        have hj := congrArg (abDSCoord decI (fun i => C.Hom X (S.unshift (Y i))) j) h3
        change abDSEval decI _ (L1.map (abDSMapEntry φ)) j =
               abDSEval decI _ (L2.map (abDSMapEntry φ)) j at hj
        rw [abDSEval_map, abDSEval_map] at hj
        exact (shift_adj_bij S X (Y j)).1 _ _ hj) h3) h3
  · intro h
    rcases hsurjX (C.comp eInv (gTop.toFun h)) with ⟨b, hb⟩
    have hlift : ∀ L : List (Sigma fun i : I => (C.Hom X (S.unshift (Y i))).Carrier),
        ∃ L' : List (Sigma fun i : I => (C.Hom (S.shift X) (Y i)).Carrier),
          L'.map (abDSMapEntry φ) = L := fun L => by
      induction L with
      | nil => exact ⟨[], rfl⟩
      | cons hd tl ih =>
        rcases hd with ⟨i, k⟩
        rcases ih with ⟨tl', htl'⟩
        rcases (shift_adj_bij S X (Y i)).2 k with ⟨f, hf⟩
        refine ⟨⟨i, f⟩ :: tl', ?_⟩
        dsimp only [List.map, abDSMapEntry]
        rw [htl']; congr
    have hex : ∃ a : (abDirectSum decI (fun i => C.Hom (S.shift X) (Y i))).Carrier,
        abDSMap decI φ a = b :=
      Quot.inductionOn b fun L => by
        rcases hlift L with ⟨L', hL'⟩
        exact ⟨Quot.mk _ L', Quot.sound fun j => by rw [hL']⟩
    rcases hex with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply (shift_adj_bij S X (C.coprod I decI Y)).1
    change gTop.toFun (compactMap C (S.shift X) I decI Y a) = gTop.toFun h
    rw [hsq a, ha]
    change C.comp e (compactMap C X I decI (fun i => S.unshift (Y i)) b) = gTop.toFun h
    rw [hb, C.comp_assoc, he, C.id_comp]

private theorem compact_unshift {C : AddCatWithCoprod} (S : CellTriangulated C)
    (X : C.Obj) (hX : IsCompact C X) : IsCompact C (S.unshift X) := by
  intro I decI Y
  rcases hX I decI (fun i => S.shift (Y i)) with ⟨hinjX, hsurjX⟩
  rcases S.shift_coprod_iso I decI Y with ⟨e, eInv, heInv, he, hfac⟩
  let φ : ∀ i : I, AbHom (C.Hom (S.unshift X) (Y i)) (C.Hom X (S.shift (Y i))) :=
    fun i =>
      { toFun := fun f => C.comp (S.shiftMap f) (S.counitInv X)
        map_add := fun f1 f2 => by rw [S.shift_add, C.comp_add_left] }
  let gTop : AbHom (C.Hom (S.unshift X) (C.coprod I decI Y))
                   (C.Hom X (S.shift (C.coprod I decI Y))) :=
    { toFun := fun f => C.comp (S.shiftMap f) (S.counitInv X)
      map_add := fun f1 f2 => by rw [S.shift_add, C.comp_add_left] }
  let gE : AbHom (C.Hom X (C.coprod I decI (fun i => S.shift (Y i))))
                 (C.Hom X (S.shift (C.coprod I decI Y))) :=
    { toFun := fun k => C.comp e k
      map_add := fun k1 k2 => C.comp_add_right e k1 k2 }
  have hsq : ∀ a : (abDirectSum decI (fun i => C.Hom (S.unshift X) (Y i))).Carrier,
      gTop.toFun (compactMap C (S.unshift X) I decI Y a) =
      gE.toFun (compactMap C X I decI (fun i => S.shift (Y i)) (abDSMap decI φ a)) := fun a => by
    have h1 := abDSDesc_comp_abDSMap decI
      (fun i => ⟨fun f => C.comp (C.coprodIn I decI Y i) f,
                 fun f1 f2 => C.comp_add_right _ f1 f2⟩)
      (fun i => ⟨fun k => C.comp e (C.comp (C.coprodIn I decI (fun j => S.shift (Y j)) i) k),
                 fun k1 k2 => by rw [C.comp_add_right, C.comp_add_right]⟩)
      φ gTop
      (fun i f => by
        dsimp only [gTop, φ]
        rw [S.shift_comp, C.comp_assoc, hfac i, C.comp_assoc]) a
    have h2 := abDSDesc_comp_abDSMap decI
      (fun i => ⟨fun k => C.comp (C.coprodIn I decI (fun j => S.shift (Y j)) i) k,
                 fun k1 k2 => C.comp_add_right _ k1 k2⟩)
      (fun i => ⟨fun k => C.comp e (C.comp (C.coprodIn I decI (fun j => S.shift (Y j)) i) k),
                 fun k1 k2 => by rw [C.comp_add_right, C.comp_add_right]⟩)
      (fun i => ⟨fun k => k, fun _ _ => rfl⟩) gE
      (fun _ _ => rfl) (abDSMap decI φ a)
    rw [abDSMap_id decI _ (fun _ _ => rfl)] at h2
    exact h1.trans h2.symm
  constructor
  · intro a b hab
    have h1 : C.comp e (compactMap C X I decI (fun i => S.shift (Y i)) (abDSMap decI φ a)) =
              C.comp e (compactMap C X I decI (fun i => S.shift (Y i)) (abDSMap decI φ b)) := by
      change gE.toFun _ = gE.toFun _
      rw [← hsq a, ← hsq b, hab]
    have h2 : compactMap C X I decI (fun i => S.shift (Y i)) (abDSMap decI φ a) =
              compactMap C X I decI (fun i => S.shift (Y i)) (abDSMap decI φ b) := by
      have h3 := congrArg (fun t => C.comp eInv t) h1
      rw [C.comp_assoc, C.comp_assoc, heInv, C.id_comp, C.id_comp] at h3
      exact h3
    have h3 : abDSMap decI φ a = abDSMap decI φ b := hinjX _ _ h2
    refine Quot.inductionOn a (fun L1 h3 => Quot.inductionOn b (fun L2 h3 =>
      Quot.sound fun j => by
        have hj := congrArg (abDSCoord decI (fun i => C.Hom X (S.shift (Y i))) j) h3
        change abDSEval decI _ (L1.map (abDSMapEntry φ)) j =
               abDSEval decI _ (L2.map (abDSMapEntry φ)) j at hj
        rw [abDSEval_map, abDSEval_map] at hj
        exact (unshift_adj_bij S X (Y j)).1 _ _ hj) h3) h3
  · intro h
    rcases hsurjX (C.comp eInv (gTop.toFun h)) with ⟨b, hb⟩
    have hlift : ∀ L : List (Sigma fun i : I => (C.Hom X (S.shift (Y i))).Carrier),
        ∃ L' : List (Sigma fun i : I => (C.Hom (S.unshift X) (Y i)).Carrier),
          L'.map (abDSMapEntry φ) = L := fun L => by
      induction L with
      | nil => exact ⟨[], rfl⟩
      | cons hd tl ih =>
        rcases hd with ⟨i, k⟩
        rcases ih with ⟨tl', htl'⟩
        rcases (unshift_adj_bij S X (Y i)).2 k with ⟨f, hf⟩
        refine ⟨⟨i, f⟩ :: tl', ?_⟩
        dsimp only [List.map, abDSMapEntry]
        rw [htl']; congr
    have hex : ∃ a : (abDirectSum decI (fun i => C.Hom (S.unshift X) (Y i))).Carrier,
        abDSMap decI φ a = b :=
      Quot.inductionOn b fun L => by
        rcases hlift L with ⟨L', hL'⟩
        exact ⟨Quot.mk _ L', Quot.sound fun j => by rw [hL']⟩
    rcases hex with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply (unshift_adj_bij S X (C.coprod I decI Y)).1
    change gTop.toFun (compactMap C (S.unshift X) I decI Y a) = gTop.toFun h
    rw [hsq a, ha]
    change C.comp e (compactMap C X I decI (fun i => S.shift (Y i)) b) = gTop.toFun h
    rw [hb, C.comp_assoc, he, C.id_comp]

private theorem abDSEval_keys_eq {I : Type} (decI : DecidableEq I) (A : I → AbGrp)
    (L : List (Sigma fun i : I => (A i).Carrier)) (K : List I)
    (hnd : listNodupB decI K)
    (hcov : ∀ a : I, listMemB decI a (L.map Sigma.fst) = true → listMemB decI a K = true)
    (j : I) :
    abDSEval decI A (K.map (fun k => (⟨k, abDSEval decI A L k⟩ : Sigma fun i : I => (A i).Carrier))) j =
    abDSEval decI A L j := by
  have hnotmem : ∀ (M : List I) (a : I), listMemB decI a M = false →
      abDSEval decI A (M.map (fun k => (⟨k, abDSEval decI A L k⟩ : Sigma fun i : I => (A i).Carrier))) a =
      (A a).zero := fun M a hnm => by
    induction M with
    | nil => rfl
    | cons b rest ih =>
      dsimp only [listMemB] at hnm
      dsimp only [List.map, abDSEval]
      cases hdec : decI b a with
      | isTrue hba =>
        subst hba
        cases hdec2 : decI b b with
        | isTrue _ => rw [hdec2] at hnm; cases hnm
        | isFalse hne => exact False.elim (hne rfl)
      | isFalse hne =>
        have hne2 : decI a b = isFalse (fun h => hne h.symm) := by
          cases h2 : decI a b with
          | isTrue hab => exact False.elim (hne hab.symm)
          | isFalse _ => rfl
        rw [hne2] at hnm
        exact ih hnm
  have hmem_case : ∀ (M : List I), listNodupB decI M → listMemB decI j M = true →
      abDSEval decI A (M.map (fun k => (⟨k, abDSEval decI A L k⟩ : Sigma fun i : I => (A i).Carrier))) j =
      abDSEval decI A L j := fun M hndM hjm => by
    induction M with
    | nil => cases hjm
    | cons b rest ih =>
      rcases hndM with ⟨hbnot, hndR⟩
      dsimp only [listMemB] at hjm
      dsimp only [List.map, abDSEval]
      cases hdec : decI b j with
      | isTrue hbj =>
        subst hbj
        dsimp only
        rw [hnotmem rest b hbnot, ab_add_zero]
      | isFalse hne =>
        have hne2 : decI j b = isFalse (fun h => hne h.symm) := by
          cases h2 : decI j b with
          | isTrue hjb => exact False.elim (hne hjb.symm)
          | isFalse _ => rfl
        rw [hne2] at hjm
        exact ih hndR hjm
  have hzero_not_in_L : ∀ (N : List (Sigma fun i : I => (A i).Carrier)),
      listMemB decI j (N.map Sigma.fst) = false → abDSEval decI A N j = (A j).zero := fun N hnm => by
    induction N with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨i, x⟩
      dsimp only [List.map, listMemB] at hnm
      dsimp only [abDSEval]
      cases hdec : decI i j with
      | isTrue hij =>
        subst hij
        cases hdec2 : decI i i with
        | isTrue _ => rw [hdec2] at hnm; cases hnm
        | isFalse hne => exact False.elim (hne rfl)
      | isFalse hne =>
        have hne2 : decI j i = isFalse (fun h => hne h.symm) := by
          cases h2 : decI j i with
          | isTrue hji => exact False.elim (hne hji.symm)
          | isFalse _ => rfl
        rw [hne2] at hnm
        exact ih hnm
  cases hjm : listMemB decI j K with
  | true => exact hmem_case K hnd hjm
  | false =>
    rw [hnotmem K j hjm]
    cases hjL : listMemB decI j (L.map Sigma.fst) with
    | true =>
      have ht := hcov j hjL
      rw [hjm] at ht; cases ht
    | false => exact (hzero_not_in_L L hjL).symm

private theorem listDedup_mem_eq {I : Type} (decI : DecidableEq I) (a : I) (K : List I) :
    listMemB decI a (listDedup decI K) = listMemB decI a K := by
  induction K with
  | nil => rfl
  | cons b rest ih =>
    dsimp only [listDedup, listMemB]
    cases hb : listMemB decI b (listDedup decI rest) with
    | true =>
      cases decI a b with
      | isTrue hab => subst hab; exact hb
      | isFalse _ => exact ih
    | false =>
      dsimp only [listMemB]
      cases decI a b with
      | isTrue _ => rfl
      | isFalse _ => exact ih

private theorem listDedup_nodup {I : Type} (decI : DecidableEq I) (K : List I) :
    listNodupB decI (listDedup decI K) := by
  induction K with
  | nil => trivial
  | cons b rest ih =>
    dsimp only [listDedup]
    cases hb : listMemB decI b (listDedup decI rest) with
    | true => exact ih
    | false => exact ⟨hb, ih⟩

private theorem abDSPrecomp_exact (C : AddCatWithCoprod) {A B D : C.Obj}
    (u : (C.Hom A B).Carrier) (v : (C.Hom B D).Carrier)
    (I : Type) (decI : DecidableEq I) (X : I → C.Obj)
    (hex : ∀ (i : I) (f : (C.Hom B (X i)).Carrier),
      C.comp f u = (C.Hom A (X i)).zero → ∃ g : (C.Hom D (X i)).Carrier, C.comp g v = f)
    (b : (abDirectSum decI (fun i => C.Hom B (X i))).Carrier)
    (hb : abDSPrecomp C u decI X b = (abDirectSum decI (fun i => C.Hom A (X i))).zero) :
    ∃ d : (abDirectSum decI (fun i => C.Hom D (X i))).Carrier, abDSPrecomp C v decI X d = b := by
  refine Quot.inductionOn b (fun L hb => ?_) hb
  let K := listDedup decI (L.map Sigma.fst)
  have hnd : listNodupB decI K := listDedup_nodup decI _
  have hcov : ∀ a : I, listMemB decI a (L.map Sigma.fst) = true → listMemB decI a K = true :=
    fun a ha => by rw [listDedup_mem_eq]; exact ha
  have hcoord : ∀ k : I, C.comp (abDSEval decI (fun i => C.Hom B (X i)) L k) u = (C.Hom A (X k)).zero := by
    intro k
    have hk := congrArg (abDSCoord decI (fun i => C.Hom A (X i)) k) hb
    change abDSEval decI (fun i => C.Hom A (X i)) (L.map (abDSMapEntry (fun i => precompHom C u (X i)))) k =
           (C.Hom A (X k)).zero at hk
    rw [abDSEval_map] at hk
    exact hk
  have hlift : ∀ M : List I,
      ∃ Ld : List (Sigma fun i : I => (C.Hom D (X i)).Carrier),
        Ld.map (abDSMapEntry (fun i => precompHom C v (X i))) =
        M.map (fun k => (⟨k, abDSEval decI (fun i => C.Hom B (X i)) L k⟩ :
          Sigma fun i : I => (C.Hom B (X i)).Carrier)) := fun M => by
    induction M with
    | nil => exact ⟨[], rfl⟩
    | cons k rest ih =>
      rcases ih with ⟨tl, htl⟩
      rcases hex k (abDSEval decI (fun i => C.Hom B (X i)) L k) (hcoord k) with ⟨g, hg⟩
      refine ⟨⟨k, g⟩ :: tl, ?_⟩
      dsimp only [List.map]
      rw [htl]
      have hhead : abDSMapEntry (fun i => precompHom C v (X i)) ⟨k, g⟩ =
                   (⟨k, abDSEval decI (fun i => C.Hom B (X i)) L k⟩ :
                     Sigma fun i : I => (C.Hom B (X i)).Carrier) := by
        dsimp only [abDSMapEntry, precompHom]; rw [hg]
      rw [hhead]
  rcases hlift K with ⟨Ld, hLd⟩
  refine ⟨Quot.mk _ Ld, Quot.sound fun j => ?_⟩
  change abDSEval decI (fun i => C.Hom B (X i))
           (Ld.map (abDSMapEntry (fun i => precompHom C v (X i)))) j =
         abDSEval decI (fun i => C.Hom B (X i)) L j
  rw [hLd]
  exact abDSEval_keys_eq decI (fun i => C.Hom B (X i)) L K hnd hcov j

private theorem compact_ext {C : AddCatWithCoprod} (S : CellTriangulated C)
    {A B D : C.Obj} (hTri : S.Tri A B D) (hA : IsCompact C A) (hD : IsCompact C D) :
    IsCompact C B := by
  have hSA : IsCompact C (S.shift A) := compact_shift S A hA
  have hUD : IsCompact C (S.unshift D) := compact_unshift S D hD
  rcases S.tri_exact hTri with ⟨u, v, w, _, wPrev, _, _, hEx2, hEx3, hEx4, _⟩
  intro I decI X
  let Y := C.coprod I decI X
  rcases hA I decI X with ⟨hinjA, hsurjA⟩
  rcases hD I decI X with ⟨hinjD, hsurjD⟩
  rcases hSA I decI X with ⟨_, hsurjSA⟩
  rcases hUD I decI X with ⟨hinjUD, _⟩
  constructor
  · intro b1 b2 hEq
    let b := (abDirectSum decI (fun i => C.Hom B (X i))).add b1
               ((abDirectSum decI (fun i => C.Hom B (X i))).neg b2)
    have hb0 : compactMap C B I decI X b = (C.Hom B Y).zero := by
      dsimp only [b, compactMap]
      rw [abDSDesc_add, abDSDesc_neg]
      change (C.Hom B Y).add (compactMap C B I decI X b1) ((C.Hom B Y).neg (compactMap C B I decI X b2)) = _
      rw [hEq, (C.Hom B Y).add_neg]
    have hu0 : abDSPrecomp C u decI X b = (abDirectSum decI (fun i => C.Hom A (X i))).zero := by
      apply hinjA
      rw [compactMap_precomp, hb0, comp_zero_left]
      rfl
    rcases abDSPrecomp_exact C u v I decI X (fun i f hf => (hEx3 (X i) f).mp hf) b hu0 with ⟨d, hd⟩
    have hv0 : C.comp (compactMap C D I decI X d) v = (C.Hom B Y).zero := by
      rw [← compactMap_precomp, hd, hb0]
    rcases (hEx2 Y (compactMap C D I decI X d)).mp hv0 with ⟨s, hs⟩
    rcases hsurjSA s with ⟨s', hs'⟩
    have hwd : abDSPrecomp C w decI X s' = d := by
      apply hinjD
      rw [compactMap_precomp, hs', hs]
    have hvw : C.comp w v = (C.Hom B (S.shift A)).zero :=
      (hEx2 (S.shift A) w).mpr ⟨C.id (S.shift A), C.id_comp w⟩
    have hbZero : b = (abDirectSum decI (fun i => C.Hom B (X i))).zero := by
      rw [← hd, ← hwd, abDSPrecomp_comp, hvw, abDSPrecomp_zero]
    exact ab_sub_eq_zero (abDirectSum decI (fun i => C.Hom B (X i))) hbZero
  · intro h
    rcases hsurjA (C.comp h u) with ⟨a, ha⟩
    have hwPrev0 : abDSPrecomp C wPrev decI X a =
                   (abDirectSum decI (fun i => C.Hom (S.unshift D) (X i))).zero := by
      apply hinjUD
      rw [compactMap_precomp, ha]
      have hcomp0 : C.comp (C.comp h u) wPrev = (C.Hom (S.unshift D) Y).zero :=
        (hEx4 Y (C.comp h u)).mpr ⟨h, rfl⟩
      exact hcomp0
    rcases abDSPrecomp_exact C wPrev u I decI X (fun i f hf => (hEx4 (X i) f).mp hf) a hwPrev0 with
      ⟨b1, hb1⟩
    let h' := (C.Hom B Y).add h ((C.Hom B Y).neg (compactMap C B I decI X b1))
    have hh'u : C.comp h' u = (C.Hom A Y).zero := by
      dsimp only [h']
      rw [C.comp_add_left]
      have hneg := ab_hom_neg (precompHom C u Y) (compactMap C B I decI X b1)
      dsimp only [precompHom] at hneg
      rw [hneg, ← compactMap_precomp, hb1, ha, (C.Hom A Y).add_neg]
    rcases (hEx3 Y h').mp hh'u with ⟨d, hd⟩
    rcases hsurjD d with ⟨d', hd'⟩
    refine ⟨(abDirectSum decI (fun i => C.Hom B (X i))).add b1 (abDSPrecomp C v decI X d'), ?_⟩
    dsimp only [compactMap]
    rw [abDSDesc_add]
    change (C.Hom B Y).add (compactMap C B I decI X b1)
             (compactMap C B I decI X (abDSPrecomp C v decI X d')) = h
    rw [compactMap_precomp, hd', hd]
    dsimp only [h']
    rw [(C.Hom B Y).add_comm (compactMap C B I decI X b1), (C.Hom B Y).add_assoc,
        ab_neg_add, ab_add_zero]

private theorem part2_finite_compact {C : AddCatWithCoprod} (S : CellTriangulated C)
    (Gen : C.Obj → Prop) (hGen : ∀ G : C.Obj, Gen G → IsCompact C G) :
    ∀ X : C.Obj, IsFiniteCell S Gen X → IsCompact C X := by
  intro X hX
  induction hX with
  | gen hg => exact hGen _ hg
  | zero => exact compact_zero C
  | iso _ hiso ih => exact compact_iso C _ _ ih hiso
  | shift _ ih => exact compact_shift S _ ih
  | unshift _ ih => exact compact_unshift S _ ih
  | ext hTri _ _ ihA ihD => exact compact_ext S hTri ihA ihD

private theorem part2_all :
    ∀ (C : AddCatWithCoprod) (S : CellTriangulated C) (Gen : C.Obj → Prop),
      ((∀ G : C.Obj, Gen G → IsCompact C G) →
        (∀ X : C.Obj, IsFiniteCell S Gen X → IsCompact C X) ∧
        (∀ T : C.Obj, IsThick S Gen T → IsCompact C T)) ∧
      (∀ (A : AbGrp) (w : C.Obj → A.Carrier),
        (∀ G : C.Obj, Gen G → w G = A.zero) →
        w C.zeroObj = A.zero →
        (∀ X Y : C.Obj, IsIso C X Y → w X = w Y) →
        (∀ X : C.Obj, w (S.shift X) = A.neg (w X)) →
        (∀ X : C.Obj, w (S.unshift X) = A.neg (w X)) →
        (∀ X Y Z : C.Obj, S.Tri X Y Z → w Y = A.add (w X) (w Z)) →
        (∀ X : C.Obj, IsFiniteCell S Gen X → w X = A.zero) ∧
        (∀ T : C.Obj, (∀ G : C.Obj, Gen G → IsCompact C G) →
          IsThick S Gen T → w T ≠ A.zero →
          IsCompact C T ∧ ¬ IsFiniteCell S Gen T)) := by
  intro C S Gen
  constructor
  · intro hGen
    refine ⟨part2_finite_compact S Gen hGen, fun T hT => ?_⟩
    rcases hT with ⟨F, hF, hret⟩
    exact compact_retract C T F (part2_finite_compact S Gen hGen F hF) hret
  · intro A w hwGen hwZero hwIso hwShift hwUnshift hwTri
    have hwFin : ∀ X : C.Obj, IsFiniteCell S Gen X → w X = A.zero := by
      intro X hX
      induction hX with
      | gen hg => exact hwGen _ hg
      | zero => exact hwZero
      | iso _ hiso ih => rw [← hwIso _ _ hiso, ih]
      | shift _ ih => rw [hwShift, ih, ab_neg_zero]
      | unshift _ ih => rw [hwUnshift, ih, ab_neg_zero]
      | ext hTri _ _ ihA ihD => rw [hwTri _ _ _ hTri, ihA, ihD, A.zero_add]
    refine ⟨hwFin, fun T hGen hT hne => ?_⟩
    rcases hT with ⟨F, hF, hret⟩
    exact ⟨compact_retract C T F (part2_finite_compact S Gen hGen F hF) hret,
           fun hFin => hne (hwFin T hFin)⟩

/-! ## Section 4: Part 3 — Concrete Walking Idempotent Category `idemCat` -/

private theorem idemHom_ext {M N : IdemMod} {f g : IdemHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private def abNSmul (G : AbGrp) : Nat → G.Carrier → G.Carrier
  | 0, _ => G.zero
  | n + 1, x => G.add x (abNSmul G n x)

private theorem abNSmul_add (G : AbGrp) (m n : Nat) (x : G.Carrier) :
    abNSmul G (m + n) x = G.add (abNSmul G m x) (abNSmul G n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; dsimp only [abNSmul]; exact (G.zero_add _).symm
  | succ k ih =>
    rw [Nat.succ_add]; dsimp only [abNSmul]; rw [ih, G.add_assoc]

private theorem abNSmul_hom {A B : AbGrp} (f : AbHom A B) (n : Nat) (x : A.Carrier) :
    f.toFun (abNSmul A n x) = abNSmul B n (f.toFun x) := by
  induction n with
  | zero => exact ab_hom_zero f
  | succ k ih => dsimp only [abNSmul]; rw [f.map_add, ih]

private def abZSmul (G : AbGrp) (z : Int) (x : G.Carrier) : G.Carrier :=
  match z with
  | Int.ofNat n => abNSmul G n x
  | Int.negSucc n => G.neg (abNSmul G (n + 1) x)

private theorem abZSmul_add (G : AbGrp) (a b : Int) (x : G.Carrier) :
    abZSmul G (a + b) x = G.add (abZSmul G a x) (abZSmul G b x) := by
  have hsub : ∀ m n : Nat,
      abZSmul G ((m : Int) - (n : Int)) x =
      G.add (abNSmul G m x) (G.neg (abNSmul G n x)) := fun m n => by
    induction m generalizing n with
    | zero =>
      cases n with
      | zero =>
        change G.zero = G.add G.zero (G.neg G.zero)
        rw [ab_neg_zero, G.zero_add]
      | succ k =>
        change G.neg (abNSmul G (k + 1) x) = G.add G.zero (G.neg (abNSmul G (k + 1) x))
        rw [G.zero_add]
    | succ m' ih =>
      cases n with
      | zero =>
        change abNSmul G (m' + 1) x = G.add (abNSmul G (m' + 1) x) (G.neg G.zero)
        rw [ab_neg_zero, ab_add_zero]
      | succ n' =>
        have hstep : ((m' + 1 : Nat) : Int) - ((n' + 1 : Nat) : Int) = (m' : Int) - (n' : Int) := by
          omega
        rw [hstep, ih n']
        dsimp only [abNSmul]
        have hneg_add : G.neg (G.add x (abNSmul G n' x)) =
                        G.add (G.neg x) (G.neg (abNSmul G n' x)) := by
          have h1 : G.add (G.add x (abNSmul G n' x)) (G.add (G.neg x) (G.neg (abNSmul G n' x))) = G.zero := by
            rw [G.add_assoc, ← G.add_assoc (abNSmul G n' x), G.add_comm (abNSmul G n' x) (G.neg x),
                G.add_assoc (G.neg x), G.add_neg, ab_add_zero, G.add_neg]
          have h2 := congrArg (fun t => G.add (G.neg (G.add x (abNSmul G n' x))) t) h1
          rw [← G.add_assoc, ab_neg_add, G.zero_add, ab_add_zero] at h2
          exact h2.symm
        rw [hneg_add, G.add_assoc, ← G.add_assoc (abNSmul G m' x) (G.neg x),
            G.add_comm (abNSmul G m' x) (G.neg x), G.add_assoc (G.neg x),
            ← G.add_assoc x (G.neg x), G.add_neg, G.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact abNSmul_add G m n x
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [heq]; exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [heq, G.add_comm]; exact hsub n (m + 1)
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [heq]
      dsimp only [abZSmul]
      have hmn : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hmn, abNSmul_add]
      have hneg_add : ∀ u v : G.Carrier, G.neg (G.add u v) = G.add (G.neg u) (G.neg v) := fun u v => by
        have h1 : G.add (G.add u v) (G.add (G.neg u) (G.neg v)) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc v, G.add_comm v (G.neg u),
              G.add_assoc (G.neg u), G.add_neg, ab_add_zero, G.add_neg]
        have h2 := congrArg (fun t => G.add (G.neg (G.add u v)) t) h1
        rw [← G.add_assoc, ab_neg_add, G.zero_add, ab_add_zero] at h2
        exact h2.symm
      exact hneg_add _ _

private theorem abZSmul_hom {A B : AbGrp} (f : AbHom A B) (z : Int) (x : A.Carrier) :
    f.toFun (abZSmul A z x) = abZSmul B z (f.toFun x) := by
  cases z with
  | ofNat n => exact abNSmul_hom f n x
  | negSucc n =>
    dsimp only [abZSmul]
    rw [ab_hom_neg f, abNSmul_hom f (n + 1) x]

private def idemFreeHomOf (M : IdemMod) (m : M.ab.Carrier) : IdemHom idemFree M where
  toFun p :=
    M.ab.add (abZSmul M.ab p.1 (M.idem m))
             (abZSmul M.ab p.2 (M.ab.add m (M.ab.neg (M.idem m))))
  map_add x y := by
    dsimp only [idemFree]
    rw [abZSmul_add, abZSmul_add, M.ab.add_assoc, ← M.ab.add_assoc (abZSmul M.ab y.1 _),
        M.ab.add_comm (abZSmul M.ab y.1 _) (abZSmul M.ab x.2 _),
        M.ab.add_assoc (abZSmul M.ab x.2 _), ← M.ab.add_assoc]
  map_idem p := by
    rcases p with ⟨a, b⟩
    let idemAb : AbHom M.ab M.ab := ⟨M.idem, M.idem_add⟩
    have h1 : M.idem (M.ab.add m (M.ab.neg (M.idem m))) = M.ab.zero := by
      rw [M.idem_add]
      have hn : M.idem (M.ab.neg (M.idem m)) = M.ab.neg (M.idem (M.idem m)) :=
        ab_hom_neg idemAb (M.idem m)
      rw [hn, M.idem_idem, M.ab.add_neg]
    have h2 : ∀ z : Int, abZSmul M.ab z M.ab.zero = M.ab.zero := fun z => by
      have hn : ∀ n : Nat, abNSmul M.ab n M.ab.zero = M.ab.zero := fun n => by
        induction n with
        | zero => rfl
        | succ k ih => dsimp only [abNSmul]; rw [ih, M.ab.zero_add]
      cases z with
      | ofNat n => exact hn n
      | negSucc n => dsimp only [abZSmul]; rw [hn (n + 1), ab_neg_zero]
    have hz1 : M.idem (abZSmul M.ab a (M.idem m)) = abZSmul M.ab a (M.idem (M.idem m)) :=
      abZSmul_hom idemAb a (M.idem m)
    have hz2 : M.idem (abZSmul M.ab b (M.ab.add m (M.ab.neg (M.idem m)))) =
               abZSmul M.ab b (M.idem (M.ab.add m (M.ab.neg (M.idem m)))) :=
      abZSmul_hom idemAb b (M.ab.add m (M.ab.neg (M.idem m)))
    change M.ab.add (abZSmul M.ab a (M.idem m)) (abZSmul M.ab 0 _) =
           M.idem (M.ab.add (abZSmul M.ab a (M.idem m))
                            (abZSmul M.ab b (M.ab.add m (M.ab.neg (M.idem m)))))
    rw [M.idem_add, hz1, hz2, M.idem_idem, h1, h2 b]
    rfl

private theorem idemFreeHomOf_eval (M : IdemMod) (m : M.ab.Carrier) :
    (idemFreeHomOf M m).toFun (1, 1) = m := by
  change M.ab.add (M.ab.add (M.idem m) M.ab.zero)
           (M.ab.add (M.ab.add m (M.ab.neg (M.idem m))) M.ab.zero) = m
  rw [ab_add_zero, ab_add_zero, M.ab.add_comm (M.idem m), M.ab.add_assoc,
      ab_neg_add, ab_add_zero]

private theorem idemFreeHom_ext (M : IdemMod) (f g : IdemHom idemFree M)
    (h : f.toFun (1, 1) = g.toFun (1, 1)) : f = g := by
  have heq : ∀ (k : IdemHom idemFree M) (p : idemFree.ab.Carrier),
      k.toFun p = (idemFreeHomOf M (k.toFun (1, 1))).toFun p := fun k p => by
    rcases p with ⟨a, b⟩
    let kAb : AbHom idemFree.ab M.ab := ⟨k.toFun, k.map_add⟩
    let e10 : idemFree.ab.Carrier := (1, 0)
    let e01 : idemFree.ab.Carrier := (0, 1)
    let e11 : idemFree.ab.Carrier := (1, 1)
    have hp : ((a, b) : idemFree.ab.Carrier) =
              idemFree.ab.add (abZSmul idemFree.ab a e10) (abZSmul idemFree.ab b e01) := by
      have hz1 : ∀ z : Int, abZSmul idemFree.ab z e10 = (z, 0) := fun z => by
        have hn : ∀ n : Nat, abNSmul idemFree.ab n e10 = ((n : Int), 0) := fun n => by
          induction n with
          | zero => rfl
          | succ m ih =>
            dsimp only [abNSmul]; rw [ih]; apply Prod.ext <;> dsimp only [idemFree, e10] <;> omega
        cases z with
        | ofNat n => exact hn n
        | negSucc n =>
          dsimp only [abZSmul]; rw [hn (n + 1)]; apply Prod.ext <;> dsimp only [idemFree] <;> omega
      have hz2 : ∀ z : Int, abZSmul idemFree.ab z e01 = (0, z) := fun z => by
        have hn : ∀ n : Nat, abNSmul idemFree.ab n e01 = (0, (n : Int)) := fun n => by
          induction n with
          | zero => rfl
          | succ m ih =>
            dsimp only [abNSmul]; rw [ih]; apply Prod.ext <;> dsimp only [idemFree, e01] <;> omega
        cases z with
        | ofNat n => exact hn n
        | negSucc n =>
          dsimp only [abZSmul]; rw [hn (n + 1)]; apply Prod.ext <;> dsimp only [idemFree] <;> omega
      rw [hz1, hz2]; apply Prod.ext <;> dsimp only [idemFree] <;> omega
    have h10 : k.toFun e10 = M.idem (k.toFun e11) := k.map_idem e11
    have h01 : k.toFun e01 = M.ab.add (k.toFun e11) (M.ab.neg (M.idem (k.toFun e11))) := by
      have hsum : idemFree.ab.add e10 e01 = e11 := rfl
      have hk := congrArg k.toFun hsum
      rw [k.map_add, h10] at hk
      have hk2 := congrArg (fun t => M.ab.add t (M.ab.neg (M.idem (k.toFun e11)))) hk
      rw [M.ab.add_comm (M.idem _), M.ab.add_assoc, M.ab.add_neg, ab_add_zero] at hk2
      exact hk2
    have hka : k.toFun (abZSmul idemFree.ab a e10) = abZSmul M.ab a (k.toFun e10) :=
      abZSmul_hom kAb a e10
    have hkb : k.toFun (abZSmul idemFree.ab b e01) = abZSmul M.ab b (k.toFun e01) :=
      abZSmul_hom kAb b e01
    conv => lhs; rw [hp, k.map_add, hka, hkb, h10, h01]
    rfl
  apply idemHom_ext
  intro p
  rw [heq f p, heq g p, h]

private theorem idemFree_compact : IsCompact idemCat idemFree := by
  intro I decI X
  let evHom : ∀ i : I, AbHom (idemCat.Hom idemFree (X i)) (X i).ab :=
    fun i => { toFun := fun f => f.toFun (1, 1), map_add := fun _ _ => rfl }
  have hcomp_eval : ∀ L : List (Sigma fun i : I => (idemCat.Hom idemFree (X i)).Carrier),
      (compactMap idemCat idemFree I decI X (Quot.mk _ L)).toFun (1, 1) =
      Quot.mk (abDSRel decI (fun i => (X i).ab)) (L.map (abDSMapEntry evHom)) := fun L => by
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨i, f⟩
      change (idemCoprod I decI X).ab.add
        (abDSIncl decI (fun j => (X j).ab) i (f.toFun (1, 1)))
        ((compactMap idemCat idemFree I decI X (Quot.mk _ tl)).toFun (1, 1)) = _
      rw [ih]; rfl
  constructor
  · intro a b hab
    refine Quot.inductionOn a (fun L1 hab => Quot.inductionOn b (fun L2 hab =>
      Quot.sound fun j => by
        have hev := congrArg (fun (f : (idemCat.Hom idemFree (idemCoprod I decI X)).Carrier) =>
          f.toFun (1, 1)) hab
        rw [hcomp_eval L1, hcomp_eval L2] at hev
        have hj := congrArg (abDSCoord decI (fun i => (X i).ab) j) hev
        change abDSEval decI (fun i => (X i).ab) (L1.map (abDSMapEntry evHom)) j =
               abDSEval decI (fun i => (X i).ab) (L2.map (abDSMapEntry evHom)) j at hj
        rw [abDSEval_map, abDSEval_map] at hj
        exact idemFreeHom_ext (X j) _ _ hj) hab) hab
  · intro h
    have hex : ∀ y : (idemCoprod I decI X).ab.Carrier, y = h.toFun (1, 1) →
        ∃ a, compactMap idemCat idemFree I decI X a = h := fun y =>
      Quot.inductionOn y fun L hEq => by
        let L' : List (Sigma fun i : I => (idemCat.Hom idemFree (X i)).Carrier) :=
          L.map (fun (p : Sigma fun i : I => (X i).ab.Carrier) => (⟨p.1, idemFreeHomOf (X p.1) p.2⟩ : Sigma fun i : I => (idemCat.Hom idemFree (X i)).Carrier))
        refine ⟨Quot.mk _ L', ?_⟩
        apply idemFreeHom_ext
        rw [hcomp_eval L', ← hEq]
        apply Quot.sound; intro j
        have hmap : ∀ M : List (Sigma fun i : I => (X i).ab.Carrier),
            (M.map (fun (p : Sigma fun i : I => (X i).ab.Carrier) =>
              (⟨p.1, idemFreeHomOf (X p.1) p.2⟩ :
                Sigma fun i : I => (idemCat.Hom idemFree (X i)).Carrier))).map
              (abDSMapEntry evHom) = M := fun M => by
          induction M with
          | nil => rfl
          | cons hd tl ih =>
            rcases hd with ⟨i, x⟩
            change Sigma.mk i ((idemFreeHomOf (X i) x).toFun (1, 1)) :: _ = Sigma.mk i x :: tl
            rw [idemFreeHomOf_eval (X i) x, ih]
        rw [hmap L]
    exact hex (h.toFun (1, 1)) rfl

private theorem idemFree_biproduct :
    IsBiproduct idemCat idemSummand idemComp idemFree := by
  let iA : IdemHom idemSummand idemFree :=
    { toFun := fun x => (x, 0), map_add := fun _ _ => rfl, map_idem := fun _ => rfl }
  let iB : IdemHom idemComp idemFree :=
    { toFun := fun x => (0, x), map_add := fun _ _ => rfl, map_idem := fun _ => rfl }
  let pA : IdemHom idemFree idemSummand :=
    { toFun := fun p => p.1, map_add := fun _ _ => rfl, map_idem := fun _ => rfl }
  let pB : IdemHom idemFree idemComp :=
    { toFun := fun p => p.2, map_add := fun _ _ => rfl, map_idem := fun _ => rfl }
  refine ⟨iA, iB, pA, pB, rfl, rfl, rfl, rfl, ?_⟩
  apply idemHom_ext; intro p
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> dsimp only [idemFree, idemCat, idemHomGrp, iA, iB, pA, pB] <;> omega

private theorem idemSummand_retract : IsRetract idemCat idemSummand idemFree := by
  rcases idemFree_biproduct with ⟨iA, _, pA, _, h, _, _, _, _⟩
  exact ⟨iA, pA, h⟩

private theorem idemSummand_compact : IsCompact idemCat idemSummand :=
  compact_retract idemCat idemSummand idemFree idemFree_compact idemSummand_retract

private def boolAbGrp : AbGrp where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_neg := fun a => by cases a <;> rfl

private def testPlus : IdemMod where
  ab := boolAbGrp
  idem := id
  idem_add := fun _ _ => rfl
  idem_idem := fun _ => rfl

private def testMinus : IdemMod where
  ab := boolAbGrp
  idem := fun _ => false
  idem_add := fun _ _ => rfl
  idem_idem := fun _ => rfl

private def intMod2 (z : Int) : Bool :=
  if z % 2 = 0 then false else true

private theorem intMod2_add (a b : Int) : intMod2 (a + b) = xor (intMod2 a) (intMod2 b) := by
  dsimp only [intMod2]
  have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases h1 with ha | ha <;> rcases h2 with hb | hb
  · have h3 : (a + b) % 2 = 0 := by omega
    rw [if_pos h3, if_pos ha, if_pos hb]; rfl
  · have h3 : (a + b) % 2 = 1 := by omega
    rw [if_neg (by omega : ¬ (a + b) % 2 = 0), if_pos ha, if_neg (by omega : ¬ b % 2 = 0)]; rfl
  · have h3 : (a + b) % 2 = 1 := by omega
    rw [if_neg (by omega : ¬ (a + b) % 2 = 0), if_neg (by omega : ¬ a % 2 = 0), if_pos hb]; rfl
  · have h3 : (a + b) % 2 = 0 := by omega
    rw [if_pos h3, if_neg (by omega : ¬ a % 2 = 0), if_neg (by omega : ¬ b % 2 = 0)]; rfl

private theorem bool_hom_int_ext (f g : Int → Bool)
    (hf : ∀ x y, f (x + y) = xor (f x) (f y))
    (hg : ∀ x y, g (x + y) = xor (g x) (g y))
    (h1 : f 1 = g 1) : f = g := by
  have h0 : ∀ h : Int → Bool, (∀ x y, h (x + y) = xor (h x) (h y)) → h 0 = false := fun h hh => by
    have hz := hh 0 0; rw [Int.zero_add] at hz
    cases h0v : h 0 <;> rw [h0v] at hz <;> cases hz
  have hneg : ∀ h : Int → Bool, (∀ x y, h (x + y) = xor (h x) (h y)) →
      ∀ x, h (-x) = h x := fun h hh x => by
    have hz := hh x (-x); rw [Int.add_right_neg, h0 h hh] at hz
    cases hx : h x <;> cases hnx : h (-x) <;> rw [hx, hnx] at hz <;> cases hz
  have hnat : ∀ n : Nat, f (n : Int) = g (n : Int) := fun n => by
    induction n with
    | zero => exact (h0 f hf).trans (h0 g hg).symm
    | succ k ih =>
      have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk, hf, hg, ih, h1]
  funext z
  cases z with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hk : Int.negSucc n = -(((n + 1 : Nat) : Int)) := by omega
    rw [hk, hneg f hf, hneg g hg, hnat (n + 1)]

private theorem idemFreePow_hom_testPlus (n : Nat) :
    ∃ (toF : IdemHom (idemFreePow n) testPlus → (Fin n → Bool))
      (ofF : (Fin n → Bool) → IdemHom (idemFreePow n) testPlus),
      (∀ f, ofF (toF f) = f) ∧ (∀ v, toF (ofF v) = v) := by
  induction n with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i,
            fun _ => { toFun := fun _ => false, map_add := fun _ _ => rfl, map_idem := fun _ => rfl },
            fun f => ?_, fun v => funext fun i => Fin.elim0 i⟩
    apply idemHom_ext; intro u; cases u
    exact (ab_hom_zero ⟨f.toFun, f.map_add⟩).symm
  | succ k ih =>
    rcases ih with ⟨toK, ofK, hlo, hro⟩
    let toF : IdemHom (idemFreePow (k + 1)) testPlus → (Fin (k + 1) → Bool) := fun f i =>
      match hi : i.1 with
      | 0 => f.toFun ((1, 0), (idemFreePow k).ab.zero)
      | j + 1 => toK
        { toFun := fun y => f.toFun ((0, 0), y)
          map_add := fun y1 y2 => f.map_add ((0, 0), y1) ((0, 0), y2)
          map_idem := fun y => f.map_idem ((0, 0), y) } ⟨j, by omega⟩
    let ofF : (Fin (k + 1) → Bool) → IdemHom (idemFreePow (k + 1)) testPlus := fun v =>
      let tail := ofK (fun j => v ⟨j.1 + 1, by omega⟩)
      { toFun := fun p => xor (if v ⟨0, by omega⟩ then intMod2 p.1.1 else false) (tail.toFun p.2)
        map_add := fun p q => by
          dsimp only [idemFreePow, idemSum, idemFree, testPlus, boolAbGrp]
          rw [tail.map_add, intMod2_add]
          cases v ⟨0, by omega⟩ <;> cases intMod2 p.1.1 <;> cases intMod2 q.1.1 <;>
            cases (tail.toFun p.2 : Bool) <;> cases (tail.toFun q.2 : Bool) <;> rfl
        map_idem := fun p => by
          dsimp only [idemFreePow, idemSum, idemFree, testPlus, boolAbGrp]
          rw [tail.map_idem]; rfl }
    refine ⟨toF, ofF, ?_, ?_⟩
    · intro f
      let fTail : IdemHom (idemFreePow k) testPlus :=
        { toFun := fun y => f.toFun ((0, 0), y)
          map_add := fun y1 y2 => f.map_add ((0, 0), y1) ((0, 0), y2)
          map_idem := fun y => f.map_idem ((0, 0), y) }
      have hfTail : ofK (toK fTail) = fTail := hlo fTail
      have h01 : f.toFun ((0, 1), (idemFreePow k).ab.zero) = false := by
        have h1 := f.map_idem ((0, 1), (idemFreePow k).ab.zero)
        have hz0 : (idemFreePow k).idem (idemFreePow k).ab.zero = (idemFreePow k).ab.zero :=
          ab_hom_zero ⟨(idemFreePow k).idem, (idemFreePow k).idem_add⟩
        have h00 : f.toFun ((0, 0), (idemFreePow k).ab.zero) = false :=
          ab_hom_zero ⟨f.toFun, f.map_add⟩
        change f.toFun ((0, 0), (idemFreePow k).idem (idemFreePow k).ab.zero) =
               f.toFun ((0, 1), (idemFreePow k).ab.zero) at h1
        rw [hz0, h00] at h1
        exact h1.symm
      have h0y : ∀ b : Int, f.toFun ((0, b), (idemFreePow k).ab.zero) = false := fun b => by
        have heq := bool_hom_int_ext
          (fun x => f.toFun ((0, x), (idemFreePow k).ab.zero))
          (fun _ => false)
          (fun x y => by
            have h := f.map_add ((0, x), (idemFreePow k).ab.zero) ((0, y), (idemFreePow k).ab.zero)
            dsimp only [idemFreePow, idemSum, idemFree] at h
            rw [(idemFreePow k).ab.zero_add] at h
            exact h)
          (fun _ _ => rfl) h01
        exact congrFun heq b
      let c0 : Bool := f.toFun ((1, 0), (idemFreePow k).ab.zero)
      have hx0 : ∀ a : Int, f.toFun ((a, 0), (idemFreePow k).ab.zero) =
          (if c0 then intMod2 a else false) := fun a => by
        have heq := bool_hom_int_ext
          (fun x => f.toFun ((x, 0), (idemFreePow k).ab.zero))
          (fun x => if c0 then intMod2 x else false)
          (fun x y => by
            have h := f.map_add ((x, 0), (idemFreePow k).ab.zero) ((y, 0), (idemFreePow k).ab.zero)
            dsimp only [idemFreePow, idemSum, idemFree] at h
            rw [(idemFreePow k).ab.zero_add] at h
            exact h)
          (fun x y => by rw [intMod2_add]; cases c0 <;> rfl)
          (by change c0 = (if c0 then intMod2 1 else false); cases c0 <;> rfl)
        exact congrFun heq a
      apply idemHom_ext; intro p
      rcases p with ⟨⟨a, b⟩, y⟩
      have hsp1 : (((a, b), y) : (idemFreePow (k + 1)).ab.Carrier) =
          (idemFreePow (k + 1)).ab.add ((a, b), (idemFreePow k).ab.zero) ((0, 0), y) := by
        apply Prod.ext
        · apply Prod.ext <;> dsimp only [idemFreePow, idemSum, idemFree] <;> omega
        · exact ((idemFreePow k).ab.zero_add y).symm
      have hsp2 : (((a, b), (idemFreePow k).ab.zero) : (idemFreePow (k + 1)).ab.Carrier) =
          (idemFreePow (k + 1)).ab.add ((a, 0), (idemFreePow k).ab.zero)
                                       ((0, b), (idemFreePow k).ab.zero) := by
        apply Prod.ext
        · apply Prod.ext <;> dsimp only [idemFreePow, idemSum, idemFree] <;> omega
        · exact ((idemFreePow k).ab.zero_add _).symm
      have htf : f.toFun ((a, b), y) =
          xor (if c0 then intMod2 a else false) (fTail.toFun y) := by
        have hs1 : f.toFun ((a, b), y) =
            xor (f.toFun ((a, b), (idemFreePow k).ab.zero)) (fTail.toFun y) :=
          (congrArg f.toFun hsp1).trans (f.map_add ((a, b), (idemFreePow k).ab.zero) ((0, 0), y))
        have hs2 : f.toFun ((a, b), (idemFreePow k).ab.zero) =
            xor (f.toFun ((a, 0), (idemFreePow k).ab.zero)) (f.toFun ((0, b), (idemFreePow k).ab.zero)) :=
          (congrArg f.toFun hsp2).trans
            (f.map_add ((a, 0), (idemFreePow k).ab.zero) ((0, b), (idemFreePow k).ab.zero))
        rw [hs1, hs2, hx0 a, h0y b]
        cases (if c0 then intMod2 a else false) <;> rfl
      dsimp only [ofF, toF]
      have htail_eq : (ofK (fun j => toK fTail j)).toFun y = fTail.toFun y :=
        congrFun (congrArg IdemHom.toFun hfTail) y
      rw [htail_eq, htf]
    · intro v
      funext i
      rcases i with ⟨idx, hidx⟩
      cases idx with
      | zero =>
        dsimp only [toF, ofF]
        have h0 : (ofK (fun j => v ⟨j.1 + 1, by omega⟩)).toFun (idemFreePow k).ab.zero = false :=
          ab_hom_zero ⟨(ofK _).toFun, (ofK _).map_add⟩
        rw [h0]
        cases v ⟨0, hidx⟩ <;> rfl
      | succ j =>
        dsimp only [toF, ofF]
        have hsub :
            { toFun := fun y =>
                xor (if v ⟨0, by omega⟩ then intMod2 0 else false)
                    ((ofK (fun l => v ⟨l.1 + 1, by omega⟩)).toFun y)
              map_add := fun y1 y2 => (ofF v).map_add ((0, 0), y1) ((0, 0), y2)
              map_idem := fun y => (ofF v).map_idem ((0, 0), y) :
              IdemHom (idemFreePow k) testPlus } =
            ofK (fun l => v ⟨l.1 + 1, by omega⟩) := by
          apply idemHom_ext; intro y
          dsimp only
          cases v ⟨0, by omega⟩ <;> cases ((ofK (fun l => v ⟨l.1 + 1, by omega⟩)).toFun y : Bool) <;> rfl
        rw [hsub, hro]

private theorem idemFreePow_hom_testMinus (n : Nat) :
    ∃ (toF : IdemHom (idemFreePow n) testMinus → (Fin n → Bool))
      (ofF : (Fin n → Bool) → IdemHom (idemFreePow n) testMinus),
      (∀ f, ofF (toF f) = f) ∧ (∀ v, toF (ofF v) = v) := by
  induction n with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i,
            fun _ => { toFun := fun _ => false, map_add := fun _ _ => rfl, map_idem := fun _ => rfl },
            fun f => ?_, fun v => funext fun i => Fin.elim0 i⟩
    apply idemHom_ext; intro u; cases u
    exact (ab_hom_zero ⟨f.toFun, f.map_add⟩).symm
  | succ k ih =>
    rcases ih with ⟨toK, ofK, hlo, hro⟩
    let toF : IdemHom (idemFreePow (k + 1)) testMinus → (Fin (k + 1) → Bool) := fun f i =>
      match hi : i.1 with
      | 0 => f.toFun ((0, 1), (idemFreePow k).ab.zero)
      | j + 1 => toK
        { toFun := fun y => f.toFun ((0, 0), y)
          map_add := fun y1 y2 => f.map_add ((0, 0), y1) ((0, 0), y2)
          map_idem := fun y => f.map_idem ((0, 0), y) } ⟨j, by omega⟩
    let ofF : (Fin (k + 1) → Bool) → IdemHom (idemFreePow (k + 1)) testMinus := fun v =>
      let tail := ofK (fun j => v ⟨j.1 + 1, by omega⟩)
      { toFun := fun p => xor (if v ⟨0, by omega⟩ then intMod2 p.1.2 else false) (tail.toFun p.2)
        map_add := fun p q => by
          dsimp only [idemFreePow, idemSum, idemFree, testMinus, boolAbGrp]
          rw [tail.map_add, intMod2_add]
          cases v ⟨0, by omega⟩ <;> cases intMod2 p.1.2 <;> cases intMod2 q.1.2 <;>
            cases (tail.toFun p.2 : Bool) <;> cases (tail.toFun q.2 : Bool) <;> rfl
        map_idem := fun p => by
          dsimp only [idemFreePow, idemSum, idemFree, testMinus, boolAbGrp]
          rw [tail.map_idem]
          cases v ⟨0, by omega⟩ <;> rfl }
    refine ⟨toF, ofF, ?_, ?_⟩
    · intro f
      let fTail : IdemHom (idemFreePow k) testMinus :=
        { toFun := fun y => f.toFun ((0, 0), y)
          map_add := fun y1 y2 => f.map_add ((0, 0), y1) ((0, 0), y2)
          map_idem := fun y => f.map_idem ((0, 0), y) }
      have hfTail : ofK (toK fTail) = fTail := hlo fTail
      have h10 : f.toFun ((1, 0), (idemFreePow k).ab.zero) = false := by
        have h1 := f.map_idem ((1, 0), (idemFreePow k).ab.zero)
        have hz0 : (idemFreePow k).idem (idemFreePow k).ab.zero = (idemFreePow k).ab.zero :=
          ab_hom_zero ⟨(idemFreePow k).idem, (idemFreePow k).idem_add⟩
        change f.toFun ((1, 0), (idemFreePow k).idem (idemFreePow k).ab.zero) = false at h1
        rw [hz0] at h1
        exact h1
      have hx0 : ∀ a : Int, f.toFun ((a, 0), (idemFreePow k).ab.zero) = false := fun a => by
        have heq := bool_hom_int_ext
          (fun x => f.toFun ((x, 0), (idemFreePow k).ab.zero))
          (fun _ => false)
          (fun x y => by
            have h := f.map_add ((x, 0), (idemFreePow k).ab.zero) ((y, 0), (idemFreePow k).ab.zero)
            dsimp only [idemFreePow, idemSum, idemFree] at h
            rw [(idemFreePow k).ab.zero_add] at h
            exact h)
          (fun _ _ => rfl) h10
        exact congrFun heq a
      let c0 : Bool := f.toFun ((0, 1), (idemFreePow k).ab.zero)
      have h0y : ∀ b : Int, f.toFun ((0, b), (idemFreePow k).ab.zero) =
          (if c0 then intMod2 b else false) := fun b => by
        have heq := bool_hom_int_ext
          (fun x => f.toFun ((0, x), (idemFreePow k).ab.zero))
          (fun x => if c0 then intMod2 x else false)
          (fun x y => by
            have h := f.map_add ((0, x), (idemFreePow k).ab.zero) ((0, y), (idemFreePow k).ab.zero)
            dsimp only [idemFreePow, idemSum, idemFree] at h
            rw [(idemFreePow k).ab.zero_add] at h
            exact h)
          (fun x y => by rw [intMod2_add]; cases c0 <;> rfl)
          (by change c0 = (if c0 then intMod2 1 else false); cases c0 <;> rfl)
        exact congrFun heq b
      apply idemHom_ext; intro p
      rcases p with ⟨⟨a, b⟩, y⟩
      have hsp1 : (((a, b), y) : (idemFreePow (k + 1)).ab.Carrier) =
          (idemFreePow (k + 1)).ab.add ((a, b), (idemFreePow k).ab.zero) ((0, 0), y) := by
        apply Prod.ext
        · apply Prod.ext <;> dsimp only [idemFreePow, idemSum, idemFree] <;> omega
        · exact ((idemFreePow k).ab.zero_add y).symm
      have hsp2 : (((a, b), (idemFreePow k).ab.zero) : (idemFreePow (k + 1)).ab.Carrier) =
          (idemFreePow (k + 1)).ab.add ((a, 0), (idemFreePow k).ab.zero)
                                       ((0, b), (idemFreePow k).ab.zero) := by
        apply Prod.ext
        · apply Prod.ext <;> dsimp only [idemFreePow, idemSum, idemFree] <;> omega
        · exact ((idemFreePow k).ab.zero_add _).symm
      have htf : f.toFun ((a, b), y) =
          xor (if c0 then intMod2 b else false) (fTail.toFun y) := by
        have hs1 : f.toFun ((a, b), y) =
            xor (f.toFun ((a, b), (idemFreePow k).ab.zero)) (fTail.toFun y) :=
          (congrArg f.toFun hsp1).trans (f.map_add ((a, b), (idemFreePow k).ab.zero) ((0, 0), y))
        have hs2 : f.toFun ((a, b), (idemFreePow k).ab.zero) =
            xor (f.toFun ((a, 0), (idemFreePow k).ab.zero)) (f.toFun ((0, b), (idemFreePow k).ab.zero)) :=
          (congrArg f.toFun hsp2).trans
            (f.map_add ((a, 0), (idemFreePow k).ab.zero) ((0, b), (idemFreePow k).ab.zero))
        rw [hs1, hs2, hx0 a, h0y b]
        cases (if c0 then intMod2 b else false) <;> rfl
      dsimp only [ofF, toF]
      have htail_eq : (ofK (fun j => toK fTail j)).toFun y = fTail.toFun y :=
        congrFun (congrArg IdemHom.toFun hfTail) y
      rw [htail_eq, htf]
    · intro v
      funext i
      rcases i with ⟨idx, hidx⟩
      cases idx with
      | zero =>
        dsimp only [toF, ofF]
        have h0 : (ofK (fun j => v ⟨j.1 + 1, by omega⟩)).toFun (idemFreePow k).ab.zero = false :=
          ab_hom_zero ⟨(ofK _).toFun, (ofK _).map_add⟩
        rw [h0]
        cases v ⟨0, hidx⟩ <;> rfl
      | succ j =>
        dsimp only [toF, ofF]
        have hsub :
            { toFun := fun y =>
                xor (if v ⟨0, by omega⟩ then intMod2 0 else false)
                    ((ofK (fun l => v ⟨l.1 + 1, by omega⟩)).toFun y)
              map_add := fun y1 y2 => (ofF v).map_add ((0, 0), y1) ((0, 0), y2)
              map_idem := fun y => (ofF v).map_idem ((0, 0), y) :
              IdemHom (idemFreePow k) testMinus } =
            ofK (fun l => v ⟨l.1 + 1, by omega⟩) := by
          apply idemHom_ext; intro y
          dsimp only
          cases v ⟨0, by omega⟩ <;> cases ((ofK (fun l => v ⟨l.1 + 1, by omega⟩)).toFun y : Bool) <;> rfl
        rw [hsub, hro]

private theorem fin_pigeonhole :
    ∀ (a b : Nat) (f : Fin a → Fin b), (∀ x y, f x = f y → x = y) → a ≤ b := by
  intro a
  induction a with
  | zero => intro b _ _; exact Nat.zero_le b
  | succ k ih =>
    intro b f hinj
    cases b with
    | zero => exact Fin.elim0 (f ⟨0, by omega⟩)
    | succ b' =>
      let last : Fin (k + 1) := ⟨k, by omega⟩
      let g : Fin k → Fin b' := fun i =>
        let fi := f ⟨i.1, by omega⟩
        let fl := f last
        if _hlt : fi.1 < fl.1 then ⟨fi.1, by omega⟩
        else ⟨fi.1 - 1, by
          have hne : fi.1 ≠ fl.1 := fun heq => by
            have heqf : f ⟨i.1, by omega⟩ = f last := Fin.ext heq
            have hi := hinj ⟨i.1, by omega⟩ last heqf
            have : i.1 = k := congrArg Fin.val hi
            omega
          omega⟩
      have hginj : ∀ x y : Fin k, g x = g y → x = y := fun x y hxy => by
        dsimp only [g] at hxy
        have hval := congrArg Fin.val hxy
        have hnex : (f ⟨x.1, by omega⟩).1 ≠ (f last).1 := fun heq => by
          have hi := hinj ⟨x.1, by omega⟩ last (Fin.ext heq)
          have : x.1 = k := congrArg Fin.val hi
          omega
        have hney : (f ⟨y.1, by omega⟩).1 ≠ (f last).1 := fun heq => by
          have hi := hinj ⟨y.1, by omega⟩ last (Fin.ext heq)
          have : y.1 = k := congrArg Fin.val hi
          omega
        by_cases hx : (f ⟨x.1, by omega⟩).1 < (f last).1 <;>
          by_cases hy : (f ⟨y.1, by omega⟩).1 < (f last).1
        · rw [dif_pos hx, dif_pos hy] at hval
          dsimp only at hval
          have hi := hinj ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ (Fin.ext hval)
          exact Fin.ext (@congrArg (Fin (k + 1)) Nat _ _ Fin.val hi)
        · rw [dif_pos hx, dif_neg hy] at hval; dsimp only at hval; omega
        · rw [dif_neg hx, dif_pos hy] at hval; dsimp only at hval; omega
        · rw [dif_neg hx, dif_neg hy] at hval; dsimp only at hval
          have heq : (f ⟨x.1, by omega⟩).1 = (f ⟨y.1, by omega⟩).1 := by omega
          have hi := hinj ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ (Fin.ext heq)
          exact Fin.ext (@congrArg (Fin (k + 1)) Nat _ _ Fin.val hi)
      have hle := ih b' g hginj
      omega

private def boolVecToFin : ∀ n : Nat, (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, v =>
    let rest := boolVecToFin k (fun i => v ⟨i.1 + 1, by omega⟩)
    ⟨(if v ⟨0, by omega⟩ then 2 ^ k else 0) + rest.1, by
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      by_cases hv : v ⟨0, by omega⟩ = true
      · rw [if_pos hv]; omega
      · rw [if_neg hv]; omega⟩

private def finToBoolVec : ∀ n : Nat, Fin (2 ^ n) → (Fin n → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, x => fun i =>
    match hi : i.1 with
    | 0 => if x.1 < 2 ^ k then false else true
    | j + 1 =>
      finToBoolVec k
        ⟨if x.1 < 2 ^ k then x.1 else x.1 - 2 ^ k, by
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
          by_cases h : x.1 < 2 ^ k
          · rw [if_pos h]; exact h
          · rw [if_neg h]; omega⟩
        ⟨j, by omega⟩

private theorem finToBoolVec_boolVecToFin :
    ∀ (n : Nat) (v : Fin n → Bool), finToBoolVec n (boolVecToFin n v) = v := by
  intro n
  induction n with
  | zero => intro v; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro v
    funext i
    rcases i with ⟨idx, hidx⟩
    let rest := boolVecToFin k (fun j => v ⟨j.1 + 1, by omega⟩)
    cases idx with
    | zero =>
      dsimp only [finToBoolVec, boolVecToFin]
      by_cases hv : v ⟨0, hidx⟩ = true
      · simp only [hv, ↓reduceIte]; exact if_neg (by omega : ¬ 2 ^ k + rest.1 < 2 ^ k)
      · have hvf : v ⟨0, hidx⟩ = false := by cases h : v ⟨0, hidx⟩; rfl; exact False.elim (hv h)
        simp only [hvf, Bool.false_eq_true, ↓reduceIte]; exact if_pos (by omega : 0 + rest.1 < 2 ^ k)
    | succ j =>
      dsimp only [finToBoolVec, boolVecToFin]
      by_cases hv : v ⟨0, by omega⟩ = true
      · simp only [if_pos hv]
        have hnlt : ¬ 2 ^ k + rest.1 < 2 ^ k := by omega
        have heq : (⟨if 2 ^ k + rest.1 < 2 ^ k then 2 ^ k + rest.1 else 2 ^ k + rest.1 - 2 ^ k, by
            rw [if_neg hnlt]; omega⟩ : Fin (2 ^ k)) = rest :=
          Fin.ext (by dsimp only; rw [if_neg hnlt]; omega)
        rw [heq, ih]
      · simp only [if_neg hv]
        have hlt : 0 + rest.1 < 2 ^ k := by omega
        have heq : (⟨if 0 + rest.1 < 2 ^ k then 0 + rest.1 else 0 + rest.1 - 2 ^ k, by
            rw [if_pos hlt]; exact hlt⟩ : Fin (2 ^ k)) = rest :=
          Fin.ext (by dsimp only; rw [if_pos hlt]; omega)
        rw [heq, ih]

private theorem boolVecToFin_finToBoolVec :
    ∀ (n : Nat) (x : Fin (2 ^ n)), boolVecToFin n (finToBoolVec n x) = x := by
  intro n
  induction n with
  | zero => intro x; apply Fin.ext; omega
  | succ k ih =>
    intro x
    apply Fin.ext
    dsimp only [boolVecToFin, finToBoolVec]
    by_cases hlt : x.1 < 2 ^ k
    · have hrec : (boolVecToFin k (finToBoolVec k ⟨x.1, hlt⟩)).1 = x.1 :=
        congrArg Fin.val (ih ⟨x.1, hlt⟩)
      simp only [if_pos hlt, Bool.false_eq_true, ↓reduceIte]
      change 0 + (boolVecToFin k (finToBoolVec k ⟨x.1, hlt⟩)).1 = x.1
      rw [hrec]
      omega
    · have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hlt2 : x.1 - 2 ^ k < 2 ^ k := by omega
      have hrec : (boolVecToFin k (finToBoolVec k ⟨x.1 - 2 ^ k, hlt2⟩)).1 = x.1 - 2 ^ k :=
        congrArg Fin.val (ih ⟨x.1 - 2 ^ k, hlt2⟩)
      simp only [if_neg hlt, ↓reduceIte]
      change 2 ^ k + (boolVecToFin k (finToBoolVec k ⟨x.1 - 2 ^ k, hlt2⟩)).1 = x.1
      rw [hrec]
      omega

private theorem idemSummand_not_stably_free (k m : Nat) :
    ¬ IsIso idemCat (idemSum idemSummand (idemFreePow k)) (idemFreePow m) := by
  intro hiso
  rcases hiso with ⟨f, g, hgf, hfg⟩
  rcases idemFreePow_hom_testPlus m with ⟨toPm, ofPm, hloPm, _⟩
  rcases idemFreePow_hom_testPlus k with ⟨toPk, ofPk, _, hroPk⟩
  rcases idemFreePow_hom_testMinus m with ⟨toMm, ofMm, _, hroMm⟩
  rcases idemFreePow_hom_testMinus k with ⟨toMk, ofMk, hloMk, _⟩
  let mkPlusHom : (Fin (k + 1) → Bool) → IdemHom (idemSum idemSummand (idemFreePow k)) testPlus :=
    fun v =>
      let tail := ofPk (fun j => v ⟨j.1 + 1, by omega⟩)
      { toFun := fun p => xor (if v ⟨0, by omega⟩ then intMod2 (p.1 : Int) else false) (tail.toFun p.2)
        map_add := fun p q => by
          dsimp only [idemSum, idemSummand, testPlus, boolAbGrp]
          rw [tail.map_add]
          let a : Int := p.1
          let b : Int := q.1
          change xor (if v ⟨0, by omega⟩ then intMod2 (a + b) else false)
                   (xor (tail.toFun p.2) (tail.toFun q.2)) =
                 xor (xor (if v ⟨0, by omega⟩ then intMod2 a else false) (tail.toFun p.2))
                     (xor (if v ⟨0, by omega⟩ then intMod2 b else false) (tail.toFun q.2))
          rw [intMod2_add]
          cases v ⟨0, by omega⟩ <;> cases intMod2 a <;> cases intMod2 b <;>
            cases (tail.toFun p.2 : Bool) <;> cases (tail.toFun q.2 : Bool) <;> rfl
        map_idem := fun p => by
          dsimp only [idemSum, idemSummand, testPlus, boolAbGrp]
          rw [tail.map_idem]; rfl }
  let injP : (Fin (k + 1) → Bool) → (Fin m → Bool) := fun v =>
    toPm (idemCat.comp (mkPlusHom v) g)
  have hinjP : ∀ v1 v2, injP v1 = injP v2 → v1 = v2 := fun v1 v2 hEq => by
    have hcomp : idemCat.comp (mkPlusHom v1) g = idemCat.comp (mkPlusHom v2) g :=
      (hloPm (idemCat.comp (mkPlusHom v1) g)).symm.trans
        ((congrArg ofPm hEq).trans (hloPm (idemCat.comp (mkPlusHom v2) g)))
    have hS : mkPlusHom v1 = mkPlusHom v2 := by
      have h2 : idemCat.comp (mkPlusHom v1) (idemCat.comp g f) =
                idemCat.comp (mkPlusHom v2) (idemCat.comp g f) :=
        congrArg (fun h => idemCat.comp h f) hcomp
      rw [hgf] at h2
      exact h2
    have hSp : ∀ p : (idemSum idemSummand (idemFreePow k)).ab.Carrier,
        (mkPlusHom v1).toFun p = (mkPlusHom v2).toFun p := fun p =>
      congrFun (congrArg IdemHom.toFun hS) p
    funext i
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      have h0 := hSp ((1 : Int), (idemFreePow k).ab.zero)
      dsimp only [mkPlusHom] at h0
      have hz1 : (ofPk (fun j => v1 ⟨j.1 + 1, by omega⟩)).toFun (idemFreePow k).ab.zero = false :=
        ab_hom_zero ⟨(ofPk _).toFun, (ofPk _).map_add⟩
      have hz2 : (ofPk (fun j => v2 ⟨j.1 + 1, by omega⟩)).toFun (idemFreePow k).ab.zero = false :=
        ab_hom_zero ⟨(ofPk _).toFun, (ofPk _).map_add⟩
      rw [hz1, hz2] at h0
      cases hv1 : v1 ⟨0, hidx⟩ <;> cases hv2 : v2 ⟨0, hidx⟩ <;>
        rw [hv1, hv2] at h0 <;> cases h0
    | succ j =>
      have ht : ofPk (fun l => v1 ⟨l.1 + 1, by omega⟩) = ofPk (fun l => v2 ⟨l.1 + 1, by omega⟩) := by
        apply idemHom_ext; intro y
        have hy := hSp ((0 : Int), y)
        dsimp only [mkPlusHom] at hy
        have h0m : intMod2 0 = false := rfl
        rw [h0m] at hy
        cases hv1 : v1 ⟨0, by omega⟩ <;> cases hv2 : v2 ⟨0, by omega⟩ <;>
          rw [hv1, hv2] at hy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;>
          cases h1y : ((ofPk (fun l => v1 ⟨l.1 + 1, by omega⟩)).toFun y : Bool) <;>
          cases h2y : ((ofPk (fun l => v2 ⟨l.1 + 1, by omega⟩)).toFun y : Bool) <;>
          rw [h1y, h2y] at hy <;> cases hy
      have ht2 := congrArg toPk ht
      rw [hroPk, hroPk] at ht2
      exact congrFun ht2 ⟨j, by omega⟩
  let injM : (Fin m → Bool) → (Fin k → Bool) := fun v =>
    let hm := ofMm v
    let hS := idemCat.comp hm f
    toMk
      { toFun := fun y => hS.toFun ((0 : Int), y)
        map_add := fun y1 y2 => hS.map_add ((0 : Int), y1) ((0 : Int), y2)
        map_idem := fun y => hS.map_idem ((0 : Int), y) }
  have hinjM : ∀ v1 v2, injM v1 = injM v2 → v1 = v2 := fun v1 v2 hEq => by
    have htail : ∀ y : (idemFreePow k).ab.Carrier,
        (idemCat.comp (ofMm v1) f).toFun ((0 : Int), y) =
        (idemCat.comp (ofMm v2) f).toFun ((0 : Int), y) := fun y => by
      have h1 := congrArg ofMk hEq
      rw [hloMk, hloMk] at h1
      exact congrFun (congrArg IdemHom.toFun h1) y
    have hS : idemCat.comp (ofMm v1) f = idemCat.comp (ofMm v2) f := by
      apply idemHom_ext; intro p
      rcases p with ⟨a, y⟩
      have hsp : ((a, y) : (idemSum idemSummand (idemFreePow k)).ab.Carrier) =
          (idemSum idemSummand (idemFreePow k)).ab.add (a, (idemFreePow k).ab.zero) ((0 : Int), y) := by
        apply Prod.ext
        · exact (Int.add_zero a).symm
        · exact ((idemFreePow k).ab.zero_add y).symm
      have ha0 : ∀ h : IdemHom (idemSum idemSummand (idemFreePow k)) testMinus,
          h.toFun (a, (idemFreePow k).ab.zero) = false := fun h => by
        have hi := h.map_idem (a, (idemFreePow k).ab.zero)
        have hz0 : (idemFreePow k).idem (idemFreePow k).ab.zero = (idemFreePow k).ab.zero :=
          ab_hom_zero ⟨(idemFreePow k).idem, (idemFreePow k).idem_add⟩
        change h.toFun (a, (idemFreePow k).idem (idemFreePow k).ab.zero) = false at hi
        rw [hz0] at hi
        exact hi
      let h1 : IdemHom (idemSum idemSummand (idemFreePow k)) testMinus := idemCat.comp (ofMm v1) f
      let h2 : IdemHom (idemSum idemSummand (idemFreePow k)) testMinus := idemCat.comp (ofMm v2) f
      have he1 : h1.toFun (a, y) = xor (h1.toFun (a, (idemFreePow k).ab.zero)) (h1.toFun ((0 : Int), y)) :=
        (congrArg h1.toFun hsp).trans (h1.map_add (a, (idemFreePow k).ab.zero) ((0 : Int), y))
      have he2 : h2.toFun (a, y) = xor (h2.toFun (a, (idemFreePow k).ab.zero)) (h2.toFun ((0 : Int), y)) :=
        (congrArg h2.toFun hsp).trans (h2.map_add (a, (idemFreePow k).ab.zero) ((0 : Int), y))
      change h1.toFun (a, y) = h2.toFun (a, y)
      rw [he1, he2, ha0 h1, ha0 h2, htail y]
    have hM : ofMm v1 = ofMm v2 := by
      have h1 : idemCat.comp (ofMm v1) (idemCat.comp f g) =
                idemCat.comp (ofMm v2) (idemCat.comp f g) :=
        congrArg (fun h => idemCat.comp h g) hS
      rw [hfg] at h1
      exact h1
    have h2 := congrArg toMm hM
    rw [hroMm, hroMm] at h2
    exact h2
  let phi : Fin (2 ^ (k + 1)) → Fin (2 ^ k) :=
    fun x => boolVecToFin k (injM (injP (finToBoolVec (k + 1) x)))
  have hphi : ∀ x y, phi x = phi y → x = y := fun x y hxy => by
    have h1 := congrArg (finToBoolVec k) hxy
    rw [finToBoolVec_boolVecToFin, finToBoolVec_boolVecToFin] at h1
    have h2 := hinjP _ _ (hinjM _ _ h1)
    have h3 := congrArg (boolVecToFin (k + 1)) h2
    rw [boolVecToFin_finToBoolVec, boolVecToFin_finToBoolVec] at h3
    exact h3
  have hle := fin_pigeonhole (2 ^ (k + 1)) (2 ^ k) phi hphi
  have hpos_all : ∀ n : Nat, 0 < 2 ^ n := fun n => by
    induction n with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih (by decide)
  have hpos : 0 < 2 ^ k := hpos_all k
  rw [Nat.pow_succ] at hle
  omega

/-! ## Section 5: Part 4 — Concrete Indecomposable Ring `Z[sqrt(-5)]` and Ideal `(2, 1+sqrt(-5))` -/

private theorem z5Hom_ext {M N : Z5Mod} {f g : Z5Hom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private theorem z5Mul_one_right (x : Z5) : z5Mul x (1, 0) = x := by
  dsimp only [z5Mul]; apply Prod.ext <;> dsimp only
  · rw [Int.mul_one, Int.mul_zero]; omega
  · rw [Int.mul_zero, Int.mul_one]; omega

private theorem z5Mul_comm (x y : Z5) : z5Mul x y = z5Mul y x := by
  dsimp only [z5Mul]; apply Prod.ext <;> dsimp only
  · rw [Int.mul_comm x.1 y.1, Int.mul_comm x.2 y.2]
  · rw [Int.mul_comm x.1 y.2, Int.mul_comm x.2 y.1, Int.add_comm]

private theorem z5FreePow1_hom_ext (M : Z5Mod) (f g : Z5Hom (z5FreePow 1) M)
    (h : f.toFun (fun _ => (1, 0)) = g.toFun (fun _ => (1, 0))) : f = g := by
  apply z5Hom_ext; intro v
  have hv : v = (z5FreePow 1).smul (v ⟨0, by decide⟩) (fun _ => (1, 0)) := by
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    rw [hi]; exact (z5Mul_one_right (v ⟨0, by decide⟩)).symm
  calc f.toFun v
      = f.toFun ((z5FreePow 1).smul (v ⟨0, by decide⟩) (fun _ => (1, 0))) := congrArg f.toFun hv
    _ = M.smul (v ⟨0, by decide⟩) (f.toFun (fun _ => (1, 0))) := f.map_smul _ _
    _ = M.smul (v ⟨0, by decide⟩) (g.toFun (fun _ => (1, 0))) := congrArg (M.smul _) h
    _ = g.toFun ((z5FreePow 1).smul (v ⟨0, by decide⟩) (fun _ => (1, 0))) := (g.map_smul _ _).symm
    _ = g.toFun v := congrArg g.toFun hv.symm

private def z5FreePow1HomOf (M : Z5Mod) (m : M.ab.Carrier) : Z5Hom (z5FreePow 1) M where
  toFun v := M.smul (v ⟨0, by decide⟩) m
  map_add v w := M.add_smul (v ⟨0, by decide⟩) (w ⟨0, by decide⟩) m
  map_smul r v := M.mul_smul r (v ⟨0, by decide⟩) m

private theorem z5FreePow1_compact : IsCompact z5ModCat (z5FreePow 1) := by
  intro I decI X
  let evHom : ∀ i : I, AbHom (z5ModCat.Hom (z5FreePow 1) (X i)) (X i).ab :=
    fun i => { toFun := fun f => f.toFun (fun _ => (1, 0)), map_add := fun _ _ => rfl }
  have hcomp_eval : ∀ L : List (Sigma fun i : I => (z5ModCat.Hom (z5FreePow 1) (X i)).Carrier),
      (compactMap z5ModCat (z5FreePow 1) I decI X (Quot.mk _ L)).toFun (fun _ => (1, 0)) =
      Quot.mk (abDSRel decI (fun i => (X i).ab)) (L.map (abDSMapEntry evHom)) := fun L => by
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨i, f⟩
      change (z5Coprod I decI X).ab.add
        (abDSIncl decI (fun j => (X j).ab) i (f.toFun (fun _ => (1, 0))))
        ((compactMap z5ModCat (z5FreePow 1) I decI X (Quot.mk _ tl)).toFun (fun _ => (1, 0))) = _
      rw [ih]; rfl
  constructor
  · intro a b hab
    refine Quot.inductionOn a (fun L1 hab => Quot.inductionOn b (fun L2 hab =>
      Quot.sound fun j => by
        have hev := congrArg (fun (f : (z5ModCat.Hom (z5FreePow 1) (z5Coprod I decI X)).Carrier) =>
          f.toFun (fun _ => (1, 0))) hab
        rw [hcomp_eval L1, hcomp_eval L2] at hev
        have hj := congrArg (abDSCoord decI (fun i => (X i).ab) j) hev
        change abDSEval decI (fun i => (X i).ab) (L1.map (abDSMapEntry evHom)) j =
               abDSEval decI (fun i => (X i).ab) (L2.map (abDSMapEntry evHom)) j at hj
        rw [abDSEval_map, abDSEval_map] at hj
        exact z5FreePow1_hom_ext (X j) _ _ hj) hab) hab
  · intro h
    have hex : ∀ y : (z5Coprod I decI X).ab.Carrier, y = h.toFun (fun _ => (1, 0)) →
        ∃ a, compactMap z5ModCat (z5FreePow 1) I decI X a = h := fun y =>
      Quot.inductionOn y fun L hEq => by
        let L' : List (Sigma fun i : I => (z5ModCat.Hom (z5FreePow 1) (X i)).Carrier) :=
          L.map (fun (p : Sigma fun i : I => (X i).ab.Carrier) => (⟨p.1, z5FreePow1HomOf (X p.1) p.2⟩ : Sigma fun i : I => (z5ModCat.Hom (z5FreePow 1) (X i)).Carrier))
        refine ⟨Quot.mk _ L', ?_⟩
        apply z5FreePow1_hom_ext
        rw [hcomp_eval L', ← hEq]
        apply Quot.sound; intro j
        have hmap : ∀ M : List (Sigma fun i : I => (X i).ab.Carrier),
            (M.map (fun (p : Sigma fun i : I => (X i).ab.Carrier) =>
              (⟨p.1, z5FreePow1HomOf (X p.1) p.2⟩ :
                Sigma fun i : I => (z5ModCat.Hom (z5FreePow 1) (X i)).Carrier))).map
              (abDSMapEntry evHom) = M := fun M => by
          induction M with
          | nil => rfl
          | cons hd tl ih =>
            rcases hd with ⟨i, x⟩
            change Sigma.mk i ((X i).smul (1, 0) x) :: _ = Sigma.mk i x :: tl
            rw [(X i).one_smul x, ih]
        rw [hmap L]
    exact hex (h.toFun (fun _ => (1, 0))) rfl

private theorem z5FreePow2_compact : IsCompact z5ModCat (z5FreePow 2) := by
  have hbip : IsBiproduct z5ModCat (z5FreePow 1) (z5FreePow 1) (z5FreePow 2) := by
    let iA : Z5Hom (z5FreePow 1) (z5FreePow 2) :=
      { toFun := fun v i => if i.1 = 0 then v ⟨0, by decide⟩ else (0, 0)
        map_add := fun v w => funext fun i => by
          dsimp only [z5FreePow]
          by_cases h : i.1 = 0
          · rw [if_pos h, if_pos h, if_pos h]
          · rw [if_neg h, if_neg h, if_neg h]; rfl
        map_smul := fun r v => funext fun i => by
          dsimp only [z5FreePow]
          by_cases h : i.1 = 0
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]; dsimp only [z5Mul]
            apply Prod.ext <;> dsimp only <;> rw [Int.mul_zero, Int.mul_zero] <;> rfl }
    let iB : Z5Hom (z5FreePow 1) (z5FreePow 2) :=
      { toFun := fun v i => if i.1 = 1 then v ⟨0, by decide⟩ else (0, 0)
        map_add := fun v w => funext fun i => by
          dsimp only [z5FreePow]
          by_cases h : i.1 = 1
          · rw [if_pos h, if_pos h, if_pos h]
          · rw [if_neg h, if_neg h, if_neg h]; rfl
        map_smul := fun r v => funext fun i => by
          dsimp only [z5FreePow]
          by_cases h : i.1 = 1
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]; dsimp only [z5Mul]
            apply Prod.ext <;> dsimp only <;> rw [Int.mul_zero, Int.mul_zero] <;> rfl }
    let pA : Z5Hom (z5FreePow 2) (z5FreePow 1) :=
      { toFun := fun w _ => w ⟨0, by decide⟩
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
    let pB : Z5Hom (z5FreePow 2) (z5FreePow 1) :=
      { toFun := fun w _ => w ⟨1, by decide⟩
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
    refine ⟨iA, iB, pA, pB, ?_, ?_, ?_, ?_, ?_⟩
    · apply z5Hom_ext; intro v; funext i; have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega); rw [hi]; rfl
    · apply z5Hom_ext; intro v; funext i; have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega); rw [hi]; rfl
    · apply z5Hom_ext; intro v; funext i; rfl
    · apply z5Hom_ext; intro v; funext i; rfl
    · apply z5Hom_ext; intro w; funext i
      rcases i with ⟨idx, hidx⟩
      cases idx with
      | zero =>
        change ((w ⟨0, by decide⟩).1 + 0, (w ⟨0, by decide⟩).2 + 0) = w ⟨0, hidx⟩
        apply Prod.ext <;> dsimp only <;> omega
      | succ j =>
        have hj : j = 0 := by omega
        subst hj
        change (0 + (w ⟨1, by decide⟩).1, 0 + (w ⟨1, by decide⟩).2) = w ⟨1, hidx⟩
        apply Prod.ext <;> dsimp only <;> omega
  exact compact_biproduct z5ModCat (z5FreePow 1) (z5FreePow 1) (z5FreePow 2)
    hbip z5FreePow1_compact z5FreePow1_compact

private theorem z5Ideal_retract : IsRetract z5ModCat z5Ideal (z5FreePow 2) := by
  let i : Z5Hom z5Ideal (z5FreePow 2) :=
    { toFun := fun x j =>
        if j.1 = 0 then (-x.1.1, -x.1.2)
        else ((x.1.1 + 5 * x.1.2) / 2, (x.1.2 - x.1.1) / 2)
      map_add := fun x y => funext fun j => by
        rcases x.2 with ⟨kx, hkx⟩; rcases y.2 with ⟨ky, hky⟩
        dsimp only [z5FreePow, z5Ideal]
        by_cases hj : j.1 = 0
        · rw [if_pos hj, if_pos hj, if_pos hj]
          apply Prod.ext <;> dsimp only <;> omega
        · rw [if_neg hj, if_neg hj, if_neg hj]
          apply Prod.ext <;> dsimp only <;> omega
      map_smul := fun r x => funext fun j => by
        rcases x.2 with ⟨k, hk⟩
        dsimp only [z5FreePow, z5Ideal]
        by_cases hj : j.1 = 0
        · rw [if_pos hj, if_pos hj]
          dsimp only [z5Mul]
          apply Prod.ext <;> dsimp only
          · rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]; omega
          · rw [Int.mul_neg, Int.mul_neg]; omega
        · rw [if_neg hj, if_neg hj]
          dsimp only [z5Mul]
          have h1 : x.1.1 = x.1.2 + 2 * k := by omega
          have hu : (x.1.1 + 5 * x.1.2) / 2 = 3 * x.1.2 + k := by omega
          have hv : (x.1.2 - x.1.1) / 2 = -k := by omega
          rw [hu, hv, h1]
          have h2a : r.1 * (2 * k) = 2 * (r.1 * k) := by
            rw [← Int.mul_assoc, Int.mul_comm r.1 2, Int.mul_assoc]
          have h2b : r.2 * (2 * k) = 2 * (r.2 * k) := by
            rw [← Int.mul_assoc, Int.mul_comm r.2 2, Int.mul_assoc]
          have h3a : r.1 * (3 * x.1.2) = 3 * (r.1 * x.1.2) := by
            rw [← Int.mul_assoc, Int.mul_comm r.1 3, Int.mul_assoc]
          have h3b : r.2 * (3 * x.1.2) = 3 * (r.2 * x.1.2) := by
            rw [← Int.mul_assoc, Int.mul_comm r.2 3, Int.mul_assoc]
          apply Prod.ext <;> dsimp only
          · simp only [Int.mul_add, Int.mul_neg]
            rw [h2a, h2b, h3a]; omega
          · simp only [Int.mul_add, Int.mul_neg]
            rw [h2a, h2b, h3b]; omega }
  let r : Z5Hom (z5FreePow 2) z5Ideal :=
    { toFun := fun v =>
        let u := z5Mul (2, 0) (v ⟨0, by decide⟩)
        let w := z5Mul (1, 1) (v ⟨1, by decide⟩)
        ⟨(u.1 + w.1, u.2 + w.2), by
          dsimp only [u, w, z5Mul]
          refine ⟨(v ⟨0, by decide⟩).1 - (v ⟨0, by decide⟩).2 - 3 * (v ⟨1, by decide⟩).2, ?_⟩
          simp only [Int.one_mul, Int.zero_mul]
          omega⟩
      map_add := fun v1 v2 => Subtype.ext (by
        dsimp only [z5FreePow, z5Ideal, z5Mul]
        apply Prod.ext <;> dsimp only <;>
          simp only [Int.mul_add, Int.one_mul, Int.zero_mul] <;> omega)
      map_smul := fun s v => Subtype.ext (by
        dsimp only [z5FreePow, z5Ideal, z5Mul]
        apply Prod.ext <;> dsimp only
        · simp only [Int.mul_add, Int.mul_sub, Int.one_mul, Int.zero_mul]
          have h2a : s.1 * (2 * (v ⟨0, by decide⟩).1) = 2 * (s.1 * (v ⟨0, by decide⟩).1) := by
            rw [← Int.mul_assoc, Int.mul_comm s.1 2, Int.mul_assoc]
          have h2b : s.2 * (2 * (v ⟨0, by decide⟩).2) = 2 * (s.2 * (v ⟨0, by decide⟩).2) := by
            rw [← Int.mul_assoc, Int.mul_comm s.2 2, Int.mul_assoc]
          have h5a : 5 * (s.1 * (v ⟨1, by decide⟩).2) = s.1 * (5 * (v ⟨1, by decide⟩).2) := by
            rw [← Int.mul_assoc, Int.mul_comm 5 s.1, Int.mul_assoc]
          rw [h2a, h2b, h5a]; omega
        · simp only [Int.mul_add, Int.mul_sub, Int.one_mul, Int.zero_mul]
          have h2a : s.1 * (2 * (v ⟨0, by decide⟩).2) = 2 * (s.1 * (v ⟨0, by decide⟩).2) := by
            rw [← Int.mul_assoc, Int.mul_comm s.1 2, Int.mul_assoc]
          have h2b : s.2 * (2 * (v ⟨0, by decide⟩).1) = 2 * (s.2 * (v ⟨0, by decide⟩).1) := by
            rw [← Int.mul_assoc, Int.mul_comm s.2 2, Int.mul_assoc]
          have h5b : 5 * (s.2 * (v ⟨1, by decide⟩).2) = s.2 * (5 * (v ⟨1, by decide⟩).2) := by
            rw [← Int.mul_assoc, Int.mul_comm 5 s.2, Int.mul_assoc]
          rw [h2a, h2b, h5b]; omega) }
  refine ⟨i, r, ?_⟩
  apply z5Hom_ext; intro x
  apply Subtype.ext
  rcases x.2 with ⟨k, hk⟩
  dsimp only [z5ModCat, i, r, z5Mul]
  apply Prod.ext <;> dsimp only <;>
    simp only [↓reduceIte, if_neg (by decide : ¬ (1 : Nat) = 0), Int.one_mul, Int.zero_mul] <;> omega

private theorem z5Ideal_compact : IsCompact z5ModCat z5Ideal :=
  compact_retract z5ModCat z5Ideal (z5FreePow 2) z5FreePow2_compact z5Ideal_retract

private def z5Norm (x : Z5) : Int :=
  x.1 * x.1 + 5 * (x.2 * x.2)

private theorem z5Norm_mul (x y : Z5) : z5Norm (z5Mul x y) = z5Norm x * z5Norm y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  dsimp only [z5Norm, z5Mul]
  have h1 : (a * c - 5 * (b * d)) * (a * c - 5 * (b * d)) =
            (a * a) * (c * c) - 10 * (a * b * c * d) + 25 * ((b * b) * (d * d)) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    have hca : c * a = a * c := Int.mul_comm c a
    have h5ac : a * (c * (5 * (b * d))) = 5 * (a * (b * (c * d))) := by
      rw [← Int.mul_assoc a c, Int.mul_comm (a * c), Int.mul_assoc 5, Int.mul_comm (b * d),
          Int.mul_assoc a c, ← Int.mul_assoc c b, Int.mul_comm c b, Int.mul_assoc b c]
    have h5bd : 5 * (b * (d * (a * c))) = 5 * (a * (b * (c * d))) := by
      rw [← Int.mul_assoc b d, Int.mul_comm (b * d), Int.mul_assoc a c,
          ← Int.mul_assoc c b, Int.mul_comm c b, Int.mul_assoc b c]
    have h25 : 5 * (b * (d * (5 * (b * d)))) = 25 * (b * (b * (d * d))) := by
      rw [← Int.mul_assoc b d, Int.mul_comm (b * d) (5 * (b * d)), Int.mul_assoc 5,
          ← Int.mul_assoc 5 5, Int.mul_assoc b d, ← Int.mul_assoc d b, Int.mul_comm d b,
          Int.mul_assoc b d]
      rfl
    have haacc : a * (c * (a * c)) = a * (a * (c * c)) := by
      rw [← Int.mul_assoc c a, hca, Int.mul_assoc a c]
    have h10 : 10 * (a * (b * (c * d))) = 5 * (a * (b * (c * d))) + 5 * (a * (b * (c * d))) := by omega
    rw [h5ac, h5bd, h25, haacc, h10]
    omega
  have h2 : 5 * ((a * d + b * c) * (a * d + b * c)) =
            5 * ((a * a) * (d * d)) + 10 * (a * b * c * d) + 5 * ((b * b) * (c * c)) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have hda : d * a = a * d := Int.mul_comm d a
    have hcb : c * b = b * c := Int.mul_comm c b
    have haadd : a * (d * (a * d)) = a * (a * (d * d)) := by
      rw [← Int.mul_assoc d a, hda, Int.mul_assoc a d]
    have hbbcc : b * (c * (b * c)) = b * (b * (c * c)) := by
      rw [← Int.mul_assoc c b, hcb, Int.mul_assoc b c]
    have habcd1 : a * (d * (b * c)) = a * (b * (c * d)) := by
      rw [← Int.mul_assoc d b, Int.mul_comm d b, Int.mul_assoc b d, Int.mul_comm d c]
    have habcd2 : b * (c * (a * d)) = a * (b * (c * d)) := by
      rw [← Int.mul_assoc c a, Int.mul_comm c a, Int.mul_assoc a c, ← Int.mul_assoc b a,
          Int.mul_comm b a, Int.mul_assoc a b]
    rw [haadd, hbbcc, habcd1, habcd2]
    omega
  have h3 : (a * a + 5 * (b * b)) * (c * c + 5 * (d * d)) =
            (a * a) * (c * c) + 5 * ((a * a) * (d * d)) +
            5 * ((b * b) * (c * c)) + 25 * ((b * b) * (d * d)) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h5a : a * (a * (5 * (d * d))) = 5 * (a * (a * (d * d))) := by
      have ha : ∀ u v : Int, u * (5 * v) = 5 * (u * v) := fun u v => by
        rw [← Int.mul_assoc, Int.mul_comm u 5, Int.mul_assoc]
      rw [ha a (d * d), ha a (a * (d * d))]
    have h25b : 5 * (b * (b * (5 * (d * d)))) = 25 * (b * (b * (d * d))) := by
      have ha : ∀ u v : Int, u * (5 * v) = 5 * (u * v) := fun u v => by
        rw [← Int.mul_assoc, Int.mul_comm u 5, Int.mul_assoc]
      rw [ha b (d * d), ha b (b * (d * d)), ← Int.mul_assoc 5 5]
      rfl
    rw [h5a, h25b]
    omega
  rw [h1, h2, h3]
  omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := by
      have h1 : Int.negSucc n = -(((n + 1 : Nat) : Int)) := by omega
      rw [h1, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rfl
    rw [h]; omega

private theorem z5Ideal_not_free (n : Nat) : ¬ IsIso z5ModCat z5Ideal (z5FreePow n) := by
  intro hiso
  rcases hiso with ⟨f, g, hgf, hfg⟩
  cases n with
  | zero =>
    let x2 : z5Ideal.ab.Carrier := ⟨(2, 0), ⟨1, by decide⟩⟩
    have hfx : f.toFun x2 = (z5FreePow 0).ab.zero := funext fun i => Fin.elim0 i
    have hgx := congrFun (congrArg Z5Hom.toFun hgf) x2
    change g.toFun (f.toFun x2) = x2 at hgx
    rw [hfx] at hgx
    have hg0 : g.toFun (z5FreePow 0).ab.zero = z5Ideal.ab.zero :=
      ab_hom_zero ⟨g.toFun, g.map_add⟩
    rw [hg0] at hgx
    have h20 : (0 : Int) = 2 := congrArg (fun (y : z5Ideal.ab.Carrier) => y.1.1) hgx
    omega
  | succ m =>
    cases m with
    | zero =>
      let e0 : (z5FreePow 1).ab.Carrier := fun _ => (1, 0)
      let w : Z5 := (g.toFun e0).1
      have hgen : ∀ x : z5Ideal.ab.Carrier, ∃ q : Z5, z5Mul q w = x.1 := fun x => by
        refine ⟨f.toFun x ⟨0, by decide⟩, ?_⟩
        have hv : f.toFun x = (z5FreePow 1).smul (f.toFun x ⟨0, by decide⟩) e0 := by
          funext i
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
          rw [hi]; exact (z5Mul_one_right _).symm
        have hgx := congrFun (congrArg Z5Hom.toFun hgf) x
        change g.toFun (f.toFun x) = x at hgx
        rw [hv, g.map_smul] at hgx
        exact congrArg Subtype.val hgx
      rcases hgen ⟨(2, 0), ⟨1, by decide⟩⟩ with ⟨q1, hq1⟩
      rcases hgen ⟨(1, 1), ⟨0, by decide⟩⟩ with ⟨q2, hq2⟩
      have hn1 : z5Norm q1 * z5Norm w = 4 := by
        rw [← z5Norm_mul, hq1]; rfl
      have hn2 : z5Norm q2 * z5Norm w = 6 := by
        rw [← z5Norm_mul, hq2]; rfl
      have hnw_nn : 0 ≤ z5Norm w := by
        dsimp only [z5Norm]
        have ha := int_sq_nonneg w.1
        have hb := int_sq_nonneg w.2
        omega
      have hdiff : (z5Norm q2 - z5Norm q1) * z5Norm w = 2 := by
        rw [Int.sub_mul, hn2, hn1]; decide
      have hnw_pos : 1 ≤ z5Norm w := by
        by_cases hz : z5Norm w = 0
        · rw [hz, Int.mul_zero] at hdiff; omega
        · omega
      have hnw_le : z5Norm w ≤ 2 := by
        have hqpos : 1 ≤ z5Norm q2 - z5Norm q1 := by
          by_cases hle : z5Norm q2 - z5Norm q1 ≤ 0
          · have hmul : (z5Norm q2 - z5Norm q1) * z5Norm w ≤ 0 := by
              have hneg : 0 ≤ -(z5Norm q2 - z5Norm q1) := by omega
              have hm : 0 ≤ (-(z5Norm q2 - z5Norm q1)) * z5Norm w := Int.mul_nonneg hneg hnw_nn
              rw [Int.neg_mul] at hm; omega
            omega
          · omega
        have hge : 1 * z5Norm w ≤ (z5Norm q2 - z5Norm q1) * z5Norm w :=
          Int.mul_le_mul_of_nonneg_right hqpos hnw_nn
        rw [Int.one_mul, hdiff] at hge
        exact hge
      have hwb_zero : w.2 = 0 := by
        by_cases hb : w.2 = 0
        · exact hb
        · have hbsq : 1 ≤ w.2 * w.2 := by
            cases hw2 : w.2 with
            | ofNat n =>
              cases n with
              | zero => exact False.elim (hb hw2)
              | succ k =>
                have : Int.ofNat (k + 1) * Int.ofNat (k + 1) = (((k + 1) * (k + 1) : Nat) : Int) := rfl
                rw [this]; have : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
                omega
            | negSucc n =>
              have h1 : Int.negSucc n = -(((n + 1 : Nat) : Int)) := by omega
              rw [h1, Int.neg_mul, Int.mul_neg, Int.neg_neg]
              have : ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) = (((n + 1) * (n + 1) : Nat) : Int) := rfl
              rw [this]; have : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
              omega
          have ha := int_sq_nonneg w.1
          dsimp only [z5Norm] at hnw_le
          omega
      have hwa_sq : w.1 * w.1 = 1 ∨ w.1 * w.1 = 2 := by
        dsimp only [z5Norm] at hnw_pos hnw_le
        rw [hwb_zero, Int.mul_zero] at hnw_pos hnw_le
        omega
      rcases (g.toFun e0).2 with ⟨kw, hkw⟩
      change w.1 - w.2 = 2 * kw at hkw
      rw [hwb_zero] at hkw
      have hwa_even : w.1 = 2 * kw := by omega
      rw [hwa_even] at hwa_sq
      have h4 : (2 * kw) * (2 * kw) = 4 * (kw * kw) := by
        rw [Int.mul_assoc 2, ← Int.mul_assoc kw 2, Int.mul_comm kw 2, Int.mul_assoc 2 kw,
            ← Int.mul_assoc 2 2]
        rfl
      rw [h4] at hwa_sq
      omega
    | succ m' =>
      let f' : Z5Hom z5Ideal (z5FreePow (m' + 2)) := f
      let g' : Z5Hom (z5FreePow (m' + 2)) z5Ideal := g
      let e0 : (z5FreePow (m' + 2)).ab.Carrier := fun i => if i.1 = 0 then (1, 0) else (0, 0)
      let e1 : (z5FreePow (m' + 2)).ab.Carrier := fun i => if i.1 = 1 then (1, 0) else (0, 0)
      let u : Z5 := (g'.toFun e0).1
      let v : Z5 := (g'.toFun e1).1
      let w : (z5FreePow (m' + 2)).ab.Carrier :=
        (z5FreePow (m' + 2)).ab.add ((z5FreePow (m' + 2)).smul v e0)
          ((z5FreePow (m' + 2)).ab.neg ((z5FreePow (m' + 2)).smul u e1))
      have hgw : g'.toFun w = z5Ideal.ab.zero := by
        dsimp only [w]
        have hgn : g'.toFun ((z5FreePow (m' + 2)).ab.neg ((z5FreePow (m' + 2)).smul u e1)) =
            z5Ideal.ab.neg (g'.toFun ((z5FreePow (m' + 2)).smul u e1)) :=
          ab_hom_neg ⟨g'.toFun, g'.map_add⟩ ((z5FreePow (m' + 2)).smul u e1)
        rw [g'.map_add, hgn, g'.map_smul, g'.map_smul]
        apply Subtype.ext
        change ((z5Mul v u).1 + -(z5Mul u v).1, (z5Mul v u).2 + -(z5Mul u v).2) = (0, 0)
        rw [z5Mul_comm v u]
        apply Prod.ext <;> dsimp only <;> omega
      have hf0 : f'.toFun z5Ideal.ab.zero = (z5FreePow (m' + 2)).ab.zero :=
        ab_hom_zero ⟨f'.toFun, f'.map_add⟩
      have hfw : w = (z5FreePow (m' + 2)).ab.zero := by
        have h1 := congrFun (congrArg Z5Hom.toFun hfg) w
        change f'.toFun (g'.toFun w) = w at h1
        rw [hgw, hf0] at h1
        exact h1.symm
      have hv0 : v = (0, 0) := by
        have h0 := congrFun hfw ⟨0, by omega⟩
        dsimp only [w, z5FreePow, e0, e1] at h0
        simp only [↓reduceIte, if_neg (by decide : ¬ (0 : Nat) = 1)] at h0
        rw [z5Mul_one_right v] at h0
        have hu0 : z5Mul u (0, 0) = (0, 0) := by
          dsimp only [z5Mul]; apply Prod.ext <;> dsimp only <;> rw [Int.mul_zero, Int.mul_zero] <;> rfl
        rw [hu0] at h0
        apply Prod.ext <;> dsimp only
        · have := congrArg Prod.fst h0; dsimp only at this; omega
        · have := congrArg Prod.snd h0; dsimp only at this; omega
      have hge1 : g'.toFun e1 = z5Ideal.ab.zero := Subtype.ext hv0
      have he1_zero : e1 = (z5FreePow (m' + 2)).ab.zero := by
        have h1 := congrFun (congrArg Z5Hom.toFun hfg) e1
        change f'.toFun (g'.toFun e1) = e1 at h1
        rw [hge1, hf0] at h1
        exact h1.symm
      have h10 : (1 : Int) = 0 := congrArg Prod.fst (congrFun he1_zero ⟨1, by omega⟩)
      omega

end OMA.P_mo_309530

theorem OMA.solution : type_of% @OMA.S_mo_309530.main :=
  ⟨OMA.P_mo_309530.part1_all,
   OMA.P_mo_309530.part2_all,
   ⟨OMA.P_mo_309530.idemFree_compact,
    OMA.P_mo_309530.idemFree_biproduct,
    OMA.P_mo_309530.idemSummand_retract,
    OMA.P_mo_309530.idemSummand_compact,
    OMA.P_mo_309530.idemSummand_not_stably_free⟩,
   ⟨OMA.P_mo_309530.z5FreePow2_compact,
    OMA.P_mo_309530.z5Ideal_retract,
    OMA.P_mo_309530.z5Ideal_compact,
    OMA.P_mo_309530.z5Ideal_not_free⟩⟩
