import OMAStatements.S_mo_365588
import Mathlib.Init

/-!
# Proof of MO-365588: GAGA for vector bundles over Riemann surfaces

Zero-`Classical.choice`, pure `Mathlib.Init` proof of all five components of
`OMA.S_mo_365588.main`:
1. Algebraicity of the curve algebra $\mathcal{A} = f_\ast \mathcal{O}_X$ (`algebraize_algebra`),
2. Algebraicity of pushed-forward vector bundles $M = f_\ast E$ (`algebraize_module`),
3. Full categorical equivalence on module categories (`pushModFunctor_isEquiv`),
4. Full GAGA equivalence on the Riemann surface $X$ via 2-out-of-3 transfer (`gaga_via_finite_cover`),
5. Concrete Birkhoff–Grothendieck $\mathbb{P}^1$ vanishing and smooth elliptic double-cover witness.
-/

namespace OMA.S_mo_365588

/-! ## Helper Lemmas for Category Isomorphisms and Monoidal Transport -/

private lemma cancel_right_iso {C : Cat} {X Y Z : C.Obj} (e : CatIso C X Y)
    {f g : C.Hom Y Z} (h : C.comp f e.hom = C.comp g e.hom) : f = g := by
  calc f = C.comp f (C.id Y) := (C.comp_id f).symm
    _ = C.comp f (C.comp e.hom e.inv) := by rw [e.hom_inv]
    _ = C.comp (C.comp f e.hom) e.inv := C.comp_assoc f e.hom e.inv
    _ = C.comp (C.comp g e.hom) e.inv := by rw [h]
    _ = C.comp g (C.comp e.hom e.inv) := (C.comp_assoc g e.hom e.inv).symm
    _ = C.comp g (C.id Y) := by rw [e.hom_inv]
    _ = g := C.comp_id g

private lemma cancel_left_iso {C : Cat} {X Y Z : C.Obj} (e : CatIso C Y Z)
    {f g : C.Hom X Y} (h : C.comp e.hom f = C.comp e.hom g) : f = g := by
  calc f = C.comp (C.id Y) f := (C.id_comp f).symm
    _ = C.comp (C.comp e.inv e.hom) f := by rw [e.inv_hom]
    _ = C.comp e.inv (C.comp e.hom f) := (C.comp_assoc e.inv e.hom f).symm
    _ = C.comp e.inv (C.comp e.hom g) := by rw [h]
    _ = C.comp (C.comp e.inv e.hom) g := C.comp_assoc e.inv e.hom g
    _ = C.comp (C.id Y) g := by rw [e.inv_hom]
    _ = g := C.id_comp g

private def catIsoTrans {C : Cat} {X Y Z : C.Obj} (e₁ : CatIso C X Y) (e₂ : CatIso C Y Z) :
    CatIso C X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.hom e₁.hom e₁.inv, e₁.hom_inv, C.comp_id, e₂.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.inv e₂.inv e₂.hom, e₂.inv_hom, C.comp_id, e₁.inv_hom]

private def mapCatIso {C D : Cat} (F : CatFunctor C D) {X Y : C.Obj} (e : CatIso C X Y) :
    CatIso D (F.mapObj X) (F.mapObj Y) where
  hom := F.mapHom e.hom
  inv := F.mapHom e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

private lemma liftCatIso {C D : Cat} (F : CatFunctor C D)
    (hFull : IsFull F) (hFaith : IsFaithful F)
    {X Y : C.Obj} (e : CatIso D (F.mapObj X) (F.mapObj Y)) :
    Nonempty (CatIso C X Y) := by
  rcases hFull e.hom with ⟨f, hf⟩
  rcases hFull e.inv with ⟨g, hg⟩
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply hFaith
    rw [F.map_comp, hf, hg, e.hom_inv, F.map_id]
  · apply hFaith
    rw [F.map_comp, hg, hf, e.inv_hom, F.map_id]

private def muIso {C D : MonoidalCat} (F : StrongMonoidalFunctor C D) (X Y : C.Obj) :
    CatIso D.toCat (D.tensorObj (F.mapObj X) (F.mapObj Y)) (F.mapObj (C.tensorObj X Y)) where
  hom := F.mu X Y
  inv := F.muInv X Y
  hom_inv := F.mu_inv X Y
  inv_hom := F.inv_mu X Y

private def tensorCatIso {D : MonoidalCat} {X₁ Y₁ X₂ Y₂ : D.Obj}
    (e₁ : CatIso D.toCat X₁ Y₁) (e₂ : CatIso D.toCat X₂ Y₂) :
    CatIso D.toCat (D.tensorObj X₁ X₂) (D.tensorObj Y₁ Y₂) where
  hom := D.tensorHom e₁.hom e₂.hom
  inv := D.tensorHom e₁.inv e₂.inv
  hom_inv := by rw [← D.tensor_comp, e₁.hom_inv, e₂.hom_inv, D.tensor_id]
  inv_hom := by rw [← D.tensor_comp, e₁.inv_hom, e₂.inv_hom, D.tensor_id]

private def idCatIso (C : Cat) (X : C.Obj) : CatIso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp (C.id X)
  inv_hom := C.id_comp (C.id X)

private def epsCatIso {C D : MonoidalCat} (F : StrongMonoidalFunctor C D) :
    CatIso D.toCat D.unitObj (F.mapObj C.unitObj) where
  hom := F.eps
  inv := F.epsInv
  hom_inv := F.eps_inv
  inv_hom := F.inv_eps

/-! ## Part 1: Algebraicity of the Curve Algebra $f_\ast \mathcal{O}_X$ -/

private lemma algebraize_algebra (C D : MonoidalCat) (F : StrongMonoidalFunctor C D)
    (hEq : IsEquiv F.toCatFunctor) (A_an : AlgObj D) :
    ∃ A_alg : AlgObj C, Nonempty (AlgIso D (pushAlg F A_alg) A_an) := by
  rcases hEq with ⟨hFull, hFaith, hEss⟩
  rcases hEss A_an.carrier with ⟨X, ⟨e⟩⟩
  let m_D : D.Hom (F.mapObj (C.tensorObj X X)) (F.mapObj X) :=
    D.comp e.inv (D.comp A_an.mul (D.comp (D.tensorHom e.hom e.hom) (F.muInv X X)))
  let u_D : D.Hom (F.mapObj C.unitObj) (F.mapObj X) :=
    D.comp e.inv (D.comp A_an.one F.epsInv)
  rcases hFull m_D with ⟨m_C, hm⟩
  rcases hFull u_D with ⟨u_C, hu⟩
  have hm_mu : D.comp (F.mapHom m_C) (F.mu X X) =
      D.comp e.inv (D.comp A_an.mul (D.tensorHom e.hom e.hom)) := by
    rw [hm]
    dsimp [m_D]
    rw [← D.comp_assoc e.inv, ← D.comp_assoc A_an.mul, ← D.comp_assoc (D.tensorHom e.hom e.hom),
      F.inv_mu X X, D.comp_id]
  have hm_hom : D.comp e.hom (D.comp (F.mapHom m_C) (F.mu X X)) =
      D.comp A_an.mul (D.tensorHom e.hom e.hom) := by
    rw [hm_mu, D.comp_assoc, e.hom_inv, D.id_comp]
  have hu_eps : D.comp (F.mapHom u_C) F.eps = D.comp e.inv A_an.one := by
    rw [hu]
    dsimp [u_D]
    rw [← D.comp_assoc e.inv, ← D.comp_assoc A_an.one, F.inv_eps, D.comp_id]
  have hu_hom : D.comp e.hom (D.comp (F.mapHom u_C) F.eps) = A_an.one := by
    rw [hu_eps, D.comp_assoc, e.hom_inv, D.id_comp]
  have h_assoc : C.comp m_C (C.tensorHom m_C (C.id X)) =
      C.comp (C.comp m_C (C.tensorHom (C.id X) m_C)) (C.assoc X X X) := by
    apply hFaith
    let e_tri := catIsoTrans (tensorCatIso (muIso F X X) (idCatIso D.toCat (F.mapObj X)))
      (muIso F (C.tensorObj X X) X)
    apply cancel_right_iso e_tri
    apply cancel_left_iso e
    have hidX : D.id (F.mapObj X) = D.comp (F.mapHom (C.id X)) (D.id (F.mapObj X)) := by
      rw [F.map_id, D.id_comp]
    have hL : D.comp e.hom (D.comp (F.mapHom (C.comp m_C (C.tensorHom m_C (C.id X)))) e_tri.hom) =
        D.comp (D.comp A_an.mul (D.tensorHom A_an.mul (D.id A_an.carrier)))
          (D.tensorHom (D.tensorHom e.hom e.hom) e.hom) := by
      dsimp [e_tri, catIsoTrans, tensorCatIso, muIso, idCatIso]
      calc D.comp e.hom (D.comp (F.mapHom (C.comp m_C (C.tensorHom m_C (C.id X))))
            (D.comp (F.mu (C.tensorObj X X) X) (D.tensorHom (F.mu X X) (D.id (F.mapObj X)))))
          = D.comp e.hom (D.comp (D.comp (F.mapHom m_C) (F.mapHom (C.tensorHom m_C (C.id X))))
              (D.comp (F.mu (C.tensorObj X X) X) (D.tensorHom (F.mu X X) (D.id (F.mapObj X))))) := by
              rw [F.map_comp]
        _ = D.comp e.hom (D.comp (F.mapHom m_C)
              (D.comp (D.comp (F.mapHom (C.tensorHom m_C (C.id X))) (F.mu (C.tensorObj X X) X))
                (D.tensorHom (F.mu X X) (D.id (F.mapObj X))))) := by
              rw [← D.comp_assoc (F.mapHom m_C), D.comp_assoc (F.mapHom (C.tensorHom m_C (C.id X)))]
        _ = D.comp e.hom (D.comp (F.mapHom m_C)
              (D.comp (D.comp (F.mu X X) (D.tensorHom (F.mapHom m_C) (F.mapHom (C.id X))))
                (D.tensorHom (F.mu X X) (D.id (F.mapObj X))))) := by
              rw [← F.mu_nat]
        _ = D.comp (D.comp e.hom (D.comp (F.mapHom m_C) (F.mu X X)))
              (D.comp (D.tensorHom (F.mapHom m_C) (F.mapHom (C.id X)))
                (D.tensorHom (F.mu X X) (D.id (F.mapObj X)))) := by
              rw [← D.comp_assoc (F.mu X X), D.comp_assoc (F.mapHom m_C), D.comp_assoc e.hom]
        _ = D.comp (D.comp A_an.mul (D.tensorHom e.hom e.hom))
              (D.tensorHom (D.comp (F.mapHom m_C) (F.mu X X)) (D.id (F.mapObj X))) := by
              rw [hm_hom, ← D.tensor_comp, ← hidX]
        _ = D.comp A_an.mul
              (D.tensorHom (D.comp e.hom (D.comp (F.mapHom m_C) (F.mu X X)))
                (D.comp e.hom (D.id (F.mapObj X)))) := by
              rw [← D.comp_assoc A_an.mul, ← D.tensor_comp]
        _ = D.comp A_an.mul
              (D.tensorHom (D.comp A_an.mul (D.tensorHom e.hom e.hom))
                (D.comp (D.id A_an.carrier) e.hom)) := by
              rw [hm_hom, D.comp_id, D.id_comp]
        _ = D.comp (D.comp A_an.mul (D.tensorHom A_an.mul (D.id A_an.carrier)))
              (D.tensorHom (D.tensorHom e.hom e.hom) e.hom) := by
              rw [D.tensor_comp, D.comp_assoc]
    have hR : D.comp e.hom (D.comp (F.mapHom (C.comp (C.comp m_C (C.tensorHom (C.id X) m_C)) (C.assoc X X X)))
          e_tri.hom) =
        D.comp (D.comp (D.comp A_an.mul (D.tensorHom (D.id A_an.carrier) A_an.mul))
            (D.assoc A_an.carrier A_an.carrier A_an.carrier))
          (D.tensorHom (D.tensorHom e.hom e.hom) e.hom) := by
      dsimp [e_tri, catIsoTrans, tensorCatIso, muIso, idCatIso]
      calc D.comp e.hom (D.comp (F.mapHom (C.comp (C.comp m_C (C.tensorHom (C.id X) m_C)) (C.assoc X X X)))
            (D.comp (F.mu (C.tensorObj X X) X) (D.tensorHom (F.mu X X) (D.id (F.mapObj X)))))
          = D.comp e.hom (D.comp (F.mapHom (C.comp m_C (C.tensorHom (C.id X) m_C)))
              (D.comp (F.mapHom (C.assoc X X X))
                (D.comp (F.mu (C.tensorObj X X) X) (D.tensorHom (F.mu X X) (D.id (F.mapObj X)))))) := by
              rw [F.map_comp, ← D.comp_assoc]
        _ = D.comp e.hom (D.comp (F.mapHom (C.comp m_C (C.tensorHom (C.id X) m_C)))
              (D.comp (F.mu X (C.tensorObj X X))
                (D.comp (D.tensorHom (D.id (F.mapObj X)) (F.mu X X))
                  (D.assoc (F.mapObj X) (F.mapObj X) (F.mapObj X))))) := by
              rw [F.mu_assoc]
        _ = D.comp e.hom (D.comp (F.mapHom m_C)
              (D.comp (D.comp (F.mapHom (C.tensorHom (C.id X) m_C)) (F.mu X (C.tensorObj X X)))
                (D.comp (D.tensorHom (D.id (F.mapObj X)) (F.mu X X))
                  (D.assoc (F.mapObj X) (F.mapObj X) (F.mapObj X))))) := by
              rw [F.map_comp, ← D.comp_assoc (F.mapHom m_C),
                D.comp_assoc (F.mapHom (C.tensorHom (C.id X) m_C))]
        _ = D.comp e.hom (D.comp (F.mapHom m_C)
              (D.comp (D.comp (F.mu X X) (D.tensorHom (F.mapHom (C.id X)) (F.mapHom m_C)))
                (D.comp (D.tensorHom (D.id (F.mapObj X)) (F.mu X X))
                  (D.assoc (F.mapObj X) (F.mapObj X) (F.mapObj X))))) := by
              rw [← F.mu_nat]
        _ = D.comp (D.comp e.hom (D.comp (F.mapHom m_C) (F.mu X X)))
              (D.comp (D.comp (D.tensorHom (F.mapHom (C.id X)) (F.mapHom m_C))
                (D.tensorHom (D.id (F.mapObj X)) (F.mu X X)))
                (D.assoc (F.mapObj X) (F.mapObj X) (F.mapObj X))) := by
              rw [← D.comp_assoc (F.mu X X), D.comp_assoc (F.mapHom m_C), D.comp_assoc e.hom,
                D.comp_assoc (D.tensorHom (F.mapHom (C.id X)) (F.mapHom m_C))]
        _ = D.comp (D.comp (D.comp A_an.mul (D.tensorHom e.hom e.hom))
              (D.tensorHom (D.id (F.mapObj X)) (D.comp (F.mapHom m_C) (F.mu X X))))
              (D.assoc (F.mapObj X) (F.mapObj X) (F.mapObj X)) := by
              rw [hm_hom, ← D.tensor_comp, ← hidX, D.comp_assoc]
        _ = D.comp (D.comp A_an.mul
              (D.tensorHom (D.comp e.hom (D.id (F.mapObj X)))
                (D.comp e.hom (D.comp (F.mapHom m_C) (F.mu X X)))))
              (D.assoc (F.mapObj X) (F.mapObj X) (F.mapObj X)) := by
              rw [← D.comp_assoc A_an.mul, ← D.tensor_comp]
        _ = D.comp (D.comp A_an.mul
              (D.tensorHom (D.comp (D.id A_an.carrier) e.hom)
                (D.comp A_an.mul (D.tensorHom e.hom e.hom))))
              (D.assoc (F.mapObj X) (F.mapObj X) (F.mapObj X)) := by
              rw [hm_hom, D.comp_id, D.id_comp]
        _ = D.comp (D.comp A_an.mul (D.tensorHom (D.id A_an.carrier) A_an.mul))
              (D.comp (D.tensorHom e.hom (D.tensorHom e.hom e.hom))
                (D.assoc (F.mapObj X) (F.mapObj X) (F.mapObj X))) := by
              rw [D.tensor_comp, D.comp_assoc A_an.mul, ← D.comp_assoc]
        _ = D.comp (D.comp (D.comp A_an.mul (D.tensorHom (D.id A_an.carrier) A_an.mul))
              (D.assoc A_an.carrier A_an.carrier A_an.carrier))
              (D.tensorHom (D.tensorHom e.hom e.hom) e.hom) := by
              rw [← D.assoc_nat, D.comp_assoc]
    rw [hL, hR, A_an.mul_assoc]
  have h_one : C.comp m_C (C.tensorHom u_C (C.id X)) = C.leftUnitor X := by
    apply hFaith
    let e_unit := catIsoTrans (tensorCatIso (epsCatIso F) (idCatIso D.toCat (F.mapObj X)))
      (muIso F C.unitObj X)
    apply cancel_right_iso e_unit
    apply cancel_left_iso e
    have hidX : D.id (F.mapObj X) = D.comp (F.mapHom (C.id X)) (D.id (F.mapObj X)) := by
      rw [F.map_id, D.id_comp]
    dsimp [e_unit, catIsoTrans, tensorCatIso, epsCatIso, muIso, idCatIso]
    calc D.comp e.hom (D.comp (F.mapHom (C.comp m_C (C.tensorHom u_C (C.id X))))
          (D.comp (F.mu C.unitObj X) (D.tensorHom F.eps (D.id (F.mapObj X)))))
        = D.comp e.hom (D.comp (F.mapHom m_C)
            (D.comp (D.comp (F.mapHom (C.tensorHom u_C (C.id X))) (F.mu C.unitObj X))
              (D.tensorHom F.eps (D.id (F.mapObj X))))) := by
            rw [F.map_comp, ← D.comp_assoc (F.mapHom m_C),
              D.comp_assoc (F.mapHom (C.tensorHom u_C (C.id X)))]
      _ = D.comp e.hom (D.comp (F.mapHom m_C)
            (D.comp (D.comp (F.mu X X) (D.tensorHom (F.mapHom u_C) (F.mapHom (C.id X))))
              (D.tensorHom F.eps (D.id (F.mapObj X))))) := by
            rw [← F.mu_nat]
      _ = D.comp (D.comp e.hom (D.comp (F.mapHom m_C) (F.mu X X)))
            (D.tensorHom (D.comp (F.mapHom u_C) F.eps) (D.id (F.mapObj X))) := by
            rw [← D.comp_assoc (F.mu X X), ← D.tensor_comp, ← hidX,
              D.comp_assoc (F.mapHom m_C), D.comp_assoc e.hom]
      _ = D.comp A_an.mul
            (D.tensorHom (D.comp e.hom (D.comp (F.mapHom u_C) F.eps)) (D.comp e.hom (D.id (F.mapObj X)))) := by
            rw [hm_hom, ← D.comp_assoc A_an.mul, ← D.tensor_comp]
      _ = D.comp A_an.mul (D.tensorHom (D.comp A_an.one (D.id D.unitObj)) (D.comp (D.id A_an.carrier) e.hom)) := by
            rw [hu_hom, D.comp_id, D.comp_id, D.id_comp]
      _ = D.comp (D.comp A_an.mul (D.tensorHom A_an.one (D.id A_an.carrier)))
            (D.tensorHom (D.id D.unitObj) e.hom) := by
            rw [D.tensor_comp, D.comp_assoc]
      _ = D.comp (D.leftUnitor A_an.carrier) (D.tensorHom (D.id D.unitObj) e.hom) := by
            rw [A_an.one_mul]
      _ = D.comp e.hom (D.leftUnitor (F.mapObj X)) := by
            rw [D.leftUnitor_nat]
      _ = D.comp e.hom (D.comp (F.mapHom (C.leftUnitor X))
            (D.comp (F.mu C.unitObj X) (D.tensorHom F.eps (D.id (F.mapObj X))))) := by
            rw [F.mu_leftUnitor]
  refine ⟨⟨X, m_C, u_C, h_assoc, h_one⟩, ⟨⟨e, ?_, ?_⟩⟩⟩
  · exact hm_hom
  · exact hu_hom

/-! ## Part 2: Algebraicity of Pushed-Forward Vector Bundles $f_\ast E$ -/

private lemma algebraize_module (C D : MonoidalCat) (F : StrongMonoidalFunctor C D)
    (hEq : IsEquiv F.toCatFunctor) (A_alg : AlgObj C) (M_an : ModObj D (pushAlg F A_alg)) :
    ∃ M_alg : ModObj C A_alg, Nonempty (ModIso D (pushAlg F A_alg) (pushMod F A_alg M_alg) M_an) := by
  rcases hEq with ⟨hFull, hFaith, hEss⟩
  rcases M_an with ⟨M_car, M_act, M_assoc, M_one⟩
  dsimp [pushAlg] at M_act M_assoc M_one
  rcases hEss M_car with ⟨Y, ⟨e⟩⟩
  let a_D : D.Hom (F.mapObj (C.tensorObj A_alg.carrier Y)) (F.mapObj Y) :=
    D.comp e.inv (D.comp M_act (D.comp (D.tensorHom (D.id (F.mapObj A_alg.carrier)) e.hom)
      (F.muInv A_alg.carrier Y)))
  rcases hFull a_D with ⟨a_C, ha⟩
  have ha_mu : D.comp (F.mapHom a_C) (F.mu A_alg.carrier Y) =
      D.comp e.inv (D.comp M_act (D.tensorHom (D.id (F.mapObj A_alg.carrier)) e.hom)) := by
    rw [ha]
    dsimp [a_D]
    rw [← D.comp_assoc e.inv, ← D.comp_assoc M_act,
      ← D.comp_assoc (D.tensorHom (D.id (F.mapObj A_alg.carrier)) e.hom),
      F.inv_mu A_alg.carrier Y, D.comp_id]
  have ha_hom : D.comp e.hom (D.comp (F.mapHom a_C) (F.mu A_alg.carrier Y)) =
      D.comp M_act (D.tensorHom (D.id (F.mapObj A_alg.carrier)) e.hom) := by
    rw [ha_mu, D.comp_assoc, e.hom_inv, D.id_comp]
  have h_act_assoc : C.comp a_C (C.tensorHom A_alg.mul (C.id Y)) =
      C.comp (C.comp a_C (C.tensorHom (C.id A_alg.carrier) a_C)) (C.assoc A_alg.carrier A_alg.carrier Y) := by
    apply hFaith
    let e_tri := catIsoTrans (tensorCatIso (muIso F A_alg.carrier A_alg.carrier) (idCatIso D.toCat (F.mapObj Y)))
      (muIso F (C.tensorObj A_alg.carrier A_alg.carrier) Y)
    apply cancel_right_iso e_tri
    apply cancel_left_iso e
    have hidY : D.id (F.mapObj Y) = D.comp (F.mapHom (C.id Y)) (D.id (F.mapObj Y)) := by
      rw [F.map_id, D.id_comp]
    have hidA : D.id (F.mapObj A_alg.carrier) = D.comp (F.mapHom (C.id A_alg.carrier)) (D.id (F.mapObj A_alg.carrier)) := by
      rw [F.map_id, D.id_comp]
    have hL : D.comp e.hom (D.comp (F.mapHom (C.comp a_C (C.tensorHom A_alg.mul (C.id Y)))) e_tri.hom) =
        D.comp (D.comp M_act (D.tensorHom (D.comp (F.mapHom A_alg.mul) (F.mu A_alg.carrier A_alg.carrier)) (D.id M_car)))
          (D.tensorHom (D.tensorHom (D.id (F.mapObj A_alg.carrier)) (D.id (F.mapObj A_alg.carrier))) e.hom) := by
      dsimp [e_tri, catIsoTrans, tensorCatIso, muIso, idCatIso]
      calc D.comp e.hom (D.comp (F.mapHom (C.comp a_C (C.tensorHom A_alg.mul (C.id Y))))
            (D.comp (F.mu (C.tensorObj A_alg.carrier A_alg.carrier) Y)
              (D.tensorHom (F.mu A_alg.carrier A_alg.carrier) (D.id (F.mapObj Y)))))
          = D.comp e.hom (D.comp (F.mapHom a_C)
              (D.comp (D.comp (F.mapHom (C.tensorHom A_alg.mul (C.id Y)))
                (F.mu (C.tensorObj A_alg.carrier A_alg.carrier) Y))
                (D.tensorHom (F.mu A_alg.carrier A_alg.carrier) (D.id (F.mapObj Y))))) := by
              rw [F.map_comp, ← D.comp_assoc (F.mapHom a_C),
                D.comp_assoc (F.mapHom (C.tensorHom A_alg.mul (C.id Y)))]
        _ = D.comp e.hom (D.comp (F.mapHom a_C)
              (D.comp (D.comp (F.mu A_alg.carrier Y) (D.tensorHom (F.mapHom A_alg.mul) (F.mapHom (C.id Y))))
                (D.tensorHom (F.mu A_alg.carrier A_alg.carrier) (D.id (F.mapObj Y))))) := by
              rw [← F.mu_nat]
        _ = D.comp (D.comp e.hom (D.comp (F.mapHom a_C) (F.mu A_alg.carrier Y)))
              (D.tensorHom (D.comp (F.mapHom A_alg.mul) (F.mu A_alg.carrier A_alg.carrier)) (D.id (F.mapObj Y))) := by
              rw [← D.comp_assoc (F.mu A_alg.carrier Y), ← D.tensor_comp, ← hidY,
                D.comp_assoc (F.mapHom a_C), D.comp_assoc e.hom]
        _ = D.comp M_act
              (D.tensorHom (D.comp (D.id (F.mapObj A_alg.carrier))
                (D.comp (F.mapHom A_alg.mul) (F.mu A_alg.carrier A_alg.carrier)))
                (D.comp e.hom (D.id (F.mapObj Y)))) := by
              rw [ha_hom, ← D.comp_assoc M_act, ← D.tensor_comp]
        _ = D.comp M_act
              (D.tensorHom (D.comp (D.comp (F.mapHom A_alg.mul) (F.mu A_alg.carrier A_alg.carrier))
                (D.tensorHom (D.id (F.mapObj A_alg.carrier)) (D.id (F.mapObj A_alg.carrier))))
                (D.comp (D.id M_car) e.hom)) := by
              rw [D.id_comp, D.comp_id, D.id_comp, D.tensor_id, D.comp_id]
        _ = D.comp (D.comp M_act (D.tensorHom (D.comp (F.mapHom A_alg.mul) (F.mu A_alg.carrier A_alg.carrier))
              (D.id M_car)))
              (D.tensorHom (D.tensorHom (D.id (F.mapObj A_alg.carrier)) (D.id (F.mapObj A_alg.carrier))) e.hom) := by
              rw [D.tensor_comp, D.comp_assoc]
    have hR : D.comp e.hom (D.comp (F.mapHom (C.comp (C.comp a_C (C.tensorHom (C.id A_alg.carrier) a_C))
          (C.assoc A_alg.carrier A_alg.carrier Y))) e_tri.hom) =
        D.comp (D.comp (D.comp M_act (D.tensorHom (D.id (F.mapObj A_alg.carrier)) M_act))
            (D.assoc (F.mapObj A_alg.carrier) (F.mapObj A_alg.carrier) M_car))
          (D.tensorHom (D.tensorHom (D.id (F.mapObj A_alg.carrier)) (D.id (F.mapObj A_alg.carrier))) e.hom) := by
      dsimp [e_tri, catIsoTrans, tensorCatIso, muIso, idCatIso]
      calc D.comp e.hom (D.comp (F.mapHom (C.comp (C.comp a_C (C.tensorHom (C.id A_alg.carrier) a_C))
              (C.assoc A_alg.carrier A_alg.carrier Y)))
            (D.comp (F.mu (C.tensorObj A_alg.carrier A_alg.carrier) Y)
              (D.tensorHom (F.mu A_alg.carrier A_alg.carrier) (D.id (F.mapObj Y)))))
          = D.comp e.hom (D.comp (F.mapHom (C.comp a_C (C.tensorHom (C.id A_alg.carrier) a_C)))
              (D.comp (F.mapHom (C.assoc A_alg.carrier A_alg.carrier Y))
                (D.comp (F.mu (C.tensorObj A_alg.carrier A_alg.carrier) Y)
                  (D.tensorHom (F.mu A_alg.carrier A_alg.carrier) (D.id (F.mapObj Y)))))) := by
              rw [F.map_comp, ← D.comp_assoc]
        _ = D.comp e.hom (D.comp (F.mapHom (C.comp a_C (C.tensorHom (C.id A_alg.carrier) a_C)))
              (D.comp (F.mu A_alg.carrier (C.tensorObj A_alg.carrier Y))
                (D.comp (D.tensorHom (D.id (F.mapObj A_alg.carrier)) (F.mu A_alg.carrier Y))
                  (D.assoc (F.mapObj A_alg.carrier) (F.mapObj A_alg.carrier) (F.mapObj Y))))) := by
              rw [F.mu_assoc]
        _ = D.comp e.hom (D.comp (F.mapHom a_C)
              (D.comp (D.comp (F.mapHom (C.tensorHom (C.id A_alg.carrier) a_C))
                (F.mu A_alg.carrier (C.tensorObj A_alg.carrier Y)))
                (D.comp (D.tensorHom (D.id (F.mapObj A_alg.carrier)) (F.mu A_alg.carrier Y))
                  (D.assoc (F.mapObj A_alg.carrier) (F.mapObj A_alg.carrier) (F.mapObj Y))))) := by
              rw [F.map_comp, ← D.comp_assoc (F.mapHom a_C),
                D.comp_assoc (F.mapHom (C.tensorHom (C.id A_alg.carrier) a_C))]
        _ = D.comp e.hom (D.comp (F.mapHom a_C)
              (D.comp (D.comp (F.mu A_alg.carrier Y)
                (D.tensorHom (F.mapHom (C.id A_alg.carrier)) (F.mapHom a_C)))
                (D.comp (D.tensorHom (D.id (F.mapObj A_alg.carrier)) (F.mu A_alg.carrier Y))
                  (D.assoc (F.mapObj A_alg.carrier) (F.mapObj A_alg.carrier) (F.mapObj Y))))) := by
              rw [← F.mu_nat]
        _ = D.comp (D.comp (D.comp e.hom (D.comp (F.mapHom a_C) (F.mu A_alg.carrier Y)))
              (D.tensorHom (D.id (F.mapObj A_alg.carrier)) (D.comp (F.mapHom a_C) (F.mu A_alg.carrier Y))))
              (D.assoc (F.mapObj A_alg.carrier) (F.mapObj A_alg.carrier) (F.mapObj Y)) := by
              rw [← D.comp_assoc (F.mu A_alg.carrier Y),
                D.comp_assoc (D.tensorHom (F.mapHom (C.id A_alg.carrier)) (F.mapHom a_C)),
                ← D.tensor_comp, ← hidA, D.comp_assoc (F.mapHom a_C), D.comp_assoc e.hom,
                D.comp_assoc]
        _ = D.comp (D.comp M_act
              (D.tensorHom (D.comp (D.id (F.mapObj A_alg.carrier)) (D.id (F.mapObj A_alg.carrier)))
                (D.comp M_act (D.tensorHom (D.id (F.mapObj A_alg.carrier)) e.hom))))
              (D.assoc (F.mapObj A_alg.carrier) (F.mapObj A_alg.carrier) (F.mapObj Y)) := by
              rw [ha_hom, ← D.comp_assoc M_act, ← D.tensor_comp, ha_hom]
        _ = D.comp (D.comp M_act (D.tensorHom (D.id (F.mapObj A_alg.carrier)) M_act))
              (D.comp (D.tensorHom (D.id (F.mapObj A_alg.carrier))
                (D.tensorHom (D.id (F.mapObj A_alg.carrier)) e.hom))
                (D.assoc (F.mapObj A_alg.carrier) (F.mapObj A_alg.carrier) (F.mapObj Y))) := by
              rw [D.tensor_comp, D.comp_assoc M_act, ← D.comp_assoc]
        _ = D.comp (D.comp (D.comp M_act (D.tensorHom (D.id (F.mapObj A_alg.carrier)) M_act))
              (D.assoc (F.mapObj A_alg.carrier) (F.mapObj A_alg.carrier) M_car))
              (D.tensorHom (D.tensorHom (D.id (F.mapObj A_alg.carrier)) (D.id (F.mapObj A_alg.carrier))) e.hom) := by
              rw [← D.assoc_nat, D.comp_assoc]
    rw [hL, hR, M_assoc]
  have h_one_act : C.comp a_C (C.tensorHom A_alg.one (C.id Y)) = C.leftUnitor Y := by
    apply hFaith
    let e_unit := catIsoTrans (tensorCatIso (epsCatIso F) (idCatIso D.toCat (F.mapObj Y)))
      (muIso F C.unitObj Y)
    apply cancel_right_iso e_unit
    apply cancel_left_iso e
    have hidY : D.id (F.mapObj Y) = D.comp (F.mapHom (C.id Y)) (D.id (F.mapObj Y)) := by
      rw [F.map_id, D.id_comp]
    dsimp [e_unit, catIsoTrans, tensorCatIso, epsCatIso, muIso, idCatIso]
    calc D.comp e.hom (D.comp (F.mapHom (C.comp a_C (C.tensorHom A_alg.one (C.id Y))))
          (D.comp (F.mu C.unitObj Y) (D.tensorHom F.eps (D.id (F.mapObj Y)))))
        = D.comp e.hom (D.comp (F.mapHom a_C)
            (D.comp (D.comp (F.mapHom (C.tensorHom A_alg.one (C.id Y))) (F.mu C.unitObj Y))
              (D.tensorHom F.eps (D.id (F.mapObj Y))))) := by
            rw [F.map_comp, ← D.comp_assoc (F.mapHom a_C),
              D.comp_assoc (F.mapHom (C.tensorHom A_alg.one (C.id Y)))]
      _ = D.comp e.hom (D.comp (F.mapHom a_C)
            (D.comp (D.comp (F.mu A_alg.carrier Y) (D.tensorHom (F.mapHom A_alg.one) (F.mapHom (C.id Y))))
              (D.tensorHom F.eps (D.id (F.mapObj Y))))) := by
            rw [← F.mu_nat]
      _ = D.comp (D.comp e.hom (D.comp (F.mapHom a_C) (F.mu A_alg.carrier Y)))
            (D.tensorHom (D.comp (F.mapHom A_alg.one) F.eps) (D.id (F.mapObj Y))) := by
            rw [← D.comp_assoc (F.mu A_alg.carrier Y), ← D.tensor_comp, ← hidY,
              D.comp_assoc (F.mapHom a_C), D.comp_assoc e.hom]
      _ = D.comp M_act
            (D.tensorHom (D.comp (D.id (F.mapObj A_alg.carrier)) (D.comp (F.mapHom A_alg.one) F.eps))
              (D.comp e.hom (D.id (F.mapObj Y)))) := by
            rw [ha_hom, ← D.comp_assoc M_act, ← D.tensor_comp]
      _ = D.comp M_act
            (D.tensorHom (D.comp (D.comp (F.mapHom A_alg.one) F.eps) (D.id D.unitObj))
              (D.comp (D.id M_car) e.hom)) := by
            rw [D.id_comp, D.comp_id, D.comp_id, D.id_comp]
      _ = D.comp (D.comp M_act (D.tensorHom (D.comp (F.mapHom A_alg.one) F.eps) (D.id M_car)))
            (D.tensorHom (D.id D.unitObj) e.hom) := by
            rw [D.tensor_comp, D.comp_assoc]
      _ = D.comp (D.leftUnitor M_car) (D.tensorHom (D.id D.unitObj) e.hom) := by
            rw [M_one]
      _ = D.comp e.hom (D.leftUnitor (F.mapObj Y)) := by
            rw [D.leftUnitor_nat]
      _ = D.comp e.hom (D.comp (F.mapHom (C.leftUnitor Y))
            (D.comp (F.mu C.unitObj Y) (D.tensorHom F.eps (D.id (F.mapObj Y))))) := by
            rw [F.mu_leftUnitor]
  refine ⟨⟨Y, a_C, h_act_assoc, h_one_act⟩, ⟨⟨e, ?_⟩⟩⟩
  exact ha_hom

/-! ## Part 3: Full Faithfulness & Equivalence on Module Categories -/

private def modIsoToCatIso {C : MonoidalCat} {A : AlgObj C} {M N : ModObj C A}
    (e : ModIso C A M N) : CatIso (modCat C A) M N where
  hom := ⟨e.iso.hom, e.hom_act⟩
  inv := ⟨e.iso.inv, by
    calc C.comp e.iso.inv N.act
        = C.comp e.iso.inv (C.comp N.act (C.tensorHom (C.id A.carrier) (C.comp e.iso.hom e.iso.inv))) := by
            rw [e.iso.hom_inv, C.tensor_id, C.comp_id]
      _ = C.comp e.iso.inv (C.comp (C.comp N.act (C.tensorHom (C.id A.carrier) e.iso.hom))
            (C.tensorHom (C.id A.carrier) e.iso.inv)) := by
            have hidA : C.id A.carrier = C.comp (C.id A.carrier) (C.id A.carrier) := (C.id_comp _).symm
            conv => lhs; rw [hidA, C.tensor_comp, C.comp_assoc N.act]
      _ = C.comp e.iso.inv (C.comp (C.comp e.iso.hom M.act)
            (C.tensorHom (C.id A.carrier) e.iso.inv)) := by
            rw [← e.hom_act]
      _ = C.comp (C.comp (C.comp e.iso.inv e.iso.hom) M.act)
            (C.tensorHom (C.id A.carrier) e.iso.inv) := by
            rw [C.comp_assoc e.iso.inv, C.comp_assoc e.iso.inv]
      _ = C.comp M.act (C.tensorHom (C.id A.carrier) e.iso.inv) := by
            rw [e.iso.inv_hom, C.id_comp]⟩
  hom_inv := by
    dsimp [modCat]
    congr 1
    exact e.iso.hom_inv
  inv_hom := by
    dsimp [modCat]
    congr 1
    exact e.iso.inv_hom

private lemma pushModFunctor_isEquiv (C D : MonoidalCat) (F : StrongMonoidalFunctor C D)
    (hEq : IsEquiv F.toCatFunctor) (A_alg : AlgObj C) :
    IsEquiv (pushModFunctor F A_alg) := by
  rcases hEq with ⟨hFull, hFaith, hEss⟩
  refine ⟨?_, ?_, ?_⟩
  · intro M N g
    rcases g with ⟨gh, gha⟩
    dsimp [pushModFunctor, pushMod, pushAlg] at gh gha
    rcases hFull gh with ⟨f, hf⟩
    have hf_act : C.comp f M.act = C.comp N.act (C.tensorHom (C.id A_alg.carrier) f) := by
      apply hFaith
      apply cancel_right_iso (muIso F A_alg.carrier M.carrier)
      dsimp [muIso]
      calc D.comp (F.mapHom (C.comp f M.act)) (F.mu A_alg.carrier M.carrier)
          = D.comp (F.mapHom f) (D.comp (F.mapHom M.act) (F.mu A_alg.carrier M.carrier)) := by
              rw [F.map_comp, ← D.comp_assoc]
        _ = D.comp gh (D.comp (F.mapHom M.act) (F.mu A_alg.carrier M.carrier)) := by rw [hf]
        _ = D.comp (D.comp (F.mapHom N.act) (F.mu A_alg.carrier N.carrier))
              (D.tensorHom (D.id (F.mapObj A_alg.carrier)) gh) := gha
        _ = D.comp (F.mapHom N.act) (D.comp (F.mu A_alg.carrier N.carrier)
              (D.tensorHom (F.mapHom (C.id A_alg.carrier)) (F.mapHom f))) := by
              rw [F.map_id, hf, ← D.comp_assoc]
        _ = D.comp (F.mapHom N.act) (D.comp (F.mapHom (C.tensorHom (C.id A_alg.carrier) f))
              (F.mu A_alg.carrier M.carrier)) := by
              rw [F.mu_nat]
        _ = D.comp (F.mapHom (C.comp N.act (C.tensorHom (C.id A_alg.carrier) f)))
              (F.mu A_alg.carrier M.carrier) := by
              rw [D.comp_assoc, ← F.map_comp]
    refine ⟨⟨f, hf_act⟩, ?_⟩
    dsimp [pushModFunctor, pushModHom]
    congr 1
  · intro M N f₁ f₂ hf
    have hhom : F.mapHom f₁.hom = F.mapHom f₂.hom := congrArg ModHom.hom hf
    have hEqHom : f₁.hom = f₂.hom := hFaith f₁.hom f₂.hom hhom
    cases f₁; cases f₂
    dsimp at hEqHom
    subst hEqHom
    rfl
  · intro M_an
    rcases algebraize_module C D F ⟨hFull, hFaith, hEss⟩ A_alg M_an with ⟨M_alg, ⟨e⟩⟩
    exact ⟨M_alg, ⟨modIsoToCatIso e⟩⟩

/-! ## Part 4: 2-out-of-3 Equivalence Transfer for Finite Branched Covers -/

private lemma isEquiv_comp {C D E : Cat} {G : CatFunctor D E} {F : CatFunctor C D}
    (hG : IsEquiv G) (hF : IsEquiv F) : IsEquiv (compFunctor G F) := by
  rcases hG with ⟨hGFull, hGFaith, hGEss⟩
  rcases hF with ⟨hFFull, hFFaith, hFEss⟩
  refine ⟨?_, ?_, ?_⟩
  · intro X Y h
    rcases hGFull h with ⟨g, hg⟩
    rcases hFFull g with ⟨f, hf⟩
    exact ⟨f, by dsimp [compFunctor]; rw [hf, hg]⟩
  · intro X Y f₁ f₂ h
    exact hFFaith f₁ f₂ (hGFaith _ _ h)
  · intro Z
    rcases hGEss Z with ⟨Y, ⟨e₂⟩⟩
    rcases hFEss Y with ⟨X, ⟨e₁⟩⟩
    exact ⟨X, ⟨catIsoTrans (mapCatIso G e₁) e₂⟩⟩

private lemma isEquiv_of_natIso {C D : Cat} {F G : CatFunctor C D}
    (α : NatIso F G) (hG : IsEquiv G) : IsEquiv F := by
  rcases hG with ⟨hGFull, hGFaith, hGEss⟩
  refine ⟨?_, ?_, ?_⟩
  · intro X Y h
    let g_D := D.comp (α.app Y).hom (D.comp h (α.app X).inv)
    rcases hGFull g_D with ⟨f, hf⟩
    refine ⟨f, ?_⟩
    apply cancel_left_iso (α.app Y)
    rw [α.naturality f, hf]
    dsimp [g_D]
    rw [← D.comp_assoc (α.app Y).hom, ← D.comp_assoc h, (α.app X).inv_hom, D.comp_id]
  · intro X Y f₁ f₂ h
    apply hGFaith
    apply cancel_right_iso (α.app X)
    rw [← α.naturality f₁, ← α.naturality f₂, h]
  · intro Y
    rcases hGEss Y with ⟨X, ⟨e⟩⟩
    exact ⟨X, ⟨catIsoTrans (α.app X) e⟩⟩

private lemma isEquiv_cancel_left {C D E : Cat} {G : CatFunctor D E} {F : CatFunctor C D}
    (hG : IsEquiv G) (hGF : IsEquiv (compFunctor G F)) : IsEquiv F := by
  rcases hG with ⟨hGFull, hGFaith, _⟩
  rcases hGF with ⟨hGFFull, hGFFaith, hGFEss⟩
  refine ⟨?_, ?_, ?_⟩
  · intro X Y g
    rcases hGFFull (G.mapHom g) with ⟨f, hf⟩
    exact ⟨f, hGFaith _ _ hf⟩
  · intro X Y f₁ f₂ h
    apply hGFFaith
    dsimp [compFunctor]
    rw [h]
  · intro Y
    rcases hGFEss (G.mapObj Y) with ⟨X, ⟨e⟩⟩
    exact ⟨X, liftCatIso G hGFull hGFaith e⟩

private lemma gaga_via_finite_cover (S : FiniteCoverGAGASystem) : IsEquiv S.curveAnFun := by
  have hMod : IsEquiv (pushModFunctor S.baseAnFun S.algStruct) :=
    pushModFunctor_isEquiv S.baseAlg S.baseAn S.baseAnFun S.baseEquiv S.algStruct
  have hRHS : IsEquiv (compFunctor (pushModFunctor S.baseAnFun S.algStruct) S.pushAlgFun) :=
    isEquiv_comp hMod S.pushAlgEquiv
  have hLHS : IsEquiv (compFunctor S.pushAnFun S.curveAnFun) :=
    isEquiv_of_natIso S.commIso hRHS
  exact isEquiv_cancel_left S.pushAnEquiv hLHS

/-! ## Part 5: Concrete Birkhoff–Grothendieck $\mathbb{P}^1$ & Smooth Elliptic Witness -/

private lemma homogPoly_ext {d : Int} {p q : HomogPoly d}
    (h : ∀ k : Nat, p.coeff k = q.coeff k) : p = q := by
  cases p with | mk cp vp =>
    cases q with | mk cq vq =>
      have hfun : cp = cq := funext h
      subst hfun
      rfl

private lemma homogPoly_neg_eq_zero (d : Int) (hd : d < 0) (p : HomogPoly d) :
    p = hzero d := by
  apply homogPoly_ext
  intro k
  exact p.vanish k (by omega)

private lemma sumRange_zero_from (m : Nat) (g : Nat → Int) (h : ∀ i, i < m → g i = 0) :
    sumRange m g = 0 := by
  induction m with
  | zero => rfl
  | succ n ih =>
    dsimp [sumRange]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
    rfl

private lemma elliptic_factorization_LR :
    hmul ellipticFactorL ellipticFactorR = ellipticQuartic := by
  apply homogPoly_ext
  intro k
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | k + 5 =>
    change sumRange (k + 6) (fun i => ellipticFactorL.coeff i * ellipticFactorR.coeff (k + 5 - i)) = 0
    apply sumRange_zero_from
    intro i _
    cases i with
    | zero => rfl
    | succ m =>
      change 0 * ellipticFactorR.coeff (k + 5 - (m + 1)) = 0
      exact Int.zero_mul _

private lemma elliptic_factorization_RL :
    hmul ellipticFactorR ellipticFactorL = ellipticQuartic := by
  apply homogPoly_ext
  intro k
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | k + 5 =>
    change sumRange (k + 6) (fun i => ellipticFactorR.coeff i * ellipticFactorL.coeff (k + 5 - i)) = 0
    apply sumRange_zero_from
    intro i hi
    match i with
    | 0 =>
      have : k + 5 - 0 = k + 5 := by omega
      rw [this]; rfl
    | 1 | 2 => rfl
    | 3 =>
      have : k + 5 - 3 = k + 2 := by omega
      rw [this]; rfl
    | m + 4 =>
      change 0 * ellipticFactorL.coeff (k + 5 - (m + 4)) = 0
      exact Int.zero_mul _

private lemma elliptic_bundle_simple (φ : EllipticBundleEnd) (h : IsEllipticAlgLinear φ) :
    φ.u = 0 ∧ φ.v = 0 ∧ φ.c = φ.d := by
  rcases h with ⟨h1, _, h3, _⟩
  have h1_0 : (hmul (linearForm φ.u φ.v) ellipticFactorL).coeff 0 = (hzero (1 + 1)).coeff 0 :=
    congrArg (fun p => p.coeff 0) h1
  have h1_1 : (hmul (linearForm φ.u φ.v) ellipticFactorL).coeff 1 = (hzero (1 + 1)).coeff 1 :=
    congrArg (fun p => p.coeff 1) h1
  have h3_0 : (hmul (constPoly φ.d) ellipticFactorL).coeff 0 =
      (hmul ellipticFactorL (constPoly φ.c)).coeff 0 :=
    congrArg (fun p => p.coeff 0) h3
  dsimp [hmul, sumRange, linearForm, ellipticFactorL, constPoly, hzero] at h1_0 h1_1 h3_0
  omega

end OMA.S_mo_365588

theorem OMA.solution : type_of% @OMA.S_mo_365588.main := by
  refine ⟨OMA.S_mo_365588.algebraize_algebra,
    OMA.S_mo_365588.algebraize_module,
    OMA.S_mo_365588.pushModFunctor_isEquiv,
    OMA.S_mo_365588.gaga_via_finite_cover,
    ⟨OMA.S_mo_365588.homogPoly_neg_eq_zero,
     ⟨OMA.S_mo_365588.elliptic_factorization_LR, OMA.S_mo_365588.elliptic_factorization_RL⟩,
     ?_,
     ?_,
     OMA.S_mo_365588.elliptic_bundle_simple⟩⟩
  · intro a b
    rw [OMA.S_mo_365588.elliptic_factorization_RL, OMA.S_mo_365588.elliptic_factorization_LR]
    exact ⟨rfl, rfl⟩
  · intro k
    omega
