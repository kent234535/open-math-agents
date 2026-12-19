import OMAStatements.S_mo_218732
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.StdBasis

open TensorProduct OMA.S_mo_218732

private theorem normalVolume {B M : Type} [CommRing B] [AddCommGroup M]
    [Module B M] {n : ℕ} (e : M ≃ₗ[B] (Fin n → B)) :
    Nonempty ((⋀[B]^n (Module.Dual B M)) ≃ₗ[B] B) := by
  classical
  let b := (Pi.basisFun B (Fin n)).map e.symm
  let w := b.dualBasis.exteriorPower n
  have hc : Fintype.card (Set.powersetCard (Fin n) n) = Fintype.card Unit := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.choose_self, Fintype.card_unit]
  exact ⟨w.equiv (Module.Basis.singleton Unit B) (Fintype.equivOfCardEq hc)⟩

theorem OMA.solution : type_of% @OMA.S_mo_218732.main := by
  intro R T _ _ _ _ I n c
  let h := I.tensorCotangentEquiv R T
  let v := (c.restrictScalars R).baseChange R T _ _
  let p := TensorProduct.piRight R T T (fun _ : Fin n => R ⧸ I)
  let e := h.symm.trans (v.trans p)
  refine ⟨e, ?_, e.isScalarTower (T ⊗[R] (R ⧸ I)), ?_⟩
  · intro t x i
    change p (v (h.symm (h (t ⊗ₜ[R] x)))) i = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · let := e.toAddEquiv.module (T ⊗[R] (R ⧸ I))
    exact normalVolume (e.toAddEquiv.linearEquiv (T ⊗[R] (R ⧸ I)))
