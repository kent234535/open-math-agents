import OMAStatements.S_mo_406336

namespace OMA.S_mo_406336.Proof

private theorem eulerPoly_append {R : Type} [CommRing R] (α β : List R) (T : R) :
    eulerPoly (α ++ β) T = eulerPoly α T * eulerPoly β T := by
  induction α with
  | nil =>
    simp only [List.nil_append, eulerPoly, one_mul]
  | cons a as ih =>
    simp only [List.cons_append, eulerPoly]
    rw [ih]
    ring

private theorem eulerPoly_twist_one {R : Type} [CommRing R] (α : List R) (T : R) :
    eulerPoly (twistParams 1 α) T = eulerPoly α T := by
  induction α with
  | nil => rfl
  | cons a as ih =>
    simp only [twistParams, List.map_cons, eulerPoly] at ih ⊢
    rw [one_mul, ih]

private theorem eulerPoly_sq_eq_mul_neg {R : Type} [CommRing R] (α : List R) (T : R) :
    eulerPoly (α.map (fun a => a * a)) (T * T) =
      eulerPoly α T * eulerPoly (twistParams (-1) α) T := by
  induction α with
  | nil =>
    simp only [twistParams, List.map_nil, eulerPoly, mul_one]
  | cons a as ih =>
    simp only [twistParams, List.map_cons, eulerPoly] at ih ⊢
    rw [ih]
    ring

private theorem baseChange_factor (R : Type) [CommRing R] (s : SplitType) (α : List R) (T : R) :
    baseChangeEuler s α T = eulerPoly α T * eulerPoly (twistParams (quadSign s) α) T := by
  cases s with
  | split =>
    dsimp only [baseChangeEuler, quadSign]
    rw [eulerPoly_twist_one]
  | inert =>
    dsimp only [baseChangeEuler, quadSign]
    exact eulerPoly_sq_eq_mul_neg α T

private theorem baseChange_twist_inv (R : Type) [CommRing R] (s : SplitType)
    (α : List R) (T : R) :
    baseChangeEuler s (twistParams (quadSign s) α) T = baseChangeEuler s α T := by
  cases s with
  | split =>
    dsimp only [baseChangeEuler, quadSign]
    rw [eulerPoly_twist_one]
  | inert =>
    dsimp only [baseChangeEuler, quadSign, twistParams]
    have hmap : (α.map (fun a => (-1 : R) * a)).map (fun a => a * a) =
        α.map (fun a => a * a) := by
      induction α with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons]
        have hsq : ((-1 : R) * a) * ((-1 : R) * a) = a * a := by ring
        rw [hsq, ih]
    rw [hmap]

private theorem automorphicInd_split (R : Type) [CommRing R] (β₁ β₂ : List R) (T : R) :
    automorphicIndEuler .split β₁ β₂ T = eulerPoly β₁ T * eulerPoly β₂ T ∧
    automorphicIndEuler .split β₁ β₂ T = automorphicIndEuler .split β₂ β₁ T := by
  dsimp only [automorphicIndEuler]
  rw [eulerPoly_append, eulerPoly_append]
  exact ⟨rfl, mul_comm _ _⟩

private theorem automorphicInd_inert (R : Type) [CommRing R] (β₁ β₂ γ : List R) (T : R) :
    automorphicIndEuler .inert β₁ β₂ (-T) = automorphicIndEuler .inert β₁ β₂ T ∧
    (β₁ = γ.map (fun g => g * g) →
      automorphicIndEuler .inert β₁ β₂ T = eulerPoly (γ ++ twistParams (-1) γ) T) := by
  constructor
  · dsimp only [automorphicIndEuler]
    have hneg : (-T) * (-T) = T * T := by ring
    rw [hneg]
  · intro hβ
    dsimp only [automorphicIndEuler]
    rw [hβ, eulerPoly_sq_eq_mul_neg, eulerPoly_append]

private theorem baseChange_mackey (R : Type) [CommRing R] (s : SplitType) (α : List R) (T : R) :
    baseChangeEuler s α T = eulerPoly (α ++ twistParams (quadSign s) α) T := by
  rw [baseChange_factor, eulerPoly_append]

end OMA.S_mo_406336.Proof

theorem OMA.solution : type_of% @OMA.S_mo_406336.main :=
  ⟨OMA.S_mo_406336.Proof.baseChange_factor,
   OMA.S_mo_406336.Proof.baseChange_twist_inv,
   OMA.S_mo_406336.Proof.automorphicInd_split,
   OMA.S_mo_406336.Proof.automorphicInd_inert,
   OMA.S_mo_406336.Proof.baseChange_mackey⟩
