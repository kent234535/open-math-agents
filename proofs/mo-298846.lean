import OMAStatements.S_mo_298846

namespace OMA.S_mo_298846.Proof

private theorem snakeMap_into_kernel_and_mul (D : IsogenyCompletionDiagram)
    (z w : D.barCover.Carrier) (hz : D.piBar.toFun z = D.barQuot.one) :
    inCongruenceKernel D (snakeMap D z) ∧
    snakeMap D (D.barCover.mul z w) = D.hatQuot.mul (snakeMap D z) (snakeMap D w) := by
  constructor
  · unfold inCongruenceKernel snakeMap
    rw [D.comm, D.pCover_right_inv, hz]
  · unfold snakeMap
    rw [D.pCoverInv.map_mul, D.piHat.map_mul]

private theorem snakeMap_eq_one_iff (D : IsogenyCompletionDiagram) (z : D.barCover.Carrier) :
    snakeMap D z = D.hatQuot.one ↔
    ∃ x : D.hatCover.Carrier, D.piHat.toFun x = D.hatQuot.one ∧ D.pCover.toFun x = z := by
  constructor
  · intro h
    exact ⟨D.pCoverInv.toFun z, h, D.pCover_right_inv z⟩
  · rintro ⟨x, hx, rfl⟩
    unfold snakeMap
    rw [D.pCover_left_inv, hx]

private theorem quotientHasCSP_iff (D : IsogenyCompletionDiagram)
    (hsurj : ∀ g : D.hatQuot.Carrier, ∃ x : D.hatCover.Carrier, D.piHat.toFun x = g) :
    quotientHasCSP D ↔
    ∀ z : D.barCover.Carrier, D.piBar.toFun z = D.barQuot.one →
      ∃ x : D.hatCover.Carrier, D.piHat.toFun x = D.hatQuot.one ∧ D.pCover.toFun x = z := by
  constructor
  · intro hcsp z hz
    have hker : inCongruenceKernel D (snakeMap D z) :=
      (snakeMap_into_kernel_and_mul D z z hz).1
    have hone : snakeMap D z = D.hatQuot.one := hcsp (snakeMap D z) hker
    exact (snakeMap_eq_one_iff D z).mp hone
  · intro hall g hg
    rcases hsurj g with ⟨x, rfl⟩
    have hbar : D.piBar.toFun (D.pCover.toFun x) = D.barQuot.one := by
      rw [← D.comm]
      exact hg
    rcases hall (D.pCover.toFun x) hbar with ⟨x', hx', hp⟩
    have hxx' : x' = x := by
      have h1 := congrArg D.pCoverInv.toFun hp
      rw [D.pCover_left_inv, D.pCover_left_inv] at h1
      exact h1
    rw [← hxx', hx']

private theorem diagRoots_not_surj (n : Nat) (hn : 3 ≤ n) :
    ∃ p : Fin n × Fin n, ∀ x : Fin n, diagRoots n x ≠ p := by
  refine ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), ?_⟩
  intro x hx
  unfold diagRoots at hx
  have h1 : x = ⟨1, by omega⟩ := congrArg Prod.fst hx
  have h2 : x = ⟨0, by omega⟩ := congrArg Prod.snd hx
  have h10 : (⟨1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := h1.symm.trans h2
  have hv : (1 : Nat) = 0 := congrArg Fin.val h10
  omega

end OMA.S_mo_298846.Proof

theorem OMA.solution : type_of% @OMA.S_mo_298846.main :=
  ⟨OMA.S_mo_298846.Proof.snakeMap_into_kernel_and_mul,
   OMA.S_mo_298846.Proof.snakeMap_eq_one_iff,
   OMA.S_mo_298846.Proof.quotientHasCSP_iff,
   OMA.S_mo_298846.Proof.diagRoots_not_surj⟩
