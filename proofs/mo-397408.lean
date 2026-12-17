import OMAStatements.S_mo_397408

namespace OMA.S_mo_397408

private theorem isSpecial_alcoveVertex_iff (m : Nat) (t : Fin (m + 1)) :
    IsSpecialVertex m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m := by
  constructor
  · intro h
    if h0 : t.val = 0 then
      exact Or.inl h0
    else if hm : t.val = m then
      exact Or.inr hm
    else
      have hlt : t.val < m := by omega
      have hpos : 0 < t.val := by omega
      let i : Fin m := ⟨0, by omega⟩
      let j : Fin m := ⟨t.val, hlt⟩
      have hij : i.val < j.val := hpos
      obtain ⟨⟨k, hk⟩, _⟩ := h i j hij
      dsimp [alcoveVertex, i, j] at hk
      simp only [hpos, ↓reduceIte, Nat.lt_irrefl] at hk
      omega
  · intro ht i j _
    rcases ht with h0 | hm
    · dsimp [alcoveVertex]
      have hi : ¬ i.val < t.val := by omega
      have hj : ¬ j.val < t.val := by omega
      simp only [hi, hj, ↓reduceIte]
      exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
    · dsimp [alcoveVertex]
      have hi : i.val < t.val := by omega
      have hj : j.val < t.val := by omega
      simp only [hi, hj, ↓reduceIte]
      exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩⟩

private theorem preservesPrefix_inv_iff {m : Nat} (t : Fin (m + 1)) (w : SignedPerm m) :
    PreservesPrefix t w ↔ ∀ i : Fin m, (w.invFun i).val < t.val ↔ i.val < t.val := by
  constructor
  · intro h i
    have hi := h (w.invFun i)
    rw [w.right_inv i] at hi
    exact hi.symm
  · intro h i
    have hi := h (w.toFun i)
    rw [w.left_inv i] at hi
    exact hi.symm

private theorem lift_alcoveVertex_iff (m : Nat) (t : Fin (m + 1)) (w : SignedPerm m) :
    (∃ g : AffineWeylElem m, g.linear = w ∧ g.act (alcoveVertex m t) = alcoveVertex m t) ↔
      PreservesPrefix t w := by
  rw [preservesPrefix_inv_iff]
  constructor
  · rintro ⟨g, rfl, hact⟩ i
    have hi := congrArg (fun f => f i) hact
    dsimp [AffineWeylElem.act, SignedPerm.act, alcoveVertex] at hi
    cases hsign : g.linear.sign i <;> simp only [hsign, Bool.false_eq_true, ↓reduceIte] at hi
    · split at hi <;> split at hi <;> constructor <;> intro h <;> first | assumption | omega
    · split at hi <;> split at hi <;> constructor <;> intro h <;> first | assumption | omega
  · intro h
    let sh : Fin m → Int := fun i =>
      if i.val < t.val then (if w.sign i then 1 else 0) else 0
    refine ⟨⟨sh, w⟩, rfl, ?_⟩
    funext i
    dsimp [AffineWeylElem.act, SignedPerm.act, alcoveVertex, sh]
    have hi := h i
    if hit : i.val < t.val then
      have hinv : (w.invFun i).val < t.val := hi.mpr hit
      simp only [hit, hinv, ↓reduceIte]
      cases hsign : w.sign i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    else
      have hinv : ¬ (w.invFun i).val < t.val := fun h' => hit (hi.mp h')
      simp only [hit, hinv, ↓reduceIte]
      cases hsign : w.sign i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem swap_involutive {m : Nat} (a b i : Fin m) :
    (if (if i = a then b else if i = b then a else i) = a then b
     else if (if i = a then b else if i = b then a else i) = b then a
     else (if i = a then b else if i = b then a else i)) = i := by
  if hia : i = a then
    rw [hia, if_pos rfl]
    if hba : b = a then
      rw [if_pos hba, hba]
    else
      rw [if_neg hba, if_pos rfl]
  else
    rw [if_neg hia]
    if hib : i = b then
      rw [hib, if_pos rfl, if_pos rfl]
    else
      rw [if_neg hib, if_neg hia, if_neg hib]

private def swapSignedPerm {m : Nat} (a b : Fin m) : SignedPerm m where
  toFun i := if i = a then b else if i = b then a else i
  invFun i := if i = a then b else if i = b then a else i
  left_inv i := swap_involutive a b i
  right_inv i := swap_involutive a b i
  sign _ := false

private theorem hasFullWeylStabilizer_alcoveVertex_iff (m : Nat) (t : Fin (m + 1)) :
    HasFullWeylStabilizer m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m := by
  constructor
  · intro h
    if h0 : t.val = 0 then
      exact Or.inl h0
    else if hm : t.val = m then
      exact Or.inr hm
    else
      have hlt : t.val < m := by omega
      have hpos : 0 < t.val := by omega
      let a : Fin m := ⟨0, by omega⟩
      let b : Fin m := ⟨t.val, hlt⟩
      have hpres : PreservesPrefix t (swapSignedPerm a b) :=
        (lift_alcoveVertex_iff m t (swapSignedPerm a b)).mp (h (swapSignedPerm a b))
      have ha := hpres a
      dsimp [swapSignedPerm] at ha
      have : b.val < t.val := ha.mpr hpos
      dsimp [b] at this
      omega
  · intro ht w
    rw [lift_alcoveVertex_iff]
    intro i
    rcases ht with h0 | hm
    · constructor <;> intro h <;> omega
    · have h1 : (w.toFun i).val < t.val := by
        have := (w.toFun i).isLt
        omega
      have h2 : i.val < t.val := by
        have := i.isLt
        omega
      exact ⟨fun _ => h2, fun _ => h1⟩

private theorem isHyperspecial_alcoveVertex_iff (m : Nat) (t : Fin (m + 1)) :
    IsHyperspecialVertex m (alcoveVertex m t) ↔ t.val = 0 := by
  constructor
  · rintro ⟨_, hdiv⟩
    if h0 : t.val = 0 then
      exact h0
    else
      have hpos : 0 < t.val := by omega
      have hm : 0 < m := by omega
      obtain ⟨k, hk⟩ := hdiv ⟨0, hm⟩
      dsimp [alcoveVertex] at hk
      simp only [hpos, ↓reduceIte] at hk
      omega
  · intro h0
    refine ⟨(isSpecial_alcoveVertex_iff m t).mpr (Or.inl h0), fun i => ?_⟩
    dsimp [alcoveVertex]
    have hi : ¬ i.val < t.val := by omega
    simp only [hi, ↓reduceIte]
    exact ⟨0, by omega⟩

private theorem sumFin_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    sumFin m f = sumFin m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    dsimp [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem sumFin_prefix_two (k : Nat) (t : Nat) (ht : t ≤ k) :
    sumFin k (fun i => if i.val < t then (2 : Int) else 0) = 2 * (t : Int) := by
  induction k generalizing t with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0
    rfl
  | succ k ih =>
    dsimp [sumFin]
    if htk : t ≤ k then
      have hlast : ¬ k < t := by omega
      simp only [hlast, ↓reduceIte]
      rw [ih t htk]
      omega
    else
      have hteq : t = k + 1 := by omega
      subst hteq
      have hlast : k < k + 1 := Nat.lt_succ_self k
      simp only [hlast, ↓reduceIte]
      have hcongr :
          sumFin k (fun i : Fin k => if i.val < k + 1 then (2 : Int) else 0) =
          sumFin k (fun i : Fin k => if i.val < k then (2 : Int) else 0) := by
        apply sumFin_congr
        intro i
        have hi1 : i.val < k + 1 := by
          have := i.isLt
          omega
        have hi2 : i.val < k := i.isLt
        simp only [hi1, hi2, ↓reduceIte]
      rw [hcongr, ih k (Nat.le_refl k)]
      omega

private theorem stdLattice_props (m : Nat) (t : Fin (m + 1)) :
    (stdLattice m t).IsParahoricChain ∧
      quotientDualDim m (stdLattice m t) = 2 * (t.val : Int) ∧
      ((stdLattice m t).IsSelfDual ↔ t.val = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [stdLattice, LatticeProfile.dual]
      split <;> omega
    · dsimp [stdLattice, LatticeProfile.dual]
      omega
    · intro i
      dsimp [stdLattice, LatticeProfile.dual]
      split <;> omega
  · dsimp [quotientDualDim, stdLattice, LatticeProfile.dual]
    have hcongr :
        sumFin m (fun i : Fin m =>
          ((if i.val < t.val then (1 : Int) else 0) - 0) +
          (0 - -(if i.val < t.val then (1 : Int) else 0))) =
        sumFin m (fun i : Fin m => if i.val < t.val then (2 : Int) else 0) := by
      apply sumFin_congr
      intro i
      split <;> omega
    rw [hcongr, sumFin_prefix_two m t.val (by omega)]
    omega
  · constructor
    · intro hsd
      if h0 : t.val = 0 then
        exact h0
      else
        have hpos : 0 < t.val := by omega
        have hm : 0 < m := by omega
        have hEq := congrArg (fun L => L.posVal ⟨0, hm⟩) hsd
        dsimp [stdLattice, LatticeProfile.dual] at hEq
        simp only [hpos, ↓reduceIte] at hEq
        omega
    · intro h0
      dsimp [LatticeProfile.IsSelfDual, stdLattice, LatticeProfile.dual]
      congr 1
      · funext i
        have hi : ¬ i.val < t.val := by omega
        simp only [hi, ↓reduceIte]
      · funext i
        have hi : ¬ i.val < t.val := by omega
        simp only [hi, ↓reduceIte]
        rfl

private theorem hasFullWeylStabilizerGU_alcoveVertex_iff (m : Nat) (t : Fin (m + 1)) (z : Int) :
    HasFullWeylStabilizerGU m (alcoveVertex m t, z) ↔ t.val = 0 ∨ t.val = m := by
  rw [← hasFullWeylStabilizer_alcoveVertex_iff m t]
  constructor
  · intro h w
    obtain ⟨g, hlin, hact⟩ := h w
    exact ⟨g, hlin, congrArg Prod.fst hact⟩
  · intro h w
    obtain ⟨g, hlin, hact⟩ := h w
    refine ⟨g, hlin, ?_⟩
    dsimp [AffineWeylElem.actGU]
    rw [hact]

private theorem odd_similitude_even_val (m : Nat) (vc vdet : Int)
    (h : ((2 * m + 1 : Nat) : Int) * vc = 2 * vdet) : 2 ∣ vc := by
  refine ⟨vdet - (m : Int) * vc, ?_⟩
  have hcast : ((2 * m + 1 : Nat) : Int) = 2 * (m : Int) + 1 := by omega
  rw [hcast] at h
  have hexp : (2 * (m : Int) + 1) * vc = 2 * ((m : Int) * vc) + vc := by
    rw [Int.add_mul, Int.one_mul, Int.mul_assoc]
  rw [hexp] at h
  omega

end OMA.S_mo_397408

theorem OMA.solution : type_of% @OMA.S_mo_397408.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m t
    exact ⟨OMA.S_mo_397408.isSpecial_alcoveVertex_iff m t,
           OMA.S_mo_397408.hasFullWeylStabilizer_alcoveVertex_iff m t⟩
  · intro m t
    exact OMA.S_mo_397408.isHyperspecial_alcoveVertex_iff m t
  · intro m t w
    exact OMA.S_mo_397408.lift_alcoveVertex_iff m t w
  · intro m t hpos hlt
    exact ⟨fun h => by
             rcases (OMA.S_mo_397408.isSpecial_alcoveVertex_iff m t).mp h with h0 | hm <;> omega,
           fun h => by
             rcases (OMA.S_mo_397408.hasFullWeylStabilizer_alcoveVertex_iff m t).mp h with h0 | hm <;> omega⟩
  · intro m t
    exact OMA.S_mo_397408.stdLattice_props m t
  · intro m t z
    exact OMA.S_mo_397408.hasFullWeylStabilizerGU_alcoveVertex_iff m t z
  · intro m vc vdet h
    exact OMA.S_mo_397408.odd_similitude_even_val m vc vdet h
