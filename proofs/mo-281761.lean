import OMAStatements.S_mo_281761

open OMA.S_mo_281761

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_zero {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]
    rfl

private theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

private theorem finSum_eq_single {n : Nat} (f : Fin n → Int) (k : Fin n)
    (h : ∀ i : Fin n, i.val ≠ k.val → f i = 0) :
    finSum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases hk : k.val = m
    · have hzero : finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        apply finSum_zero
        intro i
        apply h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        dsimp only
        omega
      have hk_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = k := Fin.ext hk.symm
      rw [hzero, hk_eq]
      omega
    · have hklt : k.val < m := by omega
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := h ⟨m, Nat.lt_succ_self m⟩ (by dsimp only; omega)
      have hprev := ih (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hklt⟩
        (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
      have hkeq : (⟨k.val, Nat.lt_succ_of_lt hklt⟩ : Fin (m + 1)) = k := Fin.ext rfl
      rw [hprev, hkeq, hlast]
      omega

private theorem sympForm_skew (n : Nat) (u v : Fin (2 * n) → Int) :
    sympForm n u v = -sympForm n v u := by
  unfold sympForm
  rw [← finSum_neg]
  apply finSum_congr
  intro i
  rw [Int.mul_comm (v ⟨2 * i.val, by omega⟩) (u ⟨2 * i.val + 1, by omega⟩),
      Int.mul_comm (v ⟨2 * i.val + 1, by omega⟩) (u ⟨2 * i.val, by omega⟩)]
  omega

private theorem sympForm_nondeg (n : Nat) (u : Fin (2 * n) → Int)
    (h : ∀ v : Fin (2 * n) → Int, sympForm n u v = 0) :
    ∀ j : Fin (2 * n), u j = 0 := by
  intro j
  let k : Fin n := ⟨j.val / 2, by omega⟩
  by_cases hpar : j.val % 2 = 0
  · let v : Fin (2 * n) → Int := fun r => if r.val = 2 * k.val + 1 then 1 else 0
    have hv := h v
    unfold sympForm at hv
    have hsingle := finSum_eq_single
      (fun i : Fin n =>
        u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ -
        u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩)
      k (by
        intro i hi
        have h1 : v ⟨2 * i.val + 1, by omega⟩ = 0 := by
          change (if 2 * i.val + 1 = 2 * k.val + 1 then (1 : Int) else 0) = 0
          exact if_neg (by omega)
        have h2 : v ⟨2 * i.val, by omega⟩ = 0 := by
          change (if 2 * i.val = 2 * k.val + 1 then (1 : Int) else 0) = 0
          exact if_neg (by omega)
        rw [h1, h2]
        simp)
    rw [hsingle] at hv
    have hv1 : v ⟨2 * k.val + 1, by omega⟩ = 1 := by
      change (if 2 * k.val + 1 = 2 * k.val + 1 then (1 : Int) else 0) = 1
      exact if_pos rfl
    have hv0 : v ⟨2 * k.val, by omega⟩ = 0 := by
      change (if 2 * k.val = 2 * k.val + 1 then (1 : Int) else 0) = 0
      exact if_neg (by omega)
    rw [hv1, hv0, Int.mul_one, Int.mul_zero, Int.sub_zero] at hv
    have hj : (⟨2 * k.val, by omega⟩ : Fin (2 * n)) = j := Fin.ext (by dsimp only [k]; omega)
    rw [hj] at hv
    exact hv
  · let v : Fin (2 * n) → Int := fun r => if r.val = 2 * k.val then 1 else 0
    have hv := h v
    unfold sympForm at hv
    have hsingle := finSum_eq_single
      (fun i : Fin n =>
        u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ -
        u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩)
      k (by
        intro i hi
        have h1 : v ⟨2 * i.val + 1, by omega⟩ = 0 := by
          change (if 2 * i.val + 1 = 2 * k.val then (1 : Int) else 0) = 0
          exact if_neg (by omega)
        have h2 : v ⟨2 * i.val, by omega⟩ = 0 := by
          change (if 2 * i.val = 2 * k.val then (1 : Int) else 0) = 0
          exact if_neg (by omega)
        rw [h1, h2]
        simp)
    rw [hsingle] at hv
    have hv1 : v ⟨2 * k.val + 1, by omega⟩ = 0 := by
      change (if 2 * k.val + 1 = 2 * k.val then (1 : Int) else 0) = 0
      exact if_neg (by omega)
    have hv0 : v ⟨2 * k.val, by omega⟩ = 1 := by
      change (if 2 * k.val = 2 * k.val then (1 : Int) else 0) = 1
      exact if_pos rfl
    rw [hv1, hv0, Int.mul_zero, Int.mul_one, Int.zero_sub] at hv
    have hj : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) = j := Fin.ext (by dsimp only [k]; omega)
    rw [hj] at hv
    omega

private theorem stdLagFrame_isLag (n : Nat) : IsLagFrame n (stdLagFrame n) := by
  intro a b
  unfold sympForm
  apply finSum_zero
  intro i
  have ha : stdLagFrame n a ⟨2 * i.val + 1, by omega⟩ = 0 := by
    unfold stdLagFrame
    dsimp only
    exact if_neg (by omega)
  have hb : stdLagFrame n b ⟨2 * i.val + 1, by omega⟩ = 0 := by
    unfold stdLagFrame
    dsimp only
    exact if_neg (by omega)
  rw [ha, hb]
  simp

private theorem pull_ringPowSucc_zero {R S : Type} (CR : CohomRing R) (CS : CohomRing S)
    (ι : PullbackHom CR CS) (ω : R) (p : Nat) (hω : ι.pull ω = CS.zero) :
    ι.pull (ringPowSucc CR ω p) = CS.zero := by
  induction p with
  | zero => exact hω
  | succ m ih =>
    simp only [ringPowSucc]
    rw [ι.map_mul, hω, ih, CS.zero_mul]

private theorem pull_pow_mul_zero {R S : Type} (CR : CohomRing R) (CS : CohomRing S)
    (ι : PullbackHom CR CS) (ω β : R) (p : Nat) (hω : ι.pull ω = CS.zero) :
    ι.pull (CR.mul (ringPowSucc CR ω p) β) = CS.zero := by
  rw [ι.map_mul, pull_ringPowSucc_zero CR CS ι ω p hω, CS.zero_mul]

private theorem pairSymp1On3_lagTorusT6 :
    ∀ (a : Fin 3) (c : Fin 6), pairSymp1On3 a c lagTorusT6 = 0 := by
  decide

private theorem pairingT6_lagTorusT6 (β : Fin 6 → Int) : pairingT6 β lagTorusT6 = 0 := by
  unfold pairingT6
  apply finSum_zero
  intro a
  apply finSum_zero
  intro c
  rw [pairSymp1On3_lagTorusT6 a c, Int.mul_zero]

private theorem test_omega (T : Torus4) (P : TorusPullback T) (u v : Fin 8) :
    P.test u v (pullOmega P) = pairingOmega2FormT8 u v T := by
  unfold pullOmega
  rw [P.test_add, P.test_add, P.test_add, P.on_basis, P.on_basis, P.on_basis, P.on_basis]
  unfold pairingOmega2FormT8
  change _ = (((0 : Int) + pairSympAnd2FormOn4 0 u v T) +
    pairSympAnd2FormOn4 1 u v T) + pairSympAnd2FormOn4 2 u v T +
      pairSympAnd2FormOn4 3 u v T
  rw [Int.zero_add]

private theorem impossible (P : TorusPullback counterexampleTorusT8) :
    pullOmega P ≠ P.zero := by
  intro h
  have hp := test_omega counterexampleTorusT8 P 2 4
  have hp24 : pairingOmega2FormT8 2 4 counterexampleTorusT8 = 1 := by decide
  rw [h, P.test_zero, hp24] at hp
  exact (by decide : (0 : Int) ≠ 1) hp

theorem OMA.solution : type_of% @OMA.S_mo_281761.main := by
  exact ⟨sympForm_skew,
         sympForm_nondeg,
         stdLagFrame_isLag,
         fun CR CS ι ω β p hω => pull_pow_mul_zero CR CS ι ω β p hω,
         pairingT6_lagTorusT6,
         by decide,
         ⟨by decide, by decide⟩,
         test_omega,
         impossible⟩
