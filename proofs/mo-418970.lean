import OMAStatements.S_mo_418970

namespace OMA.P_mo_418970

open OMA.S_mo_418970

private lemma natCast_zero_q : ((0 : Nat) : ℚ) = 0 := rfl

private lemma natCast_one_q : ((0 + 1 : Nat) : ℚ) = 1 := rfl

private lemma natCast_succ_ne_zero (n : Nat) : ((n + 1 : Nat) : ℚ) ≠ 0 := by
  intro h
  have h1 : ((n + 1 : Nat) : Int) = 0 := congrArg Rat.num h
  omega

private lemma natCast_succ_eq (n : Nat) : ((n + 1 : Nat) : ℚ) = ((n : Nat) : ℚ) + 1 := by
  rw [Rat.natCast_add]
  rfl

private lemma weyl_comm (w : WeylPoly) (i j : Nat) :
    mulT (mulD w) i j - mulD (mulT w) i j = w i j := by
  cases j with
  | zero =>
    unfold mulT mulD
    dsimp only
    cases i with
    | zero =>
      dsimp only
      rw [Rat.zero_add, natCast_one_q, Rat.one_mul, Rat.sub_eq_add_neg]
      simp
    | succ i' =>
      dsimp only
      rw [Rat.zero_add, natCast_one_q, Rat.one_mul, Rat.sub_eq_add_neg]
      simp
  | succ j' =>
    unfold mulT mulD
    dsimp only
    rw [natCast_succ_eq (j' + 1), Rat.add_mul, Rat.one_mul]
    cases i with
    | zero =>
      dsimp only
      rw [Rat.zero_add, Rat.zero_add, Rat.sub_eq_add_neg]
      rw [Rat.add_comm (((j' + 1 : Nat) : ℚ) * w 0 (j' + 1)) (w 0 (j' + 1))]
      rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    | succ i' =>
      dsimp only
      set A : ℚ := w i' j'
      set B : ℚ := ((j' + 1 : Nat) : ℚ) * w (i' + 1) (j' + 1)
      rw [← Rat.add_assoc A B (w (i' + 1) (j' + 1))]
      rw [Rat.sub_eq_add_neg, Rat.add_comm (A + B) (w (i' + 1) (j' + 1))]
      rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private lemma actDT_formula (p : PolyD) (n : Nat) :
    actDT p n = ((n + 1 : Nat) : ℚ) * p n := by
  unfold actDT actT actD
  rfl

private lemma actTD_formula (p : PolyD) (n : Nat) :
    actTD p n = ((n : Nat) : ℚ) * p n := by
  cases n with
  | zero =>
    unfold actTD actD actT
    dsimp only
    rw [natCast_zero_q, Rat.zero_mul]
  | succ n' =>
    unfold actTD actD actT
    rfl

private lemma actDT_finSupp (p : PolyD) (hp : FinSupp p) : FinSupp (actDT p) := by
  rcases hp with ⟨N, hN⟩
  refine ⟨N, fun j hj => ?_⟩
  rw [actDT_formula, hN j hj, Rat.mul_zero]

private lemma actTD_finSupp (p : PolyD) (hp : FinSupp p) : FinSupp (actTD p) := by
  rcases hp with ⟨N, hN⟩
  refine ⟨N, fun j hj => ?_⟩
  rw [actTD_formula, hN j hj, Rat.mul_zero]

private lemma constPoly_finSupp (c : ℚ) : FinSupp (constPoly c) := by
  refine ⟨1, fun j hj => ?_⟩
  unfold constPoly
  have hne : j ≠ 0 := by omega
  simp [hne]

private lemma mul_eq_zero_right_of_ne {a b : ℚ} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by
  have h1 := congrArg (fun x => a⁻¹ * x) hab
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1
  exact h1

end OMA.P_mo_418970

open OMA.S_mo_418970 OMA.P_mo_418970 in
theorem OMA.solution : type_of% @OMA.S_mo_418970.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Weyl algebra commutator and quotient to transfer bimodule D / t*D = Q[d_t]
    refine ⟨weyl_comm, ?_, ?_⟩
    · intro w hw
      constructor
      · intro j
        cases j with
        | zero => unfold mulD; rfl
        | succ j' => unfold mulD; exact hw j'
      · intro j
        unfold mulT
        dsimp only
        rw [hw (j + 1), Rat.mul_zero, Rat.zero_add]
    · intro w j
      constructor
      · cases j with
        | zero => rfl
        | succ j' => rfl
      · unfold modT mulT actT
        dsimp only
        rw [Rat.zero_add]
  · -- Part 2: Li*(Q[t, t^{-1}]) = 0 via both Weyl presentation and Laurent Koszul complex
    refine ⟨actDT_formula, actDT_finSupp, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      funext n
      have hn : actDT p n = 0 := congrFun hp n
      rw [actDT_formula] at hn
      exact mul_eq_zero_right_of_ne (natCast_succ_ne_zero n) hn
    · intro q hq
      rcases hq with ⟨N, hN⟩
      refine ⟨fun n => ((n + 1 : Nat) : ℚ)⁻¹ * q n, ?_, ?_⟩
      · refine ⟨N, fun j hj => ?_⟩
        dsimp only
        rw [hN j hj, Rat.mul_zero]
      · funext n
        rw [actDT_formula]
        rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (natCast_succ_ne_zero n), Rat.one_mul]
    · intro f hf
      rcases hf with ⟨N, hN⟩
      refine ⟨N + 1, fun k hk => ?_⟩
      unfold laurentMulT
      apply hN (k - 1)
      omega
    · intro f g hfg
      funext k
      have hk := congrFun hfg (k + 1)
      unfold laurentMulT at hk
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at hk
      exact hk
    · intro g hg
      rcases hg with ⟨N, hN⟩
      refine ⟨fun k => g (k + 1), ?_, ?_⟩
      · refine ⟨N + 1, fun k hk => ?_⟩
        dsimp only
        apply hN (k + 1)
        omega
      · funext k
        unfold laurentMulT
        dsimp only
        have hsub : k - 1 + 1 = k := by omega
        rw [hsub]
  · -- Part 3: Dual D-module j_! O_{G_m} = D / D*(t * d_t) has 1D ker and 1D coker
    have him : ∀ q : PolyD, FinSupp q → ((∃ p : PolyD, FinSupp p ∧ actTD p = q) ↔ q 0 = 0) := by
      intro q hq
      constructor
      · rintro ⟨p, _, hpq⟩
        have h0 := congrFun hpq 0
        rw [actTD_formula, natCast_zero_q, Rat.zero_mul] at h0
        exact h0.symm
      · intro hq0
        rcases hq with ⟨N, hN⟩
        refine ⟨fun n => match n with | 0 => 0 | n' + 1 => ((n' + 1 : Nat) : ℚ)⁻¹ * q (n' + 1), ?_, ?_⟩
        · refine ⟨N, fun j hj => ?_⟩
          cases j with
          | zero => rfl
          | succ j' =>
            dsimp only
            rw [hN (j' + 1) hj, Rat.mul_zero]
        · funext n
          cases n with
          | zero =>
            rw [actTD_formula, natCast_zero_q, Rat.zero_mul, hq0]
          | succ n' =>
            rw [actTD_formula]
            dsimp only
            rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (natCast_succ_ne_zero n'), Rat.one_mul]
    have h1ne0 : (1 : ℚ) ≠ 0 := by intro h; cases h
    refine ⟨actTD_formula, actTD_finSupp, ?_, ?_, ?_, him, ?_, ?_⟩
    · intro p
      constructor
      · rintro ⟨_, hp0⟩
        refine ⟨p 0, ?_⟩
        funext n
        cases n with
        | zero => unfold constPoly; rfl
        | succ n' =>
          unfold constPoly
          have hn := congrFun hp0 (n' + 1)
          rw [actTD_formula] at hn
          have hz : p (n' + 1) = 0 := mul_eq_zero_right_of_ne (natCast_succ_ne_zero n') hn
          simp [hz]
      · rintro ⟨c, rfl⟩
        refine ⟨constPoly_finSupp c, ?_⟩
        funext n
        rw [actTD_formula]
        cases n with
        | zero => rw [natCast_zero_q, Rat.zero_mul]; rfl
        | succ n' =>
          unfold constPoly zeroPoly
          simp [Rat.mul_zero]
    · intro c1 c2 h
      have h0 := congrFun h 0
      unfold constPoly at h0
      exact h0
    · intro h
      have h0 := congrFun h 0
      unfold constPoly zeroPoly at h0
      exact h1ne0 h0
    · rintro ⟨p, hp, hp1⟩
      have h0 : constPoly 1 0 = 0 := (him (constPoly 1) (constPoly_finSupp 1)).mp ⟨p, hp, hp1⟩
      unfold constPoly at h0
      exact h1ne0 h0
    · intro q hq
      let q' : PolyD := fun n => if n = 0 then 0 else q n
      have hq'fs : FinSupp q' := by
        rcases hq with ⟨N, hN⟩
        refine ⟨N, fun j hj => ?_⟩
        dsimp only [q']
        split
        · rfl
        · exact hN j hj
      have hq'0 : q' 0 = 0 := rfl
      rcases (him q' hq'fs).mpr hq'0 with ⟨p, hpfs, hpq'⟩
      refine ⟨p, hpfs, ?_⟩
      funext n
      unfold addPoly constPoly
      rw [hpq']
      cases n with
      | zero =>
        simp [q']
      | succ n' =>
        simp [q']
