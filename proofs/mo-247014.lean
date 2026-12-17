import OMAStatements.S_mo_247014

namespace OMA.S_mo_247014

private theorem pow_pos_of_ge_two {p : Nat} (hp : 2 ≤ p) : ∀ k : Nat, 0 < p ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (pow_pos_of_ge_two hp k) (Nat.lt_of_lt_of_le (by decide) hp)

private theorem not_dvd_one_of_ge_two {p : Nat} (hp : 2 ≤ p) : ¬ (p ∣ 1) := by
  intro ⟨q, hq⟩
  cases q with
  | zero =>
    rw [Nat.mul_zero] at hq
    exact Nat.noConfusion hq
  | succ r =>
    have hge : 2 ≤ p * (r + 1) := by
      have h1 : p ≤ p * (r + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos r)
      exact Nat.le_trans hp h1
    rw [← hq] at hge
    exact Nat.not_succ_le_self 1 hge

private theorem padicVal_one {p : Nat} (hp : 2 ≤ p) : PadicVal p 1 0 :=
  ⟨1, (Nat.one_mul 1).symm, not_dvd_one_of_ge_two hp⟩

private theorem padicVal_pow {p : Nat} (hp : 2 ≤ p) (k : Nat) : PadicVal p (p ^ k) k :=
  ⟨1, (Nat.mul_one (p ^ k)).symm, not_dvd_one_of_ge_two hp⟩

private theorem padicVal_mul {p a b k₁ k₂ : Nat} (hp : IsPrimeNat p)
    (ha : PadicVal p a k₁) (hb : PadicVal p b k₂) :
    PadicVal p (a * b) (k₁ + k₂) := by
  rcases ha with ⟨m₁, hm₁, hnd₁⟩
  rcases hb with ⟨m₂, hm₂, hnd₂⟩
  refine ⟨m₁ * m₂, ?_, ?_⟩
  · rw [hm₁, hm₂, Nat.pow_add, Nat.mul_assoc,
        ← Nat.mul_assoc m₁ (p ^ k₂) m₂, Nat.mul_comm m₁ (p ^ k₂),
        Nat.mul_assoc (p ^ k₂) m₁ m₂, ← Nat.mul_assoc (p ^ k₁) (p ^ k₂)]
  · intro hdvd
    cases hp.2 m₁ m₂ hdvd with
    | inl h1 => exact hnd₁ h1
    | inr h2 => exact hnd₂ h2

private theorem padicVal_unique_aux {p n k₁ k₂ : Nat} (hp : 2 ≤ p)
    (h1 : PadicVal p n k₁) (h2 : PadicVal p n k₂) (hlt : k₁ < k₂) : False := by
  rcases h1 with ⟨m₁, hm₁, hnd₁⟩
  rcases h2 with ⟨m₂, hm₂, _⟩
  have heq1 : p ^ k₁ * m₁ = p ^ k₂ * m₂ := hm₁.symm.trans hm₂
  have hdiff : k₂ = k₁ + (k₂ - k₁) := (Nat.add_sub_cancel' (Nat.le_of_lt hlt)).symm
  rw [hdiff, Nat.pow_add, Nat.mul_assoc] at heq1
  have hm1 : m₁ = p ^ (k₂ - k₁) * m₂ :=
    Nat.eq_of_mul_eq_mul_left (pow_pos_of_ge_two hp k₁) heq1
  have hdpos : 0 < k₂ - k₁ := Nat.sub_pos_of_lt hlt
  have hsub : k₂ - k₁ = (k₂ - k₁ - 1) + 1 := (Nat.sub_add_cancel hdpos).symm
  rw [hsub, Nat.pow_succ, Nat.mul_comm (p ^ (k₂ - k₁ - 1)) p, Nat.mul_assoc] at hm1
  exact hnd₁ ⟨p ^ (k₂ - k₁ - 1) * m₂, hm1⟩

private theorem padicVal_unique {p n k₁ k₂ : Nat} (hp : IsPrimeNat p)
    (h1 : PadicVal p n k₁) (h2 : PadicVal p n k₂) : k₁ = k₂ := by
  cases Nat.lt_trichotomy k₁ k₂ with
  | inl hlt => exact False.elim (padicVal_unique_aux hp.1 h1 h2 hlt)
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt => exact False.elim (padicVal_unique_aux hp.1 h2 h1 hgt)

private theorem shioda_tate_disc {p : Nat} (X : EllipticSSK3 p) :
    X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen =
      listProd X.fiberDiscs * X.regNum := by
  rw [X.index_disc_formula,
      Nat.mul_assoc (X.torsOrder * X.torsOrder) (p ^ (2 * X.sigma)) X.regDen,
      X.orth_height_formula,
      Nat.mul_assoc (X.torsOrder * X.torsOrder) X.detTsat X.regNum]

private theorem artin_val_identity {p : Nat} (hp : IsPrimeNat p) (X : EllipticSSK3 p)
    {vT vTors vNum vDen : Nat}
    (hT : PadicVal p (listProd X.fiberDiscs) vT)
    (hTors : PadicVal p X.torsOrder vTors)
    (hNum : PadicVal p X.regNum vNum)
    (hDen : PadicVal p X.regDen vDen) :
    2 * X.sigma + 2 * vTors + vDen = vT + vNum := by
  have hL1 : PadicVal p (X.torsOrder * X.torsOrder) (vTors + vTors) :=
    padicVal_mul hp hTors hTors
  have hL2 : PadicVal p (X.torsOrder * X.torsOrder * p ^ (2 * X.sigma))
      (vTors + vTors + 2 * X.sigma) :=
    padicVal_mul hp hL1 (padicVal_pow hp.1 (2 * X.sigma))
  have hL3 : PadicVal p (X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen)
      (vTors + vTors + 2 * X.sigma + vDen) :=
    padicVal_mul hp hL2 hDen
  have hR : PadicVal p (listProd X.fiberDiscs * X.regNum) (vT + vNum) :=
    padicVal_mul hp hT hNum
  rw [shioda_tate_disc X] at hL3
  have heq : vTors + vTors + 2 * X.sigma + vDen = vT + vNum :=
    padicVal_unique hp hL3 hR
  have h2t : vTors + vTors = 2 * vTors := by
    rw [Nat.two_mul]
  rw [h2t, Nat.add_comm (2 * vTors) (2 * X.sigma)] at heq
  exact heq

private def exChar2 : EllipticSSK3 2 where
  sigma := 1
  sigma_bounds := ⟨Nat.le_refl 1, by decide⟩
  fiberRanks := [16, 4]
  fiberDiscs := [4, 4]
  mwRank := 0
  torsOrder := 2
  detTsat := 4
  regNum := 1
  regDen := 1
  shioda_tate_rank := rfl
  index_disc_formula := rfl
  orth_height_formula := rfl

private def exChar3 : EllipticSSK3 3 where
  sigma := 1
  sigma_bounds := ⟨Nat.le_refl 1, by decide⟩
  fiberRanks := [6, 6, 6]
  fiberDiscs := [3, 3, 3]
  mwRank := 2
  torsOrder := 3
  detTsat := 3
  regNum := 3
  regDen := 1
  shioda_tate_rank := rfl
  index_disc_formula := rfl
  orth_height_formula := rfl

end OMA.S_mo_247014

open OMA.S_mo_247014 in
theorem OMA.solution : type_of% @OMA.S_mo_247014.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p n k₁ k₂ hp h1 h2
    exact padicVal_unique hp h1 h2
  · intro p a b k₁ k₂ hp ha hb
    exact padicVal_mul hp ha hb
  · intro p X
    refine ⟨?_, shioda_tate_disc X⟩
    have h := X.shioda_tate_rank
    have h2 : X.mwRank + listSum X.fiberRanks + 2 = 20 + 2 := by
      rw [Nat.add_comm (X.mwRank + listSum X.fiberRanks) 2,
          ← Nat.add_assoc 2 X.mwRank (listSum X.fiberRanks),
          Nat.add_comm 2 X.mwRank,
          Nat.add_assoc X.mwRank 2 (listSum X.fiberRanks)]
      exact h
    exact Nat.add_right_cancel h2
  · intro p hp X vT vTors vNum vDen hT hTors hNum hDen
    have hid := artin_val_identity hp X hT hTors hNum hDen
    refine ⟨hid, ?_⟩
    have hsub1 : vT + vNum - vDen = 2 * X.sigma + 2 * vTors := by
      rw [← hid, Nat.add_sub_cancel]
    have hsub2 : vT + vNum - vDen - 2 * vTors = 2 * X.sigma := by
      rw [hsub1, Nat.add_sub_cancel]
    rw [hsub2, Nat.mul_div_cancel_left X.sigma (by decide)]
  · intro p hp X vT vTors hNum1 hDen1 hT hTors
    have hNum : PadicVal p X.regNum 0 := by rw [hNum1]; exact padicVal_one hp.1
    have hDen : PadicVal p X.regDen 0 := by rw [hDen1]; exact padicVal_one hp.1
    have hid := artin_val_identity hp X hT hTors hNum hDen
    rw [Nat.add_zero, Nat.add_zero] at hid
    exact hid
  · exact ⟨exChar2, exChar3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
