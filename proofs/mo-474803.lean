import OMAStatements.S_mo_474803

namespace OMA.S_mo_474803

/-! ### Part 1: First-principles Hecke operator laws -/

private theorem nat_pow_pos (p : Nat) (hp : 2 ≤ p) : ∀ e : Nat, 0 < p ^ e
  | 0 => by simp
  | e + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (nat_pow_pos p hp e) (by omega)

private theorem nat_le_pow (p : Nat) (hp : 2 ≤ p) : ∀ e : Nat, e ≤ p ^ e
  | 0 => by simp
  | e + 1 => by
    have ih := nat_le_pow p hp e
    have hpos := nat_pow_pos p hp e
    rw [Nat.pow_succ]
    have h2 : p ^ e * 2 ≤ p ^ e * p := Nat.mul_le_mul_left (p ^ e) hp
    omega

private theorem hecke_laws (p k : Nat) (chi_p : Int) (f : Nat → Int)
    (hp : 2 ≤ p) (hf1 : f 1 = 1)
    (heig : ∀ n : Nat, heckeOp p k chi_p f n = f p * f n) :
    (f p * f p - f (p * p) = chi_p * ((p ^ (k - 1) : Nat) : Int)) ∧
    (∀ m : Nat,
      f (p ^ (m + 2)) = f p * f (p ^ (m + 1)) - chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ m)) ∧
    (∀ m : Nat,
      f (p ^ (m + 1)) * f (p ^ (m + 1)) - f (p ^ m) * f (p ^ (m + 2)) =
        (chi_p * ((p ^ (k - 1) : Nat) : Int)) ^ (m + 1)) ∧
    (chi_p = 0 → f p * f p - f (p * p) = 0 ∧ ∀ m : Nat, f (p ^ m) = (f p) ^ m) := by
  have hp0 : 0 < p := by omega
  have hsq : f p * f p - f (p * p) = chi_p * ((p ^ (k - 1) : Nat) : Int) := by
    have h := heig p
    simp only [heckeOp, Nat.dvd_refl, ↓reduceIte, Nat.div_self hp0, hf1, Int.mul_one] at h
    omega
  have hrec : ∀ m : Nat,
      f (p ^ (m + 2)) = f p * f (p ^ (m + 1)) - chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ m) := by
    intro m
    have h := heig (p ^ (m + 1))
    simp only [heckeOp] at h
    have hdvd : p ∣ p ^ (m + 1) := by
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left p (p ^ m)
    have hmul : p * p ^ (m + 1) = p ^ (m + 2) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    have hdiv : p ^ (m + 1) / p = p ^ m := by
      rw [Nat.pow_succ, Nat.mul_div_cancel _ hp0]
    rw [if_pos hdvd, hmul, hdiv] at h
    omega
  have hcass : ∀ m : Nat,
      f (p ^ (m + 1)) * f (p ^ (m + 1)) - f (p ^ m) * f (p ^ (m + 2)) =
        (chi_p * ((p ^ (k - 1) : Nat) : Int)) ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_zero, Nat.pow_one, hf1, Int.one_mul]
      have hp2 : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
      rw [hp2, Int.pow_one]
      exact hsq
    | succ m ih =>
      have hr : f (p ^ (m + 3)) = f p * f (p ^ (m + 2)) - chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ (m + 1)) :=
        hrec (m + 1)
      have h1 : f (p ^ (m + 2)) * f (p ^ (m + 2)) - f (p ^ (m + 1)) * f (p ^ (m + 3)) =
          (chi_p * ((p ^ (k - 1) : Nat) : Int)) *
          (f (p ^ (m + 1)) * f (p ^ (m + 1)) - f (p ^ m) * f (p ^ (m + 2))) := by
        rw [hr, Int.mul_sub, Int.mul_sub]
        have hstep := hrec m
        have ha : f (p ^ (m + 2)) * f (p ^ (m + 2)) - f (p ^ (m + 1)) * (f p * f (p ^ (m + 2))) =
            -(chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ m) * f (p ^ (m + 2))) := by
          have hl : f (p ^ (m + 2)) * f (p ^ (m + 2)) - f (p ^ (m + 1)) * (f p * f (p ^ (m + 2))) =
              (f (p ^ (m + 2)) - f p * f (p ^ (m + 1))) * f (p ^ (m + 2)) := by
            rw [Int.sub_mul, Int.mul_left_comm (f (p ^ (m + 1))) (f p) (f (p ^ (m + 2))),
                Int.mul_comm (f (p ^ (m + 1))) (f (p ^ (m + 2)))]
            rw [Int.mul_comm (f (p ^ (m + 2))) (f (p ^ (m + 1)))]
            rw [Int.mul_assoc]
          rw [hl, hstep]
          have hsub : f p * f (p ^ (m + 1)) - chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ m) -
              f p * f (p ^ (m + 1)) = -(chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ m)) := by omega
          rw [hsub, Int.neg_mul]
        have hb : f (p ^ (m + 1)) * (chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ (m + 1))) =
            chi_p * ((p ^ (k - 1) : Nat) : Int) * (f (p ^ (m + 1)) * f (p ^ (m + 1))) := by
          rw [Int.mul_left_comm]
        have hc : chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ m) * f (p ^ (m + 2)) =
            chi_p * ((p ^ (k - 1) : Nat) : Int) * (f (p ^ m) * f (p ^ (m + 2))) :=
          Int.mul_assoc _ _ _
        rw [hb]
        omega
      rw [h1, ih, Int.mul_comm, ← Int.pow_succ]
  refine ⟨hsq, hrec, hcass, ?_⟩
  intro hchi
  refine ⟨?_, ?_⟩
  · rw [hsq, hchi, Int.zero_mul]
  · intro m
    induction m with
    | zero => simp [hf1]
    | succ m ih =>
      cases m with
      | zero => simp only [Nat.zero_add, Nat.pow_one, Int.pow_one]
      | succ m =>
        have hr := hrec m
        rw [hchi, Int.zero_mul, Int.zero_mul, Int.sub_zero] at hr
        rw [hr, ih, Int.mul_comm, ← Int.pow_succ]

/-! ### Part 2: Exact `p`-adic valuation, deterministic weight recovery & uniqueness -/

private theorem padicLogAux_pow (p : Nat) (hp : 2 ≤ p) :
    ∀ (e fuel : Nat), e ≤ fuel → padicLogAux p fuel (p ^ e) = e
  | 0, fuel, _ => by
    cases fuel with
    | zero => rfl
    | succ f =>
      rw [Nat.pow_zero, padicLogAux]
      have hmod : 1 % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [if_neg]
      intro ⟨_, _, h⟩
      exact hmod h
  | e + 1, fuel, hle => by
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [padicLogAux]
      have hpos : 0 < p ^ (e + 1) := nat_pow_pos p hp (e + 1)
      have hmod : p ^ (e + 1) % p = 0 := by
        rw [Nat.pow_succ]
        exact Nat.mul_mod_left (p ^ e) p
      have hdiv : p ^ (e + 1) / p = p ^ e := by
        rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
      rw [if_pos ⟨hp, hpos, hmod⟩, hdiv, padicLogAux_pow p hp e f (by omega)]
      omega

private theorem padicLog_pow (p : Nat) (hp : 2 ≤ p) (e : Nat) :
    padicLog p (p ^ e) = e :=
  padicLogAux_pow p hp e (p ^ e) (nat_le_pow p hp e)

private theorem weight_recovery (p k : Nat) (chi_p : Int) (f : Nat → Int)
    (hp : 2 ≤ p) (hk : 1 ≤ k) (hchi : chi_p = 1 ∨ chi_p = -1)
    (hf1 : f 1 = 1) (heig : ∀ n : Nat, heckeOp p k chi_p f n = f p * f n) :
    f p * f p - f (p * p) ≠ 0 ∧ recoverWeight p (f p) (f (p * p)) = k := by
  have hsq := (hecke_laws p k chi_p f hp hf1 heig).1
  have hpos : 0 < p ^ (k - 1) := nat_pow_pos p hp (k - 1)
  have hne : f p * f p - f (p * p) ≠ 0 := by
    rw [hsq]
    rcases hchi with rfl | rfl
    · rw [Int.one_mul]; omega
    · rw [Int.neg_mul, Int.one_mul]; omega
  have habs : Int.natAbs (f p * f p - f (p * p)) = p ^ (k - 1) := by
    rw [hsq]
    rcases hchi with rfl | rfl
    · rw [Int.one_mul]; exact Int.natAbs_natCast (p ^ (k - 1))
    · rw [Int.neg_mul, Int.one_mul, Int.natAbs_neg]; exact Int.natAbs_natCast (p ^ (k - 1))
  refine ⟨hne, ?_⟩
  simp only [recoverWeight, habs, padicLog_pow p hp (k - 1)]
  omega

private theorem weight_uniqueness (p k₁ k₂ : Nat) (chi₁ chi₂ : Int) (f g : Nat → Int)
    (hp : 2 ≤ p) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hchi₁ : chi₁ = 1 ∨ chi₁ = -1) (hchi₂ : chi₂ = 1 ∨ chi₂ = -1)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (heigf : ∀ n : Nat, heckeOp p k₁ chi₁ f n = f p * f n)
    (heigg : ∀ n : Nat, heckeOp p k₂ chi₂ g n = g p * g n)
    (hp_eq : f p = g p) (hp2_eq : f (p * p) = g (p * p)) :
    k₁ = k₂ ∧ chi₁ = chi₂ := by
  have h1 := (weight_recovery p k₁ chi₁ f hp hk₁ hchi₁ hf1 heigf).2
  have h2 := (weight_recovery p k₂ chi₂ g hp hk₂ hchi₂ hg1 heigg).2
  have hk : k₁ = k₂ := by
    rw [← h1, ← h2, hp_eq, hp2_eq]
  have hsq1 := (hecke_laws p k₁ chi₁ f hp hf1 heigf).1
  have hsq2 := (hecke_laws p k₂ chi₂ g hp hg1 heigg).1
  rw [hp_eq, hp2_eq, hk] at hsq1
  have hceq : chi₁ * ((p ^ (k₂ - 1) : Nat) : Int) = chi₂ * ((p ^ (k₂ - 1) : Nat) : Int) := by
    rw [← hsq1, hsq2]
  have hpos : 0 < p ^ (k₂ - 1) := nat_pow_pos p hp (k₂ - 1)
  have hchi_eq : chi₁ = chi₂ := by
    rcases hchi₁ with rfl | rfl <;> rcases hchi₂ with rfl | rfl
    · rfl
    · rw [Int.one_mul, Int.neg_mul, Int.one_mul] at hceq; omega
    · rw [Int.one_mul, Int.neg_mul, Int.one_mul] at hceq; omega
    · rfl
  exact ⟨hk, hchi_eq⟩

/-! ### Part 3: Concrete verification on `Δ`, `f₁₁`, and `f₅` -/

private theorem concrete_eigenforms :
    (coeffAt deltaTrunc 1 = 1 ∧ coeffAt deltaTrunc 2 = -24 ∧ coeffAt deltaTrunc 4 = -1472 ∧
      coeffAt deltaTrunc 3 = 252 ∧ coeffAt deltaTrunc 9 = -113643 ∧
      recoverWeight 2 (coeffAt deltaTrunc 2) (coeffAt deltaTrunc 4) = 12 ∧
      recoverWeight 3 (coeffAt deltaTrunc 3) (coeffAt deltaTrunc 9) = 12) ∧
    (coeffAt f11Trunc 1 = 1 ∧ coeffAt f11Trunc 2 = -2 ∧ coeffAt f11Trunc 4 = 2 ∧
      coeffAt f11Trunc 3 = -1 ∧ coeffAt f11Trunc 9 = -2 ∧
      recoverWeight 2 (coeffAt f11Trunc 2) (coeffAt f11Trunc 4) = 2 ∧
      recoverWeight 3 (coeffAt f11Trunc 3) (coeffAt f11Trunc 9) = 2) ∧
    (coeffAt f5Trunc 1 = 1 ∧ coeffAt f5Trunc 2 = -4 ∧ coeffAt f5Trunc 4 = 8 ∧
      coeffAt f5Trunc 3 = 2 ∧ coeffAt f5Trunc 9 = -23 ∧
      recoverWeight 2 (coeffAt f5Trunc 2) (coeffAt f5Trunc 4) = 4 ∧
      recoverWeight 3 (coeffAt f5Trunc 3) (coeffAt f5Trunc 9) = 4) := by
  decide

end OMA.S_mo_474803

theorem OMA.solution : type_of% @OMA.S_mo_474803.main := by
  refine ⟨OMA.S_mo_474803.hecke_laws, ?_, OMA.S_mo_474803.concrete_eigenforms⟩
  exact ⟨OMA.S_mo_474803.weight_recovery, OMA.S_mo_474803.weight_uniqueness⟩
