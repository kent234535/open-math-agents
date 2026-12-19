import OMAStatements.S_mo_396440

namespace OMA.S_mo_396440

/-! ### Part 1: Characteristic 0 Baseline (`A^1_Q` and `G_{m,Q}`) -/

private theorem rat_ofInt_ne_zero {k : Int} (hk : k ≠ 0) : (k : Rat) ≠ 0 := by
  intro h
  have hnum : (k : Rat).num = (0 : Rat).num := congrArg Rat.num h
  exact hk hnum

private theorem rat_ofNat_succ_ne_zero (n : Nat) : (((n + 1 : Nat) : Rat)) ≠ 0 := by
  intro h
  have hnum : (((n + 1 : Nat) : Rat)).num = (0 : Rat).num := congrArg Rat.num h
  have h0 : Int.ofNat (n + 1) = Int.ofNat 0 := hnum
  exact Nat.succ_ne_zero n (Int.ofNat.inj h0)

private theorem rat_eq_zero_of_mul_eq_zero {a b : Rat} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by
  have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (fun x => a⁻¹ * x) hab
  rw [← Rat.mul_assoc, Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1
  exact h1

private theorem char0_ker_derivQ (f : SeriesQ) :
    (∀ n : Nat, derivQ f n = 0) ↔ (∀ n : Nat, n ≥ 1 → f n = 0) := by
  constructor
  · intro h n hn
    cases n with
    | zero => omega
    | succ m =>
      have hm := h m
      unfold derivQ at hm
      exact rat_eq_zero_of_mul_eq_zero (rat_ofNat_succ_ne_zero m) hm
  · intro h n
    unfold derivQ
    rw [h (n + 1) (by omega), Rat.mul_zero]

private theorem char0_surj_derivQ (ω : SeriesQ) : derivQ (antiderivQ ω) = ω := by
  funext n
  unfold derivQ antiderivQ
  dsimp only
  rw [Rat.mul_comm (ω n), ← Rat.mul_assoc,
      Rat.mul_inv_cancel _ (rat_ofNat_succ_ne_zero n), Rat.one_mul]

private theorem char0_laurent_residue_vanishes (f : LaurentQ) :
    derivLaurentQ f (-1) = 0 := by
  unfold derivLaurentQ
  have h0 : ((-1 + 1 : Int) : Rat) = 0 := by decide
  rw [h0, Rat.zero_mul]

private theorem char0_laurent_decomp (ω : LaurentQ) (k : Int) :
    ω k = residueFormQ (ω (-1)) k + derivLaurentQ (antiderivLaurentQ ω) k := by
  unfold residueFormQ derivLaurentQ antiderivLaurentQ
  by_cases hk : k = -1
  · subst hk
    have h0 : ((-1 + 1 : Int) : Rat) = 0 := by decide
    simp only [↓reduceIte, h0, Rat.zero_mul, Rat.add_zero]
  · have hk1 : k + 1 ≠ 0 := by omega
    have hne : ((k + 1 : Int) : Rat) ≠ 0 := rat_ofInt_ne_zero hk1
    have hsub : k + 1 - 1 = k := by omega
    simp only [hk, hk1, ↓reduceIte, hsub, Rat.zero_add]
    rw [Rat.mul_comm (ω k), ← Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.one_mul]

private theorem char0_laurent_exact_iff (ω : LaurentQ) :
    (∃ f : LaurentQ, derivLaurentQ f = ω) ↔ ω (-1) = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    exact char0_laurent_residue_vanishes f
  · intro hres
    refine ⟨antiderivLaurentQ ω, ?_⟩
    funext k
    have hd := char0_laurent_decomp ω k
    have hrf : residueFormQ (ω (-1)) k = 0 := by
      unfold residueFormQ
      split
      · exact hres
      · rfl
    rw [hrf, Rat.zero_add] at hd
    exact hd.symm

/-! ### Part 2: Failure of `A^1`-Homotopy Invariance & Poincaré Lemma in Char `p ≥ 2` -/

private theorem charp_mono_p_ker (p : Nat) (hp : p ≥ 2) (m : Nat) :
    derivP p hp (monoSeriesP p hp (p * m)) = zeroSeriesP p hp := by
  funext n
  apply Fin.ext
  unfold derivP monoSeriesP zeroSeriesP
  dsimp only
  by_cases h : n + 1 = p * m
  · simp only [h, ↓reduceIte, Nat.mul_one]
    exact Nat.mul_mod_right p m
  · simp only [h, ↓reduceIte, Nat.mul_zero, Nat.zero_mod]

private theorem charp_deriv_vanishes_at_pm_sub_1 (p : Nat) (hp : p ≥ 2)
    (f : SeriesP p) (m : Nat) :
    (derivP p hp f (p * m + (p - 1))).val = 0 := by
  unfold derivP
  dsimp only
  have h1 : p * m + (p - 1) + 1 = p * (m + 1) := by
    have : p - 1 + 1 = p := by omega
    rw [Nat.add_assoc, this, Nat.mul_succ]
  rw [h1, Nat.mul_assoc]
  exact Nat.mul_mod_right p ((m + 1) * (f (p * (m + 1))).val)

private theorem charp_nonexact_of_nonzero_cartier (p : Nat) (hp : p ≥ 2) (ω : SeriesP p)
    (h : ∃ m : Nat, (ω (p * m + (p - 1))).val ≠ 0) :
    ¬ ∃ f : SeriesP p, derivP p hp f = ω := by
  rintro ⟨f, hf⟩
  rcases h with ⟨m, hm⟩
  have h0 := charp_deriv_vanishes_at_pm_sub_1 p hp f m
  rw [hf] at h0
  exact hm h0

private theorem charp_mono_nonexact (p : Nat) (hp : p ≥ 2) (m : Nat) :
    ¬ ∃ f : SeriesP p, derivP p hp f = monoSeriesP p hp (p * m + (p - 1)) := by
  apply charp_nonexact_of_nonzero_cartier p hp
  refine ⟨m, ?_⟩
  unfold monoSeriesP
  simp

/-! ### Part 3: Constructive Cartier Isomorphism for Every Prime `p` -/

private theorem cartier_kills_deriv (p : Nat) (hp : p ≥ 2) (f : SeriesP p) :
    cartierOp p (derivP p hp f) = zeroSeriesP p hp := by
  funext m
  apply Fin.ext
  exact charp_deriv_vanishes_at_pm_sub_1 p hp f m

private theorem cartier_left_inv (p : Nat) (hp : p ≥ 2) (g : SeriesP p) :
    cartierOp p (invCartier p hp g) = g := by
  funext m
  unfold cartierOp invCartier
  have hp_pos : 0 < p := by omega
  have hmod : (p * m + (p - 1)) % p = p - 1 := by
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hdiv : (p * m + (p - 1)) / p = m := by
    rw [Nat.mul_add_div hp_pos]
    have hlt : p - 1 < p := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.add_zero]
  simp only [hmod, ↓reduceIte, hdiv]

private theorem prime_coprime_of_not_dvd {p a : Nat} (hprime : IsPrimeNat p) (hnd : ¬ p ∣ a) :
    Nat.Coprime a p := by
  unfold Nat.Coprime
  have hdvd_p : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hprime.2 (Nat.gcd a p) hdvd_p with h1 | hp_eq
  · exact h1
  · exfalso
    have hdvd_a : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
    rw [hp_eq] at hdvd_a
    exact hnd hdvd_a

private theorem prime_dvd_mul_left {p a b : Nat} (hprime : IsPrimeNat p)
    (hnd : ¬ p ∣ a) (hdvd : p ∣ a * b) : p ∣ b := by
  have hcop : Nat.Coprime p a := (prime_coprime_of_not_dvd hprime hnd).symm
  exact hcop.dvd_of_dvd_mul_left hdvd

private theorem charp_prime_ker_iff (p : Nat) (hprime : IsPrimeNat p) (f : SeriesP p) :
    derivP p hprime.1 f = zeroSeriesP p hprime.1 ↔
    ∀ k : Nat, ¬ (p ∣ k) → (f k).val = 0 := by
  have hp := hprime.1
  constructor
  · intro hker k hnd
    cases k with
    | zero => exact False.elim (hnd (Nat.dvd_zero p))
    | succ n =>
      have hval : (derivP p hp f n).val = (zeroSeriesP p hp n).val :=
        congrArg Fin.val (congrFun hker n)
      unfold derivP zeroSeriesP at hval
      dsimp only at hval
      have hdvd : p ∣ (n + 1) * (f (n + 1)).val := Nat.dvd_of_mod_eq_zero hval
      have hdvd_f : p ∣ (f (n + 1)).val := prime_dvd_mul_left hprime hnd hdvd
      have hlt : (f (n + 1)).val < p := (f (n + 1)).isLt
      rcases hdvd_f with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
        have : p * (q' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
        omega
  · intro hall
    funext n
    apply Fin.ext
    unfold derivP zeroSeriesP
    dsimp only
    by_cases hdiv : p ∣ (n + 1)
    · rcases hdiv with ⟨q, hq⟩
      rw [hq, Nat.mul_assoc]
      exact Nat.mul_mod_right p (q * (f (p * q)).val)
    · rw [hall (n + 1) hdiv, Nat.mul_zero, Nat.zero_mod]

/-- First-principles constructive extended Euclidean algorithm returning Bézout coefficients `(x, y)`
such that `(Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y`. -/
private def extGcd (a b : Nat) : Int × Int :=
  if b = 0 then (1, 0)
  else
    let res := extGcd b (a % b)
    (res.2, res.1 - ((a / b : Nat) : Int) * res.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹_›)

private theorem extGcd_spec (a b : Nat) :
    ((Nat.gcd a b : Nat) : Int) = (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 := by
  unfold extGcd
  split
  · rename_i hb
    subst hb
    simp
  · rename_i hb
    have ih := extGcd_spec b (a % b)
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
    rw [hgcd, ih]
    dsimp only
    have hdivmod : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
      have hnat : b * (a / b) + a % b = a := Nat.div_add_mod a b
      omega
    have hrem : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by omega
    rw [hrem, Int.sub_mul, Int.mul_sub]
    have hassoc : (b : Int) * ((a / b : Nat) : Int) * (extGcd b (a % b)).2 =
        (b : Int) * (((a / b : Nat) : Int) * (extGcd b (a % b)).2) := Int.mul_assoc _ _ _
    omega
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹_›)

/-- Constructive multiplicative inverse modulo a prime `p` via `extGcd`. -/
private def invModP (p a : Nat) : Nat :=
  (((extGcd a p).1 % (p : Int) + (p : Int)) % (p : Int)).toNat

private theorem mul_invModP_mod (p a : Nat) (hprime : IsPrimeNat p) (hnd : ¬ p ∣ a) :
    (a * invModP p a) % p = 1 := by
  have hp := hprime.1
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have hcop : Nat.gcd a p = 1 := prime_coprime_of_not_dvd hprime hnd
  have hbez : (1 : Int) = (a : Int) * (extGcd a p).1 + (p : Int) * (extGcd a p).2 := by
    have h := extGcd_spec a p
    rw [hcop] at h
    exact h
  have hrem_nonneg : 0 ≤ ((extGcd a p).1 % (p : Int) + (p : Int)) % (p : Int) :=
    Int.emod_nonneg _ (Int.ne_of_gt hp_pos)
  have hinv_eq : ((invModP p a : Nat) : Int) =
      ((extGcd a p).1 % (p : Int) + (p : Int)) % (p : Int) :=
    Int.toNat_of_nonneg hrem_nonneg
  have hinv_mod : ((invModP p a : Nat) : Int) % (p : Int) = (extGcd a p).1 % (p : Int) := by
    rw [hinv_eq, Int.emod_emod, Int.add_emod_right, Int.emod_emod]
  have hprod_mod : ((a : Int) * ((invModP p a : Nat) : Int)) % (p : Int) = 1 % (p : Int) := by
    calc ((a : Int) * ((invModP p a : Nat) : Int)) % (p : Int)
        = (((a : Int) % (p : Int)) * (((invModP p a : Nat) : Int) % (p : Int))) % (p : Int) :=
          Int.mul_emod _ _ _
      _ = (((a : Int) % (p : Int)) * ((extGcd a p).1 % (p : Int))) % (p : Int) := by
          rw [hinv_mod]
      _ = ((a : Int) * (extGcd a p).1) % (p : Int) := (Int.mul_emod _ _ _).symm
      _ = ((a : Int) * (extGcd a p).1 + (p : Int) * (extGcd a p).2) % (p : Int) := by
          rw [Int.add_mul_emod_self_left]
      _ = 1 % (p : Int) := by rw [← hbez]
  have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1] at hprod_mod
  have hcast : (((a * invModP p a) % p : Nat) : Int) =
      ((a : Int) * ((invModP p a : Nat) : Int)) % (p : Int) := by
    simp [Int.natCast_emod, Int.natCast_mul]
  have hfinal : (((a * invModP p a) % p : Nat) : Int) = (1 : Int) := by
    rw [hcast, hprod_mod]
  omega

private theorem cartier_exact_decomp (p : Nat) (hprime : IsPrimeNat p) (ω : SeriesP p) :
    ∃ F : SeriesP p,
      ω = addSeriesP hprime.1 (invCartier p hprime.1 (cartierOp p ω)) (derivP p hprime.1 F) := by
  have hp := hprime.1
  have hp_pos : 0 < p := by omega
  let F : SeriesP p := fun k =>
    match k with
    | 0 => ⟨0, hp_pos⟩
    | n + 1 =>
      if n % p = p - 1 then ⟨0, hp_pos⟩
      else ⟨((ω n).val * invModP p (n + 1)) % p, Nat.mod_lt _ hp_pos⟩
  refine ⟨F, ?_⟩
  funext n
  apply Fin.ext
  unfold addSeriesP invCartier cartierOp derivP
  dsimp only [F]
  by_cases hmod : n % p = p - 1
  · simp only [hmod, ↓reduceIte, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
    have hrec : p * (n / p) + (p - 1) = n := by
      have hdiv := Nat.div_add_mod n p
      rw [hmod] at hdiv
      exact hdiv
    rw [hrec]
    exact (Nat.mod_eq_of_lt (ω n).isLt).symm
  · simp only [hmod, ↓reduceIte, Nat.zero_add]
    have hnd : ¬ p ∣ (n + 1) := by
      intro hdvd
      have h0 : (n + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hlt : n % p < p := Nat.mod_lt n hp_pos
      have hstep : (n + 1) % p = (n % p + 1) % p := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
      rw [hstep] at h0
      have : n % p + 1 = p := by
        have hle : n % p + 1 ≤ p := by omega
        by_cases heq : n % p + 1 = p
        · exact heq
        · have hlt2 : n % p + 1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt2] at h0
          omega
      exact hmod (by omega)
    have hinv := mul_invModP_mod p (n + 1) hprime hnd
    have hcalc : ((n + 1) * (((ω n).val * invModP p (n + 1)) % p) % p) % p = (ω n).val := by
      rw [Nat.mod_mod]
      calc ((n + 1) * (((ω n).val * invModP p (n + 1)) % p)) % p
          = (((n + 1) % p) * ((((ω n).val * invModP p (n + 1)) % p) % p)) % p := Nat.mul_mod _ _ _
        _ = (((n + 1) % p) * (((ω n).val * invModP p (n + 1)) % p)) % p := by rw [Nat.mod_mod]
        _ = ((n + 1) * ((ω n).val * invModP p (n + 1))) % p := (Nat.mul_mod _ _ _).symm
        _ = ((ω n).val * ((n + 1) * invModP p (n + 1))) % p := by
            rw [← Nat.mul_assoc, Nat.mul_comm (n + 1) (ω n).val, Nat.mul_assoc]
        _ = (((ω n).val % p) * (((n + 1) * invModP p (n + 1)) % p)) % p := Nat.mul_mod _ _ _
        _ = ((ω n).val * 1) % p := by
            rw [Nat.mod_eq_of_lt (ω n).isLt, hinv]
        _ = (ω n).val := by
            rw [Nat.mul_one, Nat.mod_eq_of_lt (ω n).isLt]
    exact hcalc.symm

private theorem cartier_exact_iff (p : Nat) (hprime : IsPrimeNat p) (ω : SeriesP p) :
    (∃ F : SeriesP p, derivP p hprime.1 F = ω) ↔
    cartierOp p ω = zeroSeriesP p hprime.1 := by
  constructor
  · rintro ⟨F, rfl⟩
    exact cartier_kills_deriv p hprime.1 F
  · intro hC
    rcases cartier_exact_decomp p hprime ω with ⟨F, hF⟩
    refine ⟨F, ?_⟩
    rw [hF, hC]
    funext n
    apply Fin.ext
    unfold addSeriesP invCartier zeroSeriesP
    dsimp only
    by_cases hmod : n % p = p - 1
    · simp only [hmod, ↓reduceIte, Nat.zero_add]
      exact (Nat.mod_eq_of_lt (derivP p hprime.1 F n).isLt).symm
    · simp only [hmod, ↓reduceIte, Nat.zero_add]
      exact (Nat.mod_eq_of_lt (derivP p hprime.1 F n).isLt).symm

/-! ### Part 4: Failure of Gysin Purity on `G_{m, F_p}` in Characteristic `p ≥ 2` -/

private theorem charp_laurent_vanishes_at_pm_sub_1 (p : Nat) (hp : p ≥ 2)
    (f : LaurentP p) (m : Int) :
    (derivLaurentP p hp f (Int.ofNat p * m - 1)).val = 0 := by
  unfold derivLaurentP
  dsimp only
  have h1 : Int.ofNat p * m - 1 + 1 = (p : Int) * m := by
    rw [Int.ofNat_eq_natCast]
    omega
  rw [h1, Int.mul_assoc, Int.mul_emod_right]
  rfl

private theorem charp_laurent_mono_nonexact (p : Nat) (hp : p ≥ 2) (m : Int) :
    ¬ ∃ f : LaurentP p, derivLaurentP p hp f = laurentMonoP p hp (Int.ofNat p * m - 1) := by
  rintro ⟨f, hf⟩
  have h0 := charp_laurent_vanishes_at_pm_sub_1 p hp f m
  rw [hf] at h0
  unfold laurentMonoP at h0
  simp at h0

end OMA.S_mo_396440

open OMA.S_mo_396440

theorem OMA.solution : type_of% @OMA.S_mo_396440.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨
      OMA.S_mo_396440.char0_ker_derivQ,
      OMA.S_mo_396440.char0_surj_derivQ,
      OMA.S_mo_396440.char0_laurent_residue_vanishes,
      OMA.S_mo_396440.char0_laurent_decomp,
      OMA.S_mo_396440.char0_laurent_exact_iff
    ⟩
  · exact ⟨
      OMA.S_mo_396440.charp_mono_p_ker,
      OMA.S_mo_396440.charp_deriv_vanishes_at_pm_sub_1,
      OMA.S_mo_396440.charp_nonexact_of_nonzero_cartier,
      OMA.S_mo_396440.charp_mono_nonexact
    ⟩
  · exact ⟨
      OMA.S_mo_396440.cartier_kills_deriv,
      OMA.S_mo_396440.cartier_left_inv,
      OMA.S_mo_396440.charp_prime_ker_iff,
      OMA.S_mo_396440.cartier_exact_decomp,
      OMA.S_mo_396440.cartier_exact_iff
    ⟩
  · exact ⟨
      OMA.S_mo_396440.charp_laurent_vanishes_at_pm_sub_1,
      OMA.S_mo_396440.charp_laurent_mono_nonexact
    ⟩
  · intro p hp
    refine ⟨laurentMonoP p hp (-(p : Int)), ⟨p, ?_⟩, ?_, ?_⟩
    · intro k hk
      have hn : k ≠ -(p : Int) := by
        intro e
        subst k
        simp at hk
      simp [laurentMonoP, hn]
    · intro k
      by_cases h : k + 1 = -(p : Int)
      · unfold derivLaurentP
        dsimp only
        rw [h]
        have e : -(p : Int) = (p : Int) * (-1) := by omega
        rw [e, Int.mul_assoc, Int.mul_emod_right]
        rfl
      · simp [derivLaurentP, laurentMonoP, h]
    · rintro ⟨g, hg⟩
      have e := congrFun hg (-(p : Int))
      have hn : 0 < p := by omega
      have hv := congrArg Fin.val e
      simp [toPunctured, laurentMonoP, hn] at hv
