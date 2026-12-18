import OMAStatements.S_mo_495169
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

open OMA.S_mo_495169

/-! ### Part 1: Mod-`p` Reduction on `ℤ_{(p)}` and `BP_*` -/

private lemma p_natCast_ne_zero_bp (p : ℕ) (hp : Nat.Prime p) : (p : BPStar p hp) ≠ 0 := by
  intro h
  have h1 : MvPolynomial.constantCoeff (p : BPStar p hp) = 0 := by
    rw [h, map_zero]
  rw [map_natCast] at h1
  have h2 : ((p : ZLoc p hp) : ℚ) = 0 := by
    rw [h1]
    rfl
  exact hp.ne_zero (by exact_mod_cast h2)

private lemma zloc_den_ne_zero (p : ℕ) (hp : Nat.Prime p) (q : ZLoc p hp) :
    (q.1.den : ZMod p) ≠ 0 := by
  intro h
  exact q.2 ((ZMod.natCast_eq_zero_iff q.1.den p).mp h)

private lemma rat_mul_cross (a b : ℚ) :
    (a * b).num * ((a.den : ℤ) * (b.den : ℤ)) = (a.num * b.num) * ((a * b).den : ℤ) := by
  have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  have hab : ((a * b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a * b).den_nz
  have hq : ((a * b).num : ℚ) / ((a * b).den : ℚ) =
      ((a.num : ℚ) / (a.den : ℚ)) * ((b.num : ℚ) / (b.den : ℚ)) := by
    rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
  have hq2 : ((a * b).num : ℚ) * ((a.den : ℚ) * (b.den : ℚ)) =
      ((a.num : ℚ) * (b.num : ℚ)) * ((a * b).den : ℚ) := by
    have hmul : (a.den : ℚ) * (b.den : ℚ) ≠ 0 := mul_ne_zero ha hb
    rw [div_mul_div_comm] at hq
    exact (div_eq_div_iff hab hmul).mp hq
  exact_mod_cast hq2

private lemma rat_add_cross (a b : ℚ) :
    (a + b).num * ((a.den : ℤ) * (b.den : ℤ)) =
      (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) * ((a + b).den : ℤ) := by
  have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  have hab : ((a + b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a + b).den_nz
  have hq : ((a + b).num : ℚ) / ((a + b).den : ℚ) =
      ((a.num : ℚ) / (a.den : ℚ)) + ((b.num : ℚ) / (b.den : ℚ)) := by
    rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
  have hq2 : ((a + b).num : ℚ) * ((a.den : ℚ) * (b.den : ℚ)) =
      ((a.num : ℚ) * (b.den : ℚ) + (b.num : ℚ) * (a.den : ℚ)) * ((a + b).den : ℚ) := by
    have hmul : (a.den : ℚ) * (b.den : ℚ) ≠ 0 := mul_ne_zero ha hb
    rw [div_add_div _ _ ha hb] at hq
    have hq' : ((a + b).num : ℚ) / ((a + b).den : ℚ) =
        ((a.num : ℚ) * (b.den : ℚ) + (b.num : ℚ) * (a.den : ℚ)) / ((a.den : ℚ) * (b.den : ℚ)) := by
      rw [hq, mul_comm (a.den : ℚ) (b.num : ℚ)]
    exact (div_eq_div_iff hab hmul).mp hq'
  exact_mod_cast hq2

private noncomputable def zlocToZMod (p : ℕ) (hp : Nat.Prime p) : ZLoc p hp →+* ZMod p := by
  letI : Fact p.Prime := ⟨hp⟩
  refine
    { toFun := fun q => (q.1.num : ZMod p) / (q.1.den : ZMod p)
      map_one' := by simp
      map_zero' := by simp
      map_mul' := fun a b => ?_
      map_add' := fun a b => ?_ }
  · have ha : (a.1.den : ZMod p) ≠ 0 := zloc_den_ne_zero p hp a
    have hb : (b.1.den : ZMod p) ≠ 0 := zloc_den_ne_zero p hp b
    have hab : ((a.1 * b.1).den : ZMod p) ≠ 0 := zloc_den_ne_zero p hp (a * b)
    have hc : (((a.1 * b.1).num * ((a.1.den : ℤ) * (b.1.den : ℤ)) : ℤ) : ZMod p) =
        (((a.1.num * b.1.num) * ((a.1 * b.1).den : ℤ) : ℤ) : ZMod p) :=
      congrArg (Int.cast : ℤ → ZMod p) (rat_mul_cross a.1 b.1)
    push_cast at hc
    change ((a.1 * b.1).num : ZMod p) / ((a.1 * b.1).den : ZMod p) =
      ((a.1.num : ZMod p) / (a.1.den : ZMod p)) * ((b.1.num : ZMod p) / (b.1.den : ZMod p))
    rw [div_mul_div_comm, div_eq_div_iff hab (mul_ne_zero ha hb)]
    exact hc
  · have ha : (a.1.den : ZMod p) ≠ 0 := zloc_den_ne_zero p hp a
    have hb : (b.1.den : ZMod p) ≠ 0 := zloc_den_ne_zero p hp b
    have hab : ((a.1 + b.1).den : ZMod p) ≠ 0 := zloc_den_ne_zero p hp (a + b)
    have hc : (((a.1 + b.1).num * ((a.1.den : ℤ) * (b.1.den : ℤ)) : ℤ) : ZMod p) =
        (((a.1.num * (b.1.den : ℤ) + b.1.num * (a.1.den : ℤ)) *
          ((a.1 + b.1).den : ℤ) : ℤ) : ZMod p) :=
      congrArg (Int.cast : ℤ → ZMod p) (rat_add_cross a.1 b.1)
    push_cast at hc
    change ((a.1 + b.1).num : ZMod p) / ((a.1 + b.1).den : ZMod p) =
      (a.1.num : ZMod p) / (a.1.den : ZMod p) + (b.1.num : ZMod p) / (b.1.den : ZMod p)
    rw [div_add_div _ _ ha hb, div_eq_div_iff hab (mul_ne_zero ha hb)]
    rw [mul_comm (a.1.den : ZMod p) (b.1.num : ZMod p)]
    exact hc

private lemma zlocToZMod_eq_zero_imp (p : ℕ) (hp : Nat.Prime p) (q : ZLoc p hp)
    (hq : zlocToZMod p hp q = 0) : ∃ r : ZLoc p hp, q = (p : ZLoc p hp) * r := by
  have : Fact p.Prime := ⟨hp⟩
  have hden : (q.1.den : ZMod p) ≠ 0 := zloc_den_ne_zero p hp q
  have hnum0 : (q.1.num : ZMod p) = 0 := by
    have hmul : zlocToZMod p hp q * (q.1.den : ZMod p) = (q.1.num : ZMod p) := by
      change ((q.1.num : ZMod p) / (q.1.den : ZMod p)) * (q.1.den : ZMod p) = _
      exact div_mul_cancel₀ _ hden
    rw [hq, zero_mul] at hmul
    exact hmul.symm
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q.1.num p).mp hnum0 with ⟨k, hk⟩
  let rRat : ℚ := (k : ℚ) / (q.1.den : ℚ)
  have hrMem : rRat ∈ ZLoc p hp := by
    change ¬ p ∣ rRat.den
    have hdvd : rRat.den ∣ q.1.den := by
      have hdiv : rRat = Rat.divInt k (q.1.den : ℤ) := by
        simp [rRat, Rat.divInt_eq_div]
      rw [hdiv]
      exact_mod_cast Rat.den_dvd k (q.1.den : ℤ)
    intro hpd
    exact q.2 (dvd_trans hpd hdvd)
  refine ⟨⟨rRat, hrMem⟩, Subtype.ext ?_⟩
  change q.1 = (p : ℚ) * rRat
  calc
    q.1 = (q.1.num : ℚ) / (q.1.den : ℚ) := (Rat.num_div_den q.1).symm
    _ = ((p : ℚ) * (k : ℚ)) / (q.1.den : ℚ) := by
        have hkQ : (q.1.num : ℚ) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hk
        rw [hkQ]
    _ = (p : ℚ) * ((k : ℚ) / (q.1.den : ℚ)) := by rw [mul_div_assoc]

private noncomputable def redHom (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    BPStar p hp →+* MvPolynomial ℕ (ZMod p) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (zlocToZMod p hp))
    (fun j => if j < k then 0 else MvPolynomial.X (j - k))

private lemma vGen_mem_landweberIdeal (p : ℕ) (hp : Nat.Prime p) {i n : ℕ} (hi : i < n) :
    vGen p hp i ∈ landweberIdeal p hp n :=
  Ideal.subset_span ⟨i, hi, rfl⟩

private lemma landweberIdeal_mono (p : ℕ) (hp : Nat.Prime p) {m n : ℕ} (h : m ≤ n) :
    landweberIdeal p hp m ≤ landweberIdeal p hp n := by
  apply Ideal.span_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, lt_of_lt_of_le hi h, rfl⟩

private lemma redHom_monomial_of_exists (p : ℕ) (hp : Nat.Prime p) (k : ℕ)
    (d : ℕ →₀ ℕ) (c : ZLoc p hp) (h : ∃ j < k, d j ≠ 0) :
    redHom p hp k (MvPolynomial.monomial d c) = 0 := by
  rcases h with ⟨j, hjk, hdj⟩
  rw [redHom, MvPolynomial.eval₂Hom_monomial]
  have hprod : d.prod (fun i e => (if i < k then (0 : MvPolynomial ℕ (ZMod p))
      else MvPolynomial.X (i - k)) ^ e) = 0 := by
    rw [Finsupp.prod]
    apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdj)
    rw [if_pos hjk, zero_pow hdj]
  rw [hprod, mul_zero]

private lemma redHom_monomial_of_forall (p : ℕ) (hp : Nat.Prime p) (k : ℕ)
    (d : ℕ →₀ ℕ) (c : ZLoc p hp) (h : ∀ j < k, d j = 0) :
    redHom p hp k (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (d.comapDomain (· + k) (add_left_injective k).injOn)
        (zlocToZMod p hp c) := by
  rw [redHom, MvPolynomial.eval₂Hom_monomial]
  have hprod : d.prod (fun i e => (if i < k then (0 : MvPolynomial ℕ (ZMod p))
      else MvPolynomial.X (i - k)) ^ e) =
      MvPolynomial.monomial (d.comapDomain (· + k) (add_left_injective k).injOn) (1 : ZMod p) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    rw [Finsupp.prod, Finsupp.prod]
    symm
    refine Finset.prod_bij (fun i _ => i + k) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finsupp.mem_support_iff] at hi ⊢
      simpa [Finsupp.comapDomain_apply] using hi
    · intro i₁ _ i₂ _ heq
      exact add_right_cancel heq
    · intro j hj
      rw [Finsupp.mem_support_iff] at hj
      have hjk : k ≤ j := by
        by_contra hlt
        exact hj (h j (Nat.lt_of_not_le hlt))
      refine ⟨j - k, ?_, Nat.sub_add_cancel hjk⟩
      rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply, Nat.sub_add_cancel hjk]
      exact hj
    · intro i _
      have hnot : ¬ (i + k < k) := by omega
      rw [if_neg hnot, Nat.add_sub_cancel, Finsupp.comapDomain_apply]
  rw [hprod, RingHom.comp_apply, MvPolynomial.C_mul_monomial, mul_one]

private lemma redHom_natCast_p (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    redHom p hp k (p : BPStar p hp) = 0 := by
  rw [map_natCast, ← map_natCast MvPolynomial.C, ZMod.natCast_self, map_zero]

private lemma ker_redHom_eq_landweberIdeal (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    RingHom.ker (redHom p hp k) = landweberIdeal p hp (k + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    rw [f.as_sum]
    apply Submodule.sum_mem
    intro d hd
    by_cases hex : ∃ j < k, d j ≠ 0
    · rcases hex with ⟨j, hjk, hdj⟩
      have hdecomp : d = Finsupp.single j 1 + (d - Finsupp.single j 1) := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
          omega
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
            if_neg (Ne.symm hij), zero_add, Nat.sub_zero]
      have hmon : MvPolynomial.monomial d (f.coeff d) =
          MvPolynomial.X j * MvPolynomial.monomial (d - Finsupp.single j 1) (f.coeff d) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← hdecomp]
      rw [hmon, mul_comm]
      exact Ideal.mul_mem_left _ _ (vGen_mem_landweberIdeal p hp (by omega : j + 1 < k + 1))
    · push Not at hex
      let d' : ℕ →₀ ℕ := d.comapDomain (· + k) (add_left_injective k).injOn
      have hcoeff0 : (redHom p hp k f).coeff d' = 0 := by rw [hf, MvPolynomial.coeff_zero]
      rw [f.as_sum, map_sum, MvPolynomial.coeff_sum] at hcoeff0
      have hsum : ∑ e ∈ f.support, (redHom p hp k (MvPolynomial.monomial e (f.coeff e))).coeff d' =
          zlocToZMod p hp (f.coeff d) := by
        rw [Finset.sum_eq_single d]
        · rw [redHom_monomial_of_forall p hp k d (f.coeff d) hex, MvPolynomial.coeff_monomial,
            if_pos rfl]
        · intro e _ hed
          by_cases he : ∃ j < k, e j ≠ 0
          · rw [redHom_monomial_of_exists p hp k e (f.coeff e) he, MvPolynomial.coeff_zero]
          · push Not at he
            rw [redHom_monomial_of_forall p hp k e (f.coeff e) he, MvPolynomial.coeff_monomial]
            have hne : e.comapDomain (· + k) (add_left_injective k).injOn ≠ d' := by
              intro heq
              apply hed
              ext i
              by_cases hik : i < k
              · rw [he i hik, hex i hik]
              · have hki : k ≤ i := Nat.le_of_not_lt hik
                have hpt := congrFun (congrArg DFunLike.coe heq) (i - k)
                simp only [d', Finsupp.comapDomain_apply, Nat.sub_add_cancel hki] at hpt
                exact hpt
            rw [if_neg hne]
        · intro hnd
          exact absurd hd hnd
      rw [hsum] at hcoeff0
      rcases zlocToZMod_eq_zero_imp p hp (f.coeff d) hcoeff0 with ⟨r, hr⟩
      have hmon : MvPolynomial.monomial d (f.coeff d) =
          (p : BPStar p hp) * MvPolynomial.monomial d r := by
        rw [hr, ← MvPolynomial.C_mul_monomial, map_natCast]
      rw [hmon, mul_comm]
      exact Ideal.mul_mem_left _ _ (vGen_mem_landweberIdeal p hp (Nat.zero_lt_succ k))
  · rw [landweberIdeal, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    cases i with
    | zero =>
      exact redHom_natCast_p p hp k
    | succ j =>
      have hjk : j < k := Nat.lt_of_succ_lt_succ hi
      change redHom p hp k (MvPolynomial.X j) = 0
      rw [redHom, MvPolynomial.eval₂Hom_X', if_pos hjk]

/-! ### Part 2: Prime Chain and Right-Unit Invariance -/

private lemma landweberIdeal_zero (p : ℕ) (hp : Nat.Prime p) :
    landweberIdeal p hp 0 = ⊥ := by
  simp [landweberIdeal]

private lemma landweberIdeal_isPrime (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    (landweberIdeal p hp k).IsPrime := by
  have : Fact p.Prime := ⟨hp⟩
  cases k with
  | zero =>
    rw [landweberIdeal_zero]
    rw [Ideal.isPrime_iff]
    refine ⟨by simp, fun {a b} hab => ?_⟩
    simpa [Ideal.mem_bot] using mul_eq_zero.mp (Ideal.mem_bot.mp hab)
  | succ k =>
    rw [← ker_redHom_eq_landweberIdeal p hp k]
    exact RingHom.ker_isPrime (redHom p hp k)

private lemma vGen_not_mem_landweberIdeal (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    vGen p hp k ∉ landweberIdeal p hp k := by
  have : Fact p.Prime := ⟨hp⟩
  cases k with
  | zero =>
    rw [landweberIdeal_zero, Ideal.mem_bot]
    exact p_natCast_ne_zero_bp p hp
  | succ k =>
    rw [← ker_redHom_eq_landweberIdeal p hp k, RingHom.mem_ker]
    change redHom p hp k (MvPolynomial.X k) ≠ 0
    rw [redHom, MvPolynomial.eval₂Hom_X', if_neg (lt_irrefl k), Nat.sub_self]
    exact MvPolynomial.X_ne_zero 0

private lemma landweberIdeal_lt_succ (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    landweberIdeal p hp k < landweberIdeal p hp (k + 1) :=
  lt_of_le_of_ne (landweberIdeal_mono p hp (Nat.le_succ k)) fun h =>
    vGen_not_mem_landweberIdeal p hp k (h ▸ vGen_mem_landweberIdeal p hp (Nat.lt_succ_self k))

private lemma landweberIdeal_invariant (p : ℕ) (hp : Nat.Prime p) (k : ℕ)
    (ηR : BPStar p hp →+* BPBP p hp) (hη : IsLandweberRightUnit p hp ηR) :
    IsInvariantIdeal p hp ηR (landweberIdeal p hp k) := by
  intro x hx
  have hle : landweberIdeal p hp k ≤
      Ideal.comap ηR (Ideal.map (etaL p hp) (landweberIdeal p hp k)) := by
    rw [landweberIdeal, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have hdiff : ηR (vGen p hp i) - etaL p hp (vGen p hp i) ∈
        Ideal.map (etaL p hp) (landweberIdeal p hp k) :=
      Ideal.map_mono (landweberIdeal_mono p hp (le_of_lt hi)) (hη i)
    have hbase : etaL p hp (vGen p hp i) ∈ Ideal.map (etaL p hp) (landweberIdeal p hp k) :=
      Ideal.mem_map_of_mem (etaL p hp) (vGen_mem_landweberIdeal p hp hi)
    have hsum := Ideal.add_mem _ hdiff hbase
    rw [sub_add_cancel] at hsum
    exact hsum
  exact hle hx

private lemma exists_nontrivial_rightUnit (p : ℕ) (hp : Nat.Prime p) :
    ∃ ηR : BPStar p hp →+* BPBP p hp,
      IsLandweberRightUnit p hp ηR ∧
      ηR (vGen p hp 1) = etaL p hp (vGen p hp 1) + etaL p hp (vGen p hp 0) * MvPolynomial.X 0 := by
  let ηR : BPStar p hp →+* BPBP p hp :=
    MvPolynomial.eval₂Hom ((etaL p hp).comp MvPolynomial.C)
      (fun j => etaL p hp (MvPolynomial.X j) + etaL p hp (vGen p hp 0) * MvPolynomial.X j)
  refine ⟨ηR, ?_, ?_⟩
  · intro k
    cases k with
    | zero =>
      have h0 : ηR (vGen p hp 0) = etaL p hp (vGen p hp 0) := by
        change ηR (p : BPStar p hp) = etaL p hp (p : BPStar p hp)
        rw [map_natCast, map_natCast]
      rw [h0, sub_self]
      exact Ideal.zero_mem _
    | succ j =>
      have hj : ηR (vGen p hp (j + 1)) - etaL p hp (vGen p hp (j + 1)) =
          etaL p hp (vGen p hp 0) * MvPolynomial.X j := by
        change MvPolynomial.eval₂Hom ((etaL p hp).comp MvPolynomial.C)
            (fun i => etaL p hp (MvPolynomial.X i) + etaL p hp (vGen p hp 0) * MvPolynomial.X i)
            (MvPolynomial.X j) - etaL p hp (MvPolynomial.X j) = _
        rw [MvPolynomial.eval₂Hom_X']
        abel
      rw [hj]
      exact Ideal.mul_mem_right _ _
        (Ideal.mem_map_of_mem (etaL p hp) (vGen_mem_landweberIdeal p hp (Nat.zero_lt_succ j)))
  · change MvPolynomial.eval₂Hom ((etaL p hp).comp MvPolynomial.C)
      (fun i => etaL p hp (MvPolynomial.X i) + etaL p hp (vGen p hp 0) * MvPolynomial.X i)
      (MvPolynomial.X 0) = _
    rw [MvPolynomial.eval₂Hom_X']
    rfl

/-! ### Part 3: Canonical Strictly Increasing Landweber Filtration of `I_{n+1}` -/

private lemma landweberIdeal_succ_eq_sup (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    landweberIdeal p hp (k + 1) = landweberIdeal p hp k ⊔ Ideal.span {vGen p hp k} := by
  have hset : vGen p hp '' Set.Iio (k + 1) = (vGen p hp '' Set.Iio k) ∪ {vGen p hp k} := by
    ext x
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
  rw [landweberIdeal, hset, Ideal.span_union]
  rfl

private noncomputable def idealQuotStepEquiv {R : Type*} [CommRing R]
    {I J M : Ideal R} (hI : I.IsPrime) {v : R} (hv : v ∉ I)
    (hJ : J = I ⊔ Ideal.span {v}) (hJM : J ≤ M) :
    SubmoduleQuot (Submodule.comap M.subtype I) (Submodule.comap M.subtype J) ≃ₗ[R] (R ⧸ I) := by
  let Fi : Submodule R ↥M := Submodule.comap M.subtype I
  let Fi1 : Submodule R ↥M := Submodule.comap M.subtype J
  let Q : Submodule R ↥Fi1 := Fi.comap Fi1.subtype
  have hvJ : v ∈ J := by
    rw [hJ]
    exact Submodule.mem_sup_right (Ideal.subset_span rfl)
  let mkElt : R →ₗ[R] ↥Fi1 :=
    { toFun := fun r => ⟨⟨r * v, hJM (Ideal.mul_mem_left J r hvJ)⟩, Ideal.mul_mem_left J r hvJ⟩
      map_add' := fun r s => by
        apply Subtype.ext
        apply Subtype.ext
        exact add_mul r s v
      map_smul' := fun r s => by
        apply Subtype.ext
        apply Subtype.ext
        exact mul_assoc r s v }
  let φ : R →ₗ[R] (↥Fi1 ⧸ Q) := Q.mkQ.comp mkElt
  have hker : LinearMap.ker φ = I := by
    ext r
    rw [LinearMap.mem_ker]
    change Q.mkQ (mkElt r) = 0 ↔ r ∈ I
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change r * v ∈ I ↔ r ∈ I
    constructor
    · intro hmul
      rcases hI.mem_or_mem hmul with hr | hv'
      · exact hr
      · exact absurd hv' hv
    · intro hr
      exact Ideal.mul_mem_right v I hr
  have hsurj : Function.Surjective φ := by
    intro q
    refine Quotient.inductionOn' q fun ⟨⟨x, hx_M⟩, hx_J⟩ => ?_
    have hx_sup : x ∈ I ⊔ Ideal.span {v} := hJ ▸ hx_J
    rcases Submodule.mem_sup.mp hx_sup with ⟨y, hy, z, hz, hyz⟩
    rcases Ideal.mem_span_singleton.mp hz with ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    change Submodule.Quotient.mk (mkElt r) = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    change r * v - x ∈ I
    have hsub : r * v - x = -y := by
      rw [← hyz, mul_comm v r]
      ring
    rw [hsub]
    exact I.neg_mem hy
  let ψ : (R ⧸ I) →ₗ[R] (↥Fi1 ⧸ Q) := Submodule.liftQ I φ (le_of_eq hker.symm)
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    refine Quotient.inductionOn' q (fun r hr => ?_) hq
    have hφr : φ r = 0 := hr
    have hrI : r ∈ I := hker ▸ (LinearMap.mem_ker.mpr hφr)
    exact (Submodule.Quotient.mk_eq_zero I).mpr hrI
  have hψ_surj : Function.Surjective ψ := by
    intro y
    rcases hsurj y with ⟨r, hr⟩
    exact ⟨Submodule.Quotient.mk r, hr⟩
  exact (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

private noncomputable def canonicalFiltration (p : ℕ) (hp : Nat.Prime p) (n : ℕ) :
    LandweberFiltration p hp (landweberIdeal p hp (n + 1)) (n + 1) where
  F i := Submodule.comap (landweberIdeal p hp (n + 1)).subtype (landweberIdeal p hp i.val)
  bot_eq := by
    ext ⟨x, hx⟩
    change x ∈ landweberIdeal p hp 0 ↔ (⟨x, hx⟩ : landweberIdeal p hp (n + 1)) = 0
    rw [landweberIdeal_zero, Ideal.mem_bot, Subtype.ext_iff]
    rfl
  top_eq := by
    ext ⟨x, hx⟩
    change x ∈ landweberIdeal p hp (n + 1) ↔ True
    exact iff_true_intro hx
  mono := fun i j hij ⟨x, hx⟩ hxmem =>
    landweberIdeal_mono p hp hij hxmem
  height i := i.val
  quotEquiv i :=
    idealQuotStepEquiv
      (landweberIdeal_isPrime p hp i.val)
      (vGen_not_mem_landweberIdeal p hp i.val)
      (landweberIdeal_succ_eq_sup p hp i.val)
      (landweberIdeal_mono p hp (Nat.succ_le_of_lt i.isLt))

/-! ### Part 4: General Obstruction Theorem for Reverse-Ordered Filtrations -/

private noncomputable def splitFreeStep {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {N₁ N₂ : Submodule R M} (hN : N₁ ≤ N₂) (e : SubmoduleQuot N₁ N₂ ≃ₗ[R] R) :
    ↥N₂ ≃ₗ[R] (↥N₁ × R) := by
  let u : ↥N₂ := Quotient.out (e.symm 1)
  have hu : e (Submodule.Quotient.mk u) = 1 := by
    have hmk : (Submodule.Quotient.mk u : SubmoduleQuot N₁ N₂) = e.symm 1 := Quotient.out_eq _
    rw [hmk, LinearEquiv.apply_symm_apply]
  have hmem : ∀ x : ↥N₂, x.1 - (e (Submodule.Quotient.mk x)) • u.1 ∈ N₁ := by
    intro x
    have hq : e (Submodule.Quotient.mk (x - (e (Submodule.Quotient.mk x)) • u)) = 0 := by
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, map_sub, map_smul, hu,
        smul_eq_mul, mul_one, sub_self]
    have hq0 : (Submodule.Quotient.mk (x - (e (Submodule.Quotient.mk x)) • u) :
        SubmoduleQuot N₁ N₂) = 0 := e.injective (by rw [hq, map_zero])
    exact (Submodule.Quotient.mk_eq_zero (N₁.comap N₂.subtype)).mp hq0
  refine
    { toFun := fun x => (⟨x.1 - (e (Submodule.Quotient.mk x)) • u.1, hmem x⟩,
        e (Submodule.Quotient.mk x))
      invFun := fun y => ⟨y.1.1 + y.2 • u.1, N₂.add_mem (hN y.1.2) (N₂.smul_mem y.2 u.2)⟩
      map_add' := fun x y => by
        apply Prod.ext
        · apply Subtype.ext
          change (x.1 + y.1) - (e (Submodule.Quotient.mk (x + y))) • u.1 =
            (x.1 - (e (Submodule.Quotient.mk x)) • u.1) +
              (y.1 - (e (Submodule.Quotient.mk y)) • u.1)
          rw [Submodule.Quotient.mk_add, map_add, add_smul]
          abel
        · change e (Submodule.Quotient.mk (x + y)) =
            e (Submodule.Quotient.mk x) + e (Submodule.Quotient.mk y)
          rw [Submodule.Quotient.mk_add, map_add]
      map_smul' := fun r x => by
        apply Prod.ext
        · apply Subtype.ext
          change r • x.1 - (e (Submodule.Quotient.mk (r • x))) • u.1 =
            r • (x.1 - (e (Submodule.Quotient.mk x)) • u.1)
          rw [Submodule.Quotient.mk_smul, map_smul, smul_eq_mul, mul_smul, smul_sub]
        · change e (Submodule.Quotient.mk (r • x)) = r • e (Submodule.Quotient.mk x)
          rw [Submodule.Quotient.mk_smul, map_smul]
      left_inv := fun x => by
        apply Subtype.ext
        change (x.1 - (e (Submodule.Quotient.mk x)) • u.1) +
          (e (Submodule.Quotient.mk x)) • u.1 = x.1
        exact sub_add_cancel _ _
      right_inv := fun y => by
        have hmk_y1 : (Submodule.Quotient.mk
            (⟨y.1.1, hN y.1.2⟩ : ↥N₂) : SubmoduleQuot N₁ N₂) = 0 :=
          (Submodule.Quotient.mk_eq_zero (N₁.comap N₂.subtype)).mpr y.1.2
        have hcoord : e (Submodule.Quotient.mk
            (⟨y.1.1 + y.2 • u.1, N₂.add_mem (hN y.1.2) (N₂.smul_mem y.2 u.2)⟩ : ↥N₂)) = y.2 := by
          have hsum : (⟨y.1.1 + y.2 • u.1, N₂.add_mem (hN y.1.2) (N₂.smul_mem y.2 u.2)⟩ : ↥N₂) =
              ⟨y.1.1, hN y.1.2⟩ + y.2 • u := Subtype.ext rfl
          rw [hsum, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, hmk_y1, zero_add,
            map_smul, hu, smul_eq_mul, mul_one]
        apply Prod.ext
        · apply Subtype.ext
          change (y.1.1 + y.2 • u.1) - _ • u.1 = y.1.1
          rw [hcoord, add_sub_cancel_right]
        · exact hcoord }

private noncomputable def quotBotEquivBP (p : ℕ) (hp : Nat.Prime p) :
    (BPStar p hp ⧸ landweberIdeal p hp 0) ≃ₗ[BPStar p hp] BPStar p hp :=
  Submodule.quotEquivOfEqBot (landweberIdeal p hp 0) (landweberIdeal_zero p hp)

private noncomputable def prodFinEquiv {R : Type*} [Semiring R] (k : ℕ) :
    ((Fin k → R) × R) ≃ₗ[R] (Fin (k + 1) → R) where
  toFun p i := Fin.lastCases p.2 p.1 i
  invFun f := (fun j => f j.castSucc, f (Fin.last k))
  map_add' p q := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  map_smul' r p := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  left_inv p := by
    apply Prod.ext
    · ext j; simp
    · simp
  right_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp

private lemma mem_bot_of_quot_mk_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {N₁ N₂ : Submodule R M} (hN₁ : N₁ = ⊥) {x : ↥N₂}
    (hx : (Submodule.Quotient.mk x : SubmoduleQuot N₁ N₂) = 0) : x.1 = 0 := by
  have hmem : x ∈ N₁.comap N₂.subtype :=
    (Submodule.Quotient.mk_eq_zero (N₁.comap N₂.subtype)).mp hx
  change x.1 ∈ N₁ at hmem
  rw [hN₁, Submodule.mem_bot] at hmem
  exact hmem

private lemma reverseOrdered_heights_zero {p : ℕ} {hp : Nat.Prime p}
    {M : Type*} [AddCommGroup M] [Module (BPStar p hp) M]
    (hfree : IsPTorsionFree p hp M) {m : ℕ}
    (fil : LandweberFiltration p hp M m) (hrev : fil.IsReverseOrdered) :
    ∀ i : Fin m, fil.height i = 0 := by
  intro i
  cases m with
  | zero => exact Fin.elim0 i
  | succ m' =>
    have h0 : fil.height 0 = 0 := by
      by_contra hne
      have hpos : 0 < fil.height 0 := Nat.pos_of_ne_zero hne
      let e0 := fil.quotEquiv 0
      let u : ↥(fil.F (0 : Fin (m' + 1)).succ) :=
        Quotient.out (e0.symm (Ideal.Quotient.mk (landweberIdeal p hp (fil.height 0)) 1))
      have hu : e0 (Submodule.Quotient.mk u) =
          Ideal.Quotient.mk (landweberIdeal p hp (fil.height 0)) 1 := by
        have hmk : (Submodule.Quotient.mk u :
            SubmoduleQuot (fil.F (0 : Fin (m' + 1)).castSucc) (fil.F (0 : Fin (m' + 1)).succ)) =
            e0.symm (Ideal.Quotient.mk (landweberIdeal p hp (fil.height 0)) 1) :=
          Quotient.out_eq _
        rw [hmk, LinearEquiv.apply_symm_apply]
      have hpu_q : e0 (Submodule.Quotient.mk ((p : BPStar p hp) • u)) = 0 := by
        rw [Submodule.Quotient.mk_smul, map_smul, hu]
        change Ideal.Quotient.mk (landweberIdeal p hp (fil.height 0)) ((p : BPStar p hp) * 1) = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact vGen_mem_landweberIdeal p hp hpos
      have hpu_mk : (Submodule.Quotient.mk ((p : BPStar p hp) • u) :
          SubmoduleQuot (fil.F (0 : Fin (m' + 1)).castSucc) (fil.F (0 : Fin (m' + 1)).succ)) = 0 :=
        e0.injective (by rw [hpu_q, map_zero])
      have hpu_zero : (p : BPStar p hp) • u.1 = 0 :=
        mem_bot_of_quot_mk_eq_zero fil.bot_eq hpu_mk
      have hu_zero : u = 0 := Subtype.ext (hfree u.1 hpu_zero)
      have h1_zero : Ideal.Quotient.mk (landweberIdeal p hp (fil.height 0)) (1 : BPStar p hp) = 0 := by
        rw [← hu, hu_zero]
        change e0 0 = 0
        exact map_zero e0
      have h1_mem : (1 : BPStar p hp) ∈ landweberIdeal p hp (fil.height 0) :=
        Ideal.Quotient.eq_zero_iff_mem.mp h1_zero
      exact (landweberIdeal_isPrime p hp (fil.height 0)).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    have hle : fil.height i ≤ fil.height 0 := hrev 0 i (Fin.zero_le i)
    omega

private lemma free_of_all_heights_zero {p : ℕ} {hp : Nat.Prime p}
    {M : Type*} [AddCommGroup M] [Module (BPStar p hp) M] {m : ℕ}
    (fil : LandweberFiltration p hp M m) (h0 : ∀ i : Fin m, fil.height i = 0) :
    Nonempty (M ≃ₗ[BPStar p hp] (Fin m → BPStar p hp)) := by
  have hstep : ∀ k (hk : k ≤ m),
      Nonempty (↥(fil.F ⟨k, Nat.lt_succ_of_le hk⟩) ≃ₗ[BPStar p hp] (Fin k → BPStar p hp)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hbot : fil.F ⟨0, Nat.zero_lt_succ m⟩ = ⊥ := fil.bot_eq
      refine ⟨{
        toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => 0
        map_add' := fun _ _ => by ext i; exact Fin.elim0 i
        map_smul' := fun _ _ => by ext i; exact Fin.elim0 i
        left_inv := fun x => by
          apply Subtype.ext
          have hx : x.1 ∈ (⊥ : Submodule (BPStar p hp) M) := hbot ▸ x.2
          exact ((Submodule.mem_bot _).mp hx).symm
        right_inv := fun f => by ext i; exact Fin.elim0 i }⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨ek⟩
      let i : Fin m := ⟨k, hk⟩
      have hle : fil.F i.castSucc ≤ fil.F i.succ := fil.mono (Fin.castSucc_le_succ i)
      have heq0 : landweberIdeal p hp (fil.height i) = landweberIdeal p hp 0 := by rw [h0 i]
      let eqv : SubmoduleQuot (fil.F i.castSucc) (fil.F i.succ) ≃ₗ[BPStar p hp] BPStar p hp :=
        (fil.quotEquiv i).trans
          ((Submodule.quotEquivOfEq _ _ heq0).trans (quotBotEquivBP p hp))
      let esplit : ↥(fil.F i.succ) ≃ₗ[BPStar p hp] (↥(fil.F i.castSucc) × BPStar p hp) :=
        splitFreeStep hle eqv
      let eprod : (↥(fil.F i.castSucc) × BPStar p hp) ≃ₗ[BPStar p hp]
          ((Fin k → BPStar p hp) × BPStar p hp) :=
        LinearEquiv.prodCongr ek (LinearEquiv.refl (BPStar p hp) (BPStar p hp))
      exact ⟨esplit.trans (eprod.trans (prodFinEquiv k))⟩
  rcases hstep m (le_refl m) with ⟨em⟩
  have htop : fil.F ⟨m, Nat.lt_succ_self m⟩ = ⊤ := fil.top_eq
  let eTop : M ≃ₗ[BPStar p hp] ↥(fil.F ⟨m, Nat.lt_succ_self m⟩) :=
    (Submodule.topEquiv.symm).trans (LinearEquiv.ofEq ⊤ (fil.F ⟨m, Nat.lt_succ_self m⟩) htop.symm)
  exact ⟨eTop.trans em⟩

/-! ### Part 5: Non-Freeness of `I_{n+1}` and Definitive Negative Answer -/

private lemma landweberIdeal_pTorsionFree (p : ℕ) (hp : Nat.Prime p) (n : ℕ) :
    IsPTorsionFree p hp (landweberIdeal p hp (n + 1)) := by
  intro x hx
  apply Subtype.ext
  have hmul : (p : BPStar p hp) * x.1 = 0 := congrArg Subtype.val hx
  exact (mul_eq_zero.mp hmul).resolve_left (p_natCast_ne_zero_bp p hp)

private lemma landweberIdeal_not_free (p : ℕ) (hp : Nat.Prime p) (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    IsEmpty (landweberIdeal p hp (n + 1) ≃ₗ[BPStar p hp] (Fin m → BPStar p hp)) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun e => ?_⟩
  match m with
  | 0 =>
    have hp_mem : (p : BPStar p hp) ∈ landweberIdeal p hp (n + 1) :=
      vGen_mem_landweberIdeal p hp (Nat.zero_lt_succ n)
    have h0 : e ⟨(p : BPStar p hp), hp_mem⟩ = 0 := by ext i; exact Fin.elim0 i
    have hval : (⟨(p : BPStar p hp), hp_mem⟩ : landweberIdeal p hp (n + 1)) = 0 :=
      e.injective (by rw [h0, map_zero])
    exact p_natCast_ne_zero_bp p hp (congrArg Subtype.val hval)
  | 1 =>
    let gSub : landweberIdeal p hp (n + 1) := e.symm (fun _ => 1)
    let g : BPStar p hp := gSub.1
    have hgen : ∀ x : landweberIdeal p hp (n + 1), ∃ c : BPStar p hp, x.1 = c * g := by
      intro x
      refine ⟨e x 0, ?_⟩
      have hx_eq : e x = (e x 0) • (fun _ : Fin 1 => (1 : BPStar p hp)) := by
        ext i
        rw [Fin.eq_zero i]
        simp
      have hx2 : x = (e x 0) • gSub := by
        apply e.injective
        rw [map_smul, LinearEquiv.apply_symm_apply, ← hx_eq]
      exact congrArg Subtype.val hx2
    have hp_mem : (p : BPStar p hp) ∈ landweberIdeal p hp (n + 1) :=
      vGen_mem_landweberIdeal p hp (Nat.zero_lt_succ n)
    have hv1_mem : MvPolynomial.X 0 ∈ landweberIdeal p hp (n + 1) :=
      vGen_mem_landweberIdeal p hp (by omega : 1 < n + 1)
    rcases hgen ⟨(p : BPStar p hp), hp_mem⟩ with ⟨a, ha⟩
    rcases hgen ⟨MvPolynomial.X 0, hv1_mem⟩ with ⟨b, hb⟩
    change (p : BPStar p hp) = a * g at ha
    change MvPolynomial.X 0 = b * g at hb
    let r := redHom p hp 0
    have hrag : r a * r g = 0 := by
      rw [← map_mul, ← ha]
      exact redHom_natCast_p p hp 0
    rcases mul_eq_zero.mp hrag with hra | hrg
    · have ha_ker : a ∈ RingHom.ker r := hra
      rw [ker_redHom_eq_landweberIdeal p hp 0] at ha_ker
      have hI1 : landweberIdeal p hp 1 = Ideal.span {(p : BPStar p hp)} := by
        rw [landweberIdeal]
        congr 1
        ext x
        simp only [Set.mem_image, Set.mem_Iio, Nat.lt_one_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨0, rfl, rfl⟩
      rw [hI1, Ideal.mem_span_singleton] at ha_ker
      rcases ha_ker with ⟨a', rfl⟩
      have hcancel : (p : BPStar p hp) * (a' * g) = (p : BPStar p hp) * 1 := by
        calc
          (p : BPStar p hp) * (a' * g) = ((p : BPStar p hp) * a') * g := (mul_assoc _ _ _).symm
          _ = (p : BPStar p hp) := ha.symm
          _ = (p : BPStar p hp) * 1 := (mul_one _).symm
      have hunit : a' * g = 1 := mul_left_cancel₀ (p_natCast_ne_zero_bp p hp) hcancel
      have h1_mem : (1 : BPStar p hp) ∈ landweberIdeal p hp (n + 1) := by
        rw [← hunit]
        exact Ideal.mul_mem_left _ a' gSub.2
      exact (landweberIdeal_isPrime p hp (n + 1)).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    · have hX0 : r (MvPolynomial.X 0) = MvPolynomial.X 0 := by
        change MvPolynomial.eval₂Hom (MvPolynomial.C.comp (zlocToZMod p hp))
          (fun j => if j < 0 then 0 else MvPolynomial.X (j - 0)) (MvPolynomial.X 0) = _
        rw [MvPolynomial.eval₂Hom_X']
        simp
      have h0 : (MvPolynomial.X 0 : MvPolynomial ℕ (ZMod p)) = 0 := by
        rw [← hX0, hb, map_mul, hrg, mul_zero]
      exact MvPolynomial.X_ne_zero 0 h0
  | k + 2 =>
    let f0 : Fin (k + 2) → BPStar p hp := fun i => if i.val = 0 then 1 else 0
    let f1 : Fin (k + 2) → BPStar p hp := fun i => if i.val = 1 then 1 else 0
    let a : landweberIdeal p hp (n + 1) := e.symm f0
    let b : landweberIdeal p hp (n + 1) := e.symm f1
    have hdep : b.1 • a + (-a.1) • b = 0 := by
      apply Subtype.ext
      change b.1 * a.1 + (-a.1) * b.1 = 0
      ring
    have hedep : e (b.1 • a + (-a.1) • b) = 0 := by rw [hdep, map_zero]
    have hedep' : b.1 • f0 + (-a.1) • f1 = 0 := by
      calc
        b.1 • f0 + (-a.1) • f1 = b.1 • e a + (-a.1) • e b := by
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        _ = e (b.1 • a + (-a.1) • b) := by
          rw [e.map_add, e.map_smul, e.map_smul]
        _ = 0 := hedep
    have hcoord0 : b.1 = 0 := by
      have h0 := congrFun hedep' ⟨0, by omega⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f0, f1,
        ↓reduceIte, mul_one, show ¬ ((0 : ℕ) = 1) by omega, mul_zero, add_zero] at h0
      exact h0
    have hb0 : b = 0 := Subtype.ext hcoord0
    have hf1 : f1 = 0 := by
      rw [← LinearEquiv.apply_symm_apply e f1]
      change e b = 0
      rw [hb0, map_zero]
    have h10 := congrFun hf1 ⟨1, by omega⟩
    simp only [f1, ↓reduceIte, Pi.zero_apply] at h10
    exact one_ne_zero h10

/-! ### Part 6: Length-2 Reverse-Ordered Splitting Criterion -/

private lemma length2_reverse_splitting {p : ℕ} {hp : Nat.Prime p}
    {M : Type*} [AddCommGroup M] [Module (BPStar p hp) M]
    (fil : LandweberFiltration p hp M 2)
    (h0 : fil.height 0 = 1) (h1 : fil.height 1 = 0) :
    Nonempty (M ≃ₗ[BPStar p hp] ((BPStar p hp ⧸ landweberIdeal p hp 1) × BPStar p hp)) ∧
    ¬ IsPTorsionFree p hp M := by
  have hle12 : fil.F (1 : Fin 2).castSucc ≤ fil.F (1 : Fin 2).succ :=
    fil.mono (Fin.castSucc_le_succ 1)
  have heq1 : landweberIdeal p hp (fil.height 1) = landweberIdeal p hp 0 := by rw [h1]
  let eqv1 : SubmoduleQuot (fil.F (1 : Fin 2).castSucc) (fil.F (1 : Fin 2).succ) ≃ₗ[BPStar p hp]
      BPStar p hp :=
    (fil.quotEquiv 1).trans ((Submodule.quotEquivOfEq _ _ heq1).trans (quotBotEquivBP p hp))
  let esplit : ↥(fil.F (1 : Fin 2).succ) ≃ₗ[BPStar p hp]
      (↥(fil.F (1 : Fin 2).castSucc) × BPStar p hp) :=
    splitFreeStep hle12 eqv1
  have hF0 : (fil.F (0 : Fin 2).castSucc).comap (fil.F (0 : Fin 2).succ).subtype = ⊥ := by
    ext x
    change x.1 ∈ fil.F 0 ↔ x = 0
    rw [fil.bot_eq, Submodule.mem_bot, Subtype.ext_iff]
    rfl
  have heq0 : landweberIdeal p hp (fil.height 0) = landweberIdeal p hp 1 := by rw [h0]
  let eF1 : ↥(fil.F (0 : Fin 2).succ) ≃ₗ[BPStar p hp] (BPStar p hp ⧸ landweberIdeal p hp 1) :=
    (Submodule.quotEquivOfEqBot _ hF0).symm.trans
      ((fil.quotEquiv 0).trans (Submodule.quotEquivOfEq _ _ heq0))
  have htop : fil.F (1 : Fin 2).succ = ⊤ := fil.top_eq
  let eM : M ≃ₗ[BPStar p hp] ((BPStar p hp ⧸ landweberIdeal p hp 1) × BPStar p hp) :=
    (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ (fil.F (1 : Fin 2).succ) htop.symm)).trans
      (esplit.trans (LinearEquiv.prodCongr eF1 (LinearEquiv.refl (BPStar p hp) (BPStar p hp))))
  refine ⟨⟨eM⟩, ?_⟩
  intro hfree
  let x : M := eM.symm (Ideal.Quotient.mk (landweberIdeal p hp 1) 1, 0)
  have hpx : (p : BPStar p hp) • x = 0 := by
    apply eM.injective
    rw [map_smul, map_zero, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · change Ideal.Quotient.mk (landweberIdeal p hp 1) ((p : BPStar p hp) * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact vGen_mem_landweberIdeal p hp (Nat.zero_lt_one)
    · simp
  have hx0 : x = 0 := hfree x hpx
  have hpair : (Ideal.Quotient.mk (landweberIdeal p hp 1) (1 : BPStar p hp), (0 : BPStar p hp)) =
      0 := by
    have h := congrArg eM hx0
    simpa [x] using h
  have h10 : Ideal.Quotient.mk (landweberIdeal p hp 1) (1 : BPStar p hp) = 0 :=
    congrArg Prod.fst hpair
  exact (landweberIdeal_isPrime p hp 1).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp h10) isUnit_one)

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_495169.main := by
  intro p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨landweberIdeal_isPrime p hp k, landweberIdeal_lt_succ p hp k,
      fun ηR hη => landweberIdeal_invariant p hp k ηR hη⟩
  · exact exists_nontrivial_rightUnit p hp
  · intro n _
    refine ⟨canonicalFiltration p hp n, fun i j hij => hij, fun i => ⟨rfl, fun x => ?_⟩⟩
    change x.1 ∈ landweberIdeal p hp i.val ↔ x.1 ∈ landweberIdeal p hp i.val
    exact Iff.rfl
  · intro M _ _ hfree m fil hrev
    have h0 := reverseOrdered_heights_zero hfree fil hrev
    exact ⟨h0, free_of_all_heights_zero fil h0⟩
  · intro n hn
    have htf := landweberIdeal_pTorsionFree p hp n
    have hnf := fun m => landweberIdeal_not_free p hp n hn m
    refine ⟨htf, hnf, ?_⟩
    intro m fil hrev
    have h0 := reverseOrdered_heights_zero htf fil hrev
    rcases free_of_all_heights_zero fil h0 with ⟨e⟩
    exact (hnf m).false e
  · intro M _ _ fil h0 h1
    exact length2_reverse_splitting fil h0 h1
