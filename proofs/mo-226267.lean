import OMAStatements.S_mo_226267
import Mathlib.Init

open OMA.S_mo_226267

/-!
# Proof of `mo-226267`: Elliptic Fibration Arising from a Higher Genus Linear System

Constructive, `Classical.choice`-free proof of all four parts of `OMA.S_mo_226267.main`.
-/

/-! ## Section 1: Elementary `sumFin` & Constructive Finite-Domain Lemmas -/

private theorem sumFin_const {n : Nat} (a : Nat) :
    sumFin (fun _ : Fin n => a) = n * a := by
  induction n with
  | zero => simp only [sumFin, Nat.zero_mul]
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih, Nat.succ_mul]

private theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Nat}
    (h : ∀ i : Fin n, f i ≤ g i) : sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    dsimp only [sumFin]
    exact Nat.add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨k, Nat.lt_succ_self k⟩)

private theorem sumFin_dvd {n m : Nat} {f : Fin n → Nat}
    (h : ∀ i : Fin n, m ∣ f i) : m ∣ sumFin f := by
  induction n with
  | zero => exact Nat.dvd_zero m
  | succ k ih =>
    dsimp only [sumFin]
    exact Nat.dvd_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨k, Nat.lt_succ_self k⟩)

private theorem sumFin_ge_of_elem {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ sumFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    dsimp only [sumFin]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
    · have h1 := ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hlt⟩
      exact Nat.le_trans h1 (Nat.le_add_right _ _)
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
      rw [hi]
      exact Nat.le_add_left _ _

private theorem sumFin_mul_left {n : Nat} (a : Nat) (f : Fin n → Nat) :
    sumFin (fun i : Fin n => a * f i) = a * sumFin f := by
  induction n with
  | zero => simp only [sumFin, Nat.mul_zero]
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih, Nat.mul_add]

private theorem sumFin_sub_one {n : Nat} (f : Fin n → Nat) (h : ∀ i : Fin n, 1 ≤ f i) :
    sumFin (fun i : Fin n => f i - 1) + n = sumFin f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    have hk : 1 ≤ f ⟨k, Nat.lt_succ_self k⟩ := h ⟨k, Nat.lt_succ_self k⟩
    have hih := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    omega

private theorem sumFin_eq_two (f : Fin 2 → Nat) :
    sumFin f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [sumFin, Nat.zero_add]

private theorem sumFin_eq_three (f : Fin 3 → Nat) :
    sumFin f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  simp only [sumFin, Nat.zero_add]

private theorem sumFin_congr {n m : Nat} (hnm : n = m) (f : Fin n → Nat) (g : Fin m → Nat)
    (hfg : ∀ (i : Fin n), f i = g ⟨i.val, hnm ▸ i.isLt⟩) :
    sumFin f = sumFin g := by
  subst hnm
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := hfg ⟨k, Nat.lt_succ_self k⟩
    rw [h1, h2]

private theorem exists_of_not_forall_fin {n : Nat} (P : Fin n → Prop) [DecidablePred P]
    (h : ¬ ∀ i : Fin n, P i) : ∃ i : Fin n, ¬ P i := by
  induction n with
  | zero =>
    exfalso
    exact h (fun i => Fin.elim0 i)
  | succ k ih =>
    if hk : P ⟨k, Nat.lt_succ_self k⟩ then
      have hprev : ¬ ∀ i : Fin k, P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
        intro hall
        apply h
        intro i
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
        · exact hall ⟨i.val, hlt⟩
        · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
          rw [hi]
          exact hk
      let ⟨i, hi⟩ := ih (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hprev
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    else
      exact ⟨⟨k, Nat.lt_succ_self k⟩, hk⟩

/-! ## Section 2: Part 1 — Rational Multisection Bounds & Platonic Classification -/

private theorem mult_dvd_d (c : MultisectionCover) (i : Fin c.s) :
    c.mult i ∣ c.d := by
  rw [← c.hram_sum i]
  exact sumFin_dvd (c.hram_dvd i)

private theorem fiberSize_le_div (c : MultisectionCover) (i : Fin c.s) :
    c.fiberSize i ≤ c.d / c.mult i := by
  have hge : ∀ j : Fin (c.fiberSize i), c.mult i ≤ c.ramIdx i j := by
    intro j
    exact Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one (c.hram_pos i j)) (c.hram_dvd i j)
  have hsum : c.fiberSize i * c.mult i ≤ c.d := by
    calc c.fiberSize i * c.mult i
        = sumFin (fun _ : Fin (c.fiberSize i) => c.mult i) := (sumFin_const (c.mult i)).symm
      _ ≤ sumFin (c.ramIdx i) := sumFin_le_sumFin hge
      _ = c.d := c.hram_sum i
  have hm_pos : 0 < c.mult i := Nat.lt_of_lt_of_le (by omega) (c.hmult i)
  exact (Nat.le_div_iff_mul_le hm_pos).mpr hsum

private theorem orbifold_term_le_ram (c : MultisectionCover) (i : Fin c.s) :
    c.d - c.d / c.mult i ≤ sumFin (fun j : Fin (c.fiberSize i) => c.ramIdx i j - 1) := by
  have h1 := sumFin_sub_one (c.ramIdx i) (c.hram_pos i)
  rw [c.hram_sum i] at h1
  have h2 := fiberSize_le_div c i
  omega

private theorem orbifoldDefect_le (c : MultisectionCover) :
    orbifoldDefect c ≤ 2 * c.d - 2 :=
  Nat.le_trans (sumFin_le_sumFin (orbifold_term_le_ram c)) c.hRH

private theorem two_mul_orbifold_ge (c : MultisectionCover) :
    c.d * c.s ≤ 2 * orbifoldDefect c := by
  have hterm : ∀ i : Fin c.s, c.d ≤ 2 * (c.d - c.d / c.mult i) := by
    intro i
    have hm : 2 ≤ c.mult i := c.hmult i
    have hmul : c.mult i * (c.d / c.mult i) = c.d := Nat.mul_div_cancel' (mult_dvd_d c i)
    have h2 : 2 * (c.d / c.mult i) ≤ c.d := by
      calc 2 * (c.d / c.mult i) ≤ c.mult i * (c.d / c.mult i) := Nat.mul_le_mul_right _ hm
        _ = c.d := hmul
    omega
  calc c.d * c.s
      = c.s * c.d := Nat.mul_comm c.d c.s
    _ = sumFin (fun _ : Fin c.s => c.d) := (sumFin_const c.d).symm
    _ ≤ sumFin (fun i : Fin c.s => 2 * (c.d - c.d / c.mult i)) := sumFin_le_sumFin hterm
    _ = 2 * orbifoldDefect c := sumFin_mul_left 2 _

private theorem d_mul_s_le (c : MultisectionCover) :
    c.d * c.s ≤ 4 * c.d - 4 := by
  have h1 := two_mul_orbifold_ge c
  have h2 := orbifoldDefect_le c
  have hd := c.hd
  omega

private theorem s_le_three (c : MultisectionCover) : c.s ≤ 3 := by
  have h1 := d_mul_s_le c
  have hd := c.hd
  by_cases h4 : 4 ≤ c.s
  · have hmul : 4 * c.d ≤ c.d * c.s := by
      calc 4 * c.d = c.d * 4 := Nat.mul_comm 4 c.d
        _ ≤ c.d * c.s := Nat.mul_le_mul_left c.d h4
    omega
  · omega

private theorem d_eq_one_imp_s_zero (c : MultisectionCover) (hd1 : c.d = 1) : c.s = 0 := by
  have h1 := d_mul_s_le c
  rw [hd1] at h1
  omega

private theorem d_eq_two_bounds (c : MultisectionCover) (hd2 : c.d = 2) :
    c.s ≤ 2 ∧ ∀ i : Fin c.s, c.mult i = 2 := by
  have h1 := d_mul_s_le c
  rw [hd2] at h1
  refine ⟨by omega, ?_⟩
  intro i
  have hm := c.hmult i
  have hdvd : c.mult i ∣ 2 := hd2 ▸ mult_dvd_d c i
  have hle : c.mult i ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem d_eq_three_bounds (c : MultisectionCover) (hd3 : c.d = 3) :
    c.s ≤ 2 ∧ ∀ i : Fin c.s, c.mult i = 3 := by
  have h1 := d_mul_s_le c
  rw [hd3] at h1
  refine ⟨by omega, ?_⟩
  intro i
  have hm := c.hmult i
  have hdvd : c.mult i ∣ 3 := hd3 ▸ mult_dvd_d c i
  rcases hdvd with ⟨k, hk⟩
  have hle : c.mult i ≤ 3 := by
    have hk_pos : 1 ≤ k := by
      cases k with
      | zero => omega
      | succ _ => omega
    have hmul : c.mult i * 1 ≤ c.mult i * k := Nat.mul_le_mul_left _ hk_pos
    omega
  have hne2 : c.mult i ≠ 2 := by
    intro h2
    rw [h2] at hk
    omega
  omega

private theorem platonic_classification (c : MultisectionCover) (hs : c.s = 3)
    (h01 : c.mult ⟨0, by omega⟩ ≤ c.mult ⟨1, by omega⟩)
    (h12 : c.mult ⟨1, by omega⟩ ≤ c.mult ⟨2, by omega⟩) :
    let m0 := c.mult ⟨0, by omega⟩
    let m1 := c.mult ⟨1, by omega⟩
    let m2 := c.mult ⟨2, by omega⟩
    IsPlatonicTriple m0 m1 m2 ∧
    (m0 = 2 ∧ m1 = 2 → 2 * m2 ≤ c.d) ∧
    (m0 = 2 ∧ m1 = 3 ∧ m2 = 3 → 12 ≤ c.d) ∧
    (m0 = 2 ∧ m1 = 3 ∧ m2 = 4 → 24 ≤ c.d) ∧
    (m0 = 2 ∧ m1 = 3 ∧ m2 = 5 → 60 ≤ c.d) := by
  dsimp only
  let i0 : Fin c.s := ⟨0, by omega⟩
  let i1 : Fin c.s := ⟨1, by omega⟩
  let i2 : Fin c.s := ⟨2, by omega⟩
  let m0 := c.mult i0
  let m1 := c.mult i1
  let m2 := c.mult i2
  let q0 := c.d / m0
  let q1 := c.d / m1
  let q2 := c.d / m2
  have hm0 : 2 ≤ m0 := c.hmult i0
  have hm1 : 2 ≤ m1 := c.hmult i1
  have hm2 : 2 ≤ m2 := c.hmult i2
  have hmul0 : m0 * q0 = c.d := Nat.mul_div_cancel' (mult_dvd_d c i0)
  have hmul1 : m1 * q1 = c.d := Nat.mul_div_cancel' (mult_dvd_d c i1)
  have hmul2 : m2 * q2 = c.d := Nat.mul_div_cancel' (mult_dvd_d c i2)
  have horb_eq : orbifoldDefect c = (c.d - q0) + (c.d - q1) + (c.d - q2) := by
    unfold orbifoldDefect
    have hcongr := sumFin_congr hs (fun i : Fin c.s => c.d - c.d / c.mult i)
      (fun j : Fin 3 => c.d - c.d / c.mult ⟨j.val, by omega⟩) (fun _ => rfl)
    rw [hcongr, sumFin_eq_three]
  have horb_le : (c.d - q0) + (c.d - q1) + (c.d - q2) ≤ 2 * c.d - 2 := by
    rw [← horb_eq]
    exact orbifoldDefect_le c
  have hq0_le : q0 ≤ c.d := Nat.div_le_self c.d m0
  have hq1_le : q1 ≤ c.d := Nat.div_le_self c.d m1
  have hq2_le : q2 ≤ c.d := Nat.div_le_self c.d m2
  have hd_pos : 1 ≤ c.d := c.hd
  have hq_sum : c.d + 2 ≤ q0 + q1 + q2 := by omega
  have hm0_eq : m0 = 2 := by
    by_cases h3 : 3 ≤ m0
    · have h30 : 3 * q0 ≤ c.d := by
        calc 3 * q0 ≤ m0 * q0 := Nat.mul_le_mul_right q0 h3
          _ = c.d := hmul0
      have h31 : 3 * q1 ≤ c.d := by
        calc 3 * q1 ≤ m1 * q1 := Nat.mul_le_mul_right q1 (Nat.le_trans h3 h01)
          _ = c.d := hmul1
      have h32 : 3 * q2 ≤ c.d := by
        calc 3 * q2 ≤ m2 * q2 := Nat.mul_le_mul_right q2 (Nat.le_trans h3 (Nat.le_trans h01 h12))
          _ = c.d := hmul2
      omega
    · omega
  have h2q0 : 2 * q0 = c.d := by
    have h : m0 * q0 = c.d := hmul0
    rw [hm0_eq] at h
    exact h
  have hm1_cases : m1 = 2 ∨ m1 = 3 := by
    by_cases h4 : 4 ≤ m1
    · have h41 : 4 * q1 ≤ c.d := by
        calc 4 * q1 ≤ m1 * q1 := Nat.mul_le_mul_right q1 h4
          _ = c.d := hmul1
      have h42 : 4 * q2 ≤ c.d := by
        calc 4 * q2 ≤ m2 * q2 := Nat.mul_le_mul_right q2 (Nat.le_trans h4 h12)
          _ = c.d := hmul2
      omega
    · omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hm1_cases with hm1_2 | hm1_3
    · exact Or.inl ⟨hm0_eq, hm1_2, hm2⟩
    · have h3q1 : 3 * q1 = c.d := by
        have h : m1 * q1 = c.d := hmul1
        rw [hm1_3] at h
        exact h
      have hm2_le5 : m2 ≤ 5 := by
        by_cases h6 : 6 ≤ m2
        · have h62 : 6 * q2 ≤ c.d := by
            calc 6 * q2 ≤ m2 * q2 := Nat.mul_le_mul_right q2 h6
              _ = c.d := hmul2
          omega
        · omega
      have hm2_ge3 : 3 ≤ m2 := by
        have h12' : m1 ≤ m2 := h12
        omega
      by_cases h3 : m2 = 3
      · exact Or.inr (Or.inl ⟨hm0_eq, hm1_3, h3⟩)
      · by_cases h4 : m2 = 4
        · exact Or.inr (Or.inr (Or.inl ⟨hm0_eq, hm1_3, h4⟩))
        · have hm2_5 : m2 = 5 := by omega
          exact Or.inr (Or.inr (Or.inr ⟨hm0_eq, hm1_3, hm2_5⟩))
  · intro ⟨_, hm1_2⟩
    have h2q1 : 2 * q1 = c.d := by
      have hm1_eq : m1 = 2 := hm1_2
      have h : m1 * q1 = c.d := hmul1
      rw [hm1_eq] at h
      exact h
    have hq2_ge2 : 2 ≤ q2 := by omega
    calc 2 * m2 = m2 * 2 := Nat.mul_comm 2 m2
      _ ≤ m2 * q2 := Nat.mul_le_mul_left m2 hq2_ge2
      _ = c.d := hmul2
  · intro ⟨_, hm1_3, hm2_3⟩
    have h3q1 : 3 * q1 = c.d := by
      have hm1_eq : m1 = 3 := hm1_3
      have h : m1 * q1 = c.d := hmul1
      rw [hm1_eq] at h; exact h
    have h3q2 : 3 * q2 = c.d := by
      have hm2_eq : m2 = 3 := hm2_3
      have h : m2 * q2 = c.d := hmul2
      rw [hm2_eq] at h; exact h
    omega
  · intro ⟨_, hm1_3, hm2_4⟩
    have h3q1 : 3 * q1 = c.d := by
      have hm1_eq : m1 = 3 := hm1_3
      have h : m1 * q1 = c.d := hmul1
      rw [hm1_eq] at h; exact h
    have h4q2 : 4 * q2 = c.d := by
      have hm2_eq : m2 = 4 := hm2_4
      have h : m2 * q2 = c.d := hmul2
      rw [hm2_eq] at h; exact h
    omega
  · intro ⟨_, hm1_3, hm2_5⟩
    have h3q1 : 3 * q1 = c.d := by
      have hm1_eq : m1 = 3 := hm1_3
      have h : m1 * q1 = c.d := hmul1
      rw [hm1_eq] at h; exact h
    have h5q2 : 5 * q2 = c.d := by
      have hm2_eq : m2 = 5 := hm2_5
      have h : m2 * q2 = c.d := hmul2
      rw [hm2_eq] at h; exact h
    omega

/-! ## Section 3: Part 2 — Kodaira Canonical Bundle Formula & Singular Fiber Constraints -/

private theorem chi_ge_one (c : MultisectionCover) (chi : Nat)
    (hkappa : 2 * c.d ≤ chi * c.d + orbifoldDefect c) : 1 ≤ chi := by
  have horb := orbifoldDefect_le c
  have hd := c.hd
  cases chi with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add] at hkappa
    omega
  | succ _ => omega

private theorem chi_eq_one_bounds (c : MultisectionCover)
    (hkappa : 2 * c.d ≤ 1 * c.d + orbifoldDefect c) :
    2 ≤ c.s ∧ c.s ≤ 3 ∧ 2 ≤ c.d := by
  have horb_ge : c.d ≤ orbifoldDefect c := by omega
  have hs3 : c.s ≤ 3 := s_le_three c
  have hd := c.hd
  have hs_ne0 : c.s ≠ 0 := by
    intro h0
    have hz : orbifoldDefect c = 0 := by
      unfold orbifoldDefect
      have hcongr := sumFin_congr h0 (fun i : Fin c.s => c.d - c.d / c.mult i)
        (fun i : Fin 0 => Fin.elim0 i) (fun i => by have := i.isLt; omega)
      rw [hcongr]
      rfl
    omega
  have hs_ne1 : c.s ≠ 1 := by
    intro h1
    have hterm : orbifoldDefect c = c.d - c.d / c.mult ⟨0, by omega⟩ := by
      unfold orbifoldDefect
      have hcongr := sumFin_congr h1 (fun i : Fin c.s => c.d - c.d / c.mult i)
        (fun j : Fin 1 => c.d - c.d / c.mult ⟨j.val, by omega⟩) (fun _ => rfl)
      rw [hcongr]
      simp only [sumFin, Nat.zero_add]
    have hmul := Nat.mul_div_cancel' (mult_dvd_d c ⟨0, by omega⟩)
    have hq_pos : 1 ≤ c.d / c.mult ⟨0, by omega⟩ := by
      cases hq : c.d / c.mult ⟨0, by omega⟩ with
      | zero => rw [hq, Nat.mul_zero] at hmul; omega
      | succ _ => omega
    omega
  have hd_ne1 : c.d ≠ 1 := by
    intro hd1
    exact hs_ne0 (d_eq_one_imp_s_zero c hd1)
  exact ⟨by omega, hs3, by omega⟩

private theorem chi_eq_one_kappa_zero_iff (c : MultisectionCover)
    (hkappa : 2 * c.d ≤ 1 * c.d + orbifoldDefect c) :
    1 * c.d + orbifoldDefect c = 2 * c.d ↔ c.s = 2 ∧ ∀ i : Fin c.s, c.mult i = 2 := by
  constructor
  · intro heq
    have horb_eq : orbifoldDefect c = c.d := by omega
    have hbounds := chi_eq_one_bounds c hkappa
    have h2 := two_mul_orbifold_ge c
    rw [horb_eq] at h2
    have hd := c.hd
    have hs_le2 : c.s ≤ 2 := by
      by_cases h3 : 3 ≤ c.s
      · have hmul : 3 * c.d ≤ c.d * c.s := by
          calc 3 * c.d = c.d * 3 := Nat.mul_comm 3 c.d
            _ ≤ c.d * c.s := Nat.mul_le_mul_left c.d h3
        omega
      · omega
    have hs2 : c.s = 2 := by omega
    refine ⟨hs2, ?_⟩
    let i0 : Fin c.s := ⟨0, by omega⟩
    let i1 : Fin c.s := ⟨1, by omega⟩
    let m0 := c.mult i0
    let m1 := c.mult i1
    let q0 := c.d / m0
    let q1 := c.d / m1
    have hm0 : 2 ≤ m0 := c.hmult i0
    have hm1 : 2 ≤ m1 := c.hmult i1
    have hmul0 : m0 * q0 = c.d := Nat.mul_div_cancel' (mult_dvd_d c i0)
    have hmul1 : m1 * q1 = c.d := Nat.mul_div_cancel' (mult_dvd_d c i1)
    have horb2 : orbifoldDefect c = (c.d - q0) + (c.d - q1) := by
      unfold orbifoldDefect
      have hcongr := sumFin_congr hs2 (fun i : Fin c.s => c.d - c.d / c.mult i)
        (fun j : Fin 2 => c.d - c.d / c.mult ⟨j.val, by omega⟩) (fun _ => rfl)
      rw [hcongr, sumFin_eq_two]
    have hq0_le : q0 ≤ c.d := Nat.div_le_self c.d m0
    have hq1_le : q1 ≤ c.d := Nat.div_le_self c.d m1
    have h2q0 : 2 * q0 ≤ c.d := by
      calc 2 * q0 ≤ m0 * q0 := Nat.mul_le_mul_right q0 hm0
        _ = c.d := hmul0
    have h2q1 : 2 * q1 ≤ c.d := by
      calc 2 * q1 ≤ m1 * q1 := Nat.mul_le_mul_right q1 hm1
        _ = c.d := hmul1
    have h2q0_eq : 2 * q0 = c.d := by omega
    have h2q1_eq : 2 * q1 = c.d := by omega
    have hq0_pos : 1 ≤ q0 := by omega
    have hq1_pos : 1 ≤ q1 := by omega
    have hm0_2 : m0 = 2 := by
      by_cases h3 : 3 ≤ m0
      · have hmul3 : 3 * q0 ≤ m0 * q0 := Nat.mul_le_mul_right q0 h3
        omega
      · omega
    have hm1_2 : m1 = 2 := by
      by_cases h3 : 3 ≤ m1
      · have hmul3 : 3 * q1 ≤ m1 * q1 := Nat.mul_le_mul_right q1 h3
        omega
      · omega
    intro i
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with h0 | h1
    · have : i = i0 := Fin.ext h0
      rw [this]; exact hm0_2
    · have : i = i1 := Fin.ext h1
      rw [this]; exact hm1_2
  · intro ⟨hs2, hall2⟩
    have horb2 : orbifoldDefect c = (c.d - c.d / 2) + (c.d - c.d / 2) := by
      unfold orbifoldDefect
      have hcongr := sumFin_congr hs2 (fun i : Fin c.s => c.d - c.d / c.mult i)
        (fun _ : Fin 2 => c.d - c.d / 2) (fun i => by rw [hall2 i])
      rw [hcongr, sumFin_eq_two]
    have hdvd2 : 2 ∣ c.d := by
      have h := mult_dvd_d c ⟨0, by omega⟩
      rw [hall2 ⟨0, by omega⟩] at h
      exact h
    have hmul2 : 2 * (c.d / 2) = c.d := Nat.mul_div_cancel' hdvd2
    omega

private theorem exists_nonsmooth_of_sumListEuler (L : List KodairaFiber)
    (hpos : 1 ≤ sumListEuler L) :
    ∃ F ∈ L, ¬ F.isSmoothMultiple ∧ 1 ≤ F.euler := by
  induction L with
  | nil =>
    simp only [sumListEuler] at hpos
    omega
  | cons F rest ih =>
    simp only [sumListEuler] at hpos
    by_cases hF : 1 ≤ F.euler
    · refine ⟨F, List.mem_cons_self, ?_, hF⟩
      cases F with
      | I0 _ => simp only [KodairaFiber.euler] at hF; omega
      | In _ _ => intro h; exact h
      | II => intro h; exact h
      | III => intro h; exact h
      | IV => intro h; exact h
      | InStar _ => intro h; exact h
      | IVStar => intro h; exact h
      | IIIStar => intro h; exact h
      | IIStar => intro h; exact h
    · have hrest : 1 ≤ sumListEuler rest := by omega
      rcases ih hrest with ⟨G, hGmem, hGns, hGe⟩
      exact ⟨G, List.mem_cons_of_mem F hGmem, hGns, hGe⟩

private theorem sumListEuler_le_ten_mul_filter (L : List KodairaFiber)
    (hle : ∀ F ∈ L, F.euler ≤ 10) :
    sumListEuler L ≤ 10 * (L.filter (fun F => decide (1 ≤ F.euler))).length := by
  induction L with
  | nil => simp only [sumListEuler, List.filter, List.length, Nat.mul_zero, Nat.le_refl]
  | cons F rest ih =>
    have hF10 : F.euler ≤ 10 := hle F List.mem_cons_self
    have hrest := ih (fun G hG => hle G (List.mem_cons_of_mem F hG))
    simp only [sumListEuler, List.filter]
    by_cases hF : 1 ≤ F.euler
    · simp only [decide_eq_true hF, List.length_cons]
      omega
    · simp only [decide_eq_false hF]
      omega

/-! ## Section 4: Part 3 — Sharp Realizability Witnesses -/

/-- Construct a uniform `MultisectionCover` of degree `d` where over each multiple fiber `i`,
    there are `d / mult i` points each with ramification index `mult i`. -/
private def mkUniformCover (d : Nat) (hd : 1 ≤ d) (s : Nat)
    (mult : Fin s → Nat) (hmult : ∀ i, 2 ≤ mult i) (hdvd : ∀ i, mult i ∣ d)
    (hRH_bound : sumFin (fun i : Fin s => (d / mult i) * (mult i - 1)) ≤ 2 * d - 2) :
    MultisectionCover where
  d := d
  hd := hd
  s := s
  mult := mult
  hmult := hmult
  fiberSize := fun i => d / mult i
  ramIdx := fun i _ => mult i
  hram_pos := fun i _ => Nat.le_trans (by omega) (hmult i)
  hram_dvd := fun i _ => Nat.dvd_refl (mult i)
  hram_sum := fun i => by
    rw [sumFin_const, Nat.div_mul_cancel (hdvd i)]
  hRH := by
    have hcongr : sumFin (fun i : Fin s => sumFin (fun _ : Fin (d / mult i) => mult i - 1)) =
        sumFin (fun i : Fin s => (d / mult i) * (mult i - 1)) := by
      apply sumFin_congr rfl
      intro i
      exact sumFin_const (mult i - 1)
    rw [hcongr]
    exact hRH_bound

private theorem realizability_witnesses :
    (∃ c : MultisectionCover, c.d = 1 ∧ c.s = 0) ∧
    (∃ c : MultisectionCover, c.d = 2 ∧ c.s = 2 ∧ orbifoldDefect c = 2 ∧ ∀ i : Fin c.s, c.mult i = 2) ∧
    (∀ m : Nat, 2 ≤ m →
      ∃ c : MultisectionCover, ∃ hs : c.s = 3,
        c.d = 2 * m ∧
        c.mult ⟨0, by omega⟩ = 2 ∧
        c.mult ⟨1, by omega⟩ = 2 ∧
        c.mult ⟨2, by omega⟩ = m) ∧
    (∃ c : MultisectionCover, ∃ hs : c.s = 3,
      c.d = 12 ∧ c.mult ⟨0, by omega⟩ = 2 ∧ c.mult ⟨1, by omega⟩ = 3 ∧ c.mult ⟨2, by omega⟩ = 3) ∧
    (∃ c : MultisectionCover, ∃ hs : c.s = 3,
      c.d = 24 ∧ c.mult ⟨0, by omega⟩ = 2 ∧ c.mult ⟨1, by omega⟩ = 3 ∧ c.mult ⟨2, by omega⟩ = 4) ∧
    (∃ c : MultisectionCover, ∃ hs : c.s = 3,
      c.d = 60 ∧ c.mult ⟨0, by omega⟩ = 2 ∧ c.mult ⟨1, by omega⟩ = 3 ∧ c.mult ⟨2, by omega⟩ = 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Section case: d = 1, s = 0
    refine ⟨mkUniformCover 1 (by omega) 0 (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by simp only [sumFin]; omega), rfl, rfl⟩
  · -- (2) Enriques case: d = 2, s = 2, (2, 2)
    let c := mkUniformCover 2 (by omega) 2 (fun _ => 2)
      (fun _ => by omega) (fun _ => ⟨1, rfl⟩)
      (by simp only [sumFin]; omega)
    refine ⟨c, rfl, rfl, ?_, fun _ => rfl⟩
    simp only [orbifoldDefect, c, mkUniformCover, sumFin]
  · -- (3) Dihedral Platonic family: (2, 2, m) at d = 2*m
    intro m hm
    let multFn : Fin 3 → Nat := fun i =>
      if i.val = 0 then 2 else if i.val = 1 then 2 else m
    have hmult : ∀ i : Fin 3, 2 ≤ multFn i := by
      intro i
      dsimp only [multFn]
      split
      · omega
      · split
        · omega
        · exact hm
    have hdvd : ∀ i : Fin 3, multFn i ∣ 2 * m := by
      intro i
      dsimp only [multFn]
      split
      · exact ⟨m, rfl⟩
      · split
        · exact ⟨m, rfl⟩
        · exact ⟨2, Nat.mul_comm 2 m⟩
    have hRH : sumFin (fun i : Fin 3 => ((2 * m) / multFn i) * (multFn i - 1)) ≤ 2 * (2 * m) - 2 := by
      rw [sumFin_eq_three]
      have h0 : multFn ⟨0, by omega⟩ = 2 := rfl
      have h1 : multFn ⟨1, by omega⟩ = 2 := rfl
      have h2 : multFn ⟨2, by omega⟩ = m := rfl
      rw [h0, h1, h2]
      have hdiv2 : (2 * m) / 2 = m := Nat.mul_div_cancel_left m (by omega)
      have hdivm : (2 * m) / m = 2 := Nat.mul_div_cancel 2 (by omega)
      rw [hdiv2, hdivm]
      omega
    exact ⟨mkUniformCover (2 * m) (by omega) 3 multFn hmult hdvd hRH, rfl, rfl, rfl, rfl, rfl⟩
  · -- (4) Tetrahedral Platonic triple: (2, 3, 3) at d = 12
    let multFn : Fin 3 → Nat := fun i =>
      if i.val = 0 then 2 else if i.val = 1 then 3 else 3
    have hmult : ∀ i : Fin 3, 2 ≤ multFn i := by
      intro i
      dsimp only [multFn]
      split
      · omega
      · split <;> omega
    have hdvd : ∀ i : Fin 3, multFn i ∣ 12 := by
      intro i; dsimp only [multFn]
      split
      · exact ⟨6, rfl⟩
      · split
        · exact ⟨4, rfl⟩
        · exact ⟨4, rfl⟩
    have hRH : sumFin (fun i : Fin 3 => (12 / multFn i) * (multFn i - 1)) ≤ 2 * 12 - 2 := by
      decide
    exact ⟨mkUniformCover 12 (by omega) 3 multFn hmult hdvd hRH, rfl, rfl, rfl, rfl, rfl⟩
  · -- (5) Octahedral Platonic triple: (2, 3, 4) at d = 24
    let multFn : Fin 3 → Nat := fun i =>
      if i.val = 0 then 2 else if i.val = 1 then 3 else 4
    have hmult : ∀ i : Fin 3, 2 ≤ multFn i := by
      intro i
      dsimp only [multFn]
      split
      · omega
      · split <;> omega
    have hdvd : ∀ i : Fin 3, multFn i ∣ 24 := by
      intro i; dsimp only [multFn]
      split
      · exact ⟨12, rfl⟩
      · split
        · exact ⟨8, rfl⟩
        · exact ⟨6, rfl⟩
    have hRH : sumFin (fun i : Fin 3 => (24 / multFn i) * (multFn i - 1)) ≤ 2 * 24 - 2 := by
      decide
    exact ⟨mkUniformCover 24 (by omega) 3 multFn hmult hdvd hRH, rfl, rfl, rfl, rfl, rfl⟩
  · -- (6) Icosahedral Platonic triple: (2, 3, 5) at d = 60
    let multFn : Fin 3 → Nat := fun i =>
      if i.val = 0 then 2 else if i.val = 1 then 3 else 5
    have hmult : ∀ i : Fin 3, 2 ≤ multFn i := by
      intro i
      dsimp only [multFn]
      split
      · omega
      · split <;> omega
    have hdvd : ∀ i : Fin 3, multFn i ∣ 60 := by
      intro i; dsimp only [multFn]
      split
      · exact ⟨30, rfl⟩
      · split
        · exact ⟨20, rfl⟩
        · exact ⟨12, rfl⟩
    have hRH : sumFin (fun i : Fin 3 => (60 / multFn i) * (multFn i - 1)) ≤ 2 * 60 - 2 := by
      decide
    exact ⟨mkUniformCover 60 (by omega) 3 multFn hmult hdvd hRH, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: Part 4 — Blow-Up Intersection Dichotomy for Rational Fiber Components -/

private theorem blowup_rational_dichotomy (B : BlowupCurveData) :
    (B.arithGenus = 0 → B.selfInt ≤ -2) ∧
    (0 ≤ B.selfInt → 1 ≤ B.arithGenus) ∧
    (strictSelfInt B = 0 → 1 ≤ B.t → 1 ≤ B.selfInt) ∧
    (strictSelfInt B = -2 → strictGenus B = 0 →
      (B.t = 0 ∧ B.selfInt = -2) ∨
      ((∃ j : Fin B.t, 2 ≤ B.mult j) ∧ 2 ≤ B.selfInt ∧ 1 ≤ B.arithGenus)) := by
  have hK := B.hK_nef
  have hAdj := B.hAdj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hg0
    rw [hg0] at hAdj
    omega
  · intro hself
    omega
  · intro hstrict ht
    unfold strictSelfInt at hstrict
    have hge1 : 1 ≤ sumFin (fun j : Fin B.t => B.mult j * B.mult j) := by
      have h0 : 1 ≤ B.mult ⟨0, by omega⟩ * B.mult ⟨0, by omega⟩ := by
        have hm := B.hmult_pos ⟨0, by omega⟩
        exact Nat.mul_le_mul hm hm
      exact Nat.le_trans h0 (sumFin_ge_of_elem (fun j => B.mult j * B.mult j) ⟨0, by omega⟩)
    omega
  · intro hstrictS hstrictG
    unfold strictSelfInt at hstrictS
    unfold strictGenus at hstrictG
    by_cases ht : B.t = 0
    · left
      have hsum0 : sumFin (fun j : Fin B.t => B.mult j * B.mult j) = 0 := by
        have hcongr := sumFin_congr ht (fun j : Fin B.t => B.mult j * B.mult j)
          (fun j : Fin 0 => Fin.elim0 j) (fun j => by have := j.isLt; omega)
        rw [hcongr]; rfl
      omega
    · right
      have hnot_all_one : ¬ ∀ j : Fin B.t, B.mult j ≤ 1 := by
        intro hall
        have hsum_gen : sumFin (fun j : Fin B.t => B.mult j * (B.mult j - 1) / 2) = 0 := by
          have h0 : ∀ j : Fin B.t, B.mult j * (B.mult j - 1) / 2 ≤ 0 := by
            intro j
            have hj1 : B.mult j ≤ 1 := hall j
            have hsub : B.mult j - 1 = 0 := by omega
            rw [hsub, Nat.mul_zero]
            exact Nat.le_refl 0
          have hle := sumFin_le_sumFin h0
          rw [sumFin_const, Nat.mul_zero] at hle
          exact Nat.eq_zero_of_le_zero hle
        have hg0 : B.arithGenus = 0 := by omega
        have hself_le : B.selfInt ≤ -2 := by rw [hg0] at hAdj; omega
        have hsum_sq_ge1 : 1 ≤ sumFin (fun j : Fin B.t => B.mult j * B.mult j) := by
          have hm := B.hmult_pos ⟨0, by omega⟩
          have hsq : 1 ≤ B.mult ⟨0, by omega⟩ * B.mult ⟨0, by omega⟩ := Nat.mul_le_mul hm hm
          exact Nat.le_trans hsq (sumFin_ge_of_elem (fun j => B.mult j * B.mult j) ⟨0, by omega⟩)
        omega
      rcases exists_of_not_forall_fin (fun j : Fin B.t => B.mult j ≤ 1) hnot_all_one with ⟨j0, hj0⟩
      have hj0_ge2 : 2 ≤ B.mult j0 := by omega
      have hsq_ge4 : 4 ≤ sumFin (fun j : Fin B.t => B.mult j * B.mult j) := by
        have h4 : 4 ≤ B.mult j0 * B.mult j0 := Nat.mul_le_mul hj0_ge2 hj0_ge2
        exact Nat.le_trans h4 (sumFin_ge_of_elem (fun j => B.mult j * B.mult j) j0)
      have hgen_ge1 : 1 ≤ sumFin (fun j : Fin B.t => B.mult j * (B.mult j - 1) / 2) := by
        have h1 : 1 ≤ B.mult j0 * (B.mult j0 - 1) / 2 := by
          have hm1 : 1 ≤ B.mult j0 - 1 := by omega
          have h2 : 2 ≤ B.mult j0 * (B.mult j0 - 1) := by
            calc 2 = 2 * 1 := rfl
              _ ≤ B.mult j0 * (B.mult j0 - 1) := Nat.mul_le_mul hj0_ge2 hm1
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        exact Nat.le_trans h1
          (sumFin_ge_of_elem (fun j => B.mult j * (B.mult j - 1) / 2) j0)
      exact ⟨⟨j0, hj0_ge2⟩, by omega, by omega⟩

/-! ## Section 6: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_226267.main := by
  refine ⟨?_, ?_, realizability_witnesses, blowup_rational_dichotomy⟩
  · intro c
    refine ⟨mult_dvd_d c, orbifoldDefect_le c, d_mul_s_le c, s_le_three c,
      d_eq_one_imp_s_zero c, d_eq_two_bounds c, d_eq_three_bounds c, ?_⟩
    intro hs
    dsimp only
    intro h01 h12
    exact platonic_classification c hs h01 h12
  · intro c chi hkappa
    have hchi := chi_ge_one c chi hkappa
    refine ⟨hchi, ?_, ?_, ?_⟩
    · intro h1
      rw [h1] at hkappa
      exact chi_eq_one_bounds c hkappa
    · intro h1
      rw [h1] at hkappa ⊢
      exact chi_eq_one_kappa_zero_iff c hkappa
    · intro L _ hsum
      have hpos : 1 ≤ sumListEuler L := by omega
      refine ⟨exists_nonsmooth_of_sumListEuler L hpos, ?_⟩
      intro hle10
      have hbound := sumListEuler_le_ten_mul_filter L hle10
      omega
