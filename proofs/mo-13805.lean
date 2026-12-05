import OMAStatements.S_mo_13805

namespace OMA.P_mo_13805

private lemma gcd_div_eq {m n d : ℕ} (hd0 : 0 < d) (hdm : d ∣ m) (hdn : d ∣ n) :
    Nat.gcd (m / d) (n / d) = Nat.gcd m n / d := by
  have h1 : Nat.gcd (m / d) (n / d) * d = Nat.gcd m n := by
    rw [← Nat.gcd_mul_right, Nat.div_mul_cancel hdm, Nat.div_mul_cancel hdn]
  have h2 : Nat.gcd m n / d * d = Nat.gcd m n :=
    Nat.div_mul_cancel (Nat.dvd_gcd hdm hdn)
  exact Nat.eq_of_mul_eq_mul_right hd0 (h1.trans h2.symm)

private lemma div_mul_div_sq {m n d e : ℕ} (hd0 : 0 < d) (hdm : d ∣ m) (hdn : d ∣ n) :
    m / d * (n / d) / e ^ 2 = m * n / (d * e) ^ 2 := by
  obtain ⟨a, rfl⟩ := hdm
  obtain ⟨b, rfl⟩ := hdn
  rw [Nat.mul_div_cancel_left a hd0, Nat.mul_div_cancel_left b hd0]
  have hid1 : d * a * (d * b) = d ^ 2 * (a * b) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a d b, ← Nat.mul_assoc, ← sq]
  have hid2 : (d * e) ^ 2 = d ^ 2 * e ^ 2 := Nat.mul_pow d e 2
  rw [hid1, hid2, Nat.mul_div_mul_left _ _ (pow_pos hd0 2)]

/-- Derives the Möbius-inverted Hecke identity
`T (m * n) = ∑ d ∈ (Nat.gcd m n).divisors, μ d * (T (m / d) * T (n / d))`
from the normalized Hecke multiplication rule over any commutative ring. -/
theorem solution_main : type_of% @OMA.S_mo_13805.main := by
  intro R _ T hT m n hm hn
  set g : ℕ := Nat.gcd m n
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hstep1 :
      (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : R) * (T (m / d) * T (n / d))) =
        ∑ d ∈ g.divisors, ∑ e ∈ (g / d).divisors,
          (ArithmeticFunction.moebius d : R) * T (m * n / (d * e) ^ 2) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd_g : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdm : d ∣ m := hd_dvd_g.trans (Nat.gcd_dvd_left m n)
    have hdn : d ∣ n := hd_dvd_g.trans (Nat.gcd_dvd_right m n)
    have hmd0 : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdm) hd0
    have hnd0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
    rw [hT (m / d) (n / d) hmd0 hnd0, gcd_div_eq hd0 hdm hdn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [div_mul_div_sq hd0 hdm hdn]
  have hswap :
      (∑ d ∈ g.divisors, ∑ e ∈ (g / d).divisors,
          (ArithmeticFunction.moebius d : R) * T (m * n / (d * e) ^ 2)) =
        ∑ k ∈ g.divisors, ∑ d ∈ k.divisors,
          (ArithmeticFunction.moebius d : R) * T (m * n / k ^ 2) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun x _ => ⟨x.1 * x.2, x.1⟩)
      (fun y _ => ⟨y.2, y.1 / y.2⟩)
      (fun x hx => ?_)
      (fun y hy => ?_)
      (fun x hx => ?_)
      (fun y hy => ?_)
      (fun x _ => rfl)
    · rcases x with ⟨d, e⟩
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hx ⊢
      rcases hx with ⟨⟨hd_dvd, _⟩, ⟨he_dvd, _⟩⟩
      have hde_dvd : d * e ∣ g := by
        calc
          d * e ∣ d * (g / d) := mul_dvd_mul_left d he_dvd
          _ = g := Nat.mul_div_cancel' hd_dvd
      refine ⟨⟨hde_dvd, hg0.ne'⟩, ⟨dvd_mul_right d e, ?_⟩⟩
      intro h0
      rw [h0] at hde_dvd
      exact hg0.ne' (zero_dvd_iff.mp hde_dvd)
    · rcases y with ⟨k, d⟩
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hy ⊢
      rcases hy with ⟨⟨hk_dvd, _⟩, ⟨hd_dvd_k, hk_ne⟩⟩
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd_dvd_k, hk_ne⟩)
      have hd_dvd_g : d ∣ g := hd_dvd_k.trans hk_dvd
      have hkd_dvd : k / d ∣ g / d := by
        have hmul : d * (k / d) ∣ d * (g / d) := by
          rw [Nat.mul_div_cancel' hd_dvd_k, Nat.mul_div_cancel' hd_dvd_g]
          exact hk_dvd
        exact (Nat.mul_dvd_mul_iff_left hd0).mp hmul
      refine ⟨⟨hd_dvd_g, hg0.ne'⟩, ⟨hkd_dvd, ?_⟩⟩
      exact (Nat.div_pos (Nat.le_of_dvd hg0 hd_dvd_g) hd0).ne'
    · rcases x with ⟨d, e⟩
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hx.1)
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left e hd0))
    · rcases y with ⟨k, d⟩
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hy
      exact Sigma.ext (Nat.mul_div_cancel' hy.2.1) (heq_of_eq rfl)
  have hmoebius :
      (∑ k ∈ g.divisors, ∑ d ∈ k.divisors,
          (ArithmeticFunction.moebius d : R) * T (m * n / k ^ 2)) =
        T (m * n) := by
    have hsum_eq : ∀ k : ℕ,
        (∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : R)) = (if k = 1 then (1 : R) else 0) := by
      intro k
      have hz : (∑ d ∈ k.divisors, ArithmeticFunction.moebius d) =
          (if k = 1 then (1 : ℤ) else 0) := by
        rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
        simp [ArithmeticFunction.one_apply]
      have hcast : (∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : R)) =
          ((∑ d ∈ k.divisors, ArithmeticFunction.moebius d : ℤ) : R) := by
        simp only [Int.cast_sum]
      rw [hcast, hz]
      split_ifs <;> simp
    have hrewrite :
        (∑ k ∈ g.divisors, ∑ d ∈ k.divisors,
            (ArithmeticFunction.moebius d : R) * T (m * n / k ^ 2)) =
          ∑ k ∈ g.divisors, (if k = 1 then T (m * n) else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, hsum_eq k]
      split_ifs with hk
      · subst hk
        simp
      · simp
    rw [hrewrite, Finset.sum_ite_eq']
    simp [Nat.one_mem_divisors.mpr hg0.ne']
  exact (hstep1.trans hswap |>.trans hmoebius).symm

end OMA.P_mo_13805

theorem OMA.solution : type_of% @OMA.S_mo_13805.main :=
  OMA.P_mo_13805.solution_main
