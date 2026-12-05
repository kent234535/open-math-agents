import OMAStatements.S_mo_297397

/-!
# Dirichlet-hyperbola identity for the Mertens function

We prove `OMA.S_mo_297397.main`: for every `N ≥ 1`, `∑ n ∈ Ioc 0 N, M (N / n) = 1`.

Reindexing pairs `(n, k)` with `1 ≤ n ≤ N` and `1 ≤ k ≤ N / n` via `(n, k) ↦ (n * k, k)`
onto `{(m, k) ∈ Ioc 0 N ×ˢ Ioc 0 N | k ∣ m}` reduces the double sum to
`∑ m ∈ Ioc 0 N, ∑ k ∈ m.divisors, μ k = ∑ m ∈ Ioc 0 N, (if m = 1 then 1 else 0) = 1`.
-/

open OMA.S_mo_297397

namespace OMA.P_mo_297397

private lemma sum_divisors_moebius (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ m.divisors, ArithmeticFunction.moebius k = if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hmul : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m = (1 : ArithmeticFunction ℤ) m := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmul
  have hsum : ∑ x ∈ m.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ k ∈ m.divisors, ArithmeticFunction.moebius k := by
    have hz : ∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
        ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hd := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hx2 : x.2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hd
        exact hm0 hd.symm
      simp [ArithmeticFunction.zeta_apply, hx2]
    rw [hz, Nat.sum_divisorsAntidiagonal (f := fun a _ => ArithmeticFunction.moebius a)]
  rw [hsum] at hmul
  exact hmul

end OMA.P_mo_297397

/-- Proof of `OMA.S_mo_297397.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  simp only [M]
  have hsplit : ∑ n ∈ Finset.Ioc 0 N, ∑ k ∈ Finset.Ioc 0 (N / n), ArithmeticFunction.moebius k =
      ∑ p ∈ (Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N).filter (fun p => p.1 * p.2 ≤ N),
        ArithmeticFunction.moebius p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · intro hk
      have hmul : k * n ≤ N := (Nat.le_div_iff_mul_le hn0).mp hk.2
      have hkn : n * k ≤ N := by linarith
      have hkN : k ≤ N := le_trans (Nat.le_mul_of_pos_left k hn0) hkn
      exact ⟨⟨hk.1, hkN⟩, hkn⟩
    · rintro ⟨⟨hk0, _⟩, hnk⟩
      exact ⟨hk0, (Nat.le_div_iff_mul_le hn0).mpr (by linarith)⟩
  have hbij : ∑ p ∈ (Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N).filter (fun p => p.1 * p.2 ≤ N),
        ArithmeticFunction.moebius p.2 =
      ∑ q ∈ (Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N).filter (fun q => q.2 ∣ q.1),
        ArithmeticFunction.moebius q.2 := by
    refine Finset.sum_bij (fun p _ => (p.1 * p.2, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp ⊢
      rcases hp with ⟨⟨⟨hp1, _⟩, ⟨hp2, hp2N⟩⟩, hmul⟩
      exact ⟨⟨⟨Nat.mul_pos hp1 hp2, hmul⟩, ⟨hp2, hp2N⟩⟩, dvd_mul_left p.2 p.1⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Prod.mk.injEq] at heq
      have hp1_pos : 0 < p1.2 := by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp1
        exact hp1.1.2.1
      have hm1 : p1.1 = p2.1 := Nat.mul_right_cancel hp1_pos (heq.1.trans (by rw [heq.2]))
      exact Prod.ext hm1 heq.2
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hq
      rcases hq with ⟨⟨⟨hm0, hmN⟩, ⟨hk0, hkN⟩⟩, hdvd⟩
      have hdiv_pos : 0 < q.1 / q.2 := Nat.div_pos (Nat.le_of_dvd hm0 hdvd) hk0
      have hmul_eq : (q.1 / q.2) * q.2 = q.1 := Nat.div_mul_cancel hdvd
      refine ⟨(q.1 / q.2, q.2), ?_, Prod.ext hmul_eq rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc]
      exact ⟨⟨⟨hdiv_pos, le_trans (Nat.div_le_self q.1 q.2) hmN⟩, ⟨hk0, hkN⟩⟩,
        by rw [hmul_eq]; exact hmN⟩
    · intro _ _
      rfl
  have hdiv : ∑ q ∈ (Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N).filter (fun q => q.2 ∣ q.1),
        ArithmeticFunction.moebius q.2 =
      ∑ m ∈ Finset.Ioc 0 N, ∑ k ∈ m.divisors, ArithmeticFunction.moebius k := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_mem := Finset.mem_Ioc.mp hm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hk⟩
      exact ⟨hk, by omega⟩
    · rintro ⟨hk, hm0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hk hm_mem.1, le_trans (Nat.le_of_dvd hm_mem.1 hk) hm_mem.2⟩, hk⟩
  have hinner : ∑ m ∈ Finset.Ioc 0 N, ∑ k ∈ m.divisors, ArithmeticFunction.moebius k =
      ∑ m ∈ Finset.Ioc 0 N, (if m = 1 then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun m hm =>
      OMA.P_mo_297397.sum_divisors_moebius m (Finset.mem_Ioc.mp hm).1
  rw [hsplit, hbij, hdiv, hinner]
  simp [Finset.mem_Ioc, hN]
