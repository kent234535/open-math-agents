import OMAStatements.S_mo_140405

/-!
# Proof of Mattuck's Theorem (`mo-140405`)

We prove `OMA.S_mo_140405.main` in six self-contained steps:
1. Basic arithmetic (factorial divisibility, prime extraction, `Fin` pigeonhole, `p`-adic
   divisibility in `ℤ` from divisibility in `R`).
2. `T = G_tors` is an additive subgroup intersecting `U` trivially and injecting into `Fin N`.
3. `fact N • x ∈ U` for every `x ∈ G`; factoring `fact N = p^b * q` with `gcd(q, p) = 1`
   yields an additive homomorphism `ψ : G → (Fin m → R)` with `ker ψ = T` and
   `p^b • (Fin m → R) ⊆ im ψ`.
4. By density of `ℤ` modulo `p^b` in `R`, `H = im ψ` is an `R`-submodule of `Fin m → R`.
5. By induction on `m`, every `R`-submodule `M ⊆ Fin m → R` containing `p^b • (Fin m → R)`
   admits an `R`-basis `B : Fin m → (Fin m → R)`.
6. Lifting `B` via `x_i = q • g_i'` and the well-defined `R`-action `μ(r, i)` produces an
   injective homomorphism `σ : (Fin m → R) → G` giving `G ≅ (Fin m → R) ⊕ T`.
-/

namespace OMA.S_mo_140405

section Arithmetic

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private lemma fact_pos : ∀ n : Nat, 1 ≤ fact n
  | 0 => Nat.le_refl 1
  | n + 1 => by
      have h := fact_pos n
      simp only [fact]
      exact Nat.le_trans h (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))

private lemma dvd_fact {k : Nat} (hk1 : 1 ≤ k) : ∀ {n : Nat}, k ≤ n → k ∣ fact n
  | 0, hkn => by omega
  | n + 1, hkn => by
      simp only [fact]
      by_cases h : k = n + 1
      · subst h
        exact Nat.dvd_mul_right (n + 1) (fact n)
      · have hle : k ≤ n := by omega
        exact Nat.dvd_trans (dvd_fact hk1 hle) (Nat.dvd_mul_left (fact n) (n + 1))

private lemma prime_gcd_one_of_not_dvd {p n : Nat} (hp : IsPrimeNat p) (hnd : ¬ p ∣ n) :
    Nat.gcd n p = 1 := by
  have hd : Nat.gcd n p ∣ p := Nat.gcd_dvd_right n p
  rcases hp.2 (Nat.gcd n p) hd with h1 | hp'
  · exact h1
  · exfalso
    have hdn : Nat.gcd n p ∣ n := Nat.gcd_dvd_left n p
    rw [hp'] at hdn
    exact hnd hdn

private lemma factor_out_prime {p : Nat} (hp : IsPrimeNat p) :
    ∀ n : Nat, 1 ≤ n → ∃ (b q : Nat), n = p ^ b * q ∧ Nat.gcd q p = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hd : p ∣ n
    · rcases hd with ⟨m, rfl⟩
      have hp2 : 2 ≤ p := hp.1
      have hm1 : 1 ≤ m := by
        cases m with
        | zero => simp at hn
        | succ k => exact Nat.succ_pos k
      have hmlt : m < p * m := by
        calc m = 1 * m := (Nat.one_mul m).symm
          _ < p * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      rcases ih m hmlt hm1 with ⟨b, q, hm_eq, hgcd⟩
      refine ⟨b + 1, q, ?_, hgcd⟩
      rw [hm_eq, Nat.pow_succ, Nat.mul_comm (p ^ b) p, Nat.mul_assoc]
    · exact ⟨0, n, by simp, prime_gcd_one_of_not_dvd hp hd⟩

private lemma pigeonhole_fin :
    ∀ (N : Nat) (f : Fin (N + 1) → Fin N),
      ∃ (i j : Fin (N + 1)), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.succ_pos 0⟩)
  | N + 1, f => by
      let last : Fin (N + 2) := ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
      by_cases hhit : ∃ i : Fin (N + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
      · rcases hhit with ⟨i, hi⟩
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, i.isLt, hi⟩
      · have hne : ∀ i : Fin (N + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f last := by
          intro i heq
          exact hhit ⟨i, heq⟩
        let g : Fin (N + 1) → Fin N := fun i =>
          let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          if hlt : y.val < (f last).val then
            ⟨y.val, by omega⟩
          else
            ⟨y.val - 1, by
              have hneq : y.val ≠ (f last).val := fun hv => hne i (Fin.ext hv)
              omega⟩
        rcases pigeonhole_fin N g with ⟨i, j, hij, hgij⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
        apply Fin.ext
        have hval : (g i).val = (g j).val := congrArg Fin.val hgij
        have hni : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val :=
          fun hv => hne i (Fin.ext hv)
        have hnj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val :=
          fun hv => hne j (Fin.ext hv)
        have hgi : (g i).val =
            if (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < (f last).val then
              (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val
            else (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val - 1 := by
          dsimp only [g]
          split <;> rfl
        have hgj : (g j).val =
            if (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < (f last).val then
              (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val
            else (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1 := by
          dsimp only [g]
          split <;> rfl
        rw [hgi, hgj] at hval
        split at hval <;> split at hval <;> omega

private lemma least_nat_le (P : Nat → Prop) :
    ∀ b : Nat, P b → ∃ k : Nat, k ≤ b ∧ P k ∧ ∀ j : Nat, j < k → ¬ P j
  | 0, h0 => ⟨0, Nat.le_refl 0, h0, fun _ hj => by omega⟩
  | b + 1, hb => by
      by_cases hex : ∃ m : Nat, m ≤ b ∧ P m
      · rcases hex with ⟨m, hmb, hm⟩
        rcases least_nat_le P m hm with ⟨k, hkm, hk, hmin⟩
        exact ⟨k, Nat.le_trans hkm (Nat.le_trans hmb (Nat.le_succ b)), hk, hmin⟩
      · refine ⟨b + 1, Nat.le_refl (b + 1), hb, ?_⟩
        intro j hj hpj
        exact hex ⟨j, by omega, hpj⟩

end Arithmetic

section GroupAndRingHelpers

private lemma neg_zero_g {G : Type} [AddCommGroup G] : -(0 : G) = 0 := by
  have h : (0 : G) + -(0 : G) = 0 := add_neg_cancel 0
  rwa [zero_add] at h

private def zsmulG {G : Type} [AddCommGroup G] : Int → G → G
  | .ofNat n, x => n • x
  | .negSucc n, x => -((n + 1) • x)

private lemma nsmul_zero_g {G : Type} [AddCommGroup G] : ∀ n : Nat, n • (0 : G) = 0
  | 0 => zero_nsmul 0
  | n + 1 => by rw [succ_nsmul, nsmul_zero_g n, add_zero]

private lemma nsmul_add_g {G : Type} [AddCommGroup G] (n : Nat) (x y : G) :
    n • (x + y) = n • x + n • y := by
  induction n with
  | zero => simp [zero_nsmul]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, succ_nsmul, ih]
    rw [add_assoc, ← add_assoc (n • y) x y, add_comm (n • y) x, add_assoc x (n • y) y, ← add_assoc]

private lemma add_nsmul_g {G : Type} [AddCommGroup G] (m n : Nat) (x : G) :
    (m + n) • x = m • x + n • x := by
  induction n with
  | zero => simp [zero_nsmul]
  | succ n ih =>
    rw [Nat.add_succ, succ_nsmul, succ_nsmul, ih, add_assoc]

private lemma mul_nsmul_g {G : Type} [AddCommGroup G] (m n : Nat) (x : G) :
    (m * n) • x = m • (n • x) := by
  induction m with
  | zero => simp [zero_nsmul]
  | succ m ih =>
    rw [Nat.succ_mul, add_nsmul_g, ih, succ_nsmul]

private lemma nsmul_neg_g {G : Type} [AddCommGroup G] (n : Nat) (x : G) :
    n • (-x) = -(n • x) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, neg_zero_g]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, ih, neg_add_rev, add_comm]

private lemma zsmulG_zero_left {G : Type} [AddCommGroup G] (x : G) : zsmulG 0 x = 0 :=
  zero_nsmul x

private lemma zsmulG_neg_left {G : Type} [AddCommGroup G] (a : Int) (x : G) :
    zsmulG (-a) x = -(zsmulG a x) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      change zsmulG 0 x = -(zsmulG 0 x)
      rw [zsmulG_zero_left, neg_zero_g]
    | succ k =>
      change -((k + 1) • x) = -((k + 1) • x)
      rfl
  | negSucc k =>
    change (k + 1) • x = -(-((k + 1) • x))
    rw [neg_neg]

private lemma zsmulG_add_left {G : Type} [AddCommGroup G] (a b : Int) (x : G) :
    zsmulG (a + b) x = zsmulG a x + zsmulG b x := by
  have sub_nat : ∀ m n : Nat, zsmulG ((m : Int) - (n : Int)) x = m • x - n • x := by
    intro m n
    by_cases h : n ≤ m
    · have heq : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [heq]
      change (m - n) • x = m • x - n • x
      have hm : m - n + n = m := Nat.sub_add_cancel h
      have hsum : (m - n) • x + n • x = m • x := by rw [← add_nsmul_g, hm]
      rw [← hsum, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    · have heq : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by
        rw [Int.negSucc_eq]
        omega
      rw [heq]
      change -((n - m - 1 + 1) • x) = m • x - n • x
      have hk : n - m - 1 + 1 = n - m := by omega
      rw [hk]
      have hn : n - m + m = n := Nat.sub_add_cancel (by omega)
      have hsum : (n - m) • x + m • x = n • x := by rw [← add_nsmul_g, hn]
      rw [← hsum, sub_eq_add_neg, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change (m + n) • x = m • x + n • x
      exact add_nsmul_g m n x
    | negSucc n =>
      have h1 : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq]
        change (m : Int) + -((n + 1 : Nat) : Int) = (m : Int) - ((n + 1 : Nat) : Int)
        omega
      rw [h1, sub_nat m (n + 1), sub_eq_add_neg]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq]
        change -((m + 1 : Nat) : Int) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        omega
      rw [h1, sub_nat n (m + 1), sub_eq_add_neg, add_comm]
      rfl
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]
        omega
      rw [h1]
      change -((m + n + 1 + 1) • x) = -((m + 1) • x) + -((n + 1) • x)
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, add_nsmul_g, neg_add_rev, add_comm]

private lemma zsmulG_mul_nat {G : Type} [AddCommGroup G] (n : Nat) (a : Int) (x : G) :
    zsmulG ((n : Int) * a) x = zsmulG a (n • x) := by
  cases a with
  | ofNat k =>
    change (n * k) • x = k • (n • x)
    rw [Nat.mul_comm, mul_nsmul_g]
  | negSucc k =>
    have h1 : (n : Int) * Int.negSucc k = -(((n * (k + 1) : Nat) : Int)) := by
      rw [Int.negSucc_eq, Int.mul_neg, ← Int.natCast_succ, ← Int.natCast_mul]
    rw [h1, zsmulG_neg_left]
    change -((n * (k + 1)) • x) = -((k + 1) • (n • x))
    rw [Nat.mul_comm, mul_nsmul_g]

private lemma natCast_zero_r {R : Type} [CommRing R] : ((0 : Nat) : R) = 0 :=
  AddMonoidWithOne.natCast_zero

private lemma natCast_succ_r {R : Type} [CommRing R] (n : Nat) :
    ((n + 1 : Nat) : R) = (n : R) + 1 :=
  AddMonoidWithOne.natCast_succ n

private lemma natCast_one_r {R : Type} [CommRing R] : ((1 : Nat) : R) = 1 := by
  rw [natCast_succ_r 0, natCast_zero_r, zero_add]

private lemma natCast_add_r {R : Type} [CommRing R] (m n : Nat) :
    ((m + n : Nat) : R) = (m : R) + (n : R) := by
  induction n with
  | zero => rw [Nat.add_zero, natCast_zero_r, add_zero]
  | succ n ih => rw [Nat.add_succ, natCast_succ_r, natCast_succ_r, ih, add_assoc]

private lemma natCast_mul_r {R : Type} [CommRing R] (m n : Nat) :
    ((m * n : Nat) : R) = (m : R) * (n : R) := by
  induction n with
  | zero => rw [Nat.mul_zero, natCast_zero_r, mul_zero]
  | succ n ih => rw [Nat.mul_succ, natCast_add_r, natCast_succ_r, ih, left_distrib, mul_one]

private lemma intCast_natCast_r {R : Type} [CommRing R] (n : Nat) :
    ((n : Int) : R) = (n : R) :=
  AddGroupWithOne.intCast_ofNat n

private lemma intCast_negSucc_r {R : Type} [CommRing R] (n : Nat) :
    ((Int.negSucc n : Int) : R) = -(((n + 1 : Nat) : R)) :=
  AddGroupWithOne.intCast_negSucc n

private lemma intCast_neg_r {R : Type} [CommRing R] (a : Int) :
    ((-a : Int) : R) = -(a : R) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      change Int.cast (R := R) ((0 : Nat) : Int) = -(Int.cast (R := R) ((0 : Nat) : Int))
      rw [intCast_natCast_r 0, natCast_zero_r, neg_zero_g]
    | succ k =>
      change ((Int.negSucc k : Int) : R) = -(((k + 1 : Nat) : Int) : R)
      rw [intCast_negSucc_r, intCast_natCast_r]
  | negSucc k =>
    change (((k + 1 : Nat) : Int) : R) = -((Int.negSucc k : Int) : R)
    rw [intCast_natCast_r, intCast_negSucc_r, neg_neg]

private lemma intCast_add_r {R : Type} [CommRing R] (a b : Int) :
    ((a + b : Int) : R) = (a : R) + (b : R) := by
  have sub_nat : ∀ m n : Nat, Int.cast (R := R) ((m : Int) - (n : Int)) = (m : R) - (n : R) := by
    intro m n
    by_cases h : n ≤ m
    · have heq : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [heq, intCast_natCast_r]
      have hm : m - n + n = m := Nat.sub_add_cancel h
      have hsum : ((m - n : Nat) : R) + (n : R) = (m : R) := by rw [← natCast_add_r, hm]
      rw [← hsum, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    · have heq : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by
        rw [Int.negSucc_eq]; omega
      rw [heq, intCast_negSucc_r]
      have hk : n - m - 1 + 1 = n - m := by omega
      rw [hk]
      have hn : n - m + m = n := Nat.sub_add_cancel (by omega)
      have hsum : ((n - m : Nat) : R) + (m : R) = (n : R) := by rw [← natCast_add_r, hn]
      rw [← hsum, sub_eq_add_neg, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change (((m + n : Nat) : Int) : R) = (((m : Nat) : Int) : R) + (((n : Nat) : Int) : R)
      rw [intCast_natCast_r, intCast_natCast_r, intCast_natCast_r, natCast_add_r]
    | negSucc n =>
      have h1 : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq]
        change (m : Int) + -((n + 1 : Nat) : Int) = (m : Int) - ((n + 1 : Nat) : Int)
        omega
      rw [h1, sub_nat m (n + 1), sub_eq_add_neg, intCast_negSucc_r]
      change (m : R) + -(((n + 1 : Nat) : R)) = (((m : Nat) : Int) : R) + -(((n + 1 : Nat) : R))
      rw [intCast_natCast_r]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq]
        change -((m + 1 : Nat) : Int) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        omega
      rw [h1, sub_nat n (m + 1), sub_eq_add_neg, add_comm, intCast_negSucc_r]
      change -(((m + 1 : Nat) : R)) + (n : R) = -(((m + 1 : Nat) : R)) + (((n : Nat) : Int) : R)
      rw [intCast_natCast_r]
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h1, intCast_negSucc_r, intCast_negSucc_r, intCast_negSucc_r]
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, natCast_add_r, neg_add_rev, add_comm]

private lemma intCast_sub_r {R : Type} [CommRing R] (a b : Int) :
    ((a - b : Int) : R) = (a : R) - (b : R) := by
  rw [Int.sub_eq_add_neg, intCast_add_r, intCast_neg_r, ← sub_eq_add_neg]

private lemma intCast_mul_nat_r {R : Type} [CommRing R] (n : Nat) (b : Int) :
    (((n : Int) * b : Int) : R) = (n : R) * (b : R) := by
  cases b with
  | ofNat k =>
    change (((n * k : Nat) : Int) : R) = (n : R) * (((k : Nat) : Int) : R)
    rw [intCast_natCast_r, intCast_natCast_r, natCast_mul_r]
  | negSucc k =>
    have h1 : (n : Int) * Int.negSucc k = -(((n * (k + 1) : Nat) : Int)) := by
      rw [Int.negSucc_eq, Int.mul_neg, ← Int.natCast_succ, ← Int.natCast_mul]
    rw [h1, intCast_neg_r, intCast_natCast_r, natCast_mul_r, intCast_negSucc_r, mul_neg]

private lemma sub_mem_of_subgrp {G : Type} [AddCommGroup G] {U : G → Prop}
    (hU : IsAddSubgroup U) {x y : G} (hx : U x) (hy : U y) : U (x - y) := by
  rw [sub_eq_add_neg]
  exact hU.2.1 x (-y) hx (hU.2.2 y hy)

private lemma nsmul_mem_of_subgrp {G : Type} [AddCommGroup G] {U : G → Prop}
    (hU : IsAddSubgroup U) (n : Nat) {x : G} (hx : U x) : U (n • x) := by
  induction n with
  | zero => rw [zero_nsmul]; exact hU.1
  | succ n ih => rw [succ_nsmul]; exact hU.2.1 _ _ ih hx

private lemma additive_zero {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G → H) (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by rw [← hf 0 0, add_zero, add_zero]
  have h2 := congrArg (fun z => -f 0 + z) h
  simpa [← add_assoc, neg_add_cancel] using h2

private lemma fromVec_zero {G R : Type} [AddCommGroup G] [CommRing R] {m : Nat}
    (fromVec : (Fin m → R) → G)
    (hadd : ∀ v w : Fin m → R, fromVec (fun i => v i + w i) = fromVec v + fromVec w) :
    fromVec (fun _ => 0) = 0 := by
  have h : fromVec (fun _ => 0) + fromVec (fun _ => 0) = fromVec (fun _ => 0) + 0 := by
    rw [← hadd]
    simp only [add_zero]
  have h2 := congrArg (fun z => -fromVec (fun _ => 0) + z) h
  simpa [← add_assoc, neg_add_cancel] using h2

private lemma fromVec_neg {G R : Type} [AddCommGroup G] [CommRing R] {m : Nat}
    (fromVec : (Fin m → R) → G)
    (hadd : ∀ v w : Fin m → R, fromVec (fun i => v i + w i) = fromVec v + fromVec w)
    (v : Fin m → R) :
    fromVec (fun i => -v i) = -fromVec v := by
  have h : fromVec v + fromVec (fun i => -v i) = 0 := by
    rw [← hadd]
    have h0 : (fun i => v i + -v i) = (fun _ => 0) := by
      funext i
      exact add_neg_cancel (v i)
    rw [h0, fromVec_zero fromVec hadd]
  have h2 := congrArg (fun z => -fromVec v + z) h
  simpa [← add_assoc, neg_add_cancel] using h2

private lemma fromVec_nsmul {G R : Type} [AddCommGroup G] [CommRing R] {m : Nat}
    (fromVec : (Fin m → R) → G)
    (hadd : ∀ v w : Fin m → R, fromVec (fun i => v i + w i) = fromVec v + fromVec w)
    (n : Nat) (v : Fin m → R) :
    fromVec (fun i => (n : R) * v i) = n • fromVec v := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    have h0 : (fun i => ((0 : Nat) : R) * v i) = (fun _ => 0) := by
      funext i
      rw [natCast_zero_r, zero_mul]
    rw [h0, fromVec_zero fromVec hadd]
  | succ n ih =>
    rw [succ_nsmul, ← ih, ← hadd]
    congr 1
    funext i
    rw [natCast_add_r, natCast_one_r, right_distrib, one_mul]

private lemma fromVec_zsmulG {G R : Type} [AddCommGroup G] [CommRing R] {m : Nat}
    (fromVec : (Fin m → R) → G)
    (hadd : ∀ v w : Fin m → R, fromVec (fun i => v i + w i) = fromVec v + fromVec w)
    (a : Int) (v : Fin m → R) :
    fromVec (fun i => (a : R) * v i) = zsmulG a (fromVec v) := by
  cases a with
  | ofNat n =>
    change fromVec (fun i => ((n : Int) : R) * v i) = n • fromVec v
    have h : (fun i => ((n : Int) : R) * v i) = (fun i => (n : R) * v i) := by
      funext i
      rw [intCast_natCast_r]
    rw [h]
    exact fromVec_nsmul fromVec hadd n v
  | negSucc n =>
    change fromVec (fun i => (Int.negSucc n : R) * v i) = -((n + 1) • fromVec v)
    rw [← fromVec_nsmul fromVec hadd (n + 1) v, ← fromVec_neg fromVec hadd]
    congr 1
    funext i
    rw [intCast_negSucc_r, neg_mul]

private lemma toVec_zero {G R : Type} [AddCommGroup G] [CommRing R] {U : G → Prop} {m : Nat}
    (hU : IsAddSubgroup U) (toVec : G → (Fin m → R))
    (hadd : ∀ x y : G, U x → U y → ∀ i : Fin m, toVec (x + y) i = toVec x i + toVec y i)
    (i : Fin m) : toVec 0 i = 0 := by
  have h : toVec 0 i + toVec 0 i = toVec 0 i + 0 := by
    rw [← hadd 0 0 hU.1 hU.1 i, add_zero, add_zero]
  have h2 := congrArg (fun z => -toVec 0 i + z) h
  simpa [← add_assoc, neg_add_cancel] using h2

private lemma toVec_nsmul {G R : Type} [AddCommGroup G] [CommRing R] {U : G → Prop} {m : Nat}
    (hU : IsAddSubgroup U) (toVec : G → (Fin m → R))
    (hadd : ∀ x y : G, U x → U y → ∀ i : Fin m, toVec (x + y) i = toVec x i + toVec y i)
    (n : Nat) {x : G} (hx : U x) (i : Fin m) :
    toVec (n • x) i = (n : R) * toVec x i := by
  induction n with
  | zero =>
    rw [zero_nsmul, natCast_zero_r, zero_mul]
    exact toVec_zero hU toVec hadd i
  | succ n ih =>
    rw [succ_nsmul, hadd (n • x) x (nsmul_mem_of_subgrp hU n hx) hx i, ih,
      natCast_add_r, natCast_one_r, right_distrib, one_mul]

private lemma padic_int_dvd_of_ring_dvd {p : Nat} {R : Type} [CommRing R]
    (hR : IsPadicIntRing p R) (b : Nat) (d : Int) (t : R)
    (hd : (d : R) = ((p ^ b : Nat) : R) * t) :
    ∃ q0 : Int, d = ((p ^ b : Nat) : Int) * q0 ∧ t = (q0 : R) := by
  rcases hR with ⟨hp, htf, hnu, _, _, hunit⟩
  have hPpos : 1 ≤ p ^ b := by
    have hp1 : 1 ≤ p := by have := hp.1; omega
    exact Nat.one_le_pow b p hp1
  let P : Nat := p ^ b
  let q0 : Int := d / (P : Int)
  let r0 : Nat := (d % (P : Int)).toNat
  have hr0_lt : r0 < P := by
    have hP0 : (0 : Int) < (P : Int) := by omega
    have hmod_nonneg : 0 ≤ d % (P : Int) := Int.emod_nonneg d (by omega)
    have hmod_lt : d % (P : Int) < (P : Int) := Int.emod_lt_of_pos d hP0
    omega
  have hd_eq : d = (P : Int) * q0 + (r0 : Int) := by
    have hP0 : (0 : Int) < (P : Int) := by omega
    have hmod_nonneg : 0 ≤ d % (P : Int) := Int.emod_nonneg d (by omega)
    have hdiv : (P : Int) * q0 + d % (P : Int) = d := Int.mul_ediv_add_emod d (P : Int)
    omega
  have hr0_ring : (r0 : R) = (P : R) * (t - (q0 : R)) := by
    have h1 : (d : R) = (P : R) * (q0 : R) + (r0 : R) := by
      rw [hd_eq, intCast_add_r, intCast_mul_nat_r, intCast_natCast_r]
    have h2 : (P : R) * (q0 : R) + (r0 : R) = (P : R) * t := h1.symm.trans hd
    rw [mul_sub]
    have h3 := congrArg (fun z => -((P : R) * (q0 : R)) + z) h2
    have hlhs : -((P : R) * (q0 : R)) + ((P : R) * (q0 : R) + (r0 : R)) = (r0 : R) := by
      rw [← add_assoc, neg_add_cancel, zero_add]
    have hrhs : -((P : R) * (q0 : R)) + (P : R) * t = (P : R) * t - (P : R) * (q0 : R) := by
      rw [add_comm, ← sub_eq_add_neg]
    rw [hlhs, hrhs] at h3
    exact h3
  have hr0_zero : r0 = 0 := Classical.byContradiction fun hr0_ne => by
    have hr0_pos : 1 ≤ r0 := Nat.pos_of_ne_zero hr0_ne
    rcases factor_out_prime hp r0 hr0_pos with ⟨j, m0, hr0_fac, hgcd⟩
    have hm0_pos : 1 ≤ m0 := by
      cases m0 with
      | zero => simp at hr0_fac; omega
      | succ k => exact Nat.succ_pos k
    have hpj_le : p ^ j ≤ r0 := by
      rw [hr0_fac]
      exact Nat.le_mul_of_pos_right (p ^ j) hm0_pos
    have hjb : j < b := Classical.byContradiction fun hge => by
      have hle : b ≤ j := Nat.le_of_not_lt hge
      have hpow : p ^ b ≤ p ^ j := Nat.pow_le_pow_right (by have := hp.1; omega) hle
      omega
    have hb_eq : b = j + ((b - j - 1) + 1) := by omega
    have hP_fac : P = p ^ j * (p * p ^ (b - j - 1)) := by
      calc P = p ^ b := rfl
        _ = p ^ (j + ((b - j - 1) + 1)) := congrArg (p ^ ·) hb_eq
        _ = p ^ j * p ^ ((b - j - 1) + 1) := Nat.pow_add p j ((b - j - 1) + 1)
        _ = p ^ j * (p ^ (b - j - 1) * p) := by rw [Nat.pow_succ]
        _ = p ^ j * (p * p ^ (b - j - 1)) := by rw [Nat.mul_comm (p ^ (b - j - 1)) p]
    have hmul_eq :
        ((p ^ j : Nat) : R) *
          ((m0 : R) - ((p * p ^ (b - j - 1) : Nat) : R) * (t - (q0 : R))) = 0 := by
      rw [mul_sub, ← natCast_mul_r, ← hr0_fac, ← mul_assoc, ← natCast_mul_r, ← hP_fac, hr0_ring,
        sub_self]
    have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p (by have := hp.1; omega)
    have hm0_eq : (m0 : R) = ((p * p ^ (b - j - 1) : Nat) : R) * (t - (q0 : R)) := by
      have h0 := htf (p ^ j) hpj_pos _ hmul_eq
      have h1 := congrArg (fun z => z + ((p * p ^ (b - j - 1) : Nat) : R) * (t - (q0 : R))) h0
      simpa [sub_add_cancel, zero_add] using h1
    rcases hunit m0 hgcd with ⟨w, hw⟩
    have hcontra : (p : R) * (((p ^ (b - j - 1) : Nat) : R) * (t - (q0 : R)) * w) = 1 := by
      calc (p : R) * (((p ^ (b - j - 1) : Nat) : R) * (t - (q0 : R)) * w)
          = ((p * p ^ (b - j - 1) : Nat) : R) * (t - (q0 : R)) * w := by
            rw [natCast_mul_r, mul_assoc, mul_assoc, mul_assoc]
        _ = (m0 : R) * w := by rw [← hm0_eq]
        _ = 1 := hw
    exact hnu _ hcontra
  refine ⟨q0, ?_, ?_⟩
  · rw [hd_eq, hr0_zero, Int.natCast_zero, Int.add_zero]
  · rw [hr0_zero, natCast_zero_r] at hr0_ring
    have h0 : (P : R) * (t - (q0 : R)) = 0 := hr0_ring.symm
    have hsub := htf P hPpos (t - (q0 : R)) h0
    have h1 := congrArg (fun z => z + (q0 : R)) hsub
    simpa [sub_add_cancel, zero_add] using h1

end GroupAndRingHelpers

section FinSum

private def finSum {A : Type} [AddCommGroup A] : ∀ {m : Nat}, (Fin m → A) → A
  | 0, _ => 0
  | m + 1, f => finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨m, Nat.lt_succ_self m⟩

private lemma finSum_zero {A : Type} [AddCommGroup A] :
    ∀ {m : Nat}, finSum (fun _ : Fin m => (0 : A)) = 0
  | 0 => rfl
  | m + 1 => by simp only [finSum, finSum_zero, add_zero]

private lemma finSum_add {A : Type} [AddCommGroup A] :
    ∀ {m : Nat} (f g : Fin m → A),
      finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => (add_zero 0).symm
  | m + 1, f, g => by
      simp only [finSum]
      rw [finSum_add (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      rw [add_assoc, ← add_assoc (finSum (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩),
        add_comm (finSum (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨m, Nat.lt_succ_self m⟩),
        add_assoc (f ⟨m, Nat.lt_succ_self m⟩), ← add_assoc]

private lemma finSum_map {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (h : A → B) (hadd : ∀ x y, h (x + y) = h x + h y) :
    ∀ {m : Nat} (f : Fin m → A), h (finSum f) = finSum (fun i => h (f i))
  | 0, _ => additive_zero h hadd
  | m + 1, f => by
      simp only [finSum]
      rw [hadd, finSum_map h hadd]

end FinSum

section SubmoduleBasis

private def IsSubmod (R : Type) [CommRing R] {m : Nat} (M : (Fin m → R) → Prop) : Prop :=
  M (fun _ => 0) ∧
  (∀ u v : Fin m → R, M u → M v → M (fun i => u i + v i)) ∧
  (∀ (r : R) (u : Fin m → R), M u → M (fun i => r * u i))

private def snocZero {R : Type} [CommRing R] {m : Nat} (u : Fin m → R) : Fin (m + 1) → R :=
  fun i => if h : i.val < m then u ⟨i.val, h⟩ else 0

private lemma submodule_free_basis {p : Nat} {R : Type} [CommRing R]
    (hR : IsPadicIntRing p R) (b : Nat) :
    ∀ (m : Nat) (M : (Fin m → R) → Prop),
      IsSubmod R M →
      (∀ v : Fin m → R, M (fun i => ((p ^ b : Nat) : R) * v i)) →
      ∃ B : Fin m → (Fin m → R),
        (∀ i : Fin m, M (B i)) ∧
        (∀ v : Fin m → R, M v → ∃ c : Fin m → R,
          ∀ j : Fin m, v j = finSum (fun i => c i * B i j)) ∧
        (∀ c : Fin m → R, (∀ j : Fin m, finSum (fun i => c i * B i j) = 0) →
          c = fun _ => 0)
  | 0, _, _, _ =>
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
       fun _ _ => ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩,
       fun _ _ => funext (fun i => Fin.elim0 i)⟩
  | m + 1, M, hM, hpb => by
      rcases hR with ⟨hp, htf, hnu, hdvr, hdens, hunit⟩
      have hR' : IsPadicIntRing p R := ⟨hp, htf, hnu, hdvr, hdens, hunit⟩
      let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      let P : Nat → Prop := fun k => ∃ w : Fin (m + 1) → R, M w ∧ w last = ((p ^ k : Nat) : R)
      have hPb : P b := by
        refine ⟨fun i => ((p ^ b : Nat) : R) * (if i.val = m then 1 else 0), hpb _, ?_⟩
        simp [last]
      rcases least_nat_le P b hPb with ⟨k, _, ⟨w, hwM, hwlast⟩, hkmin⟩
      have hdiv_last : ∀ v : Fin (m + 1) → R, M v → ∃ cl : R, v last = cl * ((p ^ k : Nat) : R) := by
        intro v hvM
        by_cases h0 : v last = 0
        · exact ⟨0, by rw [h0, zero_mul]⟩
        · rcases hdvr (v last) h0 with ⟨j, u, uinv, huv, hv_eq⟩
          have hPj : P j := by
            refine ⟨fun i => uinv * v i, hM.2.2 uinv v hvM, ?_⟩
            dsimp only
            rw [hv_eq, mul_comm uinv, mul_assoc, huv, mul_one]
          have hkj : k ≤ j := Classical.byContradiction fun hlt => hkmin j (Nat.lt_of_not_ge hlt) hPj
          refine ⟨((p ^ (j - k) : Nat) : R) * u, ?_⟩
          have hj_eq : j = (j - k) + k := (Nat.sub_add_cancel hkj).symm
          have hpow : p ^ j = p ^ (j - k) * p ^ k := by
            calc p ^ j = p ^ ((j - k) + k) := congrArg (p ^ ·) hj_eq
              _ = p ^ (j - k) * p ^ k := Nat.pow_add p (j - k) k
          rw [hv_eq, hpow, natCast_mul_r]
          rw [mul_assoc, mul_comm ((p ^ k : Nat) : R) u, ← mul_assoc]
      let M0 : (Fin m → R) → Prop := fun u => M (snocZero u)
      have hM0 : IsSubmod R M0 := by
        refine ⟨?_, ?_, ?_⟩
        · have h0 : snocZero (R := R) (m := m) (fun _ => 0) = (fun _ => 0) := by
            funext i; dsimp only [snocZero]; split <;> rfl
          change M (snocZero (fun _ => 0))
          rw [h0]
          exact hM.1
        · intro u v hu hv
          have hadd : snocZero (fun i => u i + v i) = fun i => snocZero u i + snocZero v i := by
            funext i; dsimp only [snocZero]; split
            · rfl
            · exact (add_zero 0).symm
          change M (snocZero (fun i => u i + v i))
          rw [hadd]
          exact hM.2.1 _ _ hu hv
        · intro r u hu
          have hmul : snocZero (fun i => r * u i) = fun i => r * snocZero u i := by
            funext i; dsimp only [snocZero]; split
            · rfl
            · exact (mul_zero r).symm
          change M (snocZero (fun i => r * u i))
          rw [hmul]
          exact hM.2.2 r _ hu
      have hpb0 : ∀ u : Fin m → R, M0 (fun i => ((p ^ b : Nat) : R) * u i) := by
        intro u
        have hmul : snocZero (fun i => ((p ^ b : Nat) : R) * u i) =
            fun i => ((p ^ b : Nat) : R) * snocZero u i := by
          funext i; dsimp only [snocZero]; split
          · rfl
          · exact (mul_zero _).symm
        change M (snocZero (fun i => ((p ^ b : Nat) : R) * u i))
        rw [hmul]
        exact hpb (snocZero u)
      rcases submodule_free_basis hR' b m M0 hM0 hpb0 with ⟨B0, hB0M, hB0span, hB0ind⟩
      let B : Fin (m + 1) → (Fin (m + 1) → R) :=
        fun i => if h : i.val < m then snocZero (B0 ⟨i.val, h⟩) else w
      refine ⟨B, ?_, ?_, ?_⟩
      · intro i
        dsimp only [B]
        split
        · exact hB0M _
        · exact hwM
      · intro v hvM
        rcases hdiv_last v hvM with ⟨cl, hcl⟩
        let v' : Fin (m + 1) → R := fun j => v j + (-cl) * w j
        have hv'M : M v' := hM.2.1 v (fun j => (-cl) * w j) hvM (hM.2.2 (-cl) w hwM)
        have hv'last : v' last = 0 := by
          dsimp only [v']
          rw [hcl, hwlast, neg_mul, add_neg_cancel]
        let u : Fin m → R := fun j => v' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        have hsnoc_u : snocZero u = v' := by
          funext j
          dsimp only [snocZero, u]
          split
          · rfl
          · next h =>
            have hjm : j = last := Fin.ext (show j.val = m by omega)
            rw [hjm, hv'last]
        have huM0 : M0 u := by
          change M (snocZero u)
          rw [hsnoc_u]
          exact hv'M
        rcases hB0span u huM0 with ⟨c0, hc0⟩
        let c : Fin (m + 1) → R := fun i => if h : i.val < m then c0 ⟨i.val, h⟩ else cl
        refine ⟨c, ?_⟩
        intro j
        simp only [finSum]
        have hlast_c : c ⟨m, Nat.lt_succ_self m⟩ = cl := by
          dsimp only [c]; simp
        have hlast_B : B ⟨m, Nat.lt_succ_self m⟩ = w := by
          dsimp only [B]; simp
        rw [hlast_c, hlast_B]
        by_cases hj : j.val < m
        · have hsum_eq :
              finSum (fun i : Fin m =>
                c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) =
              finSum (fun i : Fin m => c0 i * B0 i ⟨j.val, hj⟩) := by
            congr 1
            funext i
            have hc_i : c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = c0 i := by
              dsimp only [c]; rw [dif_pos i.isLt]
            have hB_i : B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j = B0 i ⟨j.val, hj⟩ := by
              dsimp only [B]; rw [dif_pos i.isLt]; dsimp only [snocZero]; rw [dif_pos hj]
            rw [hc_i, hB_i]
          rw [hsum_eq, ← hc0 ⟨j.val, hj⟩]
          dsimp only [u, v']
          rw [neg_mul, add_assoc, neg_add_cancel, add_zero]
        · have hjm : j = last := Fin.ext (show j.val = m by omega)
          rw [hjm]
          have hsum_zero :
              finSum (fun i : Fin m =>
                c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last) = 0 := by
            have hfn : (fun i : Fin m =>
                c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last) =
                (fun _ => 0) := by
              funext i
              have hB_i : B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last = 0 := by
                dsimp only [B]; rw [dif_pos i.isLt]; dsimp only [snocZero, last]; simp
              rw [hB_i, mul_zero]
            rw [hfn, finSum_zero]
          rw [hsum_zero, zero_add, hwlast, hcl]
      · intro c hc
        have hlast0 : c last = 0 := by
          have h1 := hc last
          simp only [finSum] at h1
          have hsum_zero :
              finSum (fun i : Fin m =>
                c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last) = 0 := by
            have hfn : (fun i : Fin m =>
                c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last) =
                (fun _ => 0) := by
              funext i
              have hB_i : B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last = 0 := by
                dsimp only [B]; rw [dif_pos i.isLt]; dsimp only [snocZero, last]; simp
              rw [hB_i, mul_zero]
            rw [hfn, finSum_zero]
          have hB_last : B ⟨m, Nat.lt_succ_self m⟩ last = ((p ^ k : Nat) : R) := by
            dsimp only [B]; simp [hwlast]
          rw [hsum_zero, zero_add, hB_last, mul_comm] at h1
          have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p (by have := hp.1; omega)
          exact htf (p ^ k) hpk_pos (c last) h1
        have hc0_zero : (fun i : Fin m => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = fun _ => 0 := by
          apply hB0ind
          intro j
          have h1 := hc ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          simp only [finSum] at h1
          change finSum (fun i : Fin m =>
            c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ *
            B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
            c last * B last ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = 0 at h1
          rw [hlast0, zero_mul, add_zero] at h1
          have hfn : (fun i : Fin m =>
              c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ *
              B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
              (fun i : Fin m => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * B0 i j) := by
            funext i
            dsimp only [B]
            rw [dif_pos i.isLt]
            dsimp only [snocZero]
            rw [dif_pos j.isLt]
          rw [← hfn]
          exact h1
        funext i
        by_cases hi : i.val < m
        · exact congrFun hc0_zero ⟨i.val, hi⟩
        · have him : i = last := Fin.ext (show i.val = m by omega)
          rw [him, hlast0]

end SubmoduleBasis

section MainProof

private lemma isAddSubgroup_torsion {G : Type} [AddCommGroup G] :
    IsAddSubgroup (G := G) IsTorsion := by
  refine ⟨⟨1, Nat.le_refl 1, by simp⟩, ?_, ?_⟩
  · intro x y ⟨m, hm1, hmx⟩ ⟨n, hn1, hny⟩
    refine ⟨m * n, Nat.mul_le_mul hm1 hn1, ?_⟩
    rw [nsmul_add_g, Nat.mul_comm m n, mul_nsmul_g, hmx, nsmul_zero_g, zero_add,
      Nat.mul_comm n m, mul_nsmul_g, hny, nsmul_zero_g]
  · intro x ⟨n, hn1, hnx⟩
    exact ⟨n, hn1, by rw [nsmul_neg_g, hnx, neg_zero_g]⟩

private lemma inter_torsion_eq_zero {p m : Nat} {R G : Type} [CommRing R] [AddCommGroup G]
    {U : G → Prop} (hR : IsPadicIntRing p R) (hU : IsAddSubgroup U)
    (hIso : SubgroupIsoVec R U m) :
    ∀ x : G, U x → IsTorsion x → x = 0 := by
  rcases hIso with ⟨toVec, fromVec, htoAdd, _, hfromAdd, hfromTo, _⟩
  intro x hx ⟨n, hn1, hnx⟩
  have hvec0 : toVec x = fun _ => 0 := by
    funext i
    have h1 : (n : R) * toVec x i = 0 := by
      rw [← toVec_nsmul hU toVec htoAdd n hx i, hnx]
      exact toVec_zero hU toVec htoAdd i
    exact hR.2.1 n hn1 (toVec x i) h1
  rw [← hfromTo x hx, hvec0, fromVec_zero fromVec hfromAdd]

private lemma exists_inj_torsion {G : Type} [AddCommGroup G] {U : G → Prop} {N : Nat}
    (hU : IsAddSubgroup U) (hFin : HasFiniteIndex U N)
    (hInter : ∀ x : G, U x → IsTorsion x → x = 0) :
    ∃ inj : G → Fin N, ∀ x y : G, IsTorsion x → IsTorsion y → inj x = inj y → x = y := by
  rcases hFin with ⟨_, reps, hreps⟩
  let inj : G → Fin N := fun x => Classical.choose (hreps x)
  refine ⟨inj, ?_⟩
  intro x y hx hy heq
  have hxi : U (x - reps (inj x)) := Classical.choose_spec (hreps x)
  have hyi : U (y - reps (inj y)) := Classical.choose_spec (hreps y)
  rw [← heq] at hyi
  have hsubU : U (x - y) := by
    have h1 := sub_mem_of_subgrp hU hxi hyi
    have h2 : (x - reps (inj x)) - (y - reps (inj x)) = x - y := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
        add_assoc, ← add_assoc (-reps (inj x)) (reps (inj x)) (-y),
        neg_add_cancel, zero_add, ← sub_eq_add_neg]
    rw [h2] at h1
    exact h1
  have hsubT : IsTorsion (x - y) := sub_mem_of_subgrp isAddSubgroup_torsion hx hy
  have h0 : x - y = 0 := hInter (x - y) hsubU hsubT
  have h1 := congrArg (fun z => z + y) h0
  simpa [sub_add_cancel, zero_add] using h1

private lemma fact_nsmul_mem {G : Type} [AddCommGroup G] {U : G → Prop} {N : Nat}
    (hU : IsAddSubgroup U) (hFin : HasFiniteIndex U N) (x : G) :
    U (fact N • x) := by
  rcases hFin with ⟨_, reps, hreps⟩
  let idx : Fin (N + 1) → Fin N := fun k => Classical.choose (hreps (k.val • x))
  rcases pigeonhole_fin N idx with ⟨i, j, hij, heq⟩
  have hi : U (i.val • x - reps (idx i)) := Classical.choose_spec (hreps (i.val • x))
  have hj : U (j.val • x - reps (idx j)) := Classical.choose_spec (hreps (j.val • x))
  rw [← heq] at hj
  have hdiffU : U ((j.val - i.val) • x) := by
    have h1 := sub_mem_of_subgrp hU hj hi
    have h2 : (j.val • x - reps (idx i)) - (i.val • x - reps (idx i)) = j.val • x - i.val • x := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
        add_assoc, ← add_assoc (-reps (idx i)) (reps (idx i)) (-(i.val • x)),
        neg_add_cancel, zero_add, ← sub_eq_add_neg]
    rw [h2] at h1
    have h3 : j.val • x - i.val • x = (j.val - i.val) • x := by
      have hji : j.val - i.val + i.val = j.val := Nat.sub_add_cancel (Nat.le_of_lt hij)
      have hsum : (j.val - i.val) • x + i.val • x = j.val • x := by rw [← add_nsmul_g, hji]
      rw [← hsum, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    rw [h3] at h1
    exact h1
  have hk1 : 1 ≤ j.val - i.val := by omega
  have hkn : j.val - i.val ≤ N := by omega
  rcases dvd_fact hk1 hkn with ⟨c, hc⟩
  rw [hc, Nat.mul_comm, mul_nsmul_g]
  exact nsmul_mem_of_subgrp hU c hdiffU

private theorem direct_sum_decomp {p m N : Nat} {R G : Type} [CommRing R] [AddCommGroup G]
    {U : G → Prop} (hR : IsPadicIntRing p R) (hU : IsAddSubgroup U)
    (hIso : SubgroupIsoVec R U m) (hFin : HasFiniteIndex U N) :
    ∃ σ : (Fin m → R) → G,
      (∀ v w : Fin m → R, σ (fun i => v i + w i) = σ v + σ w) ∧
      (∀ v w : Fin m → R, σ v = σ w → v = w) ∧
      (∀ v : Fin m → R, IsTorsion (σ v) → v = fun _ => 0) ∧
      (∀ x : G, ∃ (v : Fin m → R) (t : G), IsTorsion t ∧ x = σ v + t) ∧
      (∀ (v1 v2 : Fin m → R) (t1 t2 : G),
        IsTorsion t1 → IsTorsion t2 → σ v1 + t1 = σ v2 + t2 → v1 = v2 ∧ t1 = t2) := by
  have hR' : IsPadicIntRing p R := hR
  rcases hR with ⟨hp, htf, _, _, hdens, hunit⟩
  rcases hIso with ⟨toVec, fromVec, htoAdd, hfromMem, hfromAdd, hfromTo, htoFrom⟩
  have hfact_pos : 1 ≤ fact N := fact_pos N
  rcases factor_out_prime hp (fact N) hfact_pos with ⟨b, q, hfact_eq, hgcd_q⟩
  rcases hunit q hgcd_q with ⟨wq, hwq⟩
  have hfact_mem : ∀ x : G, U (fact N • x) := fact_nsmul_mem hU hFin
  let ψ : G → (Fin m → R) := fun x j => wq * toVec (fact N • x) j
  have hψ_add : ∀ x y : G, ∀ j : Fin m, ψ (x + y) j = ψ x j + ψ y j := by
    intro x y j
    dsimp only [ψ]
    rw [nsmul_add_g, htoAdd (fact N • x) (fact N • y) (hfact_mem x) (hfact_mem y) j, left_distrib]
  have hψ_nsmul : ∀ (n : Nat) (x : G) (j : Fin m), ψ (n • x) j = (n : R) * ψ x j := by
    intro n x j
    induction n with
    | zero =>
      rw [zero_nsmul, natCast_zero_r, zero_mul]
      dsimp only [ψ]
      rw [nsmul_zero_g, toVec_zero hU toVec htoAdd j, mul_zero]
    | succ n ih =>
      rw [succ_nsmul, hψ_add, ih, natCast_add_r, natCast_one_r, right_distrib, one_mul]
  have hψ_neg : ∀ (x : G) (j : Fin m), ψ (-x) j = -(ψ x j) := by
    intro x j
    have h0 : ψ x j + ψ (-x) j = 0 := by
      rw [← hψ_add x (-x) j, add_neg_cancel]
      dsimp only [ψ]
      rw [nsmul_zero_g, toVec_zero hU toVec htoAdd j, mul_zero]
    have h1 := congrArg (fun z => -ψ x j + z) h0
    simpa [← add_assoc, neg_add_cancel] using h1
  have hψ_zsmulG : ∀ (a : Int) (x : G) (j : Fin m), ψ (zsmulG a x) j = (a : R) * ψ x j := by
    intro a x j
    cases a with
    | ofNat n =>
      change ψ (n • x) j = ((n : Int) : R) * ψ x j
      rw [intCast_natCast_r]
      exact hψ_nsmul n x j
    | negSucc n =>
      change ψ (-((n + 1) • x)) j = (Int.negSucc n : R) * ψ x j
      rw [hψ_neg, hψ_nsmul, intCast_negSucc_r, neg_mul]
  have hψ_on_U : ∀ u : G, U u → ∀ j : Fin m, ψ u j = ((p ^ b : Nat) : R) * toVec u j := by
    intro u hu j
    dsimp only [ψ]
    rw [toVec_nsmul hU toVec htoAdd (fact N) hu j, hfact_eq, natCast_mul_r]
    calc wq * (((p ^ b : Nat) : R) * (q : R) * toVec u j)
        = (wq * ((p ^ b : Nat) : R) * (q : R)) * toVec u j := by rw [← mul_assoc, ← mul_assoc]
      _ = (((q : R) * wq) * ((p ^ b : Nat) : R)) * toVec u j := by
          rw [mul_comm wq ((p ^ b : Nat) : R), mul_assoc ((p ^ b : Nat) : R) wq (q : R),
            mul_comm wq (q : R), mul_comm ((p ^ b : Nat) : R) ((q : R) * wq)]
      _ = ((p ^ b : Nat) : R) * toVec u j := by rw [hwq, one_mul]
  have hker_iff : ∀ x : G, (∀ j : Fin m, ψ x j = 0) ↔ IsTorsion x := by
    intro x
    constructor
    · intro h0
      refine ⟨fact N, hfact_pos, ?_⟩
      have hvec0 : toVec (fact N • x) = fun _ => 0 := by
        funext j
        have h1 : (q : R) * ψ x j = 0 := by rw [h0 j, mul_zero]
        dsimp only [ψ] at h1
        rw [← mul_assoc, hwq, one_mul] at h1
        exact h1
      rw [← hfromTo (fact N • x) (hfact_mem x), hvec0, fromVec_zero fromVec hfromAdd]
    · rintro ⟨n, hn1, hnx⟩ j
      have h1 : (n : R) * ψ x j = 0 := by
        rw [← hψ_nsmul n x j, hnx]
        dsimp only [ψ]
        rw [nsmul_zero_g, toVec_zero hU toVec htoAdd j, mul_zero]
      exact htf n hn1 (ψ x j) h1
  let H : (Fin m → R) → Prop := fun v => ∃ x : G, ψ x = v
  have hHpb : ∀ v : Fin m → R, H (fun j => ((p ^ b : Nat) : R) * v j) := by
    intro v
    refine ⟨fromVec v, ?_⟩
    funext j
    rw [hψ_on_U (fromVec v) (hfromMem v) j, htoFrom v]
  have hHsub : IsSubmod R H := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨0, ?_⟩
      funext j
      dsimp only [ψ]
      rw [nsmul_zero_g, toVec_zero hU toVec htoAdd j, mul_zero]
    · rintro u v ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, funext (fun j => hψ_add x y j)⟩
    · rintro r u ⟨x, rfl⟩
      rcases hdens r b with ⟨a, s, hr⟩
      refine ⟨zsmulG a x + fromVec (fun j => s * ψ x j), ?_⟩
      funext j
      rw [hψ_add, hψ_zsmulG, hψ_on_U (fromVec _) (hfromMem _) j, htoFrom,
        hr, right_distrib, mul_assoc]
  rcases submodule_free_basis hR' b m H hHsub hHpb with ⟨B, hBM, hBspan, hBind⟩
  have hlift_ex : ∀ i : Fin m, ∃ g' : G, ψ g' = fun j => wq * B i j := by
    intro i
    exact hHsub.2.2 wq (B i) (hBM i)
  let g' : Fin m → G := fun i => Classical.choose (hlift_ex i)
  have hg'_spec : ∀ i : Fin m, ψ (g' i) = fun j => wq * B i j :=
    fun i => Classical.choose_spec (hlift_ex i)
  let x : Fin m → G := fun i => q • g' i
  have hψ_x : ∀ (i j : Fin m), ψ (x i) j = B i j := by
    intro i j
    dsimp only [x]
    rw [hψ_nsmul, hg'_spec i, ← mul_assoc, hwq, one_mul]
  have hpb_x_mem : ∀ i : Fin m, U ((p ^ b) • x i) := by
    intro i
    dsimp only [x]
    rw [← mul_nsmul_g, ← hfact_eq]
    exact hfact_mem (g' i)
  have htoVec_pb_x : ∀ (i j : Fin m), toVec ((p ^ b) • x i) j = B i j := by
    intro i j
    have h1 : ψ (x i) j = toVec ((p ^ b) • x i) j := by
      dsimp only [ψ]
      have heq : fact N • x i = q • ((p ^ b) • x i) := by
        rw [hfact_eq, Nat.mul_comm (p ^ b) q, mul_nsmul_g]
      rw [heq, toVec_nsmul hU toVec htoAdd q (hpb_x_mem i) j, ← mul_assoc, mul_comm wq (q : R),
        hwq, one_mul]
    rw [← h1, hψ_x i j]
  let μ : R → Fin m → G := fun r i =>
    let a := Classical.choose (hdens r b)
    let s := Classical.choose (Classical.choose_spec (hdens r b))
    zsmulG a (x i) + fromVec (fun j => s * toVec ((p ^ b) • x i) j)
  have hμ_eq : ∀ (r : R) (i : Fin m) (a : Int) (s : R),
      r = (a : R) + ((p ^ b : Nat) : R) * s →
      μ r i = zsmulG a (x i) + fromVec (fun j => s * toVec ((p ^ b) • x i) j) := by
    intro r i a s hrs
    let a0 := Classical.choose (hdens r b)
    let s0 := Classical.choose (Classical.choose_spec (hdens r b))
    have h0 : r = (a0 : R) + ((p ^ b : Nat) : R) * s0 :=
      Classical.choose_spec (Classical.choose_spec (hdens r b))
    have hdiff : ((a0 - a : Int) : R) = ((p ^ b : Nat) : R) * (s - s0) := by
      have heq : (a0 : R) + ((p ^ b : Nat) : R) * s0 = (a : R) + ((p ^ b : Nat) : R) * s :=
        h0.symm.trans hrs
      rw [intCast_sub_r, mul_sub]
      have h1 := congrArg (fun z => z - (a : R) - ((p ^ b : Nat) : R) * s0) heq
      have lhs_eq :
          (a0 : R) + ((p ^ b : Nat) : R) * s0 - (a : R) - ((p ^ b : Nat) : R) * s0 =
          (a0 : R) - (a : R) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc (a0 : R),
          add_comm (((p ^ b : Nat) : R) * s0) (-(a : R)), ← add_assoc (a0 : R),
          add_assoc ((a0 : R) + -(a : R)), add_neg_cancel, add_zero]
      have rhs_eq :
          (a : R) + ((p ^ b : Nat) : R) * s - (a : R) - ((p ^ b : Nat) : R) * s0 =
          ((p ^ b : Nat) : R) * s - ((p ^ b : Nat) : R) * s0 := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_comm (a : R),
          add_assoc (((p ^ b : Nat) : R) * s), add_neg_cancel, add_zero]
      rw [lhs_eq, rhs_eq] at h1
      exact h1
    rcases padic_int_dvd_of_ring_dvd hR' b (a0 - a) (s - s0) hdiff with ⟨q0, hq0_int, hq0_ring⟩
    have hrel : zsmulG (a0 - a) (x i) =
        fromVec (fun j => (s - s0) * toVec ((p ^ b) • x i) j) := by
      calc zsmulG (a0 - a) (x i)
          = zsmulG q0 ((p ^ b) • x i) := by rw [hq0_int, zsmulG_mul_nat]
        _ = zsmulG q0 (fromVec (toVec ((p ^ b) • x i))) := by
            rw [hfromTo ((p ^ b) • x i) (hpb_x_mem i)]
        _ = fromVec (fun j => (q0 : R) * toVec ((p ^ b) • x i) j) :=
            (fromVec_zsmulG fromVec hfromAdd q0 (toVec ((p ^ b) • x i))).symm
        _ = fromVec (fun j => (s - s0) * toVec ((p ^ b) • x i) j) := by rw [hq0_ring]
    change zsmulG a0 (x i) + fromVec (fun j => s0 * toVec ((p ^ b) • x i) j) =
      zsmulG a (x i) + fromVec (fun j => s * toVec ((p ^ b) • x i) j)
    have hfrom_split :
        fromVec (fun j => (s - s0) * toVec ((p ^ b) • x i) j) +
        fromVec (fun j => s0 * toVec ((p ^ b) • x i) j) =
        fromVec (fun j => s * toVec ((p ^ b) • x i) j) := by
      rw [← hfromAdd]
      congr 1
      funext j
      rw [← right_distrib, sub_add_cancel]
    have ha0_eq : zsmulG a0 (x i) = zsmulG a (x i) + zsmulG (a0 - a) (x i) := by
      rw [← zsmulG_add_left]
      have h1 : a + (a0 - a) = a0 := by omega
      rw [h1]
    rw [ha0_eq, hrel, add_assoc, hfrom_split]
  have hμ_add : ∀ (r1 r2 : R) (i : Fin m), μ (r1 + r2) i = μ r1 i + μ r2 i := by
    intro r1 r2 i
    rcases hdens r1 b with ⟨a1, s1, hr1⟩
    rcases hdens r2 b with ⟨a2, s2, hr2⟩
    have hr12 : r1 + r2 = ((a1 + a2 : Int) : R) + ((p ^ b : Nat) : R) * (s1 + s2) := by
      rw [hr1, hr2, intCast_add_r, left_distrib]
      rw [add_assoc (a1 : R), ← add_assoc (((p ^ b : Nat) : R) * s1) (a2 : R),
        add_comm (((p ^ b : Nat) : R) * s1) (a2 : R),
        add_assoc (a2 : R), ← add_assoc (a1 : R)]
    rw [hμ_eq (r1 + r2) i (a1 + a2) (s1 + s2) hr12,
      hμ_eq r1 i a1 s1 hr1, hμ_eq r2 i a2 s2 hr2, zsmulG_add_left]
    have hfv : fromVec (fun j => (s1 + s2) * toVec ((p ^ b) • x i) j) =
        fromVec (fun j => s1 * toVec ((p ^ b) • x i) j) +
        fromVec (fun j => s2 * toVec ((p ^ b) • x i) j) := by
      rw [← hfromAdd]
      congr 1
      funext j
      rw [right_distrib]
    rw [hfv, add_assoc (zsmulG a1 (x i)), ← add_assoc (zsmulG a2 (x i)),
      add_comm (zsmulG a2 (x i)) (fromVec (fun j => s1 * toVec ((p ^ b) • x i) j)),
      add_assoc (fromVec (fun j => s1 * toVec ((p ^ b) • x i) j)),
      ← add_assoc (zsmulG a1 (x i))]
  have hψ_μ : ∀ (r : R) (i j : Fin m), ψ (μ r i) j = r * B i j := by
    intro r i j
    rcases hdens r b with ⟨a, s, hr⟩
    rw [hμ_eq r i a s hr, hψ_add, hψ_zsmulG, hψ_x i j,
      hψ_on_U (fromVec _) (hfromMem _) j, htoFrom, htoVec_pb_x i j,
      hr, right_distrib, mul_assoc]
  let σ : (Fin m → R) → G := fun v => finSum (fun i => μ (v i) i)
  have hσ_add : ∀ v w : Fin m → R, σ (fun i => v i + w i) = σ v + σ w := by
    intro v w
    dsimp only [σ]
    have hfn : (fun i => μ (v i + w i) i) = (fun i => μ (v i) i + μ (w i) i) :=
      funext (fun i => hμ_add (v i) (w i) i)
    rw [hfn, finSum_add]
  have hψ_σ : ∀ (v : Fin m → R) (j : Fin m), ψ (σ v) j = finSum (fun i => v i * B i j) := by
    intro v j
    dsimp only [σ]
    rw [finSum_map (fun z => ψ z j) (fun z1 z2 => hψ_add z1 z2 j)]
    congr 1
    funext i
    exact hψ_μ (v i) i j
  have hσ_tors : ∀ v : Fin m → R, IsTorsion (σ v) → v = fun _ => 0 := by
    intro v hv
    apply hBind v
    intro j
    rw [← hψ_σ v j]
    exact (hker_iff (σ v)).mpr hv j
  have hσ_neg : ∀ v : Fin m → R, σ (fun i => -v i) = -(σ v) := by
    intro v
    have h0 : σ v + σ (fun i => -v i) = 0 := by
      rw [← hσ_add]
      have hv0 : (fun i => v i + -v i) = (fun _ => 0) :=
        funext (fun i => add_neg_cancel (v i))
      rw [hv0]
      have hzero : σ (fun _ => 0) + σ (fun _ => 0) = σ (fun _ => 0) + 0 := by
        rw [← hσ_add]
        simp only [add_zero]
      have h1 := congrArg (fun z => -σ (fun _ => 0) + z) hzero
      simpa [← add_assoc, neg_add_cancel] using h1
    have h1 := congrArg (fun z => -σ v + z) h0
    simpa [← add_assoc, neg_add_cancel] using h1
  have hσ_inj : ∀ v w : Fin m → R, σ v = σ w → v = w := by
    intro v w hvw
    have hsub0 : σ (fun i => v i - w i) = 0 := by
      have h1 : (fun i => v i - w i) = (fun i => v i + -w i) :=
        funext (fun i => sub_eq_add_neg (v i) (w i))
      rw [h1, hσ_add, hσ_neg, hvw, add_neg_cancel]
    have hdiff0 : (fun i => v i - w i) = fun _ => 0 :=
      hσ_tors (fun i => v i - w i) ⟨1, Nat.le_refl 1, by rw [one_nsmul, hsub0]⟩
    funext i
    have hi : v i - w i = 0 := congrFun hdiff0 i
    have h1 := congrArg (fun z => z + w i) hi
    simpa [sub_add_cancel, zero_add] using h1
  refine ⟨σ, hσ_add, hσ_inj, hσ_tors, ?_, ?_⟩
  · intro y
    rcases hBspan (ψ y) ⟨y, rfl⟩ with ⟨v, hv⟩
    refine ⟨v, y - σ v, ?_, ?_⟩
    · rw [← hker_iff (y - σ v)]
      intro j
      rw [sub_eq_add_neg, hψ_add, hψ_neg, hψ_σ v j, ← hv j, add_neg_cancel]
    · rw [add_comm, sub_add_cancel]
  · intro v1 v2 t1 t2 ht1 ht2 heq
    have hdiff : σ (fun i => v1 i - v2 i) = t2 - t1 := by
      have h1 : (fun i => v1 i - v2 i) = (fun i => v1 i + -v2 i) :=
        funext (fun i => sub_eq_add_neg (v1 i) (v2 i))
      rw [h1, hσ_add, hσ_neg]
      have h2 := congrArg (fun z => z + (-σ v2) + (-t1)) heq
      have lhs_eq : σ v1 + t1 + -σ v2 + -t1 = σ v1 + -σ v2 := by
        rw [add_assoc (σ v1) t1 (-σ v2), add_comm t1 (-σ v2), ← add_assoc (σ v1),
          add_assoc (σ v1 + -σ v2), add_neg_cancel, add_zero]
      have rhs_eq : σ v2 + t2 + -σ v2 + -t1 = t2 - t1 := by
        rw [add_comm (σ v2) t2, add_assoc t2 (σ v2) (-σ v2), add_neg_cancel, add_zero,
          ← sub_eq_add_neg]
      rw [lhs_eq, rhs_eq] at h2
      exact h2
    have hv_eq : v1 = v2 := by
      have hsubT : IsTorsion (σ (fun i => v1 i - v2 i)) := by
        rw [hdiff]
        exact sub_mem_of_subgrp isAddSubgroup_torsion ht2 ht1
      have h0 := hσ_tors _ hsubT
      funext i
      have hi : v1 i - v2 i = 0 := congrFun h0 i
      have h1 := congrArg (fun z => z + v2 i) hi
      simpa [sub_add_cancel, zero_add] using h1
    refine ⟨hv_eq, ?_⟩
    rw [hv_eq] at heq
    have h1 := congrArg (fun z => -σ v2 + z) heq
    simpa [← add_assoc, neg_add_cancel] using h1

end MainProof

end OMA.S_mo_140405

theorem OMA.solution : type_of% @OMA.S_mo_140405.main := by
  intro p g d N R G _ _ U hR hU hIso hFin
  have hInter := OMA.S_mo_140405.inter_torsion_eq_zero hR hU hIso
  exact ⟨OMA.S_mo_140405.isAddSubgroup_torsion, hInter,
    OMA.S_mo_140405.exists_inj_torsion hU hFin hInter,
    OMA.S_mo_140405.direct_sum_decomp hR hU hIso hFin⟩
