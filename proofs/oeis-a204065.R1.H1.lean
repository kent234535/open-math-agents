import OMAReductions.R_oeis_a204065_R1

/-!
# Finite Verification of A204065 Reduction Step H1 (n <= 3000)

Certifies `OMA.R_oeis_a204065_R1.H1` for all `0 < n <= 3000` outside
`{1, 21, 326, 341, 626}` using:
1. A balanced binary search tree storing Pratt/Lucas primality certificates
   for all 748 primes in the closure, verified by strong induction via Lucas's
   primality theorem.
2. Chunked witness rows `(k, s)` checking `(n + k)` and `(n + k ^ 2)` against
   the certified prime tree, `s * s <= n`, and `11 ^ k < 4 ^ k * n ^ s`,
   which implies `k < Real.sqrt n * Real.log n` via `Real.exp 1 < 11 / 4`.
-/

namespace OMA.P_oeis_a204065_R1_H1

/-- Binary search tree storing primes with Lucas primality certificates. -/
inductive CertTree : Type
  | leaf : CertTree
  | node : ℕ → ℕ → List (ℕ × ℕ) → CertTree → CertTree → CertTree

/-- Structural modular exponentiation for kernel reduction. -/
def powMod (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | _ + 1, 0, m => 1 % m
  | f + 1, e + 1, m =>
      let h := powMod a f ((e + 1) / 2) m
      let s := (h * h) % m
      if (e + 1) % 2 = 0 then s else (s * a) % m

private lemma powMod_eq (a : ℕ) :
    ∀ (f e m : ℕ), e < 2 ^ f → 1 < m → powMod a f e m = a ^ e % m
  | 0, e, m, he, _ => by
      have : e = 0 := by omega
      subst this
      rfl
  | _ + 1, 0, m, _, _ => rfl
  | f + 1, e + 1, m, he, hm => by
      have hdiv_lt : (e + 1) / 2 < 2 ^ f := by
        rw [pow_succ] at he
        omega
      have ih := powMod_eq a f ((e + 1) / 2) m hdiv_lt hm
      dsimp [powMod]
      rw [ih]
      have hsq : (a ^ ((e + 1) / 2) % m * (a ^ ((e + 1) / 2) % m)) % m =
          a ^ (2 * ((e + 1) / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      split_ifs with hev
      · have h2 : 2 * ((e + 1) / 2) = e + 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)
        rw [hsq, h2]
      · have hmod : (e + 1) % 2 = 1 := by omega
        have h2 : 2 * ((e + 1) / 2) + 1 = e + 1 := by omega
        rw [hsq, Nat.mod_mul_mod, ← pow_succ, h2]

/-- Fast structural exponentiation on `ℕ` for kernel reduction. -/
def fastPow (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | f + 1, e + 1 =>
      let h := fastPow a f ((e + 1) / 2)
      if (e + 1) % 2 = 0 then h * h else h * h * a

private lemma fastPow_eq (a : ℕ) :
    ∀ (f e : ℕ), e < 2 ^ f → fastPow a f e = a ^ e
  | 0, e, he => by
      have : e = 0 := by omega
      subst this
      rfl
  | _ + 1, 0, _ => rfl
  | f + 1, e + 1, he => by
      have hdiv_lt : (e + 1) / 2 < 2 ^ f := by
        rw [pow_succ] at he
        omega
      have ih := fastPow_eq a f ((e + 1) / 2) hdiv_lt
      dsimp [fastPow]
      rw [ih]
      split_ifs with hev
      · rw [← pow_add, ← two_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)]
      · have hmod : (e + 1) % 2 = 1 := by omega
        have h2 : 2 * ((e + 1) / 2) + 1 = e + 1 := by omega
        rw [← pow_add, ← two_mul, ← pow_succ, h2]

/-- Product of prime-power factorization list. -/
def prodFacs : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: fs => q ^ e * prodFacs fs

private lemma exists_eq_of_prime_dvd_prodFacs {q : ℕ} (hq : q.Prime) :
    ∀ {facs : List (ℕ × ℕ)}, (∀ qe ∈ facs, qe.1.Prime) → q ∣ prodFacs facs →
      ∃ qe ∈ facs, qe.1 = q
  | [], _, hdvd => False.elim (hq.not_dvd_one hdvd)
  | (r, e) :: tl, hprimes, hdvd => by
      simp only [prodFacs] at hdvd
      rcases hq.dvd_mul.mp hdvd with hr | htl
      · have hr_prime : r.Prime := hprimes (r, e) (by simp)
        have hqr : q ∣ r := hq.dvd_of_dvd_pow hr
        exact ⟨(r, e), by simp, ((Nat.dvd_prime hr_prime).mp hqr).resolve_left hq.ne_one |>.symm⟩
      · obtain ⟨qe, hmem, hqe⟩ := exists_eq_of_prime_dvd_prodFacs hq
          (fun x hx => hprimes x (by simp [hx])) htl
        exact ⟨qe, by simp [hmem], hqe⟩

private lemma prime_of_lucas {p a : ℕ} {facs : List (ℕ × ℕ)}
    (hp : 2 ≤ p) (hp_lt : p < 131072)
    (hprod : prodFacs facs = p - 1)
    (hfacs : ∀ qe ∈ facs, qe.1.Prime ∧ 1 ≤ qe.2 ∧ powMod a 18 ((p - 1) / qe.1) p ≠ 1)
    (hpow1 : powMod a 18 (p - 1) p = 1) :
    p.Prime := by
  have hp1 : 1 < p := by omega
  have hpm1_lt : p - 1 < 2 ^ 18 := by omega
  have hpow1' : a ^ (p - 1) % p = 1 := by
    simpa [powMod_eq a 18 (p - 1) p hpm1_lt hp1] using hpow1
  have : NeZero p := ⟨by omega⟩
  have hzpow1 : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff (a ^ (p - 1)) 1 p).mpr
      (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hp1] using hpow1')
  have hsub : (p - 2) + 1 = p - 1 := by omega
  have hmul1 : (a : ZMod p) * (a : ZMod p) ^ (p - 2) = 1 := by
    rw [← pow_succ', hsub, hzpow1]
  let u : (ZMod p)ˣ := ⟨(a : ZMod p), (a : ZMod p) ^ (p - 2), hmul1, by rw [mul_comm, hmul1]⟩
  have hua : (u : ZMod p) = (a : ZMod p) := rfl
  have hupow1 : u ^ (p - 1) = 1 := by
    apply Units.ext
    push_cast
    exact hzpow1
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hupow1
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hpos : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    let m := (p - 1) / orderOf u
    have hm_mul : orderOf u * m = p - 1 := Nat.mul_div_cancel' hdvd
    have hm_gt : 1 < m := by nlinarith
    let q := m.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
    have hq_dvd_pm1 : q ∣ p - 1 := hq_dvd_m.trans ⟨orderOf u, by linarith⟩
    have hq_dvd_prod : q ∣ prodFacs facs := hprod.symm ▸ hq_dvd_pm1
    obtain ⟨⟨q', e'⟩, hmem, hqe⟩ :=
      exists_eq_of_prime_dvd_prodFacs hq_prime (fun x hx => (hfacs x hx).1) hq_dvd_prod
    dsimp only at hqe
    have hne1 : powMod a 18 ((p - 1) / q) p ≠ 1 := by
      rw [← hqe]
      exact (hfacs (q', e') hmem).2.2
    have hdiv_lt : (p - 1) / q < 2 ^ 18 := lt_of_le_of_lt (Nat.div_le_self _ _) hpm1_lt
    have hmod_ne1 : a ^ ((p - 1) / q) % p ≠ 1 := by
      simpa [powMod_eq a 18 ((p - 1) / q) p hdiv_lt hp1] using hne1
    have hqm : q * (m / q) = m := Nat.mul_div_cancel' hq_dvd_m
    have hdiv_eq : (p - 1) / q = orderOf u * (m / q) := by
      have hp_eq : p - 1 = q * (orderOf u * (m / q)) := by
        calc
          p - 1 = orderOf u * m := hm_mul.symm
          _ = orderOf u * (q * (m / q)) := by rw [hqm]
          _ = q * (orderOf u * (m / q)) := by ring
      rw [hp_eq, Nat.mul_div_cancel_left _ hq_prime.pos]
    have hord_dvd_div : orderOf u ∣ (p - 1) / q := ⟨m / q, hdiv_eq⟩
    have hu_div : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
    have hz_div : (a : ZMod p) ^ ((p - 1) / q) = 1 := by
      have hcast := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hu_div
      push_cast at hcast
      exact hcast
    rw [← Nat.cast_pow] at hz_div
    have hmod_eq1 : a ^ ((p - 1) / q) % p = 1 := by
      have := (ZMod.natCast_eq_natCast_iff (a ^ ((p - 1) / q)) 1 p).mp (by simpa using hz_div)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hp1] using this
    exact hmod_ne1 hmod_eq1
  have hcard : p - 1 ∣ Fintype.card (ZMod p)ˣ := hord_eq ▸ orderOf_dvd_card
  rw [ZMod.card_units_eq_totient] at hcard
  have htot_ge : p - 1 ≤ p.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hcard
  by_contra hnp
  let d := p.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ p := Nat.minFac_dvd p
  have hd_lt : d < p :=
    lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hd_prime))
  have htot_le : p.totient ≤ p - 2 := by
    rw [Nat.totient_eq_card_coprime]
    have hsub_s : (Finset.range p).filter p.Coprime ⊆ ((Finset.range p).erase 0).erase d := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr hx.1⟩⟩
      · intro hxd
        rw [hxd] at hx
        have := Nat.dvd_gcd hd_dvd (dvd_refl d)
        rw [hx.2.gcd_eq_one] at this
        exact hd_prime.not_dvd_one this
      · intro hx0
        rw [hx0] at hx
        have := hx.2
        simp at this
        omega
    calc
      ((Finset.range p).filter p.Coprime).card
          ≤ (((Finset.range p).erase 0).erase d).card := Finset.card_le_card hsub_s
      _ = ((Finset.range p).erase 0).card - 1 := by
          rw [Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨hd_prime.ne_zero, Finset.mem_range.mpr hd_lt⟩)]
      _ = (Finset.range p).card - 1 - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega))]
      _ = p - 2 := by rw [Finset.card_range]; omega
  omega

/-- Looks up `x` in a sorted `CertTree`. -/
def memCert (x : ℕ) : CertTree → Bool
  | .leaf => false
  | .node p _ _ l r =>
      if x == p then true
      else if x < p then memCert x l
      else memCert x r

/-- Checks a single node's base or Lucas primality certificate against `root`. -/
def nodeOk (root : CertTree) (p a : ℕ) (facs : List (ℕ × ℕ)) : Bool :=
  (p == 2 || p == 3 || p == 5 || p == 7) ||
    (Nat.blt 1 p && Nat.blt p 131072 && (prodFacs facs == p - 1) &&
      (powMod a 18 (p - 1) p == 1) &&
      facs.all (fun qe => Nat.blt qe.1 p && memCert qe.1 root && Nat.blt 0 qe.2 &&
        (powMod a 18 ((p - 1) / qe.1) p != 1)))

/-- Validates all nodes in a `CertTree` against `root`. -/
def allNodesOk (root : CertTree) : CertTree → Bool
  | .leaf => true
  | .node p a facs l r => nodeOk root p a facs && allNodesOk root l && allNodesOk root r

private lemma nodeOk_of_memCert {root : CertTree} :
    ∀ {t : CertTree} {x : ℕ}, allNodesOk root t = true → memCert x t = true →
      ∃ a facs, nodeOk root x a facs = true
  | .leaf, _, _, hmem => by simp [memCert] at hmem
  | .node p a facs l r, x, hall, hmem => by
      simp only [allNodesOk, Bool.and_eq_true] at hall
      simp only [memCert] at hmem
      split_ifs at hmem with heq hlt
      · exact ⟨a, facs, (beq_iff_eq.mp heq) ▸ hall.1.1⟩
      · exact nodeOk_of_memCert hall.1.2 hmem
      · exact nodeOk_of_memCert hall.2 hmem

private lemma prime_of_memCert {root : CertTree} (hall : allNodesOk root root = true) :
    ∀ x : ℕ, memCert x root = true → x.Prime := by
  intro x hx
  induction x using Nat.strong_induction_on with
  | h x ih =>
      obtain ⟨a, facs, hok⟩ := nodeOk_of_memCert hall hx
      simp only [nodeOk, Bool.or_eq_true, beq_iff_eq] at hok
      rcases hok with (((rfl | rfl) | rfl) | rfl) | hok
      · decide
      · decide
      · decide
      · decide
      · simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, bne_iff_ne, ne_eq,
          List.all_eq_true] at hok
        rcases hok with ⟨⟨⟨⟨hp2, hp_lt⟩, hprod⟩, hpow1⟩, hfacs⟩
        refine prime_of_lucas hp2 hp_lt hprod (fun qe hmem => ?_) hpow1
        have hqe := hfacs qe hmem
        exact ⟨ih qe.1 hqe.1.1.1 hqe.1.1.2, hqe.1.2, hqe.2⟩

/-- Excluded indices in `[0, 3000]`. -/
def excluded (n : ℕ) : Bool :=
  n == 0 || n == 1 || n == 21 || n == 326 || n == 341 || n == 626

/-- Checks a single `(n, (k, s))` witness row against `root`. -/
def rowOk (root : CertTree) (n k s : ℕ) : Bool :=
  excluded n ||
    (memCert (n + k) root && memCert (n + k * k) root &&
      Nat.ble (s * s) n && Nat.blt k 1024 && Nat.blt s 1024 &&
      Nat.blt (fastPow 11 10 k) (fastPow 4 10 k * fastPow n 10 s))

/-- Checks a chunk of witness rows starting at index `m`. -/
def checkChunk (root : CertTree) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (k, s) :: ks => rowOk root n k s && checkChunk root (n + 1) ks

/-- Checks all witness chunks starting at index `m`. -/
def checkChunks (root : CertTree) : ℕ → List (List (ℕ × ℕ)) → Bool
  | _, [] => true
  | m, c :: cs => checkChunk root m c && checkChunks root (m + c.length) cs

/-- Total number of rows across all chunks. -/
def totalLen : List (List (ℕ × ℕ)) → ℕ
  | [] => 0
  | c :: cs => c.length + totalLen cs

private lemma exists_rowOk_of_checkChunk {root : CertTree} :
    ∀ {m : ℕ} {ks : List (ℕ × ℕ)}, checkChunk root m ks = true →
      ∀ i < ks.length, ∃ k s : ℕ, rowOk root (m + i) k s = true
  | _, [], _, i, hi => by
      simp only [List.length_nil] at hi
      omega
  | m, (k, s) :: ks, h, 0, _ => ⟨k, s, by
      simp only [checkChunk, Bool.and_eq_true] at h
      simpa using h.1⟩
  | m, _ :: ks, h, i + 1, hi => by
      simp only [checkChunk, Bool.and_eq_true] at h
      simp only [List.length_cons] at hi
      have hi' : i < ks.length := by omega
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using exists_rowOk_of_checkChunk h.2 i hi'

private lemma exists_rowOk_of_checkChunks {root : CertTree} :
    ∀ {m : ℕ} {css : List (List (ℕ × ℕ))}, checkChunks root m css = true →
      ∀ i < totalLen css, ∃ k s : ℕ, rowOk root (m + i) k s = true
  | _, [], _, i, hi => by simp [totalLen] at hi
  | m, c :: cs, h, i, hi => by
      simp only [checkChunks, Bool.and_eq_true] at h
      simp only [totalLen] at hi
      by_cases hic : i < c.length
      · exact exists_rowOk_of_checkChunk h.1 i hic
      · have hi' : i - c.length < totalLen cs := by omega
        obtain ⟨k, s, hk⟩ := exists_rowOk_of_checkChunks h.2 (i - c.length) hi'
        refine ⟨k, s, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hic)] at hk

private lemma bound_of_nat_pow {n k s : ℕ} (hn : 2 ≤ n) (hs : s * s ≤ n)
    (hpow : 11 ^ k < 4 ^ k * n ^ s) :
    (k : ℝ) < Real.sqrt n * Real.log n := by
  have hexp1 : Real.exp 1 < (11 / 4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hpowR : (11 : ℝ) ^ k < (4 : ℝ) ^ k * (n : ℝ) ^ s := by exact_mod_cast hpow
  have hdiv : ((11 / 4 : ℝ)) ^ k < (n : ℝ) ^ s := by
    rw [div_pow]
    exact (div_lt_iff₀ h4pos).mpr (by simpa [mul_comm] using hpowR)
  have hexp_le : Real.exp (k : ℝ) ≤ ((11 / 4 : ℝ)) ^ k := by
    calc
      Real.exp (k : ℝ) = Real.exp ((k : ℕ) * (1 : ℝ)) := by rw [mul_one]
      _ = (Real.exp 1) ^ k := Real.exp_nat_mul 1 k
      _ ≤ (11 / 4 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1.le k
  have hexp_lt : Real.exp (k : ℝ) < (n : ℝ) ^ s := lt_of_le_of_lt hexp_le hdiv
  have hlog : (k : ℝ) < (s : ℝ) * Real.log n := by
    have hlt := Real.log_lt_log (Real.exp_pos (k : ℝ)) hexp_lt
    rwa [Real.log_exp, Real.log_pow] at hlt
  have hsqrt : (s : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast hs
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  exact lt_of_lt_of_le hlog (mul_le_mul_of_nonneg_right hsqrt hlog_nonneg)

/-- Balanced binary search tree of Pratt certificates for all 748 primes. -/
def certTree : CertTree :=
  (.node 2557 2 [(2, 2), (3, 2), (71, 1)] (.node 1123 2 [(2, 1), (3, 1), (11, 1), (17, 1)] (.node 491 2 [(2, 1), (5, 1), (7, 2)] (.node 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)] (.node 89 3 [(2, 3), (11, 1)] (.node 37 2 [(2, 2), (3, 2)] (.node 13 2 [(2, 2), (3, 1)] (.node 5 1 [] (.node 3 1 [] (.node 2 1 [] .leaf .leaf) .leaf) (.node 11 2 [(2, 1), (5, 1)] (.node 7 1 [] .leaf .leaf) .leaf)) (.node 23 5 [(2, 1), (11, 1)] (.node 19 2 [(2, 1), (3, 2)] (.node 17 3 [(2, 4)] .leaf .leaf) .leaf) (.node 31 3 [(2, 1), (3, 1), (5, 1)] (.node 29 2 [(2, 2), (7, 1)] .leaf .leaf) .leaf))) (.node 61 2 [(2, 2), (3, 1), (5, 1)] (.node 47 5 [(2, 1), (23, 1)] (.node 43 3 [(2, 1), (3, 1), (7, 1)] (.node 41 6 [(2, 3), (5, 1)] .leaf .leaf) .leaf) (.node 59 2 [(2, 1), (29, 1)] (.node 53 2 [(2, 2), (13, 1)] .leaf .leaf) .leaf)) (.node 73 5 [(2, 3), (3, 2)] (.node 71 7 [(2, 1), (5, 1), (7, 1)] (.node 67 2 [(2, 1), (3, 1), (11, 1)] .leaf .leaf) .leaf) (.node 83 2 [(2, 1), (41, 1)] (.node 79 3 [(2, 1), (3, 1), (13, 1)] .leaf .leaf) .leaf)))) (.node 151 6 [(2, 1), (3, 1), (5, 2)] (.node 113 3 [(2, 4), (7, 1)] (.node 103 5 [(2, 1), (3, 1), (17, 1)] (.node 101 2 [(2, 2), (5, 2)] (.node 97 5 [(2, 5), (3, 1)] .leaf .leaf) .leaf) (.node 109 6 [(2, 2), (3, 3)] (.node 107 2 [(2, 1), (53, 1)] .leaf .leaf) .leaf)) (.node 137 3 [(2, 3), (17, 1)] (.node 131 2 [(2, 1), (5, 1), (13, 1)] (.node 127 3 [(2, 1), (3, 2), (7, 1)] .leaf .leaf) .leaf) (.node 149 2 [(2, 2), (37, 1)] (.node 139 2 [(2, 1), (3, 1), (23, 1)] .leaf .leaf) .leaf))) (.node 181 2 [(2, 2), (3, 2), (5, 1)] (.node 167 5 [(2, 1), (83, 1)] (.node 163 2 [(2, 1), (3, 4)] (.node 157 5 [(2, 2), (3, 1), (13, 1)] .leaf .leaf) .leaf) (.node 179 2 [(2, 1), (89, 1)] (.node 173 2 [(2, 2), (43, 1)] .leaf .leaf) .leaf)) (.node 197 2 [(2, 2), (7, 2)] (.node 193 5 [(2, 6), (3, 1)] (.node 191 19 [(2, 1), (5, 1), (19, 1)] .leaf .leaf) .leaf) (.node 199 3 [(2, 1), (3, 2), (11, 1)] .leaf .leaf))))) (.node 353 3 [(2, 5), (11, 1)] (.node 277 5 [(2, 2), (3, 1), (23, 1)] (.node 241 7 [(2, 4), (3, 1), (5, 1)] (.node 229 6 [(2, 2), (3, 1), (19, 1)] (.node 227 2 [(2, 1), (113, 1)] (.node 223 3 [(2, 1), (3, 1), (37, 1)] .leaf .leaf) .leaf) (.node 239 7 [(2, 1), (7, 1), (17, 1)] (.node 233 3 [(2, 3), (29, 1)] .leaf .leaf) .leaf)) (.node 263 5 [(2, 1), (131, 1)] (.node 257 3 [(2, 8)] (.node 251 6 [(2, 1), (5, 3)] .leaf .leaf) .leaf) (.node 271 6 [(2, 1), (3, 3), (5, 1)] (.node 269 2 [(2, 2), (67, 1)] .leaf .leaf) .leaf))) (.node 313 10 [(2, 3), (3, 1), (13, 1)] (.node 293 2 [(2, 2), (73, 1)] (.node 283 3 [(2, 1), (3, 1), (47, 1)] (.node 281 3 [(2, 3), (5, 1), (7, 1)] .leaf .leaf) .leaf) (.node 311 17 [(2, 1), (5, 1), (31, 1)] (.node 307 5 [(2, 1), (3, 2), (17, 1)] .leaf .leaf) .leaf)) (.node 337 10 [(2, 4), (3, 1), (7, 1)] (.node 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)] (.node 317 2 [(2, 2), (79, 1)] .leaf .leaf) .leaf) (.node 349 2 [(2, 2), (3, 1), (29, 1)] (.node 347 2 [(2, 1), (173, 1)] .leaf .leaf) .leaf)))) (.node 431 7 [(2, 1), (5, 1), (43, 1)] (.node 389 2 [(2, 2), (97, 1)] (.node 373 2 [(2, 2), (3, 1), (31, 1)] (.node 367 6 [(2, 1), (3, 1), (61, 1)] (.node 359 7 [(2, 1), (179, 1)] .leaf .leaf) .leaf) (.node 383 5 [(2, 1), (191, 1)] (.node 379 2 [(2, 1), (3, 3), (7, 1)] .leaf .leaf) .leaf)) (.node 409 21 [(2, 3), (3, 1), (17, 1)] (.node 401 3 [(2, 4), (5, 2)] (.node 397 5 [(2, 2), (3, 2), (11, 1)] .leaf .leaf) .leaf) (.node 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)] (.node 419 2 [(2, 1), (11, 1), (19, 1)] .leaf .leaf) .leaf))) (.node 461 2 [(2, 2), (5, 1), (23, 1)] (.node 443 2 [(2, 1), (13, 1), (17, 1)] (.node 439 15 [(2, 1), (3, 1), (73, 1)] (.node 433 5 [(2, 4), (3, 3)] .leaf .leaf) .leaf) (.node 457 13 [(2, 3), (3, 1), (19, 1)] (.node 449 3 [(2, 6), (7, 1)] .leaf .leaf) .leaf)) (.node 479 13 [(2, 1), (239, 1)] (.node 467 2 [(2, 1), (233, 1)] (.node 463 3 [(2, 1), (3, 1), (7, 1), (11, 1)] .leaf .leaf) .leaf) (.node 487 3 [(2, 1), (3, 5)] .leaf .leaf)))))) (.node 811 3 [(2, 1), (3, 4), (5, 1)] (.node 647 5 [(2, 1), (17, 1), (19, 1)] (.node 577 5 [(2, 6), (3, 2)] (.node 541 2 [(2, 2), (3, 3), (5, 1)] (.node 509 2 [(2, 2), (127, 1)] (.node 503 5 [(2, 1), (251, 1)] (.node 499 7 [(2, 1), (3, 1), (83, 1)] .leaf .leaf) .leaf) (.node 523 2 [(2, 1), (3, 2), (29, 1)] (.node 521 3 [(2, 3), (5, 1), (13, 1)] .leaf .leaf) .leaf)) (.node 563 2 [(2, 1), (281, 1)] (.node 557 2 [(2, 2), (139, 1)] (.node 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)] .leaf .leaf) .leaf) (.node 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)] (.node 569 3 [(2, 3), (71, 1)] .leaf .leaf) .leaf))) (.node 613 2 [(2, 2), (3, 2), (17, 1)] (.node 599 7 [(2, 1), (13, 1), (23, 1)] (.node 593 3 [(2, 4), (37, 1)] (.node 587 2 [(2, 1), (293, 1)] .leaf .leaf) .leaf) (.node 607 3 [(2, 1), (3, 1), (101, 1)] (.node 601 7 [(2, 3), (3, 1), (5, 2)] .leaf .leaf) .leaf)) (.node 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)] (.node 619 2 [(2, 1), (3, 1), (103, 1)] (.node 617 3 [(2, 3), (7, 1), (11, 1)] .leaf .leaf) .leaf) (.node 643 11 [(2, 1), (3, 1), (107, 1)] (.node 641 3 [(2, 7), (5, 1)] .leaf .leaf) .leaf)))) (.node 733 6 [(2, 2), (3, 1), (61, 1)] (.node 683 5 [(2, 1), (11, 1), (31, 1)] (.node 661 2 [(2, 2), (3, 1), (5, 1), (11, 1)] (.node 659 2 [(2, 1), (7, 1), (47, 1)] (.node 653 2 [(2, 2), (163, 1)] .leaf .leaf) .leaf) (.node 677 2 [(2, 2), (13, 2)] (.node 673 5 [(2, 5), (3, 1), (7, 1)] .leaf .leaf) .leaf)) (.node 709 2 [(2, 2), (3, 1), (59, 1)] (.node 701 2 [(2, 2), (5, 2), (7, 1)] (.node 691 3 [(2, 1), (3, 1), (5, 1), (23, 1)] .leaf .leaf) .leaf) (.node 727 5 [(2, 1), (3, 1), (11, 2)] (.node 719 11 [(2, 1), (359, 1)] .leaf .leaf) .leaf))) (.node 769 11 [(2, 8), (3, 1)] (.node 751 3 [(2, 1), (3, 1), (5, 3)] (.node 743 5 [(2, 1), (7, 1), (53, 1)] (.node 739 3 [(2, 1), (3, 2), (41, 1)] .leaf .leaf) .leaf) (.node 761 6 [(2, 3), (5, 1), (19, 1)] (.node 757 2 [(2, 2), (3, 3), (7, 1)] .leaf .leaf) .leaf)) (.node 797 2 [(2, 2), (199, 1)] (.node 787 2 [(2, 1), (3, 1), (131, 1)] (.node 773 2 [(2, 2), (193, 1)] .leaf .leaf) .leaf) (.node 809 3 [(2, 3), (101, 1)] .leaf .leaf))))) (.node 977 3 [(2, 4), (61, 1)] (.node 883 2 [(2, 1), (3, 2), (7, 2)] (.node 853 2 [(2, 2), (3, 1), (71, 1)] (.node 827 2 [(2, 1), (7, 1), (59, 1)] (.node 823 3 [(2, 1), (3, 1), (137, 1)] (.node 821 2 [(2, 2), (5, 1), (41, 1)] .leaf .leaf) .leaf) (.node 839 11 [(2, 1), (419, 1)] (.node 829 2 [(2, 2), (3, 2), (23, 1)] .leaf .leaf) .leaf)) (.node 863 5 [(2, 1), (431, 1)] (.node 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)] (.node 857 3 [(2, 3), (107, 1)] .leaf .leaf) .leaf) (.node 881 3 [(2, 4), (5, 1), (11, 1)] (.node 877 2 [(2, 2), (3, 1), (73, 1)] .leaf .leaf) .leaf))) (.node 937 5 [(2, 3), (3, 2), (13, 1)] (.node 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)] (.node 907 2 [(2, 1), (3, 1), (151, 1)] (.node 887 5 [(2, 1), (443, 1)] .leaf .leaf) .leaf) (.node 929 3 [(2, 5), (29, 1)] (.node 919 7 [(2, 1), (3, 3), (17, 1)] .leaf .leaf) .leaf)) (.node 953 3 [(2, 3), (7, 1), (17, 1)] (.node 947 2 [(2, 1), (11, 1), (43, 1)] (.node 941 2 [(2, 2), (5, 1), (47, 1)] .leaf .leaf) .leaf) (.node 971 6 [(2, 1), (5, 1), (97, 1)] (.node 967 5 [(2, 1), (3, 1), (7, 1), (23, 1)] .leaf .leaf) .leaf)))) (.node 1051 7 [(2, 1), (3, 1), (5, 2), (7, 1)] (.node 1019 2 [(2, 1), (509, 1)] (.node 997 7 [(2, 2), (3, 1), (83, 1)] (.node 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)] (.node 983 5 [(2, 1), (491, 1)] .leaf .leaf) .leaf) (.node 1013 3 [(2, 2), (11, 1), (23, 1)] (.node 1009 11 [(2, 4), (3, 2), (7, 1)] .leaf .leaf) .leaf)) (.node 1033 5 [(2, 3), (3, 1), (43, 1)] (.node 1031 14 [(2, 1), (5, 1), (103, 1)] (.node 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)] .leaf .leaf) .leaf) (.node 1049 3 [(2, 3), (131, 1)] (.node 1039 3 [(2, 1), (3, 1), (173, 1)] .leaf .leaf) .leaf))) (.node 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)] (.node 1069 6 [(2, 2), (3, 1), (89, 1)] (.node 1063 3 [(2, 1), (3, 2), (59, 1)] (.node 1061 2 [(2, 2), (5, 1), (53, 1)] .leaf .leaf) .leaf) (.node 1091 2 [(2, 1), (5, 1), (109, 1)] (.node 1087 3 [(2, 1), (3, 1), (181, 1)] .leaf .leaf) .leaf)) (.node 1109 2 [(2, 2), (277, 1)] (.node 1103 5 [(2, 1), (19, 1), (29, 1)] (.node 1097 3 [(2, 3), (137, 1)] .leaf .leaf) .leaf) (.node 1117 2 [(2, 2), (3, 2), (31, 1)] .leaf .leaf))))))) (.node 1831 3 [(2, 1), (3, 1), (5, 1), (61, 1)] (.node 1483 2 [(2, 1), (3, 1), (13, 1), (19, 1)] (.node 1301 2 [(2, 2), (5, 2), (13, 1)] (.node 1223 5 [(2, 1), (13, 1), (47, 1)] (.node 1181 7 [(2, 2), (5, 1), (59, 1)] (.node 1153 5 [(2, 7), (3, 2)] (.node 1151 17 [(2, 1), (5, 2), (23, 1)] (.node 1129 11 [(2, 3), (3, 1), (47, 1)] .leaf .leaf) .leaf) (.node 1171 2 [(2, 1), (3, 2), (5, 1), (13, 1)] (.node 1163 5 [(2, 1), (7, 1), (83, 1)] .leaf .leaf) .leaf)) (.node 1201 11 [(2, 4), (3, 1), (5, 2)] (.node 1193 3 [(2, 3), (149, 1)] (.node 1187 2 [(2, 1), (593, 1)] .leaf .leaf) .leaf) (.node 1217 3 [(2, 6), (19, 1)] (.node 1213 2 [(2, 2), (3, 1), (101, 1)] .leaf .leaf) .leaf))) (.node 1277 2 [(2, 2), (11, 1), (29, 1)] (.node 1237 2 [(2, 2), (3, 1), (103, 1)] (.node 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)] (.node 1229 2 [(2, 2), (307, 1)] .leaf .leaf) .leaf) (.node 1259 2 [(2, 1), (17, 1), (37, 1)] (.node 1249 7 [(2, 5), (3, 1), (13, 1)] .leaf .leaf) .leaf)) (.node 1289 6 [(2, 3), (7, 1), (23, 1)] (.node 1283 2 [(2, 1), (641, 1)] (.node 1279 3 [(2, 1), (3, 2), (71, 1)] .leaf .leaf) .leaf) (.node 1297 10 [(2, 4), (3, 4)] (.node 1291 2 [(2, 1), (3, 1), (5, 1), (43, 1)] .leaf .leaf) .leaf)))) (.node 1423 3 [(2, 1), (3, 2), (79, 1)] (.node 1361 3 [(2, 4), (5, 1), (17, 1)] (.node 1319 13 [(2, 1), (659, 1)] (.node 1307 2 [(2, 1), (653, 1)] (.node 1303 6 [(2, 1), (3, 1), (7, 1), (31, 1)] .leaf .leaf) .leaf) (.node 1327 3 [(2, 1), (3, 1), (13, 1), (17, 1)] (.node 1321 13 [(2, 3), (3, 1), (5, 1), (11, 1)] .leaf .leaf) .leaf)) (.node 1381 2 [(2, 2), (3, 1), (5, 1), (23, 1)] (.node 1373 2 [(2, 2), (7, 3)] (.node 1367 5 [(2, 1), (683, 1)] .leaf .leaf) .leaf) (.node 1409 3 [(2, 7), (11, 1)] (.node 1399 13 [(2, 1), (3, 1), (233, 1)] .leaf .leaf) .leaf))) (.node 1451 2 [(2, 1), (5, 2), (29, 1)] (.node 1433 3 [(2, 3), (179, 1)] (.node 1429 6 [(2, 2), (3, 1), (7, 1), (17, 1)] (.node 1427 2 [(2, 1), (23, 1), (31, 1)] .leaf .leaf) .leaf) (.node 1447 3 [(2, 1), (3, 1), (241, 1)] (.node 1439 7 [(2, 1), (719, 1)] .leaf .leaf) .leaf)) (.node 1471 6 [(2, 1), (3, 1), (5, 1), (7, 2)] (.node 1459 3 [(2, 1), (3, 6)] (.node 1453 2 [(2, 2), (3, 1), (11, 2)] .leaf .leaf) .leaf) (.node 1481 3 [(2, 3), (5, 1), (37, 1)] .leaf .leaf))))) (.node 1637 2 [(2, 2), (409, 1)] (.node 1567 3 [(2, 1), (3, 3), (29, 1)] (.node 1523 2 [(2, 1), (761, 1)] (.node 1493 2 [(2, 2), (373, 1)] (.node 1489 14 [(2, 4), (3, 1), (31, 1)] (.node 1487 5 [(2, 1), (743, 1)] .leaf .leaf) .leaf) (.node 1511 11 [(2, 1), (5, 1), (151, 1)] (.node 1499 2 [(2, 1), (7, 1), (107, 1)] .leaf .leaf) .leaf)) (.node 1549 2 [(2, 2), (3, 2), (43, 1)] (.node 1543 5 [(2, 1), (3, 1), (257, 1)] (.node 1531 2 [(2, 1), (3, 2), (5, 1), (17, 1)] .leaf .leaf) .leaf) (.node 1559 19 [(2, 1), (19, 1), (41, 1)] (.node 1553 3 [(2, 4), (97, 1)] .leaf .leaf) .leaf))) (.node 1607 5 [(2, 1), (11, 1), (73, 1)] (.node 1583 5 [(2, 1), (7, 1), (113, 1)] (.node 1579 3 [(2, 1), (3, 1), (263, 1)] (.node 1571 2 [(2, 1), (5, 1), (157, 1)] .leaf .leaf) .leaf) (.node 1601 3 [(2, 6), (5, 2)] (.node 1597 11 [(2, 2), (3, 1), (7, 1), (19, 1)] .leaf .leaf) .leaf)) (.node 1619 2 [(2, 1), (809, 1)] (.node 1613 3 [(2, 2), (13, 1), (31, 1)] (.node 1609 7 [(2, 3), (3, 1), (67, 1)] .leaf .leaf) .leaf) (.node 1627 3 [(2, 1), (3, 1), (271, 1)] (.node 1621 2 [(2, 2), (3, 4), (5, 1)] .leaf .leaf) .leaf)))) (.node 1741 2 [(2, 2), (3, 1), (5, 1), (29, 1)] (.node 1697 3 [(2, 5), (53, 1)] (.node 1667 2 [(2, 1), (7, 2), (17, 1)] (.node 1663 3 [(2, 1), (3, 1), (277, 1)] (.node 1657 11 [(2, 3), (3, 2), (23, 1)] .leaf .leaf) .leaf) (.node 1693 2 [(2, 2), (3, 2), (47, 1)] (.node 1669 2 [(2, 2), (3, 1), (139, 1)] .leaf .leaf) .leaf)) (.node 1721 3 [(2, 3), (5, 1), (43, 1)] (.node 1709 3 [(2, 2), (7, 1), (61, 1)] (.node 1699 3 [(2, 1), (3, 1), (283, 1)] .leaf .leaf) .leaf) (.node 1733 2 [(2, 2), (433, 1)] (.node 1723 3 [(2, 1), (3, 1), (7, 1), (41, 1)] .leaf .leaf) .leaf))) (.node 1787 2 [(2, 1), (19, 1), (47, 1)] (.node 1759 6 [(2, 1), (3, 1), (293, 1)] (.node 1753 7 [(2, 3), (3, 1), (73, 1)] (.node 1747 2 [(2, 1), (3, 2), (97, 1)] .leaf .leaf) .leaf) (.node 1783 10 [(2, 1), (3, 4), (11, 1)] (.node 1777 5 [(2, 4), (3, 1), (37, 1)] .leaf .leaf) .leaf)) (.node 1811 6 [(2, 1), (5, 1), (181, 1)] (.node 1801 11 [(2, 3), (3, 2), (5, 2)] (.node 1789 6 [(2, 2), (3, 1), (149, 1)] .leaf .leaf) .leaf) (.node 1823 5 [(2, 1), (911, 1)] .leaf .leaf)))))) (.node 2207 5 [(2, 1), (1103, 1)] (.node 2017 5 [(2, 5), (3, 2), (7, 1)] (.node 1931 2 [(2, 1), (5, 1), (193, 1)] (.node 1877 2 [(2, 2), (7, 1), (67, 1)] (.node 1867 2 [(2, 1), (3, 1), (311, 1)] (.node 1861 2 [(2, 2), (3, 1), (5, 1), (31, 1)] (.node 1847 5 [(2, 1), (13, 1), (71, 1)] .leaf .leaf) .leaf) (.node 1873 10 [(2, 4), (3, 2), (13, 1)] (.node 1871 14 [(2, 1), (5, 1), (11, 1), (17, 1)] .leaf .leaf) .leaf)) (.node 1901 2 [(2, 2), (5, 2), (19, 1)] (.node 1889 3 [(2, 5), (59, 1)] (.node 1879 6 [(2, 1), (3, 1), (313, 1)] .leaf .leaf) .leaf) (.node 1913 3 [(2, 3), (239, 1)] (.node 1907 2 [(2, 1), (953, 1)] .leaf .leaf) .leaf))) (.node 1987 2 [(2, 1), (3, 1), (331, 1)] (.node 1951 3 [(2, 1), (3, 1), (5, 2), (13, 1)] (.node 1949 2 [(2, 2), (487, 1)] (.node 1933 5 [(2, 2), (3, 1), (7, 1), (23, 1)] .leaf .leaf) .leaf) (.node 1979 2 [(2, 1), (23, 1), (43, 1)] (.node 1973 2 [(2, 2), (17, 1), (29, 1)] .leaf .leaf) .leaf)) (.node 1999 3 [(2, 1), (3, 3), (37, 1)] (.node 1997 2 [(2, 2), (499, 1)] (.node 1993 5 [(2, 3), (3, 1), (83, 1)] .leaf .leaf) .leaf) (.node 2011 3 [(2, 1), (3, 1), (5, 1), (67, 1)] (.node 2003 5 [(2, 1), (7, 1), (11, 1), (13, 1)] .leaf .leaf) .leaf)))) (.node 2111 7 [(2, 1), (5, 1), (211, 1)] (.node 2069 2 [(2, 2), (11, 1), (47, 1)] (.node 2039 7 [(2, 1), (1019, 1)] (.node 2029 2 [(2, 2), (3, 1), (13, 2)] (.node 2027 2 [(2, 1), (1013, 1)] .leaf .leaf) .leaf) (.node 2063 5 [(2, 1), (1031, 1)] (.node 2053 2 [(2, 2), (3, 3), (19, 1)] .leaf .leaf) .leaf)) (.node 2087 5 [(2, 1), (7, 1), (149, 1)] (.node 2083 2 [(2, 1), (3, 1), (347, 1)] (.node 2081 3 [(2, 5), (5, 1), (13, 1)] .leaf .leaf) .leaf) (.node 2099 2 [(2, 1), (1049, 1)] (.node 2089 7 [(2, 3), (3, 2), (29, 1)] .leaf .leaf) .leaf))) (.node 2143 3 [(2, 1), (3, 2), (7, 1), (17, 1)] (.node 2131 2 [(2, 1), (3, 1), (5, 1), (71, 1)] (.node 2129 3 [(2, 4), (7, 1), (19, 1)] (.node 2113 5 [(2, 6), (3, 1), (11, 1)] .leaf .leaf) .leaf) (.node 2141 2 [(2, 2), (5, 1), (107, 1)] (.node 2137 10 [(2, 3), (3, 1), (89, 1)] .leaf .leaf) .leaf)) (.node 2179 7 [(2, 1), (3, 2), (11, 2)] (.node 2161 23 [(2, 4), (3, 3), (5, 1)] (.node 2153 3 [(2, 3), (269, 1)] .leaf .leaf) .leaf) (.node 2203 5 [(2, 1), (3, 1), (367, 1)] .leaf .leaf))))) (.node 2377 5 [(2, 3), (3, 3), (11, 1)] (.node 2293 2 [(2, 2), (3, 1), (191, 1)] (.node 2251 7 [(2, 1), (3, 2), (5, 3)] (.node 2237 2 [(2, 2), (13, 1), (43, 1)] (.node 2221 2 [(2, 2), (3, 1), (5, 1), (37, 1)] (.node 2213 2 [(2, 2), (7, 1), (79, 1)] .leaf .leaf) .leaf) (.node 2243 2 [(2, 1), (19, 1), (59, 1)] (.node 2239 3 [(2, 1), (3, 1), (373, 1)] .leaf .leaf) .leaf)) (.node 2273 3 [(2, 5), (71, 1)] (.node 2269 2 [(2, 2), (3, 4), (7, 1)] (.node 2267 2 [(2, 1), (11, 1), (103, 1)] .leaf .leaf) .leaf) (.node 2287 19 [(2, 1), (3, 2), (127, 1)] (.node 2281 7 [(2, 3), (3, 1), (5, 1), (19, 1)] .leaf .leaf) .leaf))) (.node 2341 7 [(2, 2), (3, 2), (5, 1), (13, 1)] (.node 2311 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)] (.node 2309 2 [(2, 2), (577, 1)] (.node 2297 5 [(2, 3), (7, 1), (41, 1)] .leaf .leaf) .leaf) (.node 2339 2 [(2, 1), (7, 1), (167, 1)] (.node 2333 2 [(2, 2), (11, 1), (53, 1)] .leaf .leaf) .leaf)) (.node 2357 2 [(2, 2), (19, 1), (31, 1)] (.node 2351 13 [(2, 1), (5, 2), (47, 1)] (.node 2347 3 [(2, 1), (3, 1), (17, 1), (23, 1)] .leaf .leaf) .leaf) (.node 2371 2 [(2, 1), (3, 1), (5, 1), (79, 1)] .leaf .leaf)))) (.node 2459 2 [(2, 1), (1229, 1)] (.node 2411 6 [(2, 1), (5, 1), (241, 1)] (.node 2389 2 [(2, 2), (3, 1), (199, 1)] (.node 2383 5 [(2, 1), (3, 1), (397, 1)] (.node 2381 3 [(2, 2), (5, 1), (7, 1), (17, 1)] .leaf .leaf) .leaf) (.node 2399 11 [(2, 1), (11, 1), (109, 1)] (.node 2393 3 [(2, 3), (13, 1), (23, 1)] .leaf .leaf) .leaf)) (.node 2437 2 [(2, 2), (3, 1), (7, 1), (29, 1)] (.node 2423 5 [(2, 1), (7, 1), (173, 1)] (.node 2417 3 [(2, 4), (151, 1)] .leaf .leaf) .leaf) (.node 2447 5 [(2, 1), (1223, 1)] (.node 2441 6 [(2, 3), (5, 1), (61, 1)] .leaf .leaf) .leaf))) (.node 2531 2 [(2, 1), (5, 1), (11, 1), (23, 1)] (.node 2477 2 [(2, 2), (619, 1)] (.node 2473 5 [(2, 3), (3, 1), (103, 1)] (.node 2467 2 [(2, 1), (3, 2), (137, 1)] .leaf .leaf) .leaf) (.node 2521 17 [(2, 3), (3, 2), (5, 1), (7, 1)] (.node 2503 3 [(2, 1), (3, 2), (139, 1)] .leaf .leaf) .leaf)) (.node 2549 2 [(2, 2), (7, 2), (13, 1)] (.node 2543 5 [(2, 1), (31, 1), (41, 1)] (.node 2539 2 [(2, 1), (3, 3), (47, 1)] .leaf .leaf) .leaf) (.node 2551 6 [(2, 1), (3, 1), (5, 2), (17, 1)] .leaf .leaf)))))))) (.node 4349 2 [(2, 2), (1087, 1)] (.node 3343 5 [(2, 1), (3, 1), (557, 1)] (.node 2917 5 [(2, 2), (3, 6)] (.node 2731 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)] (.node 2671 7 [(2, 1), (3, 1), (5, 1), (89, 1)] (.node 2621 2 [(2, 2), (5, 1), (131, 1)] (.node 2593 7 [(2, 5), (3, 4)] (.node 2591 7 [(2, 1), (5, 1), (7, 1), (37, 1)] (.node 2579 2 [(2, 1), (1289, 1)] .leaf .leaf) .leaf) (.node 2617 5 [(2, 3), (3, 1), (109, 1)] (.node 2609 3 [(2, 4), (163, 1)] .leaf .leaf) .leaf)) (.node 2657 3 [(2, 5), (83, 1)] (.node 2647 3 [(2, 1), (3, 3), (7, 2)] (.node 2633 3 [(2, 3), (7, 1), (47, 1)] .leaf .leaf) .leaf) (.node 2663 5 [(2, 1), (11, 3)] (.node 2659 2 [(2, 1), (3, 1), (443, 1)] .leaf .leaf) .leaf))) (.node 2699 2 [(2, 1), (19, 1), (71, 1)] (.node 2687 5 [(2, 1), (17, 1), (79, 1)] (.node 2683 2 [(2, 1), (3, 2), (149, 1)] (.node 2677 2 [(2, 2), (3, 1), (223, 1)] .leaf .leaf) .leaf) (.node 2693 2 [(2, 2), (673, 1)] (.node 2689 19 [(2, 7), (3, 1), (7, 1)] .leaf .leaf) .leaf)) (.node 2713 5 [(2, 3), (3, 1), (113, 1)] (.node 2711 7 [(2, 1), (5, 1), (271, 1)] (.node 2707 2 [(2, 1), (3, 1), (11, 1), (41, 1)] .leaf .leaf) .leaf) (.node 2729 3 [(2, 3), (11, 1), (31, 1)] (.node 2719 3 [(2, 1), (3, 2), (151, 1)] .leaf .leaf) .leaf)))) (.node 2833 5 [(2, 4), (3, 1), (59, 1)] (.node 2789 2 [(2, 2), (17, 1), (41, 1)] (.node 2753 3 [(2, 6), (43, 1)] (.node 2749 6 [(2, 2), (3, 1), (229, 1)] (.node 2741 2 [(2, 2), (5, 1), (137, 1)] .leaf .leaf) .leaf) (.node 2777 3 [(2, 3), (347, 1)] (.node 2767 3 [(2, 1), (3, 1), (461, 1)] .leaf .leaf) .leaf)) (.node 2801 3 [(2, 4), (5, 2), (7, 1)] (.node 2797 2 [(2, 2), (3, 1), (233, 1)] (.node 2791 6 [(2, 1), (3, 2), (5, 1), (31, 1)] .leaf .leaf) .leaf) (.node 2819 2 [(2, 1), (1409, 1)] (.node 2803 2 [(2, 1), (3, 1), (467, 1)] .leaf .leaf) .leaf))) (.node 2879 7 [(2, 1), (1439, 1)] (.node 2851 2 [(2, 1), (3, 1), (5, 2), (19, 1)] (.node 2843 2 [(2, 1), (7, 2), (29, 1)] (.node 2837 2 [(2, 2), (709, 1)] .leaf .leaf) .leaf) (.node 2861 2 [(2, 2), (5, 1), (11, 1), (13, 1)] (.node 2857 11 [(2, 3), (3, 1), (7, 1), (17, 1)] .leaf .leaf) .leaf)) (.node 2903 5 [(2, 1), (1451, 1)] (.node 2897 3 [(2, 4), (181, 1)] (.node 2887 5 [(2, 1), (3, 1), (13, 1), (37, 1)] .leaf .leaf) .leaf) (.node 2909 2 [(2, 2), (727, 1)] .leaf .leaf))))) (.node 3137 3 [(2, 6), (7, 2)] (.node 3023 5 [(2, 1), (1511, 1)] (.node 2969 3 [(2, 3), (7, 1), (53, 1)] (.node 2953 13 [(2, 3), (3, 2), (41, 1)] (.node 2939 2 [(2, 1), (13, 1), (113, 1)] (.node 2927 5 [(2, 1), (7, 1), (11, 1), (19, 1)] .leaf .leaf) .leaf) (.node 2963 2 [(2, 1), (1481, 1)] (.node 2957 2 [(2, 2), (739, 1)] .leaf .leaf) .leaf)) (.node 3001 14 [(2, 3), (3, 1), (5, 3)] (.node 2999 17 [(2, 1), (1499, 1)] (.node 2971 10 [(2, 1), (3, 3), (5, 1), (11, 1)] .leaf .leaf) .leaf) (.node 3019 2 [(2, 1), (3, 1), (503, 1)] (.node 3011 2 [(2, 1), (5, 1), (7, 1), (43, 1)] .leaf .leaf) .leaf))) (.node 3079 6 [(2, 1), (3, 4), (19, 1)] (.node 3049 11 [(2, 3), (3, 1), (127, 1)] (.node 3041 3 [(2, 5), (5, 1), (19, 1)] (.node 3037 2 [(2, 2), (3, 1), (11, 1), (23, 1)] .leaf .leaf) .leaf) (.node 3067 2 [(2, 1), (3, 1), (7, 1), (73, 1)] (.node 3061 6 [(2, 2), (3, 2), (5, 1), (17, 1)] .leaf .leaf) .leaf)) (.node 3109 6 [(2, 2), (3, 1), (7, 1), (37, 1)] (.node 3089 3 [(2, 4), (193, 1)] (.node 3083 2 [(2, 1), (23, 1), (67, 1)] .leaf .leaf) .leaf) (.node 3121 7 [(2, 4), (3, 1), (5, 1), (13, 1)] (.node 3119 7 [(2, 1), (1559, 1)] .leaf .leaf) .leaf)))) (.node 3257 3 [(2, 3), (11, 1), (37, 1)] (.node 3191 11 [(2, 1), (5, 1), (11, 1), (29, 1)] (.node 3169 7 [(2, 5), (3, 2), (11, 1)] (.node 3167 5 [(2, 1), (1583, 1)] (.node 3163 3 [(2, 1), (3, 1), (17, 1), (31, 1)] .leaf .leaf) .leaf) (.node 3187 2 [(2, 1), (3, 3), (59, 1)] (.node 3181 7 [(2, 2), (3, 1), (5, 1), (53, 1)] .leaf .leaf) .leaf)) (.node 3217 5 [(2, 4), (3, 1), (67, 1)] (.node 3209 3 [(2, 3), (401, 1)] (.node 3203 2 [(2, 1), (1601, 1)] .leaf .leaf) .leaf) (.node 3229 6 [(2, 2), (3, 1), (269, 1)] (.node 3221 10 [(2, 2), (5, 1), (7, 1), (23, 1)] .leaf .leaf) .leaf))) (.node 3313 10 [(2, 4), (3, 2), (23, 1)] (.node 3299 2 [(2, 1), (17, 1), (97, 1)] (.node 3271 3 [(2, 1), (3, 1), (5, 1), (109, 1)] (.node 3259 3 [(2, 1), (3, 2), (181, 1)] .leaf .leaf) .leaf) (.node 3307 2 [(2, 1), (3, 1), (19, 1), (29, 1)] (.node 3301 6 [(2, 2), (3, 1), (5, 2), (11, 1)] .leaf .leaf) .leaf)) (.node 3329 3 [(2, 8), (13, 1)] (.node 3323 2 [(2, 1), (11, 1), (151, 1)] (.node 3319 6 [(2, 1), (3, 1), (7, 1), (79, 1)] .leaf .leaf) .leaf) (.node 3331 3 [(2, 1), (3, 2), (5, 1), (37, 1)] .leaf .leaf)))))) (.node 3851 2 [(2, 1), (5, 2), (7, 1), (11, 1)] (.node 3583 3 [(2, 1), (3, 2), (199, 1)] (.node 3467 2 [(2, 1), (1733, 1)] (.node 3391 3 [(2, 1), (3, 1), (5, 1), (113, 1)] (.node 3371 2 [(2, 1), (5, 1), (337, 1)] (.node 3359 11 [(2, 1), (23, 1), (73, 1)] (.node 3347 2 [(2, 1), (7, 1), (239, 1)] .leaf .leaf) .leaf) (.node 3389 3 [(2, 2), (7, 1), (11, 2)] (.node 3373 5 [(2, 2), (3, 1), (281, 1)] .leaf .leaf) .leaf)) (.node 3449 3 [(2, 3), (431, 1)] (.node 3433 5 [(2, 3), (3, 1), (11, 1), (13, 1)] (.node 3413 2 [(2, 2), (853, 1)] .leaf .leaf) .leaf) (.node 3463 3 [(2, 1), (3, 1), (577, 1)] (.node 3461 2 [(2, 2), (5, 1), (173, 1)] .leaf .leaf) .leaf))) (.node 3533 2 [(2, 2), (883, 1)] (.node 3511 7 [(2, 1), (3, 3), (5, 1), (13, 1)] (.node 3491 2 [(2, 1), (5, 1), (349, 1)] (.node 3469 2 [(2, 2), (3, 1), (17, 2)] .leaf .leaf) .leaf) (.node 3529 17 [(2, 3), (3, 2), (7, 2)] (.node 3517 2 [(2, 2), (3, 1), (293, 1)] .leaf .leaf) .leaf)) (.node 3547 2 [(2, 1), (3, 2), (197, 1)] (.node 3541 7 [(2, 2), (3, 1), (5, 1), (59, 1)] (.node 3539 2 [(2, 1), (29, 1), (61, 1)] .leaf .leaf) .leaf) (.node 3581 2 [(2, 2), (5, 1), (179, 1)] (.node 3559 3 [(2, 1), (3, 1), (593, 1)] .leaf .leaf) .leaf)))) (.node 3691 2 [(2, 1), (3, 2), (5, 1), (41, 1)] (.node 3631 15 [(2, 1), (3, 1), (5, 1), (11, 2)] (.node 3613 2 [(2, 2), (3, 1), (7, 1), (43, 1)] (.node 3607 5 [(2, 1), (3, 1), (601, 1)] (.node 3593 3 [(2, 3), (449, 1)] .leaf .leaf) .leaf) (.node 3623 5 [(2, 1), (1811, 1)] (.node 3617 3 [(2, 5), (113, 1)] .leaf .leaf) .leaf)) (.node 3671 13 [(2, 1), (5, 1), (367, 1)] (.node 3643 2 [(2, 1), (3, 1), (607, 1)] (.node 3637 2 [(2, 2), (3, 2), (101, 1)] .leaf .leaf) .leaf) (.node 3677 2 [(2, 2), (919, 1)] (.node 3673 5 [(2, 3), (3, 3), (17, 1)] .leaf .leaf) .leaf))) (.node 3797 2 [(2, 2), (13, 1), (73, 1)] (.node 3767 5 [(2, 1), (7, 1), (269, 1)] (.node 3701 2 [(2, 2), (5, 2), (37, 1)] (.node 3697 5 [(2, 4), (3, 1), (7, 1), (11, 1)] .leaf .leaf) .leaf) (.node 3793 5 [(2, 4), (3, 1), (79, 1)] (.node 3779 2 [(2, 1), (1889, 1)] .leaf .leaf) .leaf)) (.node 3833 3 [(2, 3), (479, 1)] (.node 3823 3 [(2, 1), (3, 1), (7, 2), (13, 1)] (.node 3803 2 [(2, 1), (1901, 1)] .leaf .leaf) .leaf) (.node 3847 5 [(2, 1), (3, 1), (641, 1)] .leaf .leaf))))) (.node 4079 11 [(2, 1), (2039, 1)] (.node 3989 2 [(2, 2), (997, 1)] (.node 3911 13 [(2, 1), (5, 1), (17, 1), (23, 1)] (.node 3877 2 [(2, 2), (3, 1), (17, 1), (19, 1)] (.node 3863 5 [(2, 1), (1931, 1)] (.node 3853 2 [(2, 2), (3, 2), (107, 1)] .leaf .leaf) .leaf) (.node 3889 11 [(2, 4), (3, 5)] (.node 3881 13 [(2, 3), (5, 1), (97, 1)] .leaf .leaf) .leaf)) (.node 3923 2 [(2, 1), (37, 1), (53, 1)] (.node 3919 3 [(2, 1), (3, 1), (653, 1)] (.node 3917 2 [(2, 2), (11, 1), (89, 1)] .leaf .leaf) .leaf) (.node 3943 3 [(2, 1), (3, 3), (73, 1)] (.node 3929 3 [(2, 3), (491, 1)] .leaf .leaf) .leaf))) (.node 4027 3 [(2, 1), (3, 1), (11, 1), (61, 1)] (.node 4013 2 [(2, 2), (17, 1), (59, 1)] (.node 4003 2 [(2, 1), (3, 1), (23, 1), (29, 1)] (.node 4001 3 [(2, 5), (5, 3)] .leaf .leaf) .leaf) (.node 4021 2 [(2, 2), (3, 1), (5, 1), (67, 1)] (.node 4019 2 [(2, 1), (7, 2), (41, 1)] .leaf .leaf) .leaf)) (.node 4057 5 [(2, 3), (3, 1), (13, 2)] (.node 4051 10 [(2, 1), (3, 4), (5, 2)] (.node 4049 3 [(2, 4), (11, 1), (23, 1)] .leaf .leaf) .leaf) (.node 4073 3 [(2, 3), (509, 1)] .leaf .leaf)))) (.node 4243 2 [(2, 1), (3, 1), (7, 1), (101, 1)] (.node 4157 2 [(2, 2), (1039, 1)] (.node 4099 2 [(2, 1), (3, 1), (683, 1)] (.node 4093 2 [(2, 2), (3, 1), (11, 1), (31, 1)] (.node 4091 2 [(2, 1), (5, 1), (409, 1)] .leaf .leaf) .leaf) (.node 4133 2 [(2, 2), (1033, 1)] (.node 4111 12 [(2, 1), (3, 1), (5, 1), (137, 1)] .leaf .leaf) .leaf)) (.node 4217 3 [(2, 3), (17, 1), (31, 1)] (.node 4201 11 [(2, 3), (3, 1), (5, 2), (7, 1)] (.node 4159 3 [(2, 1), (3, 3), (7, 1), (11, 1)] .leaf .leaf) .leaf) (.node 4229 2 [(2, 2), (7, 1), (151, 1)] (.node 4219 2 [(2, 1), (3, 1), (19, 1), (37, 1)] .leaf .leaf) .leaf))) (.node 4283 2 [(2, 1), (2141, 1)] (.node 4261 2 [(2, 2), (3, 1), (5, 1), (71, 1)] (.node 4259 2 [(2, 1), (2129, 1)] (.node 4253 2 [(2, 2), (1063, 1)] .leaf .leaf) .leaf) (.node 4273 5 [(2, 4), (3, 1), (89, 1)] (.node 4271 7 [(2, 1), (5, 1), (7, 1), (61, 1)] .leaf .leaf) .leaf)) (.node 4337 3 [(2, 4), (271, 1)] (.node 4327 3 [(2, 1), (3, 1), (7, 1), (103, 1)] (.node 4297 5 [(2, 3), (3, 1), (179, 1)] .leaf .leaf) .leaf) (.node 4339 10 [(2, 1), (3, 2), (241, 1)] .leaf .leaf))))))) (.node 6803 2 [(2, 1), (19, 1), (179, 1)] (.node 5297 3 [(2, 4), (331, 1)] (.node 4723 2 [(2, 1), (3, 1), (787, 1)] (.node 4549 6 [(2, 2), (3, 1), (379, 1)] (.node 4447 3 [(2, 1), (3, 2), (13, 1), (19, 1)] (.node 4397 2 [(2, 2), (7, 1), (157, 1)] (.node 4391 14 [(2, 1), (5, 1), (439, 1)] (.node 4373 2 [(2, 2), (1093, 1)] .leaf .leaf) .leaf) (.node 4423 3 [(2, 1), (3, 1), (11, 1), (67, 1)] (.node 4421 3 [(2, 2), (5, 1), (13, 1), (17, 1)] .leaf .leaf) .leaf)) (.node 4519 3 [(2, 1), (3, 2), (251, 1)] (.node 4493 2 [(2, 2), (1123, 1)] (.node 4463 5 [(2, 1), (23, 1), (97, 1)] .leaf .leaf) .leaf) (.node 4547 2 [(2, 1), (2273, 1)] (.node 4523 5 [(2, 1), (7, 1), (17, 1), (19, 1)] .leaf .leaf) .leaf))) (.node 4649 3 [(2, 3), (7, 1), (83, 1)] (.node 4591 11 [(2, 1), (3, 3), (5, 1), (17, 1)] (.node 4583 5 [(2, 1), (29, 1), (79, 1)] (.node 4561 11 [(2, 4), (3, 1), (5, 1), (19, 1)] .leaf .leaf) .leaf) (.node 4637 2 [(2, 2), (19, 1), (61, 1)] (.node 4603 2 [(2, 1), (3, 1), (13, 1), (59, 1)] .leaf .leaf) .leaf)) (.node 4691 2 [(2, 1), (5, 1), (7, 1), (67, 1)] (.node 4679 11 [(2, 1), (2339, 1)] (.node 4651 3 [(2, 1), (3, 1), (5, 2), (31, 1)] .leaf .leaf) .leaf) (.node 4721 6 [(2, 4), (5, 1), (59, 1)] (.node 4703 5 [(2, 1), (2351, 1)] .leaf .leaf) .leaf)))) (.node 4999 3 [(2, 1), (3, 1), (7, 2), (17, 1)] (.node 4801 7 [(2, 6), (3, 1), (5, 2)] (.node 4787 2 [(2, 1), (2393, 1)] (.node 4759 3 [(2, 1), (3, 1), (13, 1), (61, 1)] (.node 4733 5 [(2, 2), (7, 1), (13, 2)] .leaf .leaf) .leaf) (.node 4799 7 [(2, 1), (2399, 1)] (.node 4793 3 [(2, 3), (599, 1)] .leaf .leaf) .leaf)) (.node 4903 3 [(2, 1), (3, 1), (19, 1), (43, 1)] (.node 4889 3 [(2, 3), (13, 1), (47, 1)] (.node 4817 3 [(2, 4), (7, 1), (43, 1)] .leaf .leaf) .leaf) (.node 4987 2 [(2, 1), (3, 2), (277, 1)] (.node 4957 2 [(2, 2), (3, 1), (7, 1), (59, 1)] .leaf .leaf) .leaf))) (.node 5153 5 [(2, 5), (7, 1), (23, 1)] (.node 5081 3 [(2, 3), (5, 1), (127, 1)] (.node 5021 3 [(2, 2), (5, 1), (251, 1)] (.node 5003 2 [(2, 1), (41, 1), (61, 1)] .leaf .leaf) .leaf) (.node 5119 3 [(2, 1), (3, 1), (853, 1)] (.node 5087 5 [(2, 1), (2543, 1)] .leaf .leaf) .leaf)) (.node 5273 3 [(2, 3), (659, 1)] (.node 5237 3 [(2, 2), (7, 1), (11, 1), (17, 1)] (.node 5167 6 [(2, 1), (3, 2), (7, 1), (41, 1)] .leaf .leaf) .leaf) (.node 5281 7 [(2, 5), (3, 1), (5, 1), (11, 1)] .leaf .leaf))))) (.node 6011 2 [(2, 1), (5, 1), (601, 1)] (.node 5693 2 [(2, 2), (1423, 1)] (.node 5431 3 [(2, 1), (3, 1), (5, 1), (181, 1)] (.node 5399 7 [(2, 1), (2699, 1)] (.node 5351 11 [(2, 1), (5, 2), (107, 1)] (.node 5303 5 [(2, 1), (11, 1), (241, 1)] .leaf .leaf) .leaf) (.node 5413 5 [(2, 2), (3, 1), (11, 1), (41, 1)] (.node 5407 3 [(2, 1), (3, 1), (17, 1), (53, 1)] .leaf .leaf) .leaf)) (.node 5477 2 [(2, 2), (37, 2)] (.node 5443 2 [(2, 1), (3, 1), (907, 1)] (.node 5441 3 [(2, 6), (5, 1), (17, 1)] .leaf .leaf) .leaf) (.node 5653 5 [(2, 2), (3, 2), (157, 1)] (.node 5651 2 [(2, 1), (5, 2), (113, 1)] .leaf .leaf) .leaf))) (.node 5813 2 [(2, 2), (1453, 1)] (.node 5741 2 [(2, 2), (5, 1), (7, 1), (41, 1)] (.node 5717 2 [(2, 2), (1429, 1)] (.node 5701 2 [(2, 2), (3, 1), (5, 2), (19, 1)] .leaf .leaf) .leaf) (.node 5807 5 [(2, 1), (2903, 1)] (.node 5783 7 [(2, 1), (7, 2), (59, 1)] .leaf .leaf) .leaf)) (.node 5879 11 [(2, 1), (2939, 1)] (.node 5851 2 [(2, 1), (3, 2), (5, 2), (13, 1)] (.node 5849 3 [(2, 3), (17, 1), (43, 1)] .leaf .leaf) .leaf) (.node 5981 3 [(2, 2), (5, 1), (13, 1), (23, 1)] (.node 5903 5 [(2, 1), (13, 1), (227, 1)] .leaf .leaf) .leaf)))) (.node 6277 2 [(2, 2), (3, 1), (523, 1)] (.node 6131 2 [(2, 1), (5, 1), (613, 1)] (.node 6089 3 [(2, 3), (761, 1)] (.node 6053 2 [(2, 2), (17, 1), (89, 1)] (.node 6037 5 [(2, 2), (3, 1), (503, 1)] .leaf .leaf) .leaf) (.node 6113 3 [(2, 5), (191, 1)] (.node 6101 2 [(2, 2), (5, 2), (61, 1)] .leaf .leaf) .leaf)) (.node 6263 5 [(2, 1), (31, 1), (101, 1)] (.node 6229 2 [(2, 2), (3, 2), (173, 1)] (.node 6143 5 [(2, 1), (37, 1), (83, 1)] .leaf .leaf) .leaf) (.node 6271 11 [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)] (.node 6269 2 [(2, 2), (1567, 1)] .leaf .leaf) .leaf))) (.node 6577 5 [(2, 4), (3, 1), (137, 1)] (.node 6521 6 [(2, 3), (5, 1), (163, 1)] (.node 6389 2 [(2, 2), (1597, 1)] (.node 6323 2 [(2, 1), (29, 1), (109, 1)] .leaf .leaf) .leaf) (.node 6563 5 [(2, 1), (17, 1), (193, 1)] (.node 6551 17 [(2, 1), (5, 2), (131, 1)] .leaf .leaf) .leaf)) (.node 6737 3 [(2, 4), (421, 1)] (.node 6689 3 [(2, 5), (11, 1), (19, 1)] (.node 6653 2 [(2, 2), (1663, 1)] .leaf .leaf) .leaf) (.node 6781 2 [(2, 2), (3, 1), (5, 1), (113, 1)] .leaf .leaf)))))) (.node 11969 3 [(2, 6), (11, 1), (17, 1)] (.node 8719 3 [(2, 1), (3, 1), (1453, 1)] (.node 7841 12 [(2, 5), (5, 1), (7, 2)] (.node 7187 2 [(2, 1), (3593, 1)] (.node 7001 3 [(2, 3), (5, 3), (7, 1)] (.node 6983 5 [(2, 1), (3491, 1)] (.node 6899 2 [(2, 1), (3449, 1)] .leaf .leaf) .leaf) (.node 7151 7 [(2, 1), (5, 2), (11, 1), (13, 1)] (.node 7069 2 [(2, 2), (3, 1), (19, 1), (31, 1)] .leaf .leaf) .leaf)) (.node 7727 5 [(2, 1), (3863, 1)] (.node 7589 2 [(2, 2), (7, 1), (271, 1)] (.node 7369 7 [(2, 3), (3, 1), (307, 1)] .leaf .leaf) .leaf) (.node 7829 2 [(2, 2), (19, 1), (103, 1)] (.node 7793 3 [(2, 4), (487, 1)] .leaf .leaf) .leaf))) (.node 8291 2 [(2, 1), (5, 1), (829, 1)] (.node 8039 11 [(2, 1), (4019, 1)] (.node 7901 2 [(2, 2), (5, 2), (79, 1)] (.node 7879 3 [(2, 1), (3, 1), (13, 1), (101, 1)] .leaf .leaf) .leaf) (.node 8171 2 [(2, 1), (5, 1), (19, 1), (43, 1)] (.node 8123 2 [(2, 1), (31, 1), (131, 1)] .leaf .leaf) .leaf)) (.node 8461 6 [(2, 2), (3, 2), (5, 1), (47, 1)] (.node 8447 5 [(2, 1), (41, 1), (103, 1)] (.node 8293 2 [(2, 2), (3, 1), (691, 1)] .leaf .leaf) .leaf) (.node 8537 3 [(2, 3), (11, 1), (97, 1)] (.node 8467 2 [(2, 1), (3, 1), (17, 1), (83, 1)] .leaf .leaf) .leaf)))) (.node 10247 5 [(2, 1), (47, 1), (109, 1)] (.node 9337 5 [(2, 3), (3, 1), (389, 1)] (.node 9203 2 [(2, 1), (43, 1), (107, 1)] (.node 9029 2 [(2, 2), (37, 1), (61, 1)] (.node 8783 5 [(2, 1), (4391, 1)] .leaf .leaf) .leaf) (.node 9311 7 [(2, 1), (5, 1), (7, 2), (19, 1)] (.node 9277 5 [(2, 2), (3, 1), (773, 1)] .leaf .leaf) .leaf)) (.node 9679 3 [(2, 1), (3, 1), (1613, 1)] (.node 9629 2 [(2, 2), (29, 1), (83, 1)] (.node 9587 2 [(2, 1), (4793, 1)] .leaf .leaf) .leaf) (.node 10193 3 [(2, 4), (7, 2), (13, 1)] (.node 10037 2 [(2, 2), (13, 1), (193, 1)] .leaf .leaf) .leaf))) (.node 10853 2 [(2, 2), (2713, 1)] (.node 10513 7 [(2, 4), (3, 2), (73, 1)] (.node 10433 3 [(2, 6), (163, 1)] (.node 10391 19 [(2, 1), (5, 1), (1039, 1)] .leaf .leaf) .leaf) (.node 10847 5 [(2, 1), (11, 1), (17, 1), (29, 1)] (.node 10601 3 [(2, 3), (5, 2), (53, 1)] .leaf .leaf) .leaf)) (.node 11677 2 [(2, 2), (3, 1), (7, 1), (139, 1)] (.node 11393 3 [(2, 7), (89, 1)] (.node 11353 7 [(2, 3), (3, 1), (11, 1), (43, 1)] .leaf .leaf) .leaf) (.node 11887 3 [(2, 1), (3, 1), (7, 1), (283, 1)] .leaf .leaf))))) (.node 16937 3 [(2, 3), (29, 1), (73, 1)] (.node 14831 11 [(2, 1), (5, 1), (1483, 1)] (.node 13451 2 [(2, 1), (5, 2), (269, 1)] (.node 12743 5 [(2, 1), (23, 1), (277, 1)] (.node 12697 7 [(2, 3), (3, 1), (23, 2)] (.node 12071 11 [(2, 1), (5, 1), (17, 1), (71, 1)] .leaf .leaf) .leaf) (.node 13331 2 [(2, 1), (5, 1), (31, 1), (43, 1)] (.node 13187 2 [(2, 1), (19, 1), (347, 1)] .leaf .leaf) .leaf)) (.node 13781 7 [(2, 2), (5, 1), (13, 1), (53, 1)] (.node 13591 3 [(2, 1), (3, 2), (5, 1), (151, 1)] (.node 13499 6 [(2, 1), (17, 1), (397, 1)] .leaf .leaf) .leaf) (.node 14557 2 [(2, 2), (3, 1), (1213, 1)] (.node 14081 3 [(2, 8), (5, 1), (11, 1)] .leaf .leaf) .leaf))) (.node 16193 5 [(2, 6), (11, 1), (23, 1)] (.node 15641 3 [(2, 3), (5, 1), (17, 1), (23, 1)] (.node 15173 2 [(2, 2), (3793, 1)] (.node 14851 2 [(2, 1), (3, 3), (5, 2), (11, 1)] .leaf .leaf) .leaf) (.node 15923 2 [(2, 1), (19, 1), (419, 1)] (.node 15731 2 [(2, 1), (5, 1), (11, 2), (13, 1)] .leaf .leaf) .leaf)) (.node 16519 3 [(2, 1), (3, 1), (2753, 1)] (.node 16421 2 [(2, 2), (5, 1), (821, 1)] (.node 16267 3 [(2, 1), (3, 1), (2711, 1)] .leaf .leaf) .leaf) (.node 16871 17 [(2, 1), (5, 1), (7, 1), (241, 1)] .leaf .leaf)))) (.node 27241 17 [(2, 3), (3, 1), (5, 1), (227, 1)] (.node 20549 2 [(2, 2), (11, 1), (467, 1)] (.node 18731 2 [(2, 1), (5, 1), (1873, 1)] (.node 17657 3 [(2, 3), (2207, 1)] (.node 17207 5 [(2, 1), (7, 1), (1229, 1)] .leaf .leaf) .leaf) (.node 19463 5 [(2, 1), (37, 1), (263, 1)] (.node 19163 2 [(2, 1), (11, 1), (13, 1), (67, 1)] .leaf .leaf) .leaf)) (.node 22037 2 [(2, 2), (7, 1), (787, 1)] (.node 21977 3 [(2, 3), (41, 1), (67, 1)] (.node 21107 2 [(2, 1), (61, 1), (173, 1)] .leaf .leaf) .leaf) (.node 23189 2 [(2, 2), (11, 1), (17, 1), (31, 1)] (.node 22679 13 [(2, 1), (17, 1), (23, 1), (29, 1)] .leaf .leaf) .leaf))) (.node 33161 3 [(2, 3), (5, 1), (829, 1)] (.node 30347 2 [(2, 1), (15173, 1)] (.node 30071 13 [(2, 1), (5, 1), (31, 1), (97, 1)] (.node 28351 6 [(2, 1), (3, 4), (5, 2), (7, 1)] .leaf .leaf) .leaf) (.node 31847 5 [(2, 1), (15923, 1)] (.node 31727 5 [(2, 1), (29, 1), (547, 1)] .leaf .leaf) .leaf)) (.node 56087 5 [(2, 1), (29, 1), (967, 1)] (.node 53591 13 [(2, 1), (5, 1), (23, 1), (233, 1)] (.node 33457 10 [(2, 4), (3, 1), (17, 1), (41, 1)] .leaf .leaf) .leaf) (.node 67961 3 [(2, 3), (5, 1), (1699, 1)] .leaf .leaf)))))))))

/-- Chunked witness list of length 3001 covering `0 <= n <= 3000`. -/
def witnessChunks : List (List (ℕ × ℕ)) :=
[
  [(0, 0), (0, 0), (0, 1), (0, 1), (1, 2), (0, 2), (1, 2), (0, 2), (3, 2), (2, 3), (1, 3), (0, 3), (1, 3), (0, 3), (3, 3), (2, 3), (1, 4), (0, 4), (1, 4), (0, 4), (3, 4), (0, 0), (1, 4), (0, 4), (7, 4), (4, 5), (15, 5), (2, 5), (1, 5), (0, 5), (1, 5), (0, 5), (9, 5), (8, 5), (3, 5), (6, 5), (1, 6), (0, 6), (3, 6), (2, 6), (1, 6), (0, 6), (1, 6), (0, 6), (3, 6), (8, 6), (1, 6), (0, 6), (5, 6), (10, 7)],
  [(3, 7), (10, 7), (1, 7), (0, 7), (5, 7), (4, 7), (15, 7), (2, 7), (1, 7), (0, 7), (1, 7), (0, 7), (21, 7), (4, 7), (3, 8), (6, 8), (1, 8), (0, 8), (15, 8), (2, 8), (1, 8), (0, 8), (1, 8), (0, 8), (33, 8), (8, 8), (25, 8), (6, 8), (1, 8), (0, 8), (3, 8), (16, 9), (1, 9), (0, 9), (5, 9), (4, 9), (15, 9), (14, 9), (1, 9), (0, 9), (7, 9), (6, 9), (9, 9), (4, 9), (3, 9), (6, 9), (1, 9), (0, 9), (3, 9), (2, 9)],
  [(1, 10), (0, 10), (1, 10), (0, 10), (3, 10), (2, 10), (1, 10), (0, 10), (1, 10), (0, 10), (27, 10), (16, 10), (1, 10), (0, 10), (13, 10), (22, 10), (21, 10), (14, 10), (9, 10), (12, 10), (11, 10), (6, 11), (15, 11), (4, 11), (7, 11), (12, 11), (1, 11), (0, 11), (3, 11), (8, 11), (1, 11), (0, 11), (5, 11), (4, 11), (15, 11), (2, 11), (1, 11), (0, 11), (1, 11), (0, 11), (33, 11), (10, 11), (7, 11), (6, 11), (7, 12), (6, 12), (21, 12), (2, 12), (1, 12), (0, 12)],
  [(1, 12), (0, 12), (21, 12), (14, 12), (3, 12), (18, 12), (1, 12), (0, 12), (9, 12), (8, 12), (19, 12), (6, 12), (1, 12), (0, 12), (3, 12), (8, 12), (1, 12), (0, 12), (5, 12), (10, 13), (3, 13), (10, 13), (1, 13), (0, 13), (5, 13), (4, 13), (15, 13), (2, 13), (1, 13), (0, 13), (1, 13), (0, 13), (9, 13), (10, 13), (7, 13), (42, 13), (5, 13), (6, 13), (3, 13), (2, 13), (1, 13), (0, 13), (1, 13), (0, 13), (33, 13), (2, 13), (1, 14), (0, 14), (1, 14), (0, 14)],
  [(27, 14), (26, 14), (9, 14), (30, 14), (23, 14), (6, 14), (21, 14), (4, 14), (15, 14), (30, 14), (1, 14), (0, 14), (21, 14), (10, 14), (13, 14), (12, 14), (11, 14), (10, 14), (15, 14), (8, 14), (3, 14), (6, 14), (1, 14), (0, 14), (3, 14), (2, 15), (1, 15), (0, 15), (1, 15), (0, 15), (3, 15), (10, 15), (1, 15), (0, 15), (7, 15), (4, 15), (15, 15), (2, 15), (1, 15), (0, 15), (1, 15), (0, 15), (15, 15), (8, 15), (7, 15), (6, 15), (5, 15), (4, 15), (3, 15), (8, 15)],
  [(1, 15), (0, 15), (5, 15), (4, 15), (3, 15), (22, 15), (1, 16), (0, 16), (5, 16), (10, 16), (3, 16), (20, 16), (1, 16), (0, 16), (7, 16), (4, 16), (15, 16), (2, 16), (1, 16), (0, 16), (1, 16), (0, 16), (9, 16), (8, 16), (3, 16), (6, 16), (1, 16), (0, 16), (15, 16), (2, 16), (1, 16), (0, 16), (1, 16), (0, 16), (27, 16), (8, 16), (21, 16), (24, 16), (5, 16), (18, 17), (27, 17), (16, 17), (1, 17), (0, 17), (13, 17), (12, 17), (15, 17), (10, 17), (9, 17), (12, 17)],
  [(7, 17), (6, 17), (9, 17), (8, 17), (3, 17), (12, 17), (1, 17), (0, 17), (3, 17), (2, 17), (1, 17), (0, 17), (1, 17), (0, 17), (45, 17), (16, 17), (1, 17), (0, 17), (13, 17), (12, 17), (27, 17), (10, 17), (15, 17), (30, 17), (7, 18), (22, 18), (0, 0), (20, 18), (3, 18), (18, 18), (1, 18), (0, 18), (15, 18), (4, 18), (13, 18), (12, 18), (1, 18), (0, 18), (9, 18), (10, 18), (7, 18), (0, 0), (5, 18), (4, 18), (3, 18), (2, 18), (1, 18), (0, 18), (1, 18), (0, 18)],
  [(3, 18), (16, 18), (1, 18), (0, 18), (5, 18), (12, 18), (45, 18), (10, 18), (1, 18), (0, 18), (7, 18), (6, 19), (27, 19), (4, 19), (3, 19), (24, 19), (1, 19), (0, 19), (15, 19), (20, 19), (3, 19), (96, 19), (1, 19), (0, 19), (15, 19), (8, 19), (111, 19), (12, 19), (1, 19), (0, 19), (3, 19), (80, 19), (1, 19), (0, 19), (5, 19), (4, 19), (45, 19), (10, 19), (1, 19), (0, 19), (7, 19), (10, 19), (39, 19), (4, 19), (7, 19), (6, 19), (1, 19), (0, 19), (21, 19), (10, 19)],
  [(1, 20), (0, 20), (17, 20), (6, 20), (63, 20), (4, 20), (15, 20), (24, 20), (1, 20), (0, 20), (9, 20), (20, 20), (7, 20), (6, 20), (5, 20), (4, 20), (15, 20), (2, 20), (1, 20), (0, 20), (1, 20), (0, 20), (9, 20), (8, 20), (25, 20), (6, 20), (65, 20), (4, 20), (15, 20), (2, 20), (1, 20), (0, 20), (1, 20), (0, 20), (15, 20), (8, 20), (21, 20), (24, 20), (1, 20), (0, 20), (3, 20), (26, 21), (1, 21), (0, 21), (13, 21), (4, 21), (21, 21), (10, 21), (1, 21), (0, 21)],
  [(7, 21), (6, 21), (15, 21), (26, 21), (3, 21), (6, 21), (1, 21), (0, 21), (3, 21), (2, 21), (1, 21), (0, 21), (1, 21), (0, 21), (27, 21), (14, 21), (1, 21), (0, 21), (19, 21), (10, 21), (21, 21), (16, 21), (7, 21), (6, 21), (5, 21), (4, 21), (15, 21), (10, 21), (1, 21), (0, 21), (11, 21), (40, 21), (9, 21), (4, 21), (15, 22), (6, 22), (1, 22), (0, 22), (21, 22), (58, 22), (1, 22), (0, 22), (7, 22), (10, 22), (15, 22), (14, 22), (45, 22), (12, 22), (1, 22), (0, 22)],
  [(3, 22), (46, 22), (1, 22), (0, 22), (37, 22), (4, 22), (135, 22), (34, 22), (1, 22), (0, 22), (11, 22), (60, 22), (9, 22), (8, 22), (7, 22), (48, 22), (5, 22), (24, 22), (39, 22), (2, 22), (1, 22), (0, 22), (1, 22), (0, 22), (33, 22), (22, 22), (15, 22), (30, 22), (35, 22), (12, 23), (27, 23), (10, 23), (9, 23), (24, 23), (23, 23), (6, 23), (21, 23), (20, 23), (3, 23), (18, 23), (1, 23), (0, 23), (21, 23), (14, 23), (43, 23), (42, 23), (1, 23), (0, 23), (15, 23), (8, 23)],
  [(7, 23), (6, 23), (5, 23), (4, 23), (3, 23), (8, 23), (1, 23), (0, 23), (13, 23), (10, 23), (3, 23), (10, 23), (1, 23), (0, 23), (7, 23), (6, 23), (51, 23), (2, 23), (1, 23), (0, 23), (1, 23), (0, 23), (15, 23), (14, 23), (13, 23), (12, 23), (1, 24), (0, 24), (9, 24), (8, 24), (19, 24), (6, 24), (5, 24), (4, 24), (3, 24), (22, 24), (1, 24), (0, 24), (5, 24), (12, 24), (3, 24), (10, 24), (1, 24), (0, 24), (5, 24), (6, 24), (45, 24), (2, 24), (1, 24), (0, 24)],
  [(1, 24), (0, 24), (15, 24), (4, 24), (3, 24), (36, 24), (1, 24), (0, 24), (33, 24), (8, 24), (3, 24), (6, 24), (1, 24), (0, 24), (63, 24), (2, 24), (1, 24), (0, 24), (1, 24), (0, 24), (21, 24), (20, 24), (19, 24), (18, 24), (7, 24), (6, 25), (0, 0), (4, 25), (13, 25), (12, 25), (1, 25), (0, 25), (15, 25), (10, 25), (7, 25), (42, 25), (5, 25), (4, 25), (3, 25), (2, 25), (1, 25), (0, 25), (1, 25), (0, 25), (3, 25), (8, 25), (1, 25), (0, 25), (5, 25), (28, 25)],
  [(3, 25), (10, 25), (1, 25), (0, 25), (85, 25), (6, 25), (21, 25), (2, 25), (1, 25), (0, 25), (1, 25), (0, 25), (15, 25), (14, 25), (45, 25), (12, 25), (11, 25), (34, 25), (141, 25), (8, 25), (7, 25), (30, 25), (1, 25), (0, 25), (3, 25), (8, 25), (1, 26), (0, 26), (49, 26), (12, 26), (63, 26), (46, 26), (1, 26), (0, 26), (7, 26), (16, 26), (15, 26), (14, 26), (13, 26), (150, 26), (1, 26), (0, 26), (9, 26), (8, 26), (7, 26), (48, 26), (31, 26), (22, 26), (75, 26), (28, 26)],
  [(1, 26), (0, 26), (7, 26), (6, 26), (15, 26), (28, 26), (45, 26), (36, 26), (1, 26), (0, 26), (63, 26), (16, 26), (7, 26), (30, 26), (5, 26), (12, 26), (45, 26), (22, 26), (1, 26), (0, 26), (7, 26), (6, 26), (21, 26), (4, 26), (3, 26), (18, 26), (1, 26), (0, 26), (15, 26), (10, 27), (3, 27), (66, 27), (1, 27), (0, 27), (63, 27), (4, 27), (25, 27), (6, 27), (1, 27), (0, 27), (21, 27), (16, 27), (1, 27), (0, 27), (17, 27), (24, 27), (15, 27), (22, 27), (3, 27), (60, 27)],
  [(1, 27), (0, 27), (21, 27), (4, 27), (55, 27), (54, 27), (1, 27), (0, 27), (15, 27), (10, 27), (1, 27), (0, 27), (7, 27), (10, 27), (45, 27), (8, 27), (45, 27), (30, 27), (1, 27), (0, 27), (27, 27), (26, 27), (1, 27), (0, 27), (23, 27), (12, 27), (21, 27), (10, 27), (9, 27), (18, 27), (7, 27), (40, 27), (27, 27), (26, 27), (13, 28), (12, 28), (1, 28), (0, 28), (21, 28), (8, 28), (7, 28), (6, 28), (19, 28), (4, 28), (15, 28), (14, 28), (1, 28), (0, 28), (11, 28), (22, 28)],
  [(9, 28), (20, 28), (9, 28), (6, 28), (5, 28), (4, 28), (15, 28), (2, 28), (1, 28), (0, 28), (1, 28), (0, 28), (45, 28), (8, 28), (7, 28), (42, 28), (11, 28), (6, 28), (3, 28), (2, 28), (1, 28), (0, 28), (1, 28), (0, 28), (15, 28), (2, 28), (1, 28), (0, 28), (1, 28), (0, 28), (9, 28), (50, 28), (7, 28), (24, 28), (5, 28), (22, 28), (21, 28), (16, 28), (1, 28), (0, 28), (13, 28), (16, 29), (21, 29), (14, 29), (13, 29), (36, 29), (11, 29), (6, 29), (9, 29), (32, 29)],
  [(3, 29), (6, 29), (1, 29), (0, 29), (3, 29), (2, 29), (1, 29), (0, 29), (1, 29), (0, 29), (21, 29), (16, 29), (1, 29), (0, 29), (13, 29), (12, 29), (15, 29), (10, 29), (15, 29), (12, 29), (7, 29), (6, 29), (9, 29), (8, 29), (3, 29), (6, 29), (1, 29), (0, 29), (3, 29), (2, 29), (1, 29), (0, 29), (1, 29), (0, 29), (27, 29), (56, 29), (1, 29), (0, 29), (19, 29), (18, 29), (39, 29), (20, 29), (15, 29), (18, 29), (13, 29), (12, 29), (75, 29), (10, 29), (49, 29), (42, 29)],
  [(11, 30), (6, 30), (9, 30), (4, 30), (7, 30), (6, 30), (1, 30), (0, 30), (33, 30), (10, 30), (1, 30), (0, 30), (17, 30), (24, 30), (33, 30), (22, 30), (31, 30), (12, 30), (1, 30), (0, 30), (21, 30), (20, 30), (7, 30), (24, 30), (13, 30), (4, 30), (15, 30), (14, 30), (1, 30), (0, 30), (11, 30), (6, 30), (9, 30), (8, 30), (7, 30), (6, 30), (1, 30), (0, 30), (3, 30), (28, 30), (1, 30), (0, 30), (5, 30), (34, 30), (3, 30), (8, 30), (1, 30), (0, 30), (29, 30), (22, 30)],
  [(33, 30), (26, 30), (1, 30), (0, 30), (13, 30), (22, 30), (15, 30), (14, 30), (9, 30), (12, 30), (7, 30), (6, 31), (15, 31), (28, 31), (7, 31), (12, 31), (1, 31), (0, 31), (3, 31), (8, 31), (1, 31), (0, 31), (5, 31), (18, 31), (3, 31), (8, 31), (1, 31), (0, 31), (35, 31), (12, 31), (33, 31), (16, 31), (1, 31), (0, 31), (7, 31), (6, 31), (45, 31), (10, 31), (3, 31), (30, 31), (1, 31), (0, 31), (21, 31), (4, 31), (25, 31), (18, 31), (1, 31), (0, 31), (15, 31), (20, 31)],
  [(19, 31), (30, 31), (7, 31), (6, 31), (15, 31), (4, 31), (15, 31), (12, 31), (1, 31), (0, 31), (3, 31), (50, 31), (1, 31), (0, 31), (5, 31), (4, 31), (45, 31), (2, 31), (1, 31), (0, 31), (1, 31), (0, 31), (9, 31), (8, 31), (15, 32), (6, 32), (5, 32), (6, 32), (75, 32), (2, 32), (1, 32), (0, 32), (1, 32), (0, 32), (15, 32), (4, 32), (51, 32), (12, 32), (1, 32), (0, 32), (21, 32), (50, 32), (7, 32), (18, 32), (5, 32), (4, 32), (105, 32), (2, 32), (1, 32), (0, 32)],
  [(1, 32), (0, 32), (99, 32), (8, 32), (7, 32), (6, 32), (31, 32), (6, 32), (39, 32), (2, 32), (1, 32), (0, 32), (1, 32), (0, 32), (33, 32), (22, 32), (31, 32), (84, 32), (1, 32), (0, 32), (21, 32), (16, 32), (15, 32), (30, 32), (55, 32), (18, 32), (15, 32), (26, 32), (15, 32), (12, 32), (7, 32), (6, 32), (9, 32), (14, 32), (3, 32), (12, 32), (1, 32), (0, 32), (3, 32), (2, 33), (1, 33), (0, 33), (1, 33), (0, 33), (3, 33), (14, 33), (1, 33), (0, 33), (5, 33), (18, 33)],
  [(3, 33), (116, 33), (1, 33), (0, 33), (5, 33), (12, 33), (171, 33), (56, 33), (1, 33), (0, 33), (13, 33), (40, 33), (39, 33), (4, 33), (3, 33), (36, 33), (1, 33), (0, 33), (33, 33), (32, 33), (3, 33), (60, 33), (1, 33), (0, 33), (57, 33), (26, 33), (165, 33), (36, 33), (1, 33), (0, 33), (21, 33), (20, 33), (19, 33), (54, 33), (17, 33), (18, 33), (15, 33), (34, 33), (13, 33), (12, 33), (23, 33), (40, 33), (9, 33), (20, 33), (7, 33), (6, 33), (5, 33), (4, 33), (15, 33), (2, 33)],
  [(1, 33), (0, 33), (1, 33), (0, 33), (33, 33), (26, 33), (15, 34), (6, 34), (13, 34), (12, 34), (21, 34), (56, 34), (1, 34), (0, 34), (7, 34), (6, 34), (21, 34), (20, 34), (61, 34), (18, 34), (1, 34), (0, 34), (21, 34), (8, 34), (7, 34), (12, 34), (5, 34), (4, 34), (3, 34), (22, 34), (1, 34), (0, 34), (11, 34), (10, 34), (3, 34), (8, 34), (1, 34), (0, 34), (5, 34), (28, 34), (39, 34), (10, 34), (1, 34), (0, 34), (23, 34), (6, 34), (21, 34), (4, 34), (15, 34), (18, 34)],
  [(1, 34), (0, 34), (15, 34), (10, 34), (13, 34), (72, 34), (11, 34), (10, 34), (9, 34), (20, 34), (7, 34), (90, 34), (1, 34), (0, 34), (3, 34), (8, 34), (1, 34), (0, 34), (19, 34), (10, 34), (3, 34), (10, 34), (1, 34), (0, 34), (5, 34), (24, 35), (141, 35), (2, 35), (1, 35), (0, 35), (1, 35), (0, 35), (45, 35), (4, 35), (15, 35), (24, 35), (1, 35), (0, 35), (135, 35), (38, 35), (9, 35), (120, 35), (7, 35), (6, 35), (33, 35), (32, 35), (31, 35), (36, 35), (1, 35), (0, 35)],
  [(27, 35), (40, 35), (7, 35), (6, 35), (5, 35), (24, 35), (21, 35), (20, 35), (1, 35), (0, 35), (17, 35), (30, 35), (15, 35), (14, 35), (13, 35), (12, 35), (61, 35), (10, 35), (15, 35), (20, 35), (7, 35), (6, 35), (5, 35), (4, 35), (3, 35), (2, 35), (1, 35), (0, 35), (1, 35), (0, 35), (3, 35), (10, 35), (1, 35), (0, 35), (13, 35), (4, 35), (15, 35), (2, 35), (1, 35), (0, 35), (1, 35), (0, 35), (9, 35), (14, 35), (3, 35), (12, 35), (1, 36), (0, 36), (3, 36), (2, 36)],
  [(1, 36), (0, 36), (1, 36), (0, 36), (63, 36), (22, 36), (1, 36), (0, 36), (11, 36), (10, 36), (51, 36), (16, 36), (7, 36), (48, 36), (13, 36), (12, 36), (51, 36), (2, 36), (1, 36), (0, 36), (1, 36), (0, 36), (39, 36), (38, 36), (37, 36), (36, 36), (1, 36), (0, 36), (33, 36), (70, 36), (37, 36), (120, 36), (35, 36), (48, 36), (27, 36), (26, 36), (31, 36), (24, 36), (23, 36), (22, 36), (27, 36), (20, 36), (57, 36), (18, 36), (23, 36), (16, 36), (15, 36), (14, 36), (19, 36), (12, 36)],
  [(11, 36), (10, 36), (9, 36), (14, 36), (13, 36), (12, 36), (5, 36), (4, 36), (3, 36), (8, 36), (1, 36), (0, 36), (11, 36), (36, 36), (3, 36), (8, 36), (1, 36), (0, 36), (41, 36), (30, 37), (69, 37), (10, 37), (1, 37), (0, 37), (7, 37), (24, 37), (75, 37), (22, 37), (31, 37), (72, 37), (1, 37), (0, 37), (27, 37), (44, 37), (15, 37), (66, 37), (41, 37), (12, 37), (39, 37), (10, 37), (9, 37), (36, 37), (35, 37), (6, 37), (15, 37), (28, 37), (31, 37), (30, 37), (1, 37), (0, 37)],
  [(9, 37), (46, 37), (7, 37), (6, 37), (5, 37), (22, 37), (21, 37), (16, 37), (1, 37), (0, 37), (13, 37), (16, 37), (15, 37), (14, 37), (13, 37), (12, 37), (31, 37), (6, 37), (9, 37), (8, 37), (3, 37), (60, 37), (1, 37), (0, 37), (3, 37), (2, 37), (1, 37), (0, 37), (1, 37), (0, 37), (3, 37), (20, 37), (1, 37), (0, 37), (5, 37), (4, 37), (45, 37), (16, 37), (1, 37), (0, 37), (7, 37), (30, 37), (9, 37), (4, 37), (3, 38), (6, 38), (1, 38), (0, 38), (39, 38), (2, 38)],
  [(1, 38), (0, 38), (1, 38), (0, 38), (33, 38), (4, 38), (25, 38), (30, 38), (1, 38), (0, 38), (21, 38), (20, 38), (9, 38), (18, 38), (17, 38), (16, 38), (21, 38), (4, 38), (13, 38), (12, 38), (1, 38), (0, 38), (9, 38), (14, 38), (7, 38), (6, 38), (11, 38), (4, 38), (3, 38), (2, 38), (1, 38), (0, 38), (1, 38), (0, 38), (3, 38), (2, 38), (1, 38), (0, 38), (1, 38), (0, 38), (3, 38), (110, 38), (1, 38), (0, 38), (17, 38), (4, 38), (15, 38), (14, 38), (1, 38), (0, 38)],
  [(11, 38), (10, 38), (9, 38), (8, 38), (7, 38), (54, 38), (5, 38), (4, 38), (15, 38), (22, 38), (1, 38), (0, 38), (19, 38), (10, 38), (45, 38), (8, 38), (15, 38), (6, 38), (5, 38), (12, 38), (33, 38), (10, 39), (1, 39), (0, 39), (35, 39), (28, 39), (75, 39), (4, 39), (15, 39), (90, 39), (1, 39), (0, 39), (21, 39), (16, 39), (15, 39), (24, 39), (71, 39), (30, 39), (21, 39), (58, 39), (3, 39), (30, 39), (1, 39), (0, 39), (27, 39), (8, 39), (21, 39), (6, 39), (1, 39), (0, 39)],
  [(3, 39), (20, 39), (1, 39), (0, 39), (5, 39), (4, 39), (45, 39), (10, 39), (1, 39), (0, 39), (7, 39), (6, 39), (21, 39), (4, 39), (7, 39), (6, 39), (1, 39), (0, 39), (33, 39), (10, 39), (1, 39), (0, 39), (7, 39), (6, 39), (33, 39), (26, 39), (21, 39), (6, 39), (1, 39), (0, 39), (27, 39), (40, 39), (1, 39), (0, 39), (13, 39), (22, 39), (15, 39), (14, 39), (9, 39), (12, 39), (17, 39), (6, 39), (45, 39), (4, 39), (33, 39), (42, 39), (1, 39), (0, 39), (3, 39), (8, 39)],
  [(1, 40), (0, 40), (5, 40), (4, 40), (3, 40), (2, 40), (1, 40), (0, 40), (1, 40), (0, 40), (3, 40), (16, 40), (1, 40), (0, 40), (7, 40), (12, 40), (51, 40), (2, 40), (1, 40), (0, 40), (1, 40), (0, 40), (15, 40), (44, 40), (33, 40), (42, 40), (1, 40), (0, 40), (9, 40), (8, 40), (33, 40), (6, 40), (5, 40), (34, 40), (87, 40), (32, 40), (1, 40), (0, 40), (19, 40), (28, 40), (57, 40), (160, 40), (15, 40), (78, 40), (25, 40), (12, 40), (21, 40), (10, 40), (15, 40), (18, 40)],
  [(7, 40), (16, 40), (15, 40), (4, 40), (3, 40), (66, 40), (1, 40), (0, 40), (51, 40), (8, 40), (3, 40), (6, 40), (1, 40), (0, 40), (33, 40), (2, 40), (1, 40), (0, 40), (1, 40), (0, 40), (27, 40), (26, 40), (21, 40), (36, 40), (23, 40), (18, 40), (45, 40), (16, 40), (19, 40), (18, 40), (29, 40), (60, 41), (15, 41), (10, 41), (25, 41), (48, 41), (61, 41), (6, 41), (21, 41), (8, 41), (3, 41), (30, 41), (1, 41), (0, 41), (27, 41), (2, 41), (1, 41), (0, 41), (1, 41), (0, 41)],
  [(21, 41), (40, 41), (19, 41), (18, 41), (17, 41), (4, 41), (15, 41), (26, 41), (1, 41), (0, 41), (11, 41), (10, 41), (21, 41), (8, 41), (33, 41), (18, 41), (5, 41), (4, 41), (105, 41), (2, 41), (1, 41), (0, 41), (1, 41), (0, 41), (63, 41), (8, 41), (15, 41), (84, 41), (5, 41), (12, 41), (81, 41), (10, 41), (1, 41), (0, 41), (7, 41), (12, 41), (51, 41), (4, 41), (3, 41), (132, 41), (1, 41), (0, 41), (45, 41), (4, 41), (3, 41), (66, 41), (1, 41), (0, 41), (63, 41), (98, 41)],
  [(3, 41), (60, 41), (1, 41), (0, 41), (33, 41), (22, 41), (91, 41), (30, 41), (1, 41), (0, 41), (111, 41), (16, 41), (15, 41), (24, 41), (13, 42), (18, 42), (21, 42), (10, 42), (15, 42), (42, 42), (19, 42), (16, 42), (15, 42), (4, 42), (3, 42), (48, 42), (1, 42), (0, 42), (45, 42), (10, 42), (3, 42), (126, 42), (1, 42), (0, 42), (93, 42), (2, 42), (1, 42), (0, 42), (1, 42), (0, 42), (33, 42), (40, 42), (9, 42), (30, 42), (17, 42), (6, 42), (51, 42), (14, 42), (25, 42), (72, 42)],
  [(1, 42), (0, 42), (21, 42), (8, 42), (85, 42), (18, 42), (5, 42), (4, 42), (39, 42), (22, 42), (1, 42), (0, 42), (11, 42), (10, 42), (33, 42), (8, 42), (31, 42), (54, 42), (13, 42), (42, 42), (27, 42), (56, 42), (1, 42), (0, 42), (7, 42), (6, 42), (21, 42), (46, 42), (33, 42), (18, 42), (1, 42), (0, 42), (57, 42), (14, 42), (13, 42), (12, 42), (31, 42), (70, 42), (33, 42), (50, 42), (7, 42), (6, 42), (5, 42), (34, 42), (63, 42), (26, 42), (1, 42), (0, 42), (13, 42), (12, 43)],
  [(27, 43), (10, 43), (9, 43), (48, 43), (17, 43), (12, 43), (15, 43), (4, 43), (3, 43), (12, 43), (1, 43), (0, 43), (15, 43), (4, 43), (3, 43), (6, 43), (1, 43), (0, 43), (3, 43), (2, 43), (1, 43), (0, 43), (1, 43), (0, 43), (15, 43), (2, 43), (1, 43), (0, 43), (1, 43), (0, 43), (27, 43), (20, 43), (7, 43), (18, 43), (47, 43), (4, 43), (15, 43), (14, 43), (1, 43), (0, 43), (11, 43), (40, 43), (9, 43), (14, 43), (13, 43), (6, 43), (11, 43), (4, 43), (3, 43), (52, 43)],
  [(1, 43), (0, 43), (47, 43), (10, 43), (3, 43), (28, 43), (1, 43), (0, 43), (5, 43), (22, 43), (21, 43), (20, 43), (1, 43), (0, 43), (17, 43), (18, 43), (15, 43), (14, 43), (13, 43), (12, 43), (13, 43), (66, 43), (9, 43), (8, 43), (7, 43), (48, 43), (5, 43), (22, 43), (69, 43), (2, 43), (1, 43), (0, 43), (1, 43), (0, 43), (63, 43), (14, 43), (15, 44), (12, 44), (35, 44), (10, 44), (39, 44), (46, 44), (31, 44), (6, 44), (7, 44), (28, 44), (51, 44), (2, 44), (1, 44), (0, 44)],
  [(1, 44), (0, 44), (21, 44), (34, 44), (25, 44), (24, 44), (31, 44), (16, 44), (21, 44), (40, 44), (13, 44), (36, 44), (11, 44), (10, 44), (75, 44), (8, 44), (31, 44), (6, 44), (5, 44), (10, 44), (3, 44), (26, 44), (1, 44), (0, 44), (5, 44), (22, 44), (21, 44), (20, 44), (1, 44), (0, 44), (7, 44), (6, 44), (15, 44), (4, 44), (3, 44), (12, 44), (1, 44), (0, 44), (9, 44), (8, 44), (3, 44), (6, 44), (1, 44), (0, 44), (3, 44), (2, 44), (1, 44), (0, 44), (1, 44), (0, 44)],
  [(27, 44), (26, 44), (1, 44), (0, 44), (7, 44), (64, 44), (21, 44), (62, 44), (3, 44), (18, 44), (1, 44), (0, 44), (15, 44), (4, 44), (15, 44), (24, 44), (1, 44), (0, 44), (9, 44), (8, 44), (7, 44), (120, 44), (17, 44), (4, 44), (45, 44), (2, 45), (1, 45), (0, 45), (1, 45), (0, 45), (9, 45), (56, 45), (7, 45), (6, 45), (35, 45), (28, 45), (51, 45), (16, 45), (1, 45), (0, 45), (43, 45), (46, 45), (69, 45), (10, 45), (37, 45), (24, 45), (35, 45), (6, 45), (15, 45), (50, 45)],
  [(19, 45), (36, 45), (1, 45), (0, 45), (45, 45), (14, 45), (55, 45), (24, 45), (5, 45), (22, 45), (3, 45), (50, 45), (1, 45), (0, 45), (5, 45), (4, 45), (45, 45), (20, 45), (1, 45), (0, 45), (13, 45), (40, 45), (9, 45), (8, 45), (13, 45), (6, 45), (35, 45), (6, 45), (3, 45), (2, 45), (1, 45), (0, 45), (1, 45), (0, 45), (15, 45), (2, 45), (1, 45), (0, 45), (1, 45), (0, 45), (21, 45), (40, 45), (7, 45), (6, 45), (17, 45), (4, 45), (141, 45), (14, 45), (1, 45), (0, 45)],
  [(11, 45), (30, 45), (39, 45), (10, 45), (7, 45), (6, 45), (5, 45), (6, 45), (21, 45), (2, 45), (1, 45), (0, 45), (1, 45), (0, 45), (15, 45), (14, 45), (15, 46), (24, 46), (11, 46), (120, 46), (33, 46), (10, 46), (9, 46), (18, 46), (13, 46), (4, 46), (15, 46), (2, 46), (1, 46), (0, 46), (1, 46), (0, 46), (9, 46), (28, 46), (3, 46), (18, 46), (1, 46), (0, 46), (69, 46), (2, 46), (1, 46), (0, 46), (1, 46), (0, 46), (63, 46), (34, 46), (15, 46), (90, 46), (31, 46), (12, 46)],
  [(57, 46), (10, 46), (1, 46), (0, 46), (7, 46), (24, 46), (141, 46), (46, 46), (81, 46), (48, 46), (1, 46), (0, 46), (105, 46), (44, 46), (15, 46), (42, 46), (41, 46), (12, 46), (75, 46), (10, 46), (9, 46), (36, 46), (7, 46), (34, 46), (63, 46), (64, 46), (31, 46), (96, 46), (1, 46), (0, 46), (27, 46), (26, 46), (57, 46), (30, 46), (23, 46), (28, 46), (51, 46), (34, 46), (19, 46), (48, 46), (23, 46), (16, 46), (15, 46), (10, 46), (45, 46), (12, 46), (41, 46), (10, 46), (15, 46), (22, 46)],
  [(43, 46), (6, 46), (1, 46), (0, 46), (3, 46), (8, 46), (1, 46), (0, 46), (13, 46), (30, 47), (27, 47), (10, 47), (1, 47), (0, 47), (37, 47), (6, 47), (21, 47), (20, 47), (19, 47), (18, 47), (1, 47), (0, 47), (15, 47), (44, 47), (13, 47), (18, 47), (11, 47), (12, 47), (9, 47), (8, 47), (9, 47), (6, 47), (7, 47), (6, 47), (3, 47), (2, 47), (1, 47), (0, 47), (1, 47), (0, 47), (27, 47), (10, 47), (1, 47), (0, 47), (7, 47), (6, 47), (21, 47), (20, 47), (19, 47), (60, 47)],
  [(1, 47), (0, 47), (15, 47), (28, 47), (13, 47), (12, 47), (11, 47), (10, 47), (9, 47), (50, 47), (7, 47), (6, 47), (5, 47), (30, 47), (3, 47), (2, 47), (1, 47), (0, 47), (1, 47), (0, 47), (27, 47), (10, 47), (1, 47), (0, 47), (23, 47), (6, 47), (75, 47), (4, 47), (3, 47), (60, 47), (1, 47), (0, 47), (27, 47), (10, 47), (3, 47), (24, 47), (1, 47), (0, 47), (21, 47), (20, 47), (7, 47), (90, 47), (1, 47), (0, 47), (63, 47), (16, 47), (1, 47), (0, 47), (13, 47), (10, 47)],
  [(9, 47), (50, 47), (7, 47), (6, 47), (35, 48), (6, 48), (105, 48), (2, 48), (1, 48), (0, 48), (1, 48), (0, 48), (21, 48), (20, 48), (25, 48), (42, 48), (35, 48), (22, 48), (15, 48), (20, 48), (27, 48), (30, 48), (19, 48), (10, 48), (15, 48), (8, 48), (15, 48), (24, 48), (19, 48), (12, 48), (3, 48), (20, 48), (1, 48), (0, 48), (7, 48), (4, 48), (21, 48), (2, 48), (1, 48), (0, 48), (1, 48), (0, 48), (9, 48), (14, 48), (7, 48), (6, 48), (1, 48), (0, 48), (3, 48), (22, 48)],
  [(1, 48), (0, 48), (5, 48), (18, 48), (27, 48), (34, 48), (1, 48), (0, 48), (19, 48), (12, 48), (21, 48), (16, 48), (21, 48), (18, 48), (77, 48), (16, 48), (15, 48), (4, 48), (3, 48), (42, 48), (1, 48), (0, 48), (45, 48), (4, 48), (3, 48), (6, 48), (1, 48), (0, 48), (21, 48), (2, 48), (1, 48), (0, 48), (1, 48), (0, 48), (15, 48), (26, 48), (25, 48), (6, 48), (1, 48), (0, 48), (3, 48), (20, 48), (1, 48), (0, 48), (17, 48), (4, 48), (15, 48), (14, 48), (1, 48), (0, 48)],
  [(11, 48), (16, 49), (21, 49), (8, 49), (43, 49), (6, 49), (35, 49), (4, 49), (3, 49), (8, 49), (1, 49), (0, 49), (5, 49), (90, 49), (3, 49), (52, 49), (1, 49), (0, 49), (29, 49), (22, 49), (21, 49), (16, 49), (1, 49), (0, 49), (13, 49), (22, 49), (105, 49), (40, 49), (19, 49), (18, 49), (11, 49), (6, 49), (15, 49), (26, 49), (43, 49), (12, 49), (1, 49), (0, 49), (3, 49), (8, 49), (1, 49), (0, 49), (5, 49), (4, 49), (33, 49), (28, 49), (1, 49), (0, 49), (83, 49), (10, 49)],
  [(9, 49), (16, 49), (15, 49), (78, 49), (85, 49), (22, 49), (21, 49), (10, 49), (1, 49), (0, 49), (17, 49), (96, 49), (15, 49), (14, 49), (3, 49), (12, 49), (1, 49), (0, 49), (9, 49), (70, 49), (33, 49), (120, 49), (1, 49), (0, 49), (105, 49), (28, 49), (1, 49), (0, 49), (43, 49), (42, 49), (51, 49), (176, 49), (39, 49), (48, 49), (37, 49), (58, 49), (171, 49), (34, 49), (15, 49), (42, 49), (13, 49), (30, 49), (39, 49), (10, 49), (37, 49), (48, 49), (25, 49), (42, 49), (45, 49), (40, 49)],
  [(31, 50), (90, 50), (1, 50), (0, 50), (117, 50), (26, 50), (15, 50), (24, 50), (13, 50), (42, 50), (111, 50), (40, 50), (9, 50), (18, 50), (17, 50), (6, 50), (15, 50), (14, 50), (13, 50), (12, 50), (1, 50), (0, 50), (21, 50), (28, 50), (15, 50), (54, 50), (5, 50), (4, 50), (15, 50), (28, 50), (1, 50), (0, 50), (77, 50), (10, 50), (57, 50), (4, 50), (175, 50), (120, 50), (1, 50), (0, 50), (3, 50), (16, 50), (1, 50), (0, 50), (7, 50), (12, 50), (75, 50), (2, 50), (1, 50), (0, 50)],
  [(1, 50), (0, 50), (39, 50), (26, 50), (37, 50), (36, 50), (1, 50), (0, 50), (21, 50), (32, 50), (97, 50), (30, 50), (17, 50), (16, 50), (15, 50), (56, 50), (25, 50), (12, 50), (11, 50), (52, 50), (21, 50), (20, 50), (7, 50), (6, 50), (43, 50), (4, 50), (15, 50), (16, 50), (1, 50), (0, 50), (13, 50), (36, 50), (9, 50), (8, 50), (7, 50), (6, 50), (31, 50), (46, 50), (33, 50), (2, 50), (1, 50), (0, 50), (1, 50), (0, 50), (15, 50), (14, 50), (21, 50), (12, 50), (11, 50), (10, 50)],
  [(21, 50), (16, 51), (19, 51), (18, 51), (53, 51), (4, 51), (171, 51), (10, 51), (1, 51), (0, 51), (7, 51), (6, 51), (9, 51), (8, 51), (7, 51), (18, 51), (1, 51), (0, 51), (15, 51), (40, 51), (1, 51), (0, 51), (35, 51), (34, 51), (87, 51), (8, 51), (21, 51), (6, 51), (29, 51), (18, 51), (27, 51), (16, 51), (1, 51), (0, 51), (13, 51), (22, 51), (51, 51), (20, 51), (9, 51), (18, 51), (7, 51), (6, 51), (21, 51), (4, 51), (27, 51), (12, 51), (1, 51), (0, 51), (9, 51), (8, 51)],
  [(7, 51), (6, 51), (5, 51), (6, 51), (3, 51), (2, 51), (1, 51), (0, 51), (1, 51), (0, 51), (27, 51), (16, 51), (1, 51), (0, 51), (7, 51), (28, 51), (45, 51), (4, 51), (3, 51), (60, 51), (1, 51), (0, 51), (15, 51), (4, 51), (3, 51), (12, 51), (1, 51), (0, 51), (15, 51), (20, 51), (3, 51), (30, 51), (1, 51), (0, 51), (3, 51), (2, 51), (1, 51), (0, 51), (1, 51), (0, 51), (3, 51), (76, 51), (1, 51), (0, 51), (5, 51), (4, 51), (45, 51), (10, 51), (1, 51), (0, 51)],
  [(7, 51), (10, 51), (51, 51), (4, 51), (3, 52), (6, 52), (1, 52), (0, 52), (33, 52), (2, 52), (1, 52), (0, 52), (1, 52), (0, 52), (15, 52), (4, 52), (81, 52), (12, 52), (1, 52), (0, 52), (9, 52), (20, 52), (9, 52), (30, 52), (5, 52), (4, 52), (231, 52), (2, 52), (1, 52), (0, 52), (1, 52), (0, 52), (57, 52), (8, 52), (33, 52), (54, 52), (31, 52), (4, 52), (15, 52), (52, 52), (1, 52), (0, 52), (7, 52), (10, 52), (33, 52), (22, 52), (21, 52), (90, 52), (1, 52), (0, 52)],
  [(39, 52), (110, 52), (1, 52), (0, 52), (43, 52), (34, 52), (105, 52), (10, 52), (19, 52), (18, 52), (17, 52), (6, 52), (27, 52), (28, 52), (25, 52), (12, 52), (1, 52), (0, 52), (21, 52), (8, 52), (7, 52), (30, 52), (5, 52), (4, 52), (15, 52), (14, 52), (1, 52), (0, 52), (23, 52), (10, 52), (9, 52), (16, 52), (55, 52), (6, 52), (7, 52), (4, 52), (15, 52), (2, 52), (1, 52), (0, 52), (1, 52), (0, 52), (45, 52), (8, 52), (3, 52), (24, 52), (1, 52), (0, 52), (141, 52), (2, 52)],
  [(1, 52), (0, 52), (1, 52), (0, 52), (57, 52), (14, 52), (31, 52), (120, 52), (25, 52), (10, 53), (27, 53), (116, 53), (7, 53), (24, 53), (23, 53), (22, 53), (21, 53), (20, 53), (1, 53), (0, 53), (17, 53), (40, 53), (75, 53), (14, 53), (55, 53), (12, 53), (35, 53), (10, 53), (9, 53), (22, 53), (7, 53), (66, 53), (1, 53), (0, 53), (3, 53), (22, 53), (1, 53), (0, 53), (41, 53), (18, 53), (57, 53), (46, 53), (1, 53), (0, 53), (53, 53), (34, 53), (165, 53), (40, 53), (3, 53), (48, 53)],
  [(1, 53), (0, 53), (27, 53), (8, 53), (7, 53), (72, 53), (1, 53), (0, 53), (21, 53), (20, 53), (1, 53), (0, 53), (95, 53), (16, 53), (15, 53), (14, 53), (21, 53), (12, 53), (19, 53), (10, 53), (39, 53), (26, 53), (31, 53), (6, 53), (35, 53), (12, 53), (51, 53), (80, 53), (1, 53), (0, 53), (17, 53), (6, 53), (21, 53), (14, 53), (43, 53), (18, 53), (1, 53), (0, 53), (9, 53), (8, 53), (7, 53), (6, 53), (5, 53), (4, 53), (3, 53), (32, 53), (1, 53), (0, 53), (11, 53), (10, 53)],
  [(3, 53), (56, 53), (1, 53), (0, 53), (23, 53), (12, 53), (21, 53), (20, 53), (1, 53), (0, 53), (43, 53), (16, 53), (15, 53), (14, 53), (13, 53), (24, 53), (1, 54), (0, 54), (9, 54), (20, 54), (7, 54), (6, 54), (41, 54), (4, 54), (33, 54), (14, 54), (1, 54), (0, 54), (11, 54), (70, 54), (9, 54), (26, 54), (21, 54), (6, 54), (23, 54), (18, 54), (255, 54), (26, 54), (1, 54), (0, 54), (13, 54), (70, 54), (15, 54), (20, 54), (27, 54), (12, 54), (11, 54), (16, 54), (21, 54), (22, 54)],
  [(7, 54), (60, 54), (1, 54), (0, 54), (3, 54), (8, 54), (1, 54), (0, 54), (11, 54), (42, 54), (3, 54), (10, 54), (1, 54), (0, 54), (73, 54), (6, 54), (225, 54), (2, 54), (1, 54), (0, 54), (1, 54), (0, 54), (27, 54), (64, 54), (45, 54), (36, 54), (35, 54), (22, 54), (45, 54), (22, 54), (57, 54), (30, 54), (17, 54), (18, 54), (15, 54), (14, 54), (55, 54), (36, 54), (11, 54), (10, 54), (33, 54), (20, 54), (7, 54), (48, 54), (5, 54), (4, 54), (15, 54), (2, 54), (1, 54), (0, 54)],
  [(1, 54)]
]

private lemma certTree_ok : allNodesOk certTree certTree = true := by
  decide

private lemma witnessChunks_len : totalLen witnessChunks = 3001 := by
  decide

private lemma witnessChunks_ok : checkChunks certTree 0 witnessChunks = true := by
  decide

end OMA.P_oeis_a204065_R1_H1

theorem OMA.solution : OMA.R_oeis_a204065_R1.H1 := by
  intro n hnpos hnle h1 h21 h326 h341 h626
  have hi : n < OMA.P_oeis_a204065_R1_H1.totalLen OMA.P_oeis_a204065_R1_H1.witnessChunks := by
    rw [OMA.P_oeis_a204065_R1_H1.witnessChunks_len]
    omega
  obtain ⟨k, s, hrow⟩ :=
    OMA.P_oeis_a204065_R1_H1.exists_rowOk_of_checkChunks
      OMA.P_oeis_a204065_R1_H1.witnessChunks_ok n hi
  rw [Nat.zero_add] at hrow
  have hexcl : OMA.P_oeis_a204065_R1_H1.excluded n = false := by
    simp [OMA.P_oeis_a204065_R1_H1.excluded]
    omega
  simp only [OMA.P_oeis_a204065_R1_H1.rowOk, hexcl, Bool.false_or,
    Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hrow
  rcases hrow with ⟨⟨⟨⟨⟨hp1, hp2⟩, hs⟩, hklt⟩, hslt⟩, hpow⟩
  have hn2 : 2 ≤ n := by omega
  rw [OMA.P_oeis_a204065_R1_H1.fastPow_eq 11 10 k hklt,
    OMA.P_oeis_a204065_R1_H1.fastPow_eq 4 10 k hklt,
    OMA.P_oeis_a204065_R1_H1.fastPow_eq n 10 s hslt] at hpow
  refine ⟨k, OMA.P_oeis_a204065_R1_H1.bound_of_nat_pow hn2 hs hpow, ?_, ?_⟩
  · exact OMA.P_oeis_a204065_R1_H1.prime_of_memCert
      OMA.P_oeis_a204065_R1_H1.certTree_ok (n + k) hp1
  · simpa [sq] using OMA.P_oeis_a204065_R1_H1.prime_of_memCert
      OMA.P_oeis_a204065_R1_H1.certTree_ok (n + k * k) hp2
