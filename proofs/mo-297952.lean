import OMAStatements.S_mo_297952

namespace OMA.S_mo_297952

private theorem zero_inS : InS (fun _ => 0) := fun _ h => h.1
private theorem one_inS : InS (fun _ => 1) := fun _ h => h.2.1
private theorem id_inS : InS id := fun _ h => h.2.2.1
private theorem succ_inS : InS Nat.succ := fun _ h => h.2.2.2.1

private theorem iterate_inS {f g h : ℕ → ℕ} (hf : InS f) (hg : InS g) (hh : InS h) :
    InS (fun n => f^[g n] (h n)) :=
  fun P hp => hp.2.2.2.2 f g h (hf P hp) (hg P hp) (hh P hp)

private theorem comp_inS {f g : ℕ → ℕ} (hf : InS f) (hg : InS g) :
    InS (fun n => f (g n)) := by
  simpa using iterate_inS hf one_inS hg

private theorem const_inS (k : ℕ) : InS (fun _ => k) := by
  induction k with
  | zero => exact zero_inS
  | succ k ih =>
      change InS (fun _ => Nat.succ k)
      exact comp_inS (f := Nat.succ) succ_inS ih

private theorem succ_iterate (k x : ℕ) : Nat.succ^[k] x = k + x := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      omega

private theorem add_inS {f g : ℕ → ℕ} (hf : InS f) (hg : InS g) :
    InS (fun n => f n + g n) := by
  simpa only [succ_iterate] using iterate_inS succ_inS hf hg

private theorem zero_iterate (k x : ℕ) :
    (fun _ : ℕ => (0 : ℕ))^[k] x = if k = 0 then x else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [Function.iterate_succ_apply']

private theorem zero_test (k a b : ℕ) :
    (if k = 0 then a else b) =
      (if k = 0 then a else 0) + (if (if k = 0 then (1 : ℕ) else 0) = 0 then b else 0) := by
  by_cases hk : k = 0 <;> simp [hk]

private theorem branch_inS {test a b : ℕ → ℕ}
    (ht : InS test) (ha : InS a) (hb : InS b) :
    InS (fun n => if test n = 0 then a n else b n) := by
  have hfirst := iterate_inS zero_inS ht ha
  have hsecond := iterate_inS zero_inS (iterate_inS zero_inS ht one_inS) hb
  simpa only [zero_iterate, ← zero_test] using add_inS hfirst hsecond

/-- Starting at one, this counter steps through one full block and then stays at zero. -/
private def rampStep (m x : ℕ) : ℕ := if x % m = 0 then 0 else x + 1

private theorem ramp_eq (m : ℕ) (hm : 0 < m) (n : ℕ) :
    (rampStep m)^[n] 1 = if n < m then n + 1 else 0 := by
  induction n with
  | zero => simp [hm]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hn : n < m
      · rw [if_pos hn]
        by_cases he : n + 1 < m
        · have hr : (n + 1) % m = n + 1 := Nat.mod_eq_of_lt he
          simp [rampStep, hr, he]
        · have hm' : n + 1 = m := by omega
          simp [rampStep, hm']
      · have he : ¬ n + 1 < m := by omega
        simp [rampStep, hn, he]

private theorem ramp_inS {m : ℕ} (hm : InS (fun n => n % m)) :
    InS (fun n => (rampStep m)^[n] 1) :=
  iterate_inS (branch_inS hm zero_inS succ_inS) id_inS one_inS

private theorem lt_branch_inS {m : ℕ} (hp : 0 < m) (hm : InS (fun n => n % m))
    {a b : ℕ → ℕ} (ha : InS a) (hb : InS b) :
    InS (fun n => if n < m then a n else b n) := by
  convert branch_inS (ramp_inS hm) hb ha using 1
  funext n
  rw [ramp_eq m hp]
  by_cases hn : n < m <;> simp [hn]

private def clockStep (m x : ℕ) : ℕ := if x < m then x + 1 else 0

private theorem clock_eq (m n : ℕ) : (clockStep m)^[n] 0 = n % (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hrem := Nat.mod_lt n (show 0 < m + 1 by omega)
      have he : (n + 1) % (m + 1) = (n % (m + 1) + 1) % (m + 1) := by
        calc
          (n + 1) % (m + 1) = (n % (m + 1) + 1 % (m + 1)) % (m + 1) :=
            Nat.add_mod _ _ _
          _ = _ := by
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      change clockStep m (n % (m + 1)) = (n + 1) % (m + 1)
      rw [he, clockStep]
      by_cases h : n % (m + 1) < m
      · rw [if_pos h]
        exact (Nat.mod_eq_of_lt (show n % (m + 1) + 1 < m + 1 by omega)).symm
      · have hr : n % (m + 1) = m := by omega
        simp [hr]

private theorem mod_inS (m : ℕ) (hm : 0 < m) : InS (fun n => n % m) := by
  induction m with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          have h : (fun n : ℕ => n % 1) = (fun _ => 0) := funext Nat.mod_one
          change InS (fun n => n % 1)
          rw [h]
          exact zero_inS
      | succ k =>
          have hk : 0 < k + 1 := by omega
          have hstep : InS (clockStep (k + 1)) :=
            lt_branch_inS hk (ih hk) succ_inS zero_inS
          simpa only [clock_eq, id_eq] using iterate_inS hstep id_inS zero_inS

private def stretchStep (x : ℕ) : ℕ := if x < 4 then x + 1 else x + 4

private theorem stretch_inS : InS (fun n => stretchStep^[n] 0) :=
  iterate_inS (lt_branch_inS (by decide : 0 < 4) (mod_inS 4 (by decide))
    succ_inS (add_inS id_inS (const_inS 4))) id_inS zero_inS

private theorem stretch_eq (n : ℕ) :
    stretchStep^[n] 0 = if n < 4 then n else 4 * n - 12 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, stretchStep]
      split_ifs <;> omega

private def step (x : ℕ) : ℕ :=
  if (x + 2) % 10 = 0 then stretchStep^[x] 0 else x + 1

private def jump (n : ℕ) : ℕ := step^[n] 10

private theorem jump_inS : InS jump :=
  iterate_inS (branch_inS (comp_inS (mod_inS 10 (by decide))
    (add_inS id_inS (const_inS 2))) stretch_inS succ_inS) id_inS (const_inS 10)

private theorem step_lt {n : ℕ} (hn : 10 ≤ n) : n < step n := by
  rw [step, stretch_eq]
  split_ifs <;> omega

private theorem jump_ge (n : ℕ) : n + 10 ≤ jump n := by
  induction n with
  | zero => simp [jump]
  | succ n ih =>
      change n + 1 + 10 ≤ step^[n + 1] 10
      rw [Function.iterate_succ_apply']
      have h := step_lt (n := jump n) (by omega)
      change n + 1 + 10 ≤ step (jump n)
      omega

private def block : ℕ → ℕ
  | 0 => 10
  | q + 1 => 4 * block q + 20

private theorem block_ge (q : ℕ) : 10 ≤ block q := by
  induction q with
  | zero => decide
  | succ q ih =>
      rw [block]
      omega

private theorem block_mod (q : ℕ) : block q % 10 = 0 := by
  induction q with
  | zero => decide
  | succ q ih =>
      rw [block]
      omega

private theorem block_eq (q : ℕ) : 3 * block q + 20 = 50 * 4 ^ q := by
  induction q with
  | zero => decide
  | succ q ih =>
      rw [block, pow_succ]
      omega

/-- There are nine consecutive iterates in each block, after which the next block starts. -/
private theorem jump_eq (n : ℕ) : jump n = block (n / 9) + n % 9 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change step^[n + 1] 10 = block ((n + 1) / 9) + (n + 1) % 9
      rw [Function.iterate_succ_apply']
      change step (jump n) = block ((n + 1) / 9) + (n + 1) % 9
      rw [ih, step]
      have hrem := Nat.mod_lt n (by decide : 0 < 9)
      have hbase := block_mod (n / 9)
      by_cases h : n % 9 = 8
      · have hz : (block (n / 9) + n % 9 + 2) % 10 = 0 := by omega
        have hq : (n + 1) / 9 = n / 9 + 1 := by omega
        have hr : (n + 1) % 9 = 0 := by omega
        have hl := block_ge (n / 9)
        rw [if_pos hz, stretch_eq, if_neg (by omega), hq, hr, block]
        omega
      · have hz : (block (n / 9) + n % 9 + 2) % 10 ≠ 0 := by omega
        have hq : (n + 1) / 9 = n / 9 := by omega
        have hr : (n + 1) % 9 = n % 9 + 1 := by omega
        rw [if_neg hz, hq, hr]
        omega

private theorem jump_strict : StrictMono jump := by
  apply strictMono_nat_of_lt_succ
  intro n
  change jump n < step^[n + 1] 10
  rw [Function.iterate_succ_apply']
  exact step_lt (by have := jump_ge n; omega)

private theorem three_order {d k : ℕ} (hd : 3 ^ (k + 1) ∣ 4 ^ d - 1) :
    3 ^ k ∣ d := by
  by_cases hz : d = 0
  · simp [hz]
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : 1 < (4 : ℕ) ^ d := Nat.one_lt_pow hz (by decide)
  have hlte := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1)
    (by decide : Odd (3 : ℕ)) (by decide) (by decide) (by decide) hz
  have hv : padicValNat 3 (4 ^ d - 1) = 1 + padicValNat 3 d := by
    simpa only [one_pow, show 4 - 1 = (3 : ℕ) by decide, padicValNat_self] using hlte
  have hi := (padicValNat_dvd_iff_le (by omega : 4 ^ d - 1 ≠ 0)).mp hd
  exact (padicValNat_dvd_iff_le hz).mpr (by omega)

/-- On a fixed residue class modulo nine, a divisible image difference forces a more divisible
preimage difference. -/
private theorem more_dvd {x y k : ℕ} (hxy : x ≤ y) (hr : x % 9 = y % 9)
    (hdiv : 3 ^ k ∣ jump y - jump x) : 3 ^ (k + 2) ∣ y - x := by
  let q := x / 9
  let d := y / 9 - q
  have hq : y / 9 = q + d := by dsimp [q, d]; omega
  have hxy' : y - x = 9 * d := by dsimp [q, d]; omega
  have hdiff : 3 * (jump y - jump x) = 50 * 4 ^ q * (4 ^ d - 1) := by
    rw [Nat.mul_sub, jump_eq x, jump_eq y, hq, hr]
    have hx := block_eq q
    have hy := block_eq (q + d)
    change 3 * (block (q + d) + y % 9) - 3 * (block q + y % 9) = _
    rw [pow_add] at hy
    rw [Nat.mul_sub]
    ring_nf at hx hy ⊢
    omega
  have hprod : 3 ^ (k + 1) ∣ 50 * 4 ^ q * (4 ^ d - 1) := by
    rw [← hdiff, pow_succ']
    rcases hdiv with ⟨c, hc⟩
    exact ⟨c, by rw [hc, mul_assoc]⟩
  have hcop : Nat.Coprime (3 ^ (k + 1)) (50 * 4 ^ q) :=
    ((by decide : Nat.Coprime 3 50).mul_right
      ((by decide : Nat.Coprime 3 4).pow_right q)).pow_left (k + 1)
  have hd : 3 ^ k ∣ d := three_order (hcop.dvd_of_dvd_mul_left hprod)
  rw [hxy', pow_add]
  rcases hd with ⟨c, hc⟩
  exact ⟨c, by rw [hc]; ring⟩

private def orbit (n : ℕ) : ℕ := jump^[n] 0

private theorem orbit_next (n : ℕ) : orbit (n + 1) = jump (orbit n) := by
  exact Function.iterate_succ_apply' jump n 0

private theorem orbit_strict : StrictMono orbit := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [orbit_next]
  have h := jump_ge (orbit n)
  omega

/-- MathOverflow 297952: some function in S is bounded but not eventually periodic. -/
theorem construction : ∃ f : ℕ → ℕ, InS f ∧ (∃ B, ∀ n, f n ≤ B) ∧ ¬ EventuallyPeriodic f := by
  refine ⟨fun n => orbit n % 9, comp_inS (mod_inS 9 (by decide))
    (iterate_inS jump_inS id_inS zero_inS), ⟨8, ?_⟩, ?_⟩
  · intro n
    change orbit n % 9 ≤ 8
    have := Nat.mod_lt (orbit n) (by decide : 0 < 9)
    omega
  · rintro ⟨N, p, hp, hperiod⟩
    have hlt (n : ℕ) : orbit n < orbit (n + p) := orbit_strict (by omega)
    have hdiv (k : ℕ) : ∀ n ≥ N, 3 ^ k ∣ orbit (n + p) - orbit n := by
      induction k with
      | zero => simp
      | succ k ih =>
          intro n hn
          have hnext := ih (n + 1) (by omega)
          rw [show n + 1 + p = (n + p) + 1 by omega, orbit_next, orbit_next] at hnext
          have hstrong := more_dvd (hlt n).le (hperiod n hn).symm hnext
          exact (pow_dvd_pow (3 : ℕ) (by omega : k + 1 ≤ k + 2)).trans hstrong
    let d := orbit (N + p) - orbit N
    have hd : 0 < d := by have := hlt N; dsimp [d]; omega
    have hpow (i : ℕ) : i < (3 : ℕ) ^ i := by
      induction i with
      | zero => decide
      | succ i ih =>
          rw [pow_succ]
          have hpos : 0 < (3 : ℕ) ^ i := by positivity
          omega
    exact (not_lt_of_ge (Nat.le_of_dvd hd (hdiv d N le_rfl))) (hpow d)

end OMA.S_mo_297952

theorem OMA.solution : type_of% @OMA.S_mo_297952.main :=
  OMA.S_mo_297952.construction
