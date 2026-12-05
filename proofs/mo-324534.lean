import OMAStatements.S_mo_324534

/-!
Proof of `OMA.S_mo_324534.main`:
Let `d = Nat.gcd n w > 1`. Each entry `A i j` of `cyclicBand n w` counts the unique
`t < w` (if any) with `(i + t) % n = j`. Summing over rows `i` in each residue class
`i % d = r` swaps with the sum over `t < w`, isolating the unique `i` for each `t`,
whose residue `i % d` shifts by `1 (mod d)` under the blockwise shift `t ↦ t - 1 (mod d)`
within `Finset.range w`. Thus the sum of rows `i % d = 0` equals the sum of rows
`i % d = 1`, giving a nontrivial row linear dependence and `A.det = 0`.
-/

namespace OMA.Proof_mo_324534

open OMA.S_mo_324534

private theorem det_updateRow_add_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ : Fin n) (S : Finset (Fin n)) (hS : i₀ ∉ S) (c : Fin n → ℤ) :
    (A.updateRow i₀ (A i₀ + ∑ k ∈ S, c k • A k)).det = A.det := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert k s hk ih =>
    have hi₀s : i₀ ∉ s := fun h => hS (Finset.mem_insert_of_mem h)
    have hne : k ≠ i₀ := fun h => hS (h ▸ Finset.mem_insert_self k s)
    have hrow : A i₀ + ∑ x ∈ insert k s, c x • A x =
        (A i₀ + ∑ x ∈ s, c x • A x) + c k • A k := by
      rw [Finset.sum_insert hk]; abel
    rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    have hzero : (A.updateRow i₀ (A k)).det = 0 :=
      Matrix.det_zero_of_row_eq hne.symm (by rw [Matrix.updateRow_self, Matrix.updateRow_ne hne])
    rw [hzero, mul_zero, add_zero]
    exact ih hi₀s c

private theorem cyclicBand_eq_sum_range {n w : ℕ} (hw : w ≤ n) (i j : Fin n) :
    cyclicBand n w i j = ∑ t ∈ Finset.range w, if (i.val + t) % n = j.val then (1 : ℤ) else 0 := by
  rw [cyclicBand, Matrix.of_apply]
  by_cases h : ∃ t < w, (i.val + t) % n = j.val
  · rw [if_pos h]
    obtain ⟨t₀, ht₀w, ht₀eq⟩ := h
    symm
    rw [Finset.sum_eq_single t₀]
    · exact if_pos ht₀eq
    · intro t ht hne
      rw [Finset.mem_range] at ht
      have hnot : (i.val + t) % n ≠ j.val := by
        intro heq
        have hmod : (i.val + t) % n = (i.val + t₀) % n := heq.trans ht₀eq.symm
        have hlt1 : t < n := lt_of_lt_of_le ht hw
        have hlt2 : t₀ < n := lt_of_lt_of_le ht₀w hw
        have h1 : i.val + t = n * ((i.val + t) / n) + (i.val + t) % n := (Nat.div_add_mod _ _).symm
        have h2 : i.val + t₀ = n * ((i.val + t₀) / n) + (i.val + t₀) % n := (Nat.div_add_mod _ _).symm
        rw [hmod] at h1
        rcases lt_trichotomy ((i.val + t) / n) ((i.val + t₀) / n) with hq | hq | hq
        · have hle : n * ((i.val + t) / n + 1) ≤ n * ((i.val + t₀) / n) :=
            Nat.mul_le_mul_left n (by omega)
          rw [Nat.mul_add, mul_one] at hle
          omega
        · rw [hq] at h1
          omega
        · have hle : n * ((i.val + t₀) / n + 1) ≤ n * ((i.val + t) / n) :=
            Nat.mul_le_mul_left n (by omega)
          rw [Nat.mul_add, mul_one] at hle
          omega
      exact if_neg hnot
    · intro hnot
      exact absurd (Finset.mem_range.mpr ht₀w) hnot
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hnot : (i.val + t) % n ≠ j.val := fun heq => h ⟨t, ht, heq⟩
    exact if_neg hnot

private theorem shift_mod_lt {w d : ℕ} (hd : 1 < d) (hdw : d ∣ w) {t : ℕ} (ht : t < w) :
    (if t % d = 0 then t + (d - 1) else t - 1) < w := by
  obtain ⟨m, hm⟩ := hdw
  by_cases h0 : t % d = 0
  · rw [if_pos h0]
    have hdiv : t = d * (t / d) := by
      have := Nat.div_add_mod t d
      omega
    have hqm : t / d < m := by
      rw [hm, hdiv] at ht
      exact (Nat.mul_lt_mul_left (by omega)).mp ht
    have hle : d * (t / d + 1) ≤ d * m := Nat.mul_le_mul_left d (by omega)
    rw [Nat.mul_add, mul_one] at hle
    omega
  · rw [if_neg h0]
    omega

private theorem unshift_mod_lt {w d : ℕ} (hd : 1 < d) (hdw : d ∣ w) {t : ℕ} (ht : t < w) :
    (if t % d = d - 1 then t - (d - 1) else t + 1) < w := by
  obtain ⟨m, hm⟩ := hdw
  by_cases hlast : t % d = d - 1
  · rw [if_pos hlast]
    omega
  · rw [if_neg hlast]
    have hdiv : t = d * (t / d) + t % d := (Nat.div_add_mod t d).symm
    have hqm : t / d < m := by
      have h1 : d * (t / d) ≤ t := by omega
      have h2 : d * (t / d) < d * m := lt_of_le_of_lt h1 (hm ▸ ht)
      exact (Nat.mul_lt_mul_left (by omega)).mp h2
    have hrem : t % d < d - 1 := by
      have := Nat.mod_lt t (by omega : 0 < d)
      omega
    have hle : d * (t / d + 1) ≤ d * m := Nat.mul_le_mul_left d (by omega)
    rw [Nat.mul_add, mul_one] at hle
    omega

private theorem unshift_shift {d : ℕ} (hd : 1 < d) (t : ℕ) :
    (let s := if t % d = 0 then t + (d - 1) else t - 1
     if s % d = d - 1 then s - (d - 1) else s + 1) = t := by
  dsimp only
  by_cases h0 : t % d = 0
  · rw [if_pos h0]
    have hmod : (t + (d - 1)) % d = d - 1 := by
      rw [Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos hmod]
    omega
  · rw [if_neg h0]
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simp at h0
      · exact htpos
    have hmod : (t - 1) % d = t % d - 1 := by
      have hdiv : t = d * (t / d) + t % d := (Nat.div_add_mod t d).symm
      have hrem : 1 ≤ t % d := Nat.pos_of_ne_zero h0
      have hsub : t - 1 = d * (t / d) + (t % d - 1) := by omega
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt t (by omega : 0 < d); omega)]
    have hne : (t - 1) % d ≠ d - 1 := by
      rw [hmod]
      have := Nat.mod_lt t (by omega : 0 < d)
      omega
    rw [if_neg hne]
    omega

private theorem shift_unshift {d : ℕ} (hd : 1 < d) (t : ℕ) :
    (let u := if t % d = d - 1 then t - (d - 1) else t + 1
     if u % d = 0 then u + (d - 1) else u - 1) = t := by
  dsimp only
  by_cases hlast : t % d = d - 1
  · rw [if_pos hlast]
    have htge : d - 1 ≤ t := by
      have := Nat.div_add_mod t d
      omega
    have hsub : t - (d - 1) = d * (t / d) := by
      have := Nat.div_add_mod t d
      omega
    have hmod : (t - (d - 1)) % d = 0 := by
      rw [hsub, Nat.mul_mod_right]
    rw [if_pos hmod]
    omega
  · rw [if_neg hlast]
    have hrem : t % d < d - 1 := by
      have := Nat.mod_lt t (by omega : 0 < d)
      omega
    have hmod : (t + 1) % d = t % d + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d), Nat.mod_eq_of_lt (by omega)]
    have hne : (t + 1) % d ≠ 0 := by rw [hmod]; omega
    rw [if_neg hne]
    omega

private theorem shift_inj {d : ℕ} (hd : 1 < d) {a b : ℕ}
    (h : (if a % d = 0 then a + (d - 1) else a - 1) =
         (if b % d = 0 then b + (d - 1) else b - 1)) : a = b := by
  have h1 := congrArg (fun s => if s % d = d - 1 then s - (d - 1) else s + 1) h
  simpa only [unshift_shift hd] using h1

private theorem add_one_mod_eq_one_iff {x d : ℕ} (hd : 1 < d) :
    (x + 1) % d = 1 ↔ x % d = 0 := by
  constructor
  · intro h
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd] at h
    have hlt : x % d < d := Nat.mod_lt x (by omega)
    by_cases hlast : x % d = d - 1
    · have : x % d + 1 = d := by omega
      rw [this, Nat.mod_self] at h
      exact absurd h (by omega)
    · have hlt1 : x % d + 1 < d := by omega
      rw [Nat.mod_eq_of_lt hlt1] at h
      omega
  · intro hz
    rw [Nat.add_mod, hz, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd]

private theorem shift_iff_mod {n w d : ℕ} (hw : w ≤ n) (hd : 1 < d)
    (hdw : d ∣ w) {t : ℕ} (ht : t < w) (j : ℕ) :
    (j + (n - t)) % d = 0 ↔
      (j + (n - (if t % d = 0 then t + (d - 1) else t - 1))) % d = 1 := by
  have hlt_s : (if t % d = 0 then t + (d - 1) else t - 1) < w := shift_mod_lt hd hdw ht
  have htn : t ≤ n := le_of_lt (lt_of_lt_of_le ht hw)
  by_cases h0 : t % d = 0
  · rw [if_pos h0] at hlt_s ⊢
    have hle : t + (d - 1) ≤ n := le_of_lt (lt_of_lt_of_le hlt_s hw)
    have hsum : (j + (n - (t + (d - 1)))) + d = j + (n - t) + 1 := by omega
    have hmod : (j + (n - (t + (d - 1)))) % d = (j + (n - t) + 1) % d := by
      rw [← Nat.add_mod_right _ d, hsum]
    rw [hmod]
    exact (add_one_mod_eq_one_iff hd).symm
  · rw [if_neg h0] at hlt_s ⊢
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simp at h0
      · exact htpos
    have hsum : j + (n - (t - 1)) = j + (n - t) + 1 := by omega
    rw [hsum]
    exact (add_one_mod_eq_one_iff hd).symm

private theorem sum_mod_eq {n w d : ℕ} (hw : w ≤ n) (hd : 1 < d) (hdn : d ∣ n)
    (hdw : d ∣ w) (j : Fin n) :
    (∑ i : Fin n, if i.val % d = 0 then cyclicBand n w i j else 0) =
      (∑ i : Fin n, if i.val % d = 1 then cyclicBand n w i j else 0) := by
  have hsum_eq : ∀ r : ℕ,
      (∑ i : Fin n, if i.val % d = r then cyclicBand n w i j else 0) =
        ∑ t ∈ Finset.range w, if (j.val + (n - t)) % d = r then (1 : ℤ) else 0 := by
    intro r
    calc (∑ i : Fin n, if i.val % d = r then cyclicBand n w i j else 0)
        = ∑ i : Fin n, ∑ t ∈ Finset.range w,
            if i.val % d = r ∧ (i.val + t) % n = j.val then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [cyclicBand_eq_sum_range hw i j]
          by_cases hr : i.val % d = r
          · simp [hr]
          · simp [hr]
      _ = ∑ t ∈ Finset.range w, ∑ i : Fin n,
            if i.val % d = r ∧ (i.val + t) % n = j.val then (1 : ℤ) else 0 :=
          Finset.sum_comm
      _ = ∑ t ∈ Finset.range w, if (j.val + (n - t)) % d = r then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_range] at ht
          have hnpos : 0 < n := by omega
          let i₀ : Fin n := ⟨(j.val + (n - t)) % n, Nat.mod_lt _ hnpos⟩
          have hi₀_mod : (i₀.val + t) % n = j.val := by
            have htn : t ≤ n := le_of_lt (lt_of_lt_of_le ht hw)
            dsimp only [i₀]
            rw [Nat.mod_add_mod, show j.val + (n - t) + t = j.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          have hi₀_d : i₀.val % d = (j.val + (n - t)) % d := Nat.mod_mod_of_dvd _ hdn
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀_mod, hi₀_d]
          · intro i _ hne
            have hnot : (i.val + t) % n ≠ j.val := by
              intro heq
              apply hne
              ext
              have htn : t ≤ n := le_of_lt (lt_of_lt_of_le ht hw)
              calc i.val = (i.val + n) % n := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
                _ = ((i.val + t) + (n - t)) % n := by congr 1; omega
                _ = ((i.val + t) % n + (n - t) % n) % n := by rw [Nat.add_mod]
                _ = (j.val + (n - t) % n) % n := by rw [heq]
                _ = (j.val % n + (n - t) % n) % n := by rw [Nat.mod_eq_of_lt j.isLt]
                _ = (j.val + (n - t)) % n := by rw [← Nat.add_mod]
                _ = i₀.val := rfl
            simp [hnot]
          · intro hmem
            exact absurd (Finset.mem_univ i₀) hmem
  rw [hsum_eq 0, hsum_eq 1]
  let f : ℕ → ℕ := fun t => if t % d = 0 then t + (d - 1) else t - 1
  refine Finset.sum_bij (fun t _ => f t) ?_ ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_range.mpr (shift_mod_lt hd hdw (Finset.mem_range.mp ht))
  · intro a _ b _ hab
    exact shift_inj hd hab
  · intro s hs
    rw [Finset.mem_range] at hs
    refine ⟨if s % d = d - 1 then s - (d - 1) else s + 1,
      Finset.mem_range.mpr (unshift_mod_lt hd hdw hs), ?_⟩
    exact shift_unshift hd s
  · intro t ht
    rw [Finset.mem_range] at ht
    by_cases h : (j.val + (n - t)) % d = 0
    · have h' : (j.val + (n - f t)) % d = 1 := (shift_iff_mod hw hd hdw ht j.val).mp h
      simp [h, h']
    · have h' : (j.val + (n - f t)) % d ≠ 1 :=
        fun h1 => h ((shift_iff_mod hw hd hdw ht j.val).mpr h1)
      simp [h, h']

end OMA.Proof_mo_324534

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw2 hwn hgcd
  let d := Nat.gcd n w
  have hd : 1 < d := hgcd
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  have hnpos : 0 < n := lt_of_lt_of_le (by omega) hwn
  let A := OMA.S_mo_324534.cyclicBand n w
  let i₀ : Fin n := ⟨0, hnpos⟩
  let c : Fin n → ℤ := fun i => if i.val % d = 0 then 1 else if i.val % d = 1 then -1 else 0
  have hdet_eq : (A.updateRow i₀ (A i₀ + ∑ k ∈ Finset.univ.erase i₀, c k • A k)).det = A.det :=
    OMA.Proof_mo_324534.det_updateRow_add_sum A i₀ (Finset.univ.erase i₀)
      (Finset.notMem_erase i₀ Finset.univ) c
  have hrow0 : A i₀ + ∑ k ∈ Finset.univ.erase i₀, c k • A k = 0 := by
    ext j
    have hi₀c : c i₀ = 1 := by simp [c, i₀]
    have hsum : (A i₀ + ∑ k ∈ Finset.univ.erase i₀, c k • A k) j =
        ∑ k : Fin n, c k * A k j := by
      have := Finset.add_sum_erase Finset.univ (fun k => c k * A k j) (Finset.mem_univ i₀)
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← this, hi₀c, one_mul]
    rw [hsum, Pi.zero_apply]
    have hsplit : (∑ k : Fin n, c k * A k j) =
        (∑ k : Fin n, if k.val % d = 0 then A k j else 0) -
        (∑ k : Fin n, if k.val % d = 1 then A k j else 0) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h0 : k.val % d = 0
      · simp [c, h0]
      · by_cases h1 : k.val % d = 1
        · simp [c, h1]
        · simp [c, h0, h1]
    rw [hsplit, OMA.Proof_mo_324534.sum_mod_eq hwn hd hdn hdw j, sub_self]
  rw [← hdet_eq, hrow0]
  exact Matrix.det_eq_zero_of_row_eq_zero i₀ (fun _ => rfl)
