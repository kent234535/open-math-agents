import OMAStatements.S_mo_335006

open OMA.S_mo_335006

/-! ### Section 1: Modular arithmetic helpers for prime `q` -/

private lemma mod_add_cancel_right {q x y c : Nat}
    (hx : x < q) (hy : y < q) (h : (x + c) % q = (y + c) % q) : x = y := by
  have h1 : ((x + c) + (q - c % q)) % q = ((y + c) + (q - c % q)) % q := by
    rw [Nat.add_mod (x + c), Nat.add_mod (y + c), h]
  have hc : (c + (q - c % q)) % q = 0 := by
    have hq : 0 < q := by omega
    have hmod : c % q < q := Nat.mod_lt c hq
    have hdiv : q * (c / q) + c % q = c := Nat.div_add_mod c q
    have hsum : c + (q - c % q) = q * (c / q + 1) := by
      calc
        c + (q - c % q) = (q * (c / q) + c % q) + (q - c % q) := by rw [hdiv]
        _ = q * (c / q) + q := by omega
        _ = q * (c / q + 1) := by ring
    rw [hsum, Nat.mul_mod_right]
  have hL : ((x + c) + (q - c % q)) % q = x := by
    rw [Nat.add_assoc, Nat.add_mod, hc, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  have hR : ((y + c) + (q - c % q)) % q = y := by
    rw [Nat.add_assoc, Nat.add_mod, hc, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hy]
  rw [hL, hR] at h1
  exact h1

private lemma mod_mul_cancel_prime {q x y m : Nat} (hq : Nat.Prime q)
    (hx : x < q) (hy : y < q) (hm0 : 0 < m) (hmq : m < q)
    (h : (x * m) % q = (y * m) % q) : x = y := by
  have hnotdvd : ¬ (q ∣ m) := fun hd => by
    have := Nat.eq_zero_of_dvd_of_lt hd hmq
    omega
  rcases Nat.le_total x y with hxy | hyx
  · have hdiff : ((y - x) * m) % q = 0 := by
      have heq : x * m + (y - x) * m = y * m := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hxy]
      have h0 : ((x * m) + ((y - x) * m) % q) % q = ((x * m) + 0) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, heq, Nat.add_zero, h]
      have hlt : ((y - x) * m) % q < q := Nat.mod_lt _ hq.pos
      have hlt0 : 0 < q := hq.pos
      rw [Nat.add_comm (x * m), Nat.add_comm (x * m)] at h0
      exact mod_add_cancel_right hlt hlt0 h0
    have hdvd : q ∣ (y - x) * m := Nat.dvd_of_mod_eq_zero hdiff
    rcases hq.dvd_mul.mp hdvd with hdyx | hdm
    · have : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdyx (by omega)
      omega
    · exact absurd hdm hnotdvd
  · have hdiff : ((x - y) * m) % q = 0 := by
      have heq : y * m + (x - y) * m = x * m := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hyx]
      have h0 : ((y * m) + ((x - y) * m) % q) % q = ((y * m) + 0) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, heq, Nat.add_zero, h]
      have hlt : ((x - y) * m) % q < q := Nat.mod_lt _ hq.pos
      have hlt0 : 0 < q := hq.pos
      rw [Nat.add_comm (y * m), Nat.add_comm (y * m)] at h0
      exact mod_add_cancel_right hlt hlt0 h0
    have hdvd : q ∣ (x - y) * m := Nat.dvd_of_mod_eq_zero hdiff
    rcases hq.dvd_mul.mp hdvd with hdxy | hdm
    · have : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdxy (by omega)
      omega
    · exact absurd hdm hnotdvd

private lemma exists_mod_inv_prime {q : Nat} (hq : Nat.Prime q) :
    ∀ b : Nat, 0 < b → b < q → ∃ u : Nat, u < q ∧ (u * b) % q = 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb0 hbq
    by_cases hb1 : b = 1
    · subst hb1
      exact ⟨1, hq.one_lt, by rw [Nat.one_mul, Nat.mod_eq_of_lt hq.one_lt]⟩
    · set r : Nat := q % b
      have hrlt : r < b := Nat.mod_lt q hb0
      have hr0 : 0 < r := by
        by_contra hle
        have hrzero : r = 0 := by omega
        have hdvd : b ∣ q := Nat.dvd_of_mod_eq_zero hrzero
        rcases hq.eq_one_or_self_of_dvd b hdvd with h1 | hself
        · exact hb1 h1
        · omega
      rcases ih r hrlt hr0 (by omega) with ⟨v, _hvq, hvr⟩
      set t : Nat := q / b
      have ht_le : t ≤ q := Nat.div_le_self q b
      have hdiv : b * t + r = q := Nat.div_add_mod q b
      let u : Nat := (v * (q - t)) % q
      refine ⟨u, Nat.mod_lt _ hq.pos, ?_⟩
      have hqtb : ((q - t) * b) % q = r := by
        have hlt_r : r < q := by omega
        have hlt_L : ((q - t) * b) % q < q := Nat.mod_lt _ hq.pos
        refine mod_add_cancel_right hlt_L hlt_r (c := b * t) ?_
        have hL : (((q - t) * b) % q + b * t) % q = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hmul : (q - t) * b + b * t = q * b := by
            calc
              (q - t) * b + b * t = (q - t) * b + t * b := by rw [Nat.mul_comm b t]
              _ = (q - t + t) * b := (Nat.add_mul (q - t) t b).symm
              _ = q * b := by rw [Nat.sub_add_cancel ht_le]
          rw [hmul, Nat.mul_mod_right]
        have hR : (r + b * t) % q = 0 := by
          rw [Nat.add_comm, hdiv, Nat.mod_self]
        rw [hL, hR]
      dsimp [u]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
      rw [Nat.mul_mod v ((q - t) * b), hqtb, Nat.mod_eq_of_lt _hvq, hvr]

private lemma affElem_ext {q : Nat} {g h : AffElem q}
    (ha : g.a.val = h.a.val) (hb : g.b.val = h.b.val) : g = h := by
  cases g with
  | mk ga gb gha =>
    cases h with
    | mk ha' hb' hha =>
      have h1 : ga = ha' := Fin.ext ha
      have h2 : gb = hb' := Fin.ext hb
      subst h1
      subst h2
      rfl

/-! ### Section 2: Proof of Part 1 (`[Aff(𝔽_q), Aff(𝔽_q)] = T`) -/

private lemma isCommutator_isTranslation {q : Nat} (hq : Nat.Prime q) {k : AffElem q}
    (hk : IsCommutator hq k) : IsTranslation k := by
  rcases hk with ⟨g, h, hgh⟩
  have ha_eq : (affMul hq g h).a.val = (affMul hq (affMul hq k h) g).a.val :=
    congrArg (fun x => x.a.val) hgh
  simp only [affMul] at ha_eq
  set m : Nat := (h.a.val * g.a.val) % q
  have hm0 : 0 < m := by
    by_contra hmle
    have hmzero : m = 0 := by omega
    have hdvd : q ∣ h.a.val * g.a.val := Nat.dvd_of_mod_eq_zero hmzero
    rcases hq.dvd_mul.mp hdvd with hha | hga
    · exact h.ha (Nat.eq_zero_of_dvd_of_lt hha h.a.isLt)
    · exact g.ha (Nat.eq_zero_of_dvd_of_lt hga g.a.isLt)
  have hmq : m < q := Nat.mod_lt _ hq.pos
  have hL : (g.a.val * h.a.val) % q = (1 * m) % q := by
    dsimp [m]
    rw [Nat.one_mul, Nat.mod_mod, Nat.mul_comm]
  have hR : ((k.a.val * h.a.val) % q * g.a.val) % q = (k.a.val * m) % q := by
    calc
      ((k.a.val * h.a.val) % q * g.a.val) % q
          = ((k.a.val * h.a.val) * g.a.val) % q := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (k.a.val * (h.a.val * g.a.val)) % q := by rw [Nat.mul_assoc]
      _ = (k.a.val * m) % q := by
            dsimp [m]
            rw [Nat.mul_mod k.a.val, Nat.mod_eq_of_lt k.a.isLt]
  rw [hL, hR] at ha_eq
  exact (mod_mul_cancel_prime hq hq.one_lt k.a.isLt hm0 hmq ha_eq).symm

private lemma inCommSubgroup_isTranslation {q : Nat} (hq : Nat.Prime q) {g : AffElem q}
    (hg : InCommSubgroup hq g) : IsTranslation g := by
  induction hg with
  | one => rfl
  | of_comm hcomm => exact isCommutator_isTranslation hq hcomm
  | mul _ _ ih1 ih2 =>
    show (affMul hq _ _).a.val = 1
    simp only [affMul, IsTranslation] at ih1 ih2 ⊢
    rw [ih1, ih2, Nat.one_mul, Nat.mod_eq_of_lt hq.one_lt]

private lemma isTranslation_isCommutator {q : Nat} (hq : Nat.Prime q) (hodd : q % 2 = 1)
    {k : AffElem q} (hk : IsTranslation k) : IsCommutator hq k := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  let g : AffElem q := ⟨⟨q - 1, by omega⟩, ⟨0, hq.pos⟩, show q - 1 ≠ 0 by omega⟩
  let cVal : Nat := (((q + 1) / 2) * (q - k.b.val)) % q
  let h : AffElem q := ⟨⟨1, hq.one_lt⟩, ⟨cVal, Nat.mod_lt _ hq.pos⟩, Nat.one_ne_zero⟩
  refine ⟨g, h, affElem_ext ?_ ?_⟩
  · simp only [affMul, g, h, IsTranslation] at hk ⊢
    rw [hk, Nat.one_mul, Nat.mod_eq_of_lt hq.one_lt, Nat.one_mul, Nat.mul_one]
  · simp only [affMul, g, h, IsTranslation] at hk ⊢
    rw [hk, Nat.one_mul, Nat.mod_eq_of_lt hq.one_lt, Nat.mul_zero, Nat.zero_add,
      Nat.add_zero, Nat.one_mul, Nat.mod_mod]
    have hL_lt : ((q - 1) * cVal) % q < q := Nat.mod_lt _ hq.pos
    have hR_lt : (cVal + k.b.val) % q < q := Nat.mod_lt _ hq.pos
    refine mod_add_cancel_right (c := cVal) hL_lt hR_lt ?_
    have hLsum : (((q - 1) * cVal) % q + cVal) % q = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hmul : (q - 1) * cVal + cVal = q * cVal := by
        calc
          (q - 1) * cVal + cVal = (q - 1) * cVal + 1 * cVal := by rw [Nat.one_mul]
          _ = (q - 1 + 1) * cVal := (Nat.add_mul (q - 1) 1 cVal).symm
          _ = q * cVal := by rw [Nat.sub_add_cancel (by omega)]
      rw [hmul, Nat.mul_mod_right]
    have hRsum : ((cVal + k.b.val) % q + cVal) % q = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hrearr : (cVal + k.b.val) + cVal = 2 * cVal + k.b.val := by omega
      rw [hrearr]
      have h2c : (2 * cVal + k.b.val) % q = (2 * (((q + 1) / 2) * (q - k.b.val)) + k.b.val) % q := by
        dsimp [cVal]
        rw [Nat.add_mod, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [h2c]
      have h2half : 2 * ((q + 1) / 2) = q + 1 := by omega
      have hkb : k.b.val < q := k.b.isLt
      have hdiv : 2 * (((q + 1) / 2) * (q - k.b.val)) + k.b.val = q * (q - k.b.val + 1) := by
        rw [← Nat.mul_assoc, h2half]
        calc
          (q + 1) * (q - k.b.val) + k.b.val
              = q * (q - k.b.val) + (q - k.b.val) + k.b.val := by
                rw [Nat.add_mul, Nat.one_mul]
          _ = q * (q - k.b.val) + ((q - k.b.val) + k.b.val) := by rw [Nat.add_assoc]
          _ = q * (q - k.b.val) + q := by rw [Nat.sub_add_cancel (by omega)]
          _ = q * (q - k.b.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      rw [hdiv, Nat.mul_mod_right]
    rw [hLsum, hRsum]

private theorem part1_proof : Part1 := by
  intro q hq hodd g
  constructor
  · constructor
    · exact inCommSubgroup_isTranslation hq
    · intro ht
      exact InCommSubgroup.of_comm (isTranslation_isCommutator hq hodd ht)
  · exact isTranslation_isCommutator hq hodd

/-! ### Section 3: Proof of Part 2 (Single `q`-cycle monodromy) -/

private lemma affActIter_translation {q : Nat} (hq : Nat.Prime q) {g : AffElem q}
    (ht : IsTranslation g) (n : Nat) (x : Fin q) :
    (affActIter hq g n x).val = (x.val + n * g.b.val) % q := by
  induction n with
  | zero =>
    simp only [affActIter, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
  | succ n ih =>
    simp only [affActIter, affAct]
    rw [ht, Nat.one_mul, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
      Nat.succ_mul]

private theorem part2_proof : Part2 := by
  intro q hq _hodd g hg hbne
  have ht : IsTranslation g := inCommSubgroup_isTranslation hq hg
  have hb0 : 0 < g.b.val := by omega
  have hbq : g.b.val < q := g.b.isLt
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rcases exists_mod_inv_prime hq g.b.val hb0 hbq with ⟨u, _huq, hub⟩
    let n : Nat := (u * (q + y.val - x.val)) % q
    refine ⟨n, Nat.mod_lt _ hq.pos, Fin.ext ?_⟩
    rw [affActIter_translation hq ht n x]
    have hnb : (n * g.b.val) % q = (q + y.val - x.val) % q := by
      dsimp [n]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      calc
        (u * (q + y.val - x.val) * g.b.val) % q
            = ((u * g.b.val) * (q + y.val - x.val)) % q := by
              congr 1; ring
        _ = ((u * g.b.val) % q * ((q + y.val - x.val) % q)) % q := Nat.mul_mod _ _ _
        _ = (1 * ((q + y.val - x.val) % q)) % q := by rw [hub]
        _ = (q + y.val - x.val) % q := by rw [Nat.one_mul, Nat.mod_mod]
    rw [Nat.add_mod, hnb, ← Nat.add_mod]
    have hxlt : x.val < q := x.isLt
    have hsum : x.val + (q + y.val - x.val) = q + y.val := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt y.isLt]
  · intro x
    refine Fin.ext ?_
    rw [affActIter_translation hq ht q x, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
  · intro x n hn0 hnq heq
    have hval := congrArg Fin.val heq
    rw [affActIter_translation hq ht n x] at hval
    have hzero : (n * g.b.val) % q = 0 := by
      have h1 : ((n * g.b.val) % q + x.val) % q = (0 + x.val) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm, hval, Nat.zero_add,
          Nat.mod_eq_of_lt x.isLt]
      exact mod_add_cancel_right (Nat.mod_lt _ hq.pos) hq.pos h1
    have hdvd : q ∣ n * g.b.val := Nat.dvd_of_mod_eq_zero hzero
    rcases hq.dvd_mul.mp hdvd with hdn | hdb
    · have := Nat.eq_zero_of_dvd_of_lt hdn hnq
      omega
    · have := Nat.eq_zero_of_dvd_of_lt hdb hbq
      omega

/-! ### Section 4: Proof of Part 3 (Riemann–Hurwitz & Prym dimension) -/

private lemma sumFinNat_sub_one {r : Nat} (e : Fin r → Nat) (he : ∀ i, 1 ≤ e i) :
    sumFinNat (fun i => e i - 1) + r = sumFinNat e := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [sumFinNat]
    have hprev := ih (fun i => e i.castSucc) (fun i => he i.castSucc)
    have hlast := he (Fin.last r)
    omega

private theorem part3_proof : Part3 := by
  intro q g hq1 hodd hg1
  constructor
  · intro g_unram hrh hgu1
    have hmul : q * (2 * g - 2) = 2 * (q * (g - 1)) := by
      have : 2 * g - 2 = 2 * (g - 1) := by omega
      rw [this]
      ring
    have hgu : g_unram = q * (g - 1) + 1 := by omega
    refine ⟨hgu, ?_⟩
    rw [hgu]
    have hsub : q * (g - 1) + 1 - g = (q - 1) * (g - 1) := by
      have h1 : q * (g - 1) = (q - 1) * (g - 1) + (g - 1) := by
        calc
          q * (g - 1) = (q - 1 + 1) * (g - 1) := by rw [Nat.sub_add_cancel hq1]
          _ = (q - 1) * (g - 1) + 1 * (g - 1) := Nat.add_mul (q - 1) 1 (g - 1)
          _ = (q - 1) * (g - 1) + (g - 1) := by rw [Nat.one_mul]
      omega
    exact hsub
  · intro r g' e hr1 hg'1 he hsum hrh
    have hram : sumFinNat (fun i => e i - 1) = q - r := by
      have h1 := sumFinNat_sub_one e he
      omega
    have hrq : r ≤ q := by
      have h1 := sumFinNat_sub_one e he
      omega
    have h2g' : 2 * (g' - g) = 2 * (q - 1) * (g - 1) + (q - r) := by
      have hmul1 : q * (2 * g - 2) = 2 * q * (g - 1) := by
        have : 2 * g - 2 = 2 * (g - 1) := by omega
        rw [this]
        ring
      have hmul2 : 2 * q * (g - 1) = 2 * (q - 1) * (g - 1) + 2 * (g - 1) := by
        calc
          2 * q * (g - 1) = 2 * (q - 1 + 1) * (g - 1) := by rw [Nat.sub_add_cancel hq1]
          _ = 2 * (q - 1) * (g - 1) + 2 * (g - 1) := by ring
      omega
    have hiff : 2 * (g' - g) = (2 * g - 1) * (q - 1) ↔ r = 1 := by
      have htarget : (2 * g - 1) * (q - 1) = 2 * (q - 1) * (g - 1) + (q - 1) := by
        have h2g : 2 * g - 1 = 2 * (g - 1) + 1 := by omega
        rw [h2g]
        ring
      rw [h2g', htarget]
      omega
    refine ⟨hram, h2g', hiff, ?_⟩
    intro hr
    have hqhalf : 2 * ((q - 1) / 2) = q - 1 := by omega
    have hprym_prod : (2 * g - 1) * (q - 1) = 2 * ((2 * g - 1) * ((q - 1) / 2)) := by
      calc
        (2 * g - 1) * (q - 1) = (2 * g - 1) * (2 * ((q - 1) / 2)) :=
          congrArg ((2 * g - 1) * ·) hqhalf.symm
        _ = 2 * ((2 * g - 1) * ((q - 1) / 2)) := by ring
    have hprym : g' - g = (2 * g - 1) * ((q - 1) / 2) := by
      have h1 : 2 * (g' - g) = (2 * g - 1) * (q - 1) := hiff.mpr hr
      omega
    have hg'_val : g' = q * g - (q - 1) / 2 := by
      have h4 : g + (2 * g - 1) * ((q - 1) / 2) + (q - 1) / 2 = q * g := by
        have h2g : 2 * g - 1 + 1 = 2 * g := by omega
        calc
          g + (2 * g - 1) * ((q - 1) / 2) + (q - 1) / 2
              = g + ((2 * g - 1) + 1) * ((q - 1) / 2) := by ring
          _ = g + (2 * g) * ((q - 1) / 2) := by rw [h2g]
          _ = g + g * (2 * ((q - 1) / 2)) := by ring
          _ = g + g * (q - 1) := by rw [hqhalf]
          _ = g * (1 + (q - 1)) := by ring
          _ = g * q := by rw [Nat.add_comm, Nat.sub_add_cancel hq1]
          _ = q * g := Nat.mul_comm g q
      have hge : g ≤ g' := by
        have hmul1 : q * (2 * g - 2) = 2 * q * (g - 1) := by
          have : 2 * g - 2 = 2 * (g - 1) := by omega
          rw [this]; ring
        have hmul2 : 2 * (g - 1) ≤ 2 * q * (g - 1) := by
          calc
            2 * (g - 1) = 2 * 1 * (g - 1) := by ring
            _ ≤ 2 * q * (g - 1) := Nat.mul_le_mul_right (g - 1) (by omega)
        omega
      omega
    have hgap : (g' - g) - (q - 1) * (g - 1) = (q - 1) / 2 := by
      rw [hprym]
      have hmul : (2 * g - 1) * ((q - 1) / 2) = (q - 1) * (g - 1) + (q - 1) / 2 := by
        have h2g : 2 * g - 1 = 2 * (g - 1) + 1 := by omega
        rw [h2g]
        calc
          (2 * (g - 1) + 1) * ((q - 1) / 2)
              = (2 * ((q - 1) / 2)) * (g - 1) + (q - 1) / 2 := by ring
          _ = (q - 1) * (g - 1) + (q - 1) / 2 := by rw [hqhalf]
      omega
    exact ⟨hg'_val, hprym, hgap⟩

/-! ### Section 5: Proof of Part 4 (Prym splitting & torsion counterexample) -/

private theorem part4_proof : Part4 := by
  constructor
  · intro V W SV SW pull push q hq hcomp
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqinv : (q : ℚ)⁻¹ * (q : ℚ) = 1 := inv_mul_cancel₀ hq0
    constructor
    · intro v₁ v₂ heq
      have hpush : push.toFun (pull.toFun v₁) = push.toFun (pull.toFun v₂) :=
        congrArg push.toFun heq
      rw [hcomp v₁, hcomp v₂] at hpush
      have hsmul := congrArg (SV.smul (q : ℚ)⁻¹) hpush
      rw [SV.smul_smul, SV.smul_smul, hqinv, SV.one_smul, SV.one_smul] at hsmul
      exact hsmul
    · intro w
      let v : V := SV.smul (q : ℚ)⁻¹ (push.toFun w)
      let p : W := SW.add (SW.neg (pull.toFun v)) w
      have hw : w = SW.add (pull.toFun v) p := by
        dsimp [p]
        rw [← SW.add_assoc, SW.add_neg, SW.zero_add]
      have hp : push.toFun p = SV.zero := by
        dsimp [p, v]
        rw [push.map_add, push.map_neg, pull.map_smul, push.map_smul, hcomp,
          SV.smul_smul, hqinv, SV.one_smul, SV.neg_add]
      refine ⟨v, p, hw, hp, ?_⟩
      intro v' p' hw' hp'
      have hpush_w : push.toFun w = SV.smul (q : ℚ) v' := by
        calc
          push.toFun w = push.toFun (SW.add (pull.toFun v') p') := by rw [← hw']
          _ = SV.add (push.toFun (pull.toFun v')) (push.toFun p') := push.map_add _ _
          _ = SV.add (SV.smul (q : ℚ) v') SV.zero := by rw [hcomp, hp']
          _ = SV.smul (q : ℚ) v' := SV.add_zero _
      have hv' : v' = v := by
        dsimp [v]
        rw [hpush_w, SV.smul_smul, hqinv, SV.one_smul]
      have hp'_eq : p' = p := by
        have hadd : SW.add (pull.toFun v) p' = SW.add (pull.toFun v) p := by
          rw [← hv', ← hw', hw, hv']
        have hcancel := congrArg (SW.add (SW.neg (pull.toFun v))) hadd
        rw [← SW.add_assoc, ← SW.add_assoc, SW.neg_add, SW.zero_add, SW.zero_add] at hcancel
        exact hcancel
      exact ⟨hv', hp'_eq⟩
  · intro q hq2
    refine ⟨fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩, ?_,
      ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl⟩
    · intro x
      simp [Nat.mul_mod_right]
    · intro h
      have := congrArg Fin.val h
      simp at this

theorem OMA.solution : type_of% @OMA.S_mo_335006.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
