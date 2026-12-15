import OMAStatements.S_mo_480752

open OMA.S_mo_480752

namespace OMA.P_mo_480752

/-! ## Section 1: Finite sum helpers -/

private theorem finSumAux_eq_of_eq {r : Nat} {f g : Fin r → Nat}
    (h : ∀ m, f m = g m) : ∀ (k : Nat) (hk : k ≤ r), finSumAux f k hk = finSumAux g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_eq_of_eq h k (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

private theorem finSum_eq_of_eq {r : Nat} {f g : Fin r → Nat}
    (h : ∀ m, f m = g m) : finSum f = finSum g :=
  finSumAux_eq_of_eq h r (Nat.le_refl r)

private theorem finSumAux_zero {r : Nat} {f : Fin r → Nat} :
    ∀ (k : Nat) (hk : k ≤ r), (∀ m : Fin r, m.val < k → f m = 0) → finSumAux f k hk = 0
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    simp only [finSumAux]
    have h1 : finSumAux f k (Nat.le_of_succ_le hk) = 0 :=
      finSumAux_zero k (Nat.le_of_succ_le hk) (fun m hm => h m (Nat.lt_trans hm (Nat.lt_succ_self k)))
    have h2 : f ⟨k, hk⟩ = 0 := h ⟨k, hk⟩ (Nat.lt_succ_self k)
    omega

private theorem finSumAux_ge_term {r : Nat} (f : Fin r → Nat) :
    ∀ (k : Nat) (hk : k ≤ r) (a : Fin r), a.val < k → f a ≤ finSumAux f k hk
  | 0, _, _, ha => by omega
  | k + 1, hk, a, ha => by
    simp only [finSumAux]
    by_cases hEq : a.val = k
    · have haEq : a = ⟨k, hk⟩ := Fin.ext hEq
      rw [haEq]
      omega
    · have hlt : a.val < k := by omega
      have ih := finSumAux_ge_term f k (Nat.le_of_succ_le hk) a hlt
      omega

private theorem finSumAux_ge_two {r : Nat} (f : Fin r → Nat) :
    ∀ (k : Nat) (hk : k ≤ r) (a b : Fin r),
      a ≠ b → a.val < k → b.val < k → f a + f b ≤ finSumAux f k hk
  | 0, _, _, _, _, ha, _ => by omega
  | k + 1, hk, a, b, hab, ha, hb => by
    simp only [finSumAux]
    by_cases haEq : a.val = k
    · have hbLt : b.val < k := by
        have : b.val ≠ k := fun h => hab (Fin.ext (haEq.trans h.symm))
        omega
      have haFin : a = ⟨k, hk⟩ := Fin.ext haEq
      have ih := finSumAux_ge_term f k (Nat.le_of_succ_le hk) b hbLt
      rw [haFin]
      omega
    · by_cases hbEq : b.val = k
      · have haLt : a.val < k := by omega
        have hbFin : b = ⟨k, hk⟩ := Fin.ext hbEq
        have ih := finSumAux_ge_term f k (Nat.le_of_succ_le hk) a haLt
        rw [hbFin]
        omega
      · have haLt : a.val < k := by omega
        have hbLt : b.val < k := by omega
        have ih := finSumAux_ge_two f k (Nat.le_of_succ_le hk) a b hab haLt hbLt
        omega

private theorem finSum_ge_two {r : Nat} (f : Fin r → Nat) (a b : Fin r) (hab : a ≠ b) :
    f a + f b ≤ finSum f :=
  finSumAux_ge_two f r (Nat.le_refl r) a b hab a.isLt b.isLt

private theorem finSumAux_single {r : Nat} (f : Fin r → Nat) (a : Fin r)
    (hzero : ∀ m : Fin r, m ≠ a → f m = 0) :
    ∀ (k : Nat) (hk : k ≤ r), finSumAux f k hk = if a.val < k then f a else 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_single f a hzero k (Nat.le_of_succ_le hk)]
    by_cases hEq : a.val = k
    · have haFin : a = ⟨k, hk⟩ := Fin.ext hEq
      have h1 : ¬ (a.val < k) := by omega
      have h2 : a.val < k + 1 := by omega
      rw [if_neg h1, if_pos h2, haFin, Nat.zero_add]
    · have hne : (⟨k, hk⟩ : Fin r) ≠ a := fun h => hEq (congrArg Fin.val h).symm
      rw [hzero ⟨k, hk⟩ hne]
      by_cases hlt : a.val < k
      · have hlt2 : a.val < k + 1 := by omega
        simp [hlt, hlt2]
      · have hlt2 : ¬ (a.val < k + 1) := by omega
        simp [hlt, hlt2]

private theorem finSum_single {r : Nat} (f : Fin r → Nat) (a : Fin r)
    (hzero : ∀ m : Fin r, m ≠ a → f m = 0) :
    finSum f = f a := by
  unfold finSum
  rw [finSumAux_single f a hzero r (Nat.le_refl r)]
  simp [a.isLt]

/-! ## Section 2: General obstructions (Part 1) -/

private theorem adjoint_not_invertible (F : FusionRing) (A : Fin F.rank)
    (hA : AdjointProp F A) : ¬ Invertible F A := by
  intro hInv
  rcases hA with ⟨hNe, hDual, hN⟩
  have h1 := hInv A
  rw [hDual] at h1
  simp only [hNe, ite_false] at h1
  omega

private theorem adjoint_sum_ge_two (F : FusionRing) (A : Fin F.rank)
    (hA : AdjointProp F A) : finSum (fun k => F.N A A k) ≥ 2 := by
  rcases hA with ⟨hNe, hDual, hN⟩
  have hUnit : F.N A A F.unit = 1 := by
    rw [F.frobenius_left A A F.unit, hDual, F.unit_mul_right A A]
    simp
  have hGe := finSum_ge_two (fun k => F.N A A k) F.unit A (Ne.symm hNe)
  omega

private theorem adjoint_grading_trivial (F : FusionRing) (A : Fin F.rank)
    (hA : AdjointProp F A) (G : GradingGroup) (g : FusionGrading F G) :
    g.deg A = G.one := by
  rcases hA with ⟨_, _, hN⟩
  have hMul : G.mul (g.deg A) (g.deg A) = g.deg A := g.deg_mul A A A (by omega)
  have hStep : G.mul (G.inv (g.deg A)) (G.mul (g.deg A) (g.deg A)) =
      G.mul (G.inv (g.deg A)) (g.deg A) := congrArg (G.mul (G.inv (g.deg A))) hMul
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at hStep
  exact hStep

private theorem pointed_no_adjoint (F : FusionRing) (hP : Pointed F) (A : Fin F.rank) :
    ¬ AdjointProp F A :=
  fun hA => adjoint_not_invertible F A hA (hP A)

/-! ## Section 3: Cyclic pointed fusion rings -/

private theorem cyclicDual_dual (n : Nat) (i : Fin n) :
    cyclicDual n (cyclicDual n i) = i := by
  apply Fin.ext
  simp only [cyclicDual]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · have hpos : 0 < i.val := by omega
    have hlt : n - i.val < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : n - (n - i.val) = i.val := by omega
    rw [hsub, Nat.mod_eq_of_lt hi]

private theorem cyclicN_frobenius_left (n : Nat) (i j k : Fin n) :
    cyclicN n i j k = cyclicN n (cyclicDual n i) k j := by
  unfold cyclicN cyclicDual; dsimp only
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  by_cases h1 : (i.val + j.val) % n = k.val
  · have h2 : ((n - i.val) % n + k.val) % n = j.val := by
      have hmod : ((n - i.val) % n + (i.val + j.val) % n) % n =
          ((n - i.val) + (i.val + j.val)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← h1, hmod]
      have hsum : n - i.val + (i.val + j.val) = n + j.val := by omega
      rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
    rw [if_pos h1]; split
    · rfl
    · exact absurd h2 ‹_›
  · have h2 : ((n - i.val) % n + k.val) % n ≠ j.val := by
      intro heq
      apply h1
      have hmod : (i.val + ((n - i.val) % n + k.val) % n) % n =
          (i.val + (n - i.val) + k.val) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
        rw [Nat.add_mod (i.val + (n - i.val) % n), Nat.add_mod i.val, Nat.mod_mod,
            ← Nat.add_mod i.val, ← Nat.add_mod]
      rw [← heq, hmod]
      have hsum : i.val + (n - i.val) + k.val = n + k.val := by omega
      rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
    rw [if_neg h1]; split
    · exact absurd ‹_› h2
    · rfl

private theorem cyclicN_comm (n : Nat) (i j k : Fin n) :
    cyclicN n i j k = cyclicN n j i k := by
  simp only [cyclicN, Nat.add_comm]

private theorem cyclicN_frobenius_right (n : Nat) (i j k : Fin n) :
    cyclicN n i j k = cyclicN n k (cyclicDual n j) i := by
  rw [cyclicN_comm n i j k, cyclicN_frobenius_left n j i k, cyclicN_comm n (cyclicDual n j) k i]

private def mkCyclicRing (n : Nat) (hn : n ≥ 1) : FusionRing where
  rank := n
  unit := ⟨0, hn⟩
  dual := cyclicDual n
  N := cyclicN n
  dual_dual := cyclicDual_dual n
  dual_unit := by
    apply Fin.ext
    simp [cyclicDual]
  unit_mul_left := fun j k => by
    simp only [cyclicN, Nat.zero_add, Nat.mod_eq_of_lt j.isLt]
    by_cases h : j = k
    · subst h; simp
    · have hv : j.val ≠ k.val := fun hv => h (Fin.ext hv)
      simp [h, hv]
  unit_mul_right := fun i k => by
    simp only [cyclicN, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    by_cases h : i = k
    · subst h; simp
    · have hv : i.val ≠ k.val := fun hv => h (Fin.ext hv)
      simp [h, hv]
  assoc := fun i j k l => by
    let a : Fin n := ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩
    let b : Fin n := ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩
    have hL : finSum (fun m => cyclicN n i j m * cyclicN n m k l) =
        cyclicN n i j a * cyclicN n a k l := by
      apply finSum_single
      intro m hm
      have hne : (i.val + j.val) % n ≠ m.val := fun h => hm (Fin.ext h.symm)
      simp [cyclicN, hne]
    have hR : finSum (fun m => cyclicN n i m l * cyclicN n j k m) =
        cyclicN n i b l * cyclicN n j k b := by
      apply finSum_single
      intro m hm
      have hne : (j.val + k.val) % n ≠ m.val := fun h => hm (Fin.ext h.symm)
      simp [cyclicN, hne]
    rw [hL, hR]
    simp only [cyclicN, a, b, ite_true, Nat.one_mul, Nat.mul_one]
    have hEq : ((i.val + j.val) % n + k.val) % n = (i.val + (j.val + k.val) % n) % n := by
      rw [Nat.add_mod ((i.val + j.val) % n), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod i.val ((j.val + k.val) % n), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [hEq]
  frobenius_left := cyclicN_frobenius_left n
  frobenius_right := cyclicN_frobenius_right n

private theorem mkCyclicRing_pointed (n : Nat) (hn : n ≥ 1) : Pointed (mkCyclicRing n hn) := by
  intro i k
  change cyclicN n i (cyclicDual n i) k = if k = ⟨0, hn⟩ then 1 else 0
  simp only [cyclicN, cyclicDual]
  have hi : i.val < n := i.isLt
  have hsum : (i.val + (n - i.val) % n) % n = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i.val + (n - i.val) = n := by omega
    rw [this, Nat.mod_self]
  simp only [hsum]
  by_cases h0 : k = ⟨0, hn⟩
  · subst h0; simp
  · have hv : k.val ≠ 0 := fun hv => h0 (Fin.ext hv)
    have hv' : 0 ≠ k.val := Ne.symm hv
    simp [h0, hv']

/-! ## Section 4: Tambara-Yamagami fusion rings -/

private theorem tyDual_dual (n : Nat) (i : Fin (n + 1)) :
    tyDual n (tyDual n i) = i := by
  apply Fin.ext
  by_cases hi : i.val < n
  · simp only [tyDual, hi, dite_true]
    have hmodlt : (n - i.val) % n < n := Nat.mod_lt _ (by omega)
    simp only [hmodlt, dite_true]
    by_cases h0 : i.val = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    · have hlt : n - i.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsub : n - (n - i.val) = i.val := by omega
      rw [hsub, Nat.mod_eq_of_lt hi]
  · simp only [tyDual, hi, dite_false]
    have hnot : ¬ (n < n) := Nat.lt_irrefl n
    simp only [hnot, dite_false]
    have : i.val = n := by omega
    exact this.symm

private theorem tyN_comm (n : Nat) (i j k : Fin (n + 1)) :
    tyN n i j k = tyN n j i k := by
  simp only [tyN]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [hi, hj, ite_true, Nat.add_comm]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

private theorem tyN_frobenius_left (n : Nat) (i j k : Fin (n + 1)) :
    tyN n i j k = tyN n (tyDual n i) k j := by
  by_cases hi : i.val < n
  · have hdival : (tyDual n i).val = (n - i.val) % n := by
      simp only [tyDual, hi, dite_true]
    have hdmod : (n - i.val) % n < n := Nat.mod_lt _ (by omega)
    by_cases hj : j.val < n
    · by_cases hk : k.val < n
      · simp only [tyN, hi, hj, hk, hdival, hdmod, ite_true, true_and]
        have hEq := cyclicN_frobenius_left n ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
        simp only [cyclicN, cyclicDual] at hEq
        exact hEq
      · have hkn : k.val = n := by omega
        have hjn : j.val ≠ n := by omega
        simp [tyN, hi, hj, hdival, hdmod, hkn, hjn]
    · have hjn : j.val = n := by omega
      by_cases hk : k.val < n
      · have hkn : k.val ≠ n := by omega
        simp [tyN, hi, hk, hdival, hdmod, hjn, hkn]
      · have hkn : k.val = n := by omega
        simp [tyN, hi, hdival, hdmod, hjn, hkn]
  · have hdi : ¬ ((tyDual n i).val < n) := by
      simp only [tyDual, hi, dite_false]
      exact Nat.lt_irrefl n
    by_cases hj : j.val < n <;> by_cases hk : k.val < n
    · have hkn : k.val ≠ n := by omega
      have hjn : j.val ≠ n := by omega
      simp [tyN, hi, hj, hk, hdi, hkn, hjn]
    · have hkn : k.val = n := by omega
      simp [tyN, hi, hj, hdi, hkn]
    · have hjn : j.val = n := by omega
      simp [tyN, hi, hk, hdi, hjn]
    · have hkn : k.val = n := by omega
      have hjn : j.val = n := by omega
      simp [tyN, hi, hdi, hkn, hjn]

private theorem tyN_frobenius_right (n : Nat) (i j k : Fin (n + 1)) :
    tyN n i j k = tyN n k (tyDual n j) i := by
  rw [tyN_comm n i j k, tyN_frobenius_left n j i k, tyN_comm n (tyDual n j) k i]

private theorem cyclic_solve_right (n i m l : Nat) (hi : i < n) (hm : m < n) (hl : l < n) :
    (i + m) % n = l ↔ m = ((n - i) % n + l) % n := by
  constructor
  · intro h
    rw [← h, Nat.add_mod ((n - i) % n), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : n - i + (i + m) = n + m := by omega
    rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm]
  · intro h
    rw [h, Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc,
        Nat.add_mod (i + (n - i) % n), Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod i, ← Nat.add_mod]
    have hsum : i + (n - i) + l = n + l := by omega
    rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hl]

private theorem cyclic_solve_left (n m k l : Nat) (hm : m < n) (hk : k < n) (hl : l < n) :
    (m + k) % n = l ↔ m = (l + (n - k) % n) % n := by
  rw [Nat.add_comm m k, Nat.add_comm l ((n - k) % n)]
  exact cyclic_solve_right n k m l hk hm hl

private theorem tyN_assoc (n : Nat) (hn : n ≥ 1) (i j k l : Fin (n + 1)) :
    finSum (fun m => tyN n i j m * tyN n m k l) =
    finSum (fun m => tyN n i m l * tyN n j k m) := by
  let sigma : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> by_cases hk : k.val < n
  · -- Case 1: i < n, j < n, k < n
    let a : Fin (n + 1) := ⟨(i.val + j.val) % n, Nat.lt_trans (Nat.mod_lt _ hn) (Nat.lt_succ_self n)⟩
    let b : Fin (n + 1) := ⟨(j.val + k.val) % n, Nat.lt_trans (Nat.mod_lt _ hn) (Nat.lt_succ_self n)⟩
    have ha : a.val < n := Nat.mod_lt _ hn
    have hb : b.val < n := Nat.mod_lt _ hn
    have hL : finSum (fun m => tyN n i j m * tyN n m k l) = tyN n i j a * tyN n a k l := by
      apply finSum_single
      intro m hm
      have hne : ¬ (m.val < n ∧ (i.val + j.val) % n = m.val) := fun ⟨_, h⟩ => hm (Fin.ext h.symm)
      simp [tyN, hi, hj, hne]
    have hR : finSum (fun m => tyN n i m l * tyN n j k m) = tyN n i b l * tyN n j k b := by
      apply finSum_single
      intro m hm
      have hne : ¬ (m.val < n ∧ (j.val + k.val) % n = m.val) := fun ⟨_, h⟩ => hm (Fin.ext h.symm)
      simp [tyN, hj, hk, hne]
    rw [hL, hR]
    simp only [tyN, hi, hj, hk, ha, hb, ite_true]
    have hEq : ((i.val + j.val) % n + k.val) % n = (i.val + (j.val + k.val) % n) % n := by
      rw [Nat.add_mod ((i.val + j.val) % n), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod i.val ((j.val + k.val) % n), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    simp [a, b, hEq]
  · -- Case 2: i < n, j < n, k = n
    let a : Fin (n + 1) := ⟨(i.val + j.val) % n, Nat.lt_trans (Nat.mod_lt _ hn) (Nat.lt_succ_self n)⟩
    have ha : a.val < n := Nat.mod_lt _ hn
    have hL : finSum (fun m => tyN n i j m * tyN n m k l) = tyN n i j a * tyN n a k l := by
      apply finSum_single
      intro m hm
      have hne : ¬ (m.val < n ∧ (i.val + j.val) % n = m.val) := fun ⟨_, h⟩ => hm (Fin.ext h.symm)
      simp [tyN, hi, hj, hne]
    have hR : finSum (fun m => tyN n i m l * tyN n j k m) = tyN n i sigma l * tyN n j k sigma := by
      apply finSum_single
      intro m hm
      have hne : m.val ≠ n := fun h => hm (Fin.ext h)
      simp [tyN, hj, hk, hne]
    rw [hL, hR]
    have hs : ¬ (sigma.val < n) := Nat.lt_irrefl n
    simp [tyN, hi, hj, hk, ha, hs, sigma, a]
  · -- Case 3: i < n, j = n, k < n
    have hL : finSum (fun m => tyN n i j m * tyN n m k l) = tyN n i j sigma * tyN n sigma k l := by
      apply finSum_single
      intro m hm
      have hne : m.val ≠ n := fun h => hm (Fin.ext h)
      simp [tyN, hi, hj, hne]
    have hR : finSum (fun m => tyN n i m l * tyN n j k m) = tyN n i sigma l * tyN n j k sigma := by
      apply finSum_single
      intro m hm
      have hne : m.val ≠ n := fun h => hm (Fin.ext h)
      simp [tyN, hj, hk, hne]
    rw [hL, hR]
    have hs : ¬ (sigma.val < n) := Nat.lt_irrefl n
    simp [tyN, hi, hj, hk, hs, sigma]
  · -- Case 4: i < n, j = n, k = n
    have hL : finSum (fun m => tyN n i j m * tyN n m k l) = tyN n i j sigma * tyN n sigma k l := by
      apply finSum_single
      intro m hm
      have hne : m.val ≠ n := fun h => hm (Fin.ext h)
      simp [tyN, hi, hj, hne]
    rw [hL]
    have hs : ¬ (sigma.val < n) := Nat.lt_irrefl n
    by_cases hl : l.val < n
    · let c : Fin (n + 1) :=
        ⟨((n - i.val) % n + l.val) % n, Nat.lt_trans (Nat.mod_lt _ hn) (Nat.lt_succ_self n)⟩
      have hc : c.val < n := Nat.mod_lt _ hn
      have hR : finSum (fun m => tyN n i m l * tyN n j k m) = tyN n i c l * tyN n j k c := by
        apply finSum_single
        intro m hm
        by_cases hml : m.val < n
        · have hne : (i.val + m.val) % n ≠ l.val := by
            intro heq
            apply hm
            exact Fin.ext ((cyclic_solve_right n i.val m.val l.val hi hml hl).mp heq)
          simp [tyN, hi, hml, hl, hne]
        · have hln : l.val ≠ n := by omega
          simp [tyN, hi, hml, hln]
      rw [hR]
      have hcm : (i.val + c.val) % n = l.val :=
        (cyclic_solve_right n i.val c.val l.val hi hc hl).mpr rfl
      simp [tyN, hi, hj, hk, hs, hl, hc, sigma, hcm]
    · have hln : l.val = n := by omega
      have hR : finSum (fun m => tyN n i m l * tyN n j k m) = 0 := by
        unfold finSum
        apply finSumAux_zero
        intro m _
        by_cases hm : m.val < n
        · simp [tyN, hi, hm, hl]
        · simp [tyN, hj, hk, hm]
      rw [hR]
      simp [tyN, hi, hj, hk, hs, hl, sigma]
  · -- Case 5: i = n, j < n, k < n
    let b : Fin (n + 1) := ⟨(j.val + k.val) % n, Nat.lt_trans (Nat.mod_lt _ hn) (Nat.lt_succ_self n)⟩
    have hb : b.val < n := Nat.mod_lt _ hn
    have hL : finSum (fun m => tyN n i j m * tyN n m k l) = tyN n i j sigma * tyN n sigma k l := by
      apply finSum_single
      intro m hm
      have hne : m.val ≠ n := fun h => hm (Fin.ext h)
      simp [tyN, hi, hj, hne]
    have hR : finSum (fun m => tyN n i m l * tyN n j k m) = tyN n i b l * tyN n j k b := by
      apply finSum_single
      intro m hm
      have hne : ¬ (m.val < n ∧ (j.val + k.val) % n = m.val) := fun ⟨_, h⟩ => hm (Fin.ext h.symm)
      simp [tyN, hj, hk, hne]
    rw [hL, hR]
    have hs : ¬ (sigma.val < n) := Nat.lt_irrefl n
    simp [tyN, hi, hj, hk, hb, hs, sigma, b]
  · -- Case 6: i = n, j < n, k = n
    have hL : finSum (fun m => tyN n i j m * tyN n m k l) = tyN n i j sigma * tyN n sigma k l := by
      apply finSum_single
      intro m hm
      have hne : m.val ≠ n := fun h => hm (Fin.ext h)
      simp [tyN, hi, hj, hne]
    have hR : finSum (fun m => tyN n i m l * tyN n j k m) = tyN n i sigma l * tyN n j k sigma := by
      apply finSum_single
      intro m hm
      have hne : m.val ≠ n := fun h => hm (Fin.ext h)
      simp [tyN, hj, hk, hne]
    rw [hL, hR]
    have hs : ¬ (sigma.val < n) := Nat.lt_irrefl n
    simp [tyN, hi, hj, hk, hs, sigma]
  · -- Case 7: i = n, j = n, k < n
    have hR : finSum (fun m => tyN n i m l * tyN n j k m) = tyN n i sigma l * tyN n j k sigma := by
      apply finSum_single
      intro m hm
      have hne : m.val ≠ n := fun h => hm (Fin.ext h)
      simp [tyN, hj, hk, hne]
    rw [hR]
    have hs : ¬ (sigma.val < n) := Nat.lt_irrefl n
    by_cases hl : l.val < n
    · let c : Fin (n + 1) :=
        ⟨(l.val + (n - k.val) % n) % n, Nat.lt_trans (Nat.mod_lt _ hn) (Nat.lt_succ_self n)⟩
      have hc : c.val < n := Nat.mod_lt _ hn
      have hL : finSum (fun m => tyN n i j m * tyN n m k l) = tyN n i j c * tyN n c k l := by
        apply finSum_single
        intro m hm
        by_cases hml : m.val < n
        · have hne : (m.val + k.val) % n ≠ l.val := by
            intro heq
            apply hm
            exact Fin.ext ((cyclic_solve_left n m.val k.val l.val hml hk hl).mp heq)
          simp [tyN, hk, hml, hl, hne]
        · simp [tyN, hi, hj, hml]
      rw [hL]
      have hcm : (c.val + k.val) % n = l.val :=
        (cyclic_solve_left n c.val k.val l.val hc hk hl).mpr rfl
      simp [tyN, hi, hj, hk, hs, hl, hc, sigma, hcm]
    · have hL : finSum (fun m => tyN n i j m * tyN n m k l) = 0 := by
        unfold finSum
        apply finSumAux_zero
        intro m _
        by_cases hm : m.val < n
        · simp [tyN, hk, hm, hl]
        · simp [tyN, hi, hj, hm]
      rw [hL]
      simp [tyN, hi, hj, hk, hs, hl, sigma]
  · -- Case 8: i = n, j = n, k = n
    by_cases hl : l.val < n
    · have hln : l.val ≠ n := by omega
      have hL : finSum (fun m => tyN n i j m * tyN n m k l) = 0 := by
        unfold finSum
        apply finSumAux_zero
        intro m _
        by_cases hm : m.val < n
        · simp [tyN, hk, hm, hln]
        · simp [tyN, hi, hj, hm]
      have hR : finSum (fun m => tyN n i m l * tyN n j k m) = 0 := by
        unfold finSum
        apply finSumAux_zero
        intro m _
        by_cases hm : m.val < n
        · simp [tyN, hi, hm, hln]
        · simp [tyN, hj, hk, hm]
      rw [hL, hR]
    · have hln : l.val = n := by omega
      have hL : finSum (fun m => tyN n i j m * tyN n m k l) =
          finSum (fun m : Fin (n + 1) => if m.val < n then 1 else 0) := by
        apply finSum_eq_of_eq
        intro m
        by_cases hm : m.val < n
        · simp [tyN, hi, hj, hk, hm, hln]
        · simp [tyN, hi, hj, hm]
      have hR : finSum (fun m => tyN n i m l * tyN n j k m) =
          finSum (fun m : Fin (n + 1) => if m.val < n then 1 else 0) := by
        apply finSum_eq_of_eq
        intro m
        by_cases hm : m.val < n
        · simp [tyN, hi, hj, hk, hm, hln]
        · simp [tyN, hj, hk, hm]
      rw [hL, hR]

private def mkTYRing (n : Nat) (hn : n ≥ 1) : FusionRing where
  rank := n + 1
  unit := ⟨0, Nat.zero_lt_succ n⟩
  dual := tyDual n
  N := tyN n
  dual_dual := tyDual_dual n
  dual_unit := by
    apply Fin.ext
    have h0 : (0 : Nat) < n := by omega
    simp [tyDual, h0]
  unit_mul_left := fun j k => by
    have h0 : (0 : Nat) < n := by omega
    simp only [tyN, h0, ite_true]
    by_cases hj : j.val < n
    · simp only [hj, ite_true, Nat.zero_add, Nat.mod_eq_of_lt hj]
      by_cases h : j = k
      · subst h; simp [hj]
      · have hv : j.val ≠ k.val := fun hv => h (Fin.ext hv)
        simp [h, hv]
    · have hjn : j.val = n := by omega
      simp only [hj, ite_false]
      by_cases h : j = k
      · subst h; simp [hjn]
      · have hkn : k.val ≠ n := fun hkn => h (Fin.ext (hjn.trans hkn.symm))
        simp [h, hkn]
  unit_mul_right := fun i k => by
    rw [tyN_comm]
    have h0 : (0 : Nat) < n := by omega
    simp only [tyN, h0, ite_true]
    by_cases hi : i.val < n
    · simp only [hi, ite_true, Nat.zero_add, Nat.mod_eq_of_lt hi]
      by_cases h : i = k
      · subst h; simp [hi]
      · have hv : i.val ≠ k.val := fun hv => h (Fin.ext hv)
        simp [h, hv]
    · have hin : i.val = n := by omega
      simp only [hi, ite_false]
      by_cases h : i = k
      · subst h; simp [hin]
      · have hkn : k.val ≠ n := fun hkn => h (Fin.ext (hin.trans hkn.symm))
        simp [h, hkn]
  assoc := tyN_assoc n hn
  frobenius_left := tyN_frobenius_left n
  frobenius_right := tyN_frobenius_right n

private def z2Group : GradingGroup where
  carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  inv_mul_cancel := fun a => by cases a <;> rfl

private def tyGrading (n : Nat) (hn : n ≥ 1) : FusionGrading (mkTYRing n hn) z2Group where
  deg := fun i => decide (i.val = n)
  deg_mul := fun i j k hpos => by
    have hilt : i.val < n + 1 := i.isLt
    have hjlt : j.val < n + 1 := j.isLt
    change tyN n i j k > 0 at hpos
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp only [tyN, hi, hj, ite_true] at hpos
      have hk : k.val < n := by
        apply Decidable.byContradiction; intro hnk
        simp [hnk] at hpos
      have hin : i.val ≠ n := by omega
      have hjn : j.val ≠ n := by omega
      have hkn : k.val ≠ n := by omega
      simp [z2Group, hin, hjn, hkn]
    · simp only [tyN, hi, hj, ite_true, ite_false] at hpos
      have hkn : k.val = n := by
        apply Decidable.byContradiction; intro hne
        simp [hne] at hpos
      have hin : i.val ≠ n := by omega
      have hjn : j.val = n := by omega
      simp [z2Group, hin, hjn, hkn]
    · simp only [tyN, hi, hj, ite_true, ite_false] at hpos
      have hkn : k.val = n := by
        apply Decidable.byContradiction; intro hne
        simp [hne] at hpos
      have hin : i.val = n := by omega
      have hjn : j.val ≠ n := by omega
      simp [z2Group, hin, hjn, hkn]
    · simp only [tyN, hi, hj, ite_false] at hpos
      have hk : k.val < n := by
        apply Decidable.byContradiction; intro hnk
        simp [hnk] at hpos
      have hin : i.val = n := by omega
      have hjn : j.val = n := by omega
      have hkn : k.val ≠ n := by omega
      simp [z2Group, hin, hjn, hkn]

private theorem mkTYRing_no_adjoint (n : Nat) (hn : n ≥ 1) (A : Fin (n + 1)) :
    ¬ AdjointProp (mkTYRing n hn) A := by
  intro hA
  have hDeg := adjoint_grading_trivial (mkTYRing n hn) A hA z2Group (tyGrading n hn)
  have hneN : A.val ≠ n := by
    intro heq
    simp [tyGrading, z2Group, heq] at hDeg
  have hAlt : A.val < n := by omega
  have hInv : Invertible (mkTYRing n hn) A := by
    intro k
    change tyN n A (tyDual n A) k = if k = ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0
    have hdval : (tyDual n A).val = (n - A.val) % n := by
      simp only [tyDual, hAlt, dite_true]
    have hdmod : (n - A.val) % n < n := Nat.mod_lt _ (by omega)
    simp only [tyN, hAlt, hdval, hdmod, ite_true]
    have hsum : (A.val + (n - A.val) % n) % n = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : A.val + (n - A.val) = n := by omega
      rw [this, Nat.mod_self]
    rw [hsum]
    by_cases h0 : k = ⟨0, Nat.zero_lt_succ n⟩
    · subst h0
      have h0n : (0 : Nat) < n := by omega
      simp [h0n]
    · have hv : k.val ≠ 0 := fun hv => h0 (Fin.ext hv)
      have hv' : 0 ≠ k.val := Ne.symm hv
      simp [h0, hv']
  exact adjoint_not_invertible (mkTYRing n hn) A hA hInv

/-! ## Section 5: Quantum sl_2 (Verlinde) fusion rings SU(2)_k (Part 2) -/

private theorem finSumAux_parity_count (k L U p : Nat) (hLp : (L + p) % 2 = 0) :
    ∀ (t : Nat) (ht : t ≤ k + 1),
      finSumAux (fun m : Fin (k + 1) =>
        if L ≤ m.val ∧ m.val ≤ U ∧ (m.val + p) % 2 = 0 then 1 else 0) t ht =
      if L < t ∧ L ≤ U then (min (t - 1) U - L) / 2 + 1 else 0
  | 0, _ => by simp [finSumAux]
  | t + 1, ht => by
    simp only [finSumAux]
    rw [finSumAux_parity_count k L U p hLp t (Nat.le_of_succ_le ht)]
    by_cases hLU : L ≤ U
    · by_cases htL : t < L
      · have h1 : ¬ (L < t ∧ L ≤ U) := by omega
        have h2 : ¬ (L < t + 1 ∧ L ≤ U) := by omega
        have h3 : ¬ (L ≤ t ∧ t ≤ U ∧ (t + p) % 2 = 0) := by omega
        rw [if_neg h1, if_neg h2, if_neg h3]
      · by_cases htEq : t = L
        · have h1 : ¬ (L < t ∧ L ≤ U) := by omega
          have h2 : L < t + 1 ∧ L ≤ U := by omega
          have h3 : L ≤ t ∧ t ≤ U ∧ (t + p) % 2 = 0 := by omega
          rw [if_neg h1, if_pos h2, if_pos h3]
          omega
        · by_cases htU : t ≤ U
          · have h1 : L < t ∧ L ≤ U := by omega
            have h2 : L < t + 1 ∧ L ≤ U := by omega
            by_cases hp : (t + p) % 2 = 0
            · have h3 : L ≤ t ∧ t ≤ U ∧ (t + p) % 2 = 0 := ⟨by omega, htU, hp⟩
              rw [if_pos h1, if_pos h2, if_pos h3]
              omega
            · have h3 : ¬ (L ≤ t ∧ t ≤ U ∧ (t + p) % 2 = 0) := fun h => hp h.2.2
              rw [if_pos h1, if_pos h2, if_neg h3]
              omega
          · have h1 : L < t ∧ L ≤ U := by omega
            have h2 : L < t + 1 ∧ L ≤ U := by omega
            have h3 : ¬ (L ≤ t ∧ t ≤ U ∧ (t + p) % 2 = 0) := by omega
            rw [if_pos h1, if_pos h2, if_neg h3]
            omega
    · have h1 : ¬ (L < t ∧ L ≤ U) := by omega
      have h2 : ¬ (L < t + 1 ∧ L ≤ U) := by omega
      have h3 : ¬ (L ≤ t ∧ t ≤ U ∧ (t + p) % 2 = 0) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]

private theorem finSum_parity_count (k L U p : Nat) (hUk : U ≤ k) (hLp : (L + p) % 2 = 0) :
    finSum (fun m : Fin (k + 1) =>
      if L ≤ m.val ∧ m.val ≤ U ∧ (m.val + p) % 2 = 0 then 1 else 0) =
    if L ≤ U then (U - L) / 2 + 1 else 0 := by
  unfold finSum
  rw [finSumAux_parity_count k L U p hLp (k + 1) (Nat.le_refl (k + 1))]
  by_cases hLU : L ≤ U
  · have h1 : L < k + 1 ∧ L ≤ U := ⟨by omega, hLU⟩
    rw [if_pos h1, if_pos hLU]
    have hmin : min (k + 1 - 1) U = U := by omega
    rw [hmin]
  · have h1 : ¬ (L < k + 1 ∧ L ≤ U) := fun h => hLU h.2
    rw [if_neg h1, if_neg hLU]

private def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

private theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff; split <;> split <;> omega

private theorem absDiff_add_mod2 (a b : Nat) : (absDiff a b + (a + b)) % 2 = 0 := by
  unfold absDiff; split <;> omega

private theorem absDiff_le_iff (a b m : Nat) :
    absDiff a b ≤ m ↔ a ≤ b + m ∧ b ≤ a + m := by
  unfold absDiff; split <;> omega

private theorem su2N_prod_eq_indicator (k : Nat) (i j r s m : Fin (k + 1))
    (heven : (i.val + j.val + r.val + s.val) % 2 = 0) :
    su2N k i j m * su2N k m r s =
    if max (absDiff i.val j.val) (absDiff r.val s.val) ≤ m.val ∧
       m.val ≤ min (min (i.val + j.val) (2 * k - (i.val + j.val)))
                   (min (r.val + s.val) (2 * k - (r.val + s.val))) ∧
       (m.val + (i.val + j.val)) % 2 = 0 then 1 else 0 := by
  have hcond_iff :
      (max (absDiff i.val j.val) (absDiff r.val s.val) ≤ m.val ∧
       m.val ≤ min (min (i.val + j.val) (2 * k - (i.val + j.val)))
                   (min (r.val + s.val) (2 * k - (r.val + s.val))) ∧
       (m.val + (i.val + j.val)) % 2 = 0) ↔
      ((i.val ≤ j.val + m.val ∧ j.val ≤ i.val + m.val) ∧
       (r.val ≤ s.val + m.val ∧ s.val ≤ r.val + m.val) ∧
       (m.val ≤ i.val + j.val ∧ m.val ≤ 2 * k - (i.val + j.val)) ∧
       (m.val ≤ r.val + s.val ∧ m.val ≤ 2 * k - (r.val + s.val)) ∧
       (m.val + (i.val + j.val)) % 2 = 0) := by
    rw [Nat.max_le, absDiff_le_iff, absDiff_le_iff, Nat.le_min, Nat.le_min, Nat.le_min]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩⟩
  simp only [su2N, hcond_iff]
  split
  · split
    · simp only [Nat.mul_one]
      split
      · rfl
      · exfalso; omega
    · simp only [Nat.mul_zero]
      split
      · exfalso; omega
      · rfl
  · simp only [Nat.zero_mul]
    split
    · exfalso; omega
    · rfl

private theorem su2N_symm_13 (k : Nat) (i j m : Fin (k + 1)) :
    su2N k i j m = su2N k m j i := by
  simp only [su2N]
  by_cases h : i.val + j.val ≥ m.val ∧ j.val + m.val ≥ i.val ∧ m.val + i.val ≥ j.val ∧
      i.val + j.val + m.val ≤ 2 * k ∧ (i.val + j.val + m.val) % 2 = 0
  · have h' : m.val + j.val ≥ i.val ∧ j.val + i.val ≥ m.val ∧ i.val + m.val ≥ j.val ∧
        m.val + j.val + i.val ≤ 2 * k ∧ (m.val + j.val + i.val) % 2 = 0 := by omega
    simp [h, h']
  · have h' : ¬ (m.val + j.val ≥ i.val ∧ j.val + i.val ≥ m.val ∧ i.val + m.val ≥ j.val ∧
        m.val + j.val + i.val ≤ 2 * k ∧ (m.val + j.val + i.val) % 2 = 0) := by
      intro hh; apply h; omega
    simp [h, h']

private theorem su2N_symm_23 (k : Nat) (i j m : Fin (k + 1)) :
    su2N k i j m = su2N k i m j := by
  simp only [su2N]
  by_cases h : i.val + j.val ≥ m.val ∧ j.val + m.val ≥ i.val ∧ m.val + i.val ≥ j.val ∧
      i.val + j.val + m.val ≤ 2 * k ∧ (i.val + j.val + m.val) % 2 = 0
  · have h' : i.val + m.val ≥ j.val ∧ m.val + j.val ≥ i.val ∧ j.val + i.val ≥ m.val ∧
        i.val + m.val + j.val ≤ 2 * k ∧ (i.val + m.val + j.val) % 2 = 0 := by omega
    simp [h, h']
  · have h' : ¬ (i.val + m.val ≥ j.val ∧ m.val + j.val ≥ i.val ∧ j.val + i.val ≥ m.val ∧
        i.val + m.val + j.val ≤ 2 * k ∧ (i.val + m.val + j.val) % 2 = 0) := by
      intro hh; apply h; omega
    simp [h, h']

private def su2SpanInt (k i j r s : Int) : Int :=
  min (min (i + j) (2 * k - (i + j))) (min (r + s) (2 * k - (r + s))) -
  max (max (i - j) (j - i)) (max (r - s) (s - r))

private theorem le_min4_sub_max4 (x u1 u2 u3 u4 l1 l2 l3 l4 : Int)
    (h11 : x ≤ u1 - l1) (h12 : x ≤ u1 - l2) (h13 : x ≤ u1 - l3) (h14 : x ≤ u1 - l4)
    (h21 : x ≤ u2 - l1) (h22 : x ≤ u2 - l2) (h23 : x ≤ u2 - l3) (h24 : x ≤ u2 - l4)
    (h31 : x ≤ u3 - l1) (h32 : x ≤ u3 - l2) (h33 : x ≤ u3 - l3) (h34 : x ≤ u3 - l4)
    (h41 : x ≤ u4 - l1) (h42 : x ≤ u4 - l2) (h43 : x ≤ u4 - l3) (h44 : x ≤ u4 - l4) :
    x ≤ min (min u1 u2) (min u3 u4) - max (max l1 l2) (max l3 l4) := by
  omega

private theorem su2SpanInt_le_swap (k i j r s : Int) :
    su2SpanInt k i j r s ≤ su2SpanInt k i s j r := by
  unfold su2SpanInt
  have hu1 : min (min (i + j) (2 * k - (i + j))) (min (r + s) (2 * k - (r + s))) ≤ i + j := by omega
  have hu2 : min (min (i + j) (2 * k - (i + j))) (min (r + s) (2 * k - (r + s))) ≤ 2 * k - (i + j) := by omega
  have hu3 : min (min (i + j) (2 * k - (i + j))) (min (r + s) (2 * k - (r + s))) ≤ r + s := by omega
  have hu4 : min (min (i + j) (2 * k - (i + j))) (min (r + s) (2 * k - (r + s))) ≤ 2 * k - (r + s) := by omega
  have hl1 : i - j ≤ max (max (i - j) (j - i)) (max (r - s) (s - r)) := by omega
  have hl2 : j - i ≤ max (max (i - j) (j - i)) (max (r - s) (s - r)) := by omega
  have hl3 : r - s ≤ max (max (i - j) (j - i)) (max (r - s) (s - r)) := by omega
  have hl4 : s - r ≤ max (max (i - j) (j - i)) (max (r - s) (s - r)) := by omega
  apply le_min4_sub_max4 <;> omega

private theorem su2SpanInt_swap (k i j r s : Int) :
    su2SpanInt k i j r s = su2SpanInt k i s j r :=
  Int.le_antisymm (su2SpanInt_le_swap k i j r s)
    (Int.le_trans (su2SpanInt_le_swap k i s j r) (su2SpanInt_le_swap k i r s j))

private theorem absDiff_toInt (a b : Nat) :
    ((absDiff a b : Nat) : Int) = max ((a : Int) - (b : Int)) ((b : Int) - (a : Int)) := by
  unfold absDiff; split <;> omega

private theorem nat_min_toInt (a b : Nat) :
    ((min a b : Nat) : Int) = min (a : Int) (b : Int) := by omega

private theorem nat_max_toInt (a b : Nat) :
    ((max a b : Nat) : Int) = max (a : Int) (b : Int) := by omega

private theorem nat_sub_toInt (a b : Nat) (h : b ≤ a) :
    ((a - b : Nat) : Int) = (a : Int) - (b : Int) := by omega

private theorem su2N_assoc_int_diff (k i j r s : Nat) (hi : i ≤ k) (hj : j ≤ k) (hr : r ≤ k) (hs : s ≤ k) :
    ((min (min (i + j) (2 * k - (i + j))) (min (r + s) (2 * k - (r + s))) : Nat) : Int) -
    ((max (absDiff i j) (absDiff r s) : Nat) : Int) =
    ((min (min (i + s) (2 * k - (i + s))) (min (j + r) (2 * k - (j + r))) : Nat) : Int) -
    ((max (absDiff i s) (absDiff j r) : Nat) : Int) := by
  have h1 := su2SpanInt_swap (k : Int) (i : Int) (j : Int) (r : Int) (s : Int)
  unfold su2SpanInt at h1
  rw [nat_min_toInt, nat_min_toInt, nat_min_toInt, nat_min_toInt, nat_min_toInt, nat_min_toInt,
      nat_max_toInt, nat_max_toInt,
      absDiff_toInt, absDiff_toInt, absDiff_toInt, absDiff_toInt,
      nat_sub_toInt (2 * k) (i + j) (by omega),
      nat_sub_toInt (2 * k) (r + s) (by omega),
      nat_sub_toInt (2 * k) (i + s) (by omega),
      nat_sub_toInt (2 * k) (j + r) (by omega)]
  simp only [Int.natCast_add, Int.natCast_mul]
  exact h1

private theorem su2N_assoc (k : Nat) (i j r s : Fin (k + 1)) :
    finSum (fun m => su2N k i j m * su2N k m r s) =
    finSum (fun m => su2N k i m s * su2N k j r m) := by
  by_cases heven : (i.val + j.val + r.val + s.val) % 2 = 0
  · have hL : finSum (fun m => su2N k i j m * su2N k m r s) =
        finSum (fun m : Fin (k + 1) =>
          if max (absDiff i.val j.val) (absDiff r.val s.val) ≤ m.val ∧
             m.val ≤ min (min (i.val + j.val) (2 * k - (i.val + j.val)))
                         (min (r.val + s.val) (2 * k - (r.val + s.val))) ∧
             (m.val + (i.val + j.val)) % 2 = 0 then 1 else 0) := by
      apply finSum_eq_of_eq
      intro m
      exact su2N_prod_eq_indicator k i j r s m heven
    have hR : finSum (fun m => su2N k i m s * su2N k j r m) =
        finSum (fun m : Fin (k + 1) =>
          if max (absDiff i.val s.val) (absDiff j.val r.val) ≤ m.val ∧
             m.val ≤ min (min (i.val + s.val) (2 * k - (i.val + s.val)))
                         (min (j.val + r.val) (2 * k - (j.val + r.val))) ∧
             (m.val + (i.val + s.val)) % 2 = 0 then 1 else 0) := by
      apply finSum_eq_of_eq
      intro m
      rw [su2N_symm_23 k i m s, su2N_symm_13 k j r m]
      have heven' : (i.val + s.val + r.val + j.val) % 2 = 0 := by omega
      have h1 := su2N_prod_eq_indicator k i s r j m heven'
      have hcomm1 : absDiff r.val j.val = absDiff j.val r.val := absDiff_comm r.val j.val
      have hcomm2 : r.val + j.val = j.val + r.val := Nat.add_comm r.val j.val
      rw [hcomm1, hcomm2] at h1
      exact h1
    rw [hL, hR]
    have hUk1 : min (min (i.val + j.val) (2 * k - (i.val + j.val)))
                    (min (r.val + s.val) (2 * k - (r.val + s.val))) ≤ k := by omega
    have hLp1 : (max (absDiff i.val j.val) (absDiff r.val s.val) + (i.val + j.val)) % 2 = 0 := by
      have ha1 := absDiff_add_mod2 i.val j.val
      have ha2 := absDiff_add_mod2 r.val s.val
      omega
    have hUk2 : min (min (i.val + s.val) (2 * k - (i.val + s.val)))
                    (min (j.val + r.val) (2 * k - (j.val + r.val))) ≤ k := by omega
    have hLp2 : (max (absDiff i.val s.val) (absDiff j.val r.val) + (i.val + s.val)) % 2 = 0 := by
      have ha1 := absDiff_add_mod2 i.val s.val
      have ha2 := absDiff_add_mod2 j.val r.val
      omega
    rw [finSum_parity_count k _ _ _ hUk1 hLp1, finSum_parity_count k _ _ _ hUk2 hLp2]
    have hDiff := su2N_assoc_int_diff k i.val j.val r.val s.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ s.isLt)
    by_cases h1 : max (absDiff i.val j.val) (absDiff r.val s.val) ≤
        min (min (i.val + j.val) (2 * k - (i.val + j.val)))
            (min (r.val + s.val) (2 * k - (r.val + s.val)))
    · have h2 : max (absDiff i.val s.val) (absDiff j.val r.val) ≤
          min (min (i.val + s.val) (2 * k - (i.val + s.val)))
              (min (j.val + r.val) (2 * k - (j.val + r.val))) := by omega
      simp only [h1, h2, ite_true]
      omega
    · have h2 : ¬ (max (absDiff i.val s.val) (absDiff j.val r.val) ≤
          min (min (i.val + s.val) (2 * k - (i.val + s.val)))
              (min (j.val + r.val) (2 * k - (j.val + r.val)))) := by omega
      simp only [h1, h2, ite_false]
  · have hL : finSum (fun m => su2N k i j m * su2N k m r s) = 0 := by
      unfold finSum
      apply finSumAux_zero
      intro m _
      simp only [su2N]
      by_cases h1 : i.val + j.val ≥ m.val ∧ j.val + m.val ≥ i.val ∧ m.val + i.val ≥ j.val ∧
          i.val + j.val + m.val ≤ 2 * k ∧ (i.val + j.val + m.val) % 2 = 0
      · have h2 : ¬ (m.val + r.val ≥ s.val ∧ r.val + s.val ≥ m.val ∧ s.val + m.val ≥ r.val ∧
            m.val + r.val + s.val ≤ 2 * k ∧ (m.val + r.val + s.val) % 2 = 0) := by omega
        simp [h1, h2]
      · simp [h1]
    have hR : finSum (fun m => su2N k i m s * su2N k j r m) = 0 := by
      unfold finSum
      apply finSumAux_zero
      intro m _
      simp only [su2N]
      by_cases h1 : i.val + m.val ≥ s.val ∧ m.val + s.val ≥ i.val ∧ s.val + i.val ≥ m.val ∧
          i.val + m.val + s.val ≤ 2 * k ∧ (i.val + m.val + s.val) % 2 = 0
      · have h2 : ¬ (j.val + r.val ≥ m.val ∧ r.val + m.val ≥ j.val ∧ m.val + j.val ≥ r.val ∧
            j.val + r.val + m.val ≤ 2 * k ∧ (j.val + r.val + m.val) % 2 = 0) := by omega
        simp [h1, h2]
      · simp [h1]
    rw [hL, hR]

private def mkSU2Verlinde (k : Nat) : FusionRing where
  rank := k + 1
  unit := ⟨0, Nat.zero_lt_succ k⟩
  dual := id
  N := su2N k
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := fun j m => by
    simp only [su2N]
    have hj := j.isLt
    by_cases h : j = m
    · subst h
      simp only [ite_true]
      split
      · rfl
      · exfalso; omega
    · have hv : j.val ≠ m.val := fun hv => h (Fin.ext hv)
      simp only [h, ite_false]
      split
      · exfalso; omega
      · rfl
  unit_mul_right := fun i m => by
    simp only [su2N]
    have hi := i.isLt
    by_cases h : i = m
    · subst h
      simp only [ite_true]
      split
      · rfl
      · exfalso; omega
    · have hv : i.val ≠ m.val := fun hv => h (Fin.ext hv)
      simp only [h, ite_false]
      split
      · exfalso; omega
      · rfl
  assoc := su2N_assoc k
  frobenius_left := fun i j m => su2N_symm_23 k i j m
  frobenius_right := fun i j m => su2N_symm_13 k i j m

private theorem su2_adjoint_iff (k : Nat) (j : Fin (k + 1)) :
    AdjointProp (mkSU2Verlinde k) j ↔ j.val > 0 ∧ j.val % 2 = 0 ∧ 3 * j.val ≤ 2 * k := by
  constructor
  · rintro ⟨hNe, _, hN⟩
    have hpos : j.val > 0 := by
      have : j.val ≠ 0 := fun hv => hNe (Fin.ext hv)
      omega
    change su2N k j j j ≥ 1 at hN
    simp only [su2N] at hN
    split at hN
    · exact ⟨hpos, by omega, by omega⟩
    · omega
  · rintro ⟨hpos, heven, hle⟩
    refine ⟨fun h => by
      have hval : j.val = 0 := congrArg Fin.val h
      omega, rfl, ?_⟩
    change su2N k j j j ≥ 1
    simp only [su2N]
    split
    · omega
    · exfalso; omega

private theorem su2_invertible_iff (k : Nat) (j : Fin (k + 1)) :
    Invertible (mkSU2Verlinde k) j ↔ j.val = 0 ∨ j.val = k := by
  constructor
  · intro hInv
    apply Decidable.byContradiction; intro hNeither
    have hjlt := j.isLt
    have hj1 : 1 ≤ j.val := by omega
    have hj2 : j.val + 1 ≤ k := by omega
    have h2lt : 2 < k + 1 := by omega
    have hAt2 := hInv ⟨2, h2lt⟩
    change su2N k j j ⟨2, h2lt⟩ = if (⟨2, h2lt⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0 at hAt2
    have hne : (⟨2, h2lt⟩ : Fin (k + 1)) ≠ ⟨0, Nat.zero_lt_succ k⟩ := by
      intro h; have hval : (2 : Nat) = 0 := congrArg Fin.val h; omega
    simp only [hne, ite_false, su2N] at hAt2
    split at hAt2
    · omega
    · exfalso; omega
  · intro h0k m
    change su2N k j j m = if m = ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0
    simp only [su2N]
    rcases h0k with h0 | hk
    · by_cases hm : m = ⟨0, Nat.zero_lt_succ k⟩
      · subst hm
        simp only [ite_true]
        split
        · rfl
        · exfalso; omega
      · have hmv : m.val ≠ 0 := fun hv => hm (Fin.ext hv)
        simp only [hm, ite_false]
        split
        · exfalso; omega
        · rfl
    · by_cases hm : m = ⟨0, Nat.zero_lt_succ k⟩
      · subst hm
        simp only [ite_true]
        split
        · rfl
        · exfalso; omega
      · have hmv : m.val ≠ 0 := fun hv => hm (Fin.ext hv)
        simp only [hm, ite_false]
        split
        · exfalso; omega
        · rfl

private theorem su2_strong_adjoint_two (k : Nat) (hk3 : k ≥ 3) :
    StrongAdjointProp (mkSU2Verlinde k) (⟨2, by omega⟩ : Fin (k + 1)) := by
  refine ⟨(su2_adjoint_iff k ⟨2, by omega⟩).mpr ⟨Nat.zero_lt_succ 1, by simp, by dsimp; omega⟩, ?_⟩
  intro X hNotInv
  have hX : ¬ (X.val = 0 ∨ X.val = k) := fun h => hNotInv ((su2_invertible_iff k X).mpr h)
  have hXlt : X.val < k + 1 := X.isLt
  change su2N k ⟨2, by omega⟩ X X ≥ 1
  simp only [su2N]
  split
  · omega
  · exfalso; omega

private theorem su2_strong_adjoint_unique (k : Nat) (hk3 : k ≥ 3) (A : Fin (k + 1))
    (hS : StrongAdjointProp (mkSU2Verlinde k) A) : A = ⟨2, by omega⟩ := by
  have hAdj := (su2_adjoint_iff k A).mp hS.1
  have h1NotInv : ¬ Invertible (mkSU2Verlinde k) (⟨1, by omega⟩ : Fin (k + 1)) := by
    intro hInv
    have h0k := (su2_invertible_iff k ⟨1, by omega⟩).mp hInv
    dsimp at h0k
    omega
  have hN1 := hS.2 (⟨1, by omega⟩ : Fin (k + 1)) h1NotInv
  change su2N k A ⟨1, by omega⟩ ⟨1, by omega⟩ ≥ 1 at hN1
  simp only [su2N] at hN1
  split at hN1
  · apply Fin.ext; dsimp; omega
  · omega

/-! ## Section 6: Rep(S_3), Rank-2 rings, and non-isomorphism (Part 3) -/

private theorem iso_preserves_adjoint {F₁ F₂ : FusionRing} (iso : FusionRingIso F₁ F₂)
    (A : Fin F₁.rank) (hA : AdjointProp F₁ A) : AdjointProp F₂ (iso.toFun A) := by
  rcases hA with ⟨hNe, hDual, hN⟩
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    apply hNe
    have h1 := congrArg iso.invFun heq
    rw [iso.left_inv A, ← iso.map_unit, iso.left_inv F₁.unit] at h1
    exact h1
  · rw [← iso.map_dual, hDual]
  · rw [iso.map_N]
    exact hN

private theorem iso_su2_no_adjoint_of_le2 (F : FusionRing) (hA : ∃ A, AdjointProp F A)
    (k : Nat) (hk : k ≤ 2) (V : FusionRing) (hV : IsSU2Verlinde k V)
    (iso : FusionRingIso F V) : False := by
  rcases hA with ⟨A, hAdj⟩
  have hAdjV := iso_preserves_adjoint iso A hAdj
  rcases hV with ⟨hrank, hunit, hdual, hN⟩
  let j : Fin (k + 1) := hrank ▸ iso.toFun A
  have hj_eq : (hrank ▸ j : Fin V.rank) = iso.toFun A := by
    cases V with
    | mk rank unit dual N dd du uml umr ass fl fr =>
      simp only at hrank
      subst hrank
      rfl
  rcases hAdjV with ⟨hNe, _, hNV⟩
  rw [← hj_eq] at hNe hNV
  rw [hN j j j] at hNV
  have hpos : j.val > 0 := by
    apply Decidable.byContradiction; intro hle
    have hj0 : j.val = 0 := by omega
    apply hNe
    rw [hunit]
    cases V with
    | mk rank unit dual N dd du uml umr ass fl fr =>
      simp only at hrank
      subst hrank
      exact Fin.ext hj0
  simp only [su2N] at hNV
  split at hNV
  · omega
  · omega

private theorem fin3_pigeonhole (f : Fin 4 → Fin 3)
    (hinj : ∀ a b, f a = f b → a = b) : False := by
  have h0 := (f ⟨0, by omega⟩).isLt
  have h1 := (f ⟨1, by omega⟩).isLt
  have h2 := (f ⟨2, by omega⟩).isLt
  have h3 := (f ⟨3, by omega⟩).isLt
  have hne01 : (f ⟨0, by omega⟩).val ≠ (f ⟨1, by omega⟩).val := fun h => by
    have := hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext h); simp at this
  have hne02 : (f ⟨0, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun h => by
    have := hinj ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.ext h); simp at this
  have hne03 : (f ⟨0, by omega⟩).val ≠ (f ⟨3, by omega⟩).val := fun h => by
    have := hinj ⟨0, by omega⟩ ⟨3, by omega⟩ (Fin.ext h); simp at this
  have hne12 : (f ⟨1, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun h => by
    have := hinj ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ext h); simp at this
  have hne13 : (f ⟨1, by omega⟩).val ≠ (f ⟨3, by omega⟩).val := fun h => by
    have := hinj ⟨1, by omega⟩ ⟨3, by omega⟩ (Fin.ext h); simp at this
  have hne23 : (f ⟨2, by omega⟩).val ≠ (f ⟨3, by omega⟩).val := fun h => by
    have := hinj ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.ext h); simp at this
  omega

private theorem fin2_pigeonhole (f : Fin 3 → Fin 2)
    (hinj : ∀ a b, f a = f b → a = b) : False := by
  have h0 := (f ⟨0, by omega⟩).isLt
  have h1 := (f ⟨1, by omega⟩).isLt
  have h2 := (f ⟨2, by omega⟩).isLt
  have hne01 : (f ⟨0, by omega⟩).val ≠ (f ⟨1, by omega⟩).val := fun h => by
    have := hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext h); simp at this
  have hne02 : (f ⟨0, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun h => by
    have := hinj ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.ext h); simp at this
  have hne12 : (f ⟨1, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun h => by
    have := hinj ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ext h); simp at this
  omega

private def mkRepS3Ring : FusionRing where
  rank := 3
  unit := ⟨0, by omega⟩
  dual := id
  N := repS3N
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := fun j k => by
    simp [repS3N]
  unit_mul_right := fun i k => by
    rcases i with ⟨iv, hi⟩
    rcases k with ⟨kv, hk⟩
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    have : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    rcases ‹iv = 0 ∨ iv = 1 ∨ iv = 2› with rfl | rfl | rfl <;>
    rcases ‹kv = 0 ∨ kv = 1 ∨ kv = 2› with rfl | rfl | rfl <;>
    simp [repS3N]
  assoc := fun i j k l => by
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    rcases k with ⟨kv, hk⟩
    rcases l with ⟨lv, hl⟩
    have hi' : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    have hj' : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    have hk' : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    have hl' : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;>
    rcases hk' with rfl | rfl | rfl <;>
    rcases hl' with rfl | rfl | rfl <;>
    rfl
  frobenius_left := fun i j k => by
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    rcases k with ⟨kv, hk⟩
    have hi' : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    have hj' : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    have hk' : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;>
    rcases hk' with rfl | rfl | rfl <;>
    rfl
  frobenius_right := fun i j k => by
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    rcases k with ⟨kv, hk⟩
    have hi' : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    have hj' : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    have hk' : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;>
    rcases hk' with rfl | rfl | rfl <;>
    rfl

private theorem mkRepS3Ring_strong_adjoint :
    StrongAdjointProp mkRepS3Ring ⟨2, (by decide : 2 < 3)⟩ := by
  refine ⟨⟨by decide, rfl, by decide⟩, ?_⟩
  intro X hNotInv
  rcases X with ⟨xv, hx⟩
  change xv < 3 at hx
  have hx' : xv = 0 ∨ xv = 1 ∨ xv = 2 := by omega
  rcases hx' with rfl | rfl | rfl
  · exfalso
    apply hNotInv
    intro k
    rcases k with ⟨kv, hk⟩
    change kv < 3 at hk
    have hk' : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    rcases hk' with rfl | rfl | rfl <;> rfl
  · exfalso
    apply hNotInv
    intro k
    rcases k with ⟨kv, hk⟩
    change kv < 3 at hk
    have hk' : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    rcases hk' with rfl | rfl | rfl <;> rfl
  · exact Nat.le_refl 1

private def mkRank2Ring (m : Nat) : FusionRing where
  rank := 2
  unit := ⟨0, by omega⟩
  dual := id
  N := rank2N m
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := fun j k => by
    simp [rank2N]
  unit_mul_right := fun i k => by
    rcases i with ⟨iv, hi⟩
    rcases k with ⟨kv, hk⟩
    have hi' : iv = 0 ∨ iv = 1 := by omega
    have hk' : kv = 0 ∨ kv = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hk' with rfl | rfl <;> simp [rank2N]
  assoc := fun i j k l => by
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    rcases k with ⟨kv, hk⟩
    rcases l with ⟨lv, hl⟩
    have hi' : iv = 0 ∨ iv = 1 := by omega
    have hj' : jv = 0 ∨ jv = 1 := by omega
    have hk' : kv = 0 ∨ kv = 1 := by omega
    have hl' : lv = 0 ∨ lv = 1 := by omega
    rcases hi' with rfl | rfl <;>
    rcases hj' with rfl | rfl <;>
    rcases hk' with rfl | rfl <;>
    rcases hl' with rfl | rfl <;>
    simp [finSum, finSumAux, rank2N, Nat.add_comm]
  frobenius_left := fun i j k => by
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    rcases k with ⟨kv, hk⟩
    have hi' : iv = 0 ∨ iv = 1 := by omega
    have hj' : jv = 0 ∨ jv = 1 := by omega
    have hk' : kv = 0 ∨ kv = 1 := by omega
    rcases hi' with rfl | rfl <;>
    rcases hj' with rfl | rfl <;>
    rcases hk' with rfl | rfl <;>
    simp [rank2N]
  frobenius_right := fun i j k => by
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    rcases k with ⟨kv, hk⟩
    have hi' : iv = 0 ∨ iv = 1 := by omega
    have hj' : jv = 0 ∨ jv = 1 := by omega
    have hk' : kv = 0 ∨ kv = 1 := by omega
    rcases hi' with rfl | rfl <;>
    rcases hj' with rfl | rfl <;>
    rcases hk' with rfl | rfl <;>
    simp [rank2N]

private theorem mkRank2Ring_strong_adjoint (m : Nat) (hm : m ≥ 1) :
    StrongAdjointProp (mkRank2Ring m) ⟨1, (by decide : 1 < 2)⟩ := by
  refine ⟨⟨fun h => by have hval : (1 : Nat) = 0 := congrArg Fin.val h; omega, rfl, by simp [mkRank2Ring, rank2N]; omega⟩, ?_⟩
  intro X hNotInv
  rcases X with ⟨xv, hx⟩
  change xv < 2 at hx
  have hx' : xv = 0 ∨ xv = 1 := by omega
  rcases hx' with rfl | rfl
  · exfalso
    apply hNotInv
    intro k
    rcases k with ⟨kv, hk⟩
    change kv < 2 at hk
    have hk' : kv = 0 ∨ kv = 1 := by omega
    rcases hk' with rfl | rfl <;> simp [mkRank2Ring, rank2N]
  · simp [mkRank2Ring, rank2N]; omega

/-! ## Section 7: Assembly of `main` -/

private theorem main_proof :
    (∀ (F : FusionRing) (A : Fin F.rank),
      AdjointProp F A →
        ¬ Invertible F A ∧
        finSum (fun k => F.N A A k) ≥ 2 ∧
        ∀ (G : GradingGroup) (g : FusionGrading F G), g.deg A = G.one) ∧
    (∀ (F : FusionRing), Pointed F → ∀ A, ¬ AdjointProp F A) ∧
    (∀ (n : Nat) (hn : n ≥ 1),
      ∃ F : FusionRing, IsCyclicRing n hn F ∧ Pointed F ∧ ∀ A, ¬ AdjointProp F A) ∧
    (∀ (n : Nat), n ≥ 1 →
      ∃ F : FusionRing, IsTYRing n F ∧ ∀ A, ¬ AdjointProp F A) ∧
    (∀ (k : Nat), k ≥ 1 →
      ∃ F : FusionRing,
        IsSU2Verlinde k F ∧
        (∀ (h : F.rank = k + 1) (j : Fin (k + 1)),
          AdjointProp F (h ▸ j) ↔ j.val > 0 ∧ j.val % 2 = 0 ∧ 3 * j.val ≤ 2 * k) ∧
        (k ≤ 2 → ∀ A, ¬ AdjointProp F A) ∧
        (∀ (hk3 : k ≥ 3) (h : F.rank = k + 1),
          StrongAdjointProp F (h ▸ ⟨2, by omega⟩) ∧
          ∀ A, StrongAdjointProp F A → A = h ▸ ⟨2, by omega⟩)) ∧
    (∀ (k : Nat) (hk6 : k ≥ 6),
      ∃ (F : FusionRing) (h : F.rank = k + 1),
        IsSU2Verlinde k F ∧
        AdjointProp F (h ▸ ⟨2, by omega⟩) ∧
        AdjointProp F (h ▸ ⟨4, by omega⟩) ∧
        (h ▸ (⟨4, by omega⟩ : Fin (k + 1))) ≠ (h ▸ (⟨2, by omega⟩ : Fin (k + 1)))) ∧
    (∃ F : FusionRing,
      IsRepS3Ring F ∧
      (∃ A, StrongAdjointProp F A) ∧
      (∀ (k : Nat) (V : FusionRing), IsSU2Verlinde k V → FusionRingIso F V → False)) ∧
    (∀ (m : Nat), m ≥ 1 →
      ∃ F : FusionRing,
        IsRank2Ring m F ∧
        (∃ A, StrongAdjointProp F A) ∧
        (∀ (k : Nat) (V : FusionRing), IsSU2Verlinde k V → FusionRingIso F V → False)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1a: General obstructions
    intro F A hA
    exact ⟨adjoint_not_invertible F A hA,
      adjoint_sum_ge_two F A hA,
      adjoint_grading_trivial F A hA⟩
  · -- Part 1b: Pointed rings have no adjoint
    exact pointed_no_adjoint
  · -- Part 1c: Cyclic rings
    intro n hn
    refine ⟨mkCyclicRing n hn, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩,
      mkCyclicRing_pointed n hn, pointed_no_adjoint (mkCyclicRing n hn) (mkCyclicRing_pointed n hn)⟩
  · -- Part 1d: Tambara-Yamagami rings
    intro n hn
    exact ⟨mkTYRing n hn, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, mkTYRing_no_adjoint n hn⟩
  · -- Part 2: Verlinde SU(2)_k classification
    intro k _
    refine ⟨mkSU2Verlinde k, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_⟩
    · intro h j
      exact su2_adjoint_iff k j
    · intro hk2 A hA
      have := (su2_adjoint_iff k A).mp hA
      omega
    · intro hk3 h
      exact ⟨su2_strong_adjoint_two k hk3, su2_strong_adjoint_unique k hk3⟩
  · -- Part 3a: Non-uniqueness inside SU(2)_k for k >= 6
    intro k hk6
    refine ⟨mkSU2Verlinde k, rfl, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_⟩
    · exact (su2_adjoint_iff k ⟨2, by omega⟩).mpr ⟨Nat.zero_lt_succ 1, by simp, by dsimp; omega⟩
    · exact (su2_adjoint_iff k ⟨4, by omega⟩).mpr ⟨Nat.zero_lt_succ 3, by simp, by dsimp; omega⟩
    · intro heq
      have hval : (4 : Nat) = 2 := congrArg Fin.val heq
      omega
  · -- Part 3b: Rep(S_3)
    refine ⟨mkRepS3Ring, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩,
      ⟨⟨2, (by decide : 2 < 3)⟩, mkRepS3Ring_strong_adjoint⟩, ?_⟩
    intro k V hV iso
    by_cases hk2 : k ≤ 2
    · exact iso_su2_no_adjoint_of_le2 mkRepS3Ring
        ⟨⟨2, (by decide : 2 < 3)⟩, mkRepS3Ring_strong_adjoint.1⟩ k hk2 V hV iso
    · rcases hV with ⟨hrank, _, _, _⟩
      let emb : Fin 4 → Fin V.rank := fun x => ⟨x.val, by omega⟩
      apply fin3_pigeonhole (fun x => iso.invFun (emb x))
      intro a b hab
      have h1 := congrArg iso.toFun hab
      rw [iso.right_inv, iso.right_inv] at h1
      have hval : (emb a).val = (emb b).val := congrArg Fin.val h1
      exact Fin.ext hval
  · -- Part 3c: Generalized rank-2 rings
    intro m hm
    refine ⟨mkRank2Ring m, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩,
      ⟨⟨1, (by decide : 1 < 2)⟩, mkRank2Ring_strong_adjoint m hm⟩, ?_⟩
    intro k V hV iso
    by_cases hk2 : k ≤ 2
    · exact iso_su2_no_adjoint_of_le2 (mkRank2Ring m)
        ⟨⟨1, (by decide : 1 < 2)⟩, (mkRank2Ring_strong_adjoint m hm).1⟩ k hk2 V hV iso
    · rcases hV with ⟨hrank, _, _, _⟩
      let emb : Fin 3 → Fin V.rank := fun x => ⟨x.val, by omega⟩
      apply fin2_pigeonhole (fun x => iso.invFun (emb x))
      intro a b hab
      have h1 := congrArg iso.toFun hab
      rw [iso.right_inv, iso.right_inv] at h1
      have hval : (emb a).val = (emb b).val := congrArg Fin.val h1
      exact Fin.ext hval

end OMA.P_mo_480752

theorem OMA.solution : type_of% @OMA.S_mo_480752.main :=
  OMA.P_mo_480752.main_proof
