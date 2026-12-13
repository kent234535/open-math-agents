import OMAStatements.S_mo_365570

open scoped BigOperators
open OMA.S_mo_365570

namespace OMA.P_mo_365570

private theorem my_mul_sum {α : Type*} [DecidableEq α] (s : Finset α) (a : Int) (f : α → Int) :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, mul_add, ih, Finset.sum_insert hxs]

private theorem my_sum_comm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β → Int) :
    (∑ x ∈ s, ∑ y ∈ t, f x y) = ∑ y ∈ t, ∑ x ∈ s, f x y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_insert hxs]

/-! ### Part 1: Antisymmetry and vanishing on repeated exponents -/

theorem vandermondeCoeff_perm {l : Nat} (alpha : Fin l → Nat) (τ : Equiv.Perm (Fin l)) :
    vandermondeCoeff (fun i => alpha (τ i)) =
      (Equiv.Perm.sign τ : Int) * vandermondeCoeff alpha := by
  unfold vandermondeCoeff
  rw [my_mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ (fun σ => ?_)
  dsimp only [Equiv.coe_mulRight]
  have hiff :
      (∀ i : Fin l, alpha (τ i) = staircase l (σ i)) ↔
        (∀ i : Fin l, alpha i = staircase l ((σ * τ⁻¹) i)) := by
    constructor
    · intro h i
      have hi := h (τ⁻¹ i)
      simpa [Equiv.Perm.mul_apply] using hi
    · intro h i
      have hi := h (τ i)
      simpa [Equiv.Perm.mul_apply] using hi
  by_cases h : ∀ i : Fin l, alpha (τ i) = staircase l (σ i)
  · have h' : ∀ i : Fin l, alpha i = staircase l ((σ * τ⁻¹) i) := hiff.mp h
    rw [if_pos h, if_pos h']
    have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign τ * Equiv.Perm.sign (σ * τ⁻¹) := by
      rw [map_mul, map_inv, mul_comm (Equiv.Perm.sign τ), mul_assoc, inv_mul_cancel, mul_one]
    rw [hsign, Units.val_mul]
  · have h' : ¬ ∀ i : Fin l, alpha i = staircase l ((σ * τ⁻¹) i) := fun hc => h (hiff.mpr hc)
    rw [if_neg h, if_neg h', mul_zero]

theorem shiftAt_comp {l : Nat} (alpha : Fin l → Nat) (τ : Equiv.Perm (Fin l))
    (i : Fin l) (r : Nat) :
    shiftAt (fun k => alpha (τ k)) i r = fun k => shiftAt alpha (τ i) r (τ k) := by
  funext k
  unfold shiftAt
  by_cases hk : k = i
  · subst hk
    simp
  · have htk : τ k ≠ τ i := fun hc => hk (τ.injective hc)
    simp [hk, htk]

theorem frobCoeff_perm {l : Nat} (alpha : Fin l → Nat) (mu : List Nat)
    (τ : Equiv.Perm (Fin l)) :
    frobCoeff (fun i => alpha (τ i)) mu =
      (Equiv.Perm.sign τ : Int) * frobCoeff alpha mu := by
  induction mu generalizing alpha with
  | nil =>
    exact vandermondeCoeff_perm alpha τ
  | cons r rs ih =>
    simp only [frobCoeff]
    rw [my_mul_sum]
    refine Fintype.sum_equiv τ _ _ (fun i => ?_)
    by_cases hr : r ≤ alpha (τ i)
    · simp only [hr, ↓reduceIte]
      rw [shiftAt_comp, ih]
    · simp only [hr, ↓reduceIte, mul_zero]

theorem frobCoeff_eq_zero_of_eq {l : Nat} (alpha : Fin l → Nat) (mu : List Nat)
    (i j : Fin l) (hij : i ≠ j) (heq : alpha i = alpha j) :
    frobCoeff alpha mu = 0 := by
  have hcomp : (fun k => alpha (Equiv.swap i j k)) = alpha := by
    funext k
    by_cases hki : k = i
    · subst hki
      simpa using heq.symm
    · by_cases hkj : k = j
      · subst hkj
        simpa using heq
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hperm := frobCoeff_perm alpha mu (Equiv.swap i j)
  rw [hcomp, Equiv.Perm.sign_swap hij] at hperm
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at hperm
  omega

/-! ### Part 2: Cycle-type permutation invariance and degree conservation -/

theorem frobCoeff_swap {l : Nat} (alpha : Fin l → Nat) (r s : Nat) (rs : List Nat) :
    frobCoeff alpha (r :: s :: rs) = frobCoeff alpha (s :: r :: rs) := by
  simp only [frobCoeff]
  have hcollapse : ∀ (a b : Nat) (f : Fin l → Fin l → Int),
      (∑ i : Fin l, if a ≤ alpha i then
          ∑ j : Fin l, if b ≤ shiftAt alpha i a j then f i j else 0
        else 0) =
      ∑ i : Fin l, ∑ j : Fin l,
        if a ≤ alpha i ∧ b ≤ shiftAt alpha i a j then f i j else 0 := by
    intro a b f
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases ha : a ≤ alpha i
    · simp [ha]
    · simp [ha]
  rw [hcollapse, hcollapse, my_sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  by_cases hij : i = j
  · subst hij
    have hcond : (r ≤ alpha i ∧ s ≤ shiftAt alpha i r i) ↔
        (s ≤ alpha i ∧ r ≤ shiftAt alpha i s i) := by
      unfold shiftAt
      simp only [↓reduceIte]
      omega
    have hshift : shiftAt (shiftAt alpha i r) i s = shiftAt (shiftAt alpha i s) i r := by
      funext k
      unfold shiftAt
      by_cases hk : k = i
      · subst hk
        simp only [↓reduceIte]
        omega
      · simp [hk]
    by_cases hc : r ≤ alpha i ∧ s ≤ shiftAt alpha i r i
    · have hc' : s ≤ alpha i ∧ r ≤ shiftAt alpha i s i := hcond.mp hc
      simp only [hc, hc', hshift]
    · have hc' : ¬ (s ≤ alpha i ∧ r ≤ shiftAt alpha i s i) := fun h => hc (hcond.mpr h)
      simp only [hc, hc', ↓reduceIte]
  · have hji : j ≠ i := Ne.symm hij
    have hcond : (r ≤ alpha i ∧ s ≤ shiftAt alpha i r j) ↔
        (s ≤ alpha j ∧ r ≤ shiftAt alpha j s i) := by
      unfold shiftAt
      simp [hij, hji, and_comm]
    have hshift : shiftAt (shiftAt alpha i r) j s = shiftAt (shiftAt alpha j s) i r := by
      funext k
      unfold shiftAt
      by_cases hki : k = i
      · subst hki
        simp [hij]
      · by_cases hkj : k = j
        · subst hkj
          simp [hji]
        · simp [hki, hkj]
    by_cases hc : r ≤ alpha i ∧ s ≤ shiftAt alpha i r j
    · have hc' : s ≤ alpha j ∧ r ≤ shiftAt alpha j s i := hcond.mp hc
      simp only [hc, hc', hshift]
    · have hc' : ¬ (s ≤ alpha j ∧ r ≤ shiftAt alpha j s i) := fun h => hc (hcond.mpr h)
      simp only [hc, hc', ↓reduceIte]

theorem frobCoeff_perm_list {l : Nat} (alpha : Fin l → Nat) {mu₁ mu₂ : List Nat}
    (hperm : List.Perm mu₁ mu₂) :
    frobCoeff alpha mu₁ = frobCoeff alpha mu₂ := by
  induction hperm generalizing alpha with
  | nil => rfl
  | cons r _ ih =>
    simp only [frobCoeff]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hr : r ≤ alpha i
    · simp only [hr, ↓reduceIte]
      exact ih (shiftAt alpha i r)
    · simp only [hr, ↓reduceIte]
  | swap s r rs =>
    exact frobCoeff_swap alpha r s rs
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ alpha).trans (ih₂ alpha)

private theorem sum_shiftAt {l : Nat} (alpha : Fin l → Nat) (i : Fin l) (r : Nat)
    (hr : r ≤ alpha i) :
    (∑ k : Fin l, shiftAt alpha i r k) + r = ∑ k : Fin l, alpha k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have herase :
      ∑ k ∈ Finset.univ.erase i, shiftAt alpha i r k =
        ∑ k ∈ Finset.univ.erase i, alpha k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [shiftAt, hki]
  rw [herase]
  unfold shiftAt
  simp only [↓reduceIte]
  omega

theorem frobCoeff_eq_zero_of_sum_ne {l : Nat} (alpha : Fin l → Nat) (mu : List Nat)
    (hsum : (∑ i : Fin l, alpha i) ≠ (∑ i : Fin l, staircase l i) + mu.sum) :
    frobCoeff alpha mu = 0 := by
  induction mu generalizing alpha with
  | nil =>
    simp only [List.sum_nil, add_zero] at hsum
    unfold frobCoeff vandermondeCoeff
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    have hfalse : ¬ ∀ i : Fin l, alpha i = staircase l (σ i) := by
      intro h
      apply hsum
      calc
        ∑ i : Fin l, alpha i = ∑ i : Fin l, staircase l (σ i) :=
          Finset.sum_congr rfl (fun i _ => h i)
        _ = ∑ i : Fin l, staircase l i :=
          Fintype.sum_equiv σ _ _ (fun _ => rfl)
    simp [hfalse]
  | cons r rs ih =>
    simp only [List.sum_cons] at hsum
    simp only [frobCoeff]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hr : r ≤ alpha i
    · simp only [hr, ↓reduceIte]
      apply ih
      have hs := sum_shiftAt alpha i r hr
      omega
    · simp [hr]

/-! ### Part 3: Murnaghan–Nakayama weighted rim-hook tableau equivalence -/

private theorem staircase_inj {l : Nat} : Function.Injective (staircase l) := by
  intro i j hij
  unfold staircase at hij
  ext
  omega

private theorem betaSeq_strictAnti {l : Nat} {lam : Fin l → Nat} (hlam : IsPartition lam)
    {i j : Fin l} (hij : i < j) :
    betaSeq lam j < betaSeq lam i := by
  have hle : lam j ≤ lam i := hlam i j (le_of_lt hij)
  unfold betaSeq staircase
  omega

/-- The `(d + 1)`-cycle bubbling index `i` down to `i + d`. -/
private def adjCycle {l : Nat} (i : Fin l) : (d : Nat) → (i.val + d < l) → Equiv.Perm (Fin l)
  | 0, _ => 1
  | d + 1, hd =>
      adjCycle i d (by omega) *
        Equiv.swap ⟨i.val + d, by omega⟩ ⟨i.val + d + 1, hd⟩

private theorem sign_adjCycle {l : Nat} (i : Fin l) :
    ∀ (d : Nat) (hd : i.val + d < l),
      (Equiv.Perm.sign (adjCycle i d hd) : Int) = (-1 : Int) ^ d
  | 0, _ => by
      simp [adjCycle]
  | d + 1, hd => by
      unfold adjCycle
      have hne : (⟨i.val + d, by omega⟩ : Fin l) ≠ ⟨i.val + d + 1, hd⟩ := by
        intro hc
        have := congrArg Fin.val hc
        dsimp only at this
        omega
      rw [map_mul, Units.val_mul, sign_adjCycle i d (by omega), Equiv.Perm.sign_swap hne]
      simp [pow_succ]

private theorem adjCycle_apply {l : Nat} (i : Fin l) :
    ∀ (d : Nat) (hd : i.val + d < l) (k : Fin l),
      (∀ hk : i.val ≤ k.val ∧ k.val < i.val + d,
        adjCycle i d hd k = ⟨k.val + 1, by omega⟩) ∧
      (k.val = i.val + d → adjCycle i d hd k = i) ∧
      (k.val < i.val ∨ i.val + d < k.val → adjCycle i d hd k = k)
  | 0, _, k => by
      refine ⟨fun h => by omega, fun h => ?_, fun _ => rfl⟩
      ext
      simpa [adjCycle] using h
  | d + 1, hd, k => by
      have ih := adjCycle_apply i d (by omega)
      set a : Fin l := ⟨i.val + d, by omega⟩
      set b : Fin l := ⟨i.val + d + 1, hd⟩
      have hne : a ≠ b := by
        intro hc
        have := congrArg Fin.val hc
        dsimp only [a, b] at this
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro hk
        by_cases hkd : k.val = i.val + d
        · have hka : k = a := by ext; exact hkd
          subst hka
          simp only [adjCycle, Equiv.Perm.mul_apply]
          change adjCycle i d (by omega) (Equiv.swap a b a) = b
          rw [Equiv.swap_apply_left]
          have hb_out : b.val < i.val ∨ i.val + d < b.val := Or.inr (by simp [b])
          rw [(ih b).2.2 hb_out]
        · have hka : k ≠ a := by intro hc; apply hkd; exact congrArg Fin.val hc
          have hkb : k ≠ b := by intro hc; have := congrArg Fin.val hc; simp [b] at this; omega
          simp only [adjCycle, Equiv.Perm.mul_apply]
          change adjCycle i d (by omega) (Equiv.swap a b k) = ⟨k.val + 1, by omega⟩
          rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
          exact (ih k).1 ⟨hk.1, by omega⟩
      · intro hkb_val
        have hkb : k = b := by ext; exact hkb_val
        subst hkb
        simp only [adjCycle, Equiv.Perm.mul_apply]
        change adjCycle i d (by omega) (Equiv.swap a b b) = i
        rw [Equiv.swap_apply_right]
        exact (ih a).2.1 rfl
      · intro hk
        have hka : k ≠ a := by intro hc; have := congrArg Fin.val hc; simp [a] at this; omega
        have hkb : k ≠ b := by intro hc; have := congrArg Fin.val hc; simp [b] at this; omega
        simp only [adjCycle, Equiv.Perm.mul_apply]
        change adjCycle i d (by omega) (Equiv.swap a b k) = k
        rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
        apply (ih k).2.2
        omega

private theorem lam_pos_on_rimHook {l : Nat} {lam : Fin l → Nat} (hlam : IsPartition lam)
    {r : Nat} {i j : Fin l} (hrh : isRimHook lam r i j)
    {k : Fin l} (hki : i ≤ k) (hkj : k < j) :
    1 ≤ lam ⟨k.val + 1, Nat.lt_of_le_of_lt hkj j.isLt⟩ := by
  by_contra h0
  have hzero : lam ⟨k.val + 1, Nat.lt_of_le_of_lt hkj j.isLt⟩ = 0 := by omega
  set k1 : Fin l := ⟨k.val + 1, Nat.lt_of_le_of_lt hkj j.isLt⟩
  have hlt_k1 : betaSeq lam i - r < betaSeq lam k1 := by
    apply hrh.2.2.1 k1
    · show i.val < k.val + 1; omega
    · show k.val + 1 ≤ j.val; exact hkj
  have hk1_val : betaSeq lam k1 = l - 1 - (k.val + 1) := by
    unfold betaSeq staircase
    rw [hzero]
    simp [k1]
  set m : Fin l := ⟨l - 1 - (betaSeq lam i - r), by omega⟩
  have hk1m : k1 ≤ m := by
    show k.val + 1 ≤ l - 1 - (betaSeq lam i - r)
    omega
  have hm_zero : lam m = 0 := by
    have := hlam k1 m hk1m
    omega
  have hm_val : m.val = l - 1 - (betaSeq lam i - r) := rfl
  have hbi_bound : betaSeq lam i - r < l - 1 - (k.val + 1) := by omega
  have hm_beta : betaSeq lam m = betaSeq lam i - r := by
    change lam m + (l - 1 - m.val) = betaSeq lam i - r
    rw [hm_zero, hm_val]
    omega
  have him : i < m := by
    show i.val < m.val
    have : i.val ≤ k.val := hki
    have : k.val + 1 ≤ m.val := hk1m
    omega
  by_cases hmj : m ≤ j
  · have hlt := hrh.2.2.1 m him hmj
    omega
  · have hgt := hrh.2.2.2 m (not_le.mp hmj)
    omega

private theorem staircase_le_sub_of_rimHook {l : Nat} {lam : Fin l → Nat}
    {r : Nat} {i j : Fin l} (hrh : isRimHook lam r i j) :
    staircase l j ≤ betaSeq lam i - r := by
  by_cases hj : j.val + 1 < l
  · set j1 : Fin l := ⟨j.val + 1, hj⟩
    have hlt := hrh.2.2.2 j1 (by show j.val < j.val + 1; omega)
    unfold betaSeq staircase at hlt ⊢
    simp only [j1] at hlt
    omega
  · unfold staircase
    omega

private theorem betaSeq_removeRimHook {l : Nat} {lam : Fin l → Nat} (hlam : IsPartition lam)
    {r : Nat} {i j : Fin l} (hrh : isRimHook lam r i j) :
    betaSeq (removeRimHook lam r i j) =
      fun k => shiftAt (betaSeq lam) i r (adjCycle i (j.val - i.val) (by have := hrh.1; omega) k) := by
  have hij : i ≤ j := hrh.1
  have hd : i.val + (j.val - i.val) < l := by omega
  have hcyc := adjCycle_apply i (j.val - i.val) hd
  funext k
  unfold betaSeq removeRimHook
  by_cases hmid : i ≤ k ∧ k < j
  · have hpos := lam_pos_on_rimHook hlam hrh hmid.1 hmid.2
    have hc := (hcyc k).1 ⟨hmid.1, by show k.val < i.val + (j.val - i.val); omega⟩
    have hne : (⟨k.val + 1, by omega⟩ : Fin l) ≠ i := by
      intro heq
      have := congrArg Fin.val heq
      dsimp only at this
      have : i.val ≤ k.val := hmid.1
      omega
    rw [dif_pos hmid, hc]
    simp only [shiftAt, hne, ↓reduceIte]
    unfold staircase
    dsimp only
    omega
  · by_cases hkj : k = j
    · subst hkj
      have hmid_false : ¬ (i ≤ k ∧ k < k) := fun h => Nat.lt_irrefl _ h.2
      have hc := (hcyc k).2.1 (by omega)
      have hst := staircase_le_sub_of_rimHook hrh
      rw [hc]
      simp only [hmid_false, ↓reduceDIte, ↓reduceIte, shiftAt]
      exact Nat.sub_add_cancel hst
    · have hout : k.val < i.val ∨ i.val + (j.val - i.val) < k.val := by
        have : ¬ (i.val ≤ k.val ∧ k.val < j.val) := hmid
        have : k.val ≠ j.val := fun hc => hkj (Fin.ext hc)
        omega
      have hc := (hcyc k).2.2 hout
      have hki : k ≠ i := by
        intro heq
        subst heq
        omega
      rw [hc]
      simp only [hmid, ↓reduceDIte, hkj, ↓reduceIte, shiftAt, hki]

private theorem isPartition_removeRimHook {l : Nat} {lam : Fin l → Nat} (hlam : IsPartition lam)
    {r : Nat} {i j : Fin l} (hrh : isRimHook lam r i j) :
    IsPartition (removeRimHook lam r i j) := by
  have hbeta := betaSeq_removeRimHook hlam hrh
  have hstrict : ∀ a b : Fin l, a < b →
      betaSeq (removeRimHook lam r i j) b < betaSeq (removeRimHook lam r i j) a := by
    have hval : ∀ k : Fin l, betaSeq (removeRimHook lam r i j) k =
        if h : i ≤ k ∧ k < j then betaSeq lam ⟨k.val + 1, Nat.lt_of_le_of_lt h.2 j.isLt⟩
        else if k = j then betaSeq lam i - r
        else betaSeq lam k := by
      intro k
      have hij : i ≤ j := hrh.1
      have hd : i.val + (j.val - i.val) < l := by omega
      have hcyc := adjCycle_apply i (j.val - i.val) hd k
      rw [hbeta]
      by_cases hmid : i ≤ k ∧ k < j
      · have hc := hcyc.1 ⟨hmid.1, by omega⟩
        have hne : (⟨k.val + 1, by omega⟩ : Fin l) ≠ i := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; have : i.val ≤ k.val := hmid.1; omega
        simp [hmid, hc, shiftAt, hne]
      · by_cases hkj : k = j
        · subst hkj
          have hc := hcyc.2.1 (by omega)
          simp [hc, shiftAt]
        · have hout : k.val < i.val ∨ i.val + (j.val - i.val) < k.val := by
            have : ¬ (i.val ≤ k.val ∧ k.val < j.val) := hmid
            have : k.val ≠ j.val := fun hc => hkj (Fin.ext hc)
            omega
          have hc := hcyc.2.2 hout
          have hki : k ≠ i := by intro heq; subst heq; omega
          simp [hmid, hkj, hc, shiftAt, hki]
    intro a b hab
    rw [hval a, hval b]
    have hij := hrh.1
    by_cases ha : i ≤ a ∧ a < j <;> by_cases hb : i ≤ b ∧ b < j
    · simp only [ha, hb]
      exact betaSeq_strictAnti hlam (by show a.val + 1 < b.val + 1; omega)
    · by_cases hbj : b = j
      · subst hbj
        simp only [ha, hb, ↓reduceDIte, ↓reduceIte]
        exact hrh.2.2.1 ⟨a.val + 1, Nat.lt_of_le_of_lt ha.2 b.isLt⟩
          (by show i.val < a.val + 1; omega) (by show a.val + 1 ≤ b.val; exact ha.2)
      · simp only [ha, hb, ↓reduceDIte, hbj, ↓reduceIte]
        exact betaSeq_strictAnti hlam (by show a.val + 1 < b.val; omega)
    · by_cases haj : a = j
      · subst haj
        exfalso
        exact Nat.not_lt_of_le (le_of_lt hb.2) hab
      · simp only [ha, hb, ↓reduceDIte, haj, ↓reduceIte]
        exact betaSeq_strictAnti hlam (by show a.val < b.val + 1; omega)
    · by_cases haj : a = j <;> by_cases hbj : b = j
      · subst haj; subst hbj; exact absurd hab (lt_irrefl _)
      · subst haj
        simp only [ha, hb, ↓reduceDIte, hbj, ↓reduceIte]
        exact hrh.2.2.2 b hab
      · subst hbj
        simp only [ha, hb, ↓reduceDIte, haj, ↓reduceIte]
        have hai : a < i := by
          have : ¬ (i.val ≤ a.val ∧ a.val < b.val) := ha
          have : a.val < b.val := hab
          show a.val < i.val; omega
        have hlt := betaSeq_strictAnti hlam hai
        omega
      · simp only [ha, hb, ↓reduceDIte, haj, hbj, ↓reduceIte]
        exact betaSeq_strictAnti hlam hab
  have hstep : ∀ (a : Fin l) (d : Nat) (hd : a.val + d < l),
      removeRimHook lam r i j ⟨a.val + d, hd⟩ ≤ removeRimHook lam r i j a := by
    intro a d
    induction d with
    | zero =>
      intro _
      exact le_rfl
    | succ d ih =>
      intro hd
      have h1 : removeRimHook lam r i j ⟨a.val + d, by omega⟩ ≤ removeRimHook lam r i j a :=
        ih (by omega)
      have hs := hstrict ⟨a.val + d, by omega⟩ ⟨a.val + (d + 1), hd⟩
        (by show a.val + d < a.val + (d + 1); omega)
      unfold betaSeq staircase at hs
      dsimp only at hs
      omega
  intro a b hab
  have hle := hstep a (b.val - a.val) (by omega)
  have hbe : (⟨a.val + (b.val - a.val), by omega⟩ : Fin l) = b := by
    ext
    dsimp only
    have : a.val ≤ b.val := hab
    omega
  rwa [hbe] at hle

private theorem isRimHook_unique {l : Nat} {lam : Fin l → Nat} {r : Nat} {i j₁ j₂ : Fin l}
    (h₁ : isRimHook lam r i j₁) (h₂ : isRimHook lam r i j₂) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha := h₁.2.2.2 j₂ hlt
    have hb := h₂.2.2.1 j₂ (lt_of_le_of_lt h₁.1 hlt) le_rfl
    omega
  · have ha := h₂.2.2.2 j₁ hgt
    have hb := h₁.2.2.1 j₁ (lt_of_le_of_lt h₂.1 hgt) le_rfl
    omega

private theorem exists_isRimHook_of_no_collision {l : Nat} {lam : Fin l → Nat}
    (hlam : IsPartition lam) {r : Nat} {i : Fin l}
    (hr : r ≤ betaSeq lam i)
    (hnc : ∀ m : Fin l, m ≠ i → betaSeq lam i - r ≠ betaSeq lam m) :
    ∃ j : Fin l, isRimHook lam r i j := by
  let S : Finset (Fin l) :=
    Finset.univ.filter (fun k : Fin l => i ≤ k ∧ (k = i ∨ betaSeq lam i - r < betaSeq lam k))
  have hiS : i ∈ S := by
    simp [S]
  let j : Fin l := S.max' ⟨i, hiS⟩
  have hjS : j ∈ S := Finset.max'_mem S ⟨i, hiS⟩
  have hj_prop : i ≤ j ∧ (j = i ∨ betaSeq lam i - r < betaSeq lam j) := (Finset.mem_filter.mp hjS).2
  refine ⟨j, hj_prop.1, hr, ?_, ?_⟩
  · intro k hik hkj
    have hji : j ≠ i := by
      intro hc
      rw [hc] at hkj
      exact absurd (lt_of_lt_of_le hik hkj) (lt_irrefl _)
    have hlt_j : betaSeq lam i - r < betaSeq lam j := hj_prop.2.resolve_left hji
    by_cases heq : k = j
    · subst heq; exact hlt_j
    · exact lt_trans hlt_j (betaSeq_strictAnti hlam (lt_of_le_of_ne hkj heq))
  · intro k hjk
    have hk_not_S : k ∉ S := fun hkS =>
      not_lt_of_ge (Finset.le_max' S k hkS) hjk
    have hik : i ≤ k := le_of_lt (lt_of_le_of_lt hj_prop.1 hjk)
    have hki : k ≠ i := ne_of_gt (lt_of_le_of_lt hj_prop.1 hjk)
    have hnotgt : ¬ (betaSeq lam i - r < betaSeq lam k) := by
      intro hc
      apply hk_not_S
      simp [S, hik, hc]
    have hne := hnc k hki
    omega

theorem frobCoeff_betaSeq_eq_mnChar {l : Nat} (lam : Fin l → Nat) (mu : List Nat)
    (hlam : IsPartition lam) :
    frobCoeff (betaSeq lam) mu = mnChar lam mu := by
  induction mu generalizing lam with
  | nil =>
    by_cases hzero : ∀ i : Fin l, lam i = 0
    · simp only [mnChar, hzero]
      have hbeta : betaSeq lam = staircase l := by
        funext i
        simp [betaSeq, hzero i]
      rw [hbeta]
      unfold frobCoeff vandermondeCoeff
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin l))]
      · simp
      · intro σ _ hσ1
        have hfalse : ¬ ∀ i : Fin l, staircase l i = staircase l (σ i) := by
          intro h
          apply hσ1
          exact Equiv.ext (fun i => (staircase_inj (h i)).symm)
        simp [hfalse]
      · intro h
        exact absurd (Finset.mem_univ 1) h
    · simp only [mnChar, hzero, ↓reduceIte]
      apply frobCoeff_eq_zero_of_sum_ne
      simp only [List.sum_nil, add_zero]
      have hsum_beta :
          ∑ i : Fin l, betaSeq lam i =
            (∑ i : Fin l, lam i) + ∑ i : Fin l, staircase l i := by
        unfold betaSeq
        exact Finset.sum_add_distrib
      rw [hsum_beta]
      have hpos : 0 < ∑ i : Fin l, lam i := by
        have hex : ∃ i : Fin l, lam i ≠ 0 := by
          by_contra hall
          apply hzero
          intro i
          by_contra hi
          exact hall ⟨i, hi⟩
        rcases hex with ⟨i, hi⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        omega
      omega
  | cons r rs ih =>
    simp only [frobCoeff, mnChar]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hr : r ≤ betaSeq lam i
    · simp only [hr, ↓reduceIte]
      by_cases hcoll : ∃ m : Fin l, m ≠ i ∧ betaSeq lam i - r = betaSeq lam m
      · rcases hcoll with ⟨m, hmi, hm_eq⟩
        have hlhs : frobCoeff (shiftAt (betaSeq lam) i r) rs = 0 := by
          apply frobCoeff_eq_zero_of_eq _ rs i m (Ne.symm hmi)
          simp [shiftAt, hmi, hm_eq]
        rw [hlhs]
        symm
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have hnotrh : ¬ isRimHook lam r i j := by
          intro hrh
          by_cases hmi_lt : m < i
          · have hlt := betaSeq_strictAnti hlam hmi_lt
            omega
          · have him : i < m := lt_of_le_of_ne (not_lt.mp hmi_lt) (Ne.symm hmi)
            by_cases hmj : m ≤ j
            · have := hrh.2.2.1 m him hmj
              omega
            · have := hrh.2.2.2 m (not_le.mp hmj)
              omega
        simp [hnotrh]
      · have hnc : ∀ m : Fin l, m ≠ i → betaSeq lam i - r ≠ betaSeq lam m := by
          intro m hmi heq
          exact hcoll ⟨m, hmi, heq⟩
        rcases exists_isRimHook_of_no_collision hlam hr hnc with ⟨j₀, hj₀⟩
        rw [Finset.sum_eq_single j₀]
        · simp only [hj₀, ↓reduceIte]
          have hpart' := isPartition_removeRimHook hlam hj₀
          rw [← ih (removeRimHook lam r i j₀) hpart']
          have hbeta' := betaSeq_removeRimHook hlam hj₀
          rw [hbeta']
          have hd : i.val + (j₀.val - i.val) < l := by have := hj₀.1; omega
          rw [frobCoeff_perm (shiftAt (betaSeq lam) i r) rs (adjCycle i (j₀.val - i.val) hd)]
          rw [sign_adjCycle i (j₀.val - i.val) hd]
          rw [← mul_assoc, ← sq]
          have hsq : ((-1 : Int) ^ (j₀.val - i.val)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          rw [hsq, one_mul]
        · intro j _ hjj₀
          have hnotrh : ¬ isRimHook lam r i j := fun hj => hjj₀ (isRimHook_unique hj hj₀)
          simp [hnotrh]
        · intro h
          exact absurd (Finset.mem_univ j₀) h
    · simp only [hr, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hnotrh : ¬ isRimHook lam r i j := fun h => hr h.2.1
      simp [hnotrh]

/-! ### Part 4: Exact trivial character (`rowPart`) -/

private theorem isRimHook_rowPart_iff {l n r : Nat} (hl : 0 < l) (hr : 0 < r) (hrn : r ≤ n)
    (i j : Fin l) :
    isRimHook (rowPart l n) r i j ↔ i = ⟨0, hl⟩ ∧ j = ⟨0, hl⟩ := by
  constructor
  · intro hrh
    have hi0 : i = ⟨0, hl⟩ := by
      by_contra hne
      have hi_pos : 0 < i.val := by
        have : i.val ≠ 0 := fun hc => hne (Fin.ext hc)
        omega
      have hbi : betaSeq (rowPart l n) i = l - 1 - i.val := by
        unfold betaSeq rowPart staircase
        have : i.val ≠ 0 := by omega
        simp [this]
      have hle : r ≤ l - 1 - i.val := by rw [← hbi]; exact hrh.2.1
      set m : Fin l := ⟨i.val + r, by omega⟩
      have hm_beta : betaSeq (rowPart l n) m = betaSeq (rowPart l n) i - r := by
        unfold betaSeq rowPart staircase
        have hi0' : i.val ≠ 0 := by omega
        simp [hi0', m]
        omega
      have him : i < m := by show i.val < i.val + r; omega
      by_cases hmj : m ≤ j
      · have := hrh.2.2.1 m him hmj; omega
      · have := hrh.2.2.2 m (not_le.mp hmj); omega
    subst hi0
    refine ⟨rfl, ?_⟩
    by_contra hjne
    have hj_pos : 0 < j.val := by
      have : j.val ≠ 0 := fun hc => hjne (Fin.ext hc)
      omega
    have hlt := hrh.2.2.1 j hj_pos le_rfl
    unfold betaSeq rowPart staircase at hlt
    have hj0 : j.val ≠ 0 := by omega
    simp only [↓reduceIte, hj0, zero_add] at hlt
    omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨le_rfl, ?_, fun k hk hkle => absurd (lt_of_lt_of_le hk hkle) (lt_irrefl _), ?_⟩
    · unfold betaSeq rowPart staircase
      simp only [↓reduceIte]
      omega
    · intro k hk
      unfold betaSeq rowPart staircase
      have hk0 : k.val ≠ 0 := by have : 0 < k.val := hk; omega
      simp only [↓reduceIte, hk0, zero_add]
      omega

private theorem removeRimHook_rowPart {l n r : Nat} (hl : 0 < l) :
    removeRimHook (rowPart l n) r ⟨0, hl⟩ ⟨0, hl⟩ = rowPart l (n - r) := by
  funext k
  unfold removeRimHook rowPart betaSeq staircase
  by_cases hk : k = ⟨0, hl⟩
  · subst hk
    simp only [lt_irrefl, and_false, ↓reduceDIte, ↓reduceIte]
    omega
  · have hk0 : k.val ≠ 0 := fun hc => hk (Fin.ext hc)
    have hnot : ¬ ((⟨0, hl⟩ : Fin l) ≤ k ∧ k < ⟨0, hl⟩) := by
      intro h; exact Nat.not_lt_zero k.val h.2
    simp [hnot, hk, hk0]

theorem mnChar_rowPart (l n : Nat) (mu : List Nat) (hl : 0 < l)
    (hpos : ∀ r ∈ mu, 0 < r) (hsum : mu.sum = n) :
    mnChar (rowPart l n) mu = 1 := by
  induction mu generalizing n with
  | nil =>
    simp only [List.sum_nil] at hsum
    subst hsum
    simp [mnChar, rowPart]
  | cons r rs ih =>
    simp only [List.sum_cons] at hsum
    have hr : 0 < r := hpos r (List.mem_cons_self ..)
    have hrn : r ≤ n := by omega
    simp only [mnChar]
    rw [Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
    · rw [Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
      · have hrh := (isRimHook_rowPart_iff hl hr hrn ⟨0, hl⟩ ⟨0, hl⟩).mpr ⟨rfl, rfl⟩
        simp only [hrh, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
        rw [removeRimHook_rowPart hl]
        exact ih (n - r) (fun s hs => hpos s (List.mem_cons_of_mem r hs)) (by omega)
      · intro j _ hjne
        have hnot : ¬ isRimHook (rowPart l n) r ⟨0, hl⟩ j := by
          rw [isRimHook_rowPart_iff hl hr hrn]
          rintro ⟨_, rfl⟩
          exact hjne rfl
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hine
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hnot : ¬ isRimHook (rowPart l n) r i j := by
        rw [isRimHook_rowPart_iff hl hr hrn]
        rintro ⟨rfl, _⟩
        exact hine rfl
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 5: Exact sign character (`colPart`) -/

private theorem betaSeq_colPart {l n : Nat} (k : Fin l) :
    betaSeq (colPart l n) k = if k.val < n then l - k.val else l - 1 - k.val := by
  unfold betaSeq colPart staircase
  by_cases hk : k.val < n
  · simp only [hk, ↓reduceIte]
    omega
  · simp only [hk, ↓reduceIte]
    omega

private theorem isRimHook_colPart_iff {l n r : Nat} (hnl : n ≤ l) (hr : 0 < r) (hrn : r ≤ n)
    (i j : Fin l) :
    isRimHook (colPart l n) r i j ↔ i.val = n - r ∧ j.val = n - 1 := by
  constructor
  · intro hrh
    have hi_eq : i.val = n - r := by
      by_contra hne
      have hbi := betaSeq_colPart (l := l) (n := n) i
      by_cases hi1 : i.val < n - r
      · have hi_lt : i.val < n := by omega
        simp only [hi_lt, ↓reduceIte] at hbi
        set m : Fin l := ⟨i.val + r, by omega⟩
        have hbm := betaSeq_colPart (l := l) (n := n) m
        have hm_lt : m.val < n := by simp [m]; omega
        simp only [hm_lt, ↓reduceIte] at hbm
        have hm_eq : betaSeq (colPart l n) m = betaSeq (colPart l n) i - r := by
          rw [hbm, hbi]; simp [m]; omega
        have him : i < m := by show i.val < i.val + r; omega
        by_cases hmj : m ≤ j
        · have := hrh.2.2.1 m him hmj; omega
        · have := hrh.2.2.2 m (not_le.mp hmj); omega
      · by_cases hi2 : i.val < n
        · simp only [hi2, ↓reduceIte] at hbi
          have hle : r ≤ l - i.val := by rw [← hbi]; exact hrh.2.1
          set m : Fin l := ⟨i.val + r - 1, by omega⟩
          have hbm := betaSeq_colPart (l := l) (n := n) m
          have hm_ge : ¬ m.val < n := by simp [m]; omega
          simp only [hm_ge, ↓reduceIte] at hbm
          have hm_eq : betaSeq (colPart l n) m = betaSeq (colPart l n) i - r := by
            rw [hbm, hbi]; simp [m]; omega
          have him : i < m := by show i.val < i.val + r - 1; omega
          by_cases hmj : m ≤ j
          · have := hrh.2.2.1 m him hmj; omega
          · have := hrh.2.2.2 m (not_le.mp hmj); omega
        · simp only [hi2, ↓reduceIte] at hbi
          have hle : r ≤ l - 1 - i.val := by rw [← hbi]; exact hrh.2.1
          set m : Fin l := ⟨i.val + r, by omega⟩
          have hbm := betaSeq_colPart (l := l) (n := n) m
          have hm_ge : ¬ m.val < n := by simp [m]; omega
          simp only [hm_ge, ↓reduceIte] at hbm
          have hm_eq : betaSeq (colPart l n) m = betaSeq (colPart l n) i - r := by
            rw [hbm, hbi]; simp [m]; omega
          have him : i < m := by show i.val < i.val + r; omega
          by_cases hmj : m ≤ j
          · have := hrh.2.2.1 m him hmj; omega
          · have := hrh.2.2.2 m (not_le.mp hmj); omega
    refine ⟨hi_eq, ?_⟩
    have hbi_val : betaSeq (colPart l n) i - r = l - n := by
      rw [betaSeq_colPart]
      have : i.val < n := by omega
      simp only [this, ↓reduceIte]
      omega
    by_contra hjne
    by_cases hjlt : j.val < n - 1
    · set m : Fin l := ⟨n - 1, by omega⟩
      have hjm : j < m := by show j.val < n - 1; exact hjlt
      have hlt := hrh.2.2.2 m hjm
      rw [hbi_val, betaSeq_colPart] at hlt
      have hm_lt : m.val < n := by simp [m]; omega
      simp only [hm_lt, ↓reduceIte, m] at hlt
      omega
    · have hjgt : n - 1 < j.val := by omega
      have hij : i < j := by show i.val < j.val; omega
      have hlt := hrh.2.2.1 j hij le_rfl
      rw [hbi_val, betaSeq_colPart] at hlt
      have hj_ge : ¬ j.val < n := by omega
      simp only [hj_ge, ↓reduceIte] at hlt
      omega
  · rintro ⟨hi_eq, hj_eq⟩
    have hbi_val : betaSeq (colPart l n) i = l - (n - r) := by
      rw [betaSeq_colPart]
      have hlt : i.val < n := by omega
      simp only [hlt, ↓reduceIte]
      rw [hi_eq]
    refine ⟨by show i.val ≤ j.val; omega, by rw [hbi_val]; omega, ?_, ?_⟩
    · intro k hik hkj
      rw [hbi_val, betaSeq_colPart]
      have hk_lt : k.val < n := by have : k.val ≤ j.val := hkj; omega
      simp only [hk_lt, ↓reduceIte]
      omega
    · intro k hjk
      rw [hbi_val, betaSeq_colPart]
      have hk_ge : ¬ k.val < n := by have : j.val < k.val := hjk; omega
      simp only [hk_ge, ↓reduceIte]
      omega

private theorem removeRimHook_colPart {l n r : Nat} (hnl : n ≤ l) (hr : 0 < r) (hrn : r ≤ n) :
    removeRimHook (colPart l n) r ⟨n - r, by omega⟩ ⟨n - 1, by omega⟩ = colPart l (n - r) := by
  funext k
  unfold removeRimHook
  by_cases hmid : (⟨n - r, by omega⟩ : Fin l) ≤ k ∧ k < ⟨n - 1, by omega⟩
  · simp only [hmid]
    unfold colPart
    have hk1 : k.val + 1 < n := by have : k.val < n - 1 := hmid.2; omega
    have hknr : ¬ k.val < n - r := by have : n - r ≤ k.val := hmid.1; omega
    simp [hk1, hknr]
  · by_cases hkj : k = ⟨n - 1, by omega⟩
    · subst hkj
      simp only [hmid, ↓reduceDIte, ↓reduceIte]
      rw [betaSeq_colPart]
      unfold colPart staircase
      have h1 : n - r < n := by omega
      have h2 : ¬ n - 1 < n - r := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
    · simp only [hmid, ↓reduceDIte, hkj, ↓reduceIte]
      unfold colPart
      have hiff : k.val < n ↔ k.val < n - r := by
        have h1 : ¬ (n - r ≤ k.val ∧ k.val < n - 1) := hmid
        have h2 : k.val ≠ n - 1 := fun hc => hkj (Fin.ext hc)
        omega
      by_cases hk : k.val < n
      · simp [hk, hiff.mp hk]
      · simp [hk, mt hiff.mpr hk]

theorem mnChar_colPart (l n : Nat) (mu : List Nat) (hnl : n ≤ l)
    (hpos : ∀ r ∈ mu, 0 < r) (hsum : mu.sum = n) :
    mnChar (colPart l n) mu = (mu.map (fun r => (-1 : Int) ^ (r - 1))).prod := by
  induction mu generalizing n with
  | nil =>
    simp only [List.sum_nil] at hsum
    subst hsum
    simp [mnChar, colPart]
  | cons r rs ih =>
    simp only [List.sum_cons] at hsum
    have hr : 0 < r := hpos r (List.mem_cons_self ..)
    have hrn : r ≤ n := by omega
    set i₀ : Fin l := ⟨n - r, by omega⟩
    set j₀ : Fin l := ⟨n - 1, by omega⟩
    simp only [mnChar, List.map_cons, List.prod_cons]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · have hrh := (isRimHook_colPart_iff hnl hr hrn i₀ j₀).mpr ⟨rfl, rfl⟩
        simp only [hrh, ↓reduceIte]
        have hdiff : j₀.val - i₀.val = r - 1 := by simp [i₀, j₀]; omega
        rw [hdiff, removeRimHook_colPart hnl hr hrn]
        rw [ih (n - r) (by omega) (fun s hs => hpos s (List.mem_cons_of_mem r hs)) (by omega)]
      · intro j _ hjj₀
        have hnot : ¬ isRimHook (colPart l n) r i₀ j := by
          rw [isRimHook_colPart_iff hnl hr hrn]
          rintro ⟨_, hj⟩
          exact hjj₀ (Fin.ext hj)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hii₀
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hnot : ¬ isRimHook (colPart l n) r i j := by
        rw [isRimHook_colPart_iff hnl hr hrn]
        rintro ⟨hi, _⟩
        exact hii₀ (Fin.ext hi)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h

end OMA.P_mo_365570

theorem OMA.solution : type_of% @OMA.S_mo_365570.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l alpha mu
    exact ⟨OMA.P_mo_365570.frobCoeff_perm alpha mu,
      OMA.P_mo_365570.frobCoeff_eq_zero_of_eq alpha mu⟩
  · intro l alpha mu₁ mu₂
    exact ⟨OMA.P_mo_365570.frobCoeff_perm_list alpha,
      OMA.P_mo_365570.frobCoeff_eq_zero_of_sum_ne alpha mu₁⟩
  · intro l lam mu hlam
    exact OMA.P_mo_365570.frobCoeff_betaSeq_eq_mnChar lam mu hlam
  · intro l n mu hl hpos hsum
    exact OMA.P_mo_365570.mnChar_rowPart l n mu hl hpos hsum
  · intro l n mu hnl hpos hsum
    exact OMA.P_mo_365570.mnChar_colPart l n mu hnl hpos hsum
