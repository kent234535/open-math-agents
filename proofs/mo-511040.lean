import OMAStatements.S_mo_511040

namespace OMA.P_mo_511040

open OMA.S_mo_511040

section BasicHelpers

private lemma int_mul_self_nonneg (a : ℤ) : 0 ≤ a * a := by
  rcases le_total a 0 with h | h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  · exact Int.mul_nonneg h h

private lemma int_mul_self_pos {a : ℤ} (ha : a ≠ 0) : 0 < a * a := by
  rcases lt_or_gt_of_ne ha with h | h
  · have hneg : 0 < -a := by omega
    have hmul : 0 < (-a) * (-a) := Int.mul_pos hneg hneg
    rwa [neg_mul_neg] at hmul
  · exact Int.mul_pos h h

private lemma int_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Int.add_nonneg (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma int_sum_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Int.add_le_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma int_single_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∑ i ∈ s, f i := by
  rw [← Finset.add_sum_erase s f ha]
  have hrest : 0 ≤ ∑ i ∈ s.erase a, f i :=
    int_sum_nonneg (s.erase a) f (fun i hi => hf i (Finset.mem_of_mem_erase hi))
  omega

private lemma int_sum_le_sum_of_subset {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) (f : ι → ℤ) (hf : ∀ i ∈ t, 0 ≤ f i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i := by
  rw [← Finset.sum_sdiff hst]
  have hdiff : 0 ≤ ∑ i ∈ t \ s, f i :=
    int_sum_nonneg (t \ s) f (fun i hi => hf i (Finset.mem_sdiff.mp hi).1)
  omega

end BasicHelpers

section Part1Evenness

private lemma quad_basis {d : ℕ} (B : Fin d → Fin d → ℤ) (i : Fin d) :
    quad B (fun k => if k = i then 1 else 0) = B i i := by
  unfold quad bilin
  simp

private lemma two_dvd_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, 2 ∣ f i) : 2 ∣ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dvd_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isEvenForm_iff {d : ℕ} (B : Fin d → Fin d → ℤ) (hB : IsSymmetric B) :
    IsEvenForm B ↔ ∀ i : Fin d, 2 ∣ B i i := by
  constructor
  · intro hev i
    have h := hev (fun k => if k = i then 1 else 0)
    rwa [quad_basis] at h
  · intro hdiag x
    have hsplit : quad B x =
        (∑ i : Fin d, x i * B i i * x i) +
        2 * (∑ i : Fin d, ∑ j : Fin d, if i < j then x i * B i j * x j else 0) := by
      have htri : ∀ i j : Fin d,
          x i * B i j * x j =
          (if i = j then x i * B i j * x j else 0) +
          (if i < j then x i * B i j * x j else 0) +
          (if j < i then x i * B i j * x j else 0) := by
        intro i j
        rcases lt_trichotomy i j with hlt | heq | hgt
        · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
        · subst heq
          simp
        · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
      have hq : quad B x =
          (∑ i : Fin d, ∑ j : Fin d, if i = j then x i * B i j * x j else 0) +
          (∑ i : Fin d, ∑ j : Fin d, if i < j then x i * B i j * x j else 0) +
          (∑ i : Fin d, ∑ j : Fin d, if j < i then x i * B i j * x j else 0) := by
        unfold quad bilin
        calc
          (∑ i : Fin d, ∑ j : Fin d, x i * B i j * x j)
              = ∑ i : Fin d, ∑ j : Fin d,
                  ((if i = j then x i * B i j * x j else 0) +
                   (if i < j then x i * B i j * x j else 0) +
                   (if j < i then x i * B i j * x j else 0)) :=
                Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => htri i j))
          _ = _ := by simp only [Finset.sum_add_distrib]
      have hdiag_sum :
          (∑ i : Fin d, ∑ j : Fin d, if i = j then x i * B i j * x j else 0) =
          ∑ i : Fin d, x i * B i i * x i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp
      have hgt_sum :
          (∑ i : Fin d, ∑ j : Fin d, if j < i then x i * B i j * x j else 0) =
          (∑ i : Fin d, ∑ j : Fin d, if i < j then x i * B i j * x j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        by_cases h : i < j
        · simp only [h, ↓reduceIte]
          rw [hB j i]
          ac_rfl
        · simp [h]
      rw [hq, hdiag_sum, hgt_sum, add_assoc, two_mul]
    rw [hsplit]
    refine dvd_add ?_ (dvd_mul_right 2 _)
    refine two_dvd_finset_sum Finset.univ _ (fun i _ => ?_)
    rcases hdiag i with ⟨k, hk⟩
    refine ⟨x i * k * x i, ?_⟩
    rw [hk]
    have h2 : x i * (2 * k) * x i = 2 * (x i * k * x i) := by ac_rfl
    exact h2

lemma oddZ1_props : IsSymmetric oddZ1 ∧ IsPosDef oddZ1 ∧ ¬ IsEvenForm oddZ1 := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro x hx
    have h0 : x 0 ≠ 0 := by
      intro h
      apply hx
      funext i
      have hi : i = 0 := Fin.eq_zero i
      rw [hi, h]
      rfl
    have hq : quad oddZ1 x = x 0 * x 0 := by
      unfold quad bilin oddZ1
      simp
    rw [hq]
    exact int_mul_self_pos h0
  · intro hev
    have h := hev (fun _ => 1)
    have hq : quad oddZ1 (fun _ => 1) = 1 := by
      unfold quad bilin oddZ1
      simp
    rw [hq] at h
    omega

end Part1Evenness

section Part2PosDefAndHyperbolic

private lemma cauchy_schwarz_int {d : ℕ} (f g : Fin d → ℤ) :
    (∑ i : Fin d, f i * g i) * (∑ i : Fin d, f i * g i) ≤
    (∑ i : Fin d, f i * f i) * (∑ i : Fin d, g i * g i) := by
  have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
      (f i * g j - f j * g i) * (f i * g j - f j * g i) :=
    int_sum_nonneg Finset.univ _ (fun i _ =>
      int_sum_nonneg Finset.univ _ (fun j _ => int_mul_self_nonneg _))
  have hexp : (∑ i : Fin d, ∑ j : Fin d,
      (f i * g j - f j * g i) * (f i * g j - f j * g i)) =
      2 * ((∑ i : Fin d, f i * f i) * (∑ i : Fin d, g i * g i) -
           (∑ i : Fin d, f i * g i) * (∑ i : Fin d, f i * g i)) := by
    have hterm : ∀ i j : Fin d,
        (f i * g j - f j * g i) * (f i * g j - f j * g i) =
        (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) -
        2 * ((f i * g i) * (f j * g j)) := by
      intro i j
      have h1 : (f i * g j - f j * g i) * (f i * g j - f j * g i) =
          (f i * g j) * (f i * g j) - (f i * g j) * (f j * g i) -
          (f j * g i) * (f i * g j) + (f j * g i) * (f j * g i) := by
        rw [sub_mul, mul_sub, mul_sub]
        omega
      have h2 : (f i * g j) * (f i * g j) = (f i * f i) * (g j * g j) := by ac_rfl
      have h3 : (f j * g i) * (f j * g i) = (f j * f j) * (g i * g i) := by ac_rfl
      have h4 : (f i * g j) * (f j * g i) = (f i * g i) * (f j * g j) := by ac_rfl
      have h5 : (f j * g i) * (f i * g j) = (f i * g i) * (f j * g j) := by ac_rfl
      rw [h1, h2, h3, h4, h5]
      omega
    have hsum1 : (∑ i : Fin d, ∑ j : Fin d, (f i * f i) * (g j * g j)) =
        (∑ i : Fin d, f i * f i) * (∑ j : Fin d, g j * g j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    have hsum2 : (∑ i : Fin d, ∑ j : Fin d, (f j * f j) * (g i * g i)) =
        (∑ i : Fin d, f i * f i) * (∑ j : Fin d, g j * g j) := by
      rw [Finset.sum_comm]
      exact hsum1
    have hsum3 : (∑ i : Fin d, ∑ j : Fin d, (f i * g i) * (f j * g j)) =
        (∑ i : Fin d, f i * g i) * (∑ j : Fin d, f j * g j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    calc
      (∑ i : Fin d, ∑ j : Fin d, (f i * g j - f j * g i) * (f i * g j - f j * g i))
          = ∑ i : Fin d, ∑ j : Fin d,
              ((f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) -
               2 * ((f i * g i) * (f j * g j))) :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm i j))
      _ = (∑ i : Fin d, ∑ j : Fin d, (f i * f i) * (g j * g j)) +
          (∑ i : Fin d, ∑ j : Fin d, (f j * f j) * (g i * g i)) -
          2 * (∑ i : Fin d, ∑ j : Fin d, (f i * g i) * (f j * g j)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * ((∑ i : Fin d, f i * f i) * (∑ j : Fin d, g j * g j) -
               (∑ i : Fin d, f i * g i) * (∑ j : Fin d, f j * g j)) := by
            rw [hsum1, hsum2, hsum3]
            omega
  omega

private lemma quad_nonneg {d : ℕ} {B : Fin d → Fin d → ℤ} (hpos : IsPosDef B)
    (x : Fin d → ℤ) : 0 ≤ quad B x := by
  by_cases hx : x = 0
  · subst hx
    unfold quad bilin
    simp
  · exact le_of_lt (hpos x hx)

private lemma quad_schur_identity {d : ℕ} (B : Fin (d + 1) → Fin (d + 1) → ℤ)
    (hB : IsSymmetric B) (x : Fin (d + 1) → ℤ) :
    B 0 0 * quad B x =
    (B 0 0 * x 0 + ∑ i : Fin d, B 0 i.succ * x i.succ) *
      (B 0 0 * x 0 + ∑ i : Fin d, B 0 i.succ * x i.succ) +
    quad (fun i j : Fin d => B 0 0 * B i.succ j.succ - B 0 i.succ * B 0 j.succ) (Fin.tail x) := by
  set a : ℤ := B 0 0
  set b : Fin d → ℤ := fun i => B 0 i.succ
  set y : Fin d → ℤ := Fin.tail x
  set s : ℤ := ∑ i : Fin d, b i * y i
  have hq : quad B x = a * x 0 * x 0 + 2 * x 0 * s +
      ∑ i : Fin d, ∑ j : Fin d, y i * B i.succ j.succ * y j := by
    unfold quad bilin
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ]
    have hrow : (∑ j : Fin d, x 0 * B 0 j.succ * x j.succ) = x 0 * s := by
      dsimp [s, b, y, Fin.tail]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ac_rfl)
    have hcol : (∑ i : Fin d, x i.succ * B i.succ 0 * x 0) = x 0 * s := by
      dsimp [s, b, y, Fin.tail]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hB i.succ 0]
      ac_rfl
    have htail : (∑ i : Fin d, (x i.succ * B i.succ 0 * x 0 +
        ∑ j : Fin d, x i.succ * B i.succ j.succ * x j.succ)) =
        x 0 * s + ∑ i : Fin d, ∑ j : Fin d, y i * B i.succ j.succ * y j := by
      rw [Finset.sum_add_distrib, hcol]
      rfl
    rw [hrow, htail]
    have h00 : x 0 * B 0 0 * x 0 = a * x 0 * x 0 := by dsimp [a]; ac_rfl
    have h2xs : 2 * x 0 * s = x 0 * s + x 0 * s := by
      rw [two_mul, add_mul]
    rw [h00, h2xs]
    omega
  have hss : s * s = ∑ i : Fin d, ∑ j : Fin d, y i * (b i * b j) * y j := by
    dsimp [s]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ac_rfl)
  have hschur : quad (fun i j : Fin d => a * B i.succ j.succ - b i * b j) y =
      a * (∑ i : Fin d, ∑ j : Fin d, y i * B i.succ j.succ * y j) - s * s := by
    unfold quad bilin
    rw [hss, Finset.mul_sum]
    have hstep : ∀ i : Fin d,
        (∑ j : Fin d, y i * (a * B i.succ j.succ - b i * b j) * y j) =
        a * (∑ j : Fin d, y i * B i.succ j.succ * y j) -
        ∑ j : Fin d, y i * (b i * b j) * y j := by
      intro i
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_sub, sub_mul]
      congr 1
      ac_rfl
    simp only [hstep, Finset.sum_sub_distrib]
  rw [hq, hschur]
  have hsq : (a * x 0 + s) * (a * x 0 + s) = a * (a * x 0 * x 0 + 2 * x 0 * s) + s * s := by
    rw [add_mul, mul_add, mul_add, mul_add]
    have h1 : a * x 0 * (a * x 0) = a * (a * x 0 * x 0) := by ac_rfl
    have h2 : s * (a * x 0) = a * x 0 * s := by ac_rfl
    have h3 : a * (2 * x 0 * s) = 2 * (a * x 0 * s) := by ac_rfl
    rw [h1, h2, h3]
    omega
  have hs_eq : (∑ i : Fin d, B 0 i.succ * x i.succ) = s := rfl
  rw [hs_eq, hsq, mul_add]
  omega

private lemma posdef_quadratic_bound : ∀ (d : ℕ) (B : Fin d → Fin d → ℤ),
    IsSymmetric B → IsPosDef B →
    ∃ C : ℕ, ∀ (x : Fin d → ℤ) (i : Fin d), (x i) ^ 2 ≤ (C : ℤ) * quad B x := by
  intro d
  induction d with
  | zero =>
    intro B _ _
    exact ⟨0, fun _ i => Fin.elim0 i⟩
  | succ d ih =>
    intro B hB hpos
    set a : ℤ := B 0 0
    have ha : 0 < a := by
      have he0 : (fun k : Fin (d + 1) => if k = 0 then (1 : ℤ) else 0) ≠ 0 := by
        intro h
        have h0 := congr_fun h 0
        simp at h0
      have hq0 := hpos _ he0
      rwa [quad_basis] at hq0
    set b : Fin d → ℤ := fun i => B 0 i.succ
    set B' : Fin d → Fin d → ℤ := fun i j => a * B i.succ j.succ - b i * b j
    have hB'symm : IsSymmetric B' := by
      intro i j
      dsimp [B']
      rw [hB i.succ j.succ, mul_comm (b i) (b j)]
    have hB'pos : IsPosDef B' := by
      intro y hy
      set s : ℤ := ∑ i : Fin d, b i * y i
      set x : Fin (d + 1) → ℤ := Fin.cons (-s) (fun i => a * y i)
      have hxne : x ≠ 0 := by
        intro hx0
        apply hy
        funext i
        have hi := congr_fun hx0 i.succ
        simp only [x, Fin.cons_succ, Pi.zero_apply] at hi
        rcases mul_eq_zero.mp hi with ha0 | hyi
        · omega
        · exact hyi
      have hqx : 0 < quad B x := hpos x hxne
      have hsch := quad_schur_identity B hB x
      have hlin : a * x 0 + ∑ i : Fin d, b i * x i.succ = 0 := by
        have hsum : (∑ i : Fin d, b i * x i.succ) = a * s := by
          dsimp [x, s]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by simp only [Fin.cons_succ]; ac_rfl)
        rw [hsum]
        simp only [x, Fin.cons_zero]
        have hneg : a * -s = -(a * s) := mul_neg a s
        rw [hneg]
        omega
      have hqB' : quad B' (Fin.tail x) = a * a * quad B' y := by
        unfold quad bilin
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [x, Fin.tail, Fin.cons_succ]
        ac_rfl
      have hpos_prod : 0 < a * quad B x := Int.mul_pos ha hqx
      rw [hsch, hlin, zero_mul, zero_add, hqB'] at hpos_prod
      have ha2 : 0 < a * a := Int.mul_pos ha ha
      by_contra hle
      have hnp : quad B' y ≤ 0 := by omega
      have hprod_np : a * a * quad B' y ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha2) hnp
      omega
    rcases ih B' hB'symm hB'pos with ⟨C', hC'⟩
    set K : ℤ := ∑ i : Fin d, b i * b i
    have hKnn : 0 ≤ K := int_sum_nonneg Finset.univ _ (fun i _ => int_mul_self_nonneg _)
    set aN : ℕ := a.toNat
    have haN : (aN : ℤ) = a := Int.toNat_of_nonneg (le_of_lt ha)
    set KN : ℕ := K.toNat
    have hKN : (KN : ℤ) = K := Int.toNat_of_nonneg hKnn
    set Ctail : ℕ := C' * aN
    set Chead : ℕ := 2 * aN + 2 * KN * d * Ctail
    set C : ℕ := max Ctail Chead
    refine ⟨C, fun x i => ?_⟩
    have hsch : a * quad B x = (a * x 0 + ∑ j : Fin d, b j * x j.succ) * (a * x 0 + ∑ j : Fin d, b j * x j.succ) + quad B' (Fin.tail x) := quad_schur_identity B hB x
    have hqB'nn : 0 ≤ quad B' (Fin.tail x) := quad_nonneg hB'pos (Fin.tail x)
    have hqBnn : 0 ≤ quad B x := quad_nonneg hpos x
    have hsq_nn : 0 ≤ (a * x 0 + ∑ j : Fin d, b j * x j.succ) *
        (a * x 0 + ∑ j : Fin d, b j * x j.succ) := int_mul_self_nonneg _
    have htail_le : ∀ j : Fin d, (x j.succ) ^ 2 ≤ (Ctail : ℤ) * quad B x := by
      intro j
      have hj := hC' (Fin.tail x) j
      have hle : quad B' (Fin.tail x) ≤ a * quad B x := by omega
      have hC'nn : (0 : ℤ) ≤ C' := Int.natCast_nonneg C'
      calc
        (x j.succ) ^ 2 ≤ (C' : ℤ) * quad B' (Fin.tail x) := hj
        _ ≤ (C' : ℤ) * (a * quad B x) := Int.mul_le_mul_of_nonneg_left hle hC'nn
        _ = (Ctail : ℤ) * quad B x := by
          dsimp [Ctail]
          rw [haN, mul_assoc]
    refine Fin.cases ?_ ?_ i
    · set s : ℤ := ∑ j : Fin d, b j * x j.succ
      have hlin_le : (a * x 0 + s) * (a * x 0 + s) ≤ a * quad B x := by omega
      have hsum_y : (∑ j : Fin d, x j.succ * x j.succ) ≤ (d : ℤ) * ((Ctail : ℤ) * quad B x) := by
        calc
          (∑ j : Fin d, x j.succ * x j.succ)
              ≤ ∑ _j : Fin d, (Ctail : ℤ) * quad B x := by
                refine int_sum_le_sum Finset.univ _ _ (fun j _ => ?_)
                have hj := htail_le j
                rwa [sq] at hj
          _ = (d : ℤ) * ((Ctail : ℤ) * quad B x) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                simp
      have hs_le : s * s ≤ K * ((d : ℤ) * ((Ctail : ℤ) * quad B x)) := by
        have hcs := cauchy_schwarz_int b (Fin.tail x)
        calc
          s * s ≤ K * (∑ j : Fin d, x j.succ * x j.succ) := hcs
          _ ≤ K * ((d : ℤ) * ((Ctail : ℤ) * quad B x)) :=
            Int.mul_le_mul_of_nonneg_left hsum_y hKnn
      have hax0_le : (a * x 0) * (a * x 0) ≤ 2 * ((a * x 0 + s) * (a * x 0 + s)) + 2 * (s * s) := by
        have h0 : 0 ≤ (a * x 0 + 2 * s) * (a * x 0 + 2 * s) := int_mul_self_nonneg _
        have hid : 2 * ((a * x 0 + s) * (a * x 0 + s)) + 2 * (s * s) - (a * x 0) * (a * x 0) =
            (a * x 0 + 2 * s) * (a * x 0 + 2 * s) := by
          have h1 : (a * x 0 + s) * (a * x 0 + s) =
              (a * x 0) * (a * x 0) + 2 * (a * x 0 * s) + s * s := by
            rw [add_mul, mul_add, mul_add]
            have hc : s * (a * x 0) = a * x 0 * s := mul_comm _ _
            rw [hc]
            omega
          have h2 : (a * x 0 + 2 * s) * (a * x 0 + 2 * s) =
              (a * x 0) * (a * x 0) + 4 * (a * x 0 * s) + 4 * (s * s) := by
            rw [add_mul, mul_add, mul_add]
            have hc1 : a * x 0 * (2 * s) = 2 * (a * x 0 * s) := by ac_rfl
            have hc2 : 2 * s * (a * x 0) = 2 * (a * x 0 * s) := by ac_rfl
            have hc3 : 2 * s * (2 * s) = 4 * (s * s) := by
              rw [mul_assoc, mul_left_comm s 2 s, ← mul_assoc]
              rfl
            rw [hc1, hc2, hc3]
            omega
          rw [h1, h2]
          omega
        omega
      have hx0_le_ax0 : (x 0) ^ 2 ≤ (a * x 0) * (a * x 0) := by
        have ha1 : 1 ≤ a * a := by
          have h1a : 1 ≤ a := by omega
          have := Int.mul_le_mul h1a h1a (by omega) (by omega)
          simpa using this
        have hsq0 : 0 ≤ x 0 * x 0 := int_mul_self_nonneg _
        have hmul := Int.mul_le_mul_of_nonneg_right ha1 hsq0
        have heq : (a * x 0) * (a * x 0) = (a * a) * (x 0 * x 0) := by ac_rfl
        rw [sq, heq]
        simpa using hmul
      have hhead : (x 0) ^ 2 ≤ (Chead : ℤ) * quad B x := by
        have hChead : (Chead : ℤ) * quad B x =
            2 * (a * quad B x) + 2 * (K * ((d : ℤ) * ((Ctail : ℤ) * quad B x))) := by
          dsimp [Chead]
          rw [haN, hKN, add_mul]
          congr 1
          · ac_rfl
          · ac_rfl
        rw [hChead]
        omega
      have hCge : (Chead : ℤ) ≤ C := Int.ofNat_le.mpr (le_max_right Ctail Chead)
      exact le_trans hhead (Int.mul_le_mul_of_nonneg_right hCge hqBnn)
    · intro j
      have hCge : (Ctail : ℤ) ≤ C := Int.ofNat_le.mpr (le_max_left Ctail Chead)
      exact le_trans (htail_le j) (Int.mul_le_mul_of_nonneg_right hCge hqBnn)

lemma posdef_bounds {d : ℕ} (B : Fin d → Fin d → ℤ) (hB : IsSymmetric B) (hpos : IsPosDef B) :
    (∃ C : ℕ, ∀ (x : Fin d → ℤ) (i : Fin d), (x i) ^ 2 ≤ (C : ℤ) * quad B x) ∧
    (∀ N : ℕ, ∃ M : ℕ, ∀ x : Fin d → ℤ, quad B x ≤ 2 * (N : ℤ) → ∀ i : Fin d, (x i).natAbs ≤ M) := by
  rcases posdef_quadratic_bound d B hB hpos with ⟨C, hC⟩
  refine ⟨⟨C, hC⟩, fun N => ⟨C * (2 * N), fun x hx i => ?_⟩⟩
  have h1 := hC x i
  have hCnn : (0 : ℤ) ≤ C := Int.natCast_nonneg C
  have h2 : (x i) ^ 2 ≤ (C : ℤ) * (2 * (N : ℤ)) :=
    le_trans h1 (Int.mul_le_mul_of_nonneg_left hx hCnn)
  have h3 : ((x i).natAbs : ℤ) * ((x i).natAbs : ℤ) = (x i) ^ 2 := by
    rw [sq, Int.natAbs_mul_self']
  have h4 : (x i).natAbs * (x i).natAbs ≤ C * (2 * N) := by
    have h2' : (((x i).natAbs * (x i).natAbs : ℕ) : ℤ) ≤ ((C * (2 * N) : ℕ) : ℤ) := by
      push_cast
      rw [h3]
      exact h2
    exact Int.ofNat_le.mp h2'
  have h5 : (x i).natAbs ≤ (x i).natAbs * (x i).natAbs := by
    cases h : (x i).natAbs with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_pos k
      simpa using Nat.mul_le_mul_left (k + 1) hk
  exact le_trans h5 h4

lemma hyperbolicII11_props :
    IsSymmetric hyperbolicII11 ∧ IsEvenForm hyperbolicII11 ∧
    ∀ n : ℤ, quad hyperbolicII11 (Fin.cons n (Fin.cons 0 Fin.elim0)) = 0 := by
  have hsym : IsSymmetric hyperbolicII11 := by
    intro i j
    unfold hyperbolicII11
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨hsym, ?_, ?_⟩
  · rw [isEvenForm_iff hyperbolicII11 hsym]
    intro i
    unfold hyperbolicII11
    simp
  · intro n
    unfold quad bilin hyperbolicII11
    simp [Fin.sum_univ_two]

end Part2PosDefAndHyperbolic

section Part3BorcherdsCocycle

private lemma neg_one_zpow_two_mul (k : ℤ) : (-1 : ℤˣ) ^ (2 * k) = 1 := by
  rw [zpow_mul]
  have h2 : (-1 : ℤˣ) ^ (2 : ℤ) = 1 := by decide
  rw [h2, one_zpow]

private def upperBilin {d : ℕ} (B : Fin d → Fin d → ℤ) (x y : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d,
    if i < j then x i * B i j * y j
    else if i = j then x i * (B i i / 2) * y i
    else 0

private lemma upperBilin_add_left {d : ℕ} (B : Fin d → Fin d → ℤ) (x₁ x₂ y : Fin d → ℤ) :
    upperBilin B (x₁ + x₂) y = upperBilin B x₁ y + upperBilin B x₂ y := by
  unfold upperBilin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hlt : i < j
  · simp [hlt, Pi.add_apply, add_mul]
  · by_cases heq : i = j
    · simp [heq, Pi.add_apply, add_mul]
    · simp [hlt, heq]

private lemma upperBilin_add_right {d : ℕ} (B : Fin d → Fin d → ℤ) (x y₁ y₂ : Fin d → ℤ) :
    upperBilin B x (y₁ + y₂) = upperBilin B x y₁ + upperBilin B x y₂ := by
  unfold upperBilin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hlt : i < j
  · simp [hlt, Pi.add_apply, mul_add]
  · by_cases heq : i = j
    · simp [heq, Pi.add_apply, mul_add]
    · simp [hlt, heq]

private lemma upperBilin_add_swap {d : ℕ} {B : Fin d → Fin d → ℤ}
    (hB : IsSymmetric B) (hdiag : ∀ i : Fin d, 2 ∣ B i i) (x y : Fin d → ℤ) :
    upperBilin B x y + upperBilin B y x = bilin B x y := by
  unfold upperBilin bilin
  have hswap :
      (∑ i : Fin d, ∑ j : Fin d,
        if i < j then y i * B i j * x j
        else if i = j then y i * (B i i / 2) * x i
        else 0) =
      ∑ i : Fin d, ∑ j : Fin d,
        if j < i then x i * B i j * y j
        else if i = j then x i * (B i i / 2) * y i
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases hlt : j < i
    · simp only [hlt, ↓reduceIte]
      rw [hB j i]
      ac_rfl
    · by_cases heq : j = i
      · subst heq
        simp only [lt_irrefl, ↓reduceIte]
        ac_rfl
      · simp [hlt, heq, Ne.symm heq]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases lt_trichotomy i j with hlt | heq | hgt
  · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
  · subst heq
    simp only [lt_irrefl, ↓reduceIte]
    rcases hdiag i with ⟨k, hk⟩
    have hdiv : B i i / 2 = k := by omega
    rw [hdiv, hk]
    have h1 : x i * k * y i + x i * k * y i = x i * (2 * k) * y i := by
      have : x i * (2 * k) * y i = 2 * (x i * k * y i) := by ac_rfl
      rw [this]
      omega
    exact h1
  · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]

private def buildCocycle {d : ℕ} {B : Fin d → Fin d → ℤ}
    (hB : IsSymmetric B) (hdiag : ∀ i : Fin d, 2 ∣ B i i) : CommutatorCocycle B where
  toFun x y := (-1 : ℤˣ) ^ (upperBilin B x y)
  cocycle x y z := by
    rw [← zpow_add, ← zpow_add, upperBilin_add_left, upperBilin_add_right]
    congr 1
    omega
  comm x y := by
    rw [← zpow_neg, ← zpow_add]
    have hdiff : upperBilin B x y + -upperBilin B y x =
        bilin B x y + 2 * (-upperBilin B y x) := by
      have h := upperBilin_add_swap hB hdiag x y
      omega
    rw [hdiff, zpow_add, neg_one_zpow_two_mul, mul_one]

private def posRec1d (δ : ℤ → ℤ → ℤˣ) : ℕ → ℤˣ
  | 0 => δ 0 0
  | n + 1 => posRec1d δ n * (δ (n : ℤ) 1)⁻¹

private def negRec1d (δ : ℤ → ℤ → ℤˣ) : ℕ → ℤˣ
  | 0 => δ 0 0
  | n + 1 => negRec1d δ n * δ (-(n + 1 : ℤ)) 1

private lemma symm_cocycle_1d (δ : ℤ → ℤ → ℤˣ)
    (hcoc : ∀ a b c, δ a b * δ (a + b) c = δ a (b + c) * δ b c)
    (hsym : ∀ a b, δ a b = δ b a) :
    ∃ η : ℤ → ℤˣ, ∀ a b, δ a b = η a * η b * (η (a + b))⁻¹ := by
  have h0r : ∀ a, δ a 0 = δ 0 0 := by
    intro a
    have h := hcoc a 0 0
    simp only [add_zero] at h
    exact mul_left_cancel h
  let η : ℤ → ℤˣ := fun
    | Int.ofNat n => posRec1d δ n
    | Int.negSucc n => negRec1d δ (n + 1)
  have hη0 : η 0 = δ 0 0 := rfl
  have hstep1 : ∀ a : ℤ, η (a + 1) = η a * (δ a 1)⁻¹ := by
    intro a
    cases a with
    | ofNat n => rfl
    | negSucc n =>
      cases n with
      | zero =>
        change δ 0 0 = (δ 0 0 * δ (-1) 1) * (δ (-1) 1)⁻¹
        rw [mul_inv_cancel_right]
      | succ m =>
        have heq : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
        rw [heq]
        change negRec1d δ (m + 1) =
          (negRec1d δ (m + 1) * δ (-(m + 2 : ℤ)) 1) * (δ (Int.negSucc (m + 1)) 1)⁻¹
        have hcast : (Int.negSucc (m + 1) : ℤ) = -(m + 2 : ℤ) := by omega
        rw [hcast, mul_inv_cancel_right]
  have hstepNeg1 : ∀ a : ℤ, η (a - 1) = η a * η (-1) * (δ a (-1))⁻¹ := by
    intro a
    have h1 := hstep1 (a - 1)
    rw [sub_add_cancel] at h1
    have h2 : η (a - 1) = η a * δ (a - 1) 1 := by
      rw [h1, inv_mul_cancel_right]
    have hηneg1 : η (-1) = δ 0 0 * δ (-1) 1 := rfl
    have hc := hcoc (a - 1) 1 (-1)
    rw [sub_add_cancel, add_neg_cancel, h0r (a - 1), hsym 1 (-1)] at hc
    rw [h2, hηneg1]
    have hc' : δ (a - 1) 1 = δ 0 0 * δ (-1) 1 * (δ a (-1))⁻¹ := by
      rw [← hc, mul_inv_cancel_right]
    rw [hc']; ac_rfl
  have hmain : ∀ a b : ℤ, η (a + b) = η a * η b * (δ a b)⁻¹ := by
    intro a b
    induction b using Int.induction_on with
    | zero =>
      rw [add_zero, hη0, h0r a, mul_inv_cancel_right]
    | succ n ih =>
      have hsum : a + ((n : ℤ) + 1) = (a + (n : ℤ)) + 1 := by omega
      rw [hsum, hstep1 (a + n), ih, hstep1 n]
      have hc := hcoc a (n : ℤ) 1
      have hinv : (δ a (n : ℤ))⁻¹ * (δ (a + (n : ℤ)) 1)⁻¹ =
          (δ (n : ℤ) 1)⁻¹ * (δ a ((n : ℤ) + 1))⁻¹ := by
        rw [← mul_inv_rev, ← mul_inv_rev, mul_comm (δ (a + (n : ℤ)) 1), hc,
          mul_comm (δ a ((n : ℤ) + 1))]
      rw [mul_assoc, mul_assoc, hinv]
      ac_rfl
    | pred n ih =>
      have hsum : a + (-(n : ℤ) - 1) = (a + -(n : ℤ)) - 1 := by omega
      rw [hsum, hstepNeg1 (a + -(n : ℤ)), ih, hstepNeg1 (-(n : ℤ))]
      have hc := hcoc a (-(n : ℤ)) (-1)
      have hsub1 : -(n : ℤ) + -1 = -(n : ℤ) - 1 := by omega
      rw [hsub1] at hc
      have hinv : (δ a (-(n : ℤ)))⁻¹ * (δ (a + -(n : ℤ)) (-1))⁻¹ =
          (δ (-(n : ℤ)) (-1))⁻¹ * (δ a (-(n : ℤ) - 1))⁻¹ := by
        rw [← mul_inv_rev, ← mul_inv_rev, mul_comm (δ (a + -(n : ℤ)) (-1)), hc,
          mul_comm (δ a (-(n : ℤ) - 1))]
      have rearrange :
          η a * η (-(n : ℤ)) * (δ a (-(n : ℤ)))⁻¹ * η (-1) * (δ (a + -(n : ℤ)) (-1))⁻¹ =
          η a * (η (-(n : ℤ)) * η (-1)) * ((δ a (-(n : ℤ)))⁻¹ * (δ (a + -(n : ℤ)) (-1))⁻¹) := by
        ac_rfl
      rw [rearrange, hinv]
      ac_rfl
  refine ⟨η, fun a b => ?_⟩
  have h := hmain a b
  rw [h, mul_inv_rev, inv_inv]
  have hcan : η a * η b * (δ a b * (η a * η b)⁻¹) = δ a b := by
    rw [mul_comm (δ a b), ← mul_assoc, mul_inv_cancel, one_mul]
  exact hcan.symm

private lemma symm_cocycle_coboundary : ∀ (d : ℕ) (δ : (Fin d → ℤ) → (Fin d → ℤ) → ℤˣ),
    (∀ x y z, δ x y * δ (x + y) z = δ x (y + z) * δ y z) →
    (∀ x y, δ x y = δ y x) →
    ∃ η : (Fin d → ℤ) → ℤˣ, ∀ x y, δ x y = η x * η y * (η (x + y))⁻¹ := by
  intro d
  induction d with
  | zero =>
    intro δ _ _
    refine ⟨fun _ => δ 0 0, fun x y => ?_⟩
    have hx : x = 0 := funext (fun i => Fin.elim0 i)
    have hy : y = 0 := funext (fun i => Fin.elim0 i)
    subst hx; subst hy
    rw [mul_inv_cancel_right]
  | succ d ih =>
    intro δ hcoc hsym
    let ι₀ : ℤ → (Fin (d + 1) → ℤ) := fun a => Fin.cons a 0
    let ι' : (Fin d → ℤ) → (Fin (d + 1) → ℤ) := fun v => Fin.cons 0 v
    have hι₀_add : ∀ a b, ι₀ (a + b) = ι₀ a + ι₀ b := by
      intro a b; funext i; refine Fin.cases (by simp [ι₀]) (fun j => by simp [ι₀]) i
    have hι'_add : ∀ u v, ι' (u + v) = ι' u + ι' v := by
      intro u v; funext i; refine Fin.cases (by simp [ι']) (fun j => by simp [ι']) i
    have hdecomp : ∀ x : Fin (d + 1) → ℤ, ι₀ (x 0) + ι' (Fin.tail x) = x := by
      intro x; funext i; refine Fin.cases (by simp [ι₀, ι']) (fun j => by simp [ι₀, ι', Fin.tail]) i
    rcases symm_cocycle_1d (fun a b => δ (ι₀ a) (ι₀ b))
        (fun a b c => by rw [hι₀_add, hι₀_add]; exact hcoc _ _ _)
        (fun a b => hsym _ _) with ⟨η₀, hη₀⟩
    rcases ih (fun u v => δ (ι' u) (ι' v))
        (fun u v w => by rw [hι'_add, hι'_add]; exact hcoc _ _ _)
        (fun u v => hsym _ _) with ⟨η', hη'⟩
    let η : (Fin (d + 1) → ℤ) → ℤˣ :=
      fun x => η₀ (x 0) * η' (Fin.tail x) * (δ (ι₀ (x 0)) (ι' (Fin.tail x)))⁻¹
    refine ⟨η, fun x y => ?_⟩
    set a := ι₀ (x 0)
    set b := ι' (Fin.tail x)
    set c := ι₀ (y 0)
    set e := ι' (Fin.tail y)
    have hx : x = a + b := (hdecomp x).symm
    have hy : y = c + e := (hdecomp y).symm
    have hxy0 : ι₀ ((x + y) 0) = a + c := hι₀_add (x 0) (y 0)
    have hxy' : ι' (Fin.tail (x + y)) = b + e := by
      have : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
      rw [this, hι'_add]
    have h1 : δ a c = η₀ (x 0) * η₀ (y 0) * (η₀ ((x + y) 0))⁻¹ := hη₀ (x 0) (y 0)
    have h2 : δ b e = η' (Fin.tail x) * η' (Fin.tail y) * (η' (Fin.tail (x + y)))⁻¹ :=
      hη' (Fin.tail x) (Fin.tail y)
    have hmid : δ a c * δ b e * δ (a + c) (b + e) = δ a b * δ c e * δ (a + b) (c + e) := by
      have c1 : δ a c * δ (a + c) (b + e) = δ a (c + (b + e)) * δ c (b + e) := hcoc a c (b + e)
      have c2 : δ b e * δ c (b + e) = δ b (c + e) * δ c e := by
        have hcb := hcoc c b e
        rw [mul_comm (δ b e), ← hcb, hsym c b, add_comm c b]
        exact hcoc b c e
      have c3 : δ a (b + (c + e)) * δ b (c + e) = δ a b * δ (a + b) (c + e) :=
        (hcoc a b (c + e)).symm
      have hadd : c + (b + e) = b + (c + e) := add_left_comm c b e
      calc
        δ a c * δ b e * δ (a + c) (b + e)
            = (δ a c * δ (a + c) (b + e)) * δ b e := by ac_rfl
        _ = δ a (c + (b + e)) * (δ b e * δ c (b + e)) := by rw [c1]; ac_rfl
        _ = δ a (b + (c + e)) * (δ b (c + e) * δ c e) := by rw [hadd, c2]
        _ = (δ a (b + (c + e)) * δ b (c + e)) * δ c e := by ac_rfl
        _ = δ a b * δ c e * δ (a + b) (c + e) := by rw [c3]; ac_rfl
    have hη_exp : η x * η y * (η (x + y))⁻¹ =
        δ a c * δ b e * δ (a + c) (b + e) * (δ a b)⁻¹ * (δ c e)⁻¹ := by
      dsimp only [η]
      rw [hxy0, hxy', h1, h2]
      simp only [mul_inv_rev, inv_inv]
      ac_rfl
    rw [hη_exp, hmid, hx, hy]
    have hcancel : δ a b * δ c e * δ (a + b) (c + e) * (δ a b)⁻¹ * (δ c e)⁻¹ =
        δ (a + b) (c + e) := by
      calc
        δ a b * δ c e * δ (a + b) (c + e) * (δ a b)⁻¹ * (δ c e)⁻¹
            = (δ a b * (δ a b)⁻¹) * (δ c e * (δ c e)⁻¹) * δ (a + b) (c + e) := by ac_rfl
        _ = δ (a + b) (c + e) := by rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
    exact hcancel.symm

lemma cocycle_exists_and_unique {d : ℕ} (B : Fin d → Fin d → ℤ)
    (hB : IsSymmetric B) (hev : IsEvenForm B) :
    Nonempty (CommutatorCocycle B) ∧ ∀ ε₁ ε₂ : CommutatorCocycle B, AreCohomologous ε₁ ε₂ := by
  have hdiag := (isEvenForm_iff B hB).mp hev
  refine ⟨⟨buildCocycle hB hdiag⟩, fun ε₁ ε₂ => ?_⟩
  let δ : (Fin d → ℤ) → (Fin d → ℤ) → ℤˣ := fun x y => ε₂.toFun x y * (ε₁.toFun x y)⁻¹
  have hcoc : ∀ x y z, δ x y * δ (x + y) z = δ x (y + z) * δ y z := by
    intro x y z
    dsimp [δ]
    have h1 := ε₁.cocycle x y z
    have h2 := ε₂.cocycle x y z
    have hL : ε₂.toFun x y * (ε₁.toFun x y)⁻¹ * (ε₂.toFun (x + y) z * (ε₁.toFun (x + y) z)⁻¹) =
        (ε₂.toFun x y * ε₂.toFun (x + y) z) * (ε₁.toFun x y * ε₁.toFun (x + y) z)⁻¹ := by
      rw [mul_inv_rev]; ac_rfl
    have hR : ε₂.toFun x (y + z) * (ε₁.toFun x (y + z))⁻¹ * (ε₂.toFun y z * (ε₁.toFun y z)⁻¹) =
        (ε₂.toFun x (y + z) * ε₂.toFun y z) * (ε₁.toFun x (y + z) * ε₁.toFun y z)⁻¹ := by
      rw [mul_inv_rev]; ac_rfl
    rw [hL, hR, h1, h2]
  have hsym : ∀ x y, δ x y = δ y x := by
    intro x y
    dsimp [δ]
    have hcomm : ε₂.toFun x y * (ε₂.toFun y x)⁻¹ = ε₁.toFun x y * (ε₁.toFun y x)⁻¹ :=
      (ε₂.comm x y).trans (ε₁.comm x y).symm
    calc
      ε₂.toFun x y * (ε₁.toFun x y)⁻¹
          = (ε₂.toFun x y * (ε₂.toFun y x)⁻¹) * ε₂.toFun y x * (ε₁.toFun x y)⁻¹ := by
            rw [inv_mul_cancel_right]
      _ = (ε₁.toFun x y * (ε₁.toFun y x)⁻¹) * ε₂.toFun y x * (ε₁.toFun x y)⁻¹ := by
            rw [hcomm]
      _ = (ε₁.toFun x y * (ε₁.toFun x y)⁻¹) * (ε₂.toFun y x * (ε₁.toFun y x)⁻¹) := by ac_rfl
      _ = ε₂.toFun y x * (ε₁.toFun y x)⁻¹ := by rw [mul_inv_cancel, one_mul]
  rcases symm_cocycle_coboundary d δ hcoc hsym with ⟨η, hη⟩
  refine ⟨η, fun x y => ?_⟩
  have h := hη x y
  dsimp [δ] at h
  rw [← h, inv_mul_cancel_right]

end Part3BorcherdsCocycle

section Part4Rank16

private lemma even_unim_div {n : ℕ} [NeZero n] (hn : 8 ∣ n) :
    (∀ u v : Fin n → ℤ,
      (∀ i, u i % 2 = u 0 % 2) → (∑ i, u i) % 4 = 0 →
      (∀ i, v i % 2 = v 0 % 2) → (∑ i, v i) % 4 = 0 →
      4 ∣ dotZ u v) ∧
    (∀ v : Fin n → ℤ,
      (∀ i, v i % 2 = v 0 % 2) → (∑ i, v i) % 4 = 0 →
      8 ∣ dotZ v v) := by
  have hhalf_even : ∀ v : Fin n → ℤ,
      (∀ i, v i % 2 = v 0 % 2) → (∑ i, v i) % 4 = 0 →
      2 ∣ ∑ i : Fin n, v i / 2 := by
    intro v hpar hsum4
    set r : ℤ := v 0 % 2
    have hv : ∀ i : Fin n, v i = 2 * (v i / 2) + r := fun i => by
      have hp := hpar i
      omega
    have hsum : (∑ i : Fin n, v i) = 2 * (∑ i : Fin n, v i / 2) + (n : ℤ) * r := by
      calc
        (∑ i : Fin n, v i) = ∑ i : Fin n, (2 * (v i / 2) + r) :=
          Finset.sum_congr rfl (fun i _ => hv i)
        _ = (∑ i : Fin n, 2 * (v i / 2)) + ∑ _i : Fin n, r := Finset.sum_add_distrib
        _ = 2 * (∑ i : Fin n, v i / 2) + (n : ℤ) * r := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp
    rcases hn with ⟨m, rfl⟩
    rcases Int.dvd_of_emod_eq_zero hsum4 with ⟨t, ht⟩
    refine ⟨t - 2 * ((m : ℤ) * r), ?_⟩
    push_cast at hsum
    have h8mr : (8 : ℤ) * (m : ℤ) * r = 8 * ((m : ℤ) * r) := mul_assoc 8 (m : ℤ) r
    rw [h8mr, ht] at hsum
    have hmul : 2 * (t - 2 * ((m : ℤ) * r)) = 2 * t - 4 * ((m : ℤ) * r) := by
      rw [mul_sub, ← mul_assoc]
      rfl
    rw [hmul]
    omega
  constructor
  · intro u v hu_par hu_sum hv_par hv_sum
    set r : ℤ := u 0 % 2
    set s : ℤ := v 0 % 2
    have hu : ∀ i, u i = 2 * (u i / 2) + r := fun i => by
      have := hu_par i; omega
    have hv : ∀ i, v i = 2 * (v i / 2) + s := fun i => by
      have := hv_par i; omega
    have hdot : dotZ u v =
        4 * (∑ i : Fin n, (u i / 2) * (v i / 2)) +
        2 * s * (∑ i : Fin n, u i / 2) +
        2 * r * (∑ i : Fin n, v i / 2) +
        (n : ℤ) * (r * s) := by
      unfold dotZ
      have hterm : ∀ i : Fin n,
          u i * v i = 4 * ((u i / 2) * (v i / 2)) + 2 * s * (u i / 2) +
            2 * r * (v i / 2) + r * s := by
        intro i
        conv_lhs => rw [hu i, hv i]
        have h1 : (2 * (u i / 2) + r) * (2 * (v i / 2) + s) =
            2 * (u i / 2) * (2 * (v i / 2)) + 2 * (u i / 2) * s + r * (2 * (v i / 2)) + r * s := by
          rw [add_mul, mul_add, mul_add]; omega
        have h2 : 2 * (u i / 2) * (2 * (v i / 2)) = 4 * ((u i / 2) * (v i / 2)) := by
          rw [mul_assoc, mul_left_comm (u i / 2) 2 (v i / 2), ← mul_assoc]; rfl
        have h3 : 2 * (u i / 2) * s = 2 * s * (u i / 2) := by ac_rfl
        have h4 : r * (2 * (v i / 2)) = 2 * r * (v i / 2) := by ac_rfl
        rw [h1, h2, h3, h4]
      calc
        (∑ i : Fin n, u i * v i)
            = ∑ i : Fin n, (4 * ((u i / 2) * (v i / 2)) + 2 * s * (u i / 2) +
                2 * r * (v i / 2) + r * s) := Finset.sum_congr rfl (fun i _ => hterm i)
        _ = (∑ i : Fin n, 4 * ((u i / 2) * (v i / 2))) +
            (∑ i : Fin n, 2 * s * (u i / 2)) +
            (∑ i : Fin n, 2 * r * (v i / 2)) +
            (∑ _i : Fin n, r * s) := by simp only [Finset.sum_add_distrib]
        _ = 4 * (∑ i : Fin n, (u i / 2) * (v i / 2)) +
            2 * s * (∑ i : Fin n, u i / 2) +
            2 * r * (∑ i : Fin n, v i / 2) +
            (n : ℤ) * (r * s) := by
              simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              congr 1; ac_rfl
    rw [hdot]
    rcases hhalf_even u hu_par hu_sum with ⟨ku, hku⟩
    rcases hhalf_even v hv_par hv_sum with ⟨kv, hkv⟩
    rcases hn with ⟨m, rfl⟩
    refine ⟨(∑ i : Fin (8 * m), (u i / 2) * (v i / 2)) + s * ku + r * kv + 2 * (m : ℤ) * (r * s), ?_⟩
    rw [hku, hkv]
    have h2s : 2 * s * (2 * ku) = 4 * (s * ku) := by
      rw [mul_assoc, mul_left_comm s 2 ku, ← mul_assoc]; rfl
    have h2r : 2 * r * (2 * kv) = 4 * (r * kv) := by
      rw [mul_assoc, mul_left_comm r 2 kv, ← mul_assoc]; rfl
    have h8m : ((8 * m : ℕ) : ℤ) * (r * s) = 4 * (2 * (m : ℤ) * (r * s)) := by
      push_cast; rw [mul_assoc, mul_assoc]; omega
    rw [h2s, h2r, h8m]
    omega
  · intro v hv_par hv_sum
    set r : ℤ := v 0 % 2
    have hv : ∀ i, v i = 2 * (v i / 2) + r := fun i => by
      have := hv_par i; omega
    have hdot : dotZ v v =
        4 * (∑ i : Fin n, (v i / 2) * (v i / 2)) +
        4 * r * (∑ i : Fin n, v i / 2) +
        (n : ℤ) * (r * r) := by
      unfold dotZ
      have hterm : ∀ i : Fin n,
          v i * v i = 4 * ((v i / 2) * (v i / 2)) + 4 * r * (v i / 2) + r * r := by
        intro i
        conv_lhs => rw [hv i]
        have h1 : (2 * (v i / 2) + r) * (2 * (v i / 2) + r) =
            2 * (v i / 2) * (2 * (v i / 2)) + 2 * (v i / 2) * r + r * (2 * (v i / 2)) + r * r := by
          rw [add_mul, mul_add, mul_add]; omega
        have h2 : 2 * (v i / 2) * (2 * (v i / 2)) = 4 * ((v i / 2) * (v i / 2)) := by
          rw [mul_assoc, mul_left_comm (v i / 2) 2 (v i / 2), ← mul_assoc]; rfl
        have h3 : 2 * (v i / 2) * r + r * (2 * (v i / 2)) = 4 * r * (v i / 2) := by
          have ha : 2 * (v i / 2) * r = 2 * (r * (v i / 2)) := by ac_rfl
          have hb : r * (2 * (v i / 2)) = 2 * (r * (v i / 2)) := by ac_rfl
          have hc : 4 * r * (v i / 2) = 4 * (r * (v i / 2)) := by ac_rfl
          rw [ha, hb, hc]; omega
        rw [h1, h2, ← h3]; omega
      calc
        (∑ i : Fin n, v i * v i)
            = ∑ i : Fin n, (4 * ((v i / 2) * (v i / 2)) + 4 * r * (v i / 2) + r * r) :=
              Finset.sum_congr rfl (fun i _ => hterm i)
        _ = (∑ i : Fin n, 4 * ((v i / 2) * (v i / 2))) +
            (∑ i : Fin n, 4 * r * (v i / 2)) +
            (∑ _i : Fin n, r * r) := by simp only [Finset.sum_add_distrib]
        _ = 4 * (∑ i : Fin n, (v i / 2) * (v i / 2)) +
            4 * r * (∑ i : Fin n, v i / 2) +
            (n : ℤ) * (r * r) := by
              simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              congr 1; ac_rfl
    rw [hdot]
    have hsq_mod : 2 ∣ ∑ i : Fin n, ((v i / 2) * (v i / 2) - v i / 2) := by
      refine two_dvd_finset_sum Finset.univ _ (fun i _ => ?_)
      have hmod : ((v i / 2) * (v i / 2) - v i / 2) % 2 = 0 := by
        set q := (v i / 2) / 2
        set rem := (v i / 2) % 2
        have hrem : rem = 0 ∨ rem = 1 := by omega
        rcases hrem with h0 | h1
        · have hv2 : v i / 2 = 2 * q := by omega
          rw [hv2]
          have h4 : 2 * q * (2 * q) = 4 * (q * q) := by
            rw [mul_assoc, mul_left_comm q 2 q, ← mul_assoc]; rfl
          rw [h4]; omega
        · have hv2 : v i / 2 = 2 * q + 1 := by omega
          rw [hv2]
          have hex : (2 * q + 1) * (2 * q + 1) - (2 * q + 1) = 4 * (q * q) + 2 * q := by
            rw [add_mul, mul_add, mul_add]
            have h4 : 2 * q * (2 * q) = 4 * (q * q) := by
              rw [mul_assoc, mul_left_comm q 2 q, ← mul_assoc]; rfl
            rw [h4]; omega
          rw [hex]; omega
      exact Int.dvd_of_emod_eq_zero hmod
    rw [Finset.sum_sub_distrib] at hsq_mod
    rcases hhalf_even v hv_par hv_sum with ⟨kv, hkv⟩
    have hsq_even : 2 ∣ ∑ i : Fin n, (v i / 2) * (v i / 2) := by
      rcases hsq_mod with ⟨k1, hk1⟩
      refine ⟨k1 + kv, ?_⟩
      omega
    rcases hsq_even with ⟨ks, hks⟩
    rcases hn with ⟨m, rfl⟩
    refine ⟨ks + r * kv + (m : ℤ) * (r * r), ?_⟩
    rw [hks, hkv]
    have h4r : 4 * r * (2 * kv) = 8 * (r * kv) := by
      rw [mul_assoc, mul_left_comm r 2 kv, ← mul_assoc]; rfl
    have h8m : ((8 * m : ℕ) : ℤ) * (r * r) = 8 * ((m : ℤ) * (r * r)) := by
      push_cast; rw [mul_assoc]
    rw [h4r, h8m]
    omega

private lemma rootPath_trans {α : Type*} {R : α → Prop} {ip : α → α → ℤ}
    {x y z : α} (hxy : RootPath R ip x y) (hyz : RootPath R ip y z) :
    RootPath R ip x z := by
  induction hyz with
  | refl _ => exact hxy
  | step _ hcz hne ih => exact RootPath.step ih hcz hne

private lemma rootPath_symm {α : Type*} {R : α → Prop} {ip : α → α → ℤ}
    (hip : ∀ x y, ip x y = ip y x) {x y : α} (h : RootPath R ip x y) :
    RootPath R ip y x := by
  induction h with
  | refl hx => exact RootPath.refl hx
  | @step y _ hxy hz hne ih =>
    have hy : R y := by
      cases hxy with
      | refl hy' => exact hy'
      | step _ hy' _ => exact hy'
    exact rootPath_trans (RootPath.step (RootPath.refl hz) hy (by rwa [hip])) ih

private def stdRoot16 (i j : Fin 16) : Fin 16 → ℤ :=
  fun k => if k = i ∨ k = j then 2 else 0

private lemma stdRoot16_isRoot {i j : Fin 16} (hij : i ≠ j) : IsRootD16Plus (stdRoot16 i j) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k
    unfold stdRoot16
    by_cases hk : k = i ∨ k = j <;> by_cases h0 : (0 : Fin 16) = i ∨ (0 : Fin 16) = j <;>
      simp [hk, h0]
  · have hsum : (∑ k : Fin 16, stdRoot16 i j k) = 4 := by
      have hsplit : ∀ k : Fin 16, stdRoot16 i j k =
          (if k = i then (2 : ℤ) else 0) + (if k = j then 2 else 0) := by
        intro k
        unfold stdRoot16
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      simp [hsplit, Finset.sum_add_distrib]
    rw [hsum]
    decide
  · unfold dotZ
    have hsplit : ∀ k : Fin 16, stdRoot16 i j k * stdRoot16 i j k =
        (if k = i then (4 : ℤ) else 0) + (if k = j then 4 else 0) := by
      intro k
      unfold stdRoot16
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
    simp [hsplit, Finset.sum_add_distrib]

private lemma dotZ_stdRoot16 {i j : Fin 16} (hij : i ≠ j) (r : Fin 16 → ℤ) :
    dotZ (stdRoot16 i j) r = 2 * (r i + r j) := by
  unfold dotZ
  have hsplit : ∀ k : Fin 16, stdRoot16 i j k * r k =
      (if k = i then 2 * r i else 0) + (if k = j then 2 * r j else 0) := by
    intro k
    unfold stdRoot16
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_add]

private lemma rootD16Plus_even_coords {r : Fin 16 → ℤ} (hr : IsRootD16Plus r) :
    ∀ k : Fin 16, r k % 2 = 0 := by
  have h0 : r 0 % 2 = 0 := by
    by_contra hne
    have hodd : ∀ k : Fin 16, r k % 2 = 1 := fun k => by
      have hp := hr.1.1 k
      omega
    have hge1 : ∀ k : Fin 16, 1 ≤ r k * r k := fun k => by
      have hk := hodd k
      have hne0 : r k ≠ 0 := by omega
      have hpos : 0 < r k * r k := int_mul_self_pos hne0
      omega
    have hge16 : 16 ≤ dotZ r r := by
      unfold dotZ
      calc
        (16 : ℤ) = ∑ _k : Fin 16, (1 : ℤ) := by simp
        _ ≤ ∑ k : Fin 16, r k * r k := int_sum_le_sum Finset.univ _ _ (fun k _ => hge1 k)
    have h8 := hr.2
    omega
  intro k
  rw [hr.1.1 k, h0]

private lemma rootD16Plus_two_support {r : Fin 16 → ℤ} (hr : IsRootD16Plus r) :
    ∃ i j : Fin 16, i ≠ j ∧ (r i = 2 ∨ r i = -2) ∧ (r j = 2 ∨ r j = -2) ∧
      ∀ k : Fin 16, k ≠ i → k ≠ j → r k = 0 := by
  have hev := rootD16Plus_even_coords hr
  have h8 : dotZ r r = 8 := hr.2
  have hsq : ∀ k : Fin 16, r k = 0 ∨ r k = 2 ∨ r k = -2 := by
    intro k
    have hle : r k * r k ≤ 8 := by
      have h1 : r k * r k ≤ dotZ r r :=
        int_single_le_sum Finset.univ (fun m => r m * r m) (fun m _ => int_mul_self_nonneg _)
          (Finset.mem_univ k)
      omega
    have hk := hev k
    have hq : r k = 2 * (r k / 2) := by omega
    have hq2 : 4 * ((r k / 2) * (r k / 2)) ≤ 8 := by
      have : r k * r k = 4 * ((r k / 2) * (r k / 2)) := by
        conv_lhs => rw [hq]
        rw [mul_assoc, mul_left_comm (r k / 2) 2 (r k / 2), ← mul_assoc]; rfl
      omega
    have habs : (r k / 2) * (r k / 2) ≤ 2 := by omega
    have hcases : r k / 2 = -1 ∨ r k / 2 = 0 ∨ r k / 2 = 1 := by
      by_contra hc
      have hge2 : 2 ≤ (r k / 2).natAbs := by omega
      have hge4 : 4 ≤ (r k / 2) * (r k / 2) := by
        have hnat : 4 ≤ (r k / 2).natAbs * (r k / 2).natAbs :=
          Nat.mul_le_mul hge2 hge2
        have hcast : ((4 : ℕ) : ℤ) ≤ (((r k / 2).natAbs * (r k / 2).natAbs : ℕ) : ℤ) :=
          Int.ofNat_le.mpr hnat
        push_cast at hcast
        rwa [Int.natAbs_mul_self'] at hcast
      omega
    rcases hcases with h1 | h2 | h3 <;> omega
  have hex1 : ∃ i : Fin 16, r i ≠ 0 := by
    by_contra h
    have hall : ∀ k : Fin 16, r k = 0 := fun k => by
      by_contra hk; exact h ⟨k, hk⟩
    have hdot0 : dotZ r r = 0 := by
      unfold dotZ
      exact Finset.sum_eq_zero (fun k _ => by simp [hall k])
    omega
  rcases hex1 with ⟨i, hi⟩
  have hri : r i = 2 ∨ r i = -2 := by
    rcases hsq i with h0 | h2 | hm2
    · exact absurd h0 hi
    · exact Or.inl h2
    · exact Or.inr hm2
  have hri_sq : r i * r i = 4 := by rcases hri with h | h <;> rw [h] <;> decide
  have hex2 : ∃ j : Fin 16, j ≠ i ∧ r j ≠ 0 := by
    by_contra h
    have hall : ∀ k : Fin 16, k ≠ i → r k = 0 := fun k hki => by
      by_contra hk; exact h ⟨k, hki, hk⟩
    have hdot4 : dotZ r r = 4 := by
      unfold dotZ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : (∑ k ∈ Finset.univ.erase i, r k * r k) = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [hall k (Finset.ne_of_mem_erase hk)])
      rw [hrest, add_zero, hri_sq]
    omega
  rcases hex2 with ⟨j, hji, hj⟩
  have hrj : r j = 2 ∨ r j = -2 := by
    rcases hsq j with h0 | h2 | hm2
    · exact absurd h0 hj
    · exact Or.inl h2
    · exact Or.inr hm2
  have hrj_sq : r j * r j = 4 := by rcases hrj with h | h <;> rw [h] <;> decide
  refine ⟨i, j, hji.symm, hri, hrj, fun k hki hkj => ?_⟩
  by_contra hk
  have hrk : r k = 2 ∨ r k = -2 := by
    rcases hsq k with h0 | h2 | hm2
    · exact absurd h0 hk
    · exact Or.inl h2
    · exact Or.inr hm2
  have hrk_sq : r k * r k = 4 := by rcases hrk with h | h <;> rw [h] <;> decide
  have hsum12 : 12 ≤ dotZ r r := by
    unfold dotZ
    let S : Finset (Fin 16) := {i, j, k}
    have hS_le : ∑ m ∈ S, r m * r m ≤ ∑ m : Fin 16, r m * r m :=
      int_sum_le_sum_of_subset (Finset.subset_univ S) (fun m => r m * r m)
        (fun m _ => int_mul_self_nonneg _)
    have hi_nin : i ∉ ({j, k} : Finset (Fin 16)) := by
      simp [hji.symm, hki.symm]
    have hj_nin : j ∉ ({k} : Finset (Fin 16)) := by
      simp [hkj.symm]
    have hS_val : ∑ m ∈ S, r m * r m = 12 := by
      dsimp [S]
      rw [Finset.sum_insert hi_nin, Finset.sum_insert hj_nin, Finset.sum_singleton,
        hri_sq, hrj_sq, hrk_sq]
      rfl
    omega
  omega

private lemma d16Plus_connected (r₁ r₂ : Fin 16 → ℤ)
    (hr₁ : IsRootD16Plus r₁) (hr₂ : IsRootD16Plus r₂) :
    RootPath IsRootD16Plus ipD16Plus r₁ r₂ := by
  let r₀ : Fin 16 → ℤ := stdRoot16 0 1
  have hr₀ : IsRootD16Plus r₀ := stdRoot16_isRoot (by decide)
  have hto0 : ∀ r : Fin 16 → ℤ, IsRootD16Plus r → RootPath IsRootD16Plus ipD16Plus r₀ r := by
    intro r hr
    rcases rootD16Plus_two_support hr with ⟨i, j, hij, hri, hrj, hzero⟩
    by_cases hne0 : ipD16Plus r₀ r ≠ 0
    · exact RootPath.step (RootPath.refl hr₀) hr hne0
    · by_cases hi0 : i = 0
      · have hdot0 : dotZ r₀ r = 2 * (r 0 + r 1) := dotZ_stdRoot16 (by decide) r
        let r' : Fin 16 → ℤ := stdRoot16 0 2
        have hr' : IsRootD16Plus r' := stdRoot16_isRoot (by decide)
        have h1 : ipD16Plus r₀ r' ≠ 0 := by
          unfold ipD16Plus
          rw [dotZ_stdRoot16 (by decide)]
          simp [r', stdRoot16]
        have h2 : ipD16Plus r' r ≠ 0 := by
          unfold ipD16Plus
          rw [dotZ_stdRoot16 (by decide)]
          have hj1 : j = 1 := by
            by_contra hjne1
            have hr1 : r 1 = 0 := hzero 1 (by omega) (Ne.symm hjne1)
            rw [hi0] at hri
            unfold ipD16Plus at hne0
            rw [hdot0, hr1, add_zero] at hne0
            rcases hri with h | h <;> (rw [h] at hne0; simp at hne0)
          have hr2 : r 2 = 0 := hzero 2 (by omega) (by omega)
          rw [hi0] at hri
          rw [hr2, add_zero]
          rcases hri with h | h <;> (rw [h]; decide)
        exact RootPath.step (RootPath.step (RootPath.refl hr₀) hr' h1) hr h2
      · let r' : Fin 16 → ℤ := stdRoot16 0 i
        have hr' : IsRootD16Plus r' := stdRoot16_isRoot (Ne.symm hi0)
        have h1 : ipD16Plus r₀ r' ≠ 0 := by
          unfold ipD16Plus
          rw [dotZ_stdRoot16 (by decide)]
          by_cases hi1 : i = 1
          · subst hi1; simp [r', stdRoot16]
          · simp [r', stdRoot16, Ne.symm hi0, Ne.symm hi1]
        by_cases hj0 : j = 0
        · let r'' : Fin 16 → ℤ := stdRoot16 0 2
          have hr'' : IsRootD16Plus r'' := stdRoot16_isRoot (by decide)
          have h1' : ipD16Plus r₀ r'' ≠ 0 := by
            unfold ipD16Plus
            rw [dotZ_stdRoot16 (by decide)]
            simp [r'', stdRoot16]
          have h2' : ipD16Plus r'' r ≠ 0 := by
            unfold ipD16Plus
            rw [dotZ_stdRoot16 (by decide)]
            have hi1 : i = 1 := by
              by_contra hine1
              have hr1 : r 1 = 0 := hzero 1 (Ne.symm hine1) (by omega)
              rw [hj0] at hrj
              unfold ipD16Plus at hne0
              rw [dotZ_stdRoot16 (by decide), hr1, add_zero] at hne0
              rcases hrj with h | h <;> (rw [h] at hne0; simp at hne0)
            have hr2 : r 2 = 0 := hzero 2 (by omega) (by omega)
            rw [hj0] at hrj
            rw [hr2, add_zero]
            rcases hrj with h | h <;> (rw [h]; decide)
          exact RootPath.step (RootPath.step (RootPath.refl hr₀) hr'' h1') hr h2'
        · have h2 : ipD16Plus r' r ≠ 0 := by
            unfold ipD16Plus
            rw [dotZ_stdRoot16 (Ne.symm hi0)]
            have hr0val : r 0 = 0 := hzero 0 (Ne.symm hi0) (Ne.symm hj0)
            rw [hr0val, zero_add]
            rcases hri with h | h <;> (rw [h]; decide)
          exact RootPath.step (RootPath.step (RootPath.refl hr₀) hr' h1) hr h2
  have hip_symm : ∀ u v : Fin 16 → ℤ, ipD16Plus u v = ipD16Plus v u := by
    intro u v
    unfold ipD16Plus dotZ
    congr 1
    exact Finset.sum_congr rfl (fun k _ => mul_comm (u k) (v k))
  exact rootPath_trans (rootPath_symm hip_symm (hto0 r₁ hr₁)) (hto0 r₂ hr₂)

private def e01_8 : Fin 8 → ℤ := fun k => if k = 0 ∨ k = 1 then 2 else 0

private lemma e01_8_isInE8 : IsInE8 e01_8 := by
  refine ⟨?_, ?_⟩
  · intro k
    unfold e01_8
    by_cases hk : k = 0 ∨ k = 1 <;> simp [hk]
  · have hsum : (∑ k : Fin 8, e01_8 k) = 4 := by
      have hsplit : ∀ k : Fin 8, e01_8 k =
          (if k = 0 then (2 : ℤ) else 0) + (if k = 1 then 2 else 0) := by
        intro k; unfold e01_8
        by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hk1 : k = 1
          · subst hk1; simp
          · simp [hk0, hk1]
      simp [hsplit, Finset.sum_add_distrib]
    rw [hsum]
    decide

private lemma dotZ_e01_8 : dotZ e01_8 e01_8 = 8 := by
  unfold dotZ
  have hsplit : ∀ k : Fin 8, e01_8 k * e01_8 k =
      (if k = 0 then (4 : ℤ) else 0) + (if k = 1 then 4 else 0) := by
    intro k; unfold e01_8
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp
      · simp [hk0, hk1]
  simp [hsplit, Finset.sum_add_distrib]

private lemma zero_isInE8 : IsInE8 (0 : Fin 8 → ℤ) := by
  refine ⟨fun _ => rfl, ?_⟩
  simp

private lemma dotZ_eq_zero_iff {n : ℕ} (v : Fin n → ℤ) : dotZ v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hle : v i * v i ≤ dotZ v v :=
      int_single_le_sum Finset.univ (fun k => v k * v k) (fun k _ => int_mul_self_nonneg _)
        (Finset.mem_univ i)
    have hnn : 0 ≤ v i * v i := int_mul_self_nonneg _
    have h0 : v i * v i = 0 := by omega
    exact mul_self_eq_zero.mp h0
  · rintro rfl
    unfold dotZ
    simp

private lemma e8Sum_disconnected :
    ∃ r₁ r₂, IsRootE8Sum r₁ ∧ IsRootE8Sum r₂ ∧ ¬ RootPath IsRootE8Sum ipE8Sum r₁ r₂ := by
  let r₁ : (Fin 8 → ℤ) × (Fin 8 → ℤ) := (e01_8, 0)
  let r₂ : (Fin 8 → ℤ) × (Fin 8 → ℤ) := (0, e01_8)
  have hr₁ : IsRootE8Sum r₁ := by
    refine ⟨⟨e01_8_isInE8, zero_isInE8⟩, ?_⟩
    have h0 : dotZ (0 : Fin 8 → ℤ) 0 = 0 := (dotZ_eq_zero_iff 0).mpr rfl
    rw [dotZ_e01_8, h0, add_zero]
  have hr₂ : IsRootE8Sum r₂ := by
    refine ⟨⟨zero_isInE8, e01_8_isInE8⟩, ?_⟩
    have h0 : dotZ (0 : Fin 8 → ℤ) 0 = 0 := (dotZ_eq_zero_iff 0).mpr rfl
    rw [h0, dotZ_e01_8, zero_add]
  refine ⟨r₁, r₂, hr₁, hr₂, fun hpath => ?_⟩
  have h8 := (even_unim_div (n := 8) ⟨1, rfl⟩).2
  have hstay : ∀ {y}, RootPath IsRootE8Sum ipE8Sum r₁ y → y.2 = 0 := by
    intro y hp
    induction hp with
    | refl _ => rfl
    | @step y z _ hz hne ihy =>
      have hdiv1 : 8 ∣ dotZ z.1 z.1 := h8 z.1 hz.1.1.1 hz.1.1.2
      have hdiv2 : 8 ∣ dotZ z.2 z.2 := h8 z.2 hz.1.2.1 hz.1.2.2
      have hnn1 : 0 ≤ dotZ z.1 z.1 :=
        int_sum_nonneg Finset.univ _ (fun k _ => int_mul_self_nonneg _)
      have hnn2 : 0 ≤ dotZ z.2 z.2 :=
        int_sum_nonneg Finset.univ _ (fun k _ => int_mul_self_nonneg _)
      have hsum8 : dotZ z.1 z.1 + dotZ z.2 z.2 = 8 := hz.2
      have hcases : dotZ z.1 z.1 = 0 ∨ dotZ z.2 z.2 = 0 := by
        rcases hdiv1 with ⟨k1, hk1⟩
        rcases hdiv2 with ⟨k2, hk2⟩
        omega
      rcases hcases with hz1 | hz2
      · have hz1' : z.1 = 0 := (dotZ_eq_zero_iff z.1).mp hz1
        have hip0 : ipE8Sum y z = 0 := by
          unfold ipE8Sum dotZ
          rw [ihy, hz1']
          simp
        exact absurd hip0 hne
      · exact (dotZ_eq_zero_iff z.2).mp hz2
  have hr2_0 : r₂.2 = 0 := hstay hpath
  have hval := congr_fun hr2_0 0
  simp [r₂, e01_8] at hval

lemma rank16_part :
    (∀ u v, IsInD16Plus u → IsInD16Plus v → 4 ∣ dotZ u v) ∧
    (∀ v, IsInD16Plus v → 8 ∣ dotZ v v) ∧
    (∀ u v, IsInE8Sum u → IsInE8Sum v → 4 ∣ (dotZ u.1 v.1 + dotZ u.2 v.2)) ∧
    (∀ v, IsInE8Sum v → 8 ∣ (dotZ v.1 v.1 + dotZ v.2 v.2)) ∧
    (∀ r₁ r₂, IsRootD16Plus r₁ → IsRootD16Plus r₂ → RootPath IsRootD16Plus ipD16Plus r₁ r₂) ∧
    (∃ r₁ r₂, IsRootE8Sum r₁ ∧ IsRootE8Sum r₂ ∧ ¬ RootPath IsRootE8Sum ipE8Sum r₁ r₂) ∧
    IsEmpty IsIsometryE8SumD16Plus := by
  have h16 := even_unim_div (n := 16) ⟨2, rfl⟩
  have h8 := even_unim_div (n := 8) ⟨1, rfl⟩
  refine ⟨fun u v hu hv => h16.1 u v hu.1 hu.2 hv.1 hv.2,
          fun v hv => h16.2 v hv.1 hv.2,
          fun u v hu hv => dvd_add (h8.1 u.1 v.1 hu.1.1 hu.1.2 hv.1.1 hv.1.2)
            (h8.1 u.2 v.2 hu.2.1 hu.2.2 hv.2.1 hv.2.2),
          fun v hv => dvd_add (h8.2 v.1 hv.1.1 hv.1.2) (h8.2 v.2 hv.2.1 hv.2.2),
          d16Plus_connected,
          e8Sum_disconnected,
          ⟨fun φ => ?_⟩⟩
  rcases e8Sum_disconnected with ⟨r₁, r₂, hr₁, hr₂, hno⟩
  have hmap_root : ∀ r, IsRootE8Sum r → IsRootD16Plus (φ.toFun r) := by
    intro r hr
    refine ⟨φ.map_mem r hr.1, ?_⟩
    have hip := φ.map_ip r r hr.1 hr.1
    have hdiv : 4 ∣ dotZ (φ.toFun r) (φ.toFun r) :=
      h16.1 _ _ (φ.map_mem r hr.1).1 (φ.map_mem r hr.1).2
        (φ.map_mem r hr.1).1 (φ.map_mem r hr.1).2
    have h2 : ipE8Sum r r = 2 := by
      unfold ipE8Sum
      rw [hr.2]
      decide
    unfold ipD16Plus at hip
    rw [h2] at hip
    rcases hdiv with ⟨k, hk⟩
    omega
  have hinv_root : ∀ w, IsRootD16Plus w → IsRootE8Sum (φ.invFun w) := by
    intro w hw
    refine ⟨φ.inv_mem w hw.1, ?_⟩
    have hip := φ.map_ip (φ.invFun w) (φ.invFun w) (φ.inv_mem w hw.1) (φ.inv_mem w hw.1)
    rw [φ.right_inv w hw.1] at hip
    have hdiv : 4 ∣ (dotZ (φ.invFun w).1 (φ.invFun w).1 + dotZ (φ.invFun w).2 (φ.invFun w).2) :=
      dvd_add (h8.1 _ _ (φ.inv_mem w hw.1).1.1 (φ.inv_mem w hw.1).1.2
        (φ.inv_mem w hw.1).1.1 (φ.inv_mem w hw.1).1.2)
        (h8.1 _ _ (φ.inv_mem w hw.1).2.1 (φ.inv_mem w hw.1).2.2
        (φ.inv_mem w hw.1).2.1 (φ.inv_mem w hw.1).2.2)
    have h2 : ipD16Plus w w = 2 := by
      unfold ipD16Plus
      rw [hw.2]
      decide
    unfold ipE8Sum at hip
    rw [h2] at hip
    rcases hdiv with ⟨k, hk⟩
    omega
  have hpath16 : RootPath IsRootD16Plus ipD16Plus (φ.toFun r₁) (φ.toFun r₂) :=
    d16Plus_connected (φ.toFun r₁) (φ.toFun r₂) (hmap_root r₁ hr₁) (hmap_root r₂ hr₂)
  have hpull : ∀ {w₁ w₂}, RootPath IsRootD16Plus ipD16Plus w₁ w₂ →
      RootPath IsRootE8Sum ipE8Sum (φ.invFun w₁) (φ.invFun w₂) := by
    intro w₁ w₂ hp
    induction hp with
    | refl hw => exact RootPath.refl (hinv_root _ hw)
    | @step y z hyz hz hne ih =>
      have hy : IsRootD16Plus y := by
        cases hyz with
        | refl hy' => exact hy'
        | step _ hy' _ => exact hy'
      have hne' : ipE8Sum (φ.invFun y) (φ.invFun z) ≠ 0 := by
        have hip := φ.map_ip (φ.invFun y) (φ.invFun z) (φ.inv_mem y hy.1) (φ.inv_mem z hz.1)
        rw [φ.right_inv y hy.1, φ.right_inv z hz.1] at hip
        rwa [← hip]
      exact RootPath.step ih (hinv_root z hz) hne'
  have hpath8 := hpull hpath16
  rw [φ.left_inv r₁ hr₁.1, φ.left_inv r₂ hr₂.1] at hpath8
  exact hno hpath8

end Part4Rank16

end OMA.P_mo_511040

theorem OMA.solution : type_of% @OMA.S_mo_511040.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d B hB
    exact OMA.P_mo_511040.isEvenForm_iff B hB
  · exact OMA.P_mo_511040.oddZ1_props
  · intro d B hB hpos
    exact OMA.P_mo_511040.posdef_bounds B hB hpos
  · exact OMA.P_mo_511040.hyperbolicII11_props
  · intro d B hB hev
    exact OMA.P_mo_511040.cocycle_exists_and_unique B hB hev
  · exact OMA.P_mo_511040.rank16_part
