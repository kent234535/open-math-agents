import OMAStatements.S_mo_101332

open OMA.S_mo_101332

private lemma sumFin_zero {k : Type*} [Field k] {m : Nat} {g : Nat → k}
    (h : ∀ i : Nat, i < m → g i = 0) : sumFin m g = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFin
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m), add_zero]

private lemma sumFin_single {k : Type*} [Field k] {m j : Nat} {g : Nat → k}
    (hj : j < m) (h : ∀ i : Nat, i < m → i ≠ j → g i = 0) : sumFin m g = g j := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold sumFin
    cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with
    | inl heq =>
      subst heq
      have h0 : sumFin j g = 0 :=
        sumFin_zero (fun i hi => h i (Nat.lt_succ_of_lt hi) (by omega))
      rw [h0, zero_add]
    | inr hlt =>
      have hm : g m = 0 := h m (Nat.lt_succ_self m) (by omega)
      rw [ih hlt (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne), hm, add_zero]

private lemma natCast_sub_eq {k : Type*} [Field k] {d q : Nat} (hq : q ≤ d) :
    ((d - q : Nat) : k) = ((d : Nat) : k) - ((q : Nat) : k) := by
  have hsum : ((d - q : Nat) : k) + ((q : Nat) : k) = ((d : Nat) : k) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hq]
  have h1 := congrArg (· - ((q : Nat) : k)) hsum
  rw [add_sub_cancel_right] at h1
  exact h1

private lemma part1 (k : Type) [Field k] (P Q : Nat → k) (d q : Nat)
    (hqd : q < d) (hP : HasDeg P d) (hQ : HasDeg Q q) :
    wronskian P Q (d + q - 1) = ((d - q : Nat) : k) * (P d * Q q) := by
  unfold wronskian polySub polyMul
  have hterm1 : sumFin (d + q - 1 + 1) (fun i => polyDeriv P i * Q (d + q - 1 - i)) =
      ((d : Nat) : k) * (P d * Q q) := by
    have hj : d - 1 < d + q - 1 + 1 := by omega
    rw [sumFin_single hj]
    · unfold polyDeriv
      have h1 : d - 1 + 1 = d := by omega
      have h2 : d + q - 1 - (d - 1) = q := by omega
      rw [h1, h2, mul_assoc]
    · intro i hi hne
      cases Nat.lt_or_gt_of_ne hne with
      | inl hlt =>
        have hgt : q < d + q - 1 - i := by omega
        rw [hQ.2 _ hgt, mul_zero]
      | inr hgt =>
        unfold polyDeriv
        have hgtP : d < i + 1 := by omega
        rw [hP.2 _ hgtP, mul_zero, zero_mul]
  have hterm2 : sumFin (d + q - 1 + 1) (fun i => P i * polyDeriv Q (d + q - 1 - i)) =
      ((q : Nat) : k) * (P d * Q q) := by
    cases q with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      apply sumFin_zero
      intro i _
      unfold polyDeriv
      rw [hQ.2 _ (Nat.zero_lt_succ _), mul_zero, mul_zero]
    | succ q' =>
      have hj : d < d + (q' + 1) - 1 + 1 := by omega
      rw [sumFin_single hj]
      · unfold polyDeriv
        have h1 : d + (q' + 1) - 1 - d + 1 = q' + 1 := by omega
        rw [h1, ← mul_assoc, mul_comm (P d) ((q' + 1 : Nat) : k), mul_assoc]
      · intro i hi hne
        cases Nat.lt_or_gt_of_ne hne with
        | inl hlt =>
          unfold polyDeriv
          have hgtQ : q' + 1 < d + (q' + 1) - 1 - i + 1 := by omega
          rw [hQ.2 _ hgtQ, mul_zero, mul_zero]
        | inr hgt =>
          rw [hP.2 _ hgt, zero_mul]
  rw [hterm1, hterm2, ← sub_mul, ← natCast_sub_eq (Nat.le_of_lt hqd)]

private lemma field_left_eq_zero_of_mul_eq_zero {k : Type*} [Field k] {a b : k}
    (hab : a * b = 0) (hb : b ≠ 0) : a = 0 := by
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * (b * b⁻¹) := by rw [mul_inv_cancel₀ hb]
    _ = (a * b) * b⁻¹ := (mul_assoc a b b⁻¹).symm
    _ = 0 * b⁻¹ := by rw [hab]
    _ = 0 := zero_mul b⁻¹

private lemma field_mul_ne_zero {k : Type*} [Field k] {a b : k}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  exact ha (field_left_eq_zero_of_mul_eq_zero hab hb)

private lemma part2 (k : Type) [Field k] (p : Nat) (hchar : CharPField k p)
    (P Q : Nat → k) (d q : Nat)
    (hd : 1 < d) (hqd : q < d) (hP : HasDeg P d) (hQ : HasDeg Q q)
    (hconst : IsConstNonzero (wronskian P Q)) : p ∣ (d - q) := by
  have hpos : 0 < d + q - 1 := by omega
  have hzero : wronskian P Q (d + q - 1) = 0 := hconst.2 (d + q - 1) hpos
  rw [part1 k P Q d q hqd hP hQ] at hzero
  have hne : P d * Q q ≠ 0 := field_mul_ne_zero hP.1 hQ.1
  have hcast : ((d - q : Nat) : k) = 0 := field_left_eq_zero_of_mul_eq_zero hzero hne
  exact (hchar.2 (d - q)).mp hcast

private lemma field_one_ne_zero {k : Type*} [Field k] : (1 : k) ≠ 0 := by
  intro h10
  rcases exists_pair_ne k with ⟨a, b, hab⟩
  apply hab
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * 0 := by rw [h10]
    _ = 0 := mul_zero a
    _ = b * 0 := (mul_zero b).symm
    _ = b * 1 := by rw [h10]
    _ = b := mul_one b

private lemma field_sub_zero {k : Type*} [Field k] (a : k) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private lemma polyMul_polyOne {k : Type*} [Field k] (P : Nat → k) (n : Nat) :
    polyMul P (polyOne k) n = P n := by
  unfold polyMul
  rw [sumFin_single (Nat.lt_succ_self n)]
  · unfold polyOne
    rw [Nat.sub_self]
    simp only [↓reduceIte, mul_one]
  · intro i hi hne
    unfold polyOne
    have hne0 : n - i ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, mul_zero]

private lemma polyDeriv_polyOne {k : Type*} [Field k] (i : Nat) :
    polyDeriv (polyOne k) i = 0 := by
  unfold polyDeriv polyOne
  simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero]

private lemma polyMul_polyX {k : Type*} [Field k] (P : Nat → k) (n : Nat) :
    polyMul P (polyX k) n = if n = 0 then 0 else P (n - 1) := by
  cases n with
  | zero =>
    simp only [↓reduceIte]
    unfold polyMul
    apply sumFin_zero
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    unfold polyX
    simp only [Nat.sub_self, Nat.zero_ne_one, ↓reduceIte, mul_zero]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    unfold polyMul
    have hj : m < m + 1 + 1 := by omega
    rw [sumFin_single hj]
    · unfold polyX
      have h1 : m + 1 - m = 1 := by omega
      rw [h1]
      simp only [↓reduceIte, mul_one]
    · intro i hi hne
      unfold polyX
      have hne1 : m + 1 - i ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, mul_zero]

private lemma polyDeriv_polyX {k : Type*} [Field k] :
    polyDeriv (polyX k) = polyOne k := by
  funext i
  unfold polyDeriv polyX polyOne
  cases i with
  | zero =>
    change ((1 : Nat) : k) * (if 1 = 1 then 1 else 0) = if 0 = 0 then 1 else 0
    simp only [↓reduceIte, Nat.cast_one, mul_one]
  | succ m =>
    have hne1 : m + 1 + 1 ≠ 1 := by omega
    simp only [Nat.succ_ne_zero, hne1, ↓reduceIte, mul_zero]

private lemma part3 (k : Type) [Field k] (p : Nat) (hchar : CharPField k p) :
    (∀ d : Nat, 1 < d → p ∣ d →
      HasDeg (polyZeroModP k d) d ∧
      HasDeg (polyOne k) 0 ∧
      IsConstNonzero (wronskian (polyZeroModP k d) (polyOne k))) ∧
    (∀ d : Nat, 1 < d → p ∣ (d - 1) →
      HasDeg (polyOneModP k d) d ∧
      HasDeg (polyX k) 1 ∧
      polyOneModP k d 0 = 1 ∧
      IsConstNonzero (wronskian (polyOneModP k d) (polyX k))) := by
  constructor
  · intro d hd hpd
    have hd0 : ((d : Nat) : k) = 0 := (hchar.2 d).mpr hpd
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · unfold polyZeroModP
        simp only [↓reduceIte]
        exact field_one_ne_zero
      · intro i hi
        unfold polyZeroModP
        have hne1 : i ≠ d := by omega
        have hne2 : i ≠ 1 := by omega
        simp only [hne1, hne2, ↓reduceIte]
    · refine ⟨?_, ?_⟩
      · unfold polyOne
        simp only [↓reduceIte]
        exact field_one_ne_zero
      · intro i hi
        unfold polyOne
        have hne0 : i ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
    · have hW : ∀ n : Nat, wronskian (polyZeroModP k d) (polyOne k) n =
          if n = 0 then 1 else 0 := by
        intro n
        unfold wronskian polySub
        rw [polyMul_polyOne]
        have hright : polyMul (polyZeroModP k d) (polyDeriv (polyOne k)) n = 0 := by
          unfold polyMul
          apply sumFin_zero
          intro i _
          rw [polyDeriv_polyOne, mul_zero]
        rw [hright, field_sub_zero]
        unfold polyDeriv polyZeroModP
        cases n with
        | zero =>
          have hne : 1 ≠ d := by omega
          change ((1 : Nat) : k) * (if 1 = d then 1 else if 1 = 1 then 1 else 0) = if 0 = 0 then 1 else 0
          simp only [hne, ↓reduceIte, Nat.cast_one, mul_one]
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          cases Nat.decEq (m + 1 + 1) d with
          | isTrue hmd =>
            rw [hmd]
            simp only [↓reduceIte, hd0, mul_one]
          | isFalse hmd =>
            have hne1 : m + 1 + 1 ≠ 1 := by omega
            simp only [hmd, hne1, ↓reduceIte, mul_zero]
      refine ⟨?_, ?_⟩
      · rw [hW 0]
        simp only [↓reduceIte]
        exact field_one_ne_zero
      · intro i hi
        rw [hW i]
        have hne0 : i ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
  · intro d hd hpd1
    have hd1_zero : ((d - 1 : Nat) : k) = 0 := (hchar.2 (d - 1)).mpr hpd1
    have hd_one : ((d : Nat) : k) = 1 := by
      have hsum : d = (d - 1) + 1 := by omega
      rw [hsum, Nat.cast_add, hd1_zero, Nat.cast_one, zero_add]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · unfold polyOneModP
        simp only [↓reduceIte]
        exact field_one_ne_zero
      · intro i hi
        unfold polyOneModP
        have hne1 : i ≠ d := by omega
        have hne2 : i ≠ 0 := by omega
        simp only [hne1, hne2, ↓reduceIte]
    · refine ⟨?_, ?_⟩
      · unfold polyX
        simp only [↓reduceIte]
        exact field_one_ne_zero
      · intro i hi
        unfold polyX
        have hne1 : i ≠ 1 := by omega
        simp only [hne1, ↓reduceIte]
    · unfold polyOneModP
      have hne0 : 0 ≠ d := by omega
      simp only [hne0, ↓reduceIte]
    · have hW : ∀ n : Nat, wronskian (polyOneModP k d) (polyX k) n =
          if n = 0 then -1 else 0 := by
        intro n
        unfold wronskian polySub
        rw [polyMul_polyX, polyDeriv_polyX, polyMul_polyOne]
        cases n with
        | zero =>
          simp only [↓reduceIte]
          unfold polyOneModP
          have hne0 : 0 ≠ d := by omega
          simp only [hne0, ↓reduceIte, zero_sub]
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          unfold polyDeriv polyOneModP
          cases Nat.decEq (m + 1) d with
          | isTrue hmd =>
            rw [hmd]
            simp only [↓reduceIte, hd_one, mul_one, sub_self]
          | isFalse hmd =>
            have hne0 : m + 1 ≠ 0 := by omega
            simp only [hmd, hne0, ↓reduceIte, mul_zero, sub_self]
      refine ⟨?_, ?_⟩
      · rw [hW 0]
        simp only [↓reduceIte]
        intro hneg
        have h1 : (1 : k) = 0 := by
          have := congrArg (- ·) hneg
          rw [neg_neg, neg_zero] at this
          exact this
        exact field_one_ne_zero h1
      · intro i hi
        rw [hW i]
        have hne0 : i ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]

private lemma part4 (g d e w : Int) (hg : 0 ≤ g) (hd : 2 ≤ d) (he : e ≤ d)
    (hrh : 2 * g - 2 = -2 * d + (e - 1) + w) :
    d - 1 ≤ w ∧ 1 ≤ w ∧ w ≠ 0 := by
  omega

theorem OMA.solution : type_of% @OMA.S_mo_101332.main :=
  ⟨part1, part2, part3, part4⟩
