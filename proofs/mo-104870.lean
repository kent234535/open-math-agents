import OMAStatements.S_mo_104870

namespace OMA.P_mo_104870

open OMA.S_mo_104870

/-! ### Section 1: Elementary `Rat` Algebra and Order Helpers -/

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_sq_nonneg (x : Rat) : (0 : Rat) ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx
  · exact Rat.mul_nonneg hx hx
  · have hneg : (0 : Rat) ≤ -x := by
      have h1 := (Rat.add_le_add_right (c := -x)).mpr hx
      rw [Rat.add_neg_cancel, Rat.zero_add] at h1
      exact h1
    have hmul := Rat.mul_nonneg hneg hneg
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hmul
    exact hmul

private theorem rat_sq_pos_of_ne_zero {x : Rat} (hx : x ≠ 0) : (0 : Rat) < x * x := by
  rcases Rat.le_total (a := 0) (b := x) with hge | hle
  · have hpos : (0 : Rat) < x := Rat.lt_of_le_of_ne hge (fun h => hx h.symm)
    exact Rat.mul_pos hpos hpos
  · have hlt : x < 0 := Rat.lt_of_le_of_ne hle hx
    have hneg_pos : (0 : Rat) < -x := by
      have h1 : x + (-x) < 0 + (-x) := Rat.add_lt_add_right.mpr hlt
      rw [Rat.add_neg_cancel, Rat.zero_add] at h1
      exact h1
    have hmul := Rat.mul_pos hneg_pos hneg_pos
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hmul
    exact hmul

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) (fun hac =>
    Rat.not_le.mpr h1 (hac ▸ h2))

private theorem rat_le_of_sub_nonneg {a b : Rat} (h : (0 : Rat) ≤ b - a) : a ≤ b := by
  have h1 := (Rat.add_le_add_right (c := a)).mpr h
  rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
  exact h1

private theorem rat_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : (0 : Rat) ≤ b - a := by
  have h1 := (Rat.add_le_add_right (c := -a)).mpr h
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
  exact h1

private theorem rat_le_of_mul_le_mul_pos {a b c : Rat} (hc : (0 : Rat) < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  if hab : a ≤ b then
    exact hab
  else
    exfalso
    have hlt : b < a := Rat.not_le.mp hab
    have hsub : (0 : Rat) < a - b := by
      have h1 : b + (-b) < a + (-b) := Rat.add_lt_add_right.mpr hlt
      rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
      exact h1
    have hmul : (0 : Rat) < (a - b) * c := Rat.mul_pos hsub hc
    rw [rat_sub_mul] at hmul
    have hbc : b * c < a * c := by
      have h1 : (0 : Rat) + b * c < (a * c - b * c) + b * c := Rat.add_lt_add_right.mpr hmul
      rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
      exact h1
    exact Rat.not_le.mpr hbc h

private theorem rat_eq_zero_of_mul_eq_zero {a b : Rat} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (a⁻¹ * ·) h
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1
  exact h1

private theorem rat_natCast_add (a b : Nat) :
    ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) :=
  Rat.intCast_add (a : Int) (b : Int)

private theorem rat_natCast_succ (n : Nat) :
    ((n + 1 : Nat) : Rat) = (n : Rat) + 1 :=
  Rat.intCast_add (n : Int) 1

private theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n' ih =>
    rw [rat_natCast_succ n']
    have h1 : (0 : Rat) ≤ (1 : Rat) := by decide
    have h2 := rat_add_le_add ih h1
    rw [Rat.zero_add] at h2
    exact h2

/-! ### Section 2: `finSum` Algebra and `finCount` Bridge -/

private theorem finSum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    dsimp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨n', Nat.lt_succ_self n'⟩]

private theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    dsimp only [finSum]
    rw [ih, Rat.zero_add]

private theorem finSum_add {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero =>
    dsimp only [finSum]
    rw [Rat.zero_add]
  | succ n' ih =>
    dsimp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Rat.add_assoc, Rat.add_assoc]
    apply congrArg (finSum (fun i : Fin n' => f i.castSucc) + ·)
    rw [← Rat.add_assoc, Rat.add_comm (finSum (fun i : Fin n' => g i.castSucc)) (f ⟨n', _⟩),
        Rat.add_assoc]

private theorem finSum_sub {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have hneg : ∀ {m : Nat} (h : Fin m → Rat), finSum (fun i => -h i) = -finSum h := by
    intro m
    induction m with
    | zero =>
      intro _
      rfl
    | succ m' ih =>
      intro h
      dsimp only [finSum]
      rw [ih (fun i => h i.castSucc), Rat.neg_add]
  calc
    finSum (fun i => f i - g i)
      = finSum (fun i => f i + -g i) := finSum_congr (fun i => Rat.sub_eq_add_neg _ _)
    _ = finSum f + finSum (fun i => -g i) := finSum_add f (fun i => -g i)
    _ = finSum f + -finSum g := by rw [hneg g]
    _ = finSum f - finSum g := (Rat.sub_eq_add_neg _ _).symm

private theorem finSum_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero =>
    dsimp only [finSum]
    rw [Rat.mul_zero]
  | succ n' ih =>
    dsimp only [finSum]
    rw [ih (fun i => f i.castSucc), ← Rat.mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero =>
    dsimp only [finSum]
    rw [Rat.zero_mul]
  | succ n' ih =>
    dsimp only [finSum]
    rw [ih (fun i => f i.castSucc), ← Rat.add_mul]

private theorem finSum_const (n : Nat) (c : Rat) :
    finSum (fun _ : Fin n => c) = (n : Rat) * c := by
  induction n with
  | zero =>
    dsimp only [finSum]
    change (0 : Rat) = (0 : Rat) * c
    rw [Rat.zero_mul]
  | succ n' ih =>
    dsimp only [finSum]
    rw [ih, rat_natCast_succ n', Rat.add_mul, Rat.one_mul]

private theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Rat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp only [finSum]
    exact (finSum_zero n).symm
  | succ m' ih =>
    dsimp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    exact (finSum_add (fun j => finSum (fun i : Fin m' => f i.castSucc j))
      (fun j => f ⟨m', Nat.lt_succ_self m'⟩ j)).symm

private theorem finSum_nonneg {n : Nat} (f : Fin n → Rat) (hf : ∀ i, (0 : Rat) ≤ f i) :
    (0 : Rat) ≤ finSum f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n' ih =>
    dsimp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf ⟨n', Nat.lt_succ_self n'⟩
    have h3 := rat_add_le_add h1 h2
    rw [Rat.zero_add] at h3
    exact h3

private theorem finSum_le_finSum {n : Nat} (f g : Fin n → Rat) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n' ih =>
    dsimp only [finSum]
    exact rat_add_le_add (ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc))
      (h ⟨n', Nat.lt_succ_self n'⟩)

private theorem finSum_pos_of_nonneg_of_exists_pos {n : Nat} (f : Fin n → Rat)
    (hf : ∀ i, (0 : Rat) ≤ f i) (hex : ∃ i, (0 : Rat) < f i) :
    (0 : Rat) < finSum f := by
  induction n with
  | zero =>
    rcases hex with ⟨i, _⟩
    exact Fin.elim0 i
  | succ n' ih =>
    dsimp only [finSum]
    rcases hex with ⟨i, hi⟩
    if hlt : i.val < n' then
      let i' : Fin n' := ⟨i.val, hlt⟩
      have hi' : (0 : Rat) < f i'.castSucc := hi
      have h1 : (0 : Rat) < finSum (fun j : Fin n' => f j.castSucc) :=
        ih (fun j => f j.castSucc) (fun j => hf j.castSucc) ⟨i', hi'⟩
      have h2 := hf ⟨n', Nat.lt_succ_self n'⟩
      have h3 := (Rat.add_le_add_left (c := finSum (fun j : Fin n' => f j.castSucc))).mpr h2
      rw [Rat.add_zero] at h3
      exact rat_lt_of_lt_of_le h1 h3
    else
      have heq : i = ⟨n', Nat.lt_succ_self n'⟩ := by
        apply Fin.ext
        dsimp only
        have := i.isLt
        omega
      rw [heq] at hi
      have h1 : (0 : Rat) ≤ finSum (fun j : Fin n' => f j.castSucc) :=
        finSum_nonneg (fun j => f j.castSucc) (fun j => hf j.castSucc)
      have h2 := (Rat.add_le_add_right (c := f ⟨n', Nat.lt_succ_self n'⟩)).mpr h1
      rw [Rat.zero_add] at h2
      exact rat_lt_of_lt_of_le hi h2

private theorem finSum_bool_eq_finCount {n : Nat} (p : Fin n → Bool) :
    finSum (fun i => if p i then (1 : Rat) else 0) = (finCount p : Rat) := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    dsimp only [finSum, finCount]
    rw [ih (fun i => p i.castSucc), rat_natCast_add]
    cases p ⟨n', Nat.lt_succ_self n'⟩ <;> rfl

private theorem finSum_split_single {n : Nat} (f : Fin n → Rat) (i0 : Fin n) :
    finSum f = f i0 + finSum (fun j => if j = i0 then (0 : Rat) else f j) := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n' ih =>
    dsimp only [finSum]
    if hlt : i0.val < n' then
      let i0' : Fin n' := ⟨i0.val, hlt⟩
      have hi0_eq : i0'.castSucc = i0 := Fin.ext rfl
      have hne_last : (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1)) ≠ i0 := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      have hlast : (if (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1)) = i0 then (0 : Rat)
          else f ⟨n', Nat.lt_succ_self n'⟩) = f ⟨n', Nat.lt_succ_self n'⟩ :=
        if_neg hne_last
      have hfun : (fun j : Fin n' => if j.castSucc = i0 then (0 : Rat) else f j.castSucc) =
          (fun j : Fin n' => if j = i0' then (0 : Rat) else f j.castSucc) := by
        funext j
        if hj : j = i0' then
          have hj' : j.castSucc = i0 := by rw [hj, hi0_eq]
          rw [if_pos hj', if_pos hj]
        else
          have hj' : j.castSucc ≠ i0 := by
            intro h
            apply hj
            have hv : j.castSucc.val = i0.val := congrArg Fin.val h
            exact Fin.ext hv
          rw [if_neg hj', if_neg hj]
      rw [hlast, hfun]
      have hih := ih (fun j : Fin n' => f j.castSucc) i0'
      rw [hih, hi0_eq, Rat.add_assoc]
    else
      have hi0_eq : i0 = ⟨n', Nat.lt_succ_self n'⟩ := by
        apply Fin.ext
        dsimp only
        have := i0.isLt
        omega
      subst hi0_eq
      have hlast : (if (⟨n', Nat.lt_succ_self n'⟩ : Fin (n' + 1)) = ⟨n', Nat.lt_succ_self n'⟩
          then (0 : Rat) else f ⟨n', Nat.lt_succ_self n'⟩) = 0 := if_pos rfl
      have hfun : (fun j : Fin n' =>
          if j.castSucc = ⟨n', Nat.lt_succ_self n'⟩ then (0 : Rat) else f j.castSucc) =
          (fun j : Fin n' => f j.castSucc) := by
        funext j
        have hne : j.castSucc ≠ ⟨n', Nat.lt_succ_self n'⟩ := by
          intro h
          have hv : j.val = n' := congrArg Fin.val h
          have := j.isLt
          omega
        exact if_neg hne
      rw [hlast, hfun, Rat.add_zero, Rat.add_comm]

private theorem finSum_split_add (a b : Nat) (f : Fin (a + b) → Rat) :
    finSum f =
    finSum (fun x : Fin a => f ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right a b)⟩) +
    finSum (fun y : Fin b => f ⟨a + y.val, Nat.add_lt_add_left y.isLt a⟩) := by
  induction b with
  | zero =>
    dsimp only [finSum]
    exact (Rat.add_zero _).symm
  | succ b' ih =>
    dsimp only [finSum]
    have hstep := ih (fun z : Fin (a + b') => f z.castSucc)
    calc
      finSum (fun z : Fin (a + b') => f z.castSucc) + f ⟨a + b', Nat.lt_succ_self (a + b')⟩
        = (finSum (fun x : Fin a =>
            f ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right a (b' + 1))⟩) +
           finSum (fun y : Fin b' =>
            f ⟨a + y.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt y.isLt) a⟩)) +
          f ⟨a + b', Nat.lt_succ_self (a + b')⟩ := congrArg (· + _) hstep
      _ = _ := Rat.add_assoc _ _ _

/-! ### Section 3: Cauchy–Schwarz Inequality on `Fin n → Rat` -/

private theorem finSum_cauchy_schwarz {n : Nat} (a b : Fin n → Rat) :
    finSum (fun i => a i * b i) * finSum (fun i => a i * b i) ≤
    finSum (fun i => a i * a i) * finSum (fun i => b i * b i) := by
  let S := finSum (fun i => a i * b i)
  let A := finSum (fun i => a i * a i)
  let B := finSum (fun i => b i * b i)
  have hD_nonneg : (0 : Rat) ≤
      finSum (fun i : Fin n =>
        finSum (fun j : Fin n => (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    finSum_nonneg _ (fun i => finSum_nonneg _ (fun j => rat_sq_nonneg _))
  have hterm : ∀ i j : Fin n,
      (a i * b j - a j * b i) * (a i * b j - a j * b i) =
      ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
      ((a i * b i) * (a j * b j) + (a i * b i) * (a j * b j)) := by
    intro i j
    have h1 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := by
      rw [Rat.mul_assoc (a i), ← Rat.mul_assoc (b j), Rat.mul_comm (b j) (a i),
          Rat.mul_assoc (a i), ← Rat.mul_assoc (a i)]
    have h2 : (a j * b i) * (a j * b i) = (a j * a j) * (b i * b i) := by
      rw [Rat.mul_assoc (a j), ← Rat.mul_assoc (b i), Rat.mul_comm (b i) (a j),
          Rat.mul_assoc (a j), ← Rat.mul_assoc (a j)]
    have h3 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
      rw [Rat.mul_assoc (a i), Rat.mul_comm (b j) (a j * b i),
          Rat.mul_assoc (a j), Rat.mul_comm (b i) (b j),
          ← Rat.mul_assoc (a j), Rat.mul_comm (a j * b j) (b i),
          ← Rat.mul_assoc (a i)]
    have h4 : (a j * b i) * (a i * b j) = (a i * b i) * (a j * b j) := by
      rw [Rat.mul_comm (a j * b i) (a i * b j), h3]
    rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, h1, h2, h3, h4]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_neg, Rat.sub_eq_add_neg, Rat.neg_add]
    rw [Rat.add_assoc ((a i * a i) * (b j * b j)),
        Rat.add_comm (-((a i * b i) * (a j * b j)))
          (-((a i * b i) * (a j * b j)) + (a j * a j) * (b i * b i)),
        Rat.add_assoc (-((a i * b i) * (a j * b j))),
        Rat.add_comm ((a j * a j) * (b i * b i)) (-((a i * b i) * (a j * b j))),
        ← Rat.add_assoc (-((a i * b i) * (a j * b j))),
        ← Rat.add_assoc ((a i * a i) * (b j * b j)),
        Rat.add_comm ((a i * a i) * (b j * b j))
          (-((a i * b i) * (a j * b j)) + -((a i * b i) * (a j * b j)))]
    rw [Rat.add_assoc, Rat.add_comm ((a i * a i) * (b j * b j)) ((a j * a j) * (b i * b i))]
    rw [Rat.add_comm (-((a i * b i) * (a j * b j)) + -((a i * b i) * (a j * b j)))]
  have hD_eq :
      finSum (fun i : Fin n =>
        finSum (fun j : Fin n => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      (A * B - S * S) * 2 := by
    have hinner : ∀ i : Fin n,
        finSum (fun j : Fin n => (a i * b j - a j * b i) * (a i * b j - a j * b i)) =
        ((a i * a i) * B + A * (b i * b i)) -
        ((a i * b i) * S + (a i * b i) * S) := by
      intro i
      calc
        finSum (fun j : Fin n => (a i * b j - a j * b i) * (a i * b j - a j * b i))
          = finSum (fun j : Fin n =>
              ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
              ((a i * b i) * (a j * b j) + (a i * b i) * (a j * b j))) :=
            finSum_congr (fun j => hterm i j)
        _ = finSum (fun j : Fin n => (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
            finSum (fun j : Fin n => (a i * b i) * (a j * b j) + (a i * b i) * (a j * b j)) :=
            finSum_sub _ _
        _ = (finSum (fun j : Fin n => (a i * a i) * (b j * b j)) +
             finSum (fun j : Fin n => (a j * a j) * (b i * b i))) -
            (finSum (fun j : Fin n => (a i * b i) * (a j * b j)) +
             finSum (fun j : Fin n => (a i * b i) * (a j * b j))) := by
            rw [finSum_add, finSum_add]
        _ = ((a i * a i) * B + A * (b i * b i)) -
            ((a i * b i) * S + (a i * b i) * S) := by
            rw [finSum_mul_left, finSum_mul_right, finSum_mul_left]
    calc
      finSum (fun i : Fin n =>
        finSum (fun j : Fin n => (a i * b j - a j * b i) * (a i * b j - a j * b i)))
        = finSum (fun i : Fin n =>
            ((a i * a i) * B + A * (b i * b i)) -
            ((a i * b i) * S + (a i * b i) * S)) := finSum_congr hinner
      _ = (finSum (fun i : Fin n => (a i * a i) * B) +
           finSum (fun i : Fin n => A * (b i * b i))) -
          (finSum (fun i : Fin n => (a i * b i) * S) +
           finSum (fun i : Fin n => (a i * b i) * S)) := by
          rw [finSum_sub, finSum_add, finSum_add]
      _ = (A * B + A * B) - (S * S + S * S) := by
          rw [finSum_mul_right, finSum_mul_left, finSum_mul_right]
      _ = (A * B - S * S) * 2 := by
          have htwo : (2 : Rat) = 1 + 1 := rat_natCast_add 1 1
          rw [htwo, Rat.mul_add, Rat.mul_one, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
              Rat.neg_add, Rat.add_assoc (A * B), Rat.add_comm (A * B) (-(S * S) + -(S * S)),
              Rat.add_assoc (-(S * S)), Rat.add_comm (-(S * S)) (A * B),
              ← Rat.add_assoc (A * B)]
  rw [hD_eq] at hD_nonneg
  have h0 : (0 : Rat) * 2 ≤ (A * B - S * S) * 2 := by
    rw [Rat.zero_mul]
    exact hD_nonneg
  have h2pos : (0 : Rat) < (2 : Rat) := by decide
  exact rat_le_of_sub_nonneg (rat_le_of_mul_le_mul_pos h2pos h0)

/-! ### Section 4: Part 1 — General Spectral and Coordinate Laws -/

private theorem adjMul_selfAdjoint {n d : Nat} (G : RegGraph n d) (u v : Fin n → Rat) :
    innerProd (adjMul G u) v = innerProd u (adjMul G v) := by
  dsimp only [innerProd, adjMul]
  calc
    finSum (fun i => finSum (fun j => if G.adj i j then u j else 0) * v i)
      = finSum (fun i => finSum (fun j => (if G.adj i j then u j else 0) * v i)) :=
        finSum_congr (fun i => (finSum_mul_right _ (v i)).symm)
    _ = finSum (fun j => finSum (fun i => (if G.adj i j then u j else 0) * v i)) :=
        finSum_swap _
    _ = finSum (fun j => finSum (fun i => u j * (if G.adj j i then v i else 0))) := by
        apply finSum_congr
        intro j
        apply finSum_congr
        intro i
        rw [G.symm i j]
        cases G.adj j i
        · simp [Rat.zero_mul, Rat.mul_zero]
        · rfl
    _ = finSum (fun j => u j * finSum (fun i => if G.adj j i then v i else 0)) :=
        finSum_congr (fun j => finSum_mul_left (u j) _)

private theorem adjMul_const_one {n d : Nat} (G : RegGraph n d) (i : Fin n) :
    adjMul G (fun _ => 1) i = (d : Rat) := by
  dsimp only [adjMul]
  rw [finSum_bool_eq_finCount (fun j => G.adj i j), G.deg_eq i]

private theorem eigval_sq_le_deg_sq {n d : Nat} (G : RegGraph n d) (lam : Rat)
    (v : Fin n → Rat) (hv : IsEigenvector G lam v) :
    lam * lam ≤ (d : Rat) * (d : Rat) := by
  rcases hv with ⟨⟨i0, hi0⟩, heig⟩
  have hpoint : ∀ i : Fin n,
      (lam * lam) * (v i * v i) ≤
      (d : Rat) * finSum (fun j => if G.adj i j then v j * v j else 0) := by
    intro i
    let a : Fin n → Rat := fun j => if G.adj i j then 1 else 0
    let b : Fin n → Rat := fun j => if G.adj i j then v j else 0
    have hcs := finSum_cauchy_schwarz a b
    have hab : finSum (fun j => a j * b j) = lam * v i := by
      calc
        finSum (fun j => a j * b j)
          = adjMul G v i := by
            dsimp only [adjMul, a, b]
            apply finSum_congr
            intro j
            cases G.adj i j
            · simp
            · simp
        _ = lam * v i := heig i
    have haa : finSum (fun j => a j * a j) = (d : Rat) := by
      calc
        finSum (fun j => a j * a j)
          = finSum (fun j => if G.adj i j then (1 : Rat) else 0) := by
            dsimp only [a]
            apply finSum_congr
            intro j
            cases G.adj i j
            · simp
            · simp
        _ = (d : Rat) := by rw [finSum_bool_eq_finCount, G.deg_eq i]
    have hbb : finSum (fun j => b j * b j) =
        finSum (fun j => if G.adj i j then v j * v j else 0) := by
      dsimp only [b]
      apply finSum_congr
      intro j
      cases G.adj i j
      · simp
      · rfl
    rw [hab, haa, hbb] at hcs
    have hlhs : (lam * v i) * (lam * v i) = (lam * lam) * (v i * v i) := by
      rw [Rat.mul_assoc lam, ← Rat.mul_assoc (v i), Rat.mul_comm (v i) lam,
          Rat.mul_assoc lam, ← Rat.mul_assoc lam]
    rw [hlhs] at hcs
    exact hcs
  have hsum : finSum (fun i => (lam * lam) * (v i * v i)) ≤
      finSum (fun i => (d : Rat) * finSum (fun j => if G.adj i j then v j * v j else 0)) :=
    finSum_le_finSum _ _ hpoint
  rw [finSum_mul_left (lam * lam), finSum_mul_left (d : Rat)] at hsum
  have hrhs : finSum (fun i => finSum (fun j => if G.adj i j then v j * v j else 0)) =
      (d : Rat) * normSq v := by
    calc
      finSum (fun i => finSum (fun j => if G.adj i j then v j * v j else 0))
        = finSum (fun j => finSum (fun i => if G.adj i j then v j * v j else 0)) :=
          finSum_swap _
      _ = finSum (fun j => finSum (fun i => (if G.adj j i then (1 : Rat) else 0) * (v j * v j))) := by
          apply finSum_congr
          intro j
          apply finSum_congr
          intro i
          rw [G.symm i j]
          cases G.adj j i
          · simp [Rat.zero_mul]
          · simp [Rat.one_mul]
      _ = finSum (fun j => (d : Rat) * (v j * v j)) := by
          apply finSum_congr
          intro j
          rw [finSum_mul_right, finSum_bool_eq_finCount, G.deg_eq j]
      _ = (d : Rat) * normSq v := finSum_mul_left (d : Rat) _
  rw [hrhs, ← Rat.mul_assoc (d : Rat)] at hsum
  have hnorm_pos : (0 : Rat) < normSq v :=
    finSum_pos_of_nonneg_of_exists_pos (fun i => v i * v i)
      (fun i => rat_sq_nonneg (v i)) ⟨i0, rat_sq_pos_of_ne_zero hi0⟩
  exact rat_le_of_mul_le_mul_pos hnorm_pos hsum

private theorem eigvec_zero_mean {n d : Nat} (G : RegGraph n d) (lam : Rat)
    (v : Fin n → Rat) (hv : IsEigenvector G lam v) (hne : lam ≠ (d : Rat)) :
    finSum v = 0 := by
  have h1 : innerProd (adjMul G v) (fun _ => 1) = lam * finSum v := by
    dsimp only [innerProd]
    calc
      finSum (fun i => adjMul G v i * 1)
        = finSum (fun i => lam * v i) := by
          apply finSum_congr
          intro i
          rw [Rat.mul_one, hv.2 i]
      _ = lam * finSum v := finSum_mul_left lam v
  have h2 : innerProd v (adjMul G (fun _ => 1)) = (d : Rat) * finSum v := by
    dsimp only [innerProd]
    calc
      finSum (fun i => v i * adjMul G (fun _ => 1) i)
        = finSum (fun i => (d : Rat) * v i) := by
          apply finSum_congr
          intro i
          rw [adjMul_const_one G i, Rat.mul_comm]
      _ = (d : Rat) * finSum v := finSum_mul_left (d : Rat) v
  have heq : lam * finSum v = (d : Rat) * finSum v := by
    rw [← h1, adjMul_selfAdjoint G v (fun _ => 1), h2]
  have hdiff : (lam - (d : Rat)) * finSum v = 0 := by
    rw [rat_sub_mul, heq, Rat.sub_eq_add_neg, Rat.add_neg_cancel]
  have hlam : lam - (d : Rat) ≠ 0 := by
    intro h0
    apply hne
    have hadd := congrArg (· + (d : Rat)) h0
    rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at hadd
    exact hadd
  exact rat_eq_zero_of_mul_eq_zero hdiff hlam

/-! ### Section 5: Part 2 — Universal Localization and Delocalization Bounds -/

private theorem finSum_exists_ge_avg : ∀ (m : Nat) (f : Fin (m + 1) → Rat),
    ∃ i : Fin (m + 1), finSum f ≤ ((m + 1 : Nat) : Rat) * f i
  | 0, f => ⟨⟨0, Nat.lt_succ_self 0⟩, by
      dsimp only [finSum]
      rw [Rat.zero_add]
      change f ⟨0, _⟩ ≤ (1 : Rat) * f ⟨0, _⟩
      rw [Rat.one_mul]
      exact Rat.le_refl⟩
  | m' + 1, f => by
    rcases finSum_exists_ge_avg m' (fun j : Fin (m' + 1) => f j.castSucc) with ⟨j0, hj0⟩
    let last : Fin (m' + 2) := ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩
    rcases Rat.le_total (a := f last) (b := f j0.castSucc) with hle | hle
    · refine ⟨j0.castSucc, ?_⟩
      dsimp only [finSum]
      have h1 := rat_add_le_add hj0 hle
      rw [rat_natCast_succ (m' + 1), Rat.add_mul, Rat.one_mul]
      exact h1
    · refine ⟨last, ?_⟩
      dsimp only [finSum]
      have hscale : ((m' + 1 : Nat) : Rat) * f j0.castSucc ≤ ((m' + 1 : Nat) : Rat) * f last := by
        have hdiff := rat_sub_nonneg_of_le hle
        have hmul := Rat.mul_nonneg (rat_natCast_nonneg (m' + 1)) hdiff
        rw [rat_mul_sub] at hmul
        exact rat_le_of_sub_nonneg hmul
      have h1 := rat_add_le_add (Rat.le_trans hj0 hscale) (Rat.le_refl (a := f last))
      rw [rat_natCast_succ (m' + 1), Rat.add_mul, Rat.one_mul]
      exact h1

private theorem zero_mean_delocal_floor {n : Nat} (v : Fin n → Rat) (hn : 1 ≤ n) :
    ∃ i : Fin n, normSq v ≤ (n : Rat) * (v i * v i) := by
  cases n with
  | zero => omega
  | succ m => exact finSum_exists_ge_avg m (fun i => v i * v i)

private theorem zero_mean_linf_ceiling {n : Nat} (v : Fin n → Rat)
    (hmean : finSum v = 0) (hn : 1 ≤ n) (i : Fin n) :
    (n : Rat) * (v i * v i) ≤ ((n - 1 : Nat) : Rat) * normSq v := by
  let a : Fin n → Rat := fun j => if j = i then 0 else 1
  let b : Fin n → Rat := fun j => if j = i then 0 else v j
  have hcs := finSum_cauchy_schwarz a b
  have hab : finSum (fun j => a j * b j) = -v i := by
    have h1 : finSum (fun j => a j * b j) = finSum (fun j => if j = i then (0 : Rat) else v j) := by
      dsimp only [a, b]
      apply finSum_congr
      intro j
      if hj : j = i then
        rw [if_pos hj, if_pos hj, Rat.zero_mul]
      else
        rw [if_neg hj, if_neg hj, Rat.one_mul]
    rw [h1]
    have hsplit := finSum_split_single v i
    rw [hmean] at hsplit
    have h2 := congrArg (-v i + ·) hsplit
    rw [Rat.add_zero, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h2
    exact h2.symm
  have haa : finSum (fun j => a j * a j) = ((n - 1 : Nat) : Rat) := by
    have h1 : finSum (fun j => a j * a j) = finSum (fun j => if j = i then (0 : Rat) else (1 : Rat)) := by
      dsimp only [a]
      apply finSum_congr
      intro j
      if hj : j = i then
        rw [if_pos hj, Rat.zero_mul]
      else
        rw [if_neg hj, Rat.one_mul]
    rw [h1]
    have hsplit := finSum_split_single (fun _ : Fin n => (1 : Rat)) i
    rw [finSum_const n 1, Rat.mul_one] at hsplit
    have hsub : ((n - 1 : Nat) : Rat) + 1 = (n : Rat) := by
      change ((n - 1 : Nat) : Rat) + ((1 : Nat) : Rat) = (n : Rat)
      rw [← rat_natCast_add (n - 1) 1]
      have : n - 1 + 1 = n := by omega
      rw [this]
    have h2 := congrArg (· + (-1 : Rat)) hsplit
    rw [Rat.add_comm (1 : Rat), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
    rw [← hsub, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
    exact h2.symm
  have hbb : finSum (fun j => b j * b j) = normSq v - v i * v i := by
    have h1 : finSum (fun j => b j * b j) =
        finSum (fun j => if j = i then (0 : Rat) else v j * v j) := by
      dsimp only [b]
      apply finSum_congr
      intro j
      if hj : j = i then
        rw [if_pos hj, if_pos hj, Rat.zero_mul]
      else
        rw [if_neg hj, if_neg hj]
    rw [h1]
    have hsplit := finSum_split_single (fun j => v j * v j) i
    have h2 := congrArg (· + -(v i * v i)) hsplit
    rw [Rat.add_comm (v i * v i), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
        ← Rat.sub_eq_add_neg] at h2
    exact h2.symm
  rw [hab, haa, hbb, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, rat_mul_sub] at hcs
  have hadd := (Rat.add_le_add_left (c := ((n - 1 : Nat) : Rat) * (v i * v i))).mpr hcs
  rw [Rat.sub_eq_add_neg, Rat.add_comm (((n - 1 : Nat) : Rat) * normSq v),
      ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add] at hadd
  have hlhs : ((n - 1 : Nat) : Rat) * (v i * v i) + v i * v i = (n : Rat) * (v i * v i) := by
    have hn1 : ((n - 1 : Nat) : Rat) + 1 = (n : Rat) := by
      change ((n - 1 : Nat) : Rat) + ((1 : Nat) : Rat) = (n : Rat)
      rw [← rat_natCast_add (n - 1) 1]
      have : n - 1 + 1 = n := by omega
      rw [this]
    rw [← hn1, Rat.add_mul, Rat.one_mul]
  rw [hlhs] at hadd
  exact hadd

private theorem ipr_lower_bound {n : Nat} (v : Fin n → Rat) :
    normSq v * normSq v ≤ (n : Rat) * fourthSum v := by
  have hcs := finSum_cauchy_schwarz (fun _ : Fin n => (1 : Rat)) (fun i => v i * v i)
  have h1 : finSum (fun i : Fin n => (1 : Rat) * (v i * v i)) = normSq v :=
    finSum_congr (fun i => Rat.one_mul _)
  have h2 : finSum (fun _ : Fin n => (1 : Rat) * (1 : Rat)) = (n : Rat) := by
    rw [finSum_congr (fun _ => Rat.one_mul (1 : Rat)), finSum_const n 1, Rat.mul_one]
  rw [h1, h2] at hcs
  exact hcs

/-! ### Section 6: Part 3 — Sharpness on Concrete `d`-Regular Families -/

private theorem completeRegGraph_eigvec (d : Nat) (v : Fin (d + 1) → Rat)
    (hne : ∃ i : Fin (d + 1), v i ≠ 0) (hmean : finSum v = 0) :
    IsEigenvector (completeRegGraph d) (-1) v := by
  refine ⟨hne, fun i => ?_⟩
  dsimp only [adjMul, completeRegGraph]
  have hfun : finSum (fun j : Fin (d + 1) => if decide (i.val ≠ j.val) then v j else 0) =
      finSum (fun j : Fin (d + 1) => if j = i then (0 : Rat) else v j) := by
    apply finSum_congr
    intro j
    if hj : j = i then
      have hv : i.val = j.val := congrArg Fin.val hj.symm
      simp [hj, hv]
    else
      have hv : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [hj, hv]
  rw [hfun]
  have hsplit := finSum_split_single v i
  rw [hmean] at hsplit
  have h2 := congrArg (-v i + ·) hsplit
  rw [Rat.add_zero, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h2
  rw [← h2, Rat.neg_mul, Rat.one_mul]

private def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

private theorem finSum_intCast {n : Nat} (f : Fin n → Int) :
    finSum (fun i => (f i : Rat)) = (finSumInt f : Rat) := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    dsimp only [finSum, finSumInt]
    rw [ih (fun i => f i.castSucc), Rat.intCast_add]

private theorem normSq_intCast {n : Nat} (f : Fin n → Int) :
    normSq (fun i => (f i : Rat)) = (finSumInt (fun i => f i * f i) : Rat) := by
  dsimp only [normSq]
  calc
    finSum (fun i => (f i : Rat) * (f i : Rat))
      = finSum (fun i => ((f i * f i : Int) : Rat)) :=
        finSum_congr (fun i => (Rat.intCast_mul (f i) (f i)).symm)
    _ = (finSumInt (fun i => f i * f i) : Rat) := finSum_intCast _

private theorem fourthSum_intCast {n : Nat} (f : Fin n → Int) :
    fourthSum (fun i => (f i : Rat)) =
    (finSumInt (fun i => (f i * f i) * (f i * f i)) : Rat) := by
  dsimp only [fourthSum]
  calc
    finSum (fun i => ((f i : Rat) * (f i : Rat)) * ((f i : Rat) * (f i : Rat)))
      = finSum (fun i => (((f i * f i) * (f i * f i) : Int) : Rat)) := by
        apply finSum_congr
        intro i
        rw [← Rat.intCast_mul (f i) (f i), ← Rat.intCast_mul (f i * f i) (f i * f i)]
    _ = (finSumInt (fun i => (f i * f i) * (f i * f i)) : Rat) := finSum_intCast _

private theorem k4_flat_sharp :
    ∃ v : Fin 4 → Rat,
      IsEigenvector (completeRegGraph 3) (-1) v ∧
      (4 : Rat) * fourthSum v = normSq v * normSq v := by
  let f : Fin 4 → Int := fun i => if i.val < 2 then 1 else -1
  let v : Fin 4 → Rat := fun i => (f i : Rat)
  have hne : ∃ i : Fin 4, v i ≠ 0 := ⟨⟨0, by decide⟩, by decide⟩
  have hmean : finSum v = 0 := by
    rw [finSum_intCast f]
    have h0 : finSumInt f = 0 := by decide
    rw [h0]
    rfl
  have hflat : (4 : Rat) * fourthSum v = normSq v * normSq v := by
    rw [fourthSum_intCast f, normSq_intCast f]
    change ((4 : Int) : Rat) * (finSumInt (fun i => (f i * f i) * (f i * f i)) : Rat) = _
    rw [← Rat.intCast_mul, ← Rat.intCast_mul]
    exact congrArg Int.cast (by decide :
      (4 : Int) * finSumInt (fun i => (f i * f i) * (f i * f i)) =
      finSumInt (fun i => f i * f i) * finSumInt (fun i => f i * f i))
  exact ⟨v, completeRegGraph_eigvec 3 v hne hmean, hflat⟩

private theorem k4_spiky_sharp :
    ∃ v : Fin 4 → Rat,
      IsEigenvector (completeRegGraph 3) (-1) v ∧
      (4 : Rat) * (v ⟨0, by decide⟩ * v ⟨0, by decide⟩) = (3 : Rat) * normSq v := by
  let f : Fin 4 → Int := fun i => if i.val = 0 then 3 else -1
  let v : Fin 4 → Rat := fun i => (f i : Rat)
  have hne : ∃ i : Fin 4, v i ≠ 0 := ⟨⟨0, by decide⟩, by decide⟩
  have hmean : finSum v = 0 := by
    rw [finSum_intCast f]
    have h0 : finSumInt f = 0 := by decide
    rw [h0]
    rfl
  have hspiky : (4 : Rat) * (v ⟨0, by decide⟩ * v ⟨0, by decide⟩) = (3 : Rat) * normSq v := by
    rw [normSq_intCast f]
    change ((4 : Int) : Rat) * ((f ⟨0, by decide⟩ : Rat) * (f ⟨0, by decide⟩ : Rat)) =
      ((3 : Int) : Rat) * (finSumInt (fun i => f i * f i) : Rat)
    rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_mul]
    let z : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
    exact congrArg Int.cast (by decide :
      (4 : Int) * (f z * f z) =
      (3 : Int) * finSumInt (fun i => f i * f i))
  exact ⟨v, completeRegGraph_eigvec 3 v hne hmean, hspiky⟩

private theorem cube3_flat_sharp :
    ∃ v : Fin 8 → Rat,
      IsEigenvector cube3Graph 1 v ∧
      finSum v = 0 ∧
      (8 : Rat) * fourthSum v = normSq v * normSq v := by
  let f : Fin 8 → Int := fun i => if i.val % 2 = 0 then 1 else -1
  let v : Fin 8 → Rat := fun i => (f i : Rat)
  have hne : ∃ i : Fin 8, v i ≠ 0 := ⟨⟨0, by decide⟩, by decide⟩
  have heig : ∀ i : Fin 8, adjMul cube3Graph v i = 1 * v i := by
    intro i
    dsimp only [adjMul]
    have hcast : finSum (fun j : Fin 8 => if cube3Graph.adj i j then v j else 0) =
        (finSumInt (fun j : Fin 8 => if cube3Graph.adj i j then f j else 0) : Rat) := by
      calc
        finSum (fun j : Fin 8 => if cube3Graph.adj i j then v j else 0)
          = finSum (fun j : Fin 8 => ((if cube3Graph.adj i j then f j else 0 : Int) : Rat)) := by
            apply finSum_congr
            intro j
            cases cube3Graph.adj i j <;> rfl
        _ = (finSumInt (fun j : Fin 8 => if cube3Graph.adj i j then f j else 0) : Rat) :=
            finSum_intCast _
    rw [hcast, Rat.one_mul]
    have hint : ∀ k : Fin 8, finSumInt (fun j : Fin 8 => if cube3Graph.adj k j then f j else 0) = f k := by
      decide
    exact congrArg Int.cast (hint i)
  have hmean : finSum v = 0 := by
    rw [finSum_intCast f]
    have h0 : finSumInt f = 0 := by decide
    rw [h0]
    rfl
  have hflat : (8 : Rat) * fourthSum v = normSq v * normSq v := by
    rw [fourthSum_intCast f, normSq_intCast f]
    change ((8 : Int) : Rat) * (finSumInt (fun i => (f i * f i) * (f i * f i)) : Rat) = _
    rw [← Rat.intCast_mul, ← Rat.intCast_mul]
    exact congrArg Int.cast (by decide :
      (8 : Int) * finSumInt (fun i => (f i * f i) * (f i * f i)) =
      finSumInt (fun i => f i * f i) * finSumInt (fun i => f i * f i))
  exact ⟨v, ⟨hne, heig⟩, hmean, hflat⟩

private theorem twoClique_flat_sharp (d : Nat) :
    ∃ v : Fin ((d + 1) + (d + 1)) → Rat,
      IsEigenvector (twoCliqueGraph d) (d : Rat) v ∧
      finSum v = 0 ∧
      ((((d + 1) + (d + 1) : Nat) : Rat)) * fourthSum v = normSq v * normSq v := by
  let v : Fin ((d + 1) + (d + 1)) → Rat := fun i => if i.val < d + 1 then 1 else -1
  have hne : ∃ i : Fin ((d + 1) + (d + 1)), v i ≠ 0 := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    have h0 : (0 : Nat) < d + 1 := Nat.zero_lt_succ d
    dsimp only [v]
    rw [if_pos h0]
    decide
  have heig : ∀ i : Fin ((d + 1) + (d + 1)), adjMul (twoCliqueGraph d) v i = (d : Rat) * v i := by
    intro i
    dsimp only [adjMul]
    rw [finSum_split_add (d + 1) (d + 1)]
    if hi : i.val < d + 1 then
      have hvi : v i = 1 := if_pos hi
      rw [hvi, Rat.mul_one]
      have hR : finSum (fun y : Fin (d + 1) =>
          if (twoCliqueGraph d).adj i ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩ then
            v ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩
          else 0) = 0 := by
        calc
          _ = finSum (fun _ : Fin (d + 1) => (0 : Rat)) := by
            apply finSum_congr
            intro y
            dsimp only [twoCliqueGraph]
            have hnot1 : ¬ (d + 1 + y.val < d + 1) := by omega
            have hnot2 : ¬ (d + 1 ≤ i.val) := by omega
            simp [hnot1, hnot2]
          _ = 0 := finSum_zero (d + 1)
      rw [hR, Rat.add_zero]
      let i0 : Fin (d + 1) := ⟨i.val, hi⟩
      have hL : finSum (fun x : Fin (d + 1) =>
          if (twoCliqueGraph d).adj i ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (d + 1) (d + 1))⟩ then
            v ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (d + 1) (d + 1))⟩
          else 0) = adjMul (completeRegGraph d) (fun _ => 1) i0 := by
        dsimp only [adjMul, twoCliqueGraph, completeRegGraph, v, i0]
        apply finSum_congr
        intro x
        have hx : x.val < d + 1 := x.isLt
        rw [if_pos hx]
        if hix : i.val = x.val then
          simp [hix]
        else
          simp [hix, hi, hx]
      rw [hL, adjMul_const_one (completeRegGraph d) i0]
    else
      have hvi : v i = -1 := if_neg hi
      rw [hvi, Rat.mul_neg, Rat.mul_one]
      have hge : d + 1 ≤ i.val := by omega
      have hL : finSum (fun x : Fin (d + 1) =>
          if (twoCliqueGraph d).adj i ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (d + 1) (d + 1))⟩ then
            v ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (d + 1) (d + 1))⟩
          else 0) = 0 := by
        calc
          _ = finSum (fun _ : Fin (d + 1) => (0 : Rat)) := by
            apply finSum_congr
            intro x
            dsimp only [twoCliqueGraph]
            have hnotx : ¬ (d + 1 ≤ x.val) := by have := x.isLt; omega
            simp [hi, hnotx]
          _ = 0 := finSum_zero (d + 1)
      rw [hL, Rat.zero_add]
      let i1 : Fin (d + 1) := ⟨i.val - (d + 1), by have := i.isLt; omega⟩
      have hR : finSum (fun y : Fin (d + 1) =>
          if (twoCliqueGraph d).adj i ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩ then
            v ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩
          else 0) = -adjMul (completeRegGraph d) (fun _ => 1) i1 := by
        calc
          _ = finSum (fun y : Fin (d + 1) =>
              (-1 : Rat) * (if (completeRegGraph d).adj i1 y then (1 : Rat) else 0)) := by
            dsimp only [twoCliqueGraph, completeRegGraph, v, i1]
            apply finSum_congr
            intro y
            have hy_not : ¬ (d + 1 + y.val < d + 1) := by omega
            have hy_ge : d + 1 ≤ d + 1 + y.val := by omega
            rw [if_neg hy_not]
            if hiy : i.val - (d + 1) = y.val then
              have hval : i.val = d + 1 + y.val := by omega
              simp [hval, Rat.mul_zero]
            else
              have hval : i.val ≠ d + 1 + y.val := by omega
              simp [hiy, hval, hge, hy_ge, Rat.mul_one]
          _ = (-1 : Rat) * adjMul (completeRegGraph d) (fun _ => 1) i1 :=
            finSum_mul_left (-1) _
          _ = -adjMul (completeRegGraph d) (fun _ => 1) i1 := by
            rw [Rat.neg_mul, Rat.one_mul]
      rw [hR, adjMul_const_one (completeRegGraph d) i1]
  have hmean : finSum v = 0 := by
    rw [finSum_split_add (d + 1) (d + 1) v]
    have hL : finSum (fun x : Fin (d + 1) =>
        v ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (d + 1) (d + 1))⟩) = ((d + 1 : Nat) : Rat) := by
      calc
        _ = finSum (fun _ : Fin (d + 1) => (1 : Rat)) :=
          finSum_congr (fun x => if_pos x.isLt)
        _ = ((d + 1 : Nat) : Rat) := by rw [finSum_const, Rat.mul_one]
    have hR : finSum (fun y : Fin (d + 1) =>
        v ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩) = -((d + 1 : Nat) : Rat) := by
      calc
        _ = finSum (fun _ : Fin (d + 1) => (-1 : Rat)) :=
          finSum_congr (fun y => by dsimp only [v]; exact if_neg (by omega))
        _ = -((d + 1 : Nat) : Rat) := by
          rw [finSum_const, Rat.mul_neg, Rat.mul_one]
    rw [hL, hR, Rat.add_neg_cancel]
  have hsq : ∀ i : Fin ((d + 1) + (d + 1)), v i * v i = 1 := by
    intro i
    dsimp only [v]
    if hi : i.val < d + 1 then
      rw [if_pos hi, Rat.one_mul]
    else
      rw [if_neg hi, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
  have hnorm : normSq v = (((d + 1) + (d + 1) : Nat) : Rat) := by
    dsimp only [normSq]
    rw [finSum_congr hsq, finSum_const, Rat.mul_one]
  have hfourth : fourthSum v = (((d + 1) + (d + 1) : Nat) : Rat) := by
    dsimp only [fourthSum]
    rw [finSum_congr (fun i => by rw [hsq i, Rat.one_mul]), finSum_const, Rat.mul_one]
  exact ⟨v, ⟨hne, heig⟩, hmean, by rw [hnorm, hfourth]⟩

private theorem twoClique_localized_sharp (d : Nat) (hd : 3 ≤ d) :
    ∃ v : Fin ((d + 1) + (d + 1)) → Rat,
      IsEigenvector (twoCliqueGraph d) (-1) v ∧
      normSq v = 2 ∧
      fourthSum v = 2 := by
  let v : Fin ((d + 1) + (d + 1)) → Rat :=
    fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0
  have hne : ∃ i : Fin ((d + 1) + (d + 1)), v i ≠ 0 := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    dsimp only [v]
    rw [if_pos rfl]
    decide
  let v0 : Fin (d + 1) → Rat := fun x => if x.val = 0 then 1 else if x.val = 1 then -1 else 0
  have hv0_sum : ∀ (m : Nat), 2 ≤ m →
      finSum (fun x : Fin m => if x.val = 0 then (1 : Rat) else if x.val = 1 then -1 else 0) = 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m' ih =>
      dsimp only [finSum]
      if hm2 : m' = 1 then
        subst hm2
        dsimp only [finSum]
        simp [Rat.zero_add, Rat.add_neg_cancel]
      else
        have hgt : 2 ≤ m' := by omega
        have hlast : (if m' = 0 then (1 : Rat) else if m' = 1 then -1 else 0) = 0 := by
          rw [if_neg (by omega), if_neg (by omega)]
        rw [hlast, Rat.add_zero]
        exact ih hgt
  have hv0_sq : ∀ (m : Nat), 2 ≤ m →
      finSum (fun x : Fin m =>
        let c : Rat := if x.val = 0 then 1 else if x.val = 1 then -1 else 0
        c * c) = 2 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m' ih =>
      dsimp only [finSum]
      if hm2 : m' = 1 then
        subst hm2
        have hneg1 : (-1 : Rat) * (-1 : Rat) = 1 := by
          rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
        dsimp only [finSum]
        simp [Rat.zero_add, hneg1]
        exact (rat_natCast_add 1 1).symm
      else
        have hgt : 2 ≤ m' := by omega
        have hlast : (let c : Rat := if m' = 0 then 1 else if m' = 1 then -1 else 0; c * c) = 0 := by
          dsimp only
          rw [if_neg (by omega), if_neg (by omega), Rat.zero_mul]
        rw [hlast, Rat.add_zero]
        exact ih hgt
  have hv0_fourth : ∀ (m : Nat), 2 ≤ m →
      finSum (fun x : Fin m =>
        let c : Rat := if x.val = 0 then 1 else if x.val = 1 then -1 else 0
        (c * c) * (c * c)) = 2 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m' ih =>
      dsimp only [finSum]
      if hm2 : m' = 1 then
        subst hm2
        have hneg1 : (-1 : Rat) * (-1 : Rat) = 1 := by
          rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
        dsimp only [finSum]
        simp [Rat.zero_add, hneg1]
        exact (rat_natCast_add 1 1).symm
      else
        have hgt : 2 ≤ m' := by omega
        have hlast : (let c : Rat := if m' = 0 then 1 else if m' = 1 then -1 else 0
            (c * c) * (c * c)) = 0 := by
          dsimp only
          rw [if_neg (by omega), if_neg (by omega), Rat.zero_mul, Rat.zero_mul]
        rw [hlast, Rat.add_zero]
        exact ih hgt
  have hv0_eig : IsEigenvector (completeRegGraph d) (-1) v0 :=
    completeRegGraph_eigvec d v0 ⟨⟨0, by omega⟩, by dsimp only [v0]; rw [if_pos rfl]; decide⟩
      (hv0_sum (d + 1) (by omega))
  have heig : ∀ i : Fin ((d + 1) + (d + 1)), adjMul (twoCliqueGraph d) v i = (-1) * v i := by
    intro i
    dsimp only [adjMul]
    rw [finSum_split_add (d + 1) (d + 1)]
    have hRzero : finSum (fun y : Fin (d + 1) =>
        if (twoCliqueGraph d).adj i ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩ then
          v ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩
        else 0) = 0 := by
      calc
        _ = finSum (fun _ : Fin (d + 1) => (0 : Rat)) := by
          apply finSum_congr
          intro y
          dsimp only [v]
          have h0 : d + 1 + y.val ≠ 0 := by omega
          have h1 : d + 1 + y.val ≠ 1 := by omega
          rw [if_neg h0, if_neg h1]
          cases (twoCliqueGraph d).adj i ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩ <;> rfl
        _ = 0 := finSum_zero (d + 1)
    rw [hRzero, Rat.add_zero]
    if hi : i.val < d + 1 then
      let i0 : Fin (d + 1) := ⟨i.val, hi⟩
      have hL : finSum (fun x : Fin (d + 1) =>
          if (twoCliqueGraph d).adj i ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (d + 1) (d + 1))⟩ then
            v ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (d + 1) (d + 1))⟩
          else 0) = adjMul (completeRegGraph d) v0 i0 := by
        dsimp only [adjMul, twoCliqueGraph, completeRegGraph, v, v0, i0]
        apply finSum_congr
        intro x
        have hx : x.val < d + 1 := x.isLt
        if hix : i.val = x.val then
          simp [hix]
        else
          simp [hix, hi, hx]
      rw [hL, hv0_eig.2 i0]
    else
      have hL : finSum (fun x : Fin (d + 1) =>
          if (twoCliqueGraph d).adj i ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (d + 1) (d + 1))⟩ then
            v ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (d + 1) (d + 1))⟩
          else 0) = 0 := by
        calc
          _ = finSum (fun _ : Fin (d + 1) => (0 : Rat)) := by
            apply finSum_congr
            intro x
            dsimp only [twoCliqueGraph]
            have hnotx : ¬ (d + 1 ≤ x.val) := by have := x.isLt; omega
            simp [hi, hnotx]
          _ = 0 := finSum_zero (d + 1)
      have hvi : v i = 0 := by
        dsimp only [v]
        rw [if_neg (by omega), if_neg (by omega)]
      rw [hL, hvi, Rat.mul_zero]
  have hnorm : normSq v = 2 := by
    dsimp only [normSq]
    rw [finSum_split_add (d + 1) (d + 1)]
    have hR : finSum (fun y : Fin (d + 1) =>
        v ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩ *
        v ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩) = 0 := by
      calc
        _ = finSum (fun _ : Fin (d + 1) => (0 : Rat)) := by
          apply finSum_congr
          intro y
          dsimp only [v]
          rw [if_neg (by omega), if_neg (by omega), Rat.zero_mul]
        _ = 0 := finSum_zero (d + 1)
    rw [hR, Rat.add_zero]
    exact hv0_sq (d + 1) (by omega)
  have hfourth : fourthSum v = 2 := by
    dsimp only [fourthSum]
    rw [finSum_split_add (d + 1) (d + 1)]
    have hR : finSum (fun y : Fin (d + 1) =>
        (v ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩ *
         v ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩) *
        (v ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩ *
         v ⟨d + 1 + y.val, Nat.add_lt_add_left y.isLt (d + 1)⟩)) = 0 := by
      calc
        _ = finSum (fun _ : Fin (d + 1) => (0 : Rat)) := by
          apply finSum_congr
          intro y
          dsimp only [v]
          rw [if_neg (by omega), if_neg (by omega), Rat.zero_mul, Rat.zero_mul]
        _ = 0 := finSum_zero (d + 1)
    rw [hR, Rat.add_zero]
    exact hv0_fourth (d + 1) (by omega)
  exact ⟨v, ⟨hne, heig⟩, hnorm, hfourth⟩

end OMA.P_mo_104870

theorem OMA.solution : type_of% @OMA.S_mo_104870.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n d G
    exact ⟨OMA.P_mo_104870.adjMul_selfAdjoint G,
           OMA.P_mo_104870.adjMul_const_one G,
           OMA.P_mo_104870.eigval_sq_le_deg_sq G,
           OMA.P_mo_104870.eigvec_zero_mean G⟩
  · intro n v hmean
    exact ⟨OMA.P_mo_104870.zero_mean_delocal_floor v,
           OMA.P_mo_104870.zero_mean_linf_ceiling v hmean,
           OMA.P_mo_104870.ipr_lower_bound v⟩
  · refine ⟨OMA.P_mo_104870.completeRegGraph_eigvec,
            OMA.P_mo_104870.k4_flat_sharp,
            OMA.P_mo_104870.k4_spiky_sharp,
            OMA.P_mo_104870.cube3_flat_sharp, ?_⟩
    intro d hd
    exact ⟨OMA.P_mo_104870.twoClique_flat_sharp d,
           OMA.P_mo_104870.twoClique_localized_sharp d hd⟩
