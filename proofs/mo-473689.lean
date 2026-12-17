import OMAStatements.S_mo_473689

open OMA.S_mo_473689

namespace OMA.P_mo_473689

/-! ## Section 1: Finite Sums and Polynomial Ring `Poly3` -/

private theorem sumNat_congr {n : Nat} {F G : Nat → Rat}
    (h : ∀ i, i ≤ n → F i = G i) : sumNat n F = sumNat n G := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _)]

private theorem sumNat_zero (n : Nat) : sumNat n (fun _ => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih, Rat.add_zero]

private theorem sumNat_add (n : Nat) (F G : Nat → Rat) :
    sumNat n (fun i => F i + G i) = sumNat n F + sumNat n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, ih]
    rw [Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc, Rat.add_comm (sumNat n G), Rat.add_assoc]

private theorem sumNat_mul_left (n : Nat) (c : Rat) (F : Nat → Rat) :
    sumNat n (fun i => c * F i) = c * sumNat n F := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih, Rat.mul_add]

private theorem sumNat_mul_right (n : Nat) (F : Nat → Rat) (c : Rat) :
    sumNat n (fun i => F i * c) = sumNat n F * c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih, Rat.add_mul]

private theorem sumNat_comm (n m : Nat) (F : Nat → Nat → Rat) :
    sumNat n (fun i => sumNat m (fun j => F i j)) =
    sumNat m (fun j => sumNat n (fun i => F i j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, ih]
    rw [← sumNat_add]

private theorem sumNat_shift (n : Nat) (F : Nat → Rat) :
    sumNat (n + 1) F = F 0 + sumNat n (fun i => F (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumNat (n + 1) F + F (n + 2) = F 0 + (sumNat n (fun i => F (i + 1)) + F (n + 2))
    rw [ih, Rat.add_assoc]

private theorem sumNat_rev (n : Nat) (F : Nat → Rat) :
    sumNat n (fun i => F (n - i)) = sumNat n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_shift]
    have h1 : n + 1 - 0 = n + 1 := Nat.sub_zero (n + 1)
    rw [h1, Rat.add_comm]
    simp only [sumNat]
    congr 1
    have h2 : sumNat n (fun i => F (n + 1 - (i + 1))) = sumNat n (fun i => F (n - i)) :=
      sumNat_congr fun i _ => by rw [Nat.succ_sub_succ]
    rw [h2, ih]

private theorem sumNat_triangle (n : Nat) (F : Nat → Nat → Rat) :
    sumNat n (fun a => sumNat (n - a) (fun b => F a b)) =
    sumNat n (fun c => sumNat c (fun a => F a (c - a))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hL : sumNat (n + 1) (fun a => sumNat (n + 1 - a) (fun b => F a b)) =
        sumNat n (fun a => sumNat (n - a) (fun b => F a b) + F a (n + 1 - a)) + F (n + 1) 0 := by
      simp only [sumNat, Nat.sub_self]
      congr 1
      apply sumNat_congr
      intro a ha
      have hsub : n + 1 - a = (n - a) + 1 := by omega
      rw [hsub]
      simp only [sumNat]
    rw [hL, sumNat_add, ih]
    simp only [sumNat, Nat.sub_self, Rat.add_assoc]

private theorem sumNat_single_zero (n : Nat) (F : Nat → Rat)
    (h : ∀ i, i ≠ 0 → F i = 0) : sumNat n F = F 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, ih, h (n + 1) (Nat.succ_ne_zero n), Rat.add_zero]

private theorem sumNat_single_at (n k : Nat) (hk : k ≤ n) (F : Nat → Rat)
    (h : ∀ i, i ≠ k → F i = 0) : sumNat n F = F k := by
  induction n with
  | zero =>
    have : k = 0 := Nat.le_zero.mp hk
    subst this; rfl
  | succ n ih =>
    simp only [sumNat]
    by_cases hkn : k = n + 1
    · subst hkn
      have hz : sumNat n F = 0 := by
        rw [sumNat_congr (G := fun _ => 0) (fun i _ => h i (by omega)), sumNat_zero]
      rw [hz, Rat.zero_add]
    · have hk' : k ≤ n := by omega
      rw [ih hk', h (n + 1) (by omega), Rat.add_zero]

private theorem rat_sub_eq (a b : Rat) : a - b = a + (-b) :=
  Rat.sub_eq_add_neg a b

private theorem rat_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [rat_sub_eq, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem rat_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [rat_sub_eq, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_sub_self (a : Rat) : a - a = 0 := by
  rw [rat_sub_eq, Rat.add_neg_cancel]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [rat_sub_eq, rat_sub_eq, Rat.mul_add, Rat.mul_neg]

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [rat_sub_eq, rat_sub_eq, Rat.add_mul, Rat.neg_mul]

private theorem rat_mul_eq_zero_left {a x : Rat} (ha : a ≠ 0) (h : a * x = 0) : x = 0 := by
  have h1 : a⁻¹ * (a * x) = a⁻¹ * 0 := congrArg (fun t => a⁻¹ * t) h
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1
  exact h1

private theorem rat_two_div_two : (2 : Rat) / 2 = 1 := by
  rw [Rat.div_def]
  exact Rat.mul_inv_cancel 2 (by decide)

private theorem rat_neg_two_div_two : (-2 : Rat) / 2 = -1 := by
  have h : (-2 : Rat) = -(2 : Rat) := rfl
  rw [h, Rat.div_def, Rat.neg_mul, Rat.mul_inv_cancel 2 (by decide)]

private theorem rat_half_add_half (x : Rat) : x / 2 + x / 2 = x := by
  have h2 : (2 : Rat) = 1 + 1 := Rat.intCast_add 1 1
  rw [Rat.div_def, ← Rat.add_mul]
  have hxx : x + x = x * 2 := by rw [h2, Rat.mul_add, Rat.mul_one]
  rw [hxx, Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]

private theorem polyAdd_comm (f g : Poly3) : polyAdd f g = polyAdd g f := by
  funext i j k; exact Rat.add_comm _ _

private theorem polyAdd_assoc (f g h : Poly3) :
    polyAdd (polyAdd f g) h = polyAdd f (polyAdd g h) := by
  funext i j k; exact Rat.add_assoc _ _ _

private theorem polyAdd_zero (f : Poly3) : polyAdd f polyZero = f := by
  funext i j k; exact Rat.add_zero _

private theorem polyZero_add (f : Poly3) : polyAdd polyZero f = f := by
  funext i j k; exact Rat.zero_add _

private theorem polySub_self (f : Poly3) : polySub f f = polyZero := by
  funext i j k; exact rat_sub_self _

private theorem polyAdd_sub_cancel (f g : Poly3) : polySub (polyAdd f g) g = f := by
  funext i j k; exact rat_add_sub_cancel _ _

private theorem polySub_add_cancel (f g : Poly3) : polyAdd (polySub f g) g = f := by
  funext i j k; exact rat_sub_add_cancel _ _

private theorem polySmul_zero (c : Rat) : polySmul c polyZero = polyZero := by
  funext i j k; exact Rat.mul_zero c

private theorem polySmul_one (f : Poly3) : polySmul 1 f = f := by
  funext i j k; exact Rat.one_mul _

private theorem polySmul_add (c : Rat) (f g : Poly3) :
    polySmul c (polyAdd f g) = polyAdd (polySmul c f) (polySmul c g) := by
  funext i j k; exact Rat.mul_add _ _ _

private theorem polySmul_smul (a b : Rat) (f : Poly3) :
    polySmul a (polySmul b f) = polySmul (a * b) f := by
  funext i j k; exact (Rat.mul_assoc _ _ _).symm

private theorem polyMul_zero (f : Poly3) : polyMul f polyZero = polyZero := by
  funext i j k
  simp only [polyMul, polyZero, Rat.mul_zero]
  rw [sumNat_congr (G := fun _ => 0) (fun _ _ => by
    rw [sumNat_congr (G := fun _ => 0) (fun _ _ => sumNat_zero k), sumNat_zero j]), sumNat_zero i]

private theorem polyZero_mul (f : Poly3) : polyMul polyZero f = polyZero := by
  funext i j k
  simp only [polyMul, polyZero, Rat.zero_mul]
  rw [sumNat_congr (G := fun _ => 0) (fun _ _ => by
    rw [sumNat_congr (G := fun _ => 0) (fun _ _ => sumNat_zero k), sumNat_zero j]), sumNat_zero i]

private theorem polyMul_comm (f g : Poly3) : polyMul f g = polyMul g f := by
  funext i j k
  simp only [polyMul]
  rw [← sumNat_rev i]
  apply sumNat_congr; intro a ha
  rw [← sumNat_rev j]
  apply sumNat_congr; intro b hb
  rw [← sumNat_rev k]
  apply sumNat_congr; intro c hc
  rw [Nat.sub_sub_self ha, Nat.sub_sub_self hb, Nat.sub_sub_self hc, Rat.mul_comm]

private theorem polyMul_add (f g h : Poly3) :
    polyMul f (polyAdd g h) = polyAdd (polyMul f g) (polyMul f h) := by
  funext i j k
  simp only [polyMul, polyAdd]
  have h1 : ∀ a b, sumNat k (fun c => f a b c * (g (i - a) (j - b) (k - c) + h (i - a) (j - b) (k - c))) =
      sumNat k (fun c => f a b c * g (i - a) (j - b) (k - c)) +
      sumNat k (fun c => f a b c * h (i - a) (j - b) (k - c)) := by
    intro a b
    rw [sumNat_congr (fun c _ => Rat.mul_add _ _ _), sumNat_add]
  have h2 : ∀ a, sumNat j (fun b => sumNat k (fun c => f a b c * (g (i - a) (j - b) (k - c) + h (i - a) (j - b) (k - c)))) =
      sumNat j (fun b => sumNat k (fun c => f a b c * g (i - a) (j - b) (k - c))) +
      sumNat j (fun b => sumNat k (fun c => f a b c * h (i - a) (j - b) (k - c))) := by
    intro a
    rw [sumNat_congr (fun b _ => h1 a b), sumNat_add]
  rw [sumNat_congr (fun a _ => h2 a), sumNat_add]

private theorem polyAdd_mul (f g h : Poly3) :
    polyMul (polyAdd f g) h = polyAdd (polyMul f h) (polyMul g h) := by
  rw [polyMul_comm, polyMul_add, polyMul_comm h f, polyMul_comm h g]

private theorem polyMul_sub (f g h : Poly3) :
    polyMul f (polySub g h) = polySub (polyMul f g) (polyMul f h) := by
  have h1 : polyAdd (polyMul f (polySub g h)) (polyMul f h) = polyMul f g := by
    rw [← polyMul_add, polySub_add_cancel]
  rw [← h1, polyAdd_sub_cancel]

private theorem polySub_mul (f g h : Poly3) :
    polyMul (polySub f g) h = polySub (polyMul f h) (polyMul g h) := by
  rw [polyMul_comm, polyMul_sub, polyMul_comm h f, polyMul_comm h g]

private theorem polySmul_mul_left (c : Rat) (f g : Poly3) :
    polyMul (polySmul c f) g = polySmul c (polyMul f g) := by
  funext i j k
  simp only [polyMul, polySmul]
  rw [← sumNat_mul_left]
  apply sumNat_congr; intro a _
  rw [← sumNat_mul_left]
  apply sumNat_congr; intro b _
  rw [← sumNat_mul_left]
  apply sumNat_congr; intro d _
  exact Rat.mul_assoc _ _ _

private theorem polySmul_mul_right (c : Rat) (f g : Poly3) :
    polyMul f (polySmul c g) = polySmul c (polyMul f g) := by
  rw [polyMul_comm, polySmul_mul_left, polyMul_comm]

private theorem polyConst_mul (c : Rat) (f : Poly3) :
    polyMul (polyConst c) f = polySmul c f := by
  funext i j k
  simp only [polyMul, polyConst, polySmul]
  rw [sumNat_single_zero i]
  · rw [sumNat_single_zero j]
    · rw [sumNat_single_zero k]
      · simp
      · intro d hd; simp [hd, Rat.zero_mul]
    · intro b hb
      rw [sumNat_congr (G := fun _ => 0) (fun d _ => by simp [hb, Rat.zero_mul]), sumNat_zero]
  · intro a ha
    rw [sumNat_congr (G := fun _ => 0) (fun b _ => by
      rw [sumNat_congr (G := fun _ => 0) (fun d _ => by simp [ha, Rat.zero_mul]), sumNat_zero]), sumNat_zero]

private theorem polyMul_const (f : Poly3) (c : Rat) :
    polyMul f (polyConst c) = polySmul c f := by
  rw [polyMul_comm, polyConst_mul]

private theorem polyMul_assoc (f g h : Poly3) :
    polyMul (polyMul f g) h = polyMul f (polyMul g h) := by
  funext i j k
  simp only [polyMul]
  have stepRHS :
      sumNat i (fun a => sumNat j (fun b => sumNat k (fun c =>
        f a b c * sumNat (i - a) (fun a' => sumNat (j - b) (fun b' => sumNat (k - c) (fun c' =>
          g a' b' c' * h (i - a - a') (j - b - b') (k - c - c'))))))) =
      sumNat i (fun a => sumNat (i - a) (fun a' =>
        sumNat j (fun b => sumNat (j - b) (fun b' =>
          sumNat k (fun c => sumNat (k - c) (fun c' =>
            f a b c * (g a' b' c' * h (i - a - a') (j - b - b') (k - c - c')))))))) := by
    apply sumNat_congr; intro a _
    have hpull : ∀ b c,
        f a b c * sumNat (i - a) (fun a' => sumNat (j - b) (fun b' => sumNat (k - c) (fun c' =>
          g a' b' c' * h (i - a - a') (j - b - b') (k - c - c')))) =
        sumNat (i - a) (fun a' => sumNat (j - b) (fun b' => sumNat (k - c) (fun c' =>
          f a b c * (g a' b' c' * h (i - a - a') (j - b - b') (k - c - c'))))) := by
      intro b c
      rw [← sumNat_mul_left]
      apply sumNat_congr; intro a' _
      rw [← sumNat_mul_left]
      apply sumNat_congr; intro b' _
      rw [← sumNat_mul_left]
    rw [sumNat_congr (fun b _ => by
      rw [sumNat_congr (fun c _ => hpull b c), sumNat_comm k (i - a)])]
    rw [sumNat_comm j (i - a)]
    apply sumNat_congr; intro a' _
    apply sumNat_congr; intro b _
    rw [sumNat_comm k (j - b)]
  have stepLHS :
      sumNat i (fun s => sumNat j (fun t => sumNat k (fun u =>
        (sumNat s (fun a => sumNat t (fun b => sumNat u (fun c =>
          f a b c * g (s - a) (t - b) (u - c))))) * h (i - s) (j - t) (k - u)))) =
      sumNat i (fun s => sumNat s (fun a =>
        sumNat j (fun t => sumNat t (fun b =>
          sumNat k (fun u => sumNat u (fun c =>
            (f a b c * g (s - a) (t - b) (u - c)) * h (i - s) (j - t) (k - u))))))) := by
    apply sumNat_congr; intro s _
    have hpull : ∀ t u,
        (sumNat s (fun a => sumNat t (fun b => sumNat u (fun c =>
          f a b c * g (s - a) (t - b) (u - c))))) * h (i - s) (j - t) (k - u) =
        sumNat s (fun a => sumNat t (fun b => sumNat u (fun c =>
          (f a b c * g (s - a) (t - b) (u - c)) * h (i - s) (j - t) (k - u)))) := by
      intro t u
      rw [← sumNat_mul_right]
      apply sumNat_congr; intro a _
      rw [← sumNat_mul_right]
      apply sumNat_congr; intro b _
      rw [← sumNat_mul_right]
    rw [sumNat_congr (fun t _ => by
      rw [sumNat_congr (fun u _ => hpull t u), sumNat_comm k s])]
    rw [sumNat_comm j s]
    apply sumNat_congr; intro a _
    apply sumNat_congr; intro t _
    rw [sumNat_comm k t]
  rw [stepLHS, stepRHS]
  rw [sumNat_triangle i]
  apply sumNat_congr; intro s hs
  apply sumNat_congr; intro a ha
  rw [sumNat_triangle j]
  apply sumNat_congr; intro t ht
  apply sumNat_congr; intro b hb
  rw [sumNat_triangle k]
  apply sumNat_congr; intro u hu
  apply sumNat_congr; intro c hc
  have h1 : i - a - (s - a) = i - s := by omega
  have h2 : j - b - (t - b) = j - t := by omega
  have h3 : k - c - (u - c) = k - u := by omega
  rw [h1, h2, h3, Rat.mul_assoc]

private theorem polyEps_zero : polyEps polyZero = 0 := rfl

private theorem polyEps_const (c : Rat) : polyEps (polyConst c) = c := by
  simp [polyEps, polyConst]

private theorem polyEps_var (r : Fin 3) : polyEps (polyVar r) = 0 := by
  match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem polyEps_add (f g : Poly3) :
    polyEps (polyAdd f g) = polyEps f + polyEps g := rfl

private theorem polyEps_sub (f g : Poly3) :
    polyEps (polySub f g) = polyEps f - polyEps g := rfl

private theorem polyEps_smul (c : Rat) (f : Poly3) :
    polyEps (polySmul c f) = c * polyEps f := rfl

private theorem polyEps_mul (f g : Poly3) :
    polyEps (polyMul f g) = polyEps f * polyEps g := rfl

private theorem isPoly_zero : IsPoly polyZero := ⟨0, fun _ _ _ _ => rfl⟩

private theorem isPoly_const (c : Rat) : IsPoly (polyConst c) :=
  ⟨0, fun i j k h => by
    have : ¬(i = 0 ∧ j = 0 ∧ k = 0) := by omega
    simp [polyConst, this]⟩

private theorem isPoly_var (r : Fin 3) : IsPoly (polyVar r) :=
  ⟨1, fun i j k h => by
    match r with
    | ⟨0, _⟩ => simp [polyVar]; omega
    | ⟨1, _⟩ => simp [polyVar]; omega
    | ⟨2, _⟩ => simp [polyVar]; omega⟩

private theorem isPoly_add {f g : Poly3} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (polyAdd f g) := by
  rcases hf with ⟨df, hdf⟩
  rcases hg with ⟨dg, hdg⟩
  refine ⟨df + dg, fun i j k h => ?_⟩
  simp only [polyAdd]
  rw [hdf i j k (by omega), hdg i j k (by omega), Rat.add_zero]

private theorem isPoly_sub {f g : Poly3} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (polySub f g) := by
  rcases hf with ⟨df, hdf⟩
  rcases hg with ⟨dg, hdg⟩
  refine ⟨df + dg, fun i j k h => ?_⟩
  simp only [polySub]
  rw [hdf i j k (by omega), hdg i j k (by omega), rat_sub_self]

private theorem isPoly_smul (c : Rat) {f : Poly3} (hf : IsPoly f) :
    IsPoly (polySmul c f) := by
  rcases hf with ⟨df, hdf⟩
  refine ⟨df, fun i j k h => ?_⟩
  simp only [polySmul, hdf i j k h, Rat.mul_zero]

private theorem isPoly_mul {f g : Poly3} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (polyMul f g) := by
  rcases hf with ⟨df, hdf⟩
  rcases hg with ⟨dg, hdg⟩
  refine ⟨df + dg, fun i j k h => ?_⟩
  simp only [polyMul]
  have hterm : ∀ a b c, a ≤ i → b ≤ j → c ≤ k →
      f a b c * g (i - a) (j - b) (k - c) = 0 := by
    intro a b c ha hb hc
    by_cases h1 : a + b + c > df
    · rw [hdf a b c h1, Rat.zero_mul]
    · have h2 : (i - a) + (j - b) + (k - c) > dg := by omega
      rw [hdg _ _ _ h2, Rat.mul_zero]
  rw [sumNat_congr (G := fun _ => 0) (fun a ha => by
    rw [sumNat_congr (G := fun _ => 0) (fun b hb => by
      rw [sumNat_congr (G := fun _ => 0) (fun c hc => hterm a b c ha hb hc), sumNat_zero]), sumNat_zero]),
    sumNat_zero]

/-! ## Section 2: `sumFinPoly`, Matrix Algebra, and Part 1 -/

private theorem sumFinPoly_congr {n : Nat} {F G : Fin n → Poly3}
    (h : ∀ i, F i = G i) : sumFinPoly F = sumFinPoly G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinPoly]
    rw [ih (fun i => h _), h _]

private theorem sumFinPoly_zero (n : Nat) :
    sumFinPoly (fun _ : Fin n => polyZero) = polyZero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinPoly, ih, polyAdd_zero]

private theorem sumFinPoly_add {n : Nat} (F G : Fin n → Poly3) :
    sumFinPoly (fun i => polyAdd (F i) (G i)) = polyAdd (sumFinPoly F) (sumFinPoly G) := by
  induction n with
  | zero => exact (polyAdd_zero polyZero).symm
  | succ n ih =>
    simp only [sumFinPoly, ih]
    rw [polyAdd_assoc, polyAdd_assoc]
    congr 1
    rw [← polyAdd_assoc, polyAdd_comm (sumFinPoly _), polyAdd_assoc]

private theorem sumFinPoly_sub {n : Nat} (F G : Fin n → Poly3) :
    sumFinPoly (fun i => polySub (F i) (G i)) = polySub (sumFinPoly F) (sumFinPoly G) := by
  have h : polyAdd (sumFinPoly (fun i => polySub (F i) (G i))) (sumFinPoly G) = sumFinPoly F := by
    rw [← sumFinPoly_add]
    exact sumFinPoly_congr fun i => polySub_add_cancel (F i) (G i)
  rw [← h, polyAdd_sub_cancel]

private theorem sumFinPoly_smul {n : Nat} (c : Rat) (F : Fin n → Poly3) :
    sumFinPoly (fun i => polySmul c (F i)) = polySmul c (sumFinPoly F) := by
  induction n with
  | zero => exact (polySmul_zero c).symm
  | succ n ih => simp only [sumFinPoly, ih, polySmul_add]

private theorem sumFinPoly_mul_left {n : Nat} (p : Poly3) (F : Fin n → Poly3) :
    sumFinPoly (fun i => polyMul p (F i)) = polyMul p (sumFinPoly F) := by
  induction n with
  | zero => exact (polyMul_zero p).symm
  | succ n ih => simp only [sumFinPoly, ih, polyMul_add]

private theorem sumFinPoly_mul_right {n : Nat} (F : Fin n → Poly3) (p : Poly3) :
    sumFinPoly (fun i => polyMul (F i) p) = polyMul (sumFinPoly F) p := by
  induction n with
  | zero => exact (polyZero_mul p).symm
  | succ n ih => simp only [sumFinPoly, ih, polyAdd_mul]

private theorem sumFinPoly_comm {m n : Nat} (F : Fin m → Fin n → Poly3) :
    sumFinPoly (fun i => sumFinPoly (fun j => F i j)) =
    sumFinPoly (fun j => sumFinPoly (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [sumFinPoly]
    exact (sumFinPoly_zero n).symm
  | succ m ih =>
    simp only [sumFinPoly, ih, ← sumFinPoly_add]

private theorem sumFinPoly_single {n : Nat} (k : Fin n) (F : Fin n → Poly3)
    (h : ∀ i : Fin n, i ≠ k → F i = polyZero) : sumFinPoly F = F k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFinPoly]
    by_cases hk : k.val = n
    · have hk_eq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk_eq
      have hz : sumFinPoly (fun i : Fin n => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = polyZero := by
        rw [sumFinPoly_congr (G := fun _ => polyZero) (fun i => h _ (by
          intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega)), sumFinPoly_zero]
      rw [hz, polyZero_add]
    · have hklt : k.val < n := by omega
      have hlast : F ⟨n, Nat.lt_succ_self n⟩ = polyZero :=
        h _ (by intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega)
      rw [hlast, polyAdd_zero]
      have hk_eq : (⟨k.val, Nat.lt_succ_of_lt hklt⟩ : Fin (n + 1)) = k := Fin.ext rfl
      rw [← hk_eq]
      exact ih ⟨k.val, hklt⟩ (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi =>
        h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (by
          intro heq; apply hi; exact Fin.ext (by simpa using congrArg Fin.val heq)))

private theorem sumFinPoly_eps {n : Nat} (F : Fin n → Poly3) :
    polyEps (sumFinPoly F) = sumFinRat (fun i => polyEps (F i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinPoly, sumFinRat, polyEps_add, ih]

private theorem isPoly_sumFinPoly {n : Nat} {F : Fin n → Poly3}
    (h : ∀ i, IsPoly (F i)) : IsPoly (sumFinPoly F) := by
  induction n with
  | zero => exact isPoly_zero
  | succ n ih => exact isPoly_add (ih (fun i => h _)) (h _)

private theorem sumFinPoly_cast {m n : Nat} (h : m = n) (F : Fin m → Poly3) :
    sumFinPoly F = sumFinPoly (fun i : Fin n => F ⟨i.val, by omega⟩) := by
  subst h; rfl

private theorem sumFinPoly_split_add (d k : Nat) (F : Fin (d + k) → Poly3) :
    sumFinPoly F =
    polyAdd
      (sumFinPoly (fun i : Fin d => F ⟨i.val, by omega⟩))
      (sumFinPoly (fun j : Fin k => F ⟨d + j.val, by omega⟩)) := by
  induction k with
  | zero =>
    simp only [sumFinPoly, polyAdd_zero]
    exact sumFinPoly_congr fun _ => rfl
  | succ k ih =>
    change polyAdd (sumFinPoly (fun t : Fin (d + k) => F ⟨t.val, by omega⟩))
      (F ⟨d + k, by omega⟩) =
      polyAdd (sumFinPoly (fun i : Fin d => F ⟨i.val, by omega⟩))
        (polyAdd (sumFinPoly (fun j : Fin k => F ⟨d + j.val, by omega⟩)) (F ⟨d + k, by omega⟩))
    rw [ih (fun t : Fin (d + k) => F ⟨t.val, by omega⟩), polyAdd_assoc]

private theorem sumFinPoly_split2 (d : Nat) (F : Fin (2 * d) → Poly3) :
    sumFinPoly F =
    polyAdd
      (sumFinPoly (fun i : Fin d => F ⟨i.val, by omega⟩))
      (sumFinPoly (fun j : Fin d => F ⟨d + j.val, by omega⟩)) := by
  rw [sumFinPoly_cast (Nat.two_mul d) F, sumFinPoly_split_add d d]

private theorem matMulPoly_assoc {m k l n : Nat}
    (A : Mat m k Poly3) (B : Mat k l Poly3) (C : Mat l n Poly3) :
    matMulPoly (matMulPoly A B) C = matMulPoly A (matMulPoly B C) := by
  funext i j
  simp only [matMulPoly]
  rw [sumFinPoly_congr (fun t => (sumFinPoly_mul_right _ _).symm)]
  rw [sumFinPoly_comm]
  apply sumFinPoly_congr; intro s
  rw [← sumFinPoly_mul_left]
  apply sumFinPoly_congr; intro t
  exact polyMul_assoc _ _ _

private theorem matMulPoly_eps {m k n : Nat} (A : Mat m k Poly3) (B : Mat k n Poly3) :
    matEps (matMulPoly A B) = matMulRat (matEps A) (matEps B) := by
  funext i j
  simp only [matEps, matMulPoly, matMulRat, sumFinPoly_eps, polyEps_mul]

private def matSub_def {m n : Nat} (A B : Mat m n Poly3) : Mat m n Poly3 :=
  fun i j => polySub (A i j) (B i j)

private def matSmulRat {m n : Nat} (c : Rat) (A : Mat m n Poly3) : Mat m n Poly3 :=
  fun i j => polySmul c (A i j)

private theorem matMulPoly_sub_left {m k n : Nat} (A B : Mat m k Poly3) (C : Mat k n Poly3) :
    matMulPoly (matSub_def A B) C = matSub_def (matMulPoly A C) (matMulPoly B C) := by
  funext i j
  simp only [matMulPoly, matSub_def]
  rw [sumFinPoly_congr (fun t => polySub_mul _ _ _), sumFinPoly_sub]

private theorem matMulPoly_sub_right {m k n : Nat} (A : Mat m k Poly3) (B C : Mat k n Poly3) :
    matMulPoly A (matSub_def B C) = matSub_def (matMulPoly A B) (matMulPoly A C) := by
  funext i j
  simp only [matMulPoly, matSub_def]
  rw [sumFinPoly_congr (fun t => polyMul_sub _ _ _), sumFinPoly_sub]

private theorem matMulPoly_smulRat_left {m k n : Nat} (c : Rat) (A : Mat m k Poly3) (B : Mat k n Poly3) :
    matMulPoly (matSmulRat c A) B = matSmulRat c (matMulPoly A B) := by
  funext i j
  simp only [matMulPoly, matSmulRat]
  rw [sumFinPoly_congr (fun t => polySmul_mul_left _ _ _), sumFinPoly_smul]

private theorem matMulPoly_smulRat_right {m k n : Nat} (c : Rat) (A : Mat m k Poly3) (B : Mat k n Poly3) :
    matMulPoly A (matSmulRat c B) = matSmulRat c (matMulPoly A B) := by
  funext i j
  simp only [matMulPoly, matSmulRat]
  rw [sumFinPoly_congr (fun t => polySmul_mul_right _ _ _), sumFinPoly_smul]

private theorem bsStepPoly_comm {d : Nat} (C : Fin 3 → Fin 3 → Rat) (s : Fin 3)
    (M : Fin 3 → Mat d d Poly3)
    (hcomm : ∀ r₁ r₂ : Fin 3, matMulPoly (M r₁) (M r₂) = matMulPoly (M r₂) (M r₁))
    (r₁ r₂ : Fin 3) :
    matMulPoly (bsStepPoly C s M r₁) (bsStepPoly C s M r₂) =
    matMulPoly (bsStepPoly C s M r₂) (bsStepPoly C s M r₁) := by
  let y1 : Rat := C s r₁ / 2
  let y2 : Rat := C s r₂ / 2
  let S : Mat d d Poly3 := M s
  let S2 : Mat d d Poly3 := matMulPoly S S
  let D1 : Mat d d Poly3 := matSub_def (M r₁) (matSmulRat y1 S)
  let D2 : Mat d d Poly3 := matSub_def (M r₂) (matSmulRat y2 S)
  have hD1D2 : matMulPoly D1 D2 = matMulPoly D2 D1 := by
    simp only [D1, D2]
    rw [matMulPoly_sub_left, matMulPoly_sub_right, matMulPoly_sub_right,
      matMulPoly_sub_left, matMulPoly_sub_right, matMulPoly_sub_right]
    rw [matMulPoly_smulRat_left, matMulPoly_smulRat_right,
      matMulPoly_smulRat_left, matMulPoly_smulRat_right,
      matMulPoly_smulRat_left, matMulPoly_smulRat_right,
      matMulPoly_smulRat_left, matMulPoly_smulRat_right]
    rw [hcomm r₁ r₂, hcomm r₁ s, hcomm r₂ s]
    funext a b
    simp only [matSub_def, matSmulRat, polySmul_smul, Rat.mul_comm y1 y2]
    funext i j k
    simp only [polySub, polySmul, rat_sub_eq, Rat.neg_add, Rat.neg_neg]
    rw [Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc, Rat.add_comm (-(y2 * _)), Rat.add_assoc]
  have hS2D : ∀ (X : Mat d d Poly3), matMulPoly X S = matMulPoly S X →
      matMulPoly X S2 = matMulPoly S2 X := by
    intro X hXS
    simp only [S2]
    rw [← matMulPoly_assoc, hXS, matMulPoly_assoc, hXS, ← matMulPoly_assoc]
  have hD1S : matMulPoly D1 S = matMulPoly S D1 := by
    simp only [D1]
    rw [matMulPoly_sub_left, matMulPoly_sub_right, matMulPoly_smulRat_left, matMulPoly_smulRat_right,
      hcomm r₁ s]
  have hD2S : matMulPoly D2 S = matMulPoly S D2 := by
    simp only [D2]
    rw [matMulPoly_sub_left, matMulPoly_sub_right, matMulPoly_smulRat_left, matMulPoly_smulRat_right,
      hcomm r₂ s]
  have hD1S2 : matMulPoly D1 S2 = matMulPoly S2 D1 := hS2D D1 hD1S
  have hD2S2 : matMulPoly D2 S2 = matMulPoly S2 D2 := hS2D D2 hD2S
  have evalMul : ∀ (ra rb : Fin 3) (i j : Fin (2 * d)),
      matMulPoly (bsStepPoly C s M ra) (bsStepPoly C s M rb) i j =
      let ya := C s ra / 2
      let yb := C s rb / 2
      let Da := matSub_def (M ra) (matSmulRat ya S)
      let Db := matSub_def (M rb) (matSmulRat yb S)
      if hi : i.val < d then
        if hj : j.val < d then
          polyAdd (matMulPoly Da Db ⟨i.val, hi⟩ ⟨j.val, hj⟩)
            (polySmul (ya * yb) (S2 ⟨i.val, hi⟩ ⟨j.val, hj⟩))
        else
          polyAdd (polySmul yb (Da ⟨i.val, hi⟩ ⟨j.val - d, by omega⟩))
            (polySmul ya (Db ⟨i.val, hi⟩ ⟨j.val - d, by omega⟩))
      else
        if hj : j.val < d then
          polyAdd (polySmul ya (matMulPoly S2 Db ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩))
            (polySmul yb (matMulPoly Da S2 ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩))
        else
          polyAdd (polySmul (ya * yb) (S2 ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩))
            (matMulPoly Da Db ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩) := by
    intro ra rb i j
    simp only [matMulPoly]
    rw [sumFinPoly_split2 d]
    by_cases hi : i.val < d <;> by_cases hj : j.val < d
    · simp only [hi, hj, ↓reduceDIte]
      congr 1
      · apply sumFinPoly_congr; intro t
        have ht : t.val < d := t.isLt
        simp only [bsStepPoly, hi, hj, ht, ↓reduceDIte, matSub_def, matSmulRat, S]
      · rw [sumFinPoly_single ⟨i.val, hi⟩]
        · have hdt : ¬(d + i.val < d) := by omega
          have hsub : d + i.val - d = i.val := Nat.add_sub_cancel_left d i.val
          simp only [bsStepPoly, hi, hj, hdt, ↓reduceDIte, hsub, ↓reduceIte, S2, S]
          rw [polyConst_mul, polySmul_smul]
        · intro t ht
          have hdt : ¬(d + t.val < d) := by omega
          have hne : i.val ≠ d + t.val - d := by
            rw [Nat.add_sub_cancel_left]
            intro heq; apply ht; exact Fin.ext heq.symm
          simp only [bsStepPoly, hi, hdt, ↓reduceDIte, hne, ↓reduceIte, polyZero_mul]
    · simp only [hi, hj, ↓reduceDIte]
      have hjd : j.val - d < d := by omega
      congr 1
      · rw [sumFinPoly_single ⟨j.val - d, hjd⟩]
        · simp only [bsStepPoly, hi, hj, hjd, ↓reduceDIte, ↓reduceIte, matSub_def, matSmulRat, S]
          rw [polyMul_const]
        · intro t ht
          have hlt : t.val < d := t.isLt
          have hne : t.val ≠ j.val - d := by
            intro heq; apply ht; exact Fin.ext heq
          simp only [bsStepPoly, hi, hj, hlt, ↓reduceDIte, hne, ↓reduceIte, polyMul_zero]
      · rw [sumFinPoly_single ⟨i.val, hi⟩]
        · have hdt : ¬(d + i.val < d) := by omega
          have hsub : d + i.val - d = i.val := Nat.add_sub_cancel_left d i.val
          simp only [bsStepPoly, hi, hj, hdt, ↓reduceDIte, hsub, ↓reduceIte, matSub_def, matSmulRat, S]
          rw [polyConst_mul]
        · intro t ht
          have hdt : ¬(d + t.val < d) := by omega
          have hne : i.val ≠ d + t.val - d := by
            rw [Nat.add_sub_cancel_left]
            intro heq; apply ht; exact Fin.ext heq.symm
          simp only [bsStepPoly, hi, hdt, ↓reduceDIte, hne, ↓reduceIte, polyZero_mul]
    · simp only [hi, hj, ↓reduceDIte]
      congr 1
      · rw [← sumFinPoly_smul]
        apply sumFinPoly_congr; intro t
        have ht : t.val < d := t.isLt
        simp only [bsStepPoly, hi, hj, ht, ↓reduceDIte, matSub_def, matSmulRat, S2, S]
        exact polySmul_mul_left _ _ _
      · rw [← sumFinPoly_smul]
        apply sumFinPoly_congr; intro t
        have hdt : ¬(d + t.val < d) := by omega
        have hsub : d + t.val - d = t.val := Nat.add_sub_cancel_left d t.val
        simp only [bsStepPoly, hi, hj, hdt, ↓reduceDIte, hsub, matSub_def, matSmulRat, S2, S]
        exact polySmul_mul_right _ _ _
    · simp only [hi, hj, ↓reduceDIte]
      have hjd : j.val - d < d := by omega
      congr 1
      · rw [sumFinPoly_single ⟨j.val - d, hjd⟩]
        · simp only [bsStepPoly, hi, hj, hjd, ↓reduceDIte, ↓reduceIte, S2, S]
          rw [polyMul_const, polySmul_smul, Rat.mul_comm]
        · intro t ht
          have hlt : t.val < d := t.isLt
          have hne : t.val ≠ j.val - d := by
            intro heq; apply ht; exact Fin.ext heq
          simp only [bsStepPoly, hi, hj, hlt, ↓reduceDIte, hne, ↓reduceIte, polyMul_zero]
      · apply sumFinPoly_congr; intro t
        have hdt : ¬(d + t.val < d) := by omega
        have hsub : d + t.val - d = t.val := Nat.add_sub_cancel_left d t.val
        simp only [bsStepPoly, hi, hj, hdt, ↓reduceDIte, hsub, matSub_def, matSmulRat, S]
  funext i j
  rw [evalMul r₁ r₂ i j, evalMul r₂ r₁ i j]
  by_cases hi : i.val < d <;> by_cases hj : j.val < d
  · simp only [hi, hj, ↓reduceDIte]
    rw [hD1D2, Rat.mul_comm y1 y2]
  · simp only [hi, hj, ↓reduceDIte]
    exact polyAdd_comm _ _
  · simp only [hi, hj, ↓reduceDIte]
    rw [hD1S2, hD2S2]
    exact polyAdd_comm _ _
  · simp only [hi, hj, ↓reduceDIte]
    rw [hD1D2, Rat.mul_comm y1 y2]

private theorem bsStepPoly_isPoly {d : Nat} (C : Fin 3 → Fin 3 → Rat) (s : Fin 3)
    (M : Fin 3 → Mat d d Poly3) (hM : ∀ r : Fin 3, MatIsPoly (M r)) (r : Fin 3) :
    MatIsPoly (bsStepPoly C s M r) := by
  intro i j
  simp only [bsStepPoly]
  split
  · split
    · exact isPoly_sub (hM r _ _) (isPoly_smul _ (hM s _ _))
    · split
      · exact isPoly_const _
      · exact isPoly_zero
  · split
    · exact isPoly_smul _ (isPoly_sumFinPoly fun t => isPoly_mul (hM s _ _) (hM s _ _))
    · exact isPoly_sub (hM r _ _) (isPoly_smul _ (hM s _ _))

private theorem bsStepPoly_eps {d : Nat} (C : Fin 3 → Fin 3 → Rat) (s : Fin 3)
    (M : Fin 3 → Mat d d Poly3) (r : Fin 3) :
    matEps (bsStepPoly C s M r) = bsStepRat C s (fun q => matEps (M q)) r := by
  funext i j
  simp only [matEps, bsStepPoly, bsStepRat]
  split
  · split
    · simp only [polyEps_sub, polyEps_smul]
    · split
      · exact polyEps_const _
      · exact polyEps_zero
  · split
    · simp only [polyEps_smul]
      have hsq : polyEps (matMulPoly (M s) (M s) ⟨i.val - d, by omega⟩ ⟨j.val, by omega⟩) =
          matMulRat (matEps (M s)) (matEps (M s)) ⟨i.val - d, by omega⟩ ⟨j.val, by omega⟩ :=
        congrFun (congrFun (matMulPoly_eps (M s) (M s)) _) _
      rw [hsq]
    · simp only [polyEps_sub, polyEps_smul]

private theorem part1 (C : Fin 3 → Fin 3 → Rat) (w : List (Fin 3)) :
    (∀ r₁ r₂ : Fin 3,
      matMulPoly (bsMat C w r₁) (bsMat C w r₂) =
      matMulPoly (bsMat C w r₂) (bsMat C w r₁)) ∧
    (∀ r : Fin 3, MatIsPoly (bsMat C w r)) ∧
    (∀ r : Fin 3, matEps (bsMat C w r) = bsBarMat C w r) := by
  induction w with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro r₁ r₂; funext i j
      simp only [bsMat, matMulPoly, sumFinPoly, polyZero_add, polyMul_comm]
    · intro r i j; exact isPoly_var r
    · intro r; funext i j; exact polyEps_var r
  | cons s w ih =>
    rcases ih with ⟨hcomm, hpoly, heps⟩
    refine ⟨?_, ?_, ?_⟩
    · intro r₁ r₂; exact bsStepPoly_comm C s (bsMat C w) hcomm r₁ r₂
    · intro r; exact bsStepPoly_isPoly C s (bsMat C w) hpoly r
    · intro r
      simp only [bsMat, bsBarMat]
      rw [bsStepPoly_eps]
      have hf : (fun q => matEps (bsMat C w q)) = bsBarMat C w := funext heps
      rw [hf]

/-! ## Section 3: Functoriality (Part 2) and Positive Base Cases (Part 3) -/

private theorem part2 (C : Fin 3 → Fin 3 → Rat) (w u : List (Fin 3))
    (F : Mat (bsDim w) (bsDim u) Poly3) (hF : IsBimHom C w u F) :
    IsModHom C w u (matEps F) ∧
    (∀ p : Poly3, polyEps p = 0 → ∀ i j, matEps (matSmulPoly p F) i j = 0) := by
  refine ⟨?_, ?_⟩
  · intro r
    have h1 := congrArg matEps (hF.2 r)
    rw [matMulPoly_eps, matMulPoly_eps, (part1 C u).2.2 r, (part1 C w).2.2 r] at h1
    exact h1
  · intro p hp i j
    simp only [matEps, matSmulPoly, polyEps_mul, hp, Rat.zero_mul]

private theorem part3 (C : Fin 3 → Fin 3 → Rat) (hC : ∀ s : Fin 3, C s s = 2) :
    (∀ ψ : Mat (bsDim []) (bsDim []) Rat,
      IsModHom C [] [] ψ →
      ∃ F : Mat (bsDim []) (bsDim []) Poly3, IsBimHom C [] [] F ∧ matEps F = ψ) ∧
    (∀ s : Fin 3, ∀ ψ : Mat (bsDim [s]) (bsDim []) Rat,
      IsModHom C [s] [] ψ →
      ∃ F : Mat (bsDim [s]) (bsDim []) Poly3, IsBimHom C [s] [] F ∧ matEps F = ψ) ∧
    (∀ s : Fin 3, ∀ ψ : Mat (bsDim []) (bsDim [s]) Rat,
      IsModHom C [] [s] ψ →
      ∃ F : Mat (bsDim []) (bsDim [s]) Poly3, IsBimHom C [] [s] F ∧ matEps F = ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ψ _
    refine ⟨fun _ _ => polyConst (ψ 0 0), ⟨fun _ _ => isPoly_const _, ?_⟩, ?_⟩
    · intro r; funext i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp only [matMulPoly, bsMat, sumFinPoly, polyZero_add, polyConst_mul, polyMul_const]
    · funext i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact polyEps_const _
  · intro s ψ hψ
    have hψ1 : ψ 1 0 = 0 := by
      have hs := congrFun (congrFun (hψ s) 0) 0
      simp only [matMulRat, bsBarMat, bsStepRat, sumFinRat, hC s, rat_two_div_two] at hs
      simp [Rat.mul_zero, Rat.zero_add, Rat.add_zero, Rat.zero_mul,
        Rat.one_mul, rat_sub_self] at hs
      exact hs.symm
    let a : Rat := ψ 0 0
    let F : Mat 2 1 Poly3 := fun i _ =>
      if i.val = 0 then polyConst a else polySmul a (polyVar s)
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · intro i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact isPoly_const a
      | ⟨1, _⟩, ⟨0, _⟩ => exact isPoly_smul a (isPoly_var s)
    · intro r; funext i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp [matMulPoly, bsMat, bsStepPoly, bsDim, sumFinPoly, F, polyZero_add]
        rw [polyConst_mul, polyMul_const, polyConst_mul]
        funext i' j' k'
        simp only [polyAdd, polySub, polySmul, rat_mul_sub]
        rw [← Rat.mul_assoc (C s r / 2), Rat.mul_comm (C s r / 2) a, Rat.mul_assoc]
        exact (rat_sub_add_cancel _ _).symm
      | ⟨1, _⟩, ⟨0, _⟩ =>
        simp [matMulPoly, bsMat, bsStepPoly, bsDim, sumFinPoly, F, polyZero_add]
        rw [polySmul_mul_left, polyMul_const, polySmul_smul, polySub_mul, polySmul_mul_right,
          polySmul_mul_left, polySmul_mul_right, polySmul_smul,
          polyMul_comm (polyVar r) (polyVar s), Rat.mul_comm (C s r / 2) a, polyAdd_comm]
        exact (polySub_add_cancel _ _).symm
    · funext i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact polyEps_const a
      | ⟨1, _⟩, ⟨0, _⟩ =>
        change polyEps (polySmul a (polyVar s)) = ψ 1 0
        rw [polyEps_smul, polyEps_var, Rat.mul_zero]
        exact hψ1.symm
  · intro s ψ hψ
    have hψ0 : ψ 0 0 = 0 := by
      have hs := congrFun (congrFun (hψ s) 0) 1
      simp only [matMulRat, bsBarMat, bsStepRat, sumFinRat, hC s, rat_two_div_two] at hs
      simp [Rat.mul_zero, Rat.zero_add, Rat.add_zero, Rat.zero_mul,
        Rat.mul_one, rat_sub_self] at hs
      exact hs
    let b : Rat := ψ 0 1
    let F : Mat 1 2 Poly3 := fun _ j =>
      if j.val = 0 then polySmul b (polyVar s) else polyConst b
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · intro i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact isPoly_smul b (isPoly_var s)
      | ⟨0, _⟩, ⟨1, _⟩ => exact isPoly_const b
    · intro r; funext i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp [matMulPoly, bsMat, bsStepPoly, bsDim, sumFinPoly, F, polyZero_add]
        rw [polySmul_mul_left, polyMul_sub, polySmul_mul_right, polySmul_mul_right,
          polyConst_mul, polySmul_mul_right, polyMul_comm (polyVar r) (polyVar s)]
        funext i' j' k'
        simp only [polyAdd, polySub, polySmul, rat_mul_sub]
        rw [← Rat.mul_assoc (C s r / 2), Rat.mul_comm (C s r / 2) b, Rat.mul_assoc]
        exact rat_sub_add_cancel _ _
      | ⟨0, _⟩, ⟨1, _⟩ =>
        simp [matMulPoly, bsMat, bsStepPoly, bsDim, sumFinPoly, F, polyZero_add]
        rw [polySmul_mul_left, polyMul_const, polyConst_mul, polyMul_const]
        funext i' j' k'
        simp only [polyAdd, polySub, polySmul, rat_mul_sub]
        rw [Rat.add_comm]
        exact rat_sub_add_cancel _ _
    · funext i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp only [matEps, F, ↓reduceIte, polyEps_smul, polyEps_var, Rat.mul_zero]
        exact hψ0.symm
      | ⟨0, _⟩, ⟨1, _⟩ => exact polyEps_const b

/-! ## Section 4: Integer Mirror Bridge, Part 4, and `psiCounter` -/

private def sumFinInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, F => sumFinInt (fun i : Fin n => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + F ⟨n, Nat.lt_succ_self n⟩

private theorem sumFinInt_cast {n : Nat} (F : Fin n → Int) :
    ((sumFinInt F : Int) : Rat) = sumFinRat (fun i => (F i : Rat)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinInt, sumFinRat, Rat.intCast_add, ih]

private def matMulInt {m k n : Nat} (A : Mat m k Int) (B : Mat k n Int) : Mat m n Int :=
  fun i j => sumFinInt fun t => A i t * B t j

private theorem matMulInt_cast {m k n : Nat} (A : Mat m k Int) (B : Mat k n Int) (i : Fin m) (j : Fin n) :
    ((matMulInt A B i j : Int) : Rat) = matMulRat (fun a b => (A a b : Rat)) (fun a b => (B a b : Rat)) i j := by
  simp only [matMulInt, matMulRat, sumFinInt_cast, Rat.intCast_mul]

private def cartanUnivZ : Fin 3 → Fin 3 → Int :=
  fun i j => if i = j then 2 else -2

private theorem cartanUnivZ_cast (i j : Fin 3) :
    ((cartanUnivZ i j : Int) : Rat) = cartanUniv i j := by
  simp only [cartanUnivZ, cartanUniv]
  split <;> rfl

private theorem cartanUniv_half (s r : Fin 3) :
    cartanUniv s r / 2 = ((if s = r then (1 : Int) else -1) : Rat) := by
  simp only [cartanUniv]
  split
  · exact rat_two_div_two
  · exact rat_neg_two_div_two

private def reflMatZ (s : Fin 3) : Mat 3 3 Int :=
  fun j k => (if j = k then (1 : Int) else 0) - (if k = s then cartanUnivZ s j else 0)

private theorem reflMatZ_cast (s : Fin 3) (j k : Fin 3) :
    ((reflMatZ s j k : Int) : Rat) = reflMat cartanUniv s j k := by
  simp only [reflMatZ, reflMat, Rat.intCast_sub, ← cartanUnivZ_cast]
  split <;> split <;> rfl

private def idMat3Z : Mat 3 3 Int := fun i j => if i = j then 1 else 0

private theorem idMat3Z_cast (i j : Fin 3) :
    ((idMat3Z i j : Int) : Rat) = idMat3 i j := by
  simp only [idMat3Z, idMat3]; split <;> rfl

private def det3Z (A : Mat 3 3 Int) : Int :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

private theorem det3Z_cast (A : Mat 3 3 Int) :
    ((det3Z A : Int) : Rat) = det3 (fun i j => (A i j : Rat)) := by
  simp only [det3Z, det3, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]

private def wordActZ (s0 s1 s2 : Fin 3) (bits : Fin 8) : Mat 3 3 Int :=
  let m0 := if bits.val % 2 = 1 then reflMatZ s0 else idMat3Z
  let m1 := if (bits.val / 2) % 2 = 1 then reflMatZ s1 else idMat3Z
  let m2 := if (bits.val / 4) % 2 = 1 then reflMatZ s2 else idMat3Z
  matMulInt (matMulInt m0 m1) m2

private theorem wordActZ_cast (s0 s1 s2 : Fin 3) (bits : Fin 8) (i j : Fin 3) :
    ((wordActZ s0 s1 s2 bits i j : Int) : Rat) = wordAct cartanUniv s0 s1 s2 bits i j := by
  have hm : ∀ (b : Bool) (s : Fin 3),
      (fun a c => ((if b then reflMatZ s else idMat3Z) a c : Rat)) =
      (if b then reflMat cartanUniv s else idMat3) := by
    intro b s; cases b <;> funext a c
    · exact idMat3Z_cast a c
    · exact reflMatZ_cast s a c
  simp only [wordActZ, wordAct]
  rw [matMulInt_cast]
  have h1 : (fun a b => (matMulInt
      (if bits.val % 2 = 1 then reflMatZ s0 else idMat3Z)
      (if bits.val / 2 % 2 = 1 then reflMatZ s1 else idMat3Z) a b : Rat)) =
      matMulRat
        (if bits.val % 2 = 1 then reflMat cartanUniv s0 else idMat3)
        (if bits.val / 2 % 2 = 1 then reflMat cartanUniv s1 else idMat3) := by
    funext a b
    rw [matMulInt_cast]
    have c0 : (fun x y => ((if bits.val % 2 = 1 then reflMatZ s0 else idMat3Z) x y : Rat)) =
        (if bits.val % 2 = 1 then reflMat cartanUniv s0 else idMat3) := by
      split <;> funext x y
      · exact reflMatZ_cast s0 x y
      · exact idMat3Z_cast x y
    have c1 : (fun x y => ((if bits.val / 2 % 2 = 1 then reflMatZ s1 else idMat3Z) x y : Rat)) =
        (if bits.val / 2 % 2 = 1 then reflMat cartanUniv s1 else idMat3) := by
      split <;> funext x y
      · exact reflMatZ_cast s1 x y
      · exact idMat3Z_cast x y
    rw [c0, c1]
  have c2 : (fun x y => ((if bits.val / 4 % 2 = 1 then reflMatZ s2 else idMat3Z) x y : Rat)) =
      (if bits.val / 4 % 2 = 1 then reflMat cartanUniv s2 else idMat3) := by
    split <;> funext x y
    · exact reflMatZ_cast s2 x y
    · exact idMat3Z_cast x y
  rw [h1, c2]

private theorem part4 :
    (∀ s : Fin 3, matMulRat (reflMat cartanUniv s) (reflMat cartanUniv s) = idMat3) ∧
    det3 cartanUniv = -32 ∧
    (∀ d : Fin 8, (d.val = 3 ∨ d.val = 5 ∨ d.val = 6 ∨ d.val = 7) →
      ∀ e : Fin 8, wordAct cartanUniv 2 1 0 d ≠ wordAct cartanUniv 0 1 2 e) := by
  refine ⟨?_, ?_, ?_⟩
  · have hZ : ∀ s i j : Fin 3, matMulInt (reflMatZ s) (reflMatZ s) i j = idMat3Z i j := by decide
    intro s; funext i j
    have h1 := congrArg (fun z : Int => (z : Rat)) (hZ s i j)
    rw [matMulInt_cast, idMat3Z_cast] at h1
    have hr : (fun a b => (reflMatZ s a b : Rat)) = reflMat cartanUniv s := by
      funext a b; exact reflMatZ_cast s a b
    rw [hr] at h1
    exact h1
  · have hZ : det3Z cartanUnivZ = -32 := by decide
    have h1 := congrArg (fun z : Int => (z : Rat)) hZ
    rw [det3Z_cast] at h1
    have hc : (fun a b => (cartanUnivZ a b : Rat)) = cartanUniv := by
      funext a b; exact cartanUnivZ_cast a b
    rw [hc] at h1
    exact h1
  · have hZ : ∀ d e : Fin 8, (d.val = 3 ∨ d.val = 5 ∨ d.val = 6 ∨ d.val = 7) →
        ∃ i j : Fin 3, wordActZ 2 1 0 d i j ≠ wordActZ 0 1 2 e i j := by decide
    intro d hd e heq
    rcases hZ d e hd with ⟨i, j, hne⟩
    apply hne
    have h1 := congrFun (congrFun heq i) j
    rw [← wordActZ_cast, ← wordActZ_cast] at h1
    exact Rat.intCast_inj.mp h1

private def bsStepZ (s : Fin 3) {d : Nat} (M : Fin 3 → Mat d d Int) (r : Fin 3) :
    Mat (2 * d) (2 * d) Int :=
  let yMinus : Int := if s = r then 1 else -1
  let Ms := M s
  let Ms2 := matMulInt Ms Ms
  let diag (a b : Fin d) : Int := M r a b - yMinus * Ms a b
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then
        diag ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        if i.val = j.val - d then yMinus else 0
    else
      if hj : j.val < d then
        yMinus * Ms2 ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩
      else
        diag ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩

private def bsBarMatZ : (w : List (Fin 3)) → Fin 3 → Mat (bsDim w) (bsDim w) Int
  | [], _ => fun _ _ => 0
  | s :: w, r => bsStepZ s (bsBarMatZ w) r

private theorem bsBarMatZ_cast (w : List (Fin 3)) :
    ∀ (r : Fin 3) (i j : Fin (bsDim w)),
      ((bsBarMatZ w r i j : Int) : Rat) = bsBarMat cartanUniv w r i j := by
  induction w with
  | nil => intro _ _ _; rfl
  | cons s w ih =>
    intro r i j
    simp only [bsBarMatZ, bsBarMat, bsStepZ, bsStepRat, cartanUniv_half]
    have hM : ∀ q, (fun a b => (bsBarMatZ w q a b : Rat)) = bsBarMat cartanUniv w q :=
      fun q => funext fun a => funext fun b => ih q a b
    by_cases hsr : s = r <;> by_cases hi : i.val < bsDim w <;> by_cases hj : j.val < bsDim w
    · simp only [hsr, hi, hj, ↓reduceDIte, ↓reduceIte, Rat.intCast_sub, Rat.intCast_mul, ih]
    · simp only [hsr, hi, hj, ↓reduceDIte, ↓reduceIte]; split <;> rfl
    · simp only [hsr, hi, hj, ↓reduceDIte, ↓reduceIte, Rat.intCast_mul, matMulInt_cast, hM]
    · simp only [hsr, hi, hj, ↓reduceDIte, ↓reduceIte, Rat.intCast_sub, Rat.intCast_mul, ih]
    · simp only [hsr, hi, hj, ↓reduceDIte, ↓reduceIte, Rat.intCast_sub, Rat.intCast_mul, ih]; rfl
    · simp only [hsr, hi, hj, ↓reduceDIte, ↓reduceIte]; split <;> rfl
    · simp only [hsr, hi, hj, ↓reduceDIte, ↓reduceIte, Rat.intCast_mul, matMulInt_cast, hM]; rfl
    · simp only [hsr, hi, hj, ↓reduceDIte, ↓reduceIte, Rat.intCast_sub, Rat.intCast_mul, ih]; rfl

private def psiCounterZ : Mat 8 8 Int := fun i j =>
  match i.val, j.val with
  | 0, 2 => 2
  | 0, 4 => -1
  | 1, 5 => -2
  | 1, 6 => 1
  | 2, 3 => 2
  | 2, 5 => 1
  | 2, 6 => -2
  | 3, 7 => -1
  | 4, 5 => 2
  | 5, 7 => 2
  | _, _ => 0

private theorem psiCounterZ_cast (i j : Fin 8) :
    ((psiCounterZ i j : Int) : Rat) = psiCounter i j := by
  simp only [psiCounterZ, psiCounter]
  split <;> (try split) <;> simp_all

private theorem psiCounter_isModHom :
    IsModHom cartanUniv [2, 1, 0] [0, 1, 2] psiCounter := by
  have hZ : ∀ (r : Fin 3) (i j : Fin 8),
      matMulInt psiCounterZ (bsBarMatZ [0, 1, 2] r) i j =
      matMulInt (bsBarMatZ [2, 1, 0] r) psiCounterZ i j := by decide
  intro r; funext i j
  have h1 := congrArg (fun z : Int => (z : Rat)) (hZ r i j)
  rw [matMulInt_cast, matMulInt_cast] at h1
  simp only [psiCounterZ_cast, bsBarMatZ_cast] at h1
  exact h1

/-! ## Section 5: Non-Liftability via Linear Form Cancellation & Eigenvector Descent -/

/-- Linear form `a·x₀ + b·x₁ + c·x₂` in `Poly3`. -/
private def polyLin (a b c : Rat) : Poly3 :=
  polyAdd (polyAdd (polySmul a (polyVar 0)) (polySmul b (polyVar 1))) (polySmul c (polyVar 2))

private theorem polyMul_var0 (p : Poly3) (i j k : Nat) :
    polyMul (polyVar 0) p (i + 1) j k = p i j k := by
  simp only [polyMul]
  rw [sumNat_single_at (i + 1) 1 (by omega)]
  · rw [sumNat_single_zero j]
    · rw [sumNat_single_zero k]
      · simp [polyVar]
      · intro c hc; simp [polyVar, hc, Rat.zero_mul]
    · intro b hb
      rw [sumNat_congr (G := fun _ => 0) (fun c _ => by simp [polyVar, hb, Rat.zero_mul]), sumNat_zero]
  · intro a ha
    rw [sumNat_congr (G := fun _ => 0) (fun b _ => by
      rw [sumNat_congr (G := fun _ => 0) (fun c _ => by simp [polyVar, ha, Rat.zero_mul]), sumNat_zero]), sumNat_zero]

private theorem polyMul_var1 (p : Poly3) (i j k : Nat) :
    polyMul (polyVar 1) p i (j + 1) k = p i j k := by
  simp only [polyMul]
  rw [sumNat_single_zero i]
  · rw [sumNat_single_at (j + 1) 1 (by omega)]
    · rw [sumNat_single_zero k]
      · simp [polyVar]
      · intro c hc; simp [polyVar, hc, Rat.zero_mul]
    · intro b hb
      rw [sumNat_congr (G := fun _ => 0) (fun c _ => by simp [polyVar, hb, Rat.zero_mul]), sumNat_zero]
  · intro a ha
    rw [sumNat_congr (G := fun _ => 0) (fun b _ => by
      rw [sumNat_congr (G := fun _ => 0) (fun c _ => by simp [polyVar, ha, Rat.zero_mul]), sumNat_zero]), sumNat_zero]

private theorem polyMul_var1_zero (p : Poly3) (i k : Nat) :
    polyMul (polyVar 1) p i 0 k = 0 := by
  simp only [polyMul]
  rw [sumNat_congr (G := fun _ => 0) (fun a _ => by
    simp only [sumNat]
    rw [sumNat_congr (G := fun _ => 0) (fun c _ => by simp [polyVar, Rat.zero_mul]), sumNat_zero]), sumNat_zero]

private theorem polyMul_var2 (p : Poly3) (i j k : Nat) :
    polyMul (polyVar 2) p i j (k + 1) = p i j k := by
  simp only [polyMul]
  rw [sumNat_single_zero i]
  · rw [sumNat_single_zero j]
    · rw [sumNat_single_at (k + 1) 1 (by omega)]
      · simp [polyVar]
      · intro c hc; simp [polyVar, hc, Rat.zero_mul]
    · intro b hb
      rw [sumNat_congr (G := fun _ => 0) (fun c _ => by simp [polyVar, hb, Rat.zero_mul]), sumNat_zero]
  · intro a ha
    rw [sumNat_congr (G := fun _ => 0) (fun b _ => by
      rw [sumNat_congr (G := fun _ => 0) (fun c _ => by simp [polyVar, ha, Rat.zero_mul]), sumNat_zero]), sumNat_zero]

private theorem polyMul_var2_zero (p : Poly3) (i j : Nat) :
    polyMul (polyVar 2) p i j 0 = 0 := by
  simp only [polyMul]
  rw [sumNat_congr (G := fun _ => 0) (fun a _ => by
    rw [sumNat_congr (G := fun _ => 0) (fun b _ => by simp [sumNat, polyVar, Rat.zero_mul]), sumNat_zero]), sumNat_zero]

/-- Zero-divisor cancellation for any nonzero linear form `a·x₀ + b·x₁ + c·x₂` in `Poly3`. -/
private theorem polyLin_mul_eq_zero {a b c : Rat} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    {p : Poly3} (h : polyMul (polyLin a b c) p = polyZero) : p = polyZero := by
  have hexp : ∀ i j k,
      a * polyMul (polyVar 0) p i j k +
      b * polyMul (polyVar 1) p i j k +
      c * polyMul (polyVar 2) p i j k = 0 := by
    intro i j k
    have h0 := congrFun (congrFun (congrFun h i) j) k
    simp only [polyLin, polyAdd_mul, polySmul_mul_left] at h0
    exact h0
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      have hc : c ≠ 0 := by
        rcases hne with h1 | h2 | h3
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exact h3
      funext i j k
      have h1 := hexp i j (k + 1)
      rw [Rat.zero_mul, Rat.zero_mul, Rat.zero_add, Rat.zero_add, polyMul_var2] at h1
      exact rat_mul_eq_zero_left hc h1
    · funext i j k
      induction k generalizing j with
      | zero =>
        have h1 := hexp i (j + 1) 0
        rw [Rat.zero_mul, Rat.zero_add, polyMul_var1, polyMul_var2_zero,
          Rat.mul_zero, Rat.add_zero] at h1
        exact rat_mul_eq_zero_left hb h1
      | succ k ih =>
        have h1 := hexp i (j + 1) (k + 1)
        rw [Rat.zero_mul, Rat.zero_add, polyMul_var1, polyMul_var2, ih (j + 1)] at h1
        change b * p i j (k + 1) + c * 0 = 0 at h1
        rw [Rat.mul_zero, Rat.add_zero] at h1
        exact rat_mul_eq_zero_left hb h1
  · funext i j k
    suffices ∀ m i j k, j + k = m → p i j k = 0 from this (j + k) i j k rfl
    intro m
    induction m with
    | zero =>
      intro i j k hjk
      have hj : j = 0 := by omega
      have hk : k = 0 := by omega
      subst hj; subst hk
      have h1 := hexp (i + 1) 0 0
      rw [polyMul_var0, polyMul_var1_zero, polyMul_var2_zero,
        Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero] at h1
      exact rat_mul_eq_zero_left ha h1
    | succ m ih =>
      intro i j k hjk
      have h1 := hexp (i + 1) j k
      rw [polyMul_var0] at h1
      have hvar1 : polyMul (polyVar 1) p (i + 1) j k = 0 := by
        cases j with
        | zero => exact polyMul_var1_zero p (i + 1) k
        | succ j' =>
          rw [polyMul_var1]
          exact ih (i + 1) j' k (by omega)
      have hvar2 : polyMul (polyVar 2) p (i + 1) j k = 0 := by
        cases k with
        | zero => exact polyMul_var2_zero p (i + 1) j
        | succ k' =>
          rw [polyMul_var2]
          exact ih (i + 1) j k' (by omega)
      rw [hvar1, hvar2, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero] at h1
      exact rat_mul_eq_zero_left ha h1

/-- Convert a row of a `3 × 3` matrix `U` into a linear form in `Poly3`. -/
private def rowLin (U : Mat 3 3 Rat) (r : Fin 3) : Poly3 :=
  polyLin (U r 0) (U r 1) (U r 2)

private theorem rowLin_idMat3 (r : Fin 3) : rowLin idMat3 r = polyVar r := by
  match r with
  | ⟨0, _⟩ => funext i j k; simp [rowLin, polyLin, idMat3, polyAdd, polySmul, polyVar, Rat.add_zero, Rat.zero_mul, Rat.one_mul]
  | ⟨1, _⟩ => funext i j k; simp [rowLin, polyLin, idMat3, polyAdd, polySmul, polyVar, Rat.zero_add, Rat.add_zero, Rat.zero_mul, Rat.one_mul]
  | ⟨2, _⟩ => funext i j k; simp [rowLin, polyLin, idMat3, polyAdd, polySmul, polyVar, Rat.zero_add, Rat.zero_mul, Rat.one_mul]

private theorem rowLin_sub_var (U : Mat 3 3 Rat) (r : Fin 3) :
    polySub (rowLin U r) (polyVar r) =
    polyLin (U r 0 - idMat3 r 0) (U r 1 - idMat3 r 1) (U r 2 - idMat3 r 2) := by
  have h1 : ∀ (a b c : Rat), polySub (polyLin a b c) (polyVar 0) = polyLin (a - 1) b c := by
    intro a b c; funext i j k
    simp only [polyLin, polySub, polyAdd, polySmul, polyVar]
    by_cases h0 : i = 1 ∧ j = 0 ∧ k = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      simp [Rat.mul_zero, Rat.mul_one, Rat.add_zero]
    · simp [h0, rat_sub_eq, Rat.mul_zero, Rat.add_zero, Rat.neg_zero]
  have h2 : ∀ (a b c : Rat), polySub (polyLin a b c) (polyVar 1) = polyLin a (b - 1) c := by
    intro a b c; funext i j k
    simp only [polyLin, polySub, polyAdd, polySmul, polyVar]
    by_cases h0 : i = 0 ∧ j = 1 ∧ k = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      simp [Rat.mul_zero, Rat.mul_one, Rat.zero_add, Rat.add_zero]
    · simp [h0, rat_sub_eq, Rat.mul_zero, Rat.add_zero, Rat.neg_zero]
  have h3 : ∀ (a b c : Rat), polySub (polyLin a b c) (polyVar 2) = polyLin a b (c - 1) := by
    intro a b c; funext i j k
    simp only [polyLin, polySub, polyAdd, polySmul, polyVar]
    by_cases h0 : i = 0 ∧ j = 0 ∧ k = 1
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      simp [Rat.mul_zero, Rat.mul_one, Rat.zero_add]
    · simp [h0, rat_sub_eq, Rat.mul_zero, Rat.add_zero, Rat.neg_zero]
  have hz : ∀ x : Rat, x - 0 = x := fun x => by rw [rat_sub_eq, Rat.neg_zero, Rat.add_zero]
  match r with
  | ⟨0, _⟩ =>
    change polySub (polyLin (U 0 0) (U 0 1) (U 0 2)) (polyVar 0) = polyLin (U 0 0 - 1) (U 0 1 - 0) (U 0 2 - 0)
    rw [hz, hz]; exact h1 _ _ _
  | ⟨1, _⟩ =>
    change polySub (polyLin (U 1 0) (U 1 1) (U 1 2)) (polyVar 1) = polyLin (U 1 0 - 0) (U 1 1 - 1) (U 1 2 - 0)
    rw [hz, hz]; exact h2 _ _ _
  | ⟨2, _⟩ =>
    change polySub (polyLin (U 2 0) (U 2 1) (U 2 2)) (polyVar 2) = polyLin (U 2 0 - 0) (U 2 1 - 0) (U 2 2 - 1)
    rw [hz, hz]; exact h3 _ _ _

private theorem rowLin_reflStep (C : Fin 3 → Fin 3 → Rat) (U : Mat 3 3 Rat) (s r : Fin 3) :
    polySub (rowLin U r) (polySmul (C s r) (rowLin U s)) =
    rowLin (matMulRat (reflMat C s) U) r := by
  have hrow : ∀ c : Fin 3,
      U r c - C s r * U s c = matMulRat (reflMat C s) U r c := by
    intro c
    simp only [matMulRat, reflMat, sumFinRat]
    match s, r with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [rat_sub_mul, rat_sub_self, Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero, rat_sub_eq, Rat.neg_mul, Rat.add_comm]
    | ⟨0, _⟩, ⟨2, _⟩ => simp [Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero, rat_sub_eq, Rat.neg_mul, Rat.add_comm]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero, rat_sub_eq, Rat.neg_mul]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [rat_sub_mul, rat_sub_self, Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero]
    | ⟨1, _⟩, ⟨2, _⟩ => simp [Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero, rat_sub_eq, Rat.neg_mul, Rat.add_comm]
    | ⟨2, _⟩, ⟨0, _⟩ => simp [Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero, rat_sub_eq, Rat.neg_mul]
    | ⟨2, _⟩, ⟨1, _⟩ => simp [Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero, rat_sub_eq, Rat.neg_mul]
    | ⟨2, _⟩, ⟨2, _⟩ => simp [rat_sub_mul, rat_sub_self, Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero]
  have hpair : ∀ x y z w : Rat, (x + y) - (z + w) = (x - z) + (y - w) := by
    intro x y z w
    simp only [rat_sub_eq, Rat.neg_add]
    rw [Rat.add_assoc x y, Rat.add_comm y (-z + -w), Rat.add_assoc (-z),
      Rat.add_comm (-w) y, ← Rat.add_assoc x (-z)]
  funext i j k
  simp only [rowLin, polyLin, polySub, polyAdd, polySmul]
  rw [← hrow 0, ← hrow 1, ← hrow 2, rat_sub_mul, rat_sub_mul, rat_sub_mul]
  simp only [Rat.mul_add, Rat.mul_assoc]
  rw [hpair, hpair]

/-- Eigenvector predicate `bsMat C w r * z = rowLin U r · z` for all `r : Fin 3`. -/
private def IsEigVec (C : Fin 3 → Fin 3 → Rat) (w : List (Fin 3)) (U : Mat 3 3 Rat)
    (z : Fin (bsDim w) → Poly3) : Prop :=
  ∀ r : Fin 3, ∀ i : Fin (bsDim w),
    sumFinPoly (fun j => polyMul (bsMat C w r i j) (z j)) = polyMul (rowLin U r) (z i)

/-- Inductive non-matching orbit condition ensuring `bsMat C w` has no `U`-eigenvector. -/
private def NoOrbitMatch (C : Fin 3 → Fin 3 → Rat) : List (Fin 3) → Mat 3 3 Rat → Prop
  | [], U => ∃ r c : Fin 3, U r c ≠ idMat3 r c
  | s :: w, U =>
    (U s 0 ≠ 0 ∨ U s 1 ≠ 0 ∨ U s 2 ≠ 0) ∧
    NoOrbitMatch C w U ∧
    NoOrbitMatch C w (matMulRat (reflMat C s) U)

/-- Inductive eigenvector descent: if `U` does not match any subword of `w`,
    then `bsMat C w` has no nonzero `U`-eigenvector. -/
private theorem bsMat_eigvec_zero (C : Fin 3 → Fin 3 → Rat) (hC : ∀ s : Fin 3, C s s = 2)
    (w : List (Fin 3)) :
    ∀ (U : Mat 3 3 Rat) (z : Fin (bsDim w) → Poly3),
      NoOrbitMatch C w U → IsEigVec C w U z → ∀ i, z i = polyZero := by
  induction w with
  | nil =>
    intro U z hno heig i
    match i with
    | ⟨0, _⟩ =>
      rcases hno with ⟨r, c, hne⟩
      have hr : polyMul (polyVar r) (z 0) = polyMul (rowLin U r) (z 0) := by
        have h := heig r 0
        simp only [bsMat, sumFinPoly, polyZero_add] at h
        exact h
      have hdiff : polyMul (polySub (rowLin U r) (polyVar r)) (z 0) = polyZero := by
        rw [polySub_mul, hr, polySub_self]
      rw [rowLin_sub_var] at hdiff
      have hnz : U r 0 - idMat3 r 0 ≠ 0 ∨ U r 1 - idMat3 r 1 ≠ 0 ∨ U r 2 - idMat3 r 2 ≠ 0 := by
        have hsub : U r c - idMat3 r c ≠ 0 := by
          intro h0
          have := rat_sub_add_cancel (U r c) (idMat3 r c)
          rw [h0, Rat.zero_add] at this
          exact hne this.symm
        match c with
        | ⟨0, _⟩ => exact Or.inl hsub
        | ⟨1, _⟩ => exact Or.inr (Or.inl hsub)
        | ⟨2, _⟩ => exact Or.inr (Or.inr hsub)
      exact polyLin_mul_eq_zero hnz hdiff
  | cons s w ih =>
    intro U z hno heig
    rcases hno with ⟨hUs, hno1, hno2⟩
    let M := bsMat C w
    let zTop : Fin (bsDim w) → Poly3 := fun i => z ⟨i.val, by simp only [bsDim]; omega⟩
    let zBot : Fin (bsDim w) → Poly3 := fun i => z ⟨bsDim w + i.val, by simp only [bsDim]; omega⟩
    let mv (A : Mat (bsDim w) (bsDim w) Poly3) (v : Fin (bsDim w) → Poly3) : Fin (bsDim w) → Poly3 :=
      fun i => sumFinPoly fun j => polyMul (A i j) (v j)
    have htop : ∀ r i,
        polyAdd (polySub (mv (M r) zTop i) (polySmul (C s r / 2) (mv (M s) zTop i)))
          (polySmul (C s r / 2) (zBot i)) =
        polyMul (rowLin U r) (zTop i) := by
      intro r i
      have h := heig r ⟨i.val, by simp only [bsDim]; omega⟩
      rw [sumFinPoly_split2 (bsDim w)] at h
      have h1 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsMat C (s :: w) r ⟨i.val, by simp only [bsDim]; omega⟩ ⟨t.val, by simp only [bsDim]; omega⟩)
            (z ⟨t.val, by simp only [bsDim]; omega⟩)) =
          polySub (mv (M r) zTop i) (polySmul (C s r / 2) (mv (M s) zTop i)) := by
        simp only [mv, ← sumFinPoly_smul, ← sumFinPoly_sub]
        apply sumFinPoly_congr; intro t
        have hi : i.val < bsDim w := i.isLt
        have ht : t.val < bsDim w := t.isLt
        simp only [bsMat, bsStepPoly, hi, ht, ↓reduceDIte, polySub_mul, polySmul_mul_left, M, zTop]
      have h2 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsMat C (s :: w) r ⟨i.val, by simp only [bsDim]; omega⟩ ⟨bsDim w + t.val, by simp only [bsDim]; omega⟩)
            (z ⟨bsDim w + t.val, by simp only [bsDim]; omega⟩)) =
          polySmul (C s r / 2) (zBot i) := by
        rw [sumFinPoly_single i]
        · have hi : i.val < bsDim w := i.isLt
          have hdt : ¬(bsDim w + i.val < bsDim w) := by omega
          have hsub : bsDim w + i.val - bsDim w = i.val := Nat.add_sub_cancel_left (bsDim w) i.val
          simp only [bsMat, bsStepPoly, hi, hdt, ↓reduceDIte, hsub, ↓reduceIte, polyConst_mul, zBot]
        · intro t ht
          have hi : i.val < bsDim w := i.isLt
          have hdt : ¬(bsDim w + t.val < bsDim w) := by omega
          have hne : i.val ≠ bsDim w + t.val - bsDim w := by
            rw [Nat.add_sub_cancel_left]
            intro heq; apply ht; exact Fin.ext heq.symm
          simp only [bsMat, bsStepPoly, hi, hdt, ↓reduceDIte, hne, ↓reduceIte, polyZero_mul]
      rw [h1, h2] at h
      exact h
    have hbot : ∀ r i,
        polyAdd (polySmul (C s r / 2) (mv (matMulPoly (M s) (M s)) zTop i))
          (polySub (mv (M r) zBot i) (polySmul (C s r / 2) (mv (M s) zBot i))) =
        polyMul (rowLin U r) (zBot i) := by
      intro r i
      have h := heig r ⟨bsDim w + i.val, by simp only [bsDim]; omega⟩
      rw [sumFinPoly_split2 (bsDim w)] at h
      have h1 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsMat C (s :: w) r ⟨bsDim w + i.val, by simp only [bsDim]; omega⟩ ⟨t.val, by simp only [bsDim]; omega⟩)
            (z ⟨t.val, by simp only [bsDim]; omega⟩)) =
          polySmul (C s r / 2) (mv (matMulPoly (M s) (M s)) zTop i) := by
        simp only [mv, ← sumFinPoly_smul]
        apply sumFinPoly_congr; intro t
        have hdi : ¬(bsDim w + i.val < bsDim w) := by omega
        have ht : t.val < bsDim w := t.isLt
        have hsub : bsDim w + i.val - bsDim w = i.val := Nat.add_sub_cancel_left (bsDim w) i.val
        simp only [bsMat, bsStepPoly, hdi, ht, ↓reduceDIte, hsub, polySmul_mul_left, M, zTop]
      have h2 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsMat C (s :: w) r ⟨bsDim w + i.val, by simp only [bsDim]; omega⟩ ⟨bsDim w + t.val, by simp only [bsDim]; omega⟩)
            (z ⟨bsDim w + t.val, by simp only [bsDim]; omega⟩)) =
          polySub (mv (M r) zBot i) (polySmul (C s r / 2) (mv (M s) zBot i)) := by
        simp only [mv, ← sumFinPoly_smul, ← sumFinPoly_sub]
        apply sumFinPoly_congr; intro t
        have hdi : ¬(bsDim w + i.val < bsDim w) := by omega
        have hdt : ¬(bsDim w + t.val < bsDim w) := by omega
        have hsubi : bsDim w + i.val - bsDim w = i.val := Nat.add_sub_cancel_left (bsDim w) i.val
        have hsubt : bsDim w + t.val - bsDim w = t.val := Nat.add_sub_cancel_left (bsDim w) t.val
        simp only [bsMat, bsStepPoly, hdi, hdt, ↓reduceDIte, hsubi, hsubt,
          polySub_mul, polySmul_mul_left, M, zBot]
      rw [h1, h2] at h
      exact h
    have hzBot_eq : ∀ i, zBot i = polyMul (rowLin U s) (zTop i) := by
      intro i
      have hs := htop s i
      rw [hC s, rat_two_div_two, polySmul_one, polySmul_one, polySub_self, polyZero_add] at hs
      exact hs
    have hmv_assoc : ∀ (A B : Mat (bsDim w) (bsDim w) Poly3) (v : Fin (bsDim w) → Poly3) (i : Fin (bsDim w)),
        mv A (mv B v) i = mv (matMulPoly A B) v i := by
      intro A B v i
      simp only [mv, matMulPoly]
      rw [sumFinPoly_congr (fun t => (sumFinPoly_mul_left _ _).symm)]
      rw [sumFinPoly_comm]
      apply sumFinPoly_congr; intro j
      rw [← sumFinPoly_mul_right]
      apply sumFinPoly_congr; intro t
      exact (polyMul_assoc _ _ _).symm
    have hmv_mul : ∀ (A : Mat (bsDim w) (bsDim w) Poly3) (p : Poly3) (v : Fin (bsDim w) → Poly3) (i : Fin (bsDim w)),
        mv A (fun j => polyMul p (v j)) i = polyMul p (mv A v i) := by
      intro A p v i
      simp only [mv, ← sumFinPoly_mul_left]
      apply sumFinPoly_congr; intro j
      rw [polyMul_comm (A i j), polyMul_assoc, polyMul_comm (v j)]
    have hmv_add : ∀ (A : Mat (bsDim w) (bsDim w) Poly3) (u v : Fin (bsDim w) → Poly3) (i : Fin (bsDim w)),
        mv A (fun j => polyAdd (u j) (v j)) i = polyAdd (mv A u i) (mv A v i) := by
      intro A u v i
      simp only [mv, ← sumFinPoly_add]
      apply sumFinPoly_congr; intro j
      exact polyMul_add _ _ _
    have hmv_sub : ∀ (A : Mat (bsDim w) (bsDim w) Poly3) (u v : Fin (bsDim w) → Poly3) (i : Fin (bsDim w)),
        mv A (fun j => polySub (u j) (v j)) i = polySub (mv A u i) (mv A v i) := by
      intro A u v i
      simp only [mv, ← sumFinPoly_sub]
      apply sumFinPoly_congr; intro j
      exact polyMul_sub _ _ _
    have hmv_smul : ∀ (A : Mat (bsDim w) (bsDim w) Poly3) (c : Rat) (v : Fin (bsDim w) → Poly3) (i : Fin (bsDim w)),
        mv A (fun j => polySmul c (v j)) i = polySmul c (mv A v i) := by
      intro A c v i
      simp only [mv, ← sumFinPoly_smul]
      apply sumFinPoly_congr; intro j
      exact polySmul_mul_right _ _ _
    have hMs2 : ∀ i, mv (M s) (mv (M s) zTop) i =
        polyMul (rowLin U s) (polyMul (rowLin U s) (zTop i)) := by
      intro i
      have hs := hbot s i
      rw [hC s, rat_two_div_two, polySmul_one, polySmul_one, polySub_self, polyAdd_zero, hzBot_eq i] at hs
      rw [hmv_assoc, hs]
    have hcomm_mv : ∀ r i, mv (M r) (mv (M s) zTop) i = mv (M s) (mv (M r) zTop) i := by
      intro r i
      rw [hmv_assoc, hmv_assoc, (part1 C w).1 r s]
    let vecA : Fin (bsDim w) → Poly3 := fun i => polyAdd (mv (M s) zTop i) (polyMul (rowLin U s) (zTop i))
    let vecB : Fin (bsDim w) → Poly3 := fun i => polySub (mv (M s) zTop i) (polyMul (rowLin U s) (zTop i))
    have htop' : ∀ r i,
        mv (M r) zTop i =
        polyAdd (polyMul (rowLin U r) (zTop i)) (polySmul (C s r / 2) (vecB i)) := by
      intro r i
      have h := htop r i
      rw [hzBot_eq i] at h
      funext a b c
      have he := congrFun (congrFun (congrFun h a) b) c
      simp only [vecB, polyAdd, polySub, polySmul] at he ⊢
      rw [← he, rat_mul_sub]
      simp only [rat_sub_eq]
      rw [Rat.add_assoc, Rat.add_assoc]
      have hmid : (-(C s r / 2 * mv (M s) zTop i a b c) +
          (C s r / 2 * polyMul (rowLin U s) (zTop i) a b c +
          (C s r / 2 * mv (M s) zTop i a b c +
           -(C s r / 2 * polyMul (rowLin U s) (zTop i) a b c)))) = 0 := by
        rw [Rat.add_comm (C s r / 2 * mv (M s) zTop i a b c), ← Rat.add_assoc,
          Rat.add_assoc (-(C s r / 2 * mv (M s) zTop i a b c)),
          ← Rat.add_assoc (C s r / 2 * polyMul (rowLin U s) (zTop i) a b c),
          Rat.add_neg_cancel, Rat.zero_add, Rat.neg_add_cancel]
      rw [hmid, Rat.add_zero]
    have hMsB : ∀ i, mv (M s) vecB i =
        polySmul (-1) (polyMul (rowLin U s) (vecB i)) := by
      intro i
      simp only [vecB, hmv_sub, hmv_mul, hMs2 i, polyMul_sub]
      funext a b c
      simp only [polySub, polySmul, rat_sub_eq, Rat.neg_mul, Rat.one_mul, Rat.neg_add, Rat.neg_neg]
      exact Rat.add_comm _ _
    have hMsMr : ∀ r i, mv (M s) (mv (M r) zTop) i =
        polySub (polyMul (rowLin U r) (mv (M s) zTop i))
          (polySmul (C s r / 2) (polyMul (rowLin U s) (vecB i))) := by
      intro r i
      have hfun : mv (M r) zTop = fun j =>
          polyAdd (polyMul (rowLin U r) (zTop j)) (polySmul (C s r / 2) (vecB j)) :=
        funext (htop' r)
      rw [hfun, hmv_add, hmv_mul, hmv_smul, hMsB i, polySmul_smul]
      funext a b c
      simp only [polyAdd, polySub, polySmul, rat_sub_eq, Rat.mul_neg, Rat.mul_one, Rat.neg_mul]
    have hA_eig : IsEigVec C w U vecA := by
      intro r i
      show mv (M r) vecA i = polyMul (rowLin U r) (vecA i)
      simp only [vecA, hmv_add, hmv_mul, hcomm_mv r i, hMsMr r i, htop' r i,
        polyMul_add, polySmul_mul_right]
      rw [polyMul_comm (rowLin U s) (polyMul (rowLin U r) (zTop i)),
        polyMul_assoc (rowLin U r) (zTop i) (rowLin U s),
        polyMul_comm (zTop i) (rowLin U s)]
      funext a b c
      simp only [polyAdd, polySub, polySmul, rat_sub_eq]
      rw [Rat.add_assoc, ← Rat.add_assoc (-(C s r / 2 * _)), Rat.add_comm (-(C s r / 2 * _)),
        Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    have hA_zero : ∀ i, vecA i = polyZero := ih U vecA hno1 hA_eig
    have hB_eig : IsEigVec C w (matMulRat (reflMat C s) U) vecB := by
      intro r i
      show mv (M r) vecB i = polyMul (rowLin (matMulRat (reflMat C s) U) r) (vecB i)
      rw [← rowLin_reflStep C U s r, polySub_mul, polySmul_mul_left]
      simp only [vecB, hmv_sub, hmv_mul, hcomm_mv r i, hMsMr r i, htop' r i,
        polyMul_add, polySmul_mul_right, polyMul_sub]
      rw [polyMul_comm (rowLin U s) (polyMul (rowLin U r) (zTop i)),
        polyMul_assoc (rowLin U r) (zTop i) (rowLin U s),
        polyMul_comm (zTop i) (rowLin U s)]
      funext a b c
      simp only [polyAdd, polySub, polySmul, rat_sub_eq, Rat.neg_add]
      have hhalf : C s r / 2 * (polyMul (rowLin U s) (mv (M s) zTop i) a b c +
            -polyMul (rowLin U s) (polyMul (rowLin U s) (zTop i)) a b c) +
          C s r / 2 * (polyMul (rowLin U s) (mv (M s) zTop i) a b c +
            -polyMul (rowLin U s) (polyMul (rowLin U s) (zTop i)) a b c) =
          C s r * (polyMul (rowLin U s) (mv (M s) zTop i) a b c +
            -polyMul (rowLin U s) (polyMul (rowLin U s) (zTop i)) a b c) := by
        rw [← Rat.add_mul, rat_half_add_half]
      rw [← hhalf, Rat.neg_add, Rat.add_assoc, Rat.add_assoc]
      congr 1
      rw [← Rat.add_assoc, Rat.add_comm (-(C s r / 2 * _)), Rat.add_assoc]
    have hB_zero : ∀ i, vecB i = polyZero := ih (matMulRat (reflMat C s) U) vecB hno2 hB_eig
    have hzTop_zero : ∀ i, zTop i = polyZero := by
      intro i
      have hdiff : polySub (vecA i) (vecB i) = polyZero := by
        rw [hA_zero i, hB_zero i, polySub_self]
      have h2lam : polySub (vecA i) (vecB i) =
          polyMul (polyLin (2 * U s 0) (2 * U s 1) (2 * U s 2)) (zTop i) := by
        have hlin2 : polyLin (2 * U s 0) (2 * U s 1) (2 * U s 2) = polySmul 2 (rowLin U s) := by
          funext a b c
          simp only [polyLin, rowLin, polyAdd, polySmul, Rat.mul_add, Rat.mul_assoc]
        rw [hlin2, polySmul_mul_left]
        funext a b c
        simp only [vecA, vecB, polyAdd, polySub, polySmul, rat_sub_eq, Rat.neg_add, Rat.neg_neg]
        have htwo : (2 : Rat) * polyMul (rowLin U s) (zTop i) a b c =
            polyMul (rowLin U s) (zTop i) a b c + polyMul (rowLin U s) (zTop i) a b c := by
          have : (2 : Rat) = 1 + 1 := Rat.intCast_add 1 1
          rw [this, Rat.add_mul, Rat.one_mul]
        rw [htwo, Rat.add_assoc, ← Rat.add_assoc (polyMul (rowLin U s) (zTop i) a b c),
          Rat.add_comm (polyMul (rowLin U s) (zTop i) a b c) (-(mv (M s) zTop i a b c)),
          ← Rat.add_assoc (mv (M s) zTop i a b c), ← Rat.add_assoc (mv (M s) zTop i a b c),
          Rat.add_neg_cancel, Rat.zero_add]
      rw [h2lam] at hdiff
      have hnz2 : 2 * U s 0 ≠ 0 ∨ 2 * U s 1 ≠ 0 ∨ 2 * U s 2 ≠ 0 := by
        have h2 : (2 : Rat) ≠ 0 := by decide
        rcases hUs with h0 | h1 | h2'
        · exact Or.inl (fun hm => h0 (rat_mul_eq_zero_left h2 hm))
        · exact Or.inr (Or.inl (fun hm => h1 (rat_mul_eq_zero_left h2 hm)))
        · exact Or.inr (Or.inr (fun hm => h2' (rat_mul_eq_zero_left h2 hm)))
      exact polyLin_mul_eq_zero hnz2 hdiff
    intro i
    have hilt : i.val < 2 * bsDim w := i.isLt
    by_cases hi : i.val < bsDim w
    · exact hzTop_zero ⟨i.val, hi⟩
    · have hi' : i = ⟨bsDim w + (i.val - bsDim w), by simp only [bsDim]; omega⟩ := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi)).symm
      rw [hi']
      show zBot ⟨i.val - bsDim w, by omega⟩ = polyZero
      rw [hzBot_eq, hzTop_zero, polyMul_zero]

/-- Eigenvalue matrix `bsEigMat C w bits` for the twisted-diagonal eigenvector of `BS(w)`. -/
private def bsEigMat (C : Fin 3 → Fin 3 → Rat) : List (Fin 3) → Nat → Mat 3 3 Rat
  | [], _ => idMat3
  | s :: w, bits =>
    let U := bsEigMat C w (bits / 2)
    if bits % 2 = 0 then U else matMulRat (reflMat C s) U

/-- Twisted-diagonal eigenvector `bsEig C w bits : Fin (bsDim w) → Poly3` of `bsMat C w`. -/
private def bsEig (C : Fin 3 → Fin 3 → Rat) : (w : List (Fin 3)) → Nat → (Fin (bsDim w) → Poly3)
  | [], _ => fun _ => polyConst 1
  | s :: w, bits =>
    let v := bsEig C w (bits / 2)
    let lam := rowLin (bsEigMat C w (bits / 2)) s
    fun i =>
      have hilt : i.val < 2 * bsDim w := i.isLt
      if hi : i.val < bsDim w then v ⟨i.val, hi⟩
      else
        if bits % 2 = 0 then polyMul lam (v ⟨i.val - bsDim w, by omega⟩)
        else polySmul (-1) (polyMul lam (v ⟨i.val - bsDim w, by omega⟩))

/-- `bsEig C w bits` is a genuine eigenvector of `bsMat C w r` with eigenvalue `bsEigMat C w bits`. -/
private theorem bsEig_isEigVec (C : Fin 3 → Fin 3 → Rat) (w : List (Fin 3)) :
    ∀ bits : Nat, IsEigVec C w (bsEigMat C w bits) (bsEig C w bits) := by
  induction w with
  | nil =>
    intro bits r i
    match i with
    | ⟨0, _⟩ =>
      simp only [bsMat, bsEig, bsEigMat, sumFinPoly, polyZero_add, rowLin_idMat3]
  | cons s w ih =>
    intro bits r i
    have hilt : i.val < 2 * bsDim w := i.isLt
    let M := bsMat C w
    let U := bsEigMat C w (bits / 2)
    let v := bsEig C w (bits / 2)
    let lam := rowLin U s
    have hv := ih (bits / 2)
    have hM2v : ∀ a : Fin (bsDim w),
        sumFinPoly (fun t : Fin (bsDim w) => polyMul (matMulPoly (M s) (M s) a t) (v t)) =
        polyMul lam (polyMul lam (v a)) := by
      intro a
      simp only [matMulPoly]
      rw [sumFinPoly_congr (fun t => (sumFinPoly_mul_right _ _).symm)]
      rw [sumFinPoly_comm]
      rw [sumFinPoly_congr (fun k => by
        rw [sumFinPoly_congr (fun t => polyMul_assoc _ _ _), sumFinPoly_mul_left, hv s k])]
      rw [sumFinPoly_congr (fun k => by
        rw [polyMul_comm (M s a k), polyMul_assoc, polyMul_comm (v k)])]
      rw [sumFinPoly_mul_left, hv s a]
    rw [sumFinPoly_split2 (bsDim w)]
    by_cases hi : i.val < bsDim w
    · have h1 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsMat C (s :: w) r i ⟨t.val, by simp only [bsDim]; omega⟩)
            (bsEig C (s :: w) bits ⟨t.val, by simp only [bsDim]; omega⟩)) =
          polySub (polyMul (rowLin U r) (v ⟨i.val, hi⟩))
            (polySmul (C s r / 2) (polyMul lam (v ⟨i.val, hi⟩))) := by
        have hstep : sumFinPoly (fun t : Fin (bsDim w) =>
            polyMul (bsMat C (s :: w) r i ⟨t.val, by simp only [bsDim]; omega⟩)
              (bsEig C (s :: w) bits ⟨t.val, by simp only [bsDim]; omega⟩)) =
            polySub (sumFinPoly (fun t : Fin (bsDim w) => polyMul (M r ⟨i.val, hi⟩ t) (v t)))
              (polySmul (C s r / 2) (sumFinPoly (fun t : Fin (bsDim w) => polyMul (M s ⟨i.val, hi⟩ t) (v t)))) := by
          rw [← sumFinPoly_smul, ← sumFinPoly_sub]
          apply sumFinPoly_congr; intro t
          have ht : t.val < bsDim w := t.isLt
          simp only [bsMat, bsStepPoly, bsEig, hi, ht, ↓reduceDIte, polySub_mul, polySmul_mul_left, M, v]
        rw [hstep, hv r ⟨i.val, hi⟩, hv s ⟨i.val, hi⟩]
      have h2 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsMat C (s :: w) r i ⟨bsDim w + t.val, by simp only [bsDim]; omega⟩)
            (bsEig C (s :: w) bits ⟨bsDim w + t.val, by simp only [bsDim]; omega⟩)) =
          polySmul (C s r / 2)
            (if bits % 2 = 0 then polyMul lam (v ⟨i.val, hi⟩)
             else polySmul (-1) (polyMul lam (v ⟨i.val, hi⟩))) := by
        rw [sumFinPoly_single ⟨i.val, hi⟩]
        · have hdt : ¬(bsDim w + i.val < bsDim w) := by omega
          have hsub : bsDim w + i.val - bsDim w = i.val := Nat.add_sub_cancel_left (bsDim w) i.val
          simp only [bsMat, bsStepPoly, bsEig, hi, hdt, ↓reduceDIte, hsub, ↓reduceIte, polyConst_mul, lam, v, U]
        · intro t ht
          have hdt : ¬(bsDim w + t.val < bsDim w) := by omega
          have hne : i.val ≠ bsDim w + t.val - bsDim w := by
            rw [Nat.add_sub_cancel_left]
            intro heq; apply ht; exact Fin.ext heq.symm
          simp only [bsMat, bsStepPoly, hi, hdt, ↓reduceDIte, hne, ↓reduceIte, polyZero_mul]
      rw [h1, h2]
      by_cases hb : bits % 2 = 0
      · simp only [bsEigMat, bsEig, hi, hb, ↓reduceDIte, ↓reduceIte, U, v]
        exact polySub_add_cancel _ _
      · simp only [bsEigMat, bsEig, hi, hb, ↓reduceDIte, ↓reduceIte, U, v]
        rw [← rowLin_reflStep C U s r, polySub_mul, polySmul_mul_left]
        funext a b c
        simp only [polyAdd, polySub, polySmul, rat_sub_eq, Rat.mul_neg, Rat.one_mul, Rat.neg_mul, lam]
        have hhalf : C s r / 2 * polyMul (rowLin U s) (v ⟨i.val, hi⟩) a b c +
            C s r / 2 * polyMul (rowLin U s) (v ⟨i.val, hi⟩) a b c =
            C s r * polyMul (rowLin U s) (v ⟨i.val, hi⟩) a b c := by
          rw [← Rat.add_mul, rat_half_add_half]
        rw [Rat.add_assoc, ← Rat.neg_add, hhalf]
    · have hi' : i.val - bsDim w < bsDim w := by omega
      have h1 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsMat C (s :: w) r i ⟨t.val, by simp only [bsDim]; omega⟩)
            (bsEig C (s :: w) bits ⟨t.val, by simp only [bsDim]; omega⟩)) =
          polySmul (C s r / 2) (polyMul lam (polyMul lam (v ⟨i.val - bsDim w, hi'⟩))) := by
        rw [← hM2v ⟨i.val - bsDim w, hi'⟩, ← sumFinPoly_smul]
        apply sumFinPoly_congr; intro t
        have ht : t.val < bsDim w := t.isLt
        simp only [bsMat, bsStepPoly, bsEig, hi, ht, ↓reduceDIte, polySmul_mul_left, M, v]
      have h2 : sumFinPoly (fun t : Fin (bsDim w) =>
          polyMul (bsMat C (s :: w) r i ⟨bsDim w + t.val, by simp only [bsDim]; omega⟩)
            (bsEig C (s :: w) bits ⟨bsDim w + t.val, by simp only [bsDim]; omega⟩)) =
          let sgn : Rat := if bits % 2 = 0 then 1 else -1
          polySmul sgn (polySub (polyMul (rowLin U r) (polyMul lam (v ⟨i.val - bsDim w, hi'⟩)))
            (polySmul (C s r / 2) (polyMul lam (polyMul lam (v ⟨i.val - bsDim w, hi'⟩))))) := by
        have hsgn : ∀ t : Fin (bsDim w), bsEig C (s :: w) bits ⟨bsDim w + t.val, by simp only [bsDim]; omega⟩ =
            polySmul (if bits % 2 = 0 then 1 else -1) (polyMul lam (v t)) := by
          intro t
          have hdt : ¬(bsDim w + t.val < bsDim w) := by omega
          have hsub : bsDim w + t.val - bsDim w = t.val := Nat.add_sub_cancel_left (bsDim w) t.val
          simp only [bsEig, hdt, ↓reduceDIte, hsub, lam, v, U]
          split
          · exact (polySmul_one _).symm
          · rfl
        rw [sumFinPoly_congr (fun t => by rw [hsgn t, polySmul_mul_right]), sumFinPoly_smul]
        congr 1
        have hstep : sumFinPoly (fun t : Fin (bsDim w) =>
            polyMul (bsMat C (s :: w) r i ⟨bsDim w + t.val, by simp only [bsDim]; omega⟩) (polyMul lam (v t))) =
            polySub (sumFinPoly (fun t : Fin (bsDim w) => polyMul (M r ⟨i.val - bsDim w, hi'⟩ t) (polyMul lam (v t))))
              (polySmul (C s r / 2) (sumFinPoly (fun t : Fin (bsDim w) => polyMul (M s ⟨i.val - bsDim w, hi'⟩ t) (polyMul lam (v t))))) := by
          rw [← sumFinPoly_smul, ← sumFinPoly_sub]
          apply sumFinPoly_congr; intro t
          have hdt : ¬(bsDim w + t.val < bsDim w) := by omega
          have hsub : bsDim w + t.val - bsDim w = t.val := Nat.add_sub_cancel_left (bsDim w) t.val
          simp only [bsMat, bsStepPoly, hi, hdt, ↓reduceDIte, hsub, polySub_mul, polySmul_mul_left, M]
        rw [hstep]
        have hmv_lam : ∀ q : Fin 3,
            sumFinPoly (fun t : Fin (bsDim w) => polyMul (M q ⟨i.val - bsDim w, hi'⟩ t) (polyMul lam (v t))) =
            polyMul (rowLin U q) (polyMul lam (v ⟨i.val - bsDim w, hi'⟩)) := by
          intro q
          rw [sumFinPoly_congr (fun t => by rw [polyMul_comm (M q _ t), polyMul_assoc, polyMul_comm (v t)])]
          rw [sumFinPoly_mul_left, hv q ⟨i.val - bsDim w, hi'⟩,
            polyMul_comm lam, polyMul_assoc, polyMul_comm (v _) lam]
        rw [hmv_lam r, hmv_lam s]
      rw [h1, h2]
      by_cases hb : bits % 2 = 0
      · simp only [bsEigMat, bsEig, hi, hb, ↓reduceDIte, ↓reduceIte, polySmul_one, U, v, lam]
        rw [polyAdd_comm]
        exact polySub_add_cancel _ _
      · simp only [bsEigMat, bsEig, hi, hb, ↓reduceDIte, ↓reduceIte, U, v, lam]
        rw [← rowLin_reflStep C U s r, polySmul_mul_right, polySub_mul, polySmul_mul_left]
        funext a b c
        simp only [polyAdd, polySub, polySmul, rat_sub_eq, Rat.neg_mul, Rat.one_mul,
          Rat.neg_add, Rat.neg_neg]
        have hhalf : C s r / 2 * polyMul (rowLin U s) (polyMul (rowLin U s) (v ⟨i.val - bsDim w, hi'⟩)) a b c +
            C s r / 2 * polyMul (rowLin U s) (polyMul (rowLin U s) (v ⟨i.val - bsDim w, hi'⟩)) a b c =
            C s r * polyMul (rowLin U s) (polyMul (rowLin U s) (v ⟨i.val - bsDim w, hi'⟩)) a b c := by
          rw [← Rat.add_mul, rat_half_add_half]
        rw [Rat.add_comm (-(polyMul (rowLin U r) _ a b c)), ← Rat.add_assoc, hhalf, Rat.add_comm]

/-- Any `(R, R)`-bimodule homomorphism sends `U`-eigenvectors of `BS(u)` to `U`-eigenvectors of `BS(w)`. -/
private theorem bimHom_eigvec {C : Fin 3 → Fin 3 → Rat} {w u : List (Fin 3)}
    {F : Mat (bsDim w) (bsDim u) Poly3} (hF : IsBimHom C w u F)
    {U : Mat 3 3 Rat} {v : Fin (bsDim u) → Poly3} (hv : IsEigVec C u U v) :
    IsEigVec C w U (fun i => sumFinPoly fun j => polyMul (F i j) (v j)) := by
  intro r i
  rw [sumFinPoly_congr (fun t => (sumFinPoly_mul_left _ _).symm)]
  rw [sumFinPoly_comm]
  rw [sumFinPoly_congr (fun j => by
    rw [sumFinPoly_congr (fun t => (polyMul_assoc _ _ _).symm), sumFinPoly_mul_right])]
  have hint : ∀ j, sumFinPoly (fun t => polyMul (bsMat C w r i t) (F t j)) =
      sumFinPoly (fun k => polyMul (F i k) (bsMat C u r k j)) := fun j =>
    (congrFun (congrFun (hF.2 r) i) j).symm
  rw [sumFinPoly_congr (fun j => by rw [hint j])]
  rw [sumFinPoly_congr (fun j => (sumFinPoly_mul_right _ _).symm)]
  rw [sumFinPoly_comm]
  rw [sumFinPoly_congr (fun k => by
    rw [sumFinPoly_congr (fun j => polyMul_assoc _ _ _), sumFinPoly_mul_left, hv r k,
      polyMul_comm (F i k), polyMul_assoc, polyMul_comm (v k)])]
  rw [sumFinPoly_mul_left]

/-! ### Integer Bridge for `bsEigMat`, `NoOrbitMatch`, and `bsEigLin2` -/

private def bsEigMatZ : List (Fin 3) → Nat → Mat 3 3 Int
  | [], _ => idMat3Z
  | s :: w, bits =>
    let U := bsEigMatZ w (bits / 2)
    if bits % 2 = 0 then U else matMulInt (reflMatZ s) U

private theorem bsEigMatZ_cast (w : List (Fin 3)) :
    ∀ (bits : Nat) (i j : Fin 3),
      ((bsEigMatZ w bits i j : Int) : Rat) = bsEigMat cartanUniv w bits i j := by
  induction w with
  | nil => intro _ i j; exact idMat3Z_cast i j
  | cons s w ih =>
    intro bits i j
    simp only [bsEigMatZ, bsEigMat]
    split
    · exact ih (bits / 2) i j
    · rw [matMulInt_cast]
      have hr : (fun a b => (reflMatZ s a b : Rat)) = reflMat cartanUniv s :=
        funext fun a => funext fun b => reflMatZ_cast s a b
      have hu : (fun a b => (bsEigMatZ w (bits / 2) a b : Rat)) = bsEigMat cartanUniv w (bits / 2) :=
        funext fun a => funext fun b => ih (bits / 2) a b
      rw [hr, hu]

private def NoOrbitMatchZ : List (Fin 3) → Mat 3 3 Int → Prop
  | [], U => ∃ r c : Fin 3, U r c ≠ idMat3Z r c
  | s :: w, U =>
    (U s 0 ≠ 0 ∨ U s 1 ≠ 0 ∨ U s 2 ≠ 0) ∧
    NoOrbitMatchZ w U ∧
    NoOrbitMatchZ w (matMulInt (reflMatZ s) U)

private theorem noOrbitMatchZ_sound (w : List (Fin 3)) :
    ∀ (U : Mat 3 3 Int), NoOrbitMatchZ w U → NoOrbitMatch cartanUniv w (fun i j => (U i j : Rat)) := by
  induction w with
  | nil =>
    intro U ⟨r, c, hne⟩
    refine ⟨r, c, fun heq => hne ?_⟩
    rw [← idMat3Z_cast] at heq
    exact Rat.intCast_inj.mp heq
  | cons s w ih =>
    intro U ⟨hUs, h1, h2⟩
    refine ⟨?_, ih U h1, ?_⟩
    · rcases hUs with h0 | h1' | h2'
      · exact Or.inl (fun heq => h0 (Rat.intCast_inj.mp heq))
      · exact Or.inr (Or.inl (fun heq => h1' (Rat.intCast_inj.mp heq)))
      · exact Or.inr (Or.inr (fun heq => h2' (Rat.intCast_inj.mp heq)))
    · have hih := ih (matMulInt (reflMatZ s) U) h2
      have hm : (fun i j => ((matMulInt (reflMatZ s) U i j : Int) : Rat)) =
          matMulRat (reflMat cartanUniv s) (fun i j => (U i j : Rat)) := by
        funext i j
        rw [matMulInt_cast]
        have hr : (fun a b => (reflMatZ s a b : Rat)) = reflMat cartanUniv s :=
          funext fun a => funext fun b => reflMatZ_cast s a b
        rw [hr]
      rw [← hm]
      exact hih

private theorem noOrbitMatch_3 :
    NoOrbitMatch cartanUniv [2, 1, 0] (bsEigMat cartanUniv [0, 1, 2] 3) := by
  have hZ : NoOrbitMatchZ [2, 1, 0] (bsEigMatZ [0, 1, 2] 3) := by
    simp only [NoOrbitMatchZ]; decide
  have hs := noOrbitMatchZ_sound [2, 1, 0] (bsEigMatZ [0, 1, 2] 3) hZ
  have hm : (fun i j => ((bsEigMatZ [0, 1, 2] 3 i j : Int) : Rat)) = bsEigMat cartanUniv [0, 1, 2] 3 :=
    funext fun i => funext fun j => bsEigMatZ_cast [0, 1, 2] 3 i j
  rw [← hm]; exact hs

private theorem noOrbitMatch_5 :
    NoOrbitMatch cartanUniv [2, 1, 0] (bsEigMat cartanUniv [0, 1, 2] 5) := by
  have hZ : NoOrbitMatchZ [2, 1, 0] (bsEigMatZ [0, 1, 2] 5) := by
    simp only [NoOrbitMatchZ]; decide
  have hs := noOrbitMatchZ_sound [2, 1, 0] (bsEigMatZ [0, 1, 2] 5) hZ
  have hm : (fun i j => ((bsEigMatZ [0, 1, 2] 5 i j : Int) : Rat)) = bsEigMat cartanUniv [0, 1, 2] 5 :=
    funext fun i => funext fun j => bsEigMatZ_cast [0, 1, 2] 5 i j
  rw [← hm]; exact hs

private theorem noOrbitMatch_6 :
    NoOrbitMatch cartanUniv [2, 1, 0] (bsEigMat cartanUniv [0, 1, 2] 6) := by
  have hZ : NoOrbitMatchZ [2, 1, 0] (bsEigMatZ [0, 1, 2] 6) := by
    simp only [NoOrbitMatchZ]; decide
  have hs := noOrbitMatchZ_sound [2, 1, 0] (bsEigMatZ [0, 1, 2] 6) hZ
  have hm : (fun i j => ((bsEigMatZ [0, 1, 2] 6 i j : Int) : Rat)) = bsEigMat cartanUniv [0, 1, 2] 6 :=
    funext fun i => funext fun j => bsEigMatZ_cast [0, 1, 2] 6 i j
  rw [← hm]; exact hs

private theorem noOrbitMatch_7 :
    NoOrbitMatch cartanUniv [2, 1, 0] (bsEigMat cartanUniv [0, 1, 2] 7) := by
  have hZ : NoOrbitMatchZ [2, 1, 0] (bsEigMatZ [0, 1, 2] 7) := by
    simp only [NoOrbitMatchZ]; decide
  have hs := noOrbitMatchZ_sound [2, 1, 0] (bsEigMatZ [0, 1, 2] 7) hZ
  have hm : (fun i j => ((bsEigMatZ [0, 1, 2] 7 i j : Int) : Rat)) = bsEigMat cartanUniv [0, 1, 2] 7 :=
    funext fun i => funext fun j => bsEigMatZ_cast [0, 1, 2] 7 i j
  rw [← hm]; exact hs

private theorem polyMul_001 (f g : Poly3) :
    polyMul f g 0 0 1 = f 0 0 0 * g 0 0 1 + f 0 0 1 * g 0 0 0 := by
  simp only [polyMul, sumNat]

private theorem sumFinPoly_001 {n : Nat} (F : Fin n → Poly3) :
    sumFinPoly F 0 0 1 = sumFinRat (fun i => F i 0 0 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinPoly, sumFinRat, polyAdd, ih]

private theorem cartanUniv_diag (s : Fin 3) : cartanUniv s s = 2 := by
  simp [cartanUniv]

private theorem rowLin_000 (U : Mat 3 3 Rat) (r : Fin 3) :
    rowLin U r 0 0 0 = 0 := by
  simp [rowLin, polyLin, polyAdd, polySmul, polyVar, Rat.add_zero]

private theorem rowLin_001 (U : Mat 3 3 Rat) (r : Fin 3) :
    rowLin U r 0 0 1 = U r 2 := by
  simp [rowLin, polyLin, polyAdd, polySmul, polyVar, Rat.zero_add, Rat.add_zero]

private theorem bsEig_000 (C : Fin 3 → Fin 3 → Rat) (w : List (Fin 3)) :
    ∀ (bits : Nat) (i : Fin (bsDim w)),
      bsEig C w bits i 0 0 0 = if i.val = 0 then 1 else 0 := by
  induction w with
  | nil =>
    intro bits i; match i with | ⟨0, _⟩ => simp [bsEig, polyConst]
  | cons s w ih =>
    intro bits i
    simp only [bsEig]
    by_cases hi : i.val < bsDim w
    · simp only [hi, ↓reduceDIte]
      exact ih (bits / 2) ⟨i.val, hi⟩
    · have hne : i.val ≠ 0 := by
        have hpos : bsDim w ≥ 1 := by
          clear ih hi i
          induction w with
          | nil => exact Nat.le_refl 1
          | cons _ w' ihw =>
            exact Nat.le_trans ihw (Nat.le_mul_of_pos_left _ (by decide))
        omega
      simp only [hi, hne, ↓reduceDIte, ↓reduceIte]
      split
      · change polyEps (polyMul (rowLin (bsEigMat C w (bits / 2)) s) _) = 0
        rw [polyEps_mul]
        change rowLin (bsEigMat C w (bits / 2)) s 0 0 0 * _ = 0
        rw [rowLin_000, Rat.zero_mul]
      · change (-1 : Rat) * polyEps (polyMul (rowLin (bsEigMat C w (bits / 2)) s) _) = 0
        rw [polyEps_mul]
        change (-1 : Rat) * (rowLin (bsEigMat C w (bits / 2)) s 0 0 0 * _) = 0
        rw [rowLin_000, Rat.zero_mul, Rat.mul_zero]

private def bsEigLin2Z : (w : List (Fin 3)) → Nat → Fin (bsDim w) → Int
  | [], _, _ => 0
  | s :: w, bits, i =>
    if hi : i.val < bsDim w then bsEigLin2Z w (bits / 2) ⟨i.val, hi⟩
    else if i.val = bsDim w then
      (if bits % 2 = 0 then 1 else -1) * bsEigMatZ w (bits / 2) s 2
    else 0

private theorem bsEig_001 (w : List (Fin 3)) :
    ∀ (bits : Nat) (i : Fin (bsDim w)),
      bsEig cartanUniv w bits i 0 0 1 = ((bsEigLin2Z w bits i : Int) : Rat) := by
  induction w with
  | nil =>
    intro bits i; match i with | ⟨0, _⟩ => simp [bsEig, bsEigLin2Z, polyConst]
  | cons s w ih =>
    intro bits i
    have hilt : i.val < 2 * bsDim w := i.isLt
    simp only [bsEig, bsEigLin2Z]
    by_cases hi : i.val < bsDim w
    · simp only [hi, ↓reduceDIte]
      exact ih (bits / 2) ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]
      have hmul : polyMul (rowLin (bsEigMat cartanUniv w (bits / 2)) s)
          (bsEig cartanUniv w (bits / 2) ⟨i.val - bsDim w, by omega⟩) 0 0 1 =
          bsEigMat cartanUniv w (bits / 2) s 2 * (if i.val - bsDim w = 0 then 1 else 0) := by
        rw [polyMul_001, rowLin_000, Rat.zero_mul, Rat.zero_add, rowLin_001,
          bsEig_000 cartanUniv w (bits / 2) ⟨i.val - bsDim w, by omega⟩]
      by_cases heq : i.val = bsDim w
      · have hsub : i.val - bsDim w = 0 := by omega
        rw [if_pos heq, Rat.intCast_mul, bsEigMatZ_cast]
        by_cases hb : bits % 2 = 0
        · simp only [hb, ↓reduceIte]
          rw [hmul, hsub]
          simp [Rat.mul_one, Rat.one_mul]
        · simp only [hb, ↓reduceIte]
          change (-1 : Rat) * polyMul _ _ 0 0 1 = ((-1 : Int) : Rat) * bsEigMat cartanUniv w (bits / 2) s 2
          rw [hmul, hsub]
          simp [Rat.mul_one]
      · have hsub : i.val - bsDim w ≠ 0 := by omega
        simp only [heq, ↓reduceIte]
        by_cases hb : bits % 2 = 0
        · simp only [hb, ↓reduceIte]
          rw [hmul]
          simp [hsub, Rat.mul_zero]
        · simp only [hb, ↓reduceIte]
          change (-1 : Rat) * polyMul _ _ 0 0 1 = 0
          rw [hmul]
          simp [hsub, Rat.mul_zero]

private theorem eig_vals_001Z :
    (bsEigLin2Z [0, 1, 2] 3 0 = 0 ∧ bsEigLin2Z [0, 1, 2] 3 1 = 1 ∧
     bsEigLin2Z [0, 1, 2] 3 2 = 0 ∧ bsEigLin2Z [0, 1, 2] 3 3 = 0 ∧
     bsEigLin2Z [0, 1, 2] 3 4 = 0 ∧ bsEigLin2Z [0, 1, 2] 3 5 = 0 ∧
     bsEigLin2Z [0, 1, 2] 3 6 = 0 ∧ bsEigLin2Z [0, 1, 2] 3 7 = 0) ∧
    (bsEigLin2Z [0, 1, 2] 5 0 = 0 ∧ bsEigLin2Z [0, 1, 2] 5 1 = -1 ∧
     bsEigLin2Z [0, 1, 2] 5 2 = 2 ∧ bsEigLin2Z [0, 1, 2] 5 3 = 0 ∧
     bsEigLin2Z [0, 1, 2] 5 4 = -2 ∧ bsEigLin2Z [0, 1, 2] 5 5 = 0 ∧
     bsEigLin2Z [0, 1, 2] 5 6 = 0 ∧ bsEigLin2Z [0, 1, 2] 5 7 = 0) ∧
    (bsEigLin2Z [0, 1, 2] 6 0 = 0 ∧ bsEigLin2Z [0, 1, 2] 6 1 = -1 ∧
     bsEigLin2Z [0, 1, 2] 6 2 = -2 ∧ bsEigLin2Z [0, 1, 2] 6 3 = 0 ∧
     bsEigLin2Z [0, 1, 2] 6 4 = 6 ∧ bsEigLin2Z [0, 1, 2] 6 5 = 0 ∧
     bsEigLin2Z [0, 1, 2] 6 6 = 0 ∧ bsEigLin2Z [0, 1, 2] 6 7 = 0) ∧
    (bsEigLin2Z [0, 1, 2] 7 0 = 0 ∧ bsEigLin2Z [0, 1, 2] 7 1 = -1 ∧
     bsEigLin2Z [0, 1, 2] 7 2 = -2 ∧ bsEigLin2Z [0, 1, 2] 7 3 = 0 ∧
     bsEigLin2Z [0, 1, 2] 7 4 = -6 ∧ bsEigLin2Z [0, 1, 2] 7 5 = 0 ∧
     bsEigLin2Z [0, 1, 2] 7 6 = 0 ∧ bsEigLin2Z [0, 1, 2] 7 7 = 0) := by
  decide

private theorem part5_vanish (F : Mat 8 8 Poly3)
    (hF : IsBimHom cartanUniv [2, 1, 0] [0, 1, 2] F) :
    matEps F 0 0 = 0 ∧ matEps F 0 1 = 0 ∧ matEps F 0 2 = 0 ∧ matEps F 0 4 = 0 := by
  have hzero : ∀ d : Nat, NoOrbitMatch cartanUniv [2, 1, 0] (bsEigMat cartanUniv [0, 1, 2] d) →
      sumFinPoly (fun j : Fin 8 => polyMul (F 0 j) (bsEig cartanUniv [0, 1, 2] d j)) = polyZero := by
    intro d hno
    exact bsMat_eigvec_zero cartanUniv cartanUniv_diag [2, 1, 0]
      (bsEigMat cartanUniv [0, 1, 2] d)
      (fun i => sumFinPoly fun j => polyMul (F i j) (bsEig cartanUniv [0, 1, 2] d j))
      hno (bimHom_eigvec hF (bsEig_isEigVec cartanUniv [0, 1, 2] d)) 0
  have hz3 := hzero 3 noOrbitMatch_3
  have hz5 := hzero 5 noOrbitMatch_5
  have hz6 := hzero 6 noOrbitMatch_6
  have hz7 := hzero 7 noOrbitMatch_7
  have h00 : F 0 0 0 0 0 = 0 := by
    have h := congrArg polyEps hz3
    rw [sumFinPoly_eps] at h
    simp only [sumFinRat, polyEps_mul, polyEps_zero] at h
    simp only [polyEps, bsEig_000] at h
    simp [Rat.mul_zero, Rat.mul_one, Rat.zero_add, Rat.add_zero] at h
    exact h
  let c0 : Rat := F 0 0 0 0 1
  let p1 : Rat := F 0 1 0 0 0
  let p2 : Rat := F 0 2 0 0 0
  let p4 : Rat := F 0 4 0 0 0
  have hcancel : ∀ a b c : Rat, (a + b) - (a + c) = b - c := by
    intro a b c
    rw [rat_sub_eq, Rat.neg_add, Rat.add_comm a b, Rat.add_assoc, ← Rat.add_assoc a (-a),
      Rat.add_neg_cancel, Rat.zero_add, ← rat_sub_eq]
  have extract001 : ∀ (d : Nat) (v1 v2 v4 : Int),
      sumFinPoly (fun j : Fin 8 => polyMul (F 0 j) (bsEig cartanUniv [0, 1, 2] d j)) = polyZero →
      bsEigLin2Z [0, 1, 2] d 0 = 0 → bsEigLin2Z [0, 1, 2] d 1 = v1 →
      bsEigLin2Z [0, 1, 2] d 2 = v2 → bsEigLin2Z [0, 1, 2] d 3 = 0 →
      bsEigLin2Z [0, 1, 2] d 4 = v4 → bsEigLin2Z [0, 1, 2] d 5 = 0 →
      bsEigLin2Z [0, 1, 2] d 6 = 0 → bsEigLin2Z [0, 1, 2] d 7 = 0 →
      c0 + p1 * (v1 : Rat) + p2 * (v2 : Rat) + p4 * (v4 : Rat) = 0 := by
    intro d v1 v2 v4 hlin h0 h1 h2 h3 h4 h5 h6 h7
    have h := congrFun (congrFun (congrFun hlin 0) 0) 1
    rw [sumFinPoly_001] at h
    simp only [sumFinRat, polyMul_001, bsEig_000, bsEig_001] at h
    change (((((((0 + (F 0 0 0 0 0 * ((bsEigLin2Z [0, 1, 2] d 0 : Int) : Rat) + F 0 0 0 0 1 * (if (0 : Nat) = 0 then 1 else 0))) +
      (F 0 1 0 0 0 * ((bsEigLin2Z [0, 1, 2] d 1 : Int) : Rat) + F 0 1 0 0 1 * (if (1 : Nat) = 0 then 1 else 0))) +
      (F 0 2 0 0 0 * ((bsEigLin2Z [0, 1, 2] d 2 : Int) : Rat) + F 0 2 0 0 1 * (if (2 : Nat) = 0 then 1 else 0))) +
      (F 0 3 0 0 0 * ((bsEigLin2Z [0, 1, 2] d 3 : Int) : Rat) + F 0 3 0 0 1 * (if (3 : Nat) = 0 then 1 else 0))) +
      (F 0 4 0 0 0 * ((bsEigLin2Z [0, 1, 2] d 4 : Int) : Rat) + F 0 4 0 0 1 * (if (4 : Nat) = 0 then 1 else 0))) +
      (F 0 5 0 0 0 * ((bsEigLin2Z [0, 1, 2] d 5 : Int) : Rat) + F 0 5 0 0 1 * (if (5 : Nat) = 0 then 1 else 0))) +
      (F 0 6 0 0 0 * ((bsEigLin2Z [0, 1, 2] d 6 : Int) : Rat) + F 0 6 0 0 1 * (if (6 : Nat) = 0 then 1 else 0))) +
      (F 0 7 0 0 0 * ((bsEigLin2Z [0, 1, 2] d 7 : Int) : Rat) + F 0 7 0 0 1 * (if (7 : Nat) = 0 then 1 else 0)) = 0 at h
    rw [h0, h1, h2, h3, h4, h5, h6, h7] at h
    simp [Rat.mul_zero, Rat.mul_one, Rat.zero_add, Rat.add_zero] at h
    exact h
  rcases eig_vals_001Z with ⟨e3, e5, e6, e7⟩
  have heq3 : c0 + p1 = 0 := by
    have h := extract001 3 1 0 0 hz3 e3.1 e3.2.1 e3.2.2.1 e3.2.2.2.1 e3.2.2.2.2.1 e3.2.2.2.2.2.1 e3.2.2.2.2.2.2.1 e3.2.2.2.2.2.2.2
    simp [Rat.mul_one, Rat.mul_zero, Rat.add_zero] at h
    exact h
  have heq5 : c0 + p1 * (-1) + p2 * 2 + p4 * (-2) = 0 :=
    extract001 5 (-1) 2 (-2) hz5 e5.1 e5.2.1 e5.2.2.1 e5.2.2.2.1 e5.2.2.2.2.1 e5.2.2.2.2.2.1 e5.2.2.2.2.2.2.1 e5.2.2.2.2.2.2.2
  have heq6 : c0 + p1 * (-1) + p2 * (-2) + p4 * 6 = 0 :=
    extract001 6 (-1) (-2) 6 hz6 e6.1 e6.2.1 e6.2.2.1 e6.2.2.2.1 e6.2.2.2.2.1 e6.2.2.2.2.2.1 e6.2.2.2.2.2.2.1 e6.2.2.2.2.2.2.2
  have heq7 : c0 + p1 * (-1) + p2 * (-2) + p4 * (-6) = 0 :=
    extract001 7 (-1) (-2) (-6) hz7 e7.1 e7.2.1 e7.2.2.1 e7.2.2.2.1 e7.2.2.2.2.1 e7.2.2.2.2.2.1 e7.2.2.2.2.2.2.1 e7.2.2.2.2.2.2.2
  have hp4 : p4 = 0 := by
    have hsub : (c0 + p1 * (-1) + p2 * (-2) + p4 * 6) - (c0 + p1 * (-1) + p2 * (-2) + p4 * (-6)) = 0 := by
      rw [heq6, heq7, rat_sub_self]
    rw [hcancel, rat_sub_eq, Rat.mul_neg, Rat.neg_neg, ← Rat.mul_add, Rat.mul_comm p4] at hsub
    have h12 : (6 : Rat) + 6 = 12 := (Rat.intCast_add 6 6).symm
    rw [h12] at hsub
    exact rat_mul_eq_zero_left (by decide) hsub
  rw [hp4, Rat.zero_mul, Rat.add_zero] at heq5 heq6
  have hp2 : p2 = 0 := by
    have hsub : (c0 + p1 * (-1) + p2 * 2) - (c0 + p1 * (-1) + p2 * (-2)) = 0 := by
      rw [heq5, heq6, rat_sub_self]
    rw [hcancel, rat_sub_eq, Rat.mul_neg, Rat.neg_neg, ← Rat.mul_add, Rat.mul_comm p2] at hsub
    have h4 : (2 : Rat) + 2 = 4 := (Rat.intCast_add 2 2).symm
    rw [h4] at hsub
    exact rat_mul_eq_zero_left (by decide) hsub
  rw [hp2, Rat.zero_mul, Rat.add_zero] at heq6
  have hp1 : p1 = 0 := by
    have hsub : (c0 + p1) - (c0 + p1 * (-1)) = 0 := by
      rw [heq3, heq6, rat_sub_self]
    rw [hcancel, rat_sub_eq, Rat.mul_neg, Rat.mul_one, Rat.neg_neg] at hsub
    have h2 : (2 : Rat) * p1 = 0 := by
      have h11 : (2 : Rat) = 1 + 1 := Rat.intCast_add 1 1
      rw [h11, Rat.add_mul, Rat.one_mul]
      exact hsub
    exact rat_mul_eq_zero_left (by decide) h2
  exact ⟨h00, hp1, hp2, hp4⟩

end OMA.P_mo_473689

theorem OMA.solution : type_of% @OMA.S_mo_473689.main := by
  refine ⟨OMA.P_mo_473689.part1, OMA.P_mo_473689.part2, OMA.P_mo_473689.part3,
    OMA.P_mo_473689.part4, ?_⟩
  refine ⟨OMA.P_mo_473689.part5_vanish, OMA.P_mo_473689.psiCounter_isModHom, rfl, rfl, ?_⟩
  rintro ⟨F, hF, heq⟩
  have h02 : matEps F 0 2 = 0 := (OMA.P_mo_473689.part5_vanish F hF).2.2.1
  have hpsi : matEps F 0 2 = 2 := by rw [heq]; rfl
  rw [h02] at hpsi
  exact absurd hpsi (by decide)
