import OMAStatements.S_mo_238033

open OMA.S_mo_238033

/-!
# Proof of MO 238033: Model Structure on Non-Positive Associative DG-Algebras with Flat Cofibrants

Purely constructive proof (zero custom structures, zero `Classical.choice` if avoidable)
of all 6 components of `OMA.S_mo_238033.main`.
-/

/-! ### 1. Free associative disk DG-algebra `T(D^{-m})` over any `CommRing k` -/

private lemma sumList_map_add {k α : Type} [CommRing k] (l : List α) (f g : α → k) :
    sumList (l.map (fun x => f x + g x)) = sumList (l.map f) + sumList (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil, sumList, add_zero]
  | cons a as ih =>
    simp only [List.map_cons, sumList, ih]
    rw [add_assoc, ← add_assoc (g a), add_comm (g a), add_assoc, ← add_assoc]

private lemma sumList_map_mul_left {k α : Type} [CommRing k] (c : k) (l : List α) (f : α → k) :
    sumList (l.map (fun x => c * f x)) = c * sumList (l.map f) := by
  induction l with
  | nil => simp only [List.map_nil, sumList, mul_zero]
  | cons a as ih =>
    simp only [List.map_cons, sumList, ih, mul_add]

private lemma sumList_map_zero {k α : Type} [CommRing k] (l : List α) :
    sumList (l.map (fun _ : α => (0 : k))) = 0 := by
  induction l with
  | nil => rfl
  | cons _ as ih => simp only [List.map_cons, sumList, ih, zero_add]

private lemma diskMul_nil {k : Type} [CommRing k] (f g : List Bool → k) :
    diskMul f g [] = f [] * g [] := by
  simp only [diskMul, splits, List.map_cons, List.map_nil, sumList, add_zero]

private lemma diskMul_cons {k : Type} [CommRing k] (f g : List Bool → k) (x : Bool) (xs : List Bool) :
    diskMul f g (x :: xs) = f [] * g (x :: xs) + diskMul (fun u => f (x :: u)) g xs := by
  unfold diskMul
  simp only [splits, List.map_cons, sumList, List.map_map]
  rfl

private lemma diskMul_congr_left {k : Type} [CommRing k] {f1 f2 : List Bool → k}
    (h : ∀ u, f1 u = f2 u) (g : List Bool → k) (w : List Bool) :
    diskMul f1 g w = diskMul f2 g w := by
  have heq : f1 = f2 := funext h
  rw [heq]

private lemma diskMul_zero_left {k : Type} [CommRing k] (g : List Bool → k) (w : List Bool) :
    diskMul (fun _ => 0) g w = 0 := by
  unfold diskMul
  have h : (splits w).map (fun p => (0 : k) * g p.2) = (splits w).map (fun _ => (0 : k)) := by
    induction splits w with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, zero_mul]
  rw [h, sumList_map_zero]

private lemma diskMul_add_left {k : Type} [CommRing k] (f1 f2 g : List Bool → k) (w : List Bool) :
    diskMul (fun u => f1 u + f2 u) g w = diskMul f1 g w + diskMul f2 g w := by
  unfold diskMul
  have h : (splits w).map (fun p => (f1 p.1 + f2 p.1) * g p.2) =
      (splits w).map (fun p => f1 p.1 * g p.2 + f2 p.1 * g p.2) := by
    induction splits w with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, add_mul]
  rw [h, sumList_map_add]

private lemma diskMul_mul_left {k : Type} [CommRing k] (c : k) (f g : List Bool → k) (w : List Bool) :
    diskMul (fun u => c * f u) g w = c * diskMul f g w := by
  unfold diskMul
  have h : (splits w).map (fun p => (c * f p.1) * g p.2) =
      (splits w).map (fun p => c * (f p.1 * g p.2)) := by
    induction splits w with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, mul_assoc]
  rw [h, sumList_map_mul_left]

private lemma diskMul_assoc {k : Type} [CommRing k] (f g h : List Bool → k) (w : List Bool) :
    diskMul (diskMul f g) h w = diskMul f (diskMul g h) w := by
  induction w generalizing f g with
  | nil =>
    rw [diskMul_nil, diskMul_nil, diskMul_nil, diskMul_nil, mul_assoc]
  | cons x xs ih =>
    rw [diskMul_cons, diskMul_cons, diskMul_nil]
    have hsplit : diskMul (fun u => diskMul f g (x :: u)) h xs =
        diskMul (fun u => f [] * g (x :: u)) h xs +
          diskMul (fun u => diskMul (fun v => f (x :: v)) g u) h xs := by
      rw [← diskMul_add_left]
      exact diskMul_congr_left (fun u => diskMul_cons f g x u) h xs
    rw [hsplit, diskMul_mul_left, ih (fun v => f (x :: v)) g, ← add_assoc, mul_assoc, ← mul_add,
      ← diskMul_cons]

private lemma diskMul_one_left {k : Type} [CommRing k] (f : List Bool → k) (w : List Bool) :
    diskMul diskOne f w = f w := by
  cases w with
  | nil => rw [diskMul_nil]; simp only [diskOne, one_mul]
  | cons x xs =>
    rw [diskMul_cons]
    simp only [diskOne, one_mul, diskMul_zero_left, add_zero]

private lemma diskMul_one_right {k : Type} [CommRing k] (f : List Bool → k) (w : List Bool) :
    diskMul f diskOne w = f w := by
  induction w generalizing f with
  | nil => rw [diskMul_nil]; simp only [diskOne, mul_one]
  | cons x xs ih =>
    rw [diskMul_cons]
    simp only [diskOne, mul_zero, zero_add]
    exact ih (fun u => f (x :: u))

private lemma koszulSign_zero {k : Type} [CommRing k] : koszulSign k 0 = 1 := rfl

private lemma koszulSign_succ_add {k : Type} [CommRing k] (m : Nat) :
    koszulSign k (m + 1) + koszulSign k m = 0 := by
  unfold koszulSign
  by_cases h : m % 2 = 0
  · have h1 : (m + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1, neg_add_cancel]
  · have h1 : (m + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, add_neg_cancel]

private lemma koszulSign_add {k : Type} [CommRing k] (a b : Nat) :
    koszulSign k (a + b) = koszulSign k a * koszulSign k b := by
  unfold koszulSign
  by_cases ha : a % 2 = 0
  · by_cases hb : b % 2 = 0
    · have hab : (a + b) % 2 = 0 := by omega
      rw [if_pos ha, if_pos hb, if_pos hab, one_mul]
    · have hab : (a + b) % 2 ≠ 0 := by omega
      rw [if_pos ha, if_neg hb, if_neg hab, one_mul]
  · by_cases hb : b % 2 = 0
    · have hab : (a + b) % 2 ≠ 0 := by omega
      rw [if_neg ha, if_pos hb, if_neg hab, mul_one]
    · have hab : (a + b) % 2 = 0 := by omega
      rw [if_neg ha, if_neg hb, if_pos hab, neg_mul, mul_neg, neg_neg, one_mul]

private lemma diskDiff_zero {k : Type} [CommRing k] (m : Nat) (w : List Bool) :
    diskDiff m (fun _ => (0 : k)) w = 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | false => simp only [diskDiff, ih, mul_zero]
    | true => simp only [diskDiff, ih, mul_zero, add_zero]

private lemma diskDiff_add {k : Type} [CommRing k] (m : Nat) (f g : List Bool → k) (w : List Bool) :
    diskDiff m (fun u => f u + g u) w = diskDiff m f w + diskDiff m g w := by
  induction w generalizing f g with
  | nil => simp only [diskDiff, add_zero]
  | cons x xs ih =>
    cases x with
    | false =>
      simp only [diskDiff, ih, mul_add]
    | true =>
      simp only [diskDiff, ih, mul_add]
      rw [add_assoc, ← add_assoc (g (false :: xs)), add_comm (g (false :: xs)), add_assoc, ← add_assoc]

private lemma diskDiff_mul_left {k : Type} [CommRing k] (m : Nat) (c : k)
    (f : List Bool → k) (w : List Bool) :
    diskDiff m (fun u => c * f u) w = c * diskDiff m f w := by
  induction w generalizing f with
  | nil => simp only [diskDiff, mul_zero]
  | cons x xs ih =>
    cases x with
    | false =>
      simp only [diskDiff, ih, ← mul_assoc, mul_comm (koszulSign k (m + 1)) c]
    | true =>
      simp only [diskDiff, ih, mul_add, ← mul_assoc, mul_comm (koszulSign k m) c]

private lemma diskDiff_sq {k : Type} [CommRing k] (m : Nat) (f : List Bool → k) (w : List Bool) :
    diskDiff m (diskDiff m f) w = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | false =>
      simp only [diskDiff]
      rw [diskDiff_mul_left, ih (fun u => f (false :: u)), mul_zero, mul_zero]
    | true =>
      simp only [diskDiff]
      rw [diskDiff_add, diskDiff_mul_left, ih (fun u => f (true :: u)), mul_zero, add_zero,
        ← add_mul, koszulSign_succ_add, zero_mul]

private lemma diskDiff_leibniz {k : Type} [CommRing k] (m : Nat)
    (f g : List Bool → k) (w : List Bool) :
    diskDiff m (diskMul f g) w =
      diskMul (diskDiff m f) g w +
      diskMul (fun u => koszulSign k (wordDeg m u) * f u) (diskDiff m g) w := by
  induction w generalizing f with
  | nil =>
    simp only [diskDiff, diskMul_nil, zero_mul, mul_zero, add_zero]
  | cons x xs ih =>
    cases x with
    | false =>
      simp only [diskDiff]
      have hsub : (fun u => diskMul f g (false :: u)) =
          (fun u => f [] * g (false :: u) + diskMul (fun v => f (false :: v)) g u) :=
        funext (fun u => diskMul_cons f g false u)
      rw [hsub, diskDiff_add, diskDiff_mul_left, ih (fun v => f (false :: v)), mul_add, mul_add]
      rw [diskMul_cons (diskDiff m f) g false xs,
        diskMul_cons (fun u => koszulSign k (wordDeg m u) * f u) (diskDiff m g) false xs]
      simp only [diskDiff, wordDeg, genDeg, koszulSign_zero, one_mul, zero_mul, zero_add]
      have h1 : koszulSign k (m + 1) * (f [] * diskDiff m (fun u => g (false :: u)) xs) =
          f [] * (koszulSign k (m + 1) * diskDiff m (fun u => g (false :: u)) xs) := by
        rw [← mul_assoc, mul_comm (koszulSign k (m + 1)) (f []), mul_assoc]
      have h2 : koszulSign k (m + 1) * diskMul (diskDiff m (fun v => f (false :: v))) g xs =
          diskMul (fun u => koszulSign k (m + 1) * diskDiff m (fun v => f (false :: v)) u) g xs :=
        (diskMul_mul_left _ _ _ _).symm
      have h3 : koszulSign k (m + 1) *
          diskMul (fun u => koszulSign k (wordDeg m u) * f (false :: u)) (diskDiff m g) xs =
          diskMul (fun u => koszulSign k (m + 1 + wordDeg m u) * f (false :: u)) (diskDiff m g) xs := by
        rw [← diskMul_mul_left]
        apply diskMul_congr_left
        intro u
        rw [← mul_assoc, ← koszulSign_add (m + 1) (wordDeg m u)]
      rw [h1, h2, h3]
      ac_rfl
    | true =>
      simp only [diskDiff]
      have hsub : (fun u => diskMul f g (true :: u)) =
          (fun u => f [] * g (true :: u) + diskMul (fun v => f (true :: v)) g u) :=
        funext (fun u => diskMul_cons f g true u)
      rw [diskMul_cons f g false xs, hsub, diskDiff_add, diskDiff_mul_left,
        ih (fun v => f (true :: v)), mul_add, mul_add]
      rw [diskMul_cons (diskDiff m f) g true xs,
        diskMul_cons (fun u => koszulSign k (wordDeg m u) * f u) (diskDiff m g) true xs]
      simp only [diskDiff, wordDeg, genDeg, koszulSign_zero, one_mul, zero_mul, zero_add]
      have h1 : koszulSign k m * (f [] * diskDiff m (fun u => g (true :: u)) xs) =
          f [] * (koszulSign k m * diskDiff m (fun u => g (true :: u)) xs) := by
        rw [← mul_assoc, mul_comm (koszulSign k m) (f []), mul_assoc]
      have h2 : diskMul (fun u => f (false :: u)) g xs +
          koszulSign k m * diskMul (diskDiff m (fun v => f (true :: v))) g xs =
          diskMul (fun u => f (false :: u) + koszulSign k m * diskDiff m (fun v => f (true :: v)) u) g xs := by
        rw [← diskMul_mul_left, ← diskMul_add_left]
      have h3 : koszulSign k m *
          diskMul (fun u => koszulSign k (wordDeg m u) * f (true :: u)) (diskDiff m g) xs =
          diskMul (fun u => koszulSign k (m + wordDeg m u) * f (true :: u)) (diskDiff m g) xs := by
        rw [← diskMul_mul_left]
        apply diskMul_congr_left
        intro u
        rw [← mul_assoc, koszulSign_add]
      rw [h1, h3, mul_add, ← h2]
      ac_rfl

private lemma diskHomotopy_spec {k : Type} [CommRing k] (m : Nat)
    (f : List Bool → k) (w : List Bool) :
    diskDiff m (diskHomotopy f) w + diskHomotopy (diskDiff m f) w =
      if w = [] then 0 else f w := by
  cases w with
  | nil =>
    simp only [diskDiff, diskHomotopy, add_zero, ↓reduceIte]
  | cons x xs =>
    have hne : (x :: xs) ≠ [] := List.cons_ne_nil x xs
    rw [if_neg hne]
    cases x with
    | false =>
      simp only [diskDiff, diskHomotopy]
      rw [add_comm (f (false :: xs)), ← add_assoc, ← add_mul, koszulSign_succ_add, zero_mul, zero_add]
    | true =>
      simp only [diskDiff, diskHomotopy, diskDiff_zero, mul_zero, add_zero]

private lemma disk_acyclic {k : Type} [CommRing k] (m : Nat)
    (f : List Bool → k) (hcoc : ∀ w, diskDiff m f w = 0) (h0 : f [] = 0) (w : List Bool) :
    diskDiff m (diskHomotopy f) w = f w := by
  have hspec := diskHomotopy_spec m f w
  have hhd : diskHomotopy (diskDiff m f) w = 0 := by
    cases w with
    | nil => rfl
    | cons x xs =>
      cases x with
      | false => exact hcoc (true :: xs)
      | true => rfl
  rw [hhd, add_zero] at hspec
  cases w with
  | nil => simp only [↓reduceIte] at hspec; rw [hspec, h0]
  | cons x xs =>
    have hne : (x :: xs) ≠ [] := List.cons_ne_nil x xs
    rw [if_neg hne] at hspec
    exact hspec

/-! ### 2. Homological helpers for non-positive cochain complexes -/

private lemma map_zero_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hadd : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  calc f 0 = f 0 + 0 := (add_zero (f 0)).symm
    _ = f 0 + (f 0 + -f 0) := by rw [add_neg_cancel]
    _ = (f 0 + f 0) + -f 0 := (add_assoc _ _ _).symm
    _ = f (0 + 0) + -f 0 := by rw [hadd]
    _ = f 0 + -f 0 := by rw [add_zero]
    _ = 0 := add_neg_cancel (f 0)

private lemma map_neg_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hadd : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hadd, neg_add_cancel, map_zero_of_add hadd]

private lemma map_sub_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hadd : ∀ x y, f (x + y) = f x + f y) (x y : A) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hadd, map_neg_of_add hadd]

private lemma cocycle_sub {k : Type} [CommRing k]
    {A : Nat → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    {dA : ∀ n, A (n + 1) → A n} (hA : IsNonPosComplex (k := k) A dA)
    {n : Nat} {x y : A n} (hx : IsCocycle dA n x) (hy : IsCocycle dA n y) :
    IsCocycle dA n (x - y) := by
  cases n with
  | zero => trivial
  | succ m =>
    simp only [IsCocycle] at hx hy ⊢
    rw [map_sub_of_add (hA.1 m) x y, hx, hy, sub_zero]

private lemma cocycle_coboundary {k : Type} [CommRing k]
    {A : Nat → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    {dA : ∀ n, A (n + 1) → A n} (hA : IsNonPosComplex (k := k) A dA)
    (n : Nat) (w : A (n + 1)) : IsCocycle dA n (dA n w) := by
  cases n with
  | zero => trivial
  | succ m => exact hA.2.2 m w

private lemma cocycle_map {k : Type} [CommRing k]
    {A B : Nat → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
    {dA : ∀ n, A (n + 1) → A n} {dB : ∀ n, B (n + 1) → B n}
    {f : ∀ n, A n → B n} (hf : IsCochainMap (k := k) A B dA dB f)
    {n : Nat} {x : A n} (hx : IsCocycle dA n x) : IsCocycle dB n (f n x) := by
  cases n with
  | zero => trivial
  | succ m =>
    simp only [IsCocycle] at hx ⊢
    rw [← hf.2.2 m x, hx, map_zero_of_add (hf.1 m)]

/-! ### 3. Exact RLP characterizations of fibrations and acyclic fibrations (Parts 2 & 3) -/

private lemma rlp_J_iff_fibration {k : Type} [CommRing k]
    (A B : Nat → Type) [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
    (f : ∀ n, A n → B n)
    (hA : IsNonPosComplex (k := k) A dA)
    (hB : IsNonPosComplex (k := k) B dB)
    (hf : IsCochainMap (k := k) A B dA dB f) :
    HasRLPAgainstJ dA dB f ↔ IsFibration f := by
  constructor
  · intro hJ m y
    rcases hJ m y (dB m y) rfl (cocycle_coboundary hB m y) with ⟨xe, _, _, _, hfe, _⟩
    exact ⟨xe, hfe⟩
  · intro hfib m ye yb hyb _
    rcases hfib m ye with ⟨xe, hfe⟩
    refine ⟨xe, dA m xe, rfl, cocycle_coboundary hA m xe, hfe, ?_⟩
    rw [hf.2.2 m xe, hfe, hyb]

private lemma rlp_I_iff_acyclic_fibration {k : Type} [CommRing k]
    (A B : Nat → Type) [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
    (f : ∀ n, A n → B n)
    (hA : IsNonPosComplex (k := k) A dA)
    (hB : IsNonPosComplex (k := k) B dB)
    (hf : IsCochainMap (k := k) A B dA dB f) :
    HasRLPAgainstI dA dB f ↔ (IsFibration f ∧ IsQuasiIso dA dB f) := by
  constructor
  · rintro ⟨h0, hI⟩
    -- Joint induction: in every degree n, f n is surjective on cocycles,
    -- and (via hI) f (n + 1) is surjective on all elements.
    have hcoc_surj : ∀ n (y : B n), IsCocycle dB n y → ∃ x : A n, IsCocycle dA n x ∧ f n x = y := by
      intro n
      induction n with
      | zero =>
        intro y _
        rcases h0 y with ⟨x, hfx⟩
        exact ⟨x, trivial, hfx⟩
      | succ m ih =>
        intro y hy
        have hdm0 : dB m y = 0 := hy
        -- Lift y as an arbitrary element of B (m + 1) via cocycle 0 in A m
        have hz0 : IsCocycle dA m (0 : A m) := by
          cases m with
          | zero => trivial
          | succ m' => exact map_zero_of_add (hA.1 m')
        have hfm0 : dB m y = f m 0 := by rw [hdm0, map_zero_of_add (hf.1 m)]
        rcases hI m 0 y hz0 hfm0 with ⟨x, hdx, hfx⟩
        exact ⟨x, hdx, hfx⟩
    have hfib : IsFibration f := by
      intro m y
      have hdy_coc : IsCocycle dB m (dB m y) := cocycle_coboundary hB m y
      rcases hcoc_surj m (dB m y) hdy_coc with ⟨z, hz_coc, hfz⟩
      rcases hI m z y hz_coc hfz.symm with ⟨x, _, hfx⟩
      exact ⟨x, hfx⟩
    have hqis : IsQuasiIso dA dB f := by
      constructor
      · intro n x hx ⟨y, hy⟩
        rcases hI n x y hx hy with ⟨u, hdu, _⟩
        exact ⟨u, hdu⟩
      · intro n y hy
        rcases hcoc_surj n y hy with ⟨x, hx, hfx⟩
        refine ⟨x, hx, 0, ?_⟩
        rw [map_zero_of_add (hB.1 n), add_zero, hfx]
    exact ⟨hfib, hqis⟩
  · rintro ⟨hfib, ⟨hinj, hsurj⟩⟩
    constructor
    · -- Surjectivity in degree 0 follows from H^0 surjectivity + surjectivity in degree -1
      intro y
      rcases hsurj 0 y trivial with ⟨x, _, w, hy⟩
      rcases hfib 0 w with ⟨v, hfv⟩
      refine ⟨x + dA 0 v, ?_⟩
      rw [hf.1 0 x (dA 0 v), hf.2.2 0 v, hfv, ← hy]
    · -- Lifting square for i_m : T(S^{-m}) ↪ T(D^{-m})
      intro m z y hz hdy
      rcases hinj m z hz ⟨y, hdy⟩ with ⟨x0, hdx0⟩
      have hdiff_coc : IsCocycle dB (m + 1) (y - f (m + 1) x0) := by
        simp only [IsCocycle]
        rw [map_sub_of_add (hB.1 m) y (f (m + 1) x0), ← hf.2.2 m x0, hdx0, hdy, sub_self]
      rcases hsurj (m + 1) (y - f (m + 1) x0) hdiff_coc with ⟨u, hu_coc, w, hdiff_eq⟩
      rcases hfib (m + 1) w with ⟨v, hfv⟩
      refine ⟨x0 + u + dA (m + 1) v, ?_, ?_⟩
      · rw [hA.1 m (x0 + u) (dA (m + 1) v), hA.1 m x0 u, hdx0, hu_coc, hA.2.2 m v,
          add_zero, add_zero]
      · rw [hf.1 (m + 1) (x0 + u) (dA (m + 1) v), hf.1 (m + 1) x0 u,
          hf.2.2 (m + 1) v, hfv, add_assoc, ← hdiff_eq, add_sub_cancel]

/-! ### 4. 2-out-of-3 for quasi-isomorphisms (Part 4) -/

private lemma qis_two_out_of_three {k : Type} [CommRing k]
    (A B C : Nat → Type)
    [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n) (dC : ∀ n, C (n + 1) → C n)
    (f : ∀ n, A n → B n) (g : ∀ n, B n → C n)
    (hB : IsNonPosComplex (k := k) B dB)
    (hC : IsNonPosComplex (k := k) C dC)
    (hf : IsCochainMap (k := k) A B dA dB f)
    (hg : IsCochainMap (k := k) B C dB dC g) :
    (IsQuasiIso dA dB f → IsQuasiIso dB dC g →
      IsQuasiIso dA dC (fun n x => g n (f n x))) ∧
    (IsQuasiIso dA dB f → IsQuasiIso dA dC (fun n x => g n (f n x)) →
      IsQuasiIso dB dC g) ∧
    (IsQuasiIso dB dC g → IsQuasiIso dA dC (fun n x => g n (f n x)) →
      IsQuasiIso dA dB f) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (a) f qis, g qis ⟹ g ∘ f qis
    rintro ⟨hf_inj, hf_surj⟩ ⟨hg_inj, hg_surj⟩
    constructor
    · intro n x hx hcb
      exact hf_inj n x hx (hg_inj n (f n x) (cocycle_map hf hx) hcb)
    · intro n z hz
      rcases hg_surj n z hz with ⟨y, hy, wC, hz_eq⟩
      rcases hf_surj n y hy with ⟨x, hx, wB, hy_eq⟩
      refine ⟨x, hx, g (n + 1) wB + wC, ?_⟩
      rw [hC.1 n (g (n + 1) wB) wC, ← hg.2.2 n wB, ← add_assoc, ← hg.1 n (f n x) (dB n wB),
        ← hy_eq, ← hz_eq]
  · -- (b) f qis, g ∘ f qis ⟹ g qis
    rintro ⟨_, hf_surj⟩ ⟨hgf_inj, hgf_surj⟩
    constructor
    · intro n y hy ⟨wC, hwC⟩
      rcases hf_surj n y hy with ⟨x, hx, wB, hy_eq⟩
      have hgfx_cb : IsCoboundary dC n (g n (f n x)) := by
        refine ⟨wC - g (n + 1) wB, ?_⟩
        rw [map_sub_of_add (hC.1 n), hwC, ← hg.2.2 n wB, hy_eq, hg.1 n (f n x) (dB n wB),
          add_sub_cancel_right]
      rcases hgf_inj n x hx hgfx_cb with ⟨uA, huA⟩
      refine ⟨f (n + 1) uA + wB, ?_⟩
      rw [hB.1 n (f (n + 1) uA) wB, ← hf.2.2 n uA, huA, ← hy_eq]
    · intro n z hz
      rcases hgf_surj n z hz with ⟨x, hx, wC, hz_eq⟩
      exact ⟨f n x, cocycle_map hf hx, wC, hz_eq⟩
  · -- (c) g qis, g ∘ f qis ⟹ f qis
    rintro ⟨hg_inj, _⟩ ⟨hgf_inj, hgf_surj⟩
    constructor
    · intro n x hx ⟨wB, hwB⟩
      have hgfx_cb : IsCoboundary dC n (g n (f n x)) :=
        ⟨g (n + 1) wB, by rw [← hg.2.2 n wB, hwB]⟩
      exact hgf_inj n x hx hgfx_cb
    · intro n y hy
      rcases hgf_surj n (g n y) (cocycle_map hg hy) with ⟨x, hx, wC, hgy_eq⟩
      have hdiff_coc : IsCocycle dB n (y - f n x) := cocycle_sub hB hy (cocycle_map hf hx)
      have hdiff_cb : IsCoboundary dC n (g n (y - f n x)) := by
        refine ⟨wC, ?_⟩
        rw [map_sub_of_add (hg.1 n), hgy_eq, add_sub_cancel_left]
      rcases hg_inj n (y - f n x) hdiff_coc hdiff_cb with ⟨wB, hwB⟩
      refine ⟨x, hx, wB, ?_⟩
      rw [hwB, add_sub_cancel]

/-! ### 5. Retract closure of quasi-isomorphisms and fibrations (Part 5) -/

private lemma retract_closure {k : Type} [CommRing k]
    (A B A' B' : Nat → Type)
    [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
    [∀ n, AddCommGroup (A' n)] [∀ n, Module k (A' n)]
    [∀ n, AddCommGroup (B' n)] [∀ n, Module k (B' n)]
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
    (dA' : ∀ n, A' (n + 1) → A' n) (dB' : ∀ n, B' (n + 1) → B' n)
    (f : ∀ n, A n → B n) (g : ∀ n, A' n → B' n)
    (iA : ∀ n, A' n → A n) (rA : ∀ n, A n → A' n)
    (iB : ∀ n, B' n → B n) (rB : ∀ n, B n → B' n)
    (hiA : IsCochainMap (k := k) A' A dA' dA iA)
    (hrA : IsCochainMap (k := k) A A' dA dA' rA)
    (hiB : IsCochainMap (k := k) B' B dB' dB iB)
    (hrB : IsCochainMap (k := k) B B' dB dB' rB)
    (hret : IsMorphismRetract f g iA rA iB rB) :
    (IsQuasiIso dA dB f → IsQuasiIso dA' dB' g) ∧
    (IsFibration f → IsFibration g) := by
  rcases hret with ⟨hriA, hriB, hsq1, hsq2⟩
  constructor
  · rintro ⟨hf_inj, hf_surj⟩
    constructor
    · intro n x' hx' ⟨wB', hwB'⟩
      have hcb_B : IsCoboundary dB n (f n (iA n x')) := by
        refine ⟨iB (n + 1) wB', ?_⟩
        rw [← hiB.2.2 n wB', hwB', hsq1 n x']
      rcases hf_inj n (iA n x') (cocycle_map hiA hx') hcb_B with ⟨wA, hwA⟩
      refine ⟨rA (n + 1) wA, ?_⟩
      rw [← hrA.2.2 n wA, hwA, hriA n x']
    · intro n y' hy'
      rcases hf_surj n (iB n y') (cocycle_map hiB hy') with ⟨x, hx, wB, hy_eq⟩
      refine ⟨rA n x, cocycle_map hrA hx, rB (n + 1) wB, ?_⟩
      calc y' = rB n (iB n y') := (hriB n y').symm
        _ = rB n (f n x + dB n wB) := by rw [hy_eq]
        _ = rB n (f n x) + rB n (dB n wB) := hrB.1 n _ _
        _ = g n (rA n x) + dB' n (rB (n + 1) wB) := by rw [hsq2 n x, hrB.2.2 n wB]
  · intro hfib n y'
    rcases hfib n (iB (n + 1) y') with ⟨x, hfx⟩
    refine ⟨rA (n + 1) x, ?_⟩
    rw [← hsq2 (n + 1) x, hfx, hriB (n + 1) y']

/-! ### 6. Flatness of free modules, tensor compositions, and retracts (Part 6) -/

private lemma free_preserves_inj (I : Type) :
    PreservesInjectivity (fun N => I → N) (fun ι φ i => ι (φ i)) := by
  intro N₁ N₂ ι hι u v huv
  funext i
  exact hι (u i) (v i) (congrFun huv i)

private lemma comp_preserves_inj (F G : Type → Type)
    (mapF : ∀ {N₁ N₂ : Type}, (N₁ → N₂) → F N₁ → F N₂)
    (mapG : ∀ {N₁ N₂ : Type}, (N₁ → N₂) → G N₁ → G N₂)
    (hF : PreservesInjectivity F mapF)
    (hG : PreservesInjectivity G mapG) :
    PreservesInjectivity (fun N => F (G N)) (fun ι => mapF (mapG ι)) := by
  intro N₁ N₂ ι hι
  exact hF (G N₁) (G N₂) (mapG ι) (hG N₁ N₂ ι hι)

private lemma retract_preserves_inj (F G : Type → Type)
    (mapF : ∀ {N₁ N₂ : Type}, (N₁ → N₂) → F N₁ → F N₂)
    (mapG : ∀ {N₁ N₂ : Type}, (N₁ → N₂) → G N₁ → G N₂)
    (inc : ∀ N, F N → G N) (ret : ∀ N, G N → F N)
    (hri : ∀ N x, ret N (inc N x) = x)
    (hnat : ∀ (N₁ N₂ : Type) (ι : N₁ → N₂) (x : F N₁), mapG ι (inc N₁ x) = inc N₂ (mapF ι x))
    (hG : PreservesInjectivity G mapG) :
    PreservesInjectivity F mapF := by
  intro N₁ N₂ ι hι u v huv
  dsimp only at huv
  have hG_eq : mapG ι (inc N₁ u) = mapG ι (inc N₁ v) := by
    rw [hnat N₁ N₂ ι u, hnat N₁ N₂ ι v, huv]
  have hinc_eq : inc N₁ u = inc N₁ v := hG N₁ N₂ ι hι (inc N₁ u) (inc N₁ v) hG_eq
  calc u = ret N₁ (inc N₁ u) := (hri N₁ u).symm
    _ = ret N₁ (inc N₁ v) := by rw [hinc_eq]
    _ = v := hri N₁ v

theorem OMA.solution : type_of% @OMA.S_mo_238033.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ m
    exact ⟨diskMul_assoc, fun f w => ⟨diskMul_one_left f w, diskMul_one_right f w⟩,
      diskDiff_sq m, diskDiff_leibniz m, diskHomotopy_spec m, disk_acyclic m⟩
  · intro k _ A B _ _ _ _ dA dB f hA hB hf
    exact rlp_J_iff_fibration A B dA dB f hA hB hf
  · intro k _ A B _ _ _ _ dA dB f hA hB hf
    exact rlp_I_iff_acyclic_fibration A B dA dB f hA hB hf
  · intro k _ A B C _ _ _ _ _ _ dA dB dC f g hB hC hf hg
    exact qis_two_out_of_three A B C dA dB dC f g hB hC hf hg
  · intro k _ A B A' B' _ _ _ _ _ _ _ _ dA dB dA' dB' f g iA rA iB rB hiA hrA hiB hrB hret
    exact retract_closure A B A' B' dA dB dA' dB' f g iA rA iB rB hiA hrA hiB hrB hret
  · exact ⟨free_preserves_inj, comp_preserves_inj, retract_preserves_inj⟩
