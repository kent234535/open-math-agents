import OMAStatements.S_mo_122420

namespace OMA.P_mo_122420

open OMA.S_mo_122420

/-! ## Section 1: Elementary `FieldS` and `kSum` lemmas -/

private lemma k_add_zero (K : FieldS) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private lemma k_neg_add_cancel (K : FieldS) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg_cancel]

private lemma k_add_left_cancel (K : FieldS) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  calc b = K.add K.zero b := (K.zero_add b).symm
    _ = K.add (K.add (K.neg a) a) b := by rw [k_neg_add_cancel]
    _ = K.add (K.neg a) (K.add a b) := K.add_assoc _ _ _
    _ = K.add (K.neg a) (K.add a c) := by rw [h]
    _ = K.add (K.add (K.neg a) a) c := (K.add_assoc _ _ _).symm
    _ = K.add K.zero c := by rw [k_neg_add_cancel]
    _ = c := K.zero_add c

private lemma k_neg_zero (K : FieldS) : K.neg K.zero = K.zero := by
  apply k_add_left_cancel K (a := K.zero)
  rw [K.add_neg_cancel, K.zero_add]

private lemma k_neg_neg (K : FieldS) (a : K.Carrier) : K.neg (K.neg a) = a := by
  apply k_add_left_cancel K (a := K.neg a)
  rw [K.add_neg_cancel, k_neg_add_cancel]

private lemma k_neg_add (K : FieldS) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  apply k_add_left_cancel K (a := K.add a b)
  rw [K.add_neg_cancel]
  calc K.zero = K.add K.zero K.zero := (K.zero_add K.zero).symm
    _ = K.add (K.add a (K.neg a)) (K.add b (K.neg b)) := by rw [K.add_neg_cancel, K.add_neg_cancel]
    _ = K.add a (K.add (K.neg a) (K.add b (K.neg b))) := K.add_assoc _ _ _
    _ = K.add a (K.add (K.add (K.neg a) b) (K.neg b)) := by rw [← K.add_assoc (K.neg a)]
    _ = K.add a (K.add (K.add b (K.neg a)) (K.neg b)) := by rw [K.add_comm (K.neg a) b]
    _ = K.add a (K.add b (K.add (K.neg a) (K.neg b))) := by rw [K.add_assoc b]
    _ = K.add (K.add a b) (K.add (K.neg a) (K.neg b)) := (K.add_assoc _ _ _).symm

private lemma k_sub_self (K : FieldS) (a : K.Carrier) : kSub K a a = K.zero :=
  K.add_neg_cancel a

private lemma k_sub_zero (K : FieldS) (a : K.Carrier) : kSub K a K.zero = a := by
  simp only [kSub, k_neg_zero, k_add_zero]

private lemma k_zero_sub (K : FieldS) (a : K.Carrier) : kSub K K.zero a = K.neg a := by
  simp only [kSub, K.zero_add]

private lemma k_add_sub_cancel (K : FieldS) (a b : K.Carrier) :
    K.add b (kSub K a b) = a := by
  simp only [kSub]
  rw [K.add_comm a (K.neg b), ← K.add_assoc, K.add_neg_cancel, K.zero_add]

private lemma k_right_distrib (K : FieldS) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private lemma k_mul_zero (K : FieldS) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  apply k_add_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, k_add_zero]

private lemma k_zero_mul (K : FieldS) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

private lemma k_mul_one (K : FieldS) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private lemma k_mul_neg (K : FieldS) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply k_add_left_cancel K (a := K.mul a b)
  rw [← K.left_distrib, K.add_neg_cancel, k_mul_zero, K.add_neg_cancel]

private lemma k_sub_add_sub (K : FieldS) (a b c d : K.Carrier) :
    K.add (kSub K a b) (kSub K c d) = kSub K (K.add a c) (K.add b d) := by
  simp only [kSub, k_neg_add]
  calc K.add (K.add a (K.neg b)) (K.add c (K.neg d))
      = K.add a (K.add (K.neg b) (K.add c (K.neg d))) := K.add_assoc _ _ _
    _ = K.add a (K.add (K.add (K.neg b) c) (K.neg d)) := by rw [← K.add_assoc (K.neg b)]
    _ = K.add a (K.add (K.add c (K.neg b)) (K.neg d)) := by rw [K.add_comm (K.neg b) c]
    _ = K.add a (K.add c (K.add (K.neg b) (K.neg d))) := by rw [K.add_assoc c]
    _ = K.add (K.add a c) (K.add (K.neg b) (K.neg d)) := (K.add_assoc _ _ _).symm

private lemma k_neg_sub (K : FieldS) (a b : K.Carrier) :
    K.neg (kSub K a b) = kSub K (K.neg a) (K.neg b) := by
  simp only [kSub, k_neg_add]

private lemma kSum_congr (K : FieldS) {n : Nat} {f g : Fin n → K.Carrier}
    (h : ∀ i, f i = g i) : kSum K f = kSum K g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [kSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private lemma kSum_zero (K : FieldS) (n : Nat) :
    kSum K (fun _ : Fin n => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [kSum, ih, K.zero_add]

private lemma kSum_add (K : FieldS) {n : Nat} (f g : Fin n → K.Carrier) :
    kSum K (fun i => K.add (f i) (g i)) = K.add (kSum K f) (kSum K g) := by
  induction n with
  | zero => simp only [kSum, K.zero_add]
  | succ m ih =>
    simp only [kSum, ih]
    calc K.add (K.add (kSum K fun i => f i.castSucc) (kSum K fun i => g i.castSucc))
               (K.add (f (Fin.last m)) (g (Fin.last m)))
        = K.add (kSum K fun i => f i.castSucc)
                (K.add (kSum K fun i => g i.castSucc) (K.add (f (Fin.last m)) (g (Fin.last m)))) :=
          K.add_assoc _ _ _
      _ = K.add (kSum K fun i => f i.castSucc)
                (K.add (K.add (kSum K fun i => g i.castSucc) (f (Fin.last m))) (g (Fin.last m))) := by
          rw [← K.add_assoc (kSum K fun i => g i.castSucc)]
      _ = K.add (kSum K fun i => f i.castSucc)
                (K.add (K.add (f (Fin.last m)) (kSum K fun i => g i.castSucc)) (g (Fin.last m))) := by
          rw [K.add_comm (kSum K fun i => g i.castSucc)]
      _ = K.add (kSum K fun i => f i.castSucc)
                (K.add (f (Fin.last m)) (K.add (kSum K fun i => g i.castSucc) (g (Fin.last m)))) := by
          rw [K.add_assoc (f (Fin.last m))]
      _ = K.add (K.add (kSum K fun i => f i.castSucc) (f (Fin.last m)))
                (K.add (kSum K fun i => g i.castSucc) (g (Fin.last m))) :=
          (K.add_assoc _ _ _).symm

private lemma kSum_neg (K : FieldS) {n : Nat} (f : Fin n → K.Carrier) :
    kSum K (fun i => K.neg (f i)) = K.neg (kSum K f) := by
  induction n with
  | zero => simp only [kSum, k_neg_zero]
  | succ m ih => simp only [kSum, ih, k_neg_add]

private lemma kSum_sub (K : FieldS) {n : Nat} (f g : Fin n → K.Carrier) :
    kSum K (fun i => kSub K (f i) (g i)) = kSub K (kSum K f) (kSum K g) := by
  simp only [kSub, kSum_add, kSum_neg]

private lemma kSum_mul_left (K : FieldS) {n : Nat} (c : K.Carrier) (f : Fin n → K.Carrier) :
    K.mul c (kSum K f) = kSum K (fun i => K.mul c (f i)) := by
  induction n with
  | zero => simp only [kSum, k_mul_zero]
  | succ m ih => simp only [kSum, K.left_distrib, ih]

private lemma kSum_mul_right (K : FieldS) {n : Nat} (f : Fin n → K.Carrier) (c : K.Carrier) :
    K.mul (kSum K f) c = kSum K (fun i => K.mul (f i) c) := by
  induction n with
  | zero => simp only [kSum, k_zero_mul]
  | succ m ih => simp only [kSum, k_right_distrib, ih]

private lemma kSum_comm (K : FieldS) {m n : Nat} (f : Fin m → Fin n → K.Carrier) :
    kSum K (fun i => kSum K (fun j => f i j)) =
    kSum K (fun j => kSum K (fun i => f i j)) := by
  induction m with
  | zero => simp only [kSum, kSum_zero]
  | succ k ih => simp only [kSum, ih, kSum_add]

private lemma kSum_cast (K : FieldS) {a b : Nat} (hab : a = b) (g : Fin a → K.Carrier) :
    kSum K g = kSum K (fun x : Fin b => g ⟨x.val, by omega⟩) := by
  subst hab; rfl

private lemma kSum_fin2 (K : FieldS) (f : Fin 2 → K.Carrier) :
    kSum K f = K.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := by
  simp only [kSum, K.zero_add]; rfl

private lemma kSum_single (K : FieldS) {n : Nat} (f : Fin n → K.Carrier) (i0 : Fin n)
    (h : ∀ i : Fin n, i ≠ i0 → f i = K.zero) :
    kSum K f = f i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    change K.add (kSum K (fun i : Fin m => f i.castSucc)) (f (Fin.last m)) = f i0
    by_cases hlast : i0 = Fin.last m
    · subst hlast
      have h0 : kSum K (fun i : Fin m => f i.castSucc) = K.zero := by
        rw [kSum_congr K (g := fun _ => K.zero)]
        · exact kSum_zero K m
        · intro i
          apply h i.castSucc
          intro hc
          have hv : i.val = m := congrArg Fin.val hc
          have hi := i.isLt
          omega
      rw [h0, K.zero_add]
    · have hlt : i0.val < m := by
        have := i0.isLt
        have hne : i0.val ≠ m := fun hv => hlast (Fin.ext hv)
        omega
      let j0 : Fin m := ⟨i0.val, hlt⟩
      have hlast0 : f (Fin.last m) = K.zero := h (Fin.last m) (fun hc => hlast hc.symm)
      have hrec : kSum K (fun i : Fin m => f i.castSucc) = f j0.castSucc := by
        apply ih (fun i => f i.castSucc) j0
        intro i hi
        apply h i.castSucc
        intro hc
        have hv : i.castSucc.val = i0.val := congrArg Fin.val hc
        exact hi (Fin.ext hv)
      rw [hrec, hlast0, k_add_zero]
      rfl

private lemma kSum_succ_zero (K : FieldS) {n : Nat} (f : Fin (n + 1) → K.Carrier) :
    kSum K f = K.add (f ⟨0, Nat.zero_lt_succ n⟩) (kSum K (fun i : Fin n => f i.succ)) := by
  induction n with
  | zero =>
    change K.add K.zero (f (Fin.last 0)) = K.add (f ⟨0, Nat.zero_lt_succ 0⟩) K.zero
    rw [K.zero_add, k_add_zero]; rfl
  | succ m ih =>
    change K.add (kSum K (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) =
      K.add (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)
        (K.add (kSum K (fun i : Fin m => f i.castSucc.succ)) (f (Fin.last m).succ))
    rw [ih (fun i => f i.castSucc), K.add_assoc]
    rfl

private lemma kSum_tri_swap (K : FieldS) (r : Nat)
    (F : ∀ a b : Nat, a + b ≤ r → K.Carrier) :
    kSum K (fun j : Fin (r + 1) =>
      kSum K (fun k : Fin (r - j.val + 1) => F j.val k.val (by omega))) =
    kSum K (fun i : Fin (r + 1) =>
      kSum K (fun j : Fin (i.val + 1) => F j.val (i.val - j.val) (by omega))) := by
  let G : Fin (r + 1) → Fin (r + 1) → K.Carrier := fun j i =>
    if h : j.val ≤ i.val then F j.val (i.val - j.val) (by omega) else K.zero
  have h1 : ∀ j : Fin (r + 1),
      kSum K (fun k : Fin (r - j.val + 1) => F j.val k.val (by omega)) =
      kSum K (fun i : Fin (r + 1) => G j i) := by
    intro j
    have hsplit : ∀ (m : Nat) (hm : m ≤ r + 1),
        kSum K (fun i : Fin m => G j ⟨i.val, by omega⟩) =
        if h : j.val < m then
          kSum K (fun k : Fin (m - j.val) => F j.val k.val (by omega))
        else K.zero := by
      intro m
      induction m with
      | zero => intro _; simp only [kSum, Nat.not_lt_zero, ↓reduceDIte]
      | succ m ih =>
        intro hm
        change K.add (kSum K (fun i : Fin m => G j ⟨i.val, by omega⟩))
          (G j ⟨m, by omega⟩) = _
        rw [ih (by omega)]
        by_cases hjm : j.val < m
        · have hjm1 : j.val < m + 1 := by omega
          have hjle : j.val ≤ m := by omega
          simp only [hjm, hjm1, ↓reduceDIte]
          have hsub : m + 1 - j.val = (m - j.val) + 1 := by omega
          rw [kSum_cast K hsub]
          change K.add (kSum K (fun k : Fin (m - j.val) => F j.val k.val (by omega)))
            (G j ⟨m, by omega⟩) =
            K.add (kSum K (fun k : Fin (m - j.val) => F j.val k.val (by omega)))
              (F j.val (m - j.val) (by omega))
          simp only [G, hjle, ↓reduceDIte]
        · by_cases hjeq : j.val = m
          · have hjm1 : j.val < m + 1 := by omega
            have hjle : j.val ≤ m := by omega
            simp only [hjm, hjm1, ↓reduceDIte, K.zero_add, G, hjle]
            have hsub : m + 1 - j.val = 1 := by omega
            rw [kSum_cast K hsub]
            change F j.val (m - j.val) (by omega) = K.add K.zero (F j.val 0 (by omega))
            rw [K.zero_add]
            congr 1; omega
          · have hjm1 : ¬ j.val < m + 1 := by omega
            have hjle : ¬ j.val ≤ m := by omega
            simp only [hjm, hjm1, ↓reduceDIte, G, hjle, K.zero_add]
    have h := hsplit (r + 1) (Nat.le_refl _)
    have hjlt : j.val < r + 1 := j.isLt
    simp only [hjlt, ↓reduceDIte] at h
    have hsub : r - j.val + 1 = r + 1 - j.val := by omega
    rw [kSum_cast K hsub]
    exact h.symm
  have h2 : ∀ i : Fin (r + 1),
      kSum K (fun j : Fin (i.val + 1) => F j.val (i.val - j.val) (by omega)) =
      kSum K (fun j : Fin (r + 1) => G j i) := by
    intro i
    have hsplit : ∀ (m : Nat) (hm : m ≤ r + 1),
        i.val + 1 ≤ m →
        kSum K (fun j : Fin m => G ⟨j.val, by omega⟩ i) =
        kSum K (fun j : Fin (i.val + 1) => F j.val (i.val - j.val) (by omega)) := by
      intro m
      induction m with
      | zero => intro _ h; omega
      | succ m ih =>
        intro hm hi
        by_cases heq : m + 1 = i.val + 1
        · rw [kSum_cast K heq]
          apply kSum_congr K
          intro j
          have hji : j.val ≤ i.val := by omega
          simp only [G, hji, ↓reduceDIte]
        · change K.add (kSum K (fun j : Fin m => G ⟨j.val, by omega⟩ i))
            (G ⟨m, by omega⟩ i) = _
          have hle : i.val + 1 ≤ m := by omega
          rw [ih (by omega) hle]
          have hnot : ¬ m ≤ i.val := by omega
          simp only [G, hnot, ↓reduceDIte, k_add_zero]
    exact (hsplit (r + 1) (Nat.le_refl _) (by omega)).symm
  calc kSum K (fun j : Fin (r + 1) =>
        kSum K (fun k : Fin (r - j.val + 1) => F j.val k.val (by omega)))
      = kSum K (fun j : Fin (r + 1) => kSum K (fun i : Fin (r + 1) => G j i)) :=
        kSum_congr K h1
    _ = kSum K (fun i : Fin (r + 1) => kSum K (fun j : Fin (r + 1) => G j i)) :=
        kSum_comm K G
    _ = kSum K (fun i : Fin (r + 1) =>
        kSum K (fun j : Fin (i.val + 1) => F j.val (i.val - j.val) (by omega))) :=
        (kSum_congr K h2).symm

private lemma kSum_rev (K : FieldS) (n : Nat) (f : Fin (n + 1) → K.Carrier) :
    kSum K (fun i : Fin (n + 1) => f ⟨n - i.val, by omega⟩) = kSum K f := by
  induction n with
  | zero =>
    change K.add K.zero (f ⟨0, by omega⟩) = K.add K.zero (f (Fin.last 0))
    rfl
  | succ m ih =>
    rw [kSum_succ_zero K (fun i : Fin (m + 2) => f ⟨m + 1 - i.val, by omega⟩)]
    have hrest : kSum K (fun i : Fin (m + 1) => f ⟨m + 1 - i.succ.val, by omega⟩) =
        kSum K (fun i : Fin (m + 1) => f i.castSucc) := by
      have hcongr : kSum K (fun i : Fin (m + 1) => f ⟨m + 1 - i.succ.val, by omega⟩) =
          kSum K (fun i : Fin (m + 1) => f ⟨m - i.val, by omega⟩) := by
        apply kSum_congr K; intro i; congr 1; apply Fin.ext; simp only [Fin.succ]; omega
      rw [hcongr]
      exact ih (fun i => f i.castSucc)
    change K.add (f ⟨m + 1 - 0, by omega⟩)
        (kSum K (fun i : Fin (m + 1) => f ⟨m + 1 - i.succ.val, by omega⟩)) =
      K.add (kSum K (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1)))
    rw [hrest, K.add_comm]
    rfl

/-! ## Section 2: Bar coboundary properties and Part 1 (Flat graded deformation stability) -/

private lemma posWord_len_le_deg {dim : Nat → Nat} (w : PosWord dim) : w.len ≤ w.deg := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons d hd _ _ ih => simp only [PosWord.len, PosWord.deg]; omega

private lemma posWord_cons_ext {dim : Nat → Nat} {d1 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (b1 : Fin (dim d1)) (b2 : Fin (dim d2)) (r : PosWord dim) (hd : d1 = d2) (hb : b1.val = b2.val) :
    PosWord.cons d1 hd1 b1 r = PosWord.cons d2 hd2 b2 r := by
  subst hd; congr 1; exact Fin.ext hb

private lemma barCoboundary_zero (K : FieldS) (dim : Nat → Nat)
    (μ : ∀ d1 d2 : Nat, Fin (dim d1) → Fin (dim d2) → Fin (dim (d1 + d2)) → K.Carrier)
    (w : PosWord dim) :
    barCoboundary K dim μ (fun _ => K.zero) w = K.zero := by
  induction w with
  | nil => rfl
  | cons d1 hd1 b1 r ih =>
    cases r with
    | nil => rfl
    | cons d2 hd2 b2 rest =>
      simp only [barCoboundary]
      rw [ih, k_sub_zero]
      rw [kSum_congr K (g := fun _ => K.zero) (fun c => k_mul_zero K _)]
      exact kSum_zero K _

private lemma barCoboundary_add (K : FieldS) (dim : Nat → Nat)
    (μ : ∀ d1 d2 : Nat, Fin (dim d1) → Fin (dim d2) → Fin (dim (d1 + d2)) → K.Carrier)
    (f g : PosWord dim → K.Carrier) (w : PosWord dim) :
    barCoboundary K dim μ (fun u => K.add (f u) (g u)) w =
    K.add (barCoboundary K dim μ f w) (barCoboundary K dim μ g w) := by
  induction w generalizing f g with
  | nil => simp only [barCoboundary, K.zero_add]
  | cons d1 hd1 b1 r ih =>
    cases r with
    | nil => simp only [barCoboundary, K.zero_add]
    | cons d2 hd2 b2 rest =>
      simp only [barCoboundary]
      have h1 : kSum K (fun c => K.mul (μ d1 d2 b1 b2 c)
          (K.add (f (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest))
                 (g (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest)))) =
        K.add (kSum K (fun c => K.mul (μ d1 d2 b1 b2 c)
                (f (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest))))
              (kSum K (fun c => K.mul (μ d1 d2 b1 b2 c)
                (g (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest)))) := by
        rw [← kSum_add]
        exact kSum_congr K (fun c => K.left_distrib _ _ _)
      rw [h1, ih (fun u => f (.cons d1 hd1 b1 u)) (fun u => g (.cons d1 hd1 b1 u))]
      exact (k_sub_add_sub K _ _ _ _).symm

private lemma barCoboundary_neg (K : FieldS) (dim : Nat → Nat)
    (μ : ∀ d1 d2 : Nat, Fin (dim d1) → Fin (dim d2) → Fin (dim (d1 + d2)) → K.Carrier)
    (f : PosWord dim → K.Carrier) (w : PosWord dim) :
    barCoboundary K dim μ (fun u => K.neg (f u)) w =
    K.neg (barCoboundary K dim μ f w) := by
  induction w generalizing f with
  | nil => simp only [barCoboundary, k_neg_zero]
  | cons d1 hd1 b1 r ih =>
    cases r with
    | nil => simp only [barCoboundary, k_neg_zero]
    | cons d2 hd2 b2 rest =>
      simp only [barCoboundary]
      have h1 : kSum K (fun c => K.mul (μ d1 d2 b1 b2 c)
          (K.neg (f (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest)))) =
        K.neg (kSum K (fun c => K.mul (μ d1 d2 b1 b2 c)
                (f (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest)))) := by
        rw [← kSum_neg]
        exact kSum_congr K (fun c => k_mul_neg K _ _)
      rw [h1, ih (fun u => f (.cons d1 hd1 b1 u)), k_neg_sub]

private lemma barCoboundary_sub (K : FieldS) (dim : Nat → Nat)
    (μ : ∀ d1 d2 : Nat, Fin (dim d1) → Fin (dim d2) → Fin (dim (d1 + d2)) → K.Carrier)
    (f g : PosWord dim → K.Carrier) (w : PosWord dim) :
    barCoboundary K dim μ (fun u => kSub K (f u) (g u)) w =
    kSub K (barCoboundary K dim μ f w) (barCoboundary K dim μ g w) := by
  simp only [kSub, barCoboundary_add, barCoboundary_neg]

private lemma barCoboundary_kSum (K : FieldS) (dim : Nat → Nat)
    (μ : ∀ d1 d2 : Nat, Fin (dim d1) → Fin (dim d2) → Fin (dim (d1 + d2)) → K.Carrier)
    {n : Nat} (F : Fin n → PosWord dim → K.Carrier) (w : PosWord dim) :
    barCoboundary K dim μ (fun u => kSum K (fun i => F i u)) w =
    kSum K (fun i => barCoboundary K dim μ (F i) w) := by
  induction n with
  | zero => exact barCoboundary_zero K dim μ w
  | succ m ih =>
    simp only [kSum]
    rw [barCoboundary_add, ih (fun i => F i.castSucc)]

private lemma barCoboundary_smul (K : FieldS) (dim : Nat → Nat)
    (μ : ∀ d1 d2 : Nat, Fin (dim d1) → Fin (dim d2) → Fin (dim (d1 + d2)) → K.Carrier)
    (c : K.Carrier) (f : PosWord dim → K.Carrier) (w : PosWord dim) :
    barCoboundary K dim μ (fun u => K.mul c (f u)) w =
    K.mul c (barCoboundary K dim μ f w) := by
  induction w generalizing f with
  | nil => simp only [barCoboundary, k_mul_zero]
  | cons d1 hd1 b1 r ih =>
    cases r with
    | nil => simp only [barCoboundary, k_mul_zero]
    | cons d2 hd2 b2 rest =>
      simp only [barCoboundary, kSub, K.left_distrib, k_mul_neg, kSum_mul_left]
      rw [← ih (fun u => f (.cons d1 hd1 b1 u))]
      congr 1
      apply kSum_congr K
      intro x
      rw [← K.mul_assoc, K.mul_comm (μ d1 d2 b1 b2 x) c, K.mul_assoc]

private lemma barCoboundary_cochain (K : FieldS) (dim : Nat → Nat)
    (μ : ∀ d1 d2 : Nat, Fin (dim d1) → Fin (dim d2) → Fin (dim (d1 + d2)) → K.Carrier)
    {p q : Nat} {f : PosWord dim → K.Carrier} (hf : IsCochain K dim p q f) :
    IsCochain K dim (p + 1) q (barCoboundary K dim μ f) := by
  intro w hw
  induction w generalizing p q f with
  | nil => rfl
  | cons d1 hd1 b1 r ih =>
    cases r with
    | nil => rfl
    | cons d2 hd2 b2 rest =>
      simp only [barCoboundary]
      have h1 : kSum K (fun c => K.mul (μ d1 d2 b1 b2 c)
          (f (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest))) = K.zero := by
        rw [kSum_congr K (g := fun _ => K.zero)]
        · exact kSum_zero K _
        · intro c
          have hne : (PosWord.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest).len ≠ p ∨
              (PosWord.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest).deg ≠ q := by
            simp only [PosWord.len, PosWord.deg] at hw ⊢
            omega
          rw [hf _ hne, k_mul_zero]
      have h2 : barCoboundary K dim μ (fun u => f (.cons d1 hd1 b1 u))
          (.cons d2 hd2 b2 rest) = K.zero := by
        by_cases hp : p = 0
        · subst hp
          have hf0 : ∀ u, f (.cons d1 hd1 b1 u) = K.zero := by
            intro u; apply hf; left; simp only [PosWord.len]; omega
          have hcongr : (fun u => f (.cons d1 hd1 b1 u)) = (fun _ => K.zero) := funext hf0
          rw [hcongr]
          exact barCoboundary_zero K dim μ _
        · by_cases hq : d1 ≤ q
          · have hfc : IsCochain K dim (p - 1) (q - d1) (fun u => f (.cons d1 hd1 b1 u)) := by
              intro u hu; apply hf; simp only [PosWord.len, PosWord.deg]; omega
            have hne : (PosWord.cons d2 hd2 b2 rest).len ≠ (p - 1) + 1 ∨
                (PosWord.cons d2 hd2 b2 rest).deg ≠ q - d1 := by
              simp only [PosWord.len, PosWord.deg] at hw ⊢; omega
            exact ih hfc hne
          · have hf0 : ∀ u, f (.cons d1 hd1 b1 u) = K.zero := by
              intro u; apply hf; right; simp only [PosWord.deg]; omega
            have hcongr : (fun u => f (.cons d1 hd1 b1 u)) = (fun _ => K.zero) := funext hf0
            rw [hcongr]
            exact barCoboundary_zero K dim μ _
      rw [h1, h2, k_sub_self]

private lemma defBarCoboundary_sub (K : FieldS) (A : LocFinGradedAlg K) (m : Nat)
    (D : FlatGradedDef K A m)
    (f g : Fin (m + 1) → PosWord A.dim → K.Carrier) (r : Fin (m + 1)) (w : PosWord A.dim) :
    defBarCoboundary K A m D (fun i u => kSub K (f i u) (g i u)) r w =
    kSub K (defBarCoboundary K A m D f r w) (defBarCoboundary K A m D g r w) := by
  simp only [defBarCoboundary]
  rw [← kSum_sub]
  apply kSum_congr K
  intro j
  exact barCoboundary_sub K A.dim _ _ _ w

private lemma defBarCoboundary_cochain (K : FieldS) (A : LocFinGradedAlg K) (m : Nat)
    (D : FlatGradedDef K A m) {p q : Nat}
    {f : Fin (m + 1) → PosWord A.dim → K.Carrier}
    (hf : IsDefCochain K A.dim m p q f) :
    IsDefCochain K A.dim m (p + 1) q (defBarCoboundary K A m D f) := by
  intro r w hw
  simp only [defBarCoboundary]
  rw [kSum_congr K (g := fun _ => K.zero)]
  · exact kSum_zero K _
  · intro j
    exact barCoboundary_cochain K A.dim _ (hf ⟨r.val - j.val, by omega⟩) w hw

private lemma defBarCoboundary_sq (K : FieldS) (A : LocFinGradedAlg K) (m : Nat)
    (D : FlatGradedDef K A m)
    (f : Fin (m + 1) → PosWord A.dim → K.Carrier)
    (r : Fin (m + 1)) (w : PosWord A.dim) :
    defBarCoboundary K A m D (defBarCoboundary K A m D f) r w = K.zero := by
  induction w generalizing f with
  | nil =>
    simp only [defBarCoboundary, barCoboundary]
    exact kSum_zero K _
  | cons d1 hd1 b1 tail ih =>
    cases tail with
    | nil =>
      simp only [defBarCoboundary, barCoboundary]
      exact kSum_zero K _
    | cons d2 hd2 b2 tail2 =>
      cases tail2 with
      | nil =>
        simp only [defBarCoboundary, barCoboundary]
        rw [kSum_congr K (g := fun _ => K.zero)]
        · exact kSum_zero K _
        · intro j
          rw [k_sub_zero]
          rw [kSum_congr K (g := fun _ => K.zero)]
          · exact kSum_zero K _
          · intro c
            rw [kSum_congr K (g := fun _ => K.zero) (fun _ => rfl)]
            rw [kSum_zero, k_mul_zero]
      | cons d3 hd3 b3 rest =>
        -- Unfold outer defBarCoboundary
        simp only [defBarCoboundary]
        -- Each term j is barCoboundary (D.defCoeff j) (defBarCoboundary f (r - j)) w
        -- which is T1(j) - T2(j).
        have hstep : ∀ j : Fin (r.val + 1),
            barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩)
              (defBarCoboundary K A m D f ⟨r.val - j.val, by omega⟩)
              (.cons d1 hd1 b1 (.cons d2 hd2 b2 (.cons d3 hd3 b3 rest))) =
            kSub K
              (kSum K (fun k : Fin (r.val - j.val + 1) =>
                kSub K
                  (kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                    kSum K (fun e : Fin (A.dim (d1 + d2 + d3)) =>
                      K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                                   (D.defCoeff ⟨k.val, by omega⟩ (d1 + d2) d3 x b3 e))
                            (f ⟨r.val - j.val - k.val, by omega⟩
                              (.cons (d1 + d2 + d3) (by omega) e rest)))))
                  (kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                    K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                          (barCoboundary K A.dim (D.defCoeff ⟨k.val, by omega⟩)
                            (fun u => f ⟨r.val - j.val - k.val, by omega⟩
                              (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) x u))
                            (.cons d3 hd3 b3 rest))))))
              (kSub K
                (kSum K (fun k : Fin (r.val - j.val + 1) =>
                  kSub K
                    (kSum K (fun y : Fin (A.dim (d2 + d3)) =>
                      kSum K (fun e : Fin (A.dim (d1 + (d2 + d3))) =>
                        K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d2 d3 b2 b3 y)
                                     (D.defCoeff ⟨k.val, by omega⟩ d1 (d2 + d3) b1 y e))
                              (f ⟨r.val - j.val - k.val, by omega⟩
                                (.cons (d1 + (d2 + d3)) (by omega) e rest)))))
                    (kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                      K.mul (D.defCoeff ⟨k.val, by omega⟩ d1 d2 b1 b2 x)
                            (barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩)
                              (fun u => f ⟨r.val - j.val - k.val, by omega⟩
                                (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) x u))
                              (.cons d3 hd3 b3 rest))))))
                (barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩)
                  (defBarCoboundary K A m D (fun i u => f i (.cons d1 hd1 b1 u))
                    ⟨r.val - j.val, by omega⟩)
                  (.cons d2 hd2 b2 (.cons d3 hd3 b3 rest)))) := by
          intro j
          change kSub K
            (kSum K (fun c : Fin (A.dim (d1 + d2)) =>
              K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 c)
                    (defBarCoboundary K A m D f ⟨r.val - j.val, by omega⟩
                      (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c (.cons d3 hd3 b3 rest)))))
            (barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩)
              (fun u => defBarCoboundary K A m D f ⟨r.val - j.val, by omega⟩ (.cons d1 hd1 b1 u))
              (.cons d2 hd2 b2 (.cons d3 hd3 b3 rest))) = _
          congr 1
          · -- Left part: ∑ x, μ_j(b1,b2;x) * (defBarCoboundary f (r-j) (x · b3 · rest))
            simp only [defBarCoboundary, barCoboundary, kSum_mul_left]
            rw [kSum_comm K]
            apply kSum_congr K; intro k
            rw [← kSum_sub]
            apply kSum_congr K; intro x
            simp only [kSub, K.left_distrib, k_mul_neg, kSum_mul_left]
            congr 1
            apply kSum_congr K; intro e
            exact (K.mul_assoc _ _ _).symm
          · -- Right part: barCoboundary μ_j (fun u => defBarCoboundary f (r-j) (b1 · u)) (b2 · b3 · rest)
            have hL : (fun u => defBarCoboundary K A m D f ⟨r.val - j.val, by omega⟩ (.cons d1 hd1 b1 u)) =
                (fun u => kSub K
                  (kSum K (fun k : Fin (r.val - j.val + 1) =>
                    match u with
                    | .nil => K.zero
                    | .cons du hdu bu ru =>
                      kSum K (fun x : Fin (A.dim (d1 + du)) =>
                        K.mul (D.defCoeff ⟨k.val, by omega⟩ d1 du b1 bu x)
                              (f ⟨r.val - j.val - k.val, by omega⟩
                                (.cons (d1 + du) (Nat.add_pos_left hd1 du) x ru)))))
                  (defBarCoboundary K A m D (fun i v => f i (.cons d1 hd1 b1 v))
                    ⟨r.val - j.val, by omega⟩ u)) := by
              funext u
              cases u with
              | nil =>
                simp only [defBarCoboundary, barCoboundary, kSum_zero, k_sub_self]
              | cons du hdu bu ru =>
                simp only [defBarCoboundary, barCoboundary]
                exact kSum_sub K _ _
            have hrew := congrArg (fun fn => barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩) fn
              (.cons d2 hd2 b2 (.cons d3 hd3 b3 rest))) hL
            rw [hrew, barCoboundary_sub]
            congr 1
            rw [barCoboundary_kSum]
            apply kSum_congr K; intro k
            simp only [barCoboundary]
            congr 1
            · apply kSum_congr K; intro y
              rw [kSum_mul_left]
              apply kSum_congr K; intro e
              exact (K.mul_assoc _ _ _).symm
            · rw [barCoboundary_kSum]
              apply kSum_congr K; intro x
              exact barCoboundary_smul K A.dim _ _ _ _
        rw [kSum_congr K hstep, kSum_sub, kSum_sub]
        -- The induction hypothesis kills the last term!
        have hih : kSum K (fun j : Fin (r.val + 1) =>
            barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩)
              (defBarCoboundary K A m D (fun i u => f i (.cons d1 hd1 b1 u))
                ⟨r.val - j.val, by omega⟩)
              (.cons d2 hd2 b2 (.cons d3 hd3 b3 rest))) = K.zero :=
          ih (fun i u => f i (.cons d1 hd1 b1 u))
        rw [hih, k_sub_zero]
        -- Now we need to show the two double sums over (j, k) with j + k ≤ r are equal!
        -- Split each into (assoc term) - (cross term)
        have hsplit1 : kSum K (fun j : Fin (r.val + 1) =>
            kSum K (fun k : Fin (r.val - j.val + 1) =>
              kSub K
                (kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                  kSum K (fun e : Fin (A.dim (d1 + d2 + d3)) =>
                    K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                                 (D.defCoeff ⟨k.val, by omega⟩ (d1 + d2) d3 x b3 e))
                          (f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + d2 + d3) (by omega) e rest)))))
                (kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                  K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                        (barCoboundary K A.dim (D.defCoeff ⟨k.val, by omega⟩)
                          (fun u => f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) x u))
                          (.cons d3 hd3 b3 rest)))))) =
          kSub K
            (kSum K (fun j : Fin (r.val + 1) =>
              kSum K (fun k : Fin (r.val - j.val + 1) =>
                kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                  kSum K (fun e : Fin (A.dim (d1 + d2 + d3)) =>
                    K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                                 (D.defCoeff ⟨k.val, by omega⟩ (d1 + d2) d3 x b3 e))
                          (f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + d2 + d3) (by omega) e rest)))))))
            (kSum K (fun j : Fin (r.val + 1) =>
              kSum K (fun k : Fin (r.val - j.val + 1) =>
                kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                  K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                        (barCoboundary K A.dim (D.defCoeff ⟨k.val, by omega⟩)
                          (fun u => f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) x u))
                          (.cons d3 hd3 b3 rest)))))) := by
          rw [← kSum_sub]
          apply kSum_congr K; intro j
          exact kSum_sub K _ _
        have hsplit2 : kSum K (fun j : Fin (r.val + 1) =>
            kSum K (fun k : Fin (r.val - j.val + 1) =>
              kSub K
                (kSum K (fun y : Fin (A.dim (d2 + d3)) =>
                  kSum K (fun e : Fin (A.dim (d1 + (d2 + d3))) =>
                    K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d2 d3 b2 b3 y)
                                 (D.defCoeff ⟨k.val, by omega⟩ d1 (d2 + d3) b1 y e))
                          (f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + (d2 + d3)) (by omega) e rest)))))
                (kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                  K.mul (D.defCoeff ⟨k.val, by omega⟩ d1 d2 b1 b2 x)
                        (barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩)
                          (fun u => f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) x u))
                          (.cons d3 hd3 b3 rest)))))) =
          kSub K
            (kSum K (fun j : Fin (r.val + 1) =>
              kSum K (fun k : Fin (r.val - j.val + 1) =>
                kSum K (fun y : Fin (A.dim (d2 + d3)) =>
                  kSum K (fun e : Fin (A.dim (d1 + (d2 + d3))) =>
                    K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d2 d3 b2 b3 y)
                                 (D.defCoeff ⟨k.val, by omega⟩ d1 (d2 + d3) b1 y e))
                          (f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + (d2 + d3)) (by omega) e rest)))))))
            (kSum K (fun j : Fin (r.val + 1) =>
              kSum K (fun k : Fin (r.val - j.val + 1) =>
                kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                  K.mul (D.defCoeff ⟨k.val, by omega⟩ d1 d2 b1 b2 x)
                        (barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩)
                          (fun u => f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) x u))
                          (.cons d3 hd3 b3 rest)))))) := by
          rw [← kSum_sub]
          apply kSum_congr K; intro j
          exact kSum_sub K _ _
        rw [hsplit1, hsplit2]
        -- 1. Cross terms are equal by swapping (j, k) via kSum_tri_swap + kSum_rev!
        have hcross :
            kSum K (fun j : Fin (r.val + 1) =>
              kSum K (fun k : Fin (r.val - j.val + 1) =>
                kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                  K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                        (barCoboundary K A.dim (D.defCoeff ⟨k.val, by omega⟩)
                          (fun u => f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) x u))
                          (.cons d3 hd3 b3 rest))))) =
            kSum K (fun j : Fin (r.val + 1) =>
              kSum K (fun k : Fin (r.val - j.val + 1) =>
                kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                  K.mul (D.defCoeff ⟨k.val, by omega⟩ d1 d2 b1 b2 x)
                        (barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩)
                          (fun u => f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) x u))
                          (.cons d3 hd3 b3 rest))))) := by
          rw [kSum_tri_swap K r.val (fun a b _ =>
            kSum K (fun x : Fin (A.dim (d1 + d2)) =>
              K.mul (D.defCoeff ⟨a, by omega⟩ d1 d2 b1 b2 x)
                    (barCoboundary K A.dim (D.defCoeff ⟨b, by omega⟩)
                      (fun u => f ⟨r.val - a - b, by omega⟩
                        (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) x u))
                      (.cons d3 hd3 b3 rest))))]
          rw [kSum_tri_swap K r.val (fun a b _ =>
            kSum K (fun x : Fin (A.dim (d1 + d2)) =>
              K.mul (D.defCoeff ⟨b, by omega⟩ d1 d2 b1 b2 x)
                    (barCoboundary K A.dim (D.defCoeff ⟨a, by omega⟩)
                      (fun u => f ⟨r.val - a - b, by omega⟩
                        (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) x u))
                      (.cons d3 hd3 b3 rest))))]
          apply kSum_congr K; intro i
          rw [← kSum_rev K i.val (fun j : Fin (i.val + 1) =>
            kSum K (fun x : Fin (A.dim (d1 + d2)) =>
              K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                    (barCoboundary K A.dim (D.defCoeff ⟨i.val - j.val, by omega⟩)
                      (fun u => f ⟨r.val - j.val - (i.val - j.val), by omega⟩
                        (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) x u))
                      (.cons d3 hd3 b3 rest))))]
          apply kSum_congr K; intro j
          apply kSum_congr K; intro x
          have h1 : i.val - (i.val - j.val) = j.val := by omega
          have h2 : r.val - (i.val - j.val) - (i.val - (i.val - j.val)) =
              r.val - j.val - (i.val - j.val) := by omega
          have hf1 : (⟨i.val - (i.val - j.val), by omega⟩ : Fin (m + 1)) = ⟨j.val, by omega⟩ := Fin.ext h1
          have hf2 : (⟨r.val - (i.val - j.val) - (i.val - (i.val - j.val)), by omega⟩ : Fin (m + 1)) =
              ⟨r.val - j.val - (i.val - j.val), by omega⟩ := Fin.ext h2
          rw [hf1]
          congr 1
          congr 1
          funext u
          rw [hf2]
        -- 2. Associativity terms are equal by kSum_tri_swap + D.assoc!
        have hassoc :
            kSum K (fun j : Fin (r.val + 1) =>
              kSum K (fun k : Fin (r.val - j.val + 1) =>
                kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                  kSum K (fun e : Fin (A.dim (d1 + d2 + d3)) =>
                    K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                                 (D.defCoeff ⟨k.val, by omega⟩ (d1 + d2) d3 x b3 e))
                          (f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + d2 + d3) (by omega) e rest)))))) =
            kSum K (fun j : Fin (r.val + 1) =>
              kSum K (fun k : Fin (r.val - j.val + 1) =>
                kSum K (fun y : Fin (A.dim (d2 + d3)) =>
                  kSum K (fun e : Fin (A.dim (d1 + (d2 + d3))) =>
                    K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d2 d3 b2 b3 y)
                                 (D.defCoeff ⟨k.val, by omega⟩ d1 (d2 + d3) b1 y e))
                          (f ⟨r.val - j.val - k.val, by omega⟩
                            (.cons (d1 + (d2 + d3)) (by omega) e rest)))))) := by
          rw [kSum_tri_swap K r.val (fun a b _ =>
            kSum K (fun x : Fin (A.dim (d1 + d2)) =>
              kSum K (fun e : Fin (A.dim (d1 + d2 + d3)) =>
                K.mul (K.mul (D.defCoeff ⟨a, by omega⟩ d1 d2 b1 b2 x)
                             (D.defCoeff ⟨b, by omega⟩ (d1 + d2) d3 x b3 e))
                      (f ⟨r.val - a - b, by omega⟩
                        (.cons (d1 + d2 + d3) (by omega) e rest)))))]
          rw [kSum_tri_swap K r.val (fun a b _ =>
            kSum K (fun y : Fin (A.dim (d2 + d3)) =>
              kSum K (fun e : Fin (A.dim (d1 + (d2 + d3))) =>
                K.mul (K.mul (D.defCoeff ⟨a, by omega⟩ d2 d3 b2 b3 y)
                             (D.defCoeff ⟨b, by omega⟩ d1 (d2 + d3) b1 y e))
                      (f ⟨r.val - a - b, by omega⟩
                        (.cons (d1 + (d2 + d3)) (by omega) e rest)))))]
          apply kSum_congr K; intro i
          -- Swap ∑ j, ∑ x, ∑ e to ∑ e, (∑ j, ∑ x, ...) * f(...)
          have hL : kSum K (fun j : Fin (i.val + 1) =>
              kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                kSum K (fun e : Fin (A.dim (d1 + d2 + d3)) =>
                  K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                               (D.defCoeff ⟨i.val - j.val, by omega⟩ (d1 + d2) d3 x b3 e))
                        (f ⟨r.val - j.val - (i.val - j.val), by omega⟩
                          (.cons (d1 + d2 + d3) (by omega) e rest))))) =
            kSum K (fun e : Fin (A.dim (d1 + d2 + d3)) =>
              K.mul (kSum K (fun j : Fin (i.val + 1) =>
                kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                  K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                        (D.defCoeff ⟨i.val - j.val, by omega⟩ (d1 + d2) d3 x b3 e))))
                (f ⟨r.val - i.val, by omega⟩ (.cons (d1 + d2 + d3) (by omega) e rest))) := by
            have h1 : kSum K (fun j : Fin (i.val + 1) =>
                kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                  kSum K (fun e : Fin (A.dim (d1 + d2 + d3)) =>
                    K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                                 (D.defCoeff ⟨i.val - j.val, by omega⟩ (d1 + d2) d3 x b3 e))
                          (f ⟨r.val - j.val - (i.val - j.val), by omega⟩
                            (.cons (d1 + d2 + d3) (by omega) e rest))))) =
              kSum K (fun j : Fin (i.val + 1) =>
                kSum K (fun e : Fin (A.dim (d1 + d2 + d3)) =>
                  kSum K (fun x : Fin (A.dim (d1 + d2)) =>
                    K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d1 d2 b1 b2 x)
                                 (D.defCoeff ⟨i.val - j.val, by omega⟩ (d1 + d2) d3 x b3 e))
                          (f ⟨r.val - i.val, by omega⟩
                            (.cons (d1 + d2 + d3) (by omega) e rest))))) := by
              apply kSum_congr K; intro j
              rw [kSum_comm K]
              apply kSum_congr K; intro e
              apply kSum_congr K; intro x
              have hsub : r.val - j.val - (i.val - j.val) = r.val - i.val := by
                have := j.isLt; have := i.isLt; omega
              have hfin : (⟨r.val - j.val - (i.val - j.val), by omega⟩ : Fin (m + 1)) =
                  ⟨r.val - i.val, by omega⟩ := Fin.ext hsub
              rw [hfin]
            rw [h1, kSum_comm K]
            apply kSum_congr K; intro e
            rw [kSum_mul_right]
            apply kSum_congr K; intro j
            rw [kSum_mul_right]
          have hR : kSum K (fun j : Fin (i.val + 1) =>
              kSum K (fun y : Fin (A.dim (d2 + d3)) =>
                kSum K (fun e : Fin (A.dim (d1 + (d2 + d3))) =>
                  K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d2 d3 b2 b3 y)
                               (D.defCoeff ⟨i.val - j.val, by omega⟩ d1 (d2 + d3) b1 y e))
                        (f ⟨r.val - j.val - (i.val - j.val), by omega⟩
                          (.cons (d1 + (d2 + d3)) (by omega) e rest))))) =
            kSum K (fun e : Fin (A.dim (d1 + (d2 + d3))) =>
              K.mul (kSum K (fun j : Fin (i.val + 1) =>
                kSum K (fun y : Fin (A.dim (d2 + d3)) =>
                  K.mul (D.defCoeff ⟨j.val, by omega⟩ d2 d3 b2 b3 y)
                        (D.defCoeff ⟨i.val - j.val, by omega⟩ d1 (d2 + d3) b1 y e))))
                (f ⟨r.val - i.val, by omega⟩ (.cons (d1 + (d2 + d3)) (by omega) e rest))) := by
            have h1 : kSum K (fun j : Fin (i.val + 1) =>
                kSum K (fun y : Fin (A.dim (d2 + d3)) =>
                  kSum K (fun e : Fin (A.dim (d1 + (d2 + d3))) =>
                    K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d2 d3 b2 b3 y)
                                 (D.defCoeff ⟨i.val - j.val, by omega⟩ d1 (d2 + d3) b1 y e))
                          (f ⟨r.val - j.val - (i.val - j.val), by omega⟩
                            (.cons (d1 + (d2 + d3)) (by omega) e rest))))) =
              kSum K (fun j : Fin (i.val + 1) =>
                kSum K (fun e : Fin (A.dim (d1 + (d2 + d3))) =>
                  kSum K (fun y : Fin (A.dim (d2 + d3)) =>
                    K.mul (K.mul (D.defCoeff ⟨j.val, by omega⟩ d2 d3 b2 b3 y)
                                 (D.defCoeff ⟨i.val - j.val, by omega⟩ d1 (d2 + d3) b1 y e))
                          (f ⟨r.val - i.val, by omega⟩
                            (.cons (d1 + (d2 + d3)) (by omega) e rest))))) := by
              apply kSum_congr K; intro j
              rw [kSum_comm K]
              apply kSum_congr K; intro e
              apply kSum_congr K; intro y
              have hsub : r.val - j.val - (i.val - j.val) = r.val - i.val := by
                have := j.isLt; have := i.isLt; omega
              have hfin : (⟨r.val - j.val - (i.val - j.val), by omega⟩ : Fin (m + 1)) =
                  ⟨r.val - i.val, by omega⟩ := Fin.ext hsub
              rw [hfin]
            rw [h1, kSum_comm K]
            apply kSum_congr K; intro e
            rw [kSum_mul_right]
            apply kSum_congr K; intro j
            rw [kSum_mul_right]
          rw [hL, hR]
          -- Cast outer sum over Fin (A.dim (d1 + d2 + d3)) to Fin (A.dim (d1 + (d2 + d3)))
          have hd_eq : d1 + d2 + d3 = d1 + (d2 + d3) := Nat.add_assoc d1 d2 d3
          have hcast : ∀ (d d' : Nat) (hdd : d = d')
              (g1 : Fin (A.dim d) → K.Carrier) (g2 : Fin (A.dim d') → K.Carrier),
              (∀ e : Fin (A.dim d), g1 e = g2 ⟨e.val, by rw [← hdd]; exact e.isLt⟩) →
              kSum K g1 = kSum K g2 := by
            intro d d' hdd g1 g2 hg; subst hdd; exact kSum_congr K hg
          apply hcast (d1 + d2 + d3) (d1 + (d2 + d3)) hd_eq
          intro e
          have ha := D.assoc ⟨i.val, by omega⟩ d1 d2 d3 b1 b2 b3 e
          rw [ha]
          congr 1
          have hpw : PosWord.cons (d1 + d2 + d3) (by omega) e rest =
              PosWord.cons (d1 + (d2 + d3)) (by omega) ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩ rest :=
            posWord_cons_ext _ _ _ _ rest hd_eq rfl
          rw [hpw]
        rw [hcross, hassoc, k_sub_self]

private lemma part1_proof (K : FieldS) (A : LocFinGradedAlg K) (m : Nat)
    (D : FlatGradedDef K A m) :
    (∀ f r w, defBarCoboundary K A m D (defBarCoboundary K A m D f) r w = K.zero) ∧
    (IsKoszul K A → IsDefKoszul K A m D) := by
  refine ⟨defBarCoboundary_sq K A m D, ?_⟩
  intro hKos p q hp hpq f hf hcoc
  -- Construct g order-by-order up to k ≤ m
  have hind : ∀ k : Nat, k ≤ m →
      ∃ g : Fin (m + 1) → PosWord A.dim → K.Carrier,
        IsDefCochain K A.dim m (p - 1) q g ∧
        ∀ r : Fin (m + 1), r.val ≤ k → ∀ w, defBarCoboundary K A m D g r w = f r w := by
    intro k
    induction k with
    | zero =>
      intro _
      have hcoc0 : ∀ w, barCoboundary K A.dim A.mulCoeff (f ⟨0, Nat.zero_lt_succ m⟩) w = K.zero := by
        intro w
        have h := hcoc ⟨0, Nat.zero_lt_succ m⟩ w
        simp only [defBarCoboundary, kSum, K.zero_add, Fin.last] at h
        rw [D.zero_eq] at h
        exact h
      obtain ⟨g0, hg0c, hg0eq⟩ := hKos p q hp hpq (f ⟨0, Nat.zero_lt_succ m⟩) (hf ⟨0, Nat.zero_lt_succ m⟩) hcoc0
      refine ⟨fun r w => if r.val = 0 then g0 w else K.zero, ?_, ?_⟩
      · intro r w hw
        by_cases hr : r.val = 0
        · simp only [hr, ↓reduceIte]; exact hg0c w hw
        · simp only [hr, ↓reduceIte]
      · intro r hr w
        have hrval : r.val = 0 := Nat.eq_zero_of_le_zero hr
        rcases r with ⟨rv, rlt⟩; dsimp only at hrval; subst hrval
        simp only [defBarCoboundary, kSum, K.zero_add, Fin.last]
        rw [D.zero_eq]
        simp only [↓reduceIte]
        exact hg0eq w
    | succ k ih =>
      intro hk
      obtain ⟨g, hgc, hgeq⟩ := ih (by omega)
      let rem : Fin (m + 1) → PosWord A.dim → K.Carrier :=
        fun r w => kSub K (f r w) (defBarCoboundary K A m D g r w)
      have hrem_zero : ∀ r : Fin (m + 1), r.val ≤ k → ∀ w, rem r w = K.zero := by
        intro r hr w
        simp only [rem, hgeq r hr w, k_sub_self]
      have hrem_cochain : IsDefCochain K A.dim m p q rem := by
        intro r w hw
        have hdg : IsDefCochain K A.dim m ((p - 1) + 1) q (defBarCoboundary K A m D g) :=
          defBarCoboundary_cochain K A m D hgc
        have hp1 : (p - 1) + 1 = p := by omega
        rw [hp1] at hdg
        simp only [rem, hf r w hw, hdg r w hw, k_sub_self]
      have hrem_coc : ∀ r w, defBarCoboundary K A m D rem r w = K.zero := by
        intro r w
        simp only [rem]
        rw [defBarCoboundary_sub, hcoc r w, defBarCoboundary_sq, k_sub_self]
      have hrem_coc_k1 : ∀ w, barCoboundary K A.dim A.mulCoeff (rem ⟨k + 1, by omega⟩) w = K.zero := by
        intro w
        have h := hrem_coc ⟨k + 1, by omega⟩ w
        simp only [defBarCoboundary] at h
        rw [kSum_single K _ ⟨0, Nat.zero_lt_succ (k + 1)⟩] at h
        · simp only [Nat.sub_zero] at h
          rw [D.zero_eq] at h
          exact h
        · intro j hj
          have hjpos : 1 ≤ j.val := by
            have : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
            omega
          have hrz : rem ⟨k + 1 - j.val, by omega⟩ = (fun _ => K.zero) :=
            funext (hrem_zero ⟨k + 1 - j.val, by omega⟩ (by show k + 1 - j.val ≤ k; omega))
          rw [hrz]
          exact barCoboundary_zero K A.dim _ w
      obtain ⟨u, huc, hueq⟩ := hKos p q hp hpq (rem ⟨k + 1, by omega⟩) (hrem_cochain ⟨k + 1, by omega⟩) hrem_coc_k1
      let g' : Fin (m + 1) → PosWord A.dim → K.Carrier :=
        fun r w => if r.val = k + 1 then K.add (g r w) (u w) else g r w
      refine ⟨g', ?_, ?_⟩
      · intro r w hw
        simp only [g']
        by_cases hr : r.val = k + 1
        · simp only [hr, ↓reduceIte, hgc r w hw, huc w hw, K.zero_add]
        · simp only [hr, ↓reduceIte, hgc r w hw]
      · intro r hr w
        by_cases hrk : r.val ≤ k
        · have hcongr : defBarCoboundary K A m D g' r w = defBarCoboundary K A m D g r w := by
            simp only [defBarCoboundary]
            apply kSum_congr K; intro j
            have hne : r.val - j.val ≠ k + 1 := by omega
            have hfeq : g' ⟨r.val - j.val, by omega⟩ = g ⟨r.val - j.val, by omega⟩ := by
              funext x; simp only [g', hne, ↓reduceIte]
            rw [hfeq]
          rw [hcongr]
          exact hgeq r hrk w
        · have hrval : r.val = k + 1 := by omega
          rcases r with ⟨rv, rlt⟩; dsimp only at hrval; subst hrval
          simp only [defBarCoboundary]
          have hdiff : ∀ j : Fin (k + 1 + 1),
              barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩)
                (g' ⟨k + 1 - j.val, by omega⟩) w =
              K.add (barCoboundary K A.dim (D.defCoeff ⟨j.val, by omega⟩)
                      (g ⟨k + 1 - j.val, by omega⟩) w)
                    (if j.val = 0 then barCoboundary K A.dim A.mulCoeff u w else K.zero) := by
            intro j
            by_cases hj0 : j.val = 0
            · have hsub : k + 1 - j.val = k + 1 := by omega
              have hjfin : (⟨j.val, by omega⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
              have hfeq : g' ⟨k + 1 - j.val, by omega⟩ =
                  (fun x => K.add (g ⟨k + 1 - j.val, by omega⟩ x) (u x)) := by
                funext x; simp only [g', hsub, ↓reduceIte]
              rw [hfeq, barCoboundary_add, hjfin, D.zero_eq]
              simp only [hj0, ↓reduceIte]
            · have hne : k + 1 - j.val ≠ k + 1 := by omega
              have hfeq : g' ⟨k + 1 - j.val, by omega⟩ = g ⟨k + 1 - j.val, by omega⟩ := by
                funext x; simp only [g', hne, ↓reduceIte]
              rw [hfeq]
              simp only [hj0, ↓reduceIte, k_add_zero]
          rw [kSum_congr K hdiff, kSum_add]
          have hsingle : kSum K (fun j : Fin (k + 1 + 1) =>
              if j.val = 0 then barCoboundary K A.dim A.mulCoeff u w else K.zero) =
              barCoboundary K A.dim A.mulCoeff u w := by
            rw [kSum_single K _ ⟨0, Nat.zero_lt_succ (k + 1)⟩]
            · simp only [↓reduceIte]
            · intro j hj
              have : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
              simp only [this, ↓reduceIte]
          rw [hsingle, hueq w]
          exact k_add_sub_cancel K (f ⟨k + 1, by omega⟩ w)
            (defBarCoboundary K A m D g ⟨k + 1, by omega⟩ w)
  obtain ⟨g, hgc, hgeq⟩ := hind m (Nat.le_refl m)
  exact ⟨g, hgc, fun r w => hgeq r (Nat.le_of_lt_succ r.isLt) w⟩

/-! ## Section 3: Part 2 — Koszulity of `A_0 = K⟨x, y⟩ / (x^2, x y)` -/

private def a0MulCoeff (K : FieldS) (d1 d2 : Nat)
    (a : Fin (a0Dim d1)) (b : Fin (a0Dim d2)) (c : Fin (a0Dim (d1 + d2))) : K.Carrier :=
  if d1 = 0 then
    if b.val = c.val then K.one else K.zero
  else if d2 = 0 then
    if a.val = c.val then K.one else K.zero
  else
    if a.val = 1 ∧ b.val = c.val then K.one else K.zero

private lemma a0Dim_pos (d : Nat) (hd : 0 < d) : a0Dim d = 2 := by
  cases d with
  | zero => omega
  | succ _ => rfl

private lemma a0Fin_lt {d : Nat} (hd : 0 < d) (b : Fin (a0Dim d)) : b.val < 2 := by
  have h := b.isLt; cases d with | zero => omega | succ _ => exact h

private def a0Alg (K : FieldS) : LocFinGradedAlg K where
  dim := a0Dim
  dim_zero := rfl
  mulCoeff := a0MulCoeff K
  assoc := by
    intro d1 d2 d3 a b c e
    by_cases h1 : d1 = 0
    · subst h1
      have hL : kSum K (fun x : Fin (a0Dim (0 + d2)) =>
          K.mul (a0MulCoeff K 0 d2 a b x) (a0MulCoeff K (0 + d2) d3 x c e)) =
          a0MulCoeff K (0 + d2) d3 ⟨b.val, by simp only [Nat.zero_add]; exact b.isLt⟩ c e := by
        rw [kSum_single K _ ⟨b.val, by simp only [Nat.zero_add]; exact b.isLt⟩]
        · simp only [a0MulCoeff, ↓reduceIte, K.one_mul]
        · intro x hx
          have hne : b.val ≠ x.val := fun hv => hx (Fin.ext hv.symm)
          simp only [a0MulCoeff, ↓reduceIte, hne, k_zero_mul]
      have he_lt : e.val < a0Dim (d2 + d3) := by
        have h := e.isLt; simp only [Nat.zero_add] at h; exact h
      have hR : kSum K (fun y : Fin (a0Dim (d2 + d3)) =>
          K.mul (a0MulCoeff K d2 d3 b c y)
            (a0MulCoeff K 0 (d2 + d3) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩)) =
          a0MulCoeff K d2 d3 b c ⟨e.val, he_lt⟩ := by
        rw [kSum_single K _ ⟨e.val, he_lt⟩]
        · simp only [a0MulCoeff, ↓reduceIte, k_mul_one]
        · intro y hy
          have hne : y.val ≠ e.val := fun hv => hy (Fin.ext hv)
          simp only [a0MulCoeff, ↓reduceIte, hne, k_mul_zero]
      rw [hL, hR]
      have h0d2 : ∀ (d : Nat) (hd : d = d2) (b' : Fin (a0Dim d)) (e' : Fin (a0Dim (d + d3))),
          b'.val = b.val → e'.val = e.val →
          a0MulCoeff K d d3 b' c e' = a0MulCoeff K d2 d3 b c ⟨e.val, he_lt⟩ := by
        intro d hd b' e' hb' he'; subst hd
        congr 1; exact Fin.ext hb'; exact Fin.ext he'
      exact h0d2 (0 + d2) (Nat.zero_add d2) _ e rfl rfl
    · by_cases h2 : d2 = 0
      · subst h2
        have hL : kSum K (fun x : Fin (a0Dim (d1 + 0)) =>
            K.mul (a0MulCoeff K d1 0 a b x) (a0MulCoeff K (d1 + 0) d3 x c e)) =
            a0MulCoeff K (d1 + 0) d3 ⟨a.val, by simp only [Nat.add_zero]; exact a.isLt⟩ c e := by
          rw [kSum_single K _ ⟨a.val, by simp only [Nat.add_zero]; exact a.isLt⟩]
          · simp only [a0MulCoeff, h1, ↓reduceIte, K.one_mul]
          · intro x hx
            have hne : a.val ≠ x.val := fun hv => hx (Fin.ext hv.symm)
            simp only [a0MulCoeff, h1, ↓reduceIte, hne, k_zero_mul]
        have hR : kSum K (fun y : Fin (a0Dim (0 + d3)) =>
            K.mul (a0MulCoeff K 0 d3 b c y)
              (a0MulCoeff K d1 (0 + d3) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩)) =
            a0MulCoeff K d1 (0 + d3) a ⟨c.val, by simp only [Nat.zero_add]; exact c.isLt⟩
              ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩ := by
          rw [kSum_single K _ ⟨c.val, by simp only [Nat.zero_add]; exact c.isLt⟩]
          · simp only [a0MulCoeff, ↓reduceIte, K.one_mul]
          · intro y hy
            have hne : c.val ≠ y.val := fun hv => hy (Fin.ext hv.symm)
            simp only [a0MulCoeff, ↓reduceIte, hne, k_zero_mul]
        rw [hL, hR]
        have h0d3 : ∀ (da db : Nat) (hda : da = d1) (hdb : db = d3)
            (a' : Fin (a0Dim da)) (c' : Fin (a0Dim db)) (e' : Fin (a0Dim (da + db))),
            a'.val = a.val → c'.val = c.val → e'.val = e.val →
            a0MulCoeff K da db a' c' e' = a0MulCoeff K d1 d3 a c ⟨e.val, by simp only [Nat.add_zero] at e; exact e.isLt⟩ := by
          intro da db hda hdb a' c' e' ha' hc' he'; subst hda; subst hdb
          congr 1; exact Fin.ext ha'; exact Fin.ext hc'; exact Fin.ext he'
        exact (h0d3 (d1 + 0) d3 (Nat.add_zero d1) rfl _ c e rfl rfl rfl).trans
          (h0d3 d1 (0 + d3) rfl (Nat.zero_add d3) a _ _ rfl rfl rfl).symm
      · by_cases h3 : d3 = 0
        · subst h3
          have h12 : d1 + d2 ≠ 0 := by omega
          have hL : kSum K (fun x : Fin (a0Dim (d1 + d2)) =>
              K.mul (a0MulCoeff K d1 d2 a b x) (a0MulCoeff K (d1 + d2) 0 x c e)) =
              a0MulCoeff K d1 d2 a b ⟨e.val, by simp only [Nat.add_zero] at e; exact e.isLt⟩ := by
            rw [kSum_single K _ ⟨e.val, by simp only [Nat.add_zero] at e; exact e.isLt⟩]
            · simp only [a0MulCoeff, h12, ↓reduceIte, k_mul_one]
            · intro x hx
              have hne : x.val ≠ e.val := fun hv => hx (Fin.ext hv)
              simp only [a0MulCoeff, h12, ↓reduceIte, hne, k_mul_zero]
          have hR : kSum K (fun y : Fin (a0Dim (d2 + 0)) =>
              K.mul (a0MulCoeff K d2 0 b c y)
                (a0MulCoeff K d1 (d2 + 0) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩)) =
              a0MulCoeff K d1 (d2 + 0) a ⟨b.val, by simp only [Nat.add_zero]; exact b.isLt⟩
                ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩ := by
            rw [kSum_single K _ ⟨b.val, by simp only [Nat.add_zero]; exact b.isLt⟩]
            · simp only [a0MulCoeff, h2, ↓reduceIte, K.one_mul]
            · intro y hy
              have hne : b.val ≠ y.val := fun hv => hy (Fin.ext hv.symm)
              simp only [a0MulCoeff, h2, ↓reduceIte, hne, k_zero_mul]
          rw [hL, hR]
          simp only [Nat.add_zero]
        · -- All d1, d2, d3 ≥ 1
          have h12 : d1 + d2 ≠ 0 := by omega
          have h23 : d2 + d3 ≠ 0 := by omega
          have hb_lt : b.val < a0Dim (d1 + d2) := by
            rw [a0Dim_pos (d1 + d2) (by omega)]
            exact a0Fin_lt (by omega) b
          have hc_lt : c.val < a0Dim (d2 + d3) := by
            rw [a0Dim_pos (d2 + d3) (by omega)]
            exact a0Fin_lt (by omega) c
          have hL : kSum K (fun x : Fin (a0Dim (d1 + d2)) =>
              K.mul (a0MulCoeff K d1 d2 a b x) (a0MulCoeff K (d1 + d2) d3 x c e)) =
              if a.val = 1 ∧ b.val = 1 ∧ c.val = e.val then K.one else K.zero := by
            rw [kSum_single K _ ⟨b.val, hb_lt⟩]
            · simp only [a0MulCoeff, h1, h2, h3, h12, ↓reduceIte]
              by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1 <;> by_cases hce : c.val = e.val <;>
                simp only [ha1, hb1, hce, and_self, and_true, and_false,
                           ↓reduceIte, K.one_mul, k_zero_mul, k_mul_zero]
            · intro x hx
              have hne : b.val ≠ x.val := fun hv => hx (Fin.ext hv.symm)
              simp only [a0MulCoeff, h1, h2, hne, and_false, ↓reduceIte, k_zero_mul]
          have hR : kSum K (fun y : Fin (a0Dim (d2 + d3)) =>
              K.mul (a0MulCoeff K d2 d3 b c y)
                (a0MulCoeff K d1 (d2 + d3) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩)) =
              if a.val = 1 ∧ b.val = 1 ∧ c.val = e.val then K.one else K.zero := by
            rw [kSum_single K _ ⟨c.val, hc_lt⟩]
            · simp only [a0MulCoeff, h1, h2, h3, h23, ↓reduceIte]
              by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1 <;> by_cases hce : c.val = e.val <;>
                simp only [ha1, hb1, hce, and_self, and_true, and_false,
                           ↓reduceIte, K.one_mul, k_zero_mul, k_mul_zero]
            · intro y hy
              have hne : c.val ≠ y.val := fun hv => hy (Fin.ext hv.symm)
              simp only [a0MulCoeff, h2, h3, hne, and_false, ↓reduceIte, k_zero_mul]
          rw [hL, hR]

/-- Simplified evaluation of `barCoboundary` for `A_0`. -/
private lemma a0_barCoboundary_step (K : FieldS) (f : PosWord a0Dim → K.Carrier)
    (d1 : Nat) (hd1 : 0 < d1) (b1 : Fin (a0Dim d1))
    (d2 : Nat) (hd2 : 0 < d2) (b2 : Fin (a0Dim d2)) (rest : PosWord a0Dim) :
    barCoboundary K a0Dim (a0MulCoeff K) f (.cons d1 hd1 b1 (.cons d2 hd2 b2 rest)) =
    kSub K
      (if b1.val = 1 then
        f (.cons (d1 + d2) (Nat.add_pos_left hd1 d2)
          ⟨b2.val, by rw [a0Dim_pos (d1 + d2) (by omega)]; exact a0Fin_lt hd2 b2⟩
          rest)
       else K.zero)
      (barCoboundary K a0Dim (a0MulCoeff K) (fun r => f (.cons d1 hd1 b1 r)) (.cons d2 hd2 b2 rest)) := by
  simp only [barCoboundary]
  congr 1
  have h1 : d1 ≠ 0 := by omega
  have h2 : d2 ≠ 0 := by omega
  have hb2_lt : b2.val < a0Dim (d1 + d2) := by
    rw [a0Dim_pos (d1 + d2) (by omega)]
    exact a0Fin_lt hd2 b2
  rw [kSum_single K _ ⟨b2.val, hb2_lt⟩]
  · simp only [a0MulCoeff, h1, h2, ↓reduceIte]
    by_cases hb1 : b1.val = 1
    · simp only [hb1, and_self, ↓reduceIte, K.one_mul]
    · simp only [hb1, false_and, ↓reduceIte, k_zero_mul]
  · intro c hc
    have hne : b2.val ≠ c.val := fun hv => hc (Fin.ext hv.symm)
    simp only [a0MulCoeff, h1, h2, hne, and_false, ↓reduceIte, k_zero_mul]

/-- Explicit 3-line contracting homotopy `h : C^{p, q}(A_0) → C^{p-1, q}(A_0)` for `p < q`. -/
private def a0Homotopy (K : FieldS) (f : PosWord a0Dim → K.Carrier) : PosWord a0Dim → K.Carrier
  | .nil => K.zero
  | .cons d hd b rest =>
    if h2 : 2 ≤ d then
      f (.cons 1 (by omega) ⟨1, by decide⟩
        (.cons (d - 1) (by omega)
          ⟨b.val, by rw [a0Dim_pos (d - 1) (by omega)]; exact a0Fin_lt hd b⟩
          rest))
    else if b.val = 0 then
      K.neg (a0Homotopy K (fun r => f (.cons d hd b r)) rest)
    else
      K.zero

private lemma a0Homotopy_cochain (K : FieldS) {p q : Nat} (hp : 1 ≤ p)
    {f : PosWord a0Dim → K.Carrier} (hf : IsCochain K a0Dim p q f) :
    IsCochain K a0Dim (p - 1) q (a0Homotopy K f) := by
  intro w hw
  induction w generalizing p q f with
  | nil => rfl
  | cons d hd b rest ih =>
    simp only [a0Homotopy]
    by_cases h2 : 2 ≤ d
    · simp only [h2, ↓reduceDIte]
      apply hf
      simp only [PosWord.len, PosWord.deg] at hw ⊢
      omega
    · simp only [h2, ↓reduceDIte]
      by_cases hb0 : b.val = 0
      · simp only [hb0, ↓reduceIte]
        have hd1 : d = 1 := by omega
        by_cases hp2 : 2 ≤ p
        · by_cases hq1 : 1 ≤ q
          · have hfc : IsCochain K a0Dim (p - 1) (q - 1) (fun r => f (.cons d hd b r)) := by
              intro r hr; apply hf; simp only [PosWord.len, PosWord.deg]; omega
            have hne : rest.len ≠ (p - 1) - 1 ∨ rest.deg ≠ q - 1 := by
              simp only [PosWord.len, PosWord.deg] at hw ⊢; omega
            rw [ih (by omega) hfc hne, k_neg_zero]
          · have hf0 : ∀ r, f (.cons d hd b r) = K.zero := by
              intro r; apply hf; right; simp only [PosWord.deg]; omega
            have h0 : a0Homotopy K (fun r => f (.cons d hd b r)) rest = K.zero := by
              have hcongr : (fun r => f (.cons d hd b r)) = (fun _ => K.zero) := funext hf0
              rw [hcongr]
              clear hcongr hf0 ih hw
              induction rest with
              | nil => rfl
              | cons d' hd' b' r' ihr =>
                simp only [a0Homotopy]
                by_cases h2' : 2 ≤ d'
                · simp only [h2', ↓reduceDIte]
                · simp only [h2', ↓reduceDIte]
                  by_cases hb' : b'.val = 0
                  · simp only [hb', ↓reduceIte, ihr, k_neg_zero]
                  · simp only [hb', ↓reduceIte]
            rw [h0, k_neg_zero]
        · have hp1 : p = 1 := by omega
          have h0 : a0Homotopy K (fun r => f (.cons d hd b r)) rest = K.zero := by
            have hf0 : ∀ r, r.len ≠ 0 → f (.cons d hd b r) = K.zero := by
              intro r hr; apply hf; left; simp only [PosWord.len]; omega
            cases rest with
            | nil => rfl
            | cons d' hd' b' r' =>
              simp only [a0Homotopy]
              by_cases h2' : 2 ≤ d'
              · simp only [h2', ↓reduceDIte]
                apply hf0; simp only [PosWord.len]; omega
              · simp only [h2', ↓reduceDIte]
                by_cases hb' : b'.val = 0
                · simp only [hb', ↓reduceIte]
                  have hf1 : (fun u => f (.cons d hd b (.cons d' hd' b' u))) = (fun _ => K.zero) := by
                    funext u; apply hf0; simp only [PosWord.len]; omega
                  rw [hf1]
                  have hz : ∀ u, a0Homotopy K (fun _ => K.zero) u = K.zero := by
                    intro u
                    induction u with
                    | nil => rfl
                    | cons d'' hd'' b'' r'' ihu =>
                      simp only [a0Homotopy]
                      by_cases h2'' : 2 ≤ d''
                      · simp only [h2'', ↓reduceDIte]
                      · simp only [h2'', ↓reduceDIte]
                        by_cases hb'' : b''.val = 0
                        · simp only [hb'', ↓reduceIte, ihu, k_neg_zero]
                        · simp only [hb'', ↓reduceIte]
                  rw [hz, k_neg_zero]
                · simp only [hb', ↓reduceIte]
          rw [h0, k_neg_zero]
      · simp only [hb0, ↓reduceIte]

private lemma a0Homotopy_contract (K : FieldS) (f : PosWord a0Dim → K.Carrier)
    (w : PosWord a0Dim) (hlt : w.len < w.deg) :
    K.add (barCoboundary K a0Dim (a0MulCoeff K) (a0Homotopy K f) w)
          (a0Homotopy K (barCoboundary K a0Dim (a0MulCoeff K) f) w) = f w := by
  induction w generalizing f with
  | nil => simp only [PosWord.len, PosWord.deg] at hlt; omega
  | cons d1 hd1 b1 rest ih =>
    by_cases h2 : 2 ≤ d1
    · -- Case 1: d1 ≥ 2
      have hterm2 : a0Homotopy K (barCoboundary K a0Dim (a0MulCoeff K) f) (.cons d1 hd1 b1 rest) =
          kSub K (f (.cons d1 hd1 b1 rest))
            (barCoboundary K a0Dim (a0MulCoeff K)
              (fun r => f (.cons 1 (by omega) ⟨1, by decide⟩ r))
              (.cons (d1 - 1) (by omega)
                ⟨b1.val, by rw [a0Dim_pos (d1 - 1) (by omega)]; exact a0Fin_lt hd1 b1⟩
                rest)) := by
        simp only [a0Homotopy, h2, ↓reduceDIte]
        rw [a0_barCoboundary_step]
        simp only [↓reduceIte]
        congr 1
        have hd_eq : 1 + (d1 - 1) = d1 := by omega
        have hpw : PosWord.cons (1 + (d1 - 1)) (Nat.add_pos_left (by omega) (d1 - 1))
            ⟨b1.val, by rw [a0Dim_pos (1 + (d1 - 1)) (by omega)]; exact a0Fin_lt hd1 b1⟩
            rest = PosWord.cons d1 hd1 b1 rest :=
          posWord_cons_ext _ _ _ _ rest hd_eq rfl
        rw [hpw]
      have hterm1 : barCoboundary K a0Dim (a0MulCoeff K) (a0Homotopy K f) (.cons d1 hd1 b1 rest) =
          barCoboundary K a0Dim (a0MulCoeff K)
            (fun r => f (.cons 1 (by omega) ⟨1, by decide⟩ r))
            (.cons (d1 - 1) (by omega)
              ⟨b1.val, by rw [a0Dim_pos (d1 - 1) (by omega)]; exact a0Fin_lt hd1 b1⟩
              rest) := by
        cases rest with
        | nil => rfl
        | cons d2 hd2 b2 rest2 =>
          rw [a0_barCoboundary_step, a0_barCoboundary_step]
          congr 1
          · by_cases hb1 : b1.val = 1
            · simp only [hb1, ↓reduceIte, a0Homotopy, show 2 ≤ d1 + d2 by omega, ↓reduceDIte]
              have hd_eq : d1 + d2 - 1 = d1 - 1 + d2 := by omega
              have hpw : PosWord.cons (d1 + d2 - 1) (by omega)
                  ⟨b2.val, by rw [a0Dim_pos (d1 + d2 - 1) (by omega)]; exact a0Fin_lt hd2 b2⟩
                  rest2 =
                PosWord.cons (d1 - 1 + d2) (Nat.add_pos_left (by omega) d2)
                  ⟨b2.val, by rw [a0Dim_pos (d1 - 1 + d2) (by omega)]; exact a0Fin_lt hd2 b2⟩
                  rest2 :=
                posWord_cons_ext _ _ _ _ rest2 hd_eq rfl
              rw [hpw]
            · simp only [hb1, ↓reduceIte]
          · congr 1
            funext u
            simp only [a0Homotopy, h2, ↓reduceDIte]
      rw [hterm1, hterm2]
      exact k_add_sub_cancel K _ _
    · -- d1 = 1
      have hd1_eq : d1 = 1 := by omega
      have hrest_lt : rest.len < rest.deg := by
        simp only [PosWord.len, PosWord.deg] at hlt; omega
      by_cases hb0 : b1.val = 0
      · -- Case 2: d1 = 1, b1 = 0
        have hb1_ne : b1.val ≠ 1 := by omega
        have hD_step : ∀ g : PosWord a0Dim → K.Carrier,
            barCoboundary K a0Dim (a0MulCoeff K) g (.cons d1 hd1 b1 rest) =
            K.neg (barCoboundary K a0Dim (a0MulCoeff K) (fun r => g (.cons d1 hd1 b1 r)) rest) := by
          intro g
          cases rest with
          | nil => simp only [PosWord.len, PosWord.deg] at hrest_lt; omega
          | cons d2 hd2 b2 rest2 =>
            rw [a0_barCoboundary_step]
            simp only [hb1_ne, ↓reduceIte, k_zero_sub]
        have hL1 : (fun r => a0Homotopy K f (.cons d1 hd1 b1 r)) =
            (fun r => K.neg (a0Homotopy K (fun u => f (.cons d1 hd1 b1 u)) r)) := by
          funext r; simp only [a0Homotopy, h2, hb0, ↓reduceDIte, ↓reduceIte]
        have hL2 : (fun r => barCoboundary K a0Dim (a0MulCoeff K) f (.cons d1 hd1 b1 r)) =
            (fun r => K.neg (barCoboundary K a0Dim (a0MulCoeff K) (fun u => f (.cons d1 hd1 b1 u)) r)) := by
          funext r
          cases r with
          | nil => simp only [barCoboundary, k_neg_zero]
          | cons d2 hd2 b2 rest2 =>
            rw [a0_barCoboundary_step]
            simp only [hb1_ne, ↓reduceIte, k_zero_sub]
        have hhom_neg : ∀ (g : PosWord a0Dim → K.Carrier) (u : PosWord a0Dim),
            a0Homotopy K (fun v => K.neg (g v)) u = K.neg (a0Homotopy K g u) := by
          intro g u
          induction u generalizing g with
          | nil => simp only [a0Homotopy, k_neg_zero]
          | cons d' hd' b' r' ihu =>
            simp only [a0Homotopy]
            by_cases h2' : 2 ≤ d'
            · simp only [h2', ↓reduceDIte]
            · simp only [h2', ↓reduceDIte]
              by_cases hb' : b'.val = 0
              · simp only [hb', ↓reduceIte, ihu (fun v => g (.cons d' hd' b' v))]
              · simp only [hb', ↓reduceIte, k_neg_zero]
        rw [hD_step (a0Homotopy K f), hL1, barCoboundary_neg, k_neg_neg]
        simp only [a0Homotopy, h2, hb0, ↓reduceDIte, ↓reduceIte]
        rw [hL2, hhom_neg, k_neg_neg]
        exact ih (fun u => f (.cons d1 hd1 b1 u)) hrest_lt
      · -- Case 3: d1 = 1, b1 = 1
        have hb1_eq : b1.val = 1 := by
          have := a0Fin_lt hd1 b1; omega
        cases rest with
        | nil => simp only [PosWord.len, PosWord.deg] at hrest_lt; omega
        | cons d2 hd2 b2 rest2 =>
          have hterm2 : a0Homotopy K (barCoboundary K a0Dim (a0MulCoeff K) f)
              (.cons d1 hd1 b1 (.cons d2 hd2 b2 rest2)) = K.zero := by
            simp only [a0Homotopy, h2, hb0, ↓reduceDIte, ↓reduceIte]
          rw [hterm2, k_add_zero, a0_barCoboundary_step]
          simp only [hb1_eq, ↓reduceIte]
          have hL0 : (fun r => a0Homotopy K f (.cons d1 hd1 b1 r)) = (fun _ => K.zero) := by
            funext r; simp only [a0Homotopy, h2, hb0, ↓reduceDIte, ↓reduceIte]
          rw [hL0, barCoboundary_zero, k_sub_zero]
          simp only [a0Homotopy, show 2 ≤ d1 + d2 by omega, ↓reduceDIte]
          have hd_eq : d1 + d2 - 1 = d2 := by omega
          have hpw : PosWord.cons 1 (by omega) ⟨1, by decide⟩
              (PosWord.cons (d1 + d2 - 1) (by omega)
                ⟨b2.val, by rw [a0Dim_pos (d1 + d2 - 1) (by omega)]; exact a0Fin_lt hd2 b2⟩
                rest2) =
            PosWord.cons d1 hd1 b1 (PosWord.cons d2 hd2 b2 rest2) := by
            have hinner : PosWord.cons (d1 + d2 - 1) (by omega)
                ⟨b2.val, by rw [a0Dim_pos (d1 + d2 - 1) (by omega)]; exact a0Fin_lt hd2 b2⟩
                rest2 = PosWord.cons d2 hd2 b2 rest2 :=
              posWord_cons_ext _ _ _ _ rest2 hd_eq rfl
            rw [hinner]
            exact posWord_cons_ext _ _ _ _ _ hd1_eq.symm hb1_eq.symm
          rw [hpw]

private lemma a0Alg_isKoszul (K : FieldS) : IsKoszul K (a0Alg K) := by
  intro p q hp hpq f hf hcoc
  by_cases hlt : p < q
  · refine ⟨a0Homotopy K f, a0Homotopy_cochain K hp hf, ?_⟩
    intro w
    by_cases hbw : w.len = p ∧ w.deg = q
    · have hwlt : w.len < w.deg := by omega
      have h := a0Homotopy_contract K f w hwlt
      have hcoc_eq : barCoboundary K a0Dim (a0MulCoeff K) f = (fun _ => K.zero) := funext hcoc
      have hzero : a0Homotopy K (barCoboundary K a0Dim (a0MulCoeff K) f) w = K.zero := by
        rw [hcoc_eq]
        clear hcoc_eq h hcoc hwlt hbw hf
        induction w with
        | nil => rfl
        | cons d hd b r ih =>
          simp only [a0Homotopy]
          by_cases h2 : 2 ≤ d
          · simp only [h2, ↓reduceDIte]
          · simp only [h2, ↓reduceDIte]
            by_cases hb0 : b.val = 0
            · simp only [hb0, ↓reduceIte, ih, k_neg_zero]
            · simp only [hb0, ↓reduceIte]
      rw [hzero, k_add_zero] at h
      exact h
    · have hne : w.len ≠ p ∨ w.deg ≠ q := by
        by_cases hlen : w.len = p
        · right; intro hdeg; exact hbw ⟨hlen, hdeg⟩
        · left; exact hlen
      have hf0 : f w = K.zero := hf w hne
      have hd0 : barCoboundary K a0Dim (a0MulCoeff K) (a0Homotopy K f) w = K.zero := by
        have hco := barCoboundary_cochain K a0Dim (a0MulCoeff K) (a0Homotopy_cochain K hp hf)
        have hp1 : (p - 1) + 1 = p := by omega
        rw [hp1] at hco
        exact hco w hne
      change barCoboundary K a0Dim (a0MulCoeff K) (a0Homotopy K f) w = f w
      rw [hf0, hd0]
  · -- p > q: every (p, q)-cochain is identically 0 since w.len ≤ w.deg
    refine ⟨fun _ => K.zero, fun _ _ => rfl, ?_⟩
    intro w
    rw [barCoboundary_zero]
    symm
    apply hf
    have hle := posWord_len_le_deg w
    by_cases hlen : w.len = p
    · right; omega
    · left; exact hlen

private lemma part2_proof (K : FieldS) :
    ∃ (A0 : LocFinGradedAlg K) (hdim : A0.dim = a0Dim),
      (∀ c : Fin (A0.dim 2),
        A0.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩ c = K.zero ∧
        A0.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩ c = K.zero) ∧
      A0.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
        ⟨0, by rw [hdim]; decide⟩ = K.one ∧
      A0.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩
        ⟨1, by rw [hdim]; decide⟩ = K.one ∧
      IsKoszul K A0 ∧
      (∀ (m : Nat) (D : FlatGradedDef K A0 m), IsDefKoszul K A0 m D) := by
  refine ⟨a0Alg K, rfl, ?_, ?_, ?_, a0Alg_isKoszul K, fun m D => (part1_proof K (a0Alg K) m D).2 (a0Alg_isKoszul K)⟩
  · intro c; constructor <;> simp only [a0Alg, a0MulCoeff, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
      show (0 : Nat) ≠ 1 by decide, false_and]
  · simp only [a0Alg, a0MulCoeff, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, and_self]
  · simp only [a0Alg, a0MulCoeff, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, and_self]

/-! ## Section 4: Part 3 — Non-flat quadratic deformation `A_t` (`t ≠ 0`) destroys Koszulity -/

private def isYPower (d b : Nat) : Bool :=
  (d == 1 && b == 1) || (d == 2 && b == 1) || (3 ≤ d)

private lemma isYPower_1_0 : isYPower 1 0 = false := rfl
private lemma isYPower_1_1 : isYPower 1 1 = true := rfl
private lemma isYPower_2_0 : isYPower 2 0 = false := rfl
private lemma isYPower_2_1 : isYPower 2 1 = true := rfl

private def atMulCoeff (K : FieldS) (t : K.Carrier) (d1 d2 : Nat)
    (a : Fin (atDim d1)) (b : Fin (atDim d2)) (c : Fin (atDim (d1 + d2))) : K.Carrier :=
  if d1 = 0 then
    if b.val = c.val then K.one else K.zero
  else if d2 = 0 then
    if a.val = c.val then K.one else K.zero
  else if d1 = 1 ∧ d2 = 1 then
    if a.val = 0 ∧ b.val = 0 then
      if c.val = 0 then t else K.zero
    else if a.val = 0 ∧ b.val = 1 then
      K.zero
    else if a.val = 1 ∧ b.val = 0 then
      if c.val = 0 then K.one else K.zero
    else
      if c.val = 1 then K.one else K.zero
  else
    if isYPower d1 a.val && isYPower d2 b.val then K.one else K.zero

private lemma fin2_cases (x : Fin 2) : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl
  · left; rfl
  · right; rfl

private lemma atDim_ge3 (d : Nat) (hd : 3 ≤ d) : atDim d = 1 := by
  match d with
  | 0 | 1 | 2 => omega
  | _ + 3 => rfl

private def atAlg (K : FieldS) (t : K.Carrier) : LocFinGradedAlg K where
  dim := atDim
  dim_zero := rfl
  mulCoeff := atMulCoeff K t
  assoc := by
    intro d1 d2 d3 a b c e
    by_cases h1 : d1 = 0
    · subst h1
      have hL : kSum K (fun x : Fin (atDim (0 + d2)) =>
          K.mul (atMulCoeff K t 0 d2 a b x) (atMulCoeff K t (0 + d2) d3 x c e)) =
          atMulCoeff K t (0 + d2) d3 ⟨b.val, by simp only [Nat.zero_add]; exact b.isLt⟩ c e := by
        rw [kSum_single K _ ⟨b.val, by simp only [Nat.zero_add]; exact b.isLt⟩]
        · simp only [atMulCoeff, ↓reduceIte, K.one_mul]
        · intro x hx
          have hne : b.val ≠ x.val := fun hv => hx (Fin.ext hv.symm)
          simp only [atMulCoeff, ↓reduceIte, hne, k_zero_mul]
      have he_lt : e.val < atDim (d2 + d3) := by
        have h := e.isLt; simp only [Nat.zero_add] at h; exact h
      have hR : kSum K (fun y : Fin (atDim (d2 + d3)) =>
          K.mul (atMulCoeff K t d2 d3 b c y)
            (atMulCoeff K t 0 (d2 + d3) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩)) =
          atMulCoeff K t d2 d3 b c ⟨e.val, he_lt⟩ := by
        rw [kSum_single K _ ⟨e.val, he_lt⟩]
        · simp only [atMulCoeff, ↓reduceIte, k_mul_one]
        · intro y hy
          have hne : y.val ≠ e.val := fun hv => hy (Fin.ext hv)
          simp only [atMulCoeff, ↓reduceIte, hne, k_mul_zero]
      rw [hL, hR]
      have h0d2 : ∀ (d : Nat) (hd : d = d2) (b' : Fin (atDim d)) (e' : Fin (atDim (d + d3))),
          b'.val = b.val → e'.val = e.val →
          atMulCoeff K t d d3 b' c e' = atMulCoeff K t d2 d3 b c ⟨e.val, he_lt⟩ := by
        intro d hd b' e' hb' he'; subst hd
        congr 1; exact Fin.ext hb'; exact Fin.ext he'
      exact h0d2 (0 + d2) (Nat.zero_add d2) _ e rfl rfl
    · by_cases h2 : d2 = 0
      · subst h2
        have hL : kSum K (fun x : Fin (atDim (d1 + 0)) =>
            K.mul (atMulCoeff K t d1 0 a b x) (atMulCoeff K t (d1 + 0) d3 x c e)) =
            atMulCoeff K t (d1 + 0) d3 ⟨a.val, by simp only [Nat.add_zero]; exact a.isLt⟩ c e := by
          rw [kSum_single K _ ⟨a.val, by simp only [Nat.add_zero]; exact a.isLt⟩]
          · simp only [atMulCoeff, h1, ↓reduceIte, K.one_mul]
          · intro x hx
            have hne : a.val ≠ x.val := fun hv => hx (Fin.ext hv.symm)
            simp only [atMulCoeff, h1, ↓reduceIte, hne, k_zero_mul]
        have hR : kSum K (fun y : Fin (atDim (0 + d3)) =>
            K.mul (atMulCoeff K t 0 d3 b c y)
              (atMulCoeff K t d1 (0 + d3) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩)) =
            atMulCoeff K t d1 (0 + d3) a ⟨c.val, by simp only [Nat.zero_add]; exact c.isLt⟩
              ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩ := by
          rw [kSum_single K _ ⟨c.val, by simp only [Nat.zero_add]; exact c.isLt⟩]
          · simp only [atMulCoeff, ↓reduceIte, K.one_mul]
          · intro y hy
            have hne : c.val ≠ y.val := fun hv => hy (Fin.ext hv.symm)
            simp only [atMulCoeff, ↓reduceIte, hne, k_zero_mul]
        rw [hL, hR]
        have h0d3 : ∀ (da db : Nat) (hda : da = d1) (hdb : db = d3)
            (a' : Fin (atDim da)) (c' : Fin (atDim db)) (e' : Fin (atDim (da + db))),
            a'.val = a.val → c'.val = c.val → e'.val = e.val →
            atMulCoeff K t da db a' c' e' = atMulCoeff K t d1 d3 a c ⟨e.val, by simp only [Nat.add_zero] at e; exact e.isLt⟩ := by
          intro da db hda hdb a' c' e' ha' hc' he'; subst hda; subst hdb
          congr 1; exact Fin.ext ha'; exact Fin.ext hc'; exact Fin.ext he'
        exact (h0d3 (d1 + 0) d3 (Nat.add_zero d1) rfl _ c e rfl rfl rfl).trans
          (h0d3 d1 (0 + d3) rfl (Nat.zero_add d3) a _ _ rfl rfl rfl).symm
      · by_cases h3 : d3 = 0
        · subst h3
          have h12 : d1 + d2 ≠ 0 := by omega
          have hL : kSum K (fun x : Fin (atDim (d1 + d2)) =>
              K.mul (atMulCoeff K t d1 d2 a b x) (atMulCoeff K t (d1 + d2) 0 x c e)) =
              atMulCoeff K t d1 d2 a b ⟨e.val, by simp only [Nat.add_zero] at e; exact e.isLt⟩ := by
            rw [kSum_single K _ ⟨e.val, by simp only [Nat.add_zero] at e; exact e.isLt⟩]
            · simp only [atMulCoeff, h12, ↓reduceIte, k_mul_one]
            · intro x hx
              have hne : x.val ≠ e.val := fun hv => hx (Fin.ext hv)
              simp only [atMulCoeff, h12, ↓reduceIte, hne, k_mul_zero]
          have hR : kSum K (fun y : Fin (atDim (d2 + 0)) =>
              K.mul (atMulCoeff K t d2 0 b c y)
                (atMulCoeff K t d1 (d2 + 0) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩)) =
              atMulCoeff K t d1 (d2 + 0) a ⟨b.val, by simp only [Nat.add_zero]; exact b.isLt⟩
                ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩ := by
            rw [kSum_single K _ ⟨b.val, by simp only [Nat.add_zero]; exact b.isLt⟩]
            · simp only [atMulCoeff, h2, ↓reduceIte, K.one_mul]
            · intro y hy
              have hne : b.val ≠ y.val := fun hv => hy (Fin.ext hv.symm)
              simp only [atMulCoeff, h2, ↓reduceIte, hne, k_zero_mul]
          rw [hL, hR]; simp only [Nat.add_zero]
        · -- All d1, d2, d3 ≥ 1, so d1 + d2 + d3 ≥ 3!
          -- Both sides equal (if isYPower d1 a ∧ isYPower d2 b ∧ isYPower d3 c then K.one else K.zero)
          have hL : kSum K (fun x : Fin (atDim (d1 + d2)) =>
              K.mul (atMulCoeff K t d1 d2 a b x) (atMulCoeff K t (d1 + d2) d3 x c e)) =
              if isYPower d1 a.val && isYPower d2 b.val && isYPower d3 c.val then K.one else K.zero := by
            by_cases h12eq : d1 = 1 ∧ d2 = 1
            · rcases h12eq with ⟨rfl, rfl⟩
              change kSum K (fun x : Fin 2 =>
                K.mul (atMulCoeff K t 1 1 a b x) (atMulCoeff K t 2 d3 x c e)) = _
              rw [kSum_fin2]
              rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
              · simp only [atMulCoeff, isYPower_1_0, isYPower_2_0, h3, ↓reduceIte,
                           show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
                           show (2 : Nat) ≠ 1 by decide,
                           false_and, and_self, Bool.false_and, Bool.false_eq_true,
                           k_mul_zero, k_zero_mul, K.zero_add]
              · simp only [atMulCoeff, isYPower_1_0, isYPower_1_1, ↓reduceIte,
                           show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide,
                           and_false, and_self, Bool.false_and, Bool.false_eq_true,
                           k_zero_mul, K.zero_add]
              · simp only [atMulCoeff, isYPower_1_0, isYPower_1_1, isYPower_2_0, h3, ↓reduceIte,
                           show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
                           show (2 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 1 by decide,
                           false_and, and_self, Bool.false_and, Bool.and_false, Bool.false_eq_true,
                           k_mul_zero, k_zero_mul, K.zero_add]
              · simp only [atMulCoeff, isYPower_1_1, isYPower_2_1, h3, ↓reduceIte,
                           show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
                           show (2 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 1 by decide,
                           false_and, and_false, and_self, Bool.true_and,
                           k_zero_mul, K.zero_add, K.one_mul]
            · have hge3 : 3 ≤ d1 + d2 := by omega
              have hdim1 : atDim (d1 + d2) = 1 := atDim_ge3 (d1 + d2) hge3
              have hsum1 : ∀ (g : Fin (atDim (d1 + d2)) → K.Carrier),
                  kSum K g = g ⟨0, by rw [hdim1]; decide⟩ := by
                intro g
                rw [kSum_single K g ⟨0, by rw [hdim1]; decide⟩]
                intro x hx; exfalso; apply hx; apply Fin.ext; have := x.isLt; omega
              rw [hsum1]
              have h12nz : d1 + d2 ≠ 0 := by omega
              have h12ne1 : ¬ (d1 + d2 = 1 ∧ d3 = 1) := by omega
              have hy12 : isYPower (d1 + d2) 0 = true := by
                simp only [isYPower, show 3 ≤ d1 + d2 by omega, decide_true, Bool.or_true]
              simp only [atMulCoeff, h1, h2, h3, h12eq, h12nz, h12ne1, ↓reduceIte, hy12, Bool.true_and]
              cases ha : isYPower d1 a.val <;> cases hb : isYPower d2 b.val <;> cases hc : isYPower d3 c.val <;>
                simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                           K.one_mul, k_zero_mul, k_mul_zero]
          have hR : kSum K (fun y : Fin (atDim (d2 + d3)) =>
              K.mul (atMulCoeff K t d2 d3 b c y)
                (atMulCoeff K t d1 (d2 + d3) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩)) =
              if isYPower d1 a.val && isYPower d2 b.val && isYPower d3 c.val then K.one else K.zero := by
            by_cases h23eq : d2 = 1 ∧ d3 = 1
            · rcases h23eq with ⟨rfl, rfl⟩
              change kSum K (fun y : Fin 2 =>
                K.mul (atMulCoeff K t 1 1 b c y)
                  (atMulCoeff K t d1 2 a y ⟨e.val, Nat.lt_of_lt_of_eq e.isLt (congrArg atDim (Nat.add_assoc d1 1 1))⟩)) = _
              rw [kSum_fin2]
              rcases fin2_cases b with rfl | rfl <;> rcases fin2_cases c with rfl | rfl
              · simp only [atMulCoeff, isYPower_1_0, isYPower_2_0, h1, ↓reduceIte,
                           show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
                           show (2 : Nat) ≠ 1 by decide,
                           and_false, and_self, Bool.and_false, Bool.false_eq_true,
                           k_mul_zero, k_zero_mul, K.zero_add]
              · simp only [atMulCoeff, isYPower_1_0, isYPower_1_1, ↓reduceIte,
                           show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide,
                           and_false, and_self, Bool.false_and, Bool.and_false, Bool.false_eq_true,
                           k_zero_mul, K.zero_add]
              · simp only [atMulCoeff, isYPower_1_0, isYPower_1_1, isYPower_2_0, h1, ↓reduceIte,
                           show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
                           show (2 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 1 by decide,
                           false_and, and_false, and_self, Bool.and_false, Bool.false_eq_true,
                           k_mul_zero, k_zero_mul, K.zero_add]
              · simp only [atMulCoeff, isYPower_1_1, isYPower_2_1, h1, ↓reduceIte,
                           show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
                           show (2 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 1 by decide,
                           false_and, and_false, and_self, Bool.and_true,
                           k_zero_mul, K.zero_add, K.one_mul]
            · have hge3 : 3 ≤ d2 + d3 := by omega
              have hdim1 : atDim (d2 + d3) = 1 := atDim_ge3 (d2 + d3) hge3
              have hsum1 : ∀ (g : Fin (atDim (d2 + d3)) → K.Carrier),
                  kSum K g = g ⟨0, by rw [hdim1]; decide⟩ := by
                intro g
                rw [kSum_single K g ⟨0, by rw [hdim1]; decide⟩]
                intro y hy; exfalso; apply hy; apply Fin.ext; have := y.isLt; omega
              rw [hsum1]
              have h23nz : d2 + d3 ≠ 0 := by omega
              have h23ne1 : ¬ (d1 = 1 ∧ d2 + d3 = 1) := by omega
              have hy23 : isYPower (d2 + d3) 0 = true := by
                simp only [isYPower, show 3 ≤ d2 + d3 by omega, decide_true, Bool.or_true]
              simp only [atMulCoeff, h1, h2, h3, h23eq, h23nz, h23ne1, ↓reduceIte, hy23, Bool.and_true]
              cases ha : isYPower d1 a.val <;> cases hb : isYPower d2 b.val <;> cases hc : isYPower d3 c.val <;>
                simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                           K.one_mul, k_zero_mul, k_mul_zero]
          rw [hL, hR]

/-- Explicit 7-term `(3, 4)`-cocycle witnessing `Ext_{A_t}^{3, 4}(K, K) ≠ 0` for all `t ≠ 0`. -/
private def atCocycle (K : FieldS) (t : K.Carrier) : PosWord atDim → K.Carrier
  | .cons 1 _ b1 (.cons 1 _ b2 (.cons 2 _ b3 .nil)) =>
    if b1.val = 0 ∧ b2.val = 1 ∧ b3.val = 0 then t
    else if b1.val = 1 ∧ b2.val = 1 ∧ b3.val = 0 then K.one
    else K.zero
  | .cons 1 _ b1 (.cons 2 _ b2 (.cons 1 _ b3 .nil)) =>
    if b1.val = 0 ∧ b2.val = 0 ∧ b3.val = 0 then K.mul t t
    else if b1.val = 0 ∧ b2.val = 1 ∧ b3.val = 0 then t
    else if b1.val = 1 ∧ b2.val = 0 ∧ b3.val = 0 then t
    else if b1.val = 1 ∧ b2.val = 1 ∧ b3.val = 0 then K.one
    else K.zero
  | .cons 2 _ b1 (.cons 1 _ b2 (.cons 1 _ b3 .nil)) =>
    if b1.val = 0 ∧ b2.val = 0 ∧ b3.val = 0 then K.mul t t
    else K.zero
  | _ => K.zero

private lemma atCocycle_isCochain (K : FieldS) (t : K.Carrier) :
    IsCochain K atDim 3 4 (atCocycle K t) := by
  intro w hw
  match w with
  | .cons 1 _ _ (.cons 1 _ _ (.cons 2 _ _ .nil)) =>
    simp only [PosWord.len, PosWord.deg] at hw; omega
  | .cons 1 _ _ (.cons 2 _ _ (.cons 1 _ _ .nil)) =>
    simp only [PosWord.len, PosWord.deg] at hw; omega
  | .cons 2 _ _ (.cons 1 _ _ (.cons 1 _ _ .nil)) =>
    simp only [PosWord.len, PosWord.deg] at hw; omega
  | .nil => rfl
  | .cons 0 hd _ _ => omega
  | .cons (_ + 3) _ _ _ => rfl
  | .cons 1 _ _ .nil => rfl
  | .cons 1 _ _ (.cons 0 hd _ _) => omega
  | .cons 1 _ _ (.cons (_ + 3) _ _ _) => rfl
  | .cons 1 _ _ (.cons 1 _ _ .nil) => rfl
  | .cons 1 _ _ (.cons 1 _ _ (.cons 0 hd _ _)) => omega
  | .cons 1 _ _ (.cons 1 _ _ (.cons 1 _ _ _)) => rfl
  | .cons 1 _ _ (.cons 1 _ _ (.cons (_ + 3) _ _ _)) => rfl
  | .cons 1 _ _ (.cons 1 _ _ (.cons 2 _ _ (.cons _ _ _ _))) => rfl
  | .cons 1 _ _ (.cons 2 _ _ .nil) => rfl
  | .cons 1 _ _ (.cons 2 _ _ (.cons 0 hd _ _)) => omega
  | .cons 1 _ _ (.cons 2 _ _ (.cons (_ + 2) _ _ _)) => rfl
  | .cons 1 _ _ (.cons 2 _ _ (.cons 1 _ _ (.cons _ _ _ _))) => rfl
  | .cons 2 _ _ .nil => rfl
  | .cons 2 _ _ (.cons 0 hd _ _) => omega
  | .cons 2 _ _ (.cons (_ + 2) _ _ _) => rfl
  | .cons 2 _ _ (.cons 1 _ _ .nil) => rfl
  | .cons 2 _ _ (.cons 1 _ _ (.cons 0 hd _ _)) => omega
  | .cons 2 _ _ (.cons 1 _ _ (.cons (_ + 2) _ _ _)) => rfl
  | .cons 2 _ _ (.cons 1 _ _ (.cons 1 _ _ (.cons _ _ _ _))) => rfl

private lemma atDim1_lt0 : 0 < atDim 1 := by decide
private lemma atDim1_lt1 : 1 < atDim 1 := by decide
private lemma atDim2_lt0 : 0 < atDim (1 + 1) := by decide
private lemma atDim2_lt1 : 1 < atDim (1 + 1) := by decide

private lemma atDim1_cases (b : Fin (atDim 1)) :
    b = ⟨0, atDim1_lt0⟩ ∨ b = ⟨1, atDim1_lt1⟩ := by
  rcases b with ⟨v, hv⟩
  have hv2 : v < 2 := hv
  have h01 : v = 0 ∨ v = 1 := by omega
  rcases h01 with rfl | rfl
  · left; rfl
  · right; rfl

private lemma kSum_atDim2 (K : FieldS) (f : Fin (atDim (1 + 1)) → K.Carrier) :
    kSum K f = K.add (f ⟨0, atDim2_lt0⟩) (f ⟨1, atDim2_lt1⟩) := by
  change K.add (K.add K.zero (f ⟨0, atDim2_lt0⟩)) (f ⟨1, atDim2_lt1⟩) = _
  rw [K.zero_add]

private lemma atCocycle_isCocycle (K : FieldS) (t : K.Carrier) (w : PosWord atDim) :
    barCoboundary K atDim (atMulCoeff K t) (atCocycle K t) w = K.zero := by
  by_cases hbw : w.len = 4 ∧ w.deg = 4
  · -- w must have four degree-1 factors!
    match w with
    | .cons d1 hd1 b1 (.cons d2 hd2 b2 (.cons d3 hd3 b3 (.cons d4 hd4 b4 tail))) =>
      have hlen : tail.len = 0 := by simp only [PosWord.len] at hbw; omega
      cases tail with
      | cons _ _ _ _ => simp only [PosWord.len] at hlen; omega
      | nil =>
        have hd1' : d1 = 1 := by simp only [PosWord.deg] at hbw; omega
        have hd2' : d2 = 1 := by simp only [PosWord.deg] at hbw; omega
        have hd3' : d3 = 1 := by simp only [PosWord.deg] at hbw; omega
        have hd4' : d4 = 1 := by simp only [PosWord.deg] at hbw; omega
        subst hd1'; subst hd2'; subst hd3'; subst hd4'
        rcases atDim1_cases b1 with rfl | rfl <;>
        rcases atDim1_cases b2 with rfl | rfl <;>
        rcases atDim1_cases b3 with rfl | rfl <;>
        rcases atDim1_cases b4 with rfl | rfl <;> (
          simp only [barCoboundary, kSum_atDim2, atMulCoeff,
                     ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide,
                     and_self, and_true, and_false,
                     K.zero_add, k_add_zero, K.one_mul, k_zero_mul,
                     k_neg_zero, k_neg_neg, kSub]
          dsimp only [atCocycle]
          simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide,
                     and_self, and_true, and_false,
                     K.zero_add, k_add_zero, k_mul_one, k_mul_zero,
                     k_neg_zero, K.add_neg_cancel])
  · have hne : w.len ≠ 3 + 1 ∨ w.deg ≠ 4 := by
      by_cases hl : w.len = 4
      · right; intro hd; exact hbw ⟨hl, hd⟩
      · left; exact hl
    exact barCoboundary_cochain K atDim (atMulCoeff K t) (atCocycle_isCochain K t) w hne

private lemma atAlg_not_isKoszul (K : FieldS) (t : K.Carrier) (ht : t ≠ K.zero) :
    ¬ IsKoszul K (atAlg K t) := by
  intro hKos
  obtain ⟨g, _, hgeq⟩ := hKos 3 4 (by omega) (by omega) (atCocycle K t)
    (atCocycle_isCochain K t) (atCocycle_isCocycle K t)
  let w0 : PosWord atDim :=
    .cons 1 (by omega) ⟨0, by decide⟩
      (.cons 1 (by omega) ⟨1, by decide⟩
        (.cons 2 (by omega) ⟨0, by decide⟩ .nil))
  have h0 := hgeq w0
  have hdg0 : barCoboundary K atDim (atMulCoeff K t) g w0 = K.zero := by
    simp only [w0, barCoboundary, atMulCoeff, kSum_zero,
               isYPower_1_1, isYPower_2_0,
               ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
               show (2 : Nat) ≠ 1 by decide,
               and_self, and_false, Bool.and_false, Bool.false_eq_true,
               k_zero_mul, k_sub_self]
  have hf0 : atCocycle K t w0 = t := by
    simp only [w0, atCocycle, ↓reduceIte, and_self]
  change barCoboundary K atDim (atMulCoeff K t) g w0 = atCocycle K t w0 at h0
  rw [hdg0, hf0] at h0
  exact ht h0.symm

private lemma atDim_hilbert_obstruction :
    ¬ ∃ d : Nat → Nat, d 0 = 1 ∧
        hilbertAltSum atDim d 1 = 0 ∧
        hilbertAltSum atDim d 2 = 0 ∧
        hilbertAltSum atDim d 3 = 0 ∧
        hilbertAltSum atDim d 4 = 0 := by
  rintro ⟨d, hd0, h1, h2, h3, h4⟩
  have h1m : ∀ n : Nat, Int.ofNat (1 * n) = Int.ofNat n := fun n => by rw [Nat.one_mul]
  have h2m : ∀ n : Nat, Int.ofNat (2 * n) = Int.ofNat n + Int.ofNat n := fun n => by
    rw [Nat.two_mul]; rfl
  have e1 : hilbertAltSum atDim d 1 = Int.ofNat (2 * d 0) - Int.ofNat (1 * d 1) := rfl
  have e2 : hilbertAltSum atDim d 2 = Int.ofNat (2 * d 0) - Int.ofNat (2 * d 1) + Int.ofNat (1 * d 2) := rfl
  have e3 : hilbertAltSum atDim d 3 = Int.ofNat (1 * d 0) - Int.ofNat (2 * d 1) + Int.ofNat (2 * d 2) - Int.ofNat (1 * d 3) := rfl
  have e4 : hilbertAltSum atDim d 4 = Int.ofNat (1 * d 0) - Int.ofNat (1 * d 1) + Int.ofNat (2 * d 2) - Int.ofNat (2 * d 3) + Int.ofNat (1 * d 4) := rfl
  rw [e1, hd0, h1m, h2m] at h1
  rw [e2, hd0, h1m, h2m, h2m] at h2
  rw [e3, hd0, h1m, h1m, h2m, h2m] at h3
  rw [e4, hd0, h1m, h1m, h1m, h2m, h2m] at h4
  simp only [Int.ofNat_eq_natCast] at h1 h2 h3 h4
  omega

private lemma part3_proof (K : FieldS) (t : K.Carrier) (ht : t ≠ K.zero) :
    ∃ (At : LocFinGradedAlg K) (hdim : At.dim = atDim),
      At.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
        ⟨0, by rw [hdim]; decide⟩ = t ∧
      At.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
        ⟨1, by rw [hdim]; decide⟩ = K.zero ∧
      (∀ c : Fin (At.dim 2),
        At.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩ c = K.zero) ∧
      At.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
        ⟨0, by rw [hdim]; decide⟩ = K.one ∧
      At.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩
        ⟨1, by rw [hdim]; decide⟩ = K.one ∧
      (∀ c : Fin (At.dim 3),
        At.mulCoeff 2 1 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩ c = K.zero ∧
        At.mulCoeff 1 2 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩ c = K.zero) ∧
      ¬ IsKoszul K At ∧
      ¬ ∃ d : Nat → Nat, d 0 = 1 ∧
          hilbertAltSum atDim d 1 = 0 ∧
          hilbertAltSum atDim d 2 = 0 ∧
          hilbertAltSum atDim d 3 = 0 ∧
          hilbertAltSum atDim d 4 = 0 := by
  refine ⟨atAlg K t, rfl, ?_, ?_, ?_, ?_, ?_, ?_, atAlg_not_isKoszul K t ht, atDim_hilbert_obstruction⟩
  · simp only [atAlg, atMulCoeff, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, and_self]
  · simp only [atAlg, atMulCoeff, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, and_self]
  · intro c; simp only [atAlg, atMulCoeff, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
      and_self, and_false]
  · simp only [atAlg, atMulCoeff, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
      and_self, false_and]
  · simp only [atAlg, atMulCoeff, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
      and_self, false_and, and_false]
  · intro c
    constructor <;> simp only [atAlg, atMulCoeff, isYPower_1_0, isYPower_1_1, isYPower_2_0, isYPower_2_1,
      ↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      false_and, and_false, Bool.and_false, Bool.false_eq_true]

/-! ## Section 5: Part 4 — Braverman-Gaitsgory filtered PBW coherence -/

private lemma u_add_zero (K : FieldS) (U : AssocAlg K) (x : U.Carrier) :
    U.add x U.zero = x := by
  rw [U.add_comm, U.zero_add]

private lemma u_neg_add_cancel (K : FieldS) (U : AssocAlg K) (x : U.Carrier) :
    U.add (U.neg x) x = U.zero := by
  rw [U.add_comm, U.add_neg_cancel]

private lemma u_add_left_cancel (K : FieldS) (U : AssocAlg K) {x y z : U.Carrier}
    (h : U.add x y = U.add x z) : y = z := by
  calc y = U.add U.zero y := (U.zero_add y).symm
    _ = U.add (U.add (U.neg x) x) y := by rw [u_neg_add_cancel]
    _ = U.add (U.neg x) (U.add x y) := U.add_assoc _ _ _
    _ = U.add (U.neg x) (U.add x z) := by rw [h]
    _ = U.add (U.add (U.neg x) x) z := (U.add_assoc _ _ _).symm
    _ = U.add U.zero z := by rw [u_neg_add_cancel]
    _ = z := U.zero_add z

private lemma u_neg_zero (K : FieldS) (U : AssocAlg K) : U.neg U.zero = U.zero := by
  apply u_add_left_cancel K U (x := U.zero)
  rw [U.add_neg_cancel, U.zero_add]

private lemma u_neg_add (K : FieldS) (U : AssocAlg K) (x y : U.Carrier) :
    U.neg (U.add x y) = U.add (U.neg x) (U.neg y) := by
  apply u_add_left_cancel K U (x := U.add x y)
  rw [U.add_neg_cancel]
  calc U.zero = U.add U.zero U.zero := (U.zero_add U.zero).symm
    _ = U.add (U.add x (U.neg x)) (U.add y (U.neg y)) := by rw [U.add_neg_cancel, U.add_neg_cancel]
    _ = U.add x (U.add (U.neg x) (U.add y (U.neg y))) := U.add_assoc _ _ _
    _ = U.add x (U.add (U.add (U.neg x) y) (U.neg y)) := by rw [← U.add_assoc (U.neg x)]
    _ = U.add x (U.add (U.add y (U.neg x)) (U.neg y)) := by rw [U.add_comm (U.neg x) y]
    _ = U.add x (U.add y (U.add (U.neg x) (U.neg y))) := by rw [U.add_assoc y]
    _ = U.add (U.add x y) (U.add (U.neg x) (U.neg y)) := (U.add_assoc _ _ _).symm

private lemma u_zero_smul (K : FieldS) (U : AssocAlg K) (x : U.Carrier) :
    U.smul K.zero x = U.zero := by
  apply u_add_left_cancel K U (x := U.smul K.zero x)
  rw [← U.add_smul, K.zero_add, u_add_zero]

private lemma u_neg_smul (K : FieldS) (U : AssocAlg K) (c : K.Carrier) (x : U.Carrier) :
    U.smul (K.neg c) x = U.neg (U.smul c x) := by
  apply u_add_left_cancel K U (x := U.smul c x)
  rw [← U.add_smul, K.add_neg_cancel, u_zero_smul, U.add_neg_cancel]

private lemma u_mul_zero (K : FieldS) (U : AssocAlg K) (x : U.Carrier) :
    U.mul x U.zero = U.zero := by
  apply u_add_left_cancel K U (x := U.mul x U.zero)
  rw [← U.left_distrib, U.zero_add, u_add_zero]

private lemma u_zero_mul (K : FieldS) (U : AssocAlg K) (x : U.Carrier) :
    U.mul U.zero x = U.zero := by
  apply u_add_left_cancel K U (x := U.mul U.zero x)
  rw [← U.right_distrib, U.zero_add, u_add_zero]

private lemma algSum_congr (K : FieldS) (U : AssocAlg K) {n : Nat} {f g : Fin n → U.Carrier}
    (h : ∀ i, f i = g i) : algSum K U f = algSum K U g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [algSum, ih (fun i => h i.castSucc), h (Fin.last m)]

private lemma algSum_zero (K : FieldS) (U : AssocAlg K) (n : Nat) :
    algSum K U (fun _ : Fin n => U.zero) = U.zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [algSum, ih, U.zero_add]

private lemma algSum_add (K : FieldS) (U : AssocAlg K) {n : Nat} (f g : Fin n → U.Carrier) :
    algSum K U (fun i => U.add (f i) (g i)) = U.add (algSum K U f) (algSum K U g) := by
  induction n with
  | zero => simp only [algSum, U.zero_add]
  | succ m ih =>
    simp only [algSum, ih]
    calc U.add (U.add (algSum K U fun i => f i.castSucc) (algSum K U fun i => g i.castSucc))
               (U.add (f (Fin.last m)) (g (Fin.last m)))
        = U.add (algSum K U fun i => f i.castSucc)
                (U.add (algSum K U fun i => g i.castSucc) (U.add (f (Fin.last m)) (g (Fin.last m)))) :=
          U.add_assoc _ _ _
      _ = U.add (algSum K U fun i => f i.castSucc)
                (U.add (U.add (algSum K U fun i => g i.castSucc) (f (Fin.last m))) (g (Fin.last m))) := by
          rw [← U.add_assoc (algSum K U fun i => g i.castSucc)]
      _ = U.add (algSum K U fun i => f i.castSucc)
                (U.add (U.add (f (Fin.last m)) (algSum K U fun i => g i.castSucc)) (g (Fin.last m))) := by
          rw [U.add_comm (algSum K U fun i => g i.castSucc)]
      _ = U.add (algSum K U fun i => f i.castSucc)
                (U.add (f (Fin.last m)) (U.add (algSum K U fun i => g i.castSucc) (g (Fin.last m)))) := by
          rw [U.add_assoc (f (Fin.last m))]
      _ = U.add (U.add (algSum K U fun i => f i.castSucc) (f (Fin.last m)))
                (U.add (algSum K U fun i => g i.castSucc) (g (Fin.last m))) :=
          (U.add_assoc _ _ _).symm

private lemma algSum_neg (K : FieldS) (U : AssocAlg K) {n : Nat} (f : Fin n → U.Carrier) :
    algSum K U (fun i => U.neg (f i)) = U.neg (algSum K U f) := by
  induction n with
  | zero => simp only [algSum, u_neg_zero]
  | succ m ih => simp only [algSum, ih, u_neg_add]

private lemma algSum_mul_left (K : FieldS) (U : AssocAlg K) {n : Nat}
    (x : U.Carrier) (f : Fin n → U.Carrier) :
    U.mul x (algSum K U f) = algSum K U (fun i => U.mul x (f i)) := by
  induction n with
  | zero => simp only [algSum, u_mul_zero]
  | succ m ih => simp only [algSum, U.left_distrib, ih]

private lemma algSum_mul_right (K : FieldS) (U : AssocAlg K) {n : Nat}
    (f : Fin n → U.Carrier) (x : U.Carrier) :
    U.mul (algSum K U f) x = algSum K U (fun i => U.mul (f i) x) := by
  induction n with
  | zero => simp only [algSum, u_zero_mul]
  | succ m ih => simp only [algSum, U.right_distrib, ih]

private lemma algSum_comm (K : FieldS) (U : AssocAlg K) {m n : Nat}
    (f : Fin m → Fin n → U.Carrier) :
    algSum K U (fun i => algSum K U (fun j => f i j)) =
    algSum K U (fun j => algSum K U (fun i => f i j)) := by
  induction m with
  | zero => simp only [algSum, algSum_zero]
  | succ k ih => simp only [algSum, ih, algSum_add]

private lemma eval3L_eq_eval3R (K : FieldS) (U : AssocAlg K) {n : Nat}
    (gen : Fin n → U.Carrier) (T : Fin n → Fin n → Fin n → K.Carrier) :
    eval3L K U gen T = eval3R K U gen T := by
  simp only [eval3L, eval3R, eval2]
  have hL : algSum K U (fun k =>
      U.mul (algSum K U (fun i => algSum K U (fun j =>
        U.smul (T i j k) (U.mul (gen i) (gen j))))) (gen k)) =
      algSum K U (fun k => algSum K U (fun i => algSum K U (fun j =>
        U.smul (T i j k) (U.mul (gen i) (U.mul (gen j) (gen k)))))) := by
    apply algSum_congr K U; intro k
    rw [algSum_mul_right]
    apply algSum_congr K U; intro i
    rw [algSum_mul_right]
    apply algSum_congr K U; intro j
    rw [U.smul_mul_left, U.mul_assoc]
  have hR : algSum K U (fun i =>
      U.mul (gen i) (algSum K U (fun j => algSum K U (fun k =>
        U.smul (T i j k) (U.mul (gen j) (gen k)))))) =
      algSum K U (fun i => algSum K U (fun j => algSum K U (fun k =>
        U.smul (T i j k) (U.mul (gen i) (U.mul (gen j) (gen k)))))) := by
    apply algSum_congr K U; intro i
    rw [algSum_mul_left]
    apply algSum_congr K U; intro j
    rw [algSum_mul_left]
    apply algSum_congr K U; intro k
    rw [U.smul_mul_right]
  rw [hL, hR]
  rw [algSum_comm K U]
  apply algSum_congr K U; intro i
  exact algSum_comm K U _

private lemma part4_proof (K : FieldS) (n : Nat)
    (R : (Fin n → Fin n → K.Carrier) → Prop)
    (α : (Fin n → Fin n → K.Carrier) → (Fin n → K.Carrier))
    (β : (Fin n → Fin n → K.Carrier) → K.Carrier)
    (U : AssocAlg K) (gen : Fin n → U.Carrier)
    (hrel : ∀ M, R M → eval2 K U gen M = U.add (eval1 K U gen (α M)) (U.smul (β M) U.one))
    (hpbw : ∀ (M : Fin n → Fin n → K.Carrier) (v : Fin n → K.Carrier) (c : K.Carrier),
      U.add (eval2 K U gen M) (U.add (eval1 K U gen v) (U.smul c U.one)) = U.zero →
      R M ∧ (∀ i, K.add (v i) (α M i) = K.zero) ∧ K.add c (β M) = K.zero)
    (T : Fin n → Fin n → Fin n → K.Carrier)
    (hL_in : ∀ k, R (fun i j => T i j k))
    (hR_in : ∀ i, R (fun j k => T i j k)) :
    eval3L K U gen T = eval3R K U gen T ∧
    R (bgAlphaDiff K α T) ∧
    (∀ i, K.add (bgBetaDiff K β T i) (α (bgAlphaDiff K α T) i) = K.zero) ∧
    β (bgAlphaDiff K α T) = K.zero := by
  have heq3 : eval3L K U gen T = eval3R K U gen T := eval3L_eq_eval3R K U gen T
  -- Expand eval3L using hL_in
  have h3L : eval3L K U gen T =
      U.add (eval2 K U gen (fun i j => α (fun a b => T a b j) i))
            (eval1 K U gen (fun j => β (fun a b => T a b j))) := by
    simp only [eval3L]
    have h1 : algSum K U (fun k => U.mul (eval2 K U gen (fun i j => T i j k)) (gen k)) =
        algSum K U (fun k => U.add
          (algSum K U (fun i => U.smul (α (fun a b => T a b k) i) (U.mul (gen i) (gen k))))
          (U.smul (β (fun a b => T a b k)) (gen k))) := by
      apply algSum_congr K U; intro k
      rw [hrel _ (hL_in k), U.right_distrib, U.smul_mul_left, U.one_mul]
      congr 1
      simp only [eval1, algSum_mul_right]
      apply algSum_congr K U; intro i
      exact U.smul_mul_left _ _ _
    rw [h1, algSum_add]
    simp only [eval2, eval1]
    congr 1
    exact algSum_comm K U _
  -- Expand eval3R using hR_in
  have h3R : eval3R K U gen T =
      U.add (eval2 K U gen (fun i j => α (fun b c => T i b c) j))
            (eval1 K U gen (fun i => β (fun b c => T i b c))) := by
    simp only [eval3R]
    have h1 : algSum K U (fun i => U.mul (gen i) (eval2 K U gen (fun j k => T i j k))) =
        algSum K U (fun i => U.add
          (algSum K U (fun j => U.smul (α (fun b c => T i b c) j) (U.mul (gen i) (gen j))))
          (U.smul (β (fun b c => T i b c)) (gen i))) := by
      apply algSum_congr K U; intro i
      rw [hrel _ (hR_in i), U.left_distrib, U.smul_mul_right, U.mul_one]
      congr 1
      simp only [eval1, algSum_mul_left]
      apply algSum_congr K U; intro j
      exact U.smul_mul_right _ _ _
    rw [h1, algSum_add]
    rfl
  -- Subtract h3R from h3L to apply hpbw
  have hzero : U.add (eval2 K U gen (bgAlphaDiff K α T))
      (U.add (eval1 K U gen (bgBetaDiff K β T)) (U.smul K.zero U.one)) = U.zero := by
    rw [u_zero_smul, u_add_zero]
    have he2 : eval2 K U gen (bgAlphaDiff K α T) =
        U.add (eval2 K U gen (fun i j => α (fun a b => T a b j) i))
              (U.neg (eval2 K U gen (fun i j => α (fun b c => T i b c) j))) := by
      simp only [eval2, bgAlphaDiff, kSub]
      rw [← algSum_neg]
      rw [← algSum_add]
      apply algSum_congr K U; intro i
      rw [← algSum_neg, ← algSum_add]
      apply algSum_congr K U; intro j
      rw [U.add_smul, u_neg_smul]
    have he1 : eval1 K U gen (bgBetaDiff K β T) =
        U.add (eval1 K U gen (fun i => β (fun a b => T a b i)))
              (U.neg (eval1 K U gen (fun i => β (fun b c => T i b c)))) := by
      simp only [eval1, bgBetaDiff, kSub]
      rw [← algSum_neg, ← algSum_add]
      apply algSum_congr K U; intro i
      rw [U.add_smul, u_neg_smul]
    rw [he2, he1]
    have hrearr : ∀ a b c d : U.Carrier,
        U.add (U.add a (U.neg b)) (U.add c (U.neg d)) =
        U.add (U.add a c) (U.neg (U.add b d)) := by
      intro a b c d
      rw [u_neg_add]
      calc U.add (U.add a (U.neg b)) (U.add c (U.neg d))
          = U.add a (U.add (U.neg b) (U.add c (U.neg d))) := U.add_assoc _ _ _
        _ = U.add a (U.add (U.add (U.neg b) c) (U.neg d)) := by rw [← U.add_assoc (U.neg b)]
        _ = U.add a (U.add (U.add c (U.neg b)) (U.neg d)) := by rw [U.add_comm (U.neg b) c]
        _ = U.add a (U.add c (U.add (U.neg b) (U.neg d))) := by rw [U.add_assoc c]
        _ = U.add (U.add a c) (U.add (U.neg b) (U.neg d)) := (U.add_assoc _ _ _).symm
    rw [hrearr, ← h3L, ← h3R, heq3, U.add_neg_cancel]
  obtain ⟨hR_diff, hα_eq, hβ_eq⟩ := hpbw (bgAlphaDiff K α T) (bgBetaDiff K β T) K.zero hzero
  rw [K.zero_add] at hβ_eq
  exact ⟨heq3, hR_diff, hα_eq, hβ_eq⟩

/-! ## Main Theorem -/

theorem main_proof :
    (∀ (K : FieldS) (A : LocFinGradedAlg K) (m : Nat) (D : FlatGradedDef K A m),
      (∀ f r w, defBarCoboundary K A m D (defBarCoboundary K A m D f) r w = K.zero) ∧
      (IsKoszul K A → IsDefKoszul K A m D)) ∧
    (∀ (K : FieldS),
      ∃ (A0 : LocFinGradedAlg K) (hdim : A0.dim = a0Dim),
        (∀ c : Fin (A0.dim 2),
          A0.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩ c = K.zero ∧
          A0.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩ c = K.zero) ∧
        A0.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
          ⟨0, by rw [hdim]; decide⟩ = K.one ∧
        A0.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩
          ⟨1, by rw [hdim]; decide⟩ = K.one ∧
        IsKoszul K A0 ∧
        (∀ (m : Nat) (D : FlatGradedDef K A0 m), IsDefKoszul K A0 m D)) ∧
    (∀ (K : FieldS) (t : K.Carrier), t ≠ K.zero →
      ∃ (At : LocFinGradedAlg K) (hdim : At.dim = atDim),
        At.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
          ⟨0, by rw [hdim]; decide⟩ = t ∧
        At.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
          ⟨1, by rw [hdim]; decide⟩ = K.zero ∧
        (∀ c : Fin (At.dim 2),
          At.mulCoeff 1 1 ⟨0, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩ c = K.zero) ∧
        At.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩
          ⟨0, by rw [hdim]; decide⟩ = K.one ∧
        At.mulCoeff 1 1 ⟨1, by rw [hdim]; decide⟩ ⟨1, by rw [hdim]; decide⟩
          ⟨1, by rw [hdim]; decide⟩ = K.one ∧
        (∀ c : Fin (At.dim 3),
          At.mulCoeff 2 1 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩ c = K.zero ∧
          At.mulCoeff 1 2 ⟨1, by rw [hdim]; decide⟩ ⟨0, by rw [hdim]; decide⟩ c = K.zero) ∧
        ¬ IsKoszul K At ∧
        ¬ ∃ d : Nat → Nat, d 0 = 1 ∧
            hilbertAltSum atDim d 1 = 0 ∧
            hilbertAltSum atDim d 2 = 0 ∧
            hilbertAltSum atDim d 3 = 0 ∧
            hilbertAltSum atDim d 4 = 0) ∧
    (∀ (K : FieldS) (n : Nat)
      (R : (Fin n → Fin n → K.Carrier) → Prop)
      (α : (Fin n → Fin n → K.Carrier) → (Fin n → K.Carrier))
      (β : (Fin n → Fin n → K.Carrier) → K.Carrier)
      (U : AssocAlg K) (gen : Fin n → U.Carrier),
      (∀ M, R M → eval2 K U gen M = U.add (eval1 K U gen (α M)) (U.smul (β M) U.one)) →
      (∀ (M : Fin n → Fin n → K.Carrier) (v : Fin n → K.Carrier) (c : K.Carrier),
        U.add (eval2 K U gen M) (U.add (eval1 K U gen v) (U.smul c U.one)) = U.zero →
        R M ∧ (∀ i, K.add (v i) (α M i) = K.zero) ∧ K.add c (β M) = K.zero) →
      ∀ (T : Fin n → Fin n → Fin n → K.Carrier),
        (∀ k, R (fun i j => T i j k)) →
        (∀ i, R (fun j k => T i j k)) →
        eval3L K U gen T = eval3R K U gen T ∧
        R (bgAlphaDiff K α T) ∧
        (∀ i, K.add (bgBetaDiff K β T i) (α (bgAlphaDiff K α T) i) = K.zero) ∧
        β (bgAlphaDiff K α T) = K.zero) :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩

end OMA.P_mo_122420

theorem OMA.solution : type_of% @OMA.S_mo_122420.main :=
  OMA.P_mo_122420.main_proof
