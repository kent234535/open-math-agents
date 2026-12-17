import OMAStatements.S_mo_390059

namespace OMA.S_mo_390059

/-! ### Part 1: Hasse-Ramanujan l-Ordinarity Criterion (Classical/Split vs. Inert) -/

private lemma classical_split_ordinary_iff (l : Nat) (a : Int) (hl : 5 ≤ l)
    (hhasse : a * a ≤ 4 * (l : Int)) :
    IsLOrdinary l a ↔ a ≠ 0 := by
  constructor
  · intro hord ha0
    exact hord ⟨0, by simp [ha0]⟩
  · intro ha0 hdvd
    rcases hdvd with ⟨k, rfl⟩
    have hk0 : k ≠ 0 := by
      intro h; subst h; exact ha0 (by simp)
    have hk1 : 1 ≤ k * k := by
      rcases Int.lt_or_gt_of_ne hk0 with hlt | hgt
      · have : (1 : Int) * 1 ≤ (-k) * (-k) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hsq : (-k) * (-k) = k * k := by simp
        omega
      · have : (1 : Int) * 1 ≤ k * k := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        omega
    have hmul : (l : Int) * l ≤ ((l : Int) * k) * ((l : Int) * k) := by
      have h1 : ((l : Int) * k) * ((l : Int) * k) = ((l : Int) * l) * (k * k) := by
        rw [Int.mul_assoc, Int.mul_left_comm k (l : Int) k, ← Int.mul_assoc]
      rw [h1]
      have hll : (0 : Int) ≤ (l : Int) * l := Int.mul_nonneg (by omega) (by omega)
      calc (l : Int) * l = ((l : Int) * l) * 1 := (Int.mul_one _).symm
        _ ≤ ((l : Int) * l) * (k * k) := Int.mul_le_mul_of_nonneg_left hk1 hll
    have h5l : 5 * (l : Int) ≤ (l : Int) * l :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

private lemma inert_nonordinary_classification (l : Nat) (a : Int) (hl : 1 ≤ l)
    (hhasse : a * a ≤ 4 * ((l : Int) * l)) :
    ¬ IsLOrdinary l a ↔
      a = -2 * (l : Int) ∨ a = -(l : Int) ∨ a = 0 ∨ a = (l : Int) ∨ a = 2 * (l : Int) := by
  constructor
  · intro hnot
    have hdvd : (l : Int) ∣ a := by
      by_cases h : (l : Int) ∣ a
      · exact h
      · exact absurd h hnot
    rcases hdvd with ⟨k, rfl⟩
    have hll_pos : (0 : Int) < (l : Int) * l := Int.mul_pos (by omega) (by omega)
    have hk_sq : k * k ≤ 4 := by
      have h1 : ((l : Int) * l) * (k * k) ≤ ((l : Int) * l) * 4 := by
        have heq : ((l : Int) * k) * ((l : Int) * k) = ((l : Int) * l) * (k * k) := by
          rw [Int.mul_assoc, Int.mul_left_comm k (l : Int) k, ← Int.mul_assoc]
        rw [← heq, Int.mul_comm ((l : Int) * l) 4]
        exact hhasse
      exact Int.le_of_mul_le_mul_left h1 hll_pos
    have hk_range : -2 ≤ k ∧ k ≤ 2 := by
      constructor
      · by_cases h : -2 ≤ k
        · exact h
        · have hge : 3 ≤ -k := by omega
          have h9 : 9 ≤ (-k) * (-k) := Int.mul_le_mul hge hge (by omega) (by omega)
          have hsq : (-k) * (-k) = k * k := by simp
          omega
      · by_cases h : k ≤ 2
        · exact h
        · have hge : 3 ≤ k := by omega
          have h9 : 9 ≤ k * k := Int.mul_le_mul hge hge (by omega) (by omega)
          omega
    have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · left; rw [Int.mul_comm]
    · right; left; simp
    · right; right; left; simp
    · right; right; right; left; simp
    · right; right; right; right; rw [Int.mul_comm]
  · intro hcases hord
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact hord ⟨-2, by rw [Int.mul_comm]⟩
    · exact hord ⟨-1, by simp⟩
    · exact hord ⟨0, by simp⟩
    · exact hord ⟨1, by simp⟩
    · exact hord ⟨2, by rw [Int.mul_comm]⟩

/-! ### Part 2: Langlands Base Change Ordinarity and Hasse Bound -/

private lemma baseChange_ordinary_iff (l : Nat) (isSplit : Bool) (a : Int) (hp : Nat.Prime l) :
    IsLOrdinary l (baseChangeCoeff l isSplit a) ↔ IsLOrdinary l a := by
  cases isSplit with
  | true => rfl
  | false =>
    simp only [IsLOrdinary, baseChangeCoeff, Bool.false_eq_true, ↓reduceIte]
    have hiff : (l : Int) ∣ a * a - 2 * (l : Int) ↔ (l : Int) ∣ a := by
      constructor
      · intro h
        have h2l : (l : Int) ∣ 2 * (l : Int) := ⟨2, by rw [Int.mul_comm]⟩
        have haa : (l : Int) ∣ a * a := by
          have := Int.dvd_add h h2l
          simpa only [Int.sub_add_cancel] using this
        have hnat : l ∣ a.natAbs * a.natAbs := by
          have h1 : ((l : Int) ∣ (a * a).natAbs) := Int.dvd_natAbs.mpr haa
          rw [Int.natAbs_mul] at h1
          exact Int.ofNat_dvd.mp h1
        have hna : l ∣ a.natAbs := (hp.dvd_mul.mp hnat).elim id id
        exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hna)
      · intro ha
        exact Int.dvd_sub (Int.dvd_mul_of_dvd_left ha) ⟨2, by rw [Int.mul_comm]⟩
    exact not_congr hiff

private lemma baseChange_hasse (l : Nat) (a : Int) (hhasse : a * a ≤ 4 * (l : Int)) :
    baseChangeCoeff l true a * baseChangeCoeff l true a ≤ 4 * (l : Int) ∧
    baseChangeCoeff l false a * baseChangeCoeff l false a ≤ 4 * ((l : Int) * l) := by
  refine ⟨hhasse, ?_⟩
  simp only [baseChangeCoeff, Bool.false_eq_true, ↓reduceIte]
  have hnonneg : 0 ≤ (a * a) * (4 * (l : Int) - a * a) :=
    Int.mul_nonneg (mul_self_nonneg a) (by omega)
  have hid : (a * a - 2 * (l : Int)) * (a * a - 2 * (l : Int)) +
      (a * a) * (4 * (l : Int) - a * a) = 4 * ((l : Int) * l) := by
    simp only [Int.mul_sub, Int.sub_mul]
    have h1 : 2 * (l : Int) * (a * a) = a * a * (2 * (l : Int)) := Int.mul_comm _ _
    have h2 : a * a * (4 * (l : Int)) = 2 * (a * a * (2 * (l : Int))) := by
      have : (4 : Int) * (l : Int) = 2 * (2 * (l : Int)) := by omega
      rw [this, Int.mul_left_comm]
    have h3 : 2 * (l : Int) * (2 * (l : Int)) = 4 * ((l : Int) * l) := by
      rw [Int.mul_assoc 2 (l : Int), Int.mul_left_comm (l : Int) 2 (l : Int), ← Int.mul_assoc 2 2]
      rfl
    omega
  omega

/-! ### Part 3: First-Principles Fermat's Little Theorem and Point Counting on y^2 = x^3 - x -/

private lemma prod_mod_map (l : Nat) (f : Nat → Nat) (xs : List Nat) :
    (xs.map (fun x => f x % l)).prod % l = (xs.map f).prod % l := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Nat.mul_mod, Nat.mod_mod, ih, ← Nat.mul_mod]

private lemma prod_mul_const (a : Nat) (xs : List Nat) :
    (xs.map (fun x => a * x)).prod = a ^ xs.length * xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Nat.pow_succ]
    rw [Nat.mul_assoc a x, Nat.mul_left_comm x (a ^ xs.length), ← Nat.mul_assoc a (a ^ xs.length),
      Nat.mul_comm a (a ^ xs.length)]

private lemma perm_of_nodup_subset_len {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length = l₂.length →
      l₁.Perm l₂
  | [], l₂, _, _, _, hlen => by
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | x :: xs, l₂, hnd1, hnd2, hsub, hlen => by
    have hx_mem : x ∈ l₂ := hsub x (by simp)
    have hnd1' : x ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnd1
    have hperm2 : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase hx_mem
    have hnd_er : (l₂.erase x).Nodup := (List.nodup_cons.mp (hperm2.nodup_iff.mp hnd2)).2
    have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := by
      intro y hy
      have hy_ne : y ≠ x := fun heq => hnd1'.1 (heq ▸ hy)
      have hy2 : y ∈ x :: l₂.erase x := hperm2.mem_iff.mp (hsub y (by simp [hy]))
      rcases List.mem_cons.mp hy2 with rfl | hmem
      · exact absurd rfl hy_ne
      · exact hmem
    have hlen' : xs.length = (l₂.erase x).length := by
      have h2 := hperm2.length_eq
      simp only [List.length_cons] at hlen h2
      omega
    have ih := perm_of_nodup_subset_len xs (l₂.erase x) hnd1'.2 hnd_er hsub' hlen'
    exact (List.Perm.cons x ih).trans hperm2.symm

private lemma prime_not_dvd_range_prod (l : Nat) (hp : Nat.Prime l) :
    ∀ k : Nat, k < l → ¬ (l ∣ ((List.range k).map (· + 1)).prod)
  | 0, _ => by
    simp only [List.range_zero, List.map_nil, List.prod_nil]
    exact hp.not_dvd_one
  | k + 1, hk => by
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact prime_not_dvd_range_prod l hp k (by omega) h1
    · have hle := Nat.le_of_dvd (by omega) h2
      omega

private lemma mod_eq_zero_of_add_mod_eq {a b l : Nat} (hl : 0 < l)
    (h : (a % l + b % l) % l = b % l) : a % l = 0 := by
  have ha : a % l < l := Nat.mod_lt a hl
  have hb : b % l < l := Nat.mod_lt b hl
  by_cases hlt : a % l + b % l < l
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hge : l ≤ a % l + b % l := by omega
    have hsub : (a % l + b % l) % l = a % l + b % l - l := by
      have : a % l + b % l - l < l := by omega
      rw [← Nat.mod_eq_of_lt this]
      have h2 : a % l + b % l = (a % l + b % l - l) + l := by omega
      conv_lhs => rw [h2]
      rw [Nat.add_mod_right]
    rw [hsub] at h; omega

private lemma fermat_little_nat (l a : Nat) (hp : Nat.Prime l) (ha : ¬ (l ∣ a)) :
    a ^ (l - 1) % l = 1 := by
  have hl2 : 2 ≤ l := hp.two_le
  let base := (List.range (l - 1)).map (· + 1)
  let shifted := base.map (fun x => (a * x) % l)
  have hbase_mem : ∀ x, x ∈ base ↔ 1 ≤ x ∧ x < l := by
    intro x
    simp only [base, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
  have hbase_nd : base.Nodup := by
    refine List.Nodup.map (fun x y h => by omega) List.nodup_range
  have hshifted_sub : ∀ y ∈ shifted, y ∈ base := by
    intro y hy
    simp only [shifted, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [hbase_mem] at hx ⊢
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_cases h0 : (a * x) % l = 0
    · exfalso
      have hdvd : l ∣ a * x := Nat.dvd_of_mod_eq_zero h0
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact ha h1
      · have := Nat.le_of_dvd (by omega) h2; omega
    · omega
  have hshifted_nd : shifted.Nodup := by
    refine List.Nodup.map_on (fun x hx y hy heq => ?_) hbase_nd
    rw [hbase_mem] at hx hy
    by_cases hxy : x ≤ y
    · have hdiff : (a * (y - x)) % l = 0 := by
        have h1 : a * (y - x) + a * x = a * y := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hxy]
        have h2 : (a * (y - x) + a * x) % l = (a * y) % l := congrArg (· % l) h1
        rw [Nat.add_mod, heq] at h2
        exact mod_eq_zero_of_add_mod_eq (by omega) h2
      have hdvd : l ∣ a * (y - x) := Nat.dvd_of_mod_eq_zero hdiff
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact absurd h1 ha
      · by_cases h0 : y - x = 0
        · omega
        · have := Nat.le_of_dvd (by omega) h2; omega
    · have hyx : y ≤ x := by omega
      have hdiff : (a * (x - y)) % l = 0 := by
        have h1 : a * (x - y) + a * y = a * x := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hyx]
        have h2 : (a * (x - y) + a * y) % l = (a * x) % l := congrArg (· % l) h1
        rw [Nat.add_mod, ← heq] at h2
        exact mod_eq_zero_of_add_mod_eq (by omega) h2
      have hdvd : l ∣ a * (x - y) := Nat.dvd_of_mod_eq_zero hdiff
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact absurd h1 ha
      · by_cases h0 : x - y = 0
        · omega
        · have := Nat.le_of_dvd (by omega) h2; omega
  have hlen : shifted.length = base.length := List.length_map _
  have hperm : shifted.Perm base :=
    perm_of_nodup_subset_len shifted base hshifted_nd hbase_nd hshifted_sub hlen
  have hprod_eq : shifted.prod = base.prod := hperm.prod_eq
  have hmod_eq : (a ^ (l - 1) * base.prod) % l = base.prod % l := by
    have h1 : shifted.prod % l = (base.map (fun x => a * x)).prod % l :=
      prod_mod_map l (fun x => a * x) base
    rw [hprod_eq, prod_mul_const] at h1
    have hblen : base.length = l - 1 := by simp [base]
    rw [hblen] at h1
    exact h1.symm
  have ha_pow_pos : 1 ≤ a ^ (l - 1) := by
    have ha1 : 1 ≤ a := by
      cases a with
      | zero => exact absurd (dvd_zero l) ha
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.one_le_pow _ _ ha1
  have hdvd_diff : l ∣ (a ^ (l - 1) - 1) * base.prod := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : (a ^ (l - 1) - 1) * base.prod + base.prod = a ^ (l - 1) * base.prod := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left _ ha_pow_pos
    have h2 := congrArg (· % l) h1
    rw [Nat.add_mod, hmod_eq] at h2
    exact mod_eq_zero_of_add_mod_eq (by omega) h2
  rcases hp.dvd_mul.mp hdvd_diff with h1 | h2
  · rcases h1 with ⟨q, hq⟩
    have hpow : a ^ (l - 1) = l * q + 1 := by omega
    rw [hpow, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · exact absurd h2 (prime_not_dvd_range_prod l hp (l - 1) (by omega))

private def countSq (l c : Nat) : Nat :=
  (List.range l).countP (fun y => (y * y) % l == c % l)

private lemma countP_range_eq_one {n a : Nat} (ha : a < n) (p : Nat → Bool)
    (hp : ∀ y, y < n → (p y = true ↔ y = a)) :
    (List.range n).countP p = 1 := by
  have h1 : ∀ k ≤ n, (List.range k).countP p = if a < k then 1 else 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton, ih (by omega)]
      by_cases hma : m = a
      · subst hma
        have hpm : p m = true := (hp m (by omega)).mpr rfl
        simp [hpm]
      · have hpm : p m = false := by
          cases h : p m with
          | false => rfl
          | true => exact absurd ((hp m (by omega)).mp h) hma
        simp only [hpm]
        by_cases ham : a < m
        · have : a < m + 1 := by omega
          simp [ham, this]
        · have : ¬ (a < m + 1) := by omega
          simp [ham, this]
  simpa [ha] using h1 n (Nat.le_refl n)

private lemma countP_range_eq_two {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (p : Nat → Bool) (hp : ∀ y, y < n → (p y = true ↔ y = a ∨ y = b)) :
    (List.range n).countP p = 2 := by
  have h1 : ∀ k ≤ n, (List.range k).countP p = (if a < k then 1 else 0) + (if b < k then 1 else 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton, ih (by omega)]
      by_cases hma : m = a
      · subst hma
        have hpm : p m = true := (hp m (by omega)).mpr (Or.inl rfl)
        have h1' : ¬ (m < m) := by omega
        have h2' : m < m + 1 := by omega
        have hbiff : b < m + 1 ↔ b < m := by omega
        simp only [hpm, h1', h2', ↓reduceIte, hbiff]
        omega
      · by_cases hmb : m = b
        · subst hmb
          have hpm : p m = true := (hp m (by omega)).mpr (Or.inr rfl)
          have h1' : ¬ (m < m) := by omega
          have h2' : m < m + 1 := by omega
          have haiff : a < m + 1 ↔ a < m := by omega
          simp only [hpm, h1', h2', ↓reduceIte, haiff]
        · have hpm : p m = false := by
            cases h : p m with
            | false => rfl
            | true =>
              rcases (hp m (by omega)).mp h with rfl | rfl
              · exact absurd rfl hma
              · exact absurd rfl hmb
          have haiff : a < m + 1 ↔ a < m := by omega
          have hbiff : b < m + 1 ↔ b < m := by omega
          simp [hpm, haiff, hbiff]
  simpa [ha, hb] using h1 n (Nat.le_refl n)

private lemma countP_range_eq_zero {n : Nat} (p : Nat → Bool)
    (hp : ∀ y, y < n → p y = false) :
    (List.range n).countP p = 0 := by
  have h1 : ∀ k ≤ n, (List.range k).countP p = 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      simp [List.range_succ, List.countP_append, ih (by omega), hp m (by omega)]
  exact h1 n (Nat.le_refl n)

private lemma countSq_zero (l : Nat) (hp : Nat.Prime l) : countSq l 0 = 1 := by
  have hl_pos : 0 < l := hp.pos
  apply countP_range_eq_one hl_pos
  intro y hy
  simp only [Nat.zero_mod, beq_iff_eq]
  constructor
  · intro h
    have hdvd : l ∣ y * y := Nat.dvd_of_mod_eq_zero h
    have hy_dvd : l ∣ y := (hp.dvd_mul.mp hdvd).elim id id
    cases y with
    | zero => rfl
    | succ _ =>
      have := Nat.le_of_dvd (Nat.zero_lt_succ _) hy_dvd
      omega
  · rintro rfl; simp

private lemma odd_pow_add_mod_zero (l c₁ c₂ : Nat) (hsum : c₁ + c₂ = l) :
    ∀ m : Nat, (c₁ ^ (2 * m + 1) + c₂ ^ (2 * m + 1)) % l = 0 := by
  intro m
  have hl : (l : Int) ∣ ((c₁ : Int) ^ (2 * m + 1) + (c₂ : Int) ^ (2 * m + 1)) := by
    have hc2 : (c₂ : Int) = (l : Int) - (c₁ : Int) := by omega
    rw [hc2]
    have hmod : ∀ n : Nat, (l : Int) ∣ (((l : Int) - (c₁ : Int)) ^ n - (-(c₁ : Int)) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hstep : ((l : Int) - (c₁ : Int)) ^ (k + 1) - (-(c₁ : Int)) ^ (k + 1) =
            (((l : Int) - (c₁ : Int)) ^ k - (-(c₁ : Int)) ^ k) * ((l : Int) - (c₁ : Int)) +
            (-(c₁ : Int)) ^ k * (l : Int) := by
          rw [Int.pow_succ, Int.pow_succ]
          simp only [Int.mul_sub, Int.sub_mul, Int.mul_neg]
          omega
        rw [hstep]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_left ih) ⟨(-(c₁ : Int)) ^ k, Int.mul_comm _ _⟩
    have hneg : (-(c₁ : Int)) ^ (2 * m + 1) = -((c₁ : Int) ^ (2 * m + 1)) := by
      have h2 : (-(c₁ : Int)) ^ (2 * m) = (c₁ : Int) ^ (2 * m) := by
        induction m with
        | zero => simp
        | succ t ih =>
          have h1 : 2 * (t + 1) = 2 * t + 2 := by omega
          rw [h1, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
          simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
      rw [Int.pow_succ, h2, Int.mul_neg, Int.pow_succ]
    have h := hmod (2 * m + 1)
    rw [hneg, Int.sub_neg, Int.add_comm] at h
    exact h
  have hnat : l ∣ (c₁ ^ (2 * m + 1) + c₂ ^ (2 * m + 1)) := by
    have : ((l : Nat) : Int) ∣ ((c₁ ^ (2 * m + 1) + c₂ ^ (2 * m + 1) : Nat) : Int) := by
      simpa only [Nat.cast_add, Nat.cast_pow] using hl
    exact Int.ofNat_dvd.mp this
  exact Nat.mod_eq_zero_of_dvd hnat

private lemma eq_of_dvd_of_lt_two_mul {l s : Nat} (h1 : 0 < s) (h2 : s < 2 * l)
    (hd : l ∣ s) : s = l := by
  rcases hd with ⟨q, rfl⟩
  cases q with
  | zero => simp at h1
  | succ q' =>
    cases q' with
    | zero => simp
    | succ q'' =>
      have : 2 * l ≤ l * (q'' + 1 + 1) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      omega

private lemma countSq_of_euler_one (l m a : Nat) (hp : Nat.Prime l) (hl : l = 4 * m + 3)
    (ha1 : 1 ≤ a) (hal : a < l) (heuler : a ^ (2 * m + 1) % l = 1) :
    countSq l a = 2 := by
  let r := a ^ (m + 1) % l
  have hr_lt : r < l := Nat.mod_lt _ (by omega)
  have hr_sq : (r * r) % l = a := by
    have h1 : (r * r) % l = (a ^ (m + 1) * a ^ (m + 1)) % l := by
      dsimp only [r]; rw [← Nat.mul_mod]
    rw [h1, ← Nat.pow_add]
    have hexp : m + 1 + (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.mul_mod, heuler, Nat.one_mul, Nat.mod_mod,
      Nat.mod_eq_of_lt hal]
  have hr_pos : 1 ≤ r := by
    cases hr0 : r with
    | zero => rw [hr0] at hr_sq; simp at hr_sq; omega
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hlr_lt : l - r < l := by omega
  have hr_ne : r ≠ l - r := by omega
  apply countP_range_eq_two hr_lt hlr_lt hr_ne
  intro y hy
  simp only [Nat.mod_eq_of_lt hal, beq_iff_eq]
  constructor
  · intro hysq
    have hdiff : (l : Int) ∣ ((y : Int) - (r : Int)) * ((y : Int) + (r : Int)) := by
      have hsq_eq : ((y * y : Nat) : Int) % (l : Int) = ((r * r : Nat) : Int) % (l : Int) := by
        have : (y * y) % l = (r * r) % l := hysq.trans hr_sq.symm
        exact_mod_cast this
      have hsub : (l : Int) ∣ ((y * y : Nat) : Int) - ((r * r : Nat) : Int) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hsq_eq, Int.sub_self, Int.zero_emod])
      have hfac : ((y : Int) - (r : Int)) * ((y : Int) + (r : Int)) =
          ((y * y : Nat) : Int) - ((r * r : Nat) : Int) := by
        push_cast
        simp only [Int.mul_add, Int.sub_mul]
        have : (y : Int) * (r : Int) = (r : Int) * (y : Int) := Int.mul_comm _ _
        omega
      rwa [hfac]
    have hnat : l ∣ ((y : Int) - (r : Int)).natAbs * ((y : Int) + (r : Int)).natAbs := by
      have h1 := Int.dvd_natAbs.mpr hdiff
      rw [Int.natAbs_mul] at h1
      exact Int.ofNat_dvd.mp h1
    rcases hp.dvd_mul.mp hnat with h1 | h2
    · left
      by_cases h0 : ((y : Int) - (r : Int)).natAbs = 0
      · omega
      · have := Nat.le_of_dvd (by omega) h1
        omega
    · right
      have hsum_pos : 0 < y + r := by omega
      have h2' : l ∣ y + r := by
        have : ((y : Int) + (r : Int)).natAbs = y + r := by omega
        rwa [this] at h2
      have := eq_of_dvd_of_lt_two_mul hsum_pos (by omega) h2'
      omega
  · rintro (rfl | rfl)
    · exact hr_sq
    · have h1 : (l - r) * (l - r) + 2 * (l * r) = l * l + r * r := by
        have hli : (((l - r) * (l - r) + 2 * (l * r) : Nat) : Int) =
            ((l * l + r * r : Nat) : Int) := by
          have hlr : ((l - r : Nat) : Int) = (l : Int) - (r : Int) := by omega
          push_cast
          rw [hlr]
          simp only [Int.mul_sub, Int.sub_mul]
          have : (l : Int) * (r : Int) = (r : Int) * (l : Int) := Int.mul_comm _ _
          omega
        exact_mod_cast hli
      have h2 := congrArg (· % l) h1
      rw [Nat.add_mod, Nat.mul_left_comm 2 l r, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod,
        Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at h2
      exact h2.trans hr_sq

private lemma countSq_of_euler_neg_one (l m a : Nat) (hp : Nat.Prime l) (hl : l = 4 * m + 3)
    (ha1 : 1 ≤ a) (hal : a < l) (heuler : a ^ (2 * m + 1) % l = l - 1) :
    countSq l a = 0 := by
  apply countP_range_eq_zero
  intro y hy
  cases h : ((y * y) % l == a % l) with
  | false => rfl
  | true =>
    exfalso
    have hysq : (y * y) % l = a := by
      simpa [Nat.mod_eq_of_lt hal] using h
    have hy0 : y ≠ 0 := by
      intro h0; subst h0; simp at hysq; omega
    have hy_ndvd : ¬ (l ∣ y) := by
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hflt := fermat_little_nat l y hp hy_ndvd
    have hpow : (y ^ (l - 1)) % l = a ^ (2 * m + 1) % l := by
      have hexp : l - 1 = 2 * (2 * m + 1) := by omega
      calc (y ^ (l - 1)) % l = ((y * y) ^ (2 * m + 1)) % l := by rw [hexp, Nat.pow_mul, Nat.pow_two]
        _ = ((y * y % l) ^ (2 * m + 1)) % l := Nat.pow_mod _ _ _
        _ = a ^ (2 * m + 1) % l := by rw [hysq]
    rw [hflt, heuler] at hpow
    omega

private lemma countSq_pair_sum (l m c₁ c₂ : Nat) (hp : Nat.Prime l) (hl : l = 4 * m + 3)
    (hc1 : c₁ < l) (hc2 : c₂ < l) (hsum : (c₁ + c₂) % l = 0) :
    countSq l c₁ + countSq l c₂ = 2 := by
  by_cases h0 : c₁ = 0
  · subst h0
    have hc20 : c₂ = 0 := by
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hc2] at hsum
      exact hsum
    subst hc20
    rw [countSq_zero l hp]
  · have hc1_pos : 1 ≤ c₁ := by omega
    have hc_add : c₁ + c₂ = l :=
      eq_of_dvd_of_lt_two_mul (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hsum)
    have hc2_pos : 1 ≤ c₂ := by omega
    have hc1_ndvd : ¬ (l ∣ c₁) := by
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hflt := fermat_little_nat l c₁ hp hc1_ndvd
    set k := 2 * m + 1
    set u := c₁ ^ k % l
    have hu_lt : u < l := Nat.mod_lt _ (by omega)
    have hu_sq : (u * u) % l = 1 := by
      have h1 : (u * u) % l = (c₁ ^ k * c₁ ^ k) % l := by
        dsimp only [u]; rw [← Nat.mul_mod]
      rw [h1, ← Nat.pow_add]
      have hexp : k + k = l - 1 := by omega
      rwa [hexp]
    have hu_cases : u = 1 ∨ u = l - 1 := by
      have hdiff : (l : Int) ∣ ((u : Int) - 1) * ((u : Int) + 1) := by
        have hsub : (l : Int) ∣ ((u * u : Nat) : Int) - 1 := by
          apply Int.dvd_of_emod_eq_zero
          have h1 : ((u * u : Nat) : Int) % (l : Int) = 1 := by exact_mod_cast hu_sq
          rw [Int.sub_emod, h1, Int.emod_eq_of_lt (show (0 : Int) ≤ 1 by omega) (show (1 : Int) < (l : Int) by omega), Int.sub_self, Int.zero_emod]
        have hfac : ((u : Int) - 1) * ((u : Int) + 1) = ((u * u : Nat) : Int) - 1 := by
          push_cast; simp only [Int.mul_add, Int.sub_mul, Int.mul_one, Int.one_mul]; omega
        rwa [hfac]
      have hnat : l ∣ ((u : Int) - 1).natAbs * ((u : Int) + 1).natAbs := by
        have h1 := Int.dvd_natAbs.mpr hdiff
        rw [Int.natAbs_mul] at h1
        exact Int.ofNat_dvd.mp h1
      rcases hp.dvd_mul.mp hnat with h1 | h2
      · left
        by_cases hu1 : u = 1
        · exact hu1
        · exfalso
          have hpos : 0 < ((u : Int) - 1).natAbs := by omega
          have := Nat.le_of_dvd hpos h1
          omega
      · right
        have h2' : l ∣ u + 1 := by
          have : ((u : Int) + 1).natAbs = u + 1 := by omega
          rwa [this] at h2
        have := eq_of_dvd_of_lt_two_mul (by omega) (by omega) h2'
        omega
    have hpow_sum : (c₁ ^ k + c₂ ^ k) % l = 0 := odd_pow_add_mod_zero l c₁ c₂ hc_add m
    rw [Nat.add_mod] at hpow_sum
    have hv_lt : c₂ ^ k % l < l := Nat.mod_lt _ (by omega)
    rcases hu_cases with hu1 | hum1
    · have hv : c₂ ^ k % l = l - 1 := by
        change (u + c₂ ^ k % l) % l = 0 at hpow_sum
        rw [hu1] at hpow_sum
        have := eq_of_dvd_of_lt_two_mul (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hpow_sum)
        omega
      rw [countSq_of_euler_one l m c₁ hp hl hc1_pos hc1 hu1,
        countSq_of_euler_neg_one l m c₂ hp hl hc2_pos hc2 hv]
    · have hv : c₂ ^ k % l = 1 := by
        change (u + c₂ ^ k % l) % l = 0 at hpow_sum
        rw [hum1] at hpow_sum
        have := eq_of_dvd_of_lt_two_mul (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hpow_sum)
        omega
      rw [countSq_of_euler_neg_one l m c₁ hp hl hc1_pos hc1 hum1,
        countSq_of_euler_one l m c₂ hp hl hc2_pos hc2 hv]

private lemma countY_eq_countSq (l x : Nat) (hx : x < l) :
    countY l x = countSq l ((x * x * x + (l - x)) % l) := by
  simp only [countY, countSq]
  congr 1
  funext y
  rw [Nat.mod_mod]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have h1 : (y * y + x + (l - x)) % l = (x * x * x + (l - x)) % l := by
      rw [Nat.add_mod, h, ← Nat.add_mod]
    have h2 : y * y + x + (l - x) = y * y + l := by omega
    rw [h2, Nat.add_mod_right] at h1
    exact h1
  · intro h
    have h1 : (y * y + x) % l = (x * x * x + (l - x) + x) % l := by
      rw [Nat.add_mod, h, ← Nat.add_mod]
    have h2 : x * x * x + (l - x) + x = x * x * x + l := by omega
    rw [h2, Nat.add_mod_right] at h1
    exact h1

private lemma countY_pair_sum (l m x : Nat) (hp : Nat.Prime l) (hl : l = 4 * m + 3)
    (hx1 : 1 ≤ x) (hxl : x < l) :
    countY l x + countY l (l - x) = 2 := by
  have hxl' : l - x < l := by omega
  rw [countY_eq_countSq l x hxl, countY_eq_countSq l (l - x) hxl']
  set c₁ := (x * x * x + (l - x)) % l
  set c₂ := ((l - x) * (l - x) * (l - x) + (l - (l - x))) % l
  have hc1_lt : c₁ < l := Nat.mod_lt _ (by omega)
  have hc2_lt : c₂ < l := Nat.mod_lt _ (by omega)
  have hsum : (c₁ + c₂) % l = 0 := by
    have hdvd_int : (l : Int) ∣
        ((x * x * x + (l - x) + ((l - x) * (l - x) * (l - x) + (l - (l - x))) : Nat) : Int) := by
      have h1 : ((l - x : Nat) : Int) = (l : Int) - (x : Int) := by omega
      have h2 : ((l - (l - x) : Nat) : Int) = (x : Int) := by omega
      push_cast
      rw [h1, h2]
      have hcube : ((l : Int) - (x : Int)) * ((l : Int) - (x : Int)) * ((l : Int) - (x : Int)) +
          (x : Int) * (x : Int) * (x : Int) =
          (l : Int) * ((l : Int) * (l : Int) - 3 * ((l : Int) * (x : Int)) + 3 * ((x : Int) * (x : Int))) := by
        simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_assoc]
        have hxl_c : (x : Int) * (l : Int) = (l : Int) * (x : Int) := Int.mul_comm _ _
        have hxll : (x : Int) * ((l : Int) * (l : Int)) = (l : Int) * ((l : Int) * (x : Int)) := by
          rw [Int.mul_left_comm, Int.mul_comm (x : Int) (l : Int)]
        have hlxl : (l : Int) * ((x : Int) * (l : Int)) = (l : Int) * ((l : Int) * (x : Int)) := by
          rw [hxl_c]
        have hxxl : (x : Int) * ((x : Int) * (l : Int)) = (l : Int) * ((x : Int) * (x : Int)) := by
          rw [hxl_c, Int.mul_left_comm]
        have hxlx : (x : Int) * ((l : Int) * (x : Int)) = (l : Int) * ((x : Int) * (x : Int)) := by
          rw [Int.mul_left_comm]
        have hl3 : (l : Int) * (3 * ((l : Int) * (x : Int))) = 3 * ((l : Int) * ((l : Int) * (x : Int))) := by
          rw [Int.mul_left_comm]
        have hl3x : (l : Int) * (3 * ((x : Int) * (x : Int))) = 3 * ((l : Int) * ((x : Int) * (x : Int))) := by
          rw [Int.mul_left_comm]
        omega
      refine ⟨(l : Int) * (l : Int) - 3 * ((l : Int) * (x : Int)) + 3 * ((x : Int) * (x : Int)) + 1, ?_⟩
      rw [Int.mul_add, Int.mul_one, ← hcube]
      omega
    have hnat : l ∣ (x * x * x + (l - x) + ((l - x) * (l - x) * (l - x) + (l - (l - x)))) :=
      Int.ofNat_dvd.mp hdvd_int
    have h0 := Nat.mod_eq_zero_of_dvd hnat
    dsimp only [c₁, c₂]
    rw [← Nat.add_mod]
    exact h0
  exact countSq_pair_sum l m c₁ c₂ hp hl hc1_lt hc2_lt hsum

private lemma sum_range_rev (n : Nat) (f : Nat → Nat) :
    ((List.range n).map (fun i => f (n - 1 - i))).sum = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := @List.range_succ_eq_map k
    conv_lhs => rw [h1]
    rw [List.map_cons, List.sum_cons, List.map_map]
    have h2 : (fun i => f (k + 1 - 1 - i)) ∘ (· + 1) = fun i => f (k - 1 - i) := by
      funext i; dsimp only [Function.comp]; congr 1; omega
    rw [h2, ih]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hk0 : k + 1 - 1 - 0 = k := by omega
    rw [hk0, Nat.add_comm]

private lemma sum_map_add (xs : List Nat) (f g : Nat → Nat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private lemma traceE_zero_of_mod4_eq_3 (l : Nat) (hp : Nat.Prime l) (hmod : l % 4 = 3) :
    traceE l = 0 ∧
    baseChangeCoeff l false (traceE l) = -2 * (l : Int) ∧
    ¬ IsLOrdinary l (baseChangeCoeff l false (traceE l)) := by
  set m := l / 4
  have hl : l = 4 * m + 3 := by omega
  have haff : countAffineE l = l := by
    simp only [countAffineE]
    have hrange : List.range l = 0 :: (List.range (l - 1)).map (· + 1) := by
      have : l = (l - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact @List.range_succ_eq_map (l - 1)
    rw [hrange, List.map_cons, List.sum_cons, List.map_map]
    have h0 : countY l 0 = 1 := by
      rw [countY_eq_countSq l 0 (by omega)]
      simpa using countSq_zero l hp
    rw [h0]
    let f : Nat → Nat := fun i => countY l (i + 1)
    have hS : ((List.range (l - 1)).map (countY l ∘ (· + 1))).sum = l - 1 := by
      have hrev := sum_range_rev (l - 1) f
      have h2S : ((List.range (l - 1)).map f).sum + ((List.range (l - 1)).map f).sum =
          ((List.range (l - 1)).map (fun i => f i + f (l - 1 - 1 - i))).sum := by
        rw [sum_map_add, hrev]
      have hconst : (List.range (l - 1)).map (fun i => f i + f (l - 1 - 1 - i)) =
          List.replicate (l - 1) 2 := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
          have hi : i < l - 1 := by simpa using h2
          have heq : l - 1 - 1 - i + 1 = l - (i + 1) := by omega
          change countY l (i + 1) + countY l (l - 1 - 1 - i + 1) = 2
          rw [heq]
          exact countY_pair_sum l m (i + 1) hp hl (by omega) (by omega)
      rw [hconst, List.sum_replicate, smul_eq_mul] at h2S
      change ((List.range (l - 1)).map f).sum = l - 1
      omega
    omega
  have htr : traceE l = 0 := by
    simp only [traceE, haff, Int.sub_self]
  refine ⟨htr, ?_, ?_⟩
  · simp [baseChangeCoeff, htr]
  · simp only [IsLOrdinary, baseChangeCoeff, htr, Bool.false_eq_true, ↓reduceIte, Int.mul_zero,
      Int.zero_sub, not_not]
    exact ⟨-2, by rw [Int.mul_neg, Int.mul_comm]⟩

/-! ### Part 4: Infinitely Many Primes l ≡ 3 (mod 4) -/

private lemma exists_prime_dvd_mod4_eq_3 :
    ∀ n : Nat, n % 4 = 3 → ∃ p : Nat, Nat.Prime p ∧ p ∣ n ∧ p % 4 = 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hmod
    have hn2 : 2 ≤ n := by omega
    let q := n.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ n := Nat.minFac_dvd n
    have hq_odd : q % 2 = 1 := by
      by_cases h2 : q % 2 = 0
      · exfalso
        have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero h2
        have h2n : 2 ∣ n := dvd_trans h2q hq_dvd
        omega
      · omega
    by_cases hq3 : q % 4 = 3
    · exact ⟨q, hq_prime, hq_dvd, hq3⟩
    · have hq1 : q % 4 = 1 := by omega
      rcases hq_dvd with ⟨k, hk⟩
      have hk_lt : k < n := by
        have hq2 : 2 ≤ q := hq_prime.two_le
        have hk_pos : 1 ≤ k := by
          cases k with
          | zero => rw [Nat.mul_zero] at hk; omega
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have : 2 * k ≤ q * k := Nat.mul_le_mul_right k hq2
        omega
      have hk_mod : k % 4 = 3 := by
        have h1 : (q * k) % 4 = 3 := by rw [← hk]; exact hmod
        rw [Nat.mul_mod, hq1, Nat.one_mul, Nat.mod_mod] at h1
        exact h1
      rcases ih k hk_lt hk_mod with ⟨p, hp, hpk, hp3⟩
      exact ⟨p, hp, dvd_trans hpk ⟨q, by rw [hk, Nat.mul_comm]⟩, hp3⟩

private lemma infinite_primes_mod4_eq_3 (N : Nat) :
    ∃ l : Nat, N ≤ l ∧ Nat.Prime l ∧ l % 4 = 3 ∧
      ¬ IsLOrdinary l (baseChangeCoeff l false (traceE l)) := by
  let M := 4 * Nat.factorial (N + 3) - 1
  have hfac_pos : 1 ≤ Nat.factorial (N + 3) := Nat.factorial_pos (N + 3)
  have hM_mod : M % 4 = 3 := by omega
  rcases exists_prime_dvd_mod4_eq_3 M hM_mod with ⟨p, hp, hpM, hp3⟩
  have hNp : N ≤ p := by
    by_cases hlt : p < N
    · exfalso
      have hpfac : p ∣ Nat.factorial (N + 3) :=
        Nat.dvd_factorial hp.pos (by omega)
      have hp4fac : p ∣ 4 * Nat.factorial (N + 3) :=
        dvd_mul_of_dvd_right hpfac 4
      have h1 : 4 * Nat.factorial (N + 3) = M + 1 := by omega
      rw [h1] at hp4fac
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hpM).mp hp4fac
      exact hp.not_dvd_one hp1
    · omega
  exact ⟨p, hNp, hp, hp3, (traceE_zero_of_mod4_eq_3 p hp hp3).2.2⟩

end OMA.S_mo_390059

theorem OMA.solution : type_of% @OMA.S_mo_390059.main := by
  refine ⟨⟨OMA.S_mo_390059.classical_split_ordinary_iff,
      OMA.S_mo_390059.inert_nonordinary_classification⟩,
    ⟨OMA.S_mo_390059.baseChange_ordinary_iff, OMA.S_mo_390059.baseChange_hasse⟩,
    ⟨OMA.S_mo_390059.traceE_zero_of_mod4_eq_3, OMA.S_mo_390059.infinite_primes_mod4_eq_3, ?_⟩⟩
  refine ⟨by decide, ?_, by decide, ?_, by decide, ?_⟩
  · intro h; rcases h with ⟨k, hk⟩
    have h5 : OMA.S_mo_390059.baseChangeCoeff 5 true (OMA.S_mo_390059.traceE 5) = -2 := by decide
    rw [h5] at hk; omega
  · intro h; rcases h with ⟨k, hk⟩
    have h13 : OMA.S_mo_390059.baseChangeCoeff 13 true (OMA.S_mo_390059.traceE 13) = 6 := by decide
    rw [h13] at hk; omega
  · intro h; rcases h with ⟨k, hk⟩
    have h17 : OMA.S_mo_390059.baseChangeCoeff 17 true (OMA.S_mo_390059.traceE 17) = 2 := by decide
    rw [h17] at hk; omega
