import OMAStatements.S_mo_469423

namespace OMA.S_mo_469423.Proof

open OMA.S_mo_469423

/-! ### Part 1: Basic Abelian Group and Homomorphism Lemmas -/

private lemma ab_add_zero (A : AbGroup) (a : A.G) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg (A : AbGroup) (a : A.G) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_add_right_cancel (A : AbGroup) {a b c : A.G}
    (h : A.add a c = A.add b c) : a = b := by
  have h1 : A.add (A.add a c) (A.neg c) = A.add (A.add b c) (A.neg c) :=
    congrArg (fun x => A.add x (A.neg c)) h
  rw [A.add_assoc, A.add_assoc, ab_add_right_neg, ab_add_zero, ab_add_zero] at h1
  exact h1

private lemma abHom_map_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add B.zero (f.toFun A.zero) := by
    rw [← f.map_add, A.zero_add, B.zero_add]
  exact ab_add_right_cancel B h

private lemma abHom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.G) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun (A.neg a)) (f.toFun a) = B.add (B.neg (f.toFun a)) (f.toFun a) := by
    rw [← f.map_add, A.add_left_neg, abHom_map_zero, B.add_left_neg]
  exact ab_add_right_cancel B h

private lemma abHom_map_sub_eq_zero {A B : AbGroup} (f : AbHom A B) {x y : A.G}
    (h : f.toFun x = f.toFun y) : f.toFun (A.add x (A.neg y)) = B.zero := by
  rw [f.map_add, abHom_map_neg, h, ab_add_right_neg]

private lemma isInjective_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : IsInjective f) (hg : IsInjective g) : IsInjective (fun x => g (f x)) := by
  intro x y hxy
  exact hf x y (hg (f x) (f y) hxy)

private lemma isFiniteBound_of_inj {α β : Type} {N : Nat} {f : α → β}
    (hf : IsInjective f) (hβ : IsFiniteBound β N) : IsFiniteBound α N := by
  obtain ⟨enc, henc⟩ := hβ
  exact ⟨fun x => enc (f x), isInjective_comp hf henc⟩

private lemma cardLe_of_inj {α β : Type} {N : Nat} {f : α → β}
    (hf : IsInjective f) (hβ : CardLe β N) : CardLe α N := by
  intro φ
  obtain ⟨i, j, hij, heq⟩ := hβ (fun t => f (φ t))
  exact ⟨i, j, hij, hf (φ i) (φ j) heq⟩

/-! ### Part 2: Binary Encoding and Exact Bijection `EvenBits r ≃ Fin (2 ^ (r - 1))` -/

private def bitsToNatAux : ∀ (k n : Nat), k ≤ n → (Fin n → Bool) → Nat
  | 0, _, _, _ => 0
  | k + 1, n, h, v =>
      bitsToNatAux k n (Nat.le_of_succ_le h) v + (if v ⟨k, h⟩ then 2 ^ k else 0)

private lemma bitsToNatAux_lt : ∀ (k n : Nat) (h : k ≤ n) (v : Fin n → Bool),
    bitsToNatAux k n h v < 2 ^ k
  | 0, _, _, _ => Nat.zero_lt_one
  | k + 1, n, h, v => by
      have ih := bitsToNatAux_lt k n (Nat.le_of_succ_le h) v
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ]
        omega
      dsimp only [bitsToNatAux]
      by_cases hv : v ⟨k, h⟩ = true
      · rw [if_pos hv]
        omega
      · rw [if_neg hv]
        omega

private def natToBits (n m : Nat) : Fin n → Bool :=
  fun i => decide ((m / 2 ^ i.val) % 2 = 1)

private lemma div_pow_add_high (a k i : Nat) (hik : i < k) :
    (a + 2 ^ k) / 2 ^ i % 2 = a / 2 ^ i % 2 := by
  have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
    have hk : k = i + (1 + (k - i - 1)) := by omega
    conv => lhs; rw [hk]
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega : 0 < 2)
  rw [hpow, Nat.add_mul_div_left _ _ hpos]
  omega

private lemma bitsToNatAux_bit_nat : ∀ (k n : Nat) (h : k ≤ n) (v : Fin n → Bool)
    (i : Nat) (hi : i < k),
    (bitsToNatAux k n h v / 2 ^ i) % 2 = if v ⟨i, Nat.lt_of_lt_of_le hi h⟩ then 1 else 0
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, n, h, v, i, hi => by
      dsimp only [bitsToNatAux]
      by_cases hik : i < k
      · have ih := bitsToNatAux_bit_nat k n (Nat.le_of_succ_le h) v i hik
        by_cases hv : v ⟨k, h⟩ = true
        · rw [if_pos hv, div_pow_add_high _ k i hik]
          exact ih
        · rw [if_neg hv, Nat.add_zero]
          exact ih
      · have heq : i = k := by omega
        subst heq
        have hlt := bitsToNatAux_lt i n (Nat.le_of_succ_le h) v
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega : 0 < 2)
        have hdiv0 : bitsToNatAux i n (Nat.le_of_succ_le h) v / 2 ^ i = 0 :=
          Nat.div_eq_of_lt hlt
        by_cases hv : v ⟨i, h⟩ = true
        · rw [if_pos hv, if_pos hv]
          have hdiv1 : (bitsToNatAux i n (Nat.le_of_succ_le h) v + 2 ^ i) / 2 ^ i = 1 := by
            have := Nat.add_mul_div_left (bitsToNatAux i n (Nat.le_of_succ_le h) v) 1 hpos
            rw [Nat.mul_one] at this
            rw [this, hdiv0]
          rw [hdiv1]
        · rw [if_neg hv, if_neg hv, Nat.add_zero, hdiv0]

private lemma bitsToNatAux_bit (k n : Nat) (h : k ≤ n) (v : Fin n → Bool)
    (i : Nat) (hi : i < k) :
    decide ((bitsToNatAux k n h v / 2 ^ i) % 2 = 1) = v ⟨i, Nat.lt_of_lt_of_le hi h⟩ := by
  have hnat := bitsToNatAux_bit_nat k n h v i hi
  by_cases hv : v ⟨i, Nat.lt_of_lt_of_le hi h⟩ = true
  · rw [if_pos hv] at hnat
    rw [hv]
    exact decide_eq_true hnat
  · rw [if_neg hv] at hnat
    have hvf : v ⟨i, Nat.lt_of_lt_of_le hi h⟩ = false := by
      cases hvv : v ⟨i, Nat.lt_of_lt_of_le hi h⟩
      · rfl
      · exact absurd hvv hv
    rw [hvf]
    exact decide_eq_false (by omega)

private lemma mod_pow_succ_eq (m k : Nat) :
    m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2) := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2)
  have hdm1 : 2 ^ k * (m / 2 ^ k) + m % 2 ^ k = m := Nat.div_add_mod m (2 ^ k)
  have hdm2 : 2 * (m / 2 ^ k / 2) + (m / 2 ^ k) % 2 = m / 2 ^ k := Nat.div_add_mod (m / 2 ^ k) 2
  have hrem_lt : m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2) < 2 ^ (k + 1) := by
    have h1 : m % 2 ^ k < 2 ^ k := Nat.mod_lt m hpos
    have h2 : (m / 2 ^ k) % 2 ≤ 1 := by omega
    have h3 : 2 ^ k * ((m / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left (2 ^ k) h2
    rw [Nat.pow_succ]
    omega
  have hm_eq : m = (m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2)) + 2 ^ (k + 1) * (m / 2 ^ k / 2) := by
    have hmul : 2 ^ k * (m / 2 ^ k) =
        2 ^ (k + 1) * (m / 2 ^ k / 2) + 2 ^ k * ((m / 2 ^ k) % 2) := by
      conv => lhs; rw [← hdm2]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ]
    omega
  conv => lhs; rw [hm_eq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

private lemma mod_pow_succ_decomp (m k : Nat) :
    m % 2 ^ k + (if decide ((m / 2 ^ k) % 2 = 1) = true then 2 ^ k else 0) =
      m % 2 ^ (k + 1) := by
  rw [mod_pow_succ_eq]
  have hmod2 : (m / 2 ^ k) % 2 = 0 ∨ (m / 2 ^ k) % 2 = 1 := by omega
  cases hmod2 with
  | inl h0 =>
    rw [h0]
    simp
  | inr h1' =>
    rw [h1']
    simp

private lemma bitsToNatAux_natToBits : ∀ (k n : Nat) (h : k ≤ n) (m : Nat),
    bitsToNatAux k n h (natToBits n m) = m % 2 ^ k
  | 0, _, _, m => by
      dsimp only [bitsToNatAux]
      rw [Nat.pow_zero, Nat.mod_one]
  | k + 1, n, h, m => by
      dsimp only [bitsToNatAux]
      rw [bitsToNatAux_natToBits k n (Nat.le_of_succ_le h) m]
      exact mod_pow_succ_decomp m k

private lemma xorBitsAux_congr : ∀ (k n₁ n₂ : Nat) (h₁ : k ≤ n₁) (h₂ : k ≤ n₂)
    (v₁ : Fin n₁ → Bool) (v₂ : Fin n₂ → Bool),
    (∀ (i : Nat) (hi : i < k), v₁ ⟨i, Nat.lt_of_lt_of_le hi h₁⟩ = v₂ ⟨i, Nat.lt_of_lt_of_le hi h₂⟩) →
    xorBitsAux k n₁ h₁ v₁ = xorBitsAux k n₂ h₂ v₂
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, n₁, n₂, h₁, h₂, v₁, v₂, hv => by
      dsimp only [xorBitsAux]
      have ih := xorBitsAux_congr k n₁ n₂ (Nat.le_of_succ_le h₁) (Nat.le_of_succ_le h₂) v₁ v₂
        (fun i hi => hv i (Nat.lt_succ_of_lt hi))
      rw [ih, hv k (Nat.lt_succ_self k)]

private lemma xor_eq_false_iff (a b : Bool) : xor a b = false ↔ b = a := by
  cases a <;> cases b <;> decide

private lemma xor_self_false (a : Bool) : xor a a = false := by
  cases a <;> decide

private lemma part1_evenBits_bijection (r : Nat) :
    ∃ (f : EvenBits r → Fin (realPlaceBound r))
      (g : Fin (realPlaceBound r) → EvenBits r),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  cases r with
  | zero =>
    refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => ⟨fun i => i.elim0, rfl⟩, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      funext i
      exact i.elim0
    · intro y
      apply Fin.ext
      have hy : y.val < 1 := y.isLt
      change 0 = y.val
      omega
  | succ n =>
    let f : EvenBits (n + 1) → Fin (realPlaceBound (n + 1)) := fun x =>
      let pref : Fin n → Bool := fun i => x.val ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      ⟨bitsToNatAux n n (Nat.le_refl n) pref, bitsToNatAux_lt n n (Nat.le_refl n) pref⟩
    let g : Fin (realPlaceBound (n + 1)) → EvenBits (n + 1) := fun y =>
      let pref : Fin n → Bool := natToBits n y.val
      let v : Fin (n + 1) → Bool := fun i =>
        if h : i.val < n then pref ⟨i.val, h⟩ else xorBits pref
      have hv : xorBits v = false := by
        dsimp only [xorBits, xorBitsAux]
        have hpref : xorBitsAux n (n + 1) (Nat.le_succ n) v = xorBits pref := by
          apply xorBitsAux_congr
          intro i hi
          dsimp only [v]
          simp [hi]
        have hlast : v ⟨n, Nat.lt_succ_self n⟩ = xorBits pref := by
          dsimp only [v]
          simp
        rw [hpref, hlast, xor_self_false]
      ⟨v, hv⟩
    refine ⟨f, g, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      funext i
      dsimp only [f, g]
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]
        exact bitsToNatAux_bit n n (Nat.le_refl n)
          (fun j => x.val ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) i.val hi
      · simp only [hi, ↓reduceDIte]
        have hi_lt : i.val < n + 1 := i.isLt
        have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by omega)
        subst hin
        have hbit : ∀ j : Fin n,
            natToBits n (bitsToNatAux n n (Nat.le_refl n)
              (fun t => x.val ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)) j =
              x.val ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun j =>
          bitsToNatAux_bit n n (Nat.le_refl n)
            (fun t => x.val ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) j.val j.isLt
        have hxor1 : xorBits (natToBits n (bitsToNatAux n n (Nat.le_refl n)
            (fun t => x.val ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩))) =
            xorBitsAux n (n + 1) (Nat.le_succ n) x.val := by
          apply xorBitsAux_congr
          intro k hk
          exact hbit ⟨k, hk⟩
        rw [hxor1]
        have hx : xor (xorBitsAux n (n + 1) (Nat.le_succ n) x.val)
            (x.val ⟨n, Nat.lt_succ_self n⟩) = false := x.property
        exact ((xor_eq_false_iff _ _).mp hx).symm
    · intro y
      apply Fin.ext
      dsimp only [f, g]
      have hcongr : bitsToNatAux n n (Nat.le_refl n)
          (fun i : Fin n => if h : i.val < n then natToBits n y.val ⟨i.val, h⟩
            else xorBits (natToBits n y.val)) =
          bitsToNatAux n n (Nat.le_refl n) (natToBits n y.val) := by
        congr 1
        funext i
        simp [i.isLt]
      rw [hcongr, bitsToNatAux_natToBits n n (Nat.le_refl n) y.val]
      exact Nat.mod_eq_of_lt y.isLt

/-! ### Part 3: ABHN Bound for Normal Integral Components and Special Cases -/

private lemma part2_abhn_integral_bound (D : ABHNIntegralData) :
    IsFiniteBound D.BrO.G (realPlaceBound D.r1) := by
  obtain ⟨f, g, hgf, _⟩ := part1_evenBits_bijection D.r1
  have hf_inj : IsInjective f := by
    intro a b hab
    have := congrArg g hab
    rw [hgf, hgf] at this
    exact this
  let toEven : D.BrO.G → EvenBits D.r1 := fun x =>
    ⟨D.realInv (D.incl.toFun x), D.abhn_sum_zero x⟩
  have htoEven_inj : IsInjective toEven := by
    intro x y hxy
    have hval : D.realInv (D.incl.toFun x) = D.realInv (D.incl.toFun y) :=
      congrArg Subtype.val hxy
    exact D.incl_inj x y (D.abhn_unramified_inj x y hval)
  exact ⟨fun x => f (toEven x), isInjective_comp htoEven_inj hf_inj⟩

private lemma part3a_r1_one_trivial (D : ABHNIntegralData) (hr : D.r1 = 1) :
    ∀ x : D.BrO.G, x = D.BrO.zero := by
  obtain ⟨enc, henc⟩ := part2_abhn_integral_bound D
  intro x
  have hbound : realPlaceBound D.r1 = 1 := by
    dsimp only [realPlaceBound]
    rw [hr]
  apply henc x D.BrO.zero
  apply Fin.ext
  have hx : (enc x).val < 1 := hbound ▸ (enc x).isLt
  have hz : (enc D.BrO.zero).val < 1 := hbound ▸ (enc D.BrO.zero).isLt
  omega

private lemma part3b_r1_two_bound (D : ABHNIntegralData) (hr : D.r1 = 2) :
    IsFiniteBound D.BrO.G 2 := by
  have h := part2_abhn_integral_bound D
  have hbound : realPlaceBound D.r1 = 2 := by
    dsimp only [realPlaceBound]
    rw [hr]
  rw [hbound] at h
  exact h

/-! ### Part 4: Finite Products (Mixed-Radix Encoding) -/

private lemma finite_choice_prop {n : Nat} {P : Fin n → Type} {R : ∀ i, P i → Prop} :
    ∀ (k : Nat) (_ : k ≤ n),
      (∀ (i : Fin n), i.val < k → ∃ x : P i, R i x) →
      ∃ f : (i : Fin n) → i.val < k → P i, ∀ i hi, R i (f i hi)
  | 0, _, _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, hk, hall => by
      obtain ⟨f_prev, hf_prev⟩ := finite_choice_prop k (Nat.le_of_succ_le hk)
        (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      obtain ⟨xk, hxk⟩ := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
      refine ⟨fun i hi => if hlt : i.val < k then f_prev i hlt else
        cast (congrArg P (Fin.ext (by omega : k = i.val))) xk, ?_⟩
      intro i hi
      by_cases hlt : i.val < k
      · simp only [hlt, ↓reduceDIte]
        exact hf_prev i hlt
      · simp only [hlt, ↓reduceDIte]
        have heq : (⟨k, hk⟩ : Fin n) = i := Fin.ext (show k = i.val by omega)
        subst heq
        exact hxk

private lemma mixed_radix_lt {a b c d : Nat} (ha : a < c) (hb : b < d) :
    a * d + b < c * d := by
  have h1 : (a + 1) * d ≤ c * d := Nat.mul_le_mul_right d ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private lemma mixed_radix_inj {a₁ a₂ b₁ b₂ d : Nat}
    (hb₁ : b₁ < d) (hb₂ : b₂ < d) (heq : a₁ * d + b₁ = a₂ * d + b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_cases h1 : a₁ < a₂
    · have : (a₁ + 1) * d ≤ a₂ * d := Nat.mul_le_mul_right d h1
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · by_cases h2 : a₂ < a₁
      · have : (a₂ + 1) * d ≤ a₁ * d := Nat.mul_le_mul_right d h2
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · omega
  subst ha
  exact ⟨rfl, by omega⟩

private def mixEncAux {n : Nat} {α : Fin n → Type} {N : Fin n → Nat}
    (enc : ∀ i, α i → Fin (N i)) :
    ∀ (k : Nat) (hk : k ≤ n), (∀ i, α i) → Fin (prodFinAux k n hk N)
  | 0, _, _ => ⟨0, Nat.zero_lt_one⟩
  | k + 1, hk, x =>
      let prev := mixEncAux enc k (Nat.le_of_succ_le hk) x
      let cur := enc ⟨k, hk⟩ (x ⟨k, hk⟩)
      ⟨prev.val * N ⟨k, hk⟩ + cur.val, mixed_radix_lt prev.isLt cur.isLt⟩

private lemma mixEncAux_inj {n : Nat} {α : Fin n → Type} {N : Fin n → Nat}
    (enc : ∀ i, α i → Fin (N i)) (henc : ∀ i, IsInjective (enc i)) :
    ∀ (k : Nat) (hk : k ≤ n) (x y : ∀ i, α i),
      mixEncAux enc k hk x = mixEncAux enc k hk y →
      ∀ (i : Fin n), i.val < k → x i = y i
  | 0, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, x, y, hxy, i, hi => by
      have hval : (mixEncAux enc k (Nat.le_of_succ_le hk) x).val * N ⟨k, hk⟩ +
          (enc ⟨k, hk⟩ (x ⟨k, hk⟩)).val =
          (mixEncAux enc k (Nat.le_of_succ_le hk) y).val * N ⟨k, hk⟩ +
          (enc ⟨k, hk⟩ (y ⟨k, hk⟩)).val := congrArg Fin.val hxy
      obtain ⟨hprev, hcur⟩ := mixed_radix_inj
        (enc ⟨k, hk⟩ (x ⟨k, hk⟩)).isLt (enc ⟨k, hk⟩ (y ⟨k, hk⟩)).isLt hval
      by_cases hik : i.val < k
      · exact mixEncAux_inj enc henc k (Nat.le_of_succ_le hk) x y (Fin.ext hprev) i hik
      · have heq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
        subst heq
        exact henc ⟨k, hk⟩ (x ⟨k, hk⟩) (y ⟨k, hk⟩) (Fin.ext hcur)

private lemma isFiniteBound_pi {n : Nat} {α : Fin n → Type} {N : Fin n → Nat}
    (h : ∀ i, IsFiniteBound (α i) (N i)) :
    IsFiniteBound (∀ i, α i) (prodFin N) := by
  obtain ⟨enc', henc'⟩ := finite_choice_prop (P := fun i => α i → Fin (N i))
    (R := fun _ f => IsInjective f) n (Nat.le_refl n) (fun i _ => h i)
  let enc : ∀ i, α i → Fin (N i) := fun i => enc' i i.isLt
  have henc : ∀ i, IsInjective (enc i) := fun i => henc' i i.isLt
  refine ⟨mixEncAux enc n (Nat.le_refl n), ?_⟩
  intro x y hxy
  funext i
  exact mixEncAux_inj enc henc n (Nat.le_refl n) x y hxy i i.isLt

/-! ### Part 5: Constructive Pigeonhole Principle and Exact Sequence Finiteness -/

private lemma filter_length_add_not {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length
  | [] => rfl
  | a :: t => by
      have ih := filter_length_add_not p t
      cases hp : p a <;> simp [List.filter, hp] <;> omega

private lemma nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) :
    i = j := by
  induction l generalizing i j with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : a ∈ t := heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
        exact absurd hmem hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : a ∈ t := heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
        exact absurd hmem hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private lemma pigeonhole_general (M : Nat) :
    ∀ (N L : Nat), M * N + 1 ≤ L → ∀ (ψ : Fin L → Fin N),
      ∃ (k : Fin N) (idx : Fin (M + 1) → Fin L), IsInjective idx ∧ ∀ t, ψ (idx t) = k
  | 0, L, hL, ψ => by
      exact (ψ ⟨0, by omega⟩).elim0
  | N + 1, L, hL, ψ => by
      let all := List.finRange L
      let p : Fin L → Bool := fun i => decide ((ψ i).val = N)
      let hits := all.filter p
      let rest := all.filter (fun i => !(p i))
      have hnd_all : all.Nodup := List.nodup_finRange L
      have hlen_all : all.length = L := List.length_finRange
      have hsum : hits.length + rest.length = L :=
        (filter_length_add_not p all).trans hlen_all
      by_cases hhits : M + 1 ≤ hits.length
      · have hnd_hits : hits.Nodup := hnd_all.filter p
        refine ⟨⟨N, Nat.lt_succ_self N⟩,
          fun t => hits[t.val]'(Nat.lt_of_lt_of_le t.isLt hhits), ?_, ?_⟩
        · intro t₁ t₂ ht
          apply Fin.ext
          exact nodup_getElem_inj hnd_hits
            (Nat.lt_of_lt_of_le t₁.isLt hhits) (Nat.lt_of_lt_of_le t₂.isLt hhits) ht
        · intro t
          have hmem : hits[t.val]'(Nat.lt_of_lt_of_le t.isLt hhits) ∈ hits :=
            List.getElem_mem _
          have hp : p (hits[t.val]'(Nat.lt_of_lt_of_le t.isLt hhits)) = true :=
            (List.mem_filter.mp hmem).2
          apply Fin.ext
          exact of_decide_eq_true hp
      · have hrest : M * N + 1 ≤ rest.length := by
          have hmul : M * (N + 1) = M * N + M := Nat.mul_succ M N
          omega
        have hnd_rest : rest.Nodup := hnd_all.filter (fun i => !(p i))
        let ψ' : Fin rest.length → Fin N := fun u =>
          let i := rest[u.val]'u.isLt
          have hmem : i ∈ rest := List.getElem_mem u.isLt
          have hnp : (!p i) = true := (List.mem_filter.mp hmem).2
          have hne : (ψ i).val ≠ N := by
            intro heq
            have : p i = true := decide_eq_true heq
            rw [this] at hnp
            exact Bool.noConfusion hnp
          have hlt : (ψ i).val < N := by
            have := (ψ i).isLt
            omega
          ⟨(ψ i).val, hlt⟩
        obtain ⟨k', idx', hidx'_inj, hidx'_eq⟩ := pigeonhole_general M N rest.length hrest ψ'
        refine ⟨⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩,
          fun t => rest[(idx' t).val]'(idx' t).isLt, ?_, ?_⟩
        · intro t₁ t₂ ht
          have hval := nodup_getElem_inj hnd_rest (idx' t₁).isLt (idx' t₂).isLt ht
          exact hidx'_inj t₁ t₂ (Fin.ext hval)
        · intro t
          apply Fin.ext
          have hval : (ψ' (idx' t)).val = k'.val := congrArg Fin.val (hidx'_eq t)
          exact hval

private lemma exact_cardLe {A B C : AbGroup} {f : AbHom A B} {g : AbHom B C}
    (hex : IsExact f g) {M N : Nat}
    (hA : IsFiniteBound A.G M) (hC : IsFiniteBound C.G N) :
    CardLe B.G (M * N) := by
  obtain ⟨encA, hencA⟩ := hA
  obtain ⟨encC, hencC⟩ := hC
  intro φ
  obtain ⟨k, idx, hidx_inj, hidx_eq⟩ :=
    pigeonhole_general M N (M * N + 1) (Nat.le_refl _) (fun i => encC (g.toFun (φ i)))
  let b0 : B.G := φ (idx ⟨0, Nat.zero_lt_succ M⟩)
  have hker : ∀ t : Fin (M + 1), ∃ a : A.G, f.toFun a = B.add (φ (idx t)) (B.neg b0) := by
    intro t
    have hgeq : g.toFun (φ (idx t)) = g.toFun b0 := by
      apply hencC
      rw [hidx_eq t, hidx_eq ⟨0, Nat.zero_lt_succ M⟩]
    exact hex.2 _ (abHom_map_sub_eq_zero g hgeq)
  obtain ⟨aVec', haVec'⟩ := finite_choice_prop (P := fun _ : Fin (M + 1) => A.G)
    (R := fun t a => f.toFun a = B.add (φ (idx t)) (B.neg b0))
    (M + 1) (Nat.le_refl _) (fun t _ => hker t)
  let aVec : Fin (M + 1) → A.G := fun t => aVec' t t.isLt
  have haVec : ∀ t, f.toFun (aVec t) = B.add (φ (idx t)) (B.neg b0) :=
    fun t => haVec' t t.isLt
  have hlen : 1 * M + 1 ≤ M + 1 := by omega
  obtain ⟨_, jdx, hjdx_inj, hjdx_eq⟩ :=
    pigeonhole_general 1 M (M + 1) hlen (fun t => encA (aVec t))
  let t0 : Fin (M + 1) := jdx ⟨0, by omega⟩
  let t1 : Fin (M + 1) := jdx ⟨1, by omega⟩
  have ht_ne : t0 ≠ t1 := by
    intro h
    have := hjdx_inj ⟨0, by omega⟩ ⟨1, by omega⟩ h
    have hval : (0 : Nat) = 1 := congrArg Fin.val this
    omega
  have ha_eq : aVec t0 = aVec t1 := by
    apply hencA
    rw [hjdx_eq ⟨0, by omega⟩, hjdx_eq ⟨1, by omega⟩]
  have hsub_eq : B.add (φ (idx t0)) (B.neg b0) = B.add (φ (idx t1)) (B.neg b0) := by
    rw [← haVec t0, ← haVec t1, ha_eq]
  have hφ_eq : φ (idx t0) = φ (idx t1) := ab_add_right_cancel B hsub_eq
  refine ⟨idx t0, idx t1, ?_, hφ_eq⟩
  intro h
  exact ht_ne (hidx_inj t0 t1 h)

/-! ### Part 6: Grothendieck Remark 2.5(c) General 1-Dimensional Proper Z-Scheme -/

private lemma part4_grothendieck_remark_2_5_c (S : ProperOneDimZSchemeBrauerData) :
    CardLe S.BrX.G
      (prodFin S.stalkBound * prodFin (fun j => realPlaceBound (S.comp j).r1)) := by
  have hH1Q : IsFiniteBound S.H1Q.G (prodFin S.stalkBound) :=
    isFiniteBound_of_inj S.h1Decomp_inj (isFiniteBound_pi S.stalkFin)
  have hNorm : IsFiniteBound S.BrNorm.G (prodFin (fun j => realPlaceBound (S.comp j).r1)) :=
    isFiniteBound_of_inj S.normDecomp_inj
      (isFiniteBound_pi (fun j => part2_abhn_integral_bound (S.comp j)))
  have hRed : CardLe S.BrXred.G
      (prodFin S.stalkBound * prodFin (fun j => realPlaceBound (S.comp j).r1)) :=
    exact_cardLe S.norm_exact hH1Q hNorm
  exact cardLe_of_inj S.red_inj hRed

end OMA.S_mo_469423.Proof

theorem OMA.solution : type_of% @OMA.S_mo_469423.main := by
  exact ⟨OMA.S_mo_469423.Proof.part1_evenBits_bijection,
    OMA.S_mo_469423.Proof.part2_abhn_integral_bound,
    OMA.S_mo_469423.Proof.part3a_r1_one_trivial,
    OMA.S_mo_469423.Proof.part3b_r1_two_bound,
    OMA.S_mo_469423.Proof.part4_grothendieck_remark_2_5_c⟩
