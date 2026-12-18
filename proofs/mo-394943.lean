import OMAStatements.S_mo_394943

/-!
# Proof of MathOverflow 394943: Relation between Tor_{C*(BG; K)}(K, K) and K^G

Complete first-principles proof of `OMA.S_mo_394943.main`:
  - Section 1: Concrete primes (2, 3, 5) and concrete fields F_p (char p) and Q (char 0).
  - Section 2: Field algebra, finite sums/products, and universal injectivity of beta (Part 1).
  - Section 3: Iterated finite differences, Freshman's Dream in char p, and isomorphism
               beta : Tor^0_{C*(B(Z/p^n Z); K)}(K, K) -> K^{Z/p^n Z} (Part 2).
  - Section 4: Collapse to constants for G = Z/p^n Z when char(K) != p (Part 3).
  - Section 5: Constructive p-adic divisibility, exact image C_lc(Z_p, K), and
               non-surjectivity for G = Z_p in char p (Part 4).
-/

namespace OMA.S_mo_394943

/-! ### Section 1: Concrete Primes and Concrete Fields F_p and Q -/

private theorem prime_2 : IsPrime 2 := by
  refine ⟨by decide, fun a b hab => ?_⟩
  rcases hab with ⟨k, hk⟩
  by_cases ha : a % 2 = 0
  · left; exact ⟨a / 2, by omega⟩
  · right
    have ha1 : a % 2 = 1 := by omega
    have hb0 : b % 2 = 0 := by
      have h1 : (a * b) % 2 = 0 := by rw [hk, Nat.mul_mod_right]
      rw [Nat.mul_mod, ha1, Nat.one_mul, Nat.mod_mod] at h1
      exact h1
    exact ⟨b / 2, by omega⟩

private theorem prime_3 : IsPrime 3 := by
  refine ⟨by decide, fun a b hab => ?_⟩
  rcases hab with ⟨k, hk⟩
  have h1 : (a * b) % 3 = 0 := by rw [hk, Nat.mul_mod_right]
  rw [Nat.mul_mod] at h1
  have ha_lt : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb_lt : b % 3 < 3 := Nat.mod_lt b (by decide)
  by_cases ha : a % 3 = 0
  · left; exact ⟨a / 3, by omega⟩
  · right
    have hb0 : b % 3 = 0 := by
      have ha_c : a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hb_c : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases ha_c with h | h <;> rcases hb_c with h' | h' | h' <;> simp [h, h'] at h1 ⊢
    exact ⟨b / 3, by omega⟩

private theorem prime_5 : IsPrime 5 := by
  refine ⟨by decide, fun a b hab => ?_⟩
  rcases hab with ⟨k, hk⟩
  have h1 : (a * b) % 5 = 0 := by rw [hk, Nat.mul_mod_right]
  rw [Nat.mul_mod] at h1
  have ha_lt : a % 5 < 5 := Nat.mod_lt a (by decide)
  have hb_lt : b % 5 < 5 := Nat.mod_lt b (by decide)
  by_cases ha : a % 5 = 0
  · left; exact ⟨a / 5, by omega⟩
  · right
    have hb0 : b % 5 = 0 := by
      have ha_c : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
      have hb_c : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rcases ha_c with h | h | h | h <;>
      rcases hb_c with h' | h' | h' | h' | h' <;>
      simp [h, h'] at h1 ⊢
    exact ⟨b / 5, by omega⟩

private def findInvAux (p a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (a * k) % p = 1 then k else findInvAux p a k

private theorem findInvAux_spec (p a : Nat) :
    ∀ m, (∃ k, k < m ∧ (a * k) % p = 1) → (a * findInvAux p a m) % p = 1
  | 0, ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
  | m + 1, hex => by
    unfold findInvAux
    split
    · assumption
    · rename_i hne
      apply findInvAux_spec p a m
      rcases hex with ⟨k, hkm, hk⟩
      have hne_k : k ≠ m := fun h => hne (h ▸ hk)
      exact ⟨k, by omega, hk⟩

private theorem fin_inj_surj :
    ∀ (n : Nat) (f : Fin n → Fin n),
      (∀ i j, f i = f j → i = j) → ∀ y : Fin n, ∃ x : Fin n, f x = y
  | 0, _, _, y => Fin.elim0 y
  | n + 1, f, hinj, y => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hy : y = f last
    · exact ⟨last, hy.symm⟩
    · let g : Fin n → Fin n := fun i =>
        let fi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : fi.val < (f last).val then
          ⟨fi.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (f last).isLt)⟩
        else
          ⟨fi.val - 1, by
            have hne : fi ≠ f last := fun heq => by
              have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last heq
              have hv := congrArg Fin.val this
              dsimp only [last] at hv
              omega
            have hgt : (f last).val < fi.val := by
              have : fi.val ≠ (f last).val := fun hv => hne (Fin.ext hv)
              omega
            have := fi.isLt
            omega⟩
      have hg_inj : ∀ i j, g i = g j → i = j := by
        intro i j hij
        have hv := congrArg Fin.val hij
        dsimp only [g] at hv
        have hi_ne : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val := fun heq => by
          have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last (Fin.ext heq)
          have hval := congrArg Fin.val this
          dsimp only [last] at hval; omega
        have hj_ne : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val := fun heq => by
          have := hinj ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ last (Fin.ext heq)
          have hval := congrArg Fin.val this
          dsimp only [last] at hval; omega
        split at hv <;> split at hv <;> dsimp only at hv
        · have heq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Fin.ext hv)
          exact Fin.ext (congrArg (fun t : Fin (n + 1) => t.val) heq)
        · omega
        · omega
        · have hfeq : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by omega
          have heq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Fin.ext hfeq)
          exact Fin.ext (congrArg (fun t : Fin (n + 1) => t.val) heq)
      let y' : Fin n :=
        if hlt : y.val < (f last).val then
          ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (f last).isLt)⟩
        else
          ⟨y.val - 1, by
            have hne : y.val ≠ (f last).val := fun hv => hy (Fin.ext hv)
            have := y.isLt
            omega⟩
      rcases fin_inj_surj n g hg_inj y' with ⟨x, hx⟩
      refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ?_⟩
      have hv := congrArg Fin.val hx
      dsimp only [g, y'] at hv
      have hx_ne : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ (f last).val := fun heq => by
        have := hinj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last (Fin.ext heq)
        have hval := congrArg Fin.val this
        dsimp only [last] at hval; omega
      have hy_ne : y.val ≠ (f last).val := fun hv' => hy (Fin.ext hv')
      apply Fin.ext
      split at hv <;> split at hv <;> dsimp only at hv <;> omega

private theorem exists_inv_mod_prime (p : Nat) (hp : IsPrime p) (a : Nat)
    (ha0 : 0 < a) (hap : a < p) :
    ∃ k, k < p ∧ (a * k) % p = 1 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  let f : Fin p → Fin p := fun k => ⟨(a * k.val) % p, Nat.mod_lt _ hp0⟩
  have hinj : ∀ i j, f i = f j → i = j := by
    intro i j hij
    have hv : (a * i.val) % p = (a * j.val) % p := congrArg Fin.val hij
    apply Fin.ext
    cases Nat.le_total i.val j.val with
    | inl hle =>
      have hdvd : p ∣ a * (j.val - i.val) := by
        have hsub : a * (j.val - i.val) = a * j.val - a * i.val := Nat.mul_sub_left_distrib a j.val i.val
        have hle_m : a * i.val ≤ a * j.val := Nat.mul_le_mul_left a hle
        rw [hsub]
        have h1 := Nat.div_add_mod (a * i.val) p
        have h2 := Nat.div_add_mod (a * j.val) p
        exact ⟨a * j.val / p - a * i.val / p, by rw [Nat.mul_sub_left_distrib]; omega⟩
      rcases hp.2 a (j.val - i.val) hdvd with hpa | hpd
      · rcases hpa with ⟨q, hq⟩
        cases q with
        | zero => omega
        | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
          omega
      · rcases hpd with ⟨q, hq⟩
        cases q with
        | zero => omega
        | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
          have := j.isLt
          omega
    | inr hle =>
      have hdvd : p ∣ a * (i.val - j.val) := by
        have hsub : a * (i.val - j.val) = a * i.val - a * j.val := Nat.mul_sub_left_distrib a i.val j.val
        have hle_m : a * j.val ≤ a * i.val := Nat.mul_le_mul_left a hle
        rw [hsub]
        have h1 := Nat.div_add_mod (a * i.val) p
        have h2 := Nat.div_add_mod (a * j.val) p
        exact ⟨a * i.val / p - a * j.val / p, by rw [Nat.mul_sub_left_distrib]; omega⟩
      rcases hp.2 a (i.val - j.val) hdvd with hpa | hpd
      · rcases hpa with ⟨q, hq⟩
        cases q with
        | zero => omega
        | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
          omega
      · rcases hpd with ⟨q, hq⟩
        cases q with
        | zero => omega
        | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
          have := i.isLt
          omega
  rcases fin_inj_surj p f hinj ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1⟩ with ⟨k, hk⟩
  exact ⟨k.val, k.isLt, congrArg Fin.val hk⟩

private def fpField (p : Nat) (hp : IsPrime p) : FieldObj where
  K := Fin p
  zero := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1⟩
  one := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1⟩
  add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1)⟩
  neg := fun a => ⟨(p - a.val) % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1)⟩
  mul := fun a b => ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1)⟩
  inv := fun a => ⟨findInvAux p a.val p % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1)⟩
  zero_ne_one := fun h => by
    have hv := congrArg Fin.val h
    exact Nat.zero_ne_one hv
  add_assoc := by
    intro a b c; apply Fin.ext
    show ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := by
    intro a b; apply Fin.ext
    show (a.val + b.val) % p = (b.val + a.val) % p
    rw [Nat.add_comm]
  zero_add := by
    intro a; apply Fin.ext
    show (0 + a.val) % p = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_left_neg := by
    intro a; apply Fin.ext
    show ((p - a.val) % p + a.val) % p = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  mul_assoc := by
    intro a b c; apply Fin.ext
    show ((a.val * b.val) % p * c.val) % p = (a.val * ((b.val * c.val) % p)) % p
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm := by
    intro a b; apply Fin.ext
    show (a.val * b.val) % p = (b.val * a.val) % p
    rw [Nat.mul_comm]
  one_mul := by
    intro a; apply Fin.ext
    show (1 * a.val) % p = a.val
    rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  left_distrib := by
    intro a b c; apply Fin.ext
    show (a.val * ((b.val + c.val) % p)) % p = ((a.val * b.val) % p + (a.val * c.val) % p) % p
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]
  mul_inv_cancel := by
    intro a ha
    have ha0 : 0 < a.val := by
      cases h : a.val with
      | zero => exact absurd (Fin.ext h) ha
      | succ _ => exact Nat.succ_pos _
    apply Fin.ext
    show (a.val * (findInvAux p a.val p % p)) % p = 1
    rw [Nat.mul_mod_mod]
    exact findInvAux_spec p a.val p (exists_inv_mod_prime p hp a.val ha0 a.isLt)

private theorem fpField_natCast_val (p : Nat) (hp : IsPrime p) (k : Nat) :
    (fieldNatCast (fpField p hp) k).val = k % p := by
  induction k with
  | zero => show 0 = 0 % p; simp
  | succ k ih =>
    show ((fieldNatCast (fpField p hp) k).val + 1) % p = (k + 1) % p
    rw [ih, Nat.mod_add_mod]

private theorem fpField_char (p : Nat) (hp : IsPrime p) :
    fieldNatCast (fpField p hp) p = (fpField p hp).zero := by
  apply Fin.ext
  rw [fpField_natCast_val, Nat.mod_self]
  rfl

/-- Constructive rational numbers Q (for characteristic 0 witness). -/
private structure RatRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

private def ratRel (x y : RatRaw) : Prop :=
  x.num * Int.ofNat y.den = y.num * Int.ofNat x.den

private def ratSetoid : Setoid RatRaw where
  r := ratRel
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {x y z} hxy hyz => by
      unfold ratRel at hxy hyz ⊢
      have hden : Int.ofNat y.den ≠ 0 := by
        intro h0
        have : y.den = 0 := Int.ofNat.inj h0
        have := y.den_pos; omega
      have h1 : x.num * Int.ofNat z.den * Int.ofNat y.den =
                z.num * Int.ofNat x.den * Int.ofNat y.den := by
        calc x.num * Int.ofNat z.den * Int.ofNat y.den
            = (x.num * Int.ofNat y.den) * Int.ofNat z.den := by
                rw [Int.mul_assoc, Int.mul_comm (Int.ofNat z.den), ← Int.mul_assoc]
          _ = (y.num * Int.ofNat x.den) * Int.ofNat z.den := by rw [hxy]
          _ = (y.num * Int.ofNat z.den) * Int.ofNat x.den := by
                rw [Int.mul_assoc, Int.mul_comm (Int.ofNat x.den), ← Int.mul_assoc]
          _ = (z.num * Int.ofNat y.den) * Int.ofNat x.den := by rw [hyz]
          _ = z.num * Int.ofNat x.den * Int.ofNat y.den := by
                rw [Int.mul_assoc, Int.mul_comm (Int.ofNat y.den), ← Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_right hden h1
  }

private def QVal : Type := Quotient ratSetoid

private def ratAdd (x y : RatRaw) : RatRaw :=
  ⟨x.num * Int.ofNat y.den + y.num * Int.ofNat x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

private def ratNeg (x : RatRaw) : RatRaw :=
  ⟨-x.num, x.den, x.den_pos⟩

private def ratMul (x y : RatRaw) : RatRaw :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

private def ratInv (x : RatRaw) : RatRaw :=
  if h : x.num = 0 then ⟨0, 1, Nat.zero_lt_one⟩
  else if x.num < 0 then ⟨-(Int.ofNat x.den), x.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨Int.ofNat x.den, x.num.natAbs, Int.natAbs_pos.mpr h⟩

private theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem rat_inv_mul_eq (x : RatRaw) (hx : x.num ≠ 0) :
    ratRel (ratMul x (ratInv x)) ⟨1, 1, Nat.zero_lt_one⟩ := by
  unfold ratRel ratMul ratInv
  simp only [hx, ↓reduceDIte]
  split
  · rename_i hneg
    change (x.num * -(Int.ofNat x.den)) * 1 = 1 * Int.ofNat (x.den * x.num.natAbs)
    rw [int_ofNat_mul, Int.mul_one, Int.one_mul, Int.mul_neg, ← Int.neg_mul]
    cases hx' : x.num with
    | ofNat k => rw [hx'] at hneg; exact absurd hneg (by intro hlt; exact absurd hlt (Int.not_lt.mpr (Int.natCast_nonneg k)))
    | negSucc k =>
      change (-(Int.negSucc k)) * Int.ofNat x.den = Int.ofNat x.den * Int.ofNat (k + 1)
      have hns : -(Int.negSucc k) = Int.ofNat (k + 1) := rfl
      rw [hns, Int.mul_comm]
  · rename_i hnn
    change (x.num * Int.ofNat x.den) * 1 = 1 * Int.ofNat (x.den * x.num.natAbs)
    rw [int_ofNat_mul, Int.mul_one, Int.one_mul]
    cases hx' : x.num with
    | ofNat k =>
      change Int.ofNat k * Int.ofNat x.den = Int.ofNat x.den * Int.ofNat k
      rw [Int.mul_comm]
    | negSucc k => rw [hx'] at hnn; exact absurd (Int.negSucc_lt_zero k) hnn

private def qField : FieldObj where
  K := QVal
  zero := Quotient.mk ratSetoid ⟨0, 1, Nat.zero_lt_one⟩
  one := Quotient.mk ratSetoid ⟨1, 1, Nat.zero_lt_one⟩
  add := Quotient.lift₂ (fun x y => Quotient.mk ratSetoid (ratAdd x y)) fun a b c d hac hbd => by
    apply Quotient.sound
    change a.num * Int.ofNat c.den = c.num * Int.ofNat a.den at hac
    change b.num * Int.ofNat d.den = d.num * Int.ofNat b.den at hbd
    change (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (c.den * d.den) =
      (c.num * Int.ofNat d.den + d.num * Int.ofNat c.den) * Int.ofNat (a.den * b.den)
    rw [int_ofNat_mul, int_ofNat_mul, Int.add_mul, Int.add_mul]
    have h1 : a.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den) =
              c.num * Int.ofNat d.den * (Int.ofNat a.den * Int.ofNat b.den) := by
      calc a.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den)
          = (a.num * Int.ofNat c.den) * (Int.ofNat b.den * Int.ofNat d.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat b.den),
                  Int.mul_comm (Int.ofNat b.den) (Int.ofNat c.den),
                  Int.mul_assoc (Int.ofNat c.den), ← Int.mul_assoc]
        _ = (c.num * Int.ofNat a.den) * (Int.ofNat b.den * Int.ofNat d.den) := by rw [hac]
        _ = c.num * Int.ofNat d.den * (Int.ofNat a.den * Int.ofNat b.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat a.den),
                  Int.mul_assoc (Int.ofNat a.den), Int.mul_comm (Int.ofNat b.den) (Int.ofNat d.den),
                  ← Int.mul_assoc (Int.ofNat a.den), Int.mul_comm (Int.ofNat a.den) (Int.ofNat d.den),
                  Int.mul_assoc (Int.ofNat d.den), ← Int.mul_assoc]
    have h2 : b.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat d.den) =
              d.num * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat b.den) := by
      calc b.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat d.den)
          = (b.num * Int.ofNat d.den) * (Int.ofNat a.den * Int.ofNat c.den) := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den) (Int.ofNat d.den),
                  ← Int.mul_assoc (Int.ofNat a.den), Int.mul_comm (Int.ofNat a.den) (Int.ofNat d.den),
                  Int.mul_assoc (Int.ofNat d.den), ← Int.mul_assoc]
        _ = (d.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den) := by rw [hbd]
        _ = d.num * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat b.den) := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den),
                  ← Int.mul_assoc (Int.ofNat b.den), Int.mul_comm (Int.ofNat b.den) (Int.ofNat c.den),
                  Int.mul_assoc (Int.ofNat c.den), Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den),
                  ← Int.mul_assoc]
    rw [h1, h2]
  neg := Quotient.lift (fun x => Quotient.mk ratSetoid (ratNeg x)) fun a b hab => by
    apply Quotient.sound
    change a.num * Int.ofNat b.den = b.num * Int.ofNat a.den at hab
    change (-a.num) * Int.ofNat b.den = (-b.num) * Int.ofNat a.den
    rw [Int.neg_mul, Int.neg_mul, hab]
  mul := Quotient.lift₂ (fun x y => Quotient.mk ratSetoid (ratMul x y)) fun a b c d hac hbd => by
    apply Quotient.sound
    change a.num * Int.ofNat c.den = c.num * Int.ofNat a.den at hac
    change b.num * Int.ofNat d.den = d.num * Int.ofNat b.den at hbd
    change (a.num * b.num) * Int.ofNat (c.den * d.den) = (c.num * d.num) * Int.ofNat (a.den * b.den)
    rw [int_ofNat_mul, int_ofNat_mul]
    calc a.num * b.num * (Int.ofNat c.den * Int.ofNat d.den)
        = (a.num * Int.ofNat c.den) * (b.num * Int.ofNat d.den) := by
            rw [Int.mul_assoc, ← Int.mul_assoc b.num, Int.mul_comm b.num (Int.ofNat c.den),
                Int.mul_assoc (Int.ofNat c.den), ← Int.mul_assoc]
      _ = (c.num * Int.ofNat a.den) * (d.num * Int.ofNat b.den) := by rw [hac, hbd]
      _ = c.num * d.num * (Int.ofNat a.den * Int.ofNat b.den) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat a.den),
                Int.mul_comm (Int.ofNat a.den) d.num, Int.mul_assoc d.num, ← Int.mul_assoc]
  inv := Quotient.lift (fun x => Quotient.mk ratSetoid (ratInv x)) fun a b hab => by
    apply Quotient.sound
    by_cases ha : a.num = 0
    · have hb : b.num = 0 := by
        change a.num * Int.ofNat b.den = b.num * Int.ofNat a.den at hab
        rw [ha, Int.zero_mul] at hab
        rcases Int.mul_eq_zero.mp hab.symm with h | h
        · exact h
        · have : a.den = 0 := Int.ofNat.inj h
          have := a.den_pos; omega
      unfold ratInv; simp only [ha, hb, ↓reduceDIte]; exact ratSetoid.iseqv.refl _
    · have hb : b.num ≠ 0 := fun hb0 => by
        change a.num * Int.ofNat b.den = b.num * Int.ofNat a.den at hab
        rw [hb0, Int.zero_mul] at hab
        rcases Int.mul_eq_zero.mp hab with h | h
        · exact ha h
        · have : b.den = 0 := Int.ofNat.inj h
          have := b.den_pos; omega
      have h1 := rat_inv_mul_eq a ha
      have h2 := rat_inv_mul_eq b hb
      change a.num * Int.ofNat b.den = b.num * Int.ofNat a.den at hab
      unfold ratRel ratMul at h1 h2
      change (ratInv a).num * Int.ofNat (ratInv b).den = (ratInv b).num * Int.ofNat (ratInv a).den
      have han : a.num ≠ 0 := ha
      have hbn : b.num ≠ 0 := hb
      have h_eq : (ratInv a).num * Int.ofNat (ratInv b).den * (a.num * b.num) =
                  (ratInv b).num * Int.ofNat (ratInv a).den * (a.num * b.num) := by
        have h1' : a.num * (ratInv a).num = Int.ofNat a.den * Int.ofNat (ratInv a).den := by
          simpa [int_ofNat_mul, Int.mul_one, Int.one_mul] using h1
        have h2' : b.num * (ratInv b).num = Int.ofNat b.den * Int.ofNat (ratInv b).den := by
          simpa [int_ofNat_mul, Int.mul_one, Int.one_mul] using h2
        calc (ratInv a).num * Int.ofNat (ratInv b).den * (a.num * b.num)
            = (a.num * (ratInv a).num) * (b.num * Int.ofNat (ratInv b).den) := by
                rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (ratInv b).den) (a.num * b.num),
                    ← Int.mul_assoc (ratInv a).num, ← Int.mul_assoc (ratInv a).num a.num,
                    Int.mul_comm (ratInv a).num a.num, Int.mul_assoc (a.num * (ratInv a).num)]
          _ = (Int.ofNat a.den * Int.ofNat (ratInv a).den) * (b.num * Int.ofNat (ratInv b).den) := by
                rw [h1']
          _ = (b.num * Int.ofNat a.den) * (Int.ofNat (ratInv a).den * Int.ofNat (ratInv b).den) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat (ratInv a).den),
                    Int.mul_comm (Int.ofNat (ratInv a).den) b.num, Int.mul_assoc b.num,
                    ← Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) b.num]
          _ = (a.num * Int.ofNat b.den) * (Int.ofNat (ratInv a).den * Int.ofNat (ratInv b).den) := by
                rw [← hab]
          _ = (Int.ofNat b.den * Int.ofNat (ratInv b).den) * (a.num * Int.ofNat (ratInv a).den) := by
                rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (ratInv a).den) (Int.ofNat (ratInv b).den),
                    ← Int.mul_assoc (Int.ofNat b.den),
                    ← Int.mul_assoc a.num, Int.mul_comm a.num (Int.ofNat b.den * Int.ofNat (ratInv b).den),
                    Int.mul_assoc (Int.ofNat b.den * Int.ofNat (ratInv b).den)]
          _ = (b.num * (ratInv b).num) * (a.num * Int.ofNat (ratInv a).den) := by rw [← h2']
          _ = (ratInv b).num * Int.ofNat (ratInv a).den * (a.num * b.num) := by
                rw [Int.mul_comm b.num (ratInv b).num, Int.mul_assoc (ratInv b).num,
                    Int.mul_comm b.num (a.num * Int.ofNat (ratInv a).den),
                    Int.mul_comm a.num (Int.ofNat (ratInv a).den),
                    Int.mul_assoc (Int.ofNat (ratInv a).den), ← Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero han hbn) h_eq
  zero_ne_one := fun h => by
    have h' : (0 : Int) * Int.ofNat 1 = 1 * Int.ofNat 1 := Quotient.exact h
    exact absurd h' (by decide)
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    change ((x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) * Int.ofNat z.den +
            z.num * Int.ofNat (x.den * y.den)) * Int.ofNat (x.den * (y.den * z.den)) =
           (x.num * Int.ofNat (y.den * z.den) +
            (y.num * Int.ofNat z.den + z.num * Int.ofNat y.den) * Int.ofNat x.den) * Int.ofNat (x.den * y.den * z.den)
    rw [← Nat.mul_assoc x.den y.den z.den]
    congr 1
    simp only [int_ofNat_mul]
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · exact Int.mul_assoc _ _ _
    · congr 1
      · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (Int.ofNat x.den) (Int.ofNat z.den)]
      · rw [Int.mul_comm (Int.ofNat x.den) (Int.ofNat y.den), ← Int.mul_assoc]
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    change (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) * Int.ofNat (y.den * x.den) =
           (y.num * Int.ofNat x.den + x.num * Int.ofNat y.den) * Int.ofNat (x.den * y.den)
    rw [Int.add_comm (x.num * Int.ofNat y.den), Nat.mul_comm y.den x.den]
  zero_add := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    change (0 * Int.ofNat x.den + x.num * 1) * Int.ofNat x.den = x.num * Int.ofNat (1 * x.den)
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
  add_left_neg := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    change ((-x.num) * Int.ofNat x.den + x.num * Int.ofNat x.den) * Int.ofNat 1 = 0 * Int.ofNat (x.den * x.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    change (x.num * y.num * z.num) * Int.ofNat (x.den * (y.den * z.den)) =
           (x.num * (y.num * z.num)) * Int.ofNat (x.den * y.den * z.den)
    rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc x.den y.den z.den]
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    change (x.num * y.num) * Int.ofNat (y.den * x.den) = (y.num * x.num) * Int.ofNat (x.den * y.den)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den]
  one_mul := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    change (1 * x.num) * Int.ofNat x.den = x.num * Int.ofNat (1 * x.den)
    rw [Int.one_mul, Nat.one_mul]
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    change (x.num * (y.num * Int.ofNat z.den + z.num * Int.ofNat y.den)) * Int.ofNat (x.den * y.den * (x.den * z.den)) =
           (x.num * y.num * Int.ofNat (x.den * z.den) + x.num * z.num * Int.ofNat (x.den * y.den)) *
           Int.ofNat (x.den * (y.den * z.den))
    simp only [int_ofNat_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1
    · have hA : x.num * (y.num * Int.ofNat z.den) = x.num * y.num * Int.ofNat z.den := (Int.mul_assoc _ _ _).symm
      rw [hA, Int.mul_assoc (x.num * y.num), Int.mul_assoc (x.num * y.num)]
      congr 1
      have hlem : ∀ a b c : Int, c * (a * b * (a * c)) = (a * c) * (a * (b * c)) := fun a b c => by
        calc c * (a * b * (a * c))
            = c * ((a * c) * (a * b)) := by rw [Int.mul_comm (a * b) (a * c)]
          _ = (c * (a * c)) * (a * b) := (Int.mul_assoc _ _ _).symm
          _ = ((a * c) * c) * (a * b) := by rw [Int.mul_comm c (a * c)]
          _ = (a * c) * (c * (a * b)) := Int.mul_assoc _ _ _
          _ = (a * c) * (a * b * c) := by rw [Int.mul_comm c (a * b)]
          _ = (a * c) * (a * (b * c)) := by rw [Int.mul_assoc a b c]
      exact hlem (Int.ofNat x.den) (Int.ofNat y.den) (Int.ofNat z.den)
    · have hA : x.num * (z.num * Int.ofNat y.den) = x.num * z.num * Int.ofNat y.den := (Int.mul_assoc _ _ _).symm
      rw [hA, Int.mul_assoc (x.num * z.num), Int.mul_assoc (x.num * z.num)]
      congr 1
      have hlem : ∀ a b c : Int, b * (a * b * (a * c)) = (a * b) * (a * (b * c)) := fun a b c => by
        calc b * (a * b * (a * c))
            = (b * (a * b)) * (a * c) := (Int.mul_assoc _ _ _).symm
          _ = ((a * b) * b) * (a * c) := by rw [Int.mul_comm b (a * b)]
          _ = (a * b) * (b * (a * c)) := Int.mul_assoc _ _ _
          _ = (a * b) * (a * (b * c)) := by rw [← Int.mul_assoc b a c, Int.mul_comm b a, Int.mul_assoc a b c]
      exact hlem (Int.ofNat x.den) (Int.ofNat y.den) (Int.ofNat z.den)
  mul_inv_cancel := fun a ha => Quotient.inductionOn a (fun x hx => by
    apply Quotient.sound
    have hxn : x.num ≠ 0 := fun h0 => hx (Quotient.sound (by
      change x.num * 1 = 0 * Int.ofNat x.den; rw [h0, Int.zero_mul, Int.zero_mul]))
    exact rat_inv_mul_eq x hxn) ha

private theorem qField_natCast (k : Nat) :
    fieldNatCast qField k = Quotient.mk ratSetoid ⟨Int.ofNat k, 1, Nat.zero_lt_one⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show qField.add (fieldNatCast qField k) qField.one = _
    rw [ih]
    apply Quotient.sound
    change (Int.ofNat k * 1 + 1 * 1) * 1 = Int.ofNat (k + 1) * 1
    rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
    rfl

private theorem qField_char_zero (p : Nat) (hp : 2 ≤ p) :
    fieldNatCast qField p ≠ qField.zero := by
  intro h
  rw [qField_natCast] at h
  have h' : Int.ofNat p * 1 = 0 * 1 := Quotient.exact h
  rw [Int.mul_one, Int.zero_mul] at h'
  have : p = 0 := Int.ofNat.inj h'
  omega

/-! ### Section 2: Field Algebra, Finite Sums/Products, and Universal Injectivity (Part 1) -/

private theorem field_add_zero (F : FieldObj) (a : F.K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem field_add_right_neg (F : FieldObj) (a : F.K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem field_add_left_cancel (F : FieldObj) {a b c : F.K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem field_neg_zero (F : FieldObj) : F.neg F.zero = F.zero := by
  apply field_add_left_cancel F (a := F.zero)
  rw [field_add_right_neg, F.zero_add]

private theorem field_neg_neg (F : FieldObj) (a : F.K) : F.neg (F.neg a) = a := by
  apply field_add_left_cancel F (a := F.neg a)
  rw [field_add_right_neg, F.add_left_neg]

private theorem field_neg_add (F : FieldObj) (a b : F.K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply field_add_left_cancel F (a := F.add a b)
  rw [field_add_right_neg, F.add_assoc, ← F.add_assoc b (F.neg a), F.add_comm b (F.neg a),
      F.add_assoc (F.neg a), field_add_right_neg, field_add_zero, field_add_right_neg]

private theorem field_mul_one (F : FieldObj) (a : F.K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem field_right_distrib (F : FieldObj) (a b c : F.K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem field_mul_zero (F : FieldObj) (a : F.K) : F.mul a F.zero = F.zero := by
  apply field_add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, field_add_zero]

private theorem field_zero_mul (F : FieldObj) (a : F.K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, field_mul_zero]

private theorem field_sub_self (F : FieldObj) (a : F.K) : fieldSub F a a = F.zero :=
  field_add_right_neg F a

private theorem field_sub_zero (F : FieldObj) (a : F.K) : fieldSub F a F.zero = a := by
  unfold fieldSub; rw [field_neg_zero, field_add_zero]

private theorem field_sub_add_cancel (F : FieldObj) (a b : F.K) :
    F.add (fieldSub F a b) b = a := by
  unfold fieldSub; rw [F.add_assoc, F.add_left_neg, field_add_zero]

private theorem field_eq_of_sub_eq_zero (F : FieldObj) {a b : F.K}
    (h : fieldSub F a b = F.zero) : a = b := by
  have h1 := congrArg (fun t => F.add t b) h
  rw [field_sub_add_cancel, F.zero_add] at h1
  exact h1

private theorem field_mul_eq_zero (F : FieldObj) {a b : F.K}
    (h : F.mul a b = F.zero) (ha : a ≠ F.zero) : b = F.zero := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, field_mul_zero] at h1
  exact h1

private theorem field_natCast_add (F : FieldObj) (a b : Nat) :
    fieldNatCast F (a + b) = F.add (fieldNatCast F a) (fieldNatCast F b) := by
  induction b with
  | zero => rw [Nat.add_zero]; exact (field_add_zero F _).symm
  | succ b ih =>
    show F.add (fieldNatCast F (a + b)) F.one = F.add (fieldNatCast F a) (F.add (fieldNatCast F b) F.one)
    rw [ih, F.add_assoc]

private theorem field_natCast_mul (F : FieldObj) (a b : Nat) :
    fieldNatCast F (a * b) = F.mul (fieldNatCast F a) (fieldNatCast F b) := by
  induction b with
  | zero => rw [Nat.mul_zero]; exact (field_mul_zero F _).symm
  | succ b ih =>
    rw [Nat.mul_succ, field_natCast_add, ih]
    show F.add (F.mul (fieldNatCast F a) (fieldNatCast F b)) (fieldNatCast F a) =
         F.mul (fieldNatCast F a) (F.add (fieldNatCast F b) F.one)
    rw [F.left_distrib, field_mul_one]

private theorem field_natCast_pow_ne_zero (F : FieldObj) {p : Nat}
    (hp : fieldNatCast F p ≠ F.zero) : ∀ n : Nat, fieldNatCast F (p ^ n) ≠ F.zero
  | 0 => by
    show F.add F.zero F.one ≠ F.zero
    rw [F.zero_add]
    exact fun h => F.zero_ne_one h.symm
  | n + 1 => by
    rw [Nat.pow_succ, field_natCast_mul]
    intro h
    exact field_natCast_pow_ne_zero F hp n (field_mul_eq_zero F (by rw [F.mul_comm]; exact h) hp)

private theorem fieldSum_zero (F : FieldObj) :
    ∀ (n : Nat) (f : Fin n → F.K), (∀ i, f i = F.zero) → fieldSum F n f = F.zero
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    show F.add (fieldSum F n _) (f ⟨n, Nat.lt_succ_self n⟩) = F.zero
    rw [fieldSum_zero F n _ (fun i => hf _), hf _, F.zero_add]

private theorem fieldProd_eq_zero_of_factor_zero (F : FieldObj) :
    ∀ (n : Nat) (f : Fin n → F.K) (j : Fin n), f j = F.zero → fieldProd F n f = F.zero
  | 0, _, j, _ => Fin.elim0 j
  | n + 1, f, j, hj => by
    show F.mul (fieldProd F n _) (f ⟨n, Nat.lt_succ_self n⟩) = F.zero
    by_cases hjn : j.val = n
    · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hjn
      rw [← hjeq, hj, field_mul_zero]
    · have hlt : j.val < n := by omega
      rw [fieldProd_eq_zero_of_factor_zero F n _ ⟨j.val, hlt⟩ hj, field_zero_mul]

private theorem finite_rank_vanish_at_one {G : GroupObj} {F : FieldObj} {m : Nat}
    {f : (Fin m → G.G) → F.K} (hfr : IsFiniteRankTensor G F m f)
    (v : Fin m → G.G) (j : Fin m) (hj : v j = G.one) : f v = F.zero := by
  rcases hfr with ⟨r, c, factors, hnorm, heq⟩
  rw [heq]
  apply fieldSum_zero F r
  intro i
  rw [fieldProd_eq_zero_of_factor_zero F m (fun k => factors i k (v k)) j (by rw [hj, hnorm]),
      field_mul_zero]

private theorem part1_beta_injective (G : GroupObj) (F : FieldObj) (z1 z2 : BarZero G F)
    (h1 : IsBarZeroCocycle z1) (h2 : IsBarZeroCocycle z2)
    (hbeta : ∀ g : G.G, betaMap z1 g = betaMap z2 g) :
    ∀ (m : Nat) (v : Fin m → G.G), z1.coords m v = z2.coords m v := by
  have h0 : z1.coords 0 Fin.elim0 = z2.coords 0 Fin.elim0 := by
    have hb := hbeta G.one
    unfold betaMap at hb
    rw [finite_rank_vanish_at_one (z1.finite_rank 1) (fun _ => G.one) ⟨0, Nat.zero_lt_one⟩ rfl,
        finite_rank_vanish_at_one (z2.finite_rank 1) (fun _ => G.one) ⟨0, Nat.zero_lt_one⟩ rfl,
        field_add_zero, field_add_zero] at hb
    exact hb
  have h1_eq : ∀ g : G.G, z1.coords 1 (fun _ => g) = z2.coords 1 (fun _ => g) := by
    intro g
    have hb := hbeta g
    unfold betaMap at hb
    rw [h0] at hb
    exact field_add_left_cancel F hb
  intro m
  induction m with
  | zero =>
    intro v
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hv]; exact h0
  | succ m ih =>
    cases m with
    | zero =>
      intro v
      have hv : v = fun _ => v ⟨0, Nat.zero_lt_one⟩ := funext fun i => by
        have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        rw [this]
      rw [hv]; exact h1_eq (v ⟨0, Nat.zero_lt_one⟩)
    | succ m' =>
      intro v
      let j0 : Fin (m' + 1) := ⟨0, Nat.succ_pos m'⟩
      let v' : Fin (m' + 1) → G.G := fun i =>
        if i.val = 0 then G.one else v ⟨i.val + 1, by omega⟩
      have hsplit : tupleSplit v' j0 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) = v := by
        funext i
        unfold tupleSplit
        dsimp only [j0]
        simp only [Nat.not_lt_zero, ↓reduceDIte]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]
          apply congrArg v; exact Fin.ext hi0.symm
        · by_cases hi1 : i.val = 1
          · simp only [hi1, ↓reduceIte]
            apply congrArg v; exact Fin.ext hi1.symm
          · simp only [hi0, hi1, ↓reduceIte]
            dsimp only [v']
            have hne : i.val - 1 ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            apply congrArg v; apply Fin.ext; show i.val - 1 + 1 = i.val; omega
      rw [← hsplit, h1 (m' + 1) j0 v' (v ⟨0, by omega⟩) (v ⟨1, by omega⟩),
          h2 (m' + 1) j0 v' (v ⟨0, by omega⟩) (v ⟨1, by omega⟩),
          ih, ih, ih]

/-! ### Section 3: Finite p-group Z/p^n Z in Characteristic p (Part 2) -/

private theorem field_sub_add_sub (F : FieldObj) (a b c d : F.K) :
    fieldSub F (fieldSub F a b) (fieldSub F c d) =
      fieldSub F (fieldSub F a c) (fieldSub F b d) := by
  unfold fieldSub
  rw [field_neg_add, field_neg_neg, field_neg_add, field_neg_neg,
      F.add_assoc, ← F.add_assoc (F.neg b), F.add_comm (F.neg b) (F.neg c),
      F.add_assoc (F.neg c), ← F.add_assoc]

private theorem field_add_sub_add (F : FieldObj) (a b c d : F.K) :
    fieldSub F (F.add a b) (F.add c d) = F.add (fieldSub F a c) (fieldSub F b d) := by
  unfold fieldSub
  rw [field_neg_add, F.add_assoc, ← F.add_assoc b (F.neg c), F.add_comm b (F.neg c),
      F.add_assoc (F.neg c), ← F.add_assoc]

private theorem fieldSum_congr (F : FieldObj) {n : Nat} {f g : Fin n → F.K}
    (h : ∀ i, f i = g i) : fieldSum F n f = fieldSum F n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show F.add (fieldSum F n _) (f ⟨n, Nat.lt_succ_self n⟩) =
         F.add (fieldSum F n _) (g ⟨n, Nat.lt_succ_self n⟩)
    rw [ih (fun i => h _), h]

private theorem fieldSum_sub (F : FieldObj) :
    ∀ (n : Nat) (f g : Fin n → F.K),
      fieldSum F n (fun i => fieldSub F (f i) (g i)) = fieldSub F (fieldSum F n f) (fieldSum F n g)
  | 0, _, _ => (field_sub_self F F.zero).symm
  | n + 1, f, g => by
    show F.add (fieldSum F n (fun i => fieldSub F (f _) (g _))) (fieldSub F (f _) (g _)) =
         fieldSub F (F.add (fieldSum F n _) (f _)) (F.add (fieldSum F n _) (g _))
    rw [fieldSum_sub F n _ _, field_add_sub_add]

private theorem fieldSum_mul_left (F : FieldObj) (c : F.K) :
    ∀ (n : Nat) (f : Fin n → F.K),
      fieldSum F n (fun i => F.mul c (f i)) = F.mul c (fieldSum F n f)
  | 0, _ => (field_mul_zero F c).symm
  | n + 1, f => by
    show F.add (fieldSum F n (fun i => F.mul c (f _))) (F.mul c (f _)) =
         F.mul c (F.add (fieldSum F n _) (f _))
    rw [fieldSum_mul_left F c n _, F.left_distrib]

private theorem fieldSum_single (F : FieldObj) :
    ∀ (n : Nat) (j : Fin n) (f : Fin n → F.K),
      (∀ i, i ≠ j → f i = F.zero) → fieldSum F n f = f j
  | 0, j, _, _ => Fin.elim0 j
  | n + 1, j, f, h => by
    show F.add (fieldSum F n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
               (f ⟨n, Nat.lt_succ_self n⟩) = f j
    by_cases hjn : j.val = n
    · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hjn
      have h0 : fieldSum F n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = F.zero := by
        apply fieldSum_zero F n
        intro i
        apply h
        intro heq
        have hval : i.val = j.val := congrArg Fin.val heq
        have hi_lt := i.isLt
        omega
      rw [h0, F.zero_add, hjeq]
    · have hlt : j.val < n := by omega
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = F.zero :=
        h ⟨n, Nat.lt_succ_self n⟩ (fun heq => hjn (congrArg Fin.val heq).symm)
      rw [hlast, field_add_zero]
      exact fieldSum_single F n ⟨j.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => h _ (fun heq => hi (Fin.ext (show i.val = j.val from congrArg Fin.val heq))))

/-- Finite difference operator Delta_g(psi)(x) = psi(x * g) - psi(x). -/
private def diffOp (G : GroupObj) (F : FieldObj) (g : G.G) (ψ : G.G → F.K) (x : G.G) : F.K :=
  fieldSub F (ψ (G.mul x g)) (ψ x)

/-- Iterated finite difference multiDiff m (g_1, ..., g_m) psi = Delta_{g_1} ... Delta_{g_m} psi. -/
private def multiDiff (G : GroupObj) (F : FieldObj) :
    (m : Nat) → (Fin m → G.G) → (G.G → F.K) → (G.G → F.K)
  | 0, _, ψ => ψ
  | m + 1, v, ψ =>
    diffOp G F (v ⟨0, Nat.succ_pos m⟩)
      (multiDiff G F m (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ)

private theorem diffOp_one (G : GroupObj) (F : FieldObj) (ψ : G.G → F.K) (x : G.G) :
    diffOp G F G.one ψ x = F.zero := by
  unfold diffOp
  rw [G.mul_one, field_sub_self]

private theorem diffOp_zero_fn (G : GroupObj) (F : FieldObj) (g : G.G) (x : G.G) :
    diffOp G F g (fun _ => F.zero) x = F.zero := by
  unfold diffOp
  exact field_sub_self F F.zero

private theorem diffOp_sub (G : GroupObj) (F : FieldObj) (g : G.G)
    (ψ1 ψ2 : G.G → F.K) (x : G.G) :
    diffOp G F g (fun t => fieldSub F (ψ1 t) (ψ2 t)) x =
      fieldSub F (diffOp G F g ψ1 x) (diffOp G F g ψ2 x) := by
  unfold diffOp
  exact field_sub_add_sub F (ψ1 (G.mul x g)) (ψ2 (G.mul x g)) (ψ1 x) (ψ2 x)

private theorem diffOp_mul (G : GroupObj) (F : FieldObj) (a b : G.G)
    (ψ : G.G → F.K) (x : G.G) :
    diffOp G F a (diffOp G F b ψ) x =
      fieldSub F (fieldSub F (diffOp G F (G.mul a b) ψ x) (diffOp G F a ψ x))
                 (diffOp G F b ψ x) := by
  unfold diffOp
  rw [G.mul_assoc]
  unfold fieldSub
  rw [field_neg_add, field_neg_neg, field_neg_add, field_neg_neg]
  -- LHS: (ψ(xab) + -ψ(xa)) + (-ψ(xb) + ψ(x))
  -- RHS: ((ψ(xab) + -ψ(x)) + (-ψ(xa) + ψ(x))) + (-ψ(xb) + ψ(x))
  have h1 : F.add (F.add (ψ (G.mul x (G.mul a b))) (F.neg (ψ x)))
                  (F.add (F.neg (ψ (G.mul x a))) (ψ x)) =
            F.add (ψ (G.mul x (G.mul a b))) (F.neg (ψ (G.mul x a))) := by
    rw [F.add_assoc, ← F.add_assoc (F.neg (ψ x)), F.add_comm (F.neg (ψ x)) (F.neg (ψ (G.mul x a))),
        F.add_assoc (F.neg (ψ (G.mul x a))), F.add_left_neg, field_add_zero]
  rw [h1]

private theorem multiDiff_vanish_at_one (G : GroupObj) (F : FieldObj) :
    ∀ (m : Nat) (v : Fin m → G.G) (j : Fin m),
      v j = G.one → ∀ (ψ : G.G → F.K) (t : G.G), multiDiff G F m v ψ t = F.zero
  | 0, _, j, _, _, _ => Fin.elim0 j
  | m + 1, v, j, hj, ψ, t => by
    change diffOp G F (v ⟨0, Nat.succ_pos m⟩)
      (multiDiff G F m (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ) t = F.zero
    by_cases hj0 : j.val = 0
    · have hjeq : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext hj0
      rw [← hjeq, hj]
      exact diffOp_one G F _ t
    · let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : v ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ = G.one := by
        have : (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp [j']; omega)
        rw [this]; exact hj
      have hfun : multiDiff G F m (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ =
          fun _ => F.zero := funext (multiDiff_vanish_at_one G F m _ j' hj' ψ)
      rw [hfun]
      exact diffOp_zero_fn G F _ t

private theorem multiDiff_split (G : GroupObj) (F : FieldObj) :
    ∀ (m : Nat) (j : Fin m) (v : Fin m → G.G) (x y : G.G) (ψ : G.G → F.K) (t : G.G),
      multiDiff G F (m + 1) (tupleSplit v j x y) ψ t =
        fieldSub F
          (fieldSub F (multiDiff G F m (tupleUpdate v j (G.mul x y)) ψ t)
                      (multiDiff G F m (tupleUpdate v j x) ψ t))
          (multiDiff G F m (tupleUpdate v j y) ψ t)
  | 0, j, _, _, _, _, _ => Fin.elim0 j
  | m + 1, j, v, x, y, ψ, t => by
    by_cases hj0 : j.val = 0
    · have hjeq : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext hj0
      subst hjeq
      have hs0 : tupleSplit v ⟨0, Nat.succ_pos m⟩ x y ⟨0, Nat.succ_pos (m + 1)⟩ = x := by
        unfold tupleSplit; simp
      have hs1 : tupleSplit v ⟨0, Nat.succ_pos m⟩ x y ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩ = y := by
        unfold tupleSplit; simp
      have htail : (fun i : Fin m => tupleSplit v ⟨0, Nat.succ_pos m⟩ x y ⟨i.val + 2, by omega⟩) =
          (fun i : Fin m => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
        funext i; unfold tupleSplit
        have h1 : ¬ (i.val + 2 < 0) := Nat.not_lt_zero _
        have h2 : i.val + 2 ≠ 0 := by omega
        have h3 : i.val + 2 ≠ 1 := by omega
        simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
        apply congrArg v; apply Fin.ext; show i.val + 2 - 1 = i.val + 1; omega
      have hupd_tail : ∀ a : G.G,
          (fun i : Fin m => tupleUpdate v ⟨0, Nat.succ_pos m⟩ a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          (fun i : Fin m => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := fun a => by
        funext i; unfold tupleUpdate
        have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) ≠ ⟨0, Nat.succ_pos m⟩ :=
          fun h => by have hv : i.val + 1 = 0 := congrArg Fin.val h; omega
        simp only [hne, ↓reduceIte]
      have hupd_head : ∀ a : G.G, tupleUpdate v ⟨0, Nat.succ_pos m⟩ a ⟨0, Nat.succ_pos m⟩ = a :=
        fun a => by unfold tupleUpdate; simp
      change diffOp G F (tupleSplit v ⟨0, Nat.succ_pos m⟩ x y ⟨0, Nat.succ_pos (m + 1)⟩)
        (diffOp G F (tupleSplit v ⟨0, Nat.succ_pos m⟩ x y ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩)
          (multiDiff G F m (fun i => tupleSplit v ⟨0, Nat.succ_pos m⟩ x y ⟨i.val + 2, by omega⟩) ψ)) t = _
      rw [hs0, hs1, htail]
      show diffOp G F x (diffOp G F y (multiDiff G F m (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ)) t =
        fieldSub F
          (fieldSub F (diffOp G F (tupleUpdate v ⟨0, Nat.succ_pos m⟩ (G.mul x y) ⟨0, Nat.succ_pos m⟩)
                        (multiDiff G F m (fun i => tupleUpdate v ⟨0, Nat.succ_pos m⟩ (G.mul x y) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ) t)
                      (diffOp G F (tupleUpdate v ⟨0, Nat.succ_pos m⟩ x ⟨0, Nat.succ_pos m⟩)
                        (multiDiff G F m (fun i => tupleUpdate v ⟨0, Nat.succ_pos m⟩ x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ) t))
          (diffOp G F (tupleUpdate v ⟨0, Nat.succ_pos m⟩ y ⟨0, Nat.succ_pos m⟩)
            (multiDiff G F m (fun i => tupleUpdate v ⟨0, Nat.succ_pos m⟩ y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ) t)
      rw [hupd_head, hupd_head, hupd_head, hupd_tail, hupd_tail, hupd_tail]
      exact diffOp_mul G F x y _ t
    · let j' : Fin m := ⟨j.val - 1, by omega⟩
      let vtail : Fin m → G.G := fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have hs0 : tupleSplit v j x y ⟨0, Nat.succ_pos (m + 1)⟩ = v ⟨0, Nat.succ_pos m⟩ := by
        unfold tupleSplit
        have hlt : 0 < j.val := by omega
        simp only [hlt, ↓reduceDIte]
      have hstail : (fun i : Fin (m + 1) => tupleSplit v j x y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          tupleSplit vtail j' x y := by
        funext i; unfold tupleSplit
        dsimp only [j', vtail]
        by_cases h1 : i.val < j.val - 1
        · have h1' : i.val + 1 < j.val := by omega
          simp only [h1, h1', ↓reduceDIte]
        · have h1' : ¬ (i.val + 1 < j.val) := by omega
          simp only [h1, h1', ↓reduceDIte]
          by_cases h2 : i.val = j.val - 1
          · have h2' : i.val + 1 = j.val := by omega
            rw [if_pos h2', if_pos h2]
          · have h2' : i.val + 1 ≠ j.val := by omega
            rw [if_neg h2', if_neg h2]
            by_cases h3 : i.val = j.val - 1 + 1
            · have h3' : i.val + 1 = j.val + 1 := by omega
              rw [if_pos h3', if_pos h3]
            · have h3' : i.val + 1 ≠ j.val + 1 := by omega
              rw [if_neg h3', if_neg h3]
              apply congrArg v; apply Fin.ext; show i.val + 1 - 1 = i.val - 1 + 1; omega
      have hupd_head : ∀ a : G.G, tupleUpdate v j a ⟨0, Nat.succ_pos m⟩ = v ⟨0, Nat.succ_pos m⟩ := fun a => by
        unfold tupleUpdate
        have hne : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
        simp only [hne, ↓reduceIte]
      have hupd_tail : ∀ a : G.G,
          (fun i : Fin m => tupleUpdate v j a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          tupleUpdate vtail j' a := fun a => by
        funext i; unfold tupleUpdate; dsimp only [j', vtail]
        by_cases hi : i.val = j.val - 1
        · have h1 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) = j :=
            Fin.ext (show i.val + 1 = j.val by omega)
          have h2 : i = ⟨j.val - 1, by omega⟩ := Fin.ext hi
          rw [if_pos h1, if_pos h2]
        · have h1 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) ≠ j :=
            fun h => hi (by have hv : i.val + 1 = j.val := congrArg Fin.val h; omega)
          have h2 : i ≠ ⟨j.val - 1, by omega⟩ := fun h => hi (congrArg Fin.val h)
          rw [if_neg h1, if_neg h2]
      change diffOp G F (tupleSplit v j x y ⟨0, Nat.succ_pos (m + 1)⟩)
        (multiDiff G F (m + 1) (fun i => tupleSplit v j x y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ) t =
        fieldSub F
          (fieldSub F (diffOp G F (tupleUpdate v j (G.mul x y) ⟨0, Nat.succ_pos m⟩)
                        (multiDiff G F m (fun i => tupleUpdate v j (G.mul x y) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ) t)
                      (diffOp G F (tupleUpdate v j x ⟨0, Nat.succ_pos m⟩)
                        (multiDiff G F m (fun i => tupleUpdate v j x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ) t))
          (diffOp G F (tupleUpdate v j y ⟨0, Nat.succ_pos m⟩)
            (multiDiff G F m (fun i => tupleUpdate v j y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ) t)
      rw [hs0, hstail, hupd_head, hupd_head, hupd_head, hupd_tail, hupd_tail, hupd_tail]
      have hih : multiDiff G F (m + 1) (tupleSplit vtail j' x y) ψ =
          fun s => fieldSub F
            (fieldSub F (multiDiff G F m (tupleUpdate vtail j' (G.mul x y)) ψ s)
                        (multiDiff G F m (tupleUpdate vtail j' x) ψ s))
            (multiDiff G F m (tupleUpdate vtail j' y) ψ s) :=
        funext (multiDiff_split G F m j' vtail x y ψ)
      rw [hih, diffOp_sub, diffOp_sub]

/-- Binomial coefficients and prime divisibility. -/
private def nChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nChoose n k + nChoose n (k + 1)

private theorem nChoose_self : ∀ n, nChoose n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold nChoose
    have h0 : ∀ a b, a < b → nChoose a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a ih =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          unfold nChoose
          rw [ih b' (by omega), ih (b' + 1) (by omega)]
    rw [nChoose_self n, h0 n (n + 1) (Nat.lt_succ_self n)]

private theorem nChoose_mul_eq :
    ∀ n k, (k + 1) * nChoose (n + 1) (k + 1) = (n + 1) * nChoose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    have h0 : nChoose 1 (k + 2) = 0 := rfl
    have h1 : nChoose 0 (k + 1) = 0 := rfl
    rw [h0, h1, Nat.mul_zero, Nat.mul_zero]
  | n + 1, 0 => by
    have h0 : ∀ a, nChoose a 0 = 1 := fun a => by cases a <;> rfl
    have h : ∀ m, nChoose m 1 = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => change nChoose m 0 + nChoose m 1 = m + 1; rw [h0, ih]; omega
    rw [h (n + 2), h0 (n + 1), Nat.one_mul, Nat.mul_one]
  | n + 1, k + 1 => by
    change (k + 2) * (nChoose (n + 1) (k + 1) + nChoose (n + 1) (k + 2)) =
           (n + 2) * (nChoose n k + nChoose n (k + 1))
    rw [Nat.mul_add, nChoose_mul_eq n (k + 1)]
    have ih1 := nChoose_mul_eq n k
    have hsplit : (k + 2) * nChoose (n + 1) (k + 1) =
        (k + 1) * nChoose (n + 1) (k + 1) + nChoose (n + 1) (k + 1) := Nat.succ_mul (k + 1) _
    rw [hsplit, ih1]
    change (n + 1) * nChoose n k + (nChoose n k + nChoose n (k + 1)) + (n + 1) * nChoose n (k + 1) =
           (n + 2) * (nChoose n k + nChoose n (k + 1))
    rw [Nat.mul_add (n + 2), Nat.succ_mul (n + 1) (nChoose n k), Nat.succ_mul (n + 1) (nChoose n (k + 1))]
    omega

private theorem prime_dvd_nChoose (p : Nat) (hp : IsPrime p) (k : Nat)
    (hk0 : 0 < k) (hkp : k < p) : p ∣ nChoose p k := by
  cases k with
  | zero => omega
  | succ k' =>
    cases p with
    | zero => have := hp.1; omega
    | succ p' =>
      have hmul := nChoose_mul_eq p' k'
      have hdvd : (p' + 1) ∣ (k' + 1) * nChoose (p' + 1) (k' + 1) := ⟨nChoose p' k', hmul⟩
      rcases hp.2 (k' + 1) (nChoose (p' + 1) (k' + 1)) hdvd with h1 | h2
      · rcases h1 with ⟨q, hq⟩
        cases q with
        | zero => omega
        | succ q' =>
          have : p' + 1 ≤ (p' + 1) * (q' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos q')
          omega
      · exact h2

private def iterOp {α : Type} (T : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => T (iterOp T k x)

private theorem iterOp_add {α : Type} (T : α → α) (a b : Nat) (x : α) :
    iterOp T (a + b) x = iterOp T a (iterOp T b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show T (iterOp T (a + b) x) = T (iterOp T a (iterOp T b x))
    rw [ih]

private theorem iterOp_mul {α : Type} (T : α → α) (a b : Nat) (x : α) :
    iterOp T (a * b) x = iterOp (iterOp T a) b x := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ih =>
    rw [Nat.mul_succ, Nat.add_comm, iterOp_add, ih]; rfl

private def fieldSign (F : FieldObj) (k : Nat) (a : F.K) : F.K :=
  if k % 2 = 0 then a else F.neg a

private theorem fieldSign_succ (F : FieldObj) (k : Nat) (a : F.K) :
    fieldSign F (k + 1) a = F.neg (fieldSign F k a) := by
  unfold fieldSign
  by_cases h : k % 2 = 0
  · have h1 : ¬ ((k + 1) % 2 = 0) := by omega
    simp only [h, h1, ↓reduceIte]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte, field_neg_neg]

private theorem fieldSign_add_mul (F : FieldObj) (k : Nat) (a b : F.K) :
    fieldSign F k (F.add a b) = F.add (fieldSign F k a) (fieldSign F k b) := by
  unfold fieldSign
  split
  · rfl
  · exact field_neg_add F a b

private def shiftZMod (p n : Nat) (hp : 2 ≤ p) (F : FieldObj) (k : Nat)
    (ψ : Fin (p ^ n) → F.K) (x : Fin (p ^ n)) : F.K :=
  ψ ⟨(x.val + k) % (p ^ n), Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩

private def diffStep (p n : Nat) (hp : 2 ≤ p) (F : FieldObj) (d : Nat)
    (ψ : Fin (p ^ n) → F.K) (x : Fin (p ^ n)) : F.K :=
  fieldSub F (shiftZMod p n hp F d ψ x) (ψ x)

private theorem shiftZMod_add (p n : Nat) (hp : 2 ≤ p) (F : FieldObj) (a b : Nat)
    (ψ : Fin (p ^ n) → F.K) (x : Fin (p ^ n)) :
    shiftZMod p n hp F a (shiftZMod p n hp F b ψ) x = shiftZMod p n hp F (a + b) ψ x := by
  unfold shiftZMod
  apply congrArg ψ; apply Fin.ext
  show ((x.val + a) % p ^ n + b) % p ^ n = (x.val + (a + b)) % p ^ n
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem iterOp_diffStep_binom (p n : Nat) (hp : 2 ≤ p) (F : FieldObj) (d : Nat) :
    ∀ (m : Nat) (ψ : Fin (p ^ n) → F.K) (x : Fin (p ^ n)),
      iterOp (diffStep p n hp F d) m ψ x =
        fieldSum F (m + 1) (fun i =>
          fieldSign F (m - i.val)
            (F.mul (fieldNatCast F (nChoose m i.val))
                   (shiftZMod p n hp F (i.val * d) ψ x)))
  | 0, ψ, x => by
    unfold iterOp fieldSum fieldSign shiftZMod nChoose
    simp only [Nat.sub_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    show ψ x = F.add F.zero (F.mul (F.add F.zero F.one) (ψ ⟨x.val % p ^ n, _⟩))
    rw [F.zero_add, F.zero_add, F.one_mul]
    apply congrArg ψ; apply Fin.ext; exact (Nat.mod_eq_of_lt x.isLt).symm
  | m + 1, ψ, x => by
    change fieldSub F (iterOp (diffStep p n hp F d) m ψ ⟨(x.val + d) % p ^ n, _⟩)
                      (iterOp (diffStep p n hp F d) m ψ x) = _
    rw [iterOp_diffStep_binom p n hp F d m ψ _, iterOp_diffStep_binom p n hp F d m ψ x]
    have hshift : ∀ i : Fin (m + 1),
        shiftZMod p n hp F (i.val * d) ψ
          ⟨(x.val + d) % p ^ n, Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩ =
        shiftZMod p n hp F ((i.val + 1) * d) ψ x := fun i => by
      unfold shiftZMod; apply congrArg ψ; apply Fin.ext
      show ((x.val + d) % p ^ n + i.val * d) % p ^ n = (x.val + (i.val + 1) * d) % p ^ n
      rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm d (i.val * d)]
    -- Rewrite LHS as sum over Fin (m + 2)
    let term : Fin (m + 2) → F.K := fun i =>
      fieldSign F (m + 1 - i.val)
        (F.mul (fieldNatCast F (nChoose (m + 1) i.val)) (shiftZMod p n hp F (i.val * d) ψ x))
    let A : Fin (m + 2) → F.K := fun i =>
      if h : i.val = 0 then F.zero
      else fieldSign F (m - (i.val - 1))
             (F.mul (fieldNatCast F (nChoose m (i.val - 1))) (shiftZMod p n hp F (i.val * d) ψ x))
    let B : Fin (m + 2) → F.K := fun i =>
      if h : i.val = m + 1 then F.zero
      else fieldSign F (m - i.val)
             (F.mul (fieldNatCast F (nChoose m i.val)) (shiftZMod p n hp F (i.val * d) ψ x))
    have hsumA : fieldSum F (m + 2) A =
        fieldSum F (m + 1) (fun i =>
          fieldSign F (m - i.val)
            (F.mul (fieldNatCast F (nChoose m i.val)) (shiftZMod p n hp F ((i.val + 1) * d) ψ x))) := by
      have hshift_sum : ∀ (k : Nat) (g : Fin (k + 1) → F.K), g ⟨0, Nat.succ_pos k⟩ = F.zero →
          fieldSum F (k + 1) g = fieldSum F k (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
        intro k; induction k with
        | zero => intro g hg; show F.add F.zero (g ⟨0, Nat.zero_lt_one⟩) = F.zero; rw [hg, F.zero_add]
        | succ k ih =>
          intro g hg
          show F.add (fieldSum F (k + 1) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (g ⟨k + 1, Nat.lt_succ_self _⟩) =
               F.add (fieldSum F k (fun i => g ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩)) (g ⟨k + 1, Nat.lt_succ_self _⟩)
          rw [ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hg]
      have hA0 : A ⟨0, Nat.succ_pos (m + 1)⟩ = F.zero := by dsimp only [A]; simp only [↓reduceDIte]
      rw [hshift_sum (m + 1) A hA0]
      apply fieldSum_congr F
      intro i; dsimp only [A]
      have hne : i.val + 1 ≠ 0 := Nat.succ_ne_zero i.val
      simp only [hne, ↓reduceDIte]
      have hsub : i.val + 1 - 1 = i.val := Nat.add_sub_cancel i.val 1
      rw [hsub]
    have hsumB : fieldSum F (m + 2) B =
        fieldSum F (m + 1) (fun i =>
          fieldSign F (m - i.val)
            (F.mul (fieldNatCast F (nChoose m i.val)) (shiftZMod p n hp F (i.val * d) ψ x))) := by
      show F.add (fieldSum F (m + 1) (fun i => B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                 (B ⟨m + 1, Nat.lt_succ_self _⟩) = _
      have hlast : B ⟨m + 1, Nat.lt_succ_self _⟩ = F.zero := by dsimp [B]; simp
      rw [hlast, field_add_zero]
      apply fieldSum_congr F
      intro i; dsimp only [B]
      have hne : i.val ≠ m + 1 := by omega
      simp only [hne, ↓reduceDIte]
    have h1 : fieldSum F (m + 1) (fun i =>
        fieldSign F (m - i.val)
          (F.mul (fieldNatCast F (nChoose m i.val))
                 (shiftZMod p n hp F (i.val * d) ψ ⟨(x.val + d) % p ^ n, Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩))) =
        fieldSum F (m + 2) A := by
      rw [hsumA]
      apply fieldSum_congr F; intro i; rw [hshift i]
    rw [h1, ← hsumB, ← fieldSum_sub]
    apply fieldSum_congr F
    intro i
    dsimp only [A, B, term]
    by_cases hi0 : i.val = 0
    · have him : 0 ≠ m + 1 := Nat.zero_ne_add_one m
      simp only [hi0, him, ↓reduceDIte, Nat.sub_zero]
      unfold fieldSub; rw [F.zero_add, ← fieldSign_succ]
      have hc0 : nChoose m 0 = nChoose (m + 1) 0 := by cases m <;> rfl
      rw [hc0]
    · by_cases him : i.val = m + 1
      · have hi0' : m + 1 ≠ 0 := Nat.succ_ne_zero m
        simp only [him, hi0', ↓reduceDIte]
        rw [field_sub_zero]
        have h1' : m - (m + 1 - 1) = 0 := by omega
        have h2' : m + 1 - (m + 1) = 0 := by omega
        have h3' : m + 1 - 1 = m := by omega
        rw [h1', h2', h3', nChoose_self, nChoose_self]
      · simp only [hi0, him, ↓reduceDIte]
        have hs1 : m + 1 - i.val = m - (i.val - 1) := by omega
        have hs2 : m + 1 - i.val = (m - i.val) + 1 := by omega
        unfold fieldSub
        rw [← fieldSign_succ, ← hs2, ← hs1, ← fieldSign_add_mul, ← field_right_distrib,
            ← field_natCast_add]
        rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨k, hk⟩
        rw [hk]
        rfl

private theorem iterOp_diffStep_prime (p n : Nat) (hp : IsPrime p) (F : FieldObj)
    (hchar : fieldNatCast F p = F.zero) (d : Nat) (ψ : Fin (p ^ n) → F.K) (x : Fin (p ^ n)) :
    iterOp (diffStep p n hp.1 F d) p ψ x = diffStep p n hp.1 F (p * d) ψ x := by
  rw [iterOp_diffStep_binom p n hp.1 F d p ψ x]
  let f : Fin (p + 1) → F.K := fun i =>
    fieldSign F (p - i.val)
      (F.mul (fieldNatCast F (nChoose p i.val)) (shiftZMod p n hp.1 F (i.val * d) ψ x))
  show fieldSum F (p + 1) f = fieldSub F (shiftZMod p n hp.1 F (p * d) ψ x) (ψ x)
  show F.add (fieldSum F p (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
             (f ⟨p, Nat.lt_succ_self p⟩) = _
  have hmid : ∀ i : Fin p, i ≠ ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1⟩ →
      f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = F.zero := by
    intro i hi
    have hi0 : 0 < i.val := by
      cases h : i.val with
      | zero => exact absurd (Fin.ext h) hi
      | succ _ => exact Nat.succ_pos _
    rcases prime_dvd_nChoose p hp i.val hi0 i.isLt with ⟨q, hq⟩
    dsimp only [f]
    rw [hq, field_natCast_mul, hchar, field_zero_mul, field_zero_mul]
    unfold fieldSign; split
    · rfl
    · exact field_neg_zero F
  rw [fieldSum_single F p ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1⟩ _ hmid]
  have hlast : f ⟨p, Nat.lt_succ_self p⟩ = shiftZMod p n hp.1 F (p * d) ψ x := by
    dsimp only [f]
    rw [Nat.sub_self, nChoose_self]
    unfold fieldSign; simp only [Nat.zero_mod, ↓reduceIte]
    show F.mul (F.add F.zero F.one) _ = _
    rw [F.zero_add, F.one_mul]
  have hfirst : f ⟨0, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1)⟩ = F.neg (ψ x) := by
    dsimp only [f]
    rw [Nat.sub_zero]
    have hc0 : nChoose p 0 = 1 := by cases p <;> rfl
    rw [hc0]
    have hmul1 : F.mul (fieldNatCast F 1) (shiftZMod p n hp.1 F (0 * d) ψ x) = ψ x := by
      show F.mul (F.add F.zero F.one) (shiftZMod p n hp.1 F (0 * d) ψ x) = ψ x
      rw [F.zero_add, F.one_mul, Nat.zero_mul]
      unfold shiftZMod; apply congrArg ψ; apply Fin.ext
      show (x.val + 0) % p ^ n = x.val
      rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
    rw [hmul1]
    unfold fieldSign
    by_cases hp2 : p % 2 = 0
    · simp only [hp2, ↓reduceIte]
      have hpeq2 : p = 2 := by
        have hdvd : 2 ∣ p := ⟨p / 2, by omega⟩
        rcases hdvd with ⟨q, hq⟩
        have hp_dvd : p ∣ 2 * q := ⟨1, by rw [Nat.mul_one]; exact hq.symm⟩
        rcases hp.2 2 q hp_dvd with h2 | hq'
        · rcases h2 with ⟨r, hr⟩
          have := hp.1
          cases r with | zero => omega | succ r' =>
            have : p ≤ p * (r' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos r')
            omega
        · rcases hq' with ⟨r, hr⟩
          have := hp.1
          cases r with | zero => omega | succ r' =>
            have : q ≥ p := by
              have : p ≤ p * (r' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos r')
              omega
            omega
      rw [hpeq2] at hchar
      have h2 : F.add F.one F.one = F.zero := by
        show F.add F.one F.one = F.zero
        have : fieldNatCast F 2 = F.add (F.add F.zero F.one) F.one := rfl
        rw [this, F.zero_add] at hchar; exact hchar
      have hadd : F.add (ψ x) (ψ x) = F.zero := by
        calc F.add (ψ x) (ψ x) = F.add (F.mul F.one (ψ x)) (F.mul F.one (ψ x)) := by rw [F.one_mul]
          _ = F.mul (F.add F.one F.one) (ψ x) := (field_right_distrib F F.one F.one (ψ x)).symm
          _ = F.zero := by rw [h2, field_zero_mul]
      apply field_add_left_cancel F (a := ψ x)
      rw [hadd, field_add_right_neg]
    · simp only [hp2, ↓reduceIte]
  rw [hfirst, hlast, F.add_comm]
  rfl

private theorem iterOp_diffStep_pow (p n : Nat) (hp : IsPrime p) (F : FieldObj)
    (hchar : fieldNatCast F p = F.zero) :
    ∀ (k : Nat) (ψ : Fin (p ^ n) → F.K) (x : Fin (p ^ n)),
      iterOp (diffStep p n hp.1 F 1) (p ^ k) ψ x = diffStep p n hp.1 F (p ^ k) ψ x
  | 0, ψ, x => by
    rw [Nat.pow_zero]; rfl
  | k + 1, ψ, x => by
    rw [Nat.pow_succ, iterOp_mul]
    have hfun : iterOp (diffStep p n hp.1 F 1) (p ^ k) = diffStep p n hp.1 F (p ^ k) :=
      funext fun f => funext fun t => iterOp_diffStep_pow p n hp F hchar k f t
    rw [hfun, iterOp_diffStep_prime p n hp F hchar (p ^ k) ψ x, Nat.mul_comm]

private theorem iterOp_diffStep_vanish (p n : Nat) (hp : IsPrime p) (F : FieldObj)
    (hchar : fieldNatCast F p = F.zero) (ψ : Fin (p ^ n) → F.K) (x : Fin (p ^ n)) :
    iterOp (diffStep p n hp.1 F 1) (p ^ n) ψ x = F.zero := by
  rw [iterOp_diffStep_pow p n hp F hchar n ψ x]
  unfold diffStep shiftZMod
  have hidx : (⟨(x.val + p ^ n) % p ^ n, Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1))⟩ : Fin (p ^ n)) = x :=
    Fin.ext (show (x.val + p ^ n) % p ^ n = x.val by rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])
  rw [hidx, field_sub_self]

private theorem diffStep_comm_shift (p n : Nat) (hp : 2 ≤ p) (F : FieldObj) (d k : Nat)
    (ψ : Fin (p ^ n) → F.K) (x : Fin (p ^ n)) :
    diffStep p n hp F d (shiftZMod p n hp F k ψ) x =
      shiftZMod p n hp F k (diffStep p n hp F d ψ) x := by
  change fieldSub F (shiftZMod p n hp F d (shiftZMod p n hp F k ψ) x) (shiftZMod p n hp F k ψ x) =
         fieldSub F (shiftZMod p n hp F k (shiftZMod p n hp F d ψ) x) (shiftZMod p n hp F k ψ x)
  rw [shiftZMod_add, shiftZMod_add, Nat.add_comm d k]

private theorem diffStep_add_fn (p n : Nat) (hp : 2 ≤ p) (F : FieldObj) (d : Nat)
    (ψ1 ψ2 : Fin (p ^ n) → F.K) (x : Fin (p ^ n)) :
    diffStep p n hp F d (fun t => F.add (ψ1 t) (ψ2 t)) x =
      F.add (diffStep p n hp F d ψ1 x) (diffStep p n hp F d ψ2 x) := by
  unfold diffStep shiftZMod
  exact field_add_sub_add F _ _ _ _

private theorem diffOp_zmod_eq_diffStep_sum (p n : Nat) (hp : 2 ≤ p) (F : FieldObj)
    (g : Fin (p ^ n)) (ψ : Fin (p ^ n) → F.K) (x : Fin (p ^ n)) :
    diffOp (zModGroup p n hp) F g ψ x =
      diffStep p n hp F 1 (fun t => fieldSum F g.val (fun i => shiftZMod p n hp F i.val ψ t)) x := by
  have htel : ∀ k : Nat,
      diffStep p n hp F 1 (fun t => fieldSum F k (fun i => shiftZMod p n hp F i.val ψ t)) x =
        fieldSub F (shiftZMod p n hp F k ψ x) (ψ x) := by
    intro k; induction k with
    | zero =>
      show fieldSub F F.zero F.zero = fieldSub F (shiftZMod p n hp F 0 ψ x) (ψ x)
      have hidx : shiftZMod p n hp F 0 ψ x = ψ x := by
        unfold shiftZMod; apply congrArg ψ; apply Fin.ext
        show (x.val + 0) % p ^ n = x.val
        rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
      rw [hidx, field_sub_self, field_sub_self]
    | succ k ih =>
      have hstep : (fun t => fieldSum F (k + 1) (fun i => shiftZMod p n hp F i.val ψ t)) =
          fun t => F.add (fieldSum F k (fun i => shiftZMod p n hp F i.val ψ t))
                         (shiftZMod p n hp F k ψ t) := rfl
      rw [hstep, diffStep_add_fn, ih]
      unfold diffStep
      rw [shiftZMod_add, Nat.add_comm 1 k]
      unfold fieldSub
      rw [F.add_comm (F.add (shiftZMod p n hp F k ψ x) (F.neg (ψ x))),
          F.add_assoc, ← F.add_assoc (F.neg (shiftZMod p n hp F k ψ x)),
          F.add_left_neg, F.zero_add]
  rw [htel g.val]
  rfl

private theorem diffStep_comm_sum (p n : Nat) (hp : 2 ≤ p) (F : FieldObj)
    (k : Nat) (ψ : Fin (p ^ n) → F.K) (t : Fin (p ^ n)) :
    diffStep p n hp F 1 (fun s => fieldSum F k (fun i => shiftZMod p n hp F i.val ψ s)) t =
      fieldSum F k (fun i => shiftZMod p n hp F i.val (diffStep p n hp F 1 ψ) t) := by
  induction k with
  | zero => exact field_sub_self F F.zero
  | succ k ih =>
    have hstep : (fun s => fieldSum F (k + 1) (fun i => shiftZMod p n hp F i.val ψ s)) =
        fun s => F.add (fieldSum F k (fun i => shiftZMod p n hp F i.val ψ s))
                       (shiftZMod p n hp F k ψ s) := rfl
    rw [hstep, diffStep_add_fn, ih, diffStep_comm_shift]
    rfl

private theorem iterOp_diffStep_comm_sum (p n : Nat) (hp : 2 ≤ p) (F : FieldObj)
    (k : Nat) (m : Nat) (ψ : Fin (p ^ n) → F.K) :
    iterOp (diffStep p n hp F 1) m (fun t => fieldSum F k (fun i => shiftZMod p n hp F i.val ψ t)) =
      fun t => fieldSum F k (fun i => shiftZMod p n hp F i.val (iterOp (diffStep p n hp F 1) m ψ) t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change diffStep p n hp F 1 (iterOp (diffStep p n hp F 1) m _) = _
    rw [ih]
    funext t
    exact diffStep_comm_sum p n hp F k (iterOp (diffStep p n hp F 1) m ψ) t

private theorem multiDiff_zmod_factors_iter (p n : Nat) (hp : 2 ≤ p) (F : FieldObj) :
    ∀ (m : Nat) (v : Fin m → Fin (p ^ n)) (ψ : Fin (p ^ n) → F.K),
      ∃ χ : Fin (p ^ n) → F.K,
        multiDiff (zModGroup p n hp) F m v ψ = iterOp (diffStep p n hp F 1) m χ
  | 0, _, ψ => ⟨ψ, rfl⟩
  | m + 1, v, ψ => by
    rcases multiDiff_zmod_factors_iter p n hp F m (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ with ⟨χ, hχ⟩
    refine ⟨fun t => fieldSum F (v ⟨0, Nat.succ_pos m⟩).val (fun i => shiftZMod p n hp F i.val χ t), ?_⟩
    funext t
    change diffOp (zModGroup p n hp) F (v ⟨0, Nat.succ_pos m⟩)
      (multiDiff (zModGroup p n hp) F m (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ψ) t =
      diffStep p n hp F 1 (iterOp (diffStep p n hp F 1) m
        (fun s => fieldSum F (v ⟨0, Nat.succ_pos m⟩).val (fun i => shiftZMod p n hp F i.val χ s))) t
    have h1 := congrArg (fun f => diffOp (zModGroup p n hp) F (v ⟨0, Nat.succ_pos m⟩) f t) hχ
    have h2 := diffOp_zmod_eq_diffStep_sum p n hp F (v ⟨0, Nat.succ_pos m⟩) (iterOp (diffStep p n hp F 1) m χ) t
    have h3 : iterOp (diffStep p n hp F 1) m
        (fun s => fieldSum F (v ⟨0, Nat.succ_pos m⟩).val (fun i => shiftZMod p n hp F i.val χ s)) =
        fun s => fieldSum F (v ⟨0, Nat.succ_pos m⟩).val
          (fun i => shiftZMod p n hp F i.val (iterOp (diffStep p n hp F 1) m χ) s) :=
      iterOp_diffStep_comm_sum p n hp F (v ⟨0, Nat.succ_pos m⟩).val m χ
    rw [h3]
    exact h1.trans h2

private theorem multiDiff_zmod_vanish (p n : Nat) (hp : IsPrime p) (F : FieldObj)
    (hchar : fieldNatCast F p = F.zero) (m : Nat) (hm : p ^ n ≤ m)
    (v : Fin m → Fin (p ^ n)) (ψ : Fin (p ^ n) → F.K) (x : Fin (p ^ n)) :
    multiDiff (zModGroup p n hp.1) F m v ψ x = F.zero := by
  rcases multiDiff_zmod_factors_iter p n hp.1 F m v ψ with ⟨χ, hχ⟩
  rw [hχ]
  have hadd : m = (m - p ^ n) + p ^ n := by omega
  rw [hadd, iterOp_add]
  have h0 : iterOp (diffStep p n hp.1 F 1) (p ^ n) χ = fun _ => F.zero :=
    funext (iterOp_diffStep_vanish p n hp F hchar χ)
  rw [h0]
  have hiter0 : ∀ k t, iterOp (diffStep p n hp.1 F 1) k (fun _ => F.zero) t = F.zero := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro t
      change diffStep p n hp.1 F 1 (iterOp (diffStep p n hp.1 F 1) k (fun _ => F.zero)) t = F.zero
      have hf : iterOp (diffStep p n hp.1 F 1) k (fun _ => F.zero) = fun _ => F.zero := funext ih
      rw [hf]; exact field_sub_self F F.zero
  exact hiter0 (m - p ^ n) x

/-- Every normalized function on a finite group Fin N is a finite-rank tensor. -/
private theorem finite_rank_of_zmod (p n : Nat) (hp : 2 ≤ p) (F : FieldObj) :
    ∀ (m : Nat) (f : (Fin m → Fin (p ^ n)) → F.K),
      (∀ v (j : Fin m), v j = (zModGroup p n hp).one → f v = F.zero) →
      IsFiniteRankTensor (zModGroup p n hp) F m f
  | 0, f, _ => by
    refine ⟨1, fun _ => f Fin.elim0, fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun v => ?_⟩
    have hv : v = Fin.elim0 := funext fun j => Fin.elim0 j
    rw [hv]
    show f Fin.elim0 = F.add F.zero (F.mul (f Fin.elim0) F.one)
    rw [field_mul_one, F.zero_add]
  | m + 1, f, hnorm => by
    -- By induction on the number of values for the last coordinate (0 .. N-1)
    let N := p ^ n
    have hNpos : 0 < N := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)
    let delta (a : Fin N) (x : Fin N) : F.K :=
      if a.val = 0 then F.zero else if x = a then F.one else F.zero
    have hdelta_one : ∀ a : Fin N, delta a (zModGroup p n hp).one = F.zero := by
      intro a; dsimp only [delta]
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceIte]
      · simp only [ha0, ↓reduceIte]
        have hne : (⟨0, hNpos⟩ : Fin N) ≠ a := fun h => ha0 (congrArg Fin.val h).symm
        change (if (⟨0, hNpos⟩ : Fin N) = a then F.one else F.zero) = F.zero
        simp only [hne, ↓reduceIte]
    have hpart : ∀ k : Nat, k ≤ N →
        ∃ (r : Nat) (c : Fin r → F.K) (factors : Fin r → Fin (m + 1) → Fin N → F.K),
          (∀ i j, factors i j (zModGroup p n hp).one = F.zero) ∧
          (∀ v : Fin (m + 1) → Fin N,
            (if (v ⟨m, Nat.lt_succ_self m⟩).val < k then f v else F.zero) =
            fieldSum F r (fun i => F.mul (c i) (fieldProd F (m + 1) (fun j => factors i j (v j))))) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun v => ?_⟩
        simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
      | succ k ih =>
        intro hkN
        rcases ih (Nat.le_of_succ_le hkN) with ⟨r1, c1, fac1, hnorm1, heq1⟩
        let ak : Fin N := ⟨k, hkN⟩
        let fslice : (Fin m → Fin N) → F.K := fun w =>
          f (fun j => if h : j.val < m then w ⟨j.val, h⟩ else ak)
        have hslice_norm : ∀ w (j : Fin m), w j = (zModGroup p n hp).one → fslice w = F.zero := by
          intro w j hj
          apply hnorm _ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          simp only [j.isLt, ↓reduceDIte, hj]
        rcases finite_rank_of_zmod p n hp F m fslice hslice_norm with ⟨r2, c2, fac2, hnorm2, heq2⟩
        let r := r1 + r2
        let c : Fin r → F.K := fun i =>
          if h : i.val < r1 then c1 ⟨i.val, h⟩ else c2 ⟨i.val - r1, by omega⟩
        let fac : Fin r → Fin (m + 1) → Fin N → F.K := fun i j x =>
          if h : i.val < r1 then fac1 ⟨i.val, h⟩ j x
          else if hj : j.val < m then fac2 ⟨i.val - r1, by omega⟩ ⟨j.val, hj⟩ x
          else delta ak x
        have hnorm_all : ∀ i j, fac i j (zModGroup p n hp).one = F.zero := by
          intro i j; dsimp only [fac]
          split
          · exact hnorm1 _ _
          · split
            · exact hnorm2 _ _
            · exact hdelta_one ak
        have hsum_split : ∀ (r2' : Nat) (g : Fin (r1 + r2') → F.K),
            fieldSum F (r1 + r2') g =
              F.add (fieldSum F r1 (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩))
                    (fieldSum F r2' (fun i => g ⟨r1 + i.val, Nat.add_lt_add_left i.isLt r1⟩)) := by
          intro r2'; induction r2' with
          | zero => intro g; exact (field_add_zero F _).symm
          | succ r2' ih2 =>
            intro g
            show F.add (fieldSum F (r1 + r2') (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (g ⟨r1 + r2', Nat.lt_succ_self _⟩) =
                 F.add (fieldSum F r1 _) (F.add (fieldSum F r2' _) (g ⟨r1 + r2', Nat.lt_succ_self _⟩))
            have h1 := ih2 (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            exact (congrArg (fun a => F.add a _) h1).trans (F.add_assoc _ _ _)
        refine ⟨r, c, fac, hnorm_all, fun v => ?_⟩
        rw [hsum_split r2]
        have hpart1 : fieldSum F r1 (fun i =>
            F.mul (c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)
                  (fieldProd F (m + 1) (fun j => fac ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ j (v j)))) =
            if (v ⟨m, Nat.lt_succ_self m⟩).val < k then f v else F.zero := by
          rw [heq1 v]
          apply fieldSum_congr F
          intro i
          dsimp only [c, fac]
          simp only [i.isLt, ↓reduceDIte]
        have hpart2 : fieldSum F r2 (fun i =>
            F.mul (c ⟨r1 + i.val, Nat.add_lt_add_left i.isLt r1⟩)
                  (fieldProd F (m + 1) (fun j => fac ⟨r1 + i.val, Nat.add_lt_add_left i.isLt r1⟩ j (v j)))) =
            F.mul (delta ak (v ⟨m, Nat.lt_succ_self m⟩)) (fslice (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) := by
          rw [heq2 (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), ← fieldSum_mul_left]
          apply fieldSum_congr F
          intro i
          dsimp only [c, fac]
          have hnot : ¬ (r1 + i.val < r1) := by omega
          have hsub : r1 + i.val - r1 = i.val := Nat.add_sub_cancel_left r1 i.val
          simp only [hnot, ↓reduceDIte, hsub]
          show F.mul (c2 i) (F.mul (fieldProd F m (fun j =>
              if hj : j.val < m then fac2 i ⟨j.val, hj⟩ (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              else delta ak (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)))
              (if hj : m < m then fac2 i ⟨m, hj⟩ (v ⟨m, Nat.lt_succ_self m⟩)
               else delta ak (v ⟨m, Nat.lt_succ_self m⟩))) =
            F.mul (delta ak (v ⟨m, Nat.lt_succ_self m⟩))
              (F.mul (c2 i) (fieldProd F m (fun j => fac2 i j (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))))
          have hprod_eq : fieldProd F m (fun j =>
              if hj : j.val < m then fac2 i ⟨j.val, hj⟩ (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              else delta ak (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
              fieldProd F m (fun j => fac2 i j (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) := by
            congr 1; funext j; simp only [j.isLt, ↓reduceDIte]
          have hnm : ¬ (m < m) := Nat.lt_irrefl m
          simp only [hnm, ↓reduceDIte, hprod_eq]
          rw [← F.mul_assoc, F.mul_comm (c2 i), F.mul_assoc, F.mul_comm (delta ak _), F.mul_assoc]
        rw [hpart1, hpart2]
        by_cases hlt : (v ⟨m, Nat.lt_succ_self m⟩).val < k
        · have hlt' : (v ⟨m, Nat.lt_succ_self m⟩).val < k + 1 := Nat.lt_succ_of_lt hlt
          have hne : v ⟨m, Nat.lt_succ_self m⟩ ≠ ak := fun h => by
            have := congrArg Fin.val h; dsimp [ak] at this; omega
          have hd0 : delta ak (v ⟨m, Nat.lt_succ_self m⟩) = F.zero := by
            dsimp only [delta]
            by_cases hak : ak.val = 0
            · simp only [hak, ↓reduceIte]
            · simp only [hak, hne, ↓reduceIte]
          simp only [hlt, hlt', ↓reduceIte, hd0, field_zero_mul, field_add_zero]
        · by_cases heq : (v ⟨m, Nat.lt_succ_self m⟩).val = k
          · have hlt' : (v ⟨m, Nat.lt_succ_self m⟩).val < k + 1 := by omega
            have hva : v ⟨m, Nat.lt_succ_self m⟩ = ak := Fin.ext heq
            simp only [hlt, hlt', ↓reduceIte, F.zero_add]
            by_cases hk0 : k = 0
            · have hv0 : v ⟨m, Nat.lt_succ_self m⟩ = (zModGroup p n hp).one :=
                Fin.ext (show (v ⟨m, Nat.lt_succ_self m⟩).val = 0 by omega)
              rw [hnorm v ⟨m, Nat.lt_succ_self m⟩ hv0]
              have hd0 : delta ak (v ⟨m, Nat.lt_succ_self m⟩) = F.zero := by
                dsimp only [delta, ak]; simp only [hk0, ↓reduceIte]
              rw [hd0, field_zero_mul]
            · have hd1 : delta ak (v ⟨m, Nat.lt_succ_self m⟩) = F.one := by
                dsimp only [delta]; simp only [ak, hk0, ↓reduceIte, hva]
              rw [hd1, F.one_mul]
              dsimp only [fslice]
              apply congrArg f; funext j
              by_cases hj : j.val < m
              · simp only [hj, ↓reduceDIte]
              · simp only [hj, ↓reduceDIte]
                have hjm : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show j.val = m by have := j.isLt; omega)
                rw [hjm, hva]
          · have hlt' : ¬ ((v ⟨m, Nat.lt_succ_self m⟩).val < k + 1) := by omega
            have hne : v ⟨m, Nat.lt_succ_self m⟩ ≠ ak := fun h => heq (congrArg Fin.val h)
            have hd0 : delta ak (v ⟨m, Nat.lt_succ_self m⟩) = F.zero := by
              dsimp only [delta]
              by_cases hak : ak.val = 0
              · simp only [hak, ↓reduceIte]
              · simp only [hak, hne, ↓reduceIte]
            simp only [hlt, hlt', ↓reduceIte, hd0, field_zero_mul, F.zero_add]
    rcases hpart N (Nat.le_refl N) with ⟨r, c, fac, hnorm_all, heq_all⟩
    refine ⟨r, c, fac, hnorm_all, fun v => ?_⟩
    have hlt : (v ⟨m, Nat.lt_succ_self m⟩).val < N := (v ⟨m, Nat.lt_succ_self m⟩).isLt
    have h := heq_all v
    simp only [hlt, ↓reduceIte] at h
    exact h

private theorem part2_zmod_char_p (p : Nat) (hp : IsPrime p) (n : Nat) (_hn : 1 ≤ n)
    (F : FieldObj) (hchar : fieldNatCast F p = F.zero)
    (φ : (zModGroup p n hp.1).G → F.K) :
    ∃ z : BarZero (zModGroup p n hp.1) F,
      IsBarZeroCocycle z ∧ ∀ g, betaMap z g = φ g := by
  let G := zModGroup p n hp.1
  let coords : ∀ m : Nat, (Fin m → G.G) → F.K := fun m v => multiDiff G F m v φ G.one
  have hfr : ∀ m, IsFiniteRankTensor G F m (coords m) := fun m =>
    finite_rank_of_zmod p n hp.1 F m (coords m) (fun v j hj => multiDiff_vanish_at_one G F m v j hj φ G.one)
  have hvan : ∀ m, p ^ n < m → ∀ v, coords m v = F.zero := fun m hm v =>
    multiDiff_zmod_vanish p n hp F hchar m (Nat.le_of_lt hm) v φ G.one
  let z : BarZero G F := ⟨p ^ n, coords, hfr, hvan⟩
  refine ⟨z, ?_, ?_⟩
  · intro m j v x y
    exact multiDiff_split G F m j v x y φ G.one
  · intro g
    unfold betaMap
    change F.add (φ G.one) (fieldSub F (φ (G.mul G.one g)) (φ G.one)) = φ g
    rw [G.one_mul, F.add_comm, field_sub_add_cancel]

/-! ### Section 4: Finite p-group Z/p^n Z in Characteristic != p (Part 3) -/

private theorem zmod_hom_zero_of_char_ne (p n : Nat) (hp : 2 ≤ p) (F : FieldObj)
    (hchar : fieldNatCast F p ≠ F.zero) (h : (zModGroup p n hp).G → F.K)
    (hadd : ∀ x y, h ((zModGroup p n hp).mul x y) = F.add (h x) (h y)) :
    ∀ x, h x = F.zero := by
  have h0 : h (zModGroup p n hp).one = F.zero := by
    have h1 := hadd (zModGroup p n hp).one (zModGroup p n hp).one
    rw [(zModGroup p n hp).one_mul] at h1
    apply field_add_left_cancel F (a := h (zModGroup p n hp).one)
    rw [field_add_zero]; exact h1.symm
  have hmul : ∀ (k : Nat) (x : Fin (p ^ n)),
      h ⟨(k * x.val) % (p ^ n), Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩ =
        F.mul (fieldNatCast F k) (h x) := by
    intro k x; induction k with
    | zero =>
      have harg : (⟨(0 * x.val) % p ^ n, Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩ : Fin (p ^ n)) =
          (zModGroup p n hp).one := Fin.ext (show (0 * x.val) % p ^ n = 0 by simp)
      rw [harg, h0]
      exact (field_zero_mul F _).symm
    | succ k ih =>
      have heq : (⟨((k + 1) * x.val) % p ^ n, Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩ : Fin (p ^ n)) =
          (zModGroup p n hp).mul
            ⟨(k * x.val) % p ^ n, Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩ x := by
        apply Fin.ext
        show ((k + 1) * x.val) % p ^ n = ((k * x.val) % p ^ n + x.val) % p ^ n
        rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
      rw [heq]
      exact (hadd _ _).trans (by
        rw [ih]
        show F.add (F.mul (fieldNatCast F k) (h x)) (h x) =
             F.mul (F.add (fieldNatCast F k) F.one) (h x)
        rw [field_right_distrib, F.one_mul])
  intro x
  have hpn := hmul (p ^ n) x
  have hmod : (p ^ n * x.val) % (p ^ n) = 0 := Nat.mul_mod_right (p ^ n) x.val
  have hzero_arg : (⟨(p ^ n * x.val) % p ^ n, Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩ : Fin (p ^ n)) =
      (zModGroup p n hp).one := Fin.ext hmod
  rw [hzero_arg, h0] at hpn
  exact field_mul_eq_zero F hpn.symm (field_natCast_pow_ne_zero F hchar n)

private theorem part3_zmod_char_ne (p : Nat) (hp : IsPrime p) (n : Nat) (hn : 1 ≤ n)
    (F : FieldObj) (hchar : fieldNatCast F p ≠ F.zero) :
    (∀ z : BarZero (zModGroup p n hp.1) F, IsBarZeroCocycle z →
      ∀ g, betaMap z g = betaMap z (zModGroup p n hp.1).one) ∧
    (∃ φ : (zModGroup p n hp.1).G → F.K,
      ∀ z : BarZero (zModGroup p n hp.1) F, IsBarZeroCocycle z →
        ¬ (∀ g, betaMap z g = φ g)) := by
  let G := zModGroup p n hp.1
  have hconst : ∀ z : BarZero G F, IsBarZeroCocycle z → ∀ g, betaMap z g = betaMap z G.one := by
    intro z hcoc
    have hdown : ∀ k : Nat, ∀ m : Nat, z.bound + 1 - k ≤ m → 1 ≤ m → ∀ v, z.coords m v = F.zero := by
      intro k; induction k with
      | zero =>
        intro m hm _ v
        exact z.vanish_above m (by omega) v
      | succ k ih =>
        intro m hm hm1 v
        by_cases hgt : z.bound + 1 - k ≤ m
        · exact ih m hgt hm1 v
        · have hnext : ∀ w, z.coords (m + 1) w = F.zero := ih (m + 1) (by omega) (by omega)
          let j0 : Fin m := ⟨0, by omega⟩
          let h : G.G → F.K := fun x => z.coords m (tupleUpdate v j0 x)
          have hadd : ∀ x y, h (G.mul x y) = F.add (h x) (h y) := by
            intro x y
            have hc := hcoc m j0 v x y
            rw [hnext] at hc
            have h1 := field_eq_of_sub_eq_zero F hc.symm
            calc h (G.mul x y)
                = F.add (fieldSub F (h (G.mul x y)) (h x)) (h x) := (field_sub_add_cancel F _ _).symm
              _ = F.add (h y) (h x) := by rw [h1]
              _ = F.add (h x) (h y) := F.add_comm _ _
          have hv0 := zmod_hom_zero_of_char_ne p n hp.1 F hchar h hadd (v j0)
          have hupd : tupleUpdate v j0 (v j0) = v := by
            funext i; unfold tupleUpdate; split
            · rename_i heq; rw [heq]
            · rfl
          dsimp only [h] at hv0
          rw [hupd] at hv0
          exact hv0
    have h1zero : ∀ g, z.coords 1 (fun _ => g) = F.zero :=
      fun g => hdown z.bound 1 (by omega) (Nat.le_refl 1) (fun _ => g)
    intro g
    unfold betaMap
    rw [h1zero g, h1zero G.one]
  refine ⟨hconst, ?_⟩
  let φ : G.G → F.K := fun g => if g.val = 0 then F.one else F.zero
  refine ⟨φ, fun z hcoc heq => ?_⟩
  have hp_lt : 1 < p ^ n := by
    have h1 : 2 ^ 1 ≤ p ^ n := by
      have hp2 : 2 ≤ p := hp.1
      have hpow_mono : ∀ k, 1 ≤ k → 2 ≤ p ^ k := by
        intro k hk; cases k with
        | zero => omega
        | succ k' =>
          rw [Nat.pow_succ]
          have hpos : 1 ≤ p ^ k' := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp2)
          have := Nat.mul_le_mul_right p hpos
          omega
      exact hpow_mono n hn
    omega
  let g1 : G.G := ⟨1, hp_lt⟩
  have hval1 := heq g1
  have hval0 := heq G.one
  rw [hconst z hcoc g1, hval0] at hval1
  dsimp only [φ, g1, G, zModGroup] at hval1
  simp only [↓reduceIte, Nat.one_ne_zero] at hval1
  exact F.zero_ne_one hval1.symm

/-! ### Section 5: Constructive p-adic Integers Z_p in Characteristic p (Part 4) -/

private def padicOfNat (p : Nat) (hp : 2 ≤ p) (a : Nat) : PadicInt p where
  coeff := fun n =>
    ⟨a % (p ^ (n + 1)), Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩
  compat := fun n => by
    show (a % p ^ (n + 2)) % p ^ (n + 1) = a % p ^ (n + 1)
    exact Nat.mod_mod_of_dvd a ⟨p, Nat.pow_succ p (n + 1)⟩

private def padicMulNat (p : Nat) (hp : 2 ≤ p) : Nat → PadicInt p → PadicInt p
  | 0, _ => (padicGroup p hp).one
  | k + 1, x => (padicGroup p hp).mul (padicMulNat p hp k x) x

private theorem padicMulNat_coeff (p : Nat) (hp : 2 ≤ p) (k : Nat) (x : PadicInt p) (n : Nat) :
    ((padicMulNat p hp k x).coeff n).val = (k * (x.coeff n).val) % (p ^ (n + 1)) := by
  induction k with
  | zero => show 0 = (0 * (x.coeff n).val) % p ^ (n + 1); simp
  | succ k ih =>
    show (((padicMulNat p hp k x).coeff n).val + (x.coeff n).val) % p ^ (n + 1) =
         ((k + 1) * (x.coeff n).val) % p ^ (n + 1)
    rw [ih, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]

private theorem padicMulNat_mul (p : Nat) (hp : 2 ≤ p) (a b : Nat) (x : PadicInt p) :
    padicMulNat p hp (a * b) x = padicMulNat p hp a (padicMulNat p hp b x) := by
  cases x with | mk coeff compat =>
  have heq : ∀ n, ((padicMulNat p hp (a * b) ⟨coeff, compat⟩).coeff n).val =
                  ((padicMulNat p hp a (padicMulNat p hp b ⟨coeff, compat⟩)).coeff n).val := fun n => by
    rw [padicMulNat_coeff, padicMulNat_coeff, padicMulNat_coeff, Nat.mul_mod_mod, Nat.mul_assoc]
  cases h1 : padicMulNat p hp (a * b) ⟨coeff, compat⟩ with | mk c1 _ =>
  cases h2 : padicMulNat p hp a (padicMulNat p hp b ⟨coeff, compat⟩) with | mk c2 _ =>
  congr; funext n; apply Fin.ext
  have h := heq n; rw [h1, h2] at h; exact h

private theorem padicMulNat_add (p : Nat) (hp : 2 ≤ p) (k : Nat) (x y : PadicInt p) :
    padicMulNat p hp k ((padicGroup p hp).mul x y) =
      (padicGroup p hp).mul (padicMulNat p hp k x) (padicMulNat p hp k y) := by
  have heq : ∀ n, ((padicMulNat p hp k ((padicGroup p hp).mul x y)).coeff n).val =
                  (((padicGroup p hp).mul (padicMulNat p hp k x) (padicMulNat p hp k y)).coeff n).val := fun n => by
    have h1 := padicMulNat_coeff p hp k ((padicGroup p hp).mul x y) n
    exact h1.trans (by
      change (k * (((x.coeff n).val + (y.coeff n).val) % p ^ (n + 1))) % p ^ (n + 1) =
             (((padicMulNat p hp k x).coeff n).val + ((padicMulNat p hp k y).coeff n).val) % p ^ (n + 1)
      rw [padicMulNat_coeff, padicMulNat_coeff, Nat.mul_mod_mod, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod])
  cases h1 : padicMulNat p hp k ((padicGroup p hp).mul x y) with | mk c1 _ =>
  cases h2 : (padicGroup p hp).mul (padicMulNat p hp k x) (padicMulNat p hp k y) with | mk c2 _ =>
  congr; funext n; apply Fin.ext
  have h := heq n; rw [h1, h2] at h; exact h

/-- Constructive division by p in Z_p: if x ≡ 0 (mod p), then x = p * y for a unique y in Z_p. -/
private theorem padic_div_p (p : Nat) (hp : 2 ≤ p) (x : PadicInt p)
    (hx : (x.coeff 0).val = 0) : ∃ y : PadicInt p, padicMulNat p hp p y = x := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp
  let y : PadicInt p := {
    coeff := fun n =>
      ⟨(x.coeff (n + 1)).val / p, by
        rw [Nat.div_lt_iff_lt_mul hp0, ← Nat.pow_succ]
        exact (x.coeff (n + 1)).isLt⟩
    compat := fun n => by
      let a := (x.coeff (n + 1)).val
      let b := (x.coeff (n + 2)).val
      have hc : b % p ^ (n + 2) = a := x.compat (n + 1)
      have hdiv : b = p ^ (n + 2) * (b / p ^ (n + 2)) + a := by
        rw [← hc]; exact (Nat.div_add_mod _ _).symm
      have hpow : p ^ (n + 2) = p * p ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv' : b = p * (p ^ (n + 1) * (b / p ^ (n + 2))) + a := by
        calc b = p ^ (n + 2) * (b / p ^ (n + 2)) + a := hdiv
          _ = p * (p ^ (n + 1) * (b / p ^ (n + 2))) + a := by rw [hpow, Nat.mul_assoc]
      show (b / p) % p ^ (n + 1) = a / p
      rw [hdiv', Nat.mul_add_div hp0, Nat.mul_add_mod]
      have hlt : (x.coeff (n + 1)).val / p < p ^ (n + 1) := by
        rw [Nat.div_lt_iff_lt_mul hp0, ← Nat.pow_succ]
        exact (x.coeff (n + 1)).isLt
      exact Nat.mod_eq_of_lt hlt
  }
  refine ⟨y, ?_⟩
  have hmodp : ∀ n, (x.coeff n).val % p = 0 := by
    intro n; induction n with
    | zero => rw [hx, Nat.zero_mod]
    | succ n ih =>
      have hdvd : p ∣ p ^ (n + 1) := ⟨p ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      have hc := x.compat n
      rw [← ih, ← hc, Nat.mod_mod_of_dvd _ hdvd]
  have heq : ∀ n, ((padicMulNat p hp p y).coeff n).val = (x.coeff n).val := fun n => by
    rw [padicMulNat_coeff]
    show (p * ((x.coeff (n + 1)).val / p)) % p ^ (n + 1) = (x.coeff n).val
    have hmul : p * ((x.coeff (n + 1)).val / p) = (x.coeff (n + 1)).val := by
      have hdm := Nat.div_add_mod (x.coeff (n + 1)).val p
      rw [hmodp (n + 1), Nat.add_zero] at hdm
      exact hdm
    rw [hmul, x.compat n]
  cases h1 : padicMulNat p hp p y with | mk c1 _ =>
  cases x with | mk cx _ =>
  congr; funext n; apply Fin.ext
  have h := heq n; rw [h1] at h; exact h

/-- Constructive division by p^{k+1} in Z_p: if x.coeff k = 0, then x = p^{k+1} * y. -/
private theorem padic_div_pow_p (p : Nat) (hp : 2 ≤ p) :
    ∀ (k : Nat) (x : PadicInt p), (x.coeff k).val = 0 →
      ∃ y : PadicInt p, padicMulNat p hp (p ^ (k + 1)) y = x
  | 0, x, hx => by
    rw [Nat.pow_one]
    exact padic_div_p p hp x hx
  | k + 1, x, hx => by
    have hx0 : (x.coeff 0).val = 0 := by
      have h0 : ∀ m, (x.coeff m).val = 0 → (x.coeff 0).val = 0 := by
        intro m; induction m with
        | zero => intro h; exact h
        | succ m ih =>
          intro hm; apply ih
          rw [← x.compat m, hm, Nat.zero_mod]
      exact h0 (k + 1) hx
    rcases padic_div_p p hp x hx0 with ⟨y1, hy1⟩
    have hy1_k : (y1.coeff k).val = 0 := by
      have hc := congrArg (fun z : PadicInt p => (z.coeff (k + 1)).val) hy1
      rw [padicMulNat_coeff, hx] at hc
      have hlt : (y1.coeff (k + 1)).val < p ^ (k + 2) := (y1.coeff (k + 1)).isLt
      have hpow : p ^ (k + 2) = p * p ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdvd : p ^ (k + 1) ∣ (y1.coeff (k + 1)).val := by
        let a := (y1.coeff (k + 1)).val
        have h1 : p ^ (k + 2) ∣ p * a := Nat.dvd_of_mod_eq_zero hc
        rcases h1 with ⟨q, hq⟩
        rw [hpow, Nat.mul_assoc] at hq
        have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp
        exact ⟨q, Nat.eq_of_mul_eq_mul_left hp0 hq⟩
      rw [← y1.compat k]
      exact Nat.mod_eq_zero_of_dvd hdvd
    rcases padic_div_pow_p p hp k y1 hy1_k with ⟨y2, hy2⟩
    refine ⟨y2, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm, padicMulNat_mul, hy2, hy1]

private theorem padic_add_hom_vanish_p (p : Nat) (hp : 2 ≤ p) (F : FieldObj)
    (hchar : fieldNatCast F p = F.zero) (h : PadicInt p → F.K)
    (hadd : ∀ x y, h ((padicGroup p hp).mul x y) = F.add (h x) (h y)) :
    ∀ x, h (padicMulNat p hp p x) = F.zero := by
  have h0 : h (padicGroup p hp).one = F.zero := by
    have h1 := hadd (padicGroup p hp).one (padicGroup p hp).one
    rw [(padicGroup p hp).one_mul] at h1
    apply field_add_left_cancel F (a := h (padicGroup p hp).one)
    rw [field_add_zero]; exact h1.symm
  have hmul : ∀ k x, h (padicMulNat p hp k x) = F.mul (fieldNatCast F k) (h x) := by
    intro k x; induction k with
    | zero => change h (padicGroup p hp).one = F.mul F.zero (h x); rw [h0, field_zero_mul]
    | succ k ih =>
      show h ((padicGroup p hp).mul (padicMulNat p hp k x) x) =
           F.mul (F.add (fieldNatCast F k) F.one) (h x)
      exact (hadd (padicMulNat p hp k x) x).trans (by rw [ih, field_right_distrib, F.one_mul])
  intro x
  rw [hmul p x, hchar, field_zero_mul]

private theorem part4_padic_char_p (p : Nat) (hp : IsPrime p) (F : FieldObj)
    (hchar : fieldNatCast F p = F.zero) :
    (∀ φ : PadicInt p → F.K,
      (∃ z : BarZero (padicGroup p hp.1) F,
        IsBarZeroCocycle z ∧ ∀ x, betaMap z x = φ x) ↔
      IsLocallyConstant p F φ) ∧
    (∃ φ : PadicInt p → F.K,
      ∀ z : BarZero (padicGroup p hp.1) F, IsBarZeroCocycle z →
        ¬ (∀ x, betaMap z x = φ x)) := by
  let Gp := padicGroup p hp.1
  have hiff : ∀ φ : PadicInt p → F.K,
      (∃ z : BarZero Gp F, IsBarZeroCocycle z ∧ ∀ x, betaMap z x = φ x) ↔
      IsLocallyConstant p F φ := by
    intro φ
    constructor
    · -- Direction (→): bar cocycle of bound B is constant mod p^{B+1}
      rintro ⟨z, hcoc, hbeta⟩
      have hinv : ∀ (k : Nat) (m : Nat), z.bound + 1 - k ≤ m → 1 ≤ m →
          ∀ (v : Fin m → PadicInt p) (j : Fin m) (u : PadicInt p),
            z.coords m (tupleUpdate v j (Gp.mul (padicMulNat p hp.1 (p ^ k) u) (v j))) =
              z.coords m v := by
        intro k; induction k with
        | zero =>
          intro m hm _ v j u
          exact (z.vanish_above m (by omega) _).trans (z.vanish_above m (by omega) v).symm
        | succ k ih =>
          intro m hm hm1 v j u
          by_cases hgt : z.bound + 1 - k ≤ m
          · have h1 := ih m hgt hm1 v j (padicMulNat p hp.1 p u)
            rw [Nat.pow_succ, padicMulNat_mul]
            exact h1
          · -- m = z.bound - k, so m + 1 >= z.bound + 1 - k, hence coords (m + 1) is p^k-invariant!
            have hm_next : z.bound + 1 - k ≤ m + 1 := by omega
            have hsplit_zero : ∀ (w y : PadicInt p),
                z.coords (m + 1) (tupleSplit v j (padicMulNat p hp.1 (p ^ k) w) y) = F.zero := by
              intro w y
              let j' : Fin (m + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
              let base := tupleSplit v j Gp.one y
              have hbase_j : base j' = Gp.one := by
                dsimp only [base, j', tupleSplit]
                have hnot : ¬ (j.val < j.val) := Nat.lt_irrefl _
                simp only [hnot, ↓reduceDIte]
                exact if_pos trivial
              have hupd_eq : tupleUpdate base j' (Gp.mul (padicMulNat p hp.1 (p ^ k) w) (base j')) =
                  tupleSplit v j (padicMulNat p hp.1 (p ^ k) w) y := by
                rw [hbase_j]
                have hmul1 : Gp.mul (padicMulNat p hp.1 (p ^ k) w) Gp.one = padicMulNat p hp.1 (p ^ k) w := Gp.mul_one _
                rw [hmul1]
                funext i; unfold tupleUpdate; dsimp only [base, j', tupleSplit]
                by_cases hij : i.val = j.val
                · have hieq : i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext hij
                  have hnot : ¬ (j.val < j.val) := Nat.lt_irrefl _
                  simp only [hieq, ↓reduceIte, hnot, ↓reduceDIte]
                · have hine : i ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun h => hij (congrArg Fin.val h)
                  simp only [hine, ↓reduceIte]
                  split
                  · rfl
                  · simp only [hij, ↓reduceIte]
              exact (congrArg (z.coords (m + 1)) hupd_eq.symm).trans
                ((ih (m + 1) hm_next (by omega) base j' w).trans
                  (finite_rank_vanish_at_one (z.finite_rank (m + 1)) base j' hbase_j))
            have hadd_shift : ∀ (w y : PadicInt p),
                z.coords m (tupleUpdate v j (Gp.mul (padicMulNat p hp.1 (p ^ k) w) y)) =
                  F.add (z.coords m (tupleUpdate v j (padicMulNat p hp.1 (p ^ k) w)))
                        (z.coords m (tupleUpdate v j y)) := by
              intro w y
              have hc := hcoc m j v (padicMulNat p hp.1 (p ^ k) w) y
              rw [hsplit_zero w y] at hc
              have h1 := field_eq_of_sub_eq_zero F hc.symm
              calc z.coords m (tupleUpdate v j (Gp.mul (padicMulNat p hp.1 (p ^ k) w) y))
                  = F.add (fieldSub F (z.coords m (tupleUpdate v j (Gp.mul (padicMulNat p hp.1 (p ^ k) w) y)))
                                      (z.coords m (tupleUpdate v j (padicMulNat p hp.1 (p ^ k) w))))
                          (z.coords m (tupleUpdate v j (padicMulNat p hp.1 (p ^ k) w))) := (field_sub_add_cancel F _ _).symm
                _ = F.add (z.coords m (tupleUpdate v j y))
                          (z.coords m (tupleUpdate v j (padicMulNat p hp.1 (p ^ k) w))) := by rw [h1]
                _ = F.add (z.coords m (tupleUpdate v j (padicMulNat p hp.1 (p ^ k) w)))
                          (z.coords m (tupleUpdate v j y)) := F.add_comm _ _
            let h : PadicInt p → F.K := fun w => z.coords m (tupleUpdate v j (padicMulNat p hp.1 (p ^ k) w))
            have hadd_h : ∀ w1 w2, h (Gp.mul w1 w2) = F.add (h w1) (h w2) := by
              intro w1 w2
              dsimp only [h]
              have hma : padicMulNat p hp.1 (p ^ k) (Gp.mul w1 w2) =
                  Gp.mul (padicMulNat p hp.1 (p ^ k) w1) (padicMulNat p hp.1 (p ^ k) w2) :=
                padicMulNat_add p hp.1 (p ^ k) w1 w2
              exact (congrArg (fun a => z.coords m (tupleUpdate v j a)) hma).trans
                (hadd_shift w1 (padicMulNat p hp.1 (p ^ k) w2))
            have hvp : z.coords m (tupleUpdate v j (padicMulNat p hp.1 (p ^ (k + 1)) u)) = F.zero := by
              rw [Nat.pow_succ, padicMulNat_mul]
              exact padic_add_hom_vanish_p p hp.1 F hchar h hadd_h u
            have hstep := hadd_shift (padicMulNat p hp.1 p u) (v j)
            have hpeq : padicMulNat p hp.1 (p ^ k) (padicMulNat p hp.1 p u) =
                padicMulNat p hp.1 (p ^ (k + 1)) u := by
              rw [Nat.pow_succ, padicMulNat_mul]
            rw [hpeq] at hstep
            have hupd_v : tupleUpdate v j (v j) = v := by
              funext i; unfold tupleUpdate; split
              · rename_i heq; rw [heq]
              · rfl
            rw [hvp, F.zero_add] at hstep
            exact hstep.trans (congrArg (z.coords m) hupd_v)
      -- Apply hinv at k = z.bound + 1, m = 1!
      refine ⟨z.bound, fun x y hxy => ?_⟩
      let d := Gp.mul x (Gp.inv y)
      have hd_coeff : (d.coeff z.bound).val = 0 := by
        show ((x.coeff z.bound).val + (p ^ (z.bound + 1) - (y.coeff z.bound).val) % p ^ (z.bound + 1)) % p ^ (z.bound + 1) = 0
        rw [hxy, Nat.add_mod_mod, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt (y.coeff z.bound).isLt), Nat.mod_self]
      rcases padic_div_pow_p p hp.1 z.bound d hd_coeff with ⟨u, hu⟩
      have hx_eq : x = Gp.mul (padicMulNat p hp.1 (p ^ (z.bound + 1)) u) y := by
        rw [hu]
        dsimp only [d]
        have hmul_inv : Gp.mul (Gp.inv y) y = Gp.one := Gp.mul_left_inv y
        exact (Gp.mul_one x).symm.trans ((congrArg (Gp.mul x) hmul_inv.symm).trans (Gp.mul_assoc x (Gp.inv y) y).symm)
      rw [← hbeta x, ← hbeta y]
      unfold betaMap
      congr 1
      have h1 := hinv (z.bound + 1) 1 (by omega) (Nat.le_refl 1) (fun _ => y) ⟨0, Nat.zero_lt_one⟩ u
      have hupd : tupleUpdate (fun _ : Fin 1 => y) ⟨0, Nat.zero_lt_one⟩ (Gp.mul (padicMulNat p hp.1 (p ^ (z.bound + 1)) u) y) =
          fun _ => x := by
        funext i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        rw [hi]; unfold tupleUpdate; simp only [↓reduceIte, ← hx_eq]
      exact (congrArg (z.coords 1) hupd).symm.trans h1
    · -- Direction (←): pull back from Z / p^{n+1} Z
      rintro ⟨n, hlc⟩
      let Gn := zModGroup p (n + 1) hp.1
      let φn : Gn.G → F.K := fun a => φ (padicOfNat p hp.1 a.val)
      rcases part2_zmod_char_p p hp (n + 1) (Nat.succ_pos n) F hchar φn with ⟨zn, hcoc_n, hbeta_n⟩
      let π : PadicInt p → Gn.G := fun x => x.coeff n
      have hπ_one : π Gp.one = Gn.one := rfl
      have hπ_mul : ∀ x y, π (Gp.mul x y) = Gn.mul (π x) (π y) := fun _ _ => rfl
      let z : BarZero Gp F := {
        bound := zn.bound
        coords := fun m v => zn.coords m (fun i => π (v i))
        finite_rank := fun m => by
          rcases zn.finite_rank m with ⟨r, c, fac, hnorm, heq⟩
          refine ⟨r, c, fun i j x => fac i j (π x), ?_, ?_⟩
          · intro i j; exact (congrArg (fac i j) hπ_one).trans (hnorm i j)
          · intro v; exact heq (fun i => π (v i))
        vanish_above := fun m hm v => zn.vanish_above m hm (fun i => π (v i))
      }
      refine ⟨z, ?_, ?_⟩
      · intro m j v x y
        have hsplit : (fun i : Fin (m + 1) => π (tupleSplit v j x y i)) =
            tupleSplit (fun i => π (v i)) j (π x) (π y) := by
          funext i; unfold tupleSplit
          by_cases h1 : i.val < j.val
          · simp only [h1, ↓reduceDIte]
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : i.val = j.val
            · simp only [h2, ↓reduceIte]
            · simp only [h2, ↓reduceIte]
              by_cases h3 : i.val = j.val + 1
              · simp only [h3, ↓reduceIte]
              · simp only [h3, ↓reduceIte]
        have hupd : ∀ a, (fun i : Fin m => π (tupleUpdate v j a i)) =
            tupleUpdate (fun i => π (v i)) j (π a) := fun a => by
          funext i; unfold tupleUpdate
          by_cases h1 : i = j
          · simp only [h1, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
        show zn.coords (m + 1) (fun i => π (tupleSplit v j x y i)) =
             fieldSub F
               (fieldSub F (zn.coords m (fun i => π (tupleUpdate v j (Gp.mul x y) i)))
                           (zn.coords m (fun i => π (tupleUpdate v j x i))))
               (zn.coords m (fun i => π (tupleUpdate v j y i)))
        rw [hsplit, hupd (Gp.mul x y), hupd x, hupd y, hπ_mul]
        exact hcoc_n m j (fun i => π (v i)) (π x) (π y)
      · intro x
        show F.add (zn.coords 0 (fun i => π (Fin.elim0 i))) (zn.coords 1 (fun _ => π x)) = φ x
        have h0 : (fun i : Fin 0 => π (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
        rw [h0]
        change betaMap zn (π x) = φ x
        rw [hbeta_n (π x)]
        dsimp only [φn, π]
        apply hlc
        apply Fin.ext
        show (x.coeff n).val % p ^ (n + 1) = (x.coeff n).val
        exact Nat.mod_eq_of_lt (x.coeff n).isLt
  refine ⟨hiff, ?_⟩
  -- Non-surjectivity: indicator of 0 in Z_p is not locally constant
  let δ0 : PadicInt p → F.K := fun x =>
    @ite _ (x = Gp.one) (Classical.propDecidable _) F.one F.zero
  refine ⟨δ0, fun z hcoc hbeta => ?_⟩
  have hlc : IsLocallyConstant p F δ0 := (hiff δ0).mp ⟨z, hcoc, hbeta⟩
  rcases hlc with ⟨n, hn⟩
  let x := padicOfNat p hp.1 (p ^ (n + 1))
  have hx_coeff : x.coeff n = Gp.one.coeff n := by
    apply Fin.ext
    show p ^ (n + 1) % p ^ (n + 1) = 0
    exact Nat.mod_self _
  have hval := hn x Gp.one hx_coeff
  have hx_ne : x ≠ Gp.one := by
    intro h
    have hc := congrArg (fun t : PadicInt p => (t.coeff (n + 1)).val) h
    change p ^ (n + 1) % p ^ (n + 2) = 0 at hc
    have hlt : p ^ (n + 1) < p ^ (n + 2) := by
      rw [Nat.pow_succ p (n + 1)]
      have hpos : 0 < p ^ (n + 1) := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1)
      have h1 : p ^ (n + 1) * 1 < p ^ (n + 1) * p :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1) hpos
      simpa [Nat.mul_one] using h1
    rw [Nat.mod_eq_of_lt hlt] at hc
    have hpos : 0 < p ^ (n + 1) := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1)
    omega
  dsimp only [δ0] at hval
  simp only [hx_ne, ↓reduceIte] at hval
  have htrue : @ite F.K ((Gp.one : PadicInt p) = (Gp.one : PadicInt p)) (Classical.propDecidable _) F.one F.zero = F.one :=
    if_pos rfl
  exact F.zero_ne_one (hval.trans htrue)

end OMA.S_mo_394943

theorem OMA.solution : type_of% @OMA.S_mo_394943.main :=
  ⟨⟨OMA.S_mo_394943.prime_2, OMA.S_mo_394943.prime_3, OMA.S_mo_394943.prime_5⟩,
   fun p hp =>
     ⟨⟨OMA.S_mo_394943.fpField p hp, OMA.S_mo_394943.fpField_char p hp⟩,
      ⟨OMA.S_mo_394943.qField, OMA.S_mo_394943.qField_char_zero p hp.1⟩⟩,
   OMA.S_mo_394943.part1_beta_injective,
   OMA.S_mo_394943.part2_zmod_char_p,
   OMA.S_mo_394943.part3_zmod_char_ne,
   OMA.S_mo_394943.part4_padic_char_p⟩
