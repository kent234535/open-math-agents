import OMAStatements.S_mo_434864

namespace OMA.S_mo_434864

/-!
# Proof of `mo-434864` ($L(1, \chi_d)$ for Even $d$)

All helper lemmas are `private` and 100% reachable from `OMA.solution`.
-/

section OrdFieldLemmas

private theorem add_zero (F : OrdField) (a : F.carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem neg_add (F : OrdField) (a : F.carrier) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private theorem mul_one (F : OrdField) (a : F.carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem right_distrib (F : OrdField) (a b c : F.carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem add_left_cancel (F : OrdField) {a b c : F.carrier}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, neg_add, F.zero_add, F.zero_add] at h1
  exact h1

private theorem neg_unique (F : OrdField) {a b : F.carrier} (h : F.add a b = F.zero) :
    b = F.neg a := by
  apply add_left_cancel F (a := a)
  rw [h, F.add_neg]

private theorem neg_neg (F : OrdField) (a : F.carrier) : F.neg (F.neg a) = a :=
  (neg_unique F (neg_add F a)).symm

private theorem mul_zero (F : OrdField) (a : F.carrier) : F.mul a F.zero = F.zero := by
  apply add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, add_zero]

private theorem zero_mul (F : OrdField) (a : F.carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

private theorem mul_neg (F : OrdField) (a b : F.carrier) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply neg_unique F
  rw [← F.left_distrib, F.add_neg, mul_zero]

private theorem neg_mul (F : OrdField) (a b : F.carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

private theorem sub_zero (F : OrdField) (a : F.carrier) : F.sub a F.zero = a := by
  unfold OrdField.sub
  have h0 : F.neg F.zero = F.zero := (neg_unique F (F.zero_add F.zero)).symm
  rw [h0, add_zero]

private theorem sub_add_cancel (F : OrdField) (a b : F.carrier) :
    F.add (F.sub a b) b = a := by
  unfold OrdField.sub
  rw [F.add_assoc, neg_add, add_zero]

private theorem add_sub_cancel (F : OrdField) (a b : F.carrier) :
    F.sub (F.add a b) b = a := by
  unfold OrdField.sub
  rw [F.add_assoc, F.add_neg, add_zero]

private theorem mul_sub (F : OrdField) (a b c : F.carrier) :
    F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  unfold OrdField.sub
  rw [F.left_distrib, mul_neg]

private theorem sub_mul (F : OrdField) (a b c : F.carrier) :
    F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, mul_sub, F.mul_comm c a, F.mul_comm c b]

private theorem inv_one (F : OrdField) : F.inv F.one = F.one := by
  have h := F.mul_inv_cancel F.one F.zero_ne_one.symm
  rw [F.one_mul] at h
  exact h

private theorem inv_unique (F : OrdField) {a b : F.carrier} (ha : a ≠ F.zero)
    (h : F.mul a b = F.one) : b = F.inv a := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, mul_one] at h1
  exact h1

private theorem mul_ne_zero (F : OrdField) {a b : F.carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  have h1 := congrArg (fun x => F.mul (F.inv a) (F.mul x (F.inv b))) h
  rw [zero_mul, mul_zero, F.mul_assoc a b (F.inv b), F.mul_inv_cancel b hb,
      mul_one, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha] at h1
  exact F.zero_ne_one h1.symm

private theorem inv_mul (F : OrdField) {a b : F.carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  symm
  apply inv_unique F (mul_ne_zero F ha hb)
  calc F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b))
      = F.mul (F.mul a (F.inv a)) (F.mul b (F.inv b)) := by
          rw [F.mul_assoc, ← F.mul_assoc b (F.inv a) (F.inv b),
              F.mul_comm b (F.inv a), F.mul_assoc (F.inv a), ← F.mul_assoc]
    _ = F.mul F.one F.one := by rw [F.mul_inv_cancel a ha, F.mul_inv_cancel b hb]
    _ = F.one := F.one_mul F.one

private theorem add_le_add_right (F : OrdField) {a b : F.carrier} (c : F.carrier)
    (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

private theorem sub_nonneg_of_le (F : OrdField) {a b : F.carrier} (h : F.le a b) :
    F.le F.zero (F.sub b a) := by
  have h1 := add_le_add_right F (F.neg a) h
  rw [F.add_neg] at h1
  exact h1

private theorem le_of_sub_nonneg (F : OrdField) {a b : F.carrier}
    (h : F.le F.zero (F.sub b a)) : F.le a b := by
  have h1 := add_le_add_right F a h
  rw [F.zero_add, sub_add_cancel] at h1
  exact h1

private theorem mul_le_mul_of_nonneg_left (F : OrdField) {a b c : F.carrier}
    (hc : F.le F.zero c) (hab : F.le a b) : F.le (F.mul c a) (F.mul c b) := by
  apply le_of_sub_nonneg F
  rw [← mul_sub]
  exact F.mul_nonneg c (F.sub b a) hc (sub_nonneg_of_le F hab)

private theorem mul_le_mul_of_nonneg_right (F : OrdField) {a b c : F.carrier}
    (hc : F.le F.zero c) (hab : F.le a b) : F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left F hc hab

private theorem zero_le_one (F : OrdField) : F.le F.zero F.one := by
  cases F.le_total F.zero F.one with
  | inl h => exact h
  | inr h =>
    have hneg : F.le F.zero (F.neg F.one) := by
      have h1 := add_le_add_right F (F.neg F.one) h
      rw [F.add_neg, F.zero_add] at h1
      exact h1
    have hsq := F.mul_nonneg _ _ hneg hneg
    rw [neg_mul, mul_neg, neg_neg, F.one_mul] at hsq
    exact hsq

private theorem lt_of_lt_of_le (F : OrdField) {a b c : F.carrier}
    (hab : F.lt a b) (hbc : F.le b c) : F.lt a c :=
  ⟨F.le_trans _ _ _ hab.1 hbc, fun heq => hab.2 (F.le_antisymm _ _ hab.1 (heq ▸ hbc))⟩

private theorem ofNat_le_succ (F : OrdField) (n : Nat) :
    F.le (F.ofNat n) (F.ofNat (n + 1)) := by
  show F.le (F.ofNat n) (F.add (F.ofNat n) F.one)
  have h := F.add_le_add_left F.zero F.one (F.ofNat n) (zero_le_one F)
  rw [add_zero] at h
  exact h

private theorem ofNat_lt_succ (F : OrdField) (n : Nat) :
    F.lt (F.ofNat n) (F.ofNat (n + 1)) := by
  refine ⟨ofNat_le_succ F n, fun heq => F.zero_ne_one ?_⟩
  have h1 : F.add (F.ofNat n) F.zero = F.add (F.ofNat n) F.one := by
    rw [add_zero]
    exact heq
  exact add_left_cancel F h1

private theorem ofNat_le_ofNat (F : OrdField) {m n : Nat} (h : m ≤ n) :
    F.le (F.ofNat m) (F.ofNat n) := by
  induction h with
  | refl => exact F.le_refl _
  | step _ ih => exact F.le_trans _ _ _ ih (ofNat_le_succ F _)

private theorem ofNat_lt_ofNat (F : OrdField) {m n : Nat} (h : m < n) :
    F.lt (F.ofNat m) (F.ofNat n) :=
  lt_of_lt_of_le F (ofNat_lt_succ F m) (ofNat_le_ofNat F h)

private theorem ofNat_add (F : OrdField) (m n : Nat) :
    F.ofNat (m + n) = F.add (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [OrdField.ofNat, add_zero]
  | succ k ih =>
    show F.add (F.ofNat (m + k)) F.one = F.add (F.ofNat m) (F.add (F.ofNat k) F.one)
    rw [ih, F.add_assoc]

private theorem ofNat_mul (F : OrdField) (m n : Nat) :
    F.ofNat (m * n) = F.mul (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [OrdField.ofNat, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    show F.add (F.mul (F.ofNat m) (F.ofNat k)) (F.ofNat m) =
         F.mul (F.ofNat m) (F.add (F.ofNat k) F.one)
    rw [F.left_distrib, mul_one]

private theorem ofNat_pos (F : OrdField) {n : Nat} (hn : 0 < n) :
    F.lt F.zero (F.ofNat n) :=
  ofNat_lt_ofNat F hn

private theorem ofNat_ne_zero (F : OrdField) {n : Nat} (hn : 0 < n) :
    F.ofNat n ≠ F.zero :=
  fun h => (ofNat_pos F hn).2 h.symm

private theorem ofNat_sub_one (F : OrdField) {p : Nat} (hp : 1 ≤ p) :
    F.sub (F.ofNat p) F.one = F.ofNat (p - 1) := by
  cases p with
  | zero => omega
  | succ k =>
    show F.sub (F.add (F.ofNat k) F.one) F.one = F.ofNat k
    exact add_sub_cancel F (F.ofNat k) F.one

private theorem inv_nonneg_of_pos (F : OrdField) {a : F.carrier} (ha : F.lt F.zero a) :
    F.le F.zero (F.inv a) := by
  cases F.le_total F.zero (F.inv a) with
  | inl h => exact h
  | inr h =>
    have hneg : F.le F.zero (F.neg (F.inv a)) := by
      have h1 := add_le_add_right F (F.neg (F.inv a)) h
      rw [F.add_neg, F.zero_add] at h1
      exact h1
    have hp := F.mul_nonneg a (F.neg (F.inv a)) ha.1 hneg
    rw [mul_neg, F.mul_inv_cancel a ha.2.symm] at hp
    have h1 := add_le_add_right F F.one hp
    rw [F.zero_add, neg_add] at h1
    exact False.elim (F.zero_ne_one (F.le_antisymm _ _ (zero_le_one F) h1))

private theorem le_of_mul_pos_le (F : OrdField) {a b d : F.carrier}
    (hd : F.lt F.zero d) (h : F.le (F.mul a d) (F.mul b d)) : F.le a b := by
  have h1 := mul_le_mul_of_nonneg_right F (inv_nonneg_of_pos F hd) h
  rw [F.mul_assoc, F.mul_assoc, F.mul_inv_cancel d hd.2.symm, mul_one, mul_one] at h1
  exact h1

private theorem lt_of_mul_pos_lt (F : OrdField) {a b d : F.carrier}
    (hd : F.lt F.zero d) (h : F.lt (F.mul a d) (F.mul b d)) : F.lt a b :=
  ⟨le_of_mul_pos_le F hd h.1, fun heq => h.2 (by rw [heq])⟩

private theorem ofInt_zero (F : OrdField) : F.ofInt 0 = F.zero := rfl

private theorem ofInt_one (F : OrdField) : F.ofInt 1 = F.one := F.zero_add F.one

private theorem ofInt_neg_one (F : OrdField) : F.ofInt (-1) = F.neg F.one := by
  show F.neg (F.ofNat 1) = F.neg F.one
  rw [show F.ofNat 1 = F.one from F.zero_add F.one]

end OrdFieldLemmas

section Part1EulerFactor

private theorem sub_ofInt_eq (F : OrdField) {p : Nat} (hp : 2 ≤ p) :
    F.sub (F.ofNat p) (F.ofInt (-1)) = F.ofNat (p + 1) ∧
    F.sub (F.ofNat p) (F.ofInt 0) = F.ofNat p ∧
    F.sub (F.ofNat p) (F.ofInt 1) = F.ofNat (p - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ofInt_neg_one]
    unfold OrdField.sub
    rw [neg_neg]
    rfl
  · rw [ofInt_zero, sub_zero]
  · rw [ofInt_one]
    exact ofNat_sub_one F (by omega)

private theorem eulerFactor_inv (F : OrdField) (p : Nat) (eps : Int)
    (hp : 2 ≤ p) (heps : IsQuadCharVal eps) :
    F.mul (F.sub F.one (F.mul (F.ofInt eps) (F.inv (F.ofNat p)))) (eulerFactor F p eps) = F.one := by
  have hpne : F.ofNat p ≠ F.zero := ofNat_ne_zero F (by omega)
  have hsub_ne : F.sub (F.ofNat p) (F.ofInt eps) ≠ F.zero := by
    have h3 := sub_ofInt_eq F hp
    rcases heps with rfl | rfl | rfl
    · rw [h3.1]; exact ofNat_ne_zero F (by omega)
    · rw [h3.2.1]; exact hpne
    · rw [h3.2.2]; exact ofNat_ne_zero F (by omega)
  have h1 : F.sub F.one (F.mul (F.ofInt eps) (F.inv (F.ofNat p))) =
      F.mul (F.sub (F.ofNat p) (F.ofInt eps)) (F.inv (F.ofNat p)) := by
    rw [sub_mul, F.mul_inv_cancel _ hpne]
  unfold eulerFactor
  rw [h1, F.mul_assoc, ← F.mul_assoc (F.inv (F.ofNat p)) (F.ofNat p),
      F.mul_comm (F.inv (F.ofNat p)) (F.ofNat p), F.mul_inv_cancel _ hpne,
      F.one_mul, F.mul_inv_cancel _ hsub_ne]

private theorem eulerFactor_zero (F : OrdField) (p : Nat) (hp : 2 ≤ p) :
    eulerFactor F p 0 = F.one := by
  unfold eulerFactor
  rw [(sub_ofInt_eq F hp).2.1]
  exact F.mul_inv_cancel _ (ofNat_ne_zero F (by omega))

private theorem eulerFactor_mono (F : OrdField) (p : Nat) (hp : 2 ≤ p) :
    F.lt F.zero (eulerFactor F p (-1)) ∧
    F.lt (eulerFactor F p (-1)) (eulerFactor F p 0) ∧
    eulerFactor F p 0 = F.one ∧
    F.lt (eulerFactor F p 0) (eulerFactor F p 1) := by
  have h3 := sub_ofInt_eq F hp
  have h0 : eulerFactor F p 0 = F.one := eulerFactor_zero F p hp
  have hpp1_pos : F.lt F.zero (F.ofNat (p + 1)) := ofNat_pos F (by omega)
  have hpm1_pos : F.lt F.zero (F.ofNat (p - 1)) := ofNat_pos F (by omega)
  have hneg_mul : F.mul (eulerFactor F p (-1)) (F.ofNat (p + 1)) = F.ofNat p := by
    unfold eulerFactor
    rw [h3.1, F.mul_assoc, F.mul_comm (F.inv (F.ofNat (p + 1))) (F.ofNat (p + 1)),
        F.mul_inv_cancel _ hpp1_pos.2.symm, mul_one]
  have hpos_mul : F.mul (eulerFactor F p 1) (F.ofNat (p - 1)) = F.ofNat p := by
    unfold eulerFactor
    rw [h3.2.2, F.mul_assoc, F.mul_comm (F.inv (F.ofNat (p - 1))) (F.ofNat (p - 1)),
        F.mul_inv_cancel _ hpm1_pos.2.symm, mul_one]
  refine ⟨?_, ?_, h0, ?_⟩
  · apply lt_of_mul_pos_lt F hpp1_pos
    rw [zero_mul, hneg_mul]
    exact ofNat_pos F (by omega)
  · rw [h0]
    apply lt_of_mul_pos_lt F hpp1_pos
    rw [hneg_mul, F.one_mul]
    exact ofNat_lt_ofNat F (by omega)
  · rw [h0]
    apply lt_of_mul_pos_lt F hpm1_pos
    rw [F.one_mul, hpos_mul]
    exact ofNat_lt_ofNat F (by omega)

private theorem eulerFactor_two_one (F : OrdField) :
    eulerFactor F 2 1 = F.ofNat 2 := by
  unfold eulerFactor
  have hsub : F.sub (F.ofNat 2) (F.ofInt 1) = F.one := by
    rw [(sub_ofInt_eq F (p := 2) (by omega)).2.2]
    exact F.zero_add F.one
  rw [hsub, inv_one, mul_one]

private theorem kroneckerAt2_eval (F : OrdField) (d : Nat) :
    (d % 2 = 0 → kroneckerAt2 d = 0 ∧ eulerFactor F 2 (kroneckerAt2 d) = F.one) ∧
    ((d % 8 = 1 ∨ d % 8 = 7) → kroneckerAt2 d = 1 ∧ eulerFactor F 2 (kroneckerAt2 d) = F.ofNat 2) ∧
    ((d % 8 = 3 ∨ d % 8 = 5) → kroneckerAt2 d = -1 ∧
      F.mul (eulerFactor F 2 (kroneckerAt2 d)) (F.ofNat 3) = F.ofNat 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heven
    have hk : kroneckerAt2 d = 0 := by
      unfold kroneckerAt2
      simp [heven]
    rw [hk]
    exact ⟨rfl, eulerFactor_zero F 2 (by omega)⟩
  · intro h17
    have hodd : d % 2 ≠ 0 := by omega
    have hk : kroneckerAt2 d = 1 := by
      unfold kroneckerAt2
      rcases h17 with h1 | h7
      · simp [hodd, h1]
      · simp [hodd, h7]
    rw [hk]
    exact ⟨rfl, eulerFactor_two_one F⟩
  · intro h35
    have hodd : d % 2 ≠ 0 := by omega
    have hk : kroneckerAt2 d = -1 := by
      unfold kroneckerAt2
      rcases h35 with h3 | h5
      · simp [hodd, h3]
      · simp [hodd, h5]
    rw [hk]
    refine ⟨rfl, ?_⟩
    unfold eulerFactor
    rw [(sub_ofInt_eq F (p := 2) (by omega)).1, F.mul_assoc,
        F.mul_comm (F.inv (F.ofNat 3)) (F.ofNat 3),
        F.mul_inv_cancel _ (ofNat_ne_zero F (by omega)), mul_one]

end Part1EulerFactor

section Part2EulerProduct

private theorem eulerProd_congr (F : OrdField) (chi1 chi2 : Nat → Int) (ps : List Nat)
    (h : ∀ p, p ∈ ps → chi1 p = chi2 p) :
    eulerProd F chi1 ps = eulerProd F chi2 ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [eulerProd]
    rw [h p (List.Mem.head _), ih (fun q hq => h q (List.Mem.tail _ hq))]

private theorem eulerProd_factor_two (F : OrdField) (oddPrimes : List Nat)
    (chiEven chiOdd : Nat → Int)
    (h2e : chiEven 2 = 0) (h2o : chiOdd 2 = 1)
    (hagree : ∀ p, p ∈ oddPrimes → chiEven p = chiOdd p) :
    eulerProd F chiOdd (2 :: oddPrimes) = F.mul (F.ofNat 2) (eulerProd F chiEven (2 :: oddPrimes)) := by
  simp only [eulerProd, h2e, h2o, eulerFactor_two_one, eulerFactor_zero F 2 (by omega), F.one_mul]
  rw [eulerProd_congr F chiOdd chiEven oddPrimes (fun p hp => (hagree p hp).symm)]

private theorem eulerFactor_le_one_and_nonneg (F : OrdField) {p : Nat} {eps : Int}
    (hp : 2 ≤ p) (heps : IsQuadCharVal eps) :
    F.le F.zero (eulerFactor F p eps) ∧ F.le (eulerFactor F p eps) (eulerFactor F p 1) := by
  have hm := eulerFactor_mono F p hp
  rcases heps with rfl | rfl | rfl
  · exact ⟨hm.1.1, F.le_trans _ _ _ hm.2.1.1 hm.2.2.2.1⟩
  · exact ⟨F.le_trans _ _ _ hm.1.1 hm.2.1.1, hm.2.2.2.1⟩
  · exact ⟨F.le_trans _ _ _ (F.le_trans _ _ _ hm.1.1 hm.2.1.1) hm.2.2.2.1, F.le_refl _⟩

private theorem eulerProd_le_ones (F : OrdField) (chi : Nat → Int) (ps : List Nat)
    (hps : ∀ p, p ∈ ps → 2 ≤ p)
    (hchi : ∀ p, p ∈ ps → IsQuadCharVal (chi p)) :
    F.le F.zero (eulerProd F chi ps) ∧ F.le (eulerProd F chi ps) (eulerProd F (fun _ => 1) ps) := by
  induction ps with
  | nil =>
    simp only [eulerProd]
    exact ⟨zero_le_one F, F.le_refl F.one⟩
  | cons p ps ih =>
    have hp := hps p (List.Mem.head _)
    have hcp := hchi p (List.Mem.head _)
    have hf := eulerFactor_le_one_and_nonneg F hp hcp
    have hf1 := eulerFactor_le_one_and_nonneg F hp (Or.inr (Or.inr rfl))
    have hrest := ih (fun q hq => hps q (List.Mem.tail _ hq)) (fun q hq => hchi q (List.Mem.tail _ hq))
    simp only [eulerProd]
    refine ⟨F.mul_nonneg _ _ hf.1 hrest.1, ?_⟩
    exact F.le_trans _ _ _
      (mul_le_mul_of_nonneg_right F hrest.1 hf.2)
      (mul_le_mul_of_nonneg_left F hf1.1 hrest.2)

private theorem eulerProd_even_half_bound (F : OrdField) (oddPrimes : List Nat)
    (chiEven : Nat → Int)
    (hps : ∀ p, p ∈ oddPrimes → 2 ≤ p)
    (h2e : chiEven 2 = 0)
    (hchi : ∀ p, p ∈ oddPrimes → IsQuadCharVal (chiEven p)) :
    F.le (F.mul (F.ofNat 2) (eulerProd F chiEven (2 :: oddPrimes)))
         (eulerProd F (fun _ => 1) (2 :: oddPrimes)) := by
  simp only [eulerProd, h2e, eulerFactor_zero F 2 (by omega), F.one_mul, eulerFactor_two_one]
  exact mul_le_mul_of_nonneg_left F (ofNat_le_ofNat F (m := 0) (n := 2) (by decide))
    (eulerProd_le_ones F chiEven oddPrimes hps hchi).2

end Part2EulerProduct

section Part3DirichletSeries

private theorem dirichletSum_eq_odd_of_chi2_zero (F : OrdField) (chi : Nat → Int)
    (hmult : IsCompMult chi) (h2 : chi 2 = 0) (N : Nat) :
    dirichletSum F chi N = oddDirichletSum F chi N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [dirichletSum, oddDirichletSum, ih]
    by_cases hodd : (n + 1) % 2 = 1
    · simp [hodd]
    · have heven : (n + 1) % 2 = 0 := by omega
      have hdiv : n + 1 = 2 * ((n + 1) / 2) := by omega
      have hchi0 : chi (n + 1) = 0 := by
        rw [hdiv, hmult.2 2 ((n + 1) / 2), h2]
        simp
      simp [heven, hchi0, ofInt_zero, zero_mul, add_zero]

private theorem dirichletSum_two_mul_of_chi2_one (F : OrdField) (chi : Nat → Int)
    (hmult : IsCompMult chi) (h2 : chi 2 = 1) (K : Nat) :
    dirichletSum F chi (2 * K) =
      F.add (oddDirichletSum F chi (2 * K)) (F.mul (F.inv (F.ofNat 2)) (dirichletSum F chi K)) := by
  induction K with
  | zero =>
    simp [dirichletSum, oddDirichletSum, mul_zero, add_zero]
  | succ k ih =>
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k]
    simp only [dirichletSum, oddDirichletSum]
    have hodd : (2 * k + 1) % 2 = 1 := by omega
    have heven : (2 * k + 1 + 1) % 2 = 0 := by omega
    simp only [hodd, heven, beq_self_eq_true, ↓reduceIte, show (0 == 1) = false by decide,
               Bool.false_eq_true]
    rw [ih]
    have hchi2k : chi (2 * k + 1 + 1) = chi (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hmult.2 2 (k + 1), h2]
      simp
    have hinv2k : F.inv (F.ofNat (2 * k + 1 + 1)) =
        F.mul (F.inv (F.ofNat 2)) (F.inv (F.ofNat (k + 1))) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, ofNat_mul]
      exact inv_mul F (ofNat_ne_zero F (by omega)) (ofNat_ne_zero F (by omega))
    rw [hchi2k, hinv2k, F.left_distrib]
    have hterm :
        F.mul (F.ofInt (chi (k + 1))) (F.mul (F.inv (F.ofNat 2)) (F.inv (F.ofNat (k + 1)))) =
        F.mul (F.inv (F.ofNat 2)) (F.mul (F.ofInt (chi (k + 1))) (F.inv (F.ofNat (k + 1)))) := by
      rw [← F.mul_assoc, F.mul_comm (F.ofInt (chi (k + 1))) (F.inv (F.ofNat 2)), F.mul_assoc]
    rw [hterm]
    -- Reassociate `(A + B) + C + D = (A + C) + (B + D)`
    rw [F.add_assoc, F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc (F.mul (F.inv (F.ofNat 2)) (dirichletSum F chi k)),
        F.add_comm (F.mul (F.inv (F.ofNat 2)) (dirichletSum F chi k)),
        F.add_assoc]

private theorem geomTwoSum_mul_pow (F : OrdField) (r : Nat) :
    F.mul (geomTwoSum F r) (F.ofNat (2 ^ r)) = F.sub (F.ofNat (2 * 2 ^ r)) F.one := by
  induction r with
  | zero =>
    simp only [geomTwoSum, Nat.pow_zero, Nat.mul_one]
    have h1 : F.ofNat 1 = F.one := F.zero_add F.one
    rw [h1, mul_one, ofNat_sub_one F (p := 2) (by omega), h1]
  | succ k ih =>
    simp only [geomTwoSum]
    have hpow_pos : 0 < 2 ^ (k + 1) := by
      have : ∀ n : Nat, 0 < 2 ^ n := by
        intro n; induction n with
        | zero => omega
        | succ m hm => rw [Nat.pow_succ]; omega
      exact this (k + 1)
    rw [right_distrib, F.mul_comm (F.inv (F.ofNat (2 ^ (k + 1)))) (F.ofNat (2 ^ (k + 1))),
        F.mul_inv_cancel _ (ofNat_ne_zero F hpow_pos)]
    rw [Nat.pow_succ, ofNat_mul, ← F.mul_assoc, ih, sub_mul, F.one_mul, ← ofNat_mul]
    have h2 : F.ofNat 2 = F.add F.one F.one := by
      show F.add (F.add F.zero F.one) F.one = F.add F.one F.one
      rw [F.zero_add]
    rw [h2]
    unfold OrdField.sub
    have hneg2 : F.neg (F.add F.one F.one) = F.add (F.neg F.one) (F.neg F.one) := by
      symm
      apply neg_unique F
      rw [F.add_assoc, ← F.add_assoc F.one (F.neg F.one) (F.neg F.one),
          F.add_neg, F.zero_add, F.add_neg]
    rw [hneg2, F.add_assoc, F.add_assoc, neg_add, add_zero]
    rw [show 2 * 2 ^ k * 2 = 2 * (2 ^ k * 2) by omega]

end Part3DirichletSeries

section Part4CRTRealization

private theorem listProd_odd (ps : List Nat) (h : ∀ p, p ∈ ps → p % 2 = 1) :
    listProd ps % 2 = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [listProd]
    have hp := h p (List.Mem.head _)
    have hps := ih (fun q hq => h q (List.Mem.tail _ hq))
    rw [Nat.mul_mod, hp, hps]

private theorem dvd_listProd {p : Nat} {ps : List Nat} (hp : p ∈ ps) :
    p ∣ listProd ps := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    simp only [listProd]
    cases hp with
    | head => exact Nat.dvd_mul_right p (listProd qs)
    | tail _ h => obtain ⟨k, hk⟩ := ih h; exact ⟨q * k, by rw [hk, ← Nat.mul_assoc, Nat.mul_comm q p, Nat.mul_assoc]⟩

private theorem crt_realization (oddPrimes : List Nat)
    (hodd : ∀ p, p ∈ oddPrimes → p % 2 = 1 ∧ 3 ≤ p) (k : Nat) :
    let M := listProd oddPrimes
    let dEven := 1 + (2 * k + 1) * M
    let dOdd := 1 + 8 * k * M
    (dEven % 2 = 0 ∧ kroneckerAt2 dEven = 0 ∧ ∀ p, p ∈ oddPrimes → dEven % p = 1) ∧
    (dOdd % 8 = 1 ∧ kroneckerAt2 dOdd = 1 ∧ ∀ p, p ∈ oddPrimes → dOdd % p = 1) := by
  let M := listProd oddPrimes
  have hModd : M % 2 = 1 := listProd_odd oddPrimes (fun p hp => (hodd p hp).1)
  have hdEven2 : (1 + (2 * k + 1) * M) % 2 = 0 := by
    have hmul : ((2 * k + 1) * M) % 2 = 1 := by
      rw [Nat.mul_mod, hModd]
      omega
    omega
  have hdOdd8 : (1 + 8 * k * M) % 8 = 1 := by
    have hmul : (8 * k * M) % 8 = 0 := by
      rw [Nat.mul_assoc, Nat.mul_mod_right]
    omega
  have hmod_one : ∀ (c p : Nat), p ∈ oddPrimes → (1 + c * M) % p = 1 := by
    intro c p hp
    have hp3 : 3 ≤ p := (hodd p hp).2
    obtain ⟨q, hq⟩ := dvd_listProd hp
    have hdiv : c * M = p * (c * q) := by
      change c * listProd oddPrimes = p * (c * q)
      rw [hq]
      calc c * (p * q) = (c * p) * q := (Nat.mul_assoc c p q).symm
        _ = (p * c) * q := by rw [Nat.mul_comm c p]
        _ = p * (c * q) := Nat.mul_assoc p c q
    rw [hdiv, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨hdEven2, ?_, fun p hp => hmod_one (2 * k + 1) p hp⟩,
          ⟨hdOdd8, ?_, fun p hp => hmod_one (8 * k) p hp⟩⟩
  · unfold kroneckerAt2
    simp [M, hdEven2]
  · unfold kroneckerAt2
    have hodd8 : (1 + 8 * k * listProd oddPrimes) % 2 ≠ 0 := by
      dsimp only [M] at hdOdd8
      omega
    dsimp only [M] at hdOdd8
    simp [hodd8, hdOdd8]

end Part4CRTRealization

end OMA.S_mo_434864

theorem OMA.solution : type_of% @OMA.S_mo_434864.main := by
  intro F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_434864.eulerFactor_inv F
  · exact OMA.S_mo_434864.eulerFactor_mono F
  · exact OMA.S_mo_434864.kroneckerAt2_eval F
  · exact OMA.S_mo_434864.eulerProd_factor_two F
  · exact OMA.S_mo_434864.eulerProd_even_half_bound F
  · intro chi hmult
    exact ⟨OMA.S_mo_434864.dirichletSum_eq_odd_of_chi2_zero F chi hmult,
           OMA.S_mo_434864.dirichletSum_two_mul_of_chi2_one F chi hmult⟩
  · exact OMA.S_mo_434864.geomTwoSum_mul_pow F
  · exact OMA.S_mo_434864.crt_realization
