import OMAStatements.S_mo_417725

/-!
# Proof for MathOverflow 417725: Which Lie groups are a central extension of an algebraic group?

First-principles proof of all six parts of `OMA.S_mo_417725.main` with zero
extra imports:
1. Structure of the 3D solvable Lie algebra `g_alpha`.
2. Exact Chevalley replica criterion (`ReplicaClosed F alpha <-> IsRational F alpha`)
   and the outer derivation `diag(0, 1, 0)` for irrational `alpha`.
3. Constructive ordered field `Q(sqrt 2)` and irrationality of `sqrt 2`.
4. Rational-slope algebraic group `G_{p,q}(K)` and dual-number tangent space.
5. Nilpotent 3D Heisenberg Lie algebra `h_3` and polynomial unipotent `exp(ad)`.
6. Semisimple contrast: `Z(SL_3(K)) = {I_3}` vs `Z(SL_2(K)) = {+-I_2}` and
   the non-inner automorphism `T = diag(-1, 1, -1)` of `sl_2(K)`.
-/

open OMA.S_mo_417725

/-! ### Helper for `Fin 3` extensionality -/

private theorem fin3_ext {α : Type} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

private theorem mat3_ext {α : Type} {A B : Mat3 α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) :
    A = B :=
  fin3_ext (fin3_ext h00 h01 h02) (fin3_ext h10 h11 h12) (fin3_ext h20 h21 h22)

/-! ### Section 1: Basic ordered-field arithmetic -/

private theorem f_add_zero (F : OrderedFieldData) (a : F.K) :
    F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_neg_add_cancel (F : OrderedFieldData) (a : F.K) :
    F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg_cancel]

private theorem f_add_left_cancel (F : OrderedFieldData) {a b c : F.K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, f_neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

private theorem f_add_right_cancel (F : OrderedFieldData) {a b c : F.K}
    (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact f_add_left_cancel F h

private theorem f_eq_neg_of_add_eq_zero (F : OrderedFieldData) {a b : F.K}
    (h : F.add a b = F.zero) : b = F.neg a := by
  apply f_add_left_cancel F (a := a)
  rw [h, F.add_neg_cancel]

private theorem f_neg_neg (F : OrderedFieldData) (a : F.K) :
    F.neg (F.neg a) = a := by
  symm
  exact f_eq_neg_of_add_eq_zero F (f_neg_add_cancel F a)

private theorem f_neg_zero (F : OrderedFieldData) :
    F.neg F.zero = F.zero := by
  symm
  exact f_eq_neg_of_add_eq_zero F (F.zero_add F.zero)

private theorem f_neg_add (F : OrderedFieldData) (a b : F.K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply f_eq_neg_of_add_eq_zero F
  rw [F.add_assoc, F.add_comm b, F.add_assoc, f_neg_add_cancel, f_add_zero, F.add_neg_cancel]

private theorem f_neg_inj (F : OrderedFieldData) {a b : F.K}
    (h : F.neg a = F.neg b) : a = b := by
  have h1 := congrArg F.neg h
  rw [f_neg_neg, f_neg_neg] at h1
  exact h1

private theorem f_mul_one (F : OrderedFieldData) (a : F.K) :
    F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib (F : OrderedFieldData) (a b c : F.K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_mul_zero (F : OrderedFieldData) (a : F.K) :
    F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, f_add_zero]
  exact f_add_left_cancel F h

private theorem f_zero_mul (F : OrderedFieldData) (a : F.K) :
    F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_neg (F : OrderedFieldData) (a b : F.K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_eq_neg_of_add_eq_zero F
  rw [← F.left_distrib, F.add_neg_cancel, f_mul_zero]

private theorem f_neg_mul (F : OrderedFieldData) (a b : F.K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_neg_mul_neg (F : OrderedFieldData) (a b : F.K) :
    F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

private theorem f_sub_self (F : OrderedFieldData) (a : F.K) :
    sub F a a = F.zero :=
  F.add_neg_cancel a

private theorem f_sub_zero (F : OrderedFieldData) (a : F.K) :
    sub F a F.zero = a := by
  unfold sub
  rw [f_neg_zero, f_add_zero]

private theorem f_zero_sub (F : OrderedFieldData) (a : F.K) :
    sub F F.zero a = F.neg a := by
  unfold sub
  rw [F.zero_add]

private theorem f_sub_eq_zero (F : OrderedFieldData) {a b : F.K}
    (h : sub F a b = F.zero) : a = b := by
  have h1 := f_eq_neg_of_add_eq_zero F h
  have h2 := congrArg F.neg h1
  rw [f_neg_neg, f_neg_neg] at h2
  exact h2.symm

private theorem f_mul_sub (F : OrderedFieldData) (a b c : F.K) :
    F.mul a (sub F b c) = sub F (F.mul a b) (F.mul a c) := by
  unfold sub
  rw [F.left_distrib, f_mul_neg]

private theorem f_sub_mul (F : OrderedFieldData) (a b c : F.K) :
    F.mul (sub F a b) c = sub F (F.mul a c) (F.mul b c) := by
  unfold sub
  rw [f_right_distrib, f_neg_mul]

private theorem f_inv_mul_cancel (F : OrderedFieldData) {a : F.K} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem f_mul_left_cancel (F : OrderedFieldData) {a b c : F.K}
    (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, f_inv_mul_cancel F ha, F.one_mul, F.one_mul] at h1
  exact h1

private theorem f_mul_eq_zero (F : OrderedFieldData) {a b : F.K}
    (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  cases F.lt_total a F.zero with
  | inl hlt =>
    have ha : a ≠ F.zero := fun heq => F.lt_irrefl F.zero (heq ▸ hlt)
    right
    apply f_mul_left_cancel F ha
    rw [h, f_mul_zero]
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inl heq
    | inr hgt =>
      have ha : a ≠ F.zero := fun heq => F.lt_irrefl F.zero (heq ▸ hgt)
      right
      apply f_mul_left_cancel F ha
      rw [h, f_mul_zero]

private theorem f_mul_ne_zero (F : OrderedFieldData) {a b : F.K}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := fun h =>
  match f_mul_eq_zero F h with
  | Or.inl h0 => ha h0
  | Or.inr h0 => hb h0

private theorem f_inv_ne_zero (F : OrderedFieldData) {a : F.K} (ha : a ≠ F.zero) :
    F.inv a ≠ F.zero := fun h => by
  have h1 := F.mul_inv_cancel a ha
  rw [h, f_mul_zero] at h1
  exact F.zero_ne_one h1

/-! ### Order lemmas for `OrderedFieldData` -/

private theorem f_lt_asymm (F : OrderedFieldData) {a b : F.K}
    (hab : F.lt a b) (hba : F.lt b a) : False :=
  F.lt_irrefl a (F.lt_trans a b a hab hba)

private theorem f_lt_ne (F : OrderedFieldData) {a b : F.K} (h : F.lt a b) : a ≠ b :=
  fun heq => F.lt_irrefl a (heq ▸ h)

private theorem f_add_lt_add_right (F : OrderedFieldData) {a b : F.K} (c : F.K)
    (h : F.lt a b) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left a b c h

private theorem f_neg_pos_of_lt_zero (F : OrderedFieldData) {a : F.K}
    (h : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have h1 := F.add_lt_add_left a F.zero (F.neg a) h
  rw [f_neg_add_cancel, f_add_zero] at h1
  exact h1

private theorem f_neg_lt_zero_of_pos (F : OrderedFieldData) {a : F.K}
    (h : F.lt F.zero a) : F.lt (F.neg a) F.zero := by
  have h1 := F.add_lt_add_left F.zero a (F.neg a) h
  rw [f_add_zero, f_neg_add_cancel] at h1
  exact h1

private theorem f_zero_lt_one (F : OrderedFieldData) : F.lt F.zero F.one := by
  cases F.lt_total F.zero F.one with
  | inl h => exact h
  | inr hrest =>
    cases hrest with
    | inl h => exact False.elim (F.zero_ne_one h)
    | inr h =>
      have hpos : F.lt F.zero (F.neg F.one) := f_neg_pos_of_lt_zero F h
      have hsq : F.lt F.zero (F.mul (F.neg F.one) (F.neg F.one)) := F.mul_pos _ _ hpos hpos
      rw [f_neg_mul_neg, F.one_mul] at hsq
      exact False.elim (f_lt_asymm F h hsq)

private theorem f_two_pos (F : OrderedFieldData) : F.lt F.zero (F.add F.one F.one) := by
  have h1 := f_zero_lt_one F
  have h2 := F.add_lt_add_left F.zero F.one F.one h1
  rw [f_add_zero] at h2
  exact F.lt_trans F.zero F.one (F.add F.one F.one) h1 h2

private theorem f_two_ne_zero (F : OrderedFieldData) : F.add F.one F.one ≠ F.zero :=
  (f_lt_ne F (f_two_pos F)).symm

private theorem f_neg_sq_ne_one (F : OrderedFieldData) (b : F.K) :
    F.neg (F.mul b b) ≠ F.one := by
  have h1 : F.lt F.zero F.one := f_zero_lt_one F
  cases F.lt_total F.zero b with
  | inl hpos =>
    have hsq : F.lt F.zero (F.mul b b) := F.mul_pos b b hpos hpos
    have hneg : F.lt (F.neg (F.mul b b)) F.zero := f_neg_lt_zero_of_pos F hsq
    exact f_lt_ne F (F.lt_trans _ F.zero F.one hneg h1)
  | inr hrest =>
    cases hrest with
    | inl hzero =>
      rw [← hzero, f_mul_zero, f_neg_zero]
      exact F.zero_ne_one
    | inr hnegb =>
      have hpos : F.lt F.zero (F.neg b) := f_neg_pos_of_lt_zero F hnegb
      have hsq : F.lt F.zero (F.mul (F.neg b) (F.neg b)) := F.mul_pos _ _ hpos hpos
      rw [f_neg_mul_neg] at hsq
      have hneg : F.lt (F.neg (F.mul b b)) F.zero := f_neg_lt_zero_of_pos F hsq
      exact f_lt_ne F (F.lt_trans _ F.zero F.one hneg h1)

private theorem f_mul_lt_mul_of_pos_left (F : OrderedFieldData) {a b c : F.K}
    (hc : F.lt F.zero c) (hab : F.lt a b) : F.lt (F.mul c a) (F.mul c b) := by
  have hsub : F.lt F.zero (sub F b a) := by
    have h1 := f_add_lt_add_right F (F.neg a) hab
    rw [F.add_neg_cancel] at h1
    exact h1
  have hprod : F.lt F.zero (F.mul c (sub F b a)) := F.mul_pos c _ hc hsub
  rw [f_mul_sub] at hprod
  have h2 := f_add_lt_add_right F (F.mul c a) hprod
  rw [F.zero_add] at h2
  unfold sub at h2
  rw [F.add_assoc, f_neg_add_cancel, f_add_zero] at h2
  exact h2

private theorem f_mul_lt_mul_of_pos_right (F : OrderedFieldData) {a b c : F.K}
    (hc : F.lt F.zero c) (hab : F.lt a b) : F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact f_mul_lt_mul_of_pos_left F hc hab

private theorem f_cube_eq_one (F : OrderedFieldData) {c : F.K}
    (hc : F.mul (F.mul c c) c = F.one) : c = F.one := by
  have h01 := f_zero_lt_one F
  cases F.lt_total c F.one with
  | inl hlt1 =>
    cases F.lt_total F.zero c with
    | inl hpos =>
      have h2 : F.lt (F.mul c c) (F.mul c F.one) := f_mul_lt_mul_of_pos_left F hpos hlt1
      rw [f_mul_one] at h2
      have h2' : F.lt (F.mul c c) F.one := F.lt_trans _ c F.one h2 hlt1
      have h3 : F.lt (F.mul (F.mul c c) c) (F.mul F.one c) := f_mul_lt_mul_of_pos_right F hpos h2'
      rw [F.one_mul] at h3
      have h3' : F.lt (F.mul (F.mul c c) c) F.one := F.lt_trans _ c F.one h3 hlt1
      exact False.elim (f_lt_ne F h3' hc)
    | inr hrest =>
      cases hrest with
      | inl hzero =>
        rw [← hzero, f_mul_zero] at hc
        exact False.elim (F.zero_ne_one hc)
      | inr hneg =>
        have hpos : F.lt F.zero (F.neg c) := f_neg_pos_of_lt_zero F hneg
        have hsq : F.lt F.zero (F.mul (F.neg c) (F.neg c)) := F.mul_pos _ _ hpos hpos
        rw [f_neg_mul_neg] at hsq
        have h3 : F.lt F.zero (F.mul (F.mul c c) (F.neg c)) := F.mul_pos _ _ hsq hpos
        rw [f_mul_neg] at h3
        have h3neg : F.lt (F.mul (F.mul c c) c) F.zero := by
          have htmp := f_neg_lt_zero_of_pos F h3
          rw [f_neg_neg] at htmp
          exact htmp
        exact False.elim (f_lt_ne F (F.lt_trans _ F.zero F.one h3neg h01) hc)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt1 =>
      have hpos : F.lt F.zero c := F.lt_trans F.zero F.one c h01 hgt1
      have h2 : F.lt (F.mul c F.one) (F.mul c c) := f_mul_lt_mul_of_pos_left F hpos hgt1
      rw [f_mul_one] at h2
      have h2' : F.lt F.one (F.mul c c) := F.lt_trans F.one c _ hgt1 h2
      have h3 : F.lt (F.mul F.one c) (F.mul (F.mul c c) c) := f_mul_lt_mul_of_pos_right F hpos h2'
      rw [F.one_mul] at h3
      have h3' : F.lt F.one (F.mul (F.mul c c) c) := F.lt_trans F.one c _ hgt1 h3
      exact False.elim (f_lt_ne F h3' hc.symm)

private theorem f_sq_eq_one (F : OrderedFieldData) {c : F.K}
    (hc : F.mul c c = F.one) : c = F.one ∨ c = F.neg F.one := by
  have hprod : F.mul (sub F c F.one) (F.add c F.one) = F.zero := by
    rw [f_sub_mul, F.left_distrib, F.one_mul, f_mul_one]
    unfold sub
    rw [f_neg_add, F.add_assoc, ← F.add_assoc c (F.neg c), F.add_neg_cancel, F.zero_add,
        hc, F.add_neg_cancel]
  cases f_mul_eq_zero F hprod with
  | inl h1 => exact Or.inl (f_sub_eq_zero F h1)
  | inr h2 =>
    have h3 := f_eq_neg_of_add_eq_zero F (by rw [F.add_comm]; exact h2)
    exact Or.inr h3

/-! ### `ofNat`, `ofInt`, and `pow` lemmas -/

private theorem ofNat_pos (F : OrderedFieldData) (n : Nat) :
    F.lt F.zero (ofNat F (n + 1)) := by
  induction n with
  | zero =>
    change F.lt F.zero (F.add F.zero F.one)
    rw [F.zero_add]
    exact f_zero_lt_one F
  | succ k ih =>
    change F.lt F.zero (F.add (ofNat F (k + 1)) F.one)
    have h1 := F.add_lt_add_left F.zero F.one (ofNat F (k + 1)) (f_zero_lt_one F)
    rw [f_add_zero] at h1
    exact F.lt_trans F.zero (ofNat F (k + 1)) _ ih h1

private theorem ofInt_ne_zero (F : OrderedFieldData) {q : Int} (hq : q ≠ 0) :
    ofInt F q ≠ F.zero := by
  cases q with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hq rfl)
    | succ k => exact (f_lt_ne F (ofNat_pos F k)).symm
  | negSucc n =>
    unfold ofInt
    exact f_lt_ne F (f_neg_lt_zero_of_pos F (ofNat_pos F n))

private theorem pow_mul (F : OrderedFieldData) (a b : F.K) (n : Nat) :
    pow F (F.mul a b) n = F.mul (pow F a n) (pow F b n) := by
  induction n with
  | zero =>
    unfold pow
    rw [F.one_mul]
  | succ k ih =>
    unfold pow
    rw [ih, F.mul_assoc, ← F.mul_assoc (pow F b k) a b, F.mul_comm (pow F b k) a,
        F.mul_assoc a (pow F b k) b, ← F.mul_assoc]

private theorem pow_one (F : OrderedFieldData) (n : Nat) :
    pow F F.one n = F.one := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold pow
    rw [ih, F.one_mul]

private theorem pow_ne_zero (F : OrderedFieldData) {a : F.K} (ha : a ≠ F.zero) (n : Nat) :
    pow F a n ≠ F.zero := by
  induction n with
  | zero => exact F.zero_ne_one.symm
  | succ k ih => exact f_mul_ne_zero F ih ha

private theorem pow_inv (F : OrderedFieldData) {a : F.K} (ha : a ≠ F.zero) (n : Nat) :
    pow F (F.inv a) n = F.inv (pow F a n) := by
  apply f_mul_left_cancel F (pow_ne_zero F ha n)
  rw [← pow_mul, F.mul_inv_cancel a ha, pow_one, F.mul_inv_cancel _ (pow_ne_zero F ha n)]

/-! ### Section 2: Part 1 — Structure of `g_alpha` -/

private theorem cyclic_cancel (F : OrderedFieldData) (p q r : F.K) :
    F.add (F.add (F.add p (F.neg q)) (F.add r (F.neg p))) (F.add q (F.neg r)) = F.zero := by
  rw [F.add_assoc p (F.neg q), ← F.add_assoc (F.neg q) r (F.neg p),
      F.add_comm (F.neg q) r, F.add_assoc r (F.neg q) (F.neg p),
      ← F.add_assoc p r, F.add_comm p r, F.add_assoc r p,
      ← F.add_assoc p (F.neg q) (F.neg p), F.add_comm p (F.neg q),
      F.add_assoc (F.neg q) p (F.neg p), F.add_neg_cancel, f_add_zero,
      F.add_assoc r (F.neg q), ← F.add_assoc (F.neg q) q (F.neg r),
      f_neg_add_cancel, F.zero_add, F.add_neg_cancel]

private theorem part1_solv_structure (F : OrderedFieldData) (α : F.K) (hα : α ≠ F.zero) :
    (∀ u, solvBracket F α u u = vec3Zero F) ∧
    (∀ u v w,
      vec3Add F (vec3Add F (solvBracket F α u (solvBracket F α v w))
                           (solvBracket F α v (solvBracket F α w u)))
                (solvBracket F α w (solvBracket F α u v)) = vec3Zero F) ∧
    (∀ u1 v1 u2 v2, solvBracket F α (solvBracket F α u1 v1) (solvBracket F α u2 v2) = vec3Zero F) ∧
    (∀ v, (∀ w, solvBracket F α v w = vec3Zero F) ↔ v = vec3Zero F) ∧
    (∀ u v, solvAd F α u = solvAd F α v → u = v) ∧
    (∀ n : Nat, iterAdH F α n ⟨F.zero, F.one, F.zero⟩ ≠ vec3Zero F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    unfold solvBracket vec3Zero
    rw [f_sub_self, f_sub_self, f_mul_zero]
  · intro u v w
    unfold vec3Add solvBracket vec3Zero
    have h0 : F.add (F.add F.zero F.zero) F.zero = F.zero := by
      rw [F.zero_add, F.zero_add]
    have h1 : ∀ a b c x y z : F.K,
        F.add (F.add (sub F (F.mul a (sub F (F.mul b z) (F.mul c y))) (F.mul F.zero x))
                     (sub F (F.mul b (sub F (F.mul c x) (F.mul a z))) (F.mul F.zero y)))
              (sub F (F.mul c (sub F (F.mul a y) (F.mul b x))) (F.mul F.zero z)) = F.zero := by
      intro a b c x y z
      rw [f_zero_mul, f_zero_mul, f_zero_mul, f_sub_zero, f_sub_zero, f_sub_zero,
          f_mul_sub, f_mul_sub, f_mul_sub]
      unfold sub
      have t1 : F.mul a (F.mul b z) = F.mul b (F.mul a z) := by
        rw [← F.mul_assoc, F.mul_comm a b, F.mul_assoc]
      have t2 : F.mul a (F.mul c y) = F.mul c (F.mul a y) := by
        rw [← F.mul_assoc, F.mul_comm a c, F.mul_assoc]
      have t3 : F.mul b (F.mul c x) = F.mul c (F.mul b x) := by
        rw [← F.mul_assoc, F.mul_comm b c, F.mul_assoc]
      rw [t1, t2, t3]
      exact cyclic_cancel F (F.mul b (F.mul a z)) (F.mul c (F.mul a y)) (F.mul c (F.mul b x))
    have h2 : ∀ a b c x y z : F.K,
        F.add (F.add (F.mul α (sub F (F.mul a (F.mul α (sub F (F.mul b z) (F.mul c y)))) (F.mul F.zero x)))
                     (F.mul α (sub F (F.mul b (F.mul α (sub F (F.mul c x) (F.mul a z)))) (F.mul F.zero y))))
              (F.mul α (sub F (F.mul c (F.mul α (sub F (F.mul a y) (F.mul b x)))) (F.mul F.zero z))) = F.zero := by
      intro a b c x y z
      rw [f_zero_mul, f_zero_mul, f_zero_mul, f_sub_zero, f_sub_zero, f_sub_zero,
          ← F.left_distrib, ← F.left_distrib]
      have pull : ∀ k m : F.K, F.mul k (F.mul α m) = F.mul α (F.mul k m) := fun k m => by
        rw [← F.mul_assoc, F.mul_comm k α, F.mul_assoc]
      rw [pull, pull, pull, ← F.left_distrib, ← F.left_distrib]
      have hinner := h1 a b c x y z
      rw [f_zero_mul, f_zero_mul, f_zero_mul, f_sub_zero, f_sub_zero, f_sub_zero] at hinner
      rw [hinner, f_mul_zero, f_mul_zero]
    cases u; cases v; cases w
    congr 1
    · exact h1 _ _ _ _ _ _
    · exact h2 _ _ _ _ _ _
  · intro u1 v1 u2 v2
    unfold solvBracket vec3Zero
    rw [f_zero_mul, f_zero_mul, f_sub_self, f_zero_mul, f_zero_mul, f_sub_self, f_mul_zero]
  · intro v
    constructor
    · intro h
      have hX := h ⟨F.zero, F.one, F.zero⟩
      have hH := h ⟨F.one, F.zero, F.zero⟩
      unfold solvBracket vec3Zero at hX hH
      have hc0 : v.c0 = F.zero := by
        have h1 := congrArg Vec3.c1 hX
        change sub F (F.mul v.c0 F.one) (F.mul F.zero v.c1) = F.zero at h1
        rw [f_mul_one, f_zero_mul, f_sub_zero] at h1
        exact h1
      have hc1 : v.c1 = F.zero := by
        have h1 := congrArg Vec3.c1 hH
        change sub F (F.mul v.c0 F.zero) (F.mul F.one v.c1) = F.zero at h1
        rw [hc0, f_zero_mul, F.one_mul, f_zero_sub] at h1
        exact f_neg_inj F (by rw [h1, f_neg_zero])
      have hc2 : v.c2 = F.zero := by
        have h1 := congrArg Vec3.c2 hH
        change F.mul α (sub F (F.mul v.c0 F.zero) (F.mul F.one v.c2)) = F.zero at h1
        rw [hc0, f_zero_mul, F.one_mul, f_zero_sub, f_mul_neg] at h1
        have h2 : F.mul α v.c2 = F.zero := f_neg_inj F (by rw [h1, f_neg_zero])
        exact f_mul_left_cancel F hα (by rw [h2, f_mul_zero])
      cases v
      simp only [] at hc0 hc1 hc2
      rw [hc0, hc1, hc2]
      rfl
    · intro hv w
      rw [hv]
      unfold solvBracket vec3Zero
      simp only [f_zero_mul, f_mul_zero, f_sub_self]
  · intro u v huv
    have h11 : u.c0 = v.c0 := congrFun (congrFun huv 1) 1
    have h10 : F.neg u.c1 = F.neg v.c1 := congrFun (congrFun huv 1) 0
    have h20 : F.neg (F.mul α u.c2) = F.neg (F.mul α v.c2) := congrFun (congrFun huv 2) 0
    have hc1 : u.c1 = v.c1 := f_neg_inj F h10
    have hc2 : u.c2 = v.c2 := f_mul_left_cancel F hα (f_neg_inj F h20)
    cases u; cases v
    simp only [] at h11 hc1 hc2
    rw [h11, hc1, hc2]
  · intro n
    have hiter : iterAdH F α n ⟨F.zero, F.one, F.zero⟩ = ⟨F.zero, F.one, F.zero⟩ := by
      induction n with
      | zero => rfl
      | succ k ih =>
        unfold iterAdH
        rw [ih]
        unfold solvBracket
        simp only [F.one_mul, f_sub_zero, f_mul_zero, f_sub_self]
    rw [hiter]
    intro heq
    have h1 := congrArg Vec3.c1 heq
    exact F.zero_ne_one h1.symm

/-! ### Section 3: Part 2 — Chevalley replica criterion & outer derivation -/

private theorem mat3Act_diag (F : OrderedFieldData) (d0 d1 d2 : F.K) (v : Vec3 F.K) :
    mat3Act F (mat3Diag F d0 d1 d2) v = ⟨F.mul d0 v.c0, F.mul d1 v.c1, F.mul d2 v.c2⟩ := by
  change Vec3.mk
    (F.add (F.add (F.mul d0 v.c0) (F.mul F.zero v.c1)) (F.mul F.zero v.c2))
    (F.add (F.add (F.mul F.zero v.c0) (F.mul d1 v.c1)) (F.mul F.zero v.c2))
    (F.add (F.add (F.mul F.zero v.c0) (F.mul F.zero v.c1)) (F.mul d2 v.c2)) = _
  simp only [f_zero_mul, F.zero_add, f_add_zero]

private theorem diag_010_is_derivation (F : OrderedFieldData) (α : F.K) :
    IsSolvDerivation F α (mat3Diag F F.zero F.one F.zero) := by
  intro u v
  rw [mat3Act_diag, mat3Act_diag, mat3Act_diag]
  unfold solvBracket vec3Add
  simp only [f_zero_mul, F.one_mul, f_mul_zero, F.zero_add, f_sub_self, f_zero_sub, f_sub_zero]
  congr 1
  unfold sub
  rw [F.add_comm]

private theorem diag_010_not_inner (F : OrderedFieldData) (α : F.K) (hα : α ≠ F.zero) :
    ∀ v : Vec3 F.K, solvAd F α v ≠ mat3Diag F F.zero F.one F.zero := by
  intro v hv
  have h11 : v.c0 = F.one := congrFun (congrFun hv 1) 1
  have h22 : F.mul α v.c0 = F.zero := congrFun (congrFun hv 2) 2
  rw [h11, f_mul_one] at h22
  exact hα h22

private theorem diag_010_is_replica_of_irrational (F : OrderedFieldData) (α : F.K)
    (hirr : ¬ IsRational F α) :
    IsDiagReplica F α F.zero F.one F.zero := by
  intro c0 c1 c2 hrel
  rw [f_mul_zero, F.zero_add, f_mul_one] at hrel
  have hc2 : c2 = 0 := by
    cases Decidable.em (c2 = 0) with
    | inl h => exact h
    | inr hne =>
      exfalso
      apply hirr
      refine ⟨-c1, c2, hne, ?_⟩
      have hneg : F.mul (ofInt F c2) α = F.neg (ofInt F c1) :=
        f_eq_neg_of_add_eq_zero F hrel
      rw [hneg]
      cases c1 with
      | ofNat n =>
        cases n with
        | zero =>
          change F.neg F.zero = ofInt F 0
          exact f_neg_zero F
        | succ k => rfl
      | negSucc n =>
        change F.neg (F.neg (ofNat F (n + 1))) = ofNat F (n + 1)
        exact f_neg_neg F _
  rw [hc2] at hrel
  change F.add (ofInt F c1) (F.mul F.zero α) = F.zero at hrel
  rw [f_zero_mul, f_add_zero] at hrel
  rw [f_mul_zero, F.zero_add, f_mul_one, f_mul_zero, f_add_zero]
  exact hrel

private theorem part2_chevalley_replica (F : OrderedFieldData) (α : F.K) (hα : α ≠ F.zero) :
    (ReplicaClosed F α ↔ IsRational F α) ∧
    (¬ IsRational F α →
      let D := mat3Diag F F.zero F.one F.zero
      IsDiagReplica F α F.zero F.one F.zero ∧
      IsSolvDerivation F α D ∧
      (∀ v : Vec3 F.K, solvAd F α v ≠ D)) := by
  have hobs : ¬ IsRational F α →
      IsDiagReplica F α F.zero F.one F.zero ∧
      IsSolvDerivation F α (mat3Diag F F.zero F.one F.zero) ∧
      (∀ v : Vec3 F.K, solvAd F α v ≠ mat3Diag F F.zero F.one F.zero) :=
    fun hirr => ⟨diag_010_is_replica_of_irrational F α hirr,
                 diag_010_is_derivation F α,
                 diag_010_not_inner F α hα⟩
  refine ⟨⟨?_, ?_⟩, hobs⟩
  · intro hclosed
    apply Classical.byContradiction
    intro hirr
    have hrep := diag_010_is_replica_of_irrational F α hirr
    obtain ⟨v, hv⟩ := hclosed F.zero F.one F.zero hrep
    exact diag_010_not_inner F α hα v hv
  · intro hrat d0 d1 d2 hrep
    obtain ⟨p, q, hq, hqα⟩ := hrat
    have hd0 : d0 = F.zero := by
      have h0 := hrep 1 0 0 (by
        change F.add (F.add (F.mul (F.add F.zero F.one) F.zero) (F.mul F.zero F.one))
                     (F.mul F.zero α) = F.zero
        rw [f_mul_zero, f_zero_mul, f_zero_mul, F.zero_add, F.zero_add])
      change F.add (F.add (F.mul (F.add F.zero F.one) d0) (F.mul F.zero d1))
                   (F.mul F.zero d2) = F.zero at h0
      rw [F.zero_add, F.one_mul, f_zero_mul, f_zero_mul, f_add_zero, f_add_zero] at h0
      exact h0
    have hneg_ofInt : ∀ z : Int, ofInt F (-z) = F.neg (ofInt F z) := fun z => by
      cases z with
      | ofNat n =>
        cases n with
        | zero => exact (f_neg_zero F).symm
        | succ k => rfl
      | negSucc n =>
        change ofNat F (n + 1) = F.neg (F.neg (ofNat F (n + 1)))
        exact (f_neg_neg F _).symm
    have hrel_pq : F.add (F.add (F.mul (ofInt F 0) F.zero) (F.mul (ofInt F (-p)) F.one))
                         (F.mul (ofInt F q) α) = F.zero := by
      change F.add (F.add (F.mul F.zero F.zero) (F.mul (ofInt F (-p)) F.one))
                   (F.mul (ofInt F q) α) = F.zero
      rw [f_mul_zero, F.zero_add, f_mul_one, hneg_ofInt, hqα, f_neg_add_cancel]
    have hd12 := hrep 0 (-p) q hrel_pq
    change F.add (F.add (F.mul F.zero d0) (F.mul (ofInt F (-p)) d1))
                 (F.mul (ofInt F q) d2) = F.zero at hd12
    rw [f_zero_mul, F.zero_add, hneg_ofInt, f_neg_mul] at hd12
    have hqd2 : F.mul (ofInt F q) d2 = F.mul (ofInt F p) d1 := by
      have h1 := f_eq_neg_of_add_eq_zero F hd12
      rw [f_neg_neg] at h1
      exact h1
    have hd2 : d2 = F.mul α d1 := by
      apply f_mul_left_cancel F (ofInt_ne_zero F hq)
      rw [hqd2, ← F.mul_assoc, hqα]
    refine ⟨⟨d1, F.zero, F.zero⟩, ?_⟩
    apply mat3_ext
    · exact hd0.symm
    · rfl
    · rfl
    · exact f_neg_zero F
    · rfl
    · rfl
    · change F.neg (F.mul α F.zero) = F.zero
      rw [f_mul_zero, f_neg_zero]
    · rfl
    · exact hd2.symm

/-! ### Section 4: Part 3 — Constructive ordered field `Q(sqrt 2)` -/

private theorem nat_even_of_sq_even (n : Nat) (h : (n * n) % 2 = 0) : n % 2 = 0 := by
  have h1 : (n % 2) * (n % 2) % 2 = 0 := by
    rw [← Nat.mul_mod]
    exact h
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  match hm : n % 2 with
  | 0 => rfl
  | 1 => rw [hm] at h1; contradiction
  | _ + 2 => omega

private theorem nat_sq_eq_two_mul_sq : ∀ n m : Nat, n * n = 2 * (m * m) → n = 0 ∧ m = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m h
    cases n with
    | zero =>
      have hm : m * m = 0 := by omega
      cases m with
      | zero => exact ⟨rfl, rfl⟩
      | succ k =>
        have hpos : (k + 1) * (k + 1) > 0 := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
        omega
    | succ k =>
      have hn_even : (k + 1) % 2 = 0 := nat_even_of_sq_even (k + 1) (by omega)
      let n' := (k + 1) / 2
      have hn_eq : k + 1 = 2 * n' := by omega
      have h1 : 2 * (n' * n') = m * m := by grind
      have hm_even : m % 2 = 0 := nat_even_of_sq_even m (by omega)
      let m' := m / 2
      have hm_eq : m = 2 * m' := by omega
      have h2 : n' * n' = 2 * (m' * m') := by grind
      have hlt : n' < k + 1 := by omega
      have ⟨hn0, _⟩ := ih n' hlt m' h2
      omega

private theorem int_sq_ne_two_mul_sq (a b : Int) (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 := by
  have habs : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
    have h1 : (a * a).natAbs = (2 * (b * b)).natAbs := congrArg Int.natAbs h
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
    exact h1
  obtain ⟨ha, hb⟩ := nat_sq_eq_two_mul_sq a.natAbs b.natAbs habs
  exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩

/-- Raw representation of `(a + b * sqrt 2) / d` with `d > 0`. -/
private structure RawQ2 where
  a : Int
  b : Int
  d : Int
  hd : 0 < d

private def rawQ2Equiv (x y : RawQ2) : Prop :=
  x.a * y.d = y.a * x.d ∧ x.b * y.d = y.b * x.d

private theorem int_mul_right_cancel_pos {u v d : Int} (hd : 0 < d) (h : u * d = v * d) : u = v := by
  have h0 : (u - v) * d = 0 := by grind
  cases Int.mul_eq_zero.mp h0 with
  | inl huv => omega
  | inr hd0 => omega

private theorem rawQ2Equiv_refl (x : RawQ2) : rawQ2Equiv x x := ⟨rfl, rfl⟩

private theorem rawQ2Equiv_symm {x y : RawQ2} (h : rawQ2Equiv x y) : rawQ2Equiv y x :=
  ⟨h.1.symm, h.2.symm⟩

private theorem rawQ2Equiv_trans {x y z : RawQ2}
    (hxy : rawQ2Equiv x y) (hyz : rawQ2Equiv y z) : rawQ2Equiv x z :=
  ⟨int_mul_right_cancel_pos y.hd (by grind [rawQ2Equiv]),
   int_mul_right_cancel_pos y.hd (by grind [rawQ2Equiv])⟩

private def rawQ2Setoid : Setoid RawQ2 where
  r := rawQ2Equiv
  iseqv := ⟨rawQ2Equiv_refl, rawQ2Equiv_symm, rawQ2Equiv_trans⟩

private abbrev QSqrt2 : Type := Quotient rawQ2Setoid

private def q2Zero : QSqrt2 := Quotient.mk rawQ2Setoid ⟨0, 0, 1, by decide⟩
private def q2One : QSqrt2 := Quotient.mk rawQ2Setoid ⟨1, 0, 1, by decide⟩
private def q2Sqrt2 : QSqrt2 := Quotient.mk rawQ2Setoid ⟨0, 1, 1, by decide⟩

private def rawAdd (x y : RawQ2) : RawQ2 :=
  ⟨x.a * y.d + y.a * x.d, x.b * y.d + y.b * x.d, x.d * y.d, Int.mul_pos x.hd y.hd⟩

private def rawNeg (x : RawQ2) : RawQ2 :=
  ⟨-x.a, -x.b, x.d, x.hd⟩

private def rawMul (x y : RawQ2) : RawQ2 :=
  ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a, x.d * y.d, Int.mul_pos x.hd y.hd⟩

private def rawInv (x : RawQ2) : RawQ2 :=
  let N := x.a * x.a - 2 * (x.b * x.b)
  if h1 : 0 < N then ⟨x.a * x.d, -x.b * x.d, N, h1⟩
  else if h2 : N < 0 then ⟨-x.a * x.d, x.b * x.d, -N, by omega⟩
  else ⟨0, 0, 1, by decide⟩

private def posInt (a b : Int) : Prop :=
  (0 < a ∧ (0 ≤ b ∨ 2 * (b * b) < a * a)) ∨
  (0 < b ∧ (0 ≤ a ∨ a * a < 2 * (b * b)))

private theorem int_sq_lt_sq_of_pos {u v : Int} (hu : 0 ≤ u) (hv : 0 < v) (h : u < v) :
    u * u < v * v := by
  have h1 : u * u ≤ u * v := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h) hu
  have h2 : u * v < v * v := Int.mul_lt_mul_of_pos_right h hv
  exact Int.lt_of_le_of_lt h1 h2

private theorem int_lt_of_sq_lt_sq {u v : Int} (_hu : 0 ≤ u) (hv : 0 ≤ v) (h : u * u < v * v) :
    u < v := by
  cases Int.lt_trichotomy u v with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl heq => subst heq; omega
    | inr hgt =>
      have hsq : v * v < u * u := int_sq_lt_sq_of_pos hv (Int.lt_of_le_of_lt hv hgt) hgt
      omega

private theorem posInt_scale {a b d : Int} (hd : 0 < d) :
    posInt (a * d) (b * d) ↔ posInt a b := by
  have hd2 : 0 < d * d := Int.mul_pos hd hd
  have hmul_pos_iff : ∀ u : Int, 0 < u * d ↔ 0 < u := fun u =>
    ⟨fun h => by
       cases Int.lt_trichotomy u 0 with
       | inl hneg =>
         have : u * d < 0 := Int.mul_neg_of_neg_of_pos hneg hd
         omega
       | inr hr =>
         cases hr with
         | inl h0 => rw [h0, Int.zero_mul] at h; omega
         | inr hp => exact hp,
     fun h => Int.mul_pos h hd⟩
  have hmul_nonneg_iff : ∀ u : Int, 0 ≤ u * d ↔ 0 ≤ u := fun u =>
    ⟨fun h => by
       cases Int.lt_trichotomy u 0 with
       | inl hneg =>
         have : u * d < 0 := Int.mul_neg_of_neg_of_pos hneg hd
         omega
       | inr hr =>
         cases hr with
         | inl h0 => rw [h0]; exact Int.le_refl 0
         | inr hp => exact Int.le_of_lt hp,
     fun h => Int.mul_nonneg h (Int.le_of_lt hd)⟩
  have hsq1 : (a * d) * (a * d) = (a * a) * (d * d) := by grind
  have hsq2 : 2 * ((b * d) * (b * d)) = (2 * (b * b)) * (d * d) := by grind
  have hcmp1 : 2 * ((b * d) * (b * d)) < (a * d) * (a * d) ↔ 2 * (b * b) < a * a := by
    rw [hsq1, hsq2]
    exact ⟨fun h => by
             cases Int.lt_trichotomy (2 * (b * b)) (a * a) with
             | inl hlt => exact hlt
             | inr hr =>
               cases hr with
               | inl heq => rw [heq] at h; omega
               | inr hgt =>
                 have := Int.mul_lt_mul_of_pos_right hgt hd2
                 omega,
           fun h => Int.mul_lt_mul_of_pos_right h hd2⟩
  have hcmp2 : (a * d) * (a * d) < 2 * ((b * d) * (b * d)) ↔ a * a < 2 * (b * b) := by
    rw [hsq1, hsq2]
    exact ⟨fun h => by
             cases Int.lt_trichotomy (a * a) (2 * (b * b)) with
             | inl hlt => exact hlt
             | inr hr =>
               cases hr with
               | inl heq => rw [heq] at h; omega
               | inr hgt =>
                 have := Int.mul_lt_mul_of_pos_right hgt hd2
                 omega,
           fun h => Int.mul_lt_mul_of_pos_right h hd2⟩
  unfold posInt
  rw [hmul_pos_iff, hmul_pos_iff, hmul_nonneg_iff, hmul_nonneg_iff, hcmp1, hcmp2]

private theorem posInt_not_zero : ¬ posInt 0 0 := by
  unfold posInt
  omega

private theorem posInt_not_neg {a b : Int} (h1 : posInt a b) (h2 : posInt (-a) (-b)) : False := by
  unfold posInt at h1 h2
  have hsqa : (-a) * (-a) = a * a := Int.neg_mul_neg a a
  have hsqb : (-b) * (-b) = b * b := Int.neg_mul_neg b b
  rw [hsqa, hsqb] at h2
  omega

private theorem posInt_trichotomy (a b : Int) :
    posInt a b ∨ (a = 0 ∧ b = 0) ∨ posInt (-a) (-b) := by
  have hne : a ≠ 0 ∨ b ≠ 0 → a * a ≠ 2 * (b * b) := fun h heq => by
    obtain ⟨ha, hb⟩ := int_sq_ne_two_mul_sq a b heq
    cases h with
    | inl h1 => exact h1 ha
    | inr h2 => exact h2 hb
  unfold posInt
  have hsqa : (-a) * (-a) = a * a := Int.neg_mul_neg a a
  have hsqb : (-b) * (-b) = b * b := Int.neg_mul_neg b b
  rw [hsqa, hsqb]
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · exact Or.inr (Or.inl ⟨ha0, hb0⟩)
    · subst ha0
      cases Int.lt_trichotomy b 0 with
      | inl hlt => exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inl (by omega)⟩))
      | inr hr =>
        cases hr with
        | inl h0 => exact False.elim (hb0 h0)
        | inr hgt => exact Or.inl (Or.inr ⟨hgt, Or.inl (by omega)⟩)
  · have hneq : a * a ≠ 2 * (b * b) := hne (Or.inl ha0)
    cases Int.lt_trichotomy a 0 with
    | inl ha_neg =>
      cases Int.lt_trichotomy b 0 with
      | inl hb_neg => exact Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))
      | inr hr =>
        cases hr with
        | inl hb0 => exact Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))
        | inr hb_pos =>
          cases Int.lt_trichotomy (a * a) (2 * (b * b)) with
          | inl hlt => exact Or.inl (Or.inr ⟨hb_pos, Or.inr hlt⟩)
          | inr hr2 =>
            cases hr2 with
            | inl heq => exact False.elim (hneq heq)
            | inr hgt => exact Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr hgt⟩))
    | inr hr =>
      cases hr with
      | inl h0 => exact False.elim (ha0 h0)
      | inr ha_pos =>
        cases Int.lt_trichotomy b 0 with
        | inl hb_neg =>
          cases Int.lt_trichotomy (2 * (b * b)) (a * a) with
          | inl hlt => exact Or.inl (Or.inl ⟨ha_pos, Or.inr hlt⟩)
          | inr hr2 =>
            cases hr2 with
            | inl heq => exact False.elim (hneq heq.symm)
            | inr hgt => exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr hgt⟩))
        | inr hr2 =>
          cases hr2 with
          | inl hb0 => exact Or.inl (Or.inl ⟨ha_pos, Or.inl (by omega)⟩)
          | inr hb_pos => exact Or.inl (Or.inl ⟨ha_pos, Or.inl (by omega)⟩)

private theorem aux_diff_sq_gt {p q u v : Int}
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hpu : u < p) (hqv : v < q)
    (h1 : 2 * (q * q) < p * p) (h2 : u * u < 2 * (v * v)) :
    2 * ((q - v) * (q - v)) < (p - u) * (p - u) := by
  have hpv_gt_qu : q * u < p * v := by
    have hlt1 : (2 * (q * q)) * (u * u) < (p * p) * (u * u) :=
      Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos hu hu)
    have hlt2 : (p * p) * (u * u) < (p * p) * (2 * (v * v)) :=
      Int.mul_lt_mul_of_pos_left h2 (Int.mul_pos hp hp)
    have hsqlt : (q * u) * (q * u) < (p * v) * (p * v) := by
      have hl : 2 * ((q * u) * (q * u)) = (2 * (q * q)) * (u * u) := by grind
      have hr : 2 * ((p * v) * (p * v)) = (p * p) * (2 * (v * v)) := by grind
      omega
    exact int_lt_of_sq_lt_sq (Int.le_of_lt (Int.mul_pos hq hu)) (Int.le_of_lt (Int.mul_pos hp hv)) hsqlt
  have hlin : p * (q - v) < q * (p - u) := by
    have : q * (p - u) - p * (q - v) = p * v - q * u := by grind
    omega
  have hsq : (p * (q - v)) * (p * (q - v)) < (q * (p - u)) * (q * (p - u)) :=
    int_sq_lt_sq_of_pos (Int.le_of_lt (Int.mul_pos hp (by omega)))
                        (Int.mul_pos hq (by omega)) hlin
  have hchain : (2 * (q * q)) * ((q - v) * (q - v)) < (p * p) * ((q - v) * (q - v)) :=
    Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos (by omega) (by omega))
  have htot : (q * q) * (2 * ((q - v) * (q - v))) < (q * q) * ((p - u) * (p - u)) := by
    have hl : (p * (q - v)) * (p * (q - v)) = (p * p) * ((q - v) * (q - v)) := by grind
    have hr : (q * (p - u)) * (q * (p - u)) = (q * q) * ((p - u) * (p - u)) := by grind
    have hre : (q * q) * (2 * ((q - v) * (q - v))) = (2 * (q * q)) * ((q - v) * (q - v)) := by grind
    omega
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  cases Int.lt_trichotomy (2 * ((q - v) * (q - v))) ((p - u) * (p - u)) with
  | inl h => exact h
  | inr hr2 =>
    cases hr2 with
    | inl heq => rw [heq] at htot; omega
    | inr hgt =>
      have := Int.mul_lt_mul_of_pos_left hgt hq2
      omega

private theorem aux_diff_sq_lt {p q u v : Int}
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hpu : p < u) (hqv : q < v)
    (h1 : 2 * (q * q) < p * p) (h2 : u * u < 2 * (v * v)) :
    (u - p) * (u - p) < 2 * ((v - q) * (v - q)) := by
  have hpv_gt_qu : q * u < p * v := by
    have hlt1 : (2 * (q * q)) * (u * u) < (p * p) * (u * u) :=
      Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos hu hu)
    have hlt2 : (p * p) * (u * u) < (p * p) * (2 * (v * v)) :=
      Int.mul_lt_mul_of_pos_left h2 (Int.mul_pos hp hp)
    have hsqlt : (q * u) * (q * u) < (p * v) * (p * v) := by
      have hl : 2 * ((q * u) * (q * u)) = (2 * (q * q)) * (u * u) := by grind
      have hr : 2 * ((p * v) * (p * v)) = (p * p) * (2 * (v * v)) := by grind
      omega
    exact int_lt_of_sq_lt_sq (Int.le_of_lt (Int.mul_pos hq hu)) (Int.le_of_lt (Int.mul_pos hp hv)) hsqlt
  have hlin2 : v * (u - p) < u * (v - q) := by
    have : u * (v - q) - v * (u - p) = p * v - q * u := by grind
    omega
  have hsq2 : (v * (u - p)) * (v * (u - p)) < (u * (v - q)) * (u * (v - q)) :=
    int_sq_lt_sq_of_pos (Int.le_of_lt (Int.mul_pos hv (by omega)))
                        (Int.mul_pos hu (by omega)) hlin2
  have hchain : (u * u) * ((v - q) * (v - q)) < (2 * (v * v)) * ((v - q) * (v - q)) :=
    Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos (by omega) (by omega))
  have htot : (v * v) * ((u - p) * (u - p)) < (v * v) * (2 * ((v - q) * (v - q))) := by
    have hl2 : (v * (u - p)) * (v * (u - p)) = (v * v) * ((u - p) * (u - p)) := by grind
    have hr2 : (u * (v - q)) * (u * (v - q)) = (u * u) * ((v - q) * (v - q)) := by grind
    have hre : (v * v) * (2 * ((v - q) * (v - q))) = (2 * (v * v)) * ((v - q) * (v - q)) := by grind
    omega
  have hv2 : 0 < v * v := Int.mul_pos hv hv
  cases Int.lt_trichotomy ((u - p) * (u - p)) (2 * ((v - q) * (v - q))) with
  | inl h => exact h
  | inr hr3 =>
    cases hr3 with
    | inl heq => rw [heq] at htot; omega
    | inr hgt =>
      have := Int.mul_lt_mul_of_pos_left hgt hv2
      omega

private theorem aux_sum_sq_gt {p1 q1 p2 q2 : Int}
    (hp1 : 0 < p1) (hq1 : 0 ≤ q1) (hp2 : 0 < p2) (hq2 : 0 ≤ q2)
    (h1 : 2 * (q1 * q1) < p1 * p1) (h2 : 2 * (q2 * q2) < p2 * p2) :
    2 * ((q1 + q2) * (q1 + q2)) < (p1 + p2) * (p1 + p2) := by
  have hcross : 2 * (q1 * q2) < p1 * p2 := by
    have hsq1 : (2 * (q1 * q2)) * (2 * (q1 * q2)) = (2 * (q1 * q1)) * (2 * (q2 * q2)) := by grind
    have hsq2 : (p1 * p2) * (p1 * p2) = (p1 * p1) * (p2 * p2) := by grind
    have hlt1 : (2 * (q1 * q1)) * (2 * (q2 * q2)) ≤ (2 * (q1 * q1)) * (p2 * p2) :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h2) (Int.mul_nonneg (by omega) (Int.mul_nonneg hq1 hq1))
    have hlt2 : (2 * (q1 * q1)) * (p2 * p2) < (p1 * p1) * (p2 * p2) :=
      Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos hp2 hp2)
    exact int_lt_of_sq_lt_sq (Int.mul_nonneg (by omega) (Int.mul_nonneg hq1 hq2))
                             (Int.le_of_lt (Int.mul_pos hp1 hp2))
                             (by rw [hsq1, hsq2]; exact Int.lt_of_le_of_lt hlt1 hlt2)
  have hexp1 : (q1 + q2) * (q1 + q2) = q1 * q1 + 2 * (q1 * q2) + q2 * q2 := by grind
  have hexp2 : (p1 + p2) * (p1 + p2) = p1 * p1 + 2 * (p1 * p2) + p2 * p2 := by grind
  omega

private theorem aux_sum_sq_lt {u1 v1 u2 v2 : Int}
    (hu1 : 0 ≤ u1) (hv1 : 0 < v1) (hu2 : 0 ≤ u2) (hv2 : 0 < v2)
    (h1 : u1 * u1 < 2 * (v1 * v1)) (h2 : u2 * u2 < 2 * (v2 * v2)) :
    (u1 + u2) * (u1 + u2) < 2 * ((v1 + v2) * (v1 + v2)) := by
  have hcross : u1 * u2 < 2 * (v1 * v2) := by
    have hsq1 : (u1 * u2) * (u1 * u2) = (u1 * u1) * (u2 * u2) := by grind
    have hsq2 : (2 * (v1 * v2)) * (2 * (v1 * v2)) = (2 * (v1 * v1)) * (2 * (v2 * v2)) := by grind
    have hlt1 : (u1 * u1) * (u2 * u2) ≤ (u1 * u1) * (2 * (v2 * v2)) :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h2) (Int.mul_nonneg hu1 hu1)
    have hlt2 : (u1 * u1) * (2 * (v2 * v2)) < (2 * (v1 * v1)) * (2 * (v2 * v2)) :=
      Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos (by omega) (Int.mul_pos hv2 hv2))
    exact int_lt_of_sq_lt_sq (Int.mul_nonneg hu1 hu2)
                             (Int.le_of_lt (Int.mul_pos (by omega) (Int.mul_pos hv1 hv2)))
                             (by rw [hsq1, hsq2]; exact Int.lt_of_le_of_lt hlt1 hlt2)
  have hexp1 : (u1 + u2) * (u1 + u2) = u1 * u1 + 2 * (u1 * u2) + u2 * u2 := by grind
  have hexp2 : (v1 + v2) * (v1 + v2) = v1 * v1 + 2 * (v1 * v2) + v2 * v2 := by grind
  omega

private theorem posInt_add {a1 b1 a2 b2 : Int}
    (h1 : posInt a1 b1) (h2 : posInt a2 b2) : posInt (a1 + a2) (b1 + b2) := by
  have h1_cases : (0 ≤ a1 ∧ 0 ≤ b1 ∧ (0 < a1 ∨ 0 < b1)) ∨
                  (0 < a1 ∧ b1 < 0 ∧ 2 * ((-b1) * (-b1)) < a1 * a1) ∨
                  (a1 < 0 ∧ 0 < b1 ∧ (-a1) * (-a1) < 2 * (b1 * b1)) := by
    unfold posInt at h1
    rcases h1 with ⟨ha, hb | hsq⟩ | ⟨hb, ha | hsq⟩
    · exact Or.inl ⟨by omega, hb, Or.inl ha⟩
    · by_cases hb0 : 0 ≤ b1
      · exact Or.inl ⟨by omega, hb0, Or.inl ha⟩
      · exact Or.inr (Or.inl ⟨ha, by omega, by rw [Int.neg_mul_neg]; exact hsq⟩)
    · exact Or.inl ⟨ha, by omega, Or.inr hb⟩
    · by_cases ha0 : 0 ≤ a1
      · exact Or.inl ⟨ha0, by omega, Or.inr hb⟩
      · exact Or.inr (Or.inr ⟨by omega, hb, by rw [Int.neg_mul_neg]; exact hsq⟩)
  have h2_cases : (0 ≤ a2 ∧ 0 ≤ b2 ∧ (0 < a2 ∨ 0 < b2)) ∨
                  (0 < a2 ∧ b2 < 0 ∧ 2 * ((-b2) * (-b2)) < a2 * a2) ∨
                  (a2 < 0 ∧ 0 < b2 ∧ (-a2) * (-a2) < 2 * (b2 * b2)) := by
    unfold posInt at h2
    rcases h2 with ⟨ha, hb | hsq⟩ | ⟨hb, ha | hsq⟩
    · exact Or.inl ⟨by omega, hb, Or.inl ha⟩
    · by_cases hb0 : 0 ≤ b2
      · exact Or.inl ⟨by omega, hb0, Or.inl ha⟩
      · exact Or.inr (Or.inl ⟨ha, by omega, by rw [Int.neg_mul_neg]; exact hsq⟩)
    · exact Or.inl ⟨ha, by omega, Or.inr hb⟩
    · by_cases ha0 : 0 ≤ a2
      · exact Or.inl ⟨ha0, by omega, Or.inr hb⟩
      · exact Or.inr (Or.inr ⟨by omega, hb, by rw [Int.neg_mul_neg]; exact hsq⟩)
  have hnonneg_plus_pos_neg : ∀ {x1 y1 x2 y2 : Int},
      0 ≤ x1 → 0 ≤ y1 → 0 < x2 → y2 < 0 → 2 * ((-y2) * (-y2)) < x2 * x2 →
      posInt (x1 + x2) (y1 + y2) := by
    intro x1 y1 x2 y2 hx1 hy1 hx2 hy2 hsq
    by_cases hy : 0 ≤ y1 + y2
    · exact Or.inl ⟨by omega, Or.inl hy⟩
    · left
      refine ⟨by omega, Or.inr ?_⟩
      have h1' : (-(y1 + y2)) * (-(y1 + y2)) ≤ (-y2) * (-y2) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have h2' : x2 * x2 ≤ (x1 + x2) * (x1 + x2) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have h3' : (y1 + y2) * (y1 + y2) = (-(y1 + y2)) * (-(y1 + y2)) := (Int.neg_mul_neg _ _).symm
      rw [h3']
      omega
  have hnonneg_plus_neg_pos : ∀ {x1 y1 x2 y2 : Int},
      0 ≤ x1 → 0 ≤ y1 → x2 < 0 → 0 < y2 → (-x2) * (-x2) < 2 * (y2 * y2) →
      posInt (x1 + x2) (y1 + y2) := by
    intro x1 y1 x2 y2 hx1 hy1 hx2 hy2 hsq
    by_cases hx : 0 ≤ x1 + x2
    · exact Or.inr ⟨by omega, Or.inl hx⟩
    · right
      refine ⟨by omega, Or.inr ?_⟩
      have h1' : (-(x1 + x2)) * (-(x1 + x2)) ≤ (-x2) * (-x2) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have h2' : y2 * y2 ≤ (y1 + y2) * (y1 + y2) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have h3' : (x1 + x2) * (x1 + x2) = (-(x1 + x2)) * (-(x1 + x2)) := (Int.neg_mul_neg _ _).symm
      rw [h3']
      omega
  have hcross_case : ∀ {p q u v : Int},
      0 < p → 0 < q → 0 < u → 0 < v →
      2 * (q * q) < p * p → u * u < 2 * (v * v) →
      posInt (p + (-u)) ((-q) + v) := by
    intro p q u v hp hq hu hv h1' h2'
    by_cases hpu : u < p
    · by_cases hqv : v < q
      · left
        refine ⟨by omega, Or.inr ?_⟩
        have h := aux_diff_sq_gt hp hq hu hv hpu hqv h1' h2'
        have heq1 : (-q + v) * (-q + v) = (q - v) * (q - v) := by grind
        have heq2 : p + -u = p - u := by omega
        rw [heq1, heq2]
        exact h
      · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
    · by_cases hqv : q < v
      · by_cases hpu2 : p < u
        · right
          refine ⟨by omega, Or.inr ?_⟩
          have h := aux_diff_sq_lt hp hq hu hv hpu2 hqv h1' h2'
          have heq1 : (p + -u) * (p + -u) = (u - p) * (u - p) := by grind
          have heq2 : -q + v = v - q := by omega
          rw [heq1, heq2]
          exact h
        · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
      · have h1'' : p * p ≤ u * u := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have h2'' : v * v ≤ q * q := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        omega
  rcases h1_cases with ⟨ha1, hb1, hab1⟩ | ⟨ha1, hb1, hsq1⟩ | ⟨ha1, hb1, hsq1⟩ <;>
  rcases h2_cases with ⟨ha2, hb2, hab2⟩ | ⟨ha2, hb2, hsq2⟩ | ⟨ha2, hb2, hsq2⟩
  · rcases hab1 with h | h
    · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
    · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
  · exact hnonneg_plus_pos_neg ha1 hb1 ha2 hb2 hsq2
  · exact hnonneg_plus_neg_pos ha1 hb1 ha2 hb2 hsq2
  · rw [Int.add_comm a1 a2, Int.add_comm b1 b2]
    exact hnonneg_plus_pos_neg ha2 hb2 ha1 hb1 hsq1
  · left
    refine ⟨by omega, Or.inr ?_⟩
    have h := aux_sum_sq_gt ha1 (by omega) ha2 (by omega) hsq1 hsq2
    have heq : (b1 + b2) * (b1 + b2) = (-b1 + -b2) * (-b1 + -b2) := by grind
    rw [heq]
    exact h
  · have h := hcross_case ha1 (by omega : 0 < -b1) (by omega : 0 < -a2) hb2 hsq1 hsq2
    have heq1 : a1 + -(-a2) = a1 + a2 := by omega
    have heq2 : -(-b1) + b2 = b1 + b2 := by omega
    rw [heq1, heq2] at h
    exact h
  · rw [Int.add_comm a1 a2, Int.add_comm b1 b2]
    exact hnonneg_plus_neg_pos ha2 hb2 ha1 hb1 hsq1
  · have h := hcross_case ha2 (by omega : 0 < -b2) (by omega : 0 < -a1) hb1 hsq2 hsq1
    have heq1 : a2 + -(-a1) = a1 + a2 := by omega
    have heq2 : -(-b2) + b1 = b1 + b2 := by omega
    rw [heq1, heq2] at h
    exact h
  · right
    refine ⟨by omega, Or.inr ?_⟩
    have h := aux_sum_sq_lt (by omega) hb1 (by omega) hb2 hsq1 hsq2
    have heq : (a1 + a2) * (a1 + a2) = (-a1 + -a2) * (-a1 + -a2) := by grind
    rw [heq]
    exact h

private theorem posInt_mul {a1 b1 a2 b2 : Int}
    (h1 : posInt a1 b1) (h2 : posInt a2 b2) :
    posInt (a1 * a2 + 2 * (b1 * b2)) (a1 * b2 + b1 * a2) := by
  have h1_cases : (0 ≤ a1 ∧ 0 ≤ b1 ∧ (0 < a1 ∨ 0 < b1)) ∨
                  (0 < a1 ∧ b1 < 0 ∧ 2 * ((-b1) * (-b1)) < a1 * a1) ∨
                  (a1 < 0 ∧ 0 < b1 ∧ (-a1) * (-a1) < 2 * (b1 * b1)) := by
    unfold posInt at h1
    rcases h1 with ⟨ha, hb | hsq⟩ | ⟨hb, ha | hsq⟩
    · exact Or.inl ⟨by omega, hb, Or.inl ha⟩
    · by_cases hb0 : 0 ≤ b1
      · exact Or.inl ⟨by omega, hb0, Or.inl ha⟩
      · exact Or.inr (Or.inl ⟨ha, by omega, by rw [Int.neg_mul_neg]; exact hsq⟩)
    · exact Or.inl ⟨ha, by omega, Or.inr hb⟩
    · by_cases ha0 : 0 ≤ a1
      · exact Or.inl ⟨ha0, by omega, Or.inr hb⟩
      · exact Or.inr (Or.inr ⟨by omega, hb, by rw [Int.neg_mul_neg]; exact hsq⟩)
  have hmul_a : ∀ {c x y : Int}, 0 < c → posInt x y → posInt (c * x) (c * y) := by
    intro c x y hc hxy
    rw [Int.mul_comm c x, Int.mul_comm c y]
    exact (posInt_scale hc).mpr hxy
  have hmul_sqrt2 : ∀ {x y : Int}, posInt x y → posInt (2 * y) x := by
    intro x y hxy
    unfold posInt at hxy ⊢
    rcases hxy with ⟨hx, hy | hsq⟩ | ⟨hy, hx | hsq⟩
    · exact Or.inr ⟨hx, Or.inl (by omega)⟩
    · right
      refine ⟨hx, Or.inr ?_⟩
      have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by grind
      omega
    · exact Or.inl ⟨by omega, Or.inl hx⟩
    · left
      refine ⟨by omega, Or.inr ?_⟩
      have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by grind
      omega
  have hmul_pos_neg : ∀ {p q x y : Int}, 0 < p → 0 < q → 2 * (q * q) < p * p → posInt x y →
      posInt (p * x + 2 * ((-q) * y)) (p * y + (-q) * x) := by
    intro p q x y hp hq hsq hxy
    let A := p * x + 2 * ((-q) * y)
    let B := p * y + (-q) * x
    have hmul_pq : ∀ {u v : Int}, posInt u v → posInt (p * u + 2 * (q * v)) (p * v + q * u) := by
      intro u v huv
      have htmp := posInt_add (hmul_a hp huv) (hmul_a hq (hmul_sqrt2 huv))
      have heq : q * (2 * v) = 2 * (q * v) := by grind
      rw [heq] at htmp
      exact htmp
    have hnormA : p * A + 2 * (q * B) = (p * p - 2 * (q * q)) * x := by grind
    have hnormB : p * B + q * A = (p * p - 2 * (q * q)) * y := by grind
    have hpos_prod : posInt (p * A + 2 * (q * B)) (p * B + q * A) := by
      rw [hnormA, hnormB]
      exact hmul_a (by omega) hxy
    rcases posInt_trichotomy A B with hpos | ⟨hA0, hB0⟩ | hneg
    · exact hpos
    · rw [hA0, hB0] at hpos_prod
      simp only [Int.mul_zero, Int.add_zero] at hpos_prod
      exact False.elim (posInt_not_zero hpos_prod)
    · have hneg_prod := hmul_pq hneg
      have hre1 : p * (-A) + 2 * (q * (-B)) = -(p * A + 2 * (q * B)) := by grind
      have hre2 : p * (-B) + q * (-A) = -(p * B + q * A) := by grind
      rw [hre1, hre2] at hneg_prod
      exact False.elim (posInt_not_neg hpos_prod hneg_prod)
  rcases h1_cases with ⟨ha1, hb1, hab1⟩ | ⟨ha1, hb1, hsq1⟩ | ⟨ha1, hb1, hsq1⟩
  · by_cases ha0 : a1 = 0
    · subst ha0
      have hb_pos : 0 < b1 := by omega
      have htmp := hmul_a hb_pos (hmul_sqrt2 h2)
      have heq1 : b1 * (2 * b2) = 0 * a2 + 2 * (b1 * b2) := by grind
      have heq2 : b1 * a2 = 0 * b2 + b1 * a2 := by grind
      rw [heq1, heq2] at htmp
      exact htmp
    · by_cases hb0 : b1 = 0
      · subst hb0
        have ha_pos : 0 < a1 := by omega
        have htmp := hmul_a ha_pos h2
        have heq1 : a1 * a2 = a1 * a2 + 2 * (0 * b2) := by grind
        have heq2 : a1 * b2 = a1 * b2 + 0 * a2 := by grind
        rw [heq1, heq2] at htmp
        exact htmp
      · have htmp := posInt_add (hmul_a (by omega : 0 < a1) h2)
                                (hmul_a (by omega : 0 < b1) (hmul_sqrt2 h2))
        have heq : b1 * (2 * b2) = 2 * (b1 * b2) := by grind
        rw [heq] at htmp
        exact htmp
  · have h := hmul_pos_neg ha1 (by omega : 0 < -b1) hsq1 h2
    have heq : -(-b1) = b1 := by omega
    rw [heq] at h
    exact h
  · have hsq' : 2 * ((-a1) * (-a1)) < (2 * b1) * (2 * b1) := by
      have h4 : (2 * b1) * (2 * b1) = 4 * (b1 * b1) := by grind
      omega
    have hstep := hmul_pos_neg (by omega : 0 < 2 * b1) (by omega : 0 < -a1) hsq' (hmul_sqrt2 h2)
    have heq1 : (2 * b1) * (2 * b2) + 2 * (- -a1 * a2) = (a1 * a2 + 2 * (b1 * b2)) * 2 := by grind
    have heq2 : (2 * b1) * a2 + - -a1 * (2 * b2) = (a1 * b2 + b1 * a2) * 2 := by grind
    rw [heq1, heq2] at hstep
    exact (posInt_scale (by omega : (0 : Int) < 2)).mp hstep

private def q2Add : QSqrt2 → QSqrt2 → QSqrt2 :=
  Quotient.lift₂ (fun x y => Quotient.mk rawQ2Setoid (rawAdd x y)) (by
    intro x1 y1 x2 y2 hx hy
    have hxa : x1.a * x2.d = x2.a * x1.d := hx.1
    have hxb : x1.b * x2.d = x2.b * x1.d := hx.2
    have hya : y1.a * y2.d = y2.a * y1.d := hy.1
    have hyb : y1.b * y2.d = y2.b * y1.d := hy.2
    apply Quotient.sound
    exact ⟨by unfold rawAdd; grind, by unfold rawAdd; grind⟩)

private def q2Neg : QSqrt2 → QSqrt2 :=
  Quotient.lift (fun x => Quotient.mk rawQ2Setoid (rawNeg x)) (by
    intro x1 x2 hx
    have hxa : x1.a * x2.d = x2.a * x1.d := hx.1
    have hxb : x1.b * x2.d = x2.b * x1.d := hx.2
    apply Quotient.sound
    exact ⟨by unfold rawNeg; grind, by unfold rawNeg; grind⟩)

private def q2Mul : QSqrt2 → QSqrt2 → QSqrt2 :=
  Quotient.lift₂ (fun x y => Quotient.mk rawQ2Setoid (rawMul x y)) (by
    intro x1 y1 x2 y2 hx hy
    have hxa : x1.a * x2.d = x2.a * x1.d := hx.1
    have hxb : x1.b * x2.d = x2.b * x1.d := hx.2
    have hya : y1.a * y2.d = y2.a * y1.d := hy.1
    have hyb : y1.b * y2.d = y2.b * y1.d := hy.2
    apply Quotient.sound
    exact ⟨by unfold rawMul; grind, by unfold rawMul; grind⟩)

private def q2Inv : QSqrt2 → QSqrt2 :=
  Quotient.lift (fun x => Quotient.mk rawQ2Setoid (rawInv x)) (by
    intro x1 x2 hx
    apply Quotient.sound
    have hxa : x1.a * x2.d = x2.a * x1.d := hx.1
    have hxb : x1.b * x2.d = x2.b * x1.d := hx.2
    let N1 := x1.a * x1.a - 2 * (x1.b * x1.b)
    let N2 := x2.a * x2.a - 2 * (x2.b * x2.b)
    have hN : N1 * (x2.d * x2.d) = N2 * (x1.d * x1.d) := by grind
    have hd12 : 0 < x1.d * x1.d := Int.mul_pos x1.hd x1.hd
    have hd22 : 0 < x2.d * x2.d := Int.mul_pos x2.hd x2.hd
    show rawQ2Equiv (rawInv x1) (rawInv x2)
    unfold rawInv
    simp only []
    split
    · next h1 =>
      have h2 : 0 < N2 := by
        have hpos : 0 < N2 * (x1.d * x1.d) := by rw [← hN]; exact Int.mul_pos h1 hd22
        cases Int.lt_trichotomy N2 0 with
        | inl hn => have := Int.mul_neg_of_neg_of_pos hn hd12; omega
        | inr hr =>
          cases hr with
          | inl h0 => rw [h0, Int.zero_mul] at hpos; omega
          | inr hp => exact hp
      rw [dif_pos h2]
      exact ⟨int_mul_right_cancel_pos x1.hd (by grind),
             int_mul_right_cancel_pos x1.hd (by grind)⟩
    · next h1 =>
      have h2_not : ¬ (0 < N2) := fun hp => by
        have hpos : 0 < N1 * (x2.d * x2.d) := by rw [hN]; exact Int.mul_pos hp hd12
        have hle : N1 ≤ 0 := by omega
        have : N1 * (x2.d * x2.d) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hd22)
        omega
      rw [dif_neg h2_not]
      split
      · next h1neg =>
        have h2neg : N2 < 0 := by
          have hneg : N2 * (x1.d * x1.d) < 0 := by rw [← hN]; exact Int.mul_neg_of_neg_of_pos h1neg hd22
          cases Int.lt_trichotomy N2 0 with
          | inl hn => exact hn
          | inr hr =>
            cases hr with
            | inl h0 => rw [h0, Int.zero_mul] at hneg; omega
            | inr hp => exact False.elim (h2_not hp)
        rw [dif_pos h2neg]
        exact ⟨int_mul_right_cancel_pos x1.hd (by grind),
               int_mul_right_cancel_pos x1.hd (by grind)⟩
      · next h1neg =>
        have h10 : N1 = 0 := by omega
        have h20 : N2 = 0 := by
          rw [h10, Int.zero_mul] at hN
          cases Int.mul_eq_zero.mp hN.symm with
          | inl h => exact h
          | inr h => omega
        have h2neg : ¬ (N2 < 0) := by omega
        rw [dif_neg h2neg]
        exact rawQ2Equiv_refl _)

private def q2Lt : QSqrt2 → QSqrt2 → Prop :=
  Quotient.lift₂
    (fun x y => posInt (y.a * x.d - x.a * y.d) (y.b * x.d - x.b * y.d))
    (by
      intro x1 y1 x2 y2 hx hy
      have hxa : x1.a * x2.d = x2.a * x1.d := hx.1
      have hxb : x1.b * x2.d = x2.b * x1.d := hx.2
      have hya : y1.a * y2.d = y2.a * y1.d := hy.1
      have hyb : y1.b * y2.d = y2.b * y1.d := hy.2
      apply propext
      have hscale1 := posInt_scale (a := y1.a * x1.d - x1.a * y1.d)
                                   (b := y1.b * x1.d - x1.b * y1.d)
                                   (Int.mul_pos x2.hd y2.hd)
      have hscale2 := posInt_scale (a := y2.a * x2.d - x2.a * y2.d)
                                   (b := y2.b * x2.d - x2.b * y2.d)
                                   (Int.mul_pos x1.hd y1.hd)
      have heqA : (y1.a * x1.d - x1.a * y1.d) * (x2.d * y2.d) =
                  (y2.a * x2.d - x2.a * y2.d) * (x1.d * y1.d) := by grind
      have heqB : (y1.b * x1.d - x1.b * y1.d) * (x2.d * y2.d) =
                  (y2.b * x2.d - x2.b * y2.d) * (x1.d * y1.d) := by grind
      rw [← hscale1, heqA, heqB, hscale2])

private def qSqrt2Field : OrderedFieldData where
  K := QSqrt2
  zero := q2Zero
  one := q2One
  add := q2Add
  neg := q2Neg
  mul := q2Mul
  inv := q2Inv
  lt := q2Lt
  add_assoc := fun x y z => by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    apply Quotient.sound
    exact ⟨by unfold rawAdd; simp only []; grind, by unfold rawAdd; simp only []; grind⟩
  add_comm := fun x y => by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    apply Quotient.sound
    exact ⟨by grind [rawQ2Equiv, rawAdd], by grind [rawQ2Equiv, rawAdd]⟩
  zero_add := fun x => by
    refine Quotient.inductionOn x ?_
    intro a
    apply Quotient.sound
    exact ⟨by grind [rawQ2Equiv, rawAdd], by grind [rawQ2Equiv, rawAdd]⟩
  add_neg_cancel := fun x => by
    refine Quotient.inductionOn x ?_
    intro a
    apply Quotient.sound
    exact ⟨by grind [rawQ2Equiv, rawAdd, rawNeg], by grind [rawQ2Equiv, rawAdd, rawNeg]⟩
  mul_assoc := fun x y z => by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    apply Quotient.sound
    exact ⟨by grind [rawQ2Equiv, rawMul], by grind [rawQ2Equiv, rawMul]⟩
  mul_comm := fun x y => by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    apply Quotient.sound
    exact ⟨by grind [rawQ2Equiv, rawMul], by grind [rawQ2Equiv, rawMul]⟩
  one_mul := fun x => by
    refine Quotient.inductionOn x ?_
    intro a
    apply Quotient.sound
    exact ⟨by grind [rawQ2Equiv, rawMul], by grind [rawQ2Equiv, rawMul]⟩
  left_distrib := fun x y z => by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    apply Quotient.sound
    exact ⟨by unfold rawMul rawAdd; simp only []; grind, by unfold rawMul rawAdd; simp only []; grind⟩
  zero_ne_one := fun h => by
    have heq := Quotient.exact h
    have h1 : (0 : Int) * 1 = 1 * 1 := heq.1
    omega
  mul_inv_cancel := fun x hx => by
    refine Quotient.inductionOn x (fun a ha => ?_) hx
    have hab : a.a ≠ 0 ∨ a.b ≠ 0 := by
      by_cases h1 : a.a = 0
      · by_cases h2 : a.b = 0
        · exfalso
          apply ha
          apply Quotient.sound
          exact ⟨by grind [rawQ2Equiv], by grind [rawQ2Equiv]⟩
        · exact Or.inr h2
      · exact Or.inl h1
    have hN : a.a * a.a - 2 * (a.b * a.b) ≠ 0 := fun h0 => by
      have heq : a.a * a.a = 2 * (a.b * a.b) := by omega
      obtain ⟨h1, h2⟩ := int_sq_ne_two_mul_sq a.a a.b heq
      cases hab with
      | inl h => exact h h1
      | inr h => exact h h2
    apply Quotient.sound
    show rawQ2Equiv (rawMul a (rawInv a)) ⟨1, 0, 1, by decide⟩
    unfold rawInv
    simp only []
    split
    · next hpos =>
      exact ⟨by grind [rawQ2Equiv, rawMul], by grind [rawQ2Equiv, rawMul]⟩
    · next hpos =>
      have hneg : a.a * a.a - 2 * (a.b * a.b) < 0 := by omega
      rw [dif_pos hneg]
      exact ⟨by grind [rawQ2Equiv, rawMul], by grind [rawQ2Equiv, rawMul]⟩
  lt_irrefl := fun x => by
    refine Quotient.inductionOn x ?_
    intro a h
    change posInt (a.a * a.d - a.a * a.d) (a.b * a.d - a.b * a.d) at h
    rw [Int.sub_self, Int.sub_self] at h
    exact posInt_not_zero h
  lt_trans := fun x y z => by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c hab hbc
    have h1 : posInt ((b.a * a.d - a.a * b.d) * c.d) ((b.b * a.d - a.b * b.d) * c.d) :=
      (posInt_scale c.hd).mpr hab
    have h2 : posInt ((c.a * b.d - b.a * c.d) * a.d) ((c.b * b.d - b.b * c.d) * a.d) :=
      (posInt_scale a.hd).mpr hbc
    have hsum := posInt_add h1 h2
    have heqA : (b.a * a.d - a.a * b.d) * c.d + (c.a * b.d - b.a * c.d) * a.d =
                (c.a * a.d - a.a * c.d) * b.d := by grind
    have heqB : (b.b * a.d - a.b * b.d) * c.d + (c.b * b.d - b.b * c.d) * a.d =
                (c.b * a.d - a.b * c.d) * b.d := by grind
    rw [heqA, heqB] at hsum
    exact (posInt_scale b.hd).mp hsum
  lt_total := fun x y => by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    rcases posInt_trichotomy (b.a * a.d - a.a * b.d) (b.b * a.d - a.b * b.d) with h1 | ⟨hA, hB⟩ | h2
    · exact Or.inl h1
    · right; left
      apply Quotient.sound
      exact ⟨by omega, by omega⟩
    · right; right
      have heqA : -(b.a * a.d - a.a * b.d) = a.a * b.d - b.a * a.d := by omega
      have heqB : -(b.b * a.d - a.b * b.d) = a.b * b.d - b.b * a.d := by omega
      rw [heqA, heqB] at h2
      exact h2
  add_lt_add_left := fun x y z => by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c hab
    change posInt ((c.a * b.d + b.a * c.d) * (c.d * a.d) - (c.a * a.d + a.a * c.d) * (c.d * b.d))
                  ((c.b * b.d + b.b * c.d) * (c.d * a.d) - (c.b * a.d + a.b * c.d) * (c.d * b.d))
    have heqA : (c.a * b.d + b.a * c.d) * (c.d * a.d) - (c.a * a.d + a.a * c.d) * (c.d * b.d) =
                (b.a * a.d - a.a * b.d) * (c.d * c.d) := by grind
    have heqB : (c.b * b.d + b.b * c.d) * (c.d * a.d) - (c.b * a.d + a.b * c.d) * (c.d * b.d) =
                (b.b * a.d - a.b * b.d) * (c.d * c.d) := by grind
    rw [heqA, heqB]
    exact (posInt_scale (Int.mul_pos c.hd c.hd)).mpr hab
  mul_pos := fun x y => by
    refine Quotient.inductionOn₂ x y ?_
    intro a b ha hb
    change posInt (a.a * 1 - 0 * a.d) (a.b * 1 - 0 * a.d) at ha
    change posInt (b.a * 1 - 0 * b.d) (b.b * 1 - 0 * b.d) at hb
    simp only [Int.mul_one, Int.zero_mul, Int.sub_zero] at ha hb
    change posInt ((a.a * b.a + 2 * (a.b * b.b)) * 1 - 0 * (a.d * b.d))
                  ((a.a * b.b + a.b * b.a) * 1 - 0 * (a.d * b.d))
    simp only [Int.mul_one, Int.zero_mul, Int.sub_zero]
    exact posInt_mul ha hb

private theorem q2_ofNat (n : Nat) :
    ofNat qSqrt2Field n = Quotient.mk rawQ2Setoid ⟨Int.ofNat n, 0, 1, by decide⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold ofNat
    rw [ih]
    apply Quotient.sound
    exact ⟨by grind [rawQ2Equiv, rawAdd], by grind [rawQ2Equiv, rawAdd]⟩

private theorem q2_ofInt (z : Int) :
    ofInt qSqrt2Field z = Quotient.mk rawQ2Setoid ⟨z, 0, 1, by decide⟩ := by
  cases z with
  | ofNat n => exact q2_ofNat n
  | negSucc n =>
    change q2Neg (ofNat qSqrt2Field (n + 1)) = Quotient.mk rawQ2Setoid ⟨Int.negSucc n, 0, 1, by decide⟩
    rw [q2_ofNat (n + 1)]
    apply Quotient.sound
    exact ⟨by grind [rawQ2Equiv, rawNeg], by grind [rawQ2Equiv, rawNeg]⟩

private theorem part3_qsqrt2_witness :
    ∃ (F : OrderedFieldData) (α : F.K),
      F.mul α α = F.add F.one F.one ∧
      α ≠ F.zero ∧
      ¬ IsRational F α ∧
      ¬ ReplicaClosed F α := by
  have hne : q2Sqrt2 ≠ qSqrt2Field.zero := fun h => by
    have heq := Quotient.exact h
    have h2 : (1 : Int) * 1 = 0 * 1 := heq.2
    omega
  have hirr : ¬ IsRational qSqrt2Field q2Sqrt2 := fun ⟨p, q, hq, hmul⟩ => by
    rw [q2_ofInt q, q2_ofInt p] at hmul
    have heq := Quotient.exact hmul
    have h2 : (q * 1 + 0 * 0) * 1 = 0 * (1 * 1) := heq.2
    omega
  refine ⟨qSqrt2Field, q2Sqrt2, ?_, hne, hirr, ?_⟩
  · apply Quotient.sound
    show rawQ2Equiv (rawMul ⟨0, 1, 1, by decide⟩ ⟨0, 1, 1, by decide⟩)
                    (rawAdd ⟨1, 0, 1, by decide⟩ ⟨1, 0, 1, by decide⟩)
    unfold rawQ2Equiv rawMul rawAdd
    decide
  · intro hclosed
    exact hirr ((part2_chevalley_replica qSqrt2Field q2Sqrt2 hne).1.mp hclosed)

/-! ### Section 5: Part 4 — Rational-slope algebraic group `G_{p,q}(K)` and dual numbers -/

private theorem dualPow_one_eps (F : OrderedFieldData) (a' : F.K) (n : Nat) :
    dualPow F ⟨F.one, a'⟩ n = ⟨F.one, F.mul (ofNat F n) a'⟩ := by
  induction n with
  | zero =>
    unfold dualPow ofNat
    rw [f_zero_mul]
  | succ k ih =>
    unfold dualPow ofNat
    rw [ih]
    unfold dualMul
    simp only []
    rw [F.one_mul, F.one_mul, f_mul_one, f_right_distrib, F.one_mul, F.add_comm a']

private theorem part4_rational_group (F : OrderedFieldData) (p q : Nat) :
    InGpq F p q (mat3Id F) ∧
    (∀ A B, InGpq F p q A → InGpq F p q B → InGpq F p q (mat3Mul F A B)) ∧
    (∀ A, InGpq F p q A → ∃ B, InGpq F p q B ∧ mat3Mul F A B = mat3Id F ∧ mat3Mul F B A = mat3Id F) ∧
    (∀ a' b' : F.K,
      dualPow F ⟨F.one, a'⟩ p = dualPow F ⟨F.one, b'⟩ q ↔
      F.mul (ofNat F p) a' = F.mul (ofNat F q) b') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨F.one, F.one, F.zero, F.zero, ?_, F.zero_ne_one.symm, F.zero_ne_one.symm, ?_⟩
    · apply mat3_ext <;> rfl
    · rw [pow_one, pow_one]
  · intro A B ⟨a1, b1, u1, v1, hA, ha1, hb1, hpq1⟩ ⟨a2, b2, u2, v2, hB, ha2, hb2, hpq2⟩
    refine ⟨F.mul a1 a2, F.mul b1 b2, F.add (F.mul a1 u2) u1, F.add (F.mul b1 v2) v1,
            ?_, f_mul_ne_zero F ha1 ha2, f_mul_ne_zero F hb1 hb2, ?_⟩
    · rw [hA, hB]
      apply mat3_ext
      · change F.add (F.add (F.mul a1 a2) (F.mul F.zero F.zero)) (F.mul u1 F.zero) = F.mul a1 a2
        rw [f_mul_zero, f_mul_zero, f_add_zero, f_add_zero]
      · change F.add (F.add (F.mul a1 F.zero) (F.mul F.zero b2)) (F.mul u1 F.zero) = F.zero
        rw [f_mul_zero, f_zero_mul, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul a1 u2) (F.mul F.zero v2)) (F.mul u1 F.one) = F.add (F.mul a1 u2) u1
        rw [f_zero_mul, f_add_zero, f_mul_one]
      · change F.add (F.add (F.mul F.zero a2) (F.mul b1 F.zero)) (F.mul v1 F.zero) = F.zero
        rw [f_zero_mul, f_mul_zero, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul F.zero F.zero) (F.mul b1 b2)) (F.mul v1 F.zero) = F.mul b1 b2
        rw [f_zero_mul, f_mul_zero, F.zero_add, f_add_zero]
      · change F.add (F.add (F.mul F.zero u2) (F.mul b1 v2)) (F.mul v1 F.one) = F.add (F.mul b1 v2) v1
        rw [f_zero_mul, F.zero_add, f_mul_one]
      · change F.add (F.add (F.mul F.zero a2) (F.mul F.zero F.zero)) (F.mul F.one F.zero) = F.zero
        rw [f_zero_mul, f_zero_mul, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul F.zero F.zero) (F.mul F.zero b2)) (F.mul F.one F.zero) = F.zero
        rw [f_zero_mul, f_zero_mul, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul F.zero u2) (F.mul F.zero v2)) (F.mul F.one F.one) = F.one
        rw [f_zero_mul, f_zero_mul, F.one_mul, F.zero_add, F.zero_add]
    · rw [pow_mul, pow_mul, hpq1, hpq2]
  · intro A ⟨a, b, u, v, hA, ha, hb, hpq⟩
    let B := affineMat3 F (F.inv a) (F.inv b) (F.neg (F.mul (F.inv a) u)) (F.neg (F.mul (F.inv b) v))
    refine ⟨B, ⟨F.inv a, F.inv b, F.neg (F.mul (F.inv a) u), F.neg (F.mul (F.inv b) v),
                rfl, f_inv_ne_zero F ha, f_inv_ne_zero F hb, ?_⟩, ?_, ?_⟩
    · rw [pow_inv F ha, pow_inv F hb, hpq]
    · rw [hA]
      apply mat3_ext
      · change F.add (F.add (F.mul a (F.inv a)) (F.mul F.zero F.zero)) (F.mul u F.zero) = F.one
        rw [F.mul_inv_cancel a ha, f_mul_zero, f_mul_zero, f_add_zero, f_add_zero]
      · change F.add (F.add (F.mul a F.zero) (F.mul F.zero (F.inv b))) (F.mul u F.zero) = F.zero
        rw [f_mul_zero, f_zero_mul, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul a (F.neg (F.mul (F.inv a) u))) (F.mul F.zero _)) (F.mul u F.one) = F.zero
        rw [f_zero_mul, f_add_zero, f_mul_one, f_mul_neg, ← F.mul_assoc, F.mul_inv_cancel a ha,
            F.one_mul, f_neg_add_cancel]
      · change F.add (F.add (F.mul F.zero (F.inv a)) (F.mul b F.zero)) (F.mul v F.zero) = F.zero
        rw [f_zero_mul, f_mul_zero, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul F.zero F.zero) (F.mul b (F.inv b))) (F.mul v F.zero) = F.one
        rw [f_zero_mul, F.mul_inv_cancel b hb, f_mul_zero, F.zero_add, f_add_zero]
      · change F.add (F.add (F.mul F.zero _) (F.mul b (F.neg (F.mul (F.inv b) v)))) (F.mul v F.one) = F.zero
        rw [f_zero_mul, F.zero_add, f_mul_one, f_mul_neg, ← F.mul_assoc, F.mul_inv_cancel b hb,
            F.one_mul, f_neg_add_cancel]
      · change F.add (F.add (F.mul F.zero (F.inv a)) (F.mul F.zero F.zero)) (F.mul F.one F.zero) = F.zero
        rw [f_zero_mul, f_zero_mul, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul F.zero F.zero) (F.mul F.zero (F.inv b))) (F.mul F.one F.zero) = F.zero
        rw [f_zero_mul, f_zero_mul, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul F.zero _) (F.mul F.zero _)) (F.mul F.one F.one) = F.one
        rw [f_zero_mul, f_zero_mul, F.one_mul, F.zero_add, F.zero_add]
    · rw [hA]
      apply mat3_ext
      · change F.add (F.add (F.mul (F.inv a) a) (F.mul F.zero F.zero)) (F.mul _ F.zero) = F.one
        rw [f_inv_mul_cancel F ha, f_mul_zero, f_mul_zero, f_add_zero, f_add_zero]
      · change F.add (F.add (F.mul (F.inv a) F.zero) (F.mul F.zero b)) (F.mul _ F.zero) = F.zero
        rw [f_mul_zero, f_zero_mul, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul (F.inv a) u) (F.mul F.zero v))
                     (F.mul (F.neg (F.mul (F.inv a) u)) F.one) = F.zero
        rw [f_zero_mul, f_add_zero, f_mul_one, F.add_neg_cancel]
      · change F.add (F.add (F.mul F.zero a) (F.mul (F.inv b) F.zero)) (F.mul _ F.zero) = F.zero
        rw [f_zero_mul, f_mul_zero, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul F.zero F.zero) (F.mul (F.inv b) b)) (F.mul _ F.zero) = F.one
        rw [f_zero_mul, f_inv_mul_cancel F hb, f_mul_zero, F.zero_add, f_add_zero]
      · change F.add (F.add (F.mul F.zero u) (F.mul (F.inv b) v))
                     (F.mul (F.neg (F.mul (F.inv b) v)) F.one) = F.zero
        rw [f_zero_mul, F.zero_add, f_mul_one, F.add_neg_cancel]
      · change F.add (F.add (F.mul F.zero a) (F.mul F.zero F.zero)) (F.mul F.one F.zero) = F.zero
        rw [f_zero_mul, f_zero_mul, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul F.zero F.zero) (F.mul F.zero b)) (F.mul F.one F.zero) = F.zero
        rw [f_zero_mul, f_zero_mul, f_mul_zero, F.zero_add, F.zero_add]
      · change F.add (F.add (F.mul F.zero u) (F.mul F.zero v)) (F.mul F.one F.one) = F.one
        rw [f_zero_mul, f_zero_mul, F.one_mul, F.zero_add, F.zero_add]
  · intro a' b'
    rw [dualPow_one_eps, dualPow_one_eps]
    constructor
    · intro h
      exact congrArg Dual.eps h
    · intro h
      rw [h]

/-! ### Section 6: Part 5 — Nilpotent 3D Heisenberg Lie algebra `h_3` -/

private theorem part5_heisenberg (F : OrderedFieldData) :
    (∀ u, heisBracket F u u = vec3Zero F) ∧
    (∀ u v w, heisBracket F u (heisBracket F v w) = vec3Zero F) ∧
    (∀ v, (∀ w, heisBracket F v w = vec3Zero F) ↔ v.c0 = F.zero ∧ v.c1 = F.zero) ∧
    (∀ v, mat3Mul F (heisAd F v) (heisAd F v) = mat3Zero F) ∧
    (∀ u v, mat3Mul F (heisExpAd F u) (heisExpAd F v) = heisExpAd F (vec3Add F u v)) ∧
    (∀ v, mat3Sub F (heisExpAd F v) (mat3Id F) = heisAd F v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    unfold heisBracket vec3Zero
    rw [F.mul_comm u.c1 u.c0, f_sub_self]
  · intro u v w
    unfold heisBracket vec3Zero
    rw [f_mul_zero, f_mul_zero, f_sub_self]
  · intro v
    constructor
    · intro h
      have h1 := congrArg Vec3.c2 (h ⟨F.zero, F.one, F.zero⟩)
      have h2 := congrArg Vec3.c2 (h ⟨F.one, F.zero, F.zero⟩)
      change sub F (F.mul v.c0 F.one) (F.mul v.c1 F.zero) = F.zero at h1
      change sub F (F.mul v.c0 F.zero) (F.mul v.c1 F.one) = F.zero at h2
      rw [f_mul_one, f_mul_zero, f_sub_zero] at h1
      rw [f_mul_zero, f_mul_one, f_zero_sub] at h2
      exact ⟨h1, f_neg_inj F (by rw [h2, f_neg_zero])⟩
    · intro ⟨h0, h1⟩ w
      unfold heisBracket vec3Zero
      rw [h0, h1, f_zero_mul, f_zero_mul, f_sub_self]
  · intro v
    apply mat3_ext
    · change F.add (F.add (F.mul F.zero F.zero) (F.mul F.zero F.zero)) (F.mul F.zero (F.neg v.c1)) = F.zero
      simp only [f_zero_mul, F.zero_add]
    · change F.add (F.add (F.mul F.zero F.zero) (F.mul F.zero F.zero)) (F.mul F.zero v.c0) = F.zero
      simp only [f_zero_mul, F.zero_add]
    · change F.add (F.add (F.mul F.zero F.zero) (F.mul F.zero F.zero)) (F.mul F.zero F.zero) = F.zero
      simp only [f_zero_mul, F.zero_add]
    · change F.add (F.add (F.mul F.zero F.zero) (F.mul F.zero F.zero)) (F.mul F.zero (F.neg v.c1)) = F.zero
      simp only [f_zero_mul, F.zero_add]
    · change F.add (F.add (F.mul F.zero F.zero) (F.mul F.zero F.zero)) (F.mul F.zero v.c0) = F.zero
      simp only [f_zero_mul, F.zero_add]
    · change F.add (F.add (F.mul F.zero F.zero) (F.mul F.zero F.zero)) (F.mul F.zero F.zero) = F.zero
      simp only [f_zero_mul, F.zero_add]
    · change F.add (F.add (F.mul (F.neg v.c1) F.zero) (F.mul v.c0 F.zero)) (F.mul F.zero (F.neg v.c1)) = F.zero
      simp only [f_mul_zero, f_zero_mul, F.zero_add]
    · change F.add (F.add (F.mul (F.neg v.c1) F.zero) (F.mul v.c0 F.zero)) (F.mul F.zero v.c0) = F.zero
      simp only [f_mul_zero, f_zero_mul, F.zero_add]
    · change F.add (F.add (F.mul (F.neg v.c1) F.zero) (F.mul v.c0 F.zero)) (F.mul F.zero F.zero) = F.zero
      simp only [f_mul_zero, F.zero_add]
  · intro u v
    apply mat3_ext
    · change F.add (F.add (F.mul (F.add F.one F.zero) (F.add F.one F.zero))
                          (F.mul (F.add F.zero F.zero) (F.add F.zero F.zero)))
                   (F.mul (F.add F.zero F.zero) (F.add F.zero (F.neg v.c1))) = F.add F.one F.zero
      simp only [f_add_zero, F.zero_add, F.one_mul, f_zero_mul]
    · change F.add (F.add (F.mul (F.add F.one F.zero) (F.add F.zero F.zero))
                          (F.mul (F.add F.zero F.zero) (F.add F.one F.zero)))
                   (F.mul (F.add F.zero F.zero) (F.add F.zero v.c0)) = F.add F.zero F.zero
      simp only [f_add_zero, F.zero_add, f_mul_zero, f_zero_mul]
    · change F.add (F.add (F.mul (F.add F.one F.zero) (F.add F.zero F.zero))
                          (F.mul (F.add F.zero F.zero) (F.add F.zero F.zero)))
                   (F.mul (F.add F.zero F.zero) (F.add F.one F.zero)) = F.add F.zero F.zero
      simp only [f_add_zero, F.zero_add, f_mul_zero, f_zero_mul]
    · change F.add (F.add (F.mul (F.add F.zero F.zero) (F.add F.one F.zero))
                          (F.mul (F.add F.one F.zero) (F.add F.zero F.zero)))
                   (F.mul (F.add F.zero F.zero) (F.add F.zero (F.neg v.c1))) = F.add F.zero F.zero
      simp only [f_add_zero, F.zero_add, f_mul_zero, f_zero_mul]
    · change F.add (F.add (F.mul (F.add F.zero F.zero) (F.add F.zero F.zero))
                          (F.mul (F.add F.one F.zero) (F.add F.one F.zero)))
                   (F.mul (F.add F.zero F.zero) (F.add F.zero v.c0)) = F.add F.one F.zero
      simp only [f_add_zero, F.zero_add, F.one_mul, f_zero_mul]
    · change F.add (F.add (F.mul (F.add F.zero F.zero) (F.add F.zero F.zero))
                          (F.mul (F.add F.one F.zero) (F.add F.zero F.zero)))
                   (F.mul (F.add F.zero F.zero) (F.add F.one F.zero)) = F.add F.zero F.zero
      simp only [f_add_zero, F.zero_add, f_mul_zero, f_zero_mul]
    · change F.add (F.add (F.mul (F.add F.zero (F.neg u.c1)) (F.add F.one F.zero))
                          (F.mul (F.add F.zero u.c0) (F.add F.zero F.zero)))
                   (F.mul (F.add F.one F.zero) (F.add F.zero (F.neg v.c1))) =
             F.add F.zero (F.neg (F.add u.c1 v.c1))
      simp only [F.zero_add, f_add_zero, f_mul_one, f_mul_zero, F.one_mul, f_neg_add]
    · change F.add (F.add (F.mul (F.add F.zero (F.neg u.c1)) (F.add F.zero F.zero))
                          (F.mul (F.add F.zero u.c0) (F.add F.one F.zero)))
                   (F.mul (F.add F.one F.zero) (F.add F.zero v.c0)) =
             F.add F.zero (F.add u.c0 v.c0)
      simp only [F.zero_add, f_add_zero, f_mul_zero, f_mul_one, F.one_mul]
    · change F.add (F.add (F.mul (F.add F.zero (F.neg u.c1)) (F.add F.zero F.zero))
                          (F.mul (F.add F.zero u.c0) (F.add F.zero F.zero)))
                   (F.mul (F.add F.one F.zero) (F.add F.one F.zero)) = F.add F.one F.zero
      simp only [F.zero_add, f_add_zero, f_mul_zero, F.one_mul]
  · intro v
    funext i j
    unfold mat3Sub heisExpAd mat3Add sub
    rw [F.add_comm (mat3Id F i j), F.add_assoc, F.add_neg_cancel, f_add_zero]

/-! ### Section 7: Part 6 — Semisimple contrast (`SL_3` vs `SL_2`) -/

private def elem3 (F : OrderedFieldData) (p q : Fin 3) : Mat3 F.K :=
  fun i j => if i = j then F.one else if i = p ∧ j = q then F.one else F.zero

private theorem det3_elem01 (F : OrderedFieldData) : det3 F (elem3 F 0 1) = F.one := by
  change F.add (sub F (F.mul F.one (sub F (F.mul F.one F.one) (F.mul F.zero F.zero)))
                      (F.mul F.one (sub F (F.mul F.zero F.one) (F.mul F.zero F.zero))))
               (F.mul F.zero (sub F (F.mul F.zero F.zero) (F.mul F.one F.zero))) = F.one
  simp only [F.one_mul, f_zero_mul, f_sub_zero, f_add_zero]

private theorem det3_elem10 (F : OrderedFieldData) : det3 F (elem3 F 1 0) = F.one := by
  change F.add (sub F (F.mul F.one (sub F (F.mul F.one F.one) (F.mul F.zero F.zero)))
                      (F.mul F.zero (sub F (F.mul F.one F.one) (F.mul F.zero F.zero))))
               (F.mul F.zero (sub F (F.mul F.one F.zero) (F.mul F.one F.zero))) = F.one
  simp only [F.one_mul, f_zero_mul, f_sub_zero, f_add_zero]

private theorem det3_elem02 (F : OrderedFieldData) : det3 F (elem3 F 0 2) = F.one := by
  change F.add (sub F (F.mul F.one (sub F (F.mul F.one F.one) (F.mul F.zero F.zero)))
                      (F.mul F.zero (sub F (F.mul F.zero F.one) (F.mul F.zero F.zero))))
               (F.mul F.one (sub F (F.mul F.zero F.zero) (F.mul F.one F.zero))) = F.one
  simp only [F.one_mul, f_zero_mul, f_sub_zero, f_add_zero]

private theorem det3_elem20 (F : OrderedFieldData) : det3 F (elem3 F 2 0) = F.one := by
  change F.add (sub F (F.mul F.one (sub F (F.mul F.one F.one) (F.mul F.zero F.zero)))
                      (F.mul F.zero (sub F (F.mul F.zero F.one) (F.mul F.zero F.one))))
               (F.mul F.zero (sub F (F.mul F.zero F.zero) (F.mul F.one F.one))) = F.one
  simp only [F.one_mul, f_zero_mul, f_sub_zero, f_add_zero]

private theorem sl3_center_trivial (F : OrderedFieldData) (A : Mat3 F.K)
    (hdet : det3 F A = F.one)
    (hcomm : ∀ B : Mat3 F.K, det3 F B = F.one → mat3Mul F A B = mat3Mul F B A) :
    A = mat3Id F := by
  have h01 := hcomm (elem3 F 0 1) (det3_elem01 F)
  have h10 := hcomm (elem3 F 1 0) (det3_elem10 F)
  have h02 := hcomm (elem3 F 0 2) (det3_elem02 F)
  have h20 := hcomm (elem3 F 2 0) (det3_elem20 F)
  have get : ∀ {X Y : Mat3 F.K}, X = Y → ∀ i j, X i j = Y i j := fun h i j => congrFun (congrFun h i) j
  have a10 : A 1 0 = F.zero := by
    have h := get h01 1 1
    change F.add (F.add (F.mul (A 1 0) F.one) (F.mul (A 1 1) F.one)) (F.mul (A 1 2) F.zero) =
           F.add (F.add (F.mul F.zero (A 0 1)) (F.mul F.one (A 1 1))) (F.mul F.zero (A 2 1)) at h
    rw [f_mul_one, f_mul_one, f_mul_zero, f_add_zero, f_zero_mul, F.one_mul, f_zero_mul,
        F.zero_add, f_add_zero] at h
    have h' : F.add (A 1 0) (A 1 1) = F.add F.zero (A 1 1) := by rw [F.zero_add]; exact h
    exact f_add_right_cancel F h'
  have a20 : A 2 0 = F.zero := by
    have h := get h01 2 1
    change F.add (F.add (F.mul (A 2 0) F.one) (F.mul (A 2 1) F.one)) (F.mul (A 2 2) F.zero) =
           F.add (F.add (F.mul F.zero (A 0 1)) (F.mul F.zero (A 1 1))) (F.mul F.one (A 2 1)) at h
    rw [f_mul_one, f_mul_one, f_mul_zero, f_add_zero, f_zero_mul, f_zero_mul, F.one_mul,
        F.zero_add, F.zero_add] at h
    have h' : F.add (A 2 0) (A 2 1) = F.add F.zero (A 2 1) := by rw [F.zero_add]; exact h
    exact f_add_right_cancel F h'
  have a01 : A 0 1 = F.zero := by
    have h := get h10 0 0
    change F.add (F.add (F.mul (A 0 0) F.one) (F.mul (A 0 1) F.one)) (F.mul (A 0 2) F.zero) =
           F.add (F.add (F.mul F.one (A 0 0)) (F.mul F.zero (A 1 0))) (F.mul F.zero (A 2 0)) at h
    rw [f_mul_one, f_mul_one, f_mul_zero, f_add_zero, F.one_mul, f_zero_mul, f_zero_mul,
        f_add_zero, f_add_zero] at h
    have h' : F.add (A 0 0) (A 0 1) = F.add (A 0 0) F.zero := by rw [f_add_zero]; exact h
    exact f_add_left_cancel F h'
  have a21 : A 2 1 = F.zero := by
    have h := get h10 2 0
    change F.add (F.add (F.mul (A 2 0) F.one) (F.mul (A 2 1) F.one)) (F.mul (A 2 2) F.zero) =
           F.add (F.add (F.mul F.zero (A 0 0)) (F.mul F.zero (A 1 0))) (F.mul F.one (A 2 0)) at h
    rw [f_mul_one, f_mul_one, f_mul_zero, f_add_zero, f_zero_mul, f_zero_mul, F.one_mul,
        F.zero_add, F.zero_add] at h
    have h' : F.add (A 2 0) (A 2 1) = F.add (A 2 0) F.zero := by rw [f_add_zero]; exact h
    exact f_add_left_cancel F h'
  have a02 : A 0 2 = F.zero := by
    have h := get h20 0 0
    change F.add (F.add (F.mul (A 0 0) F.one) (F.mul (A 0 1) F.zero)) (F.mul (A 0 2) F.one) =
           F.add (F.add (F.mul F.one (A 0 0)) (F.mul F.zero (A 1 0))) (F.mul F.zero (A 2 0)) at h
    rw [f_mul_one, f_mul_zero, f_add_zero, f_mul_one, F.one_mul, f_zero_mul, f_zero_mul,
        f_add_zero, f_add_zero] at h
    have h' : F.add (A 0 0) (A 0 2) = F.add (A 0 0) F.zero := by rw [f_add_zero]; exact h
    exact f_add_left_cancel F h'
  have a12 : A 1 2 = F.zero := by
    have h := get h20 1 0
    change F.add (F.add (F.mul (A 1 0) F.one) (F.mul (A 1 1) F.zero)) (F.mul (A 1 2) F.one) =
           F.add (F.add (F.mul F.zero (A 0 0)) (F.mul F.one (A 1 0))) (F.mul F.zero (A 2 0)) at h
    rw [f_mul_one, f_mul_zero, f_add_zero, f_mul_one, f_zero_mul, F.one_mul, f_zero_mul,
        F.zero_add, f_add_zero] at h
    have h' : F.add (A 1 0) (A 1 2) = F.add (A 1 0) F.zero := by rw [f_add_zero]; exact h
    exact f_add_left_cancel F h'
  have d01 : A 0 0 = A 1 1 := by
    have h := get h01 0 1
    change F.add (F.add (F.mul (A 0 0) F.one) (F.mul (A 0 1) F.one)) (F.mul (A 0 2) F.zero) =
           F.add (F.add (F.mul F.one (A 0 1)) (F.mul F.one (A 1 1))) (F.mul F.zero (A 2 1)) at h
    rw [a01, f_mul_one, f_mul_one, f_mul_zero, f_add_zero, f_add_zero,
        F.one_mul, F.one_mul, f_zero_mul, F.zero_add, f_add_zero] at h
    exact h
  have d02 : A 0 0 = A 2 2 := by
    have h := get h02 0 2
    change F.add (F.add (F.mul (A 0 0) F.one) (F.mul (A 0 1) F.zero)) (F.mul (A 0 2) F.one) =
           F.add (F.add (F.mul F.one (A 0 2)) (F.mul F.zero (A 1 2))) (F.mul F.one (A 2 2)) at h
    rw [a02, f_mul_one, f_mul_zero, f_mul_one, f_add_zero, f_add_zero,
        F.one_mul, f_zero_mul, F.one_mul, F.zero_add, F.zero_add] at h
    exact h
  have hcube : F.mul (F.mul (A 0 0) (A 0 0)) (A 0 0) = F.one := by
    unfold det3 at hdet
    rw [a01, a02, a10, a12, a20, a21, ← d01, ← d02] at hdet
    simp only [f_mul_zero, f_zero_mul, f_sub_zero, f_add_zero] at hdet
    rw [F.mul_assoc]
    exact hdet
  have hd0 : A 0 0 = F.one := f_cube_eq_one F hcube
  have hd1 : A 1 1 = F.one := d01.symm.trans hd0
  have hd2 : A 2 2 = F.one := d02.symm.trans hd0
  exact mat3_ext hd0 a01 a02 a10 hd1 a12 a20 a21 hd2

private theorem sl2_center_pm_id (F : OrderedFieldData) (M : Mat2 F.K)
    (hdet : det2 F M = F.one)
    (hcomm : ∀ N : Mat2 F.K, det2 F N = F.one → mat2Mul F M N = mat2Mul F N M) :
    M = mat2Id F ∨ M = mat2Neg F (mat2Id F) := by
  have hU : mat2Mul F M ⟨F.one, F.one, F.zero, F.one⟩ = mat2Mul F ⟨F.one, F.one, F.zero, F.one⟩ M :=
    hcomm ⟨F.one, F.one, F.zero, F.one⟩ (by
      unfold det2; rw [F.one_mul, f_mul_zero, f_sub_zero])
  have hL : mat2Mul F M ⟨F.one, F.zero, F.one, F.one⟩ = mat2Mul F ⟨F.one, F.zero, F.one, F.one⟩ M :=
    hcomm ⟨F.one, F.zero, F.one, F.one⟩ (by
      unfold det2; rw [F.one_mul, f_zero_mul, f_sub_zero])
  have hc0 : M.c = F.zero := by
    have h := congrArg Mat2.a hU
    change F.add (F.mul M.a F.one) (F.mul M.b F.zero) =
           F.add (F.mul F.one M.a) (F.mul F.one M.c) at h
    rw [f_mul_one, f_mul_zero, f_add_zero, F.one_mul, F.one_mul] at h
    have h' : F.add M.a F.zero = F.add M.a M.c := by rw [f_add_zero]; exact h
    exact (f_add_left_cancel F h').symm
  have hb0 : M.b = F.zero := by
    have h := congrArg Mat2.d hL
    change F.add (F.mul M.c F.zero) (F.mul M.d F.one) =
           F.add (F.mul F.one M.b) (F.mul F.one M.d) at h
    rw [f_mul_zero, F.zero_add, f_mul_one, F.one_mul, F.one_mul] at h
    have h' : F.add F.zero M.d = F.add M.b M.d := by rw [F.zero_add]; exact h
    exact (f_add_right_cancel F h').symm
  have had : M.a = M.d := by
    have h := congrArg Mat2.b hU
    change F.add (F.mul M.a F.one) (F.mul M.b F.one) =
           F.add (F.mul F.one M.b) (F.mul F.one M.d) at h
    rw [hb0, f_mul_one, f_zero_mul, f_add_zero, f_mul_zero, F.zero_add, F.one_mul] at h
    exact h
  have hsq : F.mul M.a M.a = F.one := by
    unfold det2 at hdet
    rw [hb0, f_zero_mul, f_sub_zero, ← had] at hdet
    exact hdet
  cases f_sq_eq_one F hsq with
  | inl ha1 =>
    left
    cases M
    simp only [] at ha1 hb0 hc0 had
    rw [ha1] at had
    unfold mat2Id
    rw [ha1, hb0, hc0, ← had]
  | inr ha1 =>
    right
    cases M
    simp only [] at ha1 hb0 hc0 had
    rw [ha1] at had
    unfold mat2Neg mat2Id
    rw [ha1, hb0, hc0, ← had, f_neg_zero]

private theorem part6_semisimple_contrast (F : OrderedFieldData) :
    (∀ A : Mat3 F.K, det3 F A = F.one →
      (∀ B : Mat3 F.K, det3 F B = F.one → mat3Mul F A B = mat3Mul F B A) →
      A = mat3Id F) ∧
    (∀ M : Mat2 F.K, det2 F M = F.one →
      (∀ N : Mat2 F.K, det2 F N = F.one → mat2Mul F M N = mat2Mul F N M) →
      M = mat2Id F ∨ M = mat2Neg F (mat2Id F)) ∧
    (let T := mat3Diag F (F.neg F.one) F.one (F.neg F.one)
     det3 F T = F.one ∧
     (∀ u v, mat3Act F T (sl2VecBracket F u v) =
             sl2VecBracket F (mat3Act F T u) (mat3Act F T v)) ∧
     (∀ v, sl2KillingQuad F (mat3Act F T v) = sl2KillingQuad F v) ∧
     (∀ M : Mat2 F.K, det2 F M = F.one →
       ¬ (mat2Mul F M (sl2Basis1 F) = mat2Mul F (mat2Neg F (sl2Basis1 F)) M ∧
          mat2Mul F M (sl2Basis2 F) = mat2Mul F (sl2Basis2 F) M ∧
          mat2Mul F M (sl2Basis3 F) = mat2Mul F (mat2Neg F (sl2Basis3 F)) M))) := by
  refine ⟨sl3_center_trivial F, sl2_center_pm_id F, ?_, ?_, ?_, ?_⟩
  · change F.add (sub F (F.mul (F.neg F.one) (sub F (F.mul F.one (F.neg F.one)) (F.mul F.zero F.zero)))
                        (F.mul F.zero (sub F (F.mul F.zero (F.neg F.one)) (F.mul F.zero F.zero))))
                 (F.mul F.zero (sub F (F.mul F.zero F.zero) (F.mul F.one F.zero))) = F.one
    simp only [f_zero_mul, f_sub_zero, F.one_mul, f_neg_mul_neg, f_add_zero]
  · intro u v
    rw [mat3Act_diag, mat3Act_diag, mat3Act_diag]
    unfold sl2VecBracket
    congr 1
    · simp only [f_neg_mul, F.one_mul, f_mul_neg, f_neg_neg]
      unfold sub
      rw [f_neg_neg, ← f_mul_neg (a := F.add F.one F.one), f_neg_add, f_neg_neg]
    · simp only [F.one_mul, f_neg_mul, f_mul_neg, f_neg_neg]
    · simp only [f_neg_mul, F.one_mul, f_mul_neg]
      unfold sub
      rw [f_neg_neg, ← f_mul_neg, f_neg_add, f_neg_neg]
  · intro v
    rw [mat3Act_diag]
    unfold sl2KillingQuad
    simp only [f_neg_mul, F.one_mul, f_mul_neg, f_neg_neg]
  · intro M hdet ⟨h1, h2, _⟩
    have ha : M.a = F.zero := by
      have h := congrArg Mat2.a h1
      change F.add (F.mul M.a F.one) (F.mul M.b F.zero) =
             F.add (F.mul (F.neg F.one) M.a) (F.mul (F.neg F.zero) M.c) at h
      rw [f_mul_one, f_mul_zero, f_add_zero, f_neg_mul, F.one_mul, f_neg_zero,
          f_zero_mul, f_add_zero] at h
      have hsum : F.add M.a M.a = F.zero := by
        have h' := congrArg (F.add M.a) h
        rw [F.add_neg_cancel] at h'
        exact h'
      have h2a : F.mul (F.add F.one F.one) M.a = F.zero := by
        rw [f_right_distrib, F.one_mul]
        exact hsum
      exact f_mul_left_cancel F (f_two_ne_zero F) (by rw [h2a, f_mul_zero])
    have hd : M.d = F.zero := by
      have h := congrArg Mat2.d h1
      change F.add (F.mul M.c F.zero) (F.mul M.d (F.neg F.one)) =
             F.add (F.mul (F.neg F.zero) M.b) (F.mul (F.neg (F.neg F.one)) M.d) at h
      rw [f_mul_zero, F.zero_add, f_mul_neg, f_mul_one, f_neg_zero, f_zero_mul,
          F.zero_add, f_neg_neg, F.one_mul] at h
      have hsum : F.add M.d M.d = F.zero := by
        have h' := congrArg (F.add M.d) h.symm
        rw [F.add_neg_cancel] at h'
        exact h'
      have h2d : F.mul (F.add F.one F.one) M.d = F.zero := by
        rw [f_right_distrib, F.one_mul]
        exact hsum
      exact f_mul_left_cancel F (f_two_ne_zero F) (by rw [h2d, f_mul_zero])
    have hbc : M.b = M.c := by
      have h := congrArg Mat2.a h2
      change F.add (F.mul M.a F.zero) (F.mul M.b F.one) =
             F.add (F.mul F.zero M.a) (F.mul F.one M.c) at h
      rw [f_mul_zero, F.zero_add, f_mul_one, f_zero_mul, F.zero_add, F.one_mul] at h
      exact h
    unfold det2 at hdet
    rw [ha, f_zero_mul, f_zero_sub, ← hbc] at hdet
    exact f_neg_sq_ne_one F M.b hdet

/-! ### Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_417725.main :=
  ⟨part1_solv_structure,
   part2_chevalley_replica,
   part3_qsqrt2_witness,
   part4_rational_group,
   part5_heisenberg,
   part6_semisimple_contrast⟩
