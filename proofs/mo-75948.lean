import OMAStatements.S_mo_75948

open OMA.S_mo_75948

namespace OMA.P_mo_75948

/-! ### Section 1: First-Principles `CRing` Algebra -/

private theorem cr_add_zero (C : CRing) (a : C.R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private theorem cr_add_right_neg (C : CRing) (a : C.R) : C.add a (C.neg a) = C.zero := by
  rw [C.add_comm, C.add_left_neg]

private theorem cr_add_left_cancel (C : CRing) {a b c : C.R}
    (h : C.add a b = C.add a c) : b = c := by
  have h1 := congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h1
  exact h1

private theorem cr_neg_eq_of_add_eq_zero (C : CRing) {a b : C.R}
    (h : C.add a b = C.zero) : C.neg a = b := by
  apply cr_add_left_cancel C (a := a)
  rw [cr_add_right_neg, h]

private theorem cr_neg_neg (C : CRing) (a : C.R) : C.neg (C.neg a) = a :=
  cr_neg_eq_of_add_eq_zero C (C.add_left_neg a)

private theorem cr_add_left_comm (C : CRing) (a b c : C.R) :
    C.add a (C.add b c) = C.add b (C.add a c) := by
  rw [← C.add_assoc, C.add_comm a b, C.add_assoc]

private theorem cr_add_right_comm (C : CRing) (a b c : C.R) :
    C.add (C.add a b) c = C.add (C.add a c) b := by
  rw [C.add_assoc, C.add_comm b c, ← C.add_assoc]

private theorem cr_neg_add (C : CRing) (a b : C.R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  apply cr_neg_eq_of_add_eq_zero C
  rw [C.add_assoc, cr_add_left_comm C b (C.neg a), ← C.add_assoc,
      cr_add_right_neg, C.zero_add, cr_add_right_neg]

private theorem cr_mul_one (C : CRing) (a : C.R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

private theorem cr_right_distrib (C : CRing) (a b c : C.R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

private theorem cr_mul_zero (C : CRing) (a : C.R) : C.mul a C.zero = C.zero := by
  apply cr_add_left_cancel C (a := C.mul a C.zero)
  rw [← C.left_distrib, C.zero_add, cr_add_zero]

private theorem cr_zero_mul (C : CRing) (a : C.R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, cr_mul_zero]

private theorem cr_mul_neg (C : CRing) (a b : C.R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  symm
  apply cr_neg_eq_of_add_eq_zero C
  rw [← C.left_distrib, cr_add_right_neg, cr_mul_zero]

private theorem cr_neg_mul (C : CRing) (a b : C.R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, cr_mul_neg, C.mul_comm]

private theorem cr_neg_one_mul (C : CRing) (a : C.R) :
    C.mul (C.neg C.one) a = C.neg a := by
  rw [cr_neg_mul, C.one_mul]

private theorem cr_mul_left_comm (C : CRing) (a b c : C.R) :
    C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]

private theorem cr_mul_four_comm (C : CRing) (a b c d : C.R) :
    C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul b d) (C.mul a c) := by
  rw [C.mul_assoc, cr_mul_left_comm C b c d, ← C.mul_assoc, C.mul_comm (C.mul a c)]

private theorem cr_eq_sub_of_add_eq (C : CRing) {a b c : C.R}
    (h : C.add a b = c) : a = crSub C c b := by
  unfold crSub
  rw [← h, C.add_assoc, cr_add_right_neg, cr_add_zero]

private theorem cr_pair_cancel (C : CRing) (x y : C.R) :
    C.add (C.add x (C.neg y)) (C.add (C.neg x) y) = C.zero := by
  rw [C.add_assoc x, cr_add_left_comm C (C.neg y) (C.neg x), ← C.add_assoc x (C.neg x),
      cr_add_right_neg, C.zero_add, C.add_left_neg]

private theorem cr_cancel_quad (C : CRing) (a b c : C.R) :
    C.add (C.add (C.add a b) (C.add (C.neg a) (C.neg c))) (C.add c (C.neg b)) = C.zero := by
  rw [C.add_assoc a b, cr_add_left_comm C b (C.neg a), ← C.add_assoc a (C.neg a),
      cr_add_right_neg, C.zero_add]
  rw [C.add_assoc b (C.neg c), cr_add_left_comm C (C.neg c) c,
      ← C.add_assoc c (C.neg c), cr_add_right_neg, C.zero_add, cr_add_right_neg]

/-! ### Section 2: Elementary Divisibility & Coprimality Helpers -/

private theorem nat_mul_div_cancel_left (l n : Nat) (hl : 1 ≤ l) :
    (l * n) / l = n :=
  Nat.mul_div_right n (by omega)

private theorem nat_not_dvd_one (l : Nat) (hl : 2 ≤ l) : ¬ (l ∣ 1) := by
  intro hd
  rcases hd with ⟨k, hk⟩
  cases k with
  | zero => omega
  | succ k' =>
    have : l * (k' + 1) ≥ l := Nat.le_mul_of_pos_right l (Nat.succ_pos k')
    omega

private theorem nat_coprime_dvd_mul_iff (p l n : Nat) (hcop : Nat.gcd p l = 1) :
    l ∣ p * n ↔ l ∣ n := by
  constructor
  · intro hd
    exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hd
  · intro hd
    rcases hd with ⟨k, hk⟩
    exact ⟨p * k, by rw [hk, ← Nat.mul_assoc, Nat.mul_comm p l, Nat.mul_assoc]⟩

private theorem nat_coprime_dvd_div_iff (p l n : Nat) (hd_p : p ∣ n)
    (hcop : Nat.gcd p l = 1) :
    l ∣ n / p ↔ l ∣ n := by
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hd_p
  constructor
  · intro hd
    rw [← hmul]
    exact (nat_coprime_dvd_mul_iff p l (n / p) hcop).mpr hd
  · intro hd
    rw [← hmul] at hd
    exact (nat_coprime_dvd_mul_iff p l (n / p) hcop).mp hd

private theorem nat_pow_succ_div (l m : Nat) (hl : 1 ≤ l) :
    (l ^ (m + 1)) / l = l ^ m := by
  rw [Nat.pow_succ, Nat.mul_comm (l ^ m) l]
  exact nat_mul_div_cancel_left l (l ^ m) hl

/-! ### Section 3: Part 1 — Hecke & Degeneracy Operator Identities -/

private theorem part1_u_v (C : CRing) (l : Nat) (f : QExp C) (hl : 1 ≤ l) :
    opU C l (opV C l f) = f := by
  funext n
  unfold opU opV
  have hd : l ∣ l * n := ⟨n, rfl⟩
  rw [if_pos hd, nat_mul_div_cancel_left l n hl]

private theorem part1_t_v_comm (C : CRing) (p l : Nat) (cp : C.R) (f : QExp C)
    (_hp : 1 ≤ p) (_hl : 1 ≤ l) (hcop : Nat.gcd p l = 1) :
    opT C p cp (opV C l f) = opV C l (opT C p cp f) := by
  funext n
  unfold opT qAdd qSmul opU opV
  dsimp only
  by_cases hln : l ∣ n
  · have hlp : l ∣ p * n := (nat_coprime_dvd_mul_iff p l n hcop).mpr hln
    rw [if_pos hln, if_pos hlp]
    have hdiv1 : (p * n) / l = p * (n / l) := Nat.mul_div_assoc p hln
    rw [hdiv1]
    by_cases hpn : p ∣ n
    · have hp_div : p ∣ n / l := (nat_coprime_dvd_div_iff l p n hln (Nat.gcd_comm p l ▸ hcop)).mpr hpn
      have hl_div : l ∣ n / p := (nat_coprime_dvd_div_iff p l n hpn hcop).mpr hln
      rw [if_pos hpn, if_pos hl_div, if_pos hp_div]
      have hdiv2 : (n / p) / l = (n / l) / p := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
      rw [hdiv2]
    · have hnp_div : ¬ (p ∣ n / l) := by
        intro h
        exact hpn ((nat_coprime_dvd_div_iff l p n hln (Nat.gcd_comm p l ▸ hcop)).mp h)
      rw [if_neg hpn, if_neg hnp_div]
  · have hnlp : ¬ (l ∣ p * n) := by
      intro h
      exact hln ((nat_coprime_dvd_mul_iff p l n hcop).mp h)
    rw [if_neg hln, if_neg hnlp]
    by_cases hpn : p ∣ n
    · have hnl_div : ¬ (l ∣ n / p) := by
        intro h
        exact hln ((nat_coprime_dvd_div_iff p l n hpn hcop).mp h)
      rw [if_pos hpn, if_neg hnl_div, cr_mul_zero, C.zero_add]
    · rw [if_neg hpn, cr_mul_zero, C.zero_add]

/-! ### Section 4: Part 2 — Oldform Space `V_f = span{f, V_l f}` -/

private theorem opU_add (C : CRing) (l : Nat) (f g : QExp C) :
    opU C l (qAdd C f g) = qAdd C (opU C l f) (opU C l g) := by
  funext n; rfl

private theorem opU_smul (C : CRing) (l : Nat) (c : C.R) (f : QExp C) :
    opU C l (qSmul C c f) = qSmul C c (opU C l f) := by
  funext n; rfl

private theorem opV_add (C : CRing) (l : Nat) (f g : QExp C) :
    opV C l (qAdd C f g) = qAdd C (opV C l f) (opV C l g) := by
  funext n
  unfold opV qAdd
  dsimp only
  by_cases h : l ∣ n
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, C.zero_add]

private theorem opV_smul (C : CRing) (l : Nat) (c : C.R) (f : QExp C) :
    opV C l (qSmul C c f) = qSmul C c (opV C l f) := by
  funext n
  unfold opV qSmul
  dsimp only
  by_cases h : l ∣ n
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, cr_mul_zero]

private theorem opT_add (C : CRing) (p : Nat) (cp : C.R) (f g : QExp C) :
    opT C p cp (qAdd C f g) = qAdd C (opT C p cp f) (opT C p cp g) := by
  unfold opT
  rw [opU_add, opV_add]
  funext n
  unfold qAdd qSmul
  dsimp only
  rw [C.left_distrib, C.add_assoc, cr_add_left_comm C (opU C p g n), ← C.add_assoc]

private theorem opT_smul (C : CRing) (p : Nat) (cp c : C.R) (f : QExp C) :
    opT C p cp (qSmul C c f) = qSmul C c (opT C p cp f) := by
  unfold opT
  rw [opU_smul, opV_smul]
  funext n
  unfold qAdd qSmul
  dsimp only
  rw [C.left_distrib, cr_mul_left_comm C cp c]

private theorem opU_of_eigen (C : CRing) (l : Nat) (al cl : C.R) (f : QExp C)
    (heig : opT C l cl f = qSmul C al f) :
    opU C l f = oldformComb C l f al (C.neg cl) := by
  funext n
  have hn := congrFun heig n
  unfold opT qAdd qSmul at hn
  unfold oldformComb qAdd qSmul
  have hsub := cr_eq_sub_of_add_eq C hn
  unfold crSub at hsub
  rw [hsub, cr_neg_mul]

private theorem oldformComb_linear (C : CRing) (l : Nat) (f : QExp C)
    (a1 a2 b1 b2 : C.R) :
    qAdd C (oldformComb C l f a1 a2) (oldformComb C l f b1 b2) =
      oldformComb C l f (C.add a1 b1) (C.add a2 b2) := by
  funext n
  unfold oldformComb qAdd qSmul
  rw [cr_right_distrib, cr_right_distrib, C.add_assoc,
      cr_add_left_comm C (C.mul a2 (opV C l f n)) (C.mul b1 (f n)), ← C.add_assoc]

private theorem oldformComb_smul (C : CRing) (l : Nat) (f : QExp C)
    (s c1 c2 : C.R) :
    qSmul C s (oldformComb C l f c1 c2) =
      oldformComb C l f (C.mul s c1) (C.mul s c2) := by
  funext n
  unfold oldformComb qAdd qSmul
  dsimp only
  rw [C.left_distrib, ← C.mul_assoc, ← C.mul_assoc]

private theorem part2_oldform (C : CRing) (l : Nat) (al cl : C.R) (f : QExp C)
    (hl : 2 ≤ l) (hf1 : f 1 = C.one) (heig : opT C l cl f = qSmul C al f) :
    (∀ c1 c2, oldformComb C l f c1 c2 = qZero C → c1 = C.zero ∧ c2 = C.zero) ∧
    (∀ (p : Nat) (ap cp : C.R),
      1 ≤ p → Nat.gcd p l = 1 → opT C p cp f = qSmul C ap f →
      ∀ c1 c2, opT C p cp (oldformComb C l f c1 c2) =
        qSmul C ap (oldformComb C l f c1 c2)) ∧
    (∀ c1 c2,
      let w := matVec C (heckeMat C al cl) (c1, c2)
      opU C l (oldformComb C l f c1 c2) = oldformComb C l f w.1 w.2) ∧
    (∀ c1 c2,
      let g := oldformComb C l f c1 c2
      qAdd C (qAdd C (opU C l (opU C l g)) (qSmul C (C.neg al) (opU C l g)))
             (qSmul C cl g) = qZero C) := by
  have hl1 : 1 ≤ l := by omega
  have hU_comb : ∀ c1 c2,
      let w := matVec C (heckeMat C al cl) (c1, c2)
      opU C l (oldformComb C l f c1 c2) = oldformComb C l f w.1 w.2 := by
    intro c1 c2
    unfold oldformComb
    rw [opU_add, opU_smul, opU_smul, opU_of_eigen C l al cl f heig, part1_u_v C l f hl1]
    funext n
    unfold oldformComb qAdd qSmul matVec heckeMat
    dsimp only
    rw [C.left_distrib, cr_right_distrib, C.one_mul, cr_zero_mul, cr_add_zero]
    rw [← C.mul_assoc, ← C.mul_assoc, C.mul_comm al c1, C.mul_comm (C.neg cl) c1]
    rw [C.add_assoc, C.add_comm (C.mul (C.mul c1 (C.neg cl)) (opV C l f n)), ← C.add_assoc]
  refine ⟨?_, ?_, hU_comb, ?_⟩
  · intro c1 c2 hzero
    have h1 := congrFun hzero 1
    unfold oldformComb qAdd qSmul opV qZero at h1
    rw [if_neg (nat_not_dvd_one l hl), hf1, cr_mul_one, cr_mul_zero, cr_add_zero] at h1
    have hl_eq := congrFun hzero l
    unfold oldformComb qAdd qSmul opV qZero at hl_eq
    have hd_ll : l ∣ l := ⟨1, (Nat.mul_one l).symm⟩
    have hdiv_ll : l / l = 1 := Nat.div_self (by omega)
    rw [h1, cr_zero_mul, C.zero_add, if_pos hd_ll, hdiv_ll, hf1, cr_mul_one] at hl_eq
    exact ⟨h1, hl_eq⟩
  · intro p ap cp hp hcop hTp c1 c2
    unfold oldformComb
    rw [opT_add, opT_smul, opT_smul, hTp, part1_t_v_comm C p l cp f hp hl1 hcop, hTp, opV_smul]
    funext n
    unfold qAdd qSmul
    dsimp only
    rw [C.left_distrib, ← C.mul_assoc, ← C.mul_assoc, ← C.mul_assoc, ← C.mul_assoc]
    rw [C.mul_comm c1 ap, C.mul_comm c2 ap]
  · intro c1 c2
    dsimp only
    rw [hU_comb c1 c2, hU_comb, oldformComb_smul, oldformComb_smul,
        oldformComb_linear, oldformComb_linear]
    have hfst : C.add (C.add (matVec C (heckeMat C al cl) (matVec C (heckeMat C al cl) (c1, c2))).1
                             (C.mul (C.neg al) (matVec C (heckeMat C al cl) (c1, c2)).1))
                      (C.mul cl c1) = C.zero := by
      unfold matVec heckeMat
      dsimp only
      rw [C.one_mul, cr_zero_mul, cr_add_zero, C.one_mul, cr_neg_mul, cr_neg_mul]
      rw [C.add_assoc]
      exact cr_pair_cancel C (C.mul al (C.add (C.mul al c1) c2)) (C.mul cl c1)
    have hsnd : C.add (C.add (matVec C (heckeMat C al cl) (matVec C (heckeMat C al cl) (c1, c2))).2
                             (C.mul (C.neg al) (matVec C (heckeMat C al cl) (c1, c2)).2))
                      (C.mul cl c2) = C.zero := by
      unfold matVec heckeMat
      dsimp only
      rw [C.one_mul, cr_zero_mul, cr_add_zero, cr_zero_mul, cr_add_zero]
      rw [C.left_distrib, cr_neg_mul, cr_neg_mul, cr_neg_mul, cr_neg_mul, cr_mul_neg, cr_neg_neg]
      rw [cr_mul_left_comm C cl al c1, C.add_assoc, ← cr_neg_add, C.add_left_neg]
    rw [hfst, hsnd]
    funext n
    unfold oldformComb qAdd qSmul qZero
    rw [cr_zero_mul, cr_zero_mul, C.zero_add]

/-! ### Section 5: Part 3 — `l`-Stabilizations -/

private theorem part3_stabilizations_one (C : CRing) (l : Nat) (al cl alpha beta : C.R)
    (f : QExp C) (hl : 1 ≤ l) (heig : opT C l cl f = qSmul C al f)
    (hsum : C.add alpha beta = al) (hprod : C.mul alpha beta = cl) :
    opU C l (oldformComb C l f C.one (C.neg beta)) =
      qSmul C alpha (oldformComb C l f C.one (C.neg beta)) := by
  unfold oldformComb
  rw [opU_add, opU_smul, opU_smul, opU_of_eigen C l al cl f heig, part1_u_v C l f hl]
  funext n
  unfold oldformComb qAdd qSmul
  dsimp only
  rw [C.one_mul, C.one_mul, C.left_distrib]
  rw [← hsum, ← hprod, cr_right_distrib, cr_neg_mul]
  rw [C.add_assoc (C.mul alpha (f n)), C.add_assoc (C.mul alpha (f n))]
  rw [cr_neg_mul C beta (f n), C.add_assoc (C.mul beta (f n)), C.add_comm (C.neg (C.mul (C.mul alpha beta) (opV C l f n))),
      ← C.add_assoc (C.mul beta (f n)), cr_add_right_neg, C.zero_add]
  rw [cr_neg_mul C beta (opV C l f n), cr_mul_neg, ← C.mul_assoc]

private theorem part3_stabilizations (C : CRing) (l : Nat) (al cl alpha beta : C.R)
    (f : QExp C) (hl : 1 ≤ l) (heig : opT C l cl f = qSmul C al f)
    (hsum : C.add alpha beta = al) (hprod : C.mul alpha beta = cl) :
    opU C l (oldformComb C l f C.one (C.neg beta)) =
      qSmul C alpha (oldformComb C l f C.one (C.neg beta)) ∧
    opU C l (oldformComb C l f C.one (C.neg alpha)) =
      qSmul C beta (oldformComb C l f C.one (C.neg alpha)) :=
  ⟨part3_stabilizations_one C l al cl alpha beta f hl heig hsum hprod,
   part3_stabilizations_one C l al cl beta alpha f hl heig
     (by rw [C.add_comm, hsum]) (by rw [C.mul_comm, hprod])⟩

/-! ### Section 6: Part 4 — Hecke Recurrence & Local Euler Factor in `R[[T]]` -/

private theorem fpsMul_go_zero (C : CRing) (f g : QExp C) (n k : Nat)
    (hzero : ∀ j, j ≤ k → g (n - j) = C.zero) :
    fpsMul.go C f g n k = C.zero := by
  induction k with
  | zero =>
    unfold fpsMul.go
    have h0 := hzero 0 (Nat.le_refl 0)
    rw [Nat.sub_zero] at h0
    rw [h0, cr_mul_zero]
  | succ k ih =>
    unfold fpsMul.go
    rw [ih (fun j hj => hzero j (Nat.le_trans hj (Nat.le_succ k)))]
    rw [hzero (k + 1) (Nat.le_refl (k + 1)), cr_mul_zero, C.zero_add]

private theorem part4_euler_factor (C : CRing) (l : Nat) (al cl : C.R) (f : QExp C)
    (hl : 2 ≤ l) (hf1 : f 1 = C.one) (heig : opT C l cl f = qSmul C al f) :
    f (l ^ 0) = C.one ∧
    f (l ^ 1) = al ∧
    (∀ m : Nat, f (l ^ (m + 2)) = crSub C (C.mul al (f (l ^ (m + 1)))) (C.mul cl (f (l ^ m)))) ∧
    fpsMul C (localLSeries C l f) (eulerFactor C al cl) = fpsOne C := by
  have hl1 : 1 ≤ l := by omega
  have h0 : f (l ^ 0) = C.one := by simpa [Nat.pow_zero] using hf1
  have h1 : f (l ^ 1) = al := by
    have hn := congrFun heig 1
    unfold opT qAdd qSmul opU opV at hn
    rw [Nat.mul_one, if_neg (nat_not_dvd_one l hl), cr_mul_zero, cr_add_zero, hf1, cr_mul_one] at hn
    simpa [Nat.pow_one] using hn
  have hrec : ∀ m : Nat,
      f (l ^ (m + 2)) = crSub C (C.mul al (f (l ^ (m + 1)))) (C.mul cl (f (l ^ m))) := by
    intro m
    have hn := congrFun heig (l ^ (m + 1))
    unfold opT qAdd qSmul opU opV at hn
    have hmul : l * l ^ (m + 1) = l ^ (m + 2) := by
      rw [Nat.pow_succ l (m + 1), Nat.mul_comm]
    have hd : l ∣ l ^ (m + 1) := ⟨l ^ m, by rw [Nat.pow_succ l m, Nat.mul_comm]⟩
    have hdiv : (l ^ (m + 1)) / l = l ^ m := nat_pow_succ_div l m hl1
    rw [hmul, if_pos hd, hdiv] at hn
    exact cr_eq_sub_of_add_eq C hn
  refine ⟨h0, h1, hrec, ?_⟩
  funext n
  unfold fpsMul fpsOne
  cases n with
  | zero =>
    unfold fpsMul.go localLSeries eulerFactor
    dsimp only
    rw [if_pos rfl, h0, C.one_mul]
  | succ n1 =>
    cases n1 with
    | zero =>
      rw [if_neg (by omega)]
      unfold fpsMul.go
      unfold fpsMul.go
      unfold localLSeries eulerFactor
      have hsub0 : 0 + 1 - (0 + 1) = 0 := rfl
      rw [hsub0]
      dsimp only
      rw [h0, h1, C.one_mul, cr_mul_one, C.add_left_neg]
    | succ m =>
      rw [if_neg (by omega)]
      unfold fpsMul.go
      unfold fpsMul.go
      have hsub2 : m + 2 - (m + 2) = 0 := Nat.sub_self (m + 2)
      have hsub1 : m + 2 - (m + 1) = 1 := by omega
      rw [hsub2, hsub1]
      have hprefix : fpsMul.go C (localLSeries C l f) (eulerFactor C al cl) (m + 2) m =
          C.mul (f (l ^ m)) cl := by
        cases m with
        | zero =>
          unfold fpsMul.go localLSeries eulerFactor
          rfl
        | succ m' =>
          unfold fpsMul.go
          have hpref0 : fpsMul.go C (localLSeries C l f) (eulerFactor C al cl) (m' + 3) m' = C.zero := by
            apply fpsMul_go_zero
            intro j hj
            have hge3 : 3 ≤ m' + 3 - j := by omega
            cases hval : m' + 3 - j with
            | zero => omega
            | succ a =>
              cases a with
              | zero => omega
              | succ b =>
                cases b with
                | zero => omega
                | succ c => rfl
          rw [hpref0, C.zero_add]
          have hsub_m : m' + 3 - (m' + 1) = 2 := by omega
          rw [hsub_m]
          rfl
      rw [hprefix]
      unfold localLSeries eulerFactor
      dsimp only
      rw [hrec m, cr_mul_one, cr_mul_neg, C.mul_comm (f (l ^ (m + 1))) al, C.mul_comm (f (l ^ m)) cl]
      unfold crSub
      rw [C.add_assoc, C.add_comm (C.neg (C.mul al (f (l ^ (m + 1))))),
          ← C.add_assoc (C.mul cl (f (l ^ m))), C.add_assoc (C.mul cl (f (l ^ m)))]
      rw [C.add_comm (C.mul al (f (l ^ (m + 1)))), C.add_assoc (C.neg (C.mul cl (f (l ^ m)))),
          cr_add_right_neg, cr_add_zero, cr_add_right_neg]

/-! ### Section 7: Part 5 — `Mat2` Algebra, Cayley-Hamilton & Eichler-Shimura -/

private theorem mat_ext (C : CRing) {A B : Mat2 C}
    (h11 : A.m11 = B.m11) (h12 : A.m12 = B.m12)
    (h21 : A.m21 = B.m21) (h22 : A.m22 = B.m22) : A = B := by
  cases A; cases B
  dsimp only at h11 h12 h21 h22
  rw [h11, h12, h21, h22]

private theorem charPoly_eq (C : CRing) (A : Mat2 C) (X : C.R) :
    charPoly C A X = C.add (crSub C (C.mul X X) (C.mul (matTr C A) X)) (matDet C A) := by
  unfold charPoly matDet matAdd matSmul matOne matTr crSub
  dsimp only
  rw [cr_mul_one, cr_mul_zero, C.zero_add, C.zero_add, cr_neg_one_mul, cr_neg_one_mul,
      cr_neg_one_mul, cr_neg_one_mul]
  rw [C.left_distrib, cr_right_distrib, cr_right_distrib]
  rw [cr_neg_mul, cr_mul_neg, cr_neg_mul, cr_mul_neg, cr_neg_neg, cr_neg_mul, cr_mul_neg, cr_neg_neg]
  rw [cr_right_distrib, cr_neg_add]
  rw [C.mul_comm X A.m22]
  rw [C.add_assoc (C.mul X X), C.add_assoc (C.mul X X),
      cr_add_left_comm C (C.neg (C.mul A.m11 X)) (C.neg (C.mul A.m22 X))]
  rw [cr_add_left_comm C (C.neg (C.mul A.m22 X)) (C.neg (C.mul A.m11 X))]
  rw [← C.add_assoc (C.neg (C.mul A.m11 X)), ← C.add_assoc (C.mul X X), C.add_assoc,
      C.add_assoc (C.add (C.neg (C.mul A.m11 X)) (C.neg (C.mul A.m22 X))), ← C.add_assoc (C.mul X X)]

private theorem recipCharPoly_eq (C : CRing) (A : Mat2 C) (T : C.R) :
    recipCharPoly C A T =
      C.add (crSub C C.one (C.mul (matTr C A) T)) (C.mul (matDet C A) (C.mul T T)) := by
  unfold recipCharPoly matDet matAdd matSmul matOne matTr crSub
  dsimp only
  rw [C.zero_add, C.zero_add, cr_neg_mul, cr_neg_mul, cr_neg_mul, cr_neg_mul]
  rw [C.left_distrib, cr_right_distrib, cr_right_distrib, C.one_mul, cr_mul_one, C.one_mul]
  rw [cr_neg_mul, cr_mul_neg, cr_neg_neg, cr_neg_mul, cr_mul_neg, cr_neg_neg]
  rw [cr_right_distrib, cr_right_distrib, cr_neg_add, cr_neg_mul]
  rw [cr_mul_four_comm C T A.m11 T A.m22, cr_mul_four_comm C T A.m12 T A.m21]
  rw [C.mul_comm T A.m11, C.mul_comm T A.m22]
  rw [C.add_assoc C.one, C.add_assoc C.one,
      ← C.add_assoc (C.neg (C.mul A.m11 T)),
      C.add_assoc (C.add (C.neg (C.mul A.m11 T)) (C.neg (C.mul A.m22 T))),
      ← C.add_assoc C.one]

private theorem mat_mul_add_right (C : CRing) (A B D : Mat2 C) :
    matMul C A (matAdd C B D) = matAdd C (matMul C A B) (matMul C A D) := by
  apply mat_ext C <;>
  · unfold matMul matAdd
    dsimp only
    rw [C.left_distrib, C.left_distrib, C.add_assoc]
    first | rw [cr_add_left_comm C (C.mul _ D.m11) _] | rw [cr_add_left_comm C (C.mul _ D.m12) _]
    rw [← C.add_assoc]

private theorem mat_mul_smul_one (C : CRing) (A : Mat2 C) (c : C.R) :
    matMul C A (matSmul C c (matOne C)) = matSmul C c A := by
  apply mat_ext C <;>
  · unfold matMul matSmul matOne
    dsimp only
    rw [cr_mul_one, cr_mul_zero, cr_mul_zero]
    first | rw [cr_add_zero] | rw [C.zero_add]
    rw [C.mul_comm]

private theorem mat_mul_one_left (C : CRing) (A : Mat2 C) :
    matMul C (matOne C) A = A := by
  apply mat_ext C <;>
  · unfold matMul matOne
    dsimp only
    rw [C.one_mul, cr_zero_mul]
    first | rw [cr_add_zero] | rw [C.zero_add]

private theorem mat_mul_assoc (C : CRing) (A B D : Mat2 C) :
    matMul C (matMul C A B) D = matMul C A (matMul C B D) := by
  apply mat_ext C <;>
  · unfold matMul
    dsimp only
    rw [cr_right_distrib, cr_right_distrib, C.left_distrib, C.left_distrib]
    rw [C.mul_assoc, C.mul_assoc, C.mul_assoc, C.mul_assoc]
    rw [C.add_assoc, cr_add_left_comm C (C.mul _ (C.mul B.m21 _)), ← C.add_assoc]

private theorem mat_smul_mul_left (C : CRing) (c : C.R) (A B : Mat2 C) :
    matMul C (matSmul C c A) B = matSmul C c (matMul C A B) := by
  apply mat_ext C <;>
  · unfold matMul matSmul
    dsimp only
    rw [C.left_distrib, C.mul_assoc, C.mul_assoc]

private theorem mat_adj_mul (C : CRing) (P : Mat2 C) :
    matMul C (matAdj C P) P = matSmul C (matDet C P) (matOne C) := by
  apply mat_ext C
  · unfold matMul matAdj matSmul matOne matDet crSub
    dsimp only
    rw [cr_mul_one, cr_neg_mul, C.mul_comm P.m22 P.m11]
  · unfold matMul matAdj matSmul matOne
    dsimp only
    rw [cr_mul_zero, cr_neg_mul, C.mul_comm P.m22 P.m12, cr_add_right_neg]
  · unfold matMul matAdj matSmul matOne
    dsimp only
    rw [cr_mul_zero, cr_neg_mul, C.mul_comm P.m11 P.m21, C.add_left_neg]
  · unfold matMul matAdj matSmul matOne matDet crSub
    dsimp only
    rw [cr_mul_one, cr_neg_mul, C.add_comm, C.mul_comm P.m21 P.m12]

private theorem cayley_hamilton_2x2 (C : CRing) (Phi : Mat2 C) :
    matAdd C (matAdd C (matMul C Phi Phi) (matSmul C (C.neg (matTr C Phi)) Phi))
             (matSmul C (matDet C Phi) (matOne C)) = matZero C := by
  apply mat_ext C
  · unfold matAdd matMul matSmul matTr matDet matOne matZero crSub
    dsimp only
    rw [cr_mul_one, cr_neg_add, cr_right_distrib, cr_neg_mul, cr_neg_mul, C.mul_comm Phi.m22 Phi.m11]
    exact cr_cancel_quad C (C.mul Phi.m11 Phi.m11) (C.mul Phi.m12 Phi.m21) (C.mul Phi.m11 Phi.m22)
  · unfold matAdd matMul matSmul matTr matDet matOne matZero
    dsimp only
    rw [cr_mul_zero, cr_add_zero, cr_neg_add, cr_right_distrib, cr_neg_mul, cr_neg_mul,
        C.mul_comm Phi.m22 Phi.m12]
    rw [← cr_neg_add, cr_add_right_neg]
  · unfold matAdd matMul matSmul matTr matDet matOne matZero
    dsimp only
    rw [cr_mul_zero, cr_add_zero, cr_neg_add, cr_right_distrib, cr_neg_mul, cr_neg_mul,
        C.mul_comm Phi.m11 Phi.m21, C.add_comm (C.mul Phi.m21 Phi.m11)]
    rw [C.add_comm (C.neg (C.mul Phi.m21 Phi.m11)), ← cr_neg_add, cr_add_right_neg]
  · unfold matAdd matMul matSmul matTr matDet matOne matZero crSub
    dsimp only
    rw [cr_mul_one, cr_neg_add, cr_right_distrib, cr_neg_mul, cr_neg_mul, C.mul_comm Phi.m21 Phi.m12]
    rw [C.add_comm (C.mul Phi.m12 Phi.m21) (C.mul Phi.m22 Phi.m22),
        C.add_comm (C.neg (C.mul Phi.m11 Phi.m22)) (C.neg (C.mul Phi.m22 Phi.m22))]
    exact cr_cancel_quad C (C.mul Phi.m22 Phi.m22) (C.mul Phi.m12 Phi.m21) (C.mul Phi.m11 Phi.m22)

private theorem part5_eichler_shimura (C : CRing) (al cl : C.R) :
    let M := heckeMat C al cl
    matTr C M = al ∧
    matDet C M = cl ∧
    (∀ X : C.R, charPoly C M X = C.add (crSub C (C.mul X X) (C.mul al X)) cl) ∧
    (∀ T : C.R, recipCharPoly C M T = C.add (crSub C C.one (C.mul al T)) (C.mul cl (C.mul T T))) ∧
    (∀ Phi Psi : Mat2 C,
      matAdd C Phi Psi = matSmul C al (matOne C) →
      matMul C Phi Psi = matSmul C cl (matOne C) →
      matAdd C (matAdd C (matMul C Phi Phi) (matSmul C (C.neg al) Phi))
               (matSmul C cl (matOne C)) = matZero C) ∧
    (∀ Phi : Mat2 C,
      matTr C Phi = al → matDet C Phi = cl →
      (∀ X : C.R, charPoly C Phi X = charPoly C M X) ∧
      (∀ T : C.R, recipCharPoly C Phi T = recipCharPoly C M T) ∧
      (∀ v : C.R × C.R,
        let P := cyclicMat C Phi v
        matMul C Phi P = matMul C P M ∧
        ∀ invDet : C.R, C.mul invDet (matDet C P) = C.one →
          matMul C (matMul C (matSmul C invDet (matAdj C P)) Phi) P = M)) := by
  let M := heckeMat C al cl
  have htrM : matTr C M = al := by
    unfold M matTr heckeMat; exact cr_add_zero C al
  have hdetM : matDet C M = cl := by
    unfold M matDet heckeMat crSub
    rw [cr_mul_zero, C.one_mul, cr_neg_neg, C.zero_add]
  have hcharM : ∀ X, charPoly C M X = C.add (crSub C (C.mul X X) (C.mul al X)) cl := by
    intro X
    rw [charPoly_eq, htrM, hdetM]
  have hrecipM : ∀ T, recipCharPoly C M T = C.add (crSub C C.one (C.mul al T)) (C.mul cl (C.mul T T)) := by
    intro T
    rw [recipCharPoly_eq, htrM, hdetM]
  refine ⟨htrM, hdetM, hcharM, hrecipM, ?_, ?_⟩
  · intro Phi Psi hsum hprod
    have hmul := congrArg (matMul C Phi) hsum
    rw [mat_mul_add_right, hprod, mat_mul_smul_one] at hmul
    apply mat_ext C
    · have h1 := congrArg Mat2.m11 hmul
      unfold matAdd matSmul at h1
      unfold matAdd matSmul matZero
      dsimp only at h1 ⊢
      rw [cr_add_right_comm C, h1, cr_neg_mul, cr_add_right_neg]
    · have h1 := congrArg Mat2.m12 hmul
      unfold matAdd matSmul at h1
      unfold matAdd matSmul matZero
      dsimp only at h1 ⊢
      rw [cr_add_right_comm C, h1, cr_neg_mul, cr_add_right_neg]
    · have h1 := congrArg Mat2.m21 hmul
      unfold matAdd matSmul at h1
      unfold matAdd matSmul matZero
      dsimp only at h1 ⊢
      rw [cr_add_right_comm C, h1, cr_neg_mul, cr_add_right_neg]
    · have h1 := congrArg Mat2.m22 hmul
      unfold matAdd matSmul at h1
      unfold matAdd matSmul matZero
      dsimp only at h1 ⊢
      rw [cr_add_right_comm C, h1, cr_neg_mul, cr_add_right_neg]
  · intro Phi htr hdet
    refine ⟨?_, ?_, ?_⟩
    · intro X; rw [charPoly_eq, htr, hdet, hcharM]
    · intro T; rw [recipCharPoly_eq, htr, hdet, hrecipM]
    · intro v
      let P := cyclicMat C Phi v
      have hinter : matMul C Phi P = matMul C P M := by
        have hch := cayley_hamilton_2x2 C Phi
        rw [htr, hdet] at hch
        have hch11 := congrArg Mat2.m11 hch
        have hch12 := congrArg Mat2.m12 hch
        have hch21 := congrArg Mat2.m21 hch
        have hch22 := congrArg Mat2.m22 hch
        unfold matAdd matMul matSmul matOne matZero at hch11 hch12 hch21 hch22
        dsimp only at hch11 hch12 hch21 hch22
        rw [cr_mul_one, cr_neg_mul] at hch11 hch22
        rw [cr_mul_zero, cr_add_zero, cr_neg_mul] at hch12 hch21
        have hrow1 : C.add (C.mul (C.add (C.mul Phi.m11 Phi.m11) (C.mul Phi.m12 Phi.m21)) v.1)
                           (C.mul (C.add (C.mul Phi.m11 Phi.m12) (C.mul Phi.m12 Phi.m22)) v.2) =
            C.add (C.mul al (C.add (C.mul Phi.m11 v.1) (C.mul Phi.m12 v.2)))
                  (C.mul (C.neg cl) v.1) := by
          have heq1 : C.add (C.mul Phi.m11 Phi.m11) (C.mul Phi.m12 Phi.m21) =
              C.add (C.mul al Phi.m11) (C.neg cl) := by
            have h1 := cr_eq_sub_of_add_eq C hch11
            have h2 := cr_eq_sub_of_add_eq C h1
            unfold crSub at h2
            rw [C.zero_add, cr_neg_neg, C.add_comm (C.neg cl) (C.mul al Phi.m11)] at h2
            exact h2
          have heq2 : C.add (C.mul Phi.m11 Phi.m12) (C.mul Phi.m12 Phi.m22) =
              C.mul al Phi.m12 := by
            have h1 := cr_eq_sub_of_add_eq C hch12
            unfold crSub at h1
            rw [C.zero_add, cr_neg_neg] at h1
            exact h1
          rw [heq1, heq2, cr_right_distrib, C.left_distrib, C.mul_assoc, C.mul_assoc,
              C.add_assoc, C.add_comm (C.mul (C.neg cl) v.1), ← C.add_assoc]
        have hrow2 : C.add (C.mul (C.add (C.mul Phi.m21 Phi.m11) (C.mul Phi.m22 Phi.m21)) v.1)
                           (C.mul (C.add (C.mul Phi.m21 Phi.m12) (C.mul Phi.m22 Phi.m22)) v.2) =
            C.add (C.mul al (C.add (C.mul Phi.m21 v.1) (C.mul Phi.m22 v.2)))
                  (C.mul (C.neg cl) v.2) := by
          have heq1 : C.add (C.mul Phi.m21 Phi.m11) (C.mul Phi.m22 Phi.m21) =
              C.mul al Phi.m21 := by
            have h1 := cr_eq_sub_of_add_eq C hch21
            unfold crSub at h1
            rw [C.zero_add, cr_neg_neg] at h1
            exact h1
          have heq2 : C.add (C.mul Phi.m21 Phi.m12) (C.mul Phi.m22 Phi.m22) =
              C.add (C.mul al Phi.m22) (C.neg cl) := by
            have h1 := cr_eq_sub_of_add_eq C hch22
            have h2 := cr_eq_sub_of_add_eq C h1
            unfold crSub at h2
            rw [C.zero_add, cr_neg_neg, C.add_comm (C.neg cl) (C.mul al Phi.m22)] at h2
            exact h2
          rw [heq1, heq2, cr_right_distrib, C.left_distrib, C.mul_assoc, C.mul_assoc,
              ← C.add_assoc]
        apply mat_ext C
        · unfold P M cyclicMat matMul matVec heckeMat
          dsimp only
          rw [C.left_distrib, C.left_distrib, ← C.mul_assoc, ← C.mul_assoc, ← C.mul_assoc, ← C.mul_assoc]
          rw [C.add_assoc, cr_add_left_comm C (C.mul (C.mul Phi.m11 Phi.m12) v.2) (C.mul (C.mul Phi.m12 Phi.m21) v.1),
              ← C.add_assoc, ← cr_right_distrib, ← cr_right_distrib, hrow1, C.mul_comm _ al, C.mul_comm v.1]
        · unfold P M cyclicMat matMul matVec heckeMat
          dsimp only
          rw [cr_mul_one, cr_mul_zero, cr_add_zero]
        · unfold P M cyclicMat matMul matVec heckeMat
          dsimp only
          rw [C.left_distrib, C.left_distrib, ← C.mul_assoc, ← C.mul_assoc, ← C.mul_assoc, ← C.mul_assoc]
          rw [C.add_assoc, cr_add_left_comm C (C.mul (C.mul Phi.m21 Phi.m12) v.2) (C.mul (C.mul Phi.m22 Phi.m21) v.1),
              ← C.add_assoc, ← cr_right_distrib, ← cr_right_distrib, hrow2, C.mul_comm _ al, C.mul_comm v.2]
        · unfold P M cyclicMat matMul matVec heckeMat
          dsimp only
          rw [cr_mul_one, cr_mul_zero, cr_add_zero]
      refine ⟨hinter, ?_⟩
      intro invDet hinv
      rw [mat_mul_assoc, hinter, ← mat_mul_assoc, mat_smul_mul_left, mat_adj_mul,
          mat_smul_mul_left, mat_smul_mul_left, mat_mul_one_left]
      apply mat_ext C <;>
      · unfold matSmul
        dsimp only
        rw [← C.mul_assoc, hinv, C.one_mul]

end OMA.P_mo_75948

theorem OMA.solution : type_of% @OMA.S_mo_75948.main :=
  fun C =>
    ⟨OMA.P_mo_75948.part1_u_v C,
     OMA.P_mo_75948.part1_t_v_comm C,
     OMA.P_mo_75948.part2_oldform C,
     OMA.P_mo_75948.part3_stabilizations C,
     OMA.P_mo_75948.part4_euler_factor C,
     OMA.P_mo_75948.part5_eichler_shimura C⟩
