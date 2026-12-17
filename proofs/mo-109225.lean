import OMAStatements.S_mo_109225

namespace OMA.S_mo_109225

/-! ## Section 1: Derived laws for `CRing` -/

private theorem ring_add_zero (R : CRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_right_neg (R : CRing) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_add_left_cancel (R : CRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_neg_eq_of_add_eq_zero (R : CRing) {a b : R.Carrier}
    (h : R.add a b = R.zero) : R.neg a = b := by
  apply ring_add_left_cancel R (a := a)
  rw [ring_add_right_neg, h]

private theorem ring_neg_zero (R : CRing) : R.neg R.zero = R.zero :=
  ring_neg_eq_of_add_eq_zero R (R.zero_add R.zero)

private theorem ring_neg_neg (R : CRing) (a : R.Carrier) : R.neg (R.neg a) = a :=
  ring_neg_eq_of_add_eq_zero R (R.add_left_neg a)

private theorem ring_neg_add (R : CRing) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply ring_neg_eq_of_add_eq_zero R
  rw [R.add_assoc, ← R.add_assoc b (R.neg a), R.add_comm b (R.neg a),
      R.add_assoc (R.neg a) b (R.neg b), ring_add_right_neg, ring_add_zero, ring_add_right_neg]

private theorem ring_mul_one (R : CRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_right_distrib (R : CRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_zero (R : CRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply ring_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, ring_add_zero]

private theorem ring_zero_mul (R : CRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_mul_neg (R : CRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  symm
  apply ring_neg_eq_of_add_eq_zero R
  rw [← R.left_distrib, ring_add_right_neg, ring_mul_zero]

private theorem ring_neg_mul (R : CRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_mul_neg, R.mul_comm]

private theorem ring_eq_of_add_neg_eq_zero (R : CRing) {a b : R.Carrier}
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h1 := congrArg (fun x => R.add x b) h
  rw [R.add_assoc, R.add_left_neg, ring_add_zero, R.zero_add] at h1
  exact h1

private theorem ring_add_ac_swap (R : CRing) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem ring_add_left_comm (R : CRing) (a b c : R.Carrier) :
    R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

/-! ## Section 2: Weight lattice arithmetic & `weightEq` -/

private theorem weightEq_go_iff {n : Nat} (u v : Weight n) (k : Nat) (hk : k ≤ n) :
    weightEq.go u v k hk = true ↔ ∀ m : Fin n, m.val < k → u m = v m := by
  induction k with
  | zero =>
    constructor
    · intro _ m hm; omega
    · intro _; rfl
  | succ k ih =>
    simp only [weightEq.go, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hk_eq, hrest⟩ m hm
      have hrest' := (ih (Nat.le_of_succ_le hk)).mp hrest
      by_cases hmk : m.val = k
      · have : m = ⟨k, hk⟩ := Fin.ext hmk
        rw [this]; exact hk_eq
      · exact hrest' m (by omega)
    · intro hall
      refine ⟨hall ⟨k, hk⟩ (Nat.lt_succ_self k), ?_⟩
      exact (ih (Nat.le_of_succ_le hk)).mpr (fun m hm => hall m (Nat.lt_succ_of_lt hm))

private theorem weightEq_iff {n : Nat} (u v : Weight n) :
    weightEq u v = true ↔ u = v := by
  unfold weightEq
  rw [weightEq_go_iff]
  constructor
  · intro h
    funext m
    exact h m m.isLt
  · intro h m _
    rw [h]

private theorem weightAdd_assoc {n : Nat} (u v w : Weight n) :
    weightAdd (weightAdd u v) w = weightAdd u (weightAdd v w) := by
  funext k; exact Int.add_assoc (u k) (v k) (w k)

private theorem weightAdd_comm {n : Nat} (u v : Weight n) :
    weightAdd u v = weightAdd v u := by
  funext k; exact Int.add_comm (u k) (v k)

private theorem weightAdd_zero {n : Nat} (u : Weight n) :
    weightAdd u (weightZero n) = u := by
  funext k; exact Int.add_zero (u k)

private theorem weightZero_add {n : Nat} (u : Weight n) :
    weightAdd (weightZero n) u = u := by
  funext k; exact Int.zero_add (u k)

private theorem weightAdd_neg_self {n : Nat} (u : Weight n) :
    weightAdd u (weightNeg u) = weightZero n := by
  funext k; exact Int.add_right_neg (u k)

private theorem weightNeg_add_self {n : Nat} (u : Weight n) :
    weightAdd (weightNeg u) u = weightZero n := by
  funext k; exact Int.add_left_neg (u k)

private theorem weightNeg_neg {n : Nat} (u : Weight n) :
    weightNeg (weightNeg u) = u := by
  funext k; exact Int.neg_neg (u k)

private theorem weightNeg_add {n : Nat} (u v : Weight n) :
    weightNeg (weightAdd u v) = weightAdd (weightNeg u) (weightNeg v) := by
  funext k; exact Int.neg_add

private theorem weightNeg_zero (n : Nat) :
    weightNeg (weightZero n) = weightZero n := by
  funext _; rfl

private theorem weightEq_add_right {n : Nat} (u v w : Weight n) :
    weightEq (weightAdd u v) w = weightEq u (weightAdd w (weightNeg v)) := by
  cases h1 : weightEq (weightAdd u v) w with
  | true =>
    have heq := (weightEq_iff _ _).mp h1
    symm; apply (weightEq_iff _ _).mpr
    rw [← heq, weightAdd_assoc, weightAdd_neg_self, weightAdd_zero]
  | false =>
    cases h2 : weightEq u (weightAdd w (weightNeg v)) with
    | false => rfl
    | true =>
      have heq := (weightEq_iff _ _).mp h2
      have h1' : weightEq (weightAdd u v) w = true := by
        apply (weightEq_iff _ _).mpr
        rw [heq, weightAdd_assoc, weightNeg_add_self, weightAdd_zero]
      rw [h1] at h1'; cases h1'

private theorem weightEq_add_left {n : Nat} (u v w : Weight n) :
    weightEq (weightAdd u v) w = weightEq v (weightAdd w (weightNeg u)) := by
  rw [weightAdd_comm, weightEq_add_right]

private theorem simpleRefl_invol {n : Nat} (i : Nat) (hi : i + 1 < n) (w : Weight n) :
    simpleRefl i hi (simpleRefl i hi w) = w := by
  funext k
  unfold simpleRefl
  by_cases h1 : k.val = i
  · simp [h1]; congr 1; exact Fin.ext h1.symm
  · by_cases h2 : k.val = i + 1
    · simp [h2]; congr 1; exact Fin.ext h2.symm
    · simp [h1, h2]

private theorem simpleRefl_add {n : Nat} (i : Nat) (hi : i + 1 < n) (u v : Weight n) :
    simpleRefl i hi (weightAdd u v) = weightAdd (simpleRefl i hi u) (simpleRefl i hi v) := by
  funext k
  unfold simpleRefl weightAdd
  by_cases h1 : k.val = i
  · simp [h1]
  · by_cases h2 : k.val = i + 1 <;> simp [h1, h2]

private theorem simpleRefl_neg {n : Nat} (i : Nat) (hi : i + 1 < n) (u : Weight n) :
    simpleRefl i hi (weightNeg u) = weightNeg (simpleRefl i hi u) := by
  funext k
  unfold simpleRefl weightNeg
  by_cases h1 : k.val = i
  · simp [h1]
  · by_cases h2 : k.val = i + 1 <;> simp [h1, h2]

private theorem simpleRefl_zero {n : Nat} (i : Nat) (hi : i + 1 < n) :
    simpleRefl i hi (weightZero n) = weightZero n := by
  funext k
  unfold simpleRefl weightZero
  by_cases h1 : k.val = i
  · simp [h1]
  · by_cases h2 : k.val = i + 1 <;> simp [h1, h2]

private theorem weightEq_simpleRefl {n : Nat} (i : Nat) (hi : i + 1 < n) (u v : Weight n) :
    weightEq (simpleRefl i hi u) v = weightEq u (simpleRefl i hi v) := by
  cases h1 : weightEq (simpleRefl i hi u) v with
  | true =>
    have heq := (weightEq_iff _ _).mp h1
    symm; apply (weightEq_iff _ _).mpr
    rw [← heq, simpleRefl_invol]
  | false =>
    cases h2 : weightEq u (simpleRefl i hi v) with
    | false => rfl
    | true =>
      have heq := (weightEq_iff _ _).mp h2
      have h1' : weightEq (simpleRefl i hi u) v = true := by
        apply (weightEq_iff _ _).mpr
        rw [heq, simpleRefl_invol]
      rw [h1] at h1'; cases h1'

private theorem simpleRefl_simpleRoot {n : Nat} (i : Nat) (hi : i + 1 < n) :
    simpleRefl i hi (simpleRoot i hi) = weightNeg (simpleRoot i hi) := by
  funext k
  unfold simpleRefl simpleRoot weightNeg
  by_cases h1 : k.val = i
  · simp [h1]
  · by_cases h2 : k.val = i + 1
    · simp [h2]
    · simp [h1, h2]

private theorem simpleRefl_far_comm {n : Nat} (i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n)
    (hfar : i + 2 ≤ j) (w : Weight n) :
    simpleRefl i hi (simpleRefl j hj w) = simpleRefl j hj (simpleRefl i hi w) := by
  funext k
  unfold simpleRefl
  dsimp only
  repeat (first | rfl | omega | split)

private theorem simpleRefl_far_root_left {n : Nat} (i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n)
    (hfar : i + 2 ≤ j) :
    simpleRefl i hi (simpleRoot j hj) = simpleRoot j hj := by
  funext k
  unfold simpleRefl simpleRoot
  dsimp only
  repeat (first | rfl | omega | split)

private theorem simpleRefl_far_root_right {n : Nat} (i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n)
    (hfar : i + 2 ≤ j) :
    simpleRefl j hj (simpleRoot i hi) = simpleRoot i hi := by
  funext k
  unfold simpleRefl simpleRoot
  dsimp only
  repeat (first | rfl | omega | split)

private theorem simpleRefl_adj_braid {n : Nat} (i : Nat) (hi1 : i + 2 < n) (w : Weight n) :
    simpleRefl i (Nat.lt_of_succ_lt hi1) (simpleRefl (i + 1) hi1 (simpleRefl i (Nat.lt_of_succ_lt hi1) w)) =
    simpleRefl (i + 1) hi1 (simpleRefl i (Nat.lt_of_succ_lt hi1) (simpleRefl (i + 1) hi1 w)) := by
  funext k
  unfold simpleRefl
  dsimp only
  repeat (first | rfl | omega | split)

private theorem simpleRefl_adj_root_i {n : Nat} (i : Nat) (hi1 : i + 2 < n) :
    simpleRefl i (Nat.lt_of_succ_lt hi1) (simpleRoot (i + 1) hi1) =
    weightAdd (simpleRoot i (Nat.lt_of_succ_lt hi1)) (simpleRoot (i + 1) hi1) := by
  funext k
  unfold simpleRefl simpleRoot weightAdd
  dsimp only
  repeat (first | rfl | omega | split)

private theorem simpleRefl_adj_root_i1 {n : Nat} (i : Nat) (hi1 : i + 2 < n) :
    simpleRefl (i + 1) hi1 (simpleRoot i (Nat.lt_of_succ_lt hi1)) =
    weightAdd (simpleRoot i (Nat.lt_of_succ_lt hi1)) (simpleRoot (i + 1) hi1) := by
  funext k
  unfold simpleRefl simpleRoot weightAdd
  dsimp only
  repeat (first | rfl | omega | split)

private theorem simpleRefl_adj_root_sum_i {n : Nat} (i : Nat) (hi1 : i + 2 < n) :
    simpleRefl i (Nat.lt_of_succ_lt hi1)
      (weightAdd (simpleRoot i (Nat.lt_of_succ_lt hi1)) (simpleRoot (i + 1) hi1)) =
    simpleRoot (i + 1) hi1 := by
  rw [← simpleRefl_adj_root_i i hi1, simpleRefl_invol]

private theorem simpleRefl_adj_root_sum_i1 {n : Nat} (i : Nat) (hi1 : i + 2 < n) :
    simpleRefl (i + 1) hi1
      (weightAdd (simpleRoot i (Nat.lt_of_succ_lt hi1)) (simpleRoot (i + 1) hi1)) =
    simpleRoot i (Nat.lt_of_succ_lt hi1) := by
  rw [← simpleRefl_adj_root_i1 i hi1, simpleRefl_invol]

/-! ## Section 3: GroupRing `R[Lambda_n]` algebra under `EqGR` -/

private theorem eqGR_refl {n : Nat} {R : CRing} (f : GroupRing n R) : EqGR f f :=
  fun _ => rfl

private theorem eqGR_symm {n : Nat} {R : CRing} {f g : GroupRing n R} (h : EqGR f g) : EqGR g f :=
  fun mu => (h mu).symm

private theorem eqGR_trans {n : Nat} {R : CRing} {f g h : GroupRing n R}
    (h1 : EqGR f g) (h2 : EqGR g h) : EqGR f h :=
  fun mu => (h1 mu).trans (h2 mu)

private theorem coeff_addGR {n : Nat} {R : CRing} (f g : GroupRing n R) (mu : Weight n) :
    coeff (addGR f g) mu = R.add (coeff f mu) (coeff g mu) := by
  induction f with
  | nil => simp [addGR, coeff, R.zero_add]
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    change coeff ((w, c) :: addGR rest g) mu = _
    simp only [coeff]
    split
    · rw [ih, R.add_assoc]
    · exact ih

private theorem coeff_smulGR {n : Nat} {R : CRing} (c : R.Carrier) (f : GroupRing n R)
    (mu : Weight n) :
    coeff (smulGR c f) mu = R.mul c (coeff f mu) := by
  induction f with
  | nil => simp [smulGR, coeff, ring_mul_zero]
  | cons p rest ih =>
    rcases p with ⟨w, d⟩
    change coeff ((w, R.mul c d) :: smulGR c rest) mu = _
    simp only [coeff]
    split
    · rw [ih, R.left_distrib]
    · exact ih

private theorem coeff_negGR {n : Nat} {R : CRing} (f : GroupRing n R) (mu : Weight n) :
    coeff (negGR f) mu = R.neg (coeff f mu) := by
  induction f with
  | nil => simp [negGR, coeff, ring_neg_zero]
  | cons p rest ih =>
    rcases p with ⟨w, d⟩
    change coeff ((w, R.neg d) :: negGR rest) mu = _
    simp only [coeff]
    split
    · rw [ih, ring_neg_add]
    · exact ih

private theorem coeff_reflGR {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) (mu : Weight n) :
    coeff (reflGR i hi f) mu = coeff f (simpleRefl i hi mu) := by
  induction f with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨w, d⟩
    change coeff ((simpleRefl i hi w, d) :: reflGR i hi rest) mu = _
    simp only [coeff, weightEq_simpleRefl]
    split
    · rw [ih]
    · exact ih

private theorem coeff_monomial {n : Nat} {R : CRing} (w : Weight n) (c : R.Carrier)
    (mu : Weight n) :
    coeff (monomial w c) mu = if weightEq w mu then c else R.zero := by
  simp only [monomial, coeff]
  split
  · exact ring_add_zero R c
  · rfl

private theorem coeff_map_shift {n : Nat} {R : CRing} (w : Weight n) (c : R.Carrier)
    (g : GroupRing n R) (mu : Weight n) :
    coeff (g.map (fun q => (weightAdd w q.1, R.mul c q.2))) mu =
    R.mul c (coeff g (weightAdd mu (weightNeg w))) := by
  induction g with
  | nil => simp [coeff, ring_mul_zero]
  | cons q rest ih =>
    rcases q with ⟨u, d⟩
    simp only [List.map_cons, coeff, weightEq_add_left]
    split
    · rw [ih, R.left_distrib]
    · exact ih

private theorem coeff_mulGR_cons {n : Nat} {R : CRing} (w : Weight n) (c : R.Carrier)
    (rest g : GroupRing n R) (mu : Weight n) :
    coeff (mulGR ((w, c) :: rest) g) mu =
    R.add (R.mul c (coeff g (weightAdd mu (weightNeg w)))) (coeff (mulGR rest g) mu) := by
  change coeff (addGR (g.map (fun q => (weightAdd w q.1, R.mul c q.2))) (mulGR rest g)) mu = _
  rw [coeff_addGR, coeff_map_shift]

private theorem coeff_mulGR_monomial_left {n : Nat} {R : CRing} (w : Weight n) (c : R.Carrier)
    (g : GroupRing n R) (mu : Weight n) :
    coeff (mulGR (monomial w c) g) mu = R.mul c (coeff g (weightAdd mu (weightNeg w))) := by
  unfold monomial
  rw [coeff_mulGR_cons]
  exact ring_add_zero R _

private theorem coeff_mulGR_basisExp_left {n : Nat} {R : CRing} (w : Weight n)
    (g : GroupRing n R) (mu : Weight n) :
    coeff (mulGR (basisExp w) g) mu = coeff g (weightAdd mu (weightNeg w)) := by
  unfold basisExp
  rw [coeff_mulGR_monomial_left, R.one_mul]

private theorem coeff_mulGR_monomial_right {n : Nat} {R : CRing} (f : GroupRing n R)
    (w : Weight n) (c : R.Carrier) (mu : Weight n) :
    coeff (mulGR f (monomial w c)) mu = R.mul c (coeff f (weightAdd mu (weightNeg w))) := by
  induction f with
  | nil => simp [mulGR, coeff, ring_mul_zero]
  | cons p rest ih =>
    rcases p with ⟨u, d⟩
    rw [coeff_mulGR_cons, coeff_monomial, ih]
    simp only [coeff]
    have hweq : weightEq w (weightAdd mu (weightNeg u)) =
        weightEq u (weightAdd mu (weightNeg w)) := by
      rw [← weightEq_add_left, weightEq_add_right]
    rw [hweq]
    split
    · rw [R.left_distrib, R.mul_comm d c]
    · rw [ring_mul_zero, R.zero_add]

private theorem mulGR_add_left {n : Nat} {R : CRing} (f1 f2 g : GroupRing n R) :
    EqGR (mulGR (addGR f1 f2) g) (addGR (mulGR f1 g) (mulGR f2 g)) := by
  intro mu
  induction f1 with
  | nil => simp [addGR, mulGR]
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    change coeff (mulGR ((w, c) :: addGR rest f2) g) mu = _
    rw [coeff_mulGR_cons, ih, coeff_addGR, coeff_addGR, coeff_mulGR_cons, R.add_assoc]

private theorem mulGR_add_right {n : Nat} {R : CRing} (f g1 g2 : GroupRing n R) :
    EqGR (mulGR f (addGR g1 g2)) (addGR (mulGR f g1) (mulGR f g2)) := by
  intro mu
  induction f with
  | nil => simp [mulGR, coeff, coeff_addGR, R.zero_add]
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    rw [coeff_mulGR_cons, coeff_addGR, R.left_distrib, ih,
        coeff_addGR, coeff_addGR, coeff_mulGR_cons, coeff_mulGR_cons]
    exact ring_add_ac_swap R _ _ _ _

private theorem mulGR_comm {n : Nat} {R : CRing} (f g : GroupRing n R) :
    EqGR (mulGR f g) (mulGR g f) := by
  induction f with
  | nil =>
    intro mu
    induction g with
    | nil => rfl
    | cons q rest ih =>
      rcases q with ⟨w, c⟩
      rw [coeff_mulGR_cons]
      simp only [mulGR, List.flatMap_nil, coeff, ring_mul_zero, R.zero_add]
      exact ih
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    intro mu
    have h1 : EqGR (mulGR ((w, c) :: rest) g) (addGR (mulGR (monomial w c) g) (mulGR rest g)) :=
      mulGR_add_left (monomial w c) rest g
    have h2 : EqGR (mulGR g ((w, c) :: rest)) (addGR (mulGR g (monomial w c)) (mulGR g rest)) :=
      mulGR_add_right g (monomial w c) rest
    rw [h1 mu, h2 mu, coeff_addGR, coeff_addGR, coeff_mulGR_monomial_left,
        coeff_mulGR_monomial_right, ih mu]

private theorem mulGR_congr_right {n : Nat} {R : CRing} (f : GroupRing n R)
    {g1 g2 : GroupRing n R} (h : EqGR g1 g2) :
    EqGR (mulGR f g1) (mulGR f g2) := by
  induction f with
  | nil => exact eqGR_refl _
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    intro mu
    rw [coeff_mulGR_cons, coeff_mulGR_cons, h _, ih mu]

private theorem mulGR_congr_left {n : Nat} {R : CRing} {f1 f2 : GroupRing n R} (g : GroupRing n R)
    (h : EqGR f1 f2) :
    EqGR (mulGR f1 g) (mulGR f2 g) :=
  eqGR_trans (mulGR_comm f1 g) (eqGR_trans (mulGR_congr_right g h) (mulGR_comm g f2))

private theorem mulGR_assoc {n : Nat} {R : CRing} (f g h : GroupRing n R) :
    EqGR (mulGR (mulGR f g) h) (mulGR f (mulGR g h)) := by
  induction f with
  | nil => exact eqGR_refl _
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    have hleft : EqGR (mulGR ((w, c) :: rest) g) (addGR (mulGR (monomial w c) g) (mulGR rest g)) :=
      mulGR_add_left (monomial w c) rest g
    have h1 := mulGR_congr_left h hleft
    have h2 := mulGR_add_left (mulGR (monomial w c) g) (mulGR rest g) h
    have h3 : EqGR (mulGR ((w, c) :: rest) (mulGR g h))
        (addGR (mulGR (monomial w c) (mulGR g h)) (mulGR rest (mulGR g h))) :=
      mulGR_add_left (monomial w c) rest (mulGR g h)
    have hmono : EqGR (mulGR (mulGR (monomial w c) g) h) (mulGR (monomial w c) (mulGR g h)) := by
      clear ih h1 h2 h3 hleft
      intro mu
      rw [mulGR_comm (mulGR (monomial w c) g) h mu, coeff_mulGR_monomial_left,
          mulGR_comm g h (weightAdd mu (weightNeg w))]
      induction h with
      | nil => simp [mulGR, coeff, ring_mul_zero]
      | cons q rrest ihr =>
        rcases q with ⟨v, d⟩
        rw [coeff_mulGR_cons, coeff_mulGR_monomial_left, coeff_mulGR_cons, R.left_distrib, ihr,
            ← R.mul_assoc, R.mul_comm d c, R.mul_assoc, weightAdd_assoc,
            weightAdd_comm (weightNeg v) (weightNeg w), ← weightAdd_assoc]
    intro mu
    rw [h1 mu, h2 mu, h3 mu, coeff_addGR, coeff_addGR, hmono mu, ih mu]

private theorem addGR_congr {n : Nat} {R : CRing} {f1 f2 g1 g2 : GroupRing n R}
    (hf : EqGR f1 f2) (hg : EqGR g1 g2) : EqGR (addGR f1 g1) (addGR f2 g2) := by
  intro mu; rw [coeff_addGR, coeff_addGR, hf mu, hg mu]

private theorem smulGR_congr {n : Nat} {R : CRing} (c : R.Carrier) {f g : GroupRing n R}
    (h : EqGR f g) : EqGR (smulGR c f) (smulGR c g) := by
  intro mu; rw [coeff_smulGR, coeff_smulGR, h mu]

private theorem negGR_congr {n : Nat} {R : CRing} {f g : GroupRing n R}
    (h : EqGR f g) : EqGR (negGR f) (negGR g) := by
  intro mu; rw [coeff_negGR, coeff_negGR, h mu]

private theorem reflGR_congr {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    {f g : GroupRing n R} (h : EqGR f g) : EqGR (reflGR i hi f) (reflGR i hi g) := by
  intro mu; rw [coeff_reflGR, coeff_reflGR, h _]

private theorem addGR_comm {n : Nat} {R : CRing} (f g : GroupRing n R) :
    EqGR (addGR f g) (addGR g f) := by
  intro mu; rw [coeff_addGR, coeff_addGR, R.add_comm]

private theorem smulGR_add {n : Nat} {R : CRing} (c : R.Carrier) (f g : GroupRing n R) :
    EqGR (smulGR c (addGR f g)) (addGR (smulGR c f) (smulGR c g)) := by
  intro mu; simp only [coeff_smulGR, coeff_addGR, R.left_distrib]

private theorem smulGR_neg {n : Nat} {R : CRing} (c : R.Carrier) (f : GroupRing n R) :
    EqGR (smulGR c (negGR f)) (negGR (smulGR c f)) := by
  intro mu; simp only [coeff_smulGR, coeff_negGR, ring_mul_neg]

private theorem mulGR_one_left {n : Nat} {R : CRing} (f : GroupRing n R) :
    EqGR (mulGR (basisExp (weightZero n)) f) f := by
  intro mu
  rw [coeff_mulGR_basisExp_left, weightNeg_zero, weightAdd_zero]

private theorem mulGR_one_right {n : Nat} {R : CRing} (f : GroupRing n R) :
    EqGR (mulGR f (basisExp (weightZero n))) f :=
  eqGR_trans (mulGR_comm _ _) (mulGR_one_left f)

private theorem mulGR_zero_right {n : Nat} {R : CRing} (f : GroupRing n R) :
    EqGR (mulGR f []) [] := by
  induction f with
  | nil => exact eqGR_refl _
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    intro mu
    rw [coeff_mulGR_cons]
    simp only [coeff, ring_mul_zero, R.zero_add]
    exact ih mu

private theorem mulGR_smul_right {n : Nat} {R : CRing} (c : R.Carrier) (f g : GroupRing n R) :
    EqGR (mulGR f (smulGR c g)) (smulGR c (mulGR f g)) := by
  induction f with
  | nil => intro mu; simp [mulGR, smulGR, coeff]
  | cons p rest ih =>
    rcases p with ⟨w, d⟩
    intro mu
    rw [coeff_mulGR_cons, coeff_smulGR, coeff_smulGR, coeff_mulGR_cons, R.left_distrib,
        ← R.mul_assoc, R.mul_comm d c, R.mul_assoc]
    congr 1
    have := ih mu
    rw [coeff_smulGR] at this
    exact this

private theorem mulGR_smul_left {n : Nat} {R : CRing} (c : R.Carrier) (f g : GroupRing n R) :
    EqGR (mulGR (smulGR c f) g) (smulGR c (mulGR f g)) :=
  eqGR_trans (mulGR_comm _ _) (eqGR_trans (mulGR_smul_right c g f) (smulGR_congr c (mulGR_comm g f)))

private theorem mulGR_neg_right {n : Nat} {R : CRing} (f g : GroupRing n R) :
    EqGR (mulGR f (negGR g)) (negGR (mulGR f g)) := by
  induction f with
  | nil => intro mu; simp [mulGR, negGR, coeff]
  | cons p rest ih =>
    rcases p with ⟨w, d⟩
    intro mu
    rw [coeff_mulGR_cons, coeff_negGR, coeff_negGR, coeff_mulGR_cons, ring_neg_add, ring_mul_neg]
    congr 1
    have := ih mu
    rw [coeff_negGR] at this
    exact this

private theorem mulGR_neg_left {n : Nat} {R : CRing} (f g : GroupRing n R) :
    EqGR (mulGR (negGR f) g) (negGR (mulGR f g)) :=
  eqGR_trans (mulGR_comm _ _) (eqGR_trans (mulGR_neg_right g f) (negGR_congr (mulGR_comm g f)))

private theorem mulGR_basisExp_monomial {n : Nat} {R : CRing} (u v : Weight n) (c : R.Carrier) :
    EqGR (mulGR (basisExp u) (monomial v c)) (monomial (weightAdd u v) c) := by
  intro mu
  rw [coeff_mulGR_basisExp_left, coeff_monomial, coeff_monomial, weightEq_add_left]

private theorem mulGR_basisExp_basisExp {n : Nat} {R : CRing} (u v : Weight n) :
    EqGR (R := R) (mulGR (basisExp u) (basisExp v)) (basisExp (weightAdd u v)) :=
  mulGR_basisExp_monomial u v R.one

private theorem reflGR_invol {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) :
    EqGR (reflGR i hi (reflGR i hi f)) f := by
  intro mu; rw [coeff_reflGR, coeff_reflGR, simpleRefl_invol]

private theorem reflGR_add {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f g : GroupRing n R) :
    EqGR (reflGR i hi (addGR f g)) (addGR (reflGR i hi f) (reflGR i hi g)) := by
  intro mu; simp only [coeff_reflGR, coeff_addGR]

private theorem reflGR_smul {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (c : R.Carrier) (f : GroupRing n R) :
    EqGR (reflGR i hi (smulGR c f)) (smulGR c (reflGR i hi f)) := by
  intro mu; simp only [coeff_reflGR, coeff_smulGR]

private theorem reflGR_neg {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) :
    EqGR (reflGR i hi (negGR f)) (negGR (reflGR i hi f)) := by
  intro mu; simp only [coeff_reflGR, coeff_negGR]

private theorem reflGR_monomial {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (w : Weight n) (c : R.Carrier) :
    EqGR (reflGR i hi (monomial w c)) (monomial (simpleRefl i hi w) c) := by
  intro mu
  rw [coeff_reflGR, coeff_monomial, coeff_monomial, weightEq_simpleRefl]

private theorem reflGR_basisExp {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n) (w : Weight n) :
    EqGR (R := R) (reflGR i hi (basisExp w)) (basisExp (simpleRefl i hi w)) :=
  reflGR_monomial i hi w R.one

private theorem reflGR_mul {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f g : GroupRing n R) :
    EqGR (reflGR i hi (mulGR f g)) (mulGR (reflGR i hi f) (reflGR i hi g)) := by
  induction f with
  | nil => intro mu; simp [reflGR, mulGR, coeff]
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    intro mu
    rw [coeff_reflGR, coeff_mulGR_cons]
    have hmap : reflGR i hi ((w, c) :: rest) = (simpleRefl i hi w, c) :: reflGR i hi rest := rfl
    rw [hmap, coeff_mulGR_cons, coeff_reflGR, simpleRefl_add, simpleRefl_neg, simpleRefl_invol]
    congr 1
    rw [← coeff_reflGR]
    exact ih mu

/-! ## Section 4: Non-zero-divisor cancellation for `(1 - e^(-gamma))` -/

private def oneMinusExpNeg {n : Nat} {R : CRing} (gamma : Weight n) : GroupRing n R :=
  addGR (basisExp (weightZero n)) (negGR (basisExp (weightNeg gamma)))

private theorem coeff_mul_oneMinusExpNeg {n : Nat} {R : CRing} (gamma : Weight n)
    (g : GroupRing n R) (mu : Weight n) :
    coeff (mulGR (oneMinusExpNeg gamma) g) mu =
    R.add (coeff g mu) (R.neg (coeff g (weightAdd mu gamma))) := by
  unfold oneMinusExpNeg
  rw [mulGR_add_left _ _ _ mu, coeff_addGR, mulGR_one_left g mu,
      mulGR_neg_left _ _ mu, coeff_negGR, coeff_mulGR_basisExp_left, weightNeg_neg]

private def addIter {n : Nat} (m : Nat) (step start : Weight n) : Weight n :=
  match m with
  | 0 => start
  | k + 1 => weightAdd (addIter k step start) step

private theorem addIter_succ_left {n : Nat} (m : Nat) (step start : Weight n) :
    addIter (m + 1) step start = addIter m step (weightAdd start step) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [addIter] at ih ⊢
    rw [ih]

private theorem addIter_apply {n : Nat} (m : Nat) (step start : Weight n) (k : Fin n) :
    addIter m step start k = start k + (m : Int) * step k := by
  induction m with
  | zero => simp [addIter]
  | succ m ih =>
    simp only [addIter, weightAdd, ih]
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_assoc]

private def maxCoord {n : Nat} {R : CRing} (k : Fin n) (g : GroupRing n R) : Int :=
  match g with
  | [] => 0
  | (w, _) :: rest => max (w k) (maxCoord k rest)

private theorem coeff_eq_zero_of_gt_maxCoord {n : Nat} {R : CRing} (k : Fin n)
    (g : GroupRing n R) (mu : Weight n) (hgt : maxCoord k g < mu k) :
    coeff g mu = R.zero := by
  induction g with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    simp only [maxCoord] at hgt
    have hw : w k < mu k := by omega
    have hrest : maxCoord k rest < mu k := by omega
    have hne : weightEq w mu = false := by
      cases h : weightEq w mu with
      | false => rfl
      | true =>
        have heq := (weightEq_iff w mu).mp h
        rw [heq] at hw
        omega
    simp only [coeff, hne]
    exact ih hrest

private theorem cancel_oneMinusExpNeg {n : Nat} {R : CRing} (gamma : Weight n)
    (k : Fin n) (hk : gamma k = 1) {f g : GroupRing n R}
    (heq : EqGR (mulGR (oneMinusExpNeg gamma) f) (mulGR (oneMinusExpNeg gamma) g)) :
    EqGR f g := by
  let h := addGR f (negGR g)
  have hzero : EqGR (mulGR (oneMinusExpNeg gamma) h) [] := by
    intro mu
    have h1 := mulGR_add_right (oneMinusExpNeg gamma) f (negGR g) mu
    rw [h1, coeff_addGR, mulGR_neg_right _ _ mu, coeff_negGR, heq mu, ring_add_right_neg]
    rfl
  have hshift : ∀ mu : Weight n, coeff h mu = coeff h (weightAdd mu gamma) := by
    intro mu
    have hmu := hzero mu
    rw [coeff_mul_oneMinusExpNeg] at hmu
    exact ring_eq_of_add_neg_eq_zero R hmu
  have hiter : ∀ (m : Nat) (mu : Weight n), coeff h mu = coeff h (addIter m gamma mu) := by
    intro m
    induction m with
    | zero => intro mu; rfl
    | succ m ih =>
      intro mu
      rw [ih mu, hshift (addIter m gamma mu)]
      rfl
  intro mu
  have hcoeff_zero : coeff h mu = R.zero := by
    let bound := maxCoord k h
    let m : Nat := Int.toNat (bound + 1 - mu k)
    rw [hiter m mu]
    apply coeff_eq_zero_of_gt_maxCoord k h
    rw [addIter_apply, hk]
    omega
  rw [coeff_addGR, coeff_negGR] at hcoeff_zero
  exact ring_eq_of_add_neg_eq_zero R hcoeff_zero

private theorem cancel_oneMinusExpNegAlpha {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    {f g : GroupRing n R}
    (heq : EqGR (mulGR (oneMinusExpNegAlpha i hi) f) (mulGR (oneMinusExpNegAlpha i hi) g)) :
    EqGR f g := by
  apply cancel_oneMinusExpNeg (simpleRoot i hi) ⟨i, Nat.lt_of_succ_lt hi⟩
  · simp [simpleRoot]
  · exact heq

private theorem cancel_oneMinusExpNegSum {n : Nat} {R : CRing} (i : Nat) (hi1 : i + 2 < n)
    {f g : GroupRing n R}
    (heq : EqGR (mulGR (oneMinusExpNeg (weightAdd (simpleRoot i (Nat.lt_of_succ_lt hi1))
                                                   (simpleRoot (i + 1) hi1))) f)
                (mulGR (oneMinusExpNeg (weightAdd (simpleRoot i (Nat.lt_of_succ_lt hi1))
                                                   (simpleRoot (i + 1) hi1))) g)) :
    EqGR f g := by
  apply cancel_oneMinusExpNeg
      (weightAdd (simpleRoot i (Nat.lt_of_succ_lt hi1)) (simpleRoot (i + 1) hi1))
      ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi1)⟩
  · have hne2 : i ≠ i + 2 := by omega
    simp [weightAdd, simpleRoot, hne2]
  · exact heq

/-! ## Section 5: Telescoping geometric sums & Demazure numerator identities -/

private theorem geomSum_telescope {n : Nat} {R : CRing} (start step : Weight n) (c : R.Carrier)
    (m : Nat) :
    EqGR (mulGR (addGR (basisExp (weightZero n)) (negGR (basisExp step)))
                (geomSum start step c m))
         (addGR (monomial start c) (negGR (monomial (addIter m step start) c))) := by
  induction m generalizing start with
  | zero =>
    intro mu
    simp only [geomSum, addIter]
    rw [mulGR_zero_right _ mu, coeff_addGR, coeff_negGR, ring_add_right_neg]
    rfl
  | succ m ih =>
    intro mu
    let d : GroupRing n R := addGR (basisExp (weightZero n)) (negGR (basisExp step))
    have hstep : geomSum start step c (m + 1) =
        addGR (monomial start c) (geomSum (weightAdd start step) step c m) := rfl
    rw [hstep, mulGR_add_right d _ _ mu, coeff_addGR]
    have hhead : coeff (mulGR d (monomial start c)) mu =
        R.add (coeff (monomial start c) mu) (R.neg (coeff (monomial (weightAdd start step) c) mu)) := by
      rw [mulGR_add_left _ _ _ mu, coeff_addGR, mulGR_one_left _ mu,
          mulGR_neg_left _ _ mu, coeff_negGR, mulGR_basisExp_monomial _ _ _ mu, weightAdd_comm]
    rw [hhead, ih (weightAdd start step) mu, coeff_addGR, coeff_negGR, addIter_succ_left]
    rw [R.add_assoc, ← R.add_assoc (R.neg _) (coeff (monomial (weightAdd start step) c) mu),
        R.add_left_neg, R.zero_add, coeff_addGR, coeff_negGR]

private theorem demazure_weight_shift {n : Nat} (i : Nat) (hi : i + 1 < n) (lam : Weight n) :
    let a := simpleRoot i hi
    let k : Int := lam ⟨i, Nat.lt_of_succ_lt hi⟩ - lam ⟨i + 1, hi⟩
    (0 ≤ k → addIter (Int.toNat k + 1) (weightNeg a) lam =
              weightAdd (weightNeg a) (simpleRefl i hi lam)) ∧
    (k = -1 → lam = weightAdd (weightNeg a) (simpleRefl i hi lam)) ∧
    (¬ 0 ≤ k → k ≠ -1 →
      addIter (Int.toNat (-k - 1)) a lam =
      weightAdd (weightNeg a) (simpleRefl i hi lam)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    funext r
    rw [addIter_apply]
    unfold weightAdd weightNeg simpleRoot simpleRefl
    by_cases h1 : r.val = i
    · have hr : r = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext h1
      rw [hr]; simp; omega
    · by_cases h2 : r.val = i + 1
      · have hr : r = ⟨i + 1, hi⟩ := Fin.ext h2
        rw [hr]; simp; omega
      · simp [h1, h2]
  · intro hk
    funext r
    unfold weightAdd weightNeg simpleRoot simpleRefl
    by_cases h1 : r.val = i
    · have hr : r = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext h1
      rw [hr]; simp; omega
    · by_cases h2 : r.val = i + 1
      · have hr : r = ⟨i + 1, hi⟩ := Fin.ext h2
        rw [hr]; simp; omega
      · simp [h1, h2]
  · intro hk1 hk2
    funext r
    rw [addIter_apply]
    unfold weightAdd weightNeg simpleRoot simpleRefl
    by_cases h1 : r.val = i
    · have hr : r = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext h1
      rw [hr]; simp; omega
    · by_cases h2 : r.val = i + 1
      · have hr : r = ⟨i + 1, hi⟩ := Fin.ext h2
        rw [hr]; simp; omega
      · simp [h1, h2]

private theorem demazure_numerator_basis {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (lam : Weight n) :
    EqGR (mulGR (oneMinusExpNegAlpha (R := R) i hi) (demazureBasis (R := R) i hi lam))
         (addGR (basisExp lam)
                (negGR (basisExp (weightAdd (weightNeg (simpleRoot i hi)) (simpleRefl i hi lam))))) := by
  unfold demazureBasis
  dsimp only
  have hshift := demazure_weight_shift i hi lam
  dsimp only at hshift
  rcases hshift with ⟨hpos, hm1, hneg⟩
  by_cases h1 : 0 ≤ lam ⟨i, Nat.lt_of_succ_lt hi⟩ - lam ⟨i + 1, hi⟩
  · simp only [h1, ↓reduceIte]
    have ht := geomSum_telescope (R := R) lam (weightNeg (simpleRoot i hi)) R.one
        (Int.toNat (lam ⟨i, Nat.lt_of_succ_lt hi⟩ - lam ⟨i + 1, hi⟩) + 1)
    rw [hpos h1] at ht
    exact ht
  · simp only [h1, ↓reduceIte]
    by_cases h2 : lam ⟨i, Nat.lt_of_succ_lt hi⟩ - lam ⟨i + 1, hi⟩ = -1
    · simp only [h2, ↓reduceIte]
      intro mu
      rw [mulGR_zero_right _ mu, coeff_addGR, coeff_negGR, ← hm1 h2, ring_add_right_neg]
      rfl
    · simp only [h2, ↓reduceIte]
      let a := simpleRoot i hi
      let m := Int.toNat (-(lam ⟨i, Nat.lt_of_succ_lt hi⟩ - lam ⟨i + 1, hi⟩) - 1)
      have ht := geomSum_telescope (R := R) (weightAdd lam a) a (R.neg R.one) m
      have hmul : EqGR (mulGR (negGR (basisExp (R := R) (weightNeg a)))
                              (addGR (basisExp (weightZero n)) (negGR (basisExp a))))
                       (oneMinusExpNegAlpha (R := R) i hi) := by
        intro mu
        rw [mulGR_add_right _ _ _ mu, coeff_addGR,
            mulGR_neg_left _ _ mu, coeff_negGR, mulGR_one_right _ mu,
            mulGR_neg_left _ _ mu, coeff_negGR, mulGR_neg_right _ _ mu, coeff_negGR, ring_neg_neg,
            mulGR_basisExp_basisExp _ _ mu, weightNeg_add_self,
            oneMinusExpNegAlpha, coeff_addGR, coeff_negGR, R.add_comm]
      have hstep1 : EqGR (mulGR (oneMinusExpNegAlpha (R := R) i hi)
                                (geomSum (weightAdd lam a) a (R.neg R.one) m))
                         (mulGR (negGR (basisExp (weightNeg a)))
                                (addGR (monomial (weightAdd lam a) (R.neg R.one))
                                       (negGR (monomial (addIter m a (weightAdd lam a)) (R.neg R.one))))) :=
        eqGR_trans (eqGR_symm (mulGR_congr_left _ hmul))
          (eqGR_trans (mulGR_assoc _ _ _) (mulGR_congr_right _ ht))
      refine eqGR_trans hstep1 ?_
      intro mu
      rw [mulGR_add_right _ _ _ mu, coeff_addGR,
          mulGR_neg_left _ _ mu, coeff_negGR, mulGR_basisExp_monomial _ _ _ mu,
          mulGR_neg_left _ _ mu, coeff_negGR, mulGR_neg_right _ _ mu, coeff_negGR, ring_neg_neg,
          mulGR_basisExp_monomial _ _ _ mu]
      have hw1 : weightAdd (weightNeg a) (weightAdd lam a) = lam := by
        rw [weightAdd_comm lam a, ← weightAdd_assoc, weightNeg_add_self, weightZero_add]
      have hw2 : weightAdd (weightNeg a) (addIter m a (weightAdd lam a)) =
          addIter m a lam := by
        rw [← addIter_succ_left]
        simp only [addIter]
        rw [weightAdd_comm (addIter m a lam) a, ← weightAdd_assoc, weightNeg_add_self, weightZero_add]
      rw [hw1, hw2, hneg h1 h2, coeff_addGR, coeff_negGR]
      simp only [basisExp, coeff_monomial]
      congr 1
      · cases weightEq lam mu <;> simp [ring_neg_neg, ring_neg_zero]
      · cases weightEq (weightAdd (weightNeg a) (simpleRefl i hi lam)) mu <;> simp [ring_neg_zero]

private theorem demazure_numerator {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) :
    EqGR (mulGR (oneMinusExpNegAlpha i hi) (demazure i hi f))
         (addGR f (negGR (mulGR (basisExp (weightNeg (simpleRoot i hi))) (reflGR i hi f)))) := by
  induction f with
  | nil =>
    intro mu
    simp only [demazure, List.flatMap_nil, reflGR, List.map_nil]
    rw [mulGR_zero_right _ mu, coeff_addGR, coeff_negGR, mulGR_zero_right _ mu]
    simp [coeff, ring_neg_zero, R.zero_add]
  | cons p rest ih =>
    rcases p with ⟨lam, c⟩
    have hdem : demazure i hi ((lam, c) :: rest) =
        addGR (smulGR c (demazureBasis i hi lam)) (demazure i hi rest) := rfl
    have hrefl : reflGR i hi ((lam, c) :: rest) =
        addGR (monomial (simpleRefl i hi lam) c) (reflGR i hi rest) := rfl
    have hcons : ((lam, c) :: rest) = addGR (monomial lam c) rest := rfl
    intro mu
    rw [hdem, mulGR_add_right _ _ _ mu, coeff_addGR, mulGR_smul_right _ _ _ mu,
        coeff_smulGR, demazure_numerator_basis i hi lam mu, ih mu]
    rw [coeff_addGR, coeff_negGR, R.left_distrib, ring_mul_neg]
    rw [hrefl, hcons, coeff_addGR, coeff_addGR, coeff_addGR, coeff_negGR, coeff_negGR,
        mulGR_add_right _ _ _ mu, coeff_addGR, ring_neg_add]
    rw [ring_add_ac_swap R]
    congr 1
    · congr 1
      simp only [basisExp, coeff_monomial]
      cases weightEq lam mu
      · exact ring_mul_zero R c
      · exact ring_mul_one R c
    · congr 1
      rw [mulGR_basisExp_monomial _ _ _ mu]
      congr 1
      simp only [basisExp, coeff_monomial]
      cases weightEq (weightAdd (weightNeg (simpleRoot i hi)) (simpleRefl i hi lam)) mu
      · exact ring_mul_zero R c
      · exact ring_mul_one R c

private theorem qDemazure_numerator {n : Nat} {R : CRing} (q : R.Carrier) (i : Nat)
    (hi : i + 1 < n) (f : GroupRing n R) :
    EqGR (mulGR (oneMinusExpNegAlpha i hi) (qDemazure q i hi f))
         (addGR (smulGR (R.add R.one (R.neg q)) f)
                (mulGR (qMinusExpNegAlpha q i hi) (reflGR i hi f))) := by
  intro mu
  unfold qDemazure qMinusExpNegAlpha
  rw [mulGR_add_right _ _ _ mu, coeff_addGR, mulGR_smul_right _ _ _ mu,
      coeff_smulGR, demazure_numerator i hi f mu, coeff_addGR, coeff_negGR,
      R.left_distrib, ring_mul_neg]
  rw [mulGR_smul_right _ _ _ mu, coeff_smulGR, oneMinusExpNegAlpha,
      mulGR_add_left _ _ _ mu, coeff_addGR, mulGR_one_left _ mu,
      mulGR_neg_left _ _ mu, coeff_negGR, R.left_distrib, ring_mul_neg]
  rw [coeff_addGR, coeff_smulGR, mulGR_add_left _ _ _ mu, coeff_addGR,
      coeff_mulGR_monomial_left, weightNeg_zero, weightAdd_zero,
      mulGR_neg_left _ _ mu, coeff_negGR]
  rw [R.add_assoc]
  congr 1
  let X := coeff (mulGR (basisExp (weightNeg (simpleRoot i hi))) (reflGR i hi f)) mu
  let Y := coeff (reflGR i hi f) mu
  change R.add (R.neg (R.mul (R.add R.one (R.neg q)) X))
               (R.add (R.mul q Y) (R.neg (R.mul q X))) =
         R.add (R.mul q Y) (R.neg X)
  rw [ring_right_distrib, R.one_mul, ring_neg_mul, ring_neg_add, ring_neg_neg]
  rw [R.add_comm (R.mul q Y) (R.neg (R.mul q X)), ← R.add_assoc,
      R.add_assoc (R.neg X) (R.mul q X) (R.neg (R.mul q X)),
      ring_add_right_neg, ring_add_zero, R.add_comm]

/-! ## Section 6: Specializations, Classical Demazure Laws, Hecke Quadratic & Far Commutativity -/

private theorem demazure_congr {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    {f g : GroupRing n R} (h : EqGR f g) :
    EqGR (demazure i hi f) (demazure i hi g) := by
  apply cancel_oneMinusExpNegAlpha i hi
  refine eqGR_trans (demazure_numerator i hi f) (eqGR_trans ?_ (eqGR_symm (demazure_numerator i hi g)))
  exact addGR_congr h (negGR_congr (mulGR_congr_right _ (reflGR_congr i hi h)))

private theorem demazure_add {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f g : GroupRing n R) :
    EqGR (demazure i hi (addGR f g)) (addGR (demazure i hi f) (demazure i hi g)) := by
  apply cancel_oneMinusExpNegAlpha i hi
  intro mu
  rw [demazure_numerator i hi (addGR f g) mu, mulGR_add_right _ _ _ mu]
  simp only [coeff_addGR, coeff_negGR]
  rw [demazure_numerator i hi f mu, demazure_numerator i hi g mu]
  simp only [coeff_addGR, coeff_negGR]
  rw [reflGR_add i hi f g |> mulGR_congr_right _ |> fun h => h mu,
      mulGR_add_right _ _ _ mu, coeff_addGR, ring_neg_add]
  exact ring_add_ac_swap R _ _ _ _

private theorem demazure_smul {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (c : R.Carrier) (f : GroupRing n R) :
    EqGR (demazure i hi (smulGR c f)) (smulGR c (demazure i hi f)) := by
  apply cancel_oneMinusExpNegAlpha i hi
  intro mu
  rw [demazure_numerator i hi (smulGR c f) mu, mulGR_smul_right _ _ _ mu,
      coeff_smulGR, demazure_numerator i hi f mu,
      coeff_addGR, coeff_negGR, coeff_addGR, coeff_negGR, coeff_smulGR,
      R.left_distrib, ring_mul_neg]
  congr 1
  congr 1
  rw [reflGR_smul i hi c f |> mulGR_congr_right _ |> fun h => h mu,
      mulGR_smul_right _ _ _ mu, coeff_smulGR]

private theorem qDemazure_zero {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) :
    EqGR (qDemazure R.zero i hi f) (demazure i hi f) := by
  intro mu
  unfold qDemazure
  rw [coeff_addGR, coeff_smulGR, coeff_smulGR, ring_neg_zero, ring_add_zero,
      R.one_mul, ring_zero_mul, ring_add_zero]

private theorem qDemazure_one {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) :
    EqGR (qDemazure R.one i hi f) (reflGR i hi f) := by
  intro mu
  unfold qDemazure
  rw [coeff_addGR, coeff_smulGR, coeff_smulGR, ring_add_right_neg,
      ring_zero_mul, R.one_mul, R.zero_add]

private theorem oneMinusExpNegAlpha_mul_reflGR {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (h : GroupRing n R) :
    EqGR (mulGR (oneMinusExpNegAlpha i hi) (reflGR i hi h))
         (mulGR (negGR (basisExp (weightNeg (simpleRoot i hi))))
                (reflGR i hi (mulGR (oneMinusExpNegAlpha i hi) h))) := by
  have h1 : EqGR (reflGR i hi (oneMinusExpNegAlpha (R := R) i hi))
                 (addGR (basisExp (weightZero n)) (negGR (basisExp (simpleRoot i hi)))) := by
    unfold oneMinusExpNegAlpha
    refine eqGR_trans (reflGR_add i hi _ _) (addGR_congr ?_ ?_)
    · have hz := reflGR_basisExp (R := R) i hi (weightZero n); rw [simpleRefl_zero] at hz; exact hz
    · refine eqGR_trans (reflGR_neg i hi _) (negGR_congr ?_)
      have hs := reflGR_basisExp (R := R) i hi (weightNeg (simpleRoot i hi))
      rw [simpleRefl_neg, simpleRefl_simpleRoot, weightNeg_neg] at hs
      exact hs
  have h2 : EqGR (mulGR (negGR (basisExp (weightNeg (simpleRoot i hi))))
                        (reflGR i hi (oneMinusExpNegAlpha (R := R) i hi)))
                 (oneMinusExpNegAlpha (R := R) i hi) := by
    refine eqGR_trans (mulGR_congr_right _ h1) ?_
    intro mu
    rw [mulGR_add_right _ _ _ mu, coeff_addGR,
        mulGR_neg_left _ _ mu, coeff_negGR, mulGR_one_right _ mu,
        mulGR_neg_left _ _ mu, coeff_negGR, mulGR_neg_right _ _ mu, coeff_negGR, ring_neg_neg,
        mulGR_basisExp_basisExp _ _ mu, weightNeg_add_self,
        oneMinusExpNegAlpha, coeff_addGR, coeff_negGR, R.add_comm]
  refine eqGR_trans (eqGR_symm (mulGR_congr_left _ h2)) ?_
  refine eqGR_trans (mulGR_assoc _ _ _) ?_
  exact mulGR_congr_right _ (eqGR_symm (reflGR_mul i hi _ _))

private theorem reflGR_demazure {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) :
    EqGR (reflGR i hi (demazure i hi f)) (demazure i hi f) := by
  apply cancel_oneMinusExpNegAlpha i hi
  refine eqGR_trans (oneMinusExpNegAlpha_mul_reflGR i hi (demazure i hi f)) ?_
  refine eqGR_trans (mulGR_congr_right _ (reflGR_congr i hi (demazure_numerator i hi f))) ?_
  refine eqGR_trans ?_ (eqGR_symm (demazure_numerator i hi f))
  intro mu
  rw [reflGR_add i hi _ _ |> mulGR_congr_right _ |> fun h => h mu,
      mulGR_add_right _ _ _ mu, coeff_addGR,
      mulGR_neg_left _ _ mu, coeff_negGR,
      reflGR_neg i hi _ |> mulGR_congr_right _ |> fun h => h mu,
      mulGR_neg_left _ _ mu, coeff_negGR, mulGR_neg_right _ _ mu, coeff_negGR, ring_neg_neg]
  rw [reflGR_mul i hi _ _ |> mulGR_congr_right _ |> fun h => h mu]
  have hsr : EqGR (reflGR i hi (basisExp (R := R) (weightNeg (simpleRoot i hi))))
                  (basisExp (R := R) (simpleRoot i hi)) := by
    have hs := reflGR_basisExp (R := R) i hi (weightNeg (simpleRoot i hi))
    rw [simpleRefl_neg, simpleRefl_simpleRoot, weightNeg_neg] at hs
    exact hs
  have hterm2 : EqGR (mulGR (basisExp (weightNeg (simpleRoot i hi)))
                            (mulGR (reflGR i hi (basisExp (weightNeg (simpleRoot i hi))))
                                   (reflGR i hi (reflGR i hi f)))) f := by
    refine eqGR_trans (mulGR_congr_right _ (mulGR_congr_left _ hsr)) ?_
    refine eqGR_trans (mulGR_congr_right _ (mulGR_congr_right _ (reflGR_invol i hi f))) ?_
    refine eqGR_trans (eqGR_symm (mulGR_assoc _ _ _)) ?_
    refine eqGR_trans (mulGR_congr_left _ (mulGR_basisExp_basisExp _ _)) ?_
    rw [weightNeg_add_self]
    exact mulGR_one_left f
  rw [hterm2 mu, coeff_addGR, coeff_negGR, R.add_comm]

private theorem demazure_of_reflGR_eq {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    {f : GroupRing n R} (hinv : EqGR (reflGR i hi f) f) :
    EqGR (demazure i hi f) f := by
  apply cancel_oneMinusExpNegAlpha i hi
  intro mu
  rw [demazure_numerator i hi f mu, coeff_addGR, coeff_negGR,
      mulGR_congr_right _ hinv mu,
      oneMinusExpNegAlpha, mulGR_add_left _ _ _ mu, coeff_addGR,
      mulGR_one_left _ mu, mulGR_neg_left _ _ mu, coeff_negGR]

private theorem qDemazure_of_reflGR_eq {n : Nat} {R : CRing} (q : R.Carrier) (i : Nat)
    (hi : i + 1 < n) {f : GroupRing n R} (hinv : EqGR (reflGR i hi f) f) :
    EqGR (qDemazure q i hi f) f := by
  have hd := demazure_of_reflGR_eq i hi hinv
  intro mu
  unfold qDemazure
  rw [coeff_addGR, coeff_smulGR, coeff_smulGR, hd mu, hinv mu,
      ← ring_right_distrib, R.add_assoc, R.add_left_neg, ring_add_zero, R.one_mul]

private theorem demazure_demazure {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) :
    EqGR (demazure i hi (demazure i hi f)) (demazure i hi f) :=
  demazure_of_reflGR_eq i hi (reflGR_demazure i hi f)

private theorem demazure_reflGR {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) :
    EqGR (demazure i hi (reflGR i hi f))
         (addGR (addGR f (reflGR i hi f)) (negGR (demazure i hi f))) := by
  apply cancel_oneMinusExpNegAlpha i hi
  intro mu
  rw [demazure_numerator i hi (reflGR i hi f) mu, coeff_addGR, coeff_negGR,
      mulGR_congr_right _ (reflGR_invol i hi f) mu]
  rw [mulGR_add_right _ _ _ mu, coeff_addGR, mulGR_add_right _ _ _ mu, coeff_addGR,
      mulGR_neg_right _ _ mu, coeff_negGR, demazure_numerator i hi f mu,
      coeff_addGR, coeff_negGR, ring_neg_add, ring_neg_neg]
  rw [oneMinusExpNegAlpha, mulGR_add_left _ _ _ mu, mulGR_add_left _ _ _ mu,
      coeff_addGR, coeff_addGR, mulGR_one_left _ mu, mulGR_one_left _ mu,
      mulGR_neg_left _ _ mu, mulGR_neg_left _ _ mu, coeff_negGR, coeff_negGR]
  let F := coeff f mu
  let SF := coeff (reflGR i hi f) mu
  let XF := coeff (mulGR (basisExp (weightNeg (simpleRoot i hi))) f) mu
  let XSF := coeff (mulGR (basisExp (weightNeg (simpleRoot i hi))) (reflGR i hi f)) mu
  change R.add SF (R.neg XF) =
    R.add (R.add (R.add F (R.neg XF)) (R.add SF (R.neg XSF))) (R.add (R.neg F) XSF)
  rw [ring_add_ac_swap R (R.add F (R.neg XF)) (R.add SF (R.neg XSF)) (R.neg F) XSF]
  have h1 : R.add (R.add F (R.neg XF)) (R.neg F) = R.neg XF := by
    rw [R.add_comm F (R.neg XF), R.add_assoc, ring_add_right_neg, ring_add_zero]
  have h2 : R.add (R.add SF (R.neg XSF)) XSF = SF := by
    rw [R.add_assoc, R.add_left_neg, ring_add_zero]
  rw [h1, h2, R.add_comm]

private theorem qDemazure_quad {n : Nat} {R : CRing} (q : R.Carrier) (i : Nat)
    (hi : i + 1 < n) (f : GroupRing n R) :
    EqGR (qDemazure q i hi (qDemazure q i hi f))
         (addGR (smulGR (R.add R.one (R.neg q)) (qDemazure q i hi f))
                (smulGR q f)) := by
  let a := R.add R.one (R.neg q)
  have h1 : EqGR (demazure i hi (qDemazure q i hi f))
                 (addGR (smulGR a (demazure i hi f))
                        (smulGR q (addGR (addGR f (reflGR i hi f)) (negGR (demazure i hi f))))) := by
    unfold qDemazure
    refine eqGR_trans (demazure_add i hi _ _) (addGR_congr ?_ ?_)
    · exact eqGR_trans (demazure_smul i hi a _) (smulGR_congr a (demazure_demazure i hi f))
    · exact eqGR_trans (demazure_smul i hi q _) (smulGR_congr q (demazure_reflGR i hi f))
  have h2 : EqGR (reflGR i hi (qDemazure q i hi f))
                 (addGR (smulGR a (demazure i hi f)) (smulGR q f)) := by
    unfold qDemazure
    refine eqGR_trans (reflGR_add i hi _ _) (addGR_congr ?_ ?_)
    · exact eqGR_trans (reflGR_smul i hi a _) (smulGR_congr a (reflGR_demazure i hi f))
    · exact eqGR_trans (reflGR_smul i hi q _) (smulGR_congr q (reflGR_invol i hi f))
  intro mu
  change coeff (addGR (smulGR a (demazure i hi (qDemazure q i hi f)))
                      (smulGR q (reflGR i hi (qDemazure q i hi f)))) mu = _
  rw [coeff_addGR, coeff_smulGR, coeff_smulGR, h1 mu, h2 mu]
  rw [coeff_addGR, coeff_smulGR, coeff_smulGR, coeff_addGR, coeff_addGR, coeff_negGR]
  rw [coeff_addGR, coeff_smulGR, coeff_smulGR]
  unfold qDemazure
  rw [coeff_addGR, coeff_smulGR, coeff_smulGR, coeff_addGR, coeff_smulGR, coeff_smulGR]
  let D := coeff (demazure i hi f) mu
  let F := coeff f mu
  let S := coeff (reflGR i hi f) mu
  change R.add (R.mul a (R.add (R.mul a D) (R.mul q (R.add (R.add F S) (R.neg D)))))
               (R.mul q (R.add (R.mul a D) (R.mul q F))) =
         R.add (R.mul a (R.add (R.mul a D) (R.mul q S))) (R.mul q F)
  have haq : R.add (R.mul a q) (R.mul q q) = q := by
    rw [← ring_right_distrib, R.add_assoc, R.add_left_neg, ring_add_zero, R.one_mul]
  rw [R.left_distrib, R.left_distrib, R.left_distrib, R.left_distrib, ring_mul_neg,
      R.left_distrib, R.left_distrib, ring_mul_neg]
  rw [← R.mul_assoc a q F, ← R.mul_assoc a q S, ← R.mul_assoc a q D,
      ← R.mul_assoc q a D, R.mul_comm q a]
  rw [R.add_assoc (R.mul a (R.mul a D)),
      R.add_assoc (R.add (R.mul (R.mul a q) F) (R.mul (R.mul a q) S)),
      ← R.add_assoc (R.neg (R.mul (R.mul a q) D)) (R.mul (R.mul a q) D),
      R.add_left_neg, R.zero_add]
  rw [R.add_assoc (R.mul (R.mul a q) F) (R.mul (R.mul a q) S) (R.mul q (R.mul q F)),
      R.add_comm (R.mul (R.mul a q) S) (R.mul q (R.mul q F)),
      ← R.add_assoc (R.mul (R.mul a q) F) (R.mul q (R.mul q F)),
      ← R.mul_assoc q q F, ← ring_right_distrib R (R.mul a q) (R.mul q q) F, haq]
  rw [R.add_comm (R.mul q F) (R.mul (R.mul a q) S), ← R.add_assoc, R.mul_assoc a q S,
      ← R.left_distrib]

private theorem qDemazure_far_comm {n : Nat} {R : CRing} (q : R.Carrier) (i j : Nat)
    (hi : i + 1 < n) (hj : j + 1 < n) (hfar : i + 2 ≤ j) (f : GroupRing n R) :
    EqGR (qDemazure q i hi (qDemazure q j hj f))
         (qDemazure q j hj (qDemazure q i hi f)) := by
  let dx : GroupRing n R := oneMinusExpNegAlpha i hi
  let dy : GroupRing n R := oneMinusExpNegAlpha j hj
  let qx : GroupRing n R := qMinusExpNegAlpha q i hi
  let qy : GroupRing n R := qMinusExpNegAlpha q j hj
  let a := R.add R.one (R.neg q)
  have hsi_dy : EqGR (reflGR i hi dy) dy := by
    unfold dy oneMinusExpNegAlpha
    refine eqGR_trans (reflGR_add i hi _ _) (addGR_congr ?_ ?_)
    · have hz := reflGR_basisExp (R := R) i hi (weightZero n); rw [simpleRefl_zero] at hz; exact hz
    · refine eqGR_trans (reflGR_neg i hi _) (negGR_congr ?_)
      have hs := reflGR_basisExp (R := R) i hi (weightNeg (simpleRoot j hj))
      rw [simpleRefl_neg, simpleRefl_far_root_left i j hi hj hfar] at hs
      exact hs
  have hsj_dx : EqGR (reflGR j hj dx) dx := by
    unfold dx oneMinusExpNegAlpha
    refine eqGR_trans (reflGR_add j hj _ _) (addGR_congr ?_ ?_)
    · have hz := reflGR_basisExp (R := R) j hj (weightZero n); rw [simpleRefl_zero] at hz; exact hz
    · refine eqGR_trans (reflGR_neg j hj _) (negGR_congr ?_)
      have hs := reflGR_basisExp (R := R) j hj (weightNeg (simpleRoot i hi))
      rw [simpleRefl_neg, simpleRefl_far_root_right i j hi hj hfar] at hs
      exact hs
  have hsi_qy : EqGR (reflGR i hi qy) qy := by
    unfold qy qMinusExpNegAlpha
    refine eqGR_trans (reflGR_add i hi _ _) (addGR_congr ?_ ?_)
    · have hz := reflGR_monomial (R := R) i hi (weightZero n) q; rw [simpleRefl_zero] at hz; exact hz
    · refine eqGR_trans (reflGR_neg i hi _) (negGR_congr ?_)
      have hs := reflGR_basisExp (R := R) i hi (weightNeg (simpleRoot j hj))
      rw [simpleRefl_neg, simpleRefl_far_root_left i j hi hj hfar] at hs
      exact hs
  have hsj_qx : EqGR (reflGR j hj qx) qx := by
    unfold qx qMinusExpNegAlpha
    refine eqGR_trans (reflGR_add j hj _ _) (addGR_congr ?_ ?_)
    · have hz := reflGR_monomial (R := R) j hj (weightZero n) q; rw [simpleRefl_zero] at hz; exact hz
    · refine eqGR_trans (reflGR_neg j hj _) (negGR_congr ?_)
      have hs := reflGR_basisExp (R := R) j hj (weightNeg (simpleRoot i hi))
      rw [simpleRefl_neg, simpleRefl_far_root_right i j hi hj hfar] at hs
      exact hs
  have expand_ij : EqGR (mulGR dy (mulGR dx (qDemazure q i hi (qDemazure q j hj f))))
      (addGR (addGR (smulGR (R.mul a a) f) (smulGR a (mulGR qy (reflGR j hj f))))
             (addGR (smulGR a (mulGR qx (reflGR i hi f)))
                    (mulGR (mulGR qx qy) (reflGR i hi (reflGR j hj f))))) := by
    refine eqGR_trans (mulGR_congr_right dy (qDemazure_numerator q i hi _)) ?_
    refine eqGR_trans (mulGR_add_right dy _ _) (addGR_congr ?_ ?_)
    · refine eqGR_trans (mulGR_smul_right a dy _) ?_
      refine eqGR_trans (smulGR_congr a (qDemazure_numerator q j hj f)) ?_
      intro mu
      simp only [coeff_smulGR, coeff_addGR, R.left_distrib, R.mul_assoc]
      rfl
    · have hcomm1 : EqGR (mulGR dy (mulGR qx (reflGR i hi (qDemazure q j hj f))))
                         (mulGR qx (reflGR i hi (mulGR dy (qDemazure q j hj f)))) := by
        refine eqGR_trans (eqGR_symm (mulGR_assoc dy qx _)) ?_
        refine eqGR_trans (mulGR_congr_left _ (mulGR_comm dy qx)) ?_
        refine eqGR_trans (mulGR_assoc qx dy _) ?_
        refine mulGR_congr_right qx ?_
        refine eqGR_trans (eqGR_symm (mulGR_congr_left _ hsi_dy)) ?_
        exact eqGR_symm (reflGR_mul i hi dy _)
      refine eqGR_trans hcomm1 ?_
      refine eqGR_trans (mulGR_congr_right qx (reflGR_congr i hi (qDemazure_numerator q j hj f))) ?_
      refine eqGR_trans (mulGR_congr_right qx (reflGR_add i hi _ _)) ?_
      refine eqGR_trans (mulGR_add_right qx _ _) (addGR_congr ?_ ?_)
      · refine eqGR_trans (mulGR_congr_right qx (reflGR_smul i hi a f)) ?_
        exact mulGR_smul_right a qx _
      · refine eqGR_trans (mulGR_congr_right qx (reflGR_mul i hi qy _)) ?_
        refine eqGR_trans (mulGR_congr_right qx (mulGR_congr_left _ hsi_qy)) ?_
        exact eqGR_symm (mulGR_assoc qx qy _)
  have expand_ji : EqGR (mulGR dx (mulGR dy (qDemazure q j hj (qDemazure q i hi f))))
      (addGR (addGR (smulGR (R.mul a a) f) (smulGR a (mulGR qx (reflGR i hi f))))
             (addGR (smulGR a (mulGR qy (reflGR j hj f)))
                    (mulGR (mulGR qy qx) (reflGR j hj (reflGR i hi f))))) := by
    refine eqGR_trans (mulGR_congr_right dx (qDemazure_numerator q j hj _)) ?_
    refine eqGR_trans (mulGR_add_right dx _ _) (addGR_congr ?_ ?_)
    · refine eqGR_trans (mulGR_smul_right a dx _) ?_
      refine eqGR_trans (smulGR_congr a (qDemazure_numerator q i hi f)) ?_
      intro mu
      simp only [coeff_smulGR, coeff_addGR, R.left_distrib, R.mul_assoc]
      rfl
    · have hcomm2 : EqGR (mulGR dx (mulGR qy (reflGR j hj (qDemazure q i hi f))))
                         (mulGR qy (reflGR j hj (mulGR dx (qDemazure q i hi f)))) := by
        refine eqGR_trans (eqGR_symm (mulGR_assoc dx qy _)) ?_
        refine eqGR_trans (mulGR_congr_left _ (mulGR_comm dx qy)) ?_
        refine eqGR_trans (mulGR_assoc qy dx _) ?_
        refine mulGR_congr_right qy ?_
        refine eqGR_trans (eqGR_symm (mulGR_congr_left _ hsj_dx)) ?_
        exact eqGR_symm (reflGR_mul j hj dx _)
      refine eqGR_trans hcomm2 ?_
      refine eqGR_trans (mulGR_congr_right qy (reflGR_congr j hj (qDemazure_numerator q i hi f))) ?_
      refine eqGR_trans (mulGR_congr_right qy (reflGR_add j hj _ _)) ?_
      refine eqGR_trans (mulGR_add_right qy _ _) (addGR_congr ?_ ?_)
      · refine eqGR_trans (mulGR_congr_right qy (reflGR_smul j hj a f)) ?_
        exact mulGR_smul_right a qy _
      · refine eqGR_trans (mulGR_congr_right qy (reflGR_mul j hj qx _)) ?_
        refine eqGR_trans (mulGR_congr_right qy (mulGR_congr_left _ hsj_qx)) ?_
        exact eqGR_symm (mulGR_assoc qy qx _)
  apply cancel_oneMinusExpNegAlpha i hi
  apply cancel_oneMinusExpNegAlpha j hj
  have hswap : EqGR (mulGR dy (mulGR dx (qDemazure q j hj (qDemazure q i hi f))))
                    (mulGR dx (mulGR dy (qDemazure q j hj (qDemazure q i hi f)))) :=
    eqGR_trans (eqGR_symm (mulGR_assoc dy dx _))
      (eqGR_trans (mulGR_congr_left _ (mulGR_comm dy dx)) (mulGR_assoc dx dy _))
  refine eqGR_trans expand_ij (eqGR_trans ?_ (eqGR_symm (eqGR_trans hswap expand_ji)))
  have hscomm : EqGR (reflGR i hi (reflGR j hj f)) (reflGR j hj (reflGR i hi f)) := by
    intro mu; rw [coeff_reflGR, coeff_reflGR, coeff_reflGR, coeff_reflGR,
                  simpleRefl_far_comm i j hi hj hfar]
  have hlast : EqGR (mulGR (mulGR qx qy) (reflGR i hi (reflGR j hj f)))
                    (mulGR (mulGR qy qx) (reflGR j hj (reflGR i hi f))) :=
    eqGR_trans (mulGR_congr_left _ (mulGR_comm qx qy)) (mulGR_congr_right _ hscomm)
  intro mu
  rw [coeff_addGR, coeff_addGR, coeff_addGR, coeff_addGR, coeff_addGR, coeff_addGR, hlast mu]
  exact ring_add_ac_swap R _ _ _ _

private theorem demazure_far_comm {n : Nat} {R : CRing} (i j : Nat)
    (hi : i + 1 < n) (hj : j + 1 < n) (hfar : i + 2 ≤ j) (f : GroupRing n R) :
    EqGR (demazure i hi (demazure j hj f))
         (demazure j hj (demazure i hi f)) := by
  have hq := qDemazure_far_comm R.zero i j hi hj hfar f
  have h1 : EqGR (qDemazure R.zero i hi (qDemazure R.zero j hj f))
                 (demazure i hi (demazure j hj f)) :=
    eqGR_trans (qDemazure_zero i hi _) (demazure_congr i hi (qDemazure_zero j hj f))
  have h2 : EqGR (qDemazure R.zero j hj (qDemazure R.zero i hi f))
                 (demazure j hj (demazure i hi f)) :=
    eqGR_trans (qDemazure_zero j hj _) (demazure_congr j hj (qDemazure_zero i hi f))
  exact eqGR_trans (eqGR_symm h1) (eqGR_trans hq h2)

/-! ## Section 7: Type-A Braid Relation & `S_3`-invariance -/

private def polySym {n : Nat} {R : CRing} (q : R.Carrier) (x y : GroupRing n R) : GroupRing n R :=
  addGR
    (monomial (weightZero n) (R.add (R.add R.one (R.neg q)) (R.mul q q)))
    (addGR (negGR (smulGR q (addGR x y))) (smulGR q (mulGR x y)))

private theorem polySym_comm {n : Nat} {R : CRing} (q : R.Carrier) (x y : GroupRing n R) :
    EqGR (polySym q x y) (polySym q y x) :=
  addGR_congr (eqGR_refl _)
    (addGR_congr (negGR_congr (smulGR_congr q (addGR_comm x y)))
                 (smulGR_congr q (mulGR_comm x y)))

private theorem poly_id_identity {n : Nat} {R : CRing} (q : R.Carrier)
    (x y : GroupRing n R) :
    let oneG : GroupRing n R := basisExp (weightZero n)
    let a := R.add R.one (R.neg q)
    let dx := addGR oneG (negGR x)
    let dy := addGR oneG (negGR y)
    let dxy := addGR oneG (negGR (mulGR x y))
    let qx := addGR (monomial (weightZero n) q) (negGR x)
    let oneMinusQX := addGR oneG (negGR (smulGR q x))
    EqGR (addGR (smulGR (R.mul a a) dxy) (mulGR (mulGR qx oneMinusQX) dy))
         (mulGR dx (polySym q x y)) := by
  dsimp only
  let oneG : GroupRing n R := basisExp (weightZero n)
  let a := R.add R.one (R.neg q)
  let dx := addGR oneG (negGR x)
  let dy := addGR oneG (negGR y)
  let dxy := addGR oneG (negGR (mulGR x y))
  let qx := addGR (monomial (weightZero n) q) (negGR x)
  let oneMinusQX := addGR oneG (negGR (smulGR q x))
  let xy := mulGR x y
  let x2 := mulGR x x
  let x2y := mulGR x2 y
  have h1 : EqGR (mulGR qx oneMinusQX)
      (addGR (monomial (weightZero n) q)
             (addGR (negGR (smulGR (R.add R.one (R.mul q q)) x)) (smulGR q x2))) := by
    intro mu
    rw [mulGR_add_left _ _ _ mu, coeff_addGR,
        mulGR_add_right _ _ _ mu, coeff_addGR,
        mulGR_add_right _ _ _ mu, coeff_addGR,
        mulGR_one_right _ mu, mulGR_neg_right _ _ mu, coeff_negGR,
        mulGR_smul_right _ _ _ mu, coeff_smulGR,
        coeff_mulGR_monomial_left, weightNeg_zero, weightAdd_zero,
        mulGR_neg_left x oneG mu, coeff_negGR, mulGR_one_right x mu,
        mulGR_neg_left x (negGR (smulGR q x)) mu, coeff_negGR,
        mulGR_neg_right x (smulGR q x) mu, coeff_negGR, ring_neg_neg,
        mulGR_smul_right _ _ _ mu, coeff_smulGR]
    rw [coeff_addGR, coeff_addGR, coeff_negGR, coeff_smulGR, coeff_smulGR]
    rw [ring_right_distrib, R.one_mul, ring_neg_add, R.mul_assoc]
    rw [R.add_assoc, R.add_comm (R.neg (coeff x mu)) (R.mul q (coeff x2 mu)),
        R.add_comm (R.mul q (coeff x2 mu)) (R.neg (coeff x mu)),
        ← R.add_assoc (R.neg (R.mul q (R.mul q (coeff x mu)))),
        R.add_comm (R.neg (R.mul q (R.mul q (coeff x mu)))) (R.neg (coeff x mu))]
  have h2 : EqGR (mulGR (mulGR qx oneMinusQX) dy)
      (addGR (addGR (monomial (weightZero n) q)
                    (addGR (negGR (smulGR (R.add R.one (R.mul q q)) x)) (smulGR q x2)))
             (addGR (negGR (smulGR q y))
                    (addGR (smulGR (R.add R.one (R.mul q q)) xy) (negGR (smulGR q x2y))))) := by
    refine eqGR_trans (mulGR_congr_left dy h1) ?_
    refine eqGR_trans (mulGR_add_right _ oneG (negGR y)) (addGR_congr (mulGR_one_right _) ?_)
    refine eqGR_trans (mulGR_neg_right _ y) ?_
    refine eqGR_trans (negGR_congr (mulGR_add_left _ _ y)) ?_
    intro mu
    rw [coeff_negGR, coeff_addGR, ring_neg_add,
        coeff_mulGR_monomial_left, weightNeg_zero, weightAdd_zero,
        mulGR_add_left _ _ y mu, coeff_addGR, ring_neg_add,
        mulGR_neg_left _ _ mu, coeff_negGR, ring_neg_neg,
        mulGR_smul_left _ _ _ mu, coeff_smulGR,
        mulGR_smul_left _ _ _ mu, coeff_smulGR]
    simp only [coeff_addGR, coeff_negGR, coeff_smulGR]
    rfl
  let c0 := R.add (R.add R.one (R.neg q)) (R.mul q q)
  have hLHS : EqGR (addGR (smulGR (R.mul a a) dxy) (mulGR (mulGR qx oneMinusQX) dy))
      (addGR (addGR (smulGR c0 oneG) (negGR (smulGR (R.add R.one (R.mul q q)) x)))
             (addGR (addGR (negGR (smulGR q y)) (smulGR (R.add q q) xy))
                    (addGR (smulGR q x2) (negGR (smulGR q x2y))))) := by
    refine eqGR_trans (addGR_congr (eqGR_refl _) h2) ?_
    intro mu
    have haa : R.mul a a = R.add (R.add R.one (R.neg (R.add q q))) (R.mul q q) := by
      unfold a
      rw [R.left_distrib, ring_right_distrib, ring_right_distrib, R.one_mul, ring_mul_one,
          ring_mul_neg, ring_neg_mul, R.one_mul, ring_mul_neg, ring_neg_neg, ring_neg_add]
      rw [R.add_assoc, ← R.add_assoc (R.neg q) (R.neg q) (R.mul q q), ← R.add_assoc]
    have hcoeff1 : R.add (R.mul a a) q = c0 := by
      unfold c0
      rw [haa, R.add_assoc, R.add_comm (R.mul q q) q, ← R.add_assoc,
          R.add_assoc R.one (R.neg (R.add q q)) q, ring_neg_add,
          R.add_assoc (R.neg q) (R.neg q) q, R.add_left_neg, ring_add_zero]
    have hcoeffXY : R.add (R.neg (R.mul a a)) (R.add R.one (R.mul q q)) = R.add q q := by
      rw [haa, ring_neg_add, ring_neg_add, ring_neg_neg,
          R.add_assoc (R.neg R.one) (R.add q q) (R.neg (R.mul q q)),
          R.add_assoc (R.neg R.one),
          R.add_assoc (R.add q q) (R.neg (R.mul q q)) (R.add R.one (R.mul q q)),
          ← R.add_assoc (R.neg (R.mul q q)) R.one (R.mul q q),
          R.add_comm (R.neg (R.mul q q)) R.one,
          R.add_assoc R.one (R.neg (R.mul q q)) (R.mul q q),
          R.add_left_neg, ring_add_zero,
          R.add_comm (R.add q q) R.one, ← R.add_assoc, R.add_left_neg, R.zero_add]
    simp only [dxy, coeff_addGR, coeff_smulGR, coeff_negGR, R.left_distrib, ring_mul_neg]
    have hmono : coeff (monomial (weightZero n) q) mu = R.mul q (coeff oneG mu) := by
      simp only [oneG, basisExp, coeff_monomial]
      cases weightEq (weightZero n) mu <;> simp [ring_mul_one, ring_mul_zero]
    rw [hmono]
    let O := coeff oneG mu
    let X := coeff x mu
    let Y := coeff y mu
    let XY := coeff xy mu
    let X2 := coeff x2 mu
    let X2Y := coeff x2y mu
    rw [← hcoeff1, ← hcoeffXY, ring_right_distrib R (R.mul a a) q O,
        ring_right_distrib R (R.neg (R.mul a a)) (R.add R.one (R.mul q q)) XY, ring_neg_mul]
    let t1 := R.mul (R.mul a a) O
    let t2 := R.neg (R.mul (R.mul a a) XY)
    let t3 := R.mul q O
    let t4 := R.neg (R.mul (R.add R.one (R.mul q q)) X)
    let t5 := R.mul q X2
    let t6 := R.neg (R.mul q Y)
    let t7 := R.mul (R.add R.one (R.mul q q)) XY
    let t8 := R.neg (R.mul q X2Y)
    change R.add (R.add t1 t2) (R.add (R.add t3 (R.add t4 t5)) (R.add t6 (R.add t7 t8))) =
           R.add (R.add (R.add t1 t3) t4) (R.add (R.add t6 (R.add t2 t7)) (R.add t5 t8))
    -- Normalize both sides to right-associated order: t1 + (t3 + (t4 + (t6 + (t2 + (t7 + (t5 + t8))))))
    rw [R.add_assoc t1 t2, R.add_assoc t3 (R.add t4 t5),
        R.add_assoc t4 t5]
    rw [ring_add_left_comm R t2 t3, ring_add_left_comm R t2 t4,
        ring_add_left_comm R t2 t5, ring_add_left_comm R t2 t6,
        ring_add_left_comm R t5 t6, ring_add_left_comm R t5 t2,
        ring_add_left_comm R t5 t7]
    rw [R.add_assoc (R.add t1 t3) t4, R.add_assoc t1 t3,
        R.add_assoc t6 (R.add t2 t7), R.add_assoc t2 t7]
  have hRHS : EqGR (mulGR dx (polySym q x y))
      (addGR (addGR (smulGR c0 oneG) (negGR (smulGR (R.add R.one (R.mul q q)) x)))
             (addGR (addGR (negGR (smulGR q y)) (smulGR (R.add q q) xy))
                    (addGR (smulGR q x2) (negGR (smulGR q x2y))))) := by
    intro mu
    unfold dx polySym
    rw [mulGR_add_left oneG (negGR x) _ mu, coeff_addGR, mulGR_one_left _ mu,
        mulGR_neg_left x _ mu, coeff_negGR]
    rw [mulGR_add_right x _ _ mu, coeff_addGR, coeff_addGR, coeff_addGR,
        mulGR_add_right x (negGR (smulGR q (addGR x y))) (smulGR q (mulGR x y)) mu, coeff_addGR,
        mulGR_comm x (monomial (weightZero n) _) mu, coeff_mulGR_monomial_left,
        weightNeg_zero, weightAdd_zero,
        mulGR_neg_right x (smulGR q (addGR x y)) mu, coeff_negGR, coeff_negGR,
        mulGR_smul_right q x (addGR x y) mu, coeff_smulGR, coeff_smulGR, coeff_smulGR,
        mulGR_add_right x x y mu, coeff_addGR, R.left_distrib,
        mulGR_smul_right q x xy mu, coeff_smulGR,
        eqGR_symm (mulGR_assoc x x y) mu]
    rw [coeff_addGR (mulGR x x) (mulGR x y), R.left_distrib q (coeff (mulGR x x) mu),
        ring_neg_add, ring_neg_add, ring_neg_add, ring_neg_neg]
    have hmono0 : coeff (monomial (weightZero n) c0) mu = R.mul c0 (coeff oneG mu) := by
      simp only [oneG, basisExp, coeff_monomial]
      cases weightEq (weightZero n) mu <;> simp [ring_mul_one, ring_mul_zero]
    rw [hmono0]
    simp only [coeff_addGR, coeff_smulGR, coeff_negGR]
    have hcoeffX : R.add (R.neg q) (R.neg c0) = R.neg (R.add R.one (R.mul q q)) := by
      unfold c0
      rw [ring_neg_add, ring_neg_add, ring_neg_neg, ring_neg_add]
      rw [R.add_comm (R.neg R.one) q, ← R.add_assoc (R.neg q) (R.add q (R.neg R.one)),
          ← R.add_assoc (R.neg q) q (R.neg R.one), R.add_left_neg, R.zero_add]
    let O := coeff oneG mu
    let X := coeff x mu
    let Y := coeff y mu
    let XY := coeff xy mu
    let X2 := coeff x2 mu
    let X2Y := coeff x2y mu
    rw [← ring_neg_mul R (R.add R.one (R.mul q q)) X, ← hcoeffX,
        ring_right_distrib R (R.neg q) (R.neg c0) X,
        ring_neg_mul, ring_neg_mul, ring_right_distrib R q q XY]
    let s1 := R.mul c0 O
    let s2 := R.neg (R.mul q X)
    let s3 := R.neg (R.mul q Y)
    let s4 := R.mul q XY
    let s5 := R.neg (R.mul c0 X)
    let s6 := R.mul q X2
    let s7 := R.mul q XY
    let s8 := R.neg (R.mul q X2Y)
    change R.add (R.add s1 (R.add (R.add s2 s3) s4)) (R.add s5 (R.add (R.add s6 s7) s8)) =
           R.add (R.add s1 (R.add s2 s5)) (R.add (R.add s3 (R.add s4 s7)) (R.add s6 s8))
    rw [R.add_assoc s1 (R.add (R.add s2 s3) s4), R.add_assoc s2 s3 s4, R.add_assoc s2 (R.add s3 s4), R.add_assoc s3 s4,
        R.add_assoc s6 s7 s8]
    rw [R.add_assoc s1 (R.add s2 s5), R.add_assoc s2 s5,
        R.add_assoc s3 (R.add s4 s7), R.add_assoc s4 s7]
    congr 1
    -- Remaining: s2 + (s3 + (s4 + (s5 + (s6 + (s7 + s8))))) = s2 + (s5 + (s3 + (s4 + (s7 + (s6 + s8)))))
    congr 1
    rw [ring_add_left_comm R s4 s5, ring_add_left_comm R s3 s5]
    congr 1; congr 1; congr 1
    exact ring_add_left_comm R s6 s7 s8
  exact eqGR_trans hLHS (eqGR_symm hRHS)

private theorem poly_si_identity {n : Nat} {R : CRing} (x y : GroupRing n R) :
    let oneG : GroupRing n R := basisExp (weightZero n)
    let dx := addGR oneG (negGR x)
    let dy := addGR oneG (negGR y)
    let dxy := addGR oneG (negGR (mulGR x y))
    EqGR (addGR dxy (negGR (mulGR x dy))) dx := by
  dsimp only
  intro mu
  rw [coeff_addGR, coeff_addGR, coeff_negGR, coeff_negGR,
      mulGR_add_right _ _ _ mu, coeff_addGR, mulGR_one_right _ mu,
      mulGR_neg_right _ _ mu, coeff_negGR, ring_neg_add, ring_neg_neg,
      R.add_assoc, ← R.add_assoc (R.neg (coeff (mulGR x y) mu)) (R.neg (coeff x mu)),
      R.add_comm (R.neg (coeff (mulGR x y) mu)) (R.neg (coeff x mu)),
      R.add_assoc (R.neg (coeff x mu)) (R.neg (coeff (mulGR x y) mu)),
      R.add_left_neg, ring_add_zero, coeff_addGR, coeff_negGR]

private theorem braid_expand_sym {n : Nat} {R : CRing} (q : R.Carrier)
    (i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n)
    (hsi_aj : simpleRefl i hi (simpleRoot j hj) = weightAdd (simpleRoot i hi) (simpleRoot j hj))
    (hsj_ai : simpleRefl j hj (simpleRoot i hi) = weightAdd (simpleRoot i hi) (simpleRoot j hj))
    (hsi_sum : simpleRefl i hi (weightAdd (simpleRoot i hi) (simpleRoot j hj)) = simpleRoot j hj)
    (hsj_sum : simpleRefl j hj (weightAdd (simpleRoot i hi) (simpleRoot j hj)) = simpleRoot i hi)
    (f : GroupRing n R) :
    let a := R.add R.one (R.neg q)
    let x := basisExp (weightNeg (simpleRoot i hi))
    let y := basisExp (weightNeg (simpleRoot j hj))
    let xy := mulGR x y
    let dx := oneMinusExpNegAlpha i hi
    let dy := oneMinusExpNegAlpha j hj
    let dxy := oneMinusExpNeg (weightAdd (simpleRoot i hi) (simpleRoot j hj))
    let dxdy := mulGR dx dy
    let qx := qMinusExpNegAlpha q i hi
    let qy := qMinusExpNegAlpha q j hj
    let qxy := addGR (monomial (weightZero n) q) (negGR xy)
    let P := mulGR (mulGR dx dx) (mulGR (mulGR dy dy) dxy)
    EqGR (mulGR P (qDemazure q i hi (qDemazure q j hj (qDemazure q i hi f))))
      (addGR
        (addGR
          (mulGR (smulGR a (mulGR dxdy (polySym q x y))) f)
          (addGR (mulGR (smulGR (R.mul a a) (mulGR qx dxdy)) (reflGR i hi f))
                 (mulGR (smulGR (R.mul a a) (mulGR qy dxdy)) (reflGR j hj f))))
        (addGR
          (addGR (mulGR (smulGR a (mulGR (mulGR qx qxy) dxdy)) (reflGR i hi (reflGR j hj f)))
                 (mulGR (smulGR a (mulGR (mulGR qy qxy) dxdy)) (reflGR j hj (reflGR i hi f))))
          (mulGR (mulGR (mulGR (mulGR qx qy) qxy) dxdy)
                 (reflGR i hi (reflGR j hj (reflGR i hi f)))))) := by
  dsimp only
  let a := R.add R.one (R.neg q)
  let x : GroupRing n R := basisExp (weightNeg (simpleRoot i hi))
  let y : GroupRing n R := basisExp (weightNeg (simpleRoot j hj))
  let xy := mulGR x y
  let dx : GroupRing n R := oneMinusExpNegAlpha i hi
  let dy : GroupRing n R := oneMinusExpNegAlpha j hj
  let dxy : GroupRing n R := oneMinusExpNeg (weightAdd (simpleRoot i hi) (simpleRoot j hj))
  let dxdy := mulGR dx dy
  let qx := qMinusExpNegAlpha q i hi
  let qy := qMinusExpNegAlpha q j hj
  let qxy := addGR (monomial (weightZero n) q) (negGR xy)
  let P := mulGR (mulGR dx dx) (mulGR (mulGR dy dy) dxy)
  have hxy_eq : EqGR xy (basisExp (weightNeg (weightAdd (simpleRoot i hi) (simpleRoot j hj)))) := by
    unfold xy x y
    rw [weightNeg_add]
    exact mulGR_basisExp_basisExp _ _
  have hdxy_eq : EqGR dxy (addGR (basisExp (weightZero n)) (negGR xy)) :=
    addGR_congr (eqGR_refl _) (negGR_congr (eqGR_symm hxy_eq))
  have hsi_y : EqGR (reflGR i hi y) xy := by
    refine eqGR_trans (reflGR_basisExp i hi _) ?_
    rw [simpleRefl_neg, hsi_aj]
    exact eqGR_symm hxy_eq
  have hsj_x : EqGR (reflGR j hj x) xy := by
    refine eqGR_trans (reflGR_basisExp j hj _) ?_
    rw [simpleRefl_neg, hsj_ai]
    exact eqGR_symm hxy_eq
  have hsi_xy : EqGR (reflGR i hi xy) y := by
    refine eqGR_trans (reflGR_congr i hi hxy_eq) ?_
    refine eqGR_trans (reflGR_basisExp i hi _) ?_
    rw [simpleRefl_neg, hsi_sum]; exact eqGR_refl _
  have hsj_xy : EqGR (reflGR j hj xy) x := by
    refine eqGR_trans (reflGR_congr j hj hxy_eq) ?_
    refine eqGR_trans (reflGR_basisExp j hj _) ?_
    rw [simpleRefl_neg, hsj_sum]; exact eqGR_refl _
  have hsi_dy : EqGR (reflGR i hi dy) dxy := by
    refine eqGR_trans (reflGR_add i hi _ _) ?_
    refine eqGR_trans (addGR_congr ?_ (eqGR_trans (reflGR_neg i hi _) (negGR_congr hsi_y))) (eqGR_symm hdxy_eq)
    have hz := reflGR_basisExp (R := R) i hi (weightZero n); rw [simpleRefl_zero] at hz; exact hz
  have hsj_dx : EqGR (reflGR j hj dx) dxy := by
    refine eqGR_trans (reflGR_add j hj _ _) ?_
    refine eqGR_trans (addGR_congr ?_ (eqGR_trans (reflGR_neg j hj _) (negGR_congr hsj_x))) (eqGR_symm hdxy_eq)
    have hz := reflGR_basisExp (R := R) j hj (weightZero n); rw [simpleRefl_zero] at hz; exact hz
  have hsi_dxy : EqGR (reflGR i hi dxy) dy := by
    refine eqGR_trans (reflGR_congr i hi hdxy_eq) ?_
    refine eqGR_trans (reflGR_add i hi _ _) (addGR_congr ?_ (eqGR_trans (reflGR_neg i hi _) (negGR_congr hsi_xy)))
    have hz := reflGR_basisExp (R := R) i hi (weightZero n); rw [simpleRefl_zero] at hz; exact hz
  have hsi_qy : EqGR (reflGR i hi qy) qxy := by
    refine eqGR_trans (reflGR_add i hi _ _) (addGR_congr ?_ (eqGR_trans (reflGR_neg i hi _) (negGR_congr hsi_y)))
    have hz := reflGR_monomial (R := R) i hi (weightZero n) q; rw [simpleRefl_zero] at hz; exact hz
  have hsj_qx : EqGR (reflGR j hj qx) qxy := by
    refine eqGR_trans (reflGR_add j hj _ _) (addGR_congr ?_ (eqGR_trans (reflGR_neg j hj _) (negGR_congr hsj_x)))
    have hz := reflGR_monomial (R := R) j hj (weightZero n) q; rw [simpleRefl_zero] at hz; exact hz
  have hsi_qxy : EqGR (reflGR i hi qxy) qy := by
    refine eqGR_trans (reflGR_add i hi _ _) (addGR_congr ?_ (eqGR_trans (reflGR_neg i hi _) (negGR_congr hsi_xy)))
    have hz := reflGR_monomial (R := R) i hi (weightZero n) q; rw [simpleRefl_zero] at hz; exact hz
  let oneMinusQX := addGR (basisExp (weightZero n)) (negGR (smulGR q x))
  have hnegx_si_qx : EqGR (mulGR (negGR x) (reflGR i hi qx)) oneMinusQX := by
    have hsi_qx : EqGR (reflGR i hi qx)
        (addGR (monomial (weightZero n) q) (negGR (basisExp (simpleRoot i hi)))) := by
      refine eqGR_trans (reflGR_add i hi _ _) (addGR_congr ?_ ?_)
      · have hz := reflGR_monomial (R := R) i hi (weightZero n) q; rw [simpleRefl_zero] at hz; exact hz
      · refine eqGR_trans (reflGR_neg i hi _) (negGR_congr ?_)
        have hs := reflGR_basisExp (R := R) i hi (weightNeg (simpleRoot i hi))
        rw [simpleRefl_neg, simpleRefl_simpleRoot, weightNeg_neg] at hs
        exact hs
    refine eqGR_trans (mulGR_congr_right _ hsi_qx) ?_
    intro mu
    rw [mulGR_add_right _ _ _ mu, coeff_addGR,
        mulGR_neg_left x (monomial (weightZero n) q) mu, coeff_negGR,
        mulGR_comm x (monomial (weightZero n) q) mu, coeff_mulGR_monomial_left,
        weightNeg_zero, weightAdd_zero,
        mulGR_neg_left x (negGR (basisExp (simpleRoot i hi))) mu, coeff_negGR,
        mulGR_neg_right x (basisExp (simpleRoot i hi)) mu, coeff_negGR,
        ring_neg_neg, mulGR_basisExp_basisExp _ _ mu, weightNeg_add_self,
        coeff_addGR, coeff_negGR, coeff_smulGR, R.add_comm]
  -- Helper: pull `dxy * s_j(g) = s_j(dx * g)`
  have hdxy_sj : ∀ g : GroupRing n R,
      EqGR (mulGR dxy (reflGR j hj g)) (reflGR j hj (mulGR dx g)) := fun g =>
    eqGR_trans (mulGR_congr_left _ (eqGR_symm hsj_dx)) (eqGR_symm (reflGR_mul j hj dx g))
  -- Helper: pull `dxy * s_i(g) = s_i(dy * g)`
  have hdxy_si : ∀ g : GroupRing n R,
      EqGR (mulGR dxy (reflGR i hi g)) (reflGR i hi (mulGR dy g)) := fun g =>
    eqGR_trans (mulGR_congr_left _ (eqGR_symm hsi_dy)) (eqGR_symm (reflGR_mul i hi dy g))
  -- Helper: pull `dy * s_i(g) = s_i(dxy * g)`
  have hdy_si : ∀ g : GroupRing n R,
      EqGR (mulGR dy (reflGR i hi g)) (reflGR i hi (mulGR dxy g)) := fun g =>
    eqGR_trans (mulGR_congr_left _ (eqGR_symm hsi_dxy)) (eqGR_symm (reflGR_mul i hi dxy g))
  -- Step 1: Eliminate outer T_i
  have hP1 : EqGR (mulGR P (qDemazure q i hi (qDemazure q j hj (qDemazure q i hi f))))
      (addGR (mulGR (smulGR a (mulGR dx (mulGR (mulGR dy dy) dxy))) (qDemazure q j hj (qDemazure q i hi f)))
             (mulGR (mulGR qx (mulGR dx (mulGR (mulGR dy dy) dxy))) (reflGR i hi (qDemazure q j hj (qDemazure q i hi f))))) := by
    have hPsplit : EqGR P (mulGR (mulGR dx (mulGR (mulGR dy dy) dxy)) dx) := by
      unfold P
      refine eqGR_trans (mulGR_assoc dx dx _) ?_
      refine eqGR_trans (mulGR_congr_right dx (mulGR_comm dx _)) ?_
      exact eqGR_symm (mulGR_assoc dx _ dx)
    refine eqGR_trans (mulGR_congr_left _ hPsplit) ?_
    refine eqGR_trans (mulGR_assoc _ dx _) ?_
    refine eqGR_trans (mulGR_congr_right _ (qDemazure_numerator q i hi _)) ?_
    refine eqGR_trans (mulGR_add_right _ _ _) (addGR_congr ?_ ?_)
    · exact eqGR_trans (mulGR_smul_right a _ _) (eqGR_symm (mulGR_smul_left a _ _))
    · refine eqGR_trans (eqGR_symm (mulGR_assoc _ qx _)) ?_
      exact mulGR_congr_left _ (mulGR_comm _ qx)
  -- Step 2: Expand Branch 1
  have hB1 : EqGR (mulGR (smulGR a (mulGR dx (mulGR (mulGR dy dy) dxy))) (qDemazure q j hj (qDemazure q i hi f)))
      (addGR (addGR (mulGR (smulGR (R.mul a (R.mul a a)) (mulGR dy dxy)) f)
                    (mulGR (smulGR (R.mul a a) (mulGR qx (mulGR dy dxy))) (reflGR i hi f)))
             (addGR (mulGR (smulGR (R.mul a a) (mulGR qy dxdy)) (reflGR j hj f))
                    (mulGR (smulGR a (mulGR (mulGR qy qxy) dxdy)) (reflGR j hj (reflGR i hi f))))) := by
    have hsplit1 : EqGR (mulGR dx (mulGR (mulGR dy dy) dxy)) (mulGR (mulGR dx (mulGR dy dxy)) dy) := by
      refine eqGR_trans (mulGR_congr_right dx (mulGR_assoc dy dy dxy)) ?_
      refine eqGR_trans (mulGR_congr_right dx (mulGR_comm dy (mulGR dy dxy))) ?_
      exact eqGR_symm (mulGR_assoc dx (mulGR dy dxy) dy)
    refine eqGR_trans (mulGR_smul_left a _ _) ?_
    refine eqGR_trans (smulGR_congr a (mulGR_congr_left _ hsplit1)) ?_
    refine eqGR_trans (smulGR_congr a (mulGR_assoc _ dy _)) ?_
    refine eqGR_trans (smulGR_congr a (mulGR_congr_right _ (qDemazure_numerator q j hj _))) ?_
    refine eqGR_trans (smulGR_congr a (mulGR_add_right _ _ _)) ?_
    refine eqGR_trans (smulGR_add a _ _) (addGR_congr ?_ ?_)
    · -- Sub-branch 1a: a * (dx * (dy * dxy)) * (a * T_i f)
      have hsub1a : EqGR (mulGR (mulGR dx (mulGR dy dxy)) (smulGR a (qDemazure q i hi f)))
          (smulGR a (mulGR (mulGR dy dxy) (mulGR dx (qDemazure q i hi f)))) := by
        refine eqGR_trans (mulGR_smul_right a _ _) (smulGR_congr a ?_)
        exact eqGR_trans (mulGR_congr_left _ (mulGR_comm dx (mulGR dy dxy))) (mulGR_assoc (mulGR dy dxy) dx _)
      refine eqGR_trans (smulGR_congr a hsub1a) ?_
      refine eqGR_trans (smulGR_congr a (smulGR_congr a (mulGR_congr_right _ (qDemazure_numerator q i hi f)))) ?_
      refine eqGR_trans (smulGR_congr a (smulGR_congr a (mulGR_add_right _ _ _))) ?_
      intro mu
      simp only [coeff_smulGR, coeff_addGR, R.left_distrib]
      congr 1
      · rw [mulGR_smul_right _ _ _ mu, coeff_smulGR, mulGR_smul_left _ _ _ mu, coeff_smulGR]
        change R.mul a (R.mul a (R.mul a _)) = R.mul (R.mul a (R.mul a a)) _
        rw [R.mul_assoc, R.mul_assoc]
      · rw [mulGR_smul_left _ _ _ mu, coeff_smulGR,
            eqGR_symm (mulGR_assoc (mulGR dy dxy) qx _) mu,
            mulGR_congr_left _ (mulGR_comm (mulGR dy dxy) qx) mu, R.mul_assoc]
    · -- Sub-branch 1b: a * (dx * (dy * dxy)) * (qy * s_j(T_i f))
      have hsub1b : EqGR (mulGR (mulGR dx (mulGR dy dxy)) (mulGR qy (reflGR j hj (qDemazure q i hi f))))
          (mulGR (mulGR qy dxdy) (mulGR dxy (reflGR j hj (qDemazure q i hi f)))) := by
        have hre : EqGR (mulGR dx (mulGR dy dxy)) (mulGR dxdy dxy) := eqGR_symm (mulGR_assoc dx dy dxy)
        refine eqGR_trans (mulGR_congr_left _ hre) ?_
        refine eqGR_trans (mulGR_assoc dxdy dxy _) ?_
        refine eqGR_trans (mulGR_congr_right dxdy (eqGR_symm (mulGR_assoc dxy qy _))) ?_
        refine eqGR_trans (mulGR_congr_right dxdy (mulGR_congr_left _ (mulGR_comm dxy qy))) ?_
        refine eqGR_trans (mulGR_congr_right dxdy (mulGR_assoc qy dxy _)) ?_
        refine eqGR_trans (eqGR_symm (mulGR_assoc dxdy qy _)) ?_
        exact mulGR_congr_left _ (mulGR_comm dxdy qy)
      refine eqGR_trans (smulGR_congr a hsub1b) ?_
      refine eqGR_trans (smulGR_congr a (mulGR_congr_right _ (hdxy_sj _))) ?_
      refine eqGR_trans (smulGR_congr a (mulGR_congr_right _ (reflGR_congr j hj (qDemazure_numerator q i hi f)))) ?_
      refine eqGR_trans (smulGR_congr a (mulGR_congr_right _ (reflGR_add j hj _ _))) ?_
      refine eqGR_trans (smulGR_congr a (mulGR_add_right _ _ _)) ?_
      intro mu
      rw [coeff_smulGR, coeff_addGR, R.left_distrib, coeff_addGR]
      congr 1
      · rw [mulGR_congr_right _ (reflGR_smul j hj a f) mu, mulGR_smul_right a _ _ mu,
            coeff_smulGR, mulGR_smul_left _ _ _ mu, coeff_smulGR, R.mul_assoc]
      · rw [mulGR_congr_right _ (reflGR_mul j hj qx _) mu,
            mulGR_congr_right _ (mulGR_congr_left _ hsj_qx) mu,
            eqGR_symm (mulGR_assoc (mulGR qy dxdy) qxy _) mu,
            mulGR_congr_left _ (mulGR_assoc qy dxdy qxy) mu,
            mulGR_congr_left _ (mulGR_congr_right qy (mulGR_comm dxdy qxy)) mu,
            mulGR_congr_left _ (eqGR_symm (mulGR_assoc qy qxy dxdy)) mu,
            mulGR_smul_left a _ _ mu, coeff_smulGR]
  -- Step 3: Expand Branch 2
  have hB2 : EqGR (mulGR (mulGR qx (mulGR dx (mulGR (mulGR dy dy) dxy))) (reflGR i hi (qDemazure q j hj (qDemazure q i hi f))))
      (addGR (addGR (mulGR (smulGR a (mulGR (mulGR qx oneMinusQX) (mulGR dy dy))) f)
                    (negGR (mulGR (smulGR (R.mul a a) (mulGR (mulGR x qx) (mulGR dy dy))) (reflGR i hi f))))
             (addGR (mulGR (smulGR a (mulGR (mulGR qx qxy) dxdy)) (reflGR i hi (reflGR j hj f)))
                    (mulGR (mulGR (mulGR (mulGR qx qy) qxy) dxdy)
                           (reflGR i hi (reflGR j hj (reflGR i hi f)))))) := by
    have hsplit2 : EqGR (mulGR qx (mulGR dx (mulGR (mulGR dy dy) dxy)))
                        (mulGR (mulGR qx (mulGR dx (mulGR dy dy))) dxy) := by
      refine eqGR_trans (mulGR_congr_right qx (eqGR_symm (mulGR_assoc dx (mulGR dy dy) dxy))) ?_
      exact eqGR_symm (mulGR_assoc qx (mulGR dx (mulGR dy dy)) dxy)
    refine eqGR_trans (mulGR_congr_left _ hsplit2) ?_
    refine eqGR_trans (mulGR_assoc _ dxy _) ?_
    refine eqGR_trans (mulGR_congr_right _ (hdxy_si _)) ?_
    refine eqGR_trans (mulGR_congr_right _ (reflGR_congr i hi (qDemazure_numerator q j hj _))) ?_
    refine eqGR_trans (mulGR_congr_right _ (reflGR_add i hi _ _)) ?_
    refine eqGR_trans (mulGR_add_right _ _ _) (addGR_congr ?_ ?_)
    · -- Sub-branch 2a: (qx * (dx * (dy * dy))) * s_i(a * T_i f)
      have hsub2a : EqGR (mulGR (mulGR qx (mulGR dx (mulGR dy dy))) (reflGR i hi (smulGR a (qDemazure q i hi f))))
          (smulGR a (mulGR (mulGR qx (mulGR dy dy)) (mulGR dx (reflGR i hi (qDemazure q i hi f))))) := by
        refine eqGR_trans (mulGR_congr_right _ (reflGR_smul i hi a _)) ?_
        refine eqGR_trans (mulGR_smul_right a _ _) (smulGR_congr a ?_)
        refine eqGR_trans (mulGR_congr_left _ (mulGR_congr_right qx (mulGR_comm dx (mulGR dy dy)))) ?_
        refine eqGR_trans (mulGR_congr_left _ (eqGR_symm (mulGR_assoc qx (mulGR dy dy) dx))) ?_
        exact mulGR_assoc (mulGR qx (mulGR dy dy)) dx _
      refine eqGR_trans hsub2a ?_
      refine eqGR_trans (smulGR_congr a (mulGR_congr_right _ (oneMinusExpNegAlpha_mul_reflGR i hi _))) ?_
      refine eqGR_trans (smulGR_congr a (mulGR_congr_right _ (mulGR_congr_right _ (reflGR_congr i hi (qDemazure_numerator q i hi f))))) ?_
      refine eqGR_trans (smulGR_congr a (mulGR_congr_right _ (mulGR_congr_right _ (reflGR_add i hi _ _)))) ?_
      refine eqGR_trans (smulGR_congr a (mulGR_congr_right _ (mulGR_add_right _ _ _))) ?_
      refine eqGR_trans (smulGR_congr a (mulGR_add_right _ _ _)) ?_
      intro mu
      rw [coeff_smulGR, coeff_addGR, R.left_distrib, R.add_comm, coeff_addGR]
      congr 1
      · -- f term: a * (qx * dy^2) * ((-x) * s_i(qx * s_i f)) = a * (qx * oneMinusQX * dy^2) * f
        have hfterm : EqGR (mulGR (mulGR qx (mulGR dy dy))
                                  (mulGR (negGR x) (reflGR i hi (mulGR qx (reflGR i hi f)))))
                           (mulGR (mulGR (mulGR qx oneMinusQX) (mulGR dy dy)) f) := by
          refine eqGR_trans (mulGR_congr_right _ (mulGR_congr_right _ (reflGR_mul i hi qx _))) ?_
          refine eqGR_trans (mulGR_congr_right _ (mulGR_congr_right _ (mulGR_congr_right _ (reflGR_invol i hi f)))) ?_
          refine eqGR_trans (mulGR_congr_right _ (eqGR_symm (mulGR_assoc (negGR x) (reflGR i hi qx) f))) ?_
          refine eqGR_trans (mulGR_congr_right _ (mulGR_congr_left f hnegx_si_qx)) ?_
          refine eqGR_trans (eqGR_symm (mulGR_assoc (mulGR qx (mulGR dy dy)) oneMinusQX f)) ?_
          refine mulGR_congr_left f ?_
          refine eqGR_trans (mulGR_assoc qx (mulGR dy dy) oneMinusQX) ?_
          refine eqGR_trans (mulGR_congr_right qx (mulGR_comm (mulGR dy dy) oneMinusQX)) ?_
          exact eqGR_symm (mulGR_assoc qx oneMinusQX (mulGR dy dy))
        rw [hfterm mu, mulGR_smul_left a _ _ mu, coeff_smulGR]
      · -- s_i(f) term: a * (qx * dy^2) * ((-x) * s_i(a * f)) = -(a^2 * (x * qx) * dy^2) * s_i(f)
        have hsiterm : EqGR (mulGR (mulGR qx (mulGR dy dy))
                                   (mulGR (negGR x) (reflGR i hi (smulGR a f))))
                            (negGR (smulGR a (mulGR (mulGR (mulGR x qx) (mulGR dy dy)) (reflGR i hi f)))) := by
          refine eqGR_trans (mulGR_congr_right _ (mulGR_congr_right _ (reflGR_smul i hi a f))) ?_
          refine eqGR_trans (mulGR_congr_right _ (mulGR_smul_right a (negGR x) _)) ?_
          refine eqGR_trans (mulGR_smul_right a _ _) ?_
          refine eqGR_trans (smulGR_congr a (mulGR_congr_right _ (mulGR_neg_left x _))) ?_
          refine eqGR_trans (smulGR_congr a (mulGR_neg_right _ _)) ?_
          refine eqGR_trans (smulGR_neg a _) ?_
          refine negGR_congr (smulGR_congr a ?_)
          refine eqGR_trans (eqGR_symm (mulGR_assoc (mulGR qx (mulGR dy dy)) x _)) ?_
          refine mulGR_congr_left _ ?_
          refine eqGR_trans (mulGR_comm (mulGR qx (mulGR dy dy)) x) ?_
          exact eqGR_symm (mulGR_assoc x qx (mulGR dy dy))
        rw [hsiterm mu, coeff_negGR, coeff_smulGR, ring_mul_neg,
            coeff_negGR, mulGR_smul_left _ _ _ mu, coeff_smulGR, R.mul_assoc]
    · -- Sub-branch 2b: (qx * (dx * (dy * dy))) * s_i(qy * s_j(T_i f))
      have hsub2b : EqGR (mulGR (mulGR qx (mulGR dx (mulGR dy dy)))
                                (reflGR i hi (mulGR qy (reflGR j hj (qDemazure q i hi f)))))
          (mulGR (mulGR (mulGR qx qxy) dxdy) (mulGR dy (reflGR i hi (reflGR j hj (qDemazure q i hi f))))) := by
        refine eqGR_trans (mulGR_congr_right _ (reflGR_mul i hi qy _)) ?_
        refine eqGR_trans (mulGR_congr_right _ (mulGR_congr_left _ hsi_qy)) ?_
        have hre2 : EqGR (mulGR qx (mulGR dx (mulGR dy dy))) (mulGR (mulGR qx dxdy) dy) := by
          refine eqGR_trans (mulGR_congr_right qx (eqGR_symm (mulGR_assoc dx dy dy))) ?_
          exact eqGR_symm (mulGR_assoc qx dxdy dy)
        refine eqGR_trans (mulGR_congr_left _ hre2) ?_
        refine eqGR_trans (mulGR_assoc (mulGR qx dxdy) dy _) ?_
        refine eqGR_trans (mulGR_congr_right _ (eqGR_symm (mulGR_assoc dy qxy _))) ?_
        refine eqGR_trans (mulGR_congr_right _ (mulGR_congr_left _ (mulGR_comm dy qxy))) ?_
        refine eqGR_trans (mulGR_congr_right _ (mulGR_assoc qxy dy _)) ?_
        refine eqGR_trans (eqGR_symm (mulGR_assoc (mulGR qx dxdy) qxy _)) ?_
        refine mulGR_congr_left _ ?_
        refine eqGR_trans (mulGR_assoc qx dxdy qxy) ?_
        refine eqGR_trans (mulGR_congr_right qx (mulGR_comm dxdy qxy)) ?_
        exact eqGR_symm (mulGR_assoc qx qxy dxdy)
      refine eqGR_trans hsub2b ?_
      refine eqGR_trans (mulGR_congr_right _ (hdy_si _)) ?_
      refine eqGR_trans (mulGR_congr_right _ (reflGR_congr i hi (hdxy_sj _))) ?_
      refine eqGR_trans (mulGR_congr_right _ (reflGR_congr i hi (reflGR_congr j hj (qDemazure_numerator q i hi f)))) ?_
      refine eqGR_trans (mulGR_congr_right _ (reflGR_congr i hi (reflGR_add j hj _ _))) ?_
      refine eqGR_trans (mulGR_congr_right _ (reflGR_add i hi _ _)) ?_
      refine eqGR_trans (mulGR_add_right _ _ _) (addGR_congr ?_ ?_)
      · refine eqGR_trans (mulGR_congr_right _ (reflGR_congr i hi (reflGR_smul j hj a f))) ?_
        refine eqGR_trans (mulGR_congr_right _ (reflGR_smul i hi a _)) ?_
        exact eqGR_trans (mulGR_smul_right a _ _) (eqGR_symm (mulGR_smul_left a _ _))
      · refine eqGR_trans (mulGR_congr_right _ (reflGR_congr i hi (reflGR_mul j hj qx _))) ?_
        refine eqGR_trans (mulGR_congr_right _ (reflGR_congr i hi (mulGR_congr_left _ hsj_qx))) ?_
        refine eqGR_trans (mulGR_congr_right _ (reflGR_mul i hi qxy _)) ?_
        refine eqGR_trans (mulGR_congr_right _ (mulGR_congr_left _ hsi_qxy)) ?_
        refine eqGR_trans (eqGR_symm (mulGR_assoc (mulGR (mulGR qx qxy) dxdy) qy _)) ?_
        refine mulGR_congr_left _ ?_
        refine eqGR_trans (mulGR_assoc (mulGR qx qxy) dxdy qy) ?_
        refine eqGR_trans (mulGR_congr_right (mulGR qx qxy) (mulGR_comm dxdy qy)) ?_
        refine eqGR_trans (eqGR_symm (mulGR_assoc (mulGR qx qxy) qy dxdy)) ?_
        refine mulGR_congr_left dxdy ?_
        refine eqGR_trans (mulGR_assoc qx qxy qy) ?_
        refine eqGR_trans (mulGR_congr_right qx (mulGR_comm qxy qy)) ?_
        exact eqGR_symm (mulGR_assoc qx qy qxy)
  -- Step 4: Combine Branch 1 and Branch 2 and apply poly_id_identity + poly_si_identity
  have hf_comb : EqGR
      (addGR (mulGR (smulGR (R.mul a (R.mul a a)) (mulGR dy dxy)) f)
             (mulGR (smulGR a (mulGR (mulGR qx oneMinusQX) (mulGR dy dy))) f))
      (mulGR (smulGR a (mulGR dxdy (polySym q x y))) f) := by
    refine eqGR_trans (eqGR_symm (mulGR_add_left _ _ f)) (mulGR_congr_left f ?_)
    have hcoeff : EqGR
        (addGR (smulGR (R.mul a (R.mul a a)) (mulGR dy dxy))
               (smulGR a (mulGR (mulGR qx oneMinusQX) (mulGR dy dy))))
        (smulGR a (mulGR dy (addGR (smulGR (R.mul a a) dxy) (mulGR (mulGR qx oneMinusQX) dy)))) := by
      intro mu
      rw [coeff_addGR, coeff_smulGR, coeff_smulGR, coeff_smulGR,
          mulGR_add_right dy _ _ mu, coeff_addGR,
          mulGR_smul_right (R.mul a a) dy dxy mu, coeff_smulGR]
      rw [R.left_distrib a (R.mul (R.mul a a) (coeff (mulGR dy dxy) mu)), R.mul_assoc]
      congr 1
      congr 1
      refine (eqGR_trans ?_ (mulGR_comm (mulGR (mulGR qx oneMinusQX) dy) dy)) mu
      exact eqGR_symm (mulGR_assoc (mulGR qx oneMinusQX) dy dy)
    refine eqGR_trans hcoeff ?_
    refine smulGR_congr a ?_
    refine eqGR_trans (mulGR_congr_right dy (addGR_congr (smulGR_congr (R.mul a a) hdxy_eq) (eqGR_refl _))) ?_
    refine eqGR_trans (mulGR_congr_right dy (poly_id_identity q x y)) ?_
    refine eqGR_trans (eqGR_symm (mulGR_assoc dy dx (polySym q x y))) ?_
    exact mulGR_congr_left _ (mulGR_comm dy dx)
  have hsi_comb : EqGR
      (addGR (mulGR (smulGR (R.mul a a) (mulGR qx (mulGR dy dxy))) (reflGR i hi f))
             (negGR (mulGR (smulGR (R.mul a a) (mulGR (mulGR x qx) (mulGR dy dy))) (reflGR i hi f))))
      (mulGR (smulGR (R.mul a a) (mulGR qx dxdy)) (reflGR i hi f)) := by
    refine eqGR_trans (addGR_congr (eqGR_refl _) (eqGR_symm (mulGR_neg_left _ _))) ?_
    refine eqGR_trans (eqGR_symm (mulGR_add_left _ _ _)) (mulGR_congr_left _ ?_)
    have hcoeff : EqGR
        (addGR (smulGR (R.mul a a) (mulGR qx (mulGR dy dxy)))
               (negGR (smulGR (R.mul a a) (mulGR (mulGR x qx) (mulGR dy dy)))))
        (smulGR (R.mul a a) (mulGR (mulGR qx dy) (addGR dxy (negGR (mulGR x dy))))) := by
      intro mu
      rw [coeff_addGR, coeff_negGR, coeff_smulGR, coeff_smulGR, coeff_smulGR,
          mulGR_add_right _ _ _ mu, coeff_addGR, mulGR_neg_right _ _ mu, coeff_negGR]
      rw [R.left_distrib (R.mul a a), ring_mul_neg R (R.mul a a)]
      congr 1
      · congr 1
        exact (eqGR_symm (mulGR_assoc qx dy dxy)) mu
      · congr 1; congr 1
        have hre : EqGR (mulGR (mulGR x qx) (mulGR dy dy)) (mulGR (mulGR qx dy) (mulGR x dy)) := by
          refine eqGR_trans (mulGR_congr_left _ (mulGR_comm x qx)) ?_
          refine eqGR_trans (mulGR_assoc qx x (mulGR dy dy)) ?_
          refine eqGR_trans (mulGR_congr_right qx (eqGR_symm (mulGR_assoc x dy dy))) ?_
          refine eqGR_trans (mulGR_congr_right qx (mulGR_comm (mulGR x dy) dy)) ?_
          exact eqGR_symm (mulGR_assoc qx dy (mulGR x dy))
        exact hre mu
    refine eqGR_trans hcoeff ?_
    refine smulGR_congr (R.mul a a) ?_
    refine eqGR_trans (mulGR_congr_right _ (addGR_congr hdxy_eq (eqGR_refl _))) ?_
    refine eqGR_trans (mulGR_congr_right _ (poly_si_identity x y)) ?_
    refine eqGR_trans (mulGR_assoc qx dy dx) ?_
    exact mulGR_congr_right qx (mulGR_comm dy dx)
  refine eqGR_trans hP1 (eqGR_trans (addGR_congr hB1 hB2) ?_)
  intro mu
  have hfc := hf_comb mu
  have hsic := hsi_comb mu
  rw [coeff_addGR] at hfc hsic
  simp only [coeff_addGR]
  rw [← hfc, ← hsic]
  -- Pure AC rearrangement of the 8 summands!
  let u1 := coeff (mulGR (smulGR (R.mul a (R.mul a a)) (mulGR dy dxy)) f) mu
  let u2 := coeff (mulGR (smulGR (R.mul a a) (mulGR qx (mulGR dy dxy))) (reflGR i hi f)) mu
  let u3 := coeff (mulGR (smulGR (R.mul a a) (mulGR qy dxdy)) (reflGR j hj f)) mu
  let u4 := coeff (mulGR (smulGR a (mulGR (mulGR qy qxy) dxdy)) (reflGR j hj (reflGR i hi f))) mu
  let u5 := coeff (mulGR (smulGR a (mulGR (mulGR qx oneMinusQX) (mulGR dy dy))) f) mu
  let u6 := coeff (negGR (mulGR (smulGR (R.mul a a) (mulGR (mulGR x qx) (mulGR dy dy))) (reflGR i hi f))) mu
  let u7 := coeff (mulGR (smulGR a (mulGR (mulGR qx qxy) dxdy)) (reflGR i hi (reflGR j hj f))) mu
  let u8 := coeff (mulGR (mulGR (mulGR (mulGR qx qy) qxy) dxdy) (reflGR i hi (reflGR j hj (reflGR i hi f)))) mu
  change R.add (R.add (R.add u1 u2) (R.add u3 u4)) (R.add (R.add u5 u6) (R.add u7 u8)) =
         R.add (R.add (R.add u1 u5) (R.add (R.add u2 u6) u3)) (R.add (R.add u7 u4) u8)
  rw [ring_add_ac_swap R (R.add u1 u2) (R.add u3 u4) (R.add u5 u6) (R.add u7 u8)]
  rw [ring_add_ac_swap R u1 u2 u5 u6]
  rw [R.add_assoc (R.add u1 u5) (R.add u2 u6),
      R.add_assoc u3 u4 (R.add u7 u8),
      ← R.add_assoc u4 u7 u8, R.add_comm u4 u7,
      ← R.add_assoc (R.add u2 u6) u3 (R.add (R.add u7 u4) u8),
      ← R.add_assoc (R.add u1 u5) (R.add (R.add u2 u6) u3) (R.add (R.add u7 u4) u8)]

private theorem qDemazure_braid {n : Nat} {R : CRing} (q : R.Carrier) (i : Nat)
    (hi1 : i + 2 < n) (f : GroupRing n R) :
    let hi : i + 1 < n := Nat.lt_of_succ_lt hi1
    EqGR (qDemazure q i hi (qDemazure q (i + 1) hi1 (qDemazure q i hi f)))
         (qDemazure q (i + 1) hi1 (qDemazure q i hi (qDemazure q (i + 1) hi1 f))) := by
  dsimp only
  let hi : i + 1 < n := Nat.lt_of_succ_lt hi1
  let dx : GroupRing n R := oneMinusExpNegAlpha i hi
  let dy : GroupRing n R := oneMinusExpNegAlpha (i + 1) hi1
  let dxy : GroupRing n R := oneMinusExpNeg (weightAdd (simpleRoot i hi) (simpleRoot (i + 1) hi1))
  let P := mulGR (mulGR dx dx) (mulGR (mulGR dy dy) dxy)
  have hLHS := braid_expand_sym q i (i + 1) hi hi1
    (simpleRefl_adj_root_i i hi1)
    (simpleRefl_adj_root_i1 i hi1)
    (simpleRefl_adj_root_sum_i i hi1)
    (simpleRefl_adj_root_sum_i1 i hi1) f
  have hRHS := braid_expand_sym q (i + 1) i hi1 hi
    (by rw [weightAdd_comm]; exact simpleRefl_adj_root_i1 i hi1)
    (by rw [weightAdd_comm]; exact simpleRefl_adj_root_i i hi1)
    (by rw [weightAdd_comm]; exact simpleRefl_adj_root_sum_i1 i hi1)
    (by rw [weightAdd_comm]; exact simpleRefl_adj_root_sum_i i hi1) f
  have hPe : EqGR (mulGR P (qDemazure q i hi (qDemazure q (i + 1) hi1 (qDemazure q i hi f))))
                  (mulGR P (qDemazure q (i + 1) hi1 (qDemazure q i hi (qDemazure q (i + 1) hi1 f)))) := by
    have hPswap : EqGR (mulGR (mulGR dy dy) (mulGR (mulGR dx dx)
                          (oneMinusExpNeg (weightAdd (simpleRoot (i + 1) hi1) (simpleRoot i hi)))))
                       P := by
      rw [weightAdd_comm (simpleRoot (i + 1) hi1) (simpleRoot i hi)]
      unfold P
      refine eqGR_trans (eqGR_symm (mulGR_assoc (mulGR dy dy) (mulGR dx dx) dxy)) ?_
      refine eqGR_trans (mulGR_congr_left dxy (mulGR_comm (mulGR dy dy) (mulGR dx dx))) ?_
      exact mulGR_assoc (mulGR dx dx) (mulGR dy dy) dxy
    refine eqGR_trans hLHS (eqGR_trans ?_ (eqGR_symm (eqGR_trans (mulGR_congr_left _ (eqGR_symm hPswap)) hRHS)))
    let a := R.add R.one (R.neg q)
    let x : GroupRing n R := basisExp (weightNeg (simpleRoot i hi))
    let y : GroupRing n R := basisExp (weightNeg (simpleRoot (i + 1) hi1))
    let qx := qMinusExpNegAlpha q i hi
    let qy := qMinusExpNegAlpha q (i + 1) hi1
    let dxdy := mulGR dx dy
    let dydx := mulGR dy dx
    let qxy := addGR (monomial (weightZero n) q) (negGR (mulGR x y))
    let qyx := addGR (monomial (weightZero n) q) (negGR (mulGR y x))
    have hdxdy : EqGR dxdy dydx := mulGR_comm dx dy
    have hqxy : EqGR qxy qyx := addGR_congr (eqGR_refl _) (negGR_congr (mulGR_comm x y))
    have ht1 : EqGR (mulGR (smulGR a (mulGR dxdy (polySym q x y))) f)
                    (mulGR (smulGR a (mulGR dydx (polySym q y x))) f) :=
      mulGR_congr_left f (smulGR_congr a
        (eqGR_trans (mulGR_congr_left _ hdxdy) (mulGR_congr_right _ (polySym_comm q x y))))
    have ht2 : EqGR (mulGR (smulGR (R.mul a a) (mulGR qx dxdy)) (reflGR i hi f))
                    (mulGR (smulGR (R.mul a a) (mulGR qx dydx)) (reflGR i hi f)) :=
      mulGR_congr_left _ (smulGR_congr _ (mulGR_congr_right qx hdxdy))
    have ht3 : EqGR (mulGR (smulGR (R.mul a a) (mulGR qy dxdy)) (reflGR (i + 1) hi1 f))
                    (mulGR (smulGR (R.mul a a) (mulGR qy dydx)) (reflGR (i + 1) hi1 f)) :=
      mulGR_congr_left _ (smulGR_congr _ (mulGR_congr_right qy hdxdy))
    have ht4 : EqGR (mulGR (smulGR a (mulGR (mulGR qx qxy) dxdy)) (reflGR i hi (reflGR (i + 1) hi1 f)))
                    (mulGR (smulGR a (mulGR (mulGR qx qyx) dydx)) (reflGR i hi (reflGR (i + 1) hi1 f))) :=
      mulGR_congr_left _ (smulGR_congr a
        (eqGR_trans (mulGR_congr_left _ (mulGR_congr_right qx hqxy)) (mulGR_congr_right _ hdxdy)))
    have ht5 : EqGR (mulGR (smulGR a (mulGR (mulGR qy qxy) dxdy)) (reflGR (i + 1) hi1 (reflGR i hi f)))
                    (mulGR (smulGR a (mulGR (mulGR qy qyx) dydx)) (reflGR (i + 1) hi1 (reflGR i hi f))) :=
      mulGR_congr_left _ (smulGR_congr a
        (eqGR_trans (mulGR_congr_left _ (mulGR_congr_right qy hqxy)) (mulGR_congr_right _ hdxdy)))
    have hw0 : EqGR (reflGR i hi (reflGR (i + 1) hi1 (reflGR i hi f)))
                    (reflGR (i + 1) hi1 (reflGR i hi (reflGR (i + 1) hi1 f))) := by
      intro mu
      rw [coeff_reflGR, coeff_reflGR, coeff_reflGR, coeff_reflGR, coeff_reflGR, coeff_reflGR,
          simpleRefl_adj_braid i hi1]
    have ht6 : EqGR (mulGR (mulGR (mulGR (mulGR qx qy) qxy) dxdy)
                           (reflGR i hi (reflGR (i + 1) hi1 (reflGR i hi f))))
                    (mulGR (mulGR (mulGR (mulGR qy qx) qyx) dydx)
                           (reflGR (i + 1) hi1 (reflGR i hi (reflGR (i + 1) hi1 f)))) := by
      refine eqGR_trans (mulGR_congr_right _ hw0) (mulGR_congr_left _ ?_)
      refine eqGR_trans (mulGR_congr_right _ hdxdy) (mulGR_congr_left dydx ?_)
      exact eqGR_trans (mulGR_congr_left _ (mulGR_comm qx qy)) (mulGR_congr_right _ hqxy)
    exact addGR_congr
      (addGR_congr ht1 (eqGR_trans (addGR_comm _ _) (addGR_congr ht3 ht2)))
      (addGR_congr (eqGR_trans (addGR_comm _ _) (addGR_congr ht5 ht4)) ht6)
  -- Cancel P = dx * dx * dy * dy * dxy
  apply cancel_oneMinusExpNegSum i hi1
  apply cancel_oneMinusExpNegAlpha (i + 1) hi1
  apply cancel_oneMinusExpNegAlpha (i + 1) hi1
  apply cancel_oneMinusExpNegAlpha i hi
  apply cancel_oneMinusExpNegAlpha i hi
  have hPfold : ∀ g : GroupRing n R,
      EqGR (mulGR dx (mulGR dx (mulGR dy (mulGR dy (mulGR dxy g))))) (mulGR P g) := fun g => by
    unfold P
    refine eqGR_trans (eqGR_symm (mulGR_assoc dx dx _)) ?_
    refine eqGR_trans (mulGR_congr_right (mulGR dx dx) (eqGR_symm (mulGR_assoc dy dy _))) ?_
    refine eqGR_trans (mulGR_congr_right (mulGR dx dx) (eqGR_symm (mulGR_assoc (mulGR dy dy) dxy g))) ?_
    exact eqGR_symm (mulGR_assoc (mulGR dx dx) (mulGR (mulGR dy dy) dxy) g)
  exact eqGR_trans (hPfold _) (eqGR_trans hPe (eqGR_symm (hPfold _)))

private theorem demazure_braid {n : Nat} {R : CRing} (i : Nat) (hi1 : i + 2 < n)
    (f : GroupRing n R) :
    let hi : i + 1 < n := Nat.lt_of_succ_lt hi1
    EqGR (demazure i hi (demazure (i + 1) hi1 (demazure i hi f)))
         (demazure (i + 1) hi1 (demazure i hi (demazure (i + 1) hi1 f))) := by
  dsimp only
  let hi : i + 1 < n := Nat.lt_of_succ_lt hi1
  have hq := qDemazure_braid R.zero i hi1 f
  have h1 : EqGR (qDemazure R.zero i hi (qDemazure R.zero (i + 1) hi1 (qDemazure R.zero i hi f)))
                 (demazure i hi (demazure (i + 1) hi1 (demazure i hi f))) :=
    eqGR_trans (qDemazure_zero i hi _)
      (demazure_congr i hi (eqGR_trans (qDemazure_zero (i + 1) hi1 _)
        (demazure_congr (i + 1) hi1 (qDemazure_zero i hi f))))
  have h2 : EqGR (qDemazure R.zero (i + 1) hi1 (qDemazure R.zero i hi (qDemazure R.zero (i + 1) hi1 f)))
                 (demazure (i + 1) hi1 (demazure i hi (demazure (i + 1) hi1 f))) :=
    eqGR_trans (qDemazure_zero (i + 1) hi1 _)
      (demazure_congr (i + 1) hi1 (eqGR_trans (qDemazure_zero i hi _)
        (demazure_congr i hi (qDemazure_zero (i + 1) hi1 f))))
  exact eqGR_trans (eqGR_symm h1) (eqGR_trans hq h2)


end OMA.S_mo_109225

open OMA.S_mo_109225 in
theorem OMA.solution : type_of% @OMA.S_mo_109225.main := by
  intro R q n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi f => demazure_numerator i hi f
  · exact fun i hi f => qDemazure_numerator q i hi f
  · exact fun i hi f => ⟨qDemazure_zero i hi f, qDemazure_one i hi f⟩
  · exact fun i hi f =>
      ⟨reflGR_demazure i hi f,
       demazure_demazure i hi f,
       demazure_reflGR i hi f,
       fun hinv => ⟨demazure_of_reflGR_eq i hi hinv, qDemazure_of_reflGR_eq q i hi hinv⟩⟩
  · exact fun i hi f => qDemazure_quad q i hi f
  · exact fun i j hi hj hfar f =>
      ⟨demazure_far_comm i j hi hj hfar f, qDemazure_far_comm q i j hi hj hfar f⟩
  · intro i hi1 f
    let hi : i + 1 < n := Nat.lt_of_succ_lt hi1
    have hdb := demazure_braid (R := R) i hi1 f
    refine ⟨hdb, qDemazure_braid q i hi1 f, reflGR_demazure i hi _, ?_⟩
    exact eqGR_trans (reflGR_congr (i + 1) hi1 hdb)
      (eqGR_trans (reflGR_demazure (i + 1) hi1 _) (eqGR_symm hdb))

