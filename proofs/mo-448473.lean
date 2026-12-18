import OMAStatements.S_mo_448473

/-!
# Proof of MathOverflow 448473: Cotangent Complex of a Blowup

All helper definitions and lemmas are `private`. The sole exported declaration is
`OMA.solution : type_of% @OMA.S_mo_448473.main`.
-/

open OMA.S_mo_448473

/-! ## Section 1: Elementary Commutative Ring & Finite Sum Algebra -/

private theorem r_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_add_right_neg (R : CommRingData) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem r_mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_right_distrib (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_add_left_cancel (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply r_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, r_add_zero]

private theorem r_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_neg_unique (R : CommRingData) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply r_add_left_cancel R (a := a)
  rw [h, r_add_right_neg]

private theorem r_neg_zero (R : CommRingData) : R.neg R.zero = R.zero :=
  (r_neg_unique R (R.zero_add R.zero)).symm

private theorem r_neg_neg (R : CommRingData) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (r_neg_unique R (R.add_left_neg a)).symm

private theorem r_neg_add (R : CommRingData) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply r_neg_unique R
  rw [R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b), R.add_comm b (R.neg a),
      R.add_assoc (R.neg a) b (R.neg b), r_add_right_neg, r_add_zero, r_add_right_neg]

private theorem r_neg_mul_left (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply r_neg_unique R
  rw [← r_right_distrib, r_add_right_neg, r_zero_mul]

private theorem r_neg_mul_right (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_neg_mul_left, R.mul_comm]

private theorem r_sub_self (R : CommRingData) (a : R.Carrier) : rSub R a a = R.zero :=
  r_add_right_neg R a

private theorem r_sub_zero (R : CommRingData) (a : R.Carrier) : rSub R a R.zero = a := by
  unfold rSub
  rw [r_neg_zero, r_add_zero]

private theorem r_sub_eq_zero_iff (R : CommRingData) (a b : R.Carrier) :
    rSub R a b = R.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => R.add x b) h
    dsimp only [rSub] at h1
    rw [R.add_assoc, R.add_left_neg, r_add_zero, R.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact r_sub_self R a

private theorem r_neg_sub (R : CommRingData) (a b : R.Carrier) :
    R.neg (rSub R a b) = rSub R b a := by
  unfold rSub
  rw [r_neg_add, r_neg_neg, R.add_comm]

private theorem r_sub_add_sub (R : CommRingData) (a b c : R.Carrier) :
    R.add (rSub R a b) (rSub R b c) = rSub R a c := by
  unfold rSub
  rw [R.add_assoc, ← R.add_assoc (R.neg b) b (R.neg c), R.add_left_neg, R.zero_add]

private theorem hom_map_neg {A B : CommRingData} (φ : RingHomData A B) (a : A.Carrier) :
    φ.toFun (A.neg a) = B.neg (φ.toFun a) := by
  apply r_neg_unique B
  rw [← φ.map_add, r_add_right_neg, φ.map_zero]

private theorem hom_map_sub {A B : CommRingData} (φ : RingHomData A B) (a b : A.Carrier) :
    φ.toFun (rSub A a b) = rSub B (φ.toFun a) (φ.toFun b) := by
  unfold rSub
  rw [φ.map_add, hom_map_neg]

private theorem deriv_map_zero {A P : CommRingData} {ι : RingHomData A P}
    (D : Derivation A P ι) : D.toFun P.zero = P.zero := by
  have h := D.map_base A.zero
  rw [ι.map_zero] at h
  exact h

private theorem deriv_map_neg {A P : CommRingData} {ι : RingHomData A P}
    (D : Derivation A P ι) (x : P.Carrier) : D.toFun (P.neg x) = P.neg (D.toFun x) := by
  apply r_neg_unique P
  rw [← D.map_add, r_add_right_neg, deriv_map_zero]

private theorem deriv_map_sub {A P : CommRingData} {ι : RingHomData A P}
    (D : Derivation A P ι) (x y : P.Carrier) :
    D.toFun (rSub P x y) = rSub P (D.toFun x) (D.toFun y) := by
  unfold rSub
  rw [D.map_add, deriv_map_neg]

private theorem finSumR_congr (R : CommRingData) {r : Nat} (g1 g2 : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) (h : ∀ i : Fin r, i.val < k → g1 i = g2 i) :
    finSumR R g1 k hk = finSumR R g2 k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumR]
    rw [ih (Nat.le_of_succ_le hk) (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h ⟨k, hk⟩ (Nat.lt_succ_self k)]

private theorem finSumR_zero (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) (h : ∀ i : Fin r, i.val < k → g i = R.zero) :
    finSumR R g k hk = R.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumR]
    rw [ih (Nat.le_of_succ_le hk) (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h ⟨k, hk⟩ (Nat.lt_succ_self k), r_add_zero]

private theorem finSumR_add (R : CommRingData) {r : Nat} (g1 g2 : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) :
    finSumR R (fun i => R.add (g1 i) (g2 i)) k hk =
      R.add (finSumR R g1 k hk) (finSumR R g2 k hk) := by
  induction k with
  | zero => exact (r_add_zero R R.zero).symm
  | succ k ih =>
    dsimp [finSumR]
    rw [ih (Nat.le_of_succ_le hk), R.add_assoc, ← R.add_assoc (finSumR R g2 k _),
        R.add_comm (finSumR R g2 k _) (g1 ⟨k, hk⟩), R.add_assoc (g1 ⟨k, hk⟩), ← R.add_assoc]

private theorem finSumR_neg (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) :
    finSumR R (fun i => R.neg (g i)) k hk = R.neg (finSumR R g k hk) := by
  induction k with
  | zero => exact (r_neg_zero R).symm
  | succ k ih =>
    dsimp [finSumR]
    rw [ih (Nat.le_of_succ_le hk), r_neg_add]

private theorem finSumR_mul_left (R : CommRingData) (c : R.Carrier) {r : Nat}
    (g : Fin r → R.Carrier) (k : Nat) (hk : k ≤ r) :
    finSumR R (fun i => R.mul c (g i)) k hk = R.mul c (finSumR R g k hk) := by
  induction k with
  | zero => exact (r_mul_zero R c).symm
  | succ k ih =>
    dsimp [finSumR]
    rw [ih (Nat.le_of_succ_le hk), R.left_distrib]

private theorem finSumR_mul_right (R : CommRingData) {r : Nat}
    (g : Fin r → R.Carrier) (c : R.Carrier) (k : Nat) (hk : k ≤ r) :
    finSumR R (fun i => R.mul (g i) c) k hk = R.mul (finSumR R g k hk) c := by
  induction k with
  | zero => exact (r_zero_mul R c).symm
  | succ k ih =>
    dsimp [finSumR]
    rw [ih (Nat.le_of_succ_le hk), r_right_distrib]

private theorem finSumR_single (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) (j0 : Fin r) (hj0 : j0.val < k)
    (hzero : ∀ i : Fin r, i.val < k → i ≠ j0 → g i = R.zero) :
    finSumR R g k hk = g j0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    dsimp [finSumR]
    by_cases h : j0.val = k
    · have heq : (⟨k, hk⟩ : Fin r) = j0 := Fin.ext h.symm
      rw [finSumR_zero R g k (Nat.le_of_succ_le hk) (fun i hi =>
            hzero i (Nat.lt_succ_of_lt hi) (fun h' => by subst h'; omega)),
          heq, R.zero_add]
    · have hne : (⟨k, hk⟩ : Fin r) ≠ j0 := fun h' => h (congrArg Fin.val h').symm
      rw [ih (Nat.le_of_succ_le hk) (by omega) (fun i hi hni => hzero i (Nat.lt_succ_of_lt hi) hni),
          hzero ⟨k, hk⟩ (Nat.lt_succ_self k) hne, r_add_zero]

private theorem hom_map_finSumR {A B : CommRingData} (φ : RingHomData A B) {r : Nat}
    (g : Fin r → A.Carrier) (k : Nat) (hk : k ≤ r) :
    φ.toFun (finSumR A g k hk) = finSumR B (fun i => φ.toFun (g i)) k hk := by
  induction k with
  | zero => exact φ.map_zero
  | succ k ih =>
    dsimp [finSumR]
    rw [φ.map_add, ih (Nat.le_of_succ_le hk)]

private theorem deriv_map_finSumR {A P : CommRingData} {ι : RingHomData A P}
    (D : Derivation A P ι) {r : Nat} (g : Fin r → P.Carrier) (k : Nat) (hk : k ≤ r) :
    D.toFun (finSumR P g k hk) = finSumR P (fun i => D.toFun (g i)) k hk := by
  induction k with
  | zero => exact deriv_map_zero D
  | succ k ih =>
    dsimp [finSumR]
    rw [D.map_add, ih (Nat.le_of_succ_le hk)]

/-! ## Section 2: Ideal Calculus & Regular-Sequence Conormal Freeness (Part 1) -/

private theorem inIdealPrefix_add (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) {x y : R.Carrier}
    (hx : InIdealPrefix R g k hk x) (hy : InIdealPrefix R g k hk y) :
    InIdealPrefix R g k hk (R.add x y) := by
  rcases hx with ⟨cx, rfl⟩
  rcases hy with ⟨cy, rfl⟩
  refine ⟨fun j => R.add (cx j) (cy j), ?_⟩
  rw [← finSumR_add]
  apply finSumR_congr
  intro j _
  exact (r_right_distrib R (cx j) (cy j) (g j)).symm

private theorem inIdealPrefix_neg (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) {x : R.Carrier} (hx : InIdealPrefix R g k hk x) :
    InIdealPrefix R g k hk (R.neg x) := by
  rcases hx with ⟨cx, rfl⟩
  refine ⟨fun j => R.neg (cx j), ?_⟩
  rw [← finSumR_neg]
  apply finSumR_congr
  intro j _
  exact (r_neg_mul_left R (cx j) (g j)).symm

private theorem inIdealPrefix_sub (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) {x y : R.Carrier}
    (hx : InIdealPrefix R g k hk x) (hy : InIdealPrefix R g k hk y) :
    InIdealPrefix R g k hk (rSub R x y) :=
  inIdealPrefix_add R g k hk hx (inIdealPrefix_neg R g k hk hy)

private theorem inIdealPrefix_mono (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier)
    {k1 k2 : Nat} (h12 : k1 ≤ k2) (hk2 : k2 ≤ r) {x : R.Carrier}
    (hx : InIdealPrefix R g k1 (Nat.le_trans h12 hk2) x) :
    InIdealPrefix R g k2 hk2 x := by
  rcases hx with ⟨c, rfl⟩
  refine ⟨fun j => if j.val < k1 then c j else R.zero, ?_⟩
  induction k2 with
  | zero =>
    have hk1 : k1 = 0 := by omega
    subst hk1
    rfl
  | succ k2 ih =>
    by_cases hle : k1 ≤ k2
    · dsimp [finSumR]
      have hnot : ¬ (k2 < k1) := by omega
      rw [if_neg hnot, r_zero_mul, r_add_zero]
      exact ih hle (Nat.le_of_succ_le hk2)
    · have heq : k1 = k2 + 1 := by omega
      subst heq
      apply finSumR_congr
      intro j hj
      dsimp only
      rw [if_pos hj]

private theorem inIdealSq_zero (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier) :
    InIdealSq R g R.zero := by
  refine ⟨fun _ _ => R.zero, ?_⟩
  symm
  apply finSumR_zero
  intro i _
  apply finSumR_zero
  intro j _
  exact r_zero_mul R _

private theorem inIdealSq_add (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier)
    {x y : R.Carrier} (hx : InIdealSq R g x) (hy : InIdealSq R g y) :
    InIdealSq R g (R.add x y) := by
  rcases hx with ⟨ux, rfl⟩
  rcases hy with ⟨uy, rfl⟩
  refine ⟨fun i j => R.add (ux i j) (uy i j), ?_⟩
  rw [← finSumR_add]
  apply finSumR_congr
  intro i _
  rw [← finSumR_add]
  apply finSumR_congr
  intro j _
  exact (r_right_distrib R (ux i j) (uy i j) (R.mul (g i) (g j))).symm

private theorem inIdealSq_neg (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier)
    {x : R.Carrier} (hx : InIdealSq R g x) : InIdealSq R g (R.neg x) := by
  rcases hx with ⟨ux, rfl⟩
  refine ⟨fun i j => R.neg (ux i j), ?_⟩
  rw [← finSumR_neg]
  apply finSumR_congr
  intro i _
  rw [← finSumR_neg]
  apply finSumR_congr
  intro j _
  exact (r_neg_mul_left R (ux i j) (R.mul (g i) (g j))).symm

private theorem inIdealSq_mul_ideal (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier)
    {x y : R.Carrier} (hx : InIdeal R g x) (hy : InIdeal R g y) :
    InIdealSq R g (R.mul x y) := by
  rcases hx with ⟨cx, rfl⟩
  rcases hy with ⟨cy, rfl⟩
  refine ⟨fun i j => R.mul (cx i) (cy j), ?_⟩
  rw [← finSumR_mul_right]
  apply finSumR_congr
  intro i _
  rw [← finSumR_mul_left]
  apply finSumR_congr
  intro j _
  rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (g i) (cy j) (g j),
      R.mul_comm (g i) (cy j), R.mul_assoc (cy j) (g i) (g j), ← R.mul_assoc]

private theorem modJ2Rel_refl (P : CommRingData) {r : Nat} (g : Fin r → P.Carrier)
    (x : { z : P.Carrier // InIdeal P g z }) : ModJ2Rel P g x x := by
  unfold ModJ2Rel
  rw [r_sub_self]
  exact inIdealSq_zero P g

private theorem modJ2Rel_symm (P : CommRingData) {r : Nat} (g : Fin r → P.Carrier)
    {x y : { z : P.Carrier // InIdeal P g z }} (h : ModJ2Rel P g x y) : ModJ2Rel P g y x := by
  unfold ModJ2Rel at h ⊢
  rw [← r_neg_sub P x.val y.val]
  exact inIdealSq_neg P g h

private theorem modJ2Rel_trans (P : CommRingData) {r : Nat} (g : Fin r → P.Carrier)
    {x y z : { z : P.Carrier // InIdeal P g z }}
    (hxy : ModJ2Rel P g x y) (hyz : ModJ2Rel P g y z) : ModJ2Rel P g x z := by
  unfold ModJ2Rel at hxy hyz ⊢
  rw [← r_sub_add_sub P x.val y.val z.val]
  exact inIdealSq_add P g hxy hyz

private theorem conormal_eq_iff (P : CommRingData) {r : Nat} (g : Fin r → P.Carrier)
    (x y : { z : P.Carrier // InIdeal P g z }) :
    Quot.mk (ModJ2Rel P g) x = Quot.mk (ModJ2Rel P g) y ↔ ModJ2Rel P g x y := by
  constructor
  · intro h
    let Q : Conormal P g → Prop :=
      Quot.lift (fun z => ModJ2Rel P g x z) (fun z1 z2 hz =>
        propext ⟨fun h1 => modJ2Rel_trans P g h1 hz,
                 fun h2 => modJ2Rel_trans P g h2 (modJ2Rel_symm P g hz)⟩)
    have hQ : Q (Quot.mk (ModJ2Rel P g) x) = Q (Quot.mk (ModJ2Rel P g) y) := congrArg Q h
    have hxx : Q (Quot.mk (ModJ2Rel P g) x) := modJ2Rel_refl P g x
    rw [hQ] at hxx
    exact hxx
  · exact Quot.sound

private theorem modElem_eq_iff (B : CommRingData) (u x y : B.Carrier) :
    mkModElem B u x = mkModElem B u y ↔ ModElemRel B u x y := by
  have hrefl : ∀ a, ModElemRel B u a a := fun a => ⟨B.zero, by rw [r_sub_self, r_zero_mul]⟩
  have hsymm : ∀ {a b}, ModElemRel B u a b → ModElemRel B u b a := fun ⟨q, hq⟩ =>
    ⟨B.neg q, by rw [← r_neg_sub B _ _, hq, r_neg_mul_left]⟩
  have htrans : ∀ {a b c}, ModElemRel B u a b → ModElemRel B u b c → ModElemRel B u a c :=
    fun ⟨q1, h1⟩ ⟨q2, h2⟩ =>
      ⟨B.add q1 q2, by rw [← r_sub_add_sub B _ _ _, h1, h2, r_right_distrib]⟩
  constructor
  · intro h
    let Q : ModElem B u → Prop :=
      Quot.lift (fun z => ModElemRel B u x z) (fun z1 z2 hz =>
        propext ⟨fun h1 => htrans h1 hz, fun h2 => htrans h2 (hsymm hz)⟩)
    have hQ : Q (mkModElem B u x) = Q (mkModElem B u y) := congrArg Q h
    have hxx : Q (mkModElem B u x) := hrefl x
    rw [hQ] at hxx
    exact hxx
  · exact Quot.sound

/-- Core Regular-Sequence Conormal Freeness Theorem (first-principles induction on `k`):
if `(g_0, ..., g_{k-1})` is a regular sequence and `∑_{j < k} c_j g_j ∈ (g_0, ..., g_{k-1})^2`,
then `c_j ∈ (g_0, ..., g_{k-1})` for every `j < k`. -/
private theorem regSeq_conormal_free_prefix (P : CommRingData) {r : Nat} (g : Fin r → P.Carrier)
    (hreg : IsRegularSeq P g) :
    ∀ (k : Nat) (hk : k ≤ r) (c : Fin r → P.Carrier) (u : Fin r → Fin r → P.Carrier),
      finSumR P (fun j => P.mul (c j) (g j)) k hk =
        finSumR P (fun i =>
          finSumR P (fun j => P.mul (u i j) (P.mul (g i) (g j))) k hk) k hk →
      ∀ j : Fin r, j.val < k → InIdealPrefix P g k hk (c j) := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ j hj
    omega
  | succ k ih =>
    intro hk c u heq
    have hk' : k ≤ r := Nat.le_of_succ_le hk
    let gk : P.Carrier := g ⟨k, hk⟩
    -- Decompose the RHS double sum over (k+1) × (k+1) into:
    --   A (i < k, j < k) + B (cross terms with gk) + C (u k k * gk * gk).
    let A : P.Carrier :=
      finSumR P (fun i =>
        finSumR P (fun j => P.mul (u i j) (P.mul (g i) (g j))) k hk') k hk'
    let S1 : P.Carrier :=
      finSumR P (fun i => P.mul (u i ⟨k, hk⟩) (g i)) k hk'
    let S2 : P.Carrier :=
      finSumR P (fun j => P.mul (u ⟨k, hk⟩ j) (g j)) k hk'
    let y : P.Carrier := P.add (P.add S1 S2) (P.mul (u ⟨k, hk⟩ ⟨k, hk⟩) gk)
    have hRHS : finSumR P (fun i =>
          finSumR P (fun j => P.mul (u i j) (P.mul (g i) (g j))) (k + 1) hk) (k + 1) hk =
        P.add A (P.mul gk y) := by
      dsimp only [finSumR]
      rw [finSumR_add P
            (fun i => finSumR P (fun j => P.mul (u i j) (P.mul (g i) (g j))) k hk')
            (fun i => P.mul (u i ⟨k, hk⟩) (P.mul (g i) gk)) k hk']
      have hB1 : finSumR P (fun i => P.mul (u i ⟨k, hk⟩) (P.mul (g i) gk)) k hk' = P.mul gk S1 := by
        rw [← finSumR_mul_left]
        apply finSumR_congr
        intro i _
        rw [← P.mul_assoc, P.mul_comm (P.mul (u i ⟨k, hk⟩) (g i)) gk]
      have hB2 : finSumR P (fun j => P.mul (u ⟨k, hk⟩ j) (P.mul gk (g j))) k hk' = P.mul gk S2 := by
        rw [← finSumR_mul_left]
        apply finSumR_congr
        intro j _
        rw [← P.mul_assoc, P.mul_comm (u ⟨k, hk⟩ j) gk, P.mul_assoc]
      have hC : P.mul (u ⟨k, hk⟩ ⟨k, hk⟩) (P.mul gk gk) =
          P.mul gk (P.mul (u ⟨k, hk⟩ ⟨k, hk⟩) gk) := by
        rw [← P.mul_assoc]
        exact P.mul_comm _ gk
      rw [hB1, hB2, hC, P.add_assoc, ← P.add_assoc (P.mul gk S1), ← P.left_distrib,
          ← P.left_distrib]
    rw [hRHS] at heq
    dsimp only [finSumR] at heq
    -- Show gk * (c k - y) ∈ (g_0, ..., g_{k-1})
    have hA_in : InIdealPrefix P g k hk' A := by
      refine ⟨fun i => finSumR P (fun j => P.mul (u i j) (g j)) k hk', ?_⟩
      apply finSumR_congr
      intro i _
      rw [← finSumR_mul_right]
      apply finSumR_congr
      intro j _
      rw [P.mul_assoc, P.mul_comm (g j) (g i), ← P.mul_assoc]
    have hL_in : InIdealPrefix P g k hk' (finSumR P (fun j => P.mul (c j) (g j)) k hk') :=
      ⟨c, rfl⟩
    have hgk_diff : P.mul gk (rSub P (c ⟨k, hk⟩) y) =
        rSub P A (finSumR P (fun j => P.mul (c j) (g j)) k hk') := by
      unfold rSub
      rw [P.left_distrib, r_neg_mul_right]
      apply r_add_left_cancel P (a := P.add (finSumR P (fun j => P.mul (c j) (g j)) k hk') (P.mul gk y))
      rw [P.add_assoc, P.add_comm (P.mul gk y) (P.add (P.mul gk (c ⟨k, hk⟩)) _),
          P.add_assoc (P.mul gk (c ⟨k, hk⟩)), P.add_left_neg, r_add_zero,
          P.mul_comm gk (c ⟨k, hk⟩), heq]
      rw [P.add_comm (finSumR P (fun j => P.mul (c j) (g j)) k hk') (P.mul gk y),
          P.add_assoc, ← P.add_assoc (finSumR P (fun j => P.mul (c j) (g j)) k hk'),
          P.add_comm (finSumR P (fun j => P.mul (c j) (g j)) k hk') A,
          P.add_assoc A, r_add_right_neg, r_add_zero, P.add_comm]
    have hdiff_in : InIdealPrefix P g k hk' (rSub P (c ⟨k, hk⟩) y) := by
      apply hreg ⟨k, hk⟩ (rSub P (c ⟨k, hk⟩) y)
      rw [hgk_diff]
      exact inIdealPrefix_sub P g k hk' hA_in hL_in
    -- Extract d with c k - y = ∑_{j < k} d_j g_j
    rcases hdiff_in with ⟨d, hd⟩
    -- (1) c k ∈ (g_0, ..., g_k)
    have hck_in : InIdealPrefix P g (k + 1) hk (c ⟨k, hk⟩) := by
      have hck_eq : c ⟨k, hk⟩ = P.add (rSub P (c ⟨k, hk⟩) y) y := by
        unfold rSub
        rw [P.add_assoc, P.add_left_neg, r_add_zero]
      rw [hck_eq]
      have hy_in : InIdealPrefix P g (k + 1) hk y := by
        apply inIdealPrefix_add
        · apply inIdealPrefix_add
          · exact inIdealPrefix_mono P g (Nat.le_succ k) hk ⟨fun i => u i ⟨k, hk⟩, rfl⟩
          · exact inIdealPrefix_mono P g (Nat.le_succ k) hk ⟨fun j => u ⟨k, hk⟩ j, rfl⟩
        · refine ⟨fun j => if j = ⟨k, hk⟩ then u ⟨k, hk⟩ ⟨k, hk⟩ else P.zero, ?_⟩
          symm
          rw [finSumR_single P _ (k + 1) hk ⟨k, hk⟩ (Nat.lt_succ_self k) (fun i _ hni => by
                dsimp only; rw [if_neg hni, r_zero_mul])]
          dsimp only
          rw [if_pos rfl]
      exact inIdealPrefix_add P g (k + 1) hk
        (inIdealPrefix_mono P g (Nat.le_succ k) hk ⟨d, hd⟩) hy_in
    -- (2) Substitute c k - y = ∑ d_j g_j into heq to reduce to k:
    --     ∑_{j < k} (c_j + gk * d_j) g_j = A ∈ (g_0, ..., g_{k-1})^2
    have hred : finSumR P (fun j => P.mul (P.add (c j) (P.mul gk (d j))) (g j)) k hk' = A := by
      have h1 : finSumR P (fun j => P.mul (P.add (c j) (P.mul gk (d j))) (g j)) k hk' =
          P.add (finSumR P (fun j => P.mul (c j) (g j)) k hk')
                (P.mul gk (rSub P (c ⟨k, hk⟩) y)) := by
        rw [hd, ← finSumR_mul_left, ← finSumR_add]
        apply finSumR_congr
        intro j _
        rw [r_right_distrib, P.mul_assoc]
      rw [h1, hgk_diff]
      unfold rSub
      rw [P.add_comm A, ← P.add_assoc, r_add_right_neg, P.zero_add]
    have hih := ih hk' (fun j => P.add (c j) (P.mul gk (d j))) u hred
    intro j hj
    by_cases hjk : j.val = k
    · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
      rw [hjeq]
      exact hck_in
    · have hjlt : j.val < k := by omega
      have hcj_shift : InIdealPrefix P g (k + 1) hk (P.add (c j) (P.mul gk (d j))) :=
        inIdealPrefix_mono P g (Nat.le_succ k) hk (hih j hjlt)
      have hgk_dj : InIdealPrefix P g (k + 1) hk (P.mul gk (d j)) := by
        refine ⟨fun i => if i = ⟨k, hk⟩ then d j else P.zero, ?_⟩
        symm
        rw [finSumR_single P _ (k + 1) hk ⟨k, hk⟩ (Nat.lt_succ_self k) (fun i _ hni => by
              dsimp only; rw [if_neg hni, r_zero_mul])]
        dsimp only
        rw [if_pos rfl, P.mul_comm]
      have hcj_eq : c j = rSub P (P.add (c j) (P.mul gk (d j))) (P.mul gk (d j)) := by
        unfold rSub
        rw [P.add_assoc, r_add_right_neg, r_add_zero]
      rw [hcj_eq]
      exact inIdealPrefix_sub P g (k + 1) hk hcj_shift hgk_dj

private theorem regSeq_conormal_free (P : CommRingData) {r : Nat} (g : Fin r → P.Carrier)
    (hreg : IsRegularSeq P g) (c : Fin r → P.Carrier)
    (hsq : InIdealSq P g (finSumR P (fun j => P.mul (c j) (g j)) r (Nat.le_refl r))) :
    ∀ j : Fin r, InIdeal P g (c j) := by
  rcases hsq with ⟨u, hu⟩
  intro j
  exact regSeq_conormal_free_prefix P g hreg r (Nat.le_refl r) c u hu j j.isLt

private theorem part1_regular_blowup
    (A P B : CommRingData) (r : Nat)
    (ι : RingHomData A P) (π : RingHomData P B)
    (f0 : A.Carrier) (f : Fin r → A.Carrier)
    (t : Fin r → P.Carrier)
    (del : Fin r → Derivation A P ι)
    (hsurj : ∀ b : B.Carrier, ∃ x : P.Carrier, π.toFun x = b)
    (hdel_t : ∀ j k : Fin r, (del j).toFun (t k) = if j = k then P.one else P.zero) :
    let g : Fin r → P.Carrier := fun j => rSub P (P.mul (ι.toFun f0) (t j)) (ι.toFun (f j))
    (∀ x : P.Carrier, π.toFun x = B.zero ↔ InIdeal P g x) →
    IsRegularSeq P g →
    IsNonZeroDivisor B (π.toFun (ι.toFun f0)) →
    (∃ Φ : (Fin r → B.Carrier) → Conormal P g,
      (∀ c : Fin r → P.Carrier,
        Φ (fun j => π.toFun (c j)) =
          mkConormal P g (finSumR P (fun j => P.mul (c j) (g j)) r (Nat.le_refl r))
            ⟨c, rfl⟩) ∧
      (∀ v1 v2 : Fin r → B.Carrier, Φ v1 = Φ v2 → v1 = v2) ∧
      (∀ z : Conormal P g, ∃ v : Fin r → B.Carrier, Φ v = z)) ∧
    (∃ d : Conormal P g → (Fin r → B.Carrier),
      (∀ (x : P.Carrier) (hx : InIdeal P g x) (j : Fin r),
        d (mkConormal P g x hx) j = π.toFun ((del j).toFun x)) ∧
      (∀ z1 z2 : Conormal P g, d z1 = d z2 → z1 = z2) ∧
      (∀ z : Conormal P g,
        coordQuot B (π.toFun (ι.toFun f0)) r (d z) =
          fun _ => mkModElem B (π.toFun (ι.toFun f0)) B.zero) ∧
      (∀ w : Fin r → ModElem B (π.toFun (ι.toFun f0)),
        ∃ v : Fin r → B.Carrier, coordQuot B (π.toFun (ι.toFun f0)) r v = w) ∧
      (∀ v : Fin r → B.Carrier,
        coordQuot B (π.toFun (ι.toFun f0)) r v =
          (fun _ => mkModElem B (π.toFun (ι.toFun f0)) B.zero) ↔
        ∃ z : Conormal P g, d z = v)) := by
  intro g hker hreg hnz
  let lift : B.Carrier → P.Carrier := fun b => Classical.choose (hsurj b)
  have hlift : ∀ b : B.Carrier, π.toFun (lift b) = b :=
    fun b => Classical.choose_spec (hsurj b)
  let Φ : (Fin r → B.Carrier) → Conormal P g := fun v =>
    mkConormal P g (finSumR P (fun j => P.mul (lift (v j)) (g j)) r (Nat.le_refl r))
      ⟨fun j => lift (v j), rfl⟩
  have hΦ_eval : ∀ c : Fin r → P.Carrier,
      Φ (fun j => π.toFun (c j)) =
        mkConormal P g (finSumR P (fun j => P.mul (c j) (g j)) r (Nat.le_refl r)) ⟨c, rfl⟩ := by
    intro c
    apply Quot.sound
    unfold ModJ2Rel
    have hdiff : rSub P
        (finSumR P (fun j => P.mul (lift (π.toFun (c j))) (g j)) r (Nat.le_refl r))
        (finSumR P (fun j => P.mul (c j) (g j)) r (Nat.le_refl r)) =
        finSumR P (fun j => P.mul (rSub P (lift (π.toFun (c j))) (c j)) (g j)) r (Nat.le_refl r) := by
      unfold rSub
      rw [← finSumR_neg, ← finSumR_add]
      apply finSumR_congr
      intro j _
      rw [r_right_distrib, r_neg_mul_left]
    rw [hdiff]
    have hterm : ∀ j : Fin r, InIdealSq P g (P.mul (rSub P (lift (π.toFun (c j))) (c j)) (g j)) := by
      intro j
      have h1 : InIdeal P g (rSub P (lift (π.toFun (c j))) (c j)) := by
        rw [← hker, hom_map_sub, hlift, r_sub_self]
      have h2 : InIdeal P g (g j) := by
        refine ⟨fun i => if i = j then P.one else P.zero, ?_⟩
        symm
        rw [finSumR_single P _ r (Nat.le_refl r) j j.isLt (fun i _ hni => by dsimp only; rw [if_neg hni, r_zero_mul])]
        dsimp only
        rw [if_pos rfl, P.one_mul]
      exact inIdealSq_mul_ideal P g h1 h2
    have hsum_sq : ∀ (k : Nat) (hk : k ≤ r),
        InIdealSq P g (finSumR P (fun j => P.mul (rSub P (lift (π.toFun (c j))) (c j)) (g j)) k hk) := by
      intro k hk
      induction k with
      | zero => exact inIdealSq_zero P g
      | succ k ih =>
        dsimp [finSumR]
        exact inIdealSq_add P g (ih (Nat.le_of_succ_le hk)) (hterm ⟨k, hk⟩)
    exact hsum_sq r (Nat.le_refl r)
  have hΦ_inj : ∀ v1 v2 : Fin r → B.Carrier, Φ v1 = Φ v2 → v1 = v2 := by
    intro v1 v2 hEq
    have hrel := (conormal_eq_iff P g _ _).mp hEq
    unfold ModJ2Rel at hrel
    have hdiff : rSub P
        (finSumR P (fun j => P.mul (lift (v1 j)) (g j)) r (Nat.le_refl r))
        (finSumR P (fun j => P.mul (lift (v2 j)) (g j)) r (Nat.le_refl r)) =
        finSumR P (fun j => P.mul (rSub P (lift (v1 j)) (lift (v2 j))) (g j)) r (Nat.le_refl r) := by
      unfold rSub
      rw [← finSumR_neg, ← finSumR_add]
      apply finSumR_congr
      intro j _
      rw [r_right_distrib, r_neg_mul_left]
    rw [hdiff] at hrel
    have hall := regSeq_conormal_free P g hreg (fun j => rSub P (lift (v1 j)) (lift (v2 j))) hrel
    funext j
    have hj := (hker _).mpr (hall j)
    rw [hom_map_sub, hlift, hlift] at hj
    exact (r_sub_eq_zero_iff B (v1 j) (v2 j)).mp hj
  have hΦ_surj : ∀ z : Conormal P g, ∃ v : Fin r → B.Carrier, Φ v = z := by
    intro z
    induction z using Quot.ind with
    | _ x =>
      rcases x with ⟨val, ⟨c, hc⟩⟩
      refine ⟨fun j => π.toFun (c j), ?_⟩
      rw [hΦ_eval c]
      apply Quot.sound
      unfold ModJ2Rel
      dsimp only
      rw [hc, r_sub_self]
      exact inIdealSq_zero P g
  -- Differential d : Conormal P g → (Fin r → B)
  have hpi_g : ∀ k : Fin r, π.toFun (g k) = B.zero := by
    intro k
    rw [hker]
    refine ⟨fun i => if i = k then P.one else P.zero, ?_⟩
    symm
    rw [finSumR_single P _ r (Nat.le_refl r) k k.isLt (fun i _ hni => by dsimp only; rw [if_neg hni, r_zero_mul])]
    dsimp only
    rw [if_pos rfl, P.one_mul]
  have hdel_g : ∀ j k : Fin r,
      (del j).toFun (g k) = if j = k then ι.toFun f0 else P.zero := by
    intro j k
    dsimp only [g]
    rw [deriv_map_sub, (del j).leibniz, (del j).map_base, (del j).map_base,
        r_zero_mul, r_add_zero, r_sub_zero, hdel_t j k]
    by_cases hjk : j = k
    · rw [if_pos hjk, if_pos hjk, r_mul_one]
    · rw [if_neg hjk, if_neg hjk, r_mul_zero]
  have hdel_J2 : ∀ (j : Fin r) (z : P.Carrier), InIdealSq P g z → π.toFun ((del j).toFun z) = B.zero := by
    intro j z ⟨u, hu⟩
    rw [hu, deriv_map_finSumR, hom_map_finSumR]
    apply finSumR_zero
    intro i _
    rw [deriv_map_finSumR, hom_map_finSumR]
    apply finSumR_zero
    intro k _
    rw [(del j).leibniz, (del j).leibniz, π.map_add, π.map_mul, π.map_add, π.map_mul, π.map_mul,
        π.map_mul, π.map_mul, hpi_g i, hpi_g k, r_zero_mul, r_mul_zero, r_add_zero,
        r_mul_zero, r_mul_zero, r_mul_zero, r_add_zero]
  let d : Conormal P g → (Fin r → B.Carrier) :=
    Quot.lift (fun x j => π.toFun ((del j).toFun x.val)) (fun x y hxy => by
      funext j
      have h0 := hdel_J2 j (rSub P x.val y.val) hxy
      rw [deriv_map_sub, hom_map_sub] at h0
      exact (r_sub_eq_zero_iff B _ _).mp h0)
  have hd_Φ : ∀ (v : Fin r → B.Carrier) (j : Fin r),
      d (Φ v) j = B.mul (v j) (π.toFun (ι.toFun f0)) := by
    intro v j
    change π.toFun ((del j).toFun (finSumR P (fun k => P.mul (lift (v k)) (g k)) r (Nat.le_refl r))) = _
    rw [deriv_map_finSumR, hom_map_finSumR]
    rw [finSumR_single B _ r (Nat.le_refl r) j j.isLt]
    · rw [(del j).leibniz, π.map_add, π.map_mul, π.map_mul, hdel_g j j, if_pos rfl,
          hlift, hpi_g j, r_mul_zero, r_add_zero]
    · intro k _ hkj
      have hne : j ≠ k := fun h => hkj h.symm
      rw [(del j).leibniz, π.map_add, π.map_mul, π.map_mul, hdel_g j k, if_neg hne,
          π.map_zero, r_mul_zero, hpi_g k, r_mul_zero, r_add_zero]
  have hd_inj : ∀ z1 z2 : Conormal P g, d z1 = d z2 → z1 = z2 := by
    intro z1 z2 hEq
    rcases hΦ_surj z1 with ⟨v1, rfl⟩
    rcases hΦ_surj z2 with ⟨v2, rfl⟩
    congr 1
    funext j
    have hj := congrFun hEq j
    rw [hd_Φ v1 j, hd_Φ v2 j] at hj
    have hsub : B.mul (π.toFun (ι.toFun f0)) (rSub B (v1 j) (v2 j)) = B.zero := by
      unfold rSub
      rw [B.left_distrib, r_neg_mul_right, B.mul_comm (π.toFun (ι.toFun f0)) (v1 j),
          B.mul_comm (π.toFun (ι.toFun f0)) (v2 j), hj, r_add_right_neg]
    exact (r_sub_eq_zero_iff B (v1 j) (v2 j)).mp (hnz _ hsub)
  have hqd : ∀ z : Conormal P g,
      coordQuot B (π.toFun (ι.toFun f0)) r (d z) =
        fun _ => mkModElem B (π.toFun (ι.toFun f0)) B.zero := by
    intro z
    rcases hΦ_surj z with ⟨v, rfl⟩
    funext j
    dsimp [coordQuot]
    rw [hd_Φ v j]
    apply Quot.sound
    refine ⟨v j, ?_⟩
    rw [r_sub_zero]
  have hq_surj : ∀ w : Fin r → ModElem B (π.toFun (ι.toFun f0)),
      ∃ v : Fin r → B.Carrier, coordQuot B (π.toFun (ι.toFun f0)) r v = w := by
    intro w
    have hrep : ∀ j : Fin r, ∃ b : B.Carrier, mkModElem B (π.toFun (ι.toFun f0)) b = w j := by
      intro j
      exact Quot.exists_rep (w j)
    refine ⟨fun j => Classical.choose (hrep j), ?_⟩
    funext j
    exact Classical.choose_spec (hrep j)
  have hq_ker : ∀ v : Fin r → B.Carrier,
      coordQuot B (π.toFun (ι.toFun f0)) r v =
        (fun _ => mkModElem B (π.toFun (ι.toFun f0)) B.zero) ↔
      ∃ z : Conormal P g, d z = v := by
    intro v
    constructor
    · intro hv
      have hdiv : ∀ j : Fin r, ∃ q : B.Carrier, v j = B.mul q (π.toFun (ι.toFun f0)) := by
        intro j
        have hj := (modElem_eq_iff B (π.toFun (ι.toFun f0)) (v j) B.zero).mp (congrFun hv j)
        rcases hj with ⟨q, hq⟩
        rw [r_sub_zero] at hq
        exact ⟨q, hq⟩
      refine ⟨Φ (fun j => Classical.choose (hdiv j)), ?_⟩
      funext j
      rw [hd_Φ]
      exact (Classical.choose_spec (hdiv j)).symm
    · rintro ⟨z, rfl⟩
      exact hqd z
  exact ⟨⟨Φ, hΦ_eval, hΦ_inj, hΦ_surj⟩, ⟨d, fun _ _ _ => rfl, hd_inj, hqd, hq_surj, hq_ker⟩⟩

/-! ## Section 3: Generic Polynomial Ring `PolyOver R` over Any `CommRingData R` -/

private def natFinSum (R : CommRingData) (g : Nat → R.Carrier) : Nat → R.Carrier
  | 0 => R.zero
  | n + 1 => R.add (natFinSum R g n) (g n)

private theorem natFinSum_congr (R : CommRingData) (g1 g2 : Nat → R.Carrier) (n : Nat)
    (h : ∀ k : Nat, k < n → g1 k = g2 k) : natFinSum R g1 n = natFinSum R g2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [natFinSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem natFinSum_zero (R : CommRingData) (g : Nat → R.Carrier) (n : Nat)
    (h : ∀ k : Nat, k < n → g k = R.zero) : natFinSum R g n = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [natFinSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n), r_add_zero]

private theorem natFinSum_add (R : CommRingData) (g1 g2 : Nat → R.Carrier) (n : Nat) :
    natFinSum R (fun k => R.add (g1 k) (g2 k)) n = R.add (natFinSum R g1 n) (natFinSum R g2 n) := by
  induction n with
  | zero => exact (r_add_zero R R.zero).symm
  | succ n ih =>
    dsimp [natFinSum]
    rw [ih, R.add_assoc, ← R.add_assoc (natFinSum R g2 n), R.add_comm (natFinSum R g2 n) (g1 n),
        R.add_assoc (g1 n), ← R.add_assoc]

private theorem natFinSum_mul_left (R : CommRingData) (c : R.Carrier) (g : Nat → R.Carrier) (n : Nat) :
    natFinSum R (fun k => R.mul c (g k)) n = R.mul c (natFinSum R g n) := by
  induction n with
  | zero => exact (r_mul_zero R c).symm
  | succ n ih =>
    dsimp [natFinSum]
    rw [ih, R.left_distrib]

private theorem natFinSum_mul_right (R : CommRingData) (g : Nat → R.Carrier) (c : R.Carrier) (n : Nat) :
    natFinSum R (fun k => R.mul (g k) c) n = R.mul (natFinSum R g n) c := by
  induction n with
  | zero => exact (r_zero_mul R c).symm
  | succ n ih =>
    dsimp [natFinSum]
    rw [ih, r_right_distrib]

private theorem natFinSum_single (R : CommRingData) (g : Nat → R.Carrier) (n k0 : Nat)
    (hk0 : k0 < n) (hzero : ∀ k : Nat, k < n → k ≠ k0 → g k = R.zero) :
    natFinSum R g n = g k0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp [natFinSum]
    by_cases h : k0 = n
    · subst h
      rw [natFinSum_zero R g k0 (fun k hk => hzero k (Nat.lt_succ_of_lt hk) (by omega)), R.zero_add]
    · rw [ih (by omega) (fun k hk hne => hzero k (Nat.lt_succ_of_lt hk) hne),
          hzero n (Nat.lt_succ_self n) (by omega), r_add_zero]

private theorem natFinSum_rev (R : CommRingData) (g : Nat → R.Carrier) (n : Nat) :
    natFinSum R (fun k => g (n - k)) (n + 1) = natFinSum R g (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : ∀ (f : Nat → R.Carrier) (t : Nat),
        natFinSum R f (t + 1) = R.add (f 0) (natFinSum R (fun k => f (k + 1)) t) := by
      intro f t
      induction t with
      | zero => dsimp [natFinSum]; rw [R.zero_add, r_add_zero]
      | succ t iht =>
        change R.add (natFinSum R f (t + 1)) (f (t + 1)) =
          R.add (f 0) (R.add (natFinSum R (fun k => f (k + 1)) t) (f (t + 1)))
        rw [iht, R.add_assoc]
    rw [hstep (fun k => g (n + 1 - k)) (n + 1)]
    have hcongr : natFinSum R (fun k => g (n + 1 - (k + 1))) (n + 1) =
        natFinSum R (fun k => g (n - k)) (n + 1) := by
      apply natFinSum_congr
      intro k _
      have heq : n + 1 - (k + 1) = n - k := by omega
      rw [heq]
    rw [hcongr, ih]
    change R.add (g (n + 1)) (natFinSum R g (n + 1)) = R.add (natFinSum R g (n + 1)) (g (n + 1))
    exact R.add_comm _ _

private theorem natFinSum_swap (R : CommRingData) (G : Nat → Nat → R.Carrier) (m n : Nat) :
    natFinSum R (fun a => natFinSum R (fun b => G a b) n) m =
      natFinSum R (fun b => natFinSum R (fun a => G a b) m) n := by
  induction m with
  | zero =>
    dsimp [natFinSum]
    exact (natFinSum_zero R (fun _ => R.zero) n (fun _ _ => rfl)).symm
  | succ m ih =>
    dsimp [natFinSum]
    rw [ih, ← natFinSum_add]

private theorem natFinSum_cauchy_assoc (R : CommRingData) (f g h : Nat → R.Carrier) (n : Nat) :
    natFinSum R (fun a => R.mul (natFinSum R (fun b => R.mul (f b) (g (a - b))) (a + 1)) (h (n - a))) (n + 1) =
      natFinSum R (fun b => R.mul (f b) (natFinSum R (fun c => R.mul (g c) (h (n - b - c))) (n - b + 1))) (n + 1) := by
  have hlhs : natFinSum R (fun a => R.mul (natFinSum R (fun b => R.mul (f b) (g (a - b))) (a + 1)) (h (n - a))) (n + 1) =
      natFinSum R (fun a => natFinSum R (fun b => if b ≤ a then R.mul (f b) (R.mul (g (a - b)) (h (n - a))) else R.zero) (n + 1)) (n + 1) := by
    apply natFinSum_congr
    intro a ha
    rw [← natFinSum_mul_right]
    have hpad : ∀ (F : Nat → R.Carrier) (k N : Nat), k ≤ N →
        natFinSum R F k = natFinSum R (fun b => if b < k then F b else R.zero) N := by
      intro F k N hkN
      induction N with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; rfl
      | succ N ih =>
        by_cases hlt : k ≤ N
        · dsimp [natFinSum]
          rw [if_neg (by omega), r_add_zero, ih hlt]
        · have heq : k = N + 1 := by omega
          subst heq
          apply natFinSum_congr
          intro b hb
          rw [if_pos hb]
    rw [hpad (fun b => R.mul (R.mul (f b) (g (a - b))) (h (n - a))) (a + 1) (n + 1) (by omega)]
    apply natFinSum_congr
    intro b _
    by_cases hba : b ≤ a
    · rw [if_pos (by omega), if_pos hba, R.mul_assoc]
    · rw [if_neg (by omega), if_neg hba]
  rw [hlhs, natFinSum_swap]
  apply natFinSum_congr
  intro b hb
  rw [← natFinSum_mul_left]
  have hshift : ∀ (F : Nat → R.Carrier) (b0 n0 : Nat), b0 ≤ n0 →
      natFinSum R (fun a => if b0 ≤ a then F (a - b0) else R.zero) (n0 + 1) =
        natFinSum R F (n0 - b0 + 1) := by
    intro F b0 n0 hbn
    induction n0 with
    | zero =>
      have hb0 : b0 = 0 := by omega
      subst hb0
      simp [natFinSum]
    | succ n0 ih =>
      by_cases hlt : b0 ≤ n0
      · have heq1 : n0 + 1 - b0 + 1 = (n0 - b0 + 1) + 1 := by omega
        rw [heq1]
        change R.add (natFinSum R (fun a => if b0 ≤ a then F (a - b0) else R.zero) (n0 + 1))
            (if b0 ≤ n0 + 1 then F (n0 + 1 - b0) else R.zero) =
          R.add (natFinSum R F (n0 - b0 + 1)) (F (n0 - b0 + 1))
        rw [ih hlt, if_pos (by omega)]
        have heq2 : n0 + 1 - b0 = n0 - b0 + 1 := by omega
        rw [heq2]
      · have hb0 : b0 = n0 + 1 := by omega
        subst hb0
        have heq1 : n0 + 1 - (n0 + 1) + 1 = 1 := by omega
        rw [heq1]
        change R.add (natFinSum R (fun a => if n0 + 1 ≤ a then F (a - (n0 + 1)) else R.zero) (n0 + 1))
            (if n0 + 1 ≤ n0 + 1 then F (n0 + 1 - (n0 + 1)) else R.zero) =
          R.add R.zero (F 0)
        rw [natFinSum_zero R (fun a => if n0 + 1 ≤ a then F (a - (n0 + 1)) else R.zero) (n0 + 1)
              (fun a ha => by rw [if_neg (by omega)]),
            if_pos (Nat.le_refl _), Nat.sub_self]
  rw [← hshift (fun c => R.mul (f b) (R.mul (g c) (h (n - b - c)))) b n (by omega)]
  apply natFinSum_congr
  intro a _
  by_cases hba : b ≤ a
  · rw [if_pos hba, if_pos hba]
    have hsub : n - b - (a - b) = n - a := by omega
    rw [hsub]
  · rw [if_neg hba, if_neg hba]

private theorem polyOver_ext {R : CommRingData} {p q : PolyOver R}
    (h : ∀ i : Nat, p.coeff i = q.coeff i) : p = q := by
  cases p
  cases q
  simp only [PolyOver.mk.injEq]
  funext i
  exact h i

private def polyOverZero (R : CommRingData) : PolyOver R where
  coeff := fun _ => R.zero
  bound := ⟨0, fun _ _ => rfl⟩

private def polyOverConst (R : CommRingData) (c : R.Carrier) : PolyOver R where
  coeff := fun i => if i = 0 then c else R.zero
  bound := ⟨1, fun i hi => by rw [if_neg (by omega)]⟩

private def polyOverVar (R : CommRingData) : PolyOver R where
  coeff := fun i => if i = 1 then R.one else R.zero
  bound := ⟨2, fun i hi => by rw [if_neg (by omega)]⟩

private def polyOverAdd (R : CommRingData) (p q : PolyOver R) : PolyOver R where
  coeff := fun i => R.add (p.coeff i) (q.coeff i)
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    rcases q.bound with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun i hi => ?_⟩
    rw [hp i (by omega), hq i (by omega), r_add_zero]

private def polyOverNeg (R : CommRingData) (p : PolyOver R) : PolyOver R where
  coeff := fun i => R.neg (p.coeff i)
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    refine ⟨Np, fun i hi => ?_⟩
    rw [hp i hi, r_neg_zero]

private def polyOverMul (R : CommRingData) (p q : PolyOver R) : PolyOver R where
  coeff := fun i => natFinSum R (fun k => R.mul (p.coeff k) (q.coeff (i - k))) (i + 1)
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    rcases q.bound with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun i hi => ?_⟩
    apply natFinSum_zero
    intro k hk
    by_cases h1 : Np ≤ k
    · rw [hp k h1, r_zero_mul]
    · rw [hq (i - k) (by omega), r_mul_zero]

private abbrev polyOverRing (R : CommRingData) : CommRingData where
  Carrier := PolyOver R
  zero := polyOverZero R
  one := polyOverConst R R.one
  add := polyOverAdd R
  neg := polyOverNeg R
  mul := polyOverMul R
  add_assoc := fun _ _ _ => polyOver_ext fun _ => R.add_assoc _ _ _
  add_comm := fun _ _ => polyOver_ext fun _ => R.add_comm _ _
  zero_add := fun _ => polyOver_ext fun _ => R.zero_add _
  add_left_neg := fun _ => polyOver_ext fun _ => R.add_left_neg _
  mul_assoc := fun p q s => polyOver_ext fun i =>
    natFinSum_cauchy_assoc R p.coeff q.coeff s.coeff i
  mul_comm := fun p q => polyOver_ext fun i => by
    dsimp [polyOverMul]
    rw [← natFinSum_rev R (fun k => R.mul (q.coeff k) (p.coeff (i - k))) i]
    apply natFinSum_congr
    intro k hk
    have hsub : i - (i - k) = k := by omega
    rw [hsub, R.mul_comm]
  one_mul := fun p => polyOver_ext fun i => by
    dsimp [polyOverMul, polyOverConst]
    rw [natFinSum_single R _ (i + 1) 0 (Nat.zero_lt_succ i)]
    · rw [if_pos rfl, R.one_mul, Nat.sub_zero]
    · intro k _ hk0
      rw [if_neg hk0, r_zero_mul]
  left_distrib := fun p q s => polyOver_ext fun i => by
    dsimp [polyOverMul, polyOverAdd]
    rw [← natFinSum_add]
    apply natFinSum_congr
    intro k _
    exact R.left_distrib _ _ _

private theorem polyOverMul_const (R : CommRingData) (c : R.Carrier) (p : PolyOver R) (i : Nat) :
    (polyOverMul R (polyOverConst R c) p).coeff i = R.mul c (p.coeff i) := by
  dsimp [polyOverMul, polyOverConst]
  rw [natFinSum_single R _ (i + 1) 0 (Nat.zero_lt_succ i)]
  · rw [if_pos rfl, Nat.sub_zero]
  · intro k _ hk0
    rw [if_neg hk0, r_zero_mul]

private theorem polyOverMul_var (R : CommRingData) (p : PolyOver R) (i : Nat) :
    (polyOverMul R (polyOverVar R) p).coeff i = if 1 ≤ i then p.coeff (i - 1) else R.zero := by
  dsimp [polyOverMul, polyOverVar]
  by_cases hi : 1 ≤ i
  · rw [if_pos hi, natFinSum_single R _ (i + 1) 1 (by omega)]
    · rw [if_pos rfl, R.one_mul]
    · intro k _ hk1
      rw [if_neg hk1, r_zero_mul]
  · rw [if_neg hi]
    apply natFinSum_zero
    intro k hk
    rw [if_neg (by omega), r_zero_mul]

private def polyOverConstHom (R : CommRingData) : RingHomData R (polyOverRing R) where
  toFun := polyOverConst R
  map_zero := polyOver_ext fun i => by dsimp [polyOverConst, polyOverZero]; split <;> rfl
  map_one := rfl
  map_add := fun a b => polyOver_ext fun i => by
    dsimp [polyOverConst, polyOverAdd]
    by_cases hi : i = 0
    · simp only [if_pos hi]
    · simp only [if_neg hi]; exact (r_add_zero R R.zero).symm
  map_mul := fun a b => polyOver_ext fun i => by
    rw [polyOverMul_const]
    dsimp [polyOverConst]
    by_cases hi : i = 0
    · simp only [if_pos hi]
    · simp only [if_neg hi]; exact (r_mul_zero R a).symm

private def natCastR (R : CommRingData) : Nat → R.Carrier
  | 0 => R.zero
  | n + 1 => R.add (natCastR R n) R.one

private theorem natCastR_add (R : CommRingData) (a b : Nat) :
    natCastR R (a + b) = R.add (natCastR R a) (natCastR R b) := by
  induction b with
  | zero => exact (r_add_zero R _).symm
  | succ b ih =>
    change R.add (natCastR R (a + b)) R.one = R.add (natCastR R a) (R.add (natCastR R b) R.one)
    rw [ih, R.add_assoc]

private def polyOverDerivFun (R : CommRingData) (p : PolyOver R) : PolyOver R where
  coeff := fun i => R.mul (natCastR R (i + 1)) (p.coeff (i + 1))
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    refine ⟨Np, fun i hi => ?_⟩
    rw [hp (i + 1) (by omega), r_mul_zero]

private def polyOverDeriv (R : CommRingData) :
    Derivation R (polyOverRing R) (polyOverConstHom R) where
  toFun := polyOverDerivFun R
  map_add := fun p q => polyOver_ext fun i => by
    dsimp [polyOverDerivFun, polyOverAdd]
    exact R.left_distrib _ _ _
  leibniz := fun p q => polyOver_ext fun i => by
    dsimp [polyOverDerivFun, polyOverMul, polyOverAdd]
    rw [← natFinSum_mul_left]
    have hsplit : natFinSum R (fun k => R.mul (natCastR R (i + 1)) (R.mul (p.coeff k) (q.coeff (i + 1 - k)))) (i + 2) =
        natFinSum R (fun k => R.add
          (R.mul (p.coeff k) (R.mul (natCastR R (i + 1 - k)) (q.coeff (i + 1 - k))))
          (R.mul (R.mul (natCastR R k) (p.coeff k)) (q.coeff (i + 1 - k)))) (i + 2) := by
      apply natFinSum_congr
      intro k hk
      have hcast : natCastR R (i + 1) = R.add (natCastR R (i + 1 - k)) (natCastR R k) := by
        rw [← natCastR_add]; congr 1; omega
      rw [hcast, r_right_distrib]
      congr 1
      · rw [← R.mul_assoc, R.mul_comm (natCastR R (i + 1 - k)) (p.coeff k), R.mul_assoc]
      · rw [← R.mul_assoc]
    rw [hsplit, natFinSum_add]
    congr 1
    · change R.add (natFinSum R (fun k => R.mul (p.coeff k) (R.mul (natCastR R (i + 1 - k)) (q.coeff (i + 1 - k)))) (i + 1))
          (R.mul (p.coeff (i + 1)) (R.mul (natCastR R (i + 1 - (i + 1))) (q.coeff (i + 1 - (i + 1))))) = _
      rw [Nat.sub_self, natCastR, r_zero_mul, r_mul_zero, r_add_zero]
      apply natFinSum_congr
      intro k hk
      have heq : i + 1 - k = (i - k) + 1 := by omega
      rw [heq]
    · have hstep : ∀ (f : Nat → R.Carrier) (t : Nat),
          natFinSum R f (t + 1) = R.add (f 0) (natFinSum R (fun k => f (k + 1)) t) := by
        intro f t
        induction t with
        | zero => dsimp [natFinSum]; rw [R.zero_add, r_add_zero]
        | succ t iht =>
          change R.add (natFinSum R f (t + 1)) (f (t + 1)) =
            R.add (f 0) (R.add (natFinSum R (fun k => f (k + 1)) t) (f (t + 1)))
          rw [iht, R.add_assoc]
      rw [hstep _ (i + 1)]
      dsimp only [natCastR]
      rw [r_zero_mul, r_zero_mul, R.zero_add]
      apply natFinSum_congr
      intro k _
      have heq : i + 1 - (k + 1) = i - k := by omega
      rw [heq]
  map_base := fun a => polyOver_ext fun i => by
    dsimp [polyOverDerivFun, polyOverConstHom, polyOverConst, polyOverZero]
    exact r_mul_zero R _

/-! ## Section 4: Concrete `Z[x]`, `R_cusp = Z[u,v]/(u^2 - v^3)`, and Part 2 -/

private theorem intPoly_ext {p q : IntPoly} (h : ∀ i : Nat, p.coeff i = q.coeff i) : p = q := by
  cases p
  cases q
  simp only [IntPoly.mk.injEq]
  funext i
  exact h i

private abbrev intRingData : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

private theorem intFinSum_eq_natFinSum (g : Nat → Int) (n : Nat) :
    intFinSum g n = natFinSum intRingData g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [intFinSum, natFinSum]
    rw [ih]

private abbrev intPolyRing : CommRingData where
  Carrier := IntPoly
  zero := intPolyZero
  one := intPolyOne
  add := intPolyAdd
  neg := intPolyNeg
  mul := intPolyMul
  add_assoc := fun _ _ _ => intPoly_ext fun _ => Int.add_assoc _ _ _
  add_comm := fun _ _ => intPoly_ext fun _ => Int.add_comm _ _
  zero_add := fun _ => intPoly_ext fun _ => Int.zero_add _
  add_left_neg := fun _ => intPoly_ext fun _ => Int.add_left_neg _
  mul_assoc := fun p q s => intPoly_ext fun i => by
    dsimp [intPolyMul]
    simp only [intFinSum_eq_natFinSum]
    exact natFinSum_cauchy_assoc intRingData p.coeff q.coeff s.coeff i
  mul_comm := fun p q => intPoly_ext fun i => by
    dsimp [intPolyMul]
    simp only [intFinSum_eq_natFinSum]
    rw [← natFinSum_rev intRingData (fun k => q.coeff k * p.coeff (i - k)) i]
    apply natFinSum_congr
    intro k hk
    have hsub : i - (i - k) = k := by omega
    rw [hsub]
    exact Int.mul_comm _ _
  one_mul := fun p => intPoly_ext fun i => by
    dsimp [intPolyMul, intPolyOne]
    rw [intFinSum_eq_natFinSum, natFinSum_single intRingData _ (i + 1) 0 (Nat.zero_lt_succ i)]
    · rw [if_pos rfl, Nat.sub_zero]; exact Int.one_mul _
    · intro k _ hk0
      rw [if_neg hk0]; exact Int.zero_mul _
  left_distrib := fun p q s => intPoly_ext fun i => by
    dsimp [intPolyMul, intPolyAdd]
    simp only [intFinSum_eq_natFinSum]
    change _ = intRingData.add _ _
    rw [← natFinSum_add]
    apply natFinSum_congr
    intro k _
    exact Int.mul_add _ _ _

private theorem intPolyShift3_add (p q : IntPoly) :
    intPolyShift3 (intPolyAdd p q) = intPolyAdd (intPolyShift3 p) (intPolyShift3 q) := by
  apply intPoly_ext
  intro i
  dsimp [intPolyShift3, intPolyAdd]
  by_cases hi : 3 ≤ i
  · simp only [if_pos hi]
  · simp only [if_neg hi]; rfl

private theorem intPolyShift3_mul_left (p q : IntPoly) :
    intPolyShift3 (intPolyMul p q) = intPolyMul (intPolyShift3 p) q := by
  apply intPoly_ext
  intro i
  dsimp [intPolyShift3, intPolyMul]
  simp only [intFinSum_eq_natFinSum]
  by_cases hi : 3 ≤ i
  · rw [if_pos hi]
    have hshift : ∀ (F : Nat → Int) (m : Nat),
        natFinSum intRingData (fun k => if 3 ≤ k then F (k - 3) else 0) (m + 3 + 1) =
          natFinSum intRingData F (m + 1) := by
      intro F m
      induction m with
      | zero =>
        dsimp [natFinSum]
      | succ m ih =>
        change natFinSum intRingData (fun k => if 3 ≤ k then F (k - 3) else 0) (m + 3 + 1) +
            (if 3 ≤ m + 1 + 3 then F (m + 1 + 3 - 3) else 0) =
          natFinSum intRingData F (m + 1) + F (m + 1)
        rw [ih, if_pos (by omega)]
        have hsub : m + 1 + 3 - 3 = m + 1 := by omega
        rw [hsub]
    rw [← hshift (fun k => p.coeff k * q.coeff (i - 3 - k)) (i - 3)]
    have hi' : i - 3 + 3 = i := by omega
    rw [hi']
    apply natFinSum_congr
    intro k hk
    by_cases hk3 : 3 ≤ k
    · rw [if_pos hk3, if_pos hk3]
      have hsub : i - 3 - (k - 3) = i - k := by omega
      rw [hsub]
    · rw [if_neg hk3, if_neg hk3]
      exact (Int.zero_mul _).symm
  · rw [if_neg hi]
    symm
    apply natFinSum_zero
    intro k hk
    rw [if_neg (by omega)]
    exact Int.zero_mul _

private theorem intPolyMul_comm (p q : IntPoly) : intPolyMul p q = intPolyMul q p :=
  intPolyRing.mul_comm p q

private theorem intPolyMul_assoc (p q s : IntPoly) :
    intPolyMul (intPolyMul p q) s = intPolyMul p (intPolyMul q s) :=
  intPolyRing.mul_assoc p q s

private theorem intPolyAdd_assoc (p q s : IntPoly) :
    intPolyAdd (intPolyAdd p q) s = intPolyAdd p (intPolyAdd q s) :=
  intPolyRing.add_assoc p q s

private theorem intPolyAdd_comm (p q : IntPoly) : intPolyAdd p q = intPolyAdd q p :=
  intPolyRing.add_comm p q

private theorem intPoly_left_distrib (p q s : IntPoly) :
    intPolyMul p (intPolyAdd q s) = intPolyAdd (intPolyMul p q) (intPolyMul p s) :=
  intPolyRing.left_distrib p q s

private theorem intPoly_right_distrib (p q s : IntPoly) :
    intPolyMul (intPolyAdd p q) s = intPolyAdd (intPolyMul p s) (intPolyMul q s) :=
  r_right_distrib intPolyRing p q s

private theorem intPoly_one_mul (p : IntPoly) : intPolyMul intPolyOne p = p :=
  intPolyRing.one_mul p

private theorem intPoly_zero_mul (p : IntPoly) : intPolyMul intPolyZero p = intPolyZero :=
  r_zero_mul intPolyRing p

private theorem intPoly_add_zero (p : IntPoly) : intPolyAdd p intPolyZero = p :=
  r_add_zero intPolyRing p

private theorem intPolyShift3_mul_right (p q : IntPoly) :
    intPolyShift3 (intPolyMul p q) = intPolyMul p (intPolyShift3 q) := by
  rw [intPolyMul_comm p q, intPolyShift3_mul_left, intPolyMul_comm]

private theorem cuspRing_ext {a b : CuspRing} (h0 : a.p0 = b.p0) (h1 : a.p1 = b.p1) : a = b := by
  cases a; cases b; cases h0; cases h1; rfl

private abbrev cuspRingData : CommRingData where
  Carrier := CuspRing
  zero := cuspZero
  one := cuspOne
  add := cuspAdd
  neg := cuspNeg
  mul := cuspMul
  add_assoc := fun a b c => cuspRing_ext (intPolyRing.add_assoc _ _ _) (intPolyRing.add_assoc _ _ _)
  add_comm := fun a b => cuspRing_ext (intPolyRing.add_comm _ _) (intPolyRing.add_comm _ _)
  zero_add := fun a => cuspRing_ext (intPolyRing.zero_add _) (intPolyRing.zero_add _)
  add_left_neg := fun a => cuspRing_ext (intPolyRing.add_left_neg _) (intPolyRing.add_left_neg _)
  mul_assoc := fun a b c => by
    apply cuspRing_ext
    · dsimp [cuspMul]
      rw [intPoly_right_distrib, intPoly_right_distrib,
          intPoly_left_distrib, intPoly_left_distrib,
          intPolyShift3_add, intPolyShift3_add,
          intPolyShift3_mul_left, intPolyShift3_mul_left,
          intPolyShift3_mul_right, intPolyShift3_mul_right]
      simp only [intPolyMul_assoc]
      rw [intPolyAdd_assoc, intPolyAdd_assoc]
      congr 1
      rw [← intPolyAdd_assoc (intPolyMul (intPolyShift3 a.p1) (intPolyMul b.p1 c.p0)),
          intPolyAdd_comm (intPolyMul (intPolyShift3 a.p1) (intPolyMul b.p1 c.p0)),
          intPolyAdd_assoc]
      congr 1
      · rw [← intPolyShift3_mul_left, intPolyShift3_mul_right]
      · rw [intPolyAdd_comm]
        congr 1
        · rw [← intPolyShift3_mul_right, ← intPolyShift3_mul_right]
        · rw [← intPolyShift3_mul_left, intPolyShift3_mul_right, intPolyShift3_mul_right]
    · dsimp [cuspMul]
      rw [intPoly_right_distrib, intPoly_right_distrib,
          intPoly_left_distrib, intPoly_left_distrib,
          intPolyShift3_mul_left, intPolyShift3_mul_right]
      simp only [intPolyMul_assoc]
      rw [intPolyAdd_assoc, intPolyAdd_assoc]
      congr 1
      rw [intPolyAdd_comm (intPolyMul (intPolyShift3 a.p1) (intPolyMul b.p1 c.p1)),
          intPolyAdd_assoc]
      congr 1
      congr 1
      rw [← intPolyShift3_mul_left, intPolyShift3_mul_right, intPolyShift3_mul_right]
  mul_comm := fun a b => cuspRing_ext
    (by dsimp [cuspMul]; rw [intPolyMul_comm a.p0 b.p0, intPolyMul_comm a.p1 b.p1])
    (by dsimp [cuspMul]; rw [intPolyMul_comm a.p0 b.p1, intPolyMul_comm a.p1 b.p0, intPolyAdd_comm])
  one_mul := fun a => cuspRing_ext
    (by dsimp [cuspMul, cuspOne]
        rw [intPoly_one_mul, intPoly_zero_mul]
        have hsh : intPolyShift3 intPolyZero = intPolyZero := intPoly_ext fun i => by
          dsimp [intPolyShift3, intPolyZero]; split <;> rfl
        rw [hsh, intPoly_add_zero])
    (by dsimp [cuspMul, cuspOne]
        rw [intPoly_one_mul, intPoly_zero_mul, intPoly_add_zero])
  left_distrib := fun a b c => cuspRing_ext
    (by dsimp [cuspMul, cuspAdd]
        rw [intPoly_left_distrib, intPoly_left_distrib, intPolyShift3_add,
            intPolyAdd_assoc, ← intPolyAdd_assoc (intPolyMul a.p0 c.p0),
            intPolyAdd_comm (intPolyMul a.p0 c.p0), intPolyAdd_assoc, ← intPolyAdd_assoc])
    (by dsimp [cuspMul, cuspAdd]
        rw [intPoly_left_distrib, intPoly_left_distrib,
            intPolyAdd_assoc, ← intPolyAdd_assoc (intPolyMul a.p0 c.p1),
            intPolyAdd_comm (intPolyMul a.p0 c.p1), intPolyAdd_assoc, ← intPolyAdd_assoc])

private theorem cusp_u2_eq_v3 : cuspMul cuspU cuspU = cuspMul cuspV (cuspMul cuspV cuspV) := by
  apply cuspRing_ext
  · apply intPoly_ext
    intro i
    dsimp [cuspMul, cuspU, cuspV, intPolyAdd, intPolyShift3, intPolyMul, intPolyOne, intPolyZero, intPolyX]
    simp only [intFinSum_eq_natFinSum]
    by_cases hi : i = 3
    · subst hi
      decide
    · have hL : (if 3 ≤ i then
          natFinSum intRingData (fun k => (if k = 0 then (1 : Int) else 0) * (if i - 3 - k = 0 then 1 else 0)) (i - 3 + 1)
          else 0) = 0 := by
        by_cases h3 : 3 ≤ i
        · rw [if_pos h3]
          apply natFinSum_zero
          intro k hk
          by_cases hk0 : k = 0
          · subst hk0; rw [if_pos rfl, if_neg (by omega)]; rfl
          · rw [if_neg hk0]; exact Int.zero_mul _
        · rw [if_neg h3]
      have hL0 : natFinSum intRingData (fun _ => (0 : Int)) (i + 1) = 0 :=
        natFinSum_zero intRingData _ (i + 1) (fun _ _ => rfl)
      have hR : natFinSum intRingData
          (fun k => (if k = 1 then (1 : Int) else 0) *
            (natFinSum intRingData (fun j => (if j = 1 then (1 : Int) else 0) * (if i - k - j = 1 then 1 else 0)) (i - k + 1) +
              if 3 ≤ i - k then natFinSum intRingData (fun _ => (0 : Int)) (i - k - 3 + 1) else 0))
          (i + 1) = 0 := by
        apply natFinSum_zero
        intro k hk
        by_cases hk1 : k = 1
        · subst hk1
          rw [if_pos rfl]
          have hinner : natFinSum intRingData (fun j => (if j = 1 then (1 : Int) else 0) * (if i - 1 - j = 1 then 1 else 0)) (i - 1 + 1) = 0 := by
            apply natFinSum_zero
            intro j hj
            by_cases hj1 : j = 1
            · subst hj1; rw [if_pos rfl, if_neg (by omega)]; rfl
            · rw [if_neg hj1]; exact Int.zero_mul _
          have hsh0 : (if 3 ≤ i - 1 then natFinSum intRingData (fun _ => (0 : Int)) (i - 1 - 3 + 1) else 0) = 0 := by
            split
            · exact natFinSum_zero intRingData _ _ (fun _ _ => rfl)
            · rfl
          rw [hinner, hsh0]; rfl
        · rw [if_neg hk1]; exact Int.zero_mul _
      have hRsh : ∀ (G : Nat → Int), (if 3 ≤ i then natFinSum intRingData (fun k => (0 : Int) * G k) (i - 3 + 1) else 0) = 0 := by
        intro G
        split
        · exact natFinSum_zero intRingData _ _ (fun _ _ => Int.zero_mul _)
        · rfl
      rw [hL, hL0, hR, hRsh]
  · apply intPoly_ext
    intro i
    dsimp [cuspMul, cuspU, cuspV, intPolyAdd, intPolyMul, intPolyZero]
    simp only [intFinSum_eq_natFinSum]
    rw [natFinSum_zero intRingData _ (i + 1) (fun _ _ => Int.zero_mul _),
        natFinSum_zero intRingData _ (i + 1) (fun _ _ => Int.mul_zero _),
        natFinSum_zero intRingData _ (i + 1) (fun _ _ => Int.zero_mul _)]
    symm
    rw [Int.zero_add, Int.add_zero]
    apply natFinSum_zero
    intro k _
    rw [natFinSum_zero intRingData _ _ (fun _ _ => Int.mul_zero _),
        natFinSum_zero intRingData _ _ (fun _ _ => Int.zero_mul _)]
    exact Int.mul_zero _

private theorem cusp_not_principal :
    ∀ g : CuspRing,
      (∃ a b : CuspRing, g = cuspAdd (cuspMul a cuspU) (cuspMul b cuspV)) →
      (∃ q1 : CuspRing, cuspU = cuspMul q1 g) →
      (∃ q2 : CuspRing, cuspV = cuspMul q2 g) → False := by
  intro g ⟨a, b, hg⟩ ⟨q1, hq1⟩ ⟨q2, hq2⟩
  have hg00 : g.p0.coeff 0 = 0 := by
    rw [hg]
    dsimp [cuspAdd, cuspMul, cuspU, cuspV, intPolyAdd, intPolyShift3, intPolyMul, intPolyZero, intPolyX, intFinSum]
    omega
  have hmul_p0_1 : ∀ q : CuspRing, (cuspMul q g).p0.coeff 1 = q.p0.coeff 0 * g.p0.coeff 1 := by
    intro q
    dsimp [cuspMul, intPolyAdd, intPolyShift3, intPolyMul, intFinSum]
    rw [hg00]
    omega
  have hmul_p1_0 : ∀ q : CuspRing, (cuspMul q g).p1.coeff 0 = q.p0.coeff 0 * g.p1.coeff 0 := by
    intro q
    dsimp [cuspMul, intPolyAdd, intPolyMul, intFinSum]
    rw [hg00]
    omega
  have hu1 : (cuspMul q1 g).p0.coeff 1 = 0 := by
    rw [← hq1]; rfl
  have hu0 : (cuspMul q1 g).p1.coeff 0 = 1 := by
    rw [← hq1]; rfl
  have hv1 : (cuspMul q2 g).p0.coeff 1 = 1 := by
    rw [← hq2]; rfl
  rw [hmul_p0_1] at hu1 hv1
  rw [hmul_p1_0] at hu0
  have hq1_ne : q1.p0.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, Int.zero_mul] at hu0
    omega
  have hg01 : g.p0.coeff 1 = 0 := by
    have hmul0 := Int.mul_eq_zero.mp hu1
    cases hmul0 with
    | inl h => exact False.elim (hq1_ne h)
    | inr h => exact h
  rw [hg01, Int.mul_zero] at hv1
  omega

-- Concrete blowup chart P = A[t] ↠ B = RC[x][t] (y ↦ x * t) for A = RC[x][y]
private def rPow (R : CommRingData) (u : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | n + 1 => R.mul u (rPow R u n)

private theorem rPow_add (R : CommRingData) (u : R.Carrier) (m n : Nat) :
    rPow R u (m + n) = R.mul (rPow R u m) (rPow R u n) := by
  induction m with
  | zero =>
    rw [Nat.zero_add, rPow, R.one_mul]
  | succ m ih =>
    rw [Nat.succ_add, rPow, rPow, ih, R.mul_assoc]

private def evalYToXTFun (RC : CommRingData) (a : PolyOver (polyOverRing RC)) :
    PolyOver (polyOverRing RC) where
  coeff := fun m => polyOverMul RC (a.coeff m) (rPow (polyOverRing RC) (polyOverVar RC) m)
  bound := by
    rcases a.bound with ⟨Na, ha⟩
    refine ⟨Na, fun m hm => ?_⟩
    rw [ha m hm]
    exact r_zero_mul (polyOverRing RC) _

private def evalYToXTHom (RC : CommRingData) :
    RingHomData (polyOverRing (polyOverRing RC)) (polyOverRing (polyOverRing RC)) where
  toFun := evalYToXTFun RC
  map_zero := polyOver_ext fun m => r_zero_mul (polyOverRing RC) _
  map_one := polyOver_ext fun m => by
    dsimp [evalYToXTFun, polyOverConst]
    by_cases hm : m = 0
    · subst hm; exact (polyOverRing RC).one_mul _
    · rw [if_neg hm]; exact r_zero_mul (polyOverRing RC) _
  map_add := fun a b => polyOver_ext fun m =>
    r_right_distrib (polyOverRing RC) (a.coeff m) (b.coeff m) _
  map_mul := fun a b => polyOver_ext fun m => by
    change (polyOverRing RC).mul (natFinSum (polyOverRing RC) (fun k => (polyOverRing RC).mul (a.coeff k) (b.coeff (m - k))) (m + 1))
        (rPow (polyOverRing RC) (polyOverVar RC) m) =
      natFinSum (polyOverRing RC) (fun k => (polyOverRing RC).mul ((evalYToXTFun RC a).coeff k) ((evalYToXTFun RC b).coeff (m - k))) (m + 1)
    rw [← natFinSum_mul_right]
    apply natFinSum_congr
    intro k hk
    have hpow : rPow (polyOverRing RC) (polyOverVar RC) m =
        (polyOverRing RC).mul (rPow (polyOverRing RC) (polyOverVar RC) k)
          (rPow (polyOverRing RC) (polyOverVar RC) (m - k)) := by
      have hadd := rPow_add (polyOverRing RC) (polyOverVar RC) k (m - k)
      have heq : k + (m - k) = m := by omega
      rw [heq] at hadd
      exact hadd
    change (polyOverRing RC).mul ((polyOverRing RC).mul (a.coeff k) (b.coeff (m - k)))
        (rPow (polyOverRing RC) (polyOverVar RC) m) =
      (polyOverRing RC).mul
        ((polyOverRing RC).mul (a.coeff k) (rPow (polyOverRing RC) (polyOverVar RC) k))
        ((polyOverRing RC).mul (b.coeff (m - k)) (rPow (polyOverRing RC) (polyOverVar RC) (m - k)))
    rw [hpow, (polyOverRing RC).mul_assoc, (polyOverRing RC).mul_assoc,
        ← (polyOverRing RC).mul_assoc (b.coeff (m - k)),
        (polyOverRing RC).mul_comm (b.coeff (m - k)) (rPow (polyOverRing RC) (polyOverVar RC) k),
        (polyOverRing RC).mul_assoc]

private theorem rPow_polyOverVar_coeff (R : CommRingData) (k i : Nat) :
    (rPow (polyOverRing R) (polyOverVar R) k).coeff i = if i = k then R.one else R.zero := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    dsimp [rPow]
    rw [polyOverMul_var]
    by_cases hi : 1 ≤ i
    · rw [if_pos hi, ih (i - 1)]
      by_cases h : i = k + 1
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    · rw [if_neg hi, if_neg (by omega)]

private theorem natFinSum_polyOver_coeff (R : CommRingData) (F : Nat → PolyOver R) (N i : Nat) :
    (natFinSum (polyOverRing R) F N).coeff i = natFinSum R (fun k => (F k).coeff i) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    dsimp [natFinSum]
    change R.add ((natFinSum (polyOverRing R) F N).coeff i) ((F N).coeff i) = _
    rw [ih]

private theorem polyOver_eq_sum (R : CommRingData) (p : PolyOver R) (N : Nat)
    (hN : ∀ i : Nat, N ≤ i → p.coeff i = R.zero) :
    p = natFinSum (polyOverRing R)
      (fun k => polyOverMul R (polyOverConst R (p.coeff k)) (rPow (polyOverRing R) (polyOverVar R) k)) N := by
  apply polyOver_ext
  intro i
  rw [natFinSum_polyOver_coeff]
  by_cases hi : i < N
  · rw [natFinSum_single R _ N i hi]
    · rw [polyOverMul_const, rPow_polyOverVar_coeff, if_pos rfl, r_mul_one]
    · intro k _ hki
      rw [polyOverMul_const, rPow_polyOverVar_coeff, if_neg (by omega), r_mul_zero]
  · rw [hN i (by omega)]
    symm
    apply natFinSum_zero
    intro k hk
    rw [polyOverMul_const, rPow_polyOverVar_coeff, if_neg (by omega), r_mul_zero]

private theorem polyOverVar_nzd (R : CommRingData) :
    IsNonZeroDivisor (polyOverRing R) (polyOverVar R) := by
  intro a ha
  apply polyOver_ext
  intro i
  have h1 : (polyOverMul R (polyOverVar R) a).coeff (i + 1) = (polyOverZero R).coeff (i + 1) :=
    congrArg (fun p => p.coeff (i + 1)) ha
  rw [polyOverMul_var, if_pos (by omega)] at h1
  exact h1

private theorem hom_map_natFinSum {R S : CommRingData} (φ : RingHomData R S)
    (F : Nat → R.Carrier) (n : Nat) :
    φ.toFun (natFinSum R F n) = natFinSum S (fun k => φ.toFun (F k)) n := by
  induction n with
  | zero => exact φ.map_zero
  | succ n ih =>
    dsimp [natFinSum]
    rw [φ.map_add, ih]

private theorem hom_map_rPow {R S : CommRingData} (φ : RingHomData R S) (u : R.Carrier) (n : Nat) :
    φ.toFun (rPow R u n) = rPow S (φ.toFun u) n := by
  induction n with
  | zero => exact φ.map_one
  | succ n ih =>
    dsimp [rPow]
    rw [φ.map_mul, ih]

private theorem natFinSum_sub (R : CommRingData) (f g : Nat → R.Carrier) (n : Nat) :
    rSub R (natFinSum R f n) (natFinSum R g n) = natFinSum R (fun k => rSub R (f k) (g k)) n := by
  induction n with
  | zero =>
    dsimp [natFinSum]
    exact r_sub_self R R.zero
  | succ n ih =>
    dsimp [natFinSum]
    rw [← ih]
    unfold rSub
    rw [r_neg_add, R.add_assoc, ← R.add_assoc (f n), R.add_comm (f n) (R.neg (natFinSum R g n)),
        R.add_assoc (R.neg (natFinSum R g n)), ← R.add_assoc]

-- Direct constructive evaluation π : (RC[x][y])[t] → RC[x][t] without needing to choose a bound!
-- Coefficient of t^m in π(p) is ∑_{k=0}^m (evalYToXT (p.coeff k)).coeff (m - k)!
private def blowupPiFun (RC : CommRingData) (p : PolyOver (polyOverRing (polyOverRing RC))) :
    PolyOver (polyOverRing RC) where
  coeff := fun m =>
    natFinSum (polyOverRing RC)
      (fun k => (evalYToXTFun RC (p.coeff k)).coeff (m - k)) (m + 1)
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    -- Find a uniform y-degree bound across p.coeff 0, ..., p.coeff (Np - 1)
    have hmax : ∀ K : Nat, ∃ M : Nat, ∀ k : Nat, k < K →
        ∀ j : Nat, M ≤ j → (p.coeff k).coeff j = (polyOverRing RC).zero := by
      intro K
      induction K with
      | zero => exact ⟨0, fun _ h => by omega⟩
      | succ K ih =>
        rcases ih with ⟨M1, hM1⟩
        rcases (p.coeff K).bound with ⟨M2, hM2⟩
        refine ⟨M1 + M2, fun k hk j hj => ?_⟩
        by_cases hlt : k < K
        · exact hM1 k hlt j (by omega)
        · have heq : k = K := by omega
          subst heq
          exact hM2 j (by omega)
    rcases hmax Np with ⟨M, hM⟩
    refine ⟨Np + M, fun m hm => ?_⟩
    apply natFinSum_zero
    intro k hk
    by_cases hkp : Np ≤ k
    · dsimp [evalYToXTFun]
      rw [hp k hkp]
      exact r_zero_mul (polyOverRing RC) _
    · dsimp [evalYToXTFun]
      rw [hM k (by omega) (m - k) (by omega)]
      exact r_zero_mul (polyOverRing RC) _

private def blowupPiHom (RC : CommRingData) :
    RingHomData (polyOverRing (polyOverRing (polyOverRing RC))) (polyOverRing (polyOverRing RC)) where
  toFun := blowupPiFun RC
  map_zero := polyOver_ext fun m => by
    dsimp [blowupPiFun, polyOverZero]
    apply natFinSum_zero
    intro k _
    exact r_zero_mul (polyOverRing RC) _
  map_one := polyOver_ext fun m => by
    dsimp [blowupPiFun, polyOverConst]
    rw [natFinSum_single (polyOverRing RC) _ (m + 1) 0 (Nat.zero_lt_succ m)]
    · rw [if_pos rfl, Nat.sub_zero]
      dsimp [evalYToXTFun, polyOverConst]
      by_cases hm : m = 0
      · subst hm; exact (polyOverRing RC).one_mul _
      · rw [if_neg hm]; exact r_zero_mul (polyOverRing RC) _
    · intro k _ hk0
      rw [if_neg hk0]
      exact r_zero_mul (polyOverRing RC) _
  map_add := fun p q => polyOver_ext fun m => by
    change natFinSum (polyOverRing RC) (fun k => (evalYToXTFun RC (polyOverAdd (polyOverRing RC) (p.coeff k) (q.coeff k))).coeff (m - k)) (m + 1) =
      (polyOverRing RC).add (natFinSum (polyOverRing RC) (fun k => (evalYToXTFun RC (p.coeff k)).coeff (m - k)) (m + 1))
        (natFinSum (polyOverRing RC) (fun k => (evalYToXTFun RC (q.coeff k)).coeff (m - k)) (m + 1))
    rw [← natFinSum_add]
    apply natFinSum_congr
    intro k _
    exact r_right_distrib (polyOverRing RC) _ _ _
  map_mul := fun p q => polyOver_ext fun m => by
    let B := polyOverRing RC
    let E := evalYToXTHom RC
    -- LHS: ∑_{k ≤ m} (E ((p * q).coeff k)).coeff (m - k)
    --    = ∑_{k ≤ m} ∑_{j ≤ k} (E (p.coeff j) * E (q.coeff (k - j))).coeff (m - k)
    --    = ∑_{k ≤ m} ∑_{j ≤ k} ∑_{r ≤ m - k} (E (p.coeff j)).coeff r * (E (q.coeff (k - j))).coeff (m - k - r)
    -- RHS: ∑_{a ≤ m} (∑_{j ≤ a} (E (p.coeff j)).coeff (a - j)) * (∑_{l ≤ m - a} (E (q.coeff l)).coeff (m - a - l))
    -- Let's prove LHS = RHS cleanly via padded sums over (m+1) × (m+1) × (m+1)!
    let F : Nat → Nat → Nat → B.Carrier := fun j r l =>
      if j + r + l ≤ m then
        B.mul ((E.toFun (p.coeff j)).coeff r) ((E.toFun (q.coeff l)).coeff (m - j - r - l))
      else B.zero
    have hL : (blowupPiFun RC (polyOverMul (polyOverRing (polyOverRing RC)) p q)).coeff m =
        natFinSum B (fun j => natFinSum B (fun r => natFinSum B (fun l => F j r l) (m + 1)) (m + 1)) (m + 1) := by
      dsimp [blowupPiFun]
      have h1 : natFinSum B (fun k => (E.toFun ((polyOverMul (polyOverRing (polyOverRing RC)) p q).coeff k)).coeff (m - k)) (m + 1) =
          natFinSum B (fun k => natFinSum B (fun j =>
            if j ≤ k then
              natFinSum B (fun r =>
                if r ≤ m - k then
                  B.mul ((E.toFun (p.coeff j)).coeff r) ((E.toFun (q.coeff (k - j))).coeff (m - k - r))
                else B.zero) (m + 1)
            else B.zero) (m + 1)) (m + 1) := by
        apply natFinSum_congr
        intro k hk
        dsimp [polyOverMul]
        have hsum_E : ∀ (g : Nat → PolyOver (polyOverRing RC)) (n : Nat),
            (E.toFun (natFinSum (polyOverRing (polyOverRing RC)) g n)).coeff (m - k) =
              natFinSum B (fun j => (E.toFun (g j)).coeff (m - k)) n := by
          intro g n
          induction n with
          | zero => dsimp [natFinSum]; rw [E.map_zero]; rfl
          | succ n ihn =>
            dsimp [natFinSum]
            rw [E.map_add]
            change B.add ((E.toFun _).coeff (m - k)) ((E.toFun _).coeff (m - k)) = _
            rw [ihn]
        rw [hsum_E]
        have hpad : ∀ (G : Nat → B.Carrier) (K N : Nat), K ≤ N →
            natFinSum B G K = natFinSum B (fun j => if j < K then G j else B.zero) N := by
          intro G K N hKN
          induction N with
          | zero => have hK0 : K = 0 := (by omega); subst hK0; rfl
          | succ N ih =>
            by_cases hlt : K ≤ N
            · dsimp [natFinSum]; rw [if_neg (by omega), r_add_zero, ih hlt]
            · have hKN1 : K = N + 1 := (by omega); subst hKN1
              apply natFinSum_congr; intro j hj; rw [if_pos hj]
        rw [hpad _ (k + 1) (m + 1) (by omega)]
        apply natFinSum_congr
        intro j _
        by_cases hjk : j ≤ k
        · rw [if_pos (by omega), if_pos hjk]
          change (E.toFun ((polyOverRing (polyOverRing RC)).mul (p.coeff j) (q.coeff (k - j)))).coeff (m - k) = _
          rw [E.map_mul]
          dsimp [polyOverMul]
          rw [hpad _ (m - k + 1) (m + 1) (by omega)]
          apply natFinSum_congr
          intro r _
          by_cases hr : r ≤ m - k
          · rw [if_pos (by omega), if_pos hr]; rfl
          · rw [if_neg (by omega), if_neg hr]
        · rw [if_neg (by omega), if_neg hjk]
      change natFinSum B (fun k => (E.toFun ((polyOverMul (polyOverRing (polyOverRing RC)) p q).coeff k)).coeff (m - k)) (m + 1) = _
      rw [h1, natFinSum_swap B]
      apply natFinSum_congr
      intro j hj
      have hswap_inner : natFinSum B (fun k => if j ≤ k then
            natFinSum B (fun r => if r ≤ m - k then
              B.mul ((E.toFun (p.coeff j)).coeff r) ((E.toFun (q.coeff (k - j))).coeff (m - k - r))
              else B.zero) (m + 1)
            else B.zero) (m + 1) =
          natFinSum B (fun r => natFinSum B (fun k =>
            if j ≤ k ∧ r ≤ m - k then
              B.mul ((E.toFun (p.coeff j)).coeff r) ((E.toFun (q.coeff (k - j))).coeff (m - k - r))
            else B.zero) (m + 1)) (m + 1) := by
        rw [← natFinSum_swap B]
        apply natFinSum_congr
        intro k _
        by_cases hjk : j ≤ k
        · rw [if_pos hjk]
          apply natFinSum_congr
          intro r _
          by_cases hr : r ≤ m - k
          · rw [if_pos hr, if_pos ⟨hjk, hr⟩]
          · rw [if_neg hr, if_neg (fun h => hr h.2)]
        · rw [if_neg hjk]
          symm
          apply natFinSum_zero
          intro r _
          rw [if_neg (fun h => hjk h.1)]
      rw [hswap_inner]
      apply natFinSum_congr
      intro r hr
      -- Reindex k = j + l (since j ≤ k ≤ m)
      have hreidx : ∀ (G : Nat → B.Carrier) (j0 n0 : Nat), j0 ≤ n0 →
          natFinSum B (fun k => if j0 ≤ k then G (k - j0) else B.zero) (n0 + 1) =
            natFinSum B (fun l => if j0 + l ≤ n0 then G l else B.zero) (n0 + 1) := by
        intro G j0 n0 hjn
        have hA : natFinSum B (fun k => if j0 ≤ k then G (k - j0) else B.zero) (n0 + 1) =
            natFinSum B G (n0 - j0 + 1) := by
          induction n0 with
          | zero =>
            have : j0 = 0 := by omega
            subst this; simp [natFinSum]
          | succ n0 ih =>
            by_cases hlt : j0 ≤ n0
            · have heq1 : n0 + 1 - j0 + 1 = (n0 - j0 + 1) + 1 := by omega
              rw [heq1]
              change B.add (natFinSum B (fun k => if j0 ≤ k then G (k - j0) else B.zero) (n0 + 1))
                  (if j0 ≤ n0 + 1 then G (n0 + 1 - j0) else B.zero) =
                B.add (natFinSum B G (n0 - j0 + 1)) (G (n0 - j0 + 1))
              rw [ih hlt, if_pos (by omega)]
              have heq2 : n0 + 1 - j0 = n0 - j0 + 1 := by omega
              rw [heq2]
            · have : j0 = n0 + 1 := by omega
              subst this
              have heq1 : n0 + 1 - (n0 + 1) + 1 = 1 := by omega
              rw [heq1]
              change B.add (natFinSum B (fun k => if n0 + 1 ≤ k then G (k - (n0 + 1)) else B.zero) (n0 + 1))
                  (if n0 + 1 ≤ n0 + 1 then G (n0 + 1 - (n0 + 1)) else B.zero) = B.add B.zero (G 0)
              rw [natFinSum_zero B _ (n0 + 1) (fun k hk => by rw [if_neg (by omega)]),
                  if_pos (Nat.le_refl _), Nat.sub_self]
        have hB : natFinSum B (fun l => if j0 + l ≤ n0 then G l else B.zero) (n0 + 1) =
            natFinSum B G (n0 - j0 + 1) := by
          have hpad : ∀ (K N : Nat), K ≤ N →
              natFinSum B G K = natFinSum B (fun l => if l < K then G l else B.zero) N := by
            intro K N hKN
            induction N with
            | zero => have hK0 : K = 0 := (by omega); subst hK0; rfl
            | succ N ih =>
              by_cases hlt : K ≤ N
              · dsimp [natFinSum]; rw [if_neg (by omega), r_add_zero, ih hlt]
              · have hKN1 : K = N + 1 := (by omega); subst hKN1
                apply natFinSum_congr; intro l hl; rw [if_pos hl]
          rw [hpad (n0 - j0 + 1) (n0 + 1) (by omega)]
          apply natFinSum_congr
          intro l _
          by_cases hl : j0 + l ≤ n0
          · rw [if_pos hl, if_pos (by omega)]
          · rw [if_neg hl, if_neg (by omega)]
        rw [hA, hB]
      have hconv : natFinSum B (fun k =>
          if j ≤ k ∧ r ≤ m - k then
            B.mul ((E.toFun (p.coeff j)).coeff r) ((E.toFun (q.coeff (k - j))).coeff (m - k - r))
          else B.zero) (m + 1) =
          natFinSum B (fun k =>
            if j ≤ k then
              (if r ≤ m - (j + (k - j)) then
                B.mul ((E.toFun (p.coeff j)).coeff r) ((E.toFun (q.coeff (k - j))).coeff (m - (j + (k - j)) - r))
              else B.zero)
            else B.zero) (m + 1) := by
        apply natFinSum_congr
        intro k _
        by_cases hjk : j ≤ k
        · have hk_eq : j + (k - j) = k := by omega
          rw [if_pos hjk, hk_eq]
          by_cases hrk : r ≤ m - k
          · rw [if_pos ⟨hjk, hrk⟩, if_pos hrk]
          · rw [if_neg (fun h => hrk h.2), if_neg hrk]
        · rw [if_neg (fun h => hjk h.1), if_neg hjk]
      rw [hconv, hreidx (fun l => if r ≤ m - (j + l) then
            B.mul ((E.toFun (p.coeff j)).coeff r) ((E.toFun (q.coeff l)).coeff (m - (j + l) - r))
            else B.zero) j m (by omega)]
      apply natFinSum_congr
      intro l _
      dsimp only [F]
      by_cases hsum : j + r + l ≤ m
      · rw [if_pos (by omega), if_pos (by omega), if_pos hsum]
        have hsub : m - (j + l) - r = m - j - r - l := by omega
        rw [hsub]
      · rw [if_neg hsum]
        by_cases hjl : j + l ≤ m
        · rw [if_pos hjl, if_neg (by omega)]
        · rw [if_neg hjl]
    have hR : (polyOverMul (polyOverRing RC) (blowupPiFun RC p) (blowupPiFun RC q)).coeff m =
        natFinSum B (fun j => natFinSum B (fun r => natFinSum B (fun l => F j r l) (m + 1)) (m + 1)) (m + 1) := by
      dsimp [polyOverMul, blowupPiFun]
      have h1 : natFinSum B (fun a =>
          B.mul (natFinSum B (fun j => (E.toFun (p.coeff j)).coeff (a - j)) (a + 1))
                (natFinSum B (fun l => (E.toFun (q.coeff l)).coeff (m - a - l)) (m - a + 1))) (m + 1) =
          natFinSum B (fun a => natFinSum B (fun j =>
            if j ≤ a then
              natFinSum B (fun l =>
                if l ≤ m - a then
                  B.mul ((E.toFun (p.coeff j)).coeff (a - j)) ((E.toFun (q.coeff l)).coeff (m - a - l))
                else B.zero) (m + 1)
            else B.zero) (m + 1)) (m + 1) := by
        apply natFinSum_congr
        intro a ha
        rw [← natFinSum_mul_right]
        have hpad : ∀ (G : Nat → B.Carrier) (K N : Nat), K ≤ N →
            natFinSum B G K = natFinSum B (fun i => if i < K then G i else B.zero) N := by
          intro G K N hKN
          induction N with
          | zero => have hK0 : K = 0 := (by omega); subst hK0; rfl
          | succ N ih =>
            by_cases hlt : K ≤ N
            · dsimp [natFinSum]; rw [if_neg (by omega), r_add_zero, ih hlt]
            · have hKN1 : K = N + 1 := (by omega); subst hKN1
              apply natFinSum_congr; intro i hi; rw [if_pos hi]
        rw [hpad _ (a + 1) (m + 1) (by omega)]
        apply natFinSum_congr
        intro j _
        by_cases hja : j ≤ a
        · rw [if_pos (by omega), if_pos hja, ← natFinSum_mul_left, hpad _ (m - a + 1) (m + 1) (by omega)]
          apply natFinSum_congr
          intro l _
          by_cases hl : l ≤ m - a
          · rw [if_pos (by omega), if_pos hl]
          · rw [if_neg (by omega), if_neg hl]
        · rw [if_neg (by omega), if_neg hja]
      change natFinSum B (fun a => B.mul (natFinSum B (fun j => (E.toFun (p.coeff j)).coeff (a - j)) (a + 1)) (natFinSum B (fun l => (E.toFun (q.coeff l)).coeff (m - a - l)) (m - a + 1))) (m + 1) = _
      rw [h1, natFinSum_swap B]
      apply natFinSum_congr
      intro j hj
      -- Reindex a = j + r (since j ≤ a ≤ m)
      have hreidx : ∀ (G : Nat → B.Carrier) (j0 n0 : Nat), j0 ≤ n0 →
          natFinSum B (fun a => if j0 ≤ a then G (a - j0) else B.zero) (n0 + 1) =
            natFinSum B (fun r => if j0 + r ≤ n0 then G r else B.zero) (n0 + 1) := by
        intro G j0 n0 hjn
        have hA : natFinSum B (fun a => if j0 ≤ a then G (a - j0) else B.zero) (n0 + 1) =
            natFinSum B G (n0 - j0 + 1) := by
          induction n0 with
          | zero =>
            have : j0 = 0 := by omega
            subst this; simp [natFinSum]
          | succ n0 ih =>
            by_cases hlt : j0 ≤ n0
            · have heq1 : n0 + 1 - j0 + 1 = (n0 - j0 + 1) + 1 := by omega
              rw [heq1]
              change B.add (natFinSum B (fun a => if j0 ≤ a then G (a - j0) else B.zero) (n0 + 1))
                  (if j0 ≤ n0 + 1 then G (n0 + 1 - j0) else B.zero) =
                B.add (natFinSum B G (n0 - j0 + 1)) (G (n0 - j0 + 1))
              rw [ih hlt, if_pos (by omega)]
              have heq2 : n0 + 1 - j0 = n0 - j0 + 1 := by omega
              rw [heq2]
            · have : j0 = n0 + 1 := by omega
              subst this
              have heq1 : n0 + 1 - (n0 + 1) + 1 = 1 := by omega
              rw [heq1]
              change B.add (natFinSum B (fun a => if n0 + 1 ≤ a then G (a - (n0 + 1)) else B.zero) (n0 + 1))
                  (if n0 + 1 ≤ n0 + 1 then G (n0 + 1 - (n0 + 1)) else B.zero) = B.add B.zero (G 0)
              rw [natFinSum_zero B _ (n0 + 1) (fun a ha => by rw [if_neg (by omega)]),
                  if_pos (Nat.le_refl _), Nat.sub_self]
        have hB : natFinSum B (fun r => if j0 + r ≤ n0 then G r else B.zero) (n0 + 1) =
            natFinSum B G (n0 - j0 + 1) := by
          have hpad : ∀ (K N : Nat), K ≤ N →
              natFinSum B G K = natFinSum B (fun r => if r < K then G r else B.zero) N := by
            intro K N hKN
            induction N with
            | zero => have hK0 : K = 0 := (by omega); subst hK0; rfl
            | succ N ih =>
              by_cases hlt : K ≤ N
              · dsimp [natFinSum]; rw [if_neg (by omega), r_add_zero, ih hlt]
              · have hKN1 : K = N + 1 := (by omega); subst hKN1
                apply natFinSum_congr; intro r hr; rw [if_pos hr]
          rw [hpad (n0 - j0 + 1) (n0 + 1) (by omega)]
          apply natFinSum_congr
          intro r _
          by_cases hr : j0 + r ≤ n0
          · rw [if_pos hr, if_pos (by omega)]
          · rw [if_neg hr, if_neg (by omega)]
        rw [hA, hB]
      have hconv : natFinSum B (fun a =>
          if j ≤ a then
            natFinSum B (fun l =>
              if l ≤ m - a then
                B.mul ((E.toFun (p.coeff j)).coeff (a - j)) ((E.toFun (q.coeff l)).coeff (m - a - l))
              else B.zero) (m + 1)
          else B.zero) (m + 1) =
          natFinSum B (fun a =>
            if j ≤ a then
              natFinSum B (fun l =>
                if l ≤ m - (j + (a - j)) then
                  B.mul ((E.toFun (p.coeff j)).coeff (a - j)) ((E.toFun (q.coeff l)).coeff (m - (j + (a - j)) - l))
                else B.zero) (m + 1)
            else B.zero) (m + 1) := by
        apply natFinSum_congr
        intro a _
        by_cases hja : j ≤ a
        · have ha_eq : j + (a - j) = a := by omega
          rw [if_pos hja, if_pos hja, ha_eq]
        · rw [if_neg hja, if_neg hja]
      rw [hconv, hreidx (fun r => natFinSum B (fun l =>
            if l ≤ m - (j + r) then
              B.mul ((E.toFun (p.coeff j)).coeff r) ((E.toFun (q.coeff l)).coeff (m - (j + r) - l))
            else B.zero) (m + 1)) j m (by omega)]
      apply natFinSum_congr
      intro r _
      by_cases hjr : j + r ≤ m
      · rw [if_pos hjr]
        apply natFinSum_congr
        intro l _
        dsimp only [F]
        by_cases hsum : j + r + l ≤ m
        · rw [if_pos (by omega), if_pos hsum]
          have hsub : m - (j + r) - l = m - j - r - l := by omega
          rw [hsub]
        · rw [if_neg (by omega), if_neg hsum]
      · rw [if_neg hjr]
        symm
        apply natFinSum_zero
        intro l _
        dsimp only [F]
        rw [if_neg (by omega)]
    rw [hL, hR]

private theorem r_sub_pow_step (R : CommRingData) (Y Yn X Xn T Tn q0 g0 : R.Carrier)
    (hq0 : rSub R Yn (R.mul Xn Tn) = R.mul q0 g0)
    (hstep1 : rSub R Y (R.mul X T) = R.neg g0) :
    rSub R (R.mul Y Yn) (R.mul (R.mul X Xn) (R.mul T Tn)) =
      R.mul (rSub R (R.mul Y q0) (R.mul Xn Tn)) g0 := by
  have hgoal_eq : rSub R (R.mul Y Yn) (R.mul (R.mul X Xn) (R.mul T Tn)) =
      R.add (R.mul Y (rSub R Yn (R.mul Xn Tn)))
            (R.mul (rSub R Y (R.mul X T)) (R.mul Xn Tn)) := by
    unfold rSub
    rw [R.left_distrib, r_neg_mul_right, r_right_distrib, r_neg_mul_left,
        R.add_assoc, ← R.add_assoc (R.neg (R.mul Y (R.mul Xn Tn))),
        R.add_left_neg, R.zero_add]
    congr 2
    rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc Xn T Tn, R.mul_comm Xn T, R.mul_assoc T Xn Tn]
  rw [hgoal_eq, hq0, hstep1, r_neg_mul_left, ← R.mul_assoc Y q0 g0,
      R.mul_comm g0 (R.mul Xn Tn), ← r_neg_mul_left]
  unfold rSub
  rw [r_right_distrib]

private theorem part2_singular_cusp_blowup :
    ∃ RC : CommRingData,
      RC.Carrier = CuspRing ∧
      (∀ (hRC : RC.Carrier = CuspRing),
        cast hRC RC.zero = cuspZero ∧
        cast hRC RC.one = cuspOne ∧
        (∀ a b : CuspRing, cast hRC (RC.add (cast hRC.symm a) (cast hRC.symm b)) = cuspAdd a b) ∧
        (∀ a : CuspRing, cast hRC (RC.neg (cast hRC.symm a)) = cuspNeg a) ∧
        (∀ a b : CuspRing, cast hRC (RC.mul (cast hRC.symm a) (cast hRC.symm b)) = cuspMul a b) ∧
        (cuspMul cuspU cuspU = cuspMul cuspV (cuspMul cuspV cuspV)) ∧
        (∀ g : CuspRing,
          (∃ a b : CuspRing, g = cuspAdd (cuspMul a cuspU) (cuspMul b cuspV)) →
          (∃ q1 : CuspRing, cuspU = cuspMul q1 g) →
          (∃ q2 : CuspRing, cuspV = cuspMul q2 g) → False) ∧
        (∃ (RCX A P B : CommRingData)
           (ι : RingHomData A P) (π : RingHomData P B)
           (f0 : A.Carrier) (f : Fin 1 → A.Carrier)
           (t : Fin 1 → P.Carrier)
           (del : Fin 1 → Derivation A P ι),
          RCX.Carrier = PolyOver RC ∧
          A.Carrier = PolyOver RCX ∧
          P.Carrier = PolyOver A ∧
          B.Carrier = PolyOver RCX ∧
          (∀ b : B.Carrier, ∃ x : P.Carrier, π.toFun x = b) ∧
          (∀ j k : Fin 1, (del j).toFun (t k) = if j = k then P.one else P.zero) ∧
          (let g : Fin 1 → P.Carrier := fun j => rSub P (P.mul (ι.toFun f0) (t j)) (ι.toFun (f j))
           (∀ x : P.Carrier, π.toFun x = B.zero ↔ InIdeal P g x) ∧
           IsRegularSeq P g ∧
           IsNonZeroDivisor B (π.toFun (ι.toFun f0))))) := by
  let RC := cuspRingData
  let RCX := polyOverRing RC
  let A := polyOverRing RCX
  let P := polyOverRing A
  let B := polyOverRing RCX
  let ι : RingHomData A P := polyOverConstHom A
  let π : RingHomData P B := blowupPiHom RC
  let f0 : A.Carrier := polyOverConst RCX (polyOverVar RC)
  let f : Fin 1 → A.Carrier := fun _ => polyOverVar RCX
  let t : Fin 1 → P.Carrier := fun _ => polyOverVar A
  let del : Fin 1 → Derivation A P ι := fun _ => polyOverDeriv A
  let g0 : P.Carrier := rSub P (P.mul (ι.toFun f0) (t ⟨0, by decide⟩)) (ι.toFun (f ⟨0, by decide⟩))
  -- Section lift : B → P sending ∑ b_k(x) t^k ↦ ∑ (const_y b_k(x)) t^k
  let liftB : B.Carrier → P.Carrier := fun b => {
    coeff := fun k => polyOverConst RCX (b.coeff k)
    bound := by
      rcases b.bound with ⟨Nb, hb⟩
      refine ⟨Nb, fun k hk => ?_⟩
      rw [hb k hk]
      exact (polyOverConstHom RCX).map_zero
  }
  have hpi_lift : ∀ b : B.Carrier, π.toFun (liftB b) = b := by
    intro b
    apply polyOver_ext
    intro m
    dsimp [π, blowupPiHom, blowupPiFun, liftB]
    rw [natFinSum_single RCX _ (m + 1) m (Nat.lt_succ_self m)]
    · rw [Nat.sub_self]
      dsimp [evalYToXTFun, polyOverConst]
      exact r_mul_one RCX (b.coeff m)
    · intro k hk hkm
      dsimp [evalYToXTFun, polyOverConst]
      rw [if_neg (by omega)]
      exact r_zero_mul RCX _
  -- Show ι(f0) * t0 - ι(y) ∈ ker(π)
  have hpi_g0 : π.toFun g0 = B.zero := by
    dsimp only [g0]
    rw [hom_map_sub, π.map_mul]
    have h1 : π.toFun (ι.toFun f0) = polyOverConst RCX (polyOverVar RC) := by
      apply polyOver_ext
      intro m
      dsimp [π, blowupPiHom, blowupPiFun, ι, polyOverConstHom, polyOverConst, f0]
      rw [natFinSum_single RCX _ (m + 1) 0 (Nat.zero_lt_succ m)]
      · rw [if_pos rfl, Nat.sub_zero]
        dsimp [evalYToXTFun, polyOverConst]
        by_cases hm : m = 0
        · subst hm; exact r_mul_one RCX _
        · rw [if_neg hm]; exact r_zero_mul RCX _
      · intro k _ hk0
        rw [if_neg hk0]; exact r_zero_mul RCX _
    have h2 : π.toFun (t ⟨0, by decide⟩) = polyOverVar RCX := by
      apply polyOver_ext
      intro m
      dsimp [π, blowupPiHom, blowupPiFun, t, polyOverVar]
      by_cases hm : m = 1
      · subst hm
        rw [natFinSum_single RCX _ 2 1 (by omega)]
        · rw [if_pos rfl, Nat.sub_self]
          dsimp [evalYToXTFun, polyOverConst]
          exact RCX.one_mul _
        · intro k hk hk1
          rw [if_neg hk1]; exact r_zero_mul RCX _
      · rw [if_neg hm]
        apply natFinSum_zero
        intro k hk
        by_cases hk1 : k = 1
        · subst hk1
          rw [if_pos rfl]
          dsimp [evalYToXTFun, polyOverConst]
          change RCX.mul (if m - 1 = 0 then RCX.one else RCX.zero) _ = RCX.zero
          rw [if_neg (by omega)]; exact r_zero_mul RCX _
        · rw [if_neg hk1]; exact r_zero_mul RCX _
    have h3 : π.toFun (ι.toFun (f ⟨0, by decide⟩)) =
        polyOverMul RCX (polyOverConst RCX (polyOverVar RC)) (polyOverVar RCX) := by
      apply polyOver_ext
      intro m
      rw [polyOverMul_const]
      dsimp [π, blowupPiHom, blowupPiFun, ι, polyOverConstHom, polyOverConst, f, polyOverVar]
      rw [natFinSum_single RCX _ (m + 1) 0 (Nat.zero_lt_succ m)]
      · rw [if_pos rfl, Nat.sub_zero]
        dsimp [evalYToXTFun, polyOverVar]
        by_cases hm : m = 1
        · subst hm
          change RCX.mul RCX.one (RCX.mul (polyOverVar RC) RCX.one) = RCX.mul (polyOverVar RC) RCX.one
          rw [RCX.one_mul]
        · rw [if_neg hm]
          change RCX.mul RCX.zero _ = RCX.mul (polyOverVar RC) RCX.zero
          rw [r_zero_mul RCX, r_mul_zero RCX]
      · intro k _ hk0
        rw [if_neg hk0]; exact r_zero_mul RCX _
    rw [h1, h2, h3, r_sub_self]
  -- Show ∀ p ∈ P, p - liftB (π p) ∈ (g0)
  have hsub_div : ∀ p : P.Carrier, ∃ q : P.Carrier, rSub P p (liftB (π.toFun p)) = P.mul q g0 := by
    -- First show for any a ∈ A, ι(a) - liftB(evalYToXT(a)) is a multiple of g0
    have hA_div : ∀ a : A.Carrier,
        ∃ q : P.Carrier, rSub P (ι.toFun a) (liftB (evalYToXTFun RC a)) = P.mul q g0 := by
      intro a
      rcases a.bound with ⟨Na, ha⟩
      -- Show by induction on N that ∑_{m < N} (ι(c_m * y^m) - ι(c_m * x^m) * t^m) is a multiple of g0
      have hterm : ∀ (m : Nat) (c : RCX.Carrier),
          ∃ q : P.Carrier,
            rSub P (ι.toFun (A.mul (polyOverConst RCX c) (rPow A (polyOverVar RCX) m)))
              (P.mul (ι.toFun (polyOverConst RCX (RCX.mul c (rPow RCX (polyOverVar RC) m))))
                (rPow P (polyOverVar A) m)) = P.mul q g0 := by
        intro m c
        -- It suffices to show ι(y^m) - ι(x^m) * t^m = q0 * g0
        have hpow_div : ∀ n : Nat,
            ∃ q0 : P.Carrier,
              rSub P (ι.toFun (rPow A (polyOverVar RCX) n))
                (P.mul (ι.toFun (polyOverConst RCX (rPow RCX (polyOverVar RC) n)))
                  (rPow P (polyOverVar A) n)) = P.mul q0 g0 := by
          intro n
          induction n with
          | zero =>
            refine ⟨P.zero, ?_⟩
            dsimp [rPow]
            rw [ι.map_one, r_mul_one P, r_sub_self, r_zero_mul]
          | succ n ihn =>
            rcases ihn with ⟨q0, hq0⟩
            -- y^{n+1} - x^{n+1} t^{n+1}
            -- = y * (y^n - x^n t^n) + (y - x t) * (x^n t^n)
            -- = (y * q0 - x^n t^n) * g0
            refine ⟨rSub P (P.mul (ι.toFun (polyOverVar RCX)) q0)
                (P.mul (ι.toFun (polyOverConst RCX (rPow RCX (polyOverVar RC) n)))
                  (rPow P (polyOverVar A) n)), ?_⟩
            have hstep1 : rSub P (ι.toFun (polyOverVar RCX)) (P.mul (ι.toFun f0) (polyOverVar A)) =
                P.neg g0 := by
              dsimp only [g0, f, t]
              exact (r_neg_sub P _ _).symm
            have hpow_const : polyOverConst RCX (RCX.mul (polyOverVar RC) (rPow RCX (polyOverVar RC) n)) =
                A.mul f0 (polyOverConst RCX (rPow RCX (polyOverVar RC) n)) :=
              (polyOverConstHom RCX).map_mul _ _
            dsimp only [rPow]
            rw [ι.map_mul, hpow_const, ι.map_mul]
            exact r_sub_pow_step P _ _ _ _ _ _ q0 g0 hq0 hstep1
        rcases hpow_div m with ⟨q0, hq0⟩
        refine ⟨P.mul (ι.toFun (polyOverConst RCX c)) q0, ?_⟩
        have hcm : polyOverConst RCX (RCX.mul c (rPow RCX (polyOverVar RC) m)) =
            A.mul (polyOverConst RCX c) (polyOverConst RCX (rPow RCX (polyOverVar RC) m)) :=
          (polyOverConstHom RCX).map_mul _ _
        rw [ι.map_mul, hcm, ι.map_mul, P.mul_assoc (ι.toFun (polyOverConst RCX c))]
        unfold rSub
        rw [← r_neg_mul_right, ← P.left_distrib]
        have hq0' : P.add (ι.toFun (rPow A (polyOverVar RCX) m))
            (P.neg (P.mul (ι.toFun (polyOverConst RCX (rPow RCX (polyOverVar RC) m)))
              (rPow P (polyOverVar A) m))) = P.mul q0 g0 := hq0
        rw [hq0', P.mul_assoc]
      have hA_eq := polyOver_eq_sum RCX a Na ha
      have hEA_bound : ∀ m : Nat, Na ≤ m → (evalYToXTFun RC a).coeff m = RCX.zero := by
        intro m hm
        change RCX.mul (a.coeff m) _ = RCX.zero
        rw [ha m hm, r_zero_mul RCX]
      have hLB_eq : liftB (evalYToXTFun RC a) =
          natFinSum P (fun m =>
            P.mul (ι.toFun (polyOverConst RCX (RCX.mul (a.coeff m) (rPow RCX (polyOverVar RC) m))))
              (rPow P (polyOverVar A) m)) Na := by
        have h1 := polyOver_eq_sum A (liftB (evalYToXTFun RC a)) Na (fun m hm => by
          dsimp [liftB]
          rw [hEA_bound m hm]
          exact (polyOverConstHom RCX).map_zero)
        exact h1
      have hsum_div : ∀ K : Nat,
          ∃ q : P.Carrier,
            rSub P
              (natFinSum P (fun m => ι.toFun (A.mul (polyOverConst RCX (a.coeff m)) (rPow A (polyOverVar RCX) m))) K)
              (natFinSum P (fun m => P.mul (ι.toFun (polyOverConst RCX (RCX.mul (a.coeff m) (rPow RCX (polyOverVar RC) m))))
                (rPow P (polyOverVar A) m)) K) = P.mul q g0 := by
        intro K
        induction K with
        | zero =>
          refine ⟨P.zero, ?_⟩
          dsimp [natFinSum]
          rw [r_sub_self, r_zero_mul]
        | succ K ihK =>
          rcases ihK with ⟨q1, hq1⟩
          rcases hterm K (a.coeff K) with ⟨q2, hq2⟩
          refine ⟨P.add q1 q2, ?_⟩
          rw [natFinSum_sub]
          dsimp [natFinSum]
          rw [← natFinSum_sub, hq1, hq2, r_right_distrib]
      rcases hsum_div Na with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h1 : ι.toFun a = natFinSum P (fun m => ι.toFun (A.mul (polyOverConst RCX (a.coeff m)) (rPow A (polyOverVar RCX) m))) Na := by
        rw [← hom_map_natFinSum]
        exact congrArg ι.toFun hA_eq
      rw [h1, hLB_eq]
      exact hq
    -- liftB as a RingHomData B P
    let liftBHom : RingHomData B P := {
      toFun := liftB
      map_zero := polyOver_ext fun k => (polyOverConstHom RCX).map_zero
      map_one := polyOver_ext fun k => by
        change polyOverConst RCX (if k = 0 then RCX.one else RCX.zero) = if k = 0 then A.one else A.zero
        by_cases hk : k = 0
        · simp only [if_pos hk]; rfl
        · simp only [if_neg hk]; exact (polyOverConstHom RCX).map_zero
      map_add := fun b1 b2 => polyOver_ext fun k => (polyOverConstHom RCX).map_add (b1.coeff k) (b2.coeff k)
      map_mul := fun b1 b2 => polyOver_ext fun k => by
        dsimp [liftB, polyOverMul]
        change (polyOverConstHom RCX).toFun (natFinSum RCX (fun j => RCX.mul (b1.coeff j) (b2.coeff (k - j))) (k + 1)) = _
        rw [hom_map_natFinSum]
        apply natFinSum_congr
        intro j _
        exact (polyOverConstHom RCX).map_mul (b1.coeff j) (b2.coeff (k - j))
    }
    have hpi_iota : ∀ a : A.Carrier, π.toFun (ι.toFun a) = evalYToXTFun RC a := by
      intro a
      apply polyOver_ext
      intro m
      dsimp [π, blowupPiHom, blowupPiFun, ι, polyOverConstHom, polyOverConst]
      rw [natFinSum_single RCX _ (m + 1) 0 (Nat.zero_lt_succ m)]
      · rw [if_pos rfl, Nat.sub_zero]
      · intro k _ hk0
        rw [if_neg hk0]
        dsimp [evalYToXTFun]
        exact r_zero_mul RCX _
    have hpi_t : π.toFun (polyOverVar A) = polyOverVar RCX := by
      apply polyOver_ext
      intro m
      dsimp [π, blowupPiHom, blowupPiFun, polyOverVar]
      by_cases hm : m = 1
      · subst hm
        rw [natFinSum_single RCX _ 2 1 (by omega)]
        · rw [if_pos rfl, Nat.sub_self]
          dsimp [evalYToXTFun, polyOverConst]
          exact RCX.one_mul _
        · intro k _ hk1
          rw [if_neg hk1]; exact r_zero_mul RCX _
      · rw [if_neg hm]
        apply natFinSum_zero
        intro k _
        by_cases hk1 : k = 1
        · subst hk1
          rw [if_pos rfl]
          dsimp [evalYToXTFun, polyOverConst]
          change RCX.mul (if m - 1 = 0 then RCX.one else RCX.zero) _ = RCX.zero
          rw [if_neg (by omega)]; exact r_zero_mul RCX _
        · rw [if_neg hk1]; exact r_zero_mul RCX _
    have hliftB_t : liftB (polyOverVar RCX) = polyOverVar A := by
      apply polyOver_ext
      intro k
      dsimp [liftB, polyOverVar]
      by_cases hk : k = 1
      · simp only [if_pos hk]; rfl
      · simp only [if_neg hk]; exact (polyOverConstHom RCX).map_zero
    intro p
    rcases p.bound with ⟨Np, hp⟩
    have hp_eq := polyOver_eq_sum A p Np hp
    have hsum_p : ∀ K : Nat,
        ∃ q : P.Carrier,
          rSub P
            (natFinSum P (fun k => P.mul (ι.toFun (p.coeff k)) (rPow P (polyOverVar A) k)) K)
            (natFinSum P (fun k => P.mul (liftB (evalYToXTFun RC (p.coeff k))) (rPow P (polyOverVar A) k)) K) =
          P.mul q g0 := by
      intro K
      induction K with
      | zero =>
        refine ⟨P.zero, ?_⟩
        dsimp [natFinSum]
        rw [r_sub_self, r_zero_mul]
      | succ K ihK =>
        rcases ihK with ⟨q1, hq1⟩
        rcases hA_div (p.coeff K) with ⟨q2, hq2⟩
        refine ⟨P.add q1 (P.mul q2 (rPow P (polyOverVar A) K)), ?_⟩
        rw [natFinSum_sub]
        dsimp [natFinSum]
        rw [← natFinSum_sub, hq1]
        have hK : rSub P (P.mul (ι.toFun (p.coeff K)) (rPow P (polyOverVar A) K))
            (P.mul (liftB (evalYToXTFun RC (p.coeff K))) (rPow P (polyOverVar A) K)) =
            P.mul (P.mul q2 (rPow P (polyOverVar A) K)) g0 := by
          unfold rSub
          rw [← r_neg_mul_left, ← r_right_distrib]
          have hq2' : P.add (ι.toFun (p.coeff K)) (P.neg (liftB (evalYToXTFun RC (p.coeff K)))) = P.mul q2 g0 := hq2
          rw [hq2', P.mul_assoc, P.mul_comm g0 (rPow P (polyOverVar A) K), ← P.mul_assoc]
        rw [hK, r_right_distrib]
    rcases hsum_p Np with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hlift_pi : liftB (π.toFun p) =
        natFinSum P (fun k => P.mul (liftB (evalYToXTFun RC (p.coeff k))) (rPow P (polyOverVar A) k)) Np := by
      have h1 : liftB (π.toFun p) = liftBHom.toFun (π.toFun (natFinSum P (fun k => P.mul (ι.toFun (p.coeff k)) (rPow P (polyOverVar A) k)) Np)) :=
        congrArg (fun x => liftB (π.toFun x)) hp_eq
      rw [h1, hom_map_natFinSum, hom_map_natFinSum]
      apply natFinSum_congr
      intro k _
      rw [π.map_mul, liftBHom.map_mul, hpi_iota, hom_map_rPow, hpi_t, hom_map_rPow]
      change P.mul (liftB (evalYToXTFun RC (p.coeff k))) (rPow P (liftB (polyOverVar RCX)) k) = _
      rw [hliftB_t]
    have h2 : rSub P p (liftB (π.toFun p)) =
        rSub P (natFinSum P (fun k => P.mul (ι.toFun (p.coeff k)) (rPow P (polyOverVar A) k)) Np)
          (natFinSum P (fun k => P.mul (liftB (evalYToXTFun RC (p.coeff k))) (rPow P (polyOverVar A) k)) Np) :=
      by rw [hlift_pi]; exact congrArg (fun x => rSub P x _) hp_eq
    rw [h2]
    exact hq
  -- Verify ker(π) = (g)
  let g : Fin 1 → P.Carrier := fun j => rSub P (P.mul (ι.toFun f0) (t j)) (ι.toFun (f j))
  have hg_eq : g ⟨0, by decide⟩ = g0 := rfl
  have hker : ∀ x : P.Carrier, π.toFun x = B.zero ↔ InIdeal P g x := by
    intro x
    constructor
    · intro hx
      rcases hsub_div x with ⟨q, hq⟩
      rw [hx] at hq
      have hlb0 : liftB B.zero = P.zero := polyOver_ext fun _ => (polyOverConstHom RCX).map_zero
      rw [hlb0, r_sub_zero] at hq
      refine ⟨fun _ => q, ?_⟩
      change x = P.add P.zero (P.mul q g0)
      rw [P.zero_add]
      exact hq
    · rintro ⟨c, hc⟩
      have hx : x = P.mul (c ⟨0, by decide⟩) g0 := by
        rw [hc]
        change P.add P.zero (P.mul (c ⟨0, by decide⟩) g0) = _
        exact P.zero_add _
      rw [hx, π.map_mul, hpi_g0, r_mul_zero]
  -- Verify IsRegularSeq P g: g0 = x*t - y is a non-zerodivisor in P = A[t]
  have hreg : IsRegularSeq P g := by
    intro i h hmul
    have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi0
    rcases hmul with ⟨c, hc⟩
    have hprod : P.mul g0 h = P.zero := by
      rw [hc]
      rfl
    have hg0_0 : g0.coeff 0 = A.neg (polyOverVar RCX) := by
      dsimp [g0, rSub, P, ι, polyOverConstHom, t, f, f0, polyOverAdd, polyOverNeg]
      rw [polyOverMul_const]
      dsimp [polyOverVar, polyOverConst]
      rw [r_mul_zero A, A.zero_add]
    have hg0_1 : g0.coeff 1 = f0 := by
      dsimp [g0, rSub, P, ι, polyOverConstHom, t, f, f0, polyOverAdd, polyOverNeg]
      rw [polyOverMul_const]
      dsimp [polyOverVar, polyOverConst]
      rw [r_mul_one A, r_neg_zero A, r_add_zero A]
    have hg0_ge2 : ∀ k : Nat, 2 ≤ k → g0.coeff k = A.zero := by
      intro k hk
      dsimp [g0, rSub, P, ι, polyOverConstHom, t, f, f0, polyOverAdd, polyOverNeg]
      rw [polyOverMul_const]
      dsimp [polyOverVar, polyOverConst]
      rw [if_neg (by omega), if_neg (by omega), r_mul_zero A, r_neg_zero A, A.zero_add]
    have hnegy_nzd : ∀ a : A.Carrier, A.mul (A.neg (polyOverVar RCX)) a = A.zero → a = A.zero := by
      intro a ha
      rw [r_neg_mul_left] at ha
      have ha' : A.mul (polyOverVar RCX) a = A.zero := by
        have h1 := congrArg A.neg ha
        rw [r_neg_neg, r_neg_zero] at h1
        exact h1
      exact polyOverVar_nzd RCX a ha'
    have hh_zero : ∀ k : Nat, h.coeff k = A.zero := by
      intro k
      induction k with
      | zero =>
        have h0 : (P.mul g0 h).coeff 0 = A.zero := congrArg (fun p => p.coeff 0) hprod
        dsimp [P, polyOverMul, natFinSum] at h0
        rw [A.zero_add, hg0_0] at h0
        exact hnegy_nzd (h.coeff 0) h0
      | succ k ihk =>
        have hk1 : (P.mul g0 h).coeff (k + 1) = A.zero := congrArg (fun p => p.coeff (k + 1)) hprod
        dsimp [P, polyOverMul] at hk1
        have hstep : natFinSum A (fun j => A.mul (g0.coeff j) (h.coeff (k + 1 - j))) (k + 2) =
            A.add (A.mul (g0.coeff 0) (h.coeff (k + 1))) (A.mul (g0.coeff 1) (h.coeff k)) := by
          have hpad2 : ∀ N : Nat, 2 ≤ N →
              natFinSum A (fun j => A.mul (g0.coeff j) (h.coeff (k + 1 - j))) N =
              A.add (A.mul (g0.coeff 0) (h.coeff (k + 1))) (A.mul (g0.coeff 1) (h.coeff k)) := by
            intro N hN
            induction N with
            | zero => omega
            | succ N ihN =>
              by_cases hN2 : 2 ≤ N
              · dsimp [natFinSum]
                rw [hg0_ge2 N hN2, r_zero_mul A, r_add_zero A, ihN hN2]
              · have hNeq : N = 1 := by omega
                subst hNeq
                dsimp [natFinSum]
                rw [A.zero_add]
          exact hpad2 (k + 2) (by omega)
        rw [hstep, hg0_0, hg0_1, ihk, r_mul_zero A, r_add_zero A] at hk1
        exact hnegy_nzd (h.coeff (k + 1)) hk1
    refine ⟨fun _ => P.zero, ?_⟩
    exact polyOver_ext hh_zero
  -- Verify IsNonZeroDivisor B (π(ι(f0)))
  have hnz_f0 : IsNonZeroDivisor B (π.toFun (ι.toFun f0)) := by
    have h1 : π.toFun (ι.toFun f0) = polyOverConst RCX (polyOverVar RC) := by
      apply polyOver_ext
      intro m
      dsimp [π, blowupPiHom, blowupPiFun, ι, polyOverConstHom, polyOverConst, f0]
      rw [natFinSum_single RCX _ (m + 1) 0 (Nat.zero_lt_succ m)]
      · rw [if_pos rfl, Nat.sub_zero]
        dsimp [evalYToXTFun, polyOverConst]
        by_cases hm : m = 0
        · subst hm; exact r_mul_one RCX _
        · rw [if_neg hm]; exact r_zero_mul RCX _
      · intro k _ hk0
        rw [if_neg hk0]; exact r_zero_mul RCX _
    rw [h1]
    intro b hb
    apply polyOver_ext
    intro m
    have hm : (polyOverMul RCX (polyOverConst RCX (polyOverVar RC)) b).coeff m = RCX.zero :=
      congrArg (fun p => p.coeff m) hb
    rw [polyOverMul_const] at hm
    exact polyOverVar_nzd RC (b.coeff m) hm
  -- Verify (del j).toFun (t k) = δ_{jk}
  have hdel_t : ∀ j k : Fin 1, (del j).toFun (t k) = if j = k then P.one else P.zero := by
    intro j k
    have hjk : j = k := Fin.ext (by omega)
    rw [if_pos hjk]
    apply polyOver_ext
    intro i
    dsimp [del, t, polyOverDeriv, polyOverDerivFun, polyOverVar, P, polyOverConst]
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl, if_pos rfl]
      dsimp [natCastR]
      rw [A.zero_add, A.one_mul]
    · rw [if_neg (by omega), if_neg hi, r_mul_zero A]
  refine ⟨RC, rfl, fun hRC => ?_⟩
  refine ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, cusp_u2_eq_v3, cusp_not_principal, ?_⟩
  exact ⟨RCX, A, P, B, ι, π, f0, f, t, del, rfl, rfl, rfl, rfl,
    fun b => ⟨liftB b, hpi_lift b⟩, hdel_t, hker, hreg, hnz_f0⟩

/-! ## Section 5: Concrete Nodal Curve `A_node = Z[x, y]/(xy)` and Part 3 -/

private theorem nodeRing_ext {a b : NodeRing} (hx : a.px = b.px) (hy : a.qy = b.qy) : a = b := by
  cases a; cases b; cases hx; cases hy; rfl

private abbrev nodeRingData : CommRingData where
  Carrier := NodeRing
  zero := nodeZero
  one := nodeOne
  add := nodeAdd
  neg := nodeNeg
  mul := nodeMul
  add_assoc := fun _ _ _ => nodeRing_ext (intPolyRing.add_assoc _ _ _) (intPolyRing.add_assoc _ _ _)
  add_comm := fun _ _ => nodeRing_ext (intPolyRing.add_comm _ _) (intPolyRing.add_comm _ _)
  zero_add := fun _ => nodeRing_ext (intPolyRing.zero_add _) (intPolyRing.zero_add _)
  add_left_neg := fun _ => nodeRing_ext (intPolyRing.add_left_neg _) (intPolyRing.add_left_neg _)
  mul_assoc := fun _ _ _ => nodeRing_ext (intPolyRing.mul_assoc _ _ _) (intPolyRing.mul_assoc _ _ _)
  mul_comm := fun _ _ => nodeRing_ext (intPolyRing.mul_comm _ _) (intPolyRing.mul_comm _ _)
  one_mul := fun _ => nodeRing_ext (intPolyRing.one_mul _) (intPolyRing.one_mul _)
  left_distrib := fun _ _ _ => nodeRing_ext (intPolyRing.left_distrib _ _ _) (intPolyRing.left_distrib _ _ _)

private def nodePiHom : RingHomData nodeRingData intPolyRing where
  toFun := fun a => a.px
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

private theorem intPolyMul_intPolyX_coeff (p : IntPoly) (i : Nat) :
    (intPolyMul p intPolyX).coeff i = if 1 ≤ i then p.coeff (i - 1) else 0 := by
  dsimp [intPolyMul, intPolyX]
  rw [intFinSum_eq_natFinSum]
  by_cases hi : 1 ≤ i
  · rw [if_pos hi, natFinSum_single intRingData _ (i + 1) (i - 1) (by omega)]
    · have hsub : i - (i - 1) = 1 := by omega
      rw [hsub, if_pos rfl]
      exact Int.mul_one _
    · intro k hk hne
      rw [if_neg (by omega)]
      exact Int.mul_zero _
  · rw [if_neg hi]
    apply natFinSum_zero
    intro k hk
    rw [if_neg (by omega)]
    exact Int.mul_zero _

private theorem part3_nodal_counterexample :
    ∃ (AN BZ : CommRingData) (π : RingHomData AN BZ),
      AN.Carrier = NodeRing ∧
      BZ.Carrier = IntPoly ∧
      (∀ (hAN : AN.Carrier = NodeRing) (hBZ : BZ.Carrier = IntPoly),
        cast hAN AN.zero = nodeZero ∧
        cast hAN AN.one = nodeOne ∧
        (∀ a b : NodeRing, cast hAN (AN.add (cast hAN.symm a) (cast hAN.symm b)) = nodeAdd a b) ∧
        (∀ a : NodeRing, cast hAN (AN.neg (cast hAN.symm a)) = nodeNeg a) ∧
        (∀ a b : NodeRing, cast hAN (AN.mul (cast hAN.symm a) (cast hAN.symm b)) = nodeMul a b) ∧
        cast hBZ BZ.zero = intPolyZero ∧
        cast hBZ BZ.one = intPolyOne ∧
        (∀ p q : IntPoly, cast hBZ (BZ.add (cast hBZ.symm p) (cast hBZ.symm q)) = intPolyAdd p q) ∧
        (∀ p : IntPoly, cast hBZ (BZ.neg (cast hBZ.symm p)) = intPolyNeg p) ∧
        (∀ p q : IntPoly, cast hBZ (BZ.mul (cast hBZ.symm p) (cast hBZ.symm q)) = intPolyMul p q) ∧
        (∀ a : NodeRing, cast hBZ (π.toFun (cast hAN.symm a)) = a.px) ∧
        (∀ b : BZ.Carrier, ∃ a : AN.Carrier, π.toFun a = b) ∧
        (¬ IsRegularSeq AN (fun i : Fin 2 =>
          if i.val = 0 then cast hAN.symm nodeX else cast hAN.symm nodeY)) ∧
        (let gy : Fin 1 → AN.Carrier := fun _ => cast hAN.symm nodeY
         (∀ a : AN.Carrier, π.toFun a = BZ.zero ↔ InIdeal AN gy a) ∧
         (∃ (hy : InIdeal AN gy (cast hAN.symm nodeY)) (h0 : InIdeal AN gy AN.zero),
           mkConormal AN gy (cast hAN.symm nodeY) hy ≠
             mkConormal AN gy AN.zero h0))) := by
  let AN := nodeRingData
  let BZ := intPolyRing
  let π := nodePiHom
  refine ⟨AN, BZ, π, rfl, rfl, fun hAN hBZ => ?_⟩
  have hsurj : ∀ b : BZ.Carrier, ∃ a : AN.Carrier, π.toFun a = b := by
    intro b
    refine ⟨{
      px := b
      qy := {
        coeff := fun i => if i = 0 then b.coeff 0 else 0
        bound := ⟨1, fun i hi => by rw [if_neg (by omega)]⟩
      }
      match0 := rfl
    }, rfl⟩
  have hnot_reg : ¬ IsRegularSeq AN (fun i : Fin 2 => if i.val = 0 then nodeX else nodeY) := by
    intro hreg
    have hxy0 : AN.mul nodeX nodeY = AN.zero := by
      apply nodeRing_ext
      · exact r_mul_zero intPolyRing intPolyX
      · exact r_zero_mul intPolyRing intPolyX
    have hmem : InIdealPrefix AN (fun i : Fin 2 => if i.val = 0 then nodeX else nodeY) 0 (Nat.zero_le 2)
        (AN.mul nodeX nodeY) := by
      refine ⟨fun _ => AN.zero, ?_⟩
      exact hxy0
    have hy0 := hreg ⟨0, by decide⟩ nodeY hmem
    rcases hy0 with ⟨_, hEq⟩
    have h1 : nodeY.qy.coeff 1 = nodeZero.qy.coeff 1 := congrArg (fun a => a.qy.coeff 1) hEq
    dsimp [nodeY, nodeZero, intPolyX, intPolyZero] at h1
    omega
  let gy : Fin 1 → AN.Carrier := fun _ => nodeY
  have hker : ∀ a : AN.Carrier, π.toFun a = BZ.zero ↔ InIdeal AN gy a := by
    intro a
    constructor
    · intro ha
      have ha_px : a.px = intPolyZero := ha
      have ha_q0 : a.qy.coeff 0 = 0 := by
        rw [← a.match0, ha_px]; rfl
      rcases a.qy.bound with ⟨Nq, hNq⟩
      let q : NodeRing := {
        px := {
          coeff := fun i => if i = 0 then a.qy.coeff 1 else 0
          bound := ⟨1, fun i hi => by rw [if_neg (by omega)]⟩
        }
        qy := {
          coeff := fun i => a.qy.coeff (i + 1)
          bound := ⟨Nq, fun i hi => hNq (i + 1) (by omega)⟩
        }
        match0 := rfl
      }
      refine ⟨fun _ => q, ?_⟩
      change a = AN.add AN.zero (AN.mul q nodeY)
      rw [AN.zero_add]
      apply nodeRing_ext
      · rw [ha_px]
        symm
        exact r_mul_zero intPolyRing q.px
      · apply intPoly_ext
        intro i
        change a.qy.coeff i = (intPolyMul q.qy intPolyX).coeff i
        rw [intPolyMul_intPolyX_coeff]
        by_cases hi : 1 ≤ i
        · rw [if_pos hi]
          have hsub : i - 1 + 1 = i := by omega
          change a.qy.coeff i = a.qy.coeff (i - 1 + 1)
          rw [hsub]
        · have hi0 : i = 0 := by omega
          subst hi0
          rw [if_neg (by omega)]
          exact ha_q0
    · rintro ⟨c, hc⟩
      have ha : a = AN.mul (c ⟨0, by decide⟩) nodeY := by
        rw [hc]
        change AN.add AN.zero (AN.mul (c ⟨0, by decide⟩) nodeY) = _
        exact AN.zero_add _
      rw [ha]
      exact r_mul_zero intPolyRing (c ⟨0, by decide⟩).px
  have hy_in : InIdeal AN gy nodeY := by
    refine ⟨fun _ => AN.one, ?_⟩
    change nodeY = AN.add AN.zero (AN.mul AN.one nodeY)
    rw [AN.zero_add, AN.one_mul]
  have h0_in : InIdeal AN gy AN.zero := by
    refine ⟨fun _ => AN.zero, ?_⟩
    change AN.zero = AN.add AN.zero (AN.mul AN.zero nodeY)
    rw [AN.zero_add, r_zero_mul AN]
  have hconormal_ne : mkConormal AN gy nodeY hy_in ≠ mkConormal AN gy AN.zero h0_in := by
    intro hEq
    have hrel := (conormal_eq_iff AN gy _ _).mp hEq
    unfold ModJ2Rel at hrel
    dsimp only at hrel
    rw [r_sub_zero] at hrel
    rcases hrel with ⟨u, hu⟩
    have hval : nodeY = AN.mul (AN.mul (u ⟨0, by decide⟩ ⟨0, by decide⟩) nodeY) nodeY := by
      have hval0 : nodeY = AN.mul (u ⟨0, by decide⟩ ⟨0, by decide⟩) (AN.mul nodeY nodeY) := by
        refine hu.trans ?_
        change AN.add AN.zero (AN.add AN.zero (AN.mul (u ⟨0, by decide⟩ ⟨0, by decide⟩) (AN.mul nodeY nodeY))) = _
        rw [AN.zero_add, AN.zero_add]
      exact hval0.trans (AN.mul_assoc _ _ _).symm
    have hq1 : nodeY.qy.coeff 1 = (intPolyMul (intPolyMul (u ⟨0, by decide⟩ ⟨0, by decide⟩).qy intPolyX) intPolyX).coeff 1 :=
      congrArg (fun a => a.qy.coeff 1) hval
    rw [intPolyMul_intPolyX_coeff, if_pos (Nat.le_refl 1), intPolyMul_intPolyX_coeff, if_neg (by omega)] at hq1
    dsimp [nodeY, intPolyX] at hq1
    omega
  exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ => rfl, hsurj, hnot_reg, hker, ⟨hy_in, h0_in, hconormal_ne⟩⟩

/-! ## Section 6: Assembly of Main Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_448473.main :=
  ⟨part1_regular_blowup, part2_singular_cusp_blowup, part3_nodal_counterexample⟩
