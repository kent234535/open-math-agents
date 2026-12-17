import OMAStatements.S_mo_438198

namespace OMA.S_mo_438198

private theorem add_zero {A : Type} (R : CommRingData A) (a : A) :
    R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem add_eq_zero_imp {A : Type} (R : CommRingData A) {a b : A}
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  calc a = R.add a R.zero := (add_zero R a).symm
    _ = R.add a (R.add (R.neg b) b) := by rw [R.add_comm (R.neg b) b, R.add_neg]
    _ = R.add (R.add a (R.neg b)) b := (R.add_assoc a (R.neg b) b).symm
    _ = R.add R.zero b := by rw [h]
    _ = b := R.zero_add b

private theorem right_distrib {A : Type} (R : CommRingData A) (a b c : A) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem mul_zero {A : Type} (R : CommRingData A) (a : A) :
    R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 : R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) = R.zero :=
    R.add_neg (R.mul a R.zero)
  calc R.mul a R.zero
      = R.add (R.mul a R.zero) R.zero := (add_zero R _).symm
    _ = R.add (R.mul a R.zero) (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) := by rw [h2]
    _ = R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) :=
        (R.add_assoc _ _ _).symm
    _ = R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) := by rw [h1]
    _ = R.zero := h2

private theorem zero_mul {A : Type} (R : CommRingData A) (a : A) :
    R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

private theorem hom_map_neg {A B : Type} {RA : CommRingData A} {RB : CommRingData B}
    (θ : RingHomData RA RB) (x : A) : θ.toFun (RA.neg x) = RB.neg (θ.toFun x) := by
  have h : RB.add (θ.toFun x) (θ.toFun (RA.neg x)) = RB.zero := by
    rw [← θ.map_add, RA.add_neg, θ.map_zero]
  calc θ.toFun (RA.neg x)
      = RB.add RB.zero (θ.toFun (RA.neg x)) := (RB.zero_add _).symm
    _ = RB.add (RB.add (RB.neg (θ.toFun x)) (θ.toFun x)) (θ.toFun (RA.neg x)) := by
        rw [RB.add_comm (RB.neg _), RB.add_neg]
    _ = RB.add (RB.neg (θ.toFun x)) (RB.add (θ.toFun x) (θ.toFun (RA.neg x))) :=
        RB.add_assoc _ _ _
    _ = RB.add (RB.neg (θ.toFun x)) RB.zero := by rw [h]
    _ = RB.neg (θ.toFun x) := add_zero RB _

private theorem rNsmul_one {A : Type} (R : CommRingData A) (x : A) :
    rNsmul R 1 x = x := by
  simp [rNsmul, R.zero_add]

private theorem rNsmul_zero {A : Type} (R : CommRingData A) (m : Nat) :
    rNsmul R m R.zero = R.zero := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rNsmul, ih, R.zero_add]

private theorem rNsmul_add {A : Type} (R : CommRingData A) (m : Nat) (x y : A) :
    rNsmul R m (R.add x y) = R.add (rNsmul R m x) (rNsmul R m y) := by
  induction m with
  | zero => simp [rNsmul, R.zero_add]
  | succ m ih =>
    simp only [rNsmul, ih]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc (rNsmul R m y), R.add_comm (rNsmul R m y) x, R.add_assoc]

private theorem rNsmul_add_nat {A : Type} (R : CommRingData A) (m k : Nat) (x : A) :
    rNsmul R (m + k) x = R.add (rNsmul R m x) (rNsmul R k x) := by
  induction k with
  | zero => simp [rNsmul, add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [rNsmul, ih, R.add_assoc]

private theorem rNsmul_mul_nat {A : Type} (R : CommRingData A) (m k : Nat) (x : A) :
    rNsmul R (m * k) x = rNsmul R m (rNsmul R k x) := by
  induction m with
  | zero => simp [rNsmul]
  | succ m ih =>
    rw [Nat.succ_mul, rNsmul_add_nat, ih]
    rfl

private theorem rNsmul_mul_left {A : Type} (R : CommRingData A) (m : Nat) (x y : A) :
    rNsmul R m (R.mul x y) = R.mul (rNsmul R m x) y := by
  induction m with
  | zero => simp [rNsmul, zero_mul]
  | succ m ih => simp [rNsmul, ih, right_distrib]

private theorem rNsmul_mul_right {A : Type} (R : CommRingData A) (m : Nat) (x y : A) :
    rNsmul R m (R.mul x y) = R.mul x (rNsmul R m y) := by
  rw [R.mul_comm, rNsmul_mul_left, R.mul_comm]

private theorem ptf_pow {A : Type} (R : CommRingData A) {p : Nat}
    (hptf : PTorsionFree R p) :
    ∀ (k : Nat) (x : A), rNsmul R (p ^ k) x = R.zero → x = R.zero := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simpa [Nat.pow_zero, rNsmul_one] using hx
  | succ k ih =>
    intro x hx
    rw [Nat.pow_succ, rNsmul_mul_nat] at hx
    exact hptf x (ih (rNsmul R p x) hx)

private theorem part1_injective {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
    (p n r : Nat) (I : A → Prop) (φ : TruncPoly R n r → A)
    (hptf : PTorsionFree RR p)
    (hadd : ∀ P Q, φ (polyAdd RR P Q) = RA.add (φ P) (φ Q))
    (hneg : ∀ P, φ (polyNeg RR P) = RA.neg (φ P))
    (hinjp : ∀ P, (∃ k, IdealPow RA I r (rNsmul RA (p ^ k) (φ P))) →
      ∃ k, polyNsmul RR (p ^ k) P = polyZero RR n r) :
    ∀ P Q, IdealPow RA I r (RA.add (φ P) (RA.neg (φ Q))) → P = Q := by
  intro P Q hPQ
  have hdiff : IdealPow RA I r (rNsmul RA (p ^ 0) (φ (polyAdd RR P (polyNeg RR Q)))) := by
    rw [Nat.pow_zero, rNsmul_one, hadd, hneg]
    exact hPQ
  obtain ⟨k, hk⟩ := hinjp (polyAdd RR P (polyNeg RR Q)) ⟨0, hdiff⟩
  funext α
  have hα : rNsmul RR (p ^ k) (RR.add (P α) (RR.neg (Q α))) = RR.zero :=
    congrFun hk α
  exact add_eq_zero_imp RR (ptf_pow RR hptf k _ hα)

private theorem ker_mul_left {R A : Type} {RR : CommRingData R} {RA : CommRingData A}
    (θ : RingHomData RA RR) (c a : A) (ha : θ.toFun a = RR.zero) :
    θ.toFun (RA.mul c a) = RR.zero := by
  rw [θ.map_mul, ha, mul_zero]

private theorem idealPow_mul_left {A : Type} (RA : CommRingData A) {I : A → Prop}
    (hI : ∀ c a, I a → I (RA.mul c a)) {k : Nat} {x : A}
    (c : A) (hx : IdealPow RA I k x) : IdealPow RA I k (RA.mul c x) := by
  induction hx with
  | zero_pow y => exact IdealPow.zero_pow (RA.mul c y)
  | zero_mem k => rw [mul_zero]; exact IdealPow.zero_mem k
  | add_mem _ _ ih1 ih2 => rw [RA.left_distrib]; exact IdealPow.add_mem ih1 ih2
  | mul_step ha hb _ =>
    rw [← RA.mul_assoc]
    exact IdealPow.mul_step (hI c _ ha) hb

private theorem idealPow_mul {A : Type} (RA : CommRingData A) {I : A → Prop}
    (hI : ∀ c a, I a → I (RA.mul c a)) {k m : Nat} {x y : A}
    (hx : IdealPow RA I k x) (hy : IdealPow RA I m y) :
    IdealPow RA I (k + m) (RA.mul x y) := by
  induction hx with
  | zero_pow u =>
    simpa [Nat.zero_add] using idealPow_mul_left RA hI u hy
  | zero_mem k =>
    rw [zero_mul]
    exact IdealPow.zero_mem (k + m)
  | add_mem _ _ ih1 ih2 =>
    rw [right_distrib]
    exact IdealPow.add_mem ih1 ih2
  | mul_step ha _ ih =>
    rw [RA.mul_assoc, Nat.succ_add]
    exact IdealPow.mul_step ha ih

private theorem idealPow_step_down {A : Type} (RA : CommRingData A) {I : A → Prop}
    (hI : ∀ c a, I a → I (RA.mul c a)) {k : Nat} {x : A}
    (hx : IdealPow RA I (k + 1) x) : IdealPow RA I k x := by
  generalize hm : k + 1 = m at hx
  induction hx generalizing k with
  | zero_pow _ => cases hm
  | zero_mem _ => exact IdealPow.zero_mem k
  | add_mem _ _ ih1 ih2 => exact IdealPow.add_mem (ih1 hm) (ih2 hm)
  | mul_step _ hb _ =>
    cases hm
    exact idealPow_mul_left RA hI _ hb

private theorem homogGen_sub_idealPow {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
    (s : RingHomData RR RA) {n : Nat} (X : Fin n → A) {I : A → Prop}
    (hX : ∀ j, I (X j)) {k : Nat} {m : A}
    (hm : HomogGen RR RA s X k m) : IdealPow RA I k m := by
  induction hm with
  | deg_zero a => exact IdealPow.zero_pow (s.toFun a)
  | zero_mem k => exact IdealPow.zero_mem k
  | add_mem _ _ ih1 ih2 => exact IdealPow.add_mem ih1 ih2
  | mul_var j _ ih => exact IdealPow.mul_step (hX j) ih

private theorem homogGen_smul_base {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
    (s : RingHomData RR RA) {n : Nat} (X : Fin n → A) (a : R) {k : Nat} {m : A}
    (hm : HomogGen RR RA s X k m) : HomogGen RR RA s X k (RA.mul (s.toFun a) m) := by
  induction hm with
  | deg_zero b =>
    rw [← s.map_mul]
    exact HomogGen.deg_zero (RR.mul a b)
  | zero_mem k =>
    rw [mul_zero]
    exact HomogGen.zero_mem k
  | add_mem _ _ ih1 ih2 =>
    rw [RA.left_distrib]
    exact HomogGen.add_mem ih1 ih2
  | mul_var j _ ih =>
    rw [← RA.mul_assoc, RA.mul_comm (s.toFun a) (X j), RA.mul_assoc]
    exact HomogGen.mul_var j ih

private theorem homogGen_mul {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
    (s : RingHomData RR RA) {n : Nat} (X : Fin n → A) {k₁ k₂ : Nat} {m₁ m₂ : A}
    (hm₁ : HomogGen RR RA s X k₁ m₁) (hm₂ : HomogGen RR RA s X k₂ m₂) :
    HomogGen RR RA s X (k₁ + k₂) (RA.mul m₁ m₂) := by
  induction hm₁ with
  | deg_zero a =>
    simpa [Nat.zero_add] using homogGen_smul_base RR RA s X a hm₂
  | zero_mem k =>
    rw [zero_mul]
    exact HomogGen.zero_mem (k + k₂)
  | add_mem _ _ ih1 ih2 =>
    rw [right_distrib]
    exact HomogGen.add_mem ih1 ih2
  | mul_var j _ ih =>
    rw [RA.mul_assoc, Nat.succ_add]
    exact HomogGen.mul_var j ih

private theorem homogGen_sub_subalgGen {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
    (s : RingHomData RR RA) {n : Nat} (X : Fin n → A) {k : Nat} {m : A}
    (hm : HomogGen RR RA s X k m) : SubalgGen RR RA s X m := by
  induction hm with
  | deg_zero a => exact SubalgGen.of_base a
  | zero_mem _ => rw [← s.map_zero]; exact SubalgGen.of_base RR.zero
  | add_mem _ _ ih1 ih2 => exact SubalgGen.add_mem ih1 ih2
  | mul_var j _ ih => exact SubalgGen.mul_mem (SubalgGen.of_var j) ih

private theorem subalgGen_nsmul {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
    (s : RingHomData RR RA) {n : Nat} (X : Fin n → A) (m : Nat) {w : A}
    (hw : SubalgGen RR RA s X w) : SubalgGen RR RA s X (rNsmul RA m w) := by
  induction m with
  | zero =>
    change SubalgGen RR RA s X RA.zero
    rw [← s.map_zero]
    exact SubalgGen.of_base RR.zero
  | succ m ih =>
    exact SubalgGen.add_mem ih hw

private theorem graded_clear {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
    (θ : RingHomData RA RR) (s : RingHomData RR RA)
    {n : Nat} (X : Fin n → A) (p c : Nat)
    (hsec : ∀ a : R, θ.toFun (s.toFun a) = a)
    (hX : ∀ j : Fin n, θ.toFun (X j) = RR.zero)
    (hfirst : ∀ x : A, θ.toFun x = RR.zero →
      ∃ m y, HomogGen RR RA s X 1 m ∧
        IdealPow RA (fun a => θ.toFun a = RR.zero) 2 y ∧
        rNsmul RA (p ^ c) x = RA.add m y) :
    ∀ (k : Nat) (x : A),
      IdealPow RA (fun a => θ.toFun a = RR.zero) k x →
      ∃ m y, HomogGen RR RA s X k m ∧
        IdealPow RA (fun a => θ.toFun a = RR.zero) (k + 1) y ∧
        rNsmul RA (p ^ (k * c)) x = RA.add m y := by
  intro k x hx
  have hI : ∀ u a, θ.toFun a = RR.zero → θ.toFun (RA.mul u a) = RR.zero :=
    ker_mul_left θ
  induction hx with
  | zero_pow u =>
    refine ⟨s.toFun (θ.toFun u), RA.add u (RA.neg (s.toFun (θ.toFun u))),
      HomogGen.deg_zero _, ?_, ?_⟩
    · have hker : θ.toFun (RA.add u (RA.neg (s.toFun (θ.toFun u)))) = RR.zero := by
        rw [θ.map_add, hom_map_neg, hsec, RR.add_neg]
      have h1 : IdealPow RA (fun a => θ.toFun a = RR.zero) 1
          (RA.mul (RA.add u (RA.neg (s.toFun (θ.toFun u)))) RA.one) :=
        IdealPow.mul_step hker (IdealPow.zero_pow RA.one)
      rwa [RA.mul_comm, RA.one_mul] at h1
    · rw [Nat.zero_mul, Nat.pow_zero, rNsmul_one]
      rw [RA.add_comm u, ← RA.add_assoc, RA.add_neg, RA.zero_add]
  | zero_mem k =>
    refine ⟨RA.zero, RA.zero, HomogGen.zero_mem k, IdealPow.zero_mem (k + 1), ?_⟩
    rw [rNsmul_zero, RA.zero_add]
  | add_mem _ _ ih1 ih2 =>
    obtain ⟨m₁, y₁, hm₁, hy₁, heq₁⟩ := ih1
    obtain ⟨m₂, y₂, hm₂, hy₂, heq₂⟩ := ih2
    refine ⟨RA.add m₁ m₂, RA.add y₁ y₂, HomogGen.add_mem hm₁ hm₂,
      IdealPow.add_mem hy₁ hy₂, ?_⟩
    rw [rNsmul_add, heq₁, heq₂]
    rw [RA.add_assoc, RA.add_assoc]
    congr 1
    rw [← RA.add_assoc y₁, RA.add_comm y₁ m₂, RA.add_assoc]
  | @mul_step k a b ha _ ihb =>
    obtain ⟨m₁, y₁, hm₁, hy₁, heq₁⟩ := hfirst a ha
    obtain ⟨m₂, y₂, hm₂, hy₂, heq₂⟩ := ihb
    refine ⟨RA.mul m₁ m₂,
      RA.add (RA.add (RA.mul m₁ y₂) (RA.mul y₁ m₂)) (RA.mul y₁ y₂),
      ?_, ?_, ?_⟩
    · have hm := homogGen_mul RR RA s X hm₁ hm₂
      rwa [Nat.add_comm 1 k] at hm
    · have h_m1y2 : IdealPow RA (fun u => θ.toFun u = RR.zero) (k + 2) (RA.mul m₁ y₂) := by
        have h := idealPow_mul RA hI (homogGen_sub_idealPow RR RA s X hX hm₁) hy₂
        rwa [Nat.add_comm 1 (k + 1)] at h
      have h_y1m2 : IdealPow RA (fun u => θ.toFun u = RR.zero) (k + 2) (RA.mul y₁ m₂) := by
        have h := idealPow_mul RA hI hy₁ (homogGen_sub_idealPow RR RA s X hX hm₂)
        rwa [Nat.add_comm 2 k] at h
      have h_y1y2 : IdealPow RA (fun u => θ.toFun u = RR.zero) (k + 2) (RA.mul y₁ y₂) := by
        have h := idealPow_mul RA hI hy₁ hy₂
        have h' : IdealPow RA (fun u => θ.toFun u = RR.zero) ((k + 2) + 1) (RA.mul y₁ y₂) := by
          have hidx : 2 + (k + 1) = (k + 2) + 1 := by omega
          rwa [hidx] at h
        exact idealPow_step_down RA hI h'
      exact IdealPow.add_mem (IdealPow.add_mem h_m1y2 h_y1m2) h_y1y2
    · have hexp : p ^ ((k + 1) * c) = p ^ c * p ^ (k * c) := by
        rw [Nat.succ_mul, Nat.add_comm, Nat.pow_add]
      rw [hexp, rNsmul_mul_nat, rNsmul_mul_right, rNsmul_mul_left, heq₁, heq₂]
      rw [right_distrib, RA.left_distrib, RA.left_distrib]
      rw [RA.add_assoc, ← RA.add_assoc (RA.mul m₁ y₂)]

private theorem tri_step (m : Nat) :
    (m + 2) * (m + 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
  have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
    rw [Nat.add_mul, Nat.mul_comm (m + 1) m]
  rw [h1]
  omega

private theorem trunc_clear {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
    (θ : RingHomData RA RR) (s : RingHomData RR RA)
    {n : Nat} (X : Fin n → A) (p c : Nat)
    (hsec : ∀ a : R, θ.toFun (s.toFun a) = a)
    (hX : ∀ j : Fin n, θ.toFun (X j) = RR.zero)
    (hfirst : ∀ x : A, θ.toFun x = RR.zero →
      ∃ m y, HomogGen RR RA s X 1 m ∧
        IdealPow RA (fun a => θ.toFun a = RR.zero) 2 y ∧
        rNsmul RA (p ^ c) x = RA.add m y) :
    ∀ (r : Nat) (z : A), 1 ≤ r →
      ∃ w y, SubalgGen RR RA s X w ∧
        IdealPow RA (fun a => θ.toFun a = RR.zero) r y ∧
        rNsmul RA (p ^ (c * (r * (r - 1) / 2))) z = RA.add w y := by
  have hgr := graded_clear RR RA θ s X p c hsec hX hfirst
  intro r
  induction r with
  | zero => intro _ h; omega
  | succ r ih =>
    intro z _
    cases r with
    | zero =>
      obtain ⟨m, y, hm, hy, heq⟩ := hgr 0 z (IdealPow.zero_pow z)
      refine ⟨m, y, homogGen_sub_subalgGen RR RA s X hm, hy, ?_⟩
      simpa using heq
    | succ m =>
      have hr : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      obtain ⟨w, y, hw, hy, heq⟩ := ih z hr
      change rNsmul RA (p ^ (c * ((m + 1) * m / 2))) z = RA.add w y at heq
      obtain ⟨m', y', hm', hy', heq'⟩ := hgr (m + 1) y hy
      refine ⟨RA.add (rNsmul RA (p ^ ((m + 1) * c)) w) m', y',
        SubalgGen.add_mem (subalgGen_nsmul RR RA s X _ hw)
          (homogGen_sub_subalgGen RR RA s X hm'),
        hy', ?_⟩
      have hexp : c * ((m + 2) * (m + 1) / 2) = (m + 1) * c + c * ((m + 1) * m / 2) := by
        rw [tri_step m, Nat.mul_add, Nat.add_comm, Nat.mul_comm c (m + 1)]
      have hpow : p ^ (c * ((m + 2) * (m + 1) / 2)) =
          p ^ ((m + 1) * c) * p ^ (c * ((m + 1) * m / 2)) := by
        rw [hexp, Nat.pow_add]
      change rNsmul RA (p ^ (c * ((m + 2) * (m + 1) / 2))) z = _
      rw [hpow, rNsmul_mul_nat, heq, rNsmul_add, heq', RA.add_assoc]

private theorem part4_zmod2 :
    ¬ PTorsionFree zmod2Ring 2 ∧
    (∀ x : Bool, ∃ k : Nat, rNsmul zmod2Ring (2 ^ k) x = zmod2Ring.zero) ∧
    ∃ x y : Bool, (fun _ : Bool => ()) x = (fun _ : Bool => ()) y ∧ x ≠ y := by
  refine ⟨?_, ?_, ?_⟩
  · intro hptf
    have ht : true = false := hptf true rfl
    exact Bool.noConfusion ht
  · intro x
    refine ⟨1, ?_⟩
    cases x <;> rfl
  · exact ⟨true, false, rfl, Bool.noConfusion⟩

end OMA.S_mo_438198

theorem OMA.solution : type_of% @OMA.S_mo_438198.main := by
  refine ⟨?_, ?_, ?_, OMA.S_mo_438198.part4_zmod2⟩
  · intro R A RR RA p n r I φ hptf hadd hneg hinjp
    exact OMA.S_mo_438198.part1_injective RR RA p n r I φ hptf hadd hneg hinjp
  · intro R A RR RA θ s n X p c hsec hX hfirst
    exact ⟨OMA.S_mo_438198.graded_clear RR RA θ s X p c hsec hX hfirst,
      OMA.S_mo_438198.trunc_clear RR RA θ s X p c hsec hX hfirst⟩
  · intro R A RR RA θ s n r X p c φ hr hptf hsec hX hfirst hadd hneg hinjp
    exact ⟨OMA.S_mo_438198.part1_injective RR RA p n r _ φ hptf hadd hneg hinjp,
      fun z => OMA.S_mo_438198.trunc_clear RR RA θ s X p c hsec hX hfirst r z hr⟩
