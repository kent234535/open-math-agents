import OMAStatements.S_mo_451848

namespace OMA.P_mo_451848

/-!
# Constructive Proof of MathOverflow 451848:
# Unique Prime Above `℘` in Conductor Orders `𝒪_F + ℘^s 𝒪_E` and Canonical Torsion Submodules

Complete constructive proof (zero `Classical.choice`, zero `sorry`) of all four
parts of `OMA.S_mo_451848.main`.
-/

private def sumR {R : Type} (zero : R) (add : R → R → R) (n : ℕ) (f : ℕ → R) : R :=
  Nat.rec zero (fun k acc => add acc (f k)) n

private def prodR {R : Type} (one : R) (mul : R → R → R) (n : ℕ) (f : ℕ → R) : R :=
  Nat.rec one (fun k acc => mul acc (f k)) n

private theorem sumR_split {R : Type} (zero : R) (add : R → R → R)
    (hadd_assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (hadd_zero : ∀ x, add x zero = x)
    (a b : ℕ) (f : ℕ → R) :
    sumR zero add (a + b) f = add (sumR zero add a f) (sumR zero add b (fun j => f (a + j))) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]
    exact (hadd_zero _).symm
  | succ b ih =>
    rw [Nat.add_succ]
    show add (sumR zero add (a + b) f) (f (a + b)) =
      add (sumR zero add a f) (add (sumR zero add b (fun j => f (a + j))) (f (a + b)))
    rw [ih, hadd_assoc]

private theorem sumR_mul_left {R : Type} (zero : R) (add mul : R → R → R)
    (hmul_zero : ∀ x, mul x zero = zero)
    (hmul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z))
    (c : R) (n : ℕ) (f : ℕ → R) :
    mul c (sumR zero add n f) = sumR zero add n (fun i => mul c (f i)) := by
  induction n with
  | zero => exact hmul_zero c
  | succ n ih =>
    show mul c (add (sumR zero add n f) (f n)) =
      add (sumR zero add n (fun i => mul c (f i))) (mul c (f n))
    rw [hmul_add, ih]

private theorem sumR_neg {R : Type} (zero : R) (add : R → R → R) (neg : R → R)
    (hneg_zero : neg zero = zero)
    (hneg_add : ∀ x y, neg (add x y) = add (neg x) (neg y))
    (n : ℕ) (f : ℕ → R) :
    neg (sumR zero add n f) = sumR zero add n (fun i => neg (f i)) := by
  induction n with
  | zero => exact hneg_zero
  | succ n ih =>
    show neg (add (sumR zero add n f) (f n)) =
      add (sumR zero add n (fun i => neg (f i))) (neg (f n))
    rw [hneg_add, ih]

private theorem sumR_mem_ideal {R : Type} (zero : R) (add : R → R → R)
    (I : R → Prop) (h0 : I zero) (hadd : ∀ x y, I x → I y → I (add x y))
    (n : ℕ) (f : ℕ → R) (hf : ∀ i, i < n → I (f i)) :
    I (sumR zero add n f) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact hadd _ _ (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf n (Nat.lt_succ_self n))

/-! ## Section 1: Parts 1–3 (General Commutative Ring Extension `R_F ⊆ R_E`) -/

private theorem parts123
    (R : Type) (zero one : R) (add mul : R → R → R) (neg : R → R)
    (hadd_assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (hadd_comm : ∀ x y, add x y = add y x)
    (hzero_add : ∀ x, add zero x = x)
    (hneg_add_cancel : ∀ x, add (neg x) x = zero)
    (hmul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hmul_comm : ∀ x y, mul x y = mul y x)
    (hone_mul : ∀ x, mul one x = x)
    (hmul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) :
    ∀ (RF wp : R → Prop),
      RF one →
      (∀ a b, RF a → RF b → RF (add a b)) →
      (∀ a, RF a → RF (neg a)) →
      (∀ a b, RF a → RF b → RF (mul a b)) →
      (∀ a, wp a → RF a) →
      wp zero →
      (∀ a b, wp a → wp b → wp (add a b)) →
      (∀ a, wp a → wp (neg a)) →
      (∀ a b, RF a → wp b → wp (mul a b)) →
      ¬ wp one →
      (∀ a b, RF a → RF b → wp (mul a b) → wp a ∨ wp b) →
      let wpProd : ℕ → R → Prop := fun s x =>
        ∃ (f : ℕ → R) (e : R), (∀ i, i < s → wp (f i)) ∧ x = mul (prodR one mul s f) e
      let wpPowE : ℕ → R → Prop := fun s x =>
        ∃ (n : ℕ) (t : ℕ → R), (∀ i, i < n → wpProd s (t i)) ∧ x = sumR zero add n t
      let Os : ℕ → R → Prop := fun s x =>
        ∃ a b, RF a ∧ wpPowE s b ∧ x = add a b
      let qs : ℕ → R → Prop := fun s x =>
        ∃ a b, wp a ∧ wpPowE s b ∧ x = add a b
      ∀ s : ℕ, 1 ≤ s →
        (∀ a, RF a → wpPowE s a → wp a) →
        ((Os s one ∧
          (∀ x y, Os s x → Os s y → Os s (add x y)) ∧
          (∀ x, Os s x → Os s (neg x)) ∧
          (∀ x y, Os s x → Os s y → Os s (mul x y)) ∧
          (∀ a, RF a → Os s a) ∧
          (∀ b, wpPowE s b → Os s b)) ∧
         ((∀ x, qs s x → Os s x) ∧
          qs s zero ∧
          (∀ x y, qs s x → qs s y → qs s (add x y)) ∧
          (∀ x, qs s x → qs s (neg x)) ∧
          (∀ x y, Os s x → qs s y → qs s (mul x y)) ∧
          (∀ a, RF a → (qs s a ↔ wp a)) ∧
          ¬ qs s one ∧
          (∀ x y, Os s x → Os s y → qs s (mul x y) → qs s x ∨ qs s y)) ∧
         ((∀ a, RF a → ¬ wp a → ∃ b c, RF b ∧ wp c ∧ add (mul a b) c = one) →
          (∀ x, Os s x → ¬ qs s x → ∃ y z, Os s y ∧ qs s z ∧ add (mul x y) z = one))) ∧
        ((∀ Q : R → Prop,
            (∀ x, Q x → Os s x) →
            (∀ x y, Q x → Q y → Q (add x y)) →
            (∀ x, Q x → Q (neg x)) →
            (∀ x y, Os s x → Q y → Q (mul x y)) →
            (∀ x y, Os s x → Os s y → Q (mul x y) → Q x ∨ Q y) →
            (∀ a, RF a → (Q a ↔ wp a)) →
            ∀ x, Q x ↔ qs s x) ∧
         (∀ P : R → Prop,
            (∀ x y, P x → P y → P (add x y)) →
            (∀ x, P x → P (neg x)) →
            (∀ x y, P y → P (mul x y)) →
            (∀ x y, P (mul x y) → P x ∨ P y) →
            (∀ a, RF a → (P a ↔ wp a)) →
            ∀ x, (P x ∧ Os s x) ↔ qs s x)) ∧
        (∀ (M : Type) (mzero : M) (madd : M → M → M) (smul : R → M → M),
          madd mzero mzero = mzero →
          (∀ r, Os s r → smul r mzero = mzero) →
          (∀ r m1 m2, Os s r → smul r (madd m1 m2) = madd (smul r m1) (smul r m2)) →
          (∀ r1 r2 m, Os s r1 → Os s r2 → smul (add r1 r2) m = madd (smul r1 m) (smul r2 m)) →
          (∀ r1 r2 m, Os s r1 → Os s r2 → smul (mul r1 r2) m = smul r1 (smul r2 m)) →
          let tors : (R → Prop) → M → Prop := fun I m => ∀ r, I r → smul r m = mzero
          (∀ m, tors (qs s) m ↔ (tors wp m ∧ tors (wpPowE s) m)) ∧
          tors (qs s) mzero ∧
          (∀ m1 m2, tors (qs s) m1 → tors (qs s) m2 → tors (qs s) (madd m1 m2)) ∧
          (∀ r m, Os s r → tors (qs s) m → tors (qs s) (smul r m)) ∧
          (∀ P1 P2 : R → Prop,
            (∀ x y, P1 x → P1 y → P1 (add x y)) →
            (∀ x, P1 x → P1 (neg x)) → (∀ x y, P1 y → P1 (mul x y)) →
            (∀ x y, P1 (mul x y) → P1 x ∨ P1 y) → (∀ a, RF a → (P1 a ↔ wp a)) →
            (∀ x y, P2 x → P2 y → P2 (add x y)) →
            (∀ x, P2 x → P2 (neg x)) → (∀ x y, P2 y → P2 (mul x y)) →
            (∀ x y, P2 (mul x y) → P2 x ∨ P2 y) → (∀ a, RF a → (P2 a ↔ wp a)) →
            ∀ m, tors (fun r => P1 r ∧ Os s r) m ↔ tors (fun r => P2 r ∧ Os s r) m)) := by
  -- Derived ring laws
  have hadd_zero : ∀ x, add x zero = x := fun x => by rw [hadd_comm, hzero_add]
  have hadd_neg_cancel : ∀ x, add x (neg x) = zero := fun x => by rw [hadd_comm, hneg_add_cancel]
  have hadd_left_comm : ∀ x y z, add x (add y z) = add y (add x z) := fun x y z => by
    rw [← hadd_assoc, hadd_comm x y, hadd_assoc]
  have hadd4 : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d) := fun a b c d => by
    rw [hadd_assoc, hadd_left_comm b c d, ← hadd_assoc]
  have hneg_unique : ∀ x y, add x y = zero → y = neg x := fun x y hxy => by
    calc y = add zero y := (hzero_add y).symm
      _ = add (add (neg x) x) y := by rw [hneg_add_cancel]
      _ = add (neg x) (add x y) := hadd_assoc _ _ _
      _ = add (neg x) zero := by rw [hxy]
      _ = neg x := hadd_zero _
  have hneg_zero : neg zero = zero := (hneg_unique zero zero (hzero_add zero)).symm
  have hneg_add : ∀ x y, neg (add x y) = add (neg x) (neg y) := fun x y => by
    symm
    apply hneg_unique
    rw [hadd4, hadd_neg_cancel, hadd_neg_cancel, hzero_add]
  have hadd_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z) := fun x y z => by
    rw [hmul_comm, hmul_add, hmul_comm z x, hmul_comm z y]
  have hmul_zero : ∀ x, mul x zero = zero := fun x => by
    have h1 : add (mul x zero) (mul x zero) = add (mul x zero) zero := by
      rw [← hmul_add, hzero_add, hadd_zero]
    calc mul x zero = add (neg (mul x zero)) (add (mul x zero) (mul x zero)) := by
            rw [← hadd_assoc, hneg_add_cancel, hzero_add]
      _ = add (neg (mul x zero)) (add (mul x zero) zero) := by rw [h1]
      _ = add (add (neg (mul x zero)) (mul x zero)) zero := (hadd_assoc _ _ _).symm
      _ = zero := by rw [hneg_add_cancel, hzero_add]
  have hmul_neg : ∀ x y, mul x (neg y) = neg (mul x y) := fun x y => by
    apply hneg_unique
    rw [← hmul_add, hadd_neg_cancel, hmul_zero]
  have hmul_one : ∀ x, mul x one = x := fun x => by rw [hmul_comm, hone_mul]
  intro RF wp hRF1 hRFadd hRFneg hRFmul hwpRF hwp0 hwpadd hwpneg hwpmul hwp1 hwpprime
    wpProd wpPowE Os qs s hs hcontr
  have hRF0 : RF zero := hwpRF zero hwp0
  -- Ideal properties of wpPowE s
  have hJ0 : wpPowE s zero := ⟨0, fun _ => zero, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  have hJadd : ∀ x y, wpPowE s x → wpPowE s y → wpPowE s (add x y) := by
    rintro x y ⟨nx, tx, htx, rfl⟩ ⟨ny, ty, hty, rfl⟩
    refine ⟨nx + ny, fun i => if i < nx then tx i else ty (i - nx), ?_, ?_⟩
    · intro i hi
      by_cases hix : i < nx
      · dsimp only; rw [if_pos hix]; exact htx i hix
      · dsimp only; rw [if_neg hix]; exact hty (i - nx) (by omega)
    · rw [sumR_split zero add hadd_assoc hadd_zero]
      have hcongr : ∀ (n : ℕ) (f g : ℕ → R), (∀ i, i < n → f i = g i) →
          sumR zero add n f = sumR zero add n g := by
        intro n f g hfg
        induction n with
        | zero => rfl
        | succ n ih =>
          show add (sumR zero add n f) (f n) = add (sumR zero add n g) (g n)
          rw [ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg n (Nat.lt_succ_self n)]
      congr 1
      · exact hcongr nx _ _ (fun i hi => (if_pos hi).symm)
      · exact hcongr ny _ _ (fun j _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left])
  have hJmul : ∀ r x, wpPowE s x → wpPowE s (mul r x) := by
    rintro r x ⟨n, t, ht, rfl⟩
    refine ⟨n, fun i => mul r (t i), ?_, sumR_mul_left zero add mul hmul_zero hmul_add r n t⟩
    intro i hi
    rcases ht i hi with ⟨f, e, hf, hti⟩
    refine ⟨f, mul r e, hf, ?_⟩
    dsimp only; rw [hti, ← hmul_assoc, hmul_comm r (prodR one mul s f), hmul_assoc]
  have hJneg : ∀ x, wpPowE s x → wpPowE s (neg x) := by
    rintro x ⟨n, t, ht, rfl⟩
    refine ⟨n, fun i => neg (t i), ?_, sumR_neg zero add neg hneg_zero hneg_add n t⟩
    intro i hi
    rcases ht i hi with ⟨f, e, hf, hti⟩
    refine ⟨f, neg e, hf, ?_⟩
    dsimp only; rw [hti, hmul_neg]
  -- Part 1a: Os s is a subring containing RF and wpPowE s
  have hOs1 : Os s one := ⟨one, zero, hRF1, hJ0, (hadd_zero one).symm⟩
  have hOsRF : ∀ a, RF a → Os s a := fun a ha => ⟨a, zero, ha, hJ0, (hadd_zero a).symm⟩
  have hOsJ : ∀ b, wpPowE s b → Os s b := fun b hb => ⟨zero, b, hRF0, hb, (hzero_add b).symm⟩
  have hOsadd : ∀ x y, Os s x → Os s y → Os s (add x y) := by
    rintro x y ⟨a1, b1, ha1, hb1, rfl⟩ ⟨a2, b2, ha2, hb2, rfl⟩
    exact ⟨add a1 a2, add b1 b2, hRFadd a1 a2 ha1 ha2, hJadd b1 b2 hb1 hb2, hadd4 a1 b1 a2 b2⟩
  have hOsneg : ∀ x, Os s x → Os s (neg x) := by
    rintro x ⟨a, b, ha, hb, rfl⟩
    exact ⟨neg a, neg b, hRFneg a ha, hJneg b hb, hneg_add a b⟩
  have hOsmul : ∀ x y, Os s x → Os s y → Os s (mul x y) := by
    rintro x y ⟨a1, b1, ha1, hb1, rfl⟩ ⟨a2, b2, ha2, hb2, rfl⟩
    refine ⟨mul a1 a2, add (mul a1 b2) (add (mul b1 a2) (mul b1 b2)),
            hRFmul a1 a2 ha1 ha2,
            hJadd _ _ (hJmul a1 b2 hb2)
              (hJadd _ _ (by rw [hmul_comm]; exact hJmul a2 b1 hb1) (hJmul b1 b2 hb2)), ?_⟩
    rw [hadd_mul, hmul_add, hmul_add, hadd_assoc]
  -- Part 1b: qs s is a prime ideal of Os s lying over wp
  have hqsOs : ∀ x, qs s x → Os s x := fun x ⟨a, b, ha, hb, hx⟩ => ⟨a, b, hwpRF a ha, hb, hx⟩
  have hqs0 : qs s zero := ⟨zero, zero, hwp0, hJ0, (hzero_add zero).symm⟩
  have hqsadd : ∀ x y, qs s x → qs s y → qs s (add x y) := by
    rintro x y ⟨a1, b1, ha1, hb1, rfl⟩ ⟨a2, b2, ha2, hb2, rfl⟩
    exact ⟨add a1 a2, add b1 b2, hwpadd a1 a2 ha1 ha2, hJadd b1 b2 hb1 hb2, hadd4 a1 b1 a2 b2⟩
  have hqsneg : ∀ x, qs s x → qs s (neg x) := by
    rintro x ⟨a, b, ha, hb, rfl⟩
    exact ⟨neg a, neg b, hwpneg a ha, hJneg b hb, hneg_add a b⟩
  have hqsmul : ∀ x y, Os s x → qs s y → qs s (mul x y) := by
    rintro x y ⟨a1, b1, ha1, hb1, rfl⟩ ⟨a2, b2, ha2, hb2, rfl⟩
    refine ⟨mul a1 a2, add (mul a1 b2) (add (mul b1 a2) (mul b1 b2)),
            hwpmul a1 a2 ha1 ha2,
            hJadd _ _ (hJmul a1 b2 hb2)
              (hJadd _ _ (by rw [hmul_comm]; exact hJmul a2 b1 hb1) (hJmul b1 b2 hb2)), ?_⟩
    rw [hadd_mul, hmul_add, hmul_add, hadd_assoc]
  have hqs_contr : ∀ a, RF a → (qs s a ↔ wp a) := by
    intro a ha
    constructor
    · intro ⟨p, b, hp, hb, heq⟩
      have hb_eq : b = add a (neg p) := by
        calc b = add (add p b) (neg p) := by
                rw [hadd_comm p b, hadd_assoc, hadd_neg_cancel, hadd_zero]
          _ = add a (neg p) := by rw [heq]
      have hb_RF : RF b := by rw [hb_eq]; exact hRFadd a (neg p) ha (hRFneg p (hwpRF p hp))
      have hb_wp : wp b := hcontr b hb_RF hb
      rw [heq]
      exact hwpadd p b hp hb_wp
    · intro hpa
      exact ⟨a, zero, hpa, hJ0, (hadd_zero a).symm⟩
  have hqs1 : ¬ qs s one := fun h => hwp1 ((hqs_contr one hRF1).mp h)
  have hqsprime : ∀ x y, Os s x → Os s y → qs s (mul x y) → qs s x ∨ qs s y := by
    rintro x y ⟨a1, b1, ha1, hb1, rfl⟩ ⟨a2, b2, ha2, hb2, rfl⟩ hxy
    have hmul_eq : mul (add a1 b1) (add a2 b2) =
        add (mul a1 a2) (add (mul a1 b2) (add (mul b1 a2) (mul b1 b2))) := by
      rw [hadd_mul, hmul_add, hmul_add, hadd_assoc]
    have hJrem : wpPowE s (add (mul a1 b2) (add (mul b1 a2) (mul b1 b2))) :=
      hJadd _ _ (hJmul a1 b2 hb2)
        (hJadd _ _ (by rw [hmul_comm]; exact hJmul a2 b1 hb1) (hJmul b1 b2 hb2))
    have hqrem : qs s (add (mul a1 b2) (add (mul b1 a2) (mul b1 b2))) :=
      ⟨zero, _, hwp0, hJrem, (hzero_add _).symm⟩
    have ha1a2_qs : qs s (mul a1 a2) := by
      have h1 : mul a1 a2 =
          add (mul (add a1 b1) (add a2 b2))
              (neg (add (mul a1 b2) (add (mul b1 a2) (mul b1 b2)))) := by
        rw [hmul_eq, hadd_assoc, hadd_neg_cancel, hadd_zero]
      rw [h1]
      exact hqsadd _ _ hxy (hqsneg _ hqrem)
    have ha1a2_wp : wp (mul a1 a2) := (hqs_contr (mul a1 a2) (hRFmul a1 a2 ha1 ha2)).mp ha1a2_qs
    rcases hwpprime a1 a2 ha1 ha2 ha1a2_wp with h1 | h2
    · exact Or.inl ⟨a1, b1, h1, hb1, rfl⟩
    · exact Or.inr ⟨a2, b2, h2, hb2, rfl⟩
  -- Part 1c: Maximality preservation
  have hqsmax : (∀ a, RF a → ¬ wp a → ∃ b c, RF b ∧ wp c ∧ add (mul a b) c = one) →
      (∀ x, Os s x → ¬ qs s x → ∃ y z, Os s y ∧ qs s z ∧ add (mul x y) z = one) := by
    rintro hmax x ⟨a, b, ha, hb, rfl⟩ hnotq
    have hnotwp : ¬ wp a := fun hpa => hnotq ⟨a, b, hpa, hb, rfl⟩
    rcases hmax a ha hnotwp with ⟨y, c, hy, hc, hyc⟩
    refine ⟨y, add c (neg (mul b y)), hOsRF y hy,
            ⟨c, neg (mul b y), hc, hJneg _ (by rw [hmul_comm]; exact hJmul y b hb), rfl⟩, ?_⟩
    rw [hadd_mul, hadd_assoc, hadd_left_comm (mul b y) c (neg (mul b y)),
        ← hadd_assoc (mul a y), hyc, hadd_neg_cancel, hadd_zero]
  -- Part 2a: Uniqueness of the prime ideal above wp in Os s
  have huniq : ∀ Q : R → Prop,
      (∀ x, Q x → Os s x) →
      (∀ x y, Q x → Q y → Q (add x y)) →
      (∀ x, Q x → Q (neg x)) →
      (∀ x y, Os s x → Q y → Q (mul x y)) →
      (∀ x y, Os s x → Os s y → Q (mul x y) → Q x ∨ Q y) →
      (∀ a, RF a → (Q a ↔ wp a)) →
      ∀ x, Q x ↔ qs s x := by
    intro Q hQOs hQadd hQneg hQmul hQprime hQcontr
    have hQ0 : Q zero := (hQcontr zero hRF0).mpr hwp0
    have hJ_sub_Q : ∀ b, wpPowE s b → Q b := by
      intro b hb
      rcases hb with ⟨n, t, ht, rfl⟩
      have hsq : Q (mul (sumR zero add n t) (sumR zero add n t)) := by
        rw [hmul_comm, sumR_mul_left zero add mul hmul_zero hmul_add]
        apply sumR_mem_ideal zero add Q hQ0 hQadd
        intro i hi
        rcases ht i hi with ⟨f, e, hf, hti⟩
        rw [hti]
        -- Since 1 ≤ s, prodR one mul s f = mul (prodR one mul (s - 1) f) (f (s - 1))
        have hs_eq : s = (s - 1) + 1 := by omega
        have hprod_split : prodR one mul s f = mul (prodR one mul (s - 1) f) (f (s - 1)) := by
          conv_lhs => rw [hs_eq]
          rfl
        rw [hprod_split]
        have hf_wp : wp (f (s - 1)) := hf (s - 1) (by omega)
        have hf_Q : Q (f (s - 1)) := (hQcontr _ (hwpRF _ hf_wp)).mpr hf_wp
        have hrest_J : wpPowE s (mul (sumR zero add n t) (mul (prodR one mul (s - 1) f) e)) := by
          rw [hmul_comm]
          exact hJmul (mul (prodR one mul (s - 1) f) e) (sumR zero add n t) ⟨n, t, ht, rfl⟩
        have hrearr :
            mul (sumR zero add n t) (mul (mul (prodR one mul (s - 1) f) (f (s - 1))) e) =
            mul (mul (sumR zero add n t) (mul (prodR one mul (s - 1) f) e)) (f (s - 1)) := by
          rw [hmul_assoc (prodR one mul (s - 1) f), hmul_comm (f (s - 1)) e,
              ← hmul_assoc (prodR one mul (s - 1) f), ← hmul_assoc]
        rw [hrearr]
        exact hQmul _ _ (hOsJ _ hrest_J) hf_Q
      rcases hQprime _ _ (hOsJ _ ⟨n, t, ht, rfl⟩) (hOsJ _ ⟨n, t, ht, rfl⟩) hsq with h | h <;> exact h
    intro x
    constructor
    · intro hQx
      rcases hQOs x hQx with ⟨a, b, ha, hb, rfl⟩
      have hQb : Q b := hJ_sub_Q b hb
      have hQa : Q a := by
        have ha_eq : a = add (add a b) (neg b) := by
          rw [hadd_assoc, hadd_neg_cancel, hadd_zero]
        rw [ha_eq]
        exact hQadd _ _ hQx (hQneg b hQb)
      exact ⟨a, b, (hQcontr a ha).mp hQa, hb, rfl⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact hQadd a b ((hQcontr a (hwpRF a ha)).mpr ha) (hJ_sub_Q b hb)
  -- Part 2b: Contraction of any prime P of R lying over wp equals qs s
  have hPcontr : ∀ P : R → Prop,
      (∀ x y, P x → P y → P (add x y)) →
      (∀ x, P x → P (neg x)) →
      (∀ x y, P y → P (mul x y)) →
      (∀ x y, P (mul x y) → P x ∨ P y) →
      (∀ a, RF a → (P a ↔ wp a)) →
      ∀ x, (P x ∧ Os s x) ↔ qs s x := by
    intro P hPadd hPneg hPmul hPprime hPwp
    apply huniq (fun x => P x ∧ Os s x)
    · exact fun _ h => h.2
    · exact fun _ _ h1 h2 => ⟨hPadd _ _ h1.1 h2.1, hOsadd _ _ h1.2 h2.2⟩
    · exact fun _ h => ⟨hPneg _ h.1, hOsneg _ h.2⟩
    · exact fun _ _ hx hy => ⟨hPmul _ _ hy.1, hOsmul _ _ hx hy.2⟩
    · intro x y hx hy hxy
      rcases hPprime x y hxy.1 with h1 | h2
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨h2, hy⟩
    · intro a ha
      constructor
      · exact fun h => (hPwp a ha).mp h.1
      · exact fun h => ⟨(hPwp a ha).mpr h, hOsRF a ha⟩
  -- Part 3: Torsion submodule A_s[P ∩ Os s] = A_s[qs s]
  refine ⟨⟨⟨hOs1, hOsadd, hOsneg, hOsmul, hOsRF, hOsJ⟩,
           ⟨hqsOs, hqs0, hqsadd, hqsneg, hqsmul, hqs_contr, hqs1, hqsprime⟩,
           hqsmax⟩,
          ⟨huniq, hPcontr⟩, ?_⟩
  intro M mzero madd smul hm0 hm_smul0 hm_add hm_radd hm_rmul tors
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- tors (qs s) m ↔ tors wp m ∧ tors (wpPowE s) m
    intro m
    constructor
    · intro hm
      exact ⟨fun a ha => hm a ⟨a, zero, ha, hJ0, (hadd_zero a).symm⟩,
             fun b hb => hm b ⟨zero, b, hwp0, hb, (hzero_add b).symm⟩⟩
    · rintro ⟨hwp_m, hJ_m⟩ r ⟨a, b, ha, hb, rfl⟩
      rw [hm_radd a b m (hOsRF a (hwpRF a ha)) (hOsJ b hb), hwp_m a ha, hJ_m b hb, hm0]
  · -- tors (qs s) mzero
    exact fun r hr => hm_smul0 r (hqsOs r hr)
  · -- closed under madd
    intro m1 m2 h1 h2 r hr
    rw [hm_add r m1 m2 (hqsOs r hr), h1 r hr, h2 r hr, hm0]
  · -- closed under Os s-scalar multiplication
    intro r m hr hm x hx
    rw [← hm_rmul x r m (hqsOs x hx) hr, hmul_comm]
    exact hm (mul r x) (hqsmul r x hr hx)
  · -- independence of choice of prime P1, P2 lying over wp
    intro P1 P2 hP1add hP1neg hP1mul hP1prime hP1wp
          hP2add hP2neg hP2mul hP2prime hP2wp m
    have h1 := hPcontr P1 hP1add hP1neg hP1mul hP1prime hP1wp
    have h2 := hPcontr P2 hP2add hP2neg hP2mul hP2prime hP2wp
    constructor
    · intro hm r hr
      exact hm r ((h1 r).mpr ((h2 r).mp hr))
    · intro hm r hr
      exact hm r ((h2 r).mpr ((h1 r).mp hr))

/-! ## Section 2: Part 4 — Concrete Split-Prime Local Model `ℤ ↪ ℤ × ℤ`, `℘ = pℤ` -/

private theorem part4_split_model (p : ℕ) (hp : Nat.Prime p) :
    let p1 : ℤ × ℤ → Prop := fun z => (p : ℤ) ∣ z.1
    let p2 : ℤ × ℤ → Prop := fun z => (p : ℤ) ∣ z.2
    let OsZ : ℕ → ℤ × ℤ → Prop := fun s z => ((p ^ s : ℕ) : ℤ) ∣ (z.1 - z.2)
    let qsZ : ℕ → ℤ × ℤ → Prop := fun s z =>
      OsZ s z ∧ (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2
    let pOsZ : ℕ → ℤ × ℤ → Prop := fun s z =>
      ∃ u : ℤ × ℤ, OsZ s u ∧ z = ((p : ℤ) * u.1, (p : ℤ) * u.2)
    (∃ z : ℤ × ℤ, p1 z ∧ ¬ p2 z) ∧
    (∃ v : ℤ × ℤ,
      (∀ r : ℤ × ℤ, p1 r → (p : ℤ) ∣ (r.1 * v.1) ∧ (p : ℤ) ∣ (r.2 * v.2)) ∧
      ¬ (∀ r : ℤ × ℤ, p2 r → (p : ℤ) ∣ (r.1 * v.1) ∧ (p : ℤ) ∣ (r.2 * v.2))) ∧
    (∀ s : ℕ, 1 ≤ s →
      (∀ z : ℤ × ℤ, (p1 z ∧ OsZ s z) ↔ qsZ s z) ∧
      (∀ z : ℤ × ℤ, (p2 z ∧ OsZ s z) ↔ qsZ s z) ∧
      OsZ s (((p ^ s : ℕ) : ℤ), 0) ∧
      ¬ pOsZ s (((p ^ s : ℕ) : ℤ), 0) ∧
      (∀ r : ℤ × ℤ, qsZ s r →
        pOsZ s (r.1 * ((p ^ s : ℕ) : ℤ), r.2 * 0)) ∧
      OsZ s (1, 1) ∧
      ¬ (∀ r : ℤ × ℤ, qsZ s r → pOsZ s (r.1 * 1, r.2 * 1))) := by
  intro p1 p2 OsZ qsZ pOsZ
  have hp2 : 2 ≤ p := hp.two_le
  have hp_not_dvd_1 : ¬ ((p : ℤ) ∣ 1) := by
    intro ⟨k, hk⟩
    have : (p : ℤ) * k = 1 := hk.symm
    have hpos : (2 : ℤ) ≤ (p : ℤ) := by omega
    by_cases hk0 : k ≤ 0
    · have : (p : ℤ) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
      omega
    · have : (p : ℤ) * 1 ≤ (p : ℤ) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  refine ⟨?_, ?_, ?_⟩
  · -- Distinct primes p1 ≠ p2: witness (0, 1)
    exact ⟨(0, 1), ⟨0, by simp⟩, hp_not_dvd_1⟩
  · -- At s = 0, v = (1, 0) lies in A_0[p1] \ A_0[p2]
    refine ⟨(1, 0), ?_, ?_⟩
    · intro r ⟨k, hk⟩
      exact ⟨⟨k, by rw [hk, Int.mul_one]⟩, ⟨0, by simp⟩⟩
    · intro h
      have h1 := (h (1, 0) ⟨0, by simp⟩).1
      rw [Int.mul_one] at h1
      exact hp_not_dvd_1 h1
  · -- At every s ≥ 1
    intro s hs
    have hp_dvd_ps : (p : ℤ) ∣ ((p ^ s : ℕ) : ℤ) := by
      refine ⟨((p ^ (s - 1) : ℕ) : ℤ), ?_⟩
      have hnat : p ^ s = p * p ^ (s - 1) := by
        have hseq : s = (s - 1) + 1 := by omega
        conv_lhs => rw [hseq, Nat.pow_succ, Nat.mul_comm]
      rw [hnat, Int.natCast_mul]
    have hnot_pOs_ps : ¬ pOsZ s (((p ^ s : ℕ) : ℤ), 0) := by
      intro ⟨⟨u1, u2⟩, huOs, heq⟩
      have h1 : ((p ^ s : ℕ) : ℤ) = (p : ℤ) * u1 := congrArg Prod.fst heq
      have h2 : (0 : ℤ) = (p : ℤ) * u2 := congrArg Prod.snd heq
      have hu2 : u2 = 0 := by
        rcases Int.mul_eq_zero.mp h2.symm with h | h
        · omega
        · exact h
      have hnat : p ^ s = p * p ^ (s - 1) := by
        have hseq : s = (s - 1) + 1 := by omega
        conv_lhs => rw [hseq, Nat.pow_succ, Nat.mul_comm]
      have hu1 : u1 = ((p ^ (s - 1) : ℕ) : ℤ) := by
        have hp_ne : (p : ℤ) ≠ 0 := by omega
        have hmul : (p : ℤ) * u1 = (p : ℤ) * ((p ^ (s - 1) : ℕ) : ℤ) := by
          rw [← h1, hnat, Int.natCast_mul]
        exact Int.eq_of_mul_eq_mul_left hp_ne hmul
      rcases huOs with ⟨k, hk⟩
      rw [hu1, hu2, Int.sub_zero] at hk
      have hpow_pos : 0 < p ^ (s - 1) := Nat.pow_pos (by omega)
      have hpow_lt : p ^ (s - 1) < p ^ s := by
        rw [hnat]
        have h2p : 2 * p ^ (s - 1) ≤ p * p ^ (s - 1) := Nat.mul_le_mul_right _ hp2
        omega
      by_cases hk0 : k ≤ 0
      · have : ((p ^ s : ℕ) : ℤ) * k ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hk0
        omega
      · have : ((p ^ s : ℕ) : ℤ) * 1 ≤ ((p ^ s : ℕ) : ℤ) * k :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
        omega
    refine ⟨?_, ?_, ?_, hnot_pOs_ps, ?_, ?_, ?_⟩
    · -- (p1 z ∧ OsZ s z) ↔ qsZ s z
      intro z
      constructor
      · intro ⟨⟨k1, hk1⟩, ⟨kd, hkd⟩⟩
        refine ⟨⟨kd, hkd⟩, ⟨k1, hk1⟩, ?_⟩
        rcases hp_dvd_ps with ⟨kp, hkp⟩
        refine ⟨k1 - kp * kd, ?_⟩
        have : z.2 = z.1 - (z.1 - z.2) := by omega
        rw [this, hkd, hk1, hkp, Int.mul_sub, Int.mul_assoc]
      · exact fun ⟨hOs, hp1, _⟩ => ⟨hp1, hOs⟩
    · -- (p2 z ∧ OsZ s z) ↔ qsZ s z
      intro z
      constructor
      · intro ⟨⟨k2, hk2⟩, ⟨kd, hkd⟩⟩
        refine ⟨⟨kd, hkd⟩, ?_, ⟨k2, hk2⟩⟩
        rcases hp_dvd_ps with ⟨kp, hkp⟩
        refine ⟨k2 + kp * kd, ?_⟩
        have : z.1 = z.2 + (z.1 - z.2) := by omega
        rw [this, hkd, hk2, hkp, Int.mul_add, Int.mul_assoc]
      · exact fun ⟨hOs, _, hp2z⟩ => ⟨hp2z, hOs⟩
    · -- OsZ s (p^s, 0)
      exact ⟨1, by simp⟩
    · -- qsZ s annihilates (p^s, 0) mod pOsZ s
      intro r ⟨_, ⟨k, hk⟩, _⟩
      refine ⟨(k * ((p ^ s : ℕ) : ℤ), 0), ⟨k, by rw [Int.sub_zero, Int.mul_comm]⟩, ?_⟩
      refine Prod.ext ?_ (by simp)
      rw [hk, Int.mul_assoc]
    · -- OsZ s (1, 1)
      exact ⟨0, by simp⟩
    · -- (1, 1) is NOT annihilated by qsZ s mod pOsZ s
      intro hall
      have hqs_ps : qsZ s (((p ^ s : ℕ) : ℤ), 0) :=
        ⟨⟨1, by simp⟩, hp_dvd_ps, ⟨0, by simp⟩⟩
      have hmem := hall (((p ^ s : ℕ) : ℤ), 0) hqs_ps
      simp only [Int.mul_one] at hmem
      exact hnot_pOs_ps hmem

/-! ## Final Assembly of `OMA.S_mo_451848.main` -/

theorem main_proof :
    (∀ (R : Type) (zero one : R) (add mul : R → R → R) (neg : R → R),
      (∀ x y z, add (add x y) z = add x (add y z)) →
      (∀ x y, add x y = add y x) →
      (∀ x, add zero x = x) →
      (∀ x, add (neg x) x = zero) →
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) →
      (∀ x y, mul x y = mul y x) →
      (∀ x, mul one x = x) →
      (∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) →
      let sumR : ℕ → (ℕ → R) → R := fun n f =>
        Nat.rec zero (fun k acc => add acc (f k)) n
      let prodR : ℕ → (ℕ → R) → R := fun n f =>
        Nat.rec one (fun k acc => mul acc (f k)) n
      ∀ (RF wp : R → Prop),
        RF one →
        (∀ a b, RF a → RF b → RF (add a b)) →
        (∀ a, RF a → RF (neg a)) →
        (∀ a b, RF a → RF b → RF (mul a b)) →
        (∀ a, wp a → RF a) →
        wp zero →
        (∀ a b, wp a → wp b → wp (add a b)) →
        (∀ a, wp a → wp (neg a)) →
        (∀ a b, RF a → wp b → wp (mul a b)) →
        ¬ wp one →
        (∀ a b, RF a → RF b → wp (mul a b) → wp a ∨ wp b) →
        let wpProd : ℕ → R → Prop := fun s x =>
          ∃ (f : ℕ → R) (e : R), (∀ i, i < s → wp (f i)) ∧ x = mul (prodR s f) e
        let wpPowE : ℕ → R → Prop := fun s x =>
          ∃ (n : ℕ) (t : ℕ → R), (∀ i, i < n → wpProd s (t i)) ∧ x = sumR n t
        let Os : ℕ → R → Prop := fun s x =>
          ∃ a b, RF a ∧ wpPowE s b ∧ x = add a b
        let qs : ℕ → R → Prop := fun s x =>
          ∃ a b, wp a ∧ wpPowE s b ∧ x = add a b
        ∀ s : ℕ, 1 ≤ s →
          (∀ a, RF a → wpPowE s a → wp a) →
          ((Os s one ∧
            (∀ x y, Os s x → Os s y → Os s (add x y)) ∧
            (∀ x, Os s x → Os s (neg x)) ∧
            (∀ x y, Os s x → Os s y → Os s (mul x y)) ∧
            (∀ a, RF a → Os s a) ∧
            (∀ b, wpPowE s b → Os s b)) ∧
           ((∀ x, qs s x → Os s x) ∧
            qs s zero ∧
            (∀ x y, qs s x → qs s y → qs s (add x y)) ∧
            (∀ x, qs s x → qs s (neg x)) ∧
            (∀ x y, Os s x → qs s y → qs s (mul x y)) ∧
            (∀ a, RF a → (qs s a ↔ wp a)) ∧
            ¬ qs s one ∧
            (∀ x y, Os s x → Os s y → qs s (mul x y) → qs s x ∨ qs s y)) ∧
           ((∀ a, RF a → ¬ wp a → ∃ b c, RF b ∧ wp c ∧ add (mul a b) c = one) →
            (∀ x, Os s x → ¬ qs s x → ∃ y z, Os s y ∧ qs s z ∧ add (mul x y) z = one))) ∧
          ((∀ Q : R → Prop,
              (∀ x, Q x → Os s x) →
              (∀ x y, Q x → Q y → Q (add x y)) →
              (∀ x, Q x → Q (neg x)) →
              (∀ x y, Os s x → Q y → Q (mul x y)) →
              (∀ x y, Os s x → Os s y → Q (mul x y) → Q x ∨ Q y) →
              (∀ a, RF a → (Q a ↔ wp a)) →
              ∀ x, Q x ↔ qs s x) ∧
           (∀ P : R → Prop,
              (∀ x y, P x → P y → P (add x y)) →
              (∀ x, P x → P (neg x)) →
              (∀ x y, P y → P (mul x y)) →
              (∀ x y, P (mul x y) → P x ∨ P y) →
              (∀ a, RF a → (P a ↔ wp a)) →
              ∀ x, (P x ∧ Os s x) ↔ qs s x)) ∧
          (∀ (M : Type) (mzero : M) (madd : M → M → M) (smul : R → M → M),
            madd mzero mzero = mzero →
            (∀ r, Os s r → smul r mzero = mzero) →
            (∀ r m1 m2, Os s r → smul r (madd m1 m2) = madd (smul r m1) (smul r m2)) →
            (∀ r1 r2 m, Os s r1 → Os s r2 → smul (add r1 r2) m = madd (smul r1 m) (smul r2 m)) →
            (∀ r1 r2 m, Os s r1 → Os s r2 → smul (mul r1 r2) m = smul r1 (smul r2 m)) →
            let tors : (R → Prop) → M → Prop := fun I m => ∀ r, I r → smul r m = mzero
            (∀ m, tors (qs s) m ↔ (tors wp m ∧ tors (wpPowE s) m)) ∧
            tors (qs s) mzero ∧
            (∀ m1 m2, tors (qs s) m1 → tors (qs s) m2 → tors (qs s) (madd m1 m2)) ∧
            (∀ r m, Os s r → tors (qs s) m → tors (qs s) (smul r m)) ∧
            (∀ P1 P2 : R → Prop,
              (∀ x y, P1 x → P1 y → P1 (add x y)) →
              (∀ x, P1 x → P1 (neg x)) → (∀ x y, P1 y → P1 (mul x y)) →
              (∀ x y, P1 (mul x y) → P1 x ∨ P1 y) → (∀ a, RF a → (P1 a ↔ wp a)) →
              (∀ x y, P2 x → P2 y → P2 (add x y)) →
              (∀ x, P2 x → P2 (neg x)) → (∀ x y, P2 y → P2 (mul x y)) →
              (∀ x y, P2 (mul x y) → P2 x ∨ P2 y) → (∀ a, RF a → (P2 a ↔ wp a)) →
              ∀ m, tors (fun r => P1 r ∧ Os s r) m ↔ tors (fun r => P2 r ∧ Os s r) m))) ∧
    (∀ p : ℕ, Nat.Prime p →
      let p1 : ℤ × ℤ → Prop := fun z => (p : ℤ) ∣ z.1
      let p2 : ℤ × ℤ → Prop := fun z => (p : ℤ) ∣ z.2
      let OsZ : ℕ → ℤ × ℤ → Prop := fun s z => ((p ^ s : ℕ) : ℤ) ∣ (z.1 - z.2)
      let qsZ : ℕ → ℤ × ℤ → Prop := fun s z =>
        OsZ s z ∧ (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2
      let pOsZ : ℕ → ℤ × ℤ → Prop := fun s z =>
        ∃ u : ℤ × ℤ, OsZ s u ∧ z = ((p : ℤ) * u.1, (p : ℤ) * u.2)
      (∃ z : ℤ × ℤ, p1 z ∧ ¬ p2 z) ∧
      (∃ v : ℤ × ℤ,
        (∀ r : ℤ × ℤ, p1 r → (p : ℤ) ∣ (r.1 * v.1) ∧ (p : ℤ) ∣ (r.2 * v.2)) ∧
        ¬ (∀ r : ℤ × ℤ, p2 r → (p : ℤ) ∣ (r.1 * v.1) ∧ (p : ℤ) ∣ (r.2 * v.2))) ∧
      (∀ s : ℕ, 1 ≤ s →
        (∀ z : ℤ × ℤ, (p1 z ∧ OsZ s z) ↔ qsZ s z) ∧
        (∀ z : ℤ × ℤ, (p2 z ∧ OsZ s z) ↔ qsZ s z) ∧
        OsZ s (((p ^ s : ℕ) : ℤ), 0) ∧
        ¬ pOsZ s (((p ^ s : ℕ) : ℤ), 0) ∧
        (∀ r : ℤ × ℤ, qsZ s r →
          pOsZ s (r.1 * ((p ^ s : ℕ) : ℤ), r.2 * 0)) ∧
        OsZ s (1, 1) ∧
        ¬ (∀ r : ℤ × ℤ, qsZ s r → pOsZ s (r.1 * 1, r.2 * 1)))) :=
  ⟨parts123, part4_split_model⟩

end OMA.P_mo_451848

theorem OMA.solution : type_of% @OMA.S_mo_451848.main :=
  OMA.P_mo_451848.main_proof
