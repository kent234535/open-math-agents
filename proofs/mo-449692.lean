import OMAStatements.S_mo_449692
import Mathlib.Tactic.Abel

open OMA.S_mo_449692

namespace OMA.P_mo_449692

/-! ## Section 1: Basic DGA, ScalarDGA, and Graded Trace Lemmas -/

private lemma d_one_A (A : DiffGradedAlg) :
    A.d (@OfNat.ofNat _ 1 A.instRing.toOne.toOfNat1) =
      @OfNat.ofNat _ 0 A.instRing.toZero.toOfNat0 := by
  let := A.instRing
  have h : A.d (1 * 1) = A.d 1 * 1 + altSign 0 (1 * A.d 1) :=
    A.d_mul A.homog_one
  have h1 : altSign 0 (1 * A.d 1) = A.d 1 := by
    unfold altSign
    simp only [Nat.zero_mod, ↓reduceIte, one_mul]
  rw [mul_one, mul_one, h1] at h
  have h2 : A.d 1 - A.d 1 = A.d 1 + A.d 1 - A.d 1 := congrArg (· - A.d 1) h
  rw [sub_self, add_sub_cancel_right] at h2
  exact h2.symm

private lemma d_zero_O (Ω : ScalarDGA) :
    Ω.d (@OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0) =
      @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := Ω.instRing
  have h : Ω.d 0 + Ω.d 0 = Ω.d 0 := by
    rw [← Ω.d_add, add_zero]
  have h2 : Ω.d 0 + Ω.d 0 - Ω.d 0 = Ω.d 0 - Ω.d 0 := congrArg (· - Ω.d 0) h
  rw [add_sub_cancel_right, sub_self] at h2
  exact h2

private lemma d_neg_O (Ω : ScalarDGA) (x : Ω.Carrier) :
    Ω.d (@Neg.neg _ Ω.instRing.toNeg x) = @Neg.neg _ Ω.instRing.toNeg (Ω.d x) := by
  let := Ω.instRing
  have h : Ω.d (-x) + Ω.d x = 0 := by
    rw [← Ω.d_add, neg_add_cancel, d_zero_O]
  exact eq_neg_of_add_eq_zero_left h

private lemma d_sub_O (Ω : ScalarDGA) (x y : Ω.Carrier) :
    Ω.d (@HSub.hSub _ _ _ (@instHSub _ Ω.instRing.toSub) x y) =
      @HSub.hSub _ _ _ (@instHSub _ Ω.instRing.toSub) (Ω.d x) (Ω.d y) := by
  let := Ω.instRing
  change Ω.d (x - y) = Ω.d x - Ω.d y
  rw [sub_eq_add_neg, Ω.d_add, d_neg_O, ← sub_eq_add_neg]

private lemma smul_zero_O (Ω : ScalarDGA) (r : Ω.R) :
    Ω.smul r (@OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0) =
      @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := Ω.instRing
  have h : Ω.smul r 0 + Ω.smul r 0 = Ω.smul r 0 := by
    rw [← Ω.smul_add, add_zero]
  have h2 : Ω.smul r 0 + Ω.smul r 0 - Ω.smul r 0 = Ω.smul r 0 - Ω.smul r 0 :=
    congrArg (· - Ω.smul r 0) h
  rw [add_sub_cancel_right, sub_self] at h2
  exact h2

private lemma smul_neg_O (Ω : ScalarDGA) (r : Ω.R) (x : Ω.Carrier) :
    Ω.smul r (@Neg.neg _ Ω.instRing.toNeg x) =
      @Neg.neg _ Ω.instRing.toNeg (Ω.smul r x) := by
  let := Ω.instRing
  have h : Ω.smul r (-x) + Ω.smul r x = 0 := by
    rw [← Ω.smul_add, neg_add_cancel, smul_zero_O]
  exact eq_neg_of_add_eq_zero_left h

private lemma smul_sub_O (Ω : ScalarDGA) (r : Ω.R) (x y : Ω.Carrier) :
    Ω.smul r (@HSub.hSub _ _ _ (@instHSub _ Ω.instRing.toSub) x y) =
      @HSub.hSub _ _ _ (@instHSub _ Ω.instRing.toSub) (Ω.smul r x) (Ω.smul r y) := by
  let := Ω.instRing
  change Ω.smul r (x - y) = Ω.smul r x - Ω.smul r y
  rw [sub_eq_add_neg, Ω.smul_add, smul_neg_O, ← sub_eq_add_neg]

private lemma two_smul_cancel (Ω : ScalarDGA) (x : Ω.Carrier)
    (h : @HAdd.hAdd _ _ _ (@instHAdd _ Ω.instRing.toAdd) x x =
      @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0) :
    x = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := Ω.instCommRing
  let := Ω.instRing
  have h1 : Ω.smul ((1 + 1) * Ω.inv2) x = x := by
    rw [Ω.two_mul_inv2, Ω.one_smul]
  rw [← h1, mul_comm (1 + 1 : Ω.R) Ω.inv2, Ω.mul_smul, Ω.add_smul, Ω.one_smul, h, smul_zero_O]

private lemma three_smul_cancel (Ω : ScalarDGA) (x : Ω.Carrier) :
    Ω.smul Ω.inv3
      (@HAdd.hAdd _ _ _ (@instHAdd _ Ω.instRing.toAdd)
        (@HAdd.hAdd _ _ _ (@instHAdd _ Ω.instRing.toAdd) x x) x) = x := by
  let := Ω.instCommRing
  let := Ω.instRing
  have hadd : Ω.smul ((1 + 1) + 1 : Ω.R) x = x + x + x := by
    rw [Ω.add_smul, Ω.add_smul, Ω.one_smul]
  rw [← hadd, ← Ω.mul_smul, mul_comm Ω.inv3 ((1 + 1) + 1 : Ω.R), Ω.three_mul_inv3, Ω.one_smul]

private lemma tr_zero {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω) :
    T.tr (@OfNat.ofNat _ 0 A.instRing.toZero.toOfNat0) =
      @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := A.instRing
  let := Ω.instRing
  have h : T.tr 0 + T.tr 0 = T.tr 0 := by
    rw [← T.tr_add, add_zero]
  have h2 : T.tr 0 + T.tr 0 - T.tr 0 = T.tr 0 - T.tr 0 := congrArg (· - T.tr 0) h
  rw [add_sub_cancel_right, sub_self] at h2
  exact h2

private lemma tr_neg {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω) (x : A.Carrier) :
    T.tr (@Neg.neg _ A.instRing.toNeg x) = @Neg.neg _ Ω.instRing.toNeg (T.tr x) := by
  let := A.instRing
  let := Ω.instRing
  have h : T.tr (-x) + T.tr x = 0 := by
    rw [← T.tr_add, neg_add_cancel, tr_zero]
  exact eq_neg_of_add_eq_zero_left h

private lemma tr_sub {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω)
    (x y : A.Carrier) :
    T.tr (@HSub.hSub _ _ _ (@instHSub _ A.instRing.toSub) x y) =
      @HSub.hSub _ _ _ (@instHSub _ Ω.instRing.toSub) (T.tr x) (T.tr y) := by
  let := A.instRing
  let := Ω.instRing
  change T.tr (x - y) = T.tr x - T.tr y
  rw [sub_eq_add_neg, T.tr_add, tr_neg, ← sub_eq_add_neg]

private lemma tr_conj {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω)
    {k : Nat} {g₀ g₁ x : A.Carrier}
    (hg₀ : A.IsHomog 0 g₀) (hg₁ : A.IsHomog 0 g₁) (hx : A.IsHomog k x)
    (hinv : @HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) g₁ g₀ =
      @OfNat.ofNat _ 1 A.instRing.toOne.toOfNat1) :
    T.tr (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul)
      (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) g₀ x) g₁) = T.tr x := by
  let := A.instRing
  let := Ω.instRing
  change T.tr (g₀ * x * g₁) = T.tr x
  have hcyc := T.tr_cyclic (A.homog_mul hg₀ hx) hg₁
  have hsign : @altSign _ Ω.instRing.toAddCommGroup ((0 + k) * 0) (T.tr (g₁ * (g₀ * x))) =
      T.tr (g₁ * (g₀ * x)) := by
    unfold altSign
    simp only [Nat.mul_zero, Nat.zero_mod, ↓reduceIte]
  rw [hsign] at hcyc
  rw [hcyc, ← mul_assoc, hinv, one_mul]

private lemma tr_antisymm1 {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω)
    {x y : A.Carrier} (hx : A.IsHomog 1 x) (hy : A.IsHomog 1 y) :
    T.tr (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) x y) =
      @Neg.neg _ Ω.instRing.toNeg
        (T.tr (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) y x)) := by
  let := A.instRing
  let := Ω.instRing
  have hcyc := T.tr_cyclic hx hy
  unfold altSign at hcyc
  simp only [Nat.mul_one, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte] at hcyc
  exact hcyc

private lemma tr_sq_zero {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω)
    {x : A.Carrier} (hx : A.IsHomog 1 x) :
    T.tr (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) x x) =
      @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := A.instRing
  let := Ω.instRing
  apply two_smul_cancel Ω
  have h := tr_antisymm1 T hx hx
  change T.tr (x * x) + T.tr (x * x) = 0
  have h2 : T.tr (x * x) + T.tr (x * x) = T.tr (x * x) + -T.tr (x * x) :=
    congrArg (T.tr (x * x) + ·) h
  rw [h2, add_neg_cancel]

private lemma tr_triple_cyclic {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω)
    {x y z : A.Carrier} (hx : A.IsHomog 1 x) (hy : A.IsHomog 1 y) (hz : A.IsHomog 1 z) :
    T.tr (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul)
      (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) x y) z) =
    T.tr (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul)
      (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) y z) x) := by
  let := A.instRing
  let := Ω.instRing
  change T.tr (x * y * z) = T.tr (y * z * x)
  rw [mul_assoc x y z]
  have hcyc := T.tr_cyclic hx (A.homog_mul hy hz)
  unfold altSign at hcyc
  simp only [Nat.one_mul, Nat.mod_self, ↓reduceIte] at hcyc
  exact hcyc

private lemma tr_four_zero {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω)
    {x : A.Carrier} (hx : A.IsHomog 1 x) :
    T.tr (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul)
      (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul)
        (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) x x) x) x) =
      @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := A.instRing
  let := Ω.instRing
  apply two_smul_cancel Ω
  change T.tr (x * x * x * x) + T.tr (x * x * x * x) = 0
  have hcyc := T.tr_cyclic (A.homog_mul (A.homog_mul hx hx) hx) hx
  unfold altSign at hcyc
  simp only [Nat.mul_one] at hcyc
  have hmod : (1 + 1 + 1) % 2 ≠ 0 := by decide
  rw [if_neg hmod] at hcyc
  have hassoc : x * (x * x * x) = x * x * x * x := by
    rw [← mul_assoc, ← mul_assoc]
  rw [hassoc] at hcyc
  have h2 : T.tr (x * x * x * x) + T.tr (x * x * x * x) =
      T.tr (x * x * x * x) + -T.tr (x * x * x * x) :=
    congrArg (T.tr (x * x * x * x) + ·) hcyc
  rw [h2, add_neg_cancel]

/-! ## Section 2: Part 1 — Maurer–Cartan Equations and Cocycle Transformation Law -/

private lemma g_inv {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A) (α β : Idx) :
    @HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) (G.g α β) (G.g β α) =
      @OfNat.ofNat _ 1 A.instRing.toOne.toOfNat1 := by
  rw [G.g_cocycle α β α, G.g_diag α]

private lemma theta_homog {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A)
    (α β : Idx) : A.IsHomog 1 (theta G α β) :=
  A.homog_mul (A.d_homog (G.g_homog α β)) (G.g_homog β α)

private lemma omega_homog {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A)
    (α β : Idx) : A.IsHomog 1 (omega G α β) :=
  A.homog_mul (G.g_homog β α) (A.d_homog (G.g_homog α β))

private lemma d_g_inv {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A) (α β : Idx) :
    let := A.instRing
    A.d (G.g β α) = -(G.g β α * A.d (G.g α β) * G.g β α) := by
  let := A.instRing
  have h0 : A.d (G.g β α * G.g α β) = 0 := by
    rw [g_inv G β α, d_one_A]
  have hleib : A.d (G.g β α * G.g α β) = A.d (G.g β α) * G.g α β + G.g β α * A.d (G.g α β) := by
    have h := A.d_mul (y := G.g α β) (G.g_homog β α)
    unfold altSign at h
    simp only [Nat.zero_mod, ↓reduceIte] at h
    exact h
  rw [hleib] at h0
  have h1 : A.d (G.g β α) * G.g α β = -(G.g β α * A.d (G.g α β)) :=
    eq_neg_of_add_eq_zero_left h0
  have h2 := congrArg (· * G.g β α) h1
  rw [mul_assoc, g_inv G α β, mul_one, neg_mul] at h2
  exact h2

private lemma d_theta {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A) (α β : Idx) :
    let := A.instRing
    A.d (theta G α β) = theta G α β * theta G α β := by
  let := A.instRing
  unfold theta
  have h := A.d_mul (y := G.g β α) (A.d_homog (G.g_homog α β))
  unfold altSign at h
  simp only [Nat.zero_add, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte] at h
  rw [h, A.d_d, zero_mul, zero_add, d_g_inv G α β, mul_neg, neg_neg]
  simp only [mul_assoc]

private lemma d_omega {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A) (α β : Idx) :
    let := A.instRing
    A.d (omega G α β) = -(omega G α β * omega G α β) := by
  let := A.instRing
  unfold omega
  have h := A.d_mul (y := A.d (G.g α β)) (G.g_homog β α)
  unfold altSign at h
  simp only [Nat.zero_mod, ↓reduceIte] at h
  rw [h, A.d_d, mul_zero, add_zero, d_g_inv G α β, neg_mul]
  simp only [mul_assoc]

private lemma theta_cocycle {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A)
    (α β γ : Idx) :
    let := A.instRing
    theta G α γ = theta G α β + G.g α β * theta G β γ * G.g β α := by
  let := A.instRing
  unfold theta
  rw [← G.g_cocycle α β γ, ← G.g_cocycle γ β α]
  have h := A.d_mul (y := G.g β γ) (G.g_homog α β)
  unfold altSign at h
  simp only [Nat.zero_mod, ↓reduceIte] at h
  rw [h, add_mul]
  congr 1
  · rw [mul_assoc (A.d (G.g α β)), ← mul_assoc (G.g β γ), g_inv G β γ, one_mul]
  · simp only [mul_assoc]

private lemma tr_omega_eq_tr_theta {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β : Idx) :
    T.tr (omega G α β) = T.tr (theta G α β) := by
  let := A.instRing
  have heq : omega G α β = G.g β α * theta G α β * G.g α β := by
    unfold omega theta
    rw [mul_assoc, mul_assoc, g_inv G β α, mul_one]
  rw [heq]
  exact tr_conj T (G.g_homog β α) (G.g_homog α β) (theta_homog G α β) (g_inv G α β)

private theorem part1_maurer_cartan
    (Idx : Type) (A : DiffGradedAlg) (Ω : ScalarDGA)
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) :
    let := A.instRing
    A.d (theta G α β) = theta G α β * theta G α β ∧
    A.d (omega G α β) = -(omega G α β * omega G α β) ∧
    theta G α γ = theta G α β + G.g α β * theta G β γ * G.g β α ∧
    T.tr (omega G α β) = T.tr (theta G α β) :=
  ⟨d_theta G α β, d_omega G α β, theta_cocycle G α β γ, tr_omega_eq_tr_theta T G α β⟩

/-! ## Section 3: Part 2 — First Chern Class `c₁` -/

private lemma cech1_c11 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) :
    cech1 Ω (c11 T G) α β γ = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := A.instRing
  let := Ω.instRing
  unfold cech1 c11
  change T.tr (theta G β γ) - T.tr (theta G α γ) + T.tr (theta G α β) = 0
  rw [theta_cocycle G α β γ, T.tr_add,
    tr_conj T (G.g_homog α β) (G.g_homog β α) (theta_homog G β γ) (g_inv G β α)]
  abel

private lemma d_c11 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β : Idx) :
    Ω.d (c11 T G α β) = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  unfold c11
  rw [← T.tr_d, d_theta G α β]
  exact tr_sq_zero T (theta_homog G α β)

private theorem part2_first_chern
    (Idx : Type) (A : DiffGradedAlg) (Ω : ScalarDGA)
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) :
    let := Ω.instRing
    cech1 Ω (c11 T G) α β γ = 0 ∧ Ω.d (c11 T G α β) = 0 :=
  ⟨cech1_c11 T G α β γ, d_c11 T G α β⟩

/-! ## Section 4: Part 3 — Second Chern Character `(c_{2,2}, -c_{1,3}, 0)` -/

private lemma c22_eq_tr_theta_theta {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) :
    let := A.instRing
    c22 T G α β γ = T.tr (theta G α β * theta G α γ) := by
  let := A.instRing
  let := Ω.instRing
  unfold c22
  change T.tr (theta G α β * (theta G α γ - theta G α β)) = T.tr (theta G α β * theta G α γ)
  rw [mul_sub, tr_sub, tr_sq_zero T (theta_homog G α β), sub_zero]

private lemma c22_eq_tr_omega_theta {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) :
    let := A.instRing
    c22 T G α β γ = T.tr (omega G α β * theta G β γ) := by
  let := A.instRing
  unfold c22
  have hdiff : theta G α γ - theta G α β = G.g α β * theta G β γ * G.g β α := by
    rw [theta_cocycle G α β γ, add_sub_cancel_left]
  rw [hdiff]
  have hmul : theta G α β * (G.g α β * theta G β γ * G.g β α) =
      G.g α β * (omega G α β * theta G β γ) * G.g β α := by
    unfold theta omega
    simp only [mul_assoc]
    rw [← mul_assoc (G.g β α) (G.g α β), g_inv G β α, one_mul,
      ← mul_assoc (G.g α β) (G.g β α), g_inv G α β, one_mul]
  rw [hmul]
  exact tr_conj T (G.g_homog α β) (G.g_homog β α)
    (A.homog_mul (omega_homog G α β) (theta_homog G β γ)) (g_inv G β α)

private lemma cech2_c22 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ δ : Idx) :
    cech2 Ω (c22 T G) α β γ δ = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := A.instRing
  let := Ω.instRing
  unfold cech2
  change c22 T G β γ δ - c22 T G α γ δ + c22 T G α β δ - c22 T G α β γ = 0
  rw [c22_eq_tr_theta_theta T G β γ δ, c22_eq_tr_theta_theta T G α γ δ,
    c22_eq_tr_theta_theta T G α β δ, c22_eq_tr_theta_theta T G α β γ]
  have hconj : T.tr (theta G β γ * theta G β δ) =
      T.tr ((theta G α γ - theta G α β) * (theta G α δ - theta G α β)) := by
    have h1 : theta G α γ - theta G α β = G.g α β * theta G β γ * G.g β α := by
      rw [theta_cocycle G α β γ, add_sub_cancel_left]
    have h2 : theta G α δ - theta G α β = G.g α β * theta G β δ * G.g β α := by
      rw [theta_cocycle G α β δ, add_sub_cancel_left]
    rw [h1, h2]
    have hm : (G.g α β * theta G β γ * G.g β α) * (G.g α β * theta G β δ * G.g β α) =
        G.g α β * (theta G β γ * theta G β δ) * G.g β α := by
      simp only [mul_assoc]
      rw [← mul_assoc (G.g β α) (G.g α β), g_inv G β α, one_mul]
    rw [hm]
    exact (tr_conj T (G.g_homog α β) (G.g_homog β α)
      (A.homog_mul (theta_homog G β γ) (theta_homog G β δ)) (g_inv G β α)).symm
  rw [hconj, sub_mul, mul_sub, mul_sub, tr_sub, tr_sub, tr_sub,
    tr_sq_zero T (theta_homog G α β), sub_zero,
    tr_antisymm1 T (theta_homog G α γ) (theta_homog G α β)]
  generalize T.tr (theta G α γ * theta G α δ) = X
  generalize T.tr (theta G α β * theta G α γ) = Y
  generalize T.tr (theta G α β * theta G α δ) = Z
  rw [sub_neg_eq_add]
  abel

private lemma d_c22_eq_cech1_c13 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) :
    Ω.d (c22 T G α β γ) = cech1 Ω (c13 T G) α β γ := by
  let := A.instRing
  let := Ω.instRing
  have hA : A.IsHomog 1 (theta G α β) := theta_homog G α β
  have hB : A.IsHomog 1 (theta G α γ) := theta_homog G α γ
  -- Compute LHS: d(tr(A * B)) = tr(A² B) - tr(A B²)
  have hlhs : Ω.d (c22 T G α β γ) =
      T.tr (theta G α β * theta G α β * theta G α γ) -
      T.tr (theta G α β * theta G α γ * theta G α γ) := by
    rw [c22_eq_tr_theta_theta T G α β γ, ← T.tr_d]
    have hleib := A.d_mul (y := theta G α γ) hA
    unfold altSign at hleib
    simp only [Nat.one_mod, Nat.one_ne_zero, ↓reduceIte] at hleib
    rw [hleib, d_theta G α β, d_theta G α γ, T.tr_add, tr_neg, ← sub_eq_add_neg, ← mul_assoc]
  -- Expand tr(θ_{βγ}³) = tr((B - A)³)
  have hcube : T.tr (theta G β γ * theta G β γ * theta G β γ) =
      T.tr (theta G α γ * theta G α γ * theta G α γ) -
      T.tr (theta G α β * theta G α β * theta G α β) +
      (T.tr (theta G α β * theta G α β * theta G α γ) -
        T.tr (theta G α β * theta G α γ * theta G α γ)) +
      (T.tr (theta G α β * theta G α β * theta G α γ) -
        T.tr (theta G α β * theta G α γ * theta G α γ)) +
      (T.tr (theta G α β * theta G α β * theta G α γ) -
        T.tr (theta G α β * theta G α γ * theta G α γ)) := by
    have hconj : T.tr (theta G β γ * theta G β γ * theta G β γ) =
        T.tr ((theta G α γ - theta G α β) * (theta G α γ - theta G α β) *
          (theta G α γ - theta G α β)) := by
      have hdiff : theta G α γ - theta G α β = G.g α β * theta G β γ * G.g β α := by
        rw [theta_cocycle G α β γ, add_sub_cancel_left]
      rw [hdiff]
      have hm : (G.g α β * theta G β γ * G.g β α) * (G.g α β * theta G β γ * G.g β α) *
          (G.g α β * theta G β γ * G.g β α) =
          G.g α β * (theta G β γ * theta G β γ * theta G β γ) * G.g β α := by
        simp only [mul_assoc]
        rw [← mul_assoc (G.g β α) (G.g α β), g_inv G β α, one_mul,
          ← mul_assoc (G.g β α) (G.g α β), g_inv G β α, one_mul]
      rw [hm]
      exact (tr_conj T (G.g_homog α β) (G.g_homog β α)
        (A.homog_mul (A.homog_mul (theta_homog G β γ) (theta_homog G β γ)) (theta_homog G β γ))
        (g_inv G β α)).symm
    rw [hconj]
    have hBBA : T.tr (theta G α γ * theta G α γ * theta G α β) =
        T.tr (theta G α β * theta G α γ * theta G α γ) := by
      rw [tr_triple_cyclic T hB hB hA, tr_triple_cyclic T hB hA hB]
    have hBAB : T.tr (theta G α γ * theta G α β * theta G α γ) =
        T.tr (theta G α β * theta G α γ * theta G α γ) :=
      tr_triple_cyclic T hB hA hB
    have hBAA : T.tr (theta G α γ * theta G α β * theta G α β) =
        T.tr (theta G α β * theta G α β * theta G α γ) :=
      tr_triple_cyclic T hB hA hA
    have hABA : T.tr (theta G α β * theta G α γ * theta G α β) =
        T.tr (theta G α β * theta G α β * theta G α γ) := by
      rw [tr_triple_cyclic T hA hB hA, tr_triple_cyclic T hB hA hA]
    simp only [sub_mul, mul_sub, tr_sub, hBBA, hBAB, hBAA, hABA]
    generalize T.tr (theta G α γ * theta G α γ * theta G α γ) = B3
    generalize T.tr (theta G α β * theta G α β * theta G α β) = A3
    generalize T.tr (theta G α β * theta G α β * theta G α γ) = A2B
    generalize T.tr (theta G α β * theta G α γ * theta G α γ) = AB2
    abel
  -- Combine into δ(c13)
  rw [hlhs]
  unfold cech1 c13
  change T.tr (theta G α β * theta G α β * theta G α γ) -
      T.tr (theta G α β * theta G α γ * theta G α γ) =
    Ω.smul Ω.inv3 (T.tr (theta G β γ * theta G β γ * theta G β γ)) -
      Ω.smul Ω.inv3 (T.tr (theta G α γ * theta G α γ * theta G α γ)) +
      Ω.smul Ω.inv3 (T.tr (theta G α β * theta G α β * theta G α β))
  rw [← smul_sub_O, ← Ω.smul_add, hcube]
  have hsimp :
      T.tr (theta G α γ * theta G α γ * theta G α γ) -
        T.tr (theta G α β * theta G α β * theta G α β) +
        (T.tr (theta G α β * theta G α β * theta G α γ) -
          T.tr (theta G α β * theta G α γ * theta G α γ)) +
        (T.tr (theta G α β * theta G α β * theta G α γ) -
          T.tr (theta G α β * theta G α γ * theta G α γ)) +
        (T.tr (theta G α β * theta G α β * theta G α γ) -
          T.tr (theta G α β * theta G α γ * theta G α γ)) -
        T.tr (theta G α γ * theta G α γ * theta G α γ) +
        T.tr (theta G α β * theta G α β * theta G α β) =
      (T.tr (theta G α β * theta G α β * theta G α γ) -
          T.tr (theta G α β * theta G α γ * theta G α γ)) +
        (T.tr (theta G α β * theta G α β * theta G α γ) -
          T.tr (theta G α β * theta G α γ * theta G α γ)) +
        (T.tr (theta G α β * theta G α β * theta G α γ) -
          T.tr (theta G α β * theta G α γ * theta G α γ)) := by
    generalize T.tr (theta G α γ * theta G α γ * theta G α γ) = B3
    generalize T.tr (theta G α β * theta G α β * theta G α β) = A3
    generalize T.tr (theta G α β * theta G α β * theta G α γ) = A2B
    generalize T.tr (theta G α β * theta G α γ * theta G α γ) = AB2
    abel
  rw [hsimp, three_smul_cancel]

private lemma d_c13_zero {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β : Idx) :
    Ω.d (c13 T G α β) = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := A.instRing
  let := Ω.instRing
  unfold c13
  rw [Ω.d_smul, ← T.tr_d]
  have hA : A.IsHomog 1 (theta G α β) := theta_homog G α β
  have hd2 : A.d (theta G α β * theta G α β) = 0 := by
    have h := A.d_mul (y := theta G α β) hA
    unfold altSign at h
    simp only [Nat.one_mod, Nat.one_ne_zero, ↓reduceIte] at h
    rw [h, d_theta G α β, mul_assoc, add_neg_cancel]
  have hd3 : A.d (theta G α β * theta G α β * theta G α β) =
      theta G α β * theta G α β * theta G α β * theta G α β := by
    have h := A.d_mul (y := theta G α β) (A.homog_mul hA hA)
    unfold altSign at h
    simp only [Nat.mod_self, ↓reduceIte] at h
    rw [h, hd2, zero_mul, zero_add, d_theta G α β, ← mul_assoc]
  rw [hd3, tr_four_zero T hA, smul_zero_O]

private theorem part3_second_chern_char
    (Idx : Type) (A : DiffGradedAlg) (Ω : ScalarDGA)
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ δ : Idx) :
    let := A.instRing
    let := Ω.instRing
    c22 T G α β γ = T.tr (theta G α β * theta G α γ) ∧
    c22 T G α β γ = T.tr (omega G α β * theta G β γ) ∧
    cech2 Ω (c22 T G) α β γ δ = 0 ∧
    Ω.d (c22 T G α β γ) = cech1 Ω (c13 T G) α β γ ∧
    Ω.d (c13 T G α β) = 0 :=
  ⟨c22_eq_tr_theta_theta T G α β γ,
   c22_eq_tr_omega_theta T G α β γ,
   cech2_c22 T G α β γ δ,
   d_c22_eq_cech1_c13 T G α β γ,
   d_c13_zero T G α β⟩

/-! ## Section 5: Part 4 — Second Chern Class `c₂ = (c₁² - 2 ch₂)/2` -/

private lemma cech2_c11_cup {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ δ : Idx) :
    let := Ω.instRing
    cech2 Ω (fun a b c => c11 T G a b * c11 T G b c) α β γ δ = 0 := by
  let := Ω.instRing
  unfold cech2
  have hac : c11 T G α γ = c11 T G α β + c11 T G β γ := by
    have h := cech1_c11 T G α β γ
    unfold cech1 at h
    change c11 T G β γ - c11 T G α γ + c11 T G α β = 0 at h
    have h2 : c11 T G α β + c11 T G β γ - c11 T G α γ = 0 := by
      rw [← h]; abel
    exact (sub_eq_zero.mp h2).symm
  have hbd : c11 T G β δ = c11 T G β γ + c11 T G γ δ := by
    have h := cech1_c11 T G β γ δ
    unfold cech1 at h
    change c11 T G γ δ - c11 T G β δ + c11 T G β γ = 0 at h
    have h2 : c11 T G β γ + c11 T G γ δ - c11 T G β δ = 0 := by
      rw [← h]; abel
    exact (sub_eq_zero.mp h2).symm
  change c11 T G β γ * c11 T G γ δ - c11 T G α γ * c11 T G γ δ +
      c11 T G α β * c11 T G β δ - c11 T G α β * c11 T G β γ = 0
  rw [hac, hbd, add_mul, mul_add]
  abel

private lemma d_c11_cup {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) :
    let := Ω.instRing
    Ω.d (c11 T G α β * c11 T G β γ) = 0 := by
  let := Ω.instRing
  have h1 : Ω.IsHomog 1 (c11 T G α β) := T.tr_homog (theta_homog G α β)
  have h := Ω.d_mul (y := c11 T G β γ) h1
  unfold altSign at h
  simp only [Nat.one_mod, Nat.one_ne_zero, ↓reduceIte] at h
  dsimp only
  rw [h, d_c11 T G α β, d_c11 T G β γ, zero_mul, mul_zero, neg_zero, add_zero]

private theorem part4_second_chern_class
    (Idx : Type) (A : DiffGradedAlg) (Ω : ScalarDGA)
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) :
    ∃ β : HodgeF2Cocycle4 Idx Ω, β.b22 = c2_22 T G ∧ β.b13 = c2_13 T G := by
  let := A.instRing
  let := Ω.instRing
  refine ⟨{
    b22 := c2_22 T G
    b13 := c2_13 T G
    b22_homog := fun α β γ => by
      unfold c2_22
      have h1 : Ω.IsHomog 2 (c11 T G α β * c11 T G β γ) :=
        Ω.homog_mul (T.tr_homog (theta_homog G α β)) (T.tr_homog (theta_homog G β γ))
      have h2 : Ω.IsHomog 2 (c22 T G α β γ) := by
        unfold c22
        change Ω.IsHomog 2 (T.tr (theta G α β * (theta G α γ - theta G α β)))
        rw [sub_eq_add_neg]
        exact T.tr_homog (A.homog_mul (theta_homog G α β)
          (A.homog_add (theta_homog G α γ) (A.homog_neg (theta_homog G α β))))
      change Ω.IsHomog 2 (Ω.smul Ω.inv2 (c11 T G α β * c11 T G β γ - c22 T G α β γ))
      rw [sub_eq_add_neg]
      exact Ω.smul_homog Ω.inv2 (Ω.homog_add h1 (Ω.homog_neg h2))
    b13_homog := fun α β => by
      unfold c2_13 c13
      have h3 : Ω.IsHomog 3 (T.tr (theta G α β * theta G α β * theta G α β)) :=
        T.tr_homog (A.homog_mul (A.homog_mul (theta_homog G α β) (theta_homog G α β))
          (theta_homog G α β))
      exact Ω.homog_neg (Ω.smul_homog Ω.inv2 (Ω.smul_homog Ω.inv3 h3))
    cech_b22 := fun α β γ δ => by
      unfold cech2 c2_22
      change Ω.smul Ω.inv2 (c11 T G β γ * c11 T G γ δ - c22 T G β γ δ) -
          Ω.smul Ω.inv2 (c11 T G α γ * c11 T G γ δ - c22 T G α γ δ) +
          Ω.smul Ω.inv2 (c11 T G α β * c11 T G β δ - c22 T G α β δ) -
          Ω.smul Ω.inv2 (c11 T G α β * c11 T G β γ - c22 T G α β γ) = 0
      rw [← smul_sub_O, ← Ω.smul_add, ← smul_sub_O]
      have hcomb :
          (c11 T G β γ * c11 T G γ δ - c22 T G β γ δ) -
            (c11 T G α γ * c11 T G γ δ - c22 T G α γ δ) +
            (c11 T G α β * c11 T G β δ - c22 T G α β δ) -
            (c11 T G α β * c11 T G β γ - c22 T G α β γ) =
          cech2 Ω (fun a b c => c11 T G a b * c11 T G b c) α β γ δ -
            cech2 Ω (c22 T G) α β γ δ := by
        unfold cech2
        abel
      rw [hcomb, cech2_c11_cup T G α β γ δ, cech2_c22 T G α β γ δ, sub_self, smul_zero_O]
    d_b22_eq := fun α β γ => by
      unfold c2_22 cech1 c2_13
      change Ω.d (Ω.smul Ω.inv2 (c11 T G α β * c11 T G β γ - c22 T G α β γ)) =
        -(Ω.smul Ω.inv2 (c13 T G β γ)) - -(Ω.smul Ω.inv2 (c13 T G α γ)) +
          -(Ω.smul Ω.inv2 (c13 T G α β))
      rw [Ω.d_smul, d_sub_O, d_c11_cup T G α β γ, zero_sub,
        d_c22_eq_cech1_c13 T G α β γ]
      unfold cech1
      rw [smul_neg_O, Ω.smul_add, smul_sub_O]
      abel
    d_b13_zero := fun α β => by
      unfold c2_13
      change Ω.d (-(Ω.smul Ω.inv2 (c13 T G α β))) = 0
      rw [d_neg_O, Ω.d_smul, d_c13_zero T G α β, smul_zero_O, neg_zero]
  }, rfl, rfl⟩

/-! ## Section 6: Part 5 — Canonical Truncation `ℤ(4)_D → ℤ(2)_D` -/

private theorem part5_truncation_cohom
    (Idx : Type) (Ω : ScalarDGA) (C₁ C₂ : Deligne4Cocycle4 Idx Ω)
    (h : Deligne4Cohomologous4 C₁ C₂) :
    Deligne4Cohomologous2 (trunc42 C₁) (trunc42 C₂) := by
  rcases h with ⟨w30, η20, η11, _, hw, hdw, hη20, hη11, _, hz, ha30, ha21, _, _⟩
  exact ⟨w30, η20, η11, hw, hdw, hη20, hη11, hz, ha30, ha21⟩

/-! ## Section 7: Čech `δ² = 0`, Linearity, and Parts 6 & 7 (Deligne Descent & Independence) -/

private lemma homog_cech1 {Idx : Type} (Ω : ScalarDGA) {k : Nat}
    (f : Idx → Idx → Ω.Carrier) (hf : ∀ α β, Ω.IsHomog k (f α β)) (α β γ : Idx) :
    Ω.IsHomog k (cech1 Ω f α β γ) := by
  let := Ω.instRing
  unfold cech1
  change Ω.IsHomog k (f β γ - f α γ + f α β)
  rw [sub_eq_add_neg]
  exact Ω.homog_add (Ω.homog_add (hf β γ) (Ω.homog_neg (hf α γ))) (hf α β)

private lemma homog_cech2 {Idx : Type} (Ω : ScalarDGA) {k : Nat}
    (f : Idx → Idx → Idx → Ω.Carrier) (hf : ∀ α β γ, Ω.IsHomog k (f α β γ))
    (α β γ δ : Idx) : Ω.IsHomog k (cech2 Ω f α β γ δ) := by
  let := Ω.instRing
  unfold cech2
  change Ω.IsHomog k (f β γ δ - f α γ δ + f α β δ - f α β γ)
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact Ω.homog_add
    (Ω.homog_add (Ω.homog_add (hf β γ δ) (Ω.homog_neg (hf α γ δ))) (hf α β δ))
    (Ω.homog_neg (hf α β γ))

private lemma homog_cech3 {Idx : Type} (Ω : ScalarDGA) {k : Nat}
    (f : Idx → Idx → Idx → Idx → Ω.Carrier) (hf : ∀ α β γ δ, Ω.IsHomog k (f α β γ δ))
    (α β γ δ ε : Idx) : Ω.IsHomog k (cech3 Ω f α β γ δ ε) := by
  let := Ω.instRing
  unfold cech3
  change Ω.IsHomog k (f β γ δ ε - f α γ δ ε + f α β δ ε - f α β γ ε + f α β γ δ)
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact Ω.homog_add
    (Ω.homog_add
      (Ω.homog_add (Ω.homog_add (hf β γ δ ε) (Ω.homog_neg (hf α γ δ ε))) (hf α β δ ε))
      (Ω.homog_neg (hf α β γ ε)))
    (hf α β γ δ)

private lemma d_cech1 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Ω.Carrier) (α β γ : Idx) :
    Ω.d (cech1 Ω f α β γ) = cech1 Ω (fun a b => Ω.d (f a b)) α β γ := by
  let := Ω.instRing
  unfold cech1
  rw [Ω.d_add, d_sub_O]

private lemma d_cech2 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ : Idx) :
    Ω.d (cech2 Ω f α β γ δ) = cech2 Ω (fun a b c => Ω.d (f a b c)) α β γ δ := by
  let := Ω.instRing
  unfold cech2
  rw [d_sub_O, Ω.d_add, d_sub_O]

private lemma d_cech3 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ ε : Idx) :
    Ω.d (cech3 Ω f α β γ δ ε) = cech3 Ω (fun a b c d => Ω.d (f a b c d)) α β γ δ ε := by
  let := Ω.instRing
  unfold cech3
  rw [Ω.d_add, d_sub_O, Ω.d_add, d_sub_O]

private lemma cech2_cech1 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Ω.Carrier)
    (α β γ δ : Idx) :
    cech2 Ω (cech1 Ω f) α β γ δ = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := Ω.instRing
  change cech2 Ω (cech1 Ω f) α β γ δ = 0
  unfold cech2 cech1
  abel

private lemma cech3_cech2 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ ε : Idx) :
    cech3 Ω (cech2 Ω f) α β γ δ ε = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := Ω.instRing
  change cech3 Ω (cech2 Ω f) α β γ δ ε = 0
  unfold cech3 cech2
  abel

private lemma cech4_cech3 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ ε ζ : Idx) :
    cech4 Ω (cech3 Ω f) α β γ δ ε ζ = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 := by
  let := Ω.instRing
  change cech4 Ω (cech3 Ω f) α β γ δ ε ζ = 0
  unfold cech4 cech3
  abel

private lemma cech1_sub {Idx : Type} (Ω : ScalarDGA) (f g : Idx → Idx → Ω.Carrier) (α β γ : Idx) :
    let := Ω.instRing
    cech1 Ω (fun a b => f a b - g a b) α β γ = cech1 Ω f α β γ - cech1 Ω g α β γ := by
  let := Ω.instRing
  unfold cech1
  dsimp only
  abel

private lemma cech3_sub {Idx : Type} (Ω : ScalarDGA) (f g : Idx → Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ ε : Idx) :
    let := Ω.instRing
    cech3 Ω (fun a b c d => f a b c d - g a b c d) α β γ δ ε =
      cech3 Ω f α β γ δ ε - cech3 Ω g α β γ δ ε := by
  let := Ω.instRing
  unfold cech3
  dsimp only
  abel

private theorem part6_deligne_descent
    (Idx : Type) (Ω : ScalarDGA) (hP : HasPoincareLemma Ω) (β : HodgeF2Cocycle4 Idx Ω) :
    Nonempty (DeligneCone4Cocycle2 β) := by
  let := Ω.instRing
  -- Step 1: pick a12(α, β') with d(a12) = -b13
  have ha12_ex : ∀ α β', ∃ y : Ω.Carrier, Ω.IsHomog 2 y ∧ Ω.d y = -(β.b13 α β') := by
    intro α β'
    apply hP 2 (-(β.b13 α β')) (Ω.homog_neg (β.b13_homog α β'))
    rw [d_neg_O, β.d_b13_zero, neg_zero]
  let a12 : Idx → Idx → Ω.Carrier := fun α β' => Classical.choose (ha12_ex α β')
  have ha12_homog : ∀ α β', Ω.IsHomog 2 (a12 α β') :=
    fun α β' => (Classical.choose_spec (ha12_ex α β')).1
  have ha12_d : ∀ α β', Ω.d (a12 α β') = -(β.b13 α β') :=
    fun α β' => (Classical.choose_spec (ha12_ex α β')).2
  -- Step 2: b22 + δ(a12) is d-closed; pick a21(α, β', γ) with d(a21) = b22 + δ(a12)
  have ha21_ex : ∀ α β' γ,
      ∃ y : Ω.Carrier, Ω.IsHomog 1 y ∧ Ω.d y = β.b22 α β' γ + cech1 Ω a12 α β' γ := by
    intro α β' γ
    apply hP 1 (β.b22 α β' γ + cech1 Ω a12 α β' γ)
      (Ω.homog_add (β.b22_homog α β' γ) (homog_cech1 Ω a12 ha12_homog α β' γ))
    rw [Ω.d_add, β.d_b22_eq, d_cech1]
    have hneg : cech1 Ω (fun a b => Ω.d (a12 a b)) α β' γ = -(cech1 Ω β.b13 α β' γ) := by
      unfold cech1
      dsimp only
      rw [ha12_d, ha12_d, ha12_d]
      abel
    rw [hneg, add_neg_cancel]
  let a21 : Idx → Idx → Idx → Ω.Carrier := fun α β' γ => Classical.choose (ha21_ex α β' γ)
  have ha21_homog : ∀ α β' γ, Ω.IsHomog 1 (a21 α β' γ) :=
    fun α β' γ => (Classical.choose_spec (ha21_ex α β' γ)).1
  have ha21_d : ∀ α β' γ, Ω.d (a21 α β' γ) = β.b22 α β' γ + cech1 Ω a12 α β' γ :=
    fun α β' γ => (Classical.choose_spec (ha21_ex α β' γ)).2
  -- Step 3: δ(a21) is d-closed; pick a30(α, β', γ, δ) with d(a30) = δ(a21)
  have ha30_ex : ∀ α β' γ δ,
      ∃ y : Ω.Carrier, Ω.IsHomog 0 y ∧ Ω.d y = cech2 Ω a21 α β' γ δ := by
    intro α β' γ δ
    apply hP 0 (cech2 Ω a21 α β' γ δ) (homog_cech2 Ω a21 ha21_homog α β' γ δ)
    rw [d_cech2]
    have hsplit : cech2 Ω (fun a b c => Ω.d (a21 a b c)) α β' γ δ =
        cech2 Ω β.b22 α β' γ δ + cech2 Ω (cech1 Ω a12) α β' γ δ := by
      unfold cech2
      dsimp only
      rw [ha21_d, ha21_d, ha21_d, ha21_d]
      abel
    rw [hsplit, β.cech_b22, cech2_cech1, add_zero]
  let a30 : Idx → Idx → Idx → Idx → Ω.Carrier :=
    fun α β' γ δ => Classical.choose (ha30_ex α β' γ δ)
  have ha30_homog : ∀ α β' γ δ, Ω.IsHomog 0 (a30 α β' γ δ) :=
    fun α β' γ δ => (Classical.choose_spec (ha30_ex α β' γ δ)).1
  have ha30_d : ∀ α β' γ δ, Ω.d (a30 α β' γ δ) = cech2 Ω a21 α β' γ δ :=
    fun α β' γ δ => (Classical.choose_spec (ha30_ex α β' γ δ)).2
  -- Step 4: z40 := δ(a30) is locally constant (d z40 = 0) and Čech-closed (δ z40 = 0)
  let z40 : Idx → Idx → Idx → Idx → Idx → Ω.Carrier := cech3 Ω a30
  refine ⟨{
    z40 := z40
    a30 := a30
    a21 := a21
    a12 := a12
    z40_homog := fun α β' γ δ ε => homog_cech3 Ω a30 ha30_homog α β' γ δ ε
    a30_homog := ha30_homog
    a21_homog := ha21_homog
    a12_homog := ha12_homog
    z40_const := fun α β' γ δ ε => by
      change Ω.d (cech3 Ω a30 α β' γ δ ε) = 0
      rw [d_cech3]
      have hcongr : cech3 Ω (fun a b c d => Ω.d (a30 a b c d)) α β' γ δ ε =
          cech3 Ω (cech2 Ω a21) α β' γ δ ε := by
        unfold cech3
        dsimp only
        rw [ha30_d, ha30_d, ha30_d, ha30_d, ha30_d]
      rw [hcongr, cech3_cech2]
    cech_z40 := fun α β' γ δ ε ζ => cech4_cech3 Ω a30 α β' γ δ ε ζ
    cech_a30 := fun _ _ _ _ _ => rfl
    cech_a21 := fun α β' γ δ => (ha30_d α β' γ δ).symm
    d_a21 := ha21_d
    d_a12 := ha12_d
  }⟩

private theorem part7_primitive_independence
    (Idx : Type) (Ω : ScalarDGA) (hP : HasPoincareLemma Ω)
    (β : HodgeF2Cocycle4 Idx Ω) (K₁ K₂ : DeligneCone4Cocycle2 β) :
    Deligne4Cohomologous2 (coneToDeligne2 K₁) (coneToDeligne2 K₂) := by
  let := Ω.instRing
  -- Step 1: K₁.a12 - K₂.a12 is d-closed; pick η11 with d(η11) = K₁.a12 - K₂.a12
  have hη11_ex : ∀ α β', ∃ y : Ω.Carrier, Ω.IsHomog 1 y ∧ Ω.d y = K₁.a12 α β' - K₂.a12 α β' := by
    intro α β'
    apply hP 1 (K₁.a12 α β' - K₂.a12 α β')
      (by rw [sub_eq_add_neg]; exact Ω.homog_add (K₁.a12_homog α β') (Ω.homog_neg (K₂.a12_homog α β')))
    rw [d_sub_O, K₁.d_a12, K₂.d_a12, sub_self]
  let η11 : Idx → Idx → Ω.Carrier := fun α β' => Classical.choose (hη11_ex α β')
  have hη11_homog : ∀ α β', Ω.IsHomog 1 (η11 α β') :=
    fun α β' => (Classical.choose_spec (hη11_ex α β')).1
  have hη11_d : ∀ α β', Ω.d (η11 α β') = K₁.a12 α β' - K₂.a12 α β' :=
    fun α β' => (Classical.choose_spec (hη11_ex α β')).2
  -- Step 2: (K₂.a21 - K₁.a21) + δ(η11) is d-closed; pick η20 with d(η20) = (K₂.a21 - K₁.a21) + δ(η11)
  have hη20_ex : ∀ α β' γ,
      ∃ y : Ω.Carrier, Ω.IsHomog 0 y ∧
        Ω.d y = (K₂.a21 α β' γ - K₁.a21 α β' γ) + cech1 Ω η11 α β' γ := by
    intro α β' γ
    apply hP 0 ((K₂.a21 α β' γ - K₁.a21 α β' γ) + cech1 Ω η11 α β' γ)
      (Ω.homog_add
        (by rw [sub_eq_add_neg]; exact Ω.homog_add (K₂.a21_homog α β' γ) (Ω.homog_neg (K₁.a21_homog α β' γ)))
        (homog_cech1 Ω η11 hη11_homog α β' γ))
    rw [Ω.d_add, d_sub_O, K₂.d_a21, K₁.d_a21, d_cech1]
    have hcongr : cech1 Ω (fun a b => Ω.d (η11 a b)) α β' γ =
        cech1 Ω K₁.a12 α β' γ - cech1 Ω K₂.a12 α β' γ := by
      rw [← cech1_sub]
      unfold cech1
      dsimp only
      rw [hη11_d, hη11_d, hη11_d]
    rw [hcongr]
    change (β.b22 α β' γ + cech1 Ω K₂.a12 α β' γ) - (β.b22 α β' γ + cech1 Ω K₁.a12 α β' γ) +
      (cech1 Ω K₁.a12 α β' γ - cech1 Ω K₂.a12 α β' γ) = 0
    abel
  let η20 : Idx → Idx → Idx → Ω.Carrier := fun α β' γ => Classical.choose (hη20_ex α β' γ)
  have hη20_homog : ∀ α β' γ, Ω.IsHomog 0 (η20 α β' γ) :=
    fun α β' γ => (Classical.choose_spec (hη20_ex α β' γ)).1
  have hη20_d : ∀ α β' γ,
      Ω.d (η20 α β' γ) = (K₂.a21 α β' γ - K₁.a21 α β' γ) + cech1 Ω η11 α β' γ :=
    fun α β' γ => (Classical.choose_spec (hη20_ex α β' γ)).2
  -- Step 3: w30 := (K₂.a30 - K₁.a30) - δ(η20) is locally constant and gives the coboundary
  let w30 : Idx → Idx → Idx → Idx → Ω.Carrier :=
    fun α β' γ δ => (K₂.a30 α β' γ δ - K₁.a30 α β' γ δ) - cech2 Ω η20 α β' γ δ
  refine ⟨w30, η20, η11, ?_, ?_, hη20_homog, hη11_homog, ?_, ?_, ?_⟩
  · intro α β' γ δ
    change Ω.IsHomog 0 ((K₂.a30 α β' γ δ - K₁.a30 α β' γ δ) - cech2 Ω η20 α β' γ δ)
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact Ω.homog_add
      (Ω.homog_add (K₂.a30_homog α β' γ δ) (Ω.homog_neg (K₁.a30_homog α β' γ δ)))
      (Ω.homog_neg (homog_cech2 Ω η20 hη20_homog α β' γ δ))
  · intro α β' γ δ
    change Ω.d ((K₂.a30 α β' γ δ - K₁.a30 α β' γ δ) - cech2 Ω η20 α β' γ δ) = 0
    rw [d_sub_O, d_sub_O, ← K₂.cech_a21, ← K₁.cech_a21, d_cech2]
    have hcongr : cech2 Ω (fun a b c => Ω.d (η20 a b c)) α β' γ δ =
        (cech2 Ω K₂.a21 α β' γ δ - cech2 Ω K₁.a21 α β' γ δ) +
          cech2 Ω (cech1 Ω η11) α β' γ δ := by
      unfold cech2
      dsimp only
      rw [hη20_d, hη20_d, hη20_d, hη20_d]
      abel
    rw [hcongr, cech2_cech1, add_zero, sub_self]
  · intro α β' γ δ ε
    change K₂.z40 α β' γ δ ε - K₁.z40 α β' γ δ ε =
      cech3 Ω (fun a b c d => (K₂.a30 a b c d - K₁.a30 a b c d) - cech2 Ω η20 a b c d) α β' γ δ ε
    rw [cech3_sub, cech3_sub, cech3_cech2, sub_zero, K₂.cech_a30, K₁.cech_a30]
  · intro α β' γ δ
    change K₂.a30 α β' γ δ - K₁.a30 α β' γ δ =
      ((K₂.a30 α β' γ δ - K₁.a30 α β' γ δ) - cech2 Ω η20 α β' γ δ) + cech2 Ω η20 α β' γ δ
    rw [sub_add_cancel]
  · intro α β' γ
    change K₂.a21 α β' γ - K₁.a21 α β' γ = Ω.d (η20 α β' γ) - cech1 Ω η11 α β' γ
    rw [hη20_d, add_sub_cancel_right]

end OMA.P_mo_449692

theorem OMA.solution : type_of% @OMA.S_mo_449692.main :=
  ⟨OMA.P_mo_449692.part1_maurer_cartan,
   OMA.P_mo_449692.part2_first_chern,
   OMA.P_mo_449692.part3_second_chern_char,
   OMA.P_mo_449692.part4_second_chern_class,
   OMA.P_mo_449692.part5_truncation_cohom,
   OMA.P_mo_449692.part6_deligne_descent,
   OMA.P_mo_449692.part7_primitive_independence⟩
