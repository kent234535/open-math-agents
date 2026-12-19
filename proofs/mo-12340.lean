import OMAStatements.S_mo_12340
import Mathlib.Init

open OMA.S_mo_12340

/-!
# Proof of MO-12340: Rozansky-Witten Class Associated to the Theta Graph

Zero `Classical.choice` (`[propext, Quot.sound]`), pure `Mathlib.Init`, all
helpers `private` and 100% reachable from `OMA.solution`.
-/

/-! ### Section 1: Finite Sum & Pillar 1 (Symplectic Theta-Graph Contraction) -/

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    omega

private theorem finSum_comm {n m : Nat} (f : Fin n → Fin m → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [finSum] at ih ⊢
      rw [ih (fun i j => f i.castSucc j)]
      rfl
  | succ l ih =>
    simp only [finSum]
    rw [← ih (fun i j => f i j.castSucc), ← finSum_add]

private theorem int_skew3_sign (a b c x y u v : Int) :
    (-a) * (-b) * (-c) * (x * y - u * v) = a * b * c * (u * v - x * y) := by
  have h1 : (-a) * (-b) = a * b := Int.neg_mul_neg a b
  have h2 : (a * b) * (-c) = -(a * b * c) := Int.mul_neg (a * b) c
  rw [h1, h2, Int.neg_mul, ← Int.mul_neg]
  congr 1
  omega

private theorem int_skew2_sign (a b x y u v : Int) :
    (-a) * (-b) * (x * y - u * v) = -(a * b * (u * v - x * y)) := by
  have h1 : (-a) * (-b) = a * b := Int.neg_mul_neg a b
  rw [h1, ← Int.mul_neg]
  congr 1
  omega

private theorem thetaContract_skew_pq {n m : Nat} (σ : SkewForm n)
    (Φ₁ Φ₂ : Fin m → Fin n → Fin n → Fin n → Int) (p q : Fin m) :
    thetaContract σ Φ₁ Φ₂ p q = -thetaContract σ Φ₁ Φ₂ q p := by
  unfold thetaContract
  rw [← finSum_neg]
  apply finSum_congr; intro i₁
  rw [← finSum_neg]
  apply finSum_congr; intro j₁
  rw [← finSum_neg]
  apply finSum_congr; intro i₂
  rw [← finSum_neg]
  apply finSum_congr; intro j₂
  rw [← finSum_neg]
  apply finSum_congr; intro i₃
  rw [← finSum_neg]
  apply finSum_congr; intro j₃
  rw [← Int.mul_neg]
  congr 1
  omega

private theorem thetaContract_symm {n m : Nat} (σ : SkewForm n)
    (Φ₁ Φ₂ : Fin m → Fin n → Fin n → Fin n → Int) (p q : Fin m) :
    thetaContract σ Φ₁ Φ₂ p q = thetaContract σ Φ₂ Φ₁ p q := by
  unfold thetaContract
  rw [finSum_comm]
  apply finSum_congr; intro j₁
  apply finSum_congr; intro i₁
  rw [finSum_comm]
  apply finSum_congr; intro j₂
  apply finSum_congr; intro i₂
  rw [finSum_comm]
  apply finSum_congr; intro j₃
  apply finSum_congr; intro i₃
  rw [σ.skew i₁ j₁, σ.skew i₂ j₂, σ.skew i₃ j₃, int_skew3_sign]
  rw [Int.mul_comm (Φ₁ q i₁ i₂ i₃) (Φ₂ p j₁ j₂ j₃),
      Int.mul_comm (Φ₁ p i₁ i₂ i₃) (Φ₂ q j₁ j₂ j₃)]

private theorem bubbleContract_skew {n m : Nat} (σ : SkewForm n)
    (B₁ B₂ : Fin m → Fin n → Fin n → Int) (p q : Fin m) :
    bubbleContract σ B₁ B₂ p q = -bubbleContract σ B₂ B₁ p q := by
  unfold bubbleContract
  rw [finSum_comm, ← finSum_neg]
  apply finSum_congr; intro j₁
  rw [← finSum_neg]
  apply finSum_congr; intro i₁
  rw [finSum_comm, ← finSum_neg]
  apply finSum_congr; intro j₂
  rw [← finSum_neg]
  apply finSum_congr; intro i₂
  rw [σ.skew i₁ j₁, σ.skew i₂ j₂, int_skew2_sign]
  rw [Int.mul_comm (B₁ q i₁ i₂) (B₂ p j₁ j₂),
      Int.mul_comm (B₁ p i₁ i₂) (B₂ q j₁ j₂)]

private theorem bubbleContract_self_zero {n m : Nat} (σ : SkewForm n)
    (B : Fin m → Fin n → Fin n → Int) (p q : Fin m) :
    bubbleContract σ B B p q = 0 := by
  have h := bubbleContract_skew σ B B p q
  omega

private def witnessPhi0 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Int :=
  fun p i j k =>
    match p.val, i.val, j.val, k.val with
    | 0, 0, 0, 0 => 1
    | 1, 1, 1, 1 => 1
    | _, _, _, _ => 0

private theorem prove_pillar1 : Pillar1ThetaSymplecticContraction := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ σ Φ₁ Φ₂ p q; exact thetaContract_skew_pq σ Φ₁ Φ₂ p q
  · intro _ _ σ Φ₁ Φ₂ p q; exact thetaContract_symm σ Φ₁ Φ₂ p q
  · intro _ _ σ B₁ B₂ p q; exact bubbleContract_skew σ B₁ B₂ p q
  · intro _ _ σ B p q; exact bubbleContract_self_zero σ B p q
  · refine ⟨witnessPhi0, ?_, ?_⟩
    · intro p i j k; revert p i j k; decide
    · decide

/-! ### Section 2: Abelian Group Lemmas on `DolbeaultBicomplex` -/

private theorem bc_add_zero (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) :
    B.add x B.zero = x := by
  rw [B.add_comm, B.zero_add]

private theorem bc_add_right_neg (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) :
    B.add x (B.neg x) = B.zero := by
  rw [B.add_comm, B.add_left_neg]

private theorem bc_add_left_cancel (B : DolbeaultBicomplex) {p q : Nat}
    {x y z : B.Form p q} (h : B.add x y = B.add x z) : y = z := by
  have h1 := congrArg (B.add (B.neg x)) h
  rw [← B.add_assoc, ← B.add_assoc, B.add_left_neg, B.zero_add, B.zero_add] at h1
  exact h1

private theorem bc_eq_neg_of_add_eq_zero (B : DolbeaultBicomplex) {p q : Nat}
    {x y : B.Form p q} (h : B.add x y = B.zero) : y = B.neg x := by
  apply bc_add_left_cancel B (x := x)
  rw [h, bc_add_right_neg]

private theorem bc_neg_zero (B : DolbeaultBicomplex) {p q : Nat} :
    B.neg (B.zero : B.Form p q) = B.zero := by
  symm
  exact bc_eq_neg_of_add_eq_zero B (B.zero_add B.zero)

private theorem bc_neg_neg (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) :
    B.neg (B.neg x) = x := by
  symm
  exact bc_eq_neg_of_add_eq_zero B (B.add_left_neg x)

private theorem bc_del_zero (B : DolbeaultBicomplex) {p q : Nat} :
    B.del (B.zero : B.Form p q) = B.zero := by
  have h : B.add (B.del (B.zero : B.Form p q)) (B.del B.zero) =
           B.add (B.del (B.zero : B.Form p q)) B.zero := by
    rw [← B.del_add, B.zero_add, bc_add_zero]
  exact bc_add_left_cancel B h

private theorem bc_dbar_zero (B : DolbeaultBicomplex) {p q : Nat} :
    B.dbar (B.zero : B.Form p q) = B.zero := by
  have h : B.add (B.dbar (B.zero : B.Form p q)) (B.dbar B.zero) =
           B.add (B.dbar (B.zero : B.Form p q)) B.zero := by
    rw [← B.dbar_add, B.zero_add, bc_add_zero]
  exact bc_add_left_cancel B h

private theorem bc_del_neg (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) :
    B.del (B.neg x) = B.neg (B.del x) := by
  apply bc_eq_neg_of_add_eq_zero B
  rw [← B.del_add, bc_add_right_neg, bc_del_zero]

private theorem bc_dbar_neg (B : DolbeaultBicomplex) {p q : Nat} (x : B.Form p q) :
    B.dbar (B.neg x) = B.neg (B.dbar x) := by
  apply bc_eq_neg_of_add_eq_zero B
  rw [← B.dbar_add, bc_add_right_neg, bc_dbar_zero]

private theorem bc_del_dbar_eq_neg_dbar_del (B : DolbeaultBicomplex) {p q : Nat}
    (x : B.Form p q) :
    B.del (B.dbar x) = B.neg (B.dbar (B.del x)) := by
  have h := B.anticomm x
  rw [B.add_comm] at h
  exact bc_eq_neg_of_add_eq_zero B h

private theorem bc_dbar_del_eq_neg_del_dbar (B : DolbeaultBicomplex) {p q : Nat}
    (x : B.Form p q) :
    B.dbar (B.del x) = B.neg (B.del (B.dbar x)) :=
  bc_eq_neg_of_add_eq_zero B (B.anticomm x)

/-! ### Section 3: Pillar 2 (Rozansky-Witten Gauge Invariance) -/

private theorem prove_pillar2 : Pillar2RozanskyWittenGaugeInvariance := by
  intro B P Φ hΦ
  constructor
  · unfold rwThetaForm
    rw [P.dbar_pair11, hΦ, P.pair12_zero_right, bc_neg_zero, B.zero_add]
  · intro Ψ
    constructor
    · rw [P.dbar1_add, hΦ, P.dbar1_dbar0, P.c2ZeroAdd]
    · unfold rwThetaForm rwTransgression
      have hR : P.pair11 Φ (P.c1Add Φ (P.dbar0 Ψ)) =
          B.add (P.pair11 Φ Φ) (P.pair11 (P.dbar0 Ψ) Φ) := by
        rw [P.pair11_symm Φ (P.c1Add Φ (P.dbar0 Ψ)), P.pair11_add_left]
      have hL : P.pair11 (P.dbar0 Ψ) (P.c1Add Φ (P.dbar0 Ψ)) =
          B.add (P.pair11 (P.dbar0 Ψ) Φ) (P.pair11 (P.dbar0 Ψ) (P.dbar0 Ψ)) := by
        rw [P.pair11_symm (P.dbar0 Ψ) (P.c1Add Φ (P.dbar0 Ψ)),
            P.pair11_add_left, P.pair11_symm Φ (P.dbar0 Ψ)]
      rw [P.pair11_add_left, hR, hL]
      rw [B.dbar_add, B.dbar_add, P.dbar_pair01, P.dbar_pair01,
          hΦ, P.dbar1_dbar0, P.pair02_zero_right, bc_add_zero, bc_add_zero]
      rw [B.add_assoc, B.add_assoc]

/-! ### Section 4: Pillar 3 (Exact Obstruction Theory for `d`-Closedness) -/

private theorem hasDClosedRep_iff_delDbar (B : DolbeaultBicomplex)
    (ω : B.Form 0 2) (hω : B.dbar ω = B.zero) :
    HasDClosedRep B ω ↔ IsDelDbarExact12 B (B.del ω) := by
  constructor
  · rintro ⟨η, hdel, _⟩
    rw [B.del_add] at hdel
    have hneg : B.del (B.dbar η) = B.neg (B.del ω) :=
      bc_eq_neg_of_add_eq_zero B hdel
    refine ⟨B.neg η, ?_⟩
    rw [bc_dbar_neg, bc_del_neg, hneg, bc_neg_neg]
  · rintro ⟨η, hη⟩
    refine ⟨B.neg η, ?_, ?_⟩
    · rw [B.del_add, bc_dbar_neg, bc_del_neg, hη, bc_add_right_neg]
    · rw [B.dbar_add, hω, B.dbar_sq, B.zero_add]

private theorem delDbar_iff_dbarDel (B : DolbeaultBicomplex) (α : B.Form 1 2) :
    IsDelDbarExact12 B α ↔ ∃ η : B.Form 0 1, B.dbar (B.del η) = α := by
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨B.neg η, ?_⟩
    rw [bc_del_neg, bc_dbar_neg, bc_dbar_del_eq_neg_del_dbar, bc_neg_neg, hη]
  · rintro ⟨η, hη⟩
    refine ⟨B.neg η, ?_⟩
    rw [bc_dbar_neg, bc_del_neg, bc_del_dbar_eq_neg_dbar_del, bc_neg_neg, hη]

private theorem prove_pillar3 : Pillar3DClosedObstructionTheory := by
  intro B
  have hmain : ∀ ω : B.Form 0 2, B.dbar ω = B.zero →
      (HasDClosedRep B ω ↔ IsDelDbarExact12 B (B.del ω)) ∧
      B.dbar (B.del ω) = B.zero ∧
      (∀ η : B.Form 0 1,
        IsDbarExact12 B (B.add (B.del (B.add ω (B.dbar η))) (B.neg (B.del ω)))) ∧
      (HasDClosedRep B ω → IsDbarExact12 B (B.del ω)) ∧
      (IsDelDbarExact12 B (B.del ω) ↔ ∃ η : B.Form 0 1, B.dbar (B.del η) = B.del ω) := by
    intro ω hω
    have hiff := hasDClosedRep_iff_delDbar B ω hω
    have hdd : B.dbar (B.del ω) = B.zero := by
      have ha := B.anticomm ω
      rw [hω, bc_del_zero, B.zero_add] at ha
      exact ha
    have hinv : ∀ η : B.Form 0 1,
        IsDbarExact12 B (B.add (B.del (B.add ω (B.dbar η))) (B.neg (B.del ω))) := by
      intro η
      refine ⟨B.neg (B.del η), ?_⟩
      rw [B.del_add, B.add_comm (B.del ω) (B.del (B.dbar η)), B.add_assoc,
          bc_add_right_neg, bc_add_zero, bc_dbar_neg, bc_del_dbar_eq_neg_dbar_del]
    have hnec : HasDClosedRep B ω → IsDbarExact12 B (B.del ω) := by
      intro hrep
      rcases (delDbar_iff_dbarDel B (B.del ω)).mp (hiff.mp hrep) with ⟨η, hη⟩
      exact ⟨B.del η, hη⟩
    exact ⟨hiff, hdd, hinv, hnec, delDbar_iff_dbarDel B (B.del ω)⟩
  refine ⟨hmain, ?_⟩
  intro hddbar ω hω
  rcases hmain ω hω with ⟨hiff, hdd, _, hnec, _⟩
  have hex : IsDelDbarExact12 B (B.del ω) := hddbar (B.del ω) hdd ⟨ω, rfl⟩
  have hrep : HasDClosedRep B ω := hiff.mpr hex
  exact ⟨hrep, hnec hrep⟩

/-! ### Section 5: Pillar 4 (Concrete Obstruction Regime Witnesses) -/

private theorem prove_pillar4 : Pillar4ConcreteObstructionWitnesses := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Witness A: non-vanishing primary d₁ obstruction
    refine ⟨(1 : Int), rfl, ?_, ?_⟩
    · rintro ⟨γ, hγ⟩
      have h0 : (0 : Int) = 1 := hγ
      omega
    · rintro ⟨η, hdel, _⟩
      have h0 : (1 : Int) + 0 = 0 := hdel
      omega
  · -- Witness B: d₁ = 0 yet secondary ∂∂̄-obstruction is non-zero
    refine ⟨(1 : Int), rfl, ⟨(1 : Int), rfl⟩, ?_⟩
    rintro ⟨η, hdel, _⟩
    have h0 : (1 : Int) + 0 = 0 := hdel
    omega
  · -- Witness C (part 1): kahlerDelDbarBicomplex satisfies the ∂∂̄-lemma at (1,2)
    intro α _ hβ
    rcases hβ with ⟨β, rfl⟩
    exact ⟨(0, β.2), rfl⟩
  · -- Witness C (part 2): non-trivial, non-d-closed (0,2)-cocycle shifted to d-closed
    refine ⟨((1 : Int), (1 : Int)), rfl, ?_, ?_, ?_⟩
    · intro η hη
      have h1 : (0 : Int) = 1 := congrArg Prod.fst hη
      omega
    · rintro ⟨hdel, _⟩
      have h2 : (1 : Int) = 0 := congrArg Prod.snd hdel
      omega
    · refine ⟨((0 : Int), (-1 : Int)), ?_, ?_⟩
      · exact Prod.ext rfl (by change (1 : Int) + (-1 : Int) = 0; omega)
      · rfl

theorem OMA.solution : type_of% @OMA.S_mo_12340.main := by
  refine ⟨prove_pillar1, prove_pillar2, prove_pillar3, prove_pillar4, ?_⟩
  intro B P Φ hΦ
  obtain ⟨hclosed, trans⟩ := prove_pillar2 B P Φ hΦ
  constructor
  · intro Ψ
    rw [(trans Ψ).2]
    constructor
    · rintro ⟨h, _⟩
      rw [B.del_add] at h
      rw [bc_dbar_del_eq_neg_del_dbar, bc_eq_neg_of_add_eq_zero B h, bc_neg_neg]
    · intro h
      constructor
      · rw [B.del_add, bc_del_dbar_eq_neg_dbar_del, h, bc_add_right_neg]
      · rw [B.dbar_add, hclosed, B.dbar_sq, B.zero_add]
  · rintro obstruction ⟨Ψ, hΨ⟩
    rw [(trans Ψ).2] at hΨ
    exact obstruction ((hasDClosedRep_iff_delDbar B _ hclosed).mp ⟨_, hΨ⟩)
