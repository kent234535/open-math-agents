import OMAStatements.S_mo_509663

/-!
# Proof of `mo-509663` (Chain-Level Intersection Product and DG Frobenius Obstructions)

Purely constructive (`[propext, Quot.sound]`), 0 custom structures, minimal leaf imports via
`OMAStatements.S_mo_509663`.
-/

namespace OMA.P_mo_509663

open OMA.S_mo_509663

/-! ### 1. Elementary `AddCommGroup` and `Module` helpers -/

private lemma map_zero_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h : f (0 + 0) = f 0 + f 0 := hf 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun t => t + -f 0) h
  rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2.symm

private lemma map_neg_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  have h : f (-x) + f x = 0 := by
    rw [← hf (-x) x, neg_add_cancel, map_zero_of_add hf]
  have h2 := congrArg (fun t => t + -f x) h
  rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  exact h2

private lemma map_sub_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) (x y : A) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hf, map_neg_of_add hf]

private lemma neg_zero_g {G : Type} [AddCommGroup G] : -(0 : G) = 0 := by
  have h := neg_add_cancel (0 : G)
  rw [add_zero] at h
  exact h

private lemma zero_smul_g {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : M) :
    (0 : R) • x = 0 := by
  have h : ((0 : R) + 0) • x = (0 : R) • x + (0 : R) • x := add_smul 0 0 x
  rw [add_zero] at h
  have h2 := congrArg (fun t => t + -((0 : R) • x)) h
  rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2.symm

private lemma zero_mul_r {R : Type} [CommRing R] (a : R) : (0 : R) * a = 0 := by
  have h : ((0 : R) + 0) * a = 0 * a + 0 * a := add_mul 0 0 a
  rw [add_zero] at h
  have h2 := congrArg (fun t => t + -(0 * a)) h
  rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2.symm

private lemma mul_zero_r {R : Type} [CommRing R] (a : R) : a * (0 : R) = 0 := by
  rw [mul_comm, zero_mul_r]

private lemma evalTensor_mapLeft {A M : Type} [AddCommGroup M]
    (B : A → A → M) (f : A → A) (t : List (A × A)) :
    evalTensor B (mapLeft f t) = t.foldr (fun p acc => B (f p.1) p.2 + acc) 0 := by
  induction t with
  | nil => rfl
  | cons p ps ih =>
    change B (f p.1) p.2 + evalTensor B (mapLeft f ps) =
      B (f p.1) p.2 + ps.foldr (fun q acc => B (f q.1) q.2 + acc) 0
    rw [ih]

private lemma evalTensor_mapRight {A M : Type} [AddCommGroup M]
    (B : A → A → M) (g : A → A) (t : List (A × A)) :
    evalTensor B (mapRight g t) = t.foldr (fun p acc => B p.1 (g p.2) + acc) 0 := by
  induction t with
  | nil => rfl
  | cons p ps ih =>
    change B p.1 (g p.2) + evalTensor B (mapRight g ps) =
      B p.1 (g p.2) + ps.foldr (fun q acc => B q.1 (g q.2) + acc) 0
    rw [ih]

private lemma linComb_map_snd {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (c : A → R) (l : List (A × A)) :
    linComb (l.map (fun p => c p.1)) (l.map Prod.snd) =
      l.foldr (fun p acc => c p.1 • p.2 + acc) 0 := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    change c p.1 • p.2 + linComb (ps.map (fun q => c q.1)) (ps.map Prod.snd) =
      c p.1 • p.2 + ps.foldr (fun q acc => c q.1 • q.2 + acc) 0
    rw [ih]

private lemma foldr_zero_smul {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (c : A × A → R) (v : A × A → A) (l : List (A × A)) (hc : ∀ p, c p = 0) :
    l.foldr (fun p acc => c p • v p + acc) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    change c p • v p + ps.foldr (fun q acc => c q • v q + acc) 0 = 0
    rw [hc p, zero_smul_g, ih, add_zero]

/-! ### 2. Part (1): Frobenius reconstruction, non-degeneracy & infinite-rank obstruction -/

local instance intCommRing : CommRing Int :=
  { add := Int.add
    add_assoc := Int.add_assoc
    zero := 0
    zero_add := Int.zero_add
    add_zero := Int.add_zero
    nsmul := @nsmulRec _ ⟨0⟩ ⟨Int.add⟩
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    neg := Int.neg
    zsmul := @zsmulRec _ ⟨0⟩ ⟨Int.add⟩ ⟨Int.neg⟩ (@nsmulRec _ ⟨0⟩ ⟨Int.add⟩)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := Int.add_left_neg
    add_comm := Int.add_comm
    mul := Int.mul
    left_distrib := Int.mul_add
    right_distrib := Int.add_mul
    zero_mul := Int.zero_mul
    mul_zero := Int.mul_zero
    mul_assoc := Int.mul_assoc
    one := 1
    one_mul := Int.one_mul
    mul_one := Int.mul_one
    npow := @npowRec _ ⟨1⟩ ⟨Int.mul⟩
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl
    mul_comm := Int.mul_comm }

private def finSuppAdd (x y : FinSuppZ) : FinSuppZ :=
  ⟨fun n => x.1 n + y.1 n, by
    rcases x.2 with ⟨Nx, hNx⟩
    rcases y.2 with ⟨Ny, hNy⟩
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    dsimp only
    rw [hNx n (Nat.le_trans (Nat.le_max_left Nx Ny) hn),
        hNy n (Nat.le_trans (Nat.le_max_right Nx Ny) hn)]
    rfl⟩

private def finSuppZero : FinSuppZ :=
  ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

private def finSuppNeg (x : FinSuppZ) : FinSuppZ :=
  ⟨fun n => -(x.1 n), by
    rcases x.2 with ⟨Nx, hNx⟩
    refine ⟨Nx, fun n hn => ?_⟩
    dsimp only
    rw [hNx n hn]
    rfl⟩

private def finSuppSmul (r : Int) (x : FinSuppZ) : FinSuppZ :=
  ⟨fun n => r * x.1 n, by
    rcases x.2 with ⟨Nx, hNx⟩
    refine ⟨Nx, fun n hn => ?_⟩
    dsimp only
    rw [hNx n hn, Int.mul_zero]⟩

local instance finSuppAddCommGroup : AddCommGroup FinSuppZ :=
  { add := finSuppAdd
    add_assoc := fun x y z => Subtype.ext (funext fun n => Int.add_assoc (x.1 n) (y.1 n) (z.1 n))
    zero := finSuppZero
    zero_add := fun x => Subtype.ext (funext fun n => Int.zero_add (x.1 n))
    add_zero := fun x => Subtype.ext (funext fun n => Int.add_zero (x.1 n))
    nsmul := @nsmulRec _ ⟨finSuppZero⟩ ⟨finSuppAdd⟩
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    neg := finSuppNeg
    zsmul := @zsmulRec _ ⟨finSuppZero⟩ ⟨finSuppAdd⟩ ⟨finSuppNeg⟩
      (@nsmulRec _ ⟨finSuppZero⟩ ⟨finSuppAdd⟩)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := fun x => Subtype.ext (funext fun n => Int.add_left_neg (x.1 n))
    add_comm := fun x y => Subtype.ext (funext fun n => Int.add_comm (x.1 n) (y.1 n)) }

local instance finSuppModule : Module Int FinSuppZ :=
  { smul := finSuppSmul
    one_smul := fun x => Subtype.ext (funext fun n => Int.one_mul (x.1 n))
    mul_smul := fun r s x => Subtype.ext (funext fun n => Int.mul_assoc r s (x.1 n))
    smul_zero := fun r => Subtype.ext (funext fun _ => Int.mul_zero r)
    smul_add := fun r x y => Subtype.ext (funext fun n => Int.mul_add r (x.1 n) (y.1 n))
    add_smul := fun r s x => Subtype.ext (funext fun n => Int.add_mul r s (x.1 n))
    zero_smul := fun x => Subtype.ext (funext fun n => Int.zero_mul (x.1 n)) }

private lemma list_finSupp_bound (gens : List FinSuppZ) :
    ∃ M : Nat, ∀ g ∈ gens, ∀ n : Nat, M ≤ n → g.1 n = 0 := by
  induction gens with
  | nil => exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons g gs ih =>
    rcases g.2 with ⟨Ng, hNg⟩
    rcases ih with ⟨Ms, hMs⟩
    refine ⟨max Ng Ms, fun x hx n hn => ?_⟩
    cases hx with
    | head => exact hNg n (Nat.le_trans (Nat.le_max_left Ng Ms) hn)
    | tail _ hmem => exact hMs x hmem n (Nat.le_trans (Nat.le_max_right Ng Ms) hn)

private lemma linComb_finSupp_eval_zero (coeffs : List Int) (gens : List FinSuppZ) (M : Nat)
    (hb : ∀ g ∈ gens, g.1 M = 0) :
    (linComb coeffs gens).1 M = 0 := by
  induction coeffs generalizing gens with
  | nil => rfl
  | cons r rs ih =>
    cases gens with
    | nil => rfl
    | cons g gs =>
      change r * g.1 M + (linComb rs gs).1 M = 0
      rw [hb g (List.Mem.head gs), Int.mul_zero, Int.zero_add]
      exact ih gs (fun x hx => hb x (List.Mem.tail g hx))

private lemma part1a
    (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (mul : A → A → A) (u : A) (Δ : A → List (A × A)) (ε : A → R)
    (hFrob : IsFrobeniusAlg R mul u Δ ε) :
    (∀ a, a = (Δ u).foldr (fun p acc => ε (mul a p.1) • p.2 + acc) 0) ∧
    (∀ b, b = (Δ u).foldr (fun p acc => ε (mul p.2 b) • p.1 + acc) 0) ∧
    (∀ a, (∀ b, ε (mul a b) = 0) → a = 0) ∧
    (∀ b, (∀ a, ε (mul a b) = 0) → b = 0) ∧
    (∃ gens : List A, ∀ a : A, ∃ coeffs : List R, a = linComb coeffs gens) := by
  rcases hFrob with ⟨_, hUnitL, hUnitR, hEpsAdd, hEpsSmul, hCouL, hCouR, hBimL, hBimR⟩
  have hBL : IsBilin R (fun x y : A => ε x • y) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x1 x2 y; dsimp only; rw [hEpsAdd, add_smul]
    · intro r x y; dsimp only; rw [hEpsSmul, mul_smul]
    · intro x y1 y2; dsimp only; rw [smul_add]
    · intro r x y; dsimp only; rw [← mul_smul, mul_comm (ε x) r, mul_smul]
  have hBR : IsBilin R (fun x y : A => ε y • x) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x1 x2 y; dsimp only; rw [smul_add]
    · intro r x y; dsimp only; rw [← mul_smul, mul_comm (ε y) r, mul_smul]
    · intro x y1 y2; dsimp only; rw [hEpsAdd, add_smul]
    · intro r x y; dsimp only; rw [hEpsSmul, mul_smul]
  have hReconL : ∀ a, a = (Δ u).foldr (fun p acc => ε (mul a p.1) • p.2 + acc) 0 := by
    intro a
    have h1 := hBimL a u A (fun x y => ε x • y) hBL
    rw [hUnitR a, evalTensor_mapLeft] at h1
    calc a = applyCounitLeft ε (Δ a) := (hCouL a).symm
      _ = evalTensor (fun x y => ε x • y) (Δ a) := rfl
      _ = (Δ u).foldr (fun p acc => ε (mul a p.1) • p.2 + acc) 0 := h1
  have hReconR : ∀ b, b = (Δ u).foldr (fun p acc => ε (mul p.2 b) • p.1 + acc) 0 := by
    intro b
    have h1 := hBimR u b A (fun x y => ε y • x) hBR
    rw [hUnitL b, evalTensor_mapRight] at h1
    calc b = applyCounitRight ε (Δ b) := (hCouR b).symm
      _ = evalTensor (fun x y => ε y • x) (Δ b) := rfl
      _ = (Δ u).foldr (fun p acc => ε (mul p.2 b) • p.1 + acc) 0 := h1
  refine ⟨hReconL, hReconR, ?_, ?_, ?_⟩
  · intro a ha
    rw [hReconL a]
    exact foldr_zero_smul (fun p => ε (mul a p.1)) Prod.snd (Δ u) (fun p => ha p.1)
  · intro b hb
    rw [hReconR b]
    exact foldr_zero_smul (fun p => ε (mul p.2 b)) Prod.fst (Δ u) (fun p => hb p.2)
  · refine ⟨(Δ u).map Prod.snd, fun a => ⟨(Δ u).map (fun p => ε (mul a p.1)), ?_⟩⟩
    rw [linComb_map_snd (fun x => ε (mul a x)) (Δ u)]
    exact hReconL a

private lemma part1 :
    (∀ (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
        (mul : A → A → A) (u : A) (Δ : A → List (A × A)) (ε : A → R),
        IsFrobeniusAlg R mul u Δ ε →
        (∀ a, a = (Δ u).foldr (fun p acc => ε (mul a p.1) • p.2 + acc) 0) ∧
        (∀ b, b = (Δ u).foldr (fun p acc => ε (mul p.2 b) • p.1 + acc) 0) ∧
        (∀ a, (∀ b, ε (mul a b) = 0) → a = 0) ∧
        (∀ b, (∀ a, ε (mul a b) = 0) → b = 0) ∧
        (∃ gens : List A, ∀ a : A, ∃ coeffs : List R, a = linComb coeffs gens)) ∧
    (∃ (_ : CommRing Int) (_ : AddCommGroup FinSuppZ) (_ : Module Int FinSuppZ),
        ∀ (mul : FinSuppZ → FinSuppZ → FinSuppZ) (u : FinSuppZ)
          (Δ : FinSuppZ → List (FinSuppZ × FinSuppZ)) (ε : FinSuppZ → Int),
          ¬ IsFrobeniusAlg Int mul u Δ ε) := by
  refine ⟨part1a, intCommRing, finSuppAddCommGroup, finSuppModule, ?_⟩
  intro mul u Δ ε hFrob
  rcases (part1a Int FinSuppZ mul u Δ ε hFrob).2.2.2.2 with ⟨gens, hgen⟩
  rcases list_finSupp_bound gens with ⟨M, hM⟩
  let eM : FinSuppZ :=
    ⟨fun n => if n = M then 1 else 0,
     ⟨M + 1, fun n hn => by
        have hne : n ≠ M := by omega
        simp only [hne, ↓reduceIte]⟩⟩
  rcases hgen eM with ⟨coeffs, hEq⟩
  have h0 : (linComb coeffs gens).1 M = 0 :=
    linComb_finSupp_eval_zero coeffs gens M (fun g hg => hM g hg M (Nat.le_refl M))
  have h1 : eM.1 M = 1 := by
    change (if M = M then (1 : Int) else 0) = 1
    simp only [↓reduceIte]
  have hEval := congrArg (fun f : FinSuppZ => f.1 M) hEq
  rw [h1, h0] at hEval
  exact absurd hEval (by decide)

/-! ### 3. Part (2): Graded derivation homology descent -/

private lemma part2
    (C : Type) [AddCommGroup C] (d σ : C → C) (mul : C → C → C)
    (hdAdd : ∀ x y, d (x + y) = d x + d y)
    (hd2 : ∀ x, d (d x) = 0)
    (hσAdd : ∀ x y, σ (x + y) = σ x + σ y)
    (hσ2 : ∀ x, σ (σ x) = x)
    (hdσ : ∀ x, d (σ x) = -σ (d x))
    (hmL : ∀ x1 x2 y, mul (x1 + x2) y = mul x1 y + mul x2 y)
    (hmR : ∀ x y1 y2, mul x (y1 + y2) = mul x y1 + mul x y2)
    (hDer : ∀ x y, d (mul x y) = mul (d x) y + mul (σ x) (d y)) :
    ∃ (hMul : Homol d → Homol d → Homol d) (hZero : Homol d),
      (∀ u : C, ∃ z : Cycle d, z.1 = d u ∧ homolClass z = hZero) ∧
      (∀ α, hMul hZero α = hZero) ∧
      (∀ (x y : Cycle d) (hxy : d (mul x.1 y.1) = 0),
        hMul (homolClass x) (homolClass y) = homolClass ⟨mul x.1 y.1, hxy⟩) ∧
      ((∀ x y z, mul (mul x y) z = mul x (mul y z)) →
        ∀ α β γ, hMul (hMul α β) γ = hMul α (hMul β γ)) := by
  have hmZeroL : ∀ y, mul 0 y = 0 := fun y =>
    map_zero_of_add (f := fun x => mul x y) (fun x1 x2 => hmL x1 x2 y)
  have hmZeroR : ∀ x, mul x 0 = 0 := fun x =>
    map_zero_of_add (f := fun y => mul x y) (fun y1 y2 => hmR x y1 y2)
  have hmSubL : ∀ x1 x2 y, mul (x1 - x2) y = mul x1 y - mul x2 y :=
    fun x1 x2 y => map_sub_of_add (f := fun x => mul x y) (fun a b => hmL a b y) x1 x2
  have hmSubR : ∀ x y1 y2, mul x (y1 - y2) = mul x y1 - mul x y2 :=
    fun x y1 y2 => map_sub_of_add (f := fun y => mul x y) (fun a b => hmR x a b) y1 y2
  let cycZero : Cycle d := ⟨0, map_zero_of_add hdAdd⟩
  let hZero : Homol d := homolClass cycZero
  let cycMul : Cycle d → Cycle d → Cycle d := fun x y =>
    ⟨mul x.1 y.1, by rw [hDer, x.2, y.2, hmZeroL, hmZeroR, add_zero]⟩
  let mulRight : Cycle d → Homol d → Homol d := fun x =>
    Quot.lift (fun y => homolClass (cycMul x y)) (by
      intro y1 y2 ⟨v, hv⟩
      apply Quot.sound
      refine ⟨mul (σ x.1) v, ?_⟩
      change mul x.1 y1.1 - mul x.1 y2.1 = d (mul (σ x.1) v)
      rw [← hmSubR, hv, hDer (σ x.1) v, hdσ x.1, x.2, map_zero_of_add hσAdd, neg_zero_g,
        hmZeroL, zero_add, hσ2 x.1])
  let hMul : Homol d → Homol d → Homol d :=
    Quot.lift (fun x => mulRight x) (by
      intro x1 x2 ⟨u, hu⟩
      funext β
      induction β using Quot.ind with
      | _ y =>
        apply Quot.sound
        refine ⟨mul u y.1, ?_⟩
        change mul x1.1 y.1 - mul x2.1 y.1 = d (mul u y.1)
        rw [← hmSubL, hu, hDer u y.1, y.2, hmZeroR, add_zero])
  refine ⟨hMul, hZero, ?_, ?_, ?_, ?_⟩
  · intro u
    refine ⟨⟨d u, hd2 u⟩, rfl, ?_⟩
    apply Quot.sound
    refine ⟨u, ?_⟩
    change d u - 0 = d u
    rw [sub_eq_add_neg, neg_zero_g, add_zero]
  · intro α
    induction α using Quot.ind with
    | _ y =>
      apply congrArg homolClass
      apply Subtype.ext
      exact hmZeroL y.1
  · intro x y hxy
    apply congrArg homolClass
    apply Subtype.ext
    rfl
  · intro hAssoc α β γ
    induction α using Quot.ind with
    | _ x =>
      induction β using Quot.ind with
      | _ y =>
        induction γ using Quot.ind with
        | _ z =>
          apply congrArg homolClass
          apply Subtype.ext
          exact hAssoc x.1 y.1 z.1

/-! ### 4. Part (3): Explicit chain-level DG Frobenius model for `S^n` -/

local instance prodAddCommGroup (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    AddCommGroup (A × B) :=
  { add := fun x y => (x.1 + y.1, x.2 + y.2)
    add_assoc := fun x y z => Prod.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
    zero := (0, 0)
    zero_add := fun x => Prod.ext (zero_add x.1) (zero_add x.2)
    add_zero := fun x => Prod.ext (add_zero x.1) (add_zero x.2)
    nsmul := @nsmulRec _ ⟨(0, 0)⟩ ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    neg := fun x => (-x.1, -x.2)
    zsmul := @zsmulRec _ ⟨(0, 0)⟩ ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩
      ⟨fun x => (-x.1, -x.2)⟩ (@nsmulRec _ ⟨(0, 0)⟩ ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := fun x => Prod.ext (neg_add_cancel x.1) (neg_add_cancel x.2)
    add_comm := fun x y => Prod.ext (add_comm x.1 y.1) (add_comm x.2 y.2) }

local instance prodModule (R : Type) [CommRing R] : Module R (R × R) :=
  { smul := fun r x => (r * x.1, r * x.2)
    one_smul := fun x => Prod.ext (one_mul x.1) (one_mul x.2)
    mul_smul := fun r s x => Prod.ext (mul_assoc r s x.1) (mul_assoc r s x.2)
    smul_zero := fun r => Prod.ext (mul_zero_r r) (mul_zero_r r)
    smul_add := fun r x y => Prod.ext (mul_add r x.1 y.1) (mul_add r x.2 y.2)
    add_smul := fun r s x => Prod.ext (add_mul r s x.1) (add_mul r s x.2)
    zero_smul := fun x => Prod.ext (zero_mul_r x.1) (zero_mul_r x.2) }

private lemma pair_fst_smul {R : Type} [CommRing R] (c : R) :
    ((c : R), (0 : R)) = c • ((1 : R), (0 : R)) := by
  apply Prod.ext
  · change c = c * 1; rw [mul_one]
  · change (0 : R) = c * 0; rw [mul_zero_r]

private lemma pair_snd_smul {R : Type} [CommRing R] (c : R) :
    ((0 : R), (c : R)) = c • ((0 : R), (1 : R)) := by
  apply Prod.ext
  · change (0 : R) = c * 0; rw [mul_zero_r]
  · change c = c * 1; rw [mul_one]

private lemma part3 (R : Type) [CommRing R] :
    ∃ (_ : AddCommGroup (R × R)) (_ : Module R (R × R)),
      (∀ a b c : R × R, sphereMul (sphereMul a b) c = sphereMul a (sphereMul b c)) ∧
      IsFrobeniusAlg R (A := R × R) sphereMul (0, 1) sphereDelta sphereCounit ∧
      (∀ (M : Type) [AddCommGroup M] [Module R M] (T : (R × R) → (R × R) → (R × R) → M),
        IsTrilin R T →
        ∀ a : R × R, evalCoassocLeft sphereDelta T a = evalCoassocRight sphereDelta T a) ∧
      (∀ n : Nat,
        evalTensor (fun x y : R × R =>
          (x.1 * y.2 + (if n % 2 = 0 then (1 : R) else -1) * (x.2 * y.1), x.2 * y.2))
          (sphereDelta (0, 1)) =
          ((if n % 2 = 0 then (1 : R) + 1 else 0), 0)) := by
  refine ⟨prodAddCommGroup R R, prodModule R, ?_, ?_, ?_, ?_⟩
  · intro a b c
    apply Prod.ext
    · change (a.1 * b.2 + a.2 * b.1) * c.2 + (a.2 * b.2) * c.1 =
        a.1 * (b.2 * c.2) + a.2 * (b.1 * c.2 + b.2 * c.1)
      rw [add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc]
    · change (a.2 * b.2) * c.2 = a.2 * (b.2 * c.2)
      exact mul_assoc a.2 b.2 c.2
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x1 x2 y
      apply Prod.ext
      · change (x1.1 + x2.1) * y.2 + (x1.2 + x2.2) * y.1 =
          (x1.1 * y.2 + x1.2 * y.1) + (x2.1 * y.2 + x2.2 * y.1)
        rw [add_mul, add_mul, add_assoc (x1.1 * y.2), ← add_assoc (x2.1 * y.2),
          add_comm (x2.1 * y.2) (x1.2 * y.1), add_assoc (x1.2 * y.1), ← add_assoc (x1.1 * y.2)]
      · change (x1.2 + x2.2) * y.2 = x1.2 * y.2 + x2.2 * y.2
        exact add_mul x1.2 x2.2 y.2
    · intro r x y
      apply Prod.ext
      · change (r * x.1) * y.2 + (r * x.2) * y.1 = r * (x.1 * y.2 + x.2 * y.1)
        rw [mul_add, mul_assoc, mul_assoc]
      · change (r * x.2) * y.2 = r * (x.2 * y.2)
        exact mul_assoc r x.2 y.2
    · intro x y1 y2
      apply Prod.ext
      · change x.1 * (y1.2 + y2.2) + x.2 * (y1.1 + y2.1) =
          (x.1 * y1.2 + x.2 * y1.1) + (x.1 * y2.2 + x.2 * y2.1)
        rw [mul_add, mul_add, add_assoc (x.1 * y1.2), ← add_assoc (x.1 * y2.2),
          add_comm (x.1 * y2.2) (x.2 * y1.1), add_assoc (x.2 * y1.1), ← add_assoc (x.1 * y1.2)]
      · change x.2 * (y1.2 + y2.2) = x.2 * y1.2 + x.2 * y2.2
        exact mul_add x.2 y1.2 y2.2
    · intro r x y
      apply Prod.ext
      · change x.1 * (r * y.2) + x.2 * (r * y.1) = r * (x.1 * y.2 + x.2 * y.1)
        rw [mul_add, ← mul_assoc x.1 r y.2, mul_comm x.1 r, mul_assoc r x.1 y.2,
          ← mul_assoc x.2 r y.1, mul_comm x.2 r, mul_assoc r x.2 y.1]
      · change x.2 * (r * y.2) = r * (x.2 * y.2)
        rw [← mul_assoc x.2 r y.2, mul_comm x.2 r, mul_assoc r x.2 y.2]
    · intro a
      apply Prod.ext
      · change 0 * a.2 + 1 * a.1 = a.1; rw [zero_mul_r, one_mul, zero_add]
      · change 1 * a.2 = a.2; exact one_mul a.2
    · intro a
      apply Prod.ext
      · change a.1 * 1 + a.2 * 0 = a.1; rw [mul_one, mul_zero_r, add_zero]
      · change a.2 * 1 = a.2; exact mul_one a.2
    · intro a b; rfl
    · intro r a; rfl
    · intro a
      apply Prod.ext
      · change a.1 * 1 + (0 * 1 + (1 * 0 + 0)) = a.1
        rw [mul_one, zero_mul_r, mul_zero_r, add_zero, add_zero, add_zero]
      · change a.1 * 0 + (0 * 0 + (1 * a.2 + 0)) = a.2
        rw [mul_zero_r, zero_mul_r, one_mul, add_zero, zero_add, zero_add]
    · intro a
      apply Prod.ext
      · change 1 * a.1 + (1 * 0 + (0 * 1 + 0)) = a.1
        rw [one_mul, mul_zero_r, zero_mul_r, add_zero, add_zero, add_zero]
      · change 1 * 0 + (1 * a.2 + (0 * 0 + 0)) = a.2
        rw [mul_zero_r, one_mul, zero_mul_r, add_zero, add_zero, zero_add]
    · -- Left bimodule compatibility of sphereDelta
      intro a b M _ _ B ⟨hBL1, hBL2, hBR1, hBR2⟩
      let e0 : R × R := (1, 0)
      let en : R × R := (0, 1)
      change B ((a.1 * b.2 + a.2 * b.1), 0) e0 + (B (0, a.2 * b.2) e0 + (B e0 (0, a.2 * b.2) + 0)) =
        B (sphereMul a (b.1, 0)) e0 + (B (sphereMul a (0, b.2)) e0 + (B (sphereMul a e0) (0, b.2) + 0))
      rw [add_zero, add_zero]
      have h1 : sphereMul a (b.1, 0) = (a.2 * b.1) • e0 := by
        apply Prod.ext
        · change a.1 * 0 + a.2 * b.1 = (a.2 * b.1) * 1
          rw [mul_zero_r, zero_add, mul_one]
        · change a.2 * 0 = (a.2 * b.1) * 0
          rw [mul_zero_r, mul_zero_r]
      have h2 : sphereMul a (0, b.2) = (a.1 * b.2) • e0 + (a.2 * b.2) • en := by
        apply Prod.ext
        · change a.1 * b.2 + a.2 * 0 = (a.1 * b.2) * 1 + (a.2 * b.2) * 0
          rw [mul_zero_r, mul_one, mul_zero_r, add_zero]
        · change a.2 * b.2 = (a.1 * b.2) * 0 + (a.2 * b.2) * 1
          rw [mul_zero_r, mul_one, zero_add]
      have h3 : sphereMul a e0 = a.2 • e0 := by
        apply Prod.ext
        · change a.1 * 0 + a.2 * 1 = a.2 * 1; rw [mul_zero_r, zero_add]
        · change a.2 * 0 = a.2 * 0; rfl
      rw [h1, h2, h3, pair_fst_smul (a.1 * b.2 + a.2 * b.1), pair_snd_smul (a.2 * b.2),
        pair_snd_smul b.2]
      rw [hBL2, hBL2, hBR2, hBL2, hBL1, hBL2, hBL2, hBL2, hBR2]
      rw [add_smul, ← mul_smul, add_comm ((a.1 * b.2) • B e0 e0) ((a.2 * b.1) • B e0 e0),
        add_assoc ((a.2 * b.1) • B e0 e0), add_assoc ((a.1 * b.2) • B e0 e0)]
    · -- Right bimodule compatibility of sphereDelta
      intro a b M _ _ B ⟨hBL1, hBL2, hBR1, hBR2⟩
      let e0 : R × R := (1, 0)
      let en : R × R := (0, 1)
      change B ((a.1 * b.2 + a.2 * b.1), 0) e0 + (B (0, a.2 * b.2) e0 + (B e0 (0, a.2 * b.2) + 0)) =
        B (a.1, 0) (sphereMul e0 b) + (B (0, a.2) (sphereMul e0 b) + (B e0 (sphereMul (0, a.2) b) + 0))
      rw [add_zero, add_zero]
      have h1 : sphereMul e0 b = b.2 • e0 := by
        apply Prod.ext
        · change 1 * b.2 + 0 * b.1 = b.2 * 1
          rw [one_mul, zero_mul_r, add_zero, mul_one]
        · change 0 * b.2 = b.2 * 0
          rw [zero_mul_r, mul_zero_r]
      have h2 : sphereMul (0, a.2) b = (a.2 * b.1) • e0 + (a.2 * b.2) • en := by
        apply Prod.ext
        · change 0 * b.2 + a.2 * b.1 = (a.2 * b.1) * 1 + (a.2 * b.2) * 0
          rw [zero_mul_r, zero_add, mul_one, mul_zero_r, add_zero]
        · change a.2 * b.2 = (a.2 * b.1) * 0 + (a.2 * b.2) * 1
          rw [mul_zero_r, mul_one, zero_add]
      rw [h1, h2, pair_fst_smul (a.1 * b.2 + a.2 * b.1), pair_snd_smul (a.2 * b.2),
        pair_fst_smul a.1, pair_snd_smul a.2]
      rw [hBL2, hBL2, hBR2, hBL2, hBR2, hBL2, hBR2, hBR1, hBR2, hBR2]
      rw [add_smul, ← mul_smul, ← mul_smul]
      rw [add_assoc ((a.1 * b.2) • B e0 e0),
        add_comm ((a.2 * b.1) • B e0 e0) ((a.2 * b.2) • B en e0 + (a.2 * b.2) • B e0 en),
        add_assoc ((a.2 * b.2) • B en e0),
        add_comm ((a.2 * b.2) • B e0 en) ((a.2 * b.1) • B e0 e0)]
  · -- Strict coassociativity of sphereDelta
    intro M _ _ T ⟨hL1, hL2, hM1, hM2, hR1, hR2⟩ a
    let e0 : R × R := (1, 0)
    let en : R × R := (0, 1)
    have hT0L : ∀ y z, T (0, 0) y z = 0 := fun y z =>
      map_zero_of_add (f := fun x => T x y z) (fun x1 x2 => hL1 x1 x2 y z)
    have hT0M : ∀ x z, T x (0, 0) z = 0 := fun x z =>
      map_zero_of_add (f := fun y => T x y z) (fun y1 y2 => hM1 x y1 y2 z)
    have hT0R : ∀ x y, T x y (0, 0) = 0 := fun x y =>
      map_zero_of_add (f := fun z => T x y z) (fun z1 z2 => hR1 x y z1 z2)
    change (T (a.1, 0) e0 e0 + (T (0, 0) e0 e0 + (T e0 (0, 0) e0 + 0))) +
        ((T (0, 0) e0 e0 + (T (0, a.2) e0 e0 + (T e0 (0, a.2) e0 + 0))) +
         ((T e0 e0 (0, a.2) + (T (0, 0) e0 (0, a.2) + (T e0 (0, 0) (0, a.2) + 0))) + 0)) =
      (T (a.1, 0) e0 e0 + (T (a.1, 0) (0, 0) e0 + (T (a.1, 0) e0 (0, 0) + 0))) +
        ((T (0, a.2) e0 e0 + (T (0, a.2) (0, 0) e0 + (T (0, a.2) e0 (0, 0) + 0))) +
         ((T e0 (0, 0) e0 + (T e0 (0, a.2) e0 + (T e0 e0 (0, a.2) + 0))) + 0))
    simp only [hT0L, hT0M, hT0R, add_zero, zero_add]
    rw [add_assoc (T (0, a.2) e0 e0)]
  · -- Euler characteristic composite ∩_n ∘ Δ([S^n]) = (1 + (-1)^n) · [pt]
    intro n
    change ((0 * 0 + (if n % 2 = 0 then (1 : R) else -1) * (0 * 1), 0 * 0) +
      ((0 * 0 + (if n % 2 = 0 then (1 : R) else -1) * (1 * 1), 1 * 0) +
       ((1 * 1 + (if n % 2 = 0 then (1 : R) else -1) * (0 * 0), 0 * 1) + (0, 0)))) =
      ((if n % 2 = 0 then (1 : R) + 1 else 0), 0)
    apply Prod.ext
    · change (0 * 0 + (if n % 2 = 0 then (1 : R) else -1) * (0 * 1)) +
        ((0 * 0 + (if n % 2 = 0 then (1 : R) else -1) * (1 * 1)) +
         ((1 * 1 + (if n % 2 = 0 then (1 : R) else -1) * (0 * 0)) + 0)) =
        (if n % 2 = 0 then (1 : R) + 1 else 0)
      simp only [mul_zero_r, mul_one, add_zero, zero_add]
      by_cases hn : n % 2 = 0
      · simp only [hn, ↓reduceIte]
      · simp only [hn, ↓reduceIte, neg_add_cancel]
    · change 0 * 0 + (1 * 0 + (0 * 1 + 0)) = (0 : R)
      simp only [zero_mul_r, mul_zero_r, add_zero]

/-! ### 5. Part (4): Degree-shift & non-compactness obstructions -/

private lemma part4 :
    (∀ (n : Int) (A : Int → Type) [∀ k, AddCommGroup (A k)],
      n ≥ 1 →
      (∀ k : Int, k ≠ 0 → ∀ x : A k, x = 0) →
      (∃ x : A 0, x ≠ 0) →
      ∀ (mul : ∀ i j : Int, A i → A j → A (i + j - n)),
        (∀ i j x1 x2 y, mul i j (x1 + x2) y = mul i j x1 y + mul i j x2 y) →
        ∀ (u : A n), ¬ (∀ x : A 0, mul n 0 u x = cast (congrArg A (by omega : (0 : Int) = n + 0 - n)) x)) ∧
    (∀ (n : Int) (A : Int → Type) [∀ k, AddCommGroup (A k)],
      (∀ k : Int, k < 0 → ∀ x : A k, x = 0) →
      ∀ (op : ∀ k : Int, A k → A (k - n)) (k : Int),
        k < n → ∀ x : A k, op k x = 0) := by
  constructor
  · intro n A _ hn hConc ⟨x, hx⟩ mul hAdd u hUnit
    have hu : u = 0 := hConc n (by omega) u
    have hmul0 : mul n 0 0 x = 0 := map_zero_of_add (f := fun a => mul n 0 a x) (fun a b => hAdd n 0 a b x)
    have hEq : (0 : A (n + 0 - n)) = cast (congrArg A (by omega : (0 : Int) = n + 0 - n)) x := by
      rw [← hmul0, ← hu]
      exact hUnit x
    have h0eq : (0 : Int) = n + 0 - n := by omega
    have hCast0 : ∀ (m : Int) (hm : (0 : Int) = m) (y : A 0),
        (0 : A m) = cast (congrArg A hm) y → y = 0 := by
      intro m hm y hy
      cases hm
      exact hy.symm
    exact hx (hCast0 (n + 0 - n) h0eq x hEq)
  · intro n A _ hNeg op k hk x
    exact hNeg (k - n) (by omega) (op k x)

end OMA.P_mo_509663

theorem OMA.solution : type_of% @OMA.S_mo_509663.main :=
  ⟨OMA.P_mo_509663.part1,
   OMA.P_mo_509663.part2,
   OMA.P_mo_509663.part3,
   OMA.P_mo_509663.part4⟩
