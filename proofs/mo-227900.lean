import OMAStatements.S_mo_227900
import Mathlib.Init

/-!
# Proof of MathOverflow 227900: Probability Measures on Countable Transitive Models of ZFC

All helper definitions and lemmas are `private` and 100% reachable from `OMA.solution`.
-/

namespace OMA.P_mo_227900

open OMA.S_mo_227900

/-! ### Part 1: Logic Action, Orbit-Isomorphism Equivalence, and Mostowski Rigidity -/

private theorem logicAct_id (E : BinStruct) : logicAct permId E = E := rfl

private theorem logicAct_comp (g h : PermNat) (E : BinStruct) :
    logicAct (permComp g h) E = logicAct g (logicAct h E) := rfl

private theorem orbit_iff_iso (E₁ E₂ : BinStruct) :
    (∃ g : PermNat, logicAct g E₁ = E₂) ↔ Nonempty (StructIso E₁ E₂) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨{
      toFun := g.toFun
      invFun := g.invFun
      left_inv := g.left_inv
      right_inv := g.right_inv
      map_rel := fun m n => by
        rw [← hg]
        dsimp only [logicAct]
        rw [g.left_inv, g.left_inv]
    }⟩
  · rintro ⟨f⟩
    refine ⟨f.toPermNat, ?_⟩
    funext m n
    dsimp only [logicAct]
    rw [f.map_rel, f.right_inv, f.right_inv]

private theorem mostowski_rigid (E : BinStruct) (hwf : WellFoundedStruct E)
    (hext : Extensional E) (f : StructIso E E) : ∀ x : Nat, f.toFun x = x := by
  intro x
  refine WellFounded.induction (C := fun y => f.toFun y = y) hwf x ?_
  intro y ih
  apply hext
  intro z
  cases h1 : E z (f.toFun y) with
  | false =>
    cases h2 : E z y with
    | false => rfl
    | true =>
      have hfz : f.toFun z = z := ih z h2
      have hrel := f.map_rel z y
      rw [h2, hfz, h1] at hrel
      cases hrel
  | true =>
    cases h2 : E z y with
    | true => rfl
    | false =>
      have hrel := f.map_rel (f.invFun z) y
      rw [f.right_inv, h1] at hrel
      have hfz : f.toFun (f.invFun z) = f.invFun z := ih (f.invFun z) hrel
      rw [f.right_inv] at hfz
      rw [← hfz] at hrel
      rw [hrel] at h2
      cases h2

private def isoSymm {E₁ E₂ : BinStruct} (f : StructIso E₁ E₂) : StructIso E₂ E₁ where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  map_rel m n := by
    have h := f.map_rel (f.invFun m) (f.invFun n)
    rw [f.right_inv, f.right_inv] at h
    exact h.symm

private def isoComp {E₁ E₂ E₃ : BinStruct} (g : StructIso E₂ E₃)
    (f : StructIso E₁ E₂) : StructIso E₁ E₃ where
  toFun n := g.toFun (f.toFun n)
  invFun n := f.invFun (g.invFun n)
  left_inv n := by rw [g.left_inv, f.left_inv]
  right_inv n := by rw [f.right_inv, g.right_inv]
  map_rel m n := by rw [f.map_rel, g.map_rel]

private theorem mostowski_iso_unique (E₁ E₂ : BinStruct)
    (hwf₁ : WellFoundedStruct E₁) (hext₁ : Extensional E₁)
    (_hwf₂ : WellFoundedStruct E₂) (_hext₂ : Extensional E₂)
    (f₁ f₂ : StructIso E₁ E₂) (x : Nat) : f₁.toFun x = f₂.toFun x := by
  have hcomp := mostowski_rigid E₁ hwf₁ hext₁ (isoComp (isoSymm f₂) f₁) x
  have hinv : f₂.invFun (f₁.toFun x) = x := hcomp
  have happ := congrArg f₂.toFun hinv
  rw [f₂.right_inv] at happ
  exact happ

/-! ### Part 2: Ackermann Coding `(V_ω, ∈)` and `S_∞`-Invariance of `IsCTMCode` -/

private theorem lt_two_pow : ∀ m : Nat, m < 2 ^ m
  | 0 => by omega
  | m + 1 => by
    have ih := lt_two_pow m
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ]; omega
    omega

private theorem lt_of_testBit_true {m n : Nat} (h : Nat.testBit n m = true) : m < n := by
  have hge : 2 ^ m ≤ n := by
    by_cases hlt : n < 2 ^ m
    · have hfalse : Nat.testBit n m = false := Nat.testBit_lt_two_pow hlt
      rw [hfalse] at h
      cases h
    · omega
  exact Nat.lt_of_lt_of_le (lt_two_pow m) hge

private theorem ackermann_isCTMCode : IsCTMCode ackermannStruct := by
  refine ⟨?_, ?_, ?_⟩
  · exact Subrelation.wf (fun h => lt_of_testBit_true h) Nat.lt_wfRel.wf
  · intro x y h
    exact Nat.eq_of_testBit_eq h
  · exact ⟨0, fun y => Nat.zero_testBit y⟩

private theorem isCTMCode_logicAct (g : PermNat) (E : BinStruct) (hE : IsCTMCode E) :
    IsCTMCode (logicAct g E) := by
  rcases hE with ⟨hwf, hext, ⟨e, he⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · exact InvImage.wf g.invFun hwf
  · intro x y hxy
    have hinv : g.invFun x = g.invFun y := by
      apply hext
      intro w
      have hw := hxy (g.toFun w)
      dsimp only [logicAct] at hw
      rw [g.left_inv] at hw
      exact hw
    have happ := congrArg g.toFun hinv
    rw [g.right_inv, g.right_inv] at happ
    exact happ
  · refine ⟨g.toFun e, ?_⟩
    intro y
    dsimp only [logicAct]
    rw [g.left_inv]
    exact he (g.invFun y)

/-! ### Part 3: Rational Arithmetic & No `S_∞`-Invariant Probability Measure on CTM Codes -/

private theorem qEq_symm {a b : QNonneg} (h : qEq a b) : qEq b a := h.symm

private theorem qEq_trans {a b c : QNonneg} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  unfold qEq at h1 h2 ⊢
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
      _ = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.den_pos hmul

private theorem qLe_trans {a b c : QNonneg} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  unfold qLe at h1 h2 ⊢
  have hmul : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den
      _ = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right hmul b.den_pos

private theorem qLe_of_qEq {a b : QNonneg} (h : qEq a b) : qLe a b :=
  Nat.le_of_eq h

private theorem qEq_add {a₁ a₂ b₁ b₂ : QNonneg} (ha : qEq a₁ a₂) (hb : qEq b₁ b₂) :
    qEq (qAdd a₁ b₁) (qAdd a₂ b₂) := by
  unfold qEq at ha hb ⊢
  dsimp only [qAdd]
  calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
    _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
      rw [Nat.add_mul]
      congr 1
      · calc a₁.num * b₁.den * (a₂.den * b₂.den)
          _ = a₁.num * (b₁.den * (a₂.den * b₂.den)) := by rw [Nat.mul_assoc]
          _ = a₁.num * (a₂.den * (b₁.den * b₂.den)) := by rw [Nat.mul_left_comm b₁.den a₂.den b₂.den]
          _ = a₁.num * a₂.den * (b₁.den * b₂.den) := by rw [← Nat.mul_assoc]
      · calc b₁.num * a₁.den * (a₂.den * b₂.den)
          _ = b₁.num * (a₁.den * (b₂.den * a₂.den)) := by rw [Nat.mul_assoc, Nat.mul_comm a₂.den b₂.den]
          _ = b₁.num * (b₂.den * (a₁.den * a₂.den)) := by rw [Nat.mul_left_comm a₁.den b₂.den a₂.den]
          _ = b₁.num * b₂.den * (a₁.den * a₂.den) := by rw [← Nat.mul_assoc]
    _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
      rw [ha, hb]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      rw [Nat.add_mul]
      congr 1
      · calc a₂.num * a₁.den * (b₁.den * b₂.den)
          _ = a₂.num * (a₁.den * (b₂.den * b₁.den)) := by rw [Nat.mul_assoc, Nat.mul_comm b₁.den b₂.den]
          _ = a₂.num * (b₂.den * (a₁.den * b₁.den)) := by rw [Nat.mul_left_comm a₁.den b₂.den b₁.den]
          _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by rw [← Nat.mul_assoc]
      · calc b₂.num * b₁.den * (a₁.den * a₂.den)
          _ = b₂.num * (b₁.den * (a₂.den * a₁.den)) := by rw [Nat.mul_assoc, Nat.mul_comm a₁.den a₂.den]
          _ = b₂.num * (a₂.den * (b₁.den * a₁.den)) := by rw [Nat.mul_left_comm b₁.den a₂.den a₁.den]
          _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by rw [← Nat.mul_assoc, Nat.mul_comm b₁.den a₁.den]

private theorem sumQ_const (c : QNonneg) : ∀ (N : Nat) (f : Fin N → QNonneg),
    (∀ i, qEq (f i) c) → qEq (sumQ N f) ⟨N * c.num, c.den, c.den_pos⟩
  | 0, _, _ => by
    dsimp only [sumQ, qEq, qZero]
    simp
  | N + 1, f, hf => by
    have ih := sumQ_const c N (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hstep := qEq_add ih (hf ⟨N, Nat.lt_succ_self N⟩)
    refine qEq_trans hstep ?_
    dsimp only [qEq, qAdd]
    calc (N * c.num * c.den + c.num * c.den) * c.den
      _ = (N * c.num + c.num) * c.den * c.den := by rw [← Nat.add_mul]
      _ = (N + 1) * c.num * c.den * c.den := by rw [Nat.succ_mul]
      _ = (N + 1) * c.num * (c.den * c.den) := by rw [Nat.mul_assoc]

private theorem emptySetEvent_swap (k : Nat) (E : BinStruct) :
    emptySetEvent 0 (logicAct (permSwap 0 k) E) ↔ emptySetEvent k E := by
  have h0 : (permSwap 0 k).invFun 0 = k := by
    dsimp only [permSwap]
    simp
  constructor
  · intro h y
    have hy := h ((permSwap 0 k).toFun y)
    dsimp only [logicAct] at hy
    rw [(permSwap 0 k).left_inv, h0] at hy
    exact hy
  · intro h y
    dsimp only [logicAct]
    rw [h0]
    exact h ((permSwap 0 k).invFun y)

private theorem no_invariant_prob_measure (X : BinStruct → Prop)
    (hX_ctm : ∀ E, X E → IsCTMCode E)
    (_hX_inv : ∀ (g : PermNat) (E : BinStruct), X E → X (logicAct g E))
    (μ : ProbMeasure X) (hinv : IsPermInvariant μ) : False := by
  have hdisj : ∀ j k E, X E → emptySetEvent j E → emptySetEvent k E → j = k := by
    intro j k E hXE hj hk
    exact (hX_ctm E hXE).2.1 j k (fun z => (hj z).trans (hk z).symm)
  have hcover : ∀ E, X E → ∃ k, emptySetEvent k E :=
    fun E hXE => (hX_ctm E hXE).2.2
  have heq_k : ∀ k : Nat, qEq (μ.val (emptySetEvent k)) (μ.val (emptySetEvent 0)) := by
    intro k
    have hfun : emptySetEvent k = (fun E => emptySetEvent 0 (logicAct (permSwap 0 k) E)) := by
      funext E
      exact propext (emptySetEvent_swap k E).symm
    rw [hfun]
    exact hinv (permSwap 0 k) (emptySetEvent 0)
  let c : QNonneg := μ.val (emptySetEvent 0)
  have hc_zero : qEq c qZero := by
    let N : Nat := c.den + 1
    have hsum := μ.disjoint_fin_sum N emptySetEvent
      (fun j k E _ _ hXE hj hk => hdisj j k E hXE hj hk)
    have hconst := sumQ_const c N (fun i => μ.val (emptySetEvent i.val))
      (fun i => heq_k i.val)
    have hle_X : qLe (μ.val (fun E => ∃ k, k < N ∧ emptySetEvent k E)) (μ.val X) :=
      μ.mono (fun _ hXE _ => hXE)
    have hle_one : qLe ⟨N * c.num, c.den, c.den_pos⟩ qOne :=
      qLe_trans (qLe_of_qEq (qEq_symm (qEq_trans hsum hconst)))
        (qLe_trans hle_X (qLe_of_qEq μ.val_X))
    dsimp only [qLe, qOne] at hle_one
    have hbound : (c.den + 1) * c.num ≤ c.den := by
      have h1 : N * c.num * 1 = (c.den + 1) * c.num := Nat.mul_one _
      have h2 : 1 * c.den = c.den := Nat.one_mul _
      rw [h1, h2] at hle_one
      exact hle_one
    have hcnum : c.num = 0 := by
      cases hcn : c.num with
      | zero => rfl
      | succ m =>
        rw [hcn] at hbound
        have hgt : c.den < (c.den + 1) * (m + 1) := by
          calc c.den < c.den + 1 := Nat.lt_succ_self c.den
            _ = (c.den + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (c.den + 1) * (m + 1) := Nat.mul_le_mul_left (c.den + 1) (Nat.succ_le_succ (Nat.zero_le m))
        omega
    dsimp only [qEq, qZero]
    simp [hcnum]
  have hall_zero : ∀ k : Nat, qEq (μ.val (emptySetEvent k)) qZero :=
    fun k => qEq_trans (heq_k k) hc_zero
  have hX_zero : qEq (μ.val X) qZero :=
    μ.countable_zero emptySetEvent hcover hall_zero
  have h01 : qEq qOne qZero := qEq_trans (qEq_symm μ.val_X) hX_zero
  dsimp only [qEq, qOne, qZero] at h01
  omega

private theorem part3_no_invariant_measure :
    ∀ (X : BinStruct → Prop),
      (∀ E, X E → IsCTMCode E) →
      (∀ (g : PermNat) (E : BinStruct), X E → X (logicAct g E)) →
      (∀ j k E, X E → emptySetEvent j E → emptySetEvent k E → j = k) ∧
      (∀ E, X E → ∃ k, emptySetEvent k E) ∧
      (∀ k E, emptySetEvent 0 (logicAct (permSwap 0 k) E) ↔ emptySetEvent k E) ∧
      (∀ μ : ProbMeasure X, ¬ IsPermInvariant μ) := by
  intro X hX_ctm hX_inv
  refine ⟨?_, ?_, emptySetEvent_swap, fun μ hinv => no_invariant_prob_measure X hX_ctm hX_inv μ hinv⟩
  · intro j k E hXE hj hk
    exact (hX_ctm E hXE).2.1 j k (fun z => (hj z).trans (hk z).symm)
  · intro E hXE
    exact (hX_ctm E hXE).2.2

/-! ### Part 4: Vanishing of `IsCTMCode` Under Bernoulli / Product Measures -/

private theorem wf_irrefl {E : BinStruct} (hwf : WellFoundedStruct E) (i : Nat) :
    E i i = false := by
  cases h : E i i with
  | false => rfl
  | true =>
    exfalso
    have hrec : ∀ x : Nat, x = i → False := by
      intro x
      refine WellFounded.induction (C := fun y => y = i → False) hwf x ?_
      intro y ih hy
      subst hy
      exact ih y h rfl
    exact hrec i rfl

private theorem part4_bernoulli_vanishing :
    ∀ μ : ProbMeasure (fun _ : BinStruct => True),
      (∀ N : Nat, qLe (μ.val (noSelfLoopUpTo N)) (qPowHalf N)) →
      qEq (μ.val IsCTMCode) qZero := by
  intro μ hbound
  let q := μ.val IsCTMCode
  let N := q.den + 1
  have hsub : ∀ E : BinStruct, True → IsCTMCode E → noSelfLoopUpTo N E :=
    fun E _ hCTM i _ => wf_irrefl hCTM.1 i
  have hle : qLe q (qPowHalf N) := qLe_trans (μ.mono hsub) (hbound N)
  dsimp only [qLe, qPowHalf] at hle
  have hpow : q.den < 2 ^ N := Nat.lt_trans (Nat.lt_succ_self q.den) (lt_two_pow N)
  have hqnum : q.num = 0 := by
    cases hn : q.num with
    | zero => rfl
    | succ m =>
      rw [hn] at hle
      have h1 : 1 * q.den = q.den := Nat.one_mul _
      rw [h1] at hle
      have hge : 2 ^ N ≤ (m + 1) * 2 ^ N := by
        calc 2 ^ N = 1 * 2 ^ N := (Nat.one_mul _).symm
          _ ≤ (m + 1) * 2 ^ N := Nat.mul_le_mul_right (2 ^ N) (Nat.succ_le_succ (Nat.zero_le m))
      omega
  dsimp only [qEq, qZero]
  show q.num * 1 = 0 * q.den
  rw [hqnum]
  simp

/-! ### Part 5: Non-Invariant Probability Measure Witness (`diracMeasure ackermannStruct`) -/

private noncomputable def diracVal (E₀ : BinStruct) (A : BinStruct → Prop) : QNonneg :=
  @ite _ (A E₀) (Classical.propDecidable (A E₀)) qOne qZero

private theorem diracVal_pos (E₀ : BinStruct) {A : BinStruct → Prop} (h : A E₀) :
    diracVal E₀ A = qOne := by
  unfold diracVal
  rw [if_pos h]

private theorem diracVal_neg (E₀ : BinStruct) {A : BinStruct → Prop} (h : ¬ A E₀) :
    diracVal E₀ A = qZero := by
  unfold diracVal
  rw [if_neg h]

private theorem qAdd_zero_right (a : QNonneg) : qEq (qAdd a qZero) a := by
  dsimp only [qEq, qAdd, qZero]
  simp

private theorem qAdd_zero_left (a : QNonneg) : qEq (qAdd qZero a) a := by
  dsimp only [qEq, qAdd, qZero]
  simp

private theorem sumQ_dirac (E₀ : BinStruct) (A : Nat → BinStruct → Prop) :
    ∀ N : Nat,
      (∀ j k, j < N → k < N → A j E₀ → A k E₀ → j = k) →
      qEq (diracVal E₀ (fun E => ∃ k, k < N ∧ A k E))
          (sumQ N (fun i => diracVal E₀ (A i.val)))
  | 0, _ => by
    have hneg : ¬ (∃ k, k < 0 ∧ A k E₀) := by
      rintro ⟨k, hk, _⟩; omega
    rw [diracVal_neg E₀ hneg]
    rfl
  | N + 1, hdisj => by
    have ih := sumQ_dirac E₀ A N (fun j k hj hk =>
      hdisj j k (Nat.lt_succ_of_lt hj) (Nat.lt_succ_of_lt hk))
    dsimp only [sumQ]
    by_cases hlast : A N E₀
    · have hex : ∃ k, k < N + 1 ∧ A k E₀ := ⟨N, Nat.lt_succ_self N, hlast⟩
      have hprev : ¬ (∃ k, k < N ∧ A k E₀) := by
        rintro ⟨k, hk, hAk⟩
        have heq := hdisj k N (Nat.lt_succ_of_lt hk) (Nat.lt_succ_self N) hAk hlast
        omega
      rw [diracVal_pos E₀ hex, diracVal_pos E₀ hlast]
      rw [diracVal_neg E₀ hprev] at ih
      exact qEq_symm (qEq_trans (qEq_add (qEq_symm ih) rfl) (qAdd_zero_left qOne))
    · have hiff : (∃ k, k < N + 1 ∧ A k E₀) ↔ (∃ k, k < N ∧ A k E₀) := by
        constructor
        · rintro ⟨k, hk, hAk⟩
          by_cases hkn : k = N
          · rw [hkn] at hAk; exact False.elim (hlast hAk)
          · exact ⟨k, by omega, hAk⟩
        · rintro ⟨k, hk, hAk⟩
          exact ⟨k, Nat.lt_succ_of_lt hk, hAk⟩
      have hval_eq : diracVal E₀ (fun E => ∃ k, k < N + 1 ∧ A k E) =
          diracVal E₀ (fun E => ∃ k, k < N ∧ A k E) := by
        by_cases h : ∃ k, k < N ∧ A k E₀
        · rw [diracVal_pos E₀ (hiff.mpr h), diracVal_pos E₀ h]
        · rw [diracVal_neg E₀ (fun h' => h (hiff.mp h')), diracVal_neg E₀ h]
      rw [hval_eq, diracVal_neg E₀ hlast]
      exact qEq_trans ih (qEq_symm (qAdd_zero_right _))

private noncomputable def ackermannDirac : ProbMeasure IsCTMCode where
  val := diracVal ackermannStruct
  val_X := by
    rw [diracVal_pos ackermannStruct ackermann_isCTMCode]
    rfl
  mono {A B} hAB := by
    by_cases hA : A ackermannStruct
    · rw [diracVal_pos ackermannStruct hA,
          diracVal_pos ackermannStruct (hAB ackermannStruct ackermann_isCTMCode hA)]
      exact Nat.le_refl _
    · rw [diracVal_neg ackermannStruct hA]
      dsimp only [qLe, qZero]
      simp
  disjoint_fin_sum N A hdisj :=
    sumQ_dirac ackermannStruct A N (fun j k hj hk => hdisj j k ackermannStruct hj hk ackermann_isCTMCode)
  countable_zero A hcov hzero := by
    rcases hcov ackermannStruct ackermann_isCTMCode with ⟨k, hAk⟩
    have hk := hzero k
    rw [diracVal_pos ackermannStruct hAk] at hk
    dsimp only [qEq, qOne, qZero] at hk
    omega

private theorem part5_noninvariant_exists :
    ∃ μ : ProbMeasure IsCTMCode,
      qEq (μ.val (emptySetEvent 0)) qOne ∧
      qEq (μ.val (emptySetEvent 1)) qZero ∧
      ¬ IsPermInvariant μ := by
  have he0 : emptySetEvent 0 ackermannStruct := fun y => Nat.zero_testBit y
  have he1 : ¬ emptySetEvent 1 ackermannStruct := by
    intro h
    have h0 := h 0
    have ht : ackermannStruct 0 1 = true := rfl
    rw [ht] at h0
    cases h0
  refine ⟨ackermannDirac, ?_, ?_, ?_⟩
  · dsimp only [ackermannDirac]
    rw [diracVal_pos ackermannStruct he0]
    rfl
  · dsimp only [ackermannDirac]
    rw [diracVal_neg ackermannStruct he1]
    rfl
  · intro hinv
    have hswap := hinv (permSwap 0 1) (emptySetEvent 0)
    have hfun : (fun E => emptySetEvent 0 (logicAct (permSwap 0 1) E)) = emptySetEvent 1 := by
      funext E
      exact propext (emptySetEvent_swap 1 E)
    rw [hfun] at hswap
    dsimp only [ackermannDirac] at hswap
    rw [diracVal_neg ackermannStruct he1, diracVal_pos ackermannStruct he0] at hswap
    dsimp only [qEq, qZero, qOne] at hswap
    omega

end OMA.P_mo_227900

theorem OMA.solution : type_of% @OMA.S_mo_227900.main :=
  ⟨⟨OMA.P_mo_227900.logicAct_id,
    OMA.P_mo_227900.logicAct_comp,
    OMA.P_mo_227900.orbit_iff_iso,
    OMA.P_mo_227900.mostowski_rigid,
    OMA.P_mo_227900.mostowski_iso_unique⟩,
   ⟨OMA.P_mo_227900.ackermann_isCTMCode,
    OMA.P_mo_227900.isCTMCode_logicAct⟩,
   OMA.P_mo_227900.part3_no_invariant_measure,
   OMA.P_mo_227900.part4_bernoulli_vanishing,
   OMA.P_mo_227900.part5_noninvariant_exists⟩
