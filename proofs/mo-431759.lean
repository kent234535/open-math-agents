import OMAStatements.S_mo_431759

/-!
# Complete Proof for `mo-431759`

Proves `OMA.S_mo_431759.main` from first principles (`import Mathlib.Init`, zero `Classical.choice`):
1. Classical Cartier duality = linear duality of finite commutative cocommutative Hopf algebras.
2. Multiplicative formal group coincidence (`x ↦ η_H + x` bijects `IsMultFormalPoint` with `IsGroupLike`).
3. Concrete height-1 coincidence over `𝔽_2`: `dualHopf funF2Hopf ≅ f2TruncPolyHopf` (`μ_2`).
4. Concrete height-2 Lubin–Tate case over `𝔽_4`:
   - `funF4Hopf` and `f4TruncPolyHopf` (`𝔽_4[X]/(X^4)`) are valid commutative cocommutative Hopf algebras;
   - Explicit representability of `IsFaltingsF4DualPoint B` by `f4TruncPolyHopf` for every `CommAlg F4Ring`;
   - `z^8 = z^2` on `dualHopf funF4Hopf` (and `z^2 = 0` on `ker ε`), vs. `X^2 ≠ 0` and `X^8 = 0` in `f4TruncPolyHopf`;
   - No injective ring homomorphism `HopfRingHom F4Ring f4TruncPolyHopf (dualHopf funF4Hopf)`.
-/

namespace OMA.P_mo_431759

open OMA.S_mo_431759

/-! ## Section 1: Ring Algebra and Finite Sums -/

private theorem ring_add_right_neg (k : CommRingK) (a : k.Carrier) :
    k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

private theorem ring_neg_zero (k : CommRingK) : k.neg k.zero = k.zero := by
  have h := k.add_left_neg k.zero
  rw [k.add_zero] at h
  exact h

private theorem ring_neg_add (k : CommRingK) (a b : k.Carrier) :
    k.neg (k.add a b) = k.add (k.neg a) (k.neg b) := by
  have h1 : k.add (k.add a b) (k.add (k.neg a) (k.neg b)) = k.zero := by
    rw [k.add_assoc, ← k.add_assoc b (k.neg a) (k.neg b), k.add_comm b (k.neg a),
        k.add_assoc (k.neg a) b (k.neg b), ring_add_right_neg, k.add_zero, ring_add_right_neg]
  have h2 := congrArg (k.add (k.neg (k.add a b))) h1
  rw [← k.add_assoc, k.add_left_neg, k.zero_add, k.add_zero] at h2
  exact h2.symm

private theorem ring_add_mul (k : CommRingK) (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.mul_add, k.mul_comm c a, k.mul_comm c b]

private theorem ring_mul_zero (k : CommRingK) (a : k.Carrier) :
    k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
    rw [← k.mul_add, k.add_zero]
  have h2 := congrArg (fun z => k.add (k.neg (k.mul a k.zero)) z) h
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
  exact h2

private theorem ring_zero_mul (k : CommRingK) (a : k.Carrier) :
    k.mul k.zero a = k.zero := by
  rw [k.mul_comm, ring_mul_zero]

private theorem ring_mul_neg (k : CommRingK) (a b : k.Carrier) :
    k.mul a (k.neg b) = k.neg (k.mul a b) := by
  have h1 : k.add (k.mul a b) (k.mul a (k.neg b)) = k.zero := by
    rw [← k.mul_add, ring_add_right_neg, ring_mul_zero]
  have h2 := congrArg (k.add (k.neg (k.mul a b))) h1
  rw [← k.add_assoc, k.add_left_neg, k.zero_add, k.add_zero] at h2
  exact h2

private theorem ring_neg_mul (k : CommRingK) (a b : k.Carrier) :
    k.mul (k.neg a) b = k.neg (k.mul a b) := by
  rw [k.mul_comm, ring_mul_neg, k.mul_comm]

private theorem ring_neg_neg (k : CommRingK) (a : k.Carrier) :
    k.neg (k.neg a) = a := by
  have h1 := k.add_left_neg (k.neg a)
  have h2 := congrArg (fun z => k.add z a) h1
  rw [k.add_assoc, k.add_left_neg, k.add_zero, k.zero_add] at h2
  exact h2

private theorem ringSum_congr (k : CommRingK) :
    ∀ {n : Nat} {f g : Fin n → k.Carrier}, (∀ i, f i = g i) → ringSum k f = ringSum k g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [ringSum]
    rw [ringSum_congr k (fun i : Fin n => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem ringSum_add (k : CommRingK) :
    ∀ {n : Nat} (f g : Fin n → k.Carrier),
      ringSum k (fun i => k.add (f i) (g i)) = k.add (ringSum k f) (ringSum k g)
  | 0, _, _ => (k.add_zero k.zero).symm
  | n + 1, f, g => by
    simp only [ringSum]
    rw [ringSum_add k (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                      (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rw [k.add_assoc, k.add_assoc]
    congr 1
    rw [← k.add_assoc, k.add_comm (ringSum k (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        k.add_assoc]

private theorem ringSum_neg (k : CommRingK) :
    ∀ {n : Nat} (f : Fin n → k.Carrier),
      ringSum k (fun i => k.neg (f i)) = k.neg (ringSum k f)
  | 0, _ => (ring_neg_zero k).symm
  | n + 1, f => by
    simp only [ringSum]
    rw [ringSum_neg k (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), ring_neg_add]

private theorem ringSum_zero (k : CommRingK) :
    ∀ {n : Nat}, ringSum k (fun _ : Fin n => k.zero) = k.zero
  | 0 => rfl
  | n + 1 => by simp only [ringSum, ringSum_zero k, k.add_zero]

private theorem ringSum_swap (k : CommRingK) :
    ∀ {m n : Nat} (f : Fin m → Fin n → k.Carrier),
      ringSum k (fun i => ringSum k (fun j => f i j)) =
      ringSum k (fun j => ringSum k (fun i => f i j))
  | 0, _, _ => (ringSum_zero k).symm
  | m + 1, n, f => by
    simp only [ringSum]
    rw [ringSum_swap k (fun (i : Fin m) (j : Fin n) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j),
        ← ringSum_add k]

private theorem alg_map_sum {k : CommRingK} (B : CommAlg k) :
    ∀ {n : Nat} (f : Fin n → k.Carrier),
      B.structMap (ringSum k f) = ringSum B.ring (fun i => B.structMap (f i))
  | 0, _ => B.map_zero
  | n + 1, f => by
    simp only [ringSum, B.map_add, alg_map_sum B (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem ringSum_four (k : CommRingK) (f : Fin 4 → k.Carrier) :
    ringSum k f =
      k.add (k.add (k.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)) (f ⟨2, by decide⟩)) (f ⟨3, by decide⟩) := by
  simp only [ringSum, k.zero_add]

/-! ## Section 2: Part 1 — Classical Cartier Duality = Linear Duality of Hopf Algebras -/

private theorem dualHopf_isCommHopf {k : CommRingK} {n : Nat} (H : FinHopfData k n)
    (hH : IsCommHopf k H) : IsCommHopf k (dualHopf H) where
  mul_assoc a b c r := by
    simp only [dualHopf]
    have h := hH.comul_coassoc r a b c
    calc ringSum k (fun s => k.mul (H.comul s a b) (H.comul r s c))
        = ringSum k (fun s => k.mul (H.comul r s c) (H.comul s a b)) :=
          ringSum_congr k (fun s => k.mul_comm _ _)
      _ = ringSum k (fun s => k.mul (H.comul r a s) (H.comul s b c)) := h
  mul_comm a b r := hH.comul_cocomm r a b
  unit_left a r := by
    simp only [dualHopf]
    have h := hH.counit_left r a
    calc ringSum k (fun s => k.mul (H.counit s) (H.comul r s a))
        = ringSum k (fun s => k.mul (H.comul r s a) (H.counit s)) :=
          ringSum_congr k (fun s => k.mul_comm _ _)
      _ = if r = a then k.one else k.zero := h
      _ = if a = r then k.one else k.zero := by
          by_cases heq : r = a
          · subst heq; simp only [↓reduceIte]
          · have hne : a ≠ r := fun hc => heq hc.symm
            rw [if_neg heq, if_neg hne]
  comul_coassoc r a b c := by
    simp only [dualHopf]
    have h := hH.mul_assoc a b c r
    calc ringSum k (fun s => k.mul (H.mul s c r) (H.mul a b s))
        = ringSum k (fun s => k.mul (H.mul a b s) (H.mul s c r)) :=
          ringSum_congr k (fun s => k.mul_comm _ _)
      _ = ringSum k (fun s => k.mul (H.mul a s r) (H.mul b c s)) := h
      _ = ringSum k (fun s => k.mul (H.mul a s r) (H.mul b c s)) := rfl
  comul_cocomm r a b := hH.mul_comm a b r
  counit_left r a := by
    simp only [dualHopf]
    have h := hH.unit_left a r
    calc ringSum k (fun s => k.mul (H.mul s a r) (H.unit s))
        = ringSum k (fun s => k.mul (H.unit s) (H.mul s a r)) :=
          ringSum_congr k (fun s => k.mul_comm _ _)
      _ = if a = r then k.one else k.zero := h
      _ = if r = a then k.one else k.zero := by
          by_cases heq : a = r
          · subst heq; simp only [↓reduceIte]
          · have hne : r ≠ a := fun hc => heq hc.symm
            rw [if_neg heq, if_neg hne]
  bialg_mul a b p q := by
    simp only [dualHopf]
    have h := hH.bialg_mul p q a b
    calc ringSum k (fun r => k.mul (H.comul r a b) (H.mul p q r))
        = ringSum k (fun r => k.mul (H.mul p q r) (H.comul r a b)) :=
          ringSum_congr k (fun r => k.mul_comm _ _)
      _ = ringSum k (fun p1 => ringSum k (fun p2 => ringSum k (fun q1 => ringSum k (fun q2 =>
            k.mul (k.mul (H.comul p p1 p2) (H.comul q q1 q2))
              (k.mul (H.mul p1 q1 a) (H.mul p2 q2 b)))))) := h
      _ = ringSum k (fun p1 => ringSum k (fun q1 => ringSum k (fun p2 => ringSum k (fun q2 =>
            k.mul (k.mul (H.comul p p1 p2) (H.comul q q1 q2))
              (k.mul (H.mul p1 q1 a) (H.mul p2 q2 b)))))) := by
          apply ringSum_congr k; intro p1
          exact ringSum_swap k _
      _ = ringSum k (fun a1 => ringSum k (fun a2 => ringSum k (fun b1 => ringSum k (fun b2 =>
            k.mul (k.mul (H.mul a1 a2 a) (H.mul b1 b2 b))
              (k.mul (H.comul p a1 b1) (H.comul q a2 b2)))))) := by
          apply ringSum_congr k; intro a1
          apply ringSum_congr k; intro a2
          apply ringSum_congr k; intro b1
          apply ringSum_congr k; intro b2
          exact k.mul_comm _ _
  bialg_unit p q := by
    simp only [dualHopf]
    calc ringSum k (fun r => k.mul (H.counit r) (H.mul p q r))
        = ringSum k (fun r => k.mul (H.mul p q r) (H.counit r)) :=
          ringSum_congr k (fun r => k.mul_comm _ _)
      _ = k.mul (H.counit p) (H.counit q) := hH.bialg_counit_mul p q
  bialg_counit_mul a b := by
    simp only [dualHopf]
    calc ringSum k (fun r => k.mul (H.comul r a b) (H.unit r))
        = ringSum k (fun r => k.mul (H.unit r) (H.comul r a b)) :=
          ringSum_congr k (fun r => k.mul_comm _ _)
      _ = k.mul (H.unit a) (H.unit b) := hH.bialg_unit a b
  bialg_counit_unit := by
    simp only [dualHopf]
    calc ringSum k (fun r => k.mul (H.counit r) (H.unit r))
        = ringSum k (fun r => k.mul (H.unit r) (H.counit r)) :=
          ringSum_congr k (fun r => k.mul_comm _ _)
      _ = k.one := hH.bialg_counit_unit
  antipode_left r t := by
    simp only [dualHopf]
    have h := hH.antipode_left t r
    calc ringSum k (fun a => ringSum k (fun b => ringSum k (fun s =>
            k.mul (H.mul a b r) (k.mul (H.antipode s a) (H.comul t s b)))))
        = ringSum k (fun a => ringSum k (fun s => ringSum k (fun b =>
            k.mul (H.mul a b r) (k.mul (H.antipode s a) (H.comul t s b))))) := by
          apply ringSum_congr k; intro a
          exact ringSum_swap k _
      _ = ringSum k (fun s => ringSum k (fun a => ringSum k (fun b =>
            k.mul (H.mul a b r) (k.mul (H.antipode s a) (H.comul t s b))))) :=
          ringSum_swap k _
      _ = ringSum k (fun s => ringSum k (fun b => ringSum k (fun a =>
            k.mul (H.mul a b r) (k.mul (H.antipode s a) (H.comul t s b))))) := by
          apply ringSum_congr k; intro s
          exact ringSum_swap k _
      _ = ringSum k (fun s => ringSum k (fun b => ringSum k (fun a =>
            k.mul (H.comul t s b) (k.mul (H.antipode s a) (H.mul a b r))))) := by
          apply ringSum_congr k; intro s
          apply ringSum_congr k; intro b
          apply ringSum_congr k; intro a
          rw [← k.mul_assoc, k.mul_comm (k.mul (H.mul a b r) (H.antipode s a)),
              k.mul_comm (H.mul a b r) (H.antipode s a)]
      _ = k.mul (H.counit t) (H.unit r) := h
      _ = k.mul (H.unit r) (H.counit t) := k.mul_comm _ _

private theorem part1_cartier_duality (k : CommRingK) (n : Nat) (H : FinHopfData k n)
    (hH : IsCommHopf k H) :
    IsCommHopf k (dualHopf H) ∧
    dualHopf (dualHopf H) = H ∧
    ∀ (B : CommAlg k) (φ ψ : Fin n → B.ring.Carrier),
      (IsHopfAlgHom (dualHopf H) B φ ↔ IsGroupLike H B φ) ∧
      hopfConvMul (dualHopf H) B φ ψ = hopfAlgMul H B φ ψ := by
  refine ⟨dualHopf_isCommHopf H hH, rfl, fun B φ ψ => ⟨?_, rfl⟩⟩
  constructor
  · intro ⟨hmul, hunit⟩
    exact ⟨fun i j => (hmul i j).symm, hunit⟩
  · intro ⟨hcomul, hcounit⟩
    exact ⟨fun i j => (hcomul i j).symm, hcounit⟩

/-! ## Section 3: Part 2 — Multiplicative Formal Group Coincidence (`x ↦ η_H + x`) -/

private theorem multFormal_to_groupLike {k : CommRingK} {n : Nat} (H : FinHopfData k n)
    (B : CommAlg k) (hH : IsCommHopf k H) (x : Fin n → B.ring.Carrier)
    (hx : IsMultFormalPoint H B x) :
    IsGroupLike H B (fun r => B.ring.add (hopfAlgUnit H B r) (x r)) := by
  refine ⟨?_, ?_⟩
  · intro i j
    have hsplit : ringSum B.ring (fun r =>
          B.ring.mul (B.structMap (H.comul r i j)) (B.ring.add (hopfAlgUnit H B r) (x r))) =
        B.ring.add
          (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (hopfAlgUnit H B r)))
          (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (x r))) := by
      rw [← ringSum_add B.ring]
      exact ringSum_congr B.ring (fun r => B.ring.mul_add _ _ _)
    rw [hsplit, hx.1 i j]
    have hunit : ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (hopfAlgUnit H B r)) =
        B.ring.mul (hopfAlgUnit H B i) (hopfAlgUnit H B j) := by
      unfold hopfAlgUnit
      have h1 : ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (B.structMap (H.unit r))) =
          ringSum B.ring (fun r => B.structMap (k.mul (H.unit r) (H.comul r i j))) := by
        apply ringSum_congr B.ring; intro r
        rw [B.map_mul, B.ring.mul_comm]
      rw [h1, ← alg_map_sum B, hH.bialg_unit i j, B.map_mul]
    rw [hunit]
    -- Expand `(u_i + x_i)(u_j + x_j) = u_i u_j + ((x_i u_j + u_i x_j) + x_i x_j)`
    let ui := hopfAlgUnit H B i
    let uj := hopfAlgUnit H B j
    change B.ring.add (B.ring.mul ui uj)
        (B.ring.add (B.ring.add (B.ring.mul (x i) uj) (B.ring.mul ui (x j))) (B.ring.mul (x i) (x j))) =
      B.ring.mul (B.ring.add ui (x i)) (B.ring.add uj (x j))
    rw [ring_add_mul B.ring, B.ring.mul_add, B.ring.mul_add,
        B.ring.add_assoc (B.ring.mul ui uj),
        ← B.ring.add_assoc (B.ring.mul ui (x j)) (B.ring.mul (x i) uj),
        B.ring.add_comm (B.ring.mul ui (x j)) (B.ring.mul (x i) uj)]
  · have hsplit : ringSum B.ring (fun r =>
          B.ring.mul (B.structMap (H.counit r)) (B.ring.add (hopfAlgUnit H B r) (x r))) =
        B.ring.add
          (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (hopfAlgUnit H B r)))
          (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (x r))) := by
      rw [← ringSum_add B.ring]
      exact ringSum_congr B.ring (fun r => B.ring.mul_add _ _ _)
    rw [hsplit, hx.2, B.ring.add_zero]
    unfold hopfAlgUnit
    have h1 : ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (B.structMap (H.unit r))) =
        ringSum B.ring (fun r => B.structMap (k.mul (H.unit r) (H.counit r))) := by
      apply ringSum_congr B.ring; intro r
      rw [B.map_mul, B.ring.mul_comm]
    rw [h1, ← alg_map_sum B, hH.bialg_counit_unit, B.map_one]

private theorem groupLike_to_multFormal {k : CommRingK} {n : Nat} (H : FinHopfData k n)
    (B : CommAlg k) (hH : IsCommHopf k H) (g : Fin n → B.ring.Carrier)
    (hg : IsGroupLike H B g) :
    IsMultFormalPoint H B (fun r => B.ring.add (g r) (B.ring.neg (hopfAlgUnit H B r))) := by
  refine ⟨?_, ?_⟩
  · intro i j
    have hsplit : ringSum B.ring (fun r =>
          B.ring.mul (B.structMap (H.comul r i j))
            (B.ring.add (g r) (B.ring.neg (hopfAlgUnit H B r)))) =
        B.ring.add
          (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (g r)))
          (B.ring.neg (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (hopfAlgUnit H B r)))) := by
      rw [← ringSum_neg B.ring, ← ringSum_add B.ring]
      apply ringSum_congr B.ring; intro r
      rw [B.ring.mul_add, ring_mul_neg B.ring]
    rw [hsplit, hg.1 i j]
    have hunit : ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (hopfAlgUnit H B r)) =
        B.ring.mul (hopfAlgUnit H B i) (hopfAlgUnit H B j) := by
      unfold hopfAlgUnit
      have h1 : ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (B.structMap (H.unit r))) =
          ringSum B.ring (fun r => B.structMap (k.mul (H.unit r) (H.comul r i j))) := by
        apply ringSum_congr B.ring; intro r
        rw [B.map_mul, B.ring.mul_comm]
      rw [h1, ← alg_map_sum B, hH.bialg_unit i j, B.map_mul]
    rw [hunit]
    let ui := hopfAlgUnit H B i
    let uj := hopfAlgUnit H B j
    let gi := g i
    let gj := g j
    change B.ring.add (B.ring.mul gi gj) (B.ring.neg (B.ring.mul ui uj)) =
      B.ring.add
        (B.ring.add (B.ring.mul (B.ring.add gi (B.ring.neg ui)) uj)
                    (B.ring.mul ui (B.ring.add gj (B.ring.neg uj))))
        (B.ring.mul (B.ring.add gi (B.ring.neg ui)) (B.ring.add gj (B.ring.neg uj)))
    rw [ring_add_mul B.ring, ring_add_mul B.ring, B.ring.mul_add, B.ring.mul_add, B.ring.mul_add,
        ring_neg_mul B.ring, ring_mul_neg B.ring, ring_mul_neg B.ring, ring_neg_mul B.ring,
        ring_neg_mul B.ring, ring_mul_neg B.ring, ring_neg_neg B.ring]
    -- Simplify RHS:
    -- `((gi*uj - ui*uj) + (ui*gj - ui*uj)) + ((gi*gj - gi*uj) + (-ui*gj + ui*uj))`
    have hcancel1 :
        B.ring.add
          (B.ring.add (B.ring.mul gi uj) (B.ring.neg (B.ring.mul ui uj)))
          (B.ring.add (B.ring.mul ui gj) (B.ring.neg (B.ring.mul ui uj))) =
        B.ring.add
          (B.ring.add (B.ring.mul gi uj) (B.ring.mul ui gj))
          (B.ring.add (B.ring.neg (B.ring.mul ui uj)) (B.ring.neg (B.ring.mul ui uj))) := by
      rw [B.ring.add_assoc, B.ring.add_assoc]
      congr 1
      rw [← B.ring.add_assoc (B.ring.neg (B.ring.mul ui uj)) (B.ring.mul ui gj),
          B.ring.add_comm (B.ring.neg (B.ring.mul ui uj)) (B.ring.mul ui gj),
          B.ring.add_assoc]
    have hcancel2 :
        B.ring.add
          (B.ring.add (B.ring.mul gi gj) (B.ring.neg (B.ring.mul gi uj)))
          (B.ring.add (B.ring.neg (B.ring.mul ui gj)) (B.ring.mul ui uj)) =
        B.ring.add
          (B.ring.add (B.ring.mul gi gj) (B.ring.mul ui uj))
          (B.ring.add (B.ring.neg (B.ring.mul gi uj)) (B.ring.neg (B.ring.mul ui gj))) := by
      rw [B.ring.add_assoc, B.ring.add_assoc]
      congr 1
      rw [← B.ring.add_assoc (B.ring.neg (B.ring.mul gi uj)),
          B.ring.add_comm (B.ring.neg (B.ring.mul gi uj)) (B.ring.neg (B.ring.mul ui gj)),
          B.ring.add_assoc, B.ring.add_comm (B.ring.neg (B.ring.mul gi uj)) (B.ring.mul ui uj),
          ← B.ring.add_assoc, B.ring.add_comm (B.ring.neg (B.ring.mul ui gj)) (B.ring.mul ui uj),
          B.ring.add_assoc, B.ring.add_comm (B.ring.neg (B.ring.mul ui gj)) (B.ring.neg (B.ring.mul gi uj))]
    rw [hcancel1, hcancel2]
    let A1 := B.ring.add (B.ring.mul gi uj) (B.ring.mul ui gj)
    let U := B.ring.mul ui uj
    have hnegA1 : B.ring.add (B.ring.neg (B.ring.mul gi uj)) (B.ring.neg (B.ring.mul ui gj)) = B.ring.neg A1 :=
      (ring_neg_add B.ring _ _).symm
    rw [hnegA1]
    -- `((A1 + (-U + -U)) + ((gi*gj + U) + -A1)) = gi*gj + -U`
    calc B.ring.add (B.ring.mul gi gj) (B.ring.neg U)
        = B.ring.add (B.ring.add (B.ring.mul gi gj) (B.ring.neg U)) B.ring.zero :=
          (B.ring.add_zero _).symm
      _ = B.ring.add (B.ring.add (B.ring.mul gi gj) (B.ring.neg U)) (B.ring.add A1 (B.ring.neg A1)) := by
          rw [ring_add_right_neg B.ring]
      _ = B.ring.add (B.ring.add A1 (B.ring.neg U)) (B.ring.add (B.ring.mul gi gj) (B.ring.neg A1)) := by
          rw [B.ring.add_assoc, ← B.ring.add_assoc (B.ring.neg U) A1, B.ring.add_comm (B.ring.neg U) A1,
              B.ring.add_assoc A1 (B.ring.neg U), ← B.ring.add_assoc (B.ring.mul gi gj) A1,
              B.ring.add_comm (B.ring.mul gi gj) A1, B.ring.add_assoc A1 (B.ring.mul gi gj),
              ← B.ring.add_assoc (B.ring.mul gi gj) (B.ring.neg U), B.ring.add_comm (B.ring.mul gi gj) (B.ring.neg U),
              B.ring.add_assoc (B.ring.neg U) (B.ring.mul gi gj),
              ← B.ring.add_assoc A1 (B.ring.neg U)]
      _ = B.ring.add (B.ring.add A1 (B.ring.add (B.ring.neg U) B.ring.zero))
            (B.ring.add (B.ring.mul gi gj) (B.ring.neg A1)) := by
          rw [B.ring.add_zero]
      _ = B.ring.add (B.ring.add A1 (B.ring.add (B.ring.neg U) (B.ring.add (B.ring.neg U) U)))
            (B.ring.add (B.ring.mul gi gj) (B.ring.neg A1)) := by
          rw [B.ring.add_left_neg]
      _ = B.ring.add (B.ring.add A1 (B.ring.add (B.ring.neg U) (B.ring.neg U)))
            (B.ring.add (B.ring.add (B.ring.mul gi gj) U) (B.ring.neg A1)) := by
          rw [← B.ring.add_assoc (B.ring.neg U) (B.ring.neg U) U,
              ← B.ring.add_assoc A1 (B.ring.add (B.ring.neg U) (B.ring.neg U)) U,
              B.ring.add_assoc (B.ring.add A1 (B.ring.add (B.ring.neg U) (B.ring.neg U))) U,
              ← B.ring.add_assoc U (B.ring.mul gi gj) (B.ring.neg A1),
              B.ring.add_comm U (B.ring.mul gi gj)]
  · have hsplit : ringSum B.ring (fun r =>
          B.ring.mul (B.structMap (H.counit r))
            (B.ring.add (g r) (B.ring.neg (hopfAlgUnit H B r)))) =
        B.ring.add
          (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (g r)))
          (B.ring.neg (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (hopfAlgUnit H B r)))) := by
      rw [← ringSum_neg B.ring, ← ringSum_add B.ring]
      apply ringSum_congr B.ring; intro r
      rw [B.ring.mul_add, ring_mul_neg B.ring]
    rw [hsplit, hg.2]
    unfold hopfAlgUnit
    have h1 : ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (B.structMap (H.unit r))) =
        ringSum B.ring (fun r => B.structMap (k.mul (H.unit r) (H.counit r))) := by
      apply ringSum_congr B.ring; intro r
      rw [B.map_mul, B.ring.mul_comm]
    rw [h1, ← alg_map_sum B, hH.bialg_counit_unit, B.map_one, ring_add_right_neg B.ring]

/-! ## Section 4: Part 3 — Concrete Height-1 Coincidence over `𝔽_2` -/

private theorem isCommHopf_funF2 : IsCommHopf F2Ring funF2Hopf where
  mul_assoc := by dsimp only [F2Ring]; decide
  mul_comm := by dsimp only [F2Ring]; decide
  unit_left := by dsimp only [F2Ring]; decide
  comul_coassoc := by dsimp only [F2Ring]; decide
  comul_cocomm := by dsimp only [F2Ring]; decide
  counit_left := by dsimp only [F2Ring]; decide
  bialg_mul := by dsimp only [F2Ring]; decide
  bialg_unit := by dsimp only [F2Ring]; decide
  bialg_counit_mul := by dsimp only [F2Ring]; decide
  bialg_counit_unit := by dsimp only [F2Ring]; decide
  antipode_left := by dsimp only [F2Ring]; decide

private theorem isCommHopf_f2TruncPoly : IsCommHopf F2Ring f2TruncPolyHopf where
  mul_assoc := by dsimp only [F2Ring]; decide
  mul_comm := by dsimp only [F2Ring]; decide
  unit_left := by dsimp only [F2Ring]; decide
  comul_coassoc := by dsimp only [F2Ring]; decide
  comul_cocomm := by dsimp only [F2Ring]; decide
  counit_left := by dsimp only [F2Ring]; decide
  bialg_mul := by dsimp only [F2Ring]; decide
  bialg_unit := by dsimp only [F2Ring]; decide
  bialg_counit_mul := by dsimp only [F2Ring]; decide
  bialg_counit_unit := by dsimp only [F2Ring]; decide
  antipode_left := by dsimp only [F2Ring]; decide

/-- Explicit Hopf algebra isomorphism `(Fun(𝔽_2, 𝔽_2))* ≅ 𝔽_2[X]/(X^2)` (`μ_2`),
sending `e^0 ↦ 1` and `e^1 ↦ 1 + X` (its own inverse over `𝔽_2`). -/
private def f2DualToTruncIso : HopfIso F2Ring (dualHopf funF2Hopf) f2TruncPolyHopf where
  mat i j := if i.val = 0 ∧ j.val = 1 then F2Ring.zero else F2Ring.one
  invMat i j := if i.val = 0 ∧ j.val = 1 then F2Ring.zero else F2Ring.one
  left_inv := by dsimp only [F2Ring]; decide
  right_inv := by dsimp only [F2Ring]; decide
  map_mul := by dsimp only [F2Ring]; decide
  map_unit := by dsimp only [F2Ring]; decide
  map_comul := by dsimp only [F2Ring]; decide
  map_counit := by dsimp only [F2Ring]; decide
  map_antipode := by dsimp only [F2Ring]; decide


/-! ## Section 5: Part 4 — Concrete Height-2 Lubin–Tate Case over `𝔽_4` -/

private theorem fin4_val3 : (3 : Fin 4).val = 3 := rfl

private theorem f4_funF4_mul_sum_right (c : Fin 4 → F4Ring.Carrier) (a q : Fin 4) :
    ringSum F4Ring (fun b : Fin 4 => F4Ring.mul (c b) (funF4Hopf.mul a b q)) =
    if a = q then c q else F4Ring.zero := by
  rw [ringSum_four F4Ring]
  match a, q with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
    simp [funF4Hopf, F4Ring.mul_one, ring_mul_zero F4Ring, F4Ring.add_zero, F4Ring.zero_add]

private theorem f4_funF4_mul_sum_left (a b : Fin 4) (c : Fin 4 → F4Ring.Carrier) :
    ringSum F4Ring (fun r : Fin 4 => F4Ring.mul (funF4Hopf.mul a b r) (c r)) =
    if a = b then c a else F4Ring.zero := by
  rw [ringSum_four F4Ring]
  match a, b with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
    simp [funF4Hopf, F4Ring.one_mul, ring_zero_mul F4Ring, F4Ring.add_zero, F4Ring.zero_add]

private theorem f4_ite_eq_sum (c : Fin 4 → F4Ring.Carrier) (q : Fin 4) :
    ringSum F4Ring (fun a : Fin 4 => if a = q then c a else F4Ring.zero) = c q := by
  rw [ringSum_four F4Ring]
  match q with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ =>
    simp [F4Ring.add_zero, F4Ring.zero_add]

private theorem f4_funF4_bialg_mul_aux (a b p q : Fin 4) :
    ringSum F4Ring (fun r => F4Ring.mul (funF4Hopf.mul a b r) (funF4Hopf.comul r p q)) =
    ringSum F4Ring (fun a1 => ringSum F4Ring (fun a2 => ringSum F4Ring (fun b1 => ringSum F4Ring (fun b2 =>
      F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 a2) (funF4Hopf.comul b b1 b2))
        (F4Ring.mul (funF4Hopf.mul a1 b1 p) (funF4Hopf.mul a2 b2 q)))))) := by
  have hlhs : ringSum F4Ring (fun r => F4Ring.mul (funF4Hopf.mul a b r) (funF4Hopf.comul r p q)) =
      if a = b then funF4Hopf.comul a p q else F4Ring.zero :=
    f4_funF4_mul_sum_left a b (fun r => funF4Hopf.comul r p q)
  have hrhs1 : ∀ a1 a2 b1 : Fin 4,
      ringSum F4Ring (fun b2 =>
        F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 a2) (funF4Hopf.comul b b1 b2))
          (F4Ring.mul (funF4Hopf.mul a1 b1 p) (funF4Hopf.mul a2 b2 q))) =
      if a2 = q then
        F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 q) (funF4Hopf.comul b b1 q))
          (funF4Hopf.mul a1 b1 p)
      else F4Ring.zero := by
    intro a1 a2 b1
    have hre : ringSum F4Ring (fun b2 =>
          F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 a2) (funF4Hopf.comul b b1 b2))
            (F4Ring.mul (funF4Hopf.mul a1 b1 p) (funF4Hopf.mul a2 b2 q))) =
        ringSum F4Ring (fun b2 =>
          F4Ring.mul (F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 a2) (funF4Hopf.comul b b1 b2))
            (funF4Hopf.mul a1 b1 p)) (funF4Hopf.mul a2 b2 q)) := by
      apply ringSum_congr F4Ring; intro b2
      exact (F4Ring.mul_assoc _ _ _).symm
    rw [hre, f4_funF4_mul_sum_right]
    by_cases h : a2 = q
    · subst h; rw [if_pos rfl]
    · rw [if_neg h, if_neg h]
  have hrhs2 : ∀ a1 a2 : Fin 4,
      ringSum F4Ring (fun b1 =>
        if a2 = q then
          F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 q) (funF4Hopf.comul b b1 q))
            (funF4Hopf.mul a1 b1 p)
        else F4Ring.zero) =
      if a2 = q then
        if a1 = p then
          F4Ring.mul (funF4Hopf.comul a p q) (funF4Hopf.comul b p q)
        else F4Ring.zero
      else F4Ring.zero := by
    intro a1 a2
    by_cases h2 : a2 = q
    · rw [if_pos h2]
      have hre : ringSum F4Ring (fun b1 =>
            if a2 = q then
              F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 q) (funF4Hopf.comul b b1 q))
                (funF4Hopf.mul a1 b1 p)
            else F4Ring.zero) =
          ringSum F4Ring (fun b1 =>
            F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 q) (funF4Hopf.comul b b1 q))
              (funF4Hopf.mul a1 b1 p)) := by
        apply ringSum_congr F4Ring; intro b1; rw [if_pos h2]
      rw [hre, f4_funF4_mul_sum_right]
      by_cases h1 : a1 = p
      · subst h1; rw [if_pos rfl]
      · rw [if_neg h1, if_neg h1]
    · rw [if_neg h2]
      have hre2 : ringSum F4Ring (fun b1 : Fin 4 =>
            if a2 = q then
              F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 q) (funF4Hopf.comul b b1 q))
                (funF4Hopf.mul a1 b1 p)
            else F4Ring.zero) =
          ringSum F4Ring (fun _ : Fin 4 => F4Ring.zero) := by
        apply ringSum_congr F4Ring; intro b1; rw [if_neg h2]
      rw [hre2, ringSum_four F4Ring]
      simp [F4Ring.add_zero]
  have hrhs : ringSum F4Ring (fun a1 => ringSum F4Ring (fun a2 => ringSum F4Ring (fun b1 => ringSum F4Ring (fun b2 =>
      F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 a2) (funF4Hopf.comul b b1 b2))
        (F4Ring.mul (funF4Hopf.mul a1 b1 p) (funF4Hopf.mul a2 b2 q)))))) =
      F4Ring.mul (funF4Hopf.comul a p q) (funF4Hopf.comul b p q) := by
    calc ringSum F4Ring (fun a1 => ringSum F4Ring (fun a2 => ringSum F4Ring (fun b1 => ringSum F4Ring (fun b2 =>
            F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 a2) (funF4Hopf.comul b b1 b2))
              (F4Ring.mul (funF4Hopf.mul a1 b1 p) (funF4Hopf.mul a2 b2 q))))))
        = ringSum F4Ring (fun a1 => ringSum F4Ring (fun a2 =>
            if a2 = q then
              if a1 = p then
                F4Ring.mul (funF4Hopf.comul a p q) (funF4Hopf.comul b p q)
              else F4Ring.zero
            else F4Ring.zero)) := by
          apply ringSum_congr F4Ring; intro a1
          apply ringSum_congr F4Ring; intro a2
          have h1 : ringSum F4Ring (fun b1 => ringSum F4Ring (fun b2 =>
              F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 a2) (funF4Hopf.comul b b1 b2))
                (F4Ring.mul (funF4Hopf.mul a1 b1 p) (funF4Hopf.mul a2 b2 q)))) =
            ringSum F4Ring (fun b1 =>
              if a2 = q then
                F4Ring.mul (F4Ring.mul (funF4Hopf.comul a a1 q) (funF4Hopf.comul b b1 q))
                  (funF4Hopf.mul a1 b1 p)
              else F4Ring.zero) := by
            apply ringSum_congr F4Ring; intro b1; exact hrhs1 a1 a2 b1
          exact h1.trans (hrhs2 a1 a2)
      _ = ringSum F4Ring (fun a1 =>
            if a1 = p then
              F4Ring.mul (funF4Hopf.comul a p q) (funF4Hopf.comul b p q)
            else F4Ring.zero) := by
          apply ringSum_congr F4Ring; intro a1
          exact f4_ite_eq_sum (fun _ => if a1 = p then F4Ring.mul (funF4Hopf.comul a p q) (funF4Hopf.comul b p q) else F4Ring.zero) q
      _ = F4Ring.mul (funF4Hopf.comul a p q) (funF4Hopf.comul b p q) :=
          f4_ite_eq_sum (fun _ => F4Ring.mul (funF4Hopf.comul a p q) (funF4Hopf.comul b p q)) p
  rw [hlhs, hrhs]
  dsimp only [funF4Hopf]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    by_cases hpq : f4Add p q = a
    · rw [if_pos hpq, F4Ring.one_mul]
    · rw [if_neg hpq, ring_zero_mul F4Ring]
  · rw [if_neg hab]
    by_cases hpq : f4Add p q = a
    · have hne : f4Add p q ≠ b := fun h => hab (hpq.symm.trans h)
      rw [if_pos hpq, if_neg hne, F4Ring.one_mul]
    · rw [if_neg hpq, ring_zero_mul F4Ring]

private theorem isCommHopf_funF4 : IsCommHopf F4Ring funF4Hopf where
  mul_assoc := by dsimp only [F4Ring]; decide
  mul_comm := by dsimp only [F4Ring]; decide
  unit_left := by dsimp only [F4Ring]; decide
  comul_coassoc := by dsimp only [F4Ring]; decide
  comul_cocomm := by dsimp only [F4Ring]; decide
  counit_left := by dsimp only [F4Ring]; decide
  bialg_mul := f4_funF4_bialg_mul_aux
  bialg_unit := by dsimp only [F4Ring]; decide
  bialg_counit_mul := by dsimp only [F4Ring]; decide
  bialg_counit_unit := by dsimp only [F4Ring]; decide
  antipode_left := by dsimp only [F4Ring]; decide

private theorem f4_trunc_mul_sum_right (c : Fin 4 → F4Ring.Carrier) (a p : Fin 4) :
    ringSum F4Ring (fun b : Fin 4 => F4Ring.mul (c b) (f4TruncPolyHopf.mul a b p)) =
    if _ : a.val ≤ p.val then
      c ⟨p.val - a.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
    else F4Ring.zero := by
  rw [ringSum_four F4Ring]
  match a, p with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
    simp [f4TruncPolyHopf, fin4_val3, F4Ring.mul_one, ring_mul_zero F4Ring, F4Ring.add_zero, F4Ring.zero_add]

private theorem f4_trunc_comul_sum (a a1 : Fin 4) (c : Fin 4 → F4Ring.Carrier) :
    ringSum F4Ring (fun a2 : Fin 4 => F4Ring.mul (f4TruncPolyHopf.comul a a1 a2) (c a2)) =
    if _ : a1.val ≤ a.val then
      F4Ring.mul (f4TruncPolyHopf.comul a a1 ⟨a.val - a1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩)
        (c ⟨a.val - a1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩)
    else F4Ring.zero := by
  rw [ringSum_four F4Ring]
  match a, a1 with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
    simp [f4TruncPolyHopf, f4Binom, fin4_val3, F4Ring.one_mul, ring_zero_mul F4Ring,
          F4Ring.add_zero, F4Ring.zero_add]

private theorem f4_truncPoly_bialg_check (a b p q : Fin 4) :
    ringSum F4Ring (fun r => F4Ring.mul (f4TruncPolyHopf.mul a b r) (f4TruncPolyHopf.comul r p q)) =
    ringSum F4Ring (fun a1 =>
      if _ : a1.val ≤ a.val then
        F4Ring.mul (f4TruncPolyHopf.comul a a1 ⟨a.val - a1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩)
          (if a1.val ≤ p.val ∧ a.val - a1.val ≤ q.val then
            f4TruncPolyHopf.comul b
              ⟨p.val - a1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
              ⟨q.val - (a.val - a1.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
          else F4Ring.zero)
      else F4Ring.zero) := by
  rw [ringSum_four F4Ring, ringSum_four F4Ring]
  match a with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    revert b p q; dsimp only [F4Ring, f4TruncPolyHopf, f4Binom]; decide +revert

private theorem f4_truncPoly_bialg_mul_aux (a b p q : Fin 4) :
    ringSum F4Ring (fun r => F4Ring.mul (f4TruncPolyHopf.mul a b r) (f4TruncPolyHopf.comul r p q)) =
    ringSum F4Ring (fun a1 => ringSum F4Ring (fun a2 => ringSum F4Ring (fun b1 => ringSum F4Ring (fun b2 =>
      F4Ring.mul (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2) (f4TruncPolyHopf.comul b b1 b2))
        (F4Ring.mul (f4TruncPolyHopf.mul a1 b1 p) (f4TruncPolyHopf.mul a2 b2 q)))))) := by
  have hinner : ∀ a1 a2 : Fin 4,
      ringSum F4Ring (fun b1 => ringSum F4Ring (fun b2 =>
        F4Ring.mul (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2) (f4TruncPolyHopf.comul b b1 b2))
          (F4Ring.mul (f4TruncPolyHopf.mul a1 b1 p) (f4TruncPolyHopf.mul a2 b2 q)))) =
      F4Ring.mul (f4TruncPolyHopf.comul a a1 a2)
        (if a1.val ≤ p.val ∧ a2.val ≤ q.val then
          f4TruncPolyHopf.comul b ⟨p.val - a1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
                                  ⟨q.val - a2.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
        else F4Ring.zero) := by
    intro a1 a2
    have hb2 : ∀ b1 : Fin 4,
        ringSum F4Ring (fun b2 =>
          F4Ring.mul (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2) (f4TruncPolyHopf.comul b b1 b2))
            (F4Ring.mul (f4TruncPolyHopf.mul a1 b1 p) (f4TruncPolyHopf.mul a2 b2 q))) =
        if _ : a2.val ≤ q.val then
          F4Ring.mul
            (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2)
              (f4TruncPolyHopf.comul b b1 ⟨q.val - a2.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩))
            (f4TruncPolyHopf.mul a1 b1 p)
        else F4Ring.zero := by
      intro b1
      have hre : ringSum F4Ring (fun b2 =>
            F4Ring.mul (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2) (f4TruncPolyHopf.comul b b1 b2))
              (F4Ring.mul (f4TruncPolyHopf.mul a1 b1 p) (f4TruncPolyHopf.mul a2 b2 q))) =
          ringSum F4Ring (fun b2 =>
            F4Ring.mul
              (F4Ring.mul (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2) (f4TruncPolyHopf.comul b b1 b2))
                (f4TruncPolyHopf.mul a1 b1 p))
              (f4TruncPolyHopf.mul a2 b2 q)) := by
        apply ringSum_congr F4Ring; intro b2
        exact (F4Ring.mul_assoc _ _ _).symm
      rw [hre, f4_trunc_mul_sum_right]
    have hstep : ringSum F4Ring (fun b1 => ringSum F4Ring (fun b2 =>
          F4Ring.mul (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2) (f4TruncPolyHopf.comul b b1 b2))
            (F4Ring.mul (f4TruncPolyHopf.mul a1 b1 p) (f4TruncPolyHopf.mul a2 b2 q)))) =
        ringSum F4Ring (fun b1 =>
          if _ : a2.val ≤ q.val then
            F4Ring.mul
              (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2)
                (f4TruncPolyHopf.comul b b1 ⟨q.val - a2.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩))
              (f4TruncPolyHopf.mul a1 b1 p)
          else F4Ring.zero) := by
      apply ringSum_congr F4Ring; intro b1; exact hb2 b1
    rw [hstep]
    by_cases h2 : a2.val ≤ q.val
    · have hstep2 : ringSum F4Ring (fun b1 =>
            if _ : a2.val ≤ q.val then
              F4Ring.mul
                (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2)
                  (f4TruncPolyHopf.comul b b1 ⟨q.val - a2.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩))
                (f4TruncPolyHopf.mul a1 b1 p)
            else F4Ring.zero) =
          ringSum F4Ring (fun b1 =>
            F4Ring.mul
              (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2)
                (f4TruncPolyHopf.comul b b1 ⟨q.val - a2.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩))
              (f4TruncPolyHopf.mul a1 b1 p)) := by
        apply ringSum_congr F4Ring; intro b1; rw [dif_pos h2]
      rw [hstep2, f4_trunc_mul_sum_right]
      by_cases h1 : a1.val ≤ p.val
      · rw [dif_pos h1, if_pos ⟨h1, h2⟩]
      · rw [dif_neg h1, if_neg (fun h => h1 h.1), ring_mul_zero F4Ring]
    · have hstep2 : ringSum F4Ring (fun b1 =>
            if _ : a2.val ≤ q.val then
              F4Ring.mul
                (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2)
                  (f4TruncPolyHopf.comul b b1 ⟨q.val - a2.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩))
                (f4TruncPolyHopf.mul a1 b1 p)
            else F4Ring.zero) =
          ringSum F4Ring (fun _ : Fin 4 => F4Ring.zero) := by
        apply ringSum_congr F4Ring; intro b1; rw [dif_neg h2]
      rw [hstep2, if_neg (fun h => h2 h.2), ring_mul_zero F4Ring, ringSum_four F4Ring]
      simp [F4Ring.add_zero]
  have hrhs : ringSum F4Ring (fun a1 => ringSum F4Ring (fun a2 => ringSum F4Ring (fun b1 => ringSum F4Ring (fun b2 =>
      F4Ring.mul (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2) (f4TruncPolyHopf.comul b b1 b2))
        (F4Ring.mul (f4TruncPolyHopf.mul a1 b1 p) (f4TruncPolyHopf.mul a2 b2 q)))))) =
      ringSum F4Ring (fun a1 =>
        if _ : a1.val ≤ a.val then
          F4Ring.mul (f4TruncPolyHopf.comul a a1 ⟨a.val - a1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩)
            (if a1.val ≤ p.val ∧ a.val - a1.val ≤ q.val then
              f4TruncPolyHopf.comul b
                ⟨p.val - a1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
                ⟨q.val - (a.val - a1.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
            else F4Ring.zero)
        else F4Ring.zero) := by
    apply ringSum_congr F4Ring; intro a1
    have h1 : ringSum F4Ring (fun a2 => ringSum F4Ring (fun b1 => ringSum F4Ring (fun b2 =>
        F4Ring.mul (F4Ring.mul (f4TruncPolyHopf.comul a a1 a2) (f4TruncPolyHopf.comul b b1 b2))
          (F4Ring.mul (f4TruncPolyHopf.mul a1 b1 p) (f4TruncPolyHopf.mul a2 b2 q))))) =
      ringSum F4Ring (fun a2 =>
        F4Ring.mul (f4TruncPolyHopf.comul a a1 a2)
          (if a1.val ≤ p.val ∧ a2.val ≤ q.val then
            f4TruncPolyHopf.comul b ⟨p.val - a1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
                                    ⟨q.val - a2.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
          else F4Ring.zero)) := by
      apply ringSum_congr F4Ring; intro a2; exact hinner a1 a2
    exact h1.trans (f4_trunc_comul_sum a a1 _)
  rw [hrhs]
  exact f4_truncPoly_bialg_check a b p q

private theorem isCommHopf_f4TruncPoly : IsCommHopf F4Ring f4TruncPolyHopf where
  mul_assoc := by dsimp only [F4Ring]; decide
  mul_comm := by dsimp only [F4Ring]; decide
  unit_left := by dsimp only [F4Ring]; decide
  comul_coassoc := by dsimp only [F4Ring]; decide
  comul_cocomm := by dsimp only [F4Ring]; decide
  counit_left := by dsimp only [F4Ring]; decide
  bialg_mul := f4_truncPoly_bialg_mul_aux
  bialg_unit := by dsimp only [F4Ring]; decide
  bialg_counit_mul := by dsimp only [F4Ring]; decide
  bialg_counit_unit := by dsimp only [F4Ring]; decide
  antipode_left := by dsimp only [F4Ring]; decide

/-- Multiplication in `Fun(𝔽_4, 𝔽_4) ⊗_{𝔽_4} B` is pointwise: `(x * y)_r = x_r * y_r`. -/
private theorem funF4_algMul_eval (B : CommAlg F4Ring) (x y : Fin 4 → B.ring.Carrier) (r : Fin 4) :
    hopfAlgMul funF4Hopf B x y r = B.ring.mul (x r) (y r) := by
  unfold hopfAlgMul
  rw [ringSum_four B.ring]
  simp only [ringSum_four B.ring, funF4Hopf]
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [B.map_one, B.map_zero, B.ring.one_mul, ring_zero_mul B.ring,
          B.ring.add_zero, B.ring.zero_add]

private theorem funF4_algPow4_eval (B : CommAlg F4Ring) (x : Fin 4 → B.ring.Carrier) (r : Fin 4) :
    hopfAlgPow funF4Hopf B x 4 r =
      B.ring.mul (B.ring.mul (B.ring.mul (x r) (x r)) (x r)) (x r) := by
  simp only [hopfAlgPow, funF4_algMul_eval]
  simp only [hopfAlgUnit, funF4Hopf, B.map_one, B.ring.one_mul]

private theorem alg_sum4_delta_eq (B : CommAlg F4Ring) (r0 : Fin 4) (f : Fin 4 → B.ring.Carrier) :
    ringSum B.ring (fun r : Fin 4 =>
      B.ring.mul (B.structMap (if r0 = r then F4Ring.one else F4Ring.zero)) (f r)) = f r0 := by
  rw [ringSum_four B.ring]
  match r0 with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [B.map_one, B.map_zero, B.ring.one_mul, ring_zero_mul B.ring,
          B.ring.add_zero, B.ring.zero_add]

private theorem alg_sum4_truncMul (B : CommAlg F4Ring) (i j : Fin 4) (f : Fin 4 → B.ring.Carrier) :
    ringSum B.ring (fun r : Fin 4 =>
      B.ring.mul (B.structMap (f4TruncPolyHopf.mul i j r)) (f r)) =
    if h : i.val + j.val < 4 then f ⟨i.val + j.val, h⟩ else B.ring.zero := by
  rw [ringSum_four B.ring]
  match i, j with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
    simp [f4TruncPolyHopf, fin4_val3, B.map_one, B.map_zero, B.ring.one_mul,
          ring_zero_mul B.ring, B.ring.add_zero, B.ring.zero_add]

private theorem alg_sum4_truncUnit (B : CommAlg F4Ring) (f : Fin 4 → B.ring.Carrier) :
    ringSum B.ring (fun r : Fin 4 =>
      B.ring.mul (B.structMap (f4TruncPolyHopf.unit r)) (f r)) = f ⟨0, by decide⟩ := by
  rw [ringSum_four B.ring]
  simp [f4TruncPolyHopf, B.map_one, B.map_zero, B.ring.one_mul,
        ring_zero_mul B.ring, B.ring.add_zero]

/-- Explicit representability of Faltings' `A`-Cartier dual `Hom_{𝔽_4-GrpSch_B}((𝔽_4)_B, (𝔾^{LT}[π])_B)`
by the truncated polynomial Hopf algebra `𝔽_4[X]/(X^4)`. -/
private theorem faltings_f4_representable (B : CommAlg F4Ring) :
    ∃ (toAlg : { x : Fin 4 → B.ring.Carrier // IsFaltingsF4DualPoint B x } →
               { φ : Fin 4 → B.ring.Carrier // IsHopfAlgHom f4TruncPolyHopf B φ })
      (ofAlg : { φ : Fin 4 → B.ring.Carrier // IsHopfAlgHom f4TruncPolyHopf B φ } →
               { x : Fin 4 → B.ring.Carrier // IsFaltingsF4DualPoint B x }),
      (∀ x, ofAlg (toAlg x) = x) ∧ (∀ φ, toAlg (ofAlg φ) = φ) := by
  let bPow (b : B.ring.Carrier) : Fin 4 → B.ring.Carrier
    | ⟨0, _⟩ => B.ring.one
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => B.ring.mul b b
    | ⟨3, _⟩ => B.ring.mul (B.ring.mul b b) b
  let toAlg : { x : Fin 4 → B.ring.Carrier // IsFaltingsF4DualPoint B x } →
              { φ : Fin 4 → B.ring.Carrier // IsHopfAlgHom f4TruncPolyHopf B φ } := fun x =>
    ⟨bPow (x.val ⟨1, by decide⟩), by
      let b := x.val ⟨1, by decide⟩
      have hb4 : B.ring.mul (B.ring.mul (B.ring.mul b b) b) b = B.ring.zero := by
        have h := congrFun x.property.2.2.2 ⟨1, by decide⟩
        rw [funF4_algPow4_eval] at h
        exact h
      refine ⟨?_, ?_⟩
      · intro i j
        rw [alg_sum4_truncMul]
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ =>
          exact B.ring.one_mul _
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨0, _⟩ =>
          exact B.ring.mul_one _
        | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => rfl
        | ⟨1, _⟩, ⟨2, _⟩ => exact B.ring.mul_comm _ _
        | ⟨1, _⟩, ⟨3, _⟩ =>
          change B.ring.mul b (B.ring.mul (B.ring.mul b b) b) = B.ring.zero
          rw [B.ring.mul_comm, hb4]
        | ⟨2, _⟩, ⟨2, _⟩ =>
          change B.ring.mul (B.ring.mul b b) (B.ring.mul b b) = B.ring.zero
          rw [← B.ring.mul_assoc, hb4]
        | ⟨2, _⟩, ⟨3, _⟩ =>
          change B.ring.mul (B.ring.mul b b) (B.ring.mul (B.ring.mul b b) b) = B.ring.zero
          rw [← B.ring.mul_assoc (B.ring.mul b b), ← B.ring.mul_assoc (B.ring.mul b b), hb4,
              ring_zero_mul B.ring]
        | ⟨3, _⟩, ⟨1, _⟩ =>
          change B.ring.mul (B.ring.mul (B.ring.mul b b) b) b = B.ring.zero
          exact hb4
        | ⟨3, _⟩, ⟨2, _⟩ =>
          change B.ring.mul (B.ring.mul (B.ring.mul b b) b) (B.ring.mul b b) = B.ring.zero
          rw [← B.ring.mul_assoc, hb4, ring_zero_mul B.ring]
        | ⟨3, _⟩, ⟨3, _⟩ =>
          change B.ring.mul (B.ring.mul (B.ring.mul b b) b) (B.ring.mul (B.ring.mul b b) b) = B.ring.zero
          rw [← B.ring.mul_assoc (B.ring.mul (B.ring.mul b b) b),
              ← B.ring.mul_assoc (B.ring.mul (B.ring.mul b b) b),
              hb4, ring_zero_mul B.ring, ring_zero_mul B.ring]
      · rw [alg_sum4_truncUnit]⟩
  let ofAlg : { φ : Fin 4 → B.ring.Carrier // IsHopfAlgHom f4TruncPolyHopf B φ } →
              { x : Fin 4 → B.ring.Carrier // IsFaltingsF4DualPoint B x } := fun φ =>
    ⟨fun a => B.ring.mul (B.structMap a) (φ.val ⟨1, by decide⟩), by
      let b := φ.val ⟨1, by decide⟩
      have hφ2 : φ.val ⟨2, by decide⟩ = B.ring.mul b b := by
        have h := φ.property.1 ⟨1, by decide⟩ ⟨1, by decide⟩
        rw [alg_sum4_truncMul] at h
        exact h.symm
      have hφ3 : φ.val ⟨3, by decide⟩ = B.ring.mul (B.ring.mul b b) b := by
        have h := φ.property.1 ⟨2, by decide⟩ ⟨1, by decide⟩
        rw [alg_sum4_truncMul] at h
        rw [hφ2] at h
        exact h.symm
      have hb4 : B.ring.mul (B.ring.mul (B.ring.mul b b) b) b = B.ring.zero := by
        have h := φ.property.1 ⟨3, by decide⟩ ⟨1, by decide⟩
        rw [alg_sum4_truncMul] at h
        rw [hφ3] at h
        exact h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hc : ringSum B.ring (fun r : Fin 4 =>
            B.ring.mul (B.structMap (funF4Hopf.counit r)) (B.ring.mul (B.structMap r) b)) =
          B.ring.mul (B.structMap F4Ring.zero) b := by
          have hsym : ringSum B.ring (fun r : Fin 4 =>
              B.ring.mul (B.structMap (funF4Hopf.counit r)) (B.ring.mul (B.structMap r) b)) =
            ringSum B.ring (fun r : Fin 4 =>
              B.ring.mul (B.structMap (if (⟨0, by decide⟩ : Fin 4) = r then F4Ring.one else F4Ring.zero))
                (B.ring.mul (B.structMap r) b)) := by
            apply ringSum_congr B.ring; intro r
            dsimp only [funF4Hopf]
            match r with
            | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
          exact hsym.trans (alg_sum4_delta_eq B F4Ring.zero (fun r => B.ring.mul (B.structMap r) b))
        rw [hc, B.map_zero, ring_zero_mul B.ring]
      · intro i j
        have hsum : ringSum B.ring (fun r : Fin 4 =>
              B.ring.mul (B.structMap (funF4Hopf.comul r i j))
                (B.ring.mul (B.structMap r) b)) =
            B.ring.mul (B.structMap (f4Add i j)) b := by
          dsimp only [funF4Hopf]
          exact alg_sum4_delta_eq B (f4Add i j) (fun r => B.ring.mul (B.structMap r) b)
        have hadd : B.ring.mul (B.structMap (f4Add i j)) b =
            B.ring.add (B.ring.mul (B.ring.mul (B.structMap i) b) (B.structMap (funF4Hopf.unit j)))
                       (B.ring.mul (B.structMap (funF4Hopf.unit i)) (B.ring.mul (B.structMap j) b)) := by
          simp only [funF4Hopf, B.map_one, B.ring.mul_one, B.ring.one_mul]
          have hma : B.structMap (f4Add i j) = B.ring.add (B.structMap i) (B.structMap j) :=
            B.map_add i j
          rw [hma, ring_add_mul B.ring]
        exact hsum.trans hadd
      · intro c a
        dsimp only
        have hmm : B.structMap (f4Mul c a) = B.ring.mul (B.structMap c) (B.structMap a) :=
          B.map_mul c a
        exact (congrArg (fun t => B.ring.mul t b) hmm).trans (B.ring.mul_assoc _ _ _)
      · funext a
        rw [funF4_algPow4_eval]
        have ha : B.ring.mul (B.ring.mul (B.ring.mul (B.ring.mul (B.structMap a) b)
            (B.ring.mul (B.structMap a) b)) (B.ring.mul (B.structMap a) b))
            (B.ring.mul (B.structMap a) b) =
            B.ring.mul (B.ring.mul (B.ring.mul (B.ring.mul (B.structMap a) (B.structMap a))
              (B.structMap a)) (B.structMap a))
              (B.ring.mul (B.ring.mul (B.ring.mul b b) b) b) := by
          let sa := B.structMap a
          have hpair : B.ring.mul (B.ring.mul sa b) (B.ring.mul sa b) =
              B.ring.mul (B.ring.mul sa sa) (B.ring.mul b b) := by
            rw [B.ring.mul_assoc sa b, ← B.ring.mul_assoc b sa b, B.ring.mul_comm b sa,
                B.ring.mul_assoc sa b b, ← B.ring.mul_assoc sa sa]
          change B.ring.mul (B.ring.mul (B.ring.mul (B.ring.mul sa b) (B.ring.mul sa b)) (B.ring.mul sa b)) (B.ring.mul sa b) = _
          rw [B.ring.mul_assoc _ (B.ring.mul sa b) (B.ring.mul sa b), hpair]
          rw [B.ring.mul_assoc (B.ring.mul sa sa) (B.ring.mul b b),
              ← B.ring.mul_assoc (B.ring.mul b b) (B.ring.mul sa sa),
              B.ring.mul_comm (B.ring.mul b b) (B.ring.mul sa sa),
              B.ring.mul_assoc (B.ring.mul sa sa) (B.ring.mul b b),
              ← B.ring.mul_assoc (B.ring.mul sa sa) (B.ring.mul sa sa),
              ← B.ring.mul_assoc (B.ring.mul sa sa) sa sa,
              ← B.ring.mul_assoc (B.ring.mul b b) b b]
        rw [ha, hb4, ring_mul_zero B.ring]⟩
  refine ⟨toAlg, ofAlg, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext a
    change B.ring.mul (B.structMap a) (x.val ⟨1, by decide⟩) = x.val a
    have hact := x.property.2.2.1 a ⟨1, by decide⟩
    have ha1 : f4Mul a ⟨1, by decide⟩ = a := F4Ring.mul_one a
    rw [ha1] at hact
    exact hact.symm
  · intro φ
    apply Subtype.ext
    funext i
    have h1 : B.ring.mul (B.structMap F4Ring.one) (φ.val ⟨1, by decide⟩) = φ.val ⟨1, by decide⟩ := by
      rw [B.map_one, B.ring.one_mul]
    have h0 : φ.val ⟨0, by decide⟩ = B.ring.one := by
      have hu := φ.property.2
      rw [alg_sum4_truncUnit] at hu
      exact hu
    have h2 : φ.val ⟨2, by decide⟩ = B.ring.mul (φ.val ⟨1, by decide⟩) (φ.val ⟨1, by decide⟩) := by
      have hm := φ.property.1 ⟨1, by decide⟩ ⟨1, by decide⟩
      rw [alg_sum4_truncMul] at hm
      exact hm.symm
    have h3 : φ.val ⟨3, by decide⟩ =
        B.ring.mul (B.ring.mul (φ.val ⟨1, by decide⟩) (φ.val ⟨1, by decide⟩)) (φ.val ⟨1, by decide⟩) := by
      have hm := φ.property.1 ⟨2, by decide⟩ ⟨1, by decide⟩
      rw [alg_sum4_truncMul] at hm
      rw [h2] at hm
      exact hm.symm
    match i with
    | ⟨0, _⟩ => exact h0.symm
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ =>
      change B.ring.mul (B.ring.mul (B.structMap F4Ring.one) (φ.val ⟨1, by decide⟩))
                        (B.ring.mul (B.structMap F4Ring.one) (φ.val ⟨1, by decide⟩)) = φ.val ⟨2, by decide⟩
      rw [h1, h2]
    | ⟨3, _⟩ =>
      change B.ring.mul (B.ring.mul (B.ring.mul (B.structMap F4Ring.one) (φ.val ⟨1, by decide⟩))
                                    (B.ring.mul (B.structMap F4Ring.one) (φ.val ⟨1, by decide⟩)))
                        (B.ring.mul (B.structMap F4Ring.one) (φ.val ⟨1, by decide⟩)) = φ.val ⟨3, by decide⟩
      rw [h1, h3]

/-- Explicit convolution formula for multiplication in `dualHopf funF4Hopf` (`𝔽_4[𝔽_4]`). -/
private theorem dualF4_mul_eval (u v : Fin 4 → F4Ring.Carrier) (r : Fin 4) :
    hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) u v r =
      F4Ring.add
        (F4Ring.add (F4Ring.mul (u ⟨0, by decide⟩) (v (f4Add r ⟨0, by decide⟩)))
                    (F4Ring.mul (u ⟨1, by decide⟩) (v (f4Add r ⟨1, by decide⟩))))
        (F4Ring.add (F4Ring.mul (u ⟨2, by decide⟩) (v (f4Add r ⟨2, by decide⟩)))
                    (F4Ring.mul (u ⟨3, by decide⟩) (v (f4Add r ⟨3, by decide⟩)))) := by
  dsimp only [hopfAlgMul, selfAlg]
  rw [ringSum_four F4Ring]
  simp only [ringSum_four F4Ring, dualHopf, funF4Hopf]
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [f4Add, F4Ring.one_mul, ring_zero_mul F4Ring, F4Ring.add_zero, F4Ring.zero_add,
          F4Ring.add_assoc]

private theorem f4_sq_sum_eq (a0 a1 a2 a3 : Fin 4) :
    F4Ring.add (F4Ring.add (F4Ring.mul a0 a0) (F4Ring.mul a1 a1))
               (F4Ring.add (F4Ring.mul a2 a2) (F4Ring.mul a3 a3)) =
    F4Ring.mul (F4Ring.add (F4Ring.add (F4Ring.add a0 a1) a2) a3)
               (F4Ring.add (F4Ring.add (F4Ring.add a0 a1) a2) a3) := by
  revert a0 a1 a2 a3
  dsimp only [F4Ring]
  decide

private theorem f4_cross_zero (a b c d : Fin 4) :
    F4Ring.add (F4Ring.add (F4Ring.mul a b) (F4Ring.mul b a))
               (F4Ring.add (F4Ring.mul c d) (F4Ring.mul d c)) = F4Ring.zero := by
  revert a b c d
  dsimp only [F4Ring]
  decide

private theorem dualF4_mul_unit_left (z : Fin 4 → F4Ring.Carrier) :
    hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
      (hopfAlgUnit (dualHopf funF4Hopf) (selfAlg F4Ring)) z = z := by
  funext r
  refine (dualF4_mul_eval (hopfAlgUnit (dualHopf funF4Hopf) (selfAlg F4Ring)) z r).trans ?_
  dsimp only [hopfAlgUnit, dualHopf, funF4Hopf, selfAlg]
  simp [F4Ring.one_mul, ring_zero_mul F4Ring, F4Ring.add_zero]
  have hr0 : f4Add r 0 = r := F4Ring.add_zero r
  rw [hr0]

private theorem dualF4_mul_unit_right (y : Fin 4 → F4Ring.Carrier) :
    hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
      y (hopfAlgUnit (dualHopf funF4Hopf) (selfAlg F4Ring)) = y := by
  funext r
  refine (dualF4_mul_eval y (hopfAlgUnit (dualHopf funF4Hopf) (selfAlg F4Ring)) r).trans ?_
  dsimp only [hopfAlgUnit, dualHopf, funF4Hopf, selfAlg]
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [f4Add, F4Ring.mul_one, ring_mul_zero F4Ring, F4Ring.add_zero, F4Ring.zero_add]

/-- In `dualHopf funF4Hopf` (`𝔽_4[𝔽_4]`), the square of any element `z` is a scalar multiple of `e^0`:
`z^2 = (z_0 + z_1 + z_2 + z_3)^2 · e^0`. -/
private theorem dualF4_sq_scalar (z : Fin 4 → F4Ring.Carrier) :
    let s : F4Ring.Carrier :=
      F4Ring.mul (F4Ring.add (F4Ring.add (F4Ring.add (z ⟨0, by decide⟩) (z ⟨1, by decide⟩))
                                         (z ⟨2, by decide⟩)) (z ⟨3, by decide⟩))
                 (F4Ring.add (F4Ring.add (F4Ring.add (z ⟨0, by decide⟩) (z ⟨1, by decide⟩))
                                         (z ⟨2, by decide⟩)) (z ⟨3, by decide⟩))
    hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2 =
      fun r => if r.val = 0 then s else F4Ring.zero := by
  intro s
  have h1 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 1 = z := dualF4_mul_unit_left z
  change hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
    (hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 1) z = _
  rw [h1]
  funext r
  refine (dualF4_mul_eval z z r).trans ?_
  match r with
  | ⟨0, _⟩ =>
    dsimp only [f4Add]
    exact f4_sq_sum_eq (z ⟨0, by decide⟩) (z ⟨1, by decide⟩) (z ⟨2, by decide⟩) (z ⟨3, by decide⟩)
  | ⟨1, _⟩ =>
    dsimp only [f4Add]
    exact f4_cross_zero (z ⟨0, by decide⟩) (z ⟨1, by decide⟩) (z ⟨2, by decide⟩) (z ⟨3, by decide⟩)
  | ⟨2, _⟩ =>
    dsimp only [f4Add]
    have hre : F4Ring.add (F4Ring.add (F4Ring.mul (z ⟨0, by decide⟩) (z ⟨2, by decide⟩))
                                      (F4Ring.mul (z ⟨1, by decide⟩) (z ⟨3, by decide⟩)))
                          (F4Ring.add (F4Ring.mul (z ⟨2, by decide⟩) (z ⟨0, by decide⟩))
                                      (F4Ring.mul (z ⟨3, by decide⟩) (z ⟨1, by decide⟩))) =
               F4Ring.add (F4Ring.add (F4Ring.mul (z ⟨0, by decide⟩) (z ⟨2, by decide⟩))
                                      (F4Ring.mul (z ⟨2, by decide⟩) (z ⟨0, by decide⟩)))
                          (F4Ring.add (F4Ring.mul (z ⟨1, by decide⟩) (z ⟨3, by decide⟩))
                                      (F4Ring.mul (z ⟨3, by decide⟩) (z ⟨1, by decide⟩))) := by
      rw [F4Ring.add_assoc, ← F4Ring.add_assoc (F4Ring.mul (z ⟨1, by decide⟩) (z ⟨3, by decide⟩)),
          F4Ring.add_comm (F4Ring.mul (z ⟨1, by decide⟩) (z ⟨3, by decide⟩)) (F4Ring.mul (z ⟨2, by decide⟩) (z ⟨0, by decide⟩)),
          F4Ring.add_assoc (F4Ring.mul (z ⟨2, by decide⟩) (z ⟨0, by decide⟩)), ← F4Ring.add_assoc]
    exact hre.trans (f4_cross_zero (z ⟨0, by decide⟩) (z ⟨2, by decide⟩) (z ⟨1, by decide⟩) (z ⟨3, by decide⟩))
  | ⟨3, _⟩ =>
    dsimp only [f4Add]
    have hre : F4Ring.add (F4Ring.add (F4Ring.mul (z ⟨0, by decide⟩) (z ⟨3, by decide⟩))
                                      (F4Ring.mul (z ⟨1, by decide⟩) (z ⟨2, by decide⟩)))
                          (F4Ring.add (F4Ring.mul (z ⟨2, by decide⟩) (z ⟨1, by decide⟩))
                                      (F4Ring.mul (z ⟨3, by decide⟩) (z ⟨0, by decide⟩))) =
               F4Ring.add (F4Ring.add (F4Ring.mul (z ⟨0, by decide⟩) (z ⟨3, by decide⟩))
                                      (F4Ring.mul (z ⟨3, by decide⟩) (z ⟨0, by decide⟩)))
                          (F4Ring.add (F4Ring.mul (z ⟨1, by decide⟩) (z ⟨2, by decide⟩))
                                      (F4Ring.mul (z ⟨2, by decide⟩) (z ⟨1, by decide⟩))) := by
      rw [F4Ring.add_assoc, F4Ring.add_comm (F4Ring.mul (z ⟨2, by decide⟩) (z ⟨1, by decide⟩)),
          ← F4Ring.add_assoc (F4Ring.mul (z ⟨1, by decide⟩) (z ⟨2, by decide⟩)),
          F4Ring.add_comm (F4Ring.mul (z ⟨1, by decide⟩) (z ⟨2, by decide⟩)) (F4Ring.mul (z ⟨3, by decide⟩) (z ⟨0, by decide⟩)),
          F4Ring.add_assoc (F4Ring.mul (z ⟨3, by decide⟩) (z ⟨0, by decide⟩)), ← F4Ring.add_assoc]
    exact hre.trans (f4_cross_zero (z ⟨0, by decide⟩) (z ⟨3, by decide⟩) (z ⟨1, by decide⟩) (z ⟨2, by decide⟩))

private theorem dualF4_mul_assoc (u v w : Fin 4 → F4Ring.Carrier) :
    hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
      (hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) u v) w =
    hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
      u (hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) v w) := by
  funext r
  have hH := (dualHopf_isCommHopf funF4Hopf isCommHopf_funF4).mul_assoc
  simp only [hopfAlgMul, selfAlg]
  have hdist : ∀ {m : Nat} (g : Fin m → F4Ring.Carrier) (d : F4Ring.Carrier),
      F4Ring.mul (ringSum F4Ring g) d = ringSum F4Ring (fun i => F4Ring.mul (g i) d) := by
    intro m g d
    induction m with
    | zero => exact ring_zero_mul F4Ring d
    | succ m' ihm => simp only [ringSum, ring_add_mul F4Ring, ihm]
  have hdistL : ∀ {m : Nat} (d : F4Ring.Carrier) (g : Fin m → F4Ring.Carrier),
      F4Ring.mul d (ringSum F4Ring g) = ringSum F4Ring (fun i => F4Ring.mul d (g i)) := by
    intro m d g
    rw [F4Ring.mul_comm, hdist]
    exact ringSum_congr F4Ring (fun i => F4Ring.mul_comm _ _)
  have hlhs : ringSum F4Ring (fun s => ringSum F4Ring (fun c =>
        F4Ring.mul ((dualHopf funF4Hopf).mul s c r)
          (F4Ring.mul (ringSum F4Ring (fun a => ringSum F4Ring (fun b =>
            F4Ring.mul ((dualHopf funF4Hopf).mul a b s) (F4Ring.mul (u a) (v b))))) (w c)))) =
      ringSum F4Ring (fun a => ringSum F4Ring (fun b => ringSum F4Ring (fun c =>
        F4Ring.mul (ringSum F4Ring (fun s => F4Ring.mul ((dualHopf funF4Hopf).mul a b s)
          ((dualHopf funF4Hopf).mul s c r)))
          (F4Ring.mul (F4Ring.mul (u a) (v b)) (w c))))) := by
    calc ringSum F4Ring (fun s => ringSum F4Ring (fun c =>
            F4Ring.mul ((dualHopf funF4Hopf).mul s c r)
              (F4Ring.mul (ringSum F4Ring (fun a => ringSum F4Ring (fun b =>
                F4Ring.mul ((dualHopf funF4Hopf).mul a b s) (F4Ring.mul (u a) (v b))))) (w c))))
        = ringSum F4Ring (fun s => ringSum F4Ring (fun c => ringSum F4Ring (fun a => ringSum F4Ring (fun b =>
            F4Ring.mul (F4Ring.mul ((dualHopf funF4Hopf).mul a b s) ((dualHopf funF4Hopf).mul s c r))
              (F4Ring.mul (F4Ring.mul (u a) (v b)) (w c)))))) := by
          apply ringSum_congr F4Ring; intro s
          apply ringSum_congr F4Ring; intro c
          rw [hdist, hdistL]
          apply ringSum_congr F4Ring; intro a
          rw [hdist, hdistL]
          apply ringSum_congr F4Ring; intro b
          rw [F4Ring.mul_assoc ((dualHopf funF4Hopf).mul a b s) (F4Ring.mul (u a) (v b)) (w c),
              ← F4Ring.mul_assoc ((dualHopf funF4Hopf).mul s c r) ((dualHopf funF4Hopf).mul a b s),
              F4Ring.mul_comm ((dualHopf funF4Hopf).mul s c r) ((dualHopf funF4Hopf).mul a b s)]
      _ = ringSum F4Ring (fun s => ringSum F4Ring (fun a => ringSum F4Ring (fun c => ringSum F4Ring (fun b =>
            F4Ring.mul (F4Ring.mul ((dualHopf funF4Hopf).mul a b s) ((dualHopf funF4Hopf).mul s c r))
              (F4Ring.mul (F4Ring.mul (u a) (v b)) (w c)))))) := by
          apply ringSum_congr F4Ring; intro s; exact ringSum_swap F4Ring _
      _ = ringSum F4Ring (fun a => ringSum F4Ring (fun s => ringSum F4Ring (fun c => ringSum F4Ring (fun b =>
            F4Ring.mul (F4Ring.mul ((dualHopf funF4Hopf).mul a b s) ((dualHopf funF4Hopf).mul s c r))
              (F4Ring.mul (F4Ring.mul (u a) (v b)) (w c)))))) := ringSum_swap F4Ring _
      _ = ringSum F4Ring (fun a => ringSum F4Ring (fun s => ringSum F4Ring (fun b => ringSum F4Ring (fun c =>
            F4Ring.mul (F4Ring.mul ((dualHopf funF4Hopf).mul a b s) ((dualHopf funF4Hopf).mul s c r))
              (F4Ring.mul (F4Ring.mul (u a) (v b)) (w c)))))) := by
          apply ringSum_congr F4Ring; intro a
          apply ringSum_congr F4Ring; intro s; exact ringSum_swap F4Ring _
      _ = ringSum F4Ring (fun a => ringSum F4Ring (fun b => ringSum F4Ring (fun s => ringSum F4Ring (fun c =>
            F4Ring.mul (F4Ring.mul ((dualHopf funF4Hopf).mul a b s) ((dualHopf funF4Hopf).mul s c r))
              (F4Ring.mul (F4Ring.mul (u a) (v b)) (w c)))))) := by
          apply ringSum_congr F4Ring; intro a; exact ringSum_swap F4Ring _
      _ = ringSum F4Ring (fun a => ringSum F4Ring (fun b => ringSum F4Ring (fun c => ringSum F4Ring (fun s =>
            F4Ring.mul (F4Ring.mul ((dualHopf funF4Hopf).mul a b s) ((dualHopf funF4Hopf).mul s c r))
              (F4Ring.mul (F4Ring.mul (u a) (v b)) (w c)))))) := by
          apply ringSum_congr F4Ring; intro a
          apply ringSum_congr F4Ring; intro b; exact ringSum_swap F4Ring _
      _ = _ := by
          apply ringSum_congr F4Ring; intro a
          apply ringSum_congr F4Ring; intro b
          apply ringSum_congr F4Ring; intro c
          exact (hdist _ _).symm
  have hrhs : ringSum F4Ring (fun a => ringSum F4Ring (fun s =>
        F4Ring.mul ((dualHopf funF4Hopf).mul a s r)
          (F4Ring.mul (u a) (ringSum F4Ring (fun b => ringSum F4Ring (fun c =>
            F4Ring.mul ((dualHopf funF4Hopf).mul b c s) (F4Ring.mul (v b) (w c)))))))) =
      ringSum F4Ring (fun a => ringSum F4Ring (fun b => ringSum F4Ring (fun c =>
        F4Ring.mul (ringSum F4Ring (fun s => F4Ring.mul ((dualHopf funF4Hopf).mul a s r)
          ((dualHopf funF4Hopf).mul b c s)))
          (F4Ring.mul (F4Ring.mul (u a) (v b)) (w c))))) := by
    calc ringSum F4Ring (fun a => ringSum F4Ring (fun s =>
            F4Ring.mul ((dualHopf funF4Hopf).mul a s r)
              (F4Ring.mul (u a) (ringSum F4Ring (fun b => ringSum F4Ring (fun c =>
                F4Ring.mul ((dualHopf funF4Hopf).mul b c s) (F4Ring.mul (v b) (w c))))))))
        = ringSum F4Ring (fun a => ringSum F4Ring (fun s => ringSum F4Ring (fun b => ringSum F4Ring (fun c =>
            F4Ring.mul (F4Ring.mul ((dualHopf funF4Hopf).mul a s r) ((dualHopf funF4Hopf).mul b c s))
              (F4Ring.mul (F4Ring.mul (u a) (v b)) (w c)))))) := by
          apply ringSum_congr F4Ring; intro a
          apply ringSum_congr F4Ring; intro s
          rw [hdistL, hdistL]
          apply ringSum_congr F4Ring; intro b
          rw [hdistL, hdistL]
          apply ringSum_congr F4Ring; intro c
          rw [← F4Ring.mul_assoc (u a), F4Ring.mul_comm (u a) ((dualHopf funF4Hopf).mul b c s),
              F4Ring.mul_assoc ((dualHopf funF4Hopf).mul b c s) (u a),
              ← F4Ring.mul_assoc ((dualHopf funF4Hopf).mul a s r),
              F4Ring.mul_assoc (u a) (v b) (w c)]
      _ = ringSum F4Ring (fun a => ringSum F4Ring (fun b => ringSum F4Ring (fun s => ringSum F4Ring (fun c =>
            F4Ring.mul (F4Ring.mul ((dualHopf funF4Hopf).mul a s r) ((dualHopf funF4Hopf).mul b c s))
              (F4Ring.mul (F4Ring.mul (u a) (v b)) (w c)))))) := by
          apply ringSum_congr F4Ring; intro a; exact ringSum_swap F4Ring _
      _ = ringSum F4Ring (fun a => ringSum F4Ring (fun b => ringSum F4Ring (fun c => ringSum F4Ring (fun s =>
            F4Ring.mul (F4Ring.mul ((dualHopf funF4Hopf).mul a s r) ((dualHopf funF4Hopf).mul b c s))
              (F4Ring.mul (F4Ring.mul (u a) (v b)) (w c)))))) := by
          apply ringSum_congr F4Ring; intro a
          apply ringSum_congr F4Ring; intro b; exact ringSum_swap F4Ring _
      _ = _ := by
          apply ringSum_congr F4Ring; intro a
          apply ringSum_congr F4Ring; intro b
          apply ringSum_congr F4Ring; intro c
          exact (hdist _ _).symm
  rw [hlhs, hrhs]
  apply ringSum_congr F4Ring; intro a
  apply ringSum_congr F4Ring; intro b
  apply ringSum_congr F4Ring; intro c
  rw [hH a b c r]

private theorem dualF4_pow_add (m n : Nat) (x : Fin 4 → F4Ring.Carrier) :
    hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) x (m + n) =
    hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
      (hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) x m)
      (hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) x n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, hopfAlgPow]
    exact (dualF4_mul_unit_right _).symm
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [hopfAlgPow]
    rw [ih]
    exact dualF4_mul_assoc _ _ _

private theorem dualF4_pow8_eq_pow2 (z : Fin 4 → F4Ring.Carrier) :
    hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 8 =
    hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2 := by
  have hmul_scalar : ∀ (c : F4Ring.Carrier) (w : Fin 4 → F4Ring.Carrier),
      hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) (fun r => if r.val = 0 then c else F4Ring.zero) w =
      fun r => F4Ring.mul c (w r) := by
    intro c w
    funext r
    have hm := dualF4_mul_eval (fun r => if r.val = 0 then c else F4Ring.zero) w r
    exact hm.trans (by
      simp [ring_zero_mul F4Ring, F4Ring.add_zero]
      have hr0 : f4Add r 0 = r := F4Ring.add_zero r
      rw [hr0])
  have hsq := dualF4_sq_scalar z
  dsimp only at hsq
  let s : F4Ring.Carrier :=
    F4Ring.mul (F4Ring.add (F4Ring.add (F4Ring.add (z ⟨0, by decide⟩) (z ⟨1, by decide⟩))
                                       (z ⟨2, by decide⟩)) (z ⟨3, by decide⟩))
               (F4Ring.add (F4Ring.add (F4Ring.add (z ⟨0, by decide⟩) (z ⟨1, by decide⟩))
                                       (z ⟨2, by decide⟩)) (z ⟨3, by decide⟩))
  have h4 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 4 =
      fun r => if r.val = 0 then F4Ring.mul s s else F4Ring.zero := by
    have h := dualF4_pow_add 2 2 z
    have hs := hmul_scalar s (fun r => if r.val = 0 then s else F4Ring.zero)
    rw [h, hsq]
    exact hs.trans (by
      funext r
      by_cases hr : r.val = 0
      · rw [if_pos hr, if_pos hr]
      · rw [if_neg hr, if_neg hr]; exact ring_mul_zero F4Ring s)
  have h8 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 8 =
      fun r => if r.val = 0 then F4Ring.mul (F4Ring.mul s s) (F4Ring.mul s s) else F4Ring.zero := by
    have h := dualF4_pow_add 4 4 z
    have hs := hmul_scalar (F4Ring.mul s s) (fun r => if r.val = 0 then F4Ring.mul s s else F4Ring.zero)
    rw [h, h4]
    exact hs.trans (by
      funext r
      by_cases hr : r.val = 0
      · rw [if_pos hr, if_pos hr]
      · rw [if_neg hr, if_neg hr]; exact ring_mul_zero F4Ring (F4Ring.mul s s))
  have hfrob : ∀ c : F4Ring.Carrier, F4Ring.mul (F4Ring.mul c c) (F4Ring.mul c c) = c := by
    dsimp only [F4Ring]; decide
  rw [h8, hfrob s, ← hsq]

private theorem dualF4_aug_sq_zero (z : Fin 4 → F4Ring.Carrier)
    (haug : ringSum F4Ring (fun r => F4Ring.mul ((dualHopf funF4Hopf).counit r) (z r)) = F4Ring.zero) :
    hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2 = (fun _ => F4Ring.zero) := by
  have hsq := dualF4_sq_scalar z
  dsimp only at hsq
  rw [hsq]
  rw [ringSum_four F4Ring] at haug
  simp only [dualHopf, funF4Hopf, F4Ring.one_mul] at haug
  rw [haug, ring_zero_mul F4Ring]
  funext r
  by_cases hr : r.val = 0
  · rw [if_pos hr]
  · rw [if_neg hr]

private theorem f4TruncPoly_X_props :
    let X : Fin 4 → F4Ring.Carrier := fun i => if i.val = 1 then F4Ring.one else F4Ring.zero
    hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 2 ≠ (fun _ => F4Ring.zero) ∧
    hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 8 = (fun _ => F4Ring.zero) := by
  dsimp only
  let X : Fin 4 → F4Ring.Carrier := fun i => if i.val = 1 then F4Ring.one else F4Ring.zero
  have h1 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 1 = X := by
    funext r; revert r
    dsimp only [X, hopfAlgPow, hopfAlgMul, hopfAlgUnit, f4TruncPolyHopf, selfAlg, F4Ring, ringSum]
    decide
  have h2 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 2 =
      fun i => if i.val = 2 then F4Ring.one else F4Ring.zero := by
    change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 1) X = _
    rw [h1]
    funext r; revert r
    dsimp only [X, hopfAlgMul, f4TruncPolyHopf, selfAlg, F4Ring, ringSum]
    decide
  have h3 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 3 =
      fun i => if i.val = 3 then F4Ring.one else F4Ring.zero := by
    change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 2) X = _
    rw [h2]
    funext r; revert r
    dsimp only [X, hopfAlgMul, f4TruncPolyHopf, selfAlg, F4Ring, ringSum]
    decide
  have h4 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 4 = (fun _ => F4Ring.zero) := by
    change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 3) X = _
    rw [h3]
    funext r; revert r
    dsimp only [X, hopfAlgMul, f4TruncPolyHopf, selfAlg, F4Ring, ringSum]
    decide
  have hzero : hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (fun _ => F4Ring.zero) X = (fun _ => F4Ring.zero) := by
    funext r; revert r
    dsimp only [X, hopfAlgMul, f4TruncPolyHopf, selfAlg, F4Ring, ringSum]
    decide
  have h5 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 5 = (fun _ => F4Ring.zero) := by
    change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 4) X = _
    rw [h4]; exact hzero
  have h6 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 6 = (fun _ => F4Ring.zero) := by
    change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 5) X = _
    rw [h5]; exact hzero
  have h7 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 7 = (fun _ => F4Ring.zero) := by
    change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 6) X = _
    rw [h6]; exact hzero
  have h8 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 8 = (fun _ => F4Ring.zero) := by
    change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 7) X = _
    rw [h7]; exact hzero
  refine ⟨?_, h8⟩
  intro h
  rw [h2] at h
  have hc := congrFun h ⟨2, by decide⟩
  revert hc
  dsimp only [F4Ring]
  decide

private theorem ringHom_preserves_pow (f : HopfRingHom F4Ring f4TruncPolyHopf (dualHopf funF4Hopf))
    (x : Fin 4 → F4Ring.Carrier) :
    ∀ m : Nat,
      f.toFun (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) x m) =
      hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) (f.toFun x) m
  | 0 => f.map_one
  | m + 1 => by
    simp only [hopfAlgPow]
    have hmul : f.toFun (hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring)
        (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) x m) x) =
      hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
        (f.toFun (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) x m)) (f.toFun x) :=
      f.map_mul _ _
    rw [hmul, ringHom_preserves_pow f x m]

private theorem no_inj_ringHom_f4Trunc_to_dualF4
    (f : HopfRingHom F4Ring f4TruncPolyHopf (dualHopf funF4Hopf)) :
    ¬ (∀ x y : Fin 4 → F4Ring.Carrier, f.toFun x = f.toFun y → x = y) := by
  intro hinj
  let X : Fin 4 → F4Ring.Carrier := fun i => if i.val = 1 then F4Ring.one else F4Ring.zero
  have hX := f4TruncPoly_X_props
  dsimp only at hX
  have h1 : f.toFun (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 2) =
      hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) (f.toFun X) 2 :=
    ringHom_preserves_pow f X 2
  have h2 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) (f.toFun X) 2 =
      hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) (f.toFun X) 8 :=
    (dualF4_pow8_eq_pow2 (f.toFun X)).symm
  have h3 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) (f.toFun X) 8 =
      f.toFun (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 8) :=
    (ringHom_preserves_pow f X 8).symm
  have h4 : f.toFun (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 8) =
      f.toFun (fun _ => F4Ring.zero) := congrArg f.toFun hX.2
  have hfX2 : f.toFun (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 2) = (fun _ => F4Ring.zero) :=
    h1.trans (h2.trans (h3.trans (h4.trans f.map_zero)))
  have heq : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 2 = (fun _ => F4Ring.zero) :=
    hinj _ _ (hfX2.trans f.map_zero.symm)
  exact hX.1 heq

/-! ## Section 6: Final Assembly of `OMA.solution` -/

end OMA.P_mo_431759

theorem OMA.solution : type_of% @OMA.S_mo_431759.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_431759.part1_cartier_duality
  · intro k n H B hH
    exact ⟨OMA.P_mo_431759.multFormal_to_groupLike H B hH,
           OMA.P_mo_431759.groupLike_to_multFormal H B hH⟩
  · exact ⟨OMA.P_mo_431759.isCommHopf_funF2,
           OMA.P_mo_431759.isCommHopf_f2TruncPoly,
           ⟨OMA.P_mo_431759.f2DualToTruncIso⟩⟩
  · exact ⟨OMA.P_mo_431759.isCommHopf_funF4,
           OMA.P_mo_431759.isCommHopf_f4TruncPoly,
           OMA.P_mo_431759.faltings_f4_representable,
           OMA.P_mo_431759.dualF4_pow8_eq_pow2,
           OMA.P_mo_431759.dualF4_aug_sq_zero,
           OMA.P_mo_431759.f4TruncPoly_X_props,
           OMA.P_mo_431759.no_inj_ringHom_f4Trunc_to_dualF4⟩
