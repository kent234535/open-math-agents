import OMAStatements.S_mo_340004

namespace OMA.S_mo_340004

/-!
# Complete First-Principles Proof of MO 340004

All helper definitions and lemmas are `private` and reachable from `OMA.solution`.
No top-level `open Classical` is used.
-/

/-! ## Section 1: Finite Sums, Tuple Sums, and Matrix Algebra Toolkit -/

private theorem sumFin_eq_zero {k : Type} [Field k] :
    ∀ (m : Nat) (f : Fin m → k), (∀ i, f i = 0) → sumFin m f = 0
  | 0, _, _ => rfl
  | m + 1, f, hf => by
      simp only [sumFin, hf (Fin.last m), add_zero]
      exact sumFin_eq_zero m (fun i => f i.castSucc) (fun i => hf i.castSucc)

private theorem sumFin_congr {k : Type} [Field k] :
    ∀ (m : Nat) (f g : Fin m → k), (∀ i, f i = g i) → sumFin m f = sumFin m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
      simp only [sumFin, h (Fin.last m)]
      rw [sumFin_congr m (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)]

private theorem sumFin_add {k : Type} [Field k] :
    ∀ (m : Nat) (f g : Fin m → k),
      sumFin m (fun i => f i + g i) = sumFin m f + sumFin m g
  | 0, _, _ => by simp [sumFin]
  | m + 1, f, g => by
      simp only [sumFin, sumFin_add m]
      rw [add_assoc, ← add_assoc (sumFin m (fun i => g i.castSucc)),
          add_comm (sumFin m (fun i => g i.castSucc)) (f (Fin.last m)),
          add_assoc, ← add_assoc]

private theorem k_neg_add {k : Type} [Field k] (a b : k) : -(a + b) = -a + -b := by
  have h1 : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc, add_neg_cancel, add_zero, add_neg_cancel]
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h1]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [add_comm (-(a + b)), add_neg_cancel]
    _ = -a + -b := zero_add _

private theorem k_sub_eq_zero {k : Type} [Field k] {a b : k} (h : a - b = 0) : a = b := by
  rw [sub_eq_add_neg] at h
  calc a = a + 0 := (add_zero _).symm
    _ = a + (-b + b) := by rw [add_comm (-b), add_neg_cancel]
    _ = (a + -b) + b := (add_assoc _ _ _).symm
    _ = 0 + b := by rw [h]
    _ = b := zero_add _

private theorem k_sub_zero {k : Type} [Field k] (a : k) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private theorem k_zero_sub {k : Type} [Field k] (a : k) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem k_inv_mul_cancel {k : Type} [Field k] {a : k} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm]; exact Field.mul_inv_cancel a ha

private theorem kronecker_symm {k : Type} [Field k] {α : Type} [DecidableEq α] (a b : α) :
    (kronecker a b : k) = kronecker b a := by
  simp only [kronecker, eq_comm]

private theorem sumFin_sub {k : Type} [Field k] :
    ∀ (m : Nat) (f g : Fin m → k),
      sumFin m (fun i => f i - g i) = sumFin m f - sumFin m g
  | 0, _, _ => by simp [sumFin]
  | m + 1, f, g => by
      simp only [sumFin, sumFin_sub m]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, k_neg_add,
          add_assoc, ← add_assoc (-(sumFin m (fun i => g i.castSucc))),
          add_comm (-(sumFin m (fun i => g i.castSucc))) (f (Fin.last m)),
          add_assoc, ← add_assoc]

private theorem sumFin_smul_left {k : Type} [Field k] (a : k) :
    ∀ (m : Nat) (f : Fin m → k),
      sumFin m (fun i => a * f i) = a * sumFin m f
  | 0, _ => by simp [sumFin]
  | m + 1, f => by simp only [sumFin, sumFin_smul_left a m, mul_add]

private theorem sumFin_smul_right {k : Type} [Field k] (a : k) :
    ∀ (m : Nat) (f : Fin m → k),
      sumFin m (fun i => f i * a) = sumFin m f * a
  | 0, _ => by simp [sumFin]
  | m + 1, f => by simp only [sumFin, sumFin_smul_right a m, add_mul]

private theorem sumFin_ite_eq {k : Type} [Field k] :
    ∀ (m : Nat) (x : Fin m) (g : Fin m → k),
      sumFin m (fun y => if x = y then g y else 0) = g x
  | 0, x, _ => Fin.elim0 x
  | m + 1, x, g => by
      simp only [sumFin]
      by_cases hx : x = Fin.last m
      · subst hx
        have hzero : sumFin m (fun i => if Fin.last m = i.castSucc then g i.castSucc else 0) = 0 := by
          apply sumFin_eq_zero
          intro i; rw [if_neg]
          intro heq; have hv := congrArg Fin.val heq
          simp only [Fin.val_last, Fin.val_castSucc] at hv; omega
        rw [hzero, zero_add, if_pos rfl]
      · have hlt : x.val < m := by
          have hle := x.isLt
          have hne : x.val ≠ m := fun hv => hx (Fin.ext hv)
          omega
        let x' : Fin m := ⟨x.val, hlt⟩
        have hxcast : x = x'.castSucc := Fin.ext rfl
        rw [if_neg hx, add_zero]
        have heqfn : (fun i : Fin m => if x = i.castSucc then g i.castSucc else 0) =
            (fun i : Fin m => if x' = i then g i.castSucc else 0) := by
          funext i
          have hiff : (x = i.castSucc) ↔ (x' = i) :=
            ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; simpa [x'] using hv),
             fun h => by rw [hxcast, h]⟩
          by_cases h : x' = i
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
        rw [heqfn, sumFin_ite_eq m x' (fun i => g i.castSucc), ← hxcast]

private theorem sumFin_kron_left {k : Type} [Field k] (m : Nat) (x : Fin m) (g : Fin m → k) :
    sumFin m (fun y => kronecker x y * g y) = g x := by
  have h : (fun y => kronecker x y * g y) = (fun y => if x = y then g y else 0) := by
    funext y; simp only [kronecker]; by_cases hy : x = y <;> simp [hy]
  rw [h, sumFin_ite_eq]

private theorem sumFin_kron_right {k : Type} [Field k] (m : Nat) (x : Fin m) (g : Fin m → k) :
    sumFin m (fun y => g y * kronecker y x) = g x := by
  have h : (fun y => g y * kronecker y x) = (fun y => kronecker x y * g y) := by
    funext y; rw [mul_comm]; congr 1; simp only [kronecker]
    by_cases hy : y = x
    · rw [if_pos hy, if_pos hy.symm]
    · rw [if_neg hy, if_neg (fun h' => hy h'.symm)]
  rw [h, sumFin_kron_left]

private theorem sumFin_swap {k : Type} [Field k] :
    ∀ (m n : Nat) (F : Fin m → Fin n → k),
      sumFin m (fun i => sumFin n (fun j => F i j)) =
      sumFin n (fun j => sumFin m (fun i => F i j))
  | 0, n, _ => by
      simp only [sumFin]
      exact (sumFin_eq_zero n _ (fun _ => rfl)).symm
  | m + 1, n, F => by
      simp only [sumFin, sumFin_swap m n, ← sumFin_add n]

private theorem sumTuple_eq_zero {k : Type} [Field k] (d : Nat) :
    ∀ (n : Nat) (f : (Fin n → Fin d) → k), (∀ I, f I = 0) → sumTuple d n f = 0
  | 0, f, hf => hf _
  | n + 1, f, hf => by
      simp only [sumTuple]
      exact sumFin_eq_zero d _ (fun a => sumTuple_eq_zero d n _ (fun t => hf _))

private theorem sumTuple_congr {k : Type} [Field k] (d : Nat) :
    ∀ (n : Nat) (f g : (Fin n → Fin d) → k), (∀ I, f I = g I) → sumTuple d n f = sumTuple d n g
  | 0, _, _, h => h _
  | n + 1, _, _, h => by
      simp only [sumTuple]
      exact sumFin_congr d _ _ (fun a => sumTuple_congr d n _ _ (fun t => h _))

private theorem sumTuple_add {k : Type} [Field k] (d : Nat) :
    ∀ (n : Nat) (f g : (Fin n → Fin d) → k),
      sumTuple d n (fun I => f I + g I) = sumTuple d n f + sumTuple d n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [sumTuple]
      have h : ∀ a, sumTuple d n (fun t => f (tupleCons a t) + g (tupleCons a t)) =
          sumTuple d n (fun t => f (tupleCons a t)) + sumTuple d n (fun t => g (tupleCons a t)) :=
        fun a => sumTuple_add d n _ _
      simp only [h]
      exact sumFin_add d _ _

private theorem sumTuple_sub {k : Type} [Field k] (d : Nat) :
    ∀ (n : Nat) (f g : (Fin n → Fin d) → k),
      sumTuple d n (fun I => f I - g I) = sumTuple d n f - sumTuple d n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [sumTuple]
      have h : ∀ a, sumTuple d n (fun t => f (tupleCons a t) - g (tupleCons a t)) =
          sumTuple d n (fun t => f (tupleCons a t)) - sumTuple d n (fun t => g (tupleCons a t)) :=
        fun a => sumTuple_sub d n _ _
      simp only [h]
      exact sumFin_sub d _ _

private theorem sumTuple_smul_left {k : Type} [Field k] (d : Nat) (a : k) :
    ∀ (n : Nat) (f : (Fin n → Fin d) → k),
      sumTuple d n (fun I => a * f I) = a * sumTuple d n f
  | 0, _ => rfl
  | n + 1, f => by
      simp only [sumTuple]
      have h : ∀ x, sumTuple d n (fun t => a * f (tupleCons x t)) =
          a * sumTuple d n (fun t => f (tupleCons x t)) :=
        fun x => sumTuple_smul_left d a n _
      simp only [h]
      exact sumFin_smul_left a d _

private theorem sumTuple_smul_right {k : Type} [Field k] (d : Nat) (a : k) :
    ∀ (n : Nat) (f : (Fin n → Fin d) → k),
      sumTuple d n (fun I => f I * a) = sumTuple d n f * a
  | 0, _ => rfl
  | n + 1, f => by
      simp only [sumTuple]
      have h : ∀ x, sumTuple d n (fun t => f (tupleCons x t) * a) =
          sumTuple d n (fun t => f (tupleCons x t)) * a :=
        fun x => sumTuple_smul_right d a n _
      simp only [h]
      exact sumFin_smul_right a d _

private theorem sumTuple_kron_left {k : Type} [Field k] (d : Nat) :
    ∀ (n : Nat) (I : Fin n → Fin d) (f : (Fin n → Fin d) → k),
      sumTuple d n (fun J => kronecker I J * f J) = f I
  | 0, I, f => by
      simp only [sumTuple, kronecker]
      have hEq : I = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      rw [if_pos hEq, one_mul, hEq]
  | n + 1, I, f => by
      simp only [sumTuple]
      have hsplit : ∀ a : Fin d,
          sumTuple d n (fun t => kronecker I (tupleCons a t) * f (tupleCons a t)) =
          if I 0 = a then
            sumTuple d n (fun t => kronecker (fun r : Fin n => I r.succ) t * f (tupleCons a t))
          else 0 := by
        intro a
        by_cases ha : I 0 = a
        · rw [if_pos ha]; apply sumTuple_congr; intro t; simp only [kronecker]
          have hiff : (I = tupleCons a t) ↔ ((fun r : Fin n => I r.succ) = t) := by
            constructor
            · intro h; funext r; have := congrFun h r.succ; simpa [tupleCons] using this
            · intro h; funext i; refine Fin.cases ?_ ?_ i
              · simpa [tupleCons] using ha
              · intro r; have := congrFun h r; simpa [tupleCons] using this
          by_cases ht : (fun r : Fin n => I r.succ) = t
          · rw [if_pos (hiff.mpr ht), if_pos ht]
          · rw [if_neg (fun h' => ht (hiff.mp h')), if_neg ht]
        · rw [if_neg ha]; apply sumTuple_eq_zero; intro t; simp only [kronecker]
          rw [if_neg, zero_mul]
          intro h; apply ha; have := congrFun h 0; simpa [tupleCons] using this
      simp only [hsplit]
      rw [sumFin_ite_eq d (I 0) (fun a => sumTuple d n (fun t =>
        kronecker (fun r : Fin n => I r.succ) t * f (tupleCons a t)))]
      rw [sumTuple_kron_left d n (fun r => I r.succ) (fun t => f (tupleCons (I 0) t))]
      have hI : tupleCons (I 0) (fun r => I r.succ) = I := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hI]

private theorem sumTuple_kron_right {k : Type} [Field k] (d n : Nat)
    (I : Fin n → Fin d) (f : (Fin n → Fin d) → k) :
    sumTuple d n (fun J => f J * kronecker J I) = f I := by
  have h : (fun J => f J * kronecker J I) = (fun J => kronecker I J * f J) := by
    funext J; rw [mul_comm]; congr 1; simp only [kronecker]
    by_cases hJ : J = I
    · rw [if_pos hJ, if_pos hJ.symm]
    · rw [if_neg hJ, if_neg (fun h' => hJ h'.symm)]
  rw [h, sumTuple_kron_left]

private theorem sumFin_sumTuple_swap {k : Type} [Field k] (d n : Nat) :
    ∀ (r : Nat) (H : Fin r → (Fin n → Fin d) → k),
      sumFin r (fun i => sumTuple d n (fun L => H i L)) =
      sumTuple d n (fun L => sumFin r (fun i => H i L))
  | 0, _ => by
      simp only [sumFin]
      exact (sumTuple_eq_zero d n _ (fun _ => rfl)).symm
  | r + 1, H => by
      simp only [sumFin, sumFin_sumTuple_swap d n r, ← sumTuple_add d n]

private theorem sumTuple_swap {k : Type} [Field k] (d : Nat) :
    ∀ (m n : Nat) (G : (Fin m → Fin d) → (Fin n → Fin d) → k),
      sumTuple d m (fun K => sumTuple d n (fun L => G K L)) =
      sumTuple d n (fun L => sumTuple d m (fun K => G K L))
  | 0, _, _ => rfl
  | m + 1, n, G => by
      simp only [sumTuple]
      have h : ∀ a, sumTuple d m (fun t => sumTuple d n (fun L => G (tupleCons a t) L)) =
          sumTuple d n (fun L => sumTuple d m (fun t => G (tupleCons a t) L)) :=
        fun a => sumTuple_swap d m n _
      simp only [h]
      exact sumFin_sumTuple_swap d n d _

private theorem tupleAppend_take_drop {d m n : Nat} (K : Fin (m + n) → Fin d) :
    tupleAppend (tupleTake K) (tupleDrop K) = K := by
  funext i
  simp only [tupleAppend, tupleTake, tupleDrop]
  split
  · rfl
  · congr 1; apply Fin.ext; simp only []; omega

private theorem tupleTake_append {d m n : Nat} (I : Fin m → Fin d) (J : Fin n → Fin d) :
    tupleTake (tupleAppend I J) = I := by
  funext i
  simp only [tupleTake, tupleAppend, i.isLt, dite_true]

private theorem tupleDrop_append {d m n : Nat} (I : Fin m → Fin d) (J : Fin n → Fin d) :
    tupleDrop (tupleAppend I J) = J := by
  funext j
  simp only [tupleDrop, tupleAppend]
  have h : ¬ (m + j.val < m) := by omega
  rw [dif_neg h]
  congr 1; apply Fin.ext; simp only []; omega

private theorem tupleSwapLen_invol {d m n : Nat} (K : Fin (m + n) → Fin d) :
    tupleSwapLen (tupleSwapLen K) = K := by
  funext i; rfl

private theorem sumTuple_cast {k : Type} [Field k] (d : Nat) {n₁ n₂ : Nat} (h : n₁ = n₂)
    (f : (Fin n₂ → Fin d) → k) :
    sumTuple d n₁ (fun I => f (fun i => I ⟨i.val, by omega⟩)) = sumTuple d n₂ f := by
  subst h
  rfl

private theorem sumTuple_append {k : Type} [Field k] (d : Nat) :
    ∀ (m n : Nat) (f : (Fin (m + n) → Fin d) → k),
      sumTuple d (m + n) f =
      sumTuple d m (fun I => sumTuple d n (fun J => f (tupleAppend I J)))
  | 0, n, f => by
      have h0 : n = 0 + n := (Nat.zero_add n).symm
      rw [← sumTuple_cast d h0 f]
      simp only [sumTuple]
      apply sumTuple_congr
      intro J
      congr 1
  | m + 1, n, f => by
      have h1 : (m + n) + 1 = (m + 1) + n := by omega
      rw [← sumTuple_cast d h1 f]
      simp only [sumTuple]
      apply sumFin_congr
      intro a
      rw [sumTuple_append d m n]
      apply sumTuple_congr; intro I
      apply sumTuple_congr; intro J
      congr 1; funext i
      simp only [tupleAppend, tupleCons]
      by_cases hi0 : i.val = 0
      · have hi_lt : i.val < m + 1 := by omega
        rw [dif_pos hi_lt]
        have hfin0 : (⟨i.val, hi_lt⟩ : Fin (m + 1)) = 0 := Fin.ext hi0
        have hfin0' : (⟨i.val, by omega⟩ : Fin ((m + n) + 1)) = 0 := Fin.ext hi0
        rw [hfin0, hfin0']
        rfl
      · have hpos : 0 < i.val := by omega
        let i' : Fin (m + n) := ⟨i.val - 1, by omega⟩
        have hsucc : (⟨i.val, by omega⟩ : Fin ((m + n) + 1)) = i'.succ := by
          apply Fin.ext; simp only [Fin.val_succ, i']; omega
        rw [hsucc]
        simp only [Fin.cases_succ]
        by_cases hm : i.val < m + 1
        · rw [dif_pos hm]
          have hm' : i'.val < m := by simp only [i']; omega
          simp only [tupleAppend, hm', dite_true]
          have hsub : (⟨i.val, hm⟩ : Fin (m + 1)) = (⟨i'.val, hm'⟩ : Fin m).succ := by
            apply Fin.ext; simp only [Fin.val_succ, i']; omega
          rw [hsub]; rfl
        · rw [dif_neg hm]
          have hm' : ¬ (i'.val < m) := by simp only [i']; omega
          simp only [tupleAppend, hm', dite_false]
          congr 1; apply Fin.ext; simp only [i']; omega

private theorem sumTuple_swapLen {k : Type} [Field k] (d m n : Nat)
    (f : (Fin (m + n) → Fin d) → k) :
    sumTuple d (m + n) f = sumTuple d (n + m) (fun K => f (tupleSwapLen K)) := by
  have h : n + m = m + n := Nat.add_comm n m
  rw [← sumTuple_cast d h f]
  rfl

private theorem matMul_assoc {k : Type} [Field k] {d n : Nat}
    (A B C : MatT k d n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext I J
  simp only [matMul]
  have h1 : (fun K => sumTuple d n (fun L => A I L * B L K) * C K J) =
      (fun K => sumTuple d n (fun L => A I L * B L K * C K J)) := by
    funext K; exact (sumTuple_smul_right d (C K J) n _).symm
  have h2 : (fun L => A I L * sumTuple d n (fun K => B L K * C K J)) =
      (fun L => sumTuple d n (fun K => A I L * (B L K * C K J))) := by
    funext L; exact (sumTuple_smul_left d (A I L) n _).symm
  rw [h1, h2, sumTuple_swap d n n]
  apply sumTuple_congr; intro L
  apply sumTuple_congr; intro K
  exact mul_assoc _ _ _

private theorem matMul_id_left {k : Type} [Field k] {d n : Nat} (A : MatT k d n) :
    matMul (matId d n) A = A := by
  funext I J
  exact sumTuple_kron_left d n I (fun K => A K J)

private theorem matMul_id_right {k : Type} [Field k] {d n : Nat} (A : MatT k d n) :
    matMul A (matId d n) = A := by
  funext I J
  exact sumTuple_kron_right d n J (fun K => A I K)

/-! ## Section 2: Vector Space Sum Helpers (`sumFinVec`, `sumTupleVec`) -/

private theorem vec_sub_eq_add_neg {k : Type} [Field k] (V : Vec k) (x : V.carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem vec_smul_zero {k : Type} [Field k] (V : Vec k) (a : k) :
    V.smul a V.zero = V.zero := by
  have h : V.add (V.smul a V.zero) (V.smul a V.zero) = V.smul a V.zero := by
    rw [← V.smul_add, V.zero_add]
  have h2 : V.add (V.add (V.smul a V.zero) (V.smul a V.zero)) (V.neg (V.smul a V.zero)) =
      V.add (V.smul a V.zero) (V.neg (V.smul a V.zero)) := congrArg (fun t => V.add t _) h
  rw [V.add_assoc, V.add_neg_cancel, vec_sub_eq_add_neg] at h2
  exact h2

private theorem vec_zero_smul {k : Type} [Field k] (V : Vec k) (x : V.carrier) :
    V.smul 0 x = V.zero := by
  have h : V.add (V.smul 0 x) (V.smul 0 x) = V.smul 0 x := by
    rw [← V.add_smul, zero_add]
  have h2 : V.add (V.add (V.smul 0 x) (V.smul 0 x)) (V.neg (V.smul 0 x)) =
      V.add (V.smul 0 x) (V.neg (V.smul 0 x)) := congrArg (fun t => V.add t _) h
  rw [V.add_assoc, V.add_neg_cancel, vec_sub_eq_add_neg] at h2
  exact h2

private theorem sumFinVec_eq_zero {k : Type} [Field k] (V : Vec k) :
    ∀ (m : Nat) (f : Fin m → V.carrier), (∀ i, f i = V.zero) → sumFinVec V m f = V.zero
  | 0, _, _ => rfl
  | m + 1, f, hf => by
      simp only [sumFinVec, hf (Fin.last m), vec_sub_eq_add_neg]
      exact sumFinVec_eq_zero V m _ (fun i => hf i.castSucc)

private theorem sumFinVec_congr {k : Type} [Field k] (V : Vec k) :
    ∀ (m : Nat) (f g : Fin m → V.carrier), (∀ i, f i = g i) →
      sumFinVec V m f = sumFinVec V m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
      simp only [sumFinVec, h (Fin.last m)]
      rw [sumFinVec_congr V m _ _ (fun i => h i.castSucc)]

private theorem sumFinVec_add {k : Type} [Field k] (V : Vec k) :
    ∀ (m : Nat) (f g : Fin m → V.carrier),
      sumFinVec V m (fun i => V.add (f i) (g i)) = V.add (sumFinVec V m f) (sumFinVec V m g)
  | 0, _, _ => by simp only [sumFinVec, V.zero_add]
  | m + 1, f, g => by
      simp only [sumFinVec, sumFinVec_add V m]
      rw [V.add_assoc, ← V.add_assoc (sumFinVec V m (fun i => g i.castSucc)),
          V.add_comm (sumFinVec V m (fun i => g i.castSucc)) (f (Fin.last m)),
          V.add_assoc, ← V.add_assoc]

private theorem sumFinVec_smul {k : Type} [Field k] (V : Vec k) (a : k) :
    ∀ (m : Nat) (f : Fin m → V.carrier),
      sumFinVec V m (fun i => V.smul a (f i)) = V.smul a (sumFinVec V m f)
  | 0, _ => by simp only [sumFinVec, vec_smul_zero]
  | m + 1, f => by simp only [sumFinVec, sumFinVec_smul V a m, V.smul_add]

private theorem sumFinVec_ite_eq {k : Type} [Field k] (V : Vec k) :
    ∀ (m : Nat) (x : Fin m) (g : Fin m → V.carrier),
      sumFinVec V m (fun y => if x = y then g y else V.zero) = g x
  | 0, x, _ => Fin.elim0 x
  | m + 1, x, g => by
      simp only [sumFinVec]
      by_cases hx : x = Fin.last m
      · subst hx
        have hzero : sumFinVec V m (fun i => if Fin.last m = i.castSucc then g i.castSucc else V.zero) = V.zero := by
          apply sumFinVec_eq_zero; intro i; rw [if_neg]
          intro heq; have hv := congrArg Fin.val heq
          simp only [Fin.val_last, Fin.val_castSucc] at hv; omega
        rw [hzero, V.zero_add, if_pos rfl]
      · have hlt : x.val < m := by
          have hle := x.isLt
          have hne : x.val ≠ m := fun hv => hx (Fin.ext hv)
          omega
        let x' : Fin m := ⟨x.val, hlt⟩
        have hxcast : x = x'.castSucc := Fin.ext rfl
        rw [if_neg hx, vec_sub_eq_add_neg]
        have heqfn : (fun i : Fin m => if x = i.castSucc then g i.castSucc else V.zero) =
            (fun i : Fin m => if x' = i then g i.castSucc else V.zero) := by
          funext i
          have hiff : (x = i.castSucc) ↔ (x' = i) :=
            ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; simpa [x'] using hv),
             fun h => by rw [hxcast, h]⟩
          by_cases h : x' = i
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
        rw [heqfn, sumFinVec_ite_eq V m x' (fun i => g i.castSucc), ← hxcast]

private theorem sumFinVec_smul_sum {k : Type} [Field k] (V : Vec k) :
    ∀ (m : Nat) (f : Fin m → k) (v : V.carrier),
      sumFinVec V m (fun i => V.smul (f i) v) = V.smul (sumFin m f) v
  | 0, _, v => by simp only [sumFinVec, sumFin, vec_zero_smul]
  | m + 1, f, v => by simp only [sumFinVec, sumFin, sumFinVec_smul_sum V m, V.add_smul]

private theorem sumTupleVec_eq_zero {k : Type} [Field k] (V : Vec k) (d : Nat) :
    ∀ (n : Nat) (f : (Fin n → Fin d) → V.carrier), (∀ I, f I = V.zero) →
      sumTupleVec V d n f = V.zero
  | 0, f, hf => hf _
  | n + 1, f, hf => by
      simp only [sumTupleVec]
      exact sumFinVec_eq_zero V d _ (fun a => sumTupleVec_eq_zero V d n _ (fun t => hf _))

private theorem sumTupleVec_congr {k : Type} [Field k] (V : Vec k) (d : Nat) :
    ∀ (n : Nat) (f g : (Fin n → Fin d) → V.carrier), (∀ I, f I = g I) →
      sumTupleVec V d n f = sumTupleVec V d n g
  | 0, _, _, h => h _
  | n + 1, _, _, h => by
      simp only [sumTupleVec]
      exact sumFinVec_congr V d _ _ (fun a => sumTupleVec_congr V d n _ _ (fun t => h _))

private theorem sumTupleVec_add {k : Type} [Field k] (V : Vec k) (d : Nat) :
    ∀ (n : Nat) (f g : (Fin n → Fin d) → V.carrier),
      sumTupleVec V d n (fun I => V.add (f I) (g I)) =
      V.add (sumTupleVec V d n f) (sumTupleVec V d n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [sumTupleVec]
      have h : ∀ a, sumTupleVec V d n (fun t => V.add (f (tupleCons a t)) (g (tupleCons a t))) =
          V.add (sumTupleVec V d n (fun t => f (tupleCons a t)))
                (sumTupleVec V d n (fun t => g (tupleCons a t))) :=
        fun a => sumTupleVec_add V d n _ _
      simp only [h]
      exact sumFinVec_add V d _ _

private theorem sumTupleVec_smul {k : Type} [Field k] (V : Vec k) (d : Nat) (a : k) :
    ∀ (n : Nat) (f : (Fin n → Fin d) → V.carrier),
      sumTupleVec V d n (fun I => V.smul a (f I)) = V.smul a (sumTupleVec V d n f)
  | 0, _ => rfl
  | n + 1, f => by
      simp only [sumTupleVec]
      have h : ∀ x, sumTupleVec V d n (fun t => V.smul a (f (tupleCons x t))) =
          V.smul a (sumTupleVec V d n (fun t => f (tupleCons x t))) :=
        fun x => sumTupleVec_smul V d a n _
      simp only [h]
      exact sumFinVec_smul V a d _

private theorem sumTupleVec_smul_sum {k : Type} [Field k] (V : Vec k) (d : Nat) :
    ∀ (n : Nat) (f : (Fin n → Fin d) → k) (v : V.carrier),
      sumTupleVec V d n (fun I => V.smul (f I) v) = V.smul (sumTuple d n f) v
  | 0, _, _ => rfl
  | n + 1, f, v => by
      simp only [sumTupleVec, sumTuple]
      have h : ∀ a, sumTupleVec V d n (fun t => V.smul (f (tupleCons a t)) v) =
          V.smul (sumTuple d n (fun t => f (tupleCons a t))) v :=
        fun a => sumTupleVec_smul_sum V d n _ v
      simp only [h]
      exact sumFinVec_smul_sum V d _ v

private theorem sumTupleVec_kron {k : Type} [Field k] (V : Vec k) (d : Nat) :
    ∀ (n : Nat) (I : Fin n → Fin d) (f : (Fin n → Fin d) → V.carrier),
      sumTupleVec V d n (fun J => V.smul (kronecker I J) (f J)) = f I
  | 0, I, f => by
      simp only [sumTupleVec, kronecker]
      have hEq : I = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      rw [if_pos hEq, V.one_smul, hEq]
  | n + 1, I, f => by
      simp only [sumTupleVec]
      have hsplit : ∀ a : Fin d,
          sumTupleVec V d n (fun t => V.smul (kronecker I (tupleCons a t)) (f (tupleCons a t))) =
          if I 0 = a then
            sumTupleVec V d n (fun t => V.smul (kronecker (fun r : Fin n => I r.succ) t) (f (tupleCons a t)))
          else V.zero := by
        intro a
        by_cases ha : I 0 = a
        · rw [if_pos ha]; apply sumTupleVec_congr; intro t; simp only [kronecker]
          have hiff : (I = tupleCons a t) ↔ ((fun r : Fin n => I r.succ) = t) := by
            constructor
            · intro h; funext r; have := congrFun h r.succ; simpa [tupleCons] using this
            · intro h; funext i; refine Fin.cases ?_ ?_ i
              · simpa [tupleCons] using ha
              · intro r; have := congrFun h r; simpa [tupleCons] using this
          by_cases ht : (fun r : Fin n => I r.succ) = t
          · rw [if_pos (hiff.mpr ht), if_pos ht]
          · rw [if_neg (fun h' => ht (hiff.mp h')), if_neg ht]
        · rw [if_neg ha]; apply sumTupleVec_eq_zero; intro t; simp only [kronecker]
          rw [if_neg, vec_zero_smul]
          intro h; apply ha; have := congrFun h 0; simpa [tupleCons] using this
      simp only [hsplit]
      rw [sumFinVec_ite_eq V d (I 0) (fun a => sumTupleVec V d n (fun t =>
        V.smul (kronecker (fun r : Fin n => I r.succ) t) (f (tupleCons a t))))]
      rw [sumTupleVec_kron V d n (fun r => I r.succ) (fun t => f (tupleCons (I 0) t))]
      have hI : tupleCons (I 0) (fun r => I r.succ) = I := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hI]

private theorem sumFinVec_sumTupleVec_swap {k : Type} [Field k] (V : Vec k) (d n : Nat) :
    ∀ (r : Nat) (H : Fin r → (Fin n → Fin d) → V.carrier),
      sumFinVec V r (fun i => sumTupleVec V d n (fun L => H i L)) =
      sumTupleVec V d n (fun L => sumFinVec V r (fun i => H i L))
  | 0, _ => by
      simp only [sumFinVec]
      exact (sumTupleVec_eq_zero V d n _ (fun _ => rfl)).symm
  | r + 1, H => by
      simp only [sumFinVec, sumFinVec_sumTupleVec_swap V d n r, ← sumTupleVec_add V d n]

private theorem sumTupleVec_map {k : Type} [Field k] {V W : Vec k} (T : LinMap V W) (d : Nat) :
    ∀ (n : Nat) (f : (Fin n → Fin d) → V.carrier),
      T.toFun (sumTupleVec V d n f) = sumTupleVec W d n (fun I => T.toFun (f I))
  | 0, _ => rfl
  | n + 1, f => by
      have hfin : ∀ (r : Nat) (g : Fin r → V.carrier),
          T.toFun (sumFinVec V r g) = sumFinVec W r (fun i => T.toFun (g i)) := by
        intro r
        induction r with
        | zero =>
            intro _; simp only [sumFinVec]
            have h0 : T.toFun V.zero = W.zero := by
              have := T.map_smul 0 V.zero
              rw [vec_zero_smul, vec_zero_smul] at this
              exact this
            exact h0
        | succ r' ihr =>
            intro g; simp only [sumFinVec, T.map_add, ihr]
      simp only [sumTupleVec, hfin]
      exact sumFinVec_congr W d _ _ (fun a => sumTupleVec_map T d n _)

/-! ## Section 3: Part 1a — Coend-Centralizer Algebra Duality -/

private def basisMat {k : Type} [Field k] {d n : Nat}
    (I J : Fin n → Fin d) : MatT k d n :=
  fun P Q => kronecker P I * kronecker Q J

private theorem lin_eval_expand {k : Type} [Field k] {d n : Nat}
    (eval : MatT k d n → k)
    (hadd : ∀ x y, eval (fun P Q => x P Q + y P Q) = eval x + eval y)
    (hsmul : ∀ a x, eval (fun P Q => a * x P Q) = a * eval x)
    (x : MatT k d n) :
    eval x = sumTuple d n (fun I => sumTuple d n (fun J => x I J * eval (basisMat I J))) := by
  let V : Vec k := {
    carrier := MatT k d n
    zero := fun _ _ => 0
    add := fun a b P Q => a P Q + b P Q
    neg := fun a P Q => - a P Q
    smul := fun c a P Q => c * a P Q
    add_assoc := fun a b c => by funext P Q; exact add_assoc _ _ _
    zero_add := fun a => by funext P Q; exact zero_add _
    add_comm := fun a b => by funext P Q; exact add_comm _ _
    add_neg_cancel := fun a => by funext P Q; exact add_neg_cancel _
    one_smul := fun a => by funext P Q; exact one_mul _
    mul_smul := fun a b c => by funext P Q; exact mul_assoc _ _ _
    smul_add := fun a b c => by funext P Q; exact mul_add _ _ _
    add_smul := fun a b c => by funext P Q; exact add_mul _ _ _
  }
  let sV : Vec k := {
    carrier := k, zero := 0, add := (· + ·), neg := (- ·), smul := (· * ·),
    add_assoc := add_assoc, zero_add := zero_add, add_comm := add_comm,
    add_neg_cancel := add_neg_cancel, one_smul := one_mul, mul_smul := mul_assoc,
    smul_add := mul_add, add_smul := add_mul
  }
  let T : LinMap V sV := ⟨eval, hadd, hsmul⟩
  have hsum_eq : ∀ (m : Nat) (g : (Fin m → Fin d) → k), sumTupleVec sV d m g = sumTuple d m g := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m' ih =>
        intro g; simp only [sumTupleVec, sumTuple]
        have hfin : ∀ (r : Nat) (h : Fin r → k), sumFinVec sV r h = sumFin r h := by
          intro r; induction r with
          | zero => intro _; rfl
          | succ r' ihr => intro h; simp only [sumFinVec, sumFin, ihr]; rfl
        rw [hfin]
        exact sumFin_congr d _ _ (fun a => ih _)
  have hx : x = sumTupleVec V d n (fun I => sumTupleVec V d n (fun J => V.smul (x I J) (basisMat I J))) := by
    funext P Q
    have hpt : ∀ (m : Nat) (g : (Fin m → Fin d) → MatT k d n),
        sumTupleVec V d m g P Q = sumTuple d m (fun I => g I P Q) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m' ih =>
          intro g; simp only [sumTupleVec, sumTuple]
          have hfin : ∀ (r : Nat) (h : Fin r → MatT k d n),
              sumFinVec V r h P Q = sumFin r (fun i => h i P Q) := by
            intro r; induction r with
            | zero => intro _; rfl
            | succ r' ihr => intro h; simp only [sumFinVec, sumFin]; exact congrArg (· + _) (ihr _)
          rw [hfin]
          exact sumFin_congr d _ _ (fun a => ih _)
    rw [hpt]
    have hinner : ∀ I, sumTupleVec V d n (fun J => V.smul (x I J) (basisMat I J)) P Q =
        sumTuple d n (fun J => x I J * (kronecker P I * kronecker Q J)) :=
      fun I => hpt n _
    simp only [hinner]
    have h1 : ∀ I, sumTuple d n (fun J => x I J * (kronecker P I * kronecker Q J)) =
        kronecker P I * sumTuple d n (fun J => kronecker Q J * x I J) := by
      intro I
      rw [← sumTuple_smul_left]
      apply sumTuple_congr; intro J
      rw [← mul_assoc, mul_comm (x I J) (kronecker P I), mul_assoc, mul_comm (x I J) (kronecker Q J)]
    simp only [h1, sumTuple_kron_left]
  conv => lhs; rw [hx]
  have hmap := sumTupleVec_map T d n (fun I => sumTupleVec V d n (fun J => V.smul (x I J) (basisMat I J)))
  change T.toFun _ = _
  rw [hmap, hsum_eq]
  apply sumTuple_congr; intro I
  rw [sumTupleVec_map T d n, hsum_eq]
  apply sumTuple_congr; intro J
  exact T.map_smul (x I J) (basisMat I J)

private theorem part1a_duality (k : Type) [Field k] (d : Nat) (Y : YBOperator k d) (n : Nat) :
    ∃ (toCent : CoendDual Y n → CentralizerElem Y n)
      (ofCent : CentralizerElem Y n → CoendDual Y n),
      (∀ α, ofCent (toCent α) = α) ∧
      (∀ f, toCent (ofCent f) = f) ∧
      (∀ α γ x, coendDualConv α γ x = (ofCent (centMul (toCent α) (toCent γ))).eval x) := by
  let toCent : CoendDual Y n → CentralizerElem Y n := fun α => {
    mat := fun I J => α.eval (basisMat I J)
    comm := fun w => by
      funext I J
      have hvan := α.vanish_dinat (dinatGen Y n w I J) (DinatSub.gen w I J)
      rw [lin_eval_expand α.eval α.map_add α.map_smul] at hvan
      simp only [dinatGen] at hvan
      have hsplit :
          sumTuple d n (fun P => sumTuple d n (fun Q =>
            (ybWordMat Y n w I P * kronecker Q J - kronecker P I * ybWordMat Y n w Q J) *
            α.eval (basisMat P Q))) =
          matMul (ybWordMat Y n w) (fun P Q => α.eval (basisMat P Q)) I J -
          matMul (fun P Q => α.eval (basisMat P Q)) (ybWordMat Y n w) I J := by
        have h1 : ∀ P,
            sumTuple d n (fun Q =>
              (ybWordMat Y n w I P * kronecker Q J - kronecker P I * ybWordMat Y n w Q J) *
              α.eval (basisMat P Q)) =
            ybWordMat Y n w I P * α.eval (basisMat P J) -
            kronecker P I * sumTuple d n (fun Q => α.eval (basisMat P Q) * ybWordMat Y n w Q J) := by
          intro P
          have hsub : (fun Q =>
              (ybWordMat Y n w I P * kronecker Q J - kronecker P I * ybWordMat Y n w Q J) *
              α.eval (basisMat P Q)) =
            (fun Q =>
              ybWordMat Y n w I P * (α.eval (basisMat P Q) * kronecker Q J) -
              kronecker P I * (α.eval (basisMat P Q) * ybWordMat Y n w Q J)) := by
            funext Q
            rw [sub_mul, mul_assoc, mul_comm (kronecker Q J) (α.eval (basisMat P Q)),
                mul_assoc, mul_comm (ybWordMat Y n w Q J) (α.eval (basisMat P Q))]
          rw [hsub, sumTuple_sub, sumTuple_smul_left, sumTuple_smul_left, sumTuple_kron_right]
        rw [sumTuple_congr d n _ _ h1, sumTuple_sub]
        congr 1
        have hkr : (fun P => kronecker P I * sumTuple d n (fun Q => α.eval (basisMat P Q) * ybWordMat Y n w Q J)) =
            (fun P => kronecker I P * sumTuple d n (fun Q => α.eval (basisMat P Q) * ybWordMat Y n w Q J)) := by
          funext P; rw [kronecker_symm]
        rw [hkr, sumTuple_kron_left]
        rfl
      rw [hsplit] at hvan
      exact (k_sub_eq_zero hvan).symm
  }
  let ofCent : CentralizerElem Y n → CoendDual Y n := fun f => {
    eval := fun x => sumTuple d n (fun I => sumTuple d n (fun J => f.mat I J * x I J))
    map_add := fun x y => by
      have h1 : ∀ I, sumTuple d n (fun J => f.mat I J * (x I J + y I J)) =
          sumTuple d n (fun J => f.mat I J * x I J) + sumTuple d n (fun J => f.mat I J * y I J) := by
        intro I
        have : (fun J => f.mat I J * (x I J + y I J)) =
            (fun J => f.mat I J * x I J + f.mat I J * y I J) := by funext J; exact mul_add _ _ _
        rw [this, sumTuple_add]
      simp only [h1, sumTuple_add]
    map_smul := fun a x => by
      have h1 : ∀ I, sumTuple d n (fun J => f.mat I J * (a * x I J)) =
          a * sumTuple d n (fun J => f.mat I J * x I J) := by
        intro I
        have : (fun J => f.mat I J * (a * x I J)) = (fun J => a * (f.mat I J * x I J)) := by
          funext J; rw [← mul_assoc, mul_comm (f.mat I J) a, mul_assoc]
        rw [this, sumTuple_smul_left]
      simp only [h1, sumTuple_smul_left]
    vanish_dinat := fun x hx => by
      induction hx with
      | zero =>
          apply sumTuple_eq_zero; intro I
          apply sumTuple_eq_zero; intro J
          exact mul_zero _
      | gen w I J =>
          simp only [dinatGen]
          have h1 : ∀ P,
              sumTuple d n (fun Q =>
                f.mat P Q * (ybWordMat Y n w I P * kronecker Q J - kronecker P I * ybWordMat Y n w Q J)) =
              ybWordMat Y n w I P * f.mat P J -
              kronecker P I * sumTuple d n (fun Q => f.mat P Q * ybWordMat Y n w Q J) := by
            intro P
            have hsub : (fun Q =>
                f.mat P Q * (ybWordMat Y n w I P * kronecker Q J - kronecker P I * ybWordMat Y n w Q J)) =
              (fun Q =>
                ybWordMat Y n w I P * (f.mat P Q * kronecker Q J) -
                kronecker P I * (f.mat P Q * ybWordMat Y n w Q J)) := by
              funext Q
              rw [mul_sub, ← mul_assoc, mul_comm (f.mat P Q) (ybWordMat Y n w I P), mul_assoc,
                  ← mul_assoc (f.mat P Q), mul_comm (f.mat P Q) (kronecker P I), mul_assoc]
            rw [hsub, sumTuple_sub, sumTuple_smul_left, sumTuple_smul_left, sumTuple_kron_right]
          rw [sumTuple_congr d n _ _ h1, sumTuple_sub]
          have hkr : (fun P => kronecker P I * sumTuple d n (fun Q => f.mat P Q * ybWordMat Y n w Q J)) =
              (fun P => kronecker I P * sumTuple d n (fun Q => f.mat P Q * ybWordMat Y n w Q J)) := by
            funext P; rw [kronecker_symm]
          rw [hkr, sumTuple_kron_left]
          have hcomm := congrFun (congrFun (f.comm w) I) J
          simp only [matMul] at hcomm
          rw [← hcomm, sub_self]
      | @add x₁ x₂ _ _ ih₁ ih₂ =>
          have h1 : ∀ I, sumTuple d n (fun J => f.mat I J * (x₁ I J + x₂ I J)) =
              sumTuple d n (fun J => f.mat I J * x₁ I J) + sumTuple d n (fun J => f.mat I J * x₂ I J) := by
            intro I
            have : (fun J => f.mat I J * (x₁ I J + x₂ I J)) =
                (fun J => f.mat I J * x₁ I J + f.mat I J * x₂ I J) := by
              funext J; exact mul_add _ _ _
            rw [this, sumTuple_add]
          simp only [h1, sumTuple_add, ih₁, ih₂, add_zero]
      | @smul a x₁ _ ih =>
          have h1 : ∀ I, sumTuple d n (fun J => f.mat I J * (a * x₁ I J)) =
              a * sumTuple d n (fun J => f.mat I J * x₁ I J) := by
            intro I
            have : (fun J => f.mat I J * (a * x₁ I J)) = (fun J => a * (f.mat I J * x₁ I J)) := by
              funext J; rw [← mul_assoc, mul_comm (f.mat I J) a, mul_assoc]
            rw [this, sumTuple_smul_left]
          simp only [h1, sumTuple_smul_left, ih, mul_zero]
  }
  refine ⟨toCent, ofCent, ?_, ?_, ?_⟩
  · intro α
    cases α with
    | mk eval hadd hsmul hvan =>
        simp only [ofCent, toCent]
        congr 1
        funext x
        rw [lin_eval_expand eval hadd hsmul x]
        apply sumTuple_congr; intro I
        apply sumTuple_congr; intro J
        exact mul_comm _ _
  · intro f
    cases f with
    | mk mat hcomm =>
        simp only [toCent, ofCent]
        congr 1
        funext I J
        simp only [basisMat]
        have h1 : ∀ P, sumTuple d n (fun Q => mat P Q * (kronecker P I * kronecker Q J)) =
            mat P J * kronecker P I := by
          intro P
          have : (fun Q => mat P Q * (kronecker P I * kronecker Q J)) =
              (fun Q => (mat P Q * kronecker Q J) * kronecker P I) := by
            funext Q; rw [mul_comm (kronecker P I) (kronecker Q J), ← mul_assoc]
          rw [this, sumTuple_smul_right, sumTuple_kron_right]
        simp only [h1, sumTuple_kron_right]
  · intro α γ x
    simp only [coendDualConv, ofCent, centMul, matMul, toCent]
    apply sumTuple_congr; intro I
    apply sumTuple_congr; intro J
    exact mul_comm _ _

/-! ## Section 4: Part 1b — Braid Sliding and Coquasitriangular `r`-Form -/

private def tupleUpdate {d n : Nat} (I : Fin n → Fin d) (p : Fin n) (v : Fin d) :
    Fin n → Fin d :=
  fun r => if r = p then v else I r

private theorem localMat_mul_eq {k : Type} [Field k] {d n : Nat}
    (M : Fin d → Fin d → Fin d → Fin d → k) (i : Nat) (hi : i + 1 < n)
    (B : MatT k d n) (I J : Fin n → Fin d) :
    matMul (localMat M i hi) B I J =
    sumFin d (fun x => sumFin d (fun y =>
      M (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) x y *
      B (tupleUpdate (tupleUpdate I ⟨i, by omega⟩ x) ⟨i + 1, hi⟩ y) J)) := by
  simp only [matMul, localMat]
  let pi : Fin n := ⟨i, by omega⟩
  let pi1 : Fin n := ⟨i + 1, hi⟩
  have hne : pi ≠ pi1 := by intro h; have := congrArg Fin.val h; simp only [pi, pi1] at this; omega
  have h1 : ∀ K : Fin n → Fin d,
      (if ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → I r = K r then
        M (I pi) (I pi1) (K pi) (K pi1) else 0) * B K J =
      sumFin d (fun x => sumFin d (fun y =>
        kronecker K (tupleUpdate (tupleUpdate I pi x) pi1 y) *
        (M (I pi) (I pi1) x y * B K J))) := by
    intro K
    by_cases hK : ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → I r = K r
    · rw [if_pos hK]
      have hEq : K = tupleUpdate (tupleUpdate I pi (K pi)) pi1 (K pi1) := by
        funext r
        simp only [tupleUpdate]
        by_cases h1' : r = pi1
        · subst h1'; simp
        · rw [if_neg h1']
          by_cases h0' : r = pi
          · subst h0'; simp
          · rw [if_neg h0']
            exact (hK r (fun hv => h0' (Fin.ext hv)) (fun hv => h1' (Fin.ext hv))).symm
      have hiff : ∀ x y : Fin d,
          (K = tupleUpdate (tupleUpdate I pi x) pi1 y) ↔ (K pi = x ∧ K pi1 = y) := by
        intro x y; constructor
        · intro heq
          constructor
          · have := congrFun heq pi
            simp only [tupleUpdate, if_neg hne, ite_true] at this
            exact this
          · have := congrFun heq pi1
            simp only [tupleUpdate, ite_true] at this
            exact this
        · rintro ⟨hx, hy⟩; subst hx; subst hy; exact hEq
      have hinner : ∀ x : Fin d,
          sumFin d (fun y =>
            kronecker K (tupleUpdate (tupleUpdate I pi x) pi1 y) *
            (M (I pi) (I pi1) x y * B K J)) =
          kronecker (K pi) x * (M (I pi) (I pi1) x (K pi1) * B K J) := by
        intro x
        have hrew : (fun y =>
            kronecker K (tupleUpdate (tupleUpdate I pi x) pi1 y) *
            (M (I pi) (I pi1) x y * B K J)) =
          (fun y =>
            kronecker (K pi1) y * (kronecker (K pi) x * (M (I pi) (I pi1) x y * B K J))) := by
          funext y; simp only [kronecker]
          by_cases hx : K pi = x
          · by_cases hy : K pi1 = y
            · rw [if_pos ((hiff x y).mpr ⟨hx, hy⟩), if_pos hx, if_pos hy, one_mul, one_mul]
            · rw [if_neg (fun h => hy ((hiff x y).mp h).2), if_neg hy, zero_mul, zero_mul]
          · rw [if_neg (fun h => hx ((hiff x y).mp h).1), if_neg hx, zero_mul, mul_zero]
        rw [hrew, sumFin_kron_left]
      simp only [hinner, sumFin_kron_left]
    · rw [if_neg hK, zero_mul]
      symm
      apply sumFin_eq_zero; intro x
      apply sumFin_eq_zero; intro y
      simp only [kronecker]
      rw [if_neg, zero_mul]
      intro heq; apply hK; intro r hri hri1
      have hr := congrFun heq r
      have hr1 : r ≠ pi1 := fun h => hri1 (congrArg Fin.val h)
      have hr0 : r ≠ pi := fun h => hri (congrArg Fin.val h)
      simp only [tupleUpdate, if_neg hr1, if_neg hr0] at hr
      exact hr.symm
  rw [sumTuple_congr d n _ _ h1]
  rw [← sumFin_sumTuple_swap]
  apply sumFin_congr; intro x
  rw [← sumFin_sumTuple_swap]
  apply sumFin_congr; intro y
  have h2 : (fun K => kronecker K (tupleUpdate (tupleUpdate I pi x) pi1 y) *
      (M (I pi) (I pi1) x y * B K J)) =
    (fun K => (M (I pi) (I pi1) x y * B K J) * kronecker K (tupleUpdate (tupleUpdate I pi x) pi1 y)) := by
    funext K; exact mul_comm _ _
  rw [h2, sumTuple_kron_right]

private theorem localMat_mul_inv {k : Type} [Field k] {d n : Nat}
    (Y : YBOperator k d) (i : Nat) (hi : i + 1 < n) :
    matMul (localMat Y.mat i hi) (localMat Y.invMat i hi) = matId d n := by
  funext I J
  rw [localMat_mul_eq]
  let pi : Fin n := ⟨i, by omega⟩
  let pi1 : Fin n := ⟨i + 1, hi⟩
  have hne : pi ≠ pi1 := by intro h; have := congrArg Fin.val h; simp only [pi, pi1] at this; omega
  by_cases hrest : ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → I r = J r
  · have hstep : ∀ x y : Fin d,
        localMat Y.invMat i hi (tupleUpdate (tupleUpdate I pi x) pi1 y) J =
        Y.invMat x y (J pi) (J pi1) := by
      intro x y
      simp only [localMat]
      have hcond : ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 →
          tupleUpdate (tupleUpdate I pi x) pi1 y r = J r := by
        intro r hri hri1
        have hr1 : r ≠ pi1 := fun h => hri1 (congrArg Fin.val h)
        have hr0 : r ≠ pi := fun h => hri (congrArg Fin.val h)
        simp only [tupleUpdate, if_neg hr1, if_neg hr0]
        exact hrest r hri hri1
      rw [if_pos hcond]
      have h1 : tupleUpdate (tupleUpdate I pi x) pi1 y ⟨i, Nat.lt_of_succ_lt hi⟩ = x := by
        change tupleUpdate (tupleUpdate I pi x) pi1 y pi = x
        simp only [tupleUpdate, if_neg hne, ite_true]
      have h2 : tupleUpdate (tupleUpdate I pi x) pi1 y ⟨i + 1, hi⟩ = y := by
        change tupleUpdate (tupleUpdate I pi x) pi1 y pi1 = y
        simp only [tupleUpdate, ite_true]
      rw [h1, h2]
    have hsum : sumFin d (fun x => sumFin d (fun y =>
          Y.mat (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) x y *
          localMat Y.invMat i hi (tupleUpdate (tupleUpdate I ⟨i, by omega⟩ x) ⟨i + 1, hi⟩ y) J)) =
        sumFin d (fun x => sumFin d (fun y =>
          Y.mat (I pi) (I pi1) x y * Y.invMat x y (J pi) (J pi1))) := by
      apply sumFin_congr; intro x; apply sumFin_congr; intro y; exact congrArg (_ * ·) (hstep x y)
    rw [hsum, Y.mul_inv]
    simp only [matId, kronecker]
    have hiff : ((I pi, I pi1) = (J pi, J pi1)) ↔ (I = J) := by
      constructor
      · intro h; rcases Prod.mk.inj h with ⟨h0, h1⟩
        funext r
        by_cases hr0 : r.val = i
        · have : r = pi := Fin.ext hr0; subst this; exact h0
        · by_cases hr1 : r.val = i + 1
          · have : r = pi1 := Fin.ext hr1; subst this; exact h1
          · exact hrest r hr0 hr1
      · intro h; subst h; rfl
    by_cases hIJ : I = J
    · rw [if_pos (hiff.mpr hIJ), if_pos hIJ]
    · rw [if_neg (fun h => hIJ (hiff.mp h)), if_neg hIJ]
  · have hzero : ∀ x y : Fin d,
        localMat Y.invMat i hi (tupleUpdate (tupleUpdate I pi x) pi1 y) J = 0 := by
      intro x y; simp only [localMat]; rw [if_neg]
      intro hcond; apply hrest; intro r hri hri1
      have hr1 : r ≠ pi1 := fun h => hri1 (congrArg Fin.val h)
      have hr0 : r ≠ pi := fun h => hri (congrArg Fin.val h)
      have := hcond r hri hri1
      simp only [tupleUpdate, if_neg hr1, if_neg hr0] at this
      exact this
    have hsum0 : sumFin d (fun x => sumFin d (fun y =>
          Y.mat (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) x y *
          localMat Y.invMat i hi (tupleUpdate (tupleUpdate I ⟨i, by omega⟩ x) ⟨i + 1, hi⟩ y) J)) = 0 := by
      apply sumFin_eq_zero; intro x; apply sumFin_eq_zero; intro y
      change Y.mat (I pi) (I pi1) x y * localMat Y.invMat i hi (tupleUpdate (tupleUpdate I pi x) pi1 y) J = 0
      rw [hzero x y, mul_zero]
    rw [hsum0]
    simp only [matId, kronecker]; rw [if_neg]
    intro h; subst h; exact hrest (fun _ _ _ => rfl)

private theorem localMat_inv_mul {k : Type} [Field k] {d n : Nat}
    (Y : YBOperator k d) (i : Nat) (hi : i + 1 < n) :
    matMul (localMat Y.invMat i hi) (localMat Y.mat i hi) = matId d n := by
  funext I J
  rw [localMat_mul_eq]
  let pi : Fin n := ⟨i, by omega⟩
  let pi1 : Fin n := ⟨i + 1, hi⟩
  have hne : pi ≠ pi1 := by intro h; have := congrArg Fin.val h; simp only [pi, pi1] at this; omega
  by_cases hrest : ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → I r = J r
  · have hstep : ∀ x y : Fin d,
        localMat Y.mat i hi (tupleUpdate (tupleUpdate I pi x) pi1 y) J =
        Y.mat x y (J pi) (J pi1) := by
      intro x y; simp only [localMat]
      have hcond : ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 →
          tupleUpdate (tupleUpdate I pi x) pi1 y r = J r := by
        intro r hri hri1
        have hr1 : r ≠ pi1 := fun h => hri1 (congrArg Fin.val h)
        have hr0 : r ≠ pi := fun h => hri (congrArg Fin.val h)
        simp only [tupleUpdate, if_neg hr1, if_neg hr0]
        exact hrest r hri hri1
      rw [if_pos hcond]
      have h1 : tupleUpdate (tupleUpdate I pi x) pi1 y ⟨i, Nat.lt_of_succ_lt hi⟩ = x := by
        change tupleUpdate (tupleUpdate I pi x) pi1 y pi = x
        simp only [tupleUpdate, if_neg hne, ite_true]
      have h2 : tupleUpdate (tupleUpdate I pi x) pi1 y ⟨i + 1, hi⟩ = y := by
        change tupleUpdate (tupleUpdate I pi x) pi1 y pi1 = y
        simp only [tupleUpdate, ite_true]
      rw [h1, h2]
    have hsum : sumFin d (fun x => sumFin d (fun y =>
          Y.invMat (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) x y *
          localMat Y.mat i hi (tupleUpdate (tupleUpdate I ⟨i, by omega⟩ x) ⟨i + 1, hi⟩ y) J)) =
        sumFin d (fun x => sumFin d (fun y =>
          Y.invMat (I pi) (I pi1) x y * Y.mat x y (J pi) (J pi1))) := by
      apply sumFin_congr; intro x; apply sumFin_congr; intro y; exact congrArg (_ * ·) (hstep x y)
    rw [hsum, Y.inv_mul]
    simp only [matId, kronecker]
    have hiff : ((I pi, I pi1) = (J pi, J pi1)) ↔ (I = J) := by
      constructor
      · intro h; rcases Prod.mk.inj h with ⟨h0, h1⟩
        funext r
        by_cases hr0 : r.val = i
        · have : r = pi := Fin.ext hr0; subst this; exact h0
        · by_cases hr1 : r.val = i + 1
          · have : r = pi1 := Fin.ext hr1; subst this; exact h1
          · exact hrest r hr0 hr1
      · intro h; subst h; rfl
    by_cases hIJ : I = J
    · rw [if_pos (hiff.mpr hIJ), if_pos hIJ]
    · rw [if_neg (fun h => hIJ (hiff.mp h)), if_neg hIJ]
  · have hzero : ∀ x y : Fin d,
        localMat Y.mat i hi (tupleUpdate (tupleUpdate I pi x) pi1 y) J = 0 := by
      intro x y; simp only [localMat]; rw [if_neg]
      intro hcond; apply hrest; intro r hri hri1
      have hr1 : r ≠ pi1 := fun h => hri1 (congrArg Fin.val h)
      have hr0 : r ≠ pi := fun h => hri (congrArg Fin.val h)
      have := hcond r hri hri1
      simp only [tupleUpdate, if_neg hr1, if_neg hr0] at this
      exact this
    have hsum0 : sumFin d (fun x => sumFin d (fun y =>
          Y.invMat (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) x y *
          localMat Y.mat i hi (tupleUpdate (tupleUpdate I ⟨i, by omega⟩ x) ⟨i + 1, hi⟩ y) J)) = 0 := by
      apply sumFin_eq_zero; intro x; apply sumFin_eq_zero; intro y
      change Y.invMat (I pi) (I pi1) x y * localMat Y.mat i hi (tupleUpdate (tupleUpdate I pi x) pi1 y) J = 0
      rw [hzero x y, mul_zero]
    rw [hsum0]
    simp only [matId, kronecker]; rw [if_neg]
    intro h; subst h; exact hrest (fun _ _ _ => rfl)

private theorem localMat_far_comm {k : Type} [Field k] {d n : Nat}
    (M₁ M₂ : Fin d → Fin d → Fin d → Fin d → k)
    (i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n) (hfar : i + 1 < j) :
    matMul (localMat M₁ i hi) (localMat M₂ j hj) =
    matMul (localMat M₂ j hj) (localMat M₁ i hi) := by
  funext I J
  rw [localMat_mul_eq, localMat_mul_eq]
  let pi : Fin n := ⟨i, by omega⟩
  let pi1 : Fin n := ⟨i + 1, hi⟩
  let pj : Fin n := ⟨j, by omega⟩
  let pj1 : Fin n := ⟨j + 1, hj⟩
  have hpi_pi1 : pi ≠ pi1 := by intro h; have := congrArg Fin.val h; simp only [pi, pi1] at this; omega
  have hpj_pj1 : pj ≠ pj1 := by intro h; have := congrArg Fin.val h; simp only [pj, pj1] at this; omega
  have hpi_pj : pi ≠ pj := by intro h; have := congrArg Fin.val h; simp only [pi, pj] at this; omega
  have hpi_pj1 : pi ≠ pj1 := by intro h; have := congrArg Fin.val h; simp only [pi, pj1] at this; omega
  have hpi1_pj : pi1 ≠ pj := by intro h; have := congrArg Fin.val h; simp only [pi1, pj] at this; omega
  have hpi1_pj1 : pi1 ≠ pj1 := by intro h; have := congrArg Fin.val h; simp only [pi1, pj1] at this; omega
  by_cases hrest : ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → r.val ≠ j → r.val ≠ j + 1 → I r = J r
  · have hL : ∀ x y : Fin d,
        localMat M₂ j hj (tupleUpdate (tupleUpdate I pi x) pi1 y) J =
        kronecker x (J pi) * kronecker y (J pi1) * M₂ (I pj) (I pj1) (J pj) (J pj1) := by
      intro x y; simp only [localMat]
      have hiff : (∀ r : Fin n, r.val ≠ j → r.val ≠ j + 1 →
            tupleUpdate (tupleUpdate I pi x) pi1 y r = J r) ↔ (x = J pi ∧ y = J pi1) := by
        constructor
        · intro h
          constructor
          · have := h pi (by intro hv; simp only [pi] at hv; omega) (by intro hv; simp only [pi] at hv; omega)
            simp only [tupleUpdate, if_neg hpi_pi1] at this; exact this
          · have := h pi1 (by intro hv; simp only [pi1] at hv; omega) (by intro hv; simp only [pi1] at hv; omega)
            simp only [tupleUpdate, ite_true] at this; exact this
        · rintro ⟨hx, hy⟩ r hrj hrj1
          by_cases hr0 : r = pi
          · subst hr0; simp only [tupleUpdate, if_neg hpi_pi1]; exact hx
          · by_cases hr1 : r = pi1
            · subst hr1; simp only [tupleUpdate, ite_true]; exact hy
            · simp only [tupleUpdate, if_neg hr1, if_neg hr0]
              exact hrest r (fun hv => hr0 (Fin.ext hv)) (fun hv => hr1 (Fin.ext hv)) hrj hrj1
      by_cases hxy : x = J pi ∧ y = J pi1
      · rw [if_pos (hiff.mpr hxy)]
        have hpj' : tupleUpdate (tupleUpdate I pi x) pi1 y ⟨j, Nat.lt_of_succ_lt hj⟩ = I pj := by
          change tupleUpdate (tupleUpdate I pi x) pi1 y pj = I pj
          simp only [tupleUpdate, if_neg hpi1_pj.symm, if_neg hpi_pj.symm]
        have hpj1' : tupleUpdate (tupleUpdate I pi x) pi1 y ⟨j + 1, hj⟩ = I pj1 := by
          change tupleUpdate (tupleUpdate I pi x) pi1 y pj1 = I pj1
          simp only [tupleUpdate, if_neg hpi1_pj1.symm, if_neg hpi_pj1.symm]
        rw [hpj', hpj1']
        simp only [kronecker, if_pos hxy.1, if_pos hxy.2, one_mul]; rfl
      · rw [if_neg (fun h => hxy (hiff.mp h))]
        simp only [kronecker]
        by_cases hx : x = J pi
        · have hy : y ≠ J pi1 := fun hy => hxy ⟨hx, hy⟩
          rw [if_pos hx, if_neg hy, mul_zero, zero_mul]
        · rw [if_neg hx, zero_mul, zero_mul]
    have hR : ∀ x y : Fin d,
        localMat M₁ i hi (tupleUpdate (tupleUpdate I pj x) pj1 y) J =
        kronecker x (J pj) * kronecker y (J pj1) * M₁ (I pi) (I pi1) (J pi) (J pi1) := by
      intro x y; simp only [localMat]
      have hiff : (∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 →
            tupleUpdate (tupleUpdate I pj x) pj1 y r = J r) ↔ (x = J pj ∧ y = J pj1) := by
        constructor
        · intro h
          constructor
          · have := h pj (by intro hv; simp only [pj] at hv; omega) (by intro hv; simp only [pj] at hv; omega)
            simp only [tupleUpdate, if_neg hpj_pj1] at this; exact this
          · have := h pj1 (by intro hv; simp only [pj1] at hv; omega) (by intro hv; simp only [pj1] at hv; omega)
            simp only [tupleUpdate, ite_true] at this; exact this
        · rintro ⟨hx, hy⟩ r hri hri1
          by_cases hr0 : r = pj
          · subst hr0; simp only [tupleUpdate, if_neg hpj_pj1]; exact hx
          · by_cases hr1 : r = pj1
            · subst hr1; simp only [tupleUpdate, ite_true]; exact hy
            · simp only [tupleUpdate, if_neg hr1, if_neg hr0]
              exact hrest r hri hri1 (fun hv => hr0 (Fin.ext hv)) (fun hv => hr1 (Fin.ext hv))
      by_cases hxy : x = J pj ∧ y = J pj1
      · rw [if_pos (hiff.mpr hxy)]
        have hpi' : tupleUpdate (tupleUpdate I pj x) pj1 y ⟨i, Nat.lt_of_succ_lt hi⟩ = I pi := by
          change tupleUpdate (tupleUpdate I pj x) pj1 y pi = I pi
          simp only [tupleUpdate, if_neg hpi_pj1, if_neg hpi_pj]
        have hpi1' : tupleUpdate (tupleUpdate I pj x) pj1 y ⟨i + 1, hi⟩ = I pi1 := by
          change tupleUpdate (tupleUpdate I pj x) pj1 y pi1 = I pi1
          simp only [tupleUpdate, if_neg hpi1_pj1, if_neg hpi1_pj]
        rw [hpi', hpi1']
        simp only [kronecker, if_pos hxy.1, if_pos hxy.2, one_mul]; rfl
      · rw [if_neg (fun h => hxy (hiff.mp h))]
        simp only [kronecker]
        by_cases hx : x = J pj
        · have hy : y ≠ J pj1 := fun hy => hxy ⟨hx, hy⟩
          rw [if_pos hx, if_neg hy, mul_zero, zero_mul]
        · rw [if_neg hx, zero_mul, zero_mul]
    have hsumL : sumFin d (fun x => sumFin d (fun y =>
          M₁ (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) x y *
          localMat M₂ j hj (tupleUpdate (tupleUpdate I ⟨i, by omega⟩ x) ⟨i + 1, hi⟩ y) J)) =
        sumFin d (fun x => sumFin d (fun y =>
          M₁ (I pi) (I pi1) x y * (kronecker x (J pi) * kronecker y (J pi1) * M₂ (I pj) (I pj1) (J pj) (J pj1)))) := by
      apply sumFin_congr; intro x; apply sumFin_congr; intro y; exact congrArg (_ * ·) (hL x y)
    have hsumR : sumFin d (fun x => sumFin d (fun y =>
          M₂ (I ⟨j, by omega⟩) (I ⟨j + 1, hj⟩) x y *
          localMat M₁ i hi (tupleUpdate (tupleUpdate I ⟨j, by omega⟩ x) ⟨j + 1, hj⟩ y) J)) =
        sumFin d (fun x => sumFin d (fun y =>
          M₂ (I pj) (I pj1) x y * (kronecker x (J pj) * kronecker y (J pj1) * M₁ (I pi) (I pi1) (J pi) (J pi1)))) := by
      apply sumFin_congr; intro x; apply sumFin_congr; intro y; exact congrArg (_ * ·) (hR x y)
    rw [hsumL, hsumR]
    have hEvalL :
        sumFin d (fun x => sumFin d (fun y =>
          M₁ (I pi) (I pi1) x y * (kronecker x (J pi) * kronecker y (J pi1) * M₂ (I pj) (I pj1) (J pj) (J pj1)))) =
        M₁ (I pi) (I pi1) (J pi) (J pi1) * M₂ (I pj) (I pj1) (J pj) (J pj1) := by
      have h1 : ∀ x,
          sumFin d (fun y =>
            M₁ (I pi) (I pi1) x y * (kronecker x (J pi) * kronecker y (J pi1) * M₂ (I pj) (I pj1) (J pj) (J pj1))) =
          (M₁ (I pi) (I pi1) x (J pi1) * M₂ (I pj) (I pj1) (J pj) (J pj1)) * kronecker x (J pi) := by
        intro x
        have : (fun y =>
            M₁ (I pi) (I pi1) x y * (kronecker x (J pi) * kronecker y (J pi1) * M₂ (I pj) (I pj1) (J pj) (J pj1))) =
          (fun y =>
            (M₁ (I pi) (I pi1) x y * M₂ (I pj) (I pj1) (J pj) (J pj1) * kronecker x (J pi)) * kronecker y (J pi1)) := by
          funext y
          have h4 : ∀ a b c d : k, a * (b * c * d) = a * d * b * c := fun a b c d => by
            rw [mul_comm b c, mul_assoc c b d, mul_comm c (b * d), ← mul_assoc a (b * d) c,
                mul_comm b d, ← mul_assoc a d b]
          exact h4 _ _ _ _
        rw [this, sumFin_kron_right]
      simp only [h1, sumFin_kron_right]
    have hEvalR :
        sumFin d (fun x => sumFin d (fun y =>
          M₂ (I pj) (I pj1) x y * (kronecker x (J pj) * kronecker y (J pj1) * M₁ (I pi) (I pi1) (J pi) (J pi1)))) =
        M₂ (I pj) (I pj1) (J pj) (J pj1) * M₁ (I pi) (I pi1) (J pi) (J pi1) := by
      have h1 : ∀ x,
          sumFin d (fun y =>
            M₂ (I pj) (I pj1) x y * (kronecker x (J pj) * kronecker y (J pj1) * M₁ (I pi) (I pi1) (J pi) (J pi1))) =
          (M₂ (I pj) (I pj1) x (J pj1) * M₁ (I pi) (I pi1) (J pi) (J pi1)) * kronecker x (J pj) := by
        intro x
        have : (fun y =>
            M₂ (I pj) (I pj1) x y * (kronecker x (J pj) * kronecker y (J pj1) * M₁ (I pi) (I pi1) (J pi) (J pi1))) =
          (fun y =>
            (M₂ (I pj) (I pj1) x y * M₁ (I pi) (I pi1) (J pi) (J pi1) * kronecker x (J pj)) * kronecker y (J pj1)) := by
          funext y
          have h4 : ∀ a b c d : k, a * (b * c * d) = a * d * b * c := fun a b c d => by
            rw [mul_comm b c, mul_assoc c b d, mul_comm c (b * d), ← mul_assoc a (b * d) c,
                mul_comm b d, ← mul_assoc a d b]
          exact h4 _ _ _ _
        rw [this, sumFin_kron_right]
      simp only [h1, sumFin_kron_right]
    rw [hEvalL, hEvalR, mul_comm]
  · have hL0 : ∀ x y : Fin d,
        localMat M₂ j hj (tupleUpdate (tupleUpdate I pi x) pi1 y) J = 0 := by
      intro x y; simp only [localMat]; rw [if_neg]
      intro hcond; apply hrest; intro r hri hri1 hrj hrj1
      have := hcond r hrj hrj1
      have hr1 : r ≠ pi1 := fun h => hri1 (congrArg Fin.val h)
      have hr0 : r ≠ pi := fun h => hri (congrArg Fin.val h)
      simp only [tupleUpdate, if_neg hr1, if_neg hr0] at this; exact this
    have hR0 : ∀ x y : Fin d,
        localMat M₁ i hi (tupleUpdate (tupleUpdate I pj x) pj1 y) J = 0 := by
      intro x y; simp only [localMat]; rw [if_neg]
      intro hcond; apply hrest; intro r hri hri1 hrj hrj1
      have := hcond r hri hri1
      have hr1 : r ≠ pj1 := fun h => hrj1 (congrArg Fin.val h)
      have hr0 : r ≠ pj := fun h => hrj (congrArg Fin.val h)
      simp only [tupleUpdate, if_neg hr1, if_neg hr0] at this; exact this
    have hsumL0 : sumFin d (fun x => sumFin d (fun y =>
          M₁ (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) x y *
          localMat M₂ j hj (tupleUpdate (tupleUpdate I ⟨i, by omega⟩ x) ⟨i + 1, hi⟩ y) J)) = 0 := by
      apply sumFin_eq_zero; intro x; apply sumFin_eq_zero; intro y
      change M₁ (I pi) (I pi1) x y * localMat M₂ j hj (tupleUpdate (tupleUpdate I pi x) pi1 y) J = 0
      rw [hL0 x y, mul_zero]
    have hsumR0 : sumFin d (fun x => sumFin d (fun y =>
          M₂ (I ⟨j, by omega⟩) (I ⟨j + 1, hj⟩) x y *
          localMat M₁ i hi (tupleUpdate (tupleUpdate I ⟨j, by omega⟩ x) ⟨j + 1, hj⟩ y) J)) = 0 := by
      apply sumFin_eq_zero; intro x; apply sumFin_eq_zero; intro y
      change M₂ (I pj) (I pj1) x y * localMat M₁ i hi (tupleUpdate (tupleUpdate I pj x) pj1 y) J = 0
      rw [hR0 x y, mul_zero]
    rw [hsumL0, hsumR0]

private theorem localMat_braid {k : Type} [Field k] {d n : Nat}
    (Y : YBOperator k d) (i : Nat) (hi : i + 1 < n) (hi1 : i + 2 < n) :
    matMul (matMul (localMat Y.mat i hi) (localMat Y.mat (i + 1) hi1)) (localMat Y.mat i hi) =
    matMul (matMul (localMat Y.mat (i + 1) hi1) (localMat Y.mat i hi)) (localMat Y.mat (i + 1) hi1) := by
  funext I J
  rw [matMul_assoc, matMul_assoc, localMat_mul_eq, localMat_mul_eq]
  let p0 : Fin n := ⟨i, by omega⟩
  let p1 : Fin n := ⟨i + 1, hi⟩
  let p2 : Fin n := ⟨i + 2, hi1⟩
  have h01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; simp only [p0, p1] at this; omega
  have h02 : p0 ≠ p2 := by intro h; have := congrArg Fin.val h; simp only [p0, p2] at this; omega
  have h12 : p1 ≠ p2 := by intro h; have := congrArg Fin.val h; simp only [p1, p2] at this; omega
  have hinnerL : ∀ x y : Fin d,
      matMul (localMat Y.mat (i + 1) hi1) (localMat Y.mat i hi)
        (tupleUpdate (tupleUpdate I p0 x) p1 y) J =
      if ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → r.val ≠ i + 2 → I r = J r then
        sumFin d (fun v => sumFin d (fun w =>
          Y.mat y (I p2) v w * Y.mat x v (J p0) (J p1) * kronecker w (J p2)))
      else 0 := by
    intro x y
    rw [localMat_mul_eq]
    by_cases hrest : ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → r.val ≠ i + 2 → I r = J r
    · rw [if_pos hrest]
      have hstep : ∀ v w : Fin d,
          Y.mat (tupleUpdate (tupleUpdate I p0 x) p1 y p1)
                (tupleUpdate (tupleUpdate I p0 x) p1 y p2) v w *
          localMat Y.mat i hi
            (tupleUpdate (tupleUpdate (tupleUpdate (tupleUpdate I p0 x) p1 y) p1 v) p2 w) J =
          Y.mat y (I p2) v w * Y.mat x v (J p0) (J p1) * kronecker w (J p2) := by
        intro v w
        let T := tupleUpdate (tupleUpdate (tupleUpdate (tupleUpdate I p0 x) p1 y) p1 v) p2 w
        have h1 : tupleUpdate (tupleUpdate I p0 x) p1 y p1 = y := by simp only [tupleUpdate, ite_true]
        have h2 : tupleUpdate (tupleUpdate I p0 x) p1 y p2 = I p2 := by
          simp only [tupleUpdate, if_neg h12.symm, if_neg h02.symm]
        have hT0 : T ⟨i, Nat.lt_of_succ_lt hi⟩ = x := by
          change T p0 = x; simp only [T, tupleUpdate, if_neg h02, if_neg h01, ite_true]
        have hT1 : T ⟨i + 1, hi⟩ = v := by
          change T p1 = v; simp only [T, tupleUpdate, if_neg h12, ite_true]
        have hiff : (∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → T r = J r) ↔ w = J p2 := by
          constructor
          · intro h
            have := h p2 (by intro hv; simp only [p2] at hv; omega) (by intro hv; simp only [p2] at hv; omega)
            simp only [T, tupleUpdate, ite_true] at this; exact this
          · intro hw r hri hri1
            by_cases hr2 : r = p2
            · subst hr2; simp only [T, tupleUpdate, ite_true]; exact hw
            · have hr1 : r ≠ p1 := fun h => hri1 (congrArg Fin.val h)
              have hr0 : r ≠ p0 := fun h => hri (congrArg Fin.val h)
              simp only [T, tupleUpdate, if_neg hr2, if_neg hr1, if_neg hr0]
              exact hrest r hri hri1 (fun hv => hr2 (Fin.ext hv))
        rw [h1, h2]
        change Y.mat y (I p2) v w * localMat Y.mat i hi T J = _
        simp only [localMat]
        by_cases hw : w = J p2
        · rw [if_pos (hiff.mpr hw), hT0, hT1]
          simp only [kronecker, if_pos hw, mul_one]; rfl
        · rw [if_neg (fun h => hw (hiff.mp h)), mul_zero]
          simp only [kronecker, if_neg hw, mul_zero]
      apply sumFin_congr; intro v; apply sumFin_congr; intro w; exact hstep v w
    · rw [if_neg hrest]
      apply sumFin_eq_zero; intro v
      apply sumFin_eq_zero; intro w
      have hz : localMat Y.mat i hi
          (tupleUpdate (tupleUpdate (tupleUpdate (tupleUpdate I p0 x) p1 y) p1 v) p2 w) J = 0 := by
        simp only [localMat]; rw [if_neg]
        intro hcond; apply hrest; intro r hri hri1 hri2
        have hr2 : r ≠ p2 := fun h => hri2 (congrArg Fin.val h)
        have hr1 : r ≠ p1 := fun h => hri1 (congrArg Fin.val h)
        have hr0 : r ≠ p0 := fun h => hri (congrArg Fin.val h)
        have := hcond r hri hri1
        simp only [tupleUpdate, if_neg hr2, if_neg hr1, if_neg hr0] at this; exact this
      rw [hz, mul_zero]
  have hinnerR : ∀ y z : Fin d,
      matMul (localMat Y.mat i hi) (localMat Y.mat (i + 1) hi1)
        (tupleUpdate (tupleUpdate I p1 y) p2 z) J =
      if ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → r.val ≠ i + 2 → I r = J r then
        sumFin d (fun u => sumFin d (fun v =>
          Y.mat (I p0) y u v * Y.mat v z (J p1) (J p2) * kronecker u (J p0)))
      else 0 := by
    intro y z
    rw [localMat_mul_eq]
    by_cases hrest : ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → r.val ≠ i + 2 → I r = J r
    · rw [if_pos hrest]
      have hstep : ∀ u v : Fin d,
          Y.mat (tupleUpdate (tupleUpdate I p1 y) p2 z p0)
                (tupleUpdate (tupleUpdate I p1 y) p2 z p1) u v *
          localMat Y.mat (i + 1) hi1
            (tupleUpdate (tupleUpdate (tupleUpdate (tupleUpdate I p1 y) p2 z) p0 u) p1 v) J =
          Y.mat (I p0) y u v * Y.mat v z (J p1) (J p2) * kronecker u (J p0) := by
        intro u v
        let T := tupleUpdate (tupleUpdate (tupleUpdate (tupleUpdate I p1 y) p2 z) p0 u) p1 v
        have h1 : tupleUpdate (tupleUpdate I p1 y) p2 z p0 = I p0 := by
          simp only [tupleUpdate, if_neg h02, if_neg h01]
        have h2 : tupleUpdate (tupleUpdate I p1 y) p2 z p1 = y := by
          simp only [tupleUpdate, if_neg h12, ite_true]
        have hT1 : T ⟨i + 1, Nat.lt_of_succ_lt hi1⟩ = v := by
          change T p1 = v; simp only [T, tupleUpdate, ite_true]
        have hT2 : T ⟨i + 2, hi1⟩ = z := by
          change T p2 = z; simp only [T, tupleUpdate, if_neg h12.symm, if_neg h02.symm, ite_true]
        have hiff : (∀ r : Fin n, r.val ≠ i + 1 → r.val ≠ i + 2 → T r = J r) ↔ u = J p0 := by
          constructor
          · intro h
            have := h p0 (by intro hv; simp only [p0] at hv; omega) (by intro hv; simp only [p0] at hv; omega)
            simp only [T, tupleUpdate, if_neg h01, ite_true] at this; exact this
          · intro hu r hri1 hri2
            by_cases hr0 : r = p0
            · subst hr0; simp only [T, tupleUpdate, if_neg h01, ite_true]; exact hu
            · have hr1 : r ≠ p1 := fun h => hri1 (congrArg Fin.val h)
              have hr2 : r ≠ p2 := fun h => hri2 (congrArg Fin.val h)
              simp only [T, tupleUpdate, if_neg hr1, if_neg hr0, if_neg hr2]
              exact hrest r (fun hv => hr0 (Fin.ext hv)) hri1 hri2
        rw [h1, h2]
        change Y.mat (I p0) y u v * localMat Y.mat (i + 1) hi1 T J = _
        simp only [localMat]
        by_cases hu : u = J p0
        · rw [if_pos (hiff.mpr hu), hT1, hT2]
          simp only [kronecker, if_pos hu, mul_one]; rfl
        · rw [if_neg (fun h => hu (hiff.mp h)), mul_zero]
          simp only [kronecker, if_neg hu, mul_zero]
      apply sumFin_congr; intro u; apply sumFin_congr; intro v; exact hstep u v
    · rw [if_neg hrest]
      apply sumFin_eq_zero; intro u
      apply sumFin_eq_zero; intro v
      have hz : localMat Y.mat (i + 1) hi1
          (tupleUpdate (tupleUpdate (tupleUpdate (tupleUpdate I p1 y) p2 z) p0 u) p1 v) J = 0 := by
        simp only [localMat]; rw [if_neg]
        intro hcond; apply hrest; intro r hri hri1 hri2
        have hr2 : r ≠ p2 := fun h => hri2 (congrArg Fin.val h)
        have hr1 : r ≠ p1 := fun h => hri1 (congrArg Fin.val h)
        have hr0 : r ≠ p0 := fun h => hri (congrArg Fin.val h)
        have := hcond r hri1 hri2
        simp only [tupleUpdate, if_neg hr1, if_neg hr0, if_neg hr2] at this; exact this
      rw [hz, mul_zero]
  have hsumL : sumFin d (fun x => sumFin d (fun y =>
        Y.mat (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) x y *
        matMul (localMat Y.mat (i + 1) hi1) (localMat Y.mat i hi)
          (tupleUpdate (tupleUpdate I ⟨i, by omega⟩ x) ⟨i + 1, hi⟩ y) J)) =
      sumFin d (fun x => sumFin d (fun y =>
        Y.mat (I p0) (I p1) x y *
        if ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → r.val ≠ i + 2 → I r = J r then
          sumFin d (fun v => sumFin d (fun w => Y.mat y (I p2) v w * Y.mat x v (J p0) (J p1) * kronecker w (J p2)))
        else 0)) := by
    apply sumFin_congr; intro x; apply sumFin_congr; intro y; exact congrArg (_ * ·) (hinnerL x y)
  have hsumR : sumFin d (fun y => sumFin d (fun z =>
        Y.mat (I ⟨i + 1, by omega⟩) (I ⟨i + 2, hi1⟩) y z *
        matMul (localMat Y.mat i hi) (localMat Y.mat (i + 1) hi1)
          (tupleUpdate (tupleUpdate I ⟨i + 1, by omega⟩ y) ⟨i + 2, hi1⟩ z) J)) =
      sumFin d (fun y => sumFin d (fun z =>
        Y.mat (I p1) (I p2) y z *
        if ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → r.val ≠ i + 2 → I r = J r then
          sumFin d (fun u => sumFin d (fun v => Y.mat (I p0) y u v * Y.mat v z (J p1) (J p2) * kronecker u (J p0)))
        else 0)) := by
    apply sumFin_congr; intro y; apply sumFin_congr; intro z; exact congrArg (_ * ·) (hinnerR y z)
  rw [hsumL, hsumR]
  by_cases hrest : ∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → r.val ≠ i + 2 → I r = J r
  · simp only [if_pos hrest]
    have hybe := Y.ybe (I p0) (I p1) (I p2) (J p0) (J p1) (J p2)
    have hLsim :
        sumFin d (fun x => sumFin d (fun y => sumFin d (fun z =>
          sumFin d (fun u => sumFin d (fun v => sumFin d (fun w =>
            Y.mat (I p0) (I p1) x y * kronecker (I p2) z *
            kronecker x u * Y.mat y z v w *
            Y.mat u v (J p0) (J p1) * kronecker w (J p2))))))) =
        sumFin d (fun x => sumFin d (fun y =>
          Y.mat (I p0) (I p1) x y *
          sumFin d (fun v => sumFin d (fun w =>
            Y.mat y (I p2) v w * Y.mat x v (J p0) (J p1) * kronecker w (J p2))))) := by
      apply sumFin_congr; intro x
      apply sumFin_congr; intro y
      have h1 : ∀ z,
          sumFin d (fun u => sumFin d (fun v => sumFin d (fun w =>
            Y.mat (I p0) (I p1) x y * kronecker (I p2) z *
            kronecker x u * Y.mat y z v w *
            Y.mat u v (J p0) (J p1) * kronecker w (J p2)))) =
          kronecker (I p2) z * (Y.mat (I p0) (I p1) x y *
            sumFin d (fun v => sumFin d (fun w =>
              Y.mat y z v w * Y.mat x v (J p0) (J p1) * kronecker w (J p2)))) := by
        intro z
        have hu : ∀ u,
            sumFin d (fun v => sumFin d (fun w =>
              Y.mat (I p0) (I p1) x y * kronecker (I p2) z *
              kronecker x u * Y.mat y z v w *
              Y.mat u v (J p0) (J p1) * kronecker w (J p2))) =
            kronecker x u * (kronecker (I p2) z * (Y.mat (I p0) (I p1) x y *
              sumFin d (fun v => sumFin d (fun w =>
                Y.mat y z v w * Y.mat u v (J p0) (J p1) * kronecker w (J p2))))) := by
          intro u
          rw [← sumFin_smul_left, ← sumFin_smul_left, ← sumFin_smul_left]
          apply sumFin_congr; intro v
          rw [← sumFin_smul_left, ← sumFin_smul_left, ← sumFin_smul_left]
          apply sumFin_congr; intro w
          have hc1 : ∀ a b c d : k, a * (b * (c * d)) = c * (b * (a * d)) := fun a b c d => by
            rw [← mul_assoc b c d, mul_comm b c, mul_assoc c b d, ← mul_assoc a c, mul_comm a c,
                mul_assoc c a, ← mul_assoc a b d, mul_comm a b, mul_assoc b a d]
          rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, hc1]
        simp only [hu, sumFin_kron_left]
      simp only [h1, sumFin_kron_left]
    have hRsim :
        sumFin d (fun x => sumFin d (fun y => sumFin d (fun z =>
          sumFin d (fun u => sumFin d (fun v => sumFin d (fun w =>
            kronecker (I p0) x * Y.mat (I p1) (I p2) y z *
            Y.mat x y u v * kronecker z w *
            kronecker u (J p0) * Y.mat v w (J p1) (J p2))))))) =
        sumFin d (fun y => sumFin d (fun z =>
          Y.mat (I p1) (I p2) y z *
          sumFin d (fun u => sumFin d (fun v =>
            Y.mat (I p0) y u v * Y.mat v z (J p1) (J p2) * kronecker u (J p0))))) := by
      have hx : ∀ x,
          sumFin d (fun y => sumFin d (fun z =>
            sumFin d (fun u => sumFin d (fun v => sumFin d (fun w =>
              kronecker (I p0) x * Y.mat (I p1) (I p2) y z *
              Y.mat x y u v * kronecker z w *
              kronecker u (J p0) * Y.mat v w (J p1) (J p2)))))) =
          kronecker (I p0) x *
            sumFin d (fun y => sumFin d (fun z =>
              Y.mat (I p1) (I p2) y z *
              sumFin d (fun u => sumFin d (fun v =>
                Y.mat x y u v * Y.mat v z (J p1) (J p2) * kronecker u (J p0))))) := by
        intro x
        rw [← sumFin_smul_left]
        apply sumFin_congr; intro y
        rw [← sumFin_smul_left]
        apply sumFin_congr; intro z
        rw [← sumFin_smul_left, ← sumFin_smul_left]
        apply sumFin_congr; intro u
        rw [← sumFin_smul_left, ← sumFin_smul_left]
        apply sumFin_congr; intro v
        have hw : (fun w =>
            kronecker (I p0) x * Y.mat (I p1) (I p2) y z *
            Y.mat x y u v * kronecker z w *
            kronecker u (J p0) * Y.mat v w (J p1) (J p2)) =
          (fun w =>
            kronecker z w * (kronecker (I p0) x * (Y.mat (I p1) (I p2) y z *
              (Y.mat x y u v * Y.mat v w (J p1) (J p2) * kronecker u (J p0))))) := by
          funext w
          have hc2 : ∀ a b c d e f : k, a * b * c * d * e * f = d * (a * (b * (c * f * e))) := fun a b c d e f => by
            rw [mul_comm (a * b * c) d, mul_assoc d (a * b * c) e, mul_assoc d (a * b * c * e) f]
            congr 1
            rw [mul_assoc a b c, mul_assoc a (b * c) e, mul_assoc a (b * c * e) f]
            congr 1
            rw [mul_assoc b c e, mul_assoc b (c * e) f]
            congr 1
            rw [mul_assoc c e f, mul_comm e f, ← mul_assoc c f e]
          exact hc2 _ _ _ _ _ _
        rw [hw, sumFin_kron_left]
      simp only [hx, sumFin_kron_left]
    rw [← hLsim, ← hRsim, hybe]
  · simp only [if_neg hrest, mul_zero]

private theorem moveOneAcross_far_left {k : Type} [Field k] {d N : Nat}
    (Y : YBOperator k d) (M : Fin d → Fin d → Fin d → Fin d → k)
    (pos : Nat) :
    ∀ (t : Nat) (h : pos + t < N) (i : Nat) (hi : i + 1 < N),
      i + 1 < pos →
      matMul (ybWordMat Y N (moveOneAcross pos t h)) (localMat M i hi) =
      matMul (localMat M i hi) (ybWordMat Y N (moveOneAcross pos t h))
  | 0, _, _, _, _ => by
      simp only [moveOneAcross, ybWordMat, matMul_id_left, matMul_id_right]
  | t + 1, h, i, hi, hlt => by
      simp only [moveOneAcross, ybWordMat]
      have hcomm : matMul (localMat Y.mat pos (by omega)) (localMat M i hi) =
          matMul (localMat M i hi) (localMat Y.mat pos (by omega)) :=
        (localMat_far_comm M Y.mat i pos hi (by omega) hlt).symm
      rw [matMul_assoc, hcomm, ← matMul_assoc,
          moveOneAcross_far_left Y M (pos + 1) t (by omega) i hi (by omega),
          matMul_assoc]

private theorem moveOneAcross_far_right {k : Type} [Field k] {d N : Nat}
    (Y : YBOperator k d) (M : Fin d → Fin d → Fin d → Fin d → k)
    (pos : Nat) :
    ∀ (t : Nat) (h : pos + t < N) (i : Nat) (hi : i + 1 < N),
      pos + t < i →
      matMul (ybWordMat Y N (moveOneAcross pos t h)) (localMat M i hi) =
      matMul (localMat M i hi) (ybWordMat Y N (moveOneAcross pos t h))
  | 0, _, _, _, _ => by
      simp only [moveOneAcross, ybWordMat, matMul_id_left, matMul_id_right]
  | t + 1, h, i, hi, hlt => by
      simp only [moveOneAcross, ybWordMat]
      rw [matMul_assoc,
          localMat_far_comm Y.mat M pos i (by omega) hi (by omega),
          ← matMul_assoc,
          moveOneAcross_far_right Y M (pos + 1) t (by omega) i hi (by omega),
          matMul_assoc]

private theorem localMat_idx_eq {k : Type} [Field k] {d N : Nat}
    (M : Fin d → Fin d → Fin d → Fin d → k) {i j : Nat} (hi : i + 1 < N) (hj : j + 1 < N) (h : i = j) :
    localMat M i hi = localMat M j hj := by subst h; rfl

private theorem moveOneAcross_slide_gen {k : Type} [Field k] {d N : Nat}
    (Y : YBOperator k d) (pos : Nat) :
    ∀ (t : Nat) (h : pos + t < N) (i : Nat) (hi : i + 1 < N)
      (hlo : pos + 1 ≤ i) (_ : i + 1 ≤ pos + t),
      matMul (ybWordMat Y N (moveOneAcross pos t h)) (localMat Y.mat i hi) =
      matMul (localMat Y.mat (i - 1) (by omega)) (ybWordMat Y N (moveOneAcross pos t h))
  | 0, _, _, _, hlo, hhi => by omega
  | 1, _, _, _, hlo, hhi => by omega
  | t + 2, h, i, hi, hlo, hhi => by
      by_cases heq : i = pos + 1
      · subst heq
        simp only [moveOneAcross, ybWordMat]
        rw [localMat_idx_eq Y.mat (by omega) (by omega) (show pos + 1 - 1 = pos by omega)]
        have hstep :
            matMul (matMul (matMul (ybWordMat Y N (moveOneAcross (pos + 2) t (by omega)))
              (localMat Y.mat (pos + 1) (by omega))) (localMat Y.mat pos (by omega)))
              (localMat Y.mat (pos + 1) hi) =
            matMul (ybWordMat Y N (moveOneAcross (pos + 2) t (by omega)))
              (matMul (matMul (localMat Y.mat (pos + 1) (by omega)) (localMat Y.mat pos (by omega)))
                (localMat Y.mat (pos + 1) hi)) := by
          rw [matMul_assoc, matMul_assoc, matMul_assoc]
        rw [hstep, ← localMat_braid Y pos (by omega) hi]
        rw [← matMul_assoc, ← matMul_assoc,
            moveOneAcross_far_left Y Y.mat (pos + 2) t (by omega) pos (by omega) (by omega),
            matMul_assoc, matMul_assoc, ← matMul_assoc (ybWordMat Y N (moveOneAcross (pos + 2) t _))]
      · have hgt : pos + 1 < i := by omega
        have hmo : moveOneAcross pos (t + 2) h =
            BraidWord.comp (moveOneAcross (pos + 1) (t + 1) (by omega)) (BraidWord.gen pos (by omega)) := rfl
        rw [hmo]
        simp only [ybWordMat]
        rw [matMul_assoc,
            localMat_far_comm Y.mat Y.mat pos i (by omega) hi hgt,
            ← matMul_assoc,
            moveOneAcross_slide_gen Y (pos + 1) (t + 1) (by omega) i hi (by omega) (by omega),
            matMul_assoc]

private theorem moveOneAcross_slide_invGen {k : Type} [Field k] {d N : Nat}
    (Y : YBOperator k d) (pos t : Nat) (h : pos + t < N) (i : Nat) (hi : i + 1 < N)
    (hlo : pos + 1 ≤ i) (hhi : i + 1 ≤ pos + t) :
    matMul (ybWordMat Y N (moveOneAcross pos t h)) (localMat Y.invMat i hi) =
    matMul (localMat Y.invMat (i - 1) (by omega)) (ybWordMat Y N (moveOneAcross pos t h)) := by
  have hgen := moveOneAcross_slide_gen Y pos t h i hi hlo hhi
  calc matMul (ybWordMat Y N (moveOneAcross pos t h)) (localMat Y.invMat i hi)
      = matMul (matId d N) (matMul (ybWordMat Y N (moveOneAcross pos t h)) (localMat Y.invMat i hi)) :=
          (matMul_id_left _).symm
    _ = matMul (matMul (localMat Y.invMat (i - 1) (by omega)) (localMat Y.mat (i - 1) (by omega)))
          (matMul (ybWordMat Y N (moveOneAcross pos t h)) (localMat Y.invMat i hi)) := by
          rw [localMat_inv_mul]
    _ = matMul (localMat Y.invMat (i - 1) (by omega))
          (matMul (matMul (localMat Y.mat (i - 1) (by omega)) (ybWordMat Y N (moveOneAcross pos t h)))
            (localMat Y.invMat i hi)) := by
          rw [matMul_assoc, matMul_assoc]
    _ = matMul (localMat Y.invMat (i - 1) (by omega))
          (matMul (ybWordMat Y N (moveOneAcross pos t h))
            (matMul (localMat Y.mat i hi) (localMat Y.invMat i hi))) := by
          rw [← hgen, matMul_assoc]
    _ = matMul (localMat Y.invMat (i - 1) (by omega)) (ybWordMat Y N (moveOneAcross pos t h)) := by
          rw [localMat_mul_inv, matMul_id_right]

private theorem moveTwoAcross_slide_gen {k : Type} [Field k] {d N : Nat}
    (Y : YBOperator k d) :
    ∀ (t : Nat) (pos : Nat) (h : pos + 1 + t < N),
      matMul (matMul (ybWordMat Y N (moveOneAcross pos t (by omega)))
        (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega))))
        (localMat Y.mat pos (by omega)) =
      matMul (localMat Y.mat (pos + t) (by omega))
        (matMul (ybWordMat Y N (moveOneAcross pos t (by omega)))
          (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega))))
  | 0, pos, _ => by
      simp only [moveOneAcross, ybWordMat, matMul_id_left, matMul_id_right, Nat.add_zero]
  | t + 1, pos, h => by
      simp only [moveOneAcross, ybWordMat]
      calc matMul (matMul (matMul (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega)))
              (localMat Y.mat pos (by omega)))
            (matMul (ybWordMat Y N (moveOneAcross (pos + 2) t (by omega)))
              (localMat Y.mat (pos + 1) (by omega))))
            (localMat Y.mat pos (by omega))
          = matMul (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega)))
              (matMul (matMul (localMat Y.mat pos (by omega))
                (ybWordMat Y N (moveOneAcross (pos + 2) t (by omega))))
                (matMul (localMat Y.mat (pos + 1) (by omega))
                  (localMat Y.mat pos (by omega)))) := by
              rw [matMul_assoc, matMul_assoc, matMul_assoc, ← matMul_assoc (localMat Y.mat pos _)]
        _ = matMul (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega)))
              (matMul (ybWordMat Y N (moveOneAcross (pos + 2) t (by omega)))
                (matMul (localMat Y.mat pos (by omega))
                  (matMul (localMat Y.mat (pos + 1) (by omega))
                    (localMat Y.mat pos (by omega))))) := by
              rw [← moveOneAcross_far_left Y Y.mat (pos + 2) t (by omega) pos (by omega) (by omega),
                  matMul_assoc]
        _ = matMul (matMul (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega)))
              (ybWordMat Y N (moveOneAcross (pos + 2) t (by omega))))
              (matMul (localMat Y.mat (pos + 1) (by omega))
                (matMul (localMat Y.mat pos (by omega))
                  (localMat Y.mat (pos + 1) (by omega)))) := by
              rw [← matMul_assoc (localMat Y.mat pos _),
                  localMat_braid Y pos (by omega) (by omega),
                  matMul_assoc (localMat Y.mat (pos + 1) _), ← matMul_assoc]
        _ = matMul (matMul (matMul (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega)))
              (ybWordMat Y N (moveOneAcross (pos + 2) t (by omega))))
              (localMat Y.mat (pos + 1) (by omega)))
              (matMul (localMat Y.mat pos (by omega))
                (localMat Y.mat (pos + 1) (by omega))) := by
              rw [← matMul_assoc]
        _ = matMul (matMul (localMat Y.mat (pos + 1 + t) (by omega))
              (matMul (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega)))
                (ybWordMat Y N (moveOneAcross (pos + 2) t (by omega)))))
              (matMul (localMat Y.mat pos (by omega))
                (localMat Y.mat (pos + 1) (by omega))) := by
              rw [moveTwoAcross_slide_gen Y t (pos + 1) (by omega)]
        _ = matMul (localMat Y.mat (pos + (t + 1)) (by omega))
              (matMul (matMul (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega)))
                (localMat Y.mat pos (by omega)))
              (matMul (ybWordMat Y N (moveOneAcross (pos + 2) t (by omega)))
                (localMat Y.mat (pos + 1) (by omega)))) := by
              rw [localMat_idx_eq Y.mat (by omega) (by omega) (show pos + 1 + t = pos + (t + 1) by omega)]
              rw [matMul_assoc, matMul_assoc, matMul_assoc,
                  ← matMul_assoc (ybWordMat Y N (moveOneAcross (pos + 2) t _)) (localMat Y.mat pos _),
                  moveOneAcross_far_left Y Y.mat (pos + 2) t (by omega) pos (by omega) (by omega),
                  matMul_assoc, ← matMul_assoc (ybWordMat Y N (moveOneAcross (pos + 1) t _))]

private theorem moveTwoAcross_slide_invGen {k : Type} [Field k] {d N : Nat}
    (Y : YBOperator k d) (t pos : Nat) (h : pos + 1 + t < N) :
    matMul (matMul (ybWordMat Y N (moveOneAcross pos t (by omega)))
      (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega))))
      (localMat Y.invMat pos (by omega)) =
    matMul (localMat Y.invMat (pos + t) (by omega))
      (matMul (ybWordMat Y N (moveOneAcross pos t (by omega)))
        (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega)))) := by
  have hgen := moveTwoAcross_slide_gen Y t pos h
  let B := matMul (ybWordMat Y N (moveOneAcross pos t (by omega)))
                  (ybWordMat Y N (moveOneAcross (pos + 1) t (by omega)))
  calc matMul B (localMat Y.invMat pos (by omega))
      = matMul (matId d N) (matMul B (localMat Y.invMat pos (by omega))) := (matMul_id_left _).symm
    _ = matMul (matMul (localMat Y.invMat (pos + t) (by omega)) (localMat Y.mat (pos + t) (by omega)))
          (matMul B (localMat Y.invMat pos (by omega))) := by rw [localMat_inv_mul]
    _ = matMul (localMat Y.invMat (pos + t) (by omega))
          (matMul (matMul (localMat Y.mat (pos + t) (by omega)) B)
            (localMat Y.invMat pos (by omega))) := by
          rw [matMul_assoc, ← matMul_assoc (localMat Y.mat (pos + t) _)]
    _ = matMul (localMat Y.invMat (pos + t) (by omega))
          (matMul B (matMul (localMat Y.mat pos (by omega)) (localMat Y.invMat pos (by omega)))) := by
          rw [← hgen, matMul_assoc]
    _ = matMul (localMat Y.invMat (pos + t) (by omega)) B := by
          rw [localMat_mul_inv, matMul_id_right]

private def liftRight {k : Type} [Field k] {d m n : Nat} (A : MatT k d m) : MatT k d (m + n) :=
  fun I J => A (tupleTake I) (tupleTake J) * kronecker (tupleDrop I) (tupleDrop J)

private def liftLeft {k : Type} [Field k] {d m n : Nat} (B : MatT k d n) : MatT k d (m + n) :=
  fun I J => kronecker (tupleTake I) (tupleTake J) * B (tupleDrop I) (tupleDrop J)

private theorem liftRight_mul {k : Type} [Field k] {d m n : Nat}
    (A₁ A₂ : MatT k d m) :
    matMul (liftRight (n := n) A₁) (liftRight (n := n) A₂) = liftRight (n := n) (matMul A₁ A₂) := by
  funext I J
  simp only [matMul, liftRight]
  rw [sumTuple_append]
  have h1 : ∀ K : Fin m → Fin d,
      sumTuple d n (fun L =>
        A₁ (tupleTake I) (tupleTake (tupleAppend K L)) * kronecker (tupleDrop I) (tupleDrop (tupleAppend K L)) *
        (A₂ (tupleTake (tupleAppend K L)) (tupleTake J) * kronecker (tupleDrop (tupleAppend K L)) (tupleDrop J))) =
      A₁ (tupleTake I) K * A₂ K (tupleTake J) * kronecker (tupleDrop I) (tupleDrop J) := by
    intro K
    simp only [tupleTake_append, tupleDrop_append]
    have hrew : (fun L =>
        A₁ (tupleTake I) K * kronecker (tupleDrop I) L * (A₂ K (tupleTake J) * kronecker L (tupleDrop J))) =
      (fun L => kronecker (tupleDrop I) L * (A₁ (tupleTake I) K * A₂ K (tupleTake J) * kronecker L (tupleDrop J))) := by
      funext L
      rw [mul_comm (A₁ (tupleTake I) K) (kronecker (tupleDrop I) L),
          mul_assoc, ← mul_assoc (A₁ (tupleTake I) K)]
    rw [hrew, sumTuple_kron_left]
  simp only [h1, sumTuple_smul_right]

private theorem liftLeft_mul {k : Type} [Field k] {d m n : Nat}
    (B₁ B₂ : MatT k d n) :
    matMul (liftLeft (m := m) B₁) (liftLeft (m := m) B₂) = liftLeft (m := m) (matMul B₁ B₂) := by
  funext I J
  simp only [matMul, liftLeft]
  rw [sumTuple_append]
  have h1 : ∀ K : Fin m → Fin d,
      sumTuple d n (fun L =>
        kronecker (tupleTake I) (tupleTake (tupleAppend K L)) * B₁ (tupleDrop I) (tupleDrop (tupleAppend K L)) *
        (kronecker (tupleTake (tupleAppend K L)) (tupleTake J) * B₂ (tupleDrop (tupleAppend K L)) (tupleDrop J))) =
      kronecker (tupleTake I) K * (kronecker K (tupleTake J) * sumTuple d n (fun L => B₁ (tupleDrop I) L * B₂ L (tupleDrop J))) := by
    intro K
    simp only [tupleTake_append, tupleDrop_append]
    rw [← sumTuple_smul_left, ← sumTuple_smul_left]
    apply sumTuple_congr; intro L
    rw [mul_assoc, ← mul_assoc (B₁ (tupleDrop I) L),
        mul_comm (B₁ (tupleDrop I) L) (kronecker K (tupleTake J)), mul_assoc]
  simp only [h1, sumTuple_kron_left]

private theorem liftRight_localMat {k : Type} [Field k] {d m n : Nat}
    (M : Fin d → Fin d → Fin d → Fin d → k) (i : Nat) (hi : i + 1 < m) :
    liftRight (n := n) (localMat M i hi) = localMat M i (by omega) := by
  funext I J
  simp only [liftRight, localMat, kronecker]
  have hiff : ((∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → tupleTake (m := m) (n := n) I r = tupleTake (m := m) (n := n) J r) ∧
      tupleDrop (m := m) (n := n) I = tupleDrop (m := m) (n := n) J) ↔
      (∀ r : Fin (m + n), r.val ≠ i → r.val ≠ i + 1 → I r = J r) := by
    constructor
    · rintro ⟨h1, h2⟩ r hri hri1
      by_cases hr : r.val < m
      · exact h1 ⟨r.val, hr⟩ hri hri1
      · have := congrFun h2 ⟨r.val - m, by omega⟩
        simp only [tupleDrop] at this
        have heq : (⟨m + (r.val - m), by omega⟩ : Fin (m + n)) = r := Fin.ext (by simp; omega)
        simpa [heq] using this
    · intro h
      refine ⟨fun r hri hri1 => h ⟨r.val, by omega⟩ hri hri1, ?_⟩
      funext j; simp only [tupleDrop]
      exact h ⟨m + j.val, by omega⟩ (by simp; omega) (by simp; omega)
  by_cases hcond : ∀ r : Fin (m + n), r.val ≠ i → r.val ≠ i + 1 → I r = J r
  · have ⟨h1, h2⟩ := hiff.mpr hcond
    rw [if_pos h1, if_pos h2, if_pos hcond, mul_one]; rfl
  · rw [if_neg hcond]
    by_cases h1 : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → tupleTake (m := m) (n := n) I r = tupleTake (m := m) (n := n) J r
    · have h2 : tupleDrop (m := m) (n := n) I ≠ tupleDrop (m := m) (n := n) J :=
        fun h2 => hcond (hiff.mp ⟨h1, h2⟩)
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private theorem liftLeft_localMat {k : Type} [Field k] {d m n : Nat}
    (M : Fin d → Fin d → Fin d → Fin d → k) (i : Nat) (hi : i + 1 < n) :
    liftLeft (m := m) (localMat M i hi) = localMat M (m + i) (by omega) := by
  funext I J
  simp only [liftLeft, localMat, kronecker]
  have hiff : (tupleTake (m := m) (n := n) I = tupleTake (m := m) (n := n) J ∧
      (∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → tupleDrop (m := m) (n := n) I r = tupleDrop (m := m) (n := n) J r)) ↔
      (∀ r : Fin (m + n), r.val ≠ m + i → r.val ≠ m + i + 1 → I r = J r) := by
    constructor
    · rintro ⟨h1, h2⟩ r hri hri1
      by_cases hr : r.val < m
      · exact congrFun h1 ⟨r.val, hr⟩
      · have := h2 ⟨r.val - m, by omega⟩ (by simp; omega) (by simp; omega)
        simp only [tupleDrop] at this
        have heq : (⟨m + (r.val - m), by omega⟩ : Fin (m + n)) = r := Fin.ext (by simp; omega)
        simpa [heq] using this
    · intro h
      refine ⟨?_, fun r hri hri1 => h ⟨m + r.val, by omega⟩ (by simp; omega) (by simp; omega)⟩
      funext r; simp only [tupleTake]
      exact h ⟨r.val, by omega⟩ (by simp; omega) (by simp; omega)
  by_cases hcond : ∀ r : Fin (m + n), r.val ≠ m + i → r.val ≠ m + i + 1 → I r = J r
  · have ⟨h1, h2⟩ := hiff.mpr hcond
    rw [if_pos h1, if_pos h2, if_pos hcond, one_mul]
    simp only [tupleDrop]
    congr 2
  · rw [if_neg hcond]
    by_cases h1 : tupleTake (m := m) (n := n) I = tupleTake (m := m) (n := n) J
    · have h2 : ¬ (∀ r : Fin n, r.val ≠ i → r.val ≠ i + 1 → tupleDrop (m := m) (n := n) I r = tupleDrop (m := m) (n := n) J r) :=
        fun h2 => hcond (hiff.mp ⟨h1, h2⟩)
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private theorem ybWordMat_shiftLeft {k : Type} [Field k] {d : Nat}
    (Y : YBOperator k d) (m : Nat) :
    ∀ {n : Nat} (w : BraidWord n),
      ybWordMat Y (m + n) (w.shiftLeft m) = liftLeft (m := m) (ybWordMat Y n w)
  | n, .nil => by
      funext I J; simp only [BraidWord.shiftLeft, ybWordMat, liftLeft, matId, kronecker]
      have hiff2 : (I = J) ↔ (tupleTake (m := m) (n := n) I = tupleTake J ∧ tupleDrop (m := m) (n := n) I = tupleDrop J) := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · rintro ⟨h1, h2⟩
          rw [← tupleAppend_take_drop I, ← tupleAppend_take_drop J, h1, h2]
      by_cases hIJ : I = J
      · have ⟨h1, h2⟩ := hiff2.mp hIJ
        rw [if_pos hIJ, if_pos h1, if_pos h2, one_mul]
      · rw [if_neg hIJ]
        by_cases h1 : tupleTake (m := m) (n := n) I = tupleTake J
        · have h2 : tupleDrop (m := m) (n := n) I ≠ tupleDrop J := fun h2 => hIJ (hiff2.mpr ⟨h1, h2⟩)
          rw [if_pos h1, if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
  | n, .gen i hi => (liftLeft_localMat Y.mat i hi).symm
  | n, .invGen i hi => (liftLeft_localMat Y.invMat i hi).symm
  | n, .comp w₁ w₂ => by
      simp only [BraidWord.shiftLeft, ybWordMat, ybWordMat_shiftLeft Y m w₁, ybWordMat_shiftLeft Y m w₂,
                 liftLeft_mul]

private theorem castMat_ybWordMat {k : Type} [Field k] {d n₁ n₂ : Nat}
    (Y : YBOperator k d) (h : n₁ = n₂) (w : BraidWord n₁) (I J : Fin n₂ → Fin d) :
    ybWordMat Y n₂ (h ▸ w) I J =
    ybWordMat Y n₁ w (fun r => I ⟨r.val, by omega⟩) (fun r => J ⟨r.val, by omega⟩) := by
  subst h; rfl

private theorem blockBraid_slide_local_right {k : Type} [Field k] {d : Nat}
    (Y : YBOperator k d) :
    ∀ (m n : Nat) (i : Nat) (hi : i + 1 < n),
      (matMul (ybWordMat Y (m + n) (blockBraidWord m n)) (localMat Y.mat (m + i) (by omega)) =
       matMul (localMat Y.mat i (by omega)) (ybWordMat Y (m + n) (blockBraidWord m n))) ∧
      (matMul (ybWordMat Y (m + n) (blockBraidWord m n)) (localMat Y.invMat (m + i) (by omega)) =
       matMul (localMat Y.invMat i (by omega)) (ybWordMat Y (m + n) (blockBraidWord m n)))
  | 0, n, i, hi => by
      simp only [blockBraidWord, ybWordMat, matMul_id_left, matMul_id_right]
      exact ⟨localMat_idx_eq Y.mat (by omega) (by omega) (Nat.zero_add i),
             localMat_idx_eq Y.invMat (by omega) (by omega) (Nat.zero_add i)⟩
  | m + 1, n, i, hi => by
      have ih := blockBraid_slide_local_right Y m n i hi
      have hcast : ∀ M : Fin d → Fin d → Fin d → Fin d → k,
          ∀ (a b : Nat) (ha : a + 1 < m + n) (hb : b + 1 < m + n),
          matMul (ybWordMat Y (m + n) (blockBraidWord m n)) (localMat M a ha) =
          matMul (localMat M b hb) (ybWordMat Y (m + n) (blockBraidWord m n)) →
          matMul (ybWordMat Y ((m + 1) + n) ((by omega : 1 + (m + n) = (m + 1) + n) ▸ (blockBraidWord m n).shiftLeft 1))
            (localMat M (a + 1) (by omega)) =
          matMul (localMat M (b + 1) (by omega))
            (ybWordMat Y ((m + 1) + n) ((by omega : 1 + (m + n) = (m + 1) + n) ▸ (blockBraidWord m n).shiftLeft 1)) := by
        intro M a b ha hb hrel
        have h1 : matMul (ybWordMat Y (1 + (m + n)) ((blockBraidWord m n).shiftLeft 1))
            (localMat M (1 + a) (by omega)) =
          matMul (localMat M (1 + b) (by omega))
            (ybWordMat Y (1 + (m + n)) ((blockBraidWord m n).shiftLeft 1)) := by
          rw [ybWordMat_shiftLeft, ← liftLeft_localMat M a ha, ← liftLeft_localMat M b hb,
              liftLeft_mul, liftLeft_mul, hrel]
        funext I J
        have hEq : 1 + (m + n) = (m + 1) + n := by omega
        have hstep := congrFun (congrFun h1 (fun r => I ⟨r.val, by omega⟩)) (fun r => J ⟨r.val, by omega⟩)
        simp only [matMul] at hstep ⊢
        rw [← sumTuple_cast d hEq]
        conv => rhs; rw [← sumTuple_cast d hEq]
        have hL_eq : ∀ K : Fin (1 + (m + n)) → Fin d,
            ybWordMat Y ((m + 1) + n) (hEq ▸ (blockBraidWord m n).shiftLeft 1) I (fun r => K ⟨r.val, by omega⟩) *
            localMat M (a + 1) (by omega) (fun r => K ⟨r.val, by omega⟩) J =
            ybWordMat Y (1 + (m + n)) ((blockBraidWord m n).shiftLeft 1) (fun r => I ⟨r.val, by omega⟩) K *
            localMat M (1 + a) (by omega) K (fun r => J ⟨r.val, by omega⟩) := by
          intro K
          rw [castMat_ybWordMat Y hEq]
          congr 1
          · simp only [localMat]
            have ha1 : a + 1 = 1 + a := by omega
            have hcond_iff :
                (∀ r : Fin ((m + 1) + n), r.val ≠ a + 1 → r.val ≠ a + 1 + 1 → K ⟨r.val, by omega⟩ = J r) ↔
                (∀ r : Fin (1 + (m + n)), r.val ≠ 1 + a → r.val ≠ 1 + a + 1 → K r = J ⟨r.val, by omega⟩) := by
              constructor
              · intro h r h1 h2; exact h ⟨r.val, by omega⟩ (by simp; omega) (by simp; omega)
              · intro h r h1 h2; exact h ⟨r.val, by omega⟩ (by simp; omega) (by simp; omega)
            by_cases hc : ∀ r : Fin (1 + (m + n)), r.val ≠ 1 + a → r.val ≠ 1 + a + 1 → K r = J ⟨r.val, by omega⟩
            · rw [if_pos (hcond_iff.mpr hc), if_pos hc]
              congr 1 <;> (try congr 1) <;> apply Fin.ext <;> simp only [] <;> omega
            · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc]
        have hR_eq : ∀ K : Fin (1 + (m + n)) → Fin d,
            localMat M (b + 1) (by omega) I (fun r => K ⟨r.val, by omega⟩) *
            ybWordMat Y ((m + 1) + n) (hEq ▸ (blockBraidWord m n).shiftLeft 1) (fun r => K ⟨r.val, by omega⟩) J =
            localMat M (1 + b) (by omega) (fun r => I ⟨r.val, by omega⟩) K *
            ybWordMat Y (1 + (m + n)) ((blockBraidWord m n).shiftLeft 1) K (fun r => J ⟨r.val, by omega⟩) := by
          intro K
          rw [castMat_ybWordMat Y hEq]
          congr 1
          · simp only [localMat]
            have hcond_iff :
                (∀ r : Fin ((m + 1) + n), r.val ≠ b + 1 → r.val ≠ b + 1 + 1 → I r = K ⟨r.val, by omega⟩) ↔
                (∀ r : Fin (1 + (m + n)), r.val ≠ 1 + b → r.val ≠ 1 + b + 1 → I ⟨r.val, by omega⟩ = K r) := by
              constructor
              · intro h r h1 h2; exact h ⟨r.val, by omega⟩ (by simp; omega) (by simp; omega)
              · intro h r h1 h2; exact h ⟨r.val, by omega⟩ (by simp; omega) (by simp; omega)
            by_cases hc : ∀ r : Fin (1 + (m + n)), r.val ≠ 1 + b → r.val ≠ 1 + b + 1 → I ⟨r.val, by omega⟩ = K r
            · rw [if_pos (hcond_iff.mpr hc), if_pos hc]
              congr 1 <;> (try congr 1) <;> apply Fin.ext <;> simp only [] <;> omega
            · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc]
        simp only [hL_eq, hR_eq]
        exact hstep
      constructor
      · simp only [blockBraidWord, ybWordMat]
        have hidx : (m + 1) + i = (m + i) + 1 := by omega
        have hstep1 := hcast Y.mat (m + i) i (by omega) (by omega) ih.1
        have hstep2 := moveOneAcross_slide_gen (N := (m + 1) + n) Y 0 n (by omega) (i + 1) (by omega) (by omega) (by omega)
        rw [localMat_idx_eq Y.mat (by omega) (by omega) (show i + 1 - 1 = i by omega)] at hstep2
        rw [matMul_assoc, localMat_idx_eq Y.mat (by omega) (by omega) (show (m + 1) + i = m + i + 1 by omega),
            hstep1, ← matMul_assoc, hstep2, matMul_assoc]
      · simp only [blockBraidWord, ybWordMat]
        have hstep1 := hcast Y.invMat (m + i) i (by omega) (by omega) ih.2
        have hstep2 := moveOneAcross_slide_invGen (N := (m + 1) + n) Y 0 n (by omega) (i + 1) (by omega) (by omega) (by omega)
        rw [localMat_idx_eq Y.invMat (by omega) (by omega) (show i + 1 - 1 = i by omega)] at hstep2
        rw [matMul_assoc, localMat_idx_eq Y.invMat (by omega) (by omega) (show (m + 1) + i = m + i + 1 by omega),
            hstep1, ← matMul_assoc, hstep2, matMul_assoc]

private theorem blockBraid_slide_local_left {k : Type} [Field k] {d : Nat}
    (Y : YBOperator k d) :
    ∀ (m n : Nat) (i : Nat) (hi : i + 1 < m),
      (matMul (ybWordMat Y (m + n) (blockBraidWord m n)) (localMat Y.mat i (by omega)) =
       matMul (localMat Y.mat (n + i) (by omega)) (ybWordMat Y (m + n) (blockBraidWord m n))) ∧
      (matMul (ybWordMat Y (m + n) (blockBraidWord m n)) (localMat Y.invMat i (by omega)) =
       matMul (localMat Y.invMat (n + i) (by omega)) (ybWordMat Y (m + n) (blockBraidWord m n)))
  | 0, _, _, hi => by omega
  | 1, _, _, hi => by omega
  | m + 2, n, i, hi => by
      have hcast1 : ∀ M : Fin d → Fin d → Fin d → Fin d → k,
          ∀ (a b : Nat) (ha : a + 1 < (m + 1) + n) (hb : b + 1 < (m + 1) + n),
          matMul (ybWordMat Y ((m + 1) + n) (blockBraidWord (m + 1) n)) (localMat M a ha) =
          matMul (localMat M b hb) (ybWordMat Y ((m + 1) + n) (blockBraidWord (m + 1) n)) →
          matMul (ybWordMat Y ((m + 2) + n) ((by omega : 1 + ((m + 1) + n) = (m + 2) + n) ▸ (blockBraidWord (m + 1) n).shiftLeft 1))
            (localMat M (a + 1) (by omega)) =
          matMul (localMat M (b + 1) (by omega))
            (ybWordMat Y ((m + 2) + n) ((by omega : 1 + ((m + 1) + n) = (m + 2) + n) ▸ (blockBraidWord (m + 1) n).shiftLeft 1)) := by
        intro M a b ha hb hrel
        have h1 : matMul (ybWordMat Y (1 + ((m + 1) + n)) ((blockBraidWord (m + 1) n).shiftLeft 1))
            (localMat M (1 + a) (by omega)) =
          matMul (localMat M (1 + b) (by omega))
            (ybWordMat Y (1 + ((m + 1) + n)) ((blockBraidWord (m + 1) n).shiftLeft 1)) := by
          rw [ybWordMat_shiftLeft, ← liftLeft_localMat M a ha, ← liftLeft_localMat M b hb,
              liftLeft_mul, liftLeft_mul, hrel]
        funext I J
        have hEq : 1 + ((m + 1) + n) = (m + 2) + n := by omega
        have hstep := congrFun (congrFun h1 (fun r => I ⟨r.val, by omega⟩)) (fun r => J ⟨r.val, by omega⟩)
        simp only [matMul] at hstep ⊢
        rw [← sumTuple_cast d hEq]
        conv => rhs; rw [← sumTuple_cast d hEq]
        have hL_eq : ∀ K : Fin (1 + ((m + 1) + n)) → Fin d,
            ybWordMat Y ((m + 2) + n) (hEq ▸ (blockBraidWord (m + 1) n).shiftLeft 1) I (fun r => K ⟨r.val, by omega⟩) *
            localMat M (a + 1) (by omega) (fun r => K ⟨r.val, by omega⟩) J =
            ybWordMat Y (1 + ((m + 1) + n)) ((blockBraidWord (m + 1) n).shiftLeft 1) (fun r => I ⟨r.val, by omega⟩) K *
            localMat M (1 + a) (by omega) K (fun r => J ⟨r.val, by omega⟩) := by
          intro K
          rw [castMat_ybWordMat Y hEq]
          congr 1
          simp only [localMat]
          have hcond_iff :
              (∀ r : Fin ((m + 2) + n), r.val ≠ a + 1 → r.val ≠ a + 1 + 1 → K ⟨r.val, by omega⟩ = J r) ↔
              (∀ r : Fin (1 + ((m + 1) + n)), r.val ≠ 1 + a → r.val ≠ 1 + a + 1 → K r = J ⟨r.val, by omega⟩) := by
            constructor
            · intro h r h1 h2; exact h ⟨r.val, by omega⟩ (by simp; omega) (by simp; omega)
            · intro h r h1 h2; exact h ⟨r.val, by omega⟩ (by simp; omega) (by simp; omega)
          by_cases hc : ∀ r : Fin (1 + ((m + 1) + n)), r.val ≠ 1 + a → r.val ≠ 1 + a + 1 → K r = J ⟨r.val, by omega⟩
          · rw [if_pos (hcond_iff.mpr hc), if_pos hc]
            congr 1 <;> (try congr 1) <;> apply Fin.ext <;> simp only [] <;> omega
          · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc]
        have hR_eq : ∀ K : Fin (1 + ((m + 1) + n)) → Fin d,
            localMat M (b + 1) (by omega) I (fun r => K ⟨r.val, by omega⟩) *
            ybWordMat Y ((m + 2) + n) (hEq ▸ (blockBraidWord (m + 1) n).shiftLeft 1) (fun r => K ⟨r.val, by omega⟩) J =
            localMat M (1 + b) (by omega) (fun r => I ⟨r.val, by omega⟩) K *
            ybWordMat Y (1 + ((m + 1) + n)) ((blockBraidWord (m + 1) n).shiftLeft 1) K (fun r => J ⟨r.val, by omega⟩) := by
          intro K
          rw [castMat_ybWordMat Y hEq]
          congr 1
          simp only [localMat]
          have hcond_iff :
              (∀ r : Fin ((m + 2) + n), r.val ≠ b + 1 → r.val ≠ b + 1 + 1 → I r = K ⟨r.val, by omega⟩) ↔
              (∀ r : Fin (1 + ((m + 1) + n)), r.val ≠ 1 + b → r.val ≠ 1 + b + 1 → I ⟨r.val, by omega⟩ = K r) := by
            constructor
            · intro h r h1 h2; exact h ⟨r.val, by omega⟩ (by simp; omega) (by simp; omega)
            · intro h r h1 h2; exact h ⟨r.val, by omega⟩ (by simp; omega) (by simp; omega)
          by_cases hc : ∀ r : Fin (1 + ((m + 1) + n)), r.val ≠ 1 + b → r.val ≠ 1 + b + 1 → I ⟨r.val, by omega⟩ = K r
          · rw [if_pos (hcond_iff.mpr hc), if_pos hc]
            congr 1 <;> (try congr 1) <;> apply Fin.ext <;> simp only [] <;> omega
          · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc]
        simp only [hL_eq, hR_eq]
        exact hstep
      cases i with
      | zero =>
          have hdecomp : ybWordMat Y ((m + 2) + n) (blockBraidWord (m + 2) n) =
              matMul
                (matMul (ybWordMat Y ((m + 2) + n) (moveOneAcross 0 n (by omega)))
                  (ybWordMat Y ((m + 2) + n) (moveOneAcross 1 n (by omega))))
                (ybWordMat Y ((m + 2) + n) ((by omega : 2 + (m + n) = (m + 2) + n) ▸ (blockBraidWord m n).shiftLeft 2)) := by
            have hstep1 : ybWordMat Y ((m + 2) + n) ((by omega : 1 + ((m + 1) + n) = (m + 2) + n) ▸ (blockBraidWord (m + 1) n).shiftLeft 1) =
                matMul (ybWordMat Y ((m + 2) + n) (moveOneAcross 1 n (by omega)))
                  (ybWordMat Y ((m + 2) + n) ((by omega : 2 + (m + n) = (m + 2) + n) ▸ (blockBraidWord m n).shiftLeft 2)) := by
              have hEq1 : 1 + ((m + 1) + n) = (m + 2) + n := by omega
              have hEq2 : 2 + (m + n) = (m + 2) + n := by omega
              have hEq3 : 1 + (m + n) = (m + 1) + n := by omega
              have hshift_move : ∀ (pos t : Nat) (ht : pos + t < (m + 1) + n),
                  ybWordMat Y ((m + 2) + n) (hEq1 ▸ (moveOneAcross pos t ht).shiftLeft 1) =
                  ybWordMat Y ((m + 2) + n) (moveOneAcross (pos + 1) t (by omega)) := by
                intro pos t
                induction t generalizing pos with
                | zero =>
                    intro ht; funext I J
                    rw [castMat_ybWordMat Y hEq1]
                    simp only [moveOneAcross, BraidWord.shiftLeft, ybWordMat, matId, kronecker]
                    have hiff : ((fun r : Fin (1 + ((m + 1) + n)) => I ⟨r.val, by omega⟩) =
                        (fun r : Fin (1 + ((m + 1) + n)) => J ⟨r.val, by omega⟩)) ↔ (I = J) := by
                      constructor
                      · intro h; funext r; exact congrFun h ⟨r.val, by omega⟩
                      · intro h; subst h; rfl
                    by_cases hIJ : I = J
                    · rw [if_pos (hiff.mpr hIJ), if_pos hIJ]
                    · rw [if_neg (fun h => hIJ (hiff.mp h)), if_neg hIJ]
                | succ t' iht =>
                    intro ht; funext I J
                    rw [castMat_ybWordMat Y hEq1]
                    simp only [moveOneAcross, BraidWord.shiftLeft, ybWordMat, matMul]
                    rw [← sumTuple_cast d hEq1]
                    apply sumTuple_congr; intro K
                    have hih := congrFun (congrFun (iht (pos + 1) (by omega)) I) (fun r => K ⟨r.val, by omega⟩)
                    rw [castMat_ybWordMat Y hEq1] at hih
                    rw [hih]
                    congr 1
                    simp only [localMat]
                    have hcond_iff :
                        (∀ r : Fin (1 + ((m + 1) + n)), r.val ≠ 1 + pos → r.val ≠ 1 + pos + 1 → K r = J ⟨r.val, by omega⟩) ↔
                        (∀ r : Fin ((m + 2) + n), r.val ≠ pos + 1 → r.val ≠ pos + 1 + 1 → K ⟨r.val, by omega⟩ = J r) := by
                      constructor
                      · intro h r h1 h2; exact h ⟨r.val, by omega⟩ (by simp; omega) (by simp; omega)
                      · intro h r h1 h2; exact h ⟨r.val, by omega⟩ (by simp; omega) (by simp; omega)
                    by_cases hc : ∀ r : Fin ((m + 2) + n), r.val ≠ pos + 1 → r.val ≠ pos + 1 + 1 → K ⟨r.val, by omega⟩ = J r
                    · rw [if_pos (hcond_iff.mpr hc), if_pos hc]
                      congr 1 <;> (try congr 1) <;> apply Fin.ext <;> simp only [] <;> omega
                    · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc]
              have hshift2 : ∀ (w : BraidWord (m + n)),
                  ybWordMat Y ((m + 2) + n) (hEq1 ▸ (hEq3 ▸ w.shiftLeft 1).shiftLeft 1) =
                  ybWordMat Y ((m + 2) + n) (hEq2 ▸ w.shiftLeft 2) := by
                intro w
                funext I J
                rw [castMat_ybWordMat Y hEq1, castMat_ybWordMat Y hEq2]
                rw [ybWordMat_shiftLeft, ybWordMat_shiftLeft]
                simp only [liftLeft]
                rw [castMat_ybWordMat Y hEq3, ybWordMat_shiftLeft]
                simp only [liftLeft, kronecker]
                let I1 : Fin (1 + ((m + 1) + n)) → Fin d := fun r => I ⟨r.val, by omega⟩
                let J1 : Fin (1 + ((m + 1) + n)) → Fin d := fun r => J ⟨r.val, by omega⟩
                let I2 : Fin (2 + (m + n)) → Fin d := fun r => I ⟨r.val, by omega⟩
                let J2 : Fin (2 + (m + n)) → Fin d := fun r => J ⟨r.val, by omega⟩
                let I3 : Fin (1 + (m + n)) → Fin d := fun r => tupleDrop (m := 1) (n := (m + 1) + n) I1 ⟨r.val, by omega⟩
                let J3 : Fin (1 + (m + n)) → Fin d := fun r => tupleDrop (m := 1) (n := (m + 1) + n) J1 ⟨r.val, by omega⟩
                have hiff :
                    (tupleTake (m := 1) (n := (m + 1) + n) I1 = tupleTake (m := 1) (n := (m + 1) + n) J1 ∧
                     tupleTake (m := 1) (n := m + n) I3 = tupleTake (m := 1) (n := m + n) J3) ↔
                    (tupleTake (m := 2) (n := m + n) I2 = tupleTake (m := 2) (n := m + n) J2) := by
                  constructor
                  · rintro ⟨h0, h1⟩; funext r
                    rcases r with ⟨r, hr⟩
                    have hr' : r = 0 ∨ r = 1 := by omega
                    rcases hr' with rfl | rfl
                    · exact congrFun h0 ⟨0, by omega⟩
                    · exact congrFun h1 ⟨0, by omega⟩
                  · intro h; refine ⟨?_, ?_⟩
                    · funext r
                      have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
                      rw [hr0]; exact congrFun h ⟨0, by omega⟩
                    · funext r
                      have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
                      rw [hr0]; exact congrFun h ⟨1, by omega⟩
                by_cases h01 : tupleTake (m := 2) (n := m + n) I2 = tupleTake (m := 2) (n := m + n) J2
                · have ⟨h0, h1⟩ := hiff.mpr h01
                  change (if tupleTake (m := 1) (n := (m + 1) + n) I1 = tupleTake (m := 1) (n := (m + 1) + n) J1 then 1 else 0) *
                    ((if tupleTake (m := 1) (n := m + n) I3 = tupleTake (m := 1) (n := m + n) J3 then 1 else 0) * _) =
                    (if tupleTake (m := 2) (n := m + n) I2 = tupleTake (m := 2) (n := m + n) J2 then 1 else 0) * _
                  rw [if_pos h0, if_pos h1, if_pos h01, one_mul, one_mul, one_mul]
                  congr 1 <;> (funext r; simp only [tupleDrop]; congr 1; apply Fin.ext; simp only []; omega)
                · change (if tupleTake (m := 1) (n := (m + 1) + n) I1 = tupleTake (m := 1) (n := (m + 1) + n) J1 then 1 else 0) *
                    ((if tupleTake (m := 1) (n := m + n) I3 = tupleTake (m := 1) (n := m + n) J3 then 1 else 0) * _) =
                    (if tupleTake (m := 2) (n := m + n) I2 = tupleTake (m := 2) (n := m + n) J2 then 1 else 0) * _
                  rw [if_neg h01, zero_mul]
                  by_cases h0 : tupleTake (m := 1) (n := (m + 1) + n) I1 = tupleTake (m := 1) (n := (m + 1) + n) J1
                  · have h1 : tupleTake (m := 1) (n := m + n) I3 ≠ tupleTake (m := 1) (n := m + n) J3 :=
                      fun h1 => h01 (hiff.mp ⟨h0, h1⟩)
                    rw [if_pos h0, if_neg h1, zero_mul, mul_zero]
                  · rw [if_neg h0, zero_mul]
              have hcomp : ybWordMat Y ((m + 2) + n) (hEq1 ▸ (blockBraidWord (m + 1) n).shiftLeft 1) =
                  matMul (ybWordMat Y ((m + 2) + n) (hEq1 ▸ (moveOneAcross 0 n (by omega)).shiftLeft 1))
                    (ybWordMat Y ((m + 2) + n) (hEq1 ▸ (hEq3 ▸ (blockBraidWord m n).shiftLeft 1).shiftLeft 1)) := by
                funext I J
                rw [castMat_ybWordMat Y hEq1]
                simp only [blockBraidWord, BraidWord.shiftLeft, ybWordMat, matMul]
                rw [← sumTuple_cast d hEq1]
                apply sumTuple_congr; intro K
                rw [castMat_ybWordMat Y hEq1, castMat_ybWordMat Y hEq1]
              rw [hcomp, hshift_move 0 n (by omega), hshift2 (blockBraidWord m n)]
            have hbb : blockBraidWord (m + 2) n =
                BraidWord.comp (moveOneAcross 0 n (by omega))
                  ((by omega : 1 + ((m + 1) + n) = (m + 2) + n) ▸ (blockBraidWord (m + 1) n).shiftLeft 1) := rfl
            rw [hbb]; simp only [ybWordMat]
            rw [hstep1, ← matMul_assoc]
          have hfar2 : ∀ M : Fin d → Fin d → Fin d → Fin d → k,
              matMul (ybWordMat Y ((m + 2) + n) ((by omega : 2 + (m + n) = (m + 2) + n) ▸ (blockBraidWord m n).shiftLeft 2))
                (localMat M 0 (by omega)) =
              matMul (localMat M 0 (by omega))
                (ybWordMat Y ((m + 2) + n) ((by omega : 2 + (m + n) = (m + 2) + n) ▸ (blockBraidWord m n).shiftLeft 2)) := by
            intro M
            have hEq2 : 2 + (m + n) = (m + 2) + n := by omega
            funext I J
            simp only [matMul]
            rw [← sumTuple_cast d hEq2]
            conv => rhs; rw [← sumTuple_cast d hEq2]
            have hcomm :
                matMul (liftLeft (m := 2) (ybWordMat Y (m + n) (blockBraidWord m n)))
                  (liftRight (n := m + n) (localMat M 0 (by omega))) =
                matMul (liftRight (n := m + n) (localMat M 0 (by omega)))
                  (liftLeft (m := 2) (ybWordMat Y (m + n) (blockBraidWord m n))) := by
              funext U W
              simp only [matMul, liftLeft, liftRight]
              rw [sumTuple_append, sumTuple_append]
              have hL : ∀ A : Fin 2 → Fin d,
                  sumTuple d (m + n) (fun B =>
                    kronecker (tupleTake U) (tupleTake (tupleAppend A B)) *
                    ybWordMat Y (m + n) (blockBraidWord m n) (tupleDrop U) (tupleDrop (tupleAppend A B)) *
                    (localMat M 0 (by omega) (tupleTake (tupleAppend A B)) (tupleTake W) *
                     kronecker (tupleDrop (tupleAppend A B)) (tupleDrop W))) =
                  kronecker (tupleTake U) A *
                  (localMat M 0 (by omega) A (tupleTake W) *
                   ybWordMat Y (m + n) (blockBraidWord m n) (tupleDrop U) (tupleDrop W)) := by
                intro A
                simp only [tupleTake_append, tupleDrop_append]
                have hrew : (fun B =>
                    kronecker (tupleTake U) A * ybWordMat Y (m + n) (blockBraidWord m n) (tupleDrop U) B *
                    (localMat M 0 (by omega) A (tupleTake W) * kronecker B (tupleDrop W))) =
                  (fun B =>
                    (kronecker (tupleTake U) A * localMat M 0 (by omega) A (tupleTake W) *
                     ybWordMat Y (m + n) (blockBraidWord m n) (tupleDrop U) B) * kronecker B (tupleDrop W)) := by
                  funext B
                  rw [← mul_assoc, mul_assoc (kronecker (tupleTake U) A),
                      mul_comm (ybWordMat Y (m + n) (blockBraidWord m n) (tupleDrop U) B) (localMat M 0 (by omega) A (tupleTake W)),
                      ← mul_assoc (kronecker (tupleTake U) A)]
                rw [hrew, sumTuple_kron_right, mul_assoc]
              have hR : ∀ A : Fin 2 → Fin d,
                  sumTuple d (m + n) (fun B =>
                    localMat M 0 (by omega) (tupleTake U) (tupleTake (tupleAppend A B)) *
                    kronecker (tupleDrop U) (tupleDrop (tupleAppend A B)) *
                    (kronecker (tupleTake (tupleAppend A B)) (tupleTake W) *
                     ybWordMat Y (m + n) (blockBraidWord m n) (tupleDrop (tupleAppend A B)) (tupleDrop W))) =
                  (localMat M 0 (by omega) (tupleTake U) A *
                   ybWordMat Y (m + n) (blockBraidWord m n) (tupleDrop U) (tupleDrop W)) *
                  kronecker A (tupleTake W) := by
                intro A
                simp only [tupleTake_append, tupleDrop_append]
                have hrew : (fun B =>
                    localMat M 0 (by omega) (tupleTake U) A * kronecker (tupleDrop U) B *
                    (kronecker A (tupleTake W) * ybWordMat Y (m + n) (blockBraidWord m n) B (tupleDrop W))) =
                  (fun B =>
                    kronecker (tupleDrop U) B *
                    (localMat M 0 (by omega) (tupleTake U) A *
                     ybWordMat Y (m + n) (blockBraidWord m n) B (tupleDrop W) *
                     kronecker A (tupleTake W))) := by
                  funext B
                  rw [mul_comm (localMat M 0 (by omega) (tupleTake U) A) (kronecker (tupleDrop U) B),
                      mul_assoc,
                      mul_comm (kronecker A (tupleTake W)) (ybWordMat Y (m + n) (blockBraidWord m n) B (tupleDrop W)),
                      ← mul_assoc (localMat M 0 (by omega) (tupleTake U) A)]
                rw [hrew, sumTuple_kron_left]
              simp only [hL, hR, sumTuple_kron_left, sumTuple_kron_right]
            have hstep := congrFun (congrFun hcomm (fun r => I ⟨r.val, by omega⟩)) (fun r => J ⟨r.val, by omega⟩)
            rw [liftRight_localMat] at hstep
            simp only [matMul] at hstep
            have hL_eq : ∀ K : Fin (2 + (m + n)) → Fin d,
                ybWordMat Y ((m + 2) + n) (hEq2 ▸ (blockBraidWord m n).shiftLeft 2) I (fun r => K ⟨r.val, by omega⟩) *
                localMat M 0 (by omega) (fun r => K ⟨r.val, by omega⟩) J =
                liftLeft (m := 2) (ybWordMat Y (m + n) (blockBraidWord m n)) (fun r => I ⟨r.val, by omega⟩) K *
                localMat M 0 (by omega) K (fun r => J ⟨r.val, by omega⟩) := by
              intro K
              rw [castMat_ybWordMat Y hEq2, ybWordMat_shiftLeft]
              congr 1
              simp only [localMat]
              have hiff :
                  (∀ r : Fin ((m + 2) + n), r.val ≠ 0 → r.val ≠ 1 → K ⟨r.val, by omega⟩ = J r) ↔
                  (∀ r : Fin (2 + (m + n)), r.val ≠ 0 → r.val ≠ 1 → K r = J ⟨r.val, by omega⟩) := by
                constructor
                · intro h r h1 h2; exact h ⟨r.val, by omega⟩ h1 h2
                · intro h r h1 h2; exact h ⟨r.val, by omega⟩ h1 h2
              by_cases hc : ∀ r : Fin (2 + (m + n)), r.val ≠ 0 → r.val ≠ 1 → K r = J ⟨r.val, by omega⟩
              · rw [if_pos (hiff.mpr hc), if_pos hc]
              · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
            have hR_eq : ∀ K : Fin (2 + (m + n)) → Fin d,
                localMat M 0 (by omega) I (fun r => K ⟨r.val, by omega⟩) *
                ybWordMat Y ((m + 2) + n) (hEq2 ▸ (blockBraidWord m n).shiftLeft 2) (fun r => K ⟨r.val, by omega⟩) J =
                localMat M 0 (by omega) (fun r => I ⟨r.val, by omega⟩) K *
                liftLeft (m := 2) (ybWordMat Y (m + n) (blockBraidWord m n)) K (fun r => J ⟨r.val, by omega⟩) := by
              intro K
              rw [castMat_ybWordMat Y hEq2, ybWordMat_shiftLeft]
              congr 1
              simp only [localMat]
              have hiff :
                  (∀ r : Fin ((m + 2) + n), r.val ≠ 0 → r.val ≠ 1 → I r = K ⟨r.val, by omega⟩) ↔
                  (∀ r : Fin (2 + (m + n)), r.val ≠ 0 → r.val ≠ 1 → I ⟨r.val, by omega⟩ = K r) := by
                constructor
                · intro h r h1 h2; exact h ⟨r.val, by omega⟩ h1 h2
                · intro h r h1 h2; exact h ⟨r.val, by omega⟩ h1 h2
              by_cases hc : ∀ r : Fin (2 + (m + n)), r.val ≠ 0 → r.val ≠ 1 → I ⟨r.val, by omega⟩ = K r
              · rw [if_pos (hiff.mpr hc), if_pos hc]
              · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
            simp only [hL_eq, hR_eq]
            exact hstep
          constructor
          · rw [hdecomp, matMul_assoc, hfar2 Y.mat, ← matMul_assoc,
                moveTwoAcross_slide_gen Y n 0 (by omega), matMul_assoc,
                localMat_idx_eq Y.mat (by omega) (by omega) (show 0 + n = n + 0 by omega)]
          · rw [hdecomp, matMul_assoc, hfar2 Y.invMat, ← matMul_assoc,
                moveTwoAcross_slide_invGen Y n 0 (by omega), matMul_assoc,
                localMat_idx_eq Y.invMat (by omega) (by omega) (show 0 + n = n + 0 by omega)]
      | succ i' =>
          have ih := blockBraid_slide_local_left Y (m + 1) n i' (by omega)
          constructor
          · have hbb : blockBraidWord (m + 2) n =
                BraidWord.comp (moveOneAcross 0 n (by omega))
                  ((by omega : 1 + ((m + 1) + n) = (m + 2) + n) ▸ (blockBraidWord (m + 1) n).shiftLeft 1) := rfl
            rw [hbb]; simp only [ybWordMat]
            have hstep1 := hcast1 Y.mat i' (n + i') (by omega) (by omega) ih.1
            have hstep2 := moveOneAcross_far_right (N := (m + 2) + n) Y Y.mat 0 n (by omega) (n + i' + 1) (by omega) (by omega)
            rw [matMul_assoc, hstep1, ← matMul_assoc, hstep2, matMul_assoc,
                localMat_idx_eq Y.mat (by omega) (by omega) (show n + i' + 1 = n + (i' + 1) by omega)]
          · have hbb : blockBraidWord (m + 2) n =
                BraidWord.comp (moveOneAcross 0 n (by omega))
                  ((by omega : 1 + ((m + 1) + n) = (m + 2) + n) ▸ (blockBraidWord (m + 1) n).shiftLeft 1) := rfl
            rw [hbb]; simp only [ybWordMat]
            have hstep1 := hcast1 Y.invMat i' (n + i') (by omega) (by omega) ih.2
            have hstep2 := moveOneAcross_far_right (N := (m + 2) + n) Y Y.invMat 0 n (by omega) (n + i' + 1) (by omega) (by omega)
            rw [matMul_assoc, hstep1, ← matMul_assoc, hstep2, matMul_assoc,
                localMat_idx_eq Y.invMat (by omega) (by omega) (show n + i' + 1 = n + (i' + 1) by omega)]

private theorem blockBraid_slide_word_left {k : Type} [Field k] {d m n : Nat}
    (Y : YBOperator k d) (w : BraidWord m) :
    matMul (ybWordMat Y (m + n) (blockBraidWord m n)) (liftRight (n := n) (ybWordMat Y m w)) =
    matMul (fun I J => liftLeft (m := n) (ybWordMat Y m w) (tupleSwapLen I) (tupleSwapLen J))
      (ybWordMat Y (m + n) (blockBraidWord m n)) := by
  have hcast_left : ∀ A : MatT k d m,
      (fun I J : Fin (m + n) → Fin d => liftLeft (m := n) A (tupleSwapLen I) (tupleSwapLen J)) =
      fun I J => kronecker (tupleTake (m := n) (n := m) (tupleSwapLen I)) (tupleTake (tupleSwapLen J)) *
                 A (tupleDrop (m := n) (n := m) (tupleSwapLen I)) (tupleDrop (tupleSwapLen J)) := fun _ => rfl
  have hloc_swap : ∀ (M : Fin d → Fin d → Fin d → Fin d → k) (i : Nat) (hi : i + 1 < m),
      (fun I J : Fin (m + n) → Fin d =>
        liftLeft (m := n) (localMat M i hi) (tupleSwapLen I) (tupleSwapLen J)) =
      localMat M (n + i) (by omega) := by
    intro M i hi
    funext I J
    rw [liftLeft_localMat]
    simp only [localMat]
    have hiff :
        (∀ r : Fin (n + m), r.val ≠ n + i → r.val ≠ n + i + 1 → tupleSwapLen I r = tupleSwapLen J r) ↔
        (∀ r : Fin (m + n), r.val ≠ n + i → r.val ≠ n + i + 1 → I r = J r) := by
      constructor
      · intro h r h1 h2; exact h ⟨r.val, by omega⟩ h1 h2
      · intro h r h1 h2; exact h ⟨r.val, by omega⟩ h1 h2
    by_cases hc : ∀ r : Fin (m + n), r.val ≠ n + i → r.val ≠ n + i + 1 → I r = J r
    · rw [if_pos (hiff.mpr hc), if_pos hc]; rfl
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  induction w with
  | nil =>
      have h1 : liftRight (n := n) (matId (k := k) d m) = matId d (m + n) := by
        funext I J; simp only [liftRight, matId, kronecker]
        have hiff : (tupleTake (m := m) (n := n) I = tupleTake J ∧
            tupleDrop (m := m) (n := n) I = tupleDrop J) ↔ (I = J) := by
          constructor
          · rintro ⟨h1, h2⟩; rw [← tupleAppend_take_drop I, ← tupleAppend_take_drop J, h1, h2]
          · intro h; subst h; exact ⟨rfl, rfl⟩
        by_cases hIJ : I = J
        · have ⟨h1, h2⟩ := hiff.mpr hIJ; rw [if_pos h1, if_pos h2, if_pos hIJ, one_mul]
        · rw [if_neg hIJ]
          by_cases h1 : tupleTake (m := m) (n := n) I = tupleTake J
          · have h2 : tupleDrop (m := m) (n := n) I ≠ tupleDrop J := fun h2 => hIJ (hiff.mp ⟨h1, h2⟩)
            rw [if_pos h1, if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      have h2 : (fun I J : Fin (m + n) → Fin d =>
          liftLeft (m := n) (matId (k := k) d m) (tupleSwapLen I) (tupleSwapLen J)) = matId d (m + n) := by
        funext I J; simp only [liftLeft, matId, kronecker]
        have hiff : (tupleTake (m := n) (n := m) (tupleSwapLen I) = tupleTake (tupleSwapLen J) ∧
            tupleDrop (m := n) (n := m) (tupleSwapLen I) = tupleDrop (tupleSwapLen J)) ↔ (I = J) := by
          constructor
          · rintro ⟨h1, h2⟩
            have hs : tupleSwapLen I = tupleSwapLen J := by
              rw [← tupleAppend_take_drop (tupleSwapLen I), ← tupleAppend_take_drop (tupleSwapLen J), h1, h2]
            rw [← tupleSwapLen_invol I, ← tupleSwapLen_invol J, hs]
          · intro h; subst h; exact ⟨rfl, rfl⟩
        by_cases hIJ : I = J
        · have ⟨h1, h2⟩ := hiff.mpr hIJ; rw [if_pos h1, if_pos h2, if_pos hIJ, one_mul]
        · rw [if_neg hIJ]
          by_cases h1 : tupleTake (m := n) (n := m) (tupleSwapLen I) = tupleTake (tupleSwapLen J)
          · have h2 : tupleDrop (m := n) (n := m) (tupleSwapLen I) ≠ tupleDrop (tupleSwapLen J) :=
              fun h2 => hIJ (hiff.mp ⟨h1, h2⟩)
            rw [if_pos h1, if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      simp only [ybWordMat, h1, h2, matMul_id_left, matMul_id_right]
  | gen i hi =>
      simp only [ybWordMat, liftRight_localMat, hloc_swap]
      exact (blockBraid_slide_local_left Y m n i hi).1
  | invGen i hi =>
      simp only [ybWordMat, liftRight_localMat, hloc_swap]
      exact (blockBraid_slide_local_left Y m n i hi).2
  | comp w₁ w₂ ih₁ ih₂ =>
      simp only [ybWordMat, ← liftRight_mul]
      have hmul_swap :
          (fun I J : Fin (m + n) → Fin d =>
            liftLeft (m := n) (matMul (ybWordMat Y m w₁) (ybWordMat Y m w₂)) (tupleSwapLen I) (tupleSwapLen J)) =
          matMul
            (fun I J => liftLeft (m := n) (ybWordMat Y m w₁) (tupleSwapLen I) (tupleSwapLen J))
            (fun I J => liftLeft (m := n) (ybWordMat Y m w₂) (tupleSwapLen I) (tupleSwapLen J)) := by
        funext I J
        rw [← liftLeft_mul]
        simp only [matMul]
        rw [sumTuple_swapLen d m n]
        apply sumTuple_congr; intro K
        simp only [tupleSwapLen_invol]
      rw [hmul_swap, ← matMul_assoc, ih₁, matMul_assoc, ih₂, ← matMul_assoc]

private theorem blockBraid_slide_word_right {k : Type} [Field k] {d m n : Nat}
    (Y : YBOperator k d) (w : BraidWord n) :
    matMul (ybWordMat Y (m + n) (blockBraidWord m n)) (liftLeft (m := m) (ybWordMat Y n w)) =
    matMul (fun I J => liftRight (n := m) (ybWordMat Y n w) (tupleSwapLen I) (tupleSwapLen J))
      (ybWordMat Y (m + n) (blockBraidWord m n)) := by
  have hloc_swap : ∀ (M : Fin d → Fin d → Fin d → Fin d → k) (i : Nat) (hi : i + 1 < n),
      (fun I J : Fin (m + n) → Fin d =>
        liftRight (n := m) (localMat M i hi) (tupleSwapLen I) (tupleSwapLen J)) =
      localMat M i (by omega) := by
    intro M i hi
    funext I J
    rw [liftRight_localMat]
    simp only [localMat]
    have hiff :
        (∀ r : Fin (n + m), r.val ≠ i → r.val ≠ i + 1 → tupleSwapLen I r = tupleSwapLen J r) ↔
        (∀ r : Fin (m + n), r.val ≠ i → r.val ≠ i + 1 → I r = J r) := by
      constructor
      · intro h r h1 h2; exact h ⟨r.val, by omega⟩ h1 h2
      · intro h r h1 h2; exact h ⟨r.val, by omega⟩ h1 h2
    by_cases hc : ∀ r : Fin (m + n), r.val ≠ i → r.val ≠ i + 1 → I r = J r
    · rw [if_pos (hiff.mpr hc), if_pos hc]; rfl
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  induction w with
  | nil =>
      have h1 : liftLeft (m := m) (matId (k := k) d n) = matId d (m + n) := by
        funext I J; simp only [liftLeft, matId, kronecker]
        have hiff : (tupleTake (m := m) (n := n) I = tupleTake J ∧
            tupleDrop (m := m) (n := n) I = tupleDrop J) ↔ (I = J) := by
          constructor
          · rintro ⟨h1, h2⟩; rw [← tupleAppend_take_drop I, ← tupleAppend_take_drop J, h1, h2]
          · intro h; subst h; exact ⟨rfl, rfl⟩
        by_cases hIJ : I = J
        · have ⟨h1, h2⟩ := hiff.mpr hIJ; rw [if_pos h1, if_pos h2, if_pos hIJ, one_mul]
        · rw [if_neg hIJ]
          by_cases h1 : tupleTake (m := m) (n := n) I = tupleTake J
          · have h2 : tupleDrop (m := m) (n := n) I ≠ tupleDrop J := fun h2 => hIJ (hiff.mp ⟨h1, h2⟩)
            rw [if_pos h1, if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      have h2 : (fun I J : Fin (m + n) → Fin d =>
          liftRight (n := m) (matId (k := k) d n) (tupleSwapLen I) (tupleSwapLen J)) = matId d (m + n) := by
        funext I J; simp only [liftRight, matId, kronecker]
        have hiff : (tupleTake (m := n) (n := m) (tupleSwapLen I) = tupleTake (tupleSwapLen J) ∧
            tupleDrop (m := n) (n := m) (tupleSwapLen I) = tupleDrop (tupleSwapLen J)) ↔ (I = J) := by
          constructor
          · rintro ⟨h1, h2⟩
            have hs : tupleSwapLen I = tupleSwapLen J := by
              rw [← tupleAppend_take_drop (tupleSwapLen I), ← tupleAppend_take_drop (tupleSwapLen J), h1, h2]
            rw [← tupleSwapLen_invol I, ← tupleSwapLen_invol J, hs]
          · intro h; subst h; exact ⟨rfl, rfl⟩
        by_cases hIJ : I = J
        · have ⟨h1, h2⟩ := hiff.mpr hIJ; rw [if_pos h1, if_pos h2, if_pos hIJ, one_mul]
        · rw [if_neg hIJ]
          by_cases h1 : tupleTake (m := n) (n := m) (tupleSwapLen I) = tupleTake (tupleSwapLen J)
          · have h2 : tupleDrop (m := n) (n := m) (tupleSwapLen I) ≠ tupleDrop (tupleSwapLen J) :=
              fun h2 => hIJ (hiff.mp ⟨h1, h2⟩)
            rw [if_pos h1, if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      simp only [ybWordMat, h1, h2, matMul_id_left, matMul_id_right]
  | gen i hi =>
      simp only [ybWordMat, liftLeft_localMat, hloc_swap]
      exact (blockBraid_slide_local_right Y m n i hi).1
  | invGen i hi =>
      simp only [ybWordMat, liftLeft_localMat, hloc_swap]
      exact (blockBraid_slide_local_right Y m n i hi).2
  | comp w₁ w₂ ih₁ ih₂ =>
      simp only [ybWordMat, ← liftLeft_mul]
      have hmul_swap :
          (fun I J : Fin (m + n) → Fin d =>
            liftRight (n := m) (matMul (ybWordMat Y n w₁) (ybWordMat Y n w₂)) (tupleSwapLen I) (tupleSwapLen J)) =
          matMul
            (fun I J => liftRight (n := m) (ybWordMat Y n w₁) (tupleSwapLen I) (tupleSwapLen J))
            (fun I J => liftRight (n := m) (ybWordMat Y n w₂) (tupleSwapLen I) (tupleSwapLen J)) := by
        funext I J
        rw [← liftRight_mul]
        simp only [matMul]
        rw [sumTuple_swapLen d m n]
        apply sumTuple_congr; intro K
        simp only [tupleSwapLen_invol]
      rw [hmul_swap, ← matMul_assoc, ih₁, matMul_assoc, ih₂, ← matMul_assoc]

private theorem part1b_rform (k : Type) [Field k] (d : Nat) (Y : YBOperator k d) (m n : Nat) :
    (∀ x y, DinatSub Y m x → rawRForm Y m n x y = 0) ∧
    (∀ x y, DinatSub Y n y → rawRForm Y m n x y = 0) ∧
    (∀ (I J : Fin m → Fin d) (K L : Fin n → Fin d),
      coendMk Y (m + n) (fun P Q =>
        sumTuple d m (fun A => sumTuple d n (fun B =>
          rawRForm Y m n
            (fun U W => kronecker U J * kronecker W A)
            (fun U W => kronecker U L * kronecker W B) *
          rawCoendMul
            (fun U W => kronecker U A * kronecker W I)
            (fun U W => kronecker U B * kronecker W K) P Q))) =
      coendMk Y (m + n) (fun P Q =>
        sumTuple d m (fun A => sumTuple d n (fun B =>
          rawRForm Y m n
            (fun U W => kronecker U A * kronecker W I)
            (fun U W => kronecker U B * kronecker W K) *
          rawCoendMul
            (fun U W => kronecker U L * kronecker W B)
            (fun U W => kronecker U J * kronecker W A)
            (tupleSwapLen P) (tupleSwapLen Q))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx
    induction hx with
    | zero =>
        simp only [rawRForm, zero_mul]
        exact sumTuple_eq_zero d m _ (fun _ => sumTuple_eq_zero d m _ (fun _ =>
          sumTuple_eq_zero d n _ (fun _ => sumTuple_eq_zero d n _ (fun _ => rfl))))
    | gen w A B =>
        simp only [rawRForm, dinatGen]
        -- Swap sums so L, K are outer and J, I are inner
        rw [sumTuple_swap d m m]
        have hswap1 : ∀ I,
            sumTuple d m (fun J => sumTuple d n (fun L => sumTuple d n (fun K =>
              (ybWordMat Y m w A J * kronecker I B - kronecker J A * ybWordMat Y m w I B) *
              y L K * ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)))) =
            sumTuple d n (fun L => sumTuple d n (fun K => y L K *
              sumTuple d m (fun J =>
                (ybWordMat Y m w A J * kronecker I B - kronecker J A * ybWordMat Y m w I B) *
                ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)))) := by
          intro I
          rw [sumTuple_swap d m n]
          apply sumTuple_congr; intro L
          rw [sumTuple_swap d m n]
          apply sumTuple_congr; intro K
          rw [← sumTuple_smul_left]
          apply sumTuple_congr; intro J
          rw [mul_assoc, mul_comm (y L K), ← mul_assoc, mul_comm _ (y L K)]
        simp only [hswap1]
        rw [sumTuple_swap d m n]
        apply sumTuple_eq_zero; intro L
        rw [sumTuple_swap d m n]
        apply sumTuple_eq_zero; intro K
        rw [sumTuple_smul_left]
        suffices h0 :
            sumTuple d m (fun I => sumTuple d m (fun J =>
              (ybWordMat Y m w A J * kronecker I B - kronecker J A * ybWordMat Y m w I B) *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K))) = 0 by
          rw [h0, mul_zero]
        have hinner : ∀ I,
            sumTuple d m (fun J =>
              (ybWordMat Y m w A J * kronecker I B - kronecker J A * ybWordMat Y m w I B) *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)) =
            kronecker I B * sumTuple d m (fun J => ybWordMat Y m w A J *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)) -
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L A)) (tupleAppend I K) *
              ybWordMat Y m w I B := by
          intro I
          have hsub : (fun J =>
              (ybWordMat Y m w A J * kronecker I B - kronecker J A * ybWordMat Y m w I B) *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)) =
            (fun J =>
              kronecker I B * (ybWordMat Y m w A J *
                ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)) -
              (ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) *
                ybWordMat Y m w I B) * kronecker J A) := by
            funext J
            rw [sub_mul, mul_comm (ybWordMat Y m w A J) (kronecker I B), mul_assoc (kronecker I B),
                mul_assoc (kronecker J A), mul_comm (kronecker J A),
                mul_comm (ybWordMat Y m w I B)]
          rw [hsub, sumTuple_sub, sumTuple_smul_left, sumTuple_kron_right]
        simp only [hinner, sumTuple_sub]
        have h1 : sumTuple d m (fun I => kronecker I B * sumTuple d m (fun J =>
            ybWordMat Y m w A J * ybWordMat Y (m + n) (blockBraidWord m n)
              (tupleSwapLen (tupleAppend L J)) (tupleAppend I K))) =
          sumTuple d m (fun J => ybWordMat Y m w A J *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend B K)) := by
          have : (fun I => kronecker I B * sumTuple d m (fun J =>
              ybWordMat Y m w A J * ybWordMat Y (m + n) (blockBraidWord m n)
                (tupleSwapLen (tupleAppend L J)) (tupleAppend I K))) =
            (fun I => (sumTuple d m (fun J =>
              ybWordMat Y m w A J * ybWordMat Y (m + n) (blockBraidWord m n)
                (tupleSwapLen (tupleAppend L J)) (tupleAppend I K))) * kronecker I B) := by
            funext I; exact mul_comm _ _
          rw [this, sumTuple_kron_right]
        rw [h1]
        have hslide := congrFun (congrFun (blockBraid_slide_word_left (n := n) Y w)
          (tupleSwapLen (tupleAppend L A))) (tupleAppend B K)
        simp only [matMul, liftRight, liftLeft] at hslide
        rw [sumTuple_append] at hslide
        have hL_sl : sumTuple d m (fun I => sumTuple d n (fun K' =>
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L A)) (tupleAppend I K') *
            (ybWordMat Y m w (tupleTake (tupleAppend I K')) (tupleTake (tupleAppend B K)) *
             kronecker (tupleDrop (tupleAppend I K')) (tupleDrop (tupleAppend B K))))) =
          sumTuple d m (fun I =>
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L A)) (tupleAppend I K) *
            ybWordMat Y m w I B) := by
          apply sumTuple_congr; intro I
          simp only [tupleTake_append, tupleDrop_append]
          have : (fun K' =>
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L A)) (tupleAppend I K') *
              (ybWordMat Y m w I B * kronecker K' K)) =
            (fun K' =>
              (ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L A)) (tupleAppend I K') *
               ybWordMat Y m w I B) * kronecker K' K) := by funext K'; rw [mul_assoc]
          rw [this, sumTuple_kron_right]
        rw [hL_sl] at hslide
        rw [sumTuple_swapLen d m n, sumTuple_append] at hslide
        have hR_sl : sumTuple d n (fun L' => sumTuple d m (fun J =>
            kronecker (tupleTake (tupleSwapLen (tupleSwapLen (tupleAppend L A)))) (tupleTake (tupleSwapLen (tupleSwapLen (tupleAppend L' J)))) *
            ybWordMat Y m w (tupleDrop (tupleSwapLen (tupleSwapLen (tupleAppend L A)))) (tupleDrop (tupleSwapLen (tupleSwapLen (tupleAppend L' J)))) *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L' J)) (tupleAppend B K))) =
          sumTuple d m (fun J => ybWordMat Y m w A J *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend B K)) := by
          simp only [tupleSwapLen_invol, tupleTake_append, tupleDrop_append]
          have : ∀ L', sumTuple d m (fun J =>
              kronecker L L' * ybWordMat Y m w A J *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L' J)) (tupleAppend B K)) =
            kronecker L L' * sumTuple d m (fun J =>
              ybWordMat Y m w A J *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L' J)) (tupleAppend B K)) := by
            intro L'
            rw [← sumTuple_smul_left]
            apply sumTuple_congr; intro J; rw [mul_assoc]
          simp only [this, sumTuple_kron_left]
        rw [hR_sl] at hslide
        rw [← hslide, sub_self]
    | @add x₁ x₂ _ _ ih₁ ih₂ =>
        simp only [rawRForm] at ih₁ ih₂ ⊢
        have h1 : ∀ J I L K,
            (x₁ J I + x₂ J I) * y L K * ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) =
            x₁ J I * y L K * ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) +
            x₂ J I * y L K * ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) := by
          intro J I L K; rw [add_mul, add_mul]
        simp only [h1, sumTuple_add, ih₁, ih₂, add_zero]
    | @smul a x₁ _ ih =>
        simp only [rawRForm] at ih ⊢
        have h1 : ∀ J I L K,
            a * x₁ J I * y L K * ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) =
            a * (x₁ J I * y L K * ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)) := by
          intro J I L K; rw [mul_assoc a (x₁ J I) (y L K), mul_assoc a (x₁ J I * y L K)]
        simp only [h1, sumTuple_smul_left, ih, mul_zero]
  · intro x y hy
    induction hy with
    | zero =>
        simp only [rawRForm, mul_zero, zero_mul]
        exact sumTuple_eq_zero d m _ (fun _ => sumTuple_eq_zero d m _ (fun _ =>
          sumTuple_eq_zero d n _ (fun _ => sumTuple_eq_zero d n _ (fun _ => rfl))))
    | gen w A B =>
        simp only [rawRForm, dinatGen]
        apply sumTuple_eq_zero; intro J
        apply sumTuple_eq_zero; intro I
        have hfac : ∀ L K,
            x J I * (ybWordMat Y n w A L * kronecker K B - kronecker L A * ybWordMat Y n w K B) *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) =
            x J I * ((ybWordMat Y n w A L * kronecker K B - kronecker L A * ybWordMat Y n w K B) *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)) := by
          intro L K; exact mul_assoc _ _ _
        simp only [hfac, sumTuple_smul_left]
        suffices h0 :
            sumTuple d n (fun L => sumTuple d n (fun K =>
              (ybWordMat Y n w A L * kronecker K B - kronecker L A * ybWordMat Y n w K B) *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K))) = 0 by
          rw [h0, mul_zero]
        have hinner : ∀ L,
            sumTuple d n (fun K =>
              (ybWordMat Y n w A L * kronecker K B - kronecker L A * ybWordMat Y n w K B) *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)) =
            ybWordMat Y n w A L *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I B) -
            kronecker L A * sumTuple d n (fun K =>
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) *
              ybWordMat Y n w K B) := by
          intro L
          have hsub : (fun K =>
              (ybWordMat Y n w A L * kronecker K B - kronecker L A * ybWordMat Y n w K B) *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)) =
            (fun K =>
              (ybWordMat Y n w A L *
                ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)) *
                kronecker K B -
              kronecker L A * (ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) *
                ybWordMat Y n w K B)) := by
            funext K
            rw [sub_mul, mul_assoc (ybWordMat Y n w A L), mul_comm (kronecker K B),
                ← mul_assoc (ybWordMat Y n w A L), mul_assoc (kronecker L A),
                mul_comm (ybWordMat Y n w K B)]
          rw [hsub, sumTuple_sub, sumTuple_kron_right, sumTuple_smul_left]
        simp only [hinner, sumTuple_sub]
        have h2 : sumTuple d n (fun L => kronecker L A * sumTuple d n (fun K =>
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) *
            ybWordMat Y n w K B)) =
          sumTuple d n (fun K =>
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend A J)) (tupleAppend I K) *
            ybWordMat Y n w K B) := by
          have : (fun L => kronecker L A * sumTuple d n (fun K =>
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) *
              ybWordMat Y n w K B)) =
            (fun L => (sumTuple d n (fun K =>
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) *
              ybWordMat Y n w K B)) * kronecker L A) := by
            funext L; exact mul_comm _ _
          rw [this, sumTuple_kron_right]
        rw [h2]
        have hslide := congrFun (congrFun (blockBraid_slide_word_right (m := m) Y w)
          (tupleSwapLen (tupleAppend A J))) (tupleAppend I B)
        simp only [matMul, liftRight, liftLeft] at hslide
        rw [sumTuple_append] at hslide
        have hL_sl : sumTuple d m (fun I' => sumTuple d n (fun K =>
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend A J)) (tupleAppend I' K) *
            (kronecker (tupleTake (tupleAppend I' K)) (tupleTake (tupleAppend I B)) *
             ybWordMat Y n w (tupleDrop (tupleAppend I' K)) (tupleDrop (tupleAppend I B))))) =
          sumTuple d n (fun K =>
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend A J)) (tupleAppend I K) *
            ybWordMat Y n w K B) := by
          simp only [tupleTake_append, tupleDrop_append]
          have : ∀ I', sumTuple d n (fun K =>
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend A J)) (tupleAppend I' K) *
              (kronecker I' I * ybWordMat Y n w K B)) =
            (sumTuple d n (fun K =>
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend A J)) (tupleAppend I' K) *
              ybWordMat Y n w K B)) * kronecker I' I := by
            intro I'
            rw [← sumTuple_smul_right]
            apply sumTuple_congr; intro K
            rw [mul_comm (kronecker I' I), ← mul_assoc]
          simp only [this, sumTuple_kron_right]
        rw [hL_sl] at hslide
        rw [sumTuple_swapLen d m n, sumTuple_append] at hslide
        have hR_sl : sumTuple d n (fun L => sumTuple d m (fun J' =>
            ybWordMat Y n w (tupleTake (tupleSwapLen (tupleSwapLen (tupleAppend A J)))) (tupleTake (tupleSwapLen (tupleSwapLen (tupleAppend L J')))) *
            kronecker (tupleDrop (tupleSwapLen (tupleSwapLen (tupleAppend A J)))) (tupleDrop (tupleSwapLen (tupleSwapLen (tupleAppend L J')))) *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J')) (tupleAppend I B))) =
          sumTuple d n (fun L => ybWordMat Y n w A L *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I B)) := by
          apply sumTuple_congr; intro L
          simp only [tupleSwapLen_invol, tupleTake_append, tupleDrop_append]
          have : (fun J' =>
              ybWordMat Y n w A L * kronecker J J' *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J')) (tupleAppend I B)) =
            (fun J' =>
              kronecker J J' * (ybWordMat Y n w A L *
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J')) (tupleAppend I B))) := by
            funext J'; rw [mul_comm (ybWordMat Y n w A L) (kronecker J J'), mul_assoc]
          rw [this, sumTuple_kron_left]
        rw [hR_sl] at hslide
        rw [← hslide, sub_self]
    | @add y₁ y₂ _ _ ih₁ ih₂ =>
        simp only [rawRForm] at ih₁ ih₂ ⊢
        have h1 : ∀ J I L K,
            x J I * (y₁ L K + y₂ L K) * ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) =
            x J I * y₁ L K * ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) +
            x J I * y₂ L K * ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) := by
          intro J I L K; rw [mul_add, add_mul]
        simp only [h1, sumTuple_add, ih₁, ih₂, add_zero]
    | @smul a y₁ _ ih =>
        simp only [rawRForm] at ih ⊢
        have h1 : ∀ J I L K,
            x J I * (a * y₁ L K) * ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) =
            a * (x J I * y₁ L K * ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)) := by
          intro J I L K
          rw [← mul_assoc (x J I) a (y₁ L K), mul_comm (x J I) a,
              mul_assoc a (x J I) (y₁ L K), mul_assoc a (x J I * y₁ L K)]
        simp only [h1, sumTuple_smul_left, ih, mul_zero]
  · intro I J K L
    have hrBasis : ∀ (U₁ U₂ : Fin m → Fin d) (W₁ W₂ : Fin n → Fin d),
        rawRForm Y m n
          (fun U W => kronecker U U₁ * kronecker W U₂)
          (fun U W => kronecker U W₁ * kronecker W W₂) =
        ybWordMat Y (m + n) (blockBraidWord m n)
          (tupleSwapLen (tupleAppend W₁ U₁)) (tupleAppend U₂ W₂) := by
      intro U₁ U₂ W₁ W₂
      simp only [rawRForm]
      have h1 : ∀ J' I' L',
          sumTuple d n (fun K' =>
            kronecker J' U₁ * kronecker I' U₂ * (kronecker L' W₁ * kronecker K' W₂) *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L' J')) (tupleAppend I' K')) =
          kronecker J' U₁ * kronecker I' U₂ * kronecker L' W₁ *
          ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L' J')) (tupleAppend I' W₂) := by
        intro J' I' L'
        have : (fun K' =>
            kronecker J' U₁ * kronecker I' U₂ * (kronecker L' W₁ * kronecker K' W₂) *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L' J')) (tupleAppend I' K')) =
          (fun K' =>
            (kronecker J' U₁ * kronecker I' U₂ * kronecker L' W₁ *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L' J')) (tupleAppend I' K')) *
            kronecker K' W₂) := by
          funext K'
          rw [← mul_assoc (kronecker J' U₁ * kronecker I' U₂),
              mul_assoc (kronecker J' U₁ * kronecker I' U₂ * kronecker L' W₁),
              mul_comm (kronecker K' W₂), ← mul_assoc]
        rw [this, sumTuple_kron_right]
      simp only [h1]
      have h2 : ∀ J' I',
          sumTuple d n (fun L' =>
            kronecker J' U₁ * kronecker I' U₂ * kronecker L' W₁ *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L' J')) (tupleAppend I' W₂)) =
          kronecker J' U₁ * kronecker I' U₂ *
          ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend W₁ J')) (tupleAppend I' W₂) := by
        intro J' I'
        have : (fun L' =>
            kronecker J' U₁ * kronecker I' U₂ * kronecker L' W₁ *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L' J')) (tupleAppend I' W₂)) =
          (fun L' =>
            (kronecker J' U₁ * kronecker I' U₂ *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L' J')) (tupleAppend I' W₂)) *
            kronecker L' W₁) := by
          funext L'
          rw [mul_assoc (kronecker J' U₁ * kronecker I' U₂), mul_comm (kronecker L' W₁), ← mul_assoc]
        rw [this, sumTuple_kron_right]
      simp only [h2]
      have h3 : ∀ J',
          sumTuple d m (fun I' =>
            kronecker J' U₁ * kronecker I' U₂ *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend W₁ J')) (tupleAppend I' W₂)) =
          kronecker J' U₁ *
          ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend W₁ J')) (tupleAppend U₂ W₂) := by
        intro J'
        have : (fun I' =>
            kronecker J' U₁ * kronecker I' U₂ *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend W₁ J')) (tupleAppend I' W₂)) =
          (fun I' =>
            (kronecker J' U₁ *
            ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend W₁ J')) (tupleAppend I' W₂)) *
            kronecker I' U₂) := by
          funext I'; rw [mul_assoc (kronecker J' U₁), mul_comm (kronecker I' U₂), ← mul_assoc]
        rw [this, sumTuple_kron_right]
      simp only [h3]
      have : (fun J' =>
          kronecker J' U₁ *
          ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend W₁ J')) (tupleAppend U₂ W₂)) =
        (fun J' =>
          ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend W₁ J')) (tupleAppend U₂ W₂) *
          kronecker J' U₁) := by funext J'; exact mul_comm _ _
      rw [this, sumTuple_kron_right]
    apply Quot.sound
    have hdiff :
        (fun P Q =>
          sumTuple d m (fun A => sumTuple d n (fun B =>
            rawRForm Y m n
              (fun U W => kronecker U J * kronecker W A)
              (fun U W => kronecker U L * kronecker W B) *
            rawCoendMul
              (fun U W => kronecker U A * kronecker W I)
              (fun U W => kronecker U B * kronecker W K) P Q)) -
          sumTuple d m (fun A => sumTuple d n (fun B =>
            rawRForm Y m n
              (fun U W => kronecker U A * kronecker W I)
              (fun U W => kronecker U B * kronecker W K) *
            rawCoendMul
              (fun U W => kronecker U L * kronecker W B)
              (fun U W => kronecker U J * kronecker W A)
              (tupleSwapLen P) (tupleSwapLen Q)))) =
        dinatGen Y (m + n) (blockBraidWord m n)
          (tupleSwapLen (tupleAppend L J)) (tupleAppend I K) := by
      funext P Q
      simp only [hrBasis, rawCoendMul, dinatGen]
      have hL : sumTuple d m (fun A => sumTuple d n (fun B =>
          ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend A B) *
          (kronecker (tupleTake P) A * kronecker (tupleTake Q) I *
           (kronecker (tupleDrop P) B * kronecker (tupleDrop Q) K)))) =
        ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) P *
        kronecker Q (tupleAppend I K) := by
        have h1 : ∀ A,
            sumTuple d n (fun B =>
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend A B) *
              (kronecker (tupleTake P) A * kronecker (tupleTake Q) I *
               (kronecker (tupleDrop P) B * kronecker (tupleDrop Q) K))) =
            kronecker (tupleTake P) A *
            (ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend A (tupleDrop P)) *
             (kronecker (tupleTake Q) I * kronecker (tupleDrop Q) K)) := by
          intro A
          have : (fun B =>
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend A B) *
              (kronecker (tupleTake P) A * kronecker (tupleTake Q) I *
               (kronecker (tupleDrop P) B * kronecker (tupleDrop Q) K))) =
            (fun B =>
              kronecker (tupleDrop P) B *
              (kronecker (tupleTake P) A *
               (ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend A B) *
                (kronecker (tupleTake Q) I * kronecker (tupleDrop Q) K)))) := by
            funext B
            rw [mul_comm (kronecker (tupleDrop P) B) (kronecker (tupleDrop Q) K)]
            rw [← mul_assoc (kronecker (tupleTake P) A * kronecker (tupleTake Q) I)]
            rw [mul_assoc (kronecker (tupleTake P) A),
                mul_comm (kronecker (tupleTake Q) I) (kronecker (tupleDrop Q) K)]
            rw [← mul_assoc, mul_comm (ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend A B) *
                (kronecker (tupleTake P) A * (kronecker (tupleDrop Q) K * kronecker (tupleTake Q) I))) (kronecker (tupleDrop P) B)]
            congr 1
            rw [mul_comm (kronecker (tupleDrop Q) K) (kronecker (tupleTake Q) I)]
            rw [← mul_assoc, mul_comm (ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend A B)) (kronecker (tupleTake P) A),
                mul_assoc]
          rw [this, sumTuple_kron_left]
        simp only [h1, sumTuple_kron_left, tupleAppend_take_drop]
        congr 1
        simp only [kronecker]
        have hiff : (tupleTake (m := m) (n := n) Q = I ∧ tupleDrop (m := m) (n := n) Q = K) ↔
            (Q = tupleAppend I K) := by
          constructor
          · rintro ⟨h1, h2⟩; rw [← tupleAppend_take_drop Q, h1, h2]
          · intro h; subst h; exact ⟨tupleTake_append I K, tupleDrop_append I K⟩
        by_cases hQ : Q = tupleAppend I K
        · have ⟨h1, h2⟩ := hiff.mpr hQ; rw [if_pos h1, if_pos h2, if_pos hQ, one_mul]
        · rw [if_neg hQ]
          by_cases h1 : tupleTake (m := m) (n := n) Q = I
          · have h2 : tupleDrop (m := m) (n := n) Q ≠ K := fun h2 => hQ (hiff.mp ⟨h1, h2⟩)
            rw [if_pos h1, if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      have hR : sumTuple d m (fun A => sumTuple d n (fun B =>
          ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend B A)) (tupleAppend I K) *
          (kronecker (tupleTake (tupleSwapLen P)) L * kronecker (tupleTake (tupleSwapLen Q)) B *
           (kronecker (tupleDrop (tupleSwapLen P)) J * kronecker (tupleDrop (tupleSwapLen Q)) A)))) =
        kronecker P (tupleSwapLen (tupleAppend L J)) *
        ybWordMat Y (m + n) (blockBraidWord m n) Q (tupleAppend I K) := by
        have h1 : ∀ A,
            sumTuple d n (fun B =>
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend B A)) (tupleAppend I K) *
              (kronecker (tupleTake (tupleSwapLen P)) L * kronecker (tupleTake (tupleSwapLen Q)) B *
               (kronecker (tupleDrop (tupleSwapLen P)) J * kronecker (tupleDrop (tupleSwapLen Q)) A))) =
            kronecker (tupleDrop (tupleSwapLen Q)) A *
            (kronecker (tupleTake (tupleSwapLen P)) L * kronecker (tupleDrop (tupleSwapLen P)) J *
             ybWordMat Y (m + n) (blockBraidWord m n)
               (tupleSwapLen (tupleAppend (tupleTake (tupleSwapLen Q)) A)) (tupleAppend I K)) := by
          intro A
          have : (fun B =>
              ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend B A)) (tupleAppend I K) *
              (kronecker (tupleTake (tupleSwapLen P)) L * kronecker (tupleTake (tupleSwapLen Q)) B *
               (kronecker (tupleDrop (tupleSwapLen P)) J * kronecker (tupleDrop (tupleSwapLen Q)) A))) =
            (fun B =>
              kronecker (tupleTake (tupleSwapLen Q)) B *
              (kronecker (tupleDrop (tupleSwapLen Q)) A *
               (kronecker (tupleTake (tupleSwapLen P)) L * kronecker (tupleDrop (tupleSwapLen P)) J *
                ybWordMat Y (m + n) (blockBraidWord m n) (tupleSwapLen (tupleAppend B A)) (tupleAppend I K)))) := by
            funext B
            have h5 : ∀ a b c d e : k, a * (b * c * (d * e)) = c * (e * (b * d * a)) := fun a b c d e => by
              rw [mul_comm a (b * c * (d * e)), mul_comm b c, mul_assoc c b (d * e),
                  mul_assoc c (b * (d * e)) a, mul_comm d e, ← mul_assoc b e d,
                  mul_comm b e, mul_assoc e b d, mul_assoc e (b * d) a]
            exact h5 _ _ _ _ _
          rw [this, sumTuple_kron_left]
        simp only [h1, sumTuple_kron_left, tupleAppend_take_drop, tupleSwapLen_invol]
        congr 1
        simp only [kronecker]
        have hiff : (tupleTake (m := n) (n := m) (tupleSwapLen P) = L ∧
            tupleDrop (m := n) (n := m) (tupleSwapLen P) = J) ↔
            (P = tupleSwapLen (tupleAppend L J)) := by
          constructor
          · rintro ⟨h1, h2⟩
            have hs : tupleSwapLen P = tupleAppend L J := by
              rw [← tupleAppend_take_drop (tupleSwapLen P), h1, h2]
            rw [← tupleSwapLen_invol P, hs]
          · intro h; subst h
            simp only [tupleSwapLen_invol, tupleTake_append, tupleDrop_append, and_self]
        by_cases hP : P = tupleSwapLen (tupleAppend L J)
        · have ⟨h1, h2⟩ := hiff.mpr hP; rw [if_pos h1, if_pos h2, if_pos hP, one_mul]
        · rw [if_neg hP]
          by_cases h1 : tupleTake (m := n) (n := m) (tupleSwapLen P) = L
          · have h2 : tupleDrop (m := n) (n := m) (tupleSwapLen P) ≠ J := fun h2 => hP (hiff.mp ⟨h1, h2⟩)
            rw [if_pos h1, if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      rw [hL, hR]
    rw [hdiff]
    exact DinatSub.gen (blockBraidWord m n) (tupleSwapLen (tupleAppend L J)) (tupleAppend I K)

/-! ## Section 5: Finite-Dimensional Subspace Basis and Dual Basis (for Parts 2, 3, 4) -/

private theorem foldl_vec_eq_sumFinVec {k : Type} [Field k] (V : Vec k) :
    ∀ (r : Nat) (f : Fin r → V.carrier),
      Fin.foldl r (fun acc i => V.add acc (f i)) V.zero = sumFinVec V r f
  | 0, _ => rfl
  | r + 1, f => by
      simp only [Fin.foldl_succ_last, sumFinVec]
      rw [foldl_vec_eq_sumFinVec V r]

/-- Every subspace `U` of `Fin N → k` admits a finite basis `b : Fin r → (Fin N → k)` in `U`
together with dual vectors `c : Fin r → (Fin N → k)` such that `⟨b_p, c_q⟩ = δ_{p,q}`
and every `u ∈ U` expands as `u = ∑_p ⟨u, c_p⟩ • b_p`. -/
private theorem subspace_dual_basis {k : Type} [Field k] :
    ∀ (N : Nat) (U : (Fin N → k) → Prop),
      U (fun _ => 0) →
      (∀ u v, U u → U v → U (fun i => u i + v i)) →
      (∀ a u, U u → U (fun i => a * u i)) →
      ∃ (r : Nat) (b : Fin r → (Fin N → k)) (c : Fin r → (Fin N → k)),
        (∀ p, U (b p)) ∧
        (∀ p q, sumFin N (fun i => b p i * c q i) = kronecker p q) ∧
        (∀ u, U u → ∀ i, u i = sumFin r (fun p => sumFin N (fun j => u j * c p j) * b p i))
  | 0, U, h0, _, _ => by
      refine ⟨0, fun p => Fin.elim0 p, fun p => Fin.elim0 p,
              fun p => Fin.elim0 p, fun p => Fin.elim0 p, ?_⟩
      intro _ _ i; exact Fin.elim0 i
  | N + 1, U, h0, hadd, hsmul => by
      let U' : (Fin N → k) → Prop := fun v => U (fun i =>
        if h : i.val < N then v ⟨i.val, h⟩ else 0)
      have h0' : U' (fun _ => 0) := by
        have : (fun i : Fin (N + 1) => if h : i.val < N then (0 : k) else 0) = (fun _ => 0) := by
          funext i; split <;> rfl
        simpa [U', this] using h0
      have hadd' : ∀ u v, U' u → U' v → U' (fun i => u i + v i) := by
        intro u v hu hv
        have := hadd _ _ hu hv
        have heq : (fun i : Fin (N + 1) =>
            (if h : i.val < N then u ⟨i.val, h⟩ else 0) +
            (if h : i.val < N then v ⟨i.val, h⟩ else 0)) =
          (fun i : Fin (N + 1) => if h : i.val < N then u ⟨i.val, h⟩ + v ⟨i.val, h⟩ else 0) := by
          funext i; split <;> simp
        simpa [U', heq] using this
      have hsmul' : ∀ a u, U' u → U' (fun i => a * u i) := by
        intro a u hu
        have := hsmul a _ hu
        have heq : (fun i : Fin (N + 1) => a * (if h : i.val < N then u ⟨i.val, h⟩ else 0)) =
          (fun i : Fin (N + 1) => if h : i.val < N then a * u ⟨i.val, h⟩ else 0) := by
          funext i; split <;> simp
        simpa [U', heq] using this
      obtain ⟨r, b', c', hb', hdual', hexp'⟩ := subspace_dual_basis N U' h0' hadd' hsmul'
      let ext0 : (Fin N → k) → (Fin (N + 1) → k) := fun v i =>
        if h : i.val < N then v ⟨i.val, h⟩ else 0
      by_cases hex : ∃ w : Fin (N + 1) → k, U w ∧ w (Fin.last N) ≠ 0
      · let w0 : Fin (N + 1) → k := Classical.choose hex
        have hw0U : U w0 := (Classical.choose_spec hex).1
        have hw0ne : w0 (Fin.last N) ≠ 0 := (Classical.choose_spec hex).2
        let w : Fin (N + 1) → k := fun i => (w0 (Fin.last N))⁻¹ * w0 i
        have hwU : U w := hsmul _ _ hw0U
        have hwLast : w (Fin.last N) = 1 := k_inv_mul_cancel hw0ne
        let b : Fin (r + 1) → (Fin (N + 1) → k) := fun p =>
          if hp : p.val < r then ext0 (b' ⟨p.val, hp⟩) else w
        let c : Fin (r + 1) → (Fin (N + 1) → k) := fun q =>
          if hq : q.val < r then
            fun i =>
              if hi : i.val < N then c' ⟨q.val, hq⟩ ⟨i.val, hi⟩
              else - sumFin N (fun j => w j.castSucc * c' ⟨q.val, hq⟩ j)
          else
            fun i => if i = Fin.last N then 1 else 0
        refine ⟨r + 1, b, c, ?_, ?_, ?_⟩
        · intro p; simp only [b]; split
          · exact hb' _
          · exact hwU
        · intro p q
          simp only [b, c]
          by_cases hp : p.val < r <;> by_cases hq : q.val < r
          · rw [dif_pos hp, dif_pos hq]
            simp only [sumFin, ext0]
            have hlast : ¬ ((Fin.last N).val < N) := by simp
            rw [dif_neg hlast, zero_mul, add_zero]
            have hcast : (fun i : Fin N =>
                (if h : i.castSucc.val < N then b' ⟨p.val, hp⟩ ⟨i.castSucc.val, h⟩ else 0) *
                (if hi : i.castSucc.val < N then c' ⟨q.val, hq⟩ ⟨i.castSucc.val, hi⟩
                 else -sumFin N (fun j => w j.castSucc * c' ⟨q.val, hq⟩ j))) =
              (fun i : Fin N => b' ⟨p.val, hp⟩ i * c' ⟨q.val, hq⟩ i) := by
              funext i; simp only [Fin.val_castSucc, i.isLt, dite_true]
            rw [hcast, hdual']
            simp only [kronecker]
            have hiff : ((⟨p.val, hp⟩ : Fin r) = ⟨q.val, hq⟩) ↔ (p = q) :=
              ⟨fun h => Fin.ext (congrArg (Fin.val (n := r)) h),
               fun h => Fin.ext (congrArg (Fin.val (n := r + 1)) h)⟩
            by_cases heq : p = q
            · rw [if_pos (hiff.mpr heq), if_pos heq]
            · rw [if_neg (fun h => heq (hiff.mp h)), if_neg heq]
          · rw [dif_pos hp, dif_neg hq]
            simp only [sumFin, ext0]
            have hlast : ¬ ((Fin.last N).val < N) := by simp
            rw [dif_neg hlast, zero_mul, add_zero]
            have hzero : sumFin N (fun i =>
                (if h : i.castSucc.val < N then b' ⟨p.val, hp⟩ ⟨i.castSucc.val, h⟩ else 0) *
                (if i.castSucc = Fin.last N then 1 else 0)) = 0 := by
              apply sumFin_eq_zero; intro i
              have hne : i.castSucc ≠ Fin.last N := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              rw [if_neg hne, mul_zero]
            rw [hzero]
            have hne : p ≠ q := fun h => hq (h ▸ hp)
            simp only [kronecker, if_neg hne]
          · rw [dif_neg hp, dif_pos hq]
            simp only [sumFin]
            have hlast : ¬ ((Fin.last N).val < N) := by simp
            rw [dif_neg hlast, hwLast, one_mul]
            have hcast : (fun i : Fin N => w i.castSucc *
                (if hi : i.castSucc.val < N then c' ⟨q.val, hq⟩ ⟨i.castSucc.val, hi⟩
                 else -sumFin N (fun j => w j.castSucc * c' ⟨q.val, hq⟩ j))) =
              (fun i : Fin N => w i.castSucc * c' ⟨q.val, hq⟩ i) := by
              funext i; simp only [Fin.val_castSucc, i.isLt, dite_true]
            rw [hcast, add_neg_cancel]
            have hne : p ≠ q := fun h => hp (h ▸ hq)
            simp only [kronecker, if_neg hne]
          · rw [dif_neg hp, dif_neg hq]
            simp only [sumFin, ite_true, hwLast, one_mul]
            have hzero : sumFin N (fun i => w i.castSucc * (if i.castSucc = Fin.last N then 1 else 0)) = 0 := by
              apply sumFin_eq_zero; intro i
              have hne : i.castSucc ≠ Fin.last N := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              rw [if_neg hne, mul_zero]
            rw [hzero, zero_add]
            have heq : p = q := by
              apply Fin.ext; have := p.isLt; have := q.isLt; omega
            simp only [kronecker, if_pos heq]
        · intro u hu i
          let a : k := u (Fin.last N)
          let u0 : Fin (N + 1) → k := fun j => u j + (-a) * w j
          have hu0U : U u0 := hadd u _ hu (hsmul (-a) w hwU)
          have hu0Last : u0 (Fin.last N) = 0 := by
            simp only [u0, a, hwLast, mul_one, add_neg_cancel]
          have hu0_ext : u0 = ext0 (fun j : Fin N => u0 j.castSucc) := by
            funext j
            by_cases hj : j.val < N
            · simp only [ext0, dif_pos hj]; rfl
            · have hlast : j = Fin.last N := by apply Fin.ext; simp only [Fin.val_last]; have := j.isLt; omega
              subst hlast; simp only [ext0]; rw [dif_neg hj]; exact hu0Last
          have hu0' : U' (fun j : Fin N => u0 j.castSucc) := by
            have hU' : U' (fun j : Fin N => u0 j.castSucc) = U (ext0 (fun j : Fin N => u0 j.castSucc)) := rfl
            rw [hU', ← hu0_ext]; exact hu0U
          have hlast_c : sumFin (N + 1) (fun j => u j * c (Fin.last r) j) = a := by
            simp only [c]
            have hnr : ¬ ((Fin.last r).val < r) := by simp
            rw [dif_neg hnr]
            simp only [sumFin, ite_true, mul_one]
            have hzero : sumFin N (fun j => u j.castSucc * (if j.castSucc = Fin.last N then 1 else 0)) = 0 := by
              apply sumFin_eq_zero; intro j
              have hne : j.castSucc ≠ Fin.last N := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              rw [if_neg hne, mul_zero]
            rw [hzero, zero_add]
          have hcast_c : ∀ p : Fin r,
              sumFin (N + 1) (fun j => u j * c p.castSucc j) =
              sumFin N (fun j => u0 j.castSucc * c' p j) := by
            intro p
            simp only [c, Fin.val_castSucc, p.isLt, dite_true, sumFin]
            have hlast : ¬ ((Fin.last N).val < N) := by simp
            rw [dif_neg hlast]
            have h1 : sumFin N (fun j : Fin N => u j.castSucc *
                (if hi : j.val < N then c' ⟨p.val, p.isLt⟩ ⟨j.val, hi⟩
                 else -sumFin N (fun j' => w j'.castSucc * c' ⟨p.val, p.isLt⟩ j'))) =
              sumFin N (fun j : Fin N => u j.castSucc * c' p j) := by
              apply sumFin_congr; intro j; simp only [j.isLt, dite_true]
            rw [h1]
            have h2 : (fun j : Fin N => u0 j.castSucc * c' p j) =
              (fun j : Fin N => u j.castSucc * c' p j + (-a) * (w j.castSucc * c' p j)) := by
              funext j; simp only [u0, add_mul, mul_assoc]
            rw [h2, sumFin_add, sumFin_smul_left]
            simp only [a, mul_neg, neg_mul]
          have hnr : ¬ ((Fin.last r).val < r) := by simp
          have hb_last : b (Fin.last r) i = w i := by simp only [b, dif_neg hnr]
          have hcast_b : ∀ p : Fin r, b p.castSucc i = ext0 (b' p) i := by
            intro p; simp only [b, Fin.val_castSucc, p.isLt, dite_true]
          have hstep : sumFin (r + 1) (fun p => sumFin (N + 1) (fun j => u j * c p j) * b p i) =
              sumFin r (fun p => sumFin N (fun j => u0 j.castSucc * c' p j) * ext0 (b' p) i) + a * w i := by
            rw [sumFin, hlast_c, hb_last]
            congr 1
            apply sumFin_congr; intro p
            rw [hcast_c p, hcast_b p]
          rw [hstep]
          by_cases hi : i.val < N
          · have h3 : (fun p : Fin r => sumFin N (fun j => u0 j.castSucc * c' p j) * ext0 (b' p) i) =
              (fun p : Fin r => sumFin N (fun j => u0 j.castSucc * c' p j) * b' p ⟨i.val, hi⟩) := by
              funext p; simp only [ext0, dif_pos hi]
            rw [h3, ← hexp' (fun j : Fin N => u0 j.castSucc) hu0' ⟨i.val, hi⟩]
            have hci : (⟨i.val, hi⟩ : Fin N).castSucc = i := Fin.ext rfl
            rw [hci]
            simp only [u0]
            rw [add_assoc, neg_mul, add_comm (-(a * w i)) (a * w i), add_neg_cancel, add_zero]
          · have hlast : i = Fin.last N := by apply Fin.ext; simp only [Fin.val_last]; have := i.isLt; omega
            subst hlast
            have hzero : sumFin r (fun p => sumFin N (fun j => u0 j.castSucc * c' p j) * ext0 (b' p) (Fin.last N)) = 0 := by
              apply sumFin_eq_zero; intro p
              simp only [ext0, dif_neg hi, mul_zero]
            rw [hzero, zero_add, hwLast, mul_one]
      · refine ⟨r, fun p => ext0 (b' p), fun q => ext0 (c' q), ?_, ?_, ?_⟩
        · intro p; exact hb' p
        · intro p q
          simp only [sumFin, ext0]
          have hlast : ¬ ((Fin.last N).val < N) := by simp
          rw [dif_neg hlast, zero_mul, add_zero]
          have h1 : (fun i : Fin N =>
              (if h : i.castSucc.val < N then b' p ⟨i.castSucc.val, h⟩ else 0) *
              (if h : i.castSucc.val < N then c' q ⟨i.castSucc.val, h⟩ else 0)) =
            (fun i : Fin N => b' p i * c' q i) := by
            funext i; simp only [Fin.val_castSucc, i.isLt, dite_true]
          rw [h1, hdual']
        · intro u hu i
          have huLast : u (Fin.last N) = 0 := by
            apply Classical.byContradiction; intro hne
            exact hex ⟨u, hu, hne⟩
          have hu_ext : u = ext0 (fun j : Fin N => u j.castSucc) := by
            funext j
            by_cases hj : j.val < N
            · simp only [ext0, dif_pos hj]; rfl
            · have hlast : j = Fin.last N := by apply Fin.ext; simp only [Fin.val_last]; have := j.isLt; omega
              subst hlast; simp only [ext0, dif_neg hj]; exact huLast
          have hu' : U' (fun j : Fin N => u j.castSucc) := by
            have hU' : U' (fun j : Fin N => u j.castSucc) = U (ext0 (fun j : Fin N => u j.castSucc)) := rfl
            rw [hU', ← hu_ext]; exact hu
          have hpair : ∀ p : Fin r,
              sumFin (N + 1) (fun j => u j * ext0 (c' p) j) =
              sumFin N (fun j => u j.castSucc * c' p j) := by
            intro p
            simp only [sumFin, ext0]
            have hlast : ¬ ((Fin.last N).val < N) := by simp
            rw [dif_neg hlast, mul_zero, add_zero]
            apply sumFin_congr; intro j
            simp only [Fin.val_castSucc, j.isLt, dite_true]
          simp only [hpair]
          by_cases hi : i.val < N
          · have h1 : (fun p : Fin r => sumFin N (fun j => u j.castSucc * c' p j) * ext0 (b' p) i) =
              (fun p : Fin r => sumFin N (fun j => u j.castSucc * c' p j) * b' p ⟨i.val, hi⟩) := by
              funext p; simp only [ext0, dif_pos hi]
            rw [h1, ← hexp' (fun j : Fin N => u j.castSucc) hu' ⟨i.val, hi⟩]
            rfl
          · have hlast : i = Fin.last N := by apply Fin.ext; simp only [Fin.val_last]; have := i.isLt; omega
            subst hlast
            rw [huLast]
            symm
            apply sumFin_eq_zero; intro p
            simp only [ext0, dif_neg hi, mul_zero]

/-- Explicit bijection between `Fin n → Fin d` and `Fin (d ^ n)`. -/
private def tupleToFin (d : Nat) : (n : Nat) → (Fin n → Fin d) → Fin (d ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, I =>
      let a := I 0
      let r := tupleToFin d n (fun j => I j.succ)
      ⟨a.val * d ^ n + r.val, by
        have ha : a.val + 1 ≤ d := a.isLt
        have hr : r.val < d ^ n := r.isLt
        have hmul : (a.val + 1) * d ^ n ≤ d * d ^ n := Nat.mul_le_mul_right _ ha
        have hpow : d ^ (n + 1) = d ^ n * d := Nat.pow_succ d n
        rw [Nat.add_mul, Nat.one_mul] at hmul
        rw [hpow, Nat.mul_comm (d ^ n) d]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (a.val * d ^ n)) hmul⟩

private def finToTuple (d : Nat) : (n : Nat) → Fin (d ^ n) → (Fin n → Fin d)
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, x =>
      have hd : 0 < d := by
        apply Classical.byContradiction; intro h0
        have hd0 : d = 0 := by omega
        have h0pow : d ^ (n + 1) = 0 := by rw [hd0]; exact Nat.zero_pow (Nat.succ_pos n)
        have hlt := x.isLt
        omega
      have hdn : 0 < d ^ n := Nat.pow_pos hd
      let q : Fin d := ⟨x.val / d ^ n, by
        have hlt : x.val < d ^ n * d := by rw [← Nat.pow_succ]; exact x.isLt
        exact Nat.div_lt_of_lt_mul hlt⟩
      let r : Fin (d ^ n) := ⟨x.val % d ^ n, Nat.mod_lt _ hdn⟩
      tupleCons q (finToTuple d n r)

private theorem finToTuple_tupleToFin (d : Nat) :
    ∀ (n : Nat) (I : Fin n → Fin d), finToTuple d n (tupleToFin d n I) = I
  | 0, I => by funext i; exact Fin.elim0 i
  | n + 1, I => by
      have hd : 0 < d := Nat.pos_of_ne_zero (fun hd0 => by
        have := (I 0).isLt; omega)
      have hdn : 0 < d ^ n := Nat.pow_pos hd
      simp only [finToTuple, tupleToFin]
      have hr : (tupleToFin d n (fun j => I j.succ)).val < d ^ n := (tupleToFin d n _).isLt
      have hdiv : ((I 0).val * d ^ n + (tupleToFin d n (fun j => I j.succ)).val) / d ^ n = (I 0).val := by
        rw [Nat.mul_comm (I 0).val (d ^ n), Nat.mul_add_div hdn, Nat.div_eq_of_lt hr, Nat.add_zero]
      have hmod : ((I 0).val * d ^ n + (tupleToFin d n (fun j => I j.succ)).val) % d ^ n =
          (tupleToFin d n (fun j => I j.succ)).val := by
        rw [Nat.mul_comm (I 0).val (d ^ n), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp only [tupleCons, Fin.cases_zero]
        exact Fin.ext hdiv
      · intro j
        simp only [tupleCons, Fin.cases_succ]
        have hr' : (⟨((I 0).val * d ^ n + (tupleToFin d n (fun j => I j.succ)).val) % d ^ n,
            Nat.mod_lt _ hdn⟩ : Fin (d ^ n)) = tupleToFin d n (fun j => I j.succ) := Fin.ext hmod
        rw [hr', finToTuple_tupleToFin d n]

private theorem tupleToFin_finToTuple (d : Nat) :
    ∀ (n : Nat) (x : Fin (d ^ n)), tupleToFin d n (finToTuple d n x) = x
  | 0, x => by
      apply Fin.ext; simp only [tupleToFin]; have hlt : x.val < 1 := x.isLt; omega
  | n + 1, x => by
      have hd : 0 < d := by
        apply Classical.byContradiction; intro h0; have hd0 : d = 0 := by omega
        have h0pow : d ^ (n + 1) = 0 := by rw [hd0]; exact Nat.zero_pow (Nat.succ_pos n)
        have hlt := x.isLt; omega
      have hdn : 0 < d ^ n := Nat.pow_pos hd
      apply Fin.ext
      simp only [finToTuple, tupleToFin, tupleCons, Fin.cases_zero, Fin.cases_succ]
      have hr : (tupleToFin d n (finToTuple d n ⟨x.val % d ^ n, Nat.mod_lt _ hdn⟩)).val = x.val % d ^ n :=
        congrArg Fin.val (tupleToFin_finToTuple d n ⟨x.val % d ^ n, Nat.mod_lt _ hdn⟩)
      rw [hr, Nat.mul_comm, Nat.div_add_mod]

private theorem sumTuple_eq_sumFin {k : Type} [Field k] (d : Nat) :
    ∀ (n : Nat) (f : (Fin n → Fin d) → k),
      sumTuple d n f = sumFin (d ^ n) (fun x => f (finToTuple d n x))
  | 0, f => by
      simp only [sumTuple, Nat.pow_zero, sumFin, zero_add]
      congr 1
  | n + 1, f => by
      have hblock : ∀ (a b : Nat) (g : Fin (a * b) → k),
          sumFin (a * b) g =
          sumFin a (fun i => sumFin b (fun j => g ⟨i.val * b + j.val, by
            have hi : i.val + 1 ≤ a := i.isLt
            have hj : j.val < b := j.isLt
            have hm : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
            rw [Nat.add_mul, Nat.one_mul] at hm
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (i.val * b)) hm⟩)) := by
        intro a b
        induction a with
        | zero =>
            intro g
            have h0 : 0 * b = 0 := Nat.zero_mul b
            have hc : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (h : Fin n₁ → k),
                sumFin n₁ h = sumFin n₂ (fun i => h ⟨i.val, by omega⟩) := by
              intro n₁ n₂ heq h; subst heq; rfl
            rw [hc _ _ h0]; rfl
        | succ a' ih =>
            intro g
            have hadd_sum : ∀ (p q : Nat) (h : Fin (p + q) → k),
                sumFin (p + q) h =
                sumFin p (fun i => h ⟨i.val, by omega⟩) +
                sumFin q (fun j => h ⟨p + j.val, by omega⟩) := by
              intro p q
              induction q with
              | zero => intro h; simp [sumFin]
              | succ q' ihq =>
                  intro h
                  change sumFin (p + q') (fun i => h i.castSucc) + h (Fin.last (p + q')) = _
                  rw [ihq (fun i => h i.castSucc), add_assoc]
                  rfl
            have hmul : (a' + 1) * b = a' * b + b := Nat.succ_mul a' b
            have hcast : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (h : Fin n₁ → k),
                sumFin n₁ h = sumFin n₂ (fun i => h ⟨i.val, by omega⟩) := by
              intro n₁ n₂ heq h; subst heq; rfl
            rw [hcast _ _ hmul, hadd_sum (a' * b) b, ih]
            simp only [sumFin]
            rfl
      simp only [sumTuple]
      have h1 : ∀ a : Fin d,
          sumTuple d n (fun t => f (tupleCons a t)) =
          sumFin (d ^ n) (fun r => f (tupleCons a (finToTuple d n r))) :=
        fun a => sumTuple_eq_sumFin d n _
      simp only [h1]
      have hpow : d ^ (n + 1) = d * d ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hcast : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (h : Fin n₁ → k),
          sumFin n₁ h = sumFin n₂ (fun i => h ⟨i.val, by omega⟩) := by
        intro n₁ n₂ heq h; subst heq; rfl
      rw [hcast _ _ hpow, hblock d (d ^ n)]
      apply sumFin_congr; intro a
      apply sumFin_congr; intro r
      congr 1
      have hEq : tupleCons a (finToTuple d n r) =
          finToTuple d (n + 1) ⟨a.val * d ^ n + r.val, by
            have ha : a.val + 1 ≤ d := a.isLt
            have hr : r.val < d ^ n := r.isLt
            have hm : (a.val + 1) * d ^ n ≤ d * d ^ n := Nat.mul_le_mul_right _ ha
            rw [Nat.add_mul, Nat.one_mul] at hm
            rw [Nat.pow_succ, Nat.mul_comm (d ^ n) d]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (a.val * d ^ n)) hm⟩ := by
        have htf := finToTuple_tupleToFin d (n + 1) (tupleCons a (finToTuple d n r))
        rw [← htf]
        congr 1
        simp only [tupleToFin, tupleCons, Fin.cases_zero, Fin.cases_succ, tupleToFin_finToTuple]
      exact hEq

/-- Bijection `Fin a × Fin b ≃ Fin (a * b)` for flattening matrix indices. -/
private def pairToFin {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, by
    have hi : i.val + 1 ≤ a := i.isLt
    have hj : j.val < b := j.isLt
    have hm : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
    rw [Nat.add_mul, Nat.one_mul] at hm
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (i.val * b)) hm⟩

private def finToPair {a b : Nat} (x : Fin (a * b)) : Fin a × Fin b :=
  have hb : 0 < b := by
    apply Classical.byContradiction; intro h0; have hb0 : b = 0 := by omega
    have hab : a * b = 0 := by rw [hb0, Nat.mul_zero]
    have hlt := x.isLt; omega
  (⟨x.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ x.isLt)⟩,
   ⟨x.val % b, Nat.mod_lt _ hb⟩)

private theorem finToPair_pairToFin {a b : Nat} (i : Fin a) (j : Fin b) :
    finToPair (pairToFin i j) = (i, j) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (fun hb0 => by have := j.isLt; omega)
  simp only [finToPair, pairToFin]
  apply Prod.ext
  · apply Fin.ext; simp only []
    rw [Nat.mul_comm i.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · apply Fin.ext; simp only []
    rw [Nat.mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem pairToFin_finToPair {a b : Nat} (x : Fin (a * b)) :
    pairToFin (finToPair x).1 (finToPair x).2 = x := by
  simp only [pairToFin, finToPair]
  apply Fin.ext; simp only []
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem sumFin_mul_eq {k : Type} [Field k] :
    ∀ (a b : Nat) (f : Fin (a * b) → k),
      sumFin (a * b) f = sumFin a (fun i => sumFin b (fun j => f (pairToFin i j)))
  | 0, b, f => by
      have h0 : 0 * b = 0 := Nat.zero_mul b
      have hc : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (h : Fin n₁ → k),
          sumFin n₁ h = sumFin n₂ (fun i => h ⟨i.val, by omega⟩) := by
        intro n₁ n₂ heq h; subst heq; rfl
      rw [hc _ _ h0]; rfl
  | a + 1, b, f => by
      have hadd_sum : ∀ (p q : Nat) (h : Fin (p + q) → k),
          sumFin (p + q) h =
          sumFin p (fun i => h ⟨i.val, by omega⟩) +
          sumFin q (fun j => h ⟨p + j.val, by omega⟩) := by
        intro p q
        induction q with
        | zero => intro h; simp [sumFin]
        | succ q' ihq =>
            intro h
            change sumFin (p + q') (fun i => h i.castSucc) + h (Fin.last (p + q')) = _
            rw [ihq (fun i => h i.castSucc), add_assoc]; rfl
      have hmul : (a + 1) * b = a * b + b := Nat.succ_mul a b
      have hcast : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (h : Fin n₁ → k),
          sumFin n₁ h = sumFin n₂ (fun i => h ⟨i.val, by omega⟩) := by
        intro n₁ n₂ heq h; subst heq; rfl
      rw [hcast _ _ hmul, hadd_sum (a * b) b, sumFin_mul_eq a b]
      simp only [sumFin, pairToFin]
      rfl

/-- Every centralizer algebra `E_n(Y)` admits a finite basis `b : Fin r → E_n(Y)` and
dual matrices `c : Fin r → MatT k d n` such that every `f ∈ E_n(Y)` expands as
`f = ∑_p ⟨f, c_p⟩ • b_p`. -/
private theorem cent_dual_basis {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (n : Nat) :
    ∃ (r : Nat) (b : Fin r → CentralizerElem Y n) (c : Fin r → MatT k d n),
      ∀ (f : CentralizerElem Y n) (I J : Fin n → Fin d),
        f.mat I J = sumFin r (fun p =>
          sumTuple d n (fun P => sumTuple d n (fun Q => f.mat P Q * c p P Q)) * (b p).mat I J) := by
  let M : Nat := d ^ n
  let toFlat : MatT k d n → (Fin (M * M) → k) := fun A x =>
    let pq := finToPair x
    A (finToTuple d n pq.1) (finToTuple d n pq.2)
  let ofFlat : (Fin (M * M) → k) → MatT k d n := fun v I J =>
    v (pairToFin (tupleToFin d n I) (tupleToFin d n J))
  have hof_to : ∀ A, ofFlat (toFlat A) = A := by
    intro A; funext I J
    simp only [ofFlat, toFlat, finToPair_pairToFin, finToTuple_tupleToFin]
  have hto_of : ∀ v, toFlat (ofFlat v) = v := by
    intro v; funext x
    simp only [toFlat, ofFlat, tupleToFin_finToTuple, pairToFin_finToPair]
  let U : (Fin (M * M) → k) → Prop := fun v =>
    ∃ f : CentralizerElem Y n, toFlat f.mat = v
  have h0 : U (fun _ => 0) := by
    refine ⟨CentralizerElem.mk (fun _ _ => 0) (fun w => by
      funext I J; simp only [matMul]
      rw [sumTuple_eq_zero d n _ (fun _ => zero_mul _),
          sumTuple_eq_zero d n _ (fun _ => mul_zero _)]), ?_⟩
    funext x; rfl
  have hadd : ∀ u v, U u → U v → U (fun i => u i + v i) := by
    rintro u v ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨centAdd f g, ?_⟩; funext x; rfl
  have hsmul : ∀ a u, U u → U (fun i => a * u i) := by
    rintro a u ⟨f, rfl⟩
    refine ⟨centSmul a f, ?_⟩; funext x; rfl
  obtain ⟨r, b', c', hb', _, hexp'⟩ := subspace_dual_basis (M * M) U h0 hadd hsmul
  let b : Fin r → CentralizerElem Y n := fun p => Classical.choose (hb' p)
  have hb_eq : ∀ p, toFlat (b p).mat = b' p := fun p => Classical.choose_spec (hb' p)
  let c : Fin r → MatT k d n := fun p => ofFlat (c' p)
  refine ⟨r, b, c, ?_⟩
  intro f I J
  have hfU : U (toFlat f.mat) := ⟨f, rfl⟩
  have hstep := hexp' (toFlat f.mat) hfU (pairToFin (tupleToFin d n I) (tupleToFin d n J))
  have hL : toFlat f.mat (pairToFin (tupleToFin d n I) (tupleToFin d n J)) = f.mat I J := by
    simpa [ofFlat] using congrFun (congrFun (hof_to f.mat) I) J
  rw [hL] at hstep
  rw [hstep]
  apply sumFin_congr; intro p
  have hb_at : b' p (pairToFin (tupleToFin d n I) (tupleToFin d n J)) = (b p).mat I J := by
    rw [← hb_eq p]
    simpa [ofFlat] using congrFun (congrFun (hof_to (b p).mat) I) J
  rw [hb_at]
  congr 1
  rw [sumFin_mul_eq M M]
  rw [sumTuple_eq_sumFin d n]
  apply sumFin_congr; intro x
  rw [sumTuple_eq_sumFin d n]
  apply sumFin_congr; intro y
  simp only [toFlat, c, ofFlat, finToPair_pairToFin, tupleToFin_finToTuple]

/-! ## Section 6: Part 2 — Equivalence of Right `C_n`-Comodules and Left `E_n(Y)`-Modules -/

private theorem part2_comod_mod (k : Type) [Field k] (d : Nat) (Y : YBOperator k d) (n : Nat) :
    (∀ (M : RightComod Y n),
      ∃ (M' : CentMod Y n) (h : M.space = M'.space),
        ∀ (f : CentralizerElem Y n) (m : M.space.carrier),
          M'.act f (h ▸ m) =
          h ▸ sumTupleVec M.space d n (fun I => sumTupleVec M.space d n (fun J =>
            M.space.smul (f.mat I J) (M.coact m I J)))) ∧
    (∀ (M : CentMod Y n),
      ∃ (C : RightComod Y n) (h : M.space = C.space),
        ∀ (f : CentralizerElem Y n) (m : M.space.carrier),
          sumTupleVec C.space d n (fun I => sumTupleVec C.space d n (fun J =>
            C.space.smul (f.mat I J) (C.coact (h ▸ m) I J))) =
          h ▸ M.act f m) := by
  constructor
  · intro M
    let M' : CentMod Y n := {
      space := M.space
      act := fun f m => sumTupleVec M.space d n (fun I => sumTupleVec M.space d n (fun J =>
        M.space.smul (f.mat I J) (M.coact m I J)))
      act_add_vec := fun f x y => by
        have h1 : ∀ I, sumTupleVec M.space d n (fun J => M.space.smul (f.mat I J) (M.coact (M.space.add x y) I J)) =
            M.space.add
              (sumTupleVec M.space d n (fun J => M.space.smul (f.mat I J) (M.coact x I J)))
              (sumTupleVec M.space d n (fun J => M.space.smul (f.mat I J) (M.coact y I J))) := by
          intro I
          have : (fun J => M.space.smul (f.mat I J) (M.coact (M.space.add x y) I J)) =
              (fun J => M.space.add (M.space.smul (f.mat I J) (M.coact x I J))
                                    (M.space.smul (f.mat I J) (M.coact y I J))) := by
            funext J; rw [M.coact_add, M.space.smul_add]
          rw [this, sumTupleVec_add]
        simp only [h1, sumTupleVec_add]
      act_smul_vec := fun f a x => by
        have h1 : ∀ I, sumTupleVec M.space d n (fun J => M.space.smul (f.mat I J) (M.coact (M.space.smul a x) I J)) =
            M.space.smul a (sumTupleVec M.space d n (fun J => M.space.smul (f.mat I J) (M.coact x I J))) := by
          intro I
          have : (fun J => M.space.smul (f.mat I J) (M.coact (M.space.smul a x) I J)) =
              (fun J => M.space.smul a (M.space.smul (f.mat I J) (M.coact x I J))) := by
            funext J; rw [M.coact_smul, ← M.space.mul_smul, mul_comm (f.mat I J) a, M.space.mul_smul]
          rw [this, sumTupleVec_smul]
        simp only [h1, sumTupleVec_smul]
      act_add_elem := fun f g x => by
        simp only [centAdd]
        have h1 : ∀ I, sumTupleVec M.space d n (fun J => M.space.smul (f.mat I J + g.mat I J) (M.coact x I J)) =
            M.space.add
              (sumTupleVec M.space d n (fun J => M.space.smul (f.mat I J) (M.coact x I J)))
              (sumTupleVec M.space d n (fun J => M.space.smul (g.mat I J) (M.coact x I J))) := by
          intro I
          have : (fun J => M.space.smul (f.mat I J + g.mat I J) (M.coact x I J)) =
              (fun J => M.space.add (M.space.smul (f.mat I J) (M.coact x I J))
                                    (M.space.smul (g.mat I J) (M.coact x I J))) := by
            funext J; exact M.space.add_smul _ _ _
          rw [this, sumTupleVec_add]
        simp only [h1, sumTupleVec_add]
      act_smul_elem := fun a f x => by
        simp only [centSmul]
        have h1 : ∀ I, sumTupleVec M.space d n (fun J => M.space.smul (a * f.mat I J) (M.coact x I J)) =
            M.space.smul a (sumTupleVec M.space d n (fun J => M.space.smul (f.mat I J) (M.coact x I J))) := by
          intro I
          have : (fun J => M.space.smul (a * f.mat I J) (M.coact x I J)) =
              (fun J => M.space.smul a (M.space.smul (f.mat I J) (M.coact x I J))) := by
            funext J; exact M.space.mul_smul _ _ _
          rw [this, sumTupleVec_smul]
        simp only [h1, sumTupleVec_smul]
      act_one := fun x => by
        simp only [centOne, matId]
        have h1 : ∀ I, sumTupleVec M.space d n (fun J => M.space.smul (kronecker I J) (M.coact x I J)) =
            M.coact x I I := fun I => sumTupleVec_kron M.space d n I (fun J => M.coact x I J)
        simp only [h1]
        exact M.counit x
      act_mul := fun f g x => by
        rw [← M.coassoc f g x]
        apply sumTupleVec_congr; intro I
        apply sumTupleVec_congr; intro J
        congr 1
        let T : LinMap M.space M.space := {
          toFun := fun y => M.coact y I J
          map_add := fun a b => M.coact_add a b I J
          map_smul := fun a b => M.coact_smul a b I J
        }
        change _ = T.toFun _
        rw [sumTupleVec_map T d n]
        apply sumTupleVec_congr; intro P
        rw [sumTupleVec_map T d n]
        apply sumTupleVec_congr; intro Q
        exact (T.map_smul (g.mat P Q) (M.coact x P Q)).symm
    }
    exact ⟨M', rfl, fun _ _ => rfl⟩
  · intro M
    obtain ⟨r, b, c, hexp⟩ := cent_dual_basis Y n
    have hact_sumFin : ∀ (s : Nat) (coeffs : Fin s → k) (elems : Fin s → CentralizerElem Y n) (m : M.space.carrier),
        sumFinVec M.space s (fun p => M.space.smul (coeffs p) (M.act (elems p) m)) =
        M.act (⟨fun I J => sumFin s (fun p => coeffs p * (elems p).mat I J),
          fun w => by
            funext I J
            simp only [matMul]
            have hL : (fun K => sumFin s (fun p => coeffs p * (elems p).mat I K) * ybWordMat Y n w K J) =
                (fun K => sumFin s (fun p => coeffs p * ((elems p).mat I K * ybWordMat Y n w K J))) := by
              funext K; rw [← sumFin_smul_right]; apply sumFin_congr; intro p; rw [mul_assoc]
            have hR : (fun K => ybWordMat Y n w I K * sumFin s (fun p => coeffs p * (elems p).mat K J)) =
                (fun K => sumFin s (fun p => coeffs p * (ybWordMat Y n w I K * (elems p).mat K J))) := by
              funext K; rw [← sumFin_smul_left]; apply sumFin_congr; intro p
              rw [← mul_assoc, mul_comm (ybWordMat Y n w I K) (coeffs p), mul_assoc]
            rw [hL, hR, ← sumFin_sumTuple_swap, ← sumFin_sumTuple_swap]
            apply sumFin_congr; intro p
            rw [sumTuple_smul_left, sumTuple_smul_left]
            congr 1
            exact congrFun (congrFun ((elems p).comm w) I) J⟩) m := by
      intro s
      induction s with
      | zero =>
          intro _ _ m
          simp only [sumFinVec]
          have h0 : M.act (centSmul 0 centOne) m = M.space.zero := by
            rw [M.act_smul_elem, vec_zero_smul]
          rw [← h0]; congr 1; simp only [centSmul]; congr 1; funext I J; simp [sumFin]
      | succ s' ih =>
          intro coeffs elems m
          simp only [sumFinVec]
          rw [ih (fun p => coeffs p.castSucc) (fun p => elems p.castSucc) m]
          rw [← M.act_smul_elem, ← M.act_add_elem]
          congr 1
    have hpair_act : ∀ (f : CentralizerElem Y n) (m : M.space.carrier),
        sumTupleVec M.space d n (fun I => sumTupleVec M.space d n (fun J =>
          M.space.smul (f.mat I J)
            (sumFinVec M.space r (fun p => M.space.smul (c p I J) (M.act (b p) m))))) =
        M.act f m := by
      intro f m
      have h1 : ∀ I J,
          M.space.smul (f.mat I J)
            (sumFinVec M.space r (fun p => M.space.smul (c p I J) (M.act (b p) m))) =
          sumFinVec M.space r (fun p => M.space.smul (f.mat I J * c p I J) (M.act (b p) m)) := by
        intro I J
        rw [← sumFinVec_smul]
        apply sumFinVec_congr; intro p
        rw [M.space.mul_smul]
      simp only [h1]
      have h2 : ∀ I,
          sumTupleVec M.space d n (fun J =>
            sumFinVec M.space r (fun p => M.space.smul (f.mat I J * c p I J) (M.act (b p) m))) =
          sumFinVec M.space r (fun p =>
            M.space.smul (sumTuple d n (fun J => f.mat I J * c p I J)) (M.act (b p) m)) := by
        intro I
        rw [← sumFinVec_sumTupleVec_swap]
        apply sumFinVec_congr; intro p
        exact sumTupleVec_smul_sum M.space d n _ _
      simp only [h2]
      rw [← sumFinVec_sumTupleVec_swap]
      have h3 : ∀ p : Fin r,
          sumTupleVec M.space d n (fun I =>
            M.space.smul (sumTuple d n (fun J => f.mat I J * c p I J)) (M.act (b p) m)) =
          M.space.smul (sumTuple d n (fun I => sumTuple d n (fun J => f.mat I J * c p I J)))
            (M.act (b p) m) :=
        fun p => sumTupleVec_smul_sum M.space d n _ _
      simp only [h3]
      rw [hact_sumFin]
      congr 1
      cases f with
      | mk mat hcomm =>
          congr 1; funext I J
          exact (hexp ⟨mat, hcomm⟩ I J).symm
    let C : RightComod Y n := {
      space := M.space
      coact := fun m I J => sumFinVec M.space r (fun p => M.space.smul (c p I J) (M.act (b p) m))
      coact_add := fun m₁ m₂ I J => by
        have : (fun p => M.space.smul (c p I J) (M.act (b p) (M.space.add m₁ m₂))) =
            (fun p => M.space.add (M.space.smul (c p I J) (M.act (b p) m₁))
                                  (M.space.smul (c p I J) (M.act (b p) m₂))) := by
          funext p; rw [M.act_add_vec, M.space.smul_add]
        rw [this, sumFinVec_add]
      coact_smul := fun a m I J => by
        have : (fun p => M.space.smul (c p I J) (M.act (b p) (M.space.smul a m))) =
            (fun p => M.space.smul a (M.space.smul (c p I J) (M.act (b p) m))) := by
          funext p; rw [M.act_smul_vec, ← M.space.mul_smul, mul_comm (c p I J) a, M.space.mul_smul]
        rw [this, sumFinVec_smul]
      counit := fun m => by
        have h1 := hpair_act centOne m
        rw [M.act_one] at h1
        calc sumTupleVec M.space d n (fun I =>
              sumFinVec M.space r (fun p => M.space.smul (c p I I) (M.act (b p) m)))
            = sumTupleVec M.space d n (fun I => sumTupleVec M.space d n (fun J =>
                M.space.smul (centOne.mat I J)
                  (sumFinVec M.space r (fun p => M.space.smul (c p I J) (M.act (b p) m))))) := by
              apply sumTupleVec_congr; intro I
              exact (sumTupleVec_kron M.space d n I (fun J =>
                sumFinVec M.space r (fun p => M.space.smul (c p I J) (M.act (b p) m)))).symm
          _ = m := h1
      coassoc := fun f g m => by
        rw [hpair_act (centMul f g) m, M.act_mul, ← hpair_act f (M.act g m)]
        apply sumTupleVec_congr; intro I
        apply sumTupleVec_congr; intro J
        congr 1
        rw [← hpair_act g m]
        let T : LinMap M.space M.space := {
          toFun := fun y => sumFinVec M.space r (fun p => M.space.smul (c p I J) (M.act (b p) y))
          map_add := fun x y => by
            have : (fun p => M.space.smul (c p I J) (M.act (b p) (M.space.add x y))) =
                (fun p => M.space.add (M.space.smul (c p I J) (M.act (b p) x))
                                      (M.space.smul (c p I J) (M.act (b p) y))) := by
              funext p; rw [M.act_add_vec, M.space.smul_add]
            rw [this, sumFinVec_add]
          map_smul := fun a x => by
            have : (fun p => M.space.smul (c p I J) (M.act (b p) (M.space.smul a x))) =
                (fun p => M.space.smul a (M.space.smul (c p I J) (M.act (b p) x))) := by
              funext p; rw [M.act_smul_vec, ← M.space.mul_smul, mul_comm (c p I J) a, M.space.mul_smul]
            rw [this, sumFinVec_smul]
        }
        change _ = T.toFun _
        rw [sumTupleVec_map T d n]
        apply sumTupleVec_congr; intro P
        rw [sumTupleVec_map T d n]
        apply sumTupleVec_congr; intro Q
        exact (T.map_smul (g.mat P Q) _).symm
    }
    exact ⟨C, rfl, fun f m => hpair_act f m⟩

/-! ## Section 7: Part 3 — General Purely Categorical Reconstruction via Subquotients -/

private def centZeroElem {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (n : Nat) :
    CentralizerElem Y n where
  mat := fun _ _ => 0
  comm := fun w => by
    funext I J; simp only [matMul]
    rw [sumTuple_eq_zero d n _ (fun _ => zero_mul _),
        sumTuple_eq_zero d n _ (fun _ => mul_zero _)]

private def centNegElem {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (f : CentralizerElem Y n) : CentralizerElem Y n :=
  centSmul (-1) f

private theorem cent_eq {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    {f g : CentralizerElem Y n} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

private theorem cent_mul_assoc {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (f g h : CentralizerElem Y n) :
    centMul (centMul f g) h = centMul f (centMul g h) :=
  cent_eq (matMul_assoc f.mat g.mat h.mat)

private theorem cent_one_mul {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (f : CentralizerElem Y n) : centMul centOne f = f :=
  cent_eq (matMul_id_left f.mat)

private theorem cent_mul_add {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (f g h : CentralizerElem Y n) :
    centMul f (centAdd g h) = centAdd (centMul f g) (centMul f h) := by
  apply cent_eq; funext I J; simp only [centMul, centAdd, matMul]
  have : (fun K => f.mat I K * (g.mat K J + h.mat K J)) =
      (fun K => f.mat I K * g.mat K J + f.mat I K * h.mat K J) := by funext K; exact mul_add _ _ _
  rw [this, sumTuple_add]

private theorem cent_add_mul {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (f g h : CentralizerElem Y n) :
    centMul (centAdd f g) h = centAdd (centMul f h) (centMul g h) := by
  apply cent_eq; funext I J; simp only [centMul, centAdd, matMul]
  have : (fun K => (f.mat I K + g.mat I K) * h.mat K J) =
      (fun K => f.mat I K * h.mat K J + g.mat I K * h.mat K J) := by funext K; exact add_mul _ _ _
  rw [this, sumTuple_add]

private theorem cent_mul_smul {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (f : CentralizerElem Y n) (a : k) (g : CentralizerElem Y n) :
    centMul f (centSmul a g) = centSmul a (centMul f g) := by
  apply cent_eq; funext I J; simp only [centMul, centSmul, matMul]
  have : (fun K => f.mat I K * (a * g.mat K J)) = (fun K => a * (f.mat I K * g.mat K J)) := by
    funext K; rw [← mul_assoc, mul_comm (f.mat I K) a, mul_assoc]
  rw [this, sumTuple_smul_left]

private theorem cent_smul_mul {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (a : k) (f g : CentralizerElem Y n) :
    centMul (centSmul a f) g = centSmul a (centMul f g) := by
  apply cent_eq; funext I J; simp only [centMul, centSmul, matMul]
  have : (fun K => a * f.mat I K * g.mat K J) = (fun K => a * (f.mat I K * g.mat K J)) := by
    funext K; exact mul_assoc _ _ _
  rw [this, sumTuple_smul_left]

private def freeCentMod {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (n s : Nat) :
    CentMod Y n where
  space := {
    carrier := Fin s → CentralizerElem Y n
    zero := fun _ => centZeroElem Y n
    add := fun x y i => centAdd (x i) (y i)
    neg := fun x i => centNegElem (x i)
    smul := fun a x i => centSmul a (x i)
    add_assoc := fun x y z => by
      funext i; apply cent_eq; funext I J; exact add_assoc _ _ _
    zero_add := fun x => by
      funext i; apply cent_eq; funext I J; exact zero_add _
    add_comm := fun x y => by
      funext i; apply cent_eq; funext I J; exact add_comm _ _
    add_neg_cancel := fun x => by
      funext i; apply cent_eq; funext I J
      simp only [centAdd, centNegElem, centSmul, centZeroElem, neg_mul, one_mul, add_neg_cancel]
    one_smul := fun x => by
      funext i; apply cent_eq; funext I J; exact one_mul _
    mul_smul := fun a b x => by
      funext i; apply cent_eq; funext I J; exact mul_assoc _ _ _
    smul_add := fun a x y => by
      funext i; apply cent_eq; funext I J; exact mul_add _ _ _
    add_smul := fun a b x => by
      funext i; apply cent_eq; funext I J; exact add_mul _ _ _
  }
  act := fun f g i => centMul f (g i)
  act_add_vec := fun f x y => by funext i; exact cent_mul_add f (x i) (y i)
  act_smul_vec := fun f a x => by funext i; exact cent_mul_smul f a (x i)
  act_add_elem := fun f g x => by funext i; exact cent_add_mul f g (x i)
  act_smul_elem := fun a f x => by funext i; exact cent_smul_mul a f (x i)
  act_one := fun x => by funext i; exact cent_one_mul (x i)
  act_mul := fun f g x => by funext i; exact cent_mul_assoc f g (x i)

private theorem freeCentMod_isFiniteDim {k : Type} [Field k] {d : Nat}
    (Y : YBOperator k d) (n s : Nat) :
    IsFiniteDim (freeCentMod Y n s).space := by
  let M : Nat := d ^ n
  let toFlat : MatT k d n → (Fin (M * M) → k) := fun A x =>
    let pq := finToPair x
    A (finToTuple d n pq.1) (finToTuple d n pq.2)
  let ofFlat : (Fin (M * M) → k) → MatT k d n := fun v I J =>
    v (pairToFin (tupleToFin d n I) (tupleToFin d n J))
  have hof_to : ∀ A, ofFlat (toFlat A) = A := by
    intro A; funext I J; simp only [ofFlat, toFlat, finToPair_pairToFin, finToTuple_tupleToFin]
  let U : (Fin (M * M) → k) → Prop := fun v => ∃ f : CentralizerElem Y n, toFlat f.mat = v
  have h0 : U (fun _ => 0) := ⟨centZeroElem Y n, by funext x; rfl⟩
  have hadd : ∀ u v, U u → U v → U (fun i => u i + v i) := by
    rintro u v ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨centAdd f g, by funext x; rfl⟩
  have hsmul : ∀ a u, U u → U (fun i => a * u i) := by
    rintro a u ⟨f, rfl⟩; exact ⟨centSmul a f, by funext x; rfl⟩
  obtain ⟨r, b', c', hb', hdual', hexp'⟩ := subspace_dual_basis (M * M) U h0 hadd hsmul
  let b : Fin r → CentralizerElem Y n := fun p => Classical.choose (hb' p)
  have hb_eq : ∀ p, toFlat (b p).mat = b' p := fun p => Classical.choose_spec (hb' p)
  let basis : Fin (s * r) → (Fin s → CentralizerElem Y n) := fun idx j =>
    let sp := finToPair idx
    if j = sp.1 then b sp.2 else centZeroElem Y n
  let coords : (Fin s → CentralizerElem Y n) → Fin (s * r) → k := fun g idx =>
    let sp := finToPair idx
    sumFin (M * M) (fun x => toFlat (g sp.1).mat x * c' sp.2 x)
  refine ⟨s * r, basis, coords, ?_, ?_⟩
  · intro g
    rw [foldl_vec_eq_sumFinVec]
    funext j; apply cent_eq; funext I J
    have hpt : ∀ (t : Nat) (h : Fin t → (Fin s → CentralizerElem Y n)),
        (sumFinVec (freeCentMod Y n s).space t h j).mat I J = sumFin t (fun i => (h i j).mat I J) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t' iht => intro h; simp only [sumFinVec, sumFin, freeCentMod, centAdd]; exact congrArg (· + _) (iht _)
    have hpt0 := hpt (s * r) (fun i => (freeCentMod Y n s).space.smul (coords g i) (basis i))
    rw [hpt0, sumFin_mul_eq s r]
    have h1 : ∀ i : Fin s,
        sumFin r (fun p =>
          ((freeCentMod Y n s).space.smul (coords g (pairToFin i p)) (basis (pairToFin i p)) j).mat I J) =
        if j = i then (g j).mat I J else 0 := by
      intro i
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl]
        have hstep := hexp' (toFlat (g j).mat) ⟨g j, rfl⟩ (pairToFin (tupleToFin d n I) (tupleToFin d n J))
        have hL : toFlat (g j).mat (pairToFin (tupleToFin d n I) (tupleToFin d n J)) = (g j).mat I J := by
          simpa [ofFlat] using congrFun (congrFun (hof_to (g j).mat) I) J
        rw [hL] at hstep; rw [hstep]
        apply sumFin_congr; intro p
        simp only [freeCentMod, centSmul, coords, basis, finToPair_pairToFin]
        congr 1
        rw [← hb_eq p]
        simpa [ofFlat] using (congrFun (congrFun (hof_to (b p).mat) I) J).symm
      · rw [if_neg hji]
        apply sumFin_eq_zero; intro p
        simp only [freeCentMod, centSmul, basis, finToPair_pairToFin, if_neg hji, centZeroElem, mul_zero]
    simp only [h1, sumFin_ite_eq]
  · intro a idx
    rw [foldl_vec_eq_sumFinVec]
    let sp := finToPair idx
    simp only [coords]
    have hpt : ∀ (t : Nat) (h : Fin t → (Fin s → CentralizerElem Y n)) (x : Fin (M * M)),
        toFlat (sumFinVec (freeCentMod Y n s).space t h sp.1).mat x =
        sumFin t (fun i => toFlat (h i sp.1).mat x) := by
      intro t
      induction t with
      | zero => intro _ _; rfl
      | succ t' iht => intro h x; simp only [sumFinVec, sumFin, freeCentMod, centAdd, toFlat]; exact congrArg (· + _) (iht _ x)
    have hrew : (fun x => toFlat (sumFinVec (freeCentMod Y n s).space (s * r)
        (fun j => (freeCentMod Y n s).space.smul (a j) (basis j)) sp.1).mat x * c' sp.2 x) =
      (fun x => sumFin (s * r) (fun j => a j * (toFlat (basis j sp.1).mat x * c' sp.2 x))) := by
      funext x
      have hpt0 := hpt (s * r) (fun j => (freeCentMod Y n s).space.smul (a j) (basis j)) x
      rw [hpt0, ← sumFin_smul_right]
      apply sumFin_congr; intro j
      simp only [freeCentMod, centSmul, toFlat, mul_assoc]
    rw [hrew, sumFin_swap (M * M) (s * r), sumFin_mul_eq s r]
    have h1 : ∀ i : Fin s,
        sumFin r (fun p => sumFin (M * M) (fun x =>
          a (pairToFin i p) * (toFlat (basis (pairToFin i p) sp.1).mat x * c' sp.2 x))) =
        if sp.1 = i then a (pairToFin sp.1 sp.2) else 0 := by
      intro i
      by_cases hi : sp.1 = i
      · subst hi; rw [if_pos rfl]
        have h2 : ∀ p : Fin r,
            sumFin (M * M) (fun x =>
              a (pairToFin sp.1 p) * (toFlat (basis (pairToFin sp.1 p) sp.1).mat x * c' sp.2 x)) =
            a (pairToFin sp.1 p) * kronecker p sp.2 := by
          intro p
          rw [sumFin_smul_left]
          congr 1
          simp only [basis, finToPair_pairToFin, ite_true, hb_eq]
          exact hdual' p sp.2
        simp only [h2, sumFin_kron_right]
      · rw [if_neg hi]
        apply sumFin_eq_zero; intro p
        apply sumFin_eq_zero; intro x
        simp only [basis, finToPair_pairToFin, if_neg hi, toFlat, centZeroElem, zero_mul, mul_zero]
    simp only [h1, sumFin_ite_eq]
    congr 1
    exact pairToFin_finToPair idx

private theorem tautMod_isFiniteDim {k : Type} [Field k] {d : Nat}
    (Y : YBOperator k d) (n : Nat) :
    IsFiniteDim (tautMod Y n).space := by
  let M : Nat := d ^ n
  let basis : Fin M → ((Fin n → Fin d) → k) := fun x I => kronecker I (finToTuple d n x)
  let coords : ((Fin n → Fin d) → k) → Fin M → k := fun v x => v (finToTuple d n x)
  refine ⟨M, basis, coords, ?_, ?_⟩
  · intro v
    rw [foldl_vec_eq_sumFinVec]
    funext I
    have hpt : ∀ (t : Nat) (h : Fin t → ((Fin n → Fin d) → k)),
        sumFinVec (tautMod Y n).space t h I = sumFin t (fun i => h i I) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t' iht => intro h; simp only [sumFinVec, sumFin, tautMod]; exact congrArg (· + _) (iht _)
    have hpt0 := hpt M (fun x => (tautMod Y n).space.smul (coords v x) (basis x))
    rw [hpt0]
    have hrew : (fun x : Fin M => coords v x * basis x I) =
        (fun x : Fin M => if tupleToFin d n I = x then v (finToTuple d n x) else 0) := by
      funext x
      simp only [coords, basis, kronecker]
      have hiff : (I = finToTuple d n x) ↔ (tupleToFin d n I = x) := by
        constructor
        · intro h; subst h; exact tupleToFin_finToTuple d n x
        · intro h; subst h; exact (finToTuple_tupleToFin d n I).symm
      by_cases hx : tupleToFin d n I = x
      · rw [if_pos (hiff.mpr hx), if_pos hx, mul_one]
      · rw [if_neg (fun h => hx (hiff.mp h)), if_neg hx, mul_zero]
    simp only [tautMod]
    rw [hrew, sumFin_ite_eq, finToTuple_tupleToFin]
  · intro c x
    rw [foldl_vec_eq_sumFinVec]
    simp only [coords]
    have hpt : ∀ (t : Nat) (h : Fin t → ((Fin n → Fin d) → k)) (I : Fin n → Fin d),
        sumFinVec (tautMod Y n).space t h I = sumFin t (fun i => h i I) := by
      intro t
      induction t with
      | zero => intro _ _; rfl
      | succ t' iht => intro h I; simp only [sumFinVec, sumFin, tautMod]; exact congrArg (· + _) (iht _ I)
    have hpt0 := hpt M (fun y => (tautMod Y n).space.smul (c y) (basis y)) (finToTuple d n x)
    rw [hpt0]
    have hrew : (fun y : Fin M => c y * basis y (finToTuple d n x)) =
        (fun y : Fin M => if x = y then c y else 0) := by
      funext y
      simp only [basis, kronecker]
      have hiff : (finToTuple d n x = finToTuple d n y) ↔ (x = y) := by
        constructor
        · intro h; have := congrArg (tupleToFin d n) h
          simpa [tupleToFin_finToTuple] using this
        · intro h; subst h; rfl
      by_cases hy : x = y
      · rw [if_pos (hiff.mpr hy), if_pos hy, mul_one]
      · rw [if_neg (fun h => hy (hiff.mp h)), if_neg hy, mul_zero]
    simp only [tautMod]
    rw [hrew, sumFin_ite_eq]

private theorem directSumMod_isFiniteDim {k : Type} [Field k] {d : Nat} {Y : YBOperator k d} {n : Nat}
    (M : CentMod Y n) (hM : IsFiniteDim M.space) (r : Nat) :
    IsFiniteDim (directSumMod M r).space := by
  obtain ⟨m, basis, coords, hexp, hcoord⟩ := hM
  let basis' : Fin (r * m) → (Fin r → M.space.carrier) := fun idx i =>
    let ip := finToPair idx
    if i = ip.1 then basis ip.2 else M.space.zero
  let coords' : (Fin r → M.space.carrier) → Fin (r * m) → k := fun v idx =>
    let ip := finToPair idx
    coords (v ip.1) ip.2
  refine ⟨r * m, basis', coords', ?_, ?_⟩
  · intro v
    rw [foldl_vec_eq_sumFinVec]
    funext i
    have hpt : ∀ (t : Nat) (h : Fin t → (Fin r → M.space.carrier)),
        sumFinVec (directSumMod M r).space t h i = sumFinVec M.space t (fun j => h j i) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t' iht => intro h; simp only [sumFinVec, directSumMod]; exact congrArg (M.space.add · _) (iht _)
    have hpt0 := hpt (r * m) (fun j => (directSumMod M r).space.smul (coords' v j) (basis' j))
    rw [hpt0]
    have hmul_vec : ∀ (a b : Nat) (h : Fin (a * b) → M.space.carrier),
        sumFinVec M.space (a * b) h =
        sumFinVec M.space a (fun p => sumFinVec M.space b (fun q => h (pairToFin p q))) := by
      intro a b
      have hcast : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (g : Fin n₁ → M.space.carrier),
          sumFinVec M.space n₁ g = sumFinVec M.space n₂ (fun j => g ⟨j.val, by omega⟩) := by
        intro n₁ n₂ heq g; subst heq; rfl
      induction a with
      | zero => intro h; rw [hcast (0 * b) 0 (Nat.zero_mul b)]; rfl
      | succ a' ih =>
          intro h
          have hadd_v : ∀ (p q : Nat) (g : Fin (p + q) → M.space.carrier),
              sumFinVec M.space (p + q) g =
              M.space.add (sumFinVec M.space p (fun j => g ⟨j.val, by omega⟩))
                          (sumFinVec M.space q (fun j => g ⟨p + j.val, by omega⟩)) := by
            intro p q
            induction q with
            | zero => intro g; simp only [sumFinVec]; rw [M.space.add_comm _ M.space.zero, M.space.zero_add]; rfl
            | succ q' ihq =>
                intro g
                change M.space.add (sumFinVec M.space (p + q') (fun j => g j.castSucc)) (g (Fin.last (p + q'))) = _
                rw [ihq (fun j => g j.castSucc), M.space.add_assoc]; rfl
          have hmul : (a' + 1) * b = a' * b + b := Nat.succ_mul a' b
          rw [hcast _ _ hmul, hadd_v (a' * b) b, ih]
          simp only [sumFinVec, pairToFin]
          rfl
    rw [hmul_vec r m]
    have h1 : ∀ p : Fin r,
        sumFinVec M.space m (fun q =>
          (directSumMod M r).space.smul (coords' v (pairToFin p q)) (basis' (pairToFin p q)) i) =
        if i = p then v i else M.space.zero := by
      intro p
      by_cases hip : i = p
      · subst hip; rw [if_pos rfl]
        have h2 : (fun q : Fin m =>
            (directSumMod M r).space.smul (coords' v (pairToFin i q)) (basis' (pairToFin i q)) i) =
          (fun q : Fin m => M.space.smul (coords (v i) q) (basis q)) := by
          funext q; simp only [directSumMod, coords', basis', finToPair_pairToFin, ite_true]
        rw [h2, ← foldl_vec_eq_sumFinVec]
        exact (hexp (v i)).symm
      · rw [if_neg hip]
        apply sumFinVec_eq_zero; intro q
        simp only [directSumMod, basis', finToPair_pairToFin, if_neg hip, vec_smul_zero]
    simp only [h1, sumFinVec_ite_eq]
  · intro c idx
    rw [foldl_vec_eq_sumFinVec]
    let ip := finToPair idx
    simp only [coords']
    have hpt : ∀ (t : Nat) (h : Fin t → (Fin r → M.space.carrier)),
        sumFinVec (directSumMod M r).space t h ip.1 = sumFinVec M.space t (fun j => h j ip.1) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t' iht => intro h; simp only [sumFinVec, directSumMod]; exact congrArg (M.space.add · _) (iht _)
    have hpt0 := hpt (r * m) (fun j => (directSumMod M r).space.smul (c j) (basis' j))
    rw [hpt0]
    have hmul_vec : ∀ (a b : Nat) (h : Fin (a * b) → M.space.carrier),
        sumFinVec M.space (a * b) h =
        sumFinVec M.space a (fun p => sumFinVec M.space b (fun q => h (pairToFin p q))) := by
      intro a b
      have hcast : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (g : Fin n₁ → M.space.carrier),
          sumFinVec M.space n₁ g = sumFinVec M.space n₂ (fun j => g ⟨j.val, by omega⟩) := by
        intro n₁ n₂ heq g; subst heq; rfl
      induction a with
      | zero => intro h; rw [hcast (0 * b) 0 (Nat.zero_mul b)]; rfl
      | succ a' ih =>
          intro h
          have hadd_v : ∀ (p q : Nat) (g : Fin (p + q) → M.space.carrier),
              sumFinVec M.space (p + q) g =
              M.space.add (sumFinVec M.space p (fun j => g ⟨j.val, by omega⟩))
                          (sumFinVec M.space q (fun j => g ⟨p + j.val, by omega⟩)) := by
            intro p q
            induction q with
            | zero => intro g; simp only [sumFinVec]; rw [M.space.add_comm _ M.space.zero, M.space.zero_add]; rfl
            | succ q' ihq =>
                intro g
                change M.space.add (sumFinVec M.space (p + q') (fun j => g j.castSucc)) (g (Fin.last (p + q'))) = _
                rw [ihq (fun j => g j.castSucc), M.space.add_assoc]; rfl
          have hmul : (a' + 1) * b = a' * b + b := Nat.succ_mul a' b
          rw [hcast _ _ hmul, hadd_v (a' * b) b, ih]
          simp only [sumFinVec, pairToFin]
          rfl
    rw [hmul_vec r m]
    have h1 : ∀ p : Fin r,
        sumFinVec M.space m (fun q =>
          (directSumMod M r).space.smul (c (pairToFin p q)) (basis' (pairToFin p q)) ip.1) =
        if ip.1 = p then sumFinVec M.space m (fun q => M.space.smul (c (pairToFin ip.1 q)) (basis q))
        else M.space.zero := by
      intro p
      by_cases hp : ip.1 = p
      · subst hp; rw [if_pos rfl]
        apply sumFinVec_congr; intro q
        simp only [directSumMod, basis', finToPair_pairToFin, ite_true]
      · rw [if_neg hp]
        apply sumFinVec_eq_zero; intro q
        simp only [directSumMod, basis', finToPair_pairToFin, if_neg hp, vec_smul_zero]
    simp only [h1, sumFinVec_ite_eq]
    rw [← foldl_vec_eq_sumFinVec, hcoord (fun q => c (pairToFin ip.1 q)) ip.2]
    congr 1
    exact pairToFin_finToPair idx

private theorem part3_fd_free_subquot {k : Type} [Field k] {d : Nat}
    (Y : YBOperator k d) (n : Nat) (M : CentMod Y n) (hfd : IsFiniteDim M.space) :
    ∃ (s : Nat) (inc : CentModHom (freeCentMod Y n s) (directSumMod (tautMod Y n) (s * d ^ n)))
      (proj : CentModHom (freeCentMod Y n s) M),
      Function.Injective inc.toLin.toFun ∧ Function.Surjective proj.toLin.toFun := by
  obtain ⟨s, basis, coords, hexp, _⟩ := hfd
  let inc : CentModHom (freeCentMod Y n s) (directSumMod (tautMod Y n) (s * d ^ n)) := {
    toLin := {
      toFun := fun g idx I =>
        let ix := finToPair idx
        (g ix.1).mat I (finToTuple d n ix.2)
      map_add := fun x y => by funext idx I; rfl
      map_smul := fun a x => by funext idx I; rfl
    }
    map_act := fun f g => by
      funext idx I
      rfl
  }
  let proj : CentModHom (freeCentMod Y n s) M := {
    toLin := {
      toFun := fun g => sumFinVec M.space s (fun i => M.act (g i) (basis i))
      map_add := fun x y => by
        have : (fun i => M.act (centAdd (x i) (y i)) (basis i)) =
            (fun i => M.space.add (M.act (x i) (basis i)) (M.act (y i) (basis i))) := by
          funext i; exact M.act_add_elem _ _ _
        simp only [freeCentMod]
        rw [this, sumFinVec_add]
      map_smul := fun a x => by
        have : (fun i => M.act (centSmul a (x i)) (basis i)) =
            (fun i => M.space.smul a (M.act (x i) (basis i))) := by
          funext i; exact M.act_smul_elem _ _ _
        simp only [freeCentMod]
        rw [this, sumFinVec_smul]
    }
    map_act := fun f g => by
      simp only [freeCentMod]
      let T : LinMap M.space M.space := {
        toFun := fun x => M.act f x
        map_add := fun x y => M.act_add_vec f x y
        map_smul := fun a x => M.act_smul_vec f a x
      }
      have hfin_map : ∀ (t : Nat) (h : Fin t → M.space.carrier),
          T.toFun (sumFinVec M.space t h) = sumFinVec M.space t (fun i => T.toFun (h i)) := by
        intro t
        induction t with
        | zero =>
            intro _; simp only [sumFinVec]
            have := T.map_smul 0 M.space.zero
            rw [vec_zero_smul, vec_zero_smul] at this; exact this
        | succ t' iht => intro h; simp only [sumFinVec, T.map_add, iht]
      change _ = T.toFun _
      rw [hfin_map]
      apply sumFinVec_congr; intro i
      exact M.act_mul f (g i) (basis i)
  }
  refine ⟨s, inc, proj, ?_, ?_⟩
  · intro g₁ g₂ h
    funext i; apply cent_eq; funext I J
    have := congrFun (congrFun h (pairToFin i (tupleToFin d n J))) I
    simpa [inc, finToPair_pairToFin, finToTuple_tupleToFin] using this
  · intro m
    refine ⟨fun i => centSmul (coords m i) centOne, ?_⟩
    simp only [proj]
    have h1 : (fun i => M.act (centSmul (coords m i) centOne) (basis i)) =
        (fun i => M.space.smul (coords m i) (basis i)) := by
      funext i; rw [M.act_smul_elem, M.act_one]
    rw [h1, ← foldl_vec_eq_sumFinVec]
    exact (hexp m).symm

/-- Finitely supported formal `E_n(Y)`-linear combinations of elements of `M`. -/
private def FinsuppCent {k : Type} [Field k] {d : Nat} (Y : YBOperator k d) (n : Nat)
    (α : Type) : Type :=
  { g : α → CentralizerElem Y n // ∃ L : List α, ∀ x, g x ≠ centZeroElem Y n → x ∈ L }

private def sumListVec {k : Type} [Field k] (V : Vec k) : List V.carrier → V.carrier
  | [] => V.zero
  | x :: xs => V.add x (sumListVec V xs)

private theorem sumListVec_map_add {k : Type} [Field k] {α : Type} (V : Vec k) (f g : α → V.carrier) :
    ∀ (l : List α),
      sumListVec V (l.map (fun x => V.add (f x) (g x))) =
      V.add (sumListVec V (l.map f)) (sumListVec V (l.map g))
  | [] => by simp only [List.map_nil, sumListVec, V.zero_add]
  | x :: xs => by
      simp only [List.map_cons, sumListVec, sumListVec_map_add V f g xs]
      rw [V.add_assoc, ← V.add_assoc (g x), V.add_comm (g x) (sumListVec V (xs.map f)),
          V.add_assoc, ← V.add_assoc]

private theorem sumListVec_map_smul {k : Type} [Field k] {α : Type} (V : Vec k) (a : k) (f : α → V.carrier) :
    ∀ (l : List α),
      sumListVec V (l.map (fun x => V.smul a (f x))) = V.smul a (sumListVec V (l.map f))
  | [] => by simp only [List.map_nil, sumListVec, vec_smul_zero]
  | x :: xs => by simp only [List.map_cons, sumListVec, sumListVec_map_smul V a f xs, V.smul_add]

private theorem sumListVec_map_lin {k : Type} [Field k] {α : Type} {V W : Vec k}
    (T : LinMap V W) (f : α → V.carrier) :
    ∀ (l : List α),
      T.toFun (sumListVec V (l.map f)) = sumListVec W (l.map (fun x => T.toFun (f x)))
  | [] => by
      simp only [List.map_nil, sumListVec]
      have := T.map_smul 0 V.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
  | x :: xs => by
      simp only [List.map_cons, sumListVec, T.map_add, sumListVec_map_lin T f xs]

private theorem sumListVec_eq_zero {k : Type} [Field k] {α : Type} (V : Vec k) (f : α → V.carrier) :
    ∀ (l : List α), (∀ x ∈ l, f x = V.zero) → sumListVec V (l.map f) = V.zero
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.map_cons, sumListVec, h x (List.mem_cons_self ..), V.zero_add]
      exact sumListVec_eq_zero V f xs (fun y hy => h y (List.mem_cons_of_mem x hy))

private def dedupList {α : Type} (dec : DecidableEq α) : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedupList dec xs
      if @List.elem α ⟨fun a b => @decide (a = b) (dec a b)⟩ x rest then rest else x :: rest

private theorem mem_dedupList {α : Type} (dec : DecidableEq α) :
    ∀ (l : List α) (x : α), x ∈ dedupList dec l ↔ x ∈ l
  | [], _ => Iff.rfl
  | a :: xs, x => by
      simp only [dedupList]
      have hElem : ∀ (y : α) (r : List α),
          (@List.elem α ⟨fun u v => @decide (u = v) (dec u v)⟩ y r = true) ↔ y ∈ r := by
        intro y r
        induction r with
        | nil => simp [List.elem]
        | cons z zs ih =>
            simp only [List.elem, BEq.beq, List.mem_cons]
            cases dec y z with
            | isTrue h => simp [h]
            | isFalse h => simp [h]
      split
      · rename_i he
        have ha : a ∈ dedupList dec xs := (hElem a (dedupList dec xs)).mp he
        rw [mem_dedupList dec xs x, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun hx => hx ▸ (mem_dedupList dec xs a).mp ha) id⟩
      · simp only [List.mem_cons, mem_dedupList dec xs x]

private theorem nodup_dedupList {α : Type} (dec : DecidableEq α) :
    ∀ (l : List α), (dedupList dec l).Nodup
  | [] => List.nodup_nil
  | a :: xs => by
      simp only [dedupList]
      have hElem : ∀ (y : α) (r : List α),
          (@List.elem α ⟨fun u v => @decide (u = v) (dec u v)⟩ y r = true) ↔ y ∈ r := by
        intro y r
        induction r with
        | nil => simp [List.elem]
        | cons z zs ih =>
            simp only [List.elem, BEq.beq, List.mem_cons]
            cases dec y z with
            | isTrue h => simp [h]
            | isFalse h => simp [h]
      split
      · exact nodup_dedupList dec xs
      · rename_i hne
        exact List.nodup_cons.mpr ⟨fun ha => hne ((hElem a _).mpr ha), nodup_dedupList dec xs⟩

private theorem part3_reconstruction (k : Type) [Field k] (d : Nat) (Y : YBOperator k d)
    (n : Nat) (M : CentMod Y n) :
    (IsFiniteDim M.space → ∃ r : Nat, IsSubquotient M (directSumMod (tautMod Y n) r)) ∧
    (∃ Λ : Type, IsSubquotient M (arbDirectSumMod (tautMod Y n) Λ)) := by
  constructor
  · intro hfd
    obtain ⟨s, inc, proj, hinj, hsurj⟩ := part3_fd_free_subquot Y n M hfd
    exact ⟨s * d ^ n, freeCentMod Y n s, inc, proj, hinj, hsurj⟩
  · -- Arbitrary-dimensional case: use finitely supported functions M → E_n(Y)
    let decM : DecidableEq M.space.carrier := fun x y => Classical.propDecidable (x = y)
    let S_space : Vec k := {
      carrier := FinsuppCent Y n M.space.carrier
      zero := ⟨fun _ => centZeroElem Y n, [], fun _ h => absurd rfl h⟩
      add := fun x y => ⟨fun m => centAdd (x.1 m) (y.1 m),
        let ⟨Lx, hx⟩ := x.2
        let ⟨Ly, hy⟩ := y.2
        ⟨Lx ++ Ly, fun m hm => by
          by_cases h1 : x.1 m = centZeroElem Y n
          · by_cases h2 : y.1 m = centZeroElem Y n
            · exfalso; apply hm; apply cent_eq; funext I J
              simp only [centAdd, h1, h2, centZeroElem, zero_add]
            · exact List.mem_append_right Lx (hy m h2)
          · exact List.mem_append_left Ly (hx m h1)⟩⟩
      neg := fun x => ⟨fun m => centNegElem (x.1 m),
        let ⟨Lx, hx⟩ := x.2
        ⟨Lx, fun m hm => hx m (fun h0 => hm (by
          apply cent_eq; funext I J; simp only [centNegElem, centSmul, h0, centZeroElem, mul_zero]))⟩⟩
      smul := fun a x => ⟨fun m => centSmul a (x.1 m),
        let ⟨Lx, hx⟩ := x.2
        ⟨Lx, fun m hm => hx m (fun h0 => hm (by
          apply cent_eq; funext I J; simp only [centSmul, h0, centZeroElem, mul_zero]))⟩⟩
      add_assoc := fun x y z => Subtype.ext (by funext m; apply cent_eq; funext I J; exact add_assoc _ _ _)
      zero_add := fun x => Subtype.ext (by funext m; apply cent_eq; funext I J; exact zero_add _)
      add_comm := fun x y => Subtype.ext (by funext m; apply cent_eq; funext I J; exact add_comm _ _)
      add_neg_cancel := fun x => Subtype.ext (by
        funext m; apply cent_eq; funext I J
        simp only [centAdd, centNegElem, centSmul, centZeroElem, neg_mul, one_mul, add_neg_cancel])
      one_smul := fun x => Subtype.ext (by funext m; apply cent_eq; funext I J; exact one_mul _)
      mul_smul := fun a b x => Subtype.ext (by funext m; apply cent_eq; funext I J; exact mul_assoc _ _ _)
      smul_add := fun a x y => Subtype.ext (by funext m; apply cent_eq; funext I J; exact mul_add _ _ _)
      add_smul := fun a b x => Subtype.ext (by funext m; apply cent_eq; funext I J; exact add_mul _ _ _)
    }
    let S : CentMod Y n := {
      space := S_space
      act := fun f g => ⟨fun m => centMul f (g.1 m),
        let ⟨Lg, hg⟩ := g.2
        ⟨Lg, fun m hm => hg m (fun h0 => hm (by
          apply cent_eq; funext I J; simp only [centMul, matMul, h0, centZeroElem]
          exact sumTuple_eq_zero d n _ (fun _ => mul_zero _)))⟩⟩
      act_add_vec := fun f x y => Subtype.ext (by funext m; exact cent_mul_add f (x.1 m) (y.1 m))
      act_smul_vec := fun f a x => Subtype.ext (by funext m; exact cent_mul_smul f a (x.1 m))
      act_add_elem := fun f g x => Subtype.ext (by funext m; exact cent_add_mul f g (x.1 m))
      act_smul_elem := fun a f x => Subtype.ext (by funext m; exact cent_smul_mul a f (x.1 m))
      act_one := fun x => Subtype.ext (by funext m; exact cent_one_mul (x.1 m))
      act_mul := fun f g x => Subtype.ext (by funext m; exact cent_mul_assoc f g (x.1 m))
    }
    -- Clean well-defined evaluation via nodup support
    have hact_zero : ∀ m : M.space.carrier, M.act (centZeroElem Y n) m = M.space.zero := by
      intro m
      have h0 : centZeroElem Y n = centSmul 0 centOne := by
        apply cent_eq; funext I J; simp [centZeroElem, centSmul]
      rw [h0, M.act_smul_elem, vec_zero_smul]
    have hsum_indep : ∀ (f : M.space.carrier → M.space.carrier) (l₁ l₂ : List M.space.carrier),
        l₁.Nodup → l₂.Nodup →
        (∀ x, f x ≠ M.space.zero → x ∈ l₁) → (∀ x, f x ≠ M.space.zero → x ∈ l₂) →
        sumListVec M.space (l₁.map f) = sumListVec M.space (l₂.map f) := by
      intro f l₁
      induction l₁ generalizing f with
      | nil =>
          intro l₂ _ _ h₁ _
          simp only [List.map_nil, sumListVec]
          symm; apply sumListVec_eq_zero; intro x _; apply Classical.byContradiction; intro hne
          exact List.not_mem_nil (h₁ x hne)
      | cons a xs ih =>
          intro l₂ hnd₁ hnd₂ h₁ h₂
          rcases List.nodup_cons.mp hnd₁ with ⟨ha_xs, hnd_xs⟩
          simp only [List.map_cons, sumListVec]
          let f' : M.space.carrier → M.space.carrier := fun x => @ite _ (x = a) (decM x a) M.space.zero (f x)
          have hxs_eq : xs.map f = xs.map f' := by
            apply List.map_congr_left
            intro x hx
            have hne : x ≠ a := fun h => ha_xs (h ▸ hx)
            simp only [f']
            cases @decM x a with
            | isTrue h => exact absurd h hne
            | isFalse _ => rfl
          by_cases hfa : f a = M.space.zero
          · rw [hfa, M.space.zero_add]
            have hff' : ∀ x, f x = f' x := by
              intro x; simp only [f']
              cases @decM x a with
              | isTrue h => subst h; exact hfa
              | isFalse _ => rfl
            have hl₂_eq : l₂.map f = l₂.map f' := List.map_congr_left (fun x _ => hff' x)
            rw [hxs_eq, hl₂_eq]
            exact ih f' l₂ hnd_xs hnd₂
              (fun x hx => by
                have hne : x ≠ a := fun h => hx (by simp only [f']; cases @decM x a with | isTrue _ => rfl | isFalse hc => exact absurd h hc)
                rcases List.mem_cons.mp (h₁ x (by rwa [hff'])) with rfl | hx'
                · exact absurd rfl hne
                · exact hx')
              (fun x hx => h₂ x (by rwa [hff']))
          · have ha₂ : a ∈ l₂ := h₂ a hfa
            have hsplit : ∀ (l : List M.space.carrier), a ∈ l → l.Nodup →
                ∃ l' : List M.space.carrier, l'.Nodup ∧ (∀ x, x ∈ l ↔ x = a ∨ x ∈ l') ∧
                  sumListVec M.space (l.map f) = M.space.add (f a) (sumListVec M.space (l'.map f')) := by
              intro l
              induction l with
              | nil => intro h; exact absurd h List.not_mem_nil
              | cons b ys ihy =>
                  intro hmem hnd
                  rcases List.nodup_cons.mp hnd with ⟨hb_ys, hnd_ys⟩
                  rcases List.mem_cons.mp hmem with rfl | hay
                  · refine ⟨ys, hnd_ys, fun x => List.mem_cons, ?_⟩
                    simp only [List.map_cons, sumListVec]
                    congr 1
                    have : ys.map f = ys.map f' := List.map_congr_left (fun y hy => by
                      have hne : y ≠ a := fun h => hb_ys (h ▸ hy)
                      simp only [f']
                      cases @decM y a with
                      | isTrue h => exact absurd h hne
                      | isFalse _ => rfl)
                    rw [this]
                  · obtain ⟨l', hnd', hiff', hsum'⟩ := ihy hay hnd_ys
                    have hb_ne : b ≠ a := fun h => hb_ys (h ▸ hay)
                    have hb_l' : b ∉ l' := fun h => hb_ys ((hiff' b).mpr (Or.inr h))
                    refine ⟨b :: l', List.nodup_cons.mpr ⟨hb_l', hnd'⟩, ?_, ?_⟩
                    · intro x; simp only [List.mem_cons, hiff' x]; constructor <;> (rintro (h | h | h) <;> [exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)])
                    · simp only [List.map_cons, sumListVec, hsum']
                      have hfb : f' b = f b := by
                        simp only [f']
                        cases @decM b a with
                        | isTrue h => exact absurd h hb_ne
                        | isFalse _ => rfl
                      rw [hfb, ← M.space.add_assoc, M.space.add_comm (f b) (f a), M.space.add_assoc]
            obtain ⟨l', hnd', hiff', hsum'⟩ := hsplit l₂ ha₂ hnd₂
            rw [hsum', hxs_eq]
            congr 1
            exact ih f' l' hnd_xs hnd'
              (fun x hx => by
                have hne : x ≠ a := fun h => hx (by simp only [f']; cases @decM x a with | isTrue _ => rfl | isFalse hc => exact absurd h hc)
                have hfx : f x ≠ M.space.zero := by
                  intro hz; apply hx; simp only [f']
                  cases @decM x a with | isTrue _ => rfl | isFalse _ => exact hz
                rcases List.mem_cons.mp (h₁ x hfx) with rfl | hx'
                · exact absurd rfl hne
                · exact hx')
              (fun x hx => by
                have hne : x ≠ a := fun h => hx (by simp only [f']; cases @decM x a with | isTrue _ => rfl | isFalse hc => exact absurd h hc)
                have hfx : f x ≠ M.space.zero := by
                  intro hz; apply hx; simp only [f']
                  cases @decM x a with | isTrue _ => rfl | isFalse _ => exact hz
                rcases (hiff' x).mp (h₂ x hfx) with rfl | hx'
                · exact absurd rfl hne
                · exact hx')
    let evalS : FinsuppCent Y n M.space.carrier → M.space.carrier := fun g =>
      sumListVec M.space ((dedupList decM (Classical.choose g.2)).map (fun m => M.act (g.1 m) m))
    have hevalS_eq : ∀ (g : FinsuppCent Y n M.space.carrier) (L : List M.space.carrier),
        L.Nodup → (∀ m, g.1 m ≠ centZeroElem Y n → m ∈ L) →
        evalS g = sumListVec M.space (L.map (fun m => M.act (g.1 m) m)) := by
      intro g L hnd hL
      apply hsum_indep (fun m => M.act (g.1 m) m) _ L (nodup_dedupList decM _) hnd
      · intro m hm
        rw [mem_dedupList]
        exact Classical.choose_spec g.2 m (fun h0 => hm (by rw [h0]; exact hact_zero m))
      · intro m hm
        exact hL m (fun h0 => hm (by rw [h0]; exact hact_zero m))
    let inc : CentModHom S (arbDirectSumMod (tautMod Y n) (M.space.carrier × (Fin n → Fin d))) := {
      toLin := {
        toFun := fun g p I => (g.1 p.1).mat I p.2
        map_add := fun x y => by funext p I; rfl
        map_smul := fun a x => by funext p I; rfl
      }
      map_act := fun f g => by funext p I; rfl
    }
    let proj : CentModHom S M := {
      toLin := {
        toFun := evalS
        map_add := fun x y => by
          let L := dedupList decM (Classical.choose x.2 ++ Classical.choose y.2)
          have hnd : L.Nodup := nodup_dedupList decM _
          have hxL : ∀ m, x.1 m ≠ centZeroElem Y n → m ∈ L := fun m hm => by
            rw [mem_dedupList]; exact List.mem_append_left _ (Classical.choose_spec x.2 m hm)
          have hyL : ∀ m, y.1 m ≠ centZeroElem Y n → m ∈ L := fun m hm => by
            rw [mem_dedupList]; exact List.mem_append_right _ (Classical.choose_spec y.2 m hm)
          have hxyL : ∀ m, (S.space.add x y).1 m ≠ centZeroElem Y n → m ∈ L := fun m hm => by
            by_cases h1 : x.1 m = centZeroElem Y n
            · by_cases h2 : y.1 m = centZeroElem Y n
              · exfalso; apply hm; apply cent_eq; funext I J
                simp only [S, S_space, centAdd, h1, h2, centZeroElem, zero_add]
              · exact hyL m h2
            · exact hxL m h1
          rw [hevalS_eq (S.space.add x y) L hnd hxyL,
              hevalS_eq x L hnd hxL, hevalS_eq y L hnd hyL]
          have hmap : L.map (fun m => M.act ((S.space.add x y).1 m) m) =
              L.map (fun m => M.space.add (M.act (x.1 m) m) (M.act (y.1 m) m)) :=
            List.map_congr_left (fun m _ => M.act_add_elem (x.1 m) (y.1 m) m)
          rw [hmap, sumListVec_map_add]
        map_smul := fun a x => by
          let L := dedupList decM (Classical.choose x.2)
          have hnd : L.Nodup := nodup_dedupList decM _
          have hxL : ∀ m, x.1 m ≠ centZeroElem Y n → m ∈ L := fun m hm => by
            rw [mem_dedupList]; exact Classical.choose_spec x.2 m hm
          have haxL : ∀ m, (S.space.smul a x).1 m ≠ centZeroElem Y n → m ∈ L := fun m hm =>
            hxL m (fun h0 => hm (by apply cent_eq; funext I J; simp [S, S_space, centSmul, h0, centZeroElem]))
          rw [hevalS_eq (S.space.smul a x) L hnd haxL, hevalS_eq x L hnd hxL]
          have hmap : L.map (fun m => M.act ((S.space.smul a x).1 m) m) =
              L.map (fun m => M.space.smul a (M.act (x.1 m) m)) :=
            List.map_congr_left (fun m _ => M.act_smul_elem a (x.1 m) m)
          rw [hmap, sumListVec_map_smul]
      }
      map_act := fun f g => by
        let L := dedupList decM (Classical.choose g.2)
        have hnd : L.Nodup := nodup_dedupList decM _
        have hgL : ∀ m, g.1 m ≠ centZeroElem Y n → m ∈ L := fun m hm => by
          rw [mem_dedupList]; exact Classical.choose_spec g.2 m hm
        have hfgL : ∀ m, (S.act f g).1 m ≠ centZeroElem Y n → m ∈ L := fun m hm =>
          hgL m (fun h0 => hm (by
            apply cent_eq; funext I J; simp only [S, centMul, matMul, h0, centZeroElem]
            exact sumTuple_eq_zero d n _ (fun _ => mul_zero _)))
        simp only []
        rw [hevalS_eq (S.act f g) L hnd hfgL, hevalS_eq g L hnd hgL]
        let T : LinMap M.space M.space := ⟨fun x => M.act f x, M.act_add_vec f, M.act_smul_vec f⟩
        change _ = T.toFun _
        rw [sumListVec_map_lin T]
        congr 1
        exact List.map_congr_left (fun m _ => M.act_mul f (g.1 m) m)
    }
    refine ⟨M.space.carrier × (Fin n → Fin d), S, inc, proj, ?_, ?_⟩
    · intro g₁ g₂ h
      apply Subtype.ext; funext m; apply cent_eq; funext I J
      exact congrFun (congrFun h (m, J)) I
    · intro m₀
      let g : FinsuppCent Y n M.space.carrier :=
        ⟨fun m => @ite _ (m = m₀) (decM m m₀) centOne (centZeroElem Y n),
         [m₀], fun m hm => by
           cases @decM m m₀ with
           | isTrue h => subst h; exact List.mem_cons_self ..
           | isFalse h => exact absurd (if_neg h) hm⟩
      refine ⟨g, ?_⟩
      change evalS g = m₀
      rw [hevalS_eq g [m₀] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) (fun m hm => by
        cases @decM m m₀ with
        | isTrue h => subst h; exact List.mem_cons_self ..
        | isFalse _ =>
            exfalso; apply hm; simp only [g]
            cases @decM m m₀ with | isTrue h' => exact absurd h' (by assumption) | isFalse _ => rfl)]
      simp only [List.map_cons, List.map_nil, sumListVec, g]
      rw [M.space.add_comm _ M.space.zero, M.space.zero_add]
      cases @decM m₀ m₀ with
      | isTrue _ => simp only [ite_true]; exact M.act_one m₀
      | isFalse h => exact absurd rfl h

/-! ## Section 8: Part 4 — Semisimple Karoubi Envelope Criterion & Positive Witness -/

private theorem part4a_semisimple_karoubi (k : Type) [Field k] (d : Nat)
    (Y : YBOperator k d) (n : Nat) (hss : IsSemisimpleCent Y n)
    (M : CentMod Y n) (hfd : IsFiniteDim M.space) :
    ∃ r : Nat, IsDirectSummand M (directSumMod (tautMod Y n) r) := by
  obtain ⟨s, inc, proj, hinj, hsurj⟩ := part3_fd_free_subquot Y n M hfd
  have hP_fd : IsFiniteDim (directSumMod (tautMod Y n) (s * d ^ n)).space :=
    directSumMod_isFiniteDim (tautMod Y n) (tautMod_isFiniteDim Y n) (s * d ^ n)
  have hS_fd : IsFiniteDim (freeCentMod Y n s).space := freeCentMod_isFiniteDim Y n s
  obtain ⟨ret, hret⟩ := hss.1 (freeCentMod Y n s) (directSumMod (tautMod Y n) (s * d ^ n)) hP_fd inc hinj
  obtain ⟨sec, hsec⟩ := hss.2 (freeCentMod Y n s) M hS_fd proj hsurj
  let inc' : CentModHom M (directSumMod (tautMod Y n) (s * d ^ n)) := {
    toLin := {
      toFun := fun m => inc.toLin.toFun (sec.toLin.toFun m)
      map_add := fun x y => by rw [sec.toLin.map_add, inc.toLin.map_add]
      map_smul := fun a x => by rw [sec.toLin.map_smul, inc.toLin.map_smul]
    }
    map_act := fun f x => by simp only []; rw [sec.map_act, inc.map_act]
  }
  let ret' : CentModHom (directSumMod (tautMod Y n) (s * d ^ n)) M := {
    toLin := {
      toFun := fun p => proj.toLin.toFun (ret.toLin.toFun p)
      map_add := fun x y => by rw [ret.toLin.map_add, proj.toLin.map_add]
      map_smul := fun a x => by rw [ret.toLin.map_smul, proj.toLin.map_smul]
    }
    map_act := fun f x => by simp only []; rw [ret.map_act, proj.map_act]
  }
  refine ⟨s * d ^ n, inc', ret', fun m => ?_⟩
  simp only [inc', ret', hret, hsec]

private theorem vec_lin_retraction {k : Type} [Field k] {V W : Vec k}
    (hW : IsFiniteDim W) (inc : LinMap V W) (hinj : Function.Injective inc.toFun) :
    ∃ ret : LinMap W V, ∀ v, ret.toFun (inc.toFun v) = v := by
  obtain ⟨N, basis, coords, hexp, hcoord⟩ := hW
  have hcoord_add : ∀ x y i, coords (W.add x y) i = coords x i + coords y i := by
    intro x y i
    have hxy : W.add x y = Fin.foldl N (fun acc j => W.add acc (W.smul (coords x j + coords y j) (basis j))) W.zero := by
      rw [foldl_vec_eq_sumFinVec]
      have h1 : (fun j => W.smul (coords x j + coords y j) (basis j)) =
          (fun j => W.add (W.smul (coords x j) (basis j)) (W.smul (coords y j) (basis j))) := by
        funext j; exact W.add_smul _ _ _
      rw [h1, sumFinVec_add, ← foldl_vec_eq_sumFinVec, ← foldl_vec_eq_sumFinVec, ← hexp x, ← hexp y]
    conv => lhs; rw [hxy]
    exact hcoord (fun j => coords x j + coords y j) i
  have hcoord_smul : ∀ a x i, coords (W.smul a x) i = a * coords x i := by
    intro a x i
    have hax : W.smul a x = Fin.foldl N (fun acc j => W.add acc (W.smul (a * coords x j) (basis j))) W.zero := by
      rw [foldl_vec_eq_sumFinVec]
      have h1 : (fun j => W.smul (a * coords x j) (basis j)) =
          (fun j => W.smul a (W.smul (coords x j) (basis j))) := by
        funext j; exact W.mul_smul _ _ _
      rw [h1, sumFinVec_smul, ← foldl_vec_eq_sumFinVec, ← hexp x]
    conv => lhs; rw [hax]
    exact hcoord (fun j => a * coords x j) i
  let U : (Fin N → k) → Prop := fun u => ∃ v : V.carrier, coords (inc.toFun v) = u
  have h0 : U (fun _ => 0) := by
    refine ⟨V.zero, ?_⟩
    funext i
    have hinc0 : inc.toFun V.zero = W.zero := by
      have := inc.map_smul 0 V.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
    rw [hinc0]
    have hzero : W.zero = Fin.foldl N (fun acc j => W.add acc (W.smul (0 : k) (basis j))) W.zero := by
      rw [foldl_vec_eq_sumFinVec]
      exact (sumFinVec_eq_zero W N _ (fun _ => vec_zero_smul W _)).symm
    conv => lhs; rw [hzero]
    exact hcoord (fun _ => 0) i
  have hadd : ∀ u₁ u₂, U u₁ → U u₂ → U (fun i => u₁ i + u₂ i) := by
    rintro u₁ u₂ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    exact ⟨V.add v₁ v₂, by funext i; rw [inc.map_add, hcoord_add]⟩
  have hsmul : ∀ a u, U u → U (fun i => a * u i) := by
    rintro a u ⟨v, rfl⟩
    exact ⟨V.smul a v, by funext i; rw [inc.map_smul, hcoord_smul]⟩
  obtain ⟨r, b', c', hb', _, hexp'⟩ := subspace_dual_basis N U h0 hadd hsmul
  let b : Fin r → V.carrier := fun p => Classical.choose (hb' p)
  have hb_eq : ∀ p, coords (inc.toFun (b p)) = b' p := fun p => Classical.choose_spec (hb' p)
  let ret : LinMap W V := {
    toFun := fun w => sumFinVec V r (fun p => V.smul (sumFin N (fun j => coords w j * c' p j)) (b p))
    map_add := fun w₁ w₂ => by
      have h1 : (fun p => V.smul (sumFin N (fun j => coords (W.add w₁ w₂) j * c' p j)) (b p)) =
          (fun p => V.add (V.smul (sumFin N (fun j => coords w₁ j * c' p j)) (b p))
                          (V.smul (sumFin N (fun j => coords w₂ j * c' p j)) (b p))) := by
        funext p
        have : (fun j => coords (W.add w₁ w₂) j * c' p j) =
            (fun j => coords w₁ j * c' p j + coords w₂ j * c' p j) := by
          funext j; rw [hcoord_add, add_mul]
        rw [this, sumFin_add, V.add_smul]
      rw [h1, sumFinVec_add]
    map_smul := fun a w => by
      have h1 : (fun p => V.smul (sumFin N (fun j => coords (W.smul a w) j * c' p j)) (b p)) =
          (fun p => V.smul a (V.smul (sumFin N (fun j => coords w j * c' p j)) (b p))) := by
        funext p
        have : (fun j => coords (W.smul a w) j * c' p j) =
            (fun j => a * (coords w j * c' p j)) := by
          funext j; rw [hcoord_smul, mul_assoc]
        rw [this, sumFin_smul_left, V.mul_smul]
      rw [h1, sumFinVec_smul]
  }
  refine ⟨ret, fun v => ?_⟩
  apply hinj
  have hmap : ∀ (t : Nat) (h : Fin t → V.carrier),
      inc.toFun (sumFinVec V t h) = sumFinVec W t (fun i => inc.toFun (h i)) := by
    intro t
    induction t with
    | zero =>
        intro _; simp only [sumFinVec]
        have := inc.map_smul 0 V.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
    | succ t' iht => intro h; simp only [sumFinVec, inc.map_add, iht]
  simp only [ret, hmap]
  conv => lhs; rw [hexp (sumFinVec W r _)]
  conv => rhs; rw [hexp (inc.toFun v)]
  rw [foldl_vec_eq_sumFinVec, foldl_vec_eq_sumFinVec]
  apply sumFinVec_congr; intro i
  apply congrArg (fun c => W.smul c (basis i))
  have hc_sum : ∀ (t : Nat) (h : Fin t → W.carrier),
      coords (sumFinVec W t h) i = sumFin t (fun p => coords (h p) i) := by
    intro t
    induction t with
    | zero =>
        intro _; simp only [sumFinVec, sumFin]
        have hzero : W.zero = Fin.foldl N (fun acc j => W.add acc (W.smul (0 : k) (basis j))) W.zero := by
          rw [foldl_vec_eq_sumFinVec]; exact (sumFinVec_eq_zero W N _ (fun _ => vec_zero_smul W _)).symm
        conv => lhs; rw [hzero]
        exact hcoord (fun _ => 0) i
    | succ t' iht => intro h; simp only [sumFinVec, sumFin, hcoord_add, iht]
  rw [hc_sum, hexp' (coords (inc.toFun v)) ⟨v, rfl⟩ i]
  apply sumFin_congr; intro p
  rw [inc.map_smul, hcoord_smul, hb_eq p]

/-- Any surjective `k`-linear map from a finite-dimensional `Vec k` has a `k`-linear section. -/
private theorem vec_lin_section {k : Type} [Field k] {V W : Vec k}
    (hV : IsFiniteDim V) (proj : LinMap V W) (hsurj : Function.Surjective proj.toFun) :
    ∃ sec : LinMap W V, ∀ w, proj.toFun (sec.toFun w) = w := by
  obtain ⟨N, basis, coords, hexp, hcoord⟩ := hV
  have hcoord_add : ∀ x y i, coords (V.add x y) i = coords x i + coords y i := by
    intro x y i
    have hxy : V.add x y = Fin.foldl N (fun acc j => V.add acc (V.smul (coords x j + coords y j) (basis j))) V.zero := by
      rw [foldl_vec_eq_sumFinVec]
      have h1 : (fun j => V.smul (coords x j + coords y j) (basis j)) =
          (fun j => V.add (V.smul (coords x j) (basis j)) (V.smul (coords y j) (basis j))) := by
        funext j; exact V.add_smul _ _ _
      rw [h1, sumFinVec_add, ← foldl_vec_eq_sumFinVec, ← foldl_vec_eq_sumFinVec, ← hexp x, ← hexp y]
    conv => lhs; rw [hxy]
    exact hcoord (fun j => coords x j + coords y j) i
  have hcoord_smul : ∀ a x i, coords (V.smul a x) i = a * coords x i := by
    intro a x i
    have hax : V.smul a x = Fin.foldl N (fun acc j => V.add acc (V.smul (a * coords x j) (basis j))) V.zero := by
      rw [foldl_vec_eq_sumFinVec]
      have h1 : (fun j => V.smul (a * coords x j) (basis j)) =
          (fun j => V.smul a (V.smul (coords x j) (basis j))) := by
        funext j; exact V.mul_smul _ _ _
      rw [h1, sumFinVec_smul, ← foldl_vec_eq_sumFinVec, ← hexp x]
    conv => lhs; rw [hax]
    exact hcoord (fun j => a * coords x j) i
  -- Kernel subspace K ⊆ k^N
  let K : (Fin N → k) → Prop := fun u =>
    proj.toFun (sumFinVec V N (fun i => V.smul (u i) (basis i))) = W.zero
  have hK0 : K (fun _ => 0) := by
    simp only [K]
    rw [sumFinVec_eq_zero V N _ (fun _ => vec_zero_smul V _)]
    have := proj.map_smul 0 V.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
  have hKadd : ∀ u₁ u₂, K u₁ → K u₂ → K (fun i => u₁ i + u₂ i) := by
    intro u₁ u₂ h₁ h₂
    simp only [K] at h₁ h₂ ⊢
    have : (fun i => V.smul (u₁ i + u₂ i) (basis i)) =
        (fun i => V.add (V.smul (u₁ i) (basis i)) (V.smul (u₂ i) (basis i))) := by
      funext i; exact V.add_smul _ _ _
    rw [this, sumFinVec_add, proj.map_add, h₁, h₂, W.zero_add]
  have hKsmul : ∀ a u, K u → K (fun i => a * u i) := by
    intro a u hu
    simp only [K] at hu ⊢
    have : (fun i => V.smul (a * u i) (basis i)) = (fun i => V.smul a (V.smul (u i) (basis i))) := by
      funext i; exact V.mul_smul _ _ _
    rw [this, sumFinVec_smul, proj.map_smul, hu, vec_smul_zero]
  obtain ⟨r, b', c', hb', _, hexp'⟩ := subspace_dual_basis N K hK0 hKadd hKsmul
  -- Projection Q : V → V killing K via Q(v) = v - ∑_p ⟨coords v, c'_p⟩ • b_p
  let bVec : Fin r → V.carrier := fun p => sumFinVec V N (fun i => V.smul (b' p i) (basis i))
  let Q : V.carrier → V.carrier := fun v =>
    V.add v (V.neg (sumFinVec V r (fun p => V.smul (sumFin N (fun j => coords v j * c' p j)) (bVec p))))
  have hQ_ker : ∀ v, proj.toFun v = W.zero → Q v = V.zero := by
    intro v hv
    have hvK : K (coords v) := by
      simp only [K, ← foldl_vec_eq_sumFinVec, ← hexp v]; exact hv
    have hsum_eq : sumFinVec V r (fun p => V.smul (sumFin N (fun j => coords v j * c' p j)) (bVec p)) = v := by
      conv => rhs; rw [hexp v, foldl_vec_eq_sumFinVec]
      have h1 : (fun p : Fin r => V.smul (sumFin N (fun j => coords v j * c' p j)) (bVec p)) =
          (fun p : Fin r => sumFinVec V N (fun i => V.smul (sumFin N (fun j => coords v j * c' p j) * b' p i) (basis i))) := by
        funext p; simp only [bVec, ← sumFinVec_smul]
        apply sumFinVec_congr; intro i; exact (V.mul_smul _ _ _).symm
      rw [h1]
      have hswap : ∀ (a b : Nat) (F : Fin a → Fin b → V.carrier),
          sumFinVec V a (fun p => sumFinVec V b (fun i => F p i)) =
          sumFinVec V b (fun i => sumFinVec V a (fun p => F p i)) := by
        intro a b
        induction a with
        | zero => intro _; simp only [sumFinVec]; exact (sumFinVec_eq_zero V b _ (fun _ => rfl)).symm
        | succ a' ih => intro F; simp only [sumFinVec, ih, ← sumFinVec_add]
      rw [hswap r N]
      apply sumFinVec_congr; intro i
      rw [sumFinVec_smul_sum, ← hexp' (coords v) hvK i]
    simp only [Q, hsum_eq, V.add_neg_cancel]
  have hproj_Q : ∀ v, proj.toFun (Q v) = proj.toFun v := by
    intro v
    have hneg : ∀ x, proj.toFun (V.neg x) = W.neg (proj.toFun x) := by
      intro x
      have h0 : W.add (proj.toFun x) (proj.toFun (V.neg x)) = W.zero := by
        rw [← proj.map_add, V.add_neg_cancel]
        have := proj.map_smul 0 V.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
      have h1 : W.add (W.neg (proj.toFun x)) (W.add (proj.toFun x) (proj.toFun (V.neg x))) =
          W.add (W.neg (proj.toFun x)) W.zero := congrArg (W.add _) h0
      rw [← W.add_assoc, W.add_comm (W.neg _) (proj.toFun x), W.add_neg_cancel, W.zero_add,
          vec_sub_eq_add_neg] at h1
      exact h1
    have hmap : ∀ (t : Nat) (h : Fin t → V.carrier),
        proj.toFun (sumFinVec V t h) = sumFinVec W t (fun i => proj.toFun (h i)) := by
      intro t
      induction t with
      | zero =>
          intro _; simp only [sumFinVec]
          have := proj.map_smul 0 V.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
      | succ t' iht => intro h; simp only [sumFinVec, proj.map_add, iht]
    simp only [Q, proj.map_add, hneg, hmap]
    have hz : sumFinVec W r (fun p => proj.toFun (V.smul (sumFin N (fun j => coords v j * c' p j)) (bVec p))) = W.zero := by
      apply sumFinVec_eq_zero; intro p
      rw [proj.map_smul, hb' p, vec_smul_zero]
    rw [hz]
    have hneg0 : W.neg W.zero = W.zero := by
      have := W.add_neg_cancel W.zero; rwa [W.zero_add] at this
    rw [hneg0, vec_sub_eq_add_neg]
  have hQ_add : ∀ x y, Q (V.add x y) = V.add (Q x) (Q y) := by
    intro x y
    have hneg_add : ∀ a b : V.carrier, V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := by
      intro a b
      have h0 : V.add (V.add a b) (V.add (V.neg a) (V.neg b)) = V.zero := by
        rw [V.add_assoc, ← V.add_assoc b, V.add_comm b (V.neg a), V.add_assoc (V.neg a),
            V.add_neg_cancel, vec_sub_eq_add_neg, V.add_neg_cancel]
      have h1 := congrArg (V.add (V.neg (V.add a b))) h0
      rw [← V.add_assoc, V.add_comm (V.neg _) (V.add a b), V.add_neg_cancel, V.zero_add,
          vec_sub_eq_add_neg] at h1
      exact h1.symm
    simp only [Q]
    have h1 : (fun p => V.smul (sumFin N (fun j => coords (V.add x y) j * c' p j)) (bVec p)) =
        (fun p => V.add (V.smul (sumFin N (fun j => coords x j * c' p j)) (bVec p))
                        (V.smul (sumFin N (fun j => coords y j * c' p j)) (bVec p))) := by
      funext p
      have : (fun j => coords (V.add x y) j * c' p j) =
          (fun j => coords x j * c' p j + coords y j * c' p j) := by funext j; rw [hcoord_add, add_mul]
      rw [this, sumFin_add, V.add_smul]
    rw [h1, sumFinVec_add, hneg_add]
    rw [V.add_assoc, ← V.add_assoc y, V.add_comm y (V.neg _), V.add_assoc, ← V.add_assoc]
  have hQ_smul : ∀ a x, Q (V.smul a x) = V.smul a (Q x) := by
    intro a x
    have hneg_smul : ∀ u : V.carrier, V.neg (V.smul a u) = V.smul a (V.neg u) := by
      intro u
      have h0 : V.add (V.smul a u) (V.smul a (V.neg u)) = V.zero := by
        rw [← V.smul_add, V.add_neg_cancel, vec_smul_zero]
      have h1 := congrArg (V.add (V.neg (V.smul a u))) h0
      rw [← V.add_assoc, V.add_comm (V.neg _) (V.smul a u), V.add_neg_cancel, V.zero_add,
          vec_sub_eq_add_neg] at h1
      exact h1.symm
    simp only [Q]
    have h1 : (fun p => V.smul (sumFin N (fun j => coords (V.smul a x) j * c' p j)) (bVec p)) =
        (fun p => V.smul a (V.smul (sumFin N (fun j => coords x j * c' p j)) (bVec p))) := by
      funext p
      have : (fun j => coords (V.smul a x) j * c' p j) = (fun j => a * (coords x j * c' p j)) := by
        funext j; rw [hcoord_smul, mul_assoc]
      rw [this, sumFin_smul_left, V.mul_smul]
    rw [h1, sumFinVec_smul, hneg_smul, ← V.smul_add]
  have hQ_eq : ∀ x y, proj.toFun x = proj.toFun y → Q x = Q y := by
    intro x y hxy
    have hsub : proj.toFun (V.add x (V.neg y)) = W.zero := by
      have hneg : proj.toFun (V.neg y) = W.neg (proj.toFun y) := by
        have h0 : W.add (proj.toFun y) (proj.toFun (V.neg y)) = W.zero := by
          rw [← proj.map_add, V.add_neg_cancel]
          have := proj.map_smul 0 V.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
        have h1 := congrArg (W.add (W.neg (proj.toFun y))) h0
        rw [← W.add_assoc, W.add_comm (W.neg _) (proj.toFun y), W.add_neg_cancel, W.zero_add,
            vec_sub_eq_add_neg] at h1
        exact h1
      rw [proj.map_add, hneg, hxy, W.add_neg_cancel]
    have hq0 := hQ_ker (V.add x (V.neg y)) hsub
    have hneg_Q : Q (V.neg y) = V.neg (Q y) := by
      have h0 : V.add (Q y) (Q (V.neg y)) = V.zero := by
        rw [← hQ_add, V.add_neg_cancel]
        have := hQ_smul 0 V.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
      have h1 := congrArg (V.add (V.neg (Q y))) h0
      rw [← V.add_assoc, V.add_comm (V.neg _) (Q y), V.add_neg_cancel, V.zero_add,
          vec_sub_eq_add_neg] at h1
      exact h1
    rw [hQ_add, hneg_Q] at hq0
    have h1 := congrArg (fun t => V.add t (Q y)) hq0
    rw [V.add_assoc, V.add_comm (V.neg (Q y)) (Q y), V.add_neg_cancel, vec_sub_eq_add_neg,
        V.zero_add] at h1
    exact h1
  let sec : LinMap W V := {
    toFun := fun w => Q (Classical.choose (hsurj w))
    map_add := fun w₁ w₂ => by
      rw [← hQ_add]
      apply hQ_eq
      rw [Classical.choose_spec (hsurj (W.add w₁ w₂)), proj.map_add,
          Classical.choose_spec (hsurj w₁), Classical.choose_spec (hsurj w₂)]
    map_smul := fun a w => by
      rw [← hQ_smul]
      apply hQ_eq
      rw [Classical.choose_spec (hsurj (W.smul a w)), proj.map_smul,
          Classical.choose_spec (hsurj w)]
  }
  refine ⟨sec, fun w => ?_⟩
  simp only [sec, hproj_Q, Classical.choose_spec (hsurj w)]

/-! ### Part 4b: Explicit Matrix-Unit Decomposition `E_2(swapYB k) ≅ M_3(k) × M_1(k)` for `1 + 1 ≠ 0` -/

private def t00 : Fin 2 → Fin 2 := fun _ => 0
private def t01 : Fin 2 → Fin 2 := fun i => if i.val = 0 then 0 else 1
private def t10 : Fin 2 → Fin 2 := fun i => if i.val = 0 then 1 else 0
private def t11 : Fin 2 → Fin 2 := fun _ => 1

private theorem tuple2_cases (I : Fin 2 → Fin 2) :
    I = t00 ∨ I = t01 ∨ I = t10 ∨ I = t11 := by
  rcases h0 : I 0 with ⟨a, ha⟩
  rcases h1 : I 1 with ⟨b, hb⟩
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · left; funext i; rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1
  · right; left; funext i; rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1
  · right; right; left; funext i; rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1
  · right; right; right; funext i; rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1

private theorem t2_ne :
    t00 ≠ t01 ∧ t00 ≠ t10 ∧ t00 ≠ t11 ∧
    t01 ≠ t00 ∧ t01 ≠ t10 ∧ t01 ≠ t11 ∧
    t10 ≠ t00 ∧ t10 ≠ t01 ∧ t10 ≠ t11 ∧
    t11 ≠ t00 ∧ t11 ≠ t01 ∧ t11 ≠ t10 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem sumTuple22 {k : Type} [Field k] (f : (Fin 2 → Fin 2) → k) :
    sumTuple 2 2 f = f t00 + f t01 + (f t10 + f t11) := by
  simp only [sumTuple, sumFin, zero_add]
  have h00 : tupleCons (Fin.last 0).castSucc (tupleCons (Fin.last 0).castSucc (fun i => Fin.elim0 i)) = t00 := by
    funext i; rcases i with ⟨i, hi⟩; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have h01 : tupleCons (Fin.last 0).castSucc (tupleCons (Fin.last 1) (fun i => Fin.elim0 i)) = t01 := by
    funext i; rcases i with ⟨i, hi⟩; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have h10 : tupleCons (Fin.last 1) (tupleCons (Fin.last 0).castSucc (fun i => Fin.elim0 i)) = t10 := by
    funext i; rcases i with ⟨i, hi⟩; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have h11 : tupleCons (Fin.last 1) (tupleCons (Fin.last 1) (fun i => Fin.elim0 i)) = t11 := by
    funext i; rcases i with ⟨i, hi⟩; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  rw [h00, h01, h10, h11]

private def swapMat2 {k : Type} [Field k] : MatT k 2 2 :=
  localMat (swapYB k).mat 0 (by omega)

private theorem swapMat2_eq {k : Type} [Field k] (I J : Fin 2 → Fin 2) :
    swapMat2 (k := k) I J = kronecker (I 0) (J 1) * kronecker (I 1) (J 0) := by
  simp only [swapMat2, localMat, swapYB]
  rw [if_pos (fun r hr0 hr1 => by rcases r with ⟨r, hr⟩; omega)]
  rfl

private theorem comm_swap2_iff {k : Type} [Field k] (A : MatT k 2 2) :
    (∀ w : BraidWord 2, matMul A (ybWordMat (swapYB k) 2 w) = matMul (ybWordMat (swapYB k) 2 w) A) ↔
    matMul A swapMat2 = matMul swapMat2 A := by
  constructor
  · intro h; exact h (.gen 0 (by omega))
  · intro h w
    induction w with
    | nil => simp only [ybWordMat, matMul_id_left, matMul_id_right]
    | gen i hi =>
        have hi0 : i = 0 := by omega
        subst hi0; exact h
    | invGen i hi =>
        have hi0 : i = 0 := by omega
        subst hi0; exact h
    | comp w₁ w₂ ih₁ ih₂ =>
        simp only [ybWordMat]
        rw [← matMul_assoc, ih₁, matMul_assoc, ih₂, ← matMul_assoc]

private theorem swap2_comm_entries {k : Type} [Field k] (A : MatT k 2 2) :
    matMul A swapMat2 = matMul swapMat2 A ↔
    (A t00 t01 = A t00 t10 ∧ A t01 t00 = A t10 t00 ∧
     A t11 t01 = A t11 t10 ∧ A t01 t11 = A t10 t11 ∧
     A t01 t01 = A t10 t10 ∧ A t01 t10 = A t10 t01) := by
  have hL : ∀ I J, matMul A swapMat2 I J =
      if J = t00 then A I t00 else if J = t01 then A I t10 else if J = t10 then A I t01 else A I t11 := by
    intro I J
    simp only [matMul, sumTuple22, swapMat2_eq]
    rcases tuple2_cases J with rfl | rfl | rfl | rfl <;>
      simp [t2_ne, kronecker, t00, t01, t10, t11]
  have hR : ∀ I J, matMul swapMat2 A I J =
      if I = t00 then A t00 J else if I = t01 then A t10 J else if I = t10 then A t01 J else A t11 J := by
    intro I J
    simp only [matMul, sumTuple22, swapMat2_eq]
    rcases tuple2_cases I with rfl | rfl | rfl | rfl <;>
      simp [t2_ne, kronecker, t00, t01, t10, t11]
  constructor
  · intro h
    have h00_01 := congrFun (congrFun h t00) t01
    have h01_00 := congrFun (congrFun h t01) t00
    have h11_01 := congrFun (congrFun h t11) t01
    have h01_11 := congrFun (congrFun h t01) t11
    have h01_01 := congrFun (congrFun h t01) t01
    have h01_10 := congrFun (congrFun h t01) t10
    rw [hL, hR] at h00_01 h01_00 h11_01 h01_11 h01_01 h01_10
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [t2_ne] using h00_01.symm
    · simpa [t2_ne] using h01_00
    · simpa [t2_ne] using h11_01.symm
    · simpa [t2_ne] using h01_11
    · simpa [t2_ne] using h01_10
    · simpa [t2_ne] using h01_01
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    funext I J
    rw [hL, hR]
    rcases tuple2_cases I with rfl | rfl | rfl | rfl <;>
      rcases tuple2_cases J with rfl | rfl | rfl | rfl <;>
      simp [t2_ne, h1, h2, h3, h4, h5, h6]

/-- Explicit matrix units of `E_2(swapYB k) ≅ M_3(k) × M_1(k)` when `1 + 1 ≠ 0`. -/
private def symUnit {k : Type} [Field k] (a b : Fin 3) : CentralizerElem (swapYB k) 2 :=
  let inv2 : k := (1 + 1 : k)⁻¹
  let u : Fin 3 → (Fin 2 → Fin 2) → k := fun r I =>
    match r.val with
    | 0 => kronecker I t00
    | 1 => kronecker I t01 + kronecker I t10
    | _ => kronecker I t11
  let v : Fin 3 → (Fin 2 → Fin 2) → k := fun r J =>
    match r.val with
    | 0 => kronecker J t00
    | 1 => inv2 * (kronecker J t01 + kronecker J t10)
    | _ => kronecker J t11
  { mat := fun I J => u a I * v b J
    comm := (comm_swap2_iff _).mpr ((swap2_comm_entries _).mpr (by
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
        simp [u, v, kronecker, t2_ne])) }

private def antiUnit {k : Type} [Field k] : CentralizerElem (swapYB k) 2 :=
  let inv2 : k := (1 + 1 : k)⁻¹
  { mat := fun I J => inv2 * (kronecker I t01 - kronecker I t10) * (kronecker J t01 - kronecker J t10)
    comm := (comm_swap2_iff _).mpr ((swap2_comm_entries _).mpr (by
      simp [kronecker, t2_ne, k_sub_zero])) }

private theorem symUnit_mul {k : Type} [Field k] (h2 : (1 + 1 : k) ≠ 0) (a b c e : Fin 3) :
    centMul (symUnit (k := k) a b) (symUnit c e) =
    centSmul (kronecker b c) (symUnit a e) := by
  have h2inv : (1 + 1 : k)⁻¹ + (1 + 1 : k)⁻¹ = 1 := by
    rw [← two_mul, ← one_add_one_eq_two, mul_inv_cancel₀ h2]
  apply cent_eq; funext I J
  simp only [centMul, centSmul, matMul, sumTuple22, symUnit]
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩; rcases e with ⟨e, he⟩
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  have he' : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases hb' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
    simp [kronecker, t2_ne]
  · rw [← add_mul, ← mul_add, h2inv, mul_one]

private theorem antiUnit_mul_anti {k : Type} [Field k] (h2 : (1 + 1 : k) ≠ 0) :
    centMul (antiUnit (k := k)) antiUnit = antiUnit := by
  have h2inv : (1 + 1 : k)⁻¹ + (1 + 1 : k)⁻¹ = 1 := by
    rw [← two_mul, ← one_add_one_eq_two, mul_inv_cancel₀ h2]
  apply cent_eq; funext I J
  simp only [centMul, matMul, sumTuple22, antiUnit]
  simp only [kronecker, t2_ne, ite_true, ite_false, k_sub_zero, k_zero_sub,
             mul_zero, zero_mul, zero_add, add_zero, mul_one,
             mul_neg, neg_mul, neg_neg]
  have h22 : ∀ x y : k,
      (1 + 1 : k)⁻¹ * x * ((1 + 1 : k)⁻¹ * y) + (1 + 1 : k)⁻¹ * x * ((1 + 1 : k)⁻¹ * y) =
      (1 + 1 : k)⁻¹ * x * y := fun x y => by
    rw [← mul_add, ← add_mul, h2inv, one_mul]
  exact h22 _ _

private theorem symUnit_mul_anti {k : Type} [Field k] (a b : Fin 3) :
    centMul (symUnit (k := k) a b) antiUnit = centZeroElem (swapYB k) 2 := by
  apply cent_eq; funext I J
  simp only [centMul, matMul, sumTuple22, symUnit, antiUnit, centZeroElem]
  rcases b with ⟨b, hb⟩
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases hb' with rfl | rfl | rfl <;>
    simp [kronecker, t2_ne, k_sub_zero, mul_neg, neg_mul, add_neg_cancel]

private theorem antiUnit_mul_sym {k : Type} [Field k] (a b : Fin 3) :
    centMul antiUnit (symUnit (k := k) a b) = centZeroElem (swapYB k) 2 := by
  apply cent_eq; funext I J
  simp only [centMul, matMul, sumTuple22, symUnit, antiUnit, centZeroElem]
  rcases a with ⟨a, ha⟩
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;>
    simp [kronecker, t2_ne, k_sub_zero, mul_neg, neg_mul, add_neg_cancel]

private theorem cent_swap2_expand {k : Type} [Field k] (h2 : (1 + 1 : k) ≠ 0)
    (f : CentralizerElem (swapYB k) 2) :
    ∃ (coeffS : Fin 3 → Fin 3 → k) (coeffA : k),
      f = centAdd
        (centAdd
          (centAdd (centSmul (coeffS 0 0) (symUnit 0 0)) (centSmul (coeffS 0 1) (symUnit 0 1)))
          (centAdd (centSmul (coeffS 0 2) (symUnit 0 2))
            (centAdd (centSmul (coeffS 1 0) (symUnit 1 0)) (centSmul (coeffS 1 1) (symUnit 1 1)))))
        (centAdd
          (centAdd (centSmul (coeffS 1 2) (symUnit 1 2)) (centSmul (coeffS 2 0) (symUnit 2 0)))
          (centAdd (centSmul (coeffS 2 1) (symUnit 2 1))
            (centAdd (centSmul (coeffS 2 2) (symUnit 2 2)) (centSmul coeffA antiUnit)))) := by
  have h2inv : (1 + 1 : k) * (1 + 1 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hcancel : ∀ x : k, x = (1 + 1 : k) * x * (1 + 1 : k)⁻¹ := fun x => by
    rw [mul_comm (1 + 1) x, mul_assoc, h2inv, mul_one]
  have hplus : ∀ x y : k, x = (x + y) * (1 + 1 : k)⁻¹ + (x - y) * (1 + 1 : k)⁻¹ := fun x y => by
    rw [← add_mul, sub_eq_add_neg, add_assoc, ← add_assoc y x (-y), add_comm y x,
        add_assoc x y (-y), add_neg_cancel, add_zero, ← two_mul, ← one_add_one_eq_two,
        mul_comm (1 + 1), mul_assoc, h2inv, mul_one]
  have hminus : ∀ x y : k, y = (x + y) * (1 + 1 : k)⁻¹ + -((x - y) * (1 + 1 : k)⁻¹) := fun x y => by
    rw [← neg_mul, ← add_mul, sub_eq_add_neg, k_neg_add, neg_neg,
        add_assoc x y (-x + y), ← add_assoc y (-x) y, add_comm y (-x),
        add_assoc (-x) y y, ← add_assoc x (-x) (y + y),
        add_neg_cancel, zero_add, ← two_mul, ← one_add_one_eq_two,
        mul_comm (1 + 1), mul_assoc, h2inv, mul_one]
  have ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := (swap2_comm_entries f.mat).mp ((comm_swap2_iff f.mat).mp f.comm)
  let coeffS : Fin 3 → Fin 3 → k := fun a b =>
    match a.val, b.val with
    | 0, 0 => f.mat t00 t00
    | 0, 1 => (1 + 1) * f.mat t00 t01
    | 0, 2 => f.mat t00 t11
    | 1, 0 => f.mat t01 t00
    | 1, 1 => f.mat t01 t01 + f.mat t01 t10
    | 1, 2 => f.mat t01 t11
    | 2, 0 => f.mat t11 t00
    | 2, 1 => (1 + 1) * f.mat t11 t01
    | _, _ => f.mat t11 t11
  let coeffA : k := f.mat t01 t01 - f.mat t01 t10
  refine ⟨coeffS, coeffA, ?_⟩
  apply cent_eq; funext I J
  simp only [centAdd, centSmul, symUnit, antiUnit, coeffS, coeffA]
  rcases tuple2_cases I with rfl | rfl | rfl | rfl <;>
    rcases tuple2_cases J with rfl | rfl | rfl | rfl <;>
    simp [kronecker, t2_ne, k_sub_zero, mul_neg, hc1, hc2, hc3, hc4, hc5, hc6]
  · exact hcancel _
  · exact hcancel _
  · exact hplus _ _
  · exact hminus _ _
  · exact hminus _ _
  · exact hplus _ _
  · exact hcancel _
  · exact hcancel _

private theorem centOne_swap2_decomp {k : Type} [Field k] (h2 : (1 + 1 : k) ≠ 0) :
    centOne (Y := swapYB k) (n := 2) =
    centAdd (centAdd (symUnit 0 0) (centAdd (symUnit 1 1) (symUnit 2 2))) antiUnit := by
  have h2inv' : (1 + 1 : k)⁻¹ + (1 + 1 : k)⁻¹ = 1 := by
    rw [← two_mul, ← one_add_one_eq_two, mul_inv_cancel₀ h2]
  apply cent_eq; funext I J
  simp only [centOne, matId, centAdd, symUnit, antiUnit]
  rcases tuple2_cases I with rfl | rfl | rfl | rfl <;>
    rcases tuple2_cases J with rfl | rfl | rfl | rfl <;>
    simp [kronecker, t2_ne, k_sub_zero, mul_neg, h2inv', add_neg_cancel]

private theorem part4b_swap2_semisimple (k : Type) [Field k] (h2 : (1 + 1 : k) ≠ 0) :
    IsSemisimpleCent (swapYB k) 2 ∧
    ∀ (M : CentMod (swapYB k) 2), IsFiniteDim M.space →
      ∃ r : Nat, IsDirectSummand M (directSumMod (tautMod (swapYB k) 2) r) := by
  have hss : IsSemisimpleCent (swapYB k) 2 := by
    have hact_zero : ∀ (M : CentMod (swapYB k) 2) (x : M.space.carrier),
        M.act (centZeroElem (swapYB k) 2) x = M.space.zero := by
      intro M x
      have h0 : centZeroElem (swapYB k) 2 = centSmul 0 centOne := by
        apply cent_eq; funext I J; simp [centZeroElem, centSmul]
      rw [h0, M.act_smul_elem, vec_zero_smul]
    -- Helper: average a k-linear map T : M → N into an E_2-linear map using the matrix units!
    let avgMap : ∀ {M N : CentMod (swapYB k) 2} (T : LinMap M.space N.space),
        CentModHom M N := fun {M N} T => {
      toLin := {
        toFun := fun x =>
          N.space.add
            (sumFinVec N.space 3 (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) x)))))
            (N.act antiUnit (T.toFun (M.act antiUnit x)))
        map_add := fun x y => by
          have h1 : (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) (M.space.add x y))))) =
              (fun a => N.space.add
                (N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) x))))
                (N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) y))))) := by
            funext a; rw [M.act_add_vec, T.map_add, N.act_add_vec, N.act_add_vec]
          rw [h1, sumFinVec_add, M.act_add_vec, T.map_add, N.act_add_vec]
          have h4 : ∀ a b c d : N.space.carrier,
              N.space.add (N.space.add a b) (N.space.add c d) =
              N.space.add (N.space.add a c) (N.space.add b d) := fun a b c d => by
            rw [N.space.add_assoc, ← N.space.add_assoc b c d, N.space.add_comm b c,
                N.space.add_assoc c b d, ← N.space.add_assoc]
          exact h4 _ _ _ _
        map_smul := fun c x => by
          have h1 : (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) (M.space.smul c x))))) =
              (fun a => N.space.smul c
                (N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) x))))) := by
            funext a; rw [M.act_smul_vec, T.map_smul, N.act_smul_vec, N.act_smul_vec]
          rw [h1, sumFinVec_smul, M.act_smul_vec, T.map_smul, N.act_smul_vec, N.space.smul_add]
      }
      map_act := fun f x => by
        have hS : ∀ (b c : Fin 3),
            N.space.add
              (sumFinVec N.space 3 (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) (M.act (symUnit b c) x))))))
              (N.act antiUnit (T.toFun (M.act antiUnit (M.act (symUnit b c) x)))) =
            N.act (symUnit b c)
              (N.space.add
                (sumFinVec N.space 3 (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) x)))))
                (N.act antiUnit (T.toFun (M.act antiUnit x)))) := by
          intro b c
          have hL_anti : N.act antiUnit (T.toFun (M.act antiUnit (M.act (symUnit b c) x))) = N.space.zero := by
            rw [← M.act_mul, antiUnit_mul_sym, hact_zero]
            have hT0 : T.toFun M.space.zero = N.space.zero := by
              have := T.map_smul 0 M.space.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
            rw [hT0]
            have := N.act_smul_vec antiUnit 0 N.space.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
          have hR_anti : N.act (symUnit b c) (N.act antiUnit (T.toFun (M.act antiUnit x))) = N.space.zero := by
            rw [← N.act_mul, symUnit_mul_anti, hact_zero]
          rw [hL_anti, N.space.add_comm _ N.space.zero, N.space.zero_add,
              N.act_add_vec, hR_anti, N.space.add_comm _ N.space.zero, N.space.zero_add]
          have hL_sym : sumFinVec N.space 3 (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) (M.act (symUnit b c) x))))) =
              N.act (symUnit b 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 c) x))) := by
            have h1 : (fun a : Fin 3 => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) (M.act (symUnit b c) x))))) =
                (fun a : Fin 3 => if b = a then N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 c) x))) else N.space.zero) := by
              funext a
              rw [← M.act_mul, symUnit_mul h2, M.act_smul_elem, T.map_smul, N.act_smul_vec, N.act_smul_vec]
              simp only [kronecker]
              by_cases hab : b = a
              · rw [if_pos hab.symm, if_pos hab, N.space.one_smul]
              · rw [if_neg (fun h => hab h.symm), if_neg hab, vec_zero_smul]
            rw [h1, sumFinVec_ite_eq]
          have hR_sym : N.act (symUnit b c)
              (sumFinVec N.space 3 (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) x))))) =
              N.act (symUnit b 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 c) x))) := by
            let U : LinMap N.space N.space := ⟨fun y => N.act (symUnit b c) y, N.act_add_vec _, N.act_smul_vec _⟩
            have hmap : ∀ (t : Nat) (h : Fin t → N.space.carrier),
                U.toFun (sumFinVec N.space t h) = sumFinVec N.space t (fun i => U.toFun (h i)) := by
              intro t; induction t with
              | zero =>
                  intro _; simp only [sumFinVec]
                  have := U.map_smul 0 N.space.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
              | succ t' iht => intro h; simp only [sumFinVec, U.map_add, iht]
            change U.toFun _ = _
            rw [hmap]
            have h1 : (fun a : Fin 3 => U.toFun (N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) x))))) =
                (fun a : Fin 3 => if c = a then N.act (symUnit b 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) x))) else N.space.zero) := by
              funext a; simp only [U]
              rw [← N.act_mul, symUnit_mul h2, N.act_smul_elem]
              simp only [kronecker]
              by_cases hca : c = a
              · rw [if_pos hca, if_pos hca, N.space.one_smul]
              · rw [if_neg hca, if_neg hca, vec_zero_smul]
            rw [h1, sumFinVec_ite_eq]
          rw [hL_sym, hR_sym]
        have hA :
            N.space.add
              (sumFinVec N.space 3 (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) (M.act antiUnit x))))))
              (N.act antiUnit (T.toFun (M.act antiUnit (M.act antiUnit x)))) =
            N.act antiUnit
              (N.space.add
                (sumFinVec N.space 3 (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) x)))))
                (N.act antiUnit (T.toFun (M.act antiUnit x)))) := by
          have hL0 : sumFinVec N.space 3 (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) (M.act antiUnit x))))) = N.space.zero := by
            apply sumFinVec_eq_zero; intro a
            rw [← M.act_mul, symUnit_mul_anti, hact_zero]
            have hT0 : T.toFun M.space.zero = N.space.zero := by
              have := T.map_smul 0 M.space.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
            rw [hT0]
            have h1 := N.act_smul_vec (symUnit 0 0) 0 N.space.zero; rw [vec_zero_smul, vec_zero_smul] at h1; rw [h1]
            have h2' := N.act_smul_vec (symUnit a 0) 0 N.space.zero; rw [vec_zero_smul, vec_zero_smul] at h2'; exact h2'
          have hR0 : N.act antiUnit (sumFinVec N.space 3 (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) x))))) = N.space.zero := by
            let U : LinMap N.space N.space := ⟨fun y => N.act antiUnit y, N.act_add_vec _, N.act_smul_vec _⟩
            have hmap : ∀ (t : Nat) (h : Fin t → N.space.carrier),
                U.toFun (sumFinVec N.space t h) = sumFinVec N.space t (fun i => U.toFun (h i)) := by
              intro t; induction t with
              | zero =>
                  intro _; simp only [sumFinVec]
                  have := U.map_smul 0 N.space.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
              | succ t' iht => intro h; simp only [sumFinVec, U.map_add, iht]
            change U.toFun _ = _
            rw [hmap]
            apply sumFinVec_eq_zero; intro a; simp only [U]
            rw [← N.act_mul, antiUnit_mul_sym, hact_zero]
          rw [hL0, N.space.zero_add, N.act_add_vec, hR0, N.space.zero_add,
              ← M.act_mul, antiUnit_mul_anti h2, ← N.act_mul, antiUnit_mul_anti h2]
        -- Combine by linearity from cent_swap2_expand
        obtain ⟨cS, cA, hf⟩ := cent_swap2_expand h2 f
        let avgFn : M.space.carrier → N.space.carrier := fun y =>
          N.space.add
            (sumFinVec N.space 3 (fun a => N.act (symUnit a 0) (N.act (symUnit 0 0) (T.toFun (M.act (symUnit 0 a) y)))))
            (N.act antiUnit (T.toFun (M.act antiUnit y)))
        have havg_add : ∀ y₁ y₂, avgFn (M.space.add y₁ y₂) = N.space.add (avgFn y₁) (avgFn y₂) := by
          intro y₁ y₂
          simp only [avgFn, sumFinVec_add, M.act_add_vec, T.map_add, N.act_add_vec]
          have h4 : ∀ a b c d : N.space.carrier,
              N.space.add (N.space.add a b) (N.space.add c d) =
              N.space.add (N.space.add a c) (N.space.add b d) := fun a b c d => by
            rw [N.space.add_assoc, ← N.space.add_assoc b c d, N.space.add_comm b c,
                N.space.add_assoc c b d, ← N.space.add_assoc]
          exact h4 _ _ _ _
        have havg_smul : ∀ c y, avgFn (M.space.smul c y) = N.space.smul c (avgFn y) := by
          intro c y
          simp only [avgFn, sumFinVec_smul, M.act_smul_vec, T.map_smul, N.act_smul_vec, N.space.smul_add]
        have hlin_add : ∀ g₁ g₂, avgFn (M.act g₁ x) = N.act g₁ (avgFn x) →
            avgFn (M.act g₂ x) = N.act g₂ (avgFn x) →
            avgFn (M.act (centAdd g₁ g₂) x) = N.act (centAdd g₁ g₂) (avgFn x) := by
          intro g₁ g₂ h1 h2; rw [M.act_add_elem, havg_add, h1, h2, ← N.act_add_elem]
        have hlin_smul : ∀ c g, avgFn (M.act g x) = N.act g (avgFn x) →
            avgFn (M.act (centSmul c g) x) = N.act (centSmul c g) (avgFn x) := by
          intro c g h1; rw [M.act_smul_elem, havg_smul, h1, ← N.act_smul_elem]
        change avgFn (M.act f x) = N.act f (avgFn x)
        rw [hf]
        exact hlin_add _ _
          (hlin_add _ _
            (hlin_add _ _ (hlin_smul _ _ (hS 0 0)) (hlin_smul _ _ (hS 0 1)))
            (hlin_add _ _ (hlin_smul _ _ (hS 0 2))
              (hlin_add _ _ (hlin_smul _ _ (hS 1 0)) (hlin_smul _ _ (hS 1 1)))))
          (hlin_add _ _
            (hlin_add _ _ (hlin_smul _ _ (hS 1 2)) (hlin_smul _ _ (hS 2 0)))
            (hlin_add _ _ (hlin_smul _ _ (hS 2 1))
              (hlin_add _ _ (hlin_smul _ _ (hS 2 2)) (hlin_smul _ _ hA))))
    }
    constructor
    · intro S P hP inc hinj
      obtain ⟨rLin, hrLin⟩ := vec_lin_retraction hP inc.toLin hinj
      refine ⟨avgMap rLin, fun s => ?_⟩
      simp only [avgMap]
      have h1 : ∀ a : Fin 3,
          S.act (symUnit a 0) (S.act (symUnit 0 0) (rLin.toFun (P.act (symUnit 0 a) (inc.toLin.toFun s)))) =
          S.act (symUnit a a) s := by
        intro a
        rw [← inc.map_act, hrLin, ← S.act_mul, symUnit_mul h2 a 0 0 0]
        simp only [kronecker, ite_true, S.act_smul_elem, S.space.one_smul]
        rw [← S.act_mul, symUnit_mul h2 a 0 0 a]
        simp only [kronecker, ite_true, S.act_smul_elem, S.space.one_smul]
      have h2' : S.act antiUnit (rLin.toFun (P.act antiUnit (inc.toLin.toFun s))) = S.act antiUnit s := by
        rw [← inc.map_act, hrLin, ← S.act_mul, antiUnit_mul_anti h2]
      simp only [h1, h2', sumFinVec, S.space.zero_add]
      change S.space.add (S.space.add (S.space.add (S.act (symUnit 0 0) s) (S.act (symUnit 1 1) s)) (S.act (symUnit 2 2) s)) (S.act antiUnit s) = s
      rw [← S.act_add_elem, ← S.act_add_elem, ← S.act_add_elem]
      have hsum1 : centAdd (centAdd (centAdd (symUnit (k := k) 0 0) (symUnit 1 1)) (symUnit 2 2)) antiUnit =
          centOne := by
        rw [centOne_swap2_decomp h2]
        apply cent_eq; funext I J; simp only [centAdd, add_assoc]
      rw [hsum1, S.act_one]
    · intro S M hS proj hsurj
      obtain ⟨sLin, hsLin⟩ := vec_lin_section hS proj.toLin hsurj
      refine ⟨avgMap sLin, fun m => ?_⟩
      simp only [avgMap]
      have hmap : ∀ (t : Nat) (h : Fin t → S.space.carrier),
          proj.toLin.toFun (sumFinVec S.space t h) = sumFinVec M.space t (fun i => proj.toLin.toFun (h i)) := by
        intro t; induction t with
        | zero =>
            intro _; simp only [sumFinVec]
            have := proj.toLin.map_smul 0 S.space.zero; rw [vec_zero_smul, vec_zero_smul] at this; exact this
        | succ t' iht => intro h; simp only [sumFinVec, proj.toLin.map_add, iht]
      rw [proj.toLin.map_add, hmap]
      have h1 : ∀ a : Fin 3,
          proj.toLin.toFun (S.act (symUnit a 0) (S.act (symUnit 0 0) (sLin.toFun (M.act (symUnit 0 a) m)))) =
          M.act (symUnit a a) m := by
        intro a
        rw [proj.map_act, proj.map_act, hsLin, ← M.act_mul, symUnit_mul h2 a 0 0 0]
        simp only [kronecker, ite_true, M.act_smul_elem, M.space.one_smul]
        rw [← M.act_mul, symUnit_mul h2 a 0 0 a]
        simp only [kronecker, ite_true, M.act_smul_elem, M.space.one_smul]
      have h2' : proj.toLin.toFun (S.act antiUnit (sLin.toFun (M.act antiUnit m))) = M.act antiUnit m := by
        rw [proj.map_act, hsLin, ← M.act_mul, antiUnit_mul_anti h2]
      simp only [h1, h2', sumFinVec, M.space.zero_add]
      change M.space.add (M.space.add (M.space.add (M.act (symUnit 0 0) m) (M.act (symUnit 1 1) m)) (M.act (symUnit 2 2) m)) (M.act antiUnit m) = m
      rw [← M.act_add_elem, ← M.act_add_elem, ← M.act_add_elem]
      have hsum1 : centAdd (centAdd (centAdd (symUnit (k := k) 0 0) (symUnit 1 1)) (symUnit 2 2)) antiUnit =
          centOne := by
        rw [centOne_swap2_decomp h2]
        apply cent_eq; funext I J; simp only [centAdd, add_assoc]
      rw [hsum1, M.act_one]
  exact ⟨hss, fun M hfd => part4a_semisimple_karoubi k 2 (swapYB k) 2 hss M hfd⟩

/-! ## Section 9: Part 5 — Sharp Non-Semisimple Obstruction over `F_2` -/

private theorem f2_add_self (a : F2) : a + a = 0 := by
  cases a <;> rfl

private theorem part5_f2_obstruction :
    ∃ (W₀ : CentMod (swapYB F2) 2),
      IsFiniteDim W₀.space ∧
      IsSubquotient W₀ (tautMod (swapYB F2) 2) ∧
      ∀ r : Nat, ¬ IsDirectSummand W₀ (directSumMod (tautMod (swapYB F2) 2) r) := by
  -- 1-dimensional submodule W₀ = span {e_01 + e_10} ⊂ V^{⊗ 2}
  let W₀_space : Vec F2 := {
    carrier := F2, zero := 0, add := (· + ·), neg := (- ·), smul := (· * ·),
    add_assoc := add_assoc, zero_add := zero_add, add_comm := add_comm,
    add_neg_cancel := add_neg_cancel, one_smul := one_mul, mul_smul := mul_assoc,
    smul_add := mul_add, add_smul := add_mul
  }
  have hchar_mul : ∀ (f g : CentralizerElem (swapYB F2) 2),
      (centMul f g).mat t01 t01 + (centMul f g).mat t01 t10 =
      (f.mat t01 t01 + f.mat t01 t10) * (g.mat t01 t01 + g.mat t01 t10) := by
    intro f g
    have ⟨_, hf2, _, hf4, hf5, hf6⟩ := (swap2_comm_entries f.mat).mp ((comm_swap2_iff f.mat).mp f.comm)
    have ⟨hg1, _, hg3, _, hg5, hg6⟩ := (swap2_comm_entries g.mat).mp ((comm_swap2_iff g.mat).mp g.comm)
    simp only [centMul, matMul, sumTuple22, hf2, hf4, hf5, hf6, hg1, hg3, hg5, hg6]
    cases f.mat t10 t00 <;> cases g.mat t00 t10 <;>
    cases f.mat t10 t10 <;> cases f.mat t10 t01 <;>
    cases g.mat t10 t10 <;> cases g.mat t10 t01 <;>
    cases f.mat t10 t11 <;> cases g.mat t11 t10 <;> rfl
  let W₀ : CentMod (swapYB F2) 2 := {
    space := W₀_space
    act := fun f x => (f.mat t01 t01 + f.mat t01 t10) * x
    act_add_vec := fun f x y => mul_add _ _ _
    act_smul_vec := fun f a x => by rw [← mul_assoc, mul_comm _ a, mul_assoc]
    act_add_elem := fun f g x => by
      simp only [W₀_space, centAdd]
      rw [← add_mul]; congr 1
      rw [add_assoc, ← add_assoc (g.mat t01 t01), add_comm (g.mat t01 t01) (f.mat t01 t10),
          add_assoc, ← add_assoc]
    act_smul_elem := fun a f x => by
      simp only [W₀_space, centSmul, ← mul_add, mul_assoc]
    act_one := fun x => by
      simp [centOne, matId, kronecker, t2_ne]
    act_mul := fun f g x => by
      simp only [hchar_mul, mul_assoc]
  }
  -- Finite-dimensionality of W₀
  have hfd : IsFiniteDim W₀.space := by
    refine ⟨1, fun _ => 1, fun x _ => x, ?_, ?_⟩
    · intro x; rw [foldl_vec_eq_sumFinVec]; simp [sumFinVec, W₀, W₀_space]
    · intro c i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi; rw [foldl_vec_eq_sumFinVec]; simp [sumFinVec, W₀, W₀_space]
  -- W₀ embeds into tautMod (swapYB F2) 2 via x ↦ (0, x, x, 0)
  let emb : CentModHom W₀ (tautMod (swapYB F2) 2) := {
    toLin := {
      toFun := fun x I => if I = t01 ∨ I = t10 then x else 0
      map_add := fun x y => by funext I; simp only [tautMod, W₀, W₀_space]; split <;> simp
      map_smul := fun a x => by funext I; simp only [tautMod, W₀, W₀_space]; split <;> simp
    }
    map_act := fun f x => by
      have ⟨hf1, _, hf3, _, hf5, hf6⟩ := (swap2_comm_entries f.mat).mp ((comm_swap2_iff f.mat).mp f.comm)
      funext I
      simp only [tautMod, W₀, sumTuple22]
      rcases tuple2_cases I with rfl | rfl | rfl | rfl
      · simp [t2_ne, hf1, f2_add_self]
      · simp [t2_ne, add_mul]
      · simp [t2_ne, hf5, hf6, add_mul, add_comm]
      · simp [t2_ne, hf3, f2_add_self]
  }
  let idW₀ : CentModHom W₀ W₀ := {
    toLin := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
    map_act := fun _ _ => rfl
  }
  have hsubquot : IsSubquotient W₀ (tautMod (swapYB F2) 2) := by
    refine ⟨W₀, emb, idW₀, ?_, fun x => ⟨x, rfl⟩⟩
    intro x y h
    have := congrFun h t01
    simpa [emb] using this
  -- Obstruction: W₀ is NOT a direct summand of (tautMod (swapYB F2) 2)^{⊕ r} for any r
  let e00 : CentralizerElem (swapYB F2) 2 := {
    mat := fun I J => kronecker I t00 * kronecker J t00
    comm := (comm_swap2_iff _).mpr ((swap2_comm_entries _).mpr (by
      simp [kronecker, show t01 ≠ t00 from by decide, show t10 ≠ t00 from by decide,
            show t11 ≠ t00 from by decide]))
  }
  let e11 : CentralizerElem (swapYB F2) 2 := {
    mat := fun I J => kronecker I t11 * kronecker J t11
    comm := (comm_swap2_iff _).mpr ((swap2_comm_entries _).mpr (by
      simp [kronecker, show t01 ≠ t11 from by decide, show t10 ≠ t11 from by decide,
            show t00 ≠ t11 from by decide]))
  }
  let sOp : CentralizerElem (swapYB F2) 2 := {
    mat := fun I J => swapMat2 I J + matId 2 2 I J
    comm := (comm_swap2_iff _).mpr ((swap2_comm_entries _).mpr (by
      simp [swapMat2_eq, matId, kronecker, t2_ne, t00, t01, t10, t11]))
  }
  let hOp : CentralizerElem (swapYB F2) 2 := {
    mat := fun I J => (kronecker I t01 + kronecker I t10) * kronecker J t00
    comm := (comm_swap2_iff _).mpr ((swap2_comm_entries _).mpr (by
      simp [kronecker, show t01 ≠ t00 from by decide, show t10 ≠ t00 from by decide,
            show t11 ≠ t00 from by decide, show t00 ≠ t01 from by decide,
            show t00 ≠ t10 from by decide, show t01 ≠ t10 from by decide,
            show t10 ≠ t01 from by decide, show t11 ≠ t01 from by decide,
            show t11 ≠ t10 from by decide]))
  }
  refine ⟨W₀, hfd, hsubquot, ?_⟩
  intro r ⟨inc, ret, hret⟩
  have h1 := hret (1 : F2)
  let x : Fin r → ((Fin 2 → Fin 2) → F2) := inc.toLin.toFun (1 : F2)
  have he00_W0 : W₀.act e00 (1 : F2) = (0 : F2) := by
    simp [W₀, e00, kronecker, show t01 ≠ t00 from by decide]
  have he11_W0 : W₀.act e11 (1 : F2) = (0 : F2) := by
    simp [W₀, e11, kronecker, show t01 ≠ t11 from by decide]
  have hsOp_W0 : W₀.act sOp (1 : F2) = (0 : F2) := by
    simp [W₀, sOp, swapMat2_eq, matId, kronecker, t2_ne, t01, t10, f2_add_self]
  have hhOp_W0 : ∀ y : F2, W₀.act hOp y = (0 : F2) := by
    intro y; simp [W₀, hOp, kronecker, show t01 ≠ t00 from by decide, show t10 ≠ t00 from by decide]
  have hx_form : ∀ j : Fin r,
      x j = (tautMod (swapYB F2) 2).act hOp (fun I => if I = t00 then x j t01 else 0) := by
    intro j
    have hx0 : (directSumMod (tautMod (swapYB F2) 2) r).act e00 x j t00 = 0 := by
      have := congrFun (congrFun (inc.map_act e00 (1 : F2)) j) t00
      rw [he00_W0] at this
      have hinc0 : inc.toLin.toFun (0 : F2) = (directSumMod (tautMod (swapYB F2) 2) r).space.zero := by
        have h0 := inc.toLin.map_smul (0 : F2) (0 : F2)
        rw [vec_zero_smul, vec_zero_smul] at h0; exact h0
      rw [hinc0] at this; exact this.symm
    have hx3 : (directSumMod (tautMod (swapYB F2) 2) r).act e11 x j t11 = 0 := by
      have := congrFun (congrFun (inc.map_act e11 (1 : F2)) j) t11
      rw [he11_W0] at this
      have hinc0 : inc.toLin.toFun (0 : F2) = (directSumMod (tautMod (swapYB F2) 2) r).space.zero := by
        have h0 := inc.toLin.map_smul (0 : F2) (0 : F2)
        rw [vec_zero_smul, vec_zero_smul] at h0; exact h0
      rw [hinc0] at this; exact this.symm
    have hxs : (directSumMod (tautMod (swapYB F2) 2) r).act sOp x j t01 = 0 := by
      have := congrFun (congrFun (inc.map_act sOp (1 : F2)) j) t01
      rw [hsOp_W0] at this
      have hinc0 : inc.toLin.toFun (0 : F2) = (directSumMod (tautMod (swapYB F2) 2) r).space.zero := by
        have h0 := inc.toLin.map_smul (0 : F2) (0 : F2)
        rw [vec_zero_smul, vec_zero_smul] at h0; exact h0
      rw [hinc0] at this; exact this.symm
    simp only [directSumMod, tautMod, sumTuple22, e00, e11, sOp, swapMat2_eq, matId, kronecker,
               t00, t01, t10, t11, ite_true, ite_false,
               show t01 ≠ t00 from by decide, show t10 ≠ t00 from by decide,
               show t11 ≠ t00 from by decide, show t00 ≠ t11 from by decide,
               show t01 ≠ t11 from by decide, show t10 ≠ t11 from by decide,
               show t01 ≠ t10 from by decide,
               zero_mul, one_mul, zero_add, add_zero] at hx0 hx3 hxs
    have hx12 : x j t01 = x j t10 := by
      cases h1' : x j t01 <;> cases h2' : x j t10 <;> simp_all <;> exact F2.noConfusion hxs
    funext I
    simp only [tautMod, sumTuple22, hOp, kronecker]
    rcases tuple2_cases I with rfl | rfl | rfl | rfl
    · simp [show t00 ≠ t01 from by decide, show t00 ≠ t10 from by decide, hx0]
    · simp [show t01 ≠ t00 from by decide, show t10 ≠ t00 from by decide,
            show t11 ≠ t00 from by decide, show t01 ≠ t10 from by decide]
    · simp [show t01 ≠ t00 from by decide, show t10 ≠ t00 from by decide,
            show t11 ≠ t00 from by decide, show t10 ≠ t01 from by decide, hx12]
    · simp [show t11 ≠ t01 from by decide, show t11 ≠ t10 from by decide, hx3]
  let y : (directSumMod (tautMod (swapYB F2) 2) r).space.carrier := fun j I => if I = t00 then x j t01 else 0
  have hx_eq : x = (directSumMod (tautMod (swapYB F2) 2) r).act hOp y := by
    funext j; exact hx_form j
  have hzero : ret.toLin.toFun x = (0 : F2) := by
    rw [hx_eq, ret.map_act, hhOp_W0]
  have hcontra : (0 : F2) = (1 : F2) := by
    rw [← hzero]; exact h1
  exact F2.noConfusion hcontra

end OMA.S_mo_340004

theorem OMA.solution : type_of% @OMA.S_mo_340004.main :=
  ⟨OMA.S_mo_340004.part1a_duality,
   OMA.S_mo_340004.part1b_rform,
   OMA.S_mo_340004.part2_comod_mod,
   OMA.S_mo_340004.part3_reconstruction,
   OMA.S_mo_340004.part4a_semisimple_karoubi,
   OMA.S_mo_340004.part4b_swap2_semisimple,
   OMA.S_mo_340004.part5_f2_obstruction⟩
