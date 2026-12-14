import OMAStatements.S_mo_468506

namespace OMA.S_mo_468506

section

universe u

/-! ## Elementary `sumNat` Identities -/

private lemma sumNat_congr {M : Type u} [AddCommMonoid M] {f g : Nat → M} :
    ∀ n : Nat, (∀ i : Nat, i < n → f i = g i) → sumNat f n = sumNat g n
  | 0, _ => rfl
  | n + 1, h => by
    unfold sumNat
    rw [sumNat_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma sumNat_zero {M : Type u} [AddCommMonoid M] :
    ∀ n : Nat, sumNat (fun _ => (0 : M)) n = 0
  | 0 => rfl
  | n + 1 => by unfold sumNat; rw [sumNat_zero n, add_zero]

private lemma sumNat_eq_zero {M : Type u} [AddCommMonoid M] {f : Nat → M} :
    ∀ n : Nat, (∀ i : Nat, i < n → f i = 0) → sumNat f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    unfold sumNat
    rw [sumNat_eq_zero n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n),
        add_zero]

private lemma sumNat_add {M : Type u} [AddCommMonoid M] (f g : Nat → M) :
    ∀ n : Nat, sumNat (fun i => f i + g i) n = sumNat f n + sumNat g n
  | 0 => by simp [sumNat]
  | n + 1 => by
    unfold sumNat
    rw [sumNat_add f g n]
    simp only [add_assoc, add_comm, add_left_comm]

private lemma sumNat_mul_left {A : Type u} [CommRing A] (c : A) (f : Nat → A) :
    ∀ n : Nat, sumNat (fun i => c * f i) n = c * sumNat f n
  | 0 => by simp [sumNat]
  | n + 1 => by
    unfold sumNat
    rw [sumNat_mul_left c f n, mul_add]

private lemma sumNat_mul_right {A : Type u} [CommRing A] (f : Nat → A) (c : A) :
    ∀ n : Nat, sumNat (fun i => f i * c) n = sumNat f n * c
  | 0 => by simp [sumNat]
  | n + 1 => by
    unfold sumNat
    rw [sumNat_mul_right f c n, add_mul]

private lemma sumNat_succ_left {M : Type u} [AddCommMonoid M] (f : Nat → M) :
    ∀ n : Nat, sumNat f (n + 1) = f 0 + sumNat (fun i => f (i + 1)) n
  | 0 => by simp [sumNat]
  | n + 1 => by
    change sumNat f (n + 1) + f (n + 1) = f 0 + (sumNat (fun i => f (i + 1)) n + f (n + 1))
    rw [sumNat_succ_left f n, add_assoc]

private lemma sumNat_comm {M : Type u} [AddCommMonoid M] (f : Nat → Nat → M) :
    ∀ m n : Nat,
      sumNat (fun i => sumNat (fun j => f i j) n) m =
        sumNat (fun j => sumNat (fun i => f i j) m) n
  | 0, n => by
    simp only [sumNat]
    exact (sumNat_zero n).symm
  | m + 1, n => by
    change sumNat (fun i => sumNat (fun j => f i j) n) m + sumNat (fun j => f m j) n =
      sumNat (fun j => sumNat (fun i => f i j) m + f m j) n
    rw [sumNat_add, sumNat_comm f m n]

private lemma sumNat_rev {M : Type u} [AddCommMonoid M] (f : Nat → M) :
    ∀ n : Nat, sumNat (fun i => f (n - i)) (n + 1) = sumNat f (n + 1)
  | 0 => by simp [sumNat]
  | n + 1 => by
    rw [sumNat_succ_left (fun i => f (n + 1 - i)) (n + 1)]
    have hsub0 : n + 1 - 0 = n + 1 := rfl
    have hshift : (fun i => f (n + 1 - (i + 1))) = (fun i => f (n - i)) := by
      funext i; exact congrArg f (Nat.succ_sub_succ n i)
    rw [hsub0, hshift, sumNat_rev f n, add_comm]
    rfl

private lemma sumNat_cauchy_assoc {A : Type u} [CommRing A] (f g h : Nat → A) :
    ∀ n : Nat,
      sumNat (fun i => sumNat (fun j => f j * g (i - j)) (i + 1) * h (n - i)) (n + 1) =
        sumNat (fun j => f j * sumNat (fun k => g k * h (n - j - k)) (n - j + 1)) (n + 1) := by
  intro n
  have hL : sumNat (fun i => sumNat (fun j => f j * g (i - j)) (i + 1) * h (n - i)) (n + 1) =
      sumNat (fun i => sumNat (fun j => if j ≤ i then f j * (g (i - j) * h (n - i)) else 0) (n + 1)) (n + 1) := by
    apply sumNat_congr (n + 1)
    intro i hi
    rw [← sumNat_mul_right]
    have hsplit : ∀ m : Nat, i < m →
        sumNat (fun j => if j ≤ i then f j * (g (i - j) * h (n - i)) else 0) m =
          sumNat (fun j => f j * g (i - j) * h (n - i)) (i + 1) := by
      intro m
      induction m with
      | zero => intro h0; omega
      | succ m ihm =>
        intro hm
        if hlt : i < m then
          change sumNat (fun j => if j ≤ i then f j * (g (i - j) * h (n - i)) else 0) m +
            (if m ≤ i then f m * (g (i - m) * h (n - i)) else 0) = _
          rw [if_neg (by omega), add_zero, ihm hlt]
        else
          have heq : m = i := by omega
          subst heq
          apply sumNat_congr (m + 1)
          intro j hj
          rw [if_pos (by omega), mul_assoc]
    exact (hsplit (n + 1) hi).symm
  rw [hL, sumNat_comm]
  apply sumNat_congr (n + 1)
  intro j hj
  rw [← sumNat_mul_left]
  have hR : ∀ (d : Nat) (h' : Nat → A) (m : Nat), j + d = m →
      sumNat (fun i => if j ≤ i then f j * (g (i - j) * h' (m - i)) else 0) (m + 1) =
        sumNat (fun k => f j * (g k * h' (m - j - k))) (d + 1) := by
    intro d
    induction d with
    | zero =>
      intro h' m hjm
      have heq : m = j := by omega
      subst heq
      have hpre : sumNat (fun i => if m ≤ i then f m * (g (i - m) * h' (m - i)) else 0) m = 0 :=
        sumNat_eq_zero m (fun i hi => if_neg (by omega))
      change sumNat (fun i => if m ≤ i then f m * (g (i - m) * h' (m - i)) else 0) m +
        (if m ≤ m then f m * (g (m - m) * h' (m - m)) else 0) =
        0 + f m * (g 0 * h' (m - m - 0))
      rw [hpre, if_pos (Nat.le_refl m)]
      have h0 : m - m = 0 := by omega
      rw [h0]
    | succ d ihd =>
      intro h' m hjm
      have hsub : m = (j + d) + 1 := by omega
      change sumNat (fun i => if j ≤ i then f j * (g (i - j) * h' (m - i)) else 0) m +
        (if j ≤ m then f j * (g (m - j) * h' (m - m)) else 0) =
        sumNat (fun k => f j * (g k * h' (m - j - k))) (d + 1) +
        f j * (g (d + 1) * h' (m - j - (d + 1)))
      have hrec : sumNat (fun i => if j ≤ i then f j * (g (i - j) * h' (m - i)) else 0) m =
          sumNat (fun k => f j * (g k * h' (m - j - k))) (d + 1) := by
        have hstep := ihd (fun t => h' (t + 1)) (j + d) rfl
        have h1 : sumNat (fun i => if j ≤ i then f j * (g (i - j) * h' (m - i)) else 0) m =
            sumNat (fun i => if j ≤ i then f j * (g (i - j) * h' (j + d - i + 1)) else 0) (j + d + 1) := by
          rw [hsub]
          apply sumNat_congr (j + d + 1)
          intro i hi
          if hji : j ≤ i then
            rw [if_pos hji, if_pos hji]
            have hidx : j + d + 1 - i = j + d - i + 1 := by omega
            rw [hidx]
          else
            rw [if_neg hji, if_neg hji]
        have h2 : sumNat (fun k => f j * (g k * h' (j + d - j - k + 1))) (d + 1) =
            sumNat (fun k => f j * (g k * h' (m - j - k))) (d + 1) := by
          apply sumNat_congr (d + 1)
          intro k hk
          have hidx : j + d - j - k + 1 = m - j - k := by omega
          rw [hidx]
        rw [h1, hstep, h2]
      rw [hrec, if_pos (by omega)]
      have hmj : m - j = d + 1 := by omega
      have hmm : m - m = 0 := by omega
      rw [hmj, hmm, Nat.sub_self]
  exact hR (n - j) h n (by omega)

private lemma sumNat_cauchy_deriv {A : Type u} [CommRing A] (f g : Nat → A) (m : Nat) :
    ((m + 1 : Nat) : A) * sumNat (fun i => f i * g (m + 1 - i)) (m + 2) =
      sumNat (fun i => f i * (((m - i + 1 : Nat) : A) * g (m - i + 1))) (m + 1) +
        sumNat (fun i => (((i + 1 : Nat) : A) * f (i + 1)) * g (m - i)) (m + 1) := by
  rw [← sumNat_mul_left]
  have hsplit : sumNat (fun i => ((m + 1 : Nat) : A) * (f i * g (m + 1 - i))) (m + 2) =
      sumNat (fun i => ((m + 1 - i : Nat) : A) * (f i * g (m + 1 - i)) +
        ((i : Nat) : A) * (f i * g (m + 1 - i))) (m + 2) := by
    apply sumNat_congr (m + 2)
    intro i hi
    have hnat : m + 1 = (m + 1 - i) + i := by omega
    have hcast : ((m + 1 : Nat) : A) = ((m + 1 - i : Nat) : A) + ((i : Nat) : A) := by
      rw [← Nat.cast_add, ← hnat]
    rw [hcast, add_mul]
  rw [hsplit, sumNat_add]
  congr 1
  · change sumNat (fun i => ((m + 1 - i : Nat) : A) * (f i * g (m + 1 - i))) (m + 1) +
      ((m + 1 - (m + 1) : Nat) : A) * (f (m + 1) * g (m + 1 - (m + 1))) = _
    have h0 : m + 1 - (m + 1) = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul, add_zero]
    apply sumNat_congr (m + 1)
    intro i hi
    have h1 : m + 1 - i = m - i + 1 := by omega
    rw [h1, ← mul_assoc, mul_comm ((m - i + 1 : Nat) : A) (f i), mul_assoc]
  · rw [sumNat_succ_left]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    apply sumNat_congr (m + 1)
    intro i _
    have h1 : m + 1 - (i + 1) = m - i := by omega
    rw [h1, mul_assoc]

/-! ## Part 1: Grothendieck Differential Operators & Iterated Tangent Bundle `T^k A` -/

private lemma IsDiffOp_congr {A : Type u} [CommRing A] {P Q : A → A} :
    ∀ n : Nat, (∀ x : A, P x = Q x) → IsDiffOp n P → IsDiffOp n Q
  | 0, h, hP => fun a b => by rw [← h (a * b), ← h b]; exact hP a b
  | n + 1, h, hP => fun a =>
    IsDiffOp_congr n (fun b => by rw [h (a * b), h b]) (hP a)

private lemma IsDiffOp_zero_fun {A : Type u} [CommRing A] :
    ∀ n : Nat, IsDiffOp n (fun _ : A => (0 : A))
  | 0 => fun a _ => by simp
  | n + 1 => fun a =>
    IsDiffOp_congr n (fun _ => by simp) (IsDiffOp_zero_fun n)

private lemma IsDiffOp_succ {A : Type u} [CommRing A] {P : A → A} :
    ∀ n : Nat, IsDiffOp n P → IsDiffOp (n + 1) P
  | 0, hP => fun a =>
    IsDiffOp_congr 0 (fun b => by rw [hP a b, sub_self]) (IsDiffOp_zero_fun 0)
  | n + 1, hP => fun a => IsDiffOp_succ n (hP a)

private lemma IsDiffOp_mono {A : Type u} [CommRing A] {P : A → A} :
    ∀ {m n : Nat}, m ≤ n → IsDiffOp m P → IsDiffOp n P
  | m, 0, hmn, hP => by
    have hm : m = 0 := by omega
    subst hm; exact hP
  | m, n + 1, hmn, hP =>
    if hle : m ≤ n then IsDiffOp_succ n (IsDiffOp_mono hle hP)
    else by
      have hm : m = n + 1 := by omega
      subst hm; exact hP

private lemma IsDiffOp_add {A : Type u} [CommRing A] {P Q : A → A} :
    ∀ n : Nat, IsDiffOp n P → IsDiffOp n Q → IsDiffOp n (fun x => P x + Q x)
  | 0, hP, hQ => fun a b => by dsimp only; rw [hP a b, hQ a b, mul_add]
  | n + 1, hP, hQ => fun a =>
    IsDiffOp_congr n
      (fun b => by
        rw [mul_add]
        simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm])
      (IsDiffOp_add n (hP a) (hQ a))

private lemma IsDiffOp_left_mul {A : Type u} [CommRing A] (c : A) {P : A → A} :
    ∀ n : Nat, IsDiffOp n P → IsDiffOp n (fun x => c * P x)
  | 0, hP => fun a b => by dsimp only; rw [hP a b, ← mul_assoc, mul_comm c a, mul_assoc]
  | n + 1, hP => fun a =>
    IsDiffOp_congr n
      (fun b => by rw [mul_sub, ← mul_assoc c a, mul_comm c a, mul_assoc a c])
      (IsDiffOp_left_mul c n (hP a))

private lemma IsDiffOp_sumNat {A : Type u} [CommRing A] (n : Nat) (F : Nat → A → A) :
    ∀ m : Nat, (∀ i : Nat, i < m → IsDiffOp n (F i)) →
      IsDiffOp n (fun x => sumNat (fun i => F i x) m)
  | 0, _ => IsDiffOp_zero_fun n
  | m + 1, h =>
    IsDiffOp_add n
      (IsDiffOp_sumNat n F m (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h m (Nat.lt_succ_self m))

private lemma evalMask_add {A : Type u} [CommRing A] :
    ∀ (k : Nat) (s : Fin k → Bool) (x y : IterDual A k),
      evalMask k s (iterAdd k x y) = evalMask k s x + evalMask k s y
  | 0, _, _, _ => rfl
  | k + 1, s, (x1, x2), (y1, y2) => by
    unfold evalMask iterAdd
    cases hs : s 0 with
    | false => exact evalMask_add k (fun i => s i.succ) x1 y1
    | true => exact evalMask_add k (fun i => s i.succ) x2 y2

private lemma evalMask_zero_weight {A : Type u} :
    ∀ (k : Nat) (s : Fin k → Bool) (x : IterDual A k),
      maskWeight k s = 0 → evalMask k s x = baseProj k x
  | 0, _, _, _ => rfl
  | k + 1, s, (x1, _), hw => by
    unfold maskWeight at hw
    cases hs : s 0 with
    | true =>
      rw [hs] at hw
      simp at hw
    | false =>
      rw [hs] at hw
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hw
      unfold evalMask baseProj
      rw [hs]
      exact evalMask_zero_weight k (fun i => s i.succ) x1 hw

private def maskLe (k : Nat) (t s : Fin k → Bool) : Prop :=
  ∀ i : Fin k, t i = true → s i = true

private def maskLt (k : Nat) (t s : Fin k → Bool) : Prop :=
  maskLe k t s ∧ ∃ i : Fin k, t i = false ∧ s i = true

private lemma maskWeight_le_of_maskLe :
    ∀ (k : Nat) (t s : Fin k → Bool), maskLe k t s → maskWeight k t ≤ maskWeight k s
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, t, s, h => by
    unfold maskWeight
    have ih := maskWeight_le_of_maskLe k (fun i => t i.succ) (fun i => s i.succ)
      (fun i hi => h i.succ hi)
    cases ht : t 0 with
    | false =>
      cases hs : s 0 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
      | true => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
    | true =>
      have hs : s 0 = true := h 0 ht
      rw [hs]
      simp only [↓reduceIte]
      omega

private lemma maskWeight_lt_of_maskLt :
    ∀ (k : Nat) (t s : Fin k → Bool), maskLt k t s → maskWeight k t < maskWeight k s
  | 0, _, _, ⟨_, i, _⟩ => Fin.elim0 i
  | k + 1, t, s, ⟨hLe, i, hti, hsi⟩ => by
    unfold maskWeight
    cases ht0 : t 0 with
    | false =>
      cases hs0 : s 0 with
      | true =>
        have hle := maskWeight_le_of_maskLe k (fun j => t j.succ) (fun j => s j.succ)
          (fun j hj => hLe j.succ hj)
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega
      | false =>
        have hi_ne : i ≠ 0 := by
          intro h0; subst h0; rw [hs0] at hsi; cases hsi
        obtain ⟨j, hj⟩ : ∃ j : Fin k, i = j.succ :=
          ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by
            have hi0 : i.1 ≠ 0 := fun h0 => hi_ne (Fin.ext h0)
            change i.1 = i.1 - 1 + 1; omega)⟩
        subst hj
        have hlt := maskWeight_lt_of_maskLt k (fun r => t r.succ) (fun r => s r.succ)
          ⟨fun r hr => hLe r.succ hr, j, hti, hsi⟩
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact hlt
    | true =>
      have hs0 : s 0 = true := hLe 0 ht0
      rw [hs0]
      have hi_ne : i ≠ 0 := by
        intro h0; subst h0; rw [ht0] at hti; cases hti
      obtain ⟨j, hj⟩ : ∃ j : Fin k, i = j.succ :=
        ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by
          have hi0 : i.1 ≠ 0 := fun h0 => hi_ne (Fin.ext h0)
          change i.1 = i.1 - 1 + 1; omega)⟩
      subst hj
      have hlt := maskWeight_lt_of_maskLt k (fun r => t r.succ) (fun r => s r.succ)
        ⟨fun r hr => hLe r.succ hr, j, hti, hsi⟩
      simp only [↓reduceIte]
      omega

private def consMask {k : Nat} (b : Bool) (t : Fin k → Bool) : Fin (k + 1) → Bool :=
  Fin.cases b t

private lemma consMask_zero {k : Nat} (b : Bool) (t : Fin k → Bool) :
    consMask b t 0 = b := rfl

private lemma evalMask_succ {A : Type u} [CommRing A] (k : Nat) (s : Fin (k + 1) → Bool)
    (x : IterDual A (k + 1)) :
    evalMask (k + 1) s x =
      if s 0 = true then evalMask k (fun i => s i.succ) x.2 else evalMask k (fun i => s i.succ) x.1 :=
  rfl

private lemma iterMul_succ {A : Type u} [CommRing A] (k : Nat)
    (x y : IterDual A (k + 1)) :
    iterMul (k + 1) x y = (iterMul k x.1 y.1, iterAdd k (iterMul k x.1 y.2) (iterMul k x.2 y.1)) :=
  rfl

private lemma evalMask_mul_diffOp_right {A : Type u} [CommRing A] :
    ∀ (k N : Nat) (s : Fin k → Bool) (u : IterDual A k) (ψ : A → IterDual A k),
      (∀ t : Fin k → Bool, maskLe k t s → IsDiffOp N (fun b => evalMask k t (ψ b))) →
      IsDiffOp N (fun b => evalMask k s (iterMul k u (ψ b)))
  | 0, N, s, u, ψ, h =>
    IsDiffOp_left_mul u N (h s (fun i => Fin.elim0 i))
  | k + 1, N, s, (u1, u2), ψ, h => by
    cases hs : s 0 with
    | false =>
      have hgoal : (fun b => evalMask (k + 1) s (iterMul (k + 1) (u1, u2) (ψ b))) =
          (fun b => evalMask k (fun i => s i.succ) (iterMul k u1 (ψ b).1)) := by
        funext b; rw [evalMask_succ, iterMul_succ, hs]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hgoal]
      apply evalMask_mul_diffOp_right k N (fun i => s i.succ) u1 (fun b => (ψ b).1)
      intro t' ht'
      have hle : maskLe (k + 1) (consMask false t') s := by
        intro i hi
        refine Fin.cases ?_ (fun j hj => ht' j hj) i hi
        intro h0; cases h0
      have heq : (fun b => evalMask (k + 1) (consMask false t') (ψ b)) =
          (fun b => evalMask k t' (ψ b).1) := by
        funext b; rw [evalMask_succ, consMask_zero]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg (fun t => evalMask k t (ψ b).1) (funext fun _ => rfl)
      rw [← heq]
      exact h (consMask false t') hle
    | true =>
      have hgoal : (fun b => evalMask (k + 1) s (iterMul (k + 1) (u1, u2) (ψ b))) =
          (fun b => evalMask k (fun i => s i.succ) (iterMul k u1 (ψ b).2) +
            evalMask k (fun i => s i.succ) (iterMul k u2 (ψ b).1)) := by
        funext b
        rw [evalMask_succ, iterMul_succ, hs]
        simp only [↓reduceIte]
        exact evalMask_add k (fun i => s i.succ) (iterMul k u1 (ψ b).2) (iterMul k u2 (ψ b).1)
      rw [hgoal]
      apply IsDiffOp_add N
      · apply evalMask_mul_diffOp_right k N (fun i => s i.succ) u1 (fun b => (ψ b).2)
        intro t' ht'
        have hle : maskLe (k + 1) (consMask true t') s := by
          intro i hi
          refine Fin.cases ?_ (fun j hj => ht' j hj) i hi
          intro _; exact hs
        have heq : (fun b => evalMask (k + 1) (consMask true t') (ψ b)) =
            (fun b => evalMask k t' (ψ b).2) := by
          funext b; rw [evalMask_succ, consMask_zero]; simp only [↓reduceIte]; exact congrArg (fun t => evalMask k t (ψ b).2) (funext fun _ => rfl)
        rw [← heq]
        exact h (consMask true t') hle
      · apply evalMask_mul_diffOp_right k N (fun i => s i.succ) u2 (fun b => (ψ b).1)
        intro t' ht'
        have hle : maskLe (k + 1) (consMask false t') s := by
          intro i hi
          refine Fin.cases ?_ (fun j hj => ht' j hj) i hi
          intro h0; cases h0
        have heq : (fun b => evalMask (k + 1) (consMask false t') (ψ b)) =
            (fun b => evalMask k t' (ψ b).1) := by
          funext b; rw [evalMask_succ, consMask_zero]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg (fun t => evalMask k t (ψ b).1) (funext fun _ => rfl)
        rw [← heq]
        exact h (consMask false t') hle

private lemma evalMask_mul_sub_base_diffOp {A : Type u} [CommRing A] :
    ∀ (k N : Nat) (s : Fin k → Bool) (u : IterDual A k) (a : A) (ψ : A → IterDual A k),
      baseProj k u = a →
      (∀ t : Fin k → Bool, maskLt k t s → IsDiffOp N (fun b => evalMask k t (ψ b))) →
      IsDiffOp N (fun b => evalMask k s (iterMul k u (ψ b)) - a * evalMask k s (ψ b))
  | 0, N, _, u, a, ψ, hbase, _ => by
    have hua : u = a := hbase
    subst hua
    exact IsDiffOp_congr N (fun b => by simp [evalMask, iterMul]) (IsDiffOp_zero_fun N)
  | k + 1, N, s, (u1, u2), a, ψ, hbase, h => by
    have hbase1 : baseProj k u1 = a := hbase
    cases hs : s 0 with
    | false =>
      have hgoal : (fun b => evalMask (k + 1) s (iterMul (k + 1) (u1, u2) (ψ b)) -
            a * evalMask (k + 1) s (ψ b)) =
          (fun b => evalMask k (fun i => s i.succ) (iterMul k u1 (ψ b).1) -
            a * evalMask k (fun i => s i.succ) (ψ b).1) := by
        funext b; rw [evalMask_succ, evalMask_succ, iterMul_succ, hs]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hgoal]
      apply evalMask_mul_sub_base_diffOp k N (fun i => s i.succ) u1 a (fun b => (ψ b).1) hbase1
      intro t' ⟨ht'le, j, htj, hsj⟩
      have hlt : maskLt (k + 1) (consMask false t') s := by
        refine ⟨?_, j.succ, htj, hsj⟩
        intro i hi
        refine Fin.cases ?_ (fun r hr => ht'le r hr) i hi
        intro h0; cases h0
      have heq : (fun b => evalMask (k + 1) (consMask false t') (ψ b)) =
          (fun b => evalMask k t' (ψ b).1) := by
        funext b; rw [evalMask_succ, consMask_zero]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg (fun t => evalMask k t (ψ b).1) (funext fun _ => rfl)
      rw [← heq]
      exact h (consMask false t') hlt
    | true =>
      have hgoal : (fun b => evalMask (k + 1) s (iterMul (k + 1) (u1, u2) (ψ b)) -
            a * evalMask (k + 1) s (ψ b)) =
          (fun b => (evalMask k (fun i => s i.succ) (iterMul k u1 (ψ b).2) -
            a * evalMask k (fun i => s i.succ) (ψ b).2) +
            evalMask k (fun i => s i.succ) (iterMul k u2 (ψ b).1)) := by
        funext b
        rw [evalMask_succ, evalMask_succ, iterMul_succ, hs]
        simp only [↓reduceIte]
        rw [evalMask_add]
        simp only [sub_eq_add_neg, add_assoc, add_comm]
      rw [hgoal]
      apply IsDiffOp_add N
      · apply evalMask_mul_sub_base_diffOp k N (fun i => s i.succ) u1 a (fun b => (ψ b).2) hbase1
        intro t' ⟨ht'le, j, htj, hsj⟩
        have hlt : maskLt (k + 1) (consMask true t') s := by
          refine ⟨?_, j.succ, htj, hsj⟩
          intro i hi
          refine Fin.cases ?_ (fun r hr => ht'le r hr) i hi
          intro _; exact hs
        have heq : (fun b => evalMask (k + 1) (consMask true t') (ψ b)) =
            (fun b => evalMask k t' (ψ b).2) := by
          funext b; rw [evalMask_succ, consMask_zero]; simp only [↓reduceIte]; exact congrArg (fun t => evalMask k t (ψ b).2) (funext fun _ => rfl)
        rw [← heq]
        exact h (consMask true t') hlt
      · apply evalMask_mul_diffOp_right k N (fun i => s i.succ) u2 (fun b => (ψ b).1)
        intro t' ht'le
        have hlt : maskLt (k + 1) (consMask false t') s := by
          refine ⟨?_, 0, rfl, hs⟩
          intro i hi
          refine Fin.cases ?_ (fun r hr => ht'le r hr) i hi
          intro h0; cases h0
        have heq : (fun b => evalMask (k + 1) (consMask false t') (ψ b)) =
            (fun b => evalMask k t' (ψ b).1) := by
          funext b; rw [evalMask_succ, consMask_zero]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg (fun t => evalMask k t (ψ b).1) (funext fun _ => rfl)
        rw [← heq]
        exact h (consMask false t') hlt

private lemma iterTangentSec_diffOp_aux {A : Type u} [CommRing A] (k : Nat)
    (φ : A → IterDual A k) (hφ : IsIterTangentSec k φ) :
    ∀ (m : Nat) (s : Fin k → Bool),
      maskWeight k s ≤ m → IsDiffOp m (fun a => evalMask k s (φ a))
  | 0, s, hw => by
    have hw0 : maskWeight k s = 0 := by omega
    refine IsDiffOp_congr 0
      (fun a => (hφ.2.2.2.2 a).symm.trans (evalMask_zero_weight k s (φ a) hw0).symm)
      (fun _ _ => rfl)
  | m + 1, s, hw => by
    intro a
    have hmul : (fun b => evalMask k s (φ (a * b)) - a * evalMask k s (φ b)) =
        (fun b => evalMask k s (iterMul k (φ a) (φ b)) - a * evalMask k s (φ b)) := by
      funext b; rw [hφ.2.2.2.1 a b]
    rw [hmul]
    apply evalMask_mul_sub_base_diffOp k m s (φ a) a φ (hφ.2.2.2.2 a)
    intro t hlt
    have hwt : maskWeight k t ≤ m := by
      have := maskWeight_lt_of_maskLt k t s hlt; omega
    exact iterTangentSec_diffOp_aux k φ hφ m t hwt

private lemma iterTangentSec_diffOp {A : Type u} [CommRing A] (k : Nat)
    (φ : A → IterDual A k) (hφ : IsIterTangentSec k φ) (s : Fin k → Bool) :
    IsDiffOp (maskWeight k s) (fun a => evalMask k s (φ a)) :=
  iterTangentSec_diffOp_aux k φ hφ (maskWeight k s) s (Nat.le_refl _)

/-! ## Part 2: Canonical Lift of Derivations into `T^k A` -/

private lemma derivation_zero {A : Type u} [CommRing A] {D : A → A} (hD : IsDerivation D) :
    D 0 = 0 := by
  have h : D (0 + 0) = D 0 + D 0 := hD.1 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun x => x - D 0) h
  simp at h2
  exact h2.symm

private lemma derivation_one {A : Type u} [CommRing A] {D : A → A} (hD : IsDerivation D) :
    D 1 = 0 := by
  have h : D (1 * 1) = 1 * D 1 + D 1 * 1 := hD.2 1 1
  simp only [one_mul, mul_one] at h
  have h2 := congrArg (fun x => x - D 1) h
  simp at h2
  exact h2.symm

private lemma derLift_isSec {A : Type u} [CommRing A] :
    ∀ (k : Nat) (Ds : Fin k → A → A),
      (∀ i : Fin k, IsDerivation (Ds i)) →
      IsIterTangentSec k (derLift k Ds)
  | 0, _, _ => ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | k + 1, Ds, hDs => by
    have h0 : IsDerivation (Ds 0) := hDs 0
    have ih := derLift_isSec k (fun i => Ds i.succ) (fun i => hDs i.succ)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold derLift iterZero
      rw [derivation_zero h0, ih.1]
    · unfold derLift iterOne
      rw [derivation_one h0, ih.2.1, ih.1]
    · intro a b
      unfold derLift iterAdd
      rw [h0.1 a b, ih.2.2.1 a b, ih.2.2.1 (Ds 0 a) (Ds 0 b)]
    · intro a b
      unfold derLift iterMul
      rw [h0.2 a b, ih.2.2.2.1 a b, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.1]
    · intro a
      unfold derLift baseProj
      exact ih.2.2.2.2 a

private lemma evalMask_derLift {A : Type u} :
    ∀ (k : Nat) (s : Fin k → Bool) (Ds : Fin k → A → A) (a : A),
      evalMask k s (derLift k Ds a) = compMask k s Ds a
  | 0, _, _, _ => rfl
  | k + 1, s, Ds, a => by
    unfold evalMask derLift compMask
    cases hs : s 0 with
    | false => exact evalMask_derLift k (fun i => s i.succ) (fun i => Ds i.succ) a
    | true => exact evalMask_derLift k (fun i => s i.succ) (fun i => Ds i.succ) (Ds 0 a)

/-! ## Part 3: Diagonal Weil Embedding `T^(k) A ↪ T^k A` and Hasse–Schmidt Derivations -/

private lemma diagWeil_zero {A : Type u} [CommRing A] :
    ∀ (k : Nat) (f : Nat → A), (∀ m : Nat, m ≤ k → f m = 0) → diagWeil k f = iterZero k
  | 0, f, hf => hf 0 (Nat.le_refl 0)
  | k + 1, f, hf => by
    unfold diagWeil iterZero
    rw [diagWeil_zero k f (fun m hm => hf m (Nat.le_succ_of_le hm)),
        diagWeil_zero k (fun m => ((m + 1 : Nat) : A) * f (m + 1))
          (fun m hm => by rw [hf (m + 1) (Nat.succ_le_succ hm), mul_zero])]

private lemma diagWeil_one {A : Type u} [CommRing A] :
    ∀ (k : Nat) (f : Nat → A),
      f 0 = 1 → (∀ m : Nat, 1 ≤ m → m ≤ k → f m = 0) → diagWeil k f = iterOne k
  | 0, f, hf0, _ => hf0
  | k + 1, f, hf0, hfm => by
    unfold diagWeil iterOne
    rw [diagWeil_one k f hf0 (fun m hm1 hmk => hfm m hm1 (Nat.le_succ_of_le hmk)),
        diagWeil_zero k (fun m => ((m + 1 : Nat) : A) * f (m + 1))
          (fun m hm => by rw [hfm (m + 1) (Nat.succ_pos m) (Nat.succ_le_succ hm), mul_zero])]

private lemma diagWeil_add {A : Type u} [CommRing A] :
    ∀ (k : Nat) (f g : Nat → A),
      diagWeil k (fun m => f m + g m) = iterAdd k (diagWeil k f) (diagWeil k g)
  | 0, _, _ => rfl
  | k + 1, f, g => by
    unfold diagWeil iterAdd
    rw [diagWeil_add k f g]
    have hfn : (fun m => ((m + 1 : Nat) : A) * (f (m + 1) + g (m + 1))) =
        (fun m => ((m + 1 : Nat) : A) * f (m + 1) + ((m + 1 : Nat) : A) * g (m + 1)) := by
      funext m; exact mul_add _ _ _
    rw [hfn, diagWeil_add k]

private lemma diagWeil_congr {A : Type u} [CommRing A] :
    ∀ (k : Nat) (f g : Nat → A), (∀ m : Nat, m ≤ k → f m = g m) → diagWeil k f = diagWeil k g
  | 0, f, g, h => h 0 (Nat.le_refl 0)
  | k + 1, f, g, h => by
    unfold diagWeil
    rw [diagWeil_congr k f g (fun m hm => h m (Nat.le_succ_of_le hm)),
        diagWeil_congr k (fun m => ((m + 1 : Nat) : A) * f (m + 1))
          (fun m => ((m + 1 : Nat) : A) * g (m + 1))
          (fun m hm => by rw [h (m + 1) (Nat.succ_le_succ hm)])]

private lemma diagWeil_mul {A : Type u} [CommRing A] :
    ∀ (k : Nat) (f g h : Nat → A),
      (∀ m : Nat, m ≤ k → h m = sumNat (fun i => f i * g (m - i)) (m + 1)) →
      diagWeil k h = iterMul k (diagWeil k f) (diagWeil k g)
  | 0, f, g, h, hh => by
    unfold diagWeil iterMul
    rw [hh 0 (Nat.le_refl 0)]
    simp only [sumNat, Nat.sub_self, zero_add]
  | k + 1, f, g, h, hh => by
    unfold diagWeil iterMul
    have h1 : diagWeil k h = iterMul k (diagWeil k f) (diagWeil k g) :=
      diagWeil_mul k f g h (fun m hm => hh m (Nat.le_succ_of_le hm))
    let f' : Nat → A := fun m => ((m + 1 : Nat) : A) * f (m + 1)
    let g' : Nat → A := fun m => ((m + 1 : Nat) : A) * g (m + 1)
    let c1 : Nat → A := fun m => sumNat (fun i => f i * g' (m - i)) (m + 1)
    let c2 : Nat → A := fun m => sumNat (fun i => f' i * g (m - i)) (m + 1)
    have h2 : diagWeil k (fun m => ((m + 1 : Nat) : A) * h (m + 1)) =
        diagWeil k (fun m => c1 m + c2 m) := by
      apply diagWeil_congr k
      intro m hm
      rw [hh (m + 1) (Nat.succ_le_succ hm)]
      exact sumNat_cauchy_deriv f g m
    rw [h1, h2, diagWeil_add k c1 c2,
        diagWeil_mul k f g' c1 (fun _ _ => rfl),
        diagWeil_mul k f' g c2 (fun _ _ => rfl)]

private lemma baseProj_diagWeil {A : Type u} [CommRing A] :
    ∀ (k : Nat) (f : Nat → A), baseProj k (diagWeil k f) = f 0
  | 0, _ => rfl
  | k + 1, f => baseProj_diagWeil k f

private lemma natCast_add {A : Type u} [CommRing A] (m : Nat) :
    ∀ n : Nat, (((m + n : Nat) : A)) = (m : A) + (n : A)
  | 0 => by simp
  | n + 1 => by
    change (((m + n) + 1 : Nat) : A) = (m : A) + ((n + 1 : Nat) : A)
    rw [Nat.cast_succ, Nat.cast_succ, natCast_add m n, add_assoc]

private lemma natCast_mul {A : Type u} [CommRing A] (m : Nat) :
    ∀ n : Nat, (((m * n : Nat) : A)) = (m : A) * (n : A)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, natCast_add, natCast_mul m n, Nat.cast_succ, mul_add, mul_one]

private lemma evalMask_diagWeil {A : Type u} [CommRing A] :
    ∀ (k : Nat) (s : Fin k → Bool) (f : Nat → A),
      evalMask k s (diagWeil k f) =
        ((natFact (maskWeight k s) : Nat) : A) * f (maskWeight k s)
  | 0, _, f => by simp [evalMask, diagWeil, maskWeight, natFact]
  | k + 1, s, f => by
    unfold evalMask diagWeil maskWeight
    cases hs : s 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact evalMask_diagWeil k (fun i => s i.succ) f
    | true =>
      simp only [↓reduceIte]
      rw [evalMask_diagWeil k (fun i => s i.succ) (fun m => ((m + 1 : Nat) : A) * f (m + 1))]
      generalize maskWeight k (fun i => s i.succ) = w
      rw [Nat.add_comm 1 w]
      have hfact : natFact (w + 1) = (w + 1) * natFact w := rfl
      rw [hfact, natCast_mul, ← mul_assoc, mul_comm ((natFact w : Nat) : A) ((w + 1 : Nat) : A)]

private lemma diagEmbed_isSec {A : Type u} [CommRing A] (k : Nat) (H : Nat → A → A)
    (hH : IsHasseSchmidt k H) :
    IsIterTangentSec k (diagEmbed k H) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact diagWeil_zero k (fun m => H m 0) hH.2.1
  · exact diagWeil_one k (fun m => H m 1) (hH.1 1) hH.2.2.1
  · intro a b
    unfold diagEmbed
    rw [diagWeil_congr k (fun m => H m (a + b)) (fun m => H m a + H m b)
          (fun m hm => hH.2.2.2.1 m hm a b)]
    exact diagWeil_add k (fun m => H m a) (fun m => H m b)
  · intro a b
    exact diagWeil_mul k (fun m => H m a) (fun m => H m b) (fun m => H m (a * b))
      (fun m hm => hH.2.2.2.2 m hm a b)
  · intro a
    unfold diagEmbed
    rw [baseProj_diagWeil k, hH.1 a]

private lemma hasseSchmidt_diffOp {A : Type u} [CommRing A] (k : Nat) (H : Nat → A → A)
    (hH : IsHasseSchmidt k H) :
    ∀ m : Nat, m ≤ k → IsDiffOp m (H m)
  | 0, _ => IsDiffOp_congr 0 (fun a => (hH.1 a).symm) (fun _ _ => rfl)
  | m + 1, hm => by
    intro a
    have hfun : (fun b => H (m + 1) (a * b) - a * H (m + 1) b) =
        (fun b => sumNat (fun j => H (j + 1) a * H (m - j) b) (m + 1)) := by
      funext b
      rw [hH.2.2.2.2 (m + 1) hm a b, sumNat_succ_left, hH.1 a]
      have hsub : m + 1 - 0 = m + 1 := rfl
      rw [hsub, add_sub_cancel_left]
      apply sumNat_congr (m + 1)
      intro j _
      have hj : m + 1 - (j + 1) = m - j := by omega
      rw [hj]
    rw [hfun]
    apply IsDiffOp_sumNat m (fun j b => H (j + 1) a * H (m - j) b) (m + 1)
    intro j hj
    apply IsDiffOp_left_mul (H (j + 1) a) m
    have hmj : m - j ≤ m := Nat.sub_le m j
    exact IsDiffOp_mono hmj (hasseSchmidt_diffOp k H hH (m - j) (by omega))

/-! ## Part 4: Exact Order-2 Symbol Characterizations -/

private lemma order2_iterSec_symbol {A : Type u} [CommRing A] (φ : A → IterDual A 2)
    (hφ : IsIterTangentSec 2 φ) (a b : A) :
    let s01 : Fin 2 → Bool := fun i => i.1 == 1
    let s10 : Fin 2 → Bool := fun i => i.1 == 0
    let s11 : Fin 2 → Bool := fun _ => true
    evalMask 2 s11 (φ (a * b)) - a * evalMask 2 s11 (φ b) - evalMask 2 s11 (φ a) * b =
      evalMask 2 s10 (φ a) * evalMask 2 s01 (φ b) +
      evalMask 2 s01 (φ a) * evalMask 2 s10 (φ b) := by
  intro s01 s10 s11
  have ha0 : (φ a).1.1 = a := hφ.2.2.2.2 a
  have hb0 : (φ b).1.1 = b := hφ.2.2.2.2 b
  have hmul : (φ (a * b)).2.2 =
      ((φ a).1.1 * (φ b).2.2 + (φ a).1.2 * (φ b).2.1) +
      ((φ a).2.1 * (φ b).1.2 + (φ a).2.2 * (φ b).1.1) := by
    rw [hφ.2.2.2.1 a b]
    rfl
  change (φ (a * b)).2.2 - a * (φ b).2.2 - (φ a).2.2 * b =
    (φ a).2.1 * (φ b).1.2 + (φ a).1.2 * (φ b).2.1
  rw [hmul, ha0, hb0]
  simp only [sub_eq_add_neg]
  calc a * (φ b).2.2 + (φ a).1.2 * (φ b).2.1 +
          ((φ a).2.1 * (φ b).1.2 + (φ a).2.2 * b) +
        -(a * (φ b).2.2) + -((φ a).2.2 * b)
      = (φ a).2.1 * (φ b).1.2 + (φ a).1.2 * (φ b).2.1 +
          (a * (φ b).2.2 + -(a * (φ b).2.2)) +
          ((φ a).2.2 * b + -((φ a).2.2 * b)) := by
          simp only [add_assoc, add_comm, add_left_comm]
    _ = (φ a).2.1 * (φ b).1.2 + (φ a).1.2 * (φ b).2.1 := by simp

private lemma order2_hasseSchmidt_symbol {A : Type u} [CommRing A] (H : Nat → A → A)
    (hH : IsHasseSchmidt 2 H) (a b : A) :
    H 2 (a * b) - a * H 2 b - H 2 a * b = H 1 a * H 1 b := by
  have h2 := hH.2.2.2.2 2 (Nat.le_refl 2) a b
  simp only [sumNat, zero_add] at h2
  rw [hH.1 a, hH.1 b] at h2
  rw [h2]
  simp only [sub_eq_add_neg]
  calc a * H 2 b + H 1 a * H 1 b + H 2 a * b + -(a * H 2 b) + -(H 2 a * b)
      = H 1 a * H 1 b + (a * H 2 b + -(a * H 2 b)) + (H 2 a * b + -(H 2 a * b)) := by
          simp only [add_assoc, add_comm, add_left_comm]
    _ = H 1 a * H 1 b := by simp

/-! ## Part 5a: Universal Laplacian Separation on Coordinate Differential Rings -/

private lemma coordDiffRing_laplacian_sep {A : Type u} [CommRing A] (X Y : A)
    (ev0 : A → Int) (dX dY : A → A) (hC : IsCoordDiffRing A X Y ev0 dX dY) :
    let lap : A → A := fun a => dX (dX a) + dY (dY a)
    let DX : Fin 2 → A → A := fun _ => dX
    let DY : Fin 2 → A → A := fun _ => dY
    let s11 : Fin 2 → Bool := fun _ => true
    IsDiffOp 2 lap ∧
    (∀ a : A, lap a = evalMask 2 s11 (derLift 2 DX a) + evalMask 2 s11 (derLift 2 DY a)) ∧
    ¬ ∃ H : Nat → A → A, IsHasseSchmidt 2 H ∧ ∀ a : A, H 2 a = lap a := by
  intro lap DX DY s11
  rcases hC with ⟨hev1, hevAdd, hevMul, hevX, hevY, hdX, hdY, hdXX, hdXY, hdYX, hdYY⟩
  have hDiffX : IsDiffOp 2 (fun a => dX (dX a)) := by
    have h1 := iterTangentSec_diffOp 2 (derLift 2 DX) (derLift_isSec 2 DX (fun _ => hdX)) s11
    exact IsDiffOp_congr 2 (fun a => evalMask_derLift 2 s11 DX a) h1
  have hDiffY : IsDiffOp 2 (fun a => dY (dY a)) := by
    have h1 := iterTangentSec_diffOp 2 (derLift 2 DY) (derLift_isSec 2 DY (fun _ => hdY)) s11
    exact IsDiffOp_congr 2 (fun a => evalMask_derLift 2 s11 DY a) h1
  refine ⟨IsDiffOp_add 2 hDiffX hDiffY, fun a => rfl, ?_⟩
  rintro ⟨H, hH, hH2⟩
  have hev0 : ev0 0 = 0 := by
    have h := hevAdd 0 0
    rw [add_zero] at h
    omega
  have hevSub : ∀ u v : A, ev0 (u - v) = ev0 u - ev0 v := by
    intro u v
    have h := hevAdd (u - v) v
    rw [sub_add_cancel] at h
    omega
  have hsym : ∀ a b : A, lap (a * b) - a * lap b - lap a * b = H 1 a * H 1 b := by
    intro a b
    have h := order2_hasseSchmidt_symbol H hH a b
    rw [hH2 (a * b), hH2 b, hH2 a] at h
    exact h
  have hdX0 : dX 0 = 0 := derivation_zero hdX
  have hdX1 : dX 1 = 0 := derivation_one hdX
  have hdY0 : dY 0 = 0 := derivation_zero hdY
  have hdY1 : dY 1 = 0 := derivation_one hdY
  have hlapX : lap X = 0 := by simp only [lap, hdXX, hdYX, hdX1, hdY0, add_zero]
  have hlapY : lap Y = 0 := by simp only [lap, hdXY, hdYY, hdX0, hdY1, add_zero]
  have hlapXX : lap (X * X) = 1 + 1 := by
    simp only [lap, hdX.2 X X, hdY.2 X X, hdXX, hdYX, mul_one, one_mul, mul_zero, zero_mul,
               add_zero, hdX.1 X X, hdY0]
  have hlapYY : lap (Y * Y) = 1 + 1 := by
    simp only [lap, hdX.2 Y Y, hdY.2 Y Y, hdXY, hdYY, mul_one, one_mul, mul_zero, zero_mul,
               add_zero, hdY.1 Y Y, hdX0, zero_add]
  have hlapXY : lap (X * Y) = 0 := by
    simp only [lap, hdX.2 X Y, hdY.2 X Y, hdXX, hdXY, hdYX, hdYY,
               mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero]
  have hc1sq : ev0 (H 1 X) * ev0 (H 1 X) = 2 := by
    have h := congrArg ev0 (hsym X X)
    rw [hlapXX, hlapX, mul_zero, zero_mul, sub_zero, sub_zero, hevAdd, hev1, hevMul] at h
    omega
  have hc2sq : ev0 (H 1 Y) * ev0 (H 1 Y) = 2 := by
    have h := congrArg ev0 (hsym Y Y)
    rw [hlapYY, hlapY, mul_zero, zero_mul, sub_zero, sub_zero, hevAdd, hev1, hevMul] at h
    omega
  have hc12 : ev0 (H 1 X) * ev0 (H 1 Y) = 0 := by
    have h := congrArg ev0 (hsym X Y)
    rw [hlapXY, hlapX, hlapY, mul_zero, zero_mul, sub_zero, sub_zero, hev0, hevMul] at h
    exact h.symm
  rcases Int.mul_eq_zero.mp hc12 with h1 | h2
  · rw [h1] at hc1sq; omega
  · rw [h2] at hc2sq; omega

/-! ## Part 5b: Concrete Witness via Bivariate Formal Power Series `ℤ[[x, y]]` -/

private local instance : CommRing Int :=
  { zero := 0
    one := 1
    add := (· + ·)
    neg := (- ·)
    mul := (· * ·)
    add_assoc := Int.add_assoc
    zero_add := Int.zero_add
    add_zero := Int.add_zero
    add_comm := Int.add_comm
    neg_add_cancel := Int.add_left_neg
    nsmul := nsmulRec
    zsmul := zsmulRec
    npow := npowRec
    mul_assoc := Int.mul_assoc
    one_mul := Int.one_mul
    mul_one := Int.mul_one
    left_distrib := Int.mul_add
    right_distrib := Int.add_mul
    zero_mul := Int.zero_mul
    mul_zero := Int.mul_zero
    mul_comm := Int.mul_comm }

private def FPS2 : Type := Nat → Nat → Int

private def fpsZero : FPS2 := fun _ _ => 0

private def fpsOne : FPS2 := fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def fpsAdd (f g : FPS2) : FPS2 := fun i j => f i j + g i j

private def fpsNeg (f : FPS2) : FPS2 := fun i j => -f i j

private def fpsMul (f g : FPS2) : FPS2 :=
  fun i j => sumNat (fun p => sumNat (fun q => f p q * g (i - p) (j - q)) (j + 1)) (i + 1)

private lemma fpsMul_comm (f g : FPS2) : fpsMul f g = fpsMul g f := by
  funext i j
  unfold fpsMul
  rw [← sumNat_rev (fun p => sumNat (fun q => f p q * g (i - p) (j - q)) (j + 1)) i]
  apply sumNat_congr (i + 1)
  intro p hp
  rw [← sumNat_rev (fun q => f (i - p) q * g (i - (i - p)) (j - q)) j]
  apply sumNat_congr (j + 1)
  intro q hq
  have hp' : i - (i - p) = p := by omega
  have hq' : j - (j - q) = q := by omega
  rw [hp', hq', mul_comm]

private lemma fpsMul_assoc (f g h : FPS2) : fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) := by
  funext i j
  unfold fpsMul
  have h1 : sumNat (fun p => sumNat (fun q =>
        sumNat (fun r => sumNat (fun s => f r s * g (p - r) (q - s)) (q + 1)) (p + 1) *
          h (i - p) (j - q)) (j + 1)) (i + 1) =
      sumNat (fun p => sumNat (fun r =>
        sumNat (fun q => sumNat (fun s => f r s * g (p - r) (q - s)) (q + 1) *
          h (i - p) (j - q)) (j + 1)) (p + 1)) (i + 1) := by
    apply sumNat_congr (i + 1)
    intro p _
    have hpull : sumNat (fun q =>
          sumNat (fun r => sumNat (fun s => f r s * g (p - r) (q - s)) (q + 1)) (p + 1) *
            h (i - p) (j - q)) (j + 1) =
        sumNat (fun q => sumNat (fun r =>
          sumNat (fun s => f r s * g (p - r) (q - s)) (q + 1) *
            h (i - p) (j - q)) (p + 1)) (j + 1) := by
      apply sumNat_congr (j + 1)
      intro q _
      exact (sumNat_mul_right _ _ (p + 1)).symm
    rw [hpull, sumNat_comm]
  rw [h1]
  have h2 : sumNat (fun p => sumNat (fun r =>
        sumNat (fun q => sumNat (fun s => f r s * g (p - r) (q - s)) (q + 1) *
          h (i - p) (j - q)) (j + 1)) (p + 1)) (i + 1) =
      sumNat (fun p => sumNat (fun r =>
        sumNat (fun s => f r s *
          sumNat (fun t => g (p - r) t * h (i - p) (j - s - t)) (j - s + 1)) (j + 1)) (p + 1)) (i + 1) := by
    apply sumNat_congr (i + 1)
    intro p _
    apply sumNat_congr (p + 1)
    intro r _
    exact sumNat_cauchy_assoc (fun s => f r s) (fun t => g (p - r) t) (fun u => h (i - p) u) j
  rw [h2]
  have h3 : sumNat (fun p => sumNat (fun r =>
        sumNat (fun s => f r s *
          sumNat (fun t => g (p - r) t * h (i - p) (j - s - t)) (j - s + 1)) (j + 1)) (p + 1)) (i + 1) =
      sumNat (fun s => sumNat (fun p => sumNat (fun r =>
        f r s * sumNat (fun t => g (p - r) t * h (i - p) (j - s - t)) (j - s + 1)) (p + 1)) (i + 1)) (j + 1) := by
    have hsw : ∀ p : Nat,
        sumNat (fun r => sumNat (fun s =>
          f r s * sumNat (fun t => g (p - r) t * h (i - p) (j - s - t)) (j - s + 1)) (j + 1)) (p + 1) =
        sumNat (fun s => sumNat (fun r =>
          f r s * sumNat (fun t => g (p - r) t * h (i - p) (j - s - t)) (j - s + 1)) (p + 1)) (j + 1) :=
      fun p => sumNat_comm _ (p + 1) (j + 1)
    rw [sumNat_congr (i + 1) (fun p _ => hsw p), sumNat_comm]
  rw [h3]
  have h4 : sumNat (fun s => sumNat (fun p => sumNat (fun r =>
        f r s * sumNat (fun t => g (p - r) t * h (i - p) (j - s - t)) (j - s + 1)) (p + 1)) (i + 1)) (j + 1) =
      sumNat (fun s => sumNat (fun r => f r s *
        sumNat (fun u => sumNat (fun t => g u t * h (i - r - u) (j - s - t)) (j - s + 1)) (i - r + 1)) (i + 1)) (j + 1) := by
    apply sumNat_congr (j + 1)
    intro s _
    have hinner : sumNat (fun p => sumNat (fun r =>
          f r s * sumNat (fun t => g (p - r) t * h (i - p) (j - s - t)) (j - s + 1)) (p + 1)) (i + 1) =
        sumNat (fun t => sumNat (fun p => sumNat (fun r =>
          f r s * g (p - r) t) (p + 1) * h (i - p) (j - s - t)) (i + 1)) (j - s + 1) := by
      have hp1 : ∀ p : Nat,
          sumNat (fun r => f r s * sumNat (fun t => g (p - r) t * h (i - p) (j - s - t)) (j - s + 1)) (p + 1) =
          sumNat (fun t => sumNat (fun r => f r s * g (p - r) t) (p + 1) * h (i - p) (j - s - t)) (j - s + 1) := by
        intro p
        have hstep1 : sumNat (fun r => f r s * sumNat (fun t => g (p - r) t * h (i - p) (j - s - t)) (j - s + 1)) (p + 1) =
            sumNat (fun r => sumNat (fun t => f r s * g (p - r) t * h (i - p) (j - s - t)) (j - s + 1)) (p + 1) := by
          apply sumNat_congr (p + 1)
          intro r _
          rw [← sumNat_mul_left]
          apply sumNat_congr (j - s + 1)
          intro t _
          rw [mul_assoc]
        rw [hstep1, sumNat_comm]
        apply sumNat_congr (j - s + 1)
        intro t _
        exact sumNat_mul_right _ _ (p + 1)
      rw [sumNat_congr (i + 1) (fun p _ => hp1 p), sumNat_comm]
    rw [hinner]
    have hcauchy : sumNat (fun t => sumNat (fun p => sumNat (fun r =>
          f r s * g (p - r) t) (p + 1) * h (i - p) (j - s - t)) (i + 1)) (j - s + 1) =
        sumNat (fun t => sumNat (fun r => f r s *
          sumNat (fun u => g u t * h (i - r - u) (j - s - t)) (i - r + 1)) (i + 1)) (j - s + 1) := by
      apply sumNat_congr (j - s + 1)
      intro t _
      exact sumNat_cauchy_assoc (fun r => f r s) (fun u => g u t) (fun v => h v (j - s - t)) i
    rw [hcauchy, sumNat_comm]
    apply sumNat_congr (i + 1)
    intro r _
    exact (sumNat_mul_left (f r s)
      (fun t => sumNat (fun u => g u t * h (i - r - u) (j - s - t)) (i - r + 1)) (j - s + 1)).trans
      (congrArg (f r s * ·) (sumNat_comm
        (fun t u => g u t * h (i - r - u) (j - s - t)) (j - s + 1) (i - r + 1)))
  rw [h4, sumNat_comm]

private lemma fpsMul_one_left (f : FPS2) : fpsMul fpsOne f = f := by
  funext i j
  unfold fpsMul fpsOne
  rw [sumNat_succ_left]
  have hrest : sumNat (fun p => sumNat (fun q =>
      (if p + 1 = 0 ∧ q = 0 then (1 : Int) else 0) * f (i - (p + 1)) (j - q)) (j + 1)) i = 0 :=
    sumNat_eq_zero i (fun p _ => sumNat_eq_zero (j + 1) (fun q _ => by simp))
  rw [hrest, add_zero, sumNat_succ_left]
  have hrest2 : sumNat (fun q =>
      (if 0 = 0 ∧ q + 1 = 0 then (1 : Int) else 0) * f (i - 0) (j - (q + 1))) j = 0 :=
    sumNat_eq_zero j (fun q _ => by simp)
  rw [hrest2, add_zero]
  simp

private lemma fpsLeft_distrib (f g h : FPS2) :
    fpsMul f (fpsAdd g h) = fpsAdd (fpsMul f g) (fpsMul f h) := by
  funext i j
  unfold fpsMul fpsAdd
  have hstep : sumNat (fun p => sumNat (fun q => f p q * (g (i - p) (j - q) + h (i - p) (j - q))) (j + 1)) (i + 1) =
      sumNat (fun p => sumNat (fun q => f p q * g (i - p) (j - q)) (j + 1) +
        sumNat (fun q => f p q * h (i - p) (j - q)) (j + 1)) (i + 1) := by
    apply sumNat_congr (i + 1)
    intro p _
    rw [← sumNat_add]
    apply sumNat_congr (j + 1)
    intro q _
    exact mul_add _ _ _
  rw [hstep, sumNat_add]

private lemma fpsZero_mul (f : FPS2) : fpsMul fpsZero f = fpsZero := by
  funext i j
  unfold fpsMul fpsZero
  exact sumNat_eq_zero (i + 1) (fun p _ => sumNat_eq_zero (j + 1) (fun q _ => by simp))

private local instance : Zero FPS2 := ⟨fpsZero⟩
private local instance : One FPS2 := ⟨fpsOne⟩
private local instance : Add FPS2 := ⟨fpsAdd⟩
private local instance : Neg FPS2 := ⟨fpsNeg⟩
private local instance : Mul FPS2 := ⟨fpsMul⟩

private local instance fpsCommRing : CommRing FPS2 :=
  { zero := fpsZero
    one := fpsOne
    add := fpsAdd
    neg := fpsNeg
    mul := fpsMul
    add_assoc := fun a b c => by funext i j; exact Int.add_assoc (a i j) (b i j) (c i j)
    zero_add := fun a => by funext i j; exact Int.zero_add (a i j)
    add_zero := fun a => by funext i j; exact Int.add_zero (a i j)
    add_comm := fun a b => by funext i j; exact Int.add_comm (a i j) (b i j)
    neg_add_cancel := fun a => by funext i j; exact Int.add_left_neg (a i j)
    nsmul := nsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := zsmulRec
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    npow := npowRec
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl
    mul_assoc := fpsMul_assoc
    one_mul := fpsMul_one_left
    mul_one := fun a => by change fpsMul a fpsOne = a; rw [fpsMul_comm, fpsMul_one_left]
    left_distrib := fpsLeft_distrib
    right_distrib := fun a b c => by
      change fpsMul (fpsAdd a b) c = fpsAdd (fpsMul a c) (fpsMul b c)
      rw [fpsMul_comm, fpsLeft_distrib, fpsMul_comm c a, fpsMul_comm c b]
    zero_mul := fpsZero_mul
    mul_zero := fun a => by change fpsMul a fpsZero = fpsZero; rw [fpsMul_comm, fpsZero_mul]
    mul_comm := fpsMul_comm }

private def fpsX : FPS2 := fun i j => if i = 1 ∧ j = 0 then 1 else 0

private def fpsY : FPS2 := fun i j => if i = 0 ∧ j = 1 then 1 else 0

private def fpsEv0 (f : FPS2) : Int := f 0 0

private def fpsDX (f : FPS2) : FPS2 := fun i j => ((i + 1 : Nat) : Int) * f (i + 1) j

private def fpsDY (f : FPS2) : FPS2 := fun i j => ((j + 1 : Nat) : Int) * f i (j + 1)

private lemma fpsDX_isDeriv : @IsDerivation FPS2 fpsCommRing fpsDX := by
  refine ⟨?_, ?_⟩
  · intro f g; funext i j
    change ((i + 1 : Nat) : Int) * (f (i + 1) j + g (i + 1) j) =
      ((i + 1 : Nat) : Int) * f (i + 1) j + ((i + 1 : Nat) : Int) * g (i + 1) j
    exact mul_add _ _ _
  · intro f g; funext i j
    change ((i + 1 : Nat) : Int) *
        sumNat (fun p => sumNat (fun q => f p q * g (i + 1 - p) (j - q)) (j + 1)) (i + 2) =
      sumNat (fun p => sumNat (fun q => f p q * (((i - p + 1 : Nat) : Int) * g (i - p + 1) (j - q))) (j + 1)) (i + 1) +
      sumNat (fun p => sumNat (fun q => (((p + 1 : Nat) : Int) * f (p + 1) q) * g (i - p) (j - q)) (j + 1)) (i + 1)
    rw [sumNat_comm (fun p q => f p q * g (i + 1 - p) (j - q)) (i + 2) (j + 1),
        ← sumNat_mul_left,
        sumNat_comm (fun p q => f p q * (((i - p + 1 : Nat) : Int) * g (i - p + 1) (j - q))) (i + 1) (j + 1),
        sumNat_comm (fun p q => (((p + 1 : Nat) : Int) * f (p + 1) q) * g (i - p) (j - q)) (i + 1) (j + 1),
        ← sumNat_add]
    apply sumNat_congr (j + 1)
    intro q _
    exact sumNat_cauchy_deriv (fun p => f p q) (fun r => g r (j - q)) i

private lemma fpsDY_isDeriv : @IsDerivation FPS2 fpsCommRing fpsDY := by
  refine ⟨?_, ?_⟩
  · intro f g; funext i j
    change ((j + 1 : Nat) : Int) * (f i (j + 1) + g i (j + 1)) =
      ((j + 1 : Nat) : Int) * f i (j + 1) + ((j + 1 : Nat) : Int) * g i (j + 1)
    exact mul_add _ _ _
  · intro f g; funext i j
    change ((j + 1 : Nat) : Int) *
        sumNat (fun p => sumNat (fun q => f p q * g (i - p) (j + 1 - q)) (j + 2)) (i + 1) =
      sumNat (fun p => sumNat (fun q => f p q * (((j - q + 1 : Nat) : Int) * g (i - p) (j - q + 1))) (j + 1)) (i + 1) +
      sumNat (fun p => sumNat (fun q => (((q + 1 : Nat) : Int) * f p (q + 1)) * g (i - p) (j - q)) (j + 1)) (i + 1)
    rw [← sumNat_mul_left, ← sumNat_add]
    apply sumNat_congr (i + 1)
    intro p _
    exact sumNat_cauchy_deriv (fun q => f p q) (fun r => g (i - p) r) j

private lemma fps_coordDiffRing :
    @IsCoordDiffRing FPS2 fpsCommRing fpsX fpsY fpsEv0 fpsDX fpsDY := by
  refine ⟨rfl, fun _ _ => rfl, ?_, rfl, rfl, fpsDX_isDeriv, fpsDY_isDeriv, ?_, ?_, ?_, ?_⟩
  · intro f g
    change sumNat (fun p => sumNat (fun q => f p q * g (0 - p) (0 - q)) 1) 1 = f 0 0 * g 0 0
    simp only [sumNat, Nat.sub_self, zero_add]
  · funext i j
    change ((i + 1 : Nat) : Int) * (if i + 1 = 1 ∧ j = 0 then (1 : Int) else 0) =
      if i = 0 ∧ j = 0 then 1 else 0
    if h : i = 0 ∧ j = 0 then
      rcases h with ⟨rfl, rfl⟩; simp
    else
      have h' : ¬(i + 1 = 1 ∧ j = 0) := by omega
      rw [if_neg h', if_neg h, mul_zero]
  · funext i j
    change ((i + 1 : Nat) : Int) * (if i + 1 = 0 ∧ j = 1 then (1 : Int) else 0) = 0
    simp
  · funext i j
    change ((j + 1 : Nat) : Int) * (if i = 1 ∧ j + 1 = 0 then (1 : Int) else 0) = 0
    simp
  · funext i j
    change ((j + 1 : Nat) : Int) * (if i = 0 ∧ j + 1 = 1 then (1 : Int) else 0) =
      if i = 0 ∧ j = 0 then 1 else 0
    if h : i = 0 ∧ j = 0 then
      rcases h with ⟨rfl, rfl⟩; simp
    else
      have h' : ¬(i = 0 ∧ j + 1 = 1) := by omega
      rw [if_neg h', if_neg h, mul_zero]

end

/-! ## Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_468506.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ k φ hφ s
    exact iterTangentSec_diffOp k φ hφ s
  · intro A _ k Ds hDs
    refine ⟨derLift_isSec k Ds hDs,
            fun s a => evalMask_derLift k s Ds a,
            fun s => IsDiffOp_congr (maskWeight k s) (fun a => evalMask_derLift k s Ds a)
              (iterTangentSec_diffOp k (derLift k Ds) (derLift_isSec k Ds hDs) s)⟩
  · intro A _ k H hH
    refine ⟨diagEmbed_isSec k H hH,
            fun s a => evalMask_diagWeil k s (fun m => H m a),
            fun m hm => hasseSchmidt_diffOp k H hH m hm⟩
  · intro A _ φ hφ
    exact order2_iterSec_symbol φ hφ
  · intro A _ H hH a b
    exact order2_hasseSchmidt_symbol H hH a b
  · intro A _ X Y ev0 dX dY hC
    exact coordDiffRing_laplacian_sep X Y ev0 dX dY hC
  · exact ⟨FPS2, fpsCommRing, fpsX, fpsY, fpsEv0, fpsDX, fpsDY, fps_coordDiffRing⟩

end OMA.S_mo_468506

theorem OMA.solution : type_of% @OMA.S_mo_468506.main :=
  OMA.S_mo_468506.main_proof
