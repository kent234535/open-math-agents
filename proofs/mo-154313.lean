import OMAStatements.S_mo_154313

/-!
# Proof of MO-154313: Canonical basis of $U_q^+(\mathfrak{sl}_2)$

Proves all four parts of `OMA.S_mo_154313.main`:
1. Ring axioms for Lusztig's integral form `{}_𝒜 U⁺(sl₂)`, divided-power multiplication
   `E^{(m)} E^{(n)} = [m+n choose m]_v E^{(m+n)}`, and `E^n = [n]_v! E^{(n)}`.
2. Anti-linear involutive ring automorphism properties of the bar involution `uBar`.
3. Existence and uniqueness of the canonical basis element in `ℒ` via bar-invariance and
   congruence mod `v⁻¹ ℒ`, plus nonnegativity of the quantum binomial structure constants.
4. Grassmannian Schubert cell dimension bound, `P_v(Gr(m, m+n)) = [m+n choose m]_v`,
   bar-invariance (Verdier self-duality), and the `𝒜`-algebra isomorphism `𝒦(Q) ≅ {}_𝒜 U⁺(sl₂)`.
-/

namespace OMA.P_mo_154313

open OMA.S_mo_154313

/-! ## Section 1: `finSumInt` and `LaurentZ` Ring Laws -/

private lemma laurent_ext {p q : LaurentZ} (h : ∀ k : Int, p.coeff k = q.coeff k) : p = q := by
  cases p; cases q
  have hf : _ = _ := funext h
  subst hf; rfl

private lemma finSumInt_congr (N : Nat) {f g : Int → Int}
    (h : ∀ i : Int, i.natAbs ≤ N → f i = g i) : finSumInt N f = finSumInt N g := by
  induction N with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    change finSumInt n f + f ((n + 1 : Nat) : Int) + f (-((n + 1 : Nat) : Int)) =
      finSumInt n g + g ((n + 1 : Nat) : Int) + g (-((n + 1 : Nat) : Int))
    rw [ih (fun i hi => h i (by omega)), h ((n + 1 : Nat) : Int) (by omega),
        h (-((n + 1 : Nat) : Int)) (by omega)]

private lemma finSumInt_zero (N : Nat) (f : Int → Int)
    (h : ∀ i : Int, i.natAbs ≤ N → f i = 0) : finSumInt N f = 0 := by
  induction N with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    change finSumInt n f + f ((n + 1 : Nat) : Int) + f (-((n + 1 : Nat) : Int)) = 0
    rw [ih (fun i hi => h i (by omega)), h ((n + 1 : Nat) : Int) (by omega),
        h (-((n + 1 : Nat) : Int)) (by omega)]
    rfl

private lemma finSumInt_add (N : Nat) (f g : Int → Int) :
    finSumInt N (fun i => f i + g i) = finSumInt N f + finSumInt N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change finSumInt n (fun i => f i + g i) + (f _ + g _) + (f _ + g _) =
      (finSumInt n f + f _ + f _) + (finSumInt n g + g _ + g _)
    rw [ih]; omega

private lemma finSumInt_mul_left (N : Nat) (c : Int) (f : Int → Int) :
    finSumInt N (fun i => c * f i) = c * finSumInt N f := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change finSumInt n (fun i => c * f i) + c * f _ + c * f _ =
      c * (finSumInt n f + f _ + f _)
    rw [ih, Int.mul_add, Int.mul_add]

private lemma finSumInt_mul_right (N : Nat) (f : Int → Int) (c : Int) :
    finSumInt N (fun i => f i * c) = finSumInt N f * c := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change finSumInt n (fun i => f i * c) + f _ * c + f _ * c =
      (finSumInt n f + f _ + f _) * c
    rw [ih, Int.add_mul, Int.add_mul]

private lemma finSumInt_swap (M N : Nat) (f : Int → Int → Int) :
    finSumInt M (fun i => finSumInt N (fun j => f i j)) =
      finSumInt N (fun j => finSumInt M (fun i => f i j)) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    change finSumInt m (fun i => finSumInt N (fun j => f i j)) +
        finSumInt N (fun j => f ((m + 1 : Nat) : Int) j) +
        finSumInt N (fun j => f (-((m + 1 : Nat) : Int)) j) =
      finSumInt N (fun j => finSumInt m (fun i => f i j) +
        f ((m + 1 : Nat) : Int) j + f (-((m + 1 : Nat) : Int)) j)
    rw [ih, finSumInt_add, finSumInt_add]

private lemma finSumInt_eq_of_zero_gt {N M : Nat} (hNM : N ≤ M) (f : Int → Int)
    (hz : ∀ i : Int, i.natAbs > N → f i = 0) : finSumInt M f = finSumInt N f := by
  induction M with
  | zero =>
    have hN0 : N = 0 := by omega
    subst hN0; rfl
  | succ m ih =>
    by_cases hEq : N = m + 1
    · subst hEq; rfl
    · change finSumInt m f + f ((m + 1 : Nat) : Int) + f (-((m + 1 : Nat) : Int)) = finSumInt N f
      rw [ih (by omega), hz ((m + 1 : Nat) : Int) (by omega), hz (-((m + 1 : Nat) : Int)) (by omega)]
      omega

private lemma finSumInt_single (N : Nat) (d : Int) (hd : d.natAbs ≤ N) (f : Int → Int)
    (hz : ∀ i : Int, i ≠ d → f i = 0) : finSumInt N f = f d := by
  induction N with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0; rfl
  | succ n ih =>
    change finSumInt n f + f ((n + 1 : Nat) : Int) + f (-((n + 1 : Nat) : Int)) = f d
    by_cases hle : d.natAbs ≤ n
    · rw [ih hle, hz ((n + 1 : Nat) : Int) (by omega), hz (-((n + 1 : Nat) : Int)) (by omega)]
      omega
    · have hzero : finSumInt n f = 0 := finSumInt_zero n f (fun i hi => hz i (by omega))
      rw [hzero]
      by_cases hpos : d = ((n + 1 : Nat) : Int)
      · rw [hpos, hz (-((n + 1 : Nat) : Int)) (by omega)]; omega
      · have hneg : d = -((n + 1 : Nat) : Int) := by omega
        rw [hneg, hz ((n + 1 : Nat) : Int) (by omega)]; omega

private lemma finSumInt_neg_idx (N : Nat) (f : Int → Int) :
    finSumInt N (fun i => f (-i)) = finSumInt N f := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change finSumInt n (fun i => f (-i)) + f (-((n + 1 : Nat) : Int)) + f (- -((n + 1 : Nat) : Int)) =
      finSumInt n f + f ((n + 1 : Nat) : Int) + f (-((n + 1 : Nat) : Int))
    rw [ih, Int.neg_neg]; omega

private lemma finSumInt_shift_one (N : Nat) (f : Int → Int)
    (hz : ∀ i : Int, i.natAbs > N → f i = 0) :
    finSumInt (N + 1) (fun i => f (i - 1)) = finSumInt N f := by
  have haux : ∀ M : Nat, finSumInt M (fun i => f (i - 1)) + f ((M : Nat) : Int) =
      finSumInt M f + f (-((M + 1 : Nat) : Int)) := by
    intro M
    induction M with
    | zero =>
      change f (0 - 1) + f 0 = f 0 + f (-1)
      have h1 : (0 : Int) - 1 = -1 := rfl
      rw [h1]; omega
    | succ m ih =>
      change (finSumInt m (fun i => f (i - 1)) + f (((m + 1 : Nat) : Int) - 1) + f (-((m + 1 : Nat) : Int) - 1)) +
          f ((m + 1 : Nat) : Int) =
        (finSumInt m f + f ((m + 1 : Nat) : Int) + f (-((m + 1 : Nat) : Int))) + f (-((m + 2 : Nat) : Int))
      have he1 : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
      have he2 : -((m + 1 : Nat) : Int) - 1 = -((m + 2 : Nat) : Int) := by omega
      rw [he1, he2]
      omega
  have h1 := haux (N + 1)
  have h2 : f ((N + 1 : Nat) : Int) = 0 := hz _ (by omega)
  have h3 : f (-((N + 2 : Nat) : Int)) = 0 := hz _ (by omega)
  rw [h2, h3, Int.add_zero, Int.add_zero] at h1
  rw [h1]
  exact finSumInt_eq_of_zero_gt (Nat.le_succ N) f hz

private lemma finSumInt_shift_nat (N t : Nat) (f : Int → Int)
    (hz : ∀ i : Int, i.natAbs > N → f i = 0) :
    finSumInt (N + t) (fun i => f (i - (t : Int))) = finSumInt N f := by
  induction t with
  | zero =>
    rw [Nat.add_zero]
    exact finSumInt_congr N (fun i _ => congrArg f (by omega))
  | succ k ih =>
    have hshift := finSumInt_shift_one (N + k) (fun i => f (i - (k : Int))) (fun i hi => hz (i - (k : Int)) (by omega))
    have hcongr : finSumInt (N + (k + 1)) (fun i => f (i - ((k + 1 : Nat) : Int))) =
        finSumInt (N + k + 1) (fun i => f (i - 1 - (k : Int))) := by
      have heq : N + (k + 1) = N + k + 1 := Nat.add_assoc N k 1
      rw [heq]
      exact finSumInt_congr _ (fun i _ => congrArg f (by omega))
    rw [hcongr, hshift, ih]

private lemma finSumInt_shift (N M : Nat) (s : Int) (f : Int → Int)
    (hz : ∀ i : Int, i.natAbs > N → f i = 0) (hM : N + s.natAbs ≤ M) :
    finSumInt M (fun i => f (i - s)) = finSumInt N f := by
  have hle : finSumInt M (fun i => f (i - s)) = finSumInt (N + s.natAbs) (fun i => f (i - s)) :=
    finSumInt_eq_of_zero_gt hM (fun i => f (i - s)) (fun i hi => hz (i - s) (by omega))
  rw [hle]
  by_cases hs : (0 : Int) ≤ s
  · have hseq : s = (s.natAbs : Int) := by omega
    rw [hseq]
    exact finSumInt_shift_nat N s.natAbs f hz
  · have hseq : s = -(s.natAbs : Int) := by omega
    have h0 : finSumInt (N + s.natAbs) (fun i => f (i - s)) =
        finSumInt (N + s.natAbs) (fun i => f (i - -(s.natAbs : Int))) :=
      finSumInt_congr _ (fun i _ => congrArg f (by omega))
    rw [h0]
    have h2 : finSumInt (N + s.natAbs) (fun i => f (i - -(s.natAbs : Int))) =
        finSumInt (N + s.natAbs) (fun i => f (-(-i) - -(s.natAbs : Int))) :=
      finSumInt_congr _ (fun i _ => by rw [Int.neg_neg])
    have h3 : finSumInt (N + s.natAbs) (fun i => f (-(-i) - -(s.natAbs : Int))) =
        finSumInt (N + s.natAbs) (fun i => f (-(i - (s.natAbs : Int)))) := by
      rw [← finSumInt_neg_idx (N + s.natAbs) (fun i => f (-(i - (s.natAbs : Int))))]
      exact finSumInt_congr _ (fun i _ => congrArg f (by omega))
    rw [h2, h3, finSumInt_shift_nat N s.natAbs (fun i => f (-i)) (fun i hi => hz (-i) (by omega)),
        finSumInt_neg_idx]

private lemma laurentMul_coeff_eq (p q : LaurentZ) (N : Nat)
    (hN : ∀ i : Int, i.natAbs > N → p.coeff i = 0) (k : Int) :
    (laurentMul p q).coeff k = finSumInt N (fun i => p.coeff i * q.coeff (k - i)) := by
  change finSumInt (Classical.choose p.hasBound) (fun i => p.coeff i * q.coeff (k - i)) = _
  let M := max (Classical.choose p.hasBound) N
  have h1 : finSumInt M (fun i => p.coeff i * q.coeff (k - i)) =
      finSumInt (Classical.choose p.hasBound) (fun i => p.coeff i * q.coeff (k - i)) :=
    finSumInt_eq_of_zero_gt (Nat.le_max_left _ _) _ (fun i hi => by
      rw [Classical.choose_spec p.hasBound i hi, Int.zero_mul])
  have h2 : finSumInt M (fun i => p.coeff i * q.coeff (k - i)) =
      finSumInt N (fun i => p.coeff i * q.coeff (k - i)) :=
    finSumInt_eq_of_zero_gt (Nat.le_max_right _ _) _ (fun i hi => by
      rw [hN i hi, Int.zero_mul])
  exact h1.symm.trans h2

private lemma laurentAdd_assoc (p q r : LaurentZ) :
    laurentAdd (laurentAdd p q) r = laurentAdd p (laurentAdd q r) :=
  laurent_ext fun k => Int.add_assoc (p.coeff k) (q.coeff k) (r.coeff k)

private lemma laurentAdd_comm (p q : LaurentZ) : laurentAdd p q = laurentAdd q p :=
  laurent_ext fun k => Int.add_comm (p.coeff k) (q.coeff k)

private lemma laurentAdd_zero_left (p : LaurentZ) : laurentAdd laurentZero p = p :=
  laurent_ext fun k => Int.zero_add (p.coeff k)

private lemma laurentAdd_zero_right (p : LaurentZ) : laurentAdd p laurentZero = p :=
  laurent_ext fun k => Int.add_zero (p.coeff k)

private lemma laurentAdd_neg_left (p : LaurentZ) : laurentAdd (laurentNeg p) p = laurentZero :=
  laurent_ext fun k => Int.add_left_neg (p.coeff k)

private lemma laurentMul_zero_left (p : LaurentZ) : laurentMul laurentZero p = laurentZero :=
  laurent_ext fun k => by
    rw [laurentMul_coeff_eq laurentZero p 0 (fun _ _ => rfl)]
    exact Int.zero_mul _

private lemma laurentMul_zero_right (p : LaurentZ) : laurentMul p laurentZero = laurentZero :=
  laurent_ext fun k => by
    rcases p.hasBound with ⟨N, hN⟩
    rw [laurentMul_coeff_eq p laurentZero N hN]
    exact finSumInt_zero N _ (fun i _ => Int.mul_zero _)

private lemma laurentMul_vPow_left (d : Int) (p : LaurentZ) :
    (laurentMul (vPow d) p).coeff = fun k => p.coeff (k - d) := by
  funext k
  rw [laurentMul_coeff_eq (vPow d) p d.natAbs (fun i hi => by
    have hne : i ≠ d := fun h => by subst h; omega
    simp [vPow, hne])]
  rw [finSumInt_single d.natAbs d (Nat.le_refl _) _ (fun i hi => by
    simp [vPow, hi])]
  simp [vPow]

private lemma vPow_mul (a b : Int) : laurentMul (vPow a) (vPow b) = vPow (a + b) :=
  laurent_ext fun k => by
    rw [congrFun (laurentMul_vPow_left a (vPow b)) k]
    by_cases h : k = a + b
    · subst h
      have h' : a + b - a = b := by omega
      simp [vPow, h']
    · have h' : k - a ≠ b := by omega
      simp [vPow, h, h']

private lemma laurentMul_one_left (p : LaurentZ) : laurentMul laurentOne p = p :=
  laurent_ext fun k => by
    rw [laurentOne, congrFun (laurentMul_vPow_left 0 p) k, Int.sub_zero]

private lemma laurentMul_comm (p q : LaurentZ) : laurentMul p q = laurentMul q p :=
  laurent_ext fun k => by
    rcases p.hasBound with ⟨N₁, h₁⟩
    rcases q.hasBound with ⟨N₂, h₂⟩
    let M := max N₁ N₂ + k.natAbs
    rw [laurentMul_coeff_eq p q M (fun i hi => h₁ i (by omega)),
        laurentMul_coeff_eq q p M (fun i hi => h₂ i (by omega))]
    have hneg : finSumInt M (fun i => q.coeff i * p.coeff (k - i)) =
        finSumInt M (fun i => p.coeff (k - (-i)) * q.coeff (-i)) := by
      rw [← finSumInt_neg_idx M (fun i => p.coeff (k - (-i)) * q.coeff (-i))]
      exact finSumInt_congr M (fun i _ => by rw [Int.neg_neg, Int.mul_comm])
    rw [hneg]
    have hsub : finSumInt M (fun i => p.coeff (k - (-i)) * q.coeff (-i)) =
        finSumInt M (fun i => p.coeff (i + k) * q.coeff (-i)) :=
      finSumInt_congr M (fun i _ => by
        have hke : k - -i = i + k := by omega
        rw [hke])
    rw [hsub]
    have hshift := finSumInt_shift N₁ M (-k) (fun i => p.coeff i * q.coeff (k - i))
      (fun i hi => by rw [h₁ i hi, Int.zero_mul]) (by omega)
    have hcongr : finSumInt M (fun i => p.coeff (i + k) * q.coeff (-i)) =
        finSumInt M (fun i => p.coeff (i - -k) * q.coeff (k - (i - -k))) :=
      finSumInt_congr M (fun i _ => by
        have h1 : i + k = i - -k := by omega
        have h2 : -i = k - (i - -k) := by omega
        rw [h1, ← h2])
    rw [hcongr, hshift]
    exact finSumInt_eq_of_zero_gt (by omega : N₁ ≤ M) (fun i => p.coeff i * q.coeff (k - i)) (fun i hi => by rw [h₁ i hi, Int.zero_mul])

private lemma laurentMul_one_right (p : LaurentZ) : laurentMul p laurentOne = p :=
  (laurentMul_comm p laurentOne).trans (laurentMul_one_left p)

private lemma laurentMul_add_left (p q r : LaurentZ) :
    laurentMul p (laurentAdd q r) = laurentAdd (laurentMul p q) (laurentMul p r) :=
  laurent_ext fun k => by
    rcases p.hasBound with ⟨N, hN⟩
    change (laurentMul p (laurentAdd q r)).coeff k = (laurentMul p q).coeff k + (laurentMul p r).coeff k
    rw [laurentMul_coeff_eq p (laurentAdd q r) N hN,
        laurentMul_coeff_eq p q N hN, laurentMul_coeff_eq p r N hN,
        ← finSumInt_add]
    exact finSumInt_congr N (fun i _ => Int.mul_add _ _ _)

private lemma laurentMul_add_right (p q r : LaurentZ) :
    laurentMul (laurentAdd p q) r = laurentAdd (laurentMul p r) (laurentMul q r) := by
  rw [laurentMul_comm, laurentMul_add_left, laurentMul_comm r p, laurentMul_comm r q]

private lemma laurentMul_assoc (p q r : LaurentZ) :
    laurentMul (laurentMul p q) r = laurentMul p (laurentMul q r) :=
  laurent_ext fun k => by
    rcases p.hasBound with ⟨N₁, h₁⟩
    rcases q.hasBound with ⟨N₂, h₂⟩
    have hpq : ∀ i : Int, i.natAbs > N₁ + N₂ → (laurentMul p q).coeff i = 0 := fun i hi => by
      rw [laurentMul_coeff_eq p q N₁ h₁]
      exact finSumInt_zero N₁ _ (fun a ha => by rw [h₂ (i - a) (by omega), Int.mul_zero])
    rw [laurentMul_coeff_eq (laurentMul p q) r (N₁ + N₂) hpq,
        laurentMul_coeff_eq p (laurentMul q r) N₁ h₁]
    have hL : finSumInt (N₁ + N₂) (fun s => (laurentMul p q).coeff s * r.coeff (k - s)) =
        finSumInt (N₁ + N₂) (fun s => finSumInt N₁ (fun a => p.coeff a * q.coeff (s - a) * r.coeff (k - s))) :=
      finSumInt_congr (N₁ + N₂) (fun s _ => by
        rw [laurentMul_coeff_eq p q N₁ h₁, ← finSumInt_mul_right])
    rw [hL, finSumInt_swap]
    have hR : finSumInt N₁ (fun a => p.coeff a * (laurentMul q r).coeff (k - a)) =
        finSumInt N₁ (fun a => finSumInt N₂ (fun b => p.coeff a * (q.coeff b * r.coeff (k - a - b)))) :=
      finSumInt_congr N₁ (fun a _ => by
        rw [laurentMul_coeff_eq q r N₂ h₂, ← finSumInt_mul_left])
    rw [hR]
    refine finSumInt_congr N₁ (fun a ha => ?_)
    have hshift := finSumInt_shift N₂ (N₁ + N₂) a
      (fun b => p.coeff a * (q.coeff b * r.coeff (k - a - b)))
      (fun b hb => by rw [h₂ b hb, Int.zero_mul, Int.mul_zero]) (by omega)
    rw [← hshift]
    refine finSumInt_congr (N₁ + N₂) (fun s _ => ?_)
    have hks : k - a - (s - a) = k - s := by omega
    rw [hks, Int.mul_assoc]

private lemma lBar_lBar (p : LaurentZ) : lBar (lBar p) = p :=
  laurent_ext fun k => by change p.coeff (- -k) = p.coeff k; rw [Int.neg_neg]

private lemma lBar_add (p q : LaurentZ) : lBar (laurentAdd p q) = laurentAdd (lBar p) (lBar q) :=
  laurent_ext fun _ => rfl

private lemma lBar_vPow (d : Int) : lBar (vPow d) = vPow (-d) :=
  laurent_ext fun k => by
    change (if -k = d then (1 : Int) else 0) = if k = -d then 1 else 0
    by_cases h : k = -d
    · simp [h]
    · have h' : -k ≠ d := by omega
      simp [h, h']

private lemma lBar_one : lBar laurentOne = laurentOne := lBar_vPow 0

private lemma lBar_mul (p q : LaurentZ) : lBar (laurentMul p q) = laurentMul (lBar p) (lBar q) :=
  laurent_ext fun k => by
    rcases p.hasBound with ⟨N, hN⟩
    have hNbar : ∀ i : Int, i.natAbs > N → (lBar p).coeff i = 0 := fun i hi => hN (-i) (by omega)
    change (laurentMul p q).coeff (-k) = _
    rw [laurentMul_coeff_eq p q N hN (-k), laurentMul_coeff_eq (lBar p) (lBar q) N hNbar k,
        ← finSumInt_neg_idx N]
    refine finSumInt_congr N (fun i _ => ?_)
    change p.coeff (-i) * q.coeff (-k - -i) = p.coeff (-i) * q.coeff (-(k - i))
    have heq : -k - -i = -(k - i) := by omega
    rw [heq]

private lemma laurent_exists_max_nonzero {p : LaurentZ} (hp : p ≠ laurentZero) :
    ∃ d : Int, p.coeff d ≠ 0 ∧ ∀ k : Int, k > d → p.coeff k = 0 := by
  rcases p.hasBound with ⟨N, hN⟩
  have haux : ∀ (M : Nat) (base : Int),
      (∃ k : Int, base ≤ k ∧ k < base + (M : Int) ∧ p.coeff k ≠ 0) →
      ∃ d : Int, base ≤ d ∧ d < base + (M : Int) ∧ p.coeff d ≠ 0 ∧
        ∀ k : Int, d < k → k < base + (M : Int) → p.coeff k = 0 := by
    intro M
    induction M with
    | zero => intro base ⟨k, h1, h2, _⟩; omega
    | succ m ih =>
      intro base ⟨k, h1, h2, hk⟩
      by_cases htop : p.coeff (base + (m : Int)) ≠ 0
      · exact ⟨base + (m : Int), by omega, by omega, htop, fun j hj1 hj2 => by omega⟩
      · have htop0 : p.coeff (base + (m : Int)) = 0 := Classical.byContradiction htop
        have hlt : k < base + (m : Int) := by
          by_cases hEq : k = base + (m : Int)
          · subst hEq; exact absurd htop0 hk
          · omega
        rcases ih base ⟨k, h1, hlt, hk⟩ with ⟨d, hd1, hd2, hdne, hdmax⟩
        refine ⟨d, hd1, by omega, hdne, fun j hj1 hj2 => ?_⟩
        by_cases hjEq : j = base + (m : Int)
        · rw [hjEq]; exact htop0
        · exact hdmax j hj1 (by omega)
  have hex : ∃ k : Int, p.coeff k ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    apply hp
    exact laurent_ext fun k => Classical.byContradiction fun hk => hno ⟨k, hk⟩
  rcases hex with ⟨k₀, hk₀⟩
  have hk0b : k₀.natAbs ≤ N := by
    apply Classical.byContradiction
    intro hgt
    exact hk₀ (hN k₀ (by omega))
  rcases haux (2 * N + 1) (-(N : Int)) ⟨k₀, by omega, by omega, hk₀⟩ with ⟨d, _, _, hdne, hdmax⟩
  refine ⟨d, hdne, fun j hj => ?_⟩
  by_cases hjlt : j < -(N : Int) + ((2 * N + 1 : Nat) : Int)
  · exact hdmax j hj hjlt
  · exact hN j (by omega)

private lemma laurentMul_ne_zero {p q : LaurentZ} (hp : p ≠ laurentZero) (hq : q ≠ laurentZero) :
    laurentMul p q ≠ laurentZero := by
  rcases laurent_exists_max_nonzero hp with ⟨d₁, hd₁, hmax₁⟩
  rcases laurent_exists_max_nonzero hq with ⟨d₂, hd₂, hmax₂⟩
  rcases p.hasBound with ⟨N, hN⟩
  intro hzero
  have hcoeff : (laurentMul p q).coeff (d₁ + d₂) = 0 := congrArg (fun x => x.coeff (d₁ + d₂)) hzero
  let M := max N d₁.natAbs
  rw [laurentMul_coeff_eq p q M (fun i hi => hN i (by omega))] at hcoeff
  rw [finSumInt_single M d₁ (Nat.le_max_right _ _) _ (fun i hi => by
    by_cases hgt : i > d₁
    · rw [hmax₁ i hgt, Int.zero_mul]
    · have hgt2 : d₁ + d₂ - i > d₂ := by omega
      rw [hmax₂ (d₁ + d₂ - i) hgt2, Int.mul_zero])] at hcoeff
  have hsub : d₁ + d₂ - d₁ = d₂ := by omega
  rw [hsub] at hcoeff
  rcases Int.mul_eq_zero.mp hcoeff with h1 | h2
  · exact hd₁ h1
  · exact hd₂ h2

private lemma laurentMul_cancel_left {p q₁ q₂ : LaurentZ} (hp : p ≠ laurentZero)
    (h : laurentMul p q₁ = laurentMul p q₂) : q₁ = q₂ := by
  have hdiff : laurentMul p (laurentAdd q₁ (laurentNeg q₂)) = laurentZero := by
    rw [laurentMul_add_left, h]
    apply laurent_ext; intro k
    have hneg : laurentMul p (laurentNeg q₂) = laurentNeg (laurentMul p q₂) := by
      apply laurent_ext; intro j
      rcases p.hasBound with ⟨N, hN⟩
      rw [laurentMul_coeff_eq p (laurentNeg q₂) N hN]
      change finSumInt N (fun i => p.coeff i * -(q₂.coeff (j - i))) = -(laurentMul p q₂).coeff j
      rw [laurentMul_coeff_eq p q₂ N hN]
      have hfn : finSumInt N (fun i => p.coeff i * -(q₂.coeff (j - i))) =
          finSumInt N (fun i => (-1) * (p.coeff i * q₂.coeff (j - i))) :=
        finSumInt_congr N (fun i _ => by rw [Int.mul_neg, Int.neg_one_mul])
      rw [hfn, finSumInt_mul_left, Int.neg_one_mul]
    rw [hneg]
    exact Int.add_right_neg _
  have hq : laurentAdd q₁ (laurentNeg q₂) = laurentZero := by
    apply Classical.byContradiction
    intro hne
    exact laurentMul_ne_zero hp hne hdiff
  exact laurent_ext fun k => by
    have hk : q₁.coeff k + -(q₂.coeff k) = 0 := congrArg (fun x => x.coeff k) hq
    omega

/-! ## Section 2: Quantum Numbers, Factorials, and Binomial Coefficients -/

private lemma qInt_coeff_closed (n : Nat) (k : Int) :
    (qInt n).coeff k =
      if -(n : Int) + 1 ≤ k ∧ k ≤ (n : Int) - 1 ∧ ((n : Int) - 1 - k) % 2 = 0 then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    have hno : ¬ (-(0 : Int) + 1 ≤ k ∧ k ≤ (0 : Int) - 1 ∧ ((0 : Int) - 1 - k) % 2 = 0) := by omega
    change (0 : Int) = if -(0 : Int) + 1 ≤ k ∧ k ≤ (0 : Int) - 1 ∧ ((0 : Int) - 1 - k) % 2 = 0 then 1 else 0
    rw [if_neg hno]
  | succ m ih =>
    change (vPow (Int.ofNat m)).coeff k + (laurentMul (vPow (-1)) (qInt m)).coeff k = _
    rw [congrFun (laurentMul_vPow_left (-1) (qInt m)) k, ih (k - -1)]
    have hkm : k - -1 = k + 1 := by omega
    rw [hkm]
    by_cases htop : k = (m : Int)
    · subst htop
      have h1 : (vPow (Int.ofNat m)).coeff (m : Int) = 1 := by simp [vPow]
      have h2 : ¬ (-(m : Int) + 1 ≤ (m : Int) + 1 ∧ (m : Int) + 1 ≤ (m : Int) - 1 ∧
          ((m : Int) - 1 - ((m : Int) + 1)) % 2 = 0) := by omega
      have h3 : -((m + 1 : Nat) : Int) + 1 ≤ (m : Int) ∧ (m : Int) ≤ ((m + 1 : Nat) : Int) - 1 ∧
          (((m + 1 : Nat) : Int) - 1 - (m : Int)) % 2 = 0 := by
        refine ⟨by omega, by omega, ?_⟩
        have hz : ((m + 1 : Nat) : Int) - 1 - (m : Int) = 0 := by omega
        rw [hz]; rfl
      rw [h1, if_neg h2, if_pos h3]; rfl
    · have h1 : (vPow (Int.ofNat m)).coeff k = 0 := by
        change (if k = Int.ofNat m then (1 : Int) else 0) = 0
        rw [if_neg (fun h => htop (by omega))]
      rw [h1, Int.zero_add]
      have hiff : (-(m : Int) + 1 ≤ k + 1 ∧ k + 1 ≤ (m : Int) - 1 ∧ ((m : Int) - 1 - (k + 1)) % 2 = 0) ↔
          (-((m + 1 : Nat) : Int) + 1 ≤ k ∧ k ≤ ((m + 1 : Nat) : Int) - 1 ∧ (((m + 1 : Nat) : Int) - 1 - k) % 2 = 0) := by
        constructor
        · rintro ⟨ha, hb, hc⟩
          refine ⟨by omega, by omega, ?_⟩
          have hd : ((m + 1 : Nat) : Int) - 1 - k = ((m : Int) - 1 - (k + 1)) + 2 := by omega
          rw [hd]; omega
        · rintro ⟨ha, hb, hc⟩
          refine ⟨by omega, by omega, ?_⟩
          have hd : (m : Int) - 1 - (k + 1) = (((m + 1 : Nat) : Int) - 1 - k) - 2 := by omega
          rw [hd]; omega
      by_cases hp : -(m : Int) + 1 ≤ k + 1 ∧ k + 1 ≤ (m : Int) - 1 ∧ ((m : Int) - 1 - (k + 1)) % 2 = 0
      · rw [if_pos hp, if_pos (hiff.mp hp)]
      · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]

private lemma qInt_ne_zero (n : Nat) : qInt (n + 1) ≠ laurentZero := by
  intro h
  have hc := congrArg (fun x => x.coeff (n : Int)) h
  rw [qInt_coeff_closed] at hc
  have hcond : -((n + 1 : Nat) : Int) + 1 ≤ (n : Int) ∧ (n : Int) ≤ ((n + 1 : Nat) : Int) - 1 ∧
      (((n + 1 : Nat) : Int) - 1 - (n : Int)) % 2 = 0 := by
    refine ⟨by omega, by omega, ?_⟩
    have hz : ((n + 1 : Nat) : Int) - 1 - (n : Int) = 0 := by omega
    rw [hz]; rfl
  rw [if_pos hcond] at hc
  change (1 : Int) = 0 at hc
  omega

private lemma qFact_ne_zero (n : Nat) : qFact n ≠ laurentZero := by
  induction n with
  | zero =>
    intro h
    have hc := congrArg (fun x => x.coeff 0) h
    exact absurd hc (by decide)
  | succ k ih =>
    exact laurentMul_ne_zero (qInt_ne_zero k) ih

private lemma lBar_qInt (n : Nat) : lBar (qInt n) = qInt n :=
  laurent_ext fun k => by
    change (qInt n).coeff (-k) = (qInt n).coeff k
    rw [qInt_coeff_closed, qInt_coeff_closed]
    have hiff : (-(n : Int) + 1 ≤ -k ∧ -k ≤ (n : Int) - 1 ∧ ((n : Int) - 1 - -k) % 2 = 0) ↔
        (-(n : Int) + 1 ≤ k ∧ k ≤ (n : Int) - 1 ∧ ((n : Int) - 1 - k) % 2 = 0) := by
      constructor
      · rintro ⟨ha, hb, hc⟩
        refine ⟨by omega, by omega, ?_⟩
        have hd : (n : Int) - 1 - k = ((n : Int) - 1 - -k) - 2 * k := by omega
        rw [hd]; omega
      · rintro ⟨ha, hb, hc⟩
        refine ⟨by omega, by omega, ?_⟩
        have hd : (n : Int) - 1 - -k = ((n : Int) - 1 - k) + 2 * k := by omega
        rw [hd]; omega
    by_cases hp : -(n : Int) + 1 ≤ -k ∧ -k ≤ (n : Int) - 1 ∧ ((n : Int) - 1 - -k) % 2 = 0
    · rw [if_pos hp, if_pos (hiff.mp hp)]
    · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]

private lemma lBar_qFact (n : Nat) : lBar (qFact n) = qFact n := by
  induction n with
  | zero => exact lBar_one
  | succ k ih =>
    change lBar (laurentMul (qInt (k + 1)) (qFact k)) = laurentMul (qInt (k + 1)) (qFact k)
    rw [lBar_mul, lBar_qInt, ih]

private lemma qInt_add_identity (m n : Nat) :
    laurentAdd
      (laurentMul (vPow (Int.ofNat (n + 1))) (qInt (m + 1)))
      (laurentMul (vPow (-(Int.ofNat (m + 1)))) (qInt (n + 1))) =
    qInt (m + n + 2) :=
  laurent_ext fun k => by
    change (laurentMul (vPow (Int.ofNat (n + 1))) (qInt (m + 1))).coeff k +
        (laurentMul (vPow (-(Int.ofNat (m + 1)))) (qInt (n + 1))).coeff k =
      (qInt (m + n + 2)).coeff k
    rw [congrFun (laurentMul_vPow_left (Int.ofNat (n + 1)) (qInt (m + 1))) k,
        congrFun (laurentMul_vPow_left (-(Int.ofNat (m + 1))) (qInt (n + 1))) k,
        qInt_coeff_closed, qInt_coeff_closed, qInt_coeff_closed]
    have hnm1 : Int.ofNat (n + 1) = (n : Int) + 1 := rfl
    have hmm1 : Int.ofNat (m + 1) = (m : Int) + 1 := rfl
    have hP1 : (-((m + 1 : Nat) : Int) + 1 ≤ k - Int.ofNat (n + 1) ∧
        k - Int.ofNat (n + 1) ≤ ((m + 1 : Nat) : Int) - 1 ∧
        (((m + 1 : Nat) : Int) - 1 - (k - Int.ofNat (n + 1))) % 2 = 0) ↔
        ((n : Int) - (m : Int) + 1 ≤ k ∧ k ≤ (m : Int) + (n : Int) + 1 ∧
         ((m : Int) + (n : Int) + 1 - k) % 2 = 0) := by
      rw [hnm1]
      constructor <;> (rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, by omega⟩)
    have hP2 : (-((n + 1 : Nat) : Int) + 1 ≤ k - -(Int.ofNat (m + 1)) ∧
        k - -(Int.ofNat (m + 1)) ≤ ((n + 1 : Nat) : Int) - 1 ∧
        (((n + 1 : Nat) : Int) - 1 - (k - -(Int.ofNat (m + 1)))) % 2 = 0) ↔
        (-((m : Int) + (n : Int) + 1) ≤ k ∧ k ≤ (n : Int) - (m : Int) - 1 ∧
         ((m : Int) + (n : Int) + 1 - k) % 2 = 0) := by
      rw [hmm1]
      constructor <;> (rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, by omega⟩)
    have hP3 : (-((m + n + 2 : Nat) : Int) + 1 ≤ k ∧
        k ≤ ((m + n + 2 : Nat) : Int) - 1 ∧
        (((m + n + 2 : Nat) : Int) - 1 - k) % 2 = 0) ↔
        (-((m : Int) + (n : Int) + 1) ≤ k ∧ k ≤ (m : Int) + (n : Int) + 1 ∧
         ((m : Int) + (n : Int) + 1 - k) % 2 = 0) := by
      constructor <;> (rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, by omega⟩)
    by_cases h1 : (n : Int) - (m : Int) + 1 ≤ k ∧ k ≤ (m : Int) + (n : Int) + 1 ∧
        ((m : Int) + (n : Int) + 1 - k) % 2 = 0
    · have h2 : ¬ (-((m : Int) + (n : Int) + 1) ≤ k ∧ k ≤ (n : Int) - (m : Int) - 1 ∧
          ((m : Int) + (n : Int) + 1 - k) % 2 = 0) := by omega
      have h3 : -((m : Int) + (n : Int) + 1) ≤ k ∧ k ≤ (m : Int) + (n : Int) + 1 ∧
          ((m : Int) + (n : Int) + 1 - k) % 2 = 0 := ⟨by omega, h1.2.1, h1.2.2⟩
      rw [if_pos (hP1.mpr h1), if_neg (fun h => h2 (hP2.mp h)), if_pos (hP3.mpr h3)]
      rfl
    · by_cases h2 : -((m : Int) + (n : Int) + 1) ≤ k ∧ k ≤ (n : Int) - (m : Int) - 1 ∧
          ((m : Int) + (n : Int) + 1 - k) % 2 = 0
      · have h3 : -((m : Int) + (n : Int) + 1) ≤ k ∧ k ≤ (m : Int) + (n : Int) + 1 ∧
            ((m : Int) + (n : Int) + 1 - k) % 2 = 0 := ⟨h2.1, by omega, h2.2.2⟩
        rw [if_neg (fun h => h1 (hP1.mp h)), if_pos (hP2.mpr h2), if_pos (hP3.mpr h3)]
        rfl
      · have h3 : ¬ (-((m : Int) + (n : Int) + 1) ≤ k ∧ k ≤ (m : Int) + (n : Int) + 1 ∧
            ((m : Int) + (n : Int) + 1 - k) % 2 = 0) := by
          rintro ⟨ha, hb, hc⟩
          by_cases hcmp : k ≥ (n : Int) - (m : Int) + 1
          · exact h1 ⟨hcmp, hb, hc⟩
          · by_cases hcmp2 : k ≤ (n : Int) - (m : Int) - 1
            · exact h2 ⟨ha, hcmp2, hc⟩
            · have heq : k = (n : Int) - (m : Int) := by omega
              subst heq
              omega
        rw [if_neg (fun h => h1 (hP1.mp h)), if_neg (fun h => h2 (hP2.mp h)),
            if_neg (fun h => h3 (hP3.mp h))]
        rfl

private lemma qBinom_mul_qFact (m n : Nat) :
    laurentMul (qBinom m n) (laurentMul (qFact m) (qFact n)) = qFact (m + n) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.zero_add, qBinom]
    change laurentMul laurentOne (laurentMul laurentOne (qFact n)) = qFact n
    rw [laurentMul_one_left, laurentMul_one_left]
  | succ m ih =>
    induction n with
    | zero =>
      rw [Nat.add_zero]
      simp only [qBinom]
      change laurentMul laurentOne (laurentMul (qFact (m + 1)) laurentOne) = qFact (m + 1)
      rw [laurentMul_one_left, laurentMul_one_right]
    | succ n ihn =>
      rw [qBinom]
      rw [laurentMul_add_right]
      have hT1 : laurentMul (laurentMul (vPow (Int.ofNat (n + 1))) (qBinom m (n + 1)))
          (laurentMul (qFact (m + 1)) (qFact (n + 1))) =
          laurentMul (laurentMul (vPow (Int.ofNat (n + 1))) (qInt (m + 1))) (qFact (m + n + 1)) := by
        have hf : qFact (m + 1) = laurentMul (qInt (m + 1)) (qFact m) := rfl
        rw [hf]
        have hstep := ih (n + 1)
        have hre : laurentMul (laurentMul (vPow (Int.ofNat (n + 1))) (qBinom m (n + 1)))
            (laurentMul (laurentMul (qInt (m + 1)) (qFact m)) (qFact (n + 1))) =
            laurentMul (laurentMul (vPow (Int.ofNat (n + 1))) (qInt (m + 1)))
              (laurentMul (qBinom m (n + 1)) (laurentMul (qFact m) (qFact (n + 1)))) := by
          rw [laurentMul_assoc, laurentMul_assoc, laurentMul_assoc]
          apply congrArg (laurentMul (vPow (Int.ofNat (n + 1))))
          rw [← laurentMul_assoc (qBinom m (n + 1)), laurentMul_comm (qBinom m (n + 1)) (qInt (m + 1)),
              laurentMul_assoc]
        rw [hre, hstep]
        have hidx : m + (n + 1) = m + n + 1 := by omega
        rw [hidx]
      have hT2 : laurentMul (laurentMul (vPow (-(Int.ofNat (m + 1)))) (qBinom (m + 1) n))
          (laurentMul (qFact (m + 1)) (qFact (n + 1))) =
          laurentMul (laurentMul (vPow (-(Int.ofNat (m + 1)))) (qInt (n + 1))) (qFact (m + n + 1)) := by
        have hf : qFact (n + 1) = laurentMul (qInt (n + 1)) (qFact n) := rfl
        rw [hf]
        have hre : laurentMul (laurentMul (vPow (-(Int.ofNat (m + 1)))) (qBinom (m + 1) n))
            (laurentMul (qFact (m + 1)) (laurentMul (qInt (n + 1)) (qFact n))) =
            laurentMul (laurentMul (vPow (-(Int.ofNat (m + 1)))) (qInt (n + 1)))
              (laurentMul (qBinom (m + 1) n) (laurentMul (qFact (m + 1)) (qFact n))) := by
          rw [laurentMul_assoc, laurentMul_assoc]
          apply congrArg (laurentMul (vPow (-(Int.ofNat (m + 1)))))
          rw [← laurentMul_assoc (qFact (m + 1)) (qInt (n + 1)),
              laurentMul_comm (qFact (m + 1)) (qInt (n + 1)),
              laurentMul_assoc (qInt (n + 1)),
              ← laurentMul_assoc (qBinom (m + 1) n) (qInt (n + 1)),
              laurentMul_comm (qBinom (m + 1) n) (qInt (n + 1)),
              laurentMul_assoc]
        rw [hre, ihn]
        have hidx : m + 1 + n = m + n + 1 := by omega
        rw [hidx]
      change laurentAdd
        (laurentMul (laurentMul (vPow (Int.ofNat (n + 1))) (qBinom m (n + 1)))
          (laurentMul (qFact (m + 1)) (qFact (n + 1))))
        (laurentMul (laurentMul (vPow (-(Int.ofNat (m + 1)))) (qBinom (m + 1) n))
          (laurentMul (qFact (m + 1)) (qFact (n + 1)))) = qFact (m + 1 + (n + 1))
      rw [hT1, hT2, ← laurentMul_add_right, qInt_add_identity]
      have hidx : m + 1 + (n + 1) = m + n + 2 := by omega
      rw [hidx]; rfl

private lemma qBinom_comm (m n : Nat) : qBinom m n = qBinom n m := by
  apply laurentMul_cancel_left (laurentMul_ne_zero (qFact_ne_zero m) (qFact_ne_zero n))
  rw [laurentMul_comm _ (qBinom m n), qBinom_mul_qFact,
      laurentMul_comm _ (qBinom n m), laurentMul_comm (qFact m) (qFact n),
      qBinom_mul_qFact, Nat.add_comm]

private lemma qBinom_assoc (a b c : Nat) :
    laurentMul (qBinom a b) (qBinom (a + b) c) =
      laurentMul (qBinom b c) (qBinom a (b + c)) := by
  have hne : laurentMul (qFact a) (laurentMul (qFact b) (qFact c)) ≠ laurentZero :=
    laurentMul_ne_zero (qFact_ne_zero a) (laurentMul_ne_zero (qFact_ne_zero b) (qFact_ne_zero c))
  apply laurentMul_cancel_left hne
  have hL : laurentMul (laurentMul (qFact a) (laurentMul (qFact b) (qFact c)))
      (laurentMul (qBinom a b) (qBinom (a + b) c)) = qFact (a + b + c) := by
    have h1 : laurentMul (laurentMul (qFact a) (laurentMul (qFact b) (qFact c)))
        (laurentMul (qBinom a b) (qBinom (a + b) c)) =
        laurentMul (qBinom (a + b) c)
          (laurentMul (laurentMul (qBinom a b) (laurentMul (qFact a) (qFact b))) (qFact c)) := by
      rw [← laurentMul_assoc (qFact a) (qFact b) (qFact c),
          laurentMul_comm (laurentMul (laurentMul (qFact a) (qFact b)) (qFact c)),
          laurentMul_comm (qBinom a b) (qBinom (a + b) c),
          laurentMul_assoc (qBinom (a + b) c),
          ← laurentMul_assoc (qBinom a b)]
    rw [h1, qBinom_mul_qFact a b, qBinom_mul_qFact (a + b) c]
  have hR : laurentMul (laurentMul (qFact a) (laurentMul (qFact b) (qFact c)))
      (laurentMul (qBinom b c) (qBinom a (b + c))) = qFact (a + b + c) := by
    have h1 : laurentMul (laurentMul (qFact a) (laurentMul (qFact b) (qFact c)))
        (laurentMul (qBinom b c) (qBinom a (b + c))) =
        laurentMul (qBinom a (b + c))
          (laurentMul (qFact a) (laurentMul (qBinom b c) (laurentMul (qFact b) (qFact c)))) := by
      rw [laurentMul_comm (qBinom b c) (qBinom a (b + c)),
          laurentMul_comm (laurentMul (qFact a) (laurentMul (qFact b) (qFact c))),
          laurentMul_assoc (qBinom a (b + c)),
          ← laurentMul_assoc (qBinom b c) (qFact a),
          laurentMul_comm (qBinom b c) (qFact a),
          laurentMul_assoc (qFact a)]
    rw [h1, qBinom_mul_qFact b c, qBinom_mul_qFact a (b + c), ← Nat.add_assoc]
  exact hL.trans hR.symm

private lemma lBar_qBinom (m n : Nat) : lBar (qBinom m n) = qBinom m n := by
  apply laurentMul_cancel_left (laurentMul_ne_zero (qFact_ne_zero m) (qFact_ne_zero n))
  rw [laurentMul_comm _ (lBar (qBinom m n)), laurentMul_comm _ (qBinom m n)]
  have h1 : laurentMul (lBar (qBinom m n)) (laurentMul (qFact m) (qFact n)) =
      lBar (laurentMul (qBinom m n) (laurentMul (qFact m) (qFact n))) := by
    rw [lBar_mul, lBar_mul, lBar_qFact, lBar_qFact]
  rw [h1, qBinom_mul_qFact, lBar_qFact]

private lemma qBinom_one_left (n : Nat) : qBinom 1 n = qInt (n + 1) := by
  apply laurentMul_cancel_left (qFact_ne_zero n)
  have h1 := qBinom_mul_qFact 1 n
  have hf1 : qFact 1 = laurentOne := by
    change laurentMul (qInt 1) laurentOne = laurentOne
    rw [laurentMul_one_right]
    apply laurent_ext; intro k
    rw [qInt_coeff_closed]
    by_cases hk : k = 0
    · subst hk; simp [laurentOne, vPow]
    · have hno : ¬ (-(1 : Int) + 1 ≤ k ∧ k ≤ (1 : Int) - 1 ∧ ((1 : Int) - 1 - k) % 2 = 0) := by omega
      change (if -(1 : Int) + 1 ≤ k ∧ k ≤ (1 : Int) - 1 ∧ ((1 : Int) - 1 - k) % 2 = 0 then (1 : Int) else 0) =
        if k = 0 then 1 else 0
      rw [if_neg hno, if_neg hk]
  rw [hf1, laurentMul_one_left] at h1
  rw [laurentMul_comm (qFact n) (qBinom 1 n), h1, Nat.add_comm 1 n, laurentMul_comm]
  rfl

private lemma qBinom_nonneg (m n : Nat) (k : Int) : (qBinom m n).coeff k ≥ 0 := by
  induction m generalizing n k with
  | zero =>
    rw [qBinom]
    change (if k = 0 then (1 : Int) else 0) ≥ 0
    by_cases hk : k = 0 <;> simp [hk]
  | succ m ih =>
    induction n generalizing k with
    | zero =>
      simp only [qBinom]
      change (if k = 0 then (1 : Int) else 0) ≥ 0
      by_cases hk : k = 0 <;> simp [hk]
    | succ n ihn =>
      rw [qBinom]
      change (laurentMul (vPow (Int.ofNat (n + 1))) (qBinom m (n + 1))).coeff k +
          (laurentMul (vPow (-(Int.ofNat (m + 1)))) (qBinom (m + 1) n)).coeff k ≥ 0
      rw [congrFun (laurentMul_vPow_left _ _) k, congrFun (laurentMul_vPow_left _ _) k]
      have h1 := ih (n + 1) (k - Int.ofNat (n + 1))
      have h2 := ihn (k - -(Int.ofNat (m + 1)))
      omega

/-! ## Section 3: Algebraic Method (1) — `{}_𝒜 U⁺(sl₂)`, Bar Involution, and Canonical Basis -/

private lemma uPlus_ext {x y : UPlusInt} (h : ∀ n : Nat, x.coeff n = y.coeff n) : x = y := by
  cases x; cases y
  have hf : _ = _ := funext h
  subst hf; rfl

private lemma finSumLaurent_congr (k : Nat) {f g : Nat → LaurentZ}
    (h : ∀ m : Nat, m ≤ k → f m = g m) : finSumLaurent k f = finSumLaurent k g := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ l ih =>
    change laurentAdd (finSumLaurent l f) (f (l + 1)) = laurentAdd (finSumLaurent l g) (g (l + 1))
    rw [ih (fun m hm => h m (by omega)), h (l + 1) (Nat.le_refl _)]

private lemma finSumLaurent_zero (k : Nat) (f : Nat → LaurentZ)
    (h : ∀ m : Nat, m ≤ k → f m = laurentZero) : finSumLaurent k f = laurentZero := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ l ih =>
    change laurentAdd (finSumLaurent l f) (f (l + 1)) = laurentZero
    rw [ih (fun m hm => h m (by omega)), h (l + 1) (Nat.le_refl _), laurentAdd_zero_left]

private lemma finSumLaurent_add (k : Nat) (f g : Nat → LaurentZ) :
    finSumLaurent k (fun m => laurentAdd (f m) (g m)) =
      laurentAdd (finSumLaurent k f) (finSumLaurent k g) := by
  induction k with
  | zero => rfl
  | succ l ih =>
    change laurentAdd (finSumLaurent l (fun m => laurentAdd (f m) (g m))) (laurentAdd (f (l + 1)) (g (l + 1))) =
      laurentAdd (laurentAdd (finSumLaurent l f) (f (l + 1))) (laurentAdd (finSumLaurent l g) (g (l + 1)))
    rw [ih, laurentAdd_assoc, ← laurentAdd_assoc (finSumLaurent l g),
        laurentAdd_comm (finSumLaurent l g) (f (l + 1)),
        laurentAdd_assoc (f (l + 1)), ← laurentAdd_assoc]

private lemma finSumLaurent_mul_left (k : Nat) (c : LaurentZ) (f : Nat → LaurentZ) :
    finSumLaurent k (fun m => laurentMul c (f m)) = laurentMul c (finSumLaurent k f) := by
  induction k with
  | zero => rfl
  | succ l ih =>
    change laurentAdd (finSumLaurent l (fun m => laurentMul c (f m))) (laurentMul c (f (l + 1))) =
      laurentMul c (laurentAdd (finSumLaurent l f) (f (l + 1)))
    rw [ih, laurentMul_add_left]

private lemma finSumLaurent_mul_right (k : Nat) (f : Nat → LaurentZ) (c : LaurentZ) :
    finSumLaurent k (fun m => laurentMul (f m) c) = laurentMul (finSumLaurent k f) c := by
  induction k with
  | zero => rfl
  | succ l ih =>
    change laurentAdd (finSumLaurent l (fun m => laurentMul (f m) c)) (laurentMul (f (l + 1)) c) =
      laurentMul (laurentAdd (finSumLaurent l f) (f (l + 1))) c
    rw [ih, laurentMul_add_right]

private lemma finSumLaurent_lBar (k : Nat) (f : Nat → LaurentZ) :
    lBar (finSumLaurent k f) = finSumLaurent k (fun m => lBar (f m)) := by
  induction k with
  | zero => rfl
  | succ l ih =>
    change lBar (laurentAdd (finSumLaurent l f) (f (l + 1))) =
      laurentAdd (finSumLaurent l (fun m => lBar (f m))) (lBar (f (l + 1)))
    rw [lBar_add, ih]

private lemma finSumLaurent_single (k d : Nat) (hd : d ≤ k) (f : Nat → LaurentZ)
    (hz : ∀ m : Nat, m ≤ k → m ≠ d → f m = laurentZero) : finSumLaurent k f = f d := by
  induction k with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0; rfl
  | succ l ih =>
    change laurentAdd (finSumLaurent l f) (f (l + 1)) = f d
    by_cases hle : d ≤ l
    · rw [ih hle (fun m hm hne => hz m (by omega) hne), hz (l + 1) (Nat.le_refl _) (by omega),
          laurentAdd_zero_right]
    · have hdEq : d = l + 1 := by omega
      subst hdEq
      rw [finSumLaurent_zero l f (fun m hm => hz m (by omega) (by omega)), laurentAdd_zero_left]

private lemma finSumLaurent_succ_shift (k : Nat) (f : Nat → LaurentZ) :
    finSumLaurent (k + 1) f = laurentAdd (f 0) (finSumLaurent k (fun m => f (m + 1))) := by
  induction k with
  | zero => rfl
  | succ l ih =>
    change laurentAdd (finSumLaurent (l + 1) f) (f (l + 2)) =
      laurentAdd (f 0) (laurentAdd (finSumLaurent l (fun m => f (m + 1))) (f (l + 2)))
    rw [ih, laurentAdd_assoc]

private lemma finSumLaurent_rev (k : Nat) (f : Nat → LaurentZ) :
    finSumLaurent k (fun m => f (k - m)) = finSumLaurent k f := by
  induction k generalizing f with
  | zero => rfl
  | succ l ih =>
    rw [finSumLaurent_succ_shift]
    have hcongr : finSumLaurent l (fun m => f (l + 1 - (m + 1))) =
        finSumLaurent l (fun m => f (l - m)) :=
      finSumLaurent_congr l (fun m _ => congrArg f (by omega))
    rw [hcongr, ih f, Nat.sub_zero, laurentAdd_comm]
    rfl

private lemma finSumLaurent_tri_swap (k : Nat) (f : Nat → Nat → LaurentZ) :
    finSumLaurent k (fun s => finSumLaurent s (fun a => f a (s - a))) =
      finSumLaurent k (fun a => finSumLaurent (k - a) (fun b => f a b)) := by
  induction k generalizing f with
  | zero => rfl
  | succ l ih =>
    change laurentAdd (finSumLaurent l (fun s => finSumLaurent s (fun a => f a (s - a))))
        (finSumLaurent (l + 1) (fun a => f a (l + 1 - a))) =
      finSumLaurent (l + 1) (fun a => finSumLaurent (l + 1 - a) (fun b => f a b))
    rw [ih f]
    have hR : finSumLaurent (l + 1) (fun a => finSumLaurent (l + 1 - a) (fun b => f a b)) =
        laurentAdd (finSumLaurent l (fun a => laurentAdd (finSumLaurent (l - a) (fun b => f a b)) (f a (l + 1 - a))))
          (f (l + 1) 0) := by
      change laurentAdd (finSumLaurent l (fun a => finSumLaurent (l + 1 - a) (fun b => f a b)))
          (finSumLaurent (l + 1 - (l + 1)) (fun b => f (l + 1) b)) = _
      have h0 : l + 1 - (l + 1) = 0 := Nat.sub_self _
      rw [h0]
      apply congrArg (fun z => laurentAdd z (f (l + 1) 0))
      refine finSumLaurent_congr l (fun a ha => ?_)
      have hsub : l + 1 - a = (l - a) + 1 := by omega
      rw [hsub]; rfl
    rw [hR, finSumLaurent_add]
    change laurentAdd (finSumLaurent l (fun a => finSumLaurent (l - a) (fun b => f a b)))
        (laurentAdd (finSumLaurent l (fun a => f a (l + 1 - a))) (f (l + 1) (l + 1 - (l + 1)))) = _
    have h0 : l + 1 - (l + 1) = 0 := Nat.sub_self _
    rw [h0, laurentAdd_assoc]

private lemma uAdd_assoc (x y z : UPlusInt) : uAdd (uAdd x y) z = uAdd x (uAdd y z) :=
  uPlus_ext fun n => laurentAdd_assoc (x.coeff n) (y.coeff n) (z.coeff n)

private lemma uAdd_comm (x y : UPlusInt) : uAdd x y = uAdd y x :=
  uPlus_ext fun n => laurentAdd_comm (x.coeff n) (y.coeff n)

private lemma uAdd_zero_left (x : UPlusInt) : uAdd uZero x = x :=
  uPlus_ext fun n => laurentAdd_zero_left (x.coeff n)

private lemma uAdd_neg_left (x : UPlusInt) : uAdd (uNeg x) x = uZero :=
  uPlus_ext fun n => laurentAdd_neg_left (x.coeff n)

private lemma uMul_comm (x y : UPlusInt) : uMul x y = uMul y x :=
  uPlus_ext fun k => by
    change finSumLaurent k (fun m => laurentMul (qBinom m (k - m)) (laurentMul (x.coeff m) (y.coeff (k - m)))) =
      finSumLaurent k (fun m => laurentMul (qBinom m (k - m)) (laurentMul (y.coeff m) (x.coeff (k - m))))
    rw [← finSumLaurent_rev k (fun m => laurentMul (qBinom m (k - m)) (laurentMul (y.coeff m) (x.coeff (k - m))))]
    refine finSumLaurent_congr k (fun m hm => ?_)
    have hsub : k - (k - m) = m := by omega
    rw [hsub, qBinom_comm m (k - m), laurentMul_comm (x.coeff m) (y.coeff (k - m))]

private lemma uMul_assoc (x y z : UPlusInt) : uMul (uMul x y) z = uMul x (uMul y z) :=
  uPlus_ext fun k => by
    change finSumLaurent k (fun s => laurentMul (qBinom s (k - s))
        (laurentMul (finSumLaurent s (fun a => laurentMul (qBinom a (s - a)) (laurentMul (x.coeff a) (y.coeff (s - a)))))
          (z.coeff (k - s)))) =
      finSumLaurent k (fun a => laurentMul (qBinom a (k - a))
        (laurentMul (x.coeff a)
          (finSumLaurent (k - a) (fun b => laurentMul (qBinom b (k - a - b)) (laurentMul (y.coeff b) (z.coeff (k - a - b)))))))
    have hL : finSumLaurent k (fun s => laurentMul (qBinom s (k - s))
        (laurentMul (finSumLaurent s (fun a => laurentMul (qBinom a (s - a)) (laurentMul (x.coeff a) (y.coeff (s - a)))))
          (z.coeff (k - s)))) =
      finSumLaurent k (fun s => finSumLaurent s (fun a =>
        laurentMul (laurentMul (qBinom a (s - a)) (qBinom (a + (s - a)) (k - (a + (s - a)))))
          (laurentMul (x.coeff a) (laurentMul (y.coeff (s - a)) (z.coeff (k - (a + (s - a)))))))) := by
      refine finSumLaurent_congr k (fun s _ => ?_)
      rw [← finSumLaurent_mul_right, ← finSumLaurent_mul_left]
      refine finSumLaurent_congr s (fun a ha => ?_)
      have has : a + (s - a) = s := by omega
      rw [has, laurentMul_assoc (qBinom a (s - a)),
          ← laurentMul_assoc (qBinom s (k - s)),
          laurentMul_comm (qBinom s (k - s)) (qBinom a (s - a)),
          laurentMul_assoc (x.coeff a)]
    have hR : finSumLaurent k (fun a => laurentMul (qBinom a (k - a))
        (laurentMul (x.coeff a)
          (finSumLaurent (k - a) (fun b => laurentMul (qBinom b (k - a - b)) (laurentMul (y.coeff b) (z.coeff (k - a - b))))))) =
      finSumLaurent k (fun a => finSumLaurent (k - a) (fun b =>
        laurentMul (laurentMul (qBinom b (k - a - b)) (qBinom a (b + (k - a - b))))
          (laurentMul (x.coeff a) (laurentMul (y.coeff b) (z.coeff (k - a - b)))))) := by
      refine finSumLaurent_congr k (fun a ha => ?_)
      rw [← finSumLaurent_mul_left, ← finSumLaurent_mul_left]
      refine finSumLaurent_congr (k - a) (fun b hb => ?_)
      have hka : b + (k - a - b) = k - a := by omega
      rw [hka,
          ← laurentMul_assoc (x.coeff a) (qBinom b (k - a - b)),
          laurentMul_comm (x.coeff a) (qBinom b (k - a - b)),
          laurentMul_assoc (qBinom b (k - a - b)),
          ← laurentMul_assoc (qBinom a (k - a)) (qBinom b (k - a - b)),
          laurentMul_comm (qBinom a (k - a)) (qBinom b (k - a - b))]
    rw [hL, hR]
    refine (finSumLaurent_tri_swap k (fun a b =>
      laurentMul (laurentMul (qBinom a b) (qBinom (a + b) (k - (a + b))))
        (laurentMul (x.coeff a) (laurentMul (y.coeff b) (z.coeff (k - (a + b))))))).trans ?_
    refine finSumLaurent_congr k (fun a ha => finSumLaurent_congr (k - a) (fun b hb => ?_))
    have h1 : k - (a + b) = k - a - b := by omega
    rw [h1, qBinom_assoc a b (k - a - b)]

private lemma uMul_one_left (x : UPlusInt) : uMul uOne x = x :=
  uPlus_ext fun k => by
    change finSumLaurent k (fun m => laurentMul (qBinom m (k - m)) (laurentMul (if m = 0 then laurentOne else laurentZero) (x.coeff (k - m)))) =
      x.coeff k
    rw [finSumLaurent_single k 0 (Nat.zero_le k) _ (fun m _ hne => by
      simp [hne, laurentMul_zero_left, laurentMul_zero_right])]
    simp [qBinom, laurentMul_one_left]

private lemma uMul_add_left (x y z : UPlusInt) :
    uMul x (uAdd y z) = uAdd (uMul x y) (uMul x z) :=
  uPlus_ext fun k => by
    change finSumLaurent k (fun m => laurentMul (qBinom m (k - m)) (laurentMul (x.coeff m) (laurentAdd (y.coeff (k - m)) (z.coeff (k - m))))) =
      laurentAdd (finSumLaurent k _) (finSumLaurent k _)
    rw [← finSumLaurent_add]
    refine finSumLaurent_congr k (fun m _ => ?_)
    rw [laurentMul_add_left, laurentMul_add_left]

private lemma uMul_smul_right (c : LaurentZ) (x y : UPlusInt) :
    uMul x (uSmul c y) = uSmul c (uMul x y) :=
  uPlus_ext fun k => by
    change finSumLaurent k (fun m => laurentMul (qBinom m (k - m)) (laurentMul (x.coeff m) (laurentMul c (y.coeff (k - m))))) =
      laurentMul c (finSumLaurent k _)
    rw [← finSumLaurent_mul_left]
    refine finSumLaurent_congr k (fun m _ => ?_)
    rw [← laurentMul_assoc (x.coeff m) c, laurentMul_comm (x.coeff m) c,
        laurentMul_assoc c (x.coeff m), ← laurentMul_assoc (qBinom m (k - m)) c,
        laurentMul_comm (qBinom m (k - m)) c, laurentMul_assoc]

private lemma divPow_mul (m n : Nat) :
    uMul (divPow m) (divPow n) = uSmul (qBinom m n) (divPow (m + n)) :=
  uPlus_ext fun k => by
    change finSumLaurent k (fun i => laurentMul (qBinom i (k - i))
        (laurentMul (if i = m then laurentOne else laurentZero)
          (if k - i = n then laurentOne else laurentZero))) =
      laurentMul (qBinom m n) (if k = m + n then laurentOne else laurentZero)
    by_cases hk : k = m + n
    · subst hk
      rw [finSumLaurent_single (m + n) m (Nat.le_add_right m n) _ (fun i _ hne => by
        simp [hne, laurentMul_zero_left, laurentMul_zero_right])]
      have hsub : m + n - m = n := Nat.add_sub_cancel_left m n
      simp [hsub, laurentMul_one_right]
    · rw [if_neg hk, laurentMul_zero_right]
      refine finSumLaurent_zero k _ (fun i hi => ?_)
      by_cases him : i = m
      · subst him
        have hne : k - i ≠ n := by omega
        simp [hne, laurentMul_zero_right]
      · simp [him, laurentMul_zero_left, laurentMul_zero_right]

private lemma genEPow_eq (n : Nat) : genEPow n = uSmul (qFact n) (divPow n) := by
  induction n with
  | zero =>
    apply uPlus_ext; intro k
    change (divPow 0).coeff k = laurentMul laurentOne ((divPow 0).coeff k)
    rw [laurentMul_one_left]
  | succ k ih =>
    change uMul (divPow 1) (genEPow k) = uSmul (laurentMul (qInt (k + 1)) (qFact k)) (divPow (k + 1))
    rw [ih, uMul_smul_right, divPow_mul 1 k, qBinom_one_left, Nat.add_comm 1 k]
    apply uPlus_ext; intro j
    change laurentMul (qFact k) (laurentMul (qInt (k + 1)) ((divPow (k + 1)).coeff j)) =
      laurentMul (laurentMul (qInt (k + 1)) (qFact k)) ((divPow (k + 1)).coeff j)
    rw [← laurentMul_assoc, laurentMul_comm (qFact k) (qInt (k + 1))]

private lemma uBar_uBar (x : UPlusInt) : uBar (uBar x) = x :=
  uPlus_ext fun n => lBar_lBar (x.coeff n)

private lemma uBar_add (x y : UPlusInt) : uBar (uAdd x y) = uAdd (uBar x) (uBar y) :=
  uPlus_ext fun n => lBar_add (x.coeff n) (y.coeff n)

private lemma uBar_mul (x y : UPlusInt) : uBar (uMul x y) = uMul (uBar x) (uBar y) :=
  uPlus_ext fun k => by
    change lBar (finSumLaurent k _) = finSumLaurent k _
    rw [finSumLaurent_lBar]
    refine finSumLaurent_congr k (fun m _ => ?_)
    rw [lBar_mul, lBar_mul, lBar_qBinom]; rfl

private lemma uBar_smul (c : LaurentZ) (x : UPlusInt) :
    uBar (uSmul c x) = uSmul (lBar c) (uBar x) :=
  uPlus_ext fun n => lBar_mul c (x.coeff n)

private lemma uBar_divPow (n : Nat) : uBar (divPow n) = divPow n :=
  uPlus_ext fun k => by
    change lBar (if k = n then laurentOne else laurentZero) = if k = n then laurentOne else laurentZero
    by_cases hk : k = n
    · simp [hk, lBar_one]
    · simp [hk]; exact laurent_ext fun _ => rfl

private lemma canonical_basis_unique (n : Nat) :
    InLattice (divPow n) ∧
    uBar (divPow n) = divPow n ∧
    InSubLattice (uAdd (divPow n) (uNeg (divPow n))) ∧
    ∀ b : UPlusInt,
      InLattice b → uBar b = b → InSubLattice (uAdd b (uNeg (divPow n))) →
      b = divPow n := by
  refine ⟨?_, uBar_divPow n, ?_, ?_⟩
  · intro m k hk
    change (if m = n then laurentOne else laurentZero).coeff k = 0
    by_cases hm : m = n
    · have hne : k ≠ 0 := by omega
      simp [hm, laurentOne, vPow, hne]
    · simp [hm, laurentZero]
  · intro m k _
    change (divPow n).coeff m |>.coeff k |> fun c => c + -c = 0
    exact Int.add_right_neg _
  · intro b hLat hBar hSub
    apply uPlus_ext; intro m
    apply laurent_ext; intro k
    have hdiff_sub : ∀ j : Int, j ≥ 0 → (b.coeff m).coeff j + -((divPow n).coeff m).coeff j = 0 :=
      fun j hj => hSub m j hj
    have hdiff_bar : ∀ j : Int, (b.coeff m).coeff (-j) = (b.coeff m).coeff j :=
      fun j => congrArg (fun x => (x.coeff m).coeff j) hBar
    have hdiv_bar : ∀ j : Int, ((divPow n).coeff m).coeff (-j) = ((divPow n).coeff m).coeff j :=
      fun j => congrArg (fun x => (x.coeff m).coeff j) (uBar_divPow n)
    by_cases hk : k ≥ 0
    · have h0 := hdiff_sub k hk
      omega
    · have hpos : -k ≥ 0 := by omega
      have h0 := hdiff_sub (-k) hpos
      rw [hdiff_bar k, hdiv_bar k] at h0
      omega

/-! ## Section 4: Geometric Quiver Method (2) — Grassmannian IC & Isomorphism -/

private lemma schubertCells_countFalse (m n : Nat) (w : List Bool) (hw : w ∈ schubertCells m n) :
    countFalse w = n := by
  induction m generalizing n w with
  | zero =>
    induction n generalizing w with
    | zero =>
      simp [schubertCells] at hw
      subst hw; rfl
    | succ n ihn =>
      simp only [schubertCells, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      exact congrArg (· + 1) (ihn u hu)
  | succ m ihm =>
    induction n generalizing w with
    | zero =>
      simp only [schubertCells, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      exact ihm 0 u hu
    | succ n ihn =>
      simp only [schubertCells, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact ihm (n + 1) u hu
      · exact congrArg (· + 1) (ihn u hu)

private lemma schubertCells_cellDim_le (m n : Nat) (w : List Bool) (hw : w ∈ schubertCells m n) :
    cellDim w ≤ m * n := by
  induction m generalizing n w with
  | zero =>
    induction n generalizing w with
    | zero =>
      simp [schubertCells] at hw
      subst hw; exact Nat.le_refl 0
    | succ n ihn =>
      simp only [schubertCells, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      exact ihn u hu
  | succ m ihm =>
    induction n generalizing w with
    | zero =>
      simp only [schubertCells, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      have h0 := ihm 0 u hu
      have hcf := schubertCells_countFalse m 0 u hu
      change countFalse u + cellDim u ≤ (m + 1) * 0
      omega
    | succ n ihn =>
      simp only [schubertCells, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · have hle := ihm (n + 1) u hu
        have hcf := schubertCells_countFalse m (n + 1) u hu
        change countFalse u + cellDim u ≤ (m + 1) * (n + 1)
        rw [Nat.succ_mul]
        omega
      · have hle := ihn u hu
        change cellDim u ≤ (m + 1) * (n + 1)
        rw [Nat.mul_succ]
        omega

private lemma sumLaurentList_append (xs ys : List LaurentZ) :
    sumLaurentList (xs ++ ys) = laurentAdd (sumLaurentList xs) (sumLaurentList ys) := by
  induction xs with
  | nil => exact (laurentAdd_zero_left _).symm
  | cons p ps ih =>
    change laurentAdd p (sumLaurentList (ps ++ ys)) = laurentAdd (laurentAdd p (sumLaurentList ps)) (sumLaurentList ys)
    rw [ih, laurentAdd_assoc]

private lemma sumLaurentList_mul_left (c : LaurentZ) (xs : List LaurentZ) :
    sumLaurentList (xs.map (laurentMul c)) = laurentMul c (sumLaurentList xs) := by
  induction xs with
  | nil => exact (laurentMul_zero_right c).symm
  | cons p ps ih =>
    change laurentAdd (laurentMul c p) (sumLaurentList (ps.map (laurentMul c))) =
      laurentMul c (laurentAdd p (sumLaurentList ps))
    rw [ih, laurentMul_add_left]

private lemma grassmannPoincare_zero_left (n : Nat) : grassmannPoincare 0 n = laurentOne := by
  have hsingle : ∃ w : List Bool, schubertCells 0 n = [w] ∧ cellDim w = 0 := by
    induction n with
    | zero => exact ⟨[], by simp [schubertCells], rfl⟩
    | succ k ih =>
      rcases ih with ⟨w, hw, hdim⟩
      refine ⟨false :: w, ?_, hdim⟩
      simp [schubertCells, hw]
  rcases hsingle with ⟨w, hw, hdim⟩
  change sumLaurentList ((schubertCells 0 n).map _) = laurentOne
  rw [hw]
  change laurentAdd (vPow (Int.ofNat (2 * cellDim w) - Int.ofNat (0 * n))) laurentZero = laurentOne
  rw [hdim, Nat.mul_zero, Nat.zero_mul, laurentAdd_zero_right]
  rfl

private lemma grassmannPoincare_zero_right (m : Nat) : grassmannPoincare m 0 = laurentOne := by
  have hsingle : ∃ w : List Bool, schubertCells m 0 = [w] ∧ cellDim w = 0 ∧ countFalse w = 0 := by
    induction m with
    | zero => exact ⟨[], by simp [schubertCells], rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨w, hw, hdim, hcf⟩
      refine ⟨true :: w, ?_, ?_, hcf⟩
      · simp [schubertCells, hw]
      · change countFalse w + cellDim w = 0
        omega
  rcases hsingle with ⟨w, hw, hdim, _⟩
  change sumLaurentList ((schubertCells m 0).map _) = laurentOne
  rw [hw]
  change laurentAdd (vPow (Int.ofNat (2 * cellDim w) - Int.ofNat (m * 0))) laurentZero = laurentOne
  rw [hdim, Nat.mul_zero, Nat.mul_zero, laurentAdd_zero_right]
  rfl

private lemma grassmannPoincare_eq_qBinom (m n : Nat) : grassmannPoincare m n = qBinom m n := by
  induction m generalizing n with
  | zero => rw [qBinom]; exact grassmannPoincare_zero_left n
  | succ m ihm =>
    induction n with
    | zero => simp only [qBinom]; exact grassmannPoincare_zero_right (m + 1)
    | succ n ihn =>
      unfold grassmannPoincare
      rw [schubertCells, qBinom]
      rw [List.map_append, sumLaurentList_append, ← ihm (n + 1), ← ihn]
      congr 1
      · change sumLaurentList (((schubertCells m (n + 1)).map (true :: ·)).map _) =
            laurentMul (vPow (Int.ofNat (n + 1))) (sumLaurentList ((schubertCells m (n + 1)).map _))
        rw [← sumLaurentList_mul_left, List.map_map, List.map_map]
        apply congrArg sumLaurentList
        apply List.map_congr_left
        intro w hw
        have hcf := schubertCells_countFalse m (n + 1) w hw
        change vPow (Int.ofNat (2 * (countFalse w + cellDim w)) - Int.ofNat ((m + 1) * (n + 1))) =
          laurentMul (vPow (Int.ofNat (n + 1))) (vPow (Int.ofNat (2 * cellDim w) - Int.ofNat (m * (n + 1))))
        rw [vPow_mul, hcf]
        apply congrArg vPow
        change ((2 * (n + 1 + cellDim w) : Nat) : Int) - (((m + 1) * (n + 1) : Nat) : Int) =
          ((n + 1 : Nat) : Int) + (((2 * cellDim w : Nat) : Int) - ((m * (n + 1) : Nat) : Int))
        have hmn : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := Nat.succ_mul m (n + 1)
        rw [hmn]; omega
      · change sumLaurentList (((schubertCells (m + 1) n).map (false :: ·)).map _) =
            laurentMul (vPow (-(Int.ofNat (m + 1)))) (sumLaurentList ((schubertCells (m + 1) n).map _))
        rw [← sumLaurentList_mul_left, List.map_map, List.map_map]
        apply congrArg sumLaurentList
        apply List.map_congr_left
        intro w _
        change vPow (Int.ofNat (2 * cellDim w) - Int.ofNat ((m + 1) * (n + 1))) =
          laurentMul (vPow (-(Int.ofNat (m + 1)))) (vPow (Int.ofNat (2 * cellDim w) - Int.ofNat ((m + 1) * n)))
        rw [vPow_mul]
        apply congrArg vPow
        change ((2 * cellDim w : Nat) : Int) - (((m + 1) * (n + 1) : Nat) : Int) =
          -((m + 1 : Nat) : Int) + (((2 * cellDim w : Nat) : Int) - (((m + 1) * n : Nat) : Int))
        have hmn : (m + 1) * (n + 1) = (m + 1) * n + (m + 1) := Nat.mul_succ (m + 1) n
        rw [hmn]; omega

private lemma lBar_grassmannPoincare (m n : Nat) :
    lBar (grassmannPoincare m n) = grassmannPoincare m n := by
  rw [grassmannPoincare_eq_qBinom]
  exact lBar_qBinom m n

private def phiGeoToAlg (x : QuiverK0) : UPlusInt := ⟨x.mult, x.hasBound⟩
private def psiAlgToGeo (y : UPlusInt) : QuiverK0 := ⟨y.coeff, y.hasBound⟩

private lemma phiGeoToAlg_induct (x y : QuiverK0) :
    phiGeoToAlg (k0Induct x y) = uMul (phiGeoToAlg x) (phiGeoToAlg y) :=
  uPlus_ext fun k =>
    finSumLaurent_congr k (fun m _ => by
      rw [grassmannPoincare_eq_qBinom m (k - m)]; rfl)

end OMA.P_mo_154313

/-! ## Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_154313.main := by
  open OMA.S_mo_154313 OMA.P_mo_154313 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Algebraic Method (1)(i) — Integral form `{}_𝒜 U⁺(sl₂)` and divided powers
    exact ⟨uAdd_assoc, uAdd_comm, uAdd_zero_left, uAdd_neg_left,
      uMul_assoc, uMul_comm, uMul_one_left, uMul_add_left,
      divPow_mul, genEPow_eq⟩
  · -- Part 2: Algebraic Method (1)(ii) — Bar involution on `{}_𝒜 U⁺(sl₂)`
    exact ⟨uBar_uBar, uBar_add, uBar_mul, uBar_smul, uBar_divPow⟩
  · -- Part 3: Algebraic Method (1)(iii) — Canonical basis characterization & positivity
    exact ⟨canonical_basis_unique, qBinom_nonneg⟩
  · -- Part 4: Geometric Quiver Method (2) — Grassmannian IC Poincaré polynomial & isomorphism
    exact ⟨schubertCells_cellDim_le, lBar_grassmannPoincare, grassmannPoincare_eq_qBinom,
      ⟨phiGeoToAlg, psiAlgToGeo,
        fun _ => rfl,
        fun _ => rfl,
        fun _ _ => rfl,
        fun _ _ => rfl,
        phiGeoToAlg_induct,
        fun _ => rfl,
        fun _ => rfl⟩⟩
