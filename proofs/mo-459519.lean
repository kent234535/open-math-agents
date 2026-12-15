import OMAStatements.S_mo_459519

namespace OMA.P_mo_459519

open OMA.S_mo_459519

/-! ## 1. Basic Commutative Ring, `natMul`, `intMul`, and `finSum` Lemmas -/

private theorem add_zero {α : Type} (R : CommRingData α) (a : α) :
    R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem add_right_neg {α : Type} (R : CommRingData α) (a : α) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem add_left_cancel {α : Type} (R : CommRingData α) {a b c : α}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem neg_eq_of_add_eq_zero {α : Type} (R : CommRingData α) {a b : α}
    (h : R.add a b = R.zero) : a = R.neg b := by
  apply add_left_cancel R (a := b)
  rw [R.add_comm b a, h, add_right_neg]

private theorem neg_zero {α : Type} (R : CommRingData α) :
    R.neg R.zero = R.zero :=
  (neg_eq_of_add_eq_zero R (R.zero_add R.zero)).symm

private theorem neg_add {α : Type} (R : CommRingData α) (a b : α) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply neg_eq_of_add_eq_zero R
  calc
    R.add (R.add (R.neg a) (R.neg b)) (R.add a b)
      = R.add (R.neg a) (R.add (R.neg b) (R.add a b)) := R.add_assoc _ _ _
    _ = R.add (R.neg a) (R.add a (R.add (R.neg b) b)) := by
        rw [← R.add_assoc (R.neg b), R.add_comm (R.neg b) a, R.add_assoc]
    _ = R.add (R.neg a) (R.add a R.zero) := by rw [R.add_left_neg]
    _ = R.add (R.neg a) a := by rw [add_zero]
    _ = R.zero := R.add_left_neg a

private theorem right_distrib {α : Type} (R : CommRingData α) (a b c : α) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem mul_zero {α : Type} (R : CommRingData α) (a : α) :
    R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, add_zero]
  exact add_left_cancel R h

private theorem zero_mul {α : Type} (R : CommRingData α) (a : α) :
    R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

private theorem natMul_zero {α : Type} (R : CommRingData α) :
    ∀ n : Nat, natMul R n R.zero = R.zero
  | 0 => rfl
  | n + 1 => by simp only [natMul, natMul_zero R n, R.zero_add]

private theorem natMul_add {α : Type} (R : CommRingData α) (x : α) (m : Nat) :
    ∀ n : Nat, natMul R (m + n) x = R.add (natMul R m x) (natMul R n x)
  | 0 => by simp only [Nat.add_zero, natMul, add_zero]
  | n + 1 => by
      rw [← Nat.add_assoc, natMul, natMul_add R x m n, natMul, R.add_assoc]

private theorem natMul_mul {α : Type} (R : CommRingData α) (x : α) (m : Nat) :
    ∀ n : Nat, natMul R (m * n) x = natMul R n (natMul R m x)
  | 0 => by simp only [Nat.mul_zero, natMul]
  | n + 1 => by
      rw [Nat.mul_succ, natMul_add, natMul_mul R x m n, natMul]

private theorem natMul_add_distrib {α : Type} (R : CommRingData α) (x y : α) :
    ∀ n : Nat, natMul R n (R.add x y) = R.add (natMul R n x) (natMul R n y)
  | 0 => by simp only [natMul, R.zero_add]
  | n + 1 => by
      simp only [natMul, natMul_add_distrib R x y n]
      calc
        R.add (R.add (natMul R n x) (natMul R n y)) (R.add x y)
          = R.add (natMul R n x) (R.add (natMul R n y) (R.add x y)) := R.add_assoc _ _ _
        _ = R.add (natMul R n x) (R.add x (R.add (natMul R n y) y)) := by
            rw [← R.add_assoc (natMul R n y), R.add_comm (natMul R n y) x, R.add_assoc]
        _ = R.add (R.add (natMul R n x) x) (R.add (natMul R n y) y) := (R.add_assoc _ _ _).symm

private theorem natMul_neg {α : Type} (R : CommRingData α) (x : α) :
    ∀ n : Nat, natMul R n (R.neg x) = R.neg (natMul R n x)
  | 0 => by simp only [natMul, neg_zero]
  | n + 1 => by simp only [natMul, natMul_neg R x n, neg_add]

private theorem natMul_mul_right {α : Type} (R : CommRingData α) (r x : α) :
    ∀ n : Nat, natMul R n (R.mul r x) = R.mul r (natMul R n x)
  | 0 => by simp only [natMul, mul_zero]
  | n + 1 => by simp only [natMul, natMul_mul_right R r x n, R.left_distrib]

private theorem natMul_finSum {α : Type} (R : CommRingData α) (m : Nat) :
    ∀ {k : Nat} (f : Fin k → α),
      natMul R m (finSum R f) = finSum R (fun i => natMul R m (f i))
  | 0, _ => natMul_zero R m
  | _ + 1, f => by
      simp only [finSum, natMul_add_distrib]
      rw [natMul_finSum R m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem natMul_map {α β : Type} (R : CommRingData α) (A : CommRingData β)
    (φ : RingHomData R A) (x : α) :
    ∀ n : Nat, φ.toFun (natMul R n x) = natMul A n (φ.toFun x)
  | 0 => φ.map_zero
  | n + 1 => by simp only [natMul, φ.map_add, natMul_map R A φ x n]

private def intMul {α : Type} (R : CommRingData α) : Int → α → α
  | Int.ofNat n, x => natMul R n x
  | Int.negSucc n, x => R.neg (natMul R (n + 1) x)

private theorem intMul_zero {α : Type} (R : CommRingData α) (c : Int) :
    intMul R c R.zero = R.zero := by
  cases c with
  | ofNat n => exact natMul_zero R n
  | negSucc n => simp only [intMul, natMul_zero, neg_zero]

private theorem intMul_natMul {α : Type} (R : CommRingData α) (m : Nat) (c : Int) (x : α) :
    intMul R ((m : Int) * c) x = intMul R c (natMul R m x) := by
  cases c with
  | ofNat n =>
    change intMul R (Int.ofNat (m * n)) x = natMul R n (natMul R m x)
    exact natMul_mul R x m n
  | negSucc n =>
    have h1 : (m : Int) * Int.negSucc n = -((m * (n + 1) : Nat) : Int) := by
      have : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [this, Int.mul_neg, ← Int.natCast_mul]
    rw [h1]
    cases hm : m * (n + 1) with
    | zero =>
      have hmn : natMul R (n + 1) (natMul R m x) = R.zero := by
        rw [← natMul_mul, hm]; rfl
      simp only [intMul, hmn, neg_zero]; rfl
    | succ k =>
      have hneg : -((k + 1 : Nat) : Int) = Int.negSucc k := rfl
      rw [hneg]
      simp only [intMul]
      rw [← hm, natMul_mul]

private theorem intMul_add {α : Type} (R : CommRingData α) (a b : Int) (x : α) :
    intMul R (a + b) x = R.add (intMul R a x) (intMul R b x) := by
  have hsub : ∀ (m n : Nat),
      intMul R ((m : Int) - (n : Int)) x = R.add (natMul R m x) (R.neg (natMul R n x)) := by
    intro m n
    by_cases h : n ≤ m
    · have hk : m = (m - n) + n := (Nat.sub_add_cancel h).symm
      have heq : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [heq]
      change natMul R (m - n) x = R.add (natMul R m x) (R.neg (natMul R n x))
      have hrhs : R.add (natMul R m x) (R.neg (natMul R n x)) =
          R.add (R.add (natMul R (m - n) x) (natMul R n x)) (R.neg (natMul R n x)) := by
        rw [← natMul_add, ← hk]
      rw [hrhs, R.add_assoc, add_right_neg, add_zero]
    · have hlt : m < n := Nat.lt_of_not_le h
      have hk : n = (n - m) + m := (Nat.sub_add_cancel (Nat.le_of_lt hlt)).symm
      obtain ⟨d, hd⟩ : ∃ d, n - m = d + 1 := ⟨n - m - 1, by omega⟩
      have heq : (m : Int) - (n : Int) = Int.negSucc d := by omega
      rw [heq]
      change R.neg (natMul R (d + 1) x) = R.add (natMul R m x) (R.neg (natMul R n x))
      have hrhs : R.add (natMul R m x) (R.neg (natMul R n x)) =
          R.add (natMul R m x) (R.add (R.neg (natMul R (d + 1) x)) (R.neg (natMul R m x))) := by
        rw [← neg_add, ← natMul_add, ← hd, ← hk]
      rw [hrhs, R.add_comm (R.neg (natMul R (d + 1) x)), ← R.add_assoc, add_right_neg, R.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change natMul R (m + n) x = R.add (natMul R m x) (natMul R n x)
      exact natMul_add R x m n
    | negSucc n =>
      have : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by grind
      rw [this]
      exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by grind
      rw [this, hsub n (m + 1), R.add_comm]
      rfl
    | negSucc n =>
      have : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [this]
      change R.neg (natMul R (m + n + 2) x) = R.add (R.neg (natMul R (m + 1) x)) (R.neg (natMul R (n + 1) x))
      have heq : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [heq, natMul_add, neg_add]

private theorem finSum_two {α : Type} (R : CommRingData α) (f : Fin 2 → α) :
    finSum R f = R.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
  simp only [finSum, R.zero_add]

private theorem finSum_eq_zero_of_all_zero {α : Type} (R : CommRingData α) :
    ∀ {k : Nat} (f : Fin k → α), (∀ i, f i = R.zero) → finSum R f = R.zero
  | 0, _, _ => rfl
  | _ + 1, f, h => by
      simp only [finSum]
      rw [finSum_eq_zero_of_all_zero R _ (fun i => h _), h, R.zero_add]

private theorem finSum_single {α : Type} (R : CommRingData α) :
    ∀ {k : Nat} (i : Fin k) (f : Fin k → α),
      (∀ j : Fin k, j ≠ i → f j = R.zero) → finSum R f = f i
  | 0, i, _, _ => Fin.elim0 i
  | n + 1, i, f, h => by
      simp only [finSum]
      by_cases hi : i.val = n
      · have hlast : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        subst hlast
        have hprev : finSum R (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = R.zero :=
          finSum_eq_zero_of_all_zero R _ (fun j => h _ (by
            intro heq
            have hv : j.val = n := congrArg Fin.val heq
            exact Nat.ne_of_lt j.isLt hv))
        rw [hprev, R.zero_add]
      · have hilt : i.val < n := by omega
        have hlast : f ⟨n, Nat.lt_succ_self n⟩ = R.zero :=
          h _ (by
            intro heq
            have hv : n = i.val := congrArg Fin.val heq
            exact hi hv.symm)
        rw [hlast, add_zero]
        exact finSum_single R ⟨i.val, hilt⟩ (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          (fun j hj => h _ (by
            intro heq
            apply hj
            have hv : j.val = i.val := congrArg Fin.val heq
            exact Fin.ext hv))

/-! ## 2. Part 1: Goldie Dimension Monotonicity & 3-Way Uniformity Characterization -/

private theorem finSum_extend_zero {α : Type} (R : CommRingData α) (m : Nat) (f : Fin m → α) :
    ∀ (n : Nat), m ≤ n →
      finSum R (fun j : Fin n => if h : j.val < m then f ⟨j.val, h⟩ else R.zero) = finSum R f
  | 0, hmn => by
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm; rfl
  | n + 1, hmn => by
      by_cases hlt : m ≤ n
      · simp only [finSum]
        have hnot : ¬ (n < m) := by omega
        rw [dif_neg hnot, add_zero]
        exact finSum_extend_zero R m f n hlt
      · have hm : m = n + 1 := by omega
        subst hm
        have heq : (fun j : Fin (n + 1) => if h : j.val < n + 1 then f ⟨j.val, h⟩ else R.zero) = f := by
          funext j
          rw [dif_pos j.isLt]
        rw [heq]

private theorem part1_mono {α : Type} (R : CommRingData α) (m n : Nat) (hmn : m ≤ n)
    (h : HasGoldieDimAtLeast R n) : HasGoldieDimAtLeast R m := by
  rcases h with ⟨I, hnz, hind⟩
  refine ⟨fun i => I ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩, ?_, ?_⟩
  · intro i
    exact hnz ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
  · intro f hmem hsum i
    let g : Fin n → α := fun j => if hj : j.val < m then f ⟨j.val, hj⟩ else R.zero
    have hg_mem : ∀ j : Fin n, (I j).mem (g j) := by
      intro j
      dsimp only [g]
      split
      · rename_i hj
        exact hmem ⟨j.val, hj⟩
      · exact (I j).zero_mem
    have hg_sum : finSum R g = R.zero := by
      rw [finSum_extend_zero R m f n hmn, hsum]
    have hg0 := hind g hg_mem hg_sum ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
    dsimp only [g] at hg0
    rw [dif_pos i.isLt] at hg0
    exact hg0

private def principalIdeal {α : Type} (R : CommRingData α) (a : α) : IdealData R where
  mem x := ∃ r : α, x = R.mul r a
  zero_mem := ⟨R.zero, (zero_mul R a).symm⟩
  add_mem := fun ⟨r, hr⟩ ⟨s, hs⟩ => ⟨R.add r s, by rw [hr, hs, right_distrib]⟩
  neg_mem := fun ⟨r, hr⟩ => ⟨R.neg r, by
    rw [hr]
    symm
    apply neg_eq_of_add_eq_zero R
    rw [← right_distrib, R.add_left_neg, zero_mul]⟩
  mul_mem := fun t _ ⟨r, hr⟩ => ⟨R.mul t r, by rw [hr, R.mul_assoc]⟩

private theorem part1_uniform {α : Type} (R : CommRingData α) (hne : R.one ≠ R.zero) :
    (IsUniformRing R ↔
      ∀ I J : IdealData R, NonzeroIdeal R I → NonzeroIdeal R J →
        ∃ z : α, I.mem z ∧ J.mem z ∧ z ≠ R.zero) ∧
    (IsUniformRing R ↔
      ∀ a b : α, a ≠ R.zero → b ≠ R.zero →
        ∃ r s : α, R.mul r a = R.mul s b ∧ R.mul r a ≠ R.zero) := by
  have h1 : IsUniformRing R ↔
      ∀ I J : IdealData R, NonzeroIdeal R I → NonzeroIdeal R J →
        ∃ z : α, I.mem z ∧ J.mem z ∧ z ≠ R.zero := by
    constructor
    · intro ⟨_, hno2⟩ I J hI hJ
      by_cases hex : ∃ z : α, I.mem z ∧ J.mem z ∧ z ≠ R.zero
      · exact hex
      · exfalso
        apply hno2
        let F : Fin 2 → IdealData R := fun i => if i.val = 0 then I else J
        refine ⟨F, ?_, ?_⟩
        · intro i
          rcases i with ⟨v, hv⟩
          cases v with
          | zero => exact hI
          | succ v => exact hJ
        · intro f hmem hsum i
          rw [finSum_two] at hsum
          have hf0I : I.mem (f ⟨0, by omega⟩) := hmem ⟨0, by omega⟩
          have hf1J : J.mem (f ⟨1, by omega⟩) := hmem ⟨1, by omega⟩
          have hf0eq : f ⟨0, by omega⟩ = R.neg (f ⟨1, by omega⟩) := neg_eq_of_add_eq_zero R hsum
          have hf0J : J.mem (f ⟨0, by omega⟩) := by rw [hf0eq]; exact J.neg_mem hf1J
          have hf0z : f ⟨0, by omega⟩ = R.zero := by
            by_cases hz : f ⟨0, by omega⟩ = R.zero
            · exact hz
            · exfalso; exact hex ⟨f ⟨0, by omega⟩, hf0I, hf0J, hz⟩
          have hf1z : f ⟨1, by omega⟩ = R.zero := by
            rw [hf0z, R.zero_add] at hsum
            exact hsum
          rcases i with ⟨v, hv⟩
          cases v with
          | zero => exact hf0z
          | succ v =>
            have hv0 : v = 0 := by omega
            subst hv0
            exact hf1z
    · intro hinter
      refine ⟨hne, ?_⟩
      intro ⟨F, hnz, hind⟩
      rcases hinter (F ⟨0, by omega⟩) (F ⟨1, by omega⟩) (hnz ⟨0, by omega⟩) (hnz ⟨1, by omega⟩) with
        ⟨z, hz0, hz1, hzne⟩
      let f : Fin 2 → α := fun i => if i.val = 0 then z else R.neg z
      have hmem : ∀ i : Fin 2, (F i).mem (f i) := by
        intro i
        rcases i with ⟨v, hv⟩
        cases v with
        | zero => exact hz0
        | succ v =>
          have hv0 : v = 0 := by omega
          subst hv0
          exact (F ⟨1, by omega⟩).neg_mem hz1
      have hsum : finSum R f = R.zero := by
        rw [finSum_two]
        exact add_right_neg R z
      exact hzne (hind f hmem hsum ⟨0, by omega⟩)
  have h2 : (∀ I J : IdealData R, NonzeroIdeal R I → NonzeroIdeal R J →
      ∃ z : α, I.mem z ∧ J.mem z ∧ z ≠ R.zero) ↔
      (∀ a b : α, a ≠ R.zero → b ≠ R.zero →
        ∃ r s : α, R.mul r a = R.mul s b ∧ R.mul r a ≠ R.zero) := by
    constructor
    · intro hinter a b ha hb
      have hIa : NonzeroIdeal R (principalIdeal R a) := ⟨a, ⟨R.one, (R.one_mul a).symm⟩, ha⟩
      have hIb : NonzeroIdeal R (principalIdeal R b) := ⟨b, ⟨R.one, (R.one_mul b).symm⟩, hb⟩
      rcases hinter (principalIdeal R a) (principalIdeal R b) hIa hIb with
        ⟨z, ⟨r, hr⟩, ⟨s, hs⟩, hzne⟩
      refine ⟨r, s, ?_, ?_⟩
      · rw [← hr, hs]
      · rw [← hr]; exact hzne
    · intro hcm I J ⟨a, haI, hane⟩ ⟨b, hbJ, hbne⟩
      rcases hcm a b hane hbne with ⟨r, s, heq, hne0⟩
      refine ⟨R.mul r a, I.mul_mem r haI, ?_, hne0⟩
      rw [heq]
      exact J.mul_mem s hbJ
  exact ⟨h1, h1.trans h2⟩

/-! ## 3. Extended GCD, Bézout's Identity, Coprime-Torsion Lower Bound, and `SIntNorm` -/

private def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := extGcd (b % (a + 1)) (a + 1)
    (r.2 - ((b / (a + 1) : Nat) : Int) * r.1, r.1)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

private theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  match a with
  | 0 =>
    simp only [extGcd, Nat.gcd_zero_left]
    omega
  | a + 1 =>
    have ih := extGcd_spec (b % (a + 1)) (a + 1)
    have hgcd : Nat.gcd (b % (a + 1)) (a + 1) = Nat.gcd (a + 1) b :=
      (Nat.gcd_rec (a + 1) b).symm
    rw [hgcd] at ih
    have hdiv : ((b % (a + 1) : Nat) : Int) + ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) = (b : Int) := by
      have h := Nat.div_add_mod b (a + 1)
      omega
    simp only [extGcd]
    grind
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

private theorem nat_eq_one_of_int_dvd_one {d : Nat} (h : (d : Int) ∣ (1 : Int)) : d = 1 := by
  rcases h with ⟨t, ht⟩
  have habs := congrArg Int.natAbs ht
  rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
  exact Nat.eq_one_of_mul_eq_one_right habs.symm

private theorem gcd_mul_right_eq_one {a b c : Nat}
    (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) : Nat.gcd a (b * c) = 1 := by
  have h1 := extGcd_spec a b
  rw [hb] at h1
  have h2 := extGcd_spec a c
  rw [hc] at h2
  let d := Nat.gcd a (b * c)
  rcases Nat.gcd_dvd_left a (b * c) with ⟨ka, hka⟩
  rcases Nat.gcd_dvd_right a (b * c) with ⟨kbc, hkbc⟩
  have hka' : (a : Int) = (d : Int) * (ka : Int) := by rw [hka, Int.natCast_mul]
  have hkbc' : (b : Int) * (c : Int) = (d : Int) * (kbc : Int) := by
    rw [← Int.natCast_mul, hkbc, Int.natCast_mul]
  apply nat_eq_one_of_int_dvd_one
  refine ⟨(ka : Int) * (extGcd a b).1 * ((a : Int) * (extGcd a c).1 + (c : Int) * (extGcd a c).2) +
    (b : Int) * (extGcd a b).2 * (ka : Int) * (extGcd a c).1 +
    (kbc : Int) * (extGcd a b).2 * (extGcd a c).2, ?_⟩
  grind

private theorem gcd_pow_right_eq_one {a p : Nat} (h : Nat.gcd a p = 1) :
    ∀ e : Nat, Nat.gcd a (p ^ e) = 1
  | 0 => Nat.gcd_one_right a
  | e + 1 => by
      rw [Nat.pow_succ]
      exact gcd_mul_right_eq_one (gcd_pow_right_eq_one h e) h

private theorem coprime_int_dvd_of_dvd_mul {c m : Nat} {z : Int}
    (hcop : Nat.gcd c m = 1) (hdvd : (m : Int) ∣ (c : Int) * z) : (m : Int) ∣ z := by
  have hb := extGcd_spec c m
  rw [hcop] at hb
  rcases hdvd with ⟨k, hk⟩
  refine ⟨(extGcd c m).1 * k + (extGcd c m).2 * z, ?_⟩
  grind

private def torsionIdeal {α : Type} (R : CommRingData α) (m : Nat) : IdealData R where
  mem x := natMul R m x = R.zero
  zero_mem := natMul_zero R m
  add_mem := fun ha hb => by rw [natMul_add_distrib, ha, hb, R.zero_add]
  neg_mem := fun ha => by rw [natMul_neg, ha, neg_zero]
  mul_mem := fun r _ ha => by rw [natMul_mul_right, ha, mul_zero]

private def prodFin : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => prodFin (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * f ⟨_, Nat.lt_succ_self _⟩

private theorem dvd_prodFin : ∀ {k : Nat} (f : Fin k → Nat) (i : Fin k), f i ∣ prodFin f
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
      simp only [prodFin]
      by_cases hi : i.val = n
      · have hlast : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        subst hlast
        exact Nat.dvd_mul_left _ _
      · have hilt : i.val < n := by omega
        have ih := dvd_prodFin (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hilt⟩
        exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)

private theorem gcd_prodFin_eq_one (a : Nat) :
    ∀ {k : Nat} (f : Fin k → Nat), (∀ i, Nat.gcd a (f i) = 1) → Nat.gcd a (prodFin f) = 1
  | 0, _, _ => Nat.gcd_one_right a
  | _ + 1, f, h => by
      simp only [prodFin]
      exact gcd_mul_right_eq_one (gcd_prodFin_eq_one a _ (fun i => h _)) (h _)

private theorem part2_coprime {α : Type} (R : CommRingData α) (k : Nat) (m : Fin k → Nat)
    (_hm : ∀ i : Fin k, 2 ≤ m i)
    (hcop : ∀ i j : Fin k, i ≠ j → Nat.gcd (m i) (m j) = 1)
    (hnz : ∀ i : Fin k, ∃ x : α, x ≠ R.zero ∧ natMul R (m i) x = R.zero) :
    HasGoldieDimAtLeast R k := by
  refine ⟨fun i => torsionIdeal R (m i), ?_, ?_⟩
  · intro i
    rcases hnz i with ⟨x, hne, hkill⟩
    exact ⟨x, hkill, hne⟩
  · intro f hmem hsum i
    let g : Fin k → Nat := fun j => if j = i then 1 else m j
    let M := prodFin g
    have hM_cop : Nat.gcd (m i) M = 1 := by
      apply gcd_prodFin_eq_one
      intro j
      dsimp only [g]
      by_cases hji : j = i
      · rw [if_pos hji]; exact Nat.gcd_one_right _
      · rw [if_neg hji]; exact hcop i j (Ne.symm hji)
    have hM_kill_other : ∀ j : Fin k, j ≠ i → natMul R M (f j) = R.zero := by
      intro j hji
      have hdvd : m j ∣ M := by
        have h1 := dvd_prodFin g j
        dsimp only [g] at h1
        rw [if_neg hji] at h1
        exact h1
      rcases hdvd with ⟨q, hq⟩
      rw [hq, natMul_mul, hmem j, natMul_zero]
    have hM_fi : natMul R M (f i) = R.zero := by
      have h1 := congrArg (natMul R M) hsum
      rw [natMul_zero, natMul_finSum] at h1
      rw [finSum_single R i (fun j => natMul R M (f j)) hM_kill_other] at h1
      exact h1
    have hbez : (m i : Int) * (extGcd (m i) M).1 + (M : Int) * (extGcd (m i) M).2 = 1 := by
      have hb := extGcd_spec (m i) M
      rw [hM_cop] at hb
      exact hb
    have h1 : f i = intMul R (1 : Int) (f i) := by
      change f i = natMul R 1 (f i)
      simp only [natMul, R.zero_add]
    rw [h1, ← hbez, intMul_add, intMul_natMul, intMul_natMul, hmem i, hM_fi,
        intMul_zero, intMul_zero, R.zero_add]

/-! ### Concrete Integral Model `SIntNorm` -/

private theorem sylvester_ge_two : ∀ n : Nat, 2 ≤ sylvester n
  | 0 => Nat.le_refl 2
  | n + 1 => by
      have ih := sylvester_ge_two n
      simp only [sylvester]
      have h1 : 2 ≤ sylvester n * (sylvester n - 1) := by
        have hpos : 1 ≤ sylvester n - 1 := by omega
        calc 2 = 2 * 1 := (Nat.mul_one 2).symm
          _ ≤ sylvester n * (sylvester n - 1) := Nat.mul_le_mul ih hpos
      omega

private theorem sylvester_pos (n : Nat) : 0 < sylvester n :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (sylvester_ge_two n)

private theorem sylvester_dvd_pred (m : Nat) :
    ∀ n : Nat, m < n → sylvester m ∣ sylvester n - 1
  | 0, h => by omega
  | n + 1, h => by
      have hsub : sylvester (n + 1) - 1 = sylvester n * (sylvester n - 1) := by
        simp only [sylvester]; omega
      rw [hsub]
      by_cases hmn : m = n
      · subst hmn
        exact Nat.dvd_mul_right _ _
      · have hlt : m < n := by omega
        exact Nat.dvd_trans (sylvester_dvd_pred m n hlt) (Nat.dvd_mul_left _ _)

private theorem sylvester_coprime (i j : Nat) (hne : i ≠ j) :
    Nat.gcd (sylvester i) (sylvester j) = 1 := by
  have helper : ∀ a b : Nat, a < b → Nat.gcd (sylvester a) (sylvester b) = 1 := by
    intro a b hab
    let d := Nat.gcd (sylvester a) (sylvester b)
    have hda : d ∣ sylvester a := Nat.gcd_dvd_left _ _
    have hdb : d ∣ sylvester b := Nat.gcd_dvd_right _ _
    have hdpred : d ∣ sylvester b - 1 := Nat.dvd_trans hda (sylvester_dvd_pred a b hab)
    have hge : 1 ≤ sylvester b := Nat.le_trans (by omega) (sylvester_ge_two b)
    rcases hdb with ⟨k1, hk1⟩
    rcases hdpred with ⟨k2, hk2⟩
    have hd1 : d ∣ 1 := ⟨k1 - k2, by
      rw [Nat.mul_sub_left_distrib, ← hk1, ← hk2]
      omega⟩
    exact Nat.eq_one_of_dvd_one hd1
  by_cases h : i < j
  · exact helper i j h
  · rw [Nat.gcd_comm]; exact helper j i (by omega)

private theorem int_emod_toNat_cast (a : Int) {m : Nat} (hm : 0 < m) :
    (((a % (m : Int)).toNat : Nat) : Int) = a % (m : Int) := by
  have hnn : 0 ≤ a % (m : Int) := Int.emod_nonneg a (by omega)
  omega

private theorem toNat_emod_eq_of_emod_eq {a b : Int} {m : Nat} (hm : 0 < m)
    (h : a % (m : Int) = b % (m : Int)) :
    (a % (m : Int)).toNat = (b % (m : Int)).toNat := by
  have h1 := int_emod_toNat_cast a hm
  have h2 := int_emod_toNat_cast b hm
  omega

private def sIntZero : SIntNorm :=
  (0, fun n => ⟨0, sylvester_pos n⟩)

private def sIntOne : SIntNorm :=
  (1, fun n => ⟨0, sylvester_pos n⟩)

private def sIntRing : CommRingData SIntNorm where
  zero := sIntZero
  one := sIntOne
  add := sIntAdd
  neg := sIntNeg
  mul := sIntMul
  add_assoc := fun a b c => by
    apply Prod.ext
    · exact Int.add_assoc a.1 b.1 c.1
    · funext n; apply Fin.ext
      simp only [sIntAdd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := fun a b => by
    apply Prod.ext
    · exact Int.add_comm a.1 b.1
    · funext n; apply Fin.ext
      simp only [sIntAdd, Nat.add_comm]
  zero_add := fun a => by
    apply Prod.ext
    · exact Int.zero_add a.1
    · funext n; apply Fin.ext
      simp only [sIntZero, sIntAdd, Nat.zero_add]
      exact Nat.mod_eq_of_lt (a.2 n).isLt
  add_left_neg := fun a => by
    apply Prod.ext
    · exact Int.add_left_neg a.1
    · funext n; apply Fin.ext
      simp only [sIntNeg, sIntAdd, sIntZero, Nat.mod_add_mod]
      have hlt : (a.2 n).val < sylvester n := (a.2 n).isLt
      have hsum : sylvester n - (a.2 n).val + (a.2 n).val = sylvester n := Nat.sub_add_cancel (Nat.le_of_lt hlt)
      rw [hsum, Nat.mod_self]
  mul_assoc := fun a b c => by
    apply Prod.ext
    · exact Int.mul_assoc a.1 b.1 c.1
    · funext n; apply Fin.ext
      simp only [sIntMul]
      have hpos : 0 < sylvester n := sylvester_pos n
      apply toNat_emod_eq_of_emod_eq hpos
      rw [int_emod_toNat_cast _ hpos, int_emod_toNat_cast _ hpos]
      have hmod1 : (a.1 * b.1 * ((c.2 n).val : Int) +
          c.1 * ((a.1 * ((b.2 n).val : Int) + b.1 * ((a.2 n).val : Int)) % (sylvester n : Int))) % (sylvester n : Int) =
          (a.1 * b.1 * ((c.2 n).val : Int) +
          c.1 * (a.1 * ((b.2 n).val : Int) + b.1 * ((a.2 n).val : Int))) % (sylvester n : Int) := by
        rw [Int.add_emod, Int.mul_emod c.1, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
      have hmod2 : (a.1 * ((b.1 * ((c.2 n).val : Int) + c.1 * ((b.2 n).val : Int)) % (sylvester n : Int)) +
          b.1 * c.1 * ((a.2 n).val : Int)) % (sylvester n : Int) =
          (a.1 * (b.1 * ((c.2 n).val : Int) + c.1 * ((b.2 n).val : Int)) +
          b.1 * c.1 * ((a.2 n).val : Int)) % (sylvester n : Int) := by
        rw [Int.add_emod, Int.mul_emod a.1, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
      rw [hmod1, hmod2]
      congr 1; grind
  mul_comm := fun a b => by
    apply Prod.ext
    · exact Int.mul_comm a.1 b.1
    · funext n; apply Fin.ext
      simp only [sIntMul, Int.add_comm]
  one_mul := fun a => by
    apply Prod.ext
    · exact Int.one_mul a.1
    · funext n; apply Fin.ext
      simp only [sIntOne, sIntMul]
      have hlt : (a.2 n).val < sylvester n := (a.2 n).isLt
      have hsimp : (1 : Int) * ((a.2 n).val : Int) + a.1 * ((0 : Nat) : Int) = ((a.2 n).val : Int) := by omega
      rw [hsimp, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  left_distrib := fun a b c => by
    apply Prod.ext
    · exact Int.mul_add a.1 b.1 c.1
    · funext n; apply Fin.ext
      simp only [sIntMul, sIntAdd]
      have hpos : 0 < sylvester n := sylvester_pos n
      have hL : (a.1 * (((((b.2 n).val + (c.2 n).val) % sylvester n : Nat) : Int)) +
          (b.1 + c.1) * ((a.2 n).val : Int)) % (sylvester n : Int) =
          (a.1 * (((b.2 n).val : Int) + ((c.2 n).val : Int)) +
          (b.1 + c.1) * ((a.2 n).val : Int)) % (sylvester n : Int) := by
        rw [Int.natCast_emod, Int.natCast_add, Int.add_emod, Int.mul_emod a.1,
            Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
      have hR : (((((a.1 * ((b.2 n).val : Int) + b.1 * ((a.2 n).val : Int)) % (sylvester n : Int)).toNat +
          ((a.1 * ((c.2 n).val : Int) + c.1 * ((a.2 n).val : Int)) % (sylvester n : Int)).toNat) % sylvester n : Nat) : Int) =
          ((a.1 * ((b.2 n).val : Int) + b.1 * ((a.2 n).val : Int)) +
          (a.1 * ((c.2 n).val : Int) + c.1 * ((a.2 n).val : Int))) % (sylvester n : Int) := by
        rw [Int.natCast_emod, Int.natCast_add, int_emod_toNat_cast _ hpos, int_emod_toNat_cast _ hpos,
            Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
      have hEq : (((a.1 * (((((b.2 n).val + (c.2 n).val) % sylvester n : Nat) : Int)) +
          (b.1 + c.1) * ((a.2 n).val : Int)) % (sylvester n : Int)).toNat : Int) =
          (((((a.1 * ((b.2 n).val : Int) + b.1 * ((a.2 n).val : Int)) % (sylvester n : Int)).toNat +
          ((a.1 * ((c.2 n).val : Int) + c.1 * ((a.2 n).val : Int)) % (sylvester n : Int)).toNat) % sylvester n : Nat) : Int) := by
        rw [int_emod_toNat_cast _ hpos, hL, hR]
        congr 1; grind
      omega

private theorem natMul_sIntRing_snd (k : Nat) (x : SIntNorm) (n : Nat) :
    ((natMul sIntRing k x).2 n).val = (k * (x.2 n).val) % sylvester n := by
  induction k with
  | zero =>
    simp only [natMul, sIntRing, sIntZero, Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
    change (((natMul sIntRing k x).2 n).val + (x.2 n).val) % sylvester n = ((k + 1) * (x.2 n).val) % sylvester n
    rw [ih, Nat.succ_mul, Nat.mod_add_mod]

private theorem natMul_sIntRing_fst (k : Nat) (x : SIntNorm) :
    (natMul sIntRing k x).1 = (k : Int) * x.1 := by
  induction k with
  | zero => simp only [natMul, sIntRing, sIntZero]; omega
  | succ k ih =>
    change (natMul sIntRing k x).1 + x.1 = ((k + 1 : Nat) : Int) * x.1
    rw [ih]; grind

private theorem part2_sInt :
    ∃ S : CommRingData SIntNorm,
      S.add = sIntAdd ∧ S.neg = sIntNeg ∧ S.mul = sIntMul ∧
      HasInfiniteGoldieDim S := by
  refine ⟨sIntRing, rfl, rfl, rfl, ?_⟩
  intro n
  apply part2_coprime sIntRing n (fun i => sylvester i.val)
  · intro i; exact sylvester_ge_two i.val
  · intro i j hij
    exact sylvester_coprime i.val j.val (fun h => hij (Fin.ext h))
  · intro i
    let e : SIntNorm := (0, fun m =>
      if m = i.val then ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (sylvester_ge_two m)⟩
      else ⟨0, sylvester_pos m⟩)
    refine ⟨e, ?_, ?_⟩
    · intro h0
      have hcoord : (e.2 i.val).val = 0 := congrArg (fun x : SIntNorm => (x.2 i.val).val) h0
      have he1 : (e.2 i.val).val = 1 := by
        dsimp only [e]
        rw [if_pos rfl]
      omega
    · apply Prod.ext
      · rw [natMul_sIntRing_fst]; simp only [e, sIntRing, sIntZero]; omega
      · funext m; apply Fin.ext
        rw [natMul_sIntRing_snd]
        by_cases hm : m = i.val
        · subst hm
          have he1 : (e.2 i.val).val = 1 := by dsimp only [e]; rw [if_pos rfl]
          rw [he1, Nat.mul_one, Nat.mod_self]; rfl
        · have he0 : (e.2 m).val = 0 := by dsimp only [e]; rw [if_neg hm]
          rw [he0, Nat.mul_zero, Nat.zero_mod]; rfl

/-! ## 4. Part 3: Bounded-Exponent Obstruction to Uniformity -/

private def kerIdeal {α β : Type} (R : CommRingData α) (A : CommRingData β)
    (φ : RingHomData R A) : IdealData R where
  mem x := φ.toFun x = A.zero
  zero_mem := φ.map_zero
  add_mem := fun ha hb => by rw [φ.map_add, ha, hb, A.zero_add]
  neg_mem := fun {a} ha => by
    have h1 := φ.map_add (R.neg a) a
    rw [R.add_left_neg, φ.map_zero, ha, add_zero] at h1
    exact h1.symm
  mul_mem := fun r _ ha => by rw [φ.map_mul, ha, mul_zero]

private theorem p_torsion_free_pow {β : Type} (A : CommRingData β) (p : Nat)
    (htf : ∀ a : β, natMul A p a = A.zero → a = A.zero) :
    ∀ (e : Nat) (a : β), natMul A (p ^ e) a = A.zero → a = A.zero
  | 0, a, h => by
      simp only [Nat.pow_zero, natMul, A.zero_add] at h
      exact h
  | e + 1, a, h => by
      rw [Nat.pow_succ, natMul_mul] at h
      exact p_torsion_free_pow A p htf e a (htf _ h)

private theorem part3_bounded_exp {α β : Type} (p e : Nat)
    (R : CommRingData α) (A : CommRingData β) (φ : RingHomData R A)
    (_hp : 2 ≤ p)
    (hA1 : A.one ≠ A.zero)
    (htf : ∀ a : β, natMul A p a = A.zero → a = A.zero)
    (hker_nz : ∃ x : α, x ≠ R.zero ∧ φ.toFun x = A.zero)
    (hker_kill : ∀ x : α, φ.toFun x = A.zero → natMul R (p ^ e) x = R.zero) :
    HasGoldieDimAtLeast R 2 := by
  let I0 := principalIdeal R (natMul R (p ^ e) R.one)
  let I1 := kerIdeal R A φ
  let F : Fin 2 → IdealData R := fun i => if i.val = 0 then I0 else I1
  refine ⟨F, ?_, ?_⟩
  · intro i
    rcases i with ⟨v, hv⟩
    cases v with
    | zero =>
      refine ⟨natMul R (p ^ e) R.one, ⟨R.one, (R.one_mul _).symm⟩, ?_⟩
      intro h0
      have h1 : natMul A (p ^ e) A.one = A.zero := by
        rw [← φ.map_one, ← natMul_map, h0, φ.map_zero]
      exact hA1 (p_torsion_free_pow A p htf e A.one h1)
    | succ v =>
      rcases hker_nz with ⟨x, hxne, hxk⟩
      exact ⟨x, hxk, hxne⟩
  · intro f hmem hsum i
    rw [finSum_two] at hsum
    have hf0 : I0.mem (f ⟨0, by omega⟩) := hmem ⟨0, by omega⟩
    have hf1 : I1.mem (f ⟨1, by omega⟩) := hmem ⟨1, by omega⟩
    rcases hf0 with ⟨r, hr⟩
    have hf0_eq_mul : f ⟨0, by omega⟩ = natMul R (p ^ e) r := by
      rw [hr, ← natMul_mul_right, R.mul_comm r R.one, R.one_mul]
    have hphi_f0 : φ.toFun (f ⟨0, by omega⟩) = A.zero := by
      have h := congrArg φ.toFun hsum
      rw [φ.map_add, hf1, add_zero, φ.map_zero] at h
      exact h
    have hphi_r : φ.toFun r = A.zero := by
      rw [hf0_eq_mul, natMul_map] at hphi_f0
      exact p_torsion_free_pow A p htf e (φ.toFun r) hphi_f0
    have hf0_zero : f ⟨0, by omega⟩ = R.zero := by
      rw [hf0_eq_mul]
      exact hker_kill r hphi_r
    have hf1_zero : f ⟨1, by omega⟩ = R.zero := by
      rw [hf0_zero, R.zero_add] at hsum
      exact hsum
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => exact hf0_zero
    | succ v =>
      have hv0 : v = 0 := by omega
      subst hv0
      exact hf1_zero

/-! ## 5. Part 4: Genuine `ℤ_{(p)}`, Prüfer Extension `R1`, and Infinite-Sum Extension `RInf` -/

/-! ### 5a. Commutative Ring Structure on `Zp p = ℤ_{(p)}` -/

private def zpZeroRep (p : Nat) : ZpRep p :=
  ⟨0, 1, Nat.zero_lt_one, Nat.gcd_one_right p⟩

private def zpOneRep (p : Nat) : ZpRep p :=
  ⟨1, 1, Nat.zero_lt_one, Nat.gcd_one_right p⟩

private def zpAddRep {p : Nat} (a b : ZpRep p) : ZpRep p :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos, gcd_mul_right_eq_one a.coprime b.coprime⟩

private def zpNegRep {p : Nat} (a : ZpRep p) : ZpRep p :=
  ⟨-a.num, a.den, a.den_pos, a.coprime⟩

private def zpMulRep {p : Nat} (a b : ZpRep p) : ZpRep p :=
  ⟨a.num * b.num, a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos, gcd_mul_right_eq_one a.coprime b.coprime⟩

private def zpZero (p : Nat) : Zp p := Quotient.mk (zpSetoid p) (zpZeroRep p)
private def zpOne (p : Nat) : Zp p := Quotient.mk (zpSetoid p) (zpOneRep p)

private def zpAdd (p : Nat) : Zp p → Zp p → Zp p :=
  Quotient.lift₂ (fun a b => Quotient.mk (zpSetoid p) (zpAddRep a b)) fun a₁ b₁ a₂ b₂ ha hb => by
    apply Quotient.sound
    change (a₁.num * (b₁.den : Int) + b₁.num * (a₁.den : Int)) * ((a₂.den * b₂.den : Nat) : Int) =
      (a₂.num * (b₂.den : Int) + b₂.num * (a₂.den : Int)) * ((a₁.den * b₁.den : Nat) : Int)
    have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
    have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
    rw [Int.natCast_mul, Int.natCast_mul]
    grind

private def zpNeg (p : Nat) : Zp p → Zp p :=
  Quotient.lift (fun a => Quotient.mk (zpSetoid p) (zpNegRep a)) fun a₁ a₂ ha => by
    apply Quotient.sound
    change (-a₁.num) * (a₂.den : Int) = (-a₂.num) * (a₁.den : Int)
    have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
    grind

private def zpMul (p : Nat) : Zp p → Zp p → Zp p :=
  Quotient.lift₂ (fun a b => Quotient.mk (zpSetoid p) (zpMulRep a b)) fun a₁ b₁ a₂ b₂ ha hb => by
    apply Quotient.sound
    change a₁.num * b₁.num * ((a₂.den * b₂.den : Nat) : Int) =
      a₂.num * b₂.num * ((a₁.den * b₁.den : Nat) : Int)
    have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
    have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
    rw [Int.natCast_mul, Int.natCast_mul]
    grind

private def zpRing (p : Nat) : CommRingData (Zp p) where
  zero := zpZero p
  one := zpOne p
  add := zpAdd p
  neg := zpNeg p
  mul := zpMul p
  add_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    apply Quotient.sound
    change ((x.num * (y.den : Int) + y.num * (x.den : Int)) * (z.den : Int) +
      z.num * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int) =
      (x.num * ((y.den * z.den : Nat) : Int) +
      (y.num * (z.den : Int) + z.num * (y.den : Int)) * (x.den : Int)) * (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  add_comm := fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    apply Quotient.sound
    change (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((y.den * x.den : Nat) : Int) =
      (y.num * (x.den : Int) + x.num * (y.den : Int)) * ((x.den * y.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  zero_add := fun a => by
    refine Quotient.inductionOn a fun x => ?_
    apply Quotient.sound
    change (0 * (x.den : Int) + x.num * (1 : Int)) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
    simp only [Nat.one_mul]; grind
  add_left_neg := fun a => by
    refine Quotient.inductionOn a fun x => ?_
    apply Quotient.sound
    change ((-x.num) * (x.den : Int) + x.num * (x.den : Int)) * (1 : Int) = 0 * ((x.den * x.den : Nat) : Int)
    grind
  mul_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    apply Quotient.sound
    change x.num * y.num * z.num * ((x.den * (y.den * z.den) : Nat) : Int) =
      x.num * (y.num * z.num) * (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  mul_comm := fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    apply Quotient.sound
    change x.num * y.num * ((y.den * x.den : Nat) : Int) = y.num * x.num * ((x.den * y.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  one_mul := fun a => by
    refine Quotient.inductionOn a fun x => ?_
    apply Quotient.sound
    change 1 * x.num * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
    simp only [Nat.one_mul]; grind
  left_distrib := fun a b c => by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    apply Quotient.sound
    change x.num * (y.num * (z.den : Int) + z.num * (y.den : Int)) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
      (x.num * y.num * ((x.den * z.den : Nat) : Int) + x.num * z.num * ((x.den * y.den : Nat) : Int)) *
        ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind

private theorem zpRing_one_ne_zero (p : Nat) :
    (zpRing p).one ≠ (zpRing p).zero := by
  intro h
  have hrel : zpEquiv p (zpOneRep p) (zpZeroRep p) := Quotient.exact h
  simp only [zpEquiv, zpOneRep, zpZeroRep] at hrel
  omega

private theorem natMul_zpRing (p : Nat) (x : ZpRep p) :
    ∀ n : Nat, natMul (zpRing p) n (Quotient.mk (zpSetoid p) x) =
      Quotient.mk (zpSetoid p) ⟨(n : Int) * x.num, x.den, x.den_pos, x.coprime⟩
  | 0 => by
      apply Quotient.sound
      change (0 : Int) * (x.den : Int) = ((0 : Nat) : Int) * x.num * (1 : Int)
      omega
  | n + 1 => by
      simp only [natMul, natMul_zpRing p x n]
      apply Quotient.sound
      change ((n : Int) * x.num * (x.den : Int) + x.num * (x.den : Int)) * (x.den : Int) =
        ((n + 1 : Nat) : Int) * x.num * ((x.den * x.den : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add]; grind

private theorem zpRing_p_torsion_free (p : Nat) (hp : 2 ≤ p) :
    ∀ a : Zp p, natMul (zpRing p) p a = (zpRing p).zero → a = (zpRing p).zero := by
  intro a h
  refine Quotient.inductionOn a (fun x hx => ?_) h
  rw [natMul_zpRing] at hx
  have hrel : zpEquiv p ⟨(p : Int) * x.num, x.den, x.den_pos, x.coprime⟩ (zpZeroRep p) := Quotient.exact hx
  simp only [zpEquiv, zpZeroRep] at hrel
  have hx0 : x.num = 0 := by
    have hmul0 : (p : Int) * x.num = 0 := by omega
    rcases Int.mul_eq_zero.mp hmul0 with hp0 | hx0
    · omega
    · exact hx0
  apply Quotient.sound
  change x.num * (1 : Int) = 0 * (x.den : Int)
  rw [hx0]; omega

/-! ### 5b. Prüfer `p`-Group `ℤ(p^∞)` as a `ℤ_{(p)}`-Module and Uniform Ring `R1` -/

private def pruferZeroRep : PruferRep := ⟨0, 0⟩

private def pruferAddRep (p : Nat) (x y : PruferRep) : PruferRep :=
  ⟨x.num * ((p ^ y.exp : Nat) : Int) + y.num * ((p ^ x.exp : Nat) : Int), x.exp + y.exp⟩

private def pruferNegRep (x : PruferRep) : PruferRep :=
  ⟨-x.num, x.exp⟩

private def pruferActRep (p : Nat) (a : ZpRep p) (x : PruferRep) : PruferRep :=
  ⟨a.num * (extGcd a.den (p ^ x.exp)).1 * x.num, x.exp⟩

private def pruferZero (p : Nat) (hp : 2 ≤ p) : Prufer p hp :=
  Quotient.mk (pruferSetoid p hp) pruferZeroRep

private theorem pow_add_int (p a b : Nat) :
    ((p ^ (a + b) : Nat) : Int) = ((p ^ a : Nat) : Int) * ((p ^ b : Nat) : Int) := by
  rw [Nat.pow_add, Int.natCast_mul]

private def pruferAdd (p : Nat) (hp : 2 ≤ p) : Prufer p hp → Prufer p hp → Prufer p hp :=
  Quotient.lift₂ (fun x y => Quotient.mk (pruferSetoid p hp) (pruferAddRep p x y)) fun x₁ y₁ x₂ y₂ hx hy => by
    apply Quotient.sound
    rcases hx with ⟨k1, hk1⟩
    rcases hy with ⟨k2, hk2⟩
    refine ⟨k1 + k2, ?_⟩
    change (x₁.num * ((p ^ y₁.exp : Nat) : Int) + y₁.num * ((p ^ x₁.exp : Nat) : Int)) *
        ((p ^ (x₂.exp + y₂.exp) : Nat) : Int) -
      (x₂.num * ((p ^ y₂.exp : Nat) : Int) + y₂.num * ((p ^ x₂.exp : Nat) : Int)) *
        ((p ^ (x₁.exp + y₁.exp) : Nat) : Int) =
      ((p ^ ((x₁.exp + y₁.exp) + (x₂.exp + y₂.exp)) : Nat) : Int) * (k1 + k2)
    have h1 : x₁.num * ((p ^ x₂.exp : Nat) : Int) - x₂.num * ((p ^ x₁.exp : Nat) : Int) =
        ((p ^ x₁.exp : Nat) : Int) * ((p ^ x₂.exp : Nat) : Int) * k1 := by
      rw [← pow_add_int]; exact hk1
    have h2 : y₁.num * ((p ^ y₂.exp : Nat) : Int) - y₂.num * ((p ^ y₁.exp : Nat) : Int) =
        ((p ^ y₁.exp : Nat) : Int) * ((p ^ y₂.exp : Nat) : Int) * k2 := by
      rw [← pow_add_int]; exact hk2
    rw [pow_add_int p (x₁.exp + y₁.exp) (x₂.exp + y₂.exp),
        pow_add_int p x₁.exp y₁.exp, pow_add_int p x₂.exp y₂.exp]
    grind

private def pruferNeg (p : Nat) (hp : 2 ≤ p) : Prufer p hp → Prufer p hp :=
  Quotient.lift (fun x => Quotient.mk (pruferSetoid p hp) (pruferNegRep x)) fun x₁ x₂ ⟨k, hk⟩ => by
    apply Quotient.sound
    refine ⟨-k, ?_⟩
    change (-x₁.num) * ((p ^ x₂.exp : Nat) : Int) - (-x₂.num) * ((p ^ x₁.exp : Nat) : Int) =
      ((p ^ (x₁.exp + x₂.exp) : Nat) : Int) * (-k)
    have hk' : x₁.num * ((p ^ x₂.exp : Nat) : Int) - x₂.num * ((p ^ x₁.exp : Nat) : Int) =
        ((p ^ (x₁.exp + x₂.exp) : Nat) : Int) * k := hk
    grind

private theorem extGcd_den_pow_mul (p : Nat) (a : ZpRep p) (e : Nat) :
    ∃ v : Int, (a.den : Int) * (extGcd a.den (p ^ e)).1 = 1 - ((p ^ e : Nat) : Int) * v := by
  have hcop : Nat.gcd a.den (p ^ e) = 1 := gcd_pow_right_eq_one (by rw [Nat.gcd_comm]; exact a.coprime) e
  have hb := extGcd_spec a.den (p ^ e)
  rw [hcop] at hb
  exact ⟨(extGcd a.den (p ^ e)).2, by omega⟩

private def pruferAct (p : Nat) (hp : 2 ≤ p) : Zp p → Prufer p hp → Prufer p hp :=
  Quotient.lift₂ (fun a x => Quotient.mk (pruferSetoid p hp) (pruferActRep p a x)) fun a₁ x₁ a₂ x₂ ha hx => by
    apply Quotient.sound
    change ((p ^ (x₁.exp + x₂.exp) : Nat) : Int) ∣
      (a₁.num * (extGcd a₁.den (p ^ x₁.exp)).1 * x₁.num) * ((p ^ x₂.exp : Nat) : Int) -
      (a₂.num * (extGcd a₂.den (p ^ x₂.exp)).1 * x₂.num) * ((p ^ x₁.exp : Nat) : Int)
    have hcop12 : Nat.gcd (a₁.den * a₂.den) (p ^ (x₁.exp + x₂.exp)) = 1 := by
      rw [Nat.gcd_comm]
      exact gcd_mul_right_eq_one
        (by rw [Nat.gcd_comm]; exact gcd_pow_right_eq_one (by rw [Nat.gcd_comm]; exact a₁.coprime) _)
        (by rw [Nat.gcd_comm]; exact gcd_pow_right_eq_one (by rw [Nat.gcd_comm]; exact a₂.coprime) _)
    apply coprime_int_dvd_of_dvd_mul hcop12
    rcases extGcd_den_pow_mul p a₁ x₁.exp with ⟨v1, hv1⟩
    rcases extGcd_den_pow_mul p a₂ x₂.exp with ⟨v2, hv2⟩
    rcases hx with ⟨kx, hkx⟩
    have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
    have hkx' : x₁.num * ((p ^ x₂.exp : Nat) : Int) - x₂.num * ((p ^ x₁.exp : Nat) : Int) =
        ((p ^ x₁.exp : Nat) : Int) * ((p ^ x₂.exp : Nat) : Int) * kx := by
      rw [← pow_add_int]; exact hkx
    refine ⟨a₁.num * (a₂.den : Int) * kx - a₁.num * (a₂.den : Int) * x₁.num * v1 +
      a₂.num * (a₁.den : Int) * x₂.num * v2, ?_⟩
    rw [Int.natCast_mul, pow_add_int p x₁.exp x₂.exp]
    grind

private theorem prufer_add_assoc (p : Nat) (hp : 2 ≤ p) (x y z : Prufer p hp) :
    pruferAdd p hp (pruferAdd p hp x y) z = pruferAdd p hp x (pruferAdd p hp y z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  change ((a.num * ((p ^ b.exp : Nat) : Int) + b.num * ((p ^ a.exp : Nat) : Int)) * ((p ^ c.exp : Nat) : Int) +
      c.num * ((p ^ (a.exp + b.exp) : Nat) : Int)) * ((p ^ (a.exp + (b.exp + c.exp)) : Nat) : Int) -
    (a.num * ((p ^ (b.exp + c.exp) : Nat) : Int) +
      (b.num * ((p ^ c.exp : Nat) : Int) + c.num * ((p ^ b.exp : Nat) : Int)) * ((p ^ a.exp : Nat) : Int)) *
      ((p ^ ((a.exp + b.exp) + c.exp) : Nat) : Int) =
    ((p ^ (((a.exp + b.exp) + c.exp) + (a.exp + (b.exp + c.exp))) : Nat) : Int) * 0
  have he : (a.exp + b.exp) + c.exp = a.exp + (b.exp + c.exp) := Nat.add_assoc _ _ _
  rw [he, pow_add_int p a.exp b.exp, pow_add_int p b.exp c.exp]
  grind

private theorem prufer_add_comm (p : Nat) (hp : 2 ≤ p) (x y : Prufer p hp) :
    pruferAdd p hp x y = pruferAdd p hp y x := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  change (a.num * ((p ^ b.exp : Nat) : Int) + b.num * ((p ^ a.exp : Nat) : Int)) * ((p ^ (b.exp + a.exp) : Nat) : Int) -
    (b.num * ((p ^ a.exp : Nat) : Int) + a.num * ((p ^ b.exp : Nat) : Int)) * ((p ^ (a.exp + b.exp) : Nat) : Int) =
    ((p ^ ((a.exp + b.exp) + (b.exp + a.exp)) : Nat) : Int) * 0
  rw [Nat.add_comm b.exp a.exp]; grind

private theorem prufer_zero_add (p : Nat) (hp : 2 ≤ p) (x : Prufer p hp) :
    pruferAdd p hp (pruferZero p hp) x = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  change (0 * ((p ^ a.exp : Nat) : Int) + a.num * ((p ^ 0 : Nat) : Int)) * ((p ^ a.exp : Nat) : Int) -
    a.num * ((p ^ (0 + a.exp) : Nat) : Int) = ((p ^ ((0 + a.exp) + a.exp) : Nat) : Int) * 0
  simp only [Nat.pow_zero, Nat.zero_add]; grind

private theorem prufer_add_left_neg (p : Nat) (hp : 2 ≤ p) (x : Prufer p hp) :
    pruferAdd p hp (pruferNeg p hp x) x = pruferZero p hp := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  change ((-a.num) * ((p ^ a.exp : Nat) : Int) + a.num * ((p ^ a.exp : Nat) : Int)) * ((p ^ 0 : Nat) : Int) -
    0 * ((p ^ (a.exp + a.exp) : Nat) : Int) = ((p ^ ((a.exp + a.exp) + 0) : Nat) : Int) * 0
  grind

private theorem prufer_one_act (p : Nat) (hp : 2 ≤ p) (x : Prufer p hp) :
    pruferAct p hp (zpOne p) x = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound
  change ((p ^ (a.exp + a.exp) : Nat) : Int) ∣
    (1 * (extGcd 1 (p ^ a.exp)).1 * a.num) * ((p ^ a.exp : Nat) : Int) -
    a.num * ((p ^ a.exp : Nat) : Int)
  rcases extGcd_den_pow_mul p (zpOneRep p) a.exp with ⟨v, hv⟩
  simp only [zpOneRep] at hv
  refine ⟨-a.num * v, ?_⟩
  rw [pow_add_int p a.exp a.exp]
  grind

private theorem prufer_zero_act (p : Nat) (hp : 2 ≤ p) (x : Prufer p hp) :
    pruferAct p hp (zpZero p) x = pruferZero p hp := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound
  refine ⟨0, ?_⟩
  change (0 * (extGcd 1 (p ^ a.exp)).1 * a.num) * ((p ^ 0 : Nat) : Int) -
    0 * ((p ^ a.exp : Nat) : Int) = ((p ^ (a.exp + 0) : Nat) : Int) * 0
  grind

private theorem prufer_mul_act (p : Nat) (hp : 2 ≤ p) (a b : Zp p) (x : Prufer p hp) :
    pruferAct p hp (zpMul p a b) x = pruferAct p hp a (pruferAct p hp b x) := by
  refine Quotient.inductionOn₃ a b x fun ar br xr => ?_
  apply Quotient.sound
  change ((p ^ (xr.exp + xr.exp) : Nat) : Int) ∣
    (ar.num * br.num * (extGcd (ar.den * br.den) (p ^ xr.exp)).1 * xr.num) * ((p ^ xr.exp : Nat) : Int) -
    (ar.num * (extGcd ar.den (p ^ xr.exp)).1 * (br.num * (extGcd br.den (p ^ xr.exp)).1 * xr.num)) *
      ((p ^ xr.exp : Nat) : Int)
  have hcop : Nat.gcd (ar.den * br.den) (p ^ (xr.exp + xr.exp)) = 1 := by
    rw [Nat.gcd_comm]
    exact gcd_mul_right_eq_one
      (by rw [Nat.gcd_comm]; exact gcd_pow_right_eq_one (by rw [Nat.gcd_comm]; exact ar.coprime) _)
      (by rw [Nat.gcd_comm]; exact gcd_pow_right_eq_one (by rw [Nat.gcd_comm]; exact br.coprime) _)
  apply coprime_int_dvd_of_dvd_mul hcop
  rcases extGcd_den_pow_mul p (zpMulRep ar br) xr.exp with ⟨vab, hvab⟩
  rcases extGcd_den_pow_mul p ar xr.exp with ⟨va, hva⟩
  rcases extGcd_den_pow_mul p br xr.exp with ⟨vb, hvb⟩
  simp only [zpMulRep] at hvab
  refine ⟨ar.num * br.num * xr.num * (va + vb - ((p ^ xr.exp : Nat) : Int) * (va * vb) - vab), ?_⟩
  rw [Int.natCast_mul, pow_add_int p xr.exp xr.exp]
  rw [Int.natCast_mul] at hvab
  grind

private theorem prufer_add_act (p : Nat) (hp : 2 ≤ p) (a b : Zp p) (x : Prufer p hp) :
    pruferAct p hp (zpAdd p a b) x = pruferAdd p hp (pruferAct p hp a x) (pruferAct p hp b x) := by
  refine Quotient.inductionOn₃ a b x fun ar br xr => ?_
  apply Quotient.sound
  change ((p ^ (xr.exp + (xr.exp + xr.exp)) : Nat) : Int) ∣
    ((ar.num * (br.den : Int) + br.num * (ar.den : Int)) *
      (extGcd (ar.den * br.den) (p ^ xr.exp)).1 * xr.num) * ((p ^ (xr.exp + xr.exp) : Nat) : Int) -
    ((ar.num * (extGcd ar.den (p ^ xr.exp)).1 * xr.num) * ((p ^ xr.exp : Nat) : Int) +
      (br.num * (extGcd br.den (p ^ xr.exp)).1 * xr.num) * ((p ^ xr.exp : Nat) : Int)) *
      ((p ^ xr.exp : Nat) : Int)
  have hcop : Nat.gcd (ar.den * br.den) (p ^ (xr.exp + (xr.exp + xr.exp))) = 1 := by
    rw [Nat.gcd_comm]
    exact gcd_mul_right_eq_one
      (by rw [Nat.gcd_comm]; exact gcd_pow_right_eq_one (by rw [Nat.gcd_comm]; exact ar.coprime) _)
      (by rw [Nat.gcd_comm]; exact gcd_pow_right_eq_one (by rw [Nat.gcd_comm]; exact br.coprime) _)
  apply coprime_int_dvd_of_dvd_mul hcop
  rcases extGcd_den_pow_mul p (zpAddRep ar br) xr.exp with ⟨vab, hvab⟩
  rcases extGcd_den_pow_mul p ar xr.exp with ⟨va, hva⟩
  rcases extGcd_den_pow_mul p br xr.exp with ⟨vb, hvb⟩
  simp only [zpAddRep] at hvab
  refine ⟨(ar.num * (br.den : Int) * (va - vab) + br.num * (ar.den : Int) * (vb - vab)) * xr.num, ?_⟩
  rw [Int.natCast_mul, pow_add_int p xr.exp (xr.exp + xr.exp), pow_add_int p xr.exp xr.exp]
  rw [Int.natCast_mul] at hvab
  grind

private theorem prufer_act_add (p : Nat) (hp : 2 ≤ p) (a : Zp p) (x y : Prufer p hp) :
    pruferAct p hp a (pruferAdd p hp x y) = pruferAdd p hp (pruferAct p hp a x) (pruferAct p hp a y) := by
  refine Quotient.inductionOn₃ a x y fun ar xr yr => ?_
  apply Quotient.sound
  change ((p ^ ((xr.exp + yr.exp) + (xr.exp + yr.exp)) : Nat) : Int) ∣
    (ar.num * (extGcd ar.den (p ^ (xr.exp + yr.exp))).1 *
      (xr.num * ((p ^ yr.exp : Nat) : Int) + yr.num * ((p ^ xr.exp : Nat) : Int))) *
      ((p ^ (xr.exp + yr.exp) : Nat) : Int) -
    ((ar.num * (extGcd ar.den (p ^ xr.exp)).1 * xr.num) * ((p ^ yr.exp : Nat) : Int) +
      (ar.num * (extGcd ar.den (p ^ yr.exp)).1 * yr.num) * ((p ^ xr.exp : Nat) : Int)) *
      ((p ^ (xr.exp + yr.exp) : Nat) : Int)
  have hcop : Nat.gcd ar.den (p ^ ((xr.exp + yr.exp) + (xr.exp + yr.exp))) = 1 :=
    gcd_pow_right_eq_one (by rw [Nat.gcd_comm]; exact ar.coprime) _
  apply coprime_int_dvd_of_dvd_mul hcop
  rcases extGcd_den_pow_mul p ar (xr.exp + yr.exp) with ⟨vxy, hvxy⟩
  rcases extGcd_den_pow_mul p ar xr.exp with ⟨vx, hvx⟩
  rcases extGcd_den_pow_mul p ar yr.exp with ⟨vy, hvy⟩
  refine ⟨ar.num * (xr.num * (vx - ((p ^ yr.exp : Nat) : Int) * vxy) +
    yr.num * (vy - ((p ^ xr.exp : Nat) : Int) * vxy)), ?_⟩
  rw [pow_add_int p (xr.exp + yr.exp) (xr.exp + yr.exp), pow_add_int p xr.exp yr.exp]
  rw [pow_add_int p xr.exp yr.exp] at hvxy
  grind

private def r1Ring (p : Nat) (hp : 2 ≤ p) : CommRingData (Zp p × Prufer p hp) where
  zero := (zpZero p, pruferZero p hp)
  one := (zpOne p, pruferZero p hp)
  add := fun a b => (zpAdd p a.1 b.1, pruferAdd p hp a.2 b.2)
  neg := fun a => (zpNeg p a.1, pruferNeg p hp a.2)
  mul := fun a b => (zpMul p a.1 b.1, pruferAdd p hp (pruferAct p hp a.1 b.2) (pruferAct p hp b.1 a.2))
  add_assoc := fun a b c => Prod.ext ((zpRing p).add_assoc a.1 b.1 c.1) (prufer_add_assoc p hp a.2 b.2 c.2)
  add_comm := fun a b => Prod.ext ((zpRing p).add_comm a.1 b.1) (prufer_add_comm p hp a.2 b.2)
  zero_add := fun a => Prod.ext ((zpRing p).zero_add a.1) (prufer_zero_add p hp a.2)
  add_left_neg := fun a => Prod.ext ((zpRing p).add_left_neg a.1) (prufer_add_left_neg p hp a.2)
  mul_assoc := fun a b c => by
    apply Prod.ext
    · exact (zpRing p).mul_assoc a.1 b.1 c.1
    · dsimp only
      rw [prufer_act_add, prufer_act_add, ← prufer_mul_act, ← prufer_mul_act,
          ← prufer_mul_act, ← prufer_mul_act]
      have hca : zpMul p c.1 a.1 = zpMul p a.1 c.1 := (zpRing p).mul_comm c.1 a.1
      have hcb : zpMul p c.1 b.1 = zpMul p b.1 c.1 := (zpRing p).mul_comm c.1 b.1
      rw [hca, hcb, prufer_add_assoc]
  mul_comm := fun a b => Prod.ext ((zpRing p).mul_comm a.1 b.1) (prufer_add_comm p hp _ _)
  one_mul := fun a => by
    apply Prod.ext
    · exact (zpRing p).one_mul a.1
    · dsimp only
      rw [prufer_one_act]
      have h0 : pruferAct p hp a.1 (pruferZero p hp) = pruferZero p hp := by
        refine Quotient.inductionOn a.1 fun ar => ?_
        apply Quotient.sound
        refine ⟨0, ?_⟩
        change (ar.num * (extGcd ar.den (p ^ 0)).1 * 0) * ((p ^ 0 : Nat) : Int) -
          0 * ((p ^ 0 : Nat) : Int) = ((p ^ (0 + 0) : Nat) : Int) * 0
        grind
      rw [h0, prufer_add_comm, prufer_zero_add]
  left_distrib := fun a b c => by
    apply Prod.ext
    · exact (zpRing p).left_distrib a.1 b.1 c.1
    · dsimp only
      rw [prufer_act_add, prufer_add_act]
      calc
        pruferAdd p hp (pruferAdd p hp (pruferAct p hp a.1 b.2) (pruferAct p hp a.1 c.2))
            (pruferAdd p hp (pruferAct p hp b.1 a.2) (pruferAct p hp c.1 a.2))
          = pruferAdd p hp (pruferAct p hp a.1 b.2)
              (pruferAdd p hp (pruferAct p hp a.1 c.2)
                (pruferAdd p hp (pruferAct p hp b.1 a.2) (pruferAct p hp c.1 a.2))) :=
            prufer_add_assoc _ _ _ _ _
        _ = pruferAdd p hp (pruferAct p hp a.1 b.2)
              (pruferAdd p hp (pruferAct p hp b.1 a.2)
                (pruferAdd p hp (pruferAct p hp a.1 c.2) (pruferAct p hp c.1 a.2))) := by
            congr 1
            rw [← prufer_add_assoc, prufer_add_comm p hp (pruferAct p hp a.1 c.2) (pruferAct p hp b.1 a.2),
                prufer_add_assoc]
        _ = pruferAdd p hp (pruferAdd p hp (pruferAct p hp a.1 b.2) (pruferAct p hp b.1 a.2))
              (pruferAdd p hp (pruferAct p hp a.1 c.2) (pruferAct p hp c.1 a.2)) :=
            (prufer_add_assoc _ _ _ _ _).symm

private def aug1 (p : Nat) (hp : 2 ≤ p) : RingHomData (r1Ring p hp) (zpRing p) where
  toFun := Prod.fst
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

private theorem natMul_r1_zero_fst (p : Nat) (hp : 2 ≤ p) (xr : PruferRep) :
    ∀ n : Nat, natMul (r1Ring p hp) n (zpZero p, Quotient.mk (pruferSetoid p hp) xr) =
      (zpZero p, Quotient.mk (pruferSetoid p hp) ⟨(n : Int) * xr.num, xr.exp⟩)
  | 0 => by
      apply Prod.ext
      · rfl
      · apply Quotient.sound
        refine ⟨0, ?_⟩
        change (0 : Int) * ((p ^ xr.exp : Nat) : Int) - ((0 : Nat) : Int) * xr.num * ((p ^ 0 : Nat) : Int) =
          ((p ^ (0 + xr.exp) : Nat) : Int) * 0
        grind
  | n + 1 => by
      simp only [natMul, natMul_r1_zero_fst p hp xr n]
      apply Prod.ext ((zpRing p).zero_add (zpZero p))
      apply Quotient.sound
      refine ⟨0, ?_⟩
      change (((n : Int) * xr.num) * ((p ^ xr.exp : Nat) : Int) + xr.num * ((p ^ xr.exp : Nat) : Int)) *
          ((p ^ xr.exp : Nat) : Int) -
        (((n + 1 : Nat) : Int) * xr.num) * ((p ^ (xr.exp + xr.exp) : Nat) : Int) =
        ((p ^ ((xr.exp + xr.exp) + xr.exp) : Nat) : Int) * 0
      rw [pow_add_int p xr.exp xr.exp, Int.natCast_add]; grind

private theorem prufer_gen_ne_zero (p : Nat) (hp : 2 ≤ p) :
    Quotient.mk (pruferSetoid p hp) ⟨1, 1⟩ ≠ pruferZero p hp := by
  intro h
  have hrel : pruferEquiv p ⟨1, 1⟩ pruferZeroRep := Quotient.exact h
  rcases hrel with ⟨k, hk⟩
  simp only [pruferZeroRep, Nat.add_zero, Nat.pow_zero, Nat.pow_one] at hk
  have hdvd : (p : Int) ∣ (1 : Int) := ⟨k, by omega⟩
  have hp1 : p = 1 := nat_eq_one_of_int_dvd_one hdvd
  omega

private theorem r1_is_ext (p : Nat) (hp : 2 ≤ p) :
    IsPLocalTorsionExtension p (r1Ring p hp) (zpRing p) (aug1 p hp) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q; exact ⟨(q, pruferZero p hp), rfl⟩
  · refine ⟨(zpZero p, Quotient.mk (pruferSetoid p hp) ⟨1, 1⟩), ?_, rfl⟩
    intro h
    exact prufer_gen_ne_zero p hp (congrArg Prod.snd h)
  · intro x y hx hy
    have hx' : x.1 = zpZero p := hx
    have hy' : y.1 = zpZero p := hy
    apply Prod.ext
    · change zpMul p x.1 y.1 = zpZero p
      rw [hx', hy']
      exact zero_mul (zpRing p) (zpZero p)
    · change pruferAdd p hp (pruferAct p hp x.1 y.2) (pruferAct p hp y.1 x.2) = pruferZero p hp
      rw [hx', hy', prufer_zero_act, prufer_zero_act, prufer_zero_add]
  · intro x hx
    have hx' : x.1 = zpZero p := hx
    rcases x with ⟨a, b⟩
    dsimp only at hx'
    subst hx'
    refine Quotient.inductionOn b fun xr => ?_
    refine ⟨xr.exp, ?_⟩
    rw [natMul_r1_zero_fst]
    apply Prod.ext
    · rfl
    · apply Quotient.sound
      refine ⟨xr.num, ?_⟩
      change ((p ^ xr.exp : Nat) : Int) * xr.num * ((p ^ 0 : Nat) : Int) - 0 * ((p ^ xr.exp : Nat) : Int) =
        ((p ^ (xr.exp + 0) : Nat) : Int) * xr.num
      simp only [Nat.pow_zero, Nat.add_zero]; grind

private theorem padic_factor_nat (p : Nat) (hp : 2 ≤ p) (n : Nat) (hpos : 0 < n) :
    ∃ k m : Nat, n = p ^ k * m ∧ ¬ (p ∣ m) := by
  by_cases hd : p ∣ n
  · rcases hd with ⟨q, hq⟩
    have hqpos : 0 < q := by
      cases q with
      | zero => simp only [Nat.mul_zero] at hq; omega
      | succ _ => exact Nat.succ_pos _
    have hqlt : q < n := by
      have h1 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp
      omega
    rcases padic_factor_nat p hp q hqpos with ⟨k, m, hqm, hnd⟩
    refine ⟨k + 1, m, ?_, hnd⟩
    rw [hq, hqm, Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
  · exact ⟨0, n, by simp only [Nat.pow_zero, Nat.one_mul], hd⟩
termination_by n

private theorem padic_factor_int (p : Nat) (hp : 2 ≤ p) (n : Int) (hn : n ≠ 0) :
    ∃ (k : Nat) (m : Int), n = ((p ^ k : Nat) : Int) * m ∧ ¬ (p ∣ m.natAbs) := by
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  rcases padic_factor_nat p hp n.natAbs hpos with ⟨k, m, hm, hnd⟩
  by_cases hnn : 0 ≤ n
  · refine ⟨k, (m : Int), ?_, by rw [Int.natAbs_natCast]; exact hnd⟩
    have hn_eq : n = (n.natAbs : Int) := by omega
    rw [hn_eq, hm, Int.natCast_mul]
  · refine ⟨k, -(m : Int), ?_, by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hnd⟩
    have hn_eq : n = -(n.natAbs : Int) := by omega
    rw [hn_eq, hm, Int.natCast_mul, Int.mul_neg]

private theorem prime_inv_mod (p : Nat) (hp : IsPrimeNat p) (m : Int) (hnd : ¬ (p ∣ m.natAbs)) :
    ∃ w : Int, (p : Int) ∣ m * w - 1 := by
  have hcop : Nat.gcd m.natAbs p = 1 := by
    have hd : Nat.gcd m.natAbs p ∣ p := Nat.gcd_dvd_right _ _
    rcases hp.2 _ hd with h1 | hp_eq
    · exact h1
    · exfalso
      have hdm : Nat.gcd m.natAbs p ∣ m.natAbs := Nat.gcd_dvd_left _ _
      rw [hp_eq] at hdm
      exact hnd hdm
  have hb := extGcd_spec m.natAbs p
  rw [hcop] at hb
  by_cases hnn : 0 ≤ m
  · have hm : (m.natAbs : Int) = m := by omega
    rw [hm] at hb
    exact ⟨(extGcd m.natAbs p).1, -(extGcd m.natAbs p).2, by grind⟩
  · have hm : (m.natAbs : Int) = -m := by omega
    rw [hm] at hb
    exact ⟨-(extGcd m.natAbs p).1, -(extGcd m.natAbs p).2, by grind⟩

private theorem r1_mul_hits_gen (p : Nat) (hp : IsPrimeNat p) :
    ∀ u : Zp p × Prufer p hp.1, u ≠ (r1Ring p hp.1).zero →
      ∃ r : Zp p × Prufer p hp.1, (r1Ring p hp.1).mul r u = (zpZero p, Quotient.mk (pruferSetoid p hp.1) ⟨1, 1⟩) := by
  intro u hune
  rcases u with ⟨a, b⟩
  by_cases ha : a = zpZero p
  · subst ha
    have hbne : b ≠ pruferZero p hp.1 := fun hb => hune (Prod.ext rfl hb)
    refine Quotient.inductionOn b (fun xr hxr => ?_) hbne
    have hndvd : ¬ (((p ^ xr.exp : Nat) : Int) ∣ xr.num) := by
      intro hdvd
      apply hxr
      apply Quotient.sound
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      change xr.num * ((p ^ 0 : Nat) : Int) - 0 * ((p ^ xr.exp : Nat) : Int) =
        ((p ^ (xr.exp + 0) : Nat) : Int) * q
      simp only [Nat.pow_zero, Nat.add_zero]; grind
    have hnum_ne : xr.num ≠ 0 := by
      intro h0; apply hndvd; exact ⟨0, by rw [h0, Int.mul_zero]⟩
    rcases padic_factor_int p hp.1 xr.num hnum_ne with ⟨k, m, hm, hnd⟩
    have hke : k < xr.exp := by
      by_cases hle : xr.exp ≤ k
      · exfalso; apply hndvd
        have hsub : k = xr.exp + (k - xr.exp) := by omega
        refine ⟨((p ^ (k - xr.exp) : Nat) : Int) * m, ?_⟩
        rw [hm, hsub, pow_add_int]; grind
      · omega
    rcases prime_inv_mod p hp m hnd with ⟨w, q, hq⟩
    let t := xr.exp - 1 - k
    have hexp : xr.exp = k + t + 1 := by omega
    let rRep : ZpRep p := ⟨w * ((p ^ t : Nat) : Int), 1, Nat.zero_lt_one, Nat.gcd_one_right p⟩
    refine ⟨(Quotient.mk (zpSetoid p) rRep, pruferZero p hp.1), ?_⟩
    apply Prod.ext
    · change (zpRing p).mul (Quotient.mk (zpSetoid p) rRep) (zpRing p).zero = (zpRing p).zero
      exact mul_zero (zpRing p) _
    · change pruferAdd p hp.1 (pruferAct p hp.1 (Quotient.mk (zpSetoid p) rRep) (Quotient.mk (pruferSetoid p hp.1) xr))
        (pruferAct p hp.1 (zpZero p) (pruferZero p hp.1)) = Quotient.mk (pruferSetoid p hp.1) ⟨1, 1⟩
      rw [prufer_zero_act, prufer_add_comm, prufer_zero_add]
      apply Quotient.sound
      change ((p ^ (xr.exp + 1) : Nat) : Int) ∣
        (rRep.num * (extGcd rRep.den (p ^ xr.exp)).1 * xr.num) * ((p ^ 1 : Nat) : Int) -
        1 * ((p ^ xr.exp : Nat) : Int)
      rcases extGcd_den_pow_mul p rRep xr.exp with ⟨v, hv⟩
      simp only [rRep] at hv ⊢
      refine ⟨q - w * m * ((p ^ (k + t) : Nat) : Int) * v, ?_⟩
      have hpow_e : ((p ^ xr.exp : Nat) : Int) = ((p ^ k : Nat) : Int) * ((p ^ t : Nat) : Int) * (p : Int) := by
        rw [hexp, pow_add_int p (k + t) 1, pow_add_int p k t, Nat.pow_one]
      have hpow_kt : ((p ^ (k + t) : Nat) : Int) = ((p ^ k : Nat) : Int) * ((p ^ t : Nat) : Int) :=
        pow_add_int p k t
      rw [pow_add_int p xr.exp 1, Nat.pow_one, hm]
      grind
  · refine Quotient.inductionOn a (fun ar har => ?_) ha
    have hnum_ne : ar.num ≠ 0 := by
      intro h0
      apply har
      apply Quotient.sound
      change ar.num * (1 : Int) = 0 * (ar.den : Int)
      rw [h0]; omega
    rcases padic_factor_int p hp.1 ar.num hnum_ne with ⟨k, m, hm, hnd⟩
    rcases prime_inv_mod p hp m hnd with ⟨w, q, hq⟩
    let yRep : PruferRep := ⟨(ar.den : Int) * w, k + 1⟩
    refine ⟨(zpZero p, Quotient.mk (pruferSetoid p hp.1) yRep), ?_⟩
    apply Prod.ext
    · change (zpRing p).mul (zpRing p).zero (Quotient.mk (zpSetoid p) ar) = (zpRing p).zero
      exact zero_mul (zpRing p) _
    · change pruferAdd p hp.1 (pruferAct p hp.1 (zpZero p) b)
        (pruferAct p hp.1 (Quotient.mk (zpSetoid p) ar) (Quotient.mk (pruferSetoid p hp.1) yRep)) =
        Quotient.mk (pruferSetoid p hp.1) ⟨1, 1⟩
      rw [prufer_zero_act, prufer_zero_add]
      apply Quotient.sound
      change ((p ^ ((k + 1) + 1) : Nat) : Int) ∣
        (ar.num * (extGcd ar.den (p ^ (k + 1))).1 * ((ar.den : Int) * w)) * ((p ^ 1 : Nat) : Int) -
        1 * ((p ^ (k + 1) : Nat) : Int)
      rcases extGcd_den_pow_mul p ar (k + 1) with ⟨v, hv⟩
      refine ⟨q - ((p ^ k : Nat) : Int) * m * w * v, ?_⟩
      rw [pow_add_int p (k + 1) 1, pow_add_int p k 1, Nat.pow_one, hm]
      grind

private theorem r1_is_uniform (p : Nat) (hp : IsPrimeNat p) :
    IsUniformRing (r1Ring p hp.1) := by
  have h10 : (r1Ring p hp.1).one ≠ (r1Ring p hp.1).zero := by
    intro h
    exact zpRing_one_ne_zero p (congrArg Prod.fst h)
  rw [(part1_uniform (r1Ring p hp.1) h10).2]
  intro a b ha hb
  rcases r1_mul_hits_gen p hp a ha with ⟨r, hr⟩
  rcases r1_mul_hits_gen p hp b hb with ⟨s, hs⟩
  refine ⟨r, s, by rw [hr, hs], ?_⟩
  rw [hr]
  intro h0
  exact prufer_gen_ne_zero p hp.1 (congrArg Prod.snd h0)

/-! ### 5c. Infinite-Goldie-Dimension `p`-Local Ring `RInf` on `Zp p × (Nat → Fin p)` -/

private def finAdd {p : Nat} (hp : 2 ≤ p) (x y : Fin p) : Fin p :=
  ⟨(x.val + y.val) % p, Nat.mod_lt _ (by omega)⟩

private def finNeg {p : Nat} (hp : 2 ≤ p) (x : Fin p) : Fin p :=
  ⟨(p - x.val) % p, Nat.mod_lt _ (by omega)⟩

private theorem int_emod_eq_of_dvd {a b : Int} {p : Nat}
    (hdvd : (p : Int) ∣ a - b) : a % (p : Int) = b % (p : Int) := by
  rcases hdvd with ⟨k, hk⟩
  have ha : a = b + (p : Int) * k := by omega
  rw [ha, Int.add_mul_emod_self_left]

private def zpActFin (p : Nat) (hp : 2 ≤ p) : Zp p → Fin p → Fin p :=
  Quotient.lift (fun a (v : Fin p) =>
    ⟨((a.num * (extGcd a.den p).1 * (v.val : Int)) % (p : Int)).toNat, by
      have hpos : (0 : Int) < (p : Int) := by omega
      have hnn := Int.emod_nonneg (a.num * (extGcd a.den p).1 * (v.val : Int)) (by omega : (p : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos (a.num * (extGcd a.den p).1 * (v.val : Int)) hpos
      omega⟩) fun a₁ a₂ ha => by
    funext v; apply Fin.ext
    apply toNat_emod_eq_of_emod_eq (by omega)
    apply int_emod_eq_of_dvd
    have hcop12 : Nat.gcd (a₁.den * a₂.den) p = 1 := by
      rw [Nat.gcd_comm]
      exact gcd_mul_right_eq_one a₁.coprime a₂.coprime
    apply coprime_int_dvd_of_dvd_mul hcop12
    rcases extGcd_den_pow_mul p a₁ 1 with ⟨v1, hv1⟩
    rcases extGcd_den_pow_mul p a₂ 1 with ⟨v2, hv2⟩
    simp only [Nat.pow_one] at hv1 hv2
    have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
    refine ⟨(a₂.num * (a₁.den : Int) * v2 - a₁.num * (a₂.den : Int) * v1) * (v.val : Int), ?_⟩
    rw [Int.natCast_mul]; grind

private theorem zpActFin_one (p : Nat) (hp : 2 ≤ p) (v : Fin p) :
    zpActFin p hp (zpOne p) v = v := by
  apply Fin.ext
  have hpos : 0 < p := by omega
  have hlt : v.val < p := v.isLt
  have hmod : (1 * (extGcd 1 p).1 * (v.val : Int)) % (p : Int) = (v.val : Int) % (p : Int) := by
    apply int_emod_eq_of_dvd
    rcases extGcd_den_pow_mul p (zpOneRep p) 1 with ⟨u, hu⟩
    simp only [zpOneRep, Nat.pow_one] at hu
    exact ⟨-u * (v.val : Int), by grind⟩
  have hvmod : (v.val : Int) % (p : Int) = (v.val : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  change ((1 * (extGcd 1 p).1 * (v.val : Int)) % (p : Int)).toNat = v.val
  rw [hmod, hvmod]; omega

private theorem zpActFin_zero_left (p : Nat) (hp : 2 ≤ p) (v : Fin p) :
    zpActFin p hp (zpZero p) v = ⟨0, by omega⟩ := by
  apply Fin.ext
  change ((0 * (extGcd 1 p).1 * (v.val : Int)) % (p : Int)).toNat = 0
  simp only [Int.zero_mul, Int.zero_emod]; rfl

private theorem zpActFin_zero_right (p : Nat) (hp : 2 ≤ p) (a : Zp p) :
    zpActFin p hp a ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  refine Quotient.inductionOn a fun ar => ?_
  apply Fin.ext
  change ((ar.num * (extGcd ar.den p).1 * ((0 : Nat) : Int)) % (p : Int)).toNat = 0
  have : ar.num * (extGcd ar.den p).1 * ((0 : Nat) : Int) = 0 := by omega
  rw [this, Int.zero_emod]; rfl

private theorem zpActFin_mul (p : Nat) (hp : 2 ≤ p) (a b : Zp p) (v : Fin p) :
    zpActFin p hp (zpMul p a b) v = zpActFin p hp a (zpActFin p hp b v) := by
  refine Quotient.inductionOn₂ a b fun ar br => ?_
  apply Fin.ext
  have hpos : 0 < p := by omega
  change (((ar.num * br.num * (extGcd (ar.den * br.den) p).1 * (v.val : Int)) % (p : Int)).toNat) =
    (((ar.num * (extGcd ar.den p).1 *
      ((((br.num * (extGcd br.den p).1 * (v.val : Int)) % (p : Int)).toNat : Nat) : Int)) % (p : Int)).toNat)
  apply toNat_emod_eq_of_emod_eq hpos
  rw [int_emod_toNat_cast _ hpos]
  have hrhs : (ar.num * (extGcd ar.den p).1 * ((br.num * (extGcd br.den p).1 * (v.val : Int)) % (p : Int))) % (p : Int) =
      (ar.num * (extGcd ar.den p).1 * (br.num * (extGcd br.den p).1 * (v.val : Int))) % (p : Int) := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [hrhs]
  apply int_emod_eq_of_dvd
  have hcop : Nat.gcd (ar.den * br.den) p = 1 := by
    rw [Nat.gcd_comm]
    exact gcd_mul_right_eq_one ar.coprime br.coprime
  apply coprime_int_dvd_of_dvd_mul hcop
  rcases extGcd_den_pow_mul p (zpMulRep ar br) 1 with ⟨vab, hvab⟩
  rcases extGcd_den_pow_mul p ar 1 with ⟨va, hva⟩
  rcases extGcd_den_pow_mul p br 1 with ⟨vb, hvb⟩
  simp only [zpMulRep, Nat.pow_one] at hvab hva hvb
  rw [Int.natCast_mul] at hvab
  refine ⟨ar.num * br.num * (v.val : Int) * (va + vb - (p : Int) * (va * vb) - vab), ?_⟩
  rw [Int.natCast_mul]; grind

private theorem zpActFin_add_left (p : Nat) (hp : 2 ≤ p) (a b : Zp p) (v : Fin p) :
    zpActFin p hp (zpAdd p a b) v = finAdd hp (zpActFin p hp a v) (zpActFin p hp b v) := by
  refine Quotient.inductionOn₂ a b fun ar br => ?_
  apply Fin.ext
  have hpos : 0 < p := by omega
  have hR : (((((ar.num * (extGcd ar.den p).1 * (v.val : Int)) % (p : Int)).toNat +
      ((br.num * (extGcd br.den p).1 * (v.val : Int)) % (p : Int)).toNat) % p : Nat) : Int) =
      (ar.num * (extGcd ar.den p).1 * (v.val : Int) + br.num * (extGcd br.den p).1 * (v.val : Int)) % (p : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, int_emod_toNat_cast _ hpos, int_emod_toNat_cast _ hpos,
        Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  have hL : (((ar.num * (br.den : Int) + br.num * (ar.den : Int)) *
      (extGcd (ar.den * br.den) p).1 * (v.val : Int)) % (p : Int)) =
      (ar.num * (extGcd ar.den p).1 * (v.val : Int) + br.num * (extGcd br.den p).1 * (v.val : Int)) % (p : Int) := by
    apply int_emod_eq_of_dvd
    have hcop : Nat.gcd (ar.den * br.den) p = 1 := by
      rw [Nat.gcd_comm]
      exact gcd_mul_right_eq_one ar.coprime br.coprime
    apply coprime_int_dvd_of_dvd_mul hcop
    rcases extGcd_den_pow_mul p (zpAddRep ar br) 1 with ⟨vab, hvab⟩
    rcases extGcd_den_pow_mul p ar 1 with ⟨va, hva⟩
    rcases extGcd_den_pow_mul p br 1 with ⟨vb, hvb⟩
    simp only [zpAddRep, Nat.pow_one] at hvab hva hvb
    rw [Int.natCast_mul] at hvab
    refine ⟨(ar.num * (br.den : Int) * (va - vab) + br.num * (ar.den : Int) * (vb - vab)) * (v.val : Int), ?_⟩
    rw [Int.natCast_mul]; grind
  have hEq := int_emod_toNat_cast ((ar.num * (br.den : Int) + br.num * (ar.den : Int)) *
      (extGcd (ar.den * br.den) p).1 * (v.val : Int)) hpos
  change (((ar.num * (br.den : Int) + br.num * (ar.den : Int)) *
      (extGcd (ar.den * br.den) p).1 * (v.val : Int)) % (p : Int)).toNat =
      (((ar.num * (extGcd ar.den p).1 * (v.val : Int)) % (p : Int)).toNat +
      ((br.num * (extGcd br.den p).1 * (v.val : Int)) % (p : Int)).toNat) % p
  omega

private theorem zpActFin_add_right (p : Nat) (hp : 2 ≤ p) (a : Zp p) (v w : Fin p) :
    zpActFin p hp a (finAdd hp v w) = finAdd hp (zpActFin p hp a v) (zpActFin p hp a w) := by
  refine Quotient.inductionOn a fun ar => ?_
  apply Fin.ext
  have hpos : 0 < p := by omega
  have hL : (ar.num * (extGcd ar.den p).1 * ((((v.val + w.val) % p : Nat) : Int))) % (p : Int) =
      (ar.num * (extGcd ar.den p).1 * (v.val : Int) + ar.num * (extGcd ar.den p).1 * (w.val : Int)) % (p : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    congr 1; grind
  have hR : (((((ar.num * (extGcd ar.den p).1 * (v.val : Int)) % (p : Int)).toNat +
      ((ar.num * (extGcd ar.den p).1 * (w.val : Int)) % (p : Int)).toNat) % p : Nat) : Int) =
      (ar.num * (extGcd ar.den p).1 * (v.val : Int) + ar.num * (extGcd ar.den p).1 * (w.val : Int)) % (p : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, int_emod_toNat_cast _ hpos, int_emod_toNat_cast _ hpos,
        Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  have hEq := int_emod_toNat_cast (ar.num * (extGcd ar.den p).1 * ((((v.val + w.val) % p : Nat) : Int))) hpos
  change ((ar.num * (extGcd ar.den p).1 * ((((v.val + w.val) % p : Nat) : Int))) % (p : Int)).toNat =
      (((ar.num * (extGcd ar.den p).1 * (v.val : Int)) % (p : Int)).toNat +
      ((ar.num * (extGcd ar.den p).1 * (w.val : Int)) % (p : Int)).toNat) % p
  omega

private def rInfRing (p : Nat) (hp : 2 ≤ p) : CommRingData (Zp p × (Nat → Fin p)) where
  zero := (zpZero p, fun _ => ⟨0, by omega⟩)
  one := (zpOne p, fun _ => ⟨0, by omega⟩)
  add := fun a b => (zpAdd p a.1 b.1, fun n => finAdd hp (a.2 n) (b.2 n))
  neg := fun a => (zpNeg p a.1, fun n => finNeg hp (a.2 n))
  mul := fun a b => (zpMul p a.1 b.1, fun n => finAdd hp (zpActFin p hp a.1 (b.2 n)) (zpActFin p hp b.1 (a.2 n)))
  add_assoc := fun a b c => by
    apply Prod.ext ((zpRing p).add_assoc a.1 b.1 c.1)
    funext n; apply Fin.ext
    simp only [finAdd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := fun a b => by
    apply Prod.ext ((zpRing p).add_comm a.1 b.1)
    funext n; apply Fin.ext
    simp only [finAdd, Nat.add_comm]
  zero_add := fun a => by
    apply Prod.ext ((zpRing p).zero_add a.1)
    funext n; apply Fin.ext
    simp only [finAdd, Nat.zero_add]
    exact Nat.mod_eq_of_lt (a.2 n).isLt
  add_left_neg := fun a => by
    apply Prod.ext ((zpRing p).add_left_neg a.1)
    funext n; apply Fin.ext
    simp only [finNeg, finAdd, Nat.mod_add_mod]
    have hsum : p - (a.2 n).val + (a.2 n).val = p := Nat.sub_add_cancel (Nat.le_of_lt (a.2 n).isLt)
    rw [hsum, Nat.mod_self]
  mul_assoc := fun a b c => by
    apply Prod.ext ((zpRing p).mul_assoc a.1 b.1 c.1)
    funext n
    dsimp only
    rw [zpActFin_add_right, zpActFin_add_right, ← zpActFin_mul, ← zpActFin_mul,
        ← zpActFin_mul, ← zpActFin_mul]
    have hca : zpMul p c.1 a.1 = zpMul p a.1 c.1 := (zpRing p).mul_comm c.1 a.1
    have hcb : zpMul p c.1 b.1 = zpMul p b.1 c.1 := (zpRing p).mul_comm c.1 b.1
    rw [hca, hcb]
    apply Fin.ext
    simp only [finAdd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  mul_comm := fun a b => by
    apply Prod.ext ((zpRing p).mul_comm a.1 b.1)
    funext n; apply Fin.ext
    simp only [finAdd, Nat.add_comm]
  one_mul := fun a => by
    apply Prod.ext ((zpRing p).one_mul a.1)
    funext n
    dsimp only
    rw [zpActFin_one, zpActFin_zero_right]
    apply Fin.ext
    simp only [finAdd, Nat.add_zero]
    exact Nat.mod_eq_of_lt (a.2 n).isLt
  left_distrib := fun a b c => by
    apply Prod.ext ((zpRing p).left_distrib a.1 b.1 c.1)
    funext n
    dsimp only
    rw [zpActFin_add_right, zpActFin_add_left]
    apply Fin.ext
    simp only [finAdd, Nat.mod_add_mod, Nat.add_mod_mod]
    congr 1; omega

private def augInf (p : Nat) (hp : 2 ≤ p) : RingHomData (rInfRing p hp) (zpRing p) where
  toFun := Prod.fst
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

private theorem natMul_rInf_snd (p : Nat) (hp : 2 ≤ p) (k : Nat) (x : Zp p × (Nat → Fin p)) (n : Nat) :
    ((natMul (rInfRing p hp) k x).2 n).val = (k * (x.2 n).val) % p := by
  induction k with
  | zero => simp only [natMul, rInfRing, Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
    change (((natMul (rInfRing p hp) k x).2 n).val + (x.2 n).val) % p = ((k + 1) * (x.2 n).val) % p
    rw [ih, Nat.succ_mul, Nat.mod_add_mod]

private theorem natMul_rInf_fst_zero (p : Nat) (hp : 2 ≤ p) (f : Nat → Fin p) :
    ∀ k : Nat, (natMul (rInfRing p hp) k (zpZero p, f)).1 = zpZero p
  | 0 => rfl
  | k + 1 => by
      change zpAdd p (natMul (rInfRing p hp) k (zpZero p, f)).1 (zpZero p) = zpZero p
      rw [natMul_rInf_fst_zero p hp f k]
      exact (zpRing p).zero_add (zpZero p)

private theorem rInf_is_ext (p : Nat) (hp : 2 ≤ p) :
    IsPLocalTorsionExtension p (rInfRing p hp) (zpRing p) (augInf p hp) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q; exact ⟨(q, fun _ => ⟨0, by omega⟩), rfl⟩
  · let e0 : Zp p × (Nat → Fin p) :=
      (zpZero p, fun k => if k = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    refine ⟨e0, ?_, rfl⟩
    intro h
    have h0 : (e0.2 0).val = 0 := congrArg (fun x : Zp p × (Nat → Fin p) => (x.2 0).val) h
    have h1 : (e0.2 0).val = 1 := by dsimp only [e0]; rw [if_pos rfl]
    omega
  · intro x y hx hy
    have hx' : x.1 = zpZero p := hx
    have hy' : y.1 = zpZero p := hy
    apply Prod.ext
    · change zpMul p x.1 y.1 = zpZero p
      rw [hx', hy']
      exact zero_mul (zpRing p) (zpZero p)
    · funext n
      change finAdd hp (zpActFin p hp x.1 (y.2 n)) (zpActFin p hp y.1 (x.2 n)) = ⟨0, by omega⟩
      rw [hx', hy', zpActFin_zero_left, zpActFin_zero_left]
      apply Fin.ext
      simp only [finAdd, Nat.zero_add, Nat.zero_mod]
  · intro x hx
    rcases x with ⟨a, f⟩
    have ha : a = zpZero p := hx
    subst ha
    refine ⟨1, ?_⟩
    rw [Nat.pow_one]
    apply Prod.ext (natMul_rInf_fst_zero p hp f p)
    funext n; apply Fin.ext
    rw [natMul_rInf_snd, Nat.mul_mod_right]
    rfl

private def coordIdeal (p : Nat) (hp : 2 ≤ p) (idx : Nat) : IdealData (rInfRing p hp) where
  mem x := x.1 = zpZero p ∧ ∀ k : Nat, k ≠ idx → (x.2 k).val = 0
  zero_mem := ⟨rfl, fun _ _ => rfl⟩
  add_mem := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
    ⟨by change zpAdd p _ _ = zpZero p; rw [ha1, hb1]; exact (zpRing p).zero_add (zpZero p),
     fun k hk => by
       change ((_ : Fin p).val + (_ : Fin p).val) % p = 0
       rw [ha2 k hk, hb2 k hk, Nat.zero_add, Nat.zero_mod]⟩
  neg_mem := fun ⟨ha1, ha2⟩ =>
    ⟨by change zpNeg p _ = zpZero p; rw [ha1]; exact neg_zero (zpRing p),
     fun k hk => by
       change (p - (_ : Fin p).val) % p = 0
       rw [ha2 k hk, Nat.sub_zero, Nat.mod_self]⟩
  mul_mem := fun r _ ⟨ha1, ha2⟩ =>
    ⟨by change zpMul p r.1 _ = zpZero p; rw [ha1]; exact mul_zero (zpRing p) r.1,
     fun k hk => by
       change (finAdd hp (zpActFin p hp r.1 _) (zpActFin p hp _ (r.2 k))).val = 0
       have h0 : (⟨0, by omega⟩ : Fin p) = _ := Fin.ext (ha2 k hk).symm
       rw [← h0, ha1, zpActFin_zero_right, zpActFin_zero_left]
       simp only [finAdd, Nat.zero_add, Nat.zero_mod]⟩

private theorem finSum_rInf_coord_zero (p : Nat) (hp : 2 ≤ p) (idx : Nat) :
    ∀ {k : Nat} (f : Fin k → Zp p × (Nat → Fin p)),
      (∀ j : Fin k, ((f j).2 idx).val = 0) →
      ((finSum (rInfRing p hp) f).2 idx).val = 0
  | 0, _, _ => rfl
  | _ + 1, f, h => by
      change (((finSum (rInfRing p hp) (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).2 idx).val +
        ((f ⟨_, Nat.lt_succ_self _⟩).2 idx).val) % p = 0
      rw [finSum_rInf_coord_zero p hp idx _ (fun j => h _), h, Nat.zero_add, Nat.zero_mod]

private theorem finSum_rInf_coord_single (p : Nat) (hp : 2 ≤ p) (idx : Nat) :
    ∀ {k : Nat} (i : Fin k) (f : Fin k → Zp p × (Nat → Fin p)),
      (∀ j : Fin k, j ≠ i → ((f j).2 idx).val = 0) →
      ((finSum (rInfRing p hp) f).2 idx).val = ((f i).2 idx).val
  | 0, i, _, _ => Fin.elim0 i
  | n + 1, i, f, h => by
      change (((finSum (rInfRing p hp) (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).2 idx).val +
        ((f ⟨n, Nat.lt_succ_self n⟩).2 idx).val) % p = ((f i).2 idx).val
      by_cases hi : i.val = n
      · have hlast : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        subst hlast
        rw [finSum_rInf_coord_zero p hp idx _ (fun j => h _ (by
          intro heq
          have hv : j.val = n := congrArg Fin.val heq
          exact Nat.ne_of_lt j.isLt hv)), Nat.zero_add]
        exact Nat.mod_eq_of_lt ((f ⟨n, Nat.lt_succ_self n⟩).2 idx).isLt
      · have hilt : i.val < n := by omega
        have hlast0 : ((f ⟨n, Nat.lt_succ_self n⟩).2 idx).val = 0 :=
          h _ (by intro heq; exact hi (congrArg Fin.val heq).symm)
        rw [hlast0, Nat.add_zero]
        have ih := finSum_rInf_coord_single p hp idx ⟨i.val, hilt⟩
          (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          (fun j hj => h _ (by intro heq; apply hj; have hv : j.val = i.val := congrArg Fin.val heq; exact Fin.ext hv))
        rw [ih]
        exact Nat.mod_eq_of_lt ((f i).2 idx).isLt

private theorem rInf_infinite_goldie (p : Nat) (hp : 2 ≤ p) :
    HasInfiniteGoldieDim (rInfRing p hp) := by
  intro n
  refine ⟨fun i => coordIdeal p hp i.val, ?_, ?_⟩
  · intro i
    let e : Zp p × (Nat → Fin p) :=
      (zpZero p, fun k => if k = i.val then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    refine ⟨e, ⟨rfl, fun k hk => by dsimp only [e]; rw [if_neg hk]⟩, ?_⟩
    intro h0
    have hcoord : (e.2 i.val).val = 0 :=
      congrArg (fun x : Zp p × (Nat → Fin p) => (x.2 i.val).val) h0
    have he1 : (e.2 i.val).val = 1 := by dsimp only [e]; rw [if_pos rfl]
    omega
  · intro f hmem hsum i
    have hcoord0 : ((finSum (rInfRing p hp) f).2 i.val).val = 0 :=
      congrArg (fun x : Zp p × (Nat → Fin p) => (x.2 i.val).val) hsum
    have hsingle := finSum_rInf_coord_single p hp i.val i f (fun j hji =>
      (hmem j).2 i.val (fun h => hji (Fin.ext h.symm)))
    rw [hsingle] at hcoord0
    apply Prod.ext (hmem i).1
    funext k; apply Fin.ext
    by_cases hk : k = i.val
    · subst hk; exact hcoord0
    · exact (hmem i).2 k hk

/-! ## 6. Assembly of the Main Theorem -/

private theorem main_proved :
    (∀ {α : Type} (R : CommRingData α) (m n : Nat), m ≤ n →
      HasGoldieDimAtLeast R n → HasGoldieDimAtLeast R m) ∧
    (∀ {α : Type} (R : CommRingData α), R.one ≠ R.zero →
      (IsUniformRing R ↔
        ∀ I J : IdealData R, NonzeroIdeal R I → NonzeroIdeal R J →
          ∃ z : α, I.mem z ∧ J.mem z ∧ z ≠ R.zero) ∧
      (IsUniformRing R ↔
        ∀ a b : α, a ≠ R.zero → b ≠ R.zero →
          ∃ r s : α, R.mul r a = R.mul s b ∧ R.mul r a ≠ R.zero)) ∧
    (∀ {α : Type} (R : CommRingData α) (k : Nat) (m : Fin k → Nat),
      (∀ i : Fin k, 2 ≤ m i) →
      (∀ i j : Fin k, i ≠ j → Nat.gcd (m i) (m j) = 1) →
      (∀ i : Fin k, ∃ x : α, x ≠ R.zero ∧ natMul R (m i) x = R.zero) →
      HasGoldieDimAtLeast R k) ∧
    (∃ S : CommRingData SIntNorm,
      S.add = sIntAdd ∧ S.neg = sIntNeg ∧ S.mul = sIntMul ∧
      HasInfiniteGoldieDim S) ∧
    (∀ {α β : Type} (p e : Nat) (R : CommRingData α) (A : CommRingData β)
      (φ : RingHomData R A),
      2 ≤ p →
      A.one ≠ A.zero →
      (∀ a : β, natMul A p a = A.zero → a = A.zero) →
      (∃ x : α, x ≠ R.zero ∧ φ.toFun x = A.zero) →
      (∀ x : α, φ.toFun x = A.zero → natMul R (p ^ e) x = R.zero) →
      HasGoldieDimAtLeast R 2) ∧
    (∀ (p : Nat) (hp : IsPrimeNat p),
      ∃ (ZpRing : CommRingData (Zp p))
        (R1 : CommRingData (Zp p × Prufer p hp.1))
        (RInf : CommRingData (Zp p × (Nat → Fin p)))
        (aug1 : RingHomData R1 ZpRing)
        (augInf : RingHomData RInf ZpRing),
        ZpRing.one ≠ ZpRing.zero ∧
        (∀ a : Zp p, natMul ZpRing p a = ZpRing.zero → a = ZpRing.zero) ∧
        IsPLocalTorsionExtension p R1 ZpRing aug1 ∧
        IsUniformRing R1 ∧
        IsPLocalTorsionExtension p RInf ZpRing augInf ∧
        HasInfiniteGoldieDim RInf) := by
  refine ⟨fun R m n hmn h => part1_mono R m n hmn h,
    fun R hne => part1_uniform R hne,
    fun R k m hm hcop hnz => part2_coprime R k m hm hcop hnz,
    part2_sInt,
    fun p e R A φ hp hA1 htf hker_nz hker_kill =>
      part3_bounded_exp p e R A φ hp hA1 htf hker_nz hker_kill,
    ?_⟩
  intro p hp
  exact ⟨zpRing p, r1Ring p hp.1, rInfRing p hp.1, aug1 p hp.1, augInf p hp.1,
    zpRing_one_ne_zero p, zpRing_p_torsion_free p hp.1,
    r1_is_ext p hp.1, r1_is_uniform p hp,
    rInf_is_ext p hp.1, rInf_infinite_goldie p hp.1⟩

end OMA.P_mo_459519

theorem OMA.solution : type_of% @OMA.S_mo_459519.main :=
  OMA.P_mo_459519.main_proved
