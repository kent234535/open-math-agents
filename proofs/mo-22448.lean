import OMAStatements.S_mo_22448

namespace OMA.P_mo_22448

open OMA.S_mo_22448

/-! ### Part 1: Universal degree relation from the projection formula -/

private theorem pull_ringPow {m : Nat} {X Y : ProjIntersectionRing m}
    (F : FiniteProjMorphism X Y) (y : Y.A) :
    ∀ k : Nat, F.pull (ringPow Y y k) = ringPow X (F.pull y) k
  | 0 => F.pull_one
  | k + 1 => by
    dsimp [ringPow]
    rw [F.pull_mul, pull_ringPow F y k]

private theorem ringPow_natSmul_succ {m : Nat} (R : ProjIntersectionRing m)
    (n : Nat) (x : R.A) :
    ∀ k : Nat,
      ringPow R (R.natSmul n x) (k + 1) =
        R.natSmul (natPow n (k + 1)) (ringPow R x (k + 1))
  | 0 => by
    dsimp [ringPow, natPow]
    rw [Nat.mul_one, R.natSmul_mul]
  | k + 1 => by
    change R.mul (R.natSmul n x) (ringPow R (R.natSmul n x) (k + 1)) =
      R.natSmul (n * natPow n (k + 1)) (R.mul x (ringPow R x (k + 1)))
    rw [ringPow_natSmul_succ R n x k, R.natSmul_mul, R.mul_natSmul, R.natSmul_natSmul]

private theorem degInt_ringPow_natSmul {m : Nat} (R : ProjIntersectionRing m)
    (n : Nat) (x : R.A) :
    ∀ k : Nat,
      R.degInt (ringPow R (R.natSmul n x) k) =
        ((natPow n k : Nat) : Int) * R.degInt (ringPow R x k)
  | 0 => by
    dsimp [ringPow, natPow]
    rw [Int.one_mul]
  | k + 1 => by
    rw [ringPow_natSmul_succ R n x k, R.degInt_natSmul]

private theorem universal_degree_formula (m : Nat)
    (X Y : ProjIntersectionRing m) (F : FiniteProjMorphism X Y) :
    (F.mapDeg : Int) * projDeg Y = ((natPow F.polyDeg m : Nat) : Int) * projDeg X := by
  unfold projDeg
  have h1 : Y.degInt (F.push (X.mul X.one (F.pull (ringPow Y Y.H m)))) =
      (F.mapDeg : Int) * Y.degInt (ringPow Y Y.H m) := by
    rw [F.proj_formula, F.push_one, Y.natSmul_mul, Y.one_mul, Y.degInt_natSmul]
  have h2 : Y.degInt (F.push (X.mul X.one (F.pull (ringPow Y Y.H m)))) =
      ((natPow F.polyDeg m : Nat) : Int) * X.degInt (ringPow X X.H m) := by
    rw [F.degInt_push, X.one_mul, pull_ringPow, F.pull_H, degInt_ringPow_natSmul]
  rw [← h1, h2]

/-! ### Part 2: Finite self-maps of `P^m` and closed embeddings -/

private theorem natPow_ge_two_gt :
    ∀ (m d : Nat), 2 ≤ m → 2 ≤ d → d < natPow d m
  | 0, _, hm, _ => by omega
  | 1, _, hm, _ => by omega
  | 2, d, _, hd => by
    dsimp [natPow]
    rw [Nat.mul_one]
    have hmul : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
    omega
  | m + 3, d, _, hd => by
    have ih : d < natPow d (m + 2) := natPow_ge_two_gt (m + 2) d (by omega) hd
    change d < d * natPow d (m + 2)
    have h1 : 1 * natPow d (m + 2) ≤ d * natPow d (m + 2) :=
      Nat.mul_le_mul_right (natPow d (m + 2)) (by omega)
    rw [Nat.one_mul] at h1
    omega

private theorem self_map_degree (m : Nat)
    (X Y : ProjIntersectionRing m) (F : FiniteProjMorphism X Y)
    (hX : projDeg X = 1) (hY : projDeg Y = 1) :
    F.mapDeg = natPow F.polyDeg m ∧
    (2 ≤ m → 2 ≤ F.polyDeg → F.polyDeg < F.mapDeg) := by
  have h := universal_degree_formula m X Y F
  rw [hX, hY, Int.mul_one, Int.mul_one] at h
  have heq : F.mapDeg = natPow F.polyDeg m := Int.ofNat.inj h
  refine ⟨heq, fun hm hd => ?_⟩
  rw [heq]
  exact natPow_ge_two_gt m F.polyDeg hm hd

private theorem closed_embedding_degree (m : Nat)
    (X Y : ProjIntersectionRing m) (F : FiniteProjMorphism X Y)
    (hF : F.mapDeg = 1) :
    projDeg Y = ((natPow F.polyDeg m : Nat) : Int) * projDeg X := by
  have h := universal_degree_formula m X Y F
  rw [hF] at h
  have h1 : ((1 : Nat) : Int) * projDeg Y = projDeg Y := Int.one_mul _
  rw [h1] at h
  exact h

/-! ### Part 3: Exact cohomology ring of `P^a × P^b` and Segre degree `C(a + b, a)` -/

private theorem binom_gt_zero : ∀ (k i : Nat), k < i → binom k i = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | k + 1, 0, h => by omega
  | k + 1, i + 1, h => by
    dsimp [binom]
    rw [binom_gt_zero k i (by omega), binom_gt_zero k (i + 1) (by omega)]

private theorem binom_pascal (k n : Nat) (hn : n ≠ 0) :
    binom (k + 1) n = binom k (n - 1) + binom k n := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ p => rfl

private theorem segrePow_coeff (a b : Nat) :
    ∀ (k : Nat) (i : Fin (a + 1)) (j : Fin (b + 1)),
      segrePow a b k i j = if i.val + j.val = k then (binom k i.val : Int) else 0
  | 0, i, j => by
    dsimp [segrePow, prodOne]
    refine Decidable.byCases (p := i.val = 0 ∧ j.val = 0) (fun h => ?_) (fun h => ?_)
    · rw [if_pos h]
      have hsum : i.val + j.val = 0 := by omega
      rw [if_pos hsum, h.1]
      rfl
    · rw [if_neg h]
      have hsum : ¬ (i.val + j.val = 0) := by omega
      rw [if_neg hsum]
  | k + 1, i, j => by
    dsimp [segrePow, prodAdd, mulH1, mulH2]
    refine Decidable.byCases (p := i.val = 0) (fun hi => ?_) (fun hi => ?_)
    · rw [if_pos hi, Int.zero_add]
      refine Decidable.byCases (p := j.val = 0) (fun hj => ?_) (fun hj => ?_)
      · rw [if_pos hj]
        have hne : ¬ (i.val + j.val = k + 1) := by omega
        rw [if_neg hne]
      · rw [if_neg hj, segrePow_coeff a b k i ⟨j.val - 1, by omega⟩]
        refine Decidable.byCases (p := i.val + (j.val - 1) = k) (fun hs => ?_) (fun hs => ?_)
        · rw [if_pos hs]
          have hs' : i.val + j.val = k + 1 := by omega
          rw [if_pos hs', hi]
          cases k <;> rfl
        · rw [if_neg hs]
          have hs' : ¬ (i.val + j.val = k + 1) := by omega
          rw [if_neg hs']
    · rw [if_neg hi, segrePow_coeff a b k ⟨i.val - 1, by omega⟩ j]
      refine Decidable.byCases (p := j.val = 0) (fun hj => ?_) (fun hj => ?_)
      · rw [if_pos hj, Int.add_zero]
        refine Decidable.byCases (p := (i.val - 1) + j.val = k) (fun hs => ?_) (fun hs => ?_)
        · rw [if_pos hs]
          have hs' : i.val + j.val = k + 1 := by omega
          rw [if_pos hs']
          have hi_eq : i.val = k + 1 := by omega
          change (binom k (i.val - 1) : Int) = (binom (k + 1) i.val : Int)
          rw [hi_eq]
          dsimp [binom]
          rw [binom_gt_zero k (k + 1) (by omega)]
          omega
        · rw [if_neg hs]
          have hs' : ¬ (i.val + j.val = k + 1) := by omega
          rw [if_neg hs']
      · rw [if_neg hj, segrePow_coeff a b k i ⟨j.val - 1, by omega⟩]
        refine Decidable.byCases (p := i.val + j.val = k + 1) (fun hs => ?_) (fun hs => ?_)
        · have hs1 : (i.val - 1) + j.val = k := by omega
          have hs2 : i.val + (j.val - 1) = k := by omega
          rw [if_pos hs1, if_pos hs2, if_pos hs, binom_pascal k i.val hi]
          change (binom k (i.val - 1) : Int) + (binom k i.val : Int) =
            ((binom k (i.val - 1) + binom k i.val : Nat) : Int)
          omega
        · have hs1 : ¬ ((i.val - 1) + j.val = k) := by omega
          have hs2 : ¬ (i.val + (j.val - 1) = k) := by omega
          rw [if_neg hs1, if_neg hs2, if_neg hs, Int.add_zero]

private theorem segre_degree (a b : Nat) :
    prodDegInt (segrePow a b (a + b)) = (binom (a + b) a : Int) := by
  unfold prodDegInt
  rw [segrePow_coeff a b (a + b) ⟨a, Nat.lt_succ_self a⟩ ⟨b, Nat.lt_succ_self b⟩]
  rw [if_pos rfl]

/-! ### Part 4: Blowup base-locus drop and quadratic Cremona involution -/

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    exact Int.natCast_nonneg _

private theorem sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 1 ≤ x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx rfl)
    | succ k =>
      change ((1 : Nat) : Int) ≤ (((k + 1) * (k + 1) : Nat) : Int)
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      exact Int.ofNat_le.mpr (Nat.mul_le_mul hk hk)
  | negSucc n =>
    change ((1 : Nat) : Int) ≤ (((n + 1) * (n + 1) : Nat) : Int)
    have hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    exact Int.ofNat_le.mpr (Nat.mul_le_mul hn hn)

private theorem sumInt_nonneg :
    ∀ (k : Nat) (f : Fin k → Int), (∀ i, 0 ≤ f i) → 0 ≤ sumInt k f
  | 0, _, _ => Int.le_refl 0
  | k + 1, f, hf => by
    dsimp [sumInt]
    have h0 := hf 0
    have ht := sumInt_nonneg k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    omega

private theorem sumInt_pos_of_exists :
    ∀ (k : Nat) (f : Fin k → Int),
      (∀ i, 0 ≤ f i) → (∃ i : Fin k, 1 ≤ f i) → 1 ≤ sumInt k f
  | 0, _, _, ⟨i, _⟩ => Fin.elim0 i
  | k + 1, f, hf, ⟨⟨0, _⟩, hi⟩ => by
    dsimp [sumInt]
    have h0 : 1 ≤ f 0 := hi
    have ht := sumInt_nonneg k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    omega
  | k + 1, f, hf, ⟨⟨i + 1, hlt⟩, hi⟩ => by
    dsimp [sumInt]
    have h0 := hf 0
    have ht := sumInt_pos_of_exists k (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j => hf ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      ⟨⟨i, Nat.lt_of_succ_lt_succ hlt⟩, hi⟩
    omega

private theorem blowup_base_locus_drop (k : Nat) (d : Int) (m : Fin k → Int) :
    blowupPair k d d m m ≤ d * d ∧
    ((∃ i : Fin k, m i ≠ 0) → blowupPair k d d m m < d * d) := by
  unfold blowupPair
  have hnn : 0 ≤ sumInt k (fun i => m i * m i) :=
    sumInt_nonneg k (fun i => m i * m i) (fun i => sq_nonneg (m i))
  refine ⟨by omega, fun ⟨i, hi⟩ => ?_⟩
  have hpos : 1 ≤ sumInt k (fun j => m j * m j) :=
    sumInt_pos_of_exists k (fun j => m j * m j)
      (fun j => sq_nonneg (m j))
      ⟨i, sq_pos_of_ne_zero hi⟩
  omega

private theorem cremona_involution :
    (∀ x y z : Int,
      let p := cremonaMap x y z
      let q := cremonaMap p.1 p.2.1 p.2.2
      let s := x * y * z
      q.1 = s * x ∧ q.2.1 = s * y ∧ q.2.2 = s * z) ∧
    blowupPair 3 2 2 (fun _ => 1) (fun _ => 1) = 1 := by
  refine ⟨fun x y z => ?_, rfl⟩
  dsimp [cremonaMap]
  exact ⟨by ac_rfl, by ac_rfl, by ac_rfl⟩

end OMA.P_mo_22448

open OMA.S_mo_22448 OMA.P_mo_22448 in
theorem OMA.solution : type_of% @OMA.S_mo_22448.main :=
  ⟨universal_degree_formula,
   self_map_degree,
   closed_embedding_degree,
   segrePow_coeff,
   segre_degree,
   ⟨rfl, rfl⟩,
   blowup_base_locus_drop,
   cremona_involution⟩
