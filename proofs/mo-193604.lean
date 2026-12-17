import OMAStatements.S_mo_193604

open OMA.S_mo_193604

private lemma sumFin_congr {m : Nat} {f g : Fin m → Int}
    (h : ∀ i : Fin m, f i = g i) : sumFin m f = sumFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFin
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private lemma sumFin_add {m : Nat} (f g : Fin m → Int) :
    sumFin m (fun i => f i + g i) = sumFin m f + sumFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFin
    dsimp only
    rw [ih]
    omega

private lemma sumFin_const (m : Nat) (c : Int) :
    sumFin m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero =>
    unfold sumFin
    simp only [Int.ofNat_zero, Int.zero_mul]
  | succ m ih =>
    unfold sumFin
    dsimp only
    rw [ih, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

private lemma sumFin_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    sumFin m (fun i => c * f i) = c * sumFin m f := by
  induction m with
  | zero =>
    unfold sumFin
    rw [Int.mul_zero]
  | succ m ih =>
    unfold sumFin
    rw [ih, Int.mul_add]

private lemma sumFin_single_zero {m : Nat} (hm : 0 < m) (c : Int) :
    sumFin m (fun i => if i.val = 0 then c else 0) = c := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold sumFin
    cases m with
    | zero =>
      unfold sumFin
      simp only [Fin.val_last, ↓reduceIte, Int.zero_add]
    | succ m' =>
      have hlast : (Fin.last (m' + 1)).val ≠ 0 := by
        simp only [Fin.val_last]
        omega
      simp only [Fin.val_castSucc, hlast, ↓reduceIte, Int.add_zero]
      exact ih (Nat.zero_lt_succ m')

private lemma sumFin_ge {m : Nat} {f g : Fin m → Int}
    (h : ∀ i : Fin m, f i ≤ g i) : sumFin m f ≤ sumFin m g := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    unfold sumFin
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

private lemma sumFin_mod2_congr {m : Nat} {f g : Fin m → Int}
    (h : ∀ i : Fin m, f i % 2 = g i % 2) : sumFin m f % 2 = sumFin m g % 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFin
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

private lemma sumFin_succ (m : Nat) (f : Fin (m + 1) → Int) :
    sumFin (m + 1) f = sumFin m (fun i => f i.castSucc) + f (Fin.last m) := rfl

private lemma sumFin_even_of_weight {n : Nat} {v : Fin (2 * n) → Int}
    (hv : InWeightLattice n v) : sumFin (2 * n) v % 2 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsum : ∀ (k : Nat) (w : Fin (k + 2) → Int),
        (∀ i j : Fin (k + 2), w i % 2 = w j % 2) →
        sumFin (k + 2) w % 2 = sumFin k (fun i => w ⟨i.val, by omega⟩) % 2 := by
      intro k w hw
      rw [sumFin_succ (k + 1) w, sumFin_succ k (fun i => w i.castSucc)]
      have hpar := hw ⟨k, by omega⟩ (Fin.last (k + 1))
      have heq1 : (Fin.last k).castSucc = (⟨k, by omega⟩ : Fin (k + 2)) := Fin.ext rfl
      rw [heq1]
      have hpre : sumFin k (fun i => w i.castSucc.castSucc) =
          sumFin k (fun i => w ⟨i.val, by omega⟩) :=
        sumFin_congr (fun _ => rfl)
      rw [hpre]
      omega
    have hmain : sumFin (2 * (n + 1)) v % 2 =
        sumFin (2 * n) (fun i => v ⟨i.val, by omega⟩) % 2 :=
      hsum (2 * n) v hv
    rw [hmain]
    apply ih
    intro i j
    exact hv ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

private lemma sumFin_outerFlip {n : Nat} (hn : 1 ≤ n) (v : Fin (2 * n) → Int) :
    sumFin (2 * n) (outerFlip v) = sumFin (2 * n) v - 2 * v ⟨2 * n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ n' =>
    have h2 : 2 * (n' + 1) = (2 * n' + 1) + 1 := by omega
    change sumFin ((2 * n' + 1) + 1) (outerFlip v) =
      sumFin ((2 * n' + 1) + 1) v - 2 * v ⟨2 * (n' + 1) - 1, by omega⟩
    unfold sumFin
    have hpre : sumFin (2 * n' + 1) (fun i => outerFlip v i.castSucc) =
        sumFin (2 * n' + 1) (fun i => v i.castSucc) := by
      apply sumFin_congr
      intro i
      unfold outerFlip
      have hne : i.castSucc.val + 1 ≠ 2 * (n' + 1) := by
        simp only [Fin.val_castSucc]
        have := i.isLt
        omega
      simp only [hne, ↓reduceIte]
    have hlast : outerFlip v (Fin.last (2 * n' + 1)) = -v (Fin.last (2 * n' + 1)) := by
      unfold outerFlip
      have heq : (Fin.last (2 * n' + 1)).val + 1 = 2 * (n' + 1) := by
        simp only [Fin.val_last]
        omega
      simp only [heq, ↓reduceIte]
    have hfin : (Fin.last (2 * n' + 1) : Fin (2 * (n' + 1))) = ⟨2 * (n' + 1) - 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hpre, hlast, hfin]
    omega

private lemma part1 (n : Nat) (hn : 1 ≤ n) :
    (∀ v w, InWeightLattice n v → InWeightLattice n w →
      InWeightLattice n (vecAdd v w) ∧
      centerMap hn (vecAdd v w) = z2Add (centerMap hn v) (centerMap hn w)) ∧
    (∀ v, InWeightLattice n v → (centerMap hn v = (false, false) ↔ InRootLattice n v)) ∧
    (∀ c : Bool × Bool, ∃ v, InWeightLattice n v ∧ centerMap hn v = c) ∧
    (∀ S : Bool × Bool → Prop,
      S (false, false) → (∀ a b, S a → S b → S (z2Add a b)) →
      (∀ x, S x ↔ x = (false, false)) ∨
      (∀ x, S x ↔ x.1 = false) ∨
      (∀ x, S x ↔ x.2 = false) ∨
      (∀ x, S x ↔ x.1 = x.2) ∨
      (∀ x, S x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w hv hw
    refine ⟨?_, ?_⟩
    · intro i j
      unfold vecAdd
      have hi := hv i j
      have hj := hw i j
      omega
    · unfold centerMap z2Add phi1 phi2 vecAdd
      apply Prod.ext
      · cases h1 : decide (v ⟨0, by omega⟩ % 2 ≠ 0) <;>
        cases h2 : decide (w ⟨0, by omega⟩ % 2 ≠ 0)
        all_goals
          simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1 h2
          first
          | (apply decide_eq_false; omega)
          | (apply decide_eq_true; omega)
      · rw [sumFin_add]
        have hev1 := sumFin_even_of_weight hv
        have hev2 := sumFin_even_of_weight hw
        cases h1 : decide (sumFin (2 * n) v % 4 ≠ 0) <;>
        cases h2 : decide (sumFin (2 * n) w % 4 ≠ 0)
        all_goals
          simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1 h2
          first
          | (apply decide_eq_false; omega)
          | (apply decide_eq_true; omega)
  · intro v hv
    unfold centerMap phi1 phi2 InRootLattice
    constructor
    · intro hEq
      have h1 : decide (v ⟨0, by omega⟩ % 2 ≠ 0) = false := congrArg Prod.fst hEq
      have h2 : decide (sumFin (2 * n) v % 4 ≠ 0) = false := congrArg Prod.snd hEq
      simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1 h2
      exact ⟨fun i => (hv i ⟨0, by omega⟩).trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      apply Prod.ext
      · apply decide_eq_false
        intro hne
        exact hne (h1 ⟨0, by omega⟩)
      · apply decide_eq_false
        intro hne
        exact hne h2
  · intro c
    rcases c with ⟨b1, b2⟩
    cases b1 with
    | false =>
      cases b2 with
      | false =>
        refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
        unfold centerMap phi1 phi2
        rw [sumFin_const, Int.mul_zero]
        rfl
      | true =>
        refine ⟨fun i => if i.val = 0 then 2 else 0, ?_, ?_⟩
        · intro i j
          dsimp only
          split <;> split <;> rfl
        · unfold centerMap phi1 phi2
          rw [sumFin_single_zero (by omega) 2]
          simp only [↓reduceIte]
          rfl
    | true =>
      let u1 : Fin (2 * n) → Int := fun _ => 1
      let u2 : Fin (2 * n) → Int := outerFlip u1
      have hu1 : InWeightLattice n u1 := fun _ _ => rfl
      have hu2 : InWeightLattice n u2 := by
        intro i j
        unfold u2 outerFlip u1
        split <;> split <;> decide
      have hs1 : sumFin (2 * n) u1 = (2 * n : Nat) := by
        unfold u1
        rw [sumFin_const, Int.mul_one]
      have hs2 : sumFin (2 * n) u2 = (2 * n : Nat) - 2 := by
        unfold u2
        rw [sumFin_outerFlip hn u1, hs1]
        rfl
      have hp1_u1 : phi1 hn u1 = true := rfl
      have hp1_u2 : phi1 hn u2 = true := by
        unfold phi1 u2 outerFlip u1
        have hne : (0 : Nat) + 1 ≠ 2 * n := by omega
        simp only [hne, ↓reduceIte]
        decide
      cases hpar : decide ((2 * n : Int) % 4 = 0) with
      | true =>
        simp only [decide_eq_true_eq] at hpar
        cases b2 with
        | false =>
          refine ⟨u1, hu1, Prod.ext hp1_u1 ?_⟩
          unfold centerMap phi2
          rw [hs1]
          apply decide_eq_false
          omega
        | true =>
          refine ⟨u2, hu2, Prod.ext hp1_u2 ?_⟩
          unfold centerMap phi2
          rw [hs2]
          apply decide_eq_true
          omega
      | false =>
        simp only [decide_eq_false_iff_not] at hpar
        cases b2 with
        | false =>
          refine ⟨u2, hu2, Prod.ext hp1_u2 ?_⟩
          unfold centerMap phi2
          rw [hs2]
          apply decide_eq_false
          omega
        | true =>
          refine ⟨u1, hu1, Prod.ext hp1_u1 ?_⟩
          unfold centerMap phi2
          rw [hs1]
          apply decide_eq_true
          omega
  · intro S h0 hadd
    by_cases hft : S (false, true)
    · by_cases htf : S (true, false)
      · right; right; right; right
        intro x
        rcases x with ⟨a, b⟩
        cases a <;> cases b
        · exact h0
        · exact hft
        · exact htf
        · exact hadd (false, true) (true, false) hft htf
      · by_cases htt : S (true, true)
        · right; right; right; right
          intro x
          rcases x with ⟨a, b⟩
          cases a <;> cases b
          · exact h0
          · exact hft
          · exact hadd (false, true) (true, true) hft htt
          · exact htt
        · right; left
          intro x
          rcases x with ⟨a, b⟩
          cases a <;> cases b
          · exact ⟨fun _ => rfl, fun _ => h0⟩
          · exact ⟨fun _ => rfl, fun _ => hft⟩
          · exact ⟨fun h => False.elim (htf h), fun h => Bool.noConfusion h⟩
          · exact ⟨fun h => False.elim (htt h), fun h => Bool.noConfusion h⟩
    · by_cases htf : S (true, false)
      · by_cases htt : S (true, true)
        · exact False.elim (hft (hadd (true, false) (true, true) htf htt))
        · right; right; left
          intro x
          rcases x with ⟨a, b⟩
          cases a <;> cases b
          · exact ⟨fun _ => rfl, fun _ => h0⟩
          · exact ⟨fun h => False.elim (hft h), fun h => Bool.noConfusion h⟩
          · exact ⟨fun _ => rfl, fun _ => htf⟩
          · exact ⟨fun h => False.elim (htt h), fun h => Bool.noConfusion h⟩
      · by_cases htt : S (true, true)
        · right; right; right; left
          intro x
          rcases x with ⟨a, b⟩
          cases a <;> cases b
          · exact ⟨fun _ => rfl, fun _ => h0⟩
          · exact ⟨fun h => False.elim (hft h), fun h => Bool.noConfusion h⟩
          · exact ⟨fun h => False.elim (htf h), fun h => Bool.noConfusion h⟩
          · exact ⟨fun _ => rfl, fun _ => htt⟩
        · left
          intro x
          rcases x with ⟨a, b⟩
          cases a <;> cases b
          · exact ⟨fun _ => rfl, fun _ => h0⟩
          · exact ⟨fun h => False.elim (hft h), fun h => by cases h⟩
          · exact ⟨fun h => False.elim (htf h), fun h => by cases h⟩
          · exact ⟨fun h => False.elim (htt h), fun h => by cases h⟩

private lemma outerFlip_invol {n : Nat} (v : Fin (2 * n) → Int) :
    outerFlip (outerFlip v) = v := by
  funext i
  unfold outerFlip
  split
  · exact Int.neg_neg (v i)
  · rfl

private lemma outerFlip_weight_fwd {n : Nat} {v : Fin (2 * n) → Int}
    (hv : InWeightLattice n v) : InWeightLattice n (outerFlip v) := by
  intro i j
  unfold outerFlip
  have h := hv i j
  split <;> split <;> omega

private lemma outerFlip_phi1 {n : Nat} (hn : 1 ≤ n) (v : Fin (2 * n) → Int) :
    phi1 hn (outerFlip v) = phi1 hn v := by
  unfold phi1 outerFlip
  have hne : (0 : Nat) + 1 ≠ 2 * n := by omega
  simp only [hne, ↓reduceIte]

private lemma part2 (n : Nat) (hn : 1 ≤ n) :
    (∀ v : Fin (2 * n) → Int, outerFlip (outerFlip v) = v) ∧
    (∀ v w : Fin (2 * n) → Int, dotInt (outerFlip v) (outerFlip w) = dotInt v w) ∧
    (∀ v, InWeightLattice n v ↔ InWeightLattice n (outerFlip v)) ∧
    (∀ v, InRootLattice n v ↔ InRootLattice n (outerFlip v)) ∧
    (∀ v, InSO n hn v ↔ InSO n hn (outerFlip v)) ∧
    (∀ v, InSemiSpinPlus n v ↔ InSemiSpinMinus n hn (outerFlip v)) := by
  refine ⟨outerFlip_invol, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w
    unfold dotInt
    apply sumFin_congr
    intro i
    unfold outerFlip
    split
    · rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    · rfl
  · intro v
    exact ⟨outerFlip_weight_fwd, fun h => by rw [← outerFlip_invol v]; exact outerFlip_weight_fwd h⟩
  · intro v
    have hfwd : ∀ u : Fin (2 * n) → Int, InRootLattice n u → InRootLattice n (outerFlip u) := by
      rintro u ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · intro i
        unfold outerFlip
        have hi := h1 i
        split <;> omega
      · rw [sumFin_outerFlip hn u]
        have hl := h1 ⟨2 * n - 1, by omega⟩
        omega
    exact ⟨hfwd v, fun h => by rw [← outerFlip_invol v]; exact hfwd _ h⟩
  · intro v
    unfold InSO
    rw [outerFlip_phi1 hn v]
    exact ⟨fun ⟨h1, h2⟩ => ⟨outerFlip_weight_fwd h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨by rw [← outerFlip_invol v]; exact outerFlip_weight_fwd h1, h2⟩⟩
  · intro v
    unfold InSemiSpinPlus InSemiSpinMinus
    rw [outerFlip_phi1 hn v]
    constructor
    · rintro ⟨hv, hp2⟩
      refine ⟨outerFlip_weight_fwd hv, ?_⟩
      have hev := sumFin_even_of_weight hv
      have hsum := sumFin_outerFlip hn v
      have hpar := hv ⟨2 * n - 1, by omega⟩ ⟨0, by omega⟩
      unfold phi2 at hp2
      simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at hp2
      unfold phi1 phi2
      rw [hsum]
      cases h1 : decide (v ⟨0, by omega⟩ % 2 ≠ 0) with
      | false =>
        simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
        symm
        apply decide_eq_false
        omega
      | true =>
        simp only [decide_eq_true_eq] at h1
        symm
        apply decide_eq_true
        omega
    · rintro ⟨hv', hEq⟩
      have hv : InWeightLattice n v := by
        rw [← outerFlip_invol v]
        exact outerFlip_weight_fwd hv'
      refine ⟨hv, ?_⟩
      have hev := sumFin_even_of_weight hv
      have hsum := sumFin_outerFlip hn v
      have hpar := hv ⟨2 * n - 1, by omega⟩ ⟨0, by omega⟩
      unfold phi1 phi2 at hEq
      rw [hsum] at hEq
      unfold phi2
      cases h1 : decide (v ⟨0, by omega⟩ % 2 ≠ 0) with
      | false =>
        rw [h1] at hEq
        simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h1
        have h2 : decide ((sumFin (2 * n) v - 2 * v ⟨2 * n - 1, by omega⟩) % 4 ≠ 0) = false := hEq.symm
        simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h2
        apply decide_eq_false
        omega
      | true =>
        rw [h1] at hEq
        simp only [decide_eq_true_eq] at h1
        have h2 : decide ((sumFin (2 * n) v - 2 * v ⟨2 * n - 1, by omega⟩) % 4 ≠ 0) = true := hEq.symm
        simp only [decide_eq_true_eq] at h2
        apply decide_eq_false
        omega

private lemma fin4_all (P : Fin 4 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩)
    (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩) (i : Fin 4) : P i := by
  rcases i with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

private lemma two_mul_two_mul (x y : Int) : (2 * x) * (2 * y) = 4 * (x * y) := by
  have h4 : (2 : Int) * 2 = 4 := rfl
  rw [Int.mul_assoc, Int.mul_left_comm x 2 y, ← Int.mul_assoc, h4]

private lemma sumFin4 (f : Fin 4 → Int) :
    sumFin 4 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  unfold sumFin; unfold sumFin; unfold sumFin; unfold sumFin; unfold sumFin
  rw [Int.zero_add]
  rfl

private lemma triality4_0 (v : Fin 4 → Int) :
    triality4 v ⟨0, by omega⟩ =
      (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩) / 2 := rfl

private lemma triality4_1 (v : Fin 4 → Int) :
    triality4 v ⟨1, by omega⟩ =
      (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ - v ⟨2, by omega⟩ - v ⟨3, by omega⟩) / 2 := rfl

private lemma triality4_2 (v : Fin 4 → Int) :
    triality4 v ⟨2, by omega⟩ =
      (v ⟨0, by omega⟩ - v ⟨1, by omega⟩ + v ⟨2, by omega⟩ - v ⟨3, by omega⟩) / 2 := rfl

private lemma triality4_3 (v : Fin 4 → Int) :
    triality4 v ⟨3, by omega⟩ =
      (v ⟨0, by omega⟩ - v ⟨1, by omega⟩ - v ⟨2, by omega⟩ + v ⟨3, by omega⟩) / 2 := rfl

private lemma triality4_sum {v : Fin 4 → Int} (hv : InWeightLattice 2 v) :
    sumFin 4 (triality4 v) = 2 * v ⟨0, by omega⟩ := by
  have h01 := hv ⟨0, by omega⟩ ⟨1, by omega⟩
  have h02 := hv ⟨0, by omega⟩ ⟨2, by omega⟩
  have h03 := hv ⟨0, by omega⟩ ⟨3, by omega⟩
  have ha0 : 2 * triality4 v ⟨0, by omega⟩ =
      v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ := by
    rw [triality4_0]; omega
  have ha1 : 2 * triality4 v ⟨1, by omega⟩ =
      v ⟨0, by omega⟩ + v ⟨1, by omega⟩ - v ⟨2, by omega⟩ - v ⟨3, by omega⟩ := by
    rw [triality4_1]; omega
  have ha2 : 2 * triality4 v ⟨2, by omega⟩ =
      v ⟨0, by omega⟩ - v ⟨1, by omega⟩ + v ⟨2, by omega⟩ - v ⟨3, by omega⟩ := by
    rw [triality4_2]; omega
  have ha3 : 2 * triality4 v ⟨3, by omega⟩ =
      v ⟨0, by omega⟩ - v ⟨1, by omega⟩ - v ⟨2, by omega⟩ + v ⟨3, by omega⟩ := by
    rw [triality4_3]; omega
  rw [sumFin4]
  omega

private lemma part3 :
    (∀ v, InWeightLattice 2 v → triality4 (triality4 v) = v) ∧
    (∀ v w, InWeightLattice 2 v → InWeightLattice 2 w →
      dotInt (triality4 v) (triality4 w) = dotInt v w) ∧
    (∀ v, InWeightLattice 2 v → InWeightLattice 2 (triality4 v)) ∧
    (∀ v, InRootLattice 2 v → InRootLattice 2 (triality4 v)) ∧
    (∀ v, InWeightLattice 2 v → (InSO 2 (by omega) v ↔ InSemiSpinPlus 2 (triality4 v))) := by
  have hwt : ∀ v, InWeightLattice 2 v → InWeightLattice 2 (triality4 v) := by
    intro v hv i j
    have h01 := hv ⟨0, by omega⟩ ⟨1, by omega⟩
    have h02 := hv ⟨0, by omega⟩ ⟨2, by omega⟩
    have h03 := hv ⟨0, by omega⟩ ⟨3, by omega⟩
    have hpar : ∀ a : Fin 4, triality4 v a % 2 = triality4 v ⟨0, by omega⟩ % 2 := by
      intro a
      refine fin4_all (fun x => triality4 v x % 2 = triality4 v ⟨0, by omega⟩ % 2) ?_ ?_ ?_ ?_ a
      · rfl
      · rw [triality4_1, triality4_0]; omega
      · rw [triality4_2, triality4_0]; omega
      · rw [triality4_3, triality4_0]; omega
    exact (hpar i).trans (hpar j).symm
  refine ⟨?_, ?_, hwt, ?_, ?_⟩
  · intro v hv
    have h01 := hv ⟨0, by omega⟩ ⟨1, by omega⟩
    have h02 := hv ⟨0, by omega⟩ ⟨2, by omega⟩
    have h03 := hv ⟨0, by omega⟩ ⟨3, by omega⟩
    funext i
    refine fin4_all (fun a => triality4 (triality4 v) a = v a) ?_ ?_ ?_ ?_ i
    · rw [triality4_0, triality4_0, triality4_1, triality4_2, triality4_3]; omega
    · rw [triality4_1, triality4_0, triality4_1, triality4_2, triality4_3]; omega
    · rw [triality4_2, triality4_0, triality4_1, triality4_2, triality4_3]; omega
    · rw [triality4_3, triality4_0, triality4_1, triality4_2, triality4_3]; omega
  · intro v w hv hw
    unfold dotInt
    rw [sumFin4, sumFin4]
    have hv01 := hv ⟨0, by omega⟩ ⟨1, by omega⟩
    have hv02 := hv ⟨0, by omega⟩ ⟨2, by omega⟩
    have hv03 := hv ⟨0, by omega⟩ ⟨3, by omega⟩
    have hw01 := hw ⟨0, by omega⟩ ⟨1, by omega⟩
    have hw02 := hw ⟨0, by omega⟩ ⟨2, by omega⟩
    have hw03 := hw ⟨0, by omega⟩ ⟨3, by omega⟩
    let a0 := (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩) / 2
    let a1 := (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ - v ⟨2, by omega⟩ - v ⟨3, by omega⟩) / 2
    let a2 := (v ⟨0, by omega⟩ - v ⟨1, by omega⟩ + v ⟨2, by omega⟩ - v ⟨3, by omega⟩) / 2
    let a3 := (v ⟨0, by omega⟩ - v ⟨1, by omega⟩ - v ⟨2, by omega⟩ + v ⟨3, by omega⟩) / 2
    let b0 := (w ⟨0, by omega⟩ + w ⟨1, by omega⟩ + w ⟨2, by omega⟩ + w ⟨3, by omega⟩) / 2
    let b1 := (w ⟨0, by omega⟩ + w ⟨1, by omega⟩ - w ⟨2, by omega⟩ - w ⟨3, by omega⟩) / 2
    let b2 := (w ⟨0, by omega⟩ - w ⟨1, by omega⟩ + w ⟨2, by omega⟩ - w ⟨3, by omega⟩) / 2
    let b3 := (w ⟨0, by omega⟩ - w ⟨1, by omega⟩ - w ⟨2, by omega⟩ + w ⟨3, by omega⟩) / 2
    have ha0 : 2 * a0 = v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ := by omega
    have ha1 : 2 * a1 = v ⟨0, by omega⟩ + v ⟨1, by omega⟩ - v ⟨2, by omega⟩ - v ⟨3, by omega⟩ := by omega
    have ha2 : 2 * a2 = v ⟨0, by omega⟩ - v ⟨1, by omega⟩ + v ⟨2, by omega⟩ - v ⟨3, by omega⟩ := by omega
    have ha3 : 2 * a3 = v ⟨0, by omega⟩ - v ⟨1, by omega⟩ - v ⟨2, by omega⟩ + v ⟨3, by omega⟩ := by omega
    have hb0 : 2 * b0 = w ⟨0, by omega⟩ + w ⟨1, by omega⟩ + w ⟨2, by omega⟩ + w ⟨3, by omega⟩ := by omega
    have hb1 : 2 * b1 = w ⟨0, by omega⟩ + w ⟨1, by omega⟩ - w ⟨2, by omega⟩ - w ⟨3, by omega⟩ := by omega
    have hb2 : 2 * b2 = w ⟨0, by omega⟩ - w ⟨1, by omega⟩ + w ⟨2, by omega⟩ - w ⟨3, by omega⟩ := by omega
    have hb3 : 2 * b3 = w ⟨0, by omega⟩ - w ⟨1, by omega⟩ - w ⟨2, by omega⟩ + w ⟨3, by omega⟩ := by omega
    have h4 : 4 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) =
        (2 * a0) * (2 * b0) + (2 * a1) * (2 * b1) + (2 * a2) * (2 * b2) + (2 * a3) * (2 * b3) := by
      have m0 := two_mul_two_mul a0 b0
      have m1 := two_mul_two_mul a1 b1
      have m2 := two_mul_two_mul a2 b2
      have m3 := two_mul_two_mul a3 b3
      omega
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3] at h4
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at h4
    change a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 = _
    omega
  · rintro v ⟨h1, h2⟩
    change sumFin 4 v % 4 = 0 at h2
    rw [sumFin4] at h2
    have h0 := h1 ⟨0, by omega⟩
    have h1' := h1 ⟨1, by omega⟩
    have h2' := h1 ⟨2, by omega⟩
    have h3 := h1 ⟨3, by omega⟩
    refine ⟨?_, ?_⟩
    · intro i
      refine fin4_all (fun a => triality4 v a % 2 = 0) ?_ ?_ ?_ ?_ i
      · rw [triality4_0]; omega
      · rw [triality4_1]; omega
      · rw [triality4_2]; omega
      · rw [triality4_3]; omega
    · have hv : InWeightLattice 2 v := fun i j => (h1 i).trans (h1 j).symm
      change sumFin 4 (triality4 v) % 4 = 0
      rw [triality4_sum hv]
      omega
  · intro v hv
    have hsum := triality4_sum hv
    unfold InSO InSemiSpinPlus phi1 phi2
    constructor
    · rintro ⟨_, hp1⟩
      refine ⟨hwt v hv, ?_⟩
      simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at hp1
      apply decide_eq_false
      change ¬ (sumFin 4 (triality4 v) % 4 ≠ 0)
      rw [hsum]
      omega
    · rintro ⟨_, hp2⟩
      refine ⟨hv, ?_⟩
      simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at hp2
      change sumFin 4 (triality4 v) % 4 = 0 at hp2
      rw [hsum] at hp2
      apply decide_eq_false
      omega

private lemma sq_ge_one_of_odd {x : Int} (hx : x % 2 ≠ 0) : 1 ≤ x * x := by
  have h1 : 1 ≤ x ∨ x ≤ -1 := by omega
  rcases h1 with hpos | hneg
  · have h := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ x)
    rw [Int.mul_one] at h
    omega
  · have hpos : 1 ≤ -x := by omega
    have h := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ -x)
    rw [Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
    omega

private lemma sq_mod2_eq (a : Int) : (a * a) % 2 = a % 2 := by
  have h01 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h01 with hr | hr
  · have ha : a = 2 * (a / 2) := by omega
    have hsq : a * a = 2 * ((a / 2) * a) := by
      rw [← Int.mul_assoc, ← ha]
    rw [hsq]
    omega
  · have ha : a = 2 * (a / 2) + 1 := by omega
    have hsq : a * a = (2 * (a / 2) + 1) * (2 * (a / 2) + 1) := by
      rw [← ha]
    rw [hsq]
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]
    omega

private lemma root_normSq_ne_four {n : Nat} {v : Fin (2 * n) → Int}
    (hv : InRootLattice n v) : normSq v ≠ 4 := by
  intro h4
  let a : Fin (2 * n) → Int := fun i => v i / 2
  have hva : ∀ i : Fin (2 * n), v i = 2 * a i := by
    intro i
    have hi := hv.1 i
    unfold a
    omega
  have hsum_v : sumFin (2 * n) v = 2 * sumFin (2 * n) a := by
    rw [← sumFin_mul_left 2 a]
    exact sumFin_congr hva
  have hnorm : normSq v = 4 * sumFin (2 * n) (fun i => a i * a i) := by
    unfold normSq dotInt
    rw [← sumFin_mul_left 4]
    apply sumFin_congr
    intro i
    rw [hva i]
    exact two_mul_two_mul (a i) (a i)
  have hsq1 : sumFin (2 * n) (fun i => a i * a i) = 1 := by omega
  have hmod : sumFin (2 * n) a % 2 = 1 := by
    have hm := sumFin_mod2_congr (fun i => (sq_mod2_eq (a i)).symm)
    rw [hsq1] at hm
    exact hm
  have h4div := hv.2
  rw [hsum_v] at h4div
  omega

private lemma semispin_normSq_ne_four {n : Nat} (hn : 3 ≤ n) {v : Fin (2 * n) → Int}
    (hv : InWeightLattice n v) (hroot : (∀ i, v i % 2 = 0) → sumFin (2 * n) v % 4 = 0) :
    normSq v ≠ 4 := by
  by_cases h0 : v ⟨0, by omega⟩ % 2 = 0
  · have hall : ∀ i : Fin (2 * n), v i % 2 = 0 := fun i => (hv i ⟨0, by omega⟩).trans h0
    exact root_normSq_ne_four ⟨hall, hroot hall⟩
  · have hge : (2 * n : Int) ≤ normSq v := by
      unfold normSq dotInt
      have h1 : sumFin (2 * n) (fun _ => (1 : Int)) ≤ sumFin (2 * n) (fun i => v i * v i) := by
        apply sumFin_ge
        intro i
        have hi : v i % 2 ≠ 0 := by
          have := hv i ⟨0, by omega⟩
          omega
        exact sq_ge_one_of_odd hi
      rw [sumFin_const, Int.mul_one] at h1
      omega
    omega

private lemma part4 (n : Nat) (hn : 3 ≤ n) :
    (∃ v, InSO n (by omega) v ∧ normSq v = 4) ∧
    (∀ v, InSemiSpinPlus n v → normSq v ≠ 4) ∧
    (∀ v, InSemiSpinMinus n (by omega) v → normSq v ≠ 4) ∧
    (¬ ∃ f : (Fin (2 * n) → Int) → (Fin (2 * n) → Int),
      (∀ v, normSq (f v) = normSq v) ∧
      (∀ v, InSO n (by omega) v → InSemiSpinPlus n (f v))) ∧
    (¬ ∃ f : (Fin (2 * n) → Int) → (Fin (2 * n) → Int),
      (∀ v, normSq (f v) = normSq v) ∧
      (∀ v, InSO n (by omega) v → InSemiSpinMinus n (by omega) (f v))) := by
  have hex : ∃ v, InSO n (by omega) v ∧ normSq v = 4 := by
    refine ⟨fun i => if i.val = 0 then 2 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro i j
      dsimp only
      split <;> split <;> rfl
    · unfold phi1
      simp only [↓reduceIte]
      rfl
    · unfold normSq dotInt
      have hcongr : sumFin (2 * n) (fun i => (if i.val = 0 then (2 : Int) else 0) *
          (if i.val = 0 then 2 else 0)) =
          sumFin (2 * n) (fun i => if i.val = 0 then 4 else 0) := by
        apply sumFin_congr
        intro i
        split <;> rfl
      rw [hcongr, sumFin_single_zero (by omega) 4]
  have hplus : ∀ v, InSemiSpinPlus n v → normSq v ≠ 4 := by
    rintro v ⟨hv, hp2⟩
    apply semispin_normSq_ne_four hn hv
    intro _
    unfold phi2 at hp2
    simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at hp2
    exact hp2
  have hminus : ∀ v, InSemiSpinMinus n (by omega) v → normSq v ≠ 4 := by
    rintro v ⟨hv, hEq⟩
    apply semispin_normSq_ne_four hn hv
    intro hall
    have hp1 : phi1 (by omega : 1 ≤ n) v = false := by
      unfold phi1
      apply decide_eq_false
      intro hne
      exact hne (hall ⟨0, by omega⟩)
    rw [hp1] at hEq
    have hp2 : phi2 v = false := hEq.symm
    unfold phi2 at hp2
    simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at hp2
    exact hp2
  refine ⟨hex, hplus, hminus, ?_, ?_⟩
  · rintro ⟨f, hnorm, hmap⟩
    rcases hex with ⟨v, hvSO, hv4⟩
    have hf4 : normSq (f v) = 4 := (hnorm v).trans hv4
    exact hplus (f v) (hmap v hvSO) hf4
  · rintro ⟨f, hnorm, hmap⟩
    rcases hex with ⟨v, hvSO, hv4⟩
    have hf4 : normSq (f v) = 4 := (hnorm v).trans hv4
    exact hminus (f v) (hmap v hvSO) hf4

theorem OMA.solution : type_of% @OMA.S_mo_193604.main :=
  ⟨part1, part2, part3, part4⟩
