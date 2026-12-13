import OMAStatements.S_mo_440983

namespace OMA.P_mo_440983

open OMA.S_mo_440983
open scoped BigOperators

private lemma zmod2_pow_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩
  have hv2 : v < 2 := hv
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl
  · left; rfl
  · right; rfl

private lemma zmod2_eq_of_neg_one_pow {a b : ZMod 2}
    (h : (-1 : ℤ) ^ a.val = (-1 : ℤ) ^ b.val) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> first | rfl | exact absurd h (by decide)

private lemma fin_sum_castSucc {α : Type} [AddCommMonoid α] {n : ℕ} (f : Fin (n + 1) → α) :
    (∑ k : Fin (n + 1), f k) = (∑ k : Fin n, f ⟨k.1, by omega⟩) + f ⟨n, by omega⟩ := by
  let last : Fin (n + 1) := ⟨n, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm]
  congr 1
  refine Finset.sum_bij
      (fun k hk => ⟨k.1, by
        have hne : k ≠ last := (Finset.mem_erase.mp hk).1
        have : k.1 ≠ n := fun h => hne (Fin.ext h)
        omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro k₁ _ k₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k _
    refine ⟨⟨k.1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    intro h; have := congrArg Fin.val h; dsimp only [last] at this; omega
  · intro k _; rfl

private lemma fin_sum_two {α : Type} [AddCommMonoid α] (f : Fin 2 → α) :
    (∑ k : Fin 2, f k) = f 0 + f 1 := by
  rw [fin_sum_castSucc, fin_sum_castSucc]
  simp

private lemma brown_2d (c₀ c₁ : ZMod 2) :
    (∑ a : ZMod 2, ∑ b : ZMod 2, (-1 : ℤ) ^ (a * c₀ + b * c₁ + a * b).val) =
      (-1 : ℤ) ^ (c₀ * c₁).val * 2 := by
  fin_cases c₀ <;> fin_cases c₁ <;> decide

private def joinVec {g : ℕ} (x' : Fin (2 * g) → ZMod 2) (a b : ZMod 2) :
    Fin (2 * (g + 1)) → ZMod 2 :=
  fun i => if h : i.1 < 2 * g then x' ⟨i.1, h⟩ else if i.1 = 2 * g then a else b

private def splitVec {g : ℕ} (x : Fin (2 * (g + 1)) → ZMod 2) :
    (Fin (2 * g) → ZMod 2) × ZMod 2 × ZMod 2 :=
  (fun i => x ⟨i.1, by omega⟩, (x ⟨2 * g, by omega⟩, x ⟨2 * g + 1, by omega⟩))

private lemma joinVec_splitVec {g : ℕ} (x : Fin (2 * (g + 1)) → ZMod 2) :
    joinVec (splitVec x).1 (splitVec x).2.1 (splitVec x).2.2 = x := by
  funext i
  unfold joinVec splitVec
  dsimp only
  split_ifs with h1 h2
  · rfl
  · congr 1; exact Fin.ext (by dsimp only; omega)
  · congr 1; exact Fin.ext (by dsimp only; omega)

private lemma splitVec_joinVec {g : ℕ} (p : (Fin (2 * g) → ZMod 2) × ZMod 2 × ZMod 2) :
    splitVec (joinVec p.1 p.2.1 p.2.2) = p := by
  rcases p with ⟨x', a, b⟩
  unfold splitVec joinVec
  ext i
  · simp [i.2]
  · simp
  · have h1 : ¬ (2 * g + 1 < 2 * g) := by omega
    simp [h1]

private lemma joinVec_add {g : ℕ} (x₁ x₂ : Fin (2 * g) → ZMod 2) (a₁ b₁ a₂ b₂ : ZMod 2) :
    (fun i => joinVec x₁ a₁ b₁ i + joinVec x₂ a₂ b₂ i) =
      joinVec (fun i => x₁ i + x₂ i) (a₁ + a₂) (b₁ + b₂) := by
  funext i
  unfold joinVec
  split_ifs <;> rfl

private lemma joinVec_zero {g : ℕ} : joinVec (g := g) 0 0 0 = 0 := by
  funext i
  unfold joinVec
  split_ifs <;> rfl

private lemma sympForm2_succ_joinVec {g : ℕ} (x₁ x₂ : Fin (2 * g) → ZMod 2)
    (a₁ b₁ a₂ b₂ : ZMod 2) :
    sympForm2 (g + 1) (joinVec x₁ a₁ b₁) (joinVec x₂ a₂ b₂) =
      sympForm2 g x₁ x₂ + (a₁ * b₂ + b₁ * a₂) := by
  unfold sympForm2
  rw [fin_sum_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold joinVec
    have h1 : 2 * k.1 < 2 * g := by omega
    have h2 : 2 * k.1 + 1 < 2 * g := by omega
    simp [h1, h2]
  · unfold joinVec
    have h2 : ¬ (2 * g + 1 < 2 * g) := by omega
    simp [h2]

private lemma joinVec_stdVec2_left {g : ℕ} (k : Fin (2 * g)) :
    joinVec (stdVec2 k) 0 0 = stdVec2 ⟨k.1, by omega⟩ := by
  funext i
  unfold joinVec stdVec2
  by_cases h : i.1 < 2 * g
  · simp only [h, ↓reduceDIte]
    have hiff : (⟨i.1, h⟩ : Fin (2 * g)) = k ↔ i = ⟨k.1, by omega⟩ := by
      constructor
      · intro heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    by_cases hk : (⟨i.1, h⟩ : Fin (2 * g)) = k
    · rw [if_pos hk, if_pos (hiff.mp hk)]
    · rw [if_neg hk, if_neg (fun hi => hk (hiff.mpr hi))]
  · have hne : i ≠ ⟨k.1, by omega⟩ := by
      intro hi; have := congrArg Fin.val hi; dsimp only at this; omega
    simp [h, hne]

private lemma joinVec_a_zero {g : ℕ} (q : (Fin (2 * (g + 1)) → ZMod 2) → ZMod 2)
    (hq0 : q 0 = 0) (a : ZMod 2) :
    q (joinVec 0 a 0) = a * q (stdVec2 ⟨2 * g, by omega⟩) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rw [joinVec_zero, hq0, zero_mul]
  · rw [one_mul]
    congr 1
    funext i
    unfold joinVec stdVec2
    by_cases h1 : i.1 < 2 * g
    · have hne : i ≠ ⟨2 * g, by omega⟩ := by
        intro hi; have := congrArg Fin.val hi; dsimp only at this; omega
      simp [h1, hne]
    · by_cases h2 : i.1 = 2 * g
      · have heq : i = ⟨2 * g, by omega⟩ := Fin.ext h2
        simp [heq]
      · have hne : i ≠ ⟨2 * g, by omega⟩ := by
          intro hi; have := congrArg Fin.val hi; dsimp only at this; omega
        simp [h1, h2, hne]

private lemma joinVec_zero_b {g : ℕ} (q : (Fin (2 * (g + 1)) → ZMod 2) → ZMod 2)
    (hq0 : q 0 = 0) (b : ZMod 2) :
    q (joinVec 0 0 b) = b * q (stdVec2 ⟨2 * g + 1, by omega⟩) := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [joinVec_zero, hq0, zero_mul]
  · rw [one_mul]
    congr 1
    funext i
    unfold joinVec stdVec2
    by_cases h1 : i.1 < 2 * g
    · have hne : i ≠ ⟨2 * g + 1, by omega⟩ := by
        intro hi; have := congrArg Fin.val hi; dsimp only at this; omega
      simp [h1, hne]
    · by_cases h2 : i.1 = 2 * g
      · have hne : i ≠ ⟨2 * g + 1, by omega⟩ := by
          intro hi; have := congrArg Fin.val hi; dsimp only at this; omega
        simp [h2, hne]
      · have heq : i = ⟨2 * g + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp [heq]

private lemma q_joinVec_decomp {g : ℕ} {q : (Fin (2 * (g + 1)) → ZMod 2) → ZMod 2}
    (hq : IsQuadRefinement (g + 1) q) (x' : Fin (2 * g) → ZMod 2) (a b : ZMod 2) :
    q (joinVec x' a b) =
      q (joinVec x' 0 0) + a * q (stdVec2 ⟨2 * g, by omega⟩) +
        b * q (stdVec2 ⟨2 * g + 1, by omega⟩) + a * b := by
  have h1 : joinVec x' a b = fun i => joinVec x' 0 0 i + joinVec 0 a b i := by
    rw [joinVec_add]; simp
  have h2 : joinVec (g := g) 0 a b = fun i => joinVec 0 a 0 i + joinVec 0 0 b i := by
    rw [joinVec_add]; simp only [Pi.zero_apply, add_zero, zero_add]; rfl
  rw [h1, hq.2, sympForm2_succ_joinVec]
  have hs0 : sympForm2 g x' 0 = 0 := by unfold sympForm2; simp
  rw [hs0]
  simp only [zero_mul, add_zero]
  rw [h2, hq.2, sympForm2_succ_joinVec]
  have hs00 : sympForm2 g 0 0 = 0 := by unfold sympForm2; simp
  rw [hs00, joinVec_a_zero q hq.1 a, joinVec_zero_b q hq.1 b]
  simp only [mul_zero, zero_add, add_zero, add_assoc]

private lemma int_sum_mul {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (c : ℤ) :
    (∑ i ∈ s, f i * c) = (∑ i ∈ s, f i) * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_mul]

private lemma int_mul_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ℤ) (f : ι → ℤ) :
    (∑ i ∈ s, c * f i) = c * (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, mul_add]

private lemma brownSum_eq {g : ℕ} (q : (Fin (2 * g) → ZMod 2) → ZMod 2)
    (hq : IsQuadRefinement g q) :
    brownSum g q = (-1 : ℤ) ^ (arfInv g q).val * (2 : ℤ) ^ g := by
  induction g with
  | zero =>
    unfold brownSum arfInv
    rw [Finset.sum_eq_single (0 : Fin (2 * 0) → ZMod 2)]
    · simp [hq.1]
    · intro x _ hx
      exfalso
      apply hx
      funext i
      exact absurd i.2 (by omega)
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ g ih =>
    let q' : (Fin (2 * g) → ZMod 2) → ZMod 2 := fun x' => q (joinVec x' 0 0)
    have hq' : IsQuadRefinement g q' := by
      refine ⟨?_, ?_⟩
      · dsimp only [q']; rw [joinVec_zero, hq.1]
      · intro u v
        dsimp only [q']
        have hadd : joinVec (fun i => u i + v i) 0 0 =
            fun i => joinVec u 0 0 i + joinVec v 0 0 i := by
          rw [joinVec_add]; simp
        rw [hadd, hq.2, sympForm2_succ_joinVec]
        simp
    have harf : arfInv (g + 1) q =
        arfInv g q' + q (stdVec2 ⟨2 * g, by omega⟩) * q (stdVec2 ⟨2 * g + 1, by omega⟩) := by
      unfold arfInv
      rw [fin_sum_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [q']
      rw [joinVec_stdVec2_left, joinVec_stdVec2_left]
    have hbij : brownSum (g + 1) q =
        ∑ p : (Fin (2 * g) → ZMod 2) × ZMod 2 × ZMod 2,
          (-1 : ℤ) ^ (q (joinVec p.1 p.2.1 p.2.2)).val := by
      unfold brownSum
      refine Finset.sum_bij (fun x _ => splitVec x) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro x₁ _ x₂ _ h
        have := congrArg (fun p => joinVec p.1 p.2.1 p.2.2) h
        rwa [joinVec_splitVec, joinVec_splitVec] at this
      · intro p _
        exact ⟨joinVec p.1 p.2.1 p.2.2, Finset.mem_univ _, splitVec_joinVec p⟩
      · intro x _
        rw [joinVec_splitVec]
    rw [hbij, Fintype.sum_prod_type]
    have hinner : ∀ x' : Fin (2 * g) → ZMod 2,
        (∑ ab : ZMod 2 × ZMod 2, (-1 : ℤ) ^ (q (joinVec x' ab.1 ab.2)).val) =
          (-1 : ℤ) ^ (q' x').val *
            ((-1 : ℤ) ^ (q (stdVec2 ⟨2 * g, by omega⟩) * q (stdVec2 ⟨2 * g + 1, by omega⟩)).val * 2) := by
      intro x'
      rw [Fintype.sum_prod_type]
      have hterm : ∀ a b : ZMod 2,
          (-1 : ℤ) ^ (q (joinVec x' a b)).val =
            (-1 : ℤ) ^ (q' x').val *
              (-1 : ℤ) ^ (a * q (stdVec2 ⟨2 * g, by omega⟩) +
                b * q (stdVec2 ⟨2 * g + 1, by omega⟩) + a * b).val := by
        intro a b
        rw [q_joinVec_decomp hq x' a b]
        dsimp only [q']
        have hassoc :
            q (joinVec x' 0 0) + a * q (stdVec2 ⟨2 * g, by omega⟩) +
              b * q (stdVec2 ⟨2 * g + 1, by omega⟩) + a * b =
            q (joinVec x' 0 0) + (a * q (stdVec2 ⟨2 * g, by omega⟩) +
              b * q (stdVec2 ⟨2 * g + 1, by omega⟩) + a * b) := by
          simp only [add_assoc]
        rw [hassoc, zmod2_pow_add]
      simp_rw [hterm, int_mul_sum]
      rw [brown_2d]
    simp_rw [hinner]
    rw [int_sum_mul]
    change brownSum g q' * _ = _
    rw [ih q' hq', harf, zmod2_pow_add, pow_succ]
    have hmul :
        ((-1 : ℤ) ^ (arfInv g q').val * (2 : ℤ) ^ g) *
          ((-1 : ℤ) ^ (q (stdVec2 ⟨2 * g, by omega⟩) * q (stdVec2 ⟨2 * g + 1, by omega⟩)).val * 2) =
        ((-1 : ℤ) ^ (arfInv g q').val *
          (-1 : ℤ) ^ (q (stdVec2 ⟨2 * g, by omega⟩) * q (stdVec2 ⟨2 * g + 1, by omega⟩)).val) *
          ((2 : ℤ) ^ g * 2) := by
      rw [mul_assoc, ← mul_assoc ((2 : ℤ) ^ g), mul_comm ((2 : ℤ) ^ g), mul_assoc, ← mul_assoc]
    exact hmul

private lemma part1_arf_and_invariance (g : ℕ) (q : (Fin (2 * g) → ZMod 2) → ZMod 2)
    (hq : IsQuadRefinement g q) :
    brownSum g q = (-1 : ℤ) ^ (arfInv g q).val * (2 : ℤ) ^ g ∧
    ∀ (T TInv : (Fin (2 * g) → ZMod 2) → (Fin (2 * g) → ZMod 2)),
      (∀ x, TInv (T x) = x) →
      (∀ x, T (TInv x) = x) →
      T 0 = 0 →
      (∀ u v, T (fun i => u i + v i) = fun i => T u i + T v i) →
      (∀ u v, sympForm2 g (T u) (T v) = sympForm2 g u v) →
      arfInv g (fun x => q (T x)) = arfInv g q := by
  refine ⟨brownSum_eq q hq, ?_⟩
  intro T TInv hleft hright hT0 hTadd hTsymp
  have hqT : IsQuadRefinement g (fun x => q (T x)) := by
    refine ⟨?_, ?_⟩
    · dsimp only; rw [hT0, hq.1]
    · intro u v; dsimp only; rw [hTadd, hq.2, hTsymp]
  have hsum : brownSum g (fun x => q (T x)) = brownSum g q := by
    unfold brownSum
    refine Finset.sum_bij (fun x _ => T x) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ _ x₂ _ h
      have := congrArg TInv h
      rwa [hleft, hleft] at this
    · intro y _
      exact ⟨TInv y, Finset.mem_univ _, hright y⟩
    · intro x _; rfl
  rw [brownSum_eq (fun x => q (T x)) hqT, brownSum_eq q hq] at hsum
  have h2ne : (2 : ℤ) ^ g ≠ 0 := pow_ne_zero g (by decide)
  exact zmod2_eq_of_neg_one_pow (mul_right_cancel₀ h2ne hsum)

private lemma bilForm_sym {n : ℕ} {A : Fin n → Fin n → ℤ} (hA : IsSymMat A)
    (x y : Fin n → ℤ) : bilForm A x y = bilForm A y x := by
  unfold bilForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hA i j, mul_assoc, mul_comm (x i) (y j), ← mul_assoc]

private lemma bilForm_add_left {n : ℕ} (A : Fin n → Fin n → ℤ) (x₁ x₂ y : Fin n → ℤ) :
    bilForm A (fun i => x₁ i + x₂ i) y = bilForm A x₁ y + bilForm A x₂ y := by
  unfold bilForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, add_mul]

private lemma bilForm_add_right {n : ℕ} (A : Fin n → Fin n → ℤ) (x y₁ y₂ : Fin n → ℤ) :
    bilForm A x (fun j => y₁ j + y₂ j) = bilForm A x y₁ + bilForm A x y₂ := by
  unfold bilForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add]

private lemma bilForm_sub_left {n : ℕ} (A : Fin n → Fin n → ℤ) (x₁ x₂ y : Fin n → ℤ) :
    bilForm A (fun i => x₁ i - x₂ i) y = bilForm A x₁ y - bilForm A x₂ y := by
  unfold bilForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, sub_mul]

private lemma bilForm_smul_left {n : ℕ} (A : Fin n → Fin n → ℤ) (c : ℤ) (x y : Fin n → ℤ) :
    bilForm A (fun i => c * x i) y = c * bilForm A x y := by
  unfold bilForm
  rw [← int_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← int_mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (A i j) c, mul_assoc c]

private lemma bilForm_smul_right {n : ℕ} (A : Fin n → Fin n → ℤ) (c : ℤ) (x y : Fin n → ℤ) :
    bilForm A x (fun j => c * y j) = c * bilForm A x y := by
  unfold bilForm
  rw [← int_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← int_mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (A i j * x i) c]

private lemma quadForm_add_smul {n : ℕ} {A : Fin n → Fin n → ℤ} (hA : IsSymMat A)
    (k : ℤ) (w v : Fin n → ℤ) :
    quadForm A (fun i => w i + k * v i) =
      quadForm A w + 2 * k * bilForm A w v + k * k * quadForm A v := by
  unfold quadForm
  rw [bilForm_add_left, bilForm_add_right, bilForm_add_right,
    bilForm_smul_left, bilForm_smul_right, bilForm_smul_left, bilForm_smul_right,
    bilForm_sym hA v w]
  have h1 : k * bilForm A w v + k * bilForm A w v = 2 * k * bilForm A w v := by
    rw [← add_mul, two_mul, add_mul]
  have h2 : k * (k * bilForm A v v) = k * k * bilForm A v v := (mul_assoc k k _).symm
  omega

private lemma quadForm_shift_two_mod8 {n : ℕ} {A : Fin n → Fin n → ℤ} (hA : IsSymMat A)
    {w : Fin n → ℤ} (hw : IsCharacteristic A w) (v : Fin n → ℤ) :
    (8 : ℤ) ∣ (quadForm A (fun i => w i + 2 * v i) - quadForm A w) := by
  rw [quadForm_add_smul hA 2 w v]
  rcases hw v with ⟨m, hm⟩
  refine ⟨m + quadForm A v, ?_⟩
  omega

private lemma part2_characteristic_mod8 {n : ℕ} (A : Fin n → Fin n → ℤ)
    (hA : IsSymMat A) (hU : IsUnimodular A)
    (w₁ w₂ : Fin n → ℤ) (hw₁ : IsCharacteristic A w₁) (hw₂ : IsCharacteristic A w₂) :
    (∀ i, (2 : ℤ) ∣ (w₁ i - w₂ i)) ∧
    (8 : ℤ) ∣ (quadForm A w₁ - quadForm A w₂) := by
  rcases hU with ⟨B, hAB, _⟩
  have hdvd : ∀ i : Fin n, (2 : ℤ) ∣ (w₁ i - w₂ i) := by
    intro i
    let x : Fin n → ℤ := fun j => B j i
    have hdiff : (2 : ℤ) ∣ bilForm A (fun k => w₁ k - w₂ k) x := by
      rw [bilForm_sub_left]
      rcases hw₁ x with ⟨m₁, hm₁⟩
      rcases hw₂ x with ⟨m₂, hm₂⟩
      refine ⟨m₁ - m₂, ?_⟩
      omega
    have heval : bilForm A (fun k => w₁ k - w₂ k) x = w₁ i - w₂ i := by
      unfold bilForm
      have h1 : (∑ k : Fin n, ∑ j : Fin n, A k j * (w₁ k - w₂ k) * x j) =
          ∑ k : Fin n, (w₁ k - w₂ k) * (∑ j : Fin n, A k j * B j i) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← int_mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [x]
        rw [mul_comm (A k j) (w₁ k - w₂ k), mul_assoc]
      rw [h1]
      simp_rw [hAB]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [heval] at hdiff
  refine ⟨hdvd, ?_⟩
  let v : Fin n → ℤ := fun i => (w₁ i - w₂ i) / 2
  have hw1_eq : w₁ = fun i => w₂ i + 2 * v i := by
    funext i
    dsimp only [v]
    rcases hdvd i with ⟨t, ht⟩
    omega
  rw [hw1_eq]
  exact quadForm_shift_two_mod8 hA hw₂ v

private lemma dvd_sum_int {ι : Type} [DecidableEq ι] (s : Finset ι) (d : ℤ) (f : ι → ℤ)
    (h : ∀ i ∈ s, d ∣ f i) : d ∣ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dvd_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma odd_sq_mod8 (t : ℤ) (ht : (2 : ℤ) ∣ (t - 1)) : (8 : ℤ) ∣ (1 - t * t) := by
  rcases ht with ⟨m, hm⟩
  have ht_eq : t = 2 * m + 1 := by omega
  rw [ht_eq]
  have hpar : (2 : ℤ) ∣ m * (m + 1) := by
    by_cases h : m % 2 = 0
    · exact ⟨(m / 2) * (m + 1), by
        have hm2 : m = 2 * (m / 2) := by omega
        calc m * (m + 1) = (2 * (m / 2)) * (m + 1) := by rw [← hm2]
          _ = 2 * ((m / 2) * (m + 1)) := by rw [mul_assoc]⟩
    · exact ⟨m * ((m + 1) / 2), by
        have hm2 : m + 1 = 2 * ((m + 1) / 2) := by omega
        calc m * (m + 1) = m * (2 * ((m + 1) / 2)) := by rw [← hm2]
          _ = 2 * (m * ((m + 1) / 2)) := by rw [mul_left_comm]⟩
  rcases hpar with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  have hexp : (2 * m + 1) * (2 * m + 1) = 4 * (m * (m + 1)) + 1 := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one]
    have h1 : 2 * m * (2 * m) = 4 * (m * m) := by
      rw [mul_assoc, mul_left_comm m 2 m, ← mul_assoc]; omega
    have h2 : 4 * (m * (m + 1)) = 4 * (m * m) + 4 * m := by
      rw [mul_add, mul_one, mul_add]
    omega
  rw [hexp, hq]
  omega

private lemma bilForm_diagForm {n : ℕ} (ε x y : Fin n → ℤ) :
    bilForm (diagForm ε) x y = ∑ i : Fin n, ε i * x i * y i := by
  unfold bilForm diagForm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma part3_van_der_blij :
    (∀ {n : ℕ} (ε : Fin n → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) →
      ∀ w : Fin n → ℤ, IsCharacteristic (diagForm ε) w →
        (8 : ℤ) ∣ ((∑ i : Fin n, ε i) - quadForm (diagForm ε) w)) ∧
    (∀ w : Fin 2 → ℤ, IsCharacteristic hypForm w →
      (8 : ℤ) ∣ quadForm hypForm w) := by
  refine ⟨?_, ?_⟩
  · intro n ε hε w hw
    unfold quadForm
    rw [bilForm_diagForm, ← Finset.sum_sub_distrib]
    refine dvd_sum_int Finset.univ 8 _ fun i _ => ?_
    let ei : Fin n → ℤ := fun j => if j = i then 1 else 0
    have hwi := hw ei
    unfold quadForm at hwi
    rw [bilForm_diagForm, bilForm_diagForm] at hwi
    have h1 : (∑ k : Fin n, ε k * w k * ei k) = ε i * w i := by
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro k _ hk; simp [ei, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ k : Fin n, ε k * ei k * ei k) = ε i := by
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro k _ hk; simp [ei, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2] at hwi
    rcases hε i with hpos | hneg
    · rw [hpos, one_mul] at hwi ⊢
      exact odd_sq_mod8 (w i) hwi
    · rw [hneg, neg_one_mul] at hwi ⊢
      have hodd : (2 : ℤ) ∣ (w i - 1) := by
        rcases hwi with ⟨m, hm⟩; exact ⟨-m, by omega⟩
      rcases odd_sq_mod8 (w i) hodd with ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      rw [neg_mul]
      omega
  · intro w hw
    have hbil : ∀ x y : Fin 2 → ℤ, bilForm hypForm x y = x 0 * y 1 + x 1 * y 0 := by
      intro x y
      unfold bilForm hypForm
      rw [fin_sum_two, fin_sum_two, fin_sum_two]
      simp [one_mul]
    have h0 := hw (fun j => if j = 0 then 1 else 0)
    have h1 := hw (fun j => if j = 1 then 1 else 0)
    unfold quadForm at h0 h1 ⊢
    rw [hbil, hbil] at h0 h1
    rw [hbil]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, Nat.reduceEqDiff,
      mul_one, mul_zero, add_zero, zero_add, sub_zero] at h0 h1
    rcases h0 with ⟨a, ha⟩
    rcases h1 with ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [ha, hb]
    have hcalc : 2 * b * (2 * a) + 2 * a * (2 * b) = 8 * (a * b) := by
      rw [mul_assoc 2 b, mul_left_comm b 2 a, ← mul_assoc 2 2,
        mul_assoc 2 a, mul_left_comm a 2 b, ← mul_assoc 2 2, mul_comm b a]
      omega
    exact hcalc

private lemma matVec_comp {n : ℕ} (P Q : Fin n → Fin n → ℤ)
    (hPQ : ∀ i j, (∑ k : Fin n, P i k * Q k j) = if i = j then 1 else 0)
    (x : Fin n → ℤ) : matVec P (matVec Q x) = x := by
  funext i
  unfold matVec
  have h1 : (∑ k : Fin n, P i k * ∑ j : Fin n, Q k j * x j) =
      ∑ j : Fin n, (∑ k : Fin n, P i k * Q k j) * x j := by
    have ha : (∑ k : Fin n, P i k * ∑ j : Fin n, Q k j * x j) =
        ∑ k : Fin n, ∑ j : Fin n, P i k * Q k j * x j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← int_mul_sum]
      refine Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    rw [ha, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => int_sum_mul Finset.univ _ (x j)
  rw [h1]
  simp_rw [hPQ]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma part4_homeomorphism_invariance {n : ℕ} (A A' P PInv : Fin n → Fin n → ℤ) (σ : ℤ)
    (hA : IsSymMat A)
    (hPPInv : ∀ i j, (∑ k : Fin n, P i k * PInv k j) = if i = j then 1 else 0)
    (hiso : ∀ x y, bilForm A' (matVec P x) (matVec P y) = bilForm A x y)
    (w : Fin n → ℤ) :
    (IsCharacteristic A w ↔ IsCharacteristic A' (matVec P w)) ∧
    quadForm A' (matVec P w) = quadForm A w ∧
    fkArf σ (quadForm A w) = fkArf σ (quadForm A' (matVec P w)) ∧
    (IsCharacteristic A w →
      ∀ v : Fin n → ℤ,
        (8 : ℤ) ∣ (quadForm A (fun i => w i + 2 * v i) - quadForm A w) ∧
        fkArf σ (quadForm A (fun i => w i + 8 * v i)) = fkArf σ (quadForm A w)) := by
  have hquad : quadForm A' (matVec P w) = quadForm A w := hiso w w
  refine ⟨?_, hquad, by rw [hquad], ?_⟩
  · constructor
    · intro hw y
      have hy : matVec P (matVec PInv y) = y := matVec_comp P PInv hPPInv y
      rw [← hy]
      unfold quadForm
      rw [hiso w (matVec PInv y), hiso (matVec PInv y) (matVec PInv y)]
      exact hw (matVec PInv y)
    · intro hw' x
      have h := hw' (matVec P x)
      unfold quadForm at h ⊢
      rwa [hiso w x, hiso x x] at h
  · intro hw v
    refine ⟨quadForm_shift_two_mod8 hA hw v, ?_⟩
    unfold fkArf
    rw [quadForm_add_smul hA 8 w v]
    let M : ℤ := bilForm A w v + 4 * quadForm A v
    have hdiv :
        (σ - (quadForm A w + 2 * 8 * bilForm A w v + 8 * 8 * quadForm A v)) / 8 =
          (σ - quadForm A w) / 8 - 2 * M := by
      have heq :
          σ - (quadForm A w + 2 * 8 * bilForm A w v + 8 * 8 * quadForm A v) =
            (σ - quadForm A w) + (-2 * M) * 8 := by
        dsimp only [M]; omega
      rw [heq, Int.add_mul_ediv_right _ _ (by decide : (8 : ℤ) ≠ 0)]
      omega
    rw [hdiv, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, sub_zero]

end OMA.P_mo_440983

theorem OMA.solution : type_of% @OMA.S_mo_440983.main :=
  ⟨fun g q hq => OMA.P_mo_440983.part1_arf_and_invariance g q hq,
   fun A hA hU w₁ w₂ hw₁ hw₂ => OMA.P_mo_440983.part2_characteristic_mod8 A hA hU w₁ w₂ hw₁ hw₂,
   OMA.P_mo_440983.part3_van_der_blij,
   fun A A' P PInv σ hA h1 hiso w =>
     OMA.P_mo_440983.part4_homeomorphism_invariance A A' P PInv σ hA h1 hiso w⟩
