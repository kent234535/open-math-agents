import OMAStatements.S_mo_309387

open OMA.S_mo_309387

namespace OMA.P_mo_309387

section SignLemmas

private lemma koszulSign_zero {A : Type*} [CommRing A] :
    koszulSign (A := A) 0 = 1 := by
  simp [koszulSign]

private lemma koszulSign_succ {A : Type*} [CommRing A] (n : ℕ) :
    koszulSign (A := A) (n + 1) = -koszulSign n := by
  unfold koszulSign
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma koszulSign_add {A : Type*} [CommRing A] (a b : ℕ) :
    koszulSign (A := A) (a + b) = koszulSign a * koszulSign b := by
  unfold koszulSign
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]

private lemma koszulSign_sq {A : Type*} [CommRing A] (n : ℕ) :
    koszulSign (A := A) n * koszulSign n = 1 := by
  unfold koszulSign
  by_cases h : n % 2 = 0 <;> simp [h]

private lemma koszulSign_eq_of_mod_eq {A : Type*} [CommRing A] {a b : ℕ}
    (h : a % 2 = b % 2) : koszulSign (A := A) a = koszulSign b := by
  simp [koszulSign, h]

private lemma koszulSign_add_eq_zero_of_odd {A : Type*} [CommRing A] {a b : ℕ}
    (h : (a + b) % 2 = 1) : koszulSign (A := A) a + koszulSign b = 0 := by
  unfold koszulSign
  by_cases ha : a % 2 = 0
  · have hb : b % 2 ≠ 0 := by omega
    simp [ha, hb]
  · have hb : b % 2 = 0 := by omega
    simp [ha, hb]

end SignLemmas

section MaskLemmas

private lemma toggleMask_self {m : ℕ} (S : Fin m → Bool) (i : Fin m) (b : Bool) :
    toggleMask S i b i = b := by
  simp [toggleMask]

private lemma toggleMask_ne {m : ℕ} (S : Fin m → Bool) {i j : Fin m} (hij : j ≠ i) (b : Bool) :
    toggleMask S i b j = S j := by
  simp [toggleMask, hij]

private lemma toggleMask_eq_self {m : ℕ} (S : Fin m → Bool) (i : Fin m) :
    toggleMask S i (S i) = S := by
  funext j
  by_cases h : j = i
  · subst h; simp [toggleMask]
  · simp [toggleMask, h]

private lemma toggleMask_overwrite {m : ℕ} (S : Fin m → Bool) (i : Fin m) (b1 b2 : Bool) :
    toggleMask (toggleMask S i b1) i b2 = toggleMask S i b2 := by
  funext j
  by_cases h : j = i <;> simp [toggleMask, h]

private lemma toggleMask_comm {m : ℕ} (S : Fin m → Bool) {i j : Fin m} (hij : i ≠ j)
    (b1 b2 : Bool) :
    toggleMask (toggleMask S i b1) j b2 = toggleMask (toggleMask S j b2) i b1 := by
  funext k
  by_cases hkj : k = j
  · subst hkj
    have hji : k ≠ i := hij.symm
    simp [toggleMask, hji]
  · by_cases hki : k = i
    · subst hki; simp [toggleMask, hij]
    · simp [toggleMask, hkj, hki]

private lemma toggleMask_true_ne_empty {m : ℕ} (S : Fin m → Bool) (i : Fin m) :
    toggleMask S i true ≠ emptyMask := by
  intro h
  have h1 := congrFun h i
  simp [toggleMask, emptyMask] at h1

private lemma toggleMask_empty_eq_singleton {m : ℕ} (i : Fin m) :
    toggleMask emptyMask i true = singletonMask i := by
  funext j
  by_cases h : j = i <;> simp [toggleMask, emptyMask, singletonMask, h]

private lemma singletonMask_injective {m : ℕ} {i j : Fin m}
    (h : singletonMask i = singletonMask j) : i = j := by
  have h1 := congrFun h i
  simp [singletonMask] at h1
  exact h1

private lemma extDeg_emptyMask {m : ℕ} : extDeg (emptyMask (m := m)) = 0 := by
  simp [extDeg, emptyMask]

private lemma extDeg_eq_zero_iff {m : ℕ} (S : Fin m → Bool) :
    extDeg S = 0 ↔ S = emptyMask := by
  constructor
  · intro h
    funext i
    have h0 : (if S i = true then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
    cases hSi : S i
    · rfl
    · simp [hSi] at h0
  · intro h
    subst h
    exact extDeg_emptyMask

private lemma extDeg_toggle_true {m : ℕ} (S : Fin m → Bool) (i : Fin m) (hS : S i = false) :
    extDeg (toggleMask S i true) = extDeg S + 1 := by
  unfold extDeg
  have hsplit :
      (∑ j : Fin m, if toggleMask S i true j = true then 1 else 0) =
      (∑ j : Fin m, if S j = true then 1 else 0) +
      (∑ j : Fin m, if j = i then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hji : j = i
    · subst hji; simp [toggleMask, hS]
    · simp [toggleMask, hji]
  rw [hsplit]
  simp

private lemma extDeg_toggle_false {m : ℕ} (S : Fin m → Bool) (i : Fin m) (hS : S i = true) :
    extDeg (toggleMask S i false) + 1 = extDeg S := by
  have h1 := extDeg_toggle_true (toggleMask S i false) i (by simp [toggleMask])
  rw [toggleMask_overwrite, ← hS, toggleMask_eq_self] at h1
  exact h1.symm

private lemma extDeg_singletonMask {m : ℕ} (j : Fin m) :
    extDeg (singletonMask j) = 1 := by
  rw [← toggleMask_empty_eq_singleton, extDeg_toggle_true emptyMask j rfl, extDeg_emptyMask]

private lemma exists_true_of_extDeg_pos {m : ℕ} (S : Fin m → Bool) (h : 0 < extDeg S) :
    ∃ i : Fin m, S i = true := by
  have hne : S ≠ emptyMask := by
    intro heq
    rw [heq, extDeg_emptyMask] at h
    exact Nat.lt_irrefl 0 h
  have hex : ∃ i : Fin m, S i ≠ emptyMask i := by
    by_contra hall
    apply hne
    funext i
    by_contra hi
    exact hall ⟨i, hi⟩
  rcases hex with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  cases hSi : S i
  · exact False.elim (hi (by simp [hSi, emptyMask]))
  · rfl

private lemma signPos_emptyMask {m : ℕ} (i : Fin m) :
    signPos emptyMask i = 0 := by
  simp [signPos, emptyMask]

private lemma signPos_toggle_true_of_lt {m : ℕ} (S : Fin m → Bool) {i j : Fin m}
    (hS : S i = false) (hij : i < j) :
    signPos (toggleMask S i true) j = signPos S j + 1 := by
  unfold signPos
  have hsplit :
      (∑ k : Fin m, if k < j ∧ toggleMask S i true k = true then 1 else 0) =
      (∑ k : Fin m, if k < j ∧ S k = true then 1 else 0) +
      (∑ k : Fin m, if k = i then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    by_cases hki : k = i
    · subst hki; simp [toggleMask, hS, hij]
    · simp [toggleMask, hki]
  rw [hsplit]
  simp

private lemma signPos_toggle_true_of_gt {m : ℕ} (S : Fin m → Bool) {i j : Fin m}
    (hij : j < i) :
    signPos (toggleMask S i true) j = signPos S j := by
  unfold signPos
  refine Finset.sum_congr rfl ?_
  intro k _
  by_cases hki : k = i
  · subst hki
    have hnot : ¬ (k < j) := Nat.not_lt.mpr (Nat.le_of_lt hij)
    simp [hnot]
  · simp [toggleMask, hki]

private lemma toggleMask_true_eq_singleton_iff {m : ℕ} (S : Fin m → Bool) (i j : Fin m)
    (hS : S i = false) :
    toggleMask S i true = singletonMask j ↔ S = emptyMask ∧ i = j := by
  constructor
  · intro h
    have hi : singletonMask j i = true := by
      rw [← h, toggleMask_self]
    have hij : i = j := by
      simpa [singletonMask] using hi
    subst hij
    refine ⟨?_, rfl⟩
    have hdeg : extDeg S = 0 := by
      have h1 := extDeg_toggle_true S i hS
      rw [h, extDeg_singletonMask] at h1
      omega
    exact (extDeg_eq_zero_iff S).mp hdeg
  · rintro ⟨rfl, rfl⟩
    exact toggleMask_empty_eq_singleton i

end MaskLemmas

section SumMasksLemmas

private lemma sumMasks_zero {A : Type*} [AddCommMonoid A] :
    ∀ {m : ℕ}, sumMasks (A := A) (m := m) (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by
      simp only [sumMasks, sumMasks_zero (m := m), add_zero]

private lemma sumMasks_add {A : Type*} [AddCommMonoid A] :
    ∀ {m : ℕ} (F G : (Fin m → Bool) → A),
      sumMasks (fun S => F S + G S) = sumMasks F + sumMasks G
  | 0, _, _ => rfl
  | m + 1, F, G => by
      simp only [sumMasks]
      rw [sumMasks_add (m := m), sumMasks_add (m := m)]
      rw [add_add_add_comm]

private lemma sumMasks_congr {A : Type*} [AddCommMonoid A] :
    ∀ {m : ℕ} {F G : (Fin m → Bool) → A}, (∀ S, F S = G S) → sumMasks F = sumMasks G
  | 0, _, _, h => h _
  | m + 1, _, _, h => by
      simp only [sumMasks]
      rw [sumMasks_congr (m := m) (fun S => h (Fin.snoc S false)),
          sumMasks_congr (m := m) (fun S => h (Fin.snoc S true))]

private lemma sumMasks_mul_left {A : Type*} [CommRing A] :
    ∀ {m : ℕ} (a : A) (F : (Fin m → Bool) → A),
      sumMasks (fun S => a * F S) = a * sumMasks F
  | 0, _, _ => rfl
  | m + 1, a, F => by
      simp only [sumMasks]
      rw [sumMasks_mul_left (m := m), sumMasks_mul_left (m := m), mul_add]

private lemma snoc_init_last {m : ℕ} (T : Fin (m + 1) → Bool) :
    Fin.snoc (fun i : Fin m => T i.castSucc) (T (Fin.last m)) = T := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [Fin.snoc]
  · intro i; simp [Fin.snoc]

private lemma sumMasks_eq_single {A : Type*} [AddCommMonoid A] :
    ∀ {m : ℕ} (T : Fin m → Bool) (F : (Fin m → Bool) → A),
      (∀ S, S ≠ T → F S = 0) → sumMasks F = F T
  | 0, T, F, _ => by
      have hT : (fun i : Fin 0 => Fin.elim0 i) = T := by funext i; exact Fin.elim0 i
      simp only [sumMasks, hT]
  | m + 1, T, F, h => by
      simp only [sumMasks]
      let T' : Fin m → Bool := fun i => T i.castSucc
      cases hlast : T (Fin.last m)
      · have htrue : sumMasks (fun S => F (Fin.snoc S true)) = 0 := by
          rw [sumMasks_congr (G := fun _ => 0)]
          · exact sumMasks_zero
          · intro S
            apply h
            intro heq
            have h1 := congrFun heq (Fin.last m)
            simp [Fin.snoc, hlast] at h1
        have hfalse : sumMasks (fun S => F (Fin.snoc S false)) = F (Fin.snoc T' false) := by
          apply sumMasks_eq_single (m := m) T'
          intro S hST
          apply h
          intro heq
          apply hST
          funext i
          have h1 := congrFun heq i.castSucc
          simpa [Fin.snoc, T'] using h1
        rw [htrue, add_zero, hfalse]
        have hsnoc : Fin.snoc T' false = T := by
          rw [← hlast]; exact snoc_init_last T
        rw [hsnoc]
      · have hfalse : sumMasks (fun S => F (Fin.snoc S false)) = 0 := by
          rw [sumMasks_congr (G := fun _ => 0)]
          · exact sumMasks_zero
          · intro S
            apply h
            intro heq
            have h1 := congrFun heq (Fin.last m)
            simp [Fin.snoc, hlast] at h1
        have htrue : sumMasks (fun S => F (Fin.snoc S true)) = F (Fin.snoc T' true) := by
          apply sumMasks_eq_single (m := m) T'
          intro S hST
          apply h
          intro heq
          apply hST
          funext i
          have h1 := congrFun heq i.castSucc
          simpa [Fin.snoc, T'] using h1
        rw [hfalse, zero_add, htrue]
        have hsnoc : Fin.snoc T' true = T := by
          rw [← hlast]; exact snoc_init_last T
        rw [hsnoc]

private lemma sumMasks_map_add {A : Type*} [CommRing A] {m : ℕ}
    (D : ((Fin m → Bool) → A) → ((Fin m → Bool) → A))
    (hadd : ∀ f g, D (fun S => f S + g S) = fun S => D f S + D g S) :
    ∀ {k : ℕ} (F : (Fin k → Bool) → (Fin m → Bool) → A) (U : Fin m → Bool),
      D (fun S => sumMasks (fun T => F T S)) U = sumMasks (fun T => D (F T) U)
  | 0, _, _ => rfl
  | k + 1, F, U => by
      simp only [sumMasks]
      have h := congrFun (hadd (fun S => sumMasks (fun T => F (Fin.snoc T false) S))
                               (fun S => sumMasks (fun T => F (Fin.snoc T true) S))) U
      rw [h, sumMasks_map_add D hadd (k := k), sumMasks_map_add D hadd (k := k)]

private lemma fun_eq_sumMasks_basis {A : Type*} [CommRing A] {m : ℕ}
    (f : (Fin m → Bool) → A) :
    f = fun U => sumMasks (fun S => f S * basisElem S U) := by
  funext U
  symm
  rw [sumMasks_eq_single U]
  · simp [basisElem]
  · intro S hSU
    have hne : U ≠ S := hSU.symm
    simp [basisElem, hne]

end SumMasksLemmas

section LinearAndBasicKoszul

private lemma koszulDiff_zero {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) :
    koszulDiff x (fun _ => 0) = fun _ => 0 := by
  funext S
  simp [koszulDiff]

private lemma koszulDiff_add {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (f g : (Fin m → Bool) → A) :
    koszulDiff x (fun S => f S + g S) = fun S => koszulDiff x f S + koszulDiff x g S := by
  funext S
  unfold koszulDiff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : S i = false
  · simp [h, mul_add]
  · simp [h]

private lemma koszulDiff_sub {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (f g : (Fin m → Bool) → A) :
    koszulDiff x (fun S => f S - g S) = fun S => koszulDiff x f S - koszulDiff x g S := by
  funext S
  unfold koszulDiff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : S i = false
  · simp [h, mul_sub]
  · simp [h]

private lemma koszulDiff_smul {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (a : A) (f : (Fin m → Bool) → A) :
    koszulDiff x (fun S => a * f S) = fun S => a * koszulDiff x f S := by
  funext S
  unfold koszulDiff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : S i = false
  · simp [h, mul_left_comm]
  · simp [h]

private lemma koszulDiff_scalarElem {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (a : A) :
    koszulDiff x (scalarElem a) = 0 := by
  funext S
  unfold koszulDiff
  refine Finset.sum_eq_zero ?_
  intro i _
  by_cases h : S i = false
  · simp [h, scalarElem, toggleMask_true_ne_empty]
  · simp [h]

private lemma koszulDiff_basis_empty {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) :
    koszulDiff x (basisElem emptyMask) = 0 := by
  have heq : basisElem (A := A) (m := m) emptyMask = scalarElem 1 := rfl
  rw [heq]
  exact koszulDiff_scalarElem x 1

private lemma koszulDiff_basis_singleton {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (j : Fin m) :
    koszulDiff x (basisElem (singletonMask j)) = scalarElem (x j) := by
  funext S
  by_cases hS : S = emptyMask
  · subst hS
    unfold koszulDiff
    rw [Finset.sum_eq_single j]
    · simp [emptyMask, signPos_emptyMask, koszulSign_zero, toggleMask_empty_eq_singleton,
            basisElem, scalarElem]
    · intro i _ hij
      have hne : toggleMask emptyMask i true ≠ singletonMask j := by
        rw [toggleMask_empty_eq_singleton]
        intro heq
        exact hij (singletonMask_injective heq)
      simp [emptyMask, basisElem, hne]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · unfold koszulDiff
    have h0 : scalarElem (x j) S = 0 := by simp [scalarElem, hS]
    rw [h0]
    refine Finset.sum_eq_zero ?_
    intro i _
    by_cases hSi : S i = false
    · have hne : toggleMask S i true ≠ singletonMask j := by
        intro heq
        exact hS ((toggleMask_true_eq_singleton_iff S i j hSi).mp heq).1
      simp [hSi, basisElem, hne]
    · simp [hSi]

private lemma koszulDiff_homog_zero {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (f : (Fin m → Bool) → A) (hf : isHomog 0 f) :
    koszulDiff x f = 0 := by
  funext S
  unfold koszulDiff
  refine Finset.sum_eq_zero ?_
  intro i _
  by_cases hSi : S i = false
  · have hdeg : extDeg (toggleMask S i true) ≠ 0 := by
      rw [extDeg_toggle_true S i hSi]
      omega
    simp [hSi, hf _ hdeg]
  · simp [hSi]

private lemma koszulDiff_homog_succ {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (f : (Fin m → Bool) → A) (q : ℕ) (hf : isHomog (q + 1) f) :
    isHomog q (koszulDiff x f) := by
  intro S hS
  unfold koszulDiff
  refine Finset.sum_eq_zero ?_
  intro i _
  by_cases hSi : S i = false
  · have hdeg : extDeg (toggleMask S i true) ≠ q + 1 := by
      rw [extDeg_toggle_true S i hSi]
      omega
    simp [hSi, hf _ hdeg]
  · simp [hSi]

end LinearAndBasicKoszul

section Part1Transgression

private lemma vec_eq_sum_charBasis {m : ℕ} (v : Fin m → ℤ) (i : Fin m) :
    v i = ∑ j : Fin m, v j * charBasis j i := by
  symm
  rw [Finset.sum_eq_single i]
  · simp [charBasis]
  · intro j _ hji
    have hij : i ≠ j := hji.symm
    simp [charBasis, hij]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma qStar_sum {m r : ℕ}
    (qStar : (Fin m → ℤ) → (Fin r → ℤ))
    (hadd : ∀ v w, qStar (fun j => v j + w j) = fun a => qStar v a + qStar w a)
    (hsmul : ∀ (c : ℤ) v, qStar (fun j => c * v j) = fun a => c * qStar v a) :
    ∀ (s : Finset (Fin m)) (v : Fin m → ℤ) (a : Fin r),
      qStar (fun i => ∑ j ∈ s, v j * charBasis j i) a =
      ∑ j ∈ s, v j * qStar (charBasis j) a := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro v a
    have h0 : qStar (fun _ => 0) = fun _ => 0 := by
      have h := hsmul 0 (fun _ => 0)
      simpa using h
    simp [h0]
  · intro j s hjs ih v a
    have hfun : (fun i => ∑ k ∈ insert j s, v k * charBasis k i) =
        fun i => v j * charBasis j i + ∑ k ∈ s, v k * charBasis k i := by
      funext i
      exact Finset.sum_insert hjs
    rw [hfun, hadd, hsmul]
    dsimp only
    rw [ih, Finset.sum_insert hjs]

private lemma part1_transgression {A : Type*} [CommRing A] {m r k : ℕ}
    (qStar : (Fin m → ℤ) → (Fin r → ℤ))
    (iStar : (Fin r → ℤ) → (Fin k → ℤ))
    (t : Fin r → A)
    (hadd : ∀ v w, qStar (fun j => v j + w j) = fun a => qStar v a + qStar w a)
    (hsmul : ∀ (c : ℤ) v, qStar (fun j => c * v j) = fun a => c * qStar v a)
    (hexact : ∀ χ : Fin r → ℤ, iStar χ = 0 ↔ ∃ v : Fin m → ℤ, qStar v = χ) :
    (∀ j : Fin m, koszulDiff (transgressionImages qStar t) (basisElem (singletonMask j)) =
        scalarElem (transgressionImages qStar t j)) ∧
    (∀ a : A, koszulDiff (transgressionImages qStar t) (scalarElem a) = 0) ∧
    (∀ χ : Fin r → ℤ, iStar χ = 0 → inIdeal (transgressionImages qStar t) (evalChar t χ)) ∧
    (∀ j : Fin m, iStar (qStar (charBasis j)) = 0) := by
  refine ⟨fun j => koszulDiff_basis_singleton _ j,
          fun a => koszulDiff_scalarElem _ a, ?_, ?_⟩
  · intro χ hχ
    rcases (hexact χ).mp hχ with ⟨v, hv⟩
    refine ⟨fun j => (v j : A), ?_⟩
    unfold evalChar transgressionImages
    have hχeq : ∀ a : Fin r, χ a = ∑ j : Fin m, v j * qStar (charBasis j) a := by
      intro a
      rw [← hv]
      have hv_eq : v = fun i => ∑ j : Fin m, v j * charBasis j i := by
        funext i; exact vec_eq_sum_charBasis v i
      conv_lhs => rw [hv_eq]
      exact qStar_sum qStar hadd hsmul Finset.univ v a
    calc ∑ a : Fin r, (χ a : A) * t a
        = ∑ a : Fin r, ((∑ j : Fin m, v j * qStar (charBasis j) a : ℤ) : A) * t a := by
            refine Finset.sum_congr rfl ?_
            intro a _; rw [hχeq a]
      _ = ∑ a : Fin r, (∑ j : Fin m, (v j : A) * (qStar (charBasis j) a : A)) * t a := by
            refine Finset.sum_congr rfl ?_
            intro a _
            rw [Int.cast_sum]
            congr 1
            refine Finset.sum_congr rfl ?_
            intro j _; rw [Int.cast_mul]
      _ = ∑ a : Fin r, ∑ j : Fin m, (v j : A) * ((qStar (charBasis j) a : A) * t a) := by
            refine Finset.sum_congr rfl ?_
            intro a _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro j _; rw [mul_assoc]
      _ = ∑ j : Fin m, ∑ a : Fin r, (v j : A) * ((qStar (charBasis j) a : A) * t a) :=
            Finset.sum_comm
      _ = ∑ j : Fin m, (v j : A) * ∑ a : Fin r, (qStar (charBasis j) a : A) * t a := by
            refine Finset.sum_congr rfl ?_
            intro j _; rw [← Finset.mul_sum]
  · intro j
    exact (hexact (qStar (charBasis j))).mpr ⟨charBasis j, rfl⟩

end Part1Transgression

section Part2DiffSq

private lemma sum_antisymm_eq_zero {A : Type*} [CommRing A] {m : ℕ}
    (T : Fin m → Fin m → A)
    (hdiag : ∀ i, T i i = 0)
    (hanti : ∀ i j, T i j + T j i = 0) :
    ∑ i : Fin m, ∑ j : Fin m, T i j = 0 := by
  have hsplit : ∀ i : Fin m,
      (∑ j : Fin m, T i j) =
      (∑ j : Fin m, if i < j then T i j else 0) +
      (∑ j : Fin m, if j < i then T i j else 0) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ (j < i) := Nat.not_lt.mpr (Nat.le_of_lt hij)
      simp [hij, hnot]
    · simp [hdiag i]
    · have hnot : ¬ (i < j) := Nat.not_lt.mpr (Nat.le_of_lt hji)
      simp [hji, hnot]
  calc ∑ i : Fin m, ∑ j : Fin m, T i j
      = ∑ i : Fin m, ((∑ j : Fin m, if i < j then T i j else 0) +
                      (∑ j : Fin m, if j < i then T i j else 0)) := by
          refine Finset.sum_congr rfl ?_; intro i _; exact hsplit i
    _ = (∑ i : Fin m, ∑ j : Fin m, if i < j then T i j else 0) +
        (∑ i : Fin m, ∑ j : Fin m, if j < i then T i j else 0) := Finset.sum_add_distrib
    _ = (∑ i : Fin m, ∑ j : Fin m, if i < j then T i j else 0) +
        (∑ j : Fin m, ∑ i : Fin m, if j < i then T i j else 0) := by
          congr 1; exact Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin m,
          ((if i < j then T i j else 0) + (if i < j then T j i else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [← Finset.sum_add_distrib]
    _ = 0 := by
          refine Finset.sum_eq_zero ?_
          intro i _
          refine Finset.sum_eq_zero ?_
          intro j _
          by_cases hij : i < j
          · simp [hij, hanti i j]
          · simp [hij]

private lemma koszulDiff_sq {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (f : (Fin m → Bool) → A) :
    koszulDiff x (koszulDiff x f) = 0 := by
  funext S
  let T : Fin m → Fin m → A := fun i j =>
    if S i = false ∧ S j = false ∧ i ≠ j then
      koszulSign (signPos S i) * koszulSign (signPos (toggleMask S i true) j) *
      (x i * x j) * f (toggleMask (toggleMask S i true) j true)
    else 0
  have hrew : koszulDiff x (koszulDiff x f) S = ∑ i : Fin m, ∑ j : Fin m, T i j := by
    unfold koszulDiff
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hSi : S i = false
    · simp only [hSi, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hij : i = j
      · subst hij
        simp [T, toggleMask_self]
      · have hji : j ≠ i := Ne.symm hij
        by_cases hSj : S j = false
        · have hcond : S i = false ∧ S j = false ∧ i ≠ j := ⟨hSi, hSj, hij⟩
          simp only [T, if_pos hcond, toggleMask_ne S hji true, hSj, ↓reduceIte]
          rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
          congr 1
          rw [← mul_assoc (x i), mul_comm (x i) (koszulSign _), mul_assoc, mul_assoc]
        · simp [T, hSi, hSj, toggleMask_ne S hji true]
    · simp [T, hSi]
  rw [hrew]
  refine sum_antisymm_eq_zero T ?_ ?_
  · intro i; simp [T]
  · intro i j
    by_cases hcond : S i = false ∧ S j = false ∧ i ≠ j
    · rcases hcond with ⟨hSi, hSj, hij⟩
      have hji : j ≠ i := Ne.symm hij
      have hcond1 : S i = false ∧ S j = false ∧ i ≠ j := ⟨hSi, hSj, hij⟩
      have hcond2 : S j = false ∧ S i = false ∧ j ≠ i := ⟨hSj, hSi, hji⟩
      have hcomm : toggleMask (toggleMask S i true) j true =
          toggleMask (toggleMask S j true) i true := toggleMask_comm S hij true true
      simp only [T, if_pos hcond1, if_pos hcond2, hcomm]
      have hsign :
          koszulSign (A := A) (signPos S i) * koszulSign (signPos (toggleMask S i true) j) +
          koszulSign (signPos S j) * koszulSign (signPos (toggleMask S j true) i) = 0 := by
        rcases lt_trichotomy i j with hlt | heq | hgt
        · rw [signPos_toggle_true_of_lt S hSi hlt, signPos_toggle_true_of_gt S hlt,
              koszulSign_succ, mul_neg, mul_comm (koszulSign (signPos S j)), neg_add_cancel]
        · exact False.elim (hij heq)
        · rw [signPos_toggle_true_of_gt S hgt, signPos_toggle_true_of_lt S hSj hgt,
              koszulSign_succ, mul_neg, mul_comm (koszulSign (signPos S j)), add_neg_cancel]
      calc koszulSign (signPos S i) * koszulSign (signPos (toggleMask S i true) j) *
            (x i * x j) * f (toggleMask (toggleMask S j true) i true) +
          koszulSign (signPos S j) * koszulSign (signPos (toggleMask S j true) i) *
            (x j * x i) * f (toggleMask (toggleMask S j true) i true)
          = (koszulSign (signPos S i) * koszulSign (signPos (toggleMask S i true) j) +
             koszulSign (signPos S j) * koszulSign (signPos (toggleMask S j true) i)) *
            (x i * x j) * f (toggleMask (toggleMask S j true) i true) := by
              rw [mul_comm (x j) (x i), add_mul, add_mul]
        _ = 0 := by rw [hsign, zero_mul, zero_mul]
    · have hcond' : ¬ (S j = false ∧ S i = false ∧ j ≠ i) := by
        rintro ⟨hSj, hSi, hji⟩
        exact hcond ⟨hSi, hSj, Ne.symm hji⟩
      simp only [T, if_neg hcond, if_neg hcond', add_zero]

end Part2DiffSq

section Part3LeibnizAndUniqueness

private def unionMask {m : ℕ} (S T : Fin m → Bool) : Fin m → Bool :=
  fun i => S i || T i

private lemma wedge_zero_left {A : Type*} [CommRing A] {m : ℕ}
    (g : (Fin m → Bool) → A) (U : Fin m → Bool) :
    wedge (fun _ => 0) g U = 0 := by
  unfold wedge
  rw [sumMasks_congr (G := fun _ => 0)]
  · exact sumMasks_zero
  · intro S
    by_cases h : ∀ i : Fin m, S i = true → U i = true
    · rw [if_pos h]; simp
    · rw [if_neg h]

private lemma wedge_zero_right {A : Type*} [CommRing A] {m : ℕ}
    (f : (Fin m → Bool) → A) (U : Fin m → Bool) :
    wedge f (fun _ => 0) U = 0 := by
  unfold wedge
  rw [sumMasks_congr (G := fun _ => 0)]
  · exact sumMasks_zero
  · intro S
    by_cases h : ∀ i : Fin m, S i = true → U i = true
    · rw [if_pos h]; simp
    · rw [if_neg h]

private lemma wedge_add_left {A : Type*} [CommRing A] {m : ℕ}
    (f1 f2 g : (Fin m → Bool) → A) (U : Fin m → Bool) :
    wedge (fun S => f1 S + f2 S) g U = wedge f1 g U + wedge f2 g U := by
  unfold wedge
  rw [← sumMasks_add]
  refine sumMasks_congr ?_
  intro S
  by_cases h : ∀ i : Fin m, S i = true → U i = true
  · rw [if_pos h, if_pos h, if_pos h, mul_add, add_mul]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

private lemma wedge_add_right {A : Type*} [CommRing A] {m : ℕ}
    (f g1 g2 : (Fin m → Bool) → A) (U : Fin m → Bool) :
    wedge f (fun S => g1 S + g2 S) U = wedge f g1 U + wedge f g2 U := by
  unfold wedge
  rw [← sumMasks_add]
  refine sumMasks_congr ?_
  intro S
  by_cases h : ∀ i : Fin m, S i = true → U i = true
  · rw [if_pos h, if_pos h, if_pos h, mul_add]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

private lemma wedge_smul_left {A : Type*} [CommRing A] {m : ℕ}
    (a : A) (f g : (Fin m → Bool) → A) (U : Fin m → Bool) :
    wedge (fun S => a * f S) g U = a * wedge f g U := by
  unfold wedge
  rw [← sumMasks_mul_left]
  refine sumMasks_congr ?_
  intro S
  by_cases h : ∀ i : Fin m, S i = true → U i = true
  · rw [if_pos h, if_pos h, mul_left_comm (koszulSign _), mul_assoc]
  · rw [if_neg h, if_neg h, mul_zero]

private lemma wedge_smul_right {A : Type*} [CommRing A] {m : ℕ}
    (a : A) (f g : (Fin m → Bool) → A) (U : Fin m → Bool) :
    wedge f (fun S => a * g S) U = a * wedge f g U := by
  unfold wedge
  rw [← sumMasks_mul_left]
  refine sumMasks_congr ?_
  intro S
  by_cases h : ∀ i : Fin m, S i = true → U i = true
  · rw [if_pos h, if_pos h, mul_left_comm (koszulSign _ * f S)]
  · rw [if_neg h, if_neg h, mul_zero]

private lemma wedge_sum_fin_left {A : Type*} [CommRing A] {m k : ℕ}
    (s : Finset (Fin k)) (F : Fin k → (Fin m → Bool) → A) (g : (Fin m → Bool) → A)
    (U : Fin m → Bool) :
    wedge (fun S => ∑ i ∈ s, F i S) g U = ∑ i ∈ s, wedge (F i) g U := by
  refine Finset.induction_on s ?_ ?_
  · simpa using wedge_zero_left g U
  · intro i s his ih
    have hfun : (fun S => ∑ j ∈ insert i s, F j S) =
        fun S => F i S + ∑ j ∈ s, F j S := by
      funext S; exact Finset.sum_insert his
    rw [hfun, wedge_add_left, ih, Finset.sum_insert his]

private lemma wedge_sum_fin_right {A : Type*} [CommRing A] {m k : ℕ}
    (s : Finset (Fin k)) (f : (Fin m → Bool) → A) (G : Fin k → (Fin m → Bool) → A)
    (U : Fin m → Bool) :
    wedge f (fun S => ∑ i ∈ s, G i S) U = ∑ i ∈ s, wedge f (G i) U := by
  refine Finset.induction_on s ?_ ?_
  · simpa using wedge_zero_right f U
  · intro i s his ih
    have hfun : (fun S => ∑ j ∈ insert i s, G j S) =
        fun S => G i S + ∑ j ∈ s, G j S := by
      funext S; exact Finset.sum_insert his
    rw [hfun, wedge_add_right, ih, Finset.sum_insert his]

private lemma wedge_sumMasks_left {A : Type*} [CommRing A] {m : ℕ} :
    ∀ {k : ℕ} (F : (Fin k → Bool) → (Fin m → Bool) → A) (g : (Fin m → Bool) → A) (U : Fin m → Bool),
      wedge (fun S => sumMasks (fun T => F T S)) g U = sumMasks (fun T => wedge (F T) g U)
  | 0, _, _, _ => rfl
  | k + 1, F, g, U => by
      simp only [sumMasks]
      rw [wedge_add_left, wedge_sumMasks_left (k := k), wedge_sumMasks_left (k := k)]

private lemma wedge_sumMasks_right {A : Type*} [CommRing A] {m : ℕ} :
    ∀ {k : ℕ} (f : (Fin m → Bool) → A) (G : (Fin k → Bool) → (Fin m → Bool) → A) (U : Fin m → Bool),
      wedge f (fun S => sumMasks (fun T => G T S)) U = sumMasks (fun T => wedge f (G T) U)
  | 0, _, _, _ => rfl
  | k + 1, f, G, U => by
      simp only [sumMasks]
      rw [wedge_add_right, wedge_sumMasks_right (k := k), wedge_sumMasks_right (k := k)]

private lemma koszulDiff_sumMasks {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) :
    ∀ {k : ℕ} (F : (Fin k → Bool) → (Fin m → Bool) → A) (U : Fin m → Bool),
      koszulDiff x (fun S => sumMasks (fun T => F T S)) U =
      sumMasks (fun T => koszulDiff x (F T) U)
  | 0, _, _ => rfl
  | k + 1, F, U => by
      simp only [sumMasks]
      have h := congrFun (koszulDiff_add x (fun S => sumMasks (fun T => F (Fin.snoc T false) S))
                                           (fun S => sumMasks (fun T => F (Fin.snoc T true) S))) U
      rw [h, koszulDiff_sumMasks x (k := k), koszulDiff_sumMasks x (k := k)]

private lemma diffMask_union_of_disjoint {m : ℕ} (S T : Fin m → Bool)
    (hdisj : ∀ i, ¬(S i = true ∧ T i = true)) :
    diffMask (unionMask S T) S = T := by
  funext i
  cases hSi : S i <;> cases hTi : T i
  · simp [diffMask, unionMask, hSi, hTi]
  · simp [diffMask, unionMask, hSi, hTi]
  · simp [diffMask, unionMask, hSi, hTi]
  · exact False.elim (hdisj i ⟨hSi, hTi⟩)

private lemma wedge_basisElem {A : Type*} [CommRing A] {m : ℕ}
    (S T U : Fin m → Bool) :
    wedge (A := A) (basisElem S) (basisElem T) U =
    if (∀ i, ¬(S i = true ∧ T i = true)) ∧ U = unionMask S T then
      koszulSign (invCount S T)
    else 0 := by
  unfold wedge
  rw [sumMasks_eq_single S]
  · by_cases hsub : ∀ i : Fin m, S i = true → U i = true
    · rw [if_pos hsub]
      simp only [basisElem, ↓reduceIte, mul_one]
      by_cases hT : diffMask U S = T
      · have hdisj : ∀ i, ¬(S i = true ∧ T i = true) := by
          intro i ⟨hSi, hTi⟩
          rw [← hT] at hTi
          simp [diffMask, hSi] at hTi
        have hU : U = unionMask S T := by
          funext i
          rw [← hT]
          cases hSi : S i <;> cases hUi : U i
          · simp [unionMask, diffMask, hSi, hUi]
          · simp [unionMask, diffMask, hSi, hUi]
          · exact False.elim (by have := hsub i hSi; rw [hUi] at this; exact Bool.false_ne_true this)
          · simp [unionMask, diffMask, hSi, hUi]
        rw [if_pos hT, if_pos ⟨hdisj, hU⟩, hT, mul_one]
      · have hnot : ¬ ((∀ i, ¬(S i = true ∧ T i = true)) ∧ U = unionMask S T) := by
          rintro ⟨hdisj, rfl⟩
          exact hT (diffMask_union_of_disjoint S T hdisj)
        rw [if_neg hT, if_neg hnot, mul_zero]
    · have hnot : ¬ ((∀ i, ¬(S i = true ∧ T i = true)) ∧ U = unionMask S T) := by
        rintro ⟨_, rfl⟩
        apply hsub
        intro i hSi
        simp [unionMask, hSi]
      rw [if_neg hsub, if_neg hnot]
  · intro S' hS'
    by_cases hsub : ∀ i : Fin m, S' i = true → U i = true
    · rw [if_pos hsub]
      simp [basisElem, hS']
    · rw [if_neg hsub]

private lemma wedge_basis_singleton_left {A : Type*} [CommRing A] {m : ℕ}
    (i : Fin m) (S' : Fin m → Bool) (hS' : S' i = false) :
    wedge (A := A) (basisElem (singletonMask i)) (basisElem S') =
    fun U => koszulSign (invCount (singletonMask i) S') * basisElem (toggleMask S' i true) U := by
  funext U
  rw [wedge_basisElem]
  have hdisj : ∀ j, ¬(singletonMask i j = true ∧ S' j = true) := by
    intro j ⟨h1, h2⟩
    have hji : j = i := by simpa [singletonMask] using h1
    subst hji
    rw [hS'] at h2
    exact Bool.false_ne_true h2
  have hunion : unionMask (singletonMask i) S' = toggleMask S' i true := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [unionMask, singletonMask, toggleMask]
    · simp [unionMask, singletonMask, toggleMask, hji]
  rw [hunion]
  by_cases hU : U = toggleMask S' i true
  · rw [if_pos ⟨hdisj, hU⟩]; simp [basisElem, hU]
  · have hnot : ¬ ((∀ j, ¬(singletonMask i j = true ∧ S' j = true)) ∧ U = toggleMask S' i true) :=
      fun h => hU h.2
    rw [if_neg hnot]; simp [basisElem, hU]

private lemma invCount_toggle_left {m : ℕ} (S' T : Fin m → Bool) (i : Fin m) (hS' : S' i = false) :
    invCount (toggleMask S' i true) T = invCount S' T + signPos T i := by
  unfold invCount signPos
  have hrew :
      (∑ a : Fin m, ∑ b : Fin m, if toggleMask S' i true a = true ∧ T b = true ∧ b < a then 1 else 0) =
      (∑ a : Fin m, ((∑ b : Fin m, if S' a = true ∧ T b = true ∧ b < a then 1 else 0) +
                     (if a = i then ∑ b : Fin m, if b < i ∧ T b = true then 1 else 0 else 0))) := by
    refine Finset.sum_congr rfl ?_
    intro a _
    by_cases hai : a = i
    · subst hai
      simp only [toggleMask, ↓reduceIte, hS', Bool.false_eq_true, false_and, Finset.sum_const_zero,
                 zero_add]
      refine Finset.sum_congr rfl ?_
      intro b _
      by_cases hb : b < a ∧ T b = true
      · simp [hb.1, hb.2]
      · have hb' : ¬(T b = true ∧ b < a) := fun h => hb ⟨h.2, h.1⟩
        simp [hb, hb']
    · simp [toggleMask, hai]
  rw [hrew, Finset.sum_add_distrib]
  simp

private lemma invCount_toggle_right {m : ℕ} (S T' : Fin m → Bool) (i : Fin m) (hT' : T' i = false) :
    invCount S (toggleMask T' i true) =
    invCount S T' + ∑ j : Fin m, if S j = true ∧ i < j then 1 else 0 := by
  unfold invCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _
  have hinner :
      (∑ b : Fin m, if S a = true ∧ toggleMask T' i true b = true ∧ b < a then 1 else 0) =
      (∑ b : Fin m, if S a = true ∧ T' b = true ∧ b < a then 1 else 0) +
      (∑ b : Fin m, if b = i ∧ S a = true ∧ i < a then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro b _
    by_cases hbi : b = i
    · subst hbi
      by_cases hcond : S a = true ∧ b < a
      · simp [toggleMask, hT', hcond]
      · simp [toggleMask, hT', hcond]
    · simp [toggleMask, hbi]
  rw [hinner]
  congr 1
  by_cases hcond : S a = true ∧ i < a
  · rw [Finset.sum_eq_single i]
    · simp [hcond]
    · intro b _ hbi; simp [hbi]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · simp [hcond]

private lemma signPos_union_of_disjoint {m : ℕ} (S T : Fin m → Bool) (i : Fin m)
    (hdisj : ∀ j, ¬(S j = true ∧ T j = true)) :
    signPos (unionMask S T) i = signPos S i + signPos T i := by
  unfold signPos
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  cases hSj : S j <;> cases hTj : T j
  · simp [unionMask, hSj, hTj]
  · simp [unionMask, hSj, hTj]
  · simp [unionMask, hSj, hTj]
  · exact False.elim (hdisj j ⟨hSj, hTj⟩)

private lemma extDeg_split_at_false {m : ℕ} (S : Fin m → Bool) (i : Fin m) (hS : S i = false) :
    (∑ j : Fin m, if S j = true ∧ i < j then 1 else 0) + signPos S i = extDeg S := by
  unfold signPos extDeg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hnot : ¬ (i < j) := Nat.not_lt.mpr (Nat.le_of_lt hji)
    cases hSj : S j <;> simp [hji, hnot]
  · simp [hS]
  · have hnot : ¬ (j < i) := Nat.not_lt.mpr (Nat.le_of_lt hij)
    cases hSj : S j <;> simp [hij, hnot]

private lemma koszulDiff_basisElem_eq_sum {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Fin m → Bool) :
    koszulDiff x (basisElem S) =
    fun V => ∑ i : Fin m, if S i = true then
      (koszulSign (signPos (toggleMask S i false) i) * x i) *
        basisElem (toggleMask S i false) V
    else 0 := by
  funext V
  unfold koszulDiff
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hSi : S i = true
  · by_cases hV : V = toggleMask S i false
    · subst hV
      have h1 : toggleMask (toggleMask S i false) i true = S := by
        rw [toggleMask_overwrite, ← hSi, toggleMask_eq_self]
      simp [hSi, toggleMask_self, h1, basisElem]
    · have hnot : ¬ (V i = false ∧ toggleMask V i true = S) := by
        rintro ⟨hVi, heq⟩
        apply hV
        rw [← heq, toggleMask_overwrite, ← hVi, toggleMask_eq_self]
      by_cases hVi : V i = false
      · have hne : toggleMask V i true ≠ S := fun heq => hnot ⟨hVi, heq⟩
        simp [hSi, hVi, hne, hV, basisElem]
      · simp [hSi, hVi, hV, basisElem]
  · by_cases hVi : V i = false
    · have hne : toggleMask V i true ≠ S := by
        intro heq
        have := congrFun heq i
        simp [toggleMask] at this
        exact hSi this
      simp [hSi, hVi, hne, basisElem]
    · simp [hSi, hVi]

private lemma leibniz_basisElem {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S T : Fin m → Bool) :
    koszulDiff x (wedge (basisElem S) (basisElem T)) =
    fun U =>
      wedge (koszulDiff x (basisElem S)) (basisElem T) U +
      koszulSign (extDeg S) * wedge (basisElem S) (koszulDiff x (basisElem T)) U := by
  funext U
  rw [koszulDiff_basisElem_eq_sum x S, koszulDiff_basisElem_eq_sum x T]
  rw [wedge_sum_fin_left, wedge_sum_fin_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  by_cases hdisj : ∀ j, ¬(S j = true ∧ T j = true)
  · -- Case 1: S and T are disjoint
    have hfun : wedge (A := A) (basisElem S) (basisElem T) =
        fun V => koszulSign (invCount S T) * basisElem (unionMask S T) V := by
      funext V
      rw [wedge_basisElem]
      by_cases hV : V = unionMask S T
      · rw [if_pos ⟨hdisj, hV⟩]; simp [basisElem, hV]
      · have hnot : ¬ ((∀ i, ¬(S i = true ∧ T i = true)) ∧ V = unionMask S T) := fun h => hV h.2
        rw [if_neg hnot]; simp [basisElem, hV]
    rw [hfun, koszulDiff_smul]
    dsimp only
    rw [koszulDiff_basisElem_eq_sum x (unionMask S T), Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    cases hSi : S i <;> cases hTi : T i
    · simp [unionMask, hSi, hTi, wedge_zero_left, wedge_zero_right]
    · -- i ∈ T, i ∉ S
      have hdisj' : ∀ j, ¬(S j = true ∧ toggleMask T i false j = true) := by
        intro j ⟨h1, h2⟩
        by_cases hji : j = i
        · subst hji; simp [toggleMask] at h2
        · simp [toggleMask, hji] at h2; exact hdisj j ⟨h1, h2⟩
      have hunion' : toggleMask (unionMask S T) i false = unionMask S (toggleMask T i false) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [toggleMask, unionMask, hSi]
        · simp [toggleMask, unionMask, hji]
      simp only [unionMask, hSi, hTi, Bool.false_or, ↓reduceIte, Bool.false_eq_true,
                 wedge_zero_left, zero_add, wedge_smul_right, wedge_basisElem, hunion']
      by_cases hU : U = unionMask S (toggleMask T i false)
      · rw [if_pos ⟨hdisj', hU⟩]
        simp only [basisElem, hU, ↓reduceIte, mul_one]
        have hT_eq : toggleMask (toggleMask T i false) i true = T := by
          rw [toggleMask_overwrite, ← hTi, toggleMask_eq_self]
        have hinv : invCount S T = invCount S (toggleMask T i false) +
            ∑ j : Fin m, if S j = true ∧ i < j then 1 else 0 := by
          conv_lhs => rw [← hT_eq]
          exact invCount_toggle_right S (toggleMask T i false) i (toggleMask_self T i false)
        have hpos : signPos (unionMask S (toggleMask T i false)) i =
            signPos S i + signPos (toggleMask T i false) i :=
          signPos_union_of_disjoint S (toggleMask T i false) i hdisj'
        have hsplit := extDeg_split_at_false S i hSi
        have hsign :
            koszulSign (A := A) (invCount S T) *
              koszulSign (signPos (unionMask S (toggleMask T i false)) i) =
            koszulSign (extDeg S) *
              (koszulSign (signPos (toggleMask T i false) i) *
               koszulSign (invCount S (toggleMask T i false))) := by
          rw [← koszulSign_add, ← koszulSign_add, ← koszulSign_add, hinv, hpos]
          congr 1
          omega
        calc koszulSign (invCount S T) *
              (koszulSign (signPos (unionMask S (toggleMask T i false)) i) * x i)
            = (koszulSign (invCount S T) *
               koszulSign (signPos (unionMask S (toggleMask T i false)) i)) * x i := by
                rw [mul_assoc]
          _ = (koszulSign (extDeg S) *
               (koszulSign (signPos (toggleMask T i false) i) *
                koszulSign (invCount S (toggleMask T i false)))) * x i := by rw [hsign]
          _ = koszulSign (extDeg S) *
              (koszulSign (signPos (toggleMask T i false) i) * x i *
               koszulSign (invCount S (toggleMask T i false))) := by
                rw [mul_assoc, mul_assoc, mul_comm (koszulSign (invCount S (toggleMask T i false))) (x i),
                    ← mul_assoc (koszulSign (signPos (toggleMask T i false) i))]
      · have hnot : ¬ ((∀ j, ¬(S j = true ∧ toggleMask T i false j = true)) ∧
            U = unionMask S (toggleMask T i false)) := fun h => hU h.2
        rw [if_neg hnot]
        simp [basisElem, hU]
    · -- i ∈ S, i ∉ T
      have hdisj' : ∀ j, ¬(toggleMask S i false j = true ∧ T j = true) := by
        intro j ⟨h1, h2⟩
        by_cases hji : j = i
        · subst hji; simp [toggleMask] at h1
        · simp [toggleMask, hji] at h1; exact hdisj j ⟨h1, h2⟩
      have hunion' : toggleMask (unionMask S T) i false = unionMask (toggleMask S i false) T := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [toggleMask, unionMask, hTi]
        · simp [toggleMask, unionMask, hji]
      simp only [unionMask, hSi, hTi, Bool.true_or, ↓reduceIte, Bool.false_eq_true,
                 wedge_zero_right, mul_zero, add_zero, wedge_smul_left, wedge_basisElem, hunion']
      by_cases hU : U = unionMask (toggleMask S i false) T
      · rw [if_pos ⟨hdisj', hU⟩]
        simp only [basisElem, hU, ↓reduceIte, mul_one]
        have hS_eq : toggleMask (toggleMask S i false) i true = S := by
          rw [toggleMask_overwrite, ← hSi, toggleMask_eq_self]
        have hinv : invCount S T = invCount (toggleMask S i false) T + signPos T i := by
          conv_lhs => rw [← hS_eq]
          exact invCount_toggle_left (toggleMask S i false) T i (toggleMask_self S i false)
        have hpos : signPos (unionMask (toggleMask S i false) T) i =
            signPos (toggleMask S i false) i + signPos T i :=
          signPos_union_of_disjoint (toggleMask S i false) T i hdisj'
        have hsign :
            koszulSign (A := A) (invCount S T) *
              koszulSign (signPos (unionMask (toggleMask S i false) T) i) =
            koszulSign (signPos (toggleMask S i false) i) *
              koszulSign (invCount (toggleMask S i false) T) := by
          rw [← koszulSign_add, ← koszulSign_add, hinv, hpos]
          have hmod :
              (invCount (toggleMask S i false) T + signPos T i +
                (signPos (toggleMask S i false) i + signPos T i)) % 2 =
              (signPos (toggleMask S i false) i + invCount (toggleMask S i false) T) % 2 := by
            omega
          exact koszulSign_eq_of_mod_eq hmod
        calc koszulSign (invCount S T) *
              (koszulSign (signPos (unionMask (toggleMask S i false) T) i) * x i)
            = (koszulSign (invCount S T) *
               koszulSign (signPos (unionMask (toggleMask S i false) T) i)) * x i := by
                rw [mul_assoc]
          _ = (koszulSign (signPos (toggleMask S i false) i) *
               koszulSign (invCount (toggleMask S i false) T)) * x i := by rw [hsign]
          _ = koszulSign (signPos (toggleMask S i false) i) * x i *
              koszulSign (invCount (toggleMask S i false) T) := by
                rw [mul_assoc, mul_comm (koszulSign (invCount (toggleMask S i false) T)) (x i),
                    ← mul_assoc]
      · have hnot : ¬ ((∀ j, ¬(toggleMask S i false j = true ∧ T j = true)) ∧
            U = unionMask (toggleMask S i false) T) := fun h => hU h.2
        rw [if_neg hnot]
        simp [basisElem, hU]
    · exact False.elim (hdisj i ⟨hSi, hTi⟩)
  · -- Case 2: S and T share at least one element
    have hfun : wedge (A := A) (basisElem S) (basisElem T) = fun _ => 0 := by
      funext V
      rw [wedge_basisElem]
      have hnot : ¬ ((∀ i, ¬(S i = true ∧ T i = true)) ∧ V = unionMask S T) := fun h => hdisj h.1
      rw [if_neg hnot]
    rw [hfun, koszulDiff_zero]
    symm
    refine Finset.sum_eq_zero ?_
    intro i _
    cases hSi : S i <;> cases hTi : T i
    · simp [wedge_zero_left, wedge_zero_right]
    · -- i ∈ T, i ∉ S
      have hnot : ¬ ((∀ j, ¬(S j = true ∧ toggleMask T i false j = true)) ∧
          U = unionMask S (toggleMask T i false)) := by
        rintro ⟨h, _⟩
        apply hdisj
        intro j ⟨h1, h2⟩
        have hji : j ≠ i := by
          intro heq; subst heq; rw [hSi] at h1; exact Bool.false_ne_true h1
        exact h j ⟨h1, by simpa [toggleMask, hji] using h2⟩
      simp only [Bool.false_eq_true, ↓reduceIte, wedge_zero_left, zero_add,
                 wedge_smul_right, wedge_basisElem, if_neg hnot, mul_zero]
    · -- i ∈ S, i ∉ T
      have hnot : ¬ ((∀ j, ¬(toggleMask S i false j = true ∧ T j = true)) ∧
          U = unionMask (toggleMask S i false) T) := by
        rintro ⟨h, _⟩
        apply hdisj
        intro j ⟨h1, h2⟩
        have hji : j ≠ i := by
          intro heq; subst heq; rw [hTi] at h2; exact Bool.false_ne_true h2
        exact h j ⟨by simpa [toggleMask, hji] using h1, h2⟩
      simp only [Bool.false_eq_true, ↓reduceIte, wedge_zero_right, mul_zero, add_zero,
                 wedge_smul_left, wedge_basisElem, if_neg hnot]
    · -- i ∈ S ∩ T
      by_cases hother : ∀ j, j ≠ i → ¬(S j = true ∧ T j = true)
      · -- i is the unique common element of S and T: the two terms cancel
        have hdisjS : ∀ j, ¬(toggleMask S i false j = true ∧ T j = true) := by
          intro j ⟨h1, h2⟩
          by_cases hji : j = i
          · subst hji; simp [toggleMask] at h1
          · simp [toggleMask, hji] at h1; exact hother j hji ⟨h1, h2⟩
        have hdisjT : ∀ j, ¬(S j = true ∧ toggleMask T i false j = true) := by
          intro j ⟨h1, h2⟩
          by_cases hji : j = i
          · subst hji; simp [toggleMask] at h2
          · simp [toggleMask, hji] at h2; exact hother j hji ⟨h1, h2⟩
        have hunion_eq : unionMask (toggleMask S i false) T = unionMask S (toggleMask T i false) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [unionMask, toggleMask, hSi, hTi]
          · simp [unionMask, toggleMask, hji]
        simp only [↓reduceIte, wedge_smul_left, wedge_smul_right, wedge_basisElem, hunion_eq]
        by_cases hU : U = unionMask S (toggleMask T i false)
        · rw [if_pos ⟨hdisjS, hU⟩, if_pos ⟨hdisjT, hU⟩]
          let S' := toggleMask S i false
          let T' := toggleMask T i false
          have hS_eq : toggleMask S' i true = S := by
            simp only [S']; rw [toggleMask_overwrite, ← hSi, toggleMask_eq_self]
          have hT_eq : toggleMask T' i true = T := by
            simp only [T']; rw [toggleMask_overwrite, ← hTi, toggleMask_eq_self]
          have hinv1 : invCount S' T = invCount S' T' +
              ∑ j : Fin m, if S' j = true ∧ i < j then 1 else 0 := by
            conv_lhs => rw [← hT_eq]
            exact invCount_toggle_right S' T' i (toggleMask_self T i false)
          have hinv2 : invCount S T' = invCount S' T' + signPos T' i := by
            conv_lhs => rw [← hS_eq]
            exact invCount_toggle_left S' T' i (toggleMask_self S i false)
          have hsplitS' := extDeg_split_at_false S' i (toggleMask_self S i false)
          have hdegS : extDeg S' + 1 = extDeg S := extDeg_toggle_false S i hSi
          have hsign_cancel :
              koszulSign (A := A) (signPos S' i + invCount S' T) +
              koszulSign (extDeg S + signPos T' i + invCount S T') = 0 := by
            apply koszulSign_add_eq_zero_of_odd
            rw [hinv1, hinv2]
            omega
          change koszulSign (signPos S' i) * x i * koszulSign (invCount S' T) +
                 koszulSign (extDeg S) * (koszulSign (signPos T' i) * x i * koszulSign (invCount S T')) = 0
          calc koszulSign (signPos S' i) * x i * koszulSign (invCount S' T) +
               koszulSign (extDeg S) * (koszulSign (signPos T' i) * x i * koszulSign (invCount S T'))
              = (koszulSign (signPos S' i + invCount S' T) +
                 koszulSign (extDeg S + signPos T' i + invCount S T')) * x i := by
                  rw [koszulSign_add, koszulSign_add, koszulSign_add, add_mul]
                  congr 1
                  · rw [mul_assoc, mul_comm (x i) (koszulSign (invCount S' T)), ← mul_assoc]
                  · rw [mul_assoc, mul_assoc, mul_assoc,
                        mul_comm (x i) (koszulSign (invCount S T')),
                        ← mul_assoc (koszulSign (signPos T' i)),
                        ← mul_assoc (koszulSign (extDeg S))]
            _ = 0 := by rw [hsign_cancel, zero_mul]
        · have hnotS : ¬ ((∀ j, ¬(toggleMask S i false j = true ∧ T j = true)) ∧
              U = unionMask S (toggleMask T i false)) := fun h => hU h.2
          have hnotT : ¬ ((∀ j, ¬(S j = true ∧ toggleMask T i false j = true)) ∧
              U = unionMask S (toggleMask T i false)) := fun h => hU h.2
          rw [if_neg hnotS, if_neg hnotT]
          simp
      · -- Another common element j ≠ i exists, so both terms vanish
        have hnotS : ¬ ((∀ j, ¬(toggleMask S i false j = true ∧ T j = true)) ∧
            U = unionMask (toggleMask S i false) T) := by
          rintro ⟨h, _⟩
          apply hother
          intro j hji ⟨h1, h2⟩
          exact h j ⟨by simpa [toggleMask, hji] using h1, h2⟩
        have hnotT : ¬ ((∀ j, ¬(S j = true ∧ toggleMask T i false j = true)) ∧
            U = unionMask S (toggleMask T i false)) := by
          rintro ⟨h, _⟩
          apply hother
          intro j hji ⟨h1, h2⟩
          exact h j ⟨h1, by simpa [toggleMask, hji] using h2⟩
        simp only [↓reduceIte, wedge_smul_left, wedge_smul_right, wedge_basisElem,
                   if_neg hnotS, if_neg hnotT, mul_zero, add_zero]

private lemma graded_leibniz {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (q : ℕ) (f g : (Fin m → Bool) → A) (hf : isHomog q f) :
    koszulDiff x (wedge f g) =
    fun U => wedge (koszulDiff x f) g U + koszulSign q * wedge f (koszulDiff x g) U := by
  funext U
  have hfg : wedge f g = fun V =>
      sumMasks (fun S => sumMasks (fun T => (f S * g T) * wedge (basisElem S) (basisElem T) V)) := by
    funext V
    conv_lhs => rw [fun_eq_sumMasks_basis f, fun_eq_sumMasks_basis g]
    rw [wedge_sumMasks_left]
    refine sumMasks_congr ?_
    intro S
    rw [wedge_sumMasks_right]
    refine sumMasks_congr ?_
    intro T
    rw [wedge_smul_left, wedge_smul_right, ← mul_assoc]
  rw [hfg, koszulDiff_sumMasks]
  have hrhs :
      wedge (koszulDiff x f) g U + koszulSign q * wedge f (koszulDiff x g) U =
      sumMasks (fun S => sumMasks (fun T =>
        (f S * g T) * (wedge (koszulDiff x (basisElem S)) (basisElem T) U +
                       koszulSign q * wedge (basisElem S) (koszulDiff x (basisElem T)) U))) := by
    have h1 : wedge (koszulDiff x f) g U =
        sumMasks (fun S => sumMasks (fun T =>
          (f S * g T) * wedge (koszulDiff x (basisElem S)) (basisElem T) U)) := by
      conv_lhs => rw [fun_eq_sumMasks_basis f, fun_eq_sumMasks_basis g]
      have hdf : koszulDiff x (fun V => sumMasks (fun S => f S * basisElem S V)) =
          fun V => sumMasks (fun S => f S * koszulDiff x (basisElem S) V) := by
        funext V
        rw [koszulDiff_sumMasks]
        refine sumMasks_congr ?_
        intro S
        exact congrFun (koszulDiff_smul x (f S) (basisElem S)) V
      rw [hdf, wedge_sumMasks_left]
      refine sumMasks_congr ?_
      intro S
      rw [wedge_sumMasks_right]
      refine sumMasks_congr ?_
      intro T
      rw [wedge_smul_left, wedge_smul_right, ← mul_assoc]
    have h2 : koszulSign q * wedge f (koszulDiff x g) U =
        sumMasks (fun S => sumMasks (fun T =>
          (f S * g T) * (koszulSign q * wedge (basisElem S) (koszulDiff x (basisElem T)) U))) := by
      conv_lhs => rw [fun_eq_sumMasks_basis f, fun_eq_sumMasks_basis g]
      have hdg : koszulDiff x (fun V => sumMasks (fun T => g T * basisElem T V)) =
          fun V => sumMasks (fun T => g T * koszulDiff x (basisElem T) V) := by
        funext V
        rw [koszulDiff_sumMasks]
        refine sumMasks_congr ?_
        intro T
        exact congrFun (koszulDiff_smul x (g T) (basisElem T)) V
      rw [hdg, wedge_sumMasks_left, ← sumMasks_mul_left]
      refine sumMasks_congr ?_
      intro S
      rw [wedge_sumMasks_right, ← sumMasks_mul_left]
      refine sumMasks_congr ?_
      intro T
      rw [wedge_smul_left, wedge_smul_right]
      calc koszulSign q * (f S * (g T * wedge (basisElem S) (koszulDiff x (basisElem T)) U))
          = koszulSign q * (f S * g T * wedge (basisElem S) (koszulDiff x (basisElem T)) U) := by
              rw [mul_assoc]
        _ = (f S * g T) * (koszulSign q * wedge (basisElem S) (koszulDiff x (basisElem T)) U) := by
              rw [mul_left_comm (koszulSign q) (f S * g T)]
    rw [h1, h2, ← sumMasks_add]
    refine sumMasks_congr ?_
    intro S
    rw [← sumMasks_add]
    refine sumMasks_congr ?_
    intro T
    rw [mul_add]
  rw [hrhs]
  refine sumMasks_congr ?_
  intro S
  rw [koszulDiff_sumMasks]
  refine sumMasks_congr ?_
  intro T
  by_cases hdeg : extDeg S = q
  · have hstep := congrFun (koszulDiff_smul x (f S * g T) (wedge (basisElem S) (basisElem T))) U
    rw [hstep, congrFun (leibniz_basisElem x S T) U, hdeg]
  · have hf0 : f S = 0 := hf S hdeg
    simp [hf0, koszulDiff_zero]

private lemma derivation_unique {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A)
    (D : ((Fin m → Bool) → A) → ((Fin m → Bool) → A))
    (hadd : ∀ f g, D (fun S => f S + g S) = fun S => D f S + D g S)
    (hsmul : ∀ (a : A) f, D (fun S => a * f S) = fun S => a * D f S)
    (hempty : D (basisElem emptyMask) = 0)
    (hgen : ∀ j : Fin m, D (basisElem (singletonMask j)) = scalarElem (x j))
    (hleib : ∀ (q : ℕ) (f g : (Fin m → Bool) → A), isHomog q f →
      D (wedge f g) = fun U => wedge (D f) g U + koszulSign q * wedge f (D g) U) :
    ∀ f, D f = koszulDiff x f := by
  have hbasis : ∀ n : ℕ, ∀ S : Fin m → Bool, extDeg S = n →
      D (basisElem S) = koszulDiff x (basisElem S) := by
    intro n
    induction n with
    | zero =>
      intro S hdeg
      have hS : S = emptyMask := (extDeg_eq_zero_iff S).mp hdeg
      subst hS
      rw [hempty, koszulDiff_basis_empty]
    | succ n ih =>
      intro S hdeg
      rcases exists_true_of_extDeg_pos S (by omega) with ⟨i, hi⟩
      let S' := toggleMask S i false
      have hS'i : S' i = false := toggleMask_self S i false
      have hdeg' : extDeg S' = n :=
        Nat.add_right_cancel ((extDeg_toggle_false S i hi).trans hdeg)
      have hSeq : toggleMask S' i true = S := by
        simp only [S']; rw [toggleMask_overwrite, ← hi, toggleMask_eq_self]
      have hwedge := wedge_basis_singleton_left (A := A) i S' hS'i
      rw [hSeq] at hwedge
      let sgn : A := koszulSign (invCount (singletonMask i) S')
      have hbasis_eq : basisElem (A := A) S =
          fun U => sgn * wedge (basisElem (singletonMask i)) (basisElem S') U := by
        funext U
        rw [hwedge, ← mul_assoc, koszulSign_sq, one_mul]
      have hhom1 : isHomog 1 (basisElem (A := A) (singletonMask i)) := by
        intro U hU
        have hne : U ≠ singletonMask i := by
          intro heq; subst heq; exact hU (extDeg_singletonMask i)
        simp [basisElem, hne]
      rw [hbasis_eq, hsmul, koszulDiff_smul,
          hleib 1 _ _ hhom1, graded_leibniz x 1 _ _ hhom1,
          hgen i, koszulDiff_basis_singleton x i, ih S' hdeg']
  intro f
  funext U
  conv_lhs => rw [fun_eq_sumMasks_basis f]
  conv_rhs => rw [fun_eq_sumMasks_basis f]
  rw [sumMasks_map_add D hadd, koszulDiff_sumMasks]
  refine sumMasks_congr ?_
  intro S
  rw [congrFun (hsmul (f S) (basisElem S)) U,
      congrFun (koszulDiff_smul x (f S) (basisElem S)) U,
      hbasis (extDeg S) S rfl]

end Part3LeibnizAndUniqueness

section Part4ZerothCohomology

private lemma part4_zeroth_cohomology {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (a : A) :
    (∃ f : (Fin m → Bool) → A, isHomog 1 f ∧ koszulDiff x f = scalarElem a) ↔ inIdeal x a := by
  constructor
  · rintro ⟨f, _, hdiff⟩
    refine ⟨fun i => f (singletonMask i), ?_⟩
    have heval := congrFun hdiff emptyMask
    simp only [scalarElem, ↓reduceIte] at heval
    rw [← heval]
    unfold koszulDiff
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [emptyMask, signPos_emptyMask, koszulSign_zero, toggleMask_empty_eq_singleton, mul_comm]
  · rintro ⟨c, rfl⟩
    let f : (Fin m → Bool) → A := fun S => ∑ i : Fin m, c i * basisElem (singletonMask i) S
    refine ⟨f, ?_, ?_⟩
    · intro S hS
      refine Finset.sum_eq_zero ?_
      intro i _
      have hne : S ≠ singletonMask i := by
        intro heq; subst heq; exact hS (extDeg_singletonMask i)
      simp [basisElem, hne]
    · funext S
      have hsum : ∀ (s : Finset (Fin m)),
          koszulDiff x (fun V => ∑ i ∈ s, c i * basisElem (singletonMask i) V) S =
          ∑ i ∈ s, c i * scalarElem (x i) S := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · simpa using congrFun (koszulDiff_zero x) S
        · intro i s his ih
          have hfun : (fun V => ∑ j ∈ insert i s, c j * basisElem (singletonMask j) V) =
              fun V => c i * basisElem (singletonMask i) V +
                       ∑ j ∈ s, c j * basisElem (singletonMask j) V := by
            funext V; exact Finset.sum_insert his
          rw [hfun, koszulDiff_add, koszulDiff_smul, koszulDiff_basis_singleton]
          dsimp only
          rw [ih, Finset.sum_insert his]
      rw [hsum Finset.univ]
      by_cases hS : S = emptyMask
      · simp [scalarElem, hS]
      · simp [scalarElem, hS]

end Part4ZerothCohomology

section Part5Acyclicity

private lemma extDeg_snoc_false {m : ℕ} (S : Fin m → Bool) :
    extDeg (Fin.snoc S false) = extDeg S := by
  unfold extDeg
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc]

private lemma extDeg_snoc_true {m : ℕ} (S : Fin m → Bool) :
    extDeg (Fin.snoc S true) = extDeg S + 1 := by
  unfold extDeg
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc]

private lemma signPos_snoc_castSucc {m : ℕ} (S : Fin m → Bool) (b : Bool) (i : Fin m) :
    signPos (Fin.snoc S b) i.castSucc = signPos S i := by
  unfold signPos
  rw [Fin.sum_univ_castSucc]
  have hnot : ¬ (Fin.last m < i.castSucc) := Nat.not_lt.mpr (Nat.le_of_lt i.isLt)
  simp [Fin.snoc, hnot]

private lemma signPos_snoc_last {m : ℕ} (S : Fin m → Bool) (b : Bool) :
    signPos (Fin.snoc S b) (Fin.last m) = extDeg S := by
  unfold signPos extDeg
  rw [Fin.sum_univ_castSucc]
  have hlt : ∀ j : Fin m, j.castSucc < Fin.last m := fun j => j.isLt
  simp [Fin.snoc, hlt]

private lemma toggleMask_snoc_castSucc {m : ℕ} (S : Fin m → Bool) (b b' : Bool) (i : Fin m) :
    toggleMask (Fin.snoc S b) i.castSucc b' = Fin.snoc (toggleMask S i b') b := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · have hne : Fin.last m ≠ i.castSucc := Fin.ne_of_gt i.isLt
    simp [toggleMask, Fin.snoc, hne]
  · intro k
    by_cases hki : k = i
    · subst hki; simp [toggleMask, Fin.snoc]
    · have hne : k.castSucc ≠ i.castSucc := fun h => hki (Fin.castSucc_injective m h)
      simp [toggleMask, Fin.snoc, hki, hne]

private lemma toggleMask_snoc_last {m : ℕ} (S : Fin m → Bool) (b b' : Bool) :
    toggleMask (Fin.snoc S b) (Fin.last m) b' = Fin.snoc S b' := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [toggleMask, Fin.snoc]
  · intro k
    have hne : k.castSucc ≠ Fin.last m := Fin.ne_of_lt k.isLt
    simp [toggleMask, Fin.snoc, hne]

private lemma koszulDiff_snoc_true {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin (m + 1) → A) (f : (Fin (m + 1) → Bool) → A) (S : Fin m → Bool) :
    koszulDiff x f (Fin.snoc S true) =
    koszulDiff (fun i : Fin m => x i.castSucc) (fun T => f (Fin.snoc T true)) S := by
  unfold koszulDiff
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, Bool.true_eq_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Fin.snoc_castSucc, signPos_snoc_castSucc, toggleMask_snoc_castSucc]

private lemma koszulDiff_snoc_false {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin (m + 1) → A) (f : (Fin (m + 1) → Bool) → A) (S : Fin m → Bool) :
    koszulDiff x f (Fin.snoc S false) =
    koszulDiff (fun i : Fin m => x i.castSucc) (fun T => f (Fin.snoc T false)) S +
    koszulSign (extDeg S) * x (Fin.last m) * f (Fin.snoc S true) := by
  unfold koszulDiff
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, ↓reduceIte, signPos_snoc_last, toggleMask_snoc_last]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Fin.snoc_castSucc, signPos_snoc_castSucc, toggleMask_snoc_castSucc]

private lemma isRegularSeq_init {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin (m + 1) → A) (hreg : isRegularSeq x) :
    isRegularSeq (fun i : Fin m => x i.castSucc) := by
  intro k a hc
  exact hreg k.castSucc a hc

private lemma part5_acyclicity :
    ∀ {m : ℕ} {A : Type*} [CommRing A] (x : Fin m → A),
      isRegularSeq x →
      ∀ (q : ℕ) (f : (Fin m → Bool) → A),
        isHomog (q + 1) f →
        koszulDiff x f = 0 →
        ∃ g : (Fin m → Bool) → A, isHomog (q + 2) g ∧ koszulDiff x g = f
  | 0, A, _, x, _, q, f, hf, _ => by
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro _ _; rfl
      · funext S
        have hdeg : extDeg S = 0 := by simp [extDeg]
        have hfS : f S = 0 := hf S (by omega)
        rw [hfS]
        exact congrFun (koszulDiff_zero x) S
  | m + 1, A, _, x, hreg, q, f, hf, hdiff => by
      let x' : Fin m → A := fun i => x i.castSucc
      let xl : A := x (Fin.last m)
      let f0 : (Fin m → Bool) → A := fun S => f (Fin.snoc S false)
      let f1 : (Fin m → Bool) → A := fun S => f (Fin.snoc S true)
      have hreg' : isRegularSeq x' := isRegularSeq_init x hreg
      have hf0 : isHomog (q + 1) f0 := by
        intro S hS
        exact hf (Fin.snoc S false) (by rw [extDeg_snoc_false]; exact hS)
      have hf1 : isHomog q f1 := by
        intro S hS
        exact hf (Fin.snoc S true) (by rw [extDeg_snoc_true]; omega)
      have hd1 : koszulDiff x' f1 = 0 := by
        funext S
        have h := congrFun hdiff (Fin.snoc S true)
        rw [koszulDiff_snoc_true] at h
        exact h
      have hd0 : ∀ S : Fin m → Bool,
          koszulDiff x' f0 S + koszulSign q * xl * f1 S = 0 := by
        intro S
        have h := congrFun hdiff (Fin.snoc S false)
        rw [koszulDiff_snoc_false] at h
        change koszulDiff x' f0 S + koszulSign (extDeg S) * xl * f1 S = 0 at h
        by_cases hdeg : extDeg S = q
        · rw [hdeg] at h; exact h
        · have hf1S : f1 S = 0 := hf1 S hdeg
          simp only [hf1S, mul_zero, add_zero] at h ⊢
          exact h
      -- Step 1: find g1 of degree q + 1 with koszulDiff x' g1 = f1
      have hg1_ex : ∃ g1 : (Fin m → Bool) → A, isHomog (q + 1) g1 ∧ koszulDiff x' g1 = f1 := by
        cases q with
        | zero =>
          let a : A := f1 emptyMask
          have hf1_eq : f1 = scalarElem a := by
            funext S
            by_cases hS : S = emptyMask
            · subst hS; simp [scalarElem, a]
            · have hdeg : extDeg S ≠ 0 := fun h0 => hS ((extDeg_eq_zero_iff S).mp h0)
              simp [scalarElem, hS, hf1 S hdeg]
          have h0_eq := hd0 emptyMask
          rw [koszulSign_zero, one_mul] at h0_eq
          have hxa : xl * a = ∑ j : Fin m, (-f0 (singletonMask j)) * x' j := by
            have hdiff0 : koszulDiff x' f0 emptyMask = ∑ j : Fin m, f0 (singletonMask j) * x' j := by
              unfold koszulDiff
              refine Finset.sum_congr rfl ?_
              intro j _
              simp [emptyMask, signPos_emptyMask, koszulSign_zero,
                    toggleMask_empty_eq_singleton, mul_comm]
            have hsum_neg :
                (∑ j : Fin m, (-f0 (singletonMask j)) * x' j) = -koszulDiff x' f0 emptyMask := by
              rw [hdiff0, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl ?_
              intro j _; rw [neg_mul]
            rw [hsum_neg]
            exact eq_neg_of_add_eq_zero_right h0_eq
          have hideal : inIdeal x' a := by
            have hreg_last := hreg (Fin.last m) a
            have hcast : ∀ j : Fin m,
                x (Fin.castLT j (Nat.lt_trans j.isLt (Fin.last m).isLt)) = x' j := fun j => rfl
            have hc : ∃ c : Fin (Fin.last m).val → A,
                x (Fin.last m) * a =
                ∑ j : Fin (Fin.last m).val, c j * x (Fin.castLT j (Nat.lt_trans j.isLt (Fin.last m).isLt)) :=
              ⟨fun j => -f0 (singletonMask j), by simpa [xl, hcast] using hxa⟩
            rcases hreg_last hc with ⟨b, hb⟩
            exact ⟨b, by simpa [hcast] using hb⟩
          rcases (part4_zeroth_cohomology x' a).mpr hideal with ⟨g1, hg1_hom, hg1_diff⟩
          exact ⟨g1, hg1_hom, by rw [hg1_diff, hf1_eq]⟩
        | succ q' =>
          exact part5_acyclicity (m := m) x' hreg' q' f1 hf1 hd1
      rcases hg1_ex with ⟨g1, hg1_hom, hg1_diff⟩
      -- Step 2: define h = f0 - koszulSign (q + 1) * xl * g1 and show it is a (q+1)-cocycle
      let h : (Fin m → Bool) → A := fun S => f0 S - koszulSign (q + 1) * xl * g1 S
      have hh_hom : isHomog (q + 1) h := by
        intro S hS
        simp [h, hf0 S hS, hg1_hom S hS]
      have hh_diff : koszulDiff x' h = 0 := by
        funext S
        simp only [h]
        rw [congrFun (koszulDiff_sub x' f0 (fun T => koszulSign (q + 1) * xl * g1 T)) S,
            congrFun (koszulDiff_smul x' (koszulSign (q + 1) * xl) g1) S,
            hg1_diff, koszulSign_succ, neg_mul, neg_mul, sub_neg_eq_add]
        exact hd0 S
      -- Step 3: apply IH to h to obtain g0 of degree q + 2
      rcases part5_acyclicity (m := m) x' hreg' q h hh_hom hh_diff with ⟨g0, hg0_hom, hg0_diff⟩
      -- Step 4: assemble g from g0 and g1
      let g : (Fin (m + 1) → Bool) → A := fun U =>
        if U (Fin.last m) = true then g1 (fun i : Fin m => U i.castSucc)
        else g0 (fun i : Fin m => U i.castSucc)
      refine ⟨g, ?_, ?_⟩
      · intro U hU
        rw [← snoc_init_last U] at hU ⊢
        cases hlast : U (Fin.last m)
        · rw [hlast, extDeg_snoc_false] at hU
          simp only [g, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, Fin.snoc_castSucc]
          exact hg0_hom _ hU
        · rw [hlast, extDeg_snoc_true] at hU
          simp only [g, Fin.snoc_last, ↓reduceIte, Fin.snoc_castSucc]
          exact hg1_hom _ (by omega)
      · funext U
        rw [← snoc_init_last U]
        let S : Fin m → Bool := fun i => U i.castSucc
        cases hlast : U (Fin.last m)
        · rw [koszulDiff_snoc_false]
          have hg0_eq : (fun T => g (Fin.snoc T false)) = g0 := by
            funext T; simp [g, Fin.snoc]
          have hg1_eq : g (Fin.snoc S true) = g1 S := by
            simp [g, Fin.snoc]
          rw [hg0_eq, hg1_eq, congrFun hg0_diff S]
          simp only [h, f0]
          by_cases hdeg : extDeg S = q + 1
          · rw [hdeg, sub_add_cancel]
          · have hg1S : g1 S = 0 := hg1_hom S hdeg
            simp only [hg1S, mul_zero, sub_zero, add_zero]
            rfl
        · rw [koszulDiff_snoc_true]
          have hg1_eq : (fun T => g (Fin.snoc T true)) = g1 := by
            funext T; simp [g, Fin.snoc]
          rw [hg1_eq, congrFun hg1_diff S]

end Part5Acyclicity

end OMA.P_mo_309387

theorem OMA.solution : type_of% @OMA.S_mo_309387.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ m r k qStar iStar t hadd hsmul hexact
    exact OMA.P_mo_309387.part1_transgression qStar iStar t hadd hsmul hexact
  · intro A _ m x f
    exact ⟨OMA.P_mo_309387.koszulDiff_homog_zero x f,
           OMA.P_mo_309387.koszulDiff_homog_succ x f,
           OMA.P_mo_309387.koszulDiff_sq x f⟩
  · intro A _ m x
    exact ⟨OMA.P_mo_309387.graded_leibniz x,
           OMA.P_mo_309387.derivation_unique x⟩
  · intro A _ m x a
    exact OMA.P_mo_309387.part4_zeroth_cohomology x a
  · intro A _ m x hreg q f hf hdiff
    exact OMA.P_mo_309387.part5_acyclicity x hreg q f hf hdiff
