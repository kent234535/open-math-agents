import OMAStatements.S_mo_401551
import Mathlib.Logic.Basic

namespace OMA_mo_401551_Proof

open OMA.S_mo_401551

/-! ## Section 1: Basic Graded Ring, Graded Module, and `finSum` Algebra -/

private theorem castComp_rfl {C : Int → Type} {n : Int} (x : C n) :
    castComp (rfl : n = n) x = x := rfl

private theorem castComp_trans {C : Int → Type} {k m n : Int}
    (h1 : k = m) (h2 : m = n) (x : C k) :
    castComp h2 (castComp h1 x) = castComp (h1.trans h2) x := by
  cases h1; cases h2; rfl

private theorem castComp_eq_iff {C : Int → Type} {m n : Int} (h : m = n) (x y : C m) :
    castComp h x = castComp h y ↔ x = y := by
  cases h; exact Iff.rfl

private theorem castComp_zero_ring (R : GradedCommRing) {m n : Int} (h : m = n) :
    castComp h (R.zero m) = R.zero n := by
  cases h; rfl

private theorem castComp_add_ring (R : GradedCommRing) {m n : Int} (h : m = n)
    (x y : R.comp m) :
    castComp h (R.add x y) = R.add (castComp h x) (castComp h y) := by
  cases h; rfl

private theorem castComp_neg_ring (R : GradedCommRing) {m n : Int} (h : m = n) (x : R.comp m) :
    castComp h (R.neg x) = R.neg (castComp h x) := by
  cases h; rfl

private theorem castComp_zero_mod {R : GradedCommRing} (M : GradedMod R) {m n : Int} (h : m = n) :
    castComp h (M.zero m) = M.zero n := by
  cases h; rfl

private theorem castComp_add_mod {R : GradedCommRing} (M : GradedMod R) {m n : Int} (h : m = n)
    (x y : M.comp m) :
    castComp h (M.add x y) = M.add (castComp h x) (castComp h y) := by
  cases h; rfl

private theorem castComp_neg_mod {R : GradedCommRing} (M : GradedMod R) {m n : Int} (h : m = n)
    (x : M.comp m) :
    castComp h (M.neg x) = M.neg (castComp h x) := by
  cases h; rfl

private theorem castComp_mul_left (R : GradedCommRing) {m m' n : Int} (h : m = m')
    (x : R.comp m) (y : R.comp n) :
    R.mul (castComp h x) y = castComp (congrArg (· + n) h) (R.mul x y) := by
  cases h; rfl

private theorem castComp_mul_right (R : GradedCommRing) {m n n' : Int} (h : n = n')
    (x : R.comp m) (y : R.comp n) :
    R.mul x (castComp h y) = castComp (congrArg (m + ·) h) (R.mul x y) := by
  cases h; rfl

private theorem castComp_smul_left {R : GradedCommRing} (M : GradedMod R) {m m' n : Int}
    (h : m = m') (r : R.comp m) (x : M.comp n) :
    M.smul (castComp h r) x = castComp (congrArg (· + n) h) (M.smul r x) := by
  cases h; rfl

private theorem castComp_smul_right {R : GradedCommRing} (M : GradedMod R) {m n n' : Int}
    (h : n = n') (r : R.comp m) (x : M.comp n) :
    M.smul r (castComp h x) = castComp (congrArg (m + ·) h) (M.smul r x) := by
  cases h; rfl

private theorem ring_add_zero (R : GradedCommRing) {n : Int} (x : R.comp n) :
    R.add x (R.zero n) = x := by
  rw [R.add_comm, R.zero_add]

private theorem ring_neg_add (R : GradedCommRing) {n : Int} (x : R.comp n) :
    R.add (R.neg x) x = R.zero n := by
  rw [R.add_comm, R.add_neg]

private theorem ring_mul_zero (R : GradedCommRing) {m n : Int} (r : R.comp m) :
    R.mul r (R.zero n) = R.zero (m + n) := by
  have h1 : R.add (R.mul r (R.zero n)) (R.mul r (R.zero n)) = R.mul r (R.zero n) := by
    rw [← R.mul_add, R.zero_add]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul r (R.zero n)))) h1
  rw [R.add_assoc, R.add_neg, ring_add_zero] at h2
  exact h2

private theorem ring_zero_mul (R : GradedCommRing) {m n : Int} (x : R.comp n) :
    R.mul (R.zero m) x = R.zero (m + n) := by
  have h1 : R.add (R.mul (R.zero m) x) (R.mul (R.zero m) x) = R.mul (R.zero m) x := by
    rw [← R.add_mul, R.zero_add]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul (R.zero m) x))) h1
  rw [R.add_assoc, R.add_neg, ring_add_zero] at h2
  exact h2

private theorem ring_neg_mul (R : GradedCommRing) {m n : Int} (r : R.comp m) (x : R.comp n) :
    R.mul (R.neg r) x = R.neg (R.mul r x) := by
  have h1 : R.add (R.mul r x) (R.mul (R.neg r) x) = R.zero (m + n) := by
    rw [← R.add_mul, R.add_neg, ring_zero_mul]
  have h2 := congrArg (R.add (R.neg (R.mul r x))) h1
  rw [← R.add_assoc, ring_neg_add, R.zero_add, ring_add_zero] at h2
  exact h2

private theorem mod_add_zero {R : GradedCommRing} (M : GradedMod R) {n : Int} (x : M.comp n) :
    M.add x (M.zero n) = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_neg_add {R : GradedCommRing} (M : GradedMod R) {n : Int} (x : M.comp n) :
    M.add (M.neg x) x = M.zero n := by
  rw [M.add_comm, M.add_neg]

private theorem mod_eq_neg_of_add_eq_zero {R : GradedCommRing} (M : GradedMod R) {n : Int}
    {x y : M.comp n} (h : M.add x y = M.zero n) : x = M.neg y := by
  have h2 := congrArg (fun t => M.add t (M.neg y)) h
  rw [M.add_assoc, M.add_neg, mod_add_zero, M.zero_add] at h2
  exact h2

private theorem mod_smul_zero {R : GradedCommRing} (M : GradedMod R) {m n : Int} (r : R.comp m) :
    M.smul r (M.zero n) = M.zero (m + n) := by
  have h1 : M.add (M.smul r (M.zero n)) (M.smul r (M.zero n)) = M.smul r (M.zero n) := by
    rw [← M.smul_add, M.zero_add]
  have h2 := congrArg (fun t => M.add t (M.neg (M.smul r (M.zero n)))) h1
  rw [M.add_assoc, M.add_neg, mod_add_zero] at h2
  exact h2

private theorem mod_zero_smul {R : GradedCommRing} (M : GradedMod R) {m n : Int} (x : M.comp n) :
    M.smul (R.zero m) x = M.zero (m + n) := by
  have h1 : M.add (M.smul (R.zero m) x) (M.smul (R.zero m) x) = M.smul (R.zero m) x := by
    rw [← M.add_smul, R.zero_add]
  have h2 := congrArg (fun t => M.add t (M.neg (M.smul (R.zero m) x))) h1
  rw [M.add_assoc, M.add_neg, mod_add_zero] at h2
  exact h2

private theorem mod_smul_neg {R : GradedCommRing} (M : GradedMod R) {m n : Int}
    (r : R.comp m) (x : M.comp n) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  have h1 : M.add (M.smul r x) (M.smul r (M.neg x)) = M.zero (m + n) := by
    rw [← M.smul_add, M.add_neg, mod_smul_zero]
  have h2 := congrArg (M.add (M.neg (M.smul r x))) h1
  rw [← M.add_assoc, mod_neg_add, M.zero_add, mod_add_zero] at h2
  exact h2

private theorem mod_neg_smul {R : GradedCommRing} (M : GradedMod R) {m n : Int}
    (r : R.comp m) (x : M.comp n) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  have h1 : M.add (M.smul r x) (M.smul (R.neg r) x) = M.zero (m + n) := by
    rw [← M.add_smul, R.add_neg, mod_zero_smul]
  have h2 := congrArg (M.add (M.neg (M.smul r x))) h1
  rw [← M.add_assoc, mod_neg_add, M.zero_add, mod_add_zero] at h2
  exact h2

private theorem fin_castSucc_ne_last {k : Nat} (i : Fin k) : i.castSucc ≠ Fin.last k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  have := i.isLt
  omega

private def finSuccAbove {k : Nat} (i₀ : Fin (k + 1)) (j : Fin k) : Fin (k + 1) :=
  if j.val < i₀.val then j.castSucc else j.succ

private theorem finSum_congr {R : GradedCommRing} (M : GradedMod R) (n : Int) :
    ∀ (k : Nat) (f g : Fin k → M.comp n), (∀ i, f i = g i) →
      finSum M n k f = finSum M n k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    dsimp only [finSum]
    rw [finSum_congr M n k _ _ (fun i => h i.castSucc), h (Fin.last k)]

private theorem finSum_zero {R : GradedCommRing} (M : GradedMod R) (n : Int) :
    ∀ (k : Nat), finSum M n k (fun _ => M.zero n) = M.zero n
  | 0 => rfl
  | k + 1 => by
    dsimp only [finSum]
    rw [finSum_zero M n k, M.zero_add]

private theorem finSum_add {R : GradedCommRing} (M : GradedMod R) (n : Int) :
    ∀ (k : Nat) (f g : Fin k → M.comp n),
      finSum M n k (fun i => M.add (f i) (g i)) = M.add (finSum M n k f) (finSum M n k g)
  | 0, _, _ => (M.zero_add (M.zero n)).symm
  | k + 1, f, g => by
    dsimp only [finSum]
    rw [finSum_add M n k]
    rw [M.add_assoc, ← M.add_assoc (finSum M n k (fun i => g i.castSucc)) (f (Fin.last k)),
      M.add_comm (finSum M n k (fun i => g i.castSucc)) (f (Fin.last k)),
      M.add_assoc (f (Fin.last k)), ← M.add_assoc]

private theorem finSum_smul {R : GradedCommRing} (M : GradedMod R) {m n : Int}
    (r : R.comp m) :
    ∀ (k : Nat) (f : Fin k → M.comp n),
      M.smul r (finSum M n k f) = finSum M (m + n) k (fun i => M.smul r (f i))
  | 0, _ => mod_smul_zero M r
  | k + 1, f => by
    dsimp only [finSum]
    rw [M.smul_add, finSum_smul M r k]

private theorem finSum_neg {R : GradedCommRing} (M : GradedMod R) (n : Int) :
    ∀ (k : Nat) (f : Fin k → M.comp n),
      M.neg (finSum M n k f) = finSum M n k (fun i => M.neg (f i))
  | 0, _ => by
    dsimp only [finSum]
    have h := M.add_neg (M.zero n)
    rw [M.zero_add] at h
    exact h
  | k + 1, f => by
    dsimp only [finSum]
    have h1 : M.add (M.add (finSum M n k (fun i => f i.castSucc)) (f (Fin.last k)))
        (M.add (finSum M n k (fun i => M.neg (f i.castSucc))) (M.neg (f (Fin.last k)))) = M.zero n := by
      rw [← finSum_neg M n k, M.add_assoc,
        ← M.add_assoc (f (Fin.last k)) (M.neg (finSum M n k (fun i => f i.castSucc))),
        M.add_comm (f (Fin.last k)), M.add_assoc (M.neg (finSum M n k (fun i => f i.castSucc))),
        M.add_neg, mod_add_zero, M.add_neg]
    exact (mod_eq_neg_of_add_eq_zero M (M.add_comm _ _ ▸ h1)).symm

private theorem finSum_single {R : GradedCommRing} (M : GradedMod R) (n : Int) :
    ∀ (k : Nat) (i₀ : Fin k) (f : Fin k → M.comp n),
      (∀ i, i ≠ i₀ → f i = M.zero n) → finSum M n k f = f i₀
  | 0, i₀, _ => fun _ => Fin.elim0 i₀
  | k + 1, i₀, f => by
    refine Fin.lastCases ?_ (fun j => ?_) i₀
    · intro h
      dsimp only [finSum]
      have hz : finSum M n k (fun i => f i.castSucc) = M.zero n := by
        rw [finSum_congr M n k _ (fun _ => M.zero n) (fun i => h i.castSucc (fin_castSucc_ne_last i))]
        exact finSum_zero M n k
      rw [hz, M.zero_add]
    · intro h
      dsimp only [finSum]
      have hlast : f (Fin.last k) = M.zero n := h (Fin.last k) (fin_castSucc_ne_last j).symm
      rw [hlast, mod_add_zero]
      exact finSum_single M n k j (fun i => f i.castSucc) (fun i hi =>
        h i.castSucc (fun heq => hi (Fin.castSucc_inj.mp heq)))

private theorem finSum_split {R : GradedCommRing} (M : GradedMod R) (n : Int) :
    ∀ (k : Nat) (i₀ : Fin (k + 1)) (f : Fin (k + 1) → M.comp n),
      finSum M n (k + 1) f = M.add (f i₀) (finSum M n k (fun j => f (finSuccAbove i₀ j)))
  | 0, i₀, f => by
    have hi : i₀ = Fin.last 0 := Fin.ext (by omega)
    subst hi
    dsimp only [finSum]
    rw [M.zero_add, mod_add_zero]
  | k + 1, i₀, f => by
    refine Fin.lastCases ?_ (fun j₀ => ?_) i₀
    · change M.add (finSum M n (k + 1) (fun i => f i.castSucc)) (f (Fin.last (k + 1))) =
        M.add (f (Fin.last (k + 1))) (finSum M n (k + 1) (fun j => f (finSuccAbove (Fin.last (k + 1)) j)))
      rw [M.add_comm]
      congr 1
      apply finSum_congr
      intro j
      have h : finSuccAbove (Fin.last (k + 1)) j = j.castSucc := by
        dsimp only [finSuccAbove, Fin.last]
        rw [if_pos j.isLt]
      rw [h]
    · change M.add (finSum M n (k + 1) (fun i => f i.castSucc)) (f (Fin.last (k + 1))) =
        M.add (f j₀.castSucc) (finSum M n (k + 1) (fun j => f (finSuccAbove j₀.castSucc j)))
      rw [finSum_split M n k j₀ (fun i => f i.castSucc)]
      rw [M.add_assoc]
      congr 1
      change M.add (finSum M n k (fun j => f (finSuccAbove j₀ j).castSucc)) (f (Fin.last (k + 1))) =
        M.add (finSum M n k (fun j => f (finSuccAbove j₀.castSucc j.castSucc))) (f (finSuccAbove j₀.castSucc (Fin.last k)))
      congr 1
      · apply finSum_congr
        intro j
        have h : finSuccAbove j₀.castSucc j.castSucc = (finSuccAbove j₀ j).castSucc := by
          apply Fin.ext
          simp only [finSuccAbove, Fin.val_castSucc]
          by_cases hlt : j.val < j₀.val
          · simp only [if_pos hlt, Fin.val_castSucc]
          · simp only [if_neg hlt, Fin.val_succ, Fin.val_castSucc]
        rw [h]
      · have h : finSuccAbove j₀.castSucc (Fin.last k) = Fin.last (k + 1) := by
          apply Fin.ext
          have hnot : ¬ (k < j₀.val) := by have := j₀.isLt; omega
          simp only [finSuccAbove, Fin.val_castSucc, Fin.val_last, if_neg hnot, Fin.val_succ]
        rw [h]

/-! ## Section 2: Part 1 — Exact Invertibility Characterization -/

private theorem castComp_linComb_smul {R : GradedCommRing} (M : GradedMod R)
    {k : Nat} (deg : Fin k → Int) (g : (i : Fin k) → M.comp (deg i))
    {m n : Int} (r : R.comp m) (c : (i : Fin k) → R.comp (n - deg i)) :
    M.smul r (linComb M deg g n c) =
      linComb M deg g (m + n)
        (fun i => castComp (Int.add_sub_assoc m n (deg i)).symm (R.mul r (c i))) := by
  dsimp only [linComb]
  rw [finSum_smul]
  apply finSum_congr
  intro i
  rw [castComp_smul_right, ← M.mul_smul, castComp_smul_left, castComp_trans, castComp_trans]

private theorem linComb_add {R : GradedCommRing} (M : GradedMod R)
    {k : Nat} (deg : Fin k → Int) (g : (i : Fin k) → M.comp (deg i))
    (n : Int) (c₁ c₂ : (i : Fin k) → R.comp (n - deg i)) :
    M.add (linComb M deg g n c₁) (linComb M deg g n c₂) =
      linComb M deg g n (fun i => R.add (c₁ i) (c₂ i)) := by
  dsimp only [linComb]
  rw [← finSum_add]
  apply finSum_congr
  intro i
  rw [M.add_smul, castComp_add_mod]

private theorem gradedField_finGen_free_aux (R : GradedCommRing) (hF : IsGradedField R)
    (M : GradedMod R) :
    ∀ (k : Nat) (deg : Fin k → Int) (g : (i : Fin k) → M.comp (deg i)),
      (∀ (n : Int) (x : M.comp n),
        ∃ c : (i : Fin k) → R.comp (n - deg i), linComb M deg g n c = x) →
      IsFreeFinGradedMod R M := by
  intro k
  induction k with
  | zero =>
    intro deg g hSpan
    exact ⟨0, deg, g, hSpan, fun _ _ _ i => Fin.elim0 i⟩
  | succ k ih =>
    intro deg g hSpan
    by_cases hIndep : ∀ (n : Int) (c : (i : Fin (k + 1)) → R.comp (n - deg i)),
        linComb M deg g n c = M.zero n → ∀ i, c i = R.zero (n - deg i)
    · exact ⟨k + 1, deg, g, hSpan, hIndep⟩
    · have hDep : ∃ (n : Int) (c : (i : Fin (k + 1)) → R.comp (n - deg i)) (i₀ : Fin (k + 1)),
          linComb M deg g n c = M.zero n ∧ c i₀ ≠ R.zero (n - deg i₀) :=
        Classical.byContradiction (fun h => hIndep (fun n c hc i =>
          Classical.byContradiction (fun hne => h ⟨n, c, i, hc, hne⟩)))
      obtain ⟨n, c, i₀, hZero, hci0⟩ := hDep
      obtain ⟨u, _, huL⟩ := hF.2 (n - deg i₀) (c i₀) hci0
      let deg' : Fin k → Int := fun j => deg (finSuccAbove i₀ j)
      let g' : (j : Fin k) → M.comp (deg' j) := fun j => g (finSuccAbove i₀ j)
      have hSplit : M.add (castComp (Int.sub_add_cancel n (deg i₀)) (M.smul (c i₀) (g i₀)))
          (linComb M deg' g' n (fun j => c (finSuccAbove i₀ j))) = M.zero n := by
        have hs := finSum_split M n k i₀
          (fun i => castComp (Int.sub_add_cancel n (deg i)) (M.smul (c i) (g i)))
        dsimp only [linComb, deg', g']
        rw [← hs]
        exact hZero
      have hNegEq : castComp (Int.sub_add_cancel n (deg i₀)) (M.smul (c i₀) (g i₀)) =
          M.neg (linComb M deg' g' n (fun j => c (finSuccAbove i₀ j))) :=
        mod_eq_neg_of_add_eq_zero M hSplit
      have hMulEq := congrArg (M.smul u) hNegEq
      rw [castComp_smul_right, ← M.mul_smul, mod_smul_neg, castComp_linComb_smul] at hMulEq
      have hLHS : castComp (by omega : -(n - deg i₀) + n = deg i₀)
          (castComp (congrArg (-(n - deg i₀) + ·) (Int.sub_add_cancel n (deg i₀)))
            (castComp (Int.add_assoc (-(n - deg i₀)) (n - deg i₀) (deg i₀))
              (M.smul (R.mul u (c i₀)) (g i₀)))) = g i₀ := by
        rw [castComp_trans, castComp_trans]
        have h1 : R.mul u (c i₀) = castComp (Int.add_left_neg (n - deg i₀)).symm R.one := by
          rw [← huL, castComp_trans, castComp_rfl]
        rw [h1, castComp_smul_left, castComp_trans]
        exact M.one_smul (g i₀)
      let a₀ : (j : Fin k) → R.comp (deg i₀ - deg' j) := fun j =>
        R.neg (castComp (by omega : -(n - deg i₀) + (n - deg' j) = deg i₀ - deg' j)
          (R.mul u (c (finSuccAbove i₀ j))))
      have hg0 : linComb M deg' g' (deg i₀) a₀ = g i₀ := by
        have hRHS : castComp (by omega : -(n - deg i₀) + n = deg i₀)
            (M.neg (linComb M deg' g' (-(n - deg i₀) + n)
              (fun j => castComp (Int.add_sub_assoc (-(n - deg i₀)) n (deg' j)).symm
                (R.mul u (c (finSuccAbove i₀ j)))))) =
            linComb M deg' g' (deg i₀) a₀ := by
          have hcast_lin : ∀ {p q : Int} (hpq : p = q)
              (d : (j : Fin k) → R.comp (p - deg' j)),
              castComp hpq (M.neg (linComb M deg' g' p d)) =
                linComb M deg' g' q (fun j => R.neg (castComp (congrArg (· - deg' j) hpq) (d j))) := by
            intro p q hpq d
            cases hpq
            rw [castComp_rfl]
            dsimp only [linComb]
            rw [finSum_neg]
            apply finSum_congr
            intro j
            rw [castComp_rfl, ← castComp_neg_mod, ← mod_neg_smul]
          rw [hcast_lin]
          apply finSum_congr
          intro j
          congr 2
          dsimp only [a₀]
          congr 1
          rw [castComp_trans]
        rw [← hLHS, hMulEq, hRHS]
      have hSpan' : ∀ (m : Int) (x : M.comp m),
          ∃ d : (j : Fin k) → R.comp (m - deg' j), linComb M deg' g' m d = x := by
        intro m x
        obtain ⟨b, hb⟩ := hSpan m x
        have hs := finSum_split M m k i₀
          (fun i => castComp (Int.sub_add_cancel m (deg i)) (M.smul (b i) (g i)))
        change linComb M deg g m b = _ at hs
        rw [hb] at hs
        have hterm : castComp (Int.sub_add_cancel m (deg i₀)) (M.smul (b i₀) (g i₀)) =
            linComb M deg' g' m
              (fun j => castComp (by omega : (m - deg i₀) + (deg i₀ - deg' j) = m - deg' j)
                (R.mul (b i₀) (a₀ j))) := by
          rw [← hg0, castComp_linComb_smul]
          have hcast_lin2 : ∀ {p q : Int} (hpq : p = q)
              (d : (j : Fin k) → R.comp (p - deg' j)),
              castComp hpq (linComb M deg' g' p d) =
                linComb M deg' g' q (fun j => castComp (congrArg (· - deg' j) hpq) (d j)) := by
            intro p q hpq d; cases hpq; rfl
          rw [hcast_lin2]
          apply finSum_congr
          intro j
          congr 2
          dsimp only
          rw [castComp_trans]
        rw [hterm] at hs
        change x = M.add (linComb M deg' g' m _) (linComb M deg' g' m (fun j => b (finSuccAbove i₀ j))) at hs
        rw [linComb_add] at hs
        exact ⟨_, hs.symm⟩
      exact ih deg' g' hSpan'

private theorem quotMod_finGen (R : GradedCommRing) (I : GradedIdeal R) :
    IsFinGenGradedMod R (quotMod R I) := by
  refine ⟨1, fun _ => 0, fun _ => Quotient.mk (quotSetoid R I 0) R.one, fun n x => ?_⟩
  refine Quotient.inductionOn x (fun a => ?_)
  refine ⟨fun _ => castComp (Int.sub_zero n).symm a, ?_⟩
  dsimp only [linComb, finSum, Fin.last]
  rw [GradedMod.zero_add]
  have h1 : (quotMod R I).smul (castComp (Int.sub_zero n).symm a)
      (Quotient.mk (quotSetoid R I 0) R.one) =
      Quotient.mk (quotSetoid R I ((n - 0) + 0))
        (R.mul (castComp (Int.sub_zero n).symm a) R.one) := rfl
  rw [h1]
  have hq : ∀ {p q : Int} (hpq : p = q) (u : R.comp p),
      castComp (C := (quotMod R I).comp) hpq (Quotient.mk (quotSetoid R I p) u) =
      Quotient.mk (quotSetoid R I q) (castComp hpq u) := by
    intro p q hpq u; cases hpq; rfl
  rw [hq]
  congr 1
  rw [castComp_mul_left, castComp_trans]
  exact R.mul_one a

private theorem quotMod_free_imp_ideal_trivial (R : GradedCommRing) (I : GradedIdeal R)
    (hProp : ¬ I.mem 0 R.one) (hFree : IsFreeFinGradedMod R (quotMod R I)) :
    ∀ n x, I.mem n x → x = R.zero n := by
  obtain ⟨k, deg, b, hSpan, hIndep⟩ := hFree
  cases k with
  | zero =>
    obtain ⟨c, hc⟩ := hSpan 0 (Quotient.mk (quotSetoid R I 0) R.one)
    dsimp only [linComb, finSum] at hc
    have hrel : I.mem 0 (R.add (R.zero 0) (R.neg R.one)) := Quotient.exact hc
    rw [R.zero_add] at hrel
    have h1 : I.mem 0 (R.neg (R.neg R.one)) := I.neg_mem hrel
    have hnn : R.neg (R.neg R.one) = R.one := by
      have h2 := congrArg (R.add R.one) (R.add_neg (R.neg R.one))
      rw [← R.add_assoc, R.add_neg, R.zero_add, ring_add_zero] at h2
      exact h2
    rw [hnn] at h1
    exact False.elim (hProp h1)
  | succ k =>
    intro n x hx
    let i₀ : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    have hAnn : (quotMod R I).smul x (b i₀) = (quotMod R I).zero (n + deg i₀) := by
      refine Quotient.inductionOn (b i₀) (fun r => ?_)
      apply Quotient.sound
      show I.mem (n + deg i₀) (R.add (R.mul x r) (R.neg (R.zero (n + deg i₀))))
      have hnz : R.neg (R.zero (n + deg i₀)) = R.zero (n + deg i₀) := by
        have h := R.add_neg (R.zero (n + deg i₀))
        rw [R.zero_add] at h
        exact h
      rw [hnz, ring_add_zero]
      have hrx : I.mem (deg i₀ + n) (R.mul r x) := I.mul_mem r hx
      have hgc := R.graded_comm x r
      have hmemCast : ∀ {p q : Int} (hpq : p = q) (u : R.comp p),
          I.mem p u → I.mem q (castComp hpq u) := by
        intro p q hpq u hu; cases hpq; exact hu
      have hxr : I.mem (deg i₀ + n) (castComp (Int.add_comm n (deg i₀)) (R.mul x r)) := by
        rw [hgc]
        cases ((n * deg i₀) % 2 == 0)
        · exact I.neg_mem hrx
        · exact hrx
      have hback := hmemCast (Int.add_comm n (deg i₀)).symm _ hxr
      rw [castComp_trans, castComp_rfl] at hback
      exact hback
    let c : (i : Fin (k + 1)) → R.comp ((n + deg i₀) - deg i) := fun i =>
      if h : i = i₀ then castComp (by rw [h, Int.add_sub_cancel]) x
      else R.zero ((n + deg i₀) - deg i)
    have hLin : linComb (quotMod R I) deg b (n + deg i₀) c = (quotMod R I).zero (n + deg i₀) := by
      dsimp only [linComb]
      rw [finSum_single (quotMod R I) (n + deg i₀) (k + 1) i₀]
      · dsimp only [c]
        rw [dif_pos rfl, castComp_smul_left, castComp_trans, castComp_rfl]
        exact hAnn
      · intro i hi
        dsimp only [c]
        rw [dif_neg hi, mod_zero_smul, castComp_zero_mod]
    have hci0 := hIndep (n + deg i₀) c hLin i₀
    dsimp only [c] at hci0
    rw [dif_pos rfl] at hci0
    rw [← castComp_zero_ring R (by rw [Int.add_sub_cancel] : n = n + deg i₀ - deg i₀)] at hci0
    exact (castComp_eq_iff _ x (R.zero n)).mp hci0

private def principalIdeal (R : GradedCommRing) {d : Int} (a : R.comp d) : GradedIdeal R where
  mem n y := ∃ r : R.comp (n - d), castComp (Int.sub_add_cancel n d) (R.mul r a) = y
  zero_mem n := ⟨R.zero (n - d), by rw [ring_zero_mul, castComp_zero_ring]⟩
  add_mem {n} {x y} := by
    rintro ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
    exact ⟨R.add r₁ r₂, by rw [R.add_mul, castComp_add_ring]⟩
  neg_mem {n} {x} := by
    rintro ⟨r, rfl⟩
    exact ⟨R.neg r, by rw [ring_neg_mul, castComp_neg_ring]⟩
  mul_mem {m n} s {x} := by
    rintro ⟨r, rfl⟩
    refine ⟨castComp (Int.add_sub_assoc m n d).symm (R.mul s r), ?_⟩
    rw [castComp_mul_left, castComp_trans]
    have h1 : castComp ((congrArg (· + d) (Int.add_sub_assoc m n d).symm).trans (Int.sub_add_cancel (m + n) d))
        (R.mul (R.mul s r) a) =
        castComp (congrArg (m + ·) (Int.sub_add_cancel n d))
          (castComp (Int.add_assoc m (n - d) d) (R.mul (R.mul s r) a)) := by
      rw [castComp_trans]
    rw [h1, R.mul_assoc, ← castComp_mul_right]

private theorem mulNegEq (R : GradedCommRing) {m n : Int} (r : R.comp m) (x : R.comp n) :
    R.mul r (R.neg x) = R.neg (R.mul r x) := by
  have hzero : R.mul r (R.zero n) = R.zero (m + n) := by
    have h1 : R.add (R.mul r (R.zero n)) (R.mul r (R.zero n)) = R.mul r (R.zero n) := by
      rw [← R.mul_add, R.zero_add]
    have h2 := congrArg (fun t => R.add t (R.neg (R.mul r (R.zero n)))) h1
    rw [R.add_assoc, R.add_neg, R.add_comm _ (R.zero _), R.zero_add] at h2
    exact h2
  have h1 : R.add (R.mul r x) (R.mul r (R.neg x)) = R.zero (m + n) := by
    rw [← R.mul_add, R.add_neg, hzero]
  have h2 := congrArg (R.add (R.neg (R.mul r x))) h1
  rw [← R.add_assoc, R.add_comm (R.neg _) (R.mul r x), R.add_neg, R.zero_add,
    R.add_comm _ (R.zero _), R.zero_add] at h2
  exact h2

private theorem simple_imp_gradedField (R : GradedCommRing) (hS : IsSimpleGraded R) :
    IsGradedField R := by
  refine ⟨hS.1, fun n x hx => ?_⟩
  have hmemX : (principalIdeal R x).mem n x := by
    refine ⟨castComp (Int.sub_self n).symm R.one, ?_⟩
    rw [castComp_mul_left, castComp_trans]
    exact R.one_mul x
  rcases hS.2 (principalIdeal R x) with hZero | hOne
  · exact False.elim (hx (hZero n x hmemX))
  · obtain ⟨r, hr⟩ := hOne
    let y : R.comp (-n) := castComp (Int.zero_sub n) r
    have hL : castComp (Int.add_left_neg n) (R.mul y x) = R.one := by
      dsimp only [y]
      rw [castComp_mul_left, castComp_trans]
      exact hr
    have hgc := R.graded_comm x y
    cases hpar : ((n * -n) % 2 == 0)
    · have hxy_neg : castComp (Int.add_right_neg n) (R.mul x y) = R.neg R.one := by
        rw [← castComp_trans (Int.add_comm n (-n)) (Int.add_left_neg n) (R.mul x y), hgc, hpar]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [castComp_neg_ring, hL]
      have h1' : castComp ((congrArg (· + (-n)) (Int.add_left_neg n)).trans (Int.zero_add (-n)))
          (R.mul (R.mul y x) y) = y := by
        rw [← castComp_trans (congrArg (· + (-n)) (Int.add_left_neg n)) (Int.zero_add (-n)) (R.mul (R.mul y x) y),
          ← castComp_mul_left R (Int.add_left_neg n) (R.mul y x) y, hL]
        exact R.one_mul y
      have h2' : castComp ((congrArg ((-n) + ·) (Int.add_right_neg n)).trans (Int.add_zero (-n)))
          (R.mul y (R.mul x y)) = R.neg y := by
        rw [← castComp_trans (congrArg ((-n) + ·) (Int.add_right_neg n)) (Int.add_zero (-n)) (R.mul y (R.mul x y)),
          ← castComp_mul_right R (Int.add_right_neg n) y (R.mul x y), hxy_neg, mulNegEq, castComp_neg_ring]
        exact congrArg R.neg (R.mul_one y)
      have hy_eq_neg : y = R.neg y := by
        calc y = castComp ((congrArg (· + (-n)) (Int.add_left_neg n)).trans (Int.zero_add (-n)))
              (R.mul (R.mul y x) y) := h1'.symm
          _ = castComp ((congrArg ((-n) + ·) (Int.add_right_neg n)).trans (Int.add_zero (-n)))
              (R.mul y (R.mul x y)) := by
            rw [← castComp_trans (Int.add_assoc (-n) n (-n))
              ((congrArg ((-n) + ·) (Int.add_right_neg n)).trans (Int.add_zero (-n))) (R.mul (R.mul y x) y),
              R.mul_assoc]
          _ = R.neg y := h2' 
      have hR : castComp (Int.add_right_neg n) (R.mul x y) = R.one := by
        have h1 : R.mul x y = R.mul x (R.neg y) := congrArg (R.mul x) hy_eq_neg
        rw [mulNegEq] at h1
        have h2 := congrArg (castComp (Int.add_right_neg n)) h1
        rw [castComp_neg_ring, hxy_neg] at h2
        have hnn : R.neg (R.neg R.one) = R.one := by
          have h := congrArg (R.add R.one) (R.add_neg (R.neg R.one))
          rw [← R.add_assoc, R.add_neg, R.zero_add, ring_add_zero] at h
          exact h
        rw [hnn] at h2
        exact hxy_neg.trans h2
      exact ⟨y, hR, hL⟩
    · have hR : castComp (Int.add_right_neg n) (R.mul x y) = R.one := by
        rw [← castComp_trans (Int.add_comm n (-n)) (Int.add_left_neg n) (R.mul x y), hgc, hpar]
        simp only [↓reduceIte]
        exact hL
      exact ⟨y, hR, hL⟩

private theorem part1_equiv (R : GradedCommRing) (hNT : IsNontrivial R) :
    (IsGradedField R ↔ IsSimpleGraded R) ∧
    (IsGradedField R ↔ ∀ I : GradedIdeal R, IsFreeFinGradedMod R (quotMod R I)) ∧
    (IsGradedField R ↔ ∀ M : GradedMod R, IsFinGenGradedMod R M → IsFreeFinGradedMod R M) := by
  have h14 : IsGradedField R → ∀ M : GradedMod R, IsFinGenGradedMod R M → IsFreeFinGradedMod R M := by
    intro hF M ⟨k, deg, g, hSpan⟩
    exact gradedField_finGen_free_aux R hF M k deg g hSpan
  have h43 : (∀ M : GradedMod R, IsFinGenGradedMod R M → IsFreeFinGradedMod R M) →
      (∀ I : GradedIdeal R, IsFreeFinGradedMod R (quotMod R I)) :=
    fun h I => h (quotMod R I) (quotMod_finGen R I)
  have h32 : (∀ I : GradedIdeal R, IsFreeFinGradedMod R (quotMod R I)) → IsSimpleGraded R := by
    intro h
    refine ⟨hNT, fun I => ?_⟩
    by_cases h1 : I.mem 0 R.one
    · exact Or.inr h1
    · exact Or.inl (quotMod_free_imp_ideal_trivial R I h1 (h I))
  have h21 : IsSimpleGraded R → IsGradedField R := simple_imp_gradedField R
  exact ⟨⟨fun h => h32 (h43 (h14 h)), h21⟩,
         ⟨fun h => h43 (h14 h), fun h => h21 (h32 h)⟩,
         ⟨h14, fun h => h21 (h32 (h43 h))⟩⟩

/-! ## Section 3: Part 2 — Graded Field Structure & Periodicity Theorem -/

private theorem nat_min_exists (P : Nat → Prop) :
    (∃ n, P n) → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  rintro ⟨n, hn⟩
  have aux : ∀ k, P k → ∃ m, P m ∧ ∀ j, j < m → ¬ P j := fun k =>
    WellFounded.induction (C := fun a => P a → ∃ m, P m ∧ ∀ j, j < m → ¬ P j)
      Nat.lt_wfRel.wf k (fun a ih ha => by
        by_cases hlt : ∃ j, j < a ∧ P j
        · obtain ⟨j, hja, hj⟩ := hlt
          exact ih j hja hj
        · exact ⟨a, ha, fun j hja hj => hlt ⟨j, hja, hj⟩⟩)
  exact aux n hn

private theorem int_succ_mul (k : Nat) (d : Int) :
    d + (k : Int) * d = ((k + 1 : Nat) : Int) * d := by
  rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Int.add_comm]

private def ringPow (R : GradedCommRing) {d : Int} (u : R.comp d) :
    (k : Nat) → R.comp ((k : Int) * d)
  | 0 => castComp (by simp : (0 : Int) = ((0 : Nat) : Int) * d) R.one
  | k + 1 => castComp (int_succ_mul k d) (R.mul u (ringPow R u k))

private theorem gradedField_mul_ne_zero (R : GradedCommRing) (hF : IsGradedField R)
    {m n : Int} {x : R.comp m} {y : R.comp n} (hx : x ≠ R.zero m) (hy : y ≠ R.zero n) :
    R.mul x y ≠ R.zero (m + n) := by
  intro hxy
  obtain ⟨xInv, _, hxL⟩ := hF.2 m x hx
  have h1 := congrArg (R.mul xInv) hxy
  rw [ring_mul_zero, ← R.mul_assoc] at h1
  have h2 : R.mul xInv x = castComp (Int.add_left_neg m).symm R.one := by
    rw [← hxL, castComp_trans, castComp_rfl]
  rw [h2, castComp_mul_left, castComp_trans] at h1
  have h3 := congrArg (castComp (by omega : (-m) + (m + n) = n)) h1
  rw [castComp_trans, castComp_zero_ring] at h3
  exact hy (R.one_mul y ▸ h3)

private theorem ringPow_ne_zero (R : GradedCommRing) (hF : IsGradedField R)
    {d : Int} {u : R.comp d} (hu : u ≠ R.zero d) :
    ∀ k : Nat, ringPow R u k ≠ R.zero ((k : Int) * d)
  | 0 => by
    dsimp only [ringPow]
    intro h
    rw [← castComp_zero_ring R (by simp : (0 : Int) = ((0 : Nat) : Int) * d)] at h
    exact hF.1 ((castComp_eq_iff _ R.one (R.zero 0)).mp h)
  | k + 1 => by
    dsimp only [ringPow]
    intro h
    rw [← castComp_zero_ring R (int_succ_mul k d)] at h
    exact gradedField_mul_ne_zero R hF hu (ringPow_ne_zero R hF hu k)
      ((castComp_eq_iff _ _ _).mp h)

private theorem gradedField_inv_ne_zero (R : GradedCommRing) (hF : IsGradedField R)
    {n : Int} {x : R.comp n} {y : R.comp (-n)}
    (hR : castComp (Int.add_right_neg n) (R.mul x y) = R.one) : y ≠ R.zero (-n) := by
  intro hy
  rw [hy, ring_mul_zero, castComp_zero_ring] at hR
  exact hF.1 hR.symm

private theorem part2_structure (R : GradedCommRing) (hF : IsGradedField R) :
    (∀ x y : R.comp 0, R.mul x y = R.mul y x) ∧
    (∀ x : R.comp 0, x ≠ R.zero 0 →
      ∃ y : R.comp 0, castComp (Int.add_zero 0) (R.mul x y) = R.one) ∧
    ((∀ (n : Int), n ≠ 0 → ∀ x : R.comp n, x = R.zero n) ∨
      ∃ d : Nat, d > 0 ∧
        (∃ u : R.comp (d : Int), u ≠ R.zero (d : Int)) ∧
        (∀ n : Int, (∃ x : R.comp n, x ≠ R.zero n) ↔ (d : Int) ∣ n) ∧
        (R.add R.one R.one ≠ R.zero 0 → d % 2 = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact R.graded_comm x y
  · intro x hx
    obtain ⟨y, hR, _⟩ := hF.2 0 x hx
    exact ⟨y, hR⟩
  · by_cases hConc : ∀ (n : Int), n ≠ 0 → ∀ x : R.comp n, x = R.zero n
    · exact Or.inl hConc
    · right
      have hExNZ : ∃ (n : Int) (x : R.comp n), n ≠ 0 ∧ x ≠ R.zero n :=
        Classical.byContradiction (fun h => hConc (fun n hn x =>
          Classical.byContradiction (fun hx => h ⟨n, x, hn, hx⟩)))
      obtain ⟨n₀, x₀, hn₀, hx₀⟩ := hExNZ
      have hPosEx : ∃ m : Nat, m > 0 ∧ ∃ v : R.comp (m : Int), v ≠ R.zero (m : Int) := by
        by_cases hpos : n₀ > 0
        · refine ⟨n₀.toNat, by omega, castComp (by omega : n₀ = (n₀.toNat : Int)) x₀, ?_⟩
          intro h
          rw [← castComp_zero_ring R (by omega : n₀ = (n₀.toNat : Int))] at h
          exact hx₀ ((castComp_eq_iff _ _ _).mp h)
        · obtain ⟨y₀, hR₀, _⟩ := hF.2 n₀ x₀ hx₀
          have hy₀ := gradedField_inv_ne_zero R hF hR₀
          refine ⟨(-n₀).toNat, by omega, castComp (by omega : -n₀ = ((-n₀).toNat : Int)) y₀, ?_⟩
          intro h
          rw [← castComp_zero_ring R (by omega : -n₀ = ((-n₀).toNat : Int))] at h
          exact hy₀ ((castComp_eq_iff _ _ _).mp h)
      obtain ⟨d, ⟨hdPos, u, hu⟩, hMin⟩ :=
        nat_min_exists (fun m => m > 0 ∧ ∃ v : R.comp (m : Int), v ≠ R.zero (m : Int)) hPosEx
      obtain ⟨uInv, huR, _⟩ := hF.2 (d : Int) u hu
      have huInv : uInv ≠ R.zero (-(d : Int)) := gradedField_inv_ne_zero R hF huR
      have hPowInt : ∀ k : Int, ∃ z : R.comp (k * (d : Int)), z ≠ R.zero (k * (d : Int)) := by
        intro k
        by_cases hk : k ≥ 0
        · have heq : (k.toNat : Int) * (d : Int) = k * (d : Int) := by
            have : (k.toNat : Int) = k := by omega
            rw [this]
          refine ⟨castComp heq (ringPow R u k.toNat), ?_⟩
          intro h
          rw [← castComp_zero_ring R heq] at h
          exact ringPow_ne_zero R hF hu k.toNat ((castComp_eq_iff _ _ _).mp h)
        · have heq : ((-k).toNat : Int) * (-(d : Int)) = k * (d : Int) := by
            have h1 : ((-k).toNat : Int) = -k := by omega
            rw [h1, Int.neg_mul_neg]
          refine ⟨castComp heq (ringPow R uInv (-k).toNat), ?_⟩
          intro h
          rw [← castComp_zero_ring R heq] at h
          exact ringPow_ne_zero R hF huInv (-k).toNat ((castComp_eq_iff _ _ _).mp h)
      refine ⟨d, hdPos, ⟨u, hu⟩, fun n => ?_, fun hTwo => ?_⟩
      · constructor
        · rintro ⟨x, hx⟩
          let q : Int := n / (d : Int)
          let r : Int := n % (d : Int)
          have hdiv : (d : Int) * q + r = n := Int.mul_ediv_add_emod n (d : Int)
          have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
          have hrd : r < (d : Int) := Int.emod_lt_of_pos n (by omega)
          obtain ⟨z, hz⟩ := hPowInt (-q)
          have hmul := gradedField_mul_ne_zero R hF hz hx
          have hdeg : (-q) * (d : Int) + n = (r.toNat : Int) := by
            have : (r.toNat : Int) = r := by omega
            have hcomm : (-q) * (d : Int) = -((d : Int) * q) := by
              rw [Int.neg_mul, Int.mul_comm]
            omega
          have hr_ne : castComp hdeg (R.mul z x) ≠ R.zero (r.toNat : Int) := by
            intro h
            rw [← castComp_zero_ring R hdeg] at h
            exact hmul ((castComp_eq_iff _ _ _).mp h)
          have hrZero : r.toNat = 0 := by
            by_cases h0 : r.toNat = 0
            · exact h0
            · have hlt : r.toNat < d := by omega
              exact False.elim (hMin r.toNat hlt ⟨by omega, _, hr_ne⟩)
          have hrEq : r = 0 := by omega
          exact ⟨q, by omega⟩
        · rintro ⟨k, rfl⟩
          obtain ⟨z, hz⟩ := hPowInt k
          have hcomm : k * (d : Int) = (d : Int) * k := Int.mul_comm k (d : Int)
          refine ⟨castComp hcomm z, ?_⟩
          intro h
          rw [← castComp_zero_ring R hcomm] at h
          exact hz ((castComp_eq_iff _ _ _).mp h)
      · by_cases heven : d % 2 = 0
        · exact heven
        · exfalso
          have hodd : (((d : Int) * (d : Int)) % 2 == 0) = false := by
            have h1 : (d * d) % 2 = 1 := by
              have hd1 : d % 2 = 1 := by omega
              rw [Nat.mul_mod, hd1]
            have h2 : ((d : Int) * (d : Int)) % 2 = 1 := by omega
            rw [h2]; rfl
          have hgc := R.graded_comm u u
          rw [hodd] at hgc
          simp only [castComp_rfl, Bool.false_eq_true, ↓reduceIte] at hgc
          have huu : R.mul u u = R.neg (R.mul u u) := hgc
          have hsum : R.add (R.mul u u) (R.mul u u) = R.zero ((d : Int) + (d : Int)) := by
            calc R.add (R.mul u u) (R.mul u u)
                = R.add (R.neg (R.mul u u)) (R.mul u u) := congrArg (fun t => R.add t (R.mul u u)) huu
              _ = R.zero ((d : Int) + (d : Int)) := ring_neg_add R (R.mul u u)
          have htwo_mul : R.mul (R.add R.one R.one) (R.mul u u) =
              R.zero (0 + ((d : Int) + (d : Int))) := by
            rw [R.add_mul]
            have h1 : R.mul R.one (R.mul u u) = castComp (Int.zero_add _).symm (R.mul u u) := by
              exact (castComp_eq_iff (Int.zero_add _) _ _).mp (by
                rw [castComp_trans, castComp_rfl]; exact R.one_mul (R.mul u u))
            rw [h1, ← castComp_add_ring, hsum, castComp_zero_ring]
          have huu_ne : R.mul u u ≠ R.zero ((d : Int) + (d : Int)) :=
            gradedField_mul_ne_zero R hF hu hu
          exact gradedField_mul_ne_zero R hF hTwo huu_ne htwo_mul

/-! ## Section 4: Part 3 — Hopkins–Smith Separation via `D(𝔽_2, d)` -/

private theorem dualNumbersF2_cast_val (d : Int) (hd : d ≠ 0) {p q : Int} (hpq : p = q)
    (u : (dualNumbersF2 d hd).comp p) :
    (castComp (C := (dualNumbersF2 d hd).comp) hpq u).1 = u.1 := by
  cases hpq; rfl

private theorem baseChangeDual_free (d : Int) (hd : d ≠ 0) (k : Nat) (deg : Fin k → Int) :
    IsFreeFinGradedMod (dualNumbersF2 d hd) (baseChangeDual d hd k deg) := by
  let R := dualNumbersF2 d hd
  let M := baseChangeDual d hd k deg
  let b : (i : Fin k) → M.comp (deg i) := fun i j =>
    if h : j = i then castComp (by rw [h, Int.sub_self] : (0 : Int) = deg i - deg j) R.one
    else R.zero (deg i - deg j)
  have hEval : ∀ (n : Int) (c : (i : Fin k) → R.comp (n - deg i)) (j : Fin k),
      linComb M deg b n c j = c j := by
    intro n c j
    have hcastM : ∀ {p q : Int} (hpq : p = q) (v : M.comp p),
        (castComp (C := M.comp) hpq v j).1 = (v j).1 := by
      intro p q hpq v; cases hpq; rfl
    have hterm : ∀ i : Fin k,
        castComp (Int.sub_add_cancel n (deg i)) (M.smul (c i) (b i)) j =
        if h : j = i then castComp (by rw [h]) (c i) else R.zero (n - deg j) := by
      intro i
      by_cases hji : j = i
      · rw [dif_pos hji]
        apply Subtype.ext
        rw [hcastM, dualNumbersF2_cast_val]
        change (castComp (Int.add_sub_assoc (n - deg i) (deg i) (deg j)).symm
          (R.mul (c i) (b i j))).1 = (c i).1
        rw [dualNumbersF2_cast_val]
        dsimp only [b]
        rw [dif_pos hji]
        rw [castComp_mul_right, dualNumbersF2_cast_val]
        have hm := R.mul_one (c i)
        have hv := congrArg Subtype.val hm
        rw [dualNumbersF2_cast_val] at hv
        exact hv
      · rw [dif_neg hji]
        apply Subtype.ext
        rw [hcastM]
        change (castComp (Int.add_sub_assoc (n - deg i) (deg i) (deg j)).symm
          (R.mul (c i) (b i j))).1 = (R.zero (n - deg j)).1
        rw [dualNumbersF2_cast_val]
        dsimp only [b]
        rw [dif_neg hji, ring_mul_zero]
        rfl
    have hcomp_zero : ∀ (p : Nat) (g : Fin p → M.comp n),
        (∀ i, g i j = R.zero (n - deg j)) → finSum M n p g j = R.zero (n - deg j) := by
      intro p
      induction p with
      | zero => intro _ _; rfl
      | succ p ihp =>
        intro g hg
        change R.add (finSum M n p (fun i => g i.castSucc) j) (g (Fin.last p) j) = R.zero (n - deg j)
        rw [ihp (fun i => g i.castSucc) (fun i => hg i.castSucc), hg (Fin.last p), R.zero_add]
    have hcomp_add : ∀ (m : Nat) (i₀ : Fin m) (f : Fin m → M.comp n),
        (∀ i, i ≠ i₀ → f i j = R.zero (n - deg j)) → finSum M n m f j = f i₀ j := by
      intro m
      induction m with
      | zero => intro i₀; exact Fin.elim0 i₀
      | succ m ih =>
        intro i₀ f
        refine Fin.lastCases ?_ (fun i' => ?_) i₀
        · intro h0
          change R.add (finSum M n m (fun i => f i.castSucc) j) (f (Fin.last m) j) = f (Fin.last m) j
          rw [hcomp_zero m (fun i => f i.castSucc) (fun i => h0 i.castSucc (fin_castSucc_ne_last i)),
            R.zero_add]
        · intro h0
          have hlast : f (Fin.last m) j = R.zero (n - deg j) :=
            h0 (Fin.last m) (fin_castSucc_ne_last i').symm
          change R.add (finSum M n m (fun i => f i.castSucc) j) (f (Fin.last m) j) = f i'.castSucc j
          rw [hlast, ring_add_zero]
          exact ih i' (fun i => f i.castSucc) (fun i hi =>
            h0 i.castSucc (fun heq => hi (Fin.castSucc_inj.mp heq)))
    dsimp only [linComb]
    rw [hcomp_add k j _ (fun i hi => by rw [hterm i, dif_neg (Ne.symm hi)])]
    rw [hterm j, dif_pos rfl, castComp_rfl]
  refine ⟨k, deg, b, fun n x => ⟨x, funext fun j => hEval n x j⟩, fun n c hc j => ?_⟩
  have hj := congrFun hc j
  rw [hEval n c j] at hj
  exact hj

private theorem part3_separation (d : Int) (hd : d ≠ 0) :
    (∀ (k : Nat) (deg : Fin k → Int),
      IsFreeFinGradedMod (dualNumbersF2 d hd) (baseChangeDual d hd k deg)) ∧
    ¬ IsGradedField (dualNumbersF2 d hd) ∧
    ¬ IsFreeFinGradedMod (dualNumbersF2 d hd)
        (quotMod (dualNumbersF2 d hd) (dualEpsIdeal d hd)) := by
  let R := dualNumbersF2 d hd
  let eps : R.comp d := ⟨true, fun _ => Or.inr rfl⟩
  have heps_ne : eps ≠ R.zero d := by
    intro h
    exact Bool.noConfusion (congrArg Subtype.val h)
  refine ⟨baseChangeDual_free d hd, ?_, ?_⟩
  · intro hF
    obtain ⟨y, hR, _⟩ := hF.2 d eps heps_ne
    have hyF : y.1 = false := by
      cases hy : y.1
      · rfl
      · rcases y.2 hy with h1 | h2 <;> omega
    have hval := congrArg Subtype.val hR
    rw [dualNumbersF2_cast_val] at hval
    dsimp only [R, dualNumbersF2, eps] at hval
    rw [hyF] at hval
    exact Bool.noConfusion hval
  · intro hFree
    have hProp : ¬ (dualEpsIdeal d hd).mem 0 R.one := by
      intro h
      exact hd (h rfl).symm
    have hTriv := quotMod_free_imp_ideal_trivial R (dualEpsIdeal d hd) hProp hFree
    exact heps_ne (hTriv d eps (fun _ => rfl))

/-! ## Section 5: Part 4 — Non-Vacuous Realization of Both Graded-Field Branches -/

private theorem part4_realization :
    (IsGradedField concentratedF2 ∧
      ∀ (n : Int), n ≠ 0 → ∀ x : concentratedF2.comp n, x = concentratedF2.zero n) ∧
    (∀ (d : Nat), d > 0 →
      IsGradedField (laurentFieldF2 d) ∧
      ∃ u : (laurentFieldF2 d).comp (d : Int), u ≠ (laurentFieldF2 d).zero (d : Int)) := by
  have hcastC : ∀ {p q : Int} (hpq : p = q) (u : concentratedF2.comp p),
      (castComp (C := concentratedF2.comp) hpq u).1 = u.1 := by
    intro p q hpq u; cases hpq; rfl
  have hcastL : ∀ (d : Nat) {p q : Int} (hpq : p = q) (u : (laurentFieldF2 d).comp p),
      (castComp (C := (laurentFieldF2 d).comp) hpq u).1 = u.1 := by
    intro d p q hpq u; cases hpq; rfl
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun d _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro h
    exact Bool.noConfusion (congrArg Subtype.val h)
  · intro n x hx
    have hxt : x.1 = true := by
      cases h : x.1
      · exact False.elim (hx (Subtype.ext h))
      · rfl
    have hn0 : n = 0 := x.2 hxt
    refine ⟨⟨true, fun _ => by rw [hn0]; rfl⟩, ?_, ?_⟩
    · apply Subtype.ext; rw [hcastC]; dsimp only [concentratedF2]; rw [hxt]; rfl
    · apply Subtype.ext; rw [hcastC]; dsimp only [concentratedF2]; rw [hxt]; rfl
  · intro n hn x
    apply Subtype.ext
    cases h : x.1
    · rfl
    · exact False.elim (hn (x.2 h))
  · intro h
    exact Bool.noConfusion (congrArg Subtype.val h)
  · intro n x hx
    have hxt : x.1 = true := by
      cases h : x.1
      · exact False.elim (hx (Subtype.ext h))
      · rfl
    obtain ⟨k, hk⟩ := x.2 hxt
    refine ⟨⟨true, fun _ => ⟨-k, by rw [Int.mul_neg, ← hk]⟩⟩, ?_, ?_⟩
    · apply Subtype.ext; rw [hcastL]; dsimp only [laurentFieldF2]; rw [hxt]; rfl
    · apply Subtype.ext; rw [hcastL]; dsimp only [laurentFieldF2]; rw [hxt]; rfl
  · refine ⟨⟨true, fun _ => ⟨1, (Int.mul_one (d : Int)).symm⟩⟩, ?_⟩
    intro h
    exact Bool.noConfusion (congrArg Subtype.val h)

end OMA_mo_401551_Proof

theorem OMA.solution : type_of% @OMA.S_mo_401551.main :=
  ⟨OMA_mo_401551_Proof.part1_equiv,
   OMA_mo_401551_Proof.part2_structure,
   OMA_mo_401551_Proof.part3_separation,
   OMA_mo_401551_Proof.part4_realization⟩
