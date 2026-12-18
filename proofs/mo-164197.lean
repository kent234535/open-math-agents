import OMAStatements.S_mo_164197
import Mathlib.Init

/-!
# Proof of Hochschild Homology and Cohomology of Constructible Sheaves (`mo-164197`)

Constructive (zero-`Classical.choice`) proof of all four pillars of `OMA.S_mo_164197.main`:
1. `HH_0(I(P, Z)) ~= Z^{|P|}` via diagonal trace and elementary commutators `[e_a, c * e_{a,b}] = c * e_{a,b}`.
2. `HH_n^S(I(P, Z)) = 0` for `n >= 1` via poset antisymmetry forcing every `CyclicChain` to be constant.
3. Gerstenhaber-Schack cochain isomorphism `C^*_S(I(P, Z), I(P, Z)) ~= C^*(N(P); Z)` and `S^1` cohomology.
4. `HH_0(Z[G]) ~= Z[Conj(G)]` via computable minimum conjugacy-class representatives, and `HH_1(Z[Z/2Z]) != 0`.
-/

namespace OMA.S_mo_164197

/-! ## Section 0: Core `finSumInt` and `altSign` Arithmetic -/

private theorem finSumInt_nil (f : Fin 0 → Int) : finSumInt f = 0 := rfl

private theorem finSumInt_succ {n : Nat} (f : Fin (n + 1) → Int) :
    finSumInt f = finSumInt (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩ := rfl

private theorem finSumInt_two (f : Fin 2 → Int) :
    finSumInt f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  rw [finSumInt_succ, finSumInt_succ, finSumInt_nil]
  dsimp only
  exact congrArg (· + f ⟨1, by decide⟩) (Int.zero_add _)

private theorem finSumInt_three (f : Fin 3 → Int) :
    finSumInt f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  rw [finSumInt_succ, finSumInt_two]

private theorem finSumInt_zero : ∀ {n : Nat}, finSumInt (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
    rw [finSumInt_succ]
    rw [@finSumInt_zero n]
    omega

private theorem finSumInt_congr :
    ∀ {n : Nat} {f g : Fin n → Int}, (∀ i, f i = g i) → finSumInt f = finSumInt g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [finSumInt_succ, finSumInt_succ]
    rw [finSumInt_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSumInt_add :
    ∀ {n : Nat} (f g : Fin n → Int),
      finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    rw [finSumInt_succ, finSumInt_succ, finSumInt_succ]
    rw [finSumInt_add (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

private theorem finSumInt_sub :
    ∀ {n : Nat} (f g : Fin n → Int),
      finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    rw [finSumInt_succ, finSumInt_succ, finSumInt_succ]
    rw [finSumInt_sub (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

private theorem finSumInt_mul_left :
    ∀ {n : Nat} (c : Int) (f : Fin n → Int),
      finSumInt (fun i => c * f i) = c * finSumInt f
  | 0, _, _ => by rw [finSumInt_nil, finSumInt_nil]; omega
  | n + 1, c, f => by
    rw [finSumInt_succ, finSumInt_succ]
    rw [finSumInt_mul_left c (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    exact (Int.mul_add c _ _).symm

private theorem finSumInt_mul_right :
    ∀ {n : Nat} (f : Fin n → Int) (c : Int),
      finSumInt (fun i => f i * c) = finSumInt f * c
  | 0, _, _ => by rw [finSumInt_nil, finSumInt_nil]; omega
  | n + 1, f, c => by
    rw [finSumInt_succ, finSumInt_succ]
    rw [finSumInt_mul_right (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c]
    exact (Int.add_mul _ _ c).symm

private theorem finSumInt_single :
    ∀ {n : Nat} (k : Fin n) (v : Int),
      finSumInt (fun i : Fin n => if i = k then v else 0) = v
  | 0, k, _ => absurd k.isLt (Nat.not_lt_zero _)
  | n + 1, k, v => by
    rw [finSumInt_succ]
    by_cases hk : k.val = n
    · have hkeq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k := Fin.ext hk.symm
      rw [if_pos hkeq]
      have hrest : finSumInt (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else 0) = 0 := by
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := by
            intro heq
            have : i.val = k.val := congrArg Fin.val heq
            omega
          rw [if_neg hne]
      rw [hrest]
      omega
    · have hklt : k.val < n := by omega
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro heq
        exact hk (congrArg Fin.val heq).symm
      rw [if_neg hne]
      have hprev : finSumInt (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else 0) = v := by
        rw [finSumInt_congr (g := fun i : Fin n => if i = ⟨k.val, hklt⟩ then v else 0)]
        · exact finSumInt_single ⟨k.val, hklt⟩ v
        · intro i
          by_cases h : i = ⟨k.val, hklt⟩
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k :=
              Fin.ext (show i.val = k.val from congrArg Fin.val h)
            rw [if_pos h1, if_pos h]
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := by
              intro heq
              exact h (Fin.ext (show i.val = k.val from congrArg Fin.val heq))
            rw [if_neg h1, if_neg h]
      rw [hprev]
      omega

private theorem finSumInt_comm :
    ∀ {m n : Nat} (F : Fin m → Fin n → Int),
      finSumInt (fun i : Fin m => finSumInt (fun j : Fin n => F i j)) =
      finSumInt (fun j : Fin n => finSumInt (fun i : Fin m => F i j))
  | 0, n, F => by
    rw [finSumInt_nil]
    have h : finSumInt (fun j : Fin n => finSumInt (fun i : Fin 0 => F i j)) = 0 := by
      rw [finSumInt_congr (g := fun _ => 0)]
      · exact finSumInt_zero
      · intro j; exact finSumInt_nil (fun i : Fin 0 => F i j)
    exact h.symm
  | m + 1, n, F => by
    rw [finSumInt_succ]
    rw [finSumInt_comm (fun i : Fin m => fun j : Fin n => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    rw [← finSumInt_add]
    exact finSumInt_congr (fun _ => rfl)

private theorem finSumInt_succ_front :
    ∀ {n : Nat} (f : Fin (n + 1) → Int),
      finSumInt f = f ⟨0, Nat.zero_lt_succ n⟩ +
        finSumInt (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  | 0, f => by
    rw [finSumInt_succ, finSumInt_nil, finSumInt_nil]
    omega
  | n + 1, f => by
    rw [finSumInt_succ f]
    rw [finSumInt_succ_front (fun i : Fin (n + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rw [finSumInt_succ (fun i : Fin (n + 1) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    dsimp only
    omega

private theorem finSumInt_bijection {n : Nat} (φ ψ : Fin n → Fin n)
    (hψφ : ∀ i, ψ (φ i) = i) (hφψ : ∀ j, φ (ψ j) = j) (f : Fin n → Int) :
    finSumInt (fun i => f (φ i)) = finSumInt f := by
  have h1 : finSumInt (fun i => f (φ i)) =
      finSumInt (fun i => finSumInt (fun j => if j = φ i then f j else 0)) := by
    apply finSumInt_congr
    intro i
    exact (finSumInt_single (φ i) (f (φ i))).symm.trans (by
      apply finSumInt_congr
      intro j
      by_cases h : j = φ i
      · subst h; simp
      · simp [h])
  rw [h1, finSumInt_comm]
  apply finSumInt_congr
  intro j
  have h2 : finSumInt (fun i => if j = φ i then f j else 0) =
      finSumInt (fun i => if i = ψ j then f j else 0) := by
    apply finSumInt_congr
    intro i
    by_cases h : i = ψ j
    · subst h
      rw [if_pos (hφψ j).symm, if_pos rfl]
    · have hne : j ≠ φ i := by
        intro heq
        apply h
        rw [heq, hψφ i]
      rw [if_neg hne, if_neg h]
  rw [h2]
  exact finSumInt_single (ψ j) (f j)

private theorem altSign_zero : altSign 0 = 1 := rfl

private theorem altSign_succ (k : Nat) : altSign (k + 1) = -altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : ¬ ((k + 1) % 2 = 0) := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    omega

private theorem finSumInt_altSign :
    ∀ n : Nat, finSumInt (fun i : Fin (n + 2) => altSign i.val) = if n % 2 = 0 then 0 else 1
  | 0 => by
    rw [finSumInt_two]
    decide
  | n + 1 => by
    rw [finSumInt_succ]
    dsimp only
    rw [finSumInt_altSign n]
    unfold altSign
    by_cases h : n % 2 = 0
    · have h1 : ¬ ((n + 1) % 2 = 0) := by omega
      have h2 : (n + 2) % 2 = 0 := by omega
      rw [if_pos h, if_neg h1, if_pos h2]
      omega
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : ¬ ((n + 2) % 2 = 0) := by omega
      rw [if_neg h, if_pos h1, if_neg h2]
      omega

private def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

private theorem listSumInt_append : ∀ (l1 l2 : List Int),
    listSumInt (l1 ++ l2) = listSumInt l1 + listSumInt l2
  | [], l2 => by simp [listSumInt]
  | x :: xs, l2 => by
    simp only [List.cons_append, listSumInt]
    rw [listSumInt_append xs l2]
    omega

private theorem listSumInt_finRange :
    ∀ {n : Nat} (f : Fin n → Int), listSumInt ((List.finRange n).map f) = finSumInt f
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.finRange_succ_last, List.map_append, listSumInt_append]
    simp only [List.map_cons, List.map_nil, listSumInt]
    rw [List.map_map, finSumInt_succ]
    have hprev := listSumInt_finRange (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hcomp : (f ∘ Fin.castSucc) = (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := rfl
    rw [hcomp, hprev]
    have hlast : Fin.last n = ⟨n, Nat.lt_succ_self n⟩ := rfl
    rw [hlast]
    omega

/-! ## Section 1: Pillar 1 (`HH_0(I(P, Z)) ~= Z^{|P|}`) -/

private theorem incOne_isIncElem (P : FinPoset) : IsIncElem P (incOne P) := by
  intro x y hxy
  unfold incOne
  by_cases h : x = y
  · subst h
    rw [P.le_refl] at hxy
    cases hxy
  · rw [if_neg h]

private theorem incMul_isIncElem (P : FinPoset) {f g : IncAlg P} :
    IsIncElem P (incMul P f g) := by
  intro x z hxz
  unfold incMul
  rw [finSumInt_congr (g := fun _ => 0)]
  · exact finSumInt_zero
  · intro y
    by_cases h : (P.le x y && P.le y z) = true
    · rw [Bool.and_eq_true] at h
      have hle := P.le_trans x y z h.1 h.2
      rw [hle] at hxz
      cases hxz
    · simp [h]

private theorem incMul_one_left (P : FinPoset) {f : IncAlg P} (hf : IsIncElem P f) :
    incMul P (incOne P) f = f := by
  funext x z
  unfold incMul incOne
  by_cases hxz : P.le x z = true
  · have h1 : finSumInt (fun y : Fin P.card =>
        if (P.le x y && P.le y z) = true then (if x = y then 1 else 0) * f y z else 0) =
        finSumInt (fun y : Fin P.card => if y = x then f x z else 0) := by
      apply finSumInt_congr
      intro y
      by_cases hy : y = x
      · subst hy
        rw [P.le_refl, hxz]
        simp
      · have hne : x ≠ y := fun h => hy h.symm
        simp [hy, hne]
    rw [h1]
    exact finSumInt_single x (f x z)
  · have hxzf : P.le x z = false := Bool.eq_false_iff.mpr hxz
    rw [hf x z hxzf]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero
    · intro y
      by_cases hy : (P.le x y && P.le y z) = true
      · rw [Bool.and_eq_true] at hy
        exact absurd (P.le_trans x y z hy.1 hy.2) hxz
      · simp [hy]

private theorem incMul_one_right (P : FinPoset) {f : IncAlg P} (hf : IsIncElem P f) :
    incMul P f (incOne P) = f := by
  funext x z
  unfold incMul incOne
  by_cases hxz : P.le x z = true
  · have h1 : finSumInt (fun y : Fin P.card =>
        if (P.le x y && P.le y z) = true then f x y * (if y = z then 1 else 0) else 0) =
        finSumInt (fun y : Fin P.card => if y = z then f x z else 0) := by
      apply finSumInt_congr
      intro y
      by_cases hy : y = z
      · subst hy
        rw [P.le_refl, hxz]
        simp
      · simp [hy]
    rw [h1]
    exact finSumInt_single z (f x z)
  · have hxzf : P.le x z = false := Bool.eq_false_iff.mpr hxz
    rw [hf x z hxzf]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero
    · intro y
      by_cases hy : (P.le x y && P.le y z) = true
      · rw [Bool.and_eq_true] at hy
        exact absurd (P.le_trans x y z hy.1 hy.2) hxz
      · simp [hy]

private theorem incMul_assoc (P : FinPoset) (f g h : IncAlg P) :
    incMul P (incMul P f g) h = incMul P f (incMul P g h) := by
  funext x w
  unfold incMul
  have hL : finSumInt (fun z : Fin P.card =>
      if (P.le x z && P.le z w) = true then
        finSumInt (fun y : Fin P.card =>
          if (P.le x y && P.le y z) = true then f x y * g y z else 0) * h z w
      else 0) =
      finSumInt (fun z : Fin P.card => finSumInt (fun y : Fin P.card =>
        if (P.le x y && P.le y z && P.le z w) = true then f x y * g y z * h z w else 0)) := by
    apply finSumInt_congr
    intro z
    by_cases hxz : P.le x z = true
    · by_cases hzw : P.le z w = true
      · simp only [hxz, hzw, Bool.and_self, ↓reduceIte]
        rw [← finSumInt_mul_right]
        apply finSumInt_congr
        intro y
        by_cases hxy : P.le x y = true
        · by_cases hyz : P.le y z = true
          · simp [hxy, hyz]
          · simp [hxy, hyz]
        · simp [hxy]
      · simp only [hzw, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact finSumInt_zero.symm
    · simp only [hxz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [finSumInt_congr (g := fun _ => 0)]
      · exact finSumInt_zero.symm
      · intro y
        by_cases hxy : P.le x y = true
        · by_cases hyz : P.le y z = true
          · exact absurd (P.le_trans x y z hxy hyz) hxz
          · simp [hxy, hyz]
        · simp [hxy]
  have hR : finSumInt (fun y : Fin P.card =>
      if (P.le x y && P.le y w) = true then
        f x y * finSumInt (fun z : Fin P.card =>
          if (P.le y z && P.le z w) = true then g y z * h z w else 0)
      else 0) =
      finSumInt (fun y : Fin P.card => finSumInt (fun z : Fin P.card =>
        if (P.le x y && P.le y z && P.le z w) = true then f x y * g y z * h z w else 0)) := by
    apply finSumInt_congr
    intro y
    by_cases hxy : P.le x y = true
    · by_cases hyw : P.le y w = true
      · simp only [hxy, hyw, Bool.and_self, ↓reduceIte]
        rw [← finSumInt_mul_left]
        apply finSumInt_congr
        intro z
        by_cases hyz : P.le y z = true
        · by_cases hzw : P.le z w = true
          · simp only [hyz, hzw, Bool.and_self, ↓reduceIte]
            exact (Int.mul_assoc _ _ _).symm
          · simp [hyz, hzw]
        · simp [hyz]
      · simp only [hyw, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero.symm
        · intro z
          by_cases hyz : P.le y z = true
          · by_cases hzw : P.le z w = true
            · exact absurd (P.le_trans y z w hyz hzw) hyw
            · simp [hyz, hzw]
          · simp [hyz]
    · simp only [hxy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact finSumInt_zero.symm
  rw [hL, hR, finSumInt_comm]

private theorem incMul_diag (P : FinPoset) (f g : IncAlg P) (x : Fin P.card) :
    incMul P f g x x = f x x * g x x := by
  unfold incMul
  have h1 : finSumInt (fun y : Fin P.card =>
      if (P.le x y && P.le y x) = true then f x y * g y x else 0) =
      finSumInt (fun y : Fin P.card => if y = x then f x x * g x x else 0) := by
    apply finSumInt_congr
    intro y
    by_cases hy : y = x
    · subst hy
      rw [P.le_refl]
      simp
    · have hfalse : (P.le x y && P.le y x) = false := by
        cases h1 : P.le x y
        · simp
        · cases h2 : P.le y x
          · simp
          · exact absurd (P.le_antisymm x y h1 h2).symm hy
      simp [hy, hfalse]
  rw [h1]
  exact finSumInt_single x (f x x * g x x)

private theorem incComm_diag_zero (P : FinPoset) (f g : IncAlg P) (x : Fin P.card) :
    incComm P f g x x = 0 := by
  unfold incComm
  rw [incMul_diag, incMul_diag, Int.mul_comm (g x x) (f x x)]
  omega

private theorem incListSum_eval (P : FinPoset) (u v : Fin P.card) :
    ∀ ls : List (IncAlg P), incListSum P ls u v = listSumInt (ls.map fun a => a u v)
  | [] => rfl
  | a :: as => by
    simp only [incListSum, incAdd, List.map_cons, listSumInt]
    rw [incListSum_eval P u v as]

private theorem incListSum_comm_diag_zero (P : FinPoset) :
    ∀ (pairs : List (IncAlg P × IncAlg P)) (x : Fin P.card),
      incListSum P (pairs.map fun p => incComm P p.1 p.2) x x = 0
  | [], _ => rfl
  | p :: ps, x => by
    simp only [List.map_cons, incListSum, incAdd]
    rw [incComm_diag_zero, incListSum_comm_diag_zero P ps x]
    omega

private theorem incBasis_isIncElem (P : FinPoset) (a b : Fin P.card) :
    IsIncElem P (incBasis P a b) := by
  intro u v huv
  unfold incBasis
  by_cases h : u = a ∧ v = b ∧ P.le a b = true
  · rcases h with ⟨rfl, rfl, hle⟩
    rw [hle] at huv
    cases huv
  · rw [if_neg h]

private theorem incComm_basis_strict (P : FinPoset) (a b : Fin P.card) (hab : a ≠ b)
    (hle : P.le a b = true) (c : Int) :
    incComm P (incBasis P a a) (fun u v => c * incBasis P a b u v) =
      fun u v => c * incBasis P a b u v := by
  funext u v
  unfold incComm incMul
  have h1 : finSumInt (fun y : Fin P.card =>
      if (P.le u y && P.le y v) = true then
        incBasis P a a u y * (c * incBasis P a b y v)
      else 0) = c * incBasis P a b u v := by
    have hs : finSumInt (fun y : Fin P.card =>
        if (P.le u y && P.le y v) = true then
          incBasis P a a u y * (c * incBasis P a b y v)
        else 0) =
        finSumInt (fun y : Fin P.card => if y = a then c * incBasis P a b u v else 0) := by
      apply finSumInt_congr
      intro y
      by_cases hy : y = a
      · rw [hy, if_pos rfl]
        unfold incBasis
        by_cases hu : u = a
        · rw [hu]
          by_cases hv : v = b
          · rw [hv]
            simp [P.le_refl, hle]
          · simp [hv]
        · simp [hu]
      · rw [if_neg hy]
        unfold incBasis
        simp [hy]
    rw [hs]
    exact finSumInt_single a (c * incBasis P a b u v)
  have h2 : finSumInt (fun y : Fin P.card =>
      if (P.le u y && P.le y v) = true then
        c * incBasis P a b u y * incBasis P a a y v
      else 0) = 0 := by
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero
    · intro y
      unfold incBasis
      by_cases hyb : y = b
      · rw [hyb]
        have hba : b ≠ a := fun h => hab h.symm
        simp [hba]
      · simp [hyb]
  rw [h1, h2]
  omega

private theorem listSumInt_flatMap {α : Type} (l : List α) (f : α → List Int) :
    listSumInt (l.flatMap f) = listSumInt (l.map fun x => listSumInt (f x)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_cons, listSumInt]
    rw [listSumInt_append, ih]

private theorem incDiag_zero_imp_inIncCommSubgrp (P : FinPoset) (h : IncAlg P)
    (hh : IsIncElem P h) (hdiag : incDiag P h = fun _ => 0) :
    InIncCommSubgrp P h := by
  let mkPair : Fin P.card → Fin P.card → IncAlg P × IncAlg P := fun a b =>
    if a ≠ b ∧ P.le a b = true then
      (incBasis P a a, fun u v => h a b * incBasis P a b u v)
    else
      (incZero P, incZero P)
  let pairs : List (IncAlg P × IncAlg P) :=
    (List.finRange P.card).flatMap (fun a => (List.finRange P.card).map (fun b => mkPair a b))
  refine ⟨pairs, ?_, ?_⟩
  · intro p hp
    simp only [pairs, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨a, _, b, _, rfl⟩
    dsimp only [mkPair]
    split
    · refine ⟨incBasis_isIncElem P a a, ?_⟩
      intro u v huv
      dsimp only
      rw [incBasis_isIncElem P a b u v huv]
      omega
    · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · funext u v
    rw [incListSum_eval, List.map_map]
    simp only [pairs, List.map_flatMap, List.map_map]
    rw [listSumInt_flatMap]
    dsimp only [Function.comp_def]
    have hstep : (List.finRange P.card).map (fun a =>
        listSumInt ((List.finRange P.card).map (fun b =>
          incComm P (mkPair a b).1 (mkPair a b).2 u v))) =
        (List.finRange P.card).map (fun a =>
          finSumInt (fun b : Fin P.card =>
            if a ≠ b ∧ P.le a b = true then h a b * incBasis P a b u v else 0)) := by
      apply List.map_congr_left
      intro a _
      rw [listSumInt_finRange]
      apply finSumInt_congr
      intro b
      dsimp only [mkPair]
      by_cases hcond : a ≠ b ∧ P.le a b = true
      · rw [if_pos hcond, if_pos hcond]
        have heq := incComm_basis_strict P a b hcond.1 hcond.2 (h a b)
        exact congrFun (congrFun heq u) v
      · rw [if_neg hcond, if_neg hcond]
        unfold incComm incMul incZero
        simp only [Int.zero_mul, ite_self, finSumInt_zero, Int.sub_self]
    rw [hstep, listSumInt_finRange]
    have hinner : ∀ a : Fin P.card,
        finSumInt (fun b : Fin P.card =>
          if a ≠ b ∧ P.le a b = true then h a b * incBasis P a b u v else 0) =
        if a = u then h u v else 0 := by
      intro a
      by_cases hau : a = u
      · subst hau
        have hsub : finSumInt (fun b : Fin P.card =>
            if a ≠ b ∧ P.le a b = true then h a b * incBasis P a b a v else 0) =
            finSumInt (fun b : Fin P.card => if b = v then h a v else 0) := by
          apply finSumInt_congr
          intro b
          by_cases hbv : b = v
          · subst hbv
            by_cases hab : a = b
            · subst hab
              have hd : h a a = 0 := congrFun hdiag a
              simp [hd]
            · by_cases hle : P.le a b = true
              · unfold incBasis
                simp [hab, hle]
              · have hlef : P.le a b = false := Bool.eq_false_iff.mpr hle
                rw [hh a b hlef]
                simp [hle]
          · unfold incBasis
            have hvb : v ≠ b := fun h => hbv h.symm
            simp [hbv, hvb]
        rw [hsub, if_pos rfl]
        exact finSumInt_single v (h a v)
      · rw [if_neg hau]
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero
        · intro b
          unfold incBasis
          have hne : ¬ (u = a ∧ v = b ∧ P.le a b = true) := fun h => hau h.1.symm
          simp [hne]
    rw [finSumInt_congr hinner, finSumInt_single u (h u v)]

private theorem pillar1 (P : FinPoset) :
    IsIncElem P (incOne P) ∧
    (∀ f g, IsIncElem P f → IsIncElem P g → IsIncElem P (incMul P f g)) ∧
    (∀ f, IsIncElem P f → incMul P (incOne P) f = f ∧ incMul P f (incOne P) = f) ∧
    (∀ f g h, IsIncElem P f → IsIncElem P g → IsIncElem P h →
      incMul P (incMul P f g) h = incMul P f (incMul P g h)) ∧
    (∀ h, IsIncElem P h → (InIncCommSubgrp P h ↔ incDiag P h = fun _ => 0)) ∧
    (∀ d : Fin P.card → Int, ∃ f : IncAlg P, IsIncElem P f ∧ incDiag P f = d) := by
  refine ⟨incOne_isIncElem P, fun _ _ _ _ => incMul_isIncElem P,
    fun f hf => ⟨incMul_one_left P hf, incMul_one_right P hf⟩,
    fun f g h _ _ _ => incMul_assoc P f g h, ?_, ?_⟩
  · intro h hh
    constructor
    · rintro ⟨pairs, _, rfl⟩
      funext x
      exact incListSum_comm_diag_zero P pairs x
    · exact incDiag_zero_imp_inIncCommSubgrp P h hh
  · intro d
    refine ⟨fun u v => if u = v then d u else 0, ?_, ?_⟩
    · intro x y hxy
      dsimp only
      by_cases h : x = y
      · subst h
        rw [P.le_refl] at hxy
        cases hxy
      · rw [if_neg h]
    · funext x
      simp [incDiag]

/-! ## Section 2: Pillar 2 (Relative Hochschild Homology `HH_n^S(I(P, Z)) = 0` for `n >= 1`) -/

private theorem cyclicChain_le_from_zero {P : FinPoset} {n : Nat} (c : CyclicChain P n) :
    ∀ (k : Nat) (hk : k < n + 1),
      P.le (c.verts ⟨0, Nat.zero_lt_succ n⟩) (c.verts ⟨k, hk⟩) = true
  | 0, _ => P.le_refl _
  | k + 1, hk =>
    P.le_trans _ _ _ (cyclicChain_le_from_zero c k (by omega))
      (c.step_le ⟨k, by omega⟩)

private theorem cyclicChain_le_to_last {P : FinPoset} {n : Nat} (c : CyclicChain P n) :
    ∀ (d : Nat) (hd : d ≤ n),
      P.le (c.verts ⟨n - d, by omega⟩) (c.verts ⟨n, Nat.lt_succ_self n⟩) = true
  | 0, _ => P.le_refl _
  | d + 1, hd => by
    have hstep := c.step_le ⟨n - (d + 1), by omega⟩
    have hidx : (⟨n - (d + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨n - d, by omega⟩ :=
      Fin.ext (show n - (d + 1) + 1 = n - d by omega)
    rw [hidx] at hstep
    exact P.le_trans _ _ _ hstep (cyclicChain_le_to_last c d (by omega))

private theorem cyclicChain_const {P : FinPoset} {n : Nat} (c : CyclicChain P n)
    (j : Fin (n + 1)) : c.verts j = c.verts ⟨0, Nat.zero_lt_succ n⟩ := by
  have h1 : P.le (c.verts ⟨0, Nat.zero_lt_succ n⟩) (c.verts j) = true :=
    cyclicChain_le_from_zero c j.val j.isLt
  have h2a := cyclicChain_le_to_last c (n - j.val) (by omega)
  have hidx : (⟨n - (n - j.val), by omega⟩ : Fin (n + 1)) = j :=
    Fin.ext (show n - (n - j.val) = j.val by omega)
  rw [hidx] at h2a
  have h2 : P.le (c.verts j) (c.verts ⟨0, Nat.zero_lt_succ n⟩) = true :=
    P.le_trans _ _ _ h2a c.wrap_le
  exact P.le_antisymm _ _ h2 h1

private def constCyclicChain (P : FinPoset) (n : Nat) (x : Fin P.card) : CyclicChain P n where
  verts := fun _ => x
  step_le := fun _ => P.le_refl x
  wrap_le := P.le_refl x

private theorem cyclicChain_eq_const {P : FinPoset} {n : Nat} (c : CyclicChain P n) :
    c = constCyclicChain P n (c.verts ⟨0, Nat.zero_lt_succ n⟩) := by
  cases c with
  | mk verts step_le wrap_le =>
    dsimp only [constCyclicChain]
    congr
    funext j
    exact cyclicChain_const ⟨verts, step_le, wrap_le⟩ j

private theorem relHHBdry_eq (P : FinPoset) (n : Nat) (α : RelHHChain P (n + 1))
    (c : CyclicChain P n) :
    relHHBdry P n α c =
      (if n % 2 = 0 then 0 else 1) *
        α (constCyclicChain P (n + 1) (c.verts ⟨0, Nat.zero_lt_succ n⟩)) := by
  let x := c.verts ⟨0, Nat.zero_lt_succ n⟩
  unfold relHHBdry
  have hinner : ∀ i : Fin (n + 2),
      finSumInt (fun y : Fin P.card =>
        if hprev : P.le (c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩) y = true then
          if hnext : P.le y (c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩) = true then
            α (cyclicInsert P n c i y hprev hnext)
          else 0
        else 0) = α (constCyclicChain P (n + 1) x) := by
    intro i
    have hsimp : finSumInt (fun y : Fin P.card =>
        if hprev : P.le (c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩) y = true then
          if hnext : P.le y (c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩) = true then
            α (cyclicInsert P n c i y hprev hnext)
          else 0
        else 0) =
        finSumInt (fun y : Fin P.card =>
          if y = x then α (constCyclicChain P (n + 1) x) else 0) := by
      apply finSumInt_congr
      intro y
      have hp_eq : c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩ = x :=
        cyclicChain_const c _
      have hn_eq : c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩ = x :=
        cyclicChain_const c _
      by_cases hyx : y = x
      · rw [if_pos hyx]
        have hprev : P.le (c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩) y = true := by
          rw [hp_eq, hyx]; exact P.le_refl x
        have hnext : P.le y (c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩) = true := by
          rw [hn_eq, hyx]; exact P.le_refl x
        rw [dif_pos hprev, dif_pos hnext]
        have hins : cyclicInsert P n c i y hprev hnext = constCyclicChain P (n + 1) x := by
          have h0 := cyclicChain_eq_const (cyclicInsert P n c i y hprev hnext)
          have hv0 : (cyclicInsert P n c i y hprev hnext).verts ⟨0, Nat.zero_lt_succ (n + 1)⟩ = x := by
            dsimp only [cyclicInsert]
            split
            · exact cyclicChain_const c _
            · split
              · exact hyx
              · exact cyclicChain_const c _
          rw [hv0] at h0
          exact h0
        rw [hins]
      · rw [if_neg hyx]
        by_cases hprev : P.le (c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩) y = true
        · rw [dif_pos hprev]
          by_cases hnext : P.le y (c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩) = true
          · rw [hp_eq] at hprev
            rw [hn_eq] at hnext
            exact absurd (P.le_antisymm y x hnext hprev) hyx
          · rw [dif_neg hnext]
        · rw [dif_neg hprev]
    rw [hsimp]
    exact finSumInt_single x (α (constCyclicChain P (n + 1) x))
  have houter : finSumInt (fun i : Fin (n + 2) =>
      altSign i.val * finSumInt (fun y : Fin P.card =>
        if hprev : P.le (c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩) y = true then
          if hnext : P.le y (c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩) = true then
            α (cyclicInsert P n c i y hprev hnext)
          else 0
        else 0)) =
      finSumInt (fun i : Fin (n + 2) => altSign i.val * α (constCyclicChain P (n + 1) x)) :=
    finSumInt_congr (fun i => by rw [hinner i])
  rw [houter, finSumInt_mul_right, finSumInt_altSign]

private theorem pillar2 (P : FinPoset) :
    (∀ n (α : RelHHChain P (n + 2)), relHHBdry P n (relHHBdry P (n + 1) α) = fun _ => 0) ∧
    (∀ α : RelHHChain P 1, relHHBdry P 0 α = fun _ => 0) ∧
    (∀ n (α : RelHHChain P (n + 1)),
      relHHBdry P n α = (fun _ => 0) →
      ∃ β : RelHHChain P (n + 2), relHHBdry P (n + 1) β = α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n α
    funext c
    rw [relHHBdry_eq, relHHBdry_eq]
    by_cases h : n % 2 = 0
    · simp [h]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]
  · intro α
    funext c
    rw [relHHBdry_eq]
    simp
  · intro n α hα
    by_cases h : n % 2 = 0
    · refine ⟨fun d => α (constCyclicChain P (n + 1) (d.verts ⟨0, Nat.zero_lt_succ (n + 2)⟩)), ?_⟩
      funext d
      rw [relHHBdry_eq]
      have h1 : ¬ ((n + 1) % 2 = 0) := by omega
      rw [if_neg h1, Int.one_mul]
      dsimp only [constCyclicChain]
      exact congrArg α (cyclicChain_eq_const d).symm
    · refine ⟨fun _ => 0, ?_⟩
      funext d
      rw [relHHBdry_eq]
      have h1 : (n + 1) % 2 = 0 := by omega
      rw [if_pos h1, Int.zero_mul]
      have hd0 := congrFun hα (constCyclicChain P n (d.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩))
      rw [relHHBdry_eq, if_neg h, Int.one_mul] at hd0
      dsimp only [constCyclicChain] at hd0
      rw [cyclicChain_eq_const d]
      exact hd0.symm

/-! ## Section 3: Pillar 3 (Gerstenhaber-Schack Isomorphism & `S^1` Cohomology) -/

private theorem nerveSimplex_le_step {P : FinPoset} {n : Nat} (σ : NerveSimplex P n) :
    ∀ (a b : Nat) (ha : a < n + 1) (hb : b < n + 1), a ≤ b →
      P.le (σ.verts ⟨a, ha⟩) (σ.verts ⟨b, hb⟩) = true := by
  intro a b ha hb hab
  induction b with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0
    exact P.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq
      exact P.le_refl _
    · have h1 := ih (by omega) (by omega)
      exact P.le_trans _ _ _ h1 (σ.step_le ⟨b, by omega⟩)

private def gsMap (P : FinPoset) (n : Nat) (φ : RelHHCochain P n) : SimpCochain P n :=
  fun σ => φ.eval σ (σ.verts ⟨0, Nat.zero_lt_succ n⟩) (σ.verts ⟨n, Nat.lt_succ_self n⟩)

private def gsInvMap (P : FinPoset) (n : Nat) (f : SimpCochain P n) : RelHHCochain P n where
  eval := fun σ u v =>
    if u = σ.verts ⟨0, Nat.zero_lt_succ n⟩ ∧ v = σ.verts ⟨n, Nat.lt_succ_self n⟩ then f σ else 0
  bimod := fun σ u v huv => by
    have hne : ¬ (u = σ.verts ⟨0, Nat.zero_lt_succ n⟩ ∧ v = σ.verts ⟨n, Nat.lt_succ_self n⟩) := by
      rintro ⟨hu, hv⟩
      rcases huv with h1 | h2
      · exact h1 hu
      · exact h2 hv
    rw [if_neg hne]

private theorem gsInv_gs (P : FinPoset) (n : Nat) (φ : RelHHCochain P n) :
    gsInvMap P n (gsMap P n φ) = φ := by
  cases φ with
  | mk eval bimod =>
    unfold gsInvMap gsMap
    congr 1
    funext σ u v
    by_cases h : u = σ.verts ⟨0, Nat.zero_lt_succ n⟩ ∧ v = σ.verts ⟨n, Nat.lt_succ_self n⟩
    · rw [if_pos h, h.1, h.2]
    · rw [if_neg h]
      by_cases hu : u = σ.verts ⟨0, Nat.zero_lt_succ n⟩
      · have hv : v ≠ σ.verts ⟨n, Nat.lt_succ_self n⟩ := fun hv => h ⟨hu, hv⟩
        exact (bimod σ u v (Or.inr hv)).symm
      · exact (bimod σ u v (Or.inl hu)).symm

private theorem gs_gsInv (P : FinPoset) (n : Nat) (f : SimpCochain P n) :
    gsMap P n (gsInvMap P n f) = f := by
  funext σ
  simp [gsMap, gsInvMap]

private theorem nerveFace_zero_first (P : FinPoset) (n : Nat) (σ : NerveSimplex P (n + 1)) :
    (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩ =
      σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ := by
  simp [nerveFace]

private theorem nerveFace_zero_last (P : FinPoset) (n : Nat) (σ : NerveSimplex P (n + 1)) :
    (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩ =
      σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
  simp [nerveFace]

private theorem nerveFace_mid_first (P : FinPoset) (n : Nat) (k : Fin n)
    (σ : NerveSimplex P (n + 1)) :
    (nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ).verts
        ⟨0, Nat.zero_lt_succ n⟩ =
      σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
  simp [nerveFace]

private theorem nerveFace_mid_last (P : FinPoset) (n : Nat) (k : Fin n)
    (σ : NerveSimplex P (n + 1)) :
    (nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ).verts
        ⟨n, Nat.lt_succ_self n⟩ =
      σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
  dsimp only [nerveFace]
  have hnot : ¬ (n < k.val + 1) := by omega
  rw [if_neg hnot]

private theorem nerveFace_last_first (P : FinPoset) (n : Nat) (σ : NerveSimplex P (n + 1)) :
    (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩ =
      σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
  simp [nerveFace]

private theorem nerveFace_last_last (P : FinPoset) (n : Nat) (σ : NerveSimplex P (n + 1)) :
    (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩ =
      σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ := by
  dsimp only [nerveFace]
  have hlt : n < n + 1 := Nat.lt_succ_self n
  rw [if_pos hlt]

private theorem hhCobdryEval_bimod (P : FinPoset) (n : Nat) (φ : RelHHCochain P n)
    (σ : NerveSimplex P (n + 1)) (u v : Fin P.card)
    (huv : u ≠ σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩ ∨
           v ≠ σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) :
    hhCobdryEval P n φ σ u v = 0 := by
  unfold hhCobdryEval
  have ht1 : incMul P (incBasis P (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
      (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩))
      (φ.eval (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ)) u v = 0 := by
    unfold incMul
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero
    · intro y
      rcases huv with hu | hv
      · unfold incBasis
        have hne : ¬ (u = σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩ ∧
            y = σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ ∧
            P.le (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
              (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) = true) :=
          fun h => hu h.1
        rw [if_neg hne, Int.zero_mul, ite_self]
      · have h0 := φ.bimod (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ) y v
          (Or.inr (by rw [nerveFace_zero_last]; exact hv))
        rw [h0, Int.mul_zero, ite_self]
  have ht2 : finSumInt (fun k : Fin n =>
      altSign (k.val + 1) *
        φ.eval (nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ) u v) = 0 := by
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero
    · intro k
      have h0 : φ.eval (nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ) u v = 0 := by
        apply φ.bimod
        rcases huv with hu | hv
        · left; rw [nerveFace_mid_first]; exact hu
        · right; rw [nerveFace_mid_last]; exact hv
      rw [h0]
      omega
  have ht3 : incMul P (φ.eval (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ))
      (incBasis P (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
        (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)) u v = 0 := by
    unfold incMul
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero
    · intro y
      rcases huv with hu | hv
      · have h0 := φ.bimod (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ) u y
          (Or.inl (by rw [nerveFace_last_first]; exact hu))
        rw [h0, Int.zero_mul, ite_self]
      · unfold incBasis
        have hne : ¬ (y = σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ ∧
            v = σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ∧
            P.le (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
              (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = true) :=
          fun h => hv h.2.1
        rw [if_neg hne, Int.mul_zero, ite_self]
  rw [ht1, ht2, ht3]
  omega

private def hhCobdryMap (P : FinPoset) (n : Nat) (φ : RelHHCochain P n) :
    RelHHCochain P (n + 1) where
  eval := hhCobdryEval P n φ
  bimod := hhCobdryEval_bimod P n φ

private theorem gs_hhCobdry (P : FinPoset) (n : Nat) (φ : RelHHCochain P n) :
    gsMap P (n + 1) (hhCobdryMap P n φ) = simpCobdry P n (gsMap P n φ) := by
  funext σ
  dsimp only [gsMap, hhCobdryMap, hhCobdryEval, simpCobdry]
  have h1 : incMul P (incBasis P (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
      (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩))
      (φ.eval (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ))
      (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
      (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
      φ.eval (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ)
        ((nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩)
        ((nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩) := by
    unfold incMul
    have hle01 : P.le (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
        (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) = true :=
      σ.step_le ⟨0, Nat.zero_lt_succ n⟩
    have hle1n : P.le (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)
        (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = true :=
      nerveSimplex_le_step σ 1 (n + 1) (Nat.succ_lt_succ (Nat.zero_lt_succ n))
        (Nat.lt_succ_self (n + 1)) (by omega)
    have hs : finSumInt (fun y : Fin P.card =>
        if (P.le (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩) y &&
            P.le y (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)) = true then
          incBasis P (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
            (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)
            (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩) y *
          φ.eval (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ) y
            (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
        else 0) =
        finSumInt (fun y : Fin P.card =>
          if y = σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ then
            φ.eval (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ)
              (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)
              (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
          else 0) := by
      apply finSumInt_congr
      intro y
      by_cases hy : y = σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
      · rw [hy, if_pos rfl]
        unfold incBasis
        rw [hle01, hle1n]
        simp only [Bool.and_self, ↓reduceIte, true_and, Int.one_mul]
      · rw [if_neg hy]
        unfold incBasis
        have hne : ¬ (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩ = σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩ ∧
            y = σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ ∧
            P.le (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
              (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) = true) :=
          fun h => hy h.2.1
        rw [if_neg hne, Int.zero_mul, ite_self]
    rw [hs, finSumInt_single, nerveFace_zero_first, nerveFace_zero_last]
  have h2 : finSumInt (fun k : Fin n =>
      altSign (k.val + 1) *
        φ.eval (nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ)
          (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
          (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)) =
      finSumInt (fun k : Fin n =>
        altSign (k.val + 1) *
          φ.eval (nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ)
            ((nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ).verts
              ⟨0, Nat.zero_lt_succ n⟩)
            ((nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ).verts
              ⟨n, Nat.lt_succ_self n⟩)) := by
    apply finSumInt_congr
    intro k
    rw [nerveFace_mid_first, nerveFace_mid_last]
  have h3 : incMul P (φ.eval (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ))
      (incBasis P (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
        (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))
      (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
      (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
      φ.eval (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ)
        ((nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩)
        ((nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩) := by
    unfold incMul
    have hle0n : P.le (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
        (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) = true :=
      nerveSimplex_le_step σ 0 n (Nat.zero_lt_succ (n + 1))
        (Nat.lt_succ_of_lt (Nat.lt_succ_self n)) (Nat.zero_le n)
    have hlen : P.le (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
        (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = true :=
      σ.step_le ⟨n, Nat.lt_succ_self n⟩
    have hs : finSumInt (fun y : Fin P.card =>
        if (P.le (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩) y &&
            P.le y (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)) = true then
          φ.eval (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ)
            (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩) y *
          incBasis P (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
            (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) y
            (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
        else 0) =
        finSumInt (fun y : Fin P.card =>
          if y = σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ then
            φ.eval (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ)
              (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
              (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
          else 0) := by
      apply finSumInt_congr
      intro y
      by_cases hy : y = σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
      · rw [hy, if_pos rfl]
        unfold incBasis
        rw [hle0n, hlen]
        simp only [Bool.and_self, ↓reduceIte, true_and, Int.mul_one]
      · rw [if_neg hy]
        unfold incBasis
        have hne : ¬ (y = σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ ∧
            σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ∧
            P.le (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
              (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = true) :=
          fun h => hy h.1
        rw [if_neg hne, Int.mul_zero, ite_self]
    rw [hs, finSumInt_single, nerveFace_last_first, nerveFace_last_last]
  rw [h1, h2, h3]
  rw [finSumInt_succ (fun i : Fin (n + 2) =>
    altSign i.val * φ.eval (nerveFace P n i σ)
      ((nerveFace P n i σ).verts ⟨0, Nat.zero_lt_succ n⟩)
      ((nerveFace P n i σ).verts ⟨n, Nat.lt_succ_self n⟩))]
  rw [finSumInt_succ_front (fun i : Fin (n + 1) =>
    altSign i.val * φ.eval (nerveFace P n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ σ)
      ((nerveFace P n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ σ).verts ⟨0, Nat.zero_lt_succ n⟩)
      ((nerveFace P n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ σ).verts ⟨n, Nat.lt_succ_self n⟩))]
  dsimp only
  rw [altSign_zero, Int.one_mul]

private theorem nerveFace_nerveFace (P : FinPoset) (n : Nat) (a b : Fin (n + 2))
    (hab : a.val ≤ b.val) (σ : NerveSimplex P (n + 2)) :
    nerveFace P n a (nerveFace P (n + 1) ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ σ) =
    nerveFace P n b (nerveFace P (n + 1) ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ σ) := by
  dsimp only [nerveFace]
  congr
  funext j
  by_cases h1 : j.val < a.val
  · have h2 : j.val < b.val + 1 := by omega
    have h3 : j.val < b.val := by omega
    simp only [h1, h2, h3, ↓reduceIte]
  · by_cases h2 : j.val < b.val
    · have h3 : j.val + 1 < b.val + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
    · have h3 : ¬ (j.val + 1 < b.val + 1) := by omega
      have h4 : ¬ (j.val + 1 < a.val) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]

private theorem simpCobdry_simpCobdry (P : FinPoset) (n : Nat) (f : SimpCochain P n) :
    simpCobdry P (n + 1) (simpCobdry P n f) = fun _ => 0 := by
  funext σ
  unfold simpCobdry
  let F : Fin (n + 3) → Fin (n + 2) → Int := fun i j =>
    altSign i.val * (altSign j.val * f (nerveFace P n j (nerveFace P (n + 1) i σ)))
  have h0 : finSumInt (fun i : Fin (n + 3) =>
      altSign i.val * finSumInt (fun j : Fin (n + 2) =>
        altSign j.val * f (nerveFace P n j (nerveFace P (n + 1) i σ)))) =
      finSumInt (fun i : Fin (n + 3) => finSumInt (fun j : Fin (n + 2) => F i j)) := by
    apply finSumInt_congr
    intro i
    rw [← finSumInt_mul_left]
  rw [h0]
  have hsplit : finSumInt (fun i : Fin (n + 3) => finSumInt (fun j : Fin (n + 2) => F i j)) =
      finSumInt (fun i : Fin (n + 3) => finSumInt (fun j : Fin (n + 2) =>
        if j.val < i.val then F i j else 0)) +
      finSumInt (fun i : Fin (n + 3) => finSumInt (fun j : Fin (n + 2) =>
        if j.val < i.val then 0 else F i j)) := by
    rw [← finSumInt_add]
    apply finSumInt_congr
    intro i
    rw [← finSumInt_add]
    apply finSumInt_congr
    intro j
    by_cases h : j.val < i.val <;> simp [h]
  rw [hsplit]
  have hA : finSumInt (fun i : Fin (n + 3) => finSumInt (fun j : Fin (n + 2) =>
      if j.val < i.val then F i j else 0)) =
      finSumInt (fun a : Fin (n + 2) => finSumInt (fun b : Fin (n + 2) =>
        if a.val ≤ b.val then F ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ a else 0)) := by
    rw [finSumInt_comm]
    apply finSumInt_congr
    intro a
    rw [finSumInt_succ_front]
    have hz : (if a.val < (⟨0, Nat.zero_lt_succ (n + 2)⟩ : Fin (n + 3)).val then
        F ⟨0, Nat.zero_lt_succ (n + 2)⟩ a else 0) = 0 := by
      simp
    rw [hz, Int.zero_add]
    apply finSumInt_congr
    intro b
    by_cases h : a.val ≤ b.val
    · have hlt : a.val < b.val + 1 := by omega
      simp [h, hlt]
    · have hlt : ¬ (a.val < b.val + 1) := by omega
      simp [h, hlt]
  have hB : finSumInt (fun i : Fin (n + 3) => finSumInt (fun j : Fin (n + 2) =>
      if j.val < i.val then 0 else F i j)) =
      finSumInt (fun a : Fin (n + 2) => finSumInt (fun b : Fin (n + 2) =>
        if a.val ≤ b.val then F ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b else 0)) := by
    rw [finSumInt_succ (fun i : Fin (n + 3) => finSumInt (fun j : Fin (n + 2) =>
      if j.val < i.val then 0 else F i j))]
    dsimp only
    have hlast : finSumInt (fun j : Fin (n + 2) =>
        if j.val < (⟨n + 2, Nat.lt_succ_self (n + 2)⟩ : Fin (n + 3)).val then 0 else
          F ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ j) = 0 := by
      rw [finSumInt_congr (g := fun _ => 0)]
      · exact finSumInt_zero
      · intro j
        have hlt : j.val < n + 2 := j.isLt
        simp [hlt]
    rw [hlast, Int.add_zero]
    apply finSumInt_congr
    intro a
    apply finSumInt_congr
    intro b
    by_cases h : a.val ≤ b.val
    · have hnot : ¬ (b.val < a.val) := by omega
      simp [h, hnot]
    · have hlt : b.val < a.val := by omega
      simp [h, hlt]
  rw [hA, hB, ← finSumInt_add]
  rw [finSumInt_congr (g := fun _ => 0)]
  · exact finSumInt_zero
  · intro a
    rw [← finSumInt_add]
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero
    · intro b
      by_cases hab : a.val ≤ b.val
      · rw [if_pos hab, if_pos hab]
        dsimp only [F]
        rw [nerveFace_nerveFace P n a b hab σ, altSign_succ]
        have hc : -altSign b.val * (altSign a.val *
            f (nerveFace P n b (nerveFace P (n + 1) ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ σ))) +
          altSign a.val * (altSign b.val *
            f (nerveFace P n b (nerveFace P (n + 1) ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ σ))) = 0 := by
          rw [Int.neg_mul, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (altSign b.val) (altSign a.val)]
          omega
        exact hc
      · simp [hab]

private theorem pillar3_gs (P : FinPoset) :
    ∃ (gs : ∀ n, RelHHCochain P n → SimpCochain P n)
      (gsInv : ∀ n, SimpCochain P n → RelHHCochain P n)
      (hhCobdry : ∀ n, RelHHCochain P n → RelHHCochain P (n + 1)),
      (∀ n φ σ, (hhCobdry n φ).eval σ = hhCobdryEval P n φ σ) ∧
      (∀ n φ, gsInv n (gs n φ) = φ) ∧
      (∀ n f, gs n (gsInv n f) = f) ∧
      (∀ n φ, gs (n + 1) (hhCobdry n φ) = simpCobdry P n (gs n φ)) ∧
      (∀ n f, simpCobdry P (n + 1) (simpCobdry P n f) = fun _ => 0) ∧
      (∀ n φ, (hhCobdry (n + 1) (hhCobdry n φ)).eval = fun _ => incZero P) := by
  refine ⟨gsMap P, gsInvMap P, hhCobdryMap P,
    fun _ _ _ => rfl, gsInv_gs P, gs_gsInv P, gs_hhCobdry P, simpCobdry_simpCobdry P, ?_⟩
  intro n φ
  have h1 : hhCobdryMap P (n + 1) (hhCobdryMap P n φ) =
      gsInvMap P (n + 2) (fun _ => 0) := by
    rw [← gsInv_gs P (n + 2) (hhCobdryMap P (n + 1) (hhCobdryMap P n φ))]
    rw [gs_hhCobdry, gs_hhCobdry, simpCobdry_simpCobdry]
  rw [h1]
  funext σ u v
  simp only [gsInvMap, incZero, ite_self]

/-! ### `S^1` Cohomology on `circlePoset` -/

private def s1Vert (x : Fin circlePoset.card) : NerveSimplex circlePoset 0 where
  verts := fun _ => x
  step_le := fun i => absurd i.isLt (Nat.not_lt_zero _)

private def s1Edge (x y : Fin circlePoset.card) (h : circlePoset.le x y = true) :
    NerveSimplex circlePoset 1 where
  verts := fun i => if i.val = 0 then x else y
  step_le := fun i => by
    have hi : i.val = 0 := by omega
    simp [h]

private def s1Tri (x : Fin circlePoset.card) : NerveSimplex circlePoset 2 where
  verts := fun _ => x
  step_le := fun _ => circlePoset.le_refl x

private theorem s1_simp0_eq (σ : NerveSimplex circlePoset 0) :
    σ = s1Vert (σ.verts ⟨0, by decide⟩) := by
  cases σ with
  | mk verts step_le =>
    dsimp only [s1Vert]
    congr
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    rw [hi]

private theorem s1_simp1_eq (σ : NerveSimplex circlePoset 1) :
    σ = s1Edge (σ.verts ⟨0, by decide⟩) (σ.verts ⟨1, by decide⟩) (σ.step_le ⟨0, by decide⟩) := by
  cases σ with
  | mk verts step_le =>
    dsimp only [s1Edge]
    congr
    funext i
    by_cases hi : i.val = 0
    · have h0 : i = ⟨0, by decide⟩ := Fin.ext hi
      rw [h0, if_pos rfl]
    · have h1 : i = ⟨1, by decide⟩ := Fin.ext (show i.val = 1 by have := i.isLt; omega)
      rw [h1, if_neg (by decide)]

private theorem s1_cobdry0_eval (f : SimpCochain circlePoset 0) (x y : Fin circlePoset.card)
    (h : circlePoset.le x y = true) :
    simpCobdry circlePoset 0 f (s1Edge x y h) = f (s1Vert y) - f (s1Vert x) := by
  unfold simpCobdry
  rw [finSumInt_two]
  have hf0 : nerveFace circlePoset 0 ⟨0, by decide⟩ (s1Edge x y h) = s1Vert y := by
    rw [s1_simp0_eq (nerveFace circlePoset 0 ⟨0, by decide⟩ (s1Edge x y h))]
    rfl
  have hf1 : nerveFace circlePoset 0 ⟨1, by decide⟩ (s1Edge x y h) = s1Vert x := by
    rw [s1_simp0_eq (nerveFace circlePoset 0 ⟨1, by decide⟩ (s1Edge x y h))]
    rfl
  rw [hf0, hf1]
  have h0 : altSign 0 = 1 := rfl
  have h1 : altSign 1 = -1 := rfl
  rw [h0, h1]
  omega

private theorem s1_cobdry1_eval (ω : SimpCochain circlePoset 1) (σ : NerveSimplex circlePoset 2) :
    simpCobdry circlePoset 1 ω σ =
      ω (s1Edge (σ.verts ⟨1, by decide⟩) (σ.verts ⟨2, by decide⟩) (σ.step_le ⟨1, by decide⟩))
      - ω (s1Edge (σ.verts ⟨0, by decide⟩) (σ.verts ⟨2, by decide⟩)
          (nerveSimplex_le_step σ 0 2 (by decide) (by decide) (by decide)))
      + ω (s1Edge (σ.verts ⟨0, by decide⟩) (σ.verts ⟨1, by decide⟩) (σ.step_le ⟨0, by decide⟩)) := by
  unfold simpCobdry
  rw [finSumInt_three]
  have hf0 : nerveFace circlePoset 1 ⟨0, by decide⟩ σ =
      s1Edge (σ.verts ⟨1, by decide⟩) (σ.verts ⟨2, by decide⟩) (σ.step_le ⟨1, by decide⟩) := by
    rw [s1_simp1_eq (nerveFace circlePoset 1 ⟨0, by decide⟩ σ)]
    rfl
  have hf1 : nerveFace circlePoset 1 ⟨1, by decide⟩ σ =
      s1Edge (σ.verts ⟨0, by decide⟩) (σ.verts ⟨2, by decide⟩)
        (nerveSimplex_le_step σ 0 2 (by decide) (by decide) (by decide)) := by
    rw [s1_simp1_eq (nerveFace circlePoset 1 ⟨1, by decide⟩ σ)]
    rfl
  have hf2 : nerveFace circlePoset 1 ⟨2, by decide⟩ σ =
      s1Edge (σ.verts ⟨0, by decide⟩) (σ.verts ⟨1, by decide⟩) (σ.step_le ⟨0, by decide⟩) := by
    rw [s1_simp1_eq (nerveFace circlePoset 1 ⟨2, by decide⟩ σ)]
    rfl
  rw [hf0, hf1, hf2]
  have h0 : altSign 0 = 1 := rfl
  have h1 : altSign 1 = -1 := rfl
  have h2 : altSign 2 = 1 := rfl
  rw [h0, h1, h2]
  omega

private def s1Wind (ω : SimpCochain circlePoset 1) : Int :=
  ω (s1Edge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
  - ω (s1Edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
  + ω (s1Edge ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide))
  - ω (s1Edge ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide))

private theorem s1_tri_degen (σ : NerveSimplex circlePoset 2) :
    σ.verts ⟨0, by decide⟩ = σ.verts ⟨1, by decide⟩ ∨
    σ.verts ⟨1, by decide⟩ = σ.verts ⟨2, by decide⟩ := by
  have h01 : circlePoset.le (σ.verts ⟨0, by decide⟩) (σ.verts ⟨1, by decide⟩) = true :=
    σ.step_le ⟨0, by decide⟩
  have h12 : circlePoset.le (σ.verts ⟨1, by decide⟩) (σ.verts ⟨2, by decide⟩) = true :=
    σ.step_le ⟨1, by decide⟩
  dsimp only [circlePoset] at h01 h12
  simp only [decide_eq_true_eq] at h01 h12
  rcases h01 with heq | ⟨_, h1ge⟩
  · exact Or.inl heq
  · rcases h12 with heq | ⟨h1lt, _⟩
    · exact Or.inr heq
    · omega

private theorem pillar3_s1 :
    (∀ f : SimpCochain circlePoset 0,
      simpCobdry circlePoset 0 f = (fun _ => 0) ↔
      ∃ c : Int, ∀ σ : NerveSimplex circlePoset 0, f σ = c) ∧
    (∃ wind : SimpCochain circlePoset 1 → Int,
      (∀ f g, wind (fun σ => f σ + g σ) = wind f + wind g) ∧
      (∀ f : SimpCochain circlePoset 0, wind (simpCobdry circlePoset 0 f) = 0) ∧
      (∀ k : Int, ∃ ω : SimpCochain circlePoset 1,
        simpCobdry circlePoset 1 ω = (fun _ => 0) ∧ wind ω = k) ∧
      (∀ ω : SimpCochain circlePoset 1,
        simpCobdry circlePoset 1 ω = (fun _ => 0) →
        (wind ω = 0 ↔ ∃ f : SimpCochain circlePoset 0, simpCobdry circlePoset 0 f = ω))) := by
  constructor
  · intro f
    constructor
    · intro hf
      refine ⟨f (s1Vert ⟨0, by decide⟩), ?_⟩
      intro σ
      rw [s1_simp0_eq σ]
      have h02 : f (s1Vert ⟨2, by decide⟩) - f (s1Vert ⟨0, by decide⟩) = 0 := by
        rw [← s1_cobdry0_eval f ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)]
        exact congrFun hf _
      have h12 : f (s1Vert ⟨2, by decide⟩) - f (s1Vert ⟨1, by decide⟩) = 0 := by
        rw [← s1_cobdry0_eval f ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)]
        exact congrFun hf _
      have h03 : f (s1Vert ⟨3, by decide⟩) - f (s1Vert ⟨0, by decide⟩) = 0 := by
        rw [← s1_cobdry0_eval f ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)]
        exact congrFun hf _
      rcases σ.verts ⟨0, by decide⟩ with ⟨v, hv⟩
      have hv4 : v < 4 := hv
      match v, hv4 with
      | 0, _ => rfl
      | 1, _ =>
        have heq : (⟨1, hv⟩ : Fin circlePoset.card) = ⟨1, by decide⟩ := rfl
        rw [heq]; omega
      | 2, _ =>
        have heq : (⟨2, hv⟩ : Fin circlePoset.card) = ⟨2, by decide⟩ := rfl
        rw [heq]; omega
      | 3, _ =>
        have heq : (⟨3, hv⟩ : Fin circlePoset.card) = ⟨3, by decide⟩ := rfl
        rw [heq]; omega
    · rintro ⟨c, hc⟩
      funext σ
      rw [s1_simp1_eq σ, s1_cobdry0_eval, hc, hc]
      omega
  · refine ⟨s1Wind, ?_, ?_, ?_, ?_⟩
    · intro f g
      unfold s1Wind
      dsimp only
      omega
    · intro f
      unfold s1Wind
      rw [s1_cobdry0_eval, s1_cobdry0_eval, s1_cobdry0_eval, s1_cobdry0_eval]
      omega
    · intro k
      let ωk : SimpCochain circlePoset 1 := fun σ =>
        if (σ.verts ⟨0, by decide⟩).val = 0 ∧ (σ.verts ⟨1, by decide⟩).val = 2 then k else 0
      refine ⟨ωk, ?_, ?_⟩
      · funext σ
        rw [s1_cobdry1_eval]
        change (if (σ.verts ⟨1, by decide⟩).val = 0 ∧ (σ.verts ⟨2, by decide⟩).val = 2 then k else 0)
          - (if (σ.verts ⟨0, by decide⟩).val = 0 ∧ (σ.verts ⟨2, by decide⟩).val = 2 then k else 0)
          + (if (σ.verts ⟨0, by decide⟩).val = 0 ∧ (σ.verts ⟨1, by decide⟩).val = 2 then k else 0) = 0
        rcases s1_tri_degen σ with h01 | h12
        · rw [h01]
          have hne : ¬ ((σ.verts ⟨1, by decide⟩).val = 0 ∧ (σ.verts ⟨1, by decide⟩).val = 2) := by
            omega
          rw [if_neg hne]
          omega
        · rw [← h12]
          have hne : ¬ ((σ.verts ⟨1, by decide⟩).val = 0 ∧ (σ.verts ⟨1, by decide⟩).val = 2) := by
            omega
          rw [if_neg hne]
          omega
      · unfold s1Wind
        change (if (0 : Nat) = 0 ∧ (2 : Nat) = 2 then k else 0)
          - (if (1 : Nat) = 0 ∧ (2 : Nat) = 2 then k else 0)
          + (if (1 : Nat) = 0 ∧ (3 : Nat) = 2 then k else 0)
          - (if (0 : Nat) = 0 ∧ (3 : Nat) = 2 then k else 0) = k
        omega
    · intro ω hω
      constructor
      · intro hwind
        have hdiag : ∀ x : Fin circlePoset.card, ω (s1Edge x x (circlePoset.le_refl x)) = 0 := by
          intro x
          have ht := congrFun hω (s1Tri x)
          rw [s1_cobdry1_eval] at ht
          dsimp only [s1Tri] at ht
          omega
        let fVal : Fin circlePoset.card → Int := fun x =>
          match x.val with
          | 0 => 0
          | 1 => ω (s1Edge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
                 - ω (s1Edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
          | 2 => ω (s1Edge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
          | _ => ω (s1Edge ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide))
        have hmatch : ∀ (x y : Fin circlePoset.card) (hle : circlePoset.le x y = true),
            fVal y - fVal x = ω (s1Edge x y hle) := by
          intro x y hle
          rcases x with ⟨a, ha⟩
          rcases y with ⟨b, hb⟩
          have ha4 : a < 4 := ha
          have hb4 : b < 4 := hb
          match a, ha4, b, hb4 with
          | 0, _, 0, _ =>
            change (0 : Int) - 0 = ω (s1Edge ⟨0, by decide⟩ ⟨0, by decide⟩ (circlePoset.le_refl _))
            rw [hdiag ⟨0, by decide⟩]
            rfl
          | 1, _, 1, _ =>
            have hd := hdiag ⟨1, by decide⟩
            change fVal ⟨1, by decide⟩ - fVal ⟨1, by decide⟩ =
              ω (s1Edge ⟨1, by decide⟩ ⟨1, by decide⟩ (circlePoset.le_refl _))
            omega
          | 2, _, 2, _ =>
            have hd := hdiag ⟨2, by decide⟩
            change fVal ⟨2, by decide⟩ - fVal ⟨2, by decide⟩ =
              ω (s1Edge ⟨2, by decide⟩ ⟨2, by decide⟩ (circlePoset.le_refl _))
            omega
          | 3, _, 3, _ =>
            have hd := hdiag ⟨3, by decide⟩
            change fVal ⟨3, by decide⟩ - fVal ⟨3, by decide⟩ =
              ω (s1Edge ⟨3, by decide⟩ ⟨3, by decide⟩ (circlePoset.le_refl _))
            omega
          | 0, _, 2, _ =>
            change ω (s1Edge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) - 0 =
              ω (s1Edge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
            omega
          | 1, _, 2, _ =>
            change ω (s1Edge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) -
              (ω (s1Edge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) -
               ω (s1Edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))) =
              ω (s1Edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
            omega
          | 0, _, 3, _ =>
            change ω (s1Edge ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)) - 0 =
              ω (s1Edge ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide))
            omega
          | 1, _, 3, _ =>
            unfold s1Wind at hwind
            change ω (s1Edge ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)) -
              (ω (s1Edge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) -
               ω (s1Edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))) =
              ω (s1Edge ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide))
            omega
          | 0, _, 1, _ => simp [circlePoset] at hle
          | 1, _, 0, _ => simp [circlePoset] at hle
          | 2, _, 0, _ => simp [circlePoset] at hle
          | 2, _, 1, _ => simp [circlePoset] at hle
          | 2, _, 3, _ => simp [circlePoset] at hle
          | 3, _, 0, _ => simp [circlePoset] at hle
          | 3, _, 1, _ => simp [circlePoset] at hle
          | 3, _, 2, _ => simp [circlePoset] at hle; omega
        refine ⟨fun σ => fVal (σ.verts ⟨0, by decide⟩), ?_⟩
        funext σ
        rw [s1_simp1_eq σ, s1_cobdry0_eval]
        exact hmatch (σ.verts ⟨0, by decide⟩) (σ.verts ⟨1, by decide⟩) (σ.step_le ⟨0, by decide⟩)
      · rintro ⟨f, rfl⟩
        unfold s1Wind
        rw [s1_cobdry0_eval, s1_cobdry0_eval, s1_cobdry0_eval, s1_cobdry0_eval]
        omega

/-! ## Section 4: Pillar 4 (Local Systems `Z[G]` and `HH_1(Z[Z/2Z]) != 0`) -/

private theorem grp_inv_mul_cancel_left (G : FinGrp) (a b : Fin G.card) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

private theorem grp_mul_inv_cancel_left (G : FinGrp) (a b : Fin G.card) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private theorem grp_inv_mul_cancel_right (G : FinGrp) (a b : Fin G.card) :
    G.mul (G.mul a (G.inv b)) b = a := by
  rw [G.mul_assoc, G.inv_mul, G.mul_one]

private theorem grp_inv_inv (G : FinGrp) (a : Fin G.card) : G.inv (G.inv a) = a := by
  have h1 := G.mul_one (G.inv (G.inv a))
  rw [← G.inv_mul a, ← G.mul_assoc, G.inv_mul, G.one_mul] at h1
  exact h1.symm

private theorem grp_inv_mul_rev (G : FinGrp) (a b : Fin G.card) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.inv (G.mul a b)) (G.mul a b) = G.one := G.inv_mul (G.mul a b)
  have h2 := congrArg (fun z => G.mul z (G.mul (G.inv b) (G.inv a))) h1
  rw [G.one_mul, G.mul_assoc, G.mul_assoc a b, ← G.mul_assoc b (G.inv b), G.mul_inv,
    G.one_mul, G.mul_inv, G.mul_one] at h2
  exact h2

private def conjBool (G : FinGrp) (g x : Fin G.card) : Bool :=
  (List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x))

private theorem conjBool_eq_true_iff (G : FinGrp) (g x : Fin G.card) :
    conjBool G g x = true ↔ IsConj G g x := by
  unfold conjBool IsConj
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, of_decide_eq_true hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, List.mem_finRange k, decide_eq_true hk⟩

private theorem isConj_refl (G : FinGrp) (g : Fin G.card) : IsConj G g g :=
  ⟨G.one, by rw [G.one_mul, ← G.mul_one (G.inv G.one), G.inv_mul, G.mul_one]⟩

private theorem isConj_symm (G : FinGrp) {g h : Fin G.card} (hgh : IsConj G g h) :
    IsConj G h g := by
  rcases hgh with ⟨k, rfl⟩
  refine ⟨G.inv k, ?_⟩
  rw [grp_inv_inv, ← G.mul_assoc, grp_inv_mul_cancel_left, grp_inv_mul_cancel_right]

private theorem isConj_trans (G : FinGrp) {a b c : Fin G.card}
    (hab : IsConj G a b) (hbc : IsConj G b c) : IsConj G a c := by
  rcases hab with ⟨k1, rfl⟩
  rcases hbc with ⟨k2, rfl⟩
  refine ⟨G.mul k2 k1, ?_⟩
  rw [grp_inv_mul_rev, G.mul_assoc k2 k1 a, ← G.mul_assoc (G.mul k2 _),
    G.mul_assoc k2 (G.mul k1 a) (G.inv k1)]

private theorem conjBool_eq_of_isConj (G : FinGrp) {g h : Fin G.card} (hgh : IsConj G g h)
    (x : Fin G.card) : conjBool G g x = conjBool G h x := by
  cases hb : conjBool G g x
  · cases hc : conjBool G h x
    · rfl
    · have h1 := (conjBool_eq_true_iff G h x).mp hc
      have h2 := (conjBool_eq_true_iff G g x).mpr (isConj_trans G hgh h1)
      rw [hb] at h2
      cases h2
  · have h1 := (conjBool_eq_true_iff G g x).mp hb
    have h2 := (conjBool_eq_true_iff G h x).mpr (isConj_trans G (isConj_symm G hgh) h1)
    exact h2.symm

private theorem conjClassSum_invariant (G : FinGrp) (a : GrpAlg G) (g h : Fin G.card)
    (hgh : IsConj G g h) : conjClassSum G a g = conjClassSum G a h := by
  unfold conjClassSum
  apply finSumInt_congr
  intro x
  have heq : conjBool G g x = conjBool G h x := conjBool_eq_of_isConj G hgh x
  unfold conjBool at heq
  rw [heq]

private theorem conjClassSum_grpComm (G : FinGrp) (a b : GrpAlg G) (g : Fin G.card) :
    conjClassSum G (grpComm G a b) g = 0 := by
  unfold conjClassSum grpComm
  have hsub : finSumInt (fun x : Fin G.card =>
      if conjBool G g x = true then grpMul G a b x - grpMul G b a x else 0) =
      finSumInt (fun x : Fin G.card => if conjBool G g x = true then grpMul G a b x else 0) -
      finSumInt (fun x : Fin G.card => if conjBool G g x = true then grpMul G b a x else 0) := by
    rw [← finSumInt_sub]
    apply finSumInt_congr
    intro x
    by_cases h : conjBool G g x = true <;> simp [h]
  change finSumInt (fun x : Fin G.card =>
      if conjBool G g x = true then grpMul G a b x - grpMul G b a x else 0) = 0
  rw [hsub]
  have hM : ∀ (p q : GrpAlg G),
      finSumInt (fun x : Fin G.card => if conjBool G g x = true then grpMul G p q x else 0) =
      finSumInt (fun u : Fin G.card => finSumInt (fun v : Fin G.card =>
        if conjBool G g (G.mul u v) = true then p u * q v else 0)) := by
    intro p q
    have h1 : finSumInt (fun x : Fin G.card =>
        if conjBool G g x = true then grpMul G p q x else 0) =
        finSumInt (fun x : Fin G.card => finSumInt (fun u : Fin G.card =>
          if conjBool G g x = true then p u * q (G.mul (G.inv u) x) else 0)) := by
      apply finSumInt_congr
      intro x
      unfold grpMul
      by_cases h : conjBool G g x = true
      · simp [h]
      · rw [if_neg h]
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero.symm
        · intro _; rw [if_neg h]
    rw [h1, finSumInt_comm]
    apply finSumInt_congr
    intro u
    have hbij := finSumInt_bijection (fun v => G.mul u v) (fun x => G.mul (G.inv u) x)
      (fun v => grp_inv_mul_cancel_left G u v) (fun x => grp_mul_inv_cancel_left G u x)
      (fun x => if conjBool G g x = true then p u * q (G.mul (G.inv u) x) else 0)
    rw [← hbij]
    apply finSumInt_congr
    intro v
    rw [grp_inv_mul_cancel_left]
  rw [hM a b, hM b a]
  rw [finSumInt_comm (fun v u => if conjBool G g (G.mul v u) = true then b v * a u else 0)]
  have heq : finSumInt (fun u : Fin G.card => finSumInt (fun v : Fin G.card =>
      if conjBool G g (G.mul u v) = true then a u * b v else 0)) =
      finSumInt (fun u : Fin G.card => finSumInt (fun v : Fin G.card =>
        if conjBool G g (G.mul v u) = true then b v * a u else 0)) := by
    apply finSumInt_congr
    intro u
    apply finSumInt_congr
    intro v
    have hconj : IsConj G (G.mul u v) (G.mul v u) :=
      ⟨G.inv u, by rw [grp_inv_inv, grp_inv_mul_cancel_left]⟩
    have hb : conjBool G g (G.mul u v) = conjBool G g (G.mul v u) := by
      cases h1 : conjBool G g (G.mul u v)
      · cases h2 : conjBool G g (G.mul v u)
        · rfl
        · have h3 := (conjBool_eq_true_iff G g _).mp h2
          have h4 := (conjBool_eq_true_iff G g _).mpr (isConj_trans G h3 (isConj_symm G hconj))
          rw [h1] at h4; cases h4
      · have h3 := (conjBool_eq_true_iff G g _).mp h1
        exact ((conjBool_eq_true_iff G g _).mpr (isConj_trans G h3 hconj)).symm
    rw [hb, Int.mul_comm (a u) (b v)]
  rw [heq]
  omega

private theorem conjClassSum_listSum_comm_zero (G : FinGrp) :
    ∀ (pairs : List (GrpAlg G × GrpAlg G)) (g : Fin G.card),
      conjClassSum G (grpListSum G (pairs.map fun p => grpComm G p.1 p.2)) g = 0
  | [], _ => by
    unfold grpListSum grpZero conjClassSum
    rw [finSumInt_congr (g := fun _ => 0)]
    · exact finSumInt_zero
    · intro x; simp
  | p :: ps, g => by
    simp only [List.map_cons, grpListSum]
    have hadd : conjClassSum G
        (grpAdd G (grpComm G p.1 p.2) (grpListSum G (ps.map fun p => grpComm G p.1 p.2))) g =
        conjClassSum G (grpComm G p.1 p.2) g +
        conjClassSum G (grpListSum G (ps.map fun p => grpComm G p.1 p.2)) g := by
      unfold conjClassSum grpAdd
      rw [← finSumInt_add]
      apply finSumInt_congr
      intro x
      by_cases h : (List.finRange G.card).any
          (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) = true
      · rw [if_pos h, if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_neg h, Int.add_zero]
    rw [hadd, conjClassSum_grpComm, conjClassSum_listSum_comm_zero G ps g]
    omega

/-! ### Constructive Canonical Conjugacy-Class Representative & Witness -/

private def conjRepAux (G : FinGrp) (g : Fin G.card) : List (Fin G.card) → Fin G.card → Fin G.card
  | [], acc => acc
  | y :: ys, acc =>
    let acc' := if conjBool G g y = true ∧ y.val < acc.val then y else acc
    conjRepAux G g ys acc'

private def conjRep (G : FinGrp) (g : Fin G.card) : Fin G.card :=
  conjRepAux G g (List.finRange G.card) g

private theorem conjRepAux_isConj (G : FinGrp) (g : Fin G.card) :
    ∀ (l : List (Fin G.card)) (acc : Fin G.card),
      IsConj G g acc → IsConj G g (conjRepAux G g l acc)
  | [], _, hacc => hacc
  | y :: ys, acc, hacc => by
    dsimp only [conjRepAux]
    apply conjRepAux_isConj G g ys
    split
    · next h => exact (conjBool_eq_true_iff G g y).mp h.1
    · exact hacc

private theorem conjRepAux_le_acc (G : FinGrp) (g : Fin G.card) :
    ∀ (l : List (Fin G.card)) (acc : Fin G.card), (conjRepAux G g l acc).val ≤ acc.val
  | [], _ => Nat.le_refl _
  | y :: ys, acc => by
    dsimp only [conjRepAux]
    by_cases hc : conjBool G g y = true ∧ y.val < acc.val
    · rw [if_pos hc]
      have h1 := conjRepAux_le_acc G g ys y
      omega
    · rw [if_neg hc]
      exact conjRepAux_le_acc G g ys acc

private theorem conjRepAux_le_mem (G : FinGrp) (g : Fin G.card) :
    ∀ (l : List (Fin G.card)) (acc y : Fin G.card),
      y ∈ l → IsConj G g y → (conjRepAux G g l acc).val ≤ y.val
  | [], _, _, hy, _ => nomatch hy
  | z :: zs, acc, y, hy, hgy => by
    dsimp only [conjRepAux]
    rcases List.mem_cons.mp hy with rfl | hmem
    · have hcy : conjBool G g y = true := (conjBool_eq_true_iff G g y).mpr hgy
      by_cases hlt : y.val < acc.val
      · have hc : conjBool G g y = true ∧ y.val < acc.val := ⟨hcy, hlt⟩
        rw [if_pos hc]
        exact conjRepAux_le_acc G g zs y
      · have hc : ¬ (conjBool G g y = true ∧ y.val < acc.val) := fun h => hlt h.2
        rw [if_neg hc]
        have h1 := conjRepAux_le_acc G g zs acc
        omega
    · exact conjRepAux_le_mem G g zs _ y hmem hgy

private theorem conjRep_isConj (G : FinGrp) (g : Fin G.card) : IsConj G g (conjRep G g) :=
  conjRepAux_isConj G g (List.finRange G.card) g (isConj_refl G g)

private theorem conjRep_min (G : FinGrp) (g y : Fin G.card) (hgy : IsConj G g y) :
    (conjRep G g).val ≤ y.val :=
  conjRepAux_le_mem G g (List.finRange G.card) g y (List.mem_finRange y) hgy

private theorem conjRep_eq_of_isConj (G : FinGrp) {g h : Fin G.card} (hgh : IsConj G g h) :
    conjRep G g = conjRep G h := by
  have h1 : (conjRep G g).val ≤ (conjRep G h).val :=
    conjRep_min G g (conjRep G h) (isConj_trans G hgh (conjRep_isConj G h))
  have h2 : (conjRep G h).val ≤ (conjRep G g).val :=
    conjRep_min G h (conjRep G g) (isConj_trans G (isConj_symm G hgh) (conjRep_isConj G g))
  exact Fin.ext (by omega)

private def findConjWitnessAux (G : FinGrp) (a b : Fin G.card) :
    List (Fin G.card) → Fin G.card
  | [] => G.one
  | k :: ks =>
    if G.mul (G.mul k a) (G.inv k) = b then k else findConjWitnessAux G a b ks

private theorem findConjWitnessAux_spec (G : FinGrp) (a b : Fin G.card) :
    ∀ (l : List (Fin G.card)),
      (∃ k ∈ l, G.mul (G.mul k a) (G.inv k) = b) →
      G.mul (G.mul (findConjWitnessAux G a b l) a) (G.inv (findConjWitnessAux G a b l)) = b
  | [], ⟨_, h, _⟩ => nomatch h
  | k :: ks, hex => by
    dsimp only [findConjWitnessAux]
    by_cases hk : G.mul (G.mul k a) (G.inv k) = b
    · rw [if_pos hk]
      exact hk
    · rw [if_neg hk]
      apply findConjWitnessAux_spec G a b ks
      rcases hex with ⟨k', hk'm, hk'eq⟩
      rcases List.mem_cons.mp hk'm with rfl | hmem
      · exact absurd hk'eq hk
      · exact ⟨k', hmem, hk'eq⟩

private def conjWitness (G : FinGrp) (x : Fin G.card) : Fin G.card :=
  findConjWitnessAux G (conjRep G x) x (List.finRange G.card)

private theorem conjWitness_spec (G : FinGrp) (x : Fin G.card) :
    G.mul (G.mul (conjWitness G x) (conjRep G x)) (G.inv (conjWitness G x)) = x := by
  apply findConjWitnessAux_spec
  rcases isConj_symm G (conjRep_isConj G x) with ⟨k, hk⟩
  exact ⟨k, List.mem_finRange k, hk⟩

private theorem grpComm_basis_conj (G : FinGrp) (k r : Fin G.card) (c : Int) :
    grpComm G (fun y => if y = k then c else 0)
      (fun y => if y = G.mul r (G.inv k) then 1 else 0) =
      fun z =>
        (if z = G.mul (G.mul k r) (G.inv k) then c else 0) -
        (if z = r then c else 0) := by
  funext z
  unfold grpComm grpMul
  have h1 : finSumInt (fun g : Fin G.card =>
      (if g = k then c else 0) *
      (if G.mul (G.inv g) z = G.mul r (G.inv k) then 1 else 0)) =
      if z = G.mul (G.mul k r) (G.inv k) then c else 0 := by
    have hs : finSumInt (fun g : Fin G.card =>
        (if g = k then c else 0) *
        (if G.mul (G.inv g) z = G.mul r (G.inv k) then 1 else 0)) =
        finSumInt (fun g : Fin G.card =>
          if g = k then (if z = G.mul (G.mul k r) (G.inv k) then c else 0) else 0) := by
      apply finSumInt_congr
      intro g
      by_cases hgk : g = k
      · subst hgk
        have hiff : G.mul (G.inv g) z = G.mul r (G.inv g) ↔ z = G.mul (G.mul g r) (G.inv g) := by
          constructor
          · intro h
            have h' := congrArg (fun w => G.mul g w) h
            rw [grp_mul_inv_cancel_left, ← G.mul_assoc] at h'
            exact h'
          · intro h
            subst h
            rw [← G.mul_assoc, grp_inv_mul_cancel_left]
        by_cases hz : z = G.mul (G.mul g r) (G.inv g)
        · rw [if_pos rfl, if_pos (hiff.mpr hz), if_pos rfl, if_pos hz, Int.mul_one]
        · have hne : G.mul (G.inv g) z ≠ G.mul r (G.inv g) := fun h => hz (hiff.mp h)
          rw [if_pos rfl, if_neg hne, if_pos rfl, if_neg hz, Int.mul_zero]
      · simp [hgk]
    rw [hs]
    exact finSumInt_single k _
  have h2 : finSumInt (fun g : Fin G.card =>
      (if g = G.mul r (G.inv k) then (1 : Int) else 0) *
      (if G.mul (G.inv g) z = k then c else 0)) =
      if z = r then c else 0 := by
    have hs : finSumInt (fun g : Fin G.card =>
        (if g = G.mul r (G.inv k) then (1 : Int) else 0) *
        (if G.mul (G.inv g) z = k then c else 0)) =
        finSumInt (fun g : Fin G.card =>
          if g = G.mul r (G.inv k) then (if z = r then c else 0) else 0) := by
      apply finSumInt_congr
      intro g
      by_cases hgr : g = G.mul r (G.inv k)
      · subst hgr
        have hiff : G.mul (G.inv (G.mul r (G.inv k))) z = k ↔ z = r := by
          constructor
          · intro h
            have h' := congrArg (fun w => G.mul (G.mul r (G.inv k)) w) h
            rw [grp_mul_inv_cancel_left, grp_inv_mul_cancel_right] at h'
            exact h'
          · intro h
            subst h
            rw [grp_inv_mul_rev, grp_inv_inv, G.mul_assoc, G.inv_mul, G.mul_one]
        by_cases hz : z = r
        · rw [if_pos rfl, if_pos (hiff.mpr hz), if_pos rfl, if_pos hz, Int.one_mul]
        · have hne : G.mul (G.inv (G.mul r (G.inv k))) z ≠ k := fun h => hz (hiff.mp h)
          rw [if_pos rfl, if_neg hne, if_pos rfl, if_neg hz, Int.mul_zero]
      · simp [hgr]
    rw [hs]
    exact finSumInt_single (G.mul r (G.inv k)) _
  rw [h1, h2]

private theorem grpListSum_eval (G : FinGrp) (z : Fin G.card) :
    ∀ ls : List (GrpAlg G), grpListSum G ls z = listSumInt (ls.map fun a => a z)
  | [] => rfl
  | a :: as => by
    simp only [grpListSum, grpAdd, List.map_cons, listSumInt]
    rw [grpListSum_eval G z as]

private theorem conjClassSum_zero_imp_inGrpCommSubgrp (G : FinGrp) (a : GrpAlg G)
    (hsum : ∀ g : Fin G.card, conjClassSum G a g = 0) :
    InGrpCommSubgrp G a := by
  let pairs : List (GrpAlg G × GrpAlg G) :=
    (List.finRange G.card).map (fun x =>
      (fun y => if y = conjWitness G x then a x else 0,
       fun y => if y = G.mul (conjRep G x) (G.inv (conjWitness G x)) then 1 else 0))
  refine ⟨pairs, ?_⟩
  funext z
  rw [grpListSum_eval, List.map_map]
  simp only [pairs, List.map_map]
  rw [listSumInt_finRange]
  dsimp only [Function.comp_def]
  have h1 : finSumInt (fun x : Fin G.card =>
      grpComm G (fun y => if y = conjWitness G x then a x else 0)
        (fun y => if y = G.mul (conjRep G x) (G.inv (conjWitness G x)) then 1 else 0) z) =
      finSumInt (fun x : Fin G.card =>
        (if z = x then a x else 0) - (if z = conjRep G x then a x else 0)) := by
    apply finSumInt_congr
    intro x
    have hc := congrFun (grpComm_basis_conj G (conjWitness G x) (conjRep G x) (a x)) z
    rw [conjWitness_spec G x] at hc
    exact hc
  rw [h1, finSumInt_sub]
  have hfirst : finSumInt (fun x : Fin G.card => if z = x then a x else 0) = a z := by
    rw [finSumInt_congr (g := fun x => if x = z then a z else 0)]
    · exact finSumInt_single z (a z)
    · intro x
      by_cases h : x = z
      · subst h; simp
      · have hne : z ≠ x := fun heq => h heq.symm
        simp [h, hne]
  have hsecond : finSumInt (fun x : Fin G.card => if z = conjRep G x then a x else 0) = 0 := by
    by_cases hrep : conjRep G z = z
    · have hmatch : finSumInt (fun x : Fin G.card => if z = conjRep G x then a x else 0) =
          conjClassSum G a z := by
        unfold conjClassSum
        apply finSumInt_congr
        intro x
        change (if z = conjRep G x then a x else 0) =
          if conjBool G z x = true then a x else 0
        by_cases hzx : conjBool G z x = true
        · have hconj : IsConj G z x := (conjBool_eq_true_iff G z x).mp hzx
          have heq : z = conjRep G x := by
            rw [← hrep]
            exact conjRep_eq_of_isConj G hconj
          rw [if_pos heq, if_pos hzx]
        · have hne : z ≠ conjRep G x := by
            intro heq
            have hconj : IsConj G x z := by
              rw [heq]
              exact conjRep_isConj G x
            exact hzx ((conjBool_eq_true_iff G z x).mpr (isConj_symm G hconj))
          rw [if_neg hne, if_neg hzx]
      rw [hmatch]
      exact hsum z
    · rw [finSumInt_congr (g := fun _ => 0)]
      · exact finSumInt_zero
      · intro x
        have hne : z ≠ conjRep G x := by
          intro heq
          have hconj : IsConj G x z := by
            rw [heq]
            exact conjRep_isConj G x
          have hrx : conjRep G x = conjRep G z := conjRep_eq_of_isConj G hconj
          exact hrep (hrx.symm.trans heq.symm)
        rw [if_neg hne]
  rw [hfirst, hsecond]
  omega

private theorem finSumInt_z2 (f : Fin z2Grp.card → Int) :
    finSumInt f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  finSumInt_two f

private theorem z2_bdry0_eq_zero (α : Fin z2Grp.card → Fin z2Grp.card → Int) :
    grpHHBdry0 z2Grp α = fun _ => 0 := by
  funext x
  unfold grpHHBdry0
  rw [finSumInt_z2]
  rcases x with ⟨v, hv⟩
  have hv2 : v < 2 := hv
  match v, hv2 with
  | 0, _ =>
    have hx : (⟨0, hv⟩ : Fin z2Grp.card) = ⟨0, by decide⟩ := rfl
    rw [hx]
    have h00 : z2Grp.mul (z2Grp.inv ⟨0, by decide⟩) ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
    have h10 : z2Grp.mul (z2Grp.inv ⟨1, by decide⟩) ⟨0, by decide⟩ = ⟨1, by decide⟩ := rfl
    rw [h00, h10]
    omega
  | 1, _ =>
    have hx : (⟨1, hv⟩ : Fin z2Grp.card) = ⟨1, by decide⟩ := rfl
    rw [hx]
    have h01 : z2Grp.mul (z2Grp.inv ⟨0, by decide⟩) ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
    have h11 : z2Grp.mul (z2Grp.inv ⟨1, by decide⟩) ⟨1, by decide⟩ = ⟨0, by decide⟩ := rfl
    rw [h01, h11]
    omega

private theorem pillar4 :
    (∀ G : FinGrp,
      (∀ a g h, IsConj G g h → conjClassSum G a g = conjClassSum G a h) ∧
      (∀ a : GrpAlg G, InGrpCommSubgrp G a ↔ ∀ g : Fin G.card, conjClassSum G a g = 0)) ∧
    (∀ β : Fin z2Grp.card → Fin z2Grp.card → Fin z2Grp.card → Int,
      grpHHBdry0 z2Grp (grpHHBdry1 z2Grp β) = fun _ => 0) ∧
    (∃ z : Fin z2Grp.card → Fin z2Grp.card → Int,
      grpHHBdry0 z2Grp z = (fun _ => 0) ∧
      ∀ β : Fin z2Grp.card → Fin z2Grp.card → Fin z2Grp.card → Int,
        grpHHBdry1 z2Grp β ≠ z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G
    refine ⟨conjClassSum_invariant G, ?_⟩
    intro a
    constructor
    · rintro ⟨pairs, rfl⟩ g
      exact conjClassSum_listSum_comm_zero G pairs g
    · exact conjClassSum_zero_imp_inGrpCommSubgrp G a
  · intro β
    exact z2_bdry0_eq_zero (grpHHBdry1 z2Grp β)
  · refine ⟨fun x y => if x.val = 0 ∧ y.val = 1 then 1 else 0, ?_, ?_⟩
    · exact z2_bdry0_eq_zero _
    · intro β hβ
      have h01 := congrFun (congrFun hβ ⟨0, by decide⟩) ⟨1, by decide⟩
      unfold grpHHBdry1 at h01
      change (finSumInt (n := 2) (fun g : Fin 2 => β g (z2Grp.mul (z2Grp.inv g) ⟨0, by decide⟩) ⟨1, by decide⟩) -
              finSumInt (n := 2) (fun g : Fin 2 => β ⟨0, by decide⟩ g (z2Grp.mul (z2Grp.inv g) ⟨1, by decide⟩)) +
              finSumInt (n := 2) (fun g : Fin 2 => β (z2Grp.mul (z2Grp.inv g) ⟨0, by decide⟩) ⟨1, by decide⟩ g)) = 1 at h01
      rw [finSumInt_two, finSumInt_two, finSumInt_two] at h01
      change (β ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ +
              β ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩) -
             (β ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ +
              β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩) +
             (β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ +
              β ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩) = 1 at h01
      omega

end OMA.S_mo_164197

theorem OMA.solution : type_of% @OMA.S_mo_164197.main := by
  exact ⟨OMA.S_mo_164197.pillar1, OMA.S_mo_164197.pillar2,
    OMA.S_mo_164197.pillar3_gs, OMA.S_mo_164197.pillar3_s1,
    OMA.S_mo_164197.pillar4⟩
