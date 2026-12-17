import OMAStatements.S_mo_251536
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_251536

/-! ## Finite-index permutations and helper equivalences -/

private def finSwap {n : ℕ} (i j : Fin n) : Fin n ≃ Fin n where
  toFun k := if k = i then j else if k = j then i else k
  invFun k := if k = i then j else if k = j then i else k
  left_inv k := by
    by_cases h1 : k = i
    · subst h1
      by_cases h2 : j = k
      · simp [h2]
      · simp [h2]
    · by_cases h2 : k = j
      · subst h2
        simp [h1]
      · simp [h1, h2]
  right_inv k := by
    by_cases h1 : k = i
    · subst h1
      by_cases h2 : j = k
      · simp [h2]
      · simp [h2]
    · by_cases h2 : k = j
      · subst h2
        simp [h1]
      · simp [h1, h2]

private lemma finSwap_left {n : ℕ} (i j : Fin n) : finSwap i j i = j := by
  simp [finSwap]

private lemma finSwap_right {n : ℕ} (i j : Fin n) : finSwap i j j = i := by
  by_cases h : j = i
  · subst h; simp [finSwap]
  · simp [finSwap, h]

private lemma finSwap_other {n : ℕ} {i j k : Fin n} (h1 : k ≠ i) (h2 : k ≠ j) :
    finSwap i j k = k := by
  simp [finSwap, h1, h2]

private def finExtend {n : ℕ} (τ : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun k := if h : k.1 < n then ⟨(τ ⟨k.1, h⟩).1, by omega⟩ else ⟨n, by omega⟩
  invFun k := if h : k.1 < n then ⟨(τ.symm ⟨k.1, h⟩).1, by omega⟩ else ⟨n, by omega⟩
  left_inv k := by
    by_cases h : k.1 < n
    · have hlt : (τ ⟨k.1, h⟩).1 < n := (τ ⟨k.1, h⟩).2
      simp only [h, ↓reduceDIte, hlt, Fin.eta, Equiv.symm_apply_apply]
    · have hn : k.1 = n := by omega
      apply Fin.ext
      simp [hn]
  right_inv k := by
    by_cases h : k.1 < n
    · have hlt : (τ.symm ⟨k.1, h⟩).1 < n := (τ.symm ⟨k.1, h⟩).2
      simp only [h, ↓reduceDIte, hlt, Fin.eta, Equiv.apply_symm_apply]
    · have hn : k.1 = n := by omega
      apply Fin.ext
      simp [hn]

private def finRestrict {n : ℕ} (σ : Fin (n + 1) ≃ Fin (n + 1))
    (hlast : σ ⟨n, by omega⟩ = ⟨n, by omega⟩) : Fin n ≃ Fin n where
  toFun k := ⟨(σ ⟨k.1, by omega⟩).1, by
    have hne : σ ⟨k.1, by omega⟩ ≠ ⟨n, by omega⟩ := by
      intro heq
      have h1 : (⟨k.1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
        σ.injective (heq.trans hlast.symm)
      have h2 : k.1 = n := congrArg Fin.val h1
      omega
    have hlt := (σ ⟨k.1, by omega⟩).2
    have hne' : (σ ⟨k.1, by omega⟩).1 ≠ n := fun hv => hne (Fin.ext hv)
    omega⟩
  invFun k := ⟨(σ.symm ⟨k.1, by omega⟩).1, by
    have hlast' : σ.symm ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
      apply σ.injective
      rw [Equiv.apply_symm_apply, hlast]
    have hne : σ.symm ⟨k.1, by omega⟩ ≠ ⟨n, by omega⟩ := by
      intro heq
      have h1 : (⟨k.1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
        σ.symm.injective (heq.trans hlast'.symm)
      have h2 : k.1 = n := congrArg Fin.val h1
      omega
    have hlt := (σ.symm ⟨k.1, by omega⟩).2
    have hne' : (σ.symm ⟨k.1, by omega⟩).1 ≠ n := fun hv => hne (Fin.ext hv)
    omega⟩
  left_inv k := by
    apply Fin.ext
    change (σ.symm ⟨(σ ⟨k.1, by omega⟩).1, _⟩).1 = k.1
    simp
  right_inv k := by
    apply Fin.ext
    change (σ ⟨(σ.symm ⟨k.1, by omega⟩).1, _⟩).1 = k.1
    simp

/-! ## Part 1: Exact permutation characterization of `h_n⁻¹(0)` -/

private def countFin {X : Type} [DecidableEq X] : (n : ℕ) → (Fin n → X) → X → ℤ
  | 0, _, _ => 0
  | n + 1, f, a => countFin n (fun i => f ⟨i.1, by omega⟩) a + (if f ⟨n, by omega⟩ = a then 1 else 0)

private lemma altMap_eq_sub_countFin {X : Type} [DecidableEq X] :
    ∀ (n : ℕ) (x : Fin (2 * n) → X) (a : X),
      altMap n x a =
        countFin n (fun i => x ⟨2 * i.1 + 1, by omega⟩) a -
        countFin n (fun i => x ⟨2 * i.1, by omega⟩) a
  | 0, _, _ => rfl
  | n + 1, x, a => by
      dsimp [altMap, countFin]
      have ih := altMap_eq_sub_countFin n (fun i => x ⟨i.1, by omega⟩) a
      dsimp only at ih
      rw [ih]
      omega

private lemma countFin_nonneg {X : Type} [DecidableEq X] :
    ∀ (n : ℕ) (f : Fin n → X) (a : X), 0 ≤ countFin n f a
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, a => by
      dsimp [countFin]
      have ih := countFin_nonneg n (fun i => f ⟨i.1, by omega⟩) a
      split_ifs <;> omega

private lemma countFin_pos_of_eq {X : Type} [DecidableEq X] :
    ∀ (n : ℕ) (f : Fin n → X) (j : Fin n) (a : X), f j = a → 0 < countFin n f a
  | 0, _, j, _, _ => Fin.elim0 j
  | n + 1, f, j, a, hja => by
      dsimp [countFin]
      by_cases hj : j.1 < n
      · have ih := countFin_pos_of_eq n (fun i => f ⟨i.1, by omega⟩) ⟨j.1, hj⟩ a hja
        split_ifs <;> omega
      · have hjn : j = ⟨n, by omega⟩ := Fin.ext (show j.1 = n by omega)
        have hlast : f ⟨n, by omega⟩ = a := by rw [← hjn]; exact hja
        have hnn := countFin_nonneg n (fun i => f ⟨i.1, by omega⟩) a
        rw [if_pos hlast]
        omega

private lemma exists_of_countFin_pos {X : Type} [DecidableEq X] :
    ∀ (n : ℕ) (f : Fin n → X) (a : X), 0 < countFin n f a → ∃ j : Fin n, f j = a
  | 0, _, _, h => by simp [countFin] at h
  | n + 1, f, a, h => by
      dsimp [countFin] at h
      by_cases hlast : f ⟨n, by omega⟩ = a
      · exact ⟨⟨n, by omega⟩, hlast⟩
      · rw [if_neg hlast] at h
        have h' : 0 < countFin n (fun i => f ⟨i.1, by omega⟩) a := by omega
        rcases exists_of_countFin_pos n (fun i => f ⟨i.1, by omega⟩) a h' with ⟨j, hj⟩
        exact ⟨⟨j.1, by omega⟩, hj⟩

private lemma countFin_update {X : Type} [DecidableEq X] :
    ∀ (n : ℕ) (f : Fin n → X) (j : Fin n) (v a : X),
      countFin n (fun k => if k = j then v else f k) a =
        countFin n f a + (if v = a then 1 else 0) - (if f j = a then 1 else 0)
  | 0, _, j, _, _ => Fin.elim0 j
  | n + 1, f, j, v, a => by
      dsimp [countFin]
      by_cases hj : j.1 < n
      · have hne : (⟨n, by omega⟩ : Fin (n + 1)) ≠ j := fun h => by
          have : n = j.1 := congrArg Fin.val h
          omega
        simp only [if_neg hne]
        have ih := countFin_update n (fun i => f ⟨i.1, by omega⟩) ⟨j.1, hj⟩ v a
        have hfn : (fun i : Fin n => if (⟨i.1, by omega⟩ : Fin (n + 1)) = j then v
            else f ⟨i.1, by omega⟩) =
            (fun i : Fin n => if i = ⟨j.1, hj⟩ then v else f ⟨i.1, by omega⟩) := by
          funext i
          by_cases hik : i.1 = j.1
          · have h1 : (⟨i.1, by omega⟩ : Fin (n + 1)) = j := Fin.ext hik
            have h2 : i = ⟨j.1, hj⟩ := Fin.ext hik
            rw [if_pos h1, if_pos h2]
          · have h1 : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ j := fun h => hik (congrArg Fin.val h)
            have h2 : i ≠ ⟨j.1, hj⟩ := fun h => hik (congrArg Fin.val h)
            rw [if_neg h1, if_neg h2]
        rw [hfn, ih]
        dsimp
        omega
      · have hjn : j = ⟨n, by omega⟩ := Fin.ext (show j.1 = n by omega)
        have hfn : (fun i : Fin n => if (⟨i.1, by omega⟩ : Fin (n + 1)) = j then v
            else f ⟨i.1, by omega⟩) = (fun i : Fin n => f ⟨i.1, by omega⟩) := by
          funext i
          have hne : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ j := fun h => by
            have : i.1 = j.1 := congrArg Fin.val h
            omega
          rw [if_neg hne]
        rw [hfn]
        simp only [hjn, ↓reduceIte]
        omega

private lemma countFin_swap {X : Type} [DecidableEq X] (n : ℕ) (f : Fin n → X) (i j : Fin n)
    (a : X) : countFin n (fun k => f (finSwap i j k)) a = countFin n f a := by
  by_cases hij : i = j
  · subst hij
    have hfun : (fun k => f (finSwap i i k)) = f := by
      funext k
      by_cases hki : k = i
      · subst hki; rw [finSwap_left]
      · rw [finSwap_other hki hki]
    rw [hfun]
  · let f1 : Fin n → X := fun k => if k = i then f j else f k
    have hfun : (fun k => f (finSwap i j k)) = (fun k => if k = j then f i else f1 k) := by
      funext k
      by_cases hkj : k = j
      · subst hkj; rw [finSwap_right, if_pos rfl]
      · rw [if_neg hkj]
        dsimp [f1]
        by_cases hki : k = i
        · subst hki; rw [finSwap_left, if_pos rfl]
        · rw [finSwap_other hki hkj, if_neg hki]
    rw [hfun, countFin_update]
    have hf1j : f1 j = f j := by dsimp [f1]; rw [if_neg (Ne.symm hij)]
    rw [hf1j, countFin_update]
    omega

private lemma countFin_perm {X : Type} [DecidableEq X] :
    ∀ (n : ℕ) (σ : Fin n ≃ Fin n) (f : Fin n → X) (a : X),
      countFin n (fun i => f (σ i)) a = countFin n f a
  | 0, _, _, _ => rfl
  | n + 1, σ, f, a => by
      let last : Fin (n + 1) := ⟨n, by omega⟩
      let sw := finSwap (σ last) last
      let σ' := σ.trans sw
      have hlast : σ' last = last := by
        dsimp [σ', sw]
        exact finSwap_left (σ last) last
      let g : Fin (n + 1) → X := fun k => f (sw k)
      have hcomp : (fun i => f (σ i)) = (fun i => g (σ' i)) := by
        funext i
        dsimp [g, σ', sw]
        exact (congrArg f (sw.left_inv (σ i))).symm
      rw [hcomp]
      dsimp [countFin]
      have hlast' : g (σ' ⟨n, by omega⟩) = g ⟨n, by omega⟩ := congrArg g hlast
      simp only [hlast']
      let τ := finRestrict σ' hlast
      have hsub : (fun i : Fin n => g (σ' ⟨i.1, by omega⟩)) =
          (fun i : Fin n => g ⟨(τ i).1, by omega⟩) := rfl
      rw [hsub, countFin_perm n τ (fun i => g ⟨i.1, by omega⟩) a]
      have hback : countFin n (fun i => g ⟨i.1, by omega⟩) a + (if g last = a then 1 else 0) =
          countFin (n + 1) g a := rfl
      rw [hback]
      exact countFin_swap (n + 1) f (σ last) last a

private lemma exists_perm_of_countFin_eq {X : Type} [DecidableEq X] :
    ∀ (n : ℕ) (f g : Fin n → X),
      (∀ a : X, countFin n f a = countFin n g a) →
      ∃ σ : Fin n ≃ Fin n, ∀ i : Fin n, f i = g (σ i)
  | 0, _, _, _ => ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i⟩
  | n + 1, f, g, hfg => by
      let last : Fin (n + 1) := ⟨n, by omega⟩
      have hpos : 0 < countFin (n + 1) g (f last) := by
        rw [← hfg (f last)]
        exact countFin_pos_of_eq (n + 1) f last (f last) rfl
      rcases exists_of_countFin_pos (n + 1) g (f last) hpos with ⟨j, hj⟩
      let sw := finSwap j last
      let g' : Fin (n + 1) → X := fun k => g (sw k)
      have hg'last : g' last = f last := by
        dsimp [g', sw]
        rw [finSwap_right, hj]
      have hfg' : ∀ a : X,
          countFin n (fun i => f ⟨i.1, by omega⟩) a =
          countFin n (fun i => g' ⟨i.1, by omega⟩) a := by
        intro a
        have h1 : countFin (n + 1) f a = countFin (n + 1) g' a := by
          rw [hfg a]
          exact (countFin_swap (n + 1) g j last a).symm
        dsimp [countFin] at h1
        have hlast_eq : g' ⟨n, by omega⟩ = f ⟨n, by omega⟩ := hg'last
        simp only [hlast_eq] at h1
        omega
      rcases exists_perm_of_countFin_eq n (fun i => f ⟨i.1, by omega⟩)
          (fun i => g' ⟨i.1, by omega⟩) hfg' with ⟨τ, hτ⟩
      refine ⟨(finExtend τ).trans sw, ?_⟩
      intro i
      by_cases hi : i.1 < n
      · have h1 : finExtend τ i = ⟨(τ ⟨i.1, hi⟩).1, by omega⟩ := by
          dsimp [finExtend]
          rw [dif_pos hi]
        change f i = g' (finExtend τ i)
        rw [h1]
        exact hτ ⟨i.1, hi⟩
      · have hin : i = last := Fin.ext (show i.1 = n by omega)
        rw [hin]
        have h1 : finExtend τ last = last := by
          dsimp [finExtend, last]
          rw [dif_neg (Nat.lt_irrefl n)]
        change f last = g' (finExtend τ last)
        rw [h1, hg'last]

private lemma part1 (X : Type) [DecidableEq X] (n : ℕ) (x : Fin (2 * n) → X) :
    (∀ a : X, altMap n x a = 0) ↔
      ∃ σ : Fin n ≃ Fin n, ∀ i : Fin n,
        x ⟨2 * i.1 + 1, by omega⟩ = x ⟨2 * (σ i).1, by omega⟩ := by
  constructor
  · intro h0
    have heq : ∀ a : X,
        countFin n (fun i => x ⟨2 * i.1 + 1, by omega⟩) a =
        countFin n (fun i => x ⟨2 * i.1, by omega⟩) a := by
      intro a
      have ha := h0 a
      rw [altMap_eq_sub_countFin] at ha
      omega
    exact exists_perm_of_countFin_eq n _ _ heq
  · rintro ⟨σ, hσ⟩ a
    rw [altMap_eq_sub_countFin]
    have hfun : (fun i : Fin n => x ⟨2 * i.1 + 1, by omega⟩) =
        (fun i : Fin n => x ⟨2 * (σ i).1, by omega⟩) := funext hσ
    rw [hfun, countFin_perm n σ (fun i => x ⟨2 * i.1, by omega⟩) a, Int.sub_self]

/-! ## Part 2: Stabilization injectivity and invariance -/

private lemma part2 (X : Type) [DecidableEq X] (n : ℕ) (x₀ : X) :
    Function.Injective (stab n x₀) ∧
    ∀ (x : Fin (2 * n) → X) (a : X), altMap (n + 1) (stab n x₀ x) a = altMap n x a := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    funext i
    have hi := congrFun hxy ⟨i.1, by omega⟩
    simp only [stab, i.2, ↓reduceDIte] at hi
    exact hi
  · intro x a
    dsimp [altMap]
    have hsub : (fun i : Fin (2 * n) => stab n x₀ x ⟨i.1, by omega⟩) = x := by
      funext i
      simp only [stab, i.2, ↓reduceDIte]
    have h1 : stab n x₀ x ⟨2 * n + 1, by omega⟩ = x₀ := by
      simp only [stab, show ¬ (2 * n + 1 < 2 * n) by omega, ↓reduceDIte]
    have h2 : stab n x₀ x ⟨2 * n, by omega⟩ = x₀ := by
      simp only [stab, show ¬ (2 * n < 2 * n) by omega, ↓reduceDIte]
    simp only [hsub, h1, h2]
    omega

/-! ## Part 3: Exact colimit image equals augmentation ideal -/

private def sumOver {X : Type} [DecidableEq X] : List X → (X → ℤ) → ℤ
  | [], _ => 0
  | u :: us, f => (if u ∈ us then 0 else f u) + sumOver us f

private lemma sumOver_add {X : Type} [DecidableEq X] :
    ∀ (us : List X) (f g : X → ℤ),
      sumOver us (fun a => f a + g a) = sumOver us f + sumOver us g
  | [], _, _ => rfl
  | u :: us, f, g => by
      dsimp [sumOver]
      rw [sumOver_add us f g]
      split_ifs <;> omega

private lemma sumOver_sub {X : Type} [DecidableEq X] :
    ∀ (us : List X) (f g : X → ℤ),
      sumOver us (fun a => f a - g a) = sumOver us f - sumOver us g
  | [], _, _ => rfl
  | u :: us, f, g => by
      dsimp [sumOver]
      rw [sumOver_sub us f g]
      split_ifs <;> omega

private lemma sumOver_ite_not_mem {X : Type} [DecidableEq X] :
    ∀ (us : List X) (b : X) (c : ℤ), b ∉ us →
      sumOver us (fun a => if b = a then c else 0) = 0
  | [], _, _, _ => rfl
  | u :: us, b, c, hmem => by
      dsimp [sumOver]
      have hbu : b ≠ u := fun h => hmem (by simp [h])
      have hbus : b ∉ us := fun h => hmem (List.mem_cons_of_mem u h)
      rw [if_neg hbu, sumOver_ite_not_mem us b c hbus]
      split_ifs <;> omega

private lemma sumOver_ite_mem {X : Type} [DecidableEq X] :
    ∀ (us : List X) (b : X) (c : ℤ), b ∈ us →
      sumOver us (fun a => if b = a then c else 0) = c
  | [], _, _, hmem => nomatch hmem
  | u :: us, b, c, hmem => by
      dsimp [sumOver]
      by_cases hus : u ∈ us
      · rw [if_pos hus, Int.zero_add]
        have hb : b ∈ us := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact hus
          · exact h
        exact sumOver_ite_mem us b c hb
      · rw [if_neg hus]
        by_cases hbu : b = u
        · subst hbu
          rw [if_pos rfl, sumOver_ite_not_mem us b c hus, Int.add_zero]
        · rw [if_neg hbu, Int.zero_add]
          have hb : b ∈ us := by
            rcases List.mem_cons.mp hmem with h | h
            · exact False.elim (hbu h)
            · exact h
          exact sumOver_ite_mem us b c hb

private lemma sumOver_evalFree {X : Type} [DecidableEq X] (us : List X) :
    ∀ (L : List (X × ℤ)), (∀ p ∈ L, p.1 ∈ us) → sumOver us (evalFree L) = augFree L
  | [], _ => by
      induction us with
      | nil => rfl
      | cons u rest ih =>
        dsimp [sumOver]
        rw [ih (fun _ h => nomatch h)]
        dsimp [evalFree, augFree]
        split_ifs <;> rfl
  | (b, c) :: rest, hmem => by
      change sumOver us (fun a => (if b = a then c else 0) + evalFree rest a) = c + augFree rest
      rw [sumOver_add]
      have hb : b ∈ us := hmem (b, c) (List.mem_cons_self ..)
      have hrest : ∀ p ∈ rest, p.1 ∈ us := fun p hp => hmem p (List.mem_cons_of_mem _ hp)
      rw [sumOver_ite_mem us b c hb, sumOver_evalFree us rest hrest]

private lemma sumOver_altMap {X : Type} [DecidableEq X] (us : List X) :
    ∀ (n : ℕ) (x : Fin (2 * n) → X), (∀ i : Fin (2 * n), x i ∈ us) →
      sumOver us (altMap n x) = 0
  | 0, _, _ => by
      induction us with
      | nil => rfl
      | cons u rest ih =>
        dsimp [sumOver]
        rw [ih (fun i => Fin.elim0 i)]
        dsimp [altMap]
        split_ifs <;> rfl
  | n + 1, x, hmem => by
      change sumOver us (fun a =>
        (altMap n (fun i => x ⟨i.1, by omega⟩) a +
          (if x ⟨2 * n + 1, by omega⟩ = a then 1 else 0)) -
          (if x ⟨2 * n, by omega⟩ = a then 1 else 0)) = 0
      rw [sumOver_sub, sumOver_add]
      have ih := sumOver_altMap us n (fun i => x ⟨i.1, by omega⟩) (fun i => hmem ⟨i.1, by omega⟩)
      rw [ih, sumOver_ite_mem us _ 1 (hmem ⟨2 * n + 1, by omega⟩),
        sumOver_ite_mem us _ 1 (hmem ⟨2 * n, by omega⟩)]
      omega

private def posList {X : Type} : List (X × ℤ) → List X
  | [] => []
  | (b, c) :: rest => (if 0 < c then List.replicate c.toNat b else []) ++ posList rest

private def negList {X : Type} : List (X × ℤ) → List X
  | [] => []
  | (b, c) :: rest => (if c < 0 then List.replicate (-c).toNat b else []) ++ negList rest

private def countList {X : Type} [DecidableEq X] : List X → X → ℤ
  | [], _ => 0
  | b :: rest, a => (if b = a then 1 else 0) + countList rest a

private lemma countList_append {X : Type} [DecidableEq X] :
    ∀ (l₁ l₂ : List X) (a : X), countList (l₁ ++ l₂) a = countList l₁ a + countList l₂ a
  | [], _, _ => by simp [countList]
  | b :: rest, l₂, a => by
      dsimp [List.cons_append, countList]
      rw [countList_append rest l₂ a]
      omega

private lemma countList_replicate {X : Type} [DecidableEq X] :
    ∀ (m : ℕ) (b a : X), countList (List.replicate m b) a = if b = a then (m : ℤ) else 0
  | 0, _, _ => by simp [countList]
  | m + 1, b, a => by
      dsimp [List.replicate, countList]
      rw [countList_replicate m b a]
      split_ifs <;> omega

private lemma posList_negList_len {X : Type} :
    ∀ (L : List (X × ℤ)), ((posList L).length : ℤ) - ((negList L).length : ℤ) = augFree L
  | [] => rfl
  | (b, c) :: rest => by
      dsimp [posList, negList, augFree]
      rw [List.length_append, List.length_append]
      have ih := posList_negList_len rest
      split_ifs <;> simp only [List.length_replicate, List.length_nil] <;> omega

private lemma posList_negList_eval {X : Type} [DecidableEq X] :
    ∀ (L : List (X × ℤ)) (a : X),
      countList (posList L) a - countList (negList L) a = evalFree L a
  | [], _ => rfl
  | (b, c) :: rest, a => by
      dsimp [posList, negList, evalFree]
      rw [countList_append, countList_append]
      have ih := posList_negList_eval rest a
      by_cases hpos : 0 < c
      · have hneg : ¬ c < 0 := by omega
        rw [if_pos hpos, if_neg hneg, countList_replicate]
        dsimp [countList]
        split_ifs <;> omega
      · by_cases hneg : c < 0
        · rw [if_neg hpos, if_pos hneg, countList_replicate]
          dsimp [countList]
          split_ifs <;> omega
        · rw [if_neg hpos, if_neg hneg]
          dsimp [countList]
          split_ifs <;> omega

private lemma countFin_eq_countList_take {X : Type} [DecidableEq X] :
    ∀ (m : ℕ) (l : List X) (hm : m ≤ l.length) (a : X),
      countFin m (fun i => l[i.1]'(by omega)) a = countList (l.take m) a
  | 0, _, _, _ => by simp [countFin, countList]
  | m + 1, l, hm, a => by
      dsimp [countFin]
      rw [countFin_eq_countList_take m l (by omega) a]
      have htake : l.take (m + 1) = l.take m ++ [l[m]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
      rw [htake, countList_append]
      dsimp [countList]
      omega

private lemma part3 (X : Type) [DecidableEq X] (L : List (X × ℤ)) :
    augFree L = 0 ↔
      ∃ (n : ℕ) (x : Fin (2 * n) → X), ∀ a : X, altMap n x a = evalFree L a := by
  constructor
  · intro haug
    let lp := posList L
    let ln := negList L
    have hlen_z : (lp.length : ℤ) - (ln.length : ℤ) = 0 := by
      rw [posList_negList_len L, haug]
    have hlen : lp.length = ln.length := by omega
    let n := lp.length
    let x : Fin (2 * n) → X := fun k =>
      if h : k.1 % 2 = 0 then ln[k.1 / 2]'(by omega) else lp[k.1 / 2]'(by omega)
    refine ⟨n, x, ?_⟩
    intro a
    rw [altMap_eq_sub_countFin]
    have hodd : (fun i : Fin n => x ⟨2 * i.1 + 1, by omega⟩) =
        (fun i : Fin n => lp[i.1]'(by omega)) := by
      funext i
      dsimp [x]
      have hm : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      rw [dif_neg hm]
      congr 1
      omega
    have heven : (fun i : Fin n => x ⟨2 * i.1, by omega⟩) =
        (fun i : Fin n => ln[i.1]'(by omega)) := by
      funext i
      dsimp [x]
      have hm : (2 * i.1) % 2 = 0 := by omega
      rw [dif_pos hm]
      congr 1
      omega
    rw [hodd, heven,
      countFin_eq_countList_take n lp (Nat.le_refl _) a,
      countFin_eq_countList_take n ln (by omega) a,
      List.take_length, List.take_of_length_le (by omega)]
    exact posList_negList_eval L a
  · rintro ⟨n, x, hx⟩
    let us : List X := L.map Prod.fst ++ List.ofFn x
    have hL : ∀ p ∈ L, p.1 ∈ us := fun p hp =>
      List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hxmem : ∀ i : Fin (2 * n), x i ∈ us := fun i =>
      List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hfun : evalFree L = altMap n x := funext (fun a => (hx a).symm)
    rw [← sumOver_evalFree us L hL, hfun, sumOver_altMap us n x hxmem]

/-! ## Parts 4, 5, 6: Group-theoretic `π₁` comparison for `X = BG` -/

private def AbEq {G : Type} [Group G] (a b : G) : Prop :=
  InCommutatorSubgroup G (a * b⁻¹)

private lemma comm_conj {G : Type} [Group G] {a : G} (x : G)
    (ha : InCommutatorSubgroup G a) : InCommutatorSubgroup G (x * a * x⁻¹) := by
  have heq : x * a * x⁻¹ = (x * a * x⁻¹ * a⁻¹) * a := by
    rw [mul_assoc (x * a * x⁻¹), inv_mul_cancel, mul_one]
  rw [heq]
  exact InCommutatorSubgroup.mul (InCommutatorSubgroup.comm x a) ha

private lemma abEq_refl {G : Type} [Group G] (a : G) : AbEq a a := by
  dsimp [AbEq]
  rw [mul_inv_cancel]
  exact InCommutatorSubgroup.one

private lemma abEq_symm {G : Type} [Group G] {a b : G} (h : AbEq a b) : AbEq b a := by
  dsimp [AbEq] at h ⊢
  have heq : b * a⁻¹ = (a * b⁻¹)⁻¹ := by
    rw [mul_inv_rev, inv_inv]
  rw [heq]
  exact InCommutatorSubgroup.inv h

private lemma abEq_trans {G : Type} [Group G] {a b c : G} (h1 : AbEq a b) (h2 : AbEq b c) :
    AbEq a c := by
  dsimp [AbEq] at h1 h2 ⊢
  have heq : a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by
    rw [mul_assoc, ← mul_assoc b⁻¹, inv_mul_cancel, one_mul]
  rw [heq]
  exact InCommutatorSubgroup.mul h1 h2

private lemma abEq_mul {G : Type} [Group G] {a₁ b₁ a₂ b₂ : G}
    (h1 : AbEq a₁ b₁) (h2 : AbEq a₂ b₂) : AbEq (a₁ * a₂) (b₁ * b₂) := by
  dsimp [AbEq] at h1 h2 ⊢
  have heq : (a₁ * a₂) * (b₁ * b₂)⁻¹ = (a₁ * b₁⁻¹) * (b₁ * (a₂ * b₂⁻¹) * b₁⁻¹) := by
    rw [mul_inv_rev, mul_assoc a₁ b₁⁻¹, mul_assoc b₁, ← mul_assoc b₁⁻¹ b₁, inv_mul_cancel,
      one_mul, mul_assoc a₁ a₂, mul_assoc a₂]
  rw [heq]
  exact InCommutatorSubgroup.mul h1 (comm_conj b₁ h2)

private lemma abEq_inv {G : Type} [Group G] {a b : G} (h : AbEq a b) : AbEq a⁻¹ b⁻¹ := by
  have h' := abEq_symm h
  dsimp [AbEq] at h' ⊢
  have heq : a⁻¹ * b⁻¹⁻¹ = a⁻¹ * (b * a⁻¹) * (a⁻¹)⁻¹ := by
    rw [inv_inv, inv_inv, mul_assoc a⁻¹, mul_assoc b, inv_mul_cancel, mul_one]
  rw [heq]
  exact comm_conj a⁻¹ h'

private lemma abEq_comm {G : Type} [Group G] (x y : G) : AbEq (x * y) (y * x) := by
  dsimp [AbEq]
  rw [mul_inv_rev, ← mul_assoc]
  exact InCommutatorSubgroup.comm x y

private lemma abEq_mul_mul_comm {G : Type} [Group G] (a b c d : G) :
    AbEq ((a * b) * (c * d)) ((a * c) * (b * d)) := by
  have h1 : (a * b) * (c * d) = a * ((b * c) * d) := by
    rw [mul_assoc, mul_assoc]
  have h2 : (a * c) * (b * d) = a * ((c * b) * d) := by
    rw [mul_assoc, mul_assoc]
  rw [h1, h2]
  exact abEq_mul (abEq_refl a) (abEq_mul (abEq_comm b c) (abEq_refl d))

private def finProd {G : Type} [Group G] : (n : ℕ) → (Fin n → G) → G
  | 0, _ => 1
  | n + 1, f => finProd n (fun i => f ⟨i.1, by omega⟩) * f ⟨n, by omega⟩

private lemma abEq_finProd_mul {G : Type} [Group G] :
    ∀ (n : ℕ) (f h : Fin n → G),
      AbEq (finProd n (fun i => f i * h i)) (finProd n f * finProd n h)
  | 0, _, _ => by
      dsimp [finProd]
      rw [mul_one]
      exact abEq_refl 1
  | n + 1, f, h => by
      dsimp [finProd]
      have ih := abEq_finProd_mul n (fun i => f ⟨i.1, by omega⟩) (fun i => h ⟨i.1, by omega⟩)
      have h1 := abEq_mul ih (abEq_refl (f ⟨n, by omega⟩ * h ⟨n, by omega⟩))
      exact abEq_trans h1 (abEq_mul_mul_comm _ _ _ _)

private lemma abEq_finProd_one {G : Type} [Group G] :
    ∀ (n : ℕ), finProd n (fun _ : Fin n => (1 : G)) = 1
  | 0 => rfl
  | n + 1 => by
      dsimp [finProd]
      rw [abEq_finProd_one n, mul_one]

private lemma abEq_finProd_update {G : Type} [Group G] :
    ∀ (n : ℕ) (f : Fin n → G) (j : Fin n) (v : G),
      AbEq (finProd n (fun k => if k = j then v else f k)) (finProd n f * (f j)⁻¹ * v)
  | 0, _, j, _ => Fin.elim0 j
  | n + 1, f, j, v => by
      dsimp [finProd]
      by_cases hj : j.1 < n
      · have hne : (⟨n, by omega⟩ : Fin (n + 1)) ≠ j := fun h => by
          have : n = j.1 := congrArg Fin.val h
          omega
        rw [if_neg hne]
        have hfn : (fun i : Fin n => if (⟨i.1, by omega⟩ : Fin (n + 1)) = j then v
            else f ⟨i.1, by omega⟩) =
            (fun i : Fin n => if i = ⟨j.1, hj⟩ then v else f ⟨i.1, by omega⟩) := by
          funext i
          by_cases hik : i.1 = j.1
          · have h1 : (⟨i.1, by omega⟩ : Fin (n + 1)) = j := Fin.ext hik
            have h2 : i = ⟨j.1, hj⟩ := Fin.ext hik
            rw [if_pos h1, if_pos h2]
          · have h1 : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ j := fun h => hik (congrArg Fin.val h)
            have h2 : i ≠ ⟨j.1, hj⟩ := fun h => hik (congrArg Fin.val h)
            rw [if_neg h1, if_neg h2]
        rw [hfn]
        have ih := abEq_finProd_update n (fun i => f ⟨i.1, by omega⟩) ⟨j.1, hj⟩ v
        have h1 := abEq_mul ih (abEq_refl (f ⟨n, by omega⟩))
        dsimp at h1
        have h2 : AbEq (finProd n (fun i => f ⟨i.1, by omega⟩) * (f j)⁻¹ * v * f ⟨n, by omega⟩)
            (finProd n (fun i => f ⟨i.1, by omega⟩) * f ⟨n, by omega⟩ * (f j)⁻¹ * v) := by
          have hl : finProd n (fun i => f ⟨i.1, by omega⟩) * (f j)⁻¹ * v * f ⟨n, by omega⟩ =
              finProd n (fun i => f ⟨i.1, by omega⟩) * (((f j)⁻¹ * v) * f ⟨n, by omega⟩) := by
            rw [mul_assoc, mul_assoc, mul_assoc]
          have hr : finProd n (fun i => f ⟨i.1, by omega⟩) * f ⟨n, by omega⟩ * (f j)⁻¹ * v =
              finProd n (fun i => f ⟨i.1, by omega⟩) * (f ⟨n, by omega⟩ * ((f j)⁻¹ * v)) := by
            rw [mul_assoc, mul_assoc]
          rw [hl, hr]
          exact abEq_mul (abEq_refl _) (abEq_comm _ _)
        exact abEq_trans h1 h2
      · have hjn : j = ⟨n, by omega⟩ := Fin.ext (show j.1 = n by omega)
        have hfn : (fun i : Fin n => if (⟨i.1, by omega⟩ : Fin (n + 1)) = j then v
            else f ⟨i.1, by omega⟩) = (fun i : Fin n => f ⟨i.1, by omega⟩) := by
          funext i
          have hne : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ j := fun h => by
            have : i.1 = j.1 := congrArg Fin.val h
            omega
          rw [if_neg hne]
        rw [hfn]
        simp only [hjn, ↓reduceIte]
        rw [mul_assoc (finProd n _), mul_inv_cancel, mul_one]
        exact abEq_refl _

private lemma abEq_finProd_swap {G : Type} [Group G] (n : ℕ) (f : Fin n → G) (i j : Fin n) :
    AbEq (finProd n (fun k => f (finSwap i j k))) (finProd n f) := by
  by_cases hij : i = j
  · subst hij
    have hfun : (fun k => f (finSwap i i k)) = f := by
      funext k
      by_cases hki : k = i
      · subst hki; rw [finSwap_left]
      · rw [finSwap_other hki hki]
    rw [hfun]
    exact abEq_refl _
  · let f1 : Fin n → G := fun k => if k = i then f j else f k
    have hfun : (fun k => f (finSwap i j k)) = (fun k => if k = j then f i else f1 k) := by
      funext k
      by_cases hkj : k = j
      · subst hkj; rw [finSwap_right, if_pos rfl]
      · rw [if_neg hkj]
        dsimp [f1]
        by_cases hki : k = i
        · subst hki; rw [finSwap_left, if_pos rfl]
        · rw [finSwap_other hki hkj, if_neg hki]
    rw [hfun]
    have h1 := abEq_finProd_update n f1 j (f i)
    have hf1j : f1 j = f j := by dsimp [f1]; rw [if_neg (Ne.symm hij)]
    rw [hf1j] at h1
    have h2 := abEq_finProd_update n f i (f j)
    have h3 := abEq_mul (abEq_mul h2 (abEq_refl (f j)⁻¹)) (abEq_refl (f i))
    have h4 : finProd n f * (f i)⁻¹ * f j * (f j)⁻¹ * f i = finProd n f := by
      rw [mul_assoc (finProd n f * (f i)⁻¹), mul_inv_cancel, mul_one, mul_assoc, inv_mul_cancel,
        mul_one]
    rw [h4] at h3
    exact abEq_trans h1 h3

private lemma abEq_finProd_perm {G : Type} [Group G] :
    ∀ (n : ℕ) (σ : Fin n ≃ Fin n) (f : Fin n → G),
      AbEq (finProd n (fun i => f (σ i))) (finProd n f)
  | 0, _, _ => abEq_refl 1
  | n + 1, σ, f => by
      let last : Fin (n + 1) := ⟨n, by omega⟩
      let sw := finSwap (σ last) last
      let σ' := σ.trans sw
      have hlast : σ' last = last := by
        dsimp [σ', sw]
        exact finSwap_left (σ last) last
      let g : Fin (n + 1) → G := fun k => f (sw k)
      have hcomp : (fun i => f (σ i)) = (fun i => g (σ' i)) := by
        funext i
        dsimp [g, σ', sw]
        exact (congrArg f (sw.left_inv (σ i))).symm
      rw [hcomp]
      dsimp [finProd]
      have hlast' : g (σ' ⟨n, by omega⟩) = g ⟨n, by omega⟩ := congrArg g hlast
      rw [hlast']
      let τ := finRestrict σ' hlast
      have hsub : (fun i : Fin n => g (σ' ⟨i.1, by omega⟩)) =
          (fun i : Fin n => g ⟨(τ i).1, by omega⟩) := rfl
      rw [hsub]
      have ih := abEq_finProd_perm n τ (fun i => g ⟨i.1, by omega⟩)
      have h1 := abEq_mul ih (abEq_refl (g last))
      exact abEq_trans h1 (abEq_finProd_swap (n + 1) f (σ last) last)

private lemma altProd_eq_finProd {G : Type} [Group G] :
    ∀ (n : ℕ) (g : Fin (2 * n) → G),
      altProd n g = finProd n (fun i => (g ⟨2 * i.1, by omega⟩)⁻¹ * g ⟨2 * i.1 + 1, by omega⟩)
  | 0, _ => rfl
  | n + 1, g => by
      simp only [altProd, finProd]
      rw [altProd_eq_finProd n (fun i => g ⟨i.1, by omega⟩)]

private lemma abEq_altProd_mul {G : Type} [Group G] :
    ∀ (n : ℕ) (g₁ g₂ : Fin (2 * n) → G),
      AbEq (altProd n (fun k => g₁ k * g₂ k)) (altProd n g₁ * altProd n g₂)
  | 0, _, _ => by
      dsimp [altProd]
      rw [mul_one]
      exact abEq_refl 1
  | n + 1, g₁, g₂ => by
      dsimp [altProd]
      have ih := abEq_altProd_mul n (fun i => g₁ ⟨i.1, by omega⟩) (fun i => g₂ ⟨i.1, by omega⟩)
      have hstep : AbEq ((g₁ ⟨2 * n, by omega⟩ * g₂ ⟨2 * n, by omega⟩)⁻¹ *
            (g₁ ⟨2 * n + 1, by omega⟩ * g₂ ⟨2 * n + 1, by omega⟩))
          (((g₁ ⟨2 * n, by omega⟩)⁻¹ * g₁ ⟨2 * n + 1, by omega⟩) *
            ((g₂ ⟨2 * n, by omega⟩)⁻¹ * g₂ ⟨2 * n + 1, by omega⟩)) := by
        rw [mul_inv_rev]
        have h1 := abEq_comm (g₂ ⟨2 * n, by omega⟩)⁻¹ (g₁ ⟨2 * n, by omega⟩)⁻¹
        have h2 := abEq_mul h1 (abEq_refl (g₁ ⟨2 * n + 1, by omega⟩ * g₂ ⟨2 * n + 1, by omega⟩))
        exact abEq_trans h2 (abEq_mul_mul_comm _ _ _ _)
      have h1 := abEq_mul ih hstep
      exact abEq_trans h1 (abEq_mul_mul_comm _ _ _ _)

private lemma abEq_altProd_inv {G : Type} [Group G] :
    ∀ (n : ℕ) (g : Fin (2 * n) → G),
      AbEq (altProd n (fun k => (g k)⁻¹)) (altProd n g)⁻¹
  | 0, _ => by
      dsimp [altProd]
      rw [inv_one]
      exact abEq_refl 1
  | n + 1, g => by
      dsimp [altProd]
      rw [inv_inv, mul_inv_rev, mul_inv_rev, inv_inv]
      have ih := abEq_altProd_inv n (fun i => g ⟨i.1, by omega⟩)
      have h1 := abEq_mul ih (abEq_comm (g ⟨2 * n, by omega⟩) (g ⟨2 * n + 1, by omega⟩)⁻¹)
      exact abEq_trans h1 (abEq_comm _ _)

private lemma part4 (G : Type) [Group G] (n : ℕ) (g : Fin (2 * n) → G)
    (hg : InStrictFiberSubgroup G n g) : InCommutatorSubgroup G (altProd n g) := by
  have hab : AbEq (altProd n g) 1 := by
    induction hg with
    | diag σ g h =>
      rw [altProd_eq_finProd]
      let f : Fin n → G := fun i => g ⟨2 * i.1, by omega⟩
      have hfun : (fun i : Fin n => (g ⟨2 * i.1, by omega⟩)⁻¹ * g ⟨2 * i.1 + 1, by omega⟩) =
          (fun i : Fin n => (f i)⁻¹ * f (σ i)) := by
        funext i
        dsimp [f]
        rw [h i]
      rw [hfun]
      have h1 := abEq_finProd_mul n (fun i => (f i)⁻¹) (fun i => f (σ i))
      have h2 := abEq_mul (abEq_refl (finProd n (fun i => (f i)⁻¹))) (abEq_finProd_perm n σ f)
      have h3 := abEq_symm (abEq_finProd_mul n (fun i => (f i)⁻¹) f)
      have h4 : finProd n (fun i => (f i)⁻¹ * f i) = 1 := by
        have h1' : (fun i : Fin n => (f i)⁻¹ * f i) = (fun _ => 1) := by
          funext i; exact inv_mul_cancel (f i)
        rw [h1', abEq_finProd_one]
      rw [h4] at h3
      exact abEq_trans (abEq_trans h1 h2) h3
    | one =>
      rw [altProd_eq_finProd]
      have hfun : (fun _ : Fin n => (1 : G)⁻¹ * 1) = (fun _ => 1) := by
        funext _; rw [inv_one, mul_one]
      rw [hfun, abEq_finProd_one]
      exact abEq_refl 1
    | @mul g₁ g₂ _ _ ih1 ih2 =>
      have h1 := abEq_altProd_mul n g₁ g₂
      have h2 := abEq_mul ih1 ih2
      rw [mul_one] at h2
      exact abEq_trans h1 h2
    | @inv g₁ _ ih =>
      have h1 := abEq_altProd_inv n g₁
      have h2 := abEq_inv ih
      rw [inv_one] at h2
      exact abEq_trans h1 h2
  dsimp [AbEq] at hab
  rw [inv_one, mul_one] at hab
  exact hab

private lemma comm_eq_one_of_abelian {G : Type} [Group G]
    (hab : ∀ x y : G, x * y = y * x) {a : G} (ha : InCommutatorSubgroup G a) : a = 1 := by
  induction ha with
  | comm x y =>
    rw [hab x y, mul_assoc y, mul_inv_cancel, mul_one, mul_inv_cancel]
  | one => rfl
  | mul _ _ ih1 ih2 => rw [ih1, ih2, mul_one]
  | inv _ ih => rw [ih, inv_one]

private lemma strictFiber1_eq {G : Type} [Group G] {g : Fin (2 * 1) → G}
    (hg : InStrictFiberSubgroup G 1 g) : g ⟨1, by omega⟩ = g ⟨0, by omega⟩ := by
  induction hg with
  | diag σ g h =>
    have h0 := h ⟨0, by omega⟩
    have hσ0 : (σ ⟨0, by omega⟩).1 = 0 := by
      have := (σ ⟨0, by omega⟩).2
      omega
    have hidx : (⟨2 * (σ ⟨0, by omega⟩).1, by omega⟩ : Fin (2 * 1)) = ⟨0, by omega⟩ :=
      Fin.ext (show 2 * (σ ⟨0, by omega⟩).1 = 0 by omega)
    rw [hidx] at h0
    exact h0
  | one => rfl
  | mul _ _ ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2
  | inv _ ih => exact congrArg (·⁻¹) ih

private lemma part5 (G : Type) [Group G] :
    (∀ g : Fin (2 * 1) → G,
      InCommutatorSubgroup G (altProd 1 g) → InStrictFiberSubgroup G 1 g) ↔
    (∀ x y : G, x * y = y * x) := by
  constructor
  · intro h x y
    let g : Fin (2 * 1) → G := fun k => if k.1 = 0 then 1 else x * y * x⁻¹ * y⁻¹
    have hcomm : InCommutatorSubgroup G (altProd 1 g) := by
      dsimp [altProd, g]
      rw [one_mul, inv_one, one_mul]
      exact InCommutatorSubgroup.comm x y
    have heq := strictFiber1_eq (h g hcomm)
    dsimp [g] at heq
    calc
      x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by
        rw [mul_assoc (x * y * x⁻¹), ← mul_assoc y⁻¹, inv_mul_cancel, one_mul,
          mul_assoc (x * y), inv_mul_cancel, mul_one]
      _ = 1 * (y * x) := by rw [heq]
      _ = y * x := one_mul (y * x)
  · intro hab g hcomm
    have h1 := comm_eq_one_of_abelian hab hcomm
    dsimp [altProd] at h1
    rw [one_mul] at h1
    change (g ⟨0, by omega⟩)⁻¹ * g ⟨1, by omega⟩ = 1 at h1
    have heq : g ⟨1, by omega⟩ = g ⟨0, by omega⟩ := by
      calc
        g ⟨1, by omega⟩ = g ⟨0, by omega⟩ * ((g ⟨0, by omega⟩)⁻¹ * g ⟨1, by omega⟩) := by
          rw [← mul_assoc, mul_inv_cancel, one_mul]
        _ = g ⟨0, by omega⟩ * 1 := by rw [h1]
        _ = g ⟨0, by omega⟩ := mul_one _
    refine InStrictFiberSubgroup.diag (Equiv.refl (Fin 1)) g ?_
    intro i
    have hi : i.1 = 0 := by omega
    have hidx1 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * 1)) = ⟨1, by omega⟩ :=
      Fin.ext (show 2 * i.1 + 1 = 1 by omega)
    have hidx0 : (⟨2 * (Equiv.refl (Fin 1) i).1, by omega⟩ : Fin (2 * 1)) = ⟨0, by omega⟩ :=
      Fin.ext (show 2 * i.1 = 0 by omega)
    rw [hidx1, hidx0]
    exact heq

private def pairElem {G : Type} [Group G] (n : ℕ) (i : Fin n) (a : G) : Fin (2 * n) → G :=
  fun k => if k.1 = 2 * i.1 ∨ k.1 = 2 * i.1 + 1 then a else 1

private lemma pairElem_mem {G : Type} [Group G] (n : ℕ) (i : Fin n) (a : G) :
    InStrictFiberSubgroup G n (pairElem n i a) := by
  refine InStrictFiberSubgroup.diag (Equiv.refl (Fin n)) (pairElem n i a) ?_
  intro j
  dsimp [pairElem]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
    have h1 : ¬ (2 * j.1 + 1 = 2 * i.1 ∨ 2 * j.1 + 1 = 2 * i.1 + 1) := by omega
    have h2 : ¬ (2 * j.1 = 2 * i.1 ∨ 2 * j.1 = 2 * i.1 + 1) := by omega
    rw [if_neg h1, if_neg h2]

private def crossElem {G : Type} [Group G] (n : ℕ) (i j : Fin n) (a : G) : Fin (2 * n) → G :=
  fun k => if k.1 = 2 * i.1 ∨ k.1 = 2 * j.1 + 1 then a else 1

private lemma crossElem_mem {G : Type} [Group G] (n : ℕ) {i j : Fin n} (hij : i ≠ j) (a : G) :
    InStrictFiberSubgroup G n (crossElem n i j a) := by
  refine InStrictFiberSubgroup.diag (finSwap i j) (crossElem n i j a) ?_
  intro k
  dsimp [crossElem]
  by_cases hkj : k = j
  · subst hkj
    simp only [finSwap_right, or_true, true_or, ↓reduceIte]
  · by_cases hki : k = i
    · subst hki
      simp only [finSwap_left]
      have hne : k.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have h1 : ¬ (2 * k.1 + 1 = 2 * k.1 ∨ 2 * k.1 + 1 = 2 * j.1 + 1) := by omega
      have h2 : ¬ (2 * j.1 = 2 * k.1 ∨ 2 * j.1 = 2 * j.1 + 1) := by omega
      rw [if_neg h1, if_neg h2]
    · simp only [finSwap_other hki hkj]
      have hne1 : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
      have hne2 : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
      have h1 : ¬ (2 * k.1 + 1 = 2 * i.1 ∨ 2 * k.1 + 1 = 2 * j.1 + 1) := by omega
      have h2 : ¬ (2 * k.1 = 2 * i.1 ∨ 2 * k.1 = 2 * j.1 + 1) := by omega
      rw [if_neg h1, if_neg h2]

private def shiftElem {G : Type} [Group G] (n : ℕ) (i j : Fin n) (a : G) : Fin (2 * n) → G :=
  fun k => if k.1 = 2 * i.1 + 1 then a⁻¹ else if k.1 = 2 * j.1 + 1 then a else 1

private lemma shiftElem_mem {G : Type} [Group G] (n : ℕ) {i j : Fin n} (hij : i ≠ j) (a : G) :
    InStrictFiberSubgroup G n (shiftElem n i j a) := by
  have hfun : shiftElem n i j a =
      fun k => crossElem n i j a k * pairElem n i a⁻¹ k := by
    funext k
    dsimp [shiftElem, crossElem, pairElem]
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    by_cases h1 : k.1 = 2 * i.1 + 1
    · have h2 : ¬ (k.1 = 2 * i.1 ∨ k.1 = 2 * j.1 + 1) := by omega
      have h3 : k.1 = 2 * i.1 ∨ k.1 = 2 * i.1 + 1 := Or.inr h1
      rw [if_pos h1, if_neg h2, if_pos h3, one_mul]
    · by_cases h2 : k.1 = 2 * j.1 + 1
      · have h3 : k.1 = 2 * i.1 ∨ k.1 = 2 * j.1 + 1 := Or.inr h2
        have h4 : ¬ (k.1 = 2 * i.1 ∨ k.1 = 2 * i.1 + 1) := by omega
        rw [if_neg h1, if_pos h2, if_pos h3, if_neg h4, mul_one]
      · by_cases h3 : k.1 = 2 * i.1
        · have h4 : k.1 = 2 * i.1 ∨ k.1 = 2 * j.1 + 1 := Or.inl h3
          have h5 : k.1 = 2 * i.1 ∨ k.1 = 2 * i.1 + 1 := Or.inl h3
          rw [if_neg h1, if_neg h2, if_pos h4, if_pos h5, mul_inv_cancel]
        · have h4 : ¬ (k.1 = 2 * i.1 ∨ k.1 = 2 * j.1 + 1) := by omega
          have h5 : ¬ (k.1 = 2 * i.1 ∨ k.1 = 2 * i.1 + 1) := by omega
          rw [if_neg h1, if_neg h2, if_neg h4, if_neg h5, mul_one]
  rw [hfun]
  exact InStrictFiberSubgroup.mul (crossElem_mem n hij a) (pairElem_mem n i a⁻¹)

private def singleOdd0 {G : Type} [Group G] (n : ℕ) (c : G) : Fin (2 * n) → G :=
  fun k => if k.1 = 1 then c else 1

private lemma singleOdd0_comm_mem {G : Type} [Group G] (n : ℕ) (hn : 2 ≤ n) (x y : G) :
    InStrictFiberSubgroup G n (singleOdd0 n (x * y * x⁻¹ * y⁻¹)) := by
  let i1 : Fin n := ⟨1, by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  have hne : i1 ≠ i0 := fun h => by
    have : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  let s := shiftElem n i1 i0 x
  let p := pairElem n i0 y
  have hs : InStrictFiberSubgroup G n s := shiftElem_mem n hne x
  have hp : InStrictFiberSubgroup G n p := pairElem_mem n i0 y
  have hcomb : InStrictFiberSubgroup G n (fun k => ((s k * p k) * (s k)⁻¹) * (p k)⁻¹) :=
    InStrictFiberSubgroup.mul
      (InStrictFiberSubgroup.mul (InStrictFiberSubgroup.mul hs hp) (InStrictFiberSubgroup.inv hs))
      (InStrictFiberSubgroup.inv hp)
  have hfun : singleOdd0 n (x * y * x⁻¹ * y⁻¹) =
      fun k => ((s k * p k) * (s k)⁻¹) * (p k)⁻¹ := by
    funext k
    dsimp [singleOdd0, s, p, shiftElem, pairElem, i1, i0]
    by_cases hk1 : k.1 = 1
    · rw [if_pos hk1, if_neg (by omega), if_pos hk1, if_pos (Or.inr hk1)]
    · rw [if_neg hk1]
      by_cases hk0 : k.1 = 0
      · rw [if_neg (by omega), if_neg (by omega), if_pos (Or.inl hk0),
          one_mul, inv_one, mul_one, mul_inv_cancel]
      · by_cases hk3 : k.1 = 3
        · rw [if_pos hk3, if_neg (by omega), mul_one, inv_one, mul_one, inv_inv, inv_mul_cancel]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            one_mul, inv_one, mul_one, mul_one]
  rw [hfun]
  exact hcomb

private lemma singleOdd0_mem {G : Type} [Group G] (n : ℕ) (hn : 2 ≤ n) {c : G}
    (hc : InCommutatorSubgroup G c) : InStrictFiberSubgroup G n (singleOdd0 n c) := by
  induction hc with
  | comm x y => exact singleOdd0_comm_mem n hn x y
  | one =>
    have hfun : singleOdd0 n (1 : G) = fun _ => 1 := by
      funext k; dsimp [singleOdd0]; split_ifs <;> rfl
    rw [hfun]
    exact InStrictFiberSubgroup.one
  | @mul a b _ _ ih1 ih2 =>
    have hfun : singleOdd0 n (a * b) = fun k => singleOdd0 n a k * singleOdd0 n b k := by
      funext k; dsimp [singleOdd0]; split_ifs <;> simp
    rw [hfun]
    exact InStrictFiberSubgroup.mul ih1 ih2
  | @inv a _ ih =>
    have hfun : singleOdd0 n a⁻¹ = fun k => (singleOdd0 n a k)⁻¹ := by
      funext k; dsimp [singleOdd0]; split_ifs <;> simp
    rw [hfun]
    exact InStrictFiberSubgroup.inv ih

private lemma part6 (G : Type) [Group G] (n : ℕ) (hn : 2 ≤ n) (g : Fin (2 * n) → G) :
    InStrictFiberSubgroup G n g ↔ InCommutatorSubgroup G (altProd n g) := by
  constructor
  · exact part4 G n g
  · intro hcomm
    let evenPart : Fin (2 * n) → G := fun k => g ⟨2 * (k.1 / 2), by omega⟩
    have heven : InStrictFiberSubgroup G n evenPart := by
      refine InStrictFiberSubgroup.diag (Equiv.refl (Fin n)) evenPart ?_
      intro i
      dsimp [evenPart]
      congr 1
      apply Fin.ext
      show 2 * ((2 * i.1 + 1) / 2) = 2 * (2 * i.1 / 2)
      omega
    let swept : (m : ℕ) → m ≤ n → Fin (2 * n) → G := fun m hm k =>
      if k.1 = 1 then altProd m (fun i => g ⟨i.1, by omega⟩)
      else if k.1 % 2 = 1 ∧ 2 * m ≤ k.1 then
        (g ⟨k.1 - 1, by omega⟩)⁻¹ * g k
      else 1
    have hswept_n : swept n (Nat.le_refl n) = singleOdd0 n (altProd n g) := by
      funext k
      dsimp [swept, singleOdd0]
      by_cases hk1 : k.1 = 1
      · rw [if_pos hk1, if_pos hk1]
      · rw [if_neg hk1, if_neg hk1]
        have hnot : ¬ (k.1 % 2 = 1 ∧ 2 * n ≤ k.1) := by omega
        rw [if_neg hnot]
    have hswept_step : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmlt : m < n),
        InStrictFiberSubgroup G n (swept (m + 1) (by omega)) →
        InStrictFiberSubgroup G n (swept m (by omega)) := by
      intro m hm1 hmlt hprev
      let a : G := (g ⟨2 * m, by omega⟩)⁻¹ * g ⟨2 * m + 1, by omega⟩
      let i_m : Fin n := ⟨m, hmlt⟩
      let i_0 : Fin n := ⟨0, by omega⟩
      have hne : i_m ≠ i_0 := fun h => by
        have : m = 0 := congrArg Fin.val h
        omega
      have hsh : InStrictFiberSubgroup G n (shiftElem n i_m i_0 a) :=
        shiftElem_mem n hne a
      have hfun : swept m (by omega) =
          fun k => swept (m + 1) (by omega) k * (shiftElem n i_m i_0 a k)⁻¹ := by
        funext k
        dsimp [swept, shiftElem, i_m, i_0]
        by_cases hk1 : k.1 = 1
        · have hne_m : ¬ k.1 = 2 * m + 1 := by omega
          rw [if_pos hk1, if_pos hk1, if_neg hne_m, if_pos hk1]
          dsimp [altProd, a]
          rw [mul_assoc, mul_inv_cancel, mul_one]
        · rw [if_neg hk1, if_neg hk1]
          by_cases hkm : k.1 = 2 * m + 1
          · rw [if_pos hkm, inv_inv]
            have hc1 : k.1 % 2 = 1 ∧ 2 * m ≤ k.1 := by omega
            have hc2 : ¬ (k.1 % 2 = 1 ∧ 2 * (m + 1) ≤ k.1) := by omega
            rw [if_pos hc1, if_neg hc2, one_mul]
            dsimp [a]
            have h1 : (⟨k.1 - 1, by omega⟩ : Fin (2 * n)) = ⟨2 * m, by omega⟩ :=
              Fin.ext (show k.1 - 1 = 2 * m by omega)
            have h2 : k = ⟨2 * m + 1, by omega⟩ := Fin.ext hkm
            rw [h1]
            exact congrArg (fun idx => (g ⟨2 * m, by omega⟩)⁻¹ * g idx) h2
          · have hne0 : ¬ k.1 = 2 * 0 + 1 := by omega
            rw [if_neg hkm, if_neg hne0, inv_one, mul_one]
            by_cases hge : k.1 % 2 = 1 ∧ 2 * m ≤ k.1
            · have hge' : k.1 % 2 = 1 ∧ 2 * (m + 1) ≤ k.1 := by omega
              rw [if_pos hge, if_pos hge']
            · have hge' : ¬ (k.1 % 2 = 1 ∧ 2 * (m + 1) ≤ k.1) := by omega
              rw [if_neg hge, if_neg hge']
      rw [hfun]
      exact InStrictFiberSubgroup.mul hprev (InStrictFiberSubgroup.inv hsh)
    have hswept_down : ∀ (d : ℕ) (m : ℕ) (hm1 : 1 ≤ m) (hmd : m + d = n),
        InStrictFiberSubgroup G n (swept m (by omega)) := by
      intro d
      induction d with
      | zero =>
        intro m _ hmd
        have hmn : m = n := by omega
        subst m
        rw [hswept_n]
        exact singleOdd0_mem n hn hcomm
      | succ d ih =>
        intro m hm1 hmd
        exact hswept_step m hm1 (by omega) (ih (m + 1) (by omega) (by omega))
    have hswept1 : InStrictFiberSubgroup G n (swept 1 (by omega)) :=
      hswept_down (n - 1) 1 (Nat.le_refl 1) (by omega)
    have hg_eq : g = fun k => evenPart k * swept 1 (by omega) k := by
      funext k
      dsimp [evenPart, swept]
      by_cases hk1 : k.1 = 1
      · rw [if_pos hk1]
        dsimp [altProd]
        rw [one_mul]
        have h0 : (⟨2 * (k.1 / 2), by omega⟩ : Fin (2 * n)) = ⟨0, by omega⟩ :=
          Fin.ext (show 2 * (k.1 / 2) = 0 by omega)
        have h1 : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [h0, ← mul_assoc, mul_inv_cancel, one_mul]
        exact congrArg g h1
      · rw [if_neg hk1]
        by_cases hodd : k.1 % 2 = 1
        · have hc : k.1 % 2 = 1 ∧ 2 * 1 ≤ k.1 := by omega
          rw [if_pos hc]
          have h0 : (⟨2 * (k.1 / 2), by omega⟩ : Fin (2 * n)) = ⟨k.1 - 1, by omega⟩ :=
            Fin.ext (show 2 * (k.1 / 2) = k.1 - 1 by omega)
          rw [h0, ← mul_assoc, mul_inv_cancel, one_mul]
        · have hc : ¬ (k.1 % 2 = 1 ∧ 2 * 1 ≤ k.1) := by omega
          rw [if_neg hc, mul_one]
          congr 1
          apply Fin.ext
          show k.1 = 2 * (k.1 / 2)
          omega
    rw [hg_eq]
    exact InStrictFiberSubgroup.mul heven hswept1

theorem OMA.solution : type_of% @OMA.S_mo_251536.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ n x
    exact part1 X n x
  · intro X _ n x₀
    exact part2 X n x₀
  · intro X _ L
    exact part3 X L
  · intro G _ n g hg
    exact part4 G n g hg
  · intro G _
    exact part5 G
  · intro G _ n hn g
    exact part6 G n hn g
