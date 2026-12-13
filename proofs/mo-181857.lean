import OMAStatements.S_mo_181857

namespace OMA.P_mo_181857

open scoped BigOperators
open OMA.S_mo_181857

private lemma sum_mul_left {α R : Type} [DecidableEq α] [CommRing R] (t : Finset α)
    (c : R) (f : α → R) :
    c * ∑ x ∈ t, f x = ∑ x ∈ t, c * f x := by
  refine Finset.induction_on t ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, mul_add, ih, Finset.sum_insert ha]

private lemma sum_mul_right {α R : Type} [DecidableEq α] [CommRing R] (t : Finset α)
    (f : α → R) (c : R) :
    (∑ x ∈ t, f x) * c = ∑ x ∈ t, f x * c := by
  rw [mul_comm, sum_mul_left]
  refine Finset.sum_congr rfl fun x _ => mul_comm c (f x)

private lemma mulCyclic_comm {R : Type} [CommRing R] (n : ℕ) (s : R) (f g : Fin n → R) :
    mulCyclic n s f g = mulCyclic n s g f := by
  funext k
  dsimp only [mulCyclic]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Nat.add_comm b.1 a.1, mul_comm (f b) (g a)]

private lemma mulCyclic_one_left {R : Type} [CommRing R] (n : ℕ) (hn : 0 < n) (s : R)
    (f : Fin n → R) :
    mulCyclic n s (oneCyclic n) f = f := by
  funext k
  dsimp only [mulCyclic, oneCyclic]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      have hne1 : b.1 ≠ k.1 := fun h => hbk (Fin.ext h)
      have hne2 : b.1 ≠ k.1 + n := by omega
      simp [hne1, hne2]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · intro a _ ha0
    have ha : a.1 ≠ 0 := fun h => ha0 (Fin.ext h)
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro h0
    exact absurd (Finset.mem_univ (⟨0, hn⟩ : Fin n)) h0

private def tripleTerm {R : Type} [CommRing R] (n : ℕ) (s : R) (f g h : Fin n → R)
    (k a b c : Fin n) : R :=
  if a.1 + b.1 + c.1 = k.1 then f a * g b * h c
  else if a.1 + b.1 + c.1 = k.1 + n then s * (f a * g b * h c)
  else if a.1 + b.1 + c.1 = k.1 + 2 * n then s * (s * (f a * g b * h c))
  else 0

private lemma mulCyclic_assoc_lhs {R : Type} [CommRing R] (n : ℕ) (hn : 0 < n) (s : R)
    (f g h : Fin n → R) (k : Fin n) :
    mulCyclic n s (mulCyclic n s f g) h k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, tripleTerm n s f g h k a b c := by
  dsimp only [mulCyclic]
  have hpush : ∀ d c : Fin n,
      (if d.1 + c.1 = k.1 then
          (∑ a : Fin n, ∑ b : Fin n,
            if a.1 + b.1 = d.1 then f a * g b
            else if a.1 + b.1 = d.1 + n then s * (f a * g b)
            else 0) * h c
        else if d.1 + c.1 = k.1 + n then
          s * ((∑ a : Fin n, ∑ b : Fin n,
            if a.1 + b.1 = d.1 then f a * g b
            else if a.1 + b.1 = d.1 + n then s * (f a * g b)
            else 0) * h c)
        else 0) =
      ∑ a : Fin n, ∑ b : Fin n,
        if d.1 + c.1 = k.1 then
          (if a.1 + b.1 = d.1 then f a * g b
           else if a.1 + b.1 = d.1 + n then s * (f a * g b)
           else 0) * h c
        else if d.1 + c.1 = k.1 + n then
          s * ((if a.1 + b.1 = d.1 then f a * g b
                else if a.1 + b.1 = d.1 + n then s * (f a * g b)
                else 0) * h c)
        else 0 := by
    intro d c
    split_ifs
    · rw [sum_mul_right]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sum_mul_right]
    · rw [sum_mul_right, sum_mul_left]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sum_mul_right, sum_mul_left]
    · simp
  trans (∑ d : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      if d.1 + c.1 = k.1 then
        (if a.1 + b.1 = d.1 then f a * g b
         else if a.1 + b.1 = d.1 + n then s * (f a * g b)
         else 0) * h c
      else if d.1 + c.1 = k.1 + n then
        s * ((if a.1 + b.1 = d.1 then f a * g b
              else if a.1 + b.1 = d.1 + n then s * (f a * g b)
              else 0) * h c)
      else 0)
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => hpush d c
  rw [Finset.sum_comm]
  trans (∑ c : Fin n, ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n,
      if d.1 + c.1 = k.1 then
        (if a.1 + b.1 = d.1 then f a * g b
         else if a.1 + b.1 = d.1 + n then s * (f a * g b)
         else 0) * h c
      else if d.1 + c.1 = k.1 + n then
        s * ((if a.1 + b.1 = d.1 then f a * g b
              else if a.1 + b.1 = d.1 + n then s * (f a * g b)
              else 0) * h c)
      else 0)
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  trans (∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      if d.1 + c.1 = k.1 then
        (if a.1 + b.1 = d.1 then f a * g b
         else if a.1 + b.1 = d.1 + n then s * (f a * g b)
         else 0) * h c
      else if d.1 + c.1 = k.1 + n then
        s * ((if a.1 + b.1 = d.1 then f a * g b
              else if a.1 + b.1 = d.1 + n then s * (f a * g b)
              else 0) * h c)
      else 0)
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  let d₀ : Fin n := ⟨(a.1 + b.1) % n, Nat.mod_lt _ hn⟩
  rw [Finset.sum_eq_single d₀]
  · dsimp only [tripleTerm, d₀]
    by_cases hab : a.1 + b.1 < n
    · have hmod : (a.1 + b.1) % n = a.1 + b.1 := Nat.mod_eq_of_lt hab
      simp only [hmod]
      split_ifs <;> first | rfl | omega
    · have hmod : (a.1 + b.1) % n = a.1 + b.1 - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      split_ifs <;> try omega
      · rw [mul_assoc]
      · rw [mul_assoc]
      · rfl
  · intro d _ hd
    have hne1 : a.1 + b.1 ≠ d.1 := by
      intro h
      apply hd
      exact Fin.ext (by dsimp only [d₀]; rw [h, Nat.mod_eq_of_lt d.2])
    have hne2 : a.1 + b.1 ≠ d.1 + n := by
      intro h
      apply hd
      exact Fin.ext (by dsimp only [d₀]; rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt d.2])
    simp [hne1, hne2]
  · intro hd
    exact absurd (Finset.mem_univ d₀) hd

private lemma mulCyclic_assoc_rhs {R : Type} [CommRing R] (n : ℕ) (hn : 0 < n) (s : R)
    (f g h : Fin n → R) (k : Fin n) :
    mulCyclic n s f (mulCyclic n s g h) k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, tripleTerm n s f g h k a b c := by
  dsimp only [mulCyclic]
  have hpush : ∀ a d : Fin n,
      (if a.1 + d.1 = k.1 then
          f a * (∑ b : Fin n, ∑ c : Fin n,
            if b.1 + c.1 = d.1 then g b * h c
            else if b.1 + c.1 = d.1 + n then s * (g b * h c)
            else 0)
        else if a.1 + d.1 = k.1 + n then
          s * (f a * (∑ b : Fin n, ∑ c : Fin n,
            if b.1 + c.1 = d.1 then g b * h c
            else if b.1 + c.1 = d.1 + n then s * (g b * h c)
            else 0))
        else 0) =
      ∑ b : Fin n, ∑ c : Fin n,
        if a.1 + d.1 = k.1 then
          f a * (if b.1 + c.1 = d.1 then g b * h c
                 else if b.1 + c.1 = d.1 + n then s * (g b * h c)
                 else 0)
        else if a.1 + d.1 = k.1 + n then
          s * (f a * (if b.1 + c.1 = d.1 then g b * h c
                      else if b.1 + c.1 = d.1 + n then s * (g b * h c)
                      else 0))
        else 0 := by
    intro a d
    split_ifs
    · rw [sum_mul_left]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sum_mul_left]
    · rw [sum_mul_left, sum_mul_left]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sum_mul_left, sum_mul_left]
    · simp
  refine Finset.sum_congr rfl fun a _ => ?_
  trans (∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a.1 + d.1 = k.1 then
        f a * (if b.1 + c.1 = d.1 then g b * h c
               else if b.1 + c.1 = d.1 + n then s * (g b * h c)
               else 0)
      else if a.1 + d.1 = k.1 + n then
        s * (f a * (if b.1 + c.1 = d.1 then g b * h c
                    else if b.1 + c.1 = d.1 + n then s * (g b * h c)
                    else 0))
      else 0)
  · refine Finset.sum_congr rfl fun d _ => hpush a d
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  let d₁ : Fin n := ⟨(b.1 + c.1) % n, Nat.mod_lt _ hn⟩
  rw [Finset.sum_eq_single d₁]
  · dsimp only [tripleTerm, d₁]
    by_cases hbc : b.1 + c.1 < n
    · have hmod : (b.1 + c.1) % n = b.1 + c.1 := Nat.mod_eq_of_lt hbc
      simp only [hmod]
      split_ifs <;> try omega
      · rw [mul_assoc]
      · rw [mul_assoc]
      · rfl
    · have hmod : (b.1 + c.1) % n = b.1 + c.1 - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      split_ifs <;> try omega
      · rw [mul_left_comm, mul_assoc]
      · rw [mul_left_comm (f a) s, mul_assoc]
      · rfl
  · intro d _ hd
    have hne1 : b.1 + c.1 ≠ d.1 := by
      intro h
      apply hd
      exact Fin.ext (by dsimp only [d₁]; rw [h, Nat.mod_eq_of_lt d.2])
    have hne2 : b.1 + c.1 ≠ d.1 + n := by
      intro h
      apply hd
      exact Fin.ext (by dsimp only [d₁]; rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt d.2])
    simp [hne1, hne2]
  · intro hd
    exact absurd (Finset.mem_univ d₁) hd

private lemma mulCyclic_assoc {R : Type} [CommRing R] (n : ℕ) (hn : 0 < n) (s : R)
    (f g h : Fin n → R) :
    mulCyclic n s (mulCyclic n s f g) h = mulCyclic n s f (mulCyclic n s g h) := by
  funext k
  rw [mulCyclic_assoc_lhs n hn s f g h k, mulCyclic_assoc_rhs n hn s f g h k]

private def basisCyclic {R : Type} [CommRing R] (n : ℕ) (m : ℕ) : Fin n → R :=
  fun k => if k.1 = m then 1 else 0

private lemma mulCyclic_basis_gen {R : Type} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (s : R)
    (m : ℕ) (hm : m + 1 < n) :
    mulCyclic n s (basisCyclic n m) (genCyclic n) = basisCyclic n (m + 1) := by
  funext k
  dsimp only [mulCyclic, basisCyclic, genCyclic]
  rw [Finset.sum_eq_single ⟨m, by omega⟩]
  · rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · have hne2 : m + 1 ≠ k.1 + n := by omega
      simp only [↓reduceIte, mul_one, hne2]
      by_cases h : k.1 = m + 1
      · simp [h]
      · have h' : m + 1 ≠ k.1 := fun he => h he.symm
        simp [h, h']
    · intro b _ hb1
      have hb : b.1 ≠ 1 := fun h => hb1 (Fin.ext h)
      simp [hb]
    · intro h1
      exact absurd (Finset.mem_univ (⟨1, by omega⟩ : Fin n)) h1
  · intro a _ ham
    have ha : a.1 ≠ m := fun h => ham (Fin.ext h)
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro hm'
    exact absurd (Finset.mem_univ (⟨m, by omega⟩ : Fin n)) hm'

private lemma powCyclic_gen_lt {R : Type} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (s : R) :
    ∀ m : ℕ, m < n → powCyclic n s (genCyclic n) m = basisCyclic n m := by
  intro m
  induction m with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro hm
    dsimp only [powCyclic]
    rw [ih (by omega), mulCyclic_basis_gen n hn s m hm]

private lemma mulCyclic_basis_pred_gen {R : Type} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (s : R) :
    mulCyclic n s (basisCyclic n (n - 1)) (genCyclic n) = smulCyclic s (oneCyclic n) := by
  funext k
  dsimp only [mulCyclic, basisCyclic, genCyclic, smulCyclic, oneCyclic]
  rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · have hne1 : n - 1 + 1 ≠ k.1 := by omega
      simp only [↓reduceIte, mul_one, hne1]
      by_cases hk : k.1 = 0
      · have heq : n - 1 + 1 = k.1 + n := by omega
        simp [hk, heq]
      · have hne2 : n - 1 + 1 ≠ k.1 + n := by omega
        simp [hk, hne2]
    · intro b _ hb1
      have hb : b.1 ≠ 1 := fun h => hb1 (Fin.ext h)
      simp [hb]
    · intro h1
      exact absurd (Finset.mem_univ (⟨1, by omega⟩ : Fin n)) h1
  · intro a _ ham
    have ha : a.1 ≠ n - 1 := fun h => ham (Fin.ext h)
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro hm'
    exact absurd (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)) hm'

private lemma powCyclic_gen_eq {R : Type} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (s : R) :
    powCyclic n s (genCyclic n) n = smulCyclic s (oneCyclic n) := by
  have h : powCyclic n s (genCyclic n) (n - 1 + 1) = smulCyclic s (oneCyclic n) := by
    dsimp only [powCyclic]
    rw [powCyclic_gen_lt n hn s (n - 1) (by omega), mulCyclic_basis_pred_gen n hn s]
  rwa [show n - 1 + 1 = n by omega] at h

private lemma scaleCyclic_comp {R : Type} [CommRing R] {n : ℕ} (μ₁ μ₂ : R) (f : Fin n → R) :
    scaleCyclic μ₂ (scaleCyclic μ₁ f) = scaleCyclic (μ₁ * μ₂) f := by
  funext k
  dsimp only [scaleCyclic]
  rw [mul_pow, ← mul_assoc, mul_comm (μ₂ ^ k.1) (μ₁ ^ k.1)]

private lemma scaleCyclic_one {R : Type} [CommRing R] {n : ℕ} (f : Fin n → R) :
    scaleCyclic (1 : R) f = f := by
  funext k
  simp [scaleCyclic]

private lemma scaleCyclic_isCyclicAlgHom {R : Type} [CommRing R] (n : ℕ) (s₁ s₂ μ : R)
    (hs : s₁ = μ ^ n * s₂) :
    IsCyclicAlgHom n s₁ s₂ (scaleCyclic μ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    dsimp only [scaleCyclic, oneCyclic]
    split_ifs with hk
    · simp [hk]
    · simp
  · intro f g
    funext k
    dsimp only [scaleCyclic, addCyclic]
    rw [mul_add]
  · intro r f
    funext k
    dsimp only [scaleCyclic, smulCyclic]
    rw [mul_left_comm]
  · intro f g
    funext k
    dsimp only [scaleCyclic, mulCyclic]
    rw [sum_mul_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_mul_left]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h1 h2
    · rw [← h1, pow_add]
      rw [mul_assoc (μ ^ a.1), mul_left_comm (μ ^ b.1) (f a), ← mul_assoc]
    · rw [hs]
      have hpow : μ ^ k.1 * μ ^ n = μ ^ a.1 * μ ^ b.1 := by
        rw [← pow_add, ← h2, pow_add]
      calc
        μ ^ k.1 * (μ ^ n * s₂ * (f a * g b))
            = (μ ^ k.1 * μ ^ n) * (s₂ * (f a * g b)) := by
              rw [mul_assoc (μ ^ n), ← mul_assoc (μ ^ k.1)]
        _ = (μ ^ a.1 * μ ^ b.1) * (s₂ * (f a * g b)) := by rw [hpow]
        _ = s₂ * (μ ^ a.1 * μ ^ b.1 * (f a * g b)) := by
              rw [mul_left_comm (μ ^ a.1 * μ ^ b.1) s₂]
        _ = s₂ * (μ ^ a.1 * f a * (μ ^ b.1 * g b)) := by
              congr 1
              rw [mul_assoc (μ ^ a.1), mul_left_comm (μ ^ b.1) (f a), ← mul_assoc]
    · exact mul_zero _

private lemma scaleCyclic_converse {R : Type} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (s lam μ : R)
    (hnd : ∀ x : R, x * s = 0 → x = 0)
    (hmul : ∀ f g, scaleCyclic μ (mulCyclic n (lam * s) f g) =
      mulCyclic n s (scaleCyclic μ f) (scaleCyclic μ g)) :
    μ ^ n = lam := by
  have h0 := congrFun (hmul (basisCyclic n (n - 1)) (genCyclic n)) ⟨0, by omega⟩
  rw [mulCyclic_basis_pred_gen n hn (lam * s)] at h0
  have hlhs : scaleCyclic μ (smulCyclic (lam * s) (oneCyclic n)) ⟨0, by omega⟩ = lam * s := by
    simp [scaleCyclic, smulCyclic, oneCyclic]
  have hrhs : mulCyclic n s (scaleCyclic μ (basisCyclic n (n - 1)))
      (scaleCyclic μ (genCyclic n)) ⟨0, by omega⟩ = μ ^ n * s := by
    dsimp only [mulCyclic, scaleCyclic, basisCyclic, genCyclic]
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · have hne1 : n - 1 + 1 ≠ 0 := by omega
        have heq : n - 1 + 1 = 0 + n := by omega
        rw [if_neg hne1, if_pos heq]
        simp only [↓reduceIte, mul_one]
        rw [← pow_add, show n - 1 + 1 = n by omega, mul_comm]
      · intro b _ hb1
        have hb : b.1 ≠ 1 := fun h => hb1 (Fin.ext h)
        simp [hb]
      · intro h1
        exact absurd (Finset.mem_univ (⟨1, by omega⟩ : Fin n)) h1
    · intro a _ ham
      have ha : a.1 ≠ n - 1 := fun h => ham (Fin.ext h)
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha]
    · intro hm'
      exact absurd (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)) hm'
  rw [hlhs, hrhs] at h0
  have hsub : (μ ^ n - lam) * s = 0 := by
    rw [sub_mul, ← h0, sub_self]
  exact sub_eq_zero.mp (hnd _ hsub)

private lemma int_sq_nonneg (x : ℤ) : (0 : ℤ) ≤ x * x := by
  by_cases h : (0 : ℤ) ≤ x
  · exact Int.mul_nonneg h h
  · have h' : (0 : ℤ) ≤ -x := by omega
    have hmul : (0 : ℤ) ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    rwa [neg_mul_neg] at hmul

private lemma no_hom_int_neg_one_to_one :
    ¬ ∃ Φ : (Fin 2 → ℤ) → (Fin 2 → ℤ), IsCyclicAlgHom 2 (-1) 1 Φ := by
  rintro ⟨Φ, h1, _, hsmul, hmul⟩
  have hsq : mulCyclic 2 (-1 : ℤ) (genCyclic 2) (genCyclic 2) =
      smulCyclic (-1 : ℤ) (oneCyclic 2) := by
    have h := powCyclic_gen_eq (R := ℤ) 2 (by omega) (-1)
    dsimp only [powCyclic] at h
    rw [mulCyclic_one_left 2 (by omega) (-1) (genCyclic 2)] at h
    exact h
  have hΦ : mulCyclic 2 (1 : ℤ) (Φ (genCyclic 2)) (Φ (genCyclic 2)) =
      smulCyclic (-1 : ℤ) (oneCyclic 2) := by
    rw [← hmul, hsq, hsmul, h1]
  have h0 := congrFun hΦ ⟨0, by omega⟩
  dsimp only [mulCyclic, smulCyclic, oneCyclic] at h0
  rw [Fin.sum_univ_two] at h0
  simp only [Fin.sum_univ_two] at h0
  have hval : Φ (genCyclic 2) 0 * Φ (genCyclic 2) 0 +
      Φ (genCyclic 2) 1 * Φ (genCyclic 2) 1 = -1 := by
    simpa using h0
  have ha : (0 : ℤ) ≤ Φ (genCyclic 2) 0 * Φ (genCyclic 2) 0 := int_sq_nonneg _
  have hb : (0 : ℤ) ≤ Φ (genCyclic 2) 1 * Φ (genCyclic 2) 1 := int_sq_nonneg _
  omega

end OMA.P_mo_181857

theorem OMA.solution : type_of% @OMA.S_mo_181857.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ n hn s
    exact ⟨OMA.P_mo_181857.mulCyclic_comm n s,
      OMA.P_mo_181857.mulCyclic_one_left n (by omega) s,
      OMA.P_mo_181857.mulCyclic_assoc n (by omega) s,
      OMA.P_mo_181857.powCyclic_gen_eq n hn s⟩
  · intro R _ n s₁ s₂ s₃ g₁₂ g₂₃ h12 h23
    refine ⟨OMA.P_mo_181857.scaleCyclic_isCyclicAlgHom n s₁ s₂ g₁₂ h12,
      OMA.P_mo_181857.scaleCyclic_isCyclicAlgHom n s₂ s₃ g₂₃ h23,
      OMA.P_mo_181857.scaleCyclic_isCyclicAlgHom n s₁ s₃ (g₁₂ * g₂₃) ?_,
      fun f => OMA.P_mo_181857.scaleCyclic_comp g₁₂ g₂₃ f⟩
    rw [h12, h23, mul_pow, mul_assoc]
  · intro R _ n s lam μ μInv hinv hlam
    have hinv' : μInv * μ = 1 := by rw [mul_comm, hinv]
    have hlamInv : s = μInv ^ n * (lam * s) := by
      rw [← mul_assoc, ← hlam, ← mul_pow, hinv', one_pow, one_mul]
    refine ⟨OMA.P_mo_181857.scaleCyclic_isCyclicAlgHom n (lam * s) s μ (by rw [hlam]),
      OMA.P_mo_181857.scaleCyclic_isCyclicAlgHom n s (lam * s) μInv hlamInv,
      fun f => by rw [OMA.P_mo_181857.scaleCyclic_comp, hinv, OMA.P_mo_181857.scaleCyclic_one],
      fun f => by rw [OMA.P_mo_181857.scaleCyclic_comp, hinv', OMA.P_mo_181857.scaleCyclic_one],
      fun g f => by rw [OMA.P_mo_181857.scaleCyclic_comp, OMA.P_mo_181857.scaleCyclic_comp, mul_comm],
      fun μ₂ μ₂Inv hinv₂ hlam₂ => ⟨fun f => OMA.P_mo_181857.scaleCyclic_comp μ μ₂Inv f, ?_⟩⟩
    rw [mul_pow, hlam, ← hlam₂, ← mul_pow, hinv₂, one_pow]
  · intro R _ n hn s lam μ hnd hmul
    exact OMA.P_mo_181857.scaleCyclic_converse n hn s lam μ hnd hmul
  · refine ⟨OMA.P_mo_181857.no_hom_int_neg_one_to_one, ?_⟩
    intro R _ s i hi
    have hinv : i * (-i) = 1 := by rw [mul_neg, hi, neg_neg]
    have hinv' : (-i) * i = 1 := by rw [mul_comm, hinv]
    have hsq : i ^ 2 = -1 := by rw [pow_two, hi]
    have hsqInv : (-i) ^ 2 = -1 := by rw [pow_two, neg_mul_neg, hi]
    refine ⟨OMA.P_mo_181857.scaleCyclic_isCyclicAlgHom 2 (-s) s i (by rw [hsq, neg_one_mul]),
      OMA.P_mo_181857.scaleCyclic_isCyclicAlgHom 2 s (-s) (-i) (by rw [hsqInv, neg_one_mul, neg_neg]),
      fun f => by rw [OMA.P_mo_181857.scaleCyclic_comp, hinv, OMA.P_mo_181857.scaleCyclic_one],
      fun f => by rw [OMA.P_mo_181857.scaleCyclic_comp, hinv', OMA.P_mo_181857.scaleCyclic_one]⟩
