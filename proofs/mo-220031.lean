import OMAStatements.S_mo_220031

namespace OMA.P_mo_220031

open OMA.S_mo_220031

/-! ## 1. Abelian Group and Finite Sum Algebra -/

private theorem ab_add_right_neg (M : AbGroup) (a : M.Carrier) :
    M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem ab_add_left_cancel (M : AbGroup) {a b c : M.Carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem ab_eq_of_add_neg_eq_zero (M : AbGroup) {a b : M.Carrier}
    (h : M.add a (M.neg b) = M.zero) : a = b := by
  have h1 := congrArg (fun z => M.add z b) h
  rw [M.add_assoc, M.add_left_neg, M.add_zero, M.zero_add] at h1
  exact h1

private theorem ab_neg_zero (M : AbGroup) : M.neg M.zero = M.zero := by
  apply ab_add_left_cancel M (a := M.zero)
  rw [ab_add_right_neg, M.zero_add]

private theorem ab_neg_neg (M : AbGroup) (a : M.Carrier) : M.neg (M.neg a) = a := by
  apply ab_add_left_cancel M (a := M.neg a)
  rw [ab_add_right_neg, M.add_left_neg]

private theorem ab_neg_add (M : AbGroup) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  apply ab_add_left_cancel M (a := M.add a b)
  rw [ab_add_right_neg]
  symm
  calc M.add (M.add a b) (M.add (M.neg a) (M.neg b))
      = M.add (M.add a (M.neg a)) (M.add b (M.neg b)) := by
          rw [M.add_assoc, ← M.add_assoc b (M.neg a), M.add_comm b (M.neg a),
            M.add_assoc (M.neg a), ← M.add_assoc]
    _ = M.zero := by rw [ab_add_right_neg, ab_add_right_neg, M.zero_add]

private theorem abSign_zero (M : AbGroup) (k : Nat) : abSign M k M.zero = M.zero := by
  unfold abSign
  split
  · rfl
  · exact ab_neg_zero M

private theorem abSign_succ (M : AbGroup) (k : Nat) (x : M.Carrier) :
    abSign M (k + 1) x = M.neg (abSign M k x) := by
  unfold abSign
  have h : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 ≠ 0 := by omega
    simp only [hk, hk1, ↓reduceIte]
  · have hk1 : (k + 1) % 2 = 0 := by omega
    simp only [hk, hk1, ↓reduceIte]
    exact (ab_neg_neg M x).symm

private theorem abSign_add (M : AbGroup) (k l : Nat) (x : M.Carrier) :
    abSign M k (abSign M l x) = abSign M (k + l) x := by
  induction k with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    rw [abSign_succ, ih, Nat.succ_add, abSign_succ]

private theorem abSign_twice (M : AbGroup) (k : Nat) (x : M.Carrier) :
    abSign M k (abSign M k x) = x := by
  rw [abSign_add]
  unfold abSign
  have h : (k + k) % 2 = 0 := by omega
  simp only [h, ↓reduceIte]

private theorem abSum_congr (M : AbGroup) {n : Nat} {f g : Fin n → M.Carrier}
    (h : ∀ i, f i = g i) : abSum M f = abSum M g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change M.add (abSum M (fun i => f i.castSucc)) (f (Fin.last n)) =
      M.add (abSum M (fun i => g i.castSucc)) (g (Fin.last n))
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem abSum_zero (M : AbGroup) (n : Nat) :
    abSum M (fun _ : Fin n => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change M.add (abSum M (fun _ : Fin n => M.zero)) M.zero = M.zero
    rw [ih, M.add_zero]

private theorem abSum_add (M : AbGroup) {n : Nat} (f g : Fin n → M.Carrier) :
    abSum M (fun i => M.add (f i) (g i)) = M.add (abSum M f) (abSum M g) := by
  induction n with
  | zero => exact (M.zero_add M.zero).symm
  | succ n ih =>
    change M.add (abSum M (fun i => M.add (f i.castSucc) (g i.castSucc)))
        (M.add (f (Fin.last n)) (g (Fin.last n))) =
      M.add (M.add (abSum M (fun i => f i.castSucc)) (f (Fin.last n)))
        (M.add (abSum M (fun i => g i.castSucc)) (g (Fin.last n)))
    rw [ih]
    rw [M.add_assoc, M.add_assoc, ← M.add_assoc (abSum M (fun i => g i.castSucc)),
      M.add_comm (abSum M (fun i => g i.castSucc)) (f (Fin.last n)),
      M.add_assoc (f (Fin.last n))]

private theorem abSum_neg (M : AbGroup) {n : Nat} (f : Fin n → M.Carrier) :
    abSum M (fun i => M.neg (f i)) = M.neg (abSum M f) := by
  induction n with
  | zero => exact (ab_neg_zero M).symm
  | succ n ih =>
    change M.add (abSum M (fun i => M.neg (f i.castSucc))) (M.neg (f (Fin.last n))) =
      M.neg (M.add (abSum M (fun i => f i.castSucc)) (f (Fin.last n)))
    rw [ih, ab_neg_add]

private theorem abSum_sign (M : AbGroup) {n : Nat} (k : Nat) (f : Fin n → M.Carrier) :
    abSum M (fun i => abSign M k (f i)) = abSign M k (abSum M f) := by
  unfold abSign
  split
  · rfl
  · exact abSum_neg M f

private theorem abSum_single (M : AbGroup) {n : Nat} (t : Fin n) (f : Fin n → M.Carrier)
    (h : ∀ i : Fin n, i ≠ t → f i = M.zero) : abSum M f = f t := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    change M.add (abSum M (fun i => f i.castSucc)) (f (Fin.last n)) = f t
    by_cases ht : t = Fin.last n
    · subst ht
      have h0 : abSum M (fun i : Fin n => f i.castSucc) = M.zero := by
        rw [abSum_congr M (fun i => h i.castSucc (fun heq => by
          have hv : i.val = n := congrArg Fin.val heq
          exact Nat.ne_of_lt i.isLt hv))]
        exact abSum_zero M n
      rw [h0, M.zero_add]
    · have htlt : t.val < n := by
        have hne : t.val ≠ n := fun hv => ht (Fin.ext hv)
        omega
      let t' : Fin n := ⟨t.val, htlt⟩
      have hflast : f (Fin.last n) = M.zero := h (Fin.last n) (Ne.symm ht)
      have hrec := ih t' (fun i => f i.castSucc) (fun i hi => h i.castSucc (fun heq => by
        apply hi
        exact Fin.ext (show i.val = t'.val from congrArg (fun x : Fin (n + 1) => x.val) heq)))
      rw [hflast, M.add_zero, hrec]
      exact congrArg f (Fin.ext rfl)

private theorem abSum_split (M : AbGroup) {n : Nat} (t : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    abSum M f = M.add (f t) (abSum M (fun i : Fin n => f (skipIdx t i))) := by
  induction n with
  | zero =>
    have ht0 : t = Fin.last 0 := Fin.ext (by omega)
    subst ht0
    change M.add M.zero (f (Fin.last 0)) = M.add (f (Fin.last 0)) M.zero
    rw [M.zero_add, M.add_zero]
  | succ n ih =>
    change M.add (abSum M (fun i : Fin (n + 1) => f i.castSucc)) (f (Fin.last (n + 1))) =
      M.add (f t) (M.add (abSum M (fun i : Fin n => f (skipIdx t i.castSucc)))
        (f (skipIdx t (Fin.last n))))
    by_cases ht : t.val = n + 1
    · have hteq : t = Fin.last (n + 1) := Fin.ext ht
      subst hteq
      have hskip : ∀ i : Fin (n + 1), skipIdx (Fin.last (n + 1)) i = i.castSucc := fun i => by
        unfold skipIdx
        have hi : i.val < (Fin.last (n + 1)).val := i.isLt
        simp only [hi, ↓reduceIte]
        rfl
      rw [M.add_comm (abSum M (fun i : Fin (n + 1) => f i.castSucc))]
      apply congrArg (M.add (f (Fin.last (n + 1))))
      change M.add (abSum M (fun i : Fin n => f i.castSucc.castSucc)) (f (Fin.last n).castSucc) = _
      rw [abSum_congr M (fun i : Fin n => congrArg f (hskip i.castSucc).symm),
        ← hskip (Fin.last n)]
    · have htlt : t.val < n + 1 := by omega
      let t' : Fin (n + 1) := ⟨t.val, htlt⟩
      have hlast : skipIdx t (Fin.last n) = Fin.last (n + 1) := by
        unfold skipIdx
        have hnot : ¬ (Fin.last n).val < t.val := by change ¬ n < t.val; omega
        simp only [hnot, ↓reduceIte]
        rfl
      have hcast : ∀ i : Fin n, skipIdx t i.castSucc = (skipIdx t' i).castSucc := fun i => by
        unfold skipIdx
        by_cases hi : i.val < t.val
        · have hi1 : i.castSucc.val < t.val := hi
          have hi2 : i.val < t'.val := hi
          simp only [hi1, hi2, ↓reduceIte]; rfl
        · have hi1 : ¬ i.castSucc.val < t.val := hi
          have hi2 : ¬ i.val < t'.val := hi
          simp only [hi1, hi2, ↓reduceIte]; rfl
      have hrec := ih t' (fun i : Fin (n + 1) => f i.castSucc)
      have hft : f t'.castSucc = f t := congrArg f (Fin.ext rfl)
      rw [hrec, hft, hlast, abSum_congr M (fun i : Fin n => congrArg f (hcast i).symm), M.add_assoc]

private theorem abSum_antisymm_zero (M : AbGroup) :
    ∀ {n : Nat} (G : Fin n → Fin n → M.Carrier),
      (∀ i, G i i = M.zero) →
      (∀ i j, G i j = M.neg (G j i)) →
      abSum M (fun i => abSum M (fun j => G i j)) = M.zero
  | 0, _, _, _ => rfl
  | n + 1, G, hdiag, hanti => by
    change M.add
        (abSum M (fun i : Fin n => M.add (abSum M (fun j : Fin n => G i.castSucc j.castSucc))
          (G i.castSucc (Fin.last n))))
        (M.add (abSum M (fun j : Fin n => G (Fin.last n) j.castSucc)) (G (Fin.last n) (Fin.last n))) = M.zero
    rw [abSum_add, abSum_antisymm_zero M (fun i j => G i.castSucc j.castSucc)
        (fun i => hdiag i.castSucc) (fun i j => hanti i.castSucc j.castSucc),
      M.zero_add, hdiag (Fin.last n), M.add_zero]
    rw [← abSum_add, abSum_congr M (fun i : Fin n => by rw [hanti i.castSucc (Fin.last n), M.add_left_neg])]
    exact abSum_zero M n

/-! ## 2. Support Equivalence (`supportedOnBool ↔ SupportedOn`) -/

private theorem memSimplexAux_iff {r p : Nat} (σ : Simplex r p) (j : Fin (r + 1)) :
    ∀ m, m ≤ p + 1 →
      (memSimplexAux σ j m = true ↔ ∃ k : Fin (p + 1), k.val < m ∧ σ.toFun k = j)
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun ⟨_, hk, _⟩ => False.elim (Nat.not_lt_zero _ hk)⟩
  | m + 1, hm => by
    have hmlt : m < p + 1 := hm
    unfold memSimplexAux
    simp only [hmlt, ↓reduceDIte]
    by_cases heq : σ.toFun ⟨m, hmlt⟩ = j
    · have hbeq : (σ.toFun ⟨m, hmlt⟩ == j) = true := by rw [heq]; exact beq_self_eq_true j
      simp only [hbeq, ↓reduceIte]
      exact ⟨fun _ => ⟨⟨m, hmlt⟩, Nat.lt_succ_self m, heq⟩, fun _ => trivial⟩
    · have hbeq : (σ.toFun ⟨m, hmlt⟩ == j) = false := by
        cases h : (σ.toFun ⟨m, hmlt⟩ == j)
        · rfl
        · exact False.elim (heq (eq_of_beq h))
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [memSimplexAux_iff σ j m (Nat.le_of_succ_le hm)]
      constructor
      · rintro ⟨k, hk, hkj⟩
        exact ⟨k, Nat.lt_trans hk (Nat.lt_succ_self m), hkj⟩
      · rintro ⟨k, hk, hkj⟩
        have hklt : k.val < m := by
          have hne : k.val ≠ m := fun hkm => heq (by
            have hkeq : k = ⟨m, hmlt⟩ := Fin.ext hkm
            rw [← hkeq]; exact hkj)
          omega
        exact ⟨k, hklt, hkj⟩

private theorem memSimplex_iff {r p : Nat} (σ : Simplex r p) (j : Fin (r + 1)) :
    memSimplex σ j = true ↔ ∃ k : Fin (p + 1), σ.toFun k = j := by
  unfold memSimplex
  rw [memSimplexAux_iff σ j (p + 1) (Nat.le_refl _)]
  exact ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, k.isLt, h⟩⟩

private theorem supportedOnAux_iff {r p : Nat} (α : Fin (r + 1) → Int) (σ : Simplex r p) :
    ∀ m, m ≤ r + 1 →
      (supportedOnAux α σ m = true ↔
        ∀ j : Fin (r + 1), j.val < m → α j < 0 → ∃ k : Fin (p + 1), σ.toFun k = j)
  | 0, _ => ⟨fun _ _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ => rfl⟩
  | m + 1, hm => by
    have hmlt : m < r + 1 := hm
    unfold supportedOnAux
    simp only [hmlt, ↓reduceDIte, Bool.and_eq_true]
    rw [supportedOnAux_iff α σ m (Nat.le_of_succ_le hm)]
    constructor
    · rintro ⟨hm1, hrest⟩ j hj hneg
      by_cases hjm : j.val = m
      · have hjeq : j = ⟨m, hmlt⟩ := Fin.ext hjm
        subst hjeq
        simp only [hneg, ↓reduceIte] at hm1
        exact (memSimplex_iff σ ⟨m, hmlt⟩).1 hm1
      · exact hrest j (by omega) hneg
    · intro hall
      refine ⟨?_, fun j hj hneg => hall j (Nat.lt_trans hj (Nat.lt_succ_self m)) hneg⟩
      by_cases hneg : α ⟨m, hmlt⟩ < 0
      · simp only [hneg, ↓reduceIte]
        exact (memSimplex_iff σ ⟨m, hmlt⟩).2 (hall ⟨m, hmlt⟩ (Nat.lt_succ_self m) hneg)
      · simp only [hneg, ↓reduceIte]

private theorem supportedOnBool_iff {r p : Nat} (α : Fin (r + 1) → Int) (σ : Simplex r p) :
    supportedOnBool α σ = true ↔ SupportedOn α σ := by
  unfold supportedOnBool SupportedOn
  rw [supportedOnAux_iff α σ (r + 1) (Nat.le_refl _)]
  exact ⟨fun h j hneg => h j j.isLt hneg, fun h j _ hneg => h j hneg⟩

/-! ## 3. Simplicial Face Identity and `d^{p+1} ∘ d^p = 0` -/

private theorem simplex_ext {r p : Nat} {σ₁ σ₂ : Simplex r p}
    (h : ∀ i, σ₁.toFun i = σ₂.toFun i) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂
  have hf : _ = _ := funext h
  cases hf
  rfl

private theorem skipIdx_skipIdx {n : Nat} (a : Fin (n + 2)) (b : Fin (n + 1)) (h : b.val < a.val) :
    ∀ i : Fin n,
      skipIdx a (skipIdx b i) =
        skipIdx ⟨b.val, Nat.lt_trans b.isLt (Nat.lt_succ_self _)⟩
          (skipIdx ⟨a.val - 1, by omega⟩ i) := by
  intro i
  unfold skipIdx
  apply Fin.ext
  by_cases hib : i.val < b.val
  · have h1 : i.val < a.val := Nat.lt_trans hib h
    have h2 : i.val < a.val - 1 := by omega
    simp only [hib, h1, h2, ↓reduceIte]
  · by_cases hia : i.val + 1 < a.val
    · have h2 : i.val < a.val - 1 := by omega
      simp only [hib, hia, h2, ↓reduceIte]
    · have h2 : ¬ i.val < a.val - 1 := by omega
      have h3 : ¬ i.val + 1 < b.val := by omega
      simp only [hib, hia, h2, h3, ↓reduceIte]

private theorem face_face_lt {r p : Nat} (τ : Simplex r (p + 2))
    (a : Fin (p + 3)) (b : Fin (p + 2)) (h : b.val < a.val) :
    face (face τ a) b =
      face (face τ ⟨b.val, Nat.lt_trans b.isLt (Nat.lt_succ_self _)⟩) ⟨a.val - 1, by omega⟩ := by
  apply simplex_ext
  intro i
  change τ.toFun (skipIdx a (skipIdx b i)) =
    τ.toFun (skipIdx ⟨b.val, Nat.lt_trans b.isLt (Nat.lt_succ_self _)⟩ (skipIdx ⟨a.val - 1, by omega⟩ i))
  rw [skipIdx_skipIdx a b h i]

private theorem cech_congr {r p : Nat} {α : Fin (r + 1) → Int} {M : AbGroup}
    (c : CechCochain r α p M) {σ₁ σ₂ : Simplex r p} (h : σ₁ = σ₂)
    (h1 : supportedOnBool α σ₁ = true) (h2 : supportedOnBool α σ₂ = true) :
    c σ₁ h1 = c σ₂ h2 := by
  subst h; rfl

private theorem cechDiff_cechDiff (r p : Nat) (α : Fin (r + 1) → Int) (M : AbGroup)
    (c : CechCochain r α p M) :
    cechDiff (cechDiff c) = cechZero r α (p + 2) M := by
  funext τ hτ
  change abSum M (fun k : Fin (p + 3) =>
    if hk : supportedOnBool α (face τ k) = true then
      abSign M k.val (abSum M (fun l : Fin (p + 2) =>
        if hl : supportedOnBool α (face (face τ k) l) = true then
          abSign M l.val (c (face (face τ k) l) hl)
        else M.zero))
    else M.zero) = M.zero
  let G : Fin (p + 3) → Fin (p + 3) → M.Carrier := fun a b =>
    if hlt : b.val < a.val then
      if h1 : supportedOnBool α (face τ a) = true then
        if h2 : supportedOnBool α (face (face τ a) ⟨b.val, by omega⟩) = true then
          abSign M (a.val + b.val) (c (face (face τ a) ⟨b.val, by omega⟩) h2)
        else M.zero
      else M.zero
    else if hgt : a.val < b.val then
      if h1 : supportedOnBool α (face τ a) = true then
        if h2 : supportedOnBool α (face (face τ a) ⟨b.val - 1, by omega⟩) = true then
          abSign M (a.val + (b.val - 1)) (c (face (face τ a) ⟨b.val - 1, by omega⟩) h2)
        else M.zero
      else M.zero
    else M.zero
  have hG_diag : ∀ a, G a a = M.zero := fun a => by
    dsimp only [G]
    simp only [Nat.lt_irrefl, ↓reduceDIte]
  have hG_anti : ∀ a b, G a b = M.neg (G b a) := fun a b => by
    by_cases hlt : b.val < a.val
    · have hnot : ¬ a.val < b.val := Nat.not_lt_of_gt hlt
      dsimp only [G]
      simp only [hlt, hnot, ↓reduceDIte]
      have hff := face_face_lt τ a ⟨b.val, by omega⟩ hlt
      have hbeq : (⟨(⟨b.val, by omega⟩ : Fin (p + 2)).val, by omega⟩ : Fin (p + 3)) = b := Fin.ext rfl
      have hff' : face (face τ a) ⟨b.val, by omega⟩ = face (face τ b) ⟨a.val - 1, by omega⟩ := by
        rw [hbeq] at hff; exact hff
      have hsupp_imp : ∀ (k : Fin (p + 3)) (l : Fin (p + 2)),
          supportedOnBool α (face (face τ k) l) = true → supportedOnBool α (face τ k) = true := by
        intro k l hsup
        rw [supportedOnBool_iff] at hsup ⊢
        intro j hneg
        obtain ⟨i, hi⟩ := hsup j hneg
        exact ⟨skipIdx l i, hi⟩
      by_cases h2 : supportedOnBool α (face (face τ a) ⟨b.val, by omega⟩) = true
      · have h1a : supportedOnBool α (face τ a) = true := hsupp_imp a ⟨b.val, by omega⟩ h2
        have h2b : supportedOnBool α (face (face τ b) ⟨a.val - 1, by omega⟩) = true := hff' ▸ h2
        have h1b : supportedOnBool α (face τ b) = true := hsupp_imp b ⟨a.val - 1, by omega⟩ h2b
        simp only [h1a, h2, h1b, h2b, ↓reduceDIte]
        have hc : c (face (face τ a) ⟨b.val, by omega⟩) h2 =
            c (face (face τ b) ⟨a.val - 1, by omega⟩) h2b :=
          cech_congr c hff' h2 h2b
        rw [hc]
        have hpar : a.val + b.val = (b.val + (a.val - 1)) + 1 := by omega
        rw [hpar, abSign_succ]
      · have h2b : ¬ supportedOnBool α (face (face τ b) ⟨a.val - 1, by omega⟩) = true := by
          rw [← hff']; exact h2
        by_cases h1a : supportedOnBool α (face τ a) = true <;>
        by_cases h1b : supportedOnBool α (face τ b) = true <;>
        simp only [h1a, h1b, h2, h2b, ↓reduceDIte] <;>
        exact (ab_neg_zero M).symm
    · by_cases hgt : a.val < b.val
      · have hnot : ¬ b.val < a.val := Nat.not_lt_of_gt hgt
        dsimp only [G]
        simp only [hgt, hnot, ↓reduceDIte]
        have hff := face_face_lt τ b ⟨a.val, by omega⟩ hgt
        have haeq : (⟨(⟨a.val, by omega⟩ : Fin (p + 2)).val, by omega⟩ : Fin (p + 3)) = a := Fin.ext rfl
        have hff' : face (face τ b) ⟨a.val, by omega⟩ = face (face τ a) ⟨b.val - 1, by omega⟩ := by
          rw [haeq] at hff; exact hff
        have hsupp_imp : ∀ (k : Fin (p + 3)) (l : Fin (p + 2)),
            supportedOnBool α (face (face τ k) l) = true → supportedOnBool α (face τ k) = true := by
          intro k l hsup
          rw [supportedOnBool_iff] at hsup ⊢
          intro j hneg
          obtain ⟨i, hi⟩ := hsup j hneg
          exact ⟨skipIdx l i, hi⟩
        by_cases h2 : supportedOnBool α (face (face τ b) ⟨a.val, by omega⟩) = true
        · have h1b : supportedOnBool α (face τ b) = true := hsupp_imp b ⟨a.val, by omega⟩ h2
          have h2a : supportedOnBool α (face (face τ a) ⟨b.val - 1, by omega⟩) = true := hff' ▸ h2
          have h1a : supportedOnBool α (face τ a) = true := hsupp_imp a ⟨b.val - 1, by omega⟩ h2a
          simp only [h1a, h2a, h1b, h2, ↓reduceDIte]
          have hc : c (face (face τ b) ⟨a.val, by omega⟩) h2 =
              c (face (face τ a) ⟨b.val - 1, by omega⟩) h2a :=
            cech_congr c hff' h2 h2a
          rw [hc]
          have hpar : b.val + a.val = (a.val + (b.val - 1)) + 1 := by omega
          rw [hpar, abSign_succ, ab_neg_neg]
        · have h2a : ¬ supportedOnBool α (face (face τ a) ⟨b.val - 1, by omega⟩) = true := by
            rw [← hff']; exact h2
          by_cases h1a : supportedOnBool α (face τ a) = true <;>
          by_cases h1b : supportedOnBool α (face τ b) = true <;>
          simp only [h1a, h1b, h2, h2a, ↓reduceDIte] <;>
          exact (ab_neg_zero M).symm
      · have heq : a = b := Fin.ext (by omega)
        subst heq
        rw [hG_diag, ab_neg_zero]
  have hrow : ∀ k : Fin (p + 3),
      (if hk : supportedOnBool α (face τ k) = true then
        abSign M k.val (abSum M (fun l : Fin (p + 2) =>
          if hl : supportedOnBool α (face (face τ k) l) = true then
            abSign M l.val (c (face (face τ k) l) hl)
          else M.zero))
      else M.zero) = abSum M (fun b : Fin (p + 3) => G k b) := by
    intro k
    rw [abSum_split M k (fun b => G k b), hG_diag k, M.zero_add]
    by_cases hk : supportedOnBool α (face τ k) = true
    · rw [dif_pos hk, ← abSum_sign M k.val]
      apply abSum_congr M
      intro l
      let b := skipIdx k l
      change abSign M k.val (if hl : supportedOnBool α (face (face τ k) l) = true then
          abSign M l.val (c (face (face τ k) l) hl) else M.zero) = G k b
      dsimp only [G]
      by_cases hlk : l.val < k.val
      · have hb : b.val = l.val := by dsimp only [b]; unfold skipIdx; simp only [hlk, ↓reduceIte]
        have hlt : b.val < k.val := by omega
        rw [dif_pos hlt, dif_pos hk]
        have hbl : (⟨b.val, by omega⟩ : Fin (p + 2)) = l := Fin.ext hb
        by_cases hl : supportedOnBool α (face (face τ k) l) = true
        · have hl' : supportedOnBool α (face (face τ k) ⟨b.val, by omega⟩) = true := by
            rw [hbl]; exact hl
          rw [dif_pos hl, dif_pos hl', abSign_add]
          have hval : k.val + l.val = k.val + b.val := by omega
          rw [hval]
          exact congrArg (abSign M (k.val + b.val)) (cech_congr c (congrArg (face (face τ k)) hbl.symm) hl hl')
        · have hl' : ¬ supportedOnBool α (face (face τ k) ⟨b.val, by omega⟩) = true := by
            rw [hbl]; exact hl
          rw [dif_neg hl, dif_neg hl']
          exact abSign_zero M k.val
      · have hb : b.val = l.val + 1 := by dsimp only [b]; unfold skipIdx; simp only [hlk, ↓reduceIte]
        have hnot : ¬ b.val < k.val := by omega
        have hgt : k.val < b.val := by omega
        rw [dif_neg hnot, dif_pos hgt, dif_pos hk]
        have hbl : (⟨b.val - 1, by omega⟩ : Fin (p + 2)) = l := Fin.ext (show b.val - 1 = l.val by omega)
        by_cases hl : supportedOnBool α (face (face τ k) l) = true
        · have hl' : supportedOnBool α (face (face τ k) ⟨b.val - 1, by omega⟩) = true := by
            rw [hbl]; exact hl
          rw [dif_pos hl, dif_pos hl', abSign_add]
          have hval : k.val + l.val = k.val + (b.val - 1) := by omega
          rw [hval]
          exact congrArg (abSign M (k.val + (b.val - 1)))
            (cech_congr c (congrArg (face (face τ k)) hbl.symm) hl hl')
        · have hl' : ¬ supportedOnBool α (face (face τ k) ⟨b.val - 1, by omega⟩) = true := by
            rw [hbl]; exact hl
          rw [dif_neg hl, dif_neg hl']
          exact abSign_zero M k.val
    · rw [dif_neg hk]
      have hzero : abSum M (fun l : Fin (p + 2) => G k (skipIdx k l)) =
          abSum M (fun _ : Fin (p + 2) => M.zero) :=
        abSum_congr M (fun l => by
          dsimp only [G]
          by_cases h1 : (skipIdx k l).val < k.val
          · rw [dif_pos h1, dif_neg hk]
          · by_cases h2 : k.val < (skipIdx k l).val
            · rw [dif_neg h1, dif_pos h2, dif_neg hk]
            · rw [dif_neg h1, dif_neg h2])
      rw [hzero, abSum_zero]
  rw [abSum_congr M hrow]
  exact abSum_antisymm_zero M G hG_diag hG_anti

/-! ## 4. Vertex Insertion and Cone Contracting Homotopy -/

/-- Count how many indices `i < m` have `σ.toFun i < v`. -/
private def countLtAux {r p : Nat} (σ : Simplex r p) (v : Fin (r + 1)) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    if h : m < p + 1 then
      countLtAux σ v m + (if σ.toFun ⟨m, h⟩ < v then 1 else 0)
    else countLtAux σ v m

private theorem countLtAux_le {r p : Nat} (σ : Simplex r p) (v : Fin (r + 1)) :
    ∀ m, countLtAux σ v m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    unfold countLtAux
    have ih := countLtAux_le σ v m
    split
    · split <;> omega
    · omega

private def insertPos {r p : Nat} (σ : Simplex r p) (v : Fin (r + 1)) : Fin (p + 2) :=
  ⟨countLtAux σ v (p + 1), Nat.lt_succ_of_le (countLtAux_le σ v (p + 1))⟩

private theorem countLtAux_spec {r p : Nat} (σ : Simplex r p) (v : Fin (r + 1)) :
    ∀ m, m ≤ p + 1 →
      (∀ i : Fin (p + 1), i.val < countLtAux σ v m → σ.toFun i < v) ∧
      (∀ i : Fin (p + 1), countLtAux σ v m ≤ i.val → i.val < m → v ≤ σ.toFun i)
  | 0, _ => ⟨fun _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | m + 1, hm => by
    have hmlt : m < p + 1 := hm
    obtain ⟨ih1, ih2⟩ := countLtAux_spec σ v m (Nat.le_of_succ_le hm)
    unfold countLtAux
    simp only [hmlt, ↓reduceDIte]
    by_cases hmv : σ.toFun ⟨m, hmlt⟩ < v
    · simp only [hmv, ↓reduceIte]
      have hfull : countLtAux σ v m = m := by
        have hle := countLtAux_le σ v m
        by_cases hlt : countLtAux σ v m < m
        · have hge := ih2 ⟨countLtAux σ v m, Nat.lt_trans hlt hmlt⟩ (Nat.le_refl _) hlt
          have hlt2 := σ.strictMono ⟨countLtAux σ v m, Nat.lt_trans hlt hmlt⟩ ⟨m, hmlt⟩ hlt
          exact False.elim (Nat.not_lt_of_ge hge (Nat.lt_trans hlt2 hmv))
        · omega
      constructor
      · intro i hi
        by_cases him : i.val < m
        · rw [← hfull] at him
          exact ih1 i him
        · have hi' : i.val < m + 1 := by rw [← hfull]; exact hi
          have hieq : i = ⟨m, hmlt⟩ := Fin.ext (show i.val = m by omega)
          rw [hieq]; exact hmv
      · intro i hi1 hi2
        omega
    · simp only [hmv, ↓reduceIte, Nat.add_zero]
      constructor
      · exact ih1
      · intro i hi1 hi2
        by_cases him : i.val < m
        · exact ih2 i hi1 him
        · have hieq : i = ⟨m, hmlt⟩ := Fin.ext (show i.val = m by omega)
          rw [hieq]; exact Nat.le_of_not_lt hmv

private theorem insertPos_lt {r p : Nat} (σ : Simplex r p) (v : Fin (r + 1))
    (i : Fin (p + 1)) (h : i.val < (insertPos σ v).val) : σ.toFun i < v :=
  (countLtAux_spec σ v (p + 1) (Nat.le_refl _)).1 i h

private theorem insertPos_ge {r p : Nat} (σ : Simplex r p) (v : Fin (r + 1))
    (i : Fin (p + 1)) (h : (insertPos σ v).val ≤ i.val) : v ≤ σ.toFun i :=
  (countLtAux_spec σ v (p + 1) (Nat.le_refl _)).2 i h i.isLt

private theorem insertPos_gt {r p : Nat} (σ : Simplex r p) (v : Fin (r + 1))
    (hv : memSimplex σ v = false) (i : Fin (p + 1)) (h : (insertPos σ v).val ≤ i.val) :
    v < σ.toFun i := by
  have hge := insertPos_ge σ v i h
  have hne : σ.toFun i ≠ v := fun heq => by
    have hm : memSimplex σ v = true := (memSimplex_iff σ v).2 ⟨i, heq⟩
    rw [hv] at hm; exact Bool.noConfusion hm
  have hnev : v.val ≠ (σ.toFun i).val := fun h' => hne (Fin.ext h'.symm)
  change v.val < (σ.toFun i).val
  have hgev : v.val ≤ (σ.toFun i).val := hge
  omega

private theorem insertPos_unique {r p : Nat} (σ : Simplex r p) (v : Fin (r + 1))
    (t : Fin (p + 2))
    (h1 : ∀ i : Fin (p + 1), i.val < t.val → σ.toFun i < v)
    (h2 : ∀ i : Fin (p + 1), t.val ≤ i.val → v ≤ σ.toFun i) :
    insertPos σ v = t := by
  apply Fin.ext
  by_cases hlt : (insertPos σ v).val < t.val
  · have hi : (insertPos σ v).val < p + 1 := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ t.isLt)
    have ha := h1 ⟨(insertPos σ v).val, hi⟩ hlt
    have hb := insertPos_ge σ v ⟨(insertPos σ v).val, hi⟩ (Nat.le_refl _)
    exact False.elim (Nat.not_lt_of_ge hb ha)
  · by_cases hgt : t.val < (insertPos σ v).val
    · have hi : t.val < p + 1 := Nat.lt_of_lt_of_le hgt (Nat.le_of_lt_succ (insertPos σ v).isLt)
      have ha := insertPos_lt σ v ⟨t.val, hi⟩ hgt
      have hb := h2 ⟨t.val, hi⟩ (Nat.le_refl _)
      exact False.elim (Nat.not_lt_of_ge hb ha)
    · omega

/-- Insert vertex `v ∉ im(σ)` into `σ : Simplex r p` at its sorted position `insertPos σ v`. -/
private def insertVertex {r p : Nat} (σ : Simplex r p) (v : Fin (r + 1))
    (hv : memSimplex σ v = false) : Simplex r (p + 1) where
  toFun i :=
    if h1 : i.val < (insertPos σ v).val then
      σ.toFun ⟨i.val, Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ (insertPos σ v).isLt)⟩
    else if h2 : i.val = (insertPos σ v).val then
      v
    else
      σ.toFun ⟨i.val - 1, by omega⟩
  strictMono i j hij := by
    by_cases hi1 : i.val < (insertPos σ v).val
    · by_cases hj1 : j.val < (insertPos σ v).val
      · simp only [hi1, hj1, ↓reduceDIte]
        exact σ.strictMono _ _ hij
      · by_cases hj2 : j.val = (insertPos σ v).val
        · simp only [hi1, hj2, Nat.lt_irrefl, ↓reduceDIte]
          exact insertPos_lt σ v ⟨i.val, Nat.lt_of_lt_of_le hi1 (Nat.le_of_lt_succ (insertPos σ v).isLt)⟩ hi1
        · simp only [hi1, hj1, hj2, ↓reduceDIte]
          exact σ.strictMono _ _ (by change i.val < j.val - 1; omega)
    · by_cases hi2 : i.val = (insertPos σ v).val
      · have hj1 : ¬ j.val < (insertPos σ v).val := by omega
        have hj2 : j.val ≠ (insertPos σ v).val := by omega
        simp only [hi2, hj1, hj2, Nat.lt_irrefl, ↓reduceDIte]
        exact insertPos_gt σ v hv ⟨j.val - 1, by omega⟩ (show (insertPos σ v).val ≤ j.val - 1 by omega)
      · have hj1 : ¬ j.val < (insertPos σ v).val := by omega
        have hj2 : j.val ≠ (insertPos σ v).val := by omega
        simp only [hi1, hi2, hj1, hj2, ↓reduceDIte]
        exact σ.strictMono _ _ (by change i.val - 1 < j.val - 1; omega)

private theorem face_insertVertex_self {r p : Nat} (σ : Simplex r p) (v : Fin (r + 1))
    (hv : memSimplex σ v = false) :
    face (insertVertex σ v hv) (insertPos σ v) = σ := by
  apply simplex_ext
  intro i
  change (insertVertex σ v hv).toFun (skipIdx (insertPos σ v) i) = σ.toFun i
  unfold insertVertex skipIdx
  by_cases hi : i.val < (insertPos σ v).val
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
  · have h1 : ¬ i.val + 1 < (insertPos σ v).val := by omega
    have h2 : i.val + 1 ≠ (insertPos σ v).val := by omega
    simp only [hi, h1, h2, ↓reduceIte, ↓reduceDIte]
    exact congrArg σ.toFun (Fin.ext (show i.val + 1 - 1 = i.val by omega))

private theorem memSimplex_face_of_eq {r p : Nat} (σ : Simplex r (p + 1))
    (t : Fin (p + 2)) (v : Fin (r + 1)) (ht : σ.toFun t = v) :
    memSimplex (face σ t) v = false := by
  cases hm : memSimplex (face σ t) v
  · rfl
  · obtain ⟨i, hi⟩ := (memSimplex_iff (face σ t) v).1 hm
    change σ.toFun (skipIdx t i) = v at hi
    rw [← ht] at hi
    have hne : skipIdx t i ≠ t := by
      unfold skipIdx
      intro heq
      by_cases h : i.val < t.val
      · simp only [h, ↓reduceIte] at heq
        have hv : i.val = t.val := congrArg Fin.val heq
        omega
      · simp only [h, ↓reduceIte] at heq
        have hv : i.val + 1 = t.val := congrArg Fin.val heq
        omega
    by_cases hlt : skipIdx t i < t
    · exact False.elim (Nat.lt_irrefl _ (hi ▸ σ.strictMono _ _ hlt))
    · have hgt : t < skipIdx t i := by
        have hnev : (skipIdx t i).val ≠ t.val := fun hv => hne (Fin.ext hv)
        change t.val < (skipIdx t i).val
        have hge : t.val ≤ (skipIdx t i).val := Nat.le_of_not_lt hlt
        omega
      exact False.elim (Nat.lt_irrefl _ (hi ▸ σ.strictMono _ _ hgt))

private theorem insertPos_face_of_eq {r p : Nat} (σ : Simplex r (p + 1))
    (t : Fin (p + 2)) (v : Fin (r + 1)) (ht : σ.toFun t = v) :
    insertPos (face σ t) v = t := by
  apply insertPos_unique
  · intro i hi
    rw [← ht]
    apply σ.strictMono
    unfold skipIdx
    simp only [hi, ↓reduceIte]
    exact hi
  · intro i hi
    rw [← ht]
    apply Nat.le_of_lt
    apply σ.strictMono
    unfold skipIdx
    have hnot : ¬ i.val < t.val := Nat.not_lt_of_ge hi
    simp only [hnot, ↓reduceIte]
    change t.val < i.val + 1
    omega

private theorem insertVertex_face_of_eq {r p : Nat} (σ : Simplex r (p + 1))
    (t : Fin (p + 2)) (v : Fin (r + 1)) (ht : σ.toFun t = v)
    (hm : memSimplex (face σ t) v = false) :
    insertVertex (face σ t) v hm = σ := by
  have hpos := insertPos_face_of_eq σ t v ht
  apply simplex_ext
  intro i
  dsimp only [insertVertex]
  have hposv : (insertPos (face σ t) v).val = t.val := congrArg Fin.val hpos
  by_cases h1 : i.val < t.val
  · have h1' : i.val < (insertPos (face σ t) v).val := by omega
    rw [dif_pos h1']
    dsimp only [face, skipIdx]
    simp only [h1, ↓reduceIte]
  · have h1' : ¬ i.val < (insertPos (face σ t) v).val := by omega
    by_cases h2 : i.val = t.val
    · have h2' : i.val = (insertPos (face σ t) v).val := by omega
      rw [dif_neg h1', dif_pos h2']
      have hieq : i = t := Fin.ext h2
      rw [hieq, ht]
    · have h2' : i.val ≠ (insertPos (face σ t) v).val := by omega
      rw [dif_neg h1', dif_neg h2']
      dsimp only [face, skipIdx]
      have hnot : ¬ i.val - 1 < t.val := by omega
      simp only [hnot, ↓reduceIte]
      exact congrArg σ.toFun (Fin.ext (show i.val - 1 + 1 = i.val by omega))

private theorem memSimplex_face_false {r p : Nat} (σ : Simplex r (p + 1)) (v : Fin (r + 1))
    (hv : memSimplex σ v = false) (k : Fin (p + 2)) :
    memSimplex (face σ k) v = false := by
  cases hm : memSimplex (face σ k) v
  · rfl
  · obtain ⟨i, hi⟩ := (memSimplex_iff (face σ k) v).1 hm
    have hm2 : memSimplex σ v = true := (memSimplex_iff σ v).2 ⟨skipIdx k i, hi⟩
    rw [hv] at hm2; exact Bool.noConfusion hm2

private theorem insertPos_face_lt {r p : Nat} (σ : Simplex r (p + 1)) (v : Fin (r + 1))
    (k : Fin (p + 2)) (hk : k.val < (insertPos σ v).val) :
    (insertPos (face σ k) v).val = (insertPos σ v).val - 1 := by
  have hpos := insertPos_unique (face σ k) v ⟨(insertPos σ v).val - 1, by omega⟩
    (fun i hi => by
      change σ.toFun (skipIdx k i) < v
      apply insertPos_lt σ v
      unfold skipIdx
      have hi' : i.val < (insertPos σ v).val - 1 := hi
      by_cases hik : i.val < k.val
      · simp only [hik, ↓reduceIte]; exact Nat.lt_trans hik hk
      · simp only [hik, ↓reduceIte]; change i.val + 1 < (insertPos σ v).val; omega)
    (fun i hi => by
      have hi' : (insertPos σ v).val - 1 ≤ i.val := hi
      change v ≤ σ.toFun (skipIdx k i)
      apply insertPos_ge σ v
      unfold skipIdx
      have hnot : ¬ i.val < k.val := by omega
      simp only [hnot, ↓reduceIte]
      change (insertPos σ v).val ≤ i.val + 1; omega)
  exact congrArg Fin.val hpos

private theorem insertPos_face_ge {r p : Nat} (σ : Simplex r (p + 1)) (v : Fin (r + 1))
    (k : Fin (p + 2)) (hk : (insertPos σ v).val ≤ k.val) :
    (insertPos (face σ k) v).val = (insertPos σ v).val := by
  have hpos := insertPos_unique (face σ k) v ⟨(insertPos σ v).val, by omega⟩
    (fun i hi => by
      change σ.toFun (skipIdx k i) < v
      apply insertPos_lt σ v
      unfold skipIdx
      have hik : i.val < k.val := Nat.lt_of_lt_of_le hi hk
      simp only [hik, ↓reduceIte]; exact hi)
    (fun i hi => by
      change v ≤ σ.toFun (skipIdx k i)
      apply insertPos_ge σ v
      unfold skipIdx
      by_cases hik : i.val < k.val
      · simp only [hik, ↓reduceIte]; exact hi
      · simp only [hik, ↓reduceIte]; omega)
  exact congrArg Fin.val hpos

private theorem face_insertVertex_ne {r p : Nat} (σ : Simplex r (p + 1)) (v : Fin (r + 1))
    (hv : memSimplex σ v = false) (k : Fin (p + 2)) :
    face (insertVertex σ v hv) (skipIdx (insertPos σ v) k) =
      insertVertex (face σ k) v (memSimplex_face_false σ v hv k) := by
  apply simplex_ext
  intro i
  dsimp only [face, insertVertex]
  let idx := skipIdx (skipIdx (insertPos σ v) k) i
  change (if h1 : idx.val < (insertPos σ v).val then σ.toFun ⟨idx.val, _⟩
    else if h2 : idx.val = (insertPos σ v).val then v
    else σ.toFun ⟨idx.val - 1, _⟩) =
    (if h1 : i.val < (insertPos (face σ k) v).val then σ.toFun (skipIdx k ⟨i.val, _⟩)
    else if h2 : i.val = (insertPos (face σ k) v).val then v
    else σ.toFun (skipIdx k ⟨i.val - 1, _⟩))
  by_cases hk : k.val < (insertPos σ v).val
  · have hpos := insertPos_face_lt σ v k hk
    by_cases hik : i.val < k.val
    · have hidx : idx.val = i.val := by
        dsimp only [idx]; unfold skipIdx; simp only [hk, hik, ↓reduceIte]
      have h1 : idx.val < (insertPos σ v).val := by omega
      have h2 : i.val < (insertPos (face σ k) v).val := by omega
      rw [dif_pos h1, dif_pos h2]
      apply congrArg σ.toFun
      unfold skipIdx; simp only [hik, ↓reduceIte]
      exact Fin.ext hidx
    · have hidx : idx.val = i.val + 1 := by
        dsimp only [idx]; unfold skipIdx; simp only [hk, hik, ↓reduceIte]
      by_cases hi1 : i.val < (insertPos σ v).val - 1
      · have h1 : idx.val < (insertPos σ v).val := by omega
        have hi1' : i.val < (insertPos (face σ k) v).val := by omega
        rw [dif_pos h1, dif_pos hi1']
        apply congrArg σ.toFun
        unfold skipIdx; simp only [hik, ↓reduceIte]
        exact Fin.ext hidx
      · have hi1' : ¬ i.val < (insertPos (face σ k) v).val := by omega
        by_cases hi2 : i.val = (insertPos σ v).val - 1
        · have h1 : ¬ idx.val < (insertPos σ v).val := by omega
          have h2 : idx.val = (insertPos σ v).val := by omega
          have hi2' : i.val = (insertPos (face σ k) v).val := by omega
          rw [dif_neg h1, dif_pos h2, dif_neg hi1', dif_pos hi2']
        · have h1 : ¬ idx.val < (insertPos σ v).val := by omega
          have h2 : idx.val ≠ (insertPos σ v).val := by omega
          have hi2' : i.val ≠ (insertPos (face σ k) v).val := by omega
          have h3 : ¬ i.val - 1 < k.val := by omega
          rw [dif_neg h1, dif_neg h2, dif_neg hi1', dif_neg hi2']
          apply congrArg σ.toFun
          unfold skipIdx; simp only [h3, ↓reduceIte]
          exact Fin.ext (show idx.val - 1 = i.val - 1 + 1 by omega)
  · have hge : (insertPos σ v).val ≤ k.val := Nat.le_of_not_lt hk
    have hpos := insertPos_face_ge σ v k hge
    by_cases hi1 : i.val < (insertPos σ v).val
    · have hik : i.val < k.val + 1 := by omega
      have hidx : idx.val = i.val := by
        dsimp only [idx]; unfold skipIdx; simp only [hk, hik, ↓reduceIte]
      have h1 : idx.val < (insertPos σ v).val := by omega
      have hi1' : i.val < (insertPos (face σ k) v).val := by omega
      have hik0 : i.val < k.val := Nat.lt_of_lt_of_le hi1 hge
      rw [dif_pos h1, dif_pos hi1']
      apply congrArg σ.toFun
      unfold skipIdx; simp only [hik0, ↓reduceIte]
      exact Fin.ext hidx
    · have hi1' : ¬ i.val < (insertPos (face σ k) v).val := by omega
      by_cases hi2 : i.val = (insertPos σ v).val
      · have hik : i.val < k.val + 1 := by omega
        have hidx : idx.val = i.val := by
          dsimp only [idx]; unfold skipIdx; simp only [hk, hik, ↓reduceIte]
        have h1 : ¬ idx.val < (insertPos σ v).val := by omega
        have h2 : idx.val = (insertPos σ v).val := by omega
        have hi2' : i.val = (insertPos (face σ k) v).val := by omega
        rw [dif_neg h1, dif_pos h2, dif_neg hi1', dif_pos hi2']
      · have hi2' : i.val ≠ (insertPos (face σ k) v).val := by omega
        by_cases hik : i.val < k.val + 1
        · have hidx : idx.val = i.val := by
            dsimp only [idx]; unfold skipIdx; simp only [hk, hik, ↓reduceIte]
          have h1 : ¬ idx.val < (insertPos σ v).val := by omega
          have h2 : idx.val ≠ (insertPos σ v).val := by omega
          have hik0 : i.val - 1 < k.val := by omega
          rw [dif_neg h1, dif_neg h2, dif_neg hi1', dif_neg hi2']
          apply congrArg σ.toFun
          unfold skipIdx; simp only [hik0, ↓reduceIte]
          exact Fin.ext (show idx.val - 1 = i.val - 1 by omega)
        · have hidx : idx.val = i.val + 1 := by
            dsimp only [idx]; unfold skipIdx; simp only [hk, hik, ↓reduceIte]
          have h1 : ¬ idx.val < (insertPos σ v).val := by omega
          have h2 : idx.val ≠ (insertPos σ v).val := by omega
          have hik0 : ¬ i.val - 1 < k.val := by omega
          rw [dif_neg h1, dif_neg h2, dif_neg hi1', dif_neg hi2']
          apply congrArg σ.toFun
          unfold skipIdx; simp only [hik0, ↓reduceIte]
          exact Fin.ext (show idx.val - 1 = i.val - 1 + 1 by omega)

private theorem supportedOn_insertVertex {r p : Nat} {α : Fin (r + 1) → Int}
    (σ : Simplex r p) (v : Fin (r + 1)) (hv : memSimplex σ v = false)
    (hσ : supportedOnBool α σ = true) :
    supportedOnBool α (insertVertex σ v hv) = true := by
  rw [supportedOnBool_iff] at hσ ⊢
  intro j hneg
  obtain ⟨i, hi⟩ := hσ j hneg
  refine ⟨skipIdx (insertPos σ v) i, ?_⟩
  have hface := congrArg (fun s => s.toFun i) (face_insertVertex_self σ v hv)
  exact hface.trans hi

private theorem supportedOn_of_insertVertex {r p : Nat} {α : Fin (r + 1) → Int}
    (σ : Simplex r p) (v : Fin (r + 1)) (hαv : 0 ≤ α v) (hv : memSimplex σ v = false)
    (hins : supportedOnBool α (insertVertex σ v hv) = true) :
    supportedOnBool α σ = true := by
  rw [supportedOnBool_iff] at hins ⊢
  intro j hneg
  obtain ⟨i, hi⟩ := hins j hneg
  have hne : i ≠ insertPos σ v := by
    intro heq
    subst heq
    unfold insertVertex at hi
    simp only [Nat.lt_irrefl, ↓reduceDIte] at hi
    rw [hi] at hαv
    omega
  by_cases hlt : i.val < (insertPos σ v).val
  · unfold insertVertex at hi
    simp only [hlt, ↓reduceDIte] at hi
    exact ⟨_, hi⟩
  · have hne2 : i.val ≠ (insertPos σ v).val := fun h => hne (Fin.ext h)
    unfold insertVertex at hi
    simp only [hlt, hne2, ↓reduceDIte] at hi
    exact ⟨_, hi⟩

private theorem supportedOn_face_of_nonneg {r p : Nat} {α : Fin (r + 1) → Int}
    (σ : Simplex r (p + 1)) (t : Fin (p + 2)) (hαv : 0 ≤ α (σ.toFun t))
    (hσ : supportedOnBool α σ = true) :
    supportedOnBool α (face σ t) = true := by
  have hm := memSimplex_face_of_eq σ t (σ.toFun t) rfl
  apply supportedOn_of_insertVertex (face σ t) (σ.toFun t) hαv hm
  rw [insertVertex_face_of_eq σ t (σ.toFun t) rfl hm]
  exact hσ

/-- Cone contracting homotopy `h_v : C^{p+1}_α(M) → C^p_α(M)` with apex `v` (`α v ≥ 0`). -/
private def coneHomotopy {r : Nat} {α : Fin (r + 1) → Int} {p : Nat} {M : AbGroup}
    (v : Fin (r + 1)) (c : CechCochain r α (p + 1) M) : CechCochain r α p M :=
  fun σ hσ =>
    if hv : memSimplex σ v = false then
      abSign M (insertPos σ v).val (c (insertVertex σ v hv) (supportedOn_insertVertex σ v hv hσ))
    else M.zero

private theorem coneHomotopy_spec {r : Nat} {α : Fin (r + 1) → Int} {p : Nat} {M : AbGroup}
    (v : Fin (r + 1)) (hαv : 0 ≤ α v) (c : CechCochain r α (p + 1) M)
    (σ : Simplex r (p + 1)) (hσ : supportedOnBool α σ = true) :
    M.add (cechDiff (coneHomotopy v c) σ hσ) (coneHomotopy v (cechDiff c) σ hσ) = c σ hσ := by
  by_cases hv : memSimplex σ v = false
  · -- Case B: `v ∉ im(σ)`
    unfold coneHomotopy
    simp only [hv, ↓reduceDIte]
    unfold cechDiff
    let τ := insertVertex σ v hv
    let t := insertPos σ v
    have hτ : supportedOnBool α τ = true := supportedOn_insertVertex σ v hv hσ
    change M.add
        (abSum M (fun k : Fin (p + 2) =>
          if hk : supportedOnBool α (face σ k) = true then
            abSign M k.val (if hfk : memSimplex (face σ k) v = false then
              abSign M (insertPos (face σ k) v).val
                (c (insertVertex (face σ k) v hfk) (supportedOn_insertVertex (face σ k) v hfk hk))
            else M.zero)
          else M.zero))
        (abSign M t.val (abSum M (fun m : Fin (p + 3) =>
          if hm : supportedOnBool α (face τ m) = true then
            abSign M m.val (c (face τ m) hm)
          else M.zero))) = c σ hσ
    rw [abSum_split M t]
    have hface_t : face τ t = σ := face_insertVertex_self σ v hv
    have hm_t : supportedOnBool α (face τ t) = true := hface_t ▸ hσ
    simp only [hm_t, ↓reduceDIte]
    have hdiag : abSign M t.val (abSign M t.val (c (face τ t) hm_t)) = c σ hσ := by
      rw [abSign_twice]
      exact cech_congr c hface_t hm_t hσ
    rw [M.add_comm (abSign M t.val (c (face τ t) hm_t))]
    have hsign_dist : abSign M t.val (M.add
        (abSum M (fun k : Fin (p + 2) =>
          if hm : supportedOnBool α (face τ (skipIdx t k)) = true then
            abSign M (skipIdx t k).val (c (face τ (skipIdx t k)) hm)
          else M.zero))
        (abSign M t.val (c (face τ t) hm_t))) =
      M.add
        (abSum M (fun k : Fin (p + 2) =>
          abSign M t.val (if hm : supportedOnBool α (face τ (skipIdx t k)) = true then
            abSign M (skipIdx t k).val (c (face τ (skipIdx t k)) hm)
          else M.zero)))
        (c σ hσ) := by
      rw [← hdiag, abSum_sign M t.val]
      unfold abSign
      split
      · rfl
      · exact ab_neg_add M _ _
    rw [hsign_dist, ← M.add_assoc]
    have hcancel : M.add
        (abSum M (fun k : Fin (p + 2) =>
          if hk : supportedOnBool α (face σ k) = true then
            abSign M k.val (if hfk : memSimplex (face σ k) v = false then
              abSign M (insertPos (face σ k) v).val
                (c (insertVertex (face σ k) v hfk) (supportedOn_insertVertex (face σ k) v hfk hk))
            else M.zero)
          else M.zero))
        (abSum M (fun k : Fin (p + 2) =>
          abSign M t.val (if hm : supportedOnBool α (face τ (skipIdx t k)) = true then
            abSign M (skipIdx t k).val (c (face τ (skipIdx t k)) hm)
          else M.zero))) = M.zero := by
      rw [← abSum_add]
      rw [abSum_congr M (fun k : Fin (p + 2) => by
        have hfk : memSimplex (face σ k) v = false := memSimplex_face_false σ v hv k
        have hfeq : face τ (skipIdx t k) = insertVertex (face σ k) v hfk :=
          face_insertVertex_ne σ v hv k
        by_cases hk : supportedOnBool α (face σ k) = true
        · have hm : supportedOnBool α (face τ (skipIdx t k)) = true := by
            rw [hfeq]; exact supportedOn_insertVertex (face σ k) v hfk hk
          simp only [hk, hfk, hm, ↓reduceDIte]
          rw [abSign_add, abSign_add]
          have hc : c (face τ (skipIdx t k)) hm =
              c (insertVertex (face σ k) v hfk) (supportedOn_insertVertex (face σ k) v hfk hk) :=
            cech_congr c hfeq hm _
          rw [hc]
          by_cases hlt : k.val < t.val
          · have hpos := insertPos_face_lt σ v k hlt
            have hsk : (skipIdx t k).val = k.val := by unfold skipIdx; simp only [hlt, ↓reduceIte]
            rw [hpos, hsk]
            have hpar : t.val + k.val = (k.val + (t.val - 1)) + 1 := by omega
            rw [hpar, abSign_succ, ab_add_right_neg]
          · have hge : t.val ≤ k.val := Nat.le_of_not_lt hlt
            have hpos := insertPos_face_ge σ v k hge
            have hsk : (skipIdx t k).val = k.val + 1 := by unfold skipIdx; simp only [hlt, ↓reduceIte]
            rw [hpos, hsk]
            have hpar : t.val + (k.val + 1) = (k.val + t.val) + 1 := by omega
            rw [hpar, abSign_succ, ab_add_right_neg]
        · have hm : ¬ supportedOnBool α (face τ (skipIdx t k)) = true := by
            intro hm'
            rw [hfeq] at hm'
            exact hk (supportedOn_of_insertVertex (face σ k) v hαv hfk hm')
          rw [dif_neg hk, dif_neg hm, abSign_zero, M.zero_add])]
      exact abSum_zero M (p + 2)
    rw [hcancel, M.zero_add]
  · -- Case A: `v ∈ im(σ)`
    have hmem : memSimplex σ v = true := by
      cases hm : memSimplex σ v
      · exact False.elim (hv hm)
      · rfl
    obtain ⟨t, ht⟩ := (memSimplex_iff σ v).1 hmem
    have h2 : coneHomotopy v (cechDiff c) σ hσ = M.zero := by
      unfold coneHomotopy; rw [dif_neg hv]
    rw [h2, M.add_zero]
    unfold cechDiff
    rw [abSum_single M t]
    · have hst : supportedOnBool α (face σ t) = true :=
        supportedOn_face_of_nonneg σ t (ht ▸ hαv) hσ
      have hmt : memSimplex (face σ t) v = false := memSimplex_face_of_eq σ t v ht
      have hpt : insertPos (face σ t) v = t := insertPos_face_of_eq σ t v ht
      have hins : insertVertex (face σ t) v hmt = σ := insertVertex_face_of_eq σ t v ht hmt
      simp only [hst, ↓reduceDIte]
      unfold coneHomotopy
      simp only [hmt, ↓reduceDIte]
      rw [hpt, abSign_twice]
      exact cech_congr c hins _ hσ
    · intro k hkt
      by_cases hk : supportedOnBool α (face σ k) = true
      · simp only [hk, ↓reduceDIte]
        have hmemk : memSimplex (face σ k) v = true := by
          rw [memSimplex_iff]
          by_cases htk : t.val < k.val
          · refine ⟨⟨t.val, by omega⟩, ?_⟩
            change σ.toFun (skipIdx k ⟨t.val, by omega⟩) = v
            unfold skipIdx
            simp only [htk, ↓reduceIte]
            exact ht
          · have hkt2 : k.val < t.val := by
              have hne : t.val ≠ k.val := fun h => hkt (Fin.ext h.symm)
              omega
            refine ⟨⟨t.val - 1, by omega⟩, ?_⟩
            change σ.toFun (skipIdx k ⟨t.val - 1, by omega⟩) = v
            unfold skipIdx
            have hnot : ¬ t.val - 1 < k.val := by omega
            simp only [hnot, ↓reduceIte]
            have heq : (⟨t.val - 1 + 1, by omega⟩ : Fin (p + 2)) = t := Fin.ext (show t.val - 1 + 1 = t.val by omega)
            rw [heq]; exact ht
        unfold coneHomotopy
        have hnf : ¬ memSimplex (face σ k) v = false := by rw [hmemk]; exact Bool.noConfusion
        rw [dif_neg hnf]
        exact abSign_zero M k.val
      · rw [dif_neg hk]

/-! ## 5. Multi-Degree Sign Existence (`finSum α = 0`) -/

private theorem finSum_neg_of_all_neg :
    ∀ {n : Nat} (f : Fin (n + 1) → Int), (∀ i, f i < 0) → finSum f < 0
  | 0, f, hall => by
    change 0 + f (Fin.last 0) < 0
    have h := hall (Fin.last 0)
    omega
  | n + 1, f, hall => by
    change finSum (fun i : Fin (n + 1) => f i.castSucc) + f (Fin.last (n + 1)) < 0
    have h1 := finSum_neg_of_all_neg (fun i : Fin (n + 1) => f i.castSucc) (fun i => hall i.castSucc)
    have h2 := hall (Fin.last (n + 1))
    omega

private theorem finSum_nonpos_of_all_nonpos :
    ∀ {n : Nat} (f : Fin n → Int), (∀ i, f i ≤ 0) → finSum f ≤ 0
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, hall => by
    change finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) ≤ 0
    have h1 := finSum_nonpos_of_all_nonpos (fun i : Fin n => f i.castSucc) (fun i => hall i.castSucc)
    have h2 := hall (Fin.last n)
    omega

private theorem finSum_lt_zero_of_nonpos_and_neg :
    ∀ {n : Nat} (f : Fin n → Int), (∀ i, f i ≤ 0) → (∃ i, f i < 0) → finSum f < 0
  | 0, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, hall, ⟨i, hi⟩ => by
    change finSum (fun k : Fin n => f k.castSucc) + f (Fin.last n) < 0
    by_cases hil : i = Fin.last n
    · subst hil
      have h1 := finSum_nonpos_of_all_nonpos (fun k : Fin n => f k.castSucc) (fun k => hall k.castSucc)
      omega
    · have hilt : i.val < n := by
        have hne : i.val ≠ n := fun h => hil (Fin.ext h)
        omega
      have h1 := finSum_lt_zero_of_nonpos_and_neg (fun k : Fin n => f k.castSucc)
        (fun k => hall k.castSucc) ⟨⟨i.val, hilt⟩, by
          have heq : (⟨i.val, hilt⟩ : Fin n).castSucc = i := Fin.ext rfl
          rw [heq]; exact hi⟩
      have h2 := hall (Fin.last n)
      omega

private theorem finSum_gt_zero_of_nonneg_and_pos :
    ∀ {n : Nat} (f : Fin n → Int), (∀ i, 0 ≤ f i) → (∃ i, 0 < f i) → 0 < finSum f
  | 0, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, hall, ⟨i, hi⟩ => by
    change 0 < finSum (fun k : Fin n => f k.castSucc) + f (Fin.last n)
    have hnonneg : ∀ {m} (g : Fin m → Int), (∀ k, 0 ≤ g k) → 0 ≤ finSum g := by
      intro m
      induction m with
      | zero => intro _ _; exact Int.le_refl 0
      | succ m ihm =>
        intro g hg
        change 0 ≤ finSum (fun k : Fin m => g k.castSucc) + g (Fin.last m)
        have h1 := ihm (fun k : Fin m => g k.castSucc) (fun k => hg k.castSucc)
        have h2 := hg (Fin.last m)
        omega
    by_cases hil : i = Fin.last n
    · subst hil
      have h1 := hnonneg (fun k : Fin n => f k.castSucc) (fun k => hall k.castSucc)
      omega
    · have hilt : i.val < n := by
        have hne : i.val ≠ n := fun h => hil (Fin.ext h)
        omega
      have h1 := finSum_gt_zero_of_nonneg_and_pos (fun k : Fin n => f k.castSucc)
        (fun k => hall k.castSucc) ⟨⟨i.val, hilt⟩, by
          have heq : (⟨i.val, hilt⟩ : Fin n).castSucc = i := Fin.ext rfl
          rw [heq]; exact hi⟩
      have h2 := hall (Fin.last n)
      omega

private theorem find_nonneg_aux {n : Nat} (f : Fin n → Int) :
    ∀ m, m ≤ n → (∃ i : Fin n, i.val < m ∧ 0 ≤ f i) ∨ (∀ i : Fin n, i.val < m → f i < 0)
  | 0, _ => Or.inr (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  | m + 1, hm => by
    by_cases h : 0 ≤ f ⟨m, hm⟩
    · exact Or.inl ⟨⟨m, hm⟩, Nat.lt_succ_self m, h⟩
    · rcases find_nonneg_aux f m (Nat.le_of_succ_le hm) with ⟨i, hi1, hi2⟩ | hall
      · exact Or.inl ⟨i, Nat.lt_trans hi1 (Nat.lt_succ_self m), hi2⟩
      · refine Or.inr (fun i hi => ?_)
        by_cases him : i.val < m
        · exact hall i him
        · have hieq : i = ⟨m, hm⟩ := Fin.ext (show i.val = m by omega)
          rw [hieq]; omega

private theorem exists_nonneg_of_finSum_zero {r : Nat} (α : Fin (r + 1) → Int) (hsum : finSum α = 0) :
    ∃ v : Fin (r + 1), 0 ≤ α v := by
  rcases find_nonneg_aux α (r + 1) (Nat.le_refl _) with ⟨v, _, hv⟩ | hall
  · exact ⟨v, hv⟩
  · have hlt := finSum_neg_of_all_neg α (fun i => hall i i.isLt)
    omega

private theorem find_pos_aux {n : Nat} (f : Fin n → Int) :
    ∀ m, m ≤ n → (∃ i : Fin n, i.val < m ∧ 0 < f i) ∨ (∀ i : Fin n, i.val < m → f i ≤ 0)
  | 0, _ => Or.inr (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  | m + 1, hm => by
    by_cases h : 0 < f ⟨m, hm⟩
    · exact Or.inl ⟨⟨m, hm⟩, Nat.lt_succ_self m, h⟩
    · rcases find_pos_aux f m (Nat.le_of_succ_le hm) with ⟨i, hi1, hi2⟩ | hall
      · exact Or.inl ⟨i, Nat.lt_trans hi1 (Nat.lt_succ_self m), hi2⟩
      · refine Or.inr (fun i hi => ?_)
        by_cases him : i.val < m
        · exact hall i him
        · have hieq : i = ⟨m, hm⟩ := Fin.ext (show i.val = m by omega)
          rw [hieq]; omega

private theorem find_neg_aux {n : Nat} (f : Fin n → Int) :
    ∀ m, m ≤ n → (∃ i : Fin n, i.val < m ∧ f i < 0) ∨ (∀ i : Fin n, i.val < m → 0 ≤ f i)
  | 0, _ => Or.inr (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  | m + 1, hm => by
    by_cases h : f ⟨m, hm⟩ < 0
    · exact Or.inl ⟨⟨m, hm⟩, Nat.lt_succ_self m, h⟩
    · rcases find_neg_aux f m (Nat.le_of_succ_le hm) with ⟨i, hi1, hi2⟩ | hall
      · exact Or.inl ⟨i, Nat.lt_trans hi1 (Nat.lt_succ_self m), hi2⟩
      · refine Or.inr (fun i hi => ?_)
        by_cases him : i.val < m
        · exact hall i him
        · have hieq : i = ⟨m, hm⟩ := Fin.ext (show i.val = m by omega)
          rw [hieq]; omega

private theorem exists_pos_and_neg_of_nonzero {r : Nat} (α : Fin (r + 1) → Int)
    (hsum : finSum α = 0) (hne : ∃ j, α j ≠ 0) :
    (∃ v : Fin (r + 1), 0 < α v) ∧ (∃ u : Fin (r + 1), α u < 0) := by
  obtain ⟨j, hj⟩ := hne
  have hpos : ∃ v : Fin (r + 1), 0 < α v := by
    rcases find_pos_aux α (r + 1) (Nat.le_refl _) with ⟨v, _, hv⟩ | hall
    · exact ⟨v, hv⟩
    · have hjneg : α j < 0 := by have := hall j j.isLt; omega
      have hlt := finSum_lt_zero_of_nonpos_and_neg α (fun i => hall i i.isLt) ⟨j, hjneg⟩
      omega
  have hneg : ∃ u : Fin (r + 1), α u < 0 := by
    rcases find_neg_aux α (r + 1) (Nat.le_refl _) with ⟨u, _, hu⟩ | hall
    · exact ⟨u, hu⟩
    · have hjpos : 0 < α j := by have := hall j j.isLt; omega
      have hgt := finSum_gt_zero_of_nonneg_and_pos α (fun i => hall i i.isLt) ⟨j, hjpos⟩
      omega
  exact ⟨hpos, hneg⟩

/-! ## 6. Higher Direct Image Vanishing and Degree-0 Projection Formula -/

private theorem higher_cech_vanishing (r : Nat) (α : Fin (r + 1) → Int) (hsum : finSum α = 0)
    (M : AbGroup) (p : Nat) (c : CechCochain r α (p + 1) M)
    (hc : cechDiff c = cechZero r α (p + 2) M) :
    ∃ b : CechCochain r α p M, cechDiff b = c := by
  obtain ⟨v, hv⟩ := exists_nonneg_of_finSum_zero α hsum
  refine ⟨coneHomotopy v c, ?_⟩
  funext σ hσ
  have hspec := coneHomotopy_spec v hv c σ hσ
  have hzero : coneHomotopy v (cechDiff c) σ hσ = M.zero := by
    rw [hc]
    unfold coneHomotopy cechZero
    split
    · exact abSign_zero M _
    · rfl
  rw [hzero, M.add_zero] at hspec
  exact hspec

private def singletonSimplex {r : Nat} (j : Fin (r + 1)) : Simplex r 0 where
  toFun _ := j
  strictMono i₁ i₂ h := False.elim (by omega)

private def pairSimplex {r : Nat} (a b : Fin (r + 1)) (hab : a < b) : Simplex r 1 where
  toFun i := if i.val = 0 then a else b
  strictMono i₁ i₂ h := by
    have h1 : i₁.val = 0 := by omega
    have h2 : i₂.val = 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    exact hab

private theorem deg0_zero_proj (r : Nat) (M : AbGroup) :
    (∀ m : M.Carrier, cechDiff (cechAug r M m) = cechZero r (fun _ => 0) 1 M) ∧
    (∀ c : CechCochain r (fun _ => 0) 0 M,
      cechDiff c = cechZero r (fun _ => 0) 1 M →
      ∃ m : M.Carrier, cechAug r M m = c ∧ ∀ m', cechAug r M m' = c → m' = m) := by
  have hsupp0 : ∀ {p} (σ : Simplex r p), supportedOnBool (fun _ => 0) σ = true := fun σ => by
    rw [supportedOnBool_iff]
    intro _ hneg
    change (0 : Int) < 0 at hneg
    omega
  constructor
  · intro m
    funext τ hτ
    change M.add (M.add M.zero
        (if h0 : supportedOnBool (fun _ => 0) (face τ ⟨0, by omega⟩) = true then
          abSign M 0 (cechAug r M m (face τ ⟨0, by omega⟩) h0) else M.zero))
        (if h1 : supportedOnBool (fun _ => 0) (face τ ⟨1, by omega⟩) = true then
          abSign M 1 (cechAug r M m (face τ ⟨1, by omega⟩) h1) else M.zero) = M.zero
    simp only [hsupp0, ↓reduceDIte, cechAug, abSign, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
      show (1 : Nat) ≠ 0 from by decide]
    rw [M.zero_add, ab_add_right_neg]
  · intro c hc
    let σ0 : Simplex r 0 := singletonSimplex ⟨0, Nat.zero_lt_succ r⟩
    let m : M.Carrier := c σ0 (hsupp0 σ0)
    refine ⟨m, ?_, ?_⟩
    · funext σ hσ
      change m = c σ hσ
      by_cases h0 : (σ.toFun ⟨0, Nat.zero_lt_succ 0⟩).val = 0
      · have hσeq : σ = σ0 := simplex_ext fun i => by
          have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
          subst hi
          exact Fin.ext h0
        cases hσeq; rfl
      · have hlt : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) < σ.toFun ⟨0, Nat.zero_lt_succ 0⟩ := by
          change 0 < (σ.toFun ⟨0, Nat.zero_lt_succ 0⟩).val; omega
        let τ := pairSimplex ⟨0, Nat.zero_lt_succ r⟩ (σ.toFun ⟨0, Nat.zero_lt_succ 0⟩) hlt
        have hτ := congrFun (congrFun hc τ) (hsupp0 τ)
        have hf0 : face τ ⟨0, by omega⟩ = σ := simplex_ext fun i => by
          have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (show i.val = 0 by omega)
          subst hi; rfl
        have hf1 : face τ ⟨1, by omega⟩ = σ0 := simplex_ext fun i => by
          have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (show i.val = 0 by omega)
          subst hi; rfl
        change M.add (M.add M.zero
            (if h0' : supportedOnBool (fun _ => 0) (face τ ⟨0, by omega⟩) = true then
              abSign M 0 (c (face τ ⟨0, by omega⟩) h0') else M.zero))
            (if h1' : supportedOnBool (fun _ => 0) (face τ ⟨1, by omega⟩) = true then
              abSign M 1 (c (face τ ⟨1, by omega⟩) h1') else M.zero) = M.zero at hτ
        simp only [hsupp0, ↓reduceDIte, abSign, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
          show (1 : Nat) ≠ 0 from by decide, M.zero_add] at hτ
        have hc0 : c (face τ ⟨0, by omega⟩) (hsupp0 _) = c σ hσ := cech_congr c hf0 _ hσ
        have hc1 : c (face τ ⟨1, by omega⟩) (hsupp0 _) = m := cech_congr c hf1 _ (hsupp0 σ0)
        rw [hc0, hc1] at hτ
        exact (ab_eq_of_add_neg_eq_zero M hτ).symm
    · intro m' hm'
      have h := congrFun (congrFun hm' σ0) (hsupp0 σ0)
      exact h

private theorem deg0_nonzero_vanishing (r : Nat) (α : Fin (r + 1) → Int)
    (hsum : finSum α = 0) (hne : ∃ j, α j ≠ 0) (M : AbGroup)
    (c : CechCochain r α 0 M) (hc : cechDiff c = cechZero r α 1 M) :
    c = cechZero r α 0 M := by
  obtain ⟨⟨v, hvpos⟩, ⟨u, huneg⟩⟩ := exists_pos_and_neg_of_nonzero α hsum hne
  have huv : u ≠ v := fun heq => by rw [heq] at huneg; omega
  funext σ hσ
  have hσu : σ.toFun ⟨0, Nat.zero_lt_succ 0⟩ = u := by
    have hsup := (supportedOnBool_iff α σ).1 hσ u huneg
    obtain ⟨k, hk⟩ := hsup
    have hk0 : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [← hk0]; exact hk
  have hnotv : supportedOnBool α (singletonSimplex v) ≠ true := by
    intro hvs
    obtain ⟨k, hk⟩ := (supportedOnBool_iff α (singletonSimplex v)).1 hvs u huneg
    exact huv hk.symm
  by_cases hlt : u < v
  · let τ := pairSimplex u v hlt
    have hτsupp : supportedOnBool α τ = true := by
      rw [supportedOnBool_iff]
      intro j hj
      obtain ⟨k, hk⟩ := (supportedOnBool_iff α σ).1 hσ j hj
      have hk0 : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      subst hk0
      exact ⟨⟨0, by omega⟩, hσu.symm.trans hk⟩
    have hf0 : face τ ⟨0, by omega⟩ = singletonSimplex v := simplex_ext fun i => by
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega); subst hi; rfl
    have hf1 : face τ ⟨1, by omega⟩ = σ := simplex_ext fun i => by
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega); subst hi; exact hσu.symm
    have hτ := congrFun (congrFun hc τ) hτsupp
    change M.add (M.add M.zero
        (if h0' : supportedOnBool α (face τ ⟨0, by omega⟩) = true then
          abSign M 0 (c (face τ ⟨0, by omega⟩) h0') else M.zero))
        (if h1' : supportedOnBool α (face τ ⟨1, by omega⟩) = true then
          abSign M 1 (c (face τ ⟨1, by omega⟩) h1') else M.zero) = M.zero at hτ
    have hnf0 : ¬ supportedOnBool α (face τ ⟨0, by omega⟩) = true := by rw [hf0]; exact hnotv
    have hf1s : supportedOnBool α (face τ ⟨1, by omega⟩) = true := by rw [hf1]; exact hσ
    rw [dif_neg hnf0, dif_pos hf1s, M.zero_add, M.zero_add] at hτ
    have hsign1 : abSign M 1 (c (face τ ⟨1, by omega⟩) hf1s) = M.neg (c (face τ ⟨1, by omega⟩) hf1s) := rfl
    rw [hsign1, cech_congr c hf1 hf1s hσ] at hτ
    have hneg := congrArg M.neg hτ
    rw [ab_neg_neg, ab_neg_zero] at hneg
    exact hneg
  · have hgt : v < u := by
      have hnev : u.val ≠ v.val := fun h => huv (Fin.ext h)
      change v.val < u.val
      have hge : v.val ≤ u.val := Nat.le_of_not_lt hlt
      omega
    let τ := pairSimplex v u hgt
    have hτsupp : supportedOnBool α τ = true := by
      rw [supportedOnBool_iff]
      intro j hj
      obtain ⟨k, hk⟩ := (supportedOnBool_iff α σ).1 hσ j hj
      have hk0 : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      subst hk0
      exact ⟨⟨1, by omega⟩, hσu.symm.trans hk⟩
    have hf0 : face τ ⟨0, by omega⟩ = σ := simplex_ext fun i => by
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega); subst hi; exact hσu.symm
    have hf1 : face τ ⟨1, by omega⟩ = singletonSimplex v := simplex_ext fun i => by
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega); subst hi; rfl
    have hτ := congrFun (congrFun hc τ) hτsupp
    change M.add (M.add M.zero
        (if h0' : supportedOnBool α (face τ ⟨0, by omega⟩) = true then
          abSign M 0 (c (face τ ⟨0, by omega⟩) h0') else M.zero))
        (if h1' : supportedOnBool α (face τ ⟨1, by omega⟩) = true then
          abSign M 1 (c (face τ ⟨1, by omega⟩) h1') else M.zero) = M.zero at hτ
    have hf0s : supportedOnBool α (face τ ⟨0, by omega⟩) = true := by rw [hf0]; exact hσ
    have hnf1 : ¬ supportedOnBool α (face τ ⟨1, by omega⟩) = true := by rw [hf1]; exact hnotv
    rw [dif_pos hf0s, dif_neg hnf1, M.zero_add, M.add_zero] at hτ
    have hsign0 : abSign M 0 (c (face τ ⟨0, by omega⟩) hf0s) = c (face τ ⟨0, by omega⟩) hf0s := rfl
    rw [hsign0, cech_congr c hf0 hf0s hσ] at hτ
    exact hτ

/-! ## 7. Section Sheaf `Z[u]/(u)` on `Spec Z[u] ⊂ P^1_Z` -/

private theorem section_sheaf_witness :
    (∀ p : PolyZ, sectionAction p 1 = 0 ↔ ∃ q : PolyZ, ∀ k, p.coeff k = (mulByU q).coeff k) ∧
    (∀ n x : Int, n ≠ 0 → n * x = 0 → x = 0) ∧
    (∀ q : PolyZ, (∀ k, (mulByU q).coeff k = polyZZero.coeff k) → ∀ k, q.coeff k = 0) ∧
    sectionAction polyU 1 = 0 ∧ (1 : Int) ≠ 0 := by
  refine ⟨?_, ?_, ?_, rfl, by decide⟩
  · intro p
    constructor
    · intro h
      have h0 : p.coeff 0 = 0 := by
        unfold sectionAction at h
        omega
      refine ⟨{
        coeff := fun k => p.coeff (k + 1)
        deg := p.deg
        vanish := fun k hk => p.vanish (k + 1) (Nat.lt_trans hk (Nat.lt_succ_self k))
      }, ?_⟩
      intro k
      cases k with
      | zero => exact h0
      | succ m => rfl
    · rintro ⟨q, hq⟩
      unfold sectionAction
      rw [hq 0]
      rfl
  · intro n x hn hnx
    rcases Int.mul_eq_zero.mp hnx with h1 | h2
    · exact False.elim (hn h1)
    · exact h2
  · intro q hq k
    exact hq (k + 1)

end OMA.P_mo_220031

theorem OMA.solution : type_of% @OMA.S_mo_220031.main :=
  ⟨fun α σ => OMA.P_mo_220031.supportedOnBool_iff α σ,
   OMA.P_mo_220031.cechDiff_cechDiff,
   OMA.P_mo_220031.higher_cech_vanishing,
   OMA.P_mo_220031.deg0_zero_proj,
   OMA.P_mo_220031.deg0_nonzero_vanishing,
   ⟨rfl, Bool.noConfusion, fun r α hsum p c hc =>
     OMA.P_mo_220031.higher_cech_vanishing r α hsum OMA.S_mo_220031.zmod2AbGroup p c hc⟩,
   OMA.P_mo_220031.section_sheaf_witness⟩
