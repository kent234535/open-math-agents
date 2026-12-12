import OMAStatements.S_mo_139026

namespace OMA.P_mo_139026

open OMA.S_mo_139026

private lemma fin2_elim {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma cNormSq_nonneg (z : ℚ × ℚ) : (0 : ℚ) ≤ cNormSq z := by
  unfold cNormSq
  exact add_nonneg (mul_self_nonneg z.1) (mul_self_nonneg z.2)

private lemma rat_add_eq_zero_of_nonneg {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha_le : a ≤ 0 := by
    have h1 : a + 0 ≤ a + b := add_le_add_right hb a
    rw [add_zero, h] at h1
    exact h1
  have hb_le : b ≤ 0 := by
    have h1 : 0 + b ≤ a + b := add_le_add_left ha b
    rw [zero_add, h] at h1
    exact h1
  exact ⟨le_antisymm ha_le ha, le_antisymm hb_le hb⟩

private lemma cNormSq_eq_zero_iff (z : ℚ × ℚ) : cNormSq z = 0 ↔ z = (0, 0) := by
  constructor
  · intro h
    unfold cNormSq at h
    obtain ⟨h1, h2⟩ := rat_add_eq_zero_of_nonneg (mul_self_nonneg z.1) (mul_self_nonneg z.2) h
    exact Prod.ext (mul_self_eq_zero.mp h1) (mul_self_eq_zero.mp h2)
  · intro h; rw [h]; unfold cNormSq; ring

private lemma finSumQ_nonneg : ∀ (n : ℕ) (f : Fin n → ℚ),
    (∀ i, 0 ≤ f i) → 0 ≤ finSumQ n f
  | 0, _, _ => by unfold finSumQ; exact le_refl 0
  | n + 1, f, hf => by
      unfold finSumQ
      exact add_nonneg (finSumQ_nonneg n (fun i => f i.castSucc) (fun i => hf i.castSucc))
                       (hf (Fin.last n))

private lemma finSumQ_eq_zero_iff : ∀ (n : ℕ) (f : Fin n → ℚ),
    (∀ i, 0 ≤ f i) → (finSumQ n f = 0 ↔ ∀ i, f i = 0)
  | 0, _, _ => by
      unfold finSumQ
      exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, f, hf => by
      unfold finSumQ
      constructor
      · intro h i
        have hnn := finSumQ_nonneg n (fun j => f j.castSucc) (fun j => hf j.castSucc)
        obtain ⟨hinit, hlast⟩ := rat_add_eq_zero_of_nonneg hnn (hf (Fin.last n)) h
        have hall := (finSumQ_eq_zero_iff n (fun j => f j.castSucc) (fun j => hf j.castSucc)).mp hinit
        by_cases hi : i.val < n
        · have heq : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
          rw [heq]; exact hall ⟨i.val, hi⟩
        · have heq : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
          rw [heq]; exact hlast
      · intro h
        have hinit := (finSumQ_eq_zero_iff n (fun j => f j.castSucc) (fun j => hf j.castSucc)).mpr
          (fun j => h j.castSucc)
        rw [hinit, h (Fin.last n)]; ring

private lemma finSumC_add : ∀ (n : ℕ) (f g : Fin n → ℚ × ℚ),
    finSumC n (fun i => cAdd (f i) (g i)) = cAdd (finSumC n f) (finSumC n g)
  | 0, _, _ => by unfold finSumC cAdd; apply Prod.ext <;> ring
  | n + 1, f, g => by
      unfold finSumC
      rw [finSumC_add n (fun i => f i.castSucc) (fun i => g i.castSucc)]
      unfold cAdd; apply Prod.ext <;> ring

private lemma finSumC_sub : ∀ (n : ℕ) (f g : Fin n → ℚ × ℚ),
    finSumC n (fun i => cSub (f i) (g i)) = cSub (finSumC n f) (finSumC n g)
  | 0, _, _ => by unfold finSumC cSub; apply Prod.ext <;> ring
  | n + 1, f, g => by
      unfold finSumC
      rw [finSumC_sub n (fun i => f i.castSucc) (fun i => g i.castSucc)]
      unfold cAdd cSub; apply Prod.ext <;> ring

private lemma finSumC_mul_left : ∀ (n : ℕ) (c : ℚ × ℚ) (f : Fin n → ℚ × ℚ),
    finSumC n (fun i => cMul c (f i)) = cMul c (finSumC n f)
  | 0, _, _ => by unfold finSumC cMul; apply Prod.ext <;> ring
  | n + 1, c, f => by
      unfold finSumC
      rw [finSumC_mul_left n c (fun i => f i.castSucc)]
      unfold cAdd cMul; apply Prod.ext <;> ring

private lemma finSumC_const : ∀ (n : ℕ) (c : ℚ × ℚ),
    finSumC n (fun _ => c) = cMul ((n : ℚ), 0) c
  | 0, _ => by unfold finSumC cMul; push_cast; apply Prod.ext <;> ring
  | n + 1, c => by
      unfold finSumC
      rw [finSumC_const n c]
      unfold cAdd cMul; push_cast; apply Prod.ext <;> ring

private lemma finSumC_conj : ∀ (n : ℕ) (f : Fin n → ℚ × ℚ),
    finSumC n (fun i => cConj (f i)) = cConj (finSumC n f)
  | 0, _ => by unfold finSumC cConj; apply Prod.ext <;> ring
  | n + 1, f => by
      unfold finSumC
      rw [finSumC_conj n (fun i => f i.castSucc)]
      unfold cAdd cConj; apply Prod.ext <;> ring

private lemma finSumC_zero : ∀ (n : ℕ), finSumC n (fun _ => (0, 0)) = (0, 0)
  | 0 => rfl
  | n + 1 => by
      unfold finSumC
      rw [finSumC_zero n]
      unfold cAdd; apply Prod.ext <;> ring

private lemma finSumC_single : ∀ (n : ℕ) (i : Fin n) (f : Fin n → ℚ × ℚ),
    finSumC n (fun k => if i = k then f k else (0, 0)) = f i
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, f => by
      unfold finSumC
      by_cases hi : i.val < n
      · have heq : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
        have hne : i ≠ Fin.last n := by
          intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
        have hstep : (fun k : Fin n => if i = k.castSucc then f k.castSucc else (0, 0)) =
            (fun k : Fin n => if (⟨i.val, hi⟩ : Fin n) = k then f k.castSucc else (0, 0)) := by
          funext k
          have hiff : (i = k.castSucc) ↔ ((⟨i.val, hi⟩ : Fin n) = k) := by
            constructor
            · intro h; exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)
            · intro h; rw [heq, h]
          by_cases hk : (⟨i.val, hi⟩ : Fin n) = k
          · rw [if_pos (hiff.mpr hk), if_pos hk]
          · rw [if_neg (fun h => hk (hiff.mp h)), if_neg hk]
        rw [hstep, finSumC_single n ⟨i.val, hi⟩ (fun k => f k.castSucc)]
        dsimp only
        rw [if_neg hne, ← heq]
        unfold cAdd; apply Prod.ext <;> ring
      · have heq : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        have hstep : (fun k : Fin n => if i = k.castSucc then f k.castSucc else (0, 0)) =
            (fun _ : Fin n => (0, 0)) := by
          funext k
          have hne : i ≠ k.castSucc := by
            intro h; have := congrArg Fin.val h; simp [Fin.castSucc] at this; omega
          rw [if_neg hne]
        rw [hstep, finSumC_zero n]
        dsimp only
        rw [if_pos heq, heq]
        unfold cAdd; apply Prod.ext <;> ring

private lemma finSumC_real : ∀ (n : ℕ) (f : Fin n → ℚ),
    finSumC n (fun i => (f i, 0)) = (finSumQ n f, 0)
  | 0, _ => rfl
  | n + 1, f => by
      unfold finSumC finSumQ
      rw [finSumC_real n (fun i => f i.castSucc)]
      unfold cAdd; apply Prod.ext <;> ring

private lemma matTr_add (r : ℕ) (A B : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matAdd r A B) = cAdd (matTr r A) (matTr r B) :=
  finSumC_add r (fun i => A i i) (fun i => B i i)

private lemma matTr_sub (r : ℕ) (A B : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matSub r A B) = cSub (matTr r A) (matTr r B) :=
  finSumC_sub r (fun i => A i i) (fun i => B i i)

private lemma matTr_scale (r : ℕ) (c : ℚ × ℚ) (A : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matScale r c A) = cMul c (matTr r A) :=
  finSumC_mul_left r c (fun i => A i i)

private lemma matTr_id (r : ℕ) : matTr r (matId r) = ((r : ℚ), 0) := by
  unfold matTr matId
  simp only [↓reduceIte]
  rw [finSumC_const r (1, 0)]
  unfold cMul; apply Prod.ext <;> ring

private lemma matTr_adj (r : ℕ) (A : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matAdj r A) = cConj (matTr r A) :=
  finSumC_conj r (fun i => A i i)

private lemma matMul_id_left (r : ℕ) (A : Fin r → Fin r → ℚ × ℚ) :
    matMul r (matId r) A = A := by
  funext i j
  unfold matMul matId
  have h : (fun k : Fin r => cMul (if i = k then (1, 0) else (0, 0)) (A k j)) =
      (fun k : Fin r => if i = k then A k j else (0, 0)) := by
    funext k
    by_cases hik : i = k
    · rw [if_pos hik, if_pos hik]; unfold cMul; apply Prod.ext <;> ring
    · rw [if_neg hik, if_neg hik]; unfold cMul; apply Prod.ext <;> ring
  rw [h, finSumC_single r i (fun k => A k j)]

private lemma matMul_id_right (r : ℕ) (A : Fin r → Fin r → ℚ × ℚ) :
    matMul r A (matId r) = A := by
  funext i j
  unfold matMul matId
  have h : (fun k : Fin r => cMul (A i k) (if k = j then (1, 0) else (0, 0))) =
      (fun k : Fin r => if j = k then A i k else (0, 0)) := by
    funext k
    by_cases hjk : j = k
    · rw [if_pos hjk.symm, if_pos hjk]; unfold cMul; apply Prod.ext <;> ring
    · rw [if_neg (fun h => hjk h.symm), if_neg hjk]; unfold cMul; apply Prod.ext <;> ring
  rw [h, finSumC_single r j (fun k => A i k)]

private lemma matMul_sub_left (r : ℕ) (A B C : Fin r → Fin r → ℚ × ℚ) :
    matMul r (matSub r A B) C = matSub r (matMul r A C) (matMul r B C) := by
  funext i j
  unfold matMul matSub
  have h : (fun k : Fin r => cMul (cSub (A i k) (B i k)) (C k j)) =
      (fun k : Fin r => cSub (cMul (A i k) (C k j)) (cMul (B i k) (C k j))) := by
    funext k; unfold cMul cSub; apply Prod.ext <;> ring
  rw [h, finSumC_sub]

private lemma matMul_sub_right (r : ℕ) (A B C : Fin r → Fin r → ℚ × ℚ) :
    matMul r A (matSub r B C) = matSub r (matMul r A B) (matMul r A C) := by
  funext i j
  unfold matMul matSub
  have h : (fun k : Fin r => cMul (A i k) (cSub (B k j) (C k j))) =
      (fun k : Fin r => cSub (cMul (A i k) (B k j)) (cMul (A i k) (C k j))) := by
    funext k; unfold cMul cSub; apply Prod.ext <;> ring
  rw [h, finSumC_sub]

private lemma matMul_scale_left (r : ℕ) (c : ℚ × ℚ) (A B : Fin r → Fin r → ℚ × ℚ) :
    matMul r (matScale r c A) B = matScale r c (matMul r A B) := by
  funext i j
  unfold matMul matScale
  have h : (fun k : Fin r => cMul (cMul c (A i k)) (B k j)) =
      (fun k : Fin r => cMul c (cMul (A i k) (B k j))) := by
    funext k; unfold cMul; apply Prod.ext <;> ring
  rw [h, finSumC_mul_left]

private lemma matMul_scale_right (r : ℕ) (c : ℚ × ℚ) (A B : Fin r → Fin r → ℚ × ℚ) :
    matMul r A (matScale r c B) = matScale r c (matMul r A B) := by
  funext i j
  unfold matMul matScale
  have h : (fun k : Fin r => cMul (A i k) (cMul c (B k j))) =
      (fun k : Fin r => cMul c (cMul (A i k) (B k j))) := by
    funext k; unfold cMul; apply Prod.ext <;> ring
  rw [h, finSumC_mul_left]

private lemma matAdj_traceFree (r : ℕ) (A : Fin r → Fin r → ℚ × ℚ) :
    matAdj r (matTraceFree r A) = matTraceFree r (matAdj r A) := by
  funext i j
  unfold matTraceFree
  rw [matTr_adj]
  unfold matAdj matSub matScale matId
  dsimp only
  by_cases hij : j = i
  · rw [if_pos hij, if_pos hij.symm]
    unfold cConj cSub cMul; apply Prod.ext <;> ring
  · rw [if_neg hij, if_neg (fun h => hij h.symm)]
    unfold cConj cSub cMul; apply Prod.ext <;> ring

private lemma matTr_traceFree (r : ℕ) (hr : r ≥ 1) (A : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matTraceFree r A) = (0, 0) := by
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold matTraceFree
  rw [matTr_sub, matTr_scale, matTr_id]
  unfold cSub cMul
  apply Prod.ext
  · have h1 : (matTr r A).1 / (r : ℚ) * (r : ℚ) = (matTr r A).1 := div_mul_cancel₀ _ hr0
    calc (matTr r A).1 - ((matTr r A).1 / (r : ℚ) * (r : ℚ) - (matTr r A).2 / (r : ℚ) * 0)
        = (matTr r A).1 - (matTr r A).1 := by rw [h1]; ring
      _ = 0 := by ring
  · have h2 : (matTr r A).2 / (r : ℚ) * (r : ℚ) = (matTr r A).2 := div_mul_cancel₀ _ hr0
    calc (matTr r A).2 - ((matTr r A).1 / (r : ℚ) * 0 + (matTr r A).2 / (r : ℚ) * (r : ℚ))
        = (matTr r A).2 - (matTr r A).2 := by rw [h2]; ring
      _ = 0 := by ring

private lemma matTr_mul_traceFree (r : ℕ) (hr : r ≥ 1) (X Y : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matMul r (matTraceFree r X) (matTraceFree r Y)) =
      cSub (matTr r (matMul r X Y)) (cMul (1 / (r : ℚ), 0) (cMul (matTr r X) (matTr r Y))) := by
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold matTraceFree
  rw [matMul_sub_left, matMul_sub_right, matMul_sub_right]
  rw [matMul_scale_left, matMul_scale_right, matMul_scale_left, matMul_scale_right]
  rw [matMul_id_left, matMul_id_right, matMul_id_left]
  rw [matTr_sub, matTr_sub, matTr_sub, matTr_scale, matTr_scale, matTr_scale, matTr_scale, matTr_id]
  have h1 : ∀ a b : ℚ, a / (r : ℚ) * (b / (r : ℚ)) * (r : ℚ) = (1 / (r : ℚ)) * (a * b) := by
    intro a b
    have hmul : a / (r : ℚ) * (b / (r : ℚ)) * (r : ℚ) = a / (r : ℚ) * (b / (r : ℚ) * (r : ℚ)) := by ring
    rw [hmul, div_mul_cancel₀ _ hr0]; ring
  unfold cSub cMul
  apply Prod.ext
  · have ha := h1 (matTr r X).1 (matTr r Y).1
    have hb := h1 (matTr r X).2 (matTr r Y).2
    have hsimp :
        (matTr r X).1 / (r : ℚ) * ((matTr r Y).1 / (r : ℚ) * (r : ℚ) - (matTr r Y).2 / (r : ℚ) * 0) -
        (matTr r X).2 / (r : ℚ) * ((matTr r Y).1 / (r : ℚ) * 0 + (matTr r Y).2 / (r : ℚ) * (r : ℚ)) =
        (1 / (r : ℚ)) * ((matTr r X).1 * (matTr r Y).1 - (matTr r X).2 * (matTr r Y).2) := by
      calc _ = (matTr r X).1 / (r : ℚ) * ((matTr r Y).1 / (r : ℚ)) * (r : ℚ) -
               (matTr r X).2 / (r : ℚ) * ((matTr r Y).2 / (r : ℚ)) * (r : ℚ) := by ring
        _ = (1 / (r : ℚ)) * ((matTr r X).1 * (matTr r Y).1) -
            (1 / (r : ℚ)) * ((matTr r X).2 * (matTr r Y).2) := by rw [ha, hb]
        _ = _ := by ring
    rw [hsimp]; ring
  · have hc := h1 (matTr r X).1 (matTr r Y).2
    have hd := h1 (matTr r X).2 (matTr r Y).1
    have hsimp :
        (matTr r X).1 / (r : ℚ) * ((matTr r Y).1 / (r : ℚ) * 0 + (matTr r Y).2 / (r : ℚ) * (r : ℚ)) +
        (matTr r X).2 / (r : ℚ) * ((matTr r Y).1 / (r : ℚ) * (r : ℚ) - (matTr r Y).2 / (r : ℚ) * 0) =
        (1 / (r : ℚ)) * ((matTr r X).1 * (matTr r Y).2 + (matTr r X).2 * (matTr r Y).1) := by
      calc _ = (matTr r X).1 / (r : ℚ) * ((matTr r Y).2 / (r : ℚ)) * (r : ℚ) +
               (matTr r X).2 / (r : ℚ) * ((matTr r Y).1 / (r : ℚ)) * (r : ℚ) := by ring
        _ = (1 / (r : ℚ)) * ((matTr r X).1 * (matTr r Y).2) +
            (1 / (r : ℚ)) * ((matTr r X).2 * (matTr r Y).1) := by rw [hc, hd]
        _ = _ := by ring
    rw [hsimp]; ring

private lemma matTr_mul_adj (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matMul r X (matAdj r X)) = (matFrobSq r X, 0) := by
  unfold matTr matMul matAdj matFrobSq
  have hinner : ∀ i : Fin r,
      finSumC r (fun k => cMul (X i k) (cConj (X i k))) =
      (finSumQ r (fun k => cNormSq (X i k)), 0) := by
    intro i
    have hterm : (fun k : Fin r => cMul (X i k) (cConj (X i k))) =
        (fun k : Fin r => (cNormSq (X i k), 0)) := by
      funext k; unfold cMul cConj cNormSq; apply Prod.ext <;> ring
    rw [hterm, finSumC_real]
  have houter : (fun i : Fin r => finSumC r (fun k => cMul (X i k) (cConj (X i k)))) =
      (fun i : Fin r => (finSumQ r (fun k => cNormSq (X i k)), 0)) := by
    funext i; exact hinner i
  rw [houter, finSumC_real]

private lemma matFrobSq_nonneg (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    (0 : ℚ) ≤ matFrobSq r X := by
  unfold matFrobSq
  exact finSumQ_nonneg r _ (fun i => finSumQ_nonneg r _ (fun j => cNormSq_nonneg (X i j)))

private lemma matFrobSq_eq_zero_iff (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    matFrobSq r X = 0 ↔ ∀ i j, X i j = (0, 0) := by
  unfold matFrobSq
  rw [finSumQ_eq_zero_iff r _ (fun i => finSumQ_nonneg r _ (fun j => cNormSq_nonneg (X i j)))]
  constructor
  · intro h i j
    exact (cNormSq_eq_zero_iff (X i j)).mp
      ((finSumQ_eq_zero_iff r _ (fun k => cNormSq_nonneg (X i k))).mp (h i) j)
  · intro h i
    exact (finSumQ_eq_zero_iff r _ (fun k => cNormSq_nonneg (X i k))).mpr
      (fun j => (cNormSq_eq_zero_iff (X i j)).mpr (h i j))

private lemma part1_proof :
    ∀ (r : ℕ), r ≥ 1 →
      ∀ (A D B : Fin r → Fin r → ℚ × ℚ),
        matTr r (matTraceFree r A) = (0, 0) ∧
        bogomolovDisc r A D B =
          cMul (2 * (r : ℚ), 0)
            (cSub (matTr r (matMul r (matTraceFree r B) (matAdj r (matTraceFree r B))))
                  (matTr r (matMul r (matTraceFree r A) (matTraceFree r D)))) := by
  intro r hr A D B
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨matTr_traceFree r hr A, ?_⟩
  rw [matAdj_traceFree, matTr_mul_traceFree r hr B (matAdj r B), matTr_mul_traceFree r hr A D]
  unfold bogomolovDisc chern2 chern1Sq cSub cMul
  have hmul : ∀ x : ℚ, 2 * (r : ℚ) * (1 / (r : ℚ) * x) = 2 * x := by
    intro x
    have h1 : 2 * (r : ℚ) * (1 / (r : ℚ) * x) = 2 * ((r : ℚ) * (1 / (r : ℚ))) * x := by ring
    have h2 : (r : ℚ) * (1 / (r : ℚ)) = 1 := mul_one_div_cancel hr0
    rw [h1, h2]; ring
  apply Prod.ext
  · have hB := hmul ((matTr r B).1 * (matTr r (matAdj r B)).1 - (matTr r B).2 * (matTr r (matAdj r B)).2)
    have hA := hmul ((matTr r A).1 * (matTr r D).1 - (matTr r A).2 * (matTr r D).2)
    calc _ = 2 * (r : ℚ) * ((matTr r (matMul r B (matAdj r B))).1 - (matTr r (matMul r A D)).1) +
             2 * ((matTr r A).1 * (matTr r D).1 - (matTr r A).2 * (matTr r D).2) -
             2 * ((matTr r B).1 * (matTr r (matAdj r B)).1 - (matTr r B).2 * (matTr r (matAdj r B)).2) := by ring
      _ = 2 * (r : ℚ) * ((matTr r (matMul r B (matAdj r B))).1 - (matTr r (matMul r A D)).1) +
          2 * (r : ℚ) * (1 / (r : ℚ) * ((matTr r A).1 * (matTr r D).1 - (matTr r A).2 * (matTr r D).2)) -
          2 * (r : ℚ) * (1 / (r : ℚ) * ((matTr r B).1 * (matTr r (matAdj r B)).1 - (matTr r B).2 * (matTr r (matAdj r B)).2)) := by
            rw [hA, hB]
      _ = _ := by ring
  · have hB := hmul ((matTr r B).1 * (matTr r (matAdj r B)).2 + (matTr r B).2 * (matTr r (matAdj r B)).1)
    have hA := hmul ((matTr r A).1 * (matTr r D).2 + (matTr r A).2 * (matTr r D).1)
    calc _ = 2 * (r : ℚ) * ((matTr r (matMul r B (matAdj r B))).2 - (matTr r (matMul r A D)).2) +
             2 * ((matTr r A).1 * (matTr r D).2 + (matTr r A).2 * (matTr r D).1) -
             2 * ((matTr r B).1 * (matTr r (matAdj r B)).2 + (matTr r B).2 * (matTr r (matAdj r B)).1) := by ring
      _ = 2 * (r : ℚ) * ((matTr r (matMul r B (matAdj r B))).2 - (matTr r (matMul r A D)).2) +
          2 * (r : ℚ) * (1 / (r : ℚ) * ((matTr r A).1 * (matTr r D).2 + (matTr r A).2 * (matTr r D).1)) -
          2 * (r : ℚ) * (1 / (r : ℚ) * ((matTr r B).1 * (matTr r (matAdj r B)).2 + (matTr r B).2 * (matTr r (matAdj r B)).1)) := by
            rw [hA, hB]
      _ = _ := by ring

private lemma traceFree_twist (r : ℕ) (hr : r ≥ 1)
    (A : Fin r → Fin r → ℚ × ℚ) (alpha : ℚ × ℚ) :
    matTraceFree r (matAdd r A (matScale r alpha (matId r))) = matTraceFree r A := by
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext i j
  unfold matTraceFree
  rw [matTr_add, matTr_scale, matTr_id]
  unfold matAdd matSub matScale matId cAdd cSub cMul
  have h1 : ((matTr r A).1 + (alpha.1 * (r : ℚ) - alpha.2 * 0)) / (r : ℚ) =
      (matTr r A).1 / (r : ℚ) + alpha.1 := by
    calc ((matTr r A).1 + (alpha.1 * (r : ℚ) - alpha.2 * 0)) / (r : ℚ)
        = (matTr r A).1 / (r : ℚ) + alpha.1 * (r : ℚ) / (r : ℚ) := by ring
      _ = (matTr r A).1 / (r : ℚ) + alpha.1 := by rw [mul_div_cancel_right₀ _ hr0]
  have h2 : ((matTr r A).2 + (alpha.1 * 0 + alpha.2 * (r : ℚ))) / (r : ℚ) =
      (matTr r A).2 / (r : ℚ) + alpha.2 := by
    calc ((matTr r A).2 + (alpha.1 * 0 + alpha.2 * (r : ℚ))) / (r : ℚ)
        = (matTr r A).2 / (r : ℚ) + alpha.2 * (r : ℚ) / (r : ℚ) := by ring
      _ = (matTr r A).2 / (r : ℚ) + alpha.2 := by rw [mul_div_cancel_right₀ _ hr0]
  dsimp only
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, h1, h2]; apply Prod.ext <;> ring
  · simp only [hij, ↓reduceIte]; apply Prod.ext <;> ring

private lemma part2_proof :
    ∀ (r : ℕ), r ≥ 1 →
      ∀ (A D B : Fin r → Fin r → ℚ × ℚ) (lam : ℚ),
        matAdj r A = A →
        matAdj r D = D →
        matAdd r A D = matScale r (lam, 0) (matId r) →
        bogomolovDisc r A D B =
          (2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)), 0) ∧
        (0 : ℚ) ≤ (bogomolovDisc r A D B).1 ∧
        ((bogomolovDisc r A D B).1 = 0 ↔
          (∀ i j, matTraceFree r A i j = (0, 0)) ∧
          (∀ i j, matTraceFree r D i j = (0, 0)) ∧
          (∀ i j, matTraceFree r B i j = (0, 0))) := by
  intro r hr A D B lam hAadj _hDadj hHE
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_eq : D = matSub r (matScale r (lam, 0) (matId r)) A := by
    funext i j
    have hij := congrFun (congrFun hHE i) j
    unfold matAdd matScale at hij; unfold matSub matScale
    apply Prod.ext
    · have h1 := congrArg Prod.fst hij
      unfold cAdd at h1; dsimp only at h1
      calc (D i j).1 = ((A i j).1 + (D i j).1) - (A i j).1 := by ring
        _ = (cMul (lam, 0) (matId r i j)).1 - (A i j).1 := by rw [h1]
    · have h2 := congrArg Prod.snd hij
      unfold cAdd at h2; dsimp only at h2
      calc (D i j).2 = ((A i j).2 + (D i j).2) - (A i j).2 := by ring
        _ = (cMul (lam, 0) (matId r i j)).2 - (A i j).2 := by rw [h2]
  have hD_tf : matTraceFree r D = matScale r (-1, 0) (matTraceFree r A) := by
    rw [hD_eq]
    funext i j
    unfold matTraceFree
    rw [matTr_sub, matTr_scale, matTr_id]
    unfold matSub matScale matId cSub cMul
    have h1 : (lam * (r : ℚ) - 0 * 0 - (matTr r A).1) / (r : ℚ) =
        lam - (matTr r A).1 / (r : ℚ) := by
      calc (lam * (r : ℚ) - 0 * 0 - (matTr r A).1) / (r : ℚ)
          = lam * (r : ℚ) / (r : ℚ) - (matTr r A).1 / (r : ℚ) := by ring
        _ = lam - (matTr r A).1 / (r : ℚ) := by rw [mul_div_cancel_right₀ _ hr0]
    have h2 : (lam * 0 + 0 * (r : ℚ) - (matTr r A).2) / (r : ℚ) =
        -((matTr r A).2 / (r : ℚ)) := by ring
    dsimp only
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, h1, h2]; apply Prod.ext <;> ring
    · simp only [hij, ↓reduceIte]; apply Prod.ext <;> ring
  have hAtf_adj : matAdj r (matTraceFree r A) = matTraceFree r A := by
    rw [matAdj_traceFree, hAadj]
  have hdisc : bogomolovDisc r A D B =
      (2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)), 0) := by
    rw [(part1_proof r hr A D B).2, hD_tf, matMul_scale_right, matTr_scale]
    have hA2 : matTr r (matMul r (matTraceFree r A) (matTraceFree r A)) =
        (matFrobSq r (matTraceFree r A), 0) := by
      conv_lhs => rhs; rhs; rw [← hAtf_adj]
      exact matTr_mul_adj r (matTraceFree r A)
    rw [hA2, matTr_mul_adj r (matTraceFree r B)]
    unfold cSub cMul; apply Prod.ext <;> ring
  have hr_nonneg : (0 : ℚ) ≤ 2 * (r : ℚ) := by
    have hnat : ∀ n : ℕ, (0 : ℚ) ≤ (n : ℚ) := by
      intro n
      induction n with
      | zero => push_cast; exact le_refl 0
      | succ k ih => push_cast; exact add_nonneg ih (by decide)
    exact mul_nonneg (by decide) (hnat r)
  have hsum_nonneg : (0 : ℚ) ≤ matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B) :=
    add_nonneg (matFrobSq_nonneg r _) (matFrobSq_nonneg r _)
  refine ⟨hdisc, ?_, ?_⟩
  · rw [hdisc]; exact mul_nonneg hr_nonneg hsum_nonneg
  · rw [hdisc]
    dsimp only
    constructor
    · intro h0
      have h2r : 2 * (r : ℚ) ≠ 0 := mul_ne_zero (by decide) hr0
      have hsum0 : matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B) = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h h2r
        · exact h
      obtain ⟨hFA, hFB⟩ := rat_add_eq_zero_of_nonneg (matFrobSq_nonneg r _) (matFrobSq_nonneg r _) hsum0
      have hA0 := (matFrobSq_eq_zero_iff r _).mp hFA
      have hB0 := (matFrobSq_eq_zero_iff r _).mp hFB
      refine ⟨hA0, ?_, hB0⟩
      intro i j
      rw [hD_tf]; unfold matScale; rw [hA0 i j]; unfold cMul; apply Prod.ext <;> ring
    · rintro ⟨hA0, _hD0, hB0⟩
      rw [(matFrobSq_eq_zero_iff r _).mpr hA0, (matFrobSq_eq_zero_iff r _).mpr hB0]
      ring

private lemma part3_proof :
    ∀ (r : ℕ), r ≥ 1 →
      ∀ (A D B : Fin r → Fin r → ℚ × ℚ) (alpha delta beta : ℚ × ℚ),
        let A' := matAdd r A (matScale r alpha (matId r))
        let D' := matAdd r D (matScale r delta (matId r))
        let B' := matAdd r B (matScale r beta (matId r))
        (∀ i j, matTraceFree r A' i j = matTraceFree r A i j) ∧
        bogomolovDisc r A' D' B' = bogomolovDisc r A D B := by
  intro r hr A D B alpha delta beta
  dsimp only
  have hA := traceFree_twist r hr A alpha
  have hD := traceFree_twist r hr D delta
  have hB := traceFree_twist r hr B beta
  constructor
  · intro i j; exact congrFun (congrFun hA i) j
  · rw [(part1_proof r hr _ _ _).2, (part1_proof r hr A D B).2, hA, hD, hB]

private lemma finSumC_two (f : Fin 2 → ℚ × ℚ) : finSumC 2 f = cAdd (f 0) (f 1) := by
  change cAdd (cAdd (0, 0) (f 0)) (f 1) = cAdd (f 0) (f 1)
  unfold cAdd; apply Prod.ext <;> ring

private lemma part4_proof :
    let Z2 : Fin 2 → Fin 2 → ℚ × ℚ := fun _ _ => (0, 0)
    matAdj 2 unstableDiag2 = unstableDiag2 ∧
    chern1Sq 2 unstableDiag2 unstableDiag2 Z2 = (0, 0) ∧
    (bogomolovDisc 2 unstableDiag2 unstableDiag2 Z2).1 = -8 ∧
    matAdj 2 (matId 2) = matId 2 ∧
    matAdd 2 (matId 2) (matId 2) = matScale 2 (2, 0) (matId 2) ∧
    chern1Sq 2 (matId 2) (matId 2) Z2 = (8, 0) ∧
    chern2 2 (matId 2) (matId 2) Z2 = (2, 0) ∧
    bogomolovDisc 2 (matId 2) (matId 2) Z2 = (0, 0) := by
  dsimp only
  have htrU : matTr 2 unstableDiag2 = (0, 0) := by
    unfold matTr; rw [finSumC_two]; simp [unstableDiag2, cAdd]
  have htrUU : matTr 2 (matMul 2 unstableDiag2 unstableDiag2) = (2, 0) := by
    unfold matTr matMul; rw [finSumC_two, finSumC_two, finSumC_two]
    simp [unstableDiag2, cAdd, cMul]; ring
  have htrZ : matTr 2 (fun _ _ : Fin 2 => (0, 0)) = (0, 0) := by
    unfold matTr; rw [finSumC_two]; unfold cAdd; apply Prod.ext <;> ring
  have hadjZ : matAdj 2 (fun _ _ : Fin 2 => (0, 0)) = (fun _ _ : Fin 2 => (0, 0)) := by
    funext i j; unfold matAdj cConj; apply Prod.ext <;> ring
  have htrZZ : matTr 2 (matMul 2 (fun _ _ : Fin 2 => (0, 0)) (fun _ _ : Fin 2 => (0, 0))) = (0, 0) := by
    unfold matTr matMul; rw [finSumC_two, finSumC_two]
    unfold cAdd cMul; apply Prod.ext <;> ring
  have htrI : matTr 2 (matId 2) = (2, 0) := by
    rw [matTr_id 2]; push_cast; rfl
  have htrII : matTr 2 (matMul 2 (matId 2) (matId 2)) = (2, 0) := by
    rw [matMul_id_left, htrI]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j
    revert j; refine fin2_elim ?_ ?_ <;>
    (revert i; refine fin2_elim ?_ ?_) <;>
    (unfold matAdj unstableDiag2 cConj; simp)
  · unfold chern1Sq; rw [htrU, hadjZ, htrZ]; unfold cSub cMul; apply Prod.ext <;> ring
  · unfold bogomolovDisc chern2 chern1Sq
    rw [htrU, htrUU, hadjZ, htrZ, htrZZ]
    unfold cSub cMul; push_cast; ring
  · funext i j
    revert j; refine fin2_elim ?_ ?_ <;>
    (revert i; refine fin2_elim ?_ ?_) <;>
    (unfold matAdj matId cConj; simp)
  · funext i j
    unfold matAdd matScale matId cAdd cMul
    by_cases hij : i = j
    · rw [if_pos hij]; apply Prod.ext <;> ring
    · rw [if_neg hij]; apply Prod.ext <;> ring
  · unfold chern1Sq; rw [htrI, hadjZ, htrZ]; unfold cSub cMul; apply Prod.ext <;> ring
  · unfold chern2; rw [htrI, htrII, hadjZ, htrZ, htrZZ]; unfold cSub cMul; apply Prod.ext <;> ring
  · unfold bogomolovDisc chern2 chern1Sq
    rw [htrI, htrII, hadjZ, htrZ, htrZZ]
    unfold cSub cMul; apply Prod.ext <;> ring

end OMA.P_mo_139026

theorem OMA.solution : type_of% @OMA.S_mo_139026.main :=
  ⟨OMA.P_mo_139026.part1_proof, OMA.P_mo_139026.part2_proof,
   OMA.P_mo_139026.part3_proof, OMA.P_mo_139026.part4_proof⟩
