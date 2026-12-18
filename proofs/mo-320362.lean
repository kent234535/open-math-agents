import OMAStatements.S_mo_320362

open OMA.S_mo_320362

noncomputable section

universe u

/-! ### Part 1: Algebraic properties of the first Arens product, `evalBidual`, and `extChar` -/

private theorem evalBidual_apply {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (a : A) (f : StrongDual ℂ A) :
    (evalBidual A a).toDual f = f a := rfl

private theorem leftDualAct_mul {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (f : StrongDual ℂ A) (a b : A) :
    leftDualAct (leftDualAct f a) b = leftDualAct f (a * b) := by
  ext c
  change f (a * (b * c)) = f ((a * b) * c)
  rw [mul_assoc]

private theorem bidualAct_leftDualAct {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (G : Bidual A) (f : StrongDual ℂ A) (a : A) :
    leftDualAct (bidualAct G f) a = bidualAct G (leftDualAct f a) := by
  ext b
  change G.toDual (leftDualAct f (a * b)) = G.toDual (leftDualAct (leftDualAct f a) b)
  rw [leftDualAct_mul]

private theorem bidualAct_arensMul {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (F G : Bidual A) (f : StrongDual ℂ A) :
    bidualAct (arensMul F G) f = bidualAct F (bidualAct G f) := by
  ext a
  change F.toDual (bidualAct G (leftDualAct f a)) = F.toDual (leftDualAct (bidualAct G f) a)
  rw [bidualAct_leftDualAct]

private theorem arensMulCLM_assoc {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (F G H : Bidual A) :
    arensMulCLM A (arensMulCLM A F G) H = arensMulCLM A F (arensMulCLM A G H) := by
  change (arensMul (arensMul F G) H).toDual = (arensMul F (arensMul G H)).toDual
  ext f
  change F.toDual (bidualAct G (bidualAct H f)) = F.toDual (bidualAct (arensMul G H) f)
  rw [bidualAct_arensMul]

private theorem arensMulCLM_evalBidual {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (a b : A) :
    arensMulCLM A (evalBidual A a) (evalBidual A b) = evalBidual A (a * b) := by
  change (arensMul (evalBidual A a) (evalBidual A b)).toDual = (evalBidual A (a * b)).toDual
  ext f
  change (evalBidual A a).toDual (bidualAct (evalBidual A b) f) = f (a * b)
  rfl

private theorem extChar_evalBidual {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χ : ContinuousChar A) (a : A) :
    extChar χ (evalBidual A a) = χ.toCLM a := rfl

private theorem extChar_arensMulCLM {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χ : ContinuousChar A) (F G : Bidual A) :
    extChar χ (arensMulCLM A F G) = extChar χ F * extChar χ G := by
  have h1 : ∀ a : A, leftDualAct χ.toCLM a = χ.toCLM a • χ.toCLM := by
    intro a; ext b
    change χ.toCLM (a * b) = χ.toCLM a * χ.toCLM b
    exact χ.map_mul' a b
  have h2 : bidualAct G χ.toCLM = G.toDual χ.toCLM • χ.toCLM := by
    ext a
    change G.toDual (leftDualAct χ.toCLM a) = G.toDual χ.toCLM * χ.toCLM a
    rw [h1 a, map_smul, smul_eq_mul, mul_comm]
  change F.toDual (bidualAct G χ.toCLM) = F.toDual χ.toCLM * G.toDual χ.toCLM
  rw [h2, map_smul, smul_eq_mul, mul_comm]

/-! ### Part 2: Cochain complex identity `δ^{n+1} ∘ δ^n = 0` -/

private def faceTerm {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) {n : ℕ}
    (φ : Cochain B n) (j : Fin (n + 2)) (x : Fin (n + 1) → B) : ℂ :=
  if h0 : j.1 = 0 then χL (x 0) * φ.toCMM (Fin.tail x)
  else if hlast : j.1 = n + 1 then φ.toCMM (Fin.init x) * χR (x (Fin.last n))
  else φ.toCMM (mergeVec mul ⟨j.1 - 1, by omega⟩ x)

private theorem hochschildDiff_eq_sum_faceTerm {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) {n : ℕ}
    (φ : Cochain B n) (x : Fin (n + 1) → B) :
    (hochschildDiff mul χL χR n φ).toCMM x =
      ∑ j : Fin (n + 2), (-1 : ℂ) ^ j.1 * faceTerm mul χL χR φ j x := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (-1 : ℂ) ^ (0 : Fin (n + 2)).1 * faceTerm mul χL χR φ 0 x =
      χL (x 0) * φ.toCMM (Fin.tail x) := by
    simp [faceTerm]
  have hlast : (-1 : ℂ) ^ (Fin.last n).succ.1 * faceTerm mul χL χR φ (Fin.last n).succ x =
      (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init x) * χR (x (Fin.last n)) := by
    simp [faceTerm, mul_assoc]
  have hmid :
      ∑ i : Fin n, (-1 : ℂ) ^ i.castSucc.succ.1 * faceTerm mul χL χR φ i.castSucc.succ x =
      ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hne1 : i.castSucc.succ.1 ≠ 0 := by simp
    have hne2 : i.castSucc.succ.1 ≠ n + 1 := by simp; omega
    simp only [faceTerm, dif_neg hne1, dif_neg hne2]
    have hfin : (⟨i.castSucc.succ.1 - 1, by simp⟩ : Fin n) = i := Fin.ext (by simp)
    rw [hfin]
    rfl
  rw [h0, hlast, hmid]
  change χL (x 0) * φ.toCMM (Fin.tail x)
      + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)
      + (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init x) * χR (x (Fin.last n)) = _
  ring

private def faceTerm2 {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) {n : ℕ}
    (φ : Cochain B n) (a : Fin (n + 3)) (b : Fin (n + 2)) (x : Fin (n + 2) → B) : ℂ :=
  if h0 : a.1 = 0 then χL (x 0) * faceTerm mul χL χR φ b (Fin.tail x)
  else if hlast : a.1 = n + 2 then faceTerm mul χL χR φ b (Fin.init x) * χR (x (Fin.last (n + 1)))
  else faceTerm mul χL χR φ b (mergeVec mul ⟨a.1 - 1, by omega⟩ x)

private theorem hochschildDiff_comp_apply {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) {n : ℕ}
    (φ : Cochain B n) (x : Fin (n + 2) → B) :
    (hochschildDiff mul χL χR (n + 1) (hochschildDiff mul χL χR n φ)).toCMM x =
      ∑ a : Fin (n + 3), ∑ b : Fin (n + 2),
        (-1 : ℂ) ^ (a.1 + b.1) * faceTerm2 mul χL χR φ a b x := by
  rw [hochschildDiff_eq_sum_faceTerm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold faceTerm faceTerm2
  split_ifs with h0 hlast
  · rw [hochschildDiff_eq_sum_faceTerm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [pow_add]; ring
  · rw [hochschildDiff_eq_sum_faceTerm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [pow_add]; ring
  · rw [hochschildDiff_eq_sum_faceTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [pow_add]; ring

private theorem mergeVec_tail {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) {n : ℕ} (j : Fin n) (x : Fin (n + 2) → B) :
    mergeVec mul j (Fin.tail x) = Fin.tail (mergeVec mul j.succ x) := by
  ext k
  unfold mergeVec Fin.tail
  dsimp only [Fin.val_succ]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rfl
  · omega
  · omega
  · omega
  · rfl
  · omega
  · omega
  · omega
  · rfl

private theorem mergeVec_init {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) {n : ℕ} (j : Fin n) (x : Fin (n + 2) → B) :
    mergeVec mul j (Fin.init x) = Fin.init (mergeVec mul j.castSucc x) := by
  ext k
  unfold mergeVec Fin.init
  dsimp only [Fin.val_castSucc]
  split_ifs
  · rfl
  · exact congrArg₂ (fun u v => mul u v)
      (congrArg x (Fin.ext (by simp))) (congrArg x (Fin.ext (by simp)))
  · exact congrArg x (Fin.ext (by simp))

private theorem mergeVec_mergeVec_of_lt {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) {n : ℕ} (i : Fin n) (j : Fin (n + 1)) (hlt : i.1 + 1 < j.1)
    (x : Fin (n + 2) → B) :
    mergeVec mul ⟨j.1 - 1, by omega⟩ (mergeVec mul i.castSucc x) =
      mergeVec mul i (mergeVec mul j x) := by
  ext k
  unfold mergeVec
  dsimp only
  by_cases h1 : k.1 < i.1
  · have h2 : k.1 < j.1 - 1 := by omega
    have h3 : k.castSucc.1 < i.castSucc.1 := by simp; omega
    have h4 : k.castSucc.1 < j.1 := by simp; omega
    rw [if_pos h2, if_pos h3, if_pos h1, if_pos h4]
  · by_cases h2 : k.1 = i.1
    · have hltj : k.1 < j.1 - 1 := by omega
      have hci : k.castSucc.1 = i.castSucc.1 := by simp [h2]
      have hlt1 : ¬ k.castSucc.1 < i.castSucc.1 := by omega
      have hlt2 : i.castSucc.1 < j.1 := by simp; omega
      have hlt3 : i.succ.1 < j.1 := by simp; omega
      rw [if_pos hltj, if_neg hlt1, if_pos hci, if_neg h1, if_pos h2,
          if_pos hlt2, if_pos hlt3]
      exact congrArg₂ (fun u v => mul u v)
        (congrArg x (Fin.ext (by simp))) (congrArg x (Fin.ext (by simp)))
    · by_cases hkj : k.1 < j.1 - 1
      · have hnot1 : ¬ k.castSucc.1 < i.castSucc.1 := by simp; omega
        have hne1 : k.castSucc.1 ≠ i.castSucc.1 := by simp; omega
        have hlt2 : k.succ.1 < j.1 := by simp; omega
        rw [if_pos hkj, if_neg hnot1, if_neg hne1, if_neg h1, if_neg h2, if_pos hlt2]
        exact congrArg x (Fin.ext (by simp))
      · by_cases hkjeq : k.1 = j.1 - 1
        · have hnot1 : ¬ (⟨j.1 - 1, by omega⟩ : Fin n).castSucc.1 < i.castSucc.1 := by simp; omega
          have hne1 : (⟨j.1 - 1, by omega⟩ : Fin n).castSucc.1 ≠ i.castSucc.1 := by simp; omega
          have hnot2 : ¬ (⟨j.1 - 1, by omega⟩ : Fin n).succ.1 < i.castSucc.1 := by simp; omega
          have hne2 : (⟨j.1 - 1, by omega⟩ : Fin n).succ.1 ≠ i.castSucc.1 := by simp; omega
          have hnot3 : ¬ k.succ.1 < j.1 := by simp; omega
          have heq3 : k.succ.1 = j.1 := by simp; omega
          rw [if_neg hkj, if_pos hkjeq, if_neg hnot1, if_neg hne1, if_neg hnot2, if_neg hne2,
              if_neg h1, if_neg h2, if_neg hnot3, if_pos heq3]
          exact congrArg₂ (fun u v => mul u v)
            (congrArg x (Fin.ext (by dsimp; omega)))
            (congrArg x (Fin.ext (by dsimp; omega)))
        · have hnot1 : ¬ k.succ.1 < i.castSucc.1 := by simp; omega
          have hne1 : k.succ.1 ≠ i.castSucc.1 := by simp; omega
          have hnot2 : ¬ k.succ.1 < j.1 := by simp; omega
          have hne2 : k.succ.1 ≠ j.1 := by simp; omega
          rw [if_neg hkj, if_neg hkjeq, if_neg hnot1, if_neg hne1, if_neg h1, if_neg h2,
              if_neg hnot2, if_neg hne2]

private theorem mergeVec_mergeVec_eq {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B)
    (hmul : ∀ a b c : B, mul (mul a b) c = mul a (mul b c))
    {n : ℕ} (i : Fin n) (x : Fin (n + 2) → B) :
    mergeVec mul i (mergeVec mul i.castSucc x) =
      mergeVec mul i (mergeVec mul i.succ x) := by
  ext k
  unfold mergeVec
  by_cases h1 : k.1 < i.1
  · have h2 : k.castSucc.1 < i.castSucc.1 := by simp; omega
    have h3 : k.castSucc.1 < i.succ.1 := by simp; omega
    simp only [h1, h2, h3, ↓reduceIte]
  · by_cases h2 : k.1 = i.1
    · have hnot2 : ¬ i.succ.1 < i.castSucc.1 := by simp
      have hne2 : i.succ.1 ≠ i.castSucc.1 := by simp
      have hlt3 : i.castSucc.1 < i.succ.1 := by simp
      simp only [h2, lt_irrefl, hnot2, hne2, hlt3, ↓reduceIte]
      have hx2 : x i.castSucc.succ = x i.succ.castSucc := congrArg x (Fin.ext (by simp))
      rw [hx2]
      exact hmul (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ)
    · have hnot1 : ¬ k.succ.1 < i.castSucc.1 := by simp; omega
      have hne1 : k.succ.1 ≠ i.castSucc.1 := by simp; omega
      have hnot2 : ¬ k.succ.1 < i.succ.1 := by simp; omega
      have hne2 : k.succ.1 ≠ i.succ.1 := by simp; omega
      simp only [h1, h2, hnot1, hne1, hnot2, hne2, ↓reduceIte]

private theorem faceTerm2_symm {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B)
    (hmul : ∀ a b c : B, mul (mul a b) c = mul a (mul b c))
    (hL : ∀ a b : B, χL (mul a b) = χL a * χL b)
    (hR : ∀ a b : B, χR (mul a b) = χR a * χR b)
    {n : ℕ} (φ : Cochain B n) (a : Fin (n + 3)) (b : Fin (n + 2))
    (hle : a.1 ≤ b.1) (x : Fin (n + 2) → B) :
    faceTerm2 mul χL χR φ a b x = faceTerm2 mul χL χR φ b.succ ⟨a.1, by omega⟩ x := by
  by_cases ha0 : a.1 = 0
  · by_cases hb0 : b.1 = 0
    · unfold faceTerm2 faceTerm
      have hbs0 : b.succ.1 ≠ 0 := by simp
      have hbsn : b.succ.1 ≠ n + 2 := by simp; omega
      rw [dif_pos ha0, dif_pos hb0, dif_neg hbs0, dif_neg hbsn, dif_pos ha0]
      have h0 : mergeVec mul ⟨b.succ.1 - 1, by omega⟩ x 0 = mul (x 0) (x 1) := by
        unfold mergeVec
        have hlt : ¬ (0 : Fin (n + 1)).1 < b.succ.1 - 1 := by simp [hb0]
        have heq : (0 : Fin (n + 1)).1 = b.succ.1 - 1 := by simp [hb0]
        rw [if_neg hlt, if_pos heq]
        exact congrArg₂ (fun u v => mul u v)
          (congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_zero, Fin.val_succ]; omega)))
          (congrArg x (Fin.ext (by simp [hb0])))
      have htail : Fin.tail (mergeVec mul ⟨b.succ.1 - 1, by omega⟩ x) = Fin.tail (Fin.tail x) := by
        ext k
        unfold Fin.tail mergeVec
        have hlt : ¬ k.succ.1 < b.succ.1 - 1 := by simp [hb0]
        have hne : k.succ.1 ≠ b.succ.1 - 1 := by simp [hb0]
        rw [if_neg hlt, if_neg hne]
      rw [h0, htail, hL, mul_assoc]
      rfl
    · by_cases hbn : b.1 = n + 1
      · unfold faceTerm2 faceTerm
        have hbs0 : b.succ.1 ≠ 0 := by simp
        have hbsn : b.succ.1 = n + 2 := by simp [hbn]
        rw [dif_pos ha0, dif_neg hb0, dif_pos hbn, dif_neg hbs0, dif_pos hbsn, dif_pos ha0]
        have hti : Fin.init (Fin.tail x) = Fin.tail (Fin.init x) := by ext k; rfl
        rw [hti, mul_assoc]
        rfl
      · unfold faceTerm2 faceTerm
        have hbs0 : b.succ.1 ≠ 0 := by simp
        have hbsn : b.succ.1 ≠ n + 2 := by simp; omega
        rw [dif_pos ha0, dif_neg hb0, dif_neg hbn, dif_neg hbs0, dif_neg hbsn, dif_pos ha0]
        have h0 : mergeVec mul ⟨b.succ.1 - 1, by omega⟩ x 0 = x 0 := by
          unfold mergeVec
          have hlt : (0 : Fin (n + 1)).1 < b.succ.1 - 1 := by
            simp only [Fin.val_zero, Fin.val_succ]; omega
          rw [if_pos hlt]; rfl
        have htail : Fin.tail (mergeVec mul ⟨b.succ.1 - 1, by omega⟩ x) =
            mergeVec mul ⟨b.1 - 1, by omega⟩ (Fin.tail x) := by
          have hfin : (⟨b.succ.1 - 1, by omega⟩ : Fin (n + 1)) = (⟨b.1 - 1, by omega⟩ : Fin n).succ :=
            Fin.ext (by simp; omega)
          rw [hfin, mergeVec_tail]
        rw [h0, htail]
  · by_cases hbn : b.1 = n + 1
    · by_cases han : a.1 = n + 1
      · unfold faceTerm2 faceTerm
        have han2 : a.1 ≠ n + 2 := by omega
        have hbs0 : b.succ.1 ≠ 0 := by simp
        have hbsn : b.succ.1 = n + 2 := by simp [hbn]
        rw [dif_neg ha0, dif_neg han2, dif_neg (by omega : b.1 ≠ 0), dif_pos hbn,
            dif_neg hbs0, dif_pos hbsn, dif_neg ha0, dif_pos han]
        have hlast : mergeVec mul ⟨a.1 - 1, by omega⟩ x (Fin.last n) =
            mul (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) := by
          unfold mergeVec
          have hnot : ¬ (Fin.last n).1 < a.1 - 1 := by simp [han]
          have heq : (Fin.last n).1 = a.1 - 1 := by simp [han]
          rw [if_neg hnot, if_pos heq]
          exact congrArg₂ (fun u v => mul u v)
            (congrArg x (Fin.ext (by dsimp; omega)))
            (congrArg x (Fin.ext (by dsimp; omega)))
        have hinit : Fin.init (mergeVec mul ⟨a.1 - 1, by omega⟩ x) = Fin.init (Fin.init x) := by
          ext k
          unfold Fin.init mergeVec
          have hlt : k.castSucc.1 < a.1 - 1 := by simp [han]
          rw [if_pos hlt]
        rw [hlast, hinit, hR, mul_assoc]
        rfl
      · unfold faceTerm2 faceTerm
        have han2 : a.1 ≠ n + 2 := by omega
        have hbs0 : b.succ.1 ≠ 0 := by simp
        have hbsn : b.succ.1 = n + 2 := by simp [hbn]
        rw [dif_neg ha0, dif_neg han2, dif_neg (by omega : b.1 ≠ 0), dif_pos hbn,
            dif_neg hbs0, dif_pos hbsn, dif_neg ha0, dif_neg han]
        have hlast : mergeVec mul ⟨a.1 - 1, by omega⟩ x (Fin.last n) = x (Fin.last (n + 1)) := by
          unfold mergeVec
          have hnot : ¬ (Fin.last n).1 < a.1 - 1 := by simp; omega
          have hne : (Fin.last n).1 ≠ a.1 - 1 := by simp; omega
          rw [if_neg hnot, if_neg hne]
          exact congrArg x (Fin.ext (by simp))
        have hinit : Fin.init (mergeVec mul ⟨a.1 - 1, by omega⟩ x) =
            mergeVec mul ⟨a.1 - 1, by omega⟩ (Fin.init x) := by
          have hfin : (⟨a.1 - 1, by omega⟩ : Fin (n + 1)) = (⟨a.1 - 1, by omega⟩ : Fin n).castSucc :=
            Fin.ext rfl
          rw [hfin, mergeVec_init]
        rw [hlast, hinit]
    · unfold faceTerm2 faceTerm
      have han2 : a.1 ≠ n + 2 := by omega
      have hb0 : b.1 ≠ 0 := by omega
      have hbs0 : b.succ.1 ≠ 0 := by simp
      have hbsn : b.succ.1 ≠ n + 2 := by simp; omega
      have han1 : a.1 ≠ n + 1 := by omega
      rw [dif_neg ha0, dif_neg han2, dif_neg hb0, dif_neg hbn,
          dif_neg hbs0, dif_neg hbsn, dif_neg ha0, dif_neg han1]
      by_cases hab : a.1 = b.1
      · have hi : (⟨b.1 - 1, by omega⟩ : Fin n) = ⟨a.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h1 : (⟨a.1 - 1, by omega⟩ : Fin (n + 1)) = (⟨a.1 - 1, by omega⟩ : Fin n).castSucc :=
          Fin.ext rfl
        have h2 : (⟨b.succ.1 - 1, by omega⟩ : Fin (n + 1)) = (⟨a.1 - 1, by omega⟩ : Fin n).succ :=
          Fin.ext (by simp; omega)
        rw [hi, h1, h2, mergeVec_mergeVec_eq mul hmul]
      · have hlt : (⟨a.1 - 1, by omega⟩ : Fin n).1 + 1 < (⟨b.succ.1 - 1, by omega⟩ : Fin (n + 1)).1 := by
          simp [Fin.val_succ]; omega
        have h1 : (⟨a.1 - 1, by omega⟩ : Fin (n + 1)) = (⟨a.1 - 1, by omega⟩ : Fin n).castSucc :=
          Fin.ext rfl
        have h2 : (⟨b.1 - 1, by omega⟩ : Fin n) =
            ⟨(⟨b.succ.1 - 1, by omega⟩ : Fin (n + 1)).1 - 1, by simp; omega⟩ :=
          Fin.ext (by simp)
        rw [h1, h2, mergeVec_mergeVec_of_lt mul ⟨a.1 - 1, by omega⟩ ⟨b.succ.1 - 1, by omega⟩ hlt]

private theorem hochschildDiff_comp_eq_zero {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B)
    (hmul : ∀ a b c : B, mul (mul a b) c = mul a (mul b c))
    (hL : ∀ a b : B, χL (mul a b) = χL a * χL b)
    (hR : ∀ a b : B, χR (mul a b) = χR a * χR b)
    (n : ℕ) :
    (hochschildDiff mul χL χR (n + 1)).comp (hochschildDiff mul χL χR n) = 0 := by
  ext φ
  change ((hochschildDiff mul χL χR (n + 1) (hochschildDiff mul χL χR n φ)).toCMM :
    ContinuousMultilinearMap ℂ _ ℂ) = 0
  ext x
  change (hochschildDiff mul χL χR (n + 1) (hochschildDiff mul χL χR n φ)).toCMM x = 0
  rw [hochschildDiff_comp_apply]
  have hsplit :
      ∑ a : Fin (n + 3), ∑ b : Fin (n + 2),
        (-1 : ℂ) ^ (a.1 + b.1) * faceTerm2 mul χL χR φ a b x =
      ∑ p : Fin (n + 3) × Fin (n + 2),
        (-1 : ℂ) ^ (p.1.1 + p.2.1) * faceTerm2 mul χL χR φ p.1 p.2 x :=
    (Fintype.sum_prod_type
      (fun p : Fin (n + 3) × Fin (n + 2) =>
        (-1 : ℂ) ^ (p.1.1 + p.2.1) * faceTerm2 mul χL χR φ p.1 p.2 x)).symm
  rw [hsplit]
  let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ.filter (fun p => p.1.1 ≤ p.2.1)
  let T : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ.filter (fun p => ¬ p.1.1 ≤ p.2.1)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1)]
  have hbij :
      ∑ p ∈ T, (-1 : ℂ) ^ (p.1.1 + p.2.1) * faceTerm2 mul χL χR φ p.1 p.2 x =
      ∑ p ∈ S, -((-1 : ℂ) ^ (p.1.1 + p.2.1) * faceTerm2 mul χL χR φ p.1 p.2 x) := by
    refine Finset.sum_bij'
      (fun p hp => (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by
        have hlt : p.2.1 < p.1.1 := by
          have := (Finset.mem_filter.mp hp).2; omega
        omega⟩))
      (fun q hq => (q.2.succ, ⟨q.1.1, by
        have hle := (Finset.mem_filter.mp hq).2; omega⟩))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.1 < p.1.1 := by have := (Finset.mem_filter.mp hp).2; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro q hq
      have hle := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro p hp
      have hlt : p.2.1 < p.1.1 := by have := (Finset.mem_filter.mp hp).2; omega
      ext
      · dsimp; omega
      · rfl
    · intro q hq
      ext
      · rfl
      · dsimp
    · intro p hp
      have hlt : p.2.1 < p.1.1 := by have := (Finset.mem_filter.mp hp).2; omega
      have hle : (⟨p.2.1, by omega⟩ : Fin (n + 3)).1 ≤ (⟨p.1.1 - 1, by omega⟩ : Fin (n + 2)).1 := by
        dsimp; omega
      have hsymm := faceTerm2_symm mul χL χR hmul hL hR φ
        ⟨p.2.1, by omega⟩ ⟨p.1.1 - 1, by omega⟩ hle x
      have hp1 : (⟨p.1.1 - 1, by omega⟩ : Fin (n + 2)).succ = p.1 := Fin.ext (by simp; omega)
      have hp2 : (⟨(⟨p.2.1, by omega⟩ : Fin (n + 3)).1, by omega⟩ : Fin (n + 2)) = p.2 :=
        Fin.ext rfl
      rw [hp1, hp2] at hsymm
      rw [← hsymm]
      have hexp : p.1.1 + p.2.1 = (p.2.1 + (p.1.1 - 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-! ### Part 3: Restriction is a cochain map -/

private theorem restrictCochain_hochschildDiff {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) (Φ : Cochain (Bidual A) n) :
    restrictCochain A (n + 1) (hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) n Φ) =
      hochschildDiff (mulCLM A) χL.toCLM χR.toCLM n (restrictCochain A n Φ) := by
  change (restrictCochain A (n + 1) _).toCMM = (hochschildDiff _ _ _ _ _).toCMM
  ext x
  have hmerge : ∀ i : Fin n,
      mergeVec (arensMulCLM A) i (fun k => evalBidual A (x k)) =
        fun j => evalBidual A (mergeVec (mulCLM A) i x j) := by
    intro i; ext j
    unfold mergeVec
    split_ifs
    · rfl
    · exact arensMulCLM_evalBidual (x i.castSucc) (x i.succ)
    · rfl
  change extChar χL (evalBidual A (x 0)) * Φ.toCMM (Fin.tail (fun k => evalBidual A (x k)))
      + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * Φ.toCMM (mergeVec (arensMulCLM A) i (fun k => evalBidual A (x k)))
      + (-1 : ℂ) ^ (n + 1) * Φ.toCMM (Fin.init (fun k => evalBidual A (x k))) * extChar χR (evalBidual A (x (Fin.last n))) =
    χL.toCLM (x 0) * Φ.toCMM (fun j => evalBidual A (Fin.tail x j))
      + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * Φ.toCMM (fun j => evalBidual A (mergeVec (mulCLM A) i x j))
      + (-1 : ℂ) ^ (n + 1) * Φ.toCMM (fun j => evalBidual A (Fin.init x j)) * χR.toCLM (x (Fin.last n))
  simp only [extChar_evalBidual, hmerge]
  rfl

/-! ### Part 4: Iterated Arens extension `arensExtend` and weak*-continuity characterization -/

private def cochainCurry {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B] {m : ℕ}
    (φ : Cochain B (m + 1)) (a : B) : Cochain B m :=
  φ.toCMM.curryLeft a

private theorem cochainCurry_add_arg {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B] {m : ℕ}
    (φ : Cochain B (m + 1)) (a₁ a₂ : B) :
    cochainCurry φ (a₁ + a₂) = cochainCurry φ a₁ + cochainCurry φ a₂ := by
  change (φ.toCMM.curryLeft (a₁ + a₂) : ContinuousMultilinearMap ℂ (fun _ : Fin m => B) ℂ) =
    (φ.toCMM.curryLeft a₁ : ContinuousMultilinearMap ℂ (fun _ : Fin m => B) ℂ) +
    (φ.toCMM.curryLeft a₂ : ContinuousMultilinearMap ℂ (fun _ : Fin m => B) ℂ)
  rw [map_add]

private theorem cochainCurry_smul_arg {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B] {m : ℕ}
    (φ : Cochain B (m + 1)) (c : ℂ) (a : B) :
    cochainCurry φ (c • a) = c • cochainCurry φ a := by
  change (φ.toCMM.curryLeft (c • a) : ContinuousMultilinearMap ℂ (fun _ : Fin m => B) ℂ) =
    c • (φ.toCMM.curryLeft a : ContinuousMultilinearMap ℂ (fun _ : Fin m => B) ℂ)
  rw [map_smul]

private theorem cochainCurry_add_fun {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B] {m : ℕ}
    (φ₁ φ₂ : Cochain B (m + 1)) (a : B) :
    cochainCurry (φ₁ + φ₂) a = cochainCurry φ₁ a + cochainCurry φ₂ a := by
  change ((φ₁ + φ₂).toCMM.curryLeft a : ContinuousMultilinearMap ℂ (fun _ : Fin m => B) ℂ) =
    (φ₁.toCMM.curryLeft a : ContinuousMultilinearMap ℂ (fun _ : Fin m => B) ℂ) +
    (φ₂.toCMM.curryLeft a : ContinuousMultilinearMap ℂ (fun _ : Fin m => B) ℂ)
  ext y; rfl

private theorem cochainCurry_smul_fun {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B] {m : ℕ}
    (c : ℂ) (φ : Cochain B (m + 1)) (a : B) :
    cochainCurry (c • φ) a = c • cochainCurry φ a := by
  change ((c • φ).toCMM.curryLeft a : ContinuousMultilinearMap ℂ (fun _ : Fin m => B) ℂ) =
    c • (φ.toCMM.curryLeft a : ContinuousMultilinearMap ℂ (fun _ : Fin m => B) ℂ)
  ext y; rfl

private def arensSlice {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A] {m : ℕ}
    (E : Cochain A m →ₗ[ℂ] Cochain (Bidual A) m)
    (hnorm : ∀ ψ : Cochain A m, ‖(E ψ).toCMM‖ ≤ ‖ψ.toCMM‖)
    (φ : Cochain A (m + 1)) (y : Fin m → Bidual A) : StrongDual ℂ A :=
  LinearMap.mkContinuous
    ({ toFun := fun a => (E (cochainCurry φ a)).toCMM y
       map_add' := fun a₁ a₂ => by
         rw [cochainCurry_add_arg, map_add]; rfl
       map_smul' := fun c a => by
         rw [cochainCurry_smul_arg, map_smul]; rfl } : A →ₗ[ℂ] ℂ)
    (‖φ.toCMM‖ * ∏ j : Fin m, ‖y j‖)
    (fun a => by
      have h1 := (E (cochainCurry φ a)).toCMM.le_opNorm y
      have h2 := hnorm (cochainCurry φ a)
      have h3 : ‖(cochainCurry φ a).toCMM‖ ≤ ‖φ.toCMM‖ * ‖a‖ := by
        have hc := φ.toCMM.curryLeft.le_opNorm a
        rw [ContinuousMultilinearMap.curryLeft_norm] at hc
        exact hc
      have hprod_nn : 0 ≤ ∏ j : Fin m, ‖y j‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
      calc ‖(E (cochainCurry φ a)).toCMM y‖
          ≤ ‖(E (cochainCurry φ a)).toCMM‖ * ∏ j : Fin m, ‖y j‖ := h1
        _ ≤ ‖(cochainCurry φ a).toCMM‖ * ∏ j : Fin m, ‖y j‖ :=
            mul_le_mul_of_nonneg_right h2 hprod_nn
        _ ≤ (‖φ.toCMM‖ * ‖a‖) * ∏ j : Fin m, ‖y j‖ :=
            mul_le_mul_of_nonneg_right h3 hprod_nn
        _ = (‖φ.toCMM‖ * ∏ j : Fin m, ‖y j‖) * ‖a‖ := by ring)

private def arensExtendPack (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] :
    ∀ n : ℕ, { E : Cochain A n →ₗ[ℂ] Cochain (Bidual A) n //
               ∀ φ : Cochain A n, ‖(E φ).toCMM‖ ≤ ‖φ.toCMM‖ }
  | 0 =>
    ⟨{ toFun := fun φ =>
        (MultilinearMap.mkContinuous
          ({ toFun := fun _ => φ.toCMM Fin.elim0
             map_update_add' := fun _ k _ _ => Fin.elim0 k
             map_update_smul' := fun _ k _ _ => Fin.elim0 k } :
            MultilinearMap ℂ (fun _ : Fin 0 => Bidual A) ℂ)
          ‖φ.toCMM‖
          (fun _ => by
            have h := φ.toCMM.le_opNorm Fin.elim0
            simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h ⊢
            exact h) : Cochain (Bidual A) 0)
       map_add' := fun _ _ => by
         change (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
           (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) +
           (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ)
         ext x; rfl
       map_smul' := fun _ _ => by
         change (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
           _ • (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ)
         ext x; rfl },
     fun φ => MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) (fun _ => by
       have h := φ.toCMM.le_opNorm Fin.elim0
       simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h ⊢
       exact h)⟩
  | m + 1 =>
    let ih := arensExtendPack A m
    let E := ih.1
    let hnorm := ih.2
    ⟨{ toFun := fun φ =>
        (MultilinearMap.mkContinuous
          ({ toFun := fun x => (x 0).toDual (arensSlice E hnorm φ (Fin.tail x))
             map_update_add' := fun x k u v => by
               refine Fin.cases ?_ ?_ k
               · have htail0 : ∀ w, Fin.tail (Function.update x 0 w) = Fin.tail x := fun w => by
                   ext j; simp [Fin.tail]
                 simp only [Function.update_self, htail0]
                 rfl
               · intro j
                 have htail : ∀ w, Fin.tail (Function.update x j.succ w) =
                     Function.update (Fin.tail x) j w := fun w => by
                   ext i
                   by_cases hi : i = j
                   · subst hi; simp [Fin.tail]
                   · rw [Fin.tail, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                         Function.update_of_ne hi]; rfl
                 have hslice : arensSlice E hnorm φ (Function.update (Fin.tail x) j (u + v)) =
                     arensSlice E hnorm φ (Function.update (Fin.tail x) j u) +
                     arensSlice E hnorm φ (Function.update (Fin.tail x) j v) := by
                   ext a
                   exact (E (cochainCurry φ a)).toCMM.map_update_add (Fin.tail x) j u v
                 simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail, hslice,
                   map_add]
             map_update_smul' := fun x k c u => by
               refine Fin.cases ?_ ?_ k
               · have htail0 : ∀ w, Fin.tail (Function.update x 0 w) = Fin.tail x := fun w => by
                   ext j; simp [Fin.tail]
                 simp only [Function.update_self, htail0]
                 rfl
               · intro j
                 have htail : ∀ w, Fin.tail (Function.update x j.succ w) =
                     Function.update (Fin.tail x) j w := fun w => by
                   ext i
                   by_cases hi : i = j
                   · subst hi; simp [Fin.tail]
                   · rw [Fin.tail, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                         Function.update_of_ne hi]; rfl
                 have hslice : arensSlice E hnorm φ (Function.update (Fin.tail x) j (c • u)) =
                     c • arensSlice E hnorm φ (Function.update (Fin.tail x) j u) := by
                   ext a
                   exact (E (cochainCurry φ a)).toCMM.map_update_smul (Fin.tail x) j c u
                 simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail, hslice,
                   map_smul] } :
            MultilinearMap ℂ (fun _ : Fin (m + 1) => Bidual A) ℂ)
          ‖φ.toCMM‖
          (fun x => by
            have hsl : ‖arensSlice E hnorm φ (Fin.tail x)‖ ≤
                ‖φ.toCMM‖ * ∏ j : Fin m, ‖Fin.tail x j‖ :=
              LinearMap.mkContinuous_norm_le _
                (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))) _
            rw [Fin.prod_univ_succ]
            calc ‖(x 0).toDual (arensSlice E hnorm φ (Fin.tail x))‖
                ≤ ‖x 0‖ * ‖arensSlice E hnorm φ (Fin.tail x)‖ := (x 0).toDual.le_opNorm _
              _ ≤ ‖x 0‖ * (‖φ.toCMM‖ * ∏ j : Fin m, ‖x j.succ‖) :=
                  mul_le_mul_of_nonneg_left hsl (norm_nonneg _)
              _ = ‖φ.toCMM‖ * (‖x 0‖ * ∏ j : Fin m, ‖x j.succ‖) := by ring) :
          Cochain (Bidual A) (m + 1))
       map_add' := fun φ₁ φ₂ => by
         change (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
           (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) +
           (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ)
         ext x
         have hs : arensSlice E hnorm (φ₁ + φ₂) (Fin.tail x) =
             arensSlice E hnorm φ₁ (Fin.tail x) + arensSlice E hnorm φ₂ (Fin.tail x) := by
           ext a
           change (E (cochainCurry (φ₁ + φ₂) a)).toCMM (Fin.tail x) =
             (E (cochainCurry φ₁ a)).toCMM (Fin.tail x) +
             (E (cochainCurry φ₂ a)).toCMM (Fin.tail x)
           rw [cochainCurry_add_fun, map_add]; rfl
         change (x 0).toDual (arensSlice E hnorm (φ₁ + φ₂) (Fin.tail x)) =
           (x 0).toDual (arensSlice E hnorm φ₁ (Fin.tail x)) +
           (x 0).toDual (arensSlice E hnorm φ₂ (Fin.tail x))
         rw [hs, map_add]
       map_smul' := fun c φ => by
         change (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ) =
           c • (MultilinearMap.mkContinuous _ _ _ : ContinuousMultilinearMap ℂ _ ℂ)
         ext x
         have hs : arensSlice E hnorm (c • φ) (Fin.tail x) =
             c • arensSlice E hnorm φ (Fin.tail x) := by
           ext a
           change (E (cochainCurry (c • φ) a)).toCMM (Fin.tail x) =
             c * (E (cochainCurry φ a)).toCMM (Fin.tail x)
           rw [cochainCurry_smul_fun, map_smul]; rfl
         change (x 0).toDual (arensSlice E hnorm (c • φ) (Fin.tail x)) =
           c * (x 0).toDual (arensSlice E hnorm φ (Fin.tail x))
         rw [hs, map_smul, smul_eq_mul] },
     fun φ => MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) (fun x => by
       have hsl : ‖arensSlice E hnorm φ (Fin.tail x)‖ ≤
           ‖φ.toCMM‖ * ∏ j : Fin m, ‖Fin.tail x j‖ :=
         LinearMap.mkContinuous_norm_le _
           (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))) _
       rw [Fin.prod_univ_succ]
       calc ‖(x 0).toDual (arensSlice E hnorm φ (Fin.tail x))‖
           ≤ ‖x 0‖ * ‖arensSlice E hnorm φ (Fin.tail x)‖ := (x 0).toDual.le_opNorm _
         _ ≤ ‖x 0‖ * (‖φ.toCMM‖ * ∏ j : Fin m, ‖x j.succ‖) :=
             mul_le_mul_of_nonneg_left hsl (norm_nonneg _)
         _ = ‖φ.toCMM‖ * (‖x 0‖ * ∏ j : Fin m, ‖x j.succ‖) := by ring)⟩

private theorem hochschildDiff_apply {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mul : B →L[ℂ] B →L[ℂ] B) (χL χR : StrongDual ℂ B) (n : ℕ)
    (φ : Cochain B n) (x : Fin (n + 1) → B) :
    (hochschildDiff mul χL χR n φ).toCMM x =
      χL (x 0) * φ.toCMM (Fin.tail x)
      + ∑ i : Fin n, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec mul i x)
      + (-1 : ℂ) ^ (n + 1) * φ.toCMM (Fin.init x) * χR (x (Fin.last n)) := rfl

private theorem arensSlice_apply {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} (E : Cochain A m →ₗ[ℂ] Cochain (Bidual A) m)
    (hnorm : ∀ φ : Cochain A m, ‖(E φ).toCMM‖ ≤ ‖φ.toCMM‖)
    (φ : Cochain A (m + 1)) (y : Fin m → Bidual A) (a : A) :
    arensSlice E hnorm φ y a = (E (cochainCurry φ a)).toCMM y := rfl

private def arensExtend (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] (n : ℕ) :
    Cochain A n →ₗ[ℂ] Cochain (Bidual A) n :=
  (arensExtendPack A n).1

private theorem arensExtend_zero_apply {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (φ : Cochain A 0) (x : Fin 0 → Bidual A) :
    (arensExtend A 0 φ).toCMM x = φ.toCMM Fin.elim0 := by
  unfold arensExtend arensExtendPack
  rfl

private theorem arensExtend_succ_apply {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} (φ : Cochain A (m + 1)) (F : Bidual A) (y : Fin m → Bidual A) :
    (arensExtend A (m + 1) φ).toCMM (Fin.cons F y) =
      F.toDual (arensSlice (arensExtendPack A m).1 (arensExtendPack A m).2 φ y) := by
  unfold arensExtend
  dsimp only [arensExtendPack]
  let v : Fin (m + 1) → Bidual A := Fin.cons F y
  change (v 0).toDual
      (arensSlice (arensExtendPack A m).1 (arensExtendPack A m).2 φ (Fin.tail v)) = _
  simp only [v, Fin.cons_zero, Fin.tail_cons]

private theorem arensExtend_curryLeft_evalBidual {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} (φ : Cochain A (m + 1)) (a : A) :
    cochainCurry (arensExtend A (m + 1) φ) (evalBidual A a) =
      arensExtend A m (cochainCurry φ a) := by
  change (cochainCurry (arensExtend A (m + 1) φ) (evalBidual A a)).toCMM =
    (arensExtend A m (cochainCurry φ a)).toCMM
  ext y
  change (arensExtend A (m + 1) φ).toCMM (Fin.cons (evalBidual A a) y) = _
  rw [arensExtend_succ_apply]
  rfl

private theorem restrictCochain_arensExtend {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A] :
    ∀ (n : ℕ) (φ : Cochain A n), restrictCochain A n (arensExtend A n φ) = φ
  | 0, φ => by
    change (restrictCochain A 0 (arensExtend A 0 φ)).toCMM = φ.toCMM
    ext x
    have hx : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
    subst hx
    change (arensExtend A 0 φ).toCMM (fun k => evalBidual A (Fin.elim0 k)) = φ.toCMM Fin.elim0
    rw [arensExtend_zero_apply]
  | m + 1, φ => by
    change (restrictCochain A (m + 1) (arensExtend A (m + 1) φ)).toCMM = φ.toCMM
    ext x
    have hcons : (fun k : Fin (m + 1) => evalBidual A (x k)) =
        Fin.cons (evalBidual A (x 0)) (fun j : Fin m => evalBidual A (Fin.tail x j)) := by
      ext k; refine Fin.cases rfl (fun _ => rfl) k
    change (arensExtend A (m + 1) φ).toCMM (fun k => evalBidual A (x k)) = φ.toCMM x
    rw [hcons, arensExtend_succ_apply]
    change (restrictCochain A m (arensExtend A m (cochainCurry φ (x 0)))).toCMM (Fin.tail x) = φ.toCMM x
    rw [restrictCochain_arensExtend m (cochainCurry φ (x 0))]
    change φ.toCMM (Fin.cons (x 0) (Fin.tail x)) = φ.toCMM x
    rw [Fin.cons_self_tail]

private theorem isWeakStarCont_arensExtend {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A] :
    ∀ (n : ℕ) (φ : Cochain A n), IsWeakStarCont (arensExtend A n φ)
  | 0, _ => trivial
  | m + 1, φ => by
    refine ⟨fun y => ⟨arensSlice (arensExtendPack A m).1 (arensExtendPack A m).2 φ y,
      fun F => arensExtend_succ_apply φ F y⟩, fun a => ?_⟩
    change IsWeakStarCont (cochainCurry (arensExtend A (m + 1) φ) (evalBidual A a))
    rw [arensExtend_curryLeft_evalBidual]
    exact isWeakStarCont_arensExtend m (cochainCurry φ a)

private theorem arensExtend_restrictCochain_of_isWeakStarCont
    {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A] :
    ∀ {n : ℕ} {Φ : Cochain (Bidual A) n}, IsWeakStarCont Φ →
      arensExtend A n (restrictCochain A n Φ) = Φ
  | 0, Φ, _ => by
    change (arensExtend A 0 (restrictCochain A 0 Φ)).toCMM = Φ.toCMM
    ext x
    rw [arensExtend_zero_apply]
    change Φ.toCMM (fun k => evalBidual A (Fin.elim0 k)) = Φ.toCMM x
    congr 1; exact Subsingleton.elim _ _
  | m + 1, Φ, hΦ => by
    change (arensExtend A (m + 1) (restrictCochain A (m + 1) Φ)).toCMM = Φ.toCMM
    ext x
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    rw [hx, arensExtend_succ_apply]
    rcases hΦ.1 (Fin.tail x) with ⟨ψ, hψ⟩
    rw [hψ (x 0)]
    congr 1
    ext a
    change (arensExtend A m (cochainCurry (restrictCochain A (m + 1) Φ) a)).toCMM (Fin.tail x) = ψ a
    have hcur : cochainCurry (restrictCochain A (m + 1) Φ) a =
        restrictCochain A m (cochainCurry Φ (evalBidual A a)) := by
      change (cochainCurry (restrictCochain A (m + 1) Φ) a).toCMM =
        (restrictCochain A m (cochainCurry Φ (evalBidual A a))).toCMM
      ext b
      let v : Fin (m + 1) → A := Fin.cons a b
      change Φ.toCMM (fun k => evalBidual A (v k)) =
        Φ.toCMM (Fin.cons (evalBidual A a) (fun j => evalBidual A (b j)))
      congr 1; ext k; refine Fin.cases rfl (fun _ => rfl) k
    have hih : IsWeakStarCont (cochainCurry Φ (evalBidual A a)) := hΦ.2 a
    rw [hcur, arensExtend_restrictCochain_of_isWeakStarCont hih]
    change Φ.toCMM (Fin.cons (evalBidual A a) (Fin.tail x)) = ψ a
    rw [hψ (evalBidual A a), evalBidual_apply]

/-! ### Part 5: `arensExtend` commutes with `hochschildDiff` -/

private def leftMulFirst {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] {m : ℕ}
    (a : A) (φ : Cochain A (m + 1)) : Cochain A (m + 1) :=
  (MultilinearMap.mkContinuous
    ({ toFun := fun b => φ.toCMM (Fin.cons (a * b 0) (Fin.tail b))
       map_update_add' := fun b k u v => by
         refine Fin.cases ?_ ?_ k
         · have htail0 : ∀ w, Fin.tail (Function.update b 0 w) = Fin.tail b := fun w => by
             ext j; simp [Fin.tail]
           have hupd : ∀ w, Fin.cons (a * w) (Fin.tail b) =
               Function.update (Fin.cons (a * b 0) (Fin.tail b)) 0 (a * w) := fun w => by
             ext j; refine Fin.cases (by simp) (fun i => by simp) j
           rw [Function.update_self, Function.update_self, Function.update_self,
               htail0, htail0, htail0, hupd (u + v), hupd u, hupd v,
               mul_add, φ.toCMM.map_update_add]
         · intro j
           have htail : ∀ w, Fin.tail (Function.update b j.succ w) =
               Function.update (Fin.tail b) j w := fun w => by
             ext i
             by_cases hi : i = j
             · subst hi; simp [Fin.tail]
             · rw [Fin.tail, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                   Function.update_of_ne hi]; rfl
           have hupd : ∀ w, Fin.cons (a * b 0) (Function.update (Fin.tail b) j w) =
               Function.update (Fin.cons (a * b 0) (Fin.tail b)) j.succ w := fun w => by
             ext i
             refine Fin.cases ?_ (fun r => ?_) i
             · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero]
             · by_cases hr : r = j
               · subst hr; simp
               · simp [hr]
           rw [Function.update_of_ne (Fin.succ_ne_zero j).symm,
               Function.update_of_ne (Fin.succ_ne_zero j).symm,
               Function.update_of_ne (Fin.succ_ne_zero j).symm,
               htail, htail, htail, hupd, hupd, hupd, φ.toCMM.map_update_add]
       map_update_smul' := fun b k c u => by
         refine Fin.cases ?_ ?_ k
         · have htail0 : ∀ w, Fin.tail (Function.update b 0 w) = Fin.tail b := fun w => by
             ext j; simp [Fin.tail]
           have hupd : ∀ w, Fin.cons (a * w) (Fin.tail b) =
               Function.update (Fin.cons (a * b 0) (Fin.tail b)) 0 (a * w) := fun w => by
             ext j; refine Fin.cases (by simp) (fun i => by simp) j
           rw [Function.update_self, Function.update_self, htail0, htail0,
               hupd (c • u), hupd u, mul_smul_comm, φ.toCMM.map_update_smul]
         · intro j
           have htail : ∀ w, Fin.tail (Function.update b j.succ w) =
               Function.update (Fin.tail b) j w := fun w => by
             ext i
             by_cases hi : i = j
             · subst hi; simp [Fin.tail]
             · rw [Fin.tail, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                   Function.update_of_ne hi]; rfl
           have hupd : ∀ w, Fin.cons (a * b 0) (Function.update (Fin.tail b) j w) =
               Function.update (Fin.cons (a * b 0) (Fin.tail b)) j.succ w := fun w => by
             ext i
             refine Fin.cases ?_ (fun r => ?_) i
             · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero]
             · by_cases hr : r = j
               · subst hr; simp
               · simp [hr]
           rw [Function.update_of_ne (Fin.succ_ne_zero j).symm,
               Function.update_of_ne (Fin.succ_ne_zero j).symm,
               htail, htail, hupd, hupd, φ.toCMM.map_update_smul] } :
      MultilinearMap ℂ (fun _ : Fin (m + 1) => A) ℂ)
    (‖φ.toCMM‖ * ‖a‖)
    (fun b => by
      dsimp only [MultilinearMap.coe_mk]
      have h1 := φ.toCMM.le_opNorm (Fin.cons (a * b 0) (Fin.tail b))
      rw [Fin.prod_univ_succ] at h1
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ] at h1
      calc ‖φ.toCMM (Fin.cons (a * b 0) (Fin.tail b))‖
          ≤ ‖φ.toCMM‖ * (‖a * b 0‖ * ∏ j : Fin m, ‖b j.succ‖) := h1
        _ ≤ ‖φ.toCMM‖ * ((‖a‖ * ‖b 0‖) * ∏ j : Fin m, ‖b j.succ‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (norm_mul_le a (b 0))
                (Finset.prod_nonneg (fun _ _ => norm_nonneg _))) (norm_nonneg _)
        _ = ‖φ.toCMM‖ * ‖a‖ * (‖b 0‖ * ∏ j : Fin m, ‖b j.succ‖) := by ring) : Cochain A (m + 1))

private def leftCharFirst {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A] {m : ℕ}
    (χL : StrongDual ℂ A) (ψ : Cochain A m) : Cochain A (m + 1) :=
  (MultilinearMap.mkContinuous
    ({ toFun := fun b => χL (b 0) * ψ.toCMM (Fin.tail b)
       map_update_add' := fun b k u v => by
         refine Fin.cases ?_ ?_ k
         · have htail0 : ∀ w, Fin.tail (Function.update b 0 w) = Fin.tail b := fun w => by
             ext j; simp [Fin.tail]
           simp only [Function.update_self, htail0, map_add, add_mul]
         · intro j
           have htail : ∀ w, Fin.tail (Function.update b j.succ w) =
               Function.update (Fin.tail b) j w := fun w => by
             ext i
             by_cases hi : i = j
             · subst hi; simp [Fin.tail]
             · rw [Fin.tail, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                   Function.update_of_ne hi]; rfl
           simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail,
             ψ.toCMM.map_update_add, mul_add]
       map_update_smul' := fun b k c u => by
         refine Fin.cases ?_ ?_ k
         · have htail0 : ∀ w, Fin.tail (Function.update b 0 w) = Fin.tail b := fun w => by
             ext j; simp [Fin.tail]
           simp only [Function.update_self, htail0, map_smul, smul_eq_mul, mul_assoc]
         · intro j
           have htail : ∀ w, Fin.tail (Function.update b j.succ w) =
               Function.update (Fin.tail b) j w := fun w => by
             ext i
             by_cases hi : i = j
             · subst hi; simp [Fin.tail]
             · rw [Fin.tail, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)),
                   Function.update_of_ne hi]; rfl
           simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail,
             ψ.toCMM.map_update_smul, smul_eq_mul]
           ring } :
      MultilinearMap ℂ (fun _ : Fin (m + 1) => A) ℂ)
    (‖χL‖ * ‖ψ.toCMM‖)
    (fun b => by
      dsimp only [MultilinearMap.coe_mk]
      rw [norm_mul, Fin.prod_univ_succ]
      calc ‖χL (b 0)‖ * ‖ψ.toCMM (Fin.tail b)‖
          ≤ (‖χL‖ * ‖b 0‖) * (‖ψ.toCMM‖ * ∏ j : Fin m, ‖b j.succ‖) :=
            mul_le_mul (χL.le_opNorm _) (ψ.toCMM.le_opNorm _) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖χL‖ * ‖ψ.toCMM‖ * (‖b 0‖ * ∏ j : Fin m, ‖b j.succ‖) := by ring) : Cochain A (m + 1))

private theorem hochschildDiff_curryLeft_decomp {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : StrongDual ℂ A) {m : ℕ} (φ : Cochain A (m + 1)) (a : A) :
    cochainCurry (hochschildDiff (mulCLM A) χL χR (m + 1) φ) a =
      χL a • φ - leftMulFirst a φ -
        hochschildDiff (mulCLM A) χL χR m (cochainCurry φ a) +
        leftCharFirst χL (cochainCurry φ a) := by
  change (cochainCurry (hochschildDiff (mulCLM A) χL χR (m + 1) φ) a).toCMM =
    (χL a • φ - leftMulFirst a φ -
      hochschildDiff (mulCLM A) χL χR m (cochainCurry φ a) +
      leftCharFirst χL (cochainCurry φ a)).toCMM
  ext b
  let v : Fin (m + 2) → A := Fin.cons a b
  change χL (v 0) * φ.toCMM (Fin.tail v)
      + ∑ i : Fin (m + 1), (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec (mulCLM A) i v)
      + (-1 : ℂ) ^ (m + 2) * φ.toCMM (Fin.init v) * χR (v (Fin.last (m + 1))) =
    χL a * φ.toCMM b - φ.toCMM (Fin.cons (a * b 0) (Fin.tail b)) -
      (χL (b 0) * φ.toCMM (Fin.cons a (Fin.tail b))
        + ∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 1) * φ.toCMM (Fin.cons a (mergeVec (mulCLM A) j b))
        + (-1 : ℂ) ^ (m + 1) * φ.toCMM (Fin.cons a (Fin.init b)) * χR (b (Fin.last m))) +
      χL (b 0) * φ.toCMM (Fin.cons a (Fin.tail b))
  rw [Fin.sum_univ_succ]
  have hm0 : mergeVec (mulCLM A) 0 (Fin.cons a b) = Fin.cons (a * b 0) (Fin.tail b) := by
    ext k
    refine Fin.cases ?_ ?_ k
    · unfold mergeVec; simp [mulCLM]
    · intro j
      unfold mergeVec
      have h1 : ¬ j.succ.1 < (0 : Fin (m + 1)).1 := by simp
      have h2 : j.succ.1 ≠ (0 : Fin (m + 1)).1 := by simp
      rw [if_neg h1, if_neg h2]; rfl
  have hmsucc : ∀ j : Fin m,
      mergeVec (mulCLM A) j.succ (Fin.cons a b) = Fin.cons a (mergeVec (mulCLM A) j b) := by
    intro j; ext k
    refine Fin.cases ?_ ?_ k
    · unfold mergeVec; simp
    · intro r
      rw [Fin.cons_succ]
      unfold mergeVec
      have hcast : ∀ i : Fin m, (Fin.cons a b : Fin (m + 2) → A) i.succ.castSucc = b i.castSucc :=
        fun i => by
          have : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
          rw [this, Fin.cons_succ]
      by_cases h1 : r.1 < j.1
      · have h1' : r.succ.1 < j.succ.1 := by simp [h1]
        rw [if_pos h1', if_pos h1, hcast r]
      · by_cases h2 : r.1 = j.1
        · have h1' : ¬ r.succ.1 < j.succ.1 := by simp [h1]
          have h2' : r.succ.1 = j.succ.1 := by simp [h2]
          rw [if_neg h1', if_pos h2', if_neg h1, if_pos h2, hcast j, Fin.cons_succ]
        · have h1' : ¬ r.succ.1 < j.succ.1 := by simp [h1]
          have h2' : r.succ.1 ≠ j.succ.1 := by simp [h2]
          rw [if_neg h1', if_neg h2', if_neg h1, if_neg h2, Fin.cons_succ]
  have hinit : Fin.init (Fin.cons a b : Fin (m + 2) → A) = Fin.cons a (Fin.init b) := by
    ext k; refine Fin.cases rfl (fun _ => rfl) k
  have hlast : (Fin.cons a b : Fin (m + 2) → A) (Fin.last (m + 1)) = b (Fin.last m) := rfl
  have hsum :
      ∑ j : Fin m, (-1 : ℂ) ^ (j.succ.1 + 1) * φ.toCMM (mergeVec (mulCLM A) j.succ (Fin.cons a b)) =
      -(∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 1) * φ.toCMM (Fin.cons a (mergeVec (mulCLM A) j b))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hmsucc j, Fin.val_succ, pow_succ]
    ring
  simp only [v, Fin.cons_zero, Fin.tail_cons, hm0, hsum, hinit, hlast]
  have hpow1 : (-1 : ℂ) ^ ((0 : Fin (m + 1)).1 + 1) = -1 := by simp
  have hpow2 : (-1 : ℂ) ^ (m + 2) = -((-1 : ℂ) ^ (m + 1)) := by rw [pow_succ]; ring
  rw [hpow1, hpow2]
  ring

private theorem arensExtend_leftCharFirst {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} (χL : StrongDual ℂ A) (ψ : Cochain A m) (y : Fin (m + 1) → Bidual A) :
    (arensExtend A (m + 1) (leftCharFirst χL ψ)).toCMM y =
      (y 0).toDual χL * (arensExtend A m ψ).toCMM (Fin.tail y) := by
  have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
  conv_lhs => rw [hy]
  rw [arensExtend_succ_apply]
  have hs : arensSlice (arensExtendPack A m).1 (arensExtendPack A m).2
      (leftCharFirst χL ψ) (Fin.tail y) = ((arensExtend A m ψ).toCMM (Fin.tail y)) • χL := by
    ext b
    have hc : cochainCurry (leftCharFirst χL ψ) b = χL b • ψ := by
      change (cochainCurry (leftCharFirst χL ψ) b).toCMM = (χL b • ψ).toCMM
      ext z
      let v : Fin (m + 1) → A := Fin.cons b z
      change χL (v 0) * ψ.toCMM (Fin.tail v) = χL b * ψ.toCMM z
      simp [v]
    change (arensExtend A m (cochainCurry (leftCharFirst χL ψ) b)).toCMM (Fin.tail y) =
      (arensExtend A m ψ).toCMM (Fin.tail y) * χL b
    rw [hc, map_smul]
    change χL b * (arensExtend A m ψ).toCMM (Fin.tail y) = _
    ring
  rw [hs, map_smul, smul_eq_mul, mul_comm]

private theorem arensExtend_leftMulFirst {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    {m : ℕ} (a : A) (φ : Cochain A (m + 1)) (y : Fin (m + 1) → Bidual A) :
    (arensExtend A (m + 1) (leftMulFirst a φ)).toCMM y =
      bidualAct (y 0) (arensSlice (arensExtendPack A m).1 (arensExtendPack A m).2 φ (Fin.tail y)) a := by
  have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
  conv_lhs => rw [hy]
  rw [arensExtend_succ_apply]
  change (y 0).toDual _ = (y 0).toDual _
  apply congrArg (y 0).toDual
  ext b
  have hc : cochainCurry (leftMulFirst a φ) b = cochainCurry φ (a * b) := by
    change (cochainCurry (leftMulFirst a φ) b).toCMM = (cochainCurry φ (a * b)).toCMM
    ext z
    let v : Fin (m + 1) → A := Fin.cons b z
    change φ.toCMM (Fin.cons (a * v 0) (Fin.tail v)) = φ.toCMM (Fin.cons (a * b) z)
    simp [v]
  change (arensExtend A m (cochainCurry (leftMulFirst a φ) b)).toCMM (Fin.tail y) =
    (arensExtend A m (cochainCurry φ (a * b))).toCMM (Fin.tail y)
  rw [hc]

private theorem arensExtend_hochschildDiff {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) :
    ∀ (n : ℕ) (φ : Cochain A n),
      arensExtend A (n + 1) (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM n φ) =
        hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) n (arensExtend A n φ)
  | 0, φ => by
    change (arensExtend A 1 _).toCMM = (hochschildDiff _ _ _ 0 _).toCMM
    ext x
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    conv_lhs => rw [hx]
    rw [arensExtend_succ_apply]
    have hs : arensSlice (arensExtendPack A 0).1 (arensExtendPack A 0).2
        (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM 0 φ) (Fin.tail x) =
        φ.toCMM Fin.elim0 • χL.toCLM - φ.toCMM Fin.elim0 • χR.toCLM := by
      ext a
      change (arensExtend A 0 (cochainCurry (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM 0 φ) a)).toCMM
          (Fin.tail x) = φ.toCMM Fin.elim0 * χL.toCLM a - φ.toCMM Fin.elim0 * χR.toCLM a
      rw [arensExtend_zero_apply]
      let v : Fin 1 → A := Fin.cons a Fin.elim0
      change χL.toCLM (v 0) * φ.toCMM (Fin.tail v)
          + ∑ i : Fin 0, (-1 : ℂ) ^ (i.1 + 1) * φ.toCMM (mergeVec (mulCLM A) i v)
          + (-1 : ℂ) ^ 1 * φ.toCMM (Fin.init v) * χR.toCLM (v (Fin.last 0)) =
        φ.toCMM Fin.elim0 * χL.toCLM a - φ.toCMM Fin.elim0 * χR.toCLM a
      have hv0 : v 0 = a := rfl
      have hvl : v (Fin.last 0) = a := rfl
      have h1 : Fin.tail v = Fin.elim0 := Subsingleton.elim _ _
      have h2 : Fin.init v = Fin.elim0 := Subsingleton.elim _ _
      simp only [hv0, hvl, h1, h2, Finset.univ_eq_empty, Finset.sum_empty, add_zero, pow_one]
      ring
    rw [hs, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hochschildDiff_apply, arensExtend_zero_apply, arensExtend_zero_apply]
    have hxl : x (Fin.last 0) = x 0 := rfl
    simp only [hxl, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, pow_one]
    change φ.toCMM Fin.elim0 * (x 0).toDual χL.toCLM - φ.toCMM Fin.elim0 * (x 0).toDual χR.toCLM =
      (x 0).toDual χL.toCLM * φ.toCMM Fin.elim0 + -1 * φ.toCMM Fin.elim0 * (x 0).toDual χR.toCLM
    ring
  | m + 1, φ => by
    change (arensExtend A (m + 2) _).toCMM = (hochschildDiff _ _ _ (m + 1) _).toCMM
    ext x
    let F : Bidual A := x 0
    let y : Fin (m + 1) → Bidual A := Fin.tail x
    have hx : x = Fin.cons F y := (Fin.cons_self_tail x).symm
    rw [hx, arensExtend_succ_apply]
    let sl := arensSlice (arensExtendPack A m).1 (arensExtendPack A m).2 φ
    have hslice_eq :
        arensSlice (arensExtendPack A (m + 1)).1 (arensExtendPack A (m + 1)).2
          (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM (m + 1) φ) y =
        (arensExtend A (m + 1) φ).toCMM y • χL.toCLM
        - bidualAct (y 0) (sl (Fin.tail y))
        + ∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 2) • sl (mergeVec (arensMulCLM A) j y)
        + ((-1 : ℂ) ^ (m + 2) * extChar χR (y (Fin.last m))) • sl (Fin.init y) := by
      ext a
      change (arensExtend A (m + 1)
          (cochainCurry (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM (m + 1) φ) a)).toCMM y = _
      rw [hochschildDiff_curryLeft_decomp, map_add, map_sub, map_sub, map_smul]
      change χL.toCLM a * (arensExtend A (m + 1) φ).toCMM y
          - (arensExtend A (m + 1) (leftMulFirst a φ)).toCMM y
          - (arensExtend A (m + 1) (hochschildDiff (mulCLM A) χL.toCLM χR.toCLM m
              (cochainCurry φ a))).toCMM y
          + (arensExtend A (m + 1) (leftCharFirst χL.toCLM (cochainCurry φ a))).toCMM y = _
      rw [arensExtend_leftMulFirst, arensExtend_leftCharFirst,
          arensExtend_hochschildDiff χL χR m (cochainCurry φ a)]
      rw [hochschildDiff_apply]
      have hsl_eq : ∀ z : Fin m → Bidual A,
          (arensExtend A m (cochainCurry φ a)).toCMM z = sl z a := fun z =>
        (arensSlice_apply (arensExtendPack A m).1 (arensExtendPack A m).2 φ z a).symm
      have hchiL0 : extChar χL (y 0) = (y 0).toDual χL.toCLM := rfl
      simp only [hchiL0, hsl_eq]
      have hrhs :
          ((arensExtend A (m + 1) φ).toCMM y • χL.toCLM
            - bidualAct (y 0) (sl (Fin.tail y))
            + ∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 2) • sl (mergeVec (arensMulCLM A) j y)
            + ((-1 : ℂ) ^ (m + 2) * extChar χR (y (Fin.last m))) • sl (Fin.init y)) a =
          (arensExtend A (m + 1) φ).toCMM y * χL.toCLM a
            - bidualAct (y 0) (sl (Fin.tail y)) a
            + ∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 2) * sl (mergeVec (arensMulCLM A) j y) a
            + ((-1 : ℂ) ^ (m + 2) * extChar χR (y (Fin.last m))) * sl (Fin.init y) a := by
        simp [smul_eq_mul]
      rw [hrhs]
      have hnegsum :
          ∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 2) * sl (mergeVec (arensMulCLM A) j y) a =
          -(∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 1) * sl (mergeVec (arensMulCLM A) j y) a) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_succ]; ring
      have hpow : (-1 : ℂ) ^ (m + 2) = -((-1 : ℂ) ^ (m + 1)) := by rw [pow_succ]; ring
      rw [hnegsum, hpow]
      ring
    rw [hslice_eq, map_add, map_add, map_sub, map_smul, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [hochschildDiff_apply, Fin.sum_univ_succ]
    have hm0 : mergeVec (arensMulCLM A) 0 (Fin.cons F y) =
        Fin.cons (arensMul F (y 0)) (Fin.tail y) := by
      ext k
      refine Fin.cases ?_ ?_ k
      · unfold mergeVec; simp [arensMulCLM]
      · intro j
        unfold mergeVec
        have h1 : ¬ j.succ.1 < (0 : Fin (m + 1)).1 := by simp
        have h2 : j.succ.1 ≠ (0 : Fin (m + 1)).1 := by simp
        rw [if_neg h1, if_neg h2]; rfl
    have hmsucc : ∀ j : Fin m,
        mergeVec (arensMulCLM A) j.succ (Fin.cons F y) =
          Fin.cons F (mergeVec (arensMulCLM A) j y) := by
      intro j; ext k
      refine Fin.cases ?_ ?_ k
      · unfold mergeVec; simp
      · intro r
        rw [Fin.cons_succ]
        unfold mergeVec
        have hcast : ∀ i : Fin m,
            (Fin.cons F y : Fin (m + 2) → Bidual A) i.succ.castSucc = y i.castSucc :=
          fun i => by
            have : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
            rw [this, Fin.cons_succ]
        by_cases h1 : r.1 < j.1
        · have h1' : r.succ.1 < j.succ.1 := by simp [h1]
          rw [if_pos h1', if_pos h1, hcast r]
        · by_cases h2 : r.1 = j.1
          · have h1' : ¬ r.succ.1 < j.succ.1 := by simp [h1]
            have h2' : r.succ.1 = j.succ.1 := by simp [h2]
            rw [if_neg h1', if_pos h2', if_neg h1, if_pos h2, hcast j, Fin.cons_succ]
          · have h1' : ¬ r.succ.1 < j.succ.1 := by simp [h1]
            have h2' : r.succ.1 ≠ j.succ.1 := by simp [h2]
            rw [if_neg h1', if_neg h2', if_neg h1, if_neg h2, Fin.cons_succ]
    have hinit : Fin.init (Fin.cons F y : Fin (m + 2) → Bidual A) = Fin.cons F (Fin.init y) := by
      ext k; refine Fin.cases rfl (fun _ => rfl) k
    have hlast : (Fin.cons F y : Fin (m + 2) → Bidual A) (Fin.last (m + 1)) = y (Fin.last m) := rfl
    have hev0 : (arensExtend A (m + 1) φ).toCMM (mergeVec (arensMulCLM A) 0 (Fin.cons F y)) =
        F.toDual (bidualAct (y 0) (sl (Fin.tail y))) := by
      rw [hm0, arensExtend_succ_apply]; rfl
    have hevs : ∀ j : Fin m,
        (arensExtend A (m + 1) φ).toCMM (mergeVec (arensMulCLM A) j.succ (Fin.cons F y)) =
          F.toDual (sl (mergeVec (arensMulCLM A) j y)) := by
      intro j; rw [hmsucc j, arensExtend_succ_apply]
    have hevi : (arensExtend A (m + 1) φ).toCMM (Fin.init (Fin.cons F y : Fin (m + 2) → Bidual A)) =
        F.toDual (sl (Fin.init y)) := by
      rw [hinit, arensExtend_succ_apply]
    simp only [Fin.cons_zero, Fin.tail_cons, hev0, hevs, hevi, hlast]
    have hpow0 : (-1 : ℂ) ^ ((0 : Fin (m + 1)).1 + 1) = -1 := by simp
    rw [hpow0]
    have hsum_eq :
        ∑ j : Fin m, (-1 : ℂ) ^ (j.succ.1 + 1) * F.toDual (sl (mergeVec (arensMulCLM A) j y)) =
        ∑ j : Fin m, (-1 : ℂ) ^ (j.1 + 2) * F.toDual (sl (mergeVec (arensMulCLM A) j y)) :=
      Finset.sum_congr rfl (fun j _ => by rfl)
    rw [hsum_eq]
    have hFchi : extChar χL F = F.toDual χL.toCLM := rfl
    rw [hFchi]
    ring

/-! ### Part 6: Induced cohomology maps and main theorem -/

private def restrictCocycles {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) :
    HochschildCocycles (arensMulCLM A) (extChar χL) (extChar χR) n →ₗ[ℂ]
      HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n where
  toFun Φ := ⟨restrictCochain A n Φ.1, by
    change hochschildDiff (mulCLM A) χL.toCLM χR.toCLM n (restrictCochain A n Φ.1) = 0
    rw [← restrictCochain_hochschildDiff]
    have hΦ : hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) n Φ.1 = 0 := Φ.2
    rw [hΦ, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private def extendCocycles {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) :
    HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n →ₗ[ℂ]
      HochschildCocycles (arensMulCLM A) (extChar χL) (extChar χR) n where
  toFun φ := ⟨arensExtend A n φ.1, by
    change hochschildDiff (arensMulCLM A) (extChar χL) (extChar χR) n (arensExtend A n φ.1) = 0
    rw [← arensExtend_hochschildDiff]
    have hφ : hochschildDiff (mulCLM A) χL.toCLM χR.toCLM n φ.1 = 0 := φ.2
    rw [hφ, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private def extendNormalCocycles {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) :
    HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n →ₗ[ℂ]
      NormalCocycles A χL χR n where
  toFun φ := ⟨arensExtend A n φ.1, ⟨(extendCocycles χL χR n φ).2, isWeakStarCont_arensExtend n φ.1⟩⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private def restrictNormalCocycles {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) :
    NormalCocycles A χL χR n →ₗ[ℂ]
      HochschildCocycles (mulCLM A) χL.toCLM χR.toCLM n where
  toFun Φ := restrictCocycles χL χR n ⟨Φ.1, Φ.2.1⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private def restrictCohomology {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) :
    HochschildCohomology (arensMulCLM A) (extChar χL) (extChar χR) n →ₗ[ℂ]
      HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n :=
  Submodule.mapQ
    (HochschildCoboundaries (arensMulCLM A) (extChar χL) (extChar χR) n)
    (HochschildCoboundaries (mulCLM A) χL.toCLM χR.toCLM n)
    (restrictCocycles χL χR n)
    (by
      cases n with
      | zero => exact bot_le
      | succ m =>
        intro Φ hΦ
        rcases hΦ with ⟨Ψ, hΨ⟩
        exact ⟨restrictCochain A m Ψ, by
          rw [← restrictCochain_hochschildDiff]
          exact congrArg (restrictCochain A (m + 1)) hΨ⟩)

private def extendCohomology {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) :
    HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n →ₗ[ℂ]
      HochschildCohomology (arensMulCLM A) (extChar χL) (extChar χR) n :=
  Submodule.mapQ
    (HochschildCoboundaries (mulCLM A) χL.toCLM χR.toCLM n)
    (HochschildCoboundaries (arensMulCLM A) (extChar χL) (extChar χR) n)
    (extendCocycles χL χR n)
    (by
      cases n with
      | zero => exact bot_le
      | succ m =>
        intro φ hφ
        rcases hφ with ⟨ψ, hψ⟩
        exact ⟨arensExtend A m ψ, by
          rw [← arensExtend_hochschildDiff]
          exact congrArg (arensExtend A (m + 1)) hψ⟩)

private def extendNormalCohomology {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) :
    HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n →ₗ[ℂ]
      NormalHochschildCohomology A χL χR n :=
  Submodule.mapQ
    (HochschildCoboundaries (mulCLM A) χL.toCLM χR.toCLM n)
    (NormalCoboundaries A χL χR n)
    (extendNormalCocycles χL χR n)
    (by
      cases n with
      | zero => exact bot_le
      | succ m =>
        intro φ hφ
        rcases hφ with ⟨ψ, hψ⟩
        exact ⟨arensExtend A m ψ, isWeakStarCont_arensExtend m ψ, by
          rw [← arensExtend_hochschildDiff]
          exact congrArg (arensExtend A (m + 1)) hψ⟩)

private def restrictNormalCohomology {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) :
    NormalHochschildCohomology A χL χR n →ₗ[ℂ]
      HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n :=
  Submodule.mapQ
    (NormalCoboundaries A χL χR n)
    (HochschildCoboundaries (mulCLM A) χL.toCLM χR.toCLM n)
    (restrictNormalCocycles χL χR n)
    (by
      cases n with
      | zero => exact bot_le
      | succ m =>
        intro Φ hΦ
        rcases hΦ with ⟨Ψ, _, hΨ⟩
        exact ⟨restrictCochain A m Ψ, by
          rw [← restrictCochain_hochschildDiff]
          exact congrArg (restrictCochain A (m + 1)) hΨ⟩)

private def normalCohomologyEquiv {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (χL χR : ContinuousChar A) (n : ℕ) :
    HochschildCohomology (mulCLM A) χL.toCLM χR.toCLM n ≃ₗ[ℂ]
      NormalHochschildCohomology A χL χR n :=
  { toLinearMap := extendNormalCohomology χL χR n
    invFun := restrictNormalCohomology χL χR n
    left_inv := fun c => by
      refine Submodule.Quotient.induction_on _ c (fun φ => ?_)
      change Submodule.Quotient.mk (restrictNormalCocycles χL χR n (extendNormalCocycles χL χR n φ)) =
        Submodule.Quotient.mk φ
      congr 1
      exact Subtype.ext (restrictCochain_arensExtend n φ.1)
    right_inv := fun c => by
      refine Submodule.Quotient.induction_on _ c (fun Φ => ?_)
      change Submodule.Quotient.mk (extendNormalCocycles χL χR n (restrictNormalCocycles χL χR n Φ)) =
        Submodule.Quotient.mk Φ
      congr 1
      exact Subtype.ext (arensExtend_restrictCochain_of_isWeakStarCont Φ.2.2) }

theorem OMA.solution : type_of% @OMA.S_mo_320362.main := by
  intro A _ _ _ _ _ χL χR n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hochschildDiff_comp_eq_zero (mulCLM A) χL.toCLM χR.toCLM
      (fun a b c => mul_assoc a b c) χL.map_mul' χR.map_mul' n
  · exact hochschildDiff_comp_eq_zero (arensMulCLM A) (extChar χL) (extChar χR)
      arensMulCLM_assoc (extChar_arensMulCLM χL) (extChar_arensMulCLM χR) n
  · intro Φ
    exact (restrictCocycles χL χR n Φ).2
  · refine ⟨extendCohomology χL χR n, restrictCohomology χL χR n, ?_, ?_⟩
    · intro Φ h
      rfl
    · intro c
      refine Submodule.Quotient.induction_on _ c (fun φ => ?_)
      change Submodule.Quotient.mk (restrictCocycles χL χR n (extendCocycles χL χR n φ)) =
        Submodule.Quotient.mk φ
      congr 1
      exact Subtype.ext (restrictCochain_arensExtend n φ.1)
  · refine ⟨normalCohomologyEquiv χL χR n, ?_⟩
    intro Φ h
    rfl

end
