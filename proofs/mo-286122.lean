import OMAStatements.S_mo_286122

namespace OMA.P_mo_286122

open OMA.S_mo_286122

/-! ## 1. Multivariate Polynomial Evaluation Algebra -/

private theorem evalMono_append {n : Nat} (x : Fin n → Int) :
    ∀ (m₁ m₂ : List (Fin n)), evalMono x (m₁ ++ m₂) = evalMono x m₁ * evalMono x m₂
  | [], m₂ => (Int.one_mul _).symm
  | k :: ks, m₂ => by
    simp only [List.cons_append, evalMono, evalMono_append x ks m₂, Int.mul_assoc]

private theorem polyEval_add {n : Nat} (x : Fin n → Int) :
    ∀ (p q : Poly n), polyEval (polyAdd p q) x = polyEval p x + polyEval q x
  | [], q => (Int.zero_add _).symm
  | (c, m) :: rest, q => by
    change c * evalMono x m + polyEval (polyAdd rest q) x =
      (c * evalMono x m + polyEval rest x) + polyEval q x
    rw [polyEval_add x rest q]
    omega

private theorem polyEval_neg {n : Nat} (x : Fin n → Int) :
    ∀ (p : Poly n), polyEval (polyNeg p) x = - polyEval p x
  | [] => rfl
  | (c, m) :: rest => by
    change (-c) * evalMono x m + polyEval (polyNeg rest) x =
      -(c * evalMono x m + polyEval rest x)
    rw [polyEval_neg x rest, Int.neg_mul]
    omega

private theorem polyEval_sub {n : Nat} (x : Fin n → Int) (p q : Poly n) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  unfold polySub
  rw [polyEval_add, polyEval_neg]
  omega

private theorem polyEval_mulTerm {n : Nat} (x : Fin n → Int) (t : Int × List (Fin n)) :
    ∀ (q : Poly n), polyEval (polyMulTerm t q) x = (t.1 * evalMono x t.2) * polyEval q x
  | [] => (Int.mul_zero _).symm
  | (c, m) :: rest => by
    change (t.1 * c) * evalMono x (t.2 ++ m) + polyEval (polyMulTerm t rest) x =
      (t.1 * evalMono x t.2) * (c * evalMono x m + polyEval rest x)
    rw [polyEval_mulTerm x t rest, evalMono_append, Int.mul_add]
    have hmul : (t.1 * c) * (evalMono x t.2 * evalMono x m) =
        (t.1 * evalMono x t.2) * (c * evalMono x m) := by
      rw [Int.mul_assoc, Int.mul_assoc]
      congr 1
      rw [← Int.mul_assoc c, Int.mul_comm c, Int.mul_assoc]
    rw [hmul]

private theorem polyEval_mul {n : Nat} (x : Fin n → Int) :
    ∀ (p q : Poly n), polyEval (polyMul p q) x = polyEval p x * polyEval q x
  | [], q => (Int.zero_mul _).symm
  | (c, m) :: rest, q => by
    change polyEval (polyAdd (polyMulTerm (c, m) q) (polyMul rest q)) x =
      (c * evalMono x m + polyEval rest x) * polyEval q x
    rw [polyEval_add, polyEval_mulTerm, polyEval_mul x rest q, Int.add_mul]

private theorem polyEval_root {n : Nat} (x : Fin n → Int) (a b : Fin n) :
    polyEval (polyRoot a b) x = x a - x b := by
  simp only [polyRoot, polyEval, evalMono]
  omega

/-! ## 2. Part 1: GKM Subalgebra, Functorial Pullback & Hessenberg Properties -/

private theorem gkm_const {n : Nat} (h : HessFunc n) (p : Poly n) :
    IsGKMClass h (fun _ => p) := by
  intro w i j _ _
  refine ⟨polyZero, fun x => ?_⟩
  rw [polyEval_sub]
  simp only [polyZero, polyEval]
  omega

private theorem gkm_ops {n : Nat} (h : HessFunc n) (σ τ : Perm n → Poly n)
    (hσ : IsGKMClass h σ) (hτ : IsGKMClass h τ) :
    IsGKMClass h (fun w => polyAdd (σ w) (τ w)) ∧
    IsGKMClass h (fun w => polySub (σ w) (τ w)) ∧
    IsGKMClass h (fun w => polyMul (σ w) (τ w)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w i j hij hji
    obtain ⟨q₁, hq₁⟩ := hσ w i j hij hji
    obtain ⟨q₂, hq₂⟩ := hτ w i j hij hji
    refine ⟨polyAdd q₁ q₂, fun x => ?_⟩
    rw [polyEval_sub, polyEval_add, polyEval_add, polyEval_add, Int.mul_add]
    have e1 := hq₁ x; rw [polyEval_sub] at e1
    have e2 := hq₂ x; rw [polyEval_sub] at e2
    omega
  · intro w i j hij hji
    obtain ⟨q₁, hq₁⟩ := hσ w i j hij hji
    obtain ⟨q₂, hq₂⟩ := hτ w i j hij hji
    refine ⟨polySub q₁ q₂, fun x => ?_⟩
    rw [polyEval_sub, polyEval_sub, polyEval_sub, polyEval_sub, Int.mul_sub]
    have e1 := hq₁ x; rw [polyEval_sub] at e1
    have e2 := hq₂ x; rw [polyEval_sub] at e2
    omega
  · intro w i j hij hji
    obtain ⟨q₁, hq₁⟩ := hσ w i j hij hji
    obtain ⟨q₂, hq₂⟩ := hτ w i j hij hji
    let w' := Perm.mulSwap w i j
    refine ⟨polyAdd (polyMul q₁ (τ w)) (polyMul (σ w') q₂), fun x => ?_⟩
    rw [polyEval_sub, polyEval_mul, polyEval_mul, polyEval_add, polyEval_mul, polyEval_mul, Int.mul_add]
    have e1 := hq₁ x; rw [polyEval_sub] at e1
    have e2 := hq₂ x; rw [polyEval_sub] at e2
    have h1 : (x (w.toFun i) - x (w.toFun j)) * (polyEval q₁ x * polyEval (τ w) x) =
        (polyEval (σ w) x - polyEval (σ w') x) * polyEval (τ w) x := by
      rw [← Int.mul_assoc, ← e1]
    have h2 : (x (w.toFun i) - x (w.toFun j)) * (polyEval (σ w') x * polyEval q₂ x) =
        polyEval (σ w') x * (polyEval (τ w) x - polyEval (τ w') x) := by
      rw [← Int.mul_assoc, Int.mul_comm (x (w.toFun i) - x (w.toFun j)), Int.mul_assoc, ← e2]
    rw [h1, h2, Int.sub_mul, Int.mul_sub]
    dsimp only [w']
    omega

private theorem gkm_pullback {n : Nat} (h₁ h₂ : HessFunc n) (σ : Perm n → Poly n)
    (hle : ∀ i : Fin n, (h₁.val i).val ≤ (h₂.val i).val) (hσ : IsGKMClass h₂ σ) :
    IsGKMClass h₁ σ :=
  fun w i j hij hji => hσ w i j hij (Nat.le_trans hji (hle i))

private theorem hess_staircase {n : Nat} (h : HessFunc n) (i j k : Fin n)
    (hij : i.val ≤ j.val) (hki : k.val ≤ (h.val i).val) :
    k.val ≤ (h.val j).val :=
  Nat.le_trans hki (h.mono i j hij)

private theorem hess_top {n : Nat} (h : HessFunc (n + 1)) :
    (h.val ⟨n, by omega⟩).val = n := by
  have h1 := h.ge_id ⟨n, by omega⟩
  have h2 := (h.val ⟨n, by omega⟩).isLt
  dsimp only at h1
  omega

/-! ## 3. Part 2: Białynicki-Birula Flow-Up Divisibility -/

private theorem bb_flow_up_divisibility {n : Nat} (h : HessFunc n) (w : Perm n)
    (σ : Perm n → Poly n) (hσ : IsGKMClass h σ)
    (hvan : ∀ i j : Fin n, i.val < j.val → j.val ≤ (h.val i).val →
      (w.toFun j).val < (w.toFun i).val → PolyEq (σ (Perm.mulSwap w i j)) polyZero)
    (i j : Fin n) (hij : i.val < j.val) (hji : j.val ≤ (h.val i).val)
    (hinv : (w.toFun j).val < (w.toFun i).val) :
    RootDivides (w.toFun i) (w.toFun j) (σ w) := by
  obtain ⟨q, hq⟩ := hσ w i j hij hji
  refine ⟨q, fun x => ?_⟩
  have e1 := hq x
  rw [polyEval_sub] at e1
  have e2 := hvan i j hij hji hinv x
  simp only [polyZero, polyEval] at e2
  omega

/-! ## 4. Part 3: Explicit BB GKM Basis on the Permutohedral Surface (`n = 3`) -/

private theorem rootDivides_const {n : Nat} (a b : Fin n) (p : Poly n) (c : Int)
    (h : ∀ x : Fin n → Int, polyEval p x = (x a - x b) * c) :
    RootDivides a b p :=
  ⟨[(c, [])], fun x => by
    rw [h x]
    simp only [polyEval, evalMono]
    rw [Int.mul_one, Int.add_zero]⟩

private theorem perm3_inj (w : Perm 3) {i j : Fin 3} (h : w.toFun i = w.toFun j) : i = j := by
  have h1 := congrArg w.invFun h
  rw [w.left_inv, w.left_inv] at h1
  exact h1

private theorem perm3_classify (w : Perm 3) :
    ((w.toFun ⟨0, by omega⟩).val = 0 ∧ (w.toFun ⟨1, by omega⟩).val = 1 ∧ (w.toFun ⟨2, by omega⟩).val = 2) ∨
    ((w.toFun ⟨0, by omega⟩).val = 1 ∧ (w.toFun ⟨1, by omega⟩).val = 0 ∧ (w.toFun ⟨2, by omega⟩).val = 2) ∨
    ((w.toFun ⟨0, by omega⟩).val = 0 ∧ (w.toFun ⟨1, by omega⟩).val = 2 ∧ (w.toFun ⟨2, by omega⟩).val = 1) ∨
    ((w.toFun ⟨0, by omega⟩).val = 1 ∧ (w.toFun ⟨1, by omega⟩).val = 2 ∧ (w.toFun ⟨2, by omega⟩).val = 0) ∨
    ((w.toFun ⟨0, by omega⟩).val = 2 ∧ (w.toFun ⟨1, by omega⟩).val = 0 ∧ (w.toFun ⟨2, by omega⟩).val = 1) ∨
    ((w.toFun ⟨0, by omega⟩).val = 2 ∧ (w.toFun ⟨1, by omega⟩).val = 1 ∧ (w.toFun ⟨2, by omega⟩).val = 0) := by
  have h01 : (w.toFun ⟨0, by omega⟩).val ≠ (w.toFun ⟨1, by omega⟩).val := fun h => by
    have := perm3_inj w (Fin.ext h); cases this
  have h02 : (w.toFun ⟨0, by omega⟩).val ≠ (w.toFun ⟨2, by omega⟩).val := fun h => by
    have := perm3_inj w (Fin.ext h); cases this
  have h12 : (w.toFun ⟨1, by omega⟩).val ≠ (w.toFun ⟨2, by omega⟩).val := fun h => by
    have := perm3_inj w (Fin.ext h); cases this
  have b0 := (w.toFun ⟨0, by omega⟩).isLt
  have b1 := (w.toFun ⟨1, by omega⟩).isLt
  have b2 := (w.toFun ⟨2, by omega⟩).isLt
  omega

private theorem hPerm3_edges (i j : Fin 3) (hij : i.val < j.val) (hji : j.val ≤ (hPerm3.val i).val) :
    (i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩) ∨ (i = ⟨1, by omega⟩ ∧ j = ⟨2, by omega⟩) := by
  rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
  dsimp only [hPerm3] at hij hji
  match vi, vj with
  | 0, 0 => omega
  | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
  | 0, 2 => change 2 ≤ 1 at hji; omega
  | 1, 0 => omega
  | 1, 1 => omega
  | 1, 2 => exact Or.inr ⟨rfl, rfl⟩
  | 2, 0 => omega
  | 2, 1 => omega
  | 2, 2 => omega

private theorem perm3_val_eq (w : Perm 3) (a b c : Nat)
    (h0 : (w.toFun ⟨0, by omega⟩).val = a)
    (h1 : (w.toFun ⟨1, by omega⟩).val = b)
    (h2 : (w.toFun ⟨2, by omega⟩).val = c)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) :
    w.toFun ⟨0, by omega⟩ = ⟨a, ha⟩ ∧
    w.toFun ⟨1, by omega⟩ = ⟨b, hb⟩ ∧
    w.toFun ⟨2, by omega⟩ = ⟨c, hc⟩ :=
  ⟨Fin.ext h0, Fin.ext h1, Fin.ext h2⟩

private def s3IdxNat (a b : Nat) : Nat :=
  match a, b with
  | 0, 1 => 0
  | 1, 0 => 1
  | 0, 2 => 2
  | 1, 2 => 3
  | 2, 0 => 4
  | _, _ => 5

private theorem s3Index_val (w : Perm 3) (a b : Nat)
    (h0 : (w.toFun ⟨0, by omega⟩).val = a)
    (h1 : (w.toFun ⟨1, by omega⟩).val = b) :
    (s3Index w).val = s3IdxNat a b := by
  unfold s3Index s3IdxNat
  rw [h0, h1]
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> rfl

private theorem bbClass3_gkm_of_vals (k : Fin 6) (w : Perm 3)
    (a b c : Nat) (ha : a < 3) (hb : b < 3) (hc : c < 3)
    (h0 : (w.toFun ⟨0, by omega⟩).val = a)
    (h1 : (w.toFun ⟨1, by omega⟩).val = b)
    (h2 : (w.toFun ⟨2, by omega⟩).val = c)
    (p01 : RootDivides ⟨a, ha⟩ ⟨b, hb⟩
      (polySub (bbClass3 k w) (bbClass3 k (Perm.mulSwap w ⟨0, by omega⟩ ⟨1, by omega⟩))))
    (p12 : RootDivides ⟨b, hb⟩ ⟨c, hc⟩
      (polySub (bbClass3 k w) (bbClass3 k (Perm.mulSwap w ⟨1, by omega⟩ ⟨2, by omega⟩)))) :
    ∀ i j : Fin 3, i.val < j.val → j.val ≤ (hPerm3.val i).val →
      RootDivides (w.toFun i) (w.toFun j) (polySub (bbClass3 k w) (bbClass3 k (Perm.mulSwap w i j))) := by
  intro i j hij hji
  obtain ⟨e0, e1, e2⟩ := perm3_val_eq w a b c h0 h1 h2 ha hb hc
  rcases hPerm3_edges i j hij hji with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [hi, hj, e0, e1]; exact p01
  · rw [hi, hj, e1, e2]; exact p12

private theorem s3Index_mulSwap01 (w : Perm 3) (a b : Nat)
    (h0 : (w.toFun ⟨0, by omega⟩).val = a)
    (h1 : (w.toFun ⟨1, by omega⟩).val = b) :
    (s3Index (Perm.mulSwap w ⟨0, by omega⟩ ⟨1, by omega⟩)).val = s3IdxNat b a := by
  unfold s3Index Perm.mulSwap swapIdx s3IdxNat
  dsimp only
  simp only [↓reduceIte]
  have hne : (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := fun h => by cases h
  simp only [hne, ↓reduceIte, h0, h1]
  rcases b with _ | _ | _ | b <;> rcases a with _ | _ | _ | a <;> rfl

private theorem s3Index_mulSwap12 (w : Perm 3) (a c : Nat)
    (h0 : (w.toFun ⟨0, by omega⟩).val = a)
    (h2 : (w.toFun ⟨2, by omega⟩).val = c) :
    (s3Index (Perm.mulSwap w ⟨1, by omega⟩ ⟨2, by omega⟩)).val = s3IdxNat a c := by
  unfold s3Index Perm.mulSwap swapIdx s3IdxNat
  dsimp only
  have h01 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ := fun h => by cases h
  have h02 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := fun h => by cases h
  simp only [h01, h02, ↓reduceIte, h0, h2]
  rcases a with _ | _ | _ | a <;> rcases c with _ | _ | _ | c <;> rfl

private def bbClass3ByIdx (kv idx : Nat) : Poly 3 :=
  let f0 : Fin 3 := ⟨0, by omega⟩
  let f1 : Fin 3 := ⟨1, by omega⟩
  let f2 : Fin 3 := ⟨2, by omega⟩
  match kv, idx with
  | 0, _ => polyOne
  | 1, 1 => polyRoot f1 f0
  | 1, 3 => polyRoot f1 f2
  | 2, 2 => polyRoot f2 f1
  | 2, 4 => polyRoot f0 f1
  | 3, 3 => polyRoot f2 f0
  | 3, 5 => polyRoot f1 f0
  | 4, 4 => polyRoot f2 f0
  | 4, 5 => polyRoot f2 f1
  | 5, 5 => polyMul (polyRoot f2 f1) (polyRoot f1 f0)
  | _, _ => polyZero

private theorem bbClass3_at (k : Fin 6) (w : Perm 3) (idx : Nat) (h : (s3Index w).val = idx) :
    bbClass3 k w = bbClass3ByIdx k.val idx := by
  unfold bbClass3 bbClass3ByIdx
  rw [h]
  rcases k with ⟨kv, _⟩
  dsimp only
  rcases kv with _ | _ | _ | _ | _ | _ | kv <;> rcases idx with _ | _ | _ | _ | _ | _ | idx <;> rfl

private theorem bbClass3_eval_sub_eq (k : Fin 6) (w₁ w₂ : Perm 3) (i₁ i₂ : Nat)
    (h1 : (s3Index w₁).val = i₁) (h2 : (s3Index w₂).val = i₂) :
    bbClass3 k w₁ = bbClass3ByIdx k.val i₁ ∧
    bbClass3 k w₂ = bbClass3ByIdx k.val i₂ :=
  ⟨bbClass3_at k w₁ i₁ h1, bbClass3_at k w₂ i₂ h2⟩

private theorem rootDivides_zero {n : Nat} (a b : Fin n) :
    RootDivides a b (polySub polyZero polyZero) :=
  rootDivides_const a b _ 0 (fun x => by rw [polyEval_sub]; simp only [polyZero, polyEval]; omega)

private theorem bbClass3_gkm (k : Fin 6) : IsGKMClass hPerm3 (bbClass3 k) := by
  intro w i j hij hji
  rcases perm3_classify w with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · -- w = e = (0, 1, 2), idx 0; swap01 -> idx 1; swap12 -> idx 2
    have hW : (s3Index w).val = 0 := s3Index_val w 0 1 h0 h1
    have h01 : (s3Index (Perm.mulSwap w ⟨0, by omega⟩ ⟨1, by omega⟩)).val = 1 :=
      s3Index_mulSwap01 w 0 1 h0 h1
    have h12 : (s3Index (Perm.mulSwap w ⟨1, by omega⟩ ⟨2, by omega⟩)).val = 2 :=
      s3Index_mulSwap12 w 0 2 h0 h2
    refine bbClass3_gkm_of_vals k w 0 1 2 (by omega) (by omega) (by omega) h0 h1 h2 ?_ ?_ i j hij hji
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 0 1 hW h01
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 2 => exact rootDivides_zero _ _
      | 3 => exact rootDivides_zero _ _
      | 4 => exact rootDivides_zero _ _
      | 5 => exact rootDivides_zero _ _
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 0 2 hW h12
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_zero _ _
      | 2 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 3 => exact rootDivides_zero _ _
      | 4 => exact rootDivides_zero _ _
      | 5 => exact rootDivides_zero _ _
  · -- w = s1 = (1, 0, 2), idx 1; swap01 -> idx 0; swap12 -> idx 3
    have hW : (s3Index w).val = 1 := s3Index_val w 1 0 h0 h1
    have h01 : (s3Index (Perm.mulSwap w ⟨0, by omega⟩ ⟨1, by omega⟩)).val = 0 :=
      s3Index_mulSwap01 w 1 0 h0 h1
    have h12 : (s3Index (Perm.mulSwap w ⟨1, by omega⟩ ⟨2, by omega⟩)).val = 3 :=
      s3Index_mulSwap12 w 1 2 h0 h2
    refine bbClass3_gkm_of_vals k w 1 0 2 (by omega) (by omega) (by omega) h0 h1 h2 ?_ ?_ i j hij hji
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 1 0 hW h01
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 2 => exact rootDivides_zero _ _
      | 3 => exact rootDivides_zero _ _
      | 4 => exact rootDivides_zero _ _
      | 5 => exact rootDivides_zero _ _
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 1 3 hW h12
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_const _ _ _ (-1) (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root, polyEval_root]; omega)
      | 2 => exact rootDivides_zero _ _
      | 3 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 4 => exact rootDivides_zero _ _
      | 5 => exact rootDivides_zero _ _
  · -- w = s2 = (0, 2, 1), idx 2; swap01 -> idx 4; swap12 -> idx 0
    have hW : (s3Index w).val = 2 := s3Index_val w 0 2 h0 h1
    have h01 : (s3Index (Perm.mulSwap w ⟨0, by omega⟩ ⟨1, by omega⟩)).val = 4 :=
      s3Index_mulSwap01 w 0 2 h0 h1
    have h12 : (s3Index (Perm.mulSwap w ⟨1, by omega⟩ ⟨2, by omega⟩)).val = 0 :=
      s3Index_mulSwap12 w 0 1 h0 h2
    refine bbClass3_gkm_of_vals k w 0 2 1 (by omega) (by omega) (by omega) h0 h1 h2 ?_ ?_ i j hij hji
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 2 4 hW h01
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_zero _ _
      | 2 => exact rootDivides_const _ _ _ (-1) (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root, polyEval_root]; omega)
      | 3 => exact rootDivides_zero _ _
      | 4 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 5 => exact rootDivides_zero _ _
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 2 0 hW h12
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_zero _ _
      | 2 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 3 => exact rootDivides_zero _ _
      | 4 => exact rootDivides_zero _ _
      | 5 => exact rootDivides_zero _ _
  · -- w = s1s2 = (1, 2, 0), idx 3; swap01 -> idx 5; swap12 -> idx 1
    have hW : (s3Index w).val = 3 := s3Index_val w 1 2 h0 h1
    have h01 : (s3Index (Perm.mulSwap w ⟨0, by omega⟩ ⟨1, by omega⟩)).val = 5 :=
      s3Index_mulSwap01 w 1 2 h0 h1
    have h12 : (s3Index (Perm.mulSwap w ⟨1, by omega⟩ ⟨2, by omega⟩)).val = 1 :=
      s3Index_mulSwap12 w 1 0 h0 h2
    refine bbClass3_gkm_of_vals k w 1 2 0 (by omega) (by omega) (by omega) h0 h1 h2 ?_ ?_ i j hij hji
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 3 5 hW h01
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 2 => exact rootDivides_zero _ _
      | 3 => exact rootDivides_const _ _ _ (-1) (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root, polyEval_root]; omega)
      | 4 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 5 =>
        refine ⟨polyRoot ⟨1, by omega⟩ ⟨0, by omega⟩, fun x => ?_⟩
        simp only [bbClass3ByIdx]
        rw [polyEval_sub, polyEval_mul, polyEval_root, polyEval_root]
        simp only [polyZero, polyEval]
        have h1 : (0 : Int) - (x ⟨2, by omega⟩ - x ⟨1, by omega⟩) * (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) =
            (-(x ⟨2, by omega⟩ - x ⟨1, by omega⟩)) * (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) := by
          rw [Int.neg_mul]; omega
        rw [h1]
        have h2 : -(x ⟨2, by omega⟩ - x ⟨1, by omega⟩) = x ⟨1, by omega⟩ - x ⟨2, by omega⟩ := by omega
        rw [h2]
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 3 1 hW h12
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_const _ _ _ (-1) (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root, polyEval_root]; omega)
      | 2 => exact rootDivides_zero _ _
      | 3 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 4 => exact rootDivides_zero _ _
      | 5 => exact rootDivides_zero _ _
  · -- w = s2s1 = (2, 0, 1), idx 4; swap01 -> idx 2; swap12 -> idx 5
    have hW : (s3Index w).val = 4 := s3Index_val w 2 0 h0 h1
    have h01 : (s3Index (Perm.mulSwap w ⟨0, by omega⟩ ⟨1, by omega⟩)).val = 2 :=
      s3Index_mulSwap01 w 2 0 h0 h1
    have h12 : (s3Index (Perm.mulSwap w ⟨1, by omega⟩ ⟨2, by omega⟩)).val = 5 :=
      s3Index_mulSwap12 w 2 1 h0 h2
    refine bbClass3_gkm_of_vals k w 2 0 1 (by omega) (by omega) (by omega) h0 h1 h2 ?_ ?_ i j hij hji
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 4 2 hW h01
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_zero _ _
      | 2 => exact rootDivides_const _ _ _ (-1) (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root, polyEval_root]; omega)
      | 3 => exact rootDivides_zero _ _
      | 4 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 5 => exact rootDivides_zero _ _
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 4 5 hW h12
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_zero _ _
      | 2 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 3 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 4 => exact rootDivides_const _ _ _ (-1) (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root, polyEval_root]; omega)
      | 5 =>
        refine ⟨polyRoot ⟨2, by omega⟩ ⟨1, by omega⟩, fun x => ?_⟩
        simp only [bbClass3ByIdx]
        rw [polyEval_sub, polyEval_mul, polyEval_root, polyEval_root]
        simp only [polyZero, polyEval]
        rw [Int.mul_comm (x ⟨0, by omega⟩ - x ⟨1, by omega⟩)]
        have h1 : (0 : Int) - (x ⟨2, by omega⟩ - x ⟨1, by omega⟩) * (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) =
            (x ⟨2, by omega⟩ - x ⟨1, by omega⟩) * (-(x ⟨1, by omega⟩ - x ⟨0, by omega⟩)) := by
          rw [Int.mul_neg]; omega
        rw [h1]
        have h2 : -(x ⟨1, by omega⟩ - x ⟨0, by omega⟩) = x ⟨0, by omega⟩ - x ⟨1, by omega⟩ := by omega
        rw [h2]
  · -- w = w0 = (2, 1, 0), idx 5; swap01 -> idx 3; swap12 -> idx 4
    have hW : (s3Index w).val = 5 := s3Index_val w 2 1 h0 h1
    have h01 : (s3Index (Perm.mulSwap w ⟨0, by omega⟩ ⟨1, by omega⟩)).val = 3 :=
      s3Index_mulSwap01 w 2 1 h0 h1
    have h12 : (s3Index (Perm.mulSwap w ⟨1, by omega⟩ ⟨2, by omega⟩)).val = 4 :=
      s3Index_mulSwap12 w 2 0 h0 h2
    refine bbClass3_gkm_of_vals k w 2 1 0 (by omega) (by omega) (by omega) h0 h1 h2 ?_ ?_ i j hij hji
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 5 3 hW h01
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 2 => exact rootDivides_zero _ _
      | 3 => exact rootDivides_const _ _ _ (-1) (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root, polyEval_root]; omega)
      | 4 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 5 =>
        refine ⟨polyRoot ⟨1, by omega⟩ ⟨0, by omega⟩, fun x => ?_⟩
        simp only [bbClass3ByIdx]
        rw [polyEval_sub, polyEval_mul, polyEval_root, polyEval_root]
        simp only [polyZero, polyEval]; omega
    · obtain ⟨e1, e2⟩ := bbClass3_eval_sub_eq k w _ 5 4 hW h12
      rw [e1, e2]
      rcases k with ⟨kv, hkv⟩; dsimp only
      match kv with
      | 0 => exact rootDivides_const _ _ _ 0 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub]; omega)
      | 1 => exact rootDivides_zero _ _
      | 2 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 3 => exact rootDivides_const _ _ _ 1 (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root]; simp only [polyZero, polyEval]; omega)
      | 4 => exact rootDivides_const _ _ _ (-1) (fun x => by simp only [bbClass3ByIdx]; rw [polyEval_sub, polyEval_root, polyEval_root]; omega)
      | 5 =>
        refine ⟨polyRoot ⟨2, by omega⟩ ⟨1, by omega⟩, fun x => ?_⟩
        simp only [bbClass3ByIdx]
        rw [polyEval_sub, polyEval_mul, polyEval_root, polyEval_root]
        simp only [polyZero, polyEval]
        rw [Int.mul_comm]; omega

private theorem bbClass3_diag (k : Fin 6) :
    PolyEq (bbClass3 k (s3Perm k)) (bbEulerClass hPerm3 (s3Perm k)) := by
  intro x
  rcases k with ⟨kv, hkv⟩
  match kv with
  | 0 => rfl
  | 1 =>
    change polyEval (polyRoot ⟨1, by omega⟩ ⟨0, by omega⟩) x =
      polyEval (polyMul (polyRoot ⟨1, by omega⟩ ⟨0, by omega⟩) polyOne) x
    rw [polyEval_mul]; simp only [polyOne, polyEval, evalMono]; omega
  | 2 =>
    change polyEval (polyRoot ⟨2, by omega⟩ ⟨1, by omega⟩) x =
      polyEval (polyMul (polyRoot ⟨2, by omega⟩ ⟨1, by omega⟩) polyOne) x
    rw [polyEval_mul]; simp only [polyOne, polyEval, evalMono]; omega
  | 3 =>
    change polyEval (polyRoot ⟨2, by omega⟩ ⟨0, by omega⟩) x =
      polyEval (polyMul (polyRoot ⟨2, by omega⟩ ⟨0, by omega⟩) polyOne) x
    rw [polyEval_mul]; simp only [polyOne, polyEval, evalMono]; omega
  | 4 =>
    change polyEval (polyRoot ⟨2, by omega⟩ ⟨0, by omega⟩) x =
      polyEval (polyMul (polyRoot ⟨2, by omega⟩ ⟨0, by omega⟩) polyOne) x
    rw [polyEval_mul]; simp only [polyOne, polyEval, evalMono]; omega
  | 5 =>
    change polyEval (polyMul (polyRoot ⟨2, by omega⟩ ⟨1, by omega⟩) (polyRoot ⟨1, by omega⟩ ⟨0, by omega⟩)) x =
      polyEval (polyMul (polyRoot ⟨2, by omega⟩ ⟨1, by omega⟩)
        (polyMul (polyRoot ⟨1, by omega⟩ ⟨0, by omega⟩) polyOne)) x
    rw [polyEval_mul, polyEval_mul, polyEval_mul]
    simp only [polyOne, polyEval, evalMono]
    rw [Int.mul_one, Int.add_zero, Int.mul_one]

private theorem bbClass3_upper (k l : Fin 6) (hlt : l.val < k.val) :
    PolyEq (bbClass3 k (s3Perm l)) polyZero := by
  intro x
  rcases k with ⟨kv, hkv⟩; rcases l with ⟨lv, hlv⟩
  dsimp only at hlt
  match kv, lv with
  | 0, _ => omega
  | 1, 0 => rfl
  | 1, _ + 1 => omega
  | 2, 0 => rfl | 2, 1 => rfl | 2, _ + 2 => omega
  | 3, 0 => rfl | 3, 1 => rfl | 3, 2 => rfl | 3, _ + 3 => omega
  | 4, 0 => rfl | 4, 1 => rfl | 4, 2 => rfl | 4, 3 => rfl | 4, _ + 4 => omega
  | 5, 0 => rfl | 5, 1 => rfl | 5, 2 => rfl | 5, 3 => rfl | 5, 4 => rfl | 5, _ + 5 => omega

private theorem bbLinComb3_eval (c : Fin 6 → Poly 3) (w : Perm 3) (x : Fin 3 → Int) :
    polyEval (bbLinComb3 c w) x =
      polyEval (c ⟨0, by omega⟩) x * polyEval (bbClass3 ⟨0, by omega⟩ w) x +
      polyEval (c ⟨1, by omega⟩) x * polyEval (bbClass3 ⟨1, by omega⟩ w) x +
      polyEval (c ⟨2, by omega⟩) x * polyEval (bbClass3 ⟨2, by omega⟩ w) x +
      polyEval (c ⟨3, by omega⟩) x * polyEval (bbClass3 ⟨3, by omega⟩ w) x +
      polyEval (c ⟨4, by omega⟩) x * polyEval (bbClass3 ⟨4, by omega⟩ w) x +
      polyEval (c ⟨5, by omega⟩) x * polyEval (bbClass3 ⟨5, by omega⟩ w) x := by
  unfold bbLinComb3
  change polyEval (polyAdd (polyMul (c ⟨0, by omega⟩) (bbClass3 ⟨0, by omega⟩ w))
    (polyAdd (polyMul (c ⟨1, by omega⟩) (bbClass3 ⟨1, by omega⟩ w))
      (polyAdd (polyMul (c ⟨2, by omega⟩) (bbClass3 ⟨2, by omega⟩ w))
        (polyAdd (polyMul (c ⟨3, by omega⟩) (bbClass3 ⟨3, by omega⟩ w))
          (polyAdd (polyMul (c ⟨4, by omega⟩) (bbClass3 ⟨4, by omega⟩ w))
            (polyAdd (polyMul (c ⟨5, by omega⟩) (bbClass3 ⟨5, by omega⟩ w)) polyZero)))))) x = _
  rw [polyEval_add, polyEval_add, polyEval_add, polyEval_add, polyEval_add, polyEval_add,
      polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul]
  simp only [polyZero, polyEval]
  omega

private theorem bbClass3_lin_indep (c : Fin 6 → Poly 3) (x : Fin 3 → Int)
    (h01 : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩)
    (h12 : x ⟨1, by omega⟩ ≠ x ⟨2, by omega⟩)
    (h02 : x ⟨0, by omega⟩ ≠ x ⟨2, by omega⟩)
    (hzero : ∀ l : Fin 6, PolyEq (bbLinComb3 c (s3Perm l)) polyZero) :
    ∀ k : Fin 6, polyEval (c k) x = 0 := by
  have hc0 : polyEval (c ⟨0, by omega⟩) x = 0 := by
    have e := hzero ⟨0, by omega⟩ x
    rw [bbLinComb3_eval] at e
    simp only [bbClass3, s3Perm, s3Index, mkPerm3, fn3, polyOne, polyZero, polyEval, evalMono] at e
    omega
  have hc1 : polyEval (c ⟨1, by omega⟩) x = 0 := by
    have e := hzero ⟨1, by omega⟩ x
    rw [bbLinComb3_eval, hc0] at e
    simp only [bbClass3, s3Perm, s3Index, mkPerm3, fn3, polyZero, polyEval, Int.zero_mul] at e
    rw [polyEval_root] at e
    have hm : polyEval (c ⟨1, by omega⟩) x * (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) = 0 := by omega
    rcases Int.mul_eq_zero.1 hm with h | h
    · exact h
    · omega
  have hc2 : polyEval (c ⟨2, by omega⟩) x = 0 := by
    have e := hzero ⟨2, by omega⟩ x
    rw [bbLinComb3_eval, hc0, hc1] at e
    simp only [bbClass3, s3Perm, s3Index, mkPerm3, fn3, polyZero, polyEval, Int.zero_mul] at e
    rw [polyEval_root] at e
    have hm : polyEval (c ⟨2, by omega⟩) x * (x ⟨2, by omega⟩ - x ⟨1, by omega⟩) = 0 := by omega
    rcases Int.mul_eq_zero.1 hm with h | h
    · exact h
    · omega
  have hc3 : polyEval (c ⟨3, by omega⟩) x = 0 := by
    have e := hzero ⟨3, by omega⟩ x
    rw [bbLinComb3_eval, hc0, hc1, hc2] at e
    simp only [bbClass3, s3Perm, s3Index, mkPerm3, fn3, polyZero, polyEval, Int.zero_mul] at e
    rw [polyEval_root] at e
    have hm : polyEval (c ⟨3, by omega⟩) x * (x ⟨2, by omega⟩ - x ⟨0, by omega⟩) = 0 := by omega
    rcases Int.mul_eq_zero.1 hm with h | h
    · exact h
    · omega
  have hc4 : polyEval (c ⟨4, by omega⟩) x = 0 := by
    have e := hzero ⟨4, by omega⟩ x
    rw [bbLinComb3_eval, hc0, hc1, hc2, hc3] at e
    simp only [bbClass3, s3Perm, s3Index, mkPerm3, fn3, polyZero, polyEval, Int.zero_mul] at e
    rw [polyEval_root] at e
    have hm : polyEval (c ⟨4, by omega⟩) x * (x ⟨2, by omega⟩ - x ⟨0, by omega⟩) = 0 := by omega
    rcases Int.mul_eq_zero.1 hm with h | h
    · exact h
    · omega
  have hc5 : polyEval (c ⟨5, by omega⟩) x = 0 := by
    have e := hzero ⟨5, by omega⟩ x
    rw [bbLinComb3_eval, hc0, hc1, hc2, hc3, hc4] at e
    simp only [bbClass3, s3Perm, s3Index, mkPerm3, fn3, polyZero, polyEval, Int.zero_mul] at e
    rw [polyEval_mul, polyEval_root, polyEval_root] at e
    have hm : polyEval (c ⟨5, by omega⟩) x *
        ((x ⟨2, by omega⟩ - x ⟨1, by omega⟩) * (x ⟨1, by omega⟩ - x ⟨0, by omega⟩)) = 0 := by omega
    rcases Int.mul_eq_zero.1 hm with h | h
    · exact h
    · rcases Int.mul_eq_zero.1 h with h' | h' <;> omega
  intro k
  rcases k with ⟨kv, hkv⟩
  match kv with
  | 0 => exact hc0
  | 1 => exact hc1
  | 2 => exact hc2
  | 3 => exact hc3
  | 4 => exact hc4
  | 5 => exact hc5

/-! ## 5. Part 4: Strict Separation from the Full Flag Variety `Fl_3` -/

private theorem not_gkm_hFull3 : ¬ IsGKMClass hFull3 (bbClass3 ⟨3, by omega⟩) := by
  intro hgkm
  obtain ⟨q, hq⟩ := hgkm (s3Perm ⟨3, by omega⟩) ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide)
  let x : Fin 3 → Int := fun i => match i.val with | 2 => 1 | _ => 0
  have e := hq x
  rw [polyEval_sub] at e
  have h1 : polyEval (bbClass3 ⟨3, by omega⟩ (s3Perm ⟨3, by omega⟩)) x = 1 := rfl
  have h2 : polyEval (bbClass3 ⟨3, by omega⟩
      (Perm.mulSwap (s3Perm ⟨3, by omega⟩) ⟨0, by omega⟩ ⟨2, by omega⟩)) x = 0 := rfl
  have h3 : x ((s3Perm ⟨3, by omega⟩).toFun ⟨0, by omega⟩) -
      x ((s3Perm ⟨3, by omega⟩).toFun ⟨2, by omega⟩) = 0 := rfl
  rw [h1, h2, h3, Int.zero_mul] at e
  omega

end OMA.P_mo_286122

theorem OMA.solution : type_of% @OMA.S_mo_286122.main :=
  ⟨⟨fun h p => OMA.P_mo_286122.gkm_const h p,
    fun h σ τ hσ hτ => OMA.P_mo_286122.gkm_ops h σ τ hσ hτ,
    fun h₁ h₂ σ hle hσ => OMA.P_mo_286122.gkm_pullback h₁ h₂ σ hle hσ,
    fun h i j k hij hki => OMA.P_mo_286122.hess_staircase h i j k hij hki,
    fun h => OMA.P_mo_286122.hess_top h⟩,
   fun h w σ hσ hvan i j hij hji hinv =>
     OMA.P_mo_286122.bb_flow_up_divisibility h w σ hσ hvan i j hij hji hinv,
   ⟨OMA.P_mo_286122.bbClass3_gkm,
    OMA.P_mo_286122.bbClass3_diag,
    OMA.P_mo_286122.bbClass3_upper,
    OMA.P_mo_286122.bbClass3_lin_indep,
    rfl⟩,
   ⟨rfl, OMA.P_mo_286122.not_gkm_hFull3⟩⟩
