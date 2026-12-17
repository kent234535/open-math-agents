import OMAStatements.S_mo_30588

namespace OMA.S_mo_30588

/-! ### Part 1: General arbitrary-genus `g` symplectic Picard-Lefschetz theory -/

private def vecAdd {g : Nat} (u v : Vec2 g) : Vec2 g :=
  fun i => ((u i).1 + (v i).1, (u i).2 + (v i).2)

private def vecSmul {g : Nat} (s : Int) (u : Vec2 g) : Vec2 g :=
  fun i => (s * (u i).1, s * (u i).2)

private theorem sumFin_zero : ∀ {g : Nat}, sumFin (fun _ : Fin g => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by simp only [sumFin, Int.zero_add, sumFin_zero]

private theorem sumFin_add :
    ∀ {g : Nat} (f h : Fin g → Int),
      sumFin (fun i => f i + h i) = sumFin f + sumFin h
  | 0, _, _ => rfl
  | _ + 1, f, h => by
    simp only [sumFin, sumFin_add (fun i => f i.succ) (fun i => h i.succ)]
    omega

private theorem sumFin_neg :
    ∀ {g : Nat} (f : Fin g → Int), sumFin (fun i => -f i) = -sumFin f
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [sumFin, sumFin_neg (fun i => f i.succ)]
    omega

private theorem sumFin_mul_left :
    ∀ {g : Nat} (s : Int) (f : Fin g → Int),
      sumFin (fun i => s * f i) = s * sumFin f
  | 0, _, _ => by simp [sumFin]
  | _ + 1, s, f => by
    simp only [sumFin, sumFin_mul_left s (fun i => f i.succ), Int.mul_add]

private theorem sumFin_congr {g : Nat} {f h : Fin g → Int} (heq : ∀ i, f i = h i) :
    sumFin f = sumFin h := by
  have : f = h := funext heq
  rw [this]

private theorem sympForm_self (g : Nat) (u : Vec2 g) : sympForm g u u = 0 := by
  simp only [sympForm]
  rw [sumFin_congr (h := fun _ => 0) (fun i => by rw [Int.mul_comm (u i).2 (u i).1, Int.sub_self])]
  exact sumFin_zero

private theorem sympForm_skew (g : Nat) (u v : Vec2 g) : sympForm g u v = -sympForm g v u := by
  simp only [sympForm]
  rw [← sumFin_neg]
  apply sumFin_congr
  intro i
  rw [Int.mul_comm (v i).1 (u i).2, Int.mul_comm (v i).2 (u i).1]
  omega

private theorem sympForm_add_left (g : Nat) (u₁ u₂ v : Vec2 g) :
    sympForm g (vecAdd u₁ u₂) v = sympForm g u₁ v + sympForm g u₂ v := by
  simp only [sympForm, vecAdd]
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  rw [Int.add_mul, Int.add_mul]
  omega

private theorem sympForm_add_right (g : Nat) (u v₁ v₂ : Vec2 g) :
    sympForm g u (vecAdd v₁ v₂) = sympForm g u v₁ + sympForm g u v₂ := by
  rw [sympForm_skew g u (vecAdd v₁ v₂), sympForm_add_left,
      sympForm_skew g u v₁, sympForm_skew g u v₂]
  omega

private theorem sympForm_smul_left (g : Nat) (s : Int) (u v : Vec2 g) :
    sympForm g (vecSmul s u) v = s * sympForm g u v := by
  simp only [sympForm, vecSmul]
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]

private theorem sympForm_smul_right (g : Nat) (s : Int) (u v : Vec2 g) :
    sympForm g u (vecSmul s v) = s * sympForm g u v := by
  rw [sympForm_skew g u (vecSmul s v), sympForm_smul_left, sympForm_skew g u v, Int.mul_neg]

private theorem dehnTwist_eq_add_smul (g : Nat) (c v : Vec2 g) :
    dehnTwist g c v = vecAdd v (vecSmul (sympForm g v c) c) := rfl

private theorem dehnTwist_symp_and_inv (g : Nat) (c u v : Vec2 g) :
    sympForm g (dehnTwist g c u) (dehnTwist g c v) = sympForm g u v ∧
    dehnTwistInv g c (dehnTwist g c v) = v ∧
    dehnTwist g c (dehnTwistInv g c v) = v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dehnTwist_eq_add_smul, dehnTwist_eq_add_smul,
        sympForm_add_left, sympForm_add_right, sympForm_add_right,
        sympForm_smul_left, sympForm_smul_right, sympForm_smul_left, sympForm_smul_right,
        sympForm_self, sympForm_skew g c v]
    rw [Int.mul_zero, Int.mul_zero, Int.mul_neg, Int.mul_comm (sympForm g v c) (sympForm g u c)]
    omega
  · have hw : sympForm g (dehnTwist g c v) c = sympForm g v c := by
      rw [dehnTwist_eq_add_smul, sympForm_add_left, sympForm_smul_left, sympForm_self,
          Int.mul_zero, Int.add_zero]
    rw [dehnTwistInv, hw]
    funext i
    apply Prod.ext <;> (simp only [dehnTwist]; omega)
  · have hinv : dehnTwistInv g c v = vecAdd v (vecSmul (-sympForm g v c) c) := by
      funext i
      apply Prod.ext <;> (simp only [dehnTwistInv, vecAdd, vecSmul, Int.neg_mul]; omega)
    have hw : sympForm g (dehnTwistInv g c v) c = sympForm g v c := by
      rw [hinv, sympForm_add_left, sympForm_smul_left, sympForm_self, Int.mul_zero, Int.add_zero]
    rw [dehnTwist, hw]
    funext i
    apply Prod.ext <;> (simp only [dehnTwistInv]; omega)

private theorem dehnTwist_comm_and_braid (g : Nat) (c₁ c₂ v : Vec2 g) :
    (sympForm g c₁ c₂ = 0 →
      dehnTwist g c₁ (dehnTwist g c₂ v) = dehnTwist g c₂ (dehnTwist g c₁ v)) ∧
    (sympForm g c₁ c₂ * sympForm g c₁ c₂ = 1 →
      dehnTwist g c₁ (dehnTwist g c₂ (dehnTwist g c₁ v)) =
      dehnTwist g c₂ (dehnTwist g c₁ (dehnTwist g c₂ v))) := by
  have h21 : sympForm g c₂ c₁ = -sympForm g c₁ c₂ := sympForm_skew g c₂ c₁
  constructor
  · intro h0
    have h0' : sympForm g c₂ c₁ = 0 := by rw [h21, h0]; rfl
    have hw1 : sympForm g (dehnTwist g c₂ v) c₁ = sympForm g v c₁ := by
      rw [dehnTwist_eq_add_smul, sympForm_add_left, sympForm_smul_left, h0',
          Int.mul_zero, Int.add_zero]
    have hw2 : sympForm g (dehnTwist g c₁ v) c₂ = sympForm g v c₂ := by
      rw [dehnTwist_eq_add_smul, sympForm_add_left, sympForm_smul_left, h0,
          Int.mul_zero, Int.add_zero]
    have hL : dehnTwist g c₁ (dehnTwist g c₂ v) =
        vecAdd (vecAdd v (vecSmul (sympForm g v c₂) c₂)) (vecSmul (sympForm g v c₁) c₁) := by
      rw [dehnTwist_eq_add_smul, hw1, dehnTwist_eq_add_smul]
    have hR : dehnTwist g c₂ (dehnTwist g c₁ v) =
        vecAdd (vecAdd v (vecSmul (sympForm g v c₁) c₁)) (vecSmul (sympForm g v c₂) c₂) := by
      rw [dehnTwist_eq_add_smul, hw2, dehnTwist_eq_add_smul]
    rw [hL, hR]
    funext i
    apply Prod.ext <;> (simp only [vecAdd, vecSmul]; omega)
  · intro hsq
    let s := sympForm g c₁ c₂
    let a := sympForm g v c₁
    let b := sympForm g v c₂
    have hw_12 : sympForm g (dehnTwist g c₁ v) c₂ = b + a * s := by
      rw [dehnTwist_eq_add_smul, sympForm_add_left, sympForm_smul_left]
    have hw_21 : sympForm g (dehnTwist g c₂ v) c₁ = a - b * s := by
      rw [dehnTwist_eq_add_smul, sympForm_add_left, sympForm_smul_left, h21, Int.mul_neg]
      dsimp only [a, b, s]
      omega
    have hw_121 : sympForm g (dehnTwist g c₂ (dehnTwist g c₁ v)) c₁ = -b * s := by
      rw [dehnTwist_eq_add_smul, sympForm_add_left, sympForm_smul_left, hw_12,
          dehnTwist_eq_add_smul, sympForm_add_left, sympForm_smul_left, sympForm_self,
          Int.mul_zero, Int.add_zero, h21, Int.mul_neg, Int.add_mul, Int.mul_assoc a s s,
          hsq, Int.mul_one, Int.neg_mul]
      dsimp only [a, b, s]
      omega
    have hw_212 : sympForm g (dehnTwist g c₁ (dehnTwist g c₂ v)) c₂ = a * s := by
      rw [dehnTwist_eq_add_smul, sympForm_add_left, sympForm_smul_left, hw_21,
          dehnTwist_eq_add_smul, sympForm_add_left, sympForm_smul_left, sympForm_self,
          Int.mul_zero, Int.add_zero, Int.sub_mul, Int.mul_assoc b s s, hsq, Int.mul_one]
      dsimp only [a, b, s]
      omega
    have hL : dehnTwist g c₁ (dehnTwist g c₂ (dehnTwist g c₁ v)) =
        vecAdd (vecAdd (vecAdd v (vecSmul a c₁)) (vecSmul (b + a * s) c₂)) (vecSmul (-b * s) c₁) := by
      rw [dehnTwist_eq_add_smul, hw_121, dehnTwist_eq_add_smul, hw_12, dehnTwist_eq_add_smul]
    have hR : dehnTwist g c₂ (dehnTwist g c₁ (dehnTwist g c₂ v)) =
        vecAdd (vecAdd (vecAdd v (vecSmul b c₂)) (vecSmul (a - b * s) c₁)) (vecSmul (a * s) c₂) := by
      rw [dehnTwist_eq_add_smul, hw_212, dehnTwist_eq_add_smul, hw_21, dehnTwist_eq_add_smul]
    rw [hL, hR]
    funext i
    apply Prod.ext <;> (simp only [vecAdd, vecSmul, Int.add_mul, Int.sub_mul, Int.neg_mul]; omega)

private theorem applyWord_symp (g : Nat) :
    ∀ (w : List (Vec2 g)) (u v : Vec2 g),
      sympForm g (applyWord g w u) (applyWord g w v) = sympForm g u v
  | [], _, _ => rfl
  | c :: rest, u, v => by
    simp only [applyWord]
    rw [(dehnTwist_symp_and_inv g c _ _).1, applyWord_symp g rest u v]

/-! ### General word-iteration helpers -/

private theorem applyWord_append (g : Nat) :
    ∀ (w₁ w₂ : List (Vec2 g)) (v : Vec2 g),
      applyWord g (w₁ ++ w₂) v = applyWord g w₁ (applyWord g w₂ v)
  | [], _, _ => rfl
  | c :: rest, w₂, v => by
    simp only [List.cons_append, applyWord, applyWord_append g rest w₂ v]

private theorem iterWord_add (g : Nat) (w : List (Vec2 g)) :
    ∀ (m n : Nat) (v : Vec2 g),
      iterWord g w (m + n) v = iterWord g w m (iterWord g w n v)
  | 0, _, _ => by simp [iterWord]
  | m + 1, n, v => by
    have : m + 1 + n = (m + n) + 1 := by omega
    rw [this, iterWord, iterWord, iterWord_add g w m n v]

private theorem iterWord_append_self (g : Nat) (w : List (Vec2 g)) :
    ∀ (k : Nat) (v : Vec2 g),
      iterWord g (w ++ w) k v = iterWord g w (2 * k) v
  | 0, _ => rfl
  | k + 1, v => by
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [iterWord, applyWord_append, iterWord_append_self g w k v, h2, iterWord, iterWord]

private theorem iterWord_append_triple (g : Nat) (w : List (Vec2 g)) :
    ∀ (k : Nat) (v : Vec2 g),
      iterWord g (w ++ w ++ w) k v = iterWord g w (3 * k) v
  | 0, _ => rfl
  | k + 1, v => by
    have h3 : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
    rw [iterWord, applyWord_append, applyWord_append, iterWord_append_triple g w k v,
        h3, iterWord, iterWord, iterWord]

private theorem vecNeg_invol {g : Nat} (v : Vec2 g) : vecNeg (vecNeg v) = v := by
  funext i
  simp only [vecNeg, Int.neg_neg]

/-! ### Part 2: Genus-1 (`Σ₁`) periodic Dehn-twist presentations -/

private theorem g1_ab_step (v : Vec2 1) :
    applyWord 1 [g1A, g1B] v = fun _ => (-(v ⟨0, by omega⟩).2, (v ⟨0, by omega⟩).1 + (v ⟨0, by omega⟩).2) := by
  funext i
  rcases i with ⟨idx, hidx⟩
  have h0 : idx = 0 := by omega
  subst h0
  simp only [applyWord, dehnTwist, sympForm, sumFin, g1A, g1B, Prod.mk.injEq]
  omega

private theorem g1_aba_step (v : Vec2 1) :
    applyWord 1 [g1A, g1B, g1A] v = fun _ => (-(v ⟨0, by omega⟩).2, (v ⟨0, by omega⟩).1) := by
  funext i
  rcases i with ⟨idx, hidx⟩
  have h0 : idx = 0 := by omega
  subst h0
  simp only [applyWord, dehnTwist, sympForm, sumFin, g1A, g1B, Prod.mk.injEq]
  omega

private theorem g1_ab_cube (v : Vec2 1) : iterWord 1 [g1A, g1B] 3 v = vecNeg v := by
  funext i
  rcases i with ⟨idx, hidx⟩
  have h0 : idx = 0 := by omega
  subst h0
  simp only [iterWord, g1_ab_step, vecNeg, Prod.mk.injEq]
  omega

private theorem g1_aba_sq (v : Vec2 1) : iterWord 1 [g1A, g1B, g1A] 2 v = vecNeg v := by
  funext i
  rcases i with ⟨idx, hidx⟩
  have h0 : idx = 0 := by omega
  subst h0
  simp only [iterWord, g1_aba_step, vecNeg]

private theorem g1_ab_order6 : HasExactWordOrder 1 [g1A, g1B] 6 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    have h6 : (6 : Nat) = 3 + 3 := rfl
    rw [h6, iterWord_add, g1_ab_cube, g1_ab_cube, vecNeg_invol]
  · intro k hk1 hk2 hfix
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      (have hv := congrFun (hfix g1A) ⟨0, by omega⟩; simp [iterWord, g1_ab_step, g1A] at hv)

private theorem g1_aba_order4 : HasExactWordOrder 1 [g1A, g1B, g1A] 4 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    have h4 : (4 : Nat) = 2 + 2 := rfl
    rw [h4, iterWord_add, g1_aba_sq, g1_aba_sq, vecNeg_invol]
  · intro k hk1 hk2 hfix
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      (have hv := congrFun (hfix g1A) ⟨0, by omega⟩; simp [iterWord, g1_aba_step, g1A] at hv)

private theorem g1_abab_order3 : HasExactWordOrder 1 [g1A, g1B, g1A, g1B] 3 := by
  have hw : [g1A, g1B, g1A, g1B] = [g1A, g1B] ++ [g1A, g1B] := rfl
  rw [hw]
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    rw [iterWord_append_self]
    exact g1_ab_order6.2.1 v
  · intro k hk1 hk2 hfix
    have h2 : ∀ v, iterWord 1 [g1A, g1B] (2 * k) v = v := by
      intro v; rw [← iterWord_append_self]; exact hfix v
    exact g1_ab_order6.2.2 (2 * k) (by omega) (by omega) h2

private theorem g1_ababab_order2 : HasExactWordOrder 1 [g1A, g1B, g1A, g1B, g1A, g1B] 2 := by
  have hw : [g1A, g1B, g1A, g1B, g1A, g1B] = [g1A, g1B] ++ [g1A, g1B] ++ [g1A, g1B] := rfl
  rw [hw]
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    rw [iterWord_append_triple]
    exact g1_ab_order6.2.1 v
  · intro k hk1 hk2 hfix
    have h3 : ∀ v, iterWord 1 [g1A, g1B] (3 * k) v = v := by
      intro v; rw [← iterWord_append_triple]; exact hfix v
    exact g1_ab_order6.2.2 (3 * k) (by omega) (by omega) h3

/-! ### Part 3: Genus-2 (`Σ₂`) Ishizaka 5-chain periodic Dehn-twist presentations -/

private theorem g2_w10_step (v : Vec2 2) :
    applyWord 2 [g2C1, g2C2, g2C3, g2C4] v =
    fun i =>
      let p0 := v ⟨0, by omega⟩
      let p1 := v ⟨1, by omega⟩
      if i.val = 0 then (-p0.2, p0.1 + p1.1 + p1.2)
      else (p0.2 - p1.2, p1.1 + p1.2) := by
  funext i
  rcases i with ⟨idx, hidx⟩
  match idx with
  | 0 =>
    simp [applyWord, dehnTwist, sympForm, sumFin, g2C1, g2C2, g2C3, g2C4]
    omega
  | 1 =>
    simp [applyWord, dehnTwist, sympForm, sumFin, g2C1, g2C2, g2C3, g2C4]
    omega
  | _ + 2 => omega

private theorem g2_w6_step (v : Vec2 2) :
    applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] v =
    fun i =>
      let p0 := v ⟨0, by omega⟩
      let p1 := v ⟨1, by omega⟩
      if i.val = 0 then (-p0.2, p0.1 + p1.1)
      else (p0.2 - p1.2, p1.1) := by
  funext i
  rcases i with ⟨idx, hidx⟩
  match idx with
  | 0 =>
    simp [applyWord, dehnTwist, sympForm, sumFin, g2C1, g2C2, g2C3, g2C4, g2C5]
    omega
  | 1 =>
    simp [applyWord, dehnTwist, sympForm, sumFin, g2C1, g2C2, g2C3, g2C4, g2C5]
    omega
  | _ + 2 => omega

private theorem g2_w10_pow5 (v : Vec2 2) :
    iterWord 2 [g2C1, g2C2, g2C3, g2C4] 5 v = vecNeg v := by
  funext i
  rcases i with ⟨idx, hidx⟩
  match idx with
  | 0 =>
    simp only [iterWord, g2_w10_step, vecNeg, ↓reduceIte, Nat.one_ne_zero, Prod.mk.injEq]
    omega
  | 1 =>
    simp only [iterWord, g2_w10_step, vecNeg, ↓reduceIte, Nat.one_ne_zero, Prod.mk.injEq]
    omega
  | _ + 2 => omega

private theorem g2_w6_pow3 (v : Vec2 2) :
    iterWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] 3 v =
    fun i =>
      let p0 := v ⟨0, by omega⟩
      let p1 := v ⟨1, by omega⟩
      if i.val = 0 then (p1.2, -p1.1) else (-p0.2, p0.1) := by
  funext i
  rcases i with ⟨idx, hidx⟩
  match idx with
  | 0 =>
    simp only [iterWord, g2_w6_step, ↓reduceIte, Nat.one_ne_zero, Prod.mk.injEq]
    omega
  | 1 =>
    simp only [iterWord, g2_w6_step, ↓reduceIte, Nat.one_ne_zero, Prod.mk.injEq]
    omega
  | _ + 2 => omega

private theorem g2_w6_pow3_ne_neg :
    iterWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] 3 g2C1 ≠ vecNeg g2C1 := by
  intro h
  have hv := congrFun h ⟨0, by omega⟩
  simp [g2_w6_pow3, vecNeg, g2C1] at hv

private theorem g2_w6rev_step (v : Vec2 2) :
    applyWord 2 [g2C5, g2C4, g2C3, g2C2, g2C1] v =
    fun i =>
      let p0 := v ⟨0, by omega⟩
      let p1 := v ⟨1, by omega⟩
      if i.val = 0 then (-p0.2 + p1.2, p0.1)
      else (-p1.2, p0.1 + p1.1) := by
  funext i
  rcases i with ⟨idx, hidx⟩
  match idx with
  | 0 =>
    simp [applyWord, dehnTwist, sympForm, sumFin, g2C1, g2C2, g2C3, g2C4, g2C5]
    omega
  | 1 =>
    simp [applyWord, dehnTwist, sympForm, sumFin, g2C1, g2C2, g2C3, g2C4, g2C5]
    omega
  | _ + 2 => omega

private theorem g2_palindrome_eq_neg (v : Vec2 2) :
    applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] v = vecNeg v := by
  have hsplit :
      [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] =
      [g2C1, g2C2, g2C3, g2C4, g2C5] ++ [g2C5, g2C4, g2C3, g2C2, g2C1] := rfl
  rw [hsplit, applyWord_append, g2_w6_step, g2_w6rev_step]
  funext i
  rcases i with ⟨idx, hidx⟩
  match idx with
  | 0 =>
    simp only [vecNeg, ↓reduceIte, Nat.one_ne_zero, Prod.mk.injEq, true_and]
    omega
  | 1 =>
    simp only [vecNeg, ↓reduceIte, Nat.one_ne_zero, Prod.mk.injEq, and_true]
    omega
  | _ + 2 => omega

private theorem g2_w10_order10 : HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4] 10 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    have h10 : (10 : Nat) = 5 + 5 := rfl
    rw [h10, iterWord_add, g2_w10_pow5, g2_w10_pow5, vecNeg_invol]
  · intro k hk1 hk2 hfix
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (have h0 := congrFun (hfix g2C1) ⟨0, by omega⟩
       have h1 := congrFun (hfix g2C1) ⟨1, by omega⟩
       simp [iterWord, g2_w10_step, g2C1] at h0 h1)

private theorem g2_w6_order6 : HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5] 6 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    have h6 : (6 : Nat) = 3 + 3 := rfl
    rw [h6, iterWord_add, g2_w6_pow3, g2_w6_pow3]
    funext i
    rcases i with ⟨idx, hidx⟩
    match idx with
    | 0 => simp only [↓reduceIte, Nat.one_ne_zero, Int.neg_neg]
    | 1 => simp only [↓reduceIte, Nat.one_ne_zero, Int.neg_neg]
    | _ + 2 => omega
  · intro k hk1 hk2 hfix
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      (have hv := congrFun (hfix g2C1) ⟨0, by omega⟩; simp [iterWord, g2_w6_step, g2C1] at hv)

private theorem g2_w5_order5 :
    HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C1, g2C2, g2C3, g2C4] 5 := by
  have hw : [g2C1, g2C2, g2C3, g2C4, g2C1, g2C2, g2C3, g2C4] =
      [g2C1, g2C2, g2C3, g2C4] ++ [g2C1, g2C2, g2C3, g2C4] := rfl
  rw [hw]
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    rw [iterWord_append_self]
    exact g2_w10_order10.2.1 v
  · intro k hk1 hk2 hfix
    have h2 : ∀ v, iterWord 2 [g2C1, g2C2, g2C3, g2C4] (2 * k) v = v := by
      intro v; rw [← iterWord_append_self]; exact hfix v
    exact g2_w10_order10.2.2 (2 * k) (by omega) (by omega) h2

private theorem g2_w3_order3 :
    HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C1, g2C2, g2C3, g2C4, g2C5] 3 := by
  have hw : [g2C1, g2C2, g2C3, g2C4, g2C5, g2C1, g2C2, g2C3, g2C4, g2C5] =
      [g2C1, g2C2, g2C3, g2C4, g2C5] ++ [g2C1, g2C2, g2C3, g2C4, g2C5] := rfl
  rw [hw]
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    rw [iterWord_append_self]
    exact g2_w6_order6.2.1 v
  · intro k hk1 hk2 hfix
    have h2 : ∀ v, iterWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] (2 * k) v = v := by
      intro v; rw [← iterWord_append_self]; exact hfix v
    exact g2_w6_order6.2.2 (2 * k) (by omega) (by omega) h2

private theorem g2_palindrome_order2 :
    HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] 2 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    simp only [iterWord, g2_palindrome_eq_neg, vecNeg_invol]
  · intro k hk1 hk2 hfix
    have hk : k = 1 := by omega
    subst hk
    have hv := congrFun (hfix g2C1) ⟨0, by omega⟩
    simp [iterWord, g2_palindrome_eq_neg, vecNeg, g2C1] at hv

end OMA.S_mo_30588

theorem OMA.solution : type_of% @OMA.S_mo_30588.main := by
  refine ⟨OMA.S_mo_30588.dehnTwist_symp_and_inv,
    OMA.S_mo_30588.dehnTwist_comm_and_braid,
    OMA.S_mo_30588.applyWord_symp, ?_, ?_⟩
  · exact ⟨by decide,
      OMA.S_mo_30588.g1_ab_order6,
      OMA.S_mo_30588.g1_aba_order4,
      OMA.S_mo_30588.g1_abab_order3,
      OMA.S_mo_30588.g1_ababab_order2,
      OMA.S_mo_30588.g1_ab_cube,
      OMA.S_mo_30588.g1_aba_sq⟩
  · exact ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide,
      OMA.S_mo_30588.g2_w10_order10,
      OMA.S_mo_30588.g2_w6_order6,
      OMA.S_mo_30588.g2_w5_order5,
      OMA.S_mo_30588.g2_w3_order3,
      OMA.S_mo_30588.g2_palindrome_order2,
      OMA.S_mo_30588.g2_w10_pow5,
      OMA.S_mo_30588.g2_w6_pow3_ne_neg,
      OMA.S_mo_30588.g2_palindrome_eq_neg⟩
