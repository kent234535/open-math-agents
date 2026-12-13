import OMAStatements.S_mo_430101

open OMA.S_mo_430101

/-! ### Section 1: Elementary 2x2 Integer Matrix Identities -/

section Matrix2

private theorem matMul_assoc (A B C : Int × Int × Int × Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  rcases C with ⟨c1, c2, c3, c4⟩
  simp only [matMul]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega

private theorem matMul_id_left (A : Int × Int × Int × Int) : matMul matId A = A := by
  rcases A with ⟨a, b, c, d⟩
  simp [matMul, matId]

private theorem matMul_id_right (A : Int × Int × Int × Int) : matMul A matId = A := by
  rcases A with ⟨a, b, c, d⟩
  simp [matMul, matId]

private theorem matDet_mul (A B : Int × Int × Int × Int) :
    matDet (matMul A B) = matDet A * matDet B := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  simp only [matDet, matMul]
  have h1 : (a1 * b1 + a2 * b3) * (a3 * b2 + a4 * b4) =
      a1 * a3 * (b1 * b2) + a1 * a4 * (b1 * b4) + a2 * a3 * (b3 * b2) + a2 * a4 * (b3 * b4) := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : a1 * b1 * (a3 * b2) = a1 * a3 * (b1 * b2) := by
      rw [Int.mul_assoc, Int.mul_left_comm b1 a3 b2, ← Int.mul_assoc]
    have e2 : a1 * b1 * (a4 * b4) = a1 * a4 * (b1 * b4) := by
      rw [Int.mul_assoc, Int.mul_left_comm b1 a4 b4, ← Int.mul_assoc]
    have e3 : a2 * b3 * (a3 * b2) = a2 * a3 * (b3 * b2) := by
      rw [Int.mul_assoc, Int.mul_left_comm b3 a3 b2, ← Int.mul_assoc]
    have e4 : a2 * b3 * (a4 * b4) = a2 * a4 * (b3 * b4) := by
      rw [Int.mul_assoc, Int.mul_left_comm b3 a4 b4, ← Int.mul_assoc]
    rw [e1, e2, e3, e4]
    omega
  have h2 : (a1 * b2 + a2 * b4) * (a3 * b1 + a4 * b3) =
      a1 * a3 * (b1 * b2) + a1 * a4 * (b3 * b2) + a2 * a3 * (b1 * b4) + a2 * a4 * (b3 * b4) := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : a1 * b2 * (a3 * b1) = a1 * a3 * (b1 * b2) := by
      rw [Int.mul_assoc, Int.mul_left_comm b2 a3 b1, Int.mul_comm b2 b1, ← Int.mul_assoc]
    have e2 : a1 * b2 * (a4 * b3) = a1 * a4 * (b3 * b2) := by
      rw [Int.mul_assoc, Int.mul_left_comm b2 a4 b3, Int.mul_comm b2 b3, ← Int.mul_assoc]
    have e3 : a2 * b4 * (a3 * b1) = a2 * a3 * (b1 * b4) := by
      rw [Int.mul_assoc, Int.mul_left_comm b4 a3 b1, Int.mul_comm b4 b1, ← Int.mul_assoc]
    have e4 : a2 * b4 * (a4 * b3) = a2 * a4 * (b3 * b4) := by
      rw [Int.mul_assoc, Int.mul_left_comm b4 a4 b3, Int.mul_comm b4 b3, ← Int.mul_assoc]
    rw [e1, e2, e3, e4]
    omega
  have h3 : (a1 * a4 - a2 * a3) * (b1 * b4 - b2 * b3) =
      a1 * a4 * (b1 * b4) - a1 * a4 * (b3 * b2) - a2 * a3 * (b1 * b4) + a2 * a3 * (b3 * b2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b2 b3]
    omega
  rw [h1, h2, h3]
  omega

private theorem matDet_adj (A : Int × Int × Int × Int) : matDet (matAdj A) = matDet A := by
  rcases A with ⟨a, b, c, d⟩
  simp only [matDet, matAdj, Int.neg_mul_neg]
  rw [Int.mul_comm d a]

private theorem matAdj_adj (A : Int × Int × Int × Int) : matAdj (matAdj A) = A := by
  rcases A with ⟨a, b, c, d⟩
  simp [matAdj]

private theorem matMul_adj_right {A : Int × Int × Int × Int} (h : matDet A = 1) :
    matMul A (matAdj A) = matId := by
  rcases A with ⟨a, b, c, d⟩
  simp only [matDet] at h
  simp only [matMul, matAdj, matId]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
  · rw [Int.mul_neg]; omega
  · rw [Int.mul_neg, Int.mul_comm b a]; omega
  · rw [Int.mul_neg, Int.mul_comm d c]; omega
  · rw [Int.mul_neg, Int.mul_comm d a, Int.mul_comm c b]; omega

private theorem matMul_adj_left {A : Int × Int × Int × Int} (h : matDet A = 1) :
    matMul (matAdj A) A = matId := by
  have h' : matDet (matAdj A) = 1 := by rw [matDet_adj, h]
  have := matMul_adj_right h'
  rw [matAdj_adj] at this
  exact this

private theorem matConj_mul {g : Int × Int × Int × Int} (hg : matDet g = 1)
    (A B : Int × Int × Int × Int) :
    matConj g (matMul A B) = matMul (matConj g A) (matConj g B) := by
  simp only [matConj]
  rw [matMul_assoc (matMul g A) (matAdj g),
      ← matMul_assoc (matAdj g) (matMul g B),
      ← matMul_assoc (matAdj g) g B, matMul_adj_left hg, matMul_id_left,
      ← matMul_assoc (matMul g A) B, matMul_assoc g A B]

private theorem matConj_inv_left {g : Int × Int × Int × Int} (hg : matDet g = 1)
    (M : Int × Int × Int × Int) :
    matConj (matAdj g) (matConj g M) = M := by
  simp only [matConj]
  rw [matAdj_adj, ← matMul_assoc (matAdj g), ← matMul_assoc (matAdj g),
      matMul_adj_left hg, matMul_id_left, matMul_assoc M, matMul_adj_left hg, matMul_id_right]

private theorem matConj_inv_right {g : Int × Int × Int × Int} (hg : matDet g = 1)
    (M : Int × Int × Int × Int) :
    matConj g (matConj (matAdj g) M) = M := by
  have hg' : matDet (matAdj g) = 1 := by rw [matDet_adj, hg]
  have := matConj_inv_left hg' M
  rw [matAdj_adj] at this
  exact this

private theorem matDet_conj {g : Int × Int × Int × Int} (hg : matDet g = 1)
    (M : Int × Int × Int × Int) :
    matDet (matConj g M) = matDet M := by
  simp only [matConj, matDet_mul, matDet_adj, hg]
  omega

private theorem matDet_S : matDet matS = 1 := rfl
private theorem matDet_T : matDet matT = 1 := rfl
private theorem matDet_GTheta : matDet matGTheta = 1 := rfl

private theorem matConj_GTheta (M : Int × Int × Int × Int) :
    matConj matGTheta M = matConj matT (matConj matS M) := by
  rcases M with ⟨a, b, c, d⟩
  simp only [matConj, matGTheta, matT, matS, matMul, matAdj]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega

end Matrix2

/-! ### Section 2: Part 1 — Subgroups, Mutual Conjugacy, and Index-3 Cosets -/

section Part1

private theorem inGamma0_iff_conj_S (A : Int × Int × Int × Int) :
    inGamma0 A ↔ inGammaUpper0 (matConj matS A) := by
  rcases A with ⟨a, b, c, d⟩
  simp only [inGamma0, inGammaUpper0, inSL2Z, matDet_conj matDet_S]
  simp only [matConj, matS, matMul, matAdj]
  constructor <;> intro ⟨hd, hm⟩ <;> refine ⟨hd, ?_⟩ <;> omega

private theorem inGammaUpper0_iff_conj_T (A : Int × Int × Int × Int) :
    inGammaUpper0 A ↔ inGammaTheta (matConj matT A) := by
  rcases A with ⟨a, b, c, d⟩
  simp only [inGammaUpper0, inGammaTheta, inSL2Z, matDet_conj matDet_T]
  simp only [matConj, matT, matMul, matAdj, matDet]
  constructor
  · intro ⟨hd, hb⟩
    refine ⟨hd, ?_⟩
    have had : (a * d) % 2 = 1 := by
      have hbc : (b * c) % 2 = 0 := by rw [Int.mul_emod, hb]; omega
      omega
    have ha : a % 2 = 1 := by
      have : (a % 2) * (d % 2) % 2 = 1 := by rw [← Int.mul_emod]; exact had
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases ha2 with h0 | h1
      · rw [h0] at this; omega
      · exact h1
    have hd2 : d % 2 = 1 := by
      have : (a % 2) * (d % 2) % 2 = 1 := by rw [← Int.mul_emod]; exact had
      have hdv : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases hdv with h0 | h1
      · rw [h0] at this; omega
      · exact h1
    have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases hc with hc0 | hc1
    · left; omega
    · right; omega
  · intro ⟨hd, hth⟩
    refine ⟨hd, ?_⟩
    rcases hth with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> omega

private theorem inGamma0_iff_conj_GTheta (A : Int × Int × Int × Int) :
    inGamma0 A ↔ inGammaTheta (matConj matGTheta A) := by
  rw [matConj_GTheta, ← inGammaUpper0_iff_conj_T, ← inGamma0_iff_conj_S]

private theorem inGamma0_sub :
    inGamma0 matId ∧
    (∀ A B, inGamma0 A → inGamma0 B → inGamma0 (matMul A B)) ∧
    (∀ A, inGamma0 A → inGamma0 (matAdj A)) := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ⟨hd1, hc1⟩ ⟨hd2, hc2⟩
    refine ⟨?_, ?_⟩
    · change matDet (matMul (a1, a2, a3, a4) (b1, b2, b3, b4)) = 1
      rw [matDet_mul, hd1, hd2]; rfl
    · simp only [matMul]
      have h1 : (a3 * b1) % 2 = 0 := by rw [Int.mul_emod, hc1]; omega
      have h2 : (a4 * b3) % 2 = 0 := by rw [Int.mul_emod, hc2]; omega
      omega
  · intro ⟨a, b, c, d⟩ ⟨hd, hc⟩
    refine ⟨?_, ?_⟩
    · change matDet (matAdj (a, b, c, d)) = 1
      rw [matDet_adj, hd]
    · simp only [matAdj] at *; omega

private theorem inGammaUpper0_sub :
    inGammaUpper0 matId ∧
    (∀ A B, inGammaUpper0 A → inGammaUpper0 B → inGammaUpper0 (matMul A B)) ∧
    (∀ A, inGammaUpper0 A → inGammaUpper0 (matAdj A)) := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · intro A B hA hB
    rw [← matConj_inv_right matDet_S A] at hA
    rw [← matConj_inv_right matDet_S B] at hB
    rw [← inGamma0_iff_conj_S] at hA hB
    have hAB := inGamma0_sub.2.1 _ _ hA hB
    rw [inGamma0_iff_conj_S, matConj_mul matDet_S,
        matConj_inv_right matDet_S, matConj_inv_right matDet_S] at hAB
    exact hAB
  · intro A hA
    rcases A with ⟨a, b, c, d⟩
    refine ⟨?_, ?_⟩
    · change matDet (matAdj (a, b, c, d)) = 1
      rw [matDet_adj, hA.1]
    · have h2 := hA.2; simp only [matAdj] at *; omega

private theorem inGammaTheta_sub :
    inGammaTheta matId ∧
    (∀ A B, inGammaTheta A → inGammaTheta B → inGammaTheta (matMul A B)) ∧
    (∀ A, inGammaTheta A → inGammaTheta (matAdj A)) := by
  refine ⟨⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩, ?_, ?_⟩
  · intro A B hA hB
    rw [← matConj_inv_right matDet_T A] at hA
    rw [← matConj_inv_right matDet_T B] at hB
    rw [← inGammaUpper0_iff_conj_T] at hA hB
    have hAB := inGammaUpper0_sub.2.1 _ _ hA hB
    rw [inGammaUpper0_iff_conj_T, matConj_mul matDet_T,
        matConj_inv_right matDet_T, matConj_inv_right matDet_T] at hAB
    exact hAB
  · intro A hA
    rcases A with ⟨a, b, c, d⟩
    refine ⟨?_, ?_⟩
    · change matDet (matAdj (a, b, c, d)) = 1
      rw [matDet_adj, hA.1]
    · simp only [matAdj]
      rcases hA.2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · left; simp only at h1 h2 h3 h4; omega
      · right; simp only at h1 h2 h3 h4; omega

private theorem cosets_Gamma0 :
    (∀ A, inSL2Z A →
      inGamma0 A ∨
      inGamma0 (matMul A (matAdj matS)) ∨
      inGamma0 (matMul A (matAdj (matMul matS matT)))) ∧
    ¬ inGamma0 matS ∧ ¬ inGamma0 (matMul matS matT) ∧
    ¬ inGamma0 (matMul matS (matAdj (matMul matS matT))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨a, b, c, d⟩ hdet
    have hdetS : matDet (matMul (a, b, c, d) (matAdj matS)) = 1 := by
      rw [matDet_mul, hdet, matDet_adj, matDet_S]; rfl
    have hdetST : matDet (matMul (a, b, c, d) (matAdj (matMul matS matT))) = 1 := by
      rw [matDet_mul, hdet, matDet_adj, matDet_mul, matDet_S, matDet_T]; rfl
    by_cases hc : c % 2 = 0
    · exact Or.inl ⟨hdet, hc⟩
    · by_cases hd : d % 2 = 0
      · refine Or.inr (Or.inl ⟨hdetS, ?_⟩)
        simp only [matMul, matAdj, matS]; omega
      · refine Or.inr (Or.inr ⟨hdetST, ?_⟩)
        simp only [matMul, matAdj, matS, matT]; omega
  · intro ⟨_, h⟩; simp [matS] at h
  · intro ⟨_, h⟩; simp [matMul, matS, matT] at h
  · intro ⟨_, h⟩; simp [matMul, matAdj, matS, matT] at h

private theorem cosets_GammaUpper0 :
    (∀ A, inSL2Z A →
      inGammaUpper0 A ∨
      inGammaUpper0 (matMul A (matAdj matT)) ∨
      inGammaUpper0 (matMul A (matAdj matS))) ∧
    ¬ inGammaUpper0 matT ∧ ¬ inGammaUpper0 matS ∧
    ¬ inGammaUpper0 (matMul matT (matAdj matS)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨a, b, c, d⟩ hdet
    have hdetT : matDet (matMul (a, b, c, d) (matAdj matT)) = 1 := by
      rw [matDet_mul, hdet, matDet_adj, matDet_T]; rfl
    have hdetS : matDet (matMul (a, b, c, d) (matAdj matS)) = 1 := by
      rw [matDet_mul, hdet, matDet_adj, matDet_S]; rfl
    by_cases hb : b % 2 = 0
    · exact Or.inl ⟨hdet, hb⟩
    · by_cases ha : a % 2 = 0
      · refine Or.inr (Or.inr ⟨hdetS, ?_⟩)
        simp only [matMul, matAdj, matS]; omega
      · refine Or.inr (Or.inl ⟨hdetT, ?_⟩)
        simp only [matMul, matAdj, matT]; omega
  · intro ⟨_, h⟩; simp [matT] at h
  · intro ⟨_, h⟩; simp [matS] at h
  · intro ⟨_, h⟩; simp [matMul, matAdj, matT, matS] at h

private theorem cosets_GammaTheta :
    (∀ A, inSL2Z A →
      inGammaTheta A ∨
      inGammaTheta (matMul A (matAdj matT)) ∨
      inGammaTheta (matMul A (matAdj matGTheta))) ∧
    ¬ inGammaTheta matT ∧ ¬ inGammaTheta matGTheta ∧
    ¬ inGammaTheta (matMul matT (matAdj matGTheta)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hdet
    have hdet' : inSL2Z (matMul (matAdj matT) A) := by
      change matDet (matMul (matAdj matT) A) = 1
      rw [matDet_mul, matDet_adj, matDet_T, hdet]; rfl
    rcases cosets_GammaUpper0.1 (matMul (matAdj matT) A) hdet' with h1 | h2 | h3
    · rw [inGammaUpper0_iff_conj_T] at h1
      have heq : matConj matT (matMul (matAdj matT) A) = matMul A (matAdj matT) := by
        simp only [matConj]
        rw [← matMul_assoc matT (matAdj matT), matMul_adj_right matDet_T, matMul_id_left]
      rw [heq] at h1
      exact Or.inr (Or.inl h1)
    · rw [inGammaUpper0_iff_conj_T] at h2
      have heq : matConj matT (matMul (matMul (matAdj matT) A) (matAdj matT)) =
          matMul A (matMul (matAdj matT) (matAdj matT)) := by
        simp only [matConj]
        rw [matMul_assoc (matAdj matT) A (matAdj matT),
            ← matMul_assoc matT (matAdj matT), matMul_adj_right matDet_T, matMul_id_left,
            matMul_assoc A (matAdj matT) (matAdj matT)]
      have hT2 : inGammaTheta (matMul matT matT) := by
        refine ⟨by change matDet (matMul matT matT) = 1; rw [matDet_mul, matDet_T]; rfl, Or.inl ?_⟩
        simp [matMul, matT]
      rw [heq] at h2
      have hA : inGammaTheta (matMul (matMul A (matMul (matAdj matT) (matAdj matT))) (matMul matT matT)) :=
        inGammaTheta_sub.2.1 _ _ h2 hT2
      have hsimp : matMul (matMul A (matMul (matAdj matT) (matAdj matT))) (matMul matT matT) = A := by
        rw [matMul_assoc A, matMul_assoc (matAdj matT) (matAdj matT),
            ← matMul_assoc (matAdj matT) matT matT, matMul_adj_left matDet_T, matMul_id_left,
            matMul_adj_left matDet_T, matMul_id_right]
      rw [hsimp] at hA
      exact Or.inl hA
    · rw [inGammaUpper0_iff_conj_T] at h3
      have heq : matConj matT (matMul (matMul (matAdj matT) A) (matAdj matS)) =
          matMul A (matAdj matGTheta) := by
        rcases A with ⟨a, b, c, d⟩
        simp only [matConj, matGTheta, matMul, matAdj, matT, matS]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
      rw [heq] at h3
      exact Or.inr (Or.inr h3)
  · intro ⟨_, h⟩; simp [matT] at h
  · intro ⟨_, h⟩; simp [matGTheta, matMul, matT, matS] at h
  · intro ⟨_, h⟩; simp [matGTheta, matMul, matAdj, matT, matS] at h

end Part1

/-! ### Section 3: Constructive Elementary Number Theory Helpers -/

section NumTheory

private theorem int_gcd_dvd_left (a b : Int) : ((Int.gcd a b : Nat) : Int) ∣ a :=
  Int.gcd_dvd_left a b

private theorem int_gcd_dvd_right (a b : Int) : ((Int.gcd a b : Nat) : Int) ∣ b :=
  Int.gcd_dvd_right a b

private def xgcdNat : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let p := xgcdNat (b % (a + 1)) (a + 1)
    (p.2 - ((b / (a + 1) : Nat) : Int) * p.1, p.1)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

private theorem xgcdNat_spec : ∀ (a b : Nat),
    (xgcdNat a b).1 * (a : Int) + (xgcdNat a b).2 * (b : Int) = (Nat.gcd a b : Int)
  | 0, b => by
    simp [xgcdNat]
  | a + 1, b => by
    have hrec := xgcdNat_spec (b % (a + 1)) (a + 1)
    have hgcd : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) := Nat.gcd_rec (a + 1) b
    have hdiv : (a + 1) * (b / (a + 1)) + b % (a + 1) = b := Nat.div_add_mod b (a + 1)
    have hdivI : ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) + ((b % (a + 1) : Nat) : Int) = (b : Int) := by
      have h0 : (((a + 1) * (b / (a + 1)) + b % (a + 1) : Nat) : Int) = (b : Int) := by rw [hdiv]
      rw [Int.natCast_add, Int.natCast_mul] at h0
      exact h0
    unfold xgcdNat
    dsimp only
    rw [hgcd, ← hrec, Int.sub_mul]
    have h1 : ((b / (a + 1) : Nat) : Int) * (xgcdNat (b % (a + 1)) (a + 1)).1 * ((a + 1 : Nat) : Int) =
        (xgcdNat (b % (a + 1)) (a + 1)).1 * (((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm ((xgcdNat _ _).1) _, ← Int.mul_assoc,
          Int.mul_comm ((b / (a + 1) : Nat) : Int) ((a + 1 : Nat) : Int), Int.mul_comm _ ((xgcdNat _ _).1)]
    have h2 : (xgcdNat (b % (a + 1)) (a + 1)).1 * (b : Int) =
        (xgcdNat (b % (a + 1)) (a + 1)).1 * (((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int)) +
        (xgcdNat (b % (a + 1)) (a + 1)).1 * ((b % (a + 1) : Nat) : Int) := by
      rw [← Int.mul_add, hdivI]
    rw [h1, h2]
    omega
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

private def intGcdA (a c : Int) : Int :=
  let u := (xgcdNat a.natAbs c.natAbs).1
  if a < 0 then -u else u

private def intGcdB (a c : Int) : Int :=
  let v := (xgcdNat a.natAbs c.natAbs).2
  if c < 0 then -v else v

private theorem int_gcd_one_or_dvd_prime {p : Nat} (hp : isPrimeNat p) (a c : Int)
    (hdet : ∃ b d : Int, a * d - b * c = (p : Int)) :
    (((p : Int) ∣ a) ∧ ((p : Int) ∣ c)) ∨ Int.gcd a c = 1 := by
  let g := Int.gcd a c
  have hga : (g : Int) ∣ a := int_gcd_dvd_left a c
  have hgc : (g : Int) ∣ c := int_gcd_dvd_right a c
  rcases hdet with ⟨b, d, hbd⟩
  have hgp_int : (g : Int) ∣ (p : Int) := by
    rw [← hbd]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hga) (Int.dvd_mul_of_dvd_right hgc)
  have hgp : g ∣ p := Int.ofNat_dvd.mp hgp_int
  rcases hp.2 g hgp with h1 | hp_eq
  · exact Or.inr h1
  · left
    rw [hp_eq] at hga hgc
    exact ⟨hga, hgc⟩

private theorem int_bezout {a c : Int} (h : Int.gcd a c = 1) :
    intGcdA a c * a + intGcdB a c * c = 1 := by
  have hspec := xgcdNat_spec a.natAbs c.natAbs
  have hgcd : Nat.gcd a.natAbs c.natAbs = 1 := h
  rw [hgcd] at hspec
  have ha : intGcdA a c * a = (xgcdNat a.natAbs c.natAbs).1 * (a.natAbs : Int) := by
    unfold intGcdA; dsimp only
    by_cases hneg : a < 0
    · rw [if_pos hneg, Int.neg_mul]
      have : (a.natAbs : Int) = -a := by omega
      rw [this, Int.mul_neg]
    · rw [if_neg hneg]
      have : (a.natAbs : Int) = a := by omega
      rw [this]
  have hc : intGcdB a c * c = (xgcdNat a.natAbs c.natAbs).2 * (c.natAbs : Int) := by
    unfold intGcdB; dsimp only
    by_cases hneg : c < 0
    · rw [if_pos hneg, Int.neg_mul]
      have : (c.natAbs : Int) = -c := by omega
      rw [this, Int.mul_neg]
    · rw [if_neg hneg]
      have : (c.natAbs : Int) = c := by omega
      rw [this]
  rw [ha, hc]
  exact hspec

private theorem coprime_of_distinct_primes {p q : Nat}
    (hp : isPrimeNat p) (hq : isPrimeNat q) (hne : p ≠ q) :
    Int.gcd (q : Int) (p : Int) = 1 := by
  have hdvd : Int.gcd (q : Int) (p : Int) ∣ p :=
    Int.ofNat_dvd.mp (int_gcd_dvd_right (q : Int) (p : Int))
  have hdvdq : Int.gcd (q : Int) (p : Int) ∣ q :=
    Int.ofNat_dvd.mp (int_gcd_dvd_left (q : Int) (p : Int))
  rcases hp.2 _ hdvd with h1 | hpeq
  · exact h1
  · rw [hpeq] at hdvdq
    rcases hq.2 p hdvdq with hp1 | hpq
    · have := hp.1; omega
    · exact absurd hpq hne

private theorem int_gcd_one_of_odd_det2 (a b c d : Int) (hdet : a * d - b * c = 2)
    (ha : a % 2 = 1) : Int.gcd a c = 1 := by
  let g := Int.gcd a c
  have hga : (g : Int) ∣ a := int_gcd_dvd_left a c
  have hgc : (g : Int) ∣ c := int_gcd_dvd_right a c
  have hg2_int : (g : Int) ∣ (2 : Int) := by
    rw [← hdet]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hga) (Int.dvd_mul_of_dvd_right hgc)
  have hg2 : g ∣ 2 := Int.ofNat_dvd.mp hg2_int
  have hle : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
  have hpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hp
    · rw [h0] at hg2; cases hg2 with | intro k hk => omega
    · exact hp
  by_cases hg1 : g = 1
  · exact hg1
  · have hg_eq : g = 2 := by omega
    rw [hg_eq] at hga
    rcases hga with ⟨k, hk⟩
    omega

end NumTheory

/-! ### Section 4: Part 2 — Odd-Prime Double Cosets and Computable Coset Indexing -/

section Part2

private theorem inDelta0_iff_conj_S (p : Nat) (M : Int × Int × Int × Int) :
    inDelta0 p M ↔ inDeltaUpper0 p (matConj matS M) := by
  rcases M with ⟨a, b, c, d⟩
  simp only [inDelta0, inDeltaUpper0]; rw [matDet_conj matDet_S]; simp only [matConj, matS, matMul, matAdj]
  constructor <;> intro ⟨hd, hm⟩ <;> refine ⟨hd, ?_⟩ <;> omega

private theorem inDeltaUpper0_iff_conj_T {p : Nat} (hp_odd : p % 2 = 1) (M : Int × Int × Int × Int) :
    inDeltaUpper0 p M ↔ inDeltaTheta p (matConj matT M) := by
  rcases M with ⟨a, b, c, d⟩
  simp only [inDeltaUpper0, inDeltaTheta]; rw [matDet_conj matDet_T]; simp only [matConj, matT, matMul, matAdj, matDet]
  constructor
  · intro ⟨hd, hb⟩
    refine ⟨hd, ?_, ?_⟩
    · have had : (a * d) % 2 = 1 := by
        have hbc : (b * c) % 2 = 0 := by rw [Int.mul_emod, hb]; omega
        omega
      have ha : a % 2 = 1 := by
        have : (a % 2) * (d % 2) % 2 = 1 := by rw [← Int.mul_emod]; exact had
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases ha2 with h0 | h1
        · rw [h0] at this; omega
        · exact h1
      have hd2 : d % 2 = 1 := by
        have : (a % 2) * (d % 2) % 2 = 1 := by rw [← Int.mul_emod]; exact had
        have hdv : d % 2 = 0 ∨ d % 2 = 1 := by omega
        rcases hdv with h0 | h1
        · rw [h0] at this; omega
        · exact h1
      omega
    · have had : (a * d) % 2 = 1 := by
        have hbc : (b * c) % 2 = 0 := by rw [Int.mul_emod, hb]; omega
        omega
      have ha : a % 2 = 1 := by
        have : (a % 2) * (d % 2) % 2 = 1 := by rw [← Int.mul_emod]; exact had
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases ha2 with h0 | h1
        · rw [h0] at this; omega
        · exact h1
      have hd2 : d % 2 = 1 := by
        have : (a % 2) * (d % 2) % 2 = 1 := by rw [← Int.mul_emod]; exact had
        have hdv : d % 2 = 0 ∨ d % 2 = 1 := by omega
        rcases hdv with h0 | h1
        · rw [h0] at this; omega
        · exact h1
      omega
  · intro ⟨hd, h1, h2⟩
    refine ⟨hd, ?_⟩
    omega

private theorem inDelta0_iff_conj_GTheta {p : Nat} (hp_odd : p % 2 = 1) (M : Int × Int × Int × Int) :
    inDelta0 p M ↔ inDeltaTheta p (matConj matGTheta M) := by
  rw [matConj_GTheta, ← inDeltaUpper0_iff_conj_T hp_odd, ← inDelta0_iff_conj_S]

private theorem inDelta0_closure {p : Nat} {g M : Int × Int × Int × Int}
    (hg : inGamma0 g) (hM : inDelta0 p M) :
    inDelta0 p (matMul g M) ∧ inDelta0 p (matMul M g) := by
  rcases g with ⟨g1, g2, g3, g4⟩
  rcases M with ⟨m1, m2, m3, m4⟩
  rcases hg with ⟨hgd, hgc⟩
  rcases hM with ⟨hMd, hMc⟩
  constructor
  · refine ⟨?_, ?_⟩
    · rw [matDet_mul, hgd, hMd]; omega
    · simp only [matMul]
      have h1 : (g3 * m1) % 2 = 0 := by rw [Int.mul_emod, hgc]; omega
      have h2 : (g4 * m3) % 2 = 0 := by rw [Int.mul_emod, hMc]; omega
      omega
  · refine ⟨?_, ?_⟩
    · rw [matDet_mul, hMd, hgd]; omega
    · simp only [matMul]
      have h1 : (m3 * g1) % 2 = 0 := by rw [Int.mul_emod, hMc]; omega
      have h2 : (m4 * g3) % 2 = 0 := by rw [Int.mul_emod, hgc]; omega
      omega

private theorem inDeltaUpper0_closure {p : Nat} {g M : Int × Int × Int × Int}
    (hg : inGammaUpper0 g) (hM : inDeltaUpper0 p M) :
    inDeltaUpper0 p (matMul g M) ∧ inDeltaUpper0 p (matMul M g) := by
  rw [← matConj_inv_right matDet_S g] at hg
  rw [← matConj_inv_right matDet_S M] at hM
  rw [← inGamma0_iff_conj_S] at hg
  rw [← inDelta0_iff_conj_S] at hM
  have ⟨h1, h2⟩ := inDelta0_closure hg hM
  rw [inDelta0_iff_conj_S, matConj_mul matDet_S, matConj_inv_right matDet_S, matConj_inv_right matDet_S] at h1 h2
  exact ⟨h1, h2⟩

private theorem inDeltaTheta_closure {p : Nat} (hp_odd : p % 2 = 1) {g M : Int × Int × Int × Int}
    (hg : inGammaTheta g) (hM : inDeltaTheta p M) :
    inDeltaTheta p (matMul g M) ∧ inDeltaTheta p (matMul M g) := by
  rw [← matConj_inv_right matDet_T g] at hg
  rw [← matConj_inv_right matDet_T M] at hM
  rw [← inGammaUpper0_iff_conj_T] at hg
  rw [← inDeltaUpper0_iff_conj_T hp_odd] at hM
  have ⟨h1, h2⟩ := inDeltaUpper0_closure hg hM
  rw [inDeltaUpper0_iff_conj_T hp_odd, matConj_mul matDet_T,
      matConj_inv_right matDet_T, matConj_inv_right matDet_T] at h1 h2
  exact ⟨h1, h2⟩

/-- Extended representative indexing for T_p on Gamma_0(2): 0..p-1 are repTp0, p is repTpInf. -/
private def repTp0Ext (p k : Nat) : Int × Int × Int × Int :=
  if k < p then repTp0 p k else repTpInf p

/-- Extended representative indexing for T_p on Gamma^0(2) and Gamma_theta(2). -/
private def repTpEvenExt (p k : Nat) : Int × Int × Int × Int :=
  if k < p then repTpEven p k else repTpInf p

/-- Constructive coset index in 0..p for M in Delta_0(p). -/
private def cosetIdx0 (p : Nat) (M : Int × Int × Int × Int) : Nat :=
  if M.1 % (p : Int) == 0 && M.2.2.1 % (p : Int) == 0 then
    p
  else
    let u := intGcdA M.1 M.2.2.1
    let v := intGcdB M.1 M.2.2.1
    ((u * M.2.1 + v * M.2.2.2) % (p : Int)).toNat

private theorem cosetIdx0_spec {p : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    {M : Int × Int × Int × Int} (hM : inDelta0 p M) :
    cosetIdx0 p M < p + 1 ∧ ∃ g, inGamma0 g ∧ M = matMul g (repTp0Ext p (cosetIdx0 p M)) := by
  rcases M with ⟨a, b, c, d⟩
  rcases hM with ⟨hdet, hc⟩
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  unfold cosetIdx0
  by_cases hdiv : (a % (p : Int) == 0 && c % (p : Int) == 0) = true
  · rw [if_pos hdiv]
    refine ⟨by omega, ?_⟩
    have hdiv' : a % (p : Int) = 0 ∧ c % (p : Int) = 0 := by
      cases h1 : (a % (p : Int) == 0) <;> cases h2 : (c % (p : Int) == 0) <;> simp_all
    have ha_eq : a = (p : Int) * (a / (p : Int)) := by
      have := Int.mul_ediv_add_emod a (p : Int); omega
    have hc_eq : c = (p : Int) * (c / (p : Int)) := by
      have := Int.mul_ediv_add_emod c (p : Int); omega
    let a0 := a / (p : Int)
    let c0 := c / (p : Int)
    have hdet0 : a0 * d - b * c0 = 1 := by
      have h0 : (p : Int) * (a0 * d - b * c0) = (p : Int) * 1 := by
        rw [Int.mul_sub, ← Int.mul_assoc, ← ha_eq, Int.mul_left_comm (p : Int) b c0, ← hc_eq]
        simp only [matDet] at hdet; rw [hdet]; omega
      exact Int.eq_of_mul_eq_mul_left (by omega) h0
    have hc0 : c0 % 2 = 0 := by
      have : ((p : Int) % 2) * (c0 % 2) % 2 = 0 := by
        rw [← Int.mul_emod, ← hc_eq]; exact hc
      have hp2 : (p : Int) % 2 = 1 := by omega
      rw [hp2] at this; omega
    refine ⟨(a0, b, c0, d), ⟨hdet0, hc0⟩, ?_⟩
    simp only [repTp0Ext, Nat.lt_irrefl, ↓reduceIte, repTpInf, matMul]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · dsimp only [a0]; rw [Int.mul_comm (a / (p : Int))]; omega
    · omega
    · dsimp only [c0]; rw [Int.mul_comm (c / (p : Int))]; omega
    · omega
  · rw [if_neg hdiv]
    have hgcd1 : Int.gcd a c = 1 := by
      rcases int_gcd_one_or_dvd_prime hp a c ⟨b, d, hdet⟩ with ⟨⟨ka, hka⟩, ⟨kc, hkc⟩⟩ | h1
      · exfalso
        have h1 : a % (p : Int) = 0 := by rw [hka]; exact Int.mul_emod_right (p : Int) ka
        have h2 : c % (p : Int) = 0 := by rw [hkc]; exact Int.mul_emod_right (p : Int) kc
        have ht : (a % (p : Int) == 0 && c % (p : Int) == 0) = true := by simp [h1, h2]
        exact hdiv ht
      · exact h1
    let u := intGcdA a c
    let v := intGcdB a c
    have hbez : u * a + v * c = 1 := int_bezout hgcd1
    let k := u * b + v * d
    let q := k / (p : Int)
    let rInt := k % (p : Int)
    have hr_nonneg : 0 ≤ rInt := Int.emod_nonneg k (by omega)
    have hr_lt : rInt < (p : Int) := Int.emod_lt_of_pos k hp_pos
    let r := rInt.toNat
    have hr_nat : r < p := by omega
    have hr_cast : (r : Int) = rInt := Int.toNat_of_nonneg hr_nonneg
    have hk_eq : (p : Int) * q + (r : Int) = k := by
      rw [hr_cast]; exact Int.mul_ediv_add_emod k (p : Int)
    refine ⟨by change r < p + 1; omega, ?_⟩
    let g1 : Int × Int × Int × Int := (a, -v, c, u)
    let g2 : Int × Int × Int × Int := (1, q, 0, 1)
    have hg1 : inGamma0 g1 := by
      refine ⟨?_, hc⟩
      simp only [inSL2Z, matDet, g1]
      rw [Int.neg_mul, Int.mul_comm a u]; omega
    have hg2 : inGamma0 g2 := ⟨by simp [inSL2Z, matDet, g2], rfl⟩
    refine ⟨matMul g1 g2, inGamma0_sub.2.1 g1 g2 hg1 hg2, ?_⟩
    change (a, b, c, d) = matMul (matMul g1 g2) (repTp0Ext p r)
    simp only [repTp0Ext, hr_nat, ↓reduceIte, repTp0]
    rw [matMul_assoc]
    have hprod : matMul g2 (1, (r : Int), 0, (p : Int)) = (1, k, 0, (p : Int)) := by
      simp only [g2, matMul]
      refine Prod.ext (by dsimp only; omega) (Prod.ext ?_ (Prod.ext (by dsimp only; omega) (by dsimp only; omega))); dsimp only
      rw [Int.mul_comm q (p : Int)]; omega
    rw [hprod]
    simp only [g1, matMul]
    have hdet' : a * d - b * c = (p : Int) := hdet
    have he2 : a * k + (-v) * (p : Int) = b := by
      have h1 : a * (u * b + v * d) - v * (a * d - b * c) = (u * a + v * c) * b := by
        simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
        have e1 : a * (u * b) = u * a * b := by rw [← Int.mul_assoc, Int.mul_comm a u]
        have e2 : a * (v * d) = v * (a * d) := by rw [← Int.mul_assoc, Int.mul_comm a v, Int.mul_assoc]
        have e3 : v * (b * c) = v * c * b := by rw [Int.mul_comm b c, ← Int.mul_assoc]
        rw [e1, e2, e3]; omega
      rw [hdet', hbez] at h1
      rw [Int.neg_mul]
      dsimp only [k]
      omega
    have he4 : c * k + u * (p : Int) = d := by
      have h1 : c * (u * b + v * d) + u * (a * d - b * c) = (u * a + v * c) * d := by
        simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
        have e1 : c * (u * b) = u * (b * c) := by rw [← Int.mul_assoc, Int.mul_comm c u, Int.mul_assoc, Int.mul_comm c b]
        have e2 : c * (v * d) = v * c * d := by rw [← Int.mul_assoc, Int.mul_comm c v]
        have e3 : u * (a * d) = u * a * d := by rw [← Int.mul_assoc]
        rw [e1, e2, e3]; omega
      rw [hdet', hbez] at h1
      dsimp only [k]
      omega
    refine Prod.ext (by dsimp only; omega) (Prod.ext he2.symm (Prod.ext (by dsimp only; omega) he4.symm))

private theorem repTp0Ext_inDelta0 {p k : Nat} (_hk : k < p + 1) :
    inDelta0 p (repTp0Ext p k) := by
  unfold repTp0Ext
  by_cases h : k < p
  · rw [if_pos h]; simp [inDelta0, repTp0, matDet]
  · rw [if_neg h]; simp [inDelta0, repTpInf, matDet]

private theorem repTp0Ext_disjoint {p : Nat} (hp : isPrimeNat p) {i j : Nat}
    (hi : i < p + 1) (hj : j < p + 1) {g : Int × Int × Int × Int} (hg : inGamma0 g)
    (heq : repTp0Ext p i = matMul g (repTp0Ext p j)) : i = j := by
  rcases g with ⟨g1, g2, g3, g4⟩
  rcases hg with ⟨hgd, _⟩
  have hp2 : 2 ≤ p := hp.1
  unfold repTp0Ext at heq
  by_cases hi' : i < p <;> by_cases hj' : j < p
  · rw [if_pos hi', if_pos hj'] at heq
    simp only [repTp0, matMul] at heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun t => t.2.1) heq
    have h3 := congrArg (fun t => t.2.2.1) heq
    have h4 := congrArg (fun t => t.2.2.2) heq
    simp only at h1 h2 h3 h4
    have hg1 : g1 = 1 := by omega
    have hg3 : g3 = 0 := by omega
    rw [hg1] at hgd h2
    rw [hg3] at hgd h4
    simp only [inSL2Z, matDet] at hgd
    have hg4 : g4 = 1 := by omega
    have hdiff : (i : Int) - (j : Int) = g2 * (p : Int) := by omega
    have hdiv : g2 = 0 := by
      rcases Int.lt_trichotomy g2 0 with hn | hz | hpos
      · have : g2 * (p : Int) ≤ (-1) * (p : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · exact hz
      · have : 1 * (p : Int) ≤ g2 * (p : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    rw [hdiv] at hdiff
    simp only [Int.zero_mul] at hdiff
    omega
  · rw [if_pos hi', if_neg hj'] at heq
    simp only [repTp0, repTpInf, matMul] at heq
    have h1 := congrArg Prod.fst heq
    simp only at h1
    have h1' : 1 = g1 * (p : Int) := by omega
    have habs : (1 : Int).natAbs = (g1 * (p : Int)).natAbs := by rw [← h1']
    rw [Int.natAbs_mul] at habs
    have hge : 1 ≤ g1.natAbs := by
      rcases Nat.eq_zero_or_pos g1.natAbs with h0 | hpos
      · rw [h0] at habs; simp at habs
      · exact hpos
    have : 2 ≤ g1.natAbs * p := by
      calc 2 ≤ 1 * p := by omega
      _ ≤ g1.natAbs * p := Nat.mul_le_mul_right p hge
    simp at habs; omega
  · rw [if_neg hi', if_pos hj'] at heq
    simp only [repTp0, repTpInf, matMul] at heq
    have h3 := congrArg (fun t => t.2.2.1) heq
    have h4 := congrArg (fun t => t.2.2.2) heq
    simp only at h3 h4
    have hg3 : g3 = 0 := by omega
    rw [hg3] at h4
    have h4' : 1 = g4 * (p : Int) := by omega
    have habs : (1 : Int).natAbs = (g4 * (p : Int)).natAbs := by rw [← h4']
    rw [Int.natAbs_mul] at habs
    have hge : 1 ≤ g4.natAbs := by
      rcases Nat.eq_zero_or_pos g4.natAbs with h0 | hpos
      · rw [h0] at habs; simp at habs
      · exact hpos
    have : 2 ≤ g4.natAbs * p := by
      calc 2 ≤ 1 * p := by omega
      _ ≤ g4.natAbs * p := Nat.mul_le_mul_right p hge
    simp at habs; omega
  · omega

/-- Constructive coset index in 0..p for M in Delta^0(p). -/
private def cosetIdxUpper0 (p : Nat) (M : Int × Int × Int × Int) : Nat :=
  if M.1 % (p : Int) == 0 && M.2.2.1 % (p : Int) == 0 then
    p
  else
    let u0 := intGcdA M.1 M.2.2.1
    let v0 := intGcdB M.1 M.2.2.1
    let u := if v0 % 2 == 0 then u0 else u0 + M.2.2.1
    let v := if v0 % 2 == 0 then v0 else v0 - M.1
    (((u * M.2.1 + v * M.2.2.2) / 2) % (p : Int)).toNat

private theorem cosetIdxUpper0_spec {p : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    {M : Int × Int × Int × Int} (hM : inDeltaUpper0 p M) :
    cosetIdxUpper0 p M < p + 1 ∧ ∃ g, inGammaUpper0 g ∧ M = matMul g (repTpEvenExt p (cosetIdxUpper0 p M)) := by
  rcases M with ⟨a, b, c, d⟩
  rcases hM with ⟨hdet, hb⟩
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  unfold cosetIdxUpper0
  by_cases hdiv : (a % (p : Int) == 0 && c % (p : Int) == 0) = true
  · rw [if_pos hdiv]
    refine ⟨by omega, ?_⟩
    have hdiv' : a % (p : Int) = 0 ∧ c % (p : Int) = 0 := by
      cases h1 : (a % (p : Int) == 0) <;> cases h2 : (c % (p : Int) == 0) <;> simp_all
    have ha_eq : a = (p : Int) * (a / (p : Int)) := by
      have := Int.mul_ediv_add_emod a (p : Int); omega
    have hc_eq : c = (p : Int) * (c / (p : Int)) := by
      have := Int.mul_ediv_add_emod c (p : Int); omega
    let a0 := a / (p : Int)
    let c0 := c / (p : Int)
    have hdet0 : a0 * d - b * c0 = 1 := by
      have h0 : (p : Int) * (a0 * d - b * c0) = (p : Int) * 1 := by
        rw [Int.mul_sub, ← Int.mul_assoc, ← ha_eq, Int.mul_left_comm (p : Int) b c0, ← hc_eq]
        simp only [matDet] at hdet; rw [hdet]; omega
      exact Int.eq_of_mul_eq_mul_left (by omega) h0
    refine ⟨(a0, b, c0, d), ⟨hdet0, hb⟩, ?_⟩
    simp only [repTpEvenExt, Nat.lt_irrefl, ↓reduceIte, repTpInf, matMul]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · dsimp only [a0]; rw [Int.mul_comm (a / (p : Int))]; omega
    · omega
    · dsimp only [c0]; rw [Int.mul_comm (c / (p : Int))]; omega
    · omega
  · rw [if_neg hdiv]
    have hgcd1 : Int.gcd a c = 1 := by
      rcases int_gcd_one_or_dvd_prime hp a c ⟨b, d, hdet⟩ with ⟨⟨ka, hka⟩, ⟨kc, hkc⟩⟩ | h1
      · exfalso
        have h1 : a % (p : Int) = 0 := by rw [hka]; exact Int.mul_emod_right (p : Int) ka
        have h2 : c % (p : Int) = 0 := by rw [hkc]; exact Int.mul_emod_right (p : Int) kc
        have ht : (a % (p : Int) == 0 && c % (p : Int) == 0) = true := by simp [h1, h2]
        exact hdiv ht
      · exact h1
    have ha_odd : a % 2 = 1 := by
      simp only [matDet] at hdet
      have hbc : (b * c) % 2 = 0 := by rw [Int.mul_emod, hb]; omega
      have had : (a * d) % 2 = 1 := by omega
      have : (a % 2) * (d % 2) % 2 = 1 := by rw [← Int.mul_emod]; exact had
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases ha2 with h0 | h1
      · rw [h0] at this; omega
      · exact h1
    let u0 := intGcdA a c
    let v0 := intGcdB a c
    have hbez0 : u0 * a + v0 * c = 1 := int_bezout hgcd1
    let u := if v0 % 2 == 0 then u0 else u0 + c
    let v := if v0 % 2 == 0 then v0 else v0 - a
    have hbez : u * a + v * c = 1 := by
      dsimp only [u, v]
      by_cases hv : (v0 % 2 == 0) = true
      · rw [if_pos hv, if_pos hv]; exact hbez0
      · rw [if_neg hv, if_neg hv, Int.add_mul, Int.sub_mul, Int.mul_comm c a]; omega
    have hv_even : v % 2 = 0 := by
      dsimp only [v]
      by_cases hv : (v0 % 2 == 0) = true
      · rw [if_pos hv]; exact beq_iff_eq.mp hv
      · rw [if_neg hv]
        have : v0 % 2 ≠ 0 := fun h0 => hv (beq_iff_eq.mpr h0)
        omega
    let k := u * b + v * d
    have hk_even : k % 2 = 0 := by
      have h1 : (u * b) % 2 = 0 := by rw [Int.mul_emod, hb]; omega
      have h2 : (v * d) % 2 = 0 := by rw [Int.mul_emod, hv_even]; omega
      omega
    let kHalf := k / 2
    have hk_half : 2 * kHalf = k := by
      have := Int.mul_ediv_add_emod k 2; omega
    let q := kHalf / (p : Int)
    let rInt := kHalf % (p : Int)
    have hr_nonneg : 0 ≤ rInt := Int.emod_nonneg kHalf (by omega)
    have hr_lt : rInt < (p : Int) := Int.emod_lt_of_pos kHalf hp_pos
    let r := rInt.toNat
    have hr_nat : r < p := by omega
    have hr_cast : (r : Int) = rInt := Int.toNat_of_nonneg hr_nonneg
    have hkh_eq : (p : Int) * q + (r : Int) = kHalf := by
      rw [hr_cast]; exact Int.mul_ediv_add_emod kHalf (p : Int)
    refine ⟨by change r < p + 1; omega, ?_⟩
    let g1 : Int × Int × Int × Int := (a, -v, c, u)
    let g2 : Int × Int × Int × Int := (1, 2 * q, 0, 1)
    have hg1 : inGammaUpper0 g1 := by
      refine ⟨?_, ?_⟩
      · simp only [inSL2Z, matDet, g1]
        rw [Int.neg_mul, Int.mul_comm a u]; omega
      · simp only [g1]; omega
    have hg2 : inGammaUpper0 g2 := ⟨by simp [inSL2Z, matDet, g2], by simp [g2]⟩
    refine ⟨matMul g1 g2, inGammaUpper0_sub.2.1 g1 g2 hg1 hg2, ?_⟩
    change (a, b, c, d) = matMul (matMul g1 g2) (repTpEvenExt p r)
    simp only [repTpEvenExt, hr_nat, ↓reduceIte, repTpEven]
    rw [matMul_assoc]
    have hprod : matMul g2 (1, 2 * (r : Int), 0, (p : Int)) = (1, k, 0, (p : Int)) := by
      simp only [g2, matMul]
      refine Prod.ext (by dsimp only; omega) (Prod.ext ?_ (Prod.ext (by dsimp only; omega) (by dsimp only; omega))); dsimp only
      have h1 : 2 * q * (p : Int) = 2 * ((p : Int) * q) := by
        rw [Int.mul_assoc, Int.mul_comm q (p : Int)]
      omega
    rw [hprod]
    simp only [g1, matMul]
    have hdet' : a * d - b * c = (p : Int) := hdet
    have he2 : a * k + (-v) * (p : Int) = b := by
      have h1 : a * (u * b + v * d) - v * (a * d - b * c) = (u * a + v * c) * b := by
        simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
        have e1 : a * (u * b) = u * a * b := by rw [← Int.mul_assoc, Int.mul_comm a u]
        have e2 : a * (v * d) = v * (a * d) := by rw [← Int.mul_assoc, Int.mul_comm a v, Int.mul_assoc]
        have e3 : v * (b * c) = v * c * b := by rw [Int.mul_comm b c, ← Int.mul_assoc]
        rw [e1, e2, e3]; omega
      rw [hdet', hbez] at h1
      rw [Int.neg_mul]
      dsimp only [k]
      omega
    have he4 : c * k + u * (p : Int) = d := by
      have h1 : c * (u * b + v * d) + u * (a * d - b * c) = (u * a + v * c) * d := by
        simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
        have e1 : c * (u * b) = u * (b * c) := by rw [← Int.mul_assoc, Int.mul_comm c u, Int.mul_assoc, Int.mul_comm c b]
        have e2 : c * (v * d) = v * c * d := by rw [← Int.mul_assoc, Int.mul_comm c v]
        have e3 : u * (a * d) = u * a * d := by rw [← Int.mul_assoc]
        rw [e1, e2, e3]; omega
      rw [hdet', hbez] at h1
      dsimp only [k]
      omega
    refine Prod.ext (by dsimp only; omega) (Prod.ext he2.symm (Prod.ext (by dsimp only; omega) he4.symm))

private theorem repTpEvenExt_inDeltaUpper0 {p k : Nat} (_hk : k < p + 1) :
    inDeltaUpper0 p (repTpEvenExt p k) := by
  unfold repTpEvenExt
  by_cases h : k < p
  · rw [if_pos h]; simp [inDeltaUpper0, repTpEven, matDet]
  · rw [if_neg h]; simp [inDeltaUpper0, repTpInf, matDet]

private theorem repTpEvenExt_inDeltaTheta {p k : Nat} (hp_odd : p % 2 = 1) (_hk : k < p + 1) :
    inDeltaTheta p (repTpEvenExt p k) := by
  unfold repTpEvenExt
  by_cases h : k < p
  · rw [if_pos h]
    refine ⟨by simp [repTpEven, matDet], ?_, ?_⟩ <;> simp [repTpEven] <;> omega
  · rw [if_neg h]
    refine ⟨by simp [repTpInf, matDet], ?_, ?_⟩ <;> simp [repTpInf] <;> omega

private theorem repTpEvenExt_disjoint_core {p : Nat} (hp : isPrimeNat p) {i j : Nat}
    (hi : i < p + 1) (hj : j < p + 1) {g : Int × Int × Int × Int}
    (hgd : matDet g = 1) (hgb : g.2.2.1 = 0 → g.2.1 % 2 = 0)
    (heq : repTpEvenExt p i = matMul g (repTpEvenExt p j)) : i = j := by
  rcases g with ⟨g1, g2, g3, g4⟩
  have hp2 : 2 ≤ p := hp.1
  unfold repTpEvenExt at heq
  by_cases hi' : i < p <;> by_cases hj' : j < p
  · rw [if_pos hi', if_pos hj'] at heq
    simp only [repTpEven, matMul] at heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun t => t.2.1) heq
    have h3 := congrArg (fun t => t.2.2.1) heq
    have h4 := congrArg (fun t => t.2.2.2) heq
    simp only at h1 h2 h3 h4
    have hg1 : g1 = 1 := by omega
    have hg3 : g3 = 0 := by omega
    have hg2_even : g2 % 2 = 0 := hgb hg3
    rw [hg1] at hgd h2
    rw [hg3] at hgd h4
    simp only [matDet] at hgd
    have hg4 : g4 = 1 := by omega
    let q := g2 / 2
    have hq : 2 * q = g2 := by omega
    have hdiff : (i : Int) - (j : Int) = q * (p : Int) := by
      have : 2 * ((i : Int) - (j : Int)) = 2 * (q * (p : Int)) := by
        rw [← Int.mul_assoc, hq]; omega
      omega
    have hdiv : q = 0 := by
      rcases Int.lt_trichotomy q 0 with hn | hz | hpos
      · have : q * (p : Int) ≤ (-1) * (p : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · exact hz
      · have : 1 * (p : Int) ≤ q * (p : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    rw [hdiv] at hdiff
    simp only [Int.zero_mul] at hdiff
    omega
  · rw [if_pos hi', if_neg hj'] at heq
    simp only [repTpEven, repTpInf, matMul] at heq
    have h1 := congrArg Prod.fst heq
    simp only at h1
    have h1' : 1 = g1 * (p : Int) := by omega
    have habs : (1 : Int).natAbs = (g1 * (p : Int)).natAbs := by rw [← h1']
    rw [Int.natAbs_mul] at habs
    have hge : 1 ≤ g1.natAbs := by
      rcases Nat.eq_zero_or_pos g1.natAbs with h0 | hpos
      · rw [h0] at habs; simp at habs
      · exact hpos
    have : 2 ≤ g1.natAbs * p := by
      calc 2 ≤ 1 * p := by omega
      _ ≤ g1.natAbs * p := Nat.mul_le_mul_right p hge
    simp at habs; omega
  · rw [if_neg hi', if_pos hj'] at heq
    simp only [repTpEven, repTpInf, matMul] at heq
    have h3 := congrArg (fun t => t.2.2.1) heq
    have h4 := congrArg (fun t => t.2.2.2) heq
    simp only at h3 h4
    have hg3 : g3 = 0 := by omega
    rw [hg3] at h4
    have h4' : 1 = g4 * (p : Int) := by omega
    have habs : (1 : Int).natAbs = (g4 * (p : Int)).natAbs := by rw [← h4']
    rw [Int.natAbs_mul] at habs
    have hge : 1 ≤ g4.natAbs := by
      rcases Nat.eq_zero_or_pos g4.natAbs with h0 | hpos
      · rw [h0] at habs; simp at habs
      · exact hpos
    have : 2 ≤ g4.natAbs * p := by
      calc 2 ≤ 1 * p := by omega
      _ ≤ g4.natAbs * p := Nat.mul_le_mul_right p hge
    simp at habs; omega
  · omega

private theorem repTpEvenExt_disjoint_Upper0 {p : Nat} (hp : isPrimeNat p) {i j : Nat}
    (hi : i < p + 1) (hj : j < p + 1) {g : Int × Int × Int × Int} (hg : inGammaUpper0 g)
    (heq : repTpEvenExt p i = matMul g (repTpEvenExt p j)) : i = j :=
  repTpEvenExt_disjoint_core hp hi hj hg.1 (fun _ => hg.2) heq

private theorem repTpEvenExt_disjoint_Theta {p : Nat} (hp : isPrimeNat p) {i j : Nat}
    (hi : i < p + 1) (hj : j < p + 1) {g : Int × Int × Int × Int} (hg : inGammaTheta g)
    (heq : repTpEvenExt p i = matMul g (repTpEvenExt p j)) : i = j :=
  repTpEvenExt_disjoint_core hp hi hj hg.1
    (fun hc => by rcases hg.2 with ⟨_, h2, _, _⟩ | ⟨_, _, h3, _⟩ <;> omega) heq

/-- Shift bijection on 0..p induced by conjugating repTpEvenExt by matT. -/
private def shiftT (p k : Nat) : Nat :=
  if k < p then (k + (p - 1) / 2) % p else p

private theorem shiftT_conj_rep {p : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    {k : Nat} (_hk : k < p + 1) :
    shiftT p k < p + 1 ∧
      ∃ g, inGammaTheta g ∧ matConj matT (repTpEvenExt p k) = matMul g (repTpEvenExt p (shiftT p k)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  unfold shiftT repTpEvenExt
  by_cases h : k < p
  · rw [if_pos h, if_pos h]
    let m := k + (p - 1) / 2
    have hlt : m % p < p := Nat.mod_lt m hp_pos
    rw [if_pos hlt]
    refine ⟨by dsimp only [m] at hlt; omega, ?_⟩
    let q := m / p
    have hm_eq : p * q + m % p = m := Nat.div_add_mod m p
    let g : Int × Int × Int × Int := (1, 2 * (q : Int), 0, 1)
    have hg : inGammaTheta g := by
      refine ⟨by simp [inSL2Z, matDet, g], Or.inl ?_⟩
      simp only [g]; omega
    refine ⟨g, hg, ?_⟩
    simp only [matConj, matT, matAdj, repTpEven, matMul, g]
    refine Prod.ext (by dsimp only; omega) (Prod.ext ?_ (Prod.ext (by dsimp only; omega) (by dsimp only; omega))); dsimp only
    have h1 : 2 * (q : Int) * (p : Int) = 2 * ((p : Int) * (q : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (q : Int) (p : Int)]
    have h2 : (p : Int) * (q : Int) + (m % p : Int) = (m : Int) := by
      have h0 : ((p * q + m % p : Nat) : Int) = (m : Int) := by rw [hm_eq]
      rw [Int.natCast_add, Int.natCast_mul] at h0
      exact h0
    dsimp only [m] at h2
    have h3 : 2 * (((p - 1) / 2 : Nat) : Int) = (p : Int) - 1 := by omega
    omega
  · rw [if_neg h, if_neg h, if_neg (Nat.lt_irrefl p)]
    refine ⟨by omega, ?_⟩
    let g : Int × Int × Int × Int := (1, 1 - (p : Int), 0, 1)
    have hg : inGammaTheta g := by
      refine ⟨by simp [inSL2Z, matDet, g], Or.inl ?_⟩
      simp only [g]; omega
    refine ⟨g, hg, ?_⟩
    simp only [matConj, matT, matAdj, repTpInf, matMul, g]
    refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))

/-- Constructive coset index in 0..p for M in Delta_theta(p). -/
private def cosetIdxTheta (p : Nat) (M : Int × Int × Int × Int) : Nat :=
  shiftT p (cosetIdxUpper0 p (matConj (matAdj matT) M))

private theorem cosetIdxTheta_spec {p : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    {M : Int × Int × Int × Int} (hM : inDeltaTheta p M) :
    cosetIdxTheta p M < p + 1 ∧ ∃ g, inGammaTheta g ∧ M = matMul g (repTpEvenExt p (cosetIdxTheta p M)) := by
  have hM0 : inDeltaUpper0 p (matConj (matAdj matT) M) := by
    rw [inDeltaUpper0_iff_conj_T hp_odd, matConj_inv_right matDet_T]
    exact hM
  obtain ⟨hk, g0, hg0, hdec⟩ := cosetIdxUpper0_spec hp hp_odd hM0
  obtain ⟨hs, g1, hg1, hsh⟩ := shiftT_conj_rep hp hp_odd hk
  refine ⟨hs, matMul (matConj matT g0) g1, ?_, ?_⟩
  · exact inGammaTheta_sub.2.1 _ _ ((inGammaUpper0_iff_conj_T g0).mp hg0) hg1
  · change M = matMul (matMul (matConj matT g0) g1) (repTpEvenExt p (shiftT p (cosetIdxUpper0 p (matConj (matAdj matT) M))))
    calc M = matConj matT (matConj (matAdj matT) M) := (matConj_inv_right matDet_T M).symm
      _ = matConj matT (matMul g0 (repTpEvenExt p (cosetIdxUpper0 p (matConj (matAdj matT) M)))) :=
          congrArg (matConj matT) hdec
      _ = matMul (matConj matT g0) (matConj matT (repTpEvenExt p (cosetIdxUpper0 p (matConj (matAdj matT) M)))) :=
          matConj_mul matDet_T _ _
      _ = matMul (matConj matT g0) (matMul g1 (repTpEvenExt p (shiftT p (cosetIdxUpper0 p (matConj (matAdj matT) M))))) := by
          rw [hsh]
      _ = matMul (matMul (matConj matT g0) g1) (repTpEvenExt p (shiftT p (cosetIdxUpper0 p (matConj (matAdj matT) M)))) :=
          (matMul_assoc _ _ _).symm

end Part2

/-! ### Section 5: Part 3 — Atkin-Lehner U_2 Double Cosets -/

section Part3

private theorem inDelta0Two_iff_conj_S (M : Int × Int × Int × Int) :
    inDelta0Two M ↔ inDeltaUpper0Two (matConj matS M) := by
  rcases M with ⟨a, b, c, d⟩
  simp only [inDelta0Two, inDeltaUpper0Two]; rw [matDet_conj matDet_S]; simp only [matConj, matS, matMul, matAdj]
  constructor <;> intro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> omega

private theorem inDeltaUpper0Two_iff_conj_T (M : Int × Int × Int × Int) :
    inDeltaUpper0Two M ↔ inDeltaThetaTwo (matConj matT M) := by
  rcases M with ⟨a, b, c, d⟩
  simp only [inDeltaUpper0Two, inDeltaThetaTwo]; rw [matDet_conj matDet_T]; simp only [matConj, matT, matMul, matAdj, matDet]
  constructor
  · intro ⟨hdet, hd, hb⟩
    have ha : a % 2 = 0 := by
      have hbc : (b * c) % 2 = 0 := by rw [Int.mul_emod, hb]; omega
      have had : (a * d) % 2 = 0 := by omega
      have : (a % 2) * (d % 2) % 2 = 0 := by rw [← Int.mul_emod]; exact had
      rw [hd] at this; omega
    refine ⟨hdet, ?_, ?_, ?_⟩ <;> omega
  · intro ⟨hdet, h1, h2, h3⟩
    refine ⟨hdet, ?_, ?_⟩ <;> omega

private theorem inDelta0Two_iff_conj_GTheta (M : Int × Int × Int × Int) :
    inDelta0Two M ↔ inDeltaThetaTwo (matConj matGTheta M) := by
  rw [matConj_GTheta, ← inDeltaUpper0Two_iff_conj_T, ← inDelta0Two_iff_conj_S]

private theorem inDelta0Two_closure {g M : Int × Int × Int × Int}
    (hg : inGamma0 g) (hM : inDelta0Two M) :
    inDelta0Two (matMul g M) ∧ inDelta0Two (matMul M g) := by
  rcases g with ⟨g1, g2, g3, g4⟩
  rcases M with ⟨m1, m2, m3, m4⟩
  rcases hg with ⟨hgd, hgc⟩
  rcases hM with ⟨hMd, hm1, hm3⟩
  have hg1 : g1 % 2 = 1 := by
    simp only [inSL2Z, matDet] at hgd
    have hbc : (g2 * g3) % 2 = 0 := by rw [Int.mul_emod, hgc]; omega
    have had : (g1 * g4) % 2 = 1 := by omega
    have : (g1 % 2) * (g4 % 2) % 2 = 1 := by rw [← Int.mul_emod]; exact had
    have h2 : g1 % 2 = 0 ∨ g1 % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · rw [h0] at this; omega
    · exact h1
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · rw [matDet_mul, hgd, hMd]; rfl
    · simp only [matMul]
      have h1 : (g1 * m1) % 2 = 1 := by rw [Int.mul_emod, hg1, hm1]; rfl
      have h2 : (g2 * m3) % 2 = 0 := by rw [Int.mul_emod, hm3]; omega
      omega
    · simp only [matMul]
      have h1 : (g3 * m1) % 2 = 0 := by rw [Int.mul_emod, hgc]; omega
      have h2 : (g4 * m3) % 2 = 0 := by rw [Int.mul_emod, hm3]; omega
      omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [matDet_mul, hMd, hgd]; rfl
    · simp only [matMul]
      have h1 : (m1 * g1) % 2 = 1 := by rw [Int.mul_emod, hm1, hg1]; rfl
      have h2 : (m2 * g3) % 2 = 0 := by rw [Int.mul_emod, hgc]; omega
      omega
    · simp only [matMul]
      have h1 : (m3 * g1) % 2 = 0 := by rw [Int.mul_emod, hm3]; omega
      have h2 : (m4 * g3) % 2 = 0 := by rw [Int.mul_emod, hgc]; omega
      omega

private theorem inDeltaUpper0Two_closure {g M : Int × Int × Int × Int}
    (hg : inGammaUpper0 g) (hM : inDeltaUpper0Two M) :
    inDeltaUpper0Two (matMul g M) ∧ inDeltaUpper0Two (matMul M g) := by
  rw [← matConj_inv_right matDet_S g] at hg
  rw [← matConj_inv_right matDet_S M] at hM
  rw [← inGamma0_iff_conj_S] at hg
  rw [← inDelta0Two_iff_conj_S] at hM
  have ⟨h1, h2⟩ := inDelta0Two_closure hg hM
  rw [inDelta0Two_iff_conj_S, matConj_mul matDet_S, matConj_inv_right matDet_S, matConj_inv_right matDet_S] at h1 h2
  exact ⟨h1, h2⟩

private theorem inDeltaThetaTwo_closure {g M : Int × Int × Int × Int}
    (hg : inGammaTheta g) (hM : inDeltaThetaTwo M) :
    inDeltaThetaTwo (matMul g M) ∧ inDeltaThetaTwo (matMul M g) := by
  rw [← matConj_inv_right matDet_T g] at hg
  rw [← matConj_inv_right matDet_T M] at hM
  rw [← inGammaUpper0_iff_conj_T] at hg
  rw [← inDeltaUpper0Two_iff_conj_T] at hM
  have ⟨h1, h2⟩ := inDeltaUpper0Two_closure hg hM
  rw [inDeltaUpper0Two_iff_conj_T, matConj_mul matDet_T, matConj_inv_right matDet_T, matConj_inv_right matDet_T] at h1 h2
  exact ⟨h1, h2⟩

private theorem repU2_conj_S (b : Bool) :
    matConj matS (repU2Gamma0 b) = repU2GammaUpper0 b := by
  cases b <;> rfl

private theorem repU2_conj_T (b : Bool) :
    matConj matT (repU2GammaUpper0 b) = repU2GammaTheta b := by
  cases b <;> rfl

private theorem repU2_conj_GTheta (b : Bool) :
    matConj matGTheta (repU2Gamma0 b) = repU2GammaTheta b := by
  rw [matConj_GTheta, repU2_conj_S, repU2_conj_T]

private theorem decomp_Delta0Two {M : Int × Int × Int × Int} (hM : inDelta0Two M) :
    ∃ b g, inGamma0 g ∧ M = matMul g (repU2Gamma0 b) := by
  rcases M with ⟨a, b, c, d⟩
  rcases hM with ⟨hdet, ha, hc⟩
  simp only [matDet] at hdet
  have hgcd : Int.gcd a c = 1 := int_gcd_one_of_odd_det2 a b c d hdet ha
  let u := intGcdA a c
  let v := intGcdB a c
  have hbez : u * a + v * c = 1 := int_bezout hgcd
  let k := u * b + v * d
  let q := k / 2
  let r := k % 2
  let g1 : Int × Int × Int × Int := (a, -v, c, u)
  let g2 : Int × Int × Int × Int := (1, q, 0, 1)
  have hg1 : inGamma0 g1 := by
    refine ⟨?_, hc⟩
    simp only [inSL2Z, matDet, g1]
    rw [Int.neg_mul, Int.mul_comm a u]; omega
  have hg2 : inGamma0 g2 := ⟨by simp [inSL2Z, matDet, g2], rfl⟩
  have hprod_main : matMul g1 (1, k, 0, 2) = (a, b, c, d) := by
    simp only [g1, matMul]
    have hdet' : a * d - b * c = 2 := hdet
    have he2 : a * k + (-v) * 2 = b := by
      have h1 : a * (u * b + v * d) - v * (a * d - b * c) = (u * a + v * c) * b := by
        simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
        have e1 : a * (u * b) = u * a * b := by rw [← Int.mul_assoc, Int.mul_comm a u]
        have e2 : a * (v * d) = v * (a * d) := by rw [← Int.mul_assoc, Int.mul_comm a v, Int.mul_assoc]
        have e3 : v * (b * c) = v * c * b := by rw [Int.mul_comm b c, ← Int.mul_assoc]
        rw [e1, e2, e3]; omega
      rw [hdet', hbez] at h1
      rw [Int.neg_mul]
      dsimp only [k]
      omega
    have he4 : c * k + u * 2 = d := by
      have h1 : c * (u * b + v * d) + u * (a * d - b * c) = (u * a + v * c) * d := by
        simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
        have e1 : c * (u * b) = u * (b * c) := by rw [← Int.mul_assoc, Int.mul_comm c u, Int.mul_assoc, Int.mul_comm c b]
        have e2 : c * (v * d) = v * c * d := by rw [← Int.mul_assoc, Int.mul_comm c v]
        have e3 : u * (a * d) = u * a * d := by rw [← Int.mul_assoc]
        rw [e1, e2, e3]; omega
      rw [hdet', hbez] at h1
      dsimp only [k]
      omega
    refine Prod.ext (by dsimp only; omega) (Prod.ext he2 (Prod.ext (by dsimp only; omega) he4))
  by_cases hr : r = 0
  · refine ⟨false, matMul g1 g2, inGamma0_sub.2.1 g1 g2 hg1 hg2, ?_⟩
    rw [matMul_assoc]
    have hg2r : matMul g2 (repU2Gamma0 false) = (1, k, 0, 2) := by
      change matMul (1, q, 0, 1) (1, 0, 0, 2) = (1, k, 0, 2)
      simp only [matMul]
      refine Prod.ext (by dsimp only; omega) (Prod.ext ?_ (Prod.ext (by dsimp only; omega) (by dsimp only; omega))); dsimp only
      omega
    rw [hg2r, hprod_main]
  · refine ⟨true, matMul g1 g2, inGamma0_sub.2.1 g1 g2 hg1 hg2, ?_⟩
    rw [matMul_assoc]
    have hg2r : matMul g2 (repU2Gamma0 true) = (1, k, 0, 2) := by
      change matMul (1, q, 0, 1) (1, 1, 0, 2) = (1, k, 0, 2)
      simp only [matMul]
      refine Prod.ext (by dsimp only; omega) (Prod.ext ?_ (Prod.ext (by dsimp only; omega) (by dsimp only; omega))); dsimp only
      omega
    rw [hg2r, hprod_main]

private theorem disjoint_U2Gamma0 {g : Int × Int × Int × Int} (hg : inGamma0 g) :
    repU2Gamma0 false ≠ matMul g (repU2Gamma0 true) := by
  rcases g with ⟨g1, g2, g3, g4⟩
  rcases hg with ⟨hgd, _⟩
  intro heq
  change (1, 0, 0, 2) = matMul (g1, g2, g3, g4) (1, 1, 0, 2) at heq
  simp only [matMul] at heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg (fun t => t.2.1) heq
  have h3 := congrArg (fun t => t.2.2.1) heq
  simp only at h1 h2 h3
  have hg1 : g1 = 1 := by omega
  have hg3 : g3 = 0 := by omega
  rw [hg1] at h2
  omega

private theorem decomp_DeltaUpper0Two {M : Int × Int × Int × Int} (hM : inDeltaUpper0Two M) :
    ∃ b g, inGammaUpper0 g ∧ M = matMul g (repU2GammaUpper0 b) := by
  have hM0 : inDelta0Two (matConj (matAdj matS) M) := by
    rw [inDelta0Two_iff_conj_S, matConj_inv_right matDet_S]; exact hM
  obtain ⟨b, g0, hg0, hdec⟩ := decomp_Delta0Two hM0
  refine ⟨b, matConj matS g0, (inGamma0_iff_conj_S g0).mp hg0, ?_⟩
  have h1 : M = matConj matS (matConj (matAdj matS) M) := (matConj_inv_right matDet_S M).symm
  rw [h1, hdec, matConj_mul matDet_S, repU2_conj_S]

private theorem disjoint_U2GammaUpper0 {g : Int × Int × Int × Int} (hg : inGammaUpper0 g) :
    repU2GammaUpper0 false ≠ matMul g (repU2GammaUpper0 true) := by
  intro heq
  have h1 : matConj (matAdj matS) (repU2GammaUpper0 false) =
      matMul (matConj (matAdj matS) g) (matConj (matAdj matS) (repU2GammaUpper0 true)) := by
    rw [← matConj_mul (by rw [matDet_adj, matDet_S]), heq]
  rw [← repU2_conj_S false, ← repU2_conj_S true,
      matConj_inv_left matDet_S, matConj_inv_left matDet_S] at h1
  have hg0 : inGamma0 (matConj (matAdj matS) g) := by
    rw [inGamma0_iff_conj_S, matConj_inv_right matDet_S]; exact hg
  exact disjoint_U2Gamma0 hg0 h1

private theorem decomp_DeltaThetaTwo {M : Int × Int × Int × Int} (hM : inDeltaThetaTwo M) :
    ∃ b g, inGammaTheta g ∧ M = matMul g (repU2GammaTheta b) := by
  have hM0 : inDeltaUpper0Two (matConj (matAdj matT) M) := by
    rw [inDeltaUpper0Two_iff_conj_T, matConj_inv_right matDet_T]; exact hM
  obtain ⟨b, g0, hg0, hdec⟩ := decomp_DeltaUpper0Two hM0
  refine ⟨b, matConj matT g0, (inGammaUpper0_iff_conj_T g0).mp hg0, ?_⟩
  have h1 : M = matConj matT (matConj (matAdj matT) M) := (matConj_inv_right matDet_T M).symm
  rw [h1, hdec, matConj_mul matDet_T, repU2_conj_T]

private theorem disjoint_U2GammaTheta {g : Int × Int × Int × Int} (hg : inGammaTheta g) :
    repU2GammaTheta false ≠ matMul g (repU2GammaTheta true) := by
  intro heq
  have h1 : matConj (matAdj matT) (repU2GammaTheta false) =
      matMul (matConj (matAdj matT) g) (matConj (matAdj matT) (repU2GammaTheta true)) := by
    rw [← matConj_mul (by rw [matDet_adj, matDet_T]), heq]
  rw [← repU2_conj_T false, ← repU2_conj_T true,
      matConj_inv_left matDet_T, matConj_inv_left matDet_T] at h1
  have hg0 : inGammaUpper0 (matConj (matAdj matT) g) := by
    rw [inGammaUpper0_iff_conj_T, matConj_inv_right matDet_T]; exact hg
  exact disjoint_U2GammaUpper0 hg0 h1

end Part3

/-! ### Section 6: Constructive Finite Sum Permutation and Double-Sum Helpers -/

section SumPerm

private theorem sumNat_congr {V : Type} {vzero : V} {vadd : V → V → V} :
    ∀ (n : Nat) (F G : Nat → V), (∀ i, i < n → F i = G i) →
      sumNat vzero vadd n F = sumNat vzero vadd n G := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro F G h
    simp only [sumNat]
    rw [ih F G (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumNat_add {V : Type} {vzero : V} {vadd : V → V → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hzero : ∀ x, vadd vzero x = x) :
    ∀ (n : Nat) (F G : Nat → V),
      sumNat vzero vadd n (fun i => vadd (F i) (G i)) =
        vadd (sumNat vzero vadd n F) (sumNat vzero vadd n G) := by
  intro n
  induction n with
  | zero => intro _ _; simp [sumNat, hzero]
  | succ n ih =>
    intro F G
    simp only [sumNat]
    rw [ih F G, hassoc, ← hassoc (sumNat vzero vadd n G),
        hcomm (sumNat vzero vadd n G) (F n), hassoc, ← hassoc]

private theorem sumNat_act {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    (hact_zero : ∀ A, 0 < matDet A → act vzero A = vzero)
    {A : Int × Int × Int × Int} (hA : 0 < matDet A) :
    ∀ (n : Nat) (F : Nat → V),
      act (sumNat vzero vadd n F) A = sumNat vzero vadd n (fun i => act (F i) A) := by
  intro n
  induction n with
  | zero => intro _; exact hact_zero A hA
  | succ n ih =>
    intro F
    simp only [sumNat]
    rw [hact_add _ _ A hA, ih F]

private theorem sumNat_extract {V : Type} {vzero : V} {vadd : V → V → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x) :
    ∀ (n : Nat) (k : Nat), k < n + 1 → ∀ (F : Nat → V),
      sumNat vzero vadd (n + 1) F =
        vadd (sumNat vzero vadd n (fun i => if i < k then F i else F (i + 1))) (F k) := by
  intro n
  induction n with
  | zero =>
    intro k hk F
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    intro k hk F
    by_cases hkn : k = n + 1
    · subst hkn
      simp only [sumNat]
      congr 1
      refine sumNat_congr (n + 1) F (fun i => if i < n + 1 then F i else F (i + 1)) ?_
      intro i hi
      rw [if_pos hi]
    · have hk' : k < n + 1 := by omega
      have hstep : sumNat vzero vadd (n + 2) F = vadd (sumNat vzero vadd (n + 1) F) (F (n + 1)) := rfl
      rw [hstep, ih k hk' F, hassoc, hcomm (F k) (F (n + 1)), ← hassoc]
      congr 1
      have hstep2 : sumNat vzero vadd (n + 1) (fun i => if i < k then F i else F (i + 1)) =
          vadd (sumNat vzero vadd n (fun i => if i < k then F i else F (i + 1)))
               (if n < k then F n else F (n + 1)) := rfl
      rw [hstep2, if_neg (by omega)]

private theorem sumNat_perm {V : Type} {vzero : V} {vadd : V → V → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x) :
    ∀ (n : Nat) (F G : Nat → V) (σ τ : Nat → Nat),
      (∀ i, i < n → σ i < n ∧ τ (σ i) = i) →
      (∀ j, j < n → τ j < n ∧ σ (τ j) = j) →
      (∀ i, i < n → F i = G (σ i)) →
      sumNat vzero vadd n F = sumNat vzero vadd n G := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ n ih =>
    intro F G σ τ hστ hτσ hFG
    let k := σ n
    have hk : k < n + 1 := (hστ n (by omega)).1
    have hτk : τ k = n := (hστ n (by omega)).2
    rw [sumNat_extract hassoc hcomm n k hk G]
    simp only [sumNat]
    rw [hFG n (by omega)]
    congr 1
    let σ' : Nat → Nat := fun i =>
      let y := σ i
      if y < k then y else y - 1
    let τ' : Nat → Nat := fun j =>
      if j < k then τ j else τ (j + 1)
    let G' : Nat → V := fun j => if j < k then G j else G (j + 1)
    apply ih F G' σ' τ'
    · intro i hi
      have hσi := hστ i (by omega)
      have hne : σ i ≠ k := by
        intro heq
        have : i = n := by rw [← hσi.2, heq, hτk]
        omega
      dsimp only [σ', τ']
      by_cases hlt : σ i < k
      · rw [if_pos hlt, if_pos hlt]
        exact ⟨by omega, hσi.2⟩
      · rw [if_neg hlt, if_neg (by omega)]
        have hsub : σ i - 1 + 1 = σ i := by omega
        rw [hsub]
        exact ⟨by omega, hσi.2⟩
    · intro j hj
      dsimp only [σ', τ']
      by_cases hlt : j < k
      · rw [if_pos hlt]
        have hτj := hτσ j (by omega)
        have hne : τ j ≠ n := by
          intro heq
          have : j = k := by rw [← hτj.2, heq]
          omega
        rw [hτj.2, if_pos hlt]
        exact ⟨by omega, rfl⟩
      · rw [if_neg hlt]
        have hτj := hτσ (j + 1) (by omega)
        have hne : τ (j + 1) ≠ n := by
          intro heq
          have : j + 1 = k := by rw [← hτj.2, heq]
          omega
        rw [hτj.2, if_neg (by omega)]
        exact ⟨by omega, by omega⟩
    · intro i hi
      have hσi := hστ i (by omega)
      have hne : σ i ≠ k := by
        intro heq
        have : i = n := by rw [← hσi.2, heq, hτk]
        omega
      rw [hFG i (by omega)]
      dsimp only [G', σ']
      by_cases hlt : σ i < k
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg (by omega)]
        have hsub : σ i - 1 + 1 = σ i := by omega
        rw [hsub]

private theorem sumNat_split {V : Type} {vzero : V} {vadd : V → V → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hzero : ∀ x, vadd vzero x = x) :
    ∀ (m n : Nat) (F : Nat → V),
      sumNat vzero vadd (m + n) F =
        vadd (sumNat vzero vadd m F) (sumNat vzero vadd n (fun j => F (m + j))) := by
  intro m n
  induction n with
  | zero =>
    intro F
    simp only [Nat.add_zero, sumNat]
    rw [hcomm, hzero]
  | succ n ih =>
    intro F
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    simp only [sumNat]
    rw [ih F, hassoc]

private theorem sumNat_mul_flatten {V : Type} {vzero : V} {vadd : V → V → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hzero : ∀ x, vadd vzero x = x) :
    ∀ (p q : Nat), 0 < q → ∀ (F : Nat → Nat → V),
      sumNat vzero vadd p (fun i => sumNat vzero vadd q (fun j => F i j)) =
        sumNat vzero vadd (p * q) (fun k => F (k / q) (k % q)) := by
  intro p
  induction p with
  | zero =>
    intro q _ F
    simp [sumNat]
  | succ p ih =>
    intro q hq F
    rw [Nat.succ_mul, sumNat_split hassoc hcomm hzero (p * q) q]
    simp only [sumNat]
    rw [ih q hq F]
    congr 1
    apply sumNat_congr
    intro j hj
    have hdiv : (p * q + j) / q = p := by
      rw [Nat.mul_comm p q, Nat.mul_add_div hq, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (p * q + j) % q = j := by
      rw [Nat.mul_comm p q, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [hdiv, hmod]

end SumPerm

/-! ### Section 7: Parts 4, 5, 6 — Invariance, Conjugation Intertwining, and Commutativity -/

section HeckeOps

private theorem heckeTp0_eq_sumExt {V : Type} (vzero : V) (vadd : V → V → V)
    (act : V → (Int × Int × Int × Int) → V) (p : Nat) (f : V) :
    heckeTp0 vzero vadd act p f = sumNat vzero vadd (p + 1) (fun k => act f (repTp0Ext p k)) := by
  simp only [heckeTp0, sumNat, repTp0Ext, Nat.lt_irrefl, ↓reduceIte]
  congr 1
  apply sumNat_congr
  intro i hi
  rw [if_pos hi]

private theorem heckeTpEven_eq_sumExt {V : Type} (vzero : V) (vadd : V → V → V)
    (act : V → (Int × Int × Int × Int) → V) (p : Nat) (f : V) :
    heckeTpEven vzero vadd act p f = sumNat vzero vadd (p + 1) (fun k => act f (repTpEvenExt p k)) := by
  simp only [heckeTpEven, sumNat, repTpEvenExt, Nat.lt_irrefl, ↓reduceIte]
  congr 1
  apply sumNat_congr
  intro i hi
  rw [if_pos hi]

private theorem heckeTp0_inv {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    (hact_zero : ∀ A, 0 < matDet A → act vzero A = vzero)
    {p : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    {f : V} (hf : ∀ g, inGamma0 g → act f g = f)
    {g : Int × Int × Int × Int} (hg : inGamma0 g) :
    act (heckeTp0 vzero vadd act p f) g = heckeTp0 vzero vadd act p f := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hg_pos : 0 < matDet g := by rw [hg.1]; decide
  have hg_adj : inGamma0 (matAdj g) := inGamma0_sub.2.2 g hg
  rw [heckeTp0_eq_sumExt, sumNat_act hact_add hact_zero hg_pos]
  let σ : Nat → Nat := fun k => cosetIdx0 p (matMul (repTp0Ext p k) g)
  let τ : Nat → Nat := fun k => cosetIdx0 p (matMul (repTp0Ext p k) (matAdj g))
  apply sumNat_perm hassoc hcomm (p + 1)
    (fun k => act (act f (repTp0Ext p k)) g) (fun k => act f (repTp0Ext p k)) σ τ
  · intro i hi
    have hD : inDelta0 p (matMul (repTp0Ext p i) g) :=
      (inDelta0_closure hg (repTp0Ext_inDelta0 hi)).2
    obtain ⟨hσlt, h1, hh1, heq1⟩ := cosetIdx0_spec hp hp_odd hD
    have hD2 : inDelta0 p (matMul (repTp0Ext p (σ i)) (matAdj g)) :=
      (inDelta0_closure hg_adj (repTp0Ext_inDelta0 hσlt)).2
    obtain ⟨hτlt, h2, hh2, heq2⟩ := cosetIdx0_spec hp hp_odd hD2
    refine ⟨hσlt, ?_⟩
    have hmul : repTp0Ext p i = matMul (matMul h1 h2) (repTp0Ext p (τ (σ i))) := by
      have h0 : matMul (matMul (repTp0Ext p i) g) (matAdj g) = repTp0Ext p i := by
        rw [matMul_assoc, matMul_adj_right hg.1, matMul_id_right]
      rw [← h0, heq1, matMul_assoc h1, heq2, ← matMul_assoc h1 h2]
    exact (repTp0Ext_disjoint hp hi hτlt (inGamma0_sub.2.1 h1 h2 hh1 hh2) hmul).symm
  · intro j hj
    have hD : inDelta0 p (matMul (repTp0Ext p j) (matAdj g)) :=
      (inDelta0_closure hg_adj (repTp0Ext_inDelta0 hj)).2
    obtain ⟨hτlt, h1, hh1, heq1⟩ := cosetIdx0_spec hp hp_odd hD
    have hD2 : inDelta0 p (matMul (repTp0Ext p (τ j)) g) :=
      (inDelta0_closure hg (repTp0Ext_inDelta0 hτlt)).2
    obtain ⟨hσlt, h2, hh2, heq2⟩ := cosetIdx0_spec hp hp_odd hD2
    refine ⟨hτlt, ?_⟩
    have hmul : repTp0Ext p j = matMul (matMul h1 h2) (repTp0Ext p (σ (τ j))) := by
      have h0 : matMul (matMul (repTp0Ext p j) (matAdj g)) g = repTp0Ext p j := by
        rw [matMul_assoc, matMul_adj_left hg.1, matMul_id_right]
      rw [← h0, heq1, matMul_assoc h1, heq2, ← matMul_assoc h1 h2]
    exact (repTp0Ext_disjoint hp hj hσlt (inGamma0_sub.2.1 h1 h2 hh1 hh2) hmul).symm
  · intro i hi
    have hri : 0 < matDet (repTp0Ext p i) := by rw [(repTp0Ext_inDelta0 hi).1]; exact hp_pos
    have hD : inDelta0 p (matMul (repTp0Ext p i) g) :=
      (inDelta0_closure hg (repTp0Ext_inDelta0 hi)).2
    obtain ⟨hσlt, h1, hh1, heq1⟩ := cosetIdx0_spec hp hp_odd hD
    have hh1_pos : 0 < matDet h1 := by rw [hh1.1]; decide
    have hrσ : 0 < matDet (repTp0Ext p (σ i)) := by rw [(repTp0Ext_inDelta0 hσlt).1]; exact hp_pos
    rw [hact_mul f _ g hri hg_pos, heq1, ← hact_mul f h1 _ hh1_pos hrσ, hf h1 hh1]

private theorem heckeTpUpper0_inv {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    (hact_zero : ∀ A, 0 < matDet A → act vzero A = vzero)
    {p : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    {f : V} (hf : ∀ g, inGammaUpper0 g → act f g = f)
    {g : Int × Int × Int × Int} (hg : inGammaUpper0 g) :
    act (heckeTpEven vzero vadd act p f) g = heckeTpEven vzero vadd act p f := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hg_pos : 0 < matDet g := by rw [hg.1]; decide
  have hg_adj : inGammaUpper0 (matAdj g) := inGammaUpper0_sub.2.2 g hg
  rw [heckeTpEven_eq_sumExt, sumNat_act hact_add hact_zero hg_pos]
  let σ : Nat → Nat := fun k => cosetIdxUpper0 p (matMul (repTpEvenExt p k) g)
  let τ : Nat → Nat := fun k => cosetIdxUpper0 p (matMul (repTpEvenExt p k) (matAdj g))
  apply sumNat_perm hassoc hcomm (p + 1)
    (fun k => act (act f (repTpEvenExt p k)) g) (fun k => act f (repTpEvenExt p k)) σ τ
  · intro i hi
    have hD : inDeltaUpper0 p (matMul (repTpEvenExt p i) g) :=
      (inDeltaUpper0_closure hg (repTpEvenExt_inDeltaUpper0 hi)).2
    obtain ⟨hσlt, h1, hh1, heq1⟩ := cosetIdxUpper0_spec hp hp_odd hD
    have hD2 : inDeltaUpper0 p (matMul (repTpEvenExt p (σ i)) (matAdj g)) :=
      (inDeltaUpper0_closure hg_adj (repTpEvenExt_inDeltaUpper0 hσlt)).2
    obtain ⟨hτlt, h2, hh2, heq2⟩ := cosetIdxUpper0_spec hp hp_odd hD2
    refine ⟨hσlt, ?_⟩
    have hmul : repTpEvenExt p i = matMul (matMul h1 h2) (repTpEvenExt p (τ (σ i))) := by
      have h0 : matMul (matMul (repTpEvenExt p i) g) (matAdj g) = repTpEvenExt p i := by
        rw [matMul_assoc, matMul_adj_right hg.1, matMul_id_right]
      rw [← h0, heq1, matMul_assoc h1, heq2, ← matMul_assoc h1 h2]
    exact (repTpEvenExt_disjoint_Upper0 hp hi hτlt (inGammaUpper0_sub.2.1 h1 h2 hh1 hh2) hmul).symm
  · intro j hj
    have hD : inDeltaUpper0 p (matMul (repTpEvenExt p j) (matAdj g)) :=
      (inDeltaUpper0_closure hg_adj (repTpEvenExt_inDeltaUpper0 hj)).2
    obtain ⟨hτlt, h1, hh1, heq1⟩ := cosetIdxUpper0_spec hp hp_odd hD
    have hD2 : inDeltaUpper0 p (matMul (repTpEvenExt p (τ j)) g) :=
      (inDeltaUpper0_closure hg (repTpEvenExt_inDeltaUpper0 hτlt)).2
    obtain ⟨hσlt, h2, hh2, heq2⟩ := cosetIdxUpper0_spec hp hp_odd hD2
    refine ⟨hτlt, ?_⟩
    have hmul : repTpEvenExt p j = matMul (matMul h1 h2) (repTpEvenExt p (σ (τ j))) := by
      have h0 : matMul (matMul (repTpEvenExt p j) (matAdj g)) g = repTpEvenExt p j := by
        rw [matMul_assoc, matMul_adj_left hg.1, matMul_id_right]
      rw [← h0, heq1, matMul_assoc h1, heq2, ← matMul_assoc h1 h2]
    exact (repTpEvenExt_disjoint_Upper0 hp hj hσlt (inGammaUpper0_sub.2.1 h1 h2 hh1 hh2) hmul).symm
  · intro i hi
    have hri : 0 < matDet (repTpEvenExt p i) := by rw [(repTpEvenExt_inDeltaUpper0 hi).1]; exact hp_pos
    have hD : inDeltaUpper0 p (matMul (repTpEvenExt p i) g) :=
      (inDeltaUpper0_closure hg (repTpEvenExt_inDeltaUpper0 hi)).2
    obtain ⟨hσlt, h1, hh1, heq1⟩ := cosetIdxUpper0_spec hp hp_odd hD
    have hh1_pos : 0 < matDet h1 := by rw [hh1.1]; decide
    have hrσ : 0 < matDet (repTpEvenExt p (σ i)) := by rw [(repTpEvenExt_inDeltaUpper0 hσlt).1]; exact hp_pos
    rw [hact_mul f _ g hri hg_pos, heq1, ← hact_mul f h1 _ hh1_pos hrσ, hf h1 hh1]

private theorem heckeTpTheta_inv {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    (hact_zero : ∀ A, 0 < matDet A → act vzero A = vzero)
    {p : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    {f : V} (hf : ∀ g, inGammaTheta g → act f g = f)
    {g : Int × Int × Int × Int} (hg : inGammaTheta g) :
    act (heckeTpEven vzero vadd act p f) g = heckeTpEven vzero vadd act p f := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hg_pos : 0 < matDet g := by rw [hg.1]; decide
  have hg_adj : inGammaTheta (matAdj g) := inGammaTheta_sub.2.2 g hg
  rw [heckeTpEven_eq_sumExt, sumNat_act hact_add hact_zero hg_pos]
  let σ : Nat → Nat := fun k => cosetIdxTheta p (matMul (repTpEvenExt p k) g)
  let τ : Nat → Nat := fun k => cosetIdxTheta p (matMul (repTpEvenExt p k) (matAdj g))
  apply sumNat_perm hassoc hcomm (p + 1)
    (fun k => act (act f (repTpEvenExt p k)) g) (fun k => act f (repTpEvenExt p k)) σ τ
  · intro i hi
    have hD : inDeltaTheta p (matMul (repTpEvenExt p i) g) :=
      (inDeltaTheta_closure hp_odd hg (repTpEvenExt_inDeltaTheta hp_odd hi)).2
    obtain ⟨hσlt, h1, hh1, heq1⟩ := cosetIdxTheta_spec hp hp_odd hD
    have hD2 : inDeltaTheta p (matMul (repTpEvenExt p (σ i)) (matAdj g)) :=
      (inDeltaTheta_closure hp_odd hg_adj (repTpEvenExt_inDeltaTheta hp_odd hσlt)).2
    obtain ⟨hτlt, h2, hh2, heq2⟩ := cosetIdxTheta_spec hp hp_odd hD2
    refine ⟨hσlt, ?_⟩
    have hmul : repTpEvenExt p i = matMul (matMul h1 h2) (repTpEvenExt p (τ (σ i))) := by
      have h0 : matMul (matMul (repTpEvenExt p i) g) (matAdj g) = repTpEvenExt p i := by
        rw [matMul_assoc, matMul_adj_right hg.1, matMul_id_right]
      rw [← h0, heq1, matMul_assoc h1, heq2, ← matMul_assoc h1 h2]
    exact (repTpEvenExt_disjoint_Theta hp hi hτlt (inGammaTheta_sub.2.1 h1 h2 hh1 hh2) hmul).symm
  · intro j hj
    have hD : inDeltaTheta p (matMul (repTpEvenExt p j) (matAdj g)) :=
      (inDeltaTheta_closure hp_odd hg_adj (repTpEvenExt_inDeltaTheta hp_odd hj)).2
    obtain ⟨hτlt, h1, hh1, heq1⟩ := cosetIdxTheta_spec hp hp_odd hD
    have hD2 : inDeltaTheta p (matMul (repTpEvenExt p (τ j)) g) :=
      (inDeltaTheta_closure hp_odd hg (repTpEvenExt_inDeltaTheta hp_odd hτlt)).2
    obtain ⟨hσlt, h2, hh2, heq2⟩ := cosetIdxTheta_spec hp hp_odd hD2
    refine ⟨hτlt, ?_⟩
    have hmul : repTpEvenExt p j = matMul (matMul h1 h2) (repTpEvenExt p (σ (τ j))) := by
      have h0 : matMul (matMul (repTpEvenExt p j) (matAdj g)) g = repTpEvenExt p j := by
        rw [matMul_assoc, matMul_adj_left hg.1, matMul_id_right]
      rw [← h0, heq1, matMul_assoc h1, heq2, ← matMul_assoc h1 h2]
    exact (repTpEvenExt_disjoint_Theta hp hj hσlt (inGammaTheta_sub.2.1 h1 h2 hh1 hh2) hmul).symm
  · intro i hi
    have hri : 0 < matDet (repTpEvenExt p i) := by rw [(repTpEvenExt_inDeltaTheta hp_odd hi).1]; exact hp_pos
    have hD : inDeltaTheta p (matMul (repTpEvenExt p i) g) :=
      (inDeltaTheta_closure hp_odd hg (repTpEvenExt_inDeltaTheta hp_odd hi)).2
    obtain ⟨hσlt, h1, hh1, heq1⟩ := cosetIdxTheta_spec hp hp_odd hD
    have hh1_pos : 0 < matDet h1 := by rw [hh1.1]; decide
    have hrσ : 0 < matDet (repTpEvenExt p (σ i)) := by rw [(repTpEvenExt_inDeltaTheta hp_odd hσlt).1]; exact hp_pos
    rw [hact_mul f _ g hri hg_pos, heq1, ← hact_mul f h1 _ hh1_pos hrσ, hf h1 hh1]

private theorem heckeU2_inv_core {V : Type} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    {inG : (Int × Int × Int × Int) → Prop}
    {inD : (Int × Int × Int × Int) → Prop}
    {rep : Bool → (Int × Int × Int × Int)}
    (hG_det : ∀ g, inG g → matDet g = 1)
    (hG_mul : ∀ a b, inG a → inG b → inG (matMul a b))
    (hG_adj : ∀ a, inG a → inG (matAdj a))
    (hD_rep : ∀ b, inD (rep b))
    (hD_det : ∀ M, inD M → matDet M = 2)
    (hD_clos : ∀ g M, inG g → inD M → inD (matMul M g))
    (hD_dec : ∀ M, inD M → ∃ b g, inG g ∧ M = matMul g (rep b))
    (hD_disj : ∀ g, inG g → rep false ≠ matMul g (rep true))
    {f : V} (hf : ∀ g, inG g → act f g = f)
    {g : Int × Int × Int × Int} (hg : inG g) :
    act (vadd (act f (rep false)) (act f (rep true))) g =
      vadd (act f (rep false)) (act f (rep true)) := by
  have hg_pos : 0 < matDet g := by rw [hG_det g hg]; decide
  have hr0 : 0 < matDet (rep false) := by rw [hD_det _ (hD_rep false)]; decide
  have hr1 : 0 < matDet (rep true) := by rw [hD_det _ (hD_rep true)]; decide
  obtain ⟨b0, h0, hh0, heq0⟩ := hD_dec _ (hD_clos g _ hg (hD_rep false))
  obtain ⟨b1, h1, hh1, heq1⟩ := hD_dec _ (hD_clos g _ hg (hD_rep true))
  have hh0_pos : 0 < matDet h0 := by rw [hG_det h0 hh0]; decide
  have hh1_pos : 0 < matDet h1 := by rw [hG_det h1 hh1]; decide
  have hne : b0 ≠ b1 := by
    intro hbe
    subst hbe
    have hmul : rep false = matMul (matMul h0 (matAdj h1)) (rep true) := by
      have hL : matMul (matMul (rep false) g) (matAdj g) = rep false := by
        rw [matMul_assoc, matMul_adj_right (hG_det g hg), matMul_id_right]
      have hR : matMul (matMul (rep true) g) (matAdj g) = rep true := by
        rw [matMul_assoc, matMul_adj_right (hG_det g hg), matMul_id_right]
      have hmid : matMul (matAdj h1) (matMul (rep true) g) = rep b0 := by
        rw [heq1, ← matMul_assoc, matMul_adj_left (hG_det h1 hh1), matMul_id_left]
      calc rep false = matMul (matMul (rep false) g) (matAdj g) := hL.symm
        _ = matMul (matMul h0 (rep b0)) (matAdj g) := by rw [heq0]
        _ = matMul (matMul h0 (matMul (matAdj h1) (matMul (rep true) g))) (matAdj g) := by rw [hmid]
        _ = matMul (matMul h0 (matAdj h1)) (matMul (matMul (rep true) g) (matAdj g)) := by
            simp only [matMul_assoc]
        _ = matMul (matMul h0 (matAdj h1)) (rep true) := by rw [hR]
    exact hD_disj _ (hG_mul h0 (matAdj h1) hh0 (hG_adj h1 hh1)) hmul
  rw [hact_add _ _ g hg_pos, hact_mul f _ g hr0 hg_pos, hact_mul f _ g hr1 hg_pos,
      heq0, heq1, ← hact_mul f h0 (rep b0) hh0_pos (by rw [hD_det _ (hD_rep b0)]; decide),
      ← hact_mul f h1 (rep b1) hh1_pos (by rw [hD_det _ (hD_rep b1)]; decide),
      hf h0 hh0, hf h1 hh1]
  cases b0 <;> cases b1
  · exact absurd rfl hne
  · rfl
  · exact hcomm _ _
  · exact absurd rfl hne

private theorem conj_inv_transport {V : Type}
    {act : V → (Int × Int × Int × Int) → V}
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    {g0 : Int × Int × Int × Int} (hg0 : matDet g0 = 1)
    {inG1 inG2 : (Int × Int × Int × Int) → Prop}
    (hconj : ∀ A, inG1 A ↔ inG2 (matConj g0 A))
    (hG2_det : ∀ A, inG2 A → matDet A = 1)
    {f : V} (hf : ∀ g, inG1 g → act f g = f) :
    ∀ g, inG2 g → act (act f (matAdj g0)) g = act f (matAdj g0) := by
  intro g hg
  have hg0_pos : 0 < matDet (matAdj g0) := by rw [matDet_adj, hg0]; decide
  have hg_pos : 0 < matDet g := by rw [hG2_det g hg]; decide
  have hg1 : inG1 (matConj (matAdj g0) g) := by
    rw [hconj, matConj_inv_right hg0]; exact hg
  have hg1_pos : 0 < matDet (matConj (matAdj g0) g) := by
    rw [matDet_conj (by rw [matDet_adj, hg0]), hG2_det g hg]; decide
  have hmat : matMul (matAdj g0) g = matMul (matConj (matAdj g0) g) (matAdj g0) := by
    simp only [matConj]
    rw [matAdj_adj, matMul_assoc (matMul (matAdj g0) g) g0 (matAdj g0),
        matMul_adj_right hg0, matMul_id_right]
  rw [hact_mul f (matAdj g0) g hg0_pos hg_pos, hmat, ← hact_mul f _ (matAdj g0) hg1_pos hg0_pos,
      hf _ hg1]

private theorem heckeTp_intertwine_S {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    (hact_zero : ∀ A, 0 < matDet A → act vzero A = vzero)
    {p : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    {f : V} (hf : ∀ g, inGamma0 g → act f g = f) :
    heckeTpEven vzero vadd act p (act f (matAdj matS)) =
      act (heckeTp0 vzero vadd act p f) (matAdj matS) := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hS_pos : 0 < matDet matS := by rw [matDet_S]; decide
  have hSa_pos : 0 < matDet (matAdj matS) := by rw [matDet_adj, matDet_S]; decide
  rw [heckeTpEven_eq_sumExt, heckeTp0_eq_sumExt, sumNat_act hact_add hact_zero hSa_pos]
  let σ : Nat → Nat := fun k => cosetIdx0 p (matConj (matAdj matS) (repTpEvenExt p k))
  let τ : Nat → Nat := fun k => cosetIdxUpper0 p (matConj matS (repTp0Ext p k))
  apply sumNat_perm hassoc hcomm (p + 1)
    (fun k => act (act f (matAdj matS)) (repTpEvenExt p k))
    (fun k => act (act f (repTp0Ext p k)) (matAdj matS)) σ τ
  · intro i hi
    have hD0 : inDelta0 p (matConj (matAdj matS) (repTpEvenExt p i)) := by
      rw [inDelta0_iff_conj_S, matConj_inv_right matDet_S]
      exact repTpEvenExt_inDeltaUpper0 hi
    obtain ⟨hσlt, g1, hg1, heq1⟩ := cosetIdx0_spec hp hp_odd hD0
    have hDU : inDeltaUpper0 p (matConj matS (repTp0Ext p (σ i))) :=
      (inDelta0_iff_conj_S p _).mp (repTp0Ext_inDelta0 hσlt)
    obtain ⟨hτlt, g2, hg2, heq2⟩ := cosetIdxUpper0_spec hp hp_odd hDU
    refine ⟨hσlt, ?_⟩
    have hmul : repTpEvenExt p i = matMul (matMul (matConj matS g1) g2) (repTpEvenExt p (τ (σ i))) := by
      have h0 : matConj matS (matConj (matAdj matS) (repTpEvenExt p i)) = repTpEvenExt p i :=
        matConj_inv_right matDet_S _
      rw [← h0, heq1, matConj_mul matDet_S, heq2, ← matMul_assoc]
    exact (repTpEvenExt_disjoint_Upper0 hp hi hτlt
      (inGammaUpper0_sub.2.1 _ g2 ((inGamma0_iff_conj_S g1).mp hg1) hg2) hmul).symm
  · intro j hj
    have hDU : inDeltaUpper0 p (matConj matS (repTp0Ext p j)) :=
      (inDelta0_iff_conj_S p _).mp (repTp0Ext_inDelta0 hj)
    obtain ⟨hτlt, g1, hg1, heq1⟩ := cosetIdxUpper0_spec hp hp_odd hDU
    have hD0 : inDelta0 p (matConj (matAdj matS) (repTpEvenExt p (τ j))) := by
      rw [inDelta0_iff_conj_S, matConj_inv_right matDet_S]
      exact repTpEvenExt_inDeltaUpper0 hτlt
    obtain ⟨hσlt, g2, hg2, heq2⟩ := cosetIdx0_spec hp hp_odd hD0
    refine ⟨hτlt, ?_⟩
    have hmul : repTp0Ext p j = matMul (matMul (matConj (matAdj matS) g1) g2) (repTp0Ext p (σ (τ j))) := by
      have h0 : matConj (matAdj matS) (matConj matS (repTp0Ext p j)) = repTp0Ext p j :=
        matConj_inv_left matDet_S _
      rw [← h0, heq1, matConj_mul (by rw [matDet_adj, matDet_S]), heq2, ← matMul_assoc]
    have hg1' : inGamma0 (matConj (matAdj matS) g1) := by
      rw [inGamma0_iff_conj_S, matConj_inv_right matDet_S]; exact hg1
    exact (repTp0Ext_disjoint hp hj hσlt (inGamma0_sub.2.1 _ g2 hg1' hg2) hmul).symm
  · intro i hi
    have hri : 0 < matDet (repTpEvenExt p i) := by rw [(repTpEvenExt_inDeltaUpper0 hi).1]; exact hp_pos
    have hD0 : inDelta0 p (matConj (matAdj matS) (repTpEvenExt p i)) := by
      rw [inDelta0_iff_conj_S, matConj_inv_right matDet_S]
      exact repTpEvenExt_inDeltaUpper0 hi
    obtain ⟨hσlt, g1, hg1, heq1⟩ := cosetIdx0_spec hp hp_odd hD0
    have hg1_pos : 0 < matDet g1 := by rw [hg1.1]; decide
    have hrσ : 0 < matDet (repTp0Ext p (σ i)) := by rw [(repTp0Ext_inDelta0 hσlt).1]; exact hp_pos
    have hmat : matMul (matAdj matS) (repTpEvenExt p i) =
        matMul g1 (matMul (repTp0Ext p (σ i)) (matAdj matS)) := by
      have h1 : matMul (matConj (matAdj matS) (repTpEvenExt p i)) (matAdj matS) =
          matMul (matAdj matS) (repTpEvenExt p i) := by
        simp only [matConj]
        rw [matAdj_adj, matMul_assoc (matMul (matAdj matS) (repTpEvenExt p i)) matS (matAdj matS),
            matMul_adj_right matDet_S, matMul_id_right]
      rw [← h1, heq1, matMul_assoc]
    rw [hact_mul f (matAdj matS) _ hSa_pos hri, hmat,
        ← hact_mul f g1 _ hg1_pos (by rw [matDet_mul, (repTp0Ext_inDelta0 hσlt).1, matDet_adj, matDet_S]; omega),
        hf g1 hg1, ← hact_mul f _ (matAdj matS) hrσ hSa_pos]

private theorem heckeTp_intertwine_T {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    (hact_zero : ∀ A, 0 < matDet A → act vzero A = vzero)
    {p : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    {f : V} (hf : ∀ g, inGammaUpper0 g → act f g = f) :
    heckeTpEven vzero vadd act p (act f (matAdj matT)) =
      act (heckeTpEven vzero vadd act p f) (matAdj matT) := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hp_npos : 0 < p := by have := hp.1; omega
  have hTa_pos : 0 < matDet (matAdj matT) := by rw [matDet_adj, matDet_T]; decide
  rw [heckeTpEven_eq_sumExt, heckeTpEven_eq_sumExt, sumNat_act hact_add hact_zero hTa_pos]
  let σ : Nat → Nat := fun k => shiftT p k
  let τ : Nat → Nat := fun k => if k < p then (k + (p + 1) / 2) % p else p
  symm
  apply sumNat_perm hassoc hcomm (p + 1)
    (fun k => act (act f (repTpEvenExt p k)) (matAdj matT))
    (fun k => act (act f (matAdj matT)) (repTpEvenExt p k)) σ τ
  · intro i hi
    dsimp only [σ, τ, shiftT]
    by_cases h : i < p
    · rw [if_pos h, if_pos (Nat.mod_lt _ hp_npos)]
      refine ⟨by have := Nat.mod_lt (i + (p - 1) / 2) hp_npos; omega, ?_⟩
      rw [Nat.mod_add_mod, show i + (p - 1) / 2 + (p + 1) / 2 = i + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · rw [if_neg h, if_neg (Nat.lt_irrefl p)]
      exact ⟨by omega, by omega⟩
  · intro j hj
    dsimp only [σ, τ, shiftT]
    by_cases h : j < p
    · rw [if_pos h, if_pos (Nat.mod_lt _ hp_npos)]
      refine ⟨by have := Nat.mod_lt (j + (p + 1) / 2) hp_npos; omega, ?_⟩
      rw [Nat.mod_add_mod, show j + (p + 1) / 2 + (p - 1) / 2 = j + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · rw [if_neg h, if_neg (Nat.lt_irrefl p)]
      exact ⟨by omega, by omega⟩
  · intro i hi
    obtain ⟨hσlt, g1, hg1, heq1⟩ := shiftT_conj_rep hp hp_odd hi
    have hri : 0 < matDet (repTpEvenExt p i) := by rw [(repTpEvenExt_inDeltaUpper0 hi).1]; exact hp_pos
    have hrσ : 0 < matDet (repTpEvenExt p (σ i)) := by rw [(repTpEvenExt_inDeltaUpper0 hσlt).1]; exact hp_pos
    have hg0 : inGammaUpper0 (matConj (matAdj matT) g1) := by
      rw [inGammaUpper0_iff_conj_T, matConj_inv_right matDet_T]; exact hg1
    have hg0_pos : 0 < matDet (matConj (matAdj matT) g1) := by rw [hg0.1]; decide
    have hmat : matMul (repTpEvenExt p i) (matAdj matT) =
        matMul (matConj (matAdj matT) g1) (matMul (matAdj matT) (repTpEvenExt p (σ i))) := by
      have h1 : matMul (matAdj matT) (matConj matT (repTpEvenExt p i)) =
          matMul (repTpEvenExt p i) (matAdj matT) := by
        simp only [matConj]
        rw [← matMul_assoc (matAdj matT) (matMul matT _),
            ← matMul_assoc (matAdj matT) matT _, matMul_adj_left matDet_T, matMul_id_left]
      have h2 : matMul (matAdj matT) (matMul g1 (repTpEvenExt p (σ i))) =
          matMul (matConj (matAdj matT) g1) (matMul (matAdj matT) (repTpEvenExt p (σ i))) := by
        simp only [matConj]
        rw [matAdj_adj, matMul_assoc (matMul (matAdj matT) g1) matT _,
            ← matMul_assoc matT (matAdj matT) _, matMul_adj_right matDet_T, matMul_id_left,
            matMul_assoc]
      rw [← h1, heq1, h2]
    rw [hact_mul f _ (matAdj matT) hri hTa_pos, hmat,
        ← hact_mul f _ _ hg0_pos (by rw [matDet_mul, matDet_adj, matDet_T, (repTpEvenExt_inDeltaUpper0 hσlt).1]; omega),
        hf _ hg0, ← hact_mul f (matAdj matT) _ hTa_pos hrσ]

private theorem heckeTp_intertwine_GTheta {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    (hact_zero : ∀ A, 0 < matDet A → act vzero A = vzero)
    {p : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    {f : V} (hf : ∀ g, inGamma0 g → act f g = f) :
    heckeTpEven vzero vadd act p (act f (matAdj matGTheta)) =
      act (heckeTp0 vzero vadd act p f) (matAdj matGTheta) := by
  have hSa_pos : 0 < matDet (matAdj matS) := by rw [matDet_adj, matDet_S]; decide
  have hTa_pos : 0 < matDet (matAdj matT) := by rw [matDet_adj, matDet_T]; decide
  have hadj : matAdj matGTheta = matMul (matAdj matS) (matAdj matT) := rfl
  have hfS : ∀ g, inGammaUpper0 g → act (act f (matAdj matS)) g = act f (matAdj matS) :=
    conj_inv_transport hact_mul matDet_S inGamma0_iff_conj_S (fun _ h => h.1) hf
  rw [hadj, ← hact_mul f (matAdj matS) (matAdj matT) hSa_pos hTa_pos,
      heckeTp_intertwine_T hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hfS,
      heckeTp_intertwine_S hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hf,
      hact_mul _ (matAdj matS) (matAdj matT) hSa_pos hTa_pos]

private theorem heckeU2_intertwine_core {V : Type} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    {g0 : Int × Int × Int × Int} (hg0 : matDet g0 = 1)
    {rep1 rep2 : Bool → (Int × Int × Int × Int)}
    (hrep1_det : ∀ b, matDet (rep1 b) = 2)
    (hrep2_eq : ∀ b, rep2 b = matConj g0 (rep1 b))
    (f : V) :
    vadd (act (act f (matAdj g0)) (rep2 false)) (act (act f (matAdj g0)) (rep2 true)) =
      act (vadd (act f (rep1 false)) (act f (rep1 true))) (matAdj g0) := by
  have hg0a_pos : 0 < matDet (matAdj g0) := by rw [matDet_adj, hg0]; decide
  have hstep : ∀ b, act (act f (matAdj g0)) (rep2 b) = act (act f (rep1 b)) (matAdj g0) := by
    intro b
    have hr1 : 0 < matDet (rep1 b) := by rw [hrep1_det b]; decide
    have hr2 : 0 < matDet (rep2 b) := by rw [hrep2_eq b, matDet_conj hg0, hrep1_det b]; decide
    have hmat : matMul (matAdj g0) (rep2 b) = matMul (rep1 b) (matAdj g0) := by
      rw [hrep2_eq b]
      simp only [matConj]
      rw [← matMul_assoc (matAdj g0) (matMul g0 (rep1 b)),
          ← matMul_assoc (matAdj g0) g0 (rep1 b), matMul_adj_left hg0, matMul_id_left]
    rw [hact_mul f (matAdj g0) (rep2 b) hg0a_pos hr2, hmat, ← hact_mul f (rep1 b) (matAdj g0) hr1 hg0a_pos]
  rw [hact_add _ _ (matAdj g0) hg0a_pos, hstep false, hstep true]

private theorem heckeTp0_cross_sum {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    {p q : Nat} (hp : isPrimeNat p) (hq : isPrimeNat q) (hne : p ≠ q)
    {f : V} (hf : ∀ g, inGamma0 g → act f g = f) :
    sumNat vzero vadd p (fun i => act f (matMul (repTpInf q) (repTp0 p i))) =
      sumNat vzero vadd p (fun j => act f (matMul (repTp0 p j) (repTpInf q))) := by
  have hp_npos : 0 < p := by have := hp.1; omega
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have hq_pos : (0 : Int) < (q : Int) := by have := hq.1; omega
  have hcop : Int.gcd (q : Int) (p : Int) = 1 := coprime_of_distinct_primes hp hq hne
  have hbez := int_bezout hcop
  let qInvInt := intGcdA (q : Int) (p : Int) % (p : Int)
  have hqi_nn : 0 ≤ qInvInt := Int.emod_nonneg _ (by omega)
  let qInv := qInvInt.toNat
  have hqi_cast : (qInv : Int) = qInvInt := Int.toNat_of_nonneg hqi_nn
  have hq_qInv_mod : (q * qInv) % p = 1 % p := by
    have h1 : ((q * qInv : Nat) : Int) % (p : Int) = (1 : Int) % (p : Int) := by
      rw [Int.natCast_mul]
      rw [hqi_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have h2 : (q : Int) * intGcdA (q : Int) (p : Int) =
          1 - intGcdB (q : Int) (p : Int) * (p : Int) := by
        rw [Int.mul_comm (q : Int)]; omega
      rw [h2]
      have h3 : (1 - intGcdB (q : Int) (p : Int) * (p : Int)) % (p : Int) = 1 % (p : Int) := by
        rw [Int.sub_emod, Int.mul_emod_left, Int.sub_zero, Int.emod_emod]
      exact h3
    exact Int.ofNat.inj (by simpa [Int.natCast_emod] using h1)
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
  let σ : Nat → Nat := fun i => (q * i) % p
  let τ : Nat → Nat := fun j => (j * qInv) % p
  apply sumNat_perm hassoc hcomm p _ _ σ τ
  · intro i hi
    refine ⟨Nat.mod_lt _ hp_npos, ?_⟩
    dsimp only [σ, τ]
    rw [Nat.mod_mul_mod, show q * i * qInv = i * (q * qInv) by
          rw [Nat.mul_comm q i, Nat.mul_assoc],
        Nat.mul_mod, hq_qInv_mod, h1mod, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  · intro j hj
    refine ⟨Nat.mod_lt _ hp_npos, ?_⟩
    dsimp only [σ, τ]
    rw [Nat.mul_mod_mod, show q * (j * qInv) = j * (q * qInv) by
          rw [Nat.mul_left_comm],
        Nat.mul_mod, hq_qInv_mod, h1mod, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  · intro i hi
    let k : Nat := (q * i) / p
    let g : Int × Int × Int × Int := (1, (k : Int), 0, 1)
    have hg : inGamma0 g := ⟨by simp [inSL2Z, matDet, g], rfl⟩
    have hg_pos : 0 < matDet g := by rw [hg.1]; decide
    have hR_pos : 0 < matDet (matMul (repTp0 p (σ i)) (repTpInf q)) := by
      rw [matDet_mul]; simp only [repTp0, repTpInf, matDet]
      have h1 : 1 * (p : Int) - ((σ i : Nat) : Int) * 0 = (p : Int) := by omega
      have h2 : (q : Int) * 1 - 0 * 0 = (q : Int) := by omega
      rw [h1, h2]; exact Int.mul_pos hp_pos hq_pos
    have hmat : matMul (repTpInf q) (repTp0 p i) =
        matMul g (matMul (repTp0 p (σ i)) (repTpInf q)) := by
      simp only [repTpInf, repTp0, matMul, g, σ]
      refine Prod.ext (by dsimp only; omega) (Prod.ext ?_ (Prod.ext (by dsimp only; omega) (by dsimp only; omega))); dsimp only
      have hdiv : p * k + (q * i) % p = q * i := Nat.div_add_mod (q * i) p
      have hdivI : (p : Int) * (k : Int) + ((q * i) % p : Int) = (q : Int) * (i : Int) := by
        have h0 : ((p * k + (q * i) % p : Nat) : Int) = ((q * i : Nat) : Int) := by rw [hdiv]
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at h0
        exact h0
      have hcomm_kp : (k : Int) * (p : Int) = (p : Int) * (k : Int) := Int.mul_comm (k : Int) (p : Int)
      simp only [Int.zero_mul, Int.zero_add, Int.mul_one]
      omega
    rw [hmat, ← hact_mul f g _ hg_pos hR_pos, hf g hg]

private theorem heckeTp0_diag_sum {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hzero : ∀ x, vadd vzero x = x)
    {p q : Nat} (hp : 0 < p) (hq : 0 < q) (f : V) :
    sumNat vzero vadd p (fun i => sumNat vzero vadd q (fun j => act f (matMul (repTp0 q j) (repTp0 p i)))) =
      sumNat vzero vadd q (fun j => sumNat vzero vadd p (fun i => act f (matMul (repTp0 p i) (repTp0 q j)))) := by
  have hpq : p * q = q * p := Nat.mul_comm p q
  rw [sumNat_mul_flatten hassoc hcomm hzero p q hq,
      sumNat_mul_flatten hassoc hcomm hzero q p hp]
  have hL : sumNat vzero vadd (p * q)
        (fun k => act f (matMul (repTp0 q (k % q)) (repTp0 p (k / q)))) =
      sumNat vzero vadd (p * q) (fun m => act f (1, (m : Int), 0, (p : Int) * (q : Int))) := by
    let σ : Nat → Nat := fun k => (k % q) * p + (k / q)
    let τ : Nat → Nat := fun m => (m % p) * q + (m / p)
    apply sumNat_perm hassoc hcomm (p * q) _ _ σ τ
    · intro k hk
      have h1 : k / q < p := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
      have h2 : k % q < q := Nat.mod_lt k hq
      have hσlt : σ k < p * q := by
        dsimp only [σ]
        have hle : (k % q + 1) * p ≤ q * p := Nat.mul_le_mul_right p h2
        rw [Nat.add_mul, Nat.one_mul] at hle
        rw [Nat.mul_comm p q]; omega
      refine ⟨hσlt, ?_⟩
      dsimp only [σ, τ]
      have hmod : ((k % q) * p + k / q) % p = k / q := by
        rw [Nat.mul_comm (k % q) p, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      have hdiv : ((k % q) * p + k / q) / p = k % q := by
        rw [Nat.mul_comm (k % q) p, Nat.mul_add_div hp, Nat.div_eq_of_lt h1, Nat.add_zero]
      rw [hmod, hdiv, Nat.mul_comm (k / q) q, Nat.div_add_mod]
    · intro m hm
      have h1 : m / p < q := Nat.div_lt_of_lt_mul hm
      have h2 : m % p < p := Nat.mod_lt m hp
      have hτlt : τ m < p * q := by
        dsimp only [τ]
        have hle : (m % p + 1) * q ≤ p * q := Nat.mul_le_mul_right q h2
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
      refine ⟨hτlt, ?_⟩
      dsimp only [σ, τ]
      have hmod : ((m % p) * q + m / p) % q = m / p := by
        rw [Nat.mul_comm (m % p) q, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      have hdiv : ((m % p) * q + m / p) / q = m % p := by
        rw [Nat.mul_comm (m % p) q, Nat.mul_add_div hq, Nat.div_eq_of_lt h1, Nat.add_zero]
      rw [hmod, hdiv, Nat.mul_comm (m / p) p, Nat.div_add_mod]
    · intro k _
      congr 1
      simp only [repTp0, matMul, σ]
      refine Prod.ext (by dsimp only; omega) (Prod.ext ?_ (Prod.ext (by dsimp only; omega) ?_)) <;> dsimp only
      · rw [Int.natCast_add, Int.natCast_mul]; omega
      · rw [Int.mul_comm (q : Int) (p : Int)]; omega
  have hR : sumNat vzero vadd (q * p)
        (fun k => act f (matMul (repTp0 p (k % p)) (repTp0 q (k / p)))) =
      sumNat vzero vadd (q * p) (fun m => act f (1, (m : Int), 0, (p : Int) * (q : Int))) := by
    let σ : Nat → Nat := fun k => (k % p) * q + (k / p)
    let τ : Nat → Nat := fun m => (m % q) * p + (m / q)
    apply sumNat_perm hassoc hcomm (q * p) _ _ σ τ
    · intro k hk
      have h1 : k / p < q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
      have h2 : k % p < p := Nat.mod_lt k hp
      have hσlt : σ k < q * p := by
        dsimp only [σ]
        have hle : (k % p + 1) * q ≤ p * q := Nat.mul_le_mul_right q h2
        rw [Nat.add_mul, Nat.one_mul] at hle
        rw [Nat.mul_comm q p]; omega
      refine ⟨hσlt, ?_⟩
      dsimp only [σ, τ]
      have hmod : ((k % p) * q + k / p) % q = k / p := by
        rw [Nat.mul_comm (k % p) q, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      have hdiv : ((k % p) * q + k / p) / q = k % p := by
        rw [Nat.mul_comm (k % p) q, Nat.mul_add_div hq, Nat.div_eq_of_lt h1, Nat.add_zero]
      rw [hmod, hdiv, Nat.mul_comm (k / p) p, Nat.div_add_mod]
    · intro m hm
      have h1 : m / q < p := Nat.div_lt_of_lt_mul hm
      have h2 : m % q < q := Nat.mod_lt m hq
      have hτlt : τ m < q * p := by
        dsimp only [τ]
        have hle : (m % q + 1) * p ≤ q * p := Nat.mul_le_mul_right p h2
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
      refine ⟨hτlt, ?_⟩
      dsimp only [σ, τ]
      have hmod : ((m % q) * p + m / q) % p = m / q := by
        rw [Nat.mul_comm (m % q) p, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      have hdiv : ((m % q) * p + m / q) / p = m % q := by
        rw [Nat.mul_comm (m % q) p, Nat.mul_add_div hp, Nat.div_eq_of_lt h1, Nat.add_zero]
      rw [hmod, hdiv, Nat.mul_comm (m / q) q, Nat.div_add_mod]
    · intro k _
      congr 1
      simp only [repTp0, matMul, σ]
      refine Prod.ext (by dsimp only; omega) (Prod.ext ?_ (Prod.ext (by dsimp only; omega) (by dsimp only; omega))); dsimp only
      rw [Int.natCast_add, Int.natCast_mul]; omega
  rw [hL, hR, hpq]

private theorem heckeTp0_comm {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hzero : ∀ x, vadd vzero x = x)
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    (hact_zero : ∀ A, 0 < matDet A → act vzero A = vzero)
    {p q : Nat} (hp : isPrimeNat p) (hq : isPrimeNat q) (hne : p ≠ q)
    {f : V} (hf : ∀ g, inGamma0 g → act f g = f) :
    heckeTp0 vzero vadd act p (heckeTp0 vzero vadd act q f) =
      heckeTp0 vzero vadd act q (heckeTp0 vzero vadd act p f) := by
  have hp_npos : 0 < p := by have := hp.1; omega
  have hq_npos : 0 < q := by have := hq.1; omega
  have hdet0 : ∀ r j, 0 < r → 0 < matDet (repTp0 r j) := by
    intro r j hr; simp [repTp0, matDet]; omega
  have hdetInf : ∀ r, 0 < r → 0 < matDet (repTpInf r) := by
    intro r hr; simp [repTpInf, matDet]; omega
  have hexpand : ∀ (a b : Nat), 0 < a → 0 < b →
      heckeTp0 vzero vadd act a (heckeTp0 vzero vadd act b f) =
        vadd
          (vadd (sumNat vzero vadd a (fun i => sumNat vzero vadd b (fun j => act f (matMul (repTp0 b j) (repTp0 a i)))))
                (sumNat vzero vadd a (fun i => act f (matMul (repTpInf b) (repTp0 a i)))))
          (vadd (sumNat vzero vadd b (fun j => act f (matMul (repTp0 b j) (repTpInf a))))
                (act f (matMul (repTpInf b) (repTpInf a)))) := by
    intro a b ha hb
    unfold heckeTp0
    have h1 : sumNat vzero vadd a (fun i =>
        act (vadd (sumNat vzero vadd b (fun j => act f (repTp0 b j))) (act f (repTpInf b))) (repTp0 a i)) =
        vadd (sumNat vzero vadd a (fun i => sumNat vzero vadd b (fun j => act f (matMul (repTp0 b j) (repTp0 a i)))))
             (sumNat vzero vadd a (fun i => act f (matMul (repTpInf b) (repTp0 a i)))) := by
      refine Eq.trans ?_ (sumNat_add hassoc hcomm hzero a _ _)
      apply sumNat_congr
      intro i _
      rw [hact_add _ _ _ (hdet0 a i ha), sumNat_act hact_add hact_zero (hdet0 a i ha),
          hact_mul f _ _ (hdetInf b hb) (hdet0 a i ha)]
      congr 1
      apply sumNat_congr
      intro j _
      exact hact_mul f _ _ (hdet0 b j hb) (hdet0 a i ha)
    have h2 : act (vadd (sumNat vzero vadd b (fun j => act f (repTp0 b j))) (act f (repTpInf b))) (repTpInf a) =
        vadd (sumNat vzero vadd b (fun j => act f (matMul (repTp0 b j) (repTpInf a))))
             (act f (matMul (repTpInf b) (repTpInf a))) := by
      rw [hact_add _ _ _ (hdetInf a ha), sumNat_act hact_add hact_zero (hdetInf a ha),
          hact_mul f _ _ (hdetInf b hb) (hdetInf a ha)]
      congr 1
      apply sumNat_congr
      intro j _
      exact hact_mul f _ _ (hdet0 b j hb) (hdetInf a ha)
    rw [h1, h2]
  rw [hexpand p q hp_npos hq_npos, hexpand q p hq_npos hp_npos]
  have hdiag := heckeTp0_diag_sum (act := act) hassoc hcomm hzero hp_npos hq_npos f
  have hcross1 := heckeTp0_cross_sum (vzero := vzero) hassoc hcomm hact_mul hp hq hne hf
  have hcross2 := heckeTp0_cross_sum (vzero := vzero) hassoc hcomm hact_mul hq hp hne.symm hf
  have hinf : matMul (repTpInf q) (repTpInf p) = matMul (repTpInf p) (repTpInf q) := by
    simp only [repTpInf, matMul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one]
    rw [Int.mul_comm (q : Int) (p : Int)]
  rw [hdiag, hcross1, ← hcross2, hinf]
  have hswap : ∀ A B C D : V, vadd (vadd A B) (vadd C D) = vadd (vadd A C) (vadd B D) := by
    intro A B C D
    rw [hassoc, ← hassoc B C D, hcomm B C, hassoc C B D, ← hassoc]
  exact hswap _ _ _ _

private theorem heckeTpUpper0_comm {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hzero : ∀ x, vadd vzero x = x)
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    (hact_zero : ∀ A, 0 < matDet A → act vzero A = vzero)
    {p q : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    (hq : isPrimeNat q) (hq_odd : q % 2 = 1) (hne : p ≠ q)
    {f : V} (hf : ∀ g, inGammaUpper0 g → act f g = f) :
    heckeTpEven vzero vadd act p (heckeTpEven vzero vadd act q f) =
      heckeTpEven vzero vadd act q (heckeTpEven vzero vadd act p f) := by
  have hS_pos : 0 < matDet matS := by rw [matDet_S]; decide
  have hSa_pos : 0 < matDet (matAdj matS) := by rw [matDet_adj, matDet_S]; decide
  let f0 := act f matS
  have hf0 : ∀ g, inGamma0 g → act f0 g = f0 := by
    intro g hg
    have hg_pos : 0 < matDet g := by rw [hg.1]; decide
    have hgU : inGammaUpper0 (matConj matS g) := (inGamma0_iff_conj_S g).mp hg
    have hgU_pos : 0 < matDet (matConj matS g) := by rw [hgU.1]; decide
    have hmat : matMul matS g = matMul (matConj matS g) matS := by
      simp only [matConj]
      rw [matMul_assoc (matMul matS g) (matAdj matS) matS, matMul_adj_left matDet_S, matMul_id_right]
    dsimp only [f0]
    rw [hact_mul f matS g hS_pos hg_pos, hmat, ← hact_mul f _ matS hgU_pos hS_pos, hf _ hgU]
  have hf_eq : act f0 (matAdj matS) = f := by
    dsimp only [f0]
    rw [hact_mul f matS (matAdj matS) hS_pos hSa_pos, matMul_adj_right matDet_S]
    exact hf matId inGammaUpper0_sub.1
  have hTp_f0 : ∀ g, inGamma0 g → act (heckeTp0 vzero vadd act p f0) g = heckeTp0 vzero vadd act p f0 :=
    fun g hg => heckeTp0_inv hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hf0 hg
  have hTq_f0 : ∀ g, inGamma0 g → act (heckeTp0 vzero vadd act q f0) g = heckeTp0 vzero vadd act q f0 :=
    fun g hg => heckeTp0_inv hassoc hcomm hact_mul hact_add hact_zero hq hq_odd hf0 hg
  rw [← hf_eq,
      heckeTp_intertwine_S hassoc hcomm hact_mul hact_add hact_zero hq hq_odd hf0,
      heckeTp_intertwine_S hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hTq_f0,
      heckeTp_intertwine_S hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hf0,
      heckeTp_intertwine_S hassoc hcomm hact_mul hact_add hact_zero hq hq_odd hTp_f0,
      heckeTp0_comm hassoc hcomm hzero hact_mul hact_add hact_zero hp hq hne hf0]

private theorem heckeTpTheta_comm {V : Type} {vzero : V} {vadd : V → V → V}
    {act : V → (Int × Int × Int × Int) → V}
    (hassoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z))
    (hcomm : ∀ x y, vadd x y = vadd y x)
    (hzero : ∀ x, vadd vzero x = x)
    (hact_mul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
    (hact_add : ∀ f g A, 0 < matDet A → act (vadd f g) A = vadd (act f A) (act g A))
    (hact_zero : ∀ A, 0 < matDet A → act vzero A = vzero)
    {p q : Nat} (hp : isPrimeNat p) (hp_odd : p % 2 = 1)
    (hq : isPrimeNat q) (hq_odd : q % 2 = 1) (hne : p ≠ q)
    {f : V} (hf : ∀ g, inGammaTheta g → act f g = f) :
    heckeTpEven vzero vadd act p (heckeTpEven vzero vadd act q f) =
      heckeTpEven vzero vadd act q (heckeTpEven vzero vadd act p f) := by
  have hT_pos : 0 < matDet matT := by rw [matDet_T]; decide
  have hTa_pos : 0 < matDet (matAdj matT) := by rw [matDet_adj, matDet_T]; decide
  let fU := act f matT
  have hfU : ∀ g, inGammaUpper0 g → act fU g = fU := by
    intro g hg
    have hg_pos : 0 < matDet g := by rw [hg.1]; decide
    have hgTh : inGammaTheta (matConj matT g) := (inGammaUpper0_iff_conj_T g).mp hg
    have hgTh_pos : 0 < matDet (matConj matT g) := by rw [hgTh.1]; decide
    have hmat : matMul matT g = matMul (matConj matT g) matT := by
      simp only [matConj]
      rw [matMul_assoc (matMul matT g) (matAdj matT) matT, matMul_adj_left matDet_T, matMul_id_right]
    dsimp only [fU]
    rw [hact_mul f matT g hT_pos hg_pos, hmat, ← hact_mul f _ matT hgTh_pos hT_pos, hf _ hgTh]
  have hf_eq : act fU (matAdj matT) = f := by
    dsimp only [fU]
    rw [hact_mul f matT (matAdj matT) hT_pos hTa_pos, matMul_adj_right matDet_T]
    exact hf matId inGammaTheta_sub.1
  have hTp_fU : ∀ g, inGammaUpper0 g →
      act (heckeTpEven vzero vadd act p fU) g = heckeTpEven vzero vadd act p fU :=
    fun g hg => heckeTpUpper0_inv hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hfU hg
  have hTq_fU : ∀ g, inGammaUpper0 g →
      act (heckeTpEven vzero vadd act q fU) g = heckeTpEven vzero vadd act q fU :=
    fun g hg => heckeTpUpper0_inv hassoc hcomm hact_mul hact_add hact_zero hq hq_odd hfU hg
  rw [← hf_eq,
      heckeTp_intertwine_T hassoc hcomm hact_mul hact_add hact_zero hq hq_odd hfU,
      heckeTp_intertwine_T hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hTq_fU,
      heckeTp_intertwine_T hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hfU,
      heckeTp_intertwine_T hassoc hcomm hact_mul hact_add hact_zero hq hq_odd hTp_fU,
      heckeTpUpper0_comm hassoc hcomm hzero hact_mul hact_add hact_zero hp hp_odd hq hq_odd hne hfU]

end HeckeOps

/-! ### Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_430101.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Part 1
  · exact ⟨inGamma0_sub, inGammaUpper0_sub, inGammaTheta_sub,
           inGamma0_iff_conj_S, inGammaUpper0_iff_conj_T, inGamma0_iff_conj_GTheta,
           cosets_Gamma0, cosets_GammaUpper0, cosets_GammaTheta⟩
  -- Part 2
  · intro p hp hp_odd
    refine ⟨inDelta0_iff_conj_S p, inDeltaUpper0_iff_conj_T hp_odd,
            inDelta0_iff_conj_GTheta hp_odd,
            fun g M hg hM => inDelta0_closure hg hM,
            fun g M hg hM => inDeltaUpper0_closure hg hM,
            fun g M hg hM => inDeltaTheta_closure hp_odd hg hM,
            ?_, ?_, ?_⟩
    -- Gamma_0(2) odd-prime double coset
    · refine ⟨fun j hj => by simpa [repTp0Ext, hj] using repTp0Ext_inDelta0 (p := p) (k := j) (by omega),
              by simpa [repTp0Ext] using repTp0Ext_inDelta0 (p := p) (k := p) (by omega),
              ?_, ?_, ?_⟩
      · intro M hM
        obtain ⟨hlt, g, hg, heq⟩ := cosetIdx0_spec hp hp_odd hM
        by_cases hlt' : cosetIdx0 p M < p
        · refine Or.inr ⟨cosetIdx0 p M, hlt', g, hg, ?_⟩
          simpa [repTp0Ext, hlt'] using heq
        · refine Or.inl ⟨g, hg, ?_⟩
          simpa [repTp0Ext, hlt'] using heq
      · intro i j hi hj g hg heq
        have heq' : repTp0Ext p i = matMul g (repTp0Ext p j) := by
          simpa [repTp0Ext, hi, hj] using heq
        exact repTp0Ext_disjoint hp (by omega) (by omega) hg heq'
      · intro j hj g hg heq
        have heq' : repTp0Ext p j = matMul g (repTp0Ext p p) := by
          simpa [repTp0Ext, hj] using heq
        have := repTp0Ext_disjoint hp (by omega) (by omega) hg heq'
        omega
    -- Gamma^0(2) odd-prime double coset
    · refine ⟨fun j hj => by simpa [repTpEvenExt, hj] using repTpEvenExt_inDeltaUpper0 (p := p) (k := j) (by omega),
              by simpa [repTpEvenExt] using repTpEvenExt_inDeltaUpper0 (p := p) (k := p) (by omega),
              ?_, ?_, ?_⟩
      · intro M hM
        obtain ⟨hlt, g, hg, heq⟩ := cosetIdxUpper0_spec hp hp_odd hM
        by_cases hlt' : cosetIdxUpper0 p M < p
        · refine Or.inr ⟨cosetIdxUpper0 p M, hlt', g, hg, ?_⟩
          simpa [repTpEvenExt, hlt'] using heq
        · refine Or.inl ⟨g, hg, ?_⟩
          simpa [repTpEvenExt, hlt'] using heq
      · intro i j hi hj g hg heq
        have heq' : repTpEvenExt p i = matMul g (repTpEvenExt p j) := by
          simpa [repTpEvenExt, hi, hj] using heq
        exact repTpEvenExt_disjoint_Upper0 hp (by omega) (by omega) hg heq'
      · intro j hj g hg heq
        have heq' : repTpEvenExt p j = matMul g (repTpEvenExt p p) := by
          simpa [repTpEvenExt, hj] using heq
        have := repTpEvenExt_disjoint_Upper0 hp (by omega) (by omega) hg heq'
        omega
    -- Gamma_theta(2) odd-prime double coset
    · refine ⟨fun j hj => by simpa [repTpEvenExt, hj] using repTpEvenExt_inDeltaTheta hp_odd (k := j) (by omega),
              by simpa [repTpEvenExt] using repTpEvenExt_inDeltaTheta hp_odd (k := p) (by omega),
              ?_, ?_, ?_⟩
      · intro M hM
        obtain ⟨hlt, g, hg, heq⟩ := cosetIdxTheta_spec hp hp_odd hM
        by_cases hlt' : cosetIdxTheta p M < p
        · refine Or.inr ⟨cosetIdxTheta p M, hlt', g, hg, ?_⟩
          simpa [repTpEvenExt, hlt'] using heq
        · refine Or.inl ⟨g, hg, ?_⟩
          simpa [repTpEvenExt, hlt'] using heq
      · intro i j hi hj g hg heq
        have heq' : repTpEvenExt p i = matMul g (repTpEvenExt p j) := by
          simpa [repTpEvenExt, hi, hj] using heq
        exact repTpEvenExt_disjoint_Theta hp (by omega) (by omega) hg heq'
      · intro j hj g hg heq
        have heq' : repTpEvenExt p j = matMul g (repTpEvenExt p p) := by
          simpa [repTpEvenExt, hj] using heq
        have := repTpEvenExt_disjoint_Theta hp (by omega) (by omega) hg heq'
        omega
  -- Part 3
  · refine ⟨inDelta0Two_iff_conj_S, inDeltaUpper0Two_iff_conj_T, inDelta0Two_iff_conj_GTheta,
            fun g M hg hM => inDelta0Two_closure hg hM,
            fun g M hg hM => inDeltaUpper0Two_closure hg hM,
            fun g M hg hM => inDeltaThetaTwo_closure hg hM,
            ?_, ?_, ?_⟩
    · exact ⟨fun b => by cases b <;> exact ⟨rfl, rfl, rfl⟩,
             fun M hM => decomp_Delta0Two hM,
             fun g hg => disjoint_U2Gamma0 hg⟩
    · exact ⟨fun b => by cases b <;> exact ⟨rfl, rfl, rfl⟩,
             fun M hM => decomp_DeltaUpper0Two hM,
             fun g hg => disjoint_U2GammaUpper0 hg⟩
    · exact ⟨fun b => by cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩,
             fun M hM => decomp_DeltaThetaTwo hM,
             fun g hg => disjoint_U2GammaTheta hg⟩
  -- Parts 4, 5, 6
  · intro V vzero vadd act hassoc hcomm hzero hact_mul hact_add hact_zero
    refine ⟨?_, ?_, ?_⟩
    -- Part 4: Invariance preservation
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp hp_odd
        exact ⟨fun f hf g hg => heckeTp0_inv hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hf hg,
               fun f hf g hg => heckeTpUpper0_inv hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hf hg,
               fun f hf g hg => heckeTpTheta_inv hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hf hg⟩
      · intro f hf g hg
        exact heckeU2_inv_core hcomm hact_mul hact_add
          (fun _ h => h.1) inGamma0_sub.2.1 inGamma0_sub.2.2
          (fun b => by cases b <;> exact ⟨rfl, rfl, rfl⟩)
          (fun _ h => h.1) (fun g M hg hM => (inDelta0Two_closure hg hM).2)
          (fun _ hM => decomp_Delta0Two hM) (fun _ hg => disjoint_U2Gamma0 hg) hf hg
      · intro f hf g hg
        exact heckeU2_inv_core hcomm hact_mul hact_add
          (fun _ h => h.1) inGammaUpper0_sub.2.1 inGammaUpper0_sub.2.2
          (fun b => by cases b <;> exact ⟨rfl, rfl, rfl⟩)
          (fun _ h => h.1) (fun g M hg hM => (inDeltaUpper0Two_closure hg hM).2)
          (fun _ hM => decomp_DeltaUpper0Two hM) (fun _ hg => disjoint_U2GammaUpper0 hg) hf hg
      · intro f hf g hg
        exact heckeU2_inv_core hcomm hact_mul hact_add
          (fun _ h => h.1) inGammaTheta_sub.2.1 inGammaTheta_sub.2.2
          (fun b => by cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩)
          (fun _ h => h.1) (fun g M hg hM => (inDeltaThetaTwo_closure hg hM).2)
          (fun _ hM => decomp_DeltaThetaTwo hM) (fun _ hg => disjoint_U2GammaTheta hg) hf hg
    -- Part 5: Conjugation intertwining
    · refine ⟨?_, ?_⟩
      · intro f hf
        refine ⟨conj_inv_transport hact_mul matDet_S inGamma0_iff_conj_S (fun _ h => h.1) hf,
                conj_inv_transport hact_mul matDet_GTheta inGamma0_iff_conj_GTheta (fun _ h => h.1) hf,
                fun p hp hp_odd =>
                  ⟨heckeTp_intertwine_S hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hf,
                   heckeTp_intertwine_GTheta hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hf⟩,
                heckeU2_intertwine_core hact_mul hact_add matDet_S
                  (fun b => by cases b <;> rfl) (fun b => (repU2_conj_S b).symm) f,
                heckeU2_intertwine_core hact_mul hact_add matDet_GTheta
                  (fun b => by cases b <;> rfl) (fun b => (repU2_conj_GTheta b).symm) f⟩
      · intro f hf
        refine ⟨conj_inv_transport hact_mul matDet_T inGammaUpper0_iff_conj_T (fun _ h => h.1) hf,
                fun p hp hp_odd =>
                  heckeTp_intertwine_T hassoc hcomm hact_mul hact_add hact_zero hp hp_odd hf,
                heckeU2_intertwine_core hact_mul hact_add matDet_T
                  (fun b => by cases b <;> rfl) (fun b => (repU2_conj_T b).symm) f⟩
    -- Part 6: Commutativity of T_p and T_q for distinct odd primes p, q
    · intro p q hp hp_odd hq hq_odd hne
      exact ⟨fun f hf => heckeTp0_comm hassoc hcomm hzero hact_mul hact_add hact_zero hp hq hne hf,
             fun f hf => heckeTpUpper0_comm hassoc hcomm hzero hact_mul hact_add hact_zero hp hp_odd hq hq_odd hne hf,
             fun f hf => heckeTpTheta_comm hassoc hcomm hzero hact_mul hact_add hact_zero hp hp_odd hq hq_odd hne hf⟩
