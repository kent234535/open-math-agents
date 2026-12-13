import OMAStatements.S_mo_295559

/-!
# Proof for MathOverflow 295559: Modular functions of the type `f(.)^k f(.)^(23 n k)`

Proof of all four parts of `OMA.S_mo_295559.main` with zero extra imports.
-/

open OMA.S_mo_295559

/-! ### 1. Elementary modular arithmetic and matrix helpers -/

private theorem matMul_assoc (A B C : Mat2Z) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  cases A; cases B; cases C
  simp only [matMul]
  congr 1 <;> grind

private theorem matMul_one_left (A : Mat2Z) : matMul matOne A = A := by
  cases A
  simp only [matMul, matOne, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]

private theorem matDet_mul (M N : Mat2Z) : matDet (matMul M N) = matDet M * matDet N := by
  cases M; cases N
  dsimp [matDet, matMul]
  grind

private theorem odd_sq_mod8 (a : Int) (ha : a % 2 = 1) : (a * a) % 8 = 1 := by
  have hk : a = 2 * (a / 2) + 1 := by omega
  let k := a / 2
  have h1 : a * a = 4 * (k * (k + 1)) + 1 := by grind
  have heven : (k * (k + 1)) % 2 = 0 := by
    have hr : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hr with h0 | h1'
    · have hk0 : k = 2 * (k / 2) := by omega
      have : k * (k + 1) = 2 * ((k / 2) * (k + 1)) := by grind
      omega
    · have hk1 : k + 1 = 2 * (k / 2 + 1) := by omega
      have : k * (k + 1) = 2 * (k * (k / 2 + 1)) := by grind
      omega
  rw [h1]
  omega

private theorem odd_pow4_mod16 (a : Int) (ha : a % 2 = 1) :
    16 ∣ (1 - a * a * a * a) := by
  have hsq : (a * a) % 8 = 1 := odd_sq_mod8 a ha
  let m := (a * a) / 8
  have ha2 : a * a = 8 * m + 1 := by omega
  refine ⟨-(4 * m * m + m), ?_⟩
  grind

private theorem mod8_eq_of_sub_mod8 {x y : Int} (h : (x - y) % 8 = 0) : x % 8 = y % 8 := by
  omega

private theorem four_mul_even_mod8 (x : Int) (hx : x % 2 = 0) : (4 * x) % 8 = 0 := by
  have h : 4 * x = 8 * (x / 2) := by omega
  omega

private theorem odd_mul_odd (a b : Int) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  have h1 : a = 2 * (a / 2) + 1 := by omega
  have h2 : b = 2 * (b / 2) + 1 := by omega
  have h3 : a * b = 2 * (2 * (a / 2) * (b / 2) + a / 2 + b / 2) + 1 := by grind
  omega

private theorem even_mul_any (a b : Int) (ha : a % 2 = 0) : (a * b) % 2 = 0 := by
  have h1 : a * b = 2 * ((a / 2) * b) := by
    have : a = 2 * (a / 2) := by omega
    grind
  omega

private theorem mul_odd_left {a b : Int} (h : (a * b) % 2 = 1) : a % 2 = 1 := by
  have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hr with h0 | h1
  · have := even_mul_any a b h0; omega
  · exact h1

private theorem mul_odd_right {a b : Int} (h : (a * b) % 2 = 1) : b % 2 = 1 := by
  rw [Int.mul_comm] at h
  exact mul_odd_left h

private theorem gammaTheta_parity (M : Mat2Z) (hM : InGammaTheta M) :
    (M.a % 2 = 1 ∧ M.d % 2 = 1 ∧ M.b % 2 = 0 ∧ M.c % 2 = 0) ∨
    (M.a % 2 = 0 ∧ M.d % 2 = 0 ∧ M.b % 2 = 1 ∧ M.c % 2 = 1) := by
  rcases hM with ⟨hdet, had, hbc⟩
  dsimp [matDet] at hdet
  have ha : M.a % 2 = 0 ∨ M.a % 2 = 1 := by omega
  have hb : M.b % 2 = 0 ∨ M.b % 2 = 1 := by omega
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
  · have h1 := even_mul_any M.a M.d ha0
    have h2 := even_mul_any M.b M.c hb0
    omega
  · right; exact ⟨ha0, by omega, hb1, by omega⟩
  · left; exact ⟨ha1, by omega, hb0, by omega⟩
  · have h1 := odd_mul_odd M.a M.d ha1 (by omega)
    have h2 := odd_mul_odd M.b M.c hb1 (by omega)
    omega

/-! ### 2. Part 1: Theta subgroup & Weber `f^3` character homomorphism -/

private theorem gammaTheta_mul (M N : Mat2Z) (hM : InGammaTheta M) (hN : InGammaTheta N) :
    InGammaTheta (matMul M N) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matDet_mul, hM.1, hN.1]; rfl
  · rcases gammaTheta_parity M hM with ⟨ha, hd, hb, hc⟩ | ⟨ha, hd, hb, hc⟩ <;>
      rcases gammaTheta_parity N hN with ⟨he, hh, hf, hg⟩ | ⟨he, hh, hf, hg⟩
    · dsimp [matMul]
      have h1 := odd_mul_odd M.a N.a ha he
      have h2 := even_mul_any M.b N.c hb
      have h3 := even_mul_any M.c N.b hc
      have h4 := odd_mul_odd M.d N.d hd hh
      omega
    · dsimp [matMul]
      have h1 := even_mul_any N.a M.a he; rw [Int.mul_comm] at h1
      have h2 := even_mul_any M.b N.c hb
      have h3 := even_mul_any M.c N.b hc
      have h4 := even_mul_any N.d M.d hh; rw [Int.mul_comm] at h4
      omega
    · dsimp [matMul]
      have h1 := even_mul_any M.a N.a ha
      have h2 := even_mul_any N.c M.b hg; rw [Int.mul_comm] at h2
      have h3 := even_mul_any N.b M.c hf; rw [Int.mul_comm] at h3
      have h4 := even_mul_any M.d N.d hd
      omega
    · dsimp [matMul]
      have h1 := even_mul_any M.a N.a ha
      have h2 := odd_mul_odd M.b N.c hb hg
      have h3 := odd_mul_odd M.c N.b hc hf
      have h4 := even_mul_any M.d N.d hd
      omega
  · rcases gammaTheta_parity M hM with ⟨ha, hd, hb, hc⟩ | ⟨ha, hd, hb, hc⟩ <;>
      rcases gammaTheta_parity N hN with ⟨he, hh, hf, hg⟩ | ⟨he, hh, hf, hg⟩
    · dsimp [matMul]
      have h1 := even_mul_any N.b M.a hf; rw [Int.mul_comm] at h1
      have h2 := even_mul_any M.b N.d hb
      have h3 := even_mul_any M.c N.a hc
      have h4 := even_mul_any N.c M.d hg; rw [Int.mul_comm] at h4
      omega
    · dsimp [matMul]
      have h1 := odd_mul_odd M.a N.b ha hf
      have h2 := even_mul_any M.b N.d hb
      have h3 := even_mul_any M.c N.a hc
      have h4 := odd_mul_odd M.d N.c hd hg
      omega
    · dsimp [matMul]
      have h1 := even_mul_any M.a N.b ha
      have h2 := odd_mul_odd M.b N.d hb hh
      have h3 := odd_mul_odd M.c N.a hc he
      have h4 := even_mul_any M.d N.c hd
      omega
    · dsimp [matMul]
      have h1 := even_mul_any M.a N.b ha
      have h2 := even_mul_any N.d M.b hh; rw [Int.mul_comm] at h2
      have h3 := even_mul_any N.a M.c he; rw [Int.mul_comm] at h3
      have h4 := even_mul_any M.d N.c hd
      omega

private theorem gammaTheta_inv (M : Mat2Z) (hM : InGammaTheta M) :
    InGammaTheta (matInv M) ∧ matMul M (matInv M) = matOne ∧ matMul (matInv M) M = matOne := by
  rcases hM with ⟨hdet, had, hbc⟩
  dsimp [matDet] at hdet
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp [matDet, matInv]; grind
  · dsimp [matInv]; omega
  · dsimp [matInv]; omega
  · dsimp [matMul, matInv, matOne]; congr 1 <;> grind
  · dsimp [matMul, matInv, matOne]; congr 1 <;> grind

private theorem weberPsi_mul_S (M : Mat2Z) (hM : InGammaTheta M) :
    weberPsi (matMul M matS) = weberPsi M := by
  rcases gammaTheta_parity M hM with ⟨ha, hd, hb, hc⟩ | ⟨ha, hd, hb, hc⟩
  · dsimp [weberPsi, matMul, matS]
    simp only [Int.mul_zero, Int.mul_one, Int.mul_neg, Int.zero_add, Int.add_zero]
    rw [if_neg (by omega), if_pos ha]
    have h1 : (M.b + -M.c) / 2 = -((M.c - M.b) / 2) := by omega
    rw [h1, Int.neg_mul, Int.neg_neg]
  · dsimp [weberPsi, matMul, matS]
    simp only [Int.mul_zero, Int.mul_one, Int.mul_neg, Int.zero_add, Int.add_zero]
    rw [if_pos hb, if_neg (by omega)]
    have h1 : (M.d - -M.a) / 2 = (M.a + M.d) / 2 := by omega
    rw [h1]

private theorem odd_cancel_mod8 {a x : Int} (ha : a % 2 = 1) (h : (a * x) % 8 = 0) :
    x % 8 = 0 := by
  have ha2 : (a * a) % 8 = 1 := odd_sq_mod8 a ha
  let q1 := (a * x) / 8
  let q2 := (a * a) / 8
  have h1 : a * x = 8 * q1 := by omega
  have h2 : a * a = 8 * q2 + 1 := by omega
  have h3 : x = 8 * (a * q1 - q2 * x) := by grind
  omega

private theorem weberPsi_S_mul (N : Mat2Z) (hN : InGammaTheta N) :
    weberPsi (matMul matS N) = weberPsi N := by
  rcases gammaTheta_parity N hN with ⟨he, hh, hf, hg⟩ | ⟨he, hh, hf, hg⟩
  · dsimp [weberPsi, matMul, matS]
    simp only [Int.zero_mul, Int.one_mul, Int.neg_mul, Int.zero_add, Int.add_zero]
    rw [if_neg (by omega), if_pos he]
    have h1 : (-N.c + N.b) / 2 = -((N.c - N.b) / 2) := by omega
    rw [h1, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    apply mod8_eq_of_sub_mod8
    let F := N.b / 2
    let G := N.c / 2
    have hF : N.b = 2 * F := by omega
    have hG : N.c = 2 * G := by omega
    have hdet := hN.1; dsimp [matDet] at hdet
    have heh : N.a * N.d = 1 + 4 * (F * G) := by grind
    have he2 : (N.a * N.a) % 8 = 1 := odd_sq_mod8 N.a he
    let qa := (N.a * N.a) / 8
    have hqa : N.a * N.a = 8 * qa + 1 := by omega
    have hdiff_eh : (N.d - N.a - 4 * (F * G * N.a)) % 8 = 0 := by
      apply odd_cancel_mod8 he
      have hmul : N.a * (N.d - N.a - 4 * (F * G * N.a)) = 8 * (-qa - 4 * F * G * qa) := by grind
      omega
    have hgf : (N.c - N.b) / 2 = G - F := by omega
    rw [hgf]
    let qd := (N.d - N.a - 4 * (F * G * N.a)) / 8
    have hqd : N.d - N.a - 4 * (F * G * N.a) = 8 * qd := by omega
    have hsub : (G - F) * N.d - (G - F) * N.a =
        8 * ((G - F) * qd) + 4 * ((G - F) * F * G * N.a) := by grind
    rw [hsub]
    have hterm2 : (4 * ((G - F) * F * G * N.a)) % 8 = 0 := by
      apply four_mul_even_mod8
      have hF2 : F % 2 = 0 ∨ F % 2 = 1 := by omega
      have hG2 : G % 2 = 0 ∨ G % 2 = 1 := by omega
      rcases hF2 with hF0 | hF1 <;> rcases hG2 with hG0 | hG1
      · have : (G - F) * F * G * N.a = 2 * (((G - F) / 2) * F * G * N.a) := by
          have h2 : G - F = 2 * ((G - F) / 2) := by omega
          grind
        omega
      · have : (G - F) * F * G * N.a = 2 * ((G - F) * (F / 2) * G * N.a) := by
          have h2 : F = 2 * (F / 2) := by omega
          grind
        omega
      · have : (G - F) * F * G * N.a = 2 * ((G - F) * F * (G / 2) * N.a) := by
          have h2 : G = 2 * (G / 2) := by omega
          grind
        omega
      · have : (G - F) * F * G * N.a = 2 * (((G - F) / 2) * F * G * N.a) := by
          have h2 : G - F = 2 * ((G - F) / 2) := by omega
          grind
        omega
    omega
  · dsimp [weberPsi, matMul, matS]
    simp only [Int.zero_mul, Int.one_mul, Int.neg_mul, Int.zero_add, Int.add_zero]
    rw [if_pos (by omega), if_neg (by omega)]
    have h1 : (N.a - -N.d) / 2 = (N.a + N.d) / 2 := by omega
    rw [h1]
    apply mod8_eq_of_sub_mod8
    let A := N.a / 2
    let D := N.d / 2
    have hA : N.a = 2 * A := by omega
    have hD : N.d = 2 * D := by omega
    have hdet := hN.1; dsimp [matDet] at hdet
    have hbc : N.b * N.c = 4 * (A * D) - 1 := by grind
    have hb2 : (N.b * N.b) % 8 = 1 := odd_sq_mod8 N.b hf
    let qb := (N.b * N.b) / 8
    have hqb : N.b * N.b = 8 * qb + 1 := by omega
    have hdiff_cb : (-N.c - N.b + 4 * (A * D * N.b)) % 8 = 0 := by
      apply odd_cancel_mod8 hf
      have hmul : N.b * (-N.c - N.b + 4 * (A * D * N.b)) = 8 * (-qb + 4 * A * D * qb) := by grind
      omega
    have had : (N.a + N.d) / 2 = A + D := by omega
    rw [had]
    let qd := (-N.c - N.b + 4 * (A * D * N.b)) / 8
    have hqd : -N.c - N.b + 4 * (A * D * N.b) = 8 * qd := by omega
    have hsub : (A + D) * -N.c - (A + D) * N.b =
        8 * ((A + D) * qd) - 4 * ((A + D) * A * D * N.b) := by grind
    rw [hsub]
    have hterm2 : (4 * ((A + D) * A * D * N.b)) % 8 = 0 := by
      apply four_mul_even_mod8
      have hA2 : A % 2 = 0 ∨ A % 2 = 1 := by omega
      have hD2 : D % 2 = 0 ∨ D % 2 = 1 := by omega
      rcases hA2 with hA0 | hA1 <;> rcases hD2 with hD0 | hD1
      · have : (A + D) * A * D * N.b = 2 * (((A + D) / 2) * A * D * N.b) := by
          have h2 : A + D = 2 * ((A + D) / 2) := by omega
          grind
        omega
      · have : (A + D) * A * D * N.b = 2 * ((A + D) * (A / 2) * D * N.b) := by
          have h2 : A = 2 * (A / 2) := by omega
          grind
        omega
      · have : (A + D) * A * D * N.b = 2 * ((A + D) * A * (D / 2) * N.b) := by
          have h2 : D = 2 * (D / 2) := by omega
          grind
        omega
      · have : (A + D) * A * D * N.b = 2 * (((A + D) / 2) * A * D * N.b) := by
          have h2 : A + D = 2 * ((A + D) / 2) := by omega
          grind
        omega
    omega

private theorem weberPsi_mul_part1_aux (a d B C e h F G qa qe : Int)
    (h1 : a * d = 1 + 4 * (B * C)) (h2 : e * h = 1 + 4 * (F * G))
    (h3 : a * a = 8 * qa + 1) (h4 : e * e = 8 * qe + 1) :
    (C * e + d * G - a * F - B * h) * (a * e) -
      ((C - B) * a + (G - F) * e + 4 * (B * C * G * e) - 4 * (B * F * G * a)) =
    8 * (C * a * qe - F * e * qa) := by
  grind

private theorem weberPsi_mul_even_even (M N : Mat2Z)
    (hM : InGammaTheta M) (hN : InGammaTheta N)
    (ha : M.a % 2 = 1) (he : N.a % 2 = 1) :
    weberPsi (matMul M N) = (weberPsi M + weberPsi N) % 8 := by
  have hMp : M.d % 2 = 1 ∧ M.b % 2 = 0 ∧ M.c % 2 = 0 := by
    rcases gammaTheta_parity M hM with ⟨_, h1, h2, h3⟩ | ⟨h0, _, _, _⟩
    · exact ⟨h1, h2, h3⟩
    · omega
  have hNp : N.d % 2 = 1 ∧ N.b % 2 = 0 ∧ N.c % 2 = 0 := by
    rcases gammaTheta_parity N hN with ⟨_, h1, h2, h3⟩ | ⟨h0, _, _, _⟩
    · exact ⟨h1, h2, h3⟩
    · omega
  let a := M.a
  let d := M.d
  let B := M.b / 2
  let C := M.c / 2
  let e := N.a
  let h := N.d
  let F := N.b / 2
  let G := N.c / 2
  have hB : M.b = 2 * B := by omega
  have hC : M.c = 2 * C := by omega
  have hF : N.b = 2 * F := by omega
  have hG : N.c = 2 * G := by omega
  have had : a * d = 1 + 4 * (B * C) := by
    have hdet := hM.1; dsimp [matDet] at hdet; grind
  have heh : e * h = 1 + 4 * (F * G) := by
    have hdet := hN.1; dsimp [matDet] at hdet; grind
  have hMNa : (matMul M N).a = a * e + 4 * (B * G) := by
    dsimp [matMul]; grind
  have hMN_odd : (matMul M N).a % 2 = 1 := by
    rw [hMNa]
    have := odd_mul_odd a e ha he
    omega
  have hMNcb : ((matMul M N).c - (matMul M N).b) / 2 = C * e + d * G - a * F - B * h := by
    dsimp [matMul]
    have : M.c * N.a + M.d * N.c - (M.a * N.b + M.b * N.d) =
        2 * (C * e + d * G - a * F - B * h) := by grind
    omega
  dsimp [weberPsi]
  rw [if_pos hMN_odd, if_pos ha, if_pos he, hMNa, hMNcb]
  have hcbM : (M.c - M.b) / 2 = C - B := by omega
  have hcbN : (N.c - N.b) / 2 = G - F := by omega
  rw [hcbM, hcbN]
  have hmod_add : (((C - B) * a) % 8 + ((G - F) * e) % 8) % 8 =
      ((C - B) * a + (G - F) * e) % 8 := by omega
  rw [hmod_add]
  apply mod8_eq_of_sub_mod8
  have ha2 : (a * a) % 8 = 1 := odd_sq_mod8 a ha
  have he2 : (e * e) % 8 = 1 := odd_sq_mod8 e he
  let qa := (a * a) / 8
  let qe := (e * e) / 8
  have hqa : a * a = 8 * qa + 1 := by omega
  have hqe : e * e = 8 * qe + 1 := by omega
  let X := C * e + d * G - a * F - B * h
  have hpart1 : (X * (a * e) - ((C - B) * a + (G - F) * e + 4 * (B * C * G * e) - 4 * (B * F * G * a))) % 8 = 0 := by
    have h1 : X * (a * e) - ((C - B) * a + (G - F) * e + 4 * (B * C * G * e) - 4 * (B * F * G * a)) =
        8 * (C * a * qe - F * e * qa) :=
      weberPsi_mul_part1_aux a d B C e h F G qa qe had heh hqa hqe
    omega
  have hpart2 : (X * (4 * (B * G)) + 4 * (B * C * G * e) - 4 * (B * F * G * a)) % 8 = 0 := by
    have h4all : X * (4 * (B * G)) + 4 * (B * C * G * e) - 4 * (B * F * G * a) =
        4 * (2 * (B * G * (C * e - a * F)) + B * (G * G - G) * d - (B * B - B) * G * h + B * G * (d - h)) := by
      grind
    rw [h4all]
    apply four_mul_even_mod8
    have hG2 : (G * G - G) % 2 = 0 := by
      have hr : G % 2 = 0 ∨ G % 2 = 1 := by omega
      rcases hr with h0 | h1
      · have : G * G - G = 2 * ((G / 2) * (G - 1)) := by
          have h2 : G = 2 * (G / 2) := by omega
          grind
        omega
      · have : G * G - G = 2 * (G * ((G - 1) / 2)) := by
          have h2 : G - 1 = 2 * ((G - 1) / 2) := by omega
          grind
        omega
    have hB2 : (B * B - B) % 2 = 0 := by
      have hr : B % 2 = 0 ∨ B % 2 = 1 := by omega
      rcases hr with h0 | h1
      · have : B * B - B = 2 * ((B / 2) * (B - 1)) := by
          have h2 : B = 2 * (B / 2) := by omega
          grind
        omega
      · have : B * B - B = 2 * (B * ((B - 1) / 2)) := by
          have h2 : B - 1 = 2 * ((B - 1) / 2) := by omega
          grind
        omega
    have hd_odd : d % 2 = 1 := hMp.1
    have hh_odd : h % 2 = 1 := hNp.1
    have t1 : (B * (G * G - G) * d) % 2 = 0 := by
      have : B * (G * G - G) * d = (G * G - G) * (B * d) := by grind
      rw [this]; exact even_mul_any _ _ hG2
    have t2 : ((B * B - B) * G * h) % 2 = 0 := by
      have : (B * B - B) * G * h = (B * B - B) * (G * h) := by grind
      rw [this]; exact even_mul_any _ _ hB2
    have t3 : (B * G * (d - h)) % 2 = 0 := by
      have : B * G * (d - h) = (d - h) * (B * G) := by grind
      rw [this]; exact even_mul_any _ _ (by omega)
    omega
  have hcomb : X * (a * e + 4 * (B * G)) - ((C - B) * a + (G - F) * e) =
      (X * (a * e) - ((C - B) * a + (G - F) * e + 4 * (B * C * G * e) - 4 * (B * F * G * a))) +
      (X * (4 * (B * G)) + 4 * (B * C * G * e) - 4 * (B * F * G * a)) := by grind
  rw [hcomb]
  omega

private theorem weberPsi_hom (M N : Mat2Z) (hM : InGammaTheta M) (hN : InGammaTheta N) :
    weberPsi (matMul M N) = (weberPsi M + weberPsi N) % 8 := by
  have hS : InGammaTheta matS := ⟨by decide, by decide, by decide⟩
  rcases gammaTheta_parity M hM with ⟨ha, _, _, _⟩ | ⟨ha, _, hb, _⟩ <;>
    rcases gammaTheta_parity N hN with ⟨he, _, _, _⟩ | ⟨he, _, hf, _⟩
  · exact weberPsi_mul_even_even M N hM hN ha he
  · have hNS : InGammaTheta (matMul N matS) := gammaTheta_mul N matS hN hS
    have hNSa : (matMul N matS).a % 2 = 1 := by dsimp [matMul, matS]; omega
    have h1 := weberPsi_mul_even_even M (matMul N matS) hM hNS ha hNSa
    rw [← matMul_assoc, weberPsi_mul_S (matMul M N) (gammaTheta_mul M N hM hN),
        weberPsi_mul_S N hN] at h1
    exact h1
  · have hSM : InGammaTheta (matMul matS M) := gammaTheta_mul matS M hS hM
    have hSMa : (matMul matS M).a % 2 = 1 := by dsimp [matMul, matS]; omega
    have h1 := weberPsi_mul_even_even (matMul matS M) N hSM hN hSMa he
    rw [matMul_assoc, weberPsi_S_mul (matMul M N) (gammaTheta_mul M N hM hN),
        weberPsi_S_mul M hM] at h1
    exact h1
  · have hSM : InGammaTheta (matMul matS M) := gammaTheta_mul matS M hS hM
    have hNS : InGammaTheta (matMul N matS) := gammaTheta_mul N matS hN hS
    have hSMa : (matMul matS M).a % 2 = 1 := by dsimp [matMul, matS]; omega
    have hNSa : (matMul N matS).a % 2 = 1 := by dsimp [matMul, matS]; omega
    have h1 := weberPsi_mul_even_even (matMul matS M) (matMul N matS) hSM hNS hSMa hNSa
    rw [weberPsi_S_mul M hM, weberPsi_mul_S N hN] at h1
    have h2 : matMul (matMul matS M) (matMul N matS) =
        matMul matS (matMul (matMul M N) matS) := by
      rw [matMul_assoc, ← matMul_assoc M N matS]
    rw [h2, weberPsi_S_mul _ (gammaTheta_mul _ matS (gammaTheta_mul M N hM hN) hS),
        weberPsi_mul_S _ (gammaTheta_mul M N hM hN)] at h1
    exact h1

private theorem part1_gammaTheta :
    ((InGammaTheta matOne ∧ InGammaTheta matS ∧ InGammaTheta matT2 ∧
      (∀ M N : Mat2Z, InGammaTheta M → InGammaTheta N → InGammaTheta (matMul M N)) ∧
      (∀ M : Mat2Z, InGammaTheta M →
        InGammaTheta (matInv M) ∧ matMul M (matInv M) = matOne ∧ matMul (matInv M) M = matOne)) ∧
     (weberPsi matOne = 0 ∧ weberPsi matS = 0 ∧ weberPsi matT2 = 7 ∧
      (∀ M N : Mat2Z, InGammaTheta M → InGammaTheta N →
        weberPsi (matMul M N) = (weberPsi M + weberPsi N) % 8))) :=
  ⟨⟨⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    gammaTheta_mul,
    gammaTheta_inv⟩,
   ⟨by decide, by decide, by decide, weberPsi_hom⟩⟩

/-! ### 3. Part 2: `T^2` action & phase cancellation on `StarkTriple n` -/

private theorem ediv_add_emod_eq (a b : Int) : b * (a / b) + a % b = a := by
  have := Int.emod_add_mul_ediv a b
  omega

private theorem part2_T2 (n k r s t : Int) (hn : n % 2 = 1) (hk : 3 ∣ k)
    (hS : StarkTriple n r s t) :
    let s' := starkT2S r s t
    let q := starkT2Q n r s t
    StarkTriple n r s' t ∧
    InGammaTheta (matT2Pow q) ∧
    matMul (upperMat r s t) matT2 = matMul (matT2Pow q) (upperMat r s' t) ∧
    (weberPsi (matT2Pow q) * k + weberPsi matT2 * (23 * n * k)) % 24 = 0 ∧
    starkT2InvS r s' t = s ∧
    starkT2S r (starkT2InvS r s t) t = s := by
  intro s' q
  rcases hS with ⟨hr, ht, hrt, hs16, hs0, hslt, u, v, w, hcop⟩
  have ht_odd : t % 2 = 1 := mul_odd_right (by rw [hrt]; exact hn)
  have ht2 : (t * t) % 8 = 1 := odd_sq_mod8 t ht_odd
  let d := 2 * r * (1 - t * t)
  have hd16 : 16 ∣ d := by
    let m := (1 - t * t) / 8
    have hm : 1 - t * t = 8 * m := by omega
    refine ⟨r * m, ?_⟩
    grind
  let q0 := (s + d) / (16 * t)
  have hdiv : 16 * t * q0 + s' = s + d := ediv_add_emod_eq (s + d) (16 * t)
  have hs'0 : 0 ≤ s' := Int.emod_nonneg (s + d) (by omega)
  have hs'lt : s' < 16 * t := Int.emod_lt_of_pos (s + d) (by omega)
  have hs'16 : 16 ∣ s' := by
    rcases hs16 with ⟨a, ha⟩
    rcases hd16 with ⟨b, hb⟩
    exact ⟨a + b - t * q0, by grind⟩
  have hcop' : ∃ u' v' w' : Int, u' * r + v' * s' + w' * t = 1 :=
    ⟨u - 2 * v * (1 - t * t), v, w + 16 * v * q0, by grind⟩
  have hST' : StarkTriple n r s' t := ⟨hr, ht, hrt, hs'16, hs'0, hs'lt, hcop'⟩
  have hGT : InGammaTheta (matT2Pow q) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp [matDet, matT2Pow]; omega
    · dsimp [matT2Pow]
    · dsimp [matT2Pow]; omega
  have hmat : matMul (upperMat r s t) matT2 = matMul (matT2Pow q) (upperMat r s' t) := by
    have hq_def : q = n + 8 * q0 := rfl
    have hs'_eq : 16 * t * q0 + s' = s + 2 * r * (1 - t * t) := hdiv
    dsimp [matMul, upperMat, matT2, matT2Pow]
    simp only [Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
    have hb : r * 2 + s = s' + 2 * q * t := by grind
    rw [hb]
  have hphase : (weberPsi (matT2Pow q) * k + weberPsi matT2 * (23 * n * k)) % 24 = 0 := by
    have hpsi_q : weberPsi (matT2Pow q) = (-q) % 8 := by
      dsimp [weberPsi, matT2Pow]
      have : (0 - 2 * q) / 2 * 1 = -q := by omega
      rw [this]
    have hpsi_t2 : weberPsi matT2 = 7 := by decide
    rw [hpsi_q, hpsi_t2]
    rcases hk with ⟨m, rfl⟩
    have hqn : (-q) % 8 = (-n) % 8 := by
      have hq : q = n + 8 * q0 := rfl
      rw [hq]; omega
    rw [hqn]
    let z := ((-n) % 8 + 7 * (23 * n)) / 8
    have hz : (-n) % 8 + 7 * (23 * n) = 8 * z := by omega
    have hfact : (-n) % 8 * (3 * m) + 7 * (23 * n * (3 * m)) = 24 * (z * m) := by grind
    omega
  have hinv1 : starkT2InvS r s' t = s := by
    show (s' - d) % (16 * t) = s
    have h1 : s' - d = s + (16 * t) * (-q0) := by grind
    rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hs0 hslt]
  have hinv2 : starkT2S r (starkT2InvS r s t) t = s := by
    show ((s - d) % (16 * t) + d) % (16 * t) = s
    let q1 := (s - d) / (16 * t)
    have hdiv1 : 16 * t * q1 + (s - d) % (16 * t) = s - d := ediv_add_emod_eq (s - d) (16 * t)
    have h1 : (s - d) % (16 * t) + d = s + (16 * t) * (-q1) := by grind
    rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hs0 hslt]
  exact ⟨hST', hGT, hmat, hphase, hinv1, hinv2⟩

/-! ### 4. Part 3: `S` action, uniqueness & involution on `StarkTriple n` -/

private theorem int_div_mul_cancel {a b : Int} (h : b ∣ a) : b * (a / b) = a := by
  rcases h with ⟨k, rfl⟩
  by_cases hb : b = 0
  · subst hb; simp
  · rw [Int.mul_ediv_cancel_left k hb]

private theorem bezout_nat :
    ∀ (b a : Nat), ∃ (g : Nat) (x y : Int),
      (g : Int) ∣ (a : Int) ∧ (g : Int) ∣ (b : Int) ∧ (g : Int) = (a : Int) * x + (b : Int) * y := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a
    by_cases hb : b = 0
    · subst hb
      exact ⟨a, 1, 0, ⟨1, by omega⟩, ⟨0, by omega⟩, by omega⟩
    · have hmod : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      rcases ih (a % b) hmod b with ⟨g, x, y, hgb, hgr, hlin⟩
      have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
      have hdivI : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
        omega
      refine ⟨g, y, x - ((a / b : Nat) : Int) * y, ?_, hgb, ?_⟩
      · rcases hgb with ⟨kb, hkb⟩
        rcases hgr with ⟨kr, hkr⟩
        exact ⟨kb * ((a / b : Nat) : Int) + kr, by grind⟩
      · grind

private theorem p3_hs0_16_aux (g s s0 m p : Int)
    (h1 : g * s0 = s) (h2 : s = 16 * m) (h3 : 1 - g * g * g * g = 16 * p) :
    s0 = 16 * (g * g * g * m + p * s0) := by
  grind

private theorem p3_hd1_16_aux (d0 t0 p : Int) (h1 : 1 - t0 * t0 * t0 * t0 = 16 * p) :
    d0 - d0 * t0 * t0 * t0 * t0 = 16 * (d0 * p) := by
  grind

private theorem p3_hs'_16_aux (d1 p r t' q s' : Int)
    (h1 : d1 = 16 * p) (h2 : 16 * t' * q + s' = -d1 * r) :
    s' = 16 * (-p * r - t' * q) := by
  grind

private theorem p3_hmat_aux (r s t g s0 t0 b1 d1 q s' : Int)
    (h1 : g * s0 = s) (h2 : g * t0 = t) (h3 : s0 * d1 - t0 * b1 = 1)
    (h4 : 16 * (t0 * r) * q + s' = -d1 * r) :
    matMul (upperMat r s t) matS =
      matMul { a := s0, b := b1 + 16 * q * s0, c := t0, d := d1 + 16 * q * t0 }
        (upperMat g s' (t0 * r)) := by
  dsimp [matMul, upperMat, matS]
  congr 1 <;> grind

private theorem p3_hcop'_aux (u v w r s t ga gb gc gd r' s' t' : Int)
    (hc : u * r + v * s + w * t = 1)
    (ha : r * 0 + s * 1 = ga * r' + gb * 0)
    (hb : r * -1 + s * 0 = ga * s' + gb * t')
    (hcc : 0 * 0 + t * 1 = gc * r' + gd * 0) :
    (v * ga + w * gc) * r' + -u * ga * s' + -u * gb * t' = 1 := by
  grind

private theorem part3_S_exist (n r s t : Int) (hn : n % 2 = 1) (hS : StarkTriple n r s t) :
    ∃ (gamma : Mat2Z) (r' s' t' : Int),
      InGammaTheta gamma ∧ 16 ∣ gamma.a ∧ 16 ∣ gamma.d ∧
      StarkTriple n r' s' t' ∧
      matMul (upperMat r s t) matS = matMul gamma (upperMat r' s' t') ∧
      weberPsi gamma = 0 := by
  rcases hS with ⟨hr, ht, hrt, hs16, hs0, _, u, v, w, hcop⟩
  rcases bezout_nat t.toNat s.toNat with ⟨gNat, d0, b0', hg_dvd_sN, hg_dvd_tN, hbezN⟩
  have hs_nat : (s.toNat : Int) = s := by omega
  have ht_nat : (t.toNat : Int) = t := by omega
  rw [hs_nat] at hg_dvd_sN hbezN
  rw [ht_nat] at hg_dvd_tN hbezN
  let g : Int := (gNat : Int)
  have hg_dvd_s : g ∣ s := hg_dvd_sN
  have hg_dvd_t : g ∣ t := hg_dvd_tN
  have hg_pos : 0 < g := by
    have hne : g ≠ 0 := by
      intro h0
      rw [h0] at hg_dvd_t
      rcases hg_dvd_t with ⟨k, hk⟩
      omega
    have hge : 0 ≤ g := Int.natCast_nonneg gNat
    omega
  let s0 := s / g
  let t0 := t / g
  have hs_eq : g * s0 = s := int_div_mul_cancel hg_dvd_s
  have ht_eq : g * t0 = t := int_div_mul_cancel hg_dvd_t
  have ht0_pos : 0 < t0 := by
    by_cases hle : t0 ≤ 0
    · have : g * t0 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
    · omega
  have ht_odd : t % 2 = 1 := mul_odd_right (by rw [hrt]; exact hn)
  have hg_odd : g % 2 = 1 := mul_odd_left (by rw [ht_eq]; exact ht_odd)
  have ht0_odd : t0 % 2 = 1 := mul_odd_right (by rw [ht_eq]; exact ht_odd)
  have hs0_16 : 16 ∣ s0 := by
    rcases hs16 with ⟨m, hm⟩
    rcases odd_pow4_mod16 g hg_odd with ⟨p, hp⟩
    exact ⟨g * g * g * m + p * s0, p3_hs0_16_aux g s s0 m p hs_eq hm hp⟩
  let b0 := -b0'
  have hbez0 : s0 * d0 - t0 * b0 = 1 := by
    have h1 : g * (s0 * d0 - t0 * b0) = g * 1 := by
      have : g = s * d0 + t * b0' := hbezN
      grind
    exact Int.eq_of_mul_eq_mul_left (by omega) h1
  let m := d0 * t0 * t0 * t0
  let d1 := d0 - m * t0
  let b1 := b0 - m * s0
  have hdet1 : s0 * d1 - t0 * b1 = 1 := by grind
  have hd1_16 : 16 ∣ d1 := by
    rcases odd_pow4_mod16 t0 ht0_odd with ⟨p, hp⟩
    exact ⟨d0 * p, p3_hd1_16_aux d0 t0 p hp⟩
  let r' := g
  let t' := t0 * r
  have ht'_pos : 0 < t' := Int.mul_pos ht0_pos hr
  have hrt' : r' * t' = n := by grind
  let s1 := -d1 * r
  let q := s1 / (16 * t')
  let s' := s1 % (16 * t')
  have hdiv : 16 * t' * q + s' = s1 := ediv_add_emod_eq s1 (16 * t')
  have hs'0 : 0 ≤ s' := Int.emod_nonneg s1 (by omega)
  have hs'lt : s' < 16 * t' := Int.emod_lt_of_pos s1 (by omega)
  have hs'16 : 16 ∣ s' := by
    rcases hd1_16 with ⟨p, hp⟩
    exact ⟨-p * r - t' * q, p3_hs'_16_aux d1 p r t' q s' hp hdiv⟩
  let gamma : Mat2Z := { a := s0, b := b1 + 16 * q * s0, c := t0, d := d1 + 16 * q * t0 }
  have hdet_g : matDet gamma = 1 := by dsimp [matDet, gamma]; grind
  have hga16 : 16 ∣ gamma.a := hs0_16
  have hgd16 : 16 ∣ gamma.d := by
    rcases hd1_16 with ⟨p, hp⟩
    exact ⟨p + q * t0, by dsimp [gamma]; grind⟩
  have hga_even : gamma.a % 2 = 0 := by rcases hga16 with ⟨p, hp⟩; omega
  have hgd_even : gamma.d % 2 = 0 := by rcases hgd16 with ⟨p, hp⟩; omega
  have hgb_odd : gamma.b % 2 = 1 := by
    have h1 := even_mul_any gamma.a gamma.d hga_even
    dsimp [matDet] at hdet_g
    have hbc_odd : (gamma.b * gamma.c) % 2 = 1 := by omega
    exact mul_odd_left hbc_odd
  have hgc_odd : gamma.c % 2 = 1 := ht0_odd
  have hGT : InGammaTheta gamma := ⟨hdet_g, by omega, by omega⟩
  have hpsi : weberPsi gamma = 0 := by
    dsimp [weberPsi]
    rw [if_neg (by omega)]
    rcases hga16 with ⟨pa, hpa⟩
    rcases hgd16 with ⟨pd, hpd⟩
    have hhalf : (gamma.a + gamma.d) / 2 = 8 * (pa + pd) := by omega
    rw [hhalf, Int.mul_assoc 8]
    omega
  have hmat : matMul (upperMat r s t) matS = matMul gamma (upperMat r' s' t') :=
    p3_hmat_aux r s t g s0 t0 b1 d1 q s' hs_eq ht_eq hdet1 hdiv
  have hcop' : ∃ u' v' w' : Int, u' * r' + v' * s' + w' * t' = 1 := by
    have h1 := congrArg Mat2Z.a hmat
    have h2 := congrArg Mat2Z.b hmat
    have h3 := congrArg Mat2Z.c hmat
    dsimp [matMul, upperMat, matS] at h1 h2 h3
    exact ⟨v * gamma.a + w * gamma.c, -u * gamma.a, -u * gamma.b,
      p3_hcop'_aux u v w r s t gamma.a gamma.b gamma.c gamma.d r' s' t' hcop h1 h2 h3⟩
  exact ⟨gamma, r', s', t', hGT, hga16, hgd16, ⟨hg_pos, ht'_pos, hrt', hs'16, hs'0, hs'lt, hcop'⟩, hmat, hpsi⟩

private theorem stark_upper_unique (n r1 s1 t1 r2 s2 t2 : Int) (h : Mat2Z)
    (hn : n % 2 = 1)
    (hS1 : StarkTriple n r1 s1 t1) (hS2 : StarkTriple n r2 s2 t2)
    (hh : InGammaTheta h)
    (heq : matMul h (upperMat r1 s1 t1) = upperMat r2 s2 t2) :
    r1 = r2 ∧ s1 = s2 ∧ t1 = t2 := by
  rcases hS1 with ⟨hr1, ht1, hrt1, hs1_16, hs1_0, hs1_lt, _⟩
  rcases hS2 with ⟨hr2, ht2, hrt2, hs2_16, hs2_0, hs2_lt, _⟩
  have ha := congrArg Mat2Z.a heq
  have hb := congrArg Mat2Z.b heq
  have hc := congrArg Mat2Z.c heq
  have hd := congrArg Mat2Z.d heq
  dsimp [matMul, upperMat] at ha hb hc hd
  simp only [Int.mul_zero, Int.add_zero] at ha hb hc hd
  have hhc : h.c = 0 := by
    by_cases h0 : h.c = 0
    · exact h0
    · exact absurd hc (Int.mul_ne_zero h0 (by omega))
  have hdet := hh.1
  dsimp [matDet] at hdet
  rw [hhc, Int.mul_zero, Int.sub_zero] at hdet
  have hha : h.a = 1 := by
    have hpos : 0 < h.a := by
      by_cases hle : h.a ≤ 0
      · have : h.a * r1 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
      · omega
    have hd_pos : 0 < h.d := by
      by_cases hle : h.d ≤ 0
      · have : h.a * h.d ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
        omega
      · omega
    have hle1 : h.a ≤ 1 := by
      by_cases hgt : 2 ≤ h.a
      · have : 2 * 1 ≤ h.a * h.d := Int.mul_le_mul hgt (by omega) (by omega) (by omega)
        omega
      · omega
    omega
  have hhd : h.d = 1 := by rw [hha, Int.one_mul] at hdet; exact hdet
  have hr12 : r1 = r2 := by rw [hha, Int.one_mul] at ha; exact ha
  have ht12 : t1 = t2 := by rw [hhc, Int.zero_mul, Int.zero_add, hhd, Int.one_mul] at hd; exact hd
  have hs12 : s1 = s2 := by
    rw [hha, Int.one_mul] at hb
    have hbt16 : 16 ∣ h.b * t1 := by
      rcases hs1_16 with ⟨a1, ha1⟩
      rcases hs2_16 with ⟨a2, ha2⟩
      exact ⟨a2 - a1, by grind⟩
    have ht1_odd : t1 % 2 = 1 := mul_odd_right (by rw [hrt1]; exact hn)
    have hb16 : 16 ∣ h.b := by
      rcases hbt16 with ⟨m, hm⟩
      rcases odd_pow4_mod16 t1 ht1_odd with ⟨p, hp⟩
      exact ⟨m * t1 * t1 * t1 + h.b * p, by grind⟩
    rcases hb16 with ⟨q, hq⟩
    have hdiff : s2 - s1 = (16 * t1) * q := by grind
    have hq0 : q = 0 := by
      by_cases hpos : 1 ≤ q
      · have := Int.mul_le_mul_of_nonneg_left hpos (show (0 : Int) ≤ 16 * t1 by omega)
        omega
      · by_cases hneg : q ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hneg (show (0 : Int) ≤ 16 * t1 by omega)
          omega
        · omega
    rw [hq0, Int.mul_zero] at hdiff
    omega
  exact ⟨hr12, hs12, ht12⟩

private theorem part3_S_unique (n r s t r1 s1 t1 r2 s2 t2 : Int) (g1 g2 : Mat2Z)
    (hn : n % 2 = 1)
    (hS1 : StarkTriple n r1 s1 t1) (hS2 : StarkTriple n r2 s2 t2)
    (hg1 : InGammaTheta g1) (hg2 : InGammaTheta g2)
    (heq1 : matMul (upperMat r s t) matS = matMul g1 (upperMat r1 s1 t1))
    (heq2 : matMul (upperMat r s t) matS = matMul g2 (upperMat r2 s2 t2)) :
    r1 = r2 ∧ s1 = s2 ∧ t1 = t2 := by
  have hinv2 := gammaTheta_inv g2 hg2
  have h1 : matMul (matMul (matInv g2) g1) (upperMat r1 s1 t1) = upperMat r2 s2 t2 := by
    rw [matMul_assoc, ← heq1, heq2, ← matMul_assoc, hinv2.2.2, matMul_one_left]
  exact stark_upper_unique n r1 s1 t1 r2 s2 t2 (matMul (matInv g2) g1)
    hn hS1 hS2 (gammaTheta_mul _ _ hinv2.1 hg1) h1

private theorem part3_S_invol (n r s t r1 s1 t1 r2 s2 t2 : Int) (g1 g2 : Mat2Z)
    (hn : n % 2 = 1)
    (hS : StarkTriple n r s t) (hS2 : StarkTriple n r2 s2 t2)
    (hg1 : InGammaTheta g1) (hg2 : InGammaTheta g2)
    (heq1 : matMul (upperMat r s t) matS = matMul g1 (upperMat r1 s1 t1))
    (heq2 : matMul (upperMat r1 s1 t1) matS = matMul g2 (upperMat r2 s2 t2)) :
    r2 = r ∧ s2 = s ∧ t2 = t := by
  have hnegI : InGammaTheta (matMul matS matS) :=
    gammaTheta_mul matS matS ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
  have hSS : ∀ A : Mat2Z, matMul A (matMul matS matS) = matMul (matMul matS matS) A := by
    intro A; cases A
    simp only [matMul, matS, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
               Int.neg_mul, Int.mul_neg, Int.zero_add, Int.add_zero]
    congr 1 <;> omega
  have h1 : matMul (matMul (matMul matS matS) (matMul g1 g2)) (upperMat r2 s2 t2) =
      upperMat r s t := by
    have hcomp : matMul (upperMat r s t) (matMul matS matS) =
        matMul (matMul g1 g2) (upperMat r2 s2 t2) := by
      rw [← matMul_assoc, heq1, matMul_assoc, heq2, ← matMul_assoc]
    rw [matMul_assoc, ← hcomp, ← hSS, matMul_assoc]
    have hS4 : matMul (matMul matS matS) (matMul matS matS) = matOne := rfl
    rw [hS4]
    cases upperMat r s t
    simp only [matMul, matOne, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  exact stark_upper_unique n r2 s2 t2 r s t
    (matMul (matMul matS matS) (matMul g1 g2))
    hn hS2 hS (gammaTheta_mul _ _ hnegI (gammaTheta_mul g1 g2 hg1 hg2)) h1

/-! ### 5. Part 4: Concrete `n = 3` orbit -/

private theorem part4_n3 :
    StarkTriple 3 3 0 1 ∧ StarkTriple 3 1 0 3 ∧ StarkTriple 3 1 16 3 ∧ StarkTriple 3 1 32 3 ∧
    starkT2S 3 0 1 = 0 ∧ starkT2S 1 0 3 = 32 ∧ starkT2S 1 32 3 = 16 ∧ starkT2S 1 16 3 = 0 ∧
    matMul (upperMat 3 0 1) matS = matMul matS (upperMat 1 0 3) ∧
    let g3 : Mat2Z := { a := 16, b := -171, c := 3, d := -32 }
    InGammaTheta g3 ∧ weberPsi g3 = 0 ∧
    matMul (upperMat 1 16 3) matS = matMul g3 (upperMat 1 32 3) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl,
          ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨by omega, by omega, by omega, ⟨0, by omega⟩, by omega, by omega, ⟨0, 0, 1, by omega⟩⟩
  · exact ⟨by omega, by omega, by omega, ⟨0, by omega⟩, by omega, by omega, ⟨1, 0, 0, by omega⟩⟩
  · exact ⟨by omega, by omega, by omega, ⟨1, by omega⟩, by omega, by omega, ⟨1, 0, 0, by omega⟩⟩
  · exact ⟨by omega, by omega, by omega, ⟨2, by omega⟩, by omega, by omega, ⟨1, 0, 0, by omega⟩⟩

/-! ### 6. Final solution theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_295559.main :=
  ⟨part1_gammaTheta, part2_T2, ⟨part3_S_exist, part3_S_unique, part3_S_invol⟩, part4_n3⟩
