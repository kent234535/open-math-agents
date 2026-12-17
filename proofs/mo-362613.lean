import OMAStatements.S_mo_362613

open OMA.S_mo_362613

private lemma mat2_ext {M N : Mat2}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) :
    M = N := by
  cases M
  cases N
  simp only at ha hb hc hd
  subst ha
  subst hb
  subst hc
  subst hd
  rfl

private lemma mat2_mul_assoc (A B C : Mat2) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  apply mat2_ext <;> dsimp [Mat2.mul] <;> ring

private lemma mat2_id_mul (A : Mat2) : Mat2.mul Mat2.id A = A := by
  apply mat2_ext <;> dsimp [Mat2.mul, Mat2.id] <;> ring

private lemma mat2_mul_id (A : Mat2) : Mat2.mul A Mat2.id = A := by
  apply mat2_ext <;> dsimp [Mat2.mul, Mat2.id] <;> ring

private lemma mat2_zero_mul (A : Mat2) : Mat2.mul Mat2.zero A = Mat2.zero := by
  apply mat2_ext <;> dsimp [Mat2.mul, Mat2.zero] <;> ring

private lemma mat2_mul_zero (A : Mat2) : Mat2.mul A Mat2.zero = Mat2.zero := by
  apply mat2_ext <;> dsimp [Mat2.mul, Mat2.zero] <;> ring

private lemma inv_of_det_ne_zero (P : Mat2) (hdet : P.det ≠ 0) :
    ∃ Q : Mat2, Mat2.mul P Q = Mat2.id ∧ Mat2.mul Q P = Mat2.id := by
  let s : Rat := P.det⁻¹
  have hs : P.det * s = 1 := mul_inv_cancel₀ hdet
  refine ⟨⟨P.d * s, -(P.b * s), -(P.c * s), P.a * s⟩, ?_, ?_⟩
  · apply mat2_ext <;> dsimp [Mat2.mul, Mat2.id]
    · calc
        P.a * (P.d * s) + P.b * -(P.c * s) = P.det * s := by dsimp [Mat2.det]; ring
        _ = 1 := hs
    · ring
    · ring
    · calc
        P.c * -(P.b * s) + P.d * (P.a * s) = P.det * s := by dsimp [Mat2.det]; ring
        _ = 1 := hs
  · apply mat2_ext <;> dsimp [Mat2.mul, Mat2.id]
    · calc
        P.d * s * P.a + -(P.b * s) * P.c = P.det * s := by dsimp [Mat2.det]; ring
        _ = 1 := hs
    · ring
    · ring
    · calc
        -(P.c * s) * P.b + P.a * s * P.d = P.det * s := by dsimp [Mat2.det]; ring
        _ = 1 := hs

private lemma hodge_tate_of_intertwine (Θ P : Mat2) (w₁ w₂ : Int)
    (hdet : P.det ≠ 0)
    (hinter : Mat2.mul Θ P = Mat2.mul P (Mat2.diag (w₁ : Rat) (w₂ : Rat))) :
    IsHodgeTate Θ := by
  rcases inv_of_det_ne_zero P hdet with ⟨Q, hPQ, hQP⟩
  refine ⟨P, Q, w₁, w₂, hPQ, hQP, ?_⟩
  rw [mat2_mul_assoc, hinter, ← mat2_mul_assoc, hQP, mat2_id_mul]

private lemma higher_weight_hodge_tate (k : Nat) (Θ : Mat2)
    (hk : 1 < k) (hht : HasHodgeTateSenWeights Θ k) : IsHodgeTate Θ := by
  rcases hht with ⟨htr, hdet⟩
  dsimp [Mat2.trace, Mat2.det] at htr hdet
  set r : Rat := (k : Rat) - 1
  have hr : r ≠ 0 := by
    intro h0
    have hk1 : (k : Rat) = 1 := by
      have : (k : Rat) - 1 + 1 = 0 + 1 := congrArg (· + 1) h0
      simpa using this
    have hk_nat : k = 1 := by exact_mod_cast hk1
    omega
  have hw2 : (((k : Int) - 1 : Int) : Rat) = r := by
    push_cast
    rfl
  rcases Decidable.em (Θ.a = 0) with ha | ha
  · have hd : Θ.d = r := by
      rw [ha, zero_add] at htr
      exact htr
    have hbc : Θ.b * Θ.c = 0 := by
      rw [ha, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact hdet
    rcases Decidable.em (Θ.b = 0) with hb | hb
    · apply hodge_tate_of_intertwine Θ ⟨r, 0, -Θ.c, 1⟩ 0 ((k : Int) - 1)
      · dsimp [Mat2.det]
        simpa using hr
      · apply mat2_ext <;> dsimp [Mat2.mul, Mat2.diag]
        · rw [ha, hb]; ring
        · rw [ha, hb]; ring
        · rw [hd]; ring
        · rw [hd, hw2]; ring
    · have hc : Θ.c = 0 := (mul_eq_zero.mp hbc).resolve_left hb
      apply hodge_tate_of_intertwine Θ ⟨1, Θ.b, 0, r⟩ 0 ((k : Int) - 1)
      · dsimp [Mat2.det]
        simpa using hr
      · apply mat2_ext <;> dsimp [Mat2.mul, Mat2.diag]
        · rw [ha]; ring
        · rw [ha, hw2]; ring
        · rw [hc]; ring
        · rw [hc, hd, hw2]; ring
  · rcases Decidable.em (Θ.c = 0) with hc | hc
    · have had : Θ.a * Θ.d = 0 := by
        rw [hc, mul_zero, sub_zero] at hdet
        exact hdet
      have hd : Θ.d = 0 := (mul_eq_zero.mp had).resolve_left ha
      have ha_r : Θ.a = r := by
        rw [hd, add_zero] at htr
        exact htr
      apply hodge_tate_of_intertwine Θ ⟨-Θ.b, 1, r, 0⟩ 0 ((k : Int) - 1)
      · dsimp [Mat2.det]
        intro hneg
        apply hr
        have : -r = 0 := by simpa using hneg
        exact neg_eq_zero.mp this
      · apply mat2_ext <;> dsimp [Mat2.mul, Mat2.diag]
        · rw [ha_r]; ring
        · rw [ha_r, hw2]; ring
        · rw [hc, hd]; ring
        · rw [hc, hd]; ring
    · apply hodge_tate_of_intertwine Θ ⟨-Θ.d, Θ.a, Θ.c, Θ.c⟩ 0 ((k : Int) - 1)
      · dsimp [Mat2.det]
        intro h0
        have hcr : Θ.c * r = 0 := by
          have : -(Θ.c * r) = 0 := by
            calc
              -(Θ.c * r) = -(Θ.c * (Θ.a + Θ.d)) := by rw [htr]
              _ = -Θ.d * Θ.c - Θ.a * Θ.c := by ring
              _ = 0 := h0
          exact neg_eq_zero.mp this
        exact hc ((mul_eq_zero.mp hcr).resolve_right hr)
      · have hbc_eq : Θ.b * Θ.c = Θ.a * Θ.d := by
          have hadd := congrArg (· + Θ.b * Θ.c) hdet
          calc
            Θ.b * Θ.c = 0 + Θ.b * Θ.c := by ring
            _ = Θ.a * Θ.d - Θ.b * Θ.c + Θ.b * Θ.c := hadd.symm
            _ = Θ.a * Θ.d := by ring
        apply mat2_ext <;> dsimp [Mat2.mul, Mat2.diag]
        · rw [hbc_eq]; ring
        · calc
            Θ.a * Θ.a + Θ.b * Θ.c = Θ.a * Θ.a + Θ.a * Θ.d := by rw [hbc_eq]
            _ = Θ.a * (Θ.a + Θ.d) := by ring
            _ = Θ.a * r := by rw [htr]
            _ = Θ.a * (((k : Int) - 1 : Int) : Rat) := by rw [hw2]
            _ = -Θ.d * 0 + Θ.a * (((k : Int) - 1 : Int) : Rat) := by ring
        · ring
        · calc
            Θ.c * Θ.a + Θ.d * Θ.c = Θ.c * (Θ.a + Θ.d) := by ring
            _ = Θ.c * r := by rw [htr]
            _ = Θ.c * (((k : Int) - 1 : Int) : Rat) := by rw [hw2]
            _ = Θ.c * 0 + Θ.c * (((k : Int) - 1 : Int) : Rat) := by ring

private lemma weight1_sq_zero (Θ : Mat2) (hht : HasHodgeTateSenWeights Θ 1) :
    Mat2.mul Θ Θ = Mat2.zero := by
  rcases hht with ⟨htr, hdet⟩
  dsimp [Mat2.trace, Mat2.det] at htr hdet
  have htr0 : Θ.a + Θ.d = 0 := by simpa using htr
  have hbc : Θ.b * Θ.c = Θ.a * Θ.d := by
    have hadd := congrArg (· + Θ.b * Θ.c) hdet
    calc
      Θ.b * Θ.c = 0 + Θ.b * Θ.c := by ring
      _ = Θ.a * Θ.d - Θ.b * Θ.c + Θ.b * Θ.c := hadd.symm
      _ = Θ.a * Θ.d := by ring
  apply mat2_ext <;> dsimp [Mat2.mul, Mat2.zero]
  · calc
      Θ.a * Θ.a + Θ.b * Θ.c = Θ.a * Θ.a + Θ.a * Θ.d := by rw [hbc]
      _ = Θ.a * (Θ.a + Θ.d) := by ring
      _ = Θ.a * 0 := by rw [htr0]
      _ = 0 := by ring
  · calc
      Θ.a * Θ.b + Θ.b * Θ.d = Θ.b * (Θ.a + Θ.d) := by ring
      _ = Θ.b * 0 := by rw [htr0]
      _ = 0 := by ring
  · calc
      Θ.c * Θ.a + Θ.d * Θ.c = Θ.c * (Θ.a + Θ.d) := by ring
      _ = Θ.c * 0 := by rw [htr0]
      _ = 0 := by ring
  · calc
      Θ.c * Θ.b + Θ.d * Θ.d = Θ.b * Θ.c + Θ.d * Θ.d := by ring
      _ = Θ.a * Θ.d + Θ.d * Θ.d := by rw [hbc]
      _ = Θ.d * (Θ.a + Θ.d) := by ring
      _ = Θ.d * 0 := by rw [htr0]
      _ = 0 := by ring

private lemma weight1_hodge_tate_iff_zero (Θ : Mat2) (hht : HasHodgeTateSenWeights Θ 1) :
    IsHodgeTate Θ ↔ Θ = Mat2.zero := by
  constructor
  · intro hHT
    rcases hHT with ⟨P, Q, w₁, w₂, hPQ, hQP, hdiag⟩
    have hsq : Mat2.mul Θ Θ = Mat2.zero := weight1_sq_zero Θ hht
    have hdsq :
        Mat2.mul (Mat2.diag (w₁ : Rat) (w₂ : Rat)) (Mat2.diag (w₁ : Rat) (w₂ : Rat)) =
          Mat2.zero := by
      rw [← hdiag]
      calc
        Mat2.mul (Mat2.mul (Mat2.mul Q Θ) P) (Mat2.mul (Mat2.mul Q Θ) P)
            = Mat2.mul (Mat2.mul Q Θ) (Mat2.mul (Mat2.mul P Q) (Mat2.mul Θ P)) := by
                simp only [mat2_mul_assoc]
        _ = Mat2.mul (Mat2.mul Q Θ) (Mat2.mul Mat2.id (Mat2.mul Θ P)) := by rw [hPQ]
        _ = Mat2.mul Q (Mat2.mul (Mat2.mul Θ Θ) P) := by
              rw [mat2_id_mul]; simp only [mat2_mul_assoc]
        _ = Mat2.mul Q (Mat2.mul Mat2.zero P) := by rw [hsq]
        _ = Mat2.zero := by rw [mat2_zero_mul, mat2_mul_zero]
    have hw1sq : (w₁ : Rat) * (w₁ : Rat) = 0 := by
      have := congrArg Mat2.a hdsq
      dsimp [Mat2.mul, Mat2.diag, Mat2.zero] at this
      simpa using this
    have hw2sq : (w₂ : Rat) * (w₂ : Rat) = 0 := by
      have := congrArg Mat2.d hdsq
      dsimp [Mat2.mul, Mat2.diag, Mat2.zero] at this
      simpa using this
    have hw1 : (w₁ : Rat) = 0 := mul_self_eq_zero.mp hw1sq
    have hw2 : (w₂ : Rat) = 0 := mul_self_eq_zero.mp hw2sq
    have hdiag0 : Mat2.mul (Mat2.mul Q Θ) P = Mat2.zero := by
      rw [hdiag]
      exact mat2_ext hw1 rfl rfl hw2
    calc
      Θ = Mat2.mul (Mat2.mul Mat2.id Θ) Mat2.id := by rw [mat2_id_mul, mat2_mul_id]
      _ = Mat2.mul (Mat2.mul (Mat2.mul P Q) Θ) (Mat2.mul P Q) := by rw [hPQ]
      _ = Mat2.mul P (Mat2.mul (Mat2.mul (Mat2.mul Q Θ) P) Q) := by
            simp only [mat2_mul_assoc]
      _ = Mat2.mul P (Mat2.mul Mat2.zero Q) := by rw [hdiag0]
      _ = Mat2.zero := by rw [mat2_zero_mul, mat2_mul_zero]
  · intro h0
    subst h0
    refine ⟨Mat2.id, Mat2.id, 0, 0, mat2_id_mul Mat2.id, mat2_id_mul Mat2.id, ?_⟩
    apply mat2_ext <;> dsimp [Mat2.mul, Mat2.id, Mat2.zero, Mat2.diag] <;> ring

private lemma monodromy_pow_formula (Θ : Mat2) (hsq : Mat2.mul Θ Θ = Mat2.zero) (m : Nat) :
    Mat2.pow (Mat2.add Mat2.id Θ) m =
      ⟨1 + (m : Rat) * Θ.a, (m : Rat) * Θ.b, (m : Rat) * Θ.c, 1 + (m : Rat) * Θ.d⟩ := by
  have ha2 : Θ.a * Θ.a + Θ.b * Θ.c = 0 := congrArg Mat2.a hsq
  have hb2 : Θ.a * Θ.b + Θ.b * Θ.d = 0 := congrArg Mat2.b hsq
  have hc2 : Θ.c * Θ.a + Θ.d * Θ.c = 0 := congrArg Mat2.c hsq
  have hd2 : Θ.c * Θ.b + Θ.d * Θ.d = 0 := congrArg Mat2.d hsq
  induction m with
  | zero =>
    apply mat2_ext <;> dsimp [Mat2.pow, Mat2.id] <;> ring
  | succ n ih =>
    rw [Mat2.pow, ih]
    apply mat2_ext <;> dsimp [Mat2.mul, Mat2.add, Mat2.id] <;> push_cast
    · calc
        (1 + (n : Rat) * Θ.a) * (1 + Θ.a) + (n : Rat) * Θ.b * (0 + Θ.c)
            = 1 + ((n : Rat) + 1) * Θ.a + (n : Rat) * (Θ.a * Θ.a + Θ.b * Θ.c) := by ring
        _ = 1 + ((n : Rat) + 1) * Θ.a := by rw [ha2]; ring
    · calc
        (1 + (n : Rat) * Θ.a) * (0 + Θ.b) + (n : Rat) * Θ.b * (1 + Θ.d)
            = ((n : Rat) + 1) * Θ.b + (n : Rat) * (Θ.a * Θ.b + Θ.b * Θ.d) := by ring
        _ = ((n : Rat) + 1) * Θ.b := by rw [hb2]; ring
    · calc
        (n : Rat) * Θ.c * (1 + Θ.a) + (1 + (n : Rat) * Θ.d) * (0 + Θ.c)
            = ((n : Rat) + 1) * Θ.c + (n : Rat) * (Θ.c * Θ.a + Θ.d * Θ.c) := by ring
        _ = ((n : Rat) + 1) * Θ.c := by rw [hc2]; ring
    · calc
        (n : Rat) * Θ.c * (0 + Θ.b) + (1 + (n : Rat) * Θ.d) * (1 + Θ.d)
            = 1 + ((n : Rat) + 1) * Θ.d + (n : Rat) * (Θ.c * Θ.b + Θ.d * Θ.d) := by ring
        _ = 1 + ((n : Rat) + 1) * Θ.d := by rw [hd2]; ring

private lemma classical_weight1_hodge_tate (Θ : Mat2)
    (hht : HasHodgeTateSenWeights Θ 1) (hfin : HasFiniteMonodromy Θ) :
    IsHodgeTate Θ := by
  rcases hfin with ⟨m, hm_pos, hm_id⟩
  have hsq : Mat2.mul Θ Θ = Mat2.zero := weight1_sq_zero Θ hht
  rw [monodromy_pow_formula Θ hsq m] at hm_id
  have hm_ne : (m : Rat) ≠ 0 := by
    intro h0
    have hm0 : m = 0 := by exact_mod_cast h0
    omega
  have ha : Θ.a = 0 := by
    have h1 : 1 + (m : Rat) * Θ.a = 1 := congrArg Mat2.a hm_id
    have h2 : (m : Rat) * Θ.a = 0 := by
      have := congrArg (· - 1) h1
      simpa using this
    exact (mul_eq_zero.mp h2).resolve_left hm_ne
  have hb : Θ.b = 0 := by
    have h1 : (m : Rat) * Θ.b = 0 := congrArg Mat2.b hm_id
    exact (mul_eq_zero.mp h1).resolve_left hm_ne
  have hc : Θ.c = 0 := by
    have h1 : (m : Rat) * Θ.c = 0 := congrArg Mat2.c hm_id
    exact (mul_eq_zero.mp h1).resolve_left hm_ne
  have hd : Θ.d = 0 := by
    have h1 : 1 + (m : Rat) * Θ.d = 1 := congrArg Mat2.d hm_id
    have h2 : (m : Rat) * Θ.d = 0 := by
      have := congrArg (· - 1) h1
      simpa using this
    exact (mul_eq_zero.mp h2).resolve_left hm_ne
  exact (weight1_hodge_tate_iff_zero Θ hht).mpr (mat2_ext ha hb hc hd)

private lemma not_all_trianguline_weight1_hodge_tate :
    ¬ (∀ (Θ : Mat2), HasHodgeTateSenWeights Θ 1 → IsTriangulineWeight1 Θ → IsHodgeTate Θ) := by
  intro hall
  let N : Mat2 := ⟨0, 1, 0, 0⟩
  have hht : HasHodgeTateSenWeights N 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [Mat2.trace, N]; ring
    · dsimp [Mat2.det, N]; ring
  have htri : IsTriangulineWeight1 N := ⟨rfl, rfl, rfl⟩
  have hHT : IsHodgeTate N := hall N hht htri
  have h0 : N = Mat2.zero := (weight1_hodge_tate_iff_zero N hht).mp hHT
  have h10 : (1 : Rat) = 0 := congrArg Mat2.b h0
  exact one_ne_zero h10

theorem OMA.solution : type_of% @OMA.S_mo_362613.main :=
  ⟨higher_weight_hodge_tate,
   classical_weight1_hodge_tate,
   weight1_hodge_tate_iff_zero,
   not_all_trianguline_weight1_hodge_tate⟩
