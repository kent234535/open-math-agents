import OMAStatements.S_mo_506951

open OMA.S_mo_506951

private lemma conj_mem_laurent {f : ℝ → ℂ} (hf : f ∈ laurentSubring) :
    (fun θ => starRingEnd ℂ (f θ)) ∈ laurentSubring := by
  refine Subring.closure_induction
    (p := fun g _ => (fun θ => starRingEnd ℂ (g θ)) ∈ laurentSubring)
    ?_ ?_ ?_ ?_ ?_ ?_ hf
  · rintro g (⟨c, rfl⟩ | rfl | rfl)
    · exact Subring.subset_closure (Or.inl ⟨starRingEnd ℂ c, rfl⟩)
    · have heq : (fun θ => starRingEnd ℂ (tFunc θ)) = tInvFunc := by
        funext θ; apply Complex.ext <;> simp [tFunc, tInvFunc]
      rw [heq]
      exact Subring.subset_closure (Or.inr (Or.inr rfl))
    · have heq : (fun θ => starRingEnd ℂ (tInvFunc θ)) = tFunc := by
        funext θ; apply Complex.ext <;> simp [tFunc, tInvFunc]
      rw [heq]
      exact Subring.subset_closure (Or.inr (Or.inl rfl))
  · have heq : (fun θ => starRingEnd ℂ ((0 : ℝ → ℂ) θ)) = 0 := by funext θ; simp
    rw [heq]; exact laurentSubring.zero_mem
  · have heq : (fun θ => starRingEnd ℂ ((1 : ℝ → ℂ) θ)) = 1 := by funext θ; simp
    rw [heq]; exact laurentSubring.one_mem
  · intro x y _ _ hx hy
    have heq : (fun θ => starRingEnd ℂ ((x + y) θ)) =
        (fun θ => starRingEnd ℂ (x θ)) + (fun θ => starRingEnd ℂ (y θ)) := by
      funext θ; simp
    rw [heq]; exact laurentSubring.add_mem hx hy
  · intro x _ hx
    have heq : (fun θ => starRingEnd ℂ ((-x) θ)) = -(fun θ => starRingEnd ℂ (x θ)) := by
      funext θ; simp
    rw [heq]; exact laurentSubring.neg_mem hx
  · intro x y _ _ hx hy
    have heq : (fun θ => starRingEnd ℂ ((x * y) θ)) =
        (fun θ => starRingEnd ℂ (x θ)) * (fun θ => starRingEnd ℂ (y θ)) := by
      funext θ; simp
    rw [heq]; exact laurentSubring.mul_mem hx hy

private lemma laurent_galois_decomp (b : LaurentC) :
    ∃! p : RealCircleRing × RealCircleRing,
      b = (p.1 : LaurentC) + iConst * (p.2 : LaurentC) := by
  let bConj : LaurentC := ⟨fun θ => starRingEnd ℂ (b.1 θ), conj_mem_laurent b.2⟩
  let halfB : LaurentC := ⟨Function.const ℝ (1 / 2 : ℂ),
    Subring.subset_closure (Or.inl ⟨1 / 2, rfl⟩)⟩
  let negHalfIB : LaurentC := ⟨Function.const ℝ (-Complex.I / 2),
    Subring.subset_closure (Or.inl ⟨-Complex.I / 2, rfl⟩)⟩
  let p₁ : RealCircleRing := ⟨halfB * (b + bConj), fun θ => by
    show ((1 / 2 : ℂ) * (b.1 θ + starRingEnd ℂ (b.1 θ))).im = 0
    simp⟩
  let p₂ : RealCircleRing := ⟨negHalfIB * (b - bConj), fun θ => by
    show ((-Complex.I / 2) * (b.1 θ - starRingEnd ℂ (b.1 θ))).im = 0
    simp⟩
  refine ⟨(p₁, p₂), ?_, ?_⟩
  · apply Subtype.ext
    funext θ
    apply Complex.ext
    · show (b.1 θ).re =
        ((1 / 2 : ℂ) * (b.1 θ + starRingEnd ℂ (b.1 θ)) +
          Complex.I * ((-Complex.I / 2) * (b.1 θ - starRingEnd ℂ (b.1 θ)))).re
      simp; ring
    · show (b.1 θ).im =
        ((1 / 2 : ℂ) * (b.1 θ + starRingEnd ℂ (b.1 θ)) +
          Complex.I * ((-Complex.I / 2) * (b.1 θ - starRingEnd ℂ (b.1 θ)))).im
      simp; ring
  · rintro ⟨q₁, q₂⟩ hq
    have hre : ∀ θ, (q₁.1.1 θ).re = (b.1 θ).re := fun θ => by
      have hθ := congrFun (congrArg Subtype.val hq) θ
      have h1 := congrArg Complex.re hθ
      have him2 := q₂.2 θ
      show (q₁.1.1 θ).re = (b.1 θ).re
      rw [h1]
      change (q₁.1.1 θ).re = (q₁.1.1 θ + Complex.I * q₂.1.1 θ).re
      simp [him2]
    have him : ∀ θ, (q₂.1.1 θ).re = (b.1 θ).im := fun θ => by
      have hθ := congrFun (congrArg Subtype.val hq) θ
      have h1 := congrArg Complex.im hθ
      have him1 := q₁.2 θ
      show (q₂.1.1 θ).re = (b.1 θ).im
      rw [h1]
      change (q₂.1.1 θ).re = (q₁.1.1 θ + Complex.I * q₂.1.1 θ).im
      simp [him1]
    ext1
    · apply Subtype.ext; apply Subtype.ext; funext θ
      apply Complex.ext
      · rw [hre θ]
        show (b.1 θ).re = ((1 / 2 : ℂ) * (b.1 θ + starRingEnd ℂ (b.1 θ))).re
        simp; ring
      · rw [q₁.2 θ, p₁.2 θ]
    · apply Subtype.ext; apply Subtype.ext; funext θ
      apply Complex.ext
      · rw [him θ]
        show (b.1 θ).im = ((-Complex.I / 2) * (b.1 θ - starRingEnd ℂ (b.1 θ))).re
        simp; ring
      · rw [q₂.2 θ, p₂.2 θ]

private lemma mobiusIdem_idem : mobiusIdem * mobiusIdem = mobiusIdem := by
  have hxy : xGen * xGen + yGen * yGen = 1 := by
    apply Subtype.ext; apply Subtype.ext; funext θ; apply Complex.ext
    · simp [xGen, yGen, -Complex.ofReal_cos, -Complex.ofReal_sin]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    · simp [xGen, yGen, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hh2 : halfA + halfA = 1 := by
    apply Subtype.ext; apply Subtype.ext; funext θ; apply Complex.ext
    · simp [halfA]; ring
    · simp [halfA]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mobiusIdem]
    linear_combination (halfA * halfA) * hxy + (halfA * (1 + xGen)) * hh2
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mobiusIdem]
    linear_combination (halfA * yGen) * hh2
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mobiusIdem]
    linear_combination (halfA * yGen) * hh2
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mobiusIdem]
    linear_combination (halfA * halfA) * hxy + (halfA * (1 - xGen)) * hh2

private lemma mobiusIdem_trivial_over_laurent :
    SameK0Class (mobiusIdem.map Subtype.val) (trivialRank1Idem.map Subtype.val) := by
  refine ⟨0, ?_⟩
  let tB : LaurentC := ⟨tFunc, Subring.subset_closure (Or.inr (Or.inl rfl))⟩
  let tInvB : LaurentC := ⟨tInvFunc, Subring.subset_closure (Or.inr (Or.inr rfl))⟩
  let qtrB : LaurentC := ⟨Function.const ℝ (1 / 4 : ℂ),
    Subring.subset_closure (Or.inl ⟨1 / 4, rfl⟩)⟩
  have ht : tB * tInvB = 1 := by
    apply Subtype.ext; funext θ; apply Complex.ext <;>
      simp [tB, tInvB, tFunc, tInvFunc] <;> nlinarith [Real.cos_sq_add_sin_sq θ]
  have hi2 : iConst * iConst = -1 := by
    apply Subtype.ext; funext θ; apply Complex.ext <;> simp [iConst]
  have hqtr : qtrB + qtrB + qtrB + qtrB = 1 := by
    apply Subtype.ext; funext θ; apply Complex.ext
    · simp [qtrB]; ring
    · simp [qtrB]
  have hhalf : (halfA : LaurentC) = qtrB + qtrB := by
    apply Subtype.ext; funext θ; apply Complex.ext
    · simp [halfA, qtrB]; ring
    · simp [halfA, qtrB]
  have hx : (xGen : LaurentC) = (qtrB + qtrB) * (tB + tInvB) := by
    apply Subtype.ext; funext θ; apply Complex.ext
    · simp [xGen, qtrB, tB, tInvB, tFunc, tInvFunc, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
    · simp [xGen, qtrB, tB, tInvB, tFunc, tInvFunc, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hy : (yGen : LaurentC) = (qtrB + qtrB) * iConst * (tB - tInvB) := by
    apply Subtype.ext; funext θ; apply Complex.ext
    · simp [yGen, qtrB, iConst, tB, tInvB, tFunc, tInvFunc, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
    · simp [yGen, qtrB, iConst, tB, tInvB, tFunc, tInvFunc, -Complex.ofReal_cos, -Complex.ofReal_sin]
  let U : Matrix (Fin (2 + 0)) (Fin (1 + 0)) LaurentC :=
    !![tB + 1; iConst * (tB - 1)]
  let W : Matrix (Fin (1 + 0)) (Fin (2 + 0)) LaurentC :=
    !![qtrB * tInvB * (tB + 1), qtrB * tInvB * (iConst * (tB - 1))]
  refine ⟨U, W, ?_, ?_⟩
  · apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j
    · simp [U, W, blockDiagIdem, mobiusIdem, Matrix.mul_apply, hhalf, hx]
      linear_combination (qtrB * (tB + 2)) * ht - (qtrB * (tB + tInvB)) * hqtr
    · simp [U, W, blockDiagIdem, mobiusIdem, Matrix.mul_apply, hhalf, hy]
      linear_combination (qtrB * iConst * tB) * ht - (qtrB * iConst * (tB - tInvB)) * hqtr
    · simp [U, W, blockDiagIdem, mobiusIdem, Matrix.mul_apply, hhalf, hy]
      linear_combination (qtrB * iConst * tB) * ht - (qtrB * iConst * (tB - tInvB)) * hqtr
    · simp [U, W, blockDiagIdem, mobiusIdem, Matrix.mul_apply, hhalf, hx]
      linear_combination (qtrB * tInvB * (tB - 1) ^ 2) * hi2 - (qtrB * (tB - 2)) * ht +
        (qtrB * (tB + tInvB)) * hqtr
  · apply Matrix.ext; intro i j
    fin_cases i; fin_cases j
    simp [U, W, blockDiagIdem, trivialRank1Idem, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (qtrB * tInvB * (tB - 1) ^ 2) * hi2 + (qtrB + qtrB + qtrB + qtrB) * ht + hqtr

private lemma laurent_continuous_periodic {f : ℝ → ℂ} (hf : f ∈ laurentSubring) :
    Continuous f ∧ ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ := by
  refine Subring.closure_induction
    (p := fun g _ => Continuous g ∧ ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ)
    ?_ ?_ ?_ ?_ ?_ ?_ hf
  · rintro g (⟨c, rfl⟩ | rfl | rfl)
    · exact ⟨continuous_const, fun _ => rfl⟩
    · refine ⟨?_, fun θ => ?_⟩
      · have heq : tFunc = fun θ => (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
          funext θ; apply Complex.ext <;> simp [tFunc, -Complex.ofReal_cos, -Complex.ofReal_sin]
        rw [heq]
        exact (Complex.continuous_ofReal.comp Real.continuous_cos).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin))
      · apply Complex.ext <;>
          simp [tFunc, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · refine ⟨?_, fun θ => ?_⟩
      · have heq : tInvFunc = fun θ => (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
          funext θ; apply Complex.ext <;> simp [tInvFunc, -Complex.ofReal_cos, -Complex.ofReal_sin]
        rw [heq]
        exact (Complex.continuous_ofReal.comp Real.continuous_cos).add
          (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin))
      · apply Complex.ext <;>
          simp [tInvFunc, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · exact ⟨continuous_const, fun _ => rfl⟩
  · exact ⟨continuous_const, fun _ => rfl⟩
  · intro x y _ _ hx hy
    exact ⟨hx.1.add hy.1, fun θ => by simp [hx.2 θ, hy.2 θ]⟩
  · intro x _ hx
    exact ⟨hx.1.neg, fun θ => by simp [hx.2 θ]⟩
  · intro x y _ _ hx hy
    exact ⟨hx.1.mul hy.1, fun θ => by simp [hx.2 θ, hy.2 θ]⟩

private noncomputable def evalReal (θ : ℝ) : RealCircleRing →+* ℝ where
  toFun a := (a.1.1 θ).re
  map_one' := rfl
  map_mul' a b := by
    show (a.1.1 θ * b.1.1 θ).re = (a.1.1 θ).re * (b.1.1 θ).re
    rw [Complex.mul_re, a.2 θ, b.2 θ]
    ring
  map_zero' := rfl
  map_add' a b := Complex.add_re (a.1.1 θ) (b.1.1 θ)

private lemma evalReal_continuous (a : RealCircleRing) :
    Continuous (fun θ => evalReal θ a) :=
  Complex.continuous_re.comp (laurent_continuous_periodic a.1.2).1

private lemma evalReal_periodic (a : RealCircleRing) (θ : ℝ) :
    evalReal (θ + 2 * Real.pi) a = evalReal θ a :=
  congrArg Complex.re ((laurent_continuous_periodic a.1.2).2 θ)

private lemma blockDiagIdem_one_one {R : Type*} [CommRing R] (k : ℕ) :
    blockDiagIdem (1 : Matrix (Fin 1) (Fin 1) R) (1 : Matrix (Fin k) (Fin k) R) = 1 := by
  ext i j
  dsimp only [blockDiagIdem]
  by_cases hi : i.val < 1 <;> by_cases hj : j.val < 1
  · have hij : i = j := Fin.ext (by omega)
    subst hij
    simp [hi]
  · have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [hi, hj, Matrix.one_apply_ne hne]
  · have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp [hi, hj, Matrix.one_apply_ne hne]
  · simp only [hi, hj, ↓reduceDIte, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hsub : (⟨i.val - 1, by omega⟩ : Fin k) ≠ ⟨j.val - 1, by omega⟩ := by
        intro heq
        apply hij
        apply Fin.ext
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      simp [hij, hsub]

private lemma mobius_block_symm (k : ℕ) (θ : ℝ) :
    ((blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing)).map
      (evalReal θ)).transpose =
    (blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing)).map
      (evalReal θ) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.map_apply, blockDiagIdem]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
  · simp only [hi, hj, ↓reduceDIte]
    have hi' : (⟨i.val, hi⟩ : Fin 2) = 0 ∨ (⟨i.val, hi⟩ : Fin 2) = 1 := by
      rcases Fin.eq_zero_or_eq_succ (⟨i.val, hi⟩ : Fin 2) with h0 | ⟨m, hm⟩
      · exact Or.inl h0
      · exact Or.inr (by rw [hm, Subsingleton.elim m 0]; rfl)
    have hj' : (⟨j.val, hj⟩ : Fin 2) = 0 ∨ (⟨j.val, hj⟩ : Fin 2) = 1 := by
      rcases Fin.eq_zero_or_eq_succ (⟨j.val, hj⟩ : Fin 2) with h0 | ⟨m, hm⟩
      · exact Or.inl h0
      · exact Or.inr (by rw [hm, Subsingleton.elim m 0]; rfl)
    rcases hi' with h1 | h1 <;> rcases hj' with h2 | h2 <;>
      simp [mobiusIdem, h1, h2]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceDIte, Matrix.one_apply]
    by_cases h : (⟨j.val - 2, by omega⟩ : Fin k) = ⟨i.val - 2, by omega⟩
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun heq => h heq.symm)]

private lemma mobius_block_mulVec_kern (k : ℕ) (θ : ℝ) :
    let v : Fin (2 + k) → ℝ := fun i =>
      if i.val = 0 then -Real.sin (θ / 2) else if i.val = 1 then Real.cos (θ / 2) else 0
    ((blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing)).map
      (evalReal θ)).mulVec v = 0 := by
  intro v
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hsum :
      ∑ j : Fin (2 + k),
        ((blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing)).map
          (evalReal θ)) i j * v j =
      ((blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing)).map
          (evalReal θ)) i ⟨0, by omega⟩ * (-Real.sin (θ / 2)) +
      ((blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing)).map
          (evalReal θ)) i ⟨1, by omega⟩ * Real.cos (θ / 2) := by
    have hsplit : ∑ j : Fin (2 + k),
        ((blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing)).map
          (evalReal θ)) i j * v j =
        ∑ j ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 + k))),
          ((blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing)).map
            (evalReal θ)) i j * v j := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hj1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
      simp only [v, hj0, hj1, ↓reduceIte, mul_zero]
    rw [hsplit, Finset.sum_pair (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)]
    simp only [v, ↓reduceIte, one_ne_zero]
  rw [hsum]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hsq := Real.cos_sq_add_sin_sq (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    rw [hθ] at h2
    linarith
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 := Real.sin_two_mul (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    rw [hθ] at h2
    exact h2
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq]
    have h00 : evalReal θ (mobiusIdem 0 0) = (1 + Real.cos θ) / 2 := by
      simp only [mobiusIdem, Matrix.of_apply, Matrix.cons_val_zero, map_mul, map_add, map_one]
      have hx : evalReal θ xGen = Real.cos θ := rfl
      have hh : evalReal θ halfA = 1 / 2 := by show (1 / 2 : ℂ).re = 1 / 2; simp
      rw [hx, hh]; ring
    have h01 : evalReal θ (mobiusIdem 0 1) = Real.sin θ / 2 := by
      simp only [mobiusIdem, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
      have hy : evalReal θ yGen = Real.sin θ := rfl
      have hh : evalReal θ halfA = 1 / 2 := by show (1 / 2 : ℂ).re = 1 / 2; simp
      rw [hy, hh]; ring
    simp only [Matrix.map_apply, blockDiagIdem, Nat.zero_lt_two, Nat.one_lt_two, ↓reduceDIte]
    change evalReal θ (mobiusIdem 0 0) * -Real.sin (θ / 2) +
      evalReal θ (mobiusIdem 0 1) * Real.cos (θ / 2) = 0
    rw [h00, h01, hcos, hsin]
    linear_combination Real.sin (θ / 2) * Real.cos_sq_add_sin_sq (θ / 2)
  · by_cases hi1 : i.val = 1
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hi_eq]
      have h10 : evalReal θ (mobiusIdem 1 0) = Real.sin θ / 2 := by
        simp only [mobiusIdem, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul]
        have hy : evalReal θ yGen = Real.sin θ := rfl
        have hh : evalReal θ halfA = 1 / 2 := by show (1 / 2 : ℂ).re = 1 / 2; simp
        rw [hy, hh]; ring
      have h11 : evalReal θ (mobiusIdem 1 1) = (1 - Real.cos θ) / 2 := by
        simp only [mobiusIdem, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_mul, map_sub, map_one]
        have hx : evalReal θ xGen = Real.cos θ := rfl
        have hh : evalReal θ halfA = 1 / 2 := by show (1 / 2 : ℂ).re = 1 / 2; simp
        rw [hx, hh]; ring
      simp only [Matrix.map_apply, blockDiagIdem, Nat.zero_lt_two, Nat.one_lt_two, ↓reduceDIte]
      change evalReal θ (mobiusIdem 1 0) * -Real.sin (θ / 2) +
        evalReal θ (mobiusIdem 1 1) * Real.cos (θ / 2) = 0
      rw [h10, h11, hcos, hsin]
      ring
    · have hge2 : ¬ i.val < 2 := by omega
      simp [Matrix.map_apply, blockDiagIdem, hge2]

private lemma continuous_matrix_det {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, Continuous (fun θ => M θ i j)) :
    Continuous (fun θ => (M θ).det) := by
  have heq : (fun θ => (M θ).det) =
      fun θ => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M θ (σ i) i := by
    funext θ
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact continuous_finsetSum _ (fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ (fun i _ => hM (σ i) i)))

private lemma not_sameK0Class_mobius :
    ¬ SameK0Class mobiusIdem trivialRank1Idem := by
  rintro ⟨k, U, W, hUW, hWU⟩
  let E := blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing)
  let Uθ : ℝ → Matrix (Fin (2 + k)) (Fin (1 + k)) ℝ := fun θ => U.map (evalReal θ)
  let Wθ : ℝ → Matrix (Fin (1 + k)) (Fin (2 + k)) ℝ := fun θ => W.map (evalReal θ)
  let Eθ : ℝ → Matrix (Fin (2 + k)) (Fin (2 + k)) ℝ := fun θ => E.map (evalReal θ)
  have hUWθ : ∀ θ, Uθ θ * Wθ θ = Eθ θ := fun θ => by
    dsimp only [Uθ, Wθ, Eθ, E]
    rw [← Matrix.map_mul, hUW]
  have hWUθ : ∀ θ, Wθ θ * Uθ θ = 1 := fun θ => by
    dsimp only [Uθ, Wθ]
    rw [← Matrix.map_mul, hWU, trivialRank1Idem, blockDiagIdem_one_one, Matrix.map_one (evalReal θ) (map_zero _) (map_one _)]
  let v : ℝ → Fin (2 + k) → ℝ := fun θ i =>
    if i.val = 0 then -Real.sin (θ / 2) else if i.val = 1 then Real.cos (θ / 2) else 0
  have hEv : ∀ θ, (Eθ θ).mulVec (v θ) = 0 := fun θ => mobius_block_mulVec_kern k θ
  have hWv : ∀ θ, (Wθ θ).mulVec (v θ) = 0 := fun θ => by
    calc (Wθ θ).mulVec (v θ)
        = ((1 : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ) * Wθ θ).mulVec (v θ) := by rw [Matrix.one_mul]
      _ = ((Wθ θ * Uθ θ) * Wθ θ).mulVec (v θ) := by rw [hWUθ θ]
      _ = (Wθ θ * (Uθ θ * Wθ θ)).mulVec (v θ) := by rw [Matrix.mul_assoc]
      _ = (Wθ θ).mulVec ((Eθ θ).mulVec (v θ)) := by rw [hUWθ θ, Matrix.mulVec_mulVec]
      _ = (Wθ θ).mulVec 0 := by rw [hEv θ]
      _ = 0 := Matrix.mulVec_zero _
  have hvU : ∀ θ, (Uθ θ).transpose.mulVec (v θ) = 0 := fun θ => by
    have hvE : (Eθ θ).transpose.mulVec (v θ) = 0 := by
      rw [mobius_block_symm k θ, hEv θ]
    calc (Uθ θ).transpose.mulVec (v θ)
        = (Uθ θ * (1 : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ)).transpose.mulVec (v θ) := by rw [Matrix.mul_one]
      _ = (Uθ θ * (Wθ θ * Uθ θ)).transpose.mulVec (v θ) := by rw [hWUθ θ]
      _ = ((Eθ θ) * Uθ θ).transpose.mulVec (v θ) := by rw [← Matrix.mul_assoc, hUWθ θ]
      _ = ((Uθ θ).transpose * (Eθ θ).transpose).mulVec (v θ) := by rw [Matrix.transpose_mul]
      _ = (Uθ θ).transpose.mulVec ((Eθ θ).transpose.mulVec (v θ)) := by rw [Matrix.mulVec_mulVec]
      _ = (Uθ θ).transpose.mulVec 0 := by rw [hvE]
      _ = 0 := Matrix.mulVec_zero _
  have hvv : ∀ θ, dotProduct (v θ) (v θ) = 1 := fun θ => by
    unfold dotProduct
    have hsplit : ∑ r : Fin (2 + k), v θ r * v θ r =
        ∑ r ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 + k))), v θ r * v θ r := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hr0 : r.val ≠ 0 := fun h => hr.1 (Fin.ext h)
      have hr1 : r.val ≠ 1 := fun h => hr.2 (Fin.ext h)
      simp only [v, hr0, hr1, ↓reduceIte, mul_zero]
    rw [hsplit, Finset.sum_pair (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)]
    simp only [v, ↓reduceIte, one_ne_zero, neg_mul, mul_neg, neg_neg]
    nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]
  let M : ℝ → Matrix (Fin (2 + k)) (Fin (2 + k)) ℝ := fun θ i j =>
    if hj : j.val < 1 + k then Uθ θ i ⟨j.val, hj⟩ else v θ i
  let N : ℝ → Matrix (Fin (2 + k)) (Fin (2 + k)) ℝ := fun θ i j =>
    if hi : i.val < 1 + k then Wθ θ ⟨i.val, hi⟩ j else v θ j
  have hNM : ∀ θ, N θ * M θ = 1 := fun θ => by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i.val < 1 + k <;> by_cases hj : j.val < 1 + k
    · have hsum : ∑ r : Fin (2 + k), N θ i r * M θ r j =
          (Wθ θ * Uθ θ) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp [N, M, hi, hj]
      rw [hsum, hWUθ θ, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin (1 + k)) ≠ ⟨j.val, hj⟩ := fun h => by
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact hij (Fin.ext hv)
        simp [hij, hne]
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      have hsum : ∑ r : Fin (2 + k), N θ i r * M θ r j =
          (Wθ θ).mulVec (v θ) ⟨i.val, hi⟩ := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp [N, M, hi, hj]
      rw [hsum, hWv θ, Pi.zero_apply, if_neg hne]
    · have hne : i ≠ j := fun h => hi (h ▸ hj)
      have hsum : ∑ r : Fin (2 + k), N θ i r * M θ r j =
          (Uθ θ).transpose.mulVec (v θ) ⟨j.val, hj⟩ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp [N, M, hi, hj, mul_comm]
      rw [hsum, hvU θ, Pi.zero_apply, if_neg hne]
    · have hij : i = j := Fin.ext (by omega)
      have hsum : ∑ r : Fin (2 + k), N θ i r * M θ r j = dotProduct (v θ) (v θ) := by
        unfold dotProduct
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp [N, M, hi, hj]
      rw [hsum, hvv θ, if_pos hij]
  have hdet_ne : ∀ θ, (M θ).det ≠ 0 := fun θ h0 => by
    have h1 : (N θ * M θ).det = 1 := by rw [hNM θ, Matrix.det_one]
    rw [Matrix.det_mul, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hM_2pi : M (2 * Real.pi) =
      M 0 * Matrix.diagonal (fun j : Fin (2 + k) => if j.val < 1 + k then (1 : ℝ) else -1) := by
    ext i j
    rw [Matrix.mul_diagonal]
    dsimp only [M]
    by_cases hj : j.val < 1 + k
    · simp only [hj, ↓reduceDIte, ↓reduceIte, mul_one, Uθ, Matrix.map_apply]
      have h0 : 2 * Real.pi = 0 + 2 * Real.pi := by ring
      rw [h0, evalReal_periodic]
    · simp only [hj, ↓reduceDIte, ↓reduceIte, mul_neg, mul_one, v]
      have hpi : 2 * Real.pi / 2 = Real.pi := by ring
      rw [hpi]
      split_ifs <;> simp [Real.sin_pi, Real.cos_pi]
  have hdet_2pi : (M (2 * Real.pi)).det = -(M 0).det := by
    rw [hM_2pi, Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ j : Fin (2 + k), if j.val < 1 + k then (1 : ℝ) else -1) = -1 := by
      have hlast : (⟨1 + k, by omega⟩ : Fin (2 + k)) ∈ (Finset.univ : Finset (Fin (2 + k))) :=
        Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ hlast]
      have h1 : (if (⟨1 + k, by omega⟩ : Fin (2 + k)).val < 1 + k then (1 : ℝ) else -1) = -1 := by
        simp
      have h2 : (∏ j ∈ (Finset.univ : Finset (Fin (2 + k))).erase ⟨1 + k, by omega⟩,
          if j.val < 1 + k then (1 : ℝ) else -1) = 1 := by
        refine Finset.prod_eq_one (fun j hj => ?_)
        have hne : j ≠ (⟨1 + k, by omega⟩ : Fin (2 + k)) := (Finset.mem_erase.mp hj).1
        have hlt : j.val < 1 + k := by
          have := j.isLt
          have hval : j.val ≠ 1 + k := fun h => hne (Fin.ext h)
          omega
        simp [hlt]
      rw [h1, h2, mul_one]
    rw [hprod]
    ring
  have hcont : Continuous (fun θ => (M θ).det) := by
    apply continuous_matrix_det M
    intro i j
    dsimp only [M]
    by_cases hj : j.val < 1 + k
    · simp only [hj, ↓reduceDIte, Uθ, Matrix.map_apply]
      exact evalReal_continuous (U i ⟨j.val, hj⟩)
    · simp only [hj, ↓reduceDIte, v]
      split_ifs
      · exact (Real.continuous_sin.comp (continuous_id.div_const 2)).neg
      · exact Real.continuous_cos.comp (continuous_id.div_const 2)
      · exact continuous_const
  have hpi_nn : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  rcases lt_or_gt_of_ne (hdet_ne 0) with hneg | hpos
  · have hmem : (0 : ℝ) ∈ Set.Icc ((M 0).det) ((M (2 * Real.pi)).det) := by
      rw [hdet_2pi]; exact ⟨hneg.le, by linarith⟩
    rcases intermediate_value_Icc hpi_nn hcont.continuousOn hmem with ⟨θ₀, _, hθ₀⟩
    exact hdet_ne θ₀ hθ₀
  · have hmem : (0 : ℝ) ∈ Set.Icc ((M (2 * Real.pi)).det) ((M 0).det) := by
      rw [hdet_2pi]; exact ⟨by linarith, hpos.le⟩
    rcases intermediate_value_Icc' hpi_nn hcont.continuousOn hmem with ⟨θ₀, _, hθ₀⟩
    exact hdet_ne θ₀ hθ₀

theorem OMA.solution : type_of% @OMA.S_mo_506951.main :=
  ⟨laurent_galois_decomp, mobiusIdem_idem, mobiusIdem_trivial_over_laurent,
    not_sameK0Class_mobius⟩
