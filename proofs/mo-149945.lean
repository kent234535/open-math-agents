import OMAStatements.S_mo_149945

open Polynomial

/-!
Proof of `OMA.S_mo_149945.main`:
Let `q = Nat.card (IsLocalRing.ResidueField R) ≥ 2` and `f = C π * X + X ^ q`.
1. `f - C π * X = X ^ q = X ^ 2 * X ^ (q - 2)`.
2. Since `π ∈ maximalIdeal R`, `residue R π = 0`, so `f.map (residue R) = X ^ q`.
3. By induction on `n`, `iterate f n` is monic of degree `q ^ n` and reduces to `X ^ (q ^ n)`.
4. Writing `iterate f (n + 1) = iterate f n * g` with `g = C π + (iterate f n) ^ (q - 1)`,
   `g` is monic of degree `q ^ n * (q - 1) > 0`, reduces to `X ^ (q ^ n * (q - 1))` modulo the
   maximal ideal, and has constant term `π ∉ (maximalIdeal R) ^ 2`. Hence `g` is Eisenstein at
   `maximalIdeal R` and therefore irreducible by `Polynomial.IsEisensteinAt.irreducible`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_149945.main := by
  intro R _ _ _ _ π hπ hπ2
  dsimp only
  set q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  set f : R[X] := C π * X + X ^ q
  have hq2 : 2 ≤ q := by
    haveI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    change 1 < Nat.card (IsLocalRing.ResidueField R)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hdeg_lt : (C π * X).natDegree < (X ^ q : R[X]).natDegree := by
    rw [natDegree_X_pow]
    calc (C π * X).natDegree
        ≤ (C π).natDegree + X.natDegree := natDegree_mul_le
      _ = 1 := by simp
      _ < q := hq2
  have hf_monic : f.Monic := by
    dsimp only [f]
    exact (monic_X_pow q).add_of_right (degree_lt_degree hdeg_lt)
  have hf_deg : f.natDegree = q := by
    dsimp only [f]
    rw [natDegree_add_eq_right_of_natDegree_lt hdeg_lt, natDegree_X_pow]
  have hresπ : IsLocalRing.residue R π = 0 :=
    (IsLocalRing.residue_eq_zero_iff π).mpr hπ
  have hpart1 : (X ^ 2 : R[X]) ∣ f - C π * X := by
    refine ⟨X ^ (q - 2), ?_⟩
    dsimp only [f]
    rw [add_sub_cancel_left, ← pow_add, add_tsub_cancel_of_le hq2]
  have hpart2 : f.map (IsLocalRing.residue R) = X ^ q := by
    dsimp only [f]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, hresπ]
  have hpart3 : ∀ n : ℕ, (OMA.S_mo_149945.iterate f n).Monic ∧
      (OMA.S_mo_149945.iterate f n).natDegree = q ^ n ∧
      (OMA.S_mo_149945.iterate f n).map (IsLocalRing.residue R) = X ^ (q ^ n) := by
    intro n
    induction n with
    | zero =>
      simp [OMA.S_mo_149945.iterate, monic_X]
    | succ n ih =>
      rcases ih with ⟨hm, hd, hmap⟩
      have hd_ne : (OMA.S_mo_149945.iterate f n).natDegree ≠ 0 := by
        rw [hd]
        positivity
      refine ⟨?_, ?_, ?_⟩
      · exact hf_monic.comp hm hd_ne
      · change (f.comp (OMA.S_mo_149945.iterate f n)).natDegree = q ^ (n + 1)
        rw [natDegree_comp, hf_deg, hd, pow_succ']
      · change (f.comp (OMA.S_mo_149945.iterate f n)).map (IsLocalRing.residue R) =
          X ^ (q ^ (n + 1))
        rw [Polynomial.map_comp, hpart2, hmap, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul, pow_succ]
  have heval0 : ∀ n : ℕ, (OMA.S_mo_149945.iterate f n).eval 0 = 0 := by
    intro n
    induction n with
    | zero => simp [OMA.S_mo_149945.iterate]
    | succ n ih =>
      change (f.comp (OMA.S_mo_149945.iterate f n)).eval 0 = 0
      rw [eval_comp, ih]
      have hq0 : q ≠ 0 := by omega
      simp [f, zero_pow hq0]
  refine ⟨hpart1, hpart2, hpart3, fun n => ?_⟩
  rcases hpart3 n with ⟨hm, hd, hmap⟩
  set h : R[X] := OMA.S_mo_149945.iterate f n
  let g : R[X] := C π + h ^ (q - 1)
  have hfac : OMA.S_mo_149945.iterate f (n + 1) = h * g := by
    change f.comp h = h * g
    dsimp only [f, g]
    rw [add_comp, mul_comp, C_comp, X_comp, pow_comp, X_comp]
    have hpow : h ^ q = h * h ^ (q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
    rw [hpow]
    ring
  have hpow_monic : (h ^ (q - 1)).Monic := hm.pow (q - 1)
  have hpow_deg : (h ^ (q - 1)).natDegree = q ^ n * (q - 1) := by
    rw [hm.natDegree_pow, hd, mul_comm]
  have hg_pos : 0 < q ^ n * (q - 1) := Nat.mul_pos (by positivity) (by omega)
  have hc_lt : (C π).natDegree < (h ^ (q - 1)).natDegree := by
    rw [natDegree_C, hpow_deg]
    exact hg_pos
  have hg_monic : g.Monic := hpow_monic.add_of_right (degree_lt_degree hc_lt)
  have hg_deg : g.natDegree = q ^ n * (q - 1) := by
    dsimp only [g]
    rw [natDegree_add_eq_right_of_natDegree_lt hc_lt, hpow_deg]
  have hg_eis : g.IsEisensteinAt (IsLocalRing.maximalIdeal R) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hg_monic.leadingCoeff]
      intro h1
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    · intro k hk
      rw [← IsLocalRing.residue_eq_zero_iff, ← coeff_map]
      have hg_map : g.map (IsLocalRing.residue R) = X ^ (q ^ n * (q - 1)) := by
        dsimp only [g]
        rw [Polynomial.map_add, Polynomial.map_C, hresπ, C_0, zero_add,
          Polynomial.map_pow, hmap, ← pow_mul]
      rw [hg_map, coeff_X_pow, if_neg (by omega)]
    · have hg0 : g.coeff 0 = π := by
        rw [coeff_zero_eq_eval_zero]
        dsimp only [g]
        rw [eval_add, eval_C, eval_pow, heval0 n, zero_pow (by omega : q - 1 ≠ 0), add_zero]
      rw [hg0]
      exact hπ2
  have hg_irr : Irreducible g :=
    hg_eis.irreducible (IsLocalRing.maximalIdeal.isMaximal R).isPrime
      hg_monic.isPrimitive (by rw [hg_deg]; exact hg_pos)
  exact ⟨g, hfac, hg_monic, hg_deg, hg_eis, hg_irr⟩
