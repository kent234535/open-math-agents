import OMAStatements.S_mo_395672
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OMA.P_mo_395672

private lemma det_one_sub_fin_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.det (1 - A) = 1 - Matrix.trace A + Matrix.det A := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private lemma det_one_sub_conj {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (h : Matrix.GeneralLinearGroup (Fin 2) R) :
    Matrix.det (1 - h.val * A * h⁻¹.val) = Matrix.det (1 - A) := by
  have hmul : h.val * h⁻¹.val = 1 := by simp
  have h1 : (1 : Matrix (Fin 2) (Fin 2) R) - h.val * A * h⁻¹.val =
      h.val * (1 - A) * h⁻¹.val := by
    simp [mul_sub, sub_mul]
  rw [h1, Matrix.det_mul, Matrix.det_mul]
  have hdet : Matrix.det h.val * Matrix.det h⁻¹.val = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  calc
    Matrix.det h.val * Matrix.det (1 - A) * Matrix.det h⁻¹.val
        = (Matrix.det h.val * Matrix.det h⁻¹.val) * Matrix.det (1 - A) := by ring
    _ = Matrix.det (1 - A) := by rw [hdet, one_mul]

private lemma exists_ne_zero_mulVec_eq_self {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hdet : Matrix.det (1 - A) = 0) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ A.mulVec v = v := by
  set B : Matrix (Fin 2) (Fin 2) K := 1 - A
  have hBdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdet
  have hB : ∃ v : Fin 2 → K, v ≠ 0 ∧ B.mulVec v = 0 := by
    by_cases h00 : B 0 0 = 0
    · by_cases h10 : B 1 0 = 0
      · refine ⟨![1, 0], ?_, ?_⟩
        · intro hv
          have := congrFun hv 0
          simp at this
        · ext i
          fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h10]
      · refine ⟨![-B 1 1, B 1 0], ?_, ?_⟩
        · intro hv
          have := congrFun hv 1
          simp [h10] at this
        · ext i
          fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            linear_combination -hBdet
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            ring
    · refine ⟨![-B 0 1, B 0 0], ?_, ?_⟩
      · intro hv
        have := congrFun hv 1
        simp [h00] at this
      · ext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          linear_combination hBdet
  rcases hB with ⟨v, hv0, hBv⟩
  refine ⟨v, hv0, ?_⟩
  have hsub : v - A.mulVec v = 0 := by
    simpa [B, Matrix.sub_mulVec, Matrix.one_mulVec] using hBv
  exact (sub_eq_zero.mp hsub).symm

private lemma sq_sub_one_eq_zero {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (hdet : Matrix.det A = 1) (htr : Matrix.trace A = 2) :
    (A - 1) * (A - 1) = 0 := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have ht : A 0 0 + A 1 1 = 2 := by
    simpa [Matrix.trace_fin_two] using htr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination A 0 0 * ht - hd
  · linear_combination A 0 1 * ht
  · linear_combination A 1 0 * ht
  · linear_combination A 1 1 * ht - hd

private lemma unipotent_normal_case {K : Type*} [Field K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K))
    (heig : ∀ g ∈ G, Matrix.det (1 - g.val) = 0)
    (n₀ : Matrix.GeneralLinearGroup (Fin 2) K)
    (hn₀G : n₀ ∈ G) (hn₀det : Matrix.det n₀.val = 1) (hn₀ne : n₀ ≠ 1) :
    ∃ u : Fin 2 → K, u ≠ 0 ∧ ∀ g ∈ G, ∃ c : K, g.val.mulVec u = c • u := by
  have htr_of_det_one : ∀ n ∈ G, Matrix.det n.val = 1 → Matrix.trace n.val = 2 := by
    intro n hnG hndet
    have h0 := heig n hnG
    rw [det_one_sub_fin_two, hndet] at h0
    linear_combination -h0
  have hn₀tr : Matrix.trace n₀.val = 2 := htr_of_det_one n₀ hn₀G hn₀det
  have hn₀sq : (n₀.val - 1) * (n₀.val - 1) = 0 := sq_sub_one_eq_zero n₀.val hn₀det hn₀tr
  have hBne : n₀.val - 1 ≠ 0 := by
    intro h
    apply hn₀ne
    ext i j
    have hij := congrFun (congrFun h i) j
    exact sub_eq_zero.mp hij
  have hex_w : ∃ w : Fin 2 → K, (n₀.val - 1).mulVec w ≠ 0 := by
    by_cases h0 : (n₀.val - 1).mulVec ![1, 0] ≠ 0
    · exact ⟨![1, 0], h0⟩
    · by_cases h1 : (n₀.val - 1).mulVec ![0, 1] ≠ 0
      · exact ⟨![0, 1], h1⟩
      · exfalso
        push Not at h0 h1
        apply hBne
        ext i j
        fin_cases j
        · have hi := congrFun h0 i
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
        · have hi := congrFun h1 i
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
  rcases hex_w with ⟨w, hu_ne⟩
  set u : Fin 2 → K := (n₀.val - 1).mulVec w
  have hBu : (n₀.val - 1).mulVec u = 0 := by
    simp only [u, Matrix.mulVec_mulVec, hn₀sq, Matrix.zero_mulVec]
  have hn₀u : n₀.val.mulVec u = u := by
    have hsub : n₀.val.mulVec u - u = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hBu
    exact sub_eq_zero.mp hsub
  have hn₀w : n₀.val.mulVec w = u + w := by
    have hsub : n₀.val.mulVec w - w = u := by
      have h := Matrix.sub_mulVec n₀.val (1 : Matrix (Fin 2) (Fin 2) K) w
      rw [Matrix.one_mulVec] at h
      exact h.symm
    exact eq_add_of_sub_eq hsub
  let P : Matrix (Fin 2) (Fin 2) K := !![u 0, w 0; u 1, w 1]
  have hPdet : Matrix.det P ≠ 0 := by
    intro hdet0
    have hdet' : u 0 * w 1 - w 0 * u 1 = 0 := by
      simpa [P, Matrix.det_fin_two] using hdet0
    have hw_mul : ∃ c : K, w = c • u := by
      by_cases hu0 : u 0 = 0
      · have hu1 : u 1 ≠ 0 := by
          intro hu1
          apply hu_ne
          ext i
          fin_cases i <;> simp [hu0, hu1]
        have hw0 : w 0 = 0 := by
          have : -(w 0 * u 1) = 0 := by simpa [hu0] using hdet'
          exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_right hu1
        refine ⟨w 1 / u 1, ?_⟩
        ext i
        fin_cases i
        · simp [hu0, hw0]
        · simp [div_mul_cancel₀ _ hu1]
      · refine ⟨w 0 / u 0, ?_⟩
        ext i
        fin_cases i
        · simp [div_mul_cancel₀ _ hu0]
        · simp only [Pi.smul_apply, smul_eq_mul]
          apply mul_left_cancel₀ hu0
          change u 0 * w 1 = u 0 * (w 0 / u 0 * u 1)
          have h1 : u 0 * (w 0 / u 0 * u 1) = w 0 * u 1 := by
            rw [← mul_assoc, mul_div_cancel₀ _ hu0]
          rw [h1]
          exact sub_eq_zero.mp hdet'
    rcases hw_mul with ⟨c, hw_eq⟩
    apply hu_ne
    change (n₀.val - 1).mulVec w = 0
    rw [hw_eq, Matrix.mulVec_smul, hBu, smul_zero]
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPunit
  let J : Matrix (Fin 2) (Fin 2) K := !![1, 1; 0, 1]
  have hn₀P : n₀.val * P = P * J := by
    ext i j
    fin_cases i <;> fin_cases j
    · have hi := congrFun hn₀u 0
      simpa [P, J, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
    · have hi := congrFun hn₀w 0
      simpa [P, J, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
    · have hi := congrFun hn₀u 1
      simpa [P, J, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
    · have hi := congrFun hn₀w 1
      simpa [P, J, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
  have hconj_n₀ : P⁻¹ * n₀.val * P = J := by
    rw [Matrix.mul_assoc, hn₀P, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
  have hfix : ∀ n ∈ G, Matrix.det n.val = 1 → n.val.mulVec u = u := by
    intro n hnG hndet
    let M : Matrix (Fin 2) (Fin 2) K := P⁻¹ * n.val * P
    have htrM : Matrix.trace M = 2 := by
      calc
        Matrix.trace M = Matrix.trace (P * (P⁻¹ * n.val)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (n.val) := by rw [← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
        _ = 2 := htr_of_det_one n hnG hndet
    have hn₀nG : n₀ * n ∈ G := G.mul_mem hn₀G hnG
    have hn₀ndet : Matrix.det (n₀ * n).val = 1 := by
      simp [Matrix.det_mul, hn₀det, hndet]
    have htrJM : Matrix.trace (J * M) = 2 := by
      have hJM : J * M = P⁻¹ * (n₀ * n).val * P := by
        have hstep : (P⁻¹ * n₀.val * P) * (P⁻¹ * n.val * P) = P⁻¹ * (n₀.val * n.val) * P := by
          calc
            (P⁻¹ * n₀.val * P) * (P⁻¹ * n.val * P)
                = P⁻¹ * n₀.val * (P * P⁻¹) * n.val * P := by simp only [Matrix.mul_assoc]
            _ = P⁻¹ * n₀.val * 1 * n.val * P := by rw [hPPinv]
            _ = P⁻¹ * (n₀.val * n.val) * P := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [← hconj_n₀]
        exact hstep
      rw [hJM]
      calc
        Matrix.trace (P⁻¹ * (n₀ * n).val * P) = Matrix.trace (P * (P⁻¹ * (n₀ * n).val)) :=
          Matrix.trace_mul_comm _ _
        _ = Matrix.trace (n₀ * n).val := by rw [← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
        _ = 2 := htr_of_det_one (n₀ * n) hn₀nG hn₀ndet
    have htrM' : M 0 0 + M 1 1 = 2 := by simpa [Matrix.trace_fin_two] using htrM
    have htrJM' : M 0 0 + M 1 0 + M 1 1 = 2 := by
      rw [Matrix.trace_fin_two] at htrJM
      simpa [J, Matrix.mul_apply, Fin.sum_univ_two] using htrJM
    have hM10 : M 1 0 = 0 := by linear_combination htrJM' - htrM'
    have hdetM : Matrix.det M = 1 := by
      have hdetPinv : Matrix.det P⁻¹ * Matrix.det P = 1 := by
        rw [← Matrix.det_mul, hPinvP, Matrix.det_one]
      calc
        Matrix.det M = Matrix.det P⁻¹ * Matrix.det n.val * Matrix.det P := by
          simp [M, Matrix.det_mul]
        _ = (Matrix.det P⁻¹ * Matrix.det P) * Matrix.det n.val := by ring
        _ = 1 := by rw [hdetPinv, hndet, one_mul]
    have hdetM' : M 0 0 * M 1 1 = 1 := by
      have h0 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdetM
      simpa [hM10] using h0
    have hM00_sq : (M 0 0 - 1) * (M 0 0 - 1) = 0 := by
      linear_combination M 0 0 * htrM' - hdetM'
    have hM00 : M 0 0 = 1 := sub_eq_zero.mp (mul_self_eq_zero.mp hM00_sq)
    have hMe0 : M.mulVec ![1, 0] = ![1, 0] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, hM10]
    have hPe0 : P.mulVec ![1, 0] = u := by
      ext i
      fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hPM : P * M = n.val * P := by
      simp [M, ← Matrix.mul_assoc, hPPinv]
    calc
      n.val.mulVec u = (n.val * P).mulVec ![1, 0] := by rw [← hPe0, Matrix.mulVec_mulVec]
      _ = (P * M).mulVec ![1, 0] := by rw [hPM]
      _ = P.mulVec (M.mulVec ![1, 0]) := by rw [Matrix.mulVec_mulVec]
      _ = u := by rw [hMe0, hPe0]
  refine ⟨u, hu_ne, ?_⟩
  intro g hgG
  let n : Matrix.GeneralLinearGroup (Fin 2) K := g⁻¹ * n₀ * g
  have hnG : n ∈ G := G.mul_mem (G.mul_mem (G.inv_mem hgG) hn₀G) hgG
  have hndet : Matrix.det n.val = 1 := by
    have hgg : Matrix.det g⁻¹.val * Matrix.det g.val = 1 := by
      have hmul : g⁻¹.val * g.val = 1 := by simp
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    change Matrix.det (g⁻¹.val * n₀.val * g.val) = 1
    rw [Matrix.det_mul, Matrix.det_mul]
    calc
      Matrix.det g⁻¹.val * Matrix.det n₀.val * Matrix.det g.val
          = (Matrix.det g⁻¹.val * Matrix.det g.val) * Matrix.det n₀.val := by ring
      _ = 1 := by rw [hgg, hn₀det, one_mul]
  have hnu : n.val.mulVec u = u := hfix n hnG hndet
  have hn₀gu : n₀.val.mulVec (g.val.mulVec u) = g.val.mulVec u := by
    have h1 : g.val.mulVec (n.val.mulVec u) = g.val.mulVec u := congrArg g.val.mulVec hnu
    have hgn : g.val * n.val = n₀.val * g.val := by
      change g.val * (g⁻¹.val * n₀.val * g.val) = n₀.val * g.val
      have hmul : g.val * g⁻¹.val = 1 := by simp
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
    simpa [Matrix.mulVec_mulVec, hgn] using h1
  have hBgu : (n₀.val - 1).mulVec (g.val.mulVec u) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hn₀gu, sub_self]
  set y : Fin 2 → K := P⁻¹.mulVec (g.val.mulVec u)
  have hPy : P.mulVec y = g.val.mulVec u := by
    rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
  have hPy_eq : P.mulVec y = y 0 • u + y 1 • w := by
    ext i
    fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hy1u : y 1 • u = 0 := by
    have h0 : (n₀.val - 1).mulVec (y 0 • u + y 1 • w) = 0 := by
      rw [← hPy_eq, hPy, hBgu]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBu, smul_zero, zero_add] at h0
    exact h0
  have hy1 : y 1 = 0 := (smul_eq_zero.mp hy1u).resolve_right hu_ne
  refine ⟨y 0, ?_⟩
  rw [← hPy, hPy_eq, hy1, zero_smul, add_zero]

private lemma zpow_mulVec_eq_self {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin 2) K) (v : Fin 2 → K)
    (hv : g.val.mulVec v = v) :
    ∀ k : ℤ, (g ^ k).val.mulVec v = v := by
  have hnat : ∀ m : ℕ, (g ^ m).val.mulVec v = v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      change (g.val * (g ^ m).val).mulVec v = v
      rw [← Matrix.mulVec_mulVec, ih, hv]
  have hinv : g⁻¹.val.mulVec v = v := by
    have hmul : g⁻¹.val * g.val = 1 := by simp
    calc
      g⁻¹.val.mulVec v = g⁻¹.val.mulVec (g.val.mulVec v) := by rw [hv]
      _ = (g⁻¹.val * g.val).mulVec v := by rw [Matrix.mulVec_mulVec]
      _ = v := by rw [hmul, Matrix.one_mulVec]
  intro k
  cases k with
  | ofNat m => simpa using hnat m
  | negSucc m =>
    rw [zpow_negSucc]
    have hinv_nat : ∀ r : ℕ, ((g⁻¹) ^ r).val.mulVec v = v := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ']
        change (g⁻¹.val * ((g⁻¹) ^ r).val).mulVec v = v
        rw [← Matrix.mulVec_mulVec, ih, hinv]
    simpa [inv_pow] using hinv_nat (m + 1)

private lemma subgroup_gl2_reducible_of_det_one_sub_eq_zero
    (p : ℕ) [Fact p.Prime]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)))
    (heig : ∀ g ∈ G, Matrix.det (1 - g.val) = 0) :
    ∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ ∀ g ∈ G, ∃ c : ZMod p, g.val.mulVec u = c • u := by
  by_cases hN : ∃ n₀ ∈ G, Matrix.det n₀.val = 1 ∧ n₀ ≠ 1
  · rcases hN with ⟨n₀, hn₀G, hn₀det, hn₀ne⟩
    exact unipotent_normal_case G heig n₀ hn₀G hn₀det hn₀ne
  · push Not at hN
    let detHom : G →* (ZMod p)ˣ :=
      (Matrix.GeneralLinearGroup.det).comp G.subtype
    have hdet_inj : Function.Injective detHom := by
      rw [injective_iff_map_eq_one]
      intro g hg
      apply Subtype.ext
      apply hN g.1 g.2
      exact congrArg Units.val hg
    have : IsCyclic G := isCyclic_of_injective detHom hdet_inj
    obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := G)
    obtain ⟨v, hv0, hgv⟩ := exists_ne_zero_mulVec_eq_self g₀.1.val (heig g₀.1 g₀.2)
    refine ⟨v, hv0, ?_⟩
    intro g hgG
    obtain ⟨k, hk⟩ := hg₀ ⟨g, hgG⟩
    refine ⟨1, ?_⟩
    rw [one_smul]
    have hgk : (g₀.1 ^ k).val = g.val := by
      have h1 : (g₀ ^ k : G) = ⟨g, hgG⟩ := hk
      have h2 := congrArg Subtype.val h1
      simpa using congrArg Units.val h2
    rw [← hgk]
    exact zpow_mulVec_eq_self g₀.1 v hgv k

end OMA.P_mo_395672

theorem OMA.solution : type_of% @OMA.S_mo_395672.main := by
  intro p _ Γ _ ρ Frob a S hFrob_trace hFrob_det hChebotarev hdiv
  have heig_all : ∀ γ : Γ, Matrix.det (1 - (ρ γ).val) = 0 := by
    intro γ
    let N : ℕ := S.sup id + 1
    obtain ⟨ℓ, hℓN, hℓprime, h, hconj⟩ := hChebotarev γ N
    have hℓS : ℓ ∉ S := by
      intro hmem
      have hle : ℓ ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
    have htr := hFrob_trace ℓ hℓprime hℓS
    have hdet := hFrob_det ℓ hℓprime hℓS
    have hdv := hdiv ℓ hℓprime hℓS
    have hcast : ((ℓ : ℤ) + 1 - a ℓ : ZMod p) = 0 := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((ℓ : ℤ) + 1 - a ℓ) p).mpr hdv
    have hFrob_eig : Matrix.det (1 - (ρ (Frob ℓ)).val) = 0 := by
      rw [OMA.P_mo_395672.det_one_sub_fin_two, htr, hdet]
      have hcast' : (ℓ : ZMod p) + 1 - (a ℓ : ZMod p) = 0 := by
        simpa using hcast
      linear_combination hcast'
    have hval : (ρ (Frob ℓ)).val = h.val * (ρ γ).val * h⁻¹.val :=
      congrArg Units.val hconj
    rw [hval, OMA.P_mo_395672.det_one_sub_conj] at hFrob_eig
    exact hFrob_eig
  refine ⟨heig_all, ?_⟩
  have heig_range : ∀ g ∈ ρ.range, Matrix.det (1 - g.val) = 0 := by
    rintro g ⟨γ, rfl⟩
    exact heig_all γ
  obtain ⟨u, hu_ne, hinv⟩ :=
    OMA.P_mo_395672.subgroup_gl2_reducible_of_det_one_sub_eq_zero p ρ.range heig_range
  refine ⟨Submodule.span (ZMod p) {u}, finrank_span_singleton hu_ne, ?_⟩
  intro γ v hv
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨c, hc⟩ := hinv (ρ γ) ⟨γ, rfl⟩
  rw [Matrix.mulVec_smul, hc, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
