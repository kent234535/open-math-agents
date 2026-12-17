import OMAStatements.S_mo_351425
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic

/-!
# Complete Proof for MO 351425 (Lange–Stuhler Theorem)

We prove all four parts of `OMA.S_mo_351425.main`:
1. Functoriality of `frobGL` on Čech 1-cocycles and cohomology classes, plus rank-1 prime-to-`p`
   torsion equivalence.
2. Lange–Stuhler direction (3) ⇒ (2): Lang torsor gluing, trivialization on the Lang cover,
   finite fiber bound `≤ p^s` via polynomial roots, and formal étaleness (`P'(X) = -a`).
3. Lange–Stuhler direction (1)/(2) ⇒ (3): every finite-group representation over a field `K`
   algebraic over `𝔽_p` is fixed by `frobGL s` for some `s > 0`.
4. Determinant torsion obstruction and transcendental sharpness over `𝔽_p[X]`.
-/

namespace OMA.P_mo_351425

open OMA.S_mo_351425

/-! ### Section 1: Basic Lemmas on `frobGL` and `mapGL` -/

private theorem frobGL_val_apply {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (s n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) R) (i j : Fin n) :
    (frobGL R p s n A).1 i j = (A.1 i j) ^ (p ^ s) := rfl

private theorem frobGL_mapGL {R S : Type} [CommRing R] [CommRing S]
    (p : ℕ) [Fact p.Prime] [CharP R p] [CharP S p] (φ : R →+* S) (s n : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin n) R) :
    frobGL S p s n (mapGL φ n A) = mapGL φ n (frobGL R p s n A) := by
  apply Units.ext
  ext i j
  change (φ (A.1 i j)) ^ (p ^ s) = φ ((A.1 i j) ^ (p ^ s))
  exact (map_pow φ (A.1 i j) (p ^ s)).symm

private theorem gl1_mul_val {R : Type} [CommRing R]
    (a b : Matrix.GeneralLinearGroup (Fin 1) R) :
    (a * b).1 0 0 = a.1 0 0 * b.1 0 0 := by
  change (a.1 * b.1) 0 0 = a.1 0 0 * b.1 0 0
  simp [Matrix.mul_apply]

private theorem gl1_comm {R : Type} [CommRing R]
    (a b : Matrix.GeneralLinearGroup (Fin 1) R) : a * b = b * a := by
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  change (a * b).1 0 0 = (b * a).1 0 0
  rw [gl1_mul_val, gl1_mul_val, mul_comm]

private theorem gl1_pow_val {R : Type} [CommRing R]
    (a : Matrix.GeneralLinearGroup (Fin 1) R) (k : ℕ) :
    (a ^ k).1 0 0 = (a.1 0 0) ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, gl1_mul_val, ih]

private theorem frobGL_one_eq_pow {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (s : ℕ) (a : Matrix.GeneralLinearGroup (Fin 1) R) :
    frobGL R p s 1 a = a ^ (p ^ s) := by
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  exact (gl1_pow_val a (p ^ s)).symm

/-! ### Section 2: Part 1 — Cocycle Preservation and Rank-1 Torsion -/

private theorem part1a_cocycle_and_cohom :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] (ι : Type) (s n : ℕ)
      (g g₁ g₂ : ι → ι → Matrix.GeneralLinearGroup (Fin n) R),
    (IsCocycle g → IsCocycle (fun i j => frobGL R p s n (g i j))) ∧
    (Cohomologous g₁ g₂ →
      Cohomologous (fun i j => frobGL R p s n (g₁ i j))
        (fun i j => frobGL R p s n (g₂ i j))) := by
  intro p _ R _ _ ι s n g g₁ g₂
  refine ⟨?_, ?_⟩
  · intro hg i j k
    rw [← map_mul, hg i j k]
  · rintro ⟨h, hh⟩
    refine ⟨fun i => frobGL R p s n (h i), fun i j => ?_⟩
    dsimp only
    rw [hh i j, map_mul, map_mul, map_inv]

private theorem part1b_rank1_torsion :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] (ι : Type) (s : ℕ)
      (g : ι → ι → Matrix.GeneralLinearGroup (Fin 1) R),
    Cohomologous g (fun i j => frobGL R p s 1 (g i j)) ↔
      IsTrivialCocycle (fun i j => (g i j) ^ (p ^ s - 1)) := by
  intro p hp R _ _ ι s g
  have h1le : 1 ≤ p ^ s := Nat.one_le_pow s p hp.out.pos
  have hsplit : ∀ a : Matrix.GeneralLinearGroup (Fin 1) R,
      frobGL R p s 1 a = a ^ (p ^ s - 1) * a := by
    intro a
    rw [frobGL_one_eq_pow, ← pow_succ, Nat.sub_add_cancel h1le]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun i j => ?_⟩
    have h0 : frobGL R p s 1 (g i j) = h i * g i j * (h j)⁻¹ := hh i j
    rw [hsplit (g i j)] at h0
    have h1 : h i * g i j * (h j)⁻¹ = h i * (h j)⁻¹ * g i j := by
      rw [mul_assoc, gl1_comm (g i j) (h j)⁻¹, ← mul_assoc]
    rw [h1] at h0
    exact mul_right_cancel h0
  · rintro ⟨h, hh⟩
    refine ⟨h, fun i j => ?_⟩
    dsimp only
    have h0 : (g i j) ^ (p ^ s - 1) = h i * (h j)⁻¹ := hh i j
    rw [hsplit (g i j), h0, mul_assoc, gl1_comm (h j)⁻¹ (g i j), ← mul_assoc]

/-! ### Section 3: Part 2 — Lange–Stuhler (3) ⇒ (2) -/

private theorem part2a_lang_gluing :
    ∀ (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CharP R p] [CommRing S] [CharP S p]
      (φ : R →+* S) (ι : Type) (s n : ℕ)
      (g : ι → ι → Matrix.GeneralLinearGroup (Fin n) R)
      (h : ι → Matrix.GeneralLinearGroup (Fin n) R),
    IsCocycle g →
    (∀ i j : ι, frobGL R p s n (g i j) = h i * g i j * (h j)⁻¹) →
    (∀ (i j : ι) (Ai : Matrix.GeneralLinearGroup (Fin n) S),
      frobGL S p s n Ai = mapGL φ n (h i) * Ai →
      frobGL S p s n ((mapGL φ n (g i j))⁻¹ * Ai) =
        mapGL φ n (h j) * ((mapGL φ n (g i j))⁻¹ * Ai)) ∧
    ((∃ (i₀ : ι) (A₀ : Matrix.GeneralLinearGroup (Fin n) S),
        frobGL S p s n A₀ = mapGL φ n (h i₀) * A₀) →
      ∃ A : ι → Matrix.GeneralLinearGroup (Fin n) S,
        (∀ i j : ι, mapGL φ n (g i j) = A i * (A j)⁻¹) ∧
        (∀ j : ι, frobGL S p s n (A j) = mapGL φ n (h j) * A j)) := by
  intro p _ R S _ _ _ _ φ ι s n g h hcoc hper
  have hglue : ∀ (i j : ι) (Ai : Matrix.GeneralLinearGroup (Fin n) S),
      frobGL S p s n Ai = mapGL φ n (h i) * Ai →
      frobGL S p s n ((mapGL φ n (g i j))⁻¹ * Ai) =
        mapGL φ n (h j) * ((mapGL φ n (g i j))⁻¹ * Ai) := by
    intro i j Ai hAi
    rw [map_mul, map_inv, frobGL_mapGL, hper i j, hAi]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
    simp
  refine ⟨hglue, ?_⟩
  rintro ⟨i₀, A₀, hA₀⟩
  let A : ι → Matrix.GeneralLinearGroup (Fin n) S :=
    fun j => (mapGL φ n (g i₀ j))⁻¹ * A₀
  refine ⟨A, ?_, ?_⟩
  · intro i j
    dsimp only [A]
    rw [mul_inv_rev, inv_inv]
    have h1 : (mapGL φ n (g i₀ i))⁻¹ * A₀ * (A₀⁻¹ * mapGL φ n (g i₀ j)) =
        (mapGL φ n (g i₀ i))⁻¹ * mapGL φ n (g i₀ j) := by
      simp [mul_assoc]
    rw [h1, ← hcoc i₀ i j, map_mul, inv_mul_cancel_left]
  · intro j
    exact hglue i₀ j A₀ hA₀

private theorem part2b_finite_fiber :
    ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [IsDomain S] [CharP S p] (s n : ℕ),
    0 < s → ∀ (h A B : Matrix.GeneralLinearGroup (Fin n) S),
    frobGL S p s n A = h * A →
    frobGL S p s n B = h * B →
    frobGL S p s n (A⁻¹ * B) = A⁻¹ * B ∧
    (∀ i j : Fin n, (A⁻¹ * B).1 i j ∈ frobFixSet S p s) ∧
    (frobFixSet S p s).Finite ∧ Set.ncard (frobFixSet S p s) ≤ p ^ s := by
  intro p hp S _ _ _ s n hs h A B hA hB
  classical
  have hfix : frobGL S p s n (A⁻¹ * B) = A⁻¹ * B := by
    rw [map_mul, map_inv, hA, hB, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hentry : ∀ i j : Fin n, (A⁻¹ * B).1 i j ∈ frobFixSet S p s := by
    intro i j
    change ((A⁻¹ * B).1 i j) ^ (p ^ s) = (A⁻¹ * B).1 i j
    rw [← frobGL_val_apply p s n (A⁻¹ * B) i j, hfix]
  let P : Polynomial S := Polynomial.X ^ (p ^ s) - Polynomial.X
  have hps_gt : 1 < p ^ s := one_lt_pow₀ hp.out.one_lt (Nat.ne_of_gt hs)
  have hdegX : (Polynomial.X : Polynomial S).natDegree < (Polynomial.X ^ (p ^ s) : Polynomial S).natDegree := by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    exact hps_gt
  have hdegP : P.natDegree = p ^ s := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdegX, Polynomial.natDegree_X_pow]
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdegP
    omega
  have hsub : frobFixSet S p s ⊆ (P.roots.toFinset : Set S) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    dsimp only [P]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr hx
  have hfin : (frobFixSet S p s).Finite := (P.roots.toFinset.finite_toSet).subset hsub
  have hcard : Set.ncard (frobFixSet S p s) ≤ p ^ s := by
    calc
      Set.ncard (frobFixSet S p s)
          ≤ Set.ncard (P.roots.toFinset : Set S) :=
            Set.ncard_le_ncard hsub (P.roots.toFinset.finite_toSet)
      _ = P.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = p ^ s := hdegP
  exact ⟨hfix, hentry, hfin, hcard⟩

private theorem part2c_formal_etale :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] (s : ℕ),
    0 < s → ∀ a : Rˣ,
      Polynomial.derivative
        (Polynomial.X ^ (p ^ s) - Polynomial.C (a : R) * Polynomial.X) =
        - Polynomial.C (a : R) ∧
      IsUnit (Polynomial.derivative
        (Polynomial.X ^ (p ^ s) - Polynomial.C (a : R) * Polynomial.X)) := by
  intro p _ R _ _ s hs a
  have hR : ((p ^ s : ℕ) : R) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero R p, zero_pow (Nat.ne_of_gt hs)]
  have hderiv :
      Polynomial.derivative
        (Polynomial.X ^ (p ^ s) - Polynomial.C (a : R) * Polynomial.X) =
        - Polynomial.C (a : R) := by
    rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X, hR,
      map_zero, zero_mul, zero_sub]
  refine ⟨hderiv, ?_⟩
  rw [hderiv]
  exact (a.isUnit.map Polynomial.C).neg

/-! ### Section 4: Part 3 — Lange–Stuhler (1)/(2) ⇒ (3) -/

private theorem exists_pos_frob_period {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (x : K) : ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x := by
  let F := IntermediateField.adjoin (ZMod p) ({x} : Set K)
  have hint : IsIntegral (ZMod p) x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hfinDim : Module.Finite (ZMod p) F :=
    IntermediateField.adjoin.finiteDimensional hint
  have hfinF : Finite F := Module.finite_of_finite (ZMod p)
  let _ : Fintype F := Fintype.ofFinite F
  let d : ℕ := Module.finrank (ZMod p) F
  have hd_pos : 0 < d := Module.finrank_pos
  have hcardF : Fintype.card F = p ^ d := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [ZMod.card p] at h1
    exact h1
  let y : F := ⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩
  have hy : y ^ (Fintype.card F) = y := FiniteField.pow_card y
  rw [hcardF] at hy
  have hx : x ^ (p ^ d) = x := by
    have := congr_arg Subtype.val hy
    simpa [y] using this
  exact ⟨d, hd_pos, hx⟩

private theorem pow_eq_self_of_dvd {K : Type} [CommRing K] {p d s : ℕ} {x : K}
    (hx : x ^ (p ^ d) = x) (hdvd : d ∣ s) : x ^ (p ^ s) = x := by
  rcases hdvd with ⟨m, rfl⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

private theorem part3_finite_group_periodic :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Algebra (ZMod p) K]
      [Algebra.IsAlgebraic (ZMod p) K] (G : Type) [Group G] [Finite G] (n : ℕ)
      (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K),
    ∃ s : ℕ, 0 < s ∧ ∀ g : G, frobGL K p s n (ρ g) = ρ g := by
  intro p _ K _ _ _ _ G _ _ n ρ
  let _ : Fintype G := Fintype.ofFinite G
  let d : G × Fin n × Fin n → ℕ :=
    fun t => Classical.choose (exists_pos_frob_period (p := p) ((ρ t.1).1 t.2.1 t.2.2))
  have hd_pos : ∀ t, 0 < d t :=
    fun t => (Classical.choose_spec (exists_pos_frob_period (p := p) ((ρ t.1).1 t.2.1 t.2.2))).1
  have hd_fix : ∀ t, ((ρ t.1).1 t.2.1 t.2.2) ^ (p ^ (d t)) = (ρ t.1).1 t.2.1 t.2.2 :=
    fun t => (Classical.choose_spec (exists_pos_frob_period (p := p) ((ρ t.1).1 t.2.1 t.2.2))).2
  let s : ℕ := ∏ t : G × Fin n × Fin n, d t
  have hs_pos : 0 < s := Finset.prod_pos fun t _ => hd_pos t
  refine ⟨s, hs_pos, fun g => ?_⟩
  apply Units.ext
  ext i j
  rw [frobGL_val_apply]
  have hdvd : d (g, i, j) ∣ s := Finset.dvd_prod_of_mem d (Finset.mem_univ (g, i, j))
  exact pow_eq_self_of_dvd (hd_fix (g, i, j)) hdvd

/-! ### Section 5: Part 4 — Obstructions to Frobenius Periodicity -/

private theorem det_frobGL {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (s n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup.det (frobGL R p s n A) =
      (Matrix.GeneralLinearGroup.det A) ^ (p ^ s) := by
  apply Units.ext
  change Matrix.det ((iterateFrobenius R p s).mapMatrix A.1) = (Matrix.det A.1) ^ (p ^ s)
  rw [← RingHom.map_det]
  rfl

private theorem part4_obstructions :
    ((∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] (ι : Type) (s n : ℕ)
      (g : ι → ι → Matrix.GeneralLinearGroup (Fin n) R),
      Cohomologous g (fun i j => frobGL R p s n (g i j)) →
      ∃ d : ι → Rˣ, ∀ i j : ι,
        (Matrix.GeneralLinearGroup.det (g i j)) ^ (p ^ s - 1) = d i * (d j)⁻¹) ∧
     (∀ (p : ℕ) [Fact p.Prime] (s : ℕ),
      0 < s → (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ s) ≠ Polynomial.X)) := by
  refine ⟨?_, ?_⟩
  · intro p hp R _ _ ι s n g ⟨h, hh⟩
    have h1le : 1 ≤ p ^ s := Nat.one_le_pow s p hp.out.pos
    refine ⟨fun i => Matrix.GeneralLinearGroup.det (h i), fun i j => ?_⟩
    have h0 := congr_arg Matrix.GeneralLinearGroup.det (hh i j)
    rw [det_frobGL, map_mul, map_mul, map_inv] at h0
    have hsplit : (Matrix.GeneralLinearGroup.det (g i j)) ^ (p ^ s) =
        (Matrix.GeneralLinearGroup.det (g i j)) ^ (p ^ s - 1) *
          Matrix.GeneralLinearGroup.det (g i j) := by
      rw [← pow_succ, Nat.sub_add_cancel h1le]
    rw [hsplit] at h0
    have hcomm :
        Matrix.GeneralLinearGroup.det (h i) * Matrix.GeneralLinearGroup.det (g i j) *
            (Matrix.GeneralLinearGroup.det (h j))⁻¹ =
          Matrix.GeneralLinearGroup.det (h i) * (Matrix.GeneralLinearGroup.det (h j))⁻¹ *
            Matrix.GeneralLinearGroup.det (g i j) := by
      rw [mul_assoc, mul_comm (Matrix.GeneralLinearGroup.det (g i j)), ← mul_assoc]
    rw [hcomm] at h0
    exact mul_right_cancel h0
  · intro p hp s hs heq
    have hdeg := congr_arg Polynomial.natDegree heq
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
    have hgt : 1 < p ^ s := one_lt_pow₀ hp.out.one_lt (Nat.ne_of_gt hs)
    omega

end OMA.P_mo_351425

theorem OMA.solution : type_of% @OMA.S_mo_351425.main :=
  ⟨OMA.P_mo_351425.part1a_cocycle_and_cohom,
   OMA.P_mo_351425.part1b_rank1_torsion,
   ⟨OMA.P_mo_351425.part2a_lang_gluing,
    OMA.P_mo_351425.part2b_finite_fiber,
    OMA.P_mo_351425.part2c_formal_etale⟩,
   OMA.P_mo_351425.part3_finite_group_periodic,
   OMA.P_mo_351425.part4_obstructions⟩
