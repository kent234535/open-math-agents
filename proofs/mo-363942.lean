import OMAStatements.S_mo_363942

namespace OMA.P_mo_363942

section Part1

private lemma lie_one_eq_zero {L A : Type} [LieRing L] [CommRing A] [LieRingModule L A]
    (hleib : ∀ (x : L) (a b : A), ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆) (x : L) :
    ⁅x, (1 : A)⁆ = 0 := by
  have h := hleib x 1 1
  simp only [mul_one, one_mul] at h
  have h' : ⁅x, (1 : A)⁆ + 0 = ⁅x, (1 : A)⁆ + ⁅x, (1 : A)⁆ := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h').symm

private def derivOfLie {R L A : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    [CommRing A] [Algebra R A] [LieRingModule L A] [LieModule R L A]
    (hleib : ∀ (x : L) (a b : A), ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆)
    (x : L) : Derivation R A A :=
  Derivation.mk'
    { toFun := fun a => ⁅x, a⁆
      map_add' := fun a b => lie_add x a b
      map_smul' := fun r a => lie_smul r x a }
    (fun a b => by
      change ⁅x, a * b⁆ = a • ⁅x, b⁆ + b • ⁅x, a⁆
      rw [hleib x a b, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm])

private def lieHomOfLeibniz {R L A : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    [CommRing A] [Algebra R A] [LieRingModule L A] [LieModule R L A]
    (hleib : ∀ (x : L) (a b : A), ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆) :
    L →ₗ⁅R⁆ Derivation R A A where
  toFun := derivOfLie hleib
  map_add' x y := by
    ext a
    exact add_lie x y a
  map_smul' r x := by
    ext a
    exact smul_lie r x a
  map_lie' {x y} := by
    ext a
    change ⁅⁅x, y⁆, a⁆ = ⁅derivOfLie hleib x, derivOfLie hleib y⁆ a
    rw [Derivation.commutator_apply]
    change ⁅⁅x, y⁆, a⁆ = ⁅x, ⁅y, a⁆⁆ - ⁅y, ⁅x, a⁆⁆
    exact lie_lie x y a

private def invSubalgebra {R L A : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    [CommRing A] [Algebra R A] [LieRingModule L A] [LieModule R L A]
    (hleib : ∀ (x : L) (a b : A), ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆) :
    Subalgebra R A where
  carrier := {a : A | ∀ x : L, ⁅x, a⁆ = 0}
  mul_mem' {a b} ha hb x := by
    rw [hleib x a b, ha x, hb x, zero_mul, mul_zero, add_zero]
  one_mem' x := lie_one_eq_zero hleib x
  add_mem' {a b} ha hb x := by
    rw [lie_add, ha x, hb x, add_zero]
  zero_mem' x := lie_zero x
  algebraMap_mem' r x := by
    rw [Algebra.algebraMap_eq_smul_one, lie_smul r x (1 : A), lie_one_eq_zero hleib x, smul_zero]

private lemma part1 (R L A : Type) [CommRing R] [LieRing L] [LieAlgebra R L]
    [CommRing A] [Algebra R A] :
    (∀ [LieRingModule L A] [LieModule R L A],
      (∀ (x : L) (a b : A), ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆) →
      (∀ x : L, ⁅x, (1 : A)⁆ = 0) ∧
      (∃! ρ : L →ₗ⁅R⁆ Derivation R A A, ∀ (x : L) (a : A), ρ x a = ⁅x, a⁆) ∧
      (∃ S : Subalgebra R A, (S : Set A) = {a : A | ∀ x : L, ⁅x, a⁆ = 0})) ∧
    (∀ ρ : L →ₗ⁅R⁆ Derivation R A A,
      ∃ (h1 : LieRingModule L A) (_ : @LieModule R L A _ _ _ _ _ h1),
        (∀ (x : L) (a : A), @Bracket.bracket L A h1.toBracket x a = ρ x a) ∧
        (∀ (x : L) (a b : A),
          @Bracket.bracket L A h1.toBracket x (a * b) =
            @Bracket.bracket L A h1.toBracket x a * b +
            a * @Bracket.bracket L A h1.toBracket x b)) := by
  refine ⟨?_, ?_⟩
  · intro _ _ hleib
    refine ⟨lie_one_eq_zero hleib, ?_, ⟨invSubalgebra hleib, Set.ext fun _ => Iff.rfl⟩⟩
    refine ⟨lieHomOfLeibniz hleib, fun _ _ => rfl, ?_⟩
    intro ρ hρ
    ext x a
    exact hρ x a
  · intro ρ
    let h1 : LieRingModule L A :=
      { bracket := fun x a => ρ x a
        add_lie := fun x y a => by
          change ρ (x + y) a = ρ x a + ρ y a
          rw [map_add, Derivation.add_apply]
        lie_add := fun x a b => by
          change ρ x (a + b) = ρ x a + ρ x b
          exact map_add (ρ x) a b
        leibniz_lie := fun x y a => by
          change ρ x (ρ y a) = ρ ⁅x, y⁆ a + ρ y (ρ x a)
          rw [LieHom.map_lie, Derivation.commutator_apply, sub_add_cancel] }
    let h2 : @LieModule R L A _ _ _ _ _ h1 :=
      { smul_lie := fun r x a => by
          change ρ (r • x) a = r • ρ x a
          rw [map_smul, Derivation.smul_apply]
        lie_smul := fun r x a => by
          change ρ x (r • a) = r • ρ x a
          exact (ρ x).map_smul r a }
    refine ⟨h1, h2, fun _ _ => rfl, fun x a b => ?_⟩
    change ρ x (a * b) = ρ x a * b + a * ρ x b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]

end Part1

section Part2And3

private noncomputable def polyDerivOfEnd {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (T : Module.End R (σ → R)) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  MvPolynomial.mkDerivation R (fun j => ∑ i : σ, (T (Pi.single j 1) i) • MvPolynomial.X i)

private lemma polyDerivOfEnd_X {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (T : Module.End R (σ → R)) (j : σ) :
    polyDerivOfEnd T (MvPolynomial.X j) = ∑ i : σ, (T (Pi.single j 1) i) • MvPolynomial.X i := by
  simp [polyDerivOfEnd]

private lemma pi_eq_sum_single {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (v : σ → R) : v = ∑ k : σ, v k • Pi.single k (1 : R) := by
  ext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private lemma end_mul_single_apply {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (S T : Module.End R (σ → R)) (j i : σ) :
    (S * T) (Pi.single j 1) i = ∑ k : σ, T (Pi.single j 1) k * S (Pi.single k 1) i := by
  have hv : T (Pi.single j 1) = ∑ k : σ, (T (Pi.single j 1) k) • Pi.single k (1 : R) :=
    pi_eq_sum_single (T (Pi.single j 1))
  calc
    (S * T) (Pi.single j 1) i = S (T (Pi.single j 1)) i := rfl
    _ = S (∑ k : σ, (T (Pi.single j 1) k) • Pi.single k (1 : R)) i := by rw [← hv]
    _ = ∑ k : σ, T (Pi.single j 1) k * S (Pi.single k 1) i := by
      rw [map_sum]
      simp [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

private noncomputable def polyDerivLieHom (R σ : Type) [CommRing R] [Fintype σ] [DecidableEq σ] :
    letI : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing
    Module.End R (σ → R) →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  letI : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing
  { toFun := polyDerivOfEnd
    map_add' := fun S T => by
      apply MvPolynomial.derivation_ext
      intro j
      simp [polyDerivOfEnd_X, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r T => by
      apply MvPolynomial.derivation_ext
      intro j
      simp [polyDerivOfEnd_X, mul_smul, Finset.smul_sum]
    map_lie' := fun {S T} => by
      apply MvPolynomial.derivation_ext
      intro j
      rw [Derivation.commutator_apply]
      simp only [polyDerivOfEnd_X, map_sum, Derivation.map_smul]
      have h1 :
          ∑ k : σ, T (Pi.single j 1) k •
              ∑ i : σ, S (Pi.single k 1) i • (MvPolynomial.X (R := R) i) =
            ∑ i : σ, ((S * T) (Pi.single j 1) i) • MvPolynomial.X i := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [end_mul_single_apply, Finset.sum_smul]
      have h2 :
          ∑ k : σ, S (Pi.single j 1) k •
              ∑ i : σ, T (Pi.single k 1) i • (MvPolynomial.X (R := R) i) =
            ∑ i : σ, ((T * S) (Pi.single j 1) i) • MvPolynomial.X i := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [end_mul_single_apply, Finset.sum_smul]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul]
      rfl }

private lemma part2 (R σ : Type) [CommRing R] [Fintype σ] [DecidableEq σ] :
    letI : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing
    ∃! Φ : Module.End R (σ → R) →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R),
      ∀ (T : Module.End R (σ → R)) (j : σ),
        Φ T (MvPolynomial.X j) = ∑ i : σ, (T (Pi.single j 1) i) • MvPolynomial.X i := by
  let _ : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing
  refine ⟨polyDerivLieHom R σ, fun T j => polyDerivOfEnd_X T j, ?_⟩
  intro Φ hΦ
  refine LieHom.ext fun T => MvPolynomial.derivation_ext (fun j => ?_)
  change Φ T (MvPolynomial.X j) = polyDerivOfEnd T (MvPolynomial.X j)
  rw [hΦ T j, polyDerivOfEnd_X]

private lemma part3 (R σ : Type) [CommRing R] [Fintype σ] [DecidableEq σ] :
    letI : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing
    ∀ (Φ : Module.End R (σ → R) →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R)),
      (∀ (T : Module.End R (σ → R)) (j : σ),
        Φ T (MvPolynomial.X j) = ∑ i : σ, (T (Pi.single j 1) i) • MvPolynomial.X i) →
      Function.Injective Φ ∧
      (∀ (T : Module.End R (σ → R)) (r : R), Φ T (MvPolynomial.C r) = 0) ∧
      (∀ j : σ, Φ (1 : Module.End R (σ → R)) (MvPolynomial.X j) = MvPolynomial.X j) ∧
      (∀ (L : Type) [LieRing L] [LieAlgebra R L] (ψ : L →ₗ⁅R⁆ Module.End R (σ → R)),
        ∃ ρ : L →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R),
          ∀ (x : L) (j : σ),
            ρ x (MvPolynomial.X j) = ∑ i : σ, (ψ x (Pi.single j 1) i) • MvPolynomial.X i) := by
  let _ : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing
  intro Φ hΦ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S T hST
    have hbasis : ∀ j : σ, S (Pi.single j 1) = T (Pi.single j 1) := by
      intro j
      ext i
      have hX : Φ S (MvPolynomial.X j) = Φ T (MvPolynomial.X j) := by rw [hST]
      have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) hX
      rw [hΦ S j, hΦ T j] at hcoeff
      have hsum : ∀ (f : σ → R),
          MvPolynomial.coeff (Finsupp.single i 1)
            (∑ k : σ, f k • MvPolynomial.X (R := R) k) = f i := by
        intro f
        rw [MvPolynomial.coeff_sum]
        have hterm : ∀ k : σ,
            MvPolynomial.coeff (Finsupp.single i 1) (f k • MvPolynomial.X (R := R) k) =
              if k = i then f k else 0 := by
          intro k
          rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul]
          by_cases hki : k = i
          · subst hki
            simp
          · have hne : Finsupp.single k (1 : ℕ) ≠ Finsupp.single i 1 := by
              intro h
              exact hki ((Finsupp.single_left_inj Nat.one_ne_zero).mp h)
            simp [hki, hne]
        simp [hterm]
      rwa [hsum, hsum] at hcoeff
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [pi_eq_sum_single v, map_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbasis j]
  · intro T r
    exact (Φ T).map_algebraMap r
  · intro j
    rw [hΦ 1 j]
    simp [Pi.single_apply]
  · intro L _ _ ψ
    refine ⟨Φ.comp ψ, fun x j => ?_⟩
    exact hΦ (ψ x) j

end Part2And3

section Part4

private def prodDeriv {R A B : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (DA : Derivation R A A) (DB : Derivation R B B) :
    Derivation R (A × B) (A × B) :=
  Derivation.mk'
    { toFun := fun p => (DA p.1, DB p.2)
      map_add' := fun p q => by
        ext
        · exact map_add DA p.1 q.1
        · exact map_add DB p.2 q.2
      map_smul' := fun r p => by
        ext
        · exact DA.map_smul r p.1
        · exact DB.map_smul r p.2 }
    (fun p q => by
      ext
      · change DA (p.1 * q.1) = p.1 * DA q.1 + q.1 * DA p.1
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      · change DB (p.2 * q.2) = p.2 * DB q.2 + q.2 * DB p.2
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])

private lemma part4 (R L A B : Type) [CommRing R] [LieRing L] [LieAlgebra R L]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (ρA : L →ₗ⁅R⁆ Derivation R A A) (ρB : L →ₗ⁅R⁆ Derivation R B B) :
    ∃ ρ : L →ₗ⁅R⁆ Derivation R (A × B) (A × B),
      ∀ (x : L) (a : A) (b : B), ρ x (a, b) = (ρA x a, ρB x b) := by
  refine ⟨{ toFun := fun x => prodDeriv (ρA x) (ρB x)
            map_add' := fun x y => by
              ext p
              · change ρA (x + y) p.1 = ρA x p.1 + ρA y p.1
                rw [map_add, Derivation.add_apply]
              · change ρB (x + y) p.2 = ρB x p.2 + ρB y p.2
                rw [map_add, Derivation.add_apply]
            map_smul' := fun r x => by
              ext p
              · change ρA (r • x) p.1 = r • ρA x p.1
                rw [map_smul, Derivation.smul_apply]
              · change ρB (r • x) p.2 = r • ρB x p.2
                rw [map_smul, Derivation.smul_apply]
            map_lie' := fun {x y} => by
              ext p
              · change ρA ⁅x, y⁆ p.1 =
                  (⁅prodDeriv (ρA x) (ρB x), prodDeriv (ρA y) (ρB y)⁆ p).1
                rw [LieHom.map_lie, Derivation.commutator_apply, Derivation.commutator_apply]
                rfl
              · change ρB ⁅x, y⁆ p.2 =
                  (⁅prodDeriv (ρA x) (ρB x), prodDeriv (ρA y) (ρB y)⁆ p).2
                rw [LieHom.map_lie, Derivation.commutator_apply, Derivation.commutator_apply]
                rfl },
    fun _ _ _ => rfl⟩

end Part4

end OMA.P_mo_363942

theorem OMA.solution : type_of% @OMA.S_mo_363942.main :=
  ⟨fun R L A _ _ _ _ _ => OMA.P_mo_363942.part1 R L A,
   fun R σ _ _ _ => OMA.P_mo_363942.part2 R σ,
   fun R σ _ _ _ => OMA.P_mo_363942.part3 R σ,
   fun R L A B _ _ _ _ _ _ _ ρA ρB => OMA.P_mo_363942.part4 R L A B ρA ρB⟩
