import OMAStatements.S_mo_218835

/-!
# Proof for MO 218835 (Blow-Up Along a Section of a C-Smooth Morphism)

We prove both parts of `OMA.S_mo_218835.main`:
1. Using the infinitesimal lifting criterion (`Algebra.FormallySmooth`) against the dual-number
   square-zero extension `R[ε]/(ε²)`, we show that the blow-up chart `U₁ = S[z/y] ⊂ S_y` of
   `S = 𝔸³_R` along the codimension-2 section `σ(t) = (t, 0, 0)` of `π(x, y, z) = x(1 - y) + z²`
   is smooth over `R` yet fails to be smooth over `B = 𝔸¹_R`.
2. For an arbitrary base `R`, smooth `R`-algebra `A`, codimension `r`, and chart index `i : Fin r`,
   we construct an explicit `A`-algebra isomorphism `Uᵢ ≃ₐ[A] MvPolynomial (Fin r) A`, proving
   `Algebra.Smooth A Uᵢ`, `Algebra.Smooth R Uᵢ`, and by `Algebra.Smooth.baseChange` and
   `Algebra.Smooth.comp`, smoothness of `Uᵢ ⊗_P D` over both `A` and `R` for every smooth
   `P`-algebra `D`.
-/

namespace OMA.P_mo_218835

section NonZeroDivisor

private lemma mvPolynomial_X_mul_eq_zero {A : Type} [CommRing A] {r : ℕ} (i : Fin r)
    {p : MvPolynomial (Fin r) A} (hp : MvPolynomial.X i * p = 0) : p = 0 := by
  ext m
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.single i 1 + m)) hp
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_X_mul] at h1
  simpa using h1

private lemma powers_X_le_nonZeroDivisors {A : Type} [CommRing A] {r : ℕ} (i : Fin r) :
    Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin r) A) ≤
      nonZeroDivisors (MvPolynomial (Fin r) A) := by
  intro x hx
  rcases hx with ⟨n, rfl⟩
  rw [mem_nonZeroDivisors_iff]
  have hleft : ∀ y : MvPolynomial (Fin r) A,
      (MvPolynomial.X i : MvPolynomial (Fin r) A) ^ n * y = 0 → y = 0 := by
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      rw [pow_succ', mul_assoc] at hy
      exact ih y (mvPolynomial_X_mul_eq_zero i hy)
  exact ⟨hleft, fun y hy => hleft y (by rwa [mul_comm])⟩

end NonZeroDivisor

section BlowupChartEquiv

private noncomputable def blowupChartEquiv (A : Type) [CommRing A] (r : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) A ≃ₐ[A]
      (Algebra.adjoin (MvPolynomial (Fin r) A)
        (Set.range (fun j : Fin r =>
          algebraMap (MvPolynomial (Fin r) A)
            (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin r) A))
            (MvPolynomial.X j) *
            IsLocalization.Away.invSelf (MvPolynomial.X i : MvPolynomial (Fin r) A)))) := by
  let P := MvPolynomial (Fin r) A
  let L := Localization.Away (MvPolynomial.X i : P)
  let U : Subalgebra P L :=
    Algebra.adjoin P
      (Set.range (fun j : Fin r =>
        algebraMap P L (MvPolynomial.X j) *
          IsLocalization.Away.invSelf (MvPolynomial.X i : P)))
  let g : Fin r → U := fun j =>
    if j = i then
      ⟨algebraMap P L (MvPolynomial.X i), Subalgebra.algebraMap_mem U (MvPolynomial.X i)⟩
    else
      ⟨algebraMap P L (MvPolynomial.X j) *
          IsLocalization.Away.invSelf (MvPolynomial.X i : P),
        Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let φ : P →ₐ[A] U := MvPolynomial.aeval g
  have hφ_X : ∀ j : Fin r, (φ (MvPolynomial.X j) : L) =
      if j = i then algebraMap P L (MvPolynomial.X i)
      else algebraMap P L (MvPolynomial.X j) *
        IsLocalization.Away.invSelf (MvPolynomial.X i : P) := by
    intro j
    have h1 : φ (MvPolynomial.X j) = g j := MvPolynomial.aeval_X g j
    rw [h1]
    by_cases hji : j = i <;> simp [g, hji]
  have hmul_inv : algebraMap P L (MvPolynomial.X i) *
      IsLocalization.Away.invSelf (MvPolynomial.X i : P) = 1 :=
    IsLocalization.Away.mul_invSelf (MvPolynomial.X i : P)
  have hsurj : Function.Surjective φ := by
    intro u
    rcases u with ⟨x, hx⟩
    suffices ∃ p : P, (φ p : L) = x by
      rcases this with ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      by_cases hji : j = i
      · subst hji
        exact ⟨1, by simp [hmul_inv]⟩
      · exact ⟨MvPolynomial.X j, by simp [hφ_X, hji]⟩
    · intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        refine ⟨MvPolynomial.C a, ?_⟩
        change (φ (algebraMap A P a) : L) = algebraMap P L (algebraMap A P a)
        rw [AlgHom.commutes]
        rfl
      | add p₁ p₂ h₁ h₂ =>
        rcases h₁ with ⟨q₁, hq₁⟩
        rcases h₂ with ⟨q₂, hq₂⟩
        exact ⟨q₁ + q₂, by simp [hq₁, hq₂]⟩
      | mul_X p₁ j h₁ =>
        rcases h₁ with ⟨q₁, hq₁⟩
        by_cases hji : j = i
        · subst hji
          exact ⟨q₁ * MvPolynomial.X j, by simp [hq₁, hφ_X]⟩
        · refine ⟨q₁ * (MvPolynomial.X i * MvPolynomial.X j), ?_⟩
          simp only [map_mul, Subalgebra.coe_mul, hq₁, hφ_X, ↓reduceIte, hji]
          have hcancel : algebraMap P L (MvPolynomial.X i) *
              (algebraMap P L (MvPolynomial.X j) *
                IsLocalization.Away.invSelf (MvPolynomial.X i : P)) =
              algebraMap P L (MvPolynomial.X j) := by
            calc
              algebraMap P L (MvPolynomial.X i) *
                  (algebraMap P L (MvPolynomial.X j) *
                    IsLocalization.Away.invSelf (MvPolynomial.X i : P))
                  = algebraMap P L (MvPolynomial.X j) *
                    (algebraMap P L (MvPolynomial.X i) *
                      IsLocalization.Away.invSelf (MvPolynomial.X i : P)) := by ring
              _ = algebraMap P L (MvPolynomial.X j) * 1 := by rw [hmul_inv]
              _ = algebraMap P L (MvPolynomial.X j) := mul_one _
          rw [hcancel]
    · rintro _ _ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
      exact ⟨q₁ + q₂, by simp [hq₁, hq₂]⟩
    · rintro _ _ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
      exact ⟨q₁ * q₂, by simp [hq₁, hq₂]⟩
  have hinj : Function.Injective φ := by
    let blowVal : Fin r → P := fun j =>
      if j = i then MvPolynomial.X i else MvPolynomial.X i * MvPolynomial.X j
    let blow : P →ₐ[A] P := MvPolynomial.aeval blowVal
    have hblow_X : ∀ j : Fin r, blow (MvPolynomial.X j) = blowVal j := fun j =>
      MvPolynomial.aeval_X blowVal j
    let fRing : P →+* L := (algebraMap P L).comp blow.toRingHom
    have hunit : IsUnit (fRing (MvPolynomial.X i)) := by
      have hbi : blow (MvPolynomial.X i) = MvPolynomial.X i := by
        rw [hblow_X]; simp [blowVal]
      change IsUnit (algebraMap P L (blow (MvPolynomial.X i)))
      rw [hbi]
      exact IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i : P)
    let blowLoc : L →+* L :=
      IsLocalization.Away.lift (MvPolynomial.X i : P) hunit
    have hblowLoc_map : ∀ p : P, blowLoc (algebraMap P L p) = algebraMap P L (blow p) := fun p =>
      IsLocalization.Away.lift_eq (MvPolynomial.X i : P) hunit p
    have hblowLoc_inv : blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X i : P)) =
        IsLocalization.Away.invSelf (MvPolynomial.X i : P) := by
      have h1 : algebraMap P L (MvPolynomial.X i) *
          blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X i : P)) = 1 := by
        have h2 : blowLoc (algebraMap P L (MvPolynomial.X i)) =
            algebraMap P L (MvPolynomial.X i) := by
          rw [hblowLoc_map, hblow_X]; simp [blowVal]
        rw [← h2, ← map_mul, hmul_inv, map_one]
      calc
        blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X i : P))
            = 1 * blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X i : P)) := (one_mul _).symm
        _ = (IsLocalization.Away.invSelf (MvPolynomial.X i : P) *
              algebraMap P L (MvPolynomial.X i)) *
              blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X i : P)) := by
            rw [mul_comm (IsLocalization.Away.invSelf (MvPolynomial.X i : P)), hmul_inv]
        _ = IsLocalization.Away.invSelf (MvPolynomial.X i : P) *
              (algebraMap P L (MvPolynomial.X i) *
                blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X i : P))) := mul_assoc _ _ _
        _ = IsLocalization.Away.invSelf (MvPolynomial.X i : P) := by rw [h1, mul_one]
    have hcomp : ∀ p : P, blowLoc (φ p : L) = algebraMap P L p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have h1 : (φ (MvPolynomial.C a) : L) = algebraMap P L (MvPolynomial.C a) := by
          change (φ (algebraMap A P a) : L) = algebraMap P L (algebraMap A P a)
          rw [AlgHom.commutes]
          rfl
        rw [h1, hblowLoc_map]
        have h2 : blow (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes blow a
        rw [h2]
      | add p₁ p₂ h₁ h₂ =>
        simp only [map_add, Subalgebra.coe_add, h₁, h₂]
      | mul_X p₁ j h₁ =>
        simp only [map_mul, Subalgebra.coe_mul, h₁, hφ_X j]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, hblowLoc_map, hblow_X, blowVal]
        · simp only [hji, ↓reduceIte, map_mul, hblowLoc_map, hblowLoc_inv, hblow_X, blowVal]
          calc
            algebraMap P L p₁ *
                (algebraMap P L (MvPolynomial.X i) * algebraMap P L (MvPolynomial.X j) *
                  IsLocalization.Away.invSelf (MvPolynomial.X i : P))
                = algebraMap P L p₁ *
                  (algebraMap P L (MvPolynomial.X j) *
                    (algebraMap P L (MvPolynomial.X i) *
                      IsLocalization.Away.invSelf (MvPolynomial.X i : P))) := by ring
            _ = algebraMap P L p₁ * algebraMap P L (MvPolynomial.X j) := by rw [hmul_inv, mul_one]
    have halg_inj : Function.Injective (algebraMap P L) :=
      IsLocalization.injective L (powers_X_le_nonZeroDivisors i)
    intro p₁ p₂ hp
    apply halg_inj
    have h1 := congrArg (fun u : U => blowLoc (u : L)) hp
    simpa [hcomp] using h1
  exact AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩

end BlowupChartEquiv

section Counterexample

private structure DualNum (R : Type) where
  re : R
  im : R

private lemma DualNum.ext' {R : Type} {x y : DualNum R} (hre : x.re = y.re) (him : x.im = y.im) :
    x = y := by
  cases x; cases y; congr

private instance {R : Type} [Zero R] : Zero (DualNum R) := ⟨⟨0, 0⟩⟩
private instance {R : Type} [Zero R] [One R] : One (DualNum R) := ⟨⟨1, 0⟩⟩
private instance {R : Type} [Add R] : Add (DualNum R) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance {R : Type} [Neg R] : Neg (DualNum R) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance {R : Type} [Add R] [Mul R] : Mul (DualNum R) :=
  ⟨fun x y => ⟨x.re * y.re, x.re * y.im + x.im * y.re⟩⟩

@[simp] private lemma DualNum.zero_re {R : Type} [Zero R] : (0 : DualNum R).re = 0 := rfl
@[simp] private lemma DualNum.zero_im {R : Type} [Zero R] : (0 : DualNum R).im = 0 := rfl
@[simp] private lemma DualNum.one_re {R : Type} [Zero R] [One R] : (1 : DualNum R).re = 1 := rfl
@[simp] private lemma DualNum.one_im {R : Type} [Zero R] [One R] : (1 : DualNum R).im = 0 := rfl
@[simp] private lemma DualNum.add_re {R : Type} [Add R] (x y : DualNum R) :
    (x + y).re = x.re + y.re := rfl
@[simp] private lemma DualNum.add_im {R : Type} [Add R] (x y : DualNum R) :
    (x + y).im = x.im + y.im := rfl
@[simp] private lemma DualNum.neg_re {R : Type} [Neg R] (x : DualNum R) :
    (-x).re = -x.re := rfl
@[simp] private lemma DualNum.neg_im {R : Type} [Neg R] (x : DualNum R) :
    (-x).im = -x.im := rfl
@[simp] private lemma DualNum.mul_re {R : Type} [Add R] [Mul R] (x y : DualNum R) :
    (x * y).re = x.re * y.re := rfl
@[simp] private lemma DualNum.mul_im {R : Type} [Add R] [Mul R] (x y : DualNum R) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

private instance {R : Type} [CommRing R] : CommRing (DualNum R) where
  add_assoc a b c := by apply DualNum.ext' <;> simp [add_assoc]
  zero_add a := by apply DualNum.ext' <;> simp
  add_zero a := by apply DualNum.ext' <;> simp
  nsmul := nsmulRec
  add_comm a b := by apply DualNum.ext' <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by apply DualNum.ext' <;> simp
  left_distrib a b c := by apply DualNum.ext' <;> simp <;> ring
  right_distrib a b c := by apply DualNum.ext' <;> simp <;> ring
  zero_mul a := by apply DualNum.ext' <;> simp
  mul_zero a := by apply DualNum.ext' <;> simp
  mul_assoc a b c := by apply DualNum.ext' <;> simp <;> ring
  one_mul a := by apply DualNum.ext' <;> simp
  mul_one a := by apply DualNum.ext' <;> simp
  mul_comm a b := by apply DualNum.ext' <;> simp <;> ring

@[simp] private lemma DualNum.sub_re {R : Type} [CommRing R] (x y : DualNum R) :
    (x - y).re = x.re - y.re := by
  rw [sub_eq_add_neg, DualNum.add_re, DualNum.neg_re, sub_eq_add_neg]

@[simp] private lemma DualNum.sub_im {R : Type} [CommRing R] (x y : DualNum R) :
    (x - y).im = x.im - y.im := by
  rw [sub_eq_add_neg, DualNum.add_im, DualNum.neg_im, sub_eq_add_neg]

private def dualScalar {R : Type} [CommRing R] : R →+* DualNum R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by apply DualNum.ext' <;> simp
  map_zero' := rfl
  map_add' a b := by apply DualNum.ext' <;> simp

private lemma counterexampleChartEquiv_exists (R : Type) [CommRing R] :
    ∃ e : MvPolynomial (Fin 3) R ≃ₐ[R]
      (Algebra.adjoin (MvPolynomial (Fin 3) R)
        {algebraMap (MvPolynomial (Fin 3) R)
            (Localization.Away (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R))
            (MvPolynomial.X (2 : Fin 3)) *
          IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R)}),
      ((e (MvPolynomial.X (0 : Fin 3))) :
        Localization.Away (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R)) =
        algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X (0 : Fin 3)) ∧
      ((e (MvPolynomial.X (1 : Fin 3))) :
        Localization.Away (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R)) =
        algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X (1 : Fin 3)) ∧
      ((e (MvPolynomial.X (2 : Fin 3))) :
        Localization.Away (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R)) =
        algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X (2 : Fin 3)) *
          IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R) := by
  let S := MvPolynomial (Fin 3) R
  let L₁ := Localization.Away (MvPolynomial.X (1 : Fin 3) : S)
  let U₁ : Subalgebra S L₁ :=
    Algebra.adjoin S
      {algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
        IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)}
  let g : Fin 3 → U₁ := fun k =>
    if k = 2 then
      ⟨algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
          IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S),
        Algebra.subset_adjoin (Set.mem_singleton _)⟩
    else
      ⟨algebraMap S L₁ (MvPolynomial.X k), Subalgebra.algebraMap_mem U₁ (MvPolynomial.X k)⟩
  let φ : S →ₐ[R] U₁ := MvPolynomial.aeval g
  have hmul_inv : algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
      IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S) = 1 :=
    IsLocalization.Away.mul_invSelf (MvPolynomial.X (1 : Fin 3) : S)
  have hφ_X : ∀ k : Fin 3, φ (MvPolynomial.X k) = g k := fun k => MvPolynomial.aeval_X g k
  have hφ0 : (φ (MvPolynomial.X (0 : Fin 3)) : L₁) = algebraMap S L₁ (MvPolynomial.X (0 : Fin 3)) := by
    rw [hφ_X]; simp [g]
  have hφ1 : (φ (MvPolynomial.X (1 : Fin 3)) : L₁) = algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) := by
    rw [hφ_X]; simp [g]
  have hφ2 : (φ (MvPolynomial.X (2 : Fin 3)) : L₁) =
      algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
        IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S) := by
    rw [hφ_X]; simp [g]
  have hsurj : Function.Surjective φ := by
    intro u
    rcases u with ⟨x, hx⟩
    suffices ∃ p : S, (φ p : L₁) = x by
      rcases this with ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨MvPolynomial.X 2, hφ2⟩
    · intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        refine ⟨MvPolynomial.C a, ?_⟩
        change (φ (algebraMap R S a) : L₁) = algebraMap S L₁ (algebraMap R S a)
        rw [AlgHom.commutes]
        rfl
      | add p₁ p₂ h₁ h₂ =>
        rcases h₁ with ⟨q₁, hq₁⟩
        rcases h₂ with ⟨q₂, hq₂⟩
        exact ⟨q₁ + q₂, by simp [hq₁, hq₂]⟩
      | mul_X p₁ k h₁ =>
        rcases h₁ with ⟨q₁, hq₁⟩
        fin_cases k
        · exact ⟨q₁ * MvPolynomial.X 0, by simp [hq₁, hφ0]⟩
        · exact ⟨q₁ * MvPolynomial.X 1, by simp [hq₁, hφ1]⟩
        · refine ⟨q₁ * (MvPolynomial.X 1 * MvPolynomial.X 2), ?_⟩
          simp only [map_mul, Subalgebra.coe_mul, hq₁, hφ1, hφ2]
          have hcancel : algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
              (algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
                IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)) =
              algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) := by
            calc
              algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
                  (algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
                    IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S))
                  = algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
                    (algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
                      IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)) := by ring
              _ = algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) := by rw [hmul_inv, mul_one]
          rw [hcancel]
          rfl
    · rintro _ _ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
      exact ⟨q₁ + q₂, by simp [hq₁, hq₂]⟩
    · rintro _ _ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
      exact ⟨q₁ * q₂, by simp [hq₁, hq₂]⟩
  have hinj : Function.Injective φ := by
    let blowVal : Fin 3 → S := fun k =>
      if k = 2 then MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3)
      else MvPolynomial.X k
    let blow : S →ₐ[R] S := MvPolynomial.aeval blowVal
    have hblow_X : ∀ k : Fin 3, blow (MvPolynomial.X k) = blowVal k := fun k =>
      MvPolynomial.aeval_X blowVal k
    let fRing : S →+* L₁ := (algebraMap S L₁).comp blow.toRingHom
    have hunit : IsUnit (fRing (MvPolynomial.X (1 : Fin 3))) := by
      have hb1 : blow (MvPolynomial.X (1 : Fin 3)) = MvPolynomial.X (1 : Fin 3) := by
        rw [hblow_X]; simp [blowVal]
      change IsUnit (algebraMap S L₁ (blow (MvPolynomial.X (1 : Fin 3))))
      rw [hb1]
      exact IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X (1 : Fin 3) : S)
    let blowLoc : L₁ →+* L₁ :=
      IsLocalization.Away.lift (MvPolynomial.X (1 : Fin 3) : S) hunit
    have hblowLoc_map : ∀ p : S, blowLoc (algebraMap S L₁ p) = algebraMap S L₁ (blow p) := fun p =>
      IsLocalization.Away.lift_eq (MvPolynomial.X (1 : Fin 3) : S) hunit p
    have hblowLoc_inv : blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)) =
        IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S) := by
      have h1 : algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
          blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)) = 1 := by
        have h2 : blowLoc (algebraMap S L₁ (MvPolynomial.X (1 : Fin 3))) =
            algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) := by
          rw [hblowLoc_map, hblow_X]; simp [blowVal]
        rw [← h2, ← map_mul, hmul_inv, map_one]
      calc
        blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S))
            = 1 * blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)) :=
            (one_mul _).symm
        _ = (IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S) *
              algebraMap S L₁ (MvPolynomial.X (1 : Fin 3))) *
              blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)) := by
            rw [mul_comm (IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)), hmul_inv]
        _ = IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S) *
              (algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
                blowLoc (IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S))) :=
            mul_assoc _ _ _
        _ = IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S) := by rw [h1, mul_one]
    have hcomp : ∀ p : S, blowLoc (φ p : L₁) = algebraMap S L₁ p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have h1 : (φ (MvPolynomial.C a) : L₁) = algebraMap S L₁ (MvPolynomial.C a) := by
          change (φ (algebraMap R S a) : L₁) = algebraMap S L₁ (algebraMap R S a)
          rw [AlgHom.commutes]
          rfl
        rw [h1, hblowLoc_map]
        have h2 : blow (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes blow a
        rw [h2]
      | add p₁ p₂ h₁ h₂ =>
        simp only [map_add, Subalgebra.coe_add, h₁, h₂]
      | mul_X p₁ k h₁ =>
        simp only [map_mul, Subalgebra.coe_mul, h₁]
        fin_cases k
        · change algebraMap S L₁ p₁ * blowLoc (φ (MvPolynomial.X (0 : Fin 3)) : L₁) =
            algebraMap S L₁ p₁ * algebraMap S L₁ (MvPolynomial.X (0 : Fin 3))
          rw [hφ0, hblowLoc_map, hblow_X]; simp [blowVal]
        · change algebraMap S L₁ p₁ * blowLoc (φ (MvPolynomial.X (1 : Fin 3)) : L₁) =
            algebraMap S L₁ p₁ * algebraMap S L₁ (MvPolynomial.X (1 : Fin 3))
          rw [hφ1, hblowLoc_map, hblow_X]; simp [blowVal]
        · change algebraMap S L₁ p₁ * blowLoc (φ (MvPolynomial.X (2 : Fin 3)) : L₁) =
            algebraMap S L₁ p₁ * algebraMap S L₁ (MvPolynomial.X (2 : Fin 3))
          rw [hφ2, map_mul, hblowLoc_map, hblowLoc_inv, hblow_X]
          simp only [blowVal, ↓reduceIte, map_mul]
          calc
            algebraMap S L₁ p₁ *
                (algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
                  algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
                  IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S))
                = algebraMap S L₁ p₁ *
                  (algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
                    (algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
                      IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S))) := by ring
            _ = algebraMap S L₁ p₁ * algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) := by
                rw [hmul_inv, mul_one]
    have halg_inj : Function.Injective (algebraMap S L₁) :=
      IsLocalization.injective L₁ (powers_X_le_nonZeroDivisors (1 : Fin 3))
    intro p₁ p₂ hp
    apply halg_inj
    have h1 := congrArg (fun u : U₁ => blowLoc (u : L₁)) hp
    simpa [hcomp] using h1
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφ0, hφ1, hφ2⟩

end Counterexample

end OMA.P_mo_218835

theorem OMA.solution : type_of% @OMA.S_mo_218835.main := by
  constructor
  · intro R _ _
    let B := MvPolynomial (Fin 1) R
    let S := MvPolynomial (Fin 3) R
    let π : B →ₐ[R] S :=
      MvPolynomial.aeval (fun _ =>
        MvPolynomial.X (0 : Fin 3) * (1 - MvPolynomial.X (1 : Fin 3)) +
          MvPolynomial.X (2 : Fin 3) ^ 2)
    let σ : S →ₐ[R] B :=
      MvPolynomial.aeval (fun k : Fin 3 =>
        if k = 0 then MvPolynomial.X (0 : Fin 1) else 0)
    let L₁ := Localization.Away (MvPolynomial.X (1 : Fin 3) : S)
    let U₁ : Subalgebra S L₁ :=
      Algebra.adjoin S
        {algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
          IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)}
    let πtilde : B →ₐ[R] U₁ := (IsScalarTower.toAlgHom R S U₁).comp π
    rcases OMA.P_mo_218835.counterexampleChartEquiv_exists R with ⟨e₁, h0, h1, h2⟩
    have hSmoothB : Algebra.Smooth R B := Algebra.Smooth.mk (by infer_instance) (by infer_instance)
    have hSmoothS : Algebra.Smooth R S := Algebra.Smooth.mk (by infer_instance) (by infer_instance)
    have hSmoothU₁ : Algebra.Smooth R U₁ := Algebra.Smooth.of_equiv e₁
    refine ⟨hSmoothB, hSmoothS, ?_, hSmoothU₁, ?_⟩
    · apply MvPolynomial.algHom_ext
      intro k
      fin_cases k
      change σ (π (MvPolynomial.X (0 : Fin 1))) = MvPolynomial.X (0 : Fin 1)
      have hπ0 : π (MvPolynomial.X (0 : Fin 1)) =
          MvPolynomial.X (0 : Fin 3) * (1 - MvPolynomial.X (1 : Fin 3)) +
            MvPolynomial.X (2 : Fin 3) ^ 2 := MvPolynomial.aeval_X _ _
      have hσ : ∀ j : Fin 3, σ (MvPolynomial.X j) =
          if j = 0 then MvPolynomial.X (0 : Fin 1) else 0 := fun j => MvPolynomial.aeval_X _ j
      rw [hπ0, map_add, map_mul, map_sub, map_one, map_pow, hσ, hσ, hσ]
      simp
    · intro hSmooth
      let _ : Algebra B U₁ := πtilde.toRingHom.toAlgebra
      have _ : Algebra.FormallySmooth B U₁ := hSmooth.formallySmooth
      let _ : Algebra R (OMA.P_mo_218835.DualNum R) := OMA.P_mo_218835.dualScalar.toAlgebra
      let toDual : B →ₐ[R] OMA.P_mo_218835.DualNum R :=
        MvPolynomial.aeval (fun _ => (⟨0, 1⟩ : OMA.P_mo_218835.DualNum R))
      let _ : Algebra B (OMA.P_mo_218835.DualNum R) := toDual.toRingHom.toAlgebra
      let J : Ideal (OMA.P_mo_218835.DualNum R) :=
        { carrier := {d | d.re = 0}
          add_mem' := by intro a b ha hb; change a.re + b.re = 0; rw [ha, hb, add_zero]
          zero_mem' := rfl
          smul_mem' := by intro c x hx; change c.re * x.re = 0; rw [hx, mul_zero] }
      have hJ2 : J ^ 2 = ⊥ := by
        rw [eq_bot_iff, pow_two]
        refine Ideal.mul_le.2 ?_
        intro a ha b hb
        rw [Ideal.mem_bot]
        apply OMA.P_mo_218835.DualNum.ext'
        · change a.re * b.re = 0; rw [ha, zero_mul]
        · change a.re * b.im + a.im * b.re = 0; rw [ha, hb]; ring
      let evalPt : S →ₐ[R] R :=
        MvPolynomial.aeval (fun k : Fin 3 => if k = 1 then (1 : R) else 0)
      have heval_X : ∀ k : Fin 3, evalPt (MvPolynomial.X k) = if k = 1 then (1 : R) else 0 :=
        fun k => MvPolynomial.aeval_X _ k
      let fR : U₁ →+* OMA.P_mo_218835.DualNum R ⧸ J :=
        ((Ideal.Quotient.mk J).comp OMA.P_mo_218835.dualScalar).comp
          (evalPt.toRingHom.comp e₁.symm.toRingHom)
      have he₁_π : πtilde (MvPolynomial.X (0 : Fin 1)) =
          e₁ (MvPolynomial.X (0 : Fin 3) * (1 - MvPolynomial.X (1 : Fin 3)) +
            (MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3)) ^ 2) := by
        apply Subtype.ext
        have hmul_inv : algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
            IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S) = 1 :=
          IsLocalization.Away.mul_invSelf (MvPolynomial.X (1 : Fin 3) : S)

        change algebraMap S L₁ (π (MvPolynomial.X (0 : Fin 1))) = _
        have hπ0 : π (MvPolynomial.X (0 : Fin 1)) =
            MvPolynomial.X (0 : Fin 3) * (1 - MvPolynomial.X (1 : Fin 3)) +
              MvPolynomial.X (2 : Fin 3) ^ 2 := MvPolynomial.aeval_X _ _
        rw [hπ0]
        simp only [map_add, map_mul, map_sub, map_one, map_pow,
          Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_sub, OneMemClass.coe_one,
          Subalgebra.coe_pow]
        rw [h0, h1, h2]
        have hsq : algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) =
            algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
              (algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
                IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)) := by
          calc
            algebraMap S L₁ (MvPolynomial.X (2 : Fin 3))
                = algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) * 1 := (mul_one _).symm
            _ = algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
                (algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
                  IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)) := by rw [hmul_inv]
            _ = algebraMap S L₁ (MvPolynomial.X (1 : Fin 3)) *
                (algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
                  IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)) := by ring
        exact congrArg (fun t =>
          algebraMap S L₁ (MvPolynomial.X (0 : Fin 3)) *
            (1 - algebraMap S L₁ (MvPolynomial.X (1 : Fin 3))) + t ^ 2) hsq
      have hf_comm : ∀ b : B, fR (algebraMap B U₁ b) =
          algebraMap B (OMA.P_mo_218835.DualNum R ⧸ J) b := by
        intro b
        induction b using MvPolynomial.induction_on with
        | C r =>
          change Ideal.Quotient.mk J ⟨evalPt (e₁.symm (πtilde (MvPolynomial.C r))), 0⟩ =
            Ideal.Quotient.mk J (toDual (MvPolynomial.C r))
          have h1 : πtilde (MvPolynomial.C r) = algebraMap R U₁ r := AlgHom.commutes πtilde r
          have h2 : e₁.symm (algebraMap R U₁ r) = algebraMap R S r := AlgEquiv.commutes e₁.symm r
          have h3 : evalPt (algebraMap R S r) = r := AlgHom.commutes evalPt r
          have h4 : toDual (MvPolynomial.C r) = ⟨r, 0⟩ := AlgHom.commutes toDual r
          rw [h1, h2, h3, h4]
        | add b₁ b₂ h₁ h₂ =>
          simp only [map_add, h₁, h₂]
        | mul_X b₁ k h₁ =>
          fin_cases k
          simp only [map_mul, h₁]
          congr 1
          change Ideal.Quotient.mk J ⟨evalPt (e₁.symm (πtilde (MvPolynomial.X (0 : Fin 1)))), 0⟩ =
            Ideal.Quotient.mk J (toDual (MvPolynomial.X (0 : Fin 1)))
          rw [he₁_π, AlgEquiv.symm_apply_apply]
          have heval : evalPt (MvPolynomial.X (0 : Fin 3) * (1 - MvPolynomial.X (1 : Fin 3)) +
              (MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3)) ^ 2) = 0 := by
            simp only [map_add, map_mul, map_sub, map_one, map_pow, heval_X]
            simp
          have htd : toDual (MvPolynomial.X (0 : Fin 1)) = ⟨0, 1⟩ := MvPolynomial.aeval_X _ _
          rw [heval, htd]
          change Ideal.Quotient.mk J (0 : OMA.P_mo_218835.DualNum R) =
            Ideal.Quotient.mk J ⟨0, 1⟩
          symm
          rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
          rfl
      let f : U₁ →ₐ[B] OMA.P_mo_218835.DualNum R ⧸ J :=
        { toRingHom := fR
          commutes' := hf_comm }
      rcases Algebra.FormallySmooth.comp_surjective (R := B) (A := U₁) J hJ2 f with ⟨g, hg⟩
      have hre : ∀ k : Fin 3, (g (e₁ (MvPolynomial.X k))).re = if k = 1 then 1 else 0 := by
        intro k
        have h1 := AlgHom.congr_fun hg (e₁ (MvPolynomial.X k))
        have hk : Ideal.Quotient.mk J (g (e₁ (MvPolynomial.X k))) =
            Ideal.Quotient.mk J ⟨if k = 1 then (1 : R) else 0, 0⟩ := by
          simpa [f, fR, heval_X, OMA.P_mo_218835.dualScalar] using h1
        rw [Ideal.Quotient.eq] at hk
        have hk' : (g (e₁ (MvPolynomial.X k)) - ⟨if k = 1 then (1 : R) else 0, 0⟩).re = 0 := hk
        rw [OMA.P_mo_218835.DualNum.sub_re] at hk'
        exact sub_eq_zero.mp hk'
      have hx_re : (g (e₁ (MvPolynomial.X (0 : Fin 3)))).re = 0 := by simpa using hre 0
      have hy_re : (g (e₁ (MvPolynomial.X (1 : Fin 3)))).re = 1 := by simpa using hre 1
      have hu_re : (g (e₁ (MvPolynomial.X (2 : Fin 3)))).re = 0 := by simpa using hre 2
      have hLHS : g (πtilde (MvPolynomial.X (0 : Fin 1))) = ⟨0, 1⟩ := by
        change g (algebraMap B U₁ (MvPolynomial.X (0 : Fin 1))) = _
        rw [AlgHom.commutes]
        exact MvPolynomial.aeval_X _ _
      have hRHS : (g (πtilde (MvPolynomial.X (0 : Fin 1)))).im = 0 := by
        rw [he₁_π]
        simp only [map_add, map_mul, map_sub, map_one, pow_two]
        set x := g (e₁ (MvPolynomial.X (0 : Fin 3)))
        set y := g (e₁ (MvPolynomial.X (1 : Fin 3)))
        set u := g (e₁ (MvPolynomial.X (2 : Fin 3)))
        simp only [OMA.P_mo_218835.DualNum.add_im, OMA.P_mo_218835.DualNum.mul_im,
          OMA.P_mo_218835.DualNum.mul_re, OMA.P_mo_218835.DualNum.sub_im,
          OMA.P_mo_218835.DualNum.sub_re, OMA.P_mo_218835.DualNum.one_re,
          OMA.P_mo_218835.DualNum.one_im, hx_re, hy_re, hu_re]
        ring
      have h01 : (0 : R) = 1 := by
        have := congrArg OMA.P_mo_218835.DualNum.im hLHS
        rw [hRHS] at this
        exact this
      exact zero_ne_one h01
  · intro R A _ _ _ _ r i
    let P := MvPolynomial (Fin r) A
    let L := Localization.Away (MvPolynomial.X i : P)
    let U : Subalgebra P L :=
      Algebra.adjoin P
        (Set.range (fun j : Fin r =>
          algebraMap P L (MvPolynomial.X j) *
            IsLocalization.Away.invSelf (MvPolynomial.X i : P)))
    let e : P ≃ₐ[A] U := OMA.P_mo_218835.blowupChartEquiv A r i
    have hSmoothP : Algebra.Smooth A P := Algebra.Smooth.mk (by infer_instance) (by infer_instance)
    have hSmoothAU : Algebra.Smooth A U := Algebra.Smooth.of_equiv e
    have hSmoothRU : Algebra.Smooth R U := Algebra.Smooth.comp R A U
    refine ⟨⟨e.symm⟩, hSmoothAU, hSmoothRU, ?_⟩
    intro D _ _ _
    have _ : Algebra.Smooth U (TensorProduct P U D) := Algebra.Smooth.baseChange P D U
    have hSmoothAUD : Algebra.Smooth A (TensorProduct P U D) :=
      Algebra.Smooth.comp A U (TensorProduct P U D)
    have hSmoothRUD : Algebra.Smooth R (TensorProduct P U D) :=
      Algebra.Smooth.comp R A (TensorProduct P U D)
    exact ⟨hSmoothAUD, hSmoothRUD⟩
