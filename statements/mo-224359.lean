import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

namespace OMA.S_mo_224359

/-- The wreath product subgroup `S_m ≀ S_n` inside `Perm (Fin n × Fin m)`, consisting of
permutations that preserve the `n` blocks of size `m`. -/
def wreathSubgroup (m n : ℕ) : Subgroup (Equiv.Perm (Fin n × Fin m)) where
  carrier := {σ | ∀ (i : Fin n) (j₁ j₂ : Fin m), (σ (i, j₁)).1 = (σ (i, j₂)).1}
  one_mem' _ _ _ := rfl
  mul_mem' {σ τ} hσ hτ i j₁ j₂ := by
    change (σ (τ (i, j₁))).1 = (σ (τ (i, j₂))).1
    have h1 : (τ (i, j₁)).1 = (τ (i, j₂)).1 := hτ i j₁ j₂
    rw [show τ (i, j₁) = ((τ (i, j₁)).1, (τ (i, j₁)).2) from rfl,
      show τ (i, j₂) = ((τ (i, j₁)).1, (τ (i, j₂)).2) from Prod.ext h1.symm rfl]
    exact hσ (τ (i, j₁)).1 (τ (i, j₁)).2 (τ (i, j₂)).2
  inv_mem' {σ} hσ i j₁ j₂ := by
    let p₁ := σ⁻¹ (i, j₁)
    let p₂ := σ⁻¹ (i, j₂)
    let f : Fin n → Fin n := fun a => (σ (a, j₁)).1
    have hfsurj : Function.Surjective f := by
      intro b
      refine ⟨(σ⁻¹ (b, j₁)).1, ?_⟩
      change (σ ((σ⁻¹ (b, j₁)).1, j₁)).1 = b
      rw [hσ (σ⁻¹ (b, j₁)).1 j₁ (σ⁻¹ (b, j₁)).2]
      exact congrArg Prod.fst (σ.apply_symm_apply (b, j₁))
    have hfinj : Function.Injective f := Finite.injective_iff_surjective.mpr hfsurj
    apply hfinj
    have h1 : f p₁.1 = i := by
      change (σ (p₁.1, j₁)).1 = i
      rw [hσ p₁.1 j₁ p₁.2]
      exact congrArg Prod.fst (σ.apply_symm_apply (i, j₁))
    have h2 : f p₂.1 = i := by
      change (σ (p₂.1, j₁)).1 = i
      rw [hσ p₂.1 j₁ p₂.2]
      exact congrArg Prod.fst (σ.apply_symm_apply (i, j₂))
    exact h1.trans h2.symm

/-- The standard `ℚ`-valued inner product on functions `G → ℚ` for a finite group `G`. -/
noncomputable def charInner (G : Type*) [Group G] [Fintype G] (f₁ f₂ : G → ℚ) : ℚ :=
  ((Fintype.card G : ℚ)⁻¹) * ∑ g : G, f₁ g * f₂ g⁻¹

open Classical in
/-- The Frobenius induced character `Ind_H^G(ψ)` of a function `ψ : G → ℚ` from a subgroup
`H ≤ G`. -/
noncomputable def indChar {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : G → ℚ) (g : G) : ℚ :=
  ((Fintype.card H : ℚ)⁻¹) * ∑ x : G, if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0

/-- The Frobenius characteristic map sending a function `χ : Perm α → ℚ` to a symmetric polynomial
in `k` variables via the power-sum symmetric polynomials `MvPolynomial.psumPart`. -/
noncomputable def frobeniusChar {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (χ : Equiv.Perm α → ℚ) : MvPolynomial (Fin k) ℚ :=
  ((Nat.factorial (Fintype.card α) : ℚ)⁻¹) •
    ∑ σ : Equiv.Perm α, MvPolynomial.C (χ σ) * MvPolynomial.psumPart (Fin k) ℚ σ.partition

/-- The five integer partitions of `4`. -/
inductive Partition4 : Type
  | p4
  | p31
  | p22
  | p211
  | p1111
  deriving DecidableEq

instance : Fintype Partition4 where
  elems := {.p4, .p31, .p22, .p211, .p1111}
  complete x := by cases x <;> simp

/-- Number of fixed points of a permutation as a rational number. -/
def fixedPoints {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℚ :=
  ((Finset.univ.filter fun x => σ x = x).card : ℚ)

/-- The five irreducible characters of `S_4 = Perm (Fin 2 × Fin 2)`: trivial `(4)`, standard `(3,1)`,
`Sym^2(V_(3,1)) - V_(3,1) - 1` for `(2,2)`, sign-twisted standard `(2,1,1)`, and sign `(1,1,1,1)`. -/
def irredChar4 (ν : Partition4) (σ : Equiv.Perm (Fin 2 × Fin 2)) : ℚ :=
  match ν with
  | .p4 => 1
  | .p31 => fixedPoints σ - 1
  | .p22 => ((fixedPoints σ - 1) ^ 2 + (fixedPoints (σ * σ) - 1)) / 2 - (fixedPoints σ - 1) - 1
  | .p211 => ((Equiv.Perm.sign σ : ℤ) : ℚ) * (fixedPoints σ - 1)
  | .p1111 => ((Equiv.Perm.sign σ : ℤ) : ℚ)

/-- The five Schur polynomials `s_ν(x_0, x_1, x_2, x_3)` for `ν ⊢ 4`, defined via Jacobi-Trudi
determinants in the complete homogeneous and elementary symmetric polynomials. -/
noncomputable def schur4 (ν : Partition4) : MvPolynomial (Fin 4) ℚ :=
  match ν with
  | .p4 => MvPolynomial.hsymm (Fin 4) ℚ 4
  | .p31 =>
      MvPolynomial.hsymm (Fin 4) ℚ 3 * MvPolynomial.hsymm (Fin 4) ℚ 1 -
        MvPolynomial.hsymm (Fin 4) ℚ 4
  | .p22 =>
      MvPolynomial.hsymm (Fin 4) ℚ 2 ^ 2 -
        MvPolynomial.hsymm (Fin 4) ℚ 3 * MvPolynomial.hsymm (Fin 4) ℚ 1
  | .p211 =>
      MvPolynomial.hsymm (Fin 4) ℚ 2 * MvPolynomial.hsymm (Fin 4) ℚ 1 ^ 2 -
        MvPolynomial.hsymm (Fin 4) ℚ 2 ^ 2 -
        MvPolynomial.hsymm (Fin 4) ℚ 3 * MvPolynomial.hsymm (Fin 4) ℚ 1 +
        MvPolynomial.hsymm (Fin 4) ℚ 4
  | .p1111 => MvPolynomial.esymm (Fin 4) ℚ 4

/-- The Schur plethysm `s_2 ∘ s_2` in 4 variables, defined directly by evaluating `h_2` on the 10
monomials of `h_2(x_0, x_1, x_2, x_3)`. -/
noncomputable def plethysmH2H2 : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.aeval (fun s : Sym (Fin 4) 2 => (s.1.map MvPolynomial.X).prod)
    (MvPolynomial.hsymm (Sym (Fin 4) 2) ℚ 2)

open Classical in
/-- Plethysm in the regular representation of the symmetric group via wreath product induction,
its connection to Schur function plethysm via the Frobenius characteristic map, exact multiplicity
matching between irreducible decompositions and Schur expansions, and the worked example
`s_2 ∘ s_2 = s_4 + s_{2,2}` for `S_4`. -/
theorem main :
    (∀ (m n : ℕ), 1 ≤ m →
      Fintype.card (wreathSubgroup m n) = (Nat.factorial m) ^ n * Nat.factorial n) ∧
    (∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : G → ℚ),
      (∀ x g : G, indChar H ψ (x * g * x⁻¹) = indChar H ψ g) ∧
      (∀ χ : G → ℚ, (∀ x g : G, χ (x * g * x⁻¹) = χ g) →
        charInner G (indChar H ψ) χ =
          ((Fintype.card H : ℚ)⁻¹) * ∑ h : H, ψ h * χ (h : G)⁻¹)) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α] (k : ℕ)
      (χ₁ χ₂ : Equiv.Perm α → ℚ) (c : ℚ),
      frobeniusChar k (fun σ => χ₁ σ + χ₂ σ) = frobeniusChar k χ₁ + frobeniusChar k χ₂ ∧
      frobeniusChar k (fun σ => c * χ₁ σ) = c • frobeniusChar k χ₁) ∧
    (∀ ν₁ ν₂ : Partition4,
      charInner (Equiv.Perm (Fin 2 × Fin 2)) (irredChar4 ν₁) (irredChar4 ν₂) =
        if ν₁ = ν₂ then 1 else 0) ∧
    (∀ ν : Partition4, frobeniusChar 4 (irredChar4 ν) = schur4 ν) ∧
    (∀ f : Equiv.Perm (Fin 2 × Fin 2) → ℚ, (∀ x g, f (x * g * x⁻¹) = f g) →
      (∀ σ, f σ = ∑ ν : Partition4,
        charInner (Equiv.Perm (Fin 2 × Fin 2)) f (irredChar4 ν) * irredChar4 ν σ) ∧
      frobeniusChar 4 f = ∑ ν : Partition4,
        charInner (Equiv.Perm (Fin 2 × Fin 2)) f (irredChar4 ν) • schur4 ν) ∧
    (frobeniusChar 4 (indChar (wreathSubgroup 2 2) (fun _ => 1)) = plethysmH2H2 ∧
      (∀ ν : Partition4,
        charInner (Equiv.Perm (Fin 2 × Fin 2))
          (indChar (wreathSubgroup 2 2) (fun _ => 1)) (irredChar4 ν) =
          if ν = .p4 ∨ ν = .p22 then 1 else 0) ∧
      plethysmH2H2 = schur4 .p4 + schur4 .p22 ∧
      indChar (wreathSubgroup 2 2) (fun _ => 1) 1 = 3) := by
  sorry

end OMA.S_mo_224359
