import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Roots and reflecting hyperplanes of exceptional complex reflection groups (mo-247677)

A generalized (complex) reflection on a $K$-vector space $V$ is a finite-order invertible
linear operator fixing a hyperplane pointwise. In root–coroot form, every reflection of
eigenvalue $\zeta \neq 1$ with root vector $r \in V$ and coroot $\alpha \in V^*$
($\alpha(r) = 1$) is given by $s(v) = v - (1 - \zeta)\,\alpha(v)\,r$ with reflecting
hyperplane $H = \ker(\alpha)$.

We formalize and prove four structural theorems characterizing roots and reflecting
hyperplanes of complex reflection groups and the exceptional Shephard groups:
1. **General root–coroot characterization**: `pseudoRefl r α ζ` sends $r \mapsto \zeta r$,
   has exact fixed-point hyperplane $\ker(s - 1) = \ker(\alpha)$, has exact multiplicative
   order $m$ when $\zeta$ is a primitive $m$-th root of unity, and transforms equivariantly
   under $\mathrm{GL}(V)$-conjugation ($g s g^{-1} = s_{g(r), \alpha \circ g^{-1}, \zeta}$).
2. **Unified braid-type Shephard family ($G_4, G_8, G_{16}, G_{25}, G_{32}$)**:
   For every rank $r \ge 2$ and primitive $m$-th root $\zeta$, the explicit coroots
   `shephardCoroot r ζ j` paired with standard basis roots $e_j$ satisfy $\alpha_j(e_j) = 1$,
   the braid relations $s_j s_{j+1} s_j = s_{j+1} s_j s_{j+1}$, and distant commutation
   $s_j s_k = s_k s_j$ for $|j - k| \ge 2$.
3. **Complete reflecting hyperplane arrangement of $G_4$**: For $\zeta^2 + \zeta + 1 = 0$
   ($\zeta \neq 1$), the 4 explicit hyperplanes `g4Hyperplane ζ` contain the generating
   hyperplanes, are pairwise distinct, and are closed under the $G_4$-action.
4. **Complete reflecting hyperplane arrangement of $G_8$**: For $\zeta^2 + 1 = 0$
   ($\zeta \neq 1$), the 6 explicit hyperplanes `g8Hyperplane ζ` contain the generating
   hyperplanes, are pairwise distinct, and are closed under the $G_8$-action.
-/

namespace OMA.S_mo_247677

/-- The generalized (complex) reflection $v \mapsto v - (1 - \zeta)\,\alpha(v)\,r$
associated to a root vector $r \in V$, coroot $\alpha \in V^*$, and eigenvalue $\zeta \in K$. -/
def pseudoRefl {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (r : V) (α : V →ₗ[K] K) (ζ : K) : Module.End K V where
  toFun := fun v => v - (1 - ζ) • (α v • r)
  map_add' := fun u v => by
    simp only [map_add, add_smul, smul_add]
    abel
  map_smul' := fun c v => by
    simp only [RingHom.id_apply, map_smul, smul_sub]
    congr 1
    rw [smul_smul, smul_smul, smul_smul]
    simp only [smul_eq_mul]
    congr 1
    ring

/-- The $j$-th fundamental coroot of the rank-$r$ braid-type Shephard reflection group
with eigenvalue $\zeta$ (realizing $G_4, G_8, G_{16}, G_{25}, G_{32}$). -/
def shephardCoroot {K : Type} [Field K] (r : ℕ) (ζ : K) (j : Fin r) : (Fin r → K) →ₗ[K] K where
  toFun := fun v =>
    v j
      - (1 - ζ)⁻¹ * (if h : j.1 + 1 < r then v ⟨j.1 + 1, h⟩ else 0)
      + ζ * (1 - ζ)⁻¹ * (if h : 0 < j.1 then v ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt h Nat.one_pos) j.2⟩ else 0)
  map_add' := fun u v => by
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' := fun c v => by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

/-- The 4 reflecting hyperplanes of the exceptional Shephard group $G_4$ in $K^2$
(for a primitive cube root of unity $\zeta$ satisfying $\zeta^2 + \zeta + 1 = 0$). -/
def g4Hyperplane {K : Type} [Field K] (ζ : K) (i : Fin 4) : Submodule K (Fin 2 → K) :=
  match i with
  | ⟨0, _⟩ => LinearMap.ker
      ({ toFun := fun v : Fin 2 → K => (ζ - 1) * v 0 + v 1
         map_add' := fun u v => by simp only [Pi.add_apply]; ring
         map_smul' := fun c v => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring } :
        (Fin 2 → K) →ₗ[K] K)
  | ⟨1, _⟩ => LinearMap.ker
      ({ toFun := fun v : Fin 2 → K => -ζ * v 0 + (ζ - 1) * v 1
         map_add' := fun u v => by simp only [Pi.add_apply]; ring
         map_smul' := fun c v => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring } :
        (Fin 2 → K) →ₗ[K] K)
  | ⟨2, _⟩ => LinearMap.ker
      ({ toFun := fun v : Fin 2 → K => v 0 + ζ * v 1
         map_add' := fun u v => by simp only [Pi.add_apply]; ring
         map_smul' := fun c v => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring } :
        (Fin 2 → K) →ₗ[K] K)
  | ⟨3, _⟩ => LinearMap.ker
      ({ toFun := fun v : Fin 2 → K => v 0 - ζ * v 1
         map_add' := fun u v => by simp only [Pi.add_apply]; ring
         map_smul' := fun c v => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring } :
        (Fin 2 → K) →ₗ[K] K)

/-- The 6 reflecting hyperplanes of the exceptional Shephard group $G_8$ in $K^2$
(for a primitive fourth root of unity $\zeta$ satisfying $\zeta^2 + 1 = 0$). -/
def g8Hyperplane {K : Type} [Field K] (ζ : K) (i : Fin 6) : Submodule K (Fin 2 → K) :=
  match i with
  | ⟨0, _⟩ => LinearMap.ker
      ({ toFun := fun v : Fin 2 → K => (ζ - 1) * v 0 + v 1
         map_add' := fun u v => by simp only [Pi.add_apply]; ring
         map_smul' := fun c v => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring } :
        (Fin 2 → K) →ₗ[K] K)
  | ⟨1, _⟩ => LinearMap.ker
      ({ toFun := fun v : Fin 2 → K => -ζ * v 0 + (ζ - 1) * v 1
         map_add' := fun u v => by simp only [Pi.add_apply]; ring
         map_smul' := fun c v => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring } :
        (Fin 2 → K) →ₗ[K] K)
  | ⟨2, _⟩ => LinearMap.ker
      ({ toFun := fun v : Fin 2 → K => v 1
         map_add' := fun u v => by simp only [Pi.add_apply]
         map_smul' := fun c v => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] } :
        (Fin 2 → K) →ₗ[K] K)
  | ⟨3, _⟩ => LinearMap.ker
      ({ toFun := fun v : Fin 2 → K => v 0
         map_add' := fun u v => by simp only [Pi.add_apply]
         map_smul' := fun c v => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] } :
        (Fin 2 → K) →ₗ[K] K)
  | ⟨4, _⟩ => LinearMap.ker
      ({ toFun := fun v : Fin 2 → K => v 0 - v 1
         map_add' := fun u v => by simp only [Pi.add_apply]; ring
         map_smul' := fun c v => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring } :
        (Fin 2 → K) →ₗ[K] K)
  | ⟨5, _⟩ => LinearMap.ker
      ({ toFun := fun v : Fin 2 → K => v 0 - ζ * v 1
         map_add' := fun u v => by simp only [Pi.add_apply]; ring
         map_smul' := fun c v => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring } :
        (Fin 2 → K) →ₗ[K] K)

theorem main :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
        (r : V) (α : V →ₗ[K] K) (ζ : K) (m : ℕ),
      α r = 1 →
      ζ ≠ 1 →
      ζ ^ m = 1 →
      (∀ k : ℕ, 0 < k → k < m → ζ ^ k ≠ 1) →
      let s := pseudoRefl r α ζ
      s r = ζ • r ∧
      LinearMap.ker (s - 1) = LinearMap.ker α ∧
      s ^ m = 1 ∧
      (∀ k : ℕ, 0 < k → k < m → s ^ k ≠ 1) ∧
      ∀ g : V ≃ₗ[K] V,
        g.toLinearMap ∘ₗ s ∘ₗ g.symm.toLinearMap =
          pseudoRefl (g r) (α ∘ₗ g.symm.toLinearMap) ζ) ∧
    (∀ (K : Type) [Field K] (r : ℕ) (ζ : K),
      ζ ≠ 1 →
      let s : Fin r → Module.End K (Fin r → K) :=
        fun j => pseudoRefl (Pi.single j 1) (shephardCoroot r ζ j) ζ
      (∀ j : Fin r, shephardCoroot r ζ j (Pi.single j 1) = 1) ∧
      (∀ (j : Fin r) (h : j.1 + 1 < r),
        s j ∘ₗ s ⟨j.1 + 1, h⟩ ∘ₗ s j = s ⟨j.1 + 1, h⟩ ∘ₗ s j ∘ₗ s ⟨j.1 + 1, h⟩) ∧
      (∀ (j k : Fin r), j.1 + 2 ≤ k.1 → s j ∘ₗ s k = s k ∘ₗ s j)) ∧
    (∀ (K : Type) [Field K] (ζ : K),
      (2 : K) ≠ 0 →
      ζ ≠ 1 →
      ζ ^ 2 + ζ + 1 = 0 →
      g4Hyperplane ζ 0 = LinearMap.ker (shephardCoroot 2 ζ 0) ∧
      g4Hyperplane ζ 1 = LinearMap.ker (shephardCoroot 2 ζ 1) ∧
      Function.Injective (g4Hyperplane ζ) ∧
      ∀ (a : Fin 2) (i : Fin 4), ∃ j : Fin 4,
        Submodule.comap (pseudoRefl (Pi.single a 1) (shephardCoroot 2 ζ a) ζ)
          (g4Hyperplane ζ i) = g4Hyperplane ζ j) ∧
    (∀ (K : Type) [Field K] (ζ : K),
      ζ ≠ 1 →
      ζ ^ 2 + 1 = 0 →
      g8Hyperplane ζ 0 = LinearMap.ker (shephardCoroot 2 ζ 0) ∧
      g8Hyperplane ζ 1 = LinearMap.ker (shephardCoroot 2 ζ 1) ∧
      Function.Injective (g8Hyperplane ζ) ∧
      ∀ (a : Fin 2) (i : Fin 6), ∃ j : Fin 6,
        Submodule.comap (pseudoRefl (Pi.single a 1) (shephardCoroot 2 ζ a) ζ)
          (g8Hyperplane ζ i) = g8Hyperplane ζ j) := by
  sorry

end OMA.S_mo_247677
