import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

namespace OMA.S_mo_112224

open CategoryTheory

/-!
# Cohomology of a Fiber Bundle with Fiber H and Base Space BG (MO 112224)

Given discrete groups `G` and `H` (or a group extension `1 → N → Γ → G → 1` modeling the
fibration of classifying spaces `BN → BΓ → BG`) and a commutative coefficient ring `k`
(in particular `k = ℤ`), the cohomology of a fiber bundle `H → E → BG` is governed by
the group cohomology of `G` and `H`:
1. **Borel Construction & Shapiro's Lemma**: For a discrete fiber `H` with monodromy
   `MulAction G H`, the cohomology of each orbit `G • x ≃ G ⧸ G_x` is computed by
   `H^n(G; Coind_{G_x}^G A) ≅ H^n(G_x; A)` via Shapiro's lemma; for a bundle induced by a
   surjective homomorphism `α : G →* H`, the total space reduces to `ker α` (`H^n(ker α; A)`).
2. **Lyndon–Hochschild–Serre (LHS) 5-Term Exact Sequence**: For a group extension
   `1 → N → Γ → Γ/N → 1` (`N.Normal`) and any `k[Γ]`-module `A`, there is a natural
   `(Γ/N)`-action on `H¹(N; A)` and a transgression homomorphism
   `d₂ : H¹(N; A)^(Γ/N) →ₗ[k] H²(Γ/N; A^N)` making
   `0 → H¹(Γ/N; A^N) → H¹(Γ; A) → H¹(N; A)^(Γ/N) → H²(Γ/N; A^N) → H²(Γ; A)`
   exact at every term.
3. **Split Extensions / Semidirect Products**: When `Γ →* Γ/N` admits a group homomorphism
   section `σ : Γ/N →* Γ`, for any `N`-trivial `k[Γ]`-module `A` (including `k = ℤ`),
   `inf_n : H^n(Γ/N; A) → H^n(Γ; A)` is split injective for all `n`, `d₂ = 0`, and
   `H¹(Γ; A)` splits as `H¹(Γ/N; A^N) × H¹(N; A)^(Γ/N)`.
4. **Central Extensions & Schreier Factor Sets**: When `N ≤ Z(Γ)` and `Γ` acts trivially on `A`,
   `H¹(N; A)^(Γ/N)` identifies with `Hom(N, A)` and `d₂(χ)` equals `-χ_*(e(Γ))` in
   `H²(Γ/N; A)`, where `e(Γ)` is the Schreier factor-set 2-cocycle of the extension.
-/

/-- Conjugation action of `γ : Γ` on `1`-cocycles `c ∈ Z¹(N; A)` for a normal subgroup `N ≤ Γ`,
sending `c` to `s ↦ A.ρ γ (c (γ⁻¹ * s * γ))`. -/
noncomputable def conjCocycle {k Γ : Type} [CommRing k] [Group Γ] (A : Rep k Γ)
    (N : Subgroup Γ) [N.Normal] (γ : Γ)
    (c : groupCohomology.cocycles₁ (Rep.res N.subtype A)) :
    groupCohomology.cocycles₁ (Rep.res N.subtype A) :=
  ⟨fun s => A.ρ γ (c ⟨γ⁻¹ * s.1 * γ, Subgroup.Normal.conj_mem' ‹N.Normal› s.1 s.2 γ⟩), by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro s₁ s₂
    have hc := (groupCohomology.mem_cocycles₁_iff c).1 c.2
      ⟨γ⁻¹ * s₁.1 * γ, Subgroup.Normal.conj_mem' ‹N.Normal› s₁.1 s₁.2 γ⟩
      ⟨γ⁻¹ * s₂.1 * γ, Subgroup.Normal.conj_mem' ‹N.Normal› s₂.1 s₂.2 γ⟩
    have hmul : (⟨γ⁻¹ * (s₁.1 * s₂.1) * γ,
        Subgroup.Normal.conj_mem' ‹N.Normal› (s₁.1 * s₂.1) (N.mul_mem s₁.2 s₂.2) γ⟩ : N) =
      ⟨γ⁻¹ * s₁.1 * γ, Subgroup.Normal.conj_mem' ‹N.Normal› s₁.1 s₁.2 γ⟩ *
        ⟨γ⁻¹ * s₂.1 * γ, Subgroup.Normal.conj_mem' ‹N.Normal› s₂.1 s₂.2 γ⟩ := by
      ext; simp [mul_assoc]
    change A.ρ γ (c ⟨γ⁻¹ * (s₁.1 * s₂.1) * γ, _⟩) = _
    rw [hmul, hc, map_add]
    congr 1
    change A.ρ γ (A.ρ (γ⁻¹ * s₁.1 * γ) _) = A.ρ s₁.1 (A.ρ γ _)
    simp only [← Module.End.mul_apply, ← map_mul]
    congr 2
    simp [mul_assoc]⟩

/-- The `Γ`-invariant submodule `H¹(N; A)^(Γ/N) ≤ H¹(N; A)` under the conjugation action
`conjCocycle`. -/
noncomputable def H1Invariants {k Γ : Type} [CommRing k] [Group Γ] (A : Rep k Γ)
    (N : Subgroup Γ) [N.Normal] :
    Submodule k (groupCohomology.H1 (Rep.res N.subtype A)) where
  carrier := { x | ∀ γ : Γ,
    ∃ c : groupCohomology.cocycles₁ (Rep.res N.subtype A),
      (groupCohomology.H1π (Rep.res N.subtype A)).hom c = x ∧
      (groupCohomology.H1π (Rep.res N.subtype A)).hom (conjCocycle A N γ c) = x }
  zero_mem' := fun γ => ⟨0, (groupCohomology.H1π (Rep.res N.subtype A)).hom.map_zero, by
    have h0 : conjCocycle A N γ 0 = 0 := by
      apply groupCohomology.cocycles₁_ext
      intro s
      change A.ρ γ 0 = 0
      exact map_zero (A.ρ γ)
    rw [h0, (groupCohomology.H1π (Rep.res N.subtype A)).hom.map_zero]⟩
  add_mem' {x y} hx hy := by
    intro γ
    rcases hx γ with ⟨c₁, rfl, h₁⟩
    rcases hy γ with ⟨c₂, rfl, h₂⟩
    refine ⟨c₁ + c₂, (groupCohomology.H1π (Rep.res N.subtype A)).hom.map_add c₁ c₂, ?_⟩
    have hadd : conjCocycle A N γ (c₁ + c₂) = conjCocycle A N γ c₁ + conjCocycle A N γ c₂ := by
      apply groupCohomology.cocycles₁_ext
      intro s
      change A.ρ γ (c₁ _ + c₂ _) = A.ρ γ (c₁ _) + A.ρ γ (c₂ _)
      exact map_add (A.ρ γ) _ _
    rw [hadd, (groupCohomology.H1π (Rep.res N.subtype A)).hom.map_add, h₁, h₂]
  smul_mem' r {x} hx := by
    intro γ
    rcases hx γ with ⟨c, rfl, h⟩
    refine ⟨r • c, (groupCohomology.H1π (Rep.res N.subtype A)).hom.map_smul r c, ?_⟩
    have hsm : conjCocycle A N γ (r • c) = r • conjCocycle A N γ c := by
      apply groupCohomology.cocycles₁_ext
      intro s
      change A.ρ γ (r • c _) = r • A.ρ γ (c _)
      exact map_smul (A.ρ γ) r _
    rw [hsm, (groupCohomology.H1π (Rep.res N.subtype A)).hom.map_smul, h]

/-- Inflation homomorphism `H^n(Γ ⧸ N, A^N) → H^n(Γ, A)` in degree `n`. -/
noncomputable def inflationMap {k Γ : Type} [CommRing k] [Group Γ] (A : Rep k Γ)
    (N : Subgroup Γ) [N.Normal] (n : ℕ) :
    groupCohomology (A.quotientToInvariants N) n ⟶ groupCohomology A n :=
  (groupCohomology.infNatTrans k N n).app A

/-- Restriction homomorphism `H¹(Γ, A) → H¹(N, A)`. -/
noncomputable def restrictionMap1 {k Γ : Type} [CommRing k] [Group Γ] (A : Rep k Γ)
    (N : Subgroup Γ) :
    groupCohomology.H1 A ⟶ groupCohomology.H1 (Rep.res N.subtype A) :=
  groupCohomology.map N.subtype (𝟙 _) 1

/-- Schreier factor set `2`-cocycle `f(q₁, q₂) = χ(s(q₁) * s(q₂) * (s(q₁ * q₂))⁻¹)` pushed
forward along a homomorphism `χ : N → V` for a central subgroup `N ≤ Z(Γ)`. -/
noncomputable def schreierPushforwardCocycle {k Γ V : Type} [CommRing k] [Group Γ]
    [AddCommGroup V] [Module k V]
    (N : Subgroup Γ) [N.Normal] (s : Γ ⧸ N → Γ)
    (hs : ∀ q, QuotientGroup.mk' N (s q) = q)
    (χ : N → V) (hχ : ∀ a b : N, χ (a * b) = χ a + χ b)
    (hZ : ∀ n ∈ N, ∀ g : Γ, g * n = n * g) :
    groupCohomology.cocycles₂ (Rep.trivial k (Γ ⧸ N) V) :=
  ⟨fun p => χ ⟨s p.1 * s p.2 * (s (p.1 * p.2))⁻¹, by
      exact (QuotientGroup.eq_one_iff _).mp (by change QuotientGroup.mk' N _ = 1; simp [map_mul, map_inv, hs, mul_assoc])⟩, by
    rw [groupCohomology.mem_cocycles₂_iff]
    intro q₁ q₂ q₃
    change χ ⟨s (q₁ * q₂) * s q₃ * (s (q₁ * q₂ * q₃))⁻¹, _⟩ +
        χ ⟨s q₁ * s q₂ * (s (q₁ * q₂))⁻¹, _⟩ =
      χ ⟨s q₂ * s q₃ * (s (q₂ * q₃))⁻¹, _⟩ +
        χ ⟨s q₁ * s (q₂ * q₃) * (s (q₁ * (q₂ * q₃)))⁻¹, _⟩
    have hz12 : (⟨s q₁ * s q₂ * (s (q₁ * q₂))⁻¹, by
        exact (QuotientGroup.eq_one_iff _).mp (by change QuotientGroup.mk' N _ = 1; simp [map_mul, map_inv, hs, mul_assoc])⟩ : N) *
      ⟨s (q₁ * q₂) * s q₃ * (s (q₁ * q₂ * q₃))⁻¹, by
        exact (QuotientGroup.eq_one_iff _).mp (by change QuotientGroup.mk' N _ = 1; simp [map_mul, map_inv, hs, mul_assoc])⟩ =
      ⟨s q₂ * s q₃ * (s (q₂ * q₃))⁻¹, by
        exact (QuotientGroup.eq_one_iff _).mp (by change QuotientGroup.mk' N _ = 1; simp [map_mul, map_inv, hs, mul_assoc])⟩ *
      ⟨s q₁ * s (q₂ * q₃) * (s (q₁ * (q₂ * q₃)))⁻¹, by
        exact (QuotientGroup.eq_one_iff _).mp (by change QuotientGroup.mk' N _ = 1; simp [map_mul, map_inv, hs, mul_assoc])⟩ := by
      ext
      simp only [Subgroup.coe_mul]
      have hm : s q₂ * s q₃ * (s (q₂ * q₃))⁻¹ ∈ N :=
        (QuotientGroup.eq_one_iff _).mp (by change QuotientGroup.mk' N _ = 1; simp [map_mul, map_inv, hs, mul_assoc])
      have hcomm := hZ _ hm (s q₁)
      calc
        s q₁ * s q₂ * (s (q₁ * q₂))⁻¹ * (s (q₁ * q₂) * s q₃ * (s (q₁ * q₂ * q₃))⁻¹)
            = s q₁ * s q₂ * s q₃ * (s (q₁ * (q₂ * q₃)))⁻¹ := by simp [mul_assoc]
        _ = s q₁ * (s q₂ * s q₃ * (s (q₂ * q₃))⁻¹) * s (q₂ * q₃) * (s (q₁ * (q₂ * q₃)))⁻¹ := by
            simp [mul_assoc]
        _ = s q₂ * s q₃ * (s (q₂ * q₃))⁻¹ * s q₁ * s (q₂ * q₃) * (s (q₁ * (q₂ * q₃)))⁻¹ := by
            rw [hcomm]
        _ = s q₂ * s q₃ * (s (q₂ * q₃))⁻¹ * (s q₁ * s (q₂ * q₃) * (s (q₁ * (q₂ * q₃)))⁻¹) := by
            simp [mul_assoc]
    have heq := congrArg χ hz12
    rw [hχ, hχ] at heq
    rw [add_comm (χ ⟨s (q₁ * q₂) * s q₃ * (s (q₁ * q₂ * q₃))⁻¹, _⟩), ← heq]⟩

/-- Main theorem for MO 112224 (Cohomology of a fiber bundle with fiber `H` and base `BG`):
1. **Discrete Fiber Bundles `H → EG ×_G H → BG` & Shapiro's Lemma**:
   For any discrete `G`-action on `H` and `k[G_x]`-representation `A` (in particular `k = ℤ`),
   Shapiro's lemma identifies `H^n(G; Coind_{G_x}^G A)` with `H^n(G_x; A)` on each orbit
   `G • x ≃ G ⧸ G_x`, and for any surjective group homomorphism `α : G →* H`, the bundle
   `EG ×_α H → BG` reduces to `H^n(ker α; A)` with `G ⧸ ker α ≃* H`.
2. **Lyndon–Hochschild–Serre (LHS) 5-Term Exact Sequence**:
   For any group extension `1 → N → Γ → Γ/N → 1` (`N.Normal`) and `A : Rep k Γ`,
   `restrictionMap1 A N` lands in `H1Invariants A N`, and there exists a `k`-linear
   transgression map `d₂ : H1Invariants A N →ₗ[k] H²(Γ/N; A^N)` making
   `0 → H¹(Γ/N; A^N) → H¹(Γ; A) → H¹(N; A)^(Γ/N) → H²(Γ/N; A^N) → H²(Γ; A)`
   exact at every term.
3. **Split Extensions / Semidirect Products `BN → B(N ⋊ G) → BG`**:
   When `Γ →* Γ/N` has a homomorphism section `σ : Γ/N →* Γ`, for any `N`-trivial `k[Γ]`-module
   `A` (in particular `A = ℤ`), `inflationMap A N n` is split injective for all `n : ℕ`,
   `d₂ = 0`, and `H¹(Γ; A) ≃ₗ[k] H¹(Γ/N; A^N) × H1Invariants A N`.
4. **Central Extensions & Schreier Factor Sets**:
   When `N ≤ Z(Γ)` and `Γ` acts trivially on `A`, `H1Invariants A N` identifies with
   `Hom(N, A)`, and for every `χ : N → A` and section `s : Γ/N → Γ`,
   `d₂(χ) = - [schreierPushforwardCocycle N s hs χ hχ hZ]` in `H²(Γ/N; A)`. -/
theorem main :
    -- (1) Discrete fiber bundles H → EG ×_G H → BG via orbit-stabilizer & Shapiro's lemma
    ((∀ {k G : Type} [CommRing k] [Group G] (S : Subgroup G) (A : Rep k S) (n : ℕ),
        Nonempty (groupCohomology (Rep.coind S.subtype A) n ≅ groupCohomology A n)) ∧
     (∀ {k G H : Type} [CommRing k] [Group G] [MulAction G H] (x : H)
        (A : Rep k (MulAction.stabilizer G x)) (n : ℕ),
        Nonempty (G ⧸ MulAction.stabilizer G x ≃ MulAction.orbit G x) ∧
        Nonempty (groupCohomology (Rep.coind (MulAction.stabilizer G x).subtype A) n ≅
          groupCohomology A n)) ∧
     (∀ {k G H : Type} [CommRing k] [Group G] [Group H] (α : G →* H) (_hα : Function.Surjective α)
        (A : Rep k α.ker) (n : ℕ),
        Nonempty (G ⧸ α.ker ≃* H) ∧
        Nonempty (groupCohomology (Rep.coind α.ker.subtype A) n ≅ groupCohomology A n))) ∧
    -- (2) Lyndon-Hochschild-Serre 5-term exact sequence for 1 → N → Γ → Γ/N → 1
    (∀ {k Γ : Type} [CommRing k] [Group Γ] (N : Subgroup Γ) [N.Normal] (A : Rep k Γ),
      (∀ x : groupCohomology.H1 A,
        (restrictionMap1 A N).hom x ∈ H1Invariants A N) ∧
      (Function.Injective (inflationMap A N 1).hom) ∧
      (∀ x : groupCohomology.H1 A,
        (restrictionMap1 A N).hom x = 0 ↔
          ∃ y : groupCohomology.H1 (A.quotientToInvariants N),
            (inflationMap A N 1).hom y = x) ∧
      (∃ d₂ : H1Invariants A N →ₗ[k] groupCohomology.H2 (A.quotientToInvariants N),
        (∀ z : H1Invariants A N,
          d₂ z = 0 ↔ ∃ x : groupCohomology.H1 A, (restrictionMap1 A N).hom x = z.1) ∧
        (∀ w : groupCohomology.H2 (A.quotientToInvariants N),
          (inflationMap A N 2).hom w = 0 ↔ ∃ z : H1Invariants A N, d₂ z = w) ∧
        -- (3) Split extensions / semidirect products
        (∀ (σ : Γ ⧸ N →* Γ), (QuotientGroup.mk' N).comp σ = MonoidHom.id (Γ ⧸ N) →
          (∀ s : N, A.ρ s.1 = LinearMap.id) →
          (∀ n : ℕ, ∃ r : groupCohomology A n ⟶ groupCohomology (A.quotientToInvariants N) n,
            (inflationMap A N n) ≫ r = 𝟙 (groupCohomology (A.quotientToInvariants N) n)) ∧
          (d₂ = 0) ∧
          Nonempty (groupCohomology.H1 A ≃ₗ[k]
            groupCohomology.H1 (A.quotientToInvariants N) × H1Invariants A N)) ∧
        -- (4) Central extensions N ≤ Z(Γ) and trivial modules (including A = ℤ)
        (∀ (hZ : ∀ n ∈ N, ∀ g : Γ, g * n = n * g)
           (hAtriv : ∀ g : Γ, A.ρ g = LinearMap.id)
           (s : Γ ⧸ N → Γ) (hs : ∀ q, QuotientGroup.mk' N (s q) = q)
           (χ : N → A.V) (hχ : ∀ a b : N, χ (a * b) = χ a + χ b),
          ∃ z : H1Invariants A N,
            z.1 = (groupCohomology.H1π (Rep.res N.subtype A)).hom
              ⟨χ, by
                rw [groupCohomology.mem_cocycles₁_iff]
                intro a b
                change χ (a * b) = A.ρ a.1 (χ b) + χ a
                rw [hAtriv a.1, LinearMap.id_apply, hχ, add_comm]⟩ ∧
            (groupCohomology.map (MonoidHom.id (Γ ⧸ N))
              (Rep.ofHom
                ({ toFun := fun v => v.1
                   map_add' := fun _ _ => rfl
                   map_smul' := fun _ _ => rfl
                   isIntertwining' := fun q => by
                     induction q using QuotientGroup.induction_on with | H γ =>
                     ext v
                     change (A.ρ γ) v.1 = v.1
                     rw [hAtriv, LinearMap.id_apply] } :
                  Representation.IntertwiningMap
                    (MonoidHom.comp ((A.quotientToInvariants N).ρ) (MonoidHom.id (Γ ⧸ N)))
                    (Rep.trivial k (Γ ⧸ N) A.V).ρ)) 2).hom (d₂ z) =
              - (groupCohomology.H2π (Rep.trivial k (Γ ⧸ N) A.V)).hom
                  (schreierPushforwardCocycle N s hs χ hχ hZ)))) := by
  sorry

end OMA.S_mo_112224
