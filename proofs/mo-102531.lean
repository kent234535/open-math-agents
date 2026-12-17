import OMAStatements.S_mo_102531
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

open OMA.S_mo_102531
open Polynomial

namespace OMA.P_mo_102531

/-! ### Part 1: General Divisibility Theorem -/

private lemma index_iInf_comap_dvd_prod {G : Type} [Group G] (ι : Type) [Fintype ι]
    (L : ι → Type) [∀ i, Group (L i)]
    (φ : ∀ i, G →* L i)
    (H : ∀ i, Subgroup (L i)) [∀ i, (H i).Normal] :
    (⨅ i, (H i).comap (φ i)).index ∣ ∏ i : ι, (H i).index := by
  by_cases hfin : ∀ i : ι, Finite (L i ⧸ H i)
  · have : ∀ i : ι, Finite (L i ⧸ H i) := hfin
    let Φ : G →* (∀ i : ι, L i ⧸ H i) :=
      MonoidHom.pi fun i => (QuotientGroup.mk' (H i)).comp (φ i)
    have hker : Φ.ker = ⨅ i, (H i).comap (φ i) := by
      ext g
      simp only [MonoidHom.mem_ker, Subgroup.mem_iInf, Subgroup.mem_comap, Φ, MonoidHom.pi_apply,
        funext_iff, Pi.one_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
    have hcard_eq : (⨅ i, (H i).comap (φ i)).index = Nat.card Φ.range := by
      rw [← hker, Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv
    have hdvd : Nat.card Φ.range ∣ Nat.card (∀ i : ι, L i ⧸ H i) :=
      Subgroup.card_subgroup_dvd_card Φ.range
    rw [hcard_eq]
    have hpi : Nat.card (∀ i : ι, L i ⧸ H i) = ∏ i : ι, (H i).index := by
      rw [Nat.card_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Subgroup.index_eq_card (H i)).symm
    rwa [← hpi]
  · push Not at hfin
    obtain ⟨i₀, hi₀⟩ := hfin
    have : Infinite (L i₀ ⧸ H i₀) := hi₀
    have h0 : (H i₀).index = 0 := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_eq_zero_of_infinite
    have hprod0 : ∏ i : ι, (H i).index = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) h0
    rw [hprod0]
    exact dvd_zero _

/-! ### Part 2: Non-Square Existence and Polynomial Primality -/

private lemma exists_nonsquare {k : Type} [Field k] [Fintype k] (h2 : (2 : k) ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ ∀ r : k, r ^ 2 ≠ c := by
  let sqMap : kˣ → kˣ := fun u => u ^ 2
  have hnot_inj : ¬ Function.Injective sqMap := by
    intro hinj
    have hsq : sqMap (-1 : kˣ) = sqMap (1 : kˣ) := by
      simp [sqMap]
    have heq : (-1 : kˣ) = 1 := hinj hsq
    have heqk : (-1 : k) = 1 := congrArg Units.val heq
    have h20 : (2 : k) = 0 := by
      calc
        (2 : k) = 1 + 1 := by ring
        _ = 1 + (-1) := by rw [heqk]
        _ = 0 := by ring
    exact h2 h20
  have : Finite kˣ := Finite.of_injective Units.val Units.val_injective
  have hnot_surj : ¬ Function.Surjective sqMap := by
    intro hsurj
    exact hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨u, hu⟩ := hnot_surj
  refine ⟨u.val, u.ne_zero, fun r hr => ?_⟩
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hr
    exact u.ne_zero hr.symm
  exact hu (Units.mk0 r hr0) (Units.ext (by simpa [sqMap] using hr))

private lemma primeAtZero_isPrime (k : Type) [Field k] : (primeAtZero k).IsPrime := by
  rw [primeAtZero, Ideal.span_singleton_prime Polynomial.X_ne_zero]
  exact Polynomial.prime_X

private lemma primeAtOne_isPrime (k : Type) [Field k] : (primeAtOne k).IsPrime := by
  have hne : (Polynomial.X - 1 : Polynomial k) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp at h0
  rw [primeAtOne, Ideal.span_singleton_prime hne]
  have hirr : Irreducible (Polynomial.X - Polynomial.C (1 : k)) :=
    Polynomial.irreducible_X_sub_C (1 : k)
  simpa using UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

private lemma primeAtZero_ne_primeAtOne (k : Type) [Field k] :
    primeAtZero k ≠ primeAtOne k := by
  intro heq
  have hmem : (Polynomial.X - 1 : Polynomial k) ∈ primeAtZero k := by
    rw [heq, primeAtOne]
    exact Ideal.subset_span rfl
  rw [primeAtZero, Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have h0 := congrArg (Polynomial.eval 0) hq
  simp at h0

private lemma poly_d_mem_maximalIdeal_atZero {k : Type} [Field k] (c : k) :
    let _ : (primeAtZero k).IsPrime := primeAtZero_isPrime k
    algebraMap (Polynomial k) (Localization.AtPrime (primeAtZero k))
        (Polynomial.C c * Polynomial.X * (Polynomial.X - 1)) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtZero k)) := by
  let _ : (primeAtZero k).IsPrime := primeAtZero_isPrime k
  rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (primeAtZero k)]
  rw [primeAtZero, Ideal.mem_span_singleton]
  exact ⟨Polynomial.C c * (Polynomial.X - 1), by ring⟩

private lemma poly_d_mem_maximalIdeal_atOne {k : Type} [Field k] (c : k) :
    let _ : (primeAtOne k).IsPrime := primeAtOne_isPrime k
    algebraMap (Polynomial k) (Localization.AtPrime (primeAtOne k))
        (Polynomial.C c * Polynomial.X * (Polynomial.X - 1)) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtOne k)) := by
  let _ : (primeAtOne k).IsPrime := primeAtOne_isPrime k
  rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (primeAtOne k)]
  rw [primeAtOne, Ideal.mem_span_singleton]
  exact ⟨Polynomial.C c * Polynomial.X, by ring⟩

/-! ### Part 3: Global Gluing Identity for `NormTorus` -/

private lemma mem_range_algebraMap_of_forall_atPrime {k : Type} [Field k]
    (u : FractionRing (Polynomial k))
    (hloc : ∀ (p : Ideal (Polynomial k)) [p.IsPrime], p ≠ ⊥ →
      ∃ w : Localization.AtPrime p, atPrimeToFrac p w = u) :
    ∃ f : Polynomial k, algebraMap (Polynomial k) (FractionRing (Polynomial k)) f = u := by
  obtain ⟨⟨a, b⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial k)) u
  have hb0 : (b : Polynomial k) ≠ 0 := nonZeroDivisors.ne_zero b.2
  let I : Ideal (Polynomial k) :=
    { carrier := {r | (b : Polynomial k) ∣ r * a}
      add_mem' := fun {r₁ r₂} h₁ h₂ => by
        rw [Set.mem_ofPred_eq, add_mul]
        exact dvd_add h₁ h₂
      zero_mem' := by
        rw [Set.mem_ofPred_eq, zero_mul]
        exact dvd_zero _
      smul_mem' := fun c {r} hr => by
        rw [Set.mem_ofPred_eq, smul_eq_mul, mul_assoc]
        exact dvd_mul_of_dvd_right hr c }
  have hI_top : I = ⊤ := by
    by_contra hne
    obtain ⟨p, hp_max, hIp⟩ := Ideal.exists_le_maximal I hne
    have : p.IsPrime := hp_max.isPrime
    have hb_mem : (b : Polynomial k) ∈ I := dvd_mul_right _ _
    have hp_ne_bot : p ≠ ⊥ := by
      intro hbot
      have : (b : Polynomial k) ∈ (⊥ : Ideal (Polynomial k)) := hbot ▸ hIp hb_mem
      exact hb0 (Ideal.mem_bot.mp this)
    obtain ⟨w, hw⟩ := hloc p hp_ne_bot
    obtain ⟨⟨a', s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl w
    have hs0 : (s : Polynomial k) ≠ 0 := fun h0 => s.2 (h0 ▸ p.zero_mem)
    have hs_nz : (s : Polynomial k) ∈ nonZeroDivisors (Polynomial k) :=
      mem_nonZeroDivisors_of_ne_zero hs0
    have hmap : atPrimeToFrac p (IsLocalization.mk' (Localization.AtPrime p) a' s) =
        IsLocalization.mk' (FractionRing (Polynomial k)) a' ⟨s, hs_nz⟩ := by
      rw [IsLocalization.eq_mk'_iff_mul_eq]
      have hspec := IsLocalization.mk'_spec' (Localization.AtPrime p) a' s
      have hcongr := congrArg (atPrimeToFrac p) hspec
      rw [map_mul, AlgHom.commutes, AlgHom.commutes] at hcongr
      simpa [mul_comm] using hcongr
    rw [hmap] at hw
    have heq := (IsLocalization.mk'_eq_iff_eq (M := nonZeroDivisors (Polynomial k))).mp hw
    have heq' : (b : Polynomial k) * a' = (s : Polynomial k) * a :=
      IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)) heq
    have hs_mem_I : (s : Polynomial k) ∈ I := ⟨a', heq'.symm⟩
    exact s.2 (hIp hs_mem_I)
  have h1 : (1 : Polynomial k) ∈ I := hI_top ▸ Submodule.mem_top
  rw [show (1 : Polynomial k) ∈ I ↔ (b : Polynomial k) ∣ 1 * a from Iff.rfl, one_mul] at h1
  obtain ⟨f, hf⟩ := h1
  refine ⟨f, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_comm, ← hf]

private lemma normTorus_gluing {k : Type} [Field k] (d : Polynomial k)
    (z : NormTorus d (FractionRing (Polynomial k)))
    (hloc : ∀ (p : Ideal (Polynomial k)) [p.IsPrime], p ≠ ⊥ →
      ∃ w : NormTorus d (Localization.AtPrime p),
        NormTorus.map (atPrimeToFrac p) w = z) :
    ∃ a : NormTorus d (Polynomial k),
      NormTorus.map (Algebra.ofId (Polynomial k) (FractionRing (Polynomial k))) a = z := by
  obtain ⟨x₀, hx₀⟩ := mem_range_algebraMap_of_forall_atPrime z.x fun p _ hp => by
    obtain ⟨w, hw⟩ := hloc p hp
    exact ⟨w.x, congrArg NormTorus.x hw⟩
  obtain ⟨y₀, hy₀⟩ := mem_range_algebraMap_of_forall_atPrime z.y fun p _ hp => by
    obtain ⟨w, hw⟩ := hloc p hp
    exact ⟨w.y, congrArg NormTorus.y hw⟩
  have hnorm : x₀ ^ 2 - algebraMap (Polynomial k) (Polynomial k) d * y₀ ^ 2 = 1 := by
    apply IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))
    simp only [Algebra.algebraMap_self, RingHom.id_apply, map_sub, map_pow, map_mul, map_one,
      hx₀, hy₀]
    exact z.norm_eq_one
  refine ⟨⟨x₀, y₀, hnorm⟩, ?_⟩
  cases z with
  | mk zx zy zh =>
    dsimp only at hx₀ hy₀
    change (⟨algebraMap (Polynomial k) (FractionRing (Polynomial k)) x₀,
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) y₀, _⟩ :
        NormTorus d (FractionRing (Polynomial k))) = ⟨zx, zy, zh⟩
    congr 1

/-! ### Part 4: Index 2 Helper and Local/Global Index Computations -/

private lemma index_eq_two_of_two_cosets {G : Type} [CommGroup G] (H : Subgroup G) (g : G)
    (hg_not : g ∉ H) (hcover : ∀ a : G, a ∈ H ∨ g * a ∈ H) (hg_sq : g * g = 1) :
    H.index = 2 := by
  rw [Subgroup.index_eq_card]
  let f : Bool → G ⧸ H := fun b => if b then (g : G ⧸ H) else 1
  have hne : (g : G ⧸ H) ≠ 1 := by
    intro h
    exact hg_not ((QuotientGroup.eq_one_iff g).mp h)
  have hbij : Function.Bijective f := by
    constructor
    · intro b₁ b₂ h
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd h.symm hne
      · exact absurd h hne
      · rfl
    · intro q
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      rcases hcover a with ha | hga
      · exact ⟨false, ((QuotientGroup.eq_one_iff a).mpr ha).symm⟩
      · refine ⟨true, ?_⟩
        change (g : G ⧸ H) = (a : G ⧸ H)
        rw [QuotientGroup.eq]
        have hinv : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg_sq
        rwa [hinv]
  have heq : Nat.card (G ⧸ H) = Nat.card Bool :=
    (Nat.card_congr (Equiv.ofBijective f hbij)).symm
  simpa using heq

private lemma two_not_mem_maximalIdeal_atPrime {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    (p : Ideal (Polynomial k)) [p.IsPrime] :
    (2 : Localization.AtPrime p) ∉ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  have hu_k : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr h2
  have hu_p : IsUnit (2 : Polynomial k) := by
    have : (2 : Polynomial k) = Polynomial.C (2 : k) := (map_ofNat Polynomial.C 2).symm
    rw [this]
    exact hu_k.map Polynomial.C
  have hu_loc : IsUnit (2 : Localization.AtPrime p) := by
    have : (2 : Localization.AtPrime p) =
        algebraMap (Polynomial k) (Localization.AtPrime p) 2 :=
      (map_ofNat (algebraMap (Polynomial k) (Localization.AtPrime p)) 2).symm
    rw [this]
    exact hu_p.map _
  exact (IsLocalRing.mem_maximalIdeal _).not.mpr (not_not.mpr hu_loc)

private lemma localIdentityComponent_index_eq_two {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    (d : Polynomial k) (p : Ideal (Polynomial k)) [p.IsPrime]
    (hd : algebraMap (Polynomial k) (Localization.AtPrime p) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p)) :
    (localIdentityComponent d p hd).index = 2 := by
  let negOne : NormTorus d (Localization.AtPrime p) := ⟨-1, 0, by simp⟩
  have hneg_sq : negOne * negOne = 1 := by
    change (⟨(-1) * (-1) + algebraMap (Polynomial k) (Localization.AtPrime p) d * 0 * 0,
      (-1) * 0 + 0 * (-1), _⟩ : NormTorus d (Localization.AtPrime p)) = ⟨1, 0, _⟩
    congr 1 <;> ring
  have hneg_not : negOne ∉ localIdentityComponent d p hd := by
    intro hmem
    change (-1 : Localization.AtPrime p) - 1 ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) at hmem
    have h2mem : (2 : Localization.AtPrime p) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
      have : (2 : Localization.AtPrime p) = -((-1 : Localization.AtPrime p) - 1) := by ring
      rw [this]
      exact Submodule.neg_mem _ hmem
    exact two_not_mem_maximalIdeal_atPrime h2 p h2mem
  refine index_eq_two_of_two_cosets (localIdentityComponent d p hd) negOne hneg_not ?_ hneg_sq
  intro a
  have hprod : (a.x - 1) * (a.x + 1) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
    have heq : (a.x - 1) * (a.x + 1) =
        algebraMap (Polynomial k) (Localization.AtPrime p) d * a.y ^ 2 := by
      have h := a.norm_eq_one
      calc
        (a.x - 1) * (a.x + 1) = a.x ^ 2 - 1 := by ring
        _ = a.x ^ 2 - (a.x ^ 2 - algebraMap (Polynomial k) (Localization.AtPrime p) d * a.y ^ 2) := by
          rw [h]
        _ = algebraMap (Polynomial k) (Localization.AtPrime p) d * a.y ^ 2 := by ring
    rw [heq]
    exact Ideal.mul_mem_right _ _ hd
  have hm_prime : (IsLocalRing.maximalIdeal (Localization.AtPrime p)).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal _).isPrime
  rcases hm_prime.mem_or_mem hprod with hminus | hplus
  · left
    exact hminus
  · right
    change (-1) * a.x + algebraMap (Polynomial k) (Localization.AtPrime p) d * 0 * a.y - 1 ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p)
    have heq : (-1) * a.x + algebraMap (Polynomial k) (Localization.AtPrime p) d * 0 * a.y - 1 =
        -(a.x + 1) := by ring
    rw [heq]
    exact Submodule.neg_mem _ hplus

private lemma normTorus_poly_eq_one_or_negOne {k : Type} [Field k] {c : k}
    (hc0 : c ≠ 0) (hnsq : ∀ r : k, r ^ 2 ≠ c)
    (a : NormTorus (Polynomial.C c * Polynomial.X * (Polynomial.X - 1)) (Polynomial k)) :
    a = 1 ∨ a = ⟨-1, 0, by simp⟩ := by
  let d : Polynomial k := Polynomial.C c * Polynomial.X * (Polynomial.X - 1)
  have hd_eq : d = Polynomial.C c * Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X := by
    dsimp only [d]; ring
  have hd_deg : d.natDegree = 2 := by
    have h1 : (Polynomial.C c * Polynomial.X ^ 2 : Polynomial k).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.C c * Polynomial.X : Polynomial k).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_X]
    have hlt : (Polynomial.C c * Polynomial.X : Polynomial k).degree <
        (Polynomial.C c * Polynomial.X ^ 2 : Polynomial k).degree := by
      rw [Polynomial.degree_eq_natDegree (by
            intro h
            have := congrArg (Polynomial.coeff · 1) h
            simp [hc0] at this),
          Polynomial.degree_eq_natDegree (by
            intro h
            have := congrArg (Polynomial.coeff · 2) h
            simp [hc0] at this), h1, h2]
      exact WithBot.coe_lt_coe.mpr (by decide)
    rw [hd_eq, sub_eq_add_neg]
    have hlt' : (-(Polynomial.C c * Polynomial.X) : Polynomial k).degree <
        (Polynomial.C c * Polynomial.X ^ 2 : Polynomial k).degree := by
      rwa [Polynomial.degree_neg]
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt', h1]
  have hd_lc : d.leadingCoeff = c := by
    have h1 : (Polynomial.C c * Polynomial.X ^ 2 : Polynomial k).leadingCoeff = c := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow,
        mul_one]
    have hdeg1 : (Polynomial.C c * Polynomial.X ^ 2 : Polynomial k).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_X_pow]
    have hdeg2 : (Polynomial.C c * Polynomial.X : Polynomial k).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_X]
    have hlt' : (-(Polynomial.C c * Polynomial.X) : Polynomial k).degree <
        (Polynomial.C c * Polynomial.X ^ 2 : Polynomial k).degree := by
      rw [Polynomial.degree_neg,
          Polynomial.degree_eq_natDegree (by
            intro h
            have := congrArg (Polynomial.coeff · 1) h
            simp [hc0] at this),
          Polynomial.degree_eq_natDegree (by
            intro h
            have := congrArg (Polynomial.coeff · 2) h
            simp [hc0] at this), hdeg1, hdeg2]
      exact WithBot.coe_lt_coe.mpr (by decide)
    rw [hd_eq, sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt' hlt', h1]
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hd_lc
    exact hc0 hd_lc.symm
  have hy0 : a.y = 0 := by
    by_contra hy_ne
    have hdy_ne : d * a.y ^ 2 ≠ 0 := mul_ne_zero hd_ne (pow_ne_zero 2 hy_ne)
    have hdy_deg : (d * a.y ^ 2).natDegree = 2 + 2 * a.y.natDegree := by
      rw [Polynomial.natDegree_mul hd_ne (pow_ne_zero 2 hy_ne), hd_deg,
        Polynomial.natDegree_pow]
    have hlt1 : (1 : Polynomial k).degree < (d * a.y ^ 2).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hdy_ne, hdy_deg]
      exact WithBot.coe_lt_coe.mpr (show 0 < 2 + 2 * a.y.natDegree by omega)
    have hx2_eq : a.x ^ 2 = d * a.y ^ 2 + 1 := by
      have h := a.norm_eq_one
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
      calc
        a.x ^ 2 = (a.x ^ 2 - d * a.y ^ 2) + d * a.y ^ 2 := by ring
        _ = 1 + d * a.y ^ 2 := by rw [h]
        _ = d * a.y ^ 2 + 1 := by ring
    have hlc_eq : (a.x ^ 2).leadingCoeff = (d * a.y ^ 2).leadingCoeff := by
      rw [hx2_eq, Polynomial.leadingCoeff_add_of_degree_lt' hlt1]
    rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, hd_lc,
      Polynomial.leadingCoeff_pow] at hlc_eq
    have hylc_ne : a.y.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hy_ne
    refine hnsq (a.x.leadingCoeff / a.y.leadingCoeff) ?_
    rw [div_pow, hlc_eq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hylc_ne)]
  have hx2 : a.x ^ 2 = 1 := by
    have h := a.norm_eq_one
    rw [hy0, zero_pow two_ne_zero, mul_zero, sub_zero] at h
    exact h
  have hfac : (a.x - 1) * (a.x + 1) = 0 := by
    calc
      (a.x - 1) * (a.x + 1) = a.x ^ 2 - 1 := by ring
      _ = 1 - 1 := by rw [hx2]
      _ = 0 := sub_self 1
  rcases mul_eq_zero.mp hfac with hx1 | hxm1
  · left
    have hx : a.x = 1 := sub_eq_zero.mp hx1
    cases a with
    | mk x y h =>
      dsimp only at hx hy0
      change (⟨x, y, h⟩ : NormTorus d (Polynomial k)) = ⟨1, 0, _⟩
      congr 1
  · right
    have hx : a.x = -1 := eq_neg_of_add_eq_zero_left hxm1
    cases a with
    | mk x y h =>
      dsimp only at hx hy0
      change (⟨x, y, h⟩ : NormTorus d (Polynomial k)) = ⟨-1, 0, _⟩
      congr 1

private lemma counterexample_main (k : Type) [Field k] [Fintype k] (h2 : (2 : k) ≠ 0) :
    ∃ (c : k), c ≠ 0 ∧
      let d : Polynomial k := Polynomial.C c * Polynomial.X * (Polynomial.X - 1)
      ∃ (_ : (primeAtZero k).IsPrime) (_ : (primeAtOne k).IsPrime)
        (hd1 : algebraMap (Polynomial k) (Localization.AtPrime (primeAtZero k)) d ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtZero k)))
        (hd2 : algebraMap (Polynomial k) (Localization.AtPrime (primeAtOne k)) d ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtOne k))),
        primeAtZero k ≠ primeAtOne k ∧
        (∀ z : NormTorus d (FractionRing (Polynomial k)),
          (∀ (p : Ideal (Polynomial k)) [p.IsPrime], p ≠ ⊥ →
            ∃ w : NormTorus d (Localization.AtPrime p),
              NormTorus.map (atPrimeToFrac p) w = z) →
          ∃ a : NormTorus d (Polynomial k),
            NormTorus.map (Algebra.ofId (Polynomial k) (FractionRing (Polynomial k))) a = z) ∧
        let loc1 := NormTorus.map
          (Algebra.ofId (Polynomial k) (Localization.AtPrime (primeAtZero k)))
        let loc2 := NormTorus.map
          (Algebra.ofId (Polynomial k) (Localization.AtPrime (primeAtOne k)))
        let H1 := localIdentityComponent d (primeAtZero k) hd1
        let H2 := localIdentityComponent d (primeAtOne k) hd2
        let G0 := H1.comap loc1 ⊓ H2.comap loc2
        H1.index = 2 ∧
        H2.index = 2 ∧
        G0.index = 2 ∧
        G0.index ≠ H1.index * H2.index := by
  obtain ⟨c, hc0, hnsq⟩ := exists_nonsquare h2
  let d : Polynomial k := Polynomial.C c * Polynomial.X * (Polynomial.X - 1)
  have hp1 : (primeAtZero k).IsPrime := primeAtZero_isPrime k
  have hp2 : (primeAtOne k).IsPrime := primeAtOne_isPrime k
  have hd1 : algebraMap (Polynomial k) (Localization.AtPrime (primeAtZero k)) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtZero k)) :=
    poly_d_mem_maximalIdeal_atZero c
  have hd2 : algebraMap (Polynomial k) (Localization.AtPrime (primeAtOne k)) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtOne k)) :=
    poly_d_mem_maximalIdeal_atOne c
  refine ⟨c, hc0, hp1, hp2, hd1, hd2, primeAtZero_ne_primeAtOne k, normTorus_gluing d, ?_⟩
  dsimp only
  let loc1 := NormTorus.map (d := d)
    (Algebra.ofId (Polynomial k) (Localization.AtPrime (primeAtZero k)))
  let loc2 := NormTorus.map (d := d)
    (Algebra.ofId (Polynomial k) (Localization.AtPrime (primeAtOne k)))
  let H1 := localIdentityComponent d (primeAtZero k) hd1
  let H2 := localIdentityComponent d (primeAtOne k) hd2
  let G0 := H1.comap loc1 ⊓ H2.comap loc2
  have hH1 : H1.index = 2 := localIdentityComponent_index_eq_two h2 d (primeAtZero k) hd1
  have hH2 : H2.index = 2 := localIdentityComponent_index_eq_two h2 d (primeAtOne k) hd2
  have hG0 : G0.index = 2 := by
    let negOne : NormTorus d (Polynomial k) := ⟨-1, 0, by simp⟩
    have hneg_sq : negOne * negOne = 1 := by
      change (⟨(-1) * (-1) + algebraMap (Polynomial k) (Polynomial k) d * 0 * 0,
        (-1) * 0 + 0 * (-1), _⟩ : NormTorus d (Polynomial k)) = ⟨1, 0, _⟩
      congr 1 <;> ring
    have hneg_not : negOne ∉ G0 := by
      intro hmem
      have h1 : loc1 negOne ∈ H1 := hmem.1
      change (algebraMap (Polynomial k) (Localization.AtPrime (primeAtZero k)) (-1) - 1) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtZero k)) at h1
      rw [map_neg, map_one] at h1
      have h2mem : (2 : Localization.AtPrime (primeAtZero k)) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtZero k)) := by
        have : (2 : Localization.AtPrime (primeAtZero k)) = -((-1) - 1) := by ring
        rw [this]
        exact Submodule.neg_mem _ h1
      exact two_not_mem_maximalIdeal_atPrime h2 (primeAtZero k) h2mem
    refine index_eq_two_of_two_cosets G0 negOne hneg_not ?_ hneg_sq
    intro a
    rcases normTorus_poly_eq_one_or_negOne hc0 hnsq a with rfl | rfl
    · left
      exact G0.one_mem
    · right
      rw [hneg_sq]
      exact G0.one_mem
  refine ⟨hH1, hH2, hG0, ?_⟩
  rw [hG0, hH1, hH2]
  decide

end OMA.P_mo_102531

theorem OMA.solution : type_of% @OMA.S_mo_102531.main := by
  open OMA.P_mo_102531 in
  exact ⟨fun _ _ ι _ L _ φ H _ => index_iInf_comap_dvd_prod ι L φ H,
    fun k _ _ h2 => counterexample_main k h2⟩
