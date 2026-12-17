import OMAStatements.S_mo_427555
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Proof of MathOverflow 427555: Fundamental Group and Prime Spectrum of Adele Rings

We prove `OMA.S_mo_427555.main` in four sections:
1. Indicator idempotents in a cofinite restricted product of fields `Πʳ i, [F i, O i]`,
   classification of all idempotents, and local evaluation surjectivity / maximal kernels.
2. Order isomorphism `Set ι ≃o Clopens (PrimeSpectrum A)`, disconnectedness when `Nontrivial ι`,
   and clopen singleton isolation of each local-field prime `ker (ev_v)`.
3. Rank-variation obstruction showing that for `Nontrivial ι`, the clopen-split finite étale
   algebra `SplitCover e` is not isomorphic as an `A`-module to `Fin n → A` for any `n : ℕ`.
4. Specialization to `IsDedekindDomain.FiniteAdeleRing R K` and assembly of `OMA.solution`.
-/

namespace OMA.P_mo_427555

open scoped RestrictedProduct
open OMA.S_mo_427555

/-! ## Section 1: Indicator Idempotents and Local Evaluation Homomorphisms -/

private noncomputable def indElem {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) (T : Set ι) : Πʳ i, [F i, O i] :=
  ⟨fun i => by classical exact if i ∈ T then (1 : F i) else 0,
   Filter.Eventually.of_forall fun i => by
     classical
     dsimp only
     split_ifs
     · exact one_mem (O i)
     · exact zero_mem (O i)⟩

private lemma indElem_apply_mem {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) {T : Set ι} {i : ι} (hi : i ∈ T) :
    (indElem F O T : Πʳ i, [F i, O i]) i = 1 := by
  classical
  change (if i ∈ T then (1 : F i) else 0) = 1
  rw [if_pos hi]

private lemma indElem_apply_not_mem {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) {T : Set ι} {i : ι} (hi : i ∉ T) :
    (indElem F O T : Πʳ i, [F i, O i]) i = 0 := by
  classical
  change (if i ∈ T then (1 : F i) else 0) = 0
  rw [if_neg hi]

private lemma indElem_isIdempotent {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) (T : Set ι) :
    IsIdempotentElem (indElem F O T) := by
  ext i
  by_cases hi : i ∈ T
  · simp [indElem_apply_mem F O hi]
  · simp [indElem_apply_not_mem F O hi]

private lemma idempotent_eq_indElem {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) {e : Πʳ i, [F i, O i]} (he : IsIdempotentElem e) :
    e = indElem F O {i : ι | e i = 1} := by
  ext i
  have hi : e i * e i = e i := congrArg (fun x : Πʳ j, [F j, O j] => x i) he.eq
  have h01 : e i = 0 ∨ e i = 1 := by
    have hmul : e i * (e i - 1) = 0 := by
      rw [mul_sub, mul_one, hi, sub_self]
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · have hne : e i ≠ 1 := by rw [h0]; exact zero_ne_one
    rw [indElem_apply_not_mem F O hne, h0]
  · rw [indElem_apply_mem F O h1, h1]

private noncomputable def singleElem {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) (v : ι) (x : F v) : Πʳ i, [F i, O i] :=
  ⟨fun i => by classical exact if h : i = v then h ▸ x else 0,
   Filter.eventually_cofinite.mpr <| (Set.finite_singleton v).subset fun i hi => by
     classical
     by_contra hne
     have hne' : i ≠ v := by simpa using hne
     have h0 : (if h : i = v then h ▸ x else (0 : F i)) = 0 := dif_neg hne'
     exact hi (by dsimp only; rw [h0]; exact zero_mem (O i))⟩

private lemma evalRingHom_surjective {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) (v : ι) :
    Function.Surjective (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v) := by
  intro x
  refine ⟨singleElem F O v x, ?_⟩
  classical
  change (if h : v = v then h ▸ x else (0 : F v)) = x
  simp

private lemma evalRingHom_ker_isMaximal {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) (v : ι) :
    (RingHom.ker (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evalRingHom_surjective F O v)

private lemma evalRingHom_quotient_equiv {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) (v : ι) :
    Nonempty ((Πʳ i, [F i, O i]) ⧸
      RingHom.ker (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v) ≃+* F v) :=
  ⟨RingHom.quotientKerEquivOfSurjective (evalRingHom_surjective F O v)⟩

/-! ## Section 2: Clopen Classification, Disconnectedness, and Isolated Local Points -/

private noncomputable def setEquivClopens {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) :
    Set ι ≃o TopologicalSpace.Clopens (PrimeSpectrum (Πʳ i, [F i, O i])) where
  toFun T := PrimeSpectrum.isIdempotentElemEquivClopens ⟨indElem F O T, indElem_isIdempotent F O T⟩
  invFun U := {i : ι | (PrimeSpectrum.isIdempotentElemEquivClopens.symm U).1 i = 1}
  left_inv T := by
    ext i
    simp only [Set.mem_ofPred_eq, OrderIso.symm_apply_apply]
    by_cases hi : i ∈ T
    · simp [indElem_apply_mem F O hi, hi]
    · simp [indElem_apply_not_mem F O hi, hi]
  right_inv U := by
    apply PrimeSpectrum.isIdempotentElemEquivClopens.symm.injective
    simp only [OrderIso.symm_apply_apply]
    apply Subtype.ext
    exact (idempotent_eq_indElem F O (PrimeSpectrum.isIdempotentElemEquivClopens.symm U).2).symm
  map_rel_iff' {T₁ T₂} := by
    change ((PrimeSpectrum.basicOpen (indElem F O T₁) :
        Set (PrimeSpectrum (Πʳ i, [F i, O i]))) ⊆
      (PrimeSpectrum.basicOpen (indElem F O T₂) :
        Set (PrimeSpectrum (Πʳ i, [F i, O i])))) ↔ T₁ ⊆ T₂
    constructor
    · intro hsub v hv
      let ev := RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v
      let pv : PrimeSpectrum (Πʳ i, [F i, O i]) :=
        ⟨RingHom.ker ev, (evalRingHom_ker_isMaximal F O v).isPrime⟩
      have h1 : pv ∈ PrimeSpectrum.basicOpen (indElem F O T₁) := by
        change indElem F O T₁ ∉ RingHom.ker ev
        rw [RingHom.mem_ker]
        change (indElem F O T₁) v ≠ 0
        rw [indElem_apply_mem F O hv]
        exact one_ne_zero
      have h2 : pv ∈ PrimeSpectrum.basicOpen (indElem F O T₂) := hsub h1
      change indElem F O T₂ ∉ RingHom.ker ev at h2
      rw [RingHom.mem_ker] at h2
      by_contra hnot
      exact h2 (indElem_apply_not_mem F O hnot)
    · intro hsub q hq
      change indElem F O T₁ ∉ q.asIdeal at hq
      change indElem F O T₂ ∉ q.asIdeal
      intro hmem
      have hmul : indElem F O T₁ = indElem F O T₁ * indElem F O T₂ := by
        ext i
        by_cases hi : i ∈ T₁
        · simp [indElem_apply_mem F O hi, indElem_apply_mem F O (hsub hi)]
        · simp [indElem_apply_not_mem F O hi]
      exact hq (hmul ▸ q.asIdeal.mul_mem_left (indElem F O T₁) hmem)

private lemma not_preconnected_of_nontrivial {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) [hnt : Nontrivial ι] :
    ¬ PreconnectedSpace (PrimeSpectrum (Πʳ i, [F i, O i])) := by
  intro hconn
  rcases hnt.exists_pair_ne with ⟨v, w, hvw⟩
  let eIso := setEquivClopens F O
  let U := eIso {v}
  have hclopen : IsClopen (U : Set (PrimeSpectrum (Πʳ i, [F i, O i]))) := U.isClopen
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · have hbot : U = ⊥ := SetLike.ext' hemp
    have h0 : ({v} : Set ι) = ∅ := by
      have := congrArg eIso.symm hbot
      simp [U] at this
    exact Set.singleton_ne_empty v h0
  · have htop : U = ⊤ := SetLike.ext' huniv
    have h1 : ({v} : Set ι) = Set.univ := by
      have := congrArg eIso.symm htop
      simp [U] at this
    have hw : w ∈ ({v} : Set ι) := h1.symm ▸ Set.mem_univ w
    exact hvw (Set.mem_singleton_iff.mp hw).symm

private lemma local_point_isClopen {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) (v : ι) :
    ∃ hp : (RingHom.ker
      (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v)).IsPrime,
      IsClopen ({(⟨RingHom.ker
        (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v), hp⟩ :
          PrimeSpectrum (Πʳ i, [F i, O i]))} : Set (PrimeSpectrum (Πʳ i, [F i, O i]))) := by
  let ev := RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v
  have hmax : (RingHom.ker ev).IsMaximal := evalRingHom_ker_isMaximal F O v
  refine ⟨hmax.isPrime, ?_⟩
  let pv : PrimeSpectrum (Πʳ i, [F i, O i]) := ⟨RingHom.ker ev, hmax.isPrime⟩
  let evId := indElem F O {v}
  have hset : ({pv} : Set (PrimeSpectrum (Πʳ i, [F i, O i]))) =
      (PrimeSpectrum.basicOpen evId : Set (PrimeSpectrum (Πʳ i, [F i, O i]))) := by
    ext q
    simp only [Set.mem_singleton_iff, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    constructor
    · rintro rfl
      change evId ∉ RingHom.ker ev
      rw [RingHom.mem_ker]
      change evId v ≠ 0
      rw [indElem_apply_mem F O (Set.mem_singleton v)]
      exact one_ne_zero
    · intro hq
      have hle : RingHom.ker ev ≤ q.asIdeal := by
        intro a ha
        have hmul : a * evId = 0 := by
          ext i
          by_cases hi : i = v
          · subst hi
            have hav : a i = 0 := ha
            simp [hav]
          · have hnot : i ∉ ({v} : Set ι) := hi
            simp [evId, indElem_apply_not_mem F O hnot]
        have hmem0 : a * evId ∈ q.asIdeal := hmul ▸ q.asIdeal.zero_mem
        exact (q.isPrime.mem_or_mem hmem0).resolve_right hq
      have heq : RingHom.ker ev = q.asIdeal := hmax.eq_of_le q.isPrime.ne_top hle
      exact PrimeSpectrum.ext heq.symm
  rw [hset]
  exact PrimeSpectrum.isClopen_iff.mpr ⟨evId, indElem_isIdempotent F O {v}, rfl⟩

/-! ## Section 3: Rank-Variation Obstruction for Global Covers -/

private lemma ker_eval_eq_span_one_sub {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) (v : ι) :
    RingHom.ker (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v) =
      Ideal.span ({1 - indElem F O {v}} : Set (Πʳ i, [F i, O i])) := by
  let ev := RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v
  apply le_antisymm
  · intro a ha
    have hmul : a = a * (1 - indElem F O {v}) := by
      ext i
      by_cases hi : i = v
      · subst hi
        have hav : a i = 0 := ha
        simp [hav]
      · have hnot : i ∉ ({v} : Set ι) := hi
        simp [indElem_apply_not_mem F O hnot]
    rw [hmul, mul_comm]
    exact Ideal.mul_mem_right a _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change (1 - indElem F O {v}) v = 0
    simp [indElem_apply_mem F O (Set.mem_singleton v)]

private lemma splitCover_not_free {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) [hnt : Nontrivial ι] :
    ∃ e : Πʳ i, [F i, O i], IsIdempotentElem e ∧
      ∀ n : ℕ, IsEmpty (SplitCover e ≃ₗ[Πʳ i, [F i, O i]] (Fin n → Πʳ i, [F i, O i])) := by
  rcases hnt.exists_pair_ne with ⟨v₀, w, hv₀w⟩
  let A := Πʳ i, [F i, O i]
  let e : A := indElem F O {v₀}
  have he : IsIdempotentElem e := indElem_isIdempotent F O {v₀}
  refine ⟨e, he, ?_⟩
  intro n
  refine ⟨fun φ => ?_⟩
  have hker : RingHom.ker (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v₀) =
      Ideal.span ({1 - e} : Set A) := ker_eval_eq_span_one_sub F O v₀
  have hmk_e_zero : Ideal.Quotient.mk (Ideal.span ({e} : Set A)) e = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hn_ne_zero : n ≠ 0 := by
    intro hn0
    subst hn0
    let x₁ : SplitCover e := (1, (0, 0))
    have hφ0 : φ x₁ = 0 := funext fun k => Fin.elim0 k
    have hx0 : x₁ = 0 := φ.injective (hφ0.trans (map_zero φ).symm)
    have h10 : (1 : A ⧸ Ideal.span ({1 - e} : Set A)) = 0 := congrArg Prod.fst hx0
    have h1mem : (1 : A) ∈ Ideal.span ({1 - e} : Set A) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
      exact h10
    rw [← hker, RingHom.mem_ker] at h1mem
    exact one_ne_zero h1mem
  have hn_lt_two : n < 2 := by
    by_contra hge2
    have h0lt : 0 < n := by omega
    have h1lt : 1 < n := by omega
    let i0 : Fin n := ⟨0, h0lt⟩
    let i1 : Fin n := ⟨1, h1lt⟩
    let u0 : Fin n → A := fun k => if k = i0 then e else 0
    let u1 : Fin n → A := fun k => if k = i1 then e else 0
    have hu0 : e • u0 = u0 := by
      ext k j
      dsimp [u0]
      split_ifs
      · exact congrArg (fun x : A => x j) he.eq
      · simp
    have hu1 : e • u1 = u1 := by
      ext k j
      dsimp [u1]
      split_ifs
      · exact congrArg (fun x : A => x j) he.eq
      · simp
    let y0 : SplitCover e := φ.symm u0
    let y1 : SplitCover e := φ.symm u1
    have hy0 : e • y0 = y0 := by
      rw [← map_smul, hu0]
    have hy1 : e • y1 = y1 := by
      rw [← map_smul, hu1]
    have hzero_snd : ∀ y : SplitCover e, e • y = y → y.2 = (0, 0) := by
      intro y hy
      have h2 := congrArg Prod.snd hy
      have h2a := congrArg Prod.fst h2
      have h2b := congrArg Prod.snd h2
      change Ideal.Quotient.mk (Ideal.span ({e} : Set A)) e * y.2.1 = y.2.1 at h2a
      change Ideal.Quotient.mk (Ideal.span ({e} : Set A)) e * y.2.2 = y.2.2 at h2b
      rw [hmk_e_zero, zero_mul] at h2a h2b
      exact Prod.ext h2a.symm h2b.symm
    rcases Ideal.Quotient.mk_surjective y0.1 with ⟨a0, ha0⟩
    rcases Ideal.Quotient.mk_surjective y1.1 with ⟨a1, ha1⟩
    have hrel : a1 • y0 = a0 • y1 := by
      apply Prod.ext
      · change Ideal.Quotient.mk _ a1 * y0.1 = Ideal.Quotient.mk _ a0 * y1.1
        rw [← ha0, ← ha1, ← map_mul, ← map_mul, mul_comm]
      · simp [Prod.smul_snd, hzero_snd y0 hy0, hzero_snd y1 hy1]
    have hrel_u : a1 • u0 = a0 • u1 := by
      have := congrArg φ hrel
      simpa [y0, y1] using this
    have ha0v : a0 v₀ = 0 := by
      have hk := congrArg (fun f : Fin n → A => (f i1) v₀) hrel_u
      have hne01 : i1 ≠ i0 := by
        intro h
        have := congrArg Fin.val h
        simp [i0, i1] at this
      change a1 v₀ * (u0 i1) v₀ = a0 v₀ * (u1 i1) v₀ at hk
      simp only [u0, u1, if_neg hne01, if_pos rfl] at hk
      have hev0 : e v₀ = 1 := indElem_apply_mem F O (Set.mem_singleton v₀)
      have h0v : (0 : A) v₀ = 0 := rfl
      simp [hev0, h0v] at hk
      exact hk.symm
    have ha0mem : a0 ∈ Ideal.span ({1 - e} : Set A) := by
      rw [← hker, RingHom.mem_ker]
      exact ha0v
    have hy0_zero : y0 = 0 := by
      apply Prod.ext
      · rw [← ha0, Ideal.Quotient.eq_zero_iff_mem.mpr ha0mem]; rfl
      · exact hzero_snd y0 hy0
    have hu0_zero : u0 = 0 := by
      have := congrArg φ hy0_zero
      simpa [y0] using this
    have h10 : e v₀ = 0 := by
      have := congrArg (fun f : Fin n → A => (f i0) v₀) hu0_zero
      have h0v : (0 : A) v₀ = 0 := rfl
      simpa [u0, h0v] using this
    rw [indElem_apply_mem F O (Set.mem_singleton v₀)] at h10
    exact one_ne_zero h10
  have hn1 : n = 1 := by omega
  subst hn1
  let ew : A := indElem F O {w}
  have hew : IsIdempotentElem ew := indElem_isIdempotent F O {w}
  let z1 : SplitCover e := (0, (Ideal.Quotient.mk _ ew, 0))
  let z2 : SplitCover e := (0, (0, Ideal.Quotient.mk _ ew))
  have hz1_smul : ew • z1 = z1 := by
    apply Prod.ext
    · simp [z1]
    · apply Prod.ext
      · change Ideal.Quotient.mk _ ew * Ideal.Quotient.mk _ ew = Ideal.Quotient.mk _ ew
        rw [← map_mul, hew.eq]
      · simp [z1]
  let c1 : A := φ z1 0
  let c2 : A := φ z2 0
  have hrel_f : c2 • φ z1 = c1 • φ z2 := by
    ext k j
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    change c2 j * c1 j = c1 j * c2 j
    ring
  have hrel_z : c2 • z1 = c1 • z2 := φ.injective (by simpa using hrel_f)
  have hc1_ew : c1 * ew ∈ Ideal.span ({e} : Set A) := by
    have h2b := congrArg (fun z : SplitCover e => z.2.2) hrel_z
    change Ideal.Quotient.mk _ c2 * (0 : A ⧸ Ideal.span ({e} : Set A)) =
      Ideal.Quotient.mk _ c1 * Ideal.Quotient.mk _ ew at h2b
    rw [mul_zero, ← map_mul] at h2b
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2b.symm
  have hspan_e_w : ∀ a : A, a ∈ Ideal.span ({e} : Set A) → a w = 0 := by
    intro a ha
    rcases Ideal.mem_span_singleton.mp ha with ⟨r, rfl⟩
    have hnot : w ∉ ({v₀} : Set ι) := hv₀w.symm
    change e w * r w = 0
    simp [e, indElem_apply_not_mem F O hnot]
  have hc1w : c1 w = 0 := by
    have h0 := hspan_e_w (c1 * ew) hc1_ew
    change c1 w * ew w = 0 at h0
    rw [indElem_apply_mem F O (Set.mem_singleton w), mul_one] at h0
    exact h0
  have hewc1 : ew * c1 = c1 := by
    have := congrArg (fun f : Fin 1 → A => f 0) (by rw [← map_smul, hz1_smul] : ew • φ z1 = φ z1)
    exact this
  have hc1_zero : c1 = 0 := by
    ext i
    by_cases hi : i = w
    · subst hi
      exact hc1w
    · have hnot : i ∉ ({w} : Set ι) := hi
      have h0 := congrArg (fun x : A => x i) hewc1
      change ew i * c1 i = c1 i at h0
      rw [indElem_apply_not_mem F O hnot, zero_mul] at h0
      exact h0.symm
  have hφz1_zero : φ z1 = 0 := by
    funext k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    exact hc1_zero
  have hz1_zero : z1 = 0 := φ.injective (hφz1_zero.trans (map_zero φ).symm)
  have hew_mem : ew ∈ Ideal.span ({e} : Set A) := by
    have h2a := congrArg (fun z : SplitCover e => z.2.1) hz1_zero
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2a
  have h10 : ew w = 0 := hspan_e_w ew hew_mem
  rw [indElem_apply_mem F O (Set.mem_singleton w)] at h10
  exact one_ne_zero h10

/-! ## Section 4: Assembly for General Restricted Products and `FiniteAdeleRing` -/

private lemma restrictedProduct_part {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    (S : ι → Type*) [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
    (O : ∀ i, S i) :
    let A := Πʳ i, [F i, O i]
    Nonempty (Set ι ≃o TopologicalSpace.Clopens (PrimeSpectrum A)) ∧
    (Nontrivial ι → ¬ PreconnectedSpace (PrimeSpectrum A)) ∧
    (∀ v : ι,
      let ev : A →+* F v := RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v
      Function.Surjective ev ∧
      (RingHom.ker ev).IsMaximal ∧
      Nonempty (A ⧸ RingHom.ker ev ≃+* F v) ∧
      ∃ hp : (RingHom.ker ev).IsPrime,
        IsClopen ({(⟨RingHom.ker ev, hp⟩ : PrimeSpectrum A)} : Set (PrimeSpectrum A))) ∧
    (Nontrivial ι →
      ∃ e : A, IsIdempotentElem e ∧
        ∀ n : ℕ, IsEmpty (SplitCover e ≃ₗ[A] (Fin n → A))) :=
  ⟨⟨setEquivClopens F O⟩,
   fun hnt => @not_preconnected_of_nontrivial ι F _ S _ _ O hnt,
   fun v => ⟨evalRingHom_surjective F O v, evalRingHom_ker_isMaximal F O v,
     evalRingHom_quotient_equiv F O v, local_point_isClopen F O v⟩,
   fun hnt => @splitCover_not_free ι F _ S _ _ O hnt⟩

end OMA.P_mo_427555

theorem OMA.solution : type_of% @OMA.S_mo_427555.main :=
  ⟨fun F _ S _ _ O => OMA.P_mo_427555.restrictedProduct_part F S O,
   fun R _ _ K _ _ _ =>
     OMA.P_mo_427555.restrictedProduct_part
       (fun v : IsDedekindDomain.HeightOneSpectrum R => v.adicCompletion K)
       (fun v : IsDedekindDomain.HeightOneSpectrum R => ValuationSubring (v.adicCompletion K))
       (fun v : IsDedekindDomain.HeightOneSpectrum R => v.adicCompletionIntegers K)⟩
