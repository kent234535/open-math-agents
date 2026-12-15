import OMAStatements.S_mo_81460
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Compactness.Compact

open OMA.S_mo_81460

namespace OMA.P_mo_81460

private local instance zrTop (K : Type) [Field K] : TopologicalSpace (ValuationSubring K) :=
  zariskiRiemannTopology K

private theorem isOpen_basic {K : Type} [Field K] (x : K) :
    IsOpen ({V : ValuationSubring K | x ∈ V}) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, rfl⟩

private theorem open_upward_closed {K : Type} [Field K] {U : Set (ValuationSubring K)}
    (hU : IsOpen U) {V₁ V₂ : ValuationSubring K} (hV₂ : V₂ ∈ U) (hle : V₂ ≤ V₁) :
    V₁ ∈ U := by
  induction hU with
  | basic s hs =>
    rcases hs with ⟨x, rfl⟩
    exact hle hV₂
  | univ => trivial
  | inter s t _ _ ihs iht => exact ⟨ihs hV₂.1, iht hV₂.2⟩
  | sUnion S _ ih =>
    rcases hV₂ with ⟨s, hs, hV₂s⟩
    exact ⟨s, hs, ih s hs hV₂s⟩

private theorem mem_closure_singleton_iff {K : Type} [Field K]
    (V₁ V₂ : ValuationSubring K) :
    V₂ ∈ closure ({V₁} : Set (ValuationSubring K)) ↔ V₂ ≤ V₁ := by
  constructor
  · intro h x hx
    have hne := (mem_closure_iff.mp h) {V | x ∈ V} (isOpen_basic x) hx
    rcases hne with ⟨V, hVx, hVeq⟩
    rw [Set.mem_singleton_iff] at hVeq
    subst hVeq
    exact hVx
  · intro hle
    rw [mem_closure_iff]
    intro U hU hV₂
    exact ⟨V₁, open_upward_closed hU hV₂ hle, rfl⟩

private theorem t0Space_zr (K : Type) [Field K] :
    T0Space (ValuationSubring K) := by
  refine ⟨fun V₁ V₂ h => ?_⟩
  ext x
  exact h.mem_open_iff (isOpen_basic x)

private theorem closure_top_eq_univ (K : Type) [Field K] :
    closure ({⊤} : Set (ValuationSubring K)) = Set.univ := by
  ext V
  simp [mem_closure_singleton_iff]

private theorem not_t2Space_of_exists_ne_top {K : Type} [Field K]
    (hex : ∃ V : ValuationSubring K, V ≠ ⊤) :
    ¬ T2Space (ValuationSubring K) := by
  intro hT2
  rcases hex with ⟨V, hV⟩
  rcases t2_separation hV with ⟨u, v, hu, hv, hVu, htopv, hdisj⟩
  have htopu : (⊤ : ValuationSubring K) ∈ u := open_upward_closed hu hVu le_top
  exact Set.disjoint_left.mp hdisj htopu htopv

private def isValSubringFn {K : Type} [Field K] (f : K → Bool) : Prop :=
  f 0 = true ∧
  f 1 = true ∧
  (∀ x y : K, f x = true → f y = true → f (x + y) = true) ∧
  (∀ x y : K, f x = true → f y = true → f (x * y) = true) ∧
  (∀ x : K, f x = true → f (-x) = true) ∧
  (∀ x : K, f x = true ∨ f x⁻¹ = true)

private theorem isClosed_eval_eq {K : Type} (x : K) (b : Bool) :
    IsClosed ({f : K → Bool | f x = b}) :=
  isClosed_eq (continuous_apply x) continuous_const

private theorem isClosed_isValSubringFn (K : Type) [Field K] :
    IsClosed ({f : K → Bool | isValSubringFn f}) := by
  have h0 : IsClosed {f : K → Bool | f 0 = true} := isClosed_eval_eq 0 true
  have h1 : IsClosed {f : K → Bool | f 1 = true} := isClosed_eval_eq 1 true
  have hadd : IsClosed {f : K → Bool | ∀ x y : K, f x = true → f y = true → f (x + y) = true} := by
    have heq : {f : K → Bool | ∀ x y : K, f x = true → f y = true → f (x + y) = true} =
        ⋂ x : K, ⋂ y : K,
          ({f : K → Bool | f x = false} ∪
            ({f : K → Bool | f y = false} ∪ {f : K → Bool | f (x + y) = true})) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      constructor
      · intro h x y
        cases hfx : f x
        · exact Or.inl rfl
        · cases hfy : f y
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (h x y hfx hfy))
      · intro h x y hfx hfy
        rcases h x y with h1 | h2 | h3
        · rw [hfx] at h1; cases h1
        · rw [hfy] at h2; cases h2
        · exact h3
    rw [heq]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      (isClosed_eval_eq x false).union
        ((isClosed_eval_eq y false).union (isClosed_eval_eq (x + y) true))
  have hmul : IsClosed {f : K → Bool | ∀ x y : K, f x = true → f y = true → f (x * y) = true} := by
    have heq : {f : K → Bool | ∀ x y : K, f x = true → f y = true → f (x * y) = true} =
        ⋂ x : K, ⋂ y : K,
          ({f : K → Bool | f x = false} ∪
            ({f : K → Bool | f y = false} ∪ {f : K → Bool | f (x * y) = true})) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      constructor
      · intro h x y
        cases hfx : f x
        · exact Or.inl rfl
        · cases hfy : f y
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (h x y hfx hfy))
      · intro h x y hfx hfy
        rcases h x y with h1 | h2 | h3
        · rw [hfx] at h1; cases h1
        · rw [hfy] at h2; cases h2
        · exact h3
    rw [heq]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      (isClosed_eval_eq x false).union
        ((isClosed_eval_eq y false).union (isClosed_eval_eq (x * y) true))
  have hneg : IsClosed {f : K → Bool | ∀ x : K, f x = true → f (-x) = true} := by
    have heq : {f : K → Bool | ∀ x : K, f x = true → f (-x) = true} =
        ⋂ x : K, ({f : K → Bool | f x = false} ∪ {f : K → Bool | f (-x) = true}) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      constructor
      · intro h x
        cases hfx : f x
        · exact Or.inl rfl
        · exact Or.inr (h x hfx)
      · intro h x hfx
        rcases h x with h1 | h2
        · rw [hfx] at h1; cases h1
        · exact h2
    rw [heq]
    exact isClosed_iInter fun x =>
      (isClosed_eval_eq x false).union (isClosed_eval_eq (-x) true)
  have hval : IsClosed {f : K → Bool | ∀ x : K, f x = true ∨ f x⁻¹ = true} := by
    have heq : {f : K → Bool | ∀ x : K, f x = true ∨ f x⁻¹ = true} =
        ⋂ x : K, ({f : K → Bool | f x = true} ∪ {f : K → Bool | f x⁻¹ = true}) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
    rw [heq]
    exact isClosed_iInter fun x =>
      (isClosed_eval_eq x true).union (isClosed_eval_eq x⁻¹ true)
  exact h0.inter (h1.inter (hadd.inter (hmul.inter (hneg.inter hval))))

private def ofValSubringFn {K : Type} [Field K]
    (p : {f : K → Bool // isValSubringFn f}) : ValuationSubring K where
  carrier := {x : K | p.1 x = true}
  zero_mem' := p.2.1
  one_mem' := p.2.2.1
  add_mem' hx hy := p.2.2.2.1 _ _ hx hy
  mul_mem' hx hy := p.2.2.2.2.1 _ _ hx hy
  neg_mem' hx := p.2.2.2.2.2.1 _ hx
  mem_or_inv_mem' x := p.2.2.2.2.2.2 x

private theorem continuous_ofValSubringFn (K : Type) [Field K] :
    Continuous (ofValSubringFn (K := K)) := by
  rw [continuous_generateFrom_iff]
  rintro s ⟨x, rfl⟩
  have hpre : ofValSubringFn ⁻¹' ({V : ValuationSubring K | x ∈ V}) =
      (fun p : {f : K → Bool // isValSubringFn f} => p.1 x) ⁻¹' ({true} : Set Bool) := rfl
  rw [hpre]
  exact (isOpen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply x).comp continuous_subtype_val)

private noncomputable def toValSubringFn {K : Type} [Field K] (V : ValuationSubring K) :
    {f : K → Bool // isValSubringFn f} :=
  ⟨fun x => @decide (x ∈ V) (Classical.propDecidable _), by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [V.zero_mem]
    · simp [V.one_mem]
    · intro x y hx hy
      simp only [decide_eq_true_eq] at hx hy ⊢
      exact V.add_mem _ _ hx hy
    · intro x y hx hy
      simp only [decide_eq_true_eq] at hx hy ⊢
      exact V.mul_mem _ _ hx hy
    · intro x hx
      simp only [decide_eq_true_eq] at hx ⊢
      exact V.neg_mem _ hx
    · intro x
      simp only [decide_eq_true_eq]
      exact V.mem_or_inv_mem x⟩

private theorem ofValSubringFn_toValSubringFn {K : Type} [Field K] (V : ValuationSubring K) :
    ofValSubringFn (toValSubringFn V) = V := by
  ext x
  change (@decide (x ∈ V) (Classical.propDecidable _)) = true ↔ x ∈ V
  exact @decide_eq_true_iff (x ∈ V) (Classical.propDecidable _)

private theorem compactSpace_zr (K : Type) [Field K] :
    CompactSpace (ValuationSubring K) := by
  have hcomp_sub : CompactSpace {f : K → Bool // isValSubringFn f} :=
    isCompact_iff_compactSpace.mp (isClosed_isValSubringFn K).isCompact
  have hsurj : Set.range (ofValSubringFn (K := K)) = Set.univ := by
    ext V
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨toValSubringFn V, ofValSubringFn_toValSubringFn V⟩
  refine ⟨?_⟩
  rw [← hsurj, ← Set.image_univ]
  exact isCompact_univ.image (continuous_ofValSubringFn K)

private theorem isCompact_basic (K : Type) [Field K] (x : K) :
    IsCompact ({V : ValuationSubring K | x ∈ V}) := by
  have hcomp_sub : CompactSpace {f : K → Bool // isValSubringFn f} :=
    isCompact_iff_compactSpace.mp (isClosed_isValSubringFn K).isCompact
  let S : Set {f : K → Bool // isValSubringFn f} := {p | p.1 x = true}
  have hS_closed : IsClosed S :=
    isClosed_eq ((continuous_apply x).comp continuous_subtype_val) continuous_const
  have hS_img : ofValSubringFn '' S = {V : ValuationSubring K | x ∈ V} := by
    ext V
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hx
      refine ⟨toValSubringFn V, ?_, ofValSubringFn_toValSubringFn V⟩
      change (@decide (x ∈ V) (Classical.propDecidable _)) = true
      exact (@decide_eq_true_iff (x ∈ V) (Classical.propDecidable _)).mpr hx
  rw [← hS_img]
  exact hS_closed.isCompact.image (continuous_ofValSubringFn K)

private def twoAdicRatValuationSubring : ValuationSubring ℚ where
  carrier := {q : ℚ | Odd q.den}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    exact (ha.mul hb).of_dvd_nat (Rat.add_den_dvd a b)
  mul_mem' {a b} ha hb := by
    exact (ha.mul hb).of_dvd_nat (Rat.mul_den_dvd a b)
  neg_mem' {a} ha := by
    simpa [Rat.neg_den] using ha
  mem_or_inv_mem' q := by
    by_cases hq : q = 0
    · left; subst hq; simp
    · by_cases hd : Odd q.den
      · exact Or.inl hd
      · right
        have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
        have hnum_odd : Odd q.num.natAbs := by
          rw [Nat.not_odd_iff_even] at hd
          rcases hd with ⟨k, hk⟩
          by_contra hno
          rw [Nat.not_odd_iff_even] at hno
          rcases hno with ⟨m, hm⟩
          have h2dvd : 2 ∣ Nat.gcd q.num.natAbs q.den :=
            Nat.dvd_gcd ⟨m, by omega⟩ ⟨k, by omega⟩
          rw [hcop.gcd_eq_one] at h2dvd
          omega
        have hinv_dvd : q⁻¹.den ∣ q.num.natAbs := by
          have h1 : (q⁻¹.num : ℚ) * (q.num : ℚ) = (q⁻¹.den : ℚ) * (q.den : ℚ) := by
            have hq1 : (q⁻¹ : ℚ) * (q⁻¹.den : ℚ) = (q⁻¹.num : ℚ) := Rat.mul_den_eq_num q⁻¹
            have hq2 : (q : ℚ) * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
            calc (q⁻¹.num : ℚ) * (q.num : ℚ)
                = ((q⁻¹ : ℚ) * (q⁻¹.den : ℚ)) * ((q : ℚ) * (q.den : ℚ)) := by rw [hq1, hq2]
              _ = (q⁻¹ * q) * ((q⁻¹.den : ℚ) * (q.den : ℚ)) := by ring
              _ = (q⁻¹.den : ℚ) * (q.den : ℚ) := by rw [inv_mul_cancel₀ hq, one_mul]
          have h2 : q⁻¹.num * q.num = (q⁻¹.den : ℤ) * (q.den : ℤ) := by exact_mod_cast h1
          have h3 : q⁻¹.num.natAbs * q.num.natAbs = q⁻¹.den * q.den := by
            have h4 := congrArg Int.natAbs h2
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h4
            exact h4
          have hdvd_prod : q⁻¹.den ∣ q⁻¹.num.natAbs * q.num.natAbs := ⟨q.den, h3⟩
          exact (q⁻¹.reduced.symm).dvd_of_dvd_mul_left hdvd_prod
        exact hnum_odd.of_dvd_nat hinv_dvd

private theorem twoAdic_ne_top : twoAdicRatValuationSubring ≠ ⊤ := by
  intro h
  have hmem : (1 / 2 : ℚ) ∈ twoAdicRatValuationSubring := by
    rw [h]
    trivial
  change Odd (1 / 2 : ℚ).den at hmem
  norm_num at hmem
  rcases hmem with ⟨k, hk⟩
  omega

end OMA.P_mo_81460

theorem OMA.solution : type_of% @OMA.S_mo_81460.main := by
  refine ⟨fun K _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact OMA.P_mo_81460.mem_closure_singleton_iff
  · exact OMA.P_mo_81460.t0Space_zr K
  · exact OMA.P_mo_81460.closure_top_eq_univ K
  · exact OMA.P_mo_81460.not_t2Space_of_exists_ne_top
  · exact OMA.P_mo_81460.compactSpace_zr K
  · exact OMA.P_mo_81460.isCompact_basic K
  · exact OMA.P_mo_81460.not_t2Space_of_exists_ne_top
      ⟨OMA.P_mo_81460.twoAdicRatValuationSubring, OMA.P_mo_81460.twoAdic_ne_top⟩
