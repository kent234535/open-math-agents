import OMAStatements.S_mo_451211
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.Polynomial.Vieta

namespace OMA.S_mo_451211

private lemma vietaHom_injective (n : ℕ) (k : Type) [Field k] :
    Function.Injective (vietaHom n k) := by
  exact Subtype.val_injective.comp (MvPolynomial.esymmAlgHom_fin_bijective (R := k) n).injective

private lemma vietaHom_range (n : ℕ) (k : Type) [Field k] :
    AlgHom.range (vietaHom n k) = MvPolynomial.symmetricSubalgebra (Fin n) k := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact (MvPolynomial.esymmAlgHom (Fin n) k n q).property
  · intro hp
    obtain ⟨q, hq⟩ := (MvPolynomial.esymmAlgHom_fin_bijective (R := k) n).surjective ⟨p, hp⟩
    refine ⟨q, ?_⟩
    simpa [vietaHom] using congrArg Subtype.val hq

private lemma discriminantPoly_isSymmetric (n : ℕ) (k : Type) [Field k] :
    (discriminantPoly n k).IsSymmetric := by
  intro σ
  unfold discriminantPoly
  rw [map_prod]
  let φ : Fin n × Fin n → Fin n × Fin n :=
    fun p => if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  refine Finset.prod_nbij φ ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : σ p.1 ≠ σ p.2 := fun h => hlt.ne (σ.injective h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases h : σ p.1 < σ p.2
    · simp [φ, h]
    · have hgt : σ p.2 < σ p.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
      simpa [φ, h] using hgt
  · intro p hp q hq heq
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    by_cases h1 : σ p.1 < σ p.2 <;> by_cases h2 : σ q.1 < σ q.2
    · simp only [φ, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      exact Prod.ext (σ.injective heq.1) (σ.injective heq.2)
    · simp only [φ, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      have h1' : p.1 = q.2 := σ.injective heq.1
      have h2' : p.2 = q.1 := σ.injective heq.2
      exact False.elim (lt_asymm (h1' ▸ h2' ▸ hp') hq')
    · simp only [φ, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      have h1' : p.2 = q.1 := σ.injective heq.1
      have h2' : p.1 = q.2 := σ.injective heq.2
      exact False.elim (lt_asymm (h1' ▸ h2' ▸ hp') hq')
    · simp only [φ, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      exact Prod.ext (σ.injective heq.2) (σ.injective heq.1)
  · intro q hq
    have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hne : σ.symm q.1 ≠ σ.symm q.2 := fun h => hq'.ne (σ.symm.injective h)
    by_cases h : σ.symm q.1 < σ.symm q.2
    · refine ⟨(σ.symm q.1, σ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
      simp [φ, hq']
    · have hgt : σ.symm q.2 < σ.symm q.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
      refine ⟨(σ.symm q.2, σ.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      have hnot : ¬ q.2 < q.1 := not_lt.mpr hq'.le
      simp [φ, hnot]
  · intro p _
    simp only [map_pow, map_sub, MvPolynomial.rename_X]
    by_cases h : σ p.1 < σ p.2
    · simp [φ, h]
    · simp only [φ, h, ↓reduceIte]
      rw [← neg_sub (MvPolynomial.X (σ p.2)), neg_sq]

private lemma discriminantPoly_ne_zero (n : ℕ) (k : Type) [Field k] :
    discriminantPoly n k ≠ 0 := by
  unfold discriminantPoly
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
  intro heq
  have h1 := congrArg (MvPolynomial.eval (fun i : Fin n => if i = p.1 then (1 : k) else 0)) heq
  simp [hlt.ne'] at h1

private lemma eval_vietaMap_eq_eval_vietaHom (n : ℕ) (k : Type) [Field k]
    (a : Fin n → k) (f : MvPolynomial (Fin n) k) :
    MvPolynomial.eval (vietaMap n k a) f = MvPolynomial.eval a (vietaHom n k f) := by
  change MvPolynomial.eval (vietaMap n k a) f =
    ((MvPolynomial.eval a).comp (vietaHom n k).toRingHom) f
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [vietaHom]
  · intro i
    simp [vietaMap, vietaHom, MvPolynomial.esymmAlgHom_apply]

private lemma vietaMap_eq_iff_perm (n : ℕ) (k : Type) [Field k] (a b : Fin n → k) :
    vietaMap n k b = vietaMap n k a ↔ ∃ σ : Equiv.Perm (Fin n), b = a ∘ σ := by
  constructor
  · intro h
    let P : (Fin n → k) → Polynomial k := fun x => ∏ i : Fin n, (Polynomial.X + Polynomial.C (x i))
    have hP : P b = P a := by
      ext m
      by_cases hm : m ≤ n
      · have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
        have hcoeff : ∀ x : Fin n → k,
            (P x).coeff m = MvPolynomial.eval x (MvPolynomial.esymm (Fin n) k (n - m)) := by
          intro x
          have h1 := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin n)) x
            (k := m) (by simpa [hcard] using hm)
          simpa [P, hcard, MvPolynomial.esymm, map_sum, map_prod] using h1
        rw [hcoeff b, hcoeff a]
        by_cases hmn : m = n
        · subst hmn
          simp
        · have hlt : m < n := lt_of_le_of_ne hm hmn
          let j : Fin n := ⟨n - m - 1, by omega⟩
          have hj : j.1 + 1 = n - m := by dsimp [j]; omega
          have hvieta := congrFun h j
          dsimp [vietaMap] at hvieta
          rw [hj] at hvieta
          exact hvieta
      · have hdeg : ∀ x : Fin n → k, (P x).natDegree ≤ n := by
          intro x
          calc
            (P x).natDegree ≤ ∑ i : Fin n, (Polynomial.X + Polynomial.C (x i)).natDegree :=
              Polynomial.natDegree_prod_le _ _
            _ = n := by simp
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg b) (not_le.mp hm)),
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg a) (not_le.mp hm))]
    have hroots : ∀ x : Fin n → k, (P x).roots = Finset.univ.val.map (fun i => -x i) := by
      intro x
      have hsub : P x =
          ((Finset.univ.val.map (fun i => -x i)).map
            (fun c => Polynomial.X - Polynomial.C c)).prod := by
        simp only [P, Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod]
        congr 1
        refine Multiset.map_congr rfl (fun i _ => ?_)
        rw [map_neg, sub_neg_eq_add]
      rw [hsub, Polynomial.roots_multiset_prod_X_sub_C]
    have hneg : Finset.univ.val.map (fun i => -b i) = Finset.univ.val.map (fun i => -a i) := by
      rw [← hroots b, ← hroots a, hP]
    have hmap : Finset.univ.val.map b = Finset.univ.val.map a := by
      have h1 := congrArg (Multiset.map (fun c : k => -c)) hneg
      simpa [Multiset.map_map, Function.comp_def] using h1
    classical
    have hfib : ∀ y : k,
        (Finset.univ.filter (fun i : Fin n => b i = y)).card =
          (Finset.univ.filter (fun i : Fin n => a i = y)).card := by
      intro y
      have hcount : ∀ f : Fin n → k,
          Multiset.count y (Finset.univ.val.map f) =
            (Finset.univ.filter (fun i : Fin n => f i = y)).card := by
        intro f
        rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
        simp only [Finset.card_def, Finset.filter_val, Function.comp_def, eq_comm]
      rw [← hcount b, ← hcount a, hmap]
    let e : ∀ y : k, {i : Fin n // b i = y} ≃ {i : Fin n // a i = y} := fun y =>
      (Equiv.subtypeEquivRight (by intro i; simp)).symm.trans
        ((Finset.equivOfCardEq (hfib y)).trans
          (Equiv.subtypeEquivRight (by intro i; simp)))
    let σ : Equiv.Perm (Fin n) :=
      (Equiv.sigmaFiberEquiv b).symm.trans
        ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a))
    refine ⟨σ, ?_⟩
    funext i
    have hmem : a (σ i) = b i := (e (b i) ⟨i, rfl⟩).property
    exact hmem.symm
  · rintro ⟨σ, rfl⟩
    funext i
    dsimp [vietaMap]
    rw [← MvPolynomial.eval_rename, (MvPolynomial.esymm_isSymmetric (Fin n) k (i.1 + 1)) σ]

private lemma eval_discriminant_ne_zero_iff (n : ℕ) (k : Type) [Field k] (a : Fin n → k) :
    MvPolynomial.eval a (discriminantPoly n k) ≠ 0 ↔
      ∀ σ : Equiv.Perm (Fin n), a ∘ σ = a → σ = 1 := by
  have heval : MvPolynomial.eval a (discriminantPoly n k) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (a p.1 - a p.2) ^ 2 := by
    simp [discriminantPoly, map_prod]
  rw [heval, Finset.prod_ne_zero_iff]
  constructor
  · intro h σ hσ
    apply Equiv.ext
    intro i
    by_contra hne
    have hlt_or : σ i < i ∨ i < σ i := lt_or_gt_of_ne hne
    have ha : a (σ i) = a i := congrFun hσ i
    rcases hlt_or with hlt | hlt
    · have hp := h (σ i, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact hp (by simp [ha])
    · have hp := h (i, σ i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact hp (by simp [ha])
  · intro h p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
    intro heq
    have hswap : a ∘ Equiv.swap p.1 p.2 = a := by
      funext x
      by_cases hx1 : x = p.1
      · subst hx1; simp [heq]
      · by_cases hx2 : x = p.2
        · subst hx2; simp [heq]
        · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    have h1 := h (Equiv.swap p.1 p.2) hswap
    have h2 := congrArg (fun τ : Equiv.Perm (Fin n) => τ p.1) h1
    simp at h2
    exact hlt.ne h2.symm

private lemma rename_map_nonZeroDivisors (n : ℕ) (k : Type) [Field k]
    (σ : Equiv.Perm (Fin n)) :
    (nonZeroDivisors (MvPolynomial (Fin n) k)).map
        (MvPolynomial.renameEquiv k σ).toRingEquiv.toMonoidHom =
      nonZeroDivisors (MvPolynomial (Fin n) k) := by
  ext x
  simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (map_ne_zero_iff _ (MvPolynomial.renameEquiv k σ).injective).mpr hy
  · intro hx
    refine ⟨(MvPolynomial.renameEquiv k σ).symm x, ?_,
      (MvPolynomial.renameEquiv k σ).apply_symm_apply x⟩
    exact (map_ne_zero_iff _ (MvPolynomial.renameEquiv k σ).symm.injective).mpr hx

private noncomputable def permActionRingEquiv (n : ℕ) (k : Type) [Field k]
    (σ : Equiv.Perm (Fin n)) :
    FractionRing (MvPolynomial (Fin n) k) ≃+* FractionRing (MvPolynomial (Fin n) k) :=
  IsLocalization.ringEquivOfRingEquiv
    (FractionRing (MvPolynomial (Fin n) k))
    (FractionRing (MvPolynomial (Fin n) k))
    (MvPolynomial.renameEquiv k σ).toRingEquiv
    (rename_map_nonZeroDivisors n k σ)

private lemma permActionRingEquiv_algebraMap (n : ℕ) (k : Type) [Field k]
    (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) k) :
    permActionRingEquiv n k σ
        (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) p) =
      algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k))
        (MvPolynomial.rename σ p) := by
  exact IsLocalization.ringEquivOfRingEquiv_eq
    (M := nonZeroDivisors (MvPolynomial (Fin n) k))
    (T := nonZeroDivisors (MvPolynomial (Fin n) k))
    (S := FractionRing (MvPolynomial (Fin n) k))
    (Q := FractionRing (MvPolynomial (Fin n) k))
    (rename_map_nonZeroDivisors n k σ) p

end OMA.S_mo_451211

theorem OMA.solution : type_of% @OMA.S_mo_451211.main := by
  intro n k _
  refine ⟨OMA.S_mo_451211.vietaHom_injective n k, OMA.S_mo_451211.vietaHom_range n k, ?_, ?_⟩
  · have hmem : OMA.S_mo_451211.discriminantPoly n k ∈
        AlgHom.range (OMA.S_mo_451211.vietaHom n k) := by
      rw [OMA.S_mo_451211.vietaHom_range n k]
      exact OMA.S_mo_451211.discriminantPoly_isSymmetric n k
    obtain ⟨Δ, hΔ⟩ := hmem
    change OMA.S_mo_451211.vietaHom n k Δ = OMA.S_mo_451211.discriminantPoly n k at hΔ
    refine ⟨Δ, ?_, hΔ, OMA.S_mo_451211.vietaMap_eq_iff_perm n k, ?_⟩
    · intro h0
      rw [h0, map_zero] at hΔ
      exact OMA.S_mo_451211.discriminantPoly_ne_zero n k hΔ.symm
    · intro a
      rw [OMA.S_mo_451211.eval_vietaMap_eq_eval_vietaHom n k a Δ, hΔ]
      exact OMA.S_mo_451211.eval_discriminant_ne_zero_iff n k a
  · let instAct :
        MulSemiringAction (Equiv.Perm (Fin n)) (FractionRing (MvPolynomial (Fin n) k)) :=
      { smul := fun σ x => OMA.S_mo_451211.permActionRingEquiv n k σ x
        one_smul := fun x => by
          change (OMA.S_mo_451211.permActionRingEquiv n k 1).toRingHom x = RingHom.id _ x
          congr 1
          apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin n) k))
          refine RingHom.ext (fun p => ?_)
          simp [OMA.S_mo_451211.permActionRingEquiv_algebraMap]
        mul_smul := fun σ τ x => by
          change (OMA.S_mo_451211.permActionRingEquiv n k (σ * τ)).toRingHom x =
            ((OMA.S_mo_451211.permActionRingEquiv n k σ).toRingHom.comp
              (OMA.S_mo_451211.permActionRingEquiv n k τ).toRingHom) x
          congr 1
          apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin n) k))
          refine RingHom.ext (fun p => ?_)
          simp [OMA.S_mo_451211.permActionRingEquiv_algebraMap, Equiv.Perm.coe_mul]
        smul_zero := fun σ => map_zero (OMA.S_mo_451211.permActionRingEquiv n k σ)
        smul_add := fun σ x y => map_add (OMA.S_mo_451211.permActionRingEquiv n k σ) x y
        smul_one := fun σ => map_one (OMA.S_mo_451211.permActionRingEquiv n k σ)
        smul_mul := fun σ x y => map_mul (OMA.S_mo_451211.permActionRingEquiv n k σ) x y }
    have instFaith :
        FaithfulSMul (Equiv.Perm (Fin n)) (FractionRing (MvPolynomial (Fin n) k)) := by
      refine ⟨fun {σ τ} h => ?_⟩
      ext i
      have hx := h (algebraMap (MvPolynomial (Fin n) k)
        (FractionRing (MvPolynomial (Fin n) k)) (MvPolynomial.X i))
      change OMA.S_mo_451211.permActionRingEquiv n k σ _ =
        OMA.S_mo_451211.permActionRingEquiv n k τ _ at hx
      rw [OMA.S_mo_451211.permActionRingEquiv_algebraMap,
          OMA.S_mo_451211.permActionRingEquiv_algebraMap] at hx
      have hpoly := IsFractionRing.injective (MvPolynomial (Fin n) k)
        (FractionRing (MvPolynomial (Fin n) k)) hx
      simp only [MvPolynomial.rename_X] at hpoly
      have heval := congrArg
        (MvPolynomial.eval (fun j : Fin n => if j = σ i then (1 : k) else 0)) hpoly
      simp at heval
      exact congrArg Fin.val heval.symm
    refine ⟨FixedPoints.subfield (Equiv.Perm (Fin n)) (FractionRing (MvPolynomial (Fin n) k)),
      ?_, ?_, ?_⟩
    · intro p
      rw [OMA.S_mo_451211.vietaHom_range n k, MvPolynomial.mem_symmetricSubalgebra]
      constructor
      · intro hp σ
        have hσ : σ • algebraMap (MvPolynomial (Fin n) k)
            (FractionRing (MvPolynomial (Fin n) k)) p =
            algebraMap (MvPolynomial (Fin n) k)
              (FractionRing (MvPolynomial (Fin n) k)) p := hp σ
        change OMA.S_mo_451211.permActionRingEquiv n k σ _ = _ at hσ
        rw [OMA.S_mo_451211.permActionRingEquiv_algebraMap] at hσ
        exact IsFractionRing.injective (MvPolynomial (Fin n) k)
          (FractionRing (MvPolynomial (Fin n) k)) hσ
      · intro hp σ
        change OMA.S_mo_451211.permActionRingEquiv n k σ _ = _
        rw [OMA.S_mo_451211.permActionRingEquiv_algebraMap, hp σ]
    · rw [FixedPoints.finrank_eq_card (Equiv.Perm (Fin n))
        (FractionRing (MvPolynomial (Fin n) k))]
      simp [Fintype.card_perm]
    · exact ⟨FixedPoints.toAlgAutMulEquiv (Equiv.Perm (Fin n))
        (FractionRing (MvPolynomial (Fin n) k))⟩
