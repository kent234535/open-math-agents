import OMAStatements.S_mo_322457
import Mathlib.Algebra.Polynomial.Taylor

open Polynomial OMA.S_mo_322457
open scoped DualNumber

private theorem sq_zero {K : Type} [Field K] (P : K[X])
    (z : AdjoinRoot (P.map (algebraMap K (DualNumber K)))) (hz : reduceModEps P z = 0) :
    z ^ 2 = 0 := by
  let i := algebraMap K (DualNumber K)
  let Q := P.map i
  let s := AdjoinRoot.map i P Q (dvd_refl _)
  have hd (x : AdjoinRoot Q) : AdjoinRoot.of Q ε ∣ x - s (reduceModEps P x) := by
    induction x using AdjoinRoot.induction_on with
    | ih f =>
      induction f using Polynomial.induction_on' with
      | add f g hf hg =>
        rw [map_add, map_add, map_add, add_sub_add_comm]
        exact dvd_add hf hg
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
          map_mul, map_pow, map_mul, map_pow]
        have hr : s (reduceModEps P (AdjoinRoot.root Q)) = AdjoinRoot.root Q := by
          unfold reduceModEps s
          rw [AdjoinRoot.lift_root, AdjoinRoot.map_root]
        have ha : s (reduceModEps P (AdjoinRoot.of Q a)) =
            AdjoinRoot.of Q (i (TrivSqZeroExt.fst a)) := by
          unfold reduceModEps s
          rw [AdjoinRoot.lift_of, RingHom.comp_apply, AdjoinRoot.map_of]
          rfl
        rw [hr, ha, ← sub_mul, ← map_sub]
        apply dvd_mul_of_dvd_left
        apply _root_.map_dvd
        refine ⟨i (TrivSqZeroExt.snd a), ?_⟩
        have fi (r : K) : TrivSqZeroExt.fst (i r) = r := rfl
        have si (r : K) : TrivSqZeroExt.snd (i r) = 0 := rfl
        apply TrivSqZeroExt.ext <;> simp [fi, si]
  have dz := hd z
  rw [hz, map_zero, sub_zero] at dz
  obtain ⟨w, hw⟩ := dz
  rw [hw, mul_pow, ← map_pow, DualNumber.eps_pow_two, map_zero, zero_mul]

private theorem rigid {R : Type} [CommRing R] (Q : R[X]) (h : Q.Separable)
    (φ : AdjoinRoot Q →ₐ[R] AdjoinRoot Q)
    (hz : (φ (AdjoinRoot.root Q) - AdjoinRoot.root Q) ^ 2 = 0) :
    φ = AlgHom.id R _ := by
  apply AdjoinRoot.algHom_ext
  let x := AdjoinRoot.root Q
  have ht := Polynomial.aeval_add_of_sq_eq_zero Q x (φ x - x) hz
  have hx : aeval x Q = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [add_sub_cancel, AdjoinRoot.aeval_algHom_eq_zero, hx, zero_add] at ht
  obtain ⟨u,v,hv⟩ := h
  have e := congrArg (aeval x) hv
  rw [map_add, map_mul, map_mul, hx, mul_zero, zero_add, map_one] at e
  change φ x = x
  apply sub_eq_zero.mp
  rw [← one_mul (φ x - x), ← e, mul_assoc, ← ht, mul_zero]

private theorem shift {R : Type} [CommRing R] (Q : R[X]) (hq : derivative Q = 0)
    (u : R) (hu : u ^ 2 = 0) :
    ∃ f : AdjoinRoot Q →ₐ[R] AdjoinRoot Q,
      f (AdjoinRoot.root Q) = AdjoinRoot.root Q + AdjoinRoot.of Q u := by
  let x := AdjoinRoot.root Q
  let y := AdjoinRoot.of Q u
  have hy : y ^ 2 = 0 := by rw [← map_pow, hu, map_zero]
  have he : aeval (x + y) Q = 0 := by
    rw [aeval_add_of_sq_eq_zero Q x y hy, hq, map_zero, zero_mul, add_zero,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  exact ⟨AdjoinRoot.liftAlgHom Q (Algebra.ofId _ _) (x + y) he,
    AdjoinRoot.liftAlgHom_root ..⟩

theorem OMA.solution : type_of% @OMA.S_mo_322457.main := by
  constructor
  · intro K _ P hP φ hφ
    apply rigid _ hP.map
    apply sq_zero P
    rw [map_sub, hφ, sub_self]
  intro K _ p hp _ a P
  let i := algebraMap K (DualNumber K)
  let Q := P.map i
  have hd : derivative Q = 0 := by
    rw [show Q = P.map i from rfl, derivative_map]
    simp [P, derivative_X_pow]
  obtain ⟨f, hf⟩ := shift Q hd ε DualNumber.eps_pow_two
  obtain ⟨g, hg⟩ := shift Q hd (-ε) (by rw [neg_sq, DualNumber.eps_pow_two])
  have cf (r : DualNumber K) : f (AdjoinRoot.of Q r) = AdjoinRoot.of Q r := f.commutes r
  have cg (r : DualNumber K) : g (AdjoinRoot.of Q r) = AdjoinRoot.of Q r := g.commutes r
  have hfg : f.comp g = AlgHom.id _ _ := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, hg, map_add, cf, hf, map_neg, add_neg_cancel_right]
    rfl
  have hgf : g.comp f = AlgHom.id _ _ := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, hf, map_add, cg, hg, map_neg, neg_add_cancel_right]
    rfl
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, ?_, ?_⟩
  · have e : (reduceModEps P).comp f.toRingHom = reduceModEps P := by
      apply AdjoinRoot.ringHom_ext
      · exact RingHom.ext fun r => congrArg (reduceModEps P) (cf r)
      · change reduceModEps P (f (AdjoinRoot.root Q)) = _
        rw [hf, map_add]
        have he : reduceModEps P (AdjoinRoot.of Q ε) = 0 := by
          unfold reduceModEps
          rw [AdjoinRoot.lift_of, RingHom.comp_apply]
          exact map_zero (AdjoinRoot.of P)
        rw [he, add_zero]
    exact fun z => DFunLike.congr_fun e z
  · intro e
    have he : f (AdjoinRoot.root Q) = AdjoinRoot.root Q :=
      DFunLike.congr_fun e (AdjoinRoot.root Q)
    rw [hf] at he
    have hne : (ε : DualNumber K) ≠ 0 := by
      intro h
      have := congrArg TrivSqZeroExt.snd h
      simp at this
    have hm : Q.Monic := (monic_X_pow_sub_C a hp.out.ne_zero).map i
    have dn : Q.natDegree = p := by simp [Q, P]
    have hc : AdjoinRoot.of Q ε ≠ 0 :=
      AdjoinRoot.mk_ne_zero_of_natDegree_lt hm (C_ne_zero.mpr hne)
        (by rw [natDegree_C, dn]; exact hp.out.pos)
    exact hc (add_left_cancel (he.trans (add_zero _).symm))
