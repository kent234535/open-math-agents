import OMAStatements.S_mo_185585

namespace OMA.P_mo_185585

open OMA.S_mo_185585

section GroupHelpers

private lemma addFun_zero (K : CompactKahlerDolbeault) (f : K.Fun) :
    K.addFun f K.zeroFun = f := by
  rw [K.addFun_comm, K.zeroFun_add]

private lemma negFun_add (K : CompactKahlerDolbeault) (f : K.Fun) :
    K.addFun (K.negFun f) f = K.zeroFun := by
  rw [K.addFun_comm, K.addFun_neg]

private lemma addFun_neg_cancel_right (K : CompactKahlerDolbeault) (f g : K.Fun) :
    K.addFun (K.addFun f g) (K.negFun g) = f := by
  rw [K.addFun_assoc, K.addFun_neg, addFun_zero]

private lemma negFun_add_cancel_right (K : CompactKahlerDolbeault) (f g : K.Fun) :
    K.addFun (K.addFun f (K.negFun g)) g = f := by
  rw [K.addFun_assoc, negFun_add, addFun_zero]

private lemma add11_zero (K : CompactKahlerDolbeault) (η : K.Form11) :
    K.add11 η K.zero11 = η := by
  rw [K.add11_comm, K.zero11_add]

private lemma neg11_add (K : CompactKahlerDolbeault) (η : K.Form11) :
    K.add11 (K.neg11 η) η = K.zero11 := by
  rw [K.add11_comm, K.add11_neg]

private lemma neg11_neg11 (K : CompactKahlerDolbeault) (η : K.Form11) :
    K.neg11 (K.neg11 η) = η := by
  have h1 : K.add11 (K.add11 (K.neg11 (K.neg11 η)) (K.neg11 η)) η = η := by
    rw [K.add11_comm (K.neg11 (K.neg11 η)) (K.neg11 η), K.add11_neg, K.zero11_add]
  rw [K.add11_assoc, neg11_add, add11_zero] at h1
  exact h1

private lemma ddbar_zeroFun (K : CompactKahlerDolbeault) :
    K.ddbar K.zeroFun = K.zero11 := by
  have h : K.add11 (K.ddbar K.zeroFun) (K.ddbar K.zeroFun) = K.ddbar K.zeroFun := by
    rw [← K.ddbar_add, K.zeroFun_add]
  have h2 := congrArg (fun x => K.add11 x (K.neg11 (K.ddbar K.zeroFun))) h
  rw [K.add11_assoc, K.add11_neg, add11_zero] at h2
  exact h2

private lemma smul11_neg_one (K : CompactKahlerDolbeault) (η : K.Form11) :
    K.smul11 (-1 : ℂ) η = K.neg11 η := by
  rw [K.neg_smul11, K.one_smul11]

private lemma smul11_eq_zero_of_ne (K : CompactKahlerDolbeault) {c : ℂ} (hc : c ≠ 0)
    {η : K.Form11} (h : K.smul11 c η = K.zero11) : η = K.zero11 := by
  have h1 := congrArg (K.smul11 c⁻¹) h
  rw [K.smul11_smul, inv_mul_cancel₀ hc, K.one_smul11, K.smul11_zero] at h1
  exact h1

private lemma conjFun_imPart (K : CompactKahlerDolbeault) (φ : K.Fun) :
    K.conjFun (imPart K φ) = imPart K φ := by
  unfold imPart
  rw [K.conjFun_smul, K.conjFun_add, K.conjFun_neg, K.conjFun_conjFun]
  have hstar : starRingEnd ℂ (-(Complex.I / 2)) = Complex.I / 2 := by
    simp [map_ofNat]
    ring
  rw [hstar]
  have hneg : K.addFun (K.conjFun φ) (K.negFun φ) =
      K.negFun (K.addFun φ (K.negFun (K.conjFun φ))) := by
    have hsum : K.addFun (K.addFun φ (K.negFun (K.conjFun φ)))
        (K.addFun (K.conjFun φ) (K.negFun φ)) = K.zeroFun := by
      rw [K.addFun_assoc, ← K.addFun_assoc (K.negFun (K.conjFun φ)) (K.conjFun φ) (K.negFun φ),
        negFun_add, K.zeroFun_add, K.addFun_neg]
    have h2 := congrArg (fun x => K.addFun (K.negFun (K.addFun φ (K.negFun (K.conjFun φ)))) x) hsum
    rw [← K.addFun_assoc, negFun_add, K.zeroFun_add, addFun_zero] at h2
    exact h2
  rw [hneg, K.smulFun_neg, ← K.neg_smulFun]

end GroupHelpers

section MainTheorems

private lemma lebrun_simanca_complex_potential
    (K : CompactKahlerDolbeault) (X : HolVecField K) (hp : ∃ p : K.Pt, X.vanishesAt p) :
    HasComplexPotential K X := by
  rcases hp with ⟨p, hvp⟩
  rcases K.hodge_decomp_01 X.contractOmega X.contractOmega_closed with ⟨α, f, hα, hdec⟩
  have hhol10 : K.isHolomorphic10 (K.conj01 α) := K.kahler_conj_harmonic α hα
  have hdbar0 : K.dbar (X.pair10 (K.conj01 α)) = K.zero01 := X.pair10_holomorphic _ hhol10
  rcases K.holomorphic_const _ hdbar0 with ⟨c, hc⟩
  have hc0 : c = 0 := by
    have hv := X.pair10_vanish (K.conj01 α) p hvp
    rw [hc, K.eval_constFun] at hv
    exact hv
  have hpair0 : X.pair10 (K.conj01 α) = K.zeroFun := by
    rw [hc, hc0, K.constFun_zero]
  have hl2 : K.l2Inner α α = 0 := by
    calc K.l2Inner α α
        = K.l2Inner α α + 0 := by ring
      _ = K.l2Inner α α + K.l2Inner α (K.dbar f) := by
            rw [K.l2Inner_harmonic_exact α f hα]
      _ = K.l2Inner α (K.add01 α (K.dbar f)) := by
            rw [K.l2Inner_add_right]
      _ = K.l2Inner α X.contractOmega := by rw [← hdec]
      _ = K.intFun (X.pair10 (K.conj01 α)) := X.l2_contract_identity α
      _ = K.intFun K.zeroFun := by rw [hpair0]
      _ = 0 := K.intFun_zero
  have hα0 : α = K.zero01 := K.l2Inner_self_eq_zero α hl2
  have hcont : X.contractOmega = K.dbar f := by
    rw [hdec, hα0, K.zero01_add]
  refine ⟨K.smulFun (-(1 / 2 : ℂ)) f, ?_⟩
  rw [K.dbar_smul, ← hcont]

private lemma albanese_obstruction_vanishes
    (K : CompactKahlerDolbeault) (X : HolVecField K) (hpot : HasComplexPotential K X)
    (α : K.Form01) (hα : K.isHarmonic01 α) :
    X.pair10 (K.conj01 α) = K.zeroFun := by
  rcases hpot with ⟨φ, hφ⟩
  have hcont : X.contractOmega = K.smul01 (-2 : ℂ) (K.dbar φ) := by
    rw [hφ, K.smul01_smul]
    have hmul : (-2 : ℂ) * -(1 / 2 : ℂ) = 1 := by ring
    rw [hmul, K.one_smul01]
  have hhol10 : K.isHolomorphic10 (K.conj01 α) := K.kahler_conj_harmonic α hα
  rcases K.holomorphic_const _ (X.pair10_holomorphic _ hhol10) with ⟨c, hc⟩
  have hint0 : K.intFun (K.constFun c) = 0 := by
    rw [← hc, ← X.l2_contract_identity α, hcont, K.l2Inner_smul_right,
      K.l2Inner_harmonic_exact α φ hα, mul_zero]
  have hc0 : c = 0 := K.intFun_const_eq_zero c hint0
  rw [hc, hc0, K.constFun_zero]

private lemma lieReOmega_eq_ddbar_imPart
    (K : CompactKahlerDolbeault) (X : HolVecField K) (φ : K.Fun)
    (hφ : K.dbar φ = K.smul01 (-(1 / 2 : ℂ)) X.contractOmega) :
    lieReOmega K X = K.smul11 (-(2 : ℂ) * Complex.I) (K.ddbar (imPart K φ)) := by
  have hcont : X.contractOmega = K.smul01 (-2 : ℂ) (K.dbar φ) := by
    rw [hφ, K.smul01_smul]
    have hmul : (-2 : ℂ) * -(1 / 2 : ℂ) = 1 := by ring
    rw [hmul, K.one_smul01]
  have hdel : K.del01 X.contractOmega = K.smul11 (-2 : ℂ) (K.ddbar φ) := by
    rw [hcont, K.del01_smul, K.del01_dbar]
  have hstar2 : starRingEnd ℂ (-2 : ℂ) = (-2 : ℂ) := by simp [map_ofNat]
  have hconj : K.conj11 (K.del01 X.contractOmega) =
      K.smul11 (-2 : ℂ) (K.neg11 (K.ddbar (K.conjFun φ))) := by
    rw [hdel, K.conj11_smul, hstar2, K.conj11_ddbar]
  have hhalf : (1 / 2 : ℂ) * (-2 : ℂ) = (-1 : ℂ) := by ring
  have hmulI : -(2 : ℂ) * Complex.I * -(Complex.I / 2) = (-1 : ℂ) := by
    calc -(2 : ℂ) * Complex.I * -(Complex.I / 2)
        = Complex.I * Complex.I := by ring
      _ = -1 := Complex.I_mul_I
  unfold lieReOmega imPart
  rw [hconj, hdel, K.smul11_smul, K.smul11_smul, hhalf, smul11_neg_one, smul11_neg_one,
    neg11_neg11, K.ddbar_smul, K.smul11_smul, hmulI, smul11_neg_one, K.ddbar_add, K.ddbar_neg]
  rw [← smul11_neg_one K (K.add11 _ _), K.smul11_add, smul11_neg_one, smul11_neg_one, neg11_neg11]

private lemma hasRealPotential_iff_lieReOmega_zero
    (K : CompactKahlerDolbeault) (X : HolVecField K) (hp : ∃ p : K.Pt, X.vanishesAt p) :
    HasRealPotential K X ↔ lieReOmega K X = K.zero11 := by
  constructor
  · rintro ⟨φ, hreal, hφ⟩
    rw [lieReOmega_eq_ddbar_imPart K X φ hφ]
    unfold imPart
    rw [hreal, K.addFun_neg, K.ddbar_smul, ddbar_zeroFun, K.smul11_zero, K.smul11_zero]
  · intro hlie
    rcases lebrun_simanca_complex_potential K X hp with ⟨φ, hφ⟩
    have hdd0 : K.smul11 (-(2 : ℂ) * Complex.I) (K.ddbar (imPart K φ)) = K.zero11 := by
      rw [← lieReOmega_eq_ddbar_imPart K X φ hφ, hlie]
    have hne : -(2 : ℂ) * Complex.I ≠ 0 := by
      intro h
      have h1 : Complex.I = 0 := by
        have := congrArg (fun z : ℂ => -(1 / 2 : ℂ) * z) h
        have hmul : -(1 / 2 : ℂ) * (-(2 : ℂ) * Complex.I) = Complex.I := by ring
        rw [hmul, mul_zero] at this
        exact this
      exact Complex.I_ne_zero h1
    have hddbar : K.ddbar (imPart K φ) = K.zero11 := smul11_eq_zero_of_ne K hne hdd0
    rcases K.pluriharmonic_real_const (imPart K φ) (conjFun_imPart K φ) hddbar with ⟨c, hc⟩
    have hdiff : K.addFun φ (K.negFun (K.conjFun φ)) =
        K.constFun (2 * Complex.I * (c : ℂ)) := by
      have h1 := congrArg (K.smulFun (2 * Complex.I)) hc
      dsimp only [imPart] at h1
      rw [K.smulFun_smul, K.smulFun_const] at h1
      have hmul : (2 * Complex.I) * -(Complex.I / 2) = 1 := by
        calc (2 * Complex.I) * -(Complex.I / 2)
            = -(Complex.I * Complex.I) := by ring
          _ = -(-1) := by rw [Complex.I_mul_I]
          _ = 1 := by ring
      rw [hmul, K.one_smulFun] at h1
      exact h1
    let ψ : K.Fun := K.addFun φ (K.constFun (-(Complex.I * (c : ℂ))))
    refine ⟨ψ, ?_, ?_⟩
    · have hconjφ : K.conjFun φ =
          K.addFun φ (K.negFun (K.constFun (2 * Complex.I * (c : ℂ)))) := by
        have h1 := congrArg (fun x => K.addFun x (K.conjFun φ)) hdiff
        rw [negFun_add_cancel_right] at h1
        have h2 := congrArg
          (fun x => K.addFun x (K.negFun (K.constFun (2 * Complex.I * (c : ℂ))))) h1
        rw [K.addFun_comm (K.constFun _) (K.conjFun φ), addFun_neg_cancel_right] at h2
        exact h2.symm
      have hneg_const : K.negFun (K.constFun (2 * Complex.I * (c : ℂ))) =
          K.constFun (-(2 * Complex.I * (c : ℂ))) := by
        have hsum : K.addFun (K.constFun (2 * Complex.I * (c : ℂ)))
            (K.constFun (-(2 * Complex.I * (c : ℂ)))) = K.zeroFun := by
          rw [← K.constFun_add, add_neg_cancel, K.constFun_zero]
        have h2 := congrArg
          (fun x => K.addFun (K.negFun (K.constFun (2 * Complex.I * (c : ℂ)))) x) hsum
        rw [← K.addFun_assoc, negFun_add, K.zeroFun_add, addFun_zero] at h2
        exact h2.symm
      have hstarIc : starRingEnd ℂ (-(Complex.I * (c : ℂ))) = Complex.I * (c : ℂ) := by
        simp
      have hsumIc : -(2 * Complex.I * (c : ℂ)) + Complex.I * (c : ℂ) = -(Complex.I * (c : ℂ)) := by
        ring
      show K.conjFun (K.addFun φ (K.constFun (-(Complex.I * (c : ℂ))))) =
        K.addFun φ (K.constFun (-(Complex.I * (c : ℂ))))
      rw [K.conjFun_add, K.conjFun_const, hstarIc, hconjφ, hneg_const,
        K.addFun_assoc, ← K.constFun_add, hsumIc]
    · show K.dbar (K.addFun φ (K.constFun (-(Complex.I * (c : ℂ))))) =
        K.smul01 (-(1 / 2 : ℂ)) X.contractOmega
      rw [K.dbar_add, K.dbar_const, K.add01_zero, hφ]

end MainTheorems

section ConcreteModel

private def smul3 (c : ℂ) (v : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (c * v.1, c * v.2.1, c * v.2.2)

private def smul2 (c : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (c * v.1, c * v.2)

private lemma real_sq_add_eq_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by
  have hx0 : x = 0 := le_antisymm (by
    have h1 := add_le_add_right hy x
    rw [add_zero, h] at h1
    exact h1) hx
  have hy0 : y = 0 := by
    rw [hx0, zero_add] at h
    exact h
  exact ⟨hx0, hy0⟩

private lemma complex_sq_eq_zero {z : ℂ} (h : z.re * z.re + z.im * z.im = 0) : z = 0 := by
  rcases real_sq_add_eq_zero (mul_self_nonneg z.re) (mul_self_nonneg z.im) h with ⟨hr, hi⟩
  exact Complex.ext (mul_self_eq_zero.mp hr) (mul_self_eq_zero.mp hi)

private lemma complex_mul_conj_add_eq_zero {a b c : ℂ}
    (h : starRingEnd ℂ a * a + starRingEnd ℂ b * b + starRingEnd ℂ c * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.zero_re, neg_mul, sub_neg_eq_add] at hre
  have ha : 0 ≤ a.re * a.re + a.im * a.im :=
    add_nonneg (mul_self_nonneg a.re) (mul_self_nonneg a.im)
  have hb : 0 ≤ b.re * b.re + b.im * b.im :=
    add_nonneg (mul_self_nonneg b.re) (mul_self_nonneg b.im)
  have hc : 0 ≤ c.re * c.re + c.im * c.im :=
    add_nonneg (mul_self_nonneg c.re) (mul_self_nonneg c.im)
  rcases real_sq_add_eq_zero (add_nonneg ha hb) hc hre with ⟨hab, hc0⟩
  rcases real_sq_add_eq_zero ha hb hab with ⟨ha0, hb0⟩
  exact ⟨complex_sq_eq_zero ha0, complex_sq_eq_zero hb0, complex_sq_eq_zero hc0⟩

private def concreteKahler : CompactKahlerDolbeault where
  Pt := Fin 3
  Fun := ℂ × ℂ × ℂ
  zeroFun := (0, 0, 0)
  addFun f g := f + g
  negFun f := -f
  addFun_comm f g := add_comm f g
  addFun_assoc f g h := add_assoc f g h
  zeroFun_add f := zero_add f
  addFun_neg f := add_neg_cancel f
  smulFun := smul3
  smulFun_add c f g := by
    rcases f with ⟨f0, f1, f2⟩; rcases g with ⟨g0, g1, g2⟩
    show (c * (f0 + g0), c * (f1 + g1), c * (f2 + g2)) =
      (c * f0 + c * g0, c * f1 + c * g1, c * f2 + c * g2)
    simp [mul_add]
  smulFun_neg c f := by
    rcases f with ⟨f0, f1, f2⟩
    show (c * -f0, c * -f1, c * -f2) = (-(c * f0), -(c * f1), -(c * f2))
    simp
  neg_smulFun c f := by
    rcases f with ⟨f0, f1, f2⟩
    show (-c * f0, -c * f1, -c * f2) = (-(c * f0), -(c * f1), -(c * f2))
    simp
  smulFun_smul a b f := by
    rcases f with ⟨f0, f1, f2⟩
    show (a * (b * f0), a * (b * f1), a * (b * f2)) =
      (a * b * f0, a * b * f1, a * b * f2)
    simp [mul_assoc]
  one_smulFun f := by
    rcases f with ⟨f0, f1, f2⟩
    show (1 * f0, 1 * f1, 1 * f2) = (f0, f1, f2)
    simp
  Form01 := ℂ × ℂ × ℂ
  zero01 := (0, 0, 0)
  add01 α β := α + β
  neg01 α := -α
  zero01_add α := zero_add α
  add01_zero α := add_zero α
  smul01 := smul3
  smul01_smul a b α := by
    rcases α with ⟨a0, a1, a2⟩
    show (a * (b * a0), a * (b * a1), a * (b * a2)) =
      (a * b * a0, a * b * a1, a * b * a2)
    simp [mul_assoc]
  one_smul01 α := by
    rcases α with ⟨a0, a1, a2⟩
    show (1 * a0, 1 * a1, 1 * a2) = (a0, a1, a2)
    simp
  Form10 := ℂ × ℂ × ℂ
  Form11 := ℂ × ℂ
  zero11 := (0, 0)
  add11 η ξ := η + ξ
  neg11 η := -η
  add11_comm η ξ := add_comm η ξ
  add11_assoc η ξ ζ := add_assoc η ξ ζ
  zero11_add η := zero_add η
  add11_neg η := add_neg_cancel η
  smul11 := smul2
  smul11_add c η ξ := by
    rcases η with ⟨e1, e2⟩; rcases ξ with ⟨x1, x2⟩
    show (c * (e1 + x1), c * (e2 + x2)) = (c * e1 + c * x1, c * e2 + c * x2)
    simp [mul_add]
  smul11_neg c η := by
    rcases η with ⟨e1, e2⟩
    show (c * -e1, c * -e2) = (-(c * e1), -(c * e2))
    simp
  neg_smul11 c η := by
    rcases η with ⟨e1, e2⟩
    show (-c * e1, -c * e2) = (-(c * e1), -(c * e2))
    simp
  smul11_smul a b η := by
    rcases η with ⟨e1, e2⟩
    show (a * (b * e1), a * (b * e2)) = (a * b * e1, a * b * e2)
    simp [mul_assoc]
  one_smul11 η := by
    rcases η with ⟨e1, e2⟩
    show (1 * e1, 1 * e2) = (e1, e2)
    simp
  smul11_zero c := by
    show (c * 0, c * 0) = (0, 0)
    simp
  eval f p := match p with
    | ⟨0, _⟩ => f.1 + f.2.1 + f.2.2
    | ⟨1, _⟩ => f.1 + Complex.I * f.2.1 - Complex.I * f.2.2
    | ⟨2, _⟩ => f.1 - f.2.1 - f.2.2
  constFun c := (c, 0, 0)
  eval_constFun c p := by
    rcases p with ⟨n, hn⟩
    match n, hn with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
    | n + 3, h => exact absurd h (by omega)
  constFun_add a b := by
    show (a + b, (0 : ℂ), (0 : ℂ)) = (a + b, 0 + 0, 0 + 0)
    simp
  constFun_zero := rfl
  smulFun_const a b := by
    show (a * b, a * 0, a * 0) = (a * b, 0, 0)
    simp
  conjFun f := (starRingEnd ℂ f.1, starRingEnd ℂ f.2.2, starRingEnd ℂ f.2.1)
  conjFun_conjFun f := by
    rcases f with ⟨f0, f1, f2⟩
    simp
  conjFun_add f g := by
    rcases f with ⟨f0, f1, f2⟩; rcases g with ⟨g0, g1, g2⟩
    show (starRingEnd ℂ (f0 + g0), starRingEnd ℂ (f2 + g2), starRingEnd ℂ (f1 + g1)) =
      (starRingEnd ℂ f0 + starRingEnd ℂ g0, starRingEnd ℂ f2 + starRingEnd ℂ g2,
        starRingEnd ℂ f1 + starRingEnd ℂ g1)
    simp
  conjFun_neg f := by
    rcases f with ⟨f0, f1, f2⟩
    show (starRingEnd ℂ (-f0), starRingEnd ℂ (-f2), starRingEnd ℂ (-f1)) =
      (-starRingEnd ℂ f0, -starRingEnd ℂ f2, -starRingEnd ℂ f1)
    simp
  conjFun_smul c f := by
    rcases f with ⟨f0, f1, f2⟩
    show (starRingEnd ℂ (c * f0), starRingEnd ℂ (c * f2), starRingEnd ℂ (c * f1)) =
      (starRingEnd ℂ c * starRingEnd ℂ f0, starRingEnd ℂ c * starRingEnd ℂ f2,
        starRingEnd ℂ c * starRingEnd ℂ f1)
    simp
  conjFun_const c := by
    show (starRingEnd ℂ c, starRingEnd ℂ (0 : ℂ), starRingEnd ℂ (0 : ℂ)) =
      (starRingEnd ℂ c, 0, 0)
    simp
  dbar f := (0, f.2.1, f.2.2)
  dbar_add f g := by
    rcases f with ⟨f0, f1, f2⟩; rcases g with ⟨g0, g1, g2⟩
    show ((0 : ℂ), f1 + g1, f2 + g2) = (0 + 0, f1 + g1, f2 + g2)
    simp
  dbar_neg f := by
    rcases f with ⟨f0, f1, f2⟩
    show ((0 : ℂ), -f1, -f2) = (-0, -f1, -f2)
    simp
  dbar_smul c f := by
    rcases f with ⟨f0, f1, f2⟩
    show ((0 : ℂ), c * f1, c * f2) = (c * 0, c * f1, c * f2)
    simp
  dbar_const _ := rfl
  del01 α := (α.2.1, α.2.2)
  del01_smul _ _ := rfl
  ddbar f := (f.2.1, f.2.2)
  del01_dbar _ := rfl
  ddbar_add _ _ := rfl
  ddbar_neg _ := rfl
  ddbar_smul _ _ := rfl
  conj11 η := (-starRingEnd ℂ η.2, -starRingEnd ℂ η.1)
  conj11_smul c η := by
    rcases η with ⟨e1, e2⟩
    show (-starRingEnd ℂ (c * e2), -starRingEnd ℂ (c * e1)) =
      (starRingEnd ℂ c * -starRingEnd ℂ e2, starRingEnd ℂ c * -starRingEnd ℂ e1)
    simp
  conj11_ddbar _ := rfl
  isDbarClosed01 _ := True
  isHarmonic01 α := α.2.1 = 0 ∧ α.2.2 = 0
  isHolomorphic10 β := β.2.1 = 0 ∧ β.2.2 = 0
  conj01 α := (starRingEnd ℂ α.1, starRingEnd ℂ α.2.2, starRingEnd ℂ α.2.1)
  kahler_conj_harmonic α hα := by
    rcases hα with ⟨h1, h2⟩
    exact ⟨by simp [h2], by simp [h1]⟩
  hodge_decomp_01 β _ := by
    rcases β with ⟨h, a1, a2⟩
    refine ⟨(h, 0, 0), (0, a1, a2), ⟨rfl, rfl⟩, ?_⟩
    show (h, a1, a2) = (h + 0, 0 + a1, 0 + a2)
    simp
  l2Inner α β :=
    starRingEnd ℂ α.1 * β.1 + starRingEnd ℂ α.2.1 * β.2.1 + starRingEnd ℂ α.2.2 * β.2.2
  l2Inner_add_right α β γ := by
    rcases α with ⟨a0, a1, a2⟩; rcases β with ⟨b0, b1, b2⟩; rcases γ with ⟨c0, c1, c2⟩
    show starRingEnd ℂ a0 * (b0 + c0) + starRingEnd ℂ a1 * (b1 + c1) +
      starRingEnd ℂ a2 * (b2 + c2) =
      (starRingEnd ℂ a0 * b0 + starRingEnd ℂ a1 * b1 + starRingEnd ℂ a2 * b2) +
      (starRingEnd ℂ a0 * c0 + starRingEnd ℂ a1 * c1 + starRingEnd ℂ a2 * c2)
    ring
  l2Inner_smul_right α c β := by
    rcases α with ⟨a0, a1, a2⟩; rcases β with ⟨b0, b1, b2⟩
    show starRingEnd ℂ a0 * (c * b0) + starRingEnd ℂ a1 * (c * b1) +
      starRingEnd ℂ a2 * (c * b2) =
      c * (starRingEnd ℂ a0 * b0 + starRingEnd ℂ a1 * b1 + starRingEnd ℂ a2 * b2)
    ring
  l2Inner_harmonic_exact α f hα := by
    rcases α with ⟨a0, a1, a2⟩; rcases f with ⟨f0, f1, f2⟩
    rcases hα with ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h1; subst h2
    simp
  l2Inner_self_eq_zero α h := by
    rcases α with ⟨a0, a1, a2⟩
    rcases complex_mul_conj_add_eq_zero h with ⟨h0, h1, h2⟩
    subst h0; subst h1; subst h2
    rfl
  intFun f := f.1
  intFun_zero := rfl
  intFun_const_eq_zero c h := h
  holomorphic_const f hf := by
    rcases f with ⟨f0, f1, f2⟩
    have h1 : f1 = 0 := congrArg (fun x : ℂ × ℂ × ℂ => x.2.1) hf
    have h2 : f2 = 0 := congrArg (fun x : ℂ × ℂ × ℂ => x.2.2) hf
    subst h1; subst h2
    exact ⟨f0, rfl⟩
  pluriharmonic_real_const f hreal hdd := by
    rcases f with ⟨f0, f1, f2⟩
    have h1 : f1 = 0 := congrArg Prod.fst hdd
    have h2 : f2 = 0 := congrArg Prod.snd hdd
    subst h1; subst h2
    have h0 : starRingEnd ℂ f0 = f0 := congrArg Prod.fst hreal
    refine ⟨f0.re, ?_⟩
    have hre : f0 = (f0.re : ℂ) := (Complex.conj_eq_iff_re.mp h0).symm
    rw [← hre]

private def mkVanishingField (c₁ c₂ : ℂ) : HolVecField concreteKahler where
  vanishesAt p := p = (0 : Fin 3)
  contractOmega := (0, c₁, c₂)
  contractOmega_closed := trivial
  pair10 β :=
    let s := β.2.2 * c₁ + β.2.1 * c₂
    (s, -s, 0)
  pair10_holomorphic β hβ := by
    rcases β with ⟨b0, b1, b2⟩
    rcases hβ with ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h1; subst h2
    show ((0 : ℂ), -(0 * c₁ + 0 * c₂), (0 : ℂ)) = (0, 0, 0)
    simp
  pair10_vanish β p hp := by
    subst hp
    show (β.2.2 * c₁ + β.2.1 * c₂) + -(β.2.2 * c₁ + β.2.1 * c₂) + 0 = 0
    ring
  l2_contract_identity α := by
    rcases α with ⟨a0, a1, a2⟩
    show starRingEnd ℂ a0 * 0 + starRingEnd ℂ a1 * c₁ + starRingEnd ℂ a2 * c₂ =
      starRingEnd ℂ a1 * c₁ + starRingEnd ℂ a2 * c₂
    ring

private def nonVanishingField : HolVecField concreteKahler where
  vanishesAt _ := False
  contractOmega := (1, 0, 0)
  contractOmega_closed := trivial
  pair10 β := (β.1, 0, 0)
  pair10_holomorphic _ _ := rfl
  pair10_vanish _ _ hp := hp.elim
  l2_contract_identity α := by
    rcases α with ⟨a0, a1, a2⟩
    show starRingEnd ℂ a0 * 1 + starRingEnd ℂ a1 * 0 + starRingEnd ℂ a2 * 0 = starRingEnd ℂ a0
    ring

private lemma concrete_kahler_witness :
    ∃ (K : CompactKahlerDolbeault) (α₀ : K.Form01) (X₀ Xε Y : HolVecField K),
      K.isHarmonic01 α₀ ∧ α₀ ≠ K.zero01 ∧
      (∃ p : K.Pt, X₀.vanishesAt p) ∧ lieReOmega K X₀ = K.zero11 ∧ HasRealPotential K X₀ ∧
      (∃ p : K.Pt, Xε.vanishesAt p) ∧ lieReOmega K Xε ≠ K.zero11 ∧
        HasComplexPotential K Xε ∧ ¬ HasRealPotential K Xε ∧
      (∀ p : K.Pt, ¬ Y.vanishesAt p) ∧ ¬ HasComplexPotential K Y := by
  let K := concreteKahler
  let α₀ : K.Form01 := (1, 0, 0)
  let X₀ : HolVecField K := mkVanishingField (-2) (-2)
  let Xε : HolVecField K := mkVanishingField (-2 * Complex.I) (-2 * Complex.I)
  let Y : HolVecField K := nonVanishingField
  have hα₀_harm : K.isHarmonic01 α₀ := ⟨rfl, rfl⟩
  have hα₀_ne : α₀ ≠ K.zero01 := by
    intro h
    have h1 : (1 : ℂ) = 0 := congrArg Prod.fst h
    exact one_ne_zero h1
  have hX₀_van : ∃ p : K.Pt, X₀.vanishesAt p := ⟨(0 : Fin 3), rfl⟩
  have hX₀_lie : lieReOmega K X₀ = K.zero11 := by
    unfold lieReOmega
    show ((1 / 2 : ℂ) * (-2) + (1 / 2 : ℂ) * (-starRingEnd ℂ (-2)),
          (1 / 2 : ℂ) * (-2) + (1 / 2 : ℂ) * (-starRingEnd ℂ (-2))) = (0, 0)
    simp only [map_neg, map_ofNat]
    ext <;> ring
  have hX₀_real : HasRealPotential K X₀ :=
    (hasRealPotential_iff_lieReOmega_zero K X₀ hX₀_van).mpr hX₀_lie
  have hXε_van : ∃ p : K.Pt, Xε.vanishesAt p := ⟨(0 : Fin 3), rfl⟩
  have hXε_lie : lieReOmega K Xε ≠ K.zero11 := by
    intro h
    unfold lieReOmega at h
    have h1 := congrArg Prod.fst h
    change (1 / 2 : ℂ) * (-2 * Complex.I) +
      (1 / 2 : ℂ) * (-starRingEnd ℂ (-2 * Complex.I)) = 0 at h1
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_I] at h1
    have h2 : (-2 : ℂ) * Complex.I = 0 := by
      have hcalc : (1 / 2 : ℂ) * (-2 * Complex.I) + (1 / 2 : ℂ) * -(-2 * -Complex.I) =
          (-2 : ℂ) * Complex.I := by ring
      rw [← hcalc]
      exact h1
    have hI : Complex.I = 0 := by
      have := congrArg (fun z : ℂ => -(1 / 2 : ℂ) * z) h2
      have hm : -(1 / 2 : ℂ) * ((-2 : ℂ) * Complex.I) = Complex.I := by ring
      rw [hm, mul_zero] at this
      exact this
    exact Complex.I_ne_zero hI
  have hXε_cplx : HasComplexPotential K Xε :=
    lebrun_simanca_complex_potential K Xε hXε_van
  have hXε_not_real : ¬ HasRealPotential K Xε := by
    intro hr
    exact hXε_lie ((hasRealPotential_iff_lieReOmega_zero K Xε hXε_van).mp hr)
  have hY_nvan : ∀ p : K.Pt, ¬ Y.vanishesAt p := fun _ h => h
  have hY_npot : ¬ HasComplexPotential K Y := by
    intro hp
    have h0 := albanese_obstruction_vanishes K Y hp α₀ hα₀_harm
    have h1 : (1 : ℂ) = 0 := by
      have := congrArg Prod.fst h0
      simp [K, Y, α₀, concreteKahler, nonVanishingField] at this
    exact one_ne_zero h1
  exact ⟨K, α₀, X₀, Xε, Y, hα₀_harm, hα₀_ne, hX₀_van, hX₀_lie, hX₀_real,
    hXε_van, hXε_lie, hXε_cplx, hXε_not_real, hY_nvan, hY_npot⟩

end ConcreteModel

end OMA.P_mo_185585

theorem OMA.solution : type_of% @OMA.S_mo_185585.main :=
  ⟨OMA.P_mo_185585.lebrun_simanca_complex_potential,
   OMA.P_mo_185585.albanese_obstruction_vanishes,
   OMA.P_mo_185585.lieReOmega_eq_ddbar_imPart,
   OMA.P_mo_185585.hasRealPotential_iff_lieReOmega_zero,
   OMA.P_mo_185585.concrete_kahler_witness⟩
