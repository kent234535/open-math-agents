import OMAStatements.S_mo_504608

namespace OMA.S_mo_504608

/-! ### 1. Symplectic intersection form: alternation and skew-symmetry -/

private theorem part1_sympFormZ_alt_skew (g : ℕ) (x y : Lattice g) :
    sympFormZ g x x = 0 ∧ sympFormZ g x y = -sympFormZ g y x := by
  constructor
  · unfold sympFormZ
    refine Finset.sum_eq_zero fun i _ => by ring
  · unfold sympFormZ
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

/-! ### 2. Canonical symplectic bases and Poincaré duality $\mu_g$ -/

private def basisA (g : ℕ) (i : Fin g) : Lattice g :=
  (fun j => if j = i then 1 else 0, fun _ => 0)

private def basisB (g : ℕ) (i : Fin g) : Lattice g :=
  (fun _ => 0, fun j => if j = i then 1 else 0)

private theorem sympFormZ_basisA (g : ℕ) (x : Lattice g) (i : Fin g) :
    sympFormZ g x (basisA g i) = -x.2 i := by
  unfold sympFormZ basisA
  dsimp only
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem sympFormZ_basisB (g : ℕ) (x : Lattice g) (i : Fin g) :
    sympFormZ g x (basisB g i) = x.1 i := by
  unfold sympFormZ basisB
  dsimp only
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem lattice_basis_decomp (g : ℕ) (y : Lattice g) :
    y = ∑ i : Fin g, (y.1 i • basisA g i + y.2 i • basisB g i) := by
  apply Prod.ext
  · funext j
    rw [Prod.fst_sum]
    simp only [Finset.sum_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, basisA, basisB]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hji : j ≠ i := hij.symm
      simp [hji]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · funext j
    rw [Prod.snd_sum]
    simp only [Finset.sum_apply, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, basisA, basisB]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hji : j ≠ i := hij.symm
      simp [hji]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

private theorem part2_poincareMu_bijective (g : ℕ) :
    Function.Bijective (poincareMu g) := by
  constructor
  · intro x₁ x₂ h
    apply Prod.ext
    · funext i
      have hi : poincareMu g x₁ (basisB g i) = poincareMu g x₂ (basisB g i) :=
        congrArg (fun f : H1CohomZ g => f (basisB g i)) h
      change sympFormZ g x₁ (basisB g i) = sympFormZ g x₂ (basisB g i) at hi
      rwa [sympFormZ_basisB, sympFormZ_basisB] at hi
    · funext i
      have hi : poincareMu g x₁ (basisA g i) = poincareMu g x₂ (basisA g i) :=
        congrArg (fun f : H1CohomZ g => f (basisA g i)) h
      change sympFormZ g x₁ (basisA g i) = sympFormZ g x₂ (basisA g i) at hi
      rw [sympFormZ_basisA, sympFormZ_basisA] at hi
      exact neg_inj.mp hi
  · intro φ
    let x : Lattice g := (fun i => φ (basisB g i), fun i => -φ (basisA g i))
    refine ⟨x, ?_⟩
    ext y
    conv_rhs => rw [lattice_basis_decomp g y]
    rw [map_sum]
    change ∑ i : Fin g, (φ (basisB g i) * y.2 i - (-φ (basisA g i)) * y.1 i) =
      ∑ i : Fin g, φ (y.1 i • basisA g i + y.2 i • basisB g i)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id]
    ring

/-! ### 3. Real symplectic duality, unimodularity, and dual Jacobian torus isomorphism -/

private noncomputable def realBasisA (g : ℕ) (i : Fin g) : RealH1 g :=
  embedLattice g (basisA g i)

private noncomputable def realBasisB (g : ℕ) (i : Fin g) : RealH1 g :=
  embedLattice g (basisB g i)

private theorem realH1_basis_decomp (g : ℕ) (v : RealH1 g) :
    v = ∑ i : Fin g, (v.1 i • realBasisA g i + v.2 i • realBasisB g i) := by
  apply Prod.ext
  · funext j
    rw [Prod.fst_sum]
    simp only [Finset.sum_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, realBasisA, realBasisB, embedLattice, basisA, basisB, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hji : j ≠ i := hij.symm
      simp [hji]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · funext j
    rw [Prod.snd_sum]
    simp only [Finset.sum_apply, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, realBasisA, realBasisB, embedLattice, basisA, basisB, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hji : j ≠ i := hij.symm
      simp [hji]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

private theorem sympFormR_realBasisA (g : ℕ) (v : RealH1 g) (i : Fin g) :
    sympFormR g v (realBasisA g i) = -v.2 i := by
  unfold sympFormR realBasisA embedLattice basisA
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem sympFormR_realBasisB (g : ℕ) (v : RealH1 g) (i : Fin g) :
    sympFormR g v (realBasisB g i) = v.1 i := by
  unfold sympFormR realBasisB embedLattice basisB
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem sympFormR_embed (g : ℕ) (x y : Lattice g) :
    sympFormR g (embedLattice g x) (embedLattice g y) = (sympFormZ g x y : ℝ) := by
  unfold sympFormR sympFormZ embedLattice
  simp

private noncomputable def sympDualRInv (g : ℕ) : RealH1Cohom g →+ RealH1 g where
  toFun := fun φ => (fun i => φ (realBasisB g i), fun i => -φ (realBasisA g i))
  map_zero' := by ext i <;> simp
  map_add' := fun φ₁ φ₂ => by
    apply Prod.ext
    · funext i; simp
    · funext i; simp; ring

private theorem sympDualR_left_inv (g : ℕ) (v : RealH1 g) :
    sympDualRInv g (sympDualR g v) = v := by
  apply Prod.ext
  · funext i
    change sympFormR g v (realBasisB g i) = v.1 i
    exact sympFormR_realBasisB g v i
  · funext i
    change -sympFormR g v (realBasisA g i) = v.2 i
    rw [sympFormR_realBasisA g v i, neg_neg]

private theorem sympDualR_right_inv (g : ℕ) (φ : RealH1Cohom g) :
    sympDualR g (sympDualRInv g φ) = φ := by
  ext v
  conv_rhs => rw [realH1_basis_decomp g v]
  rw [map_sum]
  change ∑ i : Fin g, (φ (realBasisB g i) * v.2 i - (-φ (realBasisA g i)) * v.1 i) =
    ∑ i : Fin g, φ (v.1 i • realBasisA g i + v.2 i • realBasisB g i)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

private theorem part3_integralDual_iff (g : ℕ) (φ : RealH1Cohom g) :
    φ ∈ integralDualSubgroup g ↔ ∃ x : Lattice g, sympDualR g (embedLattice g x) = φ := by
  constructor
  · intro hφ
    have hA : ∀ i : Fin g, ∃ b : ℤ, φ (realBasisA g i) = b :=
      fun i => hφ (basisA g i)
    have hB : ∀ i : Fin g, ∃ a : ℤ, φ (realBasisB g i) = a :=
      fun i => hφ (basisB g i)
    let x : Lattice g :=
      (fun i => Classical.choose (hB i), fun i => -Classical.choose (hA i))
    refine ⟨x, ?_⟩
    have hx : embedLattice g x = sympDualRInv g φ := by
      apply Prod.ext
      · funext i
        change ((Classical.choose (hB i) : ℤ) : ℝ) = φ (realBasisB g i)
        exact (Classical.choose_spec (hB i)).symm
      · funext i
        change ((-Classical.choose (hA i) : ℤ) : ℝ) = -φ (realBasisA g i)
        rw [Int.cast_neg]
        exact congrArg Neg.neg (Classical.choose_spec (hA i)).symm
    rw [hx, sympDualR_right_inv]
  · rintro ⟨x, rfl⟩ y
    refine ⟨sympFormZ g x y, ?_⟩
    exact sympFormR_embed g x y

private theorem part4_jac_iso_dual (g : ℕ) :
    ∃ Φ : JacTorus g ≃+ DualJacTorus g,
      ∀ v : RealH1 g, Φ (QuotientAddGroup.mk v) = QuotientAddGroup.mk (sympDualR g v) := by
  let fwd : JacTorus g →+ DualJacTorus g :=
    QuotientAddGroup.lift (latticeSubgroup g)
      ((QuotientAddGroup.mk' (integralDualSubgroup g)).comp (sympDualR g).toAddMonoidHom)
      (fun v hv => by
        rcases hv with ⟨x, rfl⟩
        change QuotientAddGroup.mk (sympDualR g (embedLattice g x)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact (part3_integralDual_iff g _).mpr ⟨x, rfl⟩)
  let bwd : DualJacTorus g →+ JacTorus g :=
    QuotientAddGroup.lift (integralDualSubgroup g)
      ((QuotientAddGroup.mk' (latticeSubgroup g)).comp (sympDualRInv g))
      (fun φ hφ => by
        obtain ⟨x, hx⟩ := (part3_integralDual_iff g φ).mp hφ
        change QuotientAddGroup.mk (sympDualRInv g φ) = 0
        rw [QuotientAddGroup.eq_zero_iff, ← hx, sympDualR_left_inv]
        exact ⟨x, rfl⟩)
  have hleft : ∀ z : JacTorus g, bwd (fwd z) = z := fun z =>
    Quotient.inductionOn' z fun v => by
      change QuotientAddGroup.mk (sympDualRInv g (sympDualR g v)) = QuotientAddGroup.mk v
      rw [sympDualR_left_inv]
  have hright : ∀ w : DualJacTorus g, fwd (bwd w) = w := fun w =>
    Quotient.inductionOn' w fun φ => by
      change QuotientAddGroup.mk (sympDualR g (sympDualRInv g φ)) = QuotientAddGroup.mk φ
      rw [sympDualR_right_inv]
  exact ⟨{ toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright, map_add' := fwd.map_add }, fun _ => rfl⟩

/-! ### 4. Abel-Jacobi basepoint independence and degree-$0 \leftrightarrow$ degree-$d$ shift -/

private theorem abelJacobiExt_shift {X : Type} {g : ℕ}
    (u : X → JacTorus g) (c : JacTorus g) (D : X →₀ ℤ) :
    abelJacobiExt (fun p => u p + c) D = abelJacobiExt u D + (divDeg D) • c := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, ih₁, ih₂, add_zsmul]
    exact add_add_add_comm _ _ _ _
  | single p n =>
    simp [abelJacobiExt, divDeg, zsmul_add]

private theorem part5_abelJacobi_basepoint_indep (X : Type) (g : ℕ)
    (u : X → JacTorus g) (c : JacTorus g) (D : X →₀ ℤ) (hdeg : divDeg D = 0) :
    abelJacobiExt (fun p => u p + c) D = abelJacobiExt u D := by
  rw [abelJacobiExt_shift, hdeg, zero_zsmul, add_zero]

private theorem part6_div0_equiv_divd (X : Type) (g : ℕ)
    (u : X → JacTorus g) (p₀ : X) (d : ℤ) (hu0 : u p₀ = 0) :
    ∃ e : { D : X →₀ ℤ // divDeg D = 0 } ≃ { D : X →₀ ℤ // divDeg D = d },
      ∀ D : { D : X →₀ ℤ // divDeg D = 0 },
        abelJacobiExt u (e D).val = abelJacobiExt u D.val := by
  let e : { D : X →₀ ℤ // divDeg D = 0 } ≃ { D : X →₀ ℤ // divDeg D = d } :=
    { toFun := fun D =>
        ⟨D.val + Finsupp.single p₀ d, by
          rw [map_add, D.property, zero_add]
          simp [divDeg]⟩
      invFun := fun D =>
        ⟨D.val - Finsupp.single p₀ d, by
          rw [map_sub, D.property]
          simp [divDeg]⟩
      left_inv := fun D => Subtype.ext (add_sub_cancel_right D.val (Finsupp.single p₀ d))
      right_inv := fun D => Subtype.ext (sub_add_cancel D.val (Finsupp.single p₀ d)) }
  refine ⟨e, fun D => ?_⟩
  change abelJacobiExt u (D.val + Finsupp.single p₀ d) = abelJacobiExt u D.val
  rw [map_add]
  simp [abelJacobiExt, hu0]

/-! ### 5. Concrete genus-1 torsion and genus-1/2 non-degeneracy checks -/

private theorem part7_genus1_torsion :
    halfPeriod1 ≠ 0 ∧ halfPeriod1 + halfPeriod1 = 0 ∧
      QuotientAddGroup.mk (s := integralDualSubgroup 1)
        (sympDualR 1 (fun _ => (1 / 2 : ℝ), fun _ => (0 : ℝ))) ≠ 0 := by
  have hne : halfPeriod1 ≠ 0 := by
    intro h0
    unfold halfPeriod1 at h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    rcases h0 with ⟨x, hx⟩
    have hx0 : (x.1 0 : ℝ) = (1 / 2 : ℝ) :=
      congrFun (congrArg Prod.fst hx) 0
    have h2 : ((2 * x.1 0 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      rw [hx0]
      norm_num
    have hint : 2 * x.1 0 = 1 := Int.cast_injective h2
    omega
  have h2tor : halfPeriod1 + halfPeriod1 = 0 := by
    unfold halfPeriod1
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
    refine ⟨(fun _ => 1, fun _ => 0), ?_⟩
    apply Prod.ext <;> funext i <;> simp [embedLattice]
    norm_num
  obtain ⟨Φ, hΦ⟩ := part4_jac_iso_dual 1
  have hdual_ne : QuotientAddGroup.mk (s := integralDualSubgroup 1)
      (sympDualR 1 (fun _ => (1 / 2 : ℝ), fun _ => (0 : ℝ))) ≠ 0 := by
    intro h0
    apply hne
    apply Φ.injective
    rw [map_zero]
    exact (hΦ (fun _ => (1 / 2 : ℝ), fun _ => (0 : ℝ))).trans h0
  exact ⟨hne, h2tor, hdual_ne⟩

private theorem part8_concrete_eval :
    poincareMu 1 (fun _ => 1, fun _ => 0) (fun _ => 0, fun _ => 1) = 1 ∧
      poincareMu 2
        (fun i => if i.val = 0 then 1 else 0, fun _ => 0)
        (fun _ => 0, fun i => if i.val = 0 then 1 else 0) = 1 := by
  constructor
  · change sympFormZ 1 (fun _ => 1, fun _ => 0) (fun _ => 0, fun _ => 1) = 1
    decide
  · change sympFormZ 2
      (fun i => if i.val = 0 then 1 else 0, fun _ => 0)
      (fun _ => 0, fun i => if i.val = 0 then 1 else 0) = 1
    decide

end OMA.S_mo_504608

theorem OMA.solution : type_of% @OMA.S_mo_504608.main := by
  exact ⟨OMA.S_mo_504608.part1_sympFormZ_alt_skew,
    OMA.S_mo_504608.part2_poincareMu_bijective,
    OMA.S_mo_504608.part3_integralDual_iff,
    OMA.S_mo_504608.part4_jac_iso_dual,
    OMA.S_mo_504608.part5_abelJacobi_basepoint_indep,
    OMA.S_mo_504608.part6_div0_equiv_divd,
    OMA.S_mo_504608.part7_genus1_torsion,
    OMA.S_mo_504608.part8_concrete_eval⟩
