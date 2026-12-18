import OMAStatements.S_mo_420525

/-!
# Proof of MathOverflow 420525: Poincaré Dual of the Alexander Dual of a Knot via a Seifert Surface

We prove all four parts of `OMA.S_mo_420525.main` from first principles (zero `Classical.choice`):
1. **Simplicial Boundary–Cap Sign Identity on `Δ³`**: Direct verification using the cocycle
   relation `φ(1,2) - φ(0,2) + φ(0,1) = 0` on the face `(0, 1, 2)`.
2. **Explicit Triangulated Torus `T² = S¹ × S¹` Homology, Cohomology, and Cap Product**:
   Proving `H₂(T²; ℤ) = ℤ·[T²]`, `ker(π₁) = im(∂₂)`, Kronecker duality, and the exact torus cap
   product isomorphism `a^* ⌢ [T²] = b`, `b^* ⌢ [T²] = -a`.
3. **Poincaré Dual of the Alexander Dual Equals the Seifert Surface Class**:
   Deriving `F^*(i^*([μ_K^*])) = a^*`, computing
   `∂₂([μ_K^*] ⌢ [X_K]) = -(i^*([μ_K^*]) ⌢ (-F_*[T²])) = F_*(a^* ⌢ [T²]) = [λ_K] = ∂₂([F'_K])`,
   and concluding `[μ_K^*] ⌢ [X_K] = [F'_K]` by injectivity of `∂₂`.
4. **Non-Vacuity Witness**: Concrete realization of `KnotComplementData` by the unknot complement
   `X_U ≅ S¹ × D²` with nonzero Seifert disk class `1 ≠ 0`.
-/

open OMA.S_mo_420525

namespace OMA.P_mo_420525

/-! ## 1. Part 1: Simplicial Alexander–Whitney Boundary–Cap Sign Identity on `Δ³` -/

private theorem part1_simplex3_bdry_cap (φ : Simplex3Cochain1) (hφ : IsSimplex3Cocycle1 φ)
    (p q : Fin 4) :
    simplex3BdryOfCap φ p q = -(simplex3CapOfBdry φ p q) := by
  have h012 : φ.val ⟨1, by decide⟩ ⟨2, by decide⟩ - φ.val ⟨0, by decide⟩ ⟨2, by decide⟩ +
      φ.val ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 :=
    hφ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
  unfold simplex3BdryOfCap simplex3CapOfBdry
  by_cases h23 : p.val = 2 ∧ q.val = 3
  · simp only [h23, and_self, ↓reduceIte]
    omega
  · simp only [h23, ↓reduceIte]
    by_cases h13 : p.val = 1 ∧ q.val = 3
    · simp only [h13, and_self, ↓reduceIte]
    · simp only [h13, ↓reduceIte]
      by_cases h12 : p.val = 1 ∧ q.val = 2
      · simp only [h12, and_self, ↓reduceIte]
        omega
      · simp only [h12, ↓reduceIte]
        rfl

/-! ## 2. Part 2: Explicit Triangulated Torus `T²` Homology, Cohomology, and Cap Product -/

private theorem torus_H2_gen (σ : TorusH2) : ∃ n : Int, σ.chain = ⟨n, -n⟩ := by
  refine ⟨σ.chain.cPlus, ?_⟩
  have hca := congrArg TorusC1.ca σ.isCycle
  dsimp only [torusBdry2] at hca
  cases h : σ.chain with
  | mk cp cm =>
    rw [h] at hca
    dsimp only at hca ⊢
    have hcm : cm = -cp := by omega
    rw [hcm]

private theorem torus_ker_projH1 (c : TorusC1) :
    torusProjH1 c = (0, 0) ↔ ∃ σ : TorusC2, torusBdry2 σ = c := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [torusProjH1] at h1 h2
    refine ⟨⟨c.ca, 0⟩, ?_⟩
    cases c with
    | mk ca cb cd =>
      dsimp only [torusBdry2] at h1 h2 ⊢
      have hcb : cb = ca := by omega
      have hcd : cd = -ca := by omega
      rw [hcb, hcd, Int.add_zero]
  · rintro ⟨σ, rfl⟩
    dsimp only [torusProjH1, torusBdry2]
    exact Prod.ext (by omega) (by omega)

private theorem torus_eval_eq_kron (φ : TorusH1Coh) (c : TorusC1) :
    torusEvalChain φ c = torusKron φ (torusProjH1 c) := by
  dsimp only [torusEvalChain, torusKron, torusProjH1]
  have hvd : φ.vd = φ.va + φ.vb := by
    have hc := φ.isCocycle
    omega
  rw [hvd, Int.mul_add, Int.mul_add, Int.add_mul]
  omega

private theorem torus_kron_char_aDual (φ : TorusH1Coh)
    (ha : torusKron φ torusA = 1) (hb : torusKron φ torusB = 0) :
    φ = torusADual := by
  dsimp only [torusKron, torusA, torusB] at ha hb
  have hva : φ.va = 1 := by
    rw [Int.mul_one, Int.mul_zero, Int.add_zero] at ha
    exact ha
  have hvb : φ.vb = 0 := by
    rw [Int.mul_zero, Int.mul_one, Int.zero_add] at hb
    exact hb
  have hvd : φ.vd = 1 := by
    have hc := φ.isCocycle
    omega
  cases φ with
  | mk va vb vd _ =>
    dsimp only at hva hvb hvd
    subst hva; subst hvb; subst hvd
    rfl

private theorem torus_cap_basis :
    torusCap torusADual torusFund = torusB ∧
    torusCap torusBDual torusFund = torusH1Grp.neg torusA := by
  exact ⟨rfl, rfl⟩

private def torusCapInv (x : Int × Int) : TorusH1Coh where
  va := x.2
  vb := -x.1
  vd := x.2 + (-x.1)
  isCocycle := by omega

private theorem torus_cap_bijection :
    ∃ inv : Int × Int → TorusH1Coh,
      (∀ φ : TorusH1Coh, inv (torusCap φ torusFund) = φ) ∧
      (∀ x : Int × Int, torusCap (inv x) torusFund = x) := by
  refine ⟨torusCapInv, ?_, ?_⟩
  · intro φ
    cases φ with
    | mk va vb vd hcoc =>
      dsimp only [torusCapInv, torusCap, torusProjH1, torusCapChain, torusFund]
      rw [TorusH1Coh.mk.injEq]
      have h1 : 1 * va + 0 = va := by omega
      have h2 : -((-1) * vb + 0) = vb := by omega
      have h3 : (1 * va + 0) + -((-1) * vb + 0) = vd := by omega
      exact ⟨h1, h2, h3⟩
  · intro x
    cases x with
    | mk x1 x2 =>
      dsimp only [torusCapInv, torusCap, torusProjH1, torusCapChain, torusFund]
      exact Prod.ext (by omega) (by omega)

/-! ## 3. Part 3: Main Theorem for Any Oriented Knot Complement -/

private theorem ab_neg_neg (G : AbGrp) (x : G.Carrier) : G.neg (G.neg x) = x := by
  calc G.neg (G.neg x)
    _ = G.add (G.neg (G.neg x)) G.zero := (G.add_zero _).symm
    _ = G.add (G.neg (G.neg x)) (G.add (G.neg x) x) := by rw [G.add_left_neg]
    _ = G.add (G.add (G.neg (G.neg x)) (G.neg x)) x := (G.add_assoc _ _ _).symm
    _ = G.add G.zero x := by rw [G.add_left_neg]
    _ = x := G.zero_add x

private theorem part3_knot_poincare_seifert (K : KnotComplementData) :
    K.FStar.toFun (K.iStar.toFun K.muStar) = torusADual ∧
    K.bdry2.toFun (K.capX K.muStar K.fundX) = K.longitude ∧
    K.capX K.muStar K.fundX = K.seifertClass ∧
    (∀ s : K.H2Rel.Carrier, K.bdry2.toFun s = K.longitude →
      s = K.capX K.muStar K.fundX) ∧
    K.kronX K.muStar (K.iPush.toFun K.meridian) = 1 := by
  -- Step 1: Identify `F^*(i^*([μ_K^*])) = [S¹ × {★}]^*` via Kronecker naturality.
  have hFStar_a : torusKron (K.FStar.toFun (K.iStar.toFun K.muStar)) torusA = 1 := by
    rw [K.kron_F_nat, K.kron_i_nat]
    exact K.kron_muStar_meridian
  have hFStar_b : torusKron (K.FStar.toFun (K.iStar.toFun K.muStar)) torusB = 0 := by
    rw [K.kron_F_nat, K.kron_i_nat, ← K.bdry2_seifert, K.exact_i_bdry2, K.kronX_zero_right]
  have hFStar : K.FStar.toFun (K.iStar.toFun K.muStar) = torusADual :=
    torus_kron_char_aDual _ hFStar_a hFStar_b
  -- Step 2: Compute `∂₂([μ_K^*] ⌢ [X_K]) = [λ_K]` using almost-naturality, orientation reversal,
  -- projection formula, and the torus cap product `a^* ⌢ [T²] = b`.
  have hbdry : K.bdry2.toFun (K.capX K.muStar K.fundX) = K.longitude := by
    calc K.bdry2.toFun (K.capX K.muStar K.fundX)
      _ = K.H1Bdry.neg (K.capBdry (K.iStar.toFun K.muStar) (K.bdry3.toFun K.fundX)) :=
            K.pd_almost_nat K.muStar
      _ = K.H1Bdry.neg (K.capBdry (K.iStar.toFun K.muStar)
            (K.H2Bdry.neg (K.FPush2.toFun torusFund))) := by
            rw [K.bdry3_fundX]
      _ = K.H1Bdry.neg (K.H1Bdry.neg
            (K.capBdry (K.iStar.toFun K.muStar) (K.FPush2.toFun torusFund))) := by
            rw [K.capBdry_neg_right]
      _ = K.capBdry (K.iStar.toFun K.muStar) (K.FPush2.toFun torusFund) :=
            ab_neg_neg K.H1Bdry _
      _ = K.FPush1.toFun (torusCap (K.FStar.toFun (K.iStar.toFun K.muStar)) torusFund) :=
            K.cap_F_nat (K.iStar.toFun K.muStar) torusFund
      _ = K.FPush1.toFun (torusCap torusADual torusFund) := by rw [hFStar]
      _ = K.FPush1.toFun torusB := by rw [torus_cap_basis.1]
      _ = K.longitude := rfl
  -- Step 3: Conclude `[μ_K^*] ⌢ [X_K] = [F'_K]` by injectivity of `∂₂`.
  have hcap_eq : K.capX K.muStar K.fundX = K.seifertClass :=
    K.bdry2_inj _ _ (hbdry.trans K.bdry2_seifert.symm)
  -- Step 4: Uniqueness of any relative `2`-class bounding `[λ_K]`.
  have huniq : ∀ s : K.H2Rel.Carrier, K.bdry2.toFun s = K.longitude →
      s = K.capX K.muStar K.fundX := fun s hs =>
    K.bdry2_inj s (K.capX K.muStar K.fundX) (hs.trans hbdry.symm)
  exact ⟨hFStar, hbdry, hcap_eq, huniq, K.kron_muStar_meridian⟩

/-! ## 4. Part 4: Concrete Non-Vacuity Witness (Unknot Complement `X_U ≅ S¹ × D²`) -/

private def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

private def idAbHom (G : AbGrp) : AbHom G G where
  toFun := fun x => x
  map_add := fun _ _ => rfl

/-- Concrete `KnotComplementData` for the unknot `U ⊂ S³`, whose complement is the solid torus
    `X_U ≅ S¹ × D²` with meridian `a ↦ 1 ∈ H₁(X_U) = ℤ`, longitude `b ↦ 0`, and Seifert disk
    `D²` generating `H₂(X_U, ∂X_U) = ℤ` with `∂₂([D²]) = [b]`. -/
private def unknotComplementData : KnotComplementData where
  H1X := intAbGrp
  H2Rel := intAbGrp
  H3Rel := intAbGrp
  H1CohX := intAbGrp
  H1Bdry := torusH1Grp
  H2Bdry := torusH2Grp
  H1CohBdry := torusH1CohGrp
  bdry2 :=
    { toFun := fun k => (0, k)
      map_add := fun _ _ => rfl }
  bdry3 :=
    { toFun := fun (k : Int) => ⟨⟨-k, k⟩, by
        dsimp only [torusBdry2]
        have h : -k + k = 0 := Int.add_left_neg k
        rw [h]; rfl⟩
      map_add := fun (x y : Int) =>
        (TorusH2.mk.injEq _ _ _ _).mpr
          ((TorusC2.mk.injEq _ _ _ _).mpr ⟨by change -(x + y) = -x + -y; omega, rfl⟩) }
  iPush :=
    { toFun := fun p => p.1
      map_add := fun _ _ => rfl }
  iStar :=
    { toFun := fun (c : Int) => ⟨c, 0, c, by omega⟩
      map_add := fun (x y : Int) =>
        (TorusH1Coh.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩ }
  FPush1 := idAbHom torusH1Grp
  FPush2 := idAbHom torusH2Grp
  FStar := idAbHom torusH1CohGrp
  kronX := fun (c a : Int) => c * a
  kronBdry := torusKron
  capX := fun (c n : Int) => c * n
  capBdry := torusCap
  fundX := (1 : Int)
  muStar := (1 : Int)
  seifertClass := (1 : Int)
  kronX_zero_right := fun (c : Int) => Int.mul_zero c
  kron_i_nat := fun (c : Int) p => by
    dsimp only [torusKron]
    rw [Int.zero_mul, Int.add_zero]
  kron_F_nat := fun _ _ => rfl
  capBdry_neg_right := fun φ σ => by
    rcases σ with ⟨⟨cp, cm⟩, _⟩
    dsimp only [torusCap, torusProjH1, torusCapChain, torusH2Grp, torusH1Grp]
    exact Prod.ext
      (by dsimp only; rw [Int.add_zero, Int.add_zero, Int.neg_mul])
      (by dsimp only; rw [Int.add_zero, Int.add_zero, Int.neg_mul])
  cap_F_nat := fun _ _ => rfl
  pd_almost_nat := fun (α : Int) => by
    dsimp only [torusCap, torusProjH1, torusCapChain, torusH1Grp]
    exact Prod.ext (by omega)
      (by dsimp only; rw [Int.mul_one, Int.add_zero, Int.neg_mul, Int.one_mul, Int.neg_neg])
  bdry3_fundX := rfl
  exact_i_bdry2 := fun _ => rfl
  bdry2_inj := fun _ _ h => congrArg Prod.snd h
  bdry2_seifert := rfl
  kron_muStar_meridian := rfl

private theorem part4_nonvacuity : ∃ K : KnotComplementData, K.seifertClass ≠ K.H2Rel.zero :=
  ⟨unknotComplementData, by change (1 : Int) ≠ 0; decide⟩

/-! ## 5. Final Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_420525.main :=
  ⟨part1_simplex3_bdry_cap,
   ⟨torus_H2_gen, torus_ker_projH1, torus_eval_eq_kron, torus_kron_char_aDual,
    torus_cap_basis, torus_cap_bijection⟩,
   part3_knot_poincare_seifert,
   part4_nonvacuity⟩

end OMA.P_mo_420525

theorem OMA.solution : type_of% @OMA.S_mo_420525.main :=
  OMA.P_mo_420525.main_proof
