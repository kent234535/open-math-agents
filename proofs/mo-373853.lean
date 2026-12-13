import OMAStatements.S_mo_373853

namespace OMA.P_mo_373853

open OMA.S_mo_373853

universe u

/-! ### Section 1: Basic Group Homomorphism and Cosimplicial Lemmas -/

private lemma grpHom_map_one {G H : Type u} [Group G] [Group H] (f : GrpHom G H) :
    f.toFun 1 = 1 := by
  have h : f.toFun 1 * f.toFun 1 = f.toFun 1 := by
    rw [← f.map_mul, mul_one]
  calc f.toFun 1 = (f.toFun 1)⁻¹ * (f.toFun 1 * f.toFun 1) := by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = (f.toFun 1)⁻¹ * f.toFun 1 := by rw [h]
    _ = 1 := inv_mul_cancel _

private lemma grpHom_map_inv {G H : Type u} [Group G] [Group H] (f : GrpHom G H) (a : G) :
    f.toFun a⁻¹ = (f.toFun a)⁻¹ := by
  have h : f.toFun a⁻¹ * f.toFun a = 1 := by
    rw [← f.map_mul, inv_mul_cancel, grpHom_map_one]
  calc f.toFun a⁻¹ = f.toFun a⁻¹ * (f.toFun a * (f.toFun a)⁻¹) := by
        rw [mul_inv_cancel, mul_one]
    _ = (f.toFun a⁻¹ * f.toFun a) * (f.toFun a)⁻¹ := by rw [mul_assoc]
    _ = (f.toFun a)⁻¹ := by rw [h, one_mul]

private lemma cosimpGrp_d0_e {G : CosimpGrp} (x : G.S0) :
    G.d0.toFun (G.e.toFun x) = G.d1.toFun (G.e.toFun x) :=
  (G.e_eq_iff (G.e.toFun x)).mp ⟨x, rfl⟩

private lemma cosimpGrp_cohom_cocycle {G : CosimpGrp} {g : G.T1} (hg : IsCocycle G g) (α : G.T0) :
    IsCocycle G ((G.d0.toFun α)⁻¹ * g * G.d1.toFun α) := by
  unfold IsCocycle at hg ⊢
  rw [G.d01.map_mul, G.d01.map_mul, grpHom_map_inv,
      G.d12.map_mul, G.d12.map_mul, grpHom_map_inv,
      G.d02.map_mul, G.d02.map_mul, grpHom_map_inv]
  rw [G.d01_d0, G.d01_d1, G.d12_d1]
  calc (G.d02.toFun (G.d0.toFun α))⁻¹ * G.d01.toFun g * G.d12.toFun (G.d0.toFun α) *
       ((G.d12.toFun (G.d0.toFun α))⁻¹ * G.d12.toFun g * G.d02.toFun (G.d1.toFun α))
      = (G.d02.toFun (G.d0.toFun α))⁻¹ * G.d01.toFun g *
        (G.d12.toFun (G.d0.toFun α) * (G.d12.toFun (G.d0.toFun α))⁻¹) *
        G.d12.toFun g * G.d02.toFun (G.d1.toFun α) := by
          simp only [mul_assoc]
    _ = (G.d02.toFun (G.d0.toFun α))⁻¹ * (G.d01.toFun g * G.d12.toFun g) *
        G.d02.toFun (G.d1.toFun α) := by
          rw [mul_inv_cancel, mul_one]; simp only [mul_assoc]
    _ = (G.d02.toFun (G.d0.toFun α))⁻¹ * G.d02.toFun g * G.d02.toFun (G.d1.toFun α) := by
          rw [hg]

private lemma lieAlgAut_ext {R : Type u} [CommRing R] {L : LieAlg R}
    {f g : LieAlgAut L} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have hf : f.toFun = g.toFun := funext h
  have hi : f.invFun = g.invFun := funext fun y => by
    have h1 := h (g.invFun y)
    rw [g.right_inv] at h1
    calc f.invFun y = f.invFun (f.toFun (g.invFun y)) := by rw [h1]
      _ = g.invFun y := f.left_inv _
  cases f
  cases g
  cases hf
  cases hi
  rfl

private lemma linAut_ext {R : Type u} [CommRing R] {L : LieAlg R}
    {f g : LinAut L} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have hf : f.toFun = g.toFun := funext h
  have hi : f.invFun = g.invFun := funext fun y => by
    have h1 := h (g.invFun y)
    rw [g.right_inv] at h1
    calc f.invFun y = f.invFun (f.toFun (g.invFun y)) := by rw [h1]
      _ = g.invFun y := f.left_inv _
  cases f
  cases g
  cases hf
  cases hi
  rfl

private lemma d0A_comm {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS)
    (α : LieAlgAut L.g0) (v : L.g0.Carrier) :
    (L.d0A.toFun α).toFun (L.d0L v) = L.d0L (α.toFun v) := by
  have h := L.d0G_comm ((forgetBracketHom L.g0).toFun α) v
  rw [← L.iota_d0 α] at h
  exact h

private lemma d1A_comm {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS)
    (α : LieAlgAut L.g0) (v : L.g0.Carrier) :
    (L.d1A.toFun α).toFun (L.d1L v) = L.d1L (α.toFun v) := by
  have h := L.d1G_comm ((forgetBracketHom L.g0).toFun α) v
  rw [← L.iota_d1 α] at h
  exact h

/-! ### Section 2: Proof of Parts (1)–(4) -/

private lemma proof_part1 (RS : Type u) [CommRing RS] (L : CosimpLieAlg RS) (G : CosimpGrp)
    (Ad : CosimpGrpHom G L.autLie) (g : G.T1) :
    (IsTrivialH1 L.autLie (Ad.f1.toFun g) →
      Nonempty (LieAlgEquiv L.gS (adjointGlobalLieAlg L G Ad g))) ∧
    (Cohomologous L.autLie 1 (Ad.f1.toFun g) ↔ IsTrivialH1 L.autLie (Ad.f1.toFun g)) := by
  constructor
  · rintro ⟨α, hα⟩
    let α' : LieAlgAut L.g0 := α
    have hα' : (Ad.f1.toFun g : LieAlgAut L.g1) = (L.d0A.toFun α')⁻¹ * L.d1A.toFun α' := hα
    have hinv_mem : ∀ x : L.gS.Carrier,
        L.d0L (α'.invFun (L.eL x)) = (Ad.f1.toFun g).toFun (L.d1L (α'.invFun (L.eL x))) := by
      intro x
      have heq : L.d0L (L.eL x) = L.d1L (L.eL x) := (L.eL_eq_iff (L.eL x)).mp ⟨x, rfl⟩
      have hd0inv : (L.d0A.toFun α')⁻¹ = L.d0A.toFun α'⁻¹ := (grpHom_map_inv L.d0A α').symm
      rw [hα']
      change L.d0L (α'.invFun (L.eL x)) =
        ((L.d0A.toFun α')⁻¹).toFun ((L.d1A.toFun α').toFun (L.d1L (α'.invFun (L.eL x))))
      rw [d1A_comm L α' (α'.invFun (L.eL x)), α'.right_inv, ← heq, hd0inv, d0A_comm L α'⁻¹ (L.eL x)]
      rfl
    have hback_ex : ∀ v : AdjointGlobalCarrier L G Ad g,
        ∃ x : L.gS.Carrier, L.eL x = α'.toFun v.1 := by
      intro v
      rw [L.eL_eq_iff]
      rw [← d0A_comm L α' v.1, ← d1A_comm L α' v.1, v.2]
      have hact := congrArg (fun (f : LieAlgAut L.g1) => (L.d0A.toFun α').toFun (f.toFun (L.d1L v.1))) hα'
      refine hact.trans ?_
      change (L.d0A.toFun α').toFun
        (((L.d0A.toFun α')⁻¹).toFun ((L.d1A.toFun α').toFun (L.d1L v.1))) =
        (L.d1A.toFun α').toFun (L.d1L v.1)
      exact (L.d0A.toFun α').right_inv _
    refine ⟨{
      toFun := fun x => ⟨α'.invFun (L.eL x), hinv_mem x⟩
      invFun := fun v => Classical.choose (hback_ex v)
      left_inv := fun x => by
        apply L.eL_inj
        have hspec := Classical.choose_spec (hback_ex ⟨α'.invFun (L.eL x), hinv_mem x⟩)
        exact hspec.trans (α'.right_inv (L.eL x))
      right_inv := fun v => by
        apply Subtype.ext
        dsimp only []
        rw [Classical.choose_spec (hback_ex v), α'.left_inv]
      map_add := fun x y => by
        apply Subtype.ext
        dsimp only [adjointGlobalLieAlg]
        rw [L.eL_add]
        exact (α'⁻¹).map_add (L.eL x) (L.eL y)
      map_smul := fun r x => by
        apply Subtype.ext
        dsimp only [adjointGlobalLieAlg]
        rw [L.eL_smul]
        exact (α'⁻¹).map_smul (L.rE r) (L.eL x)
      map_bracket := fun x y => by
        apply Subtype.ext
        dsimp only [adjointGlobalLieAlg]
        rw [L.eL_bracket]
        exact (α'⁻¹).map_bracket (L.eL x) (L.eL y)
    }⟩
  · constructor
    · rintro ⟨α, hα⟩
      rw [mul_one] at hα
      exact ⟨α, hα⟩
    · rintro ⟨α, hα⟩
      exact ⟨α, by rw [mul_one]; exact hα⟩

private lemma proof_part2 (RS : Type u) [CommRing RS] (L : CosimpLieAlg RS) (K G H : CosimpGrp)
    (i : CosimpGrpHom K G) (q : CosimpGrpHom G H)
    (j : CosimpGrpHom H L.autLie) (Ad : CosimpGrpHom G L.autLie)
    (hFactor : ∀ x : G.T1, Ad.f1.toFun x = j.f1.toFun (q.f1.toFun x))
    (hExact : ShortExactCosimp K G H i q)
    (g : G.T1) (hg : IsCocycle G g) :
    (IsTrivialH1 H (q.f1.toFun g) ↔
      ∃ k : K.T1, IsCocycle K k ∧ Cohomologous G (i.f1.toFun k) g) ∧
    ((∃ k : K.T1, IsCocycle K k ∧ Cohomologous G (i.f1.toFun k) g) →
      IsTrivialH1 L.autLie (Ad.f1.toFun g)) := by
  have hEquiv : IsTrivialH1 H (q.f1.toFun g) ↔
      ∃ k : K.T1, IsCocycle K k ∧ Cohomologous G (i.f1.toFun k) g := by
    constructor
    · rintro ⟨β, hβ⟩
      rcases hExact.q0_surj β with ⟨α, hα⟩
      let g' : G.T1 := G.d0.toFun α * g * (G.d1.toFun α)⁻¹
      have hq' : q.f1.toFun g' = 1 := by
        dsimp only [g']
        rw [q.f1.map_mul, q.f1.map_mul, grpHom_map_inv, q.comm_d0, q.comm_d1, hα, hβ]
        calc H.d0.toFun β * ((H.d0.toFun β)⁻¹ * H.d1.toFun β) * (H.d1.toFun β)⁻¹
            = (H.d0.toFun β * (H.d0.toFun β)⁻¹) * (H.d1.toFun β * (H.d1.toFun β)⁻¹) := by
              simp only [mul_assoc]
          _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, mul_one]
      rcases (hExact.exact1 g').mp hq' with ⟨k, hk⟩
      have hg'coc : IsCocycle G g' := by
        have hrew : g' = (G.d0.toFun α⁻¹)⁻¹ * g * G.d1.toFun α⁻¹ := by
          dsimp only [g']
          rw [grpHom_map_inv, inv_inv, grpHom_map_inv]
        rw [hrew]
        exact cosimpGrp_cohom_cocycle hg α⁻¹
      have hkcoc : IsCocycle K k := by
        apply hExact.i2_inj
        rw [i.f2.map_mul, i.comm_d01, i.comm_d12, i.comm_d02, hk]
        exact hg'coc
      refine ⟨k, hkcoc, ⟨α, ?_⟩⟩
      rw [hk]
      dsimp only [g']
      calc g = ((G.d0.toFun α)⁻¹ * G.d0.toFun α) * g * ((G.d1.toFun α)⁻¹ * G.d1.toFun α) := by
            rw [inv_mul_cancel, one_mul, inv_mul_cancel, mul_one]
        _ = (G.d0.toFun α)⁻¹ * (G.d0.toFun α * g * (G.d1.toFun α)⁻¹) * G.d1.toFun α := by
            simp only [mul_assoc]
    · rintro ⟨k, _, ⟨α, hα⟩⟩
      have hqk : q.f1.toFun (i.f1.toFun k) = 1 := (hExact.exact1 (i.f1.toFun k)).mpr ⟨k, rfl⟩
      refine ⟨q.f0.toFun α, ?_⟩
      rw [hα, q.f1.map_mul, q.f1.map_mul, grpHom_map_inv, hqk, mul_one, q.comm_d0, q.comm_d1]
  refine ⟨hEquiv, fun hred => ?_⟩
  rcases hEquiv.mpr hred with ⟨β, hβ⟩
  refine ⟨j.f0.toFun β, ?_⟩
  rw [hFactor g, hβ, j.f1.map_mul, grpHom_map_inv, j.comm_d0, j.comm_d1]

private lemma proof_part3 (H A Q : CosimpGrp) (j : CosimpGrpHom H A) (pi : CosimpGrpHom A Q)
    (hExact : ShortExactCosimp H A Q j pi) (h : H.T1) :
    (IsTrivialH1 A (j.f1.toFun h) ↔ InConnectingImage H A Q j pi h) ∧
    ((∀ qS : Q.S0, ∃ aS : A.S0, pi.fS.toFun aS = qS) →
      (IsTrivialH1 A (j.f1.toFun h) ↔ IsTrivialH1 H h)) := by
  have hConn : IsTrivialH1 A (j.f1.toFun h) ↔ InConnectingImage H A Q j pi h := by
    constructor
    · rintro ⟨a, ha⟩
      have hpij : pi.f1.toFun (j.f1.toFun h) = 1 := (hExact.exact1 (j.f1.toFun h)).mpr ⟨h, rfl⟩
      have hdeq : Q.d0.toFun (pi.f0.toFun a) = Q.d1.toFun (pi.f0.toFun a) := by
        have h1 : (Q.d0.toFun (pi.f0.toFun a))⁻¹ * Q.d1.toFun (pi.f0.toFun a) = 1 := by
          rw [← pi.comm_d0, ← pi.comm_d1, ← grpHom_map_inv, ← pi.f1.map_mul, ← ha, hpij]
        calc Q.d0.toFun (pi.f0.toFun a)
            = Q.d0.toFun (pi.f0.toFun a) * 1 := (mul_one _).symm
          _ = Q.d0.toFun (pi.f0.toFun a) *
              ((Q.d0.toFun (pi.f0.toFun a))⁻¹ * Q.d1.toFun (pi.f0.toFun a)) := by rw [← h1]
          _ = Q.d1.toFun (pi.f0.toFun a) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      rcases (Q.e_eq_iff (pi.f0.toFun a)).mpr hdeq with ⟨qS, hqS⟩
      refine ⟨qS, a, h, hqS.symm, ha, ⟨1, ?_⟩⟩
      rw [grpHom_map_one, grpHom_map_one, inv_one, one_mul, mul_one]
    · rintro ⟨_, a, h0, _, hh0, ⟨γ, hγ⟩⟩
      refine ⟨a * j.f0.toFun γ, ?_⟩
      rw [hγ, j.f1.map_mul, j.f1.map_mul, grpHom_map_inv, j.comm_d0, j.comm_d1, hh0,
          A.d0.map_mul, A.d1.map_mul, mul_inv_rev]
      simp only [mul_assoc]
  refine ⟨hConn, fun hSurj => ?_⟩
  constructor
  · intro htriv
    rcases hConn.mp htriv with ⟨qS, a, h0, haq, hh0, ⟨γ1, hγ1⟩⟩
    rcases hSurj qS with ⟨aS, haS⟩
    let a' : A.T0 := A.e.toFun aS
    have hpi_diff : pi.f0.toFun (a'⁻¹ * a) = 1 := by
      dsimp only [a']
      rw [pi.f0.map_mul, grpHom_map_inv, pi.comm_e, haS, haq, inv_mul_cancel]
    rcases (hExact.exact0 (a'⁻¹ * a)).mp hpi_diff with ⟨γ0, hγ0⟩
    have ha_eq : a = a' * j.f0.toFun γ0 := by
      rw [hγ0, ← mul_assoc, mul_inv_cancel, one_mul]
    have ha'_eq : A.d0.toFun a' = A.d1.toFun a' := cosimpGrp_d0_e aS
    have hjh0 : j.f1.toFun h0 = j.f1.toFun ((H.d0.toFun γ0)⁻¹ * H.d1.toFun γ0) := by
      rw [hh0, ha_eq, A.d0.map_mul, A.d1.map_mul, mul_inv_rev, ha'_eq]
      rw [j.f1.map_mul, grpHom_map_inv, j.comm_d0, j.comm_d1]
      calc (A.d0.toFun (j.f0.toFun γ0))⁻¹ * (A.d1.toFun a')⁻¹ * (A.d1.toFun a' * A.d1.toFun (j.f0.toFun γ0))
          = (A.d0.toFun (j.f0.toFun γ0))⁻¹ * ((A.d1.toFun a')⁻¹ * A.d1.toFun a') *
            A.d1.toFun (j.f0.toFun γ0) := by simp only [mul_assoc]
        _ = (A.d0.toFun (j.f0.toFun γ0))⁻¹ * A.d1.toFun (j.f0.toFun γ0) := by
            rw [inv_mul_cancel, mul_one]
    have hh0_triv : h0 = (H.d0.toFun γ0)⁻¹ * H.d1.toFun γ0 := hExact.i1_inj _ _ hjh0
    refine ⟨γ0 * γ1, ?_⟩
    rw [hγ1, hh0_triv, H.d0.map_mul, H.d1.map_mul, mul_inv_rev]
    simp only [mul_assoc]
  · rintro ⟨γ, hγ⟩
    refine ⟨j.f0.toFun γ, ?_⟩
    rw [hγ, j.f1.map_mul, grpHom_map_inv, j.comm_d0, j.comm_d1]

private lemma proof_part4 (RS : Type u) [CommRing RS] (L : CosimpLieAlg RS) (G : CosimpGrp)
    (Ad : CosimpGrpHom G L.autLie) (g : G.T1) :
    (IsTrivialH1 L.autLie (Ad.f1.toFun g) →
      IsTrivialH1 L.gl (L.iota.f1.toFun (Ad.f1.toFun g))) ∧
    (∀ (φ : LinAut L.g0),
      L.iota.f1.toFun (Ad.f1.toFun g) = (L.d0G.toFun φ)⁻¹ * L.d1G.toFun φ →
      (IsTrivialH1 L.autLie (Ad.f1.toFun g) ↔
        ∃ ψ : LinAut L.gS,
          ∀ u v : L.g0.Carrier,
            (L.eG.toFun ψ * φ).toFun (L.g0.bracket u v) =
              L.g0.bracket ((L.eG.toFun ψ * φ).toFun u) ((L.eG.toFun ψ * φ).toFun v))) := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨L.iota.f0.toFun α, ?_⟩
    rw [hα, L.iota.f1.map_mul, grpHom_map_inv, L.iota.comm_d0, L.iota.comm_d1]
  · intro φ hφ
    have hφ' : (forgetBracketHom L.g1).toFun (Ad.f1.toFun g) =
        (L.d0G.toFun φ)⁻¹ * L.d1G.toFun φ := hφ
    constructor
    · rintro ⟨α, hα⟩
      let α' : LieAlgAut L.g0 := α
      let αG : LinAut L.g0 := (forgetBracketHom L.g0).toFun α'
      have hα' : (Ad.f1.toFun g : LieAlgAut L.g1) = (L.d0A.toFun α')⁻¹ * L.d1A.toFun α' := hα
      have hαG : (forgetBracketHom L.g1).toFun (Ad.f1.toFun g) =
          (L.d0G.toFun αG)⁻¹ * L.d1G.toFun αG := by
        rw [hα', (forgetBracketHom L.g1).map_mul, grpHom_map_inv, L.iota_d0, L.iota_d1]
      have hdeq : L.d0G.toFun (αG * φ⁻¹) = L.d1G.toFun (αG * φ⁻¹) := by
        rw [L.d0G.map_mul, L.d1G.map_mul, grpHom_map_inv, grpHom_map_inv]
        have hstep : L.d0G.toFun αG * (L.d0G.toFun φ)⁻¹ *
            (L.d1G.toFun φ * (L.d1G.toFun αG)⁻¹) = 1 := by
          calc L.d0G.toFun αG * (L.d0G.toFun φ)⁻¹ *
               (L.d1G.toFun φ * (L.d1G.toFun αG)⁻¹)
              = L.d0G.toFun αG * ((L.d0G.toFun φ)⁻¹ * L.d1G.toFun φ) *
                (L.d1G.toFun αG)⁻¹ := by simp only [mul_assoc]
            _ = L.d0G.toFun αG * ((L.d0G.toFun αG)⁻¹ * L.d1G.toFun αG) *
                (L.d1G.toFun αG)⁻¹ := by rw [← hφ', hαG]
            _ = (L.d0G.toFun αG * (L.d0G.toFun αG)⁻¹) *
                (L.d1G.toFun αG * (L.d1G.toFun αG)⁻¹) := by simp only [mul_assoc]
            _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, mul_one]
        calc L.d0G.toFun αG * (L.d0G.toFun φ)⁻¹
            = L.d0G.toFun αG * (L.d0G.toFun φ)⁻¹ *
              ((L.d1G.toFun φ * (L.d1G.toFun αG)⁻¹) *
               (L.d1G.toFun αG * (L.d1G.toFun φ)⁻¹)) := by
                have hinv : (L.d1G.toFun φ * (L.d1G.toFun αG)⁻¹) *
                    (L.d1G.toFun αG * (L.d1G.toFun φ)⁻¹) = 1 := by
                  calc (L.d1G.toFun φ * (L.d1G.toFun αG)⁻¹) *
                       (L.d1G.toFun αG * (L.d1G.toFun φ)⁻¹)
                      = L.d1G.toFun φ * ((L.d1G.toFun αG)⁻¹ *
                        L.d1G.toFun αG) * (L.d1G.toFun φ)⁻¹ := by simp only [mul_assoc]
                    _ = 1 := by rw [inv_mul_cancel, mul_one, mul_inv_cancel]
                rw [hinv, mul_one]
          _ = (L.d0G.toFun αG * (L.d0G.toFun φ)⁻¹ *
              (L.d1G.toFun φ * (L.d1G.toFun αG)⁻¹)) *
              (L.d1G.toFun αG * (L.d1G.toFun φ)⁻¹) := by simp only [mul_assoc]
          _ = L.d1G.toFun αG * (L.d1G.toFun φ)⁻¹ := by rw [hstep, one_mul]
      rcases (L.eG_eq_iff (αG * φ⁻¹)).mpr hdeq with ⟨ψ, hψ⟩
      refine ⟨ψ, fun u v => ?_⟩
      have hcomb : L.eG.toFun ψ * φ = αG := by
        rw [hψ, mul_assoc, inv_mul_cancel, mul_one]
      rw [hcomb]
      exact α'.map_bracket u v
    · rintro ⟨ψ, hbr⟩
      let comb : LinAut L.g0 := L.eG.toFun ψ * φ
      let α : LieAlgAut L.g0 :=
        { toFun := comb.toFun
          invFun := comb.invFun
          left_inv := comb.left_inv
          right_inv := comb.right_inv
          map_add := comb.map_add
          map_smul := comb.map_smul
          map_bracket := hbr }
      refine ⟨α, ?_⟩
      apply lieAlgAut_ext
      intro x
      have hiota_eq : (forgetBracketHom L.g1).toFun (Ad.f1.toFun g) =
          (forgetBracketHom L.g1).toFun ((L.d0A.toFun α)⁻¹ * L.d1A.toFun α) := by
        rw [(forgetBracketHom L.g1).map_mul, grpHom_map_inv, L.iota_d0, L.iota_d1]
        have hia : (forgetBracketHom L.g0).toFun α = L.eG.toFun ψ * φ := rfl
        rw [hia, L.d0G.map_mul, L.d1G.map_mul, mul_inv_rev]
        have heq : L.d0G.toFun (L.eG.toFun ψ) = L.d1G.toFun (L.eG.toFun ψ) :=
          (L.eG_eq_iff (L.eG.toFun ψ)).mp ⟨ψ, rfl⟩
        rw [heq, hφ']
        calc (L.d0G.toFun φ)⁻¹ * L.d1G.toFun φ
            = (L.d0G.toFun φ)⁻¹ * ((L.d1G.toFun (L.eG.toFun ψ))⁻¹ * L.d1G.toFun (L.eG.toFun ψ)) *
              L.d1G.toFun φ := by rw [inv_mul_cancel, mul_one]
          _ = (L.d0G.toFun φ)⁻¹ * (L.d1G.toFun (L.eG.toFun ψ))⁻¹ *
              (L.d1G.toFun (L.eG.toFun ψ) * L.d1G.toFun φ) := by simp only [mul_assoc]
      exact congrArg (fun (f : LinAut L.g1) => f.toFun x) hiota_eq

/-! ### Section 3: Proof of Part (5) — Explicit Galois-Descent Witness over `k(i)/k` -/

private structure GaussExt (k : Type u) where
  re : k
  im : k

private lemma gaussExt_ext {k : Type u} {x y : GaussExt k}
    (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

private local instance instZeroGaussExt (k : Type u) [CommRing k] : Zero (GaussExt k) := ⟨⟨0, 0⟩⟩
private local instance instOneGaussExt (k : Type u) [CommRing k] : One (GaussExt k) := ⟨⟨1, 0⟩⟩
private local instance instAddGaussExt (k : Type u) [CommRing k] : Add (GaussExt k) :=
  ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private local instance instNegGaussExt (k : Type u) [CommRing k] : Neg (GaussExt k) :=
  ⟨fun x => ⟨-x.re, -x.im⟩⟩
private local instance instSubGaussExt (k : Type u) [CommRing k] : Sub (GaussExt k) :=
  ⟨fun x y => ⟨x.re + -y.re, x.im + -y.im⟩⟩
private local instance instMulGaussExt (k : Type u) [CommRing k] : Mul (GaussExt k) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

private lemma ge_zero_re {k : Type u} [CommRing k] : (0 : GaussExt k).re = 0 := rfl
private lemma ge_zero_im {k : Type u} [CommRing k] : (0 : GaussExt k).im = 0 := rfl
private lemma ge_one_re {k : Type u} [CommRing k] : (1 : GaussExt k).re = 1 := rfl
private lemma ge_one_im {k : Type u} [CommRing k] : (1 : GaussExt k).im = 0 := rfl
private lemma ge_add_re {k : Type u} [CommRing k] (x y : GaussExt k) : (x + y).re = x.re + y.re := rfl
private lemma ge_add_im {k : Type u} [CommRing k] (x y : GaussExt k) : (x + y).im = x.im + y.im := rfl
private lemma ge_neg_re {k : Type u} [CommRing k] (x : GaussExt k) : (-x).re = -x.re := rfl
private lemma ge_neg_im {k : Type u} [CommRing k] (x : GaussExt k) : (-x).im = -x.im := rfl
private lemma ge_sub_re {k : Type u} [CommRing k] (x y : GaussExt k) : (x - y).re = x.re + -y.re := rfl
private lemma ge_sub_im {k : Type u} [CommRing k] (x y : GaussExt k) : (x - y).im = x.im + -y.im := rfl
private lemma ge_mul_re {k : Type u} [CommRing k] (x y : GaussExt k) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private lemma ge_mul_im {k : Type u} [CommRing k] (x y : GaussExt k) : (x * y).im = x.re * y.im + x.im * y.re := rfl

private local instance instCommRingGaussExt (k : Type u) [CommRing k] : CommRing (GaussExt k) where
  add_assoc a b c := gaussExt_ext (by simp only [ge_add_re]; ring) (by simp only [ge_add_im]; ring)
  zero_add a := gaussExt_ext (by simp only [ge_add_re, ge_zero_re]; ring) (by simp only [ge_add_im, ge_zero_im]; ring)
  add_zero a := gaussExt_ext (by simp only [ge_add_re, ge_zero_re]; ring) (by simp only [ge_add_im, ge_zero_im]; ring)
  add_comm a b := gaussExt_ext (by simp only [ge_add_re]; ring) (by simp only [ge_add_im]; ring)
  neg_add_cancel a := gaussExt_ext (by simp only [ge_add_re, ge_neg_re, ge_zero_re]; ring) (by simp only [ge_add_im, ge_neg_im, ge_zero_im]; ring)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  mul_assoc a b c := gaussExt_ext (by simp only [ge_mul_re, ge_mul_im]; ring) (by simp only [ge_mul_re, ge_mul_im]; ring)
  one_mul a := gaussExt_ext (by simp only [ge_mul_re, ge_one_re, ge_one_im]; ring) (by simp only [ge_mul_im, ge_one_re, ge_one_im]; ring)
  mul_one a := gaussExt_ext (by simp only [ge_mul_re, ge_one_re, ge_one_im]; ring) (by simp only [ge_mul_im, ge_one_re, ge_one_im]; ring)
  left_distrib a b c := gaussExt_ext (by simp only [ge_mul_re, ge_add_re, ge_add_im]; ring) (by simp only [ge_mul_im, ge_add_re, ge_add_im]; ring)
  right_distrib a b c := gaussExt_ext (by simp only [ge_mul_re, ge_add_re, ge_add_im]; ring) (by simp only [ge_mul_im, ge_add_re, ge_add_im]; ring)
  zero_mul a := gaussExt_ext (by simp only [ge_mul_re, ge_zero_re, ge_zero_im]; ring) (by simp only [ge_mul_im, ge_zero_re, ge_zero_im]; ring)
  mul_zero a := gaussExt_ext (by simp only [ge_mul_re, ge_zero_re, ge_zero_im]; ring) (by simp only [ge_mul_im, ge_zero_re, ge_zero_im]; ring)
  mul_comm a b := gaussExt_ext (by simp only [ge_mul_re]; ring) (by simp only [ge_mul_im]; ring)

private structure BoolFun (R : Type u) where
  atF : R
  atT : R

private lemma boolFun_ext {R : Type u} {x y : BoolFun R}
    (hF : x.atF = y.atF) (hT : x.atT = y.atT) : x = y := by
  cases x; cases y; cases hF; cases hT; rfl

private local instance instZeroBoolFun (R : Type u) [CommRing R] : Zero (BoolFun R) := ⟨⟨0, 0⟩⟩
private local instance instOneBoolFun (R : Type u) [CommRing R] : One (BoolFun R) := ⟨⟨1, 1⟩⟩
private local instance instAddBoolFun (R : Type u) [CommRing R] : Add (BoolFun R) :=
  ⟨fun x y => ⟨x.atF + y.atF, x.atT + y.atT⟩⟩
private local instance instNegBoolFun (R : Type u) [CommRing R] : Neg (BoolFun R) :=
  ⟨fun x => ⟨-x.atF, -x.atT⟩⟩
private local instance instSubBoolFun (R : Type u) [CommRing R] : Sub (BoolFun R) :=
  ⟨fun x y => ⟨x.atF - y.atF, x.atT - y.atT⟩⟩
private local instance instMulBoolFun (R : Type u) [CommRing R] : Mul (BoolFun R) :=
  ⟨fun x y => ⟨x.atF * y.atF, x.atT * y.atT⟩⟩

private local instance instCommRingBoolFun (R : Type u) [CommRing R] : CommRing (BoolFun R) where
  add_assoc a b c := boolFun_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := boolFun_ext (zero_add _) (zero_add _)
  add_zero a := boolFun_ext (add_zero _) (add_zero _)
  add_comm a b := boolFun_ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := boolFun_ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := boolFun_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  mul_assoc a b c := boolFun_ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := boolFun_ext (one_mul _) (one_mul _)
  mul_one a := boolFun_ext (mul_one _) (mul_one _)
  left_distrib a b c := boolFun_ext (left_distrib _ _ _) (left_distrib _ _ _)
  right_distrib a b c := boolFun_ext (right_distrib _ _ _) (right_distrib _ _ _)
  zero_mul a := boolFun_ext (zero_mul _) (zero_mul _)
  mul_zero a := boolFun_ext (mul_zero _) (mul_zero _)
  mul_comm a b := boolFun_ext (mul_comm _ _) (mul_comm _ _)

private structure Bool2Fun (R : Type u) where
  atFF : R
  atFT : R
  atTF : R
  atTT : R

private lemma bool2Fun_ext {R : Type u} {x y : Bool2Fun R}
    (h1 : x.atFF = y.atFF) (h2 : x.atFT = y.atFT)
    (h3 : x.atTF = y.atTF) (h4 : x.atTT = y.atTT) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; cases h4; rfl

private local instance instZeroBool2Fun (R : Type u) [CommRing R] : Zero (Bool2Fun R) := ⟨⟨0, 0, 0, 0⟩⟩
private local instance instOneBool2Fun (R : Type u) [CommRing R] : One (Bool2Fun R) := ⟨⟨1, 1, 1, 1⟩⟩
private local instance instAddBool2Fun (R : Type u) [CommRing R] : Add (Bool2Fun R) :=
  ⟨fun x y => ⟨x.atFF + y.atFF, x.atFT + y.atFT, x.atTF + y.atTF, x.atTT + y.atTT⟩⟩
private local instance instNegBool2Fun (R : Type u) [CommRing R] : Neg (Bool2Fun R) :=
  ⟨fun x => ⟨-x.atFF, -x.atFT, -x.atTF, -x.atTT⟩⟩
private local instance instSubBool2Fun (R : Type u) [CommRing R] : Sub (Bool2Fun R) :=
  ⟨fun x y => ⟨x.atFF - y.atFF, x.atFT - y.atFT, x.atTF - y.atTF, x.atTT - y.atTT⟩⟩
private local instance instMulBool2Fun (R : Type u) [CommRing R] : Mul (Bool2Fun R) :=
  ⟨fun x y => ⟨x.atFF * y.atFF, x.atFT * y.atFT, x.atTF * y.atTF, x.atTT * y.atTT⟩⟩

private local instance instCommRingBool2Fun (R : Type u) [CommRing R] : CommRing (Bool2Fun R) where
  add_assoc a b c := bool2Fun_ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := bool2Fun_ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero a := bool2Fun_ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm a b := bool2Fun_ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := bool2Fun_ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := bool2Fun_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  mul_assoc a b c := bool2Fun_ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := bool2Fun_ext (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  mul_one a := bool2Fun_ext (mul_one _) (mul_one _) (mul_one _) (mul_one _)
  left_distrib a b c := bool2Fun_ext (left_distrib _ _ _) (left_distrib _ _ _) (left_distrib _ _ _) (left_distrib _ _ _)
  right_distrib a b c := bool2Fun_ext (right_distrib _ _ _) (right_distrib _ _ _) (right_distrib _ _ _) (right_distrib _ _ _)
  zero_mul a := bool2Fun_ext (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)
  mul_zero a := bool2Fun_ext (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _)
  mul_comm a b := bool2Fun_ext (mul_comm _ _) (mul_comm _ _) (mul_comm _ _) (mul_comm _ _)

private def gaussConj {k : Type u} [CommRing k] (z : GaussExt k) : GaussExt k := ⟨z.re, -z.im⟩

private lemma gaussConj_conj {k : Type u} [CommRing k] (z : GaussExt k) :
    gaussConj (gaussConj z) = z := gaussExt_ext rfl (neg_neg z.im)

private lemma gaussConj_add {k : Type u} [CommRing k] (z w : GaussExt k) :
    gaussConj (z + w) = gaussConj z + gaussConj w := gaussExt_ext rfl (by dsimp only [gaussConj]; rw [ge_add_im, ge_add_im]; ring)

private lemma gaussConj_mul {k : Type u} [CommRing k] (z w : GaussExt k) :
    gaussConj (z * w) = gaussConj z * gaussConj w := gaussExt_ext (by dsimp only [gaussConj]; rw [ge_mul_re, ge_mul_re]; ring) (by dsimp only [gaussConj]; rw [ge_mul_im, ge_mul_im]; ring)

private def sl2Conj {k : Type u} [CommRing k] (v : Sl2 (GaussExt k)) : Sl2 (GaussExt k) :=
  (gaussConj v.1, gaussConj v.2.1, gaussConj v.2.2)

private lemma sl2Conj_conj {k : Type u} [CommRing k] (v : Sl2 (GaussExt k)) :
    sl2Conj (sl2Conj v) = v :=
  Prod.ext (gaussConj_conj _) (Prod.ext (gaussConj_conj _) (gaussConj_conj _))

private def sl2Embed {k : Type u} [CommRing k] (v : Sl2 k) : Sl2 (GaussExt k) :=
  (⟨v.1, 0⟩, ⟨v.2.1, 0⟩, ⟨v.2.2, 0⟩)

private def sl2Re {k : Type u} (v : Sl2 (GaussExt k)) : Sl2 k :=
  (v.1.re, v.2.1.re, v.2.2.re)

private def sl2Im {k : Type u} (v : Sl2 (GaussExt k)) : Sl2 k :=
  (v.1.im, v.2.1.im, v.2.2.im)

private lemma sl2_decomp {k : Type u} [CommRing k] (v : Sl2 (GaussExt k)) :
    v = (sl2LieAlg (GaussExt k)).add (sl2Embed (sl2Re v))
      ((sl2LieAlg (GaussExt k)).smul ⟨(0 : k), (1 : k)⟩ (sl2Embed (sl2Im v))) := by
  rcases v with ⟨⟨h1, h2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
  apply Prod.ext
  · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Embed, sl2Re, sl2Im]; rw [ge_add_re, ge_mul_re]; ring)
      (by dsimp only [sl2LieAlg, sl2Embed, sl2Re, sl2Im]; rw [ge_add_im, ge_mul_im]; ring)
  · apply Prod.ext
    · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Embed, sl2Re, sl2Im]; rw [ge_add_re, ge_mul_re]; ring)
        (by dsimp only [sl2LieAlg, sl2Embed, sl2Re, sl2Im]; rw [ge_add_im, ge_mul_im]; ring)
    · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Embed, sl2Re, sl2Im]; rw [ge_add_re, ge_mul_re]; ring)
        (by dsimp only [sl2LieAlg, sl2Embed, sl2Re, sl2Im]; rw [ge_add_im, ge_mul_im]; ring)

private def evalF {R : Type u} (v : Sl2 (BoolFun R)) : Sl2 R := (v.1.atF, v.2.1.atF, v.2.2.atF)
private def evalT {R : Type u} (v : Sl2 (BoolFun R)) : Sl2 R := (v.1.atT, v.2.1.atT, v.2.2.atT)
private def mkBF {R : Type u} (vF vT : Sl2 R) : Sl2 (BoolFun R) :=
  (⟨vF.1, vT.1⟩, ⟨vF.2.1, vT.2.1⟩, ⟨vF.2.2, vT.2.2⟩)

private def evalFF {R : Type u} (v : Sl2 (Bool2Fun R)) : Sl2 R := (v.1.atFF, v.2.1.atFF, v.2.2.atFF)
private def evalFT {R : Type u} (v : Sl2 (Bool2Fun R)) : Sl2 R := (v.1.atFT, v.2.1.atFT, v.2.2.atFT)
private def evalTF {R : Type u} (v : Sl2 (Bool2Fun R)) : Sl2 R := (v.1.atTF, v.2.1.atTF, v.2.2.atTF)
private def evalTT {R : Type u} (v : Sl2 (Bool2Fun R)) : Sl2 R := (v.1.atTT, v.2.1.atTT, v.2.2.atTT)
private def mkB2F {R : Type u} (vFF vFT vTF vTT : Sl2 R) : Sl2 (Bool2Fun R) :=
  (⟨vFF.1, vFT.1, vTF.1, vTT.1⟩,
   ⟨vFF.2.1, vFT.2.1, vTF.2.1, vTT.2.1⟩,
   ⟨vFF.2.2, vFT.2.2, vTF.2.2, vTT.2.2⟩)

private lemma linAut_bf_fiberF {R : Type u} [CommRing R]
    (f : LinAut (sl2LieAlg (BoolFun R))) (v : Sl2 (BoolFun R)) :
    evalF (f.toFun v) = evalF (f.toFun (mkBF (evalF v) (evalF v))) := by
  let eF : BoolFun R := ⟨1, 0⟩
  have hsmul : (sl2LieAlg (BoolFun R)).smul eF v =
      (sl2LieAlg (BoolFun R)).smul eF (mkBF (evalF v) (evalF v)) := by
    apply Prod.ext
    · exact boolFun_ext rfl (by change 0 * v.1.atT = 0 * v.1.atF; rw [zero_mul, zero_mul])
    · apply Prod.ext
      · exact boolFun_ext rfl (by change 0 * v.2.1.atT = 0 * v.2.1.atF; rw [zero_mul, zero_mul])
      · exact boolFun_ext rfl (by change 0 * v.2.2.atT = 0 * v.2.2.atF; rw [zero_mul, zero_mul])
  have hf := congrArg f.toFun hsmul
  erw [f.map_smul, f.map_smul] at hf
  apply Prod.ext
  · have h1 := congrArg (fun w : Sl2 (BoolFun R) => w.1.atF) hf
    change 1 * (f.toFun v).1.atF = 1 * (f.toFun (mkBF (evalF v) (evalF v))).1.atF at h1
    rw [one_mul, one_mul] at h1; exact h1
  · apply Prod.ext
    · have h2 := congrArg (fun w : Sl2 (BoolFun R) => w.2.1.atF) hf
      change 1 * (f.toFun v).2.1.atF = 1 * (f.toFun (mkBF (evalF v) (evalF v))).2.1.atF at h2
      rw [one_mul, one_mul] at h2; exact h2
    · have h3 := congrArg (fun w : Sl2 (BoolFun R) => w.2.2.atF) hf
      change 1 * (f.toFun v).2.2.atF = 1 * (f.toFun (mkBF (evalF v) (evalF v))).2.2.atF at h3
      rw [one_mul, one_mul] at h3; exact h3

private lemma linAut_bf_fiberT {R : Type u} [CommRing R]
    (f : LinAut (sl2LieAlg (BoolFun R))) (v : Sl2 (BoolFun R)) :
    evalT (f.toFun v) = evalT (f.toFun (mkBF (evalT v) (evalT v))) := by
  let eT : BoolFun R := ⟨0, 1⟩
  have hsmul : (sl2LieAlg (BoolFun R)).smul eT v =
      (sl2LieAlg (BoolFun R)).smul eT (mkBF (evalT v) (evalT v)) := by
    apply Prod.ext
    · exact boolFun_ext (by change 0 * v.1.atF = 0 * v.1.atT; rw [zero_mul, zero_mul]) rfl
    · apply Prod.ext
      · exact boolFun_ext (by change 0 * v.2.1.atF = 0 * v.2.1.atT; rw [zero_mul, zero_mul]) rfl
      · exact boolFun_ext (by change 0 * v.2.2.atF = 0 * v.2.2.atT; rw [zero_mul, zero_mul]) rfl
  have hf := congrArg f.toFun hsmul
  erw [f.map_smul, f.map_smul] at hf
  apply Prod.ext
  · have h1 := congrArg (fun w : Sl2 (BoolFun R) => w.1.atT) hf
    change 1 * (f.toFun v).1.atT = 1 * (f.toFun (mkBF (evalT v) (evalT v))).1.atT at h1
    rw [one_mul, one_mul] at h1; exact h1
  · apply Prod.ext
    · have h2 := congrArg (fun w : Sl2 (BoolFun R) => w.2.1.atT) hf
      change 1 * (f.toFun v).2.1.atT = 1 * (f.toFun (mkBF (evalT v) (evalT v))).2.1.atT at h2
      rw [one_mul, one_mul] at h2; exact h2
    · have h3 := congrArg (fun w : Sl2 (BoolFun R) => w.2.2.atT) hf
      change 1 * (f.toFun v).2.2.atT = 1 * (f.toFun (mkBF (evalT v) (evalT v))).2.2.atT at h3
      rw [one_mul, one_mul] at h3; exact h3

private def fiberLinF {R : Type u} [CommRing R] (f : LinAut (sl2LieAlg (BoolFun R))) :
    LinAut (sl2LieAlg R) where
  toFun v := evalF (f.toFun (mkBF v v))
  invFun v := evalF (f.invFun (mkBF v v))
  left_inv v := by
    let fi : LinAut (sl2LieAlg (BoolFun R)) := f⁻¹
    have h1 := linAut_bf_fiberF fi (f.toFun (mkBF v v))
    change evalF (f.invFun (f.toFun (mkBF v v))) =
      evalF (f.invFun (mkBF (evalF (f.toFun (mkBF v v))) (evalF (f.toFun (mkBF v v))))) at h1
    erw [← h1, f.left_inv]; rfl
  right_inv v := by
    have h1 := linAut_bf_fiberF f (f.invFun (mkBF v v))
    erw [f.right_inv] at h1; exact h1.symm
  map_add x y := by
    have hc : mkBF ((sl2LieAlg R).add x y) ((sl2LieAlg R).add x y) =
        (sl2LieAlg (BoolFun R)).add (mkBF x x) (mkBF y y) := rfl
    erw [hc, f.map_add]; rfl
  map_smul r x := by
    have hc : mkBF ((sl2LieAlg R).smul r x) ((sl2LieAlg R).smul r x) =
        (sl2LieAlg (BoolFun R)).smul ⟨r, r⟩ (mkBF x x) := rfl
    erw [hc, f.map_smul]; rfl

private def fiberLinT {R : Type u} [CommRing R] (f : LinAut (sl2LieAlg (BoolFun R))) :
    LinAut (sl2LieAlg R) where
  toFun v := evalT (f.toFun (mkBF v v))
  invFun v := evalT (f.invFun (mkBF v v))
  left_inv v := by
    let fi : LinAut (sl2LieAlg (BoolFun R)) := f⁻¹
    have h1 := linAut_bf_fiberT fi (f.toFun (mkBF v v))
    change evalT (f.invFun (f.toFun (mkBF v v))) =
      evalT (f.invFun (mkBF (evalT (f.toFun (mkBF v v))) (evalT (f.toFun (mkBF v v))))) at h1
    erw [← h1, f.left_inv]; rfl
  right_inv v := by
    have h1 := linAut_bf_fiberT f (f.invFun (mkBF v v))
    erw [f.right_inv] at h1; exact h1.symm
  map_add x y := by
    have hc : mkBF ((sl2LieAlg R).add x y) ((sl2LieAlg R).add x y) =
        (sl2LieAlg (BoolFun R)).add (mkBF x x) (mkBF y y) := rfl
    erw [hc, f.map_add]; rfl
  map_smul r x := by
    have hc : mkBF ((sl2LieAlg R).smul r x) ((sl2LieAlg R).smul r x) =
        (sl2LieAlg (BoolFun R)).smul ⟨r, r⟩ (mkBF x x) := rfl
    erw [hc, f.map_smul]; rfl

private def fiberLieF {R : Type u} [CommRing R] (f : LieAlgAut (sl2LieAlg (BoolFun R))) :
    LieAlgAut (sl2LieAlg R) :=
  let fl := fiberLinF ((forgetBracketHom (sl2LieAlg (BoolFun R))).toFun f)
  { toFun := fl.toFun
    invFun := fl.invFun
    left_inv := fl.left_inv
    right_inv := fl.right_inv
    map_add := fl.map_add
    map_smul := fl.map_smul
    map_bracket := fun x y => by
      have hc : mkBF ((sl2LieAlg R).bracket x y) ((sl2LieAlg R).bracket x y) =
          (sl2LieAlg (BoolFun R)).bracket (mkBF x x) (mkBF y y) := rfl
      show evalF (f.toFun (mkBF ((sl2LieAlg R).bracket x y) ((sl2LieAlg R).bracket x y))) = _
      erw [hc, f.map_bracket]; rfl }

private def fiberLieT {R : Type u} [CommRing R] (f : LieAlgAut (sl2LieAlg (BoolFun R))) :
    LieAlgAut (sl2LieAlg R) :=
  let fl := fiberLinT ((forgetBracketHom (sl2LieAlg (BoolFun R))).toFun f)
  { toFun := fl.toFun
    invFun := fl.invFun
    left_inv := fl.left_inv
    right_inv := fl.right_inv
    map_add := fl.map_add
    map_smul := fl.map_smul
    map_bracket := fun x y => by
      have hc : mkBF ((sl2LieAlg R).bracket x y) ((sl2LieAlg R).bracket x y) =
          (sl2LieAlg (BoolFun R)).bracket (mkBF x x) (mkBF y y) := rfl
      show evalT (f.toFun (mkBF ((sl2LieAlg R).bracket x y) ((sl2LieAlg R).bracket x y))) = _
      erw [hc, f.map_bracket]; rfl }

private def conjLinAut {k : Type u} [CommRing k] (f : LinAut (sl2LieAlg (GaussExt k))) :
    LinAut (sl2LieAlg (GaussExt k)) where
  toFun v := sl2Conj (f.toFun (sl2Conj v))
  invFun v := sl2Conj (f.invFun (sl2Conj v))
  left_inv v := by
    show sl2Conj (f.invFun (sl2Conj (sl2Conj (f.toFun (sl2Conj v))))) = v
    erw [sl2Conj_conj, f.left_inv, sl2Conj_conj]
  right_inv v := by
    show sl2Conj (f.toFun (sl2Conj (sl2Conj (f.invFun (sl2Conj v))))) = v
    erw [sl2Conj_conj, f.right_inv, sl2Conj_conj]
  map_add x y := by
    have h1 : ∀ a b : Sl2 (GaussExt k), sl2Conj ((sl2LieAlg (GaussExt k)).add a b) =
        (sl2LieAlg (GaussExt k)).add (sl2Conj a) (sl2Conj b) := fun a b =>
      Prod.ext (gaussConj_add _ _) (Prod.ext (gaussConj_add _ _) (gaussConj_add _ _))
    show sl2Conj (f.toFun (sl2Conj ((sl2LieAlg (GaussExt k)).add x y))) = _
    erw [h1 x y, f.map_add, h1]
  map_smul r x := by
    have h1 : ∀ (c : GaussExt k) (a : Sl2 (GaussExt k)),
        sl2Conj ((sl2LieAlg (GaussExt k)).smul c a) =
        (sl2LieAlg (GaussExt k)).smul (gaussConj c) (sl2Conj a) := fun c a =>
      Prod.ext (gaussConj_mul _ _) (Prod.ext (gaussConj_mul _ _) (gaussConj_mul _ _))
    show sl2Conj (f.toFun (sl2Conj ((sl2LieAlg (GaussExt k)).smul r x))) = _
    erw [h1 r x, f.map_smul, h1, gaussConj_conj]

private def conjLieAut {k : Type u} [CommRing k] (f : LieAlgAut (sl2LieAlg (GaussExt k))) :
    LieAlgAut (sl2LieAlg (GaussExt k)) :=
  let fl := conjLinAut ((forgetBracketHom (sl2LieAlg (GaussExt k))).toFun f)
  { toFun := fl.toFun
    invFun := fl.invFun
    left_inv := fl.left_inv
    right_inv := fl.right_inv
    map_add := fl.map_add
    map_smul := fl.map_smul
    map_bracket := fun x y => by
      have hbr : ∀ a b : Sl2 (GaussExt k),
          sl2Conj ((sl2LieAlg (GaussExt k)).bracket a b) =
          (sl2LieAlg (GaussExt k)).bracket (sl2Conj a) (sl2Conj b) := fun a b => by
        rcases a with ⟨⟨h1, h2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
        rcases b with ⟨⟨h3, h4⟩, ⟨e3, e4⟩, ⟨f3, f4⟩⟩
        apply Prod.ext
        · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_sub_re, ge_mul_re]; ring)
            (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_sub_im, ge_mul_im]; ring)
        · apply Prod.ext
          · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_add_re, ge_sub_re, ge_mul_re]; ring)
              (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_add_im, ge_sub_im, ge_mul_im]; ring)
          · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_add_re, ge_sub_re, ge_mul_re]; ring)
              (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_add_im, ge_sub_im, ge_mul_im]; ring)
      show sl2Conj (f.toFun (sl2Conj ((sl2LieAlg (GaussExt k)).bracket x y))) = _
      erw [hbr x y, f.map_bracket, hbr]; rfl }

private def packBFLin {R : Type u} [CommRing R] (fF fT : LinAut (sl2LieAlg R)) :
    LinAut (sl2LieAlg (BoolFun R)) where
  toFun v := mkBF (fF.toFun (evalF v)) (fT.toFun (evalT v))
  invFun v := mkBF (fF.invFun (evalF v)) (fT.invFun (evalT v))
  left_inv v := by
    have hF := fF.left_inv (evalF v)
    have hT := fT.left_inv (evalT v)
    apply Prod.ext
    · exact boolFun_ext (congrArg Prod.fst hF) (congrArg Prod.fst hT)
    · apply Prod.ext
      · exact boolFun_ext (congrArg (fun p => p.2.1) hF) (congrArg (fun p => p.2.1) hT)
      · exact boolFun_ext (congrArg (fun p => p.2.2) hF) (congrArg (fun p => p.2.2) hT)
  right_inv v := by
    have hF := fF.right_inv (evalF v)
    have hT := fT.right_inv (evalT v)
    apply Prod.ext
    · exact boolFun_ext (congrArg Prod.fst hF) (congrArg Prod.fst hT)
    · apply Prod.ext
      · exact boolFun_ext (congrArg (fun p => p.2.1) hF) (congrArg (fun p => p.2.1) hT)
      · exact boolFun_ext (congrArg (fun p => p.2.2) hF) (congrArg (fun p => p.2.2) hT)
  map_add x y := by
    have hF := fF.map_add (evalF x) (evalF y)
    have hT := fT.map_add (evalT x) (evalT y)
    apply Prod.ext
    · exact boolFun_ext (congrArg Prod.fst hF) (congrArg Prod.fst hT)
    · apply Prod.ext
      · exact boolFun_ext (congrArg (fun p => p.2.1) hF) (congrArg (fun p => p.2.1) hT)
      · exact boolFun_ext (congrArg (fun p => p.2.2) hF) (congrArg (fun p => p.2.2) hT)
  map_smul r x := by
    have hF := fF.map_smul r.atF (evalF x)
    have hT := fT.map_smul r.atT (evalT x)
    apply Prod.ext
    · exact boolFun_ext (congrArg Prod.fst hF) (congrArg Prod.fst hT)
    · apply Prod.ext
      · exact boolFun_ext (congrArg (fun p => p.2.1) hF) (congrArg (fun p => p.2.1) hT)
      · exact boolFun_ext (congrArg (fun p => p.2.2) hF) (congrArg (fun p => p.2.2) hT)

private def packBFLie {R : Type u} [CommRing R] (fF fT : LieAlgAut (sl2LieAlg R)) :
    LieAlgAut (sl2LieAlg (BoolFun R)) :=
  let fl := packBFLin ((forgetBracketHom (sl2LieAlg R)).toFun fF)
    ((forgetBracketHom (sl2LieAlg R)).toFun fT)
  { toFun := fl.toFun
    invFun := fl.invFun
    left_inv := fl.left_inv
    right_inv := fl.right_inv
    map_add := fl.map_add
    map_smul := fl.map_smul
    map_bracket := fun x y => by
      have hF := fF.map_bracket (evalF x) (evalF y)
      have hT := fT.map_bracket (evalT x) (evalT y)
      apply Prod.ext
      · exact boolFun_ext (congrArg Prod.fst hF) (congrArg Prod.fst hT)
      · apply Prod.ext
        · exact boolFun_ext (congrArg (fun p => p.2.1) hF) (congrArg (fun p => p.2.1) hT)
        · exact boolFun_ext (congrArg (fun p => p.2.2) hF) (congrArg (fun p => p.2.2) hT) }

private def packB2FLin {R : Type u} [CommRing R]
    (fFF fFT fTF fTT : LinAut (sl2LieAlg R)) : LinAut (sl2LieAlg (Bool2Fun R)) where
  toFun v := mkB2F (fFF.toFun (evalFF v)) (fFT.toFun (evalFT v))
    (fTF.toFun (evalTF v)) (fTT.toFun (evalTT v))
  invFun v := mkB2F (fFF.invFun (evalFF v)) (fFT.invFun (evalFT v))
    (fTF.invFun (evalTF v)) (fTT.invFun (evalTT v))
  left_inv v := by
    have h1 := fFF.left_inv (evalFF v); have h2 := fFT.left_inv (evalFT v)
    have h3 := fTF.left_inv (evalTF v); have h4 := fTT.left_inv (evalTT v)
    apply Prod.ext
    · exact bool2Fun_ext (congrArg Prod.fst h1) (congrArg Prod.fst h2)
        (congrArg Prod.fst h3) (congrArg Prod.fst h4)
    · apply Prod.ext
      · exact bool2Fun_ext (congrArg (fun p => p.2.1) h1) (congrArg (fun p => p.2.1) h2)
          (congrArg (fun p => p.2.1) h3) (congrArg (fun p => p.2.1) h4)
      · exact bool2Fun_ext (congrArg (fun p => p.2.2) h1) (congrArg (fun p => p.2.2) h2)
          (congrArg (fun p => p.2.2) h3) (congrArg (fun p => p.2.2) h4)
  right_inv v := by
    have h1 := fFF.right_inv (evalFF v); have h2 := fFT.right_inv (evalFT v)
    have h3 := fTF.right_inv (evalTF v); have h4 := fTT.right_inv (evalTT v)
    apply Prod.ext
    · exact bool2Fun_ext (congrArg Prod.fst h1) (congrArg Prod.fst h2)
        (congrArg Prod.fst h3) (congrArg Prod.fst h4)
    · apply Prod.ext
      · exact bool2Fun_ext (congrArg (fun p => p.2.1) h1) (congrArg (fun p => p.2.1) h2)
          (congrArg (fun p => p.2.1) h3) (congrArg (fun p => p.2.1) h4)
      · exact bool2Fun_ext (congrArg (fun p => p.2.2) h1) (congrArg (fun p => p.2.2) h2)
          (congrArg (fun p => p.2.2) h3) (congrArg (fun p => p.2.2) h4)
  map_add x y := by
    have h1 := fFF.map_add (evalFF x) (evalFF y); have h2 := fFT.map_add (evalFT x) (evalFT y)
    have h3 := fTF.map_add (evalTF x) (evalTF y); have h4 := fTT.map_add (evalTT x) (evalTT y)
    apply Prod.ext
    · exact bool2Fun_ext (congrArg Prod.fst h1) (congrArg Prod.fst h2)
        (congrArg Prod.fst h3) (congrArg Prod.fst h4)
    · apply Prod.ext
      · exact bool2Fun_ext (congrArg (fun p => p.2.1) h1) (congrArg (fun p => p.2.1) h2)
          (congrArg (fun p => p.2.1) h3) (congrArg (fun p => p.2.1) h4)
      · exact bool2Fun_ext (congrArg (fun p => p.2.2) h1) (congrArg (fun p => p.2.2) h2)
          (congrArg (fun p => p.2.2) h3) (congrArg (fun p => p.2.2) h4)
  map_smul r x := by
    have h1 := fFF.map_smul r.atFF (evalFF x); have h2 := fFT.map_smul r.atFT (evalFT x)
    have h3 := fTF.map_smul r.atTF (evalTF x); have h4 := fTT.map_smul r.atTT (evalTT x)
    apply Prod.ext
    · exact bool2Fun_ext (congrArg Prod.fst h1) (congrArg Prod.fst h2)
        (congrArg Prod.fst h3) (congrArg Prod.fst h4)
    · apply Prod.ext
      · exact bool2Fun_ext (congrArg (fun p => p.2.1) h1) (congrArg (fun p => p.2.1) h2)
          (congrArg (fun p => p.2.1) h3) (congrArg (fun p => p.2.1) h4)
      · exact bool2Fun_ext (congrArg (fun p => p.2.2) h1) (congrArg (fun p => p.2.2) h2)
          (congrArg (fun p => p.2.2) h3) (congrArg (fun p => p.2.2) h4)

private def packB2FLie {R : Type u} [CommRing R]
    (fFF fFT fTF fTT : LieAlgAut (sl2LieAlg R)) : LieAlgAut (sl2LieAlg (Bool2Fun R)) :=
  let fg := forgetBracketHom (sl2LieAlg R)
  let fl := packB2FLin (fg.toFun fFF) (fg.toFun fFT) (fg.toFun fTF) (fg.toFun fTT)
  { toFun := fl.toFun
    invFun := fl.invFun
    left_inv := fl.left_inv
    right_inv := fl.right_inv
    map_add := fl.map_add
    map_smul := fl.map_smul
    map_bracket := fun x y => by
      have h1 := fFF.map_bracket (evalFF x) (evalFF y); have h2 := fFT.map_bracket (evalFT x) (evalFT y)
      have h3 := fTF.map_bracket (evalTF x) (evalTF y); have h4 := fTT.map_bracket (evalTT x) (evalTT y)
      apply Prod.ext
      · exact bool2Fun_ext (congrArg Prod.fst h1) (congrArg Prod.fst h2)
          (congrArg Prod.fst h3) (congrArg Prod.fst h4)
      · apply Prod.ext
        · exact bool2Fun_ext (congrArg (fun p => p.2.1) h1) (congrArg (fun p => p.2.1) h2)
            (congrArg (fun p => p.2.1) h3) (congrArg (fun p => p.2.1) h4)
        · exact bool2Fun_ext (congrArg (fun p => p.2.2) h1) (congrArg (fun p => p.2.2) h2)
            (congrArg (fun p => p.2.2) h3) (congrArg (fun p => p.2.2) h4) }

private def liftLinAutGauss {k : Type u} [CommRing k] (f : LinAut (sl2LieAlg k)) :
    LinAut (sl2LieAlg (GaussExt k)) where
  toFun v :=
    let r := f.toFun (sl2Re v)
    let m := f.toFun (sl2Im v)
    (⟨r.1, m.1⟩, ⟨r.2.1, m.2.1⟩, ⟨r.2.2, m.2.2⟩)
  invFun v :=
    let r := f.invFun (sl2Re v)
    let m := f.invFun (sl2Im v)
    (⟨r.1, m.1⟩, ⟨r.2.1, m.2.1⟩, ⟨r.2.2, m.2.2⟩)
  left_inv v := by
    have hr := f.left_inv (sl2Re v)
    have hm := f.left_inv (sl2Im v)
    apply Prod.ext
    · exact gaussExt_ext (congrArg Prod.fst hr) (congrArg Prod.fst hm)
    · apply Prod.ext
      · exact gaussExt_ext (congrArg (fun p => p.2.1) hr) (congrArg (fun p => p.2.1) hm)
      · exact gaussExt_ext (congrArg (fun p => p.2.2) hr) (congrArg (fun p => p.2.2) hm)
  right_inv v := by
    have hr := f.right_inv (sl2Re v)
    have hm := f.right_inv (sl2Im v)
    apply Prod.ext
    · exact gaussExt_ext (congrArg Prod.fst hr) (congrArg Prod.fst hm)
    · apply Prod.ext
      · exact gaussExt_ext (congrArg (fun p => p.2.1) hr) (congrArg (fun p => p.2.1) hm)
      · exact gaussExt_ext (congrArg (fun p => p.2.2) hr) (congrArg (fun p => p.2.2) hm)
  map_add x y := by
    have hr := f.map_add (sl2Re x) (sl2Re y)
    have hm := f.map_add (sl2Im x) (sl2Im y)
    apply Prod.ext
    · exact gaussExt_ext (congrArg Prod.fst hr) (congrArg Prod.fst hm)
    · apply Prod.ext
      · exact gaussExt_ext (congrArg (fun p => p.2.1) hr) (congrArg (fun p => p.2.1) hm)
      · exact gaussExt_ext (congrArg (fun p => p.2.2) hr) (congrArg (fun p => p.2.2) hm)
  map_smul r x := by
    rcases r with ⟨a, b⟩
    have hre : sl2Re ((sl2LieAlg (GaussExt k)).smul ⟨a, b⟩ x) =
        (sl2LieAlg k).add ((sl2LieAlg k).smul a (sl2Re x)) ((sl2LieAlg k).smul (-b) (sl2Im x)) := by
      apply Prod.ext; · dsimp only [sl2Re, sl2Im, sl2LieAlg]; rw [ge_mul_re]; ring
      apply Prod.ext <;> (dsimp only [sl2Re, sl2Im, sl2LieAlg]; rw [ge_mul_re]; ring)
    have him : sl2Im ((sl2LieAlg (GaussExt k)).smul ⟨a, b⟩ x) =
        (sl2LieAlg k).add ((sl2LieAlg k).smul a (sl2Im x)) ((sl2LieAlg k).smul b (sl2Re x)) := by
      apply Prod.ext; · dsimp only [sl2Re, sl2Im, sl2LieAlg]; rw [ge_mul_im]
      apply Prod.ext <;> (dsimp only [sl2Re, sl2Im, sl2LieAlg]; rw [ge_mul_im])
    have hfr : f.toFun (sl2Re ((sl2LieAlg (GaussExt k)).smul ⟨a, b⟩ x)) =
        (sl2LieAlg k).add ((sl2LieAlg k).smul a (f.toFun (sl2Re x)))
          ((sl2LieAlg k).smul (-b) (f.toFun (sl2Im x))) := by
      erw [hre, f.map_add, f.map_smul, f.map_smul]
    have hfi : f.toFun (sl2Im ((sl2LieAlg (GaussExt k)).smul ⟨a, b⟩ x)) =
        (sl2LieAlg k).add ((sl2LieAlg k).smul a (f.toFun (sl2Im x)))
          ((sl2LieAlg k).smul b (f.toFun (sl2Re x))) := by
      erw [him, f.map_add, f.map_smul, f.map_smul]
    apply Prod.ext
    · apply gaussExt_ext
      · show (f.toFun (sl2Re ((sl2LieAlg (GaussExt k)).smul ⟨a, b⟩ x))).1 = _
        rw [hfr]; dsimp only [sl2LieAlg]; rw [ge_mul_re]; ring
      · show (f.toFun (sl2Im ((sl2LieAlg (GaussExt k)).smul ⟨a, b⟩ x))).1 = _
        rw [hfi]; dsimp only [sl2LieAlg]; rw [ge_mul_im]
    · apply Prod.ext
      · apply gaussExt_ext
        · show (f.toFun (sl2Re ((sl2LieAlg (GaussExt k)).smul ⟨a, b⟩ x))).2.1 = _
          rw [hfr]; dsimp only [sl2LieAlg]; rw [ge_mul_re]; ring
        · show (f.toFun (sl2Im ((sl2LieAlg (GaussExt k)).smul ⟨a, b⟩ x))).2.1 = _
          rw [hfi]; dsimp only [sl2LieAlg]; rw [ge_mul_im]
      · apply gaussExt_ext
        · show (f.toFun (sl2Re ((sl2LieAlg (GaussExt k)).smul ⟨a, b⟩ x))).2.2 = _
          rw [hfr]; dsimp only [sl2LieAlg]; rw [ge_mul_re]; ring
        · show (f.toFun (sl2Im ((sl2LieAlg (GaussExt k)).smul ⟨a, b⟩ x))).2.2 = _
          rw [hfi]; dsimp only [sl2LieAlg]; rw [ge_mul_im]

private def liftLieAutGauss {k : Type u} [CommRing k] (f : LieAlgAut (sl2LieAlg k)) :
    LieAlgAut (sl2LieAlg (GaussExt k)) :=
  let fl := liftLinAutGauss ((forgetBracketHom (sl2LieAlg k)).toFun f)
  { toFun := fl.toFun
    invFun := fl.invFun
    left_inv := fl.left_inv
    right_inv := fl.right_inv
    map_add := fl.map_add
    map_smul := fl.map_smul
    map_bracket := fun x y => by
      have hbr_re : sl2Re ((sl2LieAlg (GaussExt k)).bracket x y) =
          (sl2LieAlg k).add ((sl2LieAlg k).bracket (sl2Re x) (sl2Re y))
            ((sl2LieAlg k).neg ((sl2LieAlg k).bracket (sl2Im x) (sl2Im y))) := by
        rcases x with ⟨⟨h1, h2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
        rcases y with ⟨⟨h3, h4⟩, ⟨e3, e4⟩, ⟨f3, f4⟩⟩
        apply Prod.ext
        · dsimp only [sl2Re, sl2Im, sl2LieAlg]; simp only [ge_sub_re, ge_mul_re]; ring
        apply Prod.ext <;> (dsimp only [sl2Re, sl2Im, sl2LieAlg]; simp only [ge_add_re, ge_sub_re, ge_mul_re]; ring)
      have hbr_im : sl2Im ((sl2LieAlg (GaussExt k)).bracket x y) =
          (sl2LieAlg k).add ((sl2LieAlg k).bracket (sl2Re x) (sl2Im y))
            ((sl2LieAlg k).bracket (sl2Im x) (sl2Re y)) := by
        rcases x with ⟨⟨h1, h2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
        rcases y with ⟨⟨h3, h4⟩, ⟨e3, e4⟩, ⟨f3, f4⟩⟩
        apply Prod.ext
        · dsimp only [sl2Re, sl2Im, sl2LieAlg]; simp only [ge_sub_im, ge_mul_im]; ring
        apply Prod.ext <;> (dsimp only [sl2Re, sl2Im, sl2LieAlg]; simp only [ge_add_im, ge_sub_im, ge_mul_im]; ring)
      have hneg : ∀ u : Sl2 k, f.toFun ((sl2LieAlg k).neg u) = (sl2LieAlg k).neg (f.toFun u) := by
        intro u
        have h1 : (sl2LieAlg k).neg u = (sl2LieAlg k).smul (-1 : k) u := by
          rcases u with ⟨a, b, c⟩
          apply Prod.ext; · dsimp only [sl2LieAlg]; ring
          apply Prod.ext <;> (dsimp only [sl2LieAlg]; ring)
        have h2 : (sl2LieAlg k).neg (f.toFun u) = (sl2LieAlg k).smul (-1 : k) (f.toFun u) := by
          rcases f.toFun u with ⟨a, b, c⟩
          apply Prod.ext; · dsimp only [sl2LieAlg]; ring
          apply Prod.ext <;> (dsimp only [sl2LieAlg]; ring)
        erw [h1, f.map_smul, h2]
      have hfr : f.toFun (sl2Re ((sl2LieAlg (GaussExt k)).bracket x y)) =
          (sl2LieAlg k).add ((sl2LieAlg k).bracket (f.toFun (sl2Re x)) (f.toFun (sl2Re y)))
            ((sl2LieAlg k).neg ((sl2LieAlg k).bracket (f.toFun (sl2Im x)) (f.toFun (sl2Im y)))) := by
        erw [hbr_re, f.map_add, hneg, f.map_bracket, f.map_bracket]
      have hfi : f.toFun (sl2Im ((sl2LieAlg (GaussExt k)).bracket x y)) =
          (sl2LieAlg k).add ((sl2LieAlg k).bracket (f.toFun (sl2Re x)) (f.toFun (sl2Im y)))
            ((sl2LieAlg k).bracket (f.toFun (sl2Im x)) (f.toFun (sl2Re y))) := by
        erw [hbr_im, f.map_add, f.map_bracket, f.map_bracket]
      apply Prod.ext
      · apply gaussExt_ext
        · show (f.toFun (sl2Re ((sl2LieAlg (GaussExt k)).bracket x y))).1 = _
          rw [hfr]; dsimp only [fl, liftLinAutGauss, forgetBracketHom, sl2LieAlg]; simp only [ge_sub_re, ge_mul_re]; ring
        · show (f.toFun (sl2Im ((sl2LieAlg (GaussExt k)).bracket x y))).1 = _
          rw [hfi]; dsimp only [fl, liftLinAutGauss, forgetBracketHom, sl2LieAlg]; simp only [ge_sub_im, ge_mul_im]; ring
      · apply Prod.ext
        · apply gaussExt_ext
          · show (f.toFun (sl2Re ((sl2LieAlg (GaussExt k)).bracket x y))).2.1 = _
            rw [hfr]; dsimp only [fl, liftLinAutGauss, forgetBracketHom, sl2LieAlg]; simp only [ge_add_re, ge_sub_re, ge_mul_re]; ring
          · show (f.toFun (sl2Im ((sl2LieAlg (GaussExt k)).bracket x y))).2.1 = _
            rw [hfi]; dsimp only [fl, liftLinAutGauss, forgetBracketHom, sl2LieAlg]; simp only [ge_add_im, ge_sub_im, ge_mul_im]; ring
        · apply gaussExt_ext
          · show (f.toFun (sl2Re ((sl2LieAlg (GaussExt k)).bracket x y))).2.2 = _
            rw [hfr]; dsimp only [fl, liftLinAutGauss, forgetBracketHom, sl2LieAlg]; simp only [ge_add_re, ge_sub_re, ge_mul_re]; ring
          · show (f.toFun (sl2Im ((sl2LieAlg (GaussExt k)).bracket x y))).2.2 = _
            rw [hfi]; dsimp only [fl, liftLinAutGauss, forgetBracketHom, sl2LieAlg]; simp only [ge_add_im, ge_sub_im, ge_mul_im]; ring }

private lemma neg_eq_self_zero {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) {x : k}
    (hx : -x = x) : x = 0 := by
  have h1 : (2 : k) * x = 0 := by
    calc (2 : k) * x = x + x := by ring
      _ = -x + x := by rw [hx]
      _ = 0 := neg_add_cancel x
  calc x = (2 : k)⁻¹ * ((2 : k) * x) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    _ = (2 : k)⁻¹ * 0 := by rw [h1]
    _ = 0 := mul_zero _

private lemma gauss_fixed_eq_embed {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    {z : GaussExt k} (hz : gaussConj z = z) : z.im = 0 :=
  neg_eq_self_zero h2 (congrArg GaussExt.im hz)

private def sl2GaloisCosimp (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) : CosimpLieAlg k where
  RT := GaussExt k
  RT1 := BoolFun (GaussExt k)
  RT2 := Bool2Fun (GaussExt k)
  instRT := instCommRingGaussExt k
  instRT1 := instCommRingBoolFun (GaussExt k)
  instRT2 := instCommRingBool2Fun (GaussExt k)
  rE := fun a => ⟨a, 0⟩
  rD0 := fun z => ⟨z, z⟩
  rD1 := fun z => ⟨z, gaussConj z⟩
  rE_one := rfl
  rE_add := fun _ _ => gaussExt_ext rfl (by erw [ge_add_im]; ring)
  rE_mul := fun _ _ => gaussExt_ext (by erw [ge_mul_re]; ring) (by erw [ge_mul_im]; ring)
  rD0_rE := fun _ => boolFun_ext rfl (gaussExt_ext rfl neg_zero.symm)
  gS := sl2LieAlg k
  g0 := sl2LieAlg (GaussExt k)
  g1 := sl2LieAlg (BoolFun (GaussExt k))
  g2 := sl2LieAlg (Bool2Fun (GaussExt k))
  eL := sl2Embed
  d0L := fun v => mkBF v v
  d1L := fun v => mkBF v (sl2Conj v)
  eL_add := fun _ _ => Prod.ext (gaussExt_ext rfl (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_add_im]; ring))
    (Prod.ext (gaussExt_ext rfl (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_add_im]; ring))
      (gaussExt_ext rfl (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_add_im]; ring)))
  eL_smul := fun _ _ => Prod.ext
    (gaussExt_ext (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_re]; ring)
      (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_im]; ring))
    (Prod.ext
      (gaussExt_ext (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_re]; ring)
        (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_im]; ring))
      (gaussExt_ext (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_re]; ring)
        (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_im]; ring)))
  eL_bracket := fun _ _ => Prod.ext
    (gaussExt_ext (by simp only [sl2LieAlg, sl2Embed, ge_sub_re, ge_mul_re]; ring)
      (by simp only [sl2LieAlg, sl2Embed, ge_sub_im, ge_mul_im]; ring))
    (Prod.ext
      (gaussExt_ext (by simp only [sl2LieAlg, sl2Embed, ge_add_re, ge_sub_re, ge_mul_re]; ring)
        (by simp only [sl2LieAlg, sl2Embed, ge_add_im, ge_sub_im, ge_mul_im]; ring))
      (gaussExt_ext (by simp only [sl2LieAlg, sl2Embed, ge_add_re, ge_sub_re, ge_mul_re]; ring)
        (by simp only [sl2LieAlg, sl2Embed, ge_add_im, ge_sub_im, ge_mul_im]; ring)))
  d0L_zero := rfl
  d1L_zero := Prod.ext (boolFun_ext rfl (gaussExt_ext rfl neg_zero))
    (Prod.ext (boolFun_ext rfl (gaussExt_ext rfl neg_zero))
      (boolFun_ext rfl (gaussExt_ext rfl neg_zero)))
  d0L_add := fun _ _ => rfl
  d1L_add := fun _ _ => Prod.ext (boolFun_ext rfl (gaussConj_add _ _))
    (Prod.ext (boolFun_ext rfl (gaussConj_add _ _)) (boolFun_ext rfl (gaussConj_add _ _)))
  d0L_neg := fun _ => rfl
  d1L_neg := fun _ => Prod.ext (boolFun_ext rfl (gaussExt_ext rfl rfl))
    (Prod.ext (boolFun_ext rfl (gaussExt_ext rfl rfl)) (boolFun_ext rfl (gaussExt_ext rfl rfl)))
  d0L_smul := fun _ _ => rfl
  d1L_smul := fun _ _ => Prod.ext (boolFun_ext rfl (gaussConj_mul _ _))
    (Prod.ext (boolFun_ext rfl (gaussConj_mul _ _)) (boolFun_ext rfl (gaussConj_mul _ _)))
  d0L_bracket := fun _ _ => rfl
  d1L_bracket := fun x y => by
    rcases x with ⟨⟨h1, h2'⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
    rcases y with ⟨⟨h3, h4⟩, ⟨e3, e4⟩, ⟨f3, f4⟩⟩
    have hbr : sl2Conj ((sl2LieAlg (GaussExt k)).bracket (⟨h1, h2'⟩, ⟨e1, e2⟩, ⟨f1, f2⟩)
        (⟨h3, h4⟩, ⟨e3, e4⟩, ⟨f3, f4⟩)) =
        (sl2LieAlg (GaussExt k)).bracket (sl2Conj (⟨h1, h2'⟩, ⟨e1, e2⟩, ⟨f1, f2⟩))
          (sl2Conj (⟨h3, h4⟩, ⟨e3, e4⟩, ⟨f3, f4⟩)) := by
      apply Prod.ext
      · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_sub_re, ge_mul_re]; ring)
          (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_sub_im, ge_mul_im]; ring)
      · apply Prod.ext
        · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_add_re, ge_sub_re, ge_mul_re]; ring)
            (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_add_im, ge_sub_im, ge_mul_im]; ring)
        · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_add_re, ge_sub_re, ge_mul_re]; ring)
            (by dsimp only [sl2LieAlg, sl2Conj, gaussConj]; simp only [ge_add_im, ge_sub_im, ge_mul_im]; ring)
    apply Prod.ext
    · exact boolFun_ext rfl (congrArg Prod.fst hbr)
    · apply Prod.ext
      · exact boolFun_ext rfl (congrArg (fun p => p.2.1) hbr)
      · exact boolFun_ext rfl (congrArg (fun p => p.2.2) hbr)
  eL_inj := fun _ _ h => Prod.ext (congrArg (fun p : Sl2 (GaussExt k) => p.1.re) h)
    (Prod.ext (congrArg (fun p : Sl2 (GaussExt k) => p.2.1.re) h)
      (congrArg (fun p : Sl2 (GaussExt k) => p.2.2.re) h))
  eL_eq_iff := fun v => by
    constructor
    · rintro ⟨x, rfl⟩
      apply Prod.ext
      · exact boolFun_ext rfl (gaussExt_ext rfl neg_zero.symm)
      · apply Prod.ext
        · exact boolFun_ext rfl (gaussExt_ext rfl neg_zero.symm)
        · exact boolFun_ext rfl (gaussExt_ext rfl neg_zero.symm)
    · intro h
      have h1 : gaussConj v.1 = v.1 := (congrArg (fun w : Sl2 (BoolFun (GaussExt k)) => w.1.atT) h).symm
      have h2' : gaussConj v.2.1 = v.2.1 := (congrArg (fun w : Sl2 (BoolFun (GaussExt k)) => w.2.1.atT) h).symm
      have h3 : gaussConj v.2.2 = v.2.2 := (congrArg (fun w : Sl2 (BoolFun (GaussExt k)) => w.2.2.atT) h).symm
      refine ⟨sl2Re v, ?_⟩
      apply Prod.ext
      · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 h1).symm
      · apply Prod.ext
        · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 h2').symm
        · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 h3).symm
  eA := ⟨liftLieAutGauss, fun _ _ => lieAlgAut_ext fun _ => rfl⟩
  d0A := ⟨fun f => packBFLie f f, fun _ _ => lieAlgAut_ext fun _ => rfl⟩
  d1A :=
    { toFun := fun f => packBFLie f (conjLieAut f)
      map_mul := fun f g => by
        apply lieAlgAut_ext
        intro v
        have hT : (conjLieAut (f * g)).toFun (evalT v) =
            (conjLieAut f).toFun ((conjLieAut g).toFun (evalT v)) := by
          show sl2Conj (f.toFun (g.toFun (sl2Conj (evalT v)))) =
            sl2Conj (f.toFun (sl2Conj (sl2Conj (g.toFun (sl2Conj (evalT v))))))
          erw [sl2Conj_conj]
        apply Prod.ext
        · exact boolFun_ext rfl (congrArg Prod.fst hT)
        · apply Prod.ext
          · exact boolFun_ext rfl (congrArg (fun p => p.2.1) hT)
          · exact boolFun_ext rfl (congrArg (fun p => p.2.2) hT) }
  d01A :=
    { toFun := fun f => packB2FLie (fiberLieF f) (fiberLieF f) (fiberLieT f) (fiberLieT f)
      map_mul := fun f g => by
        apply lieAlgAut_ext
        intro v
        have hF1 := linAut_bf_fiberF ((forgetBracketHom _).toFun f) (g.toFun (mkBF (evalFF v) (evalFF v)))
        have hF2 := linAut_bf_fiberF ((forgetBracketHom _).toFun f) (g.toFun (mkBF (evalFT v) (evalFT v)))
        have hT1 := linAut_bf_fiberT ((forgetBracketHom _).toFun f) (g.toFun (mkBF (evalTF v) (evalTF v)))
        have hT2 := linAut_bf_fiberT ((forgetBracketHom _).toFun f) (g.toFun (mkBF (evalTT v) (evalTT v)))
        apply Prod.ext
        · exact bool2Fun_ext (congrArg Prod.fst hF1) (congrArg Prod.fst hF2)
            (congrArg Prod.fst hT1) (congrArg Prod.fst hT2)
        · apply Prod.ext
          · exact bool2Fun_ext (congrArg (fun p => p.2.1) hF1) (congrArg (fun p => p.2.1) hF2)
              (congrArg (fun p => p.2.1) hT1) (congrArg (fun p => p.2.1) hT2)
          · exact bool2Fun_ext (congrArg (fun p => p.2.2) hF1) (congrArg (fun p => p.2.2) hF2)
              (congrArg (fun p => p.2.2) hT1) (congrArg (fun p => p.2.2) hT2) }
  d12A :=
    { toFun := fun f => packB2FLie (fiberLieF f) (fiberLieT f)
        (conjLieAut (fiberLieF f)) (conjLieAut (fiberLieT f))
      map_mul := fun f g => by
        apply lieAlgAut_ext
        intro v
        have hFF := linAut_bf_fiberF ((forgetBracketHom _).toFun f) (g.toFun (mkBF (evalFF v) (evalFF v)))
        have hFT := linAut_bf_fiberT ((forgetBracketHom _).toFun f) (g.toFun (mkBF (evalFT v) (evalFT v)))
        have hTF : sl2Conj (evalF (f.toFun (g.toFun (mkBF (sl2Conj (evalTF v)) (sl2Conj (evalTF v)))))) =
            sl2Conj (evalF (f.toFun (mkBF (sl2Conj (sl2Conj (evalF (g.toFun (mkBF (sl2Conj (evalTF v)) (sl2Conj (evalTF v)))))))
              (sl2Conj (sl2Conj (evalF (g.toFun (mkBF (sl2Conj (evalTF v)) (sl2Conj (evalTF v)))))))))) := by
          rw [sl2Conj_conj]
          exact congrArg sl2Conj (linAut_bf_fiberF ((forgetBracketHom _).toFun f)
            (g.toFun (mkBF (sl2Conj (evalTF v)) (sl2Conj (evalTF v)))))
        have hTT : sl2Conj (evalT (f.toFun (g.toFun (mkBF (sl2Conj (evalTT v)) (sl2Conj (evalTT v)))))) =
            sl2Conj (evalT (f.toFun (mkBF (sl2Conj (sl2Conj (evalT (g.toFun (mkBF (sl2Conj (evalTT v)) (sl2Conj (evalTT v)))))))
              (sl2Conj (sl2Conj (evalT (g.toFun (mkBF (sl2Conj (evalTT v)) (sl2Conj (evalTT v)))))))))) := by
          rw [sl2Conj_conj]
          exact congrArg sl2Conj (linAut_bf_fiberT ((forgetBracketHom _).toFun f)
            (g.toFun (mkBF (sl2Conj (evalTT v)) (sl2Conj (evalTT v)))))
        apply Prod.ext
        · exact bool2Fun_ext (congrArg Prod.fst hFF) (congrArg Prod.fst hFT)
            (congrArg Prod.fst hTF) (congrArg Prod.fst hTT)
        · apply Prod.ext
          · exact bool2Fun_ext (congrArg (fun p => p.2.1) hFF) (congrArg (fun p => p.2.1) hFT)
              (congrArg (fun p => p.2.1) hTF) (congrArg (fun p => p.2.1) hTT)
          · exact bool2Fun_ext (congrArg (fun p => p.2.2) hFF) (congrArg (fun p => p.2.2) hFT)
              (congrArg (fun p => p.2.2) hTF) (congrArg (fun p => p.2.2) hTT) }
  d02A :=
    { toFun := fun f => packB2FLie (fiberLieF f) (fiberLieT f) (fiberLieT f) (fiberLieF f)
      map_mul := fun f g => by
        apply lieAlgAut_ext
        intro v
        have h1 := linAut_bf_fiberF ((forgetBracketHom _).toFun f) (g.toFun (mkBF (evalFF v) (evalFF v)))
        have h2 := linAut_bf_fiberT ((forgetBracketHom _).toFun f) (g.toFun (mkBF (evalFT v) (evalFT v)))
        have h3 := linAut_bf_fiberT ((forgetBracketHom _).toFun f) (g.toFun (mkBF (evalTF v) (evalTF v)))
        have h4 := linAut_bf_fiberF ((forgetBracketHom _).toFun f) (g.toFun (mkBF (evalTT v) (evalTT v)))
        apply Prod.ext
        · exact bool2Fun_ext (congrArg Prod.fst h1) (congrArg Prod.fst h2)
            (congrArg Prod.fst h3) (congrArg Prod.fst h4)
        · apply Prod.ext
          · exact bool2Fun_ext (congrArg (fun p => p.2.1) h1) (congrArg (fun p => p.2.1) h2)
              (congrArg (fun p => p.2.1) h3) (congrArg (fun p => p.2.1) h4)
          · exact bool2Fun_ext (congrArg (fun p => p.2.2) h1) (congrArg (fun p => p.2.2) h2)
              (congrArg (fun p => p.2.2) h3) (congrArg (fun p => p.2.2) h4) }
  eA_inj := fun _ _ h => by
    apply lieAlgAut_ext
    intro v
    have hv := congrArg (fun f : LieAlgAut (sl2LieAlg (GaussExt k)) => f.toFun (sl2Embed v)) h
    exact Prod.ext (congrArg (fun p : Sl2 (GaussExt k) => p.1.re) hv)
      (Prod.ext (congrArg (fun p : Sl2 (GaussExt k) => p.2.1.re) hv)
        (congrArg (fun p : Sl2 (GaussExt k) => p.2.2.re) hv))
  eA_eq_iff := fun a => by
    constructor
    · rintro ⟨x, rfl⟩
      apply lieAlgAut_ext
      intro v
      have hcomm : ∀ w, sl2Conj ((liftLieAutGauss x).toFun (sl2Conj w)) = (liftLieAutGauss x).toFun w := by
        intro w
        have hneg : ∀ u : Sl2 k, x.toFun ((sl2LieAlg k).neg u) = (sl2LieAlg k).neg (x.toFun u) := by
          intro u
          have h1 : (sl2LieAlg k).neg u = (sl2LieAlg k).smul (-1 : k) u := by
            rcases u with ⟨u1, u2, u3⟩
            apply Prod.ext; · dsimp only [sl2LieAlg]; ring
            apply Prod.ext <;> (dsimp only [sl2LieAlg]; ring)
          have h2' : (sl2LieAlg k).neg (x.toFun u) = (sl2LieAlg k).smul (-1 : k) (x.toFun u) := by
            rcases x.toFun u with ⟨u1, u2, u3⟩
            apply Prod.ext; · dsimp only [sl2LieAlg]; ring
            apply Prod.ext <;> (dsimp only [sl2LieAlg]; ring)
          erw [h1, x.map_smul, h2']
        have him : sl2Im (sl2Conj w) = (sl2LieAlg k).neg (sl2Im w) := rfl
        have hre : sl2Re (sl2Conj w) = sl2Re w := rfl
        change sl2Conj (let r := x.toFun (sl2Re (sl2Conj w)); let m := x.toFun (sl2Im (sl2Conj w));
          (⟨r.1, m.1⟩, ⟨r.2.1, m.2.1⟩, ⟨r.2.2, m.2.2⟩)) = _
        rw [hre, him, hneg]
        apply Prod.ext
        · exact gaussExt_ext rfl (neg_neg _)
        · apply Prod.ext
          · exact gaussExt_ext rfl (neg_neg _)
          · exact gaussExt_ext rfl (neg_neg _)
      have hT := (hcomm (evalT v)).symm
      apply Prod.ext
      · exact boolFun_ext rfl (congrArg Prod.fst hT)
      · apply Prod.ext
        · exact boolFun_ext rfl (congrArg (fun p => p.2.1) hT)
        · exact boolFun_ext rfl (congrArg (fun p => p.2.2) hT)
    · intro h
      have hcomm : ∀ w, sl2Conj (a.toFun (sl2Conj w)) = a.toFun w := fun w =>
        (congrArg (fun f : LieAlgAut (sl2LieAlg (BoolFun (GaussExt k))) =>
          evalT (f.toFun (mkBF w w))) h).symm
      have hreal_to : ∀ u : Sl2 k, sl2Embed (sl2Re (a.toFun (sl2Embed u))) = a.toFun (sl2Embed u) := by
        intro u
        have hc : sl2Conj (sl2Embed u) = sl2Embed u :=
          Prod.ext (gaussExt_ext rfl neg_zero) (Prod.ext (gaussExt_ext rfl neg_zero) (gaussExt_ext rfl neg_zero))
        have hfix := hcomm (sl2Embed u)
        rw [hc] at hfix
        apply Prod.ext
        · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg Prod.fst hfix)).symm
        · apply Prod.ext
          · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg (fun p => p.2.1) hfix)).symm
          · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg (fun p => p.2.2) hfix)).symm
      have hreal_inv : ∀ u : Sl2 k, sl2Embed (sl2Re (a.invFun (sl2Embed u))) = a.invFun (sl2Embed u) := by
        intro u
        have hc : sl2Conj (sl2Embed u) = sl2Embed u :=
          Prod.ext (gaussExt_ext rfl neg_zero) (Prod.ext (gaussExt_ext rfl neg_zero) (gaussExt_ext rfl neg_zero))
        have hfix : sl2Conj (a.invFun (sl2Embed u)) = a.invFun (sl2Embed u) := by
          have h1 := hcomm (sl2Conj (a.invFun (sl2Embed u)))
          erw [sl2Conj_conj, a.right_inv, hc] at h1
          have h2'' : a.invFun (a.toFun (sl2Conj (a.invFun (sl2Embed u)))) = a.invFun (sl2Embed u) :=
            congrArg a.invFun h1.symm
          exact (a.left_inv (sl2Conj (a.invFun (sl2Embed u)))).symm.trans h2''
        apply Prod.ext
        · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg Prod.fst hfix)).symm
        · apply Prod.ext
          · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg (fun p => p.2.1) hfix)).symm
          · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg (fun p => p.2.2) hfix)).symm
      let x : LieAlgAut (sl2LieAlg k) :=
        { toFun := fun u => sl2Re (a.toFun (sl2Embed u))
          invFun := fun u => sl2Re (a.invFun (sl2Embed u))
          left_inv := fun u => by erw [hreal_to, a.left_inv]; rfl
          right_inv := fun u => by erw [hreal_inv, a.right_inv]; rfl
          map_add := fun u v => by
            have he : sl2Embed ((sl2LieAlg k).add u v) =
                (sl2LieAlg (GaussExt k)).add (sl2Embed u) (sl2Embed v) :=
              Prod.ext (gaussExt_ext rfl (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_add_im]; ring))
                (Prod.ext (gaussExt_ext rfl (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_add_im]; ring))
                  (gaussExt_ext rfl (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_add_im]; ring)))
            erw [he, a.map_add]; rfl
          map_smul := fun r u => by
            have he : sl2Embed ((sl2LieAlg k).smul r u) =
                (sl2LieAlg (GaussExt k)).smul ⟨r, 0⟩ (sl2Embed u) :=
              Prod.ext
                (gaussExt_ext (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_re]; ring)
                  (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_im]; ring))
                (Prod.ext
                  (gaussExt_ext (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_re]; ring)
                    (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_im]; ring))
                  (gaussExt_ext (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_re]; ring)
                    (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_im]; ring)))
            erw [he, a.map_smul]
            apply Prod.ext; · dsimp only [sl2Re, sl2LieAlg]; rw [ge_mul_re]; ring
            apply Prod.ext <;> (dsimp only [sl2Re, sl2LieAlg]; rw [ge_mul_re]; ring)
          map_bracket := fun u v => by
            have he : sl2Embed ((sl2LieAlg k).bracket u v) =
                (sl2LieAlg (GaussExt k)).bracket (sl2Embed u) (sl2Embed v) :=
              Prod.ext
                (gaussExt_ext (by simp only [sl2LieAlg, sl2Embed, ge_sub_re, ge_mul_re]; ring)
                  (by simp only [sl2LieAlg, sl2Embed, ge_sub_im, ge_mul_im]; ring))
                (Prod.ext
                  (gaussExt_ext (by simp only [sl2LieAlg, sl2Embed, ge_add_re, ge_sub_re, ge_mul_re]; ring)
                    (by simp only [sl2LieAlg, sl2Embed, ge_add_im, ge_sub_im, ge_mul_im]; ring))
                  (gaussExt_ext (by simp only [sl2LieAlg, sl2Embed, ge_add_re, ge_sub_re, ge_mul_re]; ring)
                    (by simp only [sl2LieAlg, sl2Embed, ge_add_im, ge_sub_im, ge_mul_im]; ring)))
            erw [he, a.map_bracket, ← hreal_to u, ← hreal_to v]
            apply Prod.ext; · dsimp only [sl2Re, sl2Embed, sl2LieAlg]; simp only [ge_sub_re, ge_mul_re]; ring
            apply Prod.ext <;> (dsimp only [sl2Re, sl2Embed, sl2LieAlg]; simp only [ge_add_re, ge_sub_re, ge_mul_re]; ring) }
      refine ⟨x, ?_⟩
      apply lieAlgAut_ext
      intro v
      have hdec : a.toFun v = (sl2LieAlg (GaussExt k)).add (sl2Embed (sl2Re (a.toFun (sl2Embed (sl2Re v)))))
          ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (sl2Embed (sl2Re (a.toFun (sl2Embed (sl2Im v)))))) := by
        calc a.toFun v
            = a.toFun ((sl2LieAlg (GaussExt k)).add (sl2Embed (sl2Re v))
                ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (sl2Embed (sl2Im v)))) :=
              congrArg a.toFun (sl2_decomp v)
          _ = (sl2LieAlg (GaussExt k)).add (a.toFun (sl2Embed (sl2Re v)))
                (a.toFun ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (sl2Embed (sl2Im v)))) :=
              a.map_add (sl2Embed (sl2Re v)) ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (sl2Embed (sl2Im v)))
          _ = (sl2LieAlg (GaussExt k)).add (a.toFun (sl2Embed (sl2Re v)))
                ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (a.toFun (sl2Embed (sl2Im v)))) := by
              rw [a.map_smul ⟨0, 1⟩ (sl2Embed (sl2Im v))]
          _ = _ := congrArg₂ (sl2LieAlg (GaussExt k)).add (hreal_to (sl2Re v)).symm (congrArg ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩) (hreal_to (sl2Im v)).symm)
      rw [hdec]
      set r := sl2Re (a.toFun (sl2Embed (sl2Re v)))
      set m := sl2Re (a.toFun (sl2Embed (sl2Im v)))
      change (⟨r.1, m.1⟩, ⟨r.2.1, m.2.1⟩, ⟨r.2.2, m.2.2⟩) =
        (sl2LieAlg (GaussExt k)).add (sl2Embed r) ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (sl2Embed m))
      apply Prod.ext
      · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_re, ge_mul_re]; ring)
          (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_im, ge_mul_im]; ring)
      · apply Prod.ext
        · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_re, ge_mul_re]; ring)
            (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_im, ge_mul_im]; ring)
        · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_re, ge_mul_re]; ring)
            (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_im, ge_mul_im]; ring)
  d01A_d0A := fun _ => lieAlgAut_ext fun _ => rfl
  d01A_d1A := fun _ => lieAlgAut_ext fun _ => rfl
  d12A_d1A := fun a => by
    apply lieAlgAut_ext
    intro v
    have hTT : sl2Conj (sl2Conj (a.toFun (sl2Conj (sl2Conj (evalTT v))))) = a.toFun (evalTT v) := by
      erw [sl2Conj_conj, sl2Conj_conj]
    apply Prod.ext
    · exact bool2Fun_ext rfl rfl rfl (congrArg Prod.fst hTT)
    · apply Prod.ext
      · exact bool2Fun_ext rfl rfl rfl (congrArg (fun p => p.2.1) hTT)
      · exact bool2Fun_ext rfl rfl rfl (congrArg (fun p => p.2.2) hTT)
  eG := ⟨liftLinAutGauss, fun _ _ => linAut_ext fun _ => rfl⟩
  d0G := ⟨fun f => packBFLin f f, fun _ _ => linAut_ext fun _ => rfl⟩
  d1G :=
    { toFun := fun f => packBFLin f (conjLinAut f)
      map_mul := fun f g => by
        apply linAut_ext
        intro v
        have hT : (conjLinAut (f * g)).toFun (evalT v) =
            (conjLinAut f).toFun ((conjLinAut g).toFun (evalT v)) := by
          show sl2Conj (f.toFun (g.toFun (sl2Conj (evalT v)))) =
            sl2Conj (f.toFun (sl2Conj (sl2Conj (g.toFun (sl2Conj (evalT v))))))
          erw [sl2Conj_conj]
        apply Prod.ext
        · exact boolFun_ext rfl (congrArg Prod.fst hT)
        · apply Prod.ext
          · exact boolFun_ext rfl (congrArg (fun p => p.2.1) hT)
          · exact boolFun_ext rfl (congrArg (fun p => p.2.2) hT) }
  d01G :=
    { toFun := fun f => packB2FLin (fiberLinF f) (fiberLinF f) (fiberLinT f) (fiberLinT f)
      map_mul := fun f g => by
        apply linAut_ext
        intro v
        have hF1 := linAut_bf_fiberF f (g.toFun (mkBF (evalFF v) (evalFF v)))
        have hF2 := linAut_bf_fiberF f (g.toFun (mkBF (evalFT v) (evalFT v)))
        have hT1 := linAut_bf_fiberT f (g.toFun (mkBF (evalTF v) (evalTF v)))
        have hT2 := linAut_bf_fiberT f (g.toFun (mkBF (evalTT v) (evalTT v)))
        apply Prod.ext
        · exact bool2Fun_ext (congrArg Prod.fst hF1) (congrArg Prod.fst hF2)
            (congrArg Prod.fst hT1) (congrArg Prod.fst hT2)
        · apply Prod.ext
          · exact bool2Fun_ext (congrArg (fun p => p.2.1) hF1) (congrArg (fun p => p.2.1) hF2)
              (congrArg (fun p => p.2.1) hT1) (congrArg (fun p => p.2.1) hT2)
          · exact bool2Fun_ext (congrArg (fun p => p.2.2) hF1) (congrArg (fun p => p.2.2) hF2)
              (congrArg (fun p => p.2.2) hT1) (congrArg (fun p => p.2.2) hT2) }
  d12G :=
    { toFun := fun f => packB2FLin (fiberLinF f) (fiberLinT f)
        (conjLinAut (fiberLinF f)) (conjLinAut (fiberLinT f))
      map_mul := fun f g => by
        apply linAut_ext
        intro v
        have hFF := linAut_bf_fiberF f (g.toFun (mkBF (evalFF v) (evalFF v)))
        have hFT := linAut_bf_fiberT f (g.toFun (mkBF (evalFT v) (evalFT v)))
        have hTF : sl2Conj (evalF (f.toFun (g.toFun (mkBF (sl2Conj (evalTF v)) (sl2Conj (evalTF v)))))) =
            sl2Conj (evalF (f.toFun (mkBF (sl2Conj (sl2Conj (evalF (g.toFun (mkBF (sl2Conj (evalTF v)) (sl2Conj (evalTF v)))))))
              (sl2Conj (sl2Conj (evalF (g.toFun (mkBF (sl2Conj (evalTF v)) (sl2Conj (evalTF v)))))))))) := by
          rw [sl2Conj_conj]
          exact congrArg sl2Conj (linAut_bf_fiberF f (g.toFun (mkBF (sl2Conj (evalTF v)) (sl2Conj (evalTF v)))))
        have hTT : sl2Conj (evalT (f.toFun (g.toFun (mkBF (sl2Conj (evalTT v)) (sl2Conj (evalTT v)))))) =
            sl2Conj (evalT (f.toFun (mkBF (sl2Conj (sl2Conj (evalT (g.toFun (mkBF (sl2Conj (evalTT v)) (sl2Conj (evalTT v)))))))
              (sl2Conj (sl2Conj (evalT (g.toFun (mkBF (sl2Conj (evalTT v)) (sl2Conj (evalTT v)))))))))) := by
          rw [sl2Conj_conj]
          exact congrArg sl2Conj (linAut_bf_fiberT f (g.toFun (mkBF (sl2Conj (evalTT v)) (sl2Conj (evalTT v)))))
        apply Prod.ext
        · exact bool2Fun_ext (congrArg Prod.fst hFF) (congrArg Prod.fst hFT)
            (congrArg Prod.fst hTF) (congrArg Prod.fst hTT)
        · apply Prod.ext
          · exact bool2Fun_ext (congrArg (fun p => p.2.1) hFF) (congrArg (fun p => p.2.1) hFT)
              (congrArg (fun p => p.2.1) hTF) (congrArg (fun p => p.2.1) hTT)
          · exact bool2Fun_ext (congrArg (fun p => p.2.2) hFF) (congrArg (fun p => p.2.2) hFT)
              (congrArg (fun p => p.2.2) hTF) (congrArg (fun p => p.2.2) hTT) }
  d02G :=
    { toFun := fun f => packB2FLin (fiberLinF f) (fiberLinT f) (fiberLinT f) (fiberLinF f)
      map_mul := fun f g => by
        apply linAut_ext
        intro v
        have h1 := linAut_bf_fiberF f (g.toFun (mkBF (evalFF v) (evalFF v)))
        have h2 := linAut_bf_fiberT f (g.toFun (mkBF (evalFT v) (evalFT v)))
        have h3 := linAut_bf_fiberT f (g.toFun (mkBF (evalTF v) (evalTF v)))
        have h4 := linAut_bf_fiberF f (g.toFun (mkBF (evalTT v) (evalTT v)))
        apply Prod.ext
        · exact bool2Fun_ext (congrArg Prod.fst h1) (congrArg Prod.fst h2)
            (congrArg Prod.fst h3) (congrArg Prod.fst h4)
        · apply Prod.ext
          · exact bool2Fun_ext (congrArg (fun p => p.2.1) h1) (congrArg (fun p => p.2.1) h2)
              (congrArg (fun p => p.2.1) h3) (congrArg (fun p => p.2.1) h4)
          · exact bool2Fun_ext (congrArg (fun p => p.2.2) h1) (congrArg (fun p => p.2.2) h2)
              (congrArg (fun p => p.2.2) h3) (congrArg (fun p => p.2.2) h4) }
  eG_inj := fun _ _ h => by
    apply linAut_ext
    intro v
    have hv := congrArg (fun f : LinAut (sl2LieAlg (GaussExt k)) => f.toFun (sl2Embed v)) h
    exact Prod.ext (congrArg (fun p : Sl2 (GaussExt k) => p.1.re) hv)
      (Prod.ext (congrArg (fun p : Sl2 (GaussExt k) => p.2.1.re) hv)
        (congrArg (fun p : Sl2 (GaussExt k) => p.2.2.re) hv))
  eG_eq_iff := fun a => by
    constructor
    · rintro ⟨x, rfl⟩
      apply linAut_ext
      intro v
      have hcomm : ∀ w, sl2Conj ((liftLinAutGauss x).toFun (sl2Conj w)) = (liftLinAutGauss x).toFun w := by
        intro w
        have hneg : ∀ u : Sl2 k, x.toFun ((sl2LieAlg k).neg u) = (sl2LieAlg k).neg (x.toFun u) := by
          intro u
          have h1 : (sl2LieAlg k).neg u = (sl2LieAlg k).smul (-1 : k) u := by
            rcases u with ⟨u1, u2, u3⟩
            apply Prod.ext; · dsimp only [sl2LieAlg]; ring
            apply Prod.ext <;> (dsimp only [sl2LieAlg]; ring)
          have h2' : (sl2LieAlg k).neg (x.toFun u) = (sl2LieAlg k).smul (-1 : k) (x.toFun u) := by
            rcases x.toFun u with ⟨u1, u2, u3⟩
            apply Prod.ext; · dsimp only [sl2LieAlg]; ring
            apply Prod.ext <;> (dsimp only [sl2LieAlg]; ring)
          erw [h1, x.map_smul, h2']
        have him : sl2Im (sl2Conj w) = (sl2LieAlg k).neg (sl2Im w) := rfl
        have hre : sl2Re (sl2Conj w) = sl2Re w := rfl
        change sl2Conj (let r := x.toFun (sl2Re (sl2Conj w)); let m := x.toFun (sl2Im (sl2Conj w));
          (⟨r.1, m.1⟩, ⟨r.2.1, m.2.1⟩, ⟨r.2.2, m.2.2⟩)) = _
        rw [hre, him, hneg]
        apply Prod.ext
        · exact gaussExt_ext rfl (neg_neg _)
        · apply Prod.ext
          · exact gaussExt_ext rfl (neg_neg _)
          · exact gaussExt_ext rfl (neg_neg _)
      have hT := (hcomm (evalT v)).symm
      apply Prod.ext
      · exact boolFun_ext rfl (congrArg Prod.fst hT)
      · apply Prod.ext
        · exact boolFun_ext rfl (congrArg (fun p => p.2.1) hT)
        · exact boolFun_ext rfl (congrArg (fun p => p.2.2) hT)
    · intro h
      have hcomm : ∀ w, sl2Conj (a.toFun (sl2Conj w)) = a.toFun w := fun w =>
        (congrArg (fun f : LinAut (sl2LieAlg (BoolFun (GaussExt k))) =>
          evalT (f.toFun (mkBF w w))) h).symm
      have hreal_to : ∀ u : Sl2 k, sl2Embed (sl2Re (a.toFun (sl2Embed u))) = a.toFun (sl2Embed u) := by
        intro u
        have hc : sl2Conj (sl2Embed u) = sl2Embed u :=
          Prod.ext (gaussExt_ext rfl neg_zero) (Prod.ext (gaussExt_ext rfl neg_zero) (gaussExt_ext rfl neg_zero))
        have hfix := hcomm (sl2Embed u)
        rw [hc] at hfix
        apply Prod.ext
        · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg Prod.fst hfix)).symm
        · apply Prod.ext
          · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg (fun p => p.2.1) hfix)).symm
          · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg (fun p => p.2.2) hfix)).symm
      have hreal_inv : ∀ u : Sl2 k, sl2Embed (sl2Re (a.invFun (sl2Embed u))) = a.invFun (sl2Embed u) := by
        intro u
        have hc : sl2Conj (sl2Embed u) = sl2Embed u :=
          Prod.ext (gaussExt_ext rfl neg_zero) (Prod.ext (gaussExt_ext rfl neg_zero) (gaussExt_ext rfl neg_zero))
        have hfix : sl2Conj (a.invFun (sl2Embed u)) = a.invFun (sl2Embed u) := by
          have h1 := hcomm (sl2Conj (a.invFun (sl2Embed u)))
          erw [sl2Conj_conj, a.right_inv, hc] at h1
          have h2'' : a.invFun (a.toFun (sl2Conj (a.invFun (sl2Embed u)))) = a.invFun (sl2Embed u) :=
            congrArg a.invFun h1.symm
          exact (a.left_inv (sl2Conj (a.invFun (sl2Embed u)))).symm.trans h2''
        apply Prod.ext
        · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg Prod.fst hfix)).symm
        · apply Prod.ext
          · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg (fun p => p.2.1) hfix)).symm
          · exact gaussExt_ext rfl (gauss_fixed_eq_embed h2 (congrArg (fun p => p.2.2) hfix)).symm
      let x : LinAut (sl2LieAlg k) :=
        { toFun := fun u => sl2Re (a.toFun (sl2Embed u))
          invFun := fun u => sl2Re (a.invFun (sl2Embed u))
          left_inv := fun u => by erw [hreal_to, a.left_inv]; rfl
          right_inv := fun u => by erw [hreal_inv, a.right_inv]; rfl
          map_add := fun u v => by
            have he : sl2Embed ((sl2LieAlg k).add u v) =
                (sl2LieAlg (GaussExt k)).add (sl2Embed u) (sl2Embed v) :=
              Prod.ext (gaussExt_ext rfl (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_add_im]; ring))
                (Prod.ext (gaussExt_ext rfl (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_add_im]; ring))
                  (gaussExt_ext rfl (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_add_im]; ring)))
            erw [he, a.map_add]; rfl
          map_smul := fun r u => by
            have he : sl2Embed ((sl2LieAlg k).smul r u) =
                (sl2LieAlg (GaussExt k)).smul ⟨r, 0⟩ (sl2Embed u) :=
              Prod.ext
                (gaussExt_ext (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_re]; ring)
                  (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_im]; ring))
                (Prod.ext
                  (gaussExt_ext (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_re]; ring)
                    (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_im]; ring))
                  (gaussExt_ext (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_re]; ring)
                    (by dsimp only [sl2Embed, sl2LieAlg]; erw [ge_mul_im]; ring)))
            erw [he, a.map_smul]
            apply Prod.ext; · dsimp only [sl2Re, sl2LieAlg]; rw [ge_mul_re]; ring
            apply Prod.ext <;> (dsimp only [sl2Re, sl2LieAlg]; rw [ge_mul_re]; ring) }
      refine ⟨x, ?_⟩
      apply linAut_ext
      intro v
      have hdec : a.toFun v = (sl2LieAlg (GaussExt k)).add (sl2Embed (sl2Re (a.toFun (sl2Embed (sl2Re v)))))
          ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (sl2Embed (sl2Re (a.toFun (sl2Embed (sl2Im v)))))) := by
        calc a.toFun v
            = a.toFun ((sl2LieAlg (GaussExt k)).add (sl2Embed (sl2Re v))
                ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (sl2Embed (sl2Im v)))) :=
              congrArg a.toFun (sl2_decomp v)
          _ = (sl2LieAlg (GaussExt k)).add (a.toFun (sl2Embed (sl2Re v)))
                (a.toFun ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (sl2Embed (sl2Im v)))) :=
              a.map_add (sl2Embed (sl2Re v)) ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (sl2Embed (sl2Im v)))
          _ = (sl2LieAlg (GaussExt k)).add (a.toFun (sl2Embed (sl2Re v)))
                ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (a.toFun (sl2Embed (sl2Im v)))) := by
              rw [a.map_smul ⟨0, 1⟩ (sl2Embed (sl2Im v))]
          _ = _ := congrArg₂ (sl2LieAlg (GaussExt k)).add (hreal_to (sl2Re v)).symm (congrArg ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩) (hreal_to (sl2Im v)).symm)
      rw [hdec]
      set r := sl2Re (a.toFun (sl2Embed (sl2Re v)))
      set m := sl2Re (a.toFun (sl2Embed (sl2Im v)))
      change (⟨r.1, m.1⟩, ⟨r.2.1, m.2.1⟩, ⟨r.2.2, m.2.2⟩) =
        (sl2LieAlg (GaussExt k)).add (sl2Embed r) ((sl2LieAlg (GaussExt k)).smul ⟨0, 1⟩ (sl2Embed m))
      apply Prod.ext
      · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_re, ge_mul_re]; ring)
          (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_im, ge_mul_im]; ring)
      · apply Prod.ext
        · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_re, ge_mul_re]; ring)
            (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_im, ge_mul_im]; ring)
        · exact gaussExt_ext (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_re, ge_mul_re]; ring)
            (by dsimp only [sl2LieAlg, sl2Embed]; rw [ge_add_im, ge_mul_im]; ring)
  d01G_d0G := fun _ => linAut_ext fun _ => rfl
  d01G_d1G := fun _ => linAut_ext fun _ => rfl
  d12G_d1G := fun a => by
    apply linAut_ext
    intro v
    have hTT : sl2Conj (sl2Conj (a.toFun (sl2Conj (sl2Conj (evalTT v))))) = a.toFun (evalTT v) := by
      erw [sl2Conj_conj, sl2Conj_conj]
    apply Prod.ext
    · exact bool2Fun_ext rfl rfl rfl (congrArg Prod.fst hTT)
    · apply Prod.ext
      · exact bool2Fun_ext rfl rfl rfl (congrArg (fun p => p.2.1) hTT)
      · exact bool2Fun_ext rfl rfl rfl (congrArg (fun p => p.2.2) hTT)
  iota_e := fun _ => linAut_ext fun _ => rfl
  iota_d0 := fun _ => linAut_ext fun _ => rfl
  iota_d1 := fun _ => linAut_ext fun _ => rfl
  iota_d01 := fun _ => linAut_ext fun _ => rfl
  iota_d12 := fun _ => linAut_ext fun _ => rfl
  iota_d02 := fun _ => linAut_ext fun _ => rfl
  d0G_comm := fun _ _ => rfl
  d1G_comm := fun φ v => by
    have hT : sl2Conj (φ.toFun (sl2Conj (sl2Conj v))) = sl2Conj (φ.toFun v) := by erw [sl2Conj_conj]
    apply Prod.ext
    · exact boolFun_ext rfl (congrArg Prod.fst hT)
    · apply Prod.ext
      · exact boolFun_ext rfl (congrArg (fun p => p.2.1) hT)
      · exact boolFun_ext rfl (congrArg (fun p => p.2.2) hT)

/-- The inner Weyl involution `Ad([[0, -1], [1, 0]]) : (h, e, f) ↦ (-h, -f, -e)` on `sl_2(R)`. -/
private def sl2WeylAut (R : Type u) [CommRing R] : LieAlgAut (sl2LieAlg R) where
  toFun v := (-v.1, -v.2.2, -v.2.1)
  invFun v := (-v.1, -v.2.2, -v.2.1)
  left_inv v := Prod.ext (neg_neg _) (Prod.ext (neg_neg _) (neg_neg _))
  right_inv v := Prod.ext (neg_neg _) (Prod.ext (neg_neg _) (neg_neg _))
  map_add _ _ := Prod.ext (by dsimp only [sl2LieAlg]; ring)
    (Prod.ext (by dsimp only [sl2LieAlg]; ring) (by dsimp only [sl2LieAlg]; ring))
  map_smul _ _ := Prod.ext (by dsimp only [sl2LieAlg]; ring)
    (Prod.ext (by dsimp only [sl2LieAlg]; ring) (by dsimp only [sl2LieAlg]; ring))
  map_bracket _ _ := Prod.ext (by dsimp only [sl2LieAlg]; ring)
    (Prod.ext (by dsimp only [sl2LieAlg]; ring) (by dsimp only [sl2LieAlg]; ring))

/-- Explicit linear trivialization `φ(h, e, f) = (2 i h, e - f, i (e + f))` over `k(i)`. -/
private def sl2QuatTrivLin (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    LinAut (sl2LieAlg (GaussExt k)) :=
  let iG : GaussExt k := ⟨0, 1⟩
  let twoIG : GaussExt k := ⟨0, 2⟩
  let halfG : GaussExt k := ⟨2⁻¹, 0⟩
  let negHalfIG : GaussExt k := ⟨0, -(2⁻¹ : k)⟩
  { toFun := fun v => (twoIG * v.1, v.2.1 - v.2.2, iG * (v.2.1 + v.2.2))
    invFun := fun w =>
      (negHalfIG * w.1, halfG * (w.2.1 - iG * w.2.2), halfG * (-w.2.1 - iG * w.2.2))
    left_inv := fun ⟨⟨h1, h2'⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩ => by
      have hinv : (2 : k)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
      have hmul : ∀ a : k, (2 : k)⁻¹ * 2 * a = a := fun a => by rw [hinv, one_mul]
      apply Prod.ext
      · apply gaussExt_ext
        · change 0 * (0 * h1 - 2 * h2') - -(2 : k)⁻¹ * (0 * h2' + 2 * h1) = h1
          calc _ = (2 : k)⁻¹ * 2 * h1 := by ring
            _ = h1 := hmul h1
        · change 0 * (0 * h2' + 2 * h1) + -(2 : k)⁻¹ * (0 * h1 - 2 * h2') = h2'
          calc _ = (2 : k)⁻¹ * 2 * h2' := by ring
            _ = h2' := hmul h2'
      · apply Prod.ext
        · apply gaussExt_ext
          · change (2 : k)⁻¹ * (e1 + -f1 + -(0 * (0 * (e1 + f1) - 1 * (e2 + f2)) - 1 * (0 * (e2 + f2) + 1 * (e1 + f1)))) - 0 * _ = e1
            calc _ = (2 : k)⁻¹ * 2 * e1 := by ring
              _ = e1 := hmul e1
          · change (2 : k)⁻¹ * (e2 + -f2 + -(0 * (0 * (e2 + f2) + 1 * (e1 + f1)) + 1 * (0 * (e1 + f1) - 1 * (e2 + f2)))) + 0 * _ = e2
            calc _ = (2 : k)⁻¹ * 2 * e2 := by ring
              _ = e2 := hmul e2
        · apply gaussExt_ext
          · change (2 : k)⁻¹ * (-(e1 + -f1) + -(0 * (0 * (e1 + f1) - 1 * (e2 + f2)) - 1 * (0 * (e2 + f2) + 1 * (e1 + f1)))) - 0 * _ = f1
            calc _ = (2 : k)⁻¹ * 2 * f1 := by ring
              _ = f1 := hmul f1
          · change (2 : k)⁻¹ * (-(e2 + -f2) + -(0 * (0 * (e2 + f2) + 1 * (e1 + f1)) + 1 * (0 * (e1 + f1) - 1 * (e2 + f2)))) + 0 * _ = f2
            calc _ = (2 : k)⁻¹ * 2 * f2 := by ring
              _ = f2 := hmul f2
    right_inv := fun ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩ => by
      have hinv : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
      have hmul : ∀ a : k, (2 : k) * (2 : k)⁻¹ * a = a := fun a => by rw [hinv, one_mul]
      apply Prod.ext
      · apply gaussExt_ext
        · change 0 * (0 * x1 - -(2 : k)⁻¹ * x2) - 2 * (0 * x2 + -(2 : k)⁻¹ * x1) = x1
          calc _ = (2 : k) * (2 : k)⁻¹ * x1 := by ring
            _ = x1 := hmul x1
        · change 0 * (0 * x2 + -(2 : k)⁻¹ * x1) + 2 * (0 * x1 - -(2 : k)⁻¹ * x2) = x2
          calc _ = (2 : k) * (2 : k)⁻¹ * x2 := by ring
            _ = x2 := hmul x2
      · apply Prod.ext
        · apply gaussExt_ext
          · change ((2 : k)⁻¹ * (y1 + -(0 * z1 - 1 * z2)) - 0 * _) + -((2 : k)⁻¹ * (-y1 + -(0 * z1 - 1 * z2)) - 0 * _) = y1
            calc _ = (2 : k) * (2 : k)⁻¹ * y1 := by ring
              _ = y1 := hmul y1
          · change ((2 : k)⁻¹ * (y2 + -(0 * z2 + 1 * z1)) + 0 * _) + -((2 : k)⁻¹ * (-y2 + -(0 * z2 + 1 * z1)) + 0 * _) = y2
            calc _ = (2 : k) * (2 : k)⁻¹ * y2 := by ring
              _ = y2 := hmul y2
        · apply gaussExt_ext
          · change 0 * _ - 1 * (((2 : k)⁻¹ * (y2 + -(0 * z2 + 1 * z1)) + 0 * _) + ((2 : k)⁻¹ * (-y2 + -(0 * z2 + 1 * z1)) + 0 * _)) = z1
            calc _ = (2 : k) * (2 : k)⁻¹ * z1 := by ring
              _ = z1 := hmul z1
          · change 0 * _ + 1 * (((2 : k)⁻¹ * (y1 + -(0 * z1 - 1 * z2)) - 0 * _) + ((2 : k)⁻¹ * (-y1 + -(0 * z1 - 1 * z2)) - 0 * _)) = z2
            calc _ = (2 : k) * (2 : k)⁻¹ * z2 := by ring
              _ = z2 := hmul z2
    map_add := fun _ _ => Prod.ext (by dsimp only [sl2LieAlg]; ring)
      (Prod.ext (by dsimp only [sl2LieAlg]; ring) (by dsimp only [sl2LieAlg]; ring))
    map_smul := fun _ _ => Prod.ext (by dsimp only [sl2LieAlg]; ring)
      (Prod.ext (by dsimp only [sl2LieAlg]; ring) (by dsimp only [sl2LieAlg]; ring)) }

private lemma proof_part5 (k : Type u) [Field k] (h2 : (2 : k) ≠ 0)
    (hReal : ∀ a b c : k, a * a + b * b + c * c = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    Nonempty (Sl2GaloisWitness k) := by
  let L := sl2GaloisCosimp k h2
  let c : L.autLie.T1 := packBFLie 1 (sl2WeylAut (GaussExt k))
  have hc_coc : IsCocycle L.autLie c := by
    apply lieAlgAut_ext
    intro v
    have hconj_weyl : ∀ w : Sl2 (GaussExt k),
        sl2Conj ((sl2WeylAut (GaussExt k)).toFun (sl2Conj w)) =
        (sl2WeylAut (GaussExt k)).toFun w := fun ⟨⟨h1, h2'⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩ =>
      Prod.ext (gaussExt_ext rfl (by dsimp only [sl2WeylAut, sl2Conj, gaussConj]; rw [ge_neg_im, ge_neg_im]; ring))
        (Prod.ext (gaussExt_ext rfl (by dsimp only [sl2WeylAut, sl2Conj, gaussConj]; rw [ge_neg_im, ge_neg_im]; ring))
          (gaussExt_ext rfl (by dsimp only [sl2WeylAut, sl2Conj, gaussConj]; rw [ge_neg_im, ge_neg_im]; ring)))
    have hTF : (sl2WeylAut (GaussExt k)).toFun (sl2Conj (sl2Conj (evalTF v))) =
        (sl2WeylAut (GaussExt k)).toFun (evalTF v) := by
      erw [sl2Conj_conj]
    have hTT : (sl2WeylAut (GaussExt k)).toFun
        (sl2Conj ((sl2WeylAut (GaussExt k)).toFun (sl2Conj (evalTT v)))) = evalTT v := by
      rw [hconj_weyl (evalTT v)]
      exact (sl2WeylAut (GaussExt k)).left_inv (evalTT v)
    apply Prod.ext
    · exact bool2Fun_ext rfl rfl (congrArg Prod.fst hTF) (congrArg Prod.fst hTT)
    · apply Prod.ext
      · exact bool2Fun_ext rfl rfl (congrArg (fun p => p.2.1) hTF) (congrArg (fun p => p.2.1) hTT)
      · exact bool2Fun_ext rfl rfl (congrArg (fun p => p.2.2) hTF) (congrArg (fun p => p.2.2) hTT)
  have hc_vec : IsTrivialH1 L.gl (L.iota.f1.toFun c) := by
    let φ := sl2QuatTrivLin k h2
    refine ⟨φ, ?_⟩
    have hkey : ∀ w : Sl2 (GaussExt k),
        φ.toFun ((sl2WeylAut (GaussExt k)).toFun w) = sl2Conj (φ.toFun (sl2Conj w)) := by
      rintro ⟨⟨h1, h2'⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
      apply Prod.ext
      · exact gaussExt_ext (by dsimp only [φ, sl2QuatTrivLin, sl2WeylAut, sl2Conj, gaussConj]; simp only [ge_mul_re, ge_neg_re, ge_neg_im]; ring)
          (by dsimp only [φ, sl2QuatTrivLin, sl2WeylAut, sl2Conj, gaussConj]; simp only [ge_mul_im, ge_neg_re, ge_neg_im]; ring)
      · apply Prod.ext
        · exact gaussExt_ext (by dsimp only [φ, sl2QuatTrivLin, sl2WeylAut, sl2Conj, gaussConj]; simp only [ge_sub_re, ge_neg_re]; ring)
            (by dsimp only [φ, sl2QuatTrivLin, sl2WeylAut, sl2Conj, gaussConj]; simp only [ge_sub_im, ge_neg_im]; ring)
        · exact gaussExt_ext (by dsimp only [φ, sl2QuatTrivLin, sl2WeylAut, sl2Conj, gaussConj]; simp only [ge_mul_re, ge_add_re, ge_add_im, ge_neg_re, ge_neg_im]; ring)
            (by dsimp only [φ, sl2QuatTrivLin, sl2WeylAut, sl2Conj, gaussConj]; simp only [ge_mul_im, ge_add_re, ge_add_im, ge_neg_re, ge_neg_im]; ring)
    have hkey2 : ∀ w : Sl2 (GaussExt k),
        (sl2WeylAut (GaussExt k)).toFun w = φ.invFun (sl2Conj (φ.toFun (sl2Conj w))) := fun w => by
      erw [← hkey w, φ.left_inv]
    apply linAut_ext
    intro v
    have hF := (φ.left_inv (evalF v)).symm
    have hT := hkey2 (evalT v)
    apply Prod.ext
    · exact boolFun_ext (congrArg Prod.fst hF) (congrArg Prod.fst hT)
    · apply Prod.ext
      · exact boolFun_ext (congrArg (fun p => p.2.1) hF) (congrArg (fun p => p.2.1) hT)
      · exact boolFun_ext (congrArg (fun p => p.2.2) hF) (congrArg (fun p => p.2.2) hT)
  have hc_noniso :
      ¬ Nonempty (LieAlgEquiv L.gS (adjointGlobalLieAlg L L.autLie (idCosimpGrpHom L.autLie) c)) := by
    rintro ⟨F⟩
    have h_rel : (sl2LieAlg k).bracket (1, 0, 0) (0, 1, 0) =
        (sl2LieAlg k).smul (2 : k) (0, 1, 0) := by
      apply Prod.ext; · dsimp only [sl2LieAlg]; ring
      apply Prod.ext <;> (dsimp only [sl2LieAlg]; ring)
    let u := F.toFun (1, 0, 0)
    let v := F.toFun (0, 1, 0)
    have huv : (adjointGlobalLieAlg L L.autLie (idCosimpGrpHom L.autLie) c).bracket u v =
        (adjointGlobalLieAlg L L.autLie (idCosimpGrpHom L.autLie) c).smul (2 : k) v := by
      dsimp only [u, v]
      erw [← F.map_bracket, ← F.map_smul]
      exact congrArg F.toFun h_rel
    have hcoords : ∀ w : AdjointGlobalCarrier L L.autLie (idCosimpGrpHom L.autLie) c,
        w.1.1.re = 0 ∧ w.1.2.2.re = -w.1.2.1.re ∧ w.1.2.2.im = w.1.2.1.im := by
      intro w
      have hw := congrArg evalT w.2
      have h1 : w.1.1.re = -w.1.1.re := congrArg (fun p : Sl2 (GaussExt k) => p.1.re) hw
      have h2' : w.1.2.2.re = -w.1.2.1.re := congrArg (fun p : Sl2 (GaussExt k) => p.2.2.re) hw
      have h3 : w.1.2.2.im = w.1.2.1.im := by
        have h3' := congrArg (fun p : Sl2 (GaussExt k) => p.2.2.im) hw
        change w.1.2.2.im = -(-w.1.2.1.im) at h3'
        rw [neg_neg] at h3'
        exact h3'
      exact ⟨neg_eq_self_zero h2 h1.symm, h2', h3⟩
    rcases hcoords u with ⟨hu1, hu2, hu3⟩
    rcases hcoords v with ⟨hv1, hv2, hv3⟩
    let x' := u.1.1.im
    let y' := u.1.2.1.re
    let z' := u.1.2.1.im
    let x := v.1.1.im
    let y := v.1.2.1.re
    let z := v.1.2.1.im
    have hval : (sl2LieAlg (GaussExt k)).bracket u.1 v.1 =
        (sl2LieAlg (GaussExt k)).smul ⟨2, 0⟩ v.1 := congrArg Subtype.val huv
    have hx_eq : 2 * x = 2 * (y' * z - z' * y) := by
      have h := congrArg (fun p : Sl2 (GaussExt k) => p.1.im) hval
      change (u.1.2.1.re * v.1.2.2.im + u.1.2.1.im * v.1.2.2.re) +
        -(u.1.2.2.re * v.1.2.1.im + u.1.2.2.im * v.1.2.1.re) = 2 * v.1.1.im + 0 * v.1.1.re at h
      rw [hu2, hu3, hv2, hv3] at h
      calc 2 * x = 2 * v.1.1.im + 0 * v.1.1.re := by dsimp only [x]; ring
        _ = (u.1.2.1.re * v.1.2.1.im + u.1.2.1.im * -v.1.2.1.re) +
            -(-u.1.2.1.re * v.1.2.1.im + u.1.2.1.im * v.1.2.1.re) := h.symm
        _ = 2 * (y' * z - z' * y) := by dsimp only [y', z', y, z]; ring
    have hy_eq : 2 * y = 2 * (z' * x - x' * z) := by
      have h := congrArg (fun p : Sl2 (GaussExt k) => p.2.1.re) hval
      change ((u.1.1.re * v.1.2.1.re - u.1.1.im * v.1.2.1.im) + -(u.1.2.1.re * v.1.1.re - u.1.2.1.im * v.1.1.im)) +
        ((u.1.1.re * v.1.2.1.re - u.1.1.im * v.1.2.1.im) + -(u.1.2.1.re * v.1.1.re - u.1.2.1.im * v.1.1.im)) =
        2 * v.1.2.1.re - 0 * v.1.2.1.im at h
      rw [hu1, hv1] at h
      calc 2 * y = 2 * v.1.2.1.re - 0 * v.1.2.1.im := by dsimp only [y]; ring
        _ = ((0 * v.1.2.1.re - u.1.1.im * v.1.2.1.im) + -(u.1.2.1.re * 0 - u.1.2.1.im * v.1.1.im)) +
            ((0 * v.1.2.1.re - u.1.1.im * v.1.2.1.im) + -(u.1.2.1.re * 0 - u.1.2.1.im * v.1.1.im)) := h.symm
        _ = 2 * (z' * x - x' * z) := by dsimp only [x', z', x, z]; ring
    have hz_eq : 2 * z = 2 * (x' * y - y' * x) := by
      have h := congrArg (fun p : Sl2 (GaussExt k) => p.2.1.im) hval
      change ((u.1.1.re * v.1.2.1.im + u.1.1.im * v.1.2.1.re) + -(u.1.2.1.re * v.1.1.im + u.1.2.1.im * v.1.1.re)) +
        ((u.1.1.re * v.1.2.1.im + u.1.1.im * v.1.2.1.re) + -(u.1.2.1.re * v.1.1.im + u.1.2.1.im * v.1.1.re)) =
        2 * v.1.2.1.im + 0 * v.1.2.1.re at h
      rw [hu1, hv1] at h
      calc 2 * z = 2 * v.1.2.1.im + 0 * v.1.2.1.re := by dsimp only [z]; ring
        _ = ((0 * v.1.2.1.im + u.1.1.im * v.1.2.1.re) + -(u.1.2.1.re * v.1.1.im + u.1.2.1.im * 0)) +
            ((0 * v.1.2.1.im + u.1.1.im * v.1.2.1.re) + -(u.1.2.1.re * v.1.1.im + u.1.2.1.im * 0)) := h.symm
        _ = 2 * (x' * y - y' * x) := by dsimp only [x', y', x, y]; ring
    have hsum : (2 : k) * (x * x + y * y + z * z) = 0 := by
      calc (2 : k) * (x * x + y * y + z * z)
          = x * (2 * x) + y * (2 * y) + z * (2 * z) := by ring
        _ = x * (2 * (y' * z - z' * y)) + y * (2 * (z' * x - x' * z)) + z * (2 * (x' * y - y' * x)) := by
            rw [hx_eq, hy_eq, hz_eq]
        _ = 0 := by ring
    have hsq : x * x + y * y + z * z = 0 := by
      calc x * x + y * y + z * z = (2 : k)⁻¹ * ((2 : k) * (x * x + y * y + z * z)) := by
            rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
        _ = (2 : k)⁻¹ * 0 := by rw [hsum]
        _ = 0 := mul_zero _
    rcases hReal x y z hsq with ⟨hx0, hy0, hz0⟩
    have hv_zero : v = (adjointGlobalLieAlg L L.autLie (idCosimpGrpHom L.autLie) c).zero := by
      apply Subtype.ext
      apply Prod.ext
      · exact gaussExt_ext hv1 hx0
      · apply Prod.ext
        · exact gaussExt_ext hy0 hz0
        · exact gaussExt_ext (by change v.1.2.2.re = 0; rw [hv2]; change -y = 0; rw [hy0, neg_zero])
            (by change v.1.2.2.im = 0; rw [hv3]; exact hz0)
    have hFzero : F.toFun (0, 0, 0) =
        (adjointGlobalLieAlg L L.autLie (idCosimpGrpHom L.autLie) c).zero := by
      let A := adjointGlobalLieAlg L L.autLie (idCosimpGrpHom L.autLie) c
      have hadd := F.map_add L.gS.zero L.gS.zero
      rw [L.gS.zero_add] at hadd
      have h1 := congrArg (A.add (A.neg (F.toFun L.gS.zero))) hadd
      rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
      exact h1.symm
    have heq : (0, 1, 0) = ((0, 0, 0) : Sl2 k) := by
      have h1 : F.toFun ((0, 1, 0) : L.gS.Carrier) = F.toFun ((0, 0, 0) : L.gS.Carrier) :=
        hv_zero.trans hFzero.symm
      exact (F.left_inv ((0, 1, 0) : L.gS.Carrier)).symm.trans
        ((congrArg F.invFun h1).trans (F.left_inv ((0, 0, 0) : L.gS.Carrier)))
    have h10 : (1 : k) = 0 := congrArg (fun p : Sl2 k => p.2.1) heq
    exact one_ne_zero h10
  have hc_nontriv : ¬ IsTrivialH1 L.autLie c := fun htriv =>
    hc_noniso ((proof_part1 k L L.autLie (idCosimpGrpHom L.autLie) c).1 htriv)
  exact ⟨{
    L := L
    gS_eq := rfl
    c := c
    c_cocycle := hc_coc
    c_trivial_vec := hc_vec
    c_nontrivial_lie := hc_nontriv
    c_noniso_global := hc_noniso
  }⟩

end OMA.P_mo_373853

theorem OMA.solution : type_of% @OMA.S_mo_373853.main :=
  ⟨OMA.P_mo_373853.proof_part1,
   OMA.P_mo_373853.proof_part2,
   OMA.P_mo_373853.proof_part3,
   OMA.P_mo_373853.proof_part4,
   OMA.P_mo_373853.proof_part5⟩
