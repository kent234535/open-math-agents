import OMAStatements.S_mo_275514

namespace OMA.P_mo_275514

open OMA.S_mo_275514

/-! ### Section 1: Group, CentralExt, and Bool-xor utilities -/

private theorem mul_inv_cancel (G : Grp) (a : G.Carrier) : G.mul a (G.inv a) = G.one := by
  let e := G.mul a (G.inv a)
  have hidem : G.mul e e = e := by
    change G.mul (G.mul a (G.inv a)) (G.mul a (G.inv a)) = G.mul a (G.inv a)
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a (G.inv a), G.inv_mul_cancel, G.one_mul]
  have h : G.mul (G.inv e) (G.mul e e) = G.mul (G.inv e) e := congrArg (G.mul (G.inv e)) hidem
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at h
  exact h

private theorem mul_one (G : Grp) (a : G.Carrier) : G.mul a G.one = a := by
  rw [← G.inv_mul_cancel a, ← G.mul_assoc, mul_inv_cancel, G.one_mul]

private theorem mul_left_cancel (G : Grp) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at h1
  exact h1

private theorem mul_right_cancel (G : Grp) {a b c : G.Carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, mul_inv_cancel, mul_one, mul_one] at h1
  exact h1

private theorem hom_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  have h : H.mul (f.toFun G.one) (f.toFun G.one) = H.mul (f.toFun G.one) H.one := by
    rw [← f.map_mul, G.one_mul, mul_one]
  exact mul_left_cancel H h

private theorem hom_inv {G H : Grp} (f : GrpHom G H) (a : G.Carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  have h : H.mul (f.toFun (G.inv a)) (f.toFun a) = H.mul (H.inv (f.toFun a)) (f.toFun a) := by
    rw [← f.map_mul, G.inv_mul_cancel, hom_one, H.inv_mul_cancel]
  exact mul_right_cancel H h

private theorem iota_mul {H E : Grp} (ext : CentralExt H E) (a b : Bool) :
    E.mul (ext.iota.toFun a) (ext.iota.toFun b) = ext.iota.toFun (xor a b) :=
  (ext.iota.map_mul a b).symm

private theorem iota_central {H E : Grp} (ext : CentralExt H E) (z : Bool) (e : E.Carrier) :
    E.mul e (ext.iota.toFun z) = E.mul (ext.iota.toFun z) e :=
  (ext.central z e).symm

private theorem diff_in_ker {H E : Grp} (ext : CentralExt H E) {e1 e2 : E.Carrier}
    (h : ext.pi.toFun e1 = ext.pi.toFun e2) :
    ∃ z : Bool, e2 = E.mul (ext.iota.toFun z) e1 := by
  have hker : ext.pi.toFun (E.mul e2 (E.inv e1)) = H.one := by
    rw [ext.pi.map_mul, hom_inv, h, mul_inv_cancel]
  rcases (ext.exact (E.mul e2 (E.inv e1))).mp hker with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [hz, E.mul_assoc, E.inv_mul_cancel, mul_one]

private theorem xor_solve_mid (a b c : Bool) (h : false = xor a (xor b c)) :
    b = xor a c := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact Bool.noConfusion h

private theorem xor_cocycle_rearrange (a b c d : Bool) (h : xor a b = xor c d) :
    xor (xor c b) (xor d a) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact Bool.noConfusion h

private theorem xor_coboundary_rearrange (c c' b1 b2 b3 : Bool)
    (h : xor c' b3 = xor (xor b1 b2) c) :
    xor c c' = xor (xor b2 b3) b1 := by
  cases c <;> cases c' <;> cases b1 <;> cases b2 <;> cases b3 <;> first | rfl | exact Bool.noConfusion h

private theorem xor_cancel_lift (b1 b2 b3 : Bool) :
    xor (xor b1 b2) (xor (xor b2 b3) b1) = b3 := by
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

private theorem xor_triangle_contradiction (a b c : Bool)
    (h1 : false = xor a b) (h2 : false = xor b c) (h3 : true = xor a c) : False := by
  cases a <;> cases b <;> cases c <;>
    first | exact Bool.noConfusion h1 | exact Bool.noConfusion h2 | exact Bool.noConfusion h3

private theorem xor_sym_contradiction (a b c : Bool)
    (h1 : false = xor (xor b c) a) (h2 : true = xor (xor a c) b) : False := by
  cases a <;> cases b <;> cases c <;>
    first | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

/-! ### Section 2: Part 1 - Stage 1 (`BO(n) <- BSO(n)` and `w_1` in `H^1`) -/

private theorem part1_stage1 (G : Grp) (det : GrpHom G Z2Grp)
    (hsurj : ∃ r : G.Carrier, det.toFun r = true) (U : Cover) (g : CechCocycle U G) :
    IsCech1Cocycle U (fun i j hij => det.toFun (g.val i j hij)) ∧
    ((∃ g' : CechCocycle U G, GaugeEquiv U G g g' ∧
        ∀ i j hij, det.toFun (g'.val i j hij) = false) ↔
      IsCech1Coboundary U (fun i j hij => det.toFun (g.val i j hij))) := by
  constructor
  · intro i j k h
    have hc := congrArg det.toFun (g.cocycle i j k h)
    rw [det.map_mul] at hc
    exact hc
  · constructor
    · rintro ⟨g', ⟨h, hh⟩, hdet⟩
      refine ⟨fun i => det.toFun (h i), fun i j hij => ?_⟩
      have hd := congrArg det.toFun (hh i j hij)
      rw [hdet i j hij, det.map_mul, det.map_mul, hom_inv] at hd
      exact xor_solve_mid (det.toFun (h i)) (det.toFun (g.val i j hij)) (det.toFun (h j)) hd
    · rintro ⟨lam, hlam⟩
      rcases hsurj with ⟨r, hr⟩
      let h : U.Idx → G.Carrier := fun i => if lam i then r else G.one
      have hdet_h : ∀ i, det.toFun (h i) = lam i := by
        intro i
        dsimp [h]
        cases lam i
        · exact hom_one det
        · exact hr
      let g' : CechCocycle U G :=
        { val := fun i j hij => G.mul (h i) (G.mul (g.val i j hij) (G.inv (h j)))
          cocycle := fun i j k h3 => by
            have hc := g.cocycle i j k h3
            rw [G.mul_assoc (h i), G.mul_assoc (g.val i j _),
                ← G.mul_assoc (G.inv (h j)) (h j), G.inv_mul_cancel, G.one_mul,
                ← G.mul_assoc (g.val i j _), hc] }
      refine ⟨g', ⟨h, fun i j hij => rfl⟩, fun i j hij => ?_⟩
      change det.toFun (G.mul (h i) (G.mul (g.val i j hij) (G.inv (h j)))) = false
      rw [det.map_mul, det.map_mul, hom_inv]
      change xor (det.toFun (h i)) (xor (det.toFun (g.val i j hij)) (det.toFun (h j))) = false
      have hlamij : det.toFun (g.val i j hij) = xor (lam i) (lam j) := hlam i j hij
      rw [hdet_h i, hdet_h j, hlamij]
      cases lam i <;> cases lam j <;> rfl

private theorem part1_mobius :
    ¬ IsCech1Coboundary s1Cover (fun i j hij => mobiusCocycle.val i j hij) := by
  rintro ⟨lam, hlam⟩
  exact xor_triangle_contradiction
    (lam ⟨0, by decide⟩) (lam ⟨1, by decide⟩) (lam ⟨2, by decide⟩)
    (hlam ⟨0, by decide⟩ ⟨1, by decide⟩ trivial)
    (hlam ⟨1, by decide⟩ ⟨2, by decide⟩ trivial)
    (hlam ⟨0, by decide⟩ ⟨2, by decide⟩ trivial)

/-! ### Section 3: Part 2 - Stage 2 (`BSO(n) <- BSpin(n)` and Čech `H^2` obstruction) -/

private theorem cech_obs_is_cocycle {H E : Grp} (ext : CentralExt H E) (U : Cover)
    (g : CechCocycle U H) (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U)
    (hobs : IsLiftObstruction ext U g gtilde c) : IsCech2Cocycle U c := by
  intro i j k l h4
  have hsub := U.ov4_sub i j k l h4
  have h_ijk := hobs.2 i j k hsub.2.2.2
  have h_ikl := hobs.2 i k l hsub.2.1
  have h_jkl := hobs.2 j k l hsub.1
  have h_ijl := hobs.2 i j l hsub.2.2.1
  have hij := (U.ov3_sub i j k hsub.2.2.2).1
  have hjk := (U.ov3_sub i j k hsub.2.2.2).2.1
  have hkl := (U.ov3_sub i k l hsub.2.1).2.1
  have hil := (U.ov3_sub i k l hsub.2.1).2.2
  have hw1 : E.mul (E.mul (gtilde i j hij) (gtilde j k hjk)) (gtilde k l hkl) =
      E.mul (ext.iota.toFun (xor (c i j k hsub.2.2.2) (c i k l hsub.2.1))) (gtilde i l hil) := by
    rw [h_ijk, E.mul_assoc, h_ikl, ← E.mul_assoc, iota_mul ext]
  have hw2 : E.mul (gtilde i j hij) (E.mul (gtilde j k hjk) (gtilde k l hkl)) =
      E.mul (ext.iota.toFun (xor (c j k l hsub.1) (c i j l hsub.2.2.1))) (gtilde i l hil) := by
    rw [h_jkl, ← E.mul_assoc, iota_central ext, E.mul_assoc, h_ijl, ← E.mul_assoc, iota_mul ext]
  have heq : E.mul (ext.iota.toFun (xor (c i j k hsub.2.2.2) (c i k l hsub.2.1))) (gtilde i l hil) =
      E.mul (ext.iota.toFun (xor (c j k l hsub.1) (c i j l hsub.2.2.1))) (gtilde i l hil) := by
    rw [← hw1, ← hw2, E.mul_assoc]
  have hz := ext.iota_inj _ _ (mul_right_cancel E heq)
  exact xor_cocycle_rearrange _ _ _ _ hz

private theorem cech_obs_lift_change {H E : Grp} (ext : CentralExt H E) (U : Cover)
    (g : CechCocycle U H) (gtilde gtilde' : ∀ i j, U.ov2 i j → E.Carrier)
    (c c' : Cech2Cochain U)
    (hobs : IsLiftObstruction ext U g gtilde c)
    (hobs' : IsLiftObstruction ext U g gtilde' c') :
    Cech2Cohomologous U c c' := by
  have hdiff : ∀ i j (hij : U.ov2 i j),
      ∃ z : Bool, gtilde' i j hij = E.mul (ext.iota.toFun z) (gtilde i j hij) :=
    fun i j hij => diff_in_ker ext ((hobs.1 i j hij).trans (hobs'.1 i j hij).symm)
  let β : Cech1Cochain U := fun i j hij => Classical.choose (hdiff i j hij)
  have hβ : ∀ i j (hij : U.ov2 i j),
      gtilde' i j hij = E.mul (ext.iota.toFun (β i j hij)) (gtilde i j hij) :=
    fun i j hij => Classical.choose_spec (hdiff i j hij)
  refine ⟨β, fun i j k h3 => ?_⟩
  have hij := (U.ov3_sub i j k h3).1
  have hjk := (U.ov3_sub i j k h3).2.1
  have hik := (U.ov3_sub i j k h3).2.2
  have h1 := hobs'.2 i j k h3
  have h2 := hobs.2 i j k h3
  have lhs_eq : E.mul (gtilde' i j hij) (gtilde' j k hjk) =
      E.mul (ext.iota.toFun (xor (xor (β i j hij) (β j k hjk)) (c i j k h3))) (gtilde i k hik) := by
    rw [hβ i j hij, hβ j k hjk, E.mul_assoc (ext.iota.toFun (β i j hij)),
        ← E.mul_assoc (gtilde i j hij), iota_central ext,
        E.mul_assoc (ext.iota.toFun (β j k hjk)), h2,
        ← E.mul_assoc (ext.iota.toFun (β j k hjk)),
        ← E.mul_assoc (ext.iota.toFun (β i j hij)),
        ← E.mul_assoc (ext.iota.toFun (β i j hij)),
        iota_mul ext, iota_mul ext]
  have rhs_eq : E.mul (ext.iota.toFun (c' i j k h3)) (gtilde' i k hik) =
      E.mul (ext.iota.toFun (xor (c' i j k h3) (β i k hik))) (gtilde i k hik) := by
    rw [hβ i k hik, ← E.mul_assoc, iota_mul ext]
  have heq : E.mul (ext.iota.toFun (xor (c' i j k h3) (β i k hik))) (gtilde i k hik) =
      E.mul (ext.iota.toFun (xor (xor (β i j hij) (β j k hjk)) (c i j k h3))) (gtilde i k hik) := by
    rw [← rhs_eq, ← h1, lhs_eq]
  have hz := ext.iota_inj _ _ (mul_right_cancel E heq)
  exact xor_coboundary_rearrange _ _ _ _ _ hz

private theorem cech_obs_gauge_invariance {H E : Grp} (ext : CentralExt H E) (U : Cover)
    (g g' : CechCocycle U H) (gtilde gtilde' : ∀ i j, U.ov2 i j → E.Carrier)
    (c c' : Cech2Cochain U) (hgauge : GaugeEquiv U H g g')
    (hobs : IsLiftObstruction ext U g gtilde c)
    (hobs' : IsLiftObstruction ext U g' gtilde' c') :
    Cech2Cohomologous U c c' := by
  rcases hgauge with ⟨h, hh⟩
  let htilde : U.Idx → E.Carrier := fun i => Classical.choose (ext.pi_surj (h i))
  have hhtilde : ∀ i, ext.pi.toFun (htilde i) = h i :=
    fun i => Classical.choose_spec (ext.pi_surj (h i))
  let gtilde'' : ∀ i j, U.ov2 i j → E.Carrier :=
    fun i j hij => E.mul (htilde i) (E.mul (gtilde i j hij) (E.inv (htilde j)))
  have hobs'' : IsLiftObstruction ext U g' gtilde'' c := by
    constructor
    · intro i j hij
      dsimp [gtilde'']
      rw [ext.pi.map_mul, ext.pi.map_mul, hom_inv, hhtilde i, hhtilde j, hobs.1 i j hij, hh i j hij]
    · intro i j k h3
      dsimp [gtilde'']
      rw [E.mul_assoc (htilde i), E.mul_assoc (gtilde i j _),
          ← E.mul_assoc (E.inv (htilde j)) (htilde j), E.inv_mul_cancel, E.one_mul,
          ← E.mul_assoc (gtilde i j _), hobs.2 i j k h3,
          E.mul_assoc (ext.iota.toFun (c i j k h3)), ← E.mul_assoc (htilde i),
          iota_central ext, E.mul_assoc (ext.iota.toFun (c i j k h3))]
  exact cech_obs_lift_change ext U g' gtilde'' gtilde' c c' hobs'' hobs'

private theorem cech_obs_lifting_iff {H E : Grp} (ext : CentralExt H E) (U : Cover)
    (g : CechCocycle U H) (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U)
    (hobs : IsLiftObstruction ext U g gtilde c) :
    (∃ ghat : CechCocycle U E, ∀ i j hij, ext.pi.toFun (ghat.val i j hij) = g.val i j hij) ↔
      IsCech2Coboundary U c := by
  constructor
  · rintro ⟨ghat, hghat⟩
    have hobs0 : IsLiftObstruction ext U g ghat.val (fun _ _ _ _ => false) := by
      refine ⟨hghat, fun i j k h3 => ?_⟩
      have h1 : ext.iota.toFun false = E.one := hom_one ext.iota
      rw [h1, E.one_mul]
      exact ghat.cocycle i j k h3
    rcases cech_obs_lift_change ext U g gtilde ghat.val c (fun _ _ _ _ => false) hobs hobs0 with ⟨β, hβ⟩
    refine ⟨β, fun i j k h3 => ?_⟩
    have h : xor (c i j k h3) false = cechDelta1 U β i j k h3 := hβ i j k h3
    have hxf : xor (c i j k h3) false = c i j k h3 := by cases c i j k h3 <;> rfl
    rw [hxf] at h
    exact h
  · rintro ⟨β, hβ⟩
    let ghat : CechCocycle U E :=
      { val := fun i j hij => E.mul (ext.iota.toFun (β i j hij)) (gtilde i j hij)
        cocycle := fun i j k h3 => by
          rw [E.mul_assoc (ext.iota.toFun (β i j _)),
              ← E.mul_assoc (gtilde i j _), iota_central ext,
              E.mul_assoc (ext.iota.toFun (β j k _)), hobs.2 i j k h3,
              ← E.mul_assoc (ext.iota.toFun (β j k _)),
              ← E.mul_assoc (ext.iota.toFun (β i j _)),
              ← E.mul_assoc (ext.iota.toFun (β i j _)),
              iota_mul ext, iota_mul ext]
          rw [hβ i j k h3]
          dsimp [cechDelta1]
          rw [xor_cancel_lift] }
    refine ⟨ghat, fun i j hij => ?_⟩
    change ext.pi.toFun (E.mul (ext.iota.toFun (β i j hij)) (gtilde i j hij)) = g.val i j hij
    have hpi_iota : ext.pi.toFun (ext.iota.toFun (β i j hij)) = H.one :=
      (ext.exact (ext.iota.toFun (β i j hij))).mpr ⟨β i j hij, rfl⟩
    rw [ext.pi.map_mul, hpi_iota, H.one_mul, hobs.1 i j hij]

private theorem part2_stage2 (H E : Grp) (ext : CentralExt H E) (U : Cover)
    (g : CechCocycle U H) (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U)
    (hobs : IsLiftObstruction ext U g gtilde c) :
    IsCech2Cocycle U c ∧
    (∀ gtilde' c', IsLiftObstruction ext U g gtilde' c' → Cech2Cohomologous U c c') ∧
    (∀ g' gtilde' c', GaugeEquiv U H g g' → IsLiftObstruction ext U g' gtilde' c' →
      Cech2Cohomologous U c c') ∧
    ((∃ ghat : CechCocycle U E, ∀ i j hij, ext.pi.toFun (ghat.val i j hij) = g.val i j hij) ↔
      IsCech2Coboundary U c) ∧
    (∀ (V : Cover) (φ : CoverMap V U),
      IsLiftObstruction ext V (pullbackCocycle φ g)
        (fun i j hij => gtilde (φ.map i) (φ.map j) (φ.map_ov2 i j hij))
        (fun i j k h => c (φ.map i) (φ.map j) (φ.map k) (φ.map_ov3 i j k h))) :=
  ⟨cech_obs_is_cocycle ext U g gtilde c hobs,
   fun gtilde' c' hobs' => cech_obs_lift_change ext U g gtilde gtilde' c c' hobs hobs',
   fun g' gtilde' c' hgauge hobs' => cech_obs_gauge_invariance ext U g g' gtilde gtilde' c c' hgauge hobs hobs',
   cech_obs_lifting_iff ext U g gtilde c hobs,
   fun _ φ => ⟨fun i j hij => hobs.1 (φ.map i) (φ.map j) (φ.map_ov2 i j hij),
               fun i j k h3 => hobs.2 (φ.map i) (φ.map j) (φ.map k) (φ.map_ov3 i j k h3)⟩⟩

/-! ### Section 4: Part 3 - Universal Schreier class in `H^2_grp(H; Z_2)` -/

private theorem schreier_is_cocycle {H E : Grp} (ext : CentralExt H E)
    (s : H.Carrier → E.Carrier) (ω : H.Carrier → H.Carrier → Bool)
    (hs : IsSchreierCocycle ext s ω) : IsGrp2Cocycle H ω := by
  intro x y z
  have hw1 : E.mul (E.mul (s x) (s y)) (s z) =
      E.mul (ext.iota.toFun (xor (ω x y) (ω (H.mul x y) z))) (s (H.mul (H.mul x y) z)) := by
    rw [hs.2 x y, E.mul_assoc, hs.2 (H.mul x y) z, ← E.mul_assoc, iota_mul ext]
  have hw2 : E.mul (s x) (E.mul (s y) (s z)) =
      E.mul (ext.iota.toFun (xor (ω y z) (ω x (H.mul y z)))) (s (H.mul (H.mul x y) z)) := by
    rw [hs.2 y z, ← E.mul_assoc, iota_central ext, E.mul_assoc, hs.2 x (H.mul y z),
        ← E.mul_assoc, iota_mul ext, H.mul_assoc]
  have heq : E.mul (ext.iota.toFun (xor (ω x y) (ω (H.mul x y) z))) (s (H.mul (H.mul x y) z)) =
      E.mul (ext.iota.toFun (xor (ω y z) (ω x (H.mul y z)))) (s (H.mul (H.mul x y) z)) := by
    rw [← hw1, ← hw2, E.mul_assoc]
  have hz := ext.iota_inj _ _ (mul_right_cancel E heq)
  exact xor_cocycle_rearrange _ _ _ _ hz

private theorem schreier_section_change {H E : Grp} (ext : CentralExt H E)
    (s s' : H.Carrier → E.Carrier) (ω ω' : H.Carrier → H.Carrier → Bool)
    (hs : IsSchreierCocycle ext s ω) (hs' : IsSchreierCocycle ext s' ω') :
    Grp2Cohomologous H ω ω' := by
  have hdiff : ∀ x, ∃ z : Bool, s' x = E.mul (ext.iota.toFun z) (s x) :=
    fun x => diff_in_ker ext ((hs.1 x).trans (hs'.1 x).symm)
  let η : H.Carrier → Bool := fun x => Classical.choose (hdiff x)
  have hη : ∀ x, s' x = E.mul (ext.iota.toFun (η x)) (s x) :=
    fun x => Classical.choose_spec (hdiff x)
  refine ⟨η, fun x y => ?_⟩
  have h1 := hs'.2 x y
  have lhs_eq : E.mul (s' x) (s' y) =
      E.mul (ext.iota.toFun (xor (xor (η x) (η y)) (ω x y))) (s (H.mul x y)) := by
    rw [hη x, hη y, E.mul_assoc (ext.iota.toFun (η x)),
        ← E.mul_assoc (s x), iota_central ext, E.mul_assoc (ext.iota.toFun (η y)),
        hs.2 x y, ← E.mul_assoc (ext.iota.toFun (η y)),
        ← E.mul_assoc (ext.iota.toFun (η x)), ← E.mul_assoc (ext.iota.toFun (η x)),
        iota_mul ext, iota_mul ext]
  have rhs_eq : E.mul (ext.iota.toFun (ω' x y)) (s' (H.mul x y)) =
      E.mul (ext.iota.toFun (xor (ω' x y) (η (H.mul x y)))) (s (H.mul x y)) := by
    rw [hη (H.mul x y), ← E.mul_assoc, iota_mul ext]
  have heq : E.mul (ext.iota.toFun (xor (ω' x y) (η (H.mul x y)))) (s (H.mul x y)) =
      E.mul (ext.iota.toFun (xor (xor (η x) (η y)) (ω x y))) (s (H.mul x y)) := by
    rw [← rhs_eq, ← h1, lhs_eq]
  have hz := ext.iota_inj _ _ (mul_right_cancel E heq)
  exact xor_coboundary_rearrange _ _ _ _ _ hz

private theorem part3_schreier (H E : Grp) (ext : CentralExt H E)
    (s : H.Carrier → E.Carrier) (ω : H.Carrier → H.Carrier → Bool)
    (hs : IsSchreierCocycle ext s ω) :
    IsGrp2Cocycle H ω ∧
    (∀ s' ω', IsSchreierCocycle ext s' ω' → Grp2Cohomologous H ω ω') ∧
    ((∃ σ : GrpHom H E, ∀ x, ext.pi.toFun (σ.toFun x) = x) ↔ IsGrp2Coboundary H ω) ∧
    (∀ (U : Cover) (g : CechCocycle U H),
      IsLiftObstruction ext U g
        (fun i j hij => s (g.val i j hij))
        (fun i j k h => ω (g.val i j (U.ov3_sub i j k h).1)
                          (g.val j k (U.ov3_sub i j k h).2.1))) := by
  refine ⟨schreier_is_cocycle ext s ω hs,
          fun s' ω' hs' => schreier_section_change ext s s' ω ω' hs hs',
          ?_,
          fun U g => ⟨fun i j hij => hs.1 (g.val i j hij),
                      fun i j k h3 => by rw [hs.2, g.cocycle i j k h3]⟩⟩
  constructor
  · rintro ⟨σ, hσ⟩
    have hs0 : IsSchreierCocycle ext σ.toFun (fun _ _ => false) := by
      refine ⟨hσ, fun x y => ?_⟩
      have h1 : ext.iota.toFun false = E.one := hom_one ext.iota
      rw [h1, E.one_mul, σ.map_mul]
    rcases schreier_section_change ext s σ.toFun ω (fun _ _ => false) hs hs0 with ⟨η, hη⟩
    refine ⟨η, fun x y => ?_⟩
    have h : xor (ω x y) false = grpDelta1 H η x y := hη x y
    have hxf : xor (ω x y) false = ω x y := by cases ω x y <;> rfl
    rw [hxf] at h
    exact h
  · rintro ⟨η, hη⟩
    let σ : GrpHom H E :=
      { toFun := fun x => E.mul (ext.iota.toFun (η x)) (s x)
        map_mul := fun x y => by
          rw [E.mul_assoc (ext.iota.toFun (η x)),
              ← E.mul_assoc (s x), iota_central ext,
              E.mul_assoc (ext.iota.toFun (η y)), hs.2 x y,
              ← E.mul_assoc (ext.iota.toFun (η y)),
              ← E.mul_assoc (ext.iota.toFun (η x)),
              ← E.mul_assoc (ext.iota.toFun (η x)),
              iota_mul ext, iota_mul ext]
          rw [hη x y]
          dsimp [grpDelta1]
          rw [xor_cancel_lift] }
    refine ⟨σ, fun x => ?_⟩
    change ext.pi.toFun (E.mul (ext.iota.toFun (η x)) (s x)) = x
    have hpi_iota : ext.pi.toFun (ext.iota.toFun (η x)) = H.one :=
      (ext.exact (ext.iota.toFun (η x))).mpr ⟨η x, rfl⟩
    rw [ext.pi.map_mul, hpi_iota, H.one_mul, hs.1 x]

/-! ### Section 5: Part 4 - Identification with `w_2` via `1 -> Z_2 -> Q_8 -> V_4 -> SO(3)` -/

private def q8Iota : GrpHom Z2Grp Q8Grp where
  toFun := fun (b : Bool) => if b then Q8.m1 else Q8.p1
  map_mul := fun a b => by cases a <;> cases b <;> rfl

private def q8Pi : GrpHom Q8Grp V4Grp where
  toFun
    | Q8.p1 => (false, false)
    | Q8.m1 => (false, false)
    | Q8.pi => (true, false)
    | Q8.mi => (true, false)
    | Q8.pj => (false, true)
    | Q8.mj => (false, true)
    | Q8.pk => (true, true)
    | Q8.mk => (true, true)
  map_mul := fun a b => by cases a <;> cases b <;> rfl

private def q8Ext : CentralExt V4Grp Q8Grp where
  iota := q8Iota
  pi := q8Pi
  iota_inj := fun a b h => by cases a <;> cases b <;> first | rfl | exact Q8.noConfusion h
  pi_surj := fun ⟨a, b⟩ => by
    cases a <;> cases b
    · exact ⟨Q8.p1, rfl⟩
    · exact ⟨Q8.pj, rfl⟩
    · exact ⟨Q8.pi, rfl⟩
    · exact ⟨Q8.pk, rfl⟩
  exact := fun e => by
    cases e <;> constructor <;> intro h
    · exact ⟨false, rfl⟩
    · rfl
    · exact ⟨true, rfl⟩
    · rfl
    · exact Bool.noConfusion (congrArg Prod.fst h)
    · rcases h with ⟨z, hz⟩; cases z <;> exact Q8.noConfusion hz
    · exact Bool.noConfusion (congrArg Prod.fst h)
    · rcases h with ⟨z, hz⟩; cases z <;> exact Q8.noConfusion hz
    · exact Bool.noConfusion (congrArg Prod.snd h)
    · rcases h with ⟨z, hz⟩; cases z <;> exact Q8.noConfusion hz
    · exact Bool.noConfusion (congrArg Prod.snd h)
    · rcases h with ⟨z, hz⟩; cases z <;> exact Q8.noConfusion hz
    · exact Bool.noConfusion (congrArg Prod.fst h)
    · rcases h with ⟨z, hz⟩; cases z <;> exact Q8.noConfusion hz
    · exact Bool.noConfusion (congrArg Prod.fst h)
    · rcases h with ⟨z, hz⟩; cases z <;> exact Q8.noConfusion hz
  central := fun z e => by cases z <;> cases e <;> rfl

private def q8Sec0 : Bool × Bool → Q8
  | (false, false) => Q8.p1
  | (true, false) => Q8.pi
  | (false, true) => Q8.pj
  | (true, true) => Q8.pk

private theorem q8Sec0_schreier : IsSchreierCocycle q8Ext q8Sec0 w2Gamma3 := by
  constructor
  · intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl

private theorem w2Gamma3_not_coboundary : ¬ IsGrp2Coboundary V4Grp w2Gamma3 := by
  rintro ⟨η, hη⟩
  exact xor_sym_contradiction (η (true, false)) (η (false, true)) (η (true, true))
    (hη (true, false) (false, true)) (hη (false, true) (true, false))

private theorem part4_q8_w2 :
    ∃ ext : CentralExt V4Grp Q8Grp,
      (∀ q : Q8, ∀ a : Fin 3,
        Q8.mul (Q8.mul q (q8Basis a)) (Q8.inv q) =
          if v4DiagSO3 (ext.pi.toFun q) a = 1 then q8Basis a else Q8.mul Q8.m1 (q8Basis a)) ∧
      (∀ u : Bool × Bool, v4DiagSO3 u 0 * v4DiagSO3 u 1 * v4DiagSO3 u 2 = 1) ∧
      (∀ u : Bool × Bool, xor (xor (projX u) (projY u)) (projXY u) = false) ∧
      (∀ s ω, IsSchreierCocycle ext s ω → Grp2Cohomologous V4Grp ω w2Gamma3) ∧
      (¬ IsGrp2Coboundary V4Grp w2Gamma3) ∧
      (∀ c_xx c_xy c_yy : Bool, IsS3InvQuad c_xx c_xy c_yy →
        (c_xx = false ∧ c_xy = false ∧ c_yy = false) ∨
        (c_xx = true ∧ c_xy = true ∧ c_yy = true)) := by
  refine ⟨q8Ext, ?_, ?_, ?_, ?_, w2Gamma3_not_coboundary, ?_⟩
  · intro q ⟨k, hk⟩
    match k with
    | 0 => cases q <;> rfl
    | 1 => cases q <;> rfl
    | 2 => cases q <;> rfl
    | _ + 3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 _) hk)
  · intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  · intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  · intro s ω hs
    exact schreier_section_change q8Ext s q8Sec0 ω w2Gamma3 hs q8Sec0_schreier
  · intro c_xx c_xy c_yy ⟨h1, h2⟩
    cases c_xx <;> cases c_xy <;> cases c_yy <;>
      first | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl⟩
            | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

end OMA.P_mo_275514

open OMA.S_mo_275514
open OMA.P_mo_275514

theorem OMA.solution : type_of% @OMA.S_mo_275514.main :=
  ⟨part1_stage1, part1_mobius, part2_stage2, part3_schreier, part4_q8_w2⟩
