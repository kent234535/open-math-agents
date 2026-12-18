import OMAStatements.S_mo_421416

/-!
# Proof of MathOverflow 421416: n-Angulated Categories vs. (n-2)-Cluster Tilting Subcategories

Complete, constructive (zero `Classical.choice`, axioms strictly `[propext, Quot.sound]`)
first-principles proof of `OMA.S_mo_421416.main`:
1. `n = 3` positive case (`1`-cluster tilting).
2. Geiss–Keller–Oppermann Theorem 1 for `n = 4` (`(N1)(b)`, `(N1)(c)`, `(N2)` rotation with
   sign `(+1) = (-1)⁴` via TR4, `(N3)` morphism completion via TR3 + `Hom(F, Σ₃ F) = 0`,
   vanishing consecutive compositions, and `Hom_T(W, -)`-exactness).
3. Direct-summand closure of every `2`-cluster tilting subcategory.
4. Characteristic-`2` sign obstruction (`n = 3` vs. `n = 4`) on local dual-number rings.
5. Constructive non-vacuity witnesses: `ℤ/2`-graded finite-dimensional `𝔽₂`-vector spaces
   with full Verdier axioms TR1–TR4 and degree-`0` `2`-cluster tilting subcategory, plus
   `𝔽₃[x]/(x²)`.
-/

namespace OMA.P_mo_421416

open OMA.S_mo_421416

/-! ### 1. Basic Abelian Group, Preadditive Category, and Automorphism Lemmas -/

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_neg_cancel (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

private theorem ab_cancel_left (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  calc b = A.add A.zero b := (A.zero_add b).symm
       _ = A.add (A.add (A.neg a) a) b := by rw [A.neg_add_cancel]
       _ = A.add (A.neg a) (A.add a b) := A.add_assoc _ _ _
       _ = A.add (A.neg a) (A.add a c) := by rw [h]
       _ = A.add (A.add (A.neg a) a) c := (A.add_assoc _ _ _).symm
       _ = A.add A.zero c := by rw [A.neg_add_cancel]
       _ = c := A.zero_add c

private theorem ab_eq_neg_of_add_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a b = A.zero) : b = A.neg a := by
  apply ab_cancel_left A (a := a)
  rw [h, ab_add_neg_cancel]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero :=
  (ab_eq_neg_of_add_eq_zero A (A.zero_add A.zero)).symm

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a :=
  (ab_eq_neg_of_add_eq_zero A (A.neg_add_cancel a)).symm

private theorem ab_neg_inj (A : AbGrp) {a b : A.Carrier} (h : A.neg a = A.neg b) : a = b := by
  rw [← ab_neg_neg A a, ← ab_neg_neg A b, h]

private theorem comp_zero_left (C : AddCat) {X Y Z : C.Obj} (g : (C.Hom Y Z).Carrier) :
    C.comp (C.Hom X Y).zero g = (C.Hom X Z).zero := by
  apply ab_cancel_left (C.Hom X Z) (a := C.comp (C.Hom X Y).zero g)
  rw [← C.comp_add_left, (C.Hom X Y).zero_add, ab_add_zero]

private theorem comp_zero_right (C : AddCat) {X Y Z : C.Obj} (f : (C.Hom X Y).Carrier) :
    C.comp f (C.Hom Y Z).zero = (C.Hom X Z).zero := by
  apply ab_cancel_left (C.Hom X Z) (a := C.comp f (C.Hom Y Z).zero)
  rw [← C.comp_add_right, (C.Hom Y Z).zero_add, ab_add_zero]

private theorem comp_neg_left (C : AddCat) {X Y Z : C.Obj}
    (f : (C.Hom X Y).Carrier) (g : (C.Hom Y Z).Carrier) :
    C.comp ((C.Hom X Y).neg f) g = (C.Hom X Z).neg (C.comp f g) := by
  apply ab_eq_neg_of_add_eq_zero (C.Hom X Z)
  rw [← C.comp_add_left, ab_add_neg_cancel, comp_zero_left]

private theorem comp_neg_right (C : AddCat) {X Y Z : C.Obj}
    (f : (C.Hom X Y).Carrier) (g : (C.Hom Y Z).Carrier) :
    C.comp f ((C.Hom Y Z).neg g) = (C.Hom X Z).neg (C.comp f g) := by
  apply ab_eq_neg_of_add_eq_zero (C.Hom X Z)
  rw [← C.comp_add_right, ab_add_neg_cancel, comp_zero_right]

private theorem auto_map_zero {C : AddCat} (S : AddAuto C) (X Y : C.Obj) :
    S.map (C.Hom X Y).zero = (C.Hom (S.obj X) (S.obj Y)).zero := by
  apply ab_cancel_left (C.Hom (S.obj X) (S.obj Y)) (a := S.map (C.Hom X Y).zero)
  rw [← S.map_add, (C.Hom X Y).zero_add, ab_add_zero]

private theorem auto_map_neg {C : AddCat} (S : AddAuto C) {X Y : C.Obj}
    (f : (C.Hom X Y).Carrier) :
    S.map ((C.Hom X Y).neg f) = (C.Hom (S.obj X) (S.obj Y)).neg (S.map f) := by
  apply ab_eq_neg_of_add_eq_zero (C.Hom (S.obj X) (S.obj Y))
  rw [← S.map_add, ab_add_neg_cancel, auto_map_zero]

private theorem auto_map_inj {C : AddCat} (S : AddAuto C) {X Y : C.Obj}
    {f g : (C.Hom X Y).Carrier} (h : S.map f = S.map g) : f = g := by
  rw [← S.invMap_map f, ← S.invMap_map g, h]

/-! ### 2. Fundamental Triangulated Category Lemmas -/

private theorem tri_comp_zero (T : TriangulatedCat) {X Y Z : T.C.Obj}
    {f : (T.C.Hom X Y).Carrier} {g : (T.C.Hom Y Z).Carrier}
    {h : (T.C.Hom Z (T.S.obj X)).Carrier} (htri : T.DistTri f g h) :
    T.C.comp f g = (T.C.Hom X Z).zero := by
  have hsq : T.C.comp (T.C.id X) f = T.C.comp (T.C.id X) f := rfl
  rcases T.tr3 (T.C.id X) f (T.tr1_id X) htri hsq with ⟨chi, hchi, _⟩
  rw [comp_zero_left] at hchi
  exact hchi.symm

private theorem tri_comp_zero_2 (T : TriangulatedCat) {X Y Z : T.C.Obj}
    {f : (T.C.Hom X Y).Carrier} {g : (T.C.Hom Y Z).Carrier}
    {h : (T.C.Hom Z (T.S.obj X)).Carrier} (htri : T.DistTri f g h) :
    T.C.comp g h = (T.C.Hom Y (T.S.obj X)).zero :=
  tri_comp_zero T (T.tr2_rot htri)

private theorem tri_comp_zero_3 (T : TriangulatedCat) {X Y Z : T.C.Obj}
    {f : (T.C.Hom X Y).Carrier} {g : (T.C.Hom Y Z).Carrier}
    {h : (T.C.Hom Z (T.S.obj X)).Carrier} (htri : T.DistTri f g h) :
    T.C.comp h (T.S.map f) = (T.C.Hom Z (T.S.obj Y)).zero := by
  have h1 := tri_comp_zero T (T.tr2_rot (T.tr2_rot htri))
  rw [comp_neg_right] at h1
  apply ab_neg_inj (T.C.Hom Z (T.S.obj Y))
  rw [h1, ab_neg_zero]

private theorem tri_hom_exact_cov (T : TriangulatedCat) {X Y Z : T.C.Obj}
    {f : (T.C.Hom X Y).Carrier} {g : (T.C.Hom Y Z).Carrier}
    {h : (T.C.Hom Z (T.S.obj X)).Carrier} (htri : T.DistTri f g h) (W : T.C.Obj) :
    HomExactAt T.C f g W := by
  intro q
  constructor
  · intro hqg
    have hA := T.tr2_rot (T.tr1_id W)
    have hB := T.tr2_rot htri
    have hsq : T.C.comp (T.C.Hom W T.C.zeroObj).zero (T.C.Hom T.C.zeroObj Z).zero =
        T.C.comp q g := by
      rw [comp_zero_left, hqg]
    rcases T.tr3 q (T.C.Hom T.C.zeroObj Z).zero hA hB hsq with ⟨chi, _, h2⟩
    rw [T.S.map_id, comp_neg_left, T.C.id_comp, comp_neg_right] at h2
    have h3 : T.S.map q = T.C.comp chi (T.S.map f) := ab_neg_inj _ h2
    refine ⟨T.S.invMap chi, ?_⟩
    apply auto_map_inj T.S
    rw [T.S.map_comp, T.S.map_invMap, ← h3]
  · rintro ⟨k, rfl⟩
    rw [T.C.assoc, tri_comp_zero T htri, comp_zero_right]

private def homCast (C : AddCat) {A B A' B' : C.Obj} (hA : A = A') (hB : B = B')
    (f : (C.Hom A B).Carrier) : (C.Hom A' B').Carrier :=
  hA ▸ hB ▸ f

private theorem homCast_comp (C : AddCat) {A B D A' B' D' : C.Obj}
    (hA : A = A') (hB : B = B') (hD : D = D')
    (f : (C.Hom A B).Carrier) (g : (C.Hom B D).Carrier) :
    C.comp (homCast C hA hB f) (homCast C hB hD g) = homCast C hA hD (C.comp f g) := by
  subst hA; subst hB; subst hD; rfl

private theorem homCast_neg (C : AddCat) {A B A' B' : C.Obj}
    (hA : A = A') (hB : B = B') (f : (C.Hom A B).Carrier) :
    (C.Hom A' B').neg (homCast C hA hB f) = homCast C hA hB ((C.Hom A B).neg f) := by
  subst hA; subst hB; rfl

private theorem tri_rot_back (T : TriangulatedCat) {X Y Z : T.C.Obj}
    {f : (T.C.Hom X Y).Carrier} {g : (T.C.Hom Y Z).Carrier}
    {h : (T.C.Hom Z (T.S.obj X)).Carrier} (htri : T.DistTri f g h) :
    T.DistTri
      (T.S.invMap (homCast T.C (T.S.obj_invObj Z).symm rfl ((T.C.Hom Z (T.S.obj X)).neg h)))
      f (homCast T.C rfl (T.S.obj_invObj Z).symm g) := by
  have haux : ∀ (Z' : T.C.Obj) (hZ : T.S.obj Z' = Z),
      T.DistTri
        (T.S.invMap (homCast T.C hZ.symm rfl ((T.C.Hom Z (T.S.obj X)).neg h)))
        f (homCast T.C rfl hZ.symm g) := by
    intro Z' hZ
    subst hZ
    apply T.tr2_rot_inv
    dsimp only [homCast]
    rw [T.S.map_invMap, ab_neg_neg]
    exact htri
  exact haux (T.S.invObj Z) (T.S.obj_invObj Z)

private theorem tri_hom_exact_contra (T : TriangulatedCat) {X Y Z : T.C.Obj}
    {f : (T.C.Hom X Y).Carrier} {g : (T.C.Hom Y Z).Carrier}
    {h : (T.C.Hom Z (T.S.obj X)).Carrier} (htri : T.DistTri f g h) (W : T.C.Obj)
    (q : (T.C.Hom Y W).Carrier) (hfq : T.C.comp f q = (T.C.Hom X W).zero) :
    ∃ k : (T.C.Hom Z W).Carrier, T.C.comp g k = q := by
  have haux : ∀ (W' : T.C.Obj) (hW : T.S.obj W' = W) (q : (T.C.Hom Y W).Carrier),
      T.C.comp f q = (T.C.Hom X W).zero → ∃ k : (T.C.Hom Z W).Carrier, T.C.comp g k = q := by
    intro W' hW q0 hfq0
    subst hW
    have hB0 := T.tr2_rot (T.tr2_rot (T.tr1_id W'))
    have hsq : T.C.comp f q0 = T.C.comp (T.C.Hom X T.C.zeroObj).zero
        (T.C.Hom T.C.zeroObj (T.S.obj W')).zero := by
      rw [comp_zero_left, hfq0]
    rcases T.tr3 (T.C.Hom X T.C.zeroObj).zero q0 htri hB0 hsq with ⟨chi, h1, _⟩
    rw [T.S.map_id, comp_neg_right, T.C.comp_id] at h1
    refine ⟨(T.C.Hom Z _).neg chi, ?_⟩
    rw [comp_neg_right, h1, ab_neg_neg]
  exact haux (T.S.invObj W) (T.S.obj_invObj W) q hfq

/-! ### 3. Part 1 & Part 2: n = 3 Positive Case and GKO Theorem 1 (n = 4) -/

private theorem part1_n3_cluster_tilting (T : TriangulatedCat) :
    IsClusterTilting1 T (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ => trivial⟩

private theorem gko_triv_four_angle (T : TriangulatedCat) (F : T.C.Obj → Prop)
    (hCT : IsClusterTilting2 T F) (X : T.C.Obj) (hX : F X) :
    GKOFourAngle T F (T.C.id X) (T.C.Hom X T.C.zeroObj).zero
      (T.C.Hom T.C.zeroObj T.C.zeroObj).zero
      (T.C.Hom T.C.zeroObj (T.S.sq.obj X)).zero := by
  refine ⟨hX, hX, hCT.zero_mem, hCT.zero_mem, T.C.zeroObj,
    (T.C.Hom X T.C.zeroObj).zero, (T.C.Hom T.C.zeroObj (T.S.obj X)).zero,
    T.C.id T.C.zeroObj, (T.C.Hom T.C.zeroObj (T.S.obj T.C.zeroObj)).zero,
    T.tr1_id X, ?_, T.C.comp_id _, comp_zero_left T.C _⟩
  exact T.tr1_id T.C.zeroObj

private theorem gko_complete_mor (T : TriangulatedCat) (F : T.C.Obj → Prop)
    (hCT : IsClusterTilting2 T F) {X₁ X₂ : T.C.Obj}
    (a₁ : (T.C.Hom X₁ X₂).Carrier) (hX₁ : F X₁) (hX₂ : F X₂) :
    ∃ (X₃ X₄ : T.C.Obj) (a₂ : (T.C.Hom X₂ X₃).Carrier)
      (a₃ : (T.C.Hom X₃ X₄).Carrier) (a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier),
      GKOFourAngle T F a₁ a₂ a₃ a₄ := by
  rcases T.tr1_cone a₁ with ⟨Y, u, v, hT1⟩
  rcases hCT.approx Y with ⟨X₃, X₄, w, a₃, z, hX₃, hX₄, hT2⟩
  exact ⟨X₃, X₄, T.C.comp u w, a₃, T.C.comp z (T.S.map v),
    hX₁, hX₂, hX₃, hX₄, Y, u, v, w, z, hT1, hT2, rfl, rfl⟩

private theorem gko_rotate (T : TriangulatedCat) (F : T.C.Obj → Prop)
    (hCT : IsClusterTilting2 T F) {X₁ X₂ X₃ X₄ : T.C.Obj}
    {a₁ : (T.C.Hom X₁ X₂).Carrier} {a₂ : (T.C.Hom X₂ X₃).Carrier}
    {a₃ : (T.C.Hom X₃ X₄).Carrier} {a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier}
    (h4 : GKOFourAngle T F a₁ a₂ a₃ a₄) :
    GKOFourAngle T F a₂ a₃ a₄ (T.S.sq.map a₁) := by
  rcases h4 with ⟨hX₁, hX₂, hX₃, hX₄, Y, u, v, w, z, hT1, hT2, huw, hzv⟩
  have hT1rot := T.tr2_rot hT1
  rcases T.tr1_cone (T.C.comp u w) with ⟨Z, u', v', hT3⟩
  rcases T.tr4 hT1rot hT3 hT2 with ⟨p, q, hT4, _, hpv', hu'q, _⟩
  have hT4rot := T.tr2_rot hT4
  subst huw; subst hzv
  refine ⟨hX₂, hX₃, hX₄, hCT.closed_sq X₁ hX₁, Z, u', v', q,
    (T.C.Hom (T.S.sq.obj X₁) (T.S.obj Z)).neg (T.S.map p), hT3, hT4rot, hu'q, ?_⟩
  dsimp only [AddAuto.sq]
  rw [comp_neg_left, ← T.S.map_comp, hpv', auto_map_neg, ab_neg_neg]

private theorem gko_mor_complete (T : TriangulatedCat) (F : T.C.Obj → Prop)
    (hCT : IsClusterTilting2 T F)
    {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : T.C.Obj}
    {a₁ : (T.C.Hom X₁ X₂).Carrier} {a₂ : (T.C.Hom X₂ X₃).Carrier}
    {a₃ : (T.C.Hom X₃ X₄).Carrier} {a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier}
    {b₁ : (T.C.Hom Y₁ Y₂).Carrier} {b₂ : (T.C.Hom Y₂ Y₃).Carrier}
    {b₃ : (T.C.Hom Y₃ Y₄).Carrier} {b₄ : (T.C.Hom Y₄ (T.S.sq.obj Y₁)).Carrier}
    (phi₁ : (T.C.Hom X₁ Y₁).Carrier) (phi₂ : (T.C.Hom X₂ Y₂).Carrier)
    (hX : GKOFourAngle T F a₁ a₂ a₃ a₄)
    (hY : GKOFourAngle T F b₁ b₂ b₃ b₄)
    (hsq : T.C.comp a₁ phi₂ = T.C.comp phi₁ b₁) :
    ∃ (phi₃ : (T.C.Hom X₃ Y₃).Carrier) (phi₄ : (T.C.Hom X₄ Y₄).Carrier),
      T.C.comp a₂ phi₃ = T.C.comp phi₂ b₂ ∧
      T.C.comp a₃ phi₄ = T.C.comp phi₃ b₃ ∧
      T.C.comp a₄ (T.S.sq.map phi₁) = T.C.comp phi₄ b₄ := by
  rcases hX with ⟨_, _, _, hX₄, Y, u, v, w, z, hT1, hT2, huw, hzv⟩
  rcases hY with ⟨_, _, hY₃, _, Y', u', v', w', z', hT1', hT2', hu'w', hz'v'⟩
  rcases T.tr3 phi₁ phi₂ hT1 hT1' hsq with ⟨psi, hpsi1, hpsi2⟩
  have hT2shift := tri_rot_back T hT2
  have hzero : T.C.comp
      (T.S.invMap (homCast T.C (T.S.obj_invObj X₄).symm rfl ((T.C.Hom X₄ (T.S.obj Y)).neg z)))
      (T.C.comp psi w') = (T.C.Hom (T.S.invObj X₄) Y₃).zero := by
    apply auto_map_inj T.S
    rw [auto_map_zero]
    have haux : ∀ (A : T.C.Obj) (hA : T.S.obj A = X₄) (m : (T.C.Hom (T.S.obj A) (T.S.obj Y₃)).Carrier),
        m = (T.C.Hom (T.S.obj A) (T.S.obj Y₃)).zero := by
      intro A hA m; subst hA; exact hCT.orth hX₄ hY₃ m
    exact haux (T.S.invObj X₄) (T.S.obj_invObj X₄) _
  rcases tri_hom_exact_contra T hT2shift Y₃ (T.C.comp psi w') hzero with ⟨phi₃, hphi₃⟩
  rcases T.tr3 psi phi₃ hT2 hT2' hphi₃ with ⟨phi₄, hphi₄a, hphi₄b⟩
  refine ⟨phi₃, phi₄, ?_, hphi₄a, ?_⟩
  · rw [← huw, T.C.assoc, hphi₃, ← T.C.assoc, hpsi1, T.C.assoc, hu'w']
  · dsimp only [AddAuto.sq]
    rw [← hzv, ← hz'v', T.C.assoc, ← T.S.map_comp, hpsi2, T.S.map_comp, ← T.C.assoc, hphi₄b,
        T.C.assoc]

private theorem gko_exactness (T : TriangulatedCat) (F : T.C.Obj → Prop)
    (hCT : IsClusterTilting2 T F) {X₁ X₂ X₃ X₄ : T.C.Obj}
    {a₁ : (T.C.Hom X₁ X₂).Carrier} {a₂ : (T.C.Hom X₂ X₃).Carrier}
    {a₃ : (T.C.Hom X₃ X₄).Carrier} {a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier}
    (h4 : GKOFourAngle T F a₁ a₂ a₃ a₄) :
    T.C.comp a₁ a₂ = (T.C.Hom X₁ X₃).zero ∧
    T.C.comp a₂ a₃ = (T.C.Hom X₂ X₄).zero ∧
    T.C.comp a₃ a₄ = (T.C.Hom X₃ (T.S.sq.obj X₁)).zero ∧
    T.C.comp a₄ (T.S.sq.map a₁) = (T.C.Hom X₄ (T.S.sq.obj X₂)).zero ∧
    ∀ W : T.C.Obj, F W →
      HomExactAt T.C a₁ a₂ W ∧ HomExactAt T.C a₂ a₃ W ∧ HomExactAt T.C a₃ a₄ W := by
  rcases h4 with ⟨hX₁, hX₂, hX₃, hX₄, Y, u, v, w, z, hT1, hT2, huw, hzv⟩
  have hc12 : T.C.comp a₁ a₂ = (T.C.Hom X₁ X₃).zero := by
    rw [← huw, ← T.C.assoc, tri_comp_zero T hT1, comp_zero_left]
  have hc23 : T.C.comp a₂ a₃ = (T.C.Hom X₂ X₄).zero := by
    rw [← huw, T.C.assoc, tri_comp_zero T hT2, comp_zero_right]
  have hc34 : T.C.comp a₃ a₄ = (T.C.Hom X₃ (T.S.sq.obj X₁)).zero := by
    dsimp only [AddAuto.sq]
    rw [← hzv, ← T.C.assoc, tri_comp_zero_2 T hT2, comp_zero_left]
  have hc41 : T.C.comp a₄ (T.S.sq.map a₁) = (T.C.Hom X₄ (T.S.sq.obj X₂)).zero := by
    dsimp only [AddAuto.sq]
    rw [← hzv, T.C.assoc, ← T.S.map_comp, tri_comp_zero_3 T hT1, auto_map_zero, comp_zero_right]
  refine ⟨hc12, hc23, hc34, hc41, fun W hW => ⟨?_, ?_, ?_⟩⟩
  · -- Exactness at X₂: Hom(W, X₁) -a₁→ Hom(W, X₂) -a₂→ Hom(W, X₃)
    intro q
    constructor
    · intro hq
      have hqu : T.C.comp (T.C.comp q u) w = (T.C.Hom W X₃).zero := by
        rw [T.C.assoc, huw, hq]
      have hqu0 : T.C.comp q u = (T.C.Hom W Y).zero := by
        have hT2back := tri_rot_back T hT2
        rcases (tri_hom_exact_cov T hT2back W (T.C.comp q u)).mp hqu with ⟨r, hr⟩
        have hr0 : r = (T.C.Hom W (T.S.invObj X₄)).zero := by
          apply auto_map_inj T.S
          rw [auto_map_zero]
          apply auto_map_inj T.S
          rw [auto_map_zero]
          have haux : ∀ (A : T.C.Obj) (hA : T.S.obj A = X₄)
              (m : (T.C.Hom (T.S.obj (T.S.obj W)) (T.S.obj (T.S.obj A))).Carrier),
              m = (T.C.Hom (T.S.obj (T.S.obj W)) (T.S.obj (T.S.obj A))).zero := by
            intro A hA m; subst hA; exact hCT.orth (hCT.closed_sq W hW) hX₄ m
          exact haux (T.S.invObj X₄) (T.S.obj_invObj X₄) (T.S.map (T.S.map r))
        rw [hr0, comp_zero_left] at hr
        exact hr.symm
      exact (tri_hom_exact_cov T hT1 W q).mp hqu0
    · rintro ⟨k, rfl⟩
      rw [T.C.assoc, hc12, comp_zero_right]
  · -- Exactness at X₃: Hom(W, X₂) -a₂→ Hom(W, X₃) -a₃→ Hom(W, X₄)
    intro q
    constructor
    · intro hq
      rcases (tri_hom_exact_cov T hT2 W q).mp hq with ⟨r, hr⟩
      have hrv : T.C.comp r v = (T.C.Hom W (T.S.obj X₁)).zero := hCT.orth hW hX₁ _
      rcases (tri_hom_exact_cov T (T.tr2_rot hT1) W r).mp hrv with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← huw, ← T.C.assoc, hk, hr]
    · rintro ⟨k, rfl⟩
      rw [T.C.assoc, hc23, comp_zero_right]
  · -- Exactness at X₄: Hom(W, X₃) -a₃→ Hom(W, X₄) -a₄→ Hom(W, Σ² X₁)
    intro q
    constructor
    · intro hq
      have hqz : T.C.comp (T.C.comp q z) (T.S.map v) = (T.C.Hom W (T.S.obj (T.S.obj X₁))).zero := by
        dsimp only [AddAuto.sq] at hzv hq
        rw [T.C.assoc, hzv, hq]
      have hT1rot4 := T.tr2_rot (T.tr2_rot (T.tr2_rot (T.tr2_rot hT1)))
      have hqzneg : T.C.comp (T.C.comp q z)
          ((T.C.Hom (T.S.obj Y) (T.S.obj (T.S.obj X₁))).neg (T.S.map v)) =
          (T.C.Hom W (T.S.obj (T.S.obj X₁))).zero := by
        rw [comp_neg_right, hqz, ab_neg_zero]
      rcases (tri_hom_exact_cov T hT1rot4 W (T.C.comp q z)).mp hqzneg with ⟨r, hr⟩
      have hr0 : r = (T.C.Hom W (T.S.obj X₂)).zero := hCT.orth hW hX₂ r
      have hqz0 : T.C.comp q z = (T.C.Hom W (T.S.obj Y)).zero := by
        rw [← hr, hr0, comp_zero_left]
      exact (tri_hom_exact_cov T (T.tr2_rot hT2) W q).mp hqz0
    · rintro ⟨k, rfl⟩
      rw [T.C.assoc, hc34, comp_zero_right]

/-! ### 4. Part 3 (Direct-Summand Closure) & Part 4 (Characteristic-2 Sign Obstruction) -/

private theorem part3_direct_summand_closed (T : TriangulatedCat) (F : T.C.Obj → Prop)
    (hCT : IsClusterTilting2 T F) (A X : T.C.Obj)
    (hds : IsDirectSummand T.C A X) (hX : F X) : F A := by
  rcases hds with ⟨i, p, hip⟩
  apply hCT.maximal
  intro Y hY f
  have hpf : T.C.comp p f = (T.C.Hom X (T.S.obj Y)).zero := hCT.orth hX hY _
  calc f = T.C.comp (T.C.id A) f := (T.C.id_comp f).symm
       _ = T.C.comp (T.C.comp i p) f := by rw [hip]
       _ = T.C.comp i (T.C.comp p f) := T.C.assoc i p f
       _ = T.C.comp i (T.C.Hom X (T.S.obj Y)).zero := by rw [hpf]
       _ = (T.C.Hom A (T.S.obj Y)).zero := comp_zero_right T.C i

private theorem part4a_n3_char2 (T : TriangulatedCat) (R : T.C.Obj) (hS : T.S.obj R = R)
    (x : (T.C.Hom R R).Carrier)
    (hcomm : ∀ f : (T.C.Hom R R).Carrier, T.C.comp f x = T.C.comp x f)
    (hSx : cast (congrArg (fun Y => (T.C.Hom Y Y).Carrier) hS) (T.S.map x) = x)
    (htri : T.DistTri x x (hS.symm ▸ x)) :
    (T.C.Hom R R).add x x = (T.C.Hom R R).zero := by
  have hrot := T.tr2_rot htri
  have hsq : T.C.comp x (T.C.id R) = T.C.comp (T.C.id R) x := by
    rw [T.C.comp_id, T.C.id_comp]
  rcases T.tr3 (T.C.id R) (T.C.id R) htri hrot hsq with ⟨chi, h1, h2⟩
  rw [T.C.id_comp] at h1
  rw [T.S.map_id, T.C.comp_id] at h2
  let chiR : (T.C.Hom R R).Carrier := homCast T.C rfl hS chi
  have hcast_x : homCast T.C rfl hS.symm x = (hS.symm ▸ x) := rfl
  have hchi_eq : T.C.comp x chiR = x := by
    have h1' := congrArg (homCast T.C rfl hS) h1
    rw [← homCast_comp T.C rfl rfl hS x chi] at h1'
    have hr : homCast T.C rfl hS (hS.symm ▸ x) = x := by
      have haux : ∀ (R' : T.C.Obj) (heq : R' = R) (m : (T.C.Hom R R).Carrier),
          homCast T.C rfl heq (heq.symm ▸ m) = m := by
        intro R' heq m; subst heq; rfl
      exact haux (T.S.obj R) hS x
    rw [hr] at h1'
    exact h1'
  have hSx' : homCast T.C hS hS (T.S.map x) = x := by
    have haux : ∀ (A B : T.C.Obj) (hA : A = B) (m : (T.C.Hom A A).Carrier),
        homCast T.C hA hA m = cast (congrArg (fun Y => (T.C.Hom Y Y).Carrier) hA) m := by
      intro A B hA m; subst hA; rfl
    rw [haux _ _ hS (T.S.map x)]
    exact hSx
  have hneg_eq : T.C.comp chiR ((T.C.Hom R R).neg x) = x := by
    have h2' := congrArg (homCast T.C rfl hS) h2
    have hl : homCast T.C rfl hS (hS.symm ▸ x) = x := by
      have haux : ∀ (R' : T.C.Obj) (heq : R' = R) (m : (T.C.Hom R R).Carrier),
          homCast T.C rfl heq (heq.symm ▸ m) = m := by
        intro R' heq m; subst heq; rfl
      exact haux (T.S.obj R) hS x
    rw [hl, ← homCast_comp T.C rfl hS hS chi ((T.C.Hom (T.S.obj R) (T.S.obj R)).neg (T.S.map x)),
        ← homCast_neg T.C hS hS (T.S.map x), hSx'] at h2'
    exact h2'.symm
  rw [comp_neg_right, hcomm chiR, hchi_eq] at hneg_eq
  calc (T.C.Hom R R).add x x
      = (T.C.Hom R R).add ((T.C.Hom R R).neg x) x := by rw [hneg_eq]
    _ = (T.C.Hom R R).zero := (T.C.Hom R R).neg_add_cancel x

private theorem dnr_add_zero (R : DualNumberRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem dnr_mul_zero (R : DualNumberRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h0 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h1 := congrArg (R.add (R.neg (R.mul a R.zero))) h0
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add] at h1
  exact h1

private theorem dnr_mul_neg (R : DualNumberRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h0 : R.add (R.mul a b) (R.mul a (R.neg b)) = R.zero := by
    rw [← R.left_distrib, R.add_comm b, R.neg_add_cancel, dnr_mul_zero]
  have h1 := congrArg (R.add (R.neg (R.mul a b))) h0
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add, dnr_add_zero] at h1
  exact h1

private theorem dnr_neg_eq_zero (R : DualNumberRing) {a : R.Carrier}
    (h : R.neg a = R.zero) : a = R.zero := by
  have h1 := R.neg_add_cancel a
  rw [h, R.zero_add] at h1
  exact h1

private theorem part4b_n4_incompat (R : DualNumberRing) (h2x : R.add R.x R.x ≠ R.zero) :
    ExactFourCycle R R.x R.x R.x R.x ∧
    ExactFourCycle R R.x R.x R.x (R.neg R.x) ∧
    ¬ HasFourCycleLift R R.x R.x R.x R.x R.x R.x R.x (R.neg R.x) R.one R.one := by
  have hnegx : ∀ r : R.Carrier, R.mul r (R.neg R.x) = R.zero ↔ ∃ s, R.mul s R.x = r := by
    intro r
    rw [dnr_mul_neg]
    constructor
    · intro h
      rcases (R.ann_x r).mp (dnr_neg_eq_zero R h) with ⟨b, hb⟩
      exact ⟨b, hb.symm⟩
    · rintro ⟨s, hs⟩
      rw [(R.ann_x r).mpr ⟨s, hs.symm⟩]
      have h0 := R.neg_add_cancel R.zero
      rw [dnr_add_zero] at h0
      exact h0
  have him_negx : ∀ r : R.Carrier, R.mul r R.x = R.zero ↔ ∃ s, R.mul s (R.neg R.x) = r := by
    intro r
    rw [R.ann_x]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨R.neg b, ?_⟩
      rw [dnr_mul_neg, R.mul_comm (R.neg b), dnr_mul_neg, R.mul_comm]
      have hnn : ∀ c : R.Carrier, R.neg (R.neg c) = c := fun c => by
        have h1 := R.neg_add_cancel (R.neg c)
        have h2 := congrArg (R.add c) h1
        rw [dnr_add_zero, R.add_comm c, R.add_assoc, R.neg_add_cancel, dnr_add_zero] at h2
        exact h2
      exact hnn _
    · rintro ⟨s, rfl⟩
      exact ⟨R.neg s, by rw [dnr_mul_neg, R.mul_comm (R.neg s), dnr_mul_neg, R.mul_comm]⟩
  refine ⟨⟨fun r => by rw [R.ann_x]; exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩,
           fun r => by rw [R.ann_x]; exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩,
           fun r => by rw [R.ann_x]; exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩,
           fun r => by rw [R.ann_x]; exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩⟩,
          ⟨fun r => by rw [R.ann_x]; exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩,
           fun r => by rw [R.ann_x]; exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩,
           hnegx, him_negx⟩, ?_⟩
  rintro ⟨phi₃, phi₄, _, h2, h3, h4⟩
  rw [R.one_mul] at h2
  rw [R.mul_comm R.x R.one, R.one_mul] at h4
  have hphi3 : R.mul R.x phi₃ = R.x := h2
  have hphi4 : R.mul R.x phi₄ = R.x := by
    rw [h3, R.mul_comm phi₃ R.x, hphi3]
  have hneg : R.neg R.x = R.x := by
    calc R.neg R.x = R.neg (R.mul phi₄ R.x) := by rw [R.mul_comm phi₄ R.x, hphi4]
         _ = R.mul phi₄ (R.neg R.x) := (dnr_mul_neg R phi₄ R.x).symm
         _ = R.x := h4.symm
  apply h2x
  calc R.add R.x R.x = R.add (R.neg R.x) R.x := by rw [hneg]
       _ = R.zero := R.neg_add_cancel R.x

/-! ### 5. Part 5b: Concrete Local Dual-Number Ring `𝔽₃[x]/(x²)` -/

private inductive F3 where
  | z0 | z1 | z2
  deriving DecidableEq

private def f3Add : F3 → F3 → F3
  | .z0, b => b
  | a, .z0 => a
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

private def f3Neg : F3 → F3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

private def f3Mul : F3 → F3 → F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, b => b
  | a, .z1 => a
  | .z2, .z2 => .z1

private theorem f3Add_assoc (a b c : F3) : f3Add (f3Add a b) c = f3Add a (f3Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem f3Add_comm (a b : F3) : f3Add a b = f3Add b a := by
  cases a <;> cases b <;> rfl

private theorem f3Zero_add (a : F3) : f3Add .z0 a = a := rfl

private theorem f3Neg_add (a : F3) : f3Add (f3Neg a) a = .z0 := by
  cases a <;> rfl

private theorem f3Mul_assoc (a b c : F3) : f3Mul (f3Mul a b) c = f3Mul a (f3Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem f3Mul_comm (a b : F3) : f3Mul a b = f3Mul b a := by
  cases a <;> cases b <;> rfl

private theorem f3Left_distrib (a b c : F3) :
    f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

private def f3DualRing : DualNumberRing where
  Carrier := F3 × F3
  zero := (.z0, .z0)
  one := (.z1, .z0)
  add u v := (f3Add u.1 v.1, f3Add u.2 v.2)
  neg u := (f3Neg u.1, f3Neg u.2)
  mul u v := (f3Mul u.1 v.1, f3Add (f3Mul u.1 v.2) (f3Mul u.2 v.1))
  x := (.z0, .z1)
  add_assoc u v w := Prod.ext (f3Add_assoc u.1 v.1 w.1) (f3Add_assoc u.2 v.2 w.2)
  add_comm u v := Prod.ext (f3Add_comm u.1 v.1) (f3Add_comm u.2 v.2)
  zero_add u := Prod.ext (f3Zero_add u.1) (f3Zero_add u.2)
  neg_add_cancel u := Prod.ext (f3Neg_add u.1) (f3Neg_add u.2)
  mul_assoc u v w := by
    cases u with | mk u1 u2 => cases v with | mk v1 v2 => cases w with | mk w1 w2 =>
      refine Prod.ext (f3Mul_assoc u1 v1 w1) ?_
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases w1 <;> cases w2 <;> rfl
  mul_comm u v := by
    refine Prod.ext (f3Mul_comm u.1 v.1) ?_
    rw [f3Mul_comm u.1 v.2, f3Mul_comm u.2 v.1, f3Add_comm]
  one_mul u := by
    cases u with | mk u1 u2 =>
      cases u1 <;> cases u2 <;> rfl
  left_distrib u v w := by
    cases u with | mk u1 u2 => cases v with | mk v1 v2 => cases w with | mk w1 w2 =>
      refine Prod.ext (f3Left_distrib u1 v1 w1) ?_
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases w1 <;> cases w2 <;> rfl
  x_sq := rfl
  ann_x u := by
    cases u with | mk u1 u2 =>
      cases u1
      · constructor
        · intro _; exact ⟨(u2, .z0), by cases u2 <;> rfl⟩
        · intro _; cases u2 <;> rfl
      · constructor
        · intro h; cases u2 <;> cases h
        · rintro ⟨⟨b1, b2⟩, hb⟩; cases b1 <;> cases b2 <;> cases hb
      · constructor
        · intro h; cases u2 <;> cases h
        · rintro ⟨⟨b1, b2⟩, hb⟩; cases b1 <;> cases b2 <;> cases hb

private theorem f3DualRing_two_x_ne_zero :
    f3DualRing.add f3DualRing.x f3DualRing.x ≠ f3DualRing.zero := by
  intro h; cases h

/-! ### 6. Part 5a: Constructive Non-Degenerate Triangulated Category (`ℤ/2`-Graded `𝔽₂`-Vect) -/

/-- Vectors in `𝔽₂^n`. -/
private abbrev F2Vec (n : Nat) : Type := Fin n → Bool

private def f2Zero (n : Nat) : F2Vec n := fun _ => false

private def f2Add {n : Nat} (u v : F2Vec n) : F2Vec n := fun i => xor (u i) (v i)

private theorem f2Add_assoc {n : Nat} (u v w : F2Vec n) :
    f2Add (f2Add u v) w = f2Add u (f2Add v w) := by
  funext i; simp [f2Add]

private theorem f2Add_comm {n : Nat} (u v : F2Vec n) : f2Add u v = f2Add v u := by
  funext i; simp [f2Add, Bool.xor_comm]

private theorem f2Zero_add {n : Nat} (u : F2Vec n) : f2Add (f2Zero n) u = u := by
  funext i; simp [f2Add, f2Zero]

private theorem f2Add_self {n : Nat} (u : F2Vec n) : f2Add u u = f2Zero n := by
  funext i; simp [f2Add, f2Zero]

/-- `𝔽₂`-linear map `𝔽₂^n → 𝔽₂^m`. -/
private structure F2Lin (n m : Nat) where
  fn : F2Vec n → F2Vec m
  map_zero : fn (f2Zero n) = f2Zero m
  map_add : ∀ u v, fn (f2Add u v) = f2Add (fn u) (fn v)

private theorem F2Lin.ext {n m : Nat} {f g : F2Lin n m} (h : ∀ v, f.fn v = g.fn v) : f = g := by
  cases f; cases g; congr; funext v; exact h v

private def f2LinZero (n m : Nat) : F2Lin n m where
  fn _ := f2Zero m
  map_zero := rfl
  map_add _ _ := (f2Zero_add (f2Zero m)).symm

private def f2LinId (n : Nat) : F2Lin n n where
  fn v := v
  map_zero := rfl
  map_add _ _ := rfl

private def f2LinAdd {n m : Nat} (f g : F2Lin n m) : F2Lin n m where
  fn v := f2Add (f.fn v) (g.fn v)
  map_zero := by rw [f.map_zero, g.map_zero, f2Zero_add]
  map_add u v := by
    rw [f.map_add, g.map_add]
    funext i
    simp only [f2Add]
    cases f.fn u i <;> cases f.fn v i <;> cases g.fn u i <;> cases g.fn v i <;> rfl

private def f2LinComp {a b c : Nat} (f : F2Lin a b) (g : F2Lin b c) : F2Lin a c where
  fn v := g.fn (f.fn v)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add u v := by rw [f.map_add, g.map_add]

/-- Append a coordinate to an `𝔽₂`-vector. -/
private def f2Snoc {n : Nat} (u : F2Vec n) (b : Bool) : F2Vec (n + 1) :=
  fun i => if h : i.val < n then u ⟨i.val, h⟩ else b

private theorem f2Snoc_castSucc {n : Nat} (u : F2Vec n) (b : Bool) (i : Fin n) :
    f2Snoc u b (Fin.castSucc i) = u i := by
  dsimp only [f2Snoc, Fin.castSucc]
  exact dif_pos i.isLt

private theorem f2Snoc_last {n : Nat} (u : F2Vec n) (b : Bool) :
    f2Snoc u b (Fin.last n) = b := by
  dsimp only [f2Snoc, Fin.last]
  exact dif_neg (Nat.lt_irrefl n)

/-- Computable search for a vector in `𝔽₂^n` satisfying a decidable predicate `P`. -/
private def f2Find : (n : Nat) → (F2Vec n → Bool) → Option (F2Vec n)
  | 0, P => if P (f2Zero 0) then some (f2Zero 0) else none
  | n + 1, P =>
      match f2Find n (fun u => P (f2Snoc u false)) with
      | some u => some (f2Snoc u false)
      | none =>
          match f2Find n (fun u => P (f2Snoc u true)) with
          | some u => some (f2Snoc u true)
          | none => none

private theorem f2Vec_zero_eq (v : F2Vec 0) : v = f2Zero 0 :=
  funext fun i => Fin.elim0 i

private theorem f2Vec_snoc_eta {n : Nat} (v : F2Vec (n + 1)) :
    f2Snoc (fun i : Fin n => v (Fin.castSucc i)) (v (Fin.last n)) = v := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · exact f2Snoc_last _ _
  · intro j; exact f2Snoc_castSucc _ _ j

private theorem f2Find_some {n : Nat} {P : F2Vec n → Bool} {v : F2Vec n}
    (h : f2Find n P = some v) : P v = true := by
  induction n with
  | zero =>
    dsimp only [f2Find] at h
    split at h
    · cases h; assumption
    · cases h
  | succ n ih =>
    dsimp only [f2Find] at h
    cases h0 : f2Find n (fun u => P (f2Snoc u false)) with
    | some u =>
      rw [h0] at h; cases h; exact ih h0
    | none =>
      rw [h0] at h
      cases h1 : f2Find n (fun u => P (f2Snoc u true)) with
      | some u => rw [h1] at h; cases h; exact ih h1
      | none => rw [h1] at h; cases h

private theorem f2Find_none {n : Nat} {P : F2Vec n → Bool}
    (h : f2Find n P = none) (v : F2Vec n) : P v = false := by
  induction n with
  | zero =>
    dsimp only [f2Find] at h
    rw [f2Vec_zero_eq v]
    cases hp : P (f2Zero 0) with
    | false => rfl
    | true => rw [hp] at h; cases h
  | succ n ih =>
    dsimp only [f2Find] at h
    cases h0 : f2Find n (fun u => P (f2Snoc u false)) with
    | some u => rw [h0] at h; cases h
    | none =>
      rw [h0] at h
      cases h1 : f2Find n (fun u => P (f2Snoc u true)) with
      | some u => rw [h1] at h; cases h
      | none =>
        rw [← f2Vec_snoc_eta v]
        cases v (Fin.last n) with
        | false => exact ih h0 _
        | true => exact ih h1 _

private def f2VecEq {n : Nat} (u v : F2Vec n) : Bool :=
  (List.finRange n).all (fun i => u i == v i)

private theorem f2VecEq_true {n : Nat} (u v : F2Vec n) :
    f2VecEq u v = true ↔ u = v := by
  dsimp only [f2VecEq]
  have hall : ((List.finRange n).all (fun i => u i == v i) = true) ↔ ∀ i : Fin n, u i = v i := by
    rw [List.all_eq_true]
    constructor
    · intro h i
      exact beq_iff_eq.mp (h i (List.mem_finRange i))
    · intro h i _
      exact beq_iff_eq.mpr (h i)
  rw [hall]
  exact ⟨funext, fun h i => congrFun h i⟩

/-- Decidable subspace predicate on `𝔽₂^n`. -/
private structure F2Sub (n : Nat) where
  mem : F2Vec n → Bool
  mem_zero : mem (f2Zero n) = true
  mem_add : ∀ u v, mem u = true → mem v = true → mem (f2Add u v) = true

/-- Splitting of a subspace `P ⊆ 𝔽₂^n`: an isomorphism `𝔽₂^k ≅ P` with a linear retraction
`π : 𝔽₂^n → 𝔽₂^k` satisfying `π ∘ ι = id` and `im ι = P`. -/
private structure F2SubSplit {n : Nat} (P : F2Sub n) where
  dim : Nat
  iota : F2Lin dim n
  pi : F2Lin n dim
  pi_iota : ∀ u, pi.fn (iota.fn u) = u
  iota_mem : ∀ u, P.mem (iota.fn u) = true
  mem_iota : ∀ v, P.mem v = true → iota.fn (pi.fn v) = v

private theorem f2Add_snoc {n : Nat} (u₁ u₂ : F2Vec n) (b₁ b₂ : Bool) :
    f2Add (f2Snoc u₁ b₁) (f2Snoc u₂ b₂) = f2Snoc (f2Add u₁ u₂) (xor b₁ b₂) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [f2Add, f2Snoc_last]
  · intro j; simp [f2Add, f2Snoc_castSucc]

private theorem f2Zero_snoc (n : Nat) :
    f2Zero (n + 1) = f2Snoc (f2Zero n) false := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [f2Zero, f2Snoc_last]
  · intro j; simp [f2Zero, f2Snoc_castSucc]

private def f2SubSplit : ∀ {n : Nat} (P : F2Sub n), F2SubSplit P
  | 0, P =>
    { dim := 0
      iota := f2LinId 0
      pi := f2LinId 0
      pi_iota := fun _ => rfl
      iota_mem := fun u => by rw [f2Vec_zero_eq u]; exact P.mem_zero
      mem_iota := fun v _ => rfl }
  | n + 1, P =>
    let P0 : F2Sub n :=
      { mem := fun u => P.mem (f2Snoc u false)
        mem_zero := by rw [← f2Zero_snoc]; exact P.mem_zero
        mem_add := fun u v hu hv => by
          have h := P.mem_add _ _ hu hv
          rw [f2Add_snoc] at h; exact h }
    let sp0 := f2SubSplit P0
    match hfind : f2Find (n + 1) (fun v => P.mem v && v (Fin.last n)) with
    | none =>
      { dim := sp0.dim
        iota :=
          { fn := fun u => f2Snoc (sp0.iota.fn u) false
            map_zero := by rw [sp0.iota.map_zero, ← f2Zero_snoc]
            map_add := fun u₁ u₂ => by rw [sp0.iota.map_add, f2Add_snoc]; rfl }
        pi :=
          { fn := fun v => sp0.pi.fn (fun i : Fin n => v (Fin.castSucc i))
            map_zero := sp0.pi.map_zero
            map_add := fun v₁ v₂ => sp0.pi.map_add _ _ }
        pi_iota := fun u => by
          dsimp only
          have h1 : (fun i : Fin n => f2Snoc (sp0.iota.fn u) false (Fin.castSucc i)) = sp0.iota.fn u := by
            funext i; exact f2Snoc_castSucc _ _ i
          rw [h1, sp0.pi_iota]
        iota_mem := fun u => sp0.iota_mem u
        mem_iota := fun v hv => by
          dsimp only
          have hlast : v (Fin.last n) = false := by
            have hn := f2Find_none hfind v
            rw [hv, Bool.true_and] at hn
            exact hn
          have hv0 : P0.mem (fun i : Fin n => v (Fin.castSucc i)) = true := by
            change P.mem (f2Snoc (fun i : Fin n => v (Fin.castSucc i)) false) = true
            rw [← hlast, f2Vec_snoc_eta]; exact hv
          rw [sp0.mem_iota _ hv0, ← hlast, f2Vec_snoc_eta] }
    | some v₀ =>
      have hv₀_and : (P.mem v₀ && v₀ (Fin.last n)) = true := f2Find_some hfind
      have hv₀_mem : P.mem v₀ = true := (Bool.and_eq_true _ _).mp hv₀_and |>.1
      have hv₀_last : v₀ (Fin.last n) = true := (Bool.and_eq_true _ _).mp hv₀_and |>.2
      let proj : F2Lin (n + 1) n :=
        { fn := fun v => fun i : Fin n =>
            let w := if v (Fin.last n) then f2Add v v₀ else v
            w (Fin.castSucc i)
          map_zero := by
            funext i; simp [f2Zero]
          map_add := fun v₁ v₂ => by
            funext i
            dsimp only [f2Add]
            rcases Bool.eq_false_or_eq_true (v₁ (Fin.last n)) with h1 | h1 <;>
              rcases Bool.eq_false_or_eq_true (v₂ (Fin.last n)) with h2 | h2 <;>
              simp only [h1, h2, Bool.false_xor, Bool.true_xor, Bool.xor_self, Bool.false_eq_true, Bool.not_false, ↓reduceIte, f2Add] <;>
              cases v₁ (Fin.castSucc i) <;> cases v₂ (Fin.castSucc i) <;> cases v₀ (Fin.castSucc i) <;> rfl }
      { dim := sp0.dim + 1
        iota :=
          { fn := fun u =>
              let w0 := f2Snoc (sp0.iota.fn (fun i : Fin sp0.dim => u (Fin.castSucc i))) false
              if u (Fin.last sp0.dim) then f2Add w0 v₀ else w0
            map_zero := by
              change (if false then _ else f2Snoc (sp0.iota.fn (f2Zero sp0.dim)) false) = f2Zero (n + 1)
              rw [sp0.iota.map_zero, ← f2Zero_snoc]
              rfl
            map_add := fun u₁ u₂ => by
              let a := f2Snoc (sp0.iota.fn (fun i : Fin sp0.dim => u₁ (Fin.castSucc i))) false
              let b := f2Snoc (sp0.iota.fn (fun i : Fin sp0.dim => u₂ (Fin.castSucc i))) false
              have hab : f2Snoc (sp0.iota.fn (fun i : Fin sp0.dim => f2Add u₁ u₂ (Fin.castSucc i))) false = f2Add a b := by
                have hcast : (fun i : Fin sp0.dim => f2Add u₁ u₂ (Fin.castSucc i)) =
                    f2Add (fun i : Fin sp0.dim => u₁ (Fin.castSucc i))
                          (fun i : Fin sp0.dim => u₂ (Fin.castSucc i)) := rfl
                rw [hcast, sp0.iota.map_add, f2Add_snoc]; rfl
              dsimp only
              rw [hab]
              change (if xor (u₁ (Fin.last sp0.dim)) (u₂ (Fin.last sp0.dim)) then f2Add (f2Add a b) v₀ else f2Add a b) =
                f2Add (if u₁ (Fin.last sp0.dim) then f2Add a v₀ else a)
                      (if u₂ (Fin.last sp0.dim) then f2Add b v₀ else b)
              funext i
              cases u₁ (Fin.last sp0.dim) <;> cases u₂ (Fin.last sp0.dim) <;>
                simp only [Bool.false_xor, Bool.true_xor, Bool.xor_self, Bool.false_eq_true, Bool.not_false, ↓reduceIte, f2Add] <;>
                cases a i <;> cases b i <;> cases v₀ i <;> rfl }
        pi :=
          { fn := fun v => f2Snoc (sp0.pi.fn (proj.fn v)) (v (Fin.last n))
            map_zero := by
              rw [proj.map_zero, sp0.pi.map_zero]
              exact (f2Zero_snoc sp0.dim).symm
            map_add := fun v₁ v₂ => by
              rw [proj.map_add, sp0.pi.map_add, f2Add_snoc]; rfl }
        pi_iota := fun u => by
          let u0 : F2Vec sp0.dim := fun i => u (Fin.castSucc i)
          let b : Bool := u (Fin.last sp0.dim)
          have hlast_val : (if b then f2Add (f2Snoc (sp0.iota.fn u0) false) v₀
              else f2Snoc (sp0.iota.fn u0) false) (Fin.last n) = b := by
            cases b <;> simp [f2Add, f2Snoc_last, hv₀_last]
          have hproj_val : proj.fn (if b then f2Add (f2Snoc (sp0.iota.fn u0) false) v₀
              else f2Snoc (sp0.iota.fn u0) false) = sp0.iota.fn u0 := by
            funext i
            dsimp only [proj]
            rw [hlast_val]
            cases b
            · exact f2Snoc_castSucc _ _ i
            · simp only [↓reduceIte, f2Add_assoc, f2Add_self, f2Add_comm _ (f2Zero _), f2Zero_add, f2Snoc_castSucc]
          dsimp only
          change f2Snoc (sp0.pi.fn (proj.fn (if b then f2Add (f2Snoc (sp0.iota.fn u0) false) v₀ else f2Snoc (sp0.iota.fn u0) false)))
            ((if b then f2Add (f2Snoc (sp0.iota.fn u0) false) v₀ else f2Snoc (sp0.iota.fn u0) false) (Fin.last n)) = u
          rw [hproj_val, sp0.pi_iota, hlast_val]
          exact f2Vec_snoc_eta u
        iota_mem := fun u => by
          dsimp only
          let u0 : F2Vec sp0.dim := fun i => u (Fin.castSucc i)
          change P.mem (if u (Fin.last sp0.dim) then f2Add (f2Snoc (sp0.iota.fn u0) false) v₀ else f2Snoc (sp0.iota.fn u0) false) = true
          cases u (Fin.last sp0.dim)
          · exact sp0.iota_mem u0
          · exact P.mem_add _ _ (sp0.iota_mem u0) hv₀_mem
        mem_iota := fun v hv => by
          let w := if v (Fin.last n) then f2Add v v₀ else v
          have hw_mem : P.mem w = true := by
            dsimp only [w]
            cases v (Fin.last n)
            · exact hv
            · exact P.mem_add v v₀ hv hv₀_mem
          have hw_last : w (Fin.last n) = false := by
            dsimp only [w]
            cases hb : v (Fin.last n)
            · exact hb
            · simp [f2Add, hb, hv₀_last]
          have hproj_mem : P0.mem (proj.fn v) = true := by
            change P.mem (f2Snoc (fun i : Fin n => w (Fin.castSucc i)) false) = true
            rw [← hw_last, f2Vec_snoc_eta]; exact hw_mem
          have hiota_proj : f2Snoc (sp0.iota.fn (sp0.pi.fn (proj.fn v))) false = w := by
            rw [sp0.mem_iota _ hproj_mem]
            change f2Snoc (fun i : Fin n => w (Fin.castSucc i)) false = w
            rw [← hw_last, f2Vec_snoc_eta]
          have hcast_snoc : (fun i : Fin sp0.dim =>
              f2Snoc (sp0.pi.fn (proj.fn v)) (v (Fin.last n)) (Fin.castSucc i)) =
              sp0.pi.fn (proj.fn v) := by
            funext i; exact f2Snoc_castSucc _ _ i
          have hlast_snoc : f2Snoc (sp0.pi.fn (proj.fn v)) (v (Fin.last n)) (Fin.last sp0.dim) =
              v (Fin.last n) := by
            exact f2Snoc_last _ _
          change (if f2Snoc (sp0.pi.fn (proj.fn v)) (v (Fin.last n)) (Fin.last sp0.dim) then _ else _) = v
          rw [hcast_snoc, hlast_snoc, hiota_proj]
          dsimp only [w]
          cases v (Fin.last n)
          · rfl
          · simp only [↓reduceIte]
            rw [f2Add_assoc, f2Add_self, f2Add_comm _ (f2Zero _), f2Zero_add] }

/-- Kernel subspace of `f : F2Lin n m`. -/
private def f2Ker {n m : Nat} (f : F2Lin n m) : F2Sub n where
  mem v := f2VecEq (f.fn v) (f2Zero m)
  mem_zero := (f2VecEq_true _ _).mpr f.map_zero
  mem_add u v hu hv := by
    rw [f2VecEq_true] at hu hv ⊢
    rw [f.map_add, hu, hv, f2Zero_add]

/-- Image subspace of `f : F2Lin n m`. -/
private def f2Im {n m : Nat} (f : F2Lin n m) : F2Sub m where
  mem w := (f2Find n (fun v => f2VecEq (f.fn v) w)).isSome
  mem_zero := by
    cases h : f2Find n (fun v => f2VecEq (f.fn v) (f2Zero m)) with
    | some _ => rfl
    | none =>
      have h0 := f2Find_none h (f2Zero n)
      have h1 : f2VecEq (f.fn (f2Zero n)) (f2Zero m) = true := (f2VecEq_true _ _).mpr f.map_zero
      rw [h1] at h0; cases h0
  mem_add w₁ w₂ hw₁ hw₂ := by
    cases h1 : f2Find n (fun v => f2VecEq (f.fn v) w₁) with
    | none => rw [h1] at hw₁; cases hw₁
    | some v₁ =>
      cases h2 : f2Find n (fun v => f2VecEq (f.fn v) w₂) with
      | none => rw [h2] at hw₂; cases hw₂
      | some v₂ =>
        have h1s : f2VecEq (f.fn v₁) w₁ = true := f2Find_some (P := fun v => f2VecEq (f.fn v) w₁) h1
        have hv1 : f.fn v₁ = w₁ := (f2VecEq_true _ _).mp h1s
        have h2s : f2VecEq (f.fn v₂) w₂ = true := f2Find_some (P := fun v => f2VecEq (f.fn v) w₂) h2
        have hv2 : f.fn v₂ = w₂ := (f2VecEq_true _ _).mp h2s
        cases h3 : f2Find n (fun v => f2VecEq (f.fn v) (f2Add w₁ w₂)) with
        | some _ => rfl
        | none =>
          have hn := f2Find_none h3 (f2Add v₁ v₂)
          have heq : f2VecEq (f.fn (f2Add v₁ v₂)) (f2Add w₁ w₂) = true :=
            (f2VecEq_true _ _).mpr (by rw [f.map_add, hv1, hv2])
          rw [heq] at hn; cases hn

private theorem f2Im_mem_iff {n m : Nat} (f : F2Lin n m) (w : F2Vec m) :
    (f2Im f).mem w = true ↔ ∃ v : F2Vec n, f.fn v = w := by
  dsimp only [f2Im]
  constructor
  · intro h
    cases hf : f2Find n (fun v => f2VecEq (f.fn v) w) with
    | none => rw [hf] at h; cases h
    | some v => have hfs : f2VecEq (f.fn v) w = true := f2Find_some (P := fun v => f2VecEq (f.fn v) w) hf; exact ⟨v, (f2VecEq_true _ _).mp hfs⟩
  · rintro ⟨v, rfl⟩
    cases hf : f2Find n (fun u => f2VecEq (f.fn u) (f.fn v)) with
    | some _ => rfl
    | none =>
      have hn := f2Find_none hf v
      have ht : f2VecEq (f.fn v) (f.fn v) = true := (f2VecEq_true _ _).mpr rfl
      rw [ht] at hn; cases hn

/-- Linear combination of vectors indexed by `Fin k`. -/
private def f2LinFromBasis {k n : Nat} (e : Fin k → F2Vec n) : F2Lin k n where
  fn c := fun j => (List.finRange k).foldl (fun acc i => xor acc (if c i then e i j else false)) false
  map_zero := by
    funext j
    have h : ∀ l : List (Fin k),
        l.foldl (fun acc i => xor acc (if f2Zero k i then e i j else false)) false = false := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => dsimp only [List.foldl]; change t.foldl _ (xor false false) = false; rw [Bool.xor_false]; exact ih
    exact h (List.finRange k)
  map_add u v := by
    funext j
    have hfold : ∀ (l : List (Fin k)) (a b : Bool),
        l.foldl (fun acc i => xor acc (if xor (u i) (v i) then e i j else false)) (xor a b) =
        xor (l.foldl (fun acc i => xor acc (if u i then e i j else false)) a)
            (l.foldl (fun acc i => xor acc (if v i then e i j else false)) b) := by
      intro l
      induction l with
      | nil => intro a b; rfl
      | cons x t ih =>
        intro a b
        dsimp only [List.foldl]
        have hstep : xor (xor a b) (if xor (u x) (v x) then e x j else false) =
            xor (xor a (if u x then e x j else false)) (xor b (if v x then e x j else false)) := by
          cases a <;> cases b <;> cases u x <;> cases v x <;> cases e x j <;> rfl
        rw [hstep, ih]
    exact hfold (List.finRange k) false false

private def f2BasisVec (k : Nat) (i₀ : Fin k) : F2Vec k := fun i => decide (i = i₀)

private theorem f2LinFromBasis_eq {k n : Nat} (e : Fin k → F2Vec n) (f : F2Lin k n)
    (h : ∀ i : Fin k, f.fn (f2BasisVec k i) = e i) : f2LinFromBasis e = f := by
  have hgen : ∀ (l : List (Fin k)), l.Nodup →
      ∀ (c : F2Vec k), (∀ i : Fin k, c i = true → i ∈ l) →
        f.fn c = fun j => l.foldl (fun acc i => xor acc (if c i then e i j else false)) false := by
    intro l hnd
    induction l with
    | nil =>
      intro c hc
      have hc0 : c = f2Zero k := funext fun i => by
        cases hci : c i with
        | false => rfl
        | true => cases hc i hci
      rw [hc0, f.map_zero]; rfl
    | cons a t ih =>
      intro c hc
      rw [List.nodup_cons] at hnd
      let c' : F2Vec k := fun i => if i = a then false else c i
      have hc'_mem : ∀ i : Fin k, c' i = true → i ∈ t := by
        intro i hi
        dsimp only [c'] at hi
        split at hi
        · cases hi
        · rename_i hne
          cases hc i hi with
          | head => exact absurd rfl hne
          | tail _ ht => exact ht
      have hdecomp : c = if c a then f2Add (f2BasisVec k a) c' else c' := by
        funext i
        by_cases hia : i = a
        · subst hia
          cases hci : c i <;> simp [hci, f2Add, f2BasisVec, c']
        · cases c a <;> simp [hia, f2Add, f2BasisVec, c']
      have hfold_tail : ∀ (j : Fin n) (init : Bool),
          t.foldl (fun acc i => xor acc (if c i then e i j else false)) init =
          xor init (t.foldl (fun acc i => xor acc (if c' i then e i j else false)) false) := by
        intro j
        have hshift : ∀ (l' : List (Fin k)) (g : Fin k → Bool) (init : Bool),
            l'.foldl (fun acc i => xor acc (g i)) init =
            xor init (l'.foldl (fun acc i => xor acc (g i)) false) := by
          intro l' g
          induction l' with
          | nil => intro init; simp
          | cons b s ihs =>
            intro init
            dsimp only [List.foldl]
            rw [Bool.false_xor, ihs (xor init (g b)), ihs (g b), Bool.xor_assoc]
        have hcongr : ∀ (l' : List (Fin k)), a ∉ l' → ∀ init : Bool,
            l'.foldl (fun acc i => xor acc (if c i then e i j else false)) init =
            l'.foldl (fun acc i => xor acc (if c' i then e i j else false)) init := by
          intro l'
          induction l' with
          | nil => intro _ _; rfl
          | cons b s ihs =>
            intro ha init
            have hba : b ≠ a := fun heq => ha (heq ▸ List.Mem.head s)
            have has : a ∉ s := fun hm => ha (List.Mem.tail b hm)
            dsimp only [List.foldl]
            have hcb : c' b = c b := by simp [c', hba]
            rw [hcb]
            exact ihs has _
        intro init
        rw [hcongr t hnd.1 init, hshift t (fun i => if c' i then e i j else false) init]
      have hih := ih hnd.2 c' hc'_mem
      funext j
      dsimp only [List.foldl]
      rw [Bool.false_xor, hfold_tail j]
      rw [← congrFun hih j]
      conv => lhs; rw [hdecomp]
      cases hca : c a
      · simp
      · simp only [↓reduceIte]; rw [f.map_add, h a]; rfl
  apply F2Lin.ext
  intro c
  exact (hgen (List.finRange k) (List.nodup_finRange k) c (fun i _ => List.mem_finRange i)).symm

/-- Generalized linear section `s : F2Lin m n` of `f : F2Lin n m` satisfying `f (s w) = w`
for every `w ∈ im f`. -/
private def f2Section {n m : Nat} (f : F2Lin n m) : F2Lin m n :=
  let sp := f2SubSplit (f2Im f)
  let e : Fin sp.dim → F2Vec n := fun i =>
    match f2Find n (fun v => f2VecEq (f.fn v) (sp.iota.fn (f2BasisVec sp.dim i))) with
    | some v => v
    | none => f2Zero n
  f2LinComp sp.pi (f2LinFromBasis e)

private theorem f2Section_spec {n m : Nat} (f : F2Lin n m) (w : F2Vec m)
    (hw : ∃ v : F2Vec n, f.fn v = w) :
    f.fn ((f2Section f).fn w) = w := by
  dsimp only [f2Section, f2LinComp]
  let sp := f2SubSplit (f2Im f)
  let e : Fin sp.dim → F2Vec n := fun i =>
    match f2Find n (fun v => f2VecEq (f.fn v) (sp.iota.fn (f2BasisVec sp.dim i))) with
    | some v => v
    | none => f2Zero n
  have hcomp : f2LinComp (f2LinFromBasis e) f = sp.iota := by
    have hfe : ∀ i : Fin sp.dim, f.fn (e i) = sp.iota.fn (f2BasisVec sp.dim i) := by
      intro i
      dsimp only [e]
      have hmem : (f2Im f).mem (sp.iota.fn (f2BasisVec sp.dim i)) = true := sp.iota_mem _
      rcases (f2Im_mem_iff f _).mp hmem with ⟨v₀, hv₀⟩
      cases hf : f2Find n (fun v => f2VecEq (f.fn v) (sp.iota.fn (f2BasisVec sp.dim i))) with
      | some v => have hfs : f2VecEq (f.fn v) (sp.iota.fn (f2BasisVec sp.dim i)) = true := f2Find_some (P := fun v => f2VecEq (f.fn v) (sp.iota.fn (f2BasisVec sp.dim i))) hf; exact (f2VecEq_true _ _).mp hfs
      | none =>
        have hn := f2Find_none hf v₀
        have ht : f2VecEq (f.fn v₀) (sp.iota.fn (f2BasisVec sp.dim i)) = true :=
          (f2VecEq_true _ _).mpr hv₀
        rw [ht] at hn; cases hn
    have h1 : f2LinFromBasis (fun i => sp.iota.fn (f2BasisVec sp.dim i)) = sp.iota :=
      f2LinFromBasis_eq _ sp.iota (fun _ => rfl)
    have h2 : f2LinFromBasis (fun i => sp.iota.fn (f2BasisVec sp.dim i)) =
        f2LinComp (f2LinFromBasis e) f := by
      apply f2LinFromBasis_eq
      intro i
      dsimp only [f2LinComp]
      have hb : (f2LinFromBasis e).fn (f2BasisVec sp.dim i) = e i := by

        have hfold : ∀ (l : List (Fin sp.dim)), l.Nodup → ∀ (j : Fin n),
            l.foldl (fun acc idx => xor acc (if f2BasisVec sp.dim i idx then e idx j else false)) false =
            if i ∈ l then e i j else false := by
          intro l hnd j
          induction l with
          | nil => rfl
          | cons a t ih =>
            rw [List.nodup_cons] at hnd
            dsimp only [List.foldl]
            have hstep : ∀ (l' : List (Fin sp.dim)) (init : Bool),
                l'.foldl (fun acc idx => xor acc (if f2BasisVec sp.dim i idx then e idx j else false)) init =
                xor init (l'.foldl (fun acc idx => xor acc (if f2BasisVec sp.dim i idx then e idx j else false)) false) := by
              intro l'
              induction l' with
              | nil => intro init; simp
              | cons b s ihs =>
                intro init
                dsimp only [List.foldl]
                rw [ihs (xor init _), ihs (xor false _), Bool.false_xor, Bool.xor_assoc]
            rw [hstep t, ih hnd.2]
            by_cases hia : a = i
            · subst hia
              simp [f2BasisVec, hnd.1]
            · have hia' : i ≠ a := fun h => hia h.symm
              simp [f2BasisVec, hia, hia']
        funext j
        have hres := hfold (List.finRange sp.dim) (List.nodup_finRange sp.dim) j
        rw [if_pos (List.mem_finRange i)] at hres
        exact hres
      rw [hb, hfe i]
    rw [← h2, h1]
  change (f2LinComp (f2LinFromBasis e) f).fn (sp.pi.fn w) = w
  rw [hcomp]
  exact sp.mem_iota w ((f2Im_mem_iff f w).mpr hw)

/-- Direct-sum decomposition of `𝔽₂^n` via a subspace `P`: `P` and its complement `ker(π)`. -/
private def f2Proj {n : Nat} (P : F2Sub n) : F2Lin n n :=
  let sp := f2SubSplit P
  f2LinComp sp.pi sp.iota

private theorem f2Proj_mem {n : Nat} (P : F2Sub n) (v : F2Vec n) :
    P.mem ((f2Proj P).fn v) = true :=
  (f2SubSplit P).iota_mem _

private theorem f2Proj_eq_of_mem {n : Nat} (P : F2Sub n) (v : F2Vec n) (hv : P.mem v = true) :
    (f2Proj P).fn v = v :=
  (f2SubSplit P).mem_iota v hv

/-- Complement projection `id + proj_P` onto a complement of `P`. -/
private def f2CompProj {n : Nat} (P : F2Sub n) : F2Lin n n :=
  f2LinAdd (f2LinId n) (f2Proj P)

private theorem f2CompProj_of_mem {n : Nat} (P : F2Sub n) (v : F2Vec n) (hv : P.mem v = true) :
    (f2CompProj P).fn v = f2Zero n := by
  dsimp only [f2CompProj, f2LinAdd, f2LinId]
  rw [f2Proj_eq_of_mem P v hv, f2Add_self]

private theorem f2Proj_add_compProj {n : Nat} (P : F2Sub n) (v : F2Vec n) :
    f2Add ((f2Proj P).fn v) ((f2CompProj P).fn v) = v := by
  dsimp only [f2CompProj, f2LinAdd, f2LinId]
  rw [f2Add_comm v, ← f2Add_assoc, f2Add_self, f2Zero_add]

/-- Direct sum of two `𝔽₂`-vector spaces `𝔽₂^a ⊕ 𝔽₂^b ≅ 𝔽₂^(a + b)`. -/
private def f2Inl (a b : Nat) : F2Lin a (a + b) where
  fn u i := if h : i.val < a then u ⟨i.val, h⟩ else false
  map_zero := by funext i; dsimp only [f2Zero]; split <;> rfl
  map_add u v := by funext i; dsimp only [f2Add]; split <;> rfl

private def f2Inr (a b : Nat) : F2Lin b (a + b) where
  fn v i := if h : i.val < a then false else v ⟨i.val - a, by omega⟩
  map_zero := by funext i; dsimp only [f2Zero]; split <;> rfl
  map_add u v := by funext i; dsimp only [f2Add]; split <;> rfl

private def f2Fst (a b : Nat) : F2Lin (a + b) a where
  fn w i := w ⟨i.val, by omega⟩
  map_zero := rfl
  map_add _ _ := rfl

private def f2Snd (a b : Nat) : F2Lin (a + b) b where
  fn w i := w ⟨a + i.val, by omega⟩
  map_zero := rfl
  map_add _ _ := rfl

/-- Exactness of a pair of `𝔽₂`-linear maps `a -f→ b -g→ c`. -/
private def F2Exact {a b c : Nat} (f : F2Lin a b) (g : F2Lin b c) : Prop :=
  ∀ y : F2Vec b, g.fn y = f2Zero c ↔ ∃ x : F2Vec a, f.fn x = y

/-- Standard `AddCat` of `ℤ/2`-graded finite-dimensional `𝔽₂`-vector spaces. -/
private def f2LinAbGrp (n m : Nat) : AbGrp where
  Carrier := F2Lin n m
  zero := f2LinZero n m
  add := f2LinAdd
  neg f := f
  add_assoc _ _ _ := F2Lin.ext fun _ => f2Add_assoc _ _ _
  add_comm _ _ := F2Lin.ext fun _ => f2Add_comm _ _
  zero_add _ := F2Lin.ext fun _ => f2Zero_add _
  neg_add_cancel _ := F2Lin.ext fun _ => f2Add_self _

private def z2F2AddCat : AddCat where
  Obj := Nat × Nat
  Hom X Y :=
    { Carrier := F2Lin X.1 Y.1 × F2Lin X.2 Y.2
      zero := (f2LinZero X.1 Y.1, f2LinZero X.2 Y.2)
      add f g := (f2LinAdd f.1 g.1, f2LinAdd f.2 g.2)
      neg f := f
      add_assoc f g h := Prod.ext ((f2LinAbGrp _ _).add_assoc _ _ _) ((f2LinAbGrp _ _).add_assoc _ _ _)
      add_comm f g := Prod.ext ((f2LinAbGrp _ _).add_comm _ _) ((f2LinAbGrp _ _).add_comm _ _)
      zero_add f := Prod.ext ((f2LinAbGrp _ _).zero_add _) ((f2LinAbGrp _ _).zero_add _)
      neg_add_cancel f := Prod.ext ((f2LinAbGrp _ _).neg_add_cancel _) ((f2LinAbGrp _ _).neg_add_cancel _) }
  id X := (f2LinId X.1, f2LinId X.2)
  comp f g := (f2LinComp f.1 g.1, f2LinComp f.2 g.2)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  comp_add_left f₁ f₂ g := Prod.ext (F2Lin.ext fun v => g.1.map_add _ _) (F2Lin.ext fun v => g.2.map_add _ _)
  comp_add_right _ _ _ := rfl
  zeroObj := (0, 0)
  hom_from_zero f := Prod.ext
    (F2Lin.ext fun v => by rw [f2Vec_zero_eq v, f.1.map_zero]; rfl)
    (F2Lin.ext fun v => by rw [f2Vec_zero_eq v, f.2.map_zero]; rfl)
  hom_to_zero f := Prod.ext
    (F2Lin.ext fun v => f2Vec_zero_eq _)
    (F2Lin.ext fun v => f2Vec_zero_eq _)

private def z2F2Shift : AddAuto z2F2AddCat where
  obj X := (X.2, X.1)
  invObj X := (X.2, X.1)
  obj_invObj _ := rfl
  invObj_obj _ := rfl
  map f := (f.2, f.1)
  invMap f := (f.2, f.1)
  map_invMap _ := rfl
  invMap_map _ := rfl
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

/-- Distinguished triangles in `z2F2AddCat`: exact `6`-cycles. -/
private def z2F2DistTri {X Y Z : z2F2AddCat.Obj}
    (f : (z2F2AddCat.Hom X Y).Carrier) (g : (z2F2AddCat.Hom Y Z).Carrier)
    (h : (z2F2AddCat.Hom Z (z2F2Shift.obj X)).Carrier) : Prop :=
  F2Exact f.1 g.1 ∧ F2Exact g.1 h.1 ∧ F2Exact h.1 f.2 ∧
  F2Exact f.2 g.2 ∧ F2Exact g.2 h.2 ∧ F2Exact h.2 f.1

private theorem z2F2_tr1_cone {X Y : z2F2AddCat.Obj} (f : (z2F2AddCat.Hom X Y).Carrier) :
    ∃ (Z : z2F2AddCat.Obj) (g : (z2F2AddCat.Hom Y Z).Carrier)
      (h : (z2F2AddCat.Hom Z (z2F2Shift.obj X)).Carrier),
      z2F2DistTri f g h := by
  let spK0 := f2SubSplit (f2Ker f.1)
  let spK1 := f2SubSplit (f2Ker f.2)
  let spC0 := f2SubSplit (f2Ker (f2SubSplit (f2Im f.1)).pi)
  let spC1 := f2SubSplit (f2Ker (f2SubSplit (f2Im f.2)).pi)
  let Z : z2F2AddCat.Obj := (spC0.dim + spK1.dim, spC1.dim + spK0.dim)
  let g0 : F2Lin Y.1 (spC0.dim + spK1.dim) :=
    f2LinComp (f2LinComp (f2CompProj (f2Im f.1)) spC0.pi) (f2Inl spC0.dim spK1.dim)
  let g1 : F2Lin Y.2 (spC1.dim + spK0.dim) :=
    f2LinComp (f2LinComp (f2CompProj (f2Im f.2)) spC1.pi) (f2Inl spC1.dim spK0.dim)
  let h0 : F2Lin (spC0.dim + spK1.dim) X.2 :=
    f2LinComp (f2Snd spC0.dim spK1.dim) spK1.iota
  let h1 : F2Lin (spC1.dim + spK0.dim) X.1 :=
    f2LinComp (f2Snd spC1.dim spK0.dim) spK0.iota
  have hex_fg : ∀ {a b : Nat} (φ : F2Lin a b) (k : Nat),
      let spC := f2SubSplit (f2Ker (f2SubSplit (f2Im φ)).pi)
      F2Exact φ (f2LinComp (f2LinComp (f2CompProj (f2Im φ)) spC.pi) (f2Inl spC.dim k)) := by
    intro a b φ k spC y
    have hcomp_ker : (f2Ker (f2SubSplit (f2Im φ)).pi).mem ((f2CompProj (f2Im φ)).fn y) = true := by
      dsimp only [f2Ker]
      rw [f2VecEq_true]
      dsimp only [f2CompProj, f2LinAdd, f2LinId, f2Proj, f2LinComp]
      rw [(f2SubSplit (f2Im φ)).pi.map_add, (f2SubSplit (f2Im φ)).pi_iota, f2Add_self]
    constructor
    · intro hy
      have hpi0 : spC.pi.fn ((f2CompProj (f2Im φ)).fn y) = f2Zero spC.dim := by
        funext i
        have hi := congrFun hy ⟨i.val, by omega⟩
        dsimp only [f2LinComp, f2Inl, f2Zero] at hi
        rw [dif_pos i.isLt] at hi
        exact hi
      have hcp0 : (f2CompProj (f2Im φ)).fn y = f2Zero b := by
        rw [← spC.mem_iota _ hcomp_ker, hpi0, spC.iota.map_zero]
      have hy_eq : (f2Proj (f2Im φ)).fn y = y := by
        have hsum := f2Proj_add_compProj (f2Im φ) y
        rw [hcp0, f2Add_comm _ (f2Zero _), f2Zero_add] at hsum
        exact hsum
      have hmem : (f2Im φ).mem y = true := by
        rw [← hy_eq]; exact f2Proj_mem (f2Im φ) y
      exact (f2Im_mem_iff φ y).mp hmem
    · rintro ⟨x, rfl⟩
      have hmem : (f2Im φ).mem (φ.fn x) = true := (f2Im_mem_iff φ _).mpr ⟨x, rfl⟩
      dsimp only [f2LinComp]
      rw [f2CompProj_of_mem (f2Im φ) _ hmem, spC.pi.map_zero, (f2Inl spC.dim k).map_zero]
  have hex_gh : ∀ {a b a' b' : Nat} (φ : F2Lin a b) (ψ : F2Lin a' b'),
      let spC := f2SubSplit (f2Ker (f2SubSplit (f2Im φ)).pi)
      let spK := f2SubSplit (f2Ker ψ)
      F2Exact (f2LinComp (f2LinComp (f2CompProj (f2Im φ)) spC.pi) (f2Inl spC.dim spK.dim))
              (f2LinComp (f2Snd spC.dim spK.dim) spK.iota) := by
    intro a b a' b' φ ψ spC spK z
    constructor
    · intro hz
      have hsnd0 : (f2Snd spC.dim spK.dim).fn z = f2Zero spK.dim := by
        have h1 := congrArg spK.pi.fn hz
        dsimp only [f2LinComp] at h1
        rw [spK.pi_iota, spK.pi.map_zero] at h1
        exact h1
      let y : F2Vec b := spC.iota.fn ((f2Fst spC.dim spK.dim).fn z)
      have hy_ker : (f2SubSplit (f2Im φ)).pi.fn y = f2Zero _ :=
        (f2VecEq_true _ _).mp (spC.iota_mem _)
      have hy_cp : (f2CompProj (f2Im φ)).fn y = y := by
        dsimp only [f2CompProj, f2LinAdd, f2LinId, f2Proj, f2LinComp]
        rw [hy_ker, (f2SubSplit (f2Im φ)).iota.map_zero, f2Add_comm _ (f2Zero _), f2Zero_add]
      refine ⟨y, ?_⟩
      funext i
      dsimp only [f2LinComp, f2Inl]
      rw [hy_cp, spC.pi_iota]
      split
      · rename_i hlt; rfl
      · rename_i hge
        have hidx : spC.dim + (i.val - spC.dim) = i.val := by omega
        have h0 := congrFun hsnd0 ⟨i.val - spC.dim, by omega⟩
        dsimp only [f2Snd, f2Zero] at h0
        have heq : (⟨spC.dim + (i.val - spC.dim), by omega⟩ : Fin (spC.dim + spK.dim)) = i :=
          Fin.ext hidx
        rw [heq] at h0
        exact h0.symm
    · rintro ⟨y, rfl⟩
      dsimp only [f2LinComp]
      have hsnd0 : (f2Snd spC.dim spK.dim).fn ((f2Inl spC.dim spK.dim).fn (spC.pi.fn ((f2CompProj (f2Im φ)).fn y))) = f2Zero spK.dim := by
        funext i
        dsimp only [f2Snd, f2Inl, f2Zero]
        rw [dif_neg (by omega)]
      rw [hsnd0, spK.iota.map_zero]
  have hex_hf : ∀ {a' b' : Nat} (c : Nat) (ψ : F2Lin a' b'),
      let spK := f2SubSplit (f2Ker ψ)
      F2Exact (f2LinComp (f2Snd c spK.dim) spK.iota) ψ := by
    intro a' b' c ψ spK x
    constructor
    · intro hx
      have hmem : (f2Ker ψ).mem x = true := (f2VecEq_true _ _).mpr hx
      refine ⟨(f2Inr c spK.dim).fn (spK.pi.fn x), ?_⟩
      dsimp only [f2LinComp]
      have hsnd : (f2Snd c spK.dim).fn ((f2Inr c spK.dim).fn (spK.pi.fn x)) = spK.pi.fn x := by
        funext i
        dsimp only [f2Snd, f2Inr]
        rw [dif_neg (by omega)]
        congr 1; exact Fin.ext (Nat.add_sub_cancel_left c i.val)
      rw [hsnd]
      exact spK.mem_iota x hmem
    · rintro ⟨z, rfl⟩
      exact (f2VecEq_true _ _).mp (spK.iota_mem _)
  exact ⟨Z, (g0, g1), (h0, h1),
    hex_fg f.1 spK1.dim, hex_gh f.1 f.2, hex_hf spC0.dim f.2,
    hex_fg f.2 spK0.dim, hex_gh f.2 f.1, hex_hf spC1.dim f.1⟩

private theorem z2F2_tr3 {X Y Z X' Y' Z' : z2F2AddCat.Obj}
    {f : (z2F2AddCat.Hom X Y).Carrier} {g : (z2F2AddCat.Hom Y Z).Carrier}
    {h : (z2F2AddCat.Hom Z (z2F2Shift.obj X)).Carrier}
    {f' : (z2F2AddCat.Hom X' Y').Carrier} {g' : (z2F2AddCat.Hom Y' Z').Carrier}
    {h' : (z2F2AddCat.Hom Z' (z2F2Shift.obj X')).Carrier}
    (phi : (z2F2AddCat.Hom X X').Carrier) (psi : (z2F2AddCat.Hom Y Y').Carrier)
    (hT : z2F2DistTri f g h) (hT' : z2F2DistTri f' g' h')
    (hsq : z2F2AddCat.comp f psi = z2F2AddCat.comp phi f') :
    ∃ chi : (z2F2AddCat.Hom Z Z').Carrier,
      z2F2AddCat.comp g chi = z2F2AddCat.comp psi g' ∧
      z2F2AddCat.comp h (z2F2Shift.map phi) = z2F2AddCat.comp chi h' := by
  have hsq1 : f2LinComp f.1 psi.1 = f2LinComp phi.1 f'.1 := congrArg Prod.fst hsq
  have hsq2 : f2LinComp f.2 psi.2 = f2LinComp phi.2 f'.2 := congrArg Prod.snd hsq
  let liftOne' : ∀ {x y z x1 y1 x' y' z' x1' y1' : Nat}
      (f₀ : F2Lin x y) (g₀ : F2Lin y z) (h₀ : F2Lin z x1) (f₁ : F2Lin x1 y1)
      (f₀' : F2Lin x' y') (g₀' : F2Lin y' z') (h₀' : F2Lin z' x1') (f₁' : F2Lin x1' y1')
      (φ₀ : F2Lin x x') (ψ₀ : F2Lin y y') (φ₁ : F2Lin x1 x1') (ψ₁ : F2Lin y1 y1'),
      F2Exact f₀ g₀ → F2Exact g₀ h₀ → F2Exact h₀ f₁ →
      F2Exact f₀' g₀' → F2Exact g₀' h₀' → F2Exact h₀' f₁' →
      f2LinComp f₀ ψ₀ = f2LinComp φ₀ f₀' →
      f2LinComp f₁ ψ₁ = f2LinComp φ₁ f₁' →
      ∃ χ : F2Lin z z', f2LinComp g₀ χ = f2LinComp ψ₀ g₀' ∧ f2LinComp h₀ φ₁ = f2LinComp χ h₀' := by
    intro x y z x1 y1 x' y' z' x1' y1' f₀ g₀ h₀ f₁ f₀' g₀' h₀' f₁' φ₀ ψ₀ φ₁ ψ₁
      hfg hgh hhf hfg' hgh' hhf' hs0 hs1
    let P := f2Im g₀
    let chi1 := f2LinComp (f2LinComp (f2Proj P) (f2Section g₀)) (f2LinComp ψ₀ g₀')
    let chi2 := f2LinComp (f2LinComp (f2CompProj P) h₀) (f2LinComp φ₁ (f2Section h₀'))
    refine ⟨f2LinAdd chi1 chi2, F2Lin.ext fun v => ?_, F2Lin.ext fun w => ?_⟩
    · have hmem : P.mem (g₀.fn v) = true := (f2Im_mem_iff g₀ _).mpr ⟨v, rfl⟩
      dsimp only [chi1, chi2, f2LinAdd, f2LinComp]
      rw [f2Proj_eq_of_mem P _ hmem, f2CompProj_of_mem P _ hmem,
          h₀.map_zero, φ₁.map_zero, (f2Section h₀').map_zero, f2Add_comm _ (f2Zero _), f2Zero_add]
      have hgv : g₀.fn ((f2Section g₀).fn (g₀.fn v)) = g₀.fn v := f2Section_spec g₀ (g₀.fn v) ⟨v, rfl⟩
      have hdiff : g₀.fn (f2Add ((f2Section g₀).fn (g₀.fn v)) v) = f2Zero z := by
        rw [g₀.map_add, hgv, f2Add_self]
      rcases (hfg _).mp hdiff with ⟨u, hu⟩
      have hg'diff : g₀'.fn (ψ₀.fn (f2Add ((f2Section g₀).fn (g₀.fn v)) v)) = f2Zero z' := by
        rw [← hu]
        have hsq_u := congrArg (fun m : F2Lin x y' => m.fn u) hs0
        dsimp only [f2LinComp] at hsq_u
        rw [hsq_u]
        exact (hfg' _).mpr ⟨φ₀.fn u, rfl⟩
      rw [ψ₀.map_add, g₀'.map_add] at hg'diff
      have heq := congrArg (f2Add (g₀'.fn (ψ₀.fn v))) hg'diff
      rw [f2Add_comm (g₀'.fn (ψ₀.fn v)), f2Add_assoc, f2Add_self, f2Add_comm _ (f2Zero _),
          f2Zero_add, f2Add_comm _ (f2Zero _), f2Zero_add] at heq
      exact heq
    · dsimp only [chi1, chi2, f2LinAdd, f2LinComp]
      rw [h₀'.map_add]
      have hh'1 : h₀'.fn (g₀'.fn (ψ₀.fn ((f2Section g₀).fn ((f2Proj P).fn w)))) = f2Zero x1' := (hgh' _).mpr ⟨_, rfl⟩
      rw [hh'1, f2Zero_add]
      have hcomp_eq : h₀.fn ((f2CompProj P).fn w) = h₀.fn w := by
        have hp_im : ∃ v, g₀.fn v = (f2Proj P).fn w := (f2Im_mem_iff g₀ _).mp (f2Proj_mem P w)
        have hhp0 : h₀.fn ((f2Proj P).fn w) = f2Zero x1 := (hgh _).mpr hp_im
        have hsum := congrArg h₀.fn (f2Proj_add_compProj P w)
        rw [h₀.map_add, hhp0, f2Zero_add] at hsum
        exact hsum
      rw [hcomp_eq]
      have him : ∃ z0, h₀'.fn z0 = φ₁.fn (h₀.fn w) := by
        apply (hhf' _).mp
        have hsq_hw := congrArg (fun m : F2Lin x1 y1' => m.fn (h₀.fn w)) hs1
        dsimp only [f2LinComp] at hsq_hw
        rw [← hsq_hw]
        have hf1hw : f₁.fn (h₀.fn w) = f2Zero y1 := (hhf _).mpr ⟨w, rfl⟩
        rw [hf1hw, ψ₁.map_zero]
      exact (f2Section_spec h₀' (φ₁.fn (h₀.fn w)) him).symm
  rcases liftOne' f.1 g.1 h.1 f.2 f'.1 g'.1 h'.1 f'.2 phi.1 psi.1 phi.2 psi.2
    hT.1 hT.2.1 hT.2.2.1 hT'.1 hT'.2.1 hT'.2.2.1 hsq1 hsq2 with ⟨chi1, hc1a, hc1b⟩
  rcases liftOne' f.2 g.2 h.2 f.1 f'.2 g'.2 h'.2 f'.1 phi.2 psi.2 phi.1 psi.1
    hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2 hT'.2.2.2.1 hT'.2.2.2.2.1 hT'.2.2.2.2.2 hsq2 hsq1 with ⟨chi2, hc2a, hc2b⟩
  exact ⟨(chi1, chi2), Prod.ext hc1a hc2a, Prod.ext hc1b hc2b⟩

/-- Single-grading octahedral lemma (Ker-Coker 6-term exact sequence for `𝔽₂`-linear maps). -/
private theorem z2F2_tr4 {X Y Z U V W : z2F2AddCat.Obj}
    {f : (z2F2AddCat.Hom X Y).Carrier} {g : (z2F2AddCat.Hom Y Z).Carrier}
    {u₁ : (z2F2AddCat.Hom Y U).Carrier} {v₁ : (z2F2AddCat.Hom U (z2F2Shift.obj X)).Carrier}
    {u₂ : (z2F2AddCat.Hom Z V).Carrier} {v₂ : (z2F2AddCat.Hom V (z2F2Shift.obj X)).Carrier}
    {u₃ : (z2F2AddCat.Hom Z W).Carrier} {v₃ : (z2F2AddCat.Hom W (z2F2Shift.obj Y)).Carrier}
    (hT1 : z2F2DistTri f u₁ v₁)
    (hT2 : z2F2DistTri (z2F2AddCat.comp f g) u₂ v₂)
    (hT3 : z2F2DistTri g u₃ v₃) :
    ∃ (p : (z2F2AddCat.Hom U V).Carrier) (q : (z2F2AddCat.Hom V W).Carrier),
      z2F2DistTri p q (z2F2AddCat.comp v₃ (z2F2Shift.map u₁)) ∧
      z2F2AddCat.comp u₁ p = z2F2AddCat.comp g u₂ ∧
      z2F2AddCat.comp p v₂ = v₁ ∧
      z2F2AddCat.comp u₂ q = u₃ ∧
      z2F2AddCat.comp q v₃ = z2F2AddCat.comp v₂ (z2F2Shift.map f) := by
  let octHalf : ∀ {x y z u v w x' y' z' u' : Nat}
      (f₀ : F2Lin x y) (g₀ : F2Lin y z) (u₁₀ : F2Lin y u) (v₁₀ : F2Lin u x')
      (u₂₀ : F2Lin z v) (v₂₀ : F2Lin v x') (u₃₀ : F2Lin z w) (v₃₀ : F2Lin w y')
      (f₁ : F2Lin x' y') (g₁ : F2Lin y' z') (u₁₁ : F2Lin y' u'),
      F2Exact f₀ u₁₀ → F2Exact u₁₀ v₁₀ → F2Exact v₁₀ f₁ →
      F2Exact (f2LinComp f₀ g₀) u₂₀ → F2Exact u₂₀ v₂₀ → F2Exact v₂₀ (f2LinComp f₁ g₁) →
      F2Exact g₀ u₃₀ → F2Exact u₃₀ v₃₀ → F2Exact v₃₀ g₁ →
      F2Exact f₁ u₁₁ →
      ∃ (p₀ : F2Lin u v) (q₀ : F2Lin v w),
        f2LinComp u₁₀ p₀ = f2LinComp g₀ u₂₀ ∧
        f2LinComp p₀ v₂₀ = v₁₀ ∧
        f2LinComp u₂₀ q₀ = u₃₀ ∧
        f2LinComp q₀ v₃₀ = f2LinComp v₂₀ f₁ ∧
        F2Exact p₀ q₀ ∧
        F2Exact q₀ (f2LinComp v₃₀ u₁₁) := by
    intro x y z u v w x' y' z' u' f₀ g₀ u₁₀ v₁₀ u₂₀ v₂₀ u₃₀ v₃₀ f₁ g₁ u₁₁
      h1a h1b h1c h2a h2b h2c h3a h3b h3c h1a'
    let P1 := f2Im u₁₀
    let P2 := f2Im u₂₀
    let sV2 := f2LinComp (f2Section v₂₀) (f2CompProj P2)
    let p₀ := f2LinAdd
      (f2LinComp (f2LinComp (f2Proj P1) (f2Section u₁₀)) (f2LinComp g₀ u₂₀))
      (f2LinComp (f2LinComp (f2CompProj P1) v₁₀) sV2)
    let q₀ := f2LinAdd
      (f2LinComp (f2LinComp (f2Proj P2) (f2Section u₂₀)) u₃₀)
      (f2LinComp (f2LinComp (f2CompProj P2) v₂₀) (f2LinComp f₁ (f2Section v₃₀)))
    have hsV2 : ∀ a : F2Vec x', (∃ b, v₂₀.fn b = a) → v₂₀.fn (sV2.fn a) = a := by
      intro a ha
      dsimp only [sV2, f2LinComp]
      have hproj0 : v₂₀.fn ((f2Proj P2).fn ((f2Section v₂₀).fn a)) = f2Zero x' :=
        (h2b _).mpr ((f2Im_mem_iff u₂₀ _).mp (f2Proj_mem P2 _))
      have hsum := congrArg v₂₀.fn (f2Proj_add_compProj P2 ((f2Section v₂₀).fn a))
      rw [v₂₀.map_add, hproj0, f2Zero_add] at hsum
      rw [hsum]
      exact f2Section_spec v₂₀ a ha
    have hp_u1 : f2LinComp u₁₀ p₀ = f2LinComp g₀ u₂₀ := by
      apply F2Lin.ext; intro y0
      have hmem : P1.mem (u₁₀.fn y0) = true := (f2Im_mem_iff u₁₀ _).mpr ⟨y0, rfl⟩
      dsimp only [p₀, f2LinAdd, f2LinComp]
      rw [f2Proj_eq_of_mem P1 _ hmem, f2CompProj_of_mem P1 _ hmem,
          v₁₀.map_zero, sV2.map_zero, f2Add_comm _ (f2Zero _), f2Zero_add]
      have hdiff : u₁₀.fn (f2Add ((f2Section u₁₀).fn (u₁₀.fn y0)) y0) = f2Zero u := by
        rw [u₁₀.map_add, f2Section_spec u₁₀ (u₁₀.fn y0) ⟨y0, rfl⟩, f2Add_self]
      rcases (h1a _).mp hdiff with ⟨x0, hx0⟩
      have hu2d : u₂₀.fn (g₀.fn (f2Add ((f2Section u₁₀).fn (u₁₀.fn y0)) y0)) = f2Zero v := by
        rw [← hx0]; exact (h2a _).mpr ⟨x0, rfl⟩
      rw [g₀.map_add, u₂₀.map_add] at hu2d
      have heq := congrArg (f2Add (u₂₀.fn (g₀.fn y0))) hu2d
      rw [f2Add_comm (u₂₀.fn (g₀.fn y0)), f2Add_assoc, f2Add_self, f2Add_comm _ (f2Zero _),
          f2Zero_add, f2Add_comm _ (f2Zero _), f2Zero_add] at heq
      exact heq
    have hp_v2 : f2LinComp p₀ v₂₀ = v₁₀ := by
      apply F2Lin.ext; intro u0
      dsimp only [p₀, f2LinAdd, f2LinComp]
      rw [v₂₀.map_add, (h2b _).mpr ⟨_, rfl⟩, f2Zero_add]
      have hcomp_v1 : v₁₀.fn ((f2CompProj P1).fn u0) = v₁₀.fn u0 := by
        have hp0 : v₁₀.fn ((f2Proj P1).fn u0) = f2Zero x' :=
          (h1b _).mpr ((f2Im_mem_iff u₁₀ _).mp (f2Proj_mem P1 u0))
        have hsum := congrArg v₁₀.fn (f2Proj_add_compProj P1 u0)
        rw [v₁₀.map_add, hp0, f2Zero_add] at hsum; exact hsum
      rw [hcomp_v1]
      apply hsV2
      apply (h2c _).mp
      dsimp only [f2LinComp]
      rw [(h1c _).mpr ⟨u0, rfl⟩, g₁.map_zero]
    have hq_u2 : f2LinComp u₂₀ q₀ = u₃₀ := by
      apply F2Lin.ext; intro z0
      have hmem : P2.mem (u₂₀.fn z0) = true := (f2Im_mem_iff u₂₀ _).mpr ⟨z0, rfl⟩
      dsimp only [q₀, f2LinAdd, f2LinComp]
      rw [f2Proj_eq_of_mem P2 _ hmem, f2CompProj_of_mem P2 _ hmem,
          v₂₀.map_zero, f₁.map_zero, (f2Section v₃₀).map_zero, f2Add_comm _ (f2Zero _), f2Zero_add]
      have hdiff : u₂₀.fn (f2Add ((f2Section u₂₀).fn (u₂₀.fn z0)) z0) = f2Zero v := by
        rw [u₂₀.map_add, f2Section_spec u₂₀ (u₂₀.fn z0) ⟨z0, rfl⟩, f2Add_self]
      rcases (h2a _).mp hdiff with ⟨x0, hx0⟩
      have hu3d : u₃₀.fn (f2Add ((f2Section u₂₀).fn (u₂₀.fn z0)) z0) = f2Zero w := by
        rw [← hx0]; exact (h3a _).mpr ⟨f₀.fn x0, rfl⟩
      rw [u₃₀.map_add] at hu3d
      have heq := congrArg (f2Add (u₃₀.fn z0)) hu3d
      rw [f2Add_comm (u₃₀.fn z0), f2Add_assoc, f2Add_self, f2Add_comm _ (f2Zero _),
          f2Zero_add, f2Add_comm _ (f2Zero _), f2Zero_add] at heq
      exact heq
    have hq_v3 : f2LinComp q₀ v₃₀ = f2LinComp v₂₀ f₁ := by
      apply F2Lin.ext; intro v0
      dsimp only [q₀, f2LinAdd, f2LinComp]
      rw [v₃₀.map_add, (h3b _).mpr ⟨_, rfl⟩, f2Zero_add]
      have hcomp_v2 : v₂₀.fn ((f2CompProj P2).fn v0) = v₂₀.fn v0 := by
        have hp0 : v₂₀.fn ((f2Proj P2).fn v0) = f2Zero x' :=
          (h2b _).mpr ((f2Im_mem_iff u₂₀ _).mp (f2Proj_mem P2 v0))
        have hsum := congrArg v₂₀.fn (f2Proj_add_compProj P2 v0)
        rw [v₂₀.map_add, hp0, f2Zero_add] at hsum; exact hsum
      rw [hcomp_v2]
      apply f2Section_spec v₃₀
      apply (h3c _).mp
      exact (h2c _).mpr ⟨v0, rfl⟩
    -- Exactness of `p₀, q₀`:
    have hex_pq : F2Exact p₀ q₀ := by
      intro v0
      constructor
      · intro hqv
        have hf1v2 : f₁.fn (v₂₀.fn v0) = f2Zero y' := by
          have h1 := congrArg (fun m : F2Lin v y' => m.fn v0) hq_v3
          dsimp only [f2LinComp] at h1
          rw [← h1, hqv, v₃₀.map_zero]
        rcases (h1c _).mp hf1v2 with ⟨u0, hu0⟩
        have hv2diff : v₂₀.fn (f2Add v0 (p₀.fn u0)) = f2Zero x' := by
          rw [v₂₀.map_add]
          have hpv : v₂₀.fn (p₀.fn u0) = v₁₀.fn u0 := congrArg (fun m : F2Lin u x' => m.fn u0) hp_v2
          rw [hpv, hu0, f2Add_self]
        rcases (h2b _).mp hv2diff with ⟨z0, hz0⟩
        have hu3z0 : u₃₀.fn z0 = f2Zero w := by
          have h1 : q₀.fn (u₂₀.fn z0) = u₃₀.fn z0 := congrArg (fun m : F2Lin z w => m.fn z0) hq_u2
          rw [← h1, hz0, q₀.map_add, hqv, f2Zero_add]
          -- Prove `q₀ (p₀ u0) = 0`!
          have hqp0 : q₀.fn (p₀.fn u0) = f2Zero w := by
            dsimp only [p₀, f2LinAdd, f2LinComp]
            rw [q₀.map_add]
            have hterm1 : q₀.fn (u₂₀.fn (g₀.fn ((f2Section u₁₀).fn ((f2Proj P1).fn u0)))) = f2Zero w := by
              have hq1' := congrArg (fun m : F2Lin z w => m.fn (g₀.fn ((f2Section u₁₀).fn ((f2Proj P1).fn u0)))) hq_u2
              dsimp only [f2LinComp] at hq1'
              rw [hq1']
              exact (h3a _).mpr ⟨_, rfl⟩
            rw [hterm1, f2Zero_add]
            -- Second term: `sV2 (v₁₀ ((f2CompProj P1) u0))` lies in `im(f2CompProj P2)`!
            let t := (f2Section v₂₀).fn (v₁₀.fn ((f2CompProj P1).fn u0))
            have ht_proj : (f2Proj P2).fn ((f2CompProj P2).fn t) = f2Zero v := by
              dsimp only [f2CompProj, f2LinAdd, f2LinId, f2Proj, f2LinComp]
              rw [(f2SubSplit P2).pi.map_add, (f2SubSplit P2).pi_iota, f2Add_self,
                  (f2SubSplit P2).iota.map_zero]
            have ht_comp : (f2CompProj P2).fn ((f2CompProj P2).fn t) = (f2CompProj P2).fn t := by
              change f2Add ((f2CompProj P2).fn t) ((f2Proj P2).fn ((f2CompProj P2).fn t)) = (f2CompProj P2).fn t
              rw [ht_proj, f2Add_comm _ (f2Zero _), f2Zero_add]
            have hv2_s : v₂₀.fn (sV2.fn (v₁₀.fn ((f2CompProj P1).fn u0))) =
                v₁₀.fn ((f2CompProj P1).fn u0) := by
              apply hsV2
              apply (h2c _).mp; dsimp only [f2LinComp]
              rw [(h1c _).mpr ⟨_, rfl⟩, g₁.map_zero]
            dsimp only [q₀, f2LinAdd, f2LinComp, sV2]
            rw [ht_proj, (f2Section u₂₀).map_zero, u₃₀.map_zero, f2Zero_add, ht_comp]
            change (f2Section v₃₀).fn (f₁.fn (v₂₀.fn (sV2.fn (v₁₀.fn ((f2CompProj P1).fn u0))))) = f2Zero w
            rw [hv2_s, (h1c _).mpr ⟨_, rfl⟩, (f2Section v₃₀).map_zero]
          exact hqp0
        rcases (h3a _).mp hu3z0 with ⟨y0, hy0⟩
        refine ⟨f2Add u0 (u₁₀.fn y0), ?_⟩
        rw [p₀.map_add]
        have hpu1 : p₀.fn (u₁₀.fn y0) = u₂₀.fn (g₀.fn y0) :=
          congrArg (fun m : F2Lin y v => m.fn y0) hp_u1
        rw [hpu1, hy0, hz0, f2Add_comm v0, ← f2Add_assoc, f2Add_self, f2Zero_add]
      · rintro ⟨u0, rfl⟩
        dsimp only [p₀, f2LinAdd, f2LinComp]
        rw [q₀.map_add]
        have hterm1 : q₀.fn (u₂₀.fn (g₀.fn ((f2Section u₁₀).fn ((f2Proj P1).fn u0)))) = f2Zero w := by
          have hq1' := congrArg (fun m : F2Lin z w => m.fn (g₀.fn ((f2Section u₁₀).fn ((f2Proj P1).fn u0)))) hq_u2
          dsimp only [f2LinComp] at hq1'
          rw [hq1']; exact (h3a _).mpr ⟨_, rfl⟩
        rw [hterm1, f2Zero_add]
        let t := (f2Section v₂₀).fn (v₁₀.fn ((f2CompProj P1).fn u0))
        have ht_proj : (f2Proj P2).fn ((f2CompProj P2).fn t) = f2Zero v := by
          dsimp only [f2CompProj, f2LinAdd, f2LinId, f2Proj, f2LinComp]
          rw [(f2SubSplit P2).pi.map_add, (f2SubSplit P2).pi_iota, f2Add_self,
              (f2SubSplit P2).iota.map_zero]
        have ht_comp : (f2CompProj P2).fn ((f2CompProj P2).fn t) = (f2CompProj P2).fn t := by
          change f2Add ((f2CompProj P2).fn t) ((f2Proj P2).fn ((f2CompProj P2).fn t)) = (f2CompProj P2).fn t
          rw [ht_proj, f2Add_comm _ (f2Zero _), f2Zero_add]
        have hv2_s : v₂₀.fn (sV2.fn (v₁₀.fn ((f2CompProj P1).fn u0))) =
            v₁₀.fn ((f2CompProj P1).fn u0) := by
          apply hsV2; apply (h2c _).mp; dsimp only [f2LinComp]
          rw [(h1c _).mpr ⟨_, rfl⟩, g₁.map_zero]
        dsimp only [q₀, f2LinAdd, f2LinComp, sV2]
        rw [ht_proj, (f2Section u₂₀).map_zero, u₃₀.map_zero, f2Zero_add, ht_comp]
        change (f2Section v₃₀).fn (f₁.fn (v₂₀.fn (sV2.fn (v₁₀.fn ((f2CompProj P1).fn u0))))) = f2Zero w
        rw [hv2_s, (h1c _).mpr ⟨_, rfl⟩, (f2Section v₃₀).map_zero]
    -- Exactness of `q₀, v₃₀ ∘ u₁₁`:
    have hex_qv : F2Exact q₀ (f2LinComp v₃₀ u₁₁) := by
      intro w0
      constructor
      · intro hw0
        dsimp only [f2LinComp] at hw0
        rcases (h1a' _).mp hw0 with ⟨x0', hx0'⟩
        have hg1f1 : g₁.fn (f₁.fn x0') = f2Zero z' := by
          rw [hx0']; exact (h3c _).mpr ⟨w0, rfl⟩
        rcases (h2c _).mp hg1f1 with ⟨v0, hv0⟩
        have hv3diff : v₃₀.fn (f2Add w0 (q₀.fn v0)) = f2Zero y' := by
          rw [v₃₀.map_add]
          have hqv3 : v₃₀.fn (q₀.fn v0) = f₁.fn (v₂₀.fn v0) :=
            congrArg (fun m : F2Lin v y' => m.fn v0) hq_v3
          rw [hqv3, hv0, hx0', f2Add_self]
        rcases (h3b _).mp hv3diff with ⟨z0, hz0⟩
        refine ⟨f2Add v0 (u₂₀.fn z0), ?_⟩
        rw [q₀.map_add]
        have hqu2 : q₀.fn (u₂₀.fn z0) = u₃₀.fn z0 :=
          congrArg (fun m : F2Lin z w => m.fn z0) hq_u2
        rw [hqu2, hz0, f2Add_comm w0, ← f2Add_assoc, f2Add_self, f2Zero_add]
      · rintro ⟨v0, rfl⟩
        dsimp only [f2LinComp]
        have hqv3 : v₃₀.fn (q₀.fn v0) = f₁.fn (v₂₀.fn v0) :=
          congrArg (fun m : F2Lin v y' => m.fn v0) hq_v3
        rw [hqv3]
        exact (h1a' _).mpr ⟨v₂₀.fn v0, rfl⟩
    exact ⟨p₀, q₀, hp_u1, hp_v2, hq_u2, hq_v3, hex_pq, hex_qv⟩
  rcases octHalf f.1 g.1 u₁.1 v₁.1 u₂.1 v₂.1 u₃.1 v₃.1 f.2 g.2 u₁.2
    hT1.1 hT1.2.1 hT1.2.2.1 hT2.1 hT2.2.1 hT2.2.2.1 hT3.1 hT3.2.1 hT3.2.2.1 hT1.2.2.2.1
    with ⟨p0, q0, hp0a, hp0b, hq0a, hq0b, hex0a, hex0b⟩
  rcases octHalf f.2 g.2 u₁.2 v₁.2 u₂.2 v₂.2 u₃.2 v₃.2 f.1 g.1 u₁.1
    hT1.2.2.2.1 hT1.2.2.2.2.1 hT1.2.2.2.2.2 hT2.2.2.2.1 hT2.2.2.2.2.1 hT2.2.2.2.2.2
    hT3.2.2.2.1 hT3.2.2.2.2.1 hT3.2.2.2.2.2 hT1.1
    with ⟨p1, q1, hp1a, hp1b, hq1a, hq1b, hex1a, hex1b⟩
  -- Finally, exactness of `v₃ ∘ S u₁, p` in both gradings!
  have hex_vp : ∀ {x y z u v w' x' : Nat}
      (f₀ : F2Lin x y) (g₀ : F2Lin y z) (u₁₀ : F2Lin y u) (v₁₀ : F2Lin u x')
      (u₂₀ : F2Lin z v) (v₂₀ : F2Lin v x') (v₃₀ : F2Lin w' y)
      (p₀ : F2Lin u v),
      F2Exact f₀ u₁₀ → F2Exact u₁₀ v₁₀ →
      F2Exact (f2LinComp f₀ g₀) u₂₀ → F2Exact u₂₀ v₂₀ →
      F2Exact v₃₀ g₀ →
      f2LinComp u₁₀ p₀ = f2LinComp g₀ u₂₀ →
      f2LinComp p₀ v₂₀ = v₁₀ →
      F2Exact (f2LinComp v₃₀ u₁₀) p₀ := by
    intro x y z u v w' x' f₀ g₀ u₁₀ v₁₀ u₂₀ v₂₀ v₃₀ p₀
      h1a h1b h2a _ h3c hp_u1 hp_v2 u0
    constructor
    · intro hpu
      have hv1u : v₁₀.fn u0 = f2Zero x' := by
        have h1 := congrArg (fun m : F2Lin u x' => m.fn u0) hp_v2
        dsimp only [f2LinComp] at h1
        rw [← h1, hpu, v₂₀.map_zero]
      rcases (h1b _).mp hv1u with ⟨y0, hy0⟩
      have hu2gy : u₂₀.fn (g₀.fn y0) = f2Zero v := by
        have h1 := congrArg (fun m : F2Lin y v => m.fn y0) hp_u1
        dsimp only [f2LinComp] at h1
        rw [← h1, hy0, hpu]
      rcases (h2a _).mp hu2gy with ⟨x0, hx0⟩
      have hgdiff : g₀.fn (f2Add y0 (f₀.fn x0)) = f2Zero z := by
        dsimp only [f2LinComp] at hx0
        rw [g₀.map_add, ← hx0, f2Add_self]
      rcases (h3c _).mp hgdiff with ⟨w0, hw0⟩
      refine ⟨w0, ?_⟩
      dsimp only [f2LinComp]
      rw [hw0, u₁₀.map_add, (h1a _).mpr ⟨x0, rfl⟩, f2Add_comm _ (f2Zero _), f2Zero_add, hy0]
    · rintro ⟨w0, rfl⟩
      dsimp only [f2LinComp]
      have h1 := congrArg (fun m : F2Lin y v => m.fn (v₃₀.fn w0)) hp_u1
      dsimp only [f2LinComp] at h1
      rw [h1, (h3c _).mpr ⟨w0, rfl⟩, u₂₀.map_zero]
  refine ⟨(p0, p1), (q0, q1),
    ⟨hex0a, hex0b,
     hex_vp f.2 g.2 u₁.2 v₁.2 u₂.2 v₂.2 v₃.1 p1
       hT1.2.2.2.1 hT1.2.2.2.2.1 hT2.2.2.2.1 hT2.2.2.2.2.1
       hT3.2.2.1 hp1a hp1b,
     hex1a, hex1b,
     hex_vp f.1 g.1 u₁.1 v₁.1 u₂.1 v₂.1 v₃.2 p0
       hT1.1 hT1.2.1 hT2.1 hT2.2.1 hT3.2.2.2.2.2 hp0a hp0b⟩,
    Prod.ext hp0a hp1a, Prod.ext hp0b hp1b, Prod.ext hq0a hq1a, Prod.ext hq0b hq1b⟩

private def z2F2TriCat : TriangulatedCat where
  C := z2F2AddCat
  S := z2F2Shift
  DistTri := z2F2DistTri
  tr1_id X :=
    ⟨fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => f2Vec_zero_eq _⟩,
     fun z => ⟨fun _ => ⟨f2Zero X.1, (f2Vec_zero_eq z).symm⟩, fun _ => rfl⟩,
     fun _ => ⟨fun hx => ⟨f2Zero 0, hx.symm⟩, fun ⟨_, h⟩ => h ▸ rfl⟩,
     fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => f2Vec_zero_eq _⟩,
     fun z => ⟨fun _ => ⟨f2Zero X.2, (f2Vec_zero_eq z).symm⟩, fun _ => rfl⟩,
     fun _ => ⟨fun hx => ⟨f2Zero 0, hx.symm⟩, fun ⟨_, h⟩ => h ▸ rfl⟩⟩
  tr1_cone := z2F2_tr1_cone
  tr2_rot h := ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.1⟩
  tr2_rot_inv h := ⟨h.2.2.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  tr3 := z2F2_tr3
  tr4 := z2F2_tr4

private theorem z2F2_deg0_cluster_tilting :
    IsClusterTilting2 z2F2TriCat (fun (X : Nat × Nat) => X.2 = 0) where
  zero_mem := rfl
  closed_sq _ h := h
  closed_inv_sq _ h := h
  orth := by
    intro (X : Nat × Nat) (Y : Nat × Nat) hX hY f
    rcases X with ⟨a, b⟩; rcases Y with ⟨c, d⟩
    dsimp only at hX hY; subst hX; subst hY
    exact Prod.ext
      (F2Lin.ext fun _ => f2Vec_zero_eq _)
      (F2Lin.ext fun v => by rw [f2Vec_zero_eq v, f.2.map_zero]; rfl)
  maximal := by
    intro (X : Nat × Nat) h
    rcases X with ⟨a, b⟩
    dsimp only
    cases b with
    | zero => rfl
    | succ b' =>
      have h0 := h (b' + 1, 0) rfl (f2LinZero a 0, f2LinId (b' + 1))
      have h1 := congrFun (congrArg (fun m : F2Lin (b' + 1) (b' + 1) => m.fn (fun _ => true))
        (congrArg Prod.snd h0)) ⟨0, Nat.zero_lt_succ b'⟩
      cases h1
  approx := by
    intro (Y : Nat × Nat)
    rcases Y with ⟨a, b⟩
    refine ⟨(a, 0), (b, 0), (f2LinId a, f2LinZero b 0), (f2LinZero a b, f2LinZero 0 0),
      (f2LinId b, f2LinZero 0 a), rfl, rfl, ?_⟩
    exact
      ⟨fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩,
       fun z => ⟨fun hz => ⟨f2Zero a, hz.symm⟩, fun ⟨_, h⟩ => h ▸ rfl⟩,
       fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => f2Vec_zero_eq _⟩,
       fun y => ⟨fun _ => ⟨f2Zero b, (f2Vec_zero_eq y).symm⟩, fun _ => f2Vec_zero_eq _⟩,
       fun z => ⟨fun _ => ⟨f2Zero 0, (f2Vec_zero_eq z).symm⟩, fun _ => rfl⟩,
       fun x => ⟨fun hx => ⟨f2Zero 0, hx.symm⟩, fun ⟨_, h⟩ => h ▸ rfl⟩⟩

private theorem part5_nonvacuous :
    (∃ (T : TriangulatedCat) (F : T.C.Obj → Prop) (X : T.C.Obj),
      IsClusterTilting2 T F ∧ F X ∧ T.C.id X ≠ (T.C.Hom X X).zero) ∧
    (∃ R : DualNumberRing, R.add R.x R.x ≠ R.zero) := by
  refine ⟨⟨z2F2TriCat, (fun (X : Nat × Nat) => X.2 = 0), (1, 0), z2F2_deg0_cluster_tilting, rfl, ?_⟩,
          ⟨f3DualRing, f3DualRing_two_x_ne_zero⟩⟩
  intro h
  have h1 := congrFun (congrArg (fun m : F2Lin 1 1 => m.fn (fun _ => true)) (congrArg Prod.fst h))
    ⟨0, Nat.zero_lt_one⟩
  cases h1

end OMA.P_mo_421416

theorem OMA.solution : type_of% @OMA.S_mo_421416.main :=
  ⟨OMA.P_mo_421416.part1_n3_cluster_tilting,
   fun T F hCT =>
     ⟨OMA.P_mo_421416.gko_triv_four_angle T F hCT,
      OMA.P_mo_421416.gko_complete_mor T F hCT,
      OMA.P_mo_421416.gko_rotate T F hCT,
      OMA.P_mo_421416.gko_mor_complete T F hCT,
      OMA.P_mo_421416.gko_exactness T F hCT⟩,
   OMA.P_mo_421416.part3_direct_summand_closed,
   ⟨OMA.P_mo_421416.part4a_n3_char2, OMA.P_mo_421416.part4b_n4_incompat⟩,
   OMA.P_mo_421416.part5_nonvacuous⟩
