import OMAStatements.S_mo_100636

/-!
# Proof of MO 100636 (Hodge numbers of a Calabi-Yau 3-fold via deformation theory)

Self-contained proof (zero extra imports beyond `OMAStatements.S_mo_100636`) of
all four parts of `OMA.S_mo_100636.main`:
- `part1a`, `part1b`: Canonical linear bijection `Coker(df) -> T^1_X` and
  invariance of `im(df)` under the Euler-sequence surjection `pi_E`;
- `part2`: Canonical linear bijection `H^1(X_tilde, T_{X_tilde}) -> ker(rho)`;
- `part3a`, `part3b`: Exact augmented-Jacobian rank-`< n` criterion at ODP
  (corank-1) singular points, both locally and globally on `ker(T^1 -> T^1_loc)`;
- `part4`: Concrete `F_3^2` witnesses for corank-1 equivalence and corank-2 sharpness.
-/

namespace OMA.S_mo_100636

/-! ### Elementary Field and Vector Space Lemmas -/

private theorem field_add_right_neg {K : Type} (F : FieldData K) (a : K) :
    F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem field_zero_mul {K : Type} (F : FieldData K) (a : K) :
    F.mul F.zero a = F.zero := by
  have h : F.add (F.mul F.zero a) (F.mul F.zero a) = F.mul F.zero a := by
    have h1 : F.mul a (F.add F.zero F.zero) = F.add (F.mul a F.zero) (F.mul a F.zero) :=
      F.left_distrib a F.zero F.zero
    rw [F.zero_add] at h1
    rw [F.mul_comm F.zero a]
    exact h1.symm
  have h2 := congrArg (fun x => F.add (F.neg (F.mul F.zero a)) x) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2

private theorem field_mul_zero {K : Type} (F : FieldData K) (a : K) :
    F.mul a F.zero = F.zero := by
  rw [F.mul_comm, field_zero_mul]

private theorem field_neg_mul {K : Type} (F : FieldData K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  have h : F.add (F.mul (F.neg a) b) (F.mul a b) = F.zero := by
    rw [F.mul_comm (F.neg a) b, F.mul_comm a b, ← F.left_distrib, F.add_left_neg, field_mul_zero]
  have h2 := congrArg (fun x => F.add x (F.neg (F.mul a b))) h
  rw [F.add_assoc, field_add_right_neg, F.add_zero, F.zero_add] at h2
  exact h2

private theorem vs_add_right_neg {K V : Type} {F : FieldData K} (VV : VSpace F V) (x : V) :
    VV.add x (VV.neg x) = VV.zero := by
  rw [VV.add_comm, VV.add_left_neg]

private theorem vs_neg_unique {K V : Type} {F : FieldData K} (VV : VSpace F V) {x y : V}
    (h : VV.add x y = VV.zero) : y = VV.neg x := by
  have h1 := congrArg (fun z => VV.add (VV.neg x) z) h
  rw [← VV.add_assoc, VV.add_left_neg, VV.zero_add, VV.add_zero] at h1
  exact h1

private theorem vs_neg_zero {K V : Type} {F : FieldData K} (VV : VSpace F V) :
    VV.neg VV.zero = VV.zero :=
  (vs_neg_unique VV (VV.zero_add VV.zero)).symm

private theorem vs_neg_add {K V : Type} {F : FieldData K} (VV : VSpace F V) (x y : V) :
    VV.neg (VV.add x y) = VV.add (VV.neg x) (VV.neg y) := by
  symm
  apply vs_neg_unique VV
  calc VV.add (VV.add x y) (VV.add (VV.neg x) (VV.neg y))
      = VV.add (VV.add x (VV.neg x)) (VV.add y (VV.neg y)) := by
        rw [VV.add_assoc, ← VV.add_assoc y (VV.neg x), VV.add_comm y (VV.neg x),
            VV.add_assoc (VV.neg x) y, ← VV.add_assoc]
    _ = VV.zero := by rw [vs_add_right_neg, vs_add_right_neg, VV.zero_add]

private theorem vs_zero_smul {K V : Type} {F : FieldData K} (VV : VSpace F V) (x : V) :
    VV.smul F.zero x = VV.zero := by
  have h : VV.add (VV.smul F.zero x) (VV.smul F.zero x) = VV.smul F.zero x := by
    rw [← VV.add_smul, F.zero_add]
  have h2 := congrArg (fun z => VV.add (VV.neg (VV.smul F.zero x)) z) h
  rw [← VV.add_assoc, VV.add_left_neg, VV.zero_add] at h2
  exact h2

private theorem vs_smul_zero {K V : Type} {F : FieldData K} (VV : VSpace F V) (a : K) :
    VV.smul a VV.zero = VV.zero := by
  have h : VV.add (VV.smul a VV.zero) (VV.smul a VV.zero) = VV.smul a VV.zero := by
    rw [← VV.smul_add, VV.zero_add]
  have h2 := congrArg (fun z => VV.add (VV.neg (VV.smul a VV.zero)) z) h
  rw [← VV.add_assoc, VV.add_left_neg, VV.zero_add] at h2
  exact h2

private theorem vs_smul_neg {K V : Type} {F : FieldData K} (VV : VSpace F V) (a : K) (x : V) :
    VV.smul a (VV.neg x) = VV.neg (VV.smul a x) := by
  apply vs_neg_unique VV
  rw [← VV.smul_add, vs_add_right_neg, vs_smul_zero]

private theorem vs_neg_smul {K V : Type} {F : FieldData K} (VV : VSpace F V) (a : K) (x : V) :
    VV.smul (F.neg a) x = VV.neg (VV.smul a x) := by
  apply vs_neg_unique VV
  rw [← VV.add_smul, field_add_right_neg, vs_zero_smul]

private theorem lin_map_zero {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} (f : LinMap VU VV) :
    f.toFun VU.zero = VV.zero := by
  have h : VV.add (f.toFun VU.zero) (f.toFun VU.zero) = f.toFun VU.zero := by
    rw [← f.map_add, VU.zero_add]
  have h2 := congrArg (fun z => VV.add (VV.neg (f.toFun VU.zero)) z) h
  rw [← VV.add_assoc, VV.add_left_neg, VV.zero_add] at h2
  exact h2

private theorem lin_map_neg {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} (f : LinMap VU VV) (u : U) :
    f.toFun (VU.neg u) = VV.neg (f.toFun u) := by
  apply vs_neg_unique VV
  rw [← f.map_add, vs_add_right_neg, lin_map_zero]

private theorem func_map_zero {K V : Type} {F : FieldData K}
    {VV : VSpace F V} (lam : LinFunc VV) :
    lam.toFun VV.zero = F.zero := by
  have h : F.add (lam.toFun VV.zero) (lam.toFun VV.zero) = lam.toFun VV.zero := by
    rw [← lam.map_add, VV.zero_add]
  have h2 := congrArg (fun z => F.add (F.neg (lam.toFun VV.zero)) z) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2

private theorem func_map_neg {K V : Type} {F : FieldData K}
    {VV : VSpace F V} (lam : LinFunc VV) (v : V) :
    lam.toFun (VV.neg v) = F.neg (lam.toFun v) := by
  have h : F.add (lam.toFun v) (lam.toFun (VV.neg v)) = F.zero := by
    rw [← lam.map_add, vs_add_right_neg, func_map_zero]
  have h2 := congrArg (fun z => F.add (F.neg (lam.toFun v)) z) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, F.add_zero] at h2
  exact h2

/-! ### Part 1: Cokernel Vector Space and Jacobian Quotient Isomorphism -/

private theorem cokerRel_add_left {K A B : Type} {F : FieldData K}
    {VA : VSpace F A} {VB : VSpace F B} (df : LinMap VA VB)
    {x₁ x₂ : B} (y : B) (h : CokerRel df x₁ x₂) :
    CokerRel df (VB.add x₁ y) (VB.add x₂ y) := by
  rcases h with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [ha, vs_neg_add, VB.add_assoc, ← VB.add_assoc y (VB.neg x₂), VB.add_comm y (VB.neg x₂),
      VB.add_assoc (VB.neg x₂) y, vs_add_right_neg, VB.add_zero]

private theorem cokerRel_add_right {K A B : Type} {F : FieldData K}
    {VA : VSpace F A} {VB : VSpace F B} (df : LinMap VA VB)
    (x : B) {y₁ y₂ : B} (h : CokerRel df y₁ y₂) :
    CokerRel df (VB.add x y₁) (VB.add x y₂) := by
  rw [VB.add_comm x y₁, VB.add_comm x y₂]
  exact cokerRel_add_left df x h

private theorem cokerRel_neg {K A B : Type} {F : FieldData K}
    {VA : VSpace F A} {VB : VSpace F B} (df : LinMap VA VB)
    {x₁ x₂ : B} (h : CokerRel df x₁ x₂) :
    CokerRel df (VB.neg x₁) (VB.neg x₂) := by
  rcases h with ⟨a, ha⟩
  refine ⟨VA.neg a, ?_⟩
  rw [lin_map_neg, ha, vs_neg_add]

private theorem cokerRel_smul {K A B : Type} {F : FieldData K}
    {VA : VSpace F A} {VB : VSpace F B} (df : LinMap VA VB)
    (c : K) {x₁ x₂ : B} (h : CokerRel df x₁ x₂) :
    CokerRel df (VB.smul c x₁) (VB.smul c x₂) := by
  rcases h with ⟨a, ha⟩
  refine ⟨VA.smul c a, ?_⟩
  rw [df.map_smul, ha, VB.smul_add, vs_smul_neg]

private def cokerVSpace {K A B : Type} {F : FieldData K}
    {VA : VSpace F A} {VB : VSpace F B} (df : LinMap VA VB) : VSpace F (Coker df) where
  zero := Quot.mk (CokerRel df) VB.zero
  add := fun q₁ q₂ =>
    Quot.lift
      (fun x => Quot.lift (fun y => Quot.mk (CokerRel df) (VB.add x y))
        (fun _ _ h => Quot.sound (cokerRel_add_right df x h)) q₂)
      (fun _ _ h => by
        induction q₂ using Quot.ind with
        | _ y => exact Quot.sound (cokerRel_add_left df y h))
      q₁
  neg := Quot.lift (fun x => Quot.mk (CokerRel df) (VB.neg x))
    (fun _ _ h => Quot.sound (cokerRel_neg df h))
  smul := fun c => Quot.lift (fun x => Quot.mk (CokerRel df) (VB.smul c x))
    (fun _ _ h => Quot.sound (cokerRel_smul df c h))
  add_assoc := fun q₁ q₂ q₃ => by
    induction q₁ using Quot.ind with
    | _ x =>
      induction q₂ using Quot.ind with
      | _ y =>
        induction q₃ using Quot.ind with
        | _ z => exact congrArg (Quot.mk (CokerRel df)) (VB.add_assoc x y z)
  zero_add := fun q => by
    induction q using Quot.ind with
    | _ x => exact congrArg (Quot.mk (CokerRel df)) (VB.zero_add x)
  add_zero := fun q => by
    induction q using Quot.ind with
    | _ x => exact congrArg (Quot.mk (CokerRel df)) (VB.add_zero x)
  add_left_neg := fun q => by
    induction q using Quot.ind with
    | _ x => exact congrArg (Quot.mk (CokerRel df)) (VB.add_left_neg x)
  add_comm := fun q₁ q₂ => by
    induction q₁ using Quot.ind with
    | _ x =>
      induction q₂ using Quot.ind with
      | _ y => exact congrArg (Quot.mk (CokerRel df)) (VB.add_comm x y)
  one_smul := fun q => by
    induction q using Quot.ind with
    | _ x => exact congrArg (Quot.mk (CokerRel df)) (VB.one_smul x)
  mul_smul := fun a b q => by
    induction q using Quot.ind with
    | _ x => exact congrArg (Quot.mk (CokerRel df)) (VB.mul_smul a b x)
  smul_add := fun a q₁ q₂ => by
    induction q₁ using Quot.ind with
    | _ x =>
      induction q₂ using Quot.ind with
      | _ y => exact congrArg (Quot.mk (CokerRel df)) (VB.smul_add a x y)
  add_smul := fun a b q => by
    induction q using Quot.ind with
    | _ x => exact congrArg (Quot.mk (CokerRel df)) (VB.add_smul a b x)

theorem part1a {K A B T1 : Type} {F : FieldData K}
    {VA : VSpace F A} {VB : VSpace F B} {VT : VSpace F T1}
    (df : LinMap VA VB) (delta : LinMap VB VT)
    (hSurj : Function.Surjective delta.toFun)
    (hExact : ∀ b, InKer delta b ↔ InIm df b) :
    ∃ (VC : VSpace F (Coker df)) (φ : LinMap VC VT),
      IsLinBij φ ∧ ∀ b, φ.toFun (Quot.mk (CokerRel df) b) = delta.toFun b := by
  let VC := cokerVSpace df
  have hwd : ∀ b₁ b₂, CokerRel df b₁ b₂ → delta.toFun b₁ = delta.toFun b₂ := by
    intro b₁ b₂ hrel
    have hker : InKer delta (VB.add b₁ (VB.neg b₂)) := (hExact _).2 hrel
    dsimp [InKer] at hker
    rw [delta.map_add, lin_map_neg] at hker
    have h1 := congrArg (fun t => VT.add t (delta.toFun b₂)) hker
    rw [VT.add_assoc, VT.add_left_neg, VT.add_zero, VT.zero_add] at h1
    exact h1
  let φ : LinMap VC VT := {
    toFun := Quot.lift delta.toFun hwd
    map_add := fun q₁ q₂ => by
      induction q₁ using Quot.ind with
      | _ x =>
        induction q₂ using Quot.ind with
        | _ y => exact delta.map_add x y
    map_smul := fun a q => by
      induction q using Quot.ind with
      | _ x => exact delta.map_smul a x
  }
  refine ⟨VC, φ, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro q₁ q₂ heq
    induction q₁ using Quot.ind with
    | _ b₁ =>
      induction q₂ using Quot.ind with
      | _ b₂ =>
        have hker : InKer delta (VB.add b₁ (VB.neg b₂)) := by
          dsimp [InKer]
          rw [delta.map_add, lin_map_neg, heq, vs_add_right_neg]
        exact Quot.sound ((hExact _).1 hker)
  · intro t
    rcases hSurj t with ⟨b, hb⟩
    exact ⟨Quot.mk (CokerRel df) b, hb⟩

theorem part1b {K E A B : Type} {F : FieldData K}
    {VE : VSpace F E} {VA : VSpace F A} {VB : VSpace F B}
    (piE : LinMap VE VA) (df : LinMap VA VB)
    (hSurj : Function.Surjective piE.toFun) (b : B) :
    InIm (compLin df piE) b ↔ InIm df b := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨piE.toFun e, he⟩
  · rintro ⟨a, ha⟩
    rcases hSurj a with ⟨e, rfl⟩
    exact ⟨e, ha⟩

/-! ### Part 2: Small-Resolution Deformations as `ker(T^1_X -> T^1_loc)` -/

private def kerVSpace {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} (rho : LinMap VU VV) : VSpace F (KerSub rho) where
  zero := ⟨VU.zero, lin_map_zero rho⟩
  add := fun x y => ⟨VU.add x.val y.val, by
    dsimp [InKer]
    rw [rho.map_add, x.property, y.property, VV.zero_add]⟩
  neg := fun x => ⟨VU.neg x.val, by
    dsimp [InKer]
    rw [lin_map_neg, x.property, vs_neg_zero]⟩
  smul := fun a x => ⟨VU.smul a x.val, by
    dsimp [InKer]
    rw [rho.map_smul, x.property, vs_smul_zero]⟩
  add_assoc := fun x y z => Subtype.ext (VU.add_assoc x.val y.val z.val)
  zero_add := fun x => Subtype.ext (VU.zero_add x.val)
  add_zero := fun x => Subtype.ext (VU.add_zero x.val)
  add_left_neg := fun x => Subtype.ext (VU.add_left_neg x.val)
  add_comm := fun x y => Subtype.ext (VU.add_comm x.val y.val)
  one_smul := fun x => Subtype.ext (VU.one_smul x.val)
  mul_smul := fun a b x => Subtype.ext (VU.mul_smul a b x.val)
  smul_add := fun a x y => Subtype.ext (VU.smul_add a x.val y.val)
  add_smul := fun a b x => Subtype.ext (VU.add_smul a b x.val)

theorem part2 {K H1X H1T T1 Tloc : Type} {F : FieldData K}
    {VHX : VSpace F H1X} {VHT : VSpace F H1T} {VT : VSpace F T1} {VL : VSpace F Tloc}
    (lerayInv : LinMap VHX VHT) (alpha : LinMap VHT VT) (rho : LinMap VT VL)
    (hLeray : IsLinBij lerayInv)
    (hAlphaInj : Function.Injective alpha.toFun)
    (hExact : ∀ t, InIm alpha t ↔ InKer rho t) :
    ∃ (VK : VSpace F (KerSub rho)) (ψ : LinMap VHX VK),
      IsLinBij ψ ∧ ∀ ξ, (ψ.toFun ξ).val = alpha.toFun (lerayInv.toFun ξ) := by
  let VK := kerVSpace rho
  let ψ : LinMap VHX VK := {
    toFun := fun ξ => ⟨alpha.toFun (lerayInv.toFun ξ), (hExact _).1 ⟨lerayInv.toFun ξ, rfl⟩⟩
    map_add := fun ξ₁ ξ₂ => Subtype.ext (by
      dsimp [VK, kerVSpace]
      rw [lerayInv.map_add, alpha.map_add])
    map_smul := fun a ξ => Subtype.ext (by
      dsimp [VK, kerVSpace]
      rw [lerayInv.map_smul, alpha.map_smul])
  }
  refine ⟨VK, ψ, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro ξ₁ ξ₂ heq
    have hval : alpha.toFun (lerayInv.toFun ξ₁) = alpha.toFun (lerayInv.toFun ξ₂) :=
      congrArg Subtype.val heq
    exact hLeray.1 (hAlphaInj hval)
  · intro y
    rcases (hExact y.val).2 y.property with ⟨η, hη⟩
    rcases hLeray.2 η with ⟨ξ, hξ⟩
    refine ⟨ξ, Subtype.ext ?_⟩
    dsimp [ψ]
    rw [hξ, hη]

/-! ### Part 3: Augmented Jacobian Rank-`< n` Criterion at ODP Nodes -/

theorem part3a {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V}
    (J : LinMap VU VV) (lam : LinFunc VV)
    (hC1 : HasCorankOne J lam) (v : V) :
    (InIm J v ↔ lam.toFun v = F.zero) ∧
    (InIm J v ↔ ¬ Function.Surjective (augMap J v)) := by
  refine ⟨hC1.2 v, ?_⟩
  constructor
  · rintro ⟨u₀, rfl⟩ hSurj
    rcases hC1.1 with ⟨v₀, hv₀⟩
    rcases hSurj v₀ with ⟨⟨u, t⟩, hEq⟩
    have him : InIm J v₀ := by
      refine ⟨VU.add u (VU.smul t u₀), ?_⟩
      rw [J.map_add, J.map_smul]
      exact hEq
    exact hv₀ ((hC1.2 v₀).1 him)
  · intro hNotSurj
    rw [hC1.2 v]
    apply Classical.byContradiction
    intro hne
    apply hNotSurj
    intro y
    let t := F.mul (lam.toFun y) (F.inv (lam.toFun v))
    let w := VV.add y (VV.neg (VV.smul t v))
    have hwLam : lam.toFun w = F.zero := by
      dsimp [w]
      rw [lam.map_add, func_map_neg, lam.map_smul]
      have ht : F.mul t (lam.toFun v) = lam.toFun y := by
        dsimp [t]
        rw [F.mul_assoc, F.mul_comm (F.inv (lam.toFun v)) (lam.toFun v),
            F.mul_inv_cancel (lam.toFun v) hne, F.mul_one]
      rw [ht, field_add_right_neg]
    rcases (hC1.2 w).2 hwLam with ⟨u, hu⟩
    refine ⟨(u, t), ?_⟩
    dsimp [augMap]
    rw [hu]
    dsimp [w]
    rw [VV.add_assoc, VV.add_left_neg, VV.add_zero]

theorem part3b {K A B I U V : Type} {F : FieldData K}
    {VA : VSpace F A} {VB : VSpace F B} {VU : VSpace F U} {VV : VSpace F V}
    (df : LinMap VA VB) (ev : I → LinMap VB VV)
    (J : I → LinMap VU VV) (lam : I → LinFunc VV)
    (hC1 : ∀ p, HasCorankOne (J p) (lam p))
    (hCompat : ∀ p a, InIm (J p) ((ev p).toFun (df.toFun a))) :
    ∃ rhoLoc : Coker df → (I → K),
      (∀ b p, rhoLoc (Quot.mk (CokerRel df) b) p = (lam p).toFun ((ev p).toFun b)) ∧
      ∀ b, (∀ p, rhoLoc (Quot.mk (CokerRel df) b) p = F.zero) ↔
        ∀ p, ¬ Function.Surjective (augMap (J p) ((ev p).toFun b)) := by
  have hwd : ∀ b₁ b₂, CokerRel df b₁ b₂ →
      (fun p => (lam p).toFun ((ev p).toFun b₁)) = (fun p => (lam p).toFun ((ev p).toFun b₂)) := by
    intro b₁ b₂ hrel
    funext p
    rcases hrel with ⟨a, ha⟩
    have him : InIm (J p) ((ev p).toFun (VB.add b₁ (VB.neg b₂))) := by
      rw [← ha]
      exact hCompat p a
    have hzero : (lam p).toFun ((ev p).toFun (VB.add b₁ (VB.neg b₂))) = F.zero :=
      ((hC1 p).2 _).1 him
    rw [(ev p).map_add, lin_map_neg, (lam p).map_add, func_map_neg] at hzero
    have h1 := congrArg (fun k => F.add k ((lam p).toFun ((ev p).toFun b₂))) hzero
    rw [F.add_assoc, F.add_left_neg, F.add_zero, F.zero_add] at h1
    exact h1
  let rhoLoc : Coker df → (I → K) := Quot.lift (fun b p => (lam p).toFun ((ev p).toFun b)) hwd
  refine ⟨rhoLoc, fun _ _ => rfl, ?_⟩
  intro b
  constructor
  · intro h0 p
    have h3 := part3a (J p) (lam p) (hC1 p) ((ev p).toFun b)
    exact h3.2.1 (h3.1.2 (h0 p))
  · intro hns p
    have h3 := part3a (J p) (lam p) (hC1 p) ((ev p).toFun b)
    exact h3.1.1 (h3.2.2 (hns p))

/-! ### Part 4: Concrete `F_3^2` Witnesses -/

theorem part4 :
    HasCorankOne J_rank1 lam_proj2 ∧
    InIm J_rank1 (1, 0) ∧ ¬ Function.Surjective (augMap J_rank1 (1, 0)) ∧
    ¬ InIm J_rank1 (0, 1) ∧ Function.Surjective (augMap J_rank1 (0, 1)) ∧
    ¬ InIm J_rank0 (1, 0) ∧ ¬ Function.Surjective (augMap J_rank0 (1, 0)) := by
  have hC1 : HasCorankOne J_rank1 lam_proj2 := by
    refine ⟨⟨(0, 1), fun h => by cases h⟩, ?_⟩
    intro v
    cases v with
    | mk x y =>
      constructor
      · rintro ⟨u, hu⟩
        have h2 := congrArg Prod.snd hu
        exact h2.symm
      · intro hy
        dsimp [lam_proj2, F3Field] at hy
        subst hy
        exact ⟨(x, 0), rfl⟩
  have hIn1 : InIm J_rank1 (1, 0) := ⟨(1, 0), rfl⟩
  have hNS1 : ¬ Function.Surjective (augMap J_rank1 (1, 0)) :=
    (part3a J_rank1 lam_proj2 hC1 (1, 0)).2.1 hIn1
  have hNotIn1 : ¬ InIm J_rank1 (0, 1) := by
    intro h
    have h0 := (hC1.2 (0, 1)).1 h
    cases h0
  have hS1 : Function.Surjective (augMap J_rank1 (0, 1)) := by
    intro y
    cases y with
    | mk y₁ y₂ =>
      refine ⟨((y₁, 0), y₂), ?_⟩
      dsimp [augMap, J_rank1, F3Vec2]
      apply Prod.ext
      · dsimp
        have h0 : f3Mul y₂ 0 = 0 := by
          match y₂ with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [h0]
        exact F3Field.add_zero y₁
      · dsimp
        have h1 : f3Mul y₂ 1 = y₂ := F3Field.mul_one y₂
        rw [h1]
        exact F3Field.zero_add y₂
  have hNotIn0 : ¬ InIm J_rank0 (1, 0) := by
    rintro ⟨u, hu⟩
    have h1 := congrArg Prod.fst hu
    cases h1
  have hNS0 : ¬ Function.Surjective (augMap J_rank0 (1, 0)) := by
    intro hSurj
    rcases hSurj (0, 1) with ⟨⟨u, t⟩, ht⟩
    have h2 := congrArg Prod.snd ht
    dsimp [augMap, J_rank0, F3Vec2] at h2
    have h0 : f3Mul t 0 = 0 := by
      match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [h0] at h2
    cases h2
  exact ⟨hC1, hIn1, hNS1, hNotIn1, hS1, hNotIn0, hNS0⟩

end OMA.S_mo_100636

open OMA.S_mo_100636 in
theorem OMA.solution : type_of% @OMA.S_mo_100636.main :=
  ⟨fun df delta hSurj hExact => OMA.S_mo_100636.part1a df delta hSurj hExact,
   fun piE df hSurj b => OMA.S_mo_100636.part1b piE df hSurj b,
   fun lerayInv alpha rho hLeray hAlphaInj hExact =>
     OMA.S_mo_100636.part2 lerayInv alpha rho hLeray hAlphaInj hExact,
   fun J lam hC1 v => OMA.S_mo_100636.part3a J lam hC1 v,
   fun df ev J lam hC1 hCompat => OMA.S_mo_100636.part3b df ev J lam hC1 hCompat,
   OMA.S_mo_100636.part4⟩
