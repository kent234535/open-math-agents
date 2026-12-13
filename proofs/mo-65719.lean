import OMAStatements.S_mo_65719

namespace OMA.S_mo_65719

private lemma ginv_gid {V : Type} {Hom : V → V → Type}
    {gid : ∀ x : V, Hom x x}
    {gcomp : ∀ {x y z : V}, Hom x y → Hom y z → Hom x z}
    {ginv : ∀ {x y : V}, Hom x y → Hom y x}
    (hG : IsGroupoid Hom gid gcomp ginv) (x : V) :
    ginv (gid x) = gid x := by
  have h1 := hG.2.1 (ginv (gid x))
  have h2 := hG.2.2.2.1 (gid x)
  exact h1.symm.trans h2

private lemma ginv_inv {V : Type} {Hom : V → V → Type}
    {gid : ∀ x : V, Hom x x}
    {gcomp : ∀ {x y z : V}, Hom x y → Hom y z → Hom x z}
    {ginv : ∀ {x y : V}, Hom x y → Hom y x}
    (hG : IsGroupoid Hom gid gcomp ginv) {x y : V} (α : Hom x y) :
    ginv (ginv α) = α := by
  have hIdL : ∀ {a b : V} (u : Hom a b), gcomp (gid a) u = u := hG.1
  have hIdR : ∀ {a b : V} (u : Hom a b), gcomp u (gid b) = u := hG.2.1
  have hAssoc : ∀ {w a b c : V} (u : Hom w a) (v : Hom a b) (s : Hom b c),
      gcomp (gcomp u v) s = gcomp u (gcomp v s) := hG.2.2.1
  have hInvL : ∀ {a b : V} (u : Hom a b), gcomp (ginv u) u = gid b := hG.2.2.2.1
  calc ginv (ginv α)
      = gcomp (ginv (ginv α)) (gid y) := (hIdR (ginv (ginv α))).symm
    _ = gcomp (ginv (ginv α)) (gcomp (ginv α) α) := by rw [hInvL α]
    _ = gcomp (gcomp (ginv (ginv α)) (ginv α)) α := (hAssoc _ _ _).symm
    _ = gcomp (gid x) α := by rw [hInvL (ginv α)]
    _ = α := hIdL α

private lemma ginv_comp {V : Type} {Hom : V → V → Type}
    {gid : ∀ x : V, Hom x x}
    {gcomp : ∀ {x y z : V}, Hom x y → Hom y z → Hom x z}
    {ginv : ∀ {x y : V}, Hom x y → Hom y x}
    (hG : IsGroupoid Hom gid gcomp ginv) {x y z : V} (α : Hom x y) (β : Hom y z) :
    ginv (gcomp α β) = gcomp (ginv β) (ginv α) := by
  have hIdL : ∀ {a b : V} (u : Hom a b), gcomp (gid a) u = u := hG.1
  have hIdR : ∀ {a b : V} (u : Hom a b), gcomp u (gid b) = u := hG.2.1
  have hAssoc : ∀ {w a b c : V} (u : Hom w a) (v : Hom a b) (s : Hom b c),
      gcomp (gcomp u v) s = gcomp u (gcomp v s) := hG.2.2.1
  have hInvL : ∀ {a b : V} (u : Hom a b), gcomp (ginv u) u = gid b := hG.2.2.2.1
  have hInvR : ∀ {a b : V} (u : Hom a b), gcomp u (ginv u) = gid a := hG.2.2.2.2
  calc ginv (gcomp α β)
      = gcomp (ginv (gcomp α β)) (gid x) := (hIdR _).symm
    _ = gcomp (ginv (gcomp α β)) (gcomp α (ginv α)) := by rw [hInvR α]
    _ = gcomp (ginv (gcomp α β)) (gcomp (gcomp α (gid y)) (ginv α)) := by rw [hIdR α]
    _ = gcomp (ginv (gcomp α β)) (gcomp (gcomp α (gcomp β (ginv β))) (ginv α)) := by
          rw [hInvR β]
    _ = gcomp (gcomp (ginv (gcomp α β)) (gcomp α β)) (gcomp (ginv β) (ginv α)) := by
          rw [← hAssoc α β (ginv β), hAssoc (gcomp α β) (ginv β) (ginv α),
              ← hAssoc (ginv (gcomp α β)) (gcomp α β) (gcomp (ginv β) (ginv α))]
    _ = gcomp (gid z) (gcomp (ginv β) (ginv α)) := by rw [hInvL (gcomp α β)]
    _ = gcomp (ginv β) (ginv α) := hIdL _

private lemma star_zero_of_isStarOp {R : Type} [Ring R] {st : R → R} (hst : IsStarOp st) :
    st 0 = 0 := by
  have h : st 0 + st 0 = st 0 + 0 := by
    rw [← hst.2.1 0 0, add_zero, add_zero]
  exact add_left_cancel h

private lemma star_sum_of_isStarOp {ι R : Type} [DecidableEq ι] [Ring R] {st : R → R}
    (hst : IsStarOp st) (s : Finset ι) (u : ι → R) :
    st (∑ i ∈ s, u i) = ∑ i ∈ s, st (u i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using star_zero_of_isStarOp hst
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, hst.2.1, ih, Finset.sum_insert ha]

private lemma gconv_laws {V : Type} [Fintype V] [DecidableEq V]
    {Hom : V → V → Type} [∀ x y, Fintype (Hom x y)] [∀ x y, DecidableEq (Hom x y)]
    {gid : ∀ x : V, Hom x x}
    {gcomp : ∀ {x y z : V}, Hom x y → Hom y z → Hom x z}
    {ginv : ∀ {x y : V}, Hom x y → Hom y x}
    (hG : IsGroupoid Hom gid gcomp ginv)
    {R : Type} [Ring R] {st : R → R} (hst : IsStarOp st)
    (f g h : ∀ x y : V, Hom x y → R) :
    gconvMul (V := V) (Hom := Hom) gcomp ginv (gconvMul (V := V) (Hom := Hom) gcomp ginv f g) h =
      gconvMul (V := V) (Hom := Hom) gcomp ginv f (gconvMul (V := V) (Hom := Hom) gcomp ginv g h) ∧
    gconvMul (V := V) (Hom := Hom) gcomp ginv (gconvOne (V := V) (Hom := Hom) gid) f = f ∧
    gconvMul (V := V) (Hom := Hom) gcomp ginv f (gconvOne (V := V) (Hom := Hom) gid) = f ∧
    gconvStar (V := V) (Hom := Hom) ginv st (gconvStar (V := V) (Hom := Hom) ginv st f) = f ∧
    gconvStar (V := V) (Hom := Hom) ginv st (gconvMul (V := V) (Hom := Hom) gcomp ginv f g) =
      gconvMul (V := V) (Hom := Hom) gcomp ginv (gconvStar (V := V) (Hom := Hom) ginv st g)
        (gconvStar (V := V) (Hom := Hom) ginv st f) := by
  have hInvGid : ∀ x : V, ginv (gid x) = gid x := ginv_gid hG
  have hInvInv : ∀ {x y : V} (α : Hom x y), ginv (ginv α) = α := ginv_inv hG
  have hInvComp : ∀ {x y z : V} (α : Hom x y) (β : Hom y z),
      ginv (gcomp α β) = gcomp (ginv β) (ginv α) := ginv_comp hG
  have hIdL : ∀ {a b : V} (u : Hom a b), gcomp (gid a) u = u := hG.1
  have hIdR : ∀ {a b : V} (u : Hom a b), gcomp u (gid b) = u := hG.2.1
  have hAssoc : ∀ {w a b c : V} (u : Hom w a) (v : Hom a b) (s : Hom b c),
      gcomp (gcomp u v) s = gcomp u (gcomp v s) := hG.2.2.1
  have hInvL : ∀ {a b : V} (u : Hom a b), gcomp (ginv u) u = gid b := hG.2.2.2.1
  have hInvR : ∀ {a b : V} (u : Hom a b), gcomp u (ginv u) = gid a := hG.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext x w α
    simp only [gconvMul, Finset.sum_mul, Finset.mul_sum]
    have hstep1 : ∀ z : V,
        ∑ γ : Hom x z, ∑ y : V, ∑ β : Hom x y,
          f x y β * g y z (gcomp (ginv β) γ) * h z w (gcomp (ginv γ) α) =
        ∑ y : V, ∑ γ : Hom x z, ∑ β : Hom x y,
          f x y β * g y z (gcomp (ginv β) γ) * h z w (gcomp (ginv γ) α) :=
      fun _ => Finset.sum_comm
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hstep2 : ∀ z : V,
        ∑ γ : Hom x z, ∑ β : Hom x y,
          f x y β * g y z (gcomp (ginv β) γ) * h z w (gcomp (ginv γ) α) =
        ∑ β : Hom x y, ∑ γ : Hom x z,
          f x y β * g y z (gcomp (ginv β) γ) * h z w (gcomp (ginv γ) α) :=
      fun _ => Finset.sum_comm
    simp_rw [hstep2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun z _ => ?_))
    let e : Hom x z ≃ Hom y z :=
      { toFun := fun γ => gcomp (ginv β) γ
        invFun := fun δ => gcomp β δ
        left_inv := fun γ => by dsimp; rw [← hAssoc, hInvR, hIdL]
        right_inv := fun δ => by dsimp; rw [← hAssoc, hInvL, hIdL] }
    refine Fintype.sum_equiv e _ _ (fun γ => ?_)
    dsimp only [e]
    rw [mul_assoc]
    congr 2
    have hcomp : gcomp (ginv (gcomp (ginv β) γ)) (gcomp (ginv β) α) = gcomp (ginv γ) α := by
      rw [hInvComp, hInvInv, hAssoc, ← hAssoc β (ginv β) α, hInvR, hIdL]
    exact congrArg (h z w) hcomp.symm
  · funext x z α
    simp only [gconvMul, gconvOne]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single (gid x)]
      · simp [hInvGid, hIdL]
      · intro β _ hβ
        simp [hβ]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro y _ hy
      have hne : x ≠ y := hy.symm
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · funext x z α
    simp only [gconvMul, gconvOne]
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single α]
      · simp [hInvL]
      · intro β _ hβ
        have hne : gcomp (ginv β) α ≠ gid z := by
          intro heq
          apply hβ
          calc β = gcomp β (gid z) := (hIdR β).symm
            _ = gcomp β (gcomp (ginv β) α) := by rw [← heq]
            _ = gcomp (gcomp β (ginv β)) α := (hAssoc _ _ _).symm
            _ = gcomp (gid x) α := by rw [hInvR β]
            _ = α := hIdL α
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro y _ hy
      simp [hy]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · funext x y α
    simp only [gconvStar, hInvInv, hst.1]
  · funext x z α
    simp only [gconvStar, gconvMul]
    rw [star_sum_of_isStarOp hst]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [star_sum_of_isStarOp hst]
    let e : Hom z y ≃ Hom x y :=
      { toFun := fun β => gcomp α β
        invFun := fun γ => gcomp (ginv α) γ
        left_inv := fun β => by dsimp; rw [← hAssoc, hInvL, hIdL]
        right_inv := fun γ => by dsimp; rw [← hAssoc, hInvR, hIdL] }
    refine Fintype.sum_equiv e _ _ (fun β => ?_)
    rw [hst.2.2]
    have h1 : ginv (gcomp α β) = gcomp (ginv β) (ginv α) := hInvComp α β
    have h2 : ginv (gcomp (ginv (gcomp α β)) α) = β := by
      rw [h1, hAssoc, hInvL, hIdR, hInvInv]
    change st (g y x (gcomp (ginv β) (ginv α))) * st (f z y β) =
      st (g y x (ginv (gcomp α β))) * st (f z y (ginv (gcomp (ginv (gcomp α β)) α)))
    rw [h2, h1]

private lemma pairGroupoid_iso_matrix (n : Nat) {R : Type} [Ring R] (st : R → R) :
    ∃ e : (∀ _ _ : Fin n, Unit → R) ≃ Matrix (Fin n) (Fin n) R,
      (∀ f g, e (gconvMul (V := Fin n) (Hom := fun _ _ => Unit) (fun _ _ => ()) (fun _ => ()) f g) = e f * e g) ∧
      e (gconvOne (V := Fin n) (Hom := fun _ _ => Unit) (fun _ => ())) = 1 ∧
      (∀ f i j, e (gconvStar (V := Fin n) (Hom := fun _ _ => Unit) (fun _ => ()) st f) i j = st (e f j i)) := by
  let e : (∀ _ _ : Fin n, Unit → R) ≃ Matrix (Fin n) (Fin n) R :=
    { toFun := fun f => Matrix.of (fun i j => f i j ())
      invFun := fun M i j _ => M i j
      left_inv := fun f => by
        funext i j u
        cases u
        rfl
      right_inv := fun M => by
        ext i j
        rfl }
  refine ⟨e, ?_, ?_, ?_⟩
  · intro f g
    ext i j
    simp [e, gconvMul, Matrix.mul_apply]
  · ext i j
    by_cases h : i = j
    · subst h
      simp [e, gconvOne]
    · simp [e, gconvOne, h]
  · intro f i j
    rfl

private lemma oneObject_groupoid_eq_groupConv {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {R : Type} [Semiring R] (f g : G → R) (x : G) :
    gconvMul (V := Unit) (Hom := fun _ _ => G) (fun a b => a * b) (fun a => a⁻¹)
      (fun _ _ => f) (fun _ _ => g) () () x = groupConvMul f g x ∧
    gconvOne (V := Unit) (Hom := fun _ _ => G) (R := R) (fun _ => (1 : G)) () () x =
      groupConvOne x := by
  constructor
  · simp [gconvMul, groupConvMul]
  · simp [gconvOne, groupConvOne]

private lemma fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma no_ringHom_matrix2_to_commRing {R : Type} [CommRing R] [Nontrivial R] :
    IsEmpty (Matrix (Fin 2) (Fin 2) R →+* R) := by
  refine ⟨fun φ => ?_⟩
  let E11 : Matrix (Fin 2) (Fin 2) R := Matrix.of (fun i j => if i = 0 ∧ j = 0 then 1 else 0)
  let E22 : Matrix (Fin 2) (Fin 2) R := Matrix.of (fun i j => if i = 1 ∧ j = 1 then 1 else 0)
  let E12 : Matrix (Fin 2) (Fin 2) R := Matrix.of (fun i j => if i = 0 ∧ j = 1 then 1 else 0)
  let E21 : Matrix (Fin 2) (Fin 2) R := Matrix.of (fun i j => if i = 1 ∧ j = 0 then 1 else 0)
  have h1221 : E12 * E21 = E11 := by
    ext i j
    revert i j
    refine fin2_cases _ (fin2_cases _ ?_ ?_) (fin2_cases _ ?_ ?_) <;>
    simp [E11, E12, E21, Matrix.mul_apply]
  have h2112 : E21 * E12 = E22 := by
    ext i j
    revert i j
    refine fin2_cases _ (fin2_cases _ ?_ ?_) (fin2_cases _ ?_ ?_) <;>
    simp [E22, E12, E21, Matrix.mul_apply]
  have h1122 : E11 * E22 = 0 := by
    ext i j
    revert i j
    refine fin2_cases _ (fin2_cases _ ?_ ?_) (fin2_cases _ ?_ ?_) <;>
    simp [E11, E22, Matrix.mul_apply]
  have h1111 : E11 * E11 = E11 := by
    ext i j
    revert i j
    refine fin2_cases _ (fin2_cases _ ?_ ?_) (fin2_cases _ ?_ ?_) <;>
    simp [E11, Matrix.mul_apply]
  have hsum : E11 + E22 = 1 := by
    ext i j
    revert i j
    refine fin2_cases _ (fin2_cases _ ?_ ?_) (fin2_cases _ ?_ ?_) <;>
    simp [E11, E22]
  have heq : φ E11 = φ E22 := by
    calc φ E11 = φ (E12 * E21) := by rw [h1221]
      _ = φ E12 * φ E21 := map_mul φ E12 E21
      _ = φ E21 * φ E12 := mul_comm (φ E12) (φ E21)
      _ = φ (E21 * E12) := (map_mul φ E21 E12).symm
      _ = φ E22 := by rw [h2112]
  have hzero : φ E11 = 0 := by
    calc φ E11 = φ (E11 * E11) := by rw [h1111]
      _ = φ E11 * φ E11 := map_mul φ E11 E11
      _ = φ E11 * φ E22 := by rw [heq]
      _ = φ (E11 * E22) := (map_mul φ E11 E22).symm
      _ = φ 0 := by rw [h1122]
      _ = 0 := map_zero φ
  have hone : (1 : R) = 0 := by
    calc (1 : R) = φ 1 := (map_one φ).symm
      _ = φ (E11 + E22) := by rw [hsum]
      _ = φ E11 + φ E22 := map_add φ E11 E22
      _ = 0 + 0 := by rw [← heq, hzero]
      _ = 0 := add_zero 0
  exact one_ne_zero hone

private lemma discrete_gelfand_adjunction {R A X : Type} [CommRing R] [Ring A] [Algebra R A] :
    Nonempty ((A →ₐ[R] (X → R)) ≃ (X → (A →ₐ[R] R))) := by
  refine ⟨{
    toFun := fun f x =>
      { toFun := fun a => f a x
        map_one' := congrFun (map_one f) x
        map_mul' := fun a b => congrFun (map_mul f a b) x
        map_zero' := congrFun (map_zero f) x
        map_add' := fun a b => congrFun (map_add f a b) x
        commutes' := fun r => congrFun (f.commutes r) x }
    invFun := fun g =>
      { toFun := fun a x => g x a
        map_one' := funext (fun x => map_one (g x))
        map_mul' := fun a b => funext (fun x => map_mul (g x) a b)
        map_zero' := funext (fun x => map_zero (g x))
        map_add' := fun a b => funext (fun x => map_add (g x) a b)
        commutes' := fun r => funext (fun x => (g x).commutes r) }
    left_inv := fun f => by
      ext a x
      rfl
    right_inv := fun g => by
      funext x
      ext a
      rfl
  }⟩

private def deltaFun {G R : Type} [DecidableEq G] [Semiring R] (g : G) (x : G) : R :=
  if x = g then 1 else 0

private lemma groupConvMul_delta {G R : Type} [Group G] [Fintype G] [DecidableEq G]
    [Semiring R] (g h : G) :
    groupConvMul (deltaFun (R := R) g) (deltaFun (R := R) h) = deltaFun (R := R) (g * h) := by
  funext x
  simp only [groupConvMul, deltaFun]
  rw [Finset.sum_eq_single g]
  · simp only [↓reduceIte, one_mul]
    by_cases hx : x = g * h
    · subst hx
      simp
    · have hne : g⁻¹ * x ≠ h := by
        intro heq
        apply hx
        calc x = g * (g⁻¹ * x) := by simp
          _ = g * h := by rw [heq]
      simp [hx, hne]
  · intro y _ hy
    simp [hy]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma groupConvAlgHom_zero {R G A : Type} [CommRing R] [Group G] [Fintype G]
    [DecidableEq G] [Ring A] [Algebra R A] {Φ : (G → R) → A}
    (hΦ : IsGroupConvAlgHom R G A Φ) :
    Φ (fun _ => 0) = 0 := by
  have h : Φ (fun _ => 0) + Φ (fun _ => 0) = Φ (fun _ => 0) + 0 := by
    have h1 := hΦ.1 (fun _ => 0) (fun _ => 0)
    simpa using h1.symm
  exact add_left_cancel h

private lemma groupConvAlgHom_sum {R G A : Type} [CommRing R] [Group G] [Fintype G]
    [DecidableEq G] [Ring A] [Algebra R A] {Φ : (G → R) → A}
    (hΦ : IsGroupConvAlgHom R G A Φ) (s : Finset G) (u : G → (G → R)) :
    Φ (fun x => ∑ g ∈ s, u g x) = ∑ g ∈ s, Φ (u g) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using groupConvAlgHom_zero hΦ
  | @insert a s ha ih =>
    have heq : (fun x => ∑ g ∈ insert a s, u g x) =
        (fun x => u a x + ∑ g ∈ s, u g x) :=
      funext (fun x => Finset.sum_insert ha)
    rw [heq, hΦ.1, ih, Finset.sum_insert ha]

private lemma finset_sum_smul {ι R A : Type} [DecidableEq ι] [CommRing R] [Ring A] [Algebra R A]
    (s : Finset ι) (u : ι → R) (a : A) :
    (∑ i ∈ s, u i) • a = ∑ i ∈ s, u i • a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_smul, ih, Finset.sum_insert hi]

private lemma group_conv_units_adjunction {R G A : Type} [CommRing R] [Group G] [Fintype G]
    [DecidableEq G] [Ring A] [Algebra R A] :
    Nonempty ({Φ : (G → R) → A // IsGroupConvAlgHom R G A Φ} ≃ (G →* Aˣ)) := by
  have hδ1 : deltaFun (G := G) (R := R) 1 = groupConvOne := rfl
  let toMon : {Φ : (G → R) → A // IsGroupConvAlgHom R G A Φ} → (G →* Aˣ) := fun ⟨Φ, hΦ⟩ =>
    { toFun := fun g =>
        { val := Φ (deltaFun g)
          inv := Φ (deltaFun g⁻¹)
          val_inv := by
            rw [← hΦ.2.2.1, groupConvMul_delta, mul_inv_cancel, hδ1, hΦ.2.2.2]
          inv_val := by
            rw [← hΦ.2.2.1, groupConvMul_delta, inv_mul_cancel, hδ1, hΦ.2.2.2] }
      map_one' := by
        apply Units.ext
        exact hΦ.2.2.2
      map_mul' := fun g h => by
        apply Units.ext
        change Φ (deltaFun (g * h)) = Φ (deltaFun g) * Φ (deltaFun h)
        rw [← groupConvMul_delta, hΦ.2.2.1] }
  let fromMon : (G →* Aˣ) → {Φ : (G → R) → A // IsGroupConvAlgHom R G A Φ} := fun ρ =>
    ⟨fun f => ∑ g : G, f g • ((ρ g : Aˣ) : A), by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro f g
        simp only [add_smul, Finset.sum_add_distrib]
      · intro r f
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [mul_smul]
      · intro f g
        simp only [groupConvMul]
        have hsmul : ∀ x : G, (∑ y : G, f y * g (y⁻¹ * x)) • ((ρ x : Aˣ) : A) =
            ∑ y : G, (f y * g (y⁻¹ * x)) • ((ρ x : Aˣ) : A) :=
          fun x => finset_sum_smul Finset.univ (fun y => f y * g (y⁻¹ * x)) ((ρ x : Aˣ) : A)
        simp_rw [hsmul]
        rw [Finset.sum_comm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]
        let e : G ≃ G :=
          { toFun := fun x => y⁻¹ * x
            invFun := fun z => y * z
            left_inv := fun x => by simp
            right_inv := fun z => by simp }
        refine Fintype.sum_equiv e _ _ (fun x => ?_)
        have hρ : ((ρ x : Aˣ) : A) = ((ρ y : Aˣ) : A) * ((ρ (y⁻¹ * x) : Aˣ) : A) := by
          have hx : x = y * (y⁻¹ * x) := by simp
          conv_lhs => rw [hx]
          rw [map_mul, Units.val_mul]
        rw [hρ, mul_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
        rfl
      · simp only [groupConvOne]
        rw [Finset.sum_eq_single (1 : G)]
        · simp
        · intro g _ hg
          simp [hg]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim⟩
  refine ⟨{
    toFun := toMon
    invFun := fromMon
    left_inv := fun ⟨Φ, hΦ⟩ => by
      apply Subtype.ext
      funext f
      change ∑ g : G, f g • Φ (deltaFun g) = Φ f
      have hf : f = fun x => ∑ g : G, f g * deltaFun g x := by
        funext x
        rw [Finset.sum_eq_single x]
        · simp [deltaFun]
        · intro g _ hg
          simp [deltaFun, hg.symm]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      conv_rhs => rw [hf]
      rw [groupConvAlgHom_sum hΦ Finset.univ (fun g x => f g * deltaFun g x)]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      exact (hΦ.2.1 (f g) (deltaFun g)).symm
    right_inv := fun ρ => by
      ext g
      change ∑ x : G, deltaFun (R := R) g x • ((ρ x : Aˣ) : A) = ((ρ g : Aˣ) : A)
      rw [Finset.sum_eq_single g]
      · simp [deltaFun]
      · intro x _ hx
        simp [deltaFun, hx]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
  }⟩

end OMA.S_mo_65719

open OMA.S_mo_65719 in
theorem OMA.solution : type_of% @OMA.S_mo_65719.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ Hom _ _ gid gcomp ginv hG R _ st hst f g h
    exact gconv_laws hG hst f g h
  · intro n R _ st
    exact pairGroupoid_iso_matrix n st
  · intro G _ _ _ R _ f g x
    exact oneObject_groupoid_eq_groupConv f g x
  · intro R _ _
    exact no_ringHom_matrix2_to_commRing
  · intro R A X _ _ _
    exact discrete_gelfand_adjunction
  · intro R G A _ _ _ _ _ _
    exact group_conv_units_adjunction
