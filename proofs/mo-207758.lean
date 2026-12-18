import OMAStatements.S_mo_207758

/-!
# Proof of MathOverflow 207758: Injectivity of the Dehn-Nielsen-Baer Map

Complete constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) of all
four pillars:
1. Exact $K(G, 1)$ classification of based and free simplicial homotopy classes.
2. Homotopy Dehn-Nielsen-Baer isomorphism `hAut(BG) ≃ Out(G)` and `Mod(S) → Out(G)` injectivity.
3. Bijection `NerveHtpy (nerveId G) (nerveId G) ≃ Center G`, constructive centerless free group
   `F₂` via reduced words, and nontrivial self-homotopy on the torus group `ℤ²`.
4. Explicit non-null-homotopic `B(ℤ/2) → K(ℤ/2, 2)` and strict simplicial involution on
   `B(ℤ/2) × K(ℤ/2, 2)` inducing the identity on `π₁` and `π₂` yet not homotopic to `id`.
-/

namespace OMA.P_mo_207758

open OMA.S_mo_207758

/-! ## Section 1: Group Helpers and Exact `K(G, 1)` Classification -/

private theorem mul_inv_cancel_left (G : Grp) (a b : G.Carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]

private theorem inv_mul_cancel_left (G : Grp) (a b : G.Carrier) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]

private theorem mul_inv_cancel_right (G : Grp) (a b : G.Carrier) :
    G.mul (G.mul a b) (G.inv b) = a := by
  rw [G.mul_assoc, G.mul_right_inv, G.mul_one]

private theorem grpHom_ext {H G : Grp} {φ ψ : GrpHom H G}
    (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ
  cases ψ
  have hfun : _ = _ := funext h
  cases hfun
  rfl

private theorem nerveMap_ext {H G : Grp} {f g : NerveMap H G}
    (h : ∀ x, f.f1 x = g.f1 x) : f = g := by
  have hf1 : f.f1 = g.f1 := funext h
  have hf2 : f.f2 = g.f2 := by
    funext p
    cases p with
    | mk x y =>
      exact Prod.ext
        ((f.d2_comm x y).trans ((h x).trans (g.d2_comm x y).symm))
        ((f.d0_comm x y).trans ((h y).trans (g.d0_comm x y).symm))
  cases f
  cases g
  dsimp only at hf1 hf2
  cases hf1
  cases hf2
  rfl

private def nerveOfHom {H G : Grp} (φ : GrpHom H G) : NerveMap H G where
  f1 := φ.toFun
  f2 := fun p => (φ.toFun p.1, φ.toFun p.2)
  s0_comm := φ.map_one
  d0_comm := fun _ _ => rfl
  d1_comm := fun x y => (φ.map_mul x y).symm
  d2_comm := fun _ _ => rfl
  s0_2_comm := fun _ => Prod.ext φ.map_one rfl
  s1_2_comm := fun _ => Prod.ext rfl φ.map_one

private theorem nervePi1_ofHom {H G : Grp} (φ : GrpHom H G) :
    nervePi1 (nerveOfHom φ) = φ :=
  grpHom_ext (fun _ => rfl)

private theorem nerveOfHom_pi1 {H G : Grp} (f : NerveMap H G) :
    nerveOfHom (nervePi1 f) = f :=
  nerveMap_ext (fun _ => rfl)

private def basedPhi (H G : Grp) : BasedHtpyClass H G → GrpHom H G :=
  Quot.lift nervePi1 (fun f f' h => by
    rcases h with ⟨ht, h1⟩
    apply grpHom_ext
    intro x
    have hlow := ht.lower_tri x
    have hup := ht.upper_tri x
    rw [h1, G.mul_one] at hlow
    rw [h1, G.one_mul] at hup
    exact hlow.trans hup.symm)

private def basedPhiInv (H G : Grp) (φ : GrpHom H G) : BasedHtpyClass H G :=
  Quot.mk _ (nerveOfHom φ)

private theorem basedPhi_bijective (H G : Grp) : IsBijective (basedPhi H G) := by
  constructor
  · intro q₁ q₂ h
    induction q₁ using Quot.ind with
    | _ f₁ =>
      induction q₂ using Quot.ind with
      | _ f₂ =>
        have hf : f₁ = f₂ := nerveMap_ext (fun x => congrArg (fun φ => φ.toFun x) h)
        rw [hf]
  · intro φ
    exact ⟨basedPhiInv H G φ, nervePi1_ofHom φ⟩

private def freePsi (H G : Grp) : FreeHtpyClass H G → ConjClass H G :=
  Quot.lift (fun f => Quot.mk _ (nervePi1 f)) (fun f f' h => by
    rcases h with ⟨ht⟩
    exact Quot.sound ⟨ht.h0, fun x => (ht.lower_tri x).trans (ht.upper_tri x).symm⟩)

private def freePsiInv (H G : Grp) : ConjClass H G → FreeHtpyClass H G :=
  Quot.lift (fun φ => Quot.mk _ (nerveOfHom φ)) (fun φ φ' h => by
    rcases h with ⟨g, hg⟩
    exact Quot.sound ⟨{
      h0 := g
      diag := fun x => G.mul (φ.toFun x) g
      lower_tri := fun _ => rfl
      upper_tri := fun x => (hg x).symm
    }⟩)

private theorem freePsi_left_inv (H G : Grp) (q : FreeHtpyClass H G) :
    freePsiInv H G (freePsi H G q) = q := by
  induction q using Quot.ind with
  | _ f =>
    change Quot.mk _ (nerveOfHom (nervePi1 f)) = Quot.mk _ f
    rw [nerveOfHom_pi1]

private theorem freePsi_right_inv (H G : Grp) (c : ConjClass H G) :
    freePsi H G (freePsiInv H G c) = c := by
  induction c using Quot.ind with
  | _ φ =>
    change Quot.mk _ (nervePi1 (nerveOfHom φ)) = Quot.mk _ φ
    rw [nervePi1_ofHom]

private theorem freePsi_bijective (H G : Grp) : IsBijective (freePsi H G) := by
  constructor
  · intro q₁ q₂ h
    have h' := congrArg (freePsiInv H G) h
    rw [freePsi_left_inv, freePsi_left_inv] at h'
    exact h'
  · intro c
    exact ⟨freePsiInv H G c, freePsi_right_inv H G c⟩

private theorem pillar1 :
    ∀ H G : Grp,
      (∃ Φ : BasedHtpyClass H G → GrpHom H G,
        (∀ f : NerveMap H G, Φ (Quot.mk _ f) = nervePi1 f) ∧ IsBijective Φ) ∧
      (∃ Ψ : FreeHtpyClass H G → ConjClass H G,
        (∀ f : NerveMap H G, Ψ (Quot.mk _ f) = Quot.mk _ (nervePi1 f)) ∧ IsBijective Ψ) :=
  fun H G =>
    ⟨⟨basedPhi H G, fun _ => rfl, basedPhi_bijective H G⟩,
     ⟨freePsi H G, fun _ => rfl, freePsi_bijective H G⟩⟩

/-! ## Section 2: Homotopy Dehn-Nielsen-Baer Isomorphism and `Mod(S)` Injectivity -/

private def grpAutOfEquiv {G : Grp} (e : NerveSelfEquiv G) : GrpAut G :=
  let φ := nervePi1 e.toMap
  let ψ := nervePi1 e.invMap
  let g := e.left_htpy.h0
  let h := e.right_htpy.h0
  have hleft : ∀ x, G.mul (G.inv g) (G.mul (ψ.toFun (φ.toFun x)) g) = x := fun x => by
    have heq : G.mul (ψ.toFun (φ.toFun x)) g = G.mul g x :=
      (e.left_htpy.lower_tri x).trans (e.left_htpy.upper_tri x).symm
    rw [heq, inv_mul_cancel_left]
  have hright_conj : ∀ y, φ.toFun (ψ.toFun y) = G.mul h (G.mul y (G.inv h)) := fun y => by
    have heq : G.mul (φ.toFun (ψ.toFun y)) h = G.mul h y :=
      (e.right_htpy.lower_tri y).trans (e.right_htpy.upper_tri y).symm
    calc φ.toFun (ψ.toFun y)
        = G.mul (G.mul (φ.toFun (ψ.toFun y)) h) (G.inv h) := (mul_inv_cancel_right G _ h).symm
      _ = G.mul (G.mul h y) (G.inv h) := by rw [heq]
      _ = G.mul h (G.mul y (G.inv h)) := G.mul_assoc h y (G.inv h)
  { toHom := φ
    invHom := {
      toFun := fun y => G.mul (G.inv g) (G.mul (ψ.toFun y) g)
      map_one := by
        rw [ψ.map_one, G.one_mul, G.mul_left_inv]
      map_mul := fun x y => by
        rw [ψ.map_mul]
        calc G.mul (G.inv g) (G.mul (G.mul (ψ.toFun x) (ψ.toFun y)) g)
            = G.mul (G.inv g) (G.mul (ψ.toFun x) (G.mul (ψ.toFun y) g)) := by
                rw [G.mul_assoc]
          _ = G.mul (G.inv g) (G.mul (ψ.toFun x)
                (G.mul g (G.mul (G.inv g) (G.mul (ψ.toFun y) g)))) := by
                rw [mul_inv_cancel_left]
          _ = G.mul (G.inv g) (G.mul (G.mul (ψ.toFun x) g)
                (G.mul (G.inv g) (G.mul (ψ.toFun y) g))) := by
                rw [G.mul_assoc (ψ.toFun x) g]
          _ = G.mul (G.mul (G.inv g) (G.mul (ψ.toFun x) g))
                (G.mul (G.inv g) (G.mul (ψ.toFun y) g)) := by
                rw [← G.mul_assoc]
    }
    left_inv := hleft
    right_inv := fun y => by
      let y' := G.mul (G.inv h) (G.mul y h)
      have hsurj : φ.toFun (ψ.toFun y') = y := by
        rw [hright_conj y']
        change G.mul h (G.mul (G.mul (G.inv h) (G.mul y h)) (G.inv h)) = y
        rw [G.mul_assoc (G.inv h), mul_inv_cancel_right, mul_inv_cancel_left]
      calc φ.toFun (G.mul (G.inv g) (G.mul (ψ.toFun y) g))
          = φ.toFun (G.mul (G.inv g) (G.mul (ψ.toFun (φ.toFun (ψ.toFun y'))) g)) := by
              rw [hsurj]
        _ = φ.toFun (ψ.toFun y') := by rw [hleft (ψ.toFun y')]
        _ = y := hsurj }

private def equivOfGrpAut {G : Grp} (a : GrpAut G) : NerveSelfEquiv G where
  toMap := nerveOfHom a.toHom
  invMap := nerveOfHom a.invHom
  left_htpy := {
    h0 := G.one
    diag := fun x => x
    lower_tri := fun x => by
      change G.mul (a.invHom.toFun (a.toHom.toFun x)) G.one = x
      rw [a.left_inv, G.mul_one]
    upper_tri := fun x => G.one_mul x
  }
  right_htpy := {
    h0 := G.one
    diag := fun x => x
    lower_tri := fun x => by
      change G.mul (a.toHom.toFun (a.invHom.toFun x)) G.one = x
      rw [a.right_inv, G.mul_one]
    upper_tri := fun x => G.one_mul x
  }

private def dnbMap (G : Grp) : HomotopyAut G → OutGrp G :=
  Quot.lift (fun e => Quot.mk _ (grpAutOfEquiv e)) (fun e₁ e₂ h => by
    rcases h with ⟨ht⟩
    exact Quot.sound ⟨ht.h0, fun x => (ht.lower_tri x).trans (ht.upper_tri x).symm⟩)

private def dnbInv (G : Grp) : OutGrp G → HomotopyAut G :=
  Quot.lift (fun a => Quot.mk _ (equivOfGrpAut a)) (fun a₁ a₂ h => by
    rcases h with ⟨g, hg⟩
    exact Quot.sound ⟨{
      h0 := g
      diag := fun x => G.mul (a₁.toHom.toFun x) g
      lower_tri := fun _ => rfl
      upper_tri := fun x => (hg x).symm
    }⟩)

private theorem dnb_left_inv (G : Grp) (q : HomotopyAut G) :
    dnbInv G (dnbMap G q) = q := by
  induction q using Quot.ind with
  | _ e =>
    change Quot.mk _ (equivOfGrpAut (grpAutOfEquiv e)) = Quot.mk _ e
    exact Quot.sound ⟨{
      h0 := G.one
      diag := fun x => e.toMap.f1 x
      lower_tri := fun x => G.mul_one (e.toMap.f1 x)
      upper_tri := fun x => G.one_mul (e.toMap.f1 x)
    }⟩

private theorem dnb_right_inv (G : Grp) (o : OutGrp G) :
    dnbMap G (dnbInv G o) = o := by
  induction o using Quot.ind with
  | _ a =>
    change Quot.mk _ (grpAutOfEquiv (equivOfGrpAut a)) = Quot.mk _ a
    exact Quot.sound ⟨G.one, fun x => by
      change G.mul (a.toHom.toFun x) G.one = G.mul G.one (a.toHom.toFun x)
      rw [G.mul_one, G.one_mul]⟩

private theorem dnb_bijective (G : Grp) : IsBijective (dnbMap G) := by
  constructor
  · intro q₁ q₂ h
    have h' := congrArg (dnbInv G) h
    rw [dnb_left_inv, dnb_left_inv] at h'
    exact h'
  · intro o
    exact ⟨dnbInv G o, dnb_right_inv G o⟩

private theorem pillar2 :
    ∀ G : Grp,
      ∃ dnb : HomotopyAut G → OutGrp G,
        IsBijective dnb ∧
        (∀ e₁ e₂ : NerveSelfEquiv G,
          ∃ a₁ a₂ : GrpAut G,
            dnb (Quot.mk _ e₁) = Quot.mk _ a₁ ∧
            dnb (Quot.mk _ e₂) = Quot.mk _ a₂ ∧
            (∀ (e₁₂ : NerveSelfEquiv G),
              e₁₂.toMap = nerveComp e₂.toMap e₁.toMap →
              dnb (Quot.mk _ e₁₂) = Quot.mk _ (grpAutComp a₂ a₁))) ∧
        (∀ (Mod : Type) (toHAut : Mod → HomotopyAut G),
          (∀ m₁ m₂, toHAut m₁ = toHAut m₂ → m₁ = m₂) →
          ∀ m₁ m₂, dnb (toHAut m₁) = dnb (toHAut m₂) → m₁ = m₂) := by
  intro G
  refine ⟨dnbMap G, dnb_bijective G, ?_, ?_⟩
  · intro e₁ e₂
    refine ⟨grpAutOfEquiv e₁, grpAutOfEquiv e₂, rfl, rfl, ?_⟩
    intro e₁₂ he₁₂
    change Quot.mk _ (grpAutOfEquiv e₁₂) =
      Quot.mk _ (grpAutComp (grpAutOfEquiv e₂) (grpAutOfEquiv e₁))
    exact Quot.sound ⟨G.one, fun x => by
      change G.mul (e₁₂.toMap.f1 x) G.one = G.mul G.one (e₂.toMap.f1 (e₁.toMap.f1 x))
      rw [he₁₂, G.mul_one, G.one_mul]
      rfl⟩
  · intro Mod toHAut hinj m₁ m₂ h
    exact hinj m₁ m₂ ((dnb_bijective G).1 (toHAut m₁) (toHAut m₂) h)

/-! ## Section 3: Self-Homotopies of `id_{BG}`, Centerless `F₂`, and Torus `ℤ²` -/

private def selfHtpyToCenter (G : Grp) (ht : NerveHtpy (nerveId G) (nerveId G)) : Center G :=
  ⟨ht.h0, fun x => (ht.lower_tri x).trans (ht.upper_tri x).symm⟩

private def centerToSelfHtpy (G : Grp) (z : Center G) : NerveHtpy (nerveId G) (nerveId G) where
  h0 := z.val
  diag := fun x => G.mul x z.val
  lower_tri := fun _ => rfl
  upper_tri := fun x => (z.property x).symm

private theorem selfHtpy_bijective (G : Grp) : IsBijective (selfHtpyToCenter G) := by
  constructor
  · intro ht₁ ht₂ h
    have hh0 : ht₁.h0 = ht₂.h0 := congrArg Subtype.val h
    have hdiag : ht₁.diag = ht₂.diag := by
      funext x
      have h1 : ht₁.diag x = G.mul x ht₁.h0 := (ht₁.lower_tri x).symm
      have h2 : ht₂.diag x = G.mul x ht₂.h0 := (ht₂.lower_tri x).symm
      rw [h1, h2, hh0]
    cases ht₁
    cases ht₂
    dsimp only at hh0 hdiag
    cases hh0
    cases hdiag
    rfl
  · intro z
    exact ⟨centerToSelfHtpy G z, Subtype.ext rfl⟩

/-! ### Constructive Free Group `F₂` via Reduced Words -/

private inductive F2Letter : Type where
  | aPos
  | aNeg
  | bPos
  | bNeg
  deriving DecidableEq

private def F2Letter.inv : F2Letter → F2Letter
  | .aPos => .aNeg
  | .aNeg => .aPos
  | .bPos => .bNeg
  | .bNeg => .bPos

private theorem F2Letter.inv_inv (x : F2Letter) : x.inv.inv = x := by
  cases x <;> rfl

private def IsReduced : List F2Letter → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x.inv ≠ y ∧ IsReduced (y :: rest)

private theorem isReduced_tail {x : F2Letter} {xs : List F2Letter}
    (h : IsReduced (x :: xs)) : IsReduced xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

private def consRed (x : F2Letter) : List F2Letter → List F2Letter
  | [] => [x]
  | y :: ys => if x.inv = y then ys else x :: y :: ys

private theorem consRed_reduced (x : F2Letter) (w : List F2Letter) (hw : IsReduced w) :
    IsReduced (consRed x w) := by
  cases w with
  | nil => trivial
  | cons y ys =>
    dsimp only [consRed]
    split
    · exact isReduced_tail hw
    · rename_i hne
      exact ⟨hne, hw⟩

private theorem consRed_inv_cancel (x : F2Letter) (w : List F2Letter) (hw : IsReduced w) :
    consRed x.inv (consRed x w) = w := by
  cases w with
  | nil =>
    change (if x.inv.inv = x then [] else [x.inv, x]) = []
    rw [if_pos (F2Letter.inv_inv x)]
  | cons y ys =>
    by_cases hxy : x.inv = y
    · have h1 : consRed x (y :: ys) = ys := by
        dsimp only [consRed]
        rw [if_pos hxy]
      rw [h1]
      cases ys with
      | nil =>
        change [x.inv] = [y]
        rw [hxy]
      | cons z zs =>
        change (if x.inv.inv = z then zs else x.inv :: z :: zs) = y :: z :: zs
        have hne : x.inv.inv ≠ z := by
          rw [hxy]
          exact hw.1
        rw [if_neg hne, hxy]
    · have h1 : consRed x (y :: ys) = x :: y :: ys := by
        dsimp only [consRed]
        rw [if_neg hxy]
      rw [h1]
      change (if x.inv.inv = x then y :: ys else x.inv :: x :: y :: ys) = y :: ys
      rw [if_pos (F2Letter.inv_inv x)]

private def mulRed (u v : List F2Letter) : List F2Letter :=
  u.foldr consRed v

private theorem mulRed_reduced (u v : List F2Letter) (hv : IsReduced v) :
    IsReduced (mulRed u v) := by
  induction u with
  | nil => exact hv
  | cons x xs ih => exact consRed_reduced x (mulRed xs v) ih

private theorem mulRed_nil_right (u : List F2Letter) (hu : IsReduced u) :
    mulRed u [] = u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hih := ih hu.2
      change consRed x (mulRed (y :: ys) []) = x :: y :: ys
      rw [hih]
      dsimp only [consRed]
      rw [if_neg hu.1]

private theorem mulRed_consRed (x : F2Letter) (t w : List F2Letter) (hw : IsReduced w) :
    mulRed (consRed x t) w = consRed x (mulRed t w) := by
  cases t with
  | nil => rfl
  | cons y ys =>
    dsimp only [consRed]
    split
    · rename_i hxy
      change mulRed ys w = consRed x (consRed y (mulRed ys w))
      have hy : y.inv = x := by rw [← hxy, F2Letter.inv_inv]
      rw [← hy, consRed_inv_cancel y (mulRed ys w) (mulRed_reduced ys w hw)]
    · rfl

private theorem mulRed_assoc (u v w : List F2Letter) (hw : IsReduced w) :
    mulRed (mulRed u v) w = mulRed u (mulRed v w) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    change mulRed (consRed x (mulRed xs v)) w = consRed x (mulRed xs (mulRed v w))
    rw [mulRed_consRed x (mulRed xs v) w hw, ih]

private def invRed : List F2Letter → List F2Letter
  | [] => []
  | x :: xs => mulRed (invRed xs) [x.inv]

private theorem invRed_reduced (u : List F2Letter) : IsReduced (invRed u) := by
  induction u with
  | nil => trivial
  | cons x xs _ => exact mulRed_reduced (invRed xs) [x.inv] trivial

private theorem mulRed_left_inv (u : List F2Letter) (hu : IsReduced u) :
    mulRed (invRed u) u = [] := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hxs := isReduced_tail hu
    calc mulRed (mulRed (invRed xs) [x.inv]) (x :: xs)
        = mulRed (invRed xs) (mulRed [x.inv] (x :: xs)) :=
            mulRed_assoc (invRed xs) [x.inv] (x :: xs) hu
      _ = mulRed (invRed xs) xs := by
            change mulRed (invRed xs) (consRed x.inv (x :: xs)) = mulRed (invRed xs) xs
            dsimp only [consRed]
            rw [if_pos (F2Letter.inv_inv x)]
      _ = [] := ih hxs

private theorem mulRed_right_inv (u : List F2Letter) :
    mulRed u (invRed u) = [] := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    calc mulRed (x :: xs) (mulRed (invRed xs) [x.inv])
        = consRed x (mulRed xs (mulRed (invRed xs) [x.inv])) := rfl
      _ = consRed x (mulRed (mulRed xs (invRed xs)) [x.inv]) := by
            rw [mulRed_assoc xs (invRed xs) [x.inv] trivial]
      _ = consRed x [x.inv] := by rw [ih]; rfl
      _ = [] := by
            dsimp only [consRed]
            rw [if_pos rfl]

private def freeGrp2 : Grp where
  Carrier := { w : List F2Letter // IsReduced w }
  one := ⟨[], trivial⟩
  mul := fun u v => ⟨mulRed u.val v.val, mulRed_reduced u.val v.val v.property⟩
  inv := fun u => ⟨invRed u.val, invRed_reduced u.val⟩
  mul_assoc := fun a b c => Subtype.ext (mulRed_assoc a.val b.val c.val c.property)
  one_mul := fun _ => Subtype.ext rfl
  mul_one := fun a => Subtype.ext (mulRed_nil_right a.val a.property)
  mul_left_inv := fun a => Subtype.ext (mulRed_left_inv a.val a.property)
  mul_right_inv := fun a => Subtype.ext (mulRed_right_inv a.val)

private theorem mulRed_singleton_length_le (xs : List F2Letter) (c : F2Letter) :
    (mulRed xs [c]).length ≤ xs.length + 1 := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons x ts ih =>
    change (consRed x (mulRed ts [c])).length ≤ ts.length + 2
    cases h : mulRed ts [c] with
    | nil =>
      dsimp only [consRed, List.length]
      omega
    | cons y ys =>
      rw [h] at ih
      dsimp only [consRed]
      split
      · dsimp only [List.length] at ih ⊢
        omega
      · dsimp only [List.length] at ih ⊢
        omega

private theorem commutes_with_letter_all_same (c : F2Letter) :
    ∀ (w : List F2Letter), IsReduced w →
      consRed c w = mulRed w [c] →
      ∀ l ∈ w, l = c ∨ l = c.inv := by
  intro w
  induction w with
  | nil =>
    intro _ _ l hl
    cases hl
  | cons x xs ih =>
    intro hw hcomm l hl
    have hxs : IsReduced xs := isReduced_tail hw
    dsimp only [consRed] at hcomm
    split at hcomm
    · rename_i hcx
      have hcomm_xs : consRed c xs = mulRed xs [c] := by
        have h1 : consRed c xs = consRed c (consRed x (mulRed xs [c])) :=
          congrArg (consRed c) hcomm
        have hxinv : x.inv = c := by rw [← hcx, F2Letter.inv_inv]
        have h2 := consRed_inv_cancel x (mulRed xs [c]) (mulRed_reduced xs [c] trivial)
        rw [hxinv] at h2
        exact h1.trans h2
      rcases List.mem_cons.mp hl with rfl | hmem
      · exact Or.inr hcx.symm
      · exact ih hxs hcomm_xs l hmem
    · change c :: x :: xs = consRed x (mulRed xs [c]) at hcomm
      cases hm : mulRed xs [c] with
      | nil =>
        rw [hm] at hcomm
        cases hcomm
      | cons y ys =>
        rw [hm] at hcomm
        dsimp only [consRed] at hcomm
        split at hcomm
        · have hlen := mulRed_singleton_length_le xs c
          rw [hm] at hlen
          have hlen_eq := congrArg List.length hcomm
          dsimp only [List.length] at hlen hlen_eq
          omega
        · injection hcomm with hcx_eq htail
          have hcomm_xs : consRed c xs = mulRed xs [c] := by
            rw [hm, ← htail, ← hcx_eq]
            cases xs with
            | nil => rfl
            | cons z zs =>
              dsimp only [consRed]
              rw [hcx_eq]
              rw [if_neg hw.1]
          rcases List.mem_cons.mp hl with rfl | hmem
          · exact Or.inl hcx_eq.symm
          · exact ih hxs hcomm_xs l hmem

private theorem freeGrp2_center_trivial (z : Center freeGrp2) :
    z.val = freeGrp2.one := by
  apply Subtype.ext
  change z.val.val = []
  have ha : consRed .aPos z.val.val = mulRed z.val.val [.aPos] :=
    congrArg Subtype.val (z.property ⟨[.aPos], trivial⟩)
  have hb : consRed .bPos z.val.val = mulRed z.val.val [.bPos] :=
    congrArg Subtype.val (z.property ⟨[.bPos], trivial⟩)
  cases hw : z.val.val with
  | nil => rfl
  | cons x xs =>
    rw [hw] at ha hb
    have hred : IsReduced (x :: xs) := hw ▸ z.val.property
    have h1 := commutes_with_letter_all_same .aPos (x :: xs) hred ha x List.mem_cons_self
    have h2 := commutes_with_letter_all_same .bPos (x :: xs) hred hb x List.mem_cons_self
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h

private theorem pillar3 :
    (∀ G : Grp,
      ∃ γ : NerveHtpy (nerveId G) (nerveId G) → Center G,
        (∀ ht, (γ ht).val = ht.h0) ∧ IsBijective γ) ∧
    (∃ G : Grp,
      (∃ a b : G.Carrier, G.mul a b ≠ G.mul b a) ∧
      (∀ z : Center G, z.val = G.one) ∧
      (∀ ht : NerveHtpy (nerveId G) (nerveId G), ht.h0 = G.one)) ∧
    (∃ ht : NerveHtpy (nerveId z2TorusGrp) (nerveId z2TorusGrp),
      ht.h0 ≠ z2TorusGrp.one) := by
  refine ⟨fun G => ⟨selfHtpyToCenter G, fun _ => rfl, selfHtpy_bijective G⟩, ?_, ?_⟩
  · refine ⟨freeGrp2, ?_, freeGrp2_center_trivial, ?_⟩
    · refine ⟨⟨[.aPos], trivial⟩, ⟨[.bPos], trivial⟩, ?_⟩
      intro h
      have hval := congrArg Subtype.val h
      cases hval
    · intro ht
      exact freeGrp2_center_trivial (selfHtpyToCenter freeGrp2 ht)
  · refine ⟨{
      h0 := (1, 0)
      diag := fun x => (x.1 + 1, x.2 + 0)
      lower_tri := fun _ => rfl
      upper_tri := fun x => Prod.ext (Int.add_comm 1 x.1) (Int.add_comm 0 x.2)
    }, ?_⟩
    intro h
    cases h

/-! ## Section 4: Sharpness — Failure Without Asphericity -/

private def alphaZ2 : MapToKA2 z2Grp z2Ab where
  c2 := fun g₁ g₂ => g₁ && g₂
  s0_deg := fun g => by cases g <;> rfl
  s1_deg := fun g => by cases g <;> rfl
  d3_cond := fun g₁ g₂ g₃ => by cases g₁ <;> cases g₂ <;> cases g₃ <;> rfl

private theorem alphaZ2_not_nullhtpy :
    ¬ HtpyToKA2 (zeroMapToKA2 z2Grp z2Ab) alphaZ2 := by
  rintro ⟨β, h0, h⟩
  have h0' : β false = false := h0
  have h11 : xor true false = xor (β true) (xor (β false) (β true)) := h true true
  rw [h0'] at h11
  cases hb : β true <;> rw [hb] at h11 <;> cases h11

private def phiZ2 : ProdSelfMap z2Grp z2Ab where
  onBase := nerveId z2Grp
  onFiber := fun g₁ g₂ a => xor a (g₁ && g₂)
  fiber_s0 := fun g => by cases g <;> rfl
  fiber_s1 := fun g => by cases g <;> rfl
  fiber_d3 := fun g₁ g₂ g₃ a₀ a₁ a₂ a₃ ha => by
    cases g₁ <;> cases g₂ <;> cases g₃ <;>
      cases a₀ <;> cases a₁ <;> cases a₂ <;> cases a₃ <;>
      first | rfl | cases ha

private theorem phiZ2_invol :
    prodSelfComp phiZ2 phiZ2 = prodSelfId z2Grp z2Ab := by
  have hf : (prodSelfComp phiZ2 phiZ2).onFiber = (prodSelfId z2Grp z2Ab).onFiber := by
    funext g₁ g₂ a
    cases g₁ <;> cases g₂ <;> cases a <;> rfl
  have hb : (prodSelfComp phiZ2 phiZ2).onBase = (prodSelfId z2Grp z2Ab).onBase :=
    nerveMap_ext (fun _ => rfl)
  cases hc : prodSelfComp phiZ2 phiZ2
  cases hi : prodSelfId z2Grp z2Ab
  rw [hc, hi] at hb hf
  dsimp only at hb hf
  cases hb
  cases hf
  rfl

private theorem phiZ2_not_htpy_id :
    ¬ ProdSelfHtpy (prodSelfId z2Grp z2Ab) phiZ2 := by
  rintro ⟨_, β, h0, h⟩
  have h0' : β false = false := h0
  have h11 : xor (xor false true) false = xor (β true) (xor (β false) (β true)) := h true true false
  rw [h0'] at h11
  cases hb : β true <;> rw [hb] at h11 <;> cases h11

private theorem pillar4 :
    (∃ f : MapToKA2 z2Grp z2Ab, ¬ HtpyToKA2 (zeroMapToKA2 z2Grp z2Ab) f) ∧
    (∃ Φ : ProdSelfMap z2Grp z2Ab,
      prodSelfComp Φ Φ = prodSelfId z2Grp z2Ab ∧
      Φ.onBase = nerveId z2Grp ∧
      (∀ a : Bool, Φ.onFiber false false a = a) ∧
      ¬ ProdSelfHtpy (prodSelfId z2Grp z2Ab) Φ) :=
  ⟨⟨alphaZ2, alphaZ2_not_nullhtpy⟩,
   ⟨phiZ2, phiZ2_invol, rfl, fun a => by cases a <;> rfl, phiZ2_not_htpy_id⟩⟩

end OMA.P_mo_207758

/-- Verified constructive proof of the four-pillar Dehn-Nielsen-Baer theorem. -/
theorem OMA.solution : type_of% @OMA.S_mo_207758.main :=
  ⟨OMA.P_mo_207758.pillar1, OMA.P_mo_207758.pillar2, OMA.P_mo_207758.pillar3, OMA.P_mo_207758.pillar4⟩
