import OMAStatements.S_mo_195719

open OMA.S_mo_195719

/-!
# Proof of `mo-195719`: Cohomology Spectral Sequence over `k[t]`

1. First-principles `k[t]`-module algebra and `tPow` laws.
2. Exact convergence `0 → E_∞^{1,0}(E) → H^1(Tot(E)) → E_∞^{0,1}(E) → 0` for
   every 2-column cochain double complex `E` over `k[t]`.
3. Splitting under a `k[t]`-linear section and torsion-exponent additivity
   `t^(m+n) · B = 0`.
4. Explicit 2-column double complexes `E_ext` and `E_split` over an arbitrary
   field `k` having isomorphic `E_∞`-pages (`k[t]/(t)` in both bidegrees)
   yet non-isomorphic total cohomologies (`k[t]/(t^2)` vs. `k[t]/(t) ⊕ k[t]/(t)`).
-/

/-! ## Section 1: Basic `k[t]`-module algebra -/

private theorem mod_add_zero {k : FieldK} (M : KtMod k) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_right_neg {k : FieldK} (M : KtMod k) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_add_left_cancel {k : FieldK} (M : KtMod k) {a b c : M.Carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 : M.add (M.neg a) (M.add a b) = M.add (M.neg a) (M.add a c) := by rw [h]
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem mod_neg_zero {k : FieldK} (M : KtMod k) : M.neg M.zero = M.zero := by
  apply mod_add_left_cancel M (a := M.zero)
  rw [mod_add_right_neg, M.zero_add]

private theorem mod_neg_add {k : FieldK} (M : KtMod k) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply mod_add_left_cancel M (a := M.add x y)
  rw [mod_add_right_neg, M.add_assoc, ← M.add_assoc y (M.neg x) (M.neg y),
      M.add_comm y (M.neg x), M.add_assoc (M.neg x) y (M.neg y),
      mod_add_right_neg, mod_add_zero, mod_add_right_neg]

private theorem mod_sub_eq_zero {k : FieldK} (M : KtMod k) {x y : M.Carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 : M.add (M.add x (M.neg y)) y = M.add M.zero y := by rw [h]
  rw [M.add_assoc, M.add_left_neg, mod_add_zero, M.zero_add] at h1
  exact h1


private theorem k_add_right_neg (k : FieldK) (a : k.Carrier) :
    k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

private theorem k_neg_zero (k : FieldK) : k.neg k.zero = k.zero := by
  have h : k.add k.zero (k.neg k.zero) = k.zero := k_add_right_neg k k.zero
  rw [k.zero_add] at h
  exact h

private theorem k_mul_zero (k : FieldK) (c : k.Carrier) : k.mul c k.zero = k.zero := by
  have h := k.left_distrib c k.zero k.zero
  rw [k.zero_add] at h
  have h1 : k.add (k.neg (k.mul c k.zero)) (k.mul c k.zero) =
      k.add (k.neg (k.mul c k.zero)) (k.add (k.mul c k.zero) (k.mul c k.zero)) := by
    rw [← h]
  rw [k.add_left_neg, ← k.add_assoc, k.add_left_neg, k.zero_add] at h1
  exact h1.symm

private theorem hom_map_zero {k : FieldK} {A B : KtMod k} (f : KtHom A B) :
    f.toFun A.zero = B.zero := by
  apply mod_add_left_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, mod_add_zero]

private theorem hom_map_neg {k : FieldK} {A B : KtMod k} (f : KtHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply mod_add_left_cancel B (a := f.toFun x)
  rw [← f.map_add, mod_add_right_neg, hom_map_zero, mod_add_right_neg]

private theorem mod_tAct_zero {k : FieldK} (M : KtMod k) : M.tAct M.zero = M.zero := by
  apply mod_add_left_cancel M (a := M.tAct M.zero)
  rw [← M.tAct_add, M.zero_add, mod_add_zero]

private theorem tPow_add {k : FieldK} (M : KtMod k) (m n : Nat) (x : M.Carrier) :
    tPow M (m + n) x = tPow M m (tPow M n x) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    rw [Nat.succ_add]
    change M.tAct (tPow M (m + n) x) = M.tAct (tPow M m (tPow M n x))
    rw [ih]

private theorem hom_map_tPow {k : FieldK} {A B : KtMod k} (f : KtHom A B) (m : Nat)
    (x : A.Carrier) : f.toFun (tPow A m x) = tPow B m (f.toFun x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change f.toFun (A.tAct (tPow A m x)) = B.tAct (tPow B m (f.toFun x))
    rw [f.map_tAct, ih]

private def iso_trans {k : FieldK} {A B C : KtMod k}
    (f : KtIso A B) (g : KtIso B C) : KtIso A C where
  toHom :=
    { toFun := fun x => g.toHom.toFun (f.toHom.toFun x)
      map_add := fun x y => by rw [f.toHom.map_add, g.toHom.map_add]
      map_smul := fun c x => by rw [f.toHom.map_smul, g.toHom.map_smul]
      map_tAct := fun x => by rw [f.toHom.map_tAct, g.toHom.map_tAct] }
  invHom :=
    { toFun := fun z => f.invHom.toFun (g.invHom.toFun z)
      map_add := fun x y => by rw [g.invHom.map_add, f.invHom.map_add]
      map_smul := fun c x => by rw [g.invHom.map_smul, f.invHom.map_smul]
      map_tAct := fun x => by rw [g.invHom.map_tAct, f.invHom.map_tAct] }
  left_inv := fun x => by dsimp only; rw [g.left_inv, f.left_inv]
  right_inv := fun z => by dsimp only; rw [f.right_inv, g.right_inv]

private def iso_symm {k : FieldK} {A B : KtMod k} (f : KtIso A B) : KtIso B A where
  toHom := f.invHom
  invHom := f.toHom
  left_inv := f.right_inv
  right_inv := f.left_inv

/-! ## Section 2: Canonical Mayer-Vietoris short exact sequence `0 → E_∞^{1,0} → H^1(Tot) → E_∞^{0,1} → 0` -/

private def mvIncl {k : FieldK} (E : TwoColDoubleComplex k) :
    KtHom (EInf10 E) (H1Tot E) where
  toFun := Quotient.lift
    (fun z => Quotient.mk _ ⟨(E.E01.zero, z.1),
      ⟨hom_map_zero E.dv01, by dsimp only; rw [z.2, hom_map_zero]⟩⟩)
    (by
      intro z1 z2 hrel
      rcases hrel with ⟨x, hx0, hx1⟩
      apply Quotient.sound
      refine ⟨x, ?_, ?_⟩
      · dsimp only [SubmodAsMod, DirectSum]
        rw [hx0, mod_neg_zero, E.E01.zero_add]
      · exact hx1)
  map_add := fun a b => Quotient.inductionOn₂ a b (fun z1 z2 => by
    apply Quotient.sound
    refine ⟨E.E00.zero, ?_, ?_⟩
    · dsimp only [SubmodAsMod, DirectSum]
      rw [hom_map_zero, E.E01.zero_add, E.E01.zero_add, mod_neg_zero]
    · dsimp only [SubmodAsMod, DirectSum]
      rw [hom_map_zero, mod_add_right_neg])
  map_smul := fun c a => Quotient.inductionOn a (fun z => by
    apply Quotient.sound
    refine ⟨E.E00.zero, ?_, ?_⟩
    · dsimp only [SubmodAsMod, DirectSum]
      have hs0 : E.E01.smul c E.E01.zero = E.E01.zero := by
        apply mod_add_left_cancel E.E01 (a := E.E01.smul c E.E01.zero)
        rw [← E.E01.smul_add, E.E01.zero_add, mod_add_zero]
      rw [hom_map_zero, hs0, mod_neg_zero, E.E01.zero_add]
    · dsimp only [SubmodAsMod, DirectSum]
      rw [hom_map_zero, mod_add_right_neg])
  map_tAct := fun a => Quotient.inductionOn a (fun z => by
    apply Quotient.sound
    refine ⟨E.E00.zero, ?_, ?_⟩
    · dsimp only [SubmodAsMod, DirectSum]
      rw [hom_map_zero, mod_tAct_zero, mod_neg_zero, E.E01.zero_add]
    · dsimp only [SubmodAsMod, DirectSum]
      rw [hom_map_zero, mod_add_right_neg])

private def mvProj {k : FieldK} (E : TwoColDoubleComplex k) :
    KtHom (H1Tot E) (EInf01 E) where
  toFun := Quotient.lift
    (fun p => Quotient.mk _ ⟨p.1.1, ⟨p.2.1, ⟨p.1.2, p.2.2⟩⟩⟩)
    (by
      intro p1 p2 hrel
      rcases hrel with ⟨x, hx0, _⟩
      apply Quotient.sound
      exact ⟨x, hx0⟩)
  map_add := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)
  map_smul := fun _ a => Quotient.inductionOn a (fun _ => rfl)
  map_tAct := fun a => Quotient.inductionOn a (fun _ => rfl)

private theorem mv_short_exact {k : FieldK} (E : TwoColDoubleComplex k) :
    IsShortExact (mvIncl E) (mvProj E) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of mvIncl
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun z1 z2 h => ?_) hab
    have hrel := Quotient.exact h
    rcases hrel with ⟨x, hx0, hx1⟩
    apply Quotient.sound
    refine ⟨x, ?_, hx1⟩
    dsimp only [SubmodAsMod, DirectSum] at hx0
    rw [mod_neg_zero, E.E01.zero_add] at hx0
    exact hx0
  · -- Surjectivity of mvProj
    intro c
    refine Quotient.inductionOn c (fun y => ?_)
    rcases y.2.2 with ⟨z, hz⟩
    exact ⟨Quotient.mk _ ⟨(y.1, z), ⟨y.2.1, hz⟩⟩, rfl⟩
  · -- Exactness at H1Tot
    intro b
    refine Quotient.inductionOn b (fun p => ?_)
    constructor
    · intro hzero
      have hrel := Quotient.exact hzero
      rcases hrel with ⟨x, hx⟩
      dsimp only [SubmodAsMod] at hx
      rw [mod_neg_zero, mod_add_zero] at hx
      let z' : E.E10.Carrier := E.E10.add p.1.2 (E.E10.neg (E.dh0.toFun x))
      have hz' : E.dv10.toFun z' = E.E11.zero := by
        dsimp only [z']
        rw [E.dv10.map_add, hom_map_neg, p.2.2, ← E.comm0, hx, mod_add_right_neg]
      refine ⟨Quotient.mk _ ⟨z', hz'⟩, ?_⟩
      apply Quotient.sound
      refine ⟨E.E00.neg x, ?_, ?_⟩
      · dsimp only [SubmodAsMod, DirectSum]
        rw [hom_map_neg, hx, E.E01.zero_add]
      · dsimp only [SubmodAsMod, DirectSum, z']
        rw [hom_map_neg, E.E10.add_comm p.1.2 (E.E10.neg (E.dh0.toFun x)),
            E.E10.add_assoc, mod_add_right_neg, mod_add_zero]
    · rintro ⟨a, ha⟩
      rw [← ha]
      refine Quotient.inductionOn a (fun _ => rfl)

/-! ## Section 3: Splitting under a section and torsion bounds -/

private theorem short_exact_split {k : FieldK} {A B C : KtMod k}
    (i : KtHom A B) (p : KtHom B C) (hex : IsShortExact i p)
    (s : KtHom C B) (hsec : ∀ c, p.toFun (s.toFun c) = c) :
    Nonempty (KtIso B (DirectSum A C)) := by
  rcases hex with ⟨hinj, _, hexact⟩
  have hex_r : ∀ b : B.Carrier, ∃ a : A.Carrier,
      i.toFun a = B.add b (B.neg (s.toFun (p.toFun b))) := by
    intro b
    apply (hexact _).mp
    rw [p.map_add, hom_map_neg, hsec, mod_add_right_neg]
  let rFun : B.Carrier → A.Carrier := fun b => Classical.choose (hex_r b)
  have hrSpec : ∀ b : B.Carrier,
      i.toFun (rFun b) = B.add b (B.neg (s.toFun (p.toFun b))) :=
    fun b => Classical.choose_spec (hex_r b)
  have hr_add : ∀ b1 b2, rFun (B.add b1 b2) = A.add (rFun b1) (rFun b2) := by
    intro b1 b2
    apply hinj
    rw [i.map_add, hrSpec, hrSpec, hrSpec, p.map_add, s.map_add, mod_neg_add]
    rw [B.add_assoc b1 b2, ← B.add_assoc b2 (B.neg (s.toFun (p.toFun b1))),
        B.add_comm b2 (B.neg (s.toFun (p.toFun b1))), B.add_assoc (B.neg (s.toFun (p.toFun b1))),
        ← B.add_assoc b1]
  have hr_smul : ∀ c b, rFun (B.smul c b) = A.smul c (rFun b) := by
    intro c b
    apply hinj
    rw [i.map_smul, hrSpec, hrSpec, p.map_smul, s.map_smul, B.smul_add]
    have hsn : B.neg (B.smul c (s.toFun (p.toFun b))) =
        B.smul c (B.neg (s.toFun (p.toFun b))) := by
      apply mod_add_left_cancel B (a := B.smul c (s.toFun (p.toFun b)))
      have hs0 : B.smul c B.zero = B.zero := by
        apply mod_add_left_cancel B (a := B.smul c B.zero)
        rw [← B.smul_add, B.zero_add, mod_add_zero]
      rw [mod_add_right_neg, ← B.smul_add, mod_add_right_neg, hs0]
    rw [hsn]
  have hr_tAct : ∀ b, rFun (B.tAct b) = A.tAct (rFun b) := by
    intro b
    apply hinj
    rw [i.map_tAct, hrSpec, hrSpec, p.map_tAct, s.map_tAct, B.tAct_add]
    have htn : B.neg (B.tAct (s.toFun (p.toFun b))) =
        B.tAct (B.neg (s.toFun (p.toFun b))) := by
      apply mod_add_left_cancel B (a := B.tAct (s.toFun (p.toFun b)))
      rw [mod_add_right_neg, ← B.tAct_add, mod_add_right_neg, mod_tAct_zero]
    rw [htn]
  refine ⟨{
    toHom :=
      { toFun := fun b => (rFun b, p.toFun b)
        map_add := fun b1 b2 => Prod.ext (hr_add b1 b2) (p.map_add b1 b2)
        map_smul := fun c b => Prod.ext (hr_smul c b) (p.map_smul c b)
        map_tAct := fun b => Prod.ext (hr_tAct b) (p.map_tAct b) }
    invHom :=
      { toFun := fun q => B.add (i.toFun q.1) (s.toFun q.2)
        map_add := fun q1 q2 => by
          dsimp only [DirectSum]
          rw [i.map_add, s.map_add, B.add_assoc (i.toFun q1.1) (i.toFun q2.1),
              ← B.add_assoc (i.toFun q2.1) (s.toFun q1.2),
              B.add_comm (i.toFun q2.1) (s.toFun q1.2),
              B.add_assoc (s.toFun q1.2), ← B.add_assoc (i.toFun q1.1)]
        map_smul := fun c q => by
          dsimp only [DirectSum]
          rw [i.map_smul, s.map_smul, B.smul_add]
        map_tAct := fun q => by
          dsimp only [DirectSum]
          rw [i.map_tAct, s.map_tAct, B.tAct_add] }
    left_inv := fun b => by
      dsimp only
      rw [hrSpec, B.add_assoc, B.add_left_neg, mod_add_zero]
    right_inv := fun q => by
      rcases q with ⟨a, c⟩
      apply Prod.ext
      · dsimp only
        apply hinj
        have hpq : p.toFun (B.add (i.toFun a) (s.toFun c)) = c := by
          rw [p.map_add, (hexact (i.toFun a)).mpr ⟨a, rfl⟩, C.zero_add, hsec]
        rw [hrSpec, hpq, B.add_assoc, mod_add_right_neg, mod_add_zero]
      · dsimp only
        rw [p.map_add, (hexact (i.toFun a)).mpr ⟨a, rfl⟩, C.zero_add, hsec] }⟩

private theorem short_exact_torsion_bound {k : FieldK} {A B C : KtMod k}
    (i : KtHom A B) (p : KtHom B C) (hex : IsShortExact i p)
    (m n : Nat) (hA : ∀ a, tPow A m a = A.zero) (hC : ∀ c, tPow C n c = C.zero) :
    ∀ b, tPow B (m + n) b = B.zero := by
  intro b
  have hp0 : p.toFun (tPow B n b) = C.zero := by
    rw [hom_map_tPow, hC]
  rcases (hex.2.2 (tPow B n b)).mp hp0 with ⟨a, ha⟩
  rw [tPow_add, ← ha, ← hom_map_tPow, hA, hom_map_zero]

/-! ## Section 4: Explicit counterexamples `E_ext` and `E_split` over arbitrary `k` -/

private def ZeroMod (k : FieldK) : KtMod k where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  tAct _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl
  tAct_add _ _ := rfl
  tAct_smul _ _ := rfl

private def zeroHom {k : FieldK} (A B : KtMod k) : KtHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm
  map_smul c _ := by
    apply mod_add_left_cancel B (a := B.smul c B.zero)
    rw [← B.smul_add, B.zero_add, mod_add_zero]
  map_tAct _ := (mod_tAct_zero B).symm

private def idHom {k : FieldK} (A : KtMod k) : KtHom A A where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_tAct _ := rfl

private def tMulKt2 (k : FieldK) : KtHom (ModKt2 k) (ModKt2 k) where
  toFun p := (k.zero, p.1)
  map_add _ _ := Prod.ext (k.zero_add k.zero).symm rfl
  map_smul c _ := Prod.ext (by
    have h0 : k.mul c k.zero = k.zero := by
      have h := k.left_distrib c k.zero k.zero
      rw [k.zero_add] at h
      have h1 : k.add (k.neg (k.mul c k.zero)) (k.mul c k.zero) =
          k.add (k.neg (k.mul c k.zero)) (k.add (k.mul c k.zero) (k.mul c k.zero)) := by
        rw [← h]
      rw [k.add_left_neg, ← k.add_assoc, k.add_left_neg, k.zero_add] at h1
      exact h1.symm
    exact h0.symm) rfl
  map_tAct _ := rfl

/-- Non-split 2-column double complex realizing `E_∞^{1,0} ≅ k[t]/(t)`,
    `E_∞^{0,1} ≅ k[t]/(t)`, and `H^1(Tot) ≅ k[t]/(t^2)`. -/
private def EExt (k : FieldK) : TwoColDoubleComplex k where
  E00 := ZeroMod k
  E01 := ModKt2 k
  E02 := ZeroMod k
  E10 := ModKt2 k
  E11 := ModKt2 k
  E12 := ZeroMod k
  dv00 := zeroHom (ZeroMod k) (ModKt2 k)
  dv01 := zeroHom (ModKt2 k) (ZeroMod k)
  dv10 := tMulKt2 k
  dv11 := zeroHom (ModKt2 k) (ZeroMod k)
  dh0 := zeroHom (ZeroMod k) (ModKt2 k)
  dh1 := idHom (ModKt2 k)
  dh2 := zeroHom (ZeroMod k) (ZeroMod k)
  dv0_sq _ := rfl
  dv1_sq _ := rfl
  comm0 _ := rfl
  comm1 _ := rfl

/-- Split 2-column double complex realizing `E_∞^{1,0} ≅ k[t]/(t)`,
    `E_∞^{0,1} ≅ k[t]/(t)`, and `H^1(Tot) ≅ k[t]/(t) ⊕ k[t]/(t)`. -/
private def ESplit (k : FieldK) : TwoColDoubleComplex k where
  E00 := ZeroMod k
  E01 := ModKt1 k
  E02 := ZeroMod k
  E10 := ModKt1 k
  E11 := ZeroMod k
  E12 := ZeroMod k
  dv00 := zeroHom (ZeroMod k) (ModKt1 k)
  dv01 := zeroHom (ModKt1 k) (ZeroMod k)
  dv10 := zeroHom (ModKt1 k) (ZeroMod k)
  dv11 := zeroHom (ZeroMod k) (ZeroMod k)
  dh0 := zeroHom (ZeroMod k) (ModKt1 k)
  dh1 := zeroHom (ModKt1 k) (ZeroMod k)
  dh2 := zeroHom (ZeroMod k) (ZeroMod k)
  dv0_sq _ := rfl
  dv1_sq _ := rfl
  comm0 _ := rfl
  comm1 _ := rfl

private def isoEExt10 (k : FieldK) : KtIso (EInf10 (EExt k)) (ModKt1 k) where
  toHom :=
    { toFun := Quotient.lift (fun z => z.1.2) (by
        intro z1 z2 ⟨_, _, hx⟩
        dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2] at hx
        have h2 : k.add z1.1.2 (k.neg z2.1.2) = k.zero := (congrArg Prod.snd hx).symm
        exact mod_sub_eq_zero (ModKt1 k) h2)
      map_add := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)
      map_smul := fun _ a => Quotient.inductionOn a (fun _ => rfl)
      map_tAct := fun a => Quotient.inductionOn a (fun z => by
        have hz1 : z.1.1 = k.zero := congrArg Prod.snd z.2
        exact hz1) }
  invHom :=
    { toFun := fun b => Quotient.mk _ ⟨(k.zero, b), rfl⟩
      map_add := fun b1 b2 => by
        apply Quotient.sound
        refine ⟨(), rfl, ?_⟩
        apply Prod.ext
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
          rw [k.zero_add, k.zero_add, k_neg_zero k]
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
          exact (k_add_right_neg k (k.add b1 b2)).symm
      map_smul := fun c b => by
        apply Quotient.sound
        refine ⟨(), rfl, ?_⟩
        apply Prod.ext
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
          have h0 : k.mul c k.zero = k.zero := k_mul_zero k c
          rw [h0, k_neg_zero k, k.zero_add]
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
          exact (k_add_right_neg k (k.mul c b)).symm
      map_tAct := fun _ => by
        apply Quotient.sound
        refine ⟨(), rfl, ?_⟩
        apply Prod.ext
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
          rw [k_neg_zero k, k.zero_add]
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2, ModKt1]
          rw [k_neg_zero k, k.zero_add] }
  left_inv := fun a => Quotient.inductionOn a (fun z => by
    apply Quotient.sound
    refine ⟨(), rfl, ?_⟩
    have hz1 : z.1.1 = k.zero := congrArg Prod.snd z.2
    apply Prod.ext
    · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
      rw [hz1, k_neg_zero k, k.zero_add]
    · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
      exact (k_add_right_neg k z.1.2).symm)
  right_inv := fun _ => rfl

private def isoEExt01 (k : FieldK) : KtIso (EInf01 (EExt k)) (ModKt1 k) where
  toHom :=
    { toFun := Quotient.lift (fun y => y.1.2) (by
        intro y1 y2 ⟨_, hx⟩
        dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2] at hx
        have h2 : k.add y1.1.2 (k.neg y2.1.2) = k.zero := (congrArg Prod.snd hx).symm
        exact mod_sub_eq_zero (ModKt1 k) h2)
      map_add := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)
      map_smul := fun _ a => Quotient.inductionOn a (fun _ => rfl)
      map_tAct := fun a => Quotient.inductionOn a (fun y => by
        rcases y.2.2 with ⟨z, hz⟩
        exact (congrArg Prod.fst hz).symm) }
  invHom :=
    { toFun := fun b => Quotient.mk _ ⟨(k.zero, b), ⟨rfl, ⟨(b, k.zero), rfl⟩⟩⟩
      map_add := fun b1 b2 => by
        apply Quotient.sound
        refine ⟨(), ?_⟩
        apply Prod.ext
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
          rw [k.zero_add, k.zero_add, k_neg_zero k]
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
          exact (k_add_right_neg k (k.add b1 b2)).symm
      map_smul := fun c b => by
        apply Quotient.sound
        refine ⟨(), ?_⟩
        apply Prod.ext
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
          have h0 : k.mul c k.zero = k.zero := k_mul_zero k c
          rw [h0, k_neg_zero k, k.zero_add]
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
          exact (k_add_right_neg k (k.mul c b)).symm
      map_tAct := fun _ => by
        apply Quotient.sound
        refine ⟨(), ?_⟩
        apply Prod.ext
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
          rw [k_neg_zero k, k.zero_add]
        · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2, ModKt1]
          rw [k_neg_zero k, k.zero_add] }
  left_inv := fun a => Quotient.inductionOn a (fun y => by
    apply Quotient.sound
    refine ⟨(), ?_⟩
    rcases y.2.2 with ⟨z, hz⟩
    have hy1 : y.1.1 = k.zero := (congrArg Prod.fst hz).symm
    apply Prod.ext
    · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
      rw [hy1, k_neg_zero k, k.zero_add]
    · dsimp only [SubmodAsMod, EExt, zeroHom, ModKt2]
      exact (k_add_right_neg k y.1.2).symm)
  right_inv := fun _ => rfl

private def isoESplit10 (k : FieldK) : KtIso (EInf10 (ESplit k)) (ModKt1 k) where
  toHom :=
    { toFun := Quotient.lift (fun z => z.1) (by
        intro z1 z2 ⟨_, _, hx⟩
        dsimp only [SubmodAsMod, ESplit, zeroHom] at hx
        exact mod_sub_eq_zero (ModKt1 k) hx.symm)
      map_add := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)
      map_smul := fun _ a => Quotient.inductionOn a (fun _ => rfl)
      map_tAct := fun a => Quotient.inductionOn a (fun _ => rfl) }
  invHom :=
    { toFun := fun b => Quotient.mk _ ⟨b, rfl⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_tAct := fun _ => rfl }
  left_inv := fun a => Quotient.inductionOn a (fun _ => rfl)
  right_inv := fun _ => rfl

private def isoESplit01 (k : FieldK) : KtIso (EInf01 (ESplit k)) (ModKt1 k) where
  toHom :=
    { toFun := Quotient.lift (fun y => y.1) (by
        intro y1 y2 ⟨_, hx⟩
        dsimp only [SubmodAsMod, ESplit, zeroHom] at hx
        exact mod_sub_eq_zero (ModKt1 k) hx.symm)
      map_add := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)
      map_smul := fun _ a => Quotient.inductionOn a (fun _ => rfl)
      map_tAct := fun a => Quotient.inductionOn a (fun _ => rfl) }
  invHom :=
    { toFun := fun b => Quotient.mk _ ⟨b, ⟨rfl, ⟨k.zero, rfl⟩⟩⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_tAct := fun _ => rfl }
  left_inv := fun a => Quotient.inductionOn a (fun _ => rfl)
  right_inv := fun _ => rfl

private def isoH1Ext (k : FieldK) : KtIso (H1Tot (EExt k)) (ModKt2 k) where
  toHom :=
    { toFun := Quotient.lift (fun p => (p.1.1.2, p.1.2.2)) (by
        intro p1 p2 ⟨_, hx0, hx1⟩
        dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2] at hx0 hx1
        apply Prod.ext
        · exact mod_sub_eq_zero (ModKt1 k) (congrArg Prod.snd hx0).symm
        · exact mod_sub_eq_zero (ModKt1 k) (congrArg Prod.snd hx1).symm)
      map_add := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)
      map_smul := fun _ a => Quotient.inductionOn a (fun _ => rfl)
      map_tAct := fun a => Quotient.inductionOn a (fun p => by
        have h1 : p.1.1.1 = k.zero := (congrArg Prod.fst p.2.2).symm
        have h2 : p.1.2.1 = p.1.1.2 := congrArg Prod.snd p.2.2
        exact Prod.ext h1 h2) }
  invHom :=
    { toFun := fun q => Quotient.mk _ ⟨((k.zero, q.1), (q.1, q.2)), ⟨rfl, rfl⟩⟩
      map_add := fun q1 q2 => by
        apply Quotient.sound
        refine ⟨(), ?_, ?_⟩
        · apply Prod.ext
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            rw [k.zero_add, k.zero_add, k_neg_zero k]
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            exact (k_add_right_neg k (k.add q1.1 q2.1)).symm
        · apply Prod.ext
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            exact (k_add_right_neg k (k.add q1.1 q2.1)).symm
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            exact (k_add_right_neg k (k.add q1.2 q2.2)).symm
      map_smul := fun c q => by
        apply Quotient.sound
        refine ⟨(), ?_, ?_⟩
        · apply Prod.ext
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            have h0 : k.mul c k.zero = k.zero := k_mul_zero k c
            rw [h0, k_neg_zero k, k.zero_add]
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            exact (k_add_right_neg k (k.mul c q.1)).symm
        · apply Prod.ext
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            exact (k_add_right_neg k (k.mul c q.1)).symm
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            exact (k_add_right_neg k (k.mul c q.2)).symm
      map_tAct := fun q => by
        apply Quotient.sound
        refine ⟨(), ?_, ?_⟩
        · apply Prod.ext
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            rw [k_neg_zero k, k.zero_add]
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            rw [k_neg_zero k, k.zero_add]
        · apply Prod.ext
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            rw [k_neg_zero k, k.zero_add]
          · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
            exact (k_add_right_neg k q.1).symm }
  left_inv := fun a => Quotient.inductionOn a (fun p => by
    apply Quotient.sound
    have h1 : p.1.1.1 = k.zero := (congrArg Prod.fst p.2.2).symm
    have h2 : p.1.2.1 = p.1.1.2 := congrArg Prod.snd p.2.2
    refine ⟨(), ?_, ?_⟩
    · apply Prod.ext
      · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
        rw [h1, k_neg_zero k, k.zero_add]
      · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
        exact (k_add_right_neg k p.1.1.2).symm
    · apply Prod.ext
      · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
        rw [h2]
        exact (k_add_right_neg k p.1.1.2).symm
      · dsimp only [SubmodAsMod, DirectSum, EExt, zeroHom, ModKt2]
        exact (k_add_right_neg k p.1.2.2).symm)
  right_inv := fun _ => rfl

private def isoH1Split (k : FieldK) :
    KtIso (H1Tot (ESplit k)) (DirectSum (ModKt1 k) (ModKt1 k)) where
  toHom :=
    { toFun := Quotient.lift (fun p => p.1) (by
        intro p1 p2 ⟨_, hx0, hx1⟩
        dsimp only [SubmodAsMod, DirectSum, ESplit, zeroHom] at hx0 hx1
        exact Prod.ext (mod_sub_eq_zero (ModKt1 k) hx0.symm)
                       (mod_sub_eq_zero (ModKt1 k) hx1.symm))
      map_add := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)
      map_smul := fun _ a => Quotient.inductionOn a (fun _ => rfl)
      map_tAct := fun a => Quotient.inductionOn a (fun _ => rfl) }
  invHom :=
    { toFun := fun q => Quotient.mk _ ⟨q, ⟨rfl, rfl⟩⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_tAct := fun _ => rfl }
  left_inv := fun a => Quotient.inductionOn a (fun _ => rfl)
  right_inv := fun _ => rfl

private theorem h1_ext_not_iso_split (k : FieldK) :
    ¬ Nonempty (KtIso (H1Tot (EExt k)) (H1Tot (ESplit k))) := by
  rintro ⟨φ⟩
  let ψ : KtIso (ModKt2 k) (DirectSum (ModKt1 k) (ModKt1 k)) :=
    iso_trans (iso_symm (isoH1Ext k)) (iso_trans φ (isoH1Split k))
  have ht : ψ.toHom.toFun (k.zero, k.one) = (k.zero, k.zero) := by
    have h := ψ.toHom.map_tAct (k.one, k.zero)
    exact h
  have h0 : ψ.toHom.toFun (k.zero, k.zero) = (k.zero, k.zero) :=
    hom_map_zero ψ.toHom
  have heq : (k.zero, k.one) = (k.zero, k.zero) := by
    have h1 := ψ.left_inv (k.zero, k.one)
    have h2 := ψ.left_inv (k.zero, k.zero)
    rw [ht, ← h0, h2] at h1
    exact h1.symm
  exact k.one_ne_zero (congrArg Prod.snd heq)

/-! ## Section 5: Main solution -/

theorem OMA.solution : type_of% @OMA.S_mo_195719.main := by
  intro k
  refine ⟨fun E => ⟨mvIncl E, mvProj E, mv_short_exact E⟩,
          fun A B C i p hex =>
            ⟨fun s hsec => short_exact_split i p hex s hsec,
             fun m n hA hC => short_exact_torsion_bound i p hex m n hA hC⟩,
          ⟨EExt k, ESplit k,
            ⟨isoEExt10 k⟩, ⟨isoEExt01 k⟩,
            ⟨isoESplit10 k⟩, ⟨isoESplit01 k⟩,
            ⟨isoH1Ext k⟩, ⟨isoH1Split k⟩,
            h1_ext_not_iso_split k⟩⟩
