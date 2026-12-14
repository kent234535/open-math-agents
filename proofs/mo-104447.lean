import OMAStatements.S_mo_104447

namespace OMA.P_mo_104447

open OMA.S_mo_104447

/-! ### Basic R-module, DG-algebra, and `InIdealMul` lemmas -/

private theorem rmod_add_zero {R : CommRing} (M : RMod R) (a : M.carrier) :
    M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

private theorem rmod_add_right_neg {R : CommRing} (M : RMod R) (a : M.carrier) :
    M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem rmod_neg_zero {R : CommRing} (M : RMod R) : M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [rmod_add_zero] at h
  exact h

private theorem rmod_neg_neg {R : CommRing} (M : RMod R) (a : M.carrier) :
    M.neg (M.neg a) = a := by
  have h1 := congrArg (fun z => M.add z a) (M.add_left_neg (M.neg a))
  rw [M.add_assoc, M.add_left_neg, rmod_add_zero, M.zero_add] at h1
  exact h1

private theorem rmod_smul_zero {R : CommRing} (M : RMod R) (r : R.carrier) :
    M.smul r M.zero = M.zero := by
  have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
    rw [← M.smul_add, M.zero_add]
  have h1 := congrArg (fun z => M.add (M.neg (M.smul r M.zero)) z) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h1
  exact h1

private theorem rmod_smul_neg {R : CommRing} (M : RMod R) (r : R.carrier) (a : M.carrier) :
    M.smul r (M.neg a) = M.neg (M.smul r a) := by
  have hsum : M.add (M.smul r (M.neg a)) (M.smul r a) = M.zero := by
    rw [← M.smul_add, M.add_left_neg, rmod_smul_zero]
  have h1 := congrArg (fun z => M.add z (M.neg (M.smul r a))) hsum
  rw [M.add_assoc, rmod_add_right_neg, rmod_add_zero, M.zero_add] at h1
  exact h1

private theorem rmod_neg_smul {R : CommRing} (M : RMod R) (r : R.carrier) (a : M.carrier) :
    M.smul (R.neg r) a = M.neg (M.smul r a) := by
  have hzero_smul : M.smul R.zero a = M.zero := by
    have h : M.add (M.smul R.zero a) (M.smul R.zero a) = M.smul R.zero a := by
      rw [← M.add_smul, R.zero_add]
    have h1 := congrArg (fun z => M.add (M.neg (M.smul R.zero a)) z) h
    rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h1
    exact h1
  have hsum : M.add (M.smul (R.neg r) a) (M.smul r a) = M.zero := by
    rw [← M.add_smul, R.add_left_neg, hzero_smul]
  have h1 := congrArg (fun z => M.add z (M.neg (M.smul r a))) hsum
  rw [M.add_assoc, rmod_add_right_neg, rmod_add_zero, M.zero_add] at h1
  exact h1

private theorem ring_add_zero (R : CommRing) (a : R.carrier) : R.add a R.zero = a :=
  rmod_add_zero (ringRMod R) a

private theorem ring_neg_zero (R : CommRing) : R.neg R.zero = R.zero :=
  rmod_neg_zero (ringRMod R)

private theorem ring_neg_mul (R : CommRing) (a b : R.carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) :=
  rmod_neg_smul (ringRMod R) a b

private theorem rmodHom_zero {R : CommRing} {M N : RMod R} (φ : RModHom M N) :
    φ.toFun M.zero = N.zero := by
  have h : N.add (φ.toFun M.zero) (φ.toFun M.zero) = φ.toFun M.zero := by
    rw [← φ.map_add, M.zero_add]
  have h1 := congrArg (fun z => N.add (N.neg (φ.toFun M.zero)) z) h
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h1
  exact h1

private theorem rmodHom_neg {R : CommRing} {M N : RMod R} (φ : RModHom M N) (a : M.carrier) :
    φ.toFun (M.neg a) = N.neg (φ.toFun a) := by
  have hsum : N.add (φ.toFun (M.neg a)) (φ.toFun a) = N.zero := by
    rw [← φ.map_add, M.add_left_neg, rmodHom_zero]
  have h1 := congrArg (fun z => N.add z (N.neg (φ.toFun a))) hsum
  rw [N.add_assoc, rmod_add_right_neg, rmod_add_zero, N.zero_add] at h1
  exact h1

private theorem inIdealMul_add {R : CommRing} {I : Ideal R} {M : RMod R} {x y : M.carrier}
    (hx : InIdealMul I M x) (hy : InIdealMul I M y) : InIdealMul I M (M.add x y) := by
  induction hx with
  | zero => rw [M.zero_add]; exact hy
  | smul_add r hr m z _ ih =>
    rw [M.add_assoc]
    exact InIdealMul.smul_add r hr m _ ih

private theorem inIdealMul_neg {R : CommRing} {I : Ideal R} {M : RMod R} {x : M.carrier}
    (hx : InIdealMul I M x) : InIdealMul I M (M.neg x) := by
  induction hx with
  | zero => rw [rmod_neg_zero]; exact InIdealMul.zero
  | smul_add r hr m z _ ih =>
    have hneg_add : M.neg (M.add (M.smul r m) z) = M.add (M.neg (M.smul r m)) (M.neg z) := by
      have hs : M.add (M.add (M.neg (M.smul r m)) (M.neg z)) (M.add (M.smul r m) z) = M.zero := by
        rw [M.add_assoc, ← M.add_assoc (M.neg z), M.add_comm (M.neg z), M.add_assoc (M.smul r m),
            M.add_left_neg, rmod_add_zero, M.add_left_neg]
      have h1 := congrArg (fun u => M.add (M.neg (M.add (M.smul r m) z)) u) hs
      rw [M.add_comm (M.neg (M.add _ _)) (M.add _ _), M.add_assoc, M.add_comm (M.add (M.smul r m) z),
          M.add_left_neg, rmod_add_zero, rmod_add_zero] at h1
      exact h1.symm
    rw [hneg_add, ← rmod_neg_smul]
    exact InIdealMul.smul_add (R.neg r) (I.neg_mem hr) m _ ih

private theorem inIdealMul_of_mem {R : CommRing} {I : Ideal R} {M : RMod R} {r : R.carrier}
    (hr : I.mem r) (m : M.carrier) : InIdealMul I M (M.smul r m) := by
  have h := InIdealMul.smul_add r hr m M.zero InIdealMul.zero
  rw [rmod_add_zero] at h
  exact h

private theorem inIdealMul_ring_iff {R : CommRing} (I : Ideal R) (x : R.carrier) :
    InIdealMul I (ringRMod R) x ↔ I.mem x := by
  constructor
  · intro h
    refine InIdealMul.rec (motive := fun (u : (ringRMod R).carrier) _ => I.mem u) ?_ ?_ h
    · exact I.zero_mem
    · intro r hr m y _ ih
      exact I.add_mem (by let m' : R.carrier := m; change I.mem (R.mul r m'); rw [R.mul_comm]; exact I.mul_mem m' hr) ih
  · intro hx
    have h := inIdealMul_of_mem (M := ringRMod R) hx R.one
    change InIdealMul I (ringRMod R) (R.mul x R.one) at h
    rw [R.mul_comm, R.one_mul] at h
    exact h

private theorem inIdealMul_prod_iff {R : CommRing} {I : Ideal R} {M N : RMod R}
    (a : M.carrier) (b : N.carrier) :
    InIdealMul I (prodRMod M N) (a, b) ↔ InIdealMul I M a ∧ InIdealMul I N b := by
  constructor
  · intro h
    exact InIdealMul.rec (motive := fun (p : (prodRMod M N).carrier) _ => InIdealMul I M p.1 ∧ InIdealMul I N p.2)
      ⟨InIdealMul.zero, InIdealMul.zero⟩
      (fun r hr m y _ ih => ⟨InIdealMul.smul_add r hr m.1 y.1 ih.1, InIdealMul.smul_add r hr m.2 y.2 ih.2⟩) h
  · rintro ⟨ha, hb⟩
    have h1 : InIdealMul I (prodRMod M N) (a, N.zero) := by
      induction ha with
      | zero => exact InIdealMul.zero
      | smul_add r hr m y _ ih =>
        have hs : (prodRMod M N).add ((prodRMod M N).smul r (m, N.zero)) (y, N.zero) =
            (M.add (M.smul r m) y, N.zero) := by
          dsimp only [prodRMod]
          rw [rmod_smul_zero, N.zero_add]
        rw [← hs]
        exact InIdealMul.smul_add (M := prodRMod M N) r hr (m, N.zero) (y, N.zero) ih
    have h2 : InIdealMul I (prodRMod M N) (M.zero, b) := by
      induction hb with
      | zero => exact InIdealMul.zero
      | smul_add r hr m y _ ih =>
        have hs : (prodRMod M N).add ((prodRMod M N).smul r (M.zero, m)) (M.zero, y) =
            (M.zero, N.add (N.smul r m) y) := by
          dsimp only [prodRMod]
          rw [rmod_smul_zero, M.zero_add]
        rw [← hs]
        exact InIdealMul.smul_add (M := prodRMod M N) r hr (M.zero, m) (M.zero, y) ih
    have hsum : (prodRMod M N).add (a, N.zero) (M.zero, b) = (a, b) := by
      dsimp only [prodRMod]
      rw [rmod_add_zero, N.zero_add]
    rw [← hsum]
    exact inIdealMul_add h1 h2

private theorem inIdealMul_eq_mp {R : CommRing} {I : Ideal R} {M N : RMod R} (h : M = N)
    {x : M.carrier} (hx : InIdealMul I M x) :
    InIdealMul I N (Eq.mp (congrArg RMod.carrier h) x) := by
  subst h
  exact hx

/-! ### Part 1: Koszul complex `im(d₀) = IdealGen f` and acyclicity on regular sequences -/

private theorem koszulDeg0_eq {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier),
    (koszulComplex f).deg 0 = ringRMod R
  | 0, _ => rfl
  | _ + 1, f => koszulDeg0_eq (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem koszulToRing_eq_mp {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier)
    (x : ((koszulComplex f).deg 0).carrier),
    koszulToRing f x = Eq.mp (congrArg RMod.carrier (koszulDeg0_eq f)) x
  | 0, _, _ => rfl
  | _ + 1, f, x => koszulToRing_eq_mp (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x

private theorem koszulToRing_add {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier)
    (x y : ((koszulComplex f).deg 0).carrier),
    koszulToRing f (((koszulComplex f).deg 0).add x y) = R.add (koszulToRing f x) (koszulToRing f y)
  | 0, _, _, _ => rfl
  | _ + 1, f, x, y => koszulToRing_add (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x y

private theorem koszulToRing_smul {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier)
    (c : R.carrier) (x : ((koszulComplex f).deg 0).carrier),
    koszulToRing f (((koszulComplex f).deg 0).smul c x) = R.mul c (koszulToRing f x)
  | 0, _, _, _ => rfl
  | _ + 1, f, c, x => koszulToRing_smul (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c x

private theorem koszulToRing_zero {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier),
    koszulToRing f ((koszulComplex f).deg 0).zero = R.zero
  | 0, _ => rfl
  | _ + 1, f => koszulToRing_zero (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem koszulToRing_neg {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier)
    (x : ((koszulComplex f).deg 0).carrier),
    koszulToRing f (((koszulComplex f).deg 0).neg x) = R.neg (koszulToRing f x)
  | 0, _, _ => rfl
  | _ + 1, f, x => koszulToRing_neg (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x

private def ringToKoszul {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier),
    R.carrier → ((koszulComplex f).deg 0).carrier
  | 0, _, x => x
  | _ + 1, f, x => ringToKoszul (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x

private theorem koszulToRing_ringToKoszul {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier)
    (x : R.carrier), koszulToRing f (ringToKoszul f x) = x
  | 0, _, _ => rfl
  | _ + 1, f, x => koszulToRing_ringToKoszul (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x

private theorem koszulToRing_inj {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier)
    (x y : ((koszulComplex f).deg 0).carrier),
    koszulToRing f x = koszulToRing f y → x = y
  | 0, _, _, _, h => h
  | _ + 1, f, x, y, h => koszulToRing_inj (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x y h

private theorem idealGen_add {R : CommRing} {r : Nat} {f : Fin r → R.carrier} {x y : R.carrier}
    (hx : IdealGen f x) (hy : IdealGen f y) : IdealGen f (R.add x y) := by
  induction hx with
  | zero => rw [R.zero_add]; exact hy
  | smul_add i c z _ ih =>
    rw [R.add_assoc]
    exact IdealGen.smul_add i c _ ih

private theorem idealGen_neg {R : CommRing} {r : Nat} {f : Fin r → R.carrier} {x : R.carrier}
    (hx : IdealGen f x) : IdealGen f (R.neg x) := by
  induction hx with
  | zero => rw [ring_neg_zero]; exact IdealGen.zero
  | smul_add i c z _ ih =>
    have hneg_add : R.neg (R.add (R.mul c (f i)) z) = R.add (R.neg (R.mul c (f i))) (R.neg z) := by
      have hs : R.add (R.add (R.neg (R.mul c (f i))) (R.neg z)) (R.add (R.mul c (f i)) z) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc (R.neg z), R.add_comm (R.neg z), R.add_assoc (R.mul c (f i)),
            R.add_left_neg, ring_add_zero R, R.add_left_neg]
      have h1 := congrArg (fun u => R.add (R.neg (R.add (R.mul c (f i)) z)) u) hs
      rw [R.add_comm (R.neg (R.add _ _)) (R.add _ _), R.add_assoc, R.add_comm (R.add (R.mul c (f i)) z),
          R.add_left_neg, ring_add_zero R, ring_add_zero R] at h1
      exact h1.symm
    rw [hneg_add, ← ring_neg_mul R]
    exact IdealGen.smul_add i (R.neg c) _ ih

private theorem idealGen_init_sub {R : CommRing} {r : Nat} (f : Fin (r + 1) → R.carrier) {x : R.carrier}
    (hx : IdealGen (fun i : Fin r => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x) : IdealGen f x := by
  induction hx with
  | zero => exact IdealGen.zero
  | smul_add i c z _ ih => exact IdealGen.smul_add ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ c z ih

private theorem koszul_im_d0_iff {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier) (x : R.carrier),
    (∃ y : ((koszulComplex f).deg 1).carrier,
      koszulToRing f (((koszulComplex f).d 0).toFun y) = x) ↔
    IdealGen f x
  | 0, f, x => by
    constructor
    · rintro ⟨_, rfl⟩
      exact IdealGen.zero
    · intro hx
      cases hx with
      | zero => exact ⟨(), rfl⟩
      | smul_add i => exact Fin.elim0 i
  | r + 1, f, x => by
    let f' : Fin r → R.carrier := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let g : R.carrier := f ⟨r, Nat.lt_succ_self r⟩
    constructor
    · rintro ⟨⟨y₁, y₀⟩, hy⟩
      rw [← hy]
      change IdealGen f (koszulToRing f' (((koszulComplex f').deg 0).add
        (((koszulComplex f').d 0).toFun y₁) (((koszulComplex f').deg 0).smul g y₀)))
      rw [koszulToRing_add, koszulToRing_smul]
      have h1 : IdealGen f (koszulToRing f' (((koszulComplex f').d 0).toFun y₁)) :=
        idealGen_init_sub f ((koszul_im_d0_iff f' _).mp ⟨y₁, rfl⟩)
      have h2 : IdealGen f (R.mul g (koszulToRing f' y₀)) := by
        rw [R.mul_comm]
        have h0 := IdealGen.smul_add (f := f) ⟨r, Nat.lt_succ_self r⟩ (koszulToRing f' y₀) R.zero IdealGen.zero
        rw [ring_add_zero R] at h0
        exact h0
      exact idealGen_add h1 h2
    · intro hx
      induction hx with
      | zero =>
        refine ⟨(((koszulComplex f').deg 1).zero, ((koszulComplex f').deg 0).zero), ?_⟩
        change koszulToRing f' (((koszulComplex f').deg 0).add
          (((koszulComplex f').d 0).toFun ((koszulComplex f').deg 1).zero)
          (((koszulComplex f').deg 0).smul g ((koszulComplex f').deg 0).zero)) = R.zero
        rw [rmodHom_zero, rmod_smul_zero, ((koszulComplex f').deg 0).zero_add, koszulToRing_zero]
      | smul_add i c z _ ih =>
        rcases ih with ⟨⟨y₁, y₀⟩, hy⟩
        by_cases hir : i.val < r
        · have hcf : IdealGen f' (R.mul c (f i)) := by
            have h0 := IdealGen.smul_add (f := f') ⟨i.val, hir⟩ c R.zero IdealGen.zero
            rw [ring_add_zero R] at h0
            exact h0
          rcases (koszul_im_d0_iff f' _).mpr hcf with ⟨u₁, hu₁⟩
          refine ⟨(((koszulComplex f').deg 1).add u₁ y₁, y₀), ?_⟩
          change koszulToRing f' (((koszulComplex f').deg 0).add
            (((koszulComplex f').d 0).toFun (((koszulComplex f').deg 1).add u₁ y₁))
            (((koszulComplex f').deg 0).smul g y₀)) = R.add (R.mul c (f i)) z
          rw [((koszulComplex f').d 0).map_add, ((koszulComplex f').deg 0).add_assoc,
              koszulToRing_add, hu₁]
          exact congrArg (R.add (R.mul c (f i))) hy
        · have hi_eq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (show i.val = r by omega)
          subst hi_eq
          refine ⟨(y₁, ((koszulComplex f').deg 0).add (ringToKoszul f' c) y₀), ?_⟩
          change koszulToRing f' (((koszulComplex f').deg 0).add
            (((koszulComplex f').d 0).toFun y₁)
            (((koszulComplex f').deg 0).smul g (((koszulComplex f').deg 0).add (ringToKoszul f' c) y₀))) =
            R.add (R.mul c g) z
          rw [((koszulComplex f').deg 0).smul_add,
              ((koszulComplex f').deg 0).add_comm (((koszulComplex f').deg 0).smul g (ringToKoszul f' c)),
              ← ((koszulComplex f').deg 0).add_assoc, ((koszulComplex f').deg 0).add_comm _ (((koszulComplex f').deg 0).smul g (ringToKoszul f' c)),
              koszulToRing_add, koszulToRing_smul, koszulToRing_ringToKoszul, R.mul_comm g c]
          exact congrArg (R.add (R.mul c g)) hy

private theorem koszul_acyclic_of_regular {R : CommRing} :
    ∀ {r : Nat} (f : Fin r → R.carrier), IsRegularSeq f → IsAcyclicPositive (koszulComplex f)
  | 0, _, _ => fun _ _ _ => ⟨(), rfl⟩
  | r + 1, f, hreg => by
    let f' : Fin r → R.carrier := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let g : R.carrier := f ⟨r, Nat.lt_succ_self r⟩
    have hreg' : IsRegularSeq f' := fun k x hx => hreg ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ x hx
    have hacyc' : IsAcyclicPositive (koszulComplex f') := koszul_acyclic_of_regular f' hreg'
    let C := koszulComplex f'
    intro n x hx
    cases n with
    | zero =>
      rcases x with ⟨a, b⟩
      change (C.deg 0).add ((C.d 0).toFun a) ((C.deg 0).smul g b) = (C.deg 0).zero at hx
      have hgb : (C.deg 0).smul g b = (C.deg 0).neg ((C.d 0).toFun a) := by
        have h1 := congrArg (fun u => (C.deg 0).add ((C.deg 0).neg ((C.d 0).toFun a)) u) hx
        rw [← (C.deg 0).add_assoc, (C.deg 0).add_left_neg, (C.deg 0).zero_add,
            rmod_add_zero] at h1
        exact h1
      have hgb_ideal : IdealGen f' (R.mul g (koszulToRing f' b)) := by
        rw [← koszulToRing_smul, hgb, koszulToRing_neg]
        exact idealGen_neg ((koszul_im_d0_iff f' _).mp ⟨a, rfl⟩)
      have hb_ideal : IdealGen f' (koszulToRing f' b) :=
        hreg ⟨r, Nat.lt_succ_self r⟩ (koszulToRing f' b) hgb_ideal
      rcases (koszul_im_d0_iff f' _).mpr hb_ideal with ⟨u, hu⟩
      have hu' : (C.d 0).toFun u = b := koszulToRing_inj f' _ _ hu
      have hda' : (C.d 0).toFun ((C.deg 1).add a ((C.deg 1).smul g u)) = (C.deg 0).zero := by
        rw [(C.d 0).map_add, (C.d 0).map_smul, hu', hx]
      rcases hacyc' 0 _ hda' with ⟨v, hv⟩
      refine ⟨(v, (C.deg 1).neg u), ?_⟩
      change ((C.deg 1).add ((C.d 1).toFun v) ((C.deg 1).smul g ((C.deg 1).neg u)),
              (C.deg 0).neg ((C.d 0).toFun ((C.deg 1).neg u))) = (a, b)
      apply Prod.ext
      · rw [hv, rmod_smul_neg, (C.deg 1).add_assoc, rmod_add_right_neg, rmod_add_zero]
      · rw [rmodHom_neg, hu', rmod_neg_neg]
    | succ k =>
      rcases x with ⟨a, b⟩
      change ((C.deg (k + 1)).add ((C.d (k + 1)).toFun a) ((C.deg (k + 1)).smul g b),
              (C.deg k).neg ((C.d k).toFun b)) = ((C.deg (k + 1)).zero, (C.deg k).zero) at hx
      have hx1 : (C.deg (k + 1)).add ((C.d (k + 1)).toFun a) ((C.deg (k + 1)).smul g b) =
          (C.deg (k + 1)).zero := congrArg Prod.fst hx
      have hx2 : (C.d k).toFun b = (C.deg k).zero := by
        have h := congrArg (fun u => (C.deg k).neg u) (congrArg Prod.snd hx)
        dsimp only at h
        rw [rmod_neg_neg, rmod_neg_zero] at h
        exact h
      rcases hacyc' k b hx2 with ⟨u, hu⟩
      have hda' : (C.d (k + 1)).toFun ((C.deg (k + 2)).add a ((C.deg (k + 2)).smul g u)) =
          (C.deg (k + 1)).zero := by
        rw [(C.d (k + 1)).map_add, (C.d (k + 1)).map_smul, hu, hx1]
      rcases hacyc' (k + 1) _ hda' with ⟨v, hv⟩
      refine ⟨(v, (C.deg (k + 2)).neg u), ?_⟩
      change ((C.deg (k + 2)).add ((C.d (k + 2)).toFun v) ((C.deg (k + 2)).smul g ((C.deg (k + 2)).neg u)),
              (C.deg (k + 1)).neg ((C.d (k + 1)).toFun ((C.deg (k + 2)).neg u))) = (a, b)
      apply Prod.ext
      · rw [hv, rmod_smul_neg, (C.deg (k + 2)).add_assoc, rmod_add_right_neg, rmod_add_zero]
      · rw [rmodHom_neg, hu, rmod_neg_neg]

/-! ### Part 2: Exact minimality criterion for Koszul complexes over local rings -/

private theorem koszul_minimal_iff {L : LocalRing} :
    ∀ {r : Nat} (f : Fin r → L.ring.carrier),
      IsMinimalComplex L.maxIdeal (koszulComplex f) ↔ ∀ i : Fin r, L.maxIdeal.mem (f i)
  | 0, _ => by
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _ n _
      cases n with
      | zero => exact InIdealMul.zero
      | succ _ => exact InIdealMul.zero
  | r + 1, f => by
    let f' : Fin r → L.ring.carrier := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let g : L.ring.carrier := f ⟨r, Nat.lt_succ_self r⟩
    let C := koszulComplex f'
    constructor
    · intro hmin i
      have hminC : IsMinimalComplex L.maxIdeal C := fun n a => by
        cases n with
        | zero =>
          have h := hmin 0 (a, (C.deg 0).zero)
          change InIdealMul L.maxIdeal (C.deg 0)
            ((C.deg 0).add ((C.d 0).toFun a) ((C.deg 0).smul g (C.deg 0).zero)) at h
          rw [rmod_smul_zero, rmod_add_zero] at h
          exact h
        | succ k =>
          have h := hmin (k + 1) (a, (C.deg (k + 1)).zero)
          change InIdealMul L.maxIdeal (prodRMod (C.deg (k + 1)) (C.deg k))
            ((C.deg (k + 1)).add ((C.d (k + 1)).toFun a) ((C.deg (k + 1)).smul g (C.deg (k + 1)).zero),
             (C.deg k).neg ((C.d k).toFun (C.deg (k + 1)).zero)) at h
          have h1 := ((inIdealMul_prod_iff _ _).mp h).1
          rw [rmod_smul_zero, rmod_add_zero] at h1
          exact h1
      have hmg : L.maxIdeal.mem g := by
        have h := hmin 0 ((C.deg 1).zero, ringToKoszul f' L.ring.one)
        change InIdealMul L.maxIdeal (C.deg 0)
          ((C.deg 0).add ((C.d 0).toFun (C.deg 1).zero) ((C.deg 0).smul g (ringToKoszul f' L.ring.one))) at h
        rw [rmodHom_zero, (C.deg 0).zero_add] at h
        have h' := inIdealMul_eq_mp (koszulDeg0_eq f') h
        rw [← koszulToRing_eq_mp, koszulToRing_smul, koszulToRing_ringToKoszul,
            L.ring.mul_comm, L.ring.one_mul] at h'
        exact (inIdealMul_ring_iff L.maxIdeal g).mp h'
      by_cases hir : i.val < r
      · exact ((koszul_minimal_iff f').mp hminC) ⟨i.val, hir⟩
      · have hi_eq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (show i.val = r by omega)
        subst hi_eq
        exact hmg
    · intro hmem n x
      have hminC : IsMinimalComplex L.maxIdeal C :=
        (koszul_minimal_iff f').mpr fun i => hmem ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hmg : L.maxIdeal.mem g := hmem ⟨r, Nat.lt_succ_self r⟩
      cases n with
      | zero =>
        rcases x with ⟨a, b⟩
        exact inIdealMul_add (hminC 0 a) (inIdealMul_of_mem hmg b)
      | succ k =>
        rcases x with ⟨a, b⟩
        exact (inIdealMul_prod_iff _ _).mpr
          ⟨inIdealMul_add (hminC (k + 1) a) (inIdealMul_of_mem hmg b),
           inIdealMul_neg (hminC k b)⟩

/-! ### Part 3 & 4: Tate odd exterior and even divided-power adjunctions -/

private theorem dga_d_zero {R : CommRing} (A : DGAlgebra R) : A.d A.mod.zero = A.mod.zero := by
  have h : A.mod.add (A.d A.mod.zero) (A.d A.mod.zero) = A.d A.mod.zero := by
    rw [← A.d_add, A.mod.zero_add]
  have h1 := congrArg (fun u => A.mod.add (A.mod.neg (A.d A.mod.zero)) u) h
  rw [← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at h1
  exact h1

private theorem dga_d_one {R : CommRing} (A : DGAlgebra R) : A.d A.one = A.mod.zero := by
  have h : A.d A.one = A.mod.add (A.d A.one) (A.d A.one) := by
    calc A.d A.one = A.d (A.mul A.one A.one) := by rw [A.one_mul]
      _ = A.mod.add (A.mul (A.d A.one) A.one) (A.mul (A.parity A.one) (A.d A.one)) := A.d_mul A.one A.one
      _ = A.mod.add (A.d A.one) (A.d A.one) := by rw [A.mul_one, A.parity_one, A.one_mul]
  have h1 := congrArg (fun u => A.mod.add (A.mod.neg (A.d A.one)) u) h
  rw [A.mod.add_left_neg, ← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at h1
  exact h1.symm

private theorem dga_mul_zero_r {R : CommRing} (A : DGAlgebra R) (a : A.mod.carrier) :
    A.mul a A.mod.zero = A.mod.zero := by
  have h : A.mod.add (A.mul a A.mod.zero) (A.mul a A.mod.zero) = A.mul a A.mod.zero := by
    rw [← A.left_distrib, A.mod.zero_add]
  have h1 := congrArg (fun u => A.mod.add (A.mod.neg (A.mul a A.mod.zero)) u) h
  rw [← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at h1
  exact h1

private theorem dga_mul_zero_l {R : CommRing} (A : DGAlgebra R) (b : A.mod.carrier) :
    A.mul A.mod.zero b = A.mod.zero := by
  have h : A.mod.add (A.mul A.mod.zero b) (A.mul A.mod.zero b) = A.mul A.mod.zero b := by
    rw [← A.right_distrib, A.mod.zero_add]
  have h1 := congrArg (fun u => A.mod.add (A.mod.neg (A.mul A.mod.zero b)) u) h
  rw [← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at h1
  exact h1

private theorem dga_mul_neg_l {R : CommRing} (A : DGAlgebra R) (a b : A.mod.carrier) :
    A.mul (A.mod.neg a) b = A.mod.neg (A.mul a b) := by
  have hsum : A.mod.add (A.mul (A.mod.neg a) b) (A.mul a b) = A.mod.zero := by
    rw [← A.right_distrib, A.mod.add_left_neg, dga_mul_zero_l]
  have h1 := congrArg (fun u => A.mod.add u (A.mod.neg (A.mul a b))) hsum
  rw [A.mod.add_assoc, rmod_add_right_neg, rmod_add_zero, A.mod.zero_add] at h1
  exact h1

private theorem dga_mul_neg_r {R : CommRing} (A : DGAlgebra R) (a b : A.mod.carrier) :
    A.mul a (A.mod.neg b) = A.mod.neg (A.mul a b) := by
  have hsum : A.mod.add (A.mul a (A.mod.neg b)) (A.mul a b) = A.mod.zero := by
    rw [← A.left_distrib, A.mod.add_left_neg, dga_mul_zero_r]
  have h1 := congrArg (fun u => A.mod.add u (A.mod.neg (A.mul a b))) hsum
  rw [A.mod.add_assoc, rmod_add_right_neg, rmod_add_zero, A.mod.zero_add] at h1
  exact h1

private theorem dga_parity_zero {R : CommRing} (A : DGAlgebra R) :
    A.parity A.mod.zero = A.mod.zero := by
  have h : A.mod.add (A.parity A.mod.zero) (A.parity A.mod.zero) = A.parity A.mod.zero := by
    rw [← A.parity_add, A.mod.zero_add]
  have h1 := congrArg (fun u => A.mod.add (A.mod.neg (A.parity A.mod.zero)) u) h
  rw [← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at h1
  exact h1

private theorem inIdealMul_dga_mul_right {R : CommRing} {I : Ideal R} (A : DGAlgebra R)
    (a : A.mod.carrier) {x : A.mod.carrier} (hx : InIdealMul I A.mod x) :
    InIdealMul I A.mod (A.mul a x) := by
  induction hx with
  | zero => rw [dga_mul_zero_r]; exact InIdealMul.zero
  | smul_add r hr m y _ ih =>
    rw [A.left_distrib, A.mul_smul]
    exact InIdealMul.smul_add r hr (A.mul a m) _ ih

private theorem tateAdjoinOdd_kills_and_minimal {L : LocalRing} (A : DGAlgebra L.ring)
    (z : A.mod.carrier) (hz_d : A.d z = A.mod.zero) (hz_even : A.parity z = z)
    (hz_comm : ∀ a, A.mul z a = A.mul a z) :
    (∃ t : (tateAdjoinOdd A z hz_d hz_even hz_comm).mod.carrier,
      (tateAdjoinOdd A z hz_d hz_even hz_comm).d t = (z, A.mod.zero)) ∧
    (IsMinimalDGA L.maxIdeal A → InIdealMul L.maxIdeal A.mod z →
      IsMinimalDGA L.maxIdeal (tateAdjoinOdd A z hz_d hz_even hz_comm)) := by
  constructor
  · refine ⟨(A.mod.zero, A.one), ?_⟩
    apply Prod.ext
    · dsimp only [tateAdjoinOdd]
      rw [dga_d_zero, A.parity_one, A.one_mul, A.mod.zero_add]
    · exact dga_d_one A
  · intro hmin hz x
    dsimp only [tateAdjoinOdd]
    exact (inIdealMul_prod_iff _ _).mpr
      ⟨inIdealMul_add (hmin x.1) (inIdealMul_dga_mul_right A (A.parity x.2) hz), hmin x.2⟩

private theorem tateDivPower_d_d {R : CommRing} (A : DGAlgebra R) (z : A.mod.carrier)
    (hz_d : A.d z = A.mod.zero) (hz_odd : A.parity z = A.mod.neg z) (hz_sq : A.mul z z = A.mod.zero)
    (f : DivPowerCarrier A) :
    tateDivPowerDiff A z (tateDivPowerDiff A z f) = (divPowerMod A).zero := by
  apply Subtype.ext
  funext m
  dsimp only [tateDivPowerDiff, divPowerMod]
  rw [A.d_add, A.d_d, A.mod.zero_add, A.d_mul, A.d_parity, hz_d, dga_mul_zero_r, rmod_add_zero,
      dga_mul_neg_l, A.parity_add, A.parity_mul, A.parity_inv, hz_odd, A.right_distrib,
      dga_mul_neg_r, dga_mul_neg_l, A.mul_assoc, hz_sq, dga_mul_zero_r, rmod_neg_zero,
      rmod_add_zero, A.mod.add_left_neg]

private theorem tateDivPower_kills {R : CommRing} (A : DGAlgebra R) (z : A.mod.carrier) :
    ∃ t : DivPowerCarrier A, tateDivPowerDiff A z t = divPowerEmbed A z := by
  let t : DivPowerCarrier A :=
    ⟨fun m => if m = 1 then A.one else A.mod.zero,
     ⟨1, fun m hm => by dsimp only; rw [if_neg (by omega)]⟩⟩
  refine ⟨t, Subtype.ext (funext fun m => ?_)⟩
  dsimp only [tateDivPowerDiff, divPowerEmbed, t]
  cases m with
  | zero =>
    dsimp only
    rw [if_neg (by omega), if_pos rfl, dga_d_zero, A.parity_one, A.one_mul, A.mod.zero_add]
  | succ k =>
    cases k with
    | zero =>
      dsimp only
      rw [if_pos rfl, if_neg (by omega), dga_d_one, dga_parity_zero, dga_mul_zero_l, A.mod.zero_add]
    | succ j =>
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), dga_d_zero, dga_parity_zero, dga_mul_zero_l, A.mod.zero_add]

private def divPowerSingle {R : CommRing} (A : DGAlgebra R) (k : Nat) (a : A.mod.carrier) :
    DivPowerCarrier A :=
  ⟨fun m => if m = k then a else A.mod.zero,
   ⟨k, fun m hm => by dsimp only; rw [if_neg (by omega)]⟩⟩

private theorem inIdealMul_divPowerSingle {R : CommRing} {I : Ideal R} (A : DGAlgebra R) (k : Nat)
    {a : A.mod.carrier} (ha : InIdealMul I A.mod a) :
    InIdealMul I (divPowerMod A) (divPowerSingle A k a) := by
  induction ha with
  | zero =>
    have h0 : divPowerSingle A k A.mod.zero = (divPowerMod A).zero := by
      apply Subtype.ext; funext m
      dsimp only [divPowerSingle, divPowerMod]
      split <;> rfl
    rw [h0]
    exact InIdealMul.zero
  | smul_add r hr m y _ ih =>
    have hsplit : divPowerSingle A k (A.mod.add (A.mod.smul r m) y) =
        (divPowerMod A).add ((divPowerMod A).smul r (divPowerSingle A k m)) (divPowerSingle A k y) := by
      apply Subtype.ext; funext j
      dsimp only [divPowerSingle, divPowerMod]
      by_cases hjk : j = k
      · simp only [if_pos hjk]
      · simp only [if_neg hjk, rmod_smul_zero, A.mod.zero_add]
    rw [hsplit]
    exact InIdealMul.smul_add (M := divPowerMod A) r hr (divPowerSingle A k m) (divPowerSingle A k y) ih

private theorem inIdealMul_divPower_of_bound {R : CommRing} {I : Ideal R} (A : DGAlgebra R) :
    ∀ (N : Nat) (g : DivPowerCarrier A),
      (∀ m : Nat, N < m → g.1 m = A.mod.zero) →
      (∀ m : Nat, InIdealMul I A.mod (g.1 m)) →
      InIdealMul I (divPowerMod A) g
  | 0, g, hbound, hmem => by
    have heq : g = divPowerSingle A 0 (g.1 0) := by
      apply Subtype.ext; funext m
      dsimp only [divPowerSingle]
      cases m with
      | zero => rfl
      | succ k => rw [if_neg (by omega)]; exact hbound (k + 1) (by omega)
    rw [heq]
    exact inIdealMul_divPowerSingle A 0 (hmem 0)
  | N + 1, g, hbound, hmem => by
    let g' : DivPowerCarrier A :=
      ⟨fun m => if m ≤ N then g.1 m else A.mod.zero,
       ⟨N, fun m hm => by dsimp only; rw [if_neg (by omega)]⟩⟩
    have hsum : g = (divPowerMod A).add (divPowerSingle A (N + 1) (g.1 (N + 1))) g' := by
      apply Subtype.ext; funext m
      dsimp only [divPowerMod, divPowerSingle, g']
      by_cases hmN : m ≤ N
      · rw [if_neg (by omega), if_pos hmN, A.mod.zero_add]
      · by_cases hm1 : m = N + 1
        · subst hm1
          rw [if_pos rfl, if_neg (by omega), rmod_add_zero]
        · rw [if_neg hm1, if_neg hmN, A.mod.zero_add]
          exact hbound m (by omega)
    rw [hsum]
    refine inIdealMul_add (inIdealMul_divPowerSingle A (N + 1) (hmem (N + 1))) ?_
    refine inIdealMul_divPower_of_bound A N g' (fun m hm => by dsimp only [g']; rw [if_neg (by omega)])
      (fun m => by
        dsimp only [g']
        split
        · exact hmem m
        · exact InIdealMul.zero)

private theorem tateDivPower_minimal {L : LocalRing} (A : DGAlgebra L.ring) (z : A.mod.carrier)
    (hmin : IsMinimalDGA L.maxIdeal A) (hz : InIdealMul L.maxIdeal A.mod z)
    (f : DivPowerCarrier A) :
    InIdealMul L.maxIdeal (divPowerMod A) (tateDivPowerDiff A z f) := by
  rcases (tateDivPowerDiff A z f).2 with ⟨N, hN⟩
  refine inIdealMul_divPower_of_bound A N (tateDivPowerDiff A z f) hN fun m => ?_
  dsimp only [tateDivPowerDiff]
  exact inIdealMul_add (hmin (f.1 m)) (inIdealMul_dga_mul_right A (A.parity (f.1 (m + 1))) hz)

/-! ### Parts 5 & 6: Necessity of `I ⊆ 𝔪` and explicit non-local obstruction (`ℤ/2ℤ` at `(3)`) -/

private theorem minimal_implies_ideal_subset {R : CommRing} (m I : Ideal R) (C : ChainComplex R)
    (h0 : C.deg 0 = ringRMod R)
    (him : ∀ x : R.carrier,
      (∃ y : (C.deg 1).carrier, Eq.mp (congrArg RMod.carrier h0) ((C.d 0).toFun y) = x) ↔ I.mem x)
    (hmin : IsMinimalComplex m C) : ∀ x, I.mem x → m.mem x := by
  intro x hx
  rcases (him x).mpr hx with ⟨y, hy⟩
  have h1 : InIdealMul m (C.deg 0) ((C.d 0).toFun y) := hmin 0 y
  have h2 : InIdealMul m (ringRMod R) x := by
    rw [← hy]
    exact inIdealMul_eq_mp h0 h1
  exact (inIdealMul_ring_iff m x).mp h2

private theorem int_koszul2_acyclic :
    IsAcyclicPositive (koszulComplex (R := intCommRing) (fun _ : Fin 1 => (2 : Int))) := by
  apply koszul_acyclic_of_regular
  intro k x hx
  have hk0 : k.val = 0 := by omega
  have hzero : ∀ (u : intCommRing.carrier),
      IdealGen (R := intCommRing) (fun _ : Fin k.val => (2 : Int)) u → u = intCommRing.zero := fun u hu => by
    refine IdealGen.rec (motive := fun w _ => w = intCommRing.zero) rfl ?_ hu
    intro i _ _ _ _
    exact False.elim (by have := i.isLt; omega)
  have h2x : intCommRing.mul (2 : Int) x = intCommRing.zero := hzero _ hx
  let x' : Int := x
  have h2x' : (2 : Int) * x' = 0 := h2x
  have hx0 : x = intCommRing.zero := by change x' = 0; omega
  rw [hx0]
  exact IdealGen.zero

private theorem int_mod2_no_minimal_at_3 (C : ChainComplex intCommRing)
    (h0 : C.deg 0 = ringRMod intCommRing)
    (him : ∀ x : Int,
      (∃ y : (C.deg 1).carrier, Eq.mp (congrArg RMod.carrier h0) ((C.d 0).toFun y) = x) ↔
      (intPrincipalIdeal 2).mem x) :
    ¬ IsMinimalComplex (intPrincipalIdeal 3) C := by
  intro hmin
  have h2in3 : (intPrincipalIdeal 3).mem (2 : Int) :=
    minimal_implies_ideal_subset (intPrincipalIdeal 3) (intPrincipalIdeal 2) C h0 him hmin (2 : Int)
      ⟨(1 : Int), rfl⟩
  rcases h2in3 with ⟨k, hk⟩
  change (2 : Int) = (3 : Int) * k at hk
  omega

end OMA.P_mo_104447

theorem OMA.solution : type_of% @OMA.S_mo_104447.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R r f
    exact ⟨OMA.P_mo_104447.koszul_im_d0_iff f, OMA.P_mo_104447.koszul_acyclic_of_regular f⟩
  · intro L r f
    exact OMA.P_mo_104447.koszul_minimal_iff f
  · intro L A z hz_d hz_even hz_comm
    exact OMA.P_mo_104447.tateAdjoinOdd_kills_and_minimal A z hz_d hz_even hz_comm
  · intro L A z hz_d hz_odd hz_sq
    exact ⟨OMA.P_mo_104447.tateDivPower_d_d A z hz_d hz_odd hz_sq,
           OMA.P_mo_104447.tateDivPower_kills A z,
           OMA.P_mo_104447.tateDivPower_minimal A z⟩
  · intro R m I C h0 him hmin
    exact OMA.P_mo_104447.minimal_implies_ideal_subset m I C h0 him hmin
  · exact ⟨OMA.P_mo_104447.int_koszul2_acyclic, OMA.P_mo_104447.int_mod2_no_minimal_at_3⟩
