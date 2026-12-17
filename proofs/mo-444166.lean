import OMAStatements.S_mo_444166

namespace OMA.S_mo_444166

private theorem mod_neg_add {R : CRingData} (M : ModData R) (x : M.Carrier) :
    M.add (M.neg x) x = M.zero := by
  have h1 : M.add (M.add (M.neg x) x) (M.add (M.neg x) (M.neg (M.neg x))) =
      M.add (M.neg x) x := by
    rw [M.add_neg, M.add_zero]
  have h2 : M.add (M.add (M.neg x) x) (M.add (M.neg x) (M.neg (M.neg x))) = M.zero := by
    rw [M.add_assoc (M.neg x) x (M.add (M.neg x) (M.neg (M.neg x))),
        ← M.add_assoc x (M.neg x) (M.neg (M.neg x)),
        M.add_neg, M.zero_add, M.add_neg]
  exact h1.symm.trans h2

private theorem mod_eq_of_add_neg_zero {R : CRingData} (M : ModData R) {x y : M.Carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 : M.add (M.add x (M.neg y)) y = y := by
    rw [h, M.zero_add]
  have h2 : M.add (M.add x (M.neg y)) y = x := by
    rw [M.add_assoc, mod_neg_add, M.add_zero]
  exact h2.symm.trans h1

private theorem modHom_map_neg {R : CRingData} {M N : ModData R}
    (f : ModHom M N) (x : M.Carrier) : f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h1 : N.add (N.neg (f.toFun x)) (N.add (f.toFun x) (f.toFun (M.neg x))) =
      N.neg (f.toFun x) := by
    rw [← f.map_add, M.add_neg, f.map_zero, N.add_zero]
  have h2 : N.add (N.neg (f.toFun x)) (N.add (f.toFun x) (f.toFun (M.neg x))) =
      f.toFun (M.neg x) := by
    rw [← N.add_assoc, mod_neg_add, N.zero_add]
  exact h2.symm.trans h1

private theorem finSum_zero {R : CRingData} (M : ModData R) :
    ∀ (m : Nat), finSum M (fun _ : Fin m => M.zero) = M.zero
  | 0 => rfl
  | m + 1 => by
    show M.add (finSum M (fun _ : Fin m => M.zero)) M.zero = M.zero
    rw [finSum_zero M m, M.add_zero]

private theorem finSum_add {R : CRingData} (M : ModData R) :
    ∀ (m : Nat) (f g : Fin m → M.Carrier),
      (∀ x y : M.Carrier, M.add x y = M.add y x) →
      finSum M (fun i => M.add (f i) (g i)) = M.add (finSum M f) (finSum M g)
  | 0, _, _, _ => (M.add_zero M.zero).symm
  | m + 1, f, g, hcomm => by
    show M.add (finSum M (fun i : Fin m =>
        M.add (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
        (M.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩)) =
      M.add
        (M.add (finSum M (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨m, Nat.lt_succ_self m⟩))
        (M.add (finSum M (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (g ⟨m, Nat.lt_succ_self m⟩))
    rw [finSum_add M m
      (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hcomm]
    let sf := finSum M (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sg := finSum M (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let fm := f ⟨m, Nat.lt_succ_self m⟩
    let gm := g ⟨m, Nat.lt_succ_self m⟩
    change M.add (M.add sf sg) (M.add fm gm) = M.add (M.add sf fm) (M.add sg gm)
    rw [M.add_assoc sf sg (M.add fm gm),
        ← M.add_assoc sg fm gm,
        hcomm sg fm,
        M.add_assoc fm sg gm,
        ← M.add_assoc sf fm (M.add sg gm)]

private theorem mod_add_comm {R : CRingData} (M : ModData R) (x y : M.Carrier) :
    M.add x y = M.add y x := by
  have h1 : M.smul (R.add R.one R.one) (M.add x y) =
      M.add (M.add x y) (M.add x y) := by
    rw [M.add_smul, M.one_smul]
  have h2 : M.smul (R.add R.one R.one) (M.add x y) =
      M.add (M.add x x) (M.add y y) := by
    rw [M.smul_add, M.add_smul, M.add_smul, M.one_smul, M.one_smul]
  have h3 : M.add (M.add x y) (M.add x y) = M.add (M.add x x) (M.add y y) :=
    h1.symm.trans h2
  have h4 := congrArg (fun z => M.add (M.neg x) (M.add z (M.neg y))) h3
  have hlhs : M.add (M.neg x) (M.add (M.add (M.add x y) (M.add x y)) (M.neg y)) = M.add y x := by
    rw [← M.add_assoc (M.add x y) x y,
        M.add_assoc (M.add (M.add x y) x) y (M.neg y),
        M.add_neg, M.add_zero,
        ← M.add_assoc (M.neg x) (M.add x y) x,
        ← M.add_assoc (M.neg x) x y,
        mod_neg_add, M.zero_add]
  have hrhs : M.add (M.neg x) (M.add (M.add (M.add x x) (M.add y y)) (M.neg y)) = M.add x y := by
    rw [← M.add_assoc (M.add x x) y y,
        M.add_assoc (M.add (M.add x x) y) y (M.neg y),
        M.add_neg, M.add_zero,
        ← M.add_assoc (M.neg x) (M.add x x) y,
        ← M.add_assoc (M.neg x) x x,
        mod_neg_add, M.zero_add]
  rw [hlhs, hrhs] at h4
  exact h4.symm

private theorem finSum_smul {R : CRingData} (M : ModData R) (r : R.Carrier) :
    ∀ (m : Nat) (f : Fin m → M.Carrier),
      M.smul r (finSum M f) = finSum M (fun i => M.smul r (f i))
  | 0, _ => M.smul_zero r
  | m + 1, f => by
    show M.smul r (M.add (finSum M (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨m, Nat.lt_succ_self m⟩)) =
      M.add (finSum M (fun i : Fin m => M.smul r (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
        (M.smul r (f ⟨m, Nat.lt_succ_self m⟩))
    rw [M.smul_add, finSum_smul M r m (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem finSum_map {R : CRingData} {M N : ModData R} (h : ModHom M N) :
    ∀ (m : Nat) (f : Fin m → M.Carrier),
      h.toFun (finSum M f) = finSum N (fun i => h.toFun (f i))
  | 0, _ => h.map_zero
  | m + 1, f => by
    show h.toFun (M.add (finSum M (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨m, Nat.lt_succ_self m⟩)) =
      N.add (finSum N (fun i : Fin m => h.toFun (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
        (h.toFun (f ⟨m, Nat.lt_succ_self m⟩))
    rw [h.map_add, finSum_map h m (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem finSum_tmul_left {R : CRingData} {M N P : ModData R} (b : BilinMap M N P) :
    ∀ (m : Nat) (f : Fin m → M.Carrier) (y : N.Carrier),
      b.toFun (finSum M f) y = finSum P (fun i => b.toFun (f i) y)
  | 0, _, y => b.map_zero_left y
  | m + 1, f, y => by
    show b.toFun (M.add (finSum M (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨m, Nat.lt_succ_self m⟩)) y =
      P.add (finSum P (fun i : Fin m => b.toFun (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) y))
        (b.toFun (f ⟨m, Nat.lt_succ_self m⟩) y)
    rw [b.map_add_left,
        finSum_tmul_left b m (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) y]

private theorem finSum_tmul_right {R : CRingData} {M N P : ModData R} (b : BilinMap M N P) :
    ∀ (m : Nat) (x : M.Carrier) (g : Fin m → N.Carrier),
      b.toFun x (finSum N g) = finSum P (fun i => b.toFun x (g i))
  | 0, x, _ => b.map_zero_right x
  | m + 1, x, g => by
    show b.toFun x (N.add (finSum N (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (g ⟨m, Nat.lt_succ_self m⟩)) =
      P.add (finSum P (fun i : Fin m => b.toFun x (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
        (b.toFun x (g ⟨m, Nat.lt_succ_self m⟩))
    rw [b.map_add_right,
        finSum_tmul_right b m x (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem finSum_congr {R : CRingData} (M : ModData R) :
    ∀ (m : Nat) (f g : Fin m → M.Carrier),
      (∀ i, f i = g i) → finSum M f = finSum M g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    show M.add (finSum M (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨m, Nat.lt_succ_self m⟩) =
      M.add (finSum M (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (g ⟨m, Nat.lt_succ_self m⟩)
    rw [finSum_congr M m
      (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      h ⟨m, Nat.lt_succ_self m⟩]

private def modHomComp {R : CRingData} {M N P : ModData R}
    (f : ModHom N P) (g : ModHom M N) : ModHom M P where
  toFun := fun x => f.toFun (g.toFun x)
  map_zero := by rw [g.map_zero, f.map_zero]
  map_add := fun x y => by rw [g.map_add, f.map_add]
  map_smul := fun r x => by rw [g.map_smul, f.map_smul]

private def modHomId {R : CRingData} (M : ModData R) : ModHom M M where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def intTensorPair : TensorProd intMod intPairMod where
  toMod := intPairMod
  tmul := {
    toFun := fun (n : Int) (y : Int × Int) => (n * y.1, n * y.2)
    map_zero_left := fun ⟨a, b⟩ => Prod.ext (Int.zero_mul a) (Int.zero_mul b)
    map_add_left := fun (n₁ n₂ : Int) ⟨a, b⟩ => Prod.ext (Int.add_mul n₁ n₂ a) (Int.add_mul n₁ n₂ b)
    map_smul_left := fun (r n : Int) ⟨a, b⟩ => Prod.ext (Int.mul_assoc r n a) (Int.mul_assoc r n b)
    map_zero_right := fun (n : Int) => Prod.ext (Int.mul_zero n) (Int.mul_zero n)
    map_add_right := fun (n : Int) ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ =>
      Prod.ext (Int.mul_add n a₁ a₂) (Int.mul_add n b₁ b₂)
    map_smul_right := fun (r n : Int) ⟨a, b⟩ =>
      Prod.ext
        ((Int.mul_assoc n r a).symm.trans
          ((congrArg (fun k => k * a) (Int.mul_comm n r)).trans (Int.mul_assoc r n a)))
        ((Int.mul_assoc n r b).symm.trans
          ((congrArg (fun k => k * b) (Int.mul_comm n r)).trans (Int.mul_assoc r n b)))
  }
  lift := fun P b => {
    toFun := fun y => b.toFun (1 : Int) y
    map_zero := b.map_zero_right (1 : Int)
    map_add := fun y₁ y₂ => b.map_add_right (1 : Int) y₁ y₂
    map_smul := fun r y => b.map_smul_right r (1 : Int) y
  }
  lift_tmul := fun P b (n : Int) (y : Int × Int) =>
    (b.map_smul_right (n : intRing.Carrier) ((1 : Int) : intMod.Carrier) (y : intPairMod.Carrier)).trans
      ((b.map_smul_left (n : intRing.Carrier) ((1 : Int) : intMod.Carrier) (y : intPairMod.Carrier)).symm.trans
        (congrArg (fun k : Int => b.toFun (k : intMod.Carrier) (y : intPairMod.Carrier))
          (Int.mul_one n)))
  lift_unique := fun P f g hfg (y : Int × Int) => by
    have h : f.toFun ((1 : Int) * y.1, (1 : Int) * y.2) =
        g.toFun ((1 : Int) * y.1, (1 : Int) * y.2) := hfg (1 : Int) y
    rw [Int.one_mul, Int.one_mul] at h
    exact h

end OMA.S_mo_444166

open OMA.S_mo_444166 in
theorem OMA.solution : type_of% @OMA.S_mo_444166.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R KX KY KXY T D
    let Ψ : ModHom KXY T.toMod := {
      toFun := fun α => finSum T.toMod (fun i => T.tmul.toFun (D.diagLeft i) ((D.pushSlice i).toFun α))
      map_zero := by
        rw [finSum_congr T.toMod D.rank
          (fun i => T.tmul.toFun (D.diagLeft i) ((D.pushSlice i).toFun KXY.zero))
          (fun _ => T.toMod.zero)
          (fun i => by rw [(D.pushSlice i).map_zero, T.tmul.map_zero_right])]
        exact finSum_zero T.toMod D.rank
      map_add := fun α β => by
        rw [finSum_congr T.toMod D.rank
          (fun i => T.tmul.toFun (D.diagLeft i) ((D.pushSlice i).toFun (KXY.add α β)))
          (fun i => T.toMod.add
            (T.tmul.toFun (D.diagLeft i) ((D.pushSlice i).toFun α))
            (T.tmul.toFun (D.diagLeft i) ((D.pushSlice i).toFun β)))
          (fun i => by rw [(D.pushSlice i).map_add, T.tmul.map_add_right])]
        exact finSum_add T.toMod D.rank _ _ (mod_add_comm T.toMod)
      map_smul := fun r α => by
        rw [finSum_smul T.toMod r D.rank]
        exact finSum_congr T.toMod D.rank _ _ (fun i => by
          rw [(D.pushSlice i).map_smul, T.tmul.map_smul_right])
    }
    refine ⟨Ψ, ?_, ?_⟩
    · intro t
      have huniq := T.lift_unique T.toMod (modHomComp Ψ (kunnethMap T D.extProd))
        (modHomId T.toMod) (fun u v => by
          show Ψ.toFun ((kunnethMap T D.extProd).toFun (T.tmul.toFun u v)) = T.tmul.toFun u v
          rw [kunnethMap, T.lift_tmul]
          show finSum T.toMod (fun i => T.tmul.toFun (D.diagLeft i)
              ((D.pushSlice i).toFun (D.extProd.toFun u v))) = T.tmul.toFun u v
          rw [finSum_congr T.toMod D.rank _
            (fun i => T.tmul.toFun (KX.smul (D.eulerSlice i u) (D.diagLeft i)) v)
            (fun i => by
              rw [D.proj_formula, T.tmul.map_smul_right, ← T.tmul.map_smul_left])]
          rw [← finSum_tmul_left T.tmul D.rank _ v, D.diag_repro_X])
      exact huniq t
    · intro α
      show (kunnethMap T D.extProd).toFun
        (finSum T.toMod (fun i => T.tmul.toFun (D.diagLeft i) ((D.pushSlice i).toFun α))) = α
      rw [finSum_map (kunnethMap T D.extProd) D.rank]
      rw [finSum_congr KXY D.rank _
        (fun i => D.extProd.toFun (D.diagLeft i) ((D.pushSlice i).toFun α))
        (fun i => by rw [kunnethMap, T.lift_tmul])]
      exact D.diag_repro_XY α
  · intro R KX KY KXY T D
    let Φ : ModHom KXY T.toMod := {
      toFun := fun α => finSum T.toMod (fun j => T.tmul.toFun ((D.pushFirst j).toFun α) (D.basisY j))
      map_zero := by
        rw [finSum_congr T.toMod D.rank
          (fun j => T.tmul.toFun ((D.pushFirst j).toFun KXY.zero) (D.basisY j))
          (fun _ => T.toMod.zero)
          (fun j => by rw [(D.pushFirst j).map_zero, T.tmul.map_zero_left])]
        exact finSum_zero T.toMod D.rank
      map_add := fun α β => by
        rw [finSum_congr T.toMod D.rank
          (fun j => T.tmul.toFun ((D.pushFirst j).toFun (KXY.add α β)) (D.basisY j))
          (fun j => T.toMod.add
            (T.tmul.toFun ((D.pushFirst j).toFun α) (D.basisY j))
            (T.tmul.toFun ((D.pushFirst j).toFun β) (D.basisY j)))
          (fun j => by rw [(D.pushFirst j).map_add, T.tmul.map_add_left])]
        exact finSum_add T.toMod D.rank _ _ (mod_add_comm T.toMod)
      map_smul := fun r α => by
        rw [finSum_smul T.toMod r D.rank]
        exact finSum_congr T.toMod D.rank _ _ (fun j => by
          rw [(D.pushFirst j).map_smul, T.tmul.map_smul_left])
    }
    have hleft : ∀ t : T.toMod.Carrier, Φ.toFun ((kunnethMap T D.extProd).toFun t) = t := by
      intro t
      have huniq := T.lift_unique T.toMod (modHomComp Φ (kunnethMap T D.extProd))
        (modHomId T.toMod) (fun u v => by
          show Φ.toFun ((kunnethMap T D.extProd).toFun (T.tmul.toFun u v)) = T.tmul.toFun u v
          rw [kunnethMap, T.lift_tmul]
          show finSum T.toMod (fun j => T.tmul.toFun
              ((D.pushFirst j).toFun (D.extProd.toFun u v)) (D.basisY j)) = T.tmul.toFun u v
          rw [finSum_congr T.toMod D.rank _
            (fun j => T.tmul.toFun u (KY.smul (D.eulerY j v) (D.basisY j)))
            (fun j => by
              rw [D.proj_formula, T.tmul.map_smul_left, ← T.tmul.map_smul_right])]
          rw [← finSum_tmul_right T.tmul D.rank u _, D.dual_basis_Y])
      exact huniq t
    refine ⟨Φ, hleft, fun t₁ t₂ h => ?_⟩
    have h' := congrArg Φ.toFun h
    rw [hleft t₁, hleft t₂] at h'
    exact h'
  · refine ⟨intTensorPair, ?_, ?_⟩
    · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      show (a₁, b₁) = (a₂, b₂)
      have h1 : ((1 : Int) * a₁, (1 : Int) * b₁, (0 : Int)) =
          ((1 : Int) * a₂, (1 : Int) * b₂, (0 : Int)) := h
      rw [Int.one_mul, Int.one_mul, Int.one_mul, Int.one_mul] at h1
      have ha : a₁ = a₂ := congrArg Prod.fst h1
      have hb : b₁ = b₂ := congrArg (fun p : Int × Int × Int => p.2.1) h1
      exact Prod.ext ha hb
    · refine ⟨(0, 0, 1), fun t ht => ?_⟩
      have h3 : (0 : Int) = 1 := congrArg (fun p : Int × Int × Int => p.2.2) ht
      cases h3
  · intro R KX KY KXY T extProd Φ hleft
    constructor
    · intro hsurj α hφα
      rcases hsurj α with ⟨t, ht⟩
      have ht0 : t = T.toMod.zero := by
        rw [← hleft t, ht, hφα]
      rw [← ht, ht0, (kunnethMap T extProd).map_zero]
    · intro hker α
      refine ⟨Φ.toFun α, ?_⟩
      let t := Φ.toFun α
      let β := KXY.add α (KXY.neg ((kunnethMap T extProd).toFun t))
      have hφβ : Φ.toFun β = T.toMod.zero := by
        show Φ.toFun (KXY.add α (KXY.neg ((kunnethMap T extProd).toFun t))) = T.toMod.zero
        rw [Φ.map_add, modHom_map_neg Φ, hleft t, T.toMod.add_neg]
      have hβ0 : β = KXY.zero := hker β hφβ
      exact (mod_eq_of_add_neg_zero KXY hβ0).symm
