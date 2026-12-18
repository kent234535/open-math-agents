import OMAStatements.S_mo_475720

open OMA.S_mo_475720

namespace OMA.P_mo_475720

universe u

/-! ## 1. Elementary Field, Vector Space, Representation, and Jacquet Lemmas -/

private theorem field_add_zero {K : Type u} (F : FieldData K) (a : K) :
    F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem field_add_right_neg {K : Type u} (F : FieldData K) (a : K) :
    F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem field_mul_one {K : Type u} (F : FieldData K) (a : K) :
    F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem field_right_distrib {K : Type u} (F : FieldData K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem field_mul_zero {K : Type u} (F : FieldData K) (a : K) :
    F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (F.add (F.neg (F.mul a F.zero))) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2

private theorem field_zero_mul {K : Type u} (F : FieldData K) (a : K) :
    F.mul F.zero a = F.zero := by
  rw [F.mul_comm, field_mul_zero]

private theorem field_inv_mul_cancel {K : Type u} (F : FieldData K) {a : K} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem field_neg_add {K : Type u} (F : FieldData K) (a b : K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h1 : F.add (F.neg (F.add a b)) (F.add a b) = F.zero := F.add_left_neg _
  have h2 : F.add (F.add (F.neg a) (F.neg b)) (F.add a b) = F.zero := by
    rw [F.add_assoc, ← F.add_assoc (F.neg b) a b, F.add_comm (F.neg b) a,
        F.add_assoc a (F.neg b) b, F.add_left_neg, field_add_zero, F.add_left_neg]
  calc F.neg (F.add a b)
      = F.add (F.neg (F.add a b)) F.zero := (field_add_zero F _).symm
    _ = F.add (F.neg (F.add a b)) (F.add (F.add a b) (F.add (F.neg a) (F.neg b))) := by
        rw [F.add_comm (F.add a b), h2]
    _ = F.add (F.add (F.neg (F.add a b)) (F.add a b)) (F.add (F.neg a) (F.neg b)) :=
        (F.add_assoc _ _ _).symm
    _ = F.add (F.neg a) (F.neg b) := by rw [h1, F.zero_add]

private theorem field_neg_neg {K : Type u} (F : FieldData K) (a : K) :
    F.neg (F.neg a) = a := by
  calc F.neg (F.neg a)
      = F.add (F.neg (F.neg a)) F.zero := (field_add_zero F _).symm
    _ = F.add (F.neg (F.neg a)) (F.add (F.neg a) a) := by rw [F.add_left_neg]
    _ = F.add (F.add (F.neg (F.neg a)) (F.neg a)) a := (F.add_assoc _ _ _).symm
    _ = a := by rw [F.add_left_neg, F.zero_add]

private theorem field_neg_zero {K : Type u} (F : FieldData K) :
    F.neg F.zero = F.zero := by
  have h := F.add_left_neg F.zero
  rw [field_add_zero] at h
  exact h

private theorem field_mul_neg {K : Type u} (F : FieldData K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a (F.neg b)) (F.mul a b) = F.zero := by
    rw [← F.left_distrib, F.add_left_neg, field_mul_zero]
  calc F.mul a (F.neg b)
      = F.add (F.mul a (F.neg b)) F.zero := (field_add_zero F _).symm
    _ = F.add (F.mul a (F.neg b)) (F.add (F.mul a b) (F.neg (F.mul a b))) := by
        rw [field_add_right_neg]
    _ = F.add (F.add (F.mul a (F.neg b)) (F.mul a b)) (F.neg (F.mul a b)) :=
        (F.add_assoc _ _ _).symm
    _ = F.neg (F.mul a b) := by rw [h, F.zero_add]

private theorem field_neg_mul {K : Type u} (F : FieldData K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, field_mul_neg, F.mul_comm]

private theorem field_mul_ne_zero {K : Type u} (F : FieldData K) {a b : K}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  have h1 : F.mul (F.inv a) (F.mul a b) = F.zero := by rw [h, field_mul_zero]
  rw [← F.mul_assoc, field_inv_mul_cancel F ha, F.one_mul] at h1
  exact hb h1

private theorem field_sub_eq_zero {K : Type u} (F : FieldData K) {a b : K}
    (h : F.add a (F.neg b) = F.zero) : a = b := by
  calc a = F.add a F.zero := (field_add_zero F a).symm
    _ = F.add a (F.add (F.neg b) b) := by rw [F.add_left_neg]
    _ = F.add (F.add a (F.neg b)) b := (F.add_assoc _ _ _).symm
    _ = b := by rw [h, F.zero_add]

private theorem kvec_add_zero {K : Type u} {F : FieldData K} (V : KVec F) (x : V.V) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem kvec_add_right_neg {K : Type u} {F : FieldData K} (V : KVec F) (x : V.V) :
    V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem kvec_neg_add {K : Type u} {F : FieldData K} (V : KVec F) (x y : V.V) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  have h1 : V.add (V.neg (V.add x y)) (V.add x y) = V.zero := V.add_left_neg _
  have h2 : V.add (V.add (V.neg x) (V.neg y)) (V.add x y) = V.zero := by
    rw [V.add_assoc, ← V.add_assoc (V.neg y) x y, V.add_comm (V.neg y) x,
        V.add_assoc x (V.neg y) y, V.add_left_neg, kvec_add_zero, V.add_left_neg]
  calc V.neg (V.add x y)
      = V.add (V.neg (V.add x y)) V.zero := (kvec_add_zero V _).symm
    _ = V.add (V.neg (V.add x y)) (V.add (V.add x y) (V.add (V.neg x) (V.neg y))) := by
        rw [V.add_comm (V.add x y), h2]
    _ = V.add (V.add (V.neg (V.add x y)) (V.add x y)) (V.add (V.neg x) (V.neg y)) :=
        (V.add_assoc _ _ _).symm
    _ = V.add (V.neg x) (V.neg y) := by rw [h1, V.zero_add]

private theorem kvec_neg_neg {K : Type u} {F : FieldData K} (V : KVec F) (x : V.V) :
    V.neg (V.neg x) = x := by
  calc V.neg (V.neg x)
      = V.add (V.neg (V.neg x)) V.zero := (kvec_add_zero V _).symm
    _ = V.add (V.neg (V.neg x)) (V.add (V.neg x) x) := by rw [V.add_left_neg]
    _ = V.add (V.add (V.neg (V.neg x)) (V.neg x)) x := (V.add_assoc _ _ _).symm
    _ = x := by rw [V.add_left_neg, V.zero_add]

private theorem kvec_neg_zero {K : Type u} {F : FieldData K} (V : KVec F) :
    V.neg V.zero = V.zero := by
  have h := V.add_left_neg V.zero
  rw [kvec_add_zero] at h
  exact h

private theorem kvec_zero_smul {K : Type u} {F : FieldData K} (V : KVec F) (x : V.V) :
    V.smul F.zero x = V.zero := by
  have h : V.add (V.smul F.zero x) (V.smul F.zero x) = V.smul F.zero x := by
    rw [← V.add_smul, F.zero_add]
  have h2 := congrArg (V.add (V.neg (V.smul F.zero x))) h
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2
  exact h2

private theorem kvec_smul_zero {K : Type u} {F : FieldData K} (V : KVec F) (c : K) :
    V.smul c V.zero = V.zero := by
  calc V.smul c V.zero = V.smul c (V.smul F.zero V.zero) := by rw [kvec_zero_smul]
    _ = V.smul (F.mul c F.zero) V.zero := (V.mul_smul _ _ _).symm
    _ = V.smul F.zero V.zero := by rw [field_mul_zero]
    _ = V.zero := kvec_zero_smul V _

private theorem kvec_inv_smul_cancel {K : Type u} {F : FieldData K}
    (vec : KVec F) {c : K} (hc : c ≠ F.zero) (x : vec.V) :
    vec.smul (F.inv c) (vec.smul c x) = x := by
  rw [← vec.mul_smul, field_inv_mul_cancel F hc, vec.one_smul]

private theorem kvec_neg_one_smul {K : Type u} {F : FieldData K} (V : KVec F) (x : V.V) :
    V.smul (F.neg F.one) x = V.neg x := by
  have h : V.add (V.smul (F.neg F.one) x) x = V.zero := by
    conv => lhs; rhs; rw [← V.one_smul x]
    rw [← V.add_smul, F.add_left_neg, kvec_zero_smul]
  calc V.smul (F.neg F.one) x
      = V.add (V.smul (F.neg F.one) x) V.zero := (kvec_add_zero V _).symm
    _ = V.add (V.smul (F.neg F.one) x) (V.add x (V.neg x)) := by rw [kvec_add_right_neg]
    _ = V.add (V.add (V.smul (F.neg F.one) x) x) (V.neg x) := (V.add_assoc _ _ _).symm
    _ = V.neg x := by rw [h, V.zero_add]

private theorem kvec_sub_eq_zero {K : Type u} {F : FieldData K} (V : KVec F) {x y : V.V}
    (h : V.add x (V.neg y) = V.zero) : x = y := by
  calc x = V.add x V.zero := (kvec_add_zero V x).symm
    _ = V.add x (V.add (V.neg y) y) := by rw [V.add_left_neg]
    _ = V.add (V.add x (V.neg y)) y := (V.add_assoc _ _ _).symm
    _ = y := by rw [h, V.zero_add]

private theorem rep_act_zero {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) (g : G) : ρ.act g ρ.vec.zero = ρ.vec.zero := by
  calc ρ.act g ρ.vec.zero = ρ.act g (ρ.vec.smul F.zero ρ.vec.zero) := by rw [kvec_zero_smul]
    _ = ρ.vec.smul F.zero (ρ.act g ρ.vec.zero) := ρ.act_smul g F.zero ρ.vec.zero
    _ = ρ.vec.zero := kvec_zero_smul _ _

private theorem rep_act_neg {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) (g : G) (v : ρ.vec.V) : ρ.act g (ρ.vec.neg v) = ρ.vec.neg (ρ.act g v) := by
  rw [← kvec_neg_one_smul ρ.vec v, ρ.act_smul, kvec_neg_one_smul]

private theorem repHom_map_zero {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ₁ ρ₂ : Rep grp F} (f : RepHom ρ₁ ρ₂) : f.toFun ρ₁.vec.zero = ρ₂.vec.zero := by
  calc f.toFun ρ₁.vec.zero = f.toFun (ρ₁.vec.smul F.zero ρ₁.vec.zero) := by rw [kvec_zero_smul]
    _ = ρ₂.vec.smul F.zero (f.toFun ρ₁.vec.zero) := f.map_smul _ _
    _ = ρ₂.vec.zero := kvec_zero_smul _ _

private theorem repHom_map_neg {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ₁ ρ₂ : Rep grp F} (f : RepHom ρ₁ ρ₂) (v : ρ₁.vec.V) :
    f.toFun (ρ₁.vec.neg v) = ρ₂.vec.neg (f.toFun v) := by
  rw [← kvec_neg_one_smul ρ₁.vec v, f.map_smul, kvec_neg_one_smul]

private theorem repHom_ext {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ₁ ρ₂ : Rep grp F} {f g : RepHom ρ₁ ρ₂} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private def repHom_comp {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ₁ ρ₂ ρ₃ : Rep grp F} (g : RepHom ρ₂ ρ₃) (f : RepHom ρ₁ ρ₂) : RepHom ρ₁ ρ₃ where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul c x := by rw [f.map_smul, g.map_smul]
  map_act a x := by rw [f.map_act, g.map_act]

private def repHom_id {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) : RepHom ρ ρ where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_act _ _ := rfl

private theorem parabolicIndVec_ext {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {sf : SmoothFilter grp} {L : LeviDecomp grp} {δ : CharData (SubgroupGrp L.M) F}
    {σ : Rep (SubgroupGrp L.M) F} {f g : ParabolicIndVec sf L δ σ}
    (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private theorem jacquetMem_neg {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ : Rep grp F} {N : SubgroupData G grp} {x : ρ.vec.V}
    (hx : JacquetMem ρ N x) : JacquetMem ρ N (ρ.vec.neg x) := by
  rw [← kvec_neg_one_smul ρ.vec x]
  exact JacquetMem.smul (F.neg F.one) hx

private theorem jacquetMem_act_M {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ : Rep grp F} {L : LeviDecomp grp} (m : { x : G // L.M.mem x }) {x : ρ.vec.V}
    (hx : JacquetMem ρ L.N x) : JacquetMem ρ L.N (ρ.act m.1 x) := by
  induction hx with
  | zero => rw [rep_act_zero]; exact JacquetMem.zero
  | gen n hn v =>
    rw [ρ.act_add, rep_act_neg]
    have hconj : ρ.act m.1 (ρ.act n v) =
        ρ.act (grp.mul (grp.mul m.1 n) (grp.inv m.1)) (ρ.act m.1 v) := by
      rw [← ρ.act_mul, ← ρ.act_mul, grp.mul_assoc, grp.mul_assoc, grp.inv_mul_cancel, grp.mul_one]
    rw [hconj]
    exact JacquetMem.gen _ (L.norm m.1 n m.2 hn) (ρ.act m.1 v)
  | add _ _ ihx ihy => rw [ρ.act_add]; exact JacquetMem.add ihx ihy
  | smul c _ ihx => rw [ρ.act_smul]; exact JacquetMem.smul c ihx

private theorem jacquetRel_refl {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) (N : SubgroupData G grp) (x : ρ.vec.V) : JacquetRel ρ N x x := by
  unfold JacquetRel
  rw [kvec_add_right_neg]
  exact JacquetMem.zero

private theorem jacquetRel_symm {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ : Rep grp F} {N : SubgroupData G grp} {x y : ρ.vec.V}
    (h : JacquetRel ρ N x y) : JacquetRel ρ N y x := by
  unfold JacquetRel at *
  have hneg := jacquetMem_neg h
  rw [kvec_neg_add, kvec_neg_neg, ρ.vec.add_comm] at hneg
  exact hneg

private theorem jacquetRel_trans {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ : Rep grp F} {N : SubgroupData G grp} {x y z : ρ.vec.V}
    (h1 : JacquetRel ρ N x y) (h2 : JacquetRel ρ N y z) : JacquetRel ρ N x z := by
  unfold JacquetRel at *
  have hsum := JacquetMem.add h1 h2
  have heq : ρ.vec.add (ρ.vec.add x (ρ.vec.neg y)) (ρ.vec.add y (ρ.vec.neg z)) =
      ρ.vec.add x (ρ.vec.neg z) := by
    rw [ρ.vec.add_assoc, ← ρ.vec.add_assoc (ρ.vec.neg y) y (ρ.vec.neg z),
        ρ.vec.add_left_neg, ρ.vec.zero_add]
  rw [heq] at hsum
  exact hsum

private theorem jacquetMk_eq_iff {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ : Rep grp F} {N : SubgroupData G grp} {x y : ρ.vec.V} :
    jacquetMk ρ N x = jacquetMk ρ N y ↔ JacquetMem ρ N (ρ.vec.add x (ρ.vec.neg y)) := by
  constructor
  · intro h
    let P : JacquetCarrier ρ N → Prop := Quot.lift (fun z => JacquetRel ρ N x z)
      (fun a b hab => propext
        ⟨fun hxa => jacquetRel_trans hxa hab,
         fun hxb => jacquetRel_trans hxb (jacquetRel_symm hab)⟩)
    have hpx : P (jacquetMk ρ N x) := jacquetRel_refl ρ N x
    rw [h] at hpx
    exact hpx
  · intro h
    exact Quot.sound h

/-! ## 2. Proof of Conjunct (1): Frobenius Reciprocity -/

private def frobToJ
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) (L : LeviDecomp grp)
    (δ : CharData (SubgroupGrp L.M) F)
    (ρ : Rep grp F) (σ : Rep (SubgroupGrp L.M) F)
    (f : RepHom ρ (parabolicIndRep sf L δ σ)) : RepHom (jacquetModule ρ L δ) σ where
  toFun := Quot.lift (fun v => (f.toFun v).fn grp.one) (fun a b h => by
    have hzero : ∀ {z : ρ.vec.V}, JacquetMem ρ L.N z → (f.toFun z).fn grp.one = σ.vec.zero := by
      intro z hz
      induction hz with
      | zero =>
        have hz0 : f.toFun ρ.vec.zero = (parabolicIndRep sf L δ σ).vec.zero :=
          repHom_map_zero f
        rw [hz0]; rfl
      | gen n hn v =>
        have hstep : (f.toFun (ρ.vec.add (ρ.act n v) (ρ.vec.neg v))).fn grp.one =
            σ.vec.add ((f.toFun (ρ.act n v)).fn grp.one)
              (σ.vec.neg ((f.toFun v).fn grp.one)) := by
          rw [f.map_add, repHom_map_neg]; rfl
        rw [hstep, f.map_act]
        have hact : ((parabolicIndRep sf L δ σ).act n (f.toFun v)).fn grp.one =
            (f.toFun v).fn grp.one := by
          show (f.toFun v).fn (grp.mul grp.one n) = (f.toFun v).fn grp.one
          have hmul : grp.mul grp.one n = grp.mul (grp.mul grp.one n) grp.one :=
            (grp.mul_one _).symm
          rw [hmul]
          have heq := (f.toFun v).equivar ⟨grp.one, L.M.one_mem⟩ n hn grp.one
          rw [heq]
          have h1 : δ.val ⟨grp.one, L.M.one_mem⟩ = F.one := δ.val_one
          have h2 : σ.act ⟨grp.one, L.M.one_mem⟩ ((f.toFun v).fn grp.one) =
              (f.toFun v).fn grp.one := σ.act_one _
          rw [h1, h2, σ.vec.one_smul]
        rw [hact, kvec_add_right_neg]
      | @add x_v y_v _ _ ihx ihy =>
        have hadd : (f.toFun (ρ.vec.add x_v y_v)).fn grp.one =
            σ.vec.add ((f.toFun x_v).fn grp.one) ((f.toFun y_v).fn grp.one) := by
          rw [f.map_add]; rfl
        rw [hadd, ihx, ihy, σ.vec.zero_add]
      | @smul c x_v _ ihx =>
        have hsmul : (f.toFun (ρ.vec.smul c x_v)).fn grp.one =
            σ.vec.smul c ((f.toFun x_v).fn grp.one) := by
          rw [f.map_smul]; rfl
        rw [hsmul, ihx, kvec_smul_zero]
    have hz := hzero h
    have hsub : (f.toFun (ρ.vec.add a (ρ.vec.neg b))).fn grp.one =
        σ.vec.add ((f.toFun a).fn grp.one) (σ.vec.neg ((f.toFun b).fn grp.one)) := by
      rw [f.map_add, repHom_map_neg]; rfl
    rw [hsub] at hz
    exact kvec_sub_eq_zero σ.vec hz)
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    show (f.toFun (ρ.vec.add a b)).fn grp.one =
      σ.vec.add ((f.toFun a).fn grp.one) ((f.toFun b).fn grp.one)
    rw [f.map_add]; rfl
  map_smul := fun c x => by
    induction x using Quot.ind with | _ a =>
    show (f.toFun (ρ.vec.smul c a)).fn grp.one = σ.vec.smul c ((f.toFun a).fn grp.one)
    rw [f.map_smul]; rfl
  map_act := fun m x => by
    induction x using Quot.ind with | _ a =>
    show (f.toFun (ρ.vec.smul (F.inv (δ.val m)) (ρ.act m.1 a))).fn grp.one =
      σ.act m ((f.toFun a).fn grp.one)
    rw [f.map_smul, f.map_act]
    show σ.vec.smul (F.inv (δ.val m)) ((f.toFun a).fn (grp.mul grp.one m.1)) =
      σ.act m ((f.toFun a).fn grp.one)
    have hmul : grp.mul grp.one m.1 = grp.mul (grp.mul m.1 grp.one) grp.one := by
      rw [grp.one_mul, grp.mul_one, grp.mul_one]
    rw [hmul, (f.toFun a).equivar m grp.one L.N.one_mem grp.one, ← σ.vec.mul_smul,
        field_inv_mul_cancel F (δ.val_ne_zero m), σ.vec.one_smul]

private def frobFromJ
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) (L : LeviDecomp grp)
    (δ : CharData (SubgroupGrp L.M) F)
    (ρ : Rep grp F) (hsmooth : IsSmoothRep sf ρ)
    (σ : Rep (SubgroupGrp L.M) F)
    (g : RepHom (jacquetModule ρ L δ) σ) : RepHom ρ (parabolicIndRep sf L δ σ) where
  toFun := fun v =>
    { fn := fun x => g.toFun (jacquetMk ρ L.N (ρ.act x v))
      equivar := fun m n hn x => by
        let qx : (jacquetModule ρ L δ).vec.V := jacquetMk ρ L.N (ρ.act x v)
        have hstep1 : jacquetMk ρ L.N (ρ.act (grp.mul (grp.mul m.1 n) x) v) =
            jacquetMk ρ L.N (ρ.act m.1 (ρ.act x v)) := by
          apply Quot.sound
          show JacquetMem ρ L.N
            (ρ.vec.add (ρ.act (grp.mul (grp.mul m.1 n) x) v)
              (ρ.vec.neg (ρ.act m.1 (ρ.act x v))))
          rw [ρ.act_mul, ρ.act_mul, ← rep_act_neg, ← ρ.act_add]
          exact jacquetMem_act_M m (JacquetMem.gen n hn (ρ.act x v))
        have hstep2 : jacquetMk ρ L.N (ρ.act m.1 (ρ.act x v)) =
            (jacquetModule ρ L δ).vec.smul (δ.val m) ((jacquetModule ρ L δ).act m qx) := by
          show jacquetMk ρ L.N (ρ.act m.1 (ρ.act x v)) =
            jacquetMk ρ L.N (ρ.vec.smul (δ.val m)
              (ρ.vec.smul (F.inv (δ.val m)) (ρ.act m.1 (ρ.act x v))))
          rw [← ρ.vec.mul_smul, F.mul_inv_cancel (δ.val m) (δ.val_ne_zero m), ρ.vec.one_smul]
        rw [hstep1, hstep2, g.map_smul, g.map_act]
      smooth := by
        obtain ⟨H, hO, hfix⟩ := hsmooth v
        refine ⟨H, hO, fun x h hh => ?_⟩
        rw [ρ.act_mul, hfix h hh] }
  map_add := fun x y => by
    apply parabolicIndVec_ext; intro a
    show g.toFun (jacquetMk ρ L.N (ρ.act a (ρ.vec.add x y))) =
      σ.vec.add (g.toFun (jacquetMk ρ L.N (ρ.act a x)))
        (g.toFun (jacquetMk ρ L.N (ρ.act a y)))
    rw [ρ.act_add]
    exact g.map_add (jacquetMk ρ L.N (ρ.act a x)) (jacquetMk ρ L.N (ρ.act a y))
  map_smul := fun c x => by
    apply parabolicIndVec_ext; intro a
    show g.toFun (jacquetMk ρ L.N (ρ.act a (ρ.vec.smul c x))) =
      σ.vec.smul c (g.toFun (jacquetMk ρ L.N (ρ.act a x)))
    rw [ρ.act_smul]
    exact g.map_smul c (jacquetMk ρ L.N (ρ.act a x))
  map_act := fun a x => by
    apply parabolicIndVec_ext; intro b
    show g.toFun (jacquetMk ρ L.N (ρ.act b (ρ.act a x))) =
      g.toFun (jacquetMk ρ L.N (ρ.act (grp.mul b a) x))
    rw [ρ.act_mul]

private theorem frob_left_inv
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) (L : LeviDecomp grp)
    (δ : CharData (SubgroupGrp L.M) F)
    (ρ : Rep grp F) (hsmooth : IsSmoothRep sf ρ)
    (σ : Rep (SubgroupGrp L.M) F)
    (f : RepHom ρ (parabolicIndRep sf L δ σ)) :
    frobFromJ sf L δ ρ hsmooth σ (frobToJ sf L δ ρ σ f) = f := by
  apply repHom_ext; intro v
  apply parabolicIndVec_ext; intro x
  show (f.toFun (ρ.act x v)).fn grp.one = (f.toFun v).fn x
  rw [f.map_act]
  show (f.toFun v).fn (grp.mul grp.one x) = (f.toFun v).fn x
  rw [grp.one_mul]

private theorem frob_right_inv
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) (L : LeviDecomp grp)
    (δ : CharData (SubgroupGrp L.M) F)
    (ρ : Rep grp F) (hsmooth : IsSmoothRep sf ρ)
    (σ : Rep (SubgroupGrp L.M) F)
    (g : RepHom (jacquetModule ρ L δ) σ) :
    frobToJ sf L δ ρ σ (frobFromJ sf L δ ρ hsmooth σ g) = g := by
  apply repHom_ext; intro q
  induction q using Quot.ind with | _ v =>
  show g.toFun (jacquetMk ρ L.N (ρ.act grp.one v)) = g.toFun (jacquetMk ρ L.N v)
  rw [ρ.act_one]

private theorem frobenius_reciprocity
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) (L : LeviDecomp grp)
    (δ : CharData (SubgroupGrp L.M) F)
    (ρ : Rep grp F) (hsmooth : IsSmoothRep sf ρ)
    (σ : Rep (SubgroupGrp L.M) F) :
    ∃ (toJ : RepHom ρ (parabolicIndRep sf L δ σ) → RepHom (jacquetModule ρ L δ) σ)
      (fromJ : RepHom (jacquetModule ρ L δ) σ → RepHom ρ (parabolicIndRep sf L δ σ)),
      (∀ f, fromJ (toJ f) = f) ∧ (∀ g, toJ (fromJ g) = g) :=
  ⟨frobToJ sf L δ ρ σ, frobFromJ sf L δ ρ hsmooth σ,
   frob_left_inv sf L δ ρ hsmooth σ, frob_right_inv sf L δ ρ hsmooth σ⟩

/-! ## 3. Proof of Conjunct (2): Exactness of the Jacquet Functor -/

private theorem avg_proj_zero {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ : Rep grp F} {N : SubgroupData G grp} (avg : UnipotentAveraging ρ N) (i : avg.ι) :
    avg.proj i ρ.vec.zero = ρ.vec.zero := by
  calc avg.proj i ρ.vec.zero = avg.proj i (ρ.vec.smul F.zero ρ.vec.zero) := by rw [kvec_zero_smul]
    _ = ρ.vec.smul F.zero (avg.proj i ρ.vec.zero) := avg.proj_smul i F.zero ρ.vec.zero
    _ = ρ.vec.zero := kvec_zero_smul _ _

private theorem avg_kills_jacquetMem {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ : Rep grp F} {N : SubgroupData G grp} (avg : UnipotentAveraging ρ N)
    {z : ρ.vec.V} (hz : JacquetMem ρ N z) : ∃ i, avg.proj i z = ρ.vec.zero := by
  induction hz with
  | zero =>
    obtain ⟨i⟩ := avg.nonempty
    exact ⟨i, avg_proj_zero avg i⟩
  | gen n hn v =>
    exact avg.kills_gen n hn v
  | add _ _ ihx ihy =>
    obtain ⟨i, hi⟩ := ihx
    obtain ⟨j, hj⟩ := ihy
    obtain ⟨k, hk⟩ := avg.directed i j
    refine ⟨k, ?_⟩
    rw [avg.proj_add, (hk _).1 hi, (hk _).2 hj, ρ.vec.zero_add]
  | smul c _ ihx =>
    obtain ⟨i, hi⟩ := ihx
    refine ⟨i, ?_⟩
    rw [avg.proj_smul, hi, kvec_smul_zero]

private theorem jacquet_exact
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
    (ρ : Rep grp F) (avg : UnipotentAveraging ρ L.N) (W : SubRep ρ)
    (x y : (jacquetModule (SubRepToRep W) L δ).vec.V)
    (h : (jacquetMap L δ (subRepIncl W)).toFun x =
         (jacquetMap L δ (subRepIncl W)).toFun y) : x = y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  have hmem : JacquetMem ρ L.N (ρ.vec.add a.1 (ρ.vec.neg b.1)) :=
    jacquetMk_eq_iff.mp h
  obtain ⟨i, hi⟩ := avg_kills_jacquetMem avg hmem
  let z : (SubRepToRep W).vec.V := (SubRepToRep W).vec.add a ((SubRepToRep W).vec.neg b)
  have hsub := avg.sub_mem_jacquet W i z
  have hpz : (⟨avg.proj i z.1, avg.preserves_subrep W i z.1 z.2⟩ : (SubRepToRep W).vec.V) =
      (SubRepToRep W).vec.zero := Subtype.ext hi
  rw [hpz, kvec_neg_zero, kvec_add_zero] at hsub
  exact Quot.sound hsub

/-! ## 4. Proof of Conjunct (3): Nonvanishing of Jacquet Modules of Principal Series Subquotients -/

private theorem parabolicIndRep_smooth
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
    (σ : Rep (SubgroupGrp L.M) F) :
    IsSmoothRep sf (parabolicIndRep sf L δ σ) := by
  intro f
  obtain ⟨H, hO, hf⟩ := f.smooth
  refine ⟨H, hO, fun h hh => ?_⟩
  apply parabolicIndVec_ext; intro g
  exact hf g h hh

private theorem repHom_surj_of_irreducible
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ₁ ρ₂ : Rep grp F} (hirr : IsIrreducible ρ₂)
    (f : RepHom ρ₁ ρ₂) (hnz : RepHomNonzero f) :
    ∀ y : ρ₂.vec.V, ∃ x : ρ₁.vec.V, f.toFun x = y := by
  let imSub : SubRep ρ₂ :=
    { mem := fun y => ∃ x, f.toFun x = y
      zero_mem := ⟨ρ₁.vec.zero, repHom_map_zero f⟩
      add_mem := fun {_ _} ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ => ⟨ρ₁.vec.add x₁ x₂, by rw [f.map_add, h₁, h₂]⟩
      neg_mem := fun {_} ⟨x, hx⟩ => ⟨ρ₁.vec.neg x, by rw [repHom_map_neg, hx]⟩
      smul_mem := fun c {_} ⟨x, hx⟩ => ⟨ρ₁.vec.smul c x, by rw [f.map_smul, hx]⟩
      act_mem := fun g {_} ⟨x, hx⟩ => ⟨ρ₁.act g x, by rw [f.map_act, hx]⟩ }
  rcases hirr.2 imSub with hzero | hall
  · obtain ⟨v, hv⟩ := hnz
    exact absurd (hzero (f.toFun v) ⟨v, rfl⟩) hv
  · exact hall

private theorem jacquetMap_surj
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ₁ ρ₂ : Rep grp F} (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
    (f : RepHom ρ₁ ρ₂) (hsurj : ∀ y, ∃ x, f.toFun x = y) :
    ∀ y : (jacquetModule ρ₂ L δ).vec.V, ∃ x : (jacquetModule ρ₁ L δ).vec.V,
      (jacquetMap L δ f).toFun x = y := by
  intro y
  induction y using Quot.ind with | _ v =>
  obtain ⟨u, hu⟩ := hsurj v
  refine ⟨jacquetMk ρ₁ L.N u, ?_⟩
  show jacquetMk ρ₂ L.N (f.toFun u) = jacquetMk ρ₂ L.N v
  rw [hu]

private theorem jacquet_subquotient_of_subquotient
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
    {ρ π : Rep grp F} (avg : UnipotentAveraging ρ L.N)
    (hsubq : IsSubquotient π ρ)
    {σ : Rep (SubgroupGrp L.M) F}
    (g : RepHom (jacquetModule π L δ) σ)
    (hgsurj : ∀ y, ∃ x, g.toFun x = y) :
    IsSubquotient σ (jacquetModule ρ L δ) := by
  obtain ⟨W₁, _, _, q, hqsurj, _⟩ := hsubq
  let h : RepHom (jacquetModule (SubRepToRep W₁) L δ) σ :=
    repHom_comp g (jacquetMap L δ q)
  have hhsurj : ∀ y, ∃ x, h.toFun x = y := by
    intro y
    obtain ⟨z, hz⟩ := hgsurj y
    obtain ⟨x, hx⟩ := jacquetMap_surj L δ q hqsurj z
    exact ⟨x, by show g.toFun ((jacquetMap L δ q).toFun x) = y; rw [hx, hz]⟩
  let incl := jacquetMap L δ (subRepIncl W₁)
  have hincl_inj : ∀ x y, incl.toFun x = incl.toFun y → x = y :=
    jacquet_exact L δ ρ avg W₁
  let U₁ : SubRep (jacquetModule ρ L δ) :=
    { mem := fun u => ∃ x, incl.toFun x = u
      zero_mem := ⟨(jacquetModule (SubRepToRep W₁) L δ).vec.zero, repHom_map_zero incl⟩
      add_mem := fun {_ _} ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ =>
        ⟨(jacquetModule (SubRepToRep W₁) L δ).vec.add x₁ x₂, by rw [incl.map_add, h₁, h₂]⟩
      neg_mem := fun {_} ⟨x, hx⟩ =>
        ⟨(jacquetModule (SubRepToRep W₁) L δ).vec.neg x, by rw [repHom_map_neg, hx]⟩
      smul_mem := fun c {_} ⟨x, hx⟩ =>
        ⟨(jacquetModule (SubRepToRep W₁) L δ).vec.smul c x, by rw [incl.map_smul, hx]⟩
      act_mem := fun m {_} ⟨x, hx⟩ =>
        ⟨(jacquetModule (SubRepToRep W₁) L δ).act m x, by rw [incl.map_act, hx]⟩ }
  let U₂ : SubRep (jacquetModule ρ L δ) :=
    { mem := fun u => ∃ x, incl.toFun x = u ∧ h.toFun x = σ.vec.zero
      zero_mem := ⟨_, repHom_map_zero incl, repHom_map_zero h⟩
      add_mem := fun {_ _} ⟨x₁, h₁, hz₁⟩ ⟨x₂, h₂, hz₂⟩ =>
        ⟨(jacquetModule (SubRepToRep W₁) L δ).vec.add x₁ x₂,
         by rw [incl.map_add, h₁, h₂],
         by rw [h.map_add, hz₁, hz₂, σ.vec.zero_add]⟩
      neg_mem := fun {_} ⟨x, hx, hzx⟩ =>
        ⟨(jacquetModule (SubRepToRep W₁) L δ).vec.neg x,
         by rw [repHom_map_neg, hx],
         by rw [repHom_map_neg, hzx, kvec_neg_zero]⟩
      smul_mem := fun c {_} ⟨x, hx, hzx⟩ =>
        ⟨(jacquetModule (SubRepToRep W₁) L δ).vec.smul c x,
         by rw [incl.map_smul, hx],
         by rw [h.map_smul, hzx, kvec_smul_zero]⟩
      act_mem := fun m {_} ⟨x, hx, hzx⟩ =>
        ⟨(jacquetModule (SubRepToRep W₁) L δ).act m x,
         by rw [incl.map_act, hx],
         by rw [h.map_act, hzx, rep_act_zero]⟩ }
  have hU21 : ∀ u, U₂.mem u → U₁.mem u := fun _ ⟨x, hx, _⟩ => ⟨x, hx⟩
  let φ : RepHom (SubRepToRep U₁) σ :=
    { toFun := fun u => h.toFun (Classical.choose u.2)
      map_add := fun u₁ u₂ => by
        have hch : Classical.choose ((SubRepToRep U₁).vec.add u₁ u₂).2 =
            (jacquetModule (SubRepToRep W₁) L δ).vec.add
              (Classical.choose u₁.2) (Classical.choose u₂.2) := by
          apply hincl_inj
          rw [Classical.choose_spec ((SubRepToRep U₁).vec.add u₁ u₂).2,
              incl.map_add, Classical.choose_spec u₁.2, Classical.choose_spec u₂.2]
          rfl
        rw [hch, h.map_add]
      map_smul := fun c u => by
        have hch : Classical.choose ((SubRepToRep U₁).vec.smul c u).2 =
            (jacquetModule (SubRepToRep W₁) L δ).vec.smul c (Classical.choose u.2) := by
          apply hincl_inj
          rw [Classical.choose_spec ((SubRepToRep U₁).vec.smul c u).2,
              incl.map_smul, Classical.choose_spec u.2]
          rfl
        rw [hch, h.map_smul]
      map_act := fun m u => by
        have hch : Classical.choose ((SubRepToRep U₁).act m u).2 =
            (jacquetModule (SubRepToRep W₁) L δ).act m (Classical.choose u.2) := by
          apply hincl_inj
          rw [Classical.choose_spec ((SubRepToRep U₁).act m u).2,
              incl.map_act, Classical.choose_spec u.2]
          rfl
        rw [hch, h.map_act] }
  refine ⟨U₁, U₂, hU21, φ, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := hhsurj y
    refine ⟨⟨incl.toFun x, ⟨x, rfl⟩⟩, ?_⟩
    have hch : Classical.choose (⟨x, rfl⟩ : U₁.mem (incl.toFun x)) = x :=
      hincl_inj _ _ (Classical.choose_spec (⟨x, rfl⟩ : U₁.mem (incl.toFun x)))
    show h.toFun (Classical.choose (⟨x, rfl⟩ : U₁.mem (incl.toFun x))) = y
    rw [hch, hx]
  · intro u
    constructor
    · intro hzero
      exact ⟨Classical.choose u.2, Classical.choose_spec u.2, hzero⟩
    · intro ⟨x, hx, hzx⟩
      have hch : Classical.choose u.2 = x :=
        hincl_inj _ _ ((Classical.choose_spec u.2).trans hx.symm)
      show h.toFun (Classical.choose u.2) = σ.vec.zero
      rw [hch, hzx]

private theorem exists_transition_step {n : Nat} (P : (k : Nat) → k ≤ n → Prop)
    (h0 : P 0 (Nat.zero_le n)) (hn : ¬ P n (Nat.le_refl n)) :
    ∃ i : Fin n, P i.1 (Nat.le_of_lt i.2) ∧ ¬ P (i.1 + 1) (Nat.succ_le_of_lt i.2) := by
  induction n with
  | zero => exact absurd h0 hn
  | succ m ih =>
    by_cases hm : P m (Nat.le_succ m)
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hm, hn⟩
    · obtain ⟨⟨j, hj⟩, hj1, hj2⟩ :=
        ih (fun k hk => P k (Nat.le_trans hk (Nat.le_succ m))) h0 hm
      exact ⟨⟨j, Nat.lt_succ_of_lt hj⟩, hj1, hj2⟩

private theorem subquotient_of_filtration
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ σ : Rep grp F} (hirr : IsIrreducible σ) (hsubq : IsSubquotient σ ρ)
    (fil : FiniteFiltration ρ) :
    ∃ i : Fin fil.len,
      ∀ (piece : Rep grp F)
        (q : RepHom (SubRepToRep (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) piece),
        (∀ y, ∃ x, q.toFun x = y) →
        (∀ x, q.toFun x = piece.vec.zero ↔
          (fil.sub ⟨i.1, Nat.lt_succ_of_lt i.2⟩).mem x.1) →
        IsSubquotient σ piece := by
  obtain ⟨U₁, U₂, hU21, f, hfsurj, hfker⟩ := hsubq
  let P : (k : Nat) → k ≤ fil.len → Prop := fun k hk =>
    ∀ v, U₁.mem v → (fil.sub ⟨k, Nat.lt_succ_of_le hk⟩).mem v → U₂.mem v
  have hP0 : P 0 (Nat.zero_le fil.len) := fun v _ hv0 => by
    rw [fil.bot_zero v hv0]
    exact U₂.zero_mem
  have hPn : ¬ P fil.len (Nat.le_refl fil.len) := by
    intro hall
    obtain ⟨y, hy⟩ := hirr.1
    obtain ⟨x, hx⟩ := hfsurj y
    have hx2 : U₂.mem x.1 := hall x.1 x.2 (fil.top_univ x.1)
    have hf0 : f.toFun x = σ.vec.zero := (hfker x).mpr hx2
    rw [hx] at hf0
    exact hy hf0
  obtain ⟨i, hi_in, hi_out⟩ := exists_transition_step P hP0 hPn
  refine ⟨i, fun piece q _ hqker => ?_⟩
  let Fi := fil.sub ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let Fi1 := fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  let V₁ : SubRep piece :=
    { mem := fun y => ∃ v, U₁.mem v ∧ ∃ hv : Fi1.mem v, q.toFun ⟨v, hv⟩ = y
      zero_mem := ⟨ρ.vec.zero, U₁.zero_mem, Fi1.zero_mem, repHom_map_zero q⟩
      add_mem := fun {_ _} ⟨v₁, hu₁, hf₁, hq₁⟩ ⟨v₂, hu₂, hf₂, hq₂⟩ =>
        ⟨ρ.vec.add v₁ v₂, U₁.add_mem hu₁ hu₂, Fi1.add_mem hf₁ hf₂, by
          have := q.map_add ⟨v₁, hf₁⟩ ⟨v₂, hf₂⟩
          rw [hq₁, hq₂] at this; exact this⟩
      neg_mem := fun {_} ⟨v, hu, hf, hq⟩ =>
        ⟨ρ.vec.neg v, U₁.neg_mem hu, Fi1.neg_mem hf, by
          have := repHom_map_neg q ⟨v, hf⟩
          rw [hq] at this; exact this⟩
      smul_mem := fun c {_} ⟨v, hu, hf, hq⟩ =>
        ⟨ρ.vec.smul c v, U₁.smul_mem c hu, Fi1.smul_mem c hf, by
          have := q.map_smul c ⟨v, hf⟩
          rw [hq] at this; exact this⟩
      act_mem := fun g {_} ⟨v, hu, hf, hq⟩ =>
        ⟨ρ.act g v, U₁.act_mem g hu, Fi1.act_mem g hf, by
          have := q.map_act g ⟨v, hf⟩
          rw [hq] at this; exact this⟩ }
  let V₂ : SubRep piece :=
    { mem := fun y => ∃ v, U₂.mem v ∧ ∃ hv : Fi1.mem v, q.toFun ⟨v, hv⟩ = y
      zero_mem := ⟨ρ.vec.zero, U₂.zero_mem, Fi1.zero_mem, repHom_map_zero q⟩
      add_mem := fun {_ _} ⟨v₁, hu₁, hf₁, hq₁⟩ ⟨v₂, hu₂, hf₂, hq₂⟩ =>
        ⟨ρ.vec.add v₁ v₂, U₂.add_mem hu₁ hu₂, Fi1.add_mem hf₁ hf₂, by
          have := q.map_add ⟨v₁, hf₁⟩ ⟨v₂, hf₂⟩
          rw [hq₁, hq₂] at this; exact this⟩
      neg_mem := fun {_} ⟨v, hu, hf, hq⟩ =>
        ⟨ρ.vec.neg v, U₂.neg_mem hu, Fi1.neg_mem hf, by
          have := repHom_map_neg q ⟨v, hf⟩
          rw [hq] at this; exact this⟩
      smul_mem := fun c {_} ⟨v, hu, hf, hq⟩ =>
        ⟨ρ.vec.smul c v, U₂.smul_mem c hu, Fi1.smul_mem c hf, by
          have := q.map_smul c ⟨v, hf⟩
          rw [hq] at this; exact this⟩
      act_mem := fun g {_} ⟨v, hu, hf, hq⟩ =>
        ⟨ρ.act g v, U₂.act_mem g hu, Fi1.act_mem g hf, by
          have := q.map_act g ⟨v, hf⟩
          rw [hq] at this; exact this⟩ }
  have hV21 : ∀ y, V₂.mem y → V₁.mem y := fun _ ⟨v, hu2, hv, hq⟩ => ⟨v, hU21 v hu2, hv, hq⟩
  have hwd : ∀ (v₁ v₂ : ρ.vec.V) (hu₁ : U₁.mem v₁) (hu₂ : U₁.mem v₂)
      (hf₁ : Fi1.mem v₁) (hf₂ : Fi1.mem v₂),
      q.toFun ⟨v₁, hf₁⟩ = q.toFun ⟨v₂, hf₂⟩ →
      f.toFun ⟨v₁, hu₁⟩ = f.toFun ⟨v₂, hu₂⟩ := by
    intro v₁ v₂ hu₁ hu₂ hf₁ hf₂ hqeq
    let x1 : (SubRepToRep (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).vec.V := ⟨v₁, hf₁⟩
    let x2 : (SubRepToRep (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).vec.V := ⟨v₂, hf₂⟩
    have hdiff_q : q.toFun ((SubRepToRep (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).vec.add x1
        ((SubRepToRep (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).vec.neg x2)) = piece.vec.zero := by
      rw [q.map_add, repHom_map_neg, hqeq, kvec_add_right_neg]
    have hdiff_Fi : Fi.mem (ρ.vec.add v₁ (ρ.vec.neg v₂)) := (hqker _).mp hdiff_q
    have hdiff_U1 : U₁.mem (ρ.vec.add v₁ (ρ.vec.neg v₂)) := U₁.add_mem hu₁ (U₁.neg_mem hu₂)
    have hdiff_U2 : U₂.mem (ρ.vec.add v₁ (ρ.vec.neg v₂)) := hi_in _ hdiff_U1 hdiff_Fi
    let u1 : (SubRepToRep U₁).vec.V := ⟨v₁, hu₁⟩
    let u2 : (SubRepToRep U₁).vec.V := ⟨v₂, hu₂⟩
    have hdiff_f : f.toFun ((SubRepToRep U₁).vec.add u1 ((SubRepToRep U₁).vec.neg u2)) =
        σ.vec.zero := (hfker _).mpr hdiff_U2
    rw [f.map_add, repHom_map_neg] at hdiff_f
    exact kvec_sub_eq_zero σ.vec hdiff_f
  let pickV (y : (SubRepToRep V₁).vec.V) : ρ.vec.V := Classical.choose y.2
  have hpickU (y : (SubRepToRep V₁).vec.V) : U₁.mem (pickV y) :=
    (Classical.choose_spec y.2).1
  have hpickF (y : (SubRepToRep V₁).vec.V) : Fi1.mem (pickV y) :=
    (Classical.choose_spec y.2).2.1
  have hpickQ (y : (SubRepToRep V₁).vec.V) : q.toFun ⟨pickV y, hpickF y⟩ = y.1 :=
    (Classical.choose_spec y.2).2.2
  let ψ : RepHom (SubRepToRep V₁) σ :=
    { toFun := fun y => f.toFun ⟨pickV y, hpickU y⟩
      map_add := fun y₁ y₂ => by
        have hqeq : q.toFun ⟨pickV ((SubRepToRep V₁).vec.add y₁ y₂),
              hpickF ((SubRepToRep V₁).vec.add y₁ y₂)⟩ =
            q.toFun ⟨ρ.vec.add (pickV y₁) (pickV y₂),
              Fi1.add_mem (hpickF y₁) (hpickF y₂)⟩ := by
          rw [hpickQ]
          have := q.map_add ⟨pickV y₁, hpickF y₁⟩ ⟨pickV y₂, hpickF y₂⟩
          rw [hpickQ, hpickQ] at this; exact this.symm
        have := hwd _ _ (hpickU _) (U₁.add_mem (hpickU y₁) (hpickU y₂))
          (hpickF _) (Fi1.add_mem (hpickF y₁) (hpickF y₂)) hqeq
        rw [this]
        exact f.map_add ⟨pickV y₁, hpickU y₁⟩ ⟨pickV y₂, hpickU y₂⟩
      map_smul := fun c y => by
        have hqeq : q.toFun ⟨pickV ((SubRepToRep V₁).vec.smul c y),
              hpickF ((SubRepToRep V₁).vec.smul c y)⟩ =
            q.toFun ⟨ρ.vec.smul c (pickV y), Fi1.smul_mem c (hpickF y)⟩ := by
          rw [hpickQ]
          have := q.map_smul c ⟨pickV y, hpickF y⟩
          rw [hpickQ] at this; exact this.symm
        have := hwd _ _ (hpickU _) (U₁.smul_mem c (hpickU y))
          (hpickF _) (Fi1.smul_mem c (hpickF y)) hqeq
        rw [this]
        exact f.map_smul c ⟨pickV y, hpickU y⟩
      map_act := fun g y => by
        have hqeq : q.toFun ⟨pickV ((SubRepToRep V₁).act g y),
              hpickF ((SubRepToRep V₁).act g y)⟩ =
            q.toFun ⟨ρ.act g (pickV y), Fi1.act_mem g (hpickF y)⟩ := by
          rw [hpickQ]
          have := q.map_act g ⟨pickV y, hpickF y⟩
          rw [hpickQ] at this; exact this.symm
        have := hwd _ _ (hpickU _) (U₁.act_mem g (hpickU y))
          (hpickF _) (Fi1.act_mem g (hpickF y)) hqeq
        rw [this]
        exact f.map_act g ⟨pickV y, hpickU y⟩ }
  have hψnz : RepHomNonzero ψ := by
    have hex : ∃ v, U₁.mem v ∧ Fi1.mem v ∧ ¬ U₂.mem v := by
      apply Classical.byContradiction
      intro hno
      apply hi_out
      intro v hu1 hfi1
      apply Classical.byContradiction
      intro hnu2
      exact hno ⟨v, hu1, hfi1, hnu2⟩
    obtain ⟨v, hu1, hfi1, hnu2⟩ := hex
    let y : (SubRepToRep V₁).vec.V := ⟨q.toFun ⟨v, hfi1⟩, ⟨v, hu1, hfi1, rfl⟩⟩
    refine ⟨y, ?_⟩
    have hfeq : ψ.toFun y = f.toFun ⟨v, hu1⟩ :=
      hwd (pickV y) v (hpickU y) hu1 (hpickF y) hfi1 (hpickQ y)
    rw [hfeq]
    intro hz
    exact hnu2 ((hfker ⟨v, hu1⟩).mp hz)
  refine ⟨V₁, V₂, hV21, ψ, repHom_surj_of_irreducible hirr ψ hψnz, ?_⟩
  intro y
  constructor
  · intro hz
    have hu2 : U₂.mem (pickV y) := (hfker ⟨pickV y, hpickU y⟩).mp hz
    exact ⟨pickV y, hu2, hpickF y, hpickQ y⟩
  · intro ⟨v, hu2, hfi1, hqv⟩
    have hfeq : ψ.toFun y = f.toFun ⟨v, hU21 v hu2⟩ :=
      hwd (pickV y) v (hpickU y) (hU21 v hu2) (hpickF y) hfi1 ((hpickQ y).trans hqv.symm)
    rw [hfeq]
    exact (hfker ⟨v, hU21 v hu2⟩).mpr hu2

private theorem nonvanishing_principal_series_subquotient
    (S : SplitParabolicSystem.{u})
    (χ : CharData (SubgroupGrp (S.levi S.borelIdx).M) S.F)
    (π : Rep S.grp S.F)
    (hsmooth : IsSmoothRep S.sf π)
    (hcf : IsCompositionFactor π
      (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ))) :
    RepNonzero (jacquetModule π (S.levi S.borelIdx) (S.modChar S.borelIdx)) := by
  obtain ⟨p, σ, hσ_irr, hcusp, f, hfnz⟩ := S.jacquet_subrep π hsmooth hcf.1
  let toJ := frobToJ S.sf (S.levi p) (S.modChar p) π σ
  let fromJ := frobFromJ S.sf (S.levi p) (S.modChar p) π hsmooth σ
  have hft : fromJ (toJ f) = f := frob_left_inv S.sf (S.levi p) (S.modChar p) π hsmooth σ f
  have htoJnz : RepHomNonzero (toJ f) := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ x, (toJ f).toFun x = σ.vec.zero := by
      intro x
      apply Classical.byContradiction
      intro hne
      exact hno ⟨x, hne⟩
    obtain ⟨v, hv⟩ := hfnz
    have hall_v : ∀ x, (f.toFun v).fn x = σ.vec.zero := by
      intro x
      have h2 := congrArg (fun φ : RepHom π (parabolicIndRep S.sf (S.levi p) (S.modChar p) σ) =>
        (φ.toFun v).fn x) hft
      rw [← h2]
      dsimp only [fromJ, frobFromJ]
      exact hall _
    exact hv (parabolicIndVec_ext hall_v)
  have hp_eq : p = S.borelIdx := by
    apply Classical.byContradiction
    intro hp_ne
    have htoJsurj := repHom_surj_of_irreducible hσ_irr (toJ f) htoJnz
    let indB := parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ)
    have hindB_smooth : IsSmoothRep S.sf indB :=
      parabolicIndRep_smooth S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ)
    have hσ_subq_P : IsSubquotient σ (jacquetModule indB (S.levi p) (S.modChar p)) :=
      jacquet_subquotient_of_subquotient (S.levi p) (S.modChar p)
        (S.averaging p indB hindB_smooth) hcf.2 (toJ f) htoJsurj
    obtain ⟨fil, hfil⟩ := S.geom_lemma p χ
    obtain ⟨i, hi⟩ := subquotient_of_filtration hσ_irr hσ_subq_P fil
    obtain ⟨w, q, hqsurj, hqker⟩ := hfil i
    have hσ_subq_piece := hi _ q hqsurj hqker
    obtain ⟨g, hgnz⟩ := S.supercuspidal_splits p σ (S.wAct w χ) hσ_irr hcusp hσ_subq_piece
    have hσ_smooth := S.supercuspidal_smooth p σ hσ_irr hcusp
    let ψ := pullChar (S.torusMap p) (S.torusMap_one p) (S.torusMap_mul p) (S.wAct w χ)
    let toJM := frobToJ (S.leviSmooth p) (S.borelInLevi p) (S.borelInLeviMod p) σ (CharRep ψ)
    let fromJM := frobFromJ (S.leviSmooth p) (S.borelInLevi p) (S.borelInLeviMod p) σ hσ_smooth (CharRep ψ)
    have hftM : fromJM (toJM g) = g :=
      frob_left_inv (S.leviSmooth p) (S.borelInLevi p) (S.borelInLeviMod p) σ hσ_smooth (CharRep ψ) g
    have htoJMnz : RepHomNonzero (toJM g) := by
      apply Classical.byContradiction
      intro hno
      have hall : ∀ x, (toJM g).toFun x = (CharRep ψ).vec.zero := by
        intro x
        apply Classical.byContradiction
        intro hne
        exact hno ⟨x, hne⟩
      obtain ⟨v, hv⟩ := hgnz
      have hall_v : ∀ x, (g.toFun v).fn x = (CharRep ψ).vec.zero := by
        intro x
        have h2 := congrArg (fun φ => (φ.toFun v).fn x) hftM
        rw [← h2]
        dsimp only [fromJM, frobFromJ]
        exact hall _
      exact hv (parabolicIndVec_ext hall_v)
    obtain ⟨z, hz⟩ := htoJMnz
    have hz_ne : z ≠ (jacquetModule σ (S.borelInLevi p) (S.borelInLeviMod p)).vec.zero := by
      intro h0
      rw [h0, repHom_map_zero] at hz
      exact hz rfl
    exact hcusp hp_ne ⟨z, hz_ne⟩
  subst hp_eq
  obtain ⟨z, hz⟩ := htoJnz
  refine ⟨z, ?_⟩
  intro h0
  rw [h0, repHom_map_zero] at hz
  exact hz rfl

/-! ## 5. Proof of Conjunct (4): Regular Character Composition Length Bound -/

private theorem smooth_of_subrep
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {sf : SmoothFilter grp} {ρ : Rep grp F} (hsmooth : IsSmoothRep sf ρ) (W : SubRep ρ) :
    IsSmoothRep sf (SubRepToRep W) := by
  intro v
  obtain ⟨H, hO, hfix⟩ := hsmooth v.1
  exact ⟨H, hO, fun h hh => Subtype.ext (hfix h hh)⟩

private theorem smooth_of_quotient
    {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {sf : SmoothFilter grp} {ρ₁ ρ₂ : Rep grp F} (hsmooth : IsSmoothRep sf ρ₁)
    (q : RepHom ρ₁ ρ₂) (hsurj : ∀ y, ∃ x, q.toFun x = y) :
    IsSmoothRep sf ρ₂ := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨H, hO, hfix⟩ := hsmooth x
  exact ⟨H, hO, fun h hh => by rw [← q.map_act, hfix h hh]⟩

private def finSum {K : Type u} (F : FieldData K) : (n : Nat) → (Fin n → K) → K
  | 0, _ => F.zero
  | n + 1, f => F.add (finSum F n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

private theorem finSum_zero {K : Type u} (F : FieldData K) (n : Nat) (f : Fin n → K)
    (h : ∀ i, f i = F.zero) : finSum F n f = F.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show F.add (finSum F m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨m, Nat.lt_succ_self m⟩) = F.zero
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => h _), h, F.zero_add]

private theorem finSum_add {K : Type u} (F : FieldData K) (n : Nat) (f g : Fin n → K) :
    finSum F n (fun i => F.add (f i) (g i)) = F.add (finSum F n f) (finSum F n g) := by
  induction n with
  | zero => exact (F.zero_add F.zero).symm
  | succ m ih =>
    show F.add (finSum F m (fun i => F.add (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)))
        (F.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩)) =
      F.add (F.add (finSum F m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨m, Nat.lt_succ_self m⟩))
        (F.add (finSum F m (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (g ⟨m, Nat.lt_succ_self m⟩))
    rw [ih]
    have : Std.Associative F.add := ⟨F.add_assoc⟩
    have : Std.Commutative F.add := ⟨F.add_comm⟩
    ac_rfl

private theorem finSum_neg {K : Type u} (F : FieldData K) (n : Nat) (f : Fin n → K) :
    finSum F n (fun i => F.neg (f i)) = F.neg (finSum F n f) := by
  induction n with
  | zero => exact (field_neg_zero F).symm
  | succ m ih =>
    show F.add (finSum F m (fun i => F.neg (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)))
        (F.neg (f ⟨m, Nat.lt_succ_self m⟩)) =
      F.neg (F.add (finSum F m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨m, Nat.lt_succ_self m⟩))
    rw [ih, field_neg_add]

private theorem finSum_mul_right {K : Type u} (F : FieldData K) (n : Nat) (f : Fin n → K) (c : K) :
    finSum F n (fun i => F.mul (f i) c) = F.mul (finSum F n f) c := by
  induction n with
  | zero => exact (field_zero_mul F c).symm
  | succ m ih =>
    show F.add (finSum F m (fun i => F.mul (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) c))
        (F.mul (f ⟨m, Nat.lt_succ_self m⟩) c) =
      F.mul (F.add (finSum F m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨m, Nat.lt_succ_self m⟩)) c
    rw [ih, field_right_distrib]

private def skipIdx {m : Nat} (p : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if _ : i.1 < p.1 then ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

private theorem skipIdx_ne {m : Nat} (p : Fin (m + 1)) (i : Fin m) : skipIdx p i ≠ p := by
  unfold skipIdx
  split
  · rename_i h; intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
  · rename_i h; intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega

private theorem finSum_skipIdx {K : Type u} (F : FieldData K) {m : Nat} (p : Fin (m + 1))
    (f : Fin (m + 1) → K) :
    finSum F (m + 1) f = F.add (finSum F m (fun i => f (skipIdx p i))) (f p) := by
  induction m with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hp
    rfl
  | succ k ih =>
    have : Std.Associative F.add := ⟨F.add_assoc⟩
    have : Std.Commutative F.add := ⟨F.add_comm⟩
    by_cases hplast : p.1 = k + 1
    · have hp : p = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hplast
      subst hp
      show F.add (finSum F (k + 1) (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
          (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
        F.add (finSum F (k + 1) (fun i => f (skipIdx ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ i)))
          (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
      congr 1
      have hfun : (fun i : Fin (k + 1) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
          (fun i : Fin (k + 1) => f (skipIdx ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ i)) := by
        funext i
        unfold skipIdx
        rw [dif_pos i.2]
      rw [hfun]
    · have hplt : p.1 < k + 1 := by omega
      let p' : Fin (k + 1) := ⟨p.1, hplt⟩
      let f' : Fin (k + 1) → K := fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      have hih := ih p' f'
      show F.add (finSum F (k + 1) f') (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
        F.add (F.add (finSum F k (fun i => f (skipIdx p ⟨i.1, Nat.lt_succ_of_lt i.2⟩)))
          (f (skipIdx p ⟨k, Nat.lt_succ_self k⟩))) (f p)
      have hlast : skipIdx p ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
        unfold skipIdx
        have hnlt : ¬ (k < p.1) := by omega
        rw [dif_neg hnlt]
      have hinit : (fun i : Fin k => f (skipIdx p ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
          (fun i : Fin k => f' (skipIdx p' i)) := by
        funext i
        unfold skipIdx
        by_cases hlt : i.1 < p.1
        · rw [dif_pos hlt, dif_pos hlt]
        · rw [dif_neg hlt, dif_neg hlt]
      have hfp : f' p' = f p := rfl
      rw [hih, hlast, hinit, hfp]
      ac_rfl

private def LinIndep {K : Type u} (F : FieldData K) (d n : Nat) (v : Fin n → Fin d → K) : Prop :=
  ∀ c : Fin n → K,
    (∀ j : Fin d, finSum F n (fun i => F.mul (c i) (v i j)) = F.zero) →
    ∀ i : Fin n, c i = F.zero

private theorem lin_indep_le_dim {K : Type u} (F : FieldData K) :
    ∀ (d n : Nat) (v : Fin n → Fin d → K), LinIndep F d n v → n ≤ d := by
  intro d
  induction d with
  | zero =>
    intro n v hind
    cases n with
    | zero => exact Nat.le_refl 0
    | succ m =>
      have h := hind (fun _ => F.one) (fun j => Fin.elim0 j) ⟨0, Nat.zero_lt_succ m⟩
      exact absurd h F.one_ne_zero
  | succ d' ih =>
    intro n v hind
    cases n with
    | zero => exact Nat.zero_le _
    | succ m =>
      by_cases hall0 : ∀ i : Fin (m + 1), v i ⟨0, Nat.zero_lt_succ d'⟩ = F.zero
      · have hind' : LinIndep F d' (m + 1) (fun i j => v i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
          intro c hc
          apply hind c
          intro j
          cases j with
          | mk jv hj =>
            cases jv with
            | zero =>
              exact finSum_zero F (m + 1) _ (fun i => by rw [hall0 i, field_mul_zero])
            | succ j' =>
              exact hc ⟨j', Nat.lt_of_succ_lt_succ hj⟩
        exact Nat.le_trans (ih (m + 1) _ hind') (Nat.le_succ d')
      · have hex : ∃ p : Fin (m + 1), v p ⟨0, Nat.zero_lt_succ d'⟩ ≠ F.zero := by
          apply Classical.byContradiction
          intro hno
          apply hall0; intro i
          apply Classical.byContradiction
          intro hne
          exact hno ⟨i, hne⟩
        obtain ⟨p, hp⟩ := hex
        let α : Fin m → K := fun i =>
          F.mul (v (skipIdx p i) ⟨0, Nat.zero_lt_succ d'⟩) (F.inv (v p ⟨0, Nat.zero_lt_succ d'⟩))
        let w : Fin m → Fin d' → K := fun i j =>
          F.add (v (skipIdx p i) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
            (F.neg (F.mul (α i) (v p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)))
        have hindw : LinIndep F d' m w := by
          intro c hc
          let cp : K := F.neg (finSum F m (fun i => F.mul (c i) (α i)))
          let c' : Fin (m + 1) → K := fun k =>
            if hk : k = p then cp
            else if hlt : k.1 < p.1 then c ⟨k.1, by omega⟩
            else c ⟨k.1 - 1, by omega⟩
          have hc'_p : c' p = cp := dif_pos rfl
          have hc'_skip : ∀ i : Fin m, c' (skipIdx p i) = c i := by
            intro i
            have hne := skipIdx_ne p i
            dsimp only [c']
            rw [dif_neg hne]
            by_cases hlt : i.1 < p.1
            · have hval : (skipIdx p i).1 = i.1 := by unfold skipIdx; rw [dif_pos hlt]
              simp only [hval, hlt, dite_true]
            · have hval : (skipIdx p i).1 = i.1 + 1 := by unfold skipIdx; rw [dif_neg hlt]
              have hnot : ¬ (i.1 + 1 < p.1) := by omega
              simp only [hval, hnot, dite_false]
              exact congrArg c (Fin.ext (Nat.add_sub_cancel i.1 1))
          have hsum0 : ∀ j : Fin (d' + 1),
              finSum F (m + 1) (fun k => F.mul (c' k) (v k j)) = F.zero := by
            intro j
            rw [finSum_skipIdx F p]
            have hfun : (fun i : Fin m => F.mul (c' (skipIdx p i)) (v (skipIdx p i) j)) =
                (fun i : Fin m => F.mul (c i) (v (skipIdx p i) j)) := by
              funext i; rw [hc'_skip i]
            rw [hfun, hc'_p]
            cases j with
            | mk jv hj =>
              cases jv with
              | zero =>
                have hvp : F.mul cp (v p ⟨0, Nat.zero_lt_succ d'⟩) =
                    F.neg (finSum F m (fun i => F.mul (c i) (v (skipIdx p i) ⟨0, Nat.zero_lt_succ d'⟩))) := by
                  dsimp only [cp]
                  rw [field_neg_mul, ← finSum_mul_right]
                  congr 1
                  have hterm : (fun i : Fin m => F.mul (F.mul (c i) (α i)) (v p ⟨0, Nat.zero_lt_succ d'⟩)) =
                      (fun i : Fin m => F.mul (c i) (v (skipIdx p i) ⟨0, Nat.zero_lt_succ d'⟩)) := by
                    funext i
                    dsimp only [α]
                    rw [F.mul_assoc, F.mul_assoc, field_inv_mul_cancel F hp, field_mul_one]
                  rw [hterm]
                rw [hvp, field_add_right_neg]
              | succ j' =>
                have hcj := hc ⟨j', Nat.lt_of_succ_lt_succ hj⟩
                have hsplit : finSum F m (fun i => F.mul (c i) (w i ⟨j', Nat.lt_of_succ_lt_succ hj⟩)) =
                    F.add (finSum F m (fun i => F.mul (c i) (v (skipIdx p i) ⟨j' + 1, hj⟩)))
                      (F.mul cp (v p ⟨j' + 1, hj⟩)) := by
                  have hterm : (fun i : Fin m => F.mul (c i) (w i ⟨j', Nat.lt_of_succ_lt_succ hj⟩)) =
                      (fun i : Fin m => F.add (F.mul (c i) (v (skipIdx p i) ⟨j' + 1, hj⟩))
                        (F.neg (F.mul (F.mul (c i) (α i)) (v p ⟨j' + 1, hj⟩)))) := by
                    funext i
                    dsimp only [w]
                    rw [F.left_distrib, field_mul_neg, ← F.mul_assoc]
                  rw [hterm, finSum_add, finSum_neg, finSum_mul_right, ← field_neg_mul]
                rw [← hsplit]
                exact hcj
          have hc'0 := hind c' hsum0
          intro i
          rw [← hc'_skip i]
          exact hc'0 (skipIdx p i)
        exact Nat.succ_le_succ (ih m w hindw)

private def vecSum {K : Type u} {F : FieldData K} (V : KVec F) : (n : Nat) → (Fin n → V.V) → V.V
  | 0, _ => V.zero
  | n + 1, f => V.add (vecSum V n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

private theorem kLinMap_map_zero {K : Type u} {F : FieldData K} {V₁ V₂ : KVec F}
    (f : KLinMap V₁ V₂) : f.toFun V₁.zero = V₂.zero := by
  calc f.toFun V₁.zero = f.toFun (V₁.smul F.zero V₁.zero) := by rw [kvec_zero_smul]
    _ = V₂.smul F.zero (f.toFun V₁.zero) := f.map_smul _ _
    _ = V₂.zero := kvec_zero_smul _ _

private theorem kLinMap_map_vecSum {K : Type u} {F : FieldData K} {V : KVec F} {d : Nat}
    (emb : KLinMap V (CoordVec F d)) (n : Nat) (f : Fin n → V.V) (j : Fin d) :
    emb.toFun (vecSum V n f) j = finSum F n (fun i => emb.toFun (f i) j) := by
  induction n with
  | zero =>
    show emb.toFun V.zero j = F.zero
    rw [kLinMap_map_zero]; rfl
  | succ m ih =>
    show emb.toFun (V.add (vecSum V m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (f ⟨m, Nat.lt_succ_self m⟩)) j = _
    rw [emb.map_add]
    show F.add (emb.toFun (vecSum V m _) j) (emb.toFun (f ⟨m, Nat.lt_succ_self m⟩) j) = _
    rw [ih]
    rfl

private theorem filtration_mono_le {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ : Rep grp F} (fil : FiniteFiltration ρ) :
    ∀ {a b : Nat} (ha : a < fil.len + 1) (hb : b < fil.len + 1), a ≤ b →
      ∀ v, (fil.sub ⟨a, ha⟩).mem v → (fil.sub ⟨b, hb⟩).mem v := by
  intro a b ha hb hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; intro _ hv; exact hv
  | succ b' ih =>
    by_cases hlt : a ≤ b'
    · intro v hv
      have h1 := ih (Nat.lt_of_succ_lt (Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ hb))) hlt v hv
      exact fil.mono ⟨b', Nat.lt_of_succ_lt_succ hb⟩ v h1
    · have heq : a = b' + 1 := by omega
      subst heq; intro _ hv; exact hv

private theorem exists_last_nonzero {K : Type u} (F : FieldData K) :
    ∀ (n : Nat) (c : Fin n → K), (∃ i, c i ≠ F.zero) →
      ∃ k : Fin n, c k ≠ F.zero ∧ ∀ j : Fin n, k.1 < j.1 → c j = F.zero := by
  intro n
  induction n with
  | zero => intro _ ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    intro c ⟨i, hi⟩
    by_cases hlast : c ⟨m, Nat.lt_succ_self m⟩ ≠ F.zero
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast, fun j hj => by
        have := j.2; dsimp only at hj; omega⟩
    · have hlast0 : c ⟨m, Nat.lt_succ_self m⟩ = F.zero := by
        apply Classical.byContradiction; intro hne; exact hlast hne
      have hilt : i.1 < m := by
        by_cases heq : i.1 = m
        · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
          rw [this] at hi; exact absurd hlast0 hi
        · omega
      obtain ⟨k, hk1, hk2⟩ := ih (fun j => c ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨⟨i.1, hilt⟩, hi⟩
      refine ⟨⟨k.1, Nat.lt_succ_of_lt k.2⟩, hk1, fun j hj => ?_⟩
      by_cases hjm : j.1 = m
      · have : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
        rw [this]; exact hlast0
      · exact hk2 ⟨j.1, by omega⟩ hj

private theorem vecSum_trunc {K : Type u} {F : FieldData K} (V : KVec F) :
    ∀ (n : Nat) (k : Fin n) (f : Fin n → V.V),
      (∀ j : Fin n, k.1 < j.1 → f j = V.zero) →
      vecSum V n f =
        V.add (vecSum V k.1 (fun i => f ⟨i.1, Nat.lt_trans i.2 k.2⟩)) (f k) := by
  intro n
  induction n with
  | zero => intro k; exact Fin.elim0 k
  | succ m ih =>
    intro k f hzero
    by_cases hkm : k.1 = m
    · have hk : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hkm
      subst hk; rfl
    · have hklt : k.1 < m := by omega
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ = V.zero := hzero ⟨m, Nat.lt_succ_self m⟩ hklt
      show V.add (vecSum V m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
          (f ⟨m, Nat.lt_succ_self m⟩) = _
      rw [hlast, kvec_add_zero]
      exact ih ⟨k.1, hklt⟩ (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun j hj => hzero ⟨j.1, Nat.lt_succ_of_lt j.2⟩ hj)

private theorem composition_length_bound
    (S : SplitParabolicSystem.{u})
    (χ : CharData (SubgroupGrp (S.levi S.borelIdx).M) S.F)
    (_hreg : IsRegularChar S χ)
    (d : Nat)
    (emb : KLinMap
      (jacquetModule
        (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ))
        (S.levi S.borelIdx) (S.modChar S.borelIdx)).vec
      (CoordVec S.F d))
    (hemb_inj : ∀ x y, emb.toFun x = emb.toFun y → x = y)
    (fil : FiniteFiltration
      (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ)))
    (hcs : IsCompositionSeries
      (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ)) fil) :
    fil.len ≤ d := by
  let indB := parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ)
  let LB := S.levi S.borelIdx
  let δB := S.modChar S.borelIdx
  let J := jacquetModule indB LB δB
  have hindB_smooth : IsSmoothRep S.sf indB :=
    parabolicIndRep_smooth S.sf LB δB (CharRep χ)
  have avgB := S.averaging S.borelIdx indB hindB_smooth
  have hstep : ∀ i : Fin fil.len,
      ∃ w : indB.vec.V,
        (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).mem w ∧
        ∀ u : indB.vec.V, (fil.sub ⟨i.1, Nat.lt_succ_of_lt i.2⟩).mem u →
          jacquetMk indB LB.N w ≠ jacquetMk indB LB.N u := by
    intro i
    obtain ⟨π, hπ_irr, q, hqsurj, hqker⟩ := hcs i
    have hπ_smooth : IsSmoothRep S.sf π :=
      smooth_of_quotient (smooth_of_subrep hindB_smooth _) q hqsurj
    have hπ_cf : IsCompositionFactor π indB :=
      ⟨hπ_irr, fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩,
       fil.sub ⟨i.1, Nat.lt_succ_of_lt i.2⟩, fil.mono i, q, hqsurj, hqker⟩
    obtain ⟨z, hz⟩ := nonvanishing_principal_series_subquotient S χ π hπ_smooth hπ_cf
    induction z using Quot.ind with | _ y =>
    obtain ⟨w, hw⟩ := hqsurj y
    refine ⟨w.1, w.2, fun u hu heq => ?_⟩
    have hu1 : (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).mem u := fil.mono i u hu
    have heqW : jacquetMk (SubRepToRep (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) LB.N w =
        jacquetMk (SubRepToRep (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) LB.N ⟨u, hu1⟩ :=
      jacquet_exact LB δB indB avgB (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) _ _ heq
    have hmap := congrArg (jacquetMap LB δB q).toFun heqW
    change jacquetMk π LB.N (q.toFun w) = jacquetMk π LB.N (q.toFun ⟨u, hu1⟩) at hmap
    rw [hw, (hqker ⟨u, hu1⟩).mpr hu] at hmap
    exact hz hmap
  let wVec : Fin fil.len → indB.vec.V := fun i => Classical.choose (hstep i)
  have hw_mem : ∀ i : Fin fil.len, (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).mem (wVec i) :=
    fun i => (Classical.choose_spec (hstep i)).1
  have hw_not_prev : ∀ i : Fin fil.len, ∀ u,
      (fil.sub ⟨i.1, Nat.lt_succ_of_lt i.2⟩).mem u →
      jacquetMk indB LB.N (wVec i) ≠ jacquetMk indB LB.N u :=
    fun i => (Classical.choose_spec (hstep i)).2
  let mkW : Fin fil.len → J.vec.V := fun i => jacquetMk indB LB.N (wVec i)
  let vCoord : Fin fil.len → Fin d → S.K :=
    fun i => emb.toFun (mkW i)
  have hind : LinIndep S.F d fil.len vCoord := by
    intro c hc
    have hemb0 : emb.toFun (vecSum J.vec fil.len (fun i => J.vec.smul (c i) (mkW i))) =
        (CoordVec S.F d).zero := by
      funext j
      rw [kLinMap_map_vecSum]
      have hterm : (fun i : Fin fil.len => emb.toFun (J.vec.smul (c i) (mkW i)) j) =
          (fun i : Fin fil.len => S.F.mul (c i) (vCoord i j)) := by
        funext i; rw [emb.map_smul]; rfl
      rw [hterm]
      exact hc j
    have hsum0 : vecSum J.vec fil.len (fun i => J.vec.smul (c i) (mkW i)) = J.vec.zero := by
      apply hemb_inj
      rw [hemb0, kLinMap_map_zero]
    intro i0
    apply Classical.byContradiction
    intro hne0
    obtain ⟨k, hck, hclast⟩ := exists_last_nonzero S.F fil.len c ⟨i0, hne0⟩
    have htrunc := vecSum_trunc J.vec fil.len k (fun i => J.vec.smul (c i) (mkW i))
      (fun j hj => by rw [hclast j hj, kvec_zero_smul])
    rw [hsum0] at htrunc
    have hprefix_mem : ∀ (m : Nat) (hm : m ≤ k.1),
        ∃ u : indB.vec.V, (fil.sub ⟨k.1, Nat.lt_succ_of_lt k.2⟩).mem u ∧
          vecSum J.vec m (fun i => J.vec.smul (c ⟨i.1, Nat.lt_trans (Nat.lt_of_lt_of_le i.2 hm) k.2⟩)
            (mkW ⟨i.1, Nat.lt_trans (Nat.lt_of_lt_of_le i.2 hm) k.2⟩)) =
          (jacquetMk indB LB.N u : J.vec.V) := by
      intro m hm
      induction m with
      | zero => exact ⟨indB.vec.zero, (fil.sub _).zero_mem, rfl⟩
      | succ m' ih =>
        obtain ⟨u, hu, hequ⟩ := ih (Nat.le_of_succ_le hm)
        let idx : Fin fil.len := ⟨m', Nat.lt_trans hm k.2⟩
        have hw_k : (fil.sub ⟨k.1, Nat.lt_succ_of_lt k.2⟩).mem (wVec idx) :=
          filtration_mono_le fil (Nat.succ_lt_succ idx.2) (Nat.lt_succ_of_lt k.2) hm _ (hw_mem idx)
        refine ⟨indB.vec.add u (indB.vec.smul (c idx) (wVec idx)),
          (fil.sub _).add_mem hu ((fil.sub _).smul_mem _ hw_k), ?_⟩
        show J.vec.add _ _ = _
        rw [hequ]
        rfl
    obtain ⟨u, hu, hequ⟩ := hprefix_mem k.1 (Nat.le_refl k.1)
    let mku : J.vec.V := jacquetMk indB LB.N u
    have hequ' : vecSum J.vec k.1 (fun i => J.vec.smul (c ⟨i.1, Nat.lt_trans i.2 k.2⟩) (mkW ⟨i.1, Nat.lt_trans i.2 k.2⟩)) = mku := hequ
    rw [hequ'] at htrunc
    have hck_w : J.vec.smul (c k) (mkW k) = J.vec.neg mku := by
      have h1 := congrArg (J.vec.add (J.vec.neg mku)) htrunc
      rw [kvec_add_zero, ← J.vec.add_assoc, J.vec.add_left_neg, J.vec.zero_add] at h1
      exact h1.symm
    have hw_eq : mkW k = J.vec.smul (S.F.inv (c k)) (J.vec.neg mku) := by
      have h2 := congrArg (J.vec.smul (S.F.inv (c k))) hck_w
      rw [← J.vec.mul_smul, field_inv_mul_cancel S.F hck, J.vec.one_smul] at h2
      exact h2
    exact hw_not_prev k _ ((fil.sub _).smul_mem _ ((fil.sub _).neg_mem hu)) hw_eq
  exact lin_indep_le_dim S.F d fil.len vCoord hind

/-! ## 6. Proof of Conjunct (5): Concrete Split Reductive Realization (`GL_2(𝔽_3)` over `ℚ`) -/

private def ratIsZero : RatQ → Prop :=
  Quot.lift (fun a : Int × Nat => a.1 = 0) (fun a b hab => by
    unfold RatRel at hab
    have ha_pos : (0 : Int) < Int.ofNat (a.2 + 1) := Int.ofNat_lt.mpr (Nat.succ_pos a.2)
    have hb_pos : (0 : Int) < Int.ofNat (b.2 + 1) := Int.ofNat_lt.mpr (Nat.succ_pos b.2)
    exact propext ⟨fun ha0 => by
      rw [ha0, Int.zero_mul] at hab
      rcases Int.mul_eq_zero.mp hab.symm with hb0 | hpos
      · exact hb0
      · omega,
    fun hb0 => by
      rw [hb0, Int.zero_mul] at hab
      rcases Int.mul_eq_zero.mp hab with ha0 | hpos
      · exact ha0
      · omega⟩)

private theorem ratMk_ne_zero (n : Int) (d : Nat) (hn : n ≠ 0) : ratMk n d ≠ ratField.zero := by
  intro h
  have h0 : ratIsZero (ratMk n d) = ratIsZero (ratMk 0 0) := congrArg ratIsZero h
  exact hn (Eq.mpr h0 rfl)

private def ratTwo : RatQ := ratField.add ratField.one ratField.one
private def ratThree : RatQ := ratField.add ratTwo ratField.one
private def ratFour : RatQ := ratField.add ratThree ratField.one
private def ratSix : RatQ := ratField.add ratThree ratThree

private theorem ratTwo_eq : ratTwo = ratMk 2 0 := by
  apply Quot.sound; unfold RatRel; decide

private theorem ratThree_eq : ratThree = ratMk 3 0 := by
  unfold ratThree; rw [ratTwo_eq]; apply Quot.sound; unfold RatRel; decide

private theorem ratFour_eq : ratFour = ratMk 4 0 := by
  unfold ratFour; rw [ratThree_eq]; apply Quot.sound; unfold RatRel; decide

private theorem ratSix_eq : ratSix = ratMk 6 0 := by
  unfold ratSix; rw [ratThree_eq]; apply Quot.sound; unfold RatRel; decide

private theorem ratTwo_ne_zero : ratTwo ≠ ratField.zero := by
  rw [ratTwo_eq]; exact ratMk_ne_zero 2 0 (by decide)

private theorem ratThree_ne_zero : ratThree ≠ ratField.zero := by
  rw [ratThree_eq]; exact ratMk_ne_zero 3 0 (by decide)

private theorem ratFour_ne_zero : ratFour ≠ ratField.zero := by
  rw [ratFour_eq]; exact ratMk_ne_zero 4 0 (by decide)

private theorem ratSix_ne_zero : ratSix ≠ ratField.zero := by
  rw [ratSix_eq]; exact ratMk_ne_zero 6 0 (by decide)

private theorem gl2_ext {x y : GL2F3} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only [GL2F3.mk.injEq]; exact ⟨ha, hb, hc, hd⟩

private def gl2G0 : GL2F3 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
private def gl2G1 : GL2F3 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
private def gl2G2 : GL2F3 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, by decide⟩
private def gl2G3 : GL2F3 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, by decide⟩
private def gl2U : GL2F3 := ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
private def gl2U2 : GL2F3 := ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
private def gl2Td : GL2F3 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩

private def gl2CosetRep (i : Fin 4) : GL2F3 :=
  match i.1 with
  | 0 => gl2G0
  | 1 => gl2G1
  | 2 => gl2G2
  | _ => gl2G3

private theorem gl2_borel_factor (g : GL2F3) :
    ∃ (m : { x : GL2F3 // gl2Borel.M.mem x }) (n : GL2F3),
      gl2Borel.N.mem n ∧
      g = gl2Grp.mul (gl2Grp.mul m.1 n) (gl2CosetRep (p1Act g ⟨0, by decide⟩)) := by
  have h : ∀ ga gb gc gd : Fin 3,
      if hdet : ((ga.1 * gd.1 + 2 * (gb.1 * gc.1)) % 3) ≠ 0 then
        let g' : GL2F3 := ⟨ga, gb, gc, gd, hdet⟩
        let r := gl2Grp.mul g' (gl2Grp.inv (gl2CosetRep (p1Act g' ⟨0, by decide⟩)))
        r.c.1 = 0 ∧ r.a.1 ≠ 0 ∧ r.d.1 ≠ 0
      else True := by decide
  have hg := h g.a g.b g.c g.d
  rw [dif_pos g.det_ne] at hg
  rcases hg with ⟨hrc, hra, hrd⟩
  let rep := gl2CosetRep (p1Act g ⟨0, by decide⟩)
  let r := gl2Grp.mul g (gl2Grp.inv rep)
  have hmdet : ((r.a.1 * r.d.1 + 2 * (0 * 0)) % 3) ≠ 0 := by
    have := r.det_ne; rw [hrc] at this; simpa using this
  let m : { x : GL2F3 // gl2Borel.M.mem x } :=
    ⟨⟨r.a, ⟨0, by decide⟩, ⟨0, by decide⟩, r.d, hmdet⟩, ⟨rfl, rfl⟩⟩
  let nb : Fin 3 := ⟨(r.a.1 * r.b.1) % 3, Nat.mod_lt _ (by decide)⟩
  let n : GL2F3 := ⟨⟨1, by decide⟩, nb, ⟨0, by decide⟩, ⟨1, by decide⟩, by
    show (1 * 1 + 2 * (nb.1 * 0)) % 3 ≠ 0; simp⟩
  have hmn : gl2Grp.mul m.1 n = r := by
    have hfin : ∀ ra rb rd : Fin 3, ra.1 ≠ 0 → rd.1 ≠ 0 →
        ((ra.1 * 1 + 0 * 0) % 3 = ra.1) ∧
        ((ra.1 * ((ra.1 * rb.1) % 3) + 0 * 1) % 3 = rb.1) ∧
        ((0 * 1 + rd.1 * 0) % 3 = 0) ∧
        ((0 * ((ra.1 * rb.1) % 3) + rd.1 * 1) % 3 = rd.1) := by decide
    have hf := hfin r.a r.b r.d hra hrd
    apply gl2_ext
    · exact Fin.ext hf.1
    · exact Fin.ext hf.2.1
    · exact Fin.ext (hf.2.2.1.trans hrc.symm)
    · exact Fin.ext hf.2.2.2
  refine ⟨m, n, ⟨rfl, rfl, rfl⟩, ?_⟩
  rw [hmn]
  show g = gl2Grp.mul (gl2Grp.mul g (gl2Grp.inv rep)) rep
  rw [gl2Grp.mul_assoc, gl2Grp.inv_mul_cancel, gl2Grp.mul_one]

private theorem gl2_chiReg_regular : ∃ t, gl2ChiRegConj.val t ≠ gl2ChiReg.val t := by
  refine ⟨⟨gl2Td, ⟨rfl, rfl⟩⟩, ?_⟩
  show ratField.neg ratField.one ≠ ratField.one
  intro h
  have h2 : ratTwo = ratField.zero := by
    calc ratTwo = ratField.add ratField.one ratField.one := rfl
      _ = ratField.add (ratField.neg ratField.one) ratField.one := by
          conv => lhs; lhs; rw [← h]
      _ = ratField.zero := ratField.add_left_neg _
  exact ratTwo_ne_zero h2

private def regFn (f : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg))
    (g : GL2F3) : RatQ := f.fn g

private theorem gl2_parabolic_reg_apply_factor
    (f : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg))
    (g h : GL2F3) (m : { x : GL2F3 // gl2Borel.M.mem x }) (n : GL2F3) (hn : gl2Borel.N.mem n)
    (heq : g = gl2Grp.mul (gl2Grp.mul m.1 n) h) :
    regFn f g = ratField.mul (gl2ChiReg.val m) (regFn f h) := by
  show (f.fn g : RatQ) = ratField.mul (gl2ChiReg.val m) (regFn f h)
  rw [heq, f.equivar m n hn h]
  exact ratField.one_mul (ratField.mul (gl2ChiReg.val m) (regFn f h))

private theorem gl2_parabolic_triv_apply_factor
    (f : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta))
    (g h : GL2F3) (m : { x : GL2F3 // gl2Borel.M.mem x }) (n : GL2F3) (hn : gl2Borel.N.mem n)
    (heq : g = gl2Grp.mul (gl2Grp.mul m.1 n) h) :
    (f.fn g : RatQ) = (f.fn h : RatQ) := by
  rw [heq, f.equivar m n hn h]
  exact (ratField.one_mul (ratField.mul ratField.one (f.fn h : RatQ))).trans (ratField.one_mul (f.fn h : RatQ))

private def gl2RegE0 : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg) where
  fn g := if g.c.1 = 0 then (if g.a.1 = 1 then ratField.one else ratField.neg ratField.one) else ratField.zero
  equivar m n hn g := by
    show (if (gl2Grp.mul (gl2Grp.mul m.1 n) g).c.1 = 0 then
            (if (gl2Grp.mul (gl2Grp.mul m.1 n) g).a.1 = 1 then ratField.one else ratField.neg ratField.one)
          else ratField.zero) =
      ratField.mul ratField.one (ratField.mul
        (if m.1.a.1 = 1 then ratField.one else ratField.neg ratField.one)
        (if g.c.1 = 0 then (if g.a.1 = 1 then ratField.one else ratField.neg ratField.one) else ratField.zero))
    rw [ratField.one_mul]
    have hmn_c : (gl2Grp.mul (gl2Grp.mul m.1 n) g).c.1 = (m.1.d.1 * g.c.1) % 3 := by
      show ((m.1.c.1 * n.a.1 + m.1.d.1 * n.c.1) % 3 * g.a.1 +
            (m.1.c.1 * n.b.1 + m.1.d.1 * n.d.1) % 3 * g.c.1) % 3 = (m.1.d.1 * g.c.1) % 3
      rw [m.2.2, hn.2.1, hn.2.2]
      simp [Nat.mul_mod]
    have hmd_ne : m.1.d.1 = 1 ∨ m.1.d.1 = 2 := by
      have h : ∀ a d : Fin 3, ((a.1 * d.1 + 2 * (0 * 0)) % 3) ≠ 0 → d.1 = 1 ∨ d.1 = 2 := by decide
      have hd := m.1.det_ne; rw [m.2.1, m.2.2] at hd; exact h m.1.a m.1.d hd
    have hma_ne : m.1.a.1 = 1 ∨ m.1.a.1 = 2 := by
      have h : ∀ a d : Fin 3, ((a.1 * d.1 + 2 * (0 * 0)) % 3) ≠ 0 → a.1 = 1 ∨ a.1 = 2 := by decide
      have hd := m.1.det_ne; rw [m.2.1, m.2.2] at hd; exact h m.1.a m.1.d hd
    by_cases hgc : g.c.1 = 0
    · have hc0 : (gl2Grp.mul (gl2Grp.mul m.1 n) g).c.1 = 0 := by rw [hmn_c, hgc]; simp
      have hmn_a : (gl2Grp.mul (gl2Grp.mul m.1 n) g).a.1 = (m.1.a.1 * g.a.1) % 3 := by
        show ((m.1.a.1 * n.a.1 + m.1.b.1 * n.c.1) % 3 * g.a.1 +
              (m.1.a.1 * n.b.1 + m.1.b.1 * n.d.1) % 3 * g.c.1) % 3 = (m.1.a.1 * g.a.1) % 3
        rw [m.2.1, hn.1, hgc]; simp [Nat.mul_mod]
      have hga_ne : g.a.1 = 1 ∨ g.a.1 = 2 := by
        have h : ∀ a b d : Fin 3, ((a.1 * d.1 + 2 * (b.1 * 0)) % 3) ≠ 0 → a.1 = 1 ∨ a.1 = 2 := by decide
        have hd := g.det_ne; rw [hgc] at hd; exact h g.a g.b g.d hd
      simp only [hc0, hgc, ite_true, hmn_a]
      have hnn : ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one) = ratField.one := by
        rw [field_neg_mul, field_mul_neg, ratField.one_mul, field_neg_neg]
      rcases hma_ne with hma | hma <;> rcases hga_ne with hga | hga
      · rw [hma, hga]; simp [ratField.one_mul]
      · rw [hma, hga]; simp [ratField.one_mul]
      · rw [hma, hga]; simp [field_mul_one]
      · rw [hma, hga]; simp [hnn]
    · have hcne : (gl2Grp.mul (gl2Grp.mul m.1 n) g).c.1 ≠ 0 := by
        rw [hmn_c]
        have hgc_v : g.c.1 = 1 ∨ g.c.1 = 2 := by omega
        rcases hmd_ne with hmd | hmd <;> rcases hgc_v with hgv | hgv <;> rw [hmd, hgv] <;> decide
      simp only [hcne, hgc, ite_false]
      exact (field_mul_zero ratField _).symm
  smooth := ⟨⟨fun g => g = gl2Grp.one, rfl, fun ha hb => by rw [ha, hb]; rfl,
    fun ha => by rw [ha]; rfl⟩, trivial, fun g h hh => by rw [hh, gl2Grp.mul_one]⟩

private theorem gl2_reg_ind_irreducible :
    IsIrreducible (parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg)) := by
  let Ireg := parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg)
  constructor
  · refine ⟨gl2RegE0, ?_⟩
    intro h0
    have h1 := congrArg (fun f : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg) =>
      f.fn gl2G0) h0
    exact ratField.one_ne_zero h1
  · intro W
    by_cases hall0 : ∀ f, W.mem f → f = Ireg.vec.zero
    · exact Or.inl hall0
    · right
      have hex : ∃ f : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg),
          W.mem f ∧ f ≠ Ireg.vec.zero := by
        apply Classical.byContradiction
        intro hno
        apply hall0; intro f hf
        apply Classical.byContradiction
        intro hne
        exact hno ⟨f, hf, hne⟩
      obtain ⟨f0, hf0W, hf0nz⟩ := hex
      have hex_g : ∃ g : GL2F3, (f0.fn g : RatQ) ≠ ratField.zero := by
        apply Classical.byContradiction
        intro hno
        apply hf0nz
        apply parabolicIndVec_ext; intro g
        apply Classical.byContradiction
        intro hne
        exact hno ⟨g, hne⟩
      obtain ⟨g0, hg0⟩ := hex_g
      let f1 : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg) := Ireg.act g0 f0
      have hf1W : W.mem f1 := W.act_mem g0 hf0W
      have hf1_0 : (f1.fn gl2G0 : RatQ) ≠ ratField.zero := by
        show (f0.fn (gl2Grp.mul gl2G0 g0) : RatQ) ≠ ratField.zero
        rw [show gl2Grp.mul gl2G0 g0 = g0 from gl2Grp.one_mul g0]
        exact hg0
      let vAvg : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg) :=
        Ireg.vec.add (Ireg.vec.add f1 (Ireg.act gl2U f1)) (Ireg.act gl2U2 f1)
      have hvAvgW : W.mem vAvg :=
        W.add_mem (W.add_mem hf1W (W.act_mem gl2U hf1W)) (W.act_mem gl2U2 hf1W)
      let hProj : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg) :=
        Ireg.vec.add vAvg (Ireg.act gl2Td vAvg)
      have hhProjW : W.mem hProj := W.add_mem hvAvgW (W.act_mem gl2Td hvAvgW)
      let m11 : { x : GL2F3 // gl2Borel.M.mem x } := ⟨gl2G0, ⟨rfl, rfl⟩⟩
      let m12 : { x : GL2F3 // gl2Borel.M.mem x } := ⟨gl2Td, ⟨rfl, rfl⟩⟩
      let m21 : { x : GL2F3 // gl2Borel.M.mem x } :=
        ⟨⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩, ⟨rfl, rfl⟩⟩
      let m22 : { x : GL2F3 // gl2Borel.M.mem x } :=
        ⟨⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩, ⟨rfl, rfl⟩⟩
      have h_u0 : gl2Grp.mul gl2G0 gl2U = gl2Grp.mul (gl2Grp.mul m11.1 gl2U) gl2G0 := by decide
      have h_u1 : gl2Grp.mul gl2G1 gl2U = gl2Grp.mul (gl2Grp.mul m22.1 gl2U2) gl2G2 := by decide
      have h_u2 : gl2Grp.mul gl2G2 gl2U = gl2Grp.mul (gl2Grp.mul m12.1 gl2U) gl2G3 := by decide
      have h_u3 : gl2Grp.mul gl2G3 gl2U = gl2Grp.mul (gl2Grp.mul m21.1 gl2U2) gl2G1 := by decide
      have h_u2_0 : gl2Grp.mul gl2G0 gl2U2 = gl2Grp.mul (gl2Grp.mul m11.1 gl2U2) gl2G0 := by decide
      have h_u2_1 : gl2Grp.mul gl2G1 gl2U2 = gl2Grp.mul (gl2Grp.mul m21.1 gl2U2) gl2G3 := by decide
      have h_u2_2 : gl2Grp.mul gl2G2 gl2U2 = gl2Grp.mul (gl2Grp.mul m22.1 gl2U) gl2G1 := by decide
      have h_u2_3 : gl2Grp.mul gl2G3 gl2U2 = gl2Grp.mul (gl2Grp.mul m12.1 gl2U) gl2G2 := by decide
      have h_td0 : gl2Grp.mul gl2G0 gl2Td = gl2Grp.mul (gl2Grp.mul m12.1 gl2G0) gl2G0 := by decide
      have h_td1 : gl2Grp.mul gl2G1 gl2Td = gl2Grp.mul (gl2Grp.mul m12.1 gl2G0) gl2G2 := by decide
      have h_td2 : gl2Grp.mul gl2G2 gl2Td = gl2Grp.mul (gl2Grp.mul m12.1 gl2G0) gl2G1 := by decide
      have h_td3 : gl2Grp.mul gl2G3 gl2Td = gl2Grp.mul (gl2Grp.mul m21.1 gl2G0) gl2G3 := by decide
      have hm11 : gl2ChiReg.val m11 = ratField.one := rfl
      have hm12 : gl2ChiReg.val m12 = ratField.one := rfl
      have hm21 : gl2ChiReg.val m21 = ratField.neg ratField.one := rfl
      have hm22 : gl2ChiReg.val m22 = ratField.neg ratField.one := rfl
      have hv0 : regFn vAvg gl2G0 = ratField.mul ratThree (regFn f1 gl2G0) := by
        show ratField.add (ratField.add (regFn f1 gl2G0) (regFn f1 (gl2Grp.mul gl2G0 gl2U)))
          (regFn f1 (gl2Grp.mul gl2G0 gl2U2)) = _
        rw [gl2_parabolic_reg_apply_factor f1 _ gl2G0 m11 gl2U ⟨rfl, rfl, rfl⟩ h_u0,
            gl2_parabolic_reg_apply_factor f1 _ gl2G0 m11 gl2U2 ⟨rfl, rfl, rfl⟩ h_u2_0,
            hm11, ratField.one_mul]
        unfold ratThree ratTwo
        rw [field_right_distrib, field_right_distrib, ratField.one_mul]
      have hv1 : regFn vAvg gl2G1 =
          ratField.add (ratField.add (regFn f1 gl2G1) (ratField.neg (regFn f1 gl2G2)))
            (ratField.neg (regFn f1 gl2G3)) := by
        show ratField.add (ratField.add (regFn f1 gl2G1) (regFn f1 (gl2Grp.mul gl2G1 gl2U)))
          (regFn f1 (gl2Grp.mul gl2G1 gl2U2)) = _
        rw [gl2_parabolic_reg_apply_factor f1 _ gl2G2 m22 gl2U2 ⟨rfl, rfl, rfl⟩ h_u1,
            gl2_parabolic_reg_apply_factor f1 _ gl2G3 m21 gl2U2 ⟨rfl, rfl, rfl⟩ h_u2_1,
            hm22, hm21, field_neg_mul, ratField.one_mul, field_neg_mul, ratField.one_mul]
      have hv2 : regFn vAvg gl2G2 = ratField.neg (regFn vAvg gl2G1) := by
        show ratField.add (ratField.add (regFn f1 gl2G2) (regFn f1 (gl2Grp.mul gl2G2 gl2U)))
          (regFn f1 (gl2Grp.mul gl2G2 gl2U2)) = _
        rw [gl2_parabolic_reg_apply_factor f1 _ gl2G3 m12 gl2U ⟨rfl, rfl, rfl⟩ h_u2,
            gl2_parabolic_reg_apply_factor f1 _ gl2G1 m22 gl2U ⟨rfl, rfl, rfl⟩ h_u2_2,
            hm12, hm22, ratField.one_mul, field_neg_mul, ratField.one_mul, hv1,
            field_neg_add, field_neg_add, field_neg_neg, field_neg_neg]
        have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
        have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
        ac_rfl
      have hv3 : regFn vAvg gl2G3 = ratField.neg (regFn vAvg gl2G1) := by
        show ratField.add (ratField.add (regFn f1 gl2G3) (regFn f1 (gl2Grp.mul gl2G3 gl2U)))
          (regFn f1 (gl2Grp.mul gl2G3 gl2U2)) = _
        rw [gl2_parabolic_reg_apply_factor f1 _ gl2G1 m21 gl2U2 ⟨rfl, rfl, rfl⟩ h_u3,
            gl2_parabolic_reg_apply_factor f1 _ gl2G2 m12 gl2U ⟨rfl, rfl, rfl⟩ h_u2_3,
            hm12, hm21, ratField.one_mul, field_neg_mul, ratField.one_mul, hv1,
            field_neg_add, field_neg_add, field_neg_neg, field_neg_neg]
        have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
        have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
        ac_rfl
      have hh0 : regFn hProj gl2G0 = ratField.mul ratSix (regFn f1 gl2G0) := by
        show ratField.add (regFn vAvg gl2G0) (regFn vAvg (gl2Grp.mul gl2G0 gl2Td)) = _
        rw [gl2_parabolic_reg_apply_factor vAvg _ gl2G0 m12 gl2G0 ⟨rfl, rfl, rfl⟩ h_td0,
            hm12, ratField.one_mul, hv0]
        unfold ratSix
        rw [field_right_distrib]
      have hh1 : regFn hProj gl2G1 = ratField.zero := by
        show ratField.add (regFn vAvg gl2G1) (regFn vAvg (gl2Grp.mul gl2G1 gl2Td)) = _
        rw [gl2_parabolic_reg_apply_factor vAvg _ gl2G2 m12 gl2G0 ⟨rfl, rfl, rfl⟩ h_td1,
            hm12, ratField.one_mul, hv2, field_add_right_neg]
      have hh2 : regFn hProj gl2G2 = ratField.zero := by
        show ratField.add (regFn vAvg gl2G2) (regFn vAvg (gl2Grp.mul gl2G2 gl2Td)) = _
        rw [gl2_parabolic_reg_apply_factor vAvg _ gl2G1 m12 gl2G0 ⟨rfl, rfl, rfl⟩ h_td2,
            hm12, ratField.one_mul, hv2, ratField.add_left_neg]
      have hh3 : regFn hProj gl2G3 = ratField.zero := by
        show ratField.add (regFn vAvg gl2G3) (regFn vAvg (gl2Grp.mul gl2G3 gl2Td)) = _
        rw [gl2_parabolic_reg_apply_factor vAvg _ gl2G3 m21 gl2G0 ⟨rfl, rfl, rfl⟩ h_td3,
            hm21, field_neg_mul, ratField.one_mul, field_add_right_neg]
      have hscale_ne : ratField.mul ratSix (regFn f1 gl2G0) ≠ ratField.zero :=
        field_mul_ne_zero ratField ratSix_ne_zero hf1_0
      have he0_eq : gl2RegE0 = Ireg.vec.smul (ratField.inv (ratField.mul ratSix (regFn f1 gl2G0))) hProj := by
        apply parabolicIndVec_ext; intro g
        obtain ⟨m, n, hn, hfac⟩ := gl2_borel_factor g
        change regFn gl2RegE0 g =
          ratField.mul (ratField.inv (ratField.mul ratSix (regFn f1 gl2G0))) (regFn hProj g)
        rw [gl2_parabolic_reg_apply_factor gl2RegE0 g _ m n hn hfac,
            gl2_parabolic_reg_apply_factor hProj g _ m n hn hfac]
        match p1Act g ⟨0, by decide⟩ with
        | ⟨0, _⟩ =>
          change ratField.mul (gl2ChiReg.val m) (regFn gl2RegE0 gl2G0) =
            ratField.mul (ratField.inv (ratField.mul ratSix (regFn f1 gl2G0)))
              (ratField.mul (gl2ChiReg.val m) (regFn hProj gl2G0))
          have he00 : regFn gl2RegE0 gl2G0 = ratField.one := rfl
          rw [he00, hh0, field_mul_one, ← ratField.mul_assoc,
              ratField.mul_comm (ratField.inv _) (gl2ChiReg.val m),
              ratField.mul_assoc, field_inv_mul_cancel ratField hscale_ne, field_mul_one]
        | ⟨1, _⟩ =>
          change ratField.mul (gl2ChiReg.val m) (regFn gl2RegE0 gl2G1) =
            ratField.mul (ratField.inv (ratField.mul ratSix (regFn f1 gl2G0)))
              (ratField.mul (gl2ChiReg.val m) (regFn hProj gl2G1))
          have he01 : regFn gl2RegE0 gl2G1 = ratField.zero := rfl
          rw [he01, hh1, field_mul_zero, field_mul_zero]
        | ⟨2, _⟩ =>
          change ratField.mul (gl2ChiReg.val m) (regFn gl2RegE0 gl2G2) =
            ratField.mul (ratField.inv (ratField.mul ratSix (regFn f1 gl2G0)))
              (ratField.mul (gl2ChiReg.val m) (regFn hProj gl2G2))
          have he02 : regFn gl2RegE0 gl2G2 = ratField.zero := rfl
          rw [he02, hh2, field_mul_zero, field_mul_zero]
        | ⟨3, _⟩ =>
          change ratField.mul (gl2ChiReg.val m) (regFn gl2RegE0 gl2G3) =
            ratField.mul (ratField.inv (ratField.mul ratSix (regFn f1 gl2G0)))
              (ratField.mul (gl2ChiReg.val m) (regFn hProj gl2G3))
          have he03 : regFn gl2RegE0 gl2G3 = ratField.zero := rfl
          rw [he03, hh3, field_mul_zero, field_mul_zero]
      have he0W : W.mem gl2RegE0 := by rw [he0_eq]; exact W.smul_mem _ hhProjW
      let b0 : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg) := gl2RegE0
      let b1 : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg) :=
        Ireg.act (gl2Grp.inv gl2G1) gl2RegE0
      let b2 : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg) :=
        Ireg.act (gl2Grp.inv gl2G2) gl2RegE0
      let b3 : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg) :=
        Ireg.act (gl2Grp.inv gl2G3) gl2RegE0
      have hb0W : W.mem b0 := he0W
      have hb1W : W.mem b1 := W.act_mem _ he0W
      have hb2W : W.mem b2 := W.act_mem _ he0W
      have hb3W : W.mem b3 := W.act_mem _ he0W
      intro (h : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg))
      let hlin : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg) :=
        Ireg.vec.add
          (Ireg.vec.add (Ireg.vec.smul (h.fn gl2G0) b0) (Ireg.vec.smul (h.fn gl2G1) b1))
          (Ireg.vec.add (Ireg.vec.smul (h.fn gl2G2) b2) (Ireg.vec.smul (h.fn gl2G3) b3))
      have hhlinW : W.mem hlin :=
        W.add_mem (W.add_mem (W.smul_mem _ hb0W) (W.smul_mem _ hb1W))
          (W.add_mem (W.smul_mem _ hb2W) (W.smul_mem _ hb3W))
      have h_eq_hlin : h = hlin := by
        apply parabolicIndVec_ext; intro g
        obtain ⟨m, n, hn, hfac⟩ := gl2_borel_factor g
        change regFn h g = regFn hlin g
        rw [gl2_parabolic_reg_apply_factor h g _ m n hn hfac,
            gl2_parabolic_reg_apply_factor hlin g _ m n hn hfac]
        congr 1
        have hdiag0 : (regFn b0 gl2G0 = ratField.one ∧ regFn b1 gl2G0 = ratField.zero ∧
                       regFn b2 gl2G0 = ratField.zero ∧ regFn b3 gl2G0 = ratField.zero) := ⟨rfl, rfl, rfl, rfl⟩
        have hdiag1 : (regFn b0 gl2G1 = ratField.zero ∧ regFn b1 gl2G1 = ratField.one ∧
                       regFn b2 gl2G1 = ratField.zero ∧ regFn b3 gl2G1 = ratField.zero) := ⟨rfl, rfl, rfl, rfl⟩
        have hdiag2 : (regFn b0 gl2G2 = ratField.zero ∧ regFn b1 gl2G2 = ratField.zero ∧
                       regFn b2 gl2G2 = ratField.one ∧ regFn b3 gl2G2 = ratField.zero) := ⟨rfl, rfl, rfl, rfl⟩
        have hdiag3 : (regFn b0 gl2G3 = ratField.zero ∧ regFn b1 gl2G3 = ratField.zero ∧
                       regFn b2 gl2G3 = ratField.zero ∧ regFn b3 gl2G3 = ratField.one) := ⟨rfl, rfl, rfl, rfl⟩
        match p1Act g ⟨0, by decide⟩ with
        | ⟨0, _⟩ =>
          change regFn h gl2G0 = ratField.add
            (ratField.add (ratField.mul (regFn h gl2G0) (regFn b0 gl2G0))
                          (ratField.mul (regFn h gl2G1) (regFn b1 gl2G0)))
            (ratField.add (ratField.mul (regFn h gl2G2) (regFn b2 gl2G0))
                          (ratField.mul (regFn h gl2G3) (regFn b3 gl2G0)))
          rw [hdiag0.1, hdiag0.2.1, hdiag0.2.2.1, hdiag0.2.2.2,
              field_mul_one, field_mul_zero, field_mul_zero, field_mul_zero,
              field_add_zero, ratField.zero_add, field_add_zero]
        | ⟨1, _⟩ =>
          change regFn h gl2G1 = ratField.add
            (ratField.add (ratField.mul (regFn h gl2G0) (regFn b0 gl2G1))
                          (ratField.mul (regFn h gl2G1) (regFn b1 gl2G1)))
            (ratField.add (ratField.mul (regFn h gl2G2) (regFn b2 gl2G1))
                          (ratField.mul (regFn h gl2G3) (regFn b3 gl2G1)))
          rw [hdiag1.1, hdiag1.2.1, hdiag1.2.2.1, hdiag1.2.2.2,
              field_mul_one, field_mul_zero, field_mul_zero, field_mul_zero,
              ratField.zero_add, ratField.zero_add, field_add_zero]
        | ⟨2, _⟩ =>
          change regFn h gl2G2 = ratField.add
            (ratField.add (ratField.mul (regFn h gl2G0) (regFn b0 gl2G2))
                          (ratField.mul (regFn h gl2G1) (regFn b1 gl2G2)))
            (ratField.add (ratField.mul (regFn h gl2G2) (regFn b2 gl2G2))
                          (ratField.mul (regFn h gl2G3) (regFn b3 gl2G2)))
          rw [hdiag2.1, hdiag2.2.1, hdiag2.2.2.1, hdiag2.2.2.2,
              field_mul_one, field_mul_zero, field_mul_zero, field_mul_zero,
              ratField.zero_add, field_add_zero, ratField.zero_add]
        | ⟨3, _⟩ =>
          change regFn h gl2G3 = ratField.add
            (ratField.add (ratField.mul (regFn h gl2G0) (regFn b0 gl2G3))
                          (ratField.mul (regFn h gl2G1) (regFn b1 gl2G3)))
            (ratField.add (ratField.mul (regFn h gl2G2) (regFn b2 gl2G3))
                          (ratField.mul (regFn h gl2G3) (regFn b3 gl2G3)))
          rw [hdiag3.1, hdiag3.2.1, hdiag3.2.2.1, hdiag3.2.2.2,
              field_mul_one, field_mul_zero, field_mul_zero, field_mul_zero,
              ratField.zero_add, ratField.zero_add, ratField.zero_add]
      rw [h_eq_hlin]; exact hhlinW

private theorem gl2_reg_ind_jacquet_nonzero :
    RepNonzero (jacquetModule
      (parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg))
      gl2Borel gl2TrivDelta) := by
  let Ireg := parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg)
  let toJ := frobToJ gl2Smooth gl2Borel gl2TrivDelta Ireg (CharRep gl2ChiReg)
  refine ⟨jacquetMk Ireg gl2Borel.N gl2RegE0, ?_⟩
  intro h0
  have h1 : (toJ (repHom_id Ireg)).toFun (jacquetMk Ireg gl2Borel.N gl2RegE0) = ratField.zero := by
    rw [h0]; exact repHom_map_zero (toJ (repHom_id Ireg))
  exact ratField.one_ne_zero h1

private theorem gl2_triv_composition_factor :
    IsCompositionFactor gl2TrivRep
      (parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta)) := by
  let Itriv := parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta)
  constructor
  · constructor
    · exact ⟨ratField.one, ratField.one_ne_zero⟩
    · intro W
      by_cases h0 : ∀ v, W.mem v → v = ratField.zero
      · exact Or.inl h0
      · right
        have hex : ∃ v : RatQ, W.mem v ∧ v ≠ ratField.zero := by
          apply Classical.byContradiction
          intro hno; apply h0; intro v hv
          apply Classical.byContradiction; intro hne; exact hno ⟨v, hv, hne⟩
        obtain ⟨v, hvW, hvnz⟩ := hex
        intro (x : RatQ)
        have heq : x = ratField.mul (ratField.mul x (ratField.inv v)) v := by
          rw [ratField.mul_assoc, field_inv_mul_cancel ratField hvnz, field_mul_one]
        rw [heq]; exact W.smul_mem _ hvW
  · let W₁ : SubRep Itriv :=
      { mem := fun f => ∀ g, f.fn g = f.fn gl2G0
        zero_mem := fun _ => rfl
        add_mem := fun {_ _} hf₁ hf₂ g => by
          show ratField.add _ _ = ratField.add _ _
          rw [hf₁ g, hf₂ g]
        neg_mem := fun {_} hf g => by
          show ratField.neg _ = ratField.neg _
          rw [hf g]
        smul_mem := fun c {_} hf g => by
          show ratField.mul c _ = ratField.mul c _
          rw [hf g]
        act_mem := fun a {f} hf g => by
          show f.fn (gl2Grp.mul g a) = f.fn (gl2Grp.mul gl2G0 a)
          rw [hf (gl2Grp.mul g a), hf (gl2Grp.mul gl2G0 a)] }
    let W₂ : SubRep Itriv :=
      { mem := fun f => f = Itriv.vec.zero
        zero_mem := rfl
        add_mem := fun {_ _} hf₁ hf₂ => by rw [hf₁, hf₂, Itriv.vec.zero_add]
        neg_mem := fun {_} hf => by rw [hf, kvec_neg_zero]
        smul_mem := fun c {_} hf => by rw [hf, kvec_smul_zero]
        act_mem := fun a {_} hf => by rw [hf, rep_act_zero] }
    have hW21 : ∀ f, W₂.mem f → W₁.mem f := fun f hf _ => by rw [hf]; rfl
    let q : RepHom (SubRepToRep W₁) gl2TrivRep :=
      { toFun := fun f => f.1.fn gl2G0
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl
        map_act := fun a f => f.2 (gl2Grp.mul gl2G0 a) }
    refine ⟨W₁, W₂, hW21, q, ?_, ?_⟩
    · intro (c : RatQ)
      let fc : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta) :=
        { fn := fun _ => c
          equivar := fun _ _ _ _ => by
            show c = ratField.mul ratField.one (ratField.mul ratField.one c)
            rw [ratField.one_mul, ratField.one_mul]
          smooth := ⟨⟨fun _ => True, trivial, fun _ _ => trivial, fun _ => trivial⟩,
            trivial, fun _ _ _ => rfl⟩ }
      exact ⟨⟨fc, fun _ => rfl⟩, rfl⟩
    · intro f
      constructor
      · intro hf0
        apply parabolicIndVec_ext; intro g
        rw [f.2 g]; exact hf0
      · intro hf0
        show f.1.fn gl2G0 = ratField.zero
        rw [hf0]; rfl

private theorem gl2_triv_jacquet_nonzero :
    RepNonzero (jacquetModule gl2TrivRep gl2Borel gl2TrivDelta) := by
  have hmem0 : ∀ {x : gl2TrivRep.vec.V}, JacquetMem gl2TrivRep gl2Borel.N x → (x : RatQ) = ratField.zero := by
    intro x hx
    induction hx with
    | zero => rfl
    | gen _ _ v => exact field_add_right_neg ratField v
    | add _ _ ihx ihy => show ratField.add _ _ = ratField.zero; rw [ihx, ihy, ratField.zero_add]
    | smul c _ ihx => show ratField.mul c _ = ratField.zero; rw [ihx, field_mul_zero]
  refine ⟨jacquetMk gl2TrivRep gl2Borel.N ratField.one, ?_⟩
  intro h0
  have hm := jacquetMk_eq_iff.mp h0
  have h1 := hmem0 hm
  change ratField.add ratField.one (ratField.neg ratField.zero) = ratField.zero at h1
  rw [field_neg_zero, field_add_zero] at h1
  exact ratField.one_ne_zero h1

private theorem steinbergVec_ext {u v : SteinbergVec} (h : ∀ i, u.v i = v.v i) : u = v := by
  cases u; cases v; congr; funext i; exact h i

private def stB0 : SteinbergVec :=
  ⟨fun i => match i.1 with | 0 => ratThree | _ => ratField.neg ratField.one, by
    show ratField.add (ratField.add ratThree (ratField.neg ratField.one))
      (ratField.add (ratField.neg ratField.one) (ratField.neg ratField.one)) = ratField.zero
    unfold ratThree ratTwo
    have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
    have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
    have hre : ratField.add (ratField.add (ratField.add (ratField.add ratField.one ratField.one) ratField.one)
        (ratField.neg ratField.one)) (ratField.add (ratField.neg ratField.one) (ratField.neg ratField.one)) =
      ratField.add (ratField.add (ratField.add ratField.one (ratField.neg ratField.one))
        (ratField.add ratField.one (ratField.neg ratField.one)))
        (ratField.add ratField.one (ratField.neg ratField.one)) := by ac_rfl
    rw [hre, field_add_right_neg, ratField.zero_add, ratField.zero_add]⟩

private theorem gl2_steinberg_irreducible : IsIrreducible gl2SteinbergRep := by
  constructor
  · refine ⟨stB0, ?_⟩
    intro h0
    have h1 := congrArg (fun u : SteinbergVec => u.v ⟨0, by decide⟩) h0
    exact ratThree_ne_zero h1
  · intro W
    by_cases h0 : ∀ u, W.mem u → u = gl2SteinbergRep.vec.zero
    · exact Or.inl h0
    · right
      have hex : ∃ u : SteinbergVec, W.mem u ∧ u ≠ gl2SteinbergRep.vec.zero := by
        apply Classical.byContradiction
        intro hno; apply h0; intro u hu
        apply Classical.byContradiction; intro hne; exact hno ⟨u, hu, hne⟩
      obtain ⟨u0, hu0W, hu0nz⟩ := hex
      have hex_i : ∃ i : Fin 4, u0.v i ≠ ratField.zero := by
        apply Classical.byContradiction
        intro hno; apply hu0nz; apply steinbergVec_ext; intro i
        apply Classical.byContradiction; intro hne; exact hno ⟨i, hne⟩
      obtain ⟨i0, hi0⟩ := hex_i
      let u1 : SteinbergVec := gl2SteinbergRep.act (gl2CosetRep i0) u0
      have hu1W : W.mem u1 := W.act_mem (gl2CosetRep i0) hu0W
      have hp1_gi : ∀ i : Fin 4, p1Act (gl2CosetRep i) ⟨0, by decide⟩ = i := by decide
      have hu1_0 : u1.v ⟨0, by decide⟩ ≠ ratField.zero := by
        show u0.v (p1Act (gl2CosetRep i0) ⟨0, by decide⟩) ≠ ratField.zero
        rw [hp1_gi i0]; exact hi0
      let uAvg : SteinbergVec := gl2SteinbergRep.vec.add
        (gl2SteinbergRep.vec.add u1 (gl2SteinbergRep.act gl2U u1))
        (gl2SteinbergRep.act gl2U2 u1)
      have huAvgW : W.mem uAvg :=
        W.add_mem (W.add_mem hu1W (W.act_mem gl2U hu1W)) (W.act_mem gl2U2 hu1W)
      have hp1_u : p1Act gl2U ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
                   p1Act gl2U ⟨1, by decide⟩ = ⟨2, by decide⟩ ∧
                   p1Act gl2U ⟨2, by decide⟩ = ⟨3, by decide⟩ ∧
                   p1Act gl2U ⟨3, by decide⟩ = ⟨1, by decide⟩ := by decide
      have hp1_u2 : p1Act gl2U2 ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
                    p1Act gl2U2 ⟨1, by decide⟩ = ⟨3, by decide⟩ ∧
                    p1Act gl2U2 ⟨2, by decide⟩ = ⟨1, by decide⟩ ∧
                    p1Act gl2U2 ⟨3, by decide⟩ = ⟨2, by decide⟩ := by decide
      have hsum123 : ratField.add (u1.v ⟨1, by decide⟩)
          (ratField.add (u1.v ⟨2, by decide⟩) (u1.v ⟨3, by decide⟩)) =
          ratField.neg (u1.v ⟨0, by decide⟩) := by
        have hs := u1.sum_zero
        have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
        have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
        have hs' : ratField.add (u1.v ⟨0, by decide⟩)
            (ratField.add (u1.v ⟨1, by decide⟩) (ratField.add (u1.v ⟨2, by decide⟩) (u1.v ⟨3, by decide⟩))) =
            ratField.zero := by
          rw [← hs]; ac_rfl
        have h2 := congrArg (ratField.add (ratField.neg (u1.v ⟨0, by decide⟩))) hs'
        rw [← ratField.add_assoc, ratField.add_left_neg, ratField.zero_add, field_add_zero] at h2
        exact h2
      have huAvg_eq : uAvg = gl2SteinbergRep.vec.smul (u1.v ⟨0, by decide⟩) stB0 := by
        apply steinbergVec_ext; intro i
        have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
        have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
        match i with
        | ⟨0, _⟩ =>
          show ratField.add (ratField.add (u1.v ⟨0, by decide⟩) (u1.v (p1Act gl2U ⟨0, by decide⟩)))
              (u1.v (p1Act gl2U2 ⟨0, by decide⟩)) = ratField.mul (u1.v ⟨0, by decide⟩) ratThree
          rw [hp1_u.1, hp1_u2.1]
          unfold ratThree ratTwo
          rw [ratField.left_distrib, ratField.left_distrib, field_mul_one]
        | ⟨1, _⟩ =>
          show ratField.add (ratField.add (u1.v ⟨1, by decide⟩) (u1.v (p1Act gl2U ⟨1, by decide⟩)))
              (u1.v (p1Act gl2U2 ⟨1, by decide⟩)) =
            ratField.mul (u1.v ⟨0, by decide⟩) (ratField.neg ratField.one)
          rw [hp1_u.2.1, hp1_u2.2.1, field_mul_neg, field_mul_one, ← hsum123]; ac_rfl
        | ⟨2, _⟩ =>
          show ratField.add (ratField.add (u1.v ⟨2, by decide⟩) (u1.v (p1Act gl2U ⟨2, by decide⟩)))
              (u1.v (p1Act gl2U2 ⟨2, by decide⟩)) =
            ratField.mul (u1.v ⟨0, by decide⟩) (ratField.neg ratField.one)
          rw [hp1_u.2.2.1, hp1_u2.2.2.1, field_mul_neg, field_mul_one, ← hsum123]; ac_rfl
        | ⟨3, _⟩ =>
          show ratField.add (ratField.add (u1.v ⟨3, by decide⟩) (u1.v (p1Act gl2U ⟨3, by decide⟩)))
              (u1.v (p1Act gl2U2 ⟨3, by decide⟩)) =
            ratField.mul (u1.v ⟨0, by decide⟩) (ratField.neg ratField.one)
          rw [hp1_u.2.2.2, hp1_u2.2.2.2, field_mul_neg, field_mul_one, ← hsum123]; ac_rfl
      have hb0W : W.mem stB0 := by
        let c0 : RatQ := u1.v ⟨0, by decide⟩
        have h1 : stB0 = gl2SteinbergRep.vec.smul (ratField.inv c0) uAvg := by
          rw [huAvg_eq]
          exact (kvec_inv_smul_cancel gl2SteinbergRep.vec hu1_0 stB0).symm
        rw [h1]; exact W.smul_mem _ huAvgW
      let b0 : SteinbergVec := stB0
      let b1 : SteinbergVec := gl2SteinbergRep.act (gl2Grp.inv gl2G1) stB0
      let b2 : SteinbergVec := gl2SteinbergRep.act (gl2Grp.inv gl2G2) stB0
      let b3 : SteinbergVec := gl2SteinbergRep.act (gl2Grp.inv gl2G3) stB0
      have hb1W : W.mem b1 := W.act_mem _ hb0W
      have hb2W : W.mem b2 := W.act_mem _ hb0W
      have hb3W : W.mem b3 := W.act_mem _ hb0W
      intro (w : SteinbergVec)
      let w4 : SteinbergVec := gl2SteinbergRep.vec.add
        (gl2SteinbergRep.vec.add (gl2SteinbergRep.vec.smul (w.v ⟨0, by decide⟩) b0)
                                 (gl2SteinbergRep.vec.smul (w.v ⟨1, by decide⟩) b1))
        (gl2SteinbergRep.vec.add (gl2SteinbergRep.vec.smul (w.v ⟨2, by decide⟩) b2)
                                 (gl2SteinbergRep.vec.smul (w.v ⟨3, by decide⟩) b3))
      have hw4W : W.mem w4 :=
        W.add_mem (W.add_mem (W.smul_mem _ hb0W) (W.smul_mem _ hb1W))
          (W.add_mem (W.smul_mem _ hb2W) (W.smul_mem _ hb3W))
      have hw4_eq : w4 = gl2SteinbergRep.vec.smul ratFour w := by
        have hinv1 : p1Act (gl2Grp.inv gl2G1) ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
                     p1Act (gl2Grp.inv gl2G1) ⟨1, by decide⟩ = ⟨0, by decide⟩ ∧
                     p1Act (gl2Grp.inv gl2G1) ⟨2, by decide⟩ = ⟨1, by decide⟩ ∧
                     p1Act (gl2Grp.inv gl2G1) ⟨3, by decide⟩ = ⟨3, by decide⟩ := by decide
        have hinv2 : p1Act (gl2Grp.inv gl2G2) ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
                     p1Act (gl2Grp.inv gl2G2) ⟨1, by decide⟩ = ⟨2, by decide⟩ ∧
                     p1Act (gl2Grp.inv gl2G2) ⟨2, by decide⟩ = ⟨0, by decide⟩ ∧
                     p1Act (gl2Grp.inv gl2G2) ⟨3, by decide⟩ = ⟨3, by decide⟩ := by decide
        have hinv3 : p1Act (gl2Grp.inv gl2G3) ⟨0, by decide⟩ = ⟨3, by decide⟩ ∧
                     p1Act (gl2Grp.inv gl2G3) ⟨1, by decide⟩ = ⟨1, by decide⟩ ∧
                     p1Act (gl2Grp.inv gl2G3) ⟨2, by decide⟩ = ⟨2, by decide⟩ ∧
                     p1Act (gl2Grp.inv gl2G3) ⟨3, by decide⟩ = ⟨0, by decide⟩ := by decide
        have hcomb : ∀ x y z t : RatQ,
            ratField.add (ratField.add x y) (ratField.add z t) = ratField.zero →
            ratField.add (ratField.add (ratField.mul x ratThree) (ratField.mul y (ratField.neg ratField.one)))
              (ratField.add (ratField.mul z (ratField.neg ratField.one)) (ratField.mul t (ratField.neg ratField.one))) =
            ratField.mul ratFour x := by
          intro x y z t hsum
          have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
          have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
          have hneg : ratField.add (ratField.neg y) (ratField.add (ratField.neg z) (ratField.neg t)) = x := by
            have h1 := congrArg ratField.neg hsum
            rw [field_neg_zero, field_neg_add, field_neg_add, field_neg_add] at h1
            have h2 := congrArg (ratField.add x) h1
            rw [field_add_zero] at h2
            have hre : ratField.add x (ratField.add (ratField.add (ratField.neg x) (ratField.neg y))
                (ratField.add (ratField.neg z) (ratField.neg t))) =
              ratField.add (ratField.add x (ratField.neg x))
                (ratField.add (ratField.neg y) (ratField.add (ratField.neg z) (ratField.neg t))) := by ac_rfl
            rw [hre, field_add_right_neg, ratField.zero_add] at h2
            exact h2
          rw [field_mul_neg, field_mul_neg, field_mul_neg, field_mul_one, field_mul_one, field_mul_one]
          have hre2 : ratField.add (ratField.add (ratField.mul x ratThree) (ratField.neg y))
              (ratField.add (ratField.neg z) (ratField.neg t)) =
            ratField.add (ratField.mul x ratThree)
              (ratField.add (ratField.neg y) (ratField.add (ratField.neg z) (ratField.neg t))) := by ac_rfl
          rw [hre2, hneg]
          unfold ratFour
          rw [field_right_distrib, ratField.mul_comm ratThree x, ratField.one_mul]
        apply steinbergVec_ext; intro i
        have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
        have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
        have hi_cases : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
          rcases i with ⟨iv, hiv⟩
          have : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        rcases hi_cases with rfl | rfl | rfl | rfl
        · change ratField.add
            (ratField.add (ratField.mul (w.v ⟨0, by decide⟩) (stB0.v ⟨0, by decide⟩))
                          (ratField.mul (w.v ⟨1, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G1) ⟨0, by decide⟩))))
            (ratField.add (ratField.mul (w.v ⟨2, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G2) ⟨0, by decide⟩)))
                          (ratField.mul (w.v ⟨3, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G3) ⟨0, by decide⟩)))) =
            ratField.mul ratFour (w.v ⟨0, by decide⟩)
          rw [hinv1.1, hinv2.1, hinv3.1]
          exact hcomb _ _ _ _ w.sum_zero
        · change ratField.add
            (ratField.add (ratField.mul (w.v ⟨0, by decide⟩) (stB0.v ⟨1, by decide⟩))
                          (ratField.mul (w.v ⟨1, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G1) ⟨1, by decide⟩))))
            (ratField.add (ratField.mul (w.v ⟨2, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G2) ⟨1, by decide⟩)))
                          (ratField.mul (w.v ⟨3, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G3) ⟨1, by decide⟩)))) =
            ratField.mul ratFour (w.v ⟨1, by decide⟩)
          rw [hinv1.2.1, hinv2.2.1, hinv3.2.1]
          have hs : ratField.add (ratField.add (w.v ⟨1, by decide⟩) (w.v ⟨0, by decide⟩))
              (ratField.add (w.v ⟨2, by decide⟩) (w.v ⟨3, by decide⟩)) = ratField.zero := by
            rw [← w.sum_zero]; ac_rfl
          have hc := hcomb _ _ _ _ hs
          dsimp only [stB0]
          rw [← hc]; ac_rfl
        · change ratField.add
            (ratField.add (ratField.mul (w.v ⟨0, by decide⟩) (stB0.v ⟨2, by decide⟩))
                          (ratField.mul (w.v ⟨1, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G1) ⟨2, by decide⟩))))
            (ratField.add (ratField.mul (w.v ⟨2, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G2) ⟨2, by decide⟩)))
                          (ratField.mul (w.v ⟨3, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G3) ⟨2, by decide⟩)))) =
            ratField.mul ratFour (w.v ⟨2, by decide⟩)
          rw [hinv1.2.2.1, hinv2.2.2.1, hinv3.2.2.1]
          have hs : ratField.add (ratField.add (w.v ⟨2, by decide⟩) (w.v ⟨0, by decide⟩))
              (ratField.add (w.v ⟨1, by decide⟩) (w.v ⟨3, by decide⟩)) = ratField.zero := by
            rw [← w.sum_zero]; ac_rfl
          have hc := hcomb _ _ _ _ hs
          dsimp only [stB0]
          rw [← hc]; ac_rfl
        · change ratField.add
            (ratField.add (ratField.mul (w.v ⟨0, by decide⟩) (stB0.v ⟨3, by decide⟩))
                          (ratField.mul (w.v ⟨1, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G1) ⟨3, by decide⟩))))
            (ratField.add (ratField.mul (w.v ⟨2, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G2) ⟨3, by decide⟩)))
                          (ratField.mul (w.v ⟨3, by decide⟩) (stB0.v (p1Act (gl2Grp.inv gl2G3) ⟨3, by decide⟩)))) =
            ratField.mul ratFour (w.v ⟨3, by decide⟩)
          rw [hinv1.2.2.2, hinv2.2.2.2, hinv3.2.2.2]
          have hs : ratField.add (ratField.add (w.v ⟨3, by decide⟩) (w.v ⟨0, by decide⟩))
              (ratField.add (w.v ⟨1, by decide⟩) (w.v ⟨2, by decide⟩)) = ratField.zero := by
            rw [← w.sum_zero]; ac_rfl
          have hc := hcomb _ _ _ _ hs
          dsimp only [stB0]
          rw [← hc]; ac_rfl
      have hw_eq : w = gl2SteinbergRep.vec.smul (ratField.inv ratFour) w4 := by
        rw [hw4_eq]
        exact (kvec_inv_smul_cancel gl2SteinbergRep.vec ratFour_ne_zero w).symm
      rw [hw_eq]; exact W.smul_mem _ hw4W

private theorem gl2_p1Act_mul (g h : GL2F3) (p : Fin 4) :
    p1Act (gl2Grp.mul g h) p = p1Act h (p1Act g p) := by
  let q := p1Act (gl2Grp.mul g h) p
  let u : SteinbergVec :=
    ⟨fun i => if i = q then ratThree else ratField.neg ratField.one, by
      have h3 : ratField.add (ratField.add ratThree (ratField.neg ratField.one))
          (ratField.add (ratField.neg ratField.one) (ratField.neg ratField.one)) = ratField.zero :=
        stB0.sum_zero
      have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
      have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
      match q with
      | ⟨0, _⟩ => simpa using h3
      | ⟨1, _⟩ => simp only [Fin.ext_iff]; rw [← h3]; ac_rfl
      | ⟨2, _⟩ => simp only [Fin.ext_iff]; rw [← h3]; ac_rfl
      | ⟨3, _⟩ => simp only [Fin.ext_iff]; rw [← h3]; ac_rfl⟩
  have heq : u.v (p1Act (gl2Grp.mul g h) p) = u.v (p1Act h (p1Act g p)) :=
    congrArg (fun w : SteinbergVec => w.v p) (gl2SteinbergRep.act_mul g h u)
  change (if p1Act (gl2Grp.mul g h) p = q then ratThree else ratField.neg ratField.one) =
         (if p1Act h (p1Act g p) = q then ratThree else ratField.neg ratField.one) at heq
  rw [if_pos rfl] at heq
  by_cases hres : p1Act h (p1Act g p) = q
  · exact hres.symm
  · rw [if_neg hres] at heq
    have h4 : ratFour = ratField.zero := by
      calc ratFour = ratField.add ratThree ratField.one := rfl
        _ = ratField.add (ratField.neg ratField.one) ratField.one := by rw [heq]
        _ = ratField.zero := ratField.add_left_neg _
    exact absurd h4 ratFour_ne_zero

private theorem rat_sum4_perm (v : Fin 4 → RatQ) (p : Fin 4 → Fin 4)
    (hinj : ∀ a b : Fin 4, a ≠ b → p a ≠ p b) :
    ratField.add (ratField.add (v (p ⟨0, by decide⟩)) (v (p ⟨1, by decide⟩)))
                 (ratField.add (v (p ⟨2, by decide⟩)) (v (p ⟨3, by decide⟩))) =
    ratField.add (ratField.add (v ⟨0, by decide⟩) (v ⟨1, by decide⟩))
                 (ratField.add (v ⟨2, by decide⟩) (v ⟨3, by decide⟩)) := by
  have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
  have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
  have hsum_eq : ∀ (x0 x1 x2 x3 : Fin 4),
      x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      ratField.add (ratField.add (v x0) (v x1)) (ratField.add (v x2) (v x3)) =
      ratField.add (ratField.add (v ⟨0, by decide⟩) (v ⟨1, by decide⟩))
                   (ratField.add (v ⟨2, by decide⟩) (v ⟨3, by decide⟩)) := by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    have hfin4 : ∀ x : Fin 4, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨
        x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ := fun x => by
      rcases x with ⟨xv, hxv⟩
      have : xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hfin4 x0 with rfl | rfl | rfl | rfl
    · rcases hfin4 x1 with rfl | rfl | rfl | rfl
      · exact absurd rfl h01
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · exact absurd rfl h02
        · exact absurd rfl h12
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h03
          · exact absurd rfl h13
          · exact absurd rfl h23
          · rfl
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h03
          · exact absurd rfl h13
          · ac_rfl
          · exact absurd rfl h23
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · exact absurd rfl h02
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h03
          · exact absurd rfl h23
          · exact absurd rfl h13
          · ac_rfl
        · exact absurd rfl h12
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h03
          · ac_rfl
          · exact absurd rfl h13
          · exact absurd rfl h23
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · exact absurd rfl h02
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h03
          · exact absurd rfl h23
          · ac_rfl
          · exact absurd rfl h13
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h03
          · ac_rfl
          · exact absurd rfl h23
          · exact absurd rfl h13
        · exact absurd rfl h12
    · rcases hfin4 x1 with rfl | rfl | rfl | rfl
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · exact absurd rfl h12
        · exact absurd rfl h02
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h13
          · exact absurd rfl h03
          · exact absurd rfl h23
          · ac_rfl
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h13
          · exact absurd rfl h03
          · ac_rfl
          · exact absurd rfl h23
      · exact absurd rfl h01
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h23
          · exact absurd rfl h03
          · exact absurd rfl h13
          · ac_rfl
        · exact absurd rfl h02
        · exact absurd rfl h12
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · ac_rfl
          · exact absurd rfl h03
          · exact absurd rfl h13
          · exact absurd rfl h23
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h23
          · exact absurd rfl h03
          · ac_rfl
          · exact absurd rfl h13
        · exact absurd rfl h02
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · ac_rfl
          · exact absurd rfl h03
          · exact absurd rfl h23
          · exact absurd rfl h13
        · exact absurd rfl h12
    · rcases hfin4 x1 with rfl | rfl | rfl | rfl
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · exact absurd rfl h12
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h13
          · exact absurd rfl h23
          · exact absurd rfl h03
          · ac_rfl
        · exact absurd rfl h02
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h13
          · ac_rfl
          · exact absurd rfl h03
          · exact absurd rfl h23
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h23
          · exact absurd rfl h13
          · exact absurd rfl h03
          · ac_rfl
        · exact absurd rfl h12
        · exact absurd rfl h02
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · ac_rfl
          · exact absurd rfl h13
          · exact absurd rfl h03
          · exact absurd rfl h23
      · exact absurd rfl h01
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h23
          · ac_rfl
          · exact absurd rfl h03
          · exact absurd rfl h13
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · ac_rfl
          · exact absurd rfl h23
          · exact absurd rfl h03
          · exact absurd rfl h13
        · exact absurd rfl h02
        · exact absurd rfl h12
    · rcases hfin4 x1 with rfl | rfl | rfl | rfl
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · exact absurd rfl h12
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h13
          · exact absurd rfl h23
          · ac_rfl
          · exact absurd rfl h03
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h13
          · ac_rfl
          · exact absurd rfl h23
          · exact absurd rfl h03
        · exact absurd rfl h02
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h23
          · exact absurd rfl h13
          · ac_rfl
          · exact absurd rfl h03
        · exact absurd rfl h12
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · ac_rfl
          · exact absurd rfl h13
          · exact absurd rfl h23
          · exact absurd rfl h03
        · exact absurd rfl h02
      · rcases hfin4 x2 with rfl | rfl | rfl | rfl
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · exact absurd rfl h23
          · ac_rfl
          · exact absurd rfl h13
          · exact absurd rfl h03
        · rcases hfin4 x3 with rfl | rfl | rfl | rfl
          · ac_rfl
          · exact absurd rfl h23
          · exact absurd rfl h13
          · exact absurd rfl h03
        · exact absurd rfl h12
        · exact absurd rfl h02
      · exact absurd rfl h01
  exact hsum_eq _ _ _ _
    (hinj _ _ (by decide)) (hinj _ _ (by decide)) (hinj _ _ (by decide))
    (hinj _ _ (by decide)) (hinj _ _ (by decide)) (hinj _ _ (by decide))

private theorem gl2_steinberg_composition_factor :
    IsCompositionFactor gl2SteinbergRep
      (parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta)) := by
  let Itriv := parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta)
  refine ⟨gl2_steinberg_irreducible, ?_⟩
  let W₁ : SubRep Itriv :=
    { mem := fun _ => True
      zero_mem := trivial
      add_mem := fun {_ _} _ _ => trivial
      neg_mem := fun {_} _ => trivial
      smul_mem := fun _ {_} _ => trivial
      act_mem := fun _ {_} _ => trivial }
  let W₂ : SubRep Itriv :=
    { mem := fun f => ∀ g, f.fn g = f.fn gl2G0
      zero_mem := fun _ => rfl
      add_mem := fun {_ _} hf₁ hf₂ g => by show ratField.add _ _ = ratField.add _ _; rw [hf₁ g, hf₂ g]
      neg_mem := fun {_} hf g => by show ratField.neg _ = ratField.neg _; rw [hf g]
      smul_mem := fun c {_} hf g => by show ratField.mul c _ = ratField.mul c _; rw [hf g]
      act_mem := fun a {f} hf g => by
        show f.fn (gl2Grp.mul g a) = f.fn (gl2Grp.mul gl2G0 a)
        rw [hf (gl2Grp.mul g a), hf (gl2Grp.mul gl2G0 a)] }
  have havg_sum : ∀ f : Itriv.vec.V,
      let avg := ratField.mul (ratField.inv ratFour)
        (ratField.add (ratField.add (f.fn gl2G0) (f.fn gl2G1))
                      (ratField.add (f.fn gl2G2) (f.fn gl2G3)))
      ratField.add
        (ratField.add (ratField.add (f.fn gl2G0) (ratField.neg avg))
                      (ratField.add (f.fn gl2G1) (ratField.neg avg)))
        (ratField.add (ratField.add (f.fn gl2G2) (ratField.neg avg))
                      (ratField.add (f.fn gl2G3) (ratField.neg avg))) = ratField.zero := by
    intro f avg
    have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
    have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
    let S : RatQ := ratField.add (ratField.add (f.fn gl2G0) (f.fn gl2G1))
      (ratField.add (f.fn gl2G2) (f.fn gl2G3))
    have h4avg : ratField.add (ratField.add (ratField.neg avg) (ratField.neg avg))
        (ratField.add (ratField.neg avg) (ratField.neg avg)) = ratField.neg S := by
      have h4 : ratField.add (ratField.add avg avg) (ratField.add avg avg) = S := by
        have hstep : ratField.add (ratField.add avg avg) (ratField.add avg avg) =
            ratField.mul ratFour avg := by
          unfold ratFour ratThree ratTwo
          rw [field_right_distrib, field_right_distrib, field_right_distrib, ratField.one_mul]
          ac_rfl
        rw [hstep]
        show ratField.mul ratFour (ratField.mul (ratField.inv ratFour) S) = S
        rw [← ratField.mul_assoc, ratField.mul_inv_cancel ratFour ratFour_ne_zero, ratField.one_mul]
      rw [← h4, field_neg_add, field_neg_add]
    have hre : ratField.add
        (ratField.add (ratField.add (f.fn gl2G0) (ratField.neg avg))
                      (ratField.add (f.fn gl2G1) (ratField.neg avg)))
        (ratField.add (ratField.add (f.fn gl2G2) (ratField.neg avg))
                      (ratField.add (f.fn gl2G3) (ratField.neg avg))) =
      ratField.add S (ratField.add (ratField.add (ratField.neg avg) (ratField.neg avg))
        (ratField.add (ratField.neg avg) (ratField.neg avg))) := by
      dsimp only [S]; ac_rfl
    rw [hre, h4avg, field_add_right_neg]
  have hf_coset : ∀ (f : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta))
      (g : GL2F3),
      (f.fn g : RatQ) = (f.fn (gl2CosetRep (p1Act g ⟨0, by decide⟩)) : RatQ) := by
    intro f g
    obtain ⟨m, n, hn, hfac⟩ := gl2_borel_factor g
    exact gl2_parabolic_triv_apply_factor f g _ m n hn hfac
  have hsum_inv : ∀ (f : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta))
      (g : GL2F3),
      ratField.add (ratField.add (f.fn (gl2Grp.mul gl2G0 g)) (f.fn (gl2Grp.mul gl2G1 g)))
                   (ratField.add (f.fn (gl2Grp.mul gl2G2 g)) (f.fn (gl2Grp.mul gl2G3 g))) =
      ratField.add (ratField.add (f.fn gl2G0) (f.fn gl2G1))
                   (ratField.add (f.fn gl2G2) (f.fn gl2G3)) := by
    intro f g
    have hp_gi : ∀ i : Fin 4, p1Act (gl2Grp.mul (gl2CosetRep i) g) ⟨0, by decide⟩ = p1Act g i := by
      intro i
      rw [gl2_p1Act_mul]
      have h0 : p1Act (gl2CosetRep i) ⟨0, by decide⟩ = i := by revert i; decide
      rw [h0]
    have hc0 : gl2CosetRep ⟨0, by decide⟩ = gl2G0 := rfl
    have hc1 : gl2CosetRep ⟨1, by decide⟩ = gl2G1 := rfl
    have hc2 : gl2CosetRep ⟨2, by decide⟩ = gl2G2 := rfl
    have hc3 : gl2CosetRep ⟨3, by decide⟩ = gl2G3 := rfl
    have hp0 : p1Act (gl2Grp.mul gl2G0 g) ⟨0, by decide⟩ = p1Act g ⟨0, by decide⟩ := by
      have h := hp_gi ⟨0, by decide⟩; rw [hc0] at h; exact h
    have hp1 : p1Act (gl2Grp.mul gl2G1 g) ⟨0, by decide⟩ = p1Act g ⟨1, by decide⟩ := by
      have h := hp_gi ⟨1, by decide⟩; rw [hc1] at h; exact h
    have hp2 : p1Act (gl2Grp.mul gl2G2 g) ⟨0, by decide⟩ = p1Act g ⟨2, by decide⟩ := by
      have h := hp_gi ⟨2, by decide⟩; rw [hc2] at h; exact h
    have hp3 : p1Act (gl2Grp.mul gl2G3 g) ⟨0, by decide⟩ = p1Act g ⟨3, by decide⟩ := by
      have h := hp_gi ⟨3, by decide⟩; rw [hc3] at h; exact h
    rw [hf_coset f (gl2Grp.mul gl2G0 g), hf_coset f (gl2Grp.mul gl2G1 g),
        hf_coset f (gl2Grp.mul gl2G2 g), hf_coset f (gl2Grp.mul gl2G3 g),
        hp0, hp1, hp2, hp3]
    have hinj : ∀ p q : Fin 4, p ≠ q → p1Act g p ≠ p1Act g q := by
      intro p q hpq heq
      have h1 : p1Act (gl2Grp.mul g (gl2Grp.inv g)) p = p1Act (gl2Grp.mul g (gl2Grp.inv g)) q := by
        rw [gl2_p1Act_mul, gl2_p1Act_mul, heq]
      have h1' : ∀ r : Fin 4, p1Act gl2Grp.one r = r := by decide
      rw [gl2Grp.mul_inv_cancel, h1', h1'] at h1
      exact hpq h1
    exact rat_sum4_perm (fun i => f.fn (gl2CosetRep i)) (p1Act g) hinj
  let q : RepHom (SubRepToRep W₁) gl2SteinbergRep :=
    { toFun := fun f =>
        ⟨fun i => ratField.add (f.1.fn (gl2CosetRep i))
          (ratField.neg (ratField.mul (ratField.inv ratFour)
            (ratField.add (ratField.add (f.1.fn gl2G0) (f.1.fn gl2G1))
                          (ratField.add (f.1.fn gl2G2) (f.1.fn gl2G3))))),
         havg_sum f.1⟩
      map_add := fun f₁ f₂ => by
        apply steinbergVec_ext; intro i
        have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
        have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
        let a_i : RatQ := f₁.1.fn (gl2CosetRep i)
        let b_i : RatQ := f₂.1.fn (gl2CosetRep i)
        let a0 : RatQ := f₁.1.fn gl2G0; let a1 : RatQ := f₁.1.fn gl2G1
        let a2 : RatQ := f₁.1.fn gl2G2; let a3 : RatQ := f₁.1.fn gl2G3
        let b0 : RatQ := f₂.1.fn gl2G0; let b1 : RatQ := f₂.1.fn gl2G1
        let b2 : RatQ := f₂.1.fn gl2G2; let b3 : RatQ := f₂.1.fn gl2G3
        show ratField.add (ratField.add a_i b_i)
          (ratField.neg (ratField.mul (ratField.inv ratFour)
            (ratField.add (ratField.add (ratField.add a0 b0) (ratField.add a1 b1))
                          (ratField.add (ratField.add a2 b2) (ratField.add a3 b3))))) =
          ratField.add
            (ratField.add a_i (ratField.neg (ratField.mul (ratField.inv ratFour)
              (ratField.add (ratField.add a0 a1) (ratField.add a2 a3)))))
            (ratField.add b_i (ratField.neg (ratField.mul (ratField.inv ratFour)
              (ratField.add (ratField.add b0 b1) (ratField.add b2 b3)))))
        have hre : ratField.add (ratField.add (ratField.add a0 b0) (ratField.add a1 b1))
                                (ratField.add (ratField.add a2 b2) (ratField.add a3 b3)) =
          ratField.add (ratField.add (ratField.add a0 a1) (ratField.add a2 a3))
                       (ratField.add (ratField.add b0 b1) (ratField.add b2 b3)) := by ac_rfl
        rw [hre, ratField.left_distrib, field_neg_add]; ac_rfl
      map_smul := fun c f => by
        apply steinbergVec_ext; intro i
        let a_i : RatQ := f.1.fn (gl2CosetRep i)
        let a0 : RatQ := f.1.fn gl2G0; let a1 : RatQ := f.1.fn gl2G1
        let a2 : RatQ := f.1.fn gl2G2; let a3 : RatQ := f.1.fn gl2G3
        show ratField.add (ratField.mul c a_i)
          (ratField.neg (ratField.mul (ratField.inv ratFour)
            (ratField.add (ratField.add (ratField.mul c a0) (ratField.mul c a1))
                          (ratField.add (ratField.mul c a2) (ratField.mul c a3))))) =
          ratField.mul c (ratField.add a_i
            (ratField.neg (ratField.mul (ratField.inv ratFour)
              (ratField.add (ratField.add a0 a1) (ratField.add a2 a3)))))
        rw [← ratField.left_distrib, ← ratField.left_distrib, ← ratField.left_distrib,
            ← ratField.mul_assoc, ratField.mul_comm (ratField.inv ratFour) c, ratField.mul_assoc,
            ← field_mul_neg, ← ratField.left_distrib]
      map_act := fun g f => by
        apply steinbergVec_ext; intro i
        show ratField.add (f.1.fn (gl2Grp.mul (gl2CosetRep i) g))
          (ratField.neg (ratField.mul (ratField.inv ratFour)
            (ratField.add (ratField.add (f.1.fn (gl2Grp.mul gl2G0 g)) (f.1.fn (gl2Grp.mul gl2G1 g)))
                          (ratField.add (f.1.fn (gl2Grp.mul gl2G2 g)) (f.1.fn (gl2Grp.mul gl2G3 g)))))) =
          ratField.add (f.1.fn (gl2CosetRep (p1Act g i)))
            (ratField.neg (ratField.mul (ratField.inv ratFour)
              (ratField.add (ratField.add (f.1.fn gl2G0) (f.1.fn gl2G1))
                            (ratField.add (f.1.fn gl2G2) (f.1.fn gl2G3)))))
        rw [hsum_inv f.1 g, hf_coset f.1 (gl2Grp.mul (gl2CosetRep i) g), gl2_p1Act_mul]
        have h0 : p1Act (gl2CosetRep i) ⟨0, by decide⟩ = i := by revert i; decide
        rw [h0] }
  refine ⟨W₁, W₂, fun _ _ => trivial, q, ?_, ?_⟩
  · intro (w : SteinbergVec)
    have hp1_borel : ∀ (m : { x : GL2F3 // gl2Borel.M.mem x }) (n : GL2F3),
        gl2Borel.N.mem n → p1Act (gl2Grp.mul m.1 n) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
      intro m n hn
      have h : ∀ ma md nb : Fin 3,
          if hm : ((ma.1 * md.1 + 2 * (0 * 0)) % 3) ≠ 0 then
            let m' : GL2F3 := ⟨ma, ⟨0, by decide⟩, ⟨0, by decide⟩, md, hm⟩
            let n' : GL2F3 := ⟨⟨1, by decide⟩, nb, ⟨0, by decide⟩, ⟨1, by decide⟩, by
              show (1 * 1 + 2 * (nb.1 * 0)) % 3 ≠ 0; simp⟩
            p1Act (gl2Grp.mul m' n') ⟨0, by decide⟩ = ⟨0, by decide⟩
          else True := by decide
      have hm_det : ((m.1.a.1 * m.1.d.1 + 2 * (0 * 0)) % 3) ≠ 0 := by
        have := m.1.det_ne; rw [m.2.1, m.2.2] at this; exact this
      have hm_eq : m.1 = ⟨m.1.a, ⟨0, by decide⟩, ⟨0, by decide⟩, m.1.d, hm_det⟩ :=
        gl2_ext rfl (Fin.ext m.2.1) (Fin.ext m.2.2) rfl
      have hn_eq : n = ⟨⟨1, by decide⟩, n.b, ⟨0, by decide⟩, ⟨1, by decide⟩, by
          show (1 * 1 + 2 * (n.b.1 * 0)) % 3 ≠ 0; simp⟩ :=
        gl2_ext (Fin.ext hn.1) rfl (Fin.ext hn.2.1) (Fin.ext hn.2.2)
      rw [hm_eq, hn_eq]
      have hres := h m.1.a m.1.d n.b
      rw [dif_pos hm_det] at hres
      exact hres
    let fw : ParabolicIndVec gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta) :=
      { fn := fun g => w.v (p1Act g ⟨0, by decide⟩)
        equivar := fun m n hn g => by
          show w.v (p1Act (gl2Grp.mul (gl2Grp.mul m.1 n) g) ⟨0, by decide⟩) =
            ratField.mul ratField.one (ratField.mul ratField.one (w.v (p1Act g ⟨0, by decide⟩)))
          rw [ratField.one_mul, ratField.one_mul, gl2_p1Act_mul, hp1_borel m n hn]
        smooth := ⟨⟨fun g => g = gl2Grp.one, rfl, fun ha hb => by rw [ha, hb]; rfl,
          fun ha => by rw [ha]; rfl⟩, trivial, fun g h hh => by rw [hh, gl2Grp.mul_one]⟩ }
    refine ⟨⟨fw, trivial⟩, ?_⟩
    apply steinbergVec_ext; intro i
    have h0 : p1Act (gl2CosetRep i) ⟨0, by decide⟩ = i := by revert i; decide
    have hsumw : ratField.add (ratField.add (fw.fn gl2G0) (fw.fn gl2G1))
        (ratField.add (fw.fn gl2G2) (fw.fn gl2G3)) = ratField.zero := w.sum_zero
    show ratField.add (w.v (p1Act (gl2CosetRep i) ⟨0, by decide⟩))
      (ratField.neg (ratField.mul (ratField.inv ratFour) _)) = w.v i
    rw [h0, hsumw, field_mul_zero, field_neg_zero, field_add_zero]
  · intro f
    constructor
    · intro hq0 g
      have havg : ∀ i : Fin 4, (f.1.fn (gl2CosetRep i) : RatQ) =
          ratField.mul (ratField.inv ratFour)
            (ratField.add (ratField.add (f.1.fn gl2G0) (f.1.fn gl2G1))
                          (ratField.add (f.1.fn gl2G2) (f.1.fn gl2G3))) := fun i =>
        field_sub_eq_zero ratField (congrArg (fun u : SteinbergVec => u.v i) hq0)
      show (f.1.fn g : RatQ) = (f.1.fn gl2G0 : RatQ)
      rw [hf_coset f.1 g, havg (p1Act g ⟨0, by decide⟩), ← havg ⟨0, by decide⟩]
      rfl
    · intro hconst
      apply steinbergVec_ext; intro i
      show ratField.add (f.1.fn (gl2CosetRep i))
        (ratField.neg (ratField.mul (ratField.inv ratFour)
          (ratField.add (ratField.add (f.1.fn gl2G0) (f.1.fn gl2G1))
                        (ratField.add (f.1.fn gl2G2) (f.1.fn gl2G3))))) = ratField.zero
      rw [hconst (gl2CosetRep i), hconst gl2G1, hconst gl2G2, hconst gl2G3]
      let c0 : RatQ := f.1.fn gl2G0
      change ratField.add c0 (ratField.neg (ratField.mul (ratField.inv ratFour)
        (ratField.add (ratField.add c0 c0) (ratField.add c0 c0)))) = ratField.zero
      have h4c : ratField.add (ratField.add c0 c0) (ratField.add c0 c0) = ratField.mul ratFour c0 := by
        have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
        have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
        unfold ratFour ratThree ratTwo
        rw [field_right_distrib, field_right_distrib, field_right_distrib, ratField.one_mul]; ac_rfl
      rw [h4c, ← ratField.mul_assoc, field_inv_mul_cancel ratField ratFour_ne_zero,
          ratField.one_mul, field_add_right_neg]

private theorem gl2_steinberg_jacquet_nonzero :
    RepNonzero (jacquetModule gl2SteinbergRep gl2Borel gl2TrivDelta) := by
  have hp1_N : ∀ n : GL2F3, gl2Borel.N.mem n → p1Act n ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
    intro n hn
    have h : ∀ nb : Fin 3,
        p1Act ⟨⟨1, by decide⟩, nb, ⟨0, by decide⟩, ⟨1, by decide⟩, by
          show (1 * 1 + 2 * (nb.1 * 0)) % 3 ≠ 0; simp⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have hn_eq : n = ⟨⟨1, by decide⟩, n.b, ⟨0, by decide⟩, ⟨1, by decide⟩, by
        show (1 * 1 + 2 * (n.b.1 * 0)) % 3 ≠ 0; simp⟩ :=
      gl2_ext (Fin.ext hn.1) rfl (Fin.ext hn.2.1) (Fin.ext hn.2.2)
    rw [hn_eq]; exact h n.b
  have hmem0 : ∀ {u : gl2SteinbergRep.vec.V},
      JacquetMem gl2SteinbergRep gl2Borel.N u → u.v ⟨0, by decide⟩ = ratField.zero := by
    intro u hu
    induction hu with
    | zero => rfl
    | gen n hn v =>
      show ratField.add (v.v (p1Act n ⟨0, by decide⟩)) (ratField.neg (v.v ⟨0, by decide⟩)) = ratField.zero
      rw [hp1_N n hn, field_add_right_neg]
    | add _ _ ihx ihy =>
      show ratField.add _ _ = ratField.zero
      rw [ihx, ihy, ratField.zero_add]
    | smul c _ ihx =>
      show ratField.mul c _ = ratField.zero
      rw [ihx, field_mul_zero]
  refine ⟨jacquetMk gl2SteinbergRep gl2Borel.N stB0, ?_⟩
  intro h0
  have h1 := hmem0 (jacquetMk_eq_iff.mp h0)
  change ratField.add ratThree (ratField.neg ratField.zero) = ratField.zero at h1
  rw [field_neg_zero, field_add_zero] at h1
  exact ratThree_ne_zero h1

private theorem cuspVec_ext {u v : CuspVec} (h : ∀ i, u.x i = v.x i) : u = v := by
  cases u; cases v; congr; funext i; exact h i

private def cuspC0 : CuspVec :=
  ⟨fun i => match i.1 with | 0 => ratTwo | _ => ratField.neg ratField.one, by
    show ratField.add (ratField.add ratTwo (ratField.neg ratField.one))
      (ratField.neg ratField.one) = ratField.zero
    unfold ratTwo
    have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
    have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
    have hre : ratField.add (ratField.add (ratField.add ratField.one ratField.one)
        (ratField.neg ratField.one)) (ratField.neg ratField.one) =
      ratField.add (ratField.add ratField.one (ratField.neg ratField.one))
        (ratField.add ratField.one (ratField.neg ratField.one)) := by ac_rfl
    rw [hre, field_add_right_neg, ratField.zero_add]⟩

private theorem gl2_cuspidal_irreducible : IsIrreducible gl2CuspidalRep := by
  have hu_perm : gl2ToS3 (gl2Grp.inv gl2U) ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
                 gl2ToS3 (gl2Grp.inv gl2U) ⟨1, by decide⟩ = ⟨0, by decide⟩ ∧
                 gl2ToS3 (gl2Grp.inv gl2U) ⟨2, by decide⟩ = ⟨1, by decide⟩ := by decide
  have hu2_perm : gl2ToS3 (gl2Grp.inv gl2U2) ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
                  gl2ToS3 (gl2Grp.inv gl2U2) ⟨1, by decide⟩ = ⟨2, by decide⟩ ∧
                  gl2ToS3 (gl2Grp.inv gl2U2) ⟨2, by decide⟩ = ⟨0, by decide⟩ := by decide
  have htd_perm : gl2ToS3 (gl2Grp.inv gl2Td) ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
                  gl2ToS3 (gl2Grp.inv gl2Td) ⟨1, by decide⟩ = ⟨2, by decide⟩ ∧
                  gl2ToS3 (gl2Grp.inv gl2Td) ⟨2, by decide⟩ = ⟨1, by decide⟩ := by decide
  constructor
  · refine ⟨cuspC0, ?_⟩
    intro h0
    have h1 := congrArg (fun v : CuspVec => v.x ⟨0, by decide⟩) h0
    exact ratTwo_ne_zero h1
  · intro W
    by_cases h0 : ∀ v, W.mem v → v = gl2CuspidalRep.vec.zero
    · exact Or.inl h0
    · right
      have hex : ∃ v : CuspVec, W.mem v ∧ v ≠ gl2CuspidalRep.vec.zero := by
        apply Classical.byContradiction
        intro hno; apply h0; intro v hv
        apply Classical.byContradiction; intro hne; exact hno ⟨v, hv, hne⟩
      obtain ⟨v0, hv0W, hv0nz⟩ := hex
      have hex_v1 : ∃ v1 : CuspVec, W.mem v1 ∧ v1.x ⟨0, by decide⟩ ≠ ratField.zero := by
        by_cases h0' : v0.x ⟨0, by decide⟩ ≠ ratField.zero
        · exact ⟨v0, hv0W, h0'⟩
        · by_cases h1' : v0.x ⟨1, by decide⟩ ≠ ratField.zero
          · refine ⟨gl2CuspidalRep.act gl2U2 v0, W.act_mem gl2U2 hv0W, ?_⟩
            show v0.x (gl2ToS3 (gl2Grp.inv gl2U2) ⟨0, by decide⟩) ≠ ratField.zero
            rw [hu2_perm.1]; exact h1'
          · have h2' : v0.x ⟨2, by decide⟩ ≠ ratField.zero := by
              intro h2z
              apply hv0nz; apply cuspVec_ext; intro i
              match i with
              | ⟨0, _⟩ => apply Classical.byContradiction; exact h0'
              | ⟨1, _⟩ => apply Classical.byContradiction; exact h1'
              | ⟨2, _⟩ => exact h2z
            refine ⟨gl2CuspidalRep.act gl2U v0, W.act_mem gl2U hv0W, ?_⟩
            show v0.x (gl2ToS3 (gl2Grp.inv gl2U) ⟨0, by decide⟩) ≠ ratField.zero
            rw [hu_perm.1]; exact h2'
      obtain ⟨v1, hv1W, hv1_0⟩ := hex_v1
      let v2 : CuspVec := gl2CuspidalRep.vec.add v1 (gl2CuspidalRep.act gl2Td v1)
      have hv2W : W.mem v2 := W.add_mem hv1W (W.act_mem gl2Td hv1W)
      have hsum12 : ratField.add (v1.x ⟨1, by decide⟩) (v1.x ⟨2, by decide⟩) =
          ratField.neg (v1.x ⟨0, by decide⟩) := by
        have hs := v1.sum_zero
        have h2 := congrArg (ratField.add (ratField.neg (v1.x ⟨0, by decide⟩))) hs
        rw [← ratField.add_assoc, ← ratField.add_assoc, ratField.add_left_neg,
            ratField.zero_add, field_add_zero] at h2
        exact h2
      have hv2_eq : v2 = gl2CuspidalRep.vec.smul (v1.x ⟨0, by decide⟩) cuspC0 := by
        apply cuspVec_ext; intro i
        match i with
        | ⟨0, _⟩ =>
          show ratField.add (v1.x ⟨0, by decide⟩) (v1.x (gl2ToS3 (gl2Grp.inv gl2Td) ⟨0, by decide⟩)) =
            ratField.mul (v1.x ⟨0, by decide⟩) ratTwo
          rw [htd_perm.1]
          unfold ratTwo
          rw [ratField.left_distrib, field_mul_one]
        | ⟨1, _⟩ =>
          show ratField.add (v1.x ⟨1, by decide⟩) (v1.x (gl2ToS3 (gl2Grp.inv gl2Td) ⟨1, by decide⟩)) =
            ratField.mul (v1.x ⟨0, by decide⟩) (ratField.neg ratField.one)
          rw [htd_perm.2.1, hsum12, field_mul_neg, field_mul_one]
        | ⟨2, _⟩ =>
          show ratField.add (v1.x ⟨2, by decide⟩) (v1.x (gl2ToS3 (gl2Grp.inv gl2Td) ⟨2, by decide⟩)) =
            ratField.mul (v1.x ⟨0, by decide⟩) (ratField.neg ratField.one)
          rw [htd_perm.2.2, ratField.add_comm, hsum12, field_mul_neg, field_mul_one]
      have hc0W : W.mem cuspC0 := by
        let d0 : RatQ := v1.x ⟨0, by decide⟩
        have h1 : cuspC0 = gl2CuspidalRep.vec.smul (ratField.inv d0) v2 := by
          rw [hv2_eq]
          exact (kvec_inv_smul_cancel gl2CuspidalRep.vec hv1_0 cuspC0).symm
        rw [h1]; exact W.smul_mem _ hv2W
      let c0 : CuspVec := cuspC0
      let c1 : CuspVec := gl2CuspidalRep.act gl2U cuspC0
      let c2 : CuspVec := gl2CuspidalRep.act gl2U2 cuspC0
      have hc1W : W.mem c1 := W.act_mem gl2U hc0W
      have hc2W : W.mem c2 := W.act_mem gl2U2 hc0W
      intro (w : CuspVec)
      let w3 : CuspVec := gl2CuspidalRep.vec.add
        (gl2CuspidalRep.vec.add (gl2CuspidalRep.vec.smul (w.x ⟨0, by decide⟩) c0)
                                (gl2CuspidalRep.vec.smul (w.x ⟨1, by decide⟩) c1))
        (gl2CuspidalRep.vec.smul (w.x ⟨2, by decide⟩) c2)
      have hw3W : W.mem w3 :=
        W.add_mem (W.add_mem (W.smul_mem _ hc0W) (W.smul_mem _ hc1W)) (W.smul_mem _ hc2W)
      have hcomb : ∀ a b c : RatQ,
          ratField.add (ratField.add a b) c = ratField.zero →
          ratField.add (ratField.add (ratField.mul a ratTwo) (ratField.mul b (ratField.neg ratField.one)))
            (ratField.mul c (ratField.neg ratField.one)) = ratField.mul ratThree a := by
        intro a b c hsum
        have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
        have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
        have hneg : ratField.add (ratField.neg b) (ratField.neg c) = a := by
          have h1 := congrArg ratField.neg hsum
          rw [field_neg_zero, field_neg_add, field_neg_add] at h1
          have h2 := congrArg (ratField.add a) h1
          rw [field_add_zero] at h2
          have hre : ratField.add a (ratField.add (ratField.add (ratField.neg a) (ratField.neg b))
              (ratField.neg c)) =
            ratField.add (ratField.add a (ratField.neg a)) (ratField.add (ratField.neg b) (ratField.neg c)) := by ac_rfl
          rw [hre, field_add_right_neg, ratField.zero_add] at h2
          exact h2
        rw [field_mul_neg, field_mul_neg, field_mul_one, field_mul_one, ratField.add_assoc, hneg]
        unfold ratThree
        rw [field_right_distrib, ratField.mul_comm ratTwo a, ratField.one_mul]
      have hw3_eq : w3 = gl2CuspidalRep.vec.smul ratThree w := by
        apply cuspVec_ext; intro i
        have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
        have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
        have hi_cases : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
          rcases i with ⟨iv, hiv⟩
          have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hi_cases with rfl | rfl | rfl
        · change ratField.add
            (ratField.add (ratField.mul (w.x ⟨0, by decide⟩) (cuspC0.x ⟨0, by decide⟩))
                          (ratField.mul (w.x ⟨1, by decide⟩) (cuspC0.x (gl2ToS3 (gl2Grp.inv gl2U) ⟨0, by decide⟩))))
            (ratField.mul (w.x ⟨2, by decide⟩) (cuspC0.x (gl2ToS3 (gl2Grp.inv gl2U2) ⟨0, by decide⟩))) =
            ratField.mul ratThree (w.x ⟨0, by decide⟩)
          rw [hu_perm.1, hu2_perm.1]
          exact hcomb _ _ _ w.sum_zero
        · change ratField.add
            (ratField.add (ratField.mul (w.x ⟨0, by decide⟩) (cuspC0.x ⟨1, by decide⟩))
                          (ratField.mul (w.x ⟨1, by decide⟩) (cuspC0.x (gl2ToS3 (gl2Grp.inv gl2U) ⟨1, by decide⟩))))
            (ratField.mul (w.x ⟨2, by decide⟩) (cuspC0.x (gl2ToS3 (gl2Grp.inv gl2U2) ⟨1, by decide⟩))) =
            ratField.mul ratThree (w.x ⟨1, by decide⟩)
          rw [hu_perm.2.1, hu2_perm.2.1]
          have hs : ratField.add (ratField.add (w.x ⟨1, by decide⟩) (w.x ⟨0, by decide⟩))
              (w.x ⟨2, by decide⟩) = ratField.zero := by rw [← w.sum_zero]; ac_rfl
          have hc := hcomb _ _ _ hs
          dsimp only [cuspC0]
          rw [← hc]; ac_rfl
        · change ratField.add
            (ratField.add (ratField.mul (w.x ⟨0, by decide⟩) (cuspC0.x ⟨2, by decide⟩))
                          (ratField.mul (w.x ⟨1, by decide⟩) (cuspC0.x (gl2ToS3 (gl2Grp.inv gl2U) ⟨2, by decide⟩))))
            (ratField.mul (w.x ⟨2, by decide⟩) (cuspC0.x (gl2ToS3 (gl2Grp.inv gl2U2) ⟨2, by decide⟩))) =
            ratField.mul ratThree (w.x ⟨2, by decide⟩)
          rw [hu_perm.2.2, hu2_perm.2.2]
          have hs : ratField.add (ratField.add (w.x ⟨2, by decide⟩) (w.x ⟨0, by decide⟩))
              (w.x ⟨1, by decide⟩) = ratField.zero := by rw [← w.sum_zero]; ac_rfl
          have hc := hcomb _ _ _ hs
          dsimp only [cuspC0]
          rw [← hc]; ac_rfl
      have hw_eq : w = gl2CuspidalRep.vec.smul (ratField.inv ratThree) w3 := by
        rw [hw3_eq]
        exact (kvec_inv_smul_cancel gl2CuspidalRep.vec ratThree_ne_zero w).symm
      rw [hw_eq]; exact W.smul_mem _ hw3W

private theorem gl2_cuspidal_jacquet_vanishes :
    ¬ RepNonzero (jacquetModule gl2CuspidalRep gl2Borel gl2TrivDelta) := by
  have hu_perm : gl2ToS3 (gl2Grp.inv gl2U) ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
                 gl2ToS3 (gl2Grp.inv gl2U) ⟨1, by decide⟩ = ⟨0, by decide⟩ ∧
                 gl2ToS3 (gl2Grp.inv gl2U) ⟨2, by decide⟩ = ⟨1, by decide⟩ := by decide
  have hu2_perm : gl2ToS3 (gl2Grp.inv gl2U2) ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
                  gl2ToS3 (gl2Grp.inv gl2U2) ⟨1, by decide⟩ = ⟨2, by decide⟩ ∧
                  gl2ToS3 (gl2Grp.inv gl2U2) ⟨2, by decide⟩ = ⟨0, by decide⟩ := by decide
  intro ⟨q, hq⟩
  induction q using Quot.ind with | _ v =>
  apply hq
  apply Quot.sound
  show JacquetMem gl2CuspidalRep gl2Borel.N (gl2CuspidalRep.vec.add v (gl2CuspidalRep.vec.neg gl2CuspidalRep.vec.zero))
  rw [kvec_neg_zero, kvec_add_zero]
  have hgen1 : JacquetMem gl2CuspidalRep gl2Borel.N
      (gl2CuspidalRep.vec.add (gl2CuspidalRep.act gl2U v) (gl2CuspidalRep.vec.neg v)) :=
    JacquetMem.gen gl2U (show gl2Borel.N.mem gl2U from ⟨rfl, rfl, rfl⟩) v
  have hgen2 : JacquetMem gl2CuspidalRep gl2Borel.N
      (gl2CuspidalRep.vec.add (gl2CuspidalRep.act gl2U2 v) (gl2CuspidalRep.vec.neg v)) :=
    JacquetMem.gen gl2U2 (show gl2Borel.N.mem gl2U2 from ⟨rfl, rfl, rfl⟩) v
  have hsum : JacquetMem gl2CuspidalRep gl2Borel.N
      (gl2CuspidalRep.vec.neg (gl2CuspidalRep.vec.add
        (gl2CuspidalRep.vec.add (gl2CuspidalRep.act gl2U v) (gl2CuspidalRep.vec.neg v))
        (gl2CuspidalRep.vec.add (gl2CuspidalRep.act gl2U2 v) (gl2CuspidalRep.vec.neg v)))) :=
    jacquetMem_neg (JacquetMem.add hgen1 hgen2)
  let v' : CuspVec := v
  let vu : CuspVec := gl2CuspidalRep.act gl2U v'
  let vu2 : CuspVec := gl2CuspidalRep.act gl2U2 v'
  have h3v : gl2CuspidalRep.vec.neg (gl2CuspidalRep.vec.add
      (gl2CuspidalRep.vec.add (gl2CuspidalRep.act gl2U v) (gl2CuspidalRep.vec.neg v))
      (gl2CuspidalRep.vec.add (gl2CuspidalRep.act gl2U2 v) (gl2CuspidalRep.vec.neg v))) =
      gl2CuspidalRep.vec.smul ratThree v := by
    have h0sum : gl2CuspidalRep.vec.add (gl2CuspidalRep.vec.add v' vu) vu2 = gl2CuspidalRep.vec.zero := by
      apply cuspVec_ext; intro i
      have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
      have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
      match i with
      | ⟨0, _⟩ =>
        show ratField.add (ratField.add (v'.x ⟨0, by decide⟩) (v'.x (gl2ToS3 (gl2Grp.inv gl2U) ⟨0, by decide⟩)))
          (v'.x (gl2ToS3 (gl2Grp.inv gl2U2) ⟨0, by decide⟩)) = ratField.zero
        rw [hu_perm.1, hu2_perm.1, ← v'.sum_zero]; ac_rfl
      | ⟨1, _⟩ =>
        show ratField.add (ratField.add (v'.x ⟨1, by decide⟩) (v'.x (gl2ToS3 (gl2Grp.inv gl2U) ⟨1, by decide⟩)))
          (v'.x (gl2ToS3 (gl2Grp.inv gl2U2) ⟨1, by decide⟩)) = ratField.zero
        rw [hu_perm.2.1, hu2_perm.2.1, ← v'.sum_zero]; ac_rfl
      | ⟨2, _⟩ =>
        show ratField.add (ratField.add (v'.x ⟨2, by decide⟩) (v'.x (gl2ToS3 (gl2Grp.inv gl2U) ⟨2, by decide⟩)))
          (v'.x (gl2ToS3 (gl2Grp.inv gl2U2) ⟨2, by decide⟩)) = ratField.zero
        rw [hu_perm.2.2, hu2_perm.2.2, ← v'.sum_zero]; ac_rfl
    apply cuspVec_ext; intro i
    have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
    have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
    have h0i : ratField.add (ratField.add (v'.x i) (vu.x i)) (vu2.x i) = ratField.zero :=
      congrArg (fun u : CuspVec => u.x i) h0sum
    have hneg_uv : ratField.add (ratField.neg (vu.x i)) (ratField.neg (vu2.x i)) = v'.x i := by
      have h1 := congrArg ratField.neg h0i
      rw [field_neg_zero, field_neg_add, field_neg_add] at h1
      have h2 := congrArg (ratField.add (v'.x i)) h1
      rw [field_add_zero] at h2
      have hre : ratField.add (v'.x i)
          (ratField.add (ratField.add (ratField.neg (v'.x i)) (ratField.neg (vu.x i)))
            (ratField.neg (vu2.x i))) =
        ratField.add (ratField.add (v'.x i) (ratField.neg (v'.x i)))
          (ratField.add (ratField.neg (vu.x i)) (ratField.neg (vu2.x i))) := by ac_rfl
      rw [hre, field_add_right_neg, ratField.zero_add] at h2
      exact h2
    show ratField.neg (ratField.add
      (ratField.add (vu.x i) (ratField.neg (v'.x i)))
      (ratField.add (vu2.x i) (ratField.neg (v'.x i)))) =
      ratField.mul ratThree (v'.x i)
    rw [field_neg_add, field_neg_add, field_neg_add, field_neg_neg]
    have hre2 : ratField.add
        (ratField.add (ratField.neg (vu.x i)) (v'.x i))
        (ratField.add (ratField.neg (vu2.x i)) (v'.x i)) =
      ratField.add (ratField.add (v'.x i) (v'.x i))
        (ratField.add (ratField.neg (vu.x i)) (ratField.neg (vu2.x i))) := by ac_rfl
    rw [hre2, hneg_uv]
    unfold ratThree ratTwo
    rw [field_right_distrib, field_right_distrib, ratField.one_mul]
  rw [h3v] at hsum
  have hv_eq : v = gl2CuspidalRep.vec.smul (ratField.inv ratThree)
      (gl2CuspidalRep.vec.smul ratThree v) := by
    rw [← gl2CuspidalRep.vec.mul_smul, field_inv_mul_cancel ratField ratThree_ne_zero,
        gl2CuspidalRep.vec.one_smul]
  rw [hv_eq]
  exact JacquetMem.smul (ratField.inv ratThree) hsum

end OMA.P_mo_475720

theorem OMA.solution : type_of% @OMA.S_mo_475720.main :=
  ⟨fun sf L δ ρ hsmooth σ => OMA.P_mo_475720.frobenius_reciprocity sf L δ ρ hsmooth σ,
   fun L δ ρ avg W x y h => OMA.P_mo_475720.jacquet_exact L δ ρ avg W x y h,
   fun S χ π hsmooth hcf => OMA.P_mo_475720.nonvanishing_principal_series_subquotient S χ π hsmooth hcf,
   fun S χ hreg d emb hemb fil hcs =>
     OMA.P_mo_475720.composition_length_bound S χ hreg d emb hemb fil hcs,
   ⟨OMA.P_mo_475720.gl2_chiReg_regular,
    OMA.P_mo_475720.gl2_reg_ind_irreducible,
    OMA.P_mo_475720.gl2_reg_ind_jacquet_nonzero,
    OMA.P_mo_475720.gl2_triv_composition_factor,
    OMA.P_mo_475720.gl2_triv_jacquet_nonzero,
    OMA.P_mo_475720.gl2_steinberg_composition_factor,
    OMA.P_mo_475720.gl2_steinberg_jacquet_nonzero,
    OMA.P_mo_475720.gl2_cuspidal_irreducible,
    OMA.P_mo_475720.gl2_cuspidal_jacquet_vanishes⟩⟩
