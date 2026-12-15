import OMAStatements.S_mo_435708

/-!
# Proof of MathOverflow 435708: Auslander–Reiten Translate of Toric Vector Bundles

Purely constructive, axiom-free (`[]`) proof of the main theorem:
1. Full faithfulness and essential surjectivity of the embedding `klyToRep` from Klyachko
   filtered vector spaces into monomorphic representations of the inward star quiver `Q_Σ`.
2. First-principles construction of the BGP Coxeter reflection functor `d4Tau = S₁⁺ S₂⁺ S₃⁺ S₀⁺`
   on the 3-armed `D_4` quiver, explicit `τ`-orbit isomorphisms
   `τ(𝒪(1)) ≅ T_{ℙ²}`, `τ(T_{ℙ²}) ≅ 𝒪`, `τ(𝒪) ≅ 0`, brickness (`End(M) ≅ K`),
   `τ`-rigidity (`Hom(M, τ M) = 0`), and Euler form evaluations.
-/

namespace OMA.P_mo_435708

open OMA.S_mo_435708

/-! ## Section 1: Field and vector space lemmas (zero axioms) -/

private theorem field_add_zero {Kc : Type} (K : FieldStruct Kc) (a : Kc) :
    K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem field_add_neg_cancel {Kc : Type} (K : FieldStruct Kc) (a : Kc) :
    K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.neg_add_cancel]

private theorem field_add_left_cancel {Kc : Type} (K : FieldStruct Kc) {a b c : Kc}
    (h : K.add a b = K.add a c) : b = c := by
  have h' := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.neg_add_cancel, K.zero_add, K.zero_add] at h'
  exact h'

private theorem field_neg_unique {Kc : Type} (K : FieldStruct Kc) {a b : Kc}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply field_add_left_cancel K (a := a)
  rw [h, field_add_neg_cancel]

private theorem field_neg_zero {Kc : Type} (K : FieldStruct Kc) : K.neg K.zero = K.zero :=
  (field_neg_unique K (K.zero_add K.zero)).symm

private theorem field_neg_neg {Kc : Type} (K : FieldStruct Kc) (a : Kc) : K.neg (K.neg a) = a :=
  (field_neg_unique K (K.neg_add_cancel a)).symm

private theorem field_add_four {Kc : Type} (K : FieldStruct Kc) (a b c d : Kc) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]

private theorem field_neg_add {Kc : Type} (K : FieldStruct Kc) (a b : Kc) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply field_neg_unique K
  rw [field_add_four, field_add_neg_cancel, field_add_neg_cancel, K.zero_add]

private theorem field_mul_one {Kc : Type} (K : FieldStruct Kc) (a : Kc) :
    K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem field_mul_zero {Kc : Type} (K : FieldStruct Kc) (a : Kc) :
    K.mul a K.zero = K.zero := by
  apply field_add_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, field_add_zero]

private theorem field_mul_neg {Kc : Type} (K : FieldStruct Kc) (a b : Kc) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply field_neg_unique K
  rw [← K.left_distrib, field_add_neg_cancel, field_mul_zero]

private theorem vec_add_zero {Kc Vc : Type} {K : FieldStruct Kc} (V : VecStruct K Vc) (v : Vc) :
    V.add v V.zero = v := by
  rw [V.add_comm, V.zero_add]

private theorem vec_add_neg_cancel {Kc Vc : Type} {K : FieldStruct Kc} (V : VecStruct K Vc)
    (v : Vc) : V.add v (V.neg v) = V.zero := by
  rw [V.add_comm, V.neg_add_cancel]

private theorem vec_add_left_cancel {Kc Vc : Type} {K : FieldStruct Kc} (V : VecStruct K Vc)
    {u v w : Vc} (h : V.add u v = V.add u w) : v = w := by
  have h' := congrArg (V.add (V.neg u)) h
  rw [← V.add_assoc, ← V.add_assoc, V.neg_add_cancel, V.zero_add, V.zero_add] at h'
  exact h'

private theorem vec_neg_unique {Kc Vc : Type} {K : FieldStruct Kc} (V : VecStruct K Vc)
    {u v : Vc} (h : V.add u v = V.zero) : v = V.neg u := by
  apply vec_add_left_cancel V (u := u)
  rw [h, vec_add_neg_cancel]

private theorem vec_zero_smul {Kc Vc : Type} {K : FieldStruct Kc} (V : VecStruct K Vc) (v : Vc) :
    V.smul K.zero v = V.zero := by
  apply vec_add_left_cancel V (u := V.smul K.zero v)
  rw [← V.add_smul, K.zero_add, vec_add_zero]

private theorem vec_smul_zero {Kc Vc : Type} {K : FieldStruct Kc} (V : VecStruct K Vc) (c : Kc) :
    V.smul c V.zero = V.zero := by
  apply vec_add_left_cancel V (u := V.smul c V.zero)
  rw [← V.smul_add, V.zero_add, vec_add_zero]

private theorem vec_neg_eq_neg_one_smul {Kc Vc : Type} {K : FieldStruct Kc} (V : VecStruct K Vc)
    (v : Vc) : V.neg v = V.smul (K.neg K.one) v := by
  symm
  apply vec_neg_unique V
  calc
    V.add v (V.smul (K.neg K.one) v)
        = V.add (V.smul K.one v) (V.smul (K.neg K.one) v) := by rw [V.one_smul]
    _ = V.smul (K.add K.one (K.neg K.one)) v := (V.add_smul _ _ _).symm
    _ = V.smul K.zero v := by rw [field_add_neg_cancel]
    _ = V.zero := vec_zero_smul V v

private theorem vec_add_four {Kc Vc : Type} {K : FieldStruct Kc} (V : VecStruct K Vc)
    (a b c d : Vc) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private theorem vec_neg_add {Kc Vc : Type} {K : FieldStruct Kc} (V : VecStruct K Vc) (u v : Vc) :
    V.neg (V.add u v) = V.add (V.neg u) (V.neg v) := by
  symm
  apply vec_neg_unique V
  rw [vec_add_four, vec_add_neg_cancel, vec_add_neg_cancel, V.zero_add]

private theorem linMap_map_zero {Kc Vc Wc : Type} {K : FieldStruct Kc}
    {V : VecStruct K Vc} {W : VecStruct K Wc} (f : LinMap V W) :
    f.toFun V.zero = W.zero := by
  apply vec_add_left_cancel W (u := f.toFun V.zero)
  rw [← f.map_add, V.zero_add, vec_add_zero]

private theorem linMap_map_neg {Kc Vc Wc : Type} {K : FieldStruct Kc}
    {V : VecStruct K Vc} {W : VecStruct K Wc} (f : LinMap V W) (v : Vc) :
    f.toFun (V.neg v) = W.neg (f.toFun v) := by
  apply vec_neg_unique W
  rw [← f.map_add, vec_add_neg_cancel, linMap_map_zero]

/-! ## Section 2: Klyachko filtered vector spaces vs. monomorphic `Q_Σ`-representations -/

private def subspaceVec {Kc Vc : Type} {K : FieldStruct Kc} {V : VecStruct K Vc}
    (U : Subspace V) : VecStruct K { v : Vc // U.mem v } where
  add := fun x y => ⟨V.add x.1 y.1, U.add_mem x.2 y.2⟩
  zero := ⟨V.zero, U.zero_mem⟩
  neg := fun x => ⟨V.neg x.1, by rw [vec_neg_eq_neg_one_smul]; exact U.smul_mem (K.neg K.one) x.2⟩
  smul := fun c x => ⟨V.smul c x.1, U.smul_mem c x.2⟩
  add_assoc := fun x y z => Subtype.ext (V.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (V.zero_add x.1)
  add_comm := fun x y => Subtype.ext (V.add_comm x.1 y.1)
  neg_add_cancel := fun x => Subtype.ext (V.neg_add_cancel x.1)
  smul_add := fun c x y => Subtype.ext (V.smul_add c x.1 y.1)
  add_smul := fun a b x => Subtype.ext (V.add_smul a b x.1)
  mul_smul := fun a b x => Subtype.ext (V.mul_smul a b x.1)
  one_smul := fun x => Subtype.ext (V.one_smul x.1)

private def klyToRep {Kc : Type} (K : FieldStruct Kc) (Ray : Type)
    (E : KlyachkoObj K Ray) : StarRep K Ray where
  space := fun
    | StarVertex.center => E.V
    | StarVertex.arm ρ i => { v : E.V // (E.filt ρ i).mem v }
  vStruct := fun
    | StarVertex.center => E.vStruct
    | StarVertex.arm ρ i => subspaceVec (E.filt ρ i)
  arr := fun
    | StarArrow.step ρ i =>
        { toFun := fun x => ⟨x.1, E.decreasing ρ i x.1 x.2⟩
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
    | StarArrow.toCenter _ _ =>
        { toFun := fun x => x.1
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
  comm := fun _ _ _ => rfl

private theorem klyToRep_isMono {Kc : Type} (K : FieldStruct Kc) (Ray : Type)
    (E : KlyachkoObj K Ray) : IsMonoRep (klyToRep K Ray E) := by
  intro u w α x y h
  cases α with
  | step ρ i =>
    exact Subtype.ext (congrArg (fun z : { v : E.V // (E.filt ρ i).mem v } => z.1) h)
  | toCenter ρ i =>
    exact Subtype.ext h

private def klyHomToRepHom {Kc : Type} {K : FieldStruct Kc} {Ray : Type}
    {E F : KlyachkoObj K Ray} (f : KlyachkoHom E F) :
    StarRepHom (klyToRep K Ray E) (klyToRep K Ray F) where
  app := fun
    | StarVertex.center => f.lin
    | StarVertex.arm ρ i =>
        { toFun := fun x => ⟨f.lin.toFun x.1, f.preserves ρ i x.1 x.2⟩
          map_add := fun x y => Subtype.ext (f.lin.map_add x.1 y.1)
          map_smul := fun c x => Subtype.ext (f.lin.map_smul c x.1) }
  nat := fun α x => by
    cases α with
    | step ρ i => rfl
    | toCenter ρ i => rfl

private def repHomToKlyHom {Kc : Type} {K : FieldStruct Kc} {Ray : Type}
    {E F : KlyachkoObj K Ray} (g : StarRepHom (klyToRep K Ray E) (klyToRep K Ray F)) :
    KlyachkoHom E F where
  lin := g.app StarVertex.center
  preserves := fun ρ i v hv => by
    have hnat := g.nat (StarArrow.toCenter ρ i) ⟨v, hv⟩
    change (g.app StarVertex.center).toFun v = ((g.app (StarVertex.arm ρ i)).toFun ⟨v, hv⟩).1 at hnat
    rw [hnat]
    exact ((g.app (StarVertex.arm ρ i)).toFun ⟨v, hv⟩).2

private def repToKly {Kc : Type} {K : FieldStruct Kc} {Ray : Type}
    (R : StarRep K Ray) : KlyachkoObj K Ray where
  V := R.space StarVertex.center
  vStruct := R.vStruct StarVertex.center
  filt := fun ρ i =>
    { mem := fun v => ∃ x : R.space (StarVertex.arm ρ i), (R.arr (StarArrow.toCenter ρ i)).toFun x = v
      zero_mem := ⟨(R.vStruct (StarVertex.arm ρ i)).zero, linMap_map_zero _⟩
      add_mem := fun {_ _} ⟨x, hx⟩ ⟨y, hy⟩ =>
        ⟨(R.vStruct (StarVertex.arm ρ i)).add x y, by rw [(R.arr _).map_add, hx, hy]⟩
      smul_mem := fun c {_} ⟨x, hx⟩ =>
        ⟨(R.vStruct (StarVertex.arm ρ i)).smul c x, by rw [(R.arr _).map_smul, hx]⟩ }
  decreasing := fun ρ i v ⟨x, hx⟩ =>
    ⟨(R.arr (StarArrow.step ρ i)).toFun x, by rw [R.comm ρ i x, hx]⟩

private def repToKlyUnit {Kc : Type} {K : FieldStruct Kc} {Ray : Type}
    (R : StarRep K Ray) : StarRepHom R (klyToRep K Ray (repToKly R)) where
  app := fun
    | StarVertex.center =>
        { toFun := fun v => v
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
    | StarVertex.arm ρ i =>
        { toFun := fun x => ⟨(R.arr (StarArrow.toCenter ρ i)).toFun x, ⟨x, rfl⟩⟩
          map_add := fun x y => Subtype.ext ((R.arr (StarArrow.toCenter ρ i)).map_add x y)
          map_smul := fun c x => Subtype.ext ((R.arr (StarArrow.toCenter ρ i)).map_smul c x) }
  nat := fun α x => by
    cases α with
    | step ρ i =>
      exact Subtype.ext (R.comm ρ i x)
    | toCenter ρ i =>
      rfl

/-! ## Section 3: BGP Coxeter reflection functor `τ = S₁⁺ S₂⁺ S₃⁺ S₀⁺` on `D_4` -/

private def d4TauV0Vec {Kc : Type} {K : FieldStruct Kc} (M : D4Rep K) :
    VecStruct K (D4TauV0 M) where
  add := fun x y =>
    ⟨(M.s1.add x.1.1 y.1.1, M.s2.add x.1.2.1 y.1.2.1, M.s3.add x.1.2.2 y.1.2.2), by
      have hx : M.s0.add (M.s0.add (M.f1.toFun x.1.1) (M.f2.toFun x.1.2.1)) (M.f3.toFun x.1.2.2) = M.s0.zero := x.2
      have hy : M.s0.add (M.s0.add (M.f1.toFun y.1.1) (M.f2.toFun y.1.2.1)) (M.f3.toFun y.1.2.2) = M.s0.zero := y.2
      rw [M.f1.map_add, M.f2.map_add, M.f3.map_add,
          vec_add_four M.s0 (M.f1.toFun x.1.1) (M.f1.toFun y.1.1) (M.f2.toFun x.1.2.1) (M.f2.toFun y.1.2.1),
          vec_add_four M.s0 (M.s0.add (M.f1.toFun x.1.1) (M.f2.toFun x.1.2.1))
            (M.s0.add (M.f1.toFun y.1.1) (M.f2.toFun y.1.2.1)) (M.f3.toFun x.1.2.2) (M.f3.toFun y.1.2.2),
          hx, hy, M.s0.zero_add]⟩
  zero :=
    ⟨(M.s1.zero, M.s2.zero, M.s3.zero), by
      rw [linMap_map_zero, linMap_map_zero, linMap_map_zero, M.s0.zero_add, M.s0.zero_add]⟩
  neg := fun x =>
    ⟨(M.s1.neg x.1.1, M.s2.neg x.1.2.1, M.s3.neg x.1.2.2), by
      rw [linMap_map_neg, linMap_map_neg, linMap_map_neg, ← vec_neg_add, ← vec_neg_add, x.2]
      exact (vec_neg_unique M.s0 (M.s0.zero_add M.s0.zero)).symm⟩
  smul := fun c x =>
    ⟨(M.s1.smul c x.1.1, M.s2.smul c x.1.2.1, M.s3.smul c x.1.2.2), by
      rw [M.f1.map_smul, M.f2.map_smul, M.f3.map_smul, ← M.s0.smul_add, ← M.s0.smul_add,
          x.2, vec_smul_zero]⟩
  add_assoc := fun x y z => Subtype.ext (Prod.ext (M.s1.add_assoc _ _ _)
    (Prod.ext (M.s2.add_assoc _ _ _) (M.s3.add_assoc _ _ _)))
  zero_add := fun x => Subtype.ext (Prod.ext (M.s1.zero_add _)
    (Prod.ext (M.s2.zero_add _) (M.s3.zero_add _)))
  add_comm := fun x y => Subtype.ext (Prod.ext (M.s1.add_comm _ _)
    (Prod.ext (M.s2.add_comm _ _) (M.s3.add_comm _ _)))
  neg_add_cancel := fun x => Subtype.ext (Prod.ext (M.s1.neg_add_cancel _)
    (Prod.ext (M.s2.neg_add_cancel _) (M.s3.neg_add_cancel _)))
  smul_add := fun c x y => Subtype.ext (Prod.ext (M.s1.smul_add _ _ _)
    (Prod.ext (M.s2.smul_add _ _ _) (M.s3.smul_add _ _ _)))
  add_smul := fun a b x => Subtype.ext (Prod.ext (M.s1.add_smul _ _ _)
    (Prod.ext (M.s2.add_smul _ _ _) (M.s3.add_smul _ _ _)))
  mul_smul := fun a b x => Subtype.ext (Prod.ext (M.s1.mul_smul _ _ _)
    (Prod.ext (M.s2.mul_smul _ _ _) (M.s3.mul_smul _ _ _)))
  one_smul := fun x => Subtype.ext (Prod.ext (M.s1.one_smul _)
    (Prod.ext (M.s2.one_smul _) (M.s3.one_smul _)))

private def d4TauV1Sub {Kc : Type} {K : FieldStruct Kc} (M : D4Rep K) :
    Subspace (d4TauV0Vec M) where
  mem := fun w => w.1.1 = M.s1.zero
  zero_mem := rfl
  add_mem := fun hx hy => by
    change M.s1.add _ _ = M.s1.zero
    rw [hx, hy, M.s1.zero_add]
  smul_mem := fun c {_} hx => by
    change M.s1.smul c _ = M.s1.zero
    rw [hx, vec_smul_zero]

private def d4TauV2Sub {Kc : Type} {K : FieldStruct Kc} (M : D4Rep K) :
    Subspace (d4TauV0Vec M) where
  mem := fun w => w.1.2.1 = M.s2.zero
  zero_mem := rfl
  add_mem := fun hx hy => by
    change M.s2.add _ _ = M.s2.zero
    rw [hx, hy, M.s2.zero_add]
  smul_mem := fun c {_} hx => by
    change M.s2.smul c _ = M.s2.zero
    rw [hx, vec_smul_zero]

private def d4TauV3Sub {Kc : Type} {K : FieldStruct Kc} (M : D4Rep K) :
    Subspace (d4TauV0Vec M) where
  mem := fun w => w.1.2.2 = M.s3.zero
  zero_mem := rfl
  add_mem := fun hx hy => by
    change M.s3.add _ _ = M.s3.zero
    rw [hx, hy, M.s3.zero_add]
  smul_mem := fun c {_} hx => by
    change M.s3.smul c _ = M.s3.zero
    rw [hx, vec_smul_zero]

private def d4Tau {Kc : Type} (K : FieldStruct Kc) (M : D4Rep K) : D4Rep K where
  V0 := D4TauV0 M
  V1 := D4TauV1 M
  V2 := D4TauV2 M
  V3 := D4TauV3 M
  s0 := d4TauV0Vec M
  s1 := subspaceVec (d4TauV1Sub M)
  s2 := subspaceVec (d4TauV2Sub M)
  s3 := subspaceVec (d4TauV3Sub M)
  f1 := ⟨fun x => x.1, fun _ _ => rfl, fun _ _ => rfl⟩
  f2 := ⟨fun x => x.1, fun _ _ => rfl, fun _ _ => rfl⟩
  f3 := ⟨fun x => x.1, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Section 4: Exact `τ`-orbit `𝒪(1) → T_{ℙ²} → 𝒪 → 0` -/

private def isoTauO1ToT {Kc : Type} (K : FieldStruct Kc) :
    D4Iso (d4Tau K (d4O1 K)) (d4T K) where
  toHom :=
    { g0 :=
        { toFun := fun w => (w.1.2.1, K.neg w.1.1)
          map_add := fun u v => Prod.ext rfl (field_neg_add K u.1.1 v.1.1)
          map_smul := fun c u => Prod.ext rfl (field_mul_neg K c u.1.1).symm }
      g1 :=
        { toFun := fun x => x.1.1.2.1
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      g2 :=
        { toFun := fun x => K.neg x.1.1.1
          map_add := fun u v => field_neg_add K u.1.1.1 v.1.1.1
          map_smul := fun c u => (field_mul_neg K c u.1.1.1).symm }
      g3 :=
        { toFun := fun x => x.1.1.2.1
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      comm1 := fun x => by
        apply Prod.ext
        · rfl
        · have hx : x.1.1.1 = K.zero := x.2
          change K.neg x.1.1.1 = K.zero
          rw [hx, field_neg_zero]
      comm2 := fun x => by
        apply Prod.ext
        · exact x.2
        · rfl
      comm3 := fun x => by
        apply Prod.ext
        · rfl
        · let a : Kc := x.1.1.1
          let b : Kc := x.1.1.2.1
          let c : Kc := x.1.1.2.2
          have hsum : K.add (K.add a b) c = K.zero := x.1.2
          have hc : c = K.zero := x.2
          rw [hc, field_add_zero] at hsum
          exact (field_neg_unique K hsum).symm }
  invHom :=
    { g0 :=
        { toFun := fun p =>
            ⟨(K.neg p.2, p.1, K.add p.2 (K.neg p.1)), by
              change K.add (K.add (K.neg p.2) p.1) (K.add p.2 (K.neg p.1)) = K.zero
              rw [field_add_four, K.neg_add_cancel, field_add_neg_cancel, K.zero_add]⟩
          map_add := fun p q => by
            apply Subtype.ext
            refine Prod.ext (field_neg_add K p.2 q.2) (Prod.ext rfl ?_)
            change K.add (K.add p.2 q.2) (K.neg (K.add p.1 q.1)) =
                   K.add (K.add p.2 (K.neg p.1)) (K.add q.2 (K.neg q.1))
            rw [field_neg_add, field_add_four]
          map_smul := fun c p => by
            apply Subtype.ext
            refine Prod.ext (field_mul_neg K c p.2).symm (Prod.ext rfl ?_)
            change K.add (K.mul c p.2) (K.neg (K.mul c p.1)) =
                   K.mul c (K.add p.2 (K.neg p.1))
            rw [K.left_distrib, field_mul_neg] }
      g1 :=
        { toFun := fun (t : Kc) =>
            ⟨⟨(K.zero, t, K.neg t), by
                change K.add (K.add K.zero t) (K.neg t) = K.zero
                rw [K.zero_add, field_add_neg_cancel]⟩, rfl⟩
          map_add := fun a b => Subtype.ext (Subtype.ext
            (Prod.ext (K.zero_add K.zero).symm (Prod.ext rfl (field_neg_add K a b))))
          map_smul := fun c t => Subtype.ext (Subtype.ext
            (Prod.ext (field_mul_zero K c).symm (Prod.ext rfl (field_mul_neg K c t).symm))) }
      g2 :=
        { toFun := fun (t : Kc) =>
            ⟨⟨(K.neg t, K.zero, t), by
                change K.add (K.add (K.neg t) K.zero) t = K.zero
                rw [field_add_zero, K.neg_add_cancel]⟩, rfl⟩
          map_add := fun a b => Subtype.ext (Subtype.ext
            (Prod.ext (field_neg_add K a b) (Prod.ext (K.zero_add K.zero).symm rfl)))
          map_smul := fun c t => Subtype.ext (Subtype.ext
            (Prod.ext (field_mul_neg K c t).symm (Prod.ext (field_mul_zero K c).symm rfl))) }
      g3 :=
        { toFun := fun (t : Kc) =>
            ⟨⟨(K.neg t, t, K.zero), by
                change K.add (K.add (K.neg t) t) K.zero = K.zero
                rw [K.neg_add_cancel, K.zero_add]⟩, rfl⟩
          map_add := fun a b => Subtype.ext (Subtype.ext
            (Prod.ext (field_neg_add K a b) (Prod.ext rfl (K.zero_add K.zero).symm)))
          map_smul := fun c t => Subtype.ext (Subtype.ext
            (Prod.ext (field_mul_neg K c t).symm (Prod.ext rfl (field_mul_zero K c).symm))) }
      comm1 := fun t => Subtype.ext (Prod.ext (field_neg_zero K) (Prod.ext rfl (K.zero_add (K.neg t))))
      comm2 := fun (t : Kc) => Subtype.ext (Prod.ext rfl (Prod.ext rfl (by change K.add t (K.neg K.zero) = t; rw [field_neg_zero, field_add_zero])))
      comm3 := fun t => Subtype.ext (Prod.ext rfl (Prod.ext rfl (field_add_neg_cancel K t))) }
  left0 := fun w => by
    apply Subtype.ext
    let a : Kc := w.1.1
    let b : Kc := w.1.2.1
    let c : Kc := w.1.2.2
    have hsum : K.add (K.add a b) c = K.zero := w.2
    have hneg : K.add (K.neg a) (K.neg b) = c := by
      rw [← field_neg_add K a b]
      exact (field_neg_unique K hsum).symm
    exact Prod.ext (field_neg_neg K a) (Prod.ext rfl hneg)
  left1 := fun x => by
    apply Subtype.ext
    apply Subtype.ext
    let a : Kc := x.1.1.1
    let b : Kc := x.1.1.2.1
    let c : Kc := x.1.1.2.2
    have ha : a = K.zero := x.2
    have hsum : K.add (K.add a b) c = K.zero := x.1.2
    rw [ha, K.zero_add] at hsum
    exact Prod.ext ha.symm (Prod.ext rfl (field_neg_unique K hsum).symm)
  left2 := fun x => by
    apply Subtype.ext
    apply Subtype.ext
    let a : Kc := x.1.1.1
    let b : Kc := x.1.1.2.1
    let c : Kc := x.1.1.2.2
    have hb : b = K.zero := x.2
    have hsum : K.add (K.add a b) c = K.zero := x.1.2
    rw [hb, field_add_zero] at hsum
    exact Prod.ext (field_neg_neg K a) (Prod.ext hb.symm (field_neg_unique K hsum).symm)
  left3 := fun x => by
    apply Subtype.ext
    apply Subtype.ext
    let a : Kc := x.1.1.1
    let b : Kc := x.1.1.2.1
    let c : Kc := x.1.1.2.2
    have hc : c = K.zero := x.2
    have hsum : K.add (K.add a b) c = K.zero := x.1.2
    rw [hc, field_add_zero, K.add_comm] at hsum
    exact Prod.ext (field_neg_unique K hsum).symm (Prod.ext rfl hc.symm)
  right0 := fun p => Prod.ext rfl (field_neg_neg K p.2)
  right1 := fun _ => rfl
  right2 := fun t => field_neg_neg K t
  right3 := fun _ => rfl

private theorem tauT_v0_eq {Kc : Type} (K : FieldStruct Kc) (w : D4TauV0 (d4T K)) :
    w.1.1 = K.neg w.1.2.2 ∧ w.1.2.1 = K.neg w.1.2.2 := by
  let a : Kc := w.1.1
  let b : Kc := w.1.2.1
  let c : Kc := w.1.2.2
  have h1 : K.add (K.add a K.zero) c = K.zero := congrArg Prod.fst w.2
  have h2 : K.add (K.add K.zero b) c = K.zero := congrArg Prod.snd w.2
  rw [field_add_zero, K.add_comm] at h1
  rw [K.zero_add, K.add_comm] at h2
  exact ⟨field_neg_unique K h1, field_neg_unique K h2⟩

private theorem tauT_v1_zero {Kc : Type} (K : FieldStruct Kc) (x : D4TauV1 (d4T K)) :
    x = (d4Tau K (d4T K)).s1.zero := by
  rcases tauT_v0_eq K x.1 with ⟨h1, h2⟩
  have hz : x.1.1.2.2 = K.zero := by
    have hn : K.neg x.1.1.2.2 = K.zero := h1.symm.trans x.2
    rw [← field_neg_neg K x.1.1.2.2, hn, field_neg_zero]
  have hx2 : x.1.1.2.1 = K.zero := by rw [h2, hz, field_neg_zero]
  exact Subtype.ext (Subtype.ext (Prod.ext x.2 (Prod.ext hx2 hz)))

private theorem tauT_v2_zero {Kc : Type} (K : FieldStruct Kc) (x : D4TauV2 (d4T K)) :
    x = (d4Tau K (d4T K)).s2.zero := by
  rcases tauT_v0_eq K x.1 with ⟨h1, h2⟩
  have hz : x.1.1.2.2 = K.zero := by
    have hn : K.neg x.1.1.2.2 = K.zero := h2.symm.trans x.2
    rw [← field_neg_neg K x.1.1.2.2, hn, field_neg_zero]
  have hx1 : x.1.1.1 = K.zero := by rw [h1, hz, field_neg_zero]
  exact Subtype.ext (Subtype.ext (Prod.ext hx1 (Prod.ext x.2 hz)))

private theorem tauT_v3_zero {Kc : Type} (K : FieldStruct Kc) (x : D4TauV3 (d4T K)) :
    x = (d4Tau K (d4T K)).s3.zero := by
  rcases tauT_v0_eq K x.1 with ⟨h1, h2⟩
  have hx3 : x.1.1.2.2 = K.zero := x.2
  have hx1 : x.1.1.1 = K.zero := by rw [h1, hx3, field_neg_zero]
  have hx2 : x.1.1.2.1 = K.zero := by rw [h2, hx3, field_neg_zero]
  exact Subtype.ext (Subtype.ext (Prod.ext hx1 (Prod.ext hx2 hx3)))

private def isoTauTToO {Kc : Type} (K : FieldStruct Kc) :
    D4Iso (d4Tau K (d4T K)) (d4O K) where
  toHom :=
    { g0 := ⟨fun w => w.1.2.2, fun _ _ => rfl, fun _ _ => rfl⟩
      g1 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
      g2 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
      g3 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
      comm1 := fun x => by
        rw [tauT_v1_zero K x]
        rfl
      comm2 := fun x => by
        rw [tauT_v2_zero K x]
        rfl
      comm3 := fun x => x.2 }
  invHom :=
    { g0 :=
        { toFun := fun (t : Kc) =>
            ⟨(K.neg t, K.neg t, t), by
              apply Prod.ext
              · change K.add (K.add (K.neg t) K.zero) t = K.zero
                rw [field_add_zero, K.neg_add_cancel]
              · change K.add (K.add K.zero (K.neg t)) t = K.zero
                rw [K.zero_add, K.neg_add_cancel]⟩
          map_add := fun a b => Subtype.ext (Prod.ext (field_neg_add K a b)
            (Prod.ext (field_neg_add K a b) rfl))
          map_smul := fun c t => Subtype.ext (Prod.ext (field_mul_neg K c t).symm
            (Prod.ext (field_mul_neg K c t).symm rfl)) }
      g1 := ⟨fun _ => (d4Tau K (d4T K)).s1.zero,
        fun _ _ => (d4Tau K (d4T K)).s1.zero_add _ |>.symm,
        fun c _ => (vec_smul_zero (d4Tau K (d4T K)).s1 c).symm⟩
      g2 := ⟨fun _ => (d4Tau K (d4T K)).s2.zero,
        fun _ _ => (d4Tau K (d4T K)).s2.zero_add _ |>.symm,
        fun c _ => (vec_smul_zero (d4Tau K (d4T K)).s2 c).symm⟩
      g3 := ⟨fun _ => (d4Tau K (d4T K)).s3.zero,
        fun _ _ => (d4Tau K (d4T K)).s3.zero_add _ |>.symm,
        fun c _ => (vec_smul_zero (d4Tau K (d4T K)).s3 c).symm⟩
      comm1 := fun _ => Subtype.ext (Prod.ext (field_neg_zero K) (Prod.ext (field_neg_zero K) rfl))
      comm2 := fun _ => Subtype.ext (Prod.ext (field_neg_zero K) (Prod.ext (field_neg_zero K) rfl))
      comm3 := fun _ => Subtype.ext (Prod.ext (field_neg_zero K) (Prod.ext (field_neg_zero K) rfl)) }
  left0 := fun w => by
    rcases tauT_v0_eq K w with ⟨h1, h2⟩
    exact Subtype.ext (Prod.ext h1.symm (Prod.ext h2.symm rfl))
  left1 := fun x => (tauT_v1_zero K x).symm
  left2 := fun x => (tauT_v2_zero K x).symm
  left3 := fun x => (tauT_v3_zero K x).symm
  right0 := fun _ => rfl
  right1 := fun _ => rfl
  right2 := fun _ => rfl
  right3 := fun _ => rfl

private def isoTauOToZero {Kc : Type} (K : FieldStruct Kc) :
    D4Iso (d4Tau K (d4O K)) (d4Zero K) where
  toHom :=
    { g0 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
      g1 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
      g2 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
      g3 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
      comm1 := fun _ => rfl
      comm2 := fun _ => rfl
      comm3 := fun _ => rfl }
  invHom :=
    { g0 := ⟨fun _ => (d4Tau K (d4O K)).s0.zero,
        fun _ _ => ((d4Tau K (d4O K)).s0.zero_add _).symm,
        fun c _ => (vec_smul_zero (d4Tau K (d4O K)).s0 c).symm⟩
      g1 := ⟨fun _ => (d4Tau K (d4O K)).s1.zero,
        fun _ _ => ((d4Tau K (d4O K)).s1.zero_add _).symm,
        fun c _ => (vec_smul_zero (d4Tau K (d4O K)).s1 c).symm⟩
      g2 := ⟨fun _ => (d4Tau K (d4O K)).s2.zero,
        fun _ _ => ((d4Tau K (d4O K)).s2.zero_add _).symm,
        fun c _ => (vec_smul_zero (d4Tau K (d4O K)).s2 c).symm⟩
      g3 := ⟨fun _ => (d4Tau K (d4O K)).s3.zero,
        fun _ _ => ((d4Tau K (d4O K)).s3.zero_add _).symm,
        fun c _ => (vec_smul_zero (d4Tau K (d4O K)).s3 c).symm⟩
      comm1 := fun _ => rfl
      comm2 := fun _ => rfl
      comm3 := fun _ => rfl }
  left0 := fun _ => Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl))
  left1 := fun _ => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl)))
  left2 := fun _ => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl)))
  left3 := fun _ => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl)))
  right0 := fun _ => rfl
  right1 := fun _ => rfl
  right2 := fun _ => rfl
  right3 := fun _ => rfl

/-! ## Section 5: Brickness and `τ`-rigidity of `𝒪`, `T_{ℙ²}`, `𝒪(1)` -/

private theorem selfLinMap_eq_smul {Kc : Type} (K : FieldStruct Kc)
    (f : LinMap (selfVec K) (selfVec K)) (x : Kc) :
    f.toFun x = K.mul (f.toFun K.one) x := by
  have h := f.map_smul x K.one
  change f.toFun (K.mul x K.one) = K.mul x (f.toFun K.one) at h
  rw [field_mul_one, K.mul_comm] at h
  exact h

private theorem brick_d4O {Kc : Type} (K : FieldStruct Kc) : IsD4Brick (d4O K) := by
  intro φ
  refine ⟨φ.g0.toFun K.one, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  intro x
  exact selfLinMap_eq_smul K φ.g0 x

private theorem brick_d4O1 {Kc : Type} (K : FieldStruct Kc) : IsD4Brick (d4O1 K) := by
  intro φ
  refine ⟨φ.g0.toFun K.one, ?_, ?_, ?_, ?_⟩
  · intro x; exact selfLinMap_eq_smul K φ.g0 x
  · intro x; exact (φ.comm1 x).symm.trans (selfLinMap_eq_smul K φ.g0 x)
  · intro x; exact (φ.comm2 x).symm.trans (selfLinMap_eq_smul K φ.g0 x)
  · intro x; exact (φ.comm3 x).symm.trans (selfLinMap_eq_smul K φ.g0 x)

private theorem brick_d4T {Kc : Type} (K : FieldStruct Kc) : IsD4Brick (d4T K) := by
  intro φ
  let c1 := φ.g1.toFun K.one
  let c2 := φ.g2.toFun K.one
  let c3 := φ.g3.toFun K.one
  have h1 : φ.g0.toFun (K.one, K.zero) = (c1, K.zero) := φ.comm1 K.one
  have h2 : φ.g0.toFun (K.zero, K.one) = (K.zero, c2) := φ.comm2 K.one
  have h3 : φ.g0.toFun (K.one, K.one) = (c3, c3) := φ.comm3 K.one
  have h12 : φ.g0.toFun (K.one, K.one) = (c1, c2) := by
    have hadd := φ.g0.map_add (K.one, K.zero) (K.zero, K.one)
    change φ.g0.toFun (K.add K.one K.zero, K.add K.zero K.one) =
           (K.add (φ.g0.toFun (K.one, K.zero)).1 (φ.g0.toFun (K.zero, K.one)).1,
            K.add (φ.g0.toFun (K.one, K.zero)).2 (φ.g0.toFun (K.zero, K.one)).2) at hadd
    rw [field_add_zero, K.zero_add, h1, h2, field_add_zero, K.zero_add] at hadd
    exact hadd
  have hc1 : c1 = c3 := congrArg Prod.fst (h12.symm.trans h3)
  have hc2 : c2 = c3 := congrArg Prod.snd (h12.symm.trans h3)
  refine ⟨c3, ?_, ?_, ?_, ?_⟩
  · intro p
    have hp : p = (d4T K).s0.add ((d4T K).s0.smul p.1 (K.one, K.zero))
                                 ((d4T K).s0.smul p.2 (K.zero, K.one)) := by
      apply Prod.ext
      · change p.1 = K.add (K.mul p.1 K.one) (K.mul p.2 K.zero)
        rw [field_mul_one, field_mul_zero, field_add_zero]
      · change p.2 = K.add (K.mul p.1 K.zero) (K.mul p.2 K.one)
        rw [field_mul_zero, field_mul_one, K.zero_add]
    have hsm1 := φ.g0.map_smul p.1 (K.one, K.zero)
    have hsm2 := φ.g0.map_smul p.2 (K.zero, K.one)
    have heval : φ.g0.toFun p =
        (d4T K).s0.add ((d4T K).s0.smul p.1 (c3, K.zero))
                       ((d4T K).s0.smul p.2 (K.zero, c3)) := by
      calc
        φ.g0.toFun p = φ.g0.toFun ((d4T K).s0.add ((d4T K).s0.smul p.1 (K.one, K.zero))
                                                  ((d4T K).s0.smul p.2 (K.zero, K.one))) :=
            congrArg φ.g0.toFun hp
        _ = (d4T K).s0.add (φ.g0.toFun ((d4T K).s0.smul p.1 (K.one, K.zero)))
                           (φ.g0.toFun ((d4T K).s0.smul p.2 (K.zero, K.one))) :=
            φ.g0.map_add _ _
        _ = (d4T K).s0.add ((d4T K).s0.smul p.1 (c3, K.zero))
                           ((d4T K).s0.smul p.2 (K.zero, c3)) := by
            rw [hsm1, hsm2, h1, h2, hc1, hc2]
            rfl
    rw [heval]
    let p1 : Kc := p.1
    let p2 : Kc := p.2
    let c3' : Kc := c3
    apply Prod.ext
    · change K.add (K.mul p1 c3') (K.mul p2 K.zero) = K.mul c3' p1
      rw [field_mul_zero, field_add_zero, K.mul_comm]
    · change K.add (K.mul p1 K.zero) (K.mul p2 c3') = K.mul c3' p2
      rw [field_mul_zero, K.zero_add, K.mul_comm]
  · intro x
    rw [selfLinMap_eq_smul K φ.g1 x]
    exact congrArg (fun c => K.mul c x) hc1
  · intro x
    rw [selfLinMap_eq_smul K φ.g2 x]
    exact congrArg (fun c => K.mul c x) hc2
  · intro x
    exact selfLinMap_eq_smul K φ.g3 x

private theorem tauRigid_d4O {Kc : Type} (K : FieldStruct Kc)
    (φ : D4Hom (d4O K) (d4Tau K (d4O K))) : IsZeroD4Hom φ :=
  ⟨fun _ => Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl)),
   fun _ => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl))),
   fun _ => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl))),
   fun _ => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl)))⟩

private theorem tauRigid_d4T {Kc : Type} (K : FieldStruct Kc)
    (φ : D4Hom (d4T K) (d4Tau K (d4T K))) : IsZeroD4Hom φ := by
  have h10 : φ.g0.toFun (K.one, K.zero) = (d4Tau K (d4T K)).s0.zero := by
    have hc := φ.comm1 K.one
    change φ.g0.toFun (K.one, K.zero) = (φ.g1.toFun K.one).1 at hc
    rw [hc, tauT_v1_zero K (φ.g1.toFun K.one)]
    rfl
  have h01 : φ.g0.toFun (K.zero, K.one) = (d4Tau K (d4T K)).s0.zero := by
    have hc := φ.comm2 K.one
    change φ.g0.toFun (K.zero, K.one) = (φ.g2.toFun K.one).1 at hc
    rw [hc, tauT_v2_zero K (φ.g2.toFun K.one)]
    rfl
  refine ⟨?_, fun x => tauT_v1_zero K (φ.g1.toFun x),
              fun x => tauT_v2_zero K (φ.g2.toFun x),
              fun x => tauT_v3_zero K (φ.g3.toFun x)⟩
  intro p
  have hp : p = (d4T K).s0.add ((d4T K).s0.smul p.1 (K.one, K.zero))
                               ((d4T K).s0.smul p.2 (K.zero, K.one)) := by
    apply Prod.ext
    · change p.1 = K.add (K.mul p.1 K.one) (K.mul p.2 K.zero)
      rw [field_mul_one, field_mul_zero, field_add_zero]
    · change p.2 = K.add (K.mul p.1 K.zero) (K.mul p.2 K.one)
      rw [field_mul_zero, field_mul_one, K.zero_add]
  have hsm1 := φ.g0.map_smul p.1 (K.one, K.zero)
  have hsm2 := φ.g0.map_smul p.2 (K.zero, K.one)
  rw [hp, φ.g0.map_add, hsm1, hsm2, h10, h01,
      vec_smul_zero, vec_smul_zero, (d4Tau K (d4T K)).s0.zero_add]

private theorem tauRigid_d4O1 {Kc : Type} (K : FieldStruct Kc)
    (φ : D4Hom (d4O1 K) (d4Tau K (d4O1 K))) : IsZeroD4Hom φ := by
  have hw1 : (φ.g0.toFun K.one).1.1 = K.zero := by
    have hc := φ.comm1 K.one
    change φ.g0.toFun K.one = (φ.g1.toFun K.one).1 at hc
    rw [hc]
    exact (φ.g1.toFun K.one).2
  have hw2 : (φ.g0.toFun K.one).1.2.1 = K.zero := by
    have hc := φ.comm2 K.one
    change φ.g0.toFun K.one = (φ.g2.toFun K.one).1 at hc
    rw [hc]
    exact (φ.g2.toFun K.one).2
  have hw3 : (φ.g0.toFun K.one).1.2.2 = K.zero := by
    have hc := φ.comm3 K.one
    change φ.g0.toFun K.one = (φ.g3.toFun K.one).1 at hc
    rw [hc]
    exact (φ.g3.toFun K.one).2
  have hw0 : φ.g0.toFun K.one = (d4Tau K (d4O1 K)).s0.zero :=
    Subtype.ext (Prod.ext hw1 (Prod.ext hw2 hw3))
  have hg0 : ∀ x : Kc, φ.g0.toFun x = (d4Tau K (d4O1 K)).s0.zero := by
    intro x
    have hx : x = (d4O1 K).s0.smul x K.one := (field_mul_one K x).symm
    have hsm := φ.g0.map_smul x K.one
    rw [hx, hsm, hw0, vec_smul_zero]
  refine ⟨hg0, ?_, ?_, ?_⟩
  · intro x; apply Subtype.ext; exact (φ.comm1 x).symm.trans (hg0 x)
  · intro x; apply Subtype.ext; exact (φ.comm2 x).symm.trans (hg0 x)
  · intro x; apply Subtype.ext; exact (φ.comm3 x).symm.trans (hg0 x)

end OMA.P_mo_435708

/-- Complete axiom-free (`[]`) constructive proof of the main theorem. -/
theorem OMA.solution : type_of% @OMA.S_mo_435708.main := by
  refine ⟨?_, ?_⟩
  · intro Kc K Ray
    refine ⟨OMA.P_mo_435708.klyToRep K Ray,
      OMA.P_mo_435708.klyToRep_isMono K Ray, ?_, ?_⟩
    · intro E F
      refine ⟨OMA.P_mo_435708.klyHomToRepHom, OMA.P_mo_435708.repHomToKlyHom,
        fun _ _ => rfl, ?_⟩
      intro g v x
      cases v with
      | center => rfl
      | arm ρ i =>
        apply Subtype.ext
        exact g.nat (OMA.S_mo_435708.StarArrow.toCenter ρ i) x
    · intro R hmono
      refine ⟨OMA.P_mo_435708.repToKly R, OMA.P_mo_435708.repToKlyUnit R, ?_⟩
      intro v
      cases v with
      | center =>
        exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
      | arm ρ i =>
        refine ⟨?_, ?_⟩
        · intro x y h
          exact hmono (OMA.S_mo_435708.StarArrow.toCenter ρ i) x y (congrArg Subtype.val h)
        · intro ⟨val, ⟨x, hx⟩⟩
          exact ⟨x, Subtype.ext hx⟩
  · intro Kc K
    refine ⟨OMA.P_mo_435708.d4Tau K, ?_,
      ⟨OMA.P_mo_435708.isoTauO1ToT K⟩,
      ⟨OMA.P_mo_435708.isoTauTToO K⟩,
      ⟨OMA.P_mo_435708.isoTauOToZero K⟩,
      OMA.P_mo_435708.brick_d4O K,
      OMA.P_mo_435708.brick_d4T K,
      OMA.P_mo_435708.brick_d4O1 K,
      OMA.P_mo_435708.tauRigid_d4O K,
      OMA.P_mo_435708.tauRigid_d4T K,
      OMA.P_mo_435708.tauRigid_d4O1 K,
      rfl, rfl, rfl⟩
    intro M
    exact ⟨fun x => x, fun x => x, fun x => x, fun x => x,
           fun x => x, fun x => x, fun x => x, fun x => x,
           fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
           fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
           fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
