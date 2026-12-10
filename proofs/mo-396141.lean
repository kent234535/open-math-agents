import OMAStatements.S_mo_396141

namespace OMA.S_mo_396141.Proof

open OMA.S_mo_396141

/-! ## 1. Basic G-module and coboundary algebra -/

private theorem add_zero {G : GrpData} (M : GMod G) (a : M.Carrier) :
    M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

private theorem add_right_neg {G : GrpData} (M : GMod G) (a : M.Carrier) :
    M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem neg_zero {G : GrpData} (M : GMod G) :
    M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [add_zero] at h
  exact h

private theorem neg_neg {G : GrpData} (M : GMod G) (a : M.Carrier) :
    M.neg (M.neg a) = a := by
  have h := congrArg (M.add (M.neg (M.neg a))) (M.add_left_neg a)
  rw [← M.add_assoc, M.add_left_neg, M.zero_add, add_zero] at h
  exact h.symm

private theorem add_add_add_comm {G : GrpData} (M : GMod G) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc a b, ← M.add_assoc b c, M.add_comm b c, M.add_assoc c b, ← M.add_assoc a c]

private theorem neg_add {G : GrpData} (M : GMod G) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  have hsum : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
    rw [add_add_add_comm, add_right_neg, add_right_neg, M.zero_add]
  have h := congrArg (M.add (M.neg (M.add a b))) hsum
  rw [← M.add_assoc, M.add_left_neg, M.zero_add, add_zero] at h
  exact h.symm

private theorem act_zero {G : GrpData} (M : GMod G) (g : G.Carrier) :
    M.act g M.zero = M.zero := by
  have h1 := M.act_add g M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (M.add (M.neg (M.act g M.zero))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private theorem act_neg {G : GrpData} (M : GMod G) (g : G.Carrier) (a : M.Carrier) :
    M.act g (M.neg a) = M.neg (M.act g a) := by
  have hsum : M.add (M.act g a) (M.act g (M.neg a)) = M.zero := by
    rw [← M.act_add, add_right_neg, act_zero]
  have h := congrArg (M.add (M.neg (M.act g a))) hsum
  rw [← M.add_assoc, M.add_left_neg, M.zero_add, add_zero] at h
  exact h

private theorem hom_map_zero {G : GrpData} {A B : GMod G} (f : GModHom A B) :
    f.toFun A.zero = B.zero := by
  have h1 := f.map_add A.zero A.zero
  rw [A.zero_add] at h1
  have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h1
  rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2.symm

private theorem hom_map_neg {G : GrpData} {A B : GMod G} (f : GModHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have hsum : B.add (f.toFun x) (f.toFun (A.neg x)) = B.zero := by
    rw [← f.map_add, add_right_neg, hom_map_zero]
  have h := congrArg (B.add (B.neg (f.toFun x))) hsum
  rw [← B.add_assoc, B.add_left_neg, B.zero_add, add_zero] at h
  exact h

private theorem sub_self {G : GrpData} (M : GMod G) (a : M.Carrier) :
    M.sub a a = M.zero :=
  add_right_neg M a

private theorem sub_zero {G : GrpData} (M : GMod G) (a : M.Carrier) :
    M.sub a M.zero = a := by
  change M.add a (M.neg M.zero) = a
  rw [neg_zero, add_zero]

private theorem zero_sub {G : GrpData} (M : GMod G) (a : M.Carrier) :
    M.sub M.zero a = M.neg a :=
  M.zero_add (M.neg a)

private theorem neg_sub {G : GrpData} (M : GMod G) (a b : M.Carrier) :
    M.neg (M.sub a b) = M.sub b a := by
  change M.neg (M.add a (M.neg b)) = M.add b (M.neg a)
  rw [neg_add, neg_neg, M.add_comm]

private theorem sub_add_sub {G : GrpData} (M : GMod G) (a b c : M.Carrier) :
    M.add (M.sub a b) (M.sub b c) = M.sub a c := by
  change M.add (M.add a (M.neg b)) (M.add b (M.neg c)) = M.add a (M.neg c)
  rw [M.add_assoc a (M.neg b), ← M.add_assoc (M.neg b) b, M.add_left_neg, M.zero_add]

private theorem eq_neg_of_add_eq_zero {G : GrpData} (M : GMod G) {a b : M.Carrier}
    (h : M.add a b = M.zero) : a = M.neg b := by
  have h1 := congrArg (fun x => M.add x (M.neg b)) h
  rw [M.add_assoc, add_right_neg, add_zero, M.zero_add] at h1
  exact h1

private theorem sub_eq_of_add_eq {G : GrpData} (M : GMod G) {a b c : M.Carrier}
    (h : M.add a b = c) : a = M.sub c b := by
  have h1 := congrArg (fun x => M.add x (M.neg b)) h
  rw [M.add_assoc, add_right_neg, add_zero] at h1
  exact h1

private theorem delta0_zero {G : GrpData} (M : GMod G) (g : G.Carrier) :
    delta0 M M.zero g = M.zero := by
  change M.add (M.act g M.zero) (M.neg M.zero) = M.zero
  rw [act_zero, neg_zero, M.zero_add]

private theorem delta0_neg {G : GrpData} (M : GMod G) (m : M.Carrier) (g : G.Carrier) :
    delta0 M (M.neg m) g = M.neg (delta0 M m g) := by
  change M.add (M.act g (M.neg m)) (M.neg (M.neg m)) = M.neg (M.add (M.act g m) (M.neg m))
  rw [act_neg, neg_add]

private theorem delta0_add {G : GrpData} (M : GMod G) (m₁ m₂ : M.Carrier) (g : G.Carrier) :
    delta0 M (M.add m₁ m₂) g = M.add (delta0 M m₁ g) (delta0 M m₂ g) := by
  change M.add (M.act g (M.add m₁ m₂)) (M.neg (M.add m₁ m₂)) =
    M.add (M.add (M.act g m₁) (M.neg m₁)) (M.add (M.act g m₂) (M.neg m₂))
  rw [M.act_add, neg_add, add_add_add_comm]

private theorem delta1_zero {G : GrpData} (M : GMod G) (g h : G.Carrier) :
    delta1 M (fun _ => M.zero) g h = M.zero := by
  change M.add (M.add (M.act g M.zero) (M.neg M.zero)) M.zero = M.zero
  rw [act_zero, neg_zero, M.zero_add, M.zero_add]

private theorem delta1_neg {G : GrpData} (M : GMod G) (f : G.Carrier → M.Carrier)
    (g h : G.Carrier) :
    delta1 M (fun x => M.neg (f x)) g h = M.neg (delta1 M f g h) := by
  change M.add (M.add (M.act g (M.neg (f h))) (M.neg (M.neg (f (G.mul g h))))) (M.neg (f g)) =
    M.neg (M.add (M.add (M.act g (f h)) (M.neg (f (G.mul g h)))) (f g))
  rw [act_neg, neg_add, neg_add]

private theorem delta1_add {G : GrpData} (M : GMod G) (f₁ f₂ : G.Carrier → M.Carrier)
    (g h : G.Carrier) :
    delta1 M (fun x => M.add (f₁ x) (f₂ x)) g h = M.add (delta1 M f₁ g h) (delta1 M f₂ g h) := by
  change M.add (M.add (M.act g (M.add (f₁ h) (f₂ h)))
      (M.neg (M.add (f₁ (G.mul g h)) (f₂ (G.mul g h))))) (M.add (f₁ g) (f₂ g)) =
    M.add (M.add (M.add (M.act g (f₁ h)) (M.neg (f₁ (G.mul g h)))) (f₁ g))
      (M.add (M.add (M.act g (f₂ h)) (M.neg (f₂ (G.mul g h)))) (f₂ g))
  rw [M.act_add, neg_add, add_add_add_comm M (M.act g (f₁ h)) (M.act g (f₂ h)),
      add_add_add_comm M (M.add (M.act g (f₁ h)) _) (M.add (M.act g (f₂ h)) _)]

private theorem delta1_sub {G : GrpData} (M : GMod G) (f₁ f₂ : G.Carrier → M.Carrier)
    (g h : G.Carrier) :
    delta1 M (fun x => M.sub (f₁ x) (f₂ x)) g h = M.sub (delta1 M f₁ g h) (delta1 M f₂ g h) := by
  change delta1 M (fun x => M.add (f₁ x) (M.neg (f₂ x))) g h =
    M.add (delta1 M f₁ g h) (M.neg (delta1 M f₂ g h))
  rw [delta1_add, delta1_neg]

private theorem delta1_map {G : GrpData} {A B : GMod G} (d : GModHom A B)
    (f : G.Carrier → A.Carrier) (g h : G.Carrier) :
    delta1 B (fun x => d.toFun (f x)) g h = d.toFun (delta1 A f g h) := by
  change B.add (B.add (B.act g (d.toFun (f h))) (B.neg (d.toFun (f (G.mul g h))))) (d.toFun (f g)) =
    d.toFun (A.add (A.add (A.act g (f h)) (A.neg (f (G.mul g h)))) (f g))
  rw [d.map_add, d.map_add, d.map_act, hom_map_neg]

/-! ## 2. Equivalence-relation exactness for Quot -/

private theorem quot_exact {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop := Quot.lift (fun x => r a x) (fun _ _ hxy =>
    propext ⟨fun hax => htrans hax hxy, fun hay => htrans hay (hsymm hxy)⟩)
  have ha : P (Quot.mk r a) := hrefl a
  rw [h] at ha
  exact ha

private theorem z1Rel_refl {G : GrpData} {M : GMod G} (z : Z1 G M) : Z1Rel G M z z :=
  ⟨M.zero, fun g => by rw [sub_self, delta0_zero]⟩

private theorem z1Rel_symm {G : GrpData} {M : GMod G} {z₁ z₂ : Z1 G M}
    (h : Z1Rel G M z₁ z₂) : Z1Rel G M z₂ z₁ := by
  rcases h with ⟨m, hm⟩
  refine ⟨M.neg m, fun g => ?_⟩
  rw [← neg_sub, hm g, delta0_neg]

private theorem z1Rel_trans {G : GrpData} {M : GMod G} {z₁ z₂ z₃ : Z1 G M}
    (h₁ : Z1Rel G M z₁ z₂) (h₂ : Z1Rel G M z₂ z₃) : Z1Rel G M z₁ z₃ := by
  rcases h₁ with ⟨m₁, hm₁⟩
  rcases h₂ with ⟨m₂, hm₂⟩
  refine ⟨M.add m₁ m₂, fun g => ?_⟩
  rw [← sub_add_sub M (z₁.fn g) (z₂.fn g) (z₃.fn g), hm₁ g, hm₂ g, delta0_add]

private theorem h1_exact {G : GrpData} {M : GMod G} {z₁ z₂ : Z1 G M}
    (h : Quot.mk (Z1Rel G M) z₁ = Quot.mk (Z1Rel G M) z₂) : Z1Rel G M z₁ z₂ :=
  quot_exact z1Rel_refl z1Rel_symm z1Rel_trans h

private theorem z2Rel_refl {G : GrpData} {M : GMod G} (c : Z2 G M) : Z2Rel G M c c :=
  ⟨fun _ => M.zero, fun g h => by rw [sub_self, delta1_zero]⟩

private theorem z2Rel_symm {G : GrpData} {M : GMod G} {c₁ c₂ : Z2 G M}
    (h : Z2Rel G M c₁ c₂) : Z2Rel G M c₂ c₁ := by
  rcases h with ⟨f, hf⟩
  refine ⟨fun g => M.neg (f g), fun g k => ?_⟩
  rw [← neg_sub, hf g k, delta1_neg]

private theorem z2Rel_trans {G : GrpData} {M : GMod G} {c₁ c₂ c₃ : Z2 G M}
    (h₁ : Z2Rel G M c₁ c₂) (h₂ : Z2Rel G M c₂ c₃) : Z2Rel G M c₁ c₃ := by
  rcases h₁ with ⟨f₁, hf₁⟩
  rcases h₂ with ⟨f₂, hf₂⟩
  refine ⟨fun g => M.add (f₁ g) (f₂ g), fun g k => ?_⟩
  rw [← sub_add_sub M (c₁.fn g k) (c₂.fn g k) (c₃.fn g k), hf₁ g k, hf₂ g k, delta1_add]

private theorem h2_exact {G : GrpData} {M : GMod G} {c₁ c₂ : Z2 G M}
    (h : Quot.mk (Z2Rel G M) c₁ = Quot.mk (Z2Rel G M) c₂) : Z2Rel G M c₁ c₂ :=
  quot_exact z2Rel_refl z2Rel_symm z2Rel_trans h

private theorem hyperZ1Rel_refl {G : GrpData} {A B : GMod G} {d : GModHom A B}
    (z : HyperZ1 d) : HyperZ1Rel d z z :=
  ⟨fun _ => A.zero, B.zero,
    fun g h => by rw [sub_self, delta1_zero],
    fun g => by rw [sub_self, delta0_zero, hom_map_zero, sub_self]⟩

private theorem hyperZ1Rel_symm {G : GrpData} {A B : GMod G} {d : GModHom A B}
    {z₁ z₂ : HyperZ1 d} (h : HyperZ1Rel d z₁ z₂) : HyperZ1Rel d z₂ z₁ := by
  rcases h with ⟨a₁, b₀, hα, hβ⟩
  refine ⟨fun g => A.neg (a₁ g), B.neg b₀, ?_, ?_⟩
  · intro g k
    rw [← neg_sub, hα g k, delta1_neg]
  · intro g
    rw [← neg_sub, hβ g, delta0_neg, hom_map_neg]
    change B.neg (B.add (delta0 B b₀ g) (B.neg (d.toFun (a₁ g)))) =
      B.add (B.neg (delta0 B b₀ g)) (B.neg (B.neg (d.toFun (a₁ g))))
    exact neg_add B _ _

private theorem hyperZ1Rel_trans {G : GrpData} {A B : GMod G} {d : GModHom A B}
    {z₁ z₂ z₃ : HyperZ1 d} (h₁ : HyperZ1Rel d z₁ z₂) (h₂ : HyperZ1Rel d z₂ z₃) :
    HyperZ1Rel d z₁ z₃ := by
  rcases h₁ with ⟨a₁, b₀, hα₁, hβ₁⟩
  rcases h₂ with ⟨a₁', b₀', hα₂, hβ₂⟩
  refine ⟨fun g => A.add (a₁ g) (a₁' g), B.add b₀ b₀', ?_, ?_⟩
  · intro g k
    rw [← sub_add_sub A (z₁.α.fn g k) (z₂.α.fn g k) (z₃.α.fn g k), hα₁ g k, hα₂ g k, delta1_add]
  · intro g
    rw [← sub_add_sub B (z₁.β g) (z₂.β g) (z₃.β g), hβ₁ g, hβ₂ g, delta0_add, d.map_add]
    change B.add (B.add (delta0 B b₀ g) (B.neg (d.toFun (a₁ g))))
        (B.add (delta0 B b₀' g) (B.neg (d.toFun (a₁' g)))) =
      B.add (B.add (delta0 B b₀ g) (delta0 B b₀' g))
        (B.neg (B.add (d.toFun (a₁ g)) (d.toFun (a₁' g))))
    rw [neg_add, add_add_add_comm]

private theorem hyperH1_exact {G : GrpData} {A B : GMod G} {d : GModHom A B}
    {z₁ z₂ : HyperZ1 d} (h : Quot.mk (HyperZ1Rel d) z₁ = Quot.mk (HyperZ1Rel d) z₂) :
    HyperZ1Rel d z₁ z₂ :=
  quot_exact hyperZ1Rel_refl hyperZ1Rel_symm hyperZ1Rel_trans h

/-! ## 3. Clause 1: Distinguished triangle of a 1-motive [A -> B] -/

private theorem oneMotive_shortExact {G : GrpData} {A B : GMod G} (d : GModHom A B) :
    IsShortExactCpx (oneMotiveInl d) (oneMotiveProj d) := by
  intro n
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      refine ⟨fun _ _ h => h, fun y => ?_, fun _ => ⟨B.zero, rfl⟩⟩
      exact ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
    | succ _ =>
      exact ⟨fun _ _ _ => rfl, fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩, fun _ => ⟨(), rfl⟩⟩
  | negSucc k =>
    cases k with
    | zero =>
      refine ⟨fun _ _ _ => rfl, fun y => ?_, fun z => ⟨z, rfl⟩⟩
      exact ⟨fun hy => ⟨(), hy.symm⟩, fun ⟨_, hx⟩ => hx.symm⟩
    | succ _ =>
      exact ⟨fun _ _ _ => rfl, fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩, fun _ => ⟨(), rfl⟩⟩

private def coneToOneMotiveHom {G : GrpData} {A B : GMod G} (d : GModHom A B) :
    CpxHom (mappingCone (deg0Map d)) (oneMotiveCpx d) where
  f
    | (-1 : Int) =>
      { toFun := fun p => p.1
        map_add := fun _ _ => rfl
        map_act := fun _ _ => rfl }
    | (0 : Int) =>
      { toFun := fun p => p.2
        map_add := fun _ _ => rfl
        map_act := fun _ _ => rfl }
    | _ => GModHom.zero _ _
  comm n p := by
    cases n with
    | ofNat k =>
      cases k <;> rfl
    | negSucc k =>
      cases k with
      | zero =>
        change d.toFun p.1 = B.add (d.toFun p.1) B.zero
        exact (add_zero B (d.toFun p.1)).symm
      | succ k' =>
        cases k' with
        | zero =>
          change A.zero = A.neg A.zero
          exact (neg_zero A).symm
        | succ _ => rfl

private def oneMotiveToConeHom {G : GrpData} {A B : GMod G} (d : GModHom A B) :
    CpxHom (oneMotiveCpx d) (mappingCone (deg0Map d)) where
  f
    | (-1 : Int) =>
      { toFun := fun a => (a, ())
        map_add := fun _ _ => rfl
        map_act := fun _ _ => rfl }
    | (0 : Int) =>
      { toFun := fun b => ((), b)
        map_add := fun _ _ => rfl
        map_act := fun _ _ => rfl }
    | _ => GModHom.zero _ _
  comm n x := by
    cases n with
    | ofNat k =>
      cases k <;> rfl
    | negSucc k =>
      cases k with
      | zero =>
        apply Prod.ext
        · rfl
        · change B.add (d.toFun x) B.zero = d.toFun x
          exact add_zero B (d.toFun x)
      | succ k' =>
        cases k' with
        | zero =>
          apply Prod.ext
          · change A.neg A.zero = A.zero
            exact neg_zero A
          · rfl
        | succ _ => rfl

private def coneIsoOneMotive {G : GrpData} {A B : GMod G} (d : GModHom A B) :
    CpxIso (mappingCone (deg0Map d)) (oneMotiveCpx d) where
  hom := coneToOneMotiveHom d
  inv := oneMotiveToConeHom d
  inv_hom n p := by
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact Prod.ext rfl rfl
      | succ _ => exact Prod.ext rfl rfl
    | negSucc k =>
      cases k with
      | zero => exact Prod.ext rfl rfl
      | succ _ => exact Prod.ext rfl rfl
  hom_inv n x := by
    cases n with
    | ofNat k =>
      cases k <;> rfl
    | negSucc k =>
      cases k <;> rfl

private theorem clause1 :
    ∀ (G : GrpData) (A B : GMod G) (d : GModHom A B),
      IsShortExactCpx (oneMotiveInl d) (oneMotiveProj d) ∧
      ∃ e : CpxIso (mappingCone (deg0Map d)) (oneMotiveCpx d),
        CpxHom.eqv (CpxHom.comp e.hom (coneInl (deg0Map d))) (oneMotiveInl d) ∧
        CpxHom.eqv (CpxHom.comp (oneMotiveProj d) e.hom) (coneProj (deg0Map d)) := by
  intro G A B d
  refine ⟨oneMotive_shortExact d, coneIsoOneMotive d, ?_, ?_⟩
  · intro n y
    cases n with
    | ofNat k =>
      cases k <;> rfl
    | negSucc k =>
      cases k <;> rfl
  · intro n p
    cases n with
    | ofNat k =>
      cases k <;> rfl
    | negSucc k =>
      cases k <;> rfl

/-! ## 4. Clause 2: Hypercohomology exact sequence and Harari-Szamuely isomorphism -/

private theorem hyperProj_add {G : GrpData} {A B : GMod G} (d : GModHom A B)
    (x y : HyperH1 d) :
    hyperProj d (HyperH1.add x y) = H2.add (hyperProj d x) (hyperProj d y) := by
  induction x using Quot.ind with
  | _ z₁ =>
    induction y using Quot.ind with
    | _ z₂ => rfl

private theorem exact_at_hyperH1 {G : GrpData} {A B : GMod G} (d : GModHom A B)
    (x : HyperH1 d) :
    hyperProj d x = H2.zero G A ↔ ∃ b : H1 G B, hyperInl d b = x := by
  constructor
  · intro hx
    induction x using Quot.ind with
    | _ z =>
      have hrel := h2_exact hx
      rcases hrel with ⟨a₁, ha₁⟩
      have hα : ∀ g h, z.α.fn g h = delta1 A a₁ g h := by
        intro g h
        have h1 : A.sub (z.α.fn g h) A.zero = delta1 A a₁ g h := ha₁ g h
        rw [sub_zero] at h1
        exact h1
      let β' : Z1 G B :=
        { fn := fun g => B.add (z.β g) (d.toFun (a₁ g))
          cocycle := fun g h => by
            rw [delta1_add, delta1_map, ← hα g h]
            exact z.compat g h }
      refine ⟨Quot.mk _ β', ?_⟩
      apply Quot.sound
      refine ⟨fun g => A.neg (a₁ g), B.zero, ?_, ?_⟩
      · intro g h
        change A.sub A.zero (z.α.fn g h) = delta1 A (fun g => A.neg (a₁ g)) g h
        rw [zero_sub, hα g h, delta1_neg]
      · intro g
        rw [delta0_zero, zero_sub, hom_map_neg, neg_neg]
        change B.add (B.add (z.β g) (d.toFun (a₁ g))) (B.neg (z.β g)) = d.toFun (a₁ g)
        rw [B.add_comm (z.β g), B.add_assoc, add_right_neg, add_zero]
  · rintro ⟨b, rfl⟩
    induction b using Quot.ind with
    | _ z => rfl

private theorem exact_at_h2 {G : GrpData} {A B : GMod G} (d : GModHom A B)
    (c : H2 G A) :
    H2.map d c = H2.zero G B ↔ ∃ x : HyperH1 d, hyperProj d x = c := by
  constructor
  · intro hc
    induction c using Quot.ind with
    | _ α =>
      have hrel := h2_exact hc
      rcases hrel with ⟨γ, hγ⟩
      let z : HyperZ1 d :=
        { α := α
          β := fun g => B.neg (γ g)
          compat := fun g h => by
            have h1 : B.sub (d.toFun (α.fn g h)) B.zero = delta1 B γ g h := hγ g h
            rw [sub_zero] at h1
            rw [delta1_neg, h1, B.add_left_neg] }
      exact ⟨Quot.mk _ z, rfl⟩
  · rintro ⟨x, rfl⟩
    induction x using Quot.ind with
    | _ z =>
      apply Quot.sound
      refine ⟨fun g => B.neg (z.β g), fun g h => ?_⟩
      change B.sub (d.toFun (z.α.fn g h)) B.zero = delta1 B (fun g => B.neg (z.β g)) g h
      rw [sub_zero, delta1_neg]
      have h1 := z.compat g h
      rw [B.add_comm] at h1
      exact eq_neg_of_add_eq_zero B h1

private theorem hyperProj_injective_of_h1_zero {G : GrpData} {A B : GMod G} (d : GModHom A B)
    (hB : ∀ z : Z1 G B, IsB1 G B z)
    (x₁ x₂ : HyperH1 d) (heq : hyperProj d x₁ = hyperProj d x₂) : x₁ = x₂ := by
  induction x₁ using Quot.ind with
  | _ z₁ =>
    induction x₂ using Quot.ind with
    | _ z₂ =>
      have hrel := h2_exact heq
      rcases hrel with ⟨a₁, ha₁⟩
      let w : Z1 G B :=
        { fn := fun g => B.add (B.sub (z₁.β g) (z₂.β g)) (d.toFun (a₁ g))
          cocycle := fun g h => by
            rw [delta1_add, delta1_sub, delta1_map, ← ha₁ g h]
            change B.add (B.add (delta1 B z₁.β g h) (B.neg (delta1 B z₂.β g h)))
                (d.toFun (A.add (z₁.α.fn g h) (A.neg (z₂.α.fn g h)))) = B.zero
            rw [d.map_add, hom_map_neg, add_add_add_comm, z₁.compat g h, B.zero_add,
                ← neg_add, z₂.compat g h, neg_zero] }
      rcases hB w with ⟨b₀, hb₀⟩
      apply Quot.sound
      refine ⟨a₁, b₀, ha₁, fun g => ?_⟩
      exact sub_eq_of_add_eq B (hb₀ g)

private theorem clause2 :
    ∀ (G : GrpData) (A B : GMod G) (d : GModHom A B),
      (∀ x y : HyperH1 d,
        hyperProj d (HyperH1.add x y) = H2.add (hyperProj d x) (hyperProj d y)) ∧
      (∀ x : HyperH1 d,
        hyperProj d x = H2.zero G A ↔ ∃ b : H1 G B, hyperInl d b = x) ∧
      (∀ c : H2 G A,
        H2.map d c = H2.zero G B ↔ ∃ x : HyperH1 d, hyperProj d x = c) ∧
      ((∀ z : Z1 G B, IsB1 G B z) →
        (∀ x₁ x₂ : HyperH1 d, hyperProj d x₁ = hyperProj d x₂ → x₁ = x₂) ∧
        (∀ c : H2 G A, H2.map d c = H2.zero G B → ∃ x : HyperH1 d, hyperProj d x = c)) := by
  intro G A B d
  refine ⟨hyperProj_add d, exact_at_hyperH1 d, exact_at_h2 d, fun hB => ?_⟩
  exact ⟨hyperProj_injective_of_h1_zero d hB, fun c hc => (exact_at_h2 d c).mp hc⟩

/-! ## 5. Clause 3: Shapiro's lemma, torsion vanishing, and permutation-module corollary -/

private theorem z1_mul_eq {G : GrpData} {M : GMod G} (z : Z1 G M) (g h : G.Carrier) :
    z.fn (G.mul g h) = M.add (M.act g (z.fn h)) (z.fn g) := by
  have hc := z.cocycle g h
  change M.add (M.add (M.act g (z.fn h)) (M.neg (z.fn (G.mul g h)))) (z.fn g) = M.zero at hc
  have h1 := congrArg (fun x => M.add x (z.fn (G.mul g h))) hc
  rw [M.zero_add, M.add_comm (M.add (M.act g (z.fn h)) (M.neg (z.fn (G.mul g h)))),
      M.add_assoc (z.fn g), M.add_assoc (M.act g (z.fn h)), M.add_left_neg, add_zero,
      M.add_comm (z.fn g)] at h1
  exact h1.symm

private theorem coind_eval_act_subgrp {G : GrpData} {H : Subgrp G} {N : GMod H.toGrp}
    (φ : (coindMod H N).Carrier) (k : H.toGrp.Carrier) :
    ((coindMod H N).act (Subgrp.val k) φ).1 G.one = N.act k (φ.1 G.one) := by
  change φ.1 (G.mul G.one (Subgrp.val k)) = N.act k (φ.1 G.one)
  rw [G.one_mul, ← G.mul_one (Subgrp.val k)]
  exact φ.2 k G.one

private theorem shapiro_injective {G : GrpData} (H : Subgrp G) (N : GMod H.toGrp)
    (x₁ x₂ : H1 G (coindMod H N)) (h : shapiroH1 H N x₁ = shapiroH1 H N x₂) : x₁ = x₂ := by
  induction x₁ using Quot.ind with
  | _ F₁ =>
    induction x₂ using Quot.ind with
    | _ F₂ =>
      have hrel := h1_exact h
      rcases hrel with ⟨n₀, hn₀⟩
      let M := coindMod H N
      let D : Z1 G M :=
        { fn := fun g => M.sub (F₁.fn g) (F₂.fn g)
          cocycle := fun g₁ g₂ => by
            rw [delta1_sub, F₁.cocycle g₁ g₂, F₂.cocycle g₁ g₂, sub_self] }
      let φ : M.Carrier :=
        ⟨fun g => N.add ((D.fn g).1 G.one) n₀, fun k g => by
          have hmul := congrArg (fun ψ => ψ.1 G.one) (z1_mul_eq D (Subgrp.val k) g)
          have hact : ((M.act (Subgrp.val k) (D.fn g)).1 G.one) = N.act k ((D.fn g).1 G.one) :=
            coind_eval_act_subgrp (D.fn g) k
          have hbase : (D.fn (Subgrp.val k)).1 G.one = N.sub (N.act k n₀) n₀ := hn₀ k
          change N.add ((D.fn (G.mul (Subgrp.val k) g)).1 G.one) n₀ =
            N.act k (N.add ((D.fn g).1 G.one) n₀)
          rw [hmul]
          change N.add (N.add ((M.act (Subgrp.val k) (D.fn g)).1 G.one)
              ((D.fn (Subgrp.val k)).1 G.one)) n₀ = N.act k (N.add ((D.fn g).1 G.one) n₀)
          rw [hact, hbase, N.act_add]
          change N.add (N.add (N.act k ((D.fn g).1 G.one)) (N.add (N.act k n₀) (N.neg n₀))) n₀ =
            N.add (N.act k ((D.fn g).1 G.one)) (N.act k n₀)
          rw [N.add_assoc (N.act k ((D.fn g).1 G.one)), N.add_assoc (N.act k n₀),
              N.add_left_neg, add_zero]⟩
      apply Quot.sound
      refine ⟨φ, fun g₁ => ?_⟩
      apply Subtype.ext
      funext g₂
      have hmul := congrArg (fun ψ => ψ.1 G.one) (z1_mul_eq D g₂ g₁)
      have hact : ((M.act g₂ (D.fn g₁)).1 G.one) = (D.fn g₁).1 g₂ := by
        change (D.fn g₁).1 (G.mul G.one g₂) = (D.fn g₁).1 g₂
        rw [G.one_mul]
      change (D.fn g₁).1 g₂ =
        N.add (N.add ((D.fn (G.mul g₂ g₁)).1 G.one) n₀) (N.neg (N.add ((D.fn g₂).1 G.one) n₀))
      rw [hmul]
      change (D.fn g₁).1 g₂ =
        N.add (N.add (N.add ((M.act g₂ (D.fn g₁)).1 G.one) ((D.fn g₂).1 G.one)) n₀)
          (N.neg (N.add ((D.fn g₂).1 G.one) n₀))
      rw [hact, N.add_assoc ((D.fn g₁).1 g₂), N.add_assoc ((D.fn g₁).1 g₂),
          add_right_neg, add_zero]

private theorem z1_triv_int_zero {H : GrpData} (htor : IsTorsion H)
    (z : Z1 H (intTrivMod H)) (h : H.Carrier) : z.fn h = (0 : Int) := by
  let f : H.Carrier → Int := z.fn
  have hmul : ∀ a b, f (H.mul a b) = f a + f b := by
    intro a b
    have h1 : f (H.mul a b) = f b + f a := z1_mul_eq z a b
    exact Eq.trans h1 (Int.add_comm _ _)
  have hone : f H.one = 0 := by
    have h1 := hmul H.one H.one
    rw [H.one_mul] at h1
    have h2 := congrArg (fun x => x + -f H.one) h1
    rw [Int.add_assoc, Int.add_right_neg, Int.add_zero] at h2
    exact h2.symm
  have hpow : ∀ n : Nat, f (H.pow h n) = Int.ofNat n * f h := by
    intro n
    induction n with
    | zero =>
      change f H.one = 0 * f h
      rw [Int.zero_mul]
      exact hone
    | succ k ih =>
      change f (H.mul (H.pow h k) h) = Int.ofNat (k + 1) * f h
      rw [hmul, ih]
      have hsucc : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      rw [hsucc, Int.add_mul, Int.one_mul]
  rcases htor h with ⟨n, hn_pos, hn_one⟩
  have h0 : Int.ofNat n * f h = 0 := by
    rw [← hpow n, hn_one, hone]
  rcases Int.mul_eq_zero.mp h0 with hnz | hz
  · have hn0 : n = 0 := Int.ofNat.inj hnz
    subst hn0
    exact False.elim (Nat.not_lt_zero 0 hn_pos)
  · exact hz

private def coindIntPrim {G : GrpData} (H : Subgrp G) (htor : IsTorsion H.toGrp)
    (F : Z1 G (coindMod H (intTrivMod H.toGrp))) :
    (coindMod H (intTrivMod H.toGrp)).Carrier :=
  ⟨fun g => (F.fn g).1 G.one, fun k g => by
    have hmul := congrArg (fun ψ => ψ.1 G.one) (z1_mul_eq F (Subgrp.val k) g)
    have hact : ((coindMod H (intTrivMod H.toGrp)).act (Subgrp.val k) (F.fn g)).1 G.one =
        (F.fn g).1 G.one :=
      coind_eval_act_subgrp (F.fn g) k
    let zH : Z1 H.toGrp (intTrivMod H.toGrp) :=
      { fn := fun h => (F.fn (Subgrp.val h)).1 G.one
        cocycle := fun h₁ h₂ => by
          have hc := congrArg (fun ψ => ψ.1 G.one) (F.cocycle (Subgrp.val h₁) (Subgrp.val h₂))
          have h1 : ((coindMod H (intTrivMod H.toGrp)).act (Subgrp.val h₁)
              (F.fn (Subgrp.val h₂))).1 G.one = (F.fn (Subgrp.val h₂)).1 G.one :=
            coind_eval_act_subgrp (F.fn (Subgrp.val h₂)) h₁
          change Int.add (Int.add ((F.fn (Subgrp.val h₂)).1 G.one)
              (Int.neg ((F.fn (G.mul (Subgrp.val h₁) (Subgrp.val h₂))).1 G.one)))
              ((F.fn (Subgrp.val h₁)).1 G.one) = (0 : Int)
          rw [← h1]
          exact hc }
    have hfk : (F.fn (Subgrp.val k)).1 G.one = (0 : Int) := z1_triv_int_zero htor zH k
    change (F.fn (G.mul (Subgrp.val k) g)).1 G.one = (F.fn g).1 G.one
    rw [hmul]
    change Int.add (((coindMod H (intTrivMod H.toGrp)).act (Subgrp.val k) (F.fn g)).1 G.one)
        ((F.fn (Subgrp.val k)).1 G.one) = (F.fn g).1 G.one
    rw [hact, hfk]
    exact Int.add_zero _⟩

private theorem coind_int_isB1_explicit {G : GrpData} (H : Subgrp G) (htor : IsTorsion H.toGrp)
    (F : Z1 G (coindMod H (intTrivMod H.toGrp))) (g₁ : G.Carrier) :
    F.fn g₁ = delta0 (coindMod H (intTrivMod H.toGrp)) (coindIntPrim H htor F) g₁ := by
  apply Subtype.ext
  funext g₂
  have hmul := congrArg (fun ψ => ψ.1 G.one) (z1_mul_eq F g₂ g₁)
  have hact : ((coindMod H (intTrivMod H.toGrp)).act g₂ (F.fn g₁)).1 G.one = (F.fn g₁).1 g₂ := by
    change (F.fn g₁).1 (G.mul G.one g₂) = (F.fn g₁).1 g₂
    rw [G.one_mul]
  change ((F.fn g₁).1 g₂ : Int) =
    Int.add ((F.fn (G.mul g₂ g₁)).1 G.one) (Int.neg ((F.fn g₂).1 G.one))
  rw [hmul]
  change ((F.fn g₁).1 g₂ : Int) =
    Int.add (Int.add (((coindMod H (intTrivMod H.toGrp)).act g₂ (F.fn g₁)).1 G.one)
      ((F.fn g₂).1 G.one)) (Int.neg ((F.fn g₂).1 G.one))
  rw [hact]
  let x : Int := (F.fn g₁).1 g₂
  let y : Int := (F.fn g₂).1 G.one
  change x = (x + y) + -y
  rw [Int.add_assoc, Int.add_right_neg, Int.add_zero]

private theorem permProd_h1_zero {G : GrpData} {I : Type} (H : I → Subgrp G)
    (htor : ∀ i, IsTorsion (H i).toGrp) (z : Z1 G (permProdMod H)) :
    IsB1 G (permProdMod H) z := by
  let proj : ∀ i : I, Z1 G (coindMod (H i) (intTrivMod (H i).toGrp)) := fun i =>
    { fn := fun g => z.fn g i
      cocycle := fun g h => congrFun (z.cocycle g h) i }
  refine ⟨fun i => coindIntPrim (H i) (htor i) (proj i), fun g => ?_⟩
  funext i
  exact coind_int_isB1_explicit (H i) (htor i) (proj i) g

private theorem clause3 :
    (∀ (G : GrpData) (H : Subgrp G) (N : GMod H.toGrp) (x₁ x₂ : H1 G (coindMod H N)),
      shapiroH1 H N x₁ = shapiroH1 H N x₂ → x₁ = x₂) ∧
    (∀ (G : GrpData) (H : Subgrp G),
      IsTorsion H.toGrp →
      (∀ z : Z1 H.toGrp (intTrivMod H.toGrp), IsB1 H.toGrp (intTrivMod H.toGrp) z) ∧
      (∀ z : Z1 G (coindMod H (intTrivMod H.toGrp)),
        IsB1 G (coindMod H (intTrivMod H.toGrp)) z)) ∧
    (∀ (G : GrpData) (I : Type) (H : I → Subgrp G)
      (_ : ∀ i, IsTorsion (H i).toGrp)
      (A : GMod G) (d : GModHom A (permProdMod H)),
      (∀ x₁ x₂ : HyperH1 d, hyperProj d x₁ = hyperProj d x₂ → x₁ = x₂) ∧
      (∀ c : H2 G A, H2.map d c = H2.zero G (permProdMod H) →
        ∃ x : HyperH1 d, hyperProj d x = c)) := by
  refine ⟨fun G H N => shapiro_injective H N, ?_, ?_⟩
  · intro G H htor
    refine ⟨fun z => ⟨(0 : Int), fun h => by
      change (z.fn h : Int) = (0 : Int) + -(0 : Int)
      rw [z1_triv_int_zero htor z h]
      rfl⟩, fun F => ⟨coindIntPrim H htor F, coind_int_isB1_explicit H htor F⟩⟩
  · intro G I H htor A d
    exact ⟨hyperProj_injective_of_h1_zero d (permProd_h1_zero H htor),
           fun c hc => (exact_at_h2 d c).mp hc⟩

/-! ## 6. Clause 4: Concrete non-degenerate positive and negative witnesses -/

private theorem witness_not_surj :
    ∃ y : z2RegPerm.Carrier, ∀ x : (intTrivMod z2Grp).Carrier, z2DiagMap.toFun x ≠ y := by
  refine ⟨⟨fun b => match b with | true => (1 : Int) | false => (0 : Int), fun h g => ?_⟩,
    fun x hx => ?_⟩
  · have hmem : Subgrp.val h = false := h.2
    change (match Bool.xor (Subgrp.val h) g with | true => (1 : Int) | false => (0 : Int)) =
      (match g with | true => (1 : Int) | false => (0 : Int))
    rw [hmem]
    cases g <;> rfl
  · let x' : Int := x
    have h0 : x' = 0 := congrArg (fun φ => φ.1 false) hx
    have h1 : x' = 1 := congrArg (fun φ => φ.1 true) hx
    rw [h0] at h1
    exact absurd h1 (by decide)

private def z2NontrivZ2 : Z2 z2Grp (intTrivMod z2Grp) where
  fn g h := match g, h with | true, true => (1 : Int) | _, _ => (0 : Int)
  cocycle g h k := by
    cases g <;> cases h <;> cases k <;> rfl

private def z2Beta (g : z2Grp.Carrier) : z2RegPerm.Carrier :=
  ⟨fun b => match g, b with | true, false => (-1 : Int) | _, _ => (0 : Int), fun h x => by
    have hmem : Subgrp.val h = false := h.2
    change (match g, Bool.xor (Subgrp.val h) x with | true, false => (-1 : Int) | _, _ => (0 : Int)) =
      (match g, x with | true, false => (-1 : Int) | _, _ => (0 : Int))
    rw [hmem]
    cases g <;> cases x <;> rfl⟩

private def z2NontrivHyperZ1 : HyperZ1 z2DiagMap where
  α := z2NontrivZ2
  β := z2Beta
  compat g h := by
    apply Subtype.ext
    funext b
    cases g <;> cases h <;> cases b <;> rfl

private theorem witness_nontriv_hyper :
    ∃ x : HyperH1 z2DiagMap,
      x ≠ HyperH1.zero z2DiagMap ∧
      hyperProj z2DiagMap x ≠ H2.zero z2Grp (intTrivMod z2Grp) ∧
      H2.map z2DiagMap (hyperProj z2DiagMap x) = H2.zero z2Grp z2RegPerm := by
  let x : HyperH1 z2DiagMap := Quot.mk _ z2NontrivHyperZ1
  have hproj_ne : hyperProj z2DiagMap x ≠ H2.zero z2Grp (intTrivMod z2Grp) := by
    intro hzero
    have hrel := h2_exact hzero
    rcases hrel with ⟨f, hf⟩
    let f' : Bool → Int := f
    have h00 : (0 : Int) + -(0 : Int) = (f' false + -(f' false)) + f' false := hf false false
    rw [Int.add_right_neg (f' false), Int.zero_add (-0), Int.zero_add (f' false)] at h00
    have h11 : (1 : Int) + -(0 : Int) = (f' true + -(f' false)) + f' true := hf true true
    rw [← h00] at h11
    change (1 : Int) = (f' true + 0) + f' true at h11
    rw [Int.add_zero, ← Int.two_mul] at h11
    have hmod := congrArg (fun m => m % 2) h11
    rw [Int.mul_emod_right] at hmod
    exact absurd hmod (by decide)
  have hx_ne : x ≠ HyperH1.zero z2DiagMap := by
    intro h0
    exact hproj_ne (congrArg (hyperProj z2DiagMap) h0)
  have hmap_zero : H2.map z2DiagMap (hyperProj z2DiagMap x) = H2.zero z2Grp z2RegPerm :=
    (exact_at_h2 z2DiagMap (hyperProj z2DiagMap x)).mpr ⟨x, rfl⟩
  exact ⟨x, hx_ne, hproj_ne, hmap_zero⟩

private def z2SignHyperZ1 : HyperZ1 (GModHom.zero (zeroMod z2Grp) z2SignMod) where
  α := Z2.zero z2Grp (zeroMod z2Grp)
  β g := match g with | true => (1 : Int) | false => (0 : Int)
  compat g h := by
    cases g <;> cases h <;> rfl

private theorem witness_sign_not_inj :
    ∃ x : HyperH1 (GModHom.zero (zeroMod z2Grp) z2SignMod),
      x ≠ HyperH1.zero (GModHom.zero (zeroMod z2Grp) z2SignMod) ∧
      hyperProj (GModHom.zero (zeroMod z2Grp) z2SignMod) x =
        hyperProj (GModHom.zero (zeroMod z2Grp) z2SignMod)
          (HyperH1.zero (GModHom.zero (zeroMod z2Grp) z2SignMod)) := by
  let x : HyperH1 (GModHom.zero (zeroMod z2Grp) z2SignMod) := Quot.mk _ z2SignHyperZ1
  refine ⟨x, ?_, rfl⟩
  intro h0
  have hrel := hyperH1_exact h0
  rcases hrel with ⟨_, b₀, _, hβ⟩
  let b : Int := b₀
  have h1 : (1 : Int) + -(0 : Int) = (-b + -b) + -(0 : Int) := hβ true
  change (1 : Int) = (-b + -b) + 0 at h1
  rw [Int.add_zero, ← Int.two_mul] at h1
  have hmod := congrArg (fun m => m % 2) h1
  rw [Int.mul_emod_right] at hmod
  exact absurd hmod (by decide)

private theorem main_proof :
    (∀ (G : GrpData) (A B : GMod G) (d : GModHom A B),
      IsShortExactCpx (oneMotiveInl d) (oneMotiveProj d) ∧
      ∃ e : CpxIso (mappingCone (deg0Map d)) (oneMotiveCpx d),
        CpxHom.eqv (CpxHom.comp e.hom (coneInl (deg0Map d))) (oneMotiveInl d) ∧
        CpxHom.eqv (CpxHom.comp (oneMotiveProj d) e.hom) (coneProj (deg0Map d))) ∧
    (∀ (G : GrpData) (A B : GMod G) (d : GModHom A B),
      (∀ x y : HyperH1 d,
        hyperProj d (HyperH1.add x y) = H2.add (hyperProj d x) (hyperProj d y)) ∧
      (∀ x : HyperH1 d,
        hyperProj d x = H2.zero G A ↔ ∃ b : H1 G B, hyperInl d b = x) ∧
      (∀ c : H2 G A,
        H2.map d c = H2.zero G B ↔ ∃ x : HyperH1 d, hyperProj d x = c) ∧
      ((∀ z : Z1 G B, IsB1 G B z) →
        (∀ x₁ x₂ : HyperH1 d, hyperProj d x₁ = hyperProj d x₂ → x₁ = x₂) ∧
        (∀ c : H2 G A, H2.map d c = H2.zero G B → ∃ x : HyperH1 d, hyperProj d x = c))) ∧
    ((∀ (G : GrpData) (H : Subgrp G) (N : GMod H.toGrp) (x₁ x₂ : H1 G (coindMod H N)),
        shapiroH1 H N x₁ = shapiroH1 H N x₂ → x₁ = x₂) ∧
     (∀ (G : GrpData) (H : Subgrp G),
        IsTorsion H.toGrp →
        (∀ z : Z1 H.toGrp (intTrivMod H.toGrp), IsB1 H.toGrp (intTrivMod H.toGrp) z) ∧
        (∀ z : Z1 G (coindMod H (intTrivMod H.toGrp)),
          IsB1 G (coindMod H (intTrivMod H.toGrp)) z)) ∧
     (∀ (G : GrpData) (I : Type) (H : I → Subgrp G)
        (_ : ∀ i, IsTorsion (H i).toGrp)
        (A : GMod G) (d : GModHom A (permProdMod H)),
        (∀ x₁ x₂ : HyperH1 d, hyperProj d x₁ = hyperProj d x₂ → x₁ = x₂) ∧
        (∀ c : H2 G A, H2.map d c = H2.zero G (permProdMod H) →
          ∃ x : HyperH1 d, hyperProj d x = c))) ∧
    ((∃ y : z2RegPerm.Carrier, ∀ x : (intTrivMod z2Grp).Carrier, z2DiagMap.toFun x ≠ y) ∧
     (∃ x : HyperH1 z2DiagMap,
        x ≠ HyperH1.zero z2DiagMap ∧
        hyperProj z2DiagMap x ≠ H2.zero z2Grp (intTrivMod z2Grp) ∧
        H2.map z2DiagMap (hyperProj z2DiagMap x) = H2.zero z2Grp z2RegPerm) ∧
     (∃ x : HyperH1 (GModHom.zero (zeroMod z2Grp) z2SignMod),
        x ≠ HyperH1.zero (GModHom.zero (zeroMod z2Grp) z2SignMod) ∧
        hyperProj (GModHom.zero (zeroMod z2Grp) z2SignMod) x =
          hyperProj (GModHom.zero (zeroMod z2Grp) z2SignMod)
            (HyperH1.zero (GModHom.zero (zeroMod z2Grp) z2SignMod)))) :=
  ⟨clause1, clause2, clause3, ⟨witness_not_surj, witness_nontriv_hyper, witness_sign_not_inj⟩⟩

end OMA.S_mo_396141.Proof

theorem OMA.solution : type_of% @OMA.S_mo_396141.main :=
  OMA.S_mo_396141.Proof.main_proof
