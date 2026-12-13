import OMAStatements.S_mo_453835

/-!
# Proof for MathOverflow #453835: Limits in the Free Cocompletion, Constructively

We prove all three parts of `OMA.S_mo_453835.main`:
1. **Constructive finite products in `P^s(C)`** (zero `Classical.choice` in Part 1!):
   - `termPsh C` is represented by `one : C.Obj` with singleton index `PUnit`.
   - `binProdPsh F G` has explicit small presentation indexed by `PF.Idx × PG.Idx` with generators
     `prod (PF.gen j₁) (PG.gen j₂)` and product congruence relation.
2. **Exact constructive equivalence with `AxiomOfChoice0`** (zero `Classical.choice` in Part 2!):
   - Injectivity of `distribMap` holds unconditionally.
   - Surjectivity of `distribMap` for all small families is constructively equivalent to
     `AxiomOfChoice0`.
3. **Classical `I`-indexed products in `P^s(C)`**:
   - Using `Classical.choice` to choose presentations `P i` for each `F i`, we build a small
     presentation of `piPsh F` indexed by `∀ i : I, (P i).Idx` with generators
     `pi (fun i => (P i).gen (f i))`.
-/

namespace OMA.S_mo_453835_Proof

open OMA.S_mo_453835

universe u

/-! ### Part 1: Constructive Finite Products in `P^s(C)` -/

section Part1Finite

private def termPresentation (C : LocSmallCat.{u}) (FP : HasFinProds C) :
    SmallPresentation (termPsh C) where
  Idx := PUnit
  gen _ := FP.one
  rel _ _ := True
  rel_nat _ _ := fun _ => trivial
  toObj _ := PUnit.unit
  invObj {X} _ := Quot.mk _ ⟨PUnit.unit, FP.toOne X⟩
  left_inv {X} q := by
    induction q using Quot.ind with
    | _ a =>
      exact Quot.sound trivial
  right_inv _ := rfl
  toObj_nat _ _ := rfl

private def binProdPresentation {C : LocSmallCat.{u}} (FP : HasFinProds C)
    {F G : Presheaf C} (PF : SmallPresentation F) (PG : SmallPresentation G) :
    SmallPresentation (binProdPsh F G) where
  Idx := PF.Idx × PG.Idx
  gen p := FP.prod (PF.gen p.1) (PG.gen p.2)
  rel {X} a b :=
    Quot.mk (@PF.rel X) ⟨a.1.1, C.comp a.2 (FP.fst (PF.gen a.1.1) (PG.gen a.1.2))⟩ =
      Quot.mk (@PF.rel X) ⟨b.1.1, C.comp b.2 (FP.fst (PF.gen b.1.1) (PG.gen b.1.2))⟩ ∧
    Quot.mk (@PG.rel X) ⟨a.1.2, C.comp a.2 (FP.snd (PF.gen a.1.1) (PG.gen a.1.2))⟩ =
      Quot.mk (@PG.rel X) ⟨b.1.2, C.comp b.2 (FP.snd (PF.gen b.1.1) (PG.gen b.1.2))⟩
  rel_nat {X Y} f a b hab := by
    have h1 : PF.toObj (Quot.mk (@PF.rel Y) ⟨a.1.1, C.comp a.2 (FP.fst _ _)⟩) =
        PF.toObj (Quot.mk (@PF.rel Y) ⟨b.1.1, C.comp b.2 (FP.fst _ _)⟩) :=
      congrArg PF.toObj hab.1
    have h2 : PG.toObj (Quot.mk (@PG.rel Y) ⟨a.1.2, C.comp a.2 (FP.snd _ _)⟩) =
        PG.toObj (Quot.mk (@PG.rel Y) ⟨b.1.2, C.comp b.2 (FP.snd _ _)⟩) :=
      congrArg PG.toObj hab.2
    constructor
    · have hf := congrArg (fun x => PF.invObj (F.map f x)) h1
      rw [PF.toObj_nat, PF.toObj_nat, PF.left_inv, PF.left_inv] at hf
      dsimp only at hf ⊢
      rw [C.assoc, C.assoc]
      exact hf
    · have hg := congrArg (fun x => PG.invObj (G.map f x)) h2
      rw [PG.toObj_nat, PG.toObj_nat, PG.left_inv, PG.left_inv] at hg
      dsimp only at hg ⊢
      rw [C.assoc, C.assoc]
      exact hg
  toObj {X} :=
    Quot.lift
      (fun a =>
        (PF.toObj (Quot.mk (@PF.rel X) ⟨a.1.1, C.comp a.2 (FP.fst _ _)⟩),
         PG.toObj (Quot.mk (@PG.rel X) ⟨a.1.2, C.comp a.2 (FP.snd _ _)⟩)))
      (fun _ _ h => Prod.ext (congrArg PF.toObj h.1) (congrArg PG.toObj h.2))
  invObj {X} p :=
    Quot.lift₂
      (fun a b =>
        Quot.mk _ ⟨(a.1, b.1), FP.pair a.2 b.2⟩)
      (fun a b₁ b₂ hb => by
        apply Quot.sound
        constructor
        · rw [FP.pair_fst, FP.pair_fst]
        · rw [FP.pair_snd, FP.pair_snd]
          exact Quot.sound hb)
      (fun a₁ a₂ b ha => by
        apply Quot.sound
        constructor
        · rw [FP.pair_fst, FP.pair_fst]
          exact Quot.sound ha
        · rw [FP.pair_snd, FP.pair_snd])
      (PF.invObj p.1) (PG.invObj p.2)
  left_inv {X} q := by
    induction q using Quot.ind with
    | _ a =>
      have hL : PF.invObj (PF.toObj (Quot.mk (@PF.rel X) ⟨a.1.1, C.comp a.2 (FP.fst _ _)⟩)) =
          Quot.mk (@PF.rel X) ⟨a.1.1, C.comp a.2 (FP.fst _ _)⟩ := PF.left_inv _
      have hR : PG.invObj (PG.toObj (Quot.mk (@PG.rel X) ⟨a.1.2, C.comp a.2 (FP.snd _ _)⟩)) =
          Quot.mk (@PG.rel X) ⟨a.1.2, C.comp a.2 (FP.snd _ _)⟩ := PG.left_inv _
      dsimp only
      rw [hL, hR]
      change Quot.mk _ ⟨(a.1.1, a.1.2), FP.pair (C.comp a.2 (FP.fst _ _)) (C.comp a.2 (FP.snd _ _))⟩ =
        Quot.mk _ a
      rw [FP.pair_uniq a.2]
  right_inv {X} p := by
    rcases p with ⟨x, y⟩
    have hx := PF.right_inv x
    have hy := PG.right_inv y
    generalize hqx : PF.invObj x = qx at hx ⊢
    generalize hqy : PG.invObj y = qy at hy ⊢
    induction qx using Quot.ind with
    | _ a =>
      induction qy using Quot.ind with
      | _ b =>
        change (PF.toObj (Quot.mk (@PF.rel X) ⟨a.1, C.comp (FP.pair a.2 b.2) (FP.fst _ _)⟩),
          PG.toObj (Quot.mk (@PG.rel X) ⟨b.1, C.comp (FP.pair a.2 b.2) (FP.snd _ _)⟩)) = (x, y)
        rw [FP.pair_fst, FP.pair_snd, hx, hy]
  toObj_nat {X Y} f a := by
    dsimp only [binProdPsh]
    rw [PF.toObj_nat, PG.toObj_nat, C.assoc, C.assoc]

theorem part1_fin_prods (C : LocSmallCat.{u}) (FP : HasFinProds C) :
    IsSmallPresheaf (termPsh C) ∧
    ∀ (F G : Presheaf C), IsSmallPresheaf F → IsSmallPresheaf G →
      IsSmallPresheaf (binProdPsh F G) :=
  ⟨⟨termPresentation C FP⟩,
   fun _ _ ⟨PF⟩ ⟨PG⟩ => ⟨binProdPresentation FP PF PG⟩⟩

end Part1Finite

/-! ### Part 2: Exact Constructive Equivalence with `AxiomOfChoice0` -/

theorem part2_distrib_inj {I : Type 0} {J : I → Type 0} {A : ∀ i, J i → Type 0} :
    Function.Injective (@distribMap I J A) := by
  intro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ h
  have hf : f₁ = f₂ := funext fun i => congrArg Sigma.fst (congrFun h i)
  subst hf
  have hg : g₁ = g₂ := funext fun i => by
    have hi := congrFun h i
    injection hi
  subst hg
  rfl

theorem part2_distrib_surj_iff_ac :
    (∀ (I : Type 0) (J : I → Type 0) (A : ∀ i, J i → Type 0),
      Function.Surjective (@distribMap I J A)) ↔ AxiomOfChoice0 := by
  constructor
  · intro _ I J hNonempty
    exact ⟨fun i => Classical.choice (hNonempty i)⟩
  · intro _ I J A s
    exact ⟨⟨fun i => (s i).1, fun i => (s i).2⟩, rfl⟩

/-! ### Part 3: Classical `I`-Indexed Products in `P^s(C)` -/

section Part3Infinite

private noncomputable def piPresentation {C : LocSmallCat.{u}} {I : Type 0} (PI : HasIdxProds C I)
    {F : I → Presheaf C} (P : ∀ i : I, SmallPresentation (F i)) :
    SmallPresentation (piPsh F) where
  Idx := ∀ i : I, (P i).Idx
  gen f := PI.pi (fun i => (P i).gen (f i))
  rel {X} a b :=
    ∀ i : I,
      Quot.mk (@(P i).rel X) ⟨a.1 i, C.comp a.2 (PI.proj (fun k => (P k).gen (a.1 k)) i)⟩ =
      Quot.mk (@(P i).rel X) ⟨b.1 i, C.comp b.2 (PI.proj (fun k => (P k).gen (b.1 k)) i)⟩
  rel_nat {X Y} f a b hab i := by
    have hi : (P i).toObj (Quot.mk (@(P i).rel Y) ⟨a.1 i, C.comp a.2 (PI.proj _ i)⟩) =
        (P i).toObj (Quot.mk (@(P i).rel Y) ⟨b.1 i, C.comp b.2 (PI.proj _ i)⟩) :=
      congrArg (P i).toObj (hab i)
    have hf := congrArg (fun x => (P i).invObj ((F i).map f x)) hi
    rw [(P i).toObj_nat, (P i).toObj_nat, (P i).left_inv, (P i).left_inv] at hf
    dsimp only at hf ⊢
    rw [C.assoc, C.assoc]
    exact hf
  toObj {X} :=
    Quot.lift
      (fun a i => (P i).toObj (Quot.mk (@(P i).rel X) ⟨a.1 i, C.comp a.2 (PI.proj _ i)⟩))
      (fun _ _ h => funext fun i => congrArg (P i).toObj (h i))
  invObj {X} x :=
    let rep : ∀ i : I, Σ j : (P i).Idx, C.Hom X ((P i).gen j) :=
      fun i => Classical.choose (Quot.exists_rep ((P i).invObj (x i)))
    Quot.mk _ ⟨fun i => (rep i).1, PI.tuple (fun i => (rep i).2)⟩
  left_inv {X} q := by
    induction q using Quot.ind with
    | _ a =>
      apply Quot.sound
      intro i
      rw [PI.tuple_proj]
      dsimp only
      have heta : ∀ (p : Σ j : (P i).Idx, C.Hom X ((P i).gen j)),
          (⟨p.1, p.2⟩ : Σ j : (P i).Idx, C.Hom X ((P i).gen j)) = p :=
        fun ⟨_, _⟩ => rfl
      rw [heta, Classical.choose_spec (Quot.exists_rep _), (P i).left_inv]
  right_inv {X} x := by
    funext i
    dsimp only
    rw [PI.tuple_proj]
    have hspec : Quot.mk (@(P i).rel X)
        (Classical.choose (Quot.exists_rep ((P i).invObj (x i)))) = (P i).invObj (x i) :=
      Classical.choose_spec (Quot.exists_rep _)
    rw [hspec, (P i).right_inv]
  toObj_nat {X Y} f a := by
    funext i
    dsimp only [piPsh]
    rw [(P i).toObj_nat, C.assoc]

theorem part3_idx_prods (C : LocSmallCat.{u}) (I : Type 0) (PI : HasIdxProds C I)
    (F : I → Presheaf C) (hF : ∀ i : I, IsSmallPresheaf (F i)) :
    IsSmallPresheaf (piPsh F) :=
  ⟨piPresentation PI (fun i => Classical.choice (hF i))⟩

end Part3Infinite

end OMA.S_mo_453835_Proof

theorem OMA.solution : type_of% @OMA.S_mo_453835.main :=
  ⟨OMA.S_mo_453835_Proof.part1_fin_prods,
   ⟨fun {_ _ _} => OMA.S_mo_453835_Proof.part2_distrib_inj, OMA.S_mo_453835_Proof.part2_distrib_surj_iff_ac⟩,
   OMA.S_mo_453835_Proof.part3_idx_prods⟩
