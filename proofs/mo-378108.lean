import OMAStatements.S_mo_378108
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Proof of MO-378108: Absolute Galois Groupoid in NBG Set Theory

We prove `OMA.S_mo_378108.main`, establishing for every field `K : Type u`:
1. Both `sepClosureCarriers K` and `algClosureCarriers K` are genuine proper classes in
   `Class.{u}`, and neither `SepClosureObj K` nor `AlgClosureObj K` is `Small.{u}`.
2. Both large groupoids are nonempty, connected, essentially `u`-small, and equivalent to
   `SingleObj (L ≃ₐ[K] L)` for every basepoint `L`.
3. Conjugation isomorphisms `conjAut φ` and `conjAut ψ` between automorphism groups differ
   by an inner automorphism of `Aut_K(B)`.
-/

namespace OMA.P_mo_378108

open OMA.S_mo_378108
open CategoryTheory

universe u

/-- `ZFSet.{u}` is not `u`-small (Russell's paradox via `ZFSet.range`). -/
private lemma not_small_zfset : ¬ Small.{u} ZFSet.{u} := by
  intro h
  have : Small.{u} ZFSet.{u} := h
  have hmem : ZFSet.range (id : ZFSet.{u} → ZFSet.{u}) ∈
      ZFSet.range (id : ZFSet.{u} → ZFSet.{u}) :=
    ZFSet.mem_range.mpr ⟨ZFSet.range (id : ZFSet.{u} → ZFSet.{u}), rfl⟩
  exact ZFSet.mem_irrefl _ hmem

/-- Transport a `Field` and `Algebra K` structure across a bijection `e : α ≃ β`, returning
the resulting `K`-algebra equivalence. -/
private noncomputable def transferFieldAlg {K : Type u} [Field K]
    {α : Type (u + 1)} {β : Type*} [Field β] [Algebra K β] (e : α ≃ β) :
    Σ' (_ : Field α) (_ : Algebra K α), α ≃ₐ[K] β :=
  letI fα : Field α := e.field
  let fEquiv : α ≃+* β :=
    { toEquiv := e
      map_mul' := fun a b => e.apply_symm_apply (e a * e b)
      map_add' := fun a b => e.apply_symm_apply (e a + e b) }
  letI aα : Algebra K α := RingHom.toAlgebra (fEquiv.symm.toRingHom.comp (algebraMap K β))
  let aEquiv : α ≃ₐ[K] β :=
    { fEquiv with
      commutes' := fun r => by
        change e (e.symm (algebraMap K β r)) = algebraMap K β r
        exact e.apply_symm_apply _ }
  ⟨fα, aα, aEquiv⟩

/-- Transport `IsSepClosure K β` backward along a `K`-algebra equivalence `α ≃ₐ[K] β`. -/
private lemma isSepClosure_of_algEquiv {K : Type u} [Field K]
    {α : Type*} {β : Type*} [Field α] [Algebra K α] [Field β] [Algebra K β]
    [IsSepClosure K β] (e : α ≃ₐ[K] β) : IsSepClosure K α := by
  have hclosed : IsSepClosed α := by
    have : IsSepClosed β := IsSepClosure.sep_closed K
    refine IsSepClosed.of_exists_root α fun p _ hirr hsep => ?_
    have hdeg : (p.map e.toRingHom).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective e.injective]
      exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    have hsep' : (p.map e.toRingHom).Separable := hsep.map
    obtain ⟨y, hy⟩ := IsSepClosed.exists_root (p.map e.toRingHom) hdeg hsep'
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    rw [map_zero]
    change e.toRingHom (Polynomial.eval (e.symm y) p) = 0
    rw [← Polynomial.eval_map_apply, show e.toRingHom (e.symm y) = y from e.apply_symm_apply y]
    exact hy
  have hsep : Algebra.IsSeparable K α := by
    refine ⟨fun x => ?_⟩
    have hx : (minpoly K (e x)).Separable := Algebra.IsSeparable.isSeparable K (e x)
    change (minpoly K x).Separable
    rw [← minpoly.algEquiv_eq e x]
    exact hx
  exact ⟨hclosed, hsep⟩

/-- Transport `IsAlgClosure K β` backward along a `K`-algebra equivalence `α ≃ₐ[K] β`. -/
private lemma isAlgClosure_of_algEquiv {K : Type u} [Field K]
    {α : Type*} {β : Type*} [Field α] [Algebra K α] [Field β] [Algebra K β]
    [IsAlgClosure K β] (e : α ≃ₐ[K] β) : IsAlgClosure K α := by
  have hclosed : IsAlgClosed α := by
    have : IsAlgClosed β := IsAlgClosure.isAlgClosed K
    refine IsAlgClosed.of_exists_root α fun p _ hirr => ?_
    have hdeg : (p.map e.toRingHom).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective e.injective]
      exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (p.map e.toRingHom) hdeg
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    rw [map_zero]
    change e.toRingHom (Polynomial.eval (e.symm y) p) = 0
    rw [← Polynomial.eval_map_apply, show e.toRingHom (e.symm y) = y from e.apply_symm_apply y]
    exact hy
  have halg : Algebra.IsAlgebraic K α := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic K (e x) := Algebra.IsAlgebraic.isAlgebraic (e x)
    obtain ⟨p, hp0, hpeval⟩ := hx
    refine ⟨p, hp0, ?_⟩
    apply e.injective
    rw [map_zero]
    change e.toAlgHom ((Polynomial.aeval x) p) = 0
    rw [← Polynomial.aeval_algHom_apply e.toAlgHom x p]
    exact hpeval
  exact ⟨hclosed, halg⟩

/-- Every `Type u` is in bijection with a ZFC set `s : ZFSet.{u}`. -/
private lemma exists_zfset_equiv (L : Type u) :
    ∃ s : ZFSet.{u}, Nonempty (↥s ≃ L) := by
  let o : Ordinal.{u} := (Cardinal.mk L).ord
  refine ⟨o.toZFSet, ?_⟩
  have hcard : Cardinal.mk ↥(o.toZFSet) = Cardinal.lift.{u + 1} (Cardinal.mk L) := by
    rw [ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet, Cardinal.card_ord]
  have hcard' : Cardinal.mk ↥(o.toZFSet) = Cardinal.mk (ULift.{u + 1} L) := by
    rw [hcard, Cardinal.mk_uLift]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard'
  exact ⟨e.trans Equiv.ulift⟩

/-- Bijection between `↥(ZFSet.prod {x} s)` and `↥s` for any `x s : ZFSet.{u}`. -/
private noncomputable def prodSingletonEquiv (x s : ZFSet.{u}) :
    ↥(ZFSet.prod {x} s) ≃ ↥s where
  toFun z :=
    let h := ZFSet.mem_prod.mp z.2
    ⟨Classical.choose (Classical.choose_spec h).2,
      (Classical.choose_spec (Classical.choose_spec h).2).1⟩
  invFun y := ⟨ZFSet.pair x y.1, ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, y.2⟩⟩
  left_inv z := by
    apply Subtype.ext
    have h := ZFSet.mem_prod.mp z.2
    have ha : Classical.choose h = x := ZFSet.mem_singleton.mp (Classical.choose_spec h).1
    have hspec := Classical.choose_spec (Classical.choose_spec h).2
    change ZFSet.pair x (Classical.choose (Classical.choose_spec h).2) = z.1
    exact (congrArg (fun a => ZFSet.pair a _) ha.symm).trans hspec.2.symm
  right_inv y := by
    apply Subtype.ext
    have hz : ZFSet.pair x y.1 ∈ ZFSet.prod {x} s :=
      ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, y.2⟩
    have h := ZFSet.mem_prod.mp hz
    have hspec := Classical.choose_spec (Classical.choose_spec h).2
    exact (ZFSet.pair_inj.mp hspec.2.symm).2

/-- Tagging a nonempty ZFC set `s` by `x ↦ ZFSet.prod {x} s` is injective in `x`. -/
private lemma prod_singleton_injective {s : ZFSet.{u}} (hs : Nonempty ↥s) :
    Function.Injective (fun x : ZFSet.{u} => ZFSet.prod {x} s) := by
  intro x₁ x₂ heq
  dsimp only at heq
  obtain ⟨⟨y₀, hy₀⟩⟩ := hs
  have hmem : ZFSet.pair x₁ y₀ ∈ ZFSet.prod {x₂} s := by
    rw [← heq]
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hy₀⟩
  obtain ⟨a, ha, b, _, hpair⟩ := ZFSet.mem_prod.mp hmem
  rw [ZFSet.mem_singleton] at ha
  exact (ZFSet.pair_inj.mp hpair).1.trans ha

/-- Existence of a ZFC-set-realized separable closure of `K`. -/
private lemma nonempty_sepClosureObj (K : Type u) [Field K] :
    Nonempty (SepClosureObj K) := by
  obtain ⟨s, ⟨e⟩⟩ := exists_zfset_equiv (SeparableClosure K)
  obtain ⟨fα, aα, aEquiv⟩ := transferFieldAlg (K := K) e
  let : Field ↥s := fα
  let : Algebra K ↥s := aα
  have hsep : IsSepClosure K ↥s := isSepClosure_of_algEquiv aEquiv
  exact ⟨⟨⟨s, fα, aα⟩, hsep⟩⟩

/-- Existence of a ZFC-set-realized algebraic closure of `K`. -/
private lemma nonempty_algClosureObj (K : Type u) [Field K] :
    Nonempty (AlgClosureObj K) := by
  obtain ⟨s, ⟨e⟩⟩ := exists_zfset_equiv (AlgebraicClosure K)
  obtain ⟨fα, aα, aEquiv⟩ := transferFieldAlg (K := K) e
  let : Field ↥s := fα
  let : Algebra K ↥s := aα
  have halg : IsAlgClosure K ↥s := isAlgClosure_of_algEquiv aEquiv
  exact ⟨⟨⟨s, fα, aα⟩, halg⟩⟩

/-- Tagging a `SepClosureObj K` by `x : ZFSet.{u}` produces another `SepClosureObj K`
with underlying carrier `ZFSet.prod {x} A.1.1`. -/
private noncomputable def tagSepClosureObj {K : Type u} [Field K]
    (A : SepClosureObj K) (x : ZFSet.{u}) : SepClosureObj K :=
  letI : Field A.1.1 := A.1.2.1
  letI : Algebra K A.1.1 := A.1.2.2
  haveI : IsSepClosure K A.1.1 := A.2
  let tr := transferFieldAlg (K := K) (prodSingletonEquiv x A.1.1)
  letI : Field ↥(ZFSet.prod {x} A.1.1) := tr.1
  letI : Algebra K ↥(ZFSet.prod {x} A.1.1) := tr.2.1
  ⟨⟨ZFSet.prod {x} A.1.1, tr.1, tr.2.1⟩, isSepClosure_of_algEquiv tr.2.2⟩

/-- Tagging an `AlgClosureObj K` by `x : ZFSet.{u}` produces another `AlgClosureObj K`
with underlying carrier `ZFSet.prod {x} A.1.1`. -/
private noncomputable def tagAlgClosureObj {K : Type u} [Field K]
    (A : AlgClosureObj K) (x : ZFSet.{u}) : AlgClosureObj K :=
  letI : Field A.1.1 := A.1.2.1
  letI : Algebra K A.1.1 := A.1.2.2
  haveI : IsAlgClosure K A.1.1 := A.2
  let tr := transferFieldAlg (K := K) (prodSingletonEquiv x A.1.1)
  letI : Field ↥(ZFSet.prod {x} A.1.1) := tr.1
  letI : Algebra K ↥(ZFSet.prod {x} A.1.1) := tr.2.1
  ⟨⟨ZFSet.prod {x} A.1.1, tr.1, tr.2.1⟩, isAlgClosure_of_algEquiv tr.2.2⟩

/-- `sepClosureCarriers K` is a proper class (not equal to any set in `ZFSet.{u}`),
and `SepClosureObj K` is not `Small.{u}`. -/
private lemma sepClosure_proper_class (K : Type u) [Field K] :
    (¬ ∃ S : ZFSet.{u}, ∀ s : ZFSet.{u}, sepClosureCarriers K s ↔ s ∈ S) ∧
    (¬ Small.{u} (SepClosureObj K)) := by
  obtain ⟨A⟩ := nonempty_sepClosureObj K
  have hne : Nonempty ↥A.1.1 := by
    let : Field A.1.1 := A.1.2.1
    exact ⟨0⟩
  have hinj_s : Function.Injective (fun x : ZFSet.{u} => ZFSet.prod {x} A.1.1) :=
    prod_singleton_injective hne
  have hinj_obj : Function.Injective (tagSepClosureObj A) := by
    intro x₁ x₂ h
    exact hinj_s (congrArg (fun B : SepClosureObj K => B.1.1) h)
  constructor
  · rintro ⟨S, hS⟩
    have hmem : ∀ x : ZFSet.{u}, ZFSet.prod {x} A.1.1 ∈ S := fun x => by
      rw [← hS]
      let B := tagSepClosureObj A x
      exact ⟨B.1.2.1, B.1.2.2, B.2⟩
    let f : ZFSet.{u} → ↥S := fun x => ⟨ZFSet.prod {x} A.1.1, hmem x⟩
    have hf : Function.Injective f := fun x₁ x₂ h => hinj_s (congrArg Subtype.val h)
    exact not_small_zfset (small_of_injective hf)
  · intro hsmall
    have : Small.{u} (SepClosureObj K) := hsmall
    exact not_small_zfset (small_of_injective hinj_obj)

/-- `algClosureCarriers K` is a proper class (not equal to any set in `ZFSet.{u}`),
and `AlgClosureObj K` is not `Small.{u}`. -/
private lemma algClosure_proper_class (K : Type u) [Field K] :
    (¬ ∃ S : ZFSet.{u}, ∀ s : ZFSet.{u}, algClosureCarriers K s ↔ s ∈ S) ∧
    (¬ Small.{u} (AlgClosureObj K)) := by
  obtain ⟨A⟩ := nonempty_algClosureObj K
  have hne : Nonempty ↥A.1.1 := by
    let : Field A.1.1 := A.1.2.1
    exact ⟨0⟩
  have hinj_s : Function.Injective (fun x : ZFSet.{u} => ZFSet.prod {x} A.1.1) :=
    prod_singleton_injective hne
  have hinj_obj : Function.Injective (tagAlgClosureObj A) := by
    intro x₁ x₂ h
    exact hinj_s (congrArg (fun B : AlgClosureObj K => B.1.1) h)
  constructor
  · rintro ⟨S, hS⟩
    have hmem : ∀ x : ZFSet.{u}, ZFSet.prod {x} A.1.1 ∈ S := fun x => by
      rw [← hS]
      let B := tagAlgClosureObj A x
      exact ⟨B.1.2.1, B.1.2.2, B.2⟩
    let f : ZFSet.{u} → ↥S := fun x => ⟨ZFSet.prod {x} A.1.1, hmem x⟩
    have hf : Function.Injective f := fun x₁ x₂ h => hinj_s (congrArg Subtype.val h)
    exact not_small_zfset (small_of_injective hf)
  · intro hsmall
    have : Small.{u} (AlgClosureObj K) := hsmall
    exact not_small_zfset (small_of_injective hinj_obj)

/-- Any connected groupoid is categorically equivalent to `SingleObj G` for any basepoint `L`
whose endomorphism monoid is anti-isomorphic (via `SingleObj`'s reversed composition) to `G`. -/
private noncomputable def groupoidEquivSingleObj
    {C : Type (u + 1)} [Groupoid.{u + 1, u + 1} C]
    (hconn : ∀ A B : C, Nonempty (A ⟶ B))
    (L : C) {G : Type (u + 1)} [Group G]
    (toG : (L ⟶ L) → G) (fromG : G → (L ⟶ L))
    (hleft : ∀ f, fromG (toG f) = f)
    (hright : ∀ g, toG (fromG g) = g)
    (hone : toG (𝟙 L) = 1)
    (hcomp : ∀ f₁ f₂ : L ⟶ L, toG (f₁ ≫ f₂) = toG f₂ * toG f₁) :
    Equivalence C (SingleObj G) := by
  classical
  let c : ∀ A : C, L ⟶ A := fun A =>
    if h : A = L then eqToHom h.symm else Classical.choice (hconn L A)
  have hcL : c L = 𝟙 L := by simp [c]
  have hfrom_one : fromG 1 = 𝟙 L := by rw [← hone, hleft]
  have hfrom_mul : ∀ g₁ g₂ : G, fromG (g₂ * g₁) = fromG g₁ ≫ fromG g₂ := by
    intro g₁ g₂
    calc fromG (g₂ * g₁)
        = fromG (toG (fromG g₂) * toG (fromG g₁)) := by rw [hright, hright]
      _ = fromG (toG (fromG g₁ ≫ fromG g₂)) := by rw [hcomp]
      _ = fromG g₁ ≫ fromG g₂ := hleft _
  let F : C ⥤ SingleObj G :=
    { obj := fun _ => SingleObj.star G
      map := fun {A B} f => toG (c A ≫ f ≫ Groupoid.inv (c B))
      map_id := fun A => by
        simp only [Category.id_comp, Groupoid.comp_inv]
        exact hone
      map_comp := fun {A B C'} f g => by
        change toG (c A ≫ (f ≫ g) ≫ Groupoid.inv (c C')) =
          toG (c B ≫ g ≫ Groupoid.inv (c C')) * toG (c A ≫ f ≫ Groupoid.inv (c B))
        rw [← hcomp]
        congr 1
        simp only [Category.assoc, Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc] }
  let H : SingleObj G ⥤ C :=
    { obj := fun _ => L
      map := fun g => fromG g
      map_id := fun _ => hfrom_one
      map_comp := fun g₁ g₂ => hfrom_mul g₁ g₂ }
  let unitIso : 𝟭 C ≅ F ⋙ H :=
    NatIso.ofComponents
      (fun A =>
        { hom := Groupoid.inv (c A)
          inv := c A
          hom_inv_id := Groupoid.inv_comp (c A)
          inv_hom_id := Groupoid.comp_inv (c A) })
      (fun {A B} f => by
        simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map, F, H,
          hleft, Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc])
  let counitIso : H ⋙ F ≅ 𝟭 (SingleObj G) :=
    NatIso.ofComponents
      (fun _ => Iso.refl (SingleObj.star G))
      (fun g => by
        change 1 * toG (c L ≫ fromG g ≫ Groupoid.inv (c L)) = g * 1
        simp only [hcL, Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp, Category.comp_id,
          one_mul, mul_one, hright])
  exact
    { functor := F
      inverse := H
      unitIso := unitIso
      counitIso := counitIso
      functor_unitIso_comp := fun A => by
        change 1 * toG (c A ≫ Groupoid.inv (c A) ≫ Groupoid.inv (c L)) = 1
        simp only [hcL, Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id,
          IsIso.hom_inv_id, hone, one_mul] }

/-- Any category equivalent to `SingleObj G` with `Small.{u} G` is `EssentiallySmall.{u}`. -/
private lemma essentiallySmall_of_equiv_singleObj
    {C : Type (u + 1)} [Category.{u + 1} C] {G : Type (u + 1)} [Group G] [Small.{u} G]
    (E1 : Equivalence C (SingleObj G)) : EssentiallySmall.{u} C := by
  let : Group (Shrink.{u} G) := (equivShrink G).symm.group
  let e : G ≃* Shrink.{u} G :=
    { toEquiv := equivShrink G
      map_mul' := fun a b => by
        change equivShrink G (a * b) =
          equivShrink G ((equivShrink G).symm (equivShrink G a) *
            (equivShrink G).symm (equivShrink G b))
        simp }
  let : SmallCategory PUnit.{u + 1} :=
    { Hom := fun _ _ => Shrink.{u} G
      id := fun _ => (1 : Shrink.{u} G)
      comp := fun f g => g * f
      id_comp := fun f => mul_one f
      comp_id := fun f => one_mul f
      assoc := fun f g h => (mul_assoc h g f).symm }
  let F : SingleObj G ⥤ PUnit.{u + 1} :=
    { obj := fun _ => PUnit.unit
      map := fun g => e g
      map_id := fun _ => e.map_one
      map_comp := fun g₁ g₂ => e.map_mul g₂ g₁ }
  let H : PUnit.{u + 1} ⥤ SingleObj G :=
    { obj := fun _ => SingleObj.star G
      map := fun g => e.symm g
      map_id := fun _ => e.symm.map_one
      map_comp := fun g₁ g₂ => e.symm.map_mul g₂ g₁ }
  let E2 : Equivalence (SingleObj G) PUnit.{u + 1} :=
    { functor := F
      inverse := H
      unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun g => by
        change (1 : G) * g = e.symm (e g) * 1
        simp)
      counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun g => by
        change (1 : Shrink.{u} G) * e (e.symm g) = g * 1
        simp)
      functor_unitIso_comp := fun _ => by
        change (1 : Shrink.{u} G) * e 1 = 1
        simp }
  exact EssentiallySmall.mk' (E1.trans E2)

/-- `↥s ≃ₐ[K] ↥s` is `u`-small for any ZFC-set-realized field `s : ZFSet.{u}`. -/
private lemma small_algEquiv_zfset {K : Type u} [Field K] (s : ZFSet.{u})
    [Field ↥s] [Algebra K ↥s] : Small.{u} (↥s ≃ₐ[K] ↥s) :=
  small_of_injective (f := fun (e : ↥s ≃ₐ[K] ↥s) => (e : ↥s → ↥s)) DFunLike.coe_injective

/-- Connectedness, essential smallness, and equivalence to `SingleObj (Aut_K(L))` for
`SepClosureObj K`. -/
private lemma sepClosure_groupoid_props (K : Type u) [Field K] :
    (∀ A B : SepClosureObj K, Nonempty (A ⟶ B)) ∧
    CategoryTheory.EssentiallySmall.{u} (SepClosureObj K) ∧
    (∀ L : SepClosureObj K,
      letI : Field L.1.1 := L.1.2.1
      letI : Algebra K L.1.1 := L.1.2.2
      Nonempty (CategoryTheory.Equivalence (SepClosureObj K)
        (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1)))) := by
  have hconn : ∀ A B : SepClosureObj K, Nonempty (A ⟶ B) := fun A B => by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    have : IsSepClosure K A.1.1 := A.2
    have : IsSepClosure K B.1.1 := B.2
    exact ⟨IsSepClosure.equiv K A.1.1 B.1.1⟩
  have hequiv : ∀ L : SepClosureObj K,
      letI : Field L.1.1 := L.1.2.1
      letI : Algebra K L.1.1 := L.1.2.2
      Nonempty (CategoryTheory.Equivalence (SepClosureObj K)
        (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1))) := fun L => by
    let : Field L.1.1 := L.1.2.1
    let : Algebra K L.1.1 := L.1.2.2
    exact ⟨groupoidEquivSingleObj hconn L id id (fun _ => rfl) (fun _ => rfl) rfl
      (fun _ _ => rfl)⟩
  have hess : CategoryTheory.EssentiallySmall.{u} (SepClosureObj K) := by
    obtain ⟨L⟩ := nonempty_sepClosureObj K
    let : Field L.1.1 := L.1.2.1
    let : Algebra K L.1.1 := L.1.2.2
    have : Small.{u} (L.1.1 ≃ₐ[K] L.1.1) := small_algEquiv_zfset L.1.1
    obtain ⟨E1⟩ := hequiv L
    exact essentiallySmall_of_equiv_singleObj E1
  exact ⟨hconn, hess, hequiv⟩

/-- Connectedness, essential smallness, and equivalence to `SingleObj (Aut_K(L))` for
`AlgClosureObj K`. -/
private lemma algClosure_groupoid_props (K : Type u) [Field K] :
    (∀ A B : AlgClosureObj K, Nonempty (A ⟶ B)) ∧
    CategoryTheory.EssentiallySmall.{u} (AlgClosureObj K) ∧
    (∀ L : AlgClosureObj K,
      letI : Field L.1.1 := L.1.2.1
      letI : Algebra K L.1.1 := L.1.2.2
      Nonempty (CategoryTheory.Equivalence (AlgClosureObj K)
        (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1)))) := by
  have hconn : ∀ A B : AlgClosureObj K, Nonempty (A ⟶ B) := fun A B => by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    have : IsAlgClosure K A.1.1 := A.2
    have : IsAlgClosure K B.1.1 := B.2
    exact ⟨IsAlgClosure.equiv K A.1.1 B.1.1⟩
  have hequiv : ∀ L : AlgClosureObj K,
      letI : Field L.1.1 := L.1.2.1
      letI : Algebra K L.1.1 := L.1.2.2
      Nonempty (CategoryTheory.Equivalence (AlgClosureObj K)
        (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1))) := fun L => by
    let : Field L.1.1 := L.1.2.1
    let : Algebra K L.1.1 := L.1.2.2
    exact ⟨groupoidEquivSingleObj hconn L id id (fun _ => rfl) (fun _ => rfl) rfl
      (fun _ _ => rfl)⟩
  have hess : CategoryTheory.EssentiallySmall.{u} (AlgClosureObj K) := by
    obtain ⟨L⟩ := nonempty_algClosureObj K
    let : Field L.1.1 := L.1.2.1
    let : Algebra K L.1.1 := L.1.2.2
    have : Small.{u} (L.1.1 ≃ₐ[K] L.1.1) := small_algEquiv_zfset L.1.1
    obtain ⟨E1⟩ := hequiv L
    exact essentiallySmall_of_equiv_singleObj E1
  exact ⟨hconn, hess, hequiv⟩

/-- Basepoint independence: any two morphisms `φ ψ : A ⟶ B` induce conjugation isomorphisms
`Aut_K(A) ≃* Aut_K(B)` differing by an inner automorphism of `Aut_K(B)`. -/
private lemma conjAut_inner_coherence {K : Type u} [Field K]
    (A B : SepClosureObj K) (φ ψ : A ⟶ B) :
    letI : Field A.1.1 := A.1.2.1
    letI : Field B.1.1 := B.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    letI : Algebra K B.1.1 := B.1.2.2
    ∃ g : B.1.1 ≃ₐ[K] B.1.1, ∀ σ : A.1.1 ≃ₐ[K] A.1.1,
      conjAut ψ σ = g * conjAut φ σ * g⁻¹ := by
  let : Field A.1.1 := A.1.2.1
  let : Field B.1.1 := B.1.2.1
  let : Algebra K A.1.1 := A.1.2.2
  let : Algebra K B.1.1 := B.1.2.2
  let eφ : A.1.1 ≃ₐ[K] B.1.1 := φ
  let eψ : A.1.1 ≃ₐ[K] B.1.1 := ψ
  refine ⟨eφ.symm.trans eψ, fun σ => AlgEquiv.ext fun y => ?_⟩
  change eψ (σ (eψ.symm y)) = eψ (eφ.symm (eφ (σ (eφ.symm (eφ (eψ.symm y))))))
  simp

end OMA.P_mo_378108

theorem OMA.solution : type_of% @OMA.S_mo_378108.main := by
  constructor
  · intro K _
    obtain ⟨hprop, hnsmall⟩ := OMA.P_mo_378108.sepClosure_proper_class K
    obtain ⟨hconn, hess, hequiv⟩ := OMA.P_mo_378108.sepClosure_groupoid_props K
    exact ⟨hprop, hnsmall, OMA.P_mo_378108.nonempty_sepClosureObj K, hconn, hess, hequiv,
      OMA.P_mo_378108.conjAut_inner_coherence⟩
  · intro K _
    obtain ⟨hprop, hnsmall⟩ := OMA.P_mo_378108.algClosure_proper_class K
    obtain ⟨hconn, hess, hequiv⟩ := OMA.P_mo_378108.algClosure_groupoid_props K
    exact ⟨hprop, hnsmall, OMA.P_mo_378108.nonempty_algClosureObj K, hconn, hess, hequiv⟩
