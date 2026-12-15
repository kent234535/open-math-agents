import OMAStatements.S_mo_298232
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Finset.Basic

open OMA.S_mo_298232 Cardinal

namespace OMA.P_mo_298232

/-! ### Section 1: Part 1 (Special Trees vs. Antichain Decompositions & Uncountable Chains) -/

private theorem aleph0_lt_aleph1 : aleph0.{0} < aleph.{0} 1 := by
  rw [← Cardinal.aleph_zero]
  exact Cardinal.aleph_lt_aleph.mpr zero_lt_one

private theorem part1_special_iff_antichains (T : Type) [PartialOrder T] :
    IsSpecial T ↔
      ∃ A : Nat → Set T,
        (∀ t : T, ∃ n : Nat, t ∈ A n) ∧
        (∀ n : Nat, ∀ x ∈ A n, ∀ y ∈ A n, ¬ (x < y)) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun n => {t : T | f t = n}, fun t => ⟨f t, rfl⟩, fun n x hx y hy hxy => ?_⟩
    exact hf x y hxy (hx.trans hy.symm)
  · rintro ⟨A, hcov, hanti⟩
    let f : T → Nat := fun t => Classical.choose (hcov t)
    have hf_mem : ∀ t : T, t ∈ A (f t) := fun t => Classical.choose_spec (hcov t)
    refine ⟨f, fun x y hxy heq => ?_⟩
    have hy : y ∈ A (f x) := heq ▸ hf_mem y
    exact hanti (f x) x (hf_mem x) y hy hxy

private theorem part1_special_no_uncountable_chain (T : Type) [PartialOrder T] :
    IsSpecial T → ¬ HasUncountableChain T := by
  rintro ⟨f, hf⟩ ⟨C, hchain, hcard⟩
  let g : C → Nat := fun x => f x.1
  have hg_inj : Function.Injective g := by
    intro x y hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    rcases hchain x.1 x.2 y.1 y.2 with hle | hle
    · exact hf x.1 y.1 (lt_of_le_of_ne hle hne') hxy
    · exact hf y.1 x.1 (lt_of_le_of_ne hle hne'.symm) hxy.symm
  have hle_nat : #C ≤ aleph0.{0} := by
    calc #C ≤ #Nat := Cardinal.mk_le_of_injective hg_inj
      _ = aleph0.{0} := Cardinal.mk_nat
  exact not_lt_of_ge (hcard.trans hle_nat) aleph0_lt_aleph1

/-! ### Section 2: Part 2 (Existence of a Fat Special Tree of Height `ω₁`) -/

private abbrev Omega1 : Type := (aleph.{0} 1).ord.ToType

private theorem mk_init_lt_aleph1 (α : Omega1) :
    #{β : Omega1 | β < α} < aleph.{0} 1 := by
  have hlt_ord : Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop) α < (aleph.{0} 1).ord :=
    lt_of_lt_of_eq (Ordinal.typein_lt_type _ α) (Ordinal.type_toType (aleph.{0} 1).ord)
  have hcard_lt : (Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop) α).card < aleph.{0} 1 :=
    Cardinal.lt_ord.mp hlt_ord
  let emb : ULift.{1, 0} {β : Omega1 | β < α} →
      Set.Iio (Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop) α) :=
    fun x => ⟨Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop) x.down.1,
      Ordinal.typein_lt_typein _ |>.mpr x.down.2⟩
  have hemb_inj : Function.Injective emb := by
    intro x y h
    have hval : Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop) x.down.1 =
        Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop) y.down.1 :=
      congrArg Subtype.val h
    exact ULift.ext _ _ (Subtype.ext ((Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop)).injective hval))
  have hlift_le : Cardinal.lift.{1, 0} #{β : Omega1 | β < α} ≤
      Cardinal.lift.{1, 0} (Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop) α).card := by
    calc Cardinal.lift.{1, 0} #{β : Omega1 | β < α}
      _ = #(ULift.{1, 0} {β : Omega1 | β < α}) := (Cardinal.mk_uLift _).symm
      _ ≤ #(Set.Iio (Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop) α)) :=
            Cardinal.mk_le_of_injective hemb_inj
      _ = Cardinal.lift.{1, 0} (Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop) α).card :=
            Cardinal.mk_Iio_ordinal _
  exact lt_of_le_of_lt (Cardinal.lift_le.mp hlift_le) hcard_lt

private theorem mk_init_le_nat (α : Omega1) :
    #{β : Omega1 | β < α} ≤ #Nat := by
  have hsucc : aleph.{0} 1 = Order.succ aleph0.{0} := by
    rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]
  have hlt : #{β : Omega1 | β < α} < Order.succ aleph0.{0} :=
    lt_of_lt_of_eq (mk_init_lt_aleph1 α) hsucc
  exact (Order.lt_succ_iff.mp hlt).trans (le_of_eq Cardinal.mk_nat.symm)

private theorem mk_omega1 : #Omega1 = aleph.{0} 1 := by
  have htype : Ordinal.type ((· < ·) : Omega1 → Omega1 → Prop) = (aleph.{0} 1).ord :=
    Ordinal.type_toType (aleph.{0} 1).ord
  calc #Omega1 = (Ordinal.type ((· < ·) : Omega1 → Omega1 → Prop)).card :=
        (Ordinal.card_type _).symm
    _ = (aleph.{0} 1).ord.card := by rw [htype]
    _ = aleph.{0} 1 := Cardinal.card_ord (aleph.{0} 1)

private theorem mk_tail_ge_aleph1 (β : Omega1) :
    aleph.{0} 1 ≤ #{α : Omega1 | β < α} := by
  by_contra hlt
  have htail_lt : #{α : Omega1 | β < α} < aleph.{0} 1 := lt_of_not_ge hlt
  have hinit_lt : #{α : Omega1 | α < β} < aleph.{0} 1 := mk_init_lt_aleph1 β
  have hinf : aleph0.{0} ≤ aleph.{0} 1 := le_of_lt aleph0_lt_aleph1
  have hle_lt : #{α : Omega1 | α ≤ β} < aleph.{0} 1 := by
    have hsub : {α : Omega1 | α ≤ β} ⊆ {α : Omega1 | α < β} ∪ {β} := by
      intro α hα
      rcases lt_or_eq_of_le (show α ≤ β from hα) with h | rfl
      · exact Or.inl h
      · exact Or.inr rfl
    have h1 : #{α : Omega1 | α ≤ β} ≤ #{α : Omega1 | α < β} + 1 := by
      calc #{α : Omega1 | α ≤ β}
        _ ≤ #(({α : Omega1 | α < β} ∪ {β} : Set Omega1)) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #{α : Omega1 | α < β} + #({β} : Set Omega1) := Cardinal.mk_union_le _ _
        _ = #{α : Omega1 | α < β} + 1 := by rw [Cardinal.mk_singleton]
    have h1_lt : (1 : Cardinal.{0}) < aleph.{0} 1 :=
      lt_trans (Cardinal.natCast_lt_aleph0 (n := 1)) aleph0_lt_aleph1
    exact lt_of_le_of_lt h1 (Cardinal.add_lt_of_lt hinf hinit_lt h1_lt)
  have huniv : (Set.univ : Set Omega1) ⊆ {α : Omega1 | α ≤ β} ∪ {α : Omega1 | β < α} := by
    intro α _
    exact le_or_gt α β
  have htotal : #Omega1 ≤ #{α : Omega1 | α ≤ β} + #{α : Omega1 | β < α} := by
    calc #Omega1 = #(Set.univ : Set Omega1) := (Cardinal.mk_univ).symm
      _ ≤ #(({α : Omega1 | α ≤ β} ∪ {α : Omega1 | β < α} : Set Omega1)) :=
            Cardinal.mk_le_mk_of_subset huniv
      _ ≤ #{α : Omega1 | α ≤ β} + #{α : Omega1 | β < α} := Cardinal.mk_union_le _ _
  have hsum_lt : #{α : Omega1 | α ≤ β} + #{α : Omega1 | β < α} < aleph.{0} 1 :=
    Cardinal.add_lt_of_lt hinf hle_lt htail_lt
  rw [mk_omega1] at htotal
  exact not_lt_of_ge htotal hsum_lt

private abbrev FatTree : Type := {p : Omega1 × Omega1 // p.2 < p.1}

private theorem part2_fat_special_tree :
    ∃ (T : Type) (_ : PartialOrder T) (lv : T → Omega1),
      IsSetTree T ∧
      IsSpecial T ∧
      (∀ x y : T, x < y → lv x < lv y) ∧
      (∀ t : T, ∀ γ : Omega1, γ < lv t → ∃ s : T, s < t ∧ lv s = γ) ∧
      (∀ β : Omega1, aleph.{0} 1 ≤ #{t : T | lv t = β}) := by
  let po : PartialOrder FatTree :=
    { le := fun x y => x.1.1 = y.1.1 ∧ x.1.2 ≤ y.1.2
      lt := fun x y => x.1.1 = y.1.1 ∧ x.1.2 < y.1.2
      le_refl := fun _ => ⟨rfl, le_refl _⟩
      le_trans := fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, le_trans h1.2 h2.2⟩
      le_antisymm := fun _ _ h1 h2 => Subtype.ext (Prod.ext h1.1 (le_antisymm h1.2 h2.2))
      lt_iff_le_not_ge := fun _ _ =>
        ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, le_of_lt h2⟩, fun ⟨_, h3⟩ => not_le_of_gt h2 h3⟩,
         fun ⟨⟨h1, h2⟩, h3⟩ =>
           ⟨h1, lt_of_le_of_ne h2 (fun heq => h3 ⟨h1.symm, le_of_eq heq.symm⟩)⟩⟩ }
  let lv : FatTree → Omega1 := fun x => x.1.2
  refine ⟨FatTree, po, lv, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsSetTree FatTree
    intro t
    constructor
    · exact Subrelation.wf (r := InvImage (· < ·) (fun a : {s : FatTree // po.lt s t} => a.1.1.2))
        (fun {a b} (h : po.lt a.1 b.1) => h.2) (InvImage.wf _ wellFounded_lt)
    · intro a b ha hb
      have hfst : a.1.1 = b.1.1 := ha.1.trans hb.1.symm
      rcases le_total a.1.2 b.1.2 with h | h
      · exact Or.inl ⟨hfst, h⟩
      · exact Or.inr ⟨hfst.symm, h⟩
  · -- IsSpecial FatTree
    have hex_inj : ∀ α : Omega1, ∃ g : {β : Omega1 | β < α} → Nat, Function.Injective g := by
      intro α
      rcases (Cardinal.le_def _ _).mp (mk_init_le_nat α) with ⟨e⟩
      exact ⟨e, e.injective⟩
    let g : ∀ α : Omega1, {β : Omega1 | β < α} → Nat := fun α => Classical.choose (hex_inj α)
    have hg_inj : ∀ α : Omega1, Function.Injective (g α) :=
      fun α => Classical.choose_spec (hex_inj α)
    refine ⟨fun x => g x.1.1 ⟨x.1.2, x.2⟩, ?_⟩
    intro x y hxy heq
    rcases x with ⟨⟨α₁, β₁⟩, h₁⟩
    rcases y with ⟨⟨α₂, β₂⟩, h₂⟩
    rcases hxy with ⟨hα, hβ⟩
    dsimp only at hα hβ heq
    subst hα
    have hsub : (⟨β₁, h₁⟩ : {β : Omega1 | β < α₁}) = ⟨β₂, h₂⟩ := hg_inj α₁ heq
    exact ne_of_lt hβ (congrArg Subtype.val hsub)
  · -- strict level map
    intro x y hxy
    exact hxy.2
  · -- exact height (every γ < lv t is realized by a predecessor s < t)
    intro t γ hγ
    refine ⟨⟨(t.1.1, γ), lt_trans hγ t.2⟩, ⟨rfl, hγ⟩, rfl⟩
  · -- every level β has cardinality ≥ ℵ₁ (fat tree)
    intro β
    let emb : {α : Omega1 | β < α} → {t : FatTree | lv t = β} :=
      fun a => ⟨⟨(a.1, β), a.2⟩, rfl⟩
    have hemb_inj : Function.Injective emb := by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun x => x.1.1.1) h
    exact (mk_tail_ge_aleph1 β).trans (Cardinal.mk_le_of_injective hemb_inj)

/-! ### Section 3: Part 3 (Baumgartner's Finite-Approximation Poset: Density & Generic Specialization) -/

private theorem part3_density (T : Type) [PartialOrder T] [DecidableEq T]
    (p : Finset (T × Nat)) (hp : IsBaumgartnerCond p) (t : T) :
    ∃ q : Finset (T × Nat), IsBaumgartnerCond q ∧ p ⊆ q ∧ ∃ n : Nat, (t, n) ∈ q := by
  by_cases hdom : ∃ n : Nat, (t, n) ∈ p
  · exact ⟨p, hp, Finset.Subset.refl p, hdom⟩
  · let N : Nat := p.sup Prod.snd + 1
    have hN_gt : ∀ x : T, ∀ m : Nat, (x, m) ∈ p → m < N := by
      intro x m hmem
      have hle : m ≤ p.sup Prod.snd := Finset.le_sup (f := Prod.snd) hmem
      omega
    let q : Finset (T × Nat) := insert (t, N) p
    refine ⟨q, ?_, Finset.subset_insert _ _, N, Finset.mem_insert_self _ _⟩
    constructor
    · intro x n₁ n₂ h1 h2
      rcases Finset.mem_insert.mp h1 with h1' | h1' <;>
        rcases Finset.mem_insert.mp h2 with h2' | h2'
      · have he1 : n₁ = N := congrArg Prod.snd h1'
        have he2 : n₂ = N := congrArg Prod.snd h2'
        exact he1.trans he2.symm
      · have hx : x = t := congrArg Prod.fst h1'
        exact absurd ⟨n₂, hx ▸ h2'⟩ hdom
      · have hx : x = t := congrArg Prod.fst h2'
        exact absurd ⟨n₁, hx ▸ h1'⟩ hdom
      · exact hp.1 x n₁ n₂ h1' h2'
    · intro x y n h1 h2 hxy
      rcases Finset.mem_insert.mp h1 with h1' | h1' <;>
        rcases Finset.mem_insert.mp h2 with h2' | h2'
      · have hx : x = t := congrArg Prod.fst h1'
        have hy : y = t := congrArg Prod.fst h2'
        rw [hx, hy] at hxy
        exact lt_irrefl t hxy
      · have hn : n = N := congrArg Prod.snd h1'
        have hlt : n < N := hN_gt y n h2'
        omega
      · have hn : n = N := congrArg Prod.snd h2'
        have hlt : n < N := hN_gt x n h1'
        omega
      · exact hp.2 x y n h1' h2' hxy

private theorem part3_generic (T : Type) [PartialOrder T] [DecidableEq T]
    (G : Set (Finset (T × Nat)))
    (hcompat : ∀ p ∈ G, ∀ q ∈ G, IsBaumgartnerCond (p ∪ q))
    (hdense : ∀ t : T, ∃ p ∈ G, ∃ n : Nat, (t, n) ∈ p) :
    IsSpecial T := by
  let pOf : T → Finset (T × Nat) := fun t => Classical.choose (hdense t)
  have hp_mem : ∀ t : T, pOf t ∈ G := fun t => (Classical.choose_spec (hdense t)).1
  have hn_ex : ∀ t : T, ∃ n : Nat, (t, n) ∈ pOf t := fun t => (Classical.choose_spec (hdense t)).2
  let f : T → Nat := fun t => Classical.choose (hn_ex t)
  have hf_mem : ∀ t : T, (t, f t) ∈ pOf t := fun t => Classical.choose_spec (hn_ex t)
  refine ⟨f, fun x y hxy heq => ?_⟩
  have hc : IsBaumgartnerCond (pOf x ∪ pOf y) := hcompat (pOf x) (hp_mem x) (pOf y) (hp_mem y)
  have hx : (x, f x) ∈ pOf x ∪ pOf y := Finset.mem_union_left _ (hf_mem x)
  have hy : (y, f x) ∈ pOf x ∪ pOf y := Finset.mem_union_right _ (heq ▸ hf_mem y)
  exact hc.2 x y (f x) hx hy hxy

/-! ### Section 4: Part 4 (Failure of ccc for Baumgartner's Poset with an Uncountable Chain) -/

private theorem part4_ccc_failure (T : Type) [PartialOrder T] [DecidableEq T] :
    HasUncountableChain T →
    ∃ A : Set (Finset (T × Nat)),
      aleph.{0} 1 ≤ #A ∧
      (∀ p ∈ A, IsBaumgartnerCond p) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ IsBaumgartnerCond (p ∪ q)) := by
  rintro ⟨C, hchain, hcard⟩
  let emb : C → Finset (T × Nat) := fun c => {(c.1, 0)}
  let A : Set (Finset (T × Nat)) := Set.range emb
  have hemb_inj : Function.Injective emb := by
    intro a b h
    have hmem : (a.1, 0) ∈ emb b := h ▸ Finset.mem_singleton_self _
    have heq : (a.1, 0) = (b.1, 0) := Finset.mem_singleton.mp hmem
    exact Subtype.ext (congrArg Prod.fst heq)
  refine ⟨A, ?_, ?_, ?_⟩
  · let toA : C → A := fun c => ⟨emb c, ⟨c, rfl⟩⟩
    have htoA_inj : Function.Injective toA :=
      fun a b h => hemb_inj (congrArg Subtype.val h)
    exact hcard.trans (Cardinal.mk_le_of_injective htoA_inj)
  · rintro p ⟨c, rfl⟩
    constructor
    · intro x n₁ n₂ h1 h2
      have e1 : n₁ = 0 := congrArg Prod.snd (Finset.mem_singleton.mp h1)
      have e2 : n₂ = 0 := congrArg Prod.snd (Finset.mem_singleton.mp h2)
      exact e1.trans e2.symm
    · intro x y n h1 h2 hxy
      have ex : x = c.1 := congrArg Prod.fst (Finset.mem_singleton.mp h1)
      have ey : y = c.1 := congrArg Prod.fst (Finset.mem_singleton.mp h2)
      rw [ex, ey] at hxy
      exact lt_irrefl c.1 hxy
  · rintro p ⟨a, rfl⟩ q ⟨b, rfl⟩ hne hcond
    have hab : a.1 ≠ b.1 := fun h => hne (congrArg emb (Subtype.ext h))
    have ha_mem : (a.1, 0) ∈ emb a ∪ emb b :=
      Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hb_mem : (b.1, 0) ∈ emb a ∪ emb b :=
      Finset.mem_union_right _ (Finset.mem_singleton_self _)
    rcases hchain a.1 a.2 b.1 b.2 with hle | hle
    · exact hcond.2 a.1 b.1 0 ha_mem hb_mem (lt_of_le_of_ne hle hab)
    · exact hcond.2 b.1 a.1 0 hb_mem ha_mem (lt_of_le_of_ne hle hab.symm)

end OMA.P_mo_298232

theorem OMA.solution : type_of% @OMA.S_mo_298232.main :=
  ⟨⟨OMA.P_mo_298232.part1_special_iff_antichains, OMA.P_mo_298232.part1_special_no_uncountable_chain⟩,
    OMA.P_mo_298232.part2_fat_special_tree,
    ⟨OMA.P_mo_298232.part3_density, OMA.P_mo_298232.part3_generic⟩,
    OMA.P_mo_298232.part4_ccc_failure⟩
