import OMAStatements.S_mo_312870

namespace OMA.P_mo_312870

open OMA.S_mo_312870

universe u v

-- ============================================================================
-- 1. Additive Category Algebraic Helpers
-- ============================================================================

private theorem add_right_neg {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj}
    (f : D.Hom X Y) : D.add f (D.neg f) = D.zero X Y := by
  rw [D.add_comm, D.add_left_neg]

private theorem add_zero {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj}
    (f : D.Hom X Y) : D.add f (D.zero X Y) = f := by
  rw [D.add_comm, D.zero_add]

private theorem add_left_cancel {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj}
    {f g₁ g₂ : D.Hom X Y} (h : D.add f g₁ = D.add f g₂) : g₁ = g₂ := by
  have h1 := congrArg (D.add (D.neg f)) h
  rw [← D.add_assoc, ← D.add_assoc, D.add_left_neg, D.zero_add, D.zero_add] at h1
  exact h1

private theorem comp_zero {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj}
    (g : D.Hom Y Z) : D.comp g (D.zero X Y) = D.zero X Z := by
  have h1 := D.comp_add g (D.zero X Y) (D.zero X Y)
  rw [D.zero_add] at h1
  have h2 : D.add (D.comp g (D.zero X Y)) (D.zero X Z) =
      D.add (D.comp g (D.zero X Y)) (D.comp g (D.zero X Y)) := by
    rw [add_zero]
    exact h1
  exact (add_left_cancel D h2).symm

private theorem zero_comp {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj}
    (f : D.Hom X Y) : D.comp (D.zero Y Z) f = D.zero X Z := by
  have h1 := D.add_comp (D.zero Y Z) (D.zero Y Z) f
  rw [D.zero_add] at h1
  have h2 : D.add (D.comp (D.zero Y Z) f) (D.zero X Z) =
      D.add (D.comp (D.zero Y Z) f) (D.comp (D.zero Y Z) f) := by
    rw [add_zero]
    exact h1
  exact (add_left_cancel D h2).symm

private theorem comp_neg {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj}
    (g : D.Hom Y Z) (f : D.Hom X Y) :
    D.comp g (D.neg f) = D.neg (D.comp g f) := by
  apply add_left_cancel D (f := D.comp g f)
  rw [← D.comp_add, add_right_neg, comp_zero, add_right_neg]

private theorem neg_comp {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj}
    (g : D.Hom Y Z) (f : D.Hom X Y) :
    D.comp (D.neg g) f = D.neg (D.comp g f) := by
  apply add_left_cancel D (f := D.comp g f)
  rw [← D.add_comp, add_right_neg, zero_comp, add_right_neg]

private theorem neg_add {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj}
    (f g : D.Hom X Y) :
    D.neg (D.add f g) = D.add (D.neg f) (D.neg g) := by
  apply add_left_cancel D (f := D.add f g)
  rw [add_right_neg]
  rw [D.add_assoc, ← D.add_assoc g, D.add_comm g (D.neg f), D.add_assoc (D.neg f),
      add_right_neg, add_zero, add_right_neg]

private theorem neg_neg {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj}
    (f : D.Hom X Y) : D.neg (D.neg f) = f := by
  apply add_left_cancel D (f := D.neg f)
  rw [add_right_neg, D.add_left_neg]

private theorem hom_eq_of_id_eq_zero {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj}
    (hz : D.id X = D.zero X X) (f g : D.Hom X Y) : f = g := by
  have hf : f = D.zero X Y := by
    rw [← D.comp_id f, hz, comp_zero]
  have hg : g = D.zero X Y := by
    rw [← D.comp_id g, hz, comp_zero]
  rw [hf, hg]

-- ============================================================================
-- 2. Equivalence Relation Properties of Chain Homotopy & KHom Exactness
-- ============================================================================

private theorem chainHtpy_refl {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : ChainCx D}
    (f : ChainMap D X Y) : ChainHtpy D f f :=
  ⟨fun n => D.zero (X.obj (n + 1)) (Y.obj n), fun n => by
    rw [add_right_neg, comp_zero, zero_comp, D.zero_add]⟩

private theorem chainHtpy_symm {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : ChainCx D}
    {f g : ChainMap D X Y} (hfg : ChainHtpy D f g) : ChainHtpy D g f := by
  rcases hfg with ⟨h, hh⟩
  refine ⟨fun n => D.neg (h n), fun n => ?_⟩
  have h1 : D.add (g.map (n + 1)) (D.neg (f.map (n + 1))) =
      D.neg (D.add (f.map (n + 1)) (D.neg (g.map (n + 1)))) := by
    rw [neg_add, neg_neg, D.add_comm]
  rw [h1, hh n, neg_add, comp_neg, neg_comp]

private theorem chainHtpy_trans {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : ChainCx D}
    {f g k : ChainMap D X Y} (hfg : ChainHtpy D f g) (hgk : ChainHtpy D g k) :
    ChainHtpy D f k := by
  rcases hfg with ⟨h₁, hh₁⟩
  rcases hgk with ⟨h₂, hh₂⟩
  refine ⟨fun n => D.add (h₁ n) (h₂ n), fun n => ?_⟩
  have hsum : D.add (f.map (n + 1)) (D.neg (k.map (n + 1))) =
      D.add (D.add (f.map (n + 1)) (D.neg (g.map (n + 1))))
            (D.add (g.map (n + 1)) (D.neg (k.map (n + 1)))) := by
    rw [D.add_assoc, ← D.add_assoc (D.neg (g.map (n + 1))), D.add_left_neg, D.zero_add]
  rw [hsum, hh₁ n, hh₂ n, D.comp_add, D.add_comp]
  rw [D.add_assoc, ← D.add_assoc (D.comp (h₁ (n + 1)) (X.d (n + 1))),
      D.add_comm (D.comp (h₁ (n + 1)) (X.d (n + 1))) (D.comp (Y.d n) (h₂ n)),
      D.add_assoc (D.comp (Y.d n) (h₂ n)), ← D.add_assoc]

private theorem kHom_exact {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : ChainCx D}
    {f g : ChainMap D X Y} (h : kHomMk D f = kHomMk D g) : ChainHtpy D f g := by
  let P : KHom D X Y → Prop := Quot.lift (ChainHtpy D f)
    (fun _ _ hab => propext ⟨fun hfa => chainHtpy_trans D hfa hab,
                             fun hfb => chainHtpy_trans D hfb (chainHtpy_symm D hab)⟩)
  have hp : P (kHomMk D f) := chainHtpy_refl D f
  rw [h] at hp
  exact hp

-- ============================================================================
-- 3. Finite-Interval Directedness & Lifting Helpers (Part 1)
-- ============================================================================

private theorem dir_fin_exists_ge {I : DirPoset.{v}} (i₀ : I.Idx)
    (P : Nat → I.Idx → Prop)
    (hmono : ∀ m i j, I.le i j → P m i → P m j) :
    ∀ N : Nat,
      (∀ m, m < N → ∃ i, I.le i₀ i ∧ P m i) →
      ∃ i : I.Idx, I.le i₀ i ∧ ∀ m, m < N → P m i
  | 0, _ => ⟨i₀, I.refl i₀, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | N + 1, hex => by
    rcases dir_fin_exists_ge i₀ P hmono N (fun m hm => hex m (Nat.lt_succ_of_lt hm)) with
      ⟨i₁, hi₁, hP₁⟩
    rcases hex N (Nat.lt_succ_self N) with ⟨i₂, _, hP₂⟩
    rcases I.directed i₁ i₂ with ⟨k, hk₁, hk₂⟩
    refine ⟨k, I.trans hi₁ hk₁, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
    · exact hmono m i₁ k hk₁ (hP₁ m hlt)
    · subst heq
      exact hmono m i₂ k hk₂ hP₂

private theorem lift_shift_fin {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (X : ChainCx D) (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m))
    (s t : Int → Int) (a : Int)
    (f : ∀ n : Int, D.Hom (X.obj (s n)) (c.pt.obj (t n))) :
    ∀ N : Nat,
      ∃ (i : I.Idx) (g : ∀ n : Int, D.Hom (X.obj (s n)) ((F.obj i).obj (t n))),
        ∀ m : Nat, m < N →
          D.comp ((c.ι i).map (t (a + Int.ofNat m))) (g (a + Int.ofNat m)) = f (a + Int.ofNat m)
  | 0 => by
    let ⟨i₀⟩ := I.nonempty
    exact ⟨i₀, fun n => D.zero (X.obj (s n)) ((F.obj i₀).obj (t n)),
      fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | N + 1 => by
    rcases lift_shift_fin D X F c hcomp s t a f N with ⟨i₁, g₁, hg₁⟩
    rcases (hcomp (s (a + Int.ofNat N)) (t (a + Int.ofNat N))).1 (f (a + Int.ofNat N)) with
      ⟨i₂, h₂, hh₂⟩
    dsimp only [ChainDirSys.deg, ChainCocone.deg] at h₂ hh₂
    rcases I.directed i₁ i₂ with ⟨j, hj₁, hj₂⟩
    let g : ∀ n : Int, D.Hom (X.obj (s n)) ((F.obj j).obj (t n)) := fun n =>
      if h : n = a + Int.ofNat N then
        h ▸ D.comp ((F.map hj₂).map (t (a + Int.ofNat N))) h₂
      else
        D.comp ((F.map hj₁).map (t n)) (g₁ n)
    refine ⟨j, g, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
    · have hne : a + Int.ofNat m ≠ a + Int.ofNat N := by
        intro h
        have h1 : Int.ofNat m = Int.ofNat N := Int.add_left_cancel h
        have h2 : m = N := Int.ofNat.inj h1
        exact Nat.ne_of_lt hlt h2
      dsimp only [g]
      rw [dif_neg hne, ← D.comp_assoc, c.comm hj₁]
      exact hg₁ m hlt
    · subst heq
      dsimp only [g]
      rw [dif_pos rfl, ← D.comp_assoc, c.comm hj₂]
      exact hh₂

private theorem int_in_range_toNat {a b n : Int} (hlo : ¬ n < a) (hhi : ¬ b < n) :
    (n - a).toNat < (b - a + 1).toNat ∧ a + Int.ofNat (n - a).toNat = n := by
  have h1 : a ≤ n := Int.not_lt.mp hlo
  have h2 : n ≤ b := Int.not_lt.mp hhi
  have hna : 0 ≤ n - a := Int.sub_nonneg.mpr h1
  have hba : 0 ≤ b - a + 1 :=
    Int.le_trans hna (Int.le_trans (Int.sub_le_sub_right h2 a)
      (Int.le_of_lt (Int.lt_add_one_iff.mpr (Int.le_refl _))))
  have hcast1 : Int.ofNat (n - a).toNat = n - a := Int.toNat_of_nonneg hna
  have hcast2 : Int.ofNat (b - a + 1).toNat = b - a + 1 := Int.toNat_of_nonneg hba
  have hlt_int : Int.ofNat (n - a).toNat < Int.ofNat (b - a + 1).toNat := by
    rw [hcast1, hcast2]
    exact Int.lt_of_le_of_lt (Int.sub_le_sub_right h2 a) (Int.lt_add_one_iff.mpr (Int.le_refl _))
  refine ⟨Int.ofNat_lt.mp hlt_int, ?_⟩
  rw [hcast1, Int.add_comm, Int.sub_add_cancel]

private theorem part1_dg {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (X : ChainCx D) (a b : Int) (hb : IsBounded D X a b)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m)) (k : Int) :
    (∀ f : DgHom D X c.pt k, ∃ α : ColimDgHom D X F k, colimDgComp D X c k α = f) ∧
    (∀ α β : ColimDgHom D X F k, colimDgComp D X c k α = colimDgComp D X c k β → α = β) := by
  constructor
  · intro f
    rcases lift_shift_fin D X F c hcomp (fun n => n) (fun n => n + k) a f (b - a + 1).toNat with
      ⟨i, g, hg⟩
    refine ⟨Quot.mk _ ⟨i, g⟩, funext fun n => ?_⟩
    dsimp only [colimDgComp]
    rcases Decidable.em (n < a) with hlo | hlo
    · exact hom_eq_of_id_eq_zero D (hb n (Or.inl hlo)) _ _
    · rcases Decidable.em (b < n) with hhi | hhi
      · exact hom_eq_of_id_eq_zero D (hb n (Or.inr hhi)) _ _
      · rcases int_in_range_toNat hlo hhi with ⟨hlt, heq⟩
        rw [← heq]
        exact hg (n - a).toNat hlt
  · intro α β
    induction α using Quot.ind with | _ p =>
    induction β using Quot.ind with | _ q =>
    intro hEq
    rcases I.directed p.1 q.1 with ⟨i₀, hi₁, hi₂⟩
    let P : Nat → I.Idx → Prop := fun m j =>
      ∃ (hij : I.le i₀ j),
        D.comp ((F.map (I.trans hi₁ hij)).map (a + Int.ofNat m + k)) (p.2 (a + Int.ofNat m)) =
        D.comp ((F.map (I.trans hi₂ hij)).map (a + Int.ofNat m + k)) (q.2 (a + Int.ofNat m))
    have hmono : ∀ m j₁ j₂, I.le j₁ j₂ → P m j₁ → P m j₂ := fun m j₁ j₂ h12 ⟨hij, hpeq⟩ =>
      ⟨I.trans hij h12, by
        rw [F.map_trans (I.trans hi₁ hij) h12, F.map_trans (I.trans hi₂ hij) h12,
            D.comp_assoc, D.comp_assoc, hpeq]⟩
    have hex : ∀ m, m < (b - a + 1).toNat → ∃ j, I.le i₀ j ∧ P m j := fun m _ => by
      let n := a + Int.ofNat m
      have hcomm_eq : D.comp ((c.ι i₀).map (n + k)) (D.comp ((F.map hi₁).map (n + k)) (p.2 n)) =
          D.comp ((c.ι i₀).map (n + k)) (D.comp ((F.map hi₂).map (n + k)) (q.2 n)) := by
        rw [← D.comp_assoc, ← D.comp_assoc, c.comm hi₁, c.comm hi₂]
        exact congrFun hEq n
      rcases (hcomp n (n + k)).2 i₀ _ _ hcomm_eq with ⟨j, hij, heqj⟩
      dsimp only [ChainDirSys.deg, ChainCocone.deg] at heqj
      refine ⟨j, hij, ⟨hij, ?_⟩⟩
      rw [F.map_trans hi₁ hij, F.map_trans hi₂ hij, D.comp_assoc, D.comp_assoc]
      exact heqj
    rcases dir_fin_exists_ge i₀ P hmono (b - a + 1).toNat hex with ⟨l, hl, hPl⟩
    apply Quot.sound
    refine ⟨l, I.trans hi₁ hl, I.trans hi₂ hl, fun n => ?_⟩
    rcases Decidable.em (n < a) with hlo | hlo
    · exact hom_eq_of_id_eq_zero D (hb n (Or.inl hlo)) _ _
    · rcases Decidable.em (b < n) with hhi | hhi
      · exact hom_eq_of_id_eq_zero D (hb n (Or.inr hhi)) _ _
      · rcases int_in_range_toNat hlo hhi with ⟨hlt, heq⟩
        rcases hPl (n - a).toNat hlt with ⟨_, hpeq⟩
        rw [← heq]
        exact hpeq

private theorem lift_chainMap {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (X : ChainCx D) (a b : Int) (hb : IsBounded D X a b)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m))
    (f : ChainMap D X c.pt) :
    ∃ (l : I.Idx) (g : ChainMap D X (F.obj l)), chainMapComp D (c.ι l) g = f := by
  rcases lift_shift_fin D X F c hcomp (fun n => n) (fun n => n) a f.map (b - a + 1).toNat with
    ⟨i₀, g₀, hg₀⟩
  have hlift : ∀ n : Int, D.comp ((c.ι i₀).map n) (g₀ n) = f.map n := fun n => by
    rcases Decidable.em (n < a) with hlo | hlo
    · exact hom_eq_of_id_eq_zero D (hb n (Or.inl hlo)) _ _
    · rcases Decidable.em (b < n) with hhi | hhi
      · exact hom_eq_of_id_eq_zero D (hb n (Or.inr hhi)) _ _
      · rcases int_in_range_toNat hlo hhi with ⟨hlt, heq⟩
        rw [← heq]
        exact hg₀ (n - a).toNat hlt
  let P : Nat → I.Idx → Prop := fun m j =>
    ∃ (hij : I.le i₀ j),
      D.comp ((F.obj j).d (a + Int.ofNat m)) (D.comp ((F.map hij).map (a + Int.ofNat m)) (g₀ (a + Int.ofNat m))) =
      D.comp (D.comp ((F.map hij).map (a + Int.ofNat m + 1)) (g₀ (a + Int.ofNat m + 1))) (X.d (a + Int.ofNat m))
  have hmono : ∀ m j₁ j₂, I.le j₁ j₂ → P m j₁ → P m j₂ := fun m j₁ j₂ h12 ⟨hij, hpeq⟩ => by
    refine ⟨I.trans hij h12, ?_⟩
    have h1 := congrArg (D.comp ((F.map h12).map (a + Int.ofNat m + 1))) hpeq
    rw [← D.comp_assoc ((F.map h12).map _), ← (F.map h12).comm (a + Int.ofNat m),
        D.comp_assoc ((F.obj j₂).d _), ← D.comp_assoc ((F.map h12).map _),
        ← F.map_trans hij h12 (a + Int.ofNat m)] at h1
    rw [← D.comp_assoc ((F.map h12).map _), ← D.comp_assoc ((F.map h12).map _),
        ← F.map_trans hij h12 (a + Int.ofNat m + 1)] at h1
    exact h1
  have hex : ∀ m, m < (b - a + 1).toNat → ∃ j, I.le i₀ j ∧ P m j := fun m _ => by
    let n := a + Int.ofNat m
    have hcomm_eq :
        D.comp ((c.ι i₀).map (n + 1)) (D.comp ((F.obj i₀).d n) (g₀ n)) =
        D.comp ((c.ι i₀).map (n + 1)) (D.comp (g₀ (n + 1)) (X.d n)) := by
      rw [← D.comp_assoc, ← (c.ι i₀).comm n, D.comp_assoc, hlift n, f.comm n,
          ← D.comp_assoc, hlift (n + 1)]
    rcases (hcomp n (n + 1)).2 i₀ _ _ hcomm_eq with ⟨j, hij, heqj⟩
    dsimp only [ChainDirSys.deg, ChainCocone.deg] at heqj
    refine ⟨j, hij, ⟨hij, ?_⟩⟩
    rw [← D.comp_assoc, (F.map hij).comm n, D.comp_assoc]
    dsimp only [n] at heqj
    rw [heqj, ← D.comp_assoc]
  rcases dir_fin_exists_ge i₀ P hmono (b - a + 1).toNat hex with ⟨l, hl, hPl⟩
  let g : ChainMap D X (F.obj l) := {
    map := fun n => D.comp ((F.map hl).map n) (g₀ n)
    comm := fun n => by
      rcases Decidable.em (n < a) with hlo | hlo
      · exact hom_eq_of_id_eq_zero D (hb n (Or.inl hlo)) _ _
      · rcases Decidable.em (b < n) with hhi | hhi
        · exact hom_eq_of_id_eq_zero D (hb n (Or.inr hhi)) _ _
        · rcases int_in_range_toNat hlo hhi with ⟨hlt, heq⟩
          rcases hPl (n - a).toNat hlt with ⟨_, hpeq⟩
          rw [← heq]
          exact hpeq
  }
  refine ⟨l, g, ?_⟩
  cases f with | mk fmap fcomm =>
  dsimp only [chainMapComp, g]
  congr 1
  funext n
  rw [← D.comp_assoc, c.comm hl n, hlift n]

private theorem part1_ch {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (X : ChainCx D) (a b : Int) (hb : IsBounded D X a b)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m)) :
    (∀ f : ChainMap D X c.pt, ∃ α : ColimChHom D X F, colimChComp D X c α = f) ∧
    (∀ α β : ColimChHom D X F, colimChComp D X c α = colimChComp D X c β → α = β) := by
  constructor
  · intro f
    rcases lift_chainMap D X a b hb F c hcomp f with ⟨l, g, hg⟩
    exact ⟨Quot.mk _ ⟨l, g⟩, hg⟩
  · intro α β
    induction α using Quot.ind with | _ p =>
    induction β using Quot.ind with | _ q =>
    intro hEq
    rcases I.directed p.1 q.1 with ⟨i₀, hi₁, hi₂⟩
    let P : Nat → I.Idx → Prop := fun m j =>
      ∃ (hij : I.le i₀ j),
        D.comp ((F.map (I.trans hi₁ hij)).map (a + Int.ofNat m)) (p.2.map (a + Int.ofNat m)) =
        D.comp ((F.map (I.trans hi₂ hij)).map (a + Int.ofNat m)) (q.2.map (a + Int.ofNat m))
    have hmono : ∀ m j₁ j₂, I.le j₁ j₂ → P m j₁ → P m j₂ := fun m j₁ j₂ h12 ⟨hij, hpeq⟩ =>
      ⟨I.trans hij h12, by
        rw [F.map_trans (I.trans hi₁ hij) h12, F.map_trans (I.trans hi₂ hij) h12,
            D.comp_assoc, D.comp_assoc, hpeq]⟩
    have hex : ∀ m, m < (b - a + 1).toNat → ∃ j, I.le i₀ j ∧ P m j := fun m _ => by
      let n := a + Int.ofNat m
      have hcomm_eq : D.comp ((c.ι i₀).map n) (D.comp ((F.map hi₁).map n) (p.2.map n)) =
          D.comp ((c.ι i₀).map n) (D.comp ((F.map hi₂).map n) (q.2.map n)) := by
        rw [← D.comp_assoc, ← D.comp_assoc, c.comm hi₁, c.comm hi₂]
        exact congrFun (congrArg ChainMap.map hEq) n
      rcases (hcomp n n).2 i₀ _ _ hcomm_eq with ⟨j, hij, heqj⟩
      dsimp only [ChainDirSys.deg, ChainCocone.deg] at heqj
      refine ⟨j, hij, ⟨hij, ?_⟩⟩
      rw [F.map_trans hi₁ hij, F.map_trans hi₂ hij, D.comp_assoc, D.comp_assoc]
      exact heqj
    rcases dir_fin_exists_ge i₀ P hmono (b - a + 1).toNat hex with ⟨l, hl, hPl⟩
    apply Quot.sound
    refine ⟨l, I.trans hi₁ hl, I.trans hi₂ hl, fun n => ?_⟩
    rcases Decidable.em (n < a) with hlo | hlo
    · exact hom_eq_of_id_eq_zero D (hb n (Or.inl hlo)) _ _
    · rcases Decidable.em (b < n) with hhi | hhi
      · exact hom_eq_of_id_eq_zero D (hb n (Or.inr hhi)) _ _
      · rcases int_in_range_toNat hlo hhi with ⟨hlt, heq⟩
        rcases hPl (n - a).toNat hlt with ⟨_, hpeq⟩
        rw [← heq]
        exact hpeq

private theorem part1_k {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (X : ChainCx D) (a b : Int) (hb : IsBounded D X a b)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m)) :
    (∀ φ : KHom D X c.pt, ∃ α : ColimKHom D X F, colimKComp D X c α = φ) ∧
    (∀ α β : ColimKHom D X F, colimKComp D X c α = colimKComp D X c β → α = β) := by
  constructor
  · intro φ
    induction φ using Quot.ind with | _ f =>
    rcases lift_chainMap D X a b hb F c hcomp f with ⟨l, g, hg⟩
    exact ⟨Quot.mk _ ⟨l, g⟩, congrArg (kHomMk D) hg⟩
  · intro α β
    induction α using Quot.ind with | _ p =>
    induction β using Quot.ind with | _ q =>
    intro hEq
    have hhtpy : ChainHtpy D (chainMapComp D (c.ι p.1) p.2) (chainMapComp D (c.ι q.1) q.2) :=
      kHom_exact D hEq
    rcases hhtpy with ⟨h, hh⟩
    let a' : Int := a - 1
    let b' : Int := b - 1
    rcases lift_shift_fin D X F c hcomp (fun n => n + 1) (fun n => n) a' h (b' - a' + 1).toNat with
      ⟨i₃, h', hh'⟩
    have hhlift : ∀ n : Int, D.comp ((c.ι i₃).map n) (h' n) = h n := fun n => by
      rcases Decidable.em (n < a') with hlo | hlo
      · have hlt : n + 1 < a := Int.add_lt_of_lt_sub_right hlo
        exact hom_eq_of_id_eq_zero D (hb (n + 1) (Or.inl hlt)) _ _
      · rcases Decidable.em (b' < n) with hhi | hhi
        · have hgt : b < n + 1 := Int.lt_add_of_sub_right_lt hhi
          exact hom_eq_of_id_eq_zero D (hb (n + 1) (Or.inr hgt)) _ _
        · rcases int_in_range_toNat hlo hhi with ⟨hlt, heq⟩
          rw [← heq]
          exact hh' (n - a').toNat hlt
    rcases I.directed p.1 q.1 with ⟨i₁₂, hp₁₂, hq₁₂⟩
    rcases I.directed i₁₂ i₃ with ⟨i₀, hi₁₂, hi₃⟩
    let hp₀ : I.le p.1 i₀ := I.trans hp₁₂ hi₁₂
    let hq₀ : I.le q.1 i₀ := I.trans hq₁₂ hi₁₂
    let f₁ : ChainMap D X (F.obj i₀) := chainMapComp D (F.map hp₀) p.2
    let f₂ : ChainMap D X (F.obj i₀) := chainMapComp D (F.map hq₀) q.2
    let h₀ : ∀ n : Int, D.Hom (X.obj (n + 1)) ((F.obj i₀).obj n) :=
      fun n => D.comp ((F.map hi₃).map n) (h' n)
    let P : Nat → I.Idx → Prop := fun m j =>
      ∃ (hij : I.le i₀ j),
        let n := a' + Int.ofNat m
        D.add (D.comp ((F.map hij).map (n + 1)) (f₁.map (n + 1)))
              (D.neg (D.comp ((F.map hij).map (n + 1)) (f₂.map (n + 1)))) =
        D.add (D.comp ((F.obj j).d n) (D.comp ((F.map hij).map n) (h₀ n)))
              (D.comp (D.comp ((F.map hij).map (n + 1)) (h₀ (n + 1))) (X.d (n + 1)))
    have hmono : ∀ m j₁ j₂, I.le j₁ j₂ → P m j₁ → P m j₂ := fun m j₁ j₂ h12 ⟨hij, hpeq⟩ => by
      refine ⟨I.trans hij h12, ?_⟩
      dsimp only
      let n := a' + Int.ofNat m
      have h1 := congrArg (D.comp ((F.map h12).map (n + 1))) hpeq
      rw [D.comp_add, comp_neg, D.comp_add,
          ← D.comp_assoc ((F.map h12).map (n + 1)),
          ← D.comp_assoc ((F.map h12).map (n + 1)),
          ← F.map_trans hij h12 (n + 1),
          ← D.comp_assoc ((F.map h12).map (n + 1)),
          ← (F.map h12).comm n,
          D.comp_assoc ((F.obj j₂).d n),
          ← D.comp_assoc ((F.map h12).map n),
          ← F.map_trans hij h12 n,
          ← D.comp_assoc ((F.map h12).map (n + 1)),
          ← D.comp_assoc ((F.map h12).map (n + 1)),
          ← F.map_trans hij h12 (n + 1)] at h1
      exact h1
    have hex : ∀ m, m < (b' - a' + 1).toNat → ∃ j, I.le i₀ j ∧ P m j := fun m _ => by
      let n := a' + Int.ofNat m
      have hcomm_eq :
          D.comp ((c.ι i₀).map (n + 1)) (D.add (f₁.map (n + 1)) (D.neg (f₂.map (n + 1)))) =
          D.comp ((c.ι i₀).map (n + 1))
            (D.add (D.comp ((F.obj i₀).d n) (h₀ n)) (D.comp (h₀ (n + 1)) (X.d (n + 1)))) := by
        rw [D.comp_add, comp_neg, D.comp_add]
        dsimp only [f₁, f₂, h₀, chainMapComp]
        rw [← D.comp_assoc, c.comm hp₀, ← D.comp_assoc, c.comm hq₀]
        rw [← D.comp_assoc, ← (c.ι i₀).comm n, D.comp_assoc, ← D.comp_assoc ((c.ι i₀).map n),
            c.comm hi₃ n, hhlift n]
        rw [← D.comp_assoc, ← D.comp_assoc, c.comm hi₃ (n + 1), hhlift (n + 1)]
        exact hh n
      rcases (hcomp (n + 1) (n + 1)).2 i₀ _ _ hcomm_eq with ⟨j, hij, heqj⟩
      dsimp only [ChainDirSys.deg, ChainCocone.deg] at heqj
      refine ⟨j, hij, ⟨hij, ?_⟩⟩
      dsimp only
      rw [D.comp_add, comp_neg, D.comp_add,
          ← D.comp_assoc ((F.map hij).map (n + 1)), ← (F.map hij).comm n, D.comp_assoc,
          ← D.comp_assoc ((F.map hij).map (n + 1))] at heqj
      exact heqj
    rcases dir_fin_exists_ge i₀ P hmono (b' - a' + 1).toNat hex with ⟨l, hl, hPl⟩
    apply Quot.sound
    refine ⟨l, I.trans hp₀ hl, I.trans hq₀ hl,
      ⟨fun n => D.comp ((F.map hl).map n) (h₀ n), fun n => ?_⟩⟩
    dsimp only [chainMapComp]
    rw [F.map_trans hp₀ hl, F.map_trans hq₀ hl, D.comp_assoc, D.comp_assoc]
    rcases Decidable.em (n < a') with hlo | hlo
    · have hlt : n + 1 < a := Int.add_lt_of_lt_sub_right hlo
      exact hom_eq_of_id_eq_zero D (hb (n + 1) (Or.inl hlt)) _ _
    · rcases Decidable.em (b' < n) with hhi | hhi
      · have hgt : b < n + 1 := Int.lt_add_of_sub_right_lt hhi
        exact hom_eq_of_id_eq_zero D (hb (n + 1) (Or.inr hgt)) _ _
      · rcases int_in_range_toNat hlo hhi with ⟨hlt, heq⟩
        rcases hPl (n - a').toNat hlt with ⟨_, hpeq⟩
        rw [← heq]
        exact hpeq

-- ============================================================================
-- 4. Part 2 & Part 3: `Vect_{F₂}` Compactness and Counterexample
-- ============================================================================

private theorem f2_add_zero (V : F2Vec.{v}) (a : V.Carrier) : V.add a V.zero = a := by
  rw [V.add_comm, V.zero_add]

private theorem f2Lin_map_zero {V W : F2Vec.{v}} (f : F2Lin V W) :
    f.toFun V.zero = W.zero := by
  have h1 := f.map_add V.zero V.zero
  rw [V.zero_add] at h1
  have h2 := congrArg (W.add (f.toFun V.zero)) h1
  rw [W.add_self, f2_add_zero] at h2
  exact h2.symm

private def stdBasis (n : Nat) (k : Fin n) : (finVec2.{v} n).Carrier :=
  ULift.up (fun j => if j.val = k.val then true else false)

private def f2Sum (V : F2Vec.{v}) : ∀ n : Nat, (Fin n → V.Carrier) → V.Carrier
  | 0, _ => V.zero
  | n + 1, v =>
      V.add (v ⟨n, Nat.lt_succ_self n⟩)
            (f2Sum V n (fun k => v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))

private theorem f2Sum_add (V : F2Vec.{v}) :
    ∀ (n : Nat) (v w : Fin n → V.Carrier),
      f2Sum V n (fun k => V.add (v k) (w k)) = V.add (f2Sum V n v) (f2Sum V n w)
  | 0, _, _ => (V.zero_add V.zero).symm
  | n + 1, v, w => by
    dsimp only [f2Sum]
    rw [f2Sum_add V n]
    rw [V.add_assoc, ← V.add_assoc (w ⟨n, Nat.lt_succ_self n⟩),
        V.add_comm (w ⟨n, Nat.lt_succ_self n⟩), V.add_assoc, ← V.add_assoc]

private theorem f2Lin_map_f2Sum {V W : F2Vec.{v}} (f : F2Lin V W) :
    ∀ (n : Nat) (v : Fin n → V.Carrier),
      f.toFun (f2Sum V n v) = f2Sum W n (fun k => f.toFun (v k))
  | 0, _ => f2Lin_map_zero f
  | n + 1, v => by
    dsimp only [f2Sum]
    rw [f.map_add, f2Lin_map_f2Sum f n]

private theorem finVec2_decomp_aux (n : Nat) (fn : Fin n → Bool) :
    ∀ (m : Nat) (hm : m ≤ n) (j : Fin n),
      (f2Sum (finVec2.{v} n) m
        (fun k => if fn ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ then
                    stdBasis n ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩
                  else (finVec2.{v} n).zero)).down j =
      if j.val < m then fn j else false
  | 0, _, j => by
    change false = if j.val < 0 then fn j else false
    rw [if_neg (Nat.not_lt_zero j.val)]
  | m + 1, hm, j => by
    change xor ((if fn ⟨m, hm⟩ then stdBasis.{v} n ⟨m, hm⟩ else (finVec2.{v} n).zero).down j)
      ((f2Sum (finVec2.{v} n) m
        (fun k => if fn ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hm)⟩ then
                    stdBasis.{v} n ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hm)⟩
                  else (finVec2.{v} n).zero)).down j) =
      if j.val < m + 1 then fn j else false
    rw [finVec2_decomp_aux n fn m (Nat.le_of_succ_le hm) j]
    rcases Decidable.em (j.val < m) with hjm | hjm
    · have hne : j.val ≠ m := Nat.ne_of_lt hjm
      rw [if_pos hjm, if_pos (Nat.lt_succ_of_lt hjm)]
      cases fn ⟨m, hm⟩
      · change xor false (fn j) = fn j
        cases fn j <;> rfl
      · change xor (if j.val = m then true else false) (fn j) = fn j
        rw [if_neg hne]
        cases fn j <;> rfl
    · rcases Decidable.em (j.val = m) with hjeq | hjeq
      · have hj : j = ⟨m, hm⟩ := Fin.ext hjeq
        subst hj
        rw [if_neg hjm, if_pos (Nat.lt_succ_self m)]
        cases fn ⟨m, hm⟩
        · change xor false false = false; rfl
        · change xor (if m = m then true else false) false = true
          rw [if_pos rfl]; rfl
      · have hnot : ¬ j.val < m + 1 := fun h => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h2
          · exact hjm h1
          · exact hjeq h2
        rw [if_neg hjm, if_neg hnot]
        cases fn ⟨m, hm⟩
        · change xor false false = false; rfl
        · change xor (if j.val = m then true else false) false = false
          rw [if_neg hjeq]; rfl

private theorem finVec2_decomp (n : Nat) (x : (finVec2.{v} n).Carrier) :
    x = f2Sum (finVec2.{v} n) n
      (fun k => if x.down k then stdBasis n k else (finVec2.{v} n).zero) := by
  cases x with | up fn =>
  apply congrArg ULift.up
  funext j
  have h := finVec2_decomp_aux n fn n (Nat.le_refl n) j
  rw [if_pos j.isLt] at h
  exact h.symm

private theorem lift_f2_vec {I : DirPoset.{v}} {F : DirSys Vect2Cat.{v} I}
    (c : Cocone Vect2Cat.{v} F) (hc : IsF2Colim c) :
    ∀ (n : Nat) (w : Fin n → c.pt.Carrier),
      ∃ (i : I.Idx) (v : Fin n → (F.obj i).Carrier),
        ∀ k : Fin n, (c.ι i).toFun (v k) = w k
  | 0, _ => by
    let ⟨i₀⟩ := I.nonempty
    exact ⟨i₀, fun k => k.elim0, fun k => k.elim0⟩
  | n + 1, w => by
    rcases lift_f2_vec c hc n (fun k => w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) with ⟨i₁, v₁, hv₁⟩
    rcases hc.1 (w ⟨n, Nat.lt_succ_self n⟩) with ⟨i₂, x₂, hx₂⟩
    rcases I.directed i₁ i₂ with ⟨j, hj₁, hj₂⟩
    let v : Fin (n + 1) → (F.obj j).Carrier := fun k =>
      if h : k.val < n then
        (F.map hj₁).toFun (v₁ ⟨k.val, h⟩)
      else
        (F.map hj₂).toFun x₂
    refine ⟨j, v, fun k => ?_⟩
    dsimp only [v]
    rcases Decidable.em (k.val < n) with hk | hk
    · rw [dif_pos hk]
      have hcomm := congrArg (fun f : F2Lin (F.obj i₁) c.pt => f.toFun (v₁ ⟨k.val, hk⟩)) (c.comm hj₁)
      dsimp only [Vect2Cat] at hcomm
      rw [hcomm, hv₁ ⟨k.val, hk⟩]
    · rw [dif_neg hk]
      have heq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by
        rcases Nat.lt_succ_iff_lt_or_eq.mp k.isLt with hlt | h
        · exact absurd hlt hk
        · exact h)
      subst heq
      have hcomm := congrArg (fun f : F2Lin (F.obj i₂) c.pt => f.toFun x₂) (c.comm hj₂)
      dsimp only [Vect2Cat] at hcomm
      rw [hcomm, hx₂]

private theorem finVec2_compact (n : Nat) {I : DirPoset.{v}} {F : DirSys Vect2Cat.{v} I}
    (c : Cocone Vect2Cat.{v} F) (hc : IsF2Colim c) :
    IsCompactAt Vect2Cat.{v} (finVec2.{v} n) c := by
  constructor
  · intro f
    rcases lift_f2_vec c hc n (fun k => f.toFun (stdBasis n k)) with ⟨i, v, hv⟩
    let f' : F2Lin (finVec2.{v} n) (F.obj i) := {
      toFun := fun x => f2Sum (F.obj i) n (fun k => if x.down k then v k else (F.obj i).zero)
      map_add := fun a b => by
        cases a with | up fa =>
        cases b with | up fb =>
        rw [← f2Sum_add]
        congr 1
        funext k
        change (if xor (fa k) (fb k) then v k else (F.obj i).zero) =
          (F.obj i).add (if fa k then v k else (F.obj i).zero)
            (if fb k then v k else (F.obj i).zero)
        cases fa k <;> cases fb k
        · exact ((F.obj i).zero_add _).symm
        · exact ((F.obj i).zero_add _).symm
        · exact (f2_add_zero (F.obj i) _).symm
        · exact ((F.obj i).add_self _).symm
    }
    refine ⟨i, f', ?_⟩
    cases f with | mk ffun fadd =>
    dsimp only [Vect2Cat, f']
    congr 1
    funext x
    have h1 : (c.ι i).toFun (f2Sum (F.obj i) n (fun k => if x.down k then v k else (F.obj i).zero)) =
        f2Sum c.pt n (fun k => (c.ι i).toFun (if x.down k then v k else (F.obj i).zero)) :=
      f2Lin_map_f2Sum (c.ι i) n _
    have h2 : f2Sum c.pt n (fun k => (c.ι i).toFun (if x.down k then v k else (F.obj i).zero)) =
        f2Sum c.pt n (fun k => ({ toFun := ffun, map_add := fadd } : F2Lin (finVec2 n) c.pt).toFun
          (if x.down k then stdBasis n k else (finVec2 n).zero)) := by
      congr 1
      funext k
      cases hxk : x.down k
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, f2Lin_map_zero (c.ι i), f2Lin_map_zero]
      · rw [if_pos rfl, if_pos rfl]; exact hv k
    have h3 : f2Sum c.pt n (fun k => ({ toFun := ffun, map_add := fadd } : F2Lin (finVec2 n) c.pt).toFun
          (if x.down k then stdBasis n k else (finVec2 n).zero)) = ffun x := by
      rw [← f2Lin_map_f2Sum ({ toFun := ffun, map_add := fadd } : F2Lin (finVec2 n) c.pt) n,
          ← finVec2_decomp n x]
    exact Eq.trans (Eq.trans h1 h2) h3
  · intro i f₁ f₂ heq
    let P : Nat → I.Idx → Prop := fun m j =>
      ∃ (hij : I.le i j), ∀ (hm : m < n),
        (F.map hij).toFun (f₁.toFun (stdBasis n ⟨m, hm⟩)) =
        (F.map hij).toFun (f₂.toFun (stdBasis n ⟨m, hm⟩))
    have hmono : ∀ m j₁ j₂, I.le j₁ j₂ → P m j₁ → P m j₂ := fun m j₁ j₂ h12 ⟨hij, hpeq⟩ =>
      ⟨I.trans hij h12, fun hm => by
        have hmt := congrArg (fun g : F2Lin (F.obj i) (F.obj j₂) => g.toFun) (F.map_trans hij h12)
        dsimp only [Vect2Cat] at hmt
        rw [congrFun hmt (f₁.toFun (stdBasis n ⟨m, hm⟩)),
            congrFun hmt (f₂.toFun (stdBasis n ⟨m, hm⟩)), hpeq hm]⟩
    have hex : ∀ m, m < n → ∃ j, I.le i j ∧ P m j := fun m hm => by
      have hci : (c.ι i).toFun (f₁.toFun (stdBasis n ⟨m, hm⟩)) =
          (c.ι i).toFun (f₂.toFun (stdBasis n ⟨m, hm⟩)) :=
        congrFun (congrArg F2Lin.toFun heq) (stdBasis n ⟨m, hm⟩)
      rcases hc.2 i _ _ hci with ⟨j, hij, hj⟩
      exact ⟨j, hij, ⟨hij, fun _ => hj⟩⟩
    rcases dir_fin_exists_ge i P hmono n hex with ⟨j, hij, hPj⟩
    refine ⟨j, hij, ?_⟩
    dsimp only [Vect2Cat]
    congr 1
    funext x
    have hL : (F.map hij).toFun (f₁.toFun x) =
        f2Sum (F.obj j) n (fun k => (F.map hij).toFun (f₁.toFun
          (if x.down k then stdBasis n k else (finVec2 n).zero))) := by
      rw [← f2Lin_map_f2Sum (F.map hij) n, ← f2Lin_map_f2Sum f₁ n, ← finVec2_decomp n x]
    have hR : (F.map hij).toFun (f₂.toFun x) =
        f2Sum (F.obj j) n (fun k => (F.map hij).toFun (f₂.toFun
          (if x.down k then stdBasis n k else (finVec2 n).zero))) := by
      rw [← f2Lin_map_f2Sum (F.map hij) n, ← f2Lin_map_f2Sum f₂ n, ← finVec2_decomp n x]
    rw [hL, hR]
    congr 1
    funext k
    cases hxk : x.down k
    · rw [if_neg Bool.false_ne_true, f2Lin_map_zero f₁, f2Lin_map_zero f₂]
    · rw [if_pos rfl]
      rcases hPj k.val k.isLt with ⟨_, hpeq⟩
      exact hpeq k.isLt

private theorem part2_finDim_compact (V : F2Vec.{v}) (hV : IsFinDim2 V)
    (I : DirPoset.{v}) (F : DirSys Vect2Cat.{v} I) (c : Cocone Vect2Cat.{v} F)
    (hc : IsF2Colim c) : IsCompactAt Vect2Cat.{v} V c := by
  rcases hV with ⟨n, e, e', he'e, _⟩
  have hcomp := finVec2_compact n c hc
  have he'e_comp : Vect2Cat.comp e' e = Vect2Cat.id V := by
    dsimp only [Vect2Cat]; congr 1; funext x; exact he'e x
  constructor
  · intro f
    rcases hcomp.1 (Vect2Cat.comp f e') with ⟨i, g', hg'⟩
    refine ⟨i, Vect2Cat.comp g' e, ?_⟩
    rw [← Vect2Cat.comp_assoc, hg', Vect2Cat.comp_assoc, he'e_comp, Vect2Cat.comp_id]
  · intro i f₁ f₂ heq
    have heq' : Vect2Cat.comp (c.ι i) (Vect2Cat.comp f₁ e') =
        Vect2Cat.comp (c.ι i) (Vect2Cat.comp f₂ e') := by
      rw [← Vect2Cat.comp_assoc, ← Vect2Cat.comp_assoc, heq]
    rcases hcomp.2 i _ _ heq' with ⟨j, hij, hj⟩
    refine ⟨j, hij, ?_⟩
    dsimp only [Vect2Cat] at hj ⊢
    congr 1
    funext x
    have h := congrFun (congrArg F2Lin.toFun hj) (e.toFun x)
    dsimp only at h
    rw [he'e x] at h
    exact h

-- Concrete counterexample: constant complex `X_n = F₂` as colimit of bounded truncations
private def constF2Cx : ChainCx Vect2Cat.{v} where
  obj := fun _ => finVec2.{v} 1
  d := fun _ => Vect2Cat.zero _ _
  d_sq := fun _ => rfl

private def inWin (N : Nat) (n : Int) : Prop :=
  -(Int.ofNat N) ≤ n ∧ n ≤ Int.ofNat N

private instance decInWin (N : Nat) (n : Int) : Decidable (inWin N n) :=
  instDecidableAnd

private theorem inWin_mono {N M : Nat} (h : N ≤ M) {n : Int} (hw : inWin N n) : inWin M n :=
  ⟨Int.le_trans (Int.neg_le_neg (Int.ofNat_le.mpr h)) hw.1,
   Int.le_trans hw.2 (Int.ofNat_le.mpr h)⟩

private def truncObj (N : Nat) (n : Int) : F2Vec.{v} :=
  if inWin N n then finVec2.{v} 1 else finVec2.{v} 0

private def truncCx (N : Nat) : ChainCx Vect2Cat.{v} where
  obj := truncObj N
  d := fun _ => Vect2Cat.zero _ _
  d_sq := fun _ => rfl

private theorem finVec2_zero_eq (x y : (finVec2.{v} 0).Carrier) : x = y := by
  cases x; cases y
  apply congrArg ULift.up
  funext k
  exact k.elim0

private def castLin {V W : F2Vec.{v}} (h : V = W) : F2Lin V W :=
  h ▸ Vect2Cat.id V

private theorem castLin_comp_toFun {U V W : F2Vec.{v}} (h₁ : U = V) (h₂ : V = W) (x : U.Carrier) :
    (castLin h₂).toFun ((castLin h₁).toFun x) = (castLin (h₁.trans h₂)).toFun x := by
  cases h₁; cases h₂; rfl

private theorem castLin_refl_toFun {V : F2Vec.{v}} (h : V = V) (x : V.Carrier) :
    (castLin h).toFun x = x := by
  rfl

private theorem castLin_symm_comp {V W : F2Vec.{v}} (h : V = W) :
    Vect2Cat.comp (castLin h) (castLin h.symm) = Vect2Cat.id W := by
  cases h; rfl

private theorem castLin_toFun_inj {V W : F2Vec.{v}} (h : V = W) {x y : V.Carrier}
    (hxy : (castLin h).toFun x = (castLin h).toFun y) : x = y := by
  cases h; exact hxy

private theorem truncObj_pos {N : Nat} {n : Int} (hw : inWin N n) :
    truncObj.{v} N n = finVec2.{v} 1 :=
  if_pos hw

private theorem truncObj_neg {N : Nat} {n : Int} (hnw : ¬ inWin N n) :
    truncObj.{v} N n = finVec2.{v} 0 :=
  if_neg hnw

private def truncInclMap (N M : Nat) (h : N ≤ M) (n : Int) :
    F2Lin (truncObj.{v} N n) (truncObj.{v} M n) :=
  if hw : inWin N n then
    Vect2Cat.comp (castLin (truncObj_pos (inWin_mono h hw)).symm) (castLin (truncObj_pos hw))
  else
    Vect2Cat.zero _ _

private def truncToConstMap (N : Nat) (n : Int) :
    F2Lin (truncObj.{v} N n) (finVec2.{v} 1) :=
  if hw : inWin N n then
    castLin (truncObj_pos hw)
  else
    Vect2Cat.zero _ _

private theorem zero_lin_eq_of_eq_fin0 {V W : F2Vec.{v}} (h : V = finVec2.{v} 0)
    (f g : F2Lin V W) : f = g := by
  cases h
  cases f with | mk ff fa =>
  cases g with | mk gf ga =>
  congr 1
  funext x
  have hx : x = (finVec2.{v} 0).zero := finVec2_zero_eq x _
  rw [hx]
  exact Eq.trans (f2Lin_map_zero ⟨ff, fa⟩) (f2Lin_map_zero ⟨gf, ga⟩).symm

private def truncDirSys : ChainDirSys Vect2Cat.{v} natDirPoset.{v} where
  obj := fun N => truncCx N.down
  map := fun {N M} h => {
    map := fun n => truncInclMap N.down M.down h n
    comm := fun n => by
      dsimp only [truncCx, Vect2Cat]
      congr 1
      funext x
      exact (f2Lin_map_zero _).symm
  }
  map_refl := fun N n => by
    dsimp only [truncInclMap, truncCx]
    rcases Decidable.em (inWin N.down n) with hw | hw
    · rw [dif_pos hw]
      congr 1; funext x
      exact Eq.trans (castLin_comp_toFun _ _ x) (castLin_refl_toFun _ x)
    · rw [dif_neg hw]
      exact zero_lin_eq_of_eq_fin0 (truncObj_neg hw) _ _
  map_trans := fun {N M K} hNM hMK n => by
    dsimp only [truncInclMap, truncCx]
    rcases Decidable.em (inWin N.down n) with hwN | hwN
    · have hwM := inWin_mono hNM hwN
      rw [dif_pos hwN, dif_pos hwM, dif_pos hwN]
      congr 1; funext x
      dsimp only [Vect2Cat]
      rw [castLin_comp_toFun, castLin_comp_toFun, castLin_comp_toFun, castLin_comp_toFun]
    · rw [dif_neg hwN]
      exact zero_lin_eq_of_eq_fin0 (truncObj_neg hwN) _ _

private def truncCocone : ChainCocone Vect2Cat.{v} truncDirSys.{v} where
  pt := constF2Cx
  ι := fun N => {
    map := fun n => truncToConstMap N.down n
    comm := fun n => by
      dsimp only [constF2Cx, truncCx, Vect2Cat]
      congr 1
      funext x
      exact (f2Lin_map_zero _).symm
  }
  comm := fun {N M} h n => by
    dsimp only [truncDirSys, truncInclMap, truncToConstMap, truncCx]
    rcases Decidable.em (inWin N.down n) with hwN | hwN
    · have hwM := inWin_mono h hwN
      rw [dif_pos hwM, dif_pos hwN, dif_pos hwN]
      congr 1; funext x
      dsimp only [Vect2Cat]
      rw [castLin_comp_toFun, castLin_comp_toFun]; rfl
    · rw [dif_neg hwN]
      exact zero_lin_eq_of_eq_fin0 (truncObj_neg hwN) _ _

private theorem finVec2_isFinDim (n : Nat) : IsFinDim2 (finVec2.{v} n) :=
  ⟨n, Vect2Cat.id _, Vect2Cat.id _, fun _ => rfl, fun _ => rfl⟩

private theorem finVec2_one_id_ne_zero :
    Vect2Cat.id (finVec2.{v} 1) ≠ Vect2Cat.zero (finVec2.{v} 1) (finVec2.{v} 1) := by
  intro h
  have h1 := congrFun (congrArg F2Lin.toFun h) (ULift.up (fun _ => true))
  have h2 := congrFun (congrArg ULift.down h1) ⟨0, Nat.zero_lt_one⟩
  exact Bool.noConfusion h2

private theorem part2_3_counterexample :
    ∃ (F : ChainDirSys Vect2Cat.{v} natDirPoset.{v})
      (c : ChainCocone Vect2Cat.{v} F),
      (∀ n : Int, IsFinDim2 (c.pt.obj n)) ∧
      (∀ N : natDirPoset.{v}.Idx,
        IsBounded Vect2Cat.{v} (F.obj N) (-(Int.ofNat N.down)) (Int.ofNat N.down) ∧
        (∀ n : Int, IsFinDim2 ((F.obj N).obj n))) ∧
      (∀ n : Int, IsF2Colim (c.deg n)) ∧
      (¬ ∃ α : ColimKHom Vect2Cat.{v} c.pt F,
          colimKComp Vect2Cat.{v} c.pt c α = kHomMk Vect2Cat.{v} (chainMapId Vect2Cat.{v} c.pt)) ∧
      (∀ a b : Int, ¬ IsBounded Vect2Cat.{v} c.pt a b) := by
  refine ⟨truncDirSys, truncCocone, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact finVec2_isFinDim 1
  · intro N
    constructor
    · intro n hout
      have hnw : ¬ inWin N.down n := fun hw => by
        rcases hout with hlt | hgt
        · exact Int.not_le.mpr hlt hw.1
        · exact Int.not_le.mpr hgt hw.2
      exact zero_lin_eq_of_eq_fin0 (truncObj_neg hnw) _ _
    · intro n
      dsimp only [truncDirSys, truncCx, truncObj]
      split
      · exact finVec2_isFinDim 1
      · exact finVec2_isFinDim 0
  · intro n
    constructor
    · intro y
      let N : natDirPoset.{v}.Idx := ULift.up n.natAbs
      have hw : inWin N.down n := by
        dsimp only [inWin, N]
        cases n with
        | ofNat k =>
          exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg k)) (Int.natCast_nonneg k),
                 Int.le_refl _⟩
        | negSucc k =>
          constructor
          · exact Int.le_refl _
          · exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero k)) (Int.natCast_nonneg _)
      refine ⟨N, (castLin (truncObj_pos hw).symm).toFun y, ?_⟩
      dsimp only [ChainCocone.deg, truncCocone, truncToConstMap]
      rw [dif_pos hw]
      exact congrFun (congrArg F2Lin.toFun (castLin_symm_comp (truncObj_pos hw))) y
    · intro N x₁ x₂ hEq
      refine ⟨N, natDirPoset.refl N, ?_⟩
      have hrefl := congrArg F2Lin.toFun (truncDirSys.map_refl N n)
      dsimp only [ChainDirSys.deg, Vect2Cat] at hrefl ⊢
      rw [congrFun hrefl x₁, congrFun hrefl x₂]
      dsimp only [ChainCocone.deg, truncCocone, truncToConstMap] at hEq
      rcases Decidable.em (inWin N.down n) with hw | hw
      · rw [dif_pos hw] at hEq
        exact castLin_toFun_inj (truncObj_pos hw) hEq
      · exact castLin_toFun_inj (truncObj_neg hw) (finVec2_zero_eq _ _)
  · rintro ⟨α, hα⟩
    induction α using Quot.ind with | _ p =>
    have hhtpy : ChainHtpy Vect2Cat.{v}
        (chainMapComp Vect2Cat.{v} (truncCocone.ι p.1) p.2)
        (chainMapId Vect2Cat.{v} truncCocone.pt) :=
      kHom_exact Vect2Cat.{v} hα
    rcases hhtpy with ⟨h, hh⟩
    let n : Int := Int.ofNat p.1.down
    have hstep := hh n
    have hnw : ¬ inWin p.1.down (n + 1) := fun hw =>
      Int.not_le.mpr (Int.lt_add_one_iff.mpr (Int.le_refl n)) hw.2
    dsimp only [chainMapComp, chainMapId, truncCocone, constF2Cx, truncToConstMap] at hstep
    rw [dif_neg hnw] at hstep
    have hv := congrFun (congrArg F2Lin.toFun hstep) (ULift.up (fun _ => true))
    dsimp only [Vect2Cat] at hv
    have hz0 : (h (n + 1)).toFun (finVec2.{v} 1).zero = (finVec2.{v} 1).zero := f2Lin_map_zero (h (n + 1))
    rw [hz0, (finVec2 1).zero_add] at hv
    have hb := congrFun (congrArg ULift.down hv) ⟨0, Nat.zero_lt_one⟩
    exact Bool.noConfusion hb
  · intro _ b hb
    have hstep := hb (b + 1) (Or.inr (Int.lt_add_one_iff.mpr (Int.le_refl b)))
    exact finVec2_one_id_ne_zero hstep

-- ============================================================================
-- 5. Part 4: Exactness of Filtered Colimits on Cohomology in `Ch(Vect_{F₂})`
-- ============================================================================

private theorem part4_cohomology
    (I : DirPoset.{v}) (F : ChainDirSys Vect2Cat.{v} I)
    (c : ChainCocone Vect2Cat.{v} F) (hc : ∀ n : Int, IsF2Colim (c.deg n)) (n : Int) :
    (∀ z : (c.pt.obj n).Carrier, (c.pt.d n).toFun z = (c.pt.obj (n + 1)).zero →
      ∃ (i : I.Idx) (x : ((F.obj i).obj n).Carrier),
        ((F.obj i).d n).toFun x = ((F.obj i).obj (n + 1)).zero ∧
        ((c.ι i).map n).toFun x = z) ∧
    (∀ (i : I.Idx) (x : ((F.obj i).obj (n + 1)).Carrier) (y : (c.pt.obj n).Carrier),
      (c.pt.d n).toFun y = ((c.ι i).map (n + 1)).toFun x →
      ∃ (j : I.Idx) (hij : I.le i j) (w : ((F.obj j).obj n).Carrier),
        ((F.obj j).d n).toFun w = ((F.map hij).map (n + 1)).toFun x) := by
  constructor
  · intro z hz
    rcases (hc n).1 z with ⟨i, x, hx⟩
    dsimp only [ChainDirSys.deg, ChainCocone.deg] at x hx
    have hci : ((c.ι i).map (n + 1)).toFun (((F.obj i).d n).toFun x) =
        ((c.ι i).map (n + 1)).toFun ((F.obj i).obj (n + 1)).zero := by
      have hcomm := congrFun (congrArg F2Lin.toFun ((c.ι i).comm n)) x
      dsimp only [Vect2Cat] at hcomm
      rw [← hcomm, hx, hz, f2Lin_map_zero]
    rcases (hc (n + 1)).2 i _ _ hci with ⟨j, hij, hj⟩
    dsimp only [ChainDirSys.deg, ChainCocone.deg] at hj
    refine ⟨j, ((F.map hij).map n).toFun x, ?_, ?_⟩
    · have hcomm := congrFun (congrArg F2Lin.toFun ((F.map hij).comm n)) x
      dsimp only [Vect2Cat] at hcomm
      rw [hcomm, hj, f2Lin_map_zero]
    · have hcomm := congrFun (congrArg F2Lin.toFun (c.comm hij n)) x
      dsimp only [Vect2Cat] at hcomm
      rw [hcomm, hx]
  · intro i x y hy
    rcases (hc n).1 y with ⟨k, w₀, hw₀⟩
    dsimp only [ChainDirSys.deg, ChainCocone.deg] at w₀ hw₀
    rcases I.directed i k with ⟨l, hil, hkl⟩
    let w₁ := ((F.map hkl).map n).toFun w₀
    let x₁ := ((F.map hil).map (n + 1)).toFun x
    have hcl : ((c.ι l).map (n + 1)).toFun (((F.obj l).d n).toFun w₁) =
        ((c.ι l).map (n + 1)).toFun x₁ := by
      have hcomm1 := congrFun (congrArg F2Lin.toFun ((c.ι l).comm n)) w₁
      have hcomm2 := congrFun (congrArg F2Lin.toFun (c.comm hkl n)) w₀
      have hcomm3 := congrFun (congrArg F2Lin.toFun (c.comm hil (n + 1))) x
      dsimp only [Vect2Cat, w₁, x₁] at hcomm1 hcomm2 hcomm3 ⊢
      rw [← hcomm1, hcomm2, hw₀, hy, hcomm3]
    rcases (hc (n + 1)).2 l _ _ hcl with ⟨j, hlj, hj⟩
    dsimp only [ChainDirSys.deg, ChainCocone.deg] at hj
    refine ⟨j, I.trans hil hlj, ((F.map hlj).map n).toFun w₁, ?_⟩
    have hcomm := congrFun (congrArg F2Lin.toFun ((F.map hlj).comm n)) w₁
    have htrans := congrFun (congrArg F2Lin.toFun (F.map_trans hil hlj (n + 1))) x
    dsimp only [Vect2Cat, x₁] at hcomm htrans hj ⊢
    rw [hcomm, hj, ← htrans]

end OMA.P_mo_312870

-- ============================================================================
-- 6. Final Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_312870.main :=
  ⟨fun _Obj D _I X a b hb F c hcomp =>
    ⟨fun k => OMA.P_mo_312870.part1_dg D X a b hb F c hcomp k,
     OMA.P_mo_312870.part1_ch D X a b hb F c hcomp,
     OMA.P_mo_312870.part1_k D X a b hb F c hcomp⟩,
   ⟨fun V hV I F c hc => OMA.P_mo_312870.part2_finDim_compact V hV I F c hc,
    OMA.P_mo_312870.part2_3_counterexample⟩,
   fun I F c hc n => OMA.P_mo_312870.part4_cohomology I F c hc n⟩
