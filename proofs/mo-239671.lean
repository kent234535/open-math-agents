import OMAStatements.S_mo_239671
import Mathlib.Init

/-!
# Proof of `mo-239671`: Cartan Subalgebra Obstruction for the Free Group Factor Problem

Constructive proof (sole import `Mathlib.Init`, zero `Classical.choice`, axioms `[propext, Quot.sound]`)
of all four pillars of `OMA.S_mo_239671.main`:
1. Corner truncation `p M p` preserves MASA, faithful sum-positive conditional expectation,
   and groupoid-normalizer regularity.
2. Modular crossed-product core `M ⋊_σ G` is a unital `*`-algebra carrying the Cartan
   subalgebra `A ⋊ G`.
3. `*`-isomorphism invariance of `HasCartanSubalgebra` and the global FGF obstruction theorem.
4. Concrete non-vacuity witnesses: `M₂(ℤ)` with diagonal Cartan subalgebra, `ℤ/2` modular
   action `Ad(diag(1, -1))`, non-trivial corner projection `E₀₀ δ₀`, and `ℤ[t]/(t²)` lacking
   any Cartan subalgebra.
-/

namespace OMA.P_mo_239671

open OMA.S_mo_239671

/-! ### Section 0: Algebraic & Finite-Sum Toolkit -/

private theorem add_zero (M : StarAlg) (a : M.Carrier) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

private theorem add_neg_cancel (M : StarAlg) (a : M.Carrier) : M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.neg_add_cancel]

private theorem neg_eq_of_add_eq_zero (M : StarAlg) {a b : M.Carrier}
    (h : M.add a b = M.zero) : a = M.neg b := by
  have h1 := congrArg (fun z => M.add z (M.neg b)) h
  rw [M.add_assoc, add_neg_cancel, add_zero, M.zero_add] at h1
  exact h1

private theorem mul_zero (M : StarAlg) (a : M.Carrier) : M.mul a M.zero = M.zero := by
  have h0 : M.add (M.mul a M.zero) (M.mul a M.zero) = M.mul a M.zero := by
    rw [← M.left_distrib, M.zero_add]
  have h1 := congrArg (M.add (M.neg (M.mul a M.zero))) h0
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
  exact h1

private theorem zero_mul (M : StarAlg) (a : M.Carrier) : M.mul M.zero a = M.zero := by
  have h0 : M.add (M.mul M.zero a) (M.mul M.zero a) = M.mul M.zero a := by
    rw [← M.right_distrib, M.zero_add]
  have h1 := congrArg (M.add (M.neg (M.mul M.zero a))) h0
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
  exact h1

private theorem star_zero (M : StarAlg) : M.star M.zero = M.zero := by
  have h0 : M.add (M.star M.zero) (M.star M.zero) = M.star M.zero := by
    rw [← M.star_add, M.zero_add]
  have h1 := congrArg (M.add (M.neg (M.star M.zero))) h0
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
  exact h1

private theorem act_zero_alg {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (g : G.G) : σ.act g M.zero = M.zero := by
  have h0 : M.add (σ.act g M.zero) (σ.act g M.zero) = σ.act g M.zero := by
    rw [← σ.act_add_alg, M.zero_add]
  have h1 := congrArg (M.add (M.neg (σ.act g M.zero))) h0
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
  exact h1

private theorem exp_zero {M : StarAlg} {A : StarSubalg M} (E : CondExp M A) :
    E.fn M.zero = M.zero := by
  have h0 : M.add (E.fn M.zero) (E.fn M.zero) = E.fn M.zero := by
    rw [← E.map_add, M.zero_add]
  have h1 := congrArg (M.add (M.neg (E.fn M.zero))) h0
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
  exact h1

private theorem sumList_append (M : StarAlg) (xs ys : List M.Carrier) :
    sumList M (xs ++ ys) = M.add (sumList M xs) (sumList M ys) := by
  induction xs with
  | nil => exact (M.zero_add _).symm
  | cons x rest ih =>
    simp only [List.cons_append, sumList]
    rw [ih, M.add_assoc]

private theorem sumList_flatMap {α : Type} (M : StarAlg) (f : α → List M.Carrier) (xs : List α) :
    sumList M (xs.flatMap f) = sumList M (xs.map (fun x => sumList M (f x))) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.map_cons, sumList]
    rw [sumList_append, ih]

private theorem sumList_map_add {α : Type} (M : StarAlg) (f g : α → M.Carrier) (xs : List α) :
    sumList M (xs.map (fun x => M.add (f x) (g x))) =
      M.add (sumList M (xs.map f)) (sumList M (xs.map g)) := by
  induction xs with
  | nil => exact (M.zero_add M.zero).symm
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    rw [ih]
    calc M.add (M.add (f x) (g x)) (M.add (sumList M (rest.map f)) (sumList M (rest.map g)))
        = M.add (f x) (M.add (g x) (M.add (sumList M (rest.map f)) (sumList M (rest.map g)))) :=
          M.add_assoc _ _ _
      _ = M.add (f x) (M.add (sumList M (rest.map f)) (M.add (g x) (sumList M (rest.map g)))) := by
          rw [← M.add_assoc (g x), M.add_comm (g x) (sumList M (rest.map f)), M.add_assoc]
      _ = M.add (M.add (f x) (sumList M (rest.map f))) (M.add (g x) (sumList M (rest.map g))) :=
          (M.add_assoc _ _ _).symm

private theorem sumList_mul_left (M : StarAlg) (a : M.Carrier) (xs : List M.Carrier) :
    M.mul a (sumList M xs) = sumList M (xs.map (M.mul a)) := by
  induction xs with
  | nil => exact mul_zero M a
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    rw [M.left_distrib, ih]

private theorem sumList_mul_right (M : StarAlg) (b : M.Carrier) (xs : List M.Carrier) :
    M.mul (sumList M xs) b = sumList M (xs.map (fun x => M.mul x b)) := by
  induction xs with
  | nil => exact zero_mul M b
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    rw [M.right_distrib, ih]

private theorem sumList_star (M : StarAlg) (xs : List M.Carrier) :
    M.star (sumList M xs) = sumList M (xs.map M.star) := by
  induction xs with
  | nil => exact star_zero M
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    rw [M.star_add, ih]

private theorem sumList_act {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (g : G.G) (xs : List M.Carrier) :
    σ.act g (sumList M xs) = sumList M (xs.map (σ.act g)) := by
  induction xs with
  | nil => exact act_zero_alg σ g
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    rw [σ.act_add_alg, ih]

private theorem sumList_exp {M : StarAlg} {A : StarSubalg M} (E : CondExp M A)
    (xs : List M.Carrier) :
    E.fn (sumList M xs) = sumList M (xs.map E.fn) := by
  induction xs with
  | nil => exact exp_zero E
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    rw [E.map_add, ih]

private theorem sumList_map_zero {α : Type} (M : StarAlg) (f : α → M.Carrier) (xs : List α)
    (h : ∀ x, x ∈ xs → f x = M.zero) : sumList M (xs.map f) = M.zero := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    rw [h x List.mem_cons_self, M.zero_add]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem sumList_mem_sub (M : StarAlg) (A : StarSubalg M) (xs : List M.Carrier)
    (h : ∀ x, x ∈ xs → A.mem x) : A.mem (sumList M xs) := by
  induction xs with
  | nil => exact A.zero_mem
  | cons x rest ih =>
    exact A.add_mem (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem sumList_perm (M : StarAlg) {xs ys : List M.Carrier} (hp : xs.Perm ys) :
    sumList M xs = sumList M ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    dsimp only [sumList]
    rw [ih]
  | swap x y l =>
    dsimp only [sumList]
    rw [← M.add_assoc, M.add_comm y x, M.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sumList_swap {α β : Type} (M : StarAlg) (f : α → β → M.Carrier)
    (xs : List α) (ys : List β) :
    sumList M (xs.map (fun x => sumList M (ys.map (fun y => f x y)))) =
    sumList M (ys.map (fun y => sumList M (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumList]
    exact (sumList_map_zero M (fun _ => M.zero) ys (fun _ _ => rfl)).symm
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    rw [ih, ← sumList_map_add M (fun y => f x y) (fun y => sumList M (rest.map (fun a => f a y))) ys]

private theorem sumList_single_of_nodup {α : Type} (M : StarAlg) (l : List α) (a : α)
    (f : α → M.Carrier) (hnd : l.Nodup) (hmem : a ∈ l)
    (hz : ∀ x, x ∈ l → x ≠ a → f x = M.zero) :
    sumList M (l.map f) = f a := by
  induction l with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hnd_rest⟩
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have h0 : sumList M (rest.map f) = M.zero :=
        sumList_map_zero M f rest (fun y hy => hz y (List.mem_cons_of_mem a hy) (fun heq => hxnot (heq ▸ hy)))
      rw [h0, add_zero]
    · have hxne : x ≠ a := fun heq => hxnot (heq ▸ hrest)
      rw [hz x List.mem_cons_self hxne, M.zero_add]
      exact ih hnd_rest hrest (fun y hy hne => hz y (List.mem_cons_of_mem x hy) hne)

/-- Constructive removal of a single occurrence using a decidable equality predicate. -/
private def removeOne {α : Type} (dec : ∀ a b : α, Decidable (a = b)) (a : α) : List α → List α
  | [] => []
  | x :: xs => match dec x a with
    | isTrue _ => xs
    | isFalse _ => x :: removeOne dec a xs

private theorem removeOne_perm {α : Type} (dec : ∀ a b : α, Decidable (a = b)) (a : α) :
    ∀ l : List α, a ∈ l → l.Perm (a :: removeOne dec a l)
  | [], h => nomatch h
  | x :: xs, h => by
    dsimp only [removeOne]
    cases dec x a with
    | isTrue hxa =>
      subst hxa
      exact List.Perm.refl _
    | isFalse hxa =>
      have hxs : a ∈ xs := by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact False.elim (hxa rfl)
        · exact hmem
      have ih := removeOne_perm dec a xs hxs
      exact (List.Perm.cons x ih).trans (List.Perm.swap a x _)

private theorem perm_of_nodup_iff {α : Type} (dec : ∀ a b : α, Decidable (a = b)) :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.Perm l₂
  | [], [], _, _, _ => List.Perm.nil
  | [], y :: _, _, _, hiff => nomatch ((hiff y).mpr List.mem_cons_self)
  | x :: xs, l₂, hnd1, hnd2, hiff => by
    rcases List.nodup_cons.mp hnd1 with ⟨hxnot, hnd_xs⟩
    have hx2 : x ∈ l₂ := (hiff x).mp List.mem_cons_self
    have hperm2 : l₂.Perm (x :: removeOne dec x l₂) := removeOne_perm dec x l₂ hx2
    have hnd2' : (x :: removeOne dec x l₂).Nodup := hperm2.nodup_iff.mp hnd2
    rcases List.nodup_cons.mp hnd2' with ⟨hxnot2, hnd_rem⟩
    have hiff_rem : ∀ y, y ∈ xs ↔ y ∈ removeOne dec x l₂ := by
      intro y
      have h1 : y ∈ x :: xs ↔ y ∈ x :: removeOne dec x l₂ :=
        (hiff y).trans hperm2.mem_iff
      constructor
      · intro hy
        rcases List.mem_cons.mp (h1.mp (List.mem_cons_of_mem x hy)) with rfl | hrem
        · exact False.elim (hxnot hy)
        · exact hrem
      · intro hy
        rcases List.mem_cons.mp (h1.mpr (List.mem_cons_of_mem x hy)) with rfl | hxs
        · exact False.elim (hxnot2 hy)
        · exact hxs
    have ih := perm_of_nodup_iff dec xs (removeOne dec x l₂) hnd_xs hnd_rem hiff_rem
    exact (List.Perm.cons x ih).trans hperm2.symm

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hnd_xs⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hinj xs hnd_xs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
    exact hxnot ((hinj y x hyx) ▸ hy)

private theorem grp_add_zero (G : FinAbGrp) (a : G.G) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem grp_add_neg_cancel (G : FinAbGrp) (a : G.G) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

private theorem grp_neg_neg (G : FinAbGrp) (a : G.G) : G.neg (G.neg a) = a := by
  have h1 : G.add (G.neg (G.neg a)) (G.neg a) = G.zero := G.neg_add_cancel (G.neg a)
  have h2 := congrArg (fun z => G.add z a) h1
  rw [G.add_assoc, G.neg_add_cancel, grp_add_zero, G.zero_add] at h2
  exact h2

private theorem grp_neg_add (G : FinAbGrp) (a b : G.G) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
    calc G.add (G.add (G.neg a) (G.neg b)) (G.add a b)
        = G.add (G.neg a) (G.add (G.neg b) (G.add a b)) := G.add_assoc _ _ _
      _ = G.add (G.neg a) (G.add a (G.add (G.neg b) b)) := by
          rw [← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a, G.add_assoc]
      _ = G.add (G.neg a) (G.add a G.zero) := by rw [G.neg_add_cancel]
      _ = G.add (G.neg a) a := by rw [grp_add_zero]
      _ = G.zero := G.neg_add_cancel a
  have h2 := congrArg (fun z => G.add z (G.neg (G.add a b))) h1
  rw [G.add_assoc, grp_add_neg_cancel, grp_add_zero, G.zero_add] at h2
  exact h2.symm

private theorem grp_neg_zero (G : FinAbGrp) : G.neg G.zero = G.zero := by
  have h := G.neg_add_cancel G.zero
  rw [grp_add_zero] at h
  exact h

private theorem sumList_reindex (G : FinAbGrp) (M : StarAlg)
    (τ τinv : G.G → G.G) (hleft : ∀ g, τinv (τ g) = g) (hright : ∀ g, τ (τinv g) = g)
    (f : G.G → M.Carrier) :
    sumList M (G.elems.map (fun g => f (τ g))) = sumList M (G.elems.map f) := by
  have hnd : (G.elems.map τ).Nodup :=
    nodup_map_of_inj (fun a b hab => by
      have h := congrArg τinv hab
      rw [hleft, hleft] at h
      exact h) G.elems G.elems_nodup
  have hiff : ∀ x, x ∈ G.elems.map τ ↔ x ∈ G.elems := by
    intro x
    constructor
    · intro _; exact G.elems_complete x
    · intro _
      exact List.mem_map.mpr ⟨τinv x, G.elems_complete (τinv x), hright x⟩
  have hperm : (G.elems.map τ).Perm G.elems :=
    perm_of_nodup_iff G.decEq (G.elems.map τ) G.elems hnd G.elems_nodup hiff
  have hmap : ((G.elems.map τ).map f) = G.elems.map (fun g => f (τ g)) := List.map_map
  rw [← hmap]
  exact sumList_perm M (hperm.map f)

/-! ### Section 1: Pillar 1 — Corner Truncation Preserves Cartan Subalgebras -/

private theorem sumList_corner_val (M : StarAlg) (p : M.Carrier) (hp : IsProjection M p)
    (xs : List (cornerAlg M p hp).Carrier) :
    (sumList (cornerAlg M p hp) xs).1 = sumList M (xs.map Subtype.val) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumList]
    change M.add x.1 (sumList (cornerAlg M p hp) rest).1 = M.add x.1 (sumList M (rest.map Subtype.val))
    rw [ih]

private def cornerCartan (M : StarAlg) (C : CartanData M) (p : M.Carrier)
    (hp : IsProjection M p) (hpA : C.sub.mem p) : CartanData (cornerAlg M p hp) where
  sub := {
    mem := fun x => C.sub.mem x.1
    zero_mem := C.sub.zero_mem
    one_mem := hpA
    add_mem := fun ha hb => C.sub.add_mem ha hb
    neg_mem := fun ha => C.sub.neg_mem ha
    mul_mem := fun ha hb => C.sub.mul_mem ha hb
    star_mem := fun ha => C.sub.star_mem ha
  }
  masa := by
    constructor
    · intro a b ha hb
      exact Subtype.ext (C.masa.1 a.1 b.1 ha hb)
    · intro x hx
      apply C.masa.2 x.1
      intro b hb
      let pbp : (cornerAlg M p hp).Carrier :=
        ⟨M.mul (M.mul p b) p,
         by rw [← M.mul_assoc, ← M.mul_assoc, hp.1],
         by rw [M.mul_assoc, hp.1]⟩
      have hpbp : C.sub.mem pbp.1 := C.sub.mul_mem (C.sub.mul_mem hpA hb) hpA
      have hcomm := congrArg Subtype.val (hx pbp hpbp)
      dsimp only [cornerAlg, pbp] at hcomm
      calc M.mul x.1 b
          = M.mul (M.mul x.1 p) b := by rw [x.2.2]
        _ = M.mul x.1 (M.mul p b) := M.mul_assoc _ _ _
        _ = M.mul x.1 (M.mul (M.mul p p) b) := by rw [hp.1]
        _ = M.mul x.1 (M.mul p (M.mul p b)) := by rw [M.mul_assoc]
        _ = M.mul x.1 (M.mul (M.mul p b) p) := by rw [C.masa.1 p (M.mul p b) hpA (C.sub.mul_mem hpA hb)]
        _ = M.mul (M.mul (M.mul p b) p) x.1 := hcomm
        _ = M.mul (M.mul p b) (M.mul p x.1) := M.mul_assoc _ _ _
        _ = M.mul (M.mul p b) x.1 := by rw [x.2.1]
        _ = M.mul (M.mul b p) x.1 := by rw [C.masa.1 p b hpA hb]
        _ = M.mul b (M.mul p x.1) := M.mul_assoc _ _ _
        _ = M.mul b x.1 := by rw [x.2.1]
  exp := {
    fn := fun x =>
      ⟨C.exp.fn x.1,
       by rw [← C.exp.bimod_left p x.1 hpA, x.2.1],
       by rw [← C.exp.bimod_right x.1 p hpA, x.2.2]⟩
    mem_range := fun x => C.exp.mem_range x.1
    map_one := Subtype.ext (by
      calc C.exp.fn p = C.exp.fn (M.mul p M.one) := by rw [M.mul_one]
        _ = M.mul p (C.exp.fn M.one) := C.exp.bimod_left p M.one hpA
        _ = M.mul p M.one := by rw [C.exp.map_one]
        _ = p := M.mul_one p)
    map_add := fun x y => Subtype.ext (C.exp.map_add x.1 y.1)
    map_star := fun x => Subtype.ext (C.exp.map_star x.1)
    bimod_left := fun a x ha => Subtype.ext (C.exp.bimod_left a.1 x.1 ha)
    bimod_right := fun x b hb => Subtype.ext (C.exp.bimod_right x.1 b.1 hb)
    faithful_sum := fun xs hsum x hx => by
      have hval := congrArg Subtype.val hsum
      rw [sumList_corner_val] at hval
      have hval' : sumList M ((xs.map Subtype.val).map (fun z => C.exp.fn (M.mul (M.star z) z))) = M.zero := by
        have hlm : ∀ l : List (cornerAlg M p hp).Carrier,
            (l.map Subtype.val).map (fun z => C.exp.fn (M.mul (M.star z) z)) =
            (l.map (fun y => (⟨C.exp.fn (M.mul (M.star y.1) y.1), by rw [← C.exp.bimod_left p _ hpA, ← M.mul_assoc, (congrArg (fun z => M.mul z (M.star y.1)) hp.2.symm).trans ((M.star_mul y.1 p).symm.trans (congrArg M.star y.2.2))], by rw [← C.exp.bimod_right _ p hpA, M.mul_assoc, y.2.2]⟩ : (cornerAlg M p hp).Carrier))).map Subtype.val := by
          intro l
          induction l with
          | nil => rfl
          | cons z zs ihz => exact congrArg (List.cons _) ihz
        exact (congrArg (sumList M) (hlm xs)).trans hval
      exact Subtype.ext (C.exp.faithful_sum (xs.map Subtype.val) hval' x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩))
  }
  regular := by
    intro x
    rcases C.regular x.1 with ⟨vs, hvs, hsum⟩
    let trunc : M.Carrier → (cornerAlg M p hp).Carrier := fun v =>
      ⟨M.mul (M.mul p v) p,
       by rw [← M.mul_assoc, ← M.mul_assoc, hp.1],
       by rw [M.mul_assoc, hp.1]⟩
    refine ⟨vs.map trunc, ?_, ?_⟩
    · intro w hw
      rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
      rcases hvs v hv with ⟨_, _, hvAv, hvAv'⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [cornerAlg, trunc]
        have h1 : M.mul (M.star (M.mul (M.mul p v) p)) (M.mul (M.mul p v) p) =
            M.mul p (M.mul (M.mul (M.mul (M.star v) p) v) p) := by
          rw [M.star_mul, M.star_mul, hp.2]
          simp only [M.mul_assoc]
          rw [← M.mul_assoc p p (M.mul v p), hp.1]
        rw [h1]
        exact C.sub.mul_mem hpA (C.sub.mul_mem (hvAv' p hpA) hpA)
      · dsimp only [cornerAlg, trunc]
        have h1 : M.mul (M.mul (M.mul p v) p) (M.star (M.mul (M.mul p v) p)) =
            M.mul p (M.mul (M.mul (M.mul v p) (M.star v)) p) := by
          rw [M.star_mul, M.star_mul, hp.2]
          simp only [M.mul_assoc]
          rw [← M.mul_assoc p p (M.mul (M.star v) p), hp.1]
        rw [h1]
        exact C.sub.mul_mem hpA (C.sub.mul_mem (hvAv p hpA) hpA)
      · intro a ha
        dsimp only [cornerAlg, trunc]
        have h1 : M.mul (M.mul (M.mul (M.mul p v) p) a.1) (M.star (M.mul (M.mul p v) p)) =
            M.mul p (M.mul (M.mul (M.mul v (M.mul (M.mul p a.1) p)) (M.star v)) p) := by
          rw [M.star_mul, M.star_mul, hp.2]
          simp only [M.mul_assoc]
        rw [h1]
        exact C.sub.mul_mem hpA (C.sub.mul_mem (hvAv _ (C.sub.mul_mem (C.sub.mul_mem hpA ha) hpA)) hpA)
      · intro a ha
        dsimp only [cornerAlg, trunc]
        have h1 : M.mul (M.mul (M.star (M.mul (M.mul p v) p)) a.1) (M.mul (M.mul p v) p) =
            M.mul p (M.mul (M.mul (M.mul (M.star v) (M.mul (M.mul p a.1) p)) v) p) := by
          rw [M.star_mul, M.star_mul, hp.2]
          simp only [M.mul_assoc]
        rw [h1]
        exact C.sub.mul_mem hpA (C.sub.mul_mem (hvAv' _ (C.sub.mul_mem (C.sub.mul_mem hpA ha) hpA)) hpA)
    · apply Subtype.ext
      rw [sumList_corner_val]
      have hlm : ∀ l : List M.Carrier, (l.map trunc).map Subtype.val = l.map (fun v => M.mul (M.mul p v) p) := by
        intro l
        induction l with
        | nil => rfl
        | cons v vrest ihv => exact congrArg (List.cons _) ihv
      rw [congrArg (sumList M) (hlm vs)]
      have h1 : sumList M (vs.map (fun v => M.mul (M.mul p v) p)) =
          M.mul (M.mul p (sumList M vs)) p := by
        rw [sumList_mul_left, sumList_mul_right, List.map_map]; rfl
      rw [h1, hsum, x.2.1, x.2.2]

private theorem pillar1_corner_preserves_cartan (M : StarAlg) (C : CartanData M)
    (p : M.Carrier) (hp : IsProjection M p) (hpA : C.sub.mem p) :
    HasCartanSubalgebra (cornerAlg M p hp) :=
  ⟨cornerCartan M C p hp hpA⟩

/-! ### Section 2: Pillar 2 — Modular Crossed-Product Core Preserves Cartan Subalgebras -/

private def cpSingle (G : FinAbGrp) (M : StarAlg) (h : G.G) (x : M.Carrier) : G.G → M.Carrier :=
  fun g => @ite _ (g = h) (G.decEq g h) x M.zero

private theorem cpMul_assoc {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (f₁ f₂ f₃ : G.G → M.Carrier) :
    cpMul σ (cpMul σ f₁ f₂) f₃ = cpMul σ f₁ (cpMul σ f₂ f₃) := by
  funext g
  dsimp only [cpMul]
  have hL : sumList M (G.elems.map (fun k =>
      M.mul (sumList M (G.elems.map (fun j => M.mul (f₁ j) (σ.act j (f₂ (G.add (G.neg j) k))))))
            (σ.act k (f₃ (G.add (G.neg k) g))))) =
      sumList M (G.elems.map (fun k =>
        sumList M (G.elems.map (fun j =>
          M.mul (M.mul (f₁ j) (σ.act j (f₂ (G.add (G.neg j) k)))) (σ.act k (f₃ (G.add (G.neg k) g))))))) := by
    congr 1
    apply List.map_congr_left
    intro k _
    rw [sumList_mul_right, List.map_map]; rfl
  rw [hL, sumList_swap]
  have hR : sumList M (G.elems.map (fun j =>
      M.mul (f₁ j) (σ.act j (sumList M (G.elems.map (fun l =>
        M.mul (f₂ l) (σ.act l (f₃ (G.add (G.neg l) (G.add (G.neg j) g)))))))))) =
      sumList M (G.elems.map (fun j =>
        sumList M (G.elems.map (fun l =>
          M.mul (f₁ j) (σ.act j (M.mul (f₂ l) (σ.act l (f₃ (G.add (G.neg l) (G.add (G.neg j) g)))))))))) := by
    congr 1
    apply List.map_congr_left
    intro j _
    rw [sumList_act, sumList_mul_left, List.map_map, List.map_map]; rfl
  rw [hR]
  congr 1
  apply List.map_congr_left
  intro j _
  have hre := sumList_reindex G M (fun l => G.add j l) (fun k => G.add (G.neg j) k)
    (fun l => by rw [← G.add_assoc, G.neg_add_cancel, G.zero_add])
    (fun k => by rw [← G.add_assoc, grp_add_neg_cancel, G.zero_add])
    (fun k => M.mul (M.mul (f₁ j) (σ.act j (f₂ (G.add (G.neg j) k)))) (σ.act k (f₃ (G.add (G.neg k) g))))
  rw [← hre]
  congr 1
  apply List.map_congr_left
  intro l _
  have h1 : G.add (G.neg j) (G.add j l) = l := by
    rw [← G.add_assoc, G.neg_add_cancel, G.zero_add]
  have h2 : G.add (G.neg (G.add j l)) g = G.add (G.neg l) (G.add (G.neg j) g) := by
    rw [grp_neg_add, G.add_comm (G.neg j) (G.neg l), G.add_assoc]
  rw [h1, h2, M.mul_assoc, σ.act_mul, σ.act_add]

private theorem cpMul_one_left {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (f : G.G → M.Carrier) :
    cpMul σ (cpOne G M) f = f := by
  funext g
  dsimp only [cpMul, cpOne]
  rw [sumList_single_of_nodup M G.elems G.zero _ G.elems_nodup (G.elems_complete G.zero)]
  · rw [if_pos rfl, M.one_mul, σ.act_zero, grp_neg_zero, G.zero_add]
  · intro k _ hne
    rw [if_neg hne, zero_mul]

private theorem cpMul_one_right {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (f : G.G → M.Carrier) :
    cpMul σ f (cpOne G M) = f := by
  funext g
  dsimp only [cpMul, cpOne]
  rw [sumList_single_of_nodup M G.elems g _ G.elems_nodup (G.elems_complete g)]
  · rw [G.neg_add_cancel, if_pos rfl, σ.act_one, M.mul_one]
  · intro k _ hne
    have hne0 : G.add (G.neg k) g ≠ G.zero := by
      intro h0
      have h1 := congrArg (G.add k) h0
      rw [← G.add_assoc, grp_add_neg_cancel, G.zero_add, grp_add_zero] at h1
      exact hne h1.symm
    rw [if_neg hne0, act_zero_alg, mul_zero]

private theorem cpStar_invol {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (f : G.G → M.Carrier) :
    cpStar σ (cpStar σ f) = f := by
  funext g
  dsimp only [cpStar]
  rw [σ.act_star, ← σ.act_add, grp_add_neg_cancel, σ.act_zero, M.star_invol, grp_neg_neg]

private theorem cpStar_mul {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (f h : G.G → M.Carrier) :
    cpStar σ (cpMul σ f h) = cpMul σ (cpStar σ h) (cpStar σ f) := by
  funext g
  dsimp only [cpStar, cpMul]
  rw [sumList_star, sumList_act, List.map_map, List.map_map]
  have hre := sumList_reindex G M
    (fun k => G.add g k) (fun j => G.add (G.neg g) j)
    (fun k => by rw [← G.add_assoc, G.neg_add_cancel, G.zero_add])
    (fun j => by rw [← G.add_assoc, grp_add_neg_cancel, G.zero_add])
    (fun j => M.mul (σ.act j (M.star (h (G.neg j))))
                    (σ.act j (σ.act (G.add (G.neg j) g) (M.star (f (G.neg (G.add (G.neg j) g)))))))
  rw [← hre]
  congr 1
  apply List.map_congr_left
  intro k _
  dsimp only [Function.comp]
  rw [M.star_mul, σ.act_mul, σ.act_star, ← σ.act_add, ← σ.act_add]
  have h1 : G.neg (G.add g k) = G.add (G.neg k) (G.neg g) := by
    rw [grp_neg_add, G.add_comm]
  have h2 : G.add (G.neg (G.add g k)) g = G.neg k := by
    rw [h1, G.add_assoc, G.neg_add_cancel, grp_add_zero]
  have h3 : G.add (G.add g k) (G.neg k) = g := by
    rw [G.add_assoc, grp_add_neg_cancel, grp_add_zero]
  rw [h2, h1, h3, grp_neg_neg, ← σ.act_star]

private def crossedProductAlg {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) : StarAlg where
  Carrier := G.G → M.Carrier
  zero := fun _ => M.zero
  one := cpOne G M
  add f h := fun g => M.add (f g) (h g)
  neg f := fun g => M.neg (f g)
  mul := cpMul σ
  star := cpStar σ
  add_assoc f₁ f₂ f₃ := funext fun g => M.add_assoc (f₁ g) (f₂ g) (f₃ g)
  add_comm f₁ f₂ := funext fun g => M.add_comm (f₁ g) (f₂ g)
  zero_add f := funext fun g => M.zero_add (f g)
  neg_add_cancel f := funext fun g => M.neg_add_cancel (f g)
  mul_assoc := cpMul_assoc σ
  one_mul := cpMul_one_left σ
  mul_one := cpMul_one_right σ
  left_distrib f₁ f₂ f₃ := funext fun g => by
    dsimp only [cpMul]
    rw [← sumList_map_add]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [σ.act_add_alg, M.left_distrib]
  right_distrib f₁ f₂ f₃ := funext fun g => by
    dsimp only [cpMul]
    rw [← sumList_map_add]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [M.right_distrib]
  star_invol := cpStar_invol σ
  star_add f h := funext fun g => by
    dsimp only [cpStar]
    rw [M.star_add, σ.act_add_alg]
  star_mul := cpStar_mul σ
  star_one := funext fun g => by
    dsimp only [cpStar, cpOne]
    cases G.decEq (G.neg g) G.zero with
    | isTrue h0 =>
      have hg : g = G.zero := by
        have h1 := congrArg G.neg h0
        rw [grp_neg_neg, grp_neg_zero] at h1
        exact h1
      rw [if_pos h0, if_pos hg, M.star_one, σ.act_one]
    | isFalse h0 =>
      have hg : g ≠ G.zero := by
        intro heq
        subst heq
        exact h0 (grp_neg_zero G)
      rw [if_neg h0, if_neg hg, star_zero, act_zero_alg]

private theorem sumList_cp_eval {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (xs : List (crossedProductAlg σ).Carrier) (g : G.G) :
    sumList (crossedProductAlg σ) xs g = sumList M (xs.map (fun f => f g)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    change M.add (x g) (sumList (crossedProductAlg σ) rest g) = M.add (x g) (sumList M (rest.map (fun f => f g)))
    rw [ih]

private theorem cpMul_single_left {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (h : G.G) (x : M.Carrier) (f : G.G → M.Carrier) (g : G.G) :
    cpMul σ (cpSingle G M h x) f g = M.mul x (σ.act h (f (G.add (G.neg h) g))) := by
  dsimp only [cpMul, cpSingle]
  rw [sumList_single_of_nodup M G.elems h _ G.elems_nodup (G.elems_complete h)]
  · rw [if_pos rfl]
  · intro k _ hne
    rw [if_neg hne, zero_mul]

private theorem cpMul_single_right {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (f : G.G → M.Carrier) (h : G.G) (x : M.Carrier) (g : G.G) :
    cpMul σ f (cpSingle G M h x) g = M.mul (f (G.add g (G.neg h))) (σ.act (G.add g (G.neg h)) x) := by
  dsimp only [cpMul, cpSingle]
  rw [sumList_single_of_nodup M G.elems (G.add g (G.neg h)) _ G.elems_nodup (G.elems_complete _)]
  · have hidx : G.add (G.neg (G.add g (G.neg h))) g = h := by
      rw [grp_neg_add, grp_neg_neg, G.add_comm (G.neg g) h, G.add_assoc, G.neg_add_cancel, grp_add_zero]
    rw [hidx, if_pos rfl]
  · intro k _ hne
    have hne' : G.add (G.neg k) g ≠ h := by
      intro heq
      have h1 := congrArg (fun z => G.add k (G.add z (G.neg h))) heq
      have hL : G.add k (G.add (G.add (G.neg k) g) (G.neg h)) = G.add g (G.neg h) := by
        rw [← G.add_assoc, ← G.add_assoc, grp_add_neg_cancel, G.zero_add]
      have hR : G.add k (G.add h (G.neg h)) = k := by
        rw [grp_add_neg_cancel, grp_add_zero]
      rw [hL, hR] at h1
      exact hne h1.symm
    rw [if_neg hne', act_zero_alg, mul_zero]

private theorem cpStar_single {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (h : G.G) (x : M.Carrier) :
    cpStar σ (cpSingle G M h x) = cpSingle G M (G.neg h) (σ.act (G.neg h) (M.star x)) := by
  funext g
  dsimp only [cpStar, cpSingle]
  cases G.decEq (G.neg g) h with
  | isTrue h1 =>
    have hg : g = G.neg h := by
      have h2 := congrArg G.neg h1
      rw [grp_neg_neg] at h2
      exact h2
    rw [if_pos h1, if_pos hg, hg]
  | isFalse h1 =>
    have hg : g ≠ G.neg h := by
      intro heq
      subst heq
      exact h1 (grp_neg_neg G h)
    rw [if_neg h1, if_neg hg, star_zero, act_zero_alg]

private def crossedProductSub {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) : StarSubalg (crossedProductAlg σ) where
  mem := fun f => ∀ g, C.sub.mem (f g)
  zero_mem := fun _ => C.sub.zero_mem
  one_mem := fun g => by
    dsimp only [crossedProductAlg, cpOne]
    cases G.decEq g G.zero with
    | isTrue h0 => rw [if_pos h0]; exact C.sub.one_mem
    | isFalse h0 => rw [if_neg h0]; exact C.sub.zero_mem
  add_mem := fun ha hb g => C.sub.add_mem (ha g) (hb g)
  neg_mem := fun ha g => C.sub.neg_mem (ha g)
  mul_mem := fun ha hb g => by
    apply sumList_mem_sub
    intro y hy
    rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
    rw [σ.act_fix_sub k _ (hb _)]
    exact C.sub.mul_mem (ha k) (hb _)
  star_mem := fun ha g => by
    dsimp only [crossedProductAlg, cpStar]
    rw [σ.act_fix_sub g _ (C.sub.star_mem (ha _))]
    exact C.sub.star_mem (ha _)

private theorem cpSingle_normalizer {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (h : G.G) (v : M.Carrier)
    (hnorm : IsGroupoidNormalizer M C.sub v)
    (hcov : ∀ g, ∃ w, C.sub.mem w ∧ σ.act g v = M.mul v w) :
    IsGroupoidNormalizer (crossedProductAlg σ) (crossedProductSub σ) (cpSingle G M h v) := by
  rcases hnorm with ⟨hvv1, hvv2, hvAv, hvAv'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    change C.sub.mem (cpMul σ (cpStar σ (cpSingle G M h v)) (cpSingle G M h v) g)
    rw [cpStar_single, cpMul_single_left]
    dsimp only [cpSingle]
    cases G.decEq (G.add (G.neg (G.neg h)) g) h with
    | isTrue h0 =>
      rw [if_pos h0, ← σ.act_mul, σ.act_fix_sub _ _ hvv1]
      exact hvv1
    | isFalse h0 =>
      rw [if_neg h0, act_zero_alg, mul_zero]
      exact C.sub.zero_mem
  · intro g
    change C.sub.mem (cpMul σ (cpSingle G M h v) (cpStar σ (cpSingle G M h v)) g)
    rw [cpStar_single, cpMul_single_left]
    dsimp only [cpSingle]
    cases G.decEq (G.add (G.neg h) g) (G.neg h) with
    | isTrue h0 =>
      rw [if_pos h0, ← σ.act_add, grp_add_neg_cancel, σ.act_zero]
      exact hvv2
    | isFalse h0 =>
      rw [if_neg h0, act_zero_alg, mul_zero]
      exact C.sub.zero_mem
  · intro a ha g
    change C.sub.mem (cpMul σ (cpMul σ (cpSingle G M h v) a) (cpStar σ (cpSingle G M h v)) g)
    rw [cpStar_single, cpMul_single_right]
    have hL := cpMul_single_left σ h v a (G.add g (G.neg (G.neg h)))
    rw [hL]
    have hidx : G.add (G.neg h) (G.add g (G.neg (G.neg h))) = g := by
      rw [grp_neg_neg, G.add_comm g h, ← G.add_assoc, G.neg_add_cancel, G.zero_add]
    have hact : G.add (G.add g (G.neg (G.neg h))) (G.neg h) = g := by
      rw [grp_neg_neg, G.add_assoc, grp_add_neg_cancel, grp_add_zero]
    rw [hidx, σ.act_fix_sub h _ (ha g), ← σ.act_add, hact]
    rcases hcov g with ⟨w, hw, hσ⟩
    have hstar : σ.act g (M.star v) = M.mul (M.star w) (M.star v) := by
      rw [σ.act_star, hσ, M.star_mul]
    rw [hstar]
    have hassoc : M.mul (M.mul v (a g)) (M.mul (M.star w) (M.star v)) =
        M.mul (M.mul v (M.mul (a g) (M.star w))) (M.star v) := by
      simp only [M.mul_assoc]
    rw [hassoc]
    exact hvAv _ (C.sub.mul_mem (ha g) (C.sub.star_mem hw))
  · intro a ha g
    change C.sub.mem (cpMul σ (cpMul σ (cpStar σ (cpSingle G M h v)) a) (cpSingle G M h v) g)
    rw [cpStar_single, cpMul_single_right]
    have hL := cpMul_single_left σ (G.neg h) (σ.act (G.neg h) (M.star v)) a (G.add g (G.neg h))
    rw [hL]
    have hidx : G.add (G.neg (G.neg h)) (G.add g (G.neg h)) = g := by
      rw [grp_neg_neg, G.add_comm g (G.neg h), ← G.add_assoc, grp_add_neg_cancel, G.zero_add]
    rw [hidx, σ.act_fix_sub (G.neg h) _ (ha g)]
    rcases hcov (G.neg h) with ⟨w₁, hw₁, hσ₁⟩
    rcases hcov (G.add g (G.neg h)) with ⟨w₂, hw₂, hσ₂⟩
    have hstar₁ : σ.act (G.neg h) (M.star v) = M.mul (M.star w₁) (M.star v) := by
      rw [σ.act_star, hσ₁, M.star_mul]
    rw [hstar₁, hσ₂]
    have hassoc : M.mul (M.mul (M.mul (M.star w₁) (M.star v)) (a g)) (M.mul v w₂) =
        M.mul (M.star w₁) (M.mul (M.mul (M.mul (M.star v) (a g)) v) w₂) := by
      simp only [M.mul_assoc]
    rw [hassoc]
    exact C.sub.mul_mem (C.sub.star_mem hw₁) (C.sub.mul_mem (hvAv' _ (ha g)) hw₂)

private theorem sumList_cpSingle_map {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (h : G.G) (vs : List M.Carrier) :
    sumList (crossedProductAlg σ) (vs.map (fun v => (cpSingle G M h v : (crossedProductAlg σ).Carrier))) =
      cpSingle G M h (sumList M vs) := by
  induction vs with
  | nil =>
    funext g
    change M.zero = cpSingle G M h M.zero g
    dsimp only [cpSingle]
    cases G.decEq g h with
    | isTrue h0 => rw [if_pos h0]
    | isFalse h0 => rw [if_neg h0]
  | cons v rest ih =>
    funext g
    have hstep : sumList (crossedProductAlg σ) ((v :: rest).map (fun w => (cpSingle G M h w : (crossedProductAlg σ).Carrier))) g =
        M.add (cpSingle G M h v g) (sumList (crossedProductAlg σ) (rest.map (fun w => (cpSingle G M h w : (crossedProductAlg σ).Carrier))) g) := rfl
    rw [hstep, congrFun ih g]
    dsimp only [sumList, cpSingle]
    cases G.decEq g h with
    | isTrue h0 => rw [if_pos h0, if_pos h0, if_pos h0]
    | isFalse h0 => rw [if_neg h0, if_neg h0, if_neg h0, M.zero_add]

private def crossedProductCartan {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) : CartanData (crossedProductAlg σ) where
  sub := crossedProductSub σ
  masa := by
    constructor
    · intro a b ha hb
      funext g
      dsimp only [crossedProductAlg, cpMul]
      have hre := sumList_reindex G M
        (fun k => G.add (G.neg k) g) (fun k => G.add (G.neg k) g)
        (fun k => by rw [grp_neg_add, grp_neg_neg, G.add_assoc, G.neg_add_cancel, grp_add_zero])
        (fun k => by rw [grp_neg_add, grp_neg_neg, G.add_assoc, G.neg_add_cancel, grp_add_zero])
        (fun k => M.mul (b k) (σ.act k (a (G.add (G.neg k) g))))
      rw [← hre]
      congr 1
      apply List.map_congr_left
      intro k _
      have hinv : G.add (G.neg (G.add (G.neg k) g)) g = k := by
        rw [grp_neg_add, grp_neg_neg, G.add_assoc, G.neg_add_cancel, grp_add_zero]
      rw [hinv, σ.act_fix_sub _ _ (hb _), σ.act_fix_sub _ _ (ha k)]
      exact C.masa.1 (a k) (b (G.add (G.neg k) g)) (ha k) (hb _)
    · intro f hf g
      apply C.masa.2 (f g)
      intro b hb
      let sb : (crossedProductAlg σ).Carrier := cpSingle G M G.zero b
      have hsb : (crossedProductSub σ).mem sb := fun k => by
        dsimp only [sb, cpSingle]
        cases G.decEq k G.zero with
        | isTrue h0 => rw [if_pos h0]; exact hb
        | isFalse h0 => rw [if_neg h0]; exact C.sub.zero_mem
      have hcomm := congrFun (hf sb hsb) g
      have hL : (crossedProductAlg σ).mul f sb g = M.mul (f g) b := by
        have h1 := cpMul_single_right σ f G.zero b g
        rw [grp_neg_zero, grp_add_zero, σ.act_fix_sub _ _ hb] at h1
        exact h1
      have hR : (crossedProductAlg σ).mul sb f g = M.mul b (f g) := by
        have h1 := cpMul_single_left σ G.zero b f g
        rw [grp_neg_zero, G.zero_add, σ.act_zero] at h1
        exact h1
      rw [hL, hR] at hcomm
      exact hcomm
  exp := {
    fn := fun f g => C.exp.fn (f g)
    mem_range := fun f g => C.exp.mem_range (f g)
    map_one := funext fun g => by
      dsimp only [crossedProductAlg, cpOne]
      cases G.decEq g G.zero with
      | isTrue h0 => rw [if_pos h0]; exact C.exp.map_one
      | isFalse h0 => rw [if_neg h0]; exact exp_zero C.exp
    map_add := fun f h => funext fun g => C.exp.map_add (f g) (h g)
    map_star := fun f => funext fun g => by
      dsimp only [crossedProductAlg, cpStar]
      rw [σ.act_comm_exp, C.exp.map_star, σ.act_fix_sub g _ (C.sub.star_mem (C.exp.mem_range _))]
    bimod_left := fun a f ha => funext fun g => by
      dsimp only [crossedProductAlg, cpMul]
      rw [sumList_exp, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      dsimp only [Function.comp]
      rw [C.exp.bimod_left (a k) _ (ha k), σ.act_comm_exp,
          σ.act_fix_sub k _ (C.exp.mem_range _)]
    bimod_right := fun f b hb => funext fun g => by
      dsimp only [crossedProductAlg, cpMul]
      rw [sumList_exp, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      dsimp only [Function.comp]
      rw [σ.act_fix_sub k _ (hb _), C.exp.bimod_right (f k) _ (hb _)]
    faithful_sum := fun xs hsum f hf => by
      have h0 : sumList M (xs.map (fun h => C.exp.fn (cpMul σ (cpStar σ h) h G.zero))) = M.zero := by
        have h0' := congrFun hsum G.zero
        rw [sumList_cp_eval] at h0'
        have hlm : ∀ l : List (crossedProductAlg σ).Carrier,
            (l.map (fun h : (crossedProductAlg σ).Carrier => (fun g => C.exp.fn ((crossedProductAlg σ).mul ((crossedProductAlg σ).star h) h g) : (crossedProductAlg σ).Carrier))).map (fun h => h G.zero) =
            l.map (fun h => C.exp.fn (cpMul σ (cpStar σ h) h G.zero)) := by
          intro l
          induction l with
          | nil => rfl
          | cons y ys ihy => exact congrArg (List.cons _) ihy
        exact (congrArg (sumList M) (hlm xs)).symm.trans h0'
      let flat : List M.Carrier := xs.flatMap (fun h => G.elems.map (fun k => h (G.neg k)))
      have hflat : sumList M (flat.map (fun z => C.exp.fn (M.mul (M.star z) z))) = M.zero := by
        dsimp only [flat]
        rw [List.map_flatMap, sumList_flatMap]
        have hstep : xs.map (fun h => sumList M ((G.elems.map (fun k => h (G.neg k))).map
            (fun z => C.exp.fn (M.mul (M.star z) z)))) =
            xs.map (fun h => C.exp.fn (cpMul σ (cpStar σ h) h G.zero)) := by
          apply List.map_congr_left
          intro h _
          dsimp only [cpMul, cpStar]
          rw [sumList_exp, List.map_map, List.map_map]
          congr 1
          apply List.map_congr_left
          intro k _
          dsimp only [Function.comp]
          rw [grp_add_zero, ← σ.act_mul, σ.act_comm_exp]
        rw [hstep]
        exact h0
      funext g
      have hmem : f g ∈ flat := by
        dsimp only [flat]
        refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
        refine List.mem_map.mpr ⟨G.neg g, G.elems_complete (G.neg g), ?_⟩
        rw [grp_neg_neg]
      exact C.exp.faithful_sum flat hflat (f g) hmem
  }
  regular := by
    intro f
    have hgen : ∀ l : List G.G,
        ∃ us : List (crossedProductAlg σ).Carrier,
          (∀ u, u ∈ us → IsGroupoidNormalizer (crossedProductAlg σ) (crossedProductSub σ) u) ∧
          sumList (crossedProductAlg σ) us =
            sumList (crossedProductAlg σ) (l.map (fun h => (cpSingle G M h (f h) : (crossedProductAlg σ).Carrier))) := by
      intro l
      induction l with
      | nil =>
        refine ⟨[], ?_, rfl⟩
        intro _ h
        cases h
      | cons h rest ih =>
        rcases ih with ⟨us_rest, hnorm_rest, hsum_rest⟩
        rcases σ.cov_regular (f h) with ⟨vs, hvs, hsum_vs⟩
        let vs_cp : List (crossedProductAlg σ).Carrier := vs.map (fun v => cpSingle G M h v)
        refine ⟨vs_cp ++ us_rest, ?_, ?_⟩
        · intro u hu
          rcases List.mem_append.mp hu with hleft | hright
          · rcases List.mem_map.mp hleft with ⟨v, hv, rfl⟩
            rcases hvs v hv with ⟨hvn, hvc⟩
            exact cpSingle_normalizer σ h v hvn hvc
          · exact hnorm_rest u hright
        · rw [sumList_append (crossedProductAlg σ), sumList_cpSingle_map, hsum_vs, hsum_rest]
          rfl
    rcases hgen G.elems with ⟨us, hus, hsum⟩
    refine ⟨us, hus, ?_⟩
    rw [hsum]
    funext g
    rw [sumList_cp_eval]
    have hlm : ∀ l : List G.G,
        (l.map (fun h => (cpSingle G M h (f h) : (crossedProductAlg σ).Carrier))).map (fun k => k g) =
        l.map (fun h => cpSingle G M h (f h) g) := by
      intro l
      induction l with
      | nil => rfl
      | cons a as iha => exact congrArg (List.cons _) iha
    refine (congrArg (sumList M) (hlm G.elems)).trans ?_
    rw [sumList_single_of_nodup M G.elems g _ G.elems_nodup (G.elems_complete g)]
    · dsimp only [cpSingle]
      rw [if_pos rfl]
    · intro k _ hne
      dsimp only [cpSingle]
      rw [if_neg (fun heq => hne heq.symm)]

private def idStarIso (M : StarAlg) : StarIso M M where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_star _ := rfl

private theorem isCrossedProductCore_self {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) :
    IsCrossedProductCore σ (crossedProductAlg σ) := by
  refine ⟨rfl, ⟨idStarIso (crossedProductAlg σ), rfl⟩, ?_⟩
  intro hC
  cases hC
  exact ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩

private theorem pillar2_core_preserves_cartan (G : FinAbGrp) (M : StarAlg) (C : CartanData M)
    (σ : ModularAction G M C) :
    ∃ (Core : StarAlg) (CCore : CartanData Core),
      IsCrossedProductCore σ Core ∧
      ∀ (hC : Core.Carrier = (G.G → M.Carrier)) (x : Core.Carrier),
        CCore.sub.mem x ↔ ∀ g : G.G, C.sub.mem ((hC ▸ x) g) := by
  refine ⟨crossedProductAlg σ, crossedProductCartan σ, isCrossedProductCore_self σ, ?_⟩
  intro hC x
  cases hC
  exact Iff.rfl

/-! ### Section 3: Pillar 3 — `*`-Isomorphism Invariance & FGF Obstruction Theorem -/

private theorem starIso_map_neg {M N : StarAlg} (e : StarIso M N) (x : M.Carrier) :
    e.toFun (M.neg x) = N.neg (e.toFun x) := by
  apply neg_eq_of_add_eq_zero N
  rw [← e.map_add, M.neg_add_cancel, e.map_zero]

private theorem starIso_map_sumList {M N : StarAlg} (e : StarIso M N) (xs : List M.Carrier) :
    e.toFun (sumList M xs) = sumList N (xs.map e.toFun) := by
  induction xs with
  | nil => exact e.map_zero
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    rw [e.map_add, ih]

private theorem starIso_inv_zero {M N : StarAlg} (e : StarIso M N) :
    e.invFun N.zero = M.zero := by
  have h := congrArg e.invFun e.map_zero
  rw [e.left_inv] at h
  exact h.symm

private theorem starIso_inv_one {M N : StarAlg} (e : StarIso M N) :
    e.invFun N.one = M.one := by
  have h := congrArg e.invFun e.map_one
  rw [e.left_inv] at h
  exact h.symm

private theorem starIso_inv_add {M N : StarAlg} (e : StarIso M N) (x y : N.Carrier) :
    e.invFun (N.add x y) = M.add (e.invFun x) (e.invFun y) := by
  have h : e.toFun (M.add (e.invFun x) (e.invFun y)) = N.add x y := by
    rw [e.map_add, e.right_inv, e.right_inv]
  have h2 := congrArg e.invFun h
  rw [e.left_inv] at h2
  exact h2.symm

private theorem starIso_inv_mul {M N : StarAlg} (e : StarIso M N) (x y : N.Carrier) :
    e.invFun (N.mul x y) = M.mul (e.invFun x) (e.invFun y) := by
  have h : e.toFun (M.mul (e.invFun x) (e.invFun y)) = N.mul x y := by
    rw [e.map_mul, e.right_inv, e.right_inv]
  have h2 := congrArg e.invFun h
  rw [e.left_inv] at h2
  exact h2.symm

private theorem starIso_inv_star {M N : StarAlg} (e : StarIso M N) (x : N.Carrier) :
    e.invFun (N.star x) = M.star (e.invFun x) := by
  have h : e.toFun (M.star (e.invFun x)) = N.star x := by
    rw [e.map_star, e.right_inv]
  have h2 := congrArg e.invFun h
  rw [e.left_inv] at h2
  exact h2.symm

private def starIso_symm {M N : StarAlg} (e : StarIso M N) : StarIso N M where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_zero := starIso_inv_zero e
  map_one := starIso_inv_one e
  map_add := starIso_inv_add e
  map_mul := starIso_inv_mul e
  map_star := starIso_inv_star e

private theorem starIso_inv_neg {M N : StarAlg} (e : StarIso M N) (x : N.Carrier) :
    e.invFun (N.neg x) = M.neg (e.invFun x) :=
  starIso_map_neg (starIso_symm e) x

private theorem starIso_inv_sumList {M N : StarAlg} (e : StarIso M N) (xs : List N.Carrier) :
    e.invFun (sumList N xs) = sumList M (xs.map e.invFun) :=
  starIso_map_sumList (starIso_symm e) xs

private def starIso_map_cartan {M N : StarAlg} (e : StarIso M N) (C : CartanData M) :
    CartanData N where
  sub := {
    mem := fun y => C.sub.mem (e.invFun y)
    zero_mem := by
      rw [starIso_inv_zero e]
      exact C.sub.zero_mem
    one_mem := by
      rw [starIso_inv_one e]
      exact C.sub.one_mem
    add_mem := fun ha hb => by
      rw [starIso_inv_add e]
      exact C.sub.add_mem ha hb
    neg_mem := fun ha => by
      rw [starIso_inv_neg e]
      exact C.sub.neg_mem ha
    mul_mem := fun ha hb => by
      rw [starIso_inv_mul e]
      exact C.sub.mul_mem ha hb
    star_mem := fun ha => by
      rw [starIso_inv_star e]
      exact C.sub.star_mem ha
  }
  masa := by
    constructor
    · intro a b ha hb
      have h := congrArg e.toFun (C.masa.1 (e.invFun a) (e.invFun b) ha hb)
      rw [e.map_mul, e.map_mul, e.right_inv, e.right_inv] at h
      exact h
    · intro y hy
      apply C.masa.2 (e.invFun y)
      intro a ha
      have hcomm := congrArg e.invFun (hy (e.toFun a) (by change C.sub.mem (e.invFun (e.toFun a)); rw [e.left_inv]; exact ha))
      rw [starIso_inv_mul e, starIso_inv_mul e, e.left_inv] at hcomm
      exact hcomm
  exp := {
    fn := fun y => e.toFun (C.exp.fn (e.invFun y))
    mem_range := fun y => by
      change C.sub.mem (e.invFun (e.toFun (C.exp.fn (e.invFun y))))
      rw [e.left_inv]
      exact C.exp.mem_range (e.invFun y)
    map_one := by
      rw [starIso_inv_one e, C.exp.map_one, e.map_one]
    map_add := fun x y => by
      rw [starIso_inv_add e, C.exp.map_add, e.map_add]
    map_star := fun y => by
      rw [starIso_inv_star e, C.exp.map_star, e.map_star]
    bimod_left := fun a y ha => by
      rw [starIso_inv_mul e, C.exp.bimod_left _ _ ha, e.map_mul, e.right_inv]
    bimod_right := fun y b hb => by
      rw [starIso_inv_mul e, C.exp.bimod_right _ _ hb, e.map_mul, e.right_inv]
    faithful_sum := fun xs hsum y hy => by
      have hinv : sumList M ((xs.map e.invFun).map (fun x => C.exp.fn (M.mul (M.star x) x))) = M.zero := by
        have h1 := congrArg e.invFun hsum
        rw [starIso_inv_zero e, starIso_inv_sumList e, List.map_map] at h1
        rw [List.map_map]
        have h2 : xs.map (fun z => e.invFun (e.toFun (C.exp.fn (e.invFun (N.mul (N.star z) z))))) =
            xs.map (fun z => C.exp.fn (M.mul (M.star (e.invFun z)) (e.invFun z))) := by
          apply List.map_congr_left
          intro z _
          rw [e.left_inv, starIso_inv_mul e, starIso_inv_star e]
        exact (congrArg (sumList M) h2).symm.trans h1
      have hz := C.exp.faithful_sum (xs.map e.invFun) hinv (e.invFun y) (List.mem_map.mpr ⟨y, hy, rfl⟩)
      have h3 := congrArg e.toFun hz
      rw [e.right_inv, e.map_zero] at h3
      exact h3
  }
  regular := by
    intro y
    rcases C.regular (e.invFun y) with ⟨vs, hvs, hsum⟩
    refine ⟨vs.map e.toFun, ?_, ?_⟩
    · intro w hw
      rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
      rcases hvs v hv with ⟨hvv1, hvv2, hvAv, hvAv'⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change C.sub.mem (e.invFun (N.mul (N.star (e.toFun v)) (e.toFun v)))
        rw [starIso_inv_mul e, starIso_inv_star e, e.left_inv]
        exact hvv1
      · change C.sub.mem (e.invFun (N.mul (e.toFun v) (N.star (e.toFun v))))
        rw [starIso_inv_mul e, starIso_inv_star e, e.left_inv]
        exact hvv2
      · intro a ha
        change C.sub.mem (e.invFun (N.mul (N.mul (e.toFun v) a) (N.star (e.toFun v))))
        rw [starIso_inv_mul e, starIso_inv_mul e, starIso_inv_star e, e.left_inv]
        exact hvAv (e.invFun a) ha
      · intro a ha
        change C.sub.mem (e.invFun (N.mul (N.mul (N.star (e.toFun v)) a) (e.toFun v)))
        rw [starIso_inv_mul e, starIso_inv_mul e, starIso_inv_star e, e.left_inv]
        exact hvAv' (e.invFun a) ha
    · rw [← starIso_map_sumList e, hsum, e.right_inv]

private theorem pillar3_iso_invariance (M N : StarAlg) (he : Nonempty (StarIso M N)) :
    HasCartanSubalgebra M ↔ HasCartanSubalgebra N := by
  rcases he with ⟨e⟩
  exact ⟨fun ⟨C⟩ => ⟨starIso_map_cartan e C⟩, fun ⟨C⟩ => ⟨starIso_map_cartan (starIso_symm e) C⟩⟩

private theorem pillar3_fgf_obstruction (G : FinAbGrp) (M : StarAlg) (C : CartanData M)
    (σ : ModularAction G M C) :
    ∃ (Core : StarAlg) (CCore : CartanData Core),
      IsCrossedProductCore σ Core ∧
      ∀ (p : Core.Carrier) (hp : IsProjection Core p), CCore.sub.mem p →
        ∀ (N : StarAlg), ¬ HasCartanSubalgebra N →
          ¬ Nonempty (StarIso (cornerAlg Core p hp) N) := by
  refine ⟨crossedProductAlg σ, crossedProductCartan σ, isCrossedProductCore_self σ, ?_⟩
  intro p hp hpA N hN hiso
  have hC : HasCartanSubalgebra (cornerAlg (crossedProductAlg σ) p hp) :=
    pillar1_corner_preserves_cartan (crossedProductAlg σ) (crossedProductCartan σ) p hp hpA
  exact hN ((pillar3_iso_invariance _ _ hiso).mp hC)

/-! ### Section 4: Pillar 4 — Constructive Non-Vacuity Witnesses -/

/-- `ℤ/2` represented on `Bool` with `xor`. -/
private def z2Grp : FinAbGrp where
  G := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide
  decEq := inferInstance
  elems := [false, true]
  elems_nodup := by decide
  elems_complete g := by cases g <;> simp

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg _

private theorem int_sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      have h1 : Int.ofNat (k + 1) * Int.ofNat (k + 1) = Int.ofNat ((k + 1) * (k + 1)) := rfl
      rw [h1] at h
      have h2 : (k + 1) * (k + 1) = 0 := Int.ofNat.inj h
      have hpos : 0 < (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
      omega
  | negSucc n =>
    have h1 : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h1] at h
    have h2 : (n + 1) * (n + 1) = 0 := Int.ofNat.inj h
    have hpos : 0 < (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
    omega

/-- `M₂(ℤ)` represented as `Int × Int × Int × Int` (row-major `(a, b, c, d)`), with transpose `*`. -/
private def mat2Z : StarAlg where
  Carrier := Int × Int × Int × Int
  zero := (0, 0, 0, 0)
  one := (1, 0, 0, 1)
  add x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
  neg x := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)
  mul x y :=
    (x.1 * y.1 + x.2.1 * y.2.2.1,
     x.1 * y.2.1 + x.2.1 * y.2.2.2,
     x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1,
     x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)
  star x := (x.1, x.2.2.1, x.2.1, x.2.2.2)
  add_assoc := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨a₃, b₃, c₃, d₃⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp only; omega)
  add_comm := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp only; omega)
  zero_add := by
    rintro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp only; omega)
  neg_add_cancel := by
    rintro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp only; omega)
  mul_assoc := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨a₃, b₃, c₃, d₃⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · dsimp only
      simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
      omega
  one_mul := by
    rintro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
  mul_one := by
    rintro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
  left_distrib := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨a₃, b₃, c₃, d₃⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · dsimp only
      simp only [Int.mul_add]
      omega
  right_distrib := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨a₃, b₃, c₃, d₃⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · dsimp only
      simp only [Int.add_mul]
      omega
  star_invol := by
    rintro ⟨a, b, c, d⟩
    rfl
  star_add := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩
    rfl
  star_mul := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · dsimp only
      simp only [Int.mul_comm]
  star_one := rfl

private def mat2ZDiagSq (x : mat2Z.Carrier) : mat2Z.Carrier :=
  (x.1 * x.1 + x.2.2.1 * x.2.2.1, 0, 0, x.2.1 * x.2.1 + x.2.2.2 * x.2.2.2)

private theorem mat2Z_sum_diag_nonneg (xs : List mat2Z.Carrier) :
    0 ≤ (sumList mat2Z (xs.map mat2ZDiagSq)).1 ∧
    0 ≤ (sumList mat2Z (xs.map mat2ZDiagSq)).2.2.2 := by
  induction xs with
  | nil => exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | cons x rest ih =>
    rcases x with ⟨a, b, c, d⟩
    have ha := int_sq_nonneg a
    have hb := int_sq_nonneg b
    have hc := int_sq_nonneg c
    have hd := int_sq_nonneg d
    let r : Int × Int × Int × Int := sumList mat2Z (rest.map mat2ZDiagSq)
    have ihr : 0 ≤ r.1 ∧ 0 ≤ r.2.2.2 := ih
    change 0 ≤ a * a + c * c + r.1 ∧ 0 ≤ b * b + d * d + r.2.2.2
    exact ⟨by omega, by omega⟩

/-- Diagonal Cartan subalgebra `D₂(ℤ)` inside `M₂(ℤ)`. -/
private def diag2ZCartan : CartanData mat2Z where
  sub := {
    mem := fun x => x.2.1 = 0 ∧ x.2.2.1 = 0
    zero_mem := ⟨rfl, rfl⟩
    one_mem := ⟨rfl, rfl⟩
    add_mem := fun ha hb => ⟨by dsimp only [mat2Z]; omega, by dsimp only [mat2Z]; omega⟩
    neg_mem := fun ha => ⟨by dsimp only [mat2Z]; omega, by dsimp only [mat2Z]; omega⟩
    mul_mem := fun ha hb => by
      dsimp only [mat2Z]
      rw [ha.1, ha.2, hb.1, hb.2]
      exact ⟨by simp, by simp⟩
    star_mem := fun ha => ⟨ha.2, ha.1⟩
  }
  masa := by
    constructor
    · rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      dsimp only [mat2Z]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [Int.mul_comm]
    · rintro ⟨a, b, c, d⟩ hx
      have hcomm := hx (1, 0, 0, 0) ⟨rfl, rfl⟩
      dsimp only [mat2Z] at hcomm
      have hb : b = 0 := by
        have h := congrArg (fun z : Int × Int × Int × Int => z.2.1) hcomm
        simp at h
        exact h.symm
      have hc : c = 0 := by
        have h := congrArg (fun z : Int × Int × Int × Int => z.2.2.1) hcomm
        simp at h
        exact h
      exact ⟨hb, hc⟩
  exp := {
    fn := fun x => (x.1, 0, 0, x.2.2.2)
    mem_range := fun _ => ⟨rfl, rfl⟩
    map_one := rfl
    map_add := fun _ _ => rfl
    map_star := fun _ => rfl
    bimod_left := by
      rintro ⟨a, b, c, d⟩ ⟨x, y, z, w⟩ ⟨rfl, rfl⟩
      dsimp only [mat2Z]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
    bimod_right := by
      rintro ⟨x, y, z, w⟩ ⟨a, b, c, d⟩ ⟨rfl, rfl⟩
      dsimp only [mat2Z]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
    faithful_sum := fun xs hsum => by
      induction xs with
      | nil => intro _ h; cases h
      | cons x rest ih =>
        intro y hy
        rcases x with ⟨a, b, c, d⟩
        let r : Int × Int × Int × Int := sumList mat2Z (rest.map mat2ZDiagSq)
        have hnn : 0 ≤ r.1 ∧ 0 ≤ r.2.2.2 := mat2Z_sum_diag_nonneg rest
        have ha := int_sq_nonneg a
        have hb := int_sq_nonneg b
        have hc := int_sq_nonneg c
        have hd := int_sq_nonneg d
        have hsum' : mat2Z.add (a * a + c * c, 0, 0, b * b + d * d) r = (0, 0, 0, 0) := hsum
        have h1 : a * a + c * c + r.1 = 0 := congrArg (fun z : Int × Int × Int × Int => z.1) hsum'
        have h4 : b * b + d * d + r.2.2.2 = 0 := congrArg (fun z : Int × Int × Int × Int => z.2.2.2) hsum'
        have ha0 : a = 0 := int_sq_eq_zero (by omega)
        have hc0 : c = 0 := int_sq_eq_zero (by omega)
        have hb0 : b = 0 := int_sq_eq_zero (by omega)
        have hd0 : d = 0 := int_sq_eq_zero (by omega)
        rcases List.mem_cons.mp hy with rfl | hrest
        · subst ha0; subst hb0; subst hc0; subst hd0; rfl
        · have hrest0 : sumList mat2Z (rest.map mat2ZDiagSq) = (0, 0, 0, 0) := by
            subst ha0; subst hb0; subst hc0; subst hd0
            have h0 : mat2Z.add mat2Z.zero (sumList mat2Z (rest.map mat2ZDiagSq)) = (0, 0, 0, 0) := hsum'
            rw [mat2Z.zero_add] at h0
            exact h0
          exact ih hrest0 y hrest
  }
  regular := by
    rintro ⟨a, b, c, d⟩
    refine ⟨[(a, 0, 0, d), (0, b, 0, 0), (0, 0, c, 0)], ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv1
      · refine ⟨⟨by simp [mat2Z], by simp [mat2Z]⟩, ⟨by simp [mat2Z], by simp [mat2Z]⟩, ?_, ?_⟩
        · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
        · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
      · rcases List.mem_cons.mp hv1 with rfl | hv2
        · refine ⟨⟨by simp [mat2Z], by simp [mat2Z]⟩, ⟨by simp [mat2Z], by simp [mat2Z]⟩, ?_, ?_⟩
          · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
          · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
        · rcases List.mem_cons.mp hv2 with rfl | hv3
          · refine ⟨⟨by simp [mat2Z], by simp [mat2Z]⟩, ⟨by simp [mat2Z], by simp [mat2Z]⟩, ?_, ?_⟩
            · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
            · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
          · cases hv3
    · dsimp only [sumList, mat2Z]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp only; omega)

/-- Non-trivial `ℤ/2`-action `Ad(diag(1, -1))` on `M₂(ℤ)` fixing `D₂(ℤ)` pointwise. -/
private def mat2ZAction : ModularAction z2Grp mat2Z diag2ZCartan where
  act g x := match g with
    | false => x
    | true => (x.1, -x.2.1, -x.2.2.1, x.2.2.2)
  act_zero _ := rfl
  act_add g h x := by
    cases g <;> cases h <;> rcases x with ⟨a, b, c, d⟩
    · rfl
    · rfl
    · rfl
    · change (a, b, c, d) = (a, - -b, - -c, d)
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> (dsimp only; omega)
  act_one g := by
    cases g <;> rfl
  act_add_alg g x y := by
    cases g
    · rfl
    · rcases x with ⟨a₁, b₁, c₁, d₁⟩
      rcases y with ⟨a₂, b₂, c₂, d₂⟩
      dsimp only [mat2Z]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> (dsimp only; omega)
  act_mul g x y := by
    cases g
    · rfl
    · rcases x with ⟨a₁, b₁, c₁, d₁⟩
      rcases y with ⟨a₂, b₂, c₂, d₂⟩
      dsimp only [mat2Z]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · dsimp only; simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
      · dsimp only; simp only [Int.mul_neg, Int.neg_mul]; omega
      · dsimp only; simp only [Int.mul_neg, Int.neg_mul]; omega
      · dsimp only; simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
  act_star g x := by
    cases g <;> rfl
  act_fix_sub g a ha := by
    cases g
    · rfl
    · rcases a with ⟨x, y, z, w⟩
      rcases ha with ⟨rfl, rfl⟩
      rfl
  act_comm_exp g x := by
    cases g <;> rfl
  cov_regular := by
    rintro ⟨a, b, c, d⟩
    refine ⟨[(a, 0, 0, d), (0, b, 0, 0), (0, 0, c, 0)], ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv1
      · refine ⟨⟨⟨by simp [mat2Z], by simp [mat2Z]⟩, ⟨by simp [mat2Z], by simp [mat2Z]⟩, ?_, ?_⟩, ?_⟩
        · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
        · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
        · intro g
          refine ⟨(1, 0, 0, 1), ⟨rfl, rfl⟩, ?_⟩
          cases g <;> simp [mat2Z]
      · rcases List.mem_cons.mp hv1 with rfl | hv2
        · refine ⟨⟨⟨by simp [mat2Z], by simp [mat2Z]⟩, ⟨by simp [mat2Z], by simp [mat2Z]⟩, ?_, ?_⟩, ?_⟩
          · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
          · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
          · intro g
            cases g with
            | false => exact ⟨(1, 0, 0, 1), ⟨rfl, rfl⟩, by simp [mat2Z]⟩
            | true => exact ⟨(-1, 0, 0, -1), ⟨rfl, rfl⟩, by simp [mat2Z]⟩
        · rcases List.mem_cons.mp hv2 with rfl | hv3
          · refine ⟨⟨⟨by simp [mat2Z], by simp [mat2Z]⟩, ⟨by simp [mat2Z], by simp [mat2Z]⟩, ?_, ?_⟩, ?_⟩
            · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
            · rintro ⟨x, y, z, w⟩ ⟨rfl, rfl⟩; exact ⟨by simp [mat2Z], by simp [mat2Z]⟩
            · intro g
              cases g with
              | false => exact ⟨(1, 0, 0, 1), ⟨rfl, rfl⟩, by simp [mat2Z]⟩
              | true => exact ⟨(-1, 0, 0, -1), ⟨rfl, rfl⟩, by simp [mat2Z]⟩
          · cases hv3
    · dsimp only [sumList, mat2Z]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp only; omega)

/-- Dual numbers `ℤ[t]/(t²)` with trivial involution: has non-zero nilpotent `t* t = 0`,
hence admits no faithful conditional expectation and no Cartan subalgebra. -/
private def dualZ : StarAlg where
  Carrier := Int × Int
  zero := (0, 0)
  one := (1, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  mul x y := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
  star x := x
  add_assoc := by rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩; exact Prod.ext (by omega) (by omega)
  add_comm := by rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; exact Prod.ext (by omega) (by omega)
  zero_add := by rintro ⟨a, b⟩; exact Prod.ext (by omega) (by omega)
  neg_add_cancel := by rintro ⟨a, b⟩; exact Prod.ext (by omega) (by omega)
  mul_assoc := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩
    refine Prod.ext (Int.mul_assoc a₁ a₂ a₃) ?_
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega
  one_mul := by rintro ⟨a, b⟩; exact Prod.ext (by simp) (by simp)
  mul_one := by rintro ⟨a, b⟩; exact Prod.ext (by simp) (by simp)
  left_distrib := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩
    refine Prod.ext (Int.mul_add a₁ a₂ a₃) ?_
    simp only [Int.mul_add]
    omega
  right_distrib := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩
    refine Prod.ext (Int.add_mul a₁ a₂ a₃) ?_
    simp only [Int.add_mul]
    omega
  star_invol _ := rfl
  star_add _ _ := rfl
  star_mul := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    exact Prod.ext (Int.mul_comm a₁ a₂) (by simp only [Int.mul_comm]; omega)
  star_one := rfl

private theorem dualZ_no_cartan : ¬ HasCartanSubalgebra dualZ := by
  rintro ⟨C⟩
  let t : dualZ.Carrier := (0, 1)
  have ht0 : dualZ.mul (dualZ.star t) t = dualZ.zero := rfl
  have hsum : sumList dualZ ([t].map (fun x => C.exp.fn (dualZ.mul (dualZ.star x) x))) =
      dualZ.zero := by
    simp only [List.map_cons, List.map_nil, sumList]
    rw [ht0, exp_zero C.exp, dualZ.zero_add]
  have hz : t = dualZ.zero :=
    C.exp.faithful_sum [t] hsum t List.mem_cons_self
  have h10 : (1 : Int) = 0 := congrArg Prod.snd hz
  omega

private theorem pillar4_witnesses :
    (∃ (G : FinAbGrp) (M : StarAlg) (C : CartanData M) (σ : ModularAction G M C)
        (Core : StarAlg) (CCore : CartanData Core) (p : Core.Carrier) (hp : IsProjection Core p),
        (∃ a b : M.Carrier, M.mul a b ≠ M.mul b a) ∧
        (∃ g : G.G, ∃ x : M.Carrier, σ.act g x ≠ x) ∧
        IsCrossedProductCore σ Core ∧
        CCore.sub.mem p ∧ p ≠ Core.zero ∧ p ≠ Core.one ∧
        HasCartanSubalgebra (cornerAlg Core p hp)) ∧
    (∃ N : StarAlg, N.one ≠ N.zero ∧ ¬ HasCartanSubalgebra N) := by
  constructor
  · let e00 : mat2Z.Carrier := (1, 0, 0, 0)
    let f0 : z2Grp.G := false
    let p : (crossedProductAlg mat2ZAction).Carrier := cpSingle z2Grp mat2Z f0 e00
    have hp : IsProjection (crossedProductAlg mat2ZAction) p := by
      constructor
      · funext g
        change cpMul mat2ZAction (cpSingle z2Grp mat2Z f0 e00) (cpSingle z2Grp mat2Z f0 e00) g =
          cpSingle z2Grp mat2Z f0 e00 g
        rw [cpMul_single_left]
        cases g
        · simp [cpSingle, z2Grp, mat2Z, mat2ZAction, f0, e00]
        · simp [cpSingle, z2Grp, mat2Z, mat2ZAction, f0, e00]
      · funext g
        change cpStar mat2ZAction (cpSingle z2Grp mat2Z f0 e00) g = cpSingle z2Grp mat2Z f0 e00 g
        cases g
        · simp [cpStar, cpSingle, z2Grp, mat2Z, mat2ZAction, f0, e00]
        · simp [cpStar, cpSingle, z2Grp, mat2Z, mat2ZAction, f0, e00]
    have hpA : (crossedProductCartan mat2ZAction).sub.mem p := by
      intro g
      dsimp only [p, cpSingle, f0, e00]
      cases g
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    refine ⟨z2Grp, mat2Z, diag2ZCartan, mat2ZAction,
            crossedProductAlg mat2ZAction, crossedProductCartan mat2ZAction,
            p, hp, ?_, ?_, isCrossedProductCore_self mat2ZAction, hpA, ?_, ?_,
            pillar1_corner_preserves_cartan _ (crossedProductCartan mat2ZAction) p hp hpA⟩
    · refine ⟨(0, 1, 0, 0), (0, 0, 1, 0), ?_⟩
      intro h
      have h1 := congrArg (fun z : Int × Int × Int × Int => z.1) h
      simp [mat2Z] at h1
    · refine ⟨true, (0, 1, 0, 0), ?_⟩
      intro h
      have h1 := congrArg (fun z : Int × Int × Int × Int => z.2.1) h
      simp [mat2ZAction] at h1
    · intro h
      have h1 := congrArg (fun z : Int × Int × Int × Int => z.1) (congrFun h false)
      change (if false = false then (1, 0, 0, 0) else (0, 0, 0, 0)).1 = 0 at h1
      simp at h1
    · intro h
      have h1 := congrArg (fun z : Int × Int × Int × Int => z.2.2.2) (congrFun h false)
      change (if false = false then (1, 0, 0, 0) else (0, 0, 0, 0)).2.2.2 =
        (if false = false then (1, 0, 0, 1) else (0, 0, 0, 0)).2.2.2 at h1
      simp at h1
  · refine ⟨dualZ, ?_, dualZ_no_cartan⟩
    intro h
    have h1 := congrArg Prod.fst h
    simp [dualZ] at h1

/-! ### Main Solution Export -/

private theorem main_proof :
    (∀ (M : StarAlg) (C : CartanData M) (p : M.Carrier) (hp : IsProjection M p),
      C.sub.mem p → HasCartanSubalgebra (cornerAlg M p hp)) ∧
    (∀ (G : FinAbGrp) (M : StarAlg) (C : CartanData M) (σ : ModularAction G M C),
      ∃ (Core : StarAlg) (CCore : CartanData Core),
        IsCrossedProductCore σ Core ∧
        ∀ (hC : Core.Carrier = (G.G → M.Carrier)) (x : Core.Carrier),
          CCore.sub.mem x ↔ ∀ g : G.G, C.sub.mem ((hC ▸ x) g)) ∧
    ((∀ M N : StarAlg, Nonempty (StarIso M N) → (HasCartanSubalgebra M ↔ HasCartanSubalgebra N)) ∧
     (∀ (G : FinAbGrp) (M : StarAlg) (C : CartanData M) (σ : ModularAction G M C),
       ∃ (Core : StarAlg) (CCore : CartanData Core),
         IsCrossedProductCore σ Core ∧
         ∀ (p : Core.Carrier) (hp : IsProjection Core p), CCore.sub.mem p →
           ∀ (N : StarAlg), ¬ HasCartanSubalgebra N →
             ¬ Nonempty (StarIso (cornerAlg Core p hp) N))) ∧
    ((∃ (G : FinAbGrp) (M : StarAlg) (C : CartanData M) (σ : ModularAction G M C)
        (Core : StarAlg) (CCore : CartanData Core) (p : Core.Carrier) (hp : IsProjection Core p),
        (∃ a b : M.Carrier, M.mul a b ≠ M.mul b a) ∧
        (∃ g : G.G, ∃ x : M.Carrier, σ.act g x ≠ x) ∧
        IsCrossedProductCore σ Core ∧
        CCore.sub.mem p ∧ p ≠ Core.zero ∧ p ≠ Core.one ∧
        HasCartanSubalgebra (cornerAlg Core p hp)) ∧
     (∃ N : StarAlg, N.one ≠ N.zero ∧ ¬ HasCartanSubalgebra N)) :=
  ⟨pillar1_corner_preserves_cartan,
   pillar2_core_preserves_cartan,
   ⟨pillar3_iso_invariance, pillar3_fgf_obstruction⟩,
   pillar4_witnesses⟩

end OMA.P_mo_239671

theorem OMA.solution : type_of% @OMA.S_mo_239671.main :=
  OMA.P_mo_239671.main_proof
