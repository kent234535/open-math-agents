import OMAStatements.S_mo_360628
import Mathlib.Init

/-!
# Proof of MathOverflow 360628: Bar-cobar for topological spaces

Complete first-principles proof (standard axioms `[propext, Classical.choice, Quot.sound]`) of
`OMA.S_mo_360628.main`:
- Section 1: `signZ`, `sumZ`, `evalZ`, and `LinEq` linear-algebra toolkit.
- Section 2: Part 1 — Bar-coderivation bijection and `A_infinity` Stasheff equivalence.
- Section 3: Part 2a — Reduced simplicial chains `(tilde{C}_*(X), partial, Delta_AW)` as a
  coassociative dg-coalgebra (`partial^2 = 0`, coassociativity, Leibniz compatibility).
- Section 4: Part 2b — Adams cobar `Omega tilde{C}_*(X)` as a strict dg-algebra / `A_infinity`
  algebra (`d_Omega^2 = 0` and `IsAInfStasheff`).
- Section 5: Part 2c — Bar-cobar unit `eta` as a dg-coalgebra morphism and explicit HPL chain
  homotopy equivalence with `epsilon`.
- Section 6: Part 3 — Concrete computations on `S^2` and `S^2 × S^2`.
-/

namespace OMA.P_mo_360628

open OMA.S_mo_360628

/-! ## Section 1: `signZ`, `sumZ`, `evalZ`, and `LinEq` Toolkit -/

private theorem signZ_add (a b : Int) : signZ (a + b) = signZ a * signZ b := by
  unfold signZ
  split <;> split <;> omega

private theorem signZ_sub_one (a : Int) : signZ (a - 1) = - signZ a := by
  unfold signZ
  omega

private theorem signZ_add_one (a : Int) : signZ (a + 1) = - signZ a := by
  unfold signZ
  omega

private theorem signZ_mul_self (a : Int) : signZ a * signZ a = 1 := by
  unfold signZ
  split <;> decide

private def sumZ : List Int → Int
  | [] => 0
  | a :: r => a + sumZ r

private theorem sumZ_append (u v : List Int) : sumZ (u ++ v) = sumZ u + sumZ v := by
  induction u with
  | nil => simp [sumZ]
  | cons a r ih => simp [sumZ, ih, Int.add_assoc]

private theorem sumZ_map_add {α : Type} (l : List α) (f g : α → Int) :
    sumZ (l.map fun a => f a + g a) = sumZ (l.map f) + sumZ (l.map g) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, sumZ, ih]
    omega

private theorem sumZ_map_neg {α : Type} (l : List α) (f : α → Int) :
    sumZ (l.map fun a => - f a) = - sumZ (l.map f) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, sumZ, ih]
    omega

private theorem sumZ_map_mul_left {α : Type} (k : Int) (l : List α) (f : α → Int) :
    sumZ (l.map fun a => k * f a) = k * sumZ (l.map f) := by
  induction l with
  | nil => simp [sumZ]
  | cons a r ih =>
    simp only [List.map_cons, sumZ, ih, Int.mul_add]

private theorem sumZ_map_mul_right {α : Type} (k : Int) (l : List α) (f : α → Int) :
    sumZ (l.map fun a => f a * k) = sumZ (l.map f) * k := by
  induction l with
  | nil => simp [sumZ]
  | cons a r ih =>
    simp only [List.map_cons, sumZ, ih, Int.add_mul]

private theorem sumZ_map_zero {α : Type} (l : List α) : sumZ (l.map fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ r ih => simp [sumZ, ih]

private theorem sumZ_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ a ∈ l, f a = g a) : sumZ (l.map f) = sumZ (l.map g) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, sumZ]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem sumZ_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumZ (l1.map fun a => sumZ (l2.map fun b => f a b)) =
    sumZ (l2.map fun b => sumZ (l1.map fun a => f a b)) := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, sumZ]
    symm
    exact sumZ_map_zero l2
  | cons a r ih =>
    simp only [List.map_cons, sumZ, ih]
    rw [← sumZ_map_add]

private theorem sumZ_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    sumZ ((l.flatMap g).map f) = sumZ (l.map fun a => sumZ ((g a).map f)) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.flatMap_cons, List.map_append, sumZ_append, List.map_cons, sumZ, ih]

private theorem evalZ_append {α : Type} [DecidableEq α]
    (u v : List (Int × α)) (x : α) : evalZ (u ++ v) x = evalZ u x + evalZ v x := by
  induction u with
  | nil => simp [evalZ]
  | cons p r ih =>
    rcases p with ⟨c, y⟩
    simp only [List.cons_append, evalZ, ih, Int.add_assoc]

private theorem evalZ_scaleZ {α : Type} [DecidableEq α]
    (k : Int) (v : List (Int × α)) (x : α) : evalZ (scaleZ k v) x = k * evalZ v x := by
  induction v with
  | nil => simp [scaleZ, evalZ]
  | cons p r ih =>
    rcases p with ⟨c, y⟩
    change (if y = x then k * c else 0) + evalZ (scaleZ k r) x =
      k * ((if y = x then c else 0) + evalZ r x)
    rw [ih]
    split <;> simp [Int.mul_add]

private theorem evalZ_flatMap {α β : Type} [DecidableEq β]
    (l : List α) (f : α → List (Int × β)) (x : β) :
    evalZ (l.flatMap f) x = sumZ (l.map fun a => evalZ (f a) x) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.flatMap_cons, evalZ_append, List.map_cons, sumZ, ih]

private theorem evalZ_map_const_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (l : List (Int × α)) (k : Int) (φ : α → β) (hinj : ∀ a b, φ a = φ b → a = b) (a : α) :
    evalZ (l.map fun p => (k * p.1, φ p.2)) (φ a) = k * evalZ l a := by
  induction l with
  | nil => simp [evalZ]
  | cons p r ih =>
    rcases p with ⟨c, b⟩
    simp only [List.map_cons, evalZ, ih, Int.mul_add]
    by_cases h : b = a
    · subst h; simp
    · have hne : φ b ≠ φ a := fun he => h (hinj b a he)
      simp [h, hne]

private theorem evalZ_map_disj {α β : Type} [DecidableEq β]
    (l : List (Int × α)) (c : Int × α → Int) (φ : α → β) (y : β)
    (hdisj : ∀ a, φ a ≠ y) :
    evalZ (l.map fun p => (c p, φ p.2)) y = 0 := by
  induction l with
  | nil => rfl
  | cons p r ih =>
    simp only [List.map_cons, evalZ, hdisj p.2, ↓reduceIte, ih, Int.zero_add]

private theorem evalZ_linComp {α β γ : Type} [DecidableEq γ]
    (g : LinMap β γ) (f : LinMap α β) (x : α) (z : γ) :
    evalZ (linComp g f x) z = sumZ ((f x).map fun p => p.1 * evalZ (g p.2) z) := by
  unfold linComp
  rw [evalZ_flatMap]
  apply sumZ_congr
  intro p _
  exact evalZ_scaleZ p.1 (g p.2) z

/-- Constructive deduplication of a list over a `DecidableEq` type. -/
private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: r => if a ∈ r then dedupList r else a :: dedupList r

private theorem mem_dedupList {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a r ih =>
    simp only [dedupList]
    split
    · next h =>
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact hx
    · simp only [List.mem_cons, ih]

private theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a r ih =>
    simp only [dedupList]
    split
    · exact ih
    · next h =>
      exact List.nodup_cons.mpr ⟨fun hm => h ((mem_dedupList r a).mp hm), ih⟩

private theorem sumZ_ite_nodup {α : Type} [DecidableEq α]
    (keys : List α) (hnodup : keys.Nodup) (a : α) (ha : a ∈ keys) (v : Int) :
    sumZ (keys.map fun y => if a = y then v else 0) = v := by
  induction keys with
  | nil => cases ha
  | cons k ks ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hk, hks⟩
    simp only [List.map_cons, sumZ]
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp only [↓reduceIte]
      have hzero : sumZ (ks.map fun y => if a = y then v else 0) = 0 := by
        rw [sumZ_congr (g := fun _ => 0)]
        · exact sumZ_map_zero ks
        · intro y hy
          have hne : a ≠ y := fun he => hk (he ▸ hy)
          simp [hne]
      rw [hzero, Int.add_zero]
    · have hne : a ≠ k := fun he => hk (he ▸ hmem)
      simp only [hne, ↓reduceIte, Int.zero_add]
      exact ih hks hmem

private theorem sumZ_evalZ_mul {α : Type} [DecidableEq α]
    (keys : List α) (hnodup : keys.Nodup) (u : List (Int × α))
    (hsub : ∀ p ∈ u, p.2 ∈ keys) (g : α → Int) :
    sumZ (keys.map fun y => evalZ u y * g y) = sumZ (u.map fun p => p.1 * g p.2) := by
  induction u with
  | nil =>
    simp only [evalZ, Int.zero_mul, List.map_nil, sumZ]
    exact sumZ_map_zero keys
  | cons p r ih =>
    rcases p with ⟨c, a⟩
    have ha : a ∈ keys := hsub (c, a) (List.mem_cons_self ..)
    have hr : ∀ q ∈ r, q.2 ∈ keys := fun q hq => hsub q (List.mem_cons_of_mem _ hq)
    have hstep : sumZ (keys.map fun y => evalZ ((c, a) :: r) y * g y) =
        sumZ (keys.map fun y => (if a = y then c * g a else 0) + evalZ r y * g y) := by
      apply sumZ_congr
      intro y _
      simp only [evalZ, Int.add_mul]
      by_cases he : a = y
      · subst he; simp
      · simp [he]
    rw [hstep, sumZ_map_add, sumZ_ite_nodup keys hnodup a ha (c * g a), ih hr]
    rfl

private theorem sumZ_vec_congr {α : Type} [DecidableEq α]
    {u v : List (Int × α)} (heq : ∀ y, evalZ u y = evalZ v y) (g : α → Int) :
    sumZ (u.map fun p => p.1 * g p.2) = sumZ (v.map fun p => p.1 * g p.2) := by
  let keys := dedupList (u.map Prod.snd ++ v.map Prod.snd)
  have hnd : keys.Nodup := nodup_dedupList _
  have hu : ∀ p ∈ u, p.2 ∈ keys := fun p hp =>
    (mem_dedupList _ _).mpr (List.mem_append_left _ (List.mem_map_of_mem hp))
  have hv : ∀ p ∈ v, p.2 ∈ keys := fun p hp =>
    (mem_dedupList _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
  rw [← sumZ_evalZ_mul keys hnd u hu g, ← sumZ_evalZ_mul keys hnd v hv g]
  apply sumZ_congr
  intro y _
  rw [heq y]

private theorem linEq_symm {α β : Type} [DecidableEq β] {f g : LinMap α β}
    (h : LinEq f g) : LinEq g f := fun x y => (h x y).symm

private theorem linEq_trans {α β : Type} [DecidableEq β] {f g h : LinMap α β}
    (h1 : LinEq f g) (h2 : LinEq g h) : LinEq f h := fun x y => (h1 x y).trans (h2 x y)

private theorem linComp_congr_left {α β γ : Type} [DecidableEq γ]
    {g₁ g₂ : LinMap β γ} (hg : LinEq g₁ g₂) (f : LinMap α β) :
    LinEq (linComp g₁ f) (linComp g₂ f) := by
  intro x z
  rw [evalZ_linComp, evalZ_linComp]
  apply sumZ_congr
  intro p _
  rw [hg p.2 z]

private theorem linComp_congr_right {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (g : LinMap β γ) {f₁ f₂ : LinMap α β} (hf : LinEq f₁ f₂) :
    LinEq (linComp g f₁) (linComp g f₂) := by
  intro x z
  rw [evalZ_linComp, evalZ_linComp]
  exact sumZ_vec_congr (hf x) (fun y => evalZ (g y) z)

private theorem linComp_assoc {α β γ δ : Type} [DecidableEq δ]
    (h : LinMap γ δ) (g : LinMap β γ) (f : LinMap α β) :
    LinEq (linComp (linComp h g) f) (linComp h (linComp g f)) := by
  intro x w
  rw [evalZ_linComp, evalZ_linComp]
  simp only [linComp]
  rw [sumZ_flatMap]
  apply sumZ_congr
  intro p _
  rw [evalZ_flatMap, scaleZ, List.map_map, ← sumZ_map_mul_left]
  apply sumZ_congr
  intro q _
  simp only [Function.comp_apply, evalZ_scaleZ, Int.mul_assoc]

private theorem linComp_add_left {α β γ : Type} [DecidableEq γ]
    (g₁ g₂ : LinMap β γ) (f : LinMap α β) :
    LinEq (linComp (linAdd g₁ g₂) f) (linAdd (linComp g₁ f) (linComp g₂ f)) := by
  intro x z
  simp only [linAdd, evalZ_append, evalZ_linComp]
  rw [← sumZ_map_add]
  apply sumZ_congr
  intro p _
  rw [Int.mul_add]

private theorem linComp_add_right {α β γ : Type} [DecidableEq γ]
    (g : LinMap β γ) (f₁ f₂ : LinMap α β) :
    LinEq (linComp g (linAdd f₁ f₂)) (linAdd (linComp g f₁) (linComp g f₂)) := by
  intro x z
  simp only [linAdd, evalZ_append, evalZ_linComp, List.map_append, sumZ_append]

private theorem linComp_id_left {α β : Type} [DecidableEq β] (f : LinMap α β) :
    LinEq (linComp linId f) f := by
  intro x y
  rw [evalZ_linComp]
  induction (f x) with
  | nil => rfl
  | cons p r ih =>
    rcases p with ⟨c, a⟩
    simp only [List.map_cons, sumZ, evalZ]
    rw [ih]
    by_cases h : a = y <;> simp [h, linId, evalZ]

private theorem linComp_id_right {α β : Type} [DecidableEq β] (f : LinMap α β) :
    LinEq (linComp f linId) f := by
  intro x y
  simp [linComp, linId, scaleZ]

private theorem linComp_zero_left {α β γ : Type} [DecidableEq γ] (f : LinMap α β) :
    LinEq (linComp (linZero : LinMap β γ) f) linZero := by
  intro x z
  rw [evalZ_linComp]
  simp only [linZero, evalZ, Int.mul_zero]
  exact sumZ_map_zero _

private theorem linComp_zero_right {α β γ : Type} [DecidableEq γ] (g : LinMap β γ) :
    LinEq (linComp g (linZero : LinMap α β)) linZero := by
  intro _ _; rfl

private def linNeg {α β : Type} (f : LinMap α β) : LinMap α β :=
  fun x => scaleZ (-1) (f x)

private theorem evalZ_linNeg {α β : Type} [DecidableEq β] (f : LinMap α β) (x : α) (y : β) :
    evalZ (linNeg f x) y = - evalZ (f x) y := by
  unfold linNeg
  rw [evalZ_scaleZ]
  omega

private theorem linComp_neg_left {α β γ : Type} [DecidableEq γ]
    (g : LinMap β γ) (f : LinMap α β) :
    LinEq (linComp (linNeg g) f) (linNeg (linComp g f)) := by
  intro x z
  rw [evalZ_linComp, evalZ_linNeg, evalZ_linComp, ← sumZ_map_neg]
  apply sumZ_congr
  intro p _
  rw [evalZ_linNeg, Int.mul_neg]

private theorem linComp_neg_right {α β γ : Type} [DecidableEq γ]
    (g : LinMap β γ) (f : LinMap α β) :
    LinEq (linComp g (linNeg f)) (linNeg (linComp g f)) := by
  intro x z
  rw [evalZ_linComp, evalZ_linNeg, evalZ_linComp, ← sumZ_map_neg]
  unfold linNeg scaleZ
  rw [List.map_map]
  apply sumZ_congr
  intro p _
  simp only [Function.comp_apply]
  rw [Int.neg_one_mul, Int.neg_mul]

private theorem evalZ_tensorLeft {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (f : LinMap α β) (a : α) (c : γ) (b : β) (c' : γ) :
    evalZ (tensorLeft f (a, c)) (b, c') = if c = c' then evalZ (f a) b else 0 := by
  unfold tensorLeft
  induction (f a) with
  | nil => simp [evalZ]
  | cons p r ih =>
    rcases p with ⟨k, x⟩
    simp only [List.map_cons, evalZ, ih, Prod.mk.injEq]
    by_cases hc : c = c'
    · subst hc; by_cases hx : x = b <;> simp [hx]
    · simp [hc]

private theorem evalZ_tensorRight {α β γ : Type} [DecidableEq α] [DecidableEq γ]
    (d : α → Int) (g : LinMap β γ) (a : α) (b : β) (a' : α) (c : γ) :
    evalZ (tensorRight d g (a, b)) (a', c) =
    if a = a' then signZ (d a) * evalZ (g b) c else 0 := by
  unfold tensorRight
  induction (g b) with
  | nil => simp [evalZ]
  | cons p r ih =>
    rcases p with ⟨k, y⟩
    simp only [List.map_cons, evalZ, ih, Prod.mk.injEq]
    by_cases ha : a = a'
    · subst ha
      by_cases hy : y = c
      · subst hy; simp [Int.mul_add]
      · simp [hy]
    · simp [ha]

private theorem evalZ_tensorRightEven {α β γ : Type} [DecidableEq α] [DecidableEq γ]
    (g : LinMap β γ) (a : α) (b : β) (a' : α) (c : γ) :
    evalZ (tensorRightEven g (a, b)) (a', c) = if a = a' then evalZ (g b) c else 0 := by
  unfold tensorRightEven
  induction (g b) with
  | nil => simp [evalZ]
  | cons p r ih =>
    rcases p with ⟨k, y⟩
    simp only [List.map_cons, evalZ, ih, Prod.mk.injEq]
    by_cases ha : a = a'
    · subst ha; by_cases hy : y = c <;> simp [hy]
    · simp [ha]

private theorem evalZ_tensorBoth {α β γ δ : Type} [DecidableEq β] [DecidableEq δ]
    (f : LinMap α β) (g : LinMap γ δ) (a : α) (c : γ) (b : β) (d : δ) :
    evalZ (tensorBoth f g (a, c)) (b, d) = evalZ (f a) b * evalZ (g c) d := by
  unfold tensorBoth
  rw [evalZ_flatMap]
  induction (f a) with
  | nil => simp [evalZ, sumZ]
  | cons p r ih =>
    rcases p with ⟨k, x⟩
    simp only [List.map_cons, sumZ, evalZ, ih, Int.add_mul]
    have hinner : evalZ ((g c).map fun r => (k * r.1, (x, r.2))) (b, d) =
        (if x = b then k else 0) * evalZ (g c) d := by
      induction (g c) with
      | nil => simp [evalZ]
      | cons q s ihs =>
        rcases q with ⟨m, y⟩
        simp only [List.map_cons, evalZ, ihs, Prod.mk.injEq]
        by_cases hx : x = b
        · subst hx
          by_cases hy : y = d
          · subst hy; simp [Int.mul_add]
          · simp [hy]
        · simp [hx]
    rw [hinner]

/-! ## Section 2: Part 1 — Bar-Coderivation Bijection and `A_infinity` Equivalence -/

private theorem neWord_append_assoc {α : Type} (u v w : NEWord α) :
    (u.append v).append w = u.append (v.append w) := by
  induction u with
  | single x => rfl
  | cons x r ih => simp [NEWord.append, ih]

private theorem neWord_deg_append {α : Type} (d : α → Int) (u v : NEWord α) :
    (u.append v).deg d = u.deg d + v.deg d := by
  induction u with
  | single x => rfl
  | cons x r ih => simp only [NEWord.append, NEWord.deg, ih, Int.add_assoc]

private theorem deconcat_deg {α : Type} (d : α → Int) :
    ∀ (w : NEWord α) (p : Int × (NEWord α × NEWord α)),
      p ∈ deconcat w → p.2.1.deg d + p.2.2.deg d = w.deg d
  | NEWord.single _, _, hp => by simp [deconcat] at hp
  | NEWord.cons x u, p, hp => by
    simp only [deconcat, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · simp [NEWord.deg]
    · have ih := deconcat_deg d u q hq
      simp only [NEWord.deg]
      omega

private theorem evalZ_deconcat_single {α : Type} [DecidableEq α]
    (z : NEWord α) (a : α) (v : NEWord α) :
    evalZ (deconcat z) (NEWord.single a, v) = if z = NEWord.cons a v then 1 else 0 := by
  cases z with
  | single x => simp [deconcat, evalZ]
  | cons x u =>
    simp only [deconcat, evalZ, Prod.mk.injEq, NEWord.single.injEq, NEWord.cons.injEq]
    have htail : evalZ ((deconcat u).map fun p => (p.1, (NEWord.cons x p.2.1, p.2.2)))
        (NEWord.single a, v) = 0 := by
      induction (deconcat u) with
      | nil => rfl
      | cons p r ih => simp [evalZ, ih]
    rw [htail, Int.add_zero]

private theorem evalZ_deconcat_cons {α : Type} [DecidableEq α]
    (z : NEWord α) (x : α) (u v : NEWord α) :
    evalZ (deconcat z) (NEWord.cons x u, v) =
    match z with
    | NEWord.single _ => 0
    | NEWord.cons y w => if y = x then evalZ (deconcat w) (u, v) else 0 := by
  cases z with
  | single a => simp [deconcat, evalZ]
  | cons y w =>
    simp only [deconcat, evalZ, Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, Int.zero_add]
    induction (deconcat w) with
    | nil => simp [evalZ]
    | cons p r ih =>
      rcases p with ⟨c, u', v'⟩
      simp only [List.map_cons, evalZ, Prod.mk.injEq, NEWord.cons.injEq, ih]
      by_cases hy : y = x
      · subst hy
        by_cases hu : u' = u ∧ v' = v
        · rcases hu with ⟨rfl, rfl⟩; simp
        · simp [hu]
      · simp [hy]

private theorem evalZ_deconcat_eq_cons {α : Type} [DecidableEq α]
    (D : LinMap (NEWord α) (NEWord α)) (w : NEWord α) (a : α) (v : NEWord α) :
    evalZ (linComp deconcat D w) (NEWord.single a, v) = evalZ (D w) (NEWord.cons a v) := by
  rw [evalZ_linComp]
  induction (D w) with
  | nil => rfl
  | cons p r ih =>
    rcases p with ⟨c, z⟩
    simp only [List.map_cons, sumZ, evalZ]
    rw [ih, evalZ_deconcat_single]
    by_cases hz : z = NEWord.cons a v <;> simp [hz]

private theorem deconcat_coassoc {α : Type} [DecidableEq α] (w u1 u2 u3 : NEWord α) :
    sumZ ((deconcat w).map fun p =>
      p.1 * (if p.2.1 = u1 then evalZ (deconcat p.2.2) (u2, u3) else 0)) =
    sumZ ((deconcat w).map fun p =>
      p.1 * (if p.2.2 = u3 then evalZ (deconcat p.2.1) (u1, u2) else 0)) := by
  induction w generalizing u1 u2 u3 with
  | single x => simp [deconcat, sumZ]
  | cons x r ih =>
    cases u1 with
    | single a =>
      simp only [deconcat, List.map_cons, sumZ, Int.one_mul, List.map_map]
      have hL : sumZ ((deconcat r).map
          ((fun p : Int × (NEWord α × NEWord α) =>
            p.1 * if p.2.1 = NEWord.single a then evalZ (deconcat p.2.2) (u2, u3) else 0) ∘
           fun p => (p.1, (NEWord.cons x p.2.1, p.2.2)))) = 0 := by
        rw [sumZ_congr (g := fun _ => 0)]
        · exact sumZ_map_zero _
        · intro p _; simp
      rw [hL, Int.add_zero]
      have hR1 : evalZ ([] : List (Int × (NEWord α × NEWord α))) (NEWord.single a, u2) = 0 := rfl
      rw [hR1, ite_self, Int.zero_add]
      have hR2 : sumZ ((deconcat r).map
          ((fun p : Int × (NEWord α × NEWord α) =>
            p.1 * if p.2.2 = u3 then evalZ (deconcat p.2.1) (NEWord.single a, u2) else 0) ∘
           fun p => (p.1, (NEWord.cons x p.2.1, p.2.2)))) =
          if x = a then evalZ (deconcat r) (u2, u3) else 0 := by
        have hstep : ∀ p : Int × (NEWord α × NEWord α),
            ((fun p : Int × (NEWord α × NEWord α) =>
              p.1 * if p.2.2 = u3 then evalZ (deconcat p.2.1) (NEWord.single a, u2) else 0) ∘
             fun p => (p.1, (NEWord.cons x p.2.1, p.2.2))) p =
            if x = a then (if p.2 = (u2, u3) then p.1 else 0) else 0 := by
          intro p
          rcases p with ⟨cp, p1, p2⟩
          simp only [Function.comp_apply, evalZ_deconcat_single, NEWord.cons.injEq, Prod.mk.injEq]
          by_cases hx : x = a
          · subst hx
            by_cases h2 : p2 = u3 <;> by_cases h1 : p1 = u2 <;> simp [h1, h2]
          · simp [hx]
        rw [sumZ_congr (fun p _ => hstep p)]
        by_cases hx : x = a
        · subst hx
          simp only [↓reduceIte]
          induction (deconcat r) with
          | nil => rfl
          | cons q qs ihq =>
            rcases q with ⟨c, y⟩
            simp only [List.map_cons, sumZ, evalZ, ihq]
        · simp only [hx, ↓reduceIte]
          exact sumZ_map_zero _
      rw [hR2]
      by_cases hx : x = a <;> simp [hx]
    | cons a v =>
      simp only [deconcat, List.map_cons, sumZ, Int.one_mul, reduceCtorEq, ↓reduceIte,
        Int.zero_add, List.map_map]
      have hR1 : evalZ ([] : List (Int × (NEWord α × NEWord α))) (NEWord.cons a v, u2) = 0 := rfl
      rw [hR1, ite_self, Int.zero_add]
      have hL : sumZ ((deconcat r).map
          ((fun p : Int × (NEWord α × NEWord α) =>
            p.1 * if p.2.1 = NEWord.cons a v then evalZ (deconcat p.2.2) (u2, u3) else 0) ∘
           fun p => (p.1, (NEWord.cons x p.2.1, p.2.2)))) =
          if x = a then sumZ ((deconcat r).map fun p =>
            p.1 * if p.2.1 = v then evalZ (deconcat p.2.2) (u2, u3) else 0) else 0 := by
        by_cases hx : x = a
        · subst hx
          simp only [↓reduceIte]
          apply sumZ_congr; intro p _; simp
        · simp only [hx, ↓reduceIte]
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro p _; simp [hx]
      have hR : sumZ ((deconcat r).map
          ((fun p : Int × (NEWord α × NEWord α) =>
            p.1 * if p.2.2 = u3 then evalZ (deconcat p.2.1) (NEWord.cons a v, u2) else 0) ∘
           fun p => (p.1, (NEWord.cons x p.2.1, p.2.2)))) =
          if x = a then sumZ ((deconcat r).map fun p =>
            p.1 * if p.2.2 = u3 then evalZ (deconcat p.2.1) (v, u2) else 0) else 0 := by
        by_cases hx : x = a
        · subst hx
          simp only [↓reduceIte]
          apply sumZ_congr; intro p _
          simp only [Function.comp_apply, evalZ_deconcat_cons, ↓reduceIte]
        · simp only [hx, ↓reduceIte]
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro p _
            simp only [Function.comp_apply, evalZ_deconcat_cons, hx, ↓reduceIte, ite_self,
              Int.mul_zero]
      rw [hL, hR, ih v u2 u3]

private theorem liftCoderiv_isOdd {α : Type} (d : α → Int) (b : LinMap (NEWord α) α)
    (hb : IsOddMap (NEWord.deg d) d b) :
    IsOddMap (NEWord.deg d) (NEWord.deg d) (liftCoderiv d b) := by
  intro w
  induction w with
  | single x =>
    intro p hp
    simp only [liftCoderiv, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact hb (NEWord.single x) q hq
  | cons x u ih =>
    intro p hp
    simp only [liftCoderiv, applyPrefix, List.mem_append, List.mem_map, List.mem_flatMap] at hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨r, hr, q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact hb (NEWord.cons x u) q hq
    · have hdeg := deconcat_deg d (NEWord.cons x u) r hr
      have hqodd := hb r.2.1 q hq
      rw [← hdeg, NEWord.deg, signZ_add, hqodd, signZ_add, Int.neg_mul]
    · have hqodd := ih q hq
      simp only [NEWord.deg]
      rw [signZ_add, hqodd, signZ_add, Int.mul_neg]

private theorem evalZ_projSingleVec {α : Type} [DecidableEq α]
    (v : List (Int × NEWord α)) (a : α) :
    evalZ (projSingleVec v) a = evalZ v (NEWord.single a) := by
  induction v with
  | nil => rfl
  | cons p r ih =>
    rcases p with ⟨c, w⟩
    cases w with
    | single y => simp [projSingleVec, evalZ, ih]
    | cons y u => simp [projSingleVec, evalZ, ih]

private theorem projSingle_liftCoderiv {α : Type} [DecidableEq α]
    (d : α → Int) (b : LinMap (NEWord α) α) :
    LinEq (projSingle (liftCoderiv d b)) b := by
  intro w a
  unfold projSingle
  rw [evalZ_projSingleVec]
  cases w with
  | single x =>
    have h := evalZ_map_const_inj (b (NEWord.single x)) 1 NEWord.single
      (fun _ _ he => NEWord.single.inj he) a
    simpa [liftCoderiv] using h
  | cons x u =>
    simp only [liftCoderiv, applyPrefix, evalZ_append]
    have h1 : evalZ ((b (NEWord.cons x u)).map fun p => (p.1, NEWord.single p.2))
        (NEWord.single a) = evalZ (b (NEWord.cons x u)) a := by
      have h := evalZ_map_const_inj (b (NEWord.cons x u)) 1 NEWord.single
        (fun _ _ he => NEWord.single.inj he) a
      simpa using h
    have h2 : evalZ ((deconcat (NEWord.cons x u)).flatMap fun p =>
        (b p.2.1).map fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)) (NEWord.single a) = 0 := by
      rw [evalZ_flatMap, sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro p _
        exact evalZ_map_disj (b p.2.1) (fun q => p.1 * q.1) (fun y => NEWord.cons y p.2.2)
          (NEWord.single a) (fun _ h => by cases h)
    have h3 : evalZ ((liftCoderiv d b u).map fun p =>
        (signZ (d x) * p.1, NEWord.cons x p.2)) (NEWord.single a) = 0 :=
      evalZ_map_disj (liftCoderiv d b u) (fun p => signZ (d x) * p.1) (NEWord.cons x)
        (NEWord.single a) (fun _ h => by cases h)
    rw [h1, h2, h3, Int.add_zero, Int.add_zero]

private theorem evalZ_liftCoderiv_cons {α : Type} [DecidableEq α]
    (d : α → Int) (b : LinMap (NEWord α) α) (w : NEWord α) (a : α) (v : NEWord α) :
    evalZ (liftCoderiv d b w) (NEWord.cons a v) =
    sumZ ((deconcat w).map fun p => p.1 * (if p.2.2 = v then evalZ (b p.2.1) a else 0)) +
    match w with
    | NEWord.single _ => 0
    | NEWord.cons x u => if x = a then signZ (d x) * evalZ (liftCoderiv d b u) v else 0 := by
  cases w with
  | single x =>
    simp only [liftCoderiv, deconcat, List.map_nil, sumZ, Int.add_zero]
    exact evalZ_map_disj (b (NEWord.single x)) Prod.fst NEWord.single (NEWord.cons a v)
      (fun _ h => by cases h)
  | cons x u =>
    simp only [liftCoderiv, applyPrefix, evalZ_append]
    have h1 : evalZ ((b (NEWord.cons x u)).map fun p => (p.1, NEWord.single p.2))
        (NEWord.cons a v) = 0 :=
      evalZ_map_disj (b (NEWord.cons x u)) Prod.fst NEWord.single (NEWord.cons a v)
        (fun _ h => by cases h)
    have h2 : evalZ ((deconcat (NEWord.cons x u)).flatMap fun p =>
        (b p.2.1).map fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)) (NEWord.cons a v) =
        sumZ ((deconcat (NEWord.cons x u)).map fun p =>
          p.1 * (if p.2.2 = v then evalZ (b p.2.1) a else 0)) := by
      rw [evalZ_flatMap]
      apply sumZ_congr
      intro p _
      by_cases hv : p.2.2 = v
      · subst hv
        have h := evalZ_map_const_inj (b p.2.1) p.1 (fun y => NEWord.cons y p.2.2)
          (fun _ _ he => (NEWord.cons.inj he).1) a
        simpa using h
      · simp only [hv, ↓reduceIte, Int.mul_zero]
        exact evalZ_map_disj (b p.2.1) (fun q => p.1 * q.1) (fun y => NEWord.cons y p.2.2)
          (NEWord.cons a v) (fun _ he => hv (NEWord.cons.inj he).2)
    have h3 : evalZ ((liftCoderiv d b u).map fun p =>
        (signZ (d x) * p.1, NEWord.cons x p.2)) (NEWord.cons a v) =
        if x = a then signZ (d x) * evalZ (liftCoderiv d b u) v else 0 := by
      by_cases hx : x = a
      · subst hx
        simp only [↓reduceIte]
        exact evalZ_map_const_inj (liftCoderiv d b u) (signZ (d x)) (NEWord.cons x)
          (fun _ _ he => (NEWord.cons.inj he).2) v
      · simp only [hx, ↓reduceIte]
        exact evalZ_map_disj (liftCoderiv d b u) (fun p => signZ (d x) * p.1) (NEWord.cons x)
          (NEWord.cons a v) (fun _ he => hx (NEWord.cons.inj he).1)
    rw [h1, Int.zero_add, h2, h3]

private theorem liftCoderiv_isCoderiv {α : Type} [DecidableEq α]
    (d : α → Int) (b : LinMap (NEWord α) α) :
    IsCoderiv d (liftCoderiv d b) := by
  intro w p
  rcases p with ⟨v1, v2⟩
  induction v1 generalizing w v2 with
  | single a =>
    rw [evalZ_deconcat_eq_cons, evalZ_liftCoderiv_cons]
    simp only [linAdd, evalZ_append, evalZ_linComp]
    have hR : sumZ ((deconcat w).map fun p =>
        p.1 * evalZ (tensorRight (NEWord.deg d) (liftCoderiv d b) p.2) (NEWord.single a, v2)) =
        match w with
        | NEWord.single _ => 0
        | NEWord.cons x u => if x = a then signZ (d x) * evalZ (liftCoderiv d b u) v2 else 0 := by
      cases w with
      | single x => simp [deconcat, sumZ]
      | cons x u =>
        simp only [deconcat, List.map_cons, sumZ, Int.one_mul, evalZ_tensorRight,
          NEWord.single.injEq, NEWord.deg, List.map_map]
        have htail : sumZ ((deconcat u).map
            ((fun p : Int × (NEWord α × NEWord α) =>
              p.1 * evalZ (tensorRight (NEWord.deg d) (liftCoderiv d b) p.2)
                (NEWord.single a, v2)) ∘
             fun p => (p.1, (NEWord.cons x p.2.1, p.2.2)))) = 0 := by
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro p _; simp [evalZ_tensorRight]
        rw [htail, Int.add_zero]
    have hL : sumZ ((deconcat w).map fun p =>
        p.1 * evalZ (tensorLeft (liftCoderiv d b) p.2) (NEWord.single a, v2)) =
        sumZ ((deconcat w).map fun p =>
          p.1 * (if p.2.2 = v2 then evalZ (b p.2.1) a else 0)) := by
      apply sumZ_congr
      intro p _
      rw [evalZ_tensorLeft]
      by_cases hv : p.2.2 = v2
      · subst hv
        have hproj := projSingle_liftCoderiv d b p.2.1 a
        unfold projSingle at hproj
        rw [evalZ_projSingleVec] at hproj
        simp [hproj]
      · simp [hv]
    rw [hL, hR]
  | cons a u ih =>
    have hL : evalZ (linComp deconcat (liftCoderiv d b) w) (NEWord.cons a u, v2) =
        sumZ ((liftCoderiv d b w).map fun p =>
          p.1 * evalZ (deconcat p.2) (NEWord.cons a u, v2)) := evalZ_linComp ..
    cases w with
    | single x =>
      have h1 : evalZ (linComp deconcat (liftCoderiv d b) (NEWord.single x))
          (NEWord.cons a u, v2) = 0 := by
        rw [hL]
        simp only [liftCoderiv, List.map_map]
        rw [sumZ_congr (g := fun _ => 0)]
        · exact sumZ_map_zero _
        · intro p _; simp [deconcat, evalZ]
      simp [h1, linAdd, evalZ_append, evalZ_linComp, deconcat, sumZ]
    | cons x r =>
      have hLHS : evalZ (linComp deconcat (liftCoderiv d b) (NEWord.cons x r))
          (NEWord.cons a u, v2) =
          sumZ ((deconcat (NEWord.cons x r)).map fun p =>
            p.1 * (evalZ (b p.2.1) a * evalZ (deconcat p.2.2) (u, v2))) +
          if x = a then signZ (d x) *
            evalZ (linComp deconcat (liftCoderiv d b) r) (u, v2) else 0 := by
        rw [evalZ_linComp]
        simp only [liftCoderiv, applyPrefix, List.map_append, sumZ_append]
        have ha1 : sumZ (((b (NEWord.cons x r)).map fun p => (p.1, NEWord.single p.2)).map
            fun p => p.1 * evalZ (deconcat p.2) (NEWord.cons a u, v2)) = 0 := by
          rw [List.map_map, sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro p _; simp [deconcat, evalZ]
        have ha2 : sumZ ((((deconcat (NEWord.cons x r)).flatMap fun p =>
            (b p.2.1).map fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2))).map
            fun p => p.1 * evalZ (deconcat p.2) (NEWord.cons a u, v2)) =
            sumZ ((deconcat (NEWord.cons x r)).map fun p =>
              p.1 * (evalZ (b p.2.1) a * evalZ (deconcat p.2.2) (u, v2))) := by
          rw [sumZ_flatMap]
          apply sumZ_congr
          intro p _
          rw [List.map_map]
          have hstep : ∀ q : Int × α,
              ((fun r : Int × NEWord α => r.1 * evalZ (deconcat r.2) (NEWord.cons a u, v2)) ∘
               fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)) q =
              p.1 * ((if q.2 = a then q.1 else 0) * evalZ (deconcat p.2.2) (u, v2)) := by
            intro q
            simp only [Function.comp_apply, evalZ_deconcat_cons]
            by_cases hq : q.2 = a
            · subst hq; simp [Int.mul_assoc]
            · simp [hq]
          rw [sumZ_congr (fun q _ => hstep q), sumZ_map_mul_left, sumZ_map_mul_right]
          congr 1
          congr 1
          induction (b p.2.1) with
          | nil => rfl
          | cons q qs ihq =>
            rcases q with ⟨c, y⟩
            simp only [List.map_cons, sumZ, evalZ, ihq]
        have ha3 : sumZ (((liftCoderiv d b r).map fun p =>
            (signZ (d x) * p.1, NEWord.cons x p.2)).map
            fun p => p.1 * evalZ (deconcat p.2) (NEWord.cons a u, v2)) =
            if x = a then signZ (d x) *
              evalZ (linComp deconcat (liftCoderiv d b) r) (u, v2) else 0 := by
          rw [List.map_map, evalZ_linComp]
          by_cases hx : x = a
          · subst hx
            simp only [↓reduceIte, ← sumZ_map_mul_left]
            apply sumZ_congr
            intro p _
            simp only [Function.comp_apply, evalZ_deconcat_cons, ↓reduceIte, Int.mul_assoc]
          · simp only [hx, ↓reduceIte]
            rw [sumZ_congr (g := fun _ => 0)]
            · exact sumZ_map_zero _
            · intro p _
              simp only [Function.comp_apply, evalZ_deconcat_cons, hx, ↓reduceIte, Int.mul_zero]
        rw [ha1, Int.zero_add, ha2, ha3]
      rw [hLHS, ih r v2]
      simp only [linAdd, evalZ_append, evalZ_linComp]
      have hco : sumZ ((deconcat (NEWord.cons x r)).map fun p =>
            p.1 * (evalZ (b p.2.1) a * evalZ (deconcat p.2.2) (u, v2))) =
          sumZ ((deconcat (NEWord.cons x r)).map fun p =>
            p.1 * (if p.2.2 = v2 then
              sumZ ((deconcat p.2.1).map fun q =>
                q.1 * (if q.2.2 = u then evalZ (b q.2.1) a else 0)) else 0)) := by
        let keys := dedupList ((deconcat (NEWord.cons x r)).map fun p => p.2.1)
        have hnd : keys.Nodup := nodup_dedupList _
        have hsub : ∀ p ∈ deconcat (NEWord.cons x r), p.2.1 ∈ keys := fun p hp =>
          (mem_dedupList _ _).mpr (List.mem_map_of_mem hp)
        have hL1 : sumZ ((deconcat (NEWord.cons x r)).map fun p =>
              p.1 * (evalZ (b p.2.1) a * evalZ (deconcat p.2.2) (u, v2))) =
            sumZ (keys.map fun w1 => evalZ (b w1) a *
              sumZ ((deconcat (NEWord.cons x r)).map fun p =>
                p.1 * (if p.2.1 = w1 then evalZ (deconcat p.2.2) (u, v2) else 0))) := by
          rw [sumZ_congr (fun w1 _ => (sumZ_map_mul_left (evalZ (b w1) a) _ _).symm)]
          rw [← sumZ_swap]
          apply sumZ_congr
          intro p hp
          have hinner : sumZ (keys.map fun w1 =>
              evalZ (b w1) a * (p.1 * if p.2.1 = w1 then evalZ (deconcat p.2.2) (u, v2) else 0)) =
              sumZ (keys.map fun w1 =>
                if p.2.1 = w1 then p.1 * (evalZ (b p.2.1) a * evalZ (deconcat p.2.2) (u, v2))
                else 0) := by
            apply sumZ_congr
            intro w1 _
            by_cases hw : p.2.1 = w1
            · subst hw
              simp only [↓reduceIte]
              rw [Int.mul_left_comm]
            · simp [hw]
          rw [hinner, sumZ_ite_nodup keys hnd p.2.1 (hsub p hp)]
        have hR1 : sumZ ((deconcat (NEWord.cons x r)).map fun p =>
              p.1 * (if p.2.2 = v2 then
                sumZ ((deconcat p.2.1).map fun q =>
                  q.1 * (if q.2.2 = u then evalZ (b q.2.1) a else 0)) else 0)) =
            sumZ (keys.map fun w1 => evalZ (b w1) a *
              sumZ ((deconcat (NEWord.cons x r)).map fun p =>
                p.1 * (if p.2.2 = v2 then evalZ (deconcat p.2.1) (w1, u) else 0))) := by
          rw [sumZ_congr (fun w1 _ => (sumZ_map_mul_left (evalZ (b w1) a) _ _).symm)]
          rw [← sumZ_swap]
          apply sumZ_congr
          intro p hp
          by_cases hv : p.2.2 = v2
          · subst hv
            simp only [↓reduceIte]
            have hsw : sumZ (keys.map fun w1 =>
                evalZ (b w1) a * (p.1 * evalZ (deconcat p.2.1) (w1, u))) =
                p.1 * sumZ (keys.map fun w1 =>
                  evalZ (b w1) a * evalZ (deconcat p.2.1) (w1, u)) := by
              rw [← sumZ_map_mul_left]
              apply sumZ_congr; intro w1 _; rw [Int.mul_left_comm]
            rw [hsw]
            congr 1
            have hkeys_sub : ∀ q ∈ deconcat p.2.1, q.2.1 ∈ keys := by
              intro q hq
              have hmem : ∃ u3, (1, (q.2.1, u3)) ∈ deconcat (NEWord.cons x r) := by
                have hdeq : ∀ (z : NEWord α) (p1 p2 : NEWord α × NEWord α),
                    (∃ c, (c, p1) ∈ deconcat z) → (∃ c', (c', p2) ∈ deconcat p1.1) →
                    ∃ w3, (1, (p2.1, w3)) ∈ deconcat z := by
                  intro z
                  induction z with
                  | single _ => intro _ _ ⟨_, hc⟩ _; simp [deconcat] at hc
                  | cons y t iht =>
                    intro p1 p2 ⟨c, hc⟩ ⟨c', hc'⟩
                    simp only [deconcat, List.mem_cons, List.mem_map] at hc
                    rcases hc with heq | ⟨q1, hq1, heq⟩
                    · have hp1 : p1.1 = NEWord.single y := congrArg (fun t => t.2.1) heq
                      rw [hp1] at hc'; simp [deconcat] at hc'
                    · have hp1 : p1.1 = NEWord.cons y q1.2.1 := by
                        have := congrArg (fun t => t.2.1) heq; exact this.symm
                      rw [hp1] at hc'
                      simp only [deconcat, List.mem_cons, List.mem_map] at hc'
                      rcases hc' with heq' | ⟨q2, hq2, heq'⟩
                      · have hp2 : p2.1 = NEWord.single y := congrArg (fun t => t.2.1) heq'
                        rw [hp2]; exact ⟨t, by simp [deconcat]⟩
                      · have hp2 : p2.1 = NEWord.cons y q2.2.1 := by
                          have := congrArg (fun t => t.2.1) heq'; exact this.symm
                        rcases iht q1.2 q2.2 ⟨q1.1, hq1⟩ ⟨q2.1, hq2⟩ with ⟨w3, hw3⟩
                        rw [hp2]
                        exact ⟨w3, List.mem_cons_of_mem _
                          (List.mem_map.mpr ⟨(1, (q2.2.1, w3)), hw3, rfl⟩)⟩
                exact hdeq (NEWord.cons x r) p.2 q.2 ⟨p.1, hp⟩ ⟨q.1, hq⟩
              rcases hmem with ⟨u3, hu3⟩
              exact hsub (1, (q.2.1, u3)) hu3
            have h1 : ∀ w1, evalZ (deconcat p.2.1) (w1, u) =
                sumZ ((deconcat p.2.1).map fun q =>
                  if q.2.1 = w1 ∧ q.2.2 = u then q.1 else 0) := by
              intro w1
              induction (deconcat p.2.1) with
              | nil => rfl
              | cons q qs ihq =>
                rcases q with ⟨c, z1, z2⟩
                simp only [evalZ, Prod.mk.injEq, List.map_cons, sumZ, ihq]
            symm
            rw [sumZ_congr (fun w1 _ => by rw [h1 w1, ← sumZ_map_mul_left])]
            rw [← sumZ_swap]
            apply sumZ_congr
            intro q hq
            have hin : sumZ (keys.map fun w1 =>
                evalZ (b w1) a * if q.2.1 = w1 ∧ q.2.2 = u then q.1 else 0) =
                sumZ (keys.map fun w1 =>
                  if q.2.1 = w1 then q.1 * (if q.2.2 = u then evalZ (b q.2.1) a else 0)
                  else 0) := by
              apply sumZ_congr
              intro w1 _
              by_cases h1w : q.2.1 = w1 <;> by_cases h2u : q.2.2 = u
              · subst h1w; subst h2u; simp [Int.mul_comm]
              · subst h1w; simp [h2u]
              · simp [h1w]
              · simp [h1w]
            rw [hin, sumZ_ite_nodup keys hnd q.2.1 (hkeys_sub q hq)]
          · simp only [hv, ↓reduceIte, Int.mul_zero]
            symm
            rw [sumZ_congr (g := fun _ => 0)]
            · exact sumZ_map_zero _
            · intro w1 _; simp
        rw [hL1, hR1]
        apply sumZ_congr
        intro w1 _
        rw [deconcat_coassoc (NEWord.cons x r) w1 u v2]
      rw [hco]
      have hRL : sumZ ((deconcat (NEWord.cons x r)).map fun p =>
            p.1 * evalZ (tensorLeft (liftCoderiv d b) p.2) (NEWord.cons a u, v2)) =
          sumZ ((deconcat (NEWord.cons x r)).map fun p =>
            p.1 * (if p.2.2 = v2 then
              sumZ ((deconcat p.2.1).map fun q =>
                q.1 * (if q.2.2 = u then evalZ (b q.2.1) a else 0)) else 0)) +
          if x = a then signZ (d x) *
            sumZ ((deconcat r).map fun p =>
              p.1 * evalZ (tensorLeft (liftCoderiv d b) p.2) (u, v2)) else 0 := by
        have hsplit : ∀ p : Int × (NEWord α × NEWord α),
            p.1 * evalZ (tensorLeft (liftCoderiv d b) p.2) (NEWord.cons a u, v2) =
            p.1 * (if p.2.2 = v2 then
              sumZ ((deconcat p.2.1).map fun q =>
                q.1 * (if q.2.2 = u then evalZ (b q.2.1) a else 0)) else 0) +
            p.1 * (if p.2.2 = v2 then
              match p.2.1 with
              | NEWord.single _ => 0
              | NEWord.cons y w => if y = a then signZ (d y) * evalZ (liftCoderiv d b w) u else 0
              else 0) := by
          intro p
          rw [evalZ_tensorLeft, evalZ_liftCoderiv_cons]
          by_cases hv : p.2.2 = v2
          · subst hv; simp [Int.mul_add]
          · simp [hv]
        rw [sumZ_congr (fun p _ => hsplit p), sumZ_map_add]
        congr 1
        simp only [deconcat, List.map_cons, sumZ, Int.one_mul, ite_self, Int.zero_add,
          List.map_map]
        by_cases hx : x = a
        · subst hx
          simp only [↓reduceIte, ← sumZ_map_mul_left]
          apply sumZ_congr
          intro p _
          rcases p with ⟨cp, p1, p2⟩
          simp only [Function.comp_apply, evalZ_tensorLeft]
          by_cases hv : p2 = v2
          · simp [hv, Int.mul_left_comm]
          · simp [hv]
        · simp only [hx, ↓reduceIte]
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro p _; simp [hx]
      have hRR : sumZ ((deconcat (NEWord.cons x r)).map fun p =>
            p.1 * evalZ (tensorRight (NEWord.deg d) (liftCoderiv d b) p.2)
              (NEWord.cons a u, v2)) =
          if x = a then signZ (d x) *
            sumZ ((deconcat r).map fun p =>
              p.1 * evalZ (tensorRight (NEWord.deg d) (liftCoderiv d b) p.2) (u, v2)) else 0 := by
        simp only [deconcat, List.map_cons, sumZ, Int.one_mul, evalZ_tensorRight, reduceCtorEq,
          ↓reduceIte, Int.zero_add, List.map_map]
        by_cases hx : x = a
        · subst hx
          simp only [↓reduceIte, ← sumZ_map_mul_left]
          apply sumZ_congr
          intro p _
          rcases p with ⟨cp, p1, p2⟩
          simp only [Function.comp_apply, evalZ_tensorRight, NEWord.cons.injEq, true_and,
            NEWord.deg, signZ_add]
          by_cases hu : p1 = u
          · simp only [hu, ↓reduceIte]
            rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_left_comm (signZ (d x)),
              Int.mul_assoc, Int.mul_assoc]
          · simp [hu]
        · simp only [hx, ↓reduceIte]
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro p _; simp [evalZ_tensorRight, hx]
      rw [hRL, hRR]
      by_cases hx : x = a
      · subst hx; simp only [↓reduceIte, Int.mul_add]; omega
      · simp only [hx, ↓reduceIte]; omega

private theorem coderiv_unique {α : Type} [DecidableEq α] (d : α → Int)
    {D₁ D₂ : LinMap (NEWord α) (NEWord α)}
    (h1 : IsCoderiv d D₁) (h2 : IsCoderiv d D₂)
    (hproj : LinEq (projSingle D₁) (projSingle D₂)) :
    LinEq D₁ D₂ := by
  intro w y
  induction y generalizing w with
  | single a =>
    have h := hproj w a
    unfold projSingle at h
    rw [evalZ_projSingleVec, evalZ_projSingleVec] at h
    exact h
  | cons a v ih =>
    rw [← evalZ_deconcat_eq_cons, ← evalZ_deconcat_eq_cons, h1 w (NEWord.single a, v),
      h2 w (NEWord.single a, v)]
    simp only [linAdd, evalZ_append, evalZ_linComp]
    congr 1
    · apply sumZ_congr
      intro p _
      rw [evalZ_tensorLeft, evalZ_tensorLeft]
      by_cases hv : p.2.2 = v
      · subst hv
        have hp := hproj p.2.1 a
        unfold projSingle at hp
        rw [evalZ_projSingleVec, evalZ_projSingleVec] at hp
        simp [hp]
      · simp [hv]
    · apply sumZ_congr
      intro p _
      rw [evalZ_tensorRight, evalZ_tensorRight]
      by_cases ha : p.2.1 = NEWord.single a
      · simp [ha, ih p.2.2]
      · simp [ha]

private theorem liftCoderiv_projSingle {α : Type} [DecidableEq α] (d : α → Int)
    (D : LinMap (NEWord α) (NEWord α)) (hD : IsCoderiv d D) :
    LinEq (liftCoderiv d (projSingle D)) D :=
  coderiv_unique d (liftCoderiv_isCoderiv d (projSingle D)) hD
    (projSingle_liftCoderiv d (projSingle D))

private theorem odd_coderiv_sq_even {α : Type} [DecidableEq α] (d : α → Int)
    (D : LinMap (NEWord α) (NEWord α))
    (hodd : IsOddMap (NEWord.deg d) (NEWord.deg d) D)
    (hcod : IsCoderiv d D) :
    LinEq (linComp deconcat (linComp D D))
      (linAdd (linComp (tensorLeft (linComp D D)) deconcat)
              (linComp (tensorRightEven (linComp D D)) deconcat)) := by
  intro w p
  rcases p with ⟨v1, v2⟩
  have hstep1 : evalZ (linComp deconcat (linComp D D) w) (v1, v2) =
      evalZ (linComp (linComp deconcat D) D w) (v1, v2) :=
    (linComp_assoc deconcat D D w (v1, v2)).symm
  rw [hstep1]
  have hstep2 : evalZ (linComp (linComp deconcat D) D w) (v1, v2) =
      evalZ (linComp (tensorLeft D) (linComp deconcat D) w) (v1, v2) +
      evalZ (linComp (tensorRight (NEWord.deg d) D) (linComp deconcat D) w) (v1, v2) := by
    rw [linComp_congr_left hcod D w (v1, v2), linComp_add_left]
    simp only [linAdd, evalZ_append]
    rw [linComp_assoc, linComp_assoc]
  rw [hstep2]
  have hA : evalZ (linComp (tensorLeft D) (linComp deconcat D) w) (v1, v2) =
      evalZ (linComp (tensorLeft D) (linComp (tensorLeft D) deconcat) w) (v1, v2) +
      evalZ (linComp (tensorLeft D)
        (linComp (tensorRight (NEWord.deg d) D) deconcat) w) (v1, v2) := by
    rw [linComp_congr_right (tensorLeft D) hcod w (v1, v2), linComp_add_right]
    simp only [linAdd, evalZ_append]
  have hB : evalZ (linComp (tensorRight (NEWord.deg d) D) (linComp deconcat D) w) (v1, v2) =
      evalZ (linComp (tensorRight (NEWord.deg d) D) (linComp (tensorLeft D) deconcat) w) (v1, v2) +
      evalZ (linComp (tensorRight (NEWord.deg d) D)
        (linComp (tensorRight (NEWord.deg d) D) deconcat) w) (v1, v2) := by
    rw [linComp_congr_right (tensorRight (NEWord.deg d) D) hcod w (v1, v2), linComp_add_right]
    simp only [linAdd, evalZ_append]
  rw [hA, hB]
  have hLL : evalZ (linComp (tensorLeft D) (linComp (tensorLeft D) deconcat) w) (v1, v2) =
      evalZ (linComp (tensorLeft (linComp D D)) deconcat w) (v1, v2) := by
    rw [← linComp_assoc]
    apply linComp_congr_left _ deconcat w (v1, v2)
    intro ⟨a, b⟩ ⟨a', b'⟩
    rw [evalZ_linComp, evalZ_tensorLeft]
    by_cases hb : b = b'
    · subst hb
      simp only [↓reduceIte, evalZ_linComp, tensorLeft, List.map_map]
      apply sumZ_congr
      intro q _
      simp only [Function.comp_apply]
      change q.1 * evalZ (tensorLeft D (q.2, b)) (a', b) = q.1 * evalZ (D q.2) a'
      rw [evalZ_tensorLeft]
      simp
    · simp only [hb, ↓reduceIte, tensorLeft, List.map_map]
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro q _
        simp only [Function.comp_apply]
        change q.1 * evalZ (tensorLeft D (q.2, b)) (a', b') = 0
        rw [evalZ_tensorLeft]
        simp [hb]
  have hRR : evalZ (linComp (tensorRight (NEWord.deg d) D)
        (linComp (tensorRight (NEWord.deg d) D) deconcat) w) (v1, v2) =
      evalZ (linComp (tensorRightEven (linComp D D)) deconcat w) (v1, v2) := by
    rw [← linComp_assoc]
    apply linComp_congr_left _ deconcat w (v1, v2)
    intro ⟨a, b⟩ ⟨a', b'⟩
    rw [evalZ_linComp, evalZ_tensorRightEven]
    by_cases ha : a = a'
    · subst ha
      simp only [↓reduceIte, evalZ_linComp, tensorRight, List.map_map]
      apply sumZ_congr
      intro q _
      simp only [Function.comp_apply]
      change signZ (a.deg d) * q.1 * evalZ (tensorRight (NEWord.deg d) D (a, q.2)) (a, b') =
        q.1 * evalZ (D q.2) b'
      rw [evalZ_tensorRight]
      simp only [↓reduceIte]
      have hsq := signZ_mul_self (a.deg d)
      have hre : signZ (a.deg d) * q.1 * (signZ (a.deg d) * evalZ (D q.2) b') =
          (signZ (a.deg d) * signZ (a.deg d)) * (q.1 * evalZ (D q.2) b') := by
        rw [Int.mul_assoc, Int.mul_left_comm q.1, ← Int.mul_assoc, Int.mul_assoc]
      rw [hre, hsq, Int.one_mul]
    · simp only [ha, ↓reduceIte, tensorRight, List.map_map]
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro q _
        simp only [Function.comp_apply]
        change signZ (a.deg d) * q.1 * evalZ (tensorRight (NEWord.deg d) D (a, q.2)) (a', b') = 0
        rw [evalZ_tensorRight]
        simp [ha]
  have hCross :
      evalZ (linComp (tensorLeft D)
        (linComp (tensorRight (NEWord.deg d) D) deconcat) w) (v1, v2) +
      evalZ (linComp (tensorRight (NEWord.deg d) D)
        (linComp (tensorLeft D) deconcat) w) (v1, v2) = 0 := by
    rw [← linComp_assoc, ← linComp_assoc, evalZ_linComp, evalZ_linComp, ← sumZ_map_add]
    rw [sumZ_congr (g := fun _ => 0)]
    · exact sumZ_map_zero _
    · intro p _
      rcases p with ⟨c, a, b⟩
      rw [← Int.mul_add]
      have hinner : evalZ (linComp (tensorLeft D) (tensorRight (NEWord.deg d) D) (a, b)) (v1, v2) +
          evalZ (linComp (tensorRight (NEWord.deg d) D) (tensorLeft D) (a, b)) (v1, v2) = 0 := by
        rw [evalZ_linComp, evalZ_linComp]
        have h1 : sumZ ((tensorRight (NEWord.deg d) D (a, b)).map fun q =>
              q.1 * evalZ (tensorLeft D q.2) (v1, v2)) =
            signZ (a.deg d) * evalZ (D a) v1 * evalZ (D b) v2 := by
          simp only [tensorRight, List.map_map]
          have hst : ∀ q : Int × NEWord α,
              ((fun r : Int × (NEWord α × NEWord α) => r.1 * evalZ (tensorLeft D r.2) (v1, v2)) ∘
               fun q => (signZ (a.deg d) * q.1, (a, q.2))) q =
              (signZ (a.deg d) * evalZ (D a) v1) * (if q.2 = v2 then q.1 else 0) := by
            intro q
            simp only [Function.comp_apply, evalZ_tensorLeft]
            by_cases hq : q.2 = v2
            · subst hq
              simp only [↓reduceIte]
              rw [Int.mul_assoc, Int.mul_comm q.1, ← Int.mul_assoc]
            · simp [hq]
          rw [sumZ_congr (fun q _ => hst q), sumZ_map_mul_left]
          congr 1
          induction (D b) with
          | nil => rfl
          | cons q qs ihq =>
            rcases q with ⟨m, y⟩
            simp only [List.map_cons, sumZ, evalZ, ihq]
        have h2 : sumZ ((tensorLeft D (a, b)).map fun q =>
              q.1 * evalZ (tensorRight (NEWord.deg d) D q.2) (v1, v2)) =
            - (signZ (a.deg d) * evalZ (D a) v1 * evalZ (D b) v2) := by
          simp only [tensorLeft, List.map_map]
          have hst : ∀ q ∈ D a,
              ((fun r : Int × (NEWord α × NEWord α) =>
                r.1 * evalZ (tensorRight (NEWord.deg d) D r.2) (v1, v2)) ∘
               fun q => (q.1, (q.2, b))) q =
              (- (signZ (a.deg d) * evalZ (D b) v2)) * (if q.2 = v1 then q.1 else 0) := by
            intro q hq
            simp only [Function.comp_apply, evalZ_tensorRight]
            by_cases hqv : q.2 = v1
            · subst hqv
              rw [hodd a q hq]
              simp only [↓reduceIte, Int.neg_mul, Int.mul_neg]
              rw [Int.mul_comm q.1]
            · simp [hqv]
          rw [sumZ_congr hst, sumZ_map_mul_left]
          have hev : sumZ ((D a).map fun q => if q.2 = v1 then q.1 else 0) = evalZ (D a) v1 := by
            induction (D a) with
            | nil => rfl
            | cons q qs ihq =>
              rcases q with ⟨m, y⟩
              simp only [List.map_cons, sumZ, evalZ, ihq]
          rw [hev, Int.neg_mul, Int.mul_assoc, Int.mul_comm (evalZ (D b) v2), ← Int.mul_assoc]
        rw [h1, h2]; omega
      rw [hinner, Int.mul_zero]
  rw [hLL, hRR]
  simp only [linAdd, evalZ_append]
  omega

private theorem liftCoderiv_sq_iff_stasheff {α : Type} [DecidableEq α]
    (d : α → Int) (b : LinMap (NEWord α) α) (hb : IsOddMap (NEWord.deg d) d b) :
    LinEq (linComp (liftCoderiv d b) (liftCoderiv d b)) linZero ↔ IsAInfStasheff d b := by
  let D := liftCoderiv d b
  have hodd : IsOddMap (NEWord.deg d) (NEWord.deg d) D := liftCoderiv_isOdd d b hb
  have hcod : IsCoderiv d D := liftCoderiv_isCoderiv d b
  have hproj : LinEq (projSingle D) b := projSingle_liftCoderiv d b
  constructor
  · intro hsq w a
    have h1 : evalZ (linComp b D w) a = evalZ (linComp (projSingle D) D w) a :=
      (linComp_congr_left hproj D w a).symm
    have h2 : evalZ (linComp (projSingle D) D w) a = evalZ (linComp D D w) (NEWord.single a) := by
      rw [evalZ_linComp, evalZ_linComp]
      apply sumZ_congr
      intro p _
      unfold projSingle
      rw [evalZ_projSingleVec]
    rw [h1, h2, hsq w (NEWord.single a)]
    rfl
  · intro hst w y
    have heven := odd_coderiv_sq_even d D hodd hcod
    induction y generalizing w with
    | single a =>
      have h1 : evalZ (linComp D D w) (NEWord.single a) = evalZ (linComp (projSingle D) D w) a := by
        rw [evalZ_linComp, evalZ_linComp]
        apply sumZ_congr
        intro p _
        unfold projSingle
        rw [evalZ_projSingleVec]
      rw [h1, linComp_congr_left hproj D w a, hst w a]
      rfl
    | cons a v ih =>
      rw [← evalZ_deconcat_eq_cons, heven w (NEWord.single a, v)]
      simp only [linAdd, evalZ_append, evalZ_linComp, linZero, evalZ]
      have hL : sumZ ((deconcat w).map fun p =>
          p.1 * evalZ (tensorLeft (linComp D D) p.2) (NEWord.single a, v)) = 0 := by
        rw [sumZ_congr (g := fun _ => 0)]
        · exact sumZ_map_zero _
        · intro p _
          rw [evalZ_tensorLeft]
          by_cases hv : p.2.2 = v
          · subst hv
            have hb0 : evalZ (linComp D D p.2.1) (NEWord.single a) = 0 := by
              have h1 : evalZ (linComp D D p.2.1) (NEWord.single a) =
                  evalZ (linComp (projSingle D) D p.2.1) a := by
                rw [evalZ_linComp, evalZ_linComp]
                apply sumZ_congr; intro q _; unfold projSingle; rw [evalZ_projSingleVec]
              rw [h1, linComp_congr_left hproj D p.2.1 a, hst p.2.1 a]; rfl
            simp [hb0]
          · simp [hv]
      have hR : sumZ ((deconcat w).map fun p =>
          p.1 * evalZ (tensorRightEven (linComp D D) p.2) (NEWord.single a, v)) = 0 := by
        rw [sumZ_congr (g := fun _ => 0)]
        · exact sumZ_map_zero _
        · intro p _
          rw [evalZ_tensorRightEven]
          by_cases ha : p.2.1 = NEWord.single a
          · have hv0 := ih p.2.2
            simp only [linZero, evalZ] at hv0
            simp only [ha, ↓reduceIte]
            change p.1 * evalZ (linComp (liftCoderiv d b) (liftCoderiv d b) p.2.2) v = 0
            rw [hv0, Int.mul_zero]
          · simp [ha]
      rw [hL, hR]; rfl

private theorem part1_bar_coderiv :
    ∀ (α : Type) [DecidableEq α] (d : α → Int),
      (∀ b : LinMap (NEWord α) α,
        IsOddMap (NEWord.deg d) d b →
        IsOddMap (NEWord.deg d) (NEWord.deg d) (liftCoderiv d b) ∧
        IsCoderiv d (liftCoderiv d b)) ∧
      (∀ b : LinMap (NEWord α) α, LinEq (projSingle (liftCoderiv d b)) b) ∧
      (∀ D : LinMap (NEWord α) (NEWord α), IsCoderiv d D →
        LinEq (liftCoderiv d (projSingle D)) D) ∧
      (∀ b : LinMap (NEWord α) α,
        IsOddMap (NEWord.deg d) d b →
        (LinEq (linComp (liftCoderiv d b) (liftCoderiv d b)) linZero ↔ IsAInfStasheff d b)) :=
  fun _ _ d =>
    ⟨fun b hb => ⟨liftCoderiv_isOdd d b hb, liftCoderiv_isCoderiv d b⟩,
     fun b => projSingle_liftCoderiv d b,
     fun D hD => liftCoderiv_projSingle d D hD,
     fun b hb => liftCoderiv_sq_iff_stasheff d b hb⟩

/-! ## Section 3: Part 2a — Reduced Simplicial Chains as a dg-Coalgebra -/

private theorem ssimp_ge_two (X : ReducedSSet) (s : SSimp X) : 2 ≤ s.1 := by
  rcases s with ⟨n, σ⟩
  match n with
  | 0 => exact Empty.elim (X.reduced0 σ)
  | 1 => exact Empty.elim (X.reduced1 σ)
  | _ + 2 => dsimp; omega

private theorem sumZ_finRange_succ (m : Nat) (f : Fin (m + 1) → Int) :
    sumZ ((List.finRange (m + 1)).map f) =
    f ⟨0, Nat.zero_lt_succ m⟩ + sumZ ((List.finRange m).map fun i => f i.succ) := by
  rw [List.finRange_succ, List.map_cons, List.map_map, sumZ]
  rfl

private theorem sumZ_finRange_split_last (m : Nat) (f : Fin (m + 1) → Int) :
    sumZ ((List.finRange (m + 1)).map f) =
    sumZ ((List.finRange m).map fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
    f ⟨m, Nat.lt_succ_self m⟩ := by
  induction m with
  | zero =>
    simp [List.finRange_succ, List.finRange_zero, sumZ]
  | succ k ih =>
    rw [sumZ_finRange_succ (k + 1) f, ih (fun i => f i.succ)]
    rw [sumZ_finRange_succ k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    simp only [Fin.succ]
    omega

private theorem sumZ_range_succ (n : Nat) (f : Nat → Int) :
    sumZ ((List.range (n + 1)).map f) = sumZ ((List.range n).map f) + f n := by
  rw [List.range_succ, List.map_append, sumZ_append, List.map_singleton, sumZ, sumZ, Int.add_zero]

private theorem sumZ_range_unique (n k : Nat) (hk : k < n) (f : Nat → Int)
    (hzero : ∀ p, p < n → p ≠ k → f p = 0) :
    sumZ ((List.range n).map f) = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sumZ_range_succ]
    by_cases hkm : k = m
    · subst hkm
      have h1 : sumZ ((List.range k).map f) = 0 := by
        rw [sumZ_congr (g := fun _ => 0)]
        · exact sumZ_map_zero _
        · intro p hp
          have hpm : p < k := List.mem_range.mp hp
          exact hzero p (by omega) (by omega)
      rw [h1, Int.zero_add]
    · have hlt : k < m := by omega
      rw [hzero m (by omega) (Ne.symm hkm), Int.add_zero]
      exact ih hlt (fun p hp hpk => hzero p (by omega) hpk)

private theorem evalZ_sBoundary (X : ReducedSSet) (s y : SSimp X) :
    evalZ (sBoundary X s) y =
    sumZ ((List.finRange (s.1 + 1)).map fun i =>
      match X.face i s.2 with
      | none => 0
      | some t => if (⟨s.1 - 1, t⟩ : SSimp X) = y then signZ (Int.ofNat i.val) else 0) := by
  unfold sBoundary
  rw [evalZ_flatMap]
  apply sumZ_congr
  intro i _
  cases X.face i s.2 with
  | none => rfl
  | some t => simp [evalZ]

private theorem sBoundary_sq (X : ReducedSSet) :
    LinEq (linComp (sBoundary X) (sBoundary X)) linZero := by
  intro s y
  have hge := ssimp_ge_two X s
  rcases s with ⟨n, σ⟩
  dsimp at hge
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [evalZ_linComp]
  simp only [linZero, evalZ]
  have hbd : sBoundary X ⟨m + 2, σ⟩ = (List.finRange (m + 3)).flatMap (fun j =>
      match X.face j σ with
      | none => []
      | some t => [(signZ (Int.ofNat j.val), (⟨m + 1, t⟩ : SSimp X))]) := by
    unfold sBoundary
    dsimp only
    congr 1; funext j
    cases X.face j σ <;> rfl
  rw [hbd, sumZ_flatMap]
  let F : Fin (m + 3) → Fin (m + 2) → Int := fun j i =>
    signZ (Int.ofNat j.val) * signZ (Int.ofNat i.val) *
    match Option.bind (X.face j σ) (X.face i) with
    | none => 0
    | some u => if (⟨m, u⟩ : SSimp X) = y then 1 else 0
  have hinner : sumZ ((List.finRange (m + 3)).map fun j =>
      sumZ ((match X.face j σ with
        | none => []
        | some t => [(signZ (Int.ofNat j.val), (⟨m + 1, t⟩ : SSimp X))]).map
        fun p : Int × SSimp X => p.1 * evalZ (sBoundary X p.2) y)) =
      sumZ ((List.finRange (m + 3)).map fun j =>
        sumZ ((List.finRange (m + 2)).map fun i => F j i)) := by
    apply sumZ_congr
    intro j _
    cases hfj : X.face j σ with
    | none =>
      simp only [List.map_nil, sumZ]
      symm
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro i _; simp [F, hfj]
    | some t =>
      simp only [List.map_singleton, sumZ, Int.add_zero, evalZ_sBoundary]
      rw [← sumZ_map_mul_left]
      apply sumZ_congr
      intro i _
      simp only [F, hfj, Option.bind_some]
      cases X.face i t with
      | none => simp
      | some u =>
        by_cases hu : (⟨m, u⟩ : SSimp X) = y
        · subst hu; simp
        · simp [hu]
  rw [hinner]
  have h1 : sumZ ((List.finRange (m + 3)).map fun j =>
      sumZ ((List.finRange (m + 2)).map fun i => F j i)) =
      sumZ ((List.finRange (m + 3)).map fun j =>
        sumZ ((List.finRange (m + 2)).map fun i => if i.val < j.val then F j i else 0)) +
      sumZ ((List.finRange (m + 3)).map fun j =>
        sumZ ((List.finRange (m + 2)).map fun i => if j.val ≤ i.val then F j i else 0)) := by
    rw [← sumZ_map_add]
    apply sumZ_congr; intro j _
    rw [← sumZ_map_add]
    apply sumZ_congr; intro i _
    by_cases hlt : i.val < j.val
    · have hge' : ¬ j.val ≤ i.val := by omega
      simp [hlt, hge']
    · have hge' : j.val ≤ i.val := by omega
      simp [hlt, hge']
  rw [h1]
  have hA : sumZ ((List.finRange (m + 3)).map fun j =>
      sumZ ((List.finRange (m + 2)).map fun i => if i.val < j.val then F j i else 0)) =
      sumZ ((List.finRange (m + 2)).map fun j =>
        sumZ ((List.finRange (m + 2)).map fun i =>
          if i.val ≤ j.val then F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ i else 0)) := by
    rw [sumZ_finRange_succ (m + 2)]
    have h0 : sumZ ((List.finRange (m + 2)).map fun i =>
        if i.val < 0 then F ⟨0, Nat.zero_lt_succ (m + 2)⟩ i else 0) = 0 := by
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro i _; simp
    rw [h0, Int.zero_add]
    apply sumZ_congr; intro j _
    apply sumZ_congr; intro i _
    simp only [Fin.succ, Nat.lt_succ_iff]
  have hB : sumZ ((List.finRange (m + 3)).map fun j =>
      sumZ ((List.finRange (m + 2)).map fun i => if j.val ≤ i.val then F j i else 0)) =
      sumZ ((List.finRange (m + 2)).map fun j =>
        sumZ ((List.finRange (m + 2)).map fun i =>
          if i.val ≤ j.val then F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j else 0)) := by
    rw [sumZ_finRange_split_last (m + 2)]
    have hlast : sumZ ((List.finRange (m + 2)).map fun i =>
        if m + 2 ≤ i.val then F ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ i else 0) = 0 := by
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro i _; have := i.isLt; have hne : ¬ m + 2 ≤ i.val := by omega
        simp [hne]
    rw [hlast, Int.add_zero, sumZ_swap]
  rw [hA, hB, ← sumZ_map_add]
  rw [sumZ_congr (g := fun _ => 0)]
  · exact sumZ_map_zero _
  · intro j _
    rw [← sumZ_map_add]
    rw [sumZ_congr (g := fun _ => 0)]
    · exact sumZ_map_zero _
    · intro i _
      by_cases hij : i.val ≤ j.val
      · simp only [hij, ↓reduceIte, F]
        rw [X.face_face i j σ hij]
        have hs : signZ (Int.ofNat (j.val + 1)) = - signZ (Int.ofNat j.val) := by
          have : Int.ofNat (j.val + 1) = Int.ofNat j.val + 1 := rfl
          rw [this, signZ_add_one]
        rw [hs, Int.neg_mul, Int.neg_mul, Int.mul_comm (signZ (Int.ofNat j.val))]
        omega
      · simp [hij]

/-! ### Non-dependent `faceS`, `frontFaceS`, `backFaceS` on `Option (SSimp X)` -/

private def faceS (X : ReducedSSet) (i : Nat) : Option (SSimp X) → Option (SSimp X)
  | none => none
  | some ⟨n, σ⟩ =>
    if h : i < n + 1 then
      (X.face ⟨i, h⟩ σ).map (fun t => ⟨n - 1, t⟩)
    else none

private def frontFaceS (X : ReducedSSet) : Nat → Option (SSimp X) → Option (SSimp X)
  | 0, o => o
  | k + 1, o =>
    match o with
    | none => none
    | some ⟨n, σ⟩ => frontFaceS X k (faceS X n (some ⟨n, σ⟩))

private def backFaceS (X : ReducedSSet) : Nat → Option (SSimp X) → Option (SSimp X)
  | 0, o => o
  | p + 1, o => backFaceS X p (faceS X 0 o)

private theorem faceS_faceS (X : ReducedSSet) (i j : Nat) (hij : i ≤ j)
    (o : Option (SSimp X)) :
    faceS X i (faceS X (j + 1) o) = faceS X j (faceS X i o) := by
  cases o with
  | none => rfl
  | some s =>
    rcases s with ⟨n, σ⟩
    cases n with
    | zero => exact Empty.elim (X.reduced0 σ)
    | succ m =>
      simp only [faceS]
      by_cases hj : j < m + 1
      · have hj1 : j + 1 < m + 1 + 1 := by omega
        have hi : i < m + 1 := by omega
        have hi1 : i < m + 1 + 1 := by omega
        simp only [hj1, hi1, ↓reduceDIte]
        have hff := X.face_face ⟨i, hi⟩ ⟨j, hj⟩ σ hij
        cases hf1 : X.face ⟨j + 1, hj1⟩ σ with
        | none =>
          cases hf2 : X.face ⟨i, hi1⟩ σ with
          | none => rfl
          | some t2 =>
            simp only [Option.map_none, Option.map_some, Nat.add_sub_cancel, hj, ↓reduceDIte]
            rw [hf1, hf2] at hff
            simp only [Option.bind_none, Option.bind_some] at hff
            rw [← hff]; rfl
        | some t1 =>
          cases hf2 : X.face ⟨i, hi1⟩ σ with
          | none =>
            simp only [Option.map_none, Option.map_some, Nat.add_sub_cancel, hi, ↓reduceDIte]
            rw [hf1, hf2] at hff
            simp only [Option.bind_none, Option.bind_some] at hff
            rw [hff]; rfl
          | some t2 =>
            simp only [Option.map_some, Nat.add_sub_cancel, hi, hj, ↓reduceDIte]
            rw [hf1, hf2] at hff
            simp only [Option.bind_some] at hff
            rw [hff]
      · have hj1 : ¬ j + 1 < m + 1 + 1 := by omega
        simp only [hj1, ↓reduceDIte]
        by_cases hi1 : i < m + 1 + 1
        · simp only [hi1, ↓reduceDIte]
          cases X.face ⟨i, hi1⟩ σ with
          | none => rfl
          | some t => simp [hj]
        · simp [hi1]

private theorem faceS_deg (X : ReducedSSet) (i : Nat) (s t : SSimp X)
    (h : faceS X i (some s) = some t) : t.1 = s.1 - 1 := by
  rcases s with ⟨n, σ⟩
  simp only [faceS] at h
  split at h
  · cases hf : X.face _ σ with
    | none => rw [hf] at h; cases h
    | some u => rw [hf] at h; cases h; rfl
  · cases h

private theorem frontFaceS_none (X : ReducedSSet) (k : Nat) :
    frontFaceS X k none = none := by
  cases k <;> rfl

private theorem backFaceS_none (X : ReducedSSet) (p : Nat) :
    backFaceS X p none = none := by
  induction p with
  | zero => rfl
  | succ p ih => simpa [backFaceS, faceS] using ih

private theorem frontFace_eq_frontFaceS (X : ReducedSSet) (n k : Nat)
    (o : Option (X.Simplex (n + k))) :
    (frontFace X n k o).map (fun t => (⟨n, t⟩ : SSimp X)) =
    frontFaceS X k (o.map (fun s => (⟨n + k, s⟩ : SSimp X))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [frontFace]
    rw [ih]
    cases o with
    | none => simp [frontFaceS_none]
    | some s =>
      simp only [Option.map_some, Option.bind_some, frontFaceS, faceS, Nat.lt_succ_self,
        ↓reduceDIte]
      cases X.face ⟨n + k + 1, Nat.lt_succ_self _⟩ s with
      | none => rfl
      | some t => rfl

private theorem backFace_eq_backFaceS (X : ReducedSSet) (p q : Nat)
    (o : Option (X.Simplex (p + q))) :
    (backFace X p q o).map (fun t => (⟨q, t⟩ : SSimp X)) =
    backFaceS X p (o.map (fun s => (⟨p + q, s⟩ : SSimp X))) := by
  induction p with
  | zero =>
    simp only [backFace, backFaceS]
    have hcast_opt : ∀ (n m : Nat) (h : n = m) (x : Option (X.Simplex n)),
        (h ▸ x).map (fun t => (⟨m, t⟩ : SSimp X)) = x.map (fun t => (⟨n, t⟩ : SSimp X)) := by
      intro n m h x; subst h; rfl
    exact hcast_opt (0 + q) q (Nat.zero_add q) o
  | succ p ih =>
    simp only [backFace]
    rw [ih]
    cases o with
    | none => simp [backFaceS, faceS]
    | some s =>
      simp only [Option.map_some, Option.bind_some, backFaceS, faceS, Nat.zero_lt_succ,
        ↓reduceDIte]
      cases X.face ⟨0, Nat.zero_lt_succ _⟩ s with
      | none => rfl
      | some t =>
        simp only [Option.map_some]
        have hcast : ∀ (n m : Nat) (h : n = m) (x : X.Simplex n),
            (⟨m, h ▸ x⟩ : SSimp X) = ⟨n, x⟩ := by
          intro n m h x; subst h; rfl
        rw [hcast (p + 1 + q - 1) (p + q) (by omega) t]

private theorem frontFaceS_deg (X : ReducedSSet) (k : Nat) (s t : SSimp X)
    (h : frontFaceS X k (some s) = some t) : t.1 = s.1 - k := by
  induction k generalizing s with
  | zero => cases h; simp
  | succ k ih =>
    rcases s with ⟨n, σ⟩
    simp only [frontFaceS] at h
    cases hf : faceS X n (some ⟨n, σ⟩) with
    | none => rw [hf, frontFaceS_none] at h; cases h
    | some u =>
      rw [hf] at h
      have hu := faceS_deg X n ⟨n, σ⟩ u hf
      have ht := ih u h
      omega

private theorem backFaceS_deg (X : ReducedSSet) (p : Nat) (s t : SSimp X)
    (h : backFaceS X p (some s) = some t) : t.1 = s.1 - p := by
  induction p generalizing s with
  | zero => cases h; simp
  | succ p ih =>
    simp only [backFaceS] at h
    cases hf : faceS X 0 (some s) with
    | none => rw [hf, backFaceS_none] at h; cases h
    | some u =>
      rw [hf] at h
      have hu := faceS_deg X 0 s u hf
      have ht := ih u h
      omega

private theorem frontFaceS_frontFaceS (X : ReducedSSet) (b c : Nat) (o : Option (SSimp X)) :
    frontFaceS X b (frontFaceS X c o) = frontFaceS X (b + c) o := by
  induction c generalizing o with
  | zero => simp [frontFaceS]
  | succ c ih =>
    cases o with
    | none => simp [frontFaceS_none]
    | some s =>
      rcases s with ⟨n, σ⟩
      have h1 : b + (c + 1) = (b + c) + 1 := by omega
      rw [h1]
      simp only [frontFaceS]
      exact ih (faceS X n (some ⟨n, σ⟩))

private theorem backFaceS_backFaceS (X : ReducedSSet) (a b : Nat) (o : Option (SSimp X)) :
    backFaceS X b (backFaceS X a o) = backFaceS X (a + b) o := by
  induction a generalizing o with
  | zero => simp [backFaceS]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [backFaceS]
    exact ih (faceS X 0 o)

private theorem frontFaceS_faceS_le (X : ReducedSSet) (k i : Nat) (o : Option (SSimp X))
    (hle : ∀ s, o = some s → i + k ≤ s.1 - 1) :
    frontFaceS X k (faceS X i o) = faceS X i (frontFaceS X k o) := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    cases o with
    | none => simp [faceS, frontFaceS_none]
    | some s =>
      have hle' := hle s rfl
      have hge := ssimp_ge_two X s
      rcases s with ⟨n, σ⟩
      simp only at hle' hge
      have hL : frontFaceS X (k + 1) (faceS X i (some ⟨n, σ⟩)) =
          frontFaceS X k (faceS X (n - 1) (faceS X i (some ⟨n, σ⟩))) := by
        cases hf : faceS X i (some ⟨n, σ⟩) with
        | none => simp [frontFaceS_none, faceS]
        | some u =>
          have hu := faceS_deg X i ⟨n, σ⟩ u hf
          rcases u with ⟨nu, σu⟩
          simp only at hu
          subst hu
          rfl
      have hR : frontFaceS X (k + 1) (some ⟨n, σ⟩) =
          frontFaceS X k (faceS X n (some ⟨n, σ⟩)) := rfl
      rw [hL, hR]
      have hcomm : faceS X (n - 1) (faceS X i (some ⟨n, σ⟩)) =
          faceS X i (faceS X n (some ⟨n, σ⟩)) := by
        have h1 : n = (n - 1) + 1 := by omega
        have h2 : i ≤ n - 1 := by omega
        have hcomm' := faceS_faceS X i (n - 1) h2 (some ⟨n, σ⟩)
        rw [← h1] at hcomm'
        exact hcomm'.symm
      rw [hcomm]
      exact ih (faceS X n (some ⟨n, σ⟩)) (fun u hu => by
        have hdu := faceS_deg X n ⟨n, σ⟩ u hu; dsimp at hdu; omega)

private theorem frontFaceS_faceS_gt (X : ReducedSSet) (k i : Nat) (o : Option (SSimp X))
    (hgt : ∀ s, o = some s → s.1 - k ≤ i ∧ i ≤ s.1) :
    frontFaceS X k (faceS X i o) = frontFaceS X (k + 1) o := by
  induction k generalizing o i with
  | zero =>
    cases o with
    | none => simp [faceS, frontFaceS_none]
    | some s =>
      rcases s with ⟨n, σ⟩
      have h := hgt ⟨n, σ⟩ rfl
      dsimp at h
      have hi : i = n := by omega
      subst hi
      rfl
  | succ k ih =>
    cases o with
    | none => simp [faceS, frontFaceS_none]
    | some s =>
      rcases s with ⟨n, σ⟩
      have h := hgt ⟨n, σ⟩ rfl
      have hge := ssimp_ge_two X ⟨n, σ⟩
      simp only at h hge
      by_cases hin : i = n
      · subst hin; rfl
      · have hL : frontFaceS X (k + 1) (faceS X i (some ⟨n, σ⟩)) =
            frontFaceS X k (faceS X (n - 1) (faceS X i (some ⟨n, σ⟩))) := by
          cases hf : faceS X i (some ⟨n, σ⟩) with
          | none => simp [frontFaceS_none, faceS]
          | some u =>
            have hu := faceS_deg X i ⟨n, σ⟩ u hf
            rcases u with ⟨nu, σu⟩; simp only at hu; subst hu; rfl
        rw [hL]
        have hcomm : faceS X (n - 1) (faceS X i (some ⟨n, σ⟩)) =
            faceS X i (faceS X n (some ⟨n, σ⟩)) := by
          have h1 : n = (n - 1) + 1 := by omega
          have h2 : i ≤ n - 1 := by omega
          have hcomm' := faceS_faceS X i (n - 1) h2 (some ⟨n, σ⟩)
          rw [← h1] at hcomm'
          exact hcomm'.symm
        rw [hcomm]
        have hstep := ih i (faceS X n (some ⟨n, σ⟩)) (fun u hu => by
          have hdu := faceS_deg X n ⟨n, σ⟩ u hu; dsimp at hdu; omega)
        exact hstep

private theorem backFaceS_faceS_le (X : ReducedSSet) (p i : Nat) (hi : i ≤ p)
    (o : Option (SSimp X)) :
    backFaceS X p (faceS X i o) = backFaceS X (p + 1) o := by
  induction p generalizing i o with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ p ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [backFaceS]
      rw [faceS_faceS X 0 i' (Nat.zero_le _) o]
      exact ih i' (by omega) (faceS X 0 o)

private theorem backFaceS_faceS_gt (X : ReducedSSet) (p j : Nat) (o : Option (SSimp X)) :
    backFaceS X p (faceS X (p + j) o) = faceS X j (backFaceS X p o) := by
  induction p generalizing o with
  | zero => simp [backFaceS]
  | succ p ih =>
    have h1 : p + 1 + j = (p + j) + 1 := by omega
    rw [h1]
    simp only [backFaceS]
    rw [faceS_faceS X 0 (p + j) (Nat.zero_le _) o]
    exact ih (faceS X 0 o)

private theorem backFaceS_frontFaceS (X : ReducedSSet) (p k : Nat) (o : Option (SSimp X))
    (hle : ∀ s, o = some s → p + k ≤ s.1) :
    backFaceS X p (frontFaceS X k o) = frontFaceS X k (backFaceS X p o) := by
  induction p generalizing o with
  | zero => rfl
  | succ p ih =>
    simp only [backFaceS]
    have h1 : faceS X 0 (frontFaceS X k o) = frontFaceS X k (faceS X 0 o) :=
      (frontFaceS_faceS_le X k 0 o (fun s hs => by
        have := hle s hs; omega)).symm
    rw [h1]
    exact ih (faceS X 0 o) (fun u hu => by
      cases o with
      | none => simp [faceS] at hu
      | some s =>
        have hds := faceS_deg X 0 s u hu
        have := hle s rfl
        omega)

private theorem ssimp_cast_eq (X : ReducedSSet) {n m : Nat} (h : m = n) (σ : X.Simplex n) :
    (⟨m, h.symm ▸ σ⟩ : SSimp X) = ⟨n, σ⟩ := by
  subst h; rfl

private theorem sumZ_awCoprod (X : ReducedSSet) (s : SSimp X)
    (g : SSimp X × SSimp X → Int) :
    sumZ ((awCoprod X s).map fun p => p.1 * g p.2) =
    sumZ ((List.range (s.1 + 1)).map fun p =>
      if 2 ≤ p ∧ p + 2 ≤ s.1 then
        match frontFaceS X (s.1 - p) (some s), backFaceS X p (some s) with
        | some u, some v => g (u, v)
        | _, _ => 0
      else 0) := by
  unfold awCoprod
  rw [sumZ_flatMap]
  apply sumZ_congr
  intro p _
  by_cases hp : 2 ≤ p ∧ p + 2 ≤ s.1
  · rw [dif_pos hp, if_pos hp]
    dsimp only
    have h1 : p + (s.1 - p) = s.1 := Nat.add_sub_of_le (by omega)
    have hF := frontFace_eq_frontFaceS X p (s.1 - p) (some (h1.symm ▸ s.2))
    have hB := backFace_eq_backFaceS X p (s.1 - p) (some (h1.symm ▸ s.2))
    have hcast : (⟨p + (s.1 - p), h1.symm ▸ s.2⟩ : SSimp X) = s := ssimp_cast_eq X h1 s.2
    simp only [Option.map_some, hcast] at hF hB
    rw [← hF, ← hB]
    cases frontFace X p (s.1 - p) (some (h1.symm ▸ s.2)) with
    | none => rfl
    | some fa =>
      cases backFace X p (s.1 - p) (some (h1.symm ▸ s.2)) with
      | none => rfl
      | some fb => simp [sumZ]
  · rw [dif_neg hp, if_neg hp]; rfl

private theorem evalZ_awCoprod (X : ReducedSSet) (s a b : SSimp X) :
    evalZ (awCoprod X s) (a, b) =
    if 2 ≤ a.1 ∧ 2 ≤ b.1 ∧ a.1 + b.1 = s.1 ∧
       frontFaceS X b.1 (some s) = some a ∧ backFaceS X a.1 (some s) = some b
    then 1 else 0 := by
  have hev : evalZ (awCoprod X s) (a, b) =
      sumZ ((awCoprod X s).map fun p => p.1 * (if p.2 = (a, b) then 1 else 0)) := by
    induction (awCoprod X s) with
    | nil => rfl
    | cons q r ih =>
      rcases q with ⟨c, y⟩
      simp only [evalZ, List.map_cons, sumZ, ih]
      split <;> simp
  rw [hev, sumZ_awCoprod X s (fun p => if p = (a, b) then 1 else 0)]
  by_cases hcond : 2 ≤ a.1 ∧ 2 ≤ b.1 ∧ a.1 + b.1 = s.1
  · rcases hcond with ⟨ha2, hb2, hab⟩
    have hlt : a.1 < s.1 + 1 := by omega
    rw [sumZ_range_unique (s.1 + 1) a.1 hlt]
    · have hp : 2 ≤ a.1 ∧ a.1 + 2 ≤ s.1 := by omega
      have hsub : s.1 - a.1 = b.1 := by omega
      rw [if_pos hp, hsub]
      cases hF : frontFaceS X b.1 (some s) with
      | none => simp
      | some u =>
        cases hB : backFaceS X a.1 (some s) with
        | none => simp
        | some v =>
          simp only [Prod.mk.injEq, Option.some.injEq, ha2, hb2, hab, true_and]
    · intro p _ hne
      by_cases hp : 2 ≤ p ∧ p + 2 ≤ s.1
      · rw [if_pos hp]
        cases hF : frontFaceS X (s.1 - p) (some s) with
        | none => rfl
        | some u =>
          cases hB : backFaceS X p (some s) with
          | none => rfl
          | some v =>
            have hu := frontFaceS_deg X (s.1 - p) s u hF
            have hne' : (u, v) ≠ (a, b) := fun he => by
              have hua : u.1 = a.1 := congrArg (fun q => q.1.1) he
              omega
            simp [hne']
      · rw [if_neg hp]
  · rw [if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩)]
    rw [sumZ_congr (g := fun _ => 0)]
    · exact sumZ_map_zero _
    · intro p _
      by_cases hp : 2 ≤ p ∧ p + 2 ≤ s.1
      · rw [if_pos hp]
        cases hF : frontFaceS X (s.1 - p) (some s) with
        | none => rfl
        | some u =>
          cases hB : backFaceS X p (some s) with
          | none => rfl
          | some v =>
            have hu := frontFaceS_deg X (s.1 - p) s u hF
            have hv := backFaceS_deg X p s v hB
            have hne' : (u, v) ≠ (a, b) := fun he => by
              have hua : u.1 = a.1 := congrArg (fun q => q.1.1) he
              have hvb : v.1 = b.1 := congrArg (fun q => q.2.1) he
              exact hcond ⟨by omega, by omega, by omega⟩
            simp [hne']
      · rw [if_neg hp]

private theorem evalZ_linComp_assocProd {α β γ : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (v : List (Int × ((α × β) × γ))) (a : α) (b : β) (c : γ) :
    evalZ (v.flatMap fun p => scaleZ p.1 (assocProd p.2)) (a, (b, c)) = evalZ v ((a, b), c) := by
  induction v with
  | nil => rfl
  | cons q r ih =>
    rcases q with ⟨cq, ⟨x, y⟩, z⟩
    rw [List.flatMap_cons, evalZ_append, ih]
    simp only [assocProd, scaleZ, List.map_singleton,
      Int.mul_one, evalZ, Int.add_zero, Prod.mk.injEq]
    by_cases h1 : x = a <;> by_cases h2 : y = b <;> by_cases h3 : z = c <;>
      simp [h1, h2, h3]

private theorem awCoprod_coassoc (X : ReducedSSet) :
    LinEq (linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)))
          (linComp (tensorRightEven (awCoprod X)) (awCoprod X)) := by
  intro s y
  rcases y with ⟨a, b, c⟩
  have hL : evalZ (linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)) s)
      (a, (b, c)) =
      sumZ ((awCoprod X s).map fun p =>
        p.1 * (if p.2.2 = c then evalZ (awCoprod X p.2.1) (a, b) else 0)) := by
    rw [linComp, evalZ_linComp_assocProd, evalZ_linComp]
    apply sumZ_congr
    intro p _
    rcases p with ⟨cp, p1, p2⟩
    rw [evalZ_tensorLeft]
  have hR : evalZ (linComp (tensorRightEven (awCoprod X)) (awCoprod X) s) (a, (b, c)) =
      sumZ ((awCoprod X s).map fun p =>
        p.1 * (if p.2.1 = a then evalZ (awCoprod X p.2.2) (b, c) else 0)) := by
    rw [evalZ_linComp]
    apply sumZ_congr
    intro p _
    rcases p with ⟨cp, p1, p2⟩
    rw [evalZ_tensorRightEven]
  rw [hL, hR]
  rw [sumZ_awCoprod X s (fun p => if p.2 = c then evalZ (awCoprod X p.1) (a, b) else 0)]
  rw [sumZ_awCoprod X s (fun p => if p.1 = a then evalZ (awCoprod X p.2) (b, c) else 0)]
  by_cases hcond : 2 ≤ a.1 ∧ 2 ≤ b.1 ∧ 2 ≤ c.1 ∧ a.1 + b.1 + c.1 = s.1
  · rcases hcond with ⟨ha2, hb2, hc2, habc⟩
    have hL1 : sumZ ((List.range (s.1 + 1)).map fun p =>
        if 2 ≤ p ∧ p + 2 ≤ s.1 then
          match frontFaceS X (s.1 - p) (some s), backFaceS X p (some s) with
          | some u, some v => if v = c then evalZ (awCoprod X u) (a, b) else 0
          | _, _ => 0
        else 0) =
        if frontFaceS X (b.1 + c.1) (some s) = some a ∧
           frontFaceS X c.1 (backFaceS X a.1 (some s)) = some b ∧
           backFaceS X (a.1 + b.1) (some s) = some c
        then 1 else 0 := by
      rw [sumZ_range_unique (s.1 + 1) (a.1 + b.1) (by omega)]
      · have hp : 2 ≤ a.1 + b.1 ∧ a.1 + b.1 + 2 ≤ s.1 := by omega
        have hsub : s.1 - (a.1 + b.1) = c.1 := by omega
        rw [if_pos hp, hsub]
        cases hF : frontFaceS X c.1 (some s) with
        | none =>
          have hfa : frontFaceS X (b.1 + c.1) (some s) = none := by
            rw [← frontFaceS_frontFaceS, hF, frontFaceS_none]
          simp [hfa]
        | some u =>
          cases hB : backFaceS X (a.1 + b.1) (some s) with
          | none => simp
          | some v =>
            have hu : u.1 = a.1 + b.1 := by
              have := frontFaceS_deg X c.1 s u hF; omega
            have hff : frontFaceS X b.1 (some u) = frontFaceS X (b.1 + c.1) (some s) := by
              rw [← hF, frontFaceS_frontFaceS]
            have hbf : backFaceS X a.1 (some u) =
                frontFaceS X c.1 (backFaceS X a.1 (some s)) := by
              rw [← hF, backFaceS_frontFaceS X a.1 c.1 (some s) (by
                intro t ht; cases ht; omega)]
            dsimp only
            by_cases hvc : v = c
            · subst hvc
              rw [if_pos rfl, evalZ_awCoprod]
              simp only [ha2, hb2, hu.symm, hff, hbf, true_and, and_true]
            · rw [if_neg hvc, if_neg]
              intro ⟨_, _, hc⟩; exact hvc (Option.some.inj hc)
      · intro p _ hne
        by_cases hp : 2 ≤ p ∧ p + 2 ≤ s.1
        · rw [if_pos hp]
          cases hF : frontFaceS X (s.1 - p) (some s) with
          | none => rfl
          | some u =>
            cases hB : backFaceS X p (some s) with
            | none => rfl
            | some v =>
              dsimp only
              have hu := frontFaceS_deg X (s.1 - p) s u hF
              by_cases hvc : v = c
              · rw [if_pos hvc, evalZ_awCoprod, if_neg]
                intro hc; omega
              · rw [if_neg hvc]
        · rw [if_neg hp]
    have hR1 : sumZ ((List.range (s.1 + 1)).map fun p =>
        if 2 ≤ p ∧ p + 2 ≤ s.1 then
          match frontFaceS X (s.1 - p) (some s), backFaceS X p (some s) with
          | some u, some v => if u = a then evalZ (awCoprod X v) (b, c) else 0
          | _, _ => 0
        else 0) =
        if frontFaceS X (b.1 + c.1) (some s) = some a ∧
           frontFaceS X c.1 (backFaceS X a.1 (some s)) = some b ∧
           backFaceS X (a.1 + b.1) (some s) = some c
        then 1 else 0 := by
      rw [sumZ_range_unique (s.1 + 1) a.1 (by omega)]
      · have hp : 2 ≤ a.1 ∧ a.1 + 2 ≤ s.1 := by omega
        have hsub : s.1 - a.1 = b.1 + c.1 := by omega
        rw [if_pos hp, hsub]
        cases hF : frontFaceS X (b.1 + c.1) (some s) with
        | none => simp
        | some u =>
          cases hB : backFaceS X a.1 (some s) with
          | none =>
            have hbc : backFaceS X (a.1 + b.1) (some s) = none := by
              rw [← backFaceS_backFaceS, hB, backFaceS_none]
            simp [hbc]
          | some v =>
            have hv : v.1 = b.1 + c.1 := by
              have := backFaceS_deg X a.1 s v hB; omega
            have hbf : backFaceS X b.1 (some v) = backFaceS X (a.1 + b.1) (some s) := by
              rw [← hB, backFaceS_backFaceS]
            dsimp only
            by_cases hua : u = a
            · subst hua
              rw [if_pos rfl, evalZ_awCoprod]
              simp only [hb2, hc2, hv.symm, hbf, true_and]
            · rw [if_neg hua, if_neg]
              intro ⟨ha, _, _⟩; exact hua (Option.some.inj ha)
      · intro p _ hne
        by_cases hp : 2 ≤ p ∧ p + 2 ≤ s.1
        · rw [if_pos hp]
          cases hF : frontFaceS X (s.1 - p) (some s) with
          | none => rfl
          | some u =>
            cases hB : backFaceS X p (some s) with
            | none => rfl
            | some v =>
              dsimp only
              have hu := frontFaceS_deg X (s.1 - p) s u hF
              have hne' : u ≠ a := fun he => by rw [he] at hu; omega
              rw [if_neg hne']
        · rw [if_neg hp]
    rw [hL1, hR1]
  · have hLz : sumZ ((List.range (s.1 + 1)).map fun p =>
        if 2 ≤ p ∧ p + 2 ≤ s.1 then
          match frontFaceS X (s.1 - p) (some s), backFaceS X p (some s) with
          | some u, some v => if v = c then evalZ (awCoprod X u) (a, b) else 0
          | _, _ => 0
        else 0) = 0 := by
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro p _
        by_cases hp : 2 ≤ p ∧ p + 2 ≤ s.1
        · rw [if_pos hp]
          cases hF : frontFaceS X (s.1 - p) (some s) with
          | none => rfl
          | some u =>
            cases hB : backFaceS X p (some s) with
            | none => rfl
            | some v =>
              dsimp only
              have hu := frontFaceS_deg X (s.1 - p) s u hF
              have hv := backFaceS_deg X p s v hB
              by_cases hvc : v = c
              · rw [if_pos hvc, evalZ_awCoprod, if_neg]
                intro hc
                rw [hvc] at hv
                exact hcond ⟨hc.1, hc.2.1, by omega, by omega⟩
              · rw [if_neg hvc]
        · rw [if_neg hp]
    have hRz : sumZ ((List.range (s.1 + 1)).map fun p =>
        if 2 ≤ p ∧ p + 2 ≤ s.1 then
          match frontFaceS X (s.1 - p) (some s), backFaceS X p (some s) with
          | some u, some v => if u = a then evalZ (awCoprod X v) (b, c) else 0
          | _, _ => 0
        else 0) = 0 := by
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro p _
        by_cases hp : 2 ≤ p ∧ p + 2 ≤ s.1
        · rw [if_pos hp]
          cases hF : frontFaceS X (s.1 - p) (some s) with
          | none => rfl
          | some u =>
            cases hB : backFaceS X p (some s) with
            | none => rfl
            | some v =>
              dsimp only
              have hu := frontFaceS_deg X (s.1 - p) s u hF
              have hv := backFaceS_deg X p s v hB
              by_cases hua : u = a
              · rw [if_pos hua, evalZ_awCoprod, if_neg]
                intro hc
                rw [hua] at hu
                exact hcond ⟨by omega, hc.1, hc.2.1, by omega⟩
              · rw [if_neg hua]
        · rw [if_neg hp]
    rw [hLz, hRz]

private theorem evalZ_sBoundary_faceS (X : ReducedSSet) (s y : SSimp X) :
    evalZ (sBoundary X s) y =
    sumZ ((List.finRange (s.1 + 1)).map fun i =>
      if faceS X i.val (some s) = some y then signZ (Int.ofNat i.val) else 0) := by
  rw [evalZ_sBoundary]
  apply sumZ_congr
  intro i _
  rcases s with ⟨n, σ⟩
  simp only [faceS, i.isLt, ↓reduceDIte]
  cases X.face i σ with
  | none => simp
  | some t => simp

private theorem sumZ_finRange_add (m n : Nat) (f : Nat → Int) :
    sumZ ((List.finRange (m + n)).map fun i => f i.val) =
    sumZ ((List.finRange m).map fun i => f i.val) +
    sumZ ((List.finRange n).map fun j => f (m + j.val)) := by
  induction n with
  | zero => simp [List.finRange_zero, sumZ]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1, sumZ_finRange_split_last (m + k) (fun i => f i.val)]
    rw [ih, sumZ_finRange_split_last k (fun j => f (m + j.val))]
    dsimp only
    omega

private theorem awCoprod_leibniz (X : ReducedSSet) :
    LinEq (linComp (awCoprod X) (sBoundary X))
          (linAdd (linComp (tensorLeft (sBoundary X)) (awCoprod X))
                  (linComp (tensorRight ssimpDeg (sBoundary X)) (awCoprod X))) := by
  intro s p
  rcases p with ⟨a, b⟩
  have ha2 := ssimp_ge_two X a
  have hb2 := ssimp_ge_two X b
  have hLHS : evalZ (linComp (awCoprod X) (sBoundary X) s) (a, b) =
      sumZ ((List.finRange (s.1 + 1)).map fun i =>
        signZ (Int.ofNat i.val) *
        match faceS X i.val (some s) with
        | none => 0
        | some t => evalZ (awCoprod X t) (a, b)) := by
    rw [evalZ_linComp]
    rcases s with ⟨ns, σs⟩
    unfold sBoundary
    rw [sumZ_flatMap]
    apply sumZ_congr
    intro i _
    simp only [faceS, i.isLt, ↓reduceDIte]
    cases X.face i σs with
    | none => simp [sumZ]
    | some t => simp [sumZ]
  have hR1 : evalZ (linComp (tensorLeft (sBoundary X)) (awCoprod X) s) (a, b) =
      sumZ ((List.range (s.1 + 1)).map fun q =>
        if 2 ≤ q ∧ q + 2 ≤ s.1 then
          match frontFaceS X (s.1 - q) (some s), backFaceS X q (some s) with
          | some u, some v => if v = b then evalZ (sBoundary X u) a else 0
          | _, _ => 0
        else 0) := by
    rw [evalZ_linComp]
    have hcong : sumZ ((awCoprod X s).map fun p =>
          p.1 * evalZ (tensorLeft (sBoundary X) p.2) (a, b)) =
        sumZ ((awCoprod X s).map fun p =>
          p.1 * (if p.2.2 = b then evalZ (sBoundary X p.2.1) a else 0)) := by
      apply sumZ_congr
      intro q _
      rcases q with ⟨cq, q1, q2⟩
      rw [evalZ_tensorLeft]
    rw [hcong]
    exact sumZ_awCoprod X s (fun p => if p.2 = b then evalZ (sBoundary X p.1) a else 0)
  have hR2 : evalZ (linComp (tensorRight ssimpDeg (sBoundary X)) (awCoprod X) s) (a, b) =
      sumZ ((List.range (s.1 + 1)).map fun q =>
        if 2 ≤ q ∧ q + 2 ≤ s.1 then
          match frontFaceS X (s.1 - q) (some s), backFaceS X q (some s) with
          | some u, some v =>
            if u = a then signZ (ssimpDeg u) * evalZ (sBoundary X v) b else 0
          | _, _ => 0
        else 0) := by
    rw [evalZ_linComp]
    have hcong : sumZ ((awCoprod X s).map fun p =>
          p.1 * evalZ (tensorRight ssimpDeg (sBoundary X) p.2) (a, b)) =
        sumZ ((awCoprod X s).map fun p =>
          p.1 * (if p.2.1 = a then
            signZ (ssimpDeg p.2.1) * evalZ (sBoundary X p.2.2) b else 0)) := by
      apply sumZ_congr
      intro q _
      rcases q with ⟨cq, q1, q2⟩
      rw [evalZ_tensorRight]
    rw [hcong]
    exact sumZ_awCoprod X s (fun p =>
      if p.1 = a then signZ (ssimpDeg p.1) * evalZ (sBoundary X p.2) b else 0)
  simp only [linAdd, evalZ_append]
  rw [hLHS, hR1, hR2]
  by_cases hdeg : s.1 = a.1 + b.1 + 1
  · -- Degree matches: s.1 = a.1 + b.1 + 1
    -- Simplify hR1: only q = a.1 + 1 contributes
    have hR1_val : sumZ ((List.range (s.1 + 1)).map fun q =>
        if 2 ≤ q ∧ q + 2 ≤ s.1 then
          match frontFaceS X (s.1 - q) (some s), backFaceS X q (some s) with
          | some u, some v => if v = b then evalZ (sBoundary X u) a else 0
          | _, _ => 0
        else 0) =
        sumZ ((List.finRange (a.1 + 1)).map fun i =>
          if frontFaceS X b.1 (faceS X i.val (some s)) = some a ∧
             backFaceS X a.1 (faceS X i.val (some s)) = some b
          then signZ (Int.ofNat i.val) else 0) +
        (if frontFaceS X (b.1 + 1) (some s) = some a ∧
            backFaceS X (a.1 + 1) (some s) = some b
         then signZ (Int.ofNat (a.1 + 1)) else 0) := by
      rw [sumZ_range_unique (s.1 + 1) (a.1 + 1) (by omega)]
      · have hq : 2 ≤ a.1 + 1 ∧ a.1 + 1 + 2 ≤ s.1 := by omega
        have hsub : s.1 - (a.1 + 1) = b.1 := by omega
        rw [if_pos hq, hsub]
        have hmatch_fn : ∀ i : Fin (a.1 + 1),
            frontFaceS X b.1 (faceS X i.val (some s)) =
              faceS X i.val (frontFaceS X b.1 (some s)) ∧
            backFaceS X a.1 (faceS X i.val (some s)) =
              backFaceS X (a.1 + 1) (some s) := by
          intro i
          refine ⟨frontFaceS_faceS_le X b.1 i.val (some s) (fun t ht => by
            cases ht; omega), backFaceS_faceS_le X a.1 i.val (by omega) (some s)⟩
        cases hF : frontFaceS X b.1 (some s) with
        | none =>
          have hfa : frontFaceS X (b.1 + 1) (some s) = none := by
            have h1 : b.1 + 1 = 1 + b.1 := by omega
            rw [h1, ← frontFaceS_frontFaceS, hF, frontFaceS_none]
          simp only [hfa, reduceCtorEq, false_and, ↓reduceIte, Int.add_zero]
          symm
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro i _
            rw [(hmatch_fn i).1, hF, faceS]; simp
        | some u =>
          have hu : u.1 = a.1 + 1 := by
            have := frontFaceS_deg X b.1 s u hF; omega
          have hlast : faceS X (a.1 + 1) (some u) = frontFaceS X (b.1 + 1) (some s) := by
            have h1 : b.1 + 1 = 1 + b.1 := by omega
            rw [h1, ← frontFaceS_frontFaceS, hF]
            rcases u with ⟨nu, σu⟩; dsimp at hu; subst hu; rfl
          cases hB : backFaceS X (a.1 + 1) (some s) with
          | none =>
            simp only [reduceCtorEq, and_false, ↓reduceIte, Int.add_zero]
            symm
            rw [sumZ_congr (g := fun _ => 0)]
            · exact sumZ_map_zero _
            · intro i _
              rw [(hmatch_fn i).2, hB]; simp
          | some v =>
            dsimp only
            by_cases hvb : v = b
            · subst hvb
              rw [if_pos rfl, evalZ_sBoundary_faceS, hu]
              rw [sumZ_finRange_split_last (a.1 + 1)]
              congr 1
              · apply sumZ_congr
                intro i _
                rw [(hmatch_fn i).1, (hmatch_fn i).2, hF, hB]
                simp
              · dsimp only
                rw [hlast]
                simp
            · simp only [hvb, ↓reduceIte, Option.some.injEq, and_false]
              symm
              rw [Int.add_zero, sumZ_congr (g := fun _ => 0)]
              · exact sumZ_map_zero _
              · intro i _
                rw [(hmatch_fn i).2, hB]; simp [hvb]
      · intro q _ hne
        by_cases hq : 2 ≤ q ∧ q + 2 ≤ s.1
        · rw [if_pos hq]
          cases hF : frontFaceS X (s.1 - q) (some s) with
          | none => rfl
          | some u =>
            cases hB : backFaceS X q (some s) with
            | none => rfl
            | some v =>
              dsimp only
              have hv := backFaceS_deg X q s v hB
              have hne' : v ≠ b := fun he => by rw [he] at hv; omega
              rw [if_neg hne']
        · rw [if_neg hq]
    -- Simplify hR2: only q = a.1 contributes
    have hR2_val : sumZ ((List.range (s.1 + 1)).map fun q =>
        if 2 ≤ q ∧ q + 2 ≤ s.1 then
          match frontFaceS X (s.1 - q) (some s), backFaceS X q (some s) with
          | some u, some v =>
            if u = a then signZ (ssimpDeg u) * evalZ (sBoundary X v) b else 0
          | _, _ => 0
        else 0) =
        (if frontFaceS X (b.1 + 1) (some s) = some a ∧
            backFaceS X (a.1 + 1) (some s) = some b
         then signZ (Int.ofNat a.1) else 0) +
        sumZ ((List.finRange (b.1 + 1)).map fun j =>
          if frontFaceS X b.1 (faceS X (a.1 + 1 + j.val) (some s)) = some a ∧
             backFaceS X a.1 (faceS X (a.1 + 1 + j.val) (some s)) = some b
          then signZ (Int.ofNat (a.1 + 1 + j.val)) else 0) := by
      rw [sumZ_range_unique (s.1 + 1) a.1 (by omega)]
      · have hq : 2 ≤ a.1 ∧ a.1 + 2 ≤ s.1 := by omega
        have hsub : s.1 - a.1 = b.1 + 1 := by omega
        rw [if_pos hq, hsub]
        have hmatch_fn : ∀ j : Fin (b.1 + 1),
            frontFaceS X b.1 (faceS X (a.1 + 1 + j.val) (some s)) =
              frontFaceS X (b.1 + 1) (some s) ∧
            backFaceS X a.1 (faceS X (a.1 + 1 + j.val) (some s)) =
              faceS X (j.val + 1) (backFaceS X a.1 (some s)) := by
          intro j
          refine ⟨frontFaceS_faceS_gt X b.1 (a.1 + 1 + j.val) (some s) (fun t ht => by
            cases ht; omega), ?_⟩
          have h1 : a.1 + 1 + j.val = a.1 + (j.val + 1) := by omega
          rw [h1]
          exact backFaceS_faceS_gt X a.1 (j.val + 1) (some s)
        cases hF : frontFaceS X (b.1 + 1) (some s) with
        | none =>
          simp only [reduceCtorEq, false_and, ↓reduceIte, Int.zero_add]
          symm
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro j _
            rw [(hmatch_fn j).1, hF]; simp
        | some u =>
          cases hB : backFaceS X a.1 (some s) with
          | none =>
            have hba : backFaceS X (a.1 + 1) (some s) = none := by
              rw [← backFaceS_backFaceS, hB, backFaceS_none]
            simp only [hba, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add]
            symm
            rw [sumZ_congr (g := fun _ => 0)]
            · exact sumZ_map_zero _
            · intro j _
              rw [(hmatch_fn j).2, hB, faceS]; simp
          | some v =>
            have hv : v.1 = b.1 + 1 := by
              have := backFaceS_deg X a.1 s v hB; omega
            have hfirst : faceS X 0 (some v) = backFaceS X (a.1 + 1) (some s) := by
              rw [← backFaceS_backFaceS, hB]; rfl
            dsimp only
            by_cases hua : u = a
            · subst hua
              rw [if_pos rfl, evalZ_sBoundary_faceS, hv, ssimpDeg]
              rw [sumZ_finRange_succ (b.1 + 1), Int.mul_add]
              congr 1
              · rw [hfirst]
                by_cases hbb : backFaceS X (u.1 + 1) (some s) = some b
                · simp [hbb, signZ]
                · simp [hbb]
              · rw [← sumZ_map_mul_left]
                apply sumZ_congr
                intro j _
                rw [(hmatch_fn j).1, (hmatch_fn j).2, hF, hB]
                simp only [Fin.succ, true_and]
                by_cases hfj : faceS X (j.val + 1) (some v) = some b
                · simp only [hfj, ↓reduceIte]
                  rw [← signZ_add]
                  congr 1
                  exact congrArg Int.ofNat (by omega)
                · simp [hfj]
            · simp only [hua, ↓reduceIte, Option.some.injEq, false_and]
              symm
              rw [Int.zero_add, sumZ_congr (g := fun _ => 0)]
              · exact sumZ_map_zero _
              · intro j _
                rw [(hmatch_fn j).1, hF]; simp [hua]
      · intro q _ hne
        by_cases hq : 2 ≤ q ∧ q + 2 ≤ s.1
        · rw [if_pos hq]
          cases hF : frontFaceS X (s.1 - q) (some s) with
          | none => rfl
          | some u =>
            cases hB : backFaceS X q (some s) with
            | none => rfl
            | some v =>
              dsimp only
              have hu := frontFaceS_deg X (s.1 - q) s u hF
              have hne' : u ≠ a := fun he => by rw [he] at hu; omega
              rw [if_neg hne']
        · rw [if_neg hq]
    -- Simplify LHS by splitting Fin (s.1 + 1) = Fin (a.1 + 1 + (b.1 + 1))
    have hLHS_split : sumZ ((List.finRange (s.1 + 1)).map fun i =>
        signZ (Int.ofNat i.val) *
        match faceS X i.val (some s) with
        | none => 0
        | some t => evalZ (awCoprod X t) (a, b)) =
        sumZ ((List.finRange (a.1 + 1)).map fun i =>
          if frontFaceS X b.1 (faceS X i.val (some s)) = some a ∧
             backFaceS X a.1 (faceS X i.val (some s)) = some b
          then signZ (Int.ofNat i.val) else 0) +
        sumZ ((List.finRange (b.1 + 1)).map fun j =>
          if frontFaceS X b.1 (faceS X (a.1 + 1 + j.val) (some s)) = some a ∧
             backFaceS X a.1 (faceS X (a.1 + 1 + j.val) (some s)) = some b
          then signZ (Int.ofNat (a.1 + 1 + j.val)) else 0) := by
      have hterm : ∀ k : Nat,
          signZ (Int.ofNat k) *
          (match faceS X k (some s) with
           | none => 0
           | some t => evalZ (awCoprod X t) (a, b)) =
          if frontFaceS X b.1 (faceS X k (some s)) = some a ∧
             backFaceS X a.1 (faceS X k (some s)) = some b
          then signZ (Int.ofNat k) else 0 := by
        intro k
        cases hf : faceS X k (some s) with
        | none =>
          rw [frontFaceS_none, backFaceS_none]
          simp
        | some t =>
          dsimp only
          have ht := faceS_deg X k s t hf
          rw [evalZ_awCoprod]
          have htab : 2 ≤ a.1 ∧ 2 ≤ b.1 ∧ a.1 + b.1 = t.1 := ⟨ha2, hb2, by omega⟩
          by_cases hfb : frontFaceS X b.1 (some t) = some a ∧ backFaceS X a.1 (some t) = some b
          · simp [htab, hfb]
          · simp [htab, hfb]
      have hlen : s.1 + 1 = (a.1 + 1) + (b.1 + 1) := by omega
      have hrew : sumZ ((List.finRange (s.1 + 1)).map fun i =>
            signZ (Int.ofNat i.val) *
            match faceS X i.val (some s) with
            | none => 0
            | some t => evalZ (awCoprod X t) (a, b)) =
          sumZ ((List.finRange ((a.1 + 1) + (b.1 + 1))).map fun i =>
            if frontFaceS X b.1 (faceS X i.val (some s)) = some a ∧
               backFaceS X a.1 (faceS X i.val (some s)) = some b
            then signZ (Int.ofNat i.val) else 0) := by
        rw [← hlen]
        apply sumZ_congr
        intro i _
        exact hterm i.val
      rw [hrew]
      exact sumZ_finRange_add (a.1 + 1) (b.1 + 1) (fun k =>
        if frontFaceS X b.1 (faceS X k (some s)) = some a ∧
           backFaceS X a.1 (faceS X k (some s)) = some b
        then signZ (Int.ofNat k) else 0)
    rw [hLHS_split, hR1_val, hR2_val]
    have hcancel : (if frontFaceS X (b.1 + 1) (some s) = some a ∧
          backFaceS X (a.1 + 1) (some s) = some b
        then signZ (Int.ofNat (a.1 + 1)) else 0) +
        (if frontFaceS X (b.1 + 1) (some s) = some a ∧
          backFaceS X (a.1 + 1) (some s) = some b
        then signZ (Int.ofNat a.1) else 0) = 0 := by
      split
      · have hs : Int.ofNat (a.1 + 1) = Int.ofNat a.1 + 1 := rfl
        rw [hs, signZ_add_one]; omega
      · rfl
    omega
  · -- Degree mismatch: s.1 ≠ a.1 + b.1 + 1; all three sums vanish!
    have hLz : sumZ ((List.finRange (s.1 + 1)).map fun i =>
        signZ (Int.ofNat i.val) *
        match faceS X i.val (some s) with
        | none => 0
        | some t => evalZ (awCoprod X t) (a, b)) = 0 := by
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro i _
        cases hf : faceS X i.val (some s) with
        | none => simp
        | some t =>
          dsimp only
          have ht := faceS_deg X i.val s t hf
          have hge := ssimp_ge_two X s
          rw [evalZ_awCoprod, if_neg]
          · simp
          · intro hc; omega
    have hR1z : sumZ ((List.range (s.1 + 1)).map fun q =>
        if 2 ≤ q ∧ q + 2 ≤ s.1 then
          match frontFaceS X (s.1 - q) (some s), backFaceS X q (some s) with
          | some u, some v => if v = b then evalZ (sBoundary X u) a else 0
          | _, _ => 0
        else 0) = 0 := by
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro q _
        by_cases hq : 2 ≤ q ∧ q + 2 ≤ s.1
        · rw [if_pos hq]
          cases hF : frontFaceS X (s.1 - q) (some s) with
          | none => rfl
          | some u =>
            cases hB : backFaceS X q (some s) with
            | none => rfl
            | some v =>
              dsimp only
              have hu := frontFaceS_deg X (s.1 - q) s u hF
              have hv := backFaceS_deg X q s v hB
              by_cases hvb : v = b
              · rw [if_pos hvb, evalZ_sBoundary_faceS]
                rw [sumZ_congr (g := fun _ => 0)]
                · exact sumZ_map_zero _
                · intro i _
                  rw [if_neg]
                  intro hf
                  have hda := faceS_deg X i.val u a hf
                  rw [hvb] at hv; omega
              · rw [if_neg hvb]
        · rw [if_neg hq]
    have hR2z : sumZ ((List.range (s.1 + 1)).map fun q =>
        if 2 ≤ q ∧ q + 2 ≤ s.1 then
          match frontFaceS X (s.1 - q) (some s), backFaceS X q (some s) with
          | some u, some v =>
            if u = a then signZ (ssimpDeg u) * evalZ (sBoundary X v) b else 0
          | _, _ => 0
        else 0) = 0 := by
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro q _
        by_cases hq : 2 ≤ q ∧ q + 2 ≤ s.1
        · rw [if_pos hq]
          cases hF : frontFaceS X (s.1 - q) (some s) with
          | none => rfl
          | some u =>
            cases hB : backFaceS X q (some s) with
            | none => rfl
            | some v =>
              dsimp only
              have hu := frontFaceS_deg X (s.1 - q) s u hF
              have hv := backFaceS_deg X q s v hB
              by_cases hua : u = a
              · rw [if_pos hua, evalZ_sBoundary_faceS]
                rw [sumZ_congr (g := fun _ => 0)]
                · rw [sumZ_map_zero, Int.mul_zero]
                · intro i _
                  rw [if_neg]
                  intro hf
                  have hdb := faceS_deg X i.val v b hf
                  rw [hua] at hu; omega
              · rw [if_neg hua]
        · rw [if_neg hq]
    rw [hLz, hR1z, hR2z]; rfl

private theorem sBoundary_deg_mem (X : ReducedSSet) (s : SSimp X) (p : Int × SSimp X)
    (hp : p ∈ sBoundary X s) : p.2.1 = s.1 - 1 := by
  unfold sBoundary at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨i, _, hi⟩
  cases hf : X.face i s.2 with
  | none => rw [hf] at hi; cases hi
  | some t =>
    rw [hf] at hi
    simp only [List.mem_singleton] at hi
    subst hi; rfl

private theorem awCoprod_deg_mem (X : ReducedSSet) (s : SSimp X)
    (p : Int × (SSimp X × SSimp X)) (hp : p ∈ awCoprod X s) :
    2 ≤ p.2.1.1 ∧ 2 ≤ p.2.2.1 ∧ p.2.1.1 + p.2.2.1 = s.1 := by
  unfold awCoprod at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨k, _, hk⟩
  by_cases hkp : 2 ≤ k ∧ k + 2 ≤ s.1
  · rw [dif_pos hkp] at hk
    dsimp only at hk
    split at hk
    · simp only [List.mem_singleton] at hk
      subst hk; dsimp only
      exact ⟨hkp.1, by omega, by omega⟩
    · cases hk
  · rw [dif_neg hkp] at hk; cases hk

private theorem cobarGenDiff_deg_mem (X : ReducedSSet) (s : SSimp X) (p : Int × CobarWord X)
    (hp : p ∈ cobarGenDiff X s) : cobarDeg X p.2 = ssimpDeg s - 2 := by
  have hge := ssimp_ge_two X s
  unfold cobarGenDiff at hp
  rw [List.mem_append, List.mem_map, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · have hd := sBoundary_deg_mem X s q hq
    simp only [cobarDeg, NEWord.deg, ssimpDeg, hd]
    have hs : Int.ofNat s.1 = Int.ofNat (s.1 - 1) + 1 := by
      change Int.ofNat s.1 = Int.ofNat (s.1 - 1 + 1)
      exact congrArg Int.ofNat (by omega)
    omega
  · have hd := awCoprod_deg_mem X s q hq
    simp only [cobarDeg, NEWord.deg, ssimpDeg]
    have hs : Int.ofNat s.1 = Int.ofNat q.2.1.1 + Int.ofNat q.2.2.1 :=
      congrArg Int.ofNat hd.2.2.symm
    omega

private theorem cobarDiff_deg_mem (X : ReducedSSet) (u : CobarWord X) (p : Int × CobarWord X)
    (hp : p ∈ cobarDiff X u) : cobarDeg X p.2 = cobarDeg X u - 1 := by
  induction u generalizing p with
  | single s =>
    have hd := cobarGenDiff_deg_mem X s p hp
    simp only [cobarDeg, NEWord.deg] at hd ⊢
    omega
  | cons s r ih =>
    simp only [cobarDiff, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hd := cobarGenDiff_deg_mem X s q hq
      simp only [cobarDeg, neWord_deg_append, NEWord.deg] at hd ⊢
      omega
    · have hd := ih q hq
      simp only [cobarDeg, NEWord.deg] at hd ⊢
      omega

private theorem cobarAInfOps_isOdd (X : ReducedSSet) :
    IsOddMap (NEWord.deg (barLetterDeg X)) (barLetterDeg X) (cobarAInfOps X) := by
  intro w p hp
  cases w with
  | single u =>
    have hd := cobarDiff_deg_mem X u p hp
    simp only [NEWord.deg, barLetterDeg, hd]
    have h1 : cobarDeg X u - 1 + 1 = (cobarDeg X u + 1) - 1 := by omega
    rw [h1, signZ_sub_one]
  | cons u r =>
    cases r with
    | single v =>
      simp only [cobarAInfOps, List.mem_singleton] at hp
      subst hp
      simp only [NEWord.deg, barLetterDeg, cobarDeg, neWord_deg_append]
      have h1 : u.deg (fun s => ssimpDeg s - 1) + v.deg (fun s => ssimpDeg s - 1) + 1 =
          (u.deg (fun s => ssimpDeg s - 1) + 1 + (v.deg (fun s => ssimpDeg s - 1) + 1)) - 1 := by
        omega
      rw [h1, signZ_sub_one]
    | cons _ _ => simp [cobarAInfOps] at hp

private theorem evalZ_cobarDiff_append (X : ReducedSSet) (u v y : CobarWord X) :
    evalZ (cobarDiff X (u.append v)) y =
    evalZ ((cobarDiff X u).map fun p => (p.1, p.2.append v)) y +
    signZ (cobarDeg X u) * evalZ ((cobarDiff X v).map fun p => (p.1, u.append p.2)) y := by
  induction u generalizing y with
  | single s =>
    simp only [NEWord.append, cobarDiff, evalZ_append, cobarDeg, NEWord.deg]
    congr 1
    have h1 : evalZ ((cobarDiff X v).map fun p =>
        (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)) y =
        signZ (ssimpDeg s - 1) *
          evalZ ((cobarDiff X v).map fun p => (p.1, NEWord.cons s p.2)) y := by
      induction (cobarDiff X v) with
      | nil => simp [evalZ]
      | cons p r ih =>
        rcases p with ⟨c, z⟩
        simp only [List.map_cons, evalZ, ih, Int.mul_add]
        split <;> simp
    exact h1
  | cons s r ih =>
    simp only [NEWord.append, cobarDiff, evalZ_append, List.map_append, List.map_map,
      cobarDeg, NEWord.deg, signZ_add]
    have hA : evalZ ((cobarGenDiff X s).map fun p => (p.1, p.2.append (r.append v))) y =
        evalZ ((cobarGenDiff X s).map
          ((fun p : Int × CobarWord X => (p.1, p.2.append v)) ∘
           fun p => (p.1, p.2.append r))) y := by
      congr 1
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, neWord_append_assoc]
    have hB : evalZ ((cobarDiff X (r.append v)).map fun p =>
        (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)) y =
        match y with
        | NEWord.single _ => 0
        | NEWord.cons a w =>
          if a = s then signZ (ssimpDeg s - 1) * evalZ (cobarDiff X (r.append v)) w else 0 := by
      cases y with
      | single a =>
        exact evalZ_map_disj (cobarDiff X (r.append v)) (fun p => signZ (ssimpDeg s - 1) * p.1)
          (NEWord.cons s) (NEWord.single a) (fun _ h => by cases h)
      | cons a w =>
        by_cases ha : a = s
        · subst ha
          simp only [↓reduceIte]
          exact evalZ_map_const_inj (cobarDiff X (r.append v)) (signZ (ssimpDeg a - 1))
            (NEWord.cons a) (fun _ _ he => (NEWord.cons.inj he).2) w
        · simp only [ha, ↓reduceIte]
          exact evalZ_map_disj (cobarDiff X (r.append v)) (fun p => signZ (ssimpDeg s - 1) * p.1)
            (NEWord.cons s) (NEWord.cons a w) (fun _ he => ha (NEWord.cons.inj he).1.symm)
    have hC : evalZ ((cobarDiff X r).map
        ((fun p : Int × CobarWord X => (p.1, p.2.append v)) ∘
         fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2))) y =
        match y with
        | NEWord.single _ => 0
        | NEWord.cons a w =>
          if a = s then signZ (ssimpDeg s - 1) *
            evalZ ((cobarDiff X r).map fun p => (p.1, p.2.append v)) w else 0 := by
      cases y with
      | single a =>
        exact evalZ_map_disj (cobarDiff X r) (fun p => signZ (ssimpDeg s - 1) * p.1)
          (fun z => NEWord.cons s (z.append v)) (NEWord.single a) (fun _ h => by cases h)
      | cons a w =>
        by_cases ha : a = s
        · subst ha
          simp only [↓reduceIte]
          induction (cobarDiff X r) with
          | nil => simp [evalZ]
          | cons p ps ihp =>
            rcases p with ⟨c, z⟩
            simp only [List.map_cons, Function.comp_apply, NEWord.append, evalZ, NEWord.cons.injEq,
              true_and, ihp, Int.mul_add]
            split <;> simp
        · simp only [ha, ↓reduceIte]
          exact evalZ_map_disj (cobarDiff X r) (fun p => signZ (ssimpDeg s - 1) * p.1)
            (fun z => NEWord.cons s (z.append v)) (NEWord.cons a w)
            (fun _ he => ha (NEWord.cons.inj he).1.symm)
    have hD : evalZ ((cobarDiff X v).map fun p => (p.1, NEWord.cons s (r.append p.2))) y =
        match y with
        | NEWord.single _ => 0
        | NEWord.cons a w =>
          if a = s then evalZ ((cobarDiff X v).map fun p => (p.1, r.append p.2)) w else 0 := by
      cases y with
      | single a =>
        exact evalZ_map_disj (cobarDiff X v) Prod.fst (fun z => NEWord.cons s (r.append z))
          (NEWord.single a) (fun _ h => by cases h)
      | cons a w =>
        by_cases ha : a = s
        · subst ha
          simp only [↓reduceIte]
          induction (cobarDiff X v) with
          | nil => rfl
          | cons p ps ihp =>
            rcases p with ⟨c, z⟩
            simp only [List.map_cons, evalZ, NEWord.cons.injEq, true_and, ihp]
        · simp only [ha, ↓reduceIte]
          exact evalZ_map_disj (cobarDiff X v) Prod.fst (fun z => NEWord.cons s (r.append z))
            (NEWord.cons a w) (fun _ he => ha (NEWord.cons.inj he).1.symm)
    rw [hA, hB, hC, hD]
    cases y with
    | single a => simp
    | cons a w =>
      by_cases ha : a = s
      · subst ha
        simp only [↓reduceIte, ih w, Int.mul_add, Int.mul_assoc, cobarDeg]
        omega
      · simp [ha]

private theorem cobarDiff_sq_gen (X : ReducedSSet) (s : SSimp X) (y : CobarWord X) :
    evalZ (linComp (cobarDiff X) (cobarGenDiff X) s) y = 0 := by
  rw [evalZ_linComp]
  unfold cobarGenDiff
  rw [List.map_append, sumZ_append, List.map_map, List.map_map]
  cases y with
  | single z =>
    -- Only [partial s] -> [partial^2 s] contributes to length-1 word `single z`
    have h1 : sumZ ((sBoundary X s).map
        ((fun p : Int × CobarWord X => p.1 * evalZ (cobarDiff X p.2) (NEWord.single z)) ∘
         fun p => (p.1, NEWord.single p.2))) =
        evalZ (linComp (sBoundary X) (sBoundary X) s) z := by
      rw [evalZ_linComp]
      apply sumZ_congr
      intro p _
      simp only [Function.comp_apply, cobarDiff, cobarGenDiff, evalZ_append]
      have ha : evalZ ((sBoundary X p.2).map fun q => (q.1, NEWord.single q.2))
          (NEWord.single z) = evalZ (sBoundary X p.2) z := by
        have h := evalZ_map_const_inj (sBoundary X p.2) 1 NEWord.single
          (fun _ _ he => NEWord.single.inj he) z
        simpa using h
      have hb : evalZ ((awCoprod X p.2).map fun q =>
          (- signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2)))
          (NEWord.single z) = 0 :=
        evalZ_map_disj (awCoprod X p.2) (fun q => - signZ (ssimpDeg q.2.1) * q.1)
          (fun q => NEWord.cons q.1 (NEWord.single q.2)) (NEWord.single z)
          (fun _ h => by cases h)
      rw [ha, hb, Int.add_zero]
    have h2 : sumZ ((awCoprod X s).map
        ((fun p : Int × CobarWord X => p.1 * evalZ (cobarDiff X p.2) (NEWord.single z)) ∘
         fun p => (- signZ (ssimpDeg p.2.1) * p.1,
           NEWord.cons p.2.1 (NEWord.single p.2.2)))) = 0 := by
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro p _
        simp only [Function.comp_apply, cobarDiff, evalZ_append]
        have ha : evalZ ((cobarGenDiff X p.2.1).map fun q =>
            (q.1, q.2.append (NEWord.single p.2.2))) (NEWord.single z) = 0 :=
          evalZ_map_disj (cobarGenDiff X p.2.1) Prod.fst (fun w => w.append (NEWord.single p.2.2))
            (NEWord.single z) (fun w he => by cases w <;> cases he)
        have hb : evalZ ((cobarGenDiff X p.2.2).map fun q =>
            (signZ (ssimpDeg p.2.1 - 1) * q.1, NEWord.cons p.2.1 q.2)) (NEWord.single z) = 0 :=
          evalZ_map_disj (cobarGenDiff X p.2.2)
            (fun q => signZ (ssimpDeg p.2.1 - 1) * q.1) (NEWord.cons p.2.1)
            (NEWord.single z) (fun _ h => by cases h)
        rw [ha, hb, Int.add_zero, Int.mul_zero]
    rw [h1, h2, sBoundary_sq X s z]; rfl
  | cons a r =>
    cases r with
    | single b =>
      -- Length-2 word `[a, b]`: Leibniz cancellation!
      have h1 : sumZ ((sBoundary X s).map
          ((fun p : Int × CobarWord X =>
            p.1 * evalZ (cobarDiff X p.2) (NEWord.cons a (NEWord.single b))) ∘
           fun p => (p.1, NEWord.single p.2))) =
          - signZ (ssimpDeg a) * evalZ (linComp (awCoprod X) (sBoundary X) s) (a, b) := by
        rw [evalZ_linComp, ← sumZ_map_mul_left]
        apply sumZ_congr
        intro p _
        simp only [Function.comp_apply, cobarDiff, cobarGenDiff, evalZ_append]
        have ha : evalZ ((sBoundary X p.2).map fun q => (q.1, NEWord.single q.2))
            (NEWord.cons a (NEWord.single b)) = 0 :=
          evalZ_map_disj (sBoundary X p.2) Prod.fst NEWord.single
            (NEWord.cons a (NEWord.single b)) (fun _ h => by cases h)
        have hb : evalZ ((awCoprod X p.2).map fun q =>
            (- signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2)))
            (NEWord.cons a (NEWord.single b)) =
            - signZ (ssimpDeg a) * evalZ (awCoprod X p.2) (a, b) := by
          induction (awCoprod X p.2) with
          | nil => simp [evalZ]
          | cons q qs ihq =>
            rcases q with ⟨c, x1, x2⟩
            simp only [List.map_cons, evalZ, NEWord.cons.injEq, NEWord.single.injEq,
              Prod.mk.injEq, ihq, Int.mul_add]
            by_cases hx : x1 = a ∧ x2 = b
            · rcases hx with ⟨rfl, rfl⟩; simp
            · simp [hx]
        rw [ha, Int.zero_add, hb, Int.mul_left_comm]
      have h2 : sumZ ((awCoprod X s).map
          ((fun p : Int × CobarWord X =>
            p.1 * evalZ (cobarDiff X p.2) (NEWord.cons a (NEWord.single b))) ∘
           fun p => (- signZ (ssimpDeg p.2.1) * p.1,
             NEWord.cons p.2.1 (NEWord.single p.2.2)))) =
          signZ (ssimpDeg a) * evalZ (linComp (tensorLeft (sBoundary X)) (awCoprod X) s) (a, b) +
          signZ (ssimpDeg a) *
            evalZ (linComp (tensorRight ssimpDeg (sBoundary X)) (awCoprod X) s) (a, b) := by
        rw [evalZ_linComp, evalZ_linComp, ← sumZ_map_mul_left, ← sumZ_map_mul_left, ← sumZ_map_add]
        apply sumZ_congr
        intro p _
        simp only [Function.comp_apply, cobarDiff, evalZ_append]
        have hA : evalZ ((cobarGenDiff X p.2.1).map fun q =>
            (q.1, q.2.append (NEWord.single p.2.2))) (NEWord.cons a (NEWord.single b)) =
            if p.2.2 = b then evalZ (sBoundary X p.2.1) a else 0 := by
          unfold cobarGenDiff
          rw [List.map_append, evalZ_append, List.map_map, List.map_map]
          have hA2 : evalZ ((awCoprod X p.2.1).map
              ((fun q : Int × CobarWord X => (q.1, q.2.append (NEWord.single p.2.2))) ∘
               fun q => (- signZ (ssimpDeg q.2.1) * q.1,
                 NEWord.cons q.2.1 (NEWord.single q.2.2))))
              (NEWord.cons a (NEWord.single b)) = 0 :=
            evalZ_map_disj (awCoprod X p.2.1) (fun q => - signZ (ssimpDeg q.2.1) * q.1)
              (fun q => NEWord.cons q.1 (NEWord.cons q.2 (NEWord.single p.2.2)))
              (NEWord.cons a (NEWord.single b)) (fun _ he => by cases he)
          rw [hA2, Int.add_zero]
          by_cases hb : p.2.2 = b
          · subst hb
            simp only [↓reduceIte]
            have h := evalZ_map_const_inj (sBoundary X p.2.1) 1
              (fun x => NEWord.cons x (NEWord.single p.2.2))
              (fun _ _ he => (NEWord.cons.inj he).1) a
            simpa [Function.comp_def, NEWord.append] using h
          · simp only [hb, ↓reduceIte]
            exact evalZ_map_disj (sBoundary X p.2.1) Prod.fst
              (fun x => NEWord.cons x (NEWord.single p.2.2))
              (NEWord.cons a (NEWord.single b))
              (fun _ he => hb (NEWord.single.inj (NEWord.cons.inj he).2))
        have hB : evalZ ((cobarGenDiff X p.2.2).map fun q =>
            (signZ (ssimpDeg p.2.1 - 1) * q.1, NEWord.cons p.2.1 q.2))
            (NEWord.cons a (NEWord.single b)) =
            if p.2.1 = a then signZ (ssimpDeg a - 1) * evalZ (sBoundary X p.2.2) b else 0 := by
          by_cases ha : p.2.1 = a
          · subst ha
            simp only [↓reduceIte]
            rw [evalZ_map_const_inj (cobarGenDiff X p.2.2) (signZ (ssimpDeg p.2.1 - 1))
              (NEWord.cons p.2.1) (fun _ _ he => (NEWord.cons.inj he).2) (NEWord.single b)]
            congr 1
            simp only [cobarGenDiff, evalZ_append]
            have hB1 : evalZ ((sBoundary X p.2.2).map fun q => (q.1, NEWord.single q.2))
                (NEWord.single b) = evalZ (sBoundary X p.2.2) b := by
              have h := evalZ_map_const_inj (sBoundary X p.2.2) 1 NEWord.single
                (fun _ _ he => NEWord.single.inj he) b
              simpa using h
            have hB2 : evalZ ((awCoprod X p.2.2).map fun q =>
                (- signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2)))
                (NEWord.single b) = 0 :=
              evalZ_map_disj (awCoprod X p.2.2) (fun q => - signZ (ssimpDeg q.2.1) * q.1)
                (fun q => NEWord.cons q.1 (NEWord.single q.2)) (NEWord.single b)
                (fun _ h => by cases h)
            rw [hB1, hB2, Int.add_zero]
          · simp only [ha, ↓reduceIte]
            exact evalZ_map_disj (cobarGenDiff X p.2.2)
              (fun q => signZ (ssimpDeg p.2.1 - 1) * q.1) (NEWord.cons p.2.1)
              (NEWord.cons a (NEWord.single b)) (fun _ he => ha (NEWord.cons.inj he).1)
        rw [hA, hB, evalZ_tensorLeft, evalZ_tensorRight, Int.mul_add]
        congr 1
        · by_cases hb : p.2.2 = b
          · subst hb
            simp only [↓reduceIte]
            by_cases hdeg : ssimpDeg p.2.1 = ssimpDeg a + 1
            · rw [hdeg, signZ_add_one, Int.neg_neg]
              rw [Int.mul_assoc, Int.mul_left_comm (signZ (ssimpDeg a)) p.1]
            · have h0 : evalZ (sBoundary X p.2.1) a = 0 := by
                rw [evalZ_sBoundary, sumZ_congr (g := fun _ => 0)]
                · exact sumZ_map_zero _
                · intro i _
                  cases X.face i p.2.1.2 with
                  | none => rfl
                  | some t =>
                    have hne : (⟨p.2.1.1 - 1, t⟩ : SSimp X) ≠ a := fun he => by
                      have hge1 := ssimp_ge_two X p.2.1
                      have h1 : p.2.1.1 - 1 = a.1 := congrArg Sigma.fst he
                      apply hdeg
                      simp only [ssimpDeg]
                      change Int.ofNat p.2.1.1 = Int.ofNat (a.1 + 1)
                      exact congrArg Int.ofNat (by omega)
                    simp [hne]
              rw [h0, Int.mul_zero, Int.mul_zero, Int.mul_zero]
          · simp [hb]
        · by_cases ha : p.2.1 = a
          · subst ha
            simp only [↓reduceIte, signZ_sub_one]
            have h1 : - signZ (ssimpDeg p.2.1) * p.1 *
                (- signZ (ssimpDeg p.2.1) * evalZ (sBoundary X p.2.2) b) =
                (signZ (ssimpDeg p.2.1) * signZ (ssimpDeg p.2.1)) *
                (p.1 * evalZ (sBoundary X p.2.2) b) := by
              simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
              rw [Int.mul_assoc, Int.mul_left_comm p.1, ← Int.mul_assoc, Int.mul_assoc]
            have h2 : signZ (ssimpDeg p.2.1) *
                (p.1 * (signZ (ssimpDeg p.2.1) * evalZ (sBoundary X p.2.2) b)) =
                (signZ (ssimpDeg p.2.1) * signZ (ssimpDeg p.2.1)) *
                (p.1 * evalZ (sBoundary X p.2.2) b) := by
              rw [Int.mul_left_comm p.1 (signZ (ssimpDeg p.2.1)), ← Int.mul_assoc]
            rw [h1, h2]
          · simp [ha]
      rw [h1, h2]
      have hleib := awCoprod_leibniz X s (a, b)
      simp only [linAdd, evalZ_append] at hleib
      rw [hleib, Int.neg_mul, Int.mul_add]
      omega
    | cons b r' =>
      cases r' with
      | single c =>
        -- Length-3 word `[a, b, c]`: coassociativity cancellation!
        have h1 : sumZ ((sBoundary X s).map
            ((fun p : Int × CobarWord X =>
              p.1 * evalZ (cobarDiff X p.2) (NEWord.cons a (NEWord.cons b (NEWord.single c)))) ∘
             fun p => (p.1, NEWord.single p.2))) = 0 := by
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro p _
            simp only [Function.comp_apply, cobarDiff, cobarGenDiff, evalZ_append]
            have ha : evalZ ((sBoundary X p.2).map fun q => (q.1, NEWord.single q.2))
                (NEWord.cons a (NEWord.cons b (NEWord.single c))) = 0 :=
              evalZ_map_disj (sBoundary X p.2) Prod.fst NEWord.single _
                (fun _ h => by cases h)
            have hb : evalZ ((awCoprod X p.2).map fun q =>
                (- signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2)))
                (NEWord.cons a (NEWord.cons b (NEWord.single c))) = 0 :=
              evalZ_map_disj (awCoprod X p.2) (fun q => - signZ (ssimpDeg q.2.1) * q.1)
                (fun q => NEWord.cons q.1 (NEWord.single q.2)) _ (fun _ he => by cases he)
            rw [ha, hb, Int.add_zero, Int.mul_zero]
        rw [h1, Int.zero_add]
        have h2 : sumZ ((awCoprod X s).map
            ((fun p : Int × CobarWord X =>
              p.1 * evalZ (cobarDiff X p.2) (NEWord.cons a (NEWord.cons b (NEWord.single c)))) ∘
             fun p => (- signZ (ssimpDeg p.2.1) * p.1,
               NEWord.cons p.2.1 (NEWord.single p.2.2)))) =
            signZ (ssimpDeg b) *
              evalZ (linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)) s)
                (a, (b, c)) -
            signZ (ssimpDeg b) *
              evalZ (linComp (tensorRightEven (awCoprod X)) (awCoprod X) s) (a, (b, c)) := by
          have hL : evalZ (linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)) s)
              (a, (b, c)) =
              evalZ (linComp (tensorLeft (awCoprod X)) (awCoprod X) s) ((a, b), c) := by
            exact evalZ_linComp_assocProd _ a b c
          rw [hL, evalZ_linComp, evalZ_linComp, ← sumZ_map_mul_left, ← sumZ_map_mul_left]
          have hsub : sumZ ((awCoprod X s).map fun p =>
                signZ (ssimpDeg b) * (p.1 * evalZ (tensorLeft (awCoprod X) p.2) ((a, b), c))) -
              sumZ ((awCoprod X s).map fun p =>
                signZ (ssimpDeg b) * (p.1 * evalZ (tensorRightEven (awCoprod X) p.2) (a, (b, c)))) =
              sumZ ((awCoprod X s).map fun p =>
                signZ (ssimpDeg b) * (p.1 * evalZ (tensorLeft (awCoprod X) p.2) ((a, b), c)) +
                - (signZ (ssimpDeg b) *
                  (p.1 * evalZ (tensorRightEven (awCoprod X) p.2) (a, (b, c))))) := by
            rw [sumZ_map_add, sumZ_map_neg]; omega
          rw [hsub]
          apply sumZ_congr
          intro p _
          simp only [Function.comp_apply, cobarDiff, evalZ_append]
          have hA : evalZ ((cobarGenDiff X p.2.1).map fun q =>
              (q.1, q.2.append (NEWord.single p.2.2)))
              (NEWord.cons a (NEWord.cons b (NEWord.single c))) =
              if p.2.2 = c then - signZ (ssimpDeg a) * evalZ (awCoprod X p.2.1) (a, b) else 0 := by
            unfold cobarGenDiff
            rw [List.map_append, evalZ_append, List.map_map, List.map_map]
            have hA1 : evalZ ((sBoundary X p.2.1).map
                ((fun q : Int × CobarWord X => (q.1, q.2.append (NEWord.single p.2.2))) ∘
                 fun q => (q.1, NEWord.single q.2)))
                (NEWord.cons a (NEWord.cons b (NEWord.single c))) = 0 :=
              evalZ_map_disj (sBoundary X p.2.1) Prod.fst
                (fun x => NEWord.cons x (NEWord.single p.2.2)) _ (fun _ he => by cases he)
            rw [hA1, Int.zero_add]
            by_cases hc : p.2.2 = c
            · subst hc
              simp only [↓reduceIte]
              induction (awCoprod X p.2.1) with
              | nil => simp [evalZ]
              | cons q qs ihq =>
                rcases q with ⟨k, x1, x2⟩
                rw [List.map_cons]
                dsimp only [Function.comp_apply, NEWord.append]
                simp only [evalZ, NEWord.cons.injEq, Prod.mk.injEq,
                  ihq, Int.mul_add]
                by_cases hx : x1 = a ∧ x2 = b
                · rcases hx with ⟨rfl, rfl⟩; simp
                · simp [hx]
            · simp only [hc, ↓reduceIte]
              exact evalZ_map_disj (awCoprod X p.2.1) (fun q => - signZ (ssimpDeg q.2.1) * q.1)
                (fun q => NEWord.cons q.1 (NEWord.cons q.2 (NEWord.single p.2.2))) _
                (fun _ he => hc (NEWord.single.inj (NEWord.cons.inj (NEWord.cons.inj he).2).2))
          have hB : evalZ ((cobarGenDiff X p.2.2).map fun q =>
              (signZ (ssimpDeg p.2.1 - 1) * q.1, NEWord.cons p.2.1 q.2))
              (NEWord.cons a (NEWord.cons b (NEWord.single c))) =
              if p.2.1 = a then
                signZ (ssimpDeg a - 1) * (- signZ (ssimpDeg b) * evalZ (awCoprod X p.2.2) (b, c))
              else 0 := by
            by_cases ha : p.2.1 = a
            · subst ha
              simp only [↓reduceIte]
              rw [evalZ_map_const_inj (cobarGenDiff X p.2.2)
                (signZ (ssimpDeg p.2.1 - 1)) (NEWord.cons p.2.1)
                (fun _ _ he => (NEWord.cons.inj he).2) (NEWord.cons b (NEWord.single c))]
              congr 1
              simp only [cobarGenDiff, evalZ_append]
              have hB1 : evalZ ((sBoundary X p.2.2).map fun q => (q.1, NEWord.single q.2))
                  (NEWord.cons b (NEWord.single c)) = 0 :=
                evalZ_map_disj (sBoundary X p.2.2) Prod.fst NEWord.single _
                  (fun _ h => by cases h)
              rw [hB1, Int.zero_add]
              induction (awCoprod X p.2.2) with
              | nil => simp [evalZ]
              | cons q qs ihq =>
                rcases q with ⟨k, x1, x2⟩
                simp only [List.map_cons, evalZ, NEWord.cons.injEq, NEWord.single.injEq,
                  Prod.mk.injEq, ihq, Int.mul_add]
                by_cases hx : x1 = b ∧ x2 = c
                · rcases hx with ⟨rfl, rfl⟩; simp
                · simp [hx]
            · simp only [ha, ↓reduceIte]
              exact evalZ_map_disj (cobarGenDiff X p.2.2)
                (fun q => signZ (ssimpDeg p.2.1 - 1) * q.1) (NEWord.cons p.2.1) _
                (fun _ he => ha (NEWord.cons.inj he).1)
          rw [hA, hB, evalZ_tensorLeft, evalZ_tensorRightEven, Int.mul_add]
          congr 1
          · by_cases hc : p.2.2 = c
            · subst hc
              simp only [↓reduceIte]
              by_cases hdeg : ssimpDeg p.2.1 = ssimpDeg a + ssimpDeg b
              · rw [hdeg, signZ_add]
                have hsq := signZ_mul_self (ssimpDeg a)
                simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
                have hre : signZ (ssimpDeg a) * signZ (ssimpDeg b) * p.1 *
                    (signZ (ssimpDeg a) * evalZ (awCoprod X p.2.1) (a, b)) =
                    (signZ (ssimpDeg a) * signZ (ssimpDeg a)) *
                    (signZ (ssimpDeg b) * (p.1 * evalZ (awCoprod X p.2.1) (a, b))) := by
                  rw [Int.mul_assoc (signZ (ssimpDeg a) * signZ (ssimpDeg b)),
                    Int.mul_left_comm p.1 (signZ (ssimpDeg a)),
                    ← Int.mul_assoc (signZ (ssimpDeg a) * signZ (ssimpDeg b)),
                    Int.mul_assoc (signZ (ssimpDeg a)) (signZ (ssimpDeg b)),
                    Int.mul_comm (signZ (ssimpDeg b)) (signZ (ssimpDeg a)),
                    ← Int.mul_assoc (signZ (ssimpDeg a)),
                    Int.mul_assoc (signZ (ssimpDeg a) * signZ (ssimpDeg a))]
                rw [hre, hsq, Int.one_mul]
              · have h0 : evalZ (awCoprod X p.2.1) (a, b) = 0 := by
                  rw [evalZ_awCoprod]
                  have hnot : ¬ (2 ≤ a.1 ∧ 2 ≤ b.1 ∧ a.1 + b.1 = p.2.1.1 ∧
                      frontFaceS X b.1 (some p.2.1) = some a ∧
                      backFaceS X a.1 (some p.2.1) = some b) := fun h => by
                    apply hdeg; simp only [ssimpDeg]
                    exact congrArg Int.ofNat h.2.2.1.symm
                  simp [hnot]
                rw [h0, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero]
            · simp [hc]
          · by_cases ha : p.2.1 = a
            · subst ha
              simp only [↓reduceIte, signZ_sub_one]
              have hsq := signZ_mul_self (ssimpDeg p.2.1)
              simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
              have hre : signZ (ssimpDeg p.2.1) * p.1 *
                  (signZ (ssimpDeg p.2.1) *
                    (signZ (ssimpDeg b) * evalZ (awCoprod X p.2.2) (b, c))) =
                  (signZ (ssimpDeg p.2.1) * signZ (ssimpDeg p.2.1)) *
                  (signZ (ssimpDeg b) * (p.1 * evalZ (awCoprod X p.2.2) (b, c))) := by
                rw [Int.mul_assoc (signZ (ssimpDeg p.2.1)) p.1,
                  Int.mul_left_comm p.1 (signZ (ssimpDeg p.2.1)),
                  ← Int.mul_assoc (signZ (ssimpDeg p.2.1)),
                  Int.mul_left_comm p.1 (signZ (ssimpDeg b))]
              rw [hre, hsq, Int.one_mul]
            · simp [ha]
        rw [h2, awCoprod_coassoc X s (a, (b, c))]
        omega
      | cons c r'' =>
        -- Length >= 4: both parts vanish since cobarGenDiff has length <= 2
        let y4 : CobarWord X := NEWord.cons a (NEWord.cons b (NEWord.cons c r''))
        have h1 : sumZ ((sBoundary X s).map
            ((fun p : Int × CobarWord X => p.1 * evalZ (cobarDiff X p.2) y4) ∘
             fun p => (p.1, NEWord.single p.2))) = 0 := by
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro p _
            simp only [Function.comp_apply, cobarDiff, cobarGenDiff, evalZ_append]
            have ha : evalZ ((sBoundary X p.2).map fun q => (q.1, NEWord.single q.2)) y4 = 0 :=
              evalZ_map_disj (sBoundary X p.2) Prod.fst NEWord.single y4
                (fun _ h => by dsimp only [y4] at h; cases h)
            have hb : evalZ ((awCoprod X p.2).map fun q =>
                (- signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2))) y4 = 0 :=
              evalZ_map_disj (awCoprod X p.2) (fun q => - signZ (ssimpDeg q.2.1) * q.1)
                (fun q => NEWord.cons q.1 (NEWord.single q.2)) y4
                (fun _ he => by dsimp only [y4] at he; cases he)
            rw [ha, hb, Int.add_zero, Int.mul_zero]
        have h2 : sumZ ((awCoprod X s).map
            ((fun p : Int × CobarWord X => p.1 * evalZ (cobarDiff X p.2) y4) ∘
             fun p => (- signZ (ssimpDeg p.2.1) * p.1,
               NEWord.cons p.2.1 (NEWord.single p.2.2)))) = 0 := by
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro p _
            simp only [Function.comp_apply, cobarDiff, evalZ_append]
            have ha : evalZ ((cobarGenDiff X p.2.1).map fun q =>
                (q.1, q.2.append (NEWord.single p.2.2))) y4 = 0 := by
              unfold cobarGenDiff
              rw [List.map_append, evalZ_append, List.map_map, List.map_map]
              have ha1 : evalZ ((sBoundary X p.2.1).map
                  ((fun q : Int × CobarWord X => (q.1, q.2.append (NEWord.single p.2.2))) ∘
                   fun q => (q.1, NEWord.single q.2))) y4 = 0 :=
                evalZ_map_disj (sBoundary X p.2.1) Prod.fst
                  (fun x => NEWord.cons x (NEWord.single p.2.2)) y4
                  (fun _ he => by dsimp only [y4] at he; cases he)
              have ha2 : evalZ ((awCoprod X p.2.1).map
                  ((fun q : Int × CobarWord X => (q.1, q.2.append (NEWord.single p.2.2))) ∘
                   fun q => (- signZ (ssimpDeg q.2.1) * q.1,
                     NEWord.cons q.2.1 (NEWord.single q.2.2)))) y4 = 0 :=
                evalZ_map_disj (awCoprod X p.2.1) (fun q => - signZ (ssimpDeg q.2.1) * q.1)
                  (fun q => NEWord.cons q.1 (NEWord.cons q.2 (NEWord.single p.2.2))) y4
                  (fun _ he => by dsimp only [y4] at he; cases he)
              rw [ha1, ha2]; rfl
            have hb : evalZ ((cobarGenDiff X p.2.2).map fun q =>
                (signZ (ssimpDeg p.2.1 - 1) * q.1, NEWord.cons p.2.1 q.2)) y4 = 0 := by
              unfold cobarGenDiff
              rw [List.map_append, evalZ_append, List.map_map, List.map_map]
              have hb1 : evalZ ((sBoundary X p.2.2).map
                  ((fun q : Int × CobarWord X =>
                    (signZ (ssimpDeg p.2.1 - 1) * q.1, NEWord.cons p.2.1 q.2)) ∘
                   fun q => (q.1, NEWord.single q.2))) y4 = 0 :=
                evalZ_map_disj (sBoundary X p.2.2)
                  (fun q => signZ (ssimpDeg p.2.1 - 1) * q.1)
                  (fun x => NEWord.cons p.2.1 (NEWord.single x)) y4
                  (fun _ he => by dsimp only [y4] at he; cases he)
              have hb2 : evalZ ((awCoprod X p.2.2).map
                  ((fun q : Int × CobarWord X =>
                    (signZ (ssimpDeg p.2.1 - 1) * q.1, NEWord.cons p.2.1 q.2)) ∘
                   fun q => (- signZ (ssimpDeg q.2.1) * q.1,
                     NEWord.cons q.2.1 (NEWord.single q.2.2)))) y4 = 0 :=
                evalZ_map_disj (awCoprod X p.2.2)
                  (fun q => signZ (ssimpDeg p.2.1 - 1) * (- signZ (ssimpDeg q.2.1) * q.1))
                  (fun q => NEWord.cons p.2.1 (NEWord.cons q.1 (NEWord.single q.2))) y4
                  (fun _ he => by dsimp only [y4] at he; cases he)
              rw [hb1, hb2]; rfl
            rw [ha, hb, Int.add_zero, Int.mul_zero]
        rw [h1, h2]; rfl

private theorem cobarDiff_sq (X : ReducedSSet) :
    LinEq (linComp (cobarDiff X) (cobarDiff X)) linZero := by
  intro u y
  simp only [linZero, evalZ]
  induction u generalizing y with
  | single s => exact cobarDiff_sq_gen X s y
  | cons s r ih =>
    rw [evalZ_linComp]
    simp only [cobarDiff, List.map_append, sumZ_append, List.map_map]
    have h1 : sumZ ((cobarGenDiff X s).map
        ((fun p : Int × CobarWord X => p.1 * evalZ (cobarDiff X p.2) y) ∘
         fun p => (p.1, p.2.append r))) =
        sumZ ((cobarGenDiff X s).map fun p =>
          p.1 * evalZ ((cobarDiff X p.2).map fun q => (q.1, q.2.append r)) y) +
        (- signZ (ssimpDeg s - 1)) * sumZ ((cobarGenDiff X s).map fun p =>
          p.1 * evalZ ((cobarDiff X r).map fun q => (q.1, p.2.append q.2)) y) := by
      rw [← sumZ_map_mul_left, ← sumZ_map_add]
      apply sumZ_congr
      intro p hp
      simp only [Function.comp_apply, evalZ_cobarDiff_append, Int.mul_add]
      congr 1
      have hdeg := cobarGenDiff_deg_mem X s p hp
      have hs : signZ (cobarDeg X p.2) = - signZ (ssimpDeg s - 1) := by
        rw [hdeg]
        have : ssimpDeg s - 2 = (ssimpDeg s - 1) - 1 := by omega
        rw [this, signZ_sub_one]
      rw [hs, Int.mul_left_comm]
    have h1A : sumZ ((cobarGenDiff X s).map fun p =>
        p.1 * evalZ ((cobarDiff X p.2).map fun q => (q.1, q.2.append r)) y) = 0 := by
      let keys := dedupList ((cobarGenDiff X s).flatMap fun p => (cobarDiff X p.2).map Prod.snd)
      have hnd : keys.Nodup := nodup_dedupList _
      have hsub : ∀ p ∈ cobarGenDiff X s, ∀ q ∈ cobarDiff X p.2, q.2 ∈ keys := fun p hp q hq =>
        (mem_dedupList _ _).mpr (List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem hq⟩)
      have hstep : ∀ p ∈ cobarGenDiff X s,
          evalZ ((cobarDiff X p.2).map fun q => (q.1, q.2.append r)) y =
          sumZ (keys.map fun z =>
            evalZ (cobarDiff X p.2) z * (if z.append r = y then 1 else 0)) := by
        intro p hp
        rw [sumZ_evalZ_mul keys hnd (cobarDiff X p.2) (hsub p hp)]
        induction (cobarDiff X p.2) with
        | nil => rfl
        | cons q qs ihq =>
          rcases q with ⟨c, z⟩
          simp only [List.map_cons, evalZ, sumZ, ihq]
          split <;> simp
      rw [sumZ_congr (fun p hp => by rw [hstep p hp, ← sumZ_map_mul_left])]
      rw [sumZ_swap]
      rw [sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro z _
        rw [sumZ_congr (fun p _ => by
          rw [← Int.mul_assoc]), sumZ_map_mul_right]
        have hsq := cobarDiff_sq_gen X s z
        rw [evalZ_linComp] at hsq
        rw [hsq, Int.zero_mul]
    have h2 : sumZ ((cobarDiff X r).map
        ((fun p : Int × CobarWord X => p.1 * evalZ (cobarDiff X p.2) y) ∘
         fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2))) =
        signZ (ssimpDeg s - 1) * sumZ ((cobarGenDiff X s).map fun p =>
          p.1 * evalZ ((cobarDiff X r).map fun q => (q.1, p.2.append q.2)) y) +
        evalZ ((linComp (cobarDiff X) (cobarDiff X) r).map
          fun p => (p.1, NEWord.cons s p.2)) y := by
      have hst : ∀ q : Int × CobarWord X,
          ((fun p : Int × CobarWord X => p.1 * evalZ (cobarDiff X p.2) y) ∘
           fun q => (signZ (ssimpDeg s - 1) * q.1, NEWord.cons s q.2)) q =
          signZ (ssimpDeg s - 1) * (q.1 * evalZ ((cobarGenDiff X s).map fun p =>
            (p.1, p.2.append q.2)) y) +
          q.1 * evalZ ((cobarDiff X q.2).map fun p => (p.1, NEWord.cons s p.2)) y := by
        intro q
        simp only [Function.comp_apply, cobarDiff, evalZ_append, Int.mul_add]
        congr 1
        · rw [Int.mul_assoc]
        · have hpull : evalZ ((cobarDiff X q.2).map fun p =>
              (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)) y =
              signZ (ssimpDeg s - 1) *
                evalZ ((cobarDiff X q.2).map fun p => (p.1, NEWord.cons s p.2)) y := by
            induction (cobarDiff X q.2) with
            | nil => simp [evalZ]
            | cons p ps ihp =>
              rcases p with ⟨c, z⟩
              simp only [List.map_cons, evalZ, ihp, Int.mul_add]
              split <;> simp
          rw [hpull]
          have hsq := signZ_mul_self (ssimpDeg s - 1)
          have hre : signZ (ssimpDeg s - 1) * q.1 *
              (signZ (ssimpDeg s - 1) *
                evalZ ((cobarDiff X q.2).map fun p => (p.1, NEWord.cons s p.2)) y) =
              (signZ (ssimpDeg s - 1) * signZ (ssimpDeg s - 1)) *
              (q.1 * evalZ ((cobarDiff X q.2).map fun p => (p.1, NEWord.cons s p.2)) y) := by
            rw [Int.mul_assoc, Int.mul_left_comm q.1, ← Int.mul_assoc, Int.mul_assoc]
          rw [hre, hsq, Int.one_mul]
      rw [sumZ_congr (fun q _ => hst q), sumZ_map_add, sumZ_map_mul_left]
      congr 1
      · congr 1
        have hsw : ∀ q : Int × CobarWord X,
            q.1 * evalZ ((cobarGenDiff X s).map fun p => (p.1, p.2.append q.2)) y =
            sumZ ((cobarGenDiff X s).map fun p =>
              q.1 * (if p.2.append q.2 = y then p.1 else 0)) := by
          intro q
          have hev : evalZ ((cobarGenDiff X s).map fun p => (p.1, p.2.append q.2)) y =
              sumZ ((cobarGenDiff X s).map fun p => if p.2.append q.2 = y then p.1 else 0) := by
            induction (cobarGenDiff X s) with
            | nil => rfl
            | cons p ps ihp =>
              rcases p with ⟨c, z⟩
              simp only [List.map_cons, evalZ, sumZ, ihp]
          rw [hev, ← sumZ_map_mul_left]
        have hsw2 : ∀ p : Int × CobarWord X,
            p.1 * evalZ ((cobarDiff X r).map fun q => (q.1, p.2.append q.2)) y =
            sumZ ((cobarDiff X r).map fun q =>
              q.1 * (if p.2.append q.2 = y then p.1 else 0)) := by
          intro p
          have hev : evalZ ((cobarDiff X r).map fun q => (q.1, p.2.append q.2)) y =
              sumZ ((cobarDiff X r).map fun q => if p.2.append q.2 = y then q.1 else 0) := by
            induction (cobarDiff X r) with
            | nil => rfl
            | cons q qs ihq =>
              rcases q with ⟨c, z⟩
              simp only [List.map_cons, evalZ, sumZ, ihq]
          rw [hev, ← sumZ_map_mul_left]
          apply sumZ_congr
          intro q _
          split <;> simp [Int.mul_comm]
        rw [sumZ_congr (fun q _ => hsw q), sumZ_congr (fun p _ => hsw2 p), sumZ_swap]
      · unfold linComp
        rw [List.map_flatMap, evalZ_flatMap]
        apply sumZ_congr
        intro q _
        unfold scaleZ
        rw [List.map_map]
        induction (cobarDiff X q.2) with
        | nil => simp [evalZ]
        | cons p ps ihp =>
          rcases p with ⟨c, z⟩
          simp only [List.map_cons, Function.comp_apply, evalZ, ihp, Int.mul_add]
          split <;> simp
    have h2B : evalZ ((linComp (cobarDiff X) (cobarDiff X) r).map fun p =>
        (p.1, NEWord.cons s p.2)) y = 0 := by
      cases y with
      | single a =>
        exact evalZ_map_disj _ Prod.fst (NEWord.cons s) (NEWord.single a)
          (fun _ h => by cases h)
      | cons a w =>
        by_cases ha : a = s
        · subst ha
          have h := evalZ_map_const_inj (linComp (cobarDiff X) (cobarDiff X) r) 1
            (NEWord.cons a) (fun _ _ he => (NEWord.cons.inj he).2) w
          simpa [ih w] using h
        · exact evalZ_map_disj _ Prod.fst (NEWord.cons s) (NEWord.cons a w)
            (fun _ he => ha (NEWord.cons.inj he).1.symm)
    rw [h1, h1A, Int.zero_add, h2, h2B, Int.add_zero, Int.neg_mul]
    omega

private def neWordLen {α : Type} : NEWord α → Nat
  | .single _ => 1
  | .cons _ r => 1 + neWordLen r

private theorem deconcat_len {α : Type} (w : NEWord α) (p : Int × (NEWord α × NEWord α))
    (h : p ∈ deconcat w) : neWordLen p.2.1 + neWordLen p.2.2 = neWordLen w := by
  induction w generalizing p with
  | single a => cases h
  | cons a r ih =>
    simp only [deconcat, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨⟨c, u', v'⟩, hmem, rfl⟩
    · rfl
    · have := ih (c, u', v') hmem
      simp only [neWordLen] at this ⊢; omega

private theorem cobarAInfOps_len_le (X : ReducedSSet) (w : NEWord (CobarWord X))
    (p : Int × CobarWord X) (hp : p ∈ cobarAInfOps X w) : neWordLen w ≤ 2 := by
  cases w with
  | single u => simp only [neWordLen]; omega
  | cons u r =>
    cases r with
    | single v => simp only [neWordLen]; omega
    | cons v r' => cases hp

private theorem applyPrefix_cobarAInfOps_len (X : ReducedSSet) (w : NEWord (CobarWord X))
    (p : Int × NEWord (CobarWord X)) (hp : p ∈ applyPrefix (cobarAInfOps X) w) :
    neWordLen w - 1 ≤ neWordLen p.2 := by
  cases w with
  | single x => simp only [neWordLen]; omega
  | cons x r =>
    simp only [applyPrefix, List.mem_append, List.mem_map, List.mem_flatMap] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨⟨c, u, v⟩, huv, hq⟩
    · have hle := cobarAInfOps_len_le X (NEWord.cons x r) q hq
      simp only [neWordLen] at hle ⊢; omega
    · rcases hq with ⟨q, hq, rfl⟩
      have hle := cobarAInfOps_len_le X u q hq
      have hsum := deconcat_len (NEWord.cons x r) (c, u, v) huv
      simp only [neWordLen] at hsum ⊢; omega

private theorem liftCoderiv_cobarAInfOps_len (X : ReducedSSet) (w : NEWord (CobarWord X))
    (p : Int × NEWord (CobarWord X))
    (hp : p ∈ liftCoderiv (barLetterDeg X) (cobarAInfOps X) w) :
    neWordLen w - 1 ≤ neWordLen p.2 := by
  induction w generalizing p with
  | single u => simp only [neWordLen]; omega
  | cons u r ih =>
    simp only [liftCoderiv, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact applyPrefix_cobarAInfOps_len X (NEWord.cons u r) p hp
    · have hih := ih q hq
      have hpos : 1 ≤ neWordLen r := by cases r <;> simp only [neWordLen] <;> omega
      simp only [neWordLen]; omega

private theorem cobarAInfOps_isStasheff (X : ReducedSSet) :
    IsAInfStasheff (barLetterDeg X) (cobarAInfOps X) := by
  intro w y
  simp only [linZero, evalZ]
  rw [evalZ_linComp]
  cases w with
  | single u =>
    simp only [liftCoderiv, cobarAInfOps, List.map_map]
    have h := cobarDiff_sq X u y
    rw [evalZ_linComp] at h
    simpa [Function.comp_def, cobarAInfOps, linZero, evalZ] using h
  | cons u r =>
    cases r with
    | single v =>
      -- Length 2: b_1(b_2(u, v)) + b_2(b_1(u), v) + (-1)^{|u|_B} b_2(u, b_1(v)) = 0
      simp only [liftCoderiv, applyPrefix, deconcat, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_append, sumZ_append, List.map_map]
      have hT0 : sumZ ((cobarAInfOps X (NEWord.cons u (NEWord.single v))).map
          ((fun p : Int × NEWord (CobarWord X) => p.1 * evalZ (cobarAInfOps X p.2) y) ∘
           fun p => (p.1, NEWord.single p.2))) =
          signZ (barLetterDeg X u) * evalZ (cobarDiff X (u.append v)) y := by
        simp only [cobarAInfOps, List.map_cons, List.map_nil, Function.comp_apply,
          sumZ, Int.add_zero]
      have hT1 : sumZ ((cobarAInfOps X (NEWord.single u)).map
          ((fun p : Int × NEWord (CobarWord X) => p.1 * evalZ (cobarAInfOps X p.2) y) ∘
           fun q => (1 * q.1, NEWord.cons q.2 (NEWord.single v)))) =
          - signZ (barLetterDeg X u) *
            evalZ ((cobarDiff X u).map fun p => (p.1, p.2.append v)) y := by
        change sumZ ((cobarDiff X u).map _) = _
        have hstep : ∀ q ∈ cobarDiff X u,
            ((fun p : Int × NEWord (CobarWord X) => p.1 * evalZ (cobarAInfOps X p.2) y) ∘
             fun q => (1 * q.1, NEWord.cons q.2 (NEWord.single v))) q =
            (- signZ (barLetterDeg X u)) * (if q.2.append v = y then q.1 else 0) := by
          intro q hq
          simp only [Function.comp_apply, Int.one_mul, cobarAInfOps, evalZ, Int.add_zero]
          have hd := cobarDiff_deg_mem X u q hq
          have hs : signZ (barLetterDeg X q.2) = - signZ (barLetterDeg X u) := by
            simp only [barLetterDeg, hd]
            have h1 : cobarDeg X u - 1 + 1 = (cobarDeg X u + 1) - 1 := by omega
            rw [h1, signZ_sub_one]
          rw [hs]
          split <;> simp [Int.mul_comm]
        rw [sumZ_congr hstep, sumZ_map_mul_left]
        congr 1
        induction (cobarDiff X u) with
        | nil => rfl
        | cons q qs ihq =>
          rcases q with ⟨c, z⟩
          simp only [List.map_cons, sumZ, evalZ, ihq]
      have hT2 : sumZ ((cobarAInfOps X (NEWord.single v)).map
          ((fun p : Int × NEWord (CobarWord X) => p.1 * evalZ (cobarAInfOps X p.2) y) ∘
           ((fun p : Int × NEWord (CobarWord X) =>
              (signZ (barLetterDeg X u) * p.1, NEWord.cons u p.2)) ∘
            fun p => (p.1, NEWord.single p.2)))) =
          evalZ ((cobarDiff X v).map fun p => (p.1, u.append p.2)) y := by
        change sumZ ((cobarDiff X v).map _) = _
        have hsq := signZ_mul_self (barLetterDeg X u)
        have hstep : ∀ q : Int × CobarWord X,
            ((fun p : Int × NEWord (CobarWord X) => p.1 * evalZ (cobarAInfOps X p.2) y) ∘
             ((fun p : Int × NEWord (CobarWord X) =>
                (signZ (barLetterDeg X u) * p.1, NEWord.cons u p.2)) ∘
              fun p => (p.1, NEWord.single p.2))) q =
            if u.append q.2 = y then q.1 else 0 := by
          intro q
          simp only [Function.comp_apply, cobarAInfOps, evalZ, Int.add_zero]
          split
          · rw [Int.mul_comm (signZ (barLetterDeg X u)) q.1, Int.mul_assoc, hsq, Int.mul_one]
          · simp
        rw [sumZ_congr (fun q _ => hstep q)]
        induction (cobarDiff X v) with
        | nil => rfl
        | cons q qs ihq =>
          rcases q with ⟨c, z⟩
          simp only [List.map_cons, sumZ, evalZ, ihq]
      rw [hT0, hT1, hT2, evalZ_cobarDiff_append, Int.mul_add]
      have hsign : signZ (barLetterDeg X u) * signZ (cobarDeg X u) = -1 := by
        simp only [barLetterDeg, signZ_add_one, Int.neg_mul, signZ_mul_self]
      rw [← Int.mul_assoc, hsign]
      simp only [Int.neg_mul, Int.one_mul]
      omega
    | cons v r' =>
      cases r' with
      | single z =>
        -- Length 3: b_2(b_2(u, v), z) + (-1)^{|u|_B} b_2(u, b_2(v, z)) = 0
        simp only [liftCoderiv, applyPrefix, deconcat, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
          sumZ_append, List.map_map]
        have hzero0 : sumZ ((cobarAInfOps X (NEWord.cons u (NEWord.cons v (NEWord.single z)))).map
            ((fun p : Int × NEWord (CobarWord X) => p.1 * evalZ (cobarAInfOps X p.2) y) ∘
             fun p => (p.1, NEWord.single p.2))) = 0 := rfl
        have hzero1 : sumZ ((cobarAInfOps X (NEWord.single u)).map
            ((fun p : Int × NEWord (CobarWord X) => p.1 * evalZ (cobarAInfOps X p.2) y) ∘
             fun q => (1 * q.1, NEWord.cons q.2 (NEWord.cons v (NEWord.single z))))) = 0 := by
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro q _; simp [cobarAInfOps, evalZ]
        have hzero2 : sumZ ((cobarAInfOps X (NEWord.single v)).map
            ((fun p : Int × NEWord (CobarWord X) => p.1 * evalZ (cobarAInfOps X p.2) y) ∘
             ((fun p : Int × NEWord (CobarWord X) =>
                (signZ (barLetterDeg X u) * p.1, NEWord.cons u p.2)) ∘
              fun q => (1 * q.1, NEWord.cons q.2 (NEWord.single z))))) = 0 := by
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro q _; simp [cobarAInfOps, evalZ]
        have hzero3 : sumZ ((cobarAInfOps X (NEWord.single z)).map
            ((fun p : Int × NEWord (CobarWord X) => p.1 * evalZ (cobarAInfOps X p.2) y) ∘
             ((fun p : Int × NEWord (CobarWord X) =>
                (signZ (barLetterDeg X u) * p.1, NEWord.cons u p.2)) ∘
              ((fun p : Int × NEWord (CobarWord X) =>
                 (signZ (barLetterDeg X v) * p.1, NEWord.cons v p.2)) ∘
               fun p => (p.1, NEWord.single p.2))))) = 0 := by
          rw [sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro q _; simp [cobarAInfOps, evalZ]
        rw [hzero0, hzero1, hzero2, hzero3, Int.zero_add, Int.zero_add, Int.add_zero, Int.add_zero]
        simp only [cobarAInfOps, List.map_cons, List.map_nil, Function.comp_apply, sumZ,
          evalZ, Int.add_zero, Int.one_mul, neWord_append_assoc]
        have hdeg : barLetterDeg X (u.append v) =
            barLetterDeg X u + barLetterDeg X v - 1 := by
          simp only [barLetterDeg, cobarDeg, neWord_deg_append]; omega
        rw [hdeg, signZ_sub_one, signZ_add]
        have hsq := signZ_mul_self (barLetterDeg X u)
        split
        · have h1 : signZ (barLetterDeg X u) *
              -(signZ (barLetterDeg X u) * signZ (barLetterDeg X v)) =
              - signZ (barLetterDeg X v) := by
            rw [Int.mul_neg, ← Int.mul_assoc, hsq, Int.one_mul]
          have h2 : signZ (barLetterDeg X u) * signZ (barLetterDeg X v) *
              signZ (barLetterDeg X u) = signZ (barLetterDeg X v) := by
            rw [Int.mul_comm (signZ (barLetterDeg X u)) (signZ (barLetterDeg X v)),
              Int.mul_assoc, hsq, Int.mul_one]
          rw [h1, h2]; omega
        · simp
      | cons z r'' =>
        -- Length >= 4: every term in liftCoderiv has length >= 3, so cobarAInfOps vanishes
        rw [sumZ_congr (g := fun _ => 0)]
        · exact sumZ_map_zero _
        · intro p hp
          have hlen := liftCoderiv_cobarAInfOps_len X
            (NEWord.cons u (NEWord.cons v (NEWord.cons z r''))) p hp
          have hpos : 1 ≤ neWordLen r'' := by cases r'' <;> simp only [neWordLen] <;> omega
          simp only [neWordLen] at hlen
          have hzero : cobarAInfOps X p.2 = [] := by
            rcases hp2 : p.2 with a | ⟨a, s1⟩
            · rw [hp2] at hlen; simp only [neWordLen] at hlen; omega
            · rcases hs1 : s1 with b | ⟨b, s2⟩
              · rw [hp2, hs1] at hlen; simp only [neWordLen] at hlen; omega
              · rfl
          rw [hzero]; simp [evalZ]


/-! ## Section 5: Bar-Cobar Unit, Retraction, Coalgebra Morphism, Chain Map, and HPL Homotopy -/

private theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem barCobarUnitAux_eq (X : ReducedSSet) :
    ∀ (k : Nat) (s : SSimp X), s.1 ≤ k →
      barCobarUnitAux X k s = barCobarUnitAux X s.1 s
  | 0, s, hk => by have := ssimp_ge_two X s; omega
  | k + 1, s, hk => by
    have hge := ssimp_ge_two X s
    obtain ⟨m, hm⟩ : ∃ m, s.1 = m + 1 := ⟨s.1 - 1, by omega⟩
    rw [hm]
    simp only [barCobarUnitAux]
    congr 1
    apply flatMap_congr
    intro p hp
    have hd := awCoprod_deg_mem X s p hp
    have h1 : barCobarUnitAux X k p.2.2 = barCobarUnitAux X p.2.2.1 p.2.2 :=
      barCobarUnitAux_eq X k p.2.2 (by omega)
    have h2 : barCobarUnitAux X m p.2.2 = barCobarUnitAux X p.2.2.1 p.2.2 :=
      barCobarUnitAux_eq X m p.2.2 (by omega)
    rw [h1, h2]

private theorem barCobarUnit_unfold (X : ReducedSSet) (s : SSimp X) :
    barCobarUnit X s =
      (1, NEWord.single (NEWord.single s)) ::
      (awCoprod X s).flatMap (fun p =>
        (barCobarUnit X p.2.2).map (fun q =>
          (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2))) := by
  have h1 : barCobarUnit X s = barCobarUnitAux X (s.1 + 1) s :=
    (barCobarUnitAux_eq X (s.1 + 1) s (by omega)).symm
  rw [h1]
  simp only [barCobarUnitAux]
  congr 1
  apply flatMap_congr
  intro p hp
  have hd := awCoprod_deg_mem X s p hp
  rw [barCobarUnitAux_eq X s.1 p.2.2 (by omega)]
  rfl

private theorem barCobarUnit_deg_mem (X : ReducedSSet) :
    ∀ (k : Nat) (s : SSimp X) (q : Int × NEWord (CobarWord X)),
      q ∈ barCobarUnitAux X k s → NEWord.deg (barLetterDeg X) q.2 = ssimpDeg s
  | 0, s, q, hq => by
    simp only [barCobarUnitAux, List.mem_singleton] at hq
    subst hq
    simp only [NEWord.deg, barLetterDeg, cobarDeg]; omega
  | k + 1, s, q, hq => by
    simp only [barCobarUnitAux, List.mem_cons, List.mem_flatMap, List.mem_map] at hq
    rcases hq with rfl | ⟨p, hp, r, hr, rfl⟩
    · simp only [NEWord.deg, barLetterDeg, cobarDeg]; omega
    · have hih := barCobarUnit_deg_mem X k p.2.2 r hr
      have hd := awCoprod_deg_mem X s p hp
      simp only [NEWord.deg, barLetterDeg, cobarDeg, hih, ssimpDeg]
      have hsum : Int.ofNat s.1 = Int.ofNat p.2.1.1 + Int.ofNat p.2.2.1 :=
        congrArg Int.ofNat hd.2.2.symm
      omega

private theorem barCobarUnit_deg (X : ReducedSSet) (s : SSimp X)
    (q : Int × NEWord (CobarWord X)) (hq : q ∈ barCobarUnit X s) :
    NEWord.deg (barLetterDeg X) q.2 = ssimpDeg s :=
  barCobarUnit_deg_mem X s.1 s q hq

private theorem barCobarUnit_first_single (X : ReducedSSet) (s : SSimp X)
    (q : Int × NEWord (CobarWord X)) (hq : q ∈ barCobarUnit X s) :
    (∃ a, q.2 = NEWord.single (NEWord.single a)) ∨
    (∃ a r, q.2 = NEWord.cons (NEWord.single a) r) := by
  rw [barCobarUnit_unfold] at hq
  simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at hq
  rcases hq with rfl | ⟨p, _, r, _, rfl⟩
  · exact Or.inl ⟨s, rfl⟩
  · exact Or.inr ⟨p.2.1, r.2, rfl⟩

private theorem evalZ_barCobarUnit_single (X : ReducedSSet) (s : SSimp X) (w : CobarWord X) :
    evalZ (barCobarUnit X s) (NEWord.single w) = if NEWord.single s = w then 1 else 0 := by
  rw [barCobarUnit_unfold, evalZ]
  have hz : evalZ ((awCoprod X s).flatMap fun p =>
      (barCobarUnit X p.2.2).map fun q =>
        (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)) (NEWord.single w) = 0 := by
    rw [evalZ_flatMap, sumZ_congr (g := fun _ => 0)]
    · exact sumZ_map_zero _
    · intro p _
      exact evalZ_map_disj (barCobarUnit X p.2.2) (fun q => p.1 * q.1)
        (NEWord.cons (NEWord.single p.2.1)) (NEWord.single w) (fun _ h => by cases h)
  rw [hz, Int.add_zero]
  by_cases hw : NEWord.single s = w
  · subst hw; simp
  · have hne : NEWord.single (NEWord.single s) ≠ NEWord.single w :=
      fun h => hw (NEWord.single.inj h)
    simp [hw, hne]

private theorem evalZ_barCobarUnit_cons (X : ReducedSSet) (s : SSimp X)
    (w : CobarWord X) (r : NEWord (CobarWord X)) :
    evalZ (barCobarUnit X s) (NEWord.cons w r) =
    sumZ ((awCoprod X s).map fun p =>
      if NEWord.single p.2.1 = w then p.1 * evalZ (barCobarUnit X p.2.2) r else 0) := by
  rw [barCobarUnit_unfold, evalZ]
  have hne : NEWord.single (NEWord.single s) ≠ NEWord.cons w r := fun h => by cases h
  rw [if_neg hne, Int.zero_add, evalZ_flatMap]
  apply sumZ_congr
  intro p _
  by_cases hw : NEWord.single p.2.1 = w
  · subst hw
    rw [if_pos rfl]
    exact evalZ_map_const_inj (barCobarUnit X p.2.2) p.1
      (NEWord.cons (NEWord.single p.2.1)) (fun _ _ h => (NEWord.cons.inj h).2) r
  · rw [if_neg hw]
    exact evalZ_map_disj (barCobarUnit X p.2.2) (fun q => p.1 * q.1)
      (NEWord.cons (NEWord.single p.2.1)) (NEWord.cons w r)
      (fun _ h => hw (NEWord.cons.inj h).1)

private theorem barCobarRetract_comp_unit (X : ReducedSSet) :
    LinEq (linComp (barCobarRetract X) (barCobarUnit X)) linId := by
  intro s y
  rw [evalZ_linComp, barCobarUnit_unfold, List.map_cons, sumZ]
  have hz : sumZ (((awCoprod X s).flatMap fun p =>
      (barCobarUnit X p.2.2).map fun q =>
        (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)).map
      fun p => p.1 * evalZ (barCobarRetract X p.2) y) = 0 := by
    rw [sumZ_flatMap, sumZ_congr (g := fun _ => 0)]
    · exact sumZ_map_zero _
    · intro p _
      rw [List.map_map, sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro q _; simp [barCobarRetract, evalZ]
  rw [hz, Int.add_zero]
  simp only [barCobarRetract, linId, evalZ, Int.add_zero, Int.one_mul]

private theorem barCobarUnit_coalgebra (X : ReducedSSet) :
    LinEq (linComp deconcat (barCobarUnit X))
          (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X)) (awCoprod X)) := by
  intro s uv
  rcases uv with ⟨u, v⟩
  induction u generalizing s with
  | single w1 =>
    rw [evalZ_linComp, evalZ_linComp]
    have hL : sumZ ((barCobarUnit X s).map fun p =>
        p.1 * evalZ (deconcat p.2) (NEWord.single w1, v)) =
        evalZ (barCobarUnit X s) (NEWord.cons w1 v) := by
      rw [barCobarUnit_unfold, List.map_cons, sumZ, deconcat, evalZ, Int.mul_zero, Int.zero_add]
      rw [evalZ, if_neg (fun h => by cases h), Int.zero_add, evalZ_flatMap, sumZ_flatMap]
      apply sumZ_congr; intro p _
      rw [List.map_map]
      have hstep : ∀ q : Int × NEWord (CobarWord X),
          evalZ (deconcat (NEWord.cons (NEWord.single p.2.1) q.2)) (NEWord.single w1, v) =
          if NEWord.single p.2.1 = w1 ∧ q.2 = v then 1 else 0 := by
        intro q
        simp only [deconcat, evalZ, Prod.mk.injEq, NEWord.single.injEq]
        have hz : evalZ ((deconcat q.2).map fun r =>
            (r.1, (NEWord.cons (NEWord.single p.2.1) r.2.1, r.2.2))) (NEWord.single w1, v) = 0 :=
          evalZ_map_disj (deconcat q.2) Prod.fst
            (fun r => (NEWord.cons (NEWord.single p.2.1) r.1, r.2)) (NEWord.single w1, v)
            (fun _ h => by cases (Prod.mk.inj h).1)
        rw [hz, Int.add_zero]
      have hcongr : sumZ ((barCobarUnit X p.2.2).map
          ((fun r : Int × NEWord (CobarWord X) =>
              r.1 * evalZ (deconcat r.2) (NEWord.single w1, v)) ∘
           fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2))) =
          evalZ ((barCobarUnit X p.2.2).map fun q =>
            (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)) (NEWord.cons w1 v) := by
        induction (barCobarUnit X p.2.2) with
        | nil => rfl
        | cons q qs ihq =>
          simp only [List.map_cons, Function.comp_apply, sumZ, evalZ, hstep, ihq,
            NEWord.cons.injEq]
          split <;> simp
      exact hcongr
    rw [hL, evalZ_barCobarUnit_cons]
    apply sumZ_congr; intro p _
    rw [evalZ_tensorBoth, evalZ_barCobarUnit_single]
    split <;> simp
  | cons w1 u' ih =>
    rw [evalZ_linComp, evalZ_linComp]
    have hL : sumZ ((barCobarUnit X s).map fun p =>
        p.1 * evalZ (deconcat p.2) (NEWord.cons w1 u', v)) =
        sumZ ((awCoprod X s).map fun p =>
          if NEWord.single p.2.1 = w1 then
            p.1 * evalZ (linComp deconcat (barCobarUnit X) p.2.2) (u', v)
          else 0) := by
      rw [barCobarUnit_unfold, List.map_cons, sumZ, deconcat, evalZ, Int.mul_zero, Int.zero_add]
      rw [sumZ_flatMap]
      apply sumZ_congr; intro p _
      rw [List.map_map, evalZ_linComp]
      by_cases hw : NEWord.single p.2.1 = w1
      · subst hw
        rw [if_pos rfl, ← sumZ_map_mul_left]
        apply sumZ_congr; intro q _
        simp only [Function.comp_apply, deconcat, evalZ]
        have hne : (NEWord.single (NEWord.single p.2.1), q.2) ≠
            (NEWord.cons (NEWord.single p.2.1) u', v) := fun h => by cases (Prod.mk.inj h).1
        rw [if_neg hne, Int.zero_add]
        have hinj := evalZ_map_const_inj (deconcat q.2) 1
          (fun r : NEWord (CobarWord X) × NEWord (CobarWord X) =>
            (NEWord.cons (NEWord.single p.2.1) r.1, r.2))
          (fun _ _ h => Prod.ext (NEWord.cons.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2)
          (u', v)
        have hinj' : evalZ ((deconcat q.2).map fun r =>
            (r.1, (NEWord.cons (NEWord.single p.2.1) r.2.1, r.2.2)))
            (NEWord.cons (NEWord.single p.2.1) u', v) = evalZ (deconcat q.2) (u', v) := by
          simpa using hinj
        rw [hinj', Int.mul_assoc]
      · rw [if_neg hw, sumZ_congr (g := fun _ => 0)]
        · exact sumZ_map_zero _
        · intro q _
          simp only [Function.comp_apply, deconcat, evalZ]
          have hne : (NEWord.single (NEWord.single p.2.1), q.2) ≠
              (NEWord.cons w1 u', v) := fun h => by cases (Prod.mk.inj h).1
          rw [if_neg hne, Int.zero_add]
          have hz := evalZ_map_disj (deconcat q.2) Prod.fst
            (fun r => (NEWord.cons (NEWord.single p.2.1) r.1, r.2))
            (NEWord.cons w1 u', v)
            (fun _ h => hw (NEWord.cons.inj (Prod.mk.inj h).1).1)
          rw [hz, Int.mul_zero]
    rw [hL]
    have hL2 : sumZ ((awCoprod X s).map fun p =>
        if NEWord.single p.2.1 = w1 then
          p.1 * evalZ (linComp deconcat (barCobarUnit X) p.2.2) (u', v)
        else 0) =
        sumZ ((linComp (tensorRightEven (awCoprod X)) (awCoprod X) s).map fun t =>
          t.1 * (if NEWord.single t.2.1 = w1 then
            evalZ (barCobarUnit X t.2.2.1) u' * evalZ (barCobarUnit X t.2.2.2) v else 0)) := by
      rw [show linComp (tensorRightEven (awCoprod X)) (awCoprod X) s =
        (awCoprod X s).flatMap (fun p => scaleZ p.1 (tensorRightEven (awCoprod X) p.2)) from rfl]
      rw [sumZ_flatMap]
      apply sumZ_congr; intro p _
      rw [ih p.2.2, evalZ_linComp]
      unfold scaleZ tensorRightEven
      rw [List.map_map, List.map_map]
      by_cases hw : NEWord.single p.2.1 = w1
      · rw [if_pos hw, ← sumZ_map_mul_left]
        apply sumZ_congr; intro q _
        simp only [Function.comp_apply, hw, ↓reduceIte, Int.mul_assoc]
        rw [evalZ_tensorBoth]
      · rw [if_neg hw]
        symm
        rw [sumZ_congr (g := fun _ => 0)]
        · exact sumZ_map_zero _
        · intro q _; simp [hw]
    have hR2 : sumZ ((awCoprod X s).map fun p =>
        p.1 * evalZ (tensorBoth (barCobarUnit X) (barCobarUnit X) p.2) (NEWord.cons w1 u', v)) =
        sumZ ((linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)) s).map fun t =>
          t.1 * (if NEWord.single t.2.1 = w1 then
            evalZ (barCobarUnit X t.2.2.1) u' * evalZ (barCobarUnit X t.2.2.2) v else 0)) := by
      rw [show linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)) s =
        ((awCoprod X s).flatMap fun p => scaleZ p.1 (tensorLeft (awCoprod X) p.2)).flatMap
          (fun q => scaleZ q.1 (assocProd q.2)) from rfl]
      rw [List.flatMap_assoc, sumZ_flatMap]
      apply sumZ_congr; intro p _
      rw [evalZ_tensorBoth, evalZ_barCobarUnit_cons]
      unfold scaleZ tensorLeft assocProd
      rw [List.map_map, List.flatMap_map, sumZ_flatMap,
        ← Int.mul_assoc, ← sumZ_map_mul_left, ← sumZ_map_mul_right]
      apply sumZ_congr; intro q _
      simp only [Function.comp_apply, List.map_singleton, sumZ, Int.add_zero, Int.mul_one]
      by_cases hw : NEWord.single q.2.1 = w1
      · simp only [hw, ↓reduceIte, Int.mul_assoc]
      · simp [hw]
    rw [hL2, hR2]
    exact (sumZ_vec_congr (awCoprod_coassoc X s) (fun t =>
      if NEWord.single t.1 = w1 then
        evalZ (barCobarUnit X t.2.1) u' * evalZ (barCobarUnit X t.2.2) v
      else 0)).symm

private theorem evalZ_barCobarDiff_barCobarUnit_single (X : ReducedSSet) (s : SSimp X)
    (w : CobarWord X) :
    evalZ (linComp (barCobarDiff X) (barCobarUnit X) s) (NEWord.single w) =
    evalZ (linComp (barCobarUnit X) (sBoundary X) s) (NEWord.single w) := by
  have hproj : evalZ (linComp (barCobarDiff X) (barCobarUnit X) s) (NEWord.single w) =
      evalZ (linComp (cobarAInfOps X) (barCobarUnit X) s) w := by
    rw [evalZ_linComp, evalZ_linComp]
    apply sumZ_congr; intro p _
    congr 1
    rw [← evalZ_projSingleVec]
    exact projSingle_liftCoderiv (barLetterDeg X) (cobarAInfOps X) p.2 w
  rw [hproj, evalZ_linComp, barCobarUnit_unfold, List.map_cons, sumZ, Int.one_mul,
    sumZ_flatMap]
  have h1 : cobarAInfOps X (NEWord.single (NEWord.single s)) = cobarGenDiff X s := rfl
  rw [h1, cobarGenDiff, evalZ_append]
  have htail : sumZ ((awCoprod X s).map fun p =>
      sumZ (((barCobarUnit X p.2.2).map fun q =>
        (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)).map fun r =>
        r.1 * evalZ (cobarAInfOps X r.2) w)) =
      sumZ ((awCoprod X s).map fun p =>
        p.1 * (signZ (ssimpDeg p.2.1) *
          if NEWord.cons p.2.1 (NEWord.single p.2.2) = w then 1 else 0)) := by
    apply sumZ_congr; intro p _
    rw [List.map_map, barCobarUnit_unfold, List.map_cons, sumZ]
    have hrest : sumZ ((((awCoprod X p.2.2).flatMap fun r =>
        (barCobarUnit X r.2.2).map fun q =>
          (r.1 * q.1, NEWord.cons (NEWord.single r.2.1) q.2))).map
        ((fun r : Int × NEWord (CobarWord X) => r.1 * evalZ (cobarAInfOps X r.2) w) ∘
         fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2))) = 0 := by
      rw [sumZ_flatMap, sumZ_congr (g := fun _ => 0)]
      · exact sumZ_map_zero _
      · intro r _
        rw [List.map_map, sumZ_congr (g := fun _ => 0)]
        · exact sumZ_map_zero _
        · intro q _; simp [cobarAInfOps, evalZ]
    rw [hrest, Int.add_zero]
    simp only [Function.comp_apply, Int.mul_one, cobarAInfOps, NEWord.append, evalZ, Int.add_zero]
    have hdeg : barLetterDeg X (NEWord.single p.2.1) = ssimpDeg p.2.1 := by
      simp only [barLetterDeg, cobarDeg, NEWord.deg]; omega
    rw [hdeg]
    by_cases hcw : NEWord.cons p.2.1 (NEWord.single p.2.2) = w
    · simp [hcw, Int.mul_one]
    · simp [hcw]
  rw [htail]
  have hcancel : evalZ ((awCoprod X s).map fun p =>
        (- signZ (ssimpDeg p.2.1) * p.1, NEWord.cons p.2.1 (NEWord.single p.2.2))) w +
      sumZ ((awCoprod X s).map fun p =>
        p.1 * (signZ (ssimpDeg p.2.1) *
          if NEWord.cons p.2.1 (NEWord.single p.2.2) = w then 1 else 0)) = 0 := by
    induction (awCoprod X s) with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, evalZ, sumZ]
      split
      · rw [Int.mul_one, Int.neg_mul, Int.mul_comm p.1 (signZ (ssimpDeg p.2.1))]; omega
      · rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.zero_add]; exact ih
  have hR : evalZ (linComp (barCobarUnit X) (sBoundary X) s) (NEWord.single w) =
      evalZ ((sBoundary X s).map fun p => (p.1, NEWord.single p.2)) w := by
    rw [evalZ_linComp]
    induction (sBoundary X s) with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons, List.map_cons, sumZ, evalZ, evalZ_barCobarUnit_single, ih]
      by_cases hpw : NEWord.single p.2 = w
      · simp [hpw]
      · simp [hpw]
  rw [hR]; omega

private theorem barCobarUnit_chainMap (X : ReducedSSet) :
    LinEq (linComp (barCobarDiff X) (barCobarUnit X))
          (linComp (barCobarUnit X) (sBoundary X)) := by
  intro s y
  induction y generalizing s with
  | single w => exact evalZ_barCobarDiff_barCobarUnit_single X s w
  | cons w r ih =>
    have hdec : ∀ (f : LinMap (SSimp X) (NEWord (CobarWord X))),
        evalZ (f s) (NEWord.cons w r) =
        evalZ (linComp deconcat f s) (NEWord.single w, r) := by
      intro f
      rw [evalZ_linComp]
      induction (f s) with
      | nil => rfl
      | cons p ps ihp =>
        rcases p with ⟨c, z⟩
        simp only [List.map_cons, sumZ, evalZ, ihp]
        have hdz : evalZ (deconcat z) (NEWord.single w, r) =
            if z = NEWord.cons w r then 1 else 0 := by
          cases z with
          | single a => simp [deconcat, evalZ]
          | cons a t =>
            simp only [deconcat, evalZ, Prod.mk.injEq, NEWord.single.injEq, NEWord.cons.injEq]
            have hz : evalZ ((deconcat t).map fun q =>
                (q.1, (NEWord.cons a q.2.1, q.2.2))) (NEWord.single w, r) = 0 :=
              evalZ_map_disj (deconcat t) Prod.fst
                (fun q => (NEWord.cons a q.1, q.2)) (NEWord.single w, r)
                (fun _ h => by cases (Prod.mk.inj h).1)
            rw [hz, Int.add_zero]
        rw [hdz]
        split <;> simp
    rw [hdec (linComp (barCobarDiff X) (barCobarUnit X)),
      hdec (linComp (barCobarUnit X) (sBoundary X))]
    have hcod := liftCoderiv_isCoderiv (barLetterDeg X) (cobarAInfOps X)
    have hL1 : evalZ (linComp deconcat (linComp (barCobarDiff X) (barCobarUnit X)) s)
        (NEWord.single w, r) =
        evalZ (linComp (linAdd (tensorLeft (barCobarDiff X))
            (tensorRight (NEWord.deg (barLetterDeg X)) (barCobarDiff X)))
          (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X)) (awCoprod X)) s)
        (NEWord.single w, r) := by
      have h1 := linComp_assoc deconcat (barCobarDiff X) (barCobarUnit X) s (NEWord.single w, r)
      have h2 := linComp_congr_left hcod (barCobarUnit X) s (NEWord.single w, r)
      have h2b := linComp_congr_left
        (linEq_symm (linComp_add_left (tensorLeft (barCobarDiff X))
          (tensorRight (NEWord.deg (barLetterDeg X)) (barCobarDiff X)) deconcat))
        (barCobarUnit X) s (NEWord.single w, r)
      have h3 := linComp_assoc
        (linAdd (tensorLeft (barCobarDiff X))
          (tensorRight (NEWord.deg (barLetterDeg X)) (barCobarDiff X)))
        deconcat (barCobarUnit X) s (NEWord.single w, r)
      have h4 := linComp_congr_right
        (linAdd (tensorLeft (barCobarDiff X))
          (tensorRight (NEWord.deg (barLetterDeg X)) (barCobarDiff X)))
        (barCobarUnit_coalgebra X) s (NEWord.single w, r)
      exact h1.symm.trans (h2.trans (h2b.trans (h3.trans h4)))
    have hR1 : evalZ (linComp deconcat (linComp (barCobarUnit X) (sBoundary X)) s)
        (NEWord.single w, r) =
        evalZ (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X))
          (linAdd (linComp (tensorLeft (sBoundary X)) (awCoprod X))
                  (linComp (tensorRight ssimpDeg (sBoundary X)) (awCoprod X))) s)
        (NEWord.single w, r) := by
      have h1 := linComp_assoc deconcat (barCobarUnit X) (sBoundary X) s (NEWord.single w, r)
      have h2 := linComp_congr_left (barCobarUnit_coalgebra X) (sBoundary X) s (NEWord.single w, r)
      have h3 := linComp_assoc (tensorBoth (barCobarUnit X) (barCobarUnit X))
        (awCoprod X) (sBoundary X) s (NEWord.single w, r)
      have h4 := linComp_congr_right (tensorBoth (barCobarUnit X) (barCobarUnit X))
        (awCoprod_leibniz X) s (NEWord.single w, r)
      exact h1.symm.trans (h2.trans (h3.trans h4))
    rw [hL1, hR1]
    have hL2 : evalZ (linComp (linAdd (tensorLeft (barCobarDiff X))
            (tensorRight (NEWord.deg (barLetterDeg X)) (barCobarDiff X)))
          (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X)) (awCoprod X)) s)
        (NEWord.single w, r) =
        sumZ ((awCoprod X s).map fun p =>
          p.1 * (evalZ (linComp (barCobarDiff X) (barCobarUnit X) p.2.1) (NEWord.single w) *
                 evalZ (barCobarUnit X p.2.2) r +
                 signZ (ssimpDeg p.2.1) *
                 (evalZ (barCobarUnit X p.2.1) (NEWord.single w) *
                  evalZ (linComp (barCobarDiff X) (barCobarUnit X) p.2.2) r))) := by
      rw [← linComp_assoc, evalZ_linComp]
      apply sumZ_congr; intro p _
      congr 1
      rw [evalZ_linComp, tensorBoth, sumZ_flatMap]
      have hstep : ∀ q ∈ barCobarUnit X p.2.1,
          sumZ (((barCobarUnit X p.2.2).map fun t => (q.1 * t.1, (q.2, t.2))).map fun u =>
            u.1 * evalZ (linAdd (tensorLeft (barCobarDiff X))
              (tensorRight (NEWord.deg (barLetterDeg X)) (barCobarDiff X)) u.2)
              (NEWord.single w, r)) =
          q.1 * evalZ (barCobarDiff X q.2) (NEWord.single w) * evalZ (barCobarUnit X p.2.2) r +
          signZ (ssimpDeg p.2.1) *
            ((if q.2 = NEWord.single w then q.1 else 0) *
             evalZ (linComp (barCobarDiff X) (barCobarUnit X) p.2.2) r) := by
        intro q hq
        have hdeg := barCobarUnit_deg X p.2.1 q hq
        rw [List.map_map, evalZ_linComp]
        have hpart : ∀ t : Int × NEWord (CobarWord X),
            ((fun u : Int × (NEWord (CobarWord X) × NEWord (CobarWord X)) =>
              u.1 * evalZ (linAdd (tensorLeft (barCobarDiff X))
                (tensorRight (NEWord.deg (barLetterDeg X)) (barCobarDiff X)) u.2)
                (NEWord.single w, r)) ∘
             fun t => (q.1 * t.1, (q.2, t.2))) t =
            (q.1 * evalZ (barCobarDiff X q.2) (NEWord.single w)) *
              (if t.2 = r then t.1 else 0) +
            (signZ (ssimpDeg p.2.1) * (if q.2 = NEWord.single w then q.1 else 0)) *
              (t.1 * evalZ (barCobarDiff X t.2) r) := by
          intro t
          simp only [Function.comp_apply, linAdd, evalZ_append, evalZ_tensorLeft,
            evalZ_tensorRight, hdeg, Int.mul_add]
          congr 1
          · split
            · rw [Int.mul_assoc, Int.mul_comm t.1, ← Int.mul_assoc]
            · simp
          · split
            · rw [Int.mul_assoc q.1 t.1, Int.mul_left_comm t.1 (signZ (ssimpDeg p.2.1)),
                Int.mul_left_comm q.1 (signZ (ssimpDeg p.2.1)), ← Int.mul_assoc]
            · simp
        rw [sumZ_congr (fun t _ => hpart t), sumZ_map_add, sumZ_map_mul_left, sumZ_map_mul_left]
        congr 1
        · congr 1
          induction (barCobarUnit X p.2.2) with
          | nil => rfl
          | cons t ts iht =>
            rcases t with ⟨c, z⟩; simp only [List.map_cons, sumZ, evalZ, iht]
        · rw [Int.mul_assoc]
      rw [sumZ_congr hstep, sumZ_map_add, sumZ_map_mul_left]
      congr 1
      · rw [evalZ_linComp]
        induction (barCobarUnit X p.2.1) with
        | nil => simp [sumZ]
        | cons q qs ihq => simp only [List.map_cons, sumZ, Int.add_mul, ihq]
      · congr 1
        induction (barCobarUnit X p.2.1) with
        | nil => simp [sumZ, evalZ]
        | cons q qs ihq =>
          rcases q with ⟨c, z⟩
          simp only [List.map_cons, sumZ, evalZ, Int.add_mul, ihq]
    have hR2 : evalZ (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X))
          (linAdd (linComp (tensorLeft (sBoundary X)) (awCoprod X))
                  (linComp (tensorRight ssimpDeg (sBoundary X)) (awCoprod X))) s)
        (NEWord.single w, r) =
        sumZ ((awCoprod X s).map fun p =>
          p.1 * (evalZ (linComp (barCobarUnit X) (sBoundary X) p.2.1) (NEWord.single w) *
                 evalZ (barCobarUnit X p.2.2) r +
                 signZ (ssimpDeg p.2.1) *
                 (evalZ (barCobarUnit X p.2.1) (NEWord.single w) *
                  evalZ (linComp (barCobarUnit X) (sBoundary X) p.2.2) r))) := by
      rw [linComp_add_right, linAdd, evalZ_append, ← linComp_assoc, ← linComp_assoc,
        evalZ_linComp, evalZ_linComp, ← sumZ_map_add]
      apply sumZ_congr; intro p _
      rw [← Int.mul_add]
      congr 1
      congr 1
      · rw [evalZ_linComp, evalZ_linComp, tensorLeft, List.map_map]
        have hpart : ∀ q : Int × SSimp X,
            ((fun u : Int × (SSimp X × SSimp X) =>
              u.1 * evalZ (tensorBoth (barCobarUnit X) (barCobarUnit X) u.2) (NEWord.single w, r)) ∘
             fun q => (q.1, (q.2, p.2.2))) q =
            (q.1 * evalZ (barCobarUnit X q.2) (NEWord.single w)) *
              evalZ (barCobarUnit X p.2.2) r := by
          intro q; simp only [Function.comp_apply, evalZ_tensorBoth, Int.mul_assoc]
        rw [sumZ_congr (fun q _ => hpart q), sumZ_map_mul_right]
      · rw [evalZ_linComp, evalZ_linComp, tensorRight, List.map_map]
        have hpart : ∀ q : Int × SSimp X,
            ((fun u : Int × (SSimp X × SSimp X) =>
              u.1 * evalZ (tensorBoth (barCobarUnit X) (barCobarUnit X) u.2) (NEWord.single w, r)) ∘
             fun q => (signZ (ssimpDeg p.2.1) * q.1, (p.2.1, q.2))) q =
            (signZ (ssimpDeg p.2.1) * evalZ (barCobarUnit X p.2.1) (NEWord.single w)) *
              (q.1 * evalZ (barCobarUnit X q.2) r) := by
          intro q
          simp only [Function.comp_apply, evalZ_tensorBoth]
          rw [Int.mul_assoc, Int.mul_left_comm q.1 (evalZ (barCobarUnit X p.2.1) (NEWord.single w)),
            ← Int.mul_assoc, Int.mul_assoc]
        rw [sumZ_congr (fun q _ => hpart q), sumZ_map_mul_left, Int.mul_assoc]
    rw [hL2, hR2]
    apply sumZ_congr; intro p _
    rw [evalZ_barCobarDiff_barCobarUnit_single X p.2.1 w, ih p.2.2]

/-! ### Explicit Homological Perturbation (HPL) Chain Homotopy `H` -/

private def cobarMultOps (X : ReducedSSet) : LinMap (NEWord (CobarWord X)) (CobarWord X)
  | NEWord.single _ => []
  | NEWord.cons u (NEWord.single v) => [(signZ (barLetterDeg X u), u.append v)]
  | NEWord.cons _ (NEWord.cons _ _) => []

private def cobarDiffOps (X : ReducedSSet) : LinMap (NEWord (CobarWord X)) (CobarWord X)
  | NEWord.single u => cobarDiff X u
  | NEWord.cons _ _ => []

private def barD0 (X : ReducedSSet) : LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X)) :=
  liftCoderiv (barLetterDeg X) (cobarMultOps X)

private def barDelta (X : ReducedSSet) : LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X)) :=
  liftCoderiv (barLetterDeg X) (cobarDiffOps X)

private def barIota0 (X : ReducedSSet) : LinMap (SSimp X) (NEWord (CobarWord X)) :=
  fun s => [(1, NEWord.single (NEWord.single s))]

private def barH0 (X : ReducedSSet) : LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X))
  | NEWord.single (NEWord.single _) => []
  | NEWord.cons (NEWord.single _) _ => []
  | NEWord.single (NEWord.cons s u') =>
      [(signZ (ssimpDeg s), NEWord.cons (NEWord.single s) (NEWord.single u'))]
  | NEWord.cons (NEWord.cons s u') rest =>
      [(signZ (ssimpDeg s), NEWord.cons (NEWord.single s) (NEWord.cons u' rest))]

private theorem cobarMultOps_isOdd (X : ReducedSSet) :
    IsOddMap (NEWord.deg (barLetterDeg X)) (barLetterDeg X) (cobarMultOps X) := by
  intro w p hp
  cases w with
  | single _ => cases hp
  | cons u r =>
    cases r with
    | single v =>
      simp only [cobarMultOps, List.mem_singleton] at hp
      subst hp
      simp only [NEWord.deg, barLetterDeg, cobarDeg, neWord_deg_append]
      have h1 : NEWord.deg (fun s => ssimpDeg s - 1) u + 1 +
          (NEWord.deg (fun s => ssimpDeg s - 1) v + 1) =
          (NEWord.deg (fun s => ssimpDeg s - 1) u +
           NEWord.deg (fun s => ssimpDeg s - 1) v) + 1 + 1 := by omega
      rw [h1, signZ_add_one, signZ_add_one, Int.neg_neg, signZ_add_one]
    | cons _ _ => cases hp

private theorem barD0_single (X : ReducedSSet) (u : CobarWord X) :
    barD0 X (NEWord.single u) = [] := rfl

private theorem barD0_cons_single (X : ReducedSSet) (u v : CobarWord X) :
    barD0 X (NEWord.cons u (NEWord.single v)) =
      [(signZ (barLetterDeg X u), NEWord.single (u.append v))] := by
  simp only [barD0, liftCoderiv, applyPrefix, deconcat, cobarMultOps, List.map_nil, List.map_cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem barD0_cons_cons (X : ReducedSSet) (u v : CobarWord X) (r : NEWord (CobarWord X)) :
    barD0 X (NEWord.cons u (NEWord.cons v r)) =
      (signZ (barLetterDeg X u), NEWord.cons (u.append v) r) ::
      (barD0 X (NEWord.cons v r)).map
        (fun q => (signZ (barLetterDeg X u) * q.1, NEWord.cons u q.2)) := by
  have hflat : (deconcat (NEWord.cons u (NEWord.cons v r))).flatMap
      (fun p => (cobarMultOps X p.2.1).map fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)) =
      [(signZ (barLetterDeg X u), NEWord.cons (u.append v) r)] := by
    rw [deconcat, List.flatMap_cons, show cobarMultOps X (NEWord.single u) = [] from rfl,
      List.map_nil, List.nil_append, deconcat, List.map_cons, List.flatMap_cons,
      show cobarMultOps X (NEWord.cons u (NEWord.single v)) =
        [(signZ (barLetterDeg X u), u.append v)] from rfl,
      List.map_singleton, Int.one_mul, List.cons_append, List.nil_append,
      List.map_map, List.flatMap_map]
    congr 1
    induction (deconcat r) with
    | nil => rfl
    | cons a t iht =>
      rw [List.flatMap_cons]
      change ([] : List _) ++ _ = []
      rw [List.nil_append]; exact iht
  unfold barD0
  rw [liftCoderiv, applyPrefix,
    show cobarMultOps X (NEWord.cons u (NEWord.cons v r)) = [] from rfl,
    List.map_nil, List.nil_append, hflat, List.cons_append, List.nil_append]

private theorem barD0_sq (X : ReducedSSet) :
    LinEq (linComp (barD0 X) (barD0 X)) linZero := by
  rw [barD0, liftCoderiv_sq_iff_stasheff (barLetterDeg X) (cobarMultOps X) (cobarMultOps_isOdd X)]
  intro w y
  simp only [linZero, evalZ]
  rw [evalZ_linComp]
  cases w with
  | single u => rfl
  | cons u r =>
    cases r with
    | single v =>
      change sumZ ((barD0 X (NEWord.cons u (NEWord.single v))).map
        fun p => p.1 * evalZ (cobarMultOps X p.2) y) = 0
      rw [barD0_cons_single]
      simp [cobarMultOps, evalZ, sumZ]
    | cons v r' =>
      cases r' with
      | single z =>
        change sumZ ((barD0 X (NEWord.cons u (NEWord.cons v (NEWord.single z)))).map
          fun p => p.1 * evalZ (cobarMultOps X p.2) y) = 0
        rw [barD0_cons_cons, barD0_cons_single]
        simp only [List.map_cons, List.map_nil, sumZ, Int.add_zero, cobarMultOps, evalZ,
          neWord_append_assoc]
        have hdeg : barLetterDeg X (u.append v) =
            barLetterDeg X u + barLetterDeg X v - 1 := by
          simp only [barLetterDeg, cobarDeg, neWord_deg_append]; omega
        rw [hdeg, signZ_sub_one, signZ_add]
        have hsq := signZ_mul_self (barLetterDeg X u)
        split
        · have h1 : signZ (barLetterDeg X u) *
              -(signZ (barLetterDeg X u) * signZ (barLetterDeg X v)) =
              - signZ (barLetterDeg X v) := by
            rw [Int.mul_neg, ← Int.mul_assoc, hsq, Int.one_mul]
          have h2 : signZ (barLetterDeg X u) * signZ (barLetterDeg X v) *
              signZ (barLetterDeg X u) = signZ (barLetterDeg X v) := by
            rw [Int.mul_comm (signZ (barLetterDeg X u)) (signZ (barLetterDeg X v)),
              Int.mul_assoc, hsq, Int.mul_one]
          rw [h1, h2]; omega
        · simp
      | cons z r'' =>
        have hlen3 : ∀ (a b c : CobarWord X) (t : NEWord (CobarWord X))
            (p : Int × NEWord (CobarWord X)),
            p ∈ barD0 X (NEWord.cons a (NEWord.cons b (NEWord.cons c t))) →
            3 ≤ neWordLen p.2 := by
          intro a b c t
          induction t generalizing a b c with
          | single d =>
            intro p hp
            rw [barD0_cons_cons] at hp
            simp only [List.mem_cons, List.mem_map] at hp
            rcases hp with rfl | ⟨q, hq, rfl⟩
            · simp only [neWordLen]; omega
            · rw [barD0_cons_cons, barD0_cons_single] at hq
              simp only [List.mem_cons, List.mem_map] at hq
              rcases hq with rfl | ⟨r0, hr0, rfl⟩
              · simp only [neWordLen]; omega
              · simp only [List.not_mem_nil, or_false] at hr0; subst hr0
                simp only [neWordLen]; omega
          | cons d t' iht =>
            intro p hp
            rw [barD0_cons_cons] at hp
            simp only [List.mem_cons, List.mem_map] at hp
            rcases hp with rfl | ⟨q, hq, rfl⟩
            · have hpos : 1 ≤ neWordLen t' := by cases t' <;> simp only [neWordLen] <;> omega
              simp only [neWordLen]; omega
            · have hq3 := iht b c d q hq
              simp only [neWordLen]; omega
        rw [sumZ_congr (g := fun _ => 0)]
        · exact sumZ_map_zero _
        · intro p hp
          have h3 := hlen3 u v z r'' p hp
          have hz : cobarMultOps X p.2 = [] := by
            rcases hp2 : p.2 with a | ⟨a, s1⟩
            · rw [hp2] at h3; simp only [neWordLen] at h3; omega
            · rcases hs1 : s1 with b | ⟨b, s2⟩
              · rw [hp2, hs1] at h3; simp only [neWordLen] at h3; omega
              · rfl
          rw [hz]; simp [evalZ]

private theorem evalZ_applyPrefix_add {α : Type} [DecidableEq α]
    (b1 b2 : LinMap (NEWord α) α) (w y : NEWord α) :
    evalZ (applyPrefix (linAdd b1 b2) w) y =
    evalZ (applyPrefix b1 w) y + evalZ (applyPrefix b2 w) y := by
  cases w with
  | single a =>
    simp only [applyPrefix, linAdd, List.map_append, evalZ_append]
  | cons a r =>
    simp only [applyPrefix, linAdd, List.map_append, evalZ_append, evalZ_flatMap]
    rw [sumZ_map_add]; omega

private theorem liftCoderiv_add {α : Type} [DecidableEq α] (d : α → Int)
    (b1 b2 : LinMap (NEWord α) α) :
    LinEq (liftCoderiv d (linAdd b1 b2)) (linAdd (liftCoderiv d b1) (liftCoderiv d b2)) := by
  intro w y
  simp only [linAdd, evalZ_append]
  induction w generalizing y with
  | single a =>
    simp only [liftCoderiv, linAdd, List.map_append, evalZ_append]
  | cons a r ih =>
    simp only [liftCoderiv, evalZ_append]
    rw [evalZ_applyPrefix_add]
    have htail : evalZ ((liftCoderiv d (linAdd b1 b2) r).map fun p =>
          (signZ (d a) * p.1, NEWord.cons a p.2)) y =
        evalZ ((liftCoderiv d b1 r).map fun p => (signZ (d a) * p.1, NEWord.cons a p.2)) y +
        evalZ ((liftCoderiv d b2 r).map fun p => (signZ (d a) * p.1, NEWord.cons a p.2)) y := by
      cases y with
      | single b =>
        rw [evalZ_map_disj (liftCoderiv d (linAdd b1 b2) r) (fun p => signZ (d a) * p.1)
              (NEWord.cons a) (NEWord.single b) (fun _ h => by cases h),
          evalZ_map_disj (liftCoderiv d b1 r) (fun p => signZ (d a) * p.1)
              (NEWord.cons a) (NEWord.single b) (fun _ h => by cases h),
          evalZ_map_disj (liftCoderiv d b2 r) (fun p => signZ (d a) * p.1)
              (NEWord.cons a) (NEWord.single b) (fun _ h => by cases h)]
        rfl
      | cons b t =>
        by_cases hb : a = b
        · subst hb
          rw [evalZ_map_const_inj _ _ (NEWord.cons a) (fun _ _ h => (NEWord.cons.inj h).2) t,
            evalZ_map_const_inj _ _ (NEWord.cons a) (fun _ _ h => (NEWord.cons.inj h).2) t,
            evalZ_map_const_inj _ _ (NEWord.cons a) (fun _ _ h => (NEWord.cons.inj h).2) t,
            ih t, Int.mul_add]
        · rw [evalZ_map_disj (liftCoderiv d (linAdd b1 b2) r) (fun p => signZ (d a) * p.1)
              (NEWord.cons a) (NEWord.cons b t) (fun _ h => hb (NEWord.cons.inj h).1),
            evalZ_map_disj (liftCoderiv d b1 r) (fun p => signZ (d a) * p.1)
              (NEWord.cons a) (NEWord.cons b t) (fun _ h => hb (NEWord.cons.inj h).1),
            evalZ_map_disj (liftCoderiv d b2 r) (fun p => signZ (d a) * p.1)
              (NEWord.cons a) (NEWord.cons b t) (fun _ h => hb (NEWord.cons.inj h).1)]
          rfl
    rw [htail]; omega

private theorem cobarAInfOps_eq_add (X : ReducedSSet) :
    LinEq (cobarAInfOps X) (linAdd (cobarMultOps X) (cobarDiffOps X)) := by
  intro w y
  cases w with
  | single u => simp [cobarAInfOps, cobarMultOps, cobarDiffOps, linAdd]
  | cons u r =>
    cases r with
    | single v => simp [cobarAInfOps, cobarMultOps, cobarDiffOps, linAdd, evalZ]
    | cons _ _ => simp [cobarAInfOps, cobarMultOps, cobarDiffOps, linAdd, evalZ]

private theorem barCobarDiff_eq_add (X : ReducedSSet) :
    LinEq (barCobarDiff X) (linAdd (barD0 X) (barDelta X)) := by
  have h1 : LinEq (barCobarDiff X)
      (liftCoderiv (barLetterDeg X) (linAdd (cobarMultOps X) (cobarDiffOps X))) := by
    have hcod1 := liftCoderiv_isCoderiv (barLetterDeg X) (cobarAInfOps X)
    have hcod2 := liftCoderiv_isCoderiv (barLetterDeg X)
      (linAdd (cobarMultOps X) (cobarDiffOps X))
    exact coderiv_unique (barLetterDeg X) hcod1 hcod2 (fun w y => by
      rw [barCobarDiff, projSingle_liftCoderiv, projSingle_liftCoderiv]
      exact cobarAInfOps_eq_add X w y)
  exact linEq_trans h1 (liftCoderiv_add (barLetterDeg X) (cobarMultOps X) (cobarDiffOps X))

private theorem barCobarDiff_sq (X : ReducedSSet) :
    LinEq (linComp (barCobarDiff X) (barCobarDiff X)) linZero :=
  (liftCoderiv_sq_iff_stasheff (barLetterDeg X) (cobarAInfOps X) (cobarAInfOps_isOdd X)).mpr
    (cobarAInfOps_isStasheff X)

private theorem barDelta_comp_barCobarDiff (X : ReducedSSet) :
    LinEq (linComp (barDelta X) (barCobarDiff X)) (linNeg (linComp (barD0 X) (barDelta X))) := by
  intro w y
  have hsq := barCobarDiff_sq X w y
  have h1 : evalZ (linComp (barCobarDiff X) (barCobarDiff X) w) y =
      evalZ (linComp (barD0 X) (barD0 X) w) y +
      evalZ (linComp (barD0 X) (barDelta X) w) y +
      evalZ (linComp (barDelta X) (barCobarDiff X) w) y := by
    have ha := linComp_congr_left (barCobarDiff_eq_add X) (barCobarDiff X) w y
    rw [ha, linComp_add_left, linAdd, evalZ_append]
    have hb := linComp_congr_right (barD0 X) (barCobarDiff_eq_add X) w y
    rw [hb, linComp_add_right, linAdd, evalZ_append]
  rw [h1, barD0_sq X w y] at hsq
  simp only [linZero, evalZ] at hsq
  rw [evalZ_linNeg]
  omega

private theorem barH0_contract (X : ReducedSSet) :
    LinEq (linAdd (linComp (barD0 X) (barH0 X)) (linComp (barH0 X) (barD0 X)))
          (linAdd linId (linNeg (linComp (barIota0 X) (barCobarRetract X)))) := by
  intro w y
  simp only [linAdd, evalZ_append, evalZ_linNeg, linId]
  cases w with
  | single u =>
    cases u with
    | single s =>
      simp only [evalZ_linComp, barH0, barD0_single, barCobarRetract, barIota0,
        List.map_nil, List.map_singleton, sumZ, evalZ, Int.add_zero, Int.one_mul]
      omega
    | cons s u' =>
      have h1 : evalZ (linComp (barD0 X) (barH0 X) (NEWord.single (NEWord.cons s u'))) y =
          evalZ [(1, NEWord.single (NEWord.cons s u'))] y := by
        rw [evalZ_linComp, barH0, List.map_singleton]
        simp only [sumZ, Int.add_zero, barD0_cons_single]
        have hdeg : barLetterDeg X (NEWord.single s) = ssimpDeg s := by
          simp only [barLetterDeg, cobarDeg, NEWord.deg]; omega
        rw [hdeg]
        dsimp only [NEWord.append]
        simp only [evalZ, Int.add_zero]
        by_cases hy : NEWord.single (NEWord.cons s u') = y
        · simp [hy, signZ_mul_self]
        · simp [hy]
      have h2 : evalZ (linComp (barH0 X) (barD0 X) (NEWord.single (NEWord.cons s u'))) y = 0 := by
        rw [evalZ_linComp, barD0_single]; rfl
      have h3 : evalZ (linComp (barIota0 X) (barCobarRetract X)
          (NEWord.single (NEWord.cons s u'))) y = 0 := by
        rw [evalZ_linComp]; rfl
      rw [h1, h2, h3]; omega
  | cons u rest =>
    have hret : evalZ (linComp (barIota0 X) (barCobarRetract X) (NEWord.cons u rest)) y = 0 := by
      rw [evalZ_linComp]; rfl
    rw [hret, Int.neg_zero, Int.add_zero]
    cases u with
    | single s =>
      have h1 : evalZ (linComp (barD0 X) (barH0 X) (NEWord.cons (NEWord.single s) rest)) y = 0 := by
        rw [evalZ_linComp, barH0]; rfl
      rw [h1, Int.zero_add]
      have hdeg : barLetterDeg X (NEWord.single s) = ssimpDeg s := by
        simp only [barLetterDeg, cobarDeg, NEWord.deg]; omega
      cases rest with
      | single v =>
        rw [evalZ_linComp, barD0_cons_single, hdeg, List.map_singleton]
        simp only [sumZ, Int.add_zero, NEWord.append, barH0, evalZ]
        split
        · rw [signZ_mul_self]
        · simp
      | cons v r' =>
        rw [evalZ_linComp, barD0_cons_cons, hdeg, List.map_cons, sumZ]
        have hrest : sumZ (((barD0 X (NEWord.cons v r')).map fun q =>
            (signZ (ssimpDeg s) * q.1, NEWord.cons (NEWord.single s) q.2)).map fun p =>
            p.1 * evalZ (barH0 X p.2) y) = 0 := by
          rw [List.map_map, sumZ_congr (g := fun _ => 0)]
          · exact sumZ_map_zero _
          · intro q _; simp [barH0, evalZ]
        rw [hrest, Int.add_zero, NEWord.append, barH0]
        simp only [evalZ, Int.add_zero]
        split
        · rw [signZ_mul_self]
        · simp
    | cons s u' =>
      have hdegS : barLetterDeg X (NEWord.single s) = ssimpDeg s := by
        simp only [barLetterDeg, cobarDeg, NEWord.deg]; omega
      have hdegSU : barLetterDeg X (NEWord.cons s u') =
          ssimpDeg s + barLetterDeg X u' - 1 := by
        simp only [barLetterDeg, cobarDeg, NEWord.deg]; omega
      have hsignSU : signZ (barLetterDeg X (NEWord.cons s u')) * signZ (ssimpDeg s) =
          - signZ (barLetterDeg X u') := by
        rw [hdegSU, signZ_sub_one, signZ_add, Int.neg_mul,
          Int.mul_comm (signZ (ssimpDeg s)) (signZ (barLetterDeg X u')),
          Int.mul_assoc, signZ_mul_self, Int.mul_one]
      have h1 : evalZ (linComp (barD0 X) (barH0 X) (NEWord.cons (NEWord.cons s u') rest)) y =
          evalZ [(1, NEWord.cons (NEWord.cons s u') rest)] y +
          evalZ ((barD0 X (NEWord.cons u' rest)).map fun q =>
            (q.1, NEWord.cons (NEWord.single s) q.2)) y := by
        rw [evalZ_linComp, barH0, List.map_singleton]
        simp only [sumZ, Int.add_zero, barD0_cons_cons, hdegS, NEWord.append, evalZ, Int.mul_add]
        congr 1
        · split
          · rw [signZ_mul_self]
          · simp
        · have hsq := signZ_mul_self (ssimpDeg s)
          induction (barD0 X (NEWord.cons u' rest)) with
          | nil => simp [evalZ]
          | cons q qs ihq =>
            simp only [List.map_cons, evalZ, Int.mul_add, ihq]
            split
            · rw [← Int.mul_assoc, hsq, Int.one_mul]
            · simp
      have h2 : evalZ (linComp (barH0 X) (barD0 X) (NEWord.cons (NEWord.cons s u') rest)) y =
          - evalZ ((barD0 X (NEWord.cons u' rest)).map fun q =>
            (q.1, NEWord.cons (NEWord.single s) q.2)) y := by
        cases rest with
        | single v =>
          rw [evalZ_linComp, barD0_cons_single, barD0_cons_single, List.map_singleton,
            List.map_singleton]
          simp only [sumZ, Int.add_zero, NEWord.append, barH0, evalZ]
          split
          · rw [hsignSU]
          · simp
        | cons v r' =>
          rw [evalZ_linComp, barD0_cons_cons, barD0_cons_cons, List.map_cons, List.map_cons,
            sumZ, evalZ, NEWord.append, barH0, List.map_map, List.map_map]
          have hhead : signZ (barLetterDeg X (NEWord.cons s u')) *
              evalZ [(signZ (ssimpDeg s),
                NEWord.cons (NEWord.single s) (NEWord.cons (u'.append v) r'))] y =
              - (if NEWord.cons (NEWord.single s) (NEWord.cons (u'.append v) r') = y then
                  signZ (barLetterDeg X u') else 0) := by
            simp only [evalZ, Int.add_zero]
            split
            · rw [hsignSU]
            · simp
          have htail : sumZ ((barD0 X (NEWord.cons v r')).map
              ((fun p : Int × NEWord (CobarWord X) => p.1 * evalZ (barH0 X p.2) y) ∘
               fun q => (signZ (barLetterDeg X (NEWord.cons s u')) * q.1,
                 NEWord.cons (NEWord.cons s u') q.2))) =
              - evalZ ((barD0 X (NEWord.cons v r')).map
                ((fun q : Int × NEWord (CobarWord X) => (q.1, NEWord.cons (NEWord.single s) q.2)) ∘
                 fun q => (signZ (barLetterDeg X u') * q.1, NEWord.cons u' q.2))) y := by
            induction (barD0 X (NEWord.cons v r')) with
            | nil => rfl
            | cons q qs ihq =>
              rw [List.map_cons, List.map_cons, sumZ, evalZ]
              dsimp only [Function.comp_apply]
              have hbarq : barH0 X (NEWord.cons (NEWord.cons s u') q.2) =
                  [(signZ (ssimpDeg s), NEWord.cons (NEWord.single s) (NEWord.cons u' q.2))] := rfl
              rw [hbarq]
              simp only [evalZ, Int.add_zero]
              by_cases hq : NEWord.cons (NEWord.single s) (NEWord.cons u' q.2) = y
              · simp only [hq, ↓reduceIte]
                have hm : signZ (barLetterDeg X (NEWord.cons s u')) * q.1 * signZ (ssimpDeg s) =
                    - (signZ (barLetterDeg X u') * q.1) := by
                  rw [Int.mul_right_comm, hsignSU, Int.neg_mul]
                rw [hm, ihq]; omega
              · simp only [hq, ↓reduceIte, Int.mul_zero, Int.zero_add]
                exact ihq
          rw [hhead, htail]; dsimp only; omega
      rw [h1, h2]; omega

private theorem barH0_comp_unit (X : ReducedSSet) :
    LinEq (linComp (barH0 X) (barCobarUnit X)) linZero := by
  intro s y
  rw [evalZ_linComp]
  simp only [linZero, evalZ]
  rw [sumZ_congr (g := fun _ => 0)]
  · exact sumZ_map_zero _
  · intro q hq
    rcases barCobarUnit_first_single X s q hq with ⟨a, ha⟩ | ⟨a, r, ha⟩
    · rw [ha]; simp [barH0, evalZ]
    · rw [ha]; simp [barH0, evalZ]

private def onePlusH0Delta (X : ReducedSSet) :
    LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X)) :=
  linAdd linId (linComp (barH0 X) (barDelta X))

private theorem onePlusH0Delta_comp_unit (X : ReducedSSet) :
    LinEq (linComp (onePlusH0Delta X) (barCobarUnit X)) (barIota0 X) := by
  intro s y
  have h1 : evalZ (linComp (barH0 X) (linComp (barCobarDiff X) (barCobarUnit X)) s) y = 0 := by
    rw [linComp_congr_right (barH0 X) (barCobarUnit_chainMap X) s y,
      ← linComp_assoc, linComp_congr_left (barH0_comp_unit X) (sBoundary X) s y,
      linComp_zero_left]
    rfl
  have h2 : evalZ (linComp (barH0 X) (linComp (barCobarDiff X) (barCobarUnit X)) s) y =
      evalZ (linComp (barH0 X) (linComp (barD0 X) (barCobarUnit X)) s) y +
      evalZ (linComp (barH0 X) (linComp (barDelta X) (barCobarUnit X)) s) y := by
    rw [linComp_congr_right (barH0 X) (linComp_congr_left (barCobarDiff_eq_add X) (barCobarUnit X)),
      linComp_congr_right (barH0 X) (linComp_add_left (barD0 X) (barDelta X) (barCobarUnit X)),
      linComp_add_right, linAdd, evalZ_append]
  have h3 : evalZ (linComp (barH0 X) (linComp (barD0 X) (barCobarUnit X)) s) y =
      evalZ (barCobarUnit X s) y - evalZ (barIota0 X s) y := by
    have hc := linComp_congr_left (barH0_contract X) (barCobarUnit X) s y
    rw [linComp_add_left, linComp_add_left, linAdd, linAdd, evalZ_append, evalZ_append,
      linComp_id_left, linComp_neg_left, evalZ_linNeg,
      linComp_assoc (barIota0 X) (barCobarRetract X) (barCobarUnit X),
      linComp_congr_right (barIota0 X) (barCobarRetract_comp_unit X),
      linComp_id_right, linComp_assoc (barD0 X) (barH0 X) (barCobarUnit X),
      linComp_congr_right (barD0 X) (barH0_comp_unit X), linComp_zero_right] at hc
    simp only [linZero, evalZ, Int.zero_add] at hc
    rw [← linComp_assoc, hc]; omega
  rw [onePlusH0Delta, linComp_add_left, linAdd, evalZ_append, linComp_id_left,
    linComp_assoc (barH0 X) (barDelta X) (barCobarUnit X)]
  omega

/-! ### Strict Potential Termination & Exact HPL Inverse `A = (1 + h_0 δ)^{-1}` -/

private def cobarWordDeg (X : ReducedSSet) : CobarWord X → Nat
  | NEWord.single s => s.1
  | NEWord.cons s u => s.1 + cobarWordDeg X u

private def cobarWordLen (X : ReducedSSet) : CobarWord X → Nat
  | NEWord.single _ => 1
  | NEWord.cons _ u => 1 + cobarWordLen X u

private def barTotDeg (X : ReducedSSet) : NEWord (CobarWord X) → Nat
  | NEWord.single u => cobarWordDeg X u
  | NEWord.cons u r => cobarWordDeg X u + barTotDeg X r

private def barTotSimps (X : ReducedSSet) : NEWord (CobarWord X) → Nat
  | NEWord.single u => cobarWordLen X u
  | NEWord.cons u r => cobarWordLen X u + barTotSimps X r

private def barPhi (X : ReducedSSet) (w : NEWord (CobarWord X)) : Nat :=
  2 * barTotDeg X w - barTotSimps X w

private theorem cobarWordDeg_ge (X : ReducedSSet) (u : CobarWord X) :
    2 * cobarWordLen X u ≤ cobarWordDeg X u := by
  induction u with
  | single s => have := ssimp_ge_two X s; simp only [cobarWordDeg, cobarWordLen]; omega
  | cons s r ih => have := ssimp_ge_two X s; simp only [cobarWordDeg, cobarWordLen]; omega

private theorem cobarWordDeg_append (X : ReducedSSet) (u v : CobarWord X) :
    cobarWordDeg X (u.append v) = cobarWordDeg X u + cobarWordDeg X v := by
  induction u with
  | single s => rfl
  | cons s r ih => simp only [NEWord.append, cobarWordDeg, ih]; omega

private theorem cobarWordLen_append (X : ReducedSSet) (u v : CobarWord X) :
    cobarWordLen X (u.append v) = cobarWordLen X u + cobarWordLen X v := by
  induction u with
  | single s => rfl
  | cons s r ih => simp only [NEWord.append, cobarWordLen, ih]; omega

private theorem cobarGenDiff_phi (X : ReducedSSet) (s : SSimp X) (p : Int × CobarWord X)
    (hp : p ∈ cobarGenDiff X s) :
    2 * cobarWordDeg X p.2 - cobarWordLen X p.2 < 2 * s.1 - 1 := by
  have hge := ssimp_ge_two X s
  unfold cobarGenDiff at hp
  rw [List.mem_append, List.mem_map, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · have hd := sBoundary_deg_mem X s q hq
    simp only [cobarWordDeg, cobarWordLen, hd]; omega
  · have hd := awCoprod_deg_mem X s q hq
    simp only [cobarWordDeg, cobarWordLen]; omega

private theorem cobarDiff_phi (X : ReducedSSet) (u : CobarWord X) (p : Int × CobarWord X)
    (hp : p ∈ cobarDiff X u) :
    2 * cobarWordDeg X p.2 - cobarWordLen X p.2 < 2 * cobarWordDeg X u - cobarWordLen X u := by
  induction u generalizing p with
  | single s => exact cobarGenDiff_phi X s p hp
  | cons s r ih =>
    simp only [cobarDiff, List.mem_append, List.mem_map] at hp
    have hgeS := ssimp_ge_two X s
    have hgeR := cobarWordDeg_ge X r
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hqφ := cobarGenDiff_phi X s q hq
      have hgeQ := cobarWordDeg_ge X q.2
      simp only [cobarWordDeg_append, cobarWordLen_append, cobarWordDeg, cobarWordLen]
      omega
    · have hqφ := ih q hq
      have hgeQ := cobarWordDeg_ge X q.2
      simp only [cobarWordDeg, cobarWordLen]; omega

private theorem barTotDeg_ge (X : ReducedSSet) (w : NEWord (CobarWord X)) :
    2 * barTotSimps X w ≤ barTotDeg X w := by
  induction w with
  | single u => exact cobarWordDeg_ge X u
  | cons u r ih =>
    have hu := cobarWordDeg_ge X u
    simp only [barTotDeg, barTotSimps]; omega

private theorem barDelta_single (X : ReducedSSet) (u : CobarWord X) :
    barDelta X (NEWord.single u) = (cobarDiff X u).map (fun p => (p.1, NEWord.single p.2)) := rfl

private theorem barDelta_cons (X : ReducedSSet) (u : CobarWord X) (r : NEWord (CobarWord X)) :
    barDelta X (NEWord.cons u r) =
      (cobarDiff X u).map (fun p => (1 * p.1, NEWord.cons p.2 r)) ++
      (barDelta X r).map (fun p => (signZ (barLetterDeg X u) * p.1, NEWord.cons u p.2)) := by
  have hflat : (deconcat (NEWord.cons u r)).flatMap
      (fun p => (cobarDiffOps X p.2.1).map fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)) =
      (cobarDiff X u).map (fun p => (1 * p.1, NEWord.cons p.2 r)) := by
    rw [deconcat, List.flatMap_cons,
      show cobarDiffOps X (NEWord.single u) = cobarDiff X u from rfl]
    have htail : ((deconcat r).map fun p => (p.1, (NEWord.cons u p.2.1, p.2.2))).flatMap
        (fun p => (cobarDiffOps X p.2.1).map fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)) = [] := by
      rw [List.flatMap_map]
      induction (deconcat r) with
      | nil => rfl
      | cons a t iht =>
        rw [List.flatMap_cons]
        change ([] : List _) ++ _ = []
        rw [List.nil_append]; exact iht
    rw [htail, List.append_nil]
  unfold barDelta
  rw [liftCoderiv, applyPrefix,
    show cobarDiffOps X (NEWord.cons u r) = [] from rfl,
    List.map_nil, List.nil_append, hflat]

private theorem barDelta_phi (X : ReducedSSet) (w : NEWord (CobarWord X))
    (p : Int × NEWord (CobarWord X)) (hp : p ∈ barDelta X w) :
    barPhi X p.2 < barPhi X w := by
  induction w generalizing p with
  | single u =>
    simp only [barDelta_single, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact cobarDiff_phi X u q hq
  | cons u r ih =>
    rw [barDelta_cons, List.mem_append, List.mem_map, List.mem_map] at hp
    have hgeU := cobarWordDeg_ge X u
    have hgeR := barTotDeg_ge X r
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hqφ := cobarDiff_phi X u q hq
      have hgeQ := cobarWordDeg_ge X q.2
      simp only [barPhi, barTotDeg, barTotSimps]; omega
    · have hqφ := ih q hq
      have hgeQ := barTotDeg_ge X q.2
      simp only [barPhi, barTotDeg, barTotSimps] at hqφ ⊢; omega

private theorem barH0_phi (X : ReducedSSet) (w : NEWord (CobarWord X))
    (p : Int × NEWord (CobarWord X)) (hp : p ∈ barH0 X w) :
    barPhi X p.2 = barPhi X w := by
  cases w with
  | single u =>
    cases u with
    | single s => cases hp
    | cons s u' =>
      simp only [barH0, List.mem_singleton] at hp
      subst hp
      simp only [barPhi, barTotDeg, barTotSimps, cobarWordDeg, cobarWordLen]
  | cons u rest =>
    cases u with
    | single s => cases hp
    | cons s u' =>
      simp only [barH0, List.mem_singleton] at hp
      subst hp
      simp only [barPhi, barTotDeg, barTotSimps, cobarWordDeg, cobarWordLen]
      omega

private def hplStep (X : ReducedSSet) : LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X)) :=
  linNeg (linComp (barH0 X) (barDelta X))

private theorem hplStep_phi (X : ReducedSSet) (w : NEWord (CobarWord X))
    (p : Int × NEWord (CobarWord X)) (hp : p ∈ hplStep X w) :
    barPhi X p.2 < barPhi X w := by
  simp only [hplStep, linNeg, scaleZ, linComp, List.mem_map, List.mem_flatMap] at hp
  rcases hp with ⟨r, ⟨q, hq, t, ht, rfl⟩, rfl⟩
  have h1 := barDelta_phi X w q hq
  have h2 := barH0_phi X q.2 t ht
  dsimp only; omega

private def hplInvAux (X : ReducedSSet) :
    Nat → LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X))
  | 0, w => [(1, w)]
  | k + 1, w => (1, w) :: linComp (hplInvAux X k) (hplStep X) w

private theorem hplInvAux_eq (X : ReducedSSet) :
    ∀ (k : Nat) (w : NEWord (CobarWord X)), barPhi X w ≤ k →
      hplInvAux X k w = hplInvAux X (barPhi X w) w
  | 0, w, hk => by
    have h0 : barPhi X w = 0 := by omega
    rw [h0]
  | k + 1, w, hk => by
    cases hφ : barPhi X w with
    | zero =>
      have hnil : hplStep X w = [] := by
        cases hs : hplStep X w with
        | nil => rfl
        | cons p ps =>
          have := hplStep_phi X w p (by rw [hs]; exact List.mem_cons_self ..)
          omega
      simp only [hplInvAux, linComp, hnil, List.flatMap_nil]
    | succ m =>
      simp only [hplInvAux, linComp]
      congr 1
      apply flatMap_congr
      intro p hp
      have hlt := hplStep_phi X w p hp
      have h1 := hplInvAux_eq X k p.2 (by omega)
      have h2 := hplInvAux_eq X m p.2 (by omega)
      rw [h1, h2]

private def hplInv (X : ReducedSSet) : LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X)) :=
  fun w => hplInvAux X (barPhi X w) w

private theorem hplInv_unfold (X : ReducedSSet) (w : NEWord (CobarWord X)) :
    hplInv X w = (1, w) :: linComp (hplInv X) (hplStep X) w := by
  have h1 : hplInv X w = hplInvAux X (barPhi X w + 1) w :=
    (hplInvAux_eq X (barPhi X w + 1) w (by omega)).symm
  rw [h1]
  simp only [hplInvAux, linComp]
  congr 1
  apply flatMap_congr
  intro p hp
  have hlt := hplStep_phi X w p hp
  rw [hplInvAux_eq X (barPhi X w) p.2 (by omega)]
  rfl

private theorem hplInv_comp_onePlus (X : ReducedSSet) :
    LinEq (linComp (hplInv X) (onePlusH0Delta X)) linId := by
  intro w y
  rw [onePlusH0Delta, linComp_add_right, linAdd, evalZ_append, linComp_id_right]
  have hneg : evalZ (linComp (hplInv X) (hplStep X) w) y =
      - evalZ (linComp (hplInv X) (linComp (barH0 X) (barDelta X)) w) y := by
    rw [hplStep, linComp_neg_right, evalZ_linNeg]
  have hunf : evalZ (hplInv X w) y =
      evalZ (linId w) y + evalZ (linComp (hplInv X) (hplStep X) w) y := by
    have h := congrArg (fun l => evalZ l y) (hplInv_unfold X w)
    simpa [linId, evalZ] using h
  rw [hunf, hneg]; omega

private theorem hplInvAux_comm_step (X : ReducedSSet) (k : Nat) :
    LinEq (linComp (hplInvAux X k) (hplStep X)) (linComp (hplStep X) (hplInvAux X k)) := by
  induction k with
  | zero =>
    intro w y
    have h0 : hplInvAux X 0 = linId := rfl
    rw [h0, linComp_id_left, linComp_id_right]
  | succ k ih =>
    intro w y
    have hunf : LinEq (hplInvAux X (k + 1))
        (linAdd linId (linComp (hplInvAux X k) (hplStep X))) := by
      intro x z; simp only [hplInvAux, linAdd, linId, evalZ_append, evalZ, Int.add_zero]
    rw [linComp_congr_left hunf (hplStep X), linComp_congr_right (hplStep X) hunf,
      linComp_add_left, linComp_add_right, linAdd, linAdd, evalZ_append, evalZ_append,
      linComp_id_left, linComp_id_right]
    congr 1
    rw [← linComp_assoc, linComp_congr_left ih (hplStep X), linComp_assoc]

private theorem hplInv_comm_step (X : ReducedSSet) :
    LinEq (linComp (hplInv X) (hplStep X)) (linComp (hplStep X) (hplInv X)) := by
  intro w y
  have hL : evalZ (linComp (hplInv X) (hplStep X) w) y =
      evalZ (linComp (hplInvAux X (barPhi X w)) (hplStep X) w) y := by
    rw [evalZ_linComp, evalZ_linComp]
    apply sumZ_congr; intro p hp
    have hlt := hplStep_phi X w p hp
    rw [hplInvAux_eq X (barPhi X w) p.2 (by omega)]
    rfl
  rw [hL, hplInvAux_comm_step X (barPhi X w) w y]
  rfl

private theorem onePlus_comp_hplInv (X : ReducedSSet) :
    LinEq (linComp (onePlusH0Delta X) (hplInv X)) linId := by
  intro w y
  rw [onePlusH0Delta, linComp_add_left, linAdd, evalZ_append, linComp_id_left]
  have hneg : evalZ (linComp (hplStep X) (hplInv X) w) y =
      - evalZ (linComp (linComp (barH0 X) (barDelta X)) (hplInv X) w) y := by
    rw [hplStep, linComp_neg_left, evalZ_linNeg]
  have hunf : evalZ (hplInv X w) y =
      evalZ (linId w) y + evalZ (linComp (hplInv X) (hplStep X) w) y := by
    have h := congrArg (fun l => evalZ l y) (hplInv_unfold X w)
    simpa [linId, evalZ] using h
  rw [hunf, hplInv_comm_step X w y, hneg]; omega

private def barHPLHomotopy (X : ReducedSSet) :
    LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X)) :=
  linComp (hplInv X) (barH0 X)

private theorem barH0_len_ge2 (X : ReducedSSet) (w : NEWord (CobarWord X))
    (p : Int × NEWord (CobarWord X)) (hp : p ∈ barH0 X w) : 2 ≤ neWordLen p.2 := by
  cases w with
  | single u =>
    cases u with
    | single _ => cases hp
    | cons _ _ => simp only [barH0, List.mem_singleton] at hp; subst hp; simp [neWordLen]
  | cons u rest =>
    cases u with
    | single _ => cases hp
    | cons _ _ =>
      simp only [barH0, List.mem_singleton] at hp; subst hp
      have hpos : 1 ≤ neWordLen rest := by cases rest <;> simp only [neWordLen] <;> omega
      simp only [neWordLen]; omega

private theorem barDelta_len_eq (X : ReducedSSet) (w : NEWord (CobarWord X))
    (p : Int × NEWord (CobarWord X)) (hp : p ∈ barDelta X w) : neWordLen p.2 = neWordLen w := by
  induction w generalizing p with
  | single u =>
    simp only [barDelta_single, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩; rfl
  | cons u r ih =>
    rw [barDelta_cons, List.mem_append, List.mem_map, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨q, hq, rfl⟩
    · rfl
    · have := ih q hq; simp only [neWordLen, this]

private theorem hplInvAux_len_ge2 (X : ReducedSSet) :
    ∀ (k : Nat) (w : NEWord (CobarWord X)) (p : Int × NEWord (CobarWord X)),
      2 ≤ neWordLen w → p ∈ hplInvAux X k w → 2 ≤ neWordLen p.2
  | 0, w, p, hw, hp => by
    simp only [hplInvAux, List.mem_singleton] at hp; subst hp; exact hw
  | k + 1, w, p, hw, hp => by
    simp only [hplInvAux, List.mem_cons, linComp, List.mem_flatMap, scaleZ, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, r, hr, rfl⟩
    · exact hw
    · simp only [hplStep, linNeg, scaleZ, linComp, List.mem_map, List.mem_flatMap] at hq
      rcases hq with ⟨_, ⟨t, _, u, hu, rfl⟩, rfl⟩
      have hq2 := barH0_len_ge2 X t.2 u hu
      exact hplInvAux_len_ge2 X k u.2 r hq2 hr

private theorem barRetract_comp_delta_H (X : ReducedSSet) :
    LinEq (linComp (barCobarRetract X) (linComp (barDelta X) (barHPLHomotopy X))) linZero := by
  intro w y
  rw [evalZ_linComp]
  simp only [linZero, evalZ]
  rw [sumZ_congr (g := fun _ => 0)]
  · exact sumZ_map_zero _
  · intro p hp
    simp only [linComp, barHPLHomotopy, List.mem_flatMap, scaleZ, List.mem_map] at hp
    rcases hp with ⟨q, ⟨r, hr, t, ht, rfl⟩, u, hu, rfl⟩
    have hr2 := barH0_len_ge2 X w r hr
    have ht2 := hplInvAux_len_ge2 X (barPhi X r.2) r.2 t hr2 ht
    have hu2 := barDelta_len_eq X t.2 u hu
    rcases hu' : u.2 with a | ⟨a, rest⟩
    · rw [hu'] at hu2; simp only [neWordLen] at hu2; omega
    · simp [barCobarRetract, evalZ]

private theorem barHPL_homotopy_eq (X : ReducedSSet) :
    LinEq (linAdd (linComp (barCobarUnit X) (barCobarRetract X))
                  (linAdd (linComp (barCobarDiff X) (barHPLHomotopy X))
                          (linComp (barHPLHomotopy X) (barCobarDiff X))))
          linId := by
  -- Show (1 + h0 δ) ∘ LHS = 1 + h0 δ, then compose on the left with A = hplInv X
  let LHS := linAdd (linComp (barCobarUnit X) (barCobarRetract X))
               (linAdd (linComp (barCobarDiff X) (barHPLHomotopy X))
                       (linComp (barHPLHomotopy X) (barCobarDiff X)))
  have hstep1 : LinEq (linComp (onePlusH0Delta X)
      (linComp (barCobarUnit X) (barCobarRetract X)))
      (linComp (barIota0 X) (barCobarRetract X)) := by
    intro w y
    rw [← linComp_assoc, linComp_congr_left (onePlusH0Delta_comp_unit X) (barCobarRetract X)]
  have hstep2 : LinEq (linComp (onePlusH0Delta X)
      (linComp (barHPLHomotopy X) (barCobarDiff X)))
      (linAdd (linComp (barH0 X) (barD0 X)) (linComp (barH0 X) (barDelta X))) := by
    intro w y
    have h1 : LinEq (linComp (onePlusH0Delta X) (barHPLHomotopy X)) (barH0 X) := by
      intro x z
      rw [barHPLHomotopy, ← linComp_assoc, linComp_congr_left (onePlus_comp_hplInv X) (barH0 X),
        linComp_id_left]
    rw [← linComp_assoc, linComp_congr_left h1 (barCobarDiff X),
      linComp_congr_right (barH0 X) (barCobarDiff_eq_add X), linComp_add_right]
  have hstep3 : LinEq (linComp (onePlusH0Delta X)
      (linComp (barCobarDiff X) (barHPLHomotopy X)))
      (linComp (barD0 X) (barH0 X)) := by
    intro w y
    rw [onePlusH0Delta, linComp_add_left, linAdd, evalZ_append, linComp_id_left,
      linComp_congr_left (barCobarDiff_eq_add X) (barHPLHomotopy X),
      linComp_add_left, linAdd, evalZ_append]
    have hdel : evalZ (linComp (linComp (barH0 X) (barDelta X))
        (linComp (barCobarDiff X) (barHPLHomotopy X)) w) y =
        - evalZ (linComp (linComp (barH0 X) (barD0 X))
          (linComp (barDelta X) (barHPLHomotopy X)) w) y := by
      have ha : LinEq (linComp (barDelta X) (linComp (barCobarDiff X) (barHPLHomotopy X)))
          (linNeg (linComp (barD0 X) (linComp (barDelta X) (barHPLHomotopy X)))) := by
        intro x z
        rw [← linComp_assoc, linComp_congr_left (barDelta_comp_barCobarDiff X) (barHPLHomotopy X),
          linComp_neg_left, evalZ_linNeg, evalZ_linNeg, linComp_assoc]
      rw [linComp_assoc (barH0 X) (barDelta X), linComp_congr_right (barH0 X) ha,
        linComp_neg_right, evalZ_linNeg, ← linComp_assoc (barH0 X) (barD0 X)]
    have hcon : evalZ (linComp (barDelta X) (barHPLHomotopy X) w) y -
        evalZ (linComp (linComp (barH0 X) (barD0 X))
          (linComp (barDelta X) (barHPLHomotopy X)) w) y =
        evalZ (linComp (linComp (barD0 X) (barH0 X))
          (linComp (barDelta X) (barHPLHomotopy X)) w) y := by
      have hc := linComp_congr_left (barH0_contract X)
        (linComp (barDelta X) (barHPLHomotopy X)) w y
      rw [linComp_add_left, linComp_add_left, linAdd, linAdd, evalZ_append, evalZ_append,
        linComp_id_left, linComp_neg_left, evalZ_linNeg,
        linComp_assoc (barIota0 X) (barCobarRetract X),
        linComp_congr_right (barIota0 X) (barRetract_comp_delta_H X),
        linComp_zero_right] at hc
      simp only [linZero, evalZ] at hc
      omega
    have hmerge : evalZ (linComp (barD0 X) (barHPLHomotopy X) w) y +
        evalZ (linComp (linComp (barD0 X) (barH0 X))
          (linComp (barDelta X) (barHPLHomotopy X)) w) y =
        evalZ (linComp (barD0 X) (barH0 X) w) y := by
      have h1 : evalZ (linComp (barD0 X) (linComp (onePlusH0Delta X) (barHPLHomotopy X)) w) y =
          evalZ (linComp (barD0 X) (barH0 X) w) y := by
        have hoh : LinEq (linComp (onePlusH0Delta X) (barHPLHomotopy X)) (barH0 X) := by
          intro x z
          rw [barHPLHomotopy, ← linComp_assoc, linComp_congr_left (onePlus_comp_hplInv X) (barH0 X),
            linComp_id_left]
        exact linComp_congr_right (barD0 X) hoh w y
      have h2 : LinEq (linComp (onePlusH0Delta X) (barHPLHomotopy X))
          (linAdd (barHPLHomotopy X)
            (linComp (barH0 X) (linComp (barDelta X) (barHPLHomotopy X)))) := by
        intro x z
        rw [onePlusH0Delta, linComp_add_left, linAdd, linAdd, evalZ_append, evalZ_append,
          linComp_id_left, linComp_assoc (barH0 X) (barDelta X)]
      rw [linComp_congr_right (barD0 X) h2, linComp_add_right, linAdd, evalZ_append,
        ← linComp_assoc (barD0 X) (barH0 X)] at h1
      exact h1
    rw [hdel]; omega
  have hmain : LinEq (linComp (onePlusH0Delta X) LHS) (onePlusH0Delta X) := by
    intro w y
    dsimp only [LHS]
    rw [linComp_add_right, linAdd, evalZ_append, linComp_add_right, linAdd, evalZ_append,
      hstep1 w y, hstep3 w y, hstep2 w y, linAdd, evalZ_append,
      onePlusH0Delta, linAdd, evalZ_append]
    have hc := barH0_contract X w y
    simp only [linAdd, evalZ_append, evalZ_linNeg] at hc
    omega
  intro w y
  have hfin := linComp_congr_right (hplInv X) hmain w y
  rw [← linComp_assoc, linComp_congr_left (hplInv_comp_onePlus X) LHS, linComp_id_left,
    hplInv_comp_onePlus X] at hfin
  exact hfin

/-! ## Section 6: Concrete Geometric Verification on `S^2` and `S^2 × S^2`, and `OMA.solution` -/

private theorem part3_concrete :
    (∀ y, evalZ (sBoundary sphere2SSet s2Cell2) y = 0) ∧
    (∀ p, evalZ (awCoprod sphere2SSet s2Cell2) p = 0) ∧
    evalZ (awCoprod s2ProdS2SSet s2ProdS2Cell4) (s2LeftCell2, s2RightCell2) = 1 ∧
    evalZ (barCobarUnit s2ProdS2SSet s2ProdS2Cell4)
      (NEWord.cons (NEWord.single s2LeftCell2)
        (NEWord.single (NEWord.single s2RightCell2))) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    have hnil : sBoundary sphere2SSet s2Cell2 = [] := by decide
    rw [hnil]; rfl
  · intro p
    have hnil : awCoprod sphere2SSet s2Cell2 = [] := by decide
    rw [hnil]; rfl
  · decide
  · rw [evalZ_barCobarUnit_cons]
    have hrew : sumZ ((awCoprod s2ProdS2SSet s2ProdS2Cell4).map fun p =>
        if NEWord.single p.2.1 = NEWord.single s2LeftCell2 then
          p.1 * evalZ (barCobarUnit s2ProdS2SSet p.2.2) (NEWord.single (NEWord.single s2RightCell2))
        else 0) =
        evalZ (awCoprod s2ProdS2SSet s2ProdS2Cell4) (s2LeftCell2, s2RightCell2) := by
      induction (awCoprod s2ProdS2SSet s2ProdS2Cell4) with
      | nil => rfl
      | cons p ps ih =>
        rcases p with ⟨c, x1, x2⟩
        rw [List.map_cons, sumZ, evalZ, ih]
        simp only [evalZ_barCobarUnit_single, NEWord.single.injEq, Prod.mk.injEq]
        by_cases h1 : x1 = s2LeftCell2 <;> by_cases h2 : x2 = s2RightCell2 <;> simp [h1, h2]
    rw [hrew]
    decide

end OMA.P_mo_360628

theorem OMA.solution : type_of% @OMA.S_mo_360628.main :=
  ⟨OMA.P_mo_360628.part1_bar_coderiv,
   fun X => ⟨OMA.P_mo_360628.sBoundary_sq X,
             OMA.P_mo_360628.awCoprod_coassoc X,
             OMA.P_mo_360628.awCoprod_leibniz X,
             OMA.P_mo_360628.cobarAInfOps_isStasheff X,
             OMA.P_mo_360628.barCobarUnit_chainMap X,
             OMA.P_mo_360628.barCobarUnit_coalgebra X,
             ⟨OMA.P_mo_360628.barHPLHomotopy X,
              OMA.P_mo_360628.barCobarRetract_comp_unit X,
              OMA.P_mo_360628.barHPL_homotopy_eq X⟩⟩,
   OMA.P_mo_360628.part3_concrete⟩
