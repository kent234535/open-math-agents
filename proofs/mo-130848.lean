import OMAStatements.S_mo_130848

/-!
# Proof of MathOverflow 130848: Minimal Models of $A_\infty$-Structures and Direct Homomorphisms

This proof is 100% constructive (`[propext, Quot.sound]`, zero `Classical.choice`) and
uses zero extra imports beyond `OMAStatements.S_mo_130848`.

Structure:
- Section 1: `GrVec`, `GrLin`, and finite vector sums (`vecSum`).
- Section 2: `TriMap` algebra (`triComp` associativity, units, distributivity, diagonal collapse).
- Section 3: Triangular invertibility (by structural recursion on gap `d = n - j`) and
  all-arity $A_\infty$-Invertibility (Parts 1 & 2).
- Section 4: Basic Perturbation Lemma (BPL / Kontsevich–Soibelman minimal model) and
  direct $A_\infty$-isomorphism with Kadeishvili's minimal model (Part 3).
- Section 5: Explicit non-formal witness ($m_2 = 0$, $m_3(1) = -1 \neq 0$) over every field `k` (Part 4).
- Section 6: `OMA.solution`.
-/

namespace OMA.P_mo_130848

open OMA.S_mo_130848

/-! ## Section 1: Graded Vector Spaces, Linear Maps, and Finite Sums -/

private theorem field_one_ne_zero {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne k
  apply hxy
  calc x = 1 * x := (one_mul x).symm
       _ = 0 * x := by rw [h]
       _ = 0 := zero_mul x
       _ = 0 * y := (zero_mul y).symm
       _ = 1 * y := by rw [h]
       _ = y := one_mul y

private theorem grVec_add_neg_cancel {k : Type} [Field k] (V : GrVec k) (x : V.carrier) :
    V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.neg_add_cancel]

private theorem grVec_eq_neg_of_add_eq_zero {k : Type} [Field k] (V : GrVec k)
    {x y : V.carrier} (h : V.add x y = V.zero) : x = V.neg y := by
  calc x = V.add x V.zero := (V.add_zero x).symm
       _ = V.add x (V.add y (V.neg y)) := by rw [grVec_add_neg_cancel]
       _ = V.add (V.add x y) (V.neg y) := (V.add_assoc x y (V.neg y)).symm
       _ = V.add V.zero (V.neg y) := by rw [h]
       _ = V.neg y := V.zero_add (V.neg y)

private theorem grVec_neg_zero {k : Type} [Field k] (V : GrVec k) :
    V.neg V.zero = V.zero :=
  (grVec_eq_neg_of_add_eq_zero V (V.zero_add V.zero)).symm

private theorem grVec_neg_add {k : Type} [Field k] (V : GrVec k) (x y : V.carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  symm
  apply grVec_eq_neg_of_add_eq_zero
  rw [V.add_assoc, ← V.add_assoc (V.neg y) x y, V.add_comm (V.neg y) x,
      V.add_assoc x (V.neg y) y, V.neg_add_cancel, V.add_zero, V.neg_add_cancel]

private theorem grVec_smul_neg {k : Type} [Field k] (V : GrVec k) (c : k) (x : V.carrier) :
    V.smul c (V.neg x) = V.neg (V.smul c x) := by
  apply grVec_eq_neg_of_add_eq_zero
  rw [← V.smul_add, V.neg_add_cancel, V.smul_zero_right]

private theorem grLin_map_neg {k : Type} [Field k] {V W : GrVec k} {d : Int}
    (f : GrLin V W d) (x : V.carrier) : f.fn (V.neg x) = W.neg (f.fn x) := by
  apply grVec_eq_neg_of_add_eq_zero
  rw [← f.map_add, V.neg_add_cancel, f.map_zero]

private def grLinNeg {k : Type} [Field k] {V W : GrVec k} {d : Int}
    (f : GrLin V W d) : GrLin V W d where
  fn := fun x => W.neg (f.fn x)
  map_zero := by rw [f.map_zero, grVec_neg_zero]
  map_add := fun x y => by rw [f.map_add, grVec_neg_add]
  map_smul := fun c x => by rw [f.map_smul, grVec_smul_neg]
  map_hom := fun n x hx => W.isHom_neg (n + d) _ (f.map_hom n x hx)

private def grLinCast {k : Type} [Field k] {V W : GrVec k} {d₁ d₂ : Int}
    (h : d₁ = d₂) (f : GrLin V W d₁) : GrLin V W d₂ where
  fn := f.fn
  map_zero := f.map_zero
  map_add := f.map_add
  map_smul := f.map_smul
  map_hom := fun n x hx => by rw [← h]; exact f.map_hom n x hx

private def vecSum {k : Type} [Field k] (V : GrVec k) : Nat → (Nat → V.carrier) → V.carrier
  | 0, _ => V.zero
  | m + 1, f => V.add (vecSum V m f) (f m)

private theorem grLinSum_fn {k : Type} [Field k] {V W : GrVec k} {d : Int}
    (m : Nat) (f : Nat → GrLin V W d) (x : V.carrier) :
    (grLinSum m f).fn x = vecSum W m (fun i => (f i).fn x) := by
  induction m with
  | zero => rfl
  | succ r ih =>
    dsimp [grLinSum, grLinAdd, vecSum]
    rw [ih]

private theorem vecSum_congr {k : Type} [Field k] (V : GrVec k) (m : Nat)
    (f g : Nat → V.carrier) (h : ∀ i, i < m → f i = g i) :
    vecSum V m f = vecSum V m g := by
  induction m with
  | zero => rfl
  | succ r ih =>
    dsimp [vecSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h r (Nat.lt_succ_self r)]

private theorem vecSum_zero {k : Type} [Field k] (V : GrVec k) (m : Nat)
    (f : Nat → V.carrier) (h : ∀ i, i < m → f i = V.zero) :
    vecSum V m f = V.zero := by
  induction m with
  | zero => rfl
  | succ r ih =>
    dsimp [vecSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h r (Nat.lt_succ_self r), V.add_zero]

private theorem vecSum_add {k : Type} [Field k] (V : GrVec k) (m : Nat)
    (f g : Nat → V.carrier) :
    vecSum V m (fun i => V.add (f i) (g i)) = V.add (vecSum V m f) (vecSum V m g) := by
  induction m with
  | zero => dsimp [vecSum]; exact (V.zero_add V.zero).symm
  | succ r ih =>
    dsimp [vecSum]
    rw [ih, V.add_assoc, ← V.add_assoc (vecSum V r g), V.add_comm (vecSum V r g) (f r),
        V.add_assoc (f r), ← V.add_assoc]

private theorem vecSum_neg {k : Type} [Field k] (V : GrVec k) (m : Nat)
    (f : Nat → V.carrier) :
    vecSum V m (fun i => V.neg (f i)) = V.neg (vecSum V m f) := by
  induction m with
  | zero => dsimp [vecSum]; exact (grVec_neg_zero V).symm
  | succ r ih =>
    dsimp [vecSum]
    rw [ih, grVec_neg_add]

private theorem vecSum_map {k : Type} [Field k] {V W : GrVec k} {d : Int}
    (g : GrLin V W d) (m : Nat) (f : Nat → V.carrier) :
    g.fn (vecSum V m f) = vecSum W m (fun i => g.fn (f i)) := by
  induction m with
  | zero => dsimp [vecSum]; exact g.map_zero
  | succ r ih =>
    dsimp [vecSum]
    rw [g.map_add, ih]

private theorem vecSum_eq_single {k : Type} [Field k] (V : GrVec k) (m j : Nat)
    (f : Nat → V.carrier) (hj : j < m) (h0 : ∀ i, i < m → i ≠ j → f i = V.zero) :
    vecSum V m f = f j := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ r ih =>
    dsimp [vecSum]
    by_cases hr : r = j
    · subst hr
      rw [vecSum_zero V r f (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), V.zero_add]
    · have hjr : j < r := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun h => hr h.symm)
      rw [ih hjr (fun i hi => h0 i (Nat.lt_succ_of_lt hi)),
          h0 r (Nat.lt_succ_self r) hr, V.add_zero]

private theorem vecSum_swap {k : Type} [Field k] (V : GrVec k) (m n : Nat)
    (f : Nat → Nat → V.carrier) :
    vecSum V m (fun i => vecSum V n (fun j => f i j)) =
    vecSum V n (fun j => vecSum V m (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp [vecSum]
    exact (vecSum_zero V n _ (fun _ _ => rfl)).symm
  | succ r ih =>
    dsimp [vecSum]
    rw [ih, ← vecSum_add]

private theorem vecSum_extend {k : Type} [Field k] (V : GrVec k) (m d : Nat)
    (f : Nat → V.carrier) (h : ∀ i, m ≤ i → f i = V.zero) :
    vecSum V (m + d) f = vecSum V m f := by
  induction d with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ]
    dsimp [vecSum]
    rw [ih, h (m + r) (Nat.le_add_right m r), V.add_zero]

private theorem vecSum_succ_shift {k : Type} [Field k] (V : GrVec k) (m : Nat)
    (f : Nat → V.carrier) :
    vecSum V (m + 1) f = V.add (f 0) (vecSum V m (fun i => f (i + 1))) := by
  induction m with
  | zero => dsimp [vecSum]; rw [V.zero_add, V.add_zero]
  | succ r ih =>
    change V.add (vecSum V (r + 1) f) (f (r + 1)) =
      V.add (f 0) (V.add (vecSum V r (fun i => f (i + 1))) (f (r + 1)))
    rw [ih, V.add_assoc]

/-! ## Section 2: Lower-Triangular Operator Algebra (`TriMap`) -/

private def triNeg {k : Type} [Field k] {X Y : LenGrVec k} {d : Int}
    (F : TriMap X Y d) : TriMap X Y d where
  block := fun j n h => grLinNeg (F.block j n h)

private def triCast {k : Type} [Field k] {X Y : LenGrVec k} {d₁ d₂ : Int}
    (h : d₁ = d₂) (F : TriMap X Y d₁) : TriMap X Y d₂ where
  block := fun j n hjn => grLinCast h (F.block j n hjn)

private theorem triEq_refl {k : Type} [Field k] {X Y : LenGrVec k} {d : Int}
    (F : TriMap X Y d) : TriEq F F :=
  fun _ _ _ _ => rfl

private theorem triEq_symm {k : Type} [Field k] {X Y : LenGrVec k} {d₁ d₂ : Int}
    {F : TriMap X Y d₁} {G : TriMap X Y d₂} (h : TriEq F G) : TriEq G F :=
  fun j n hjn x => (h j n hjn x).symm

private theorem triEq_trans {k : Type} [Field k] {X Y : LenGrVec k} {d₁ d₂ d₃ : Int}
    {F : TriMap X Y d₁} {G : TriMap X Y d₂} {H : TriMap X Y d₃}
    (h1 : TriEq F G) (h2 : TriEq G H) : TriEq F H :=
  fun j n hjn x => (h1 j n hjn x).trans (h2 j n hjn x)

private theorem triEq_cast {k : Type} [Field k] {X Y : LenGrVec k} {d₁ d₂ : Int}
    (h : d₁ = d₂) (F : TriMap X Y d₁) : TriEq (triCast h F) F :=
  fun _ _ _ _ => rfl

private theorem triEq_add_congr {k : Type} [Field k] {X Y : LenGrVec k} {d₁ d₂ : Int}
    {F₁ G₁ : TriMap X Y d₁} {F₂ G₂ : TriMap X Y d₂}
    (hF : TriEq F₁ F₂) (hG : TriEq G₁ G₂) : TriEq (triAdd F₁ G₁) (triAdd F₂ G₂) :=
  fun j n hjn x => by
    dsimp [triAdd, grLinAdd]
    rw [hF j n hjn x, hG j n hjn x]

private theorem triComp_fn {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F : TriMap X Y d₁) (j n : Nat) (hjn : j ≤ n) (x : (X n).carrier) :
    ((triComp G F).block j n hjn).fn x =
      vecSum (Z j) (n - j + 1) (fun m =>
        if hm : j + m ≤ n then
          (G.block j (j + m) (Nat.le_add_right j m)).fn ((F.block (j + m) n hm).fn x)
        else
          (Z j).zero) := by
  dsimp [triComp]
  rw [grLinSum_fn]
  apply vecSum_congr; intro m _
  split <;> rfl

private theorem triEq_comp_congr {k : Type} [Field k] {X Y Z : LenGrVec k}
    {d₁ d₂ d₁' d₂' : Int}
    {G : TriMap Y Z d₂} {G' : TriMap Y Z d₂'}
    {F : TriMap X Y d₁} {F' : TriMap X Y d₁'}
    (hG : TriEq G G') (hF : TriEq F F') :
    TriEq (triComp G F) (triComp G' F') := by
  intro j n hjn x
  rw [triComp_fn, triComp_fn]
  apply vecSum_congr; intro m _
  split
  · rw [hF _ _ _ x, hG]
  · rfl

private theorem triComp_zero_left {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (F : TriMap X Y d₁) : TriEq (triComp (triZero Y Z d₂) F) (triZero X Z (d₁ + d₂)) := by
  intro j n hjn x
  rw [triComp_fn]
  exact vecSum_zero (Z j) _ _ (fun m _ => by split <;> rfl)

private theorem triComp_zero_right {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) : TriEq (triComp G (triZero X Y d₁)) (triZero X Z (d₁ + d₂)) := by
  intro j n hjn x
  rw [triComp_fn]
  apply vecSum_zero; intro m _
  split
  · exact (G.block j (j + m) _).map_zero
  · rfl

private theorem triComp_add_left {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G₁ G₂ : TriMap Y Z d₂) (F : TriMap X Y d₁) :
    TriEq (triComp (triAdd G₁ G₂) F) (triAdd (triComp G₁ F) (triComp G₂ F)) := by
  intro j n hjn x
  dsimp [triAdd, grLinAdd]
  rw [triComp_fn, triComp_fn, triComp_fn, ← vecSum_add]
  apply vecSum_congr; intro m _
  split
  · rfl
  · exact ((Z j).zero_add (Z j).zero).symm

private theorem triComp_add_right {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F₁ F₂ : TriMap X Y d₁) :
    TriEq (triComp G (triAdd F₁ F₂)) (triAdd (triComp G F₁) (triComp G F₂)) := by
  intro j n hjn x
  dsimp [triAdd, grLinAdd]
  rw [triComp_fn, triComp_fn, triComp_fn, ← vecSum_add]
  apply vecSum_congr; intro m _
  split
  · exact (G.block j (j + m) _).map_add _ _
  · exact ((Z j).zero_add (Z j).zero).symm

private theorem triComp_neg_left {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F : TriMap X Y d₁) :
    TriEq (triComp (triNeg G) F) (triNeg (triComp G F)) := by
  intro j n hjn x
  dsimp [triNeg, grLinNeg]
  rw [triComp_fn, triComp_fn, ← vecSum_neg]
  apply vecSum_congr; intro m _
  split
  · rfl
  · exact (grVec_neg_zero (Z j)).symm

private theorem triComp_neg_right {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F : TriMap X Y d₁) :
    TriEq (triComp G (triNeg F)) (triNeg (triComp G F)) := by
  intro j n hjn x
  dsimp [triNeg, grLinNeg]
  rw [triComp_fn, triComp_fn, ← vecSum_neg]
  apply vecSum_congr; intro m _
  split
  · exact grLin_map_neg (G.block j (j + m) _) _
  · exact (grVec_neg_zero (Z j)).symm

private theorem triDiag_block_eq {k : Type} [Field k] {X Y : LenGrVec k} {d : Int}
    (f : ∀ n, GrLin (X n) (Y n) d) (j : Nat) (h : j ≤ j) (x : (X j).carrier) :
    ((triDiag f).block j j h).fn x = (f j).fn x := by
  dsimp [triDiag]
  rw [if_pos rfl]

private theorem triDiag_block_ne {k : Type} [Field k] {X Y : LenGrVec k} {d : Int}
    (f : ∀ n, GrLin (X n) (Y n) d) {j n : Nat} (h : j ≤ n) (hne : j ≠ n) (x : (X n).carrier) :
    ((triDiag f).block j n h).fn x = (Y j).zero := by
  dsimp [triDiag]
  rw [dif_neg hne]; rfl

private theorem triComp_diag_left {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (g : ∀ n, GrLin (Y n) (Z n) d₂) (F : TriMap X Y d₁) (j n : Nat) (hjn : j ≤ n)
    (x : (X n).carrier) :
    ((triComp (triDiag g) F).block j n hjn).fn x = (g j).fn ((F.block j n hjn).fn x) := by
  rw [triComp_fn]
  rw [vecSum_eq_single (Z j) (n - j + 1) 0 _ (Nat.zero_lt_succ _) (fun m _ hm => by
    split
    · next hle =>
      have hne : j ≠ j + m := by
        intro heq
        have : m = 0 := Nat.add_left_cancel (heq.symm.trans (Nat.add_zero j).symm)
        exact hm this
      exact triDiag_block_ne g _ hne _
    · rfl)]
  rw [dif_pos (by rw [Nat.add_zero]; exact hjn)]
  exact triDiag_block_eq g j _ _

private theorem triComp_diag_right {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (f : ∀ n, GrLin (X n) (Y n) d₁) (j n : Nat) (hjn : j ≤ n)
    (x : (X n).carrier) :
    ((triComp G (triDiag f)).block j n hjn).fn x = (G.block j n hjn).fn ((f n).fn x) := by
  rw [triComp_fn]
  rw [vecSum_eq_single (Z j) (n - j + 1) (n - j) _ (Nat.lt_succ_self _) (fun m hm hne => by
    split
    · next hle =>
      have hne' : j + m ≠ n := by
        intro heq
        apply hne
        have h1 : j + m = j + (n - j) := heq.trans (Nat.add_sub_of_le hjn).symm
        exact Nat.add_left_cancel h1
      rw [triDiag_block_ne f hle hne' x, (G.block j (j + m) _).map_zero]
    · rfl)]
  have hjn_eq : j + (n - j) = n := Nat.add_sub_of_le hjn
  rw [dif_pos (Nat.le_of_eq hjn_eq)]
  have hcast : ∀ (m : Nat) (hm : m = n) (hjm : j ≤ m) (hmn : m ≤ n),
      (G.block j m hjm).fn (((triDiag f).block m n hmn).fn x) = (G.block j n hjn).fn ((f n).fn x) := by
    intro m hm hjm hmn
    subst hm
    rw [triDiag_block_eq f m hmn x]
  exact hcast (j + (n - j)) hjn_eq _ _

private theorem triId_eq_triDiag {k : Type} [Field k] (X : LenGrVec k) :
    TriEq (triId X) (triDiag (fun n => grLinId (X n))) :=
  fun _ _ _ _ => rfl

private theorem triComp_id_left {k : Type} [Field k] {X Y : LenGrVec k} {d : Int}
    (F : TriMap X Y d) : TriEq (triComp (triId Y) F) F := by
  intro j n hjn x
  rw [triEq_comp_congr (triId_eq_triDiag Y) (triEq_refl F) j n hjn x,
      triComp_diag_left]
  rfl

private theorem triComp_id_right {k : Type} [Field k] {X Y : LenGrVec k} {d : Int}
    (F : TriMap X Y d) : TriEq (triComp F (triId X)) F := by
  intro j n hjn x
  rw [triEq_comp_congr (triEq_refl F) (triId_eq_triDiag X) j n hjn x,
      triComp_diag_right]
  rfl

private theorem triComp_diag_diag {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (g : ∀ n, GrLin (Y n) (Z n) d₂) (f : ∀ n, GrLin (X n) (Y n) d₁) :
    TriEq (triComp (triDiag g) (triDiag f)) (triDiag (fun n => grLinComp (g n) (f n))) := by
  intro j n hjn x
  rw [triComp_diag_left]
  by_cases h : j = n
  · subst h
    rw [triDiag_block_eq f j hjn x, triDiag_block_eq (fun n => grLinComp (g n) (f n)) j hjn x]
    rfl
  · rw [triDiag_block_ne f hjn h x, (g j).map_zero, triDiag_block_ne _ hjn h x]

private theorem triComp_block_diag {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F : TriMap X Y d₁) (n : Nat) (x : (X n).carrier) :
    ((triComp G F).block n n (Nat.le_refl n)).fn x =
      (G.block n n (Nat.le_refl n)).fn ((F.block n n (Nat.le_refl n)).fn x) := by
  rw [triComp_fn]
  rw [Nat.sub_self]
  dsimp [vecSum]
  rw [(Z n).zero_add, dif_pos (Nat.le_refl n)]

private theorem triComp_assoc {k : Type} [Field k] {W X Y Z : LenGrVec k} {d₁ d₂ d₃ : Int}
    (H : TriMap Y Z d₃) (G : TriMap X Y d₂) (F : TriMap W X d₁) :
    TriEq (triComp (triComp H G) F) (triComp H (triComp G F)) := by
  intro j n hjn x
  rw [triComp_fn, triComp_fn]
  -- Expand LHS: `∑_{m ≤ n-j} (∑_{r ≤ m} H_{j, j+r} (G_{j+r, j+m} (F_{j+m, n} x)))`
  let term : Nat → Nat → (Z j).carrier := fun r m =>
    if hrm : r ≤ m then
      if hmn : j + m ≤ n then
        (H.block j (j + r) (Nat.le_add_right j r)).fn
          ((G.block (j + r) (j + m) (Nat.add_le_add_left hrm j)).fn
            ((F.block (j + m) n hmn).fn x))
      else (Z j).zero
    else (Z j).zero
  have hLHS :
      vecSum (Z j) (n - j + 1) (fun m =>
        if hm : j + m ≤ n then
          ((triComp H G).block j (j + m) (Nat.le_add_right j m)).fn ((F.block (j + m) n hm).fn x)
        else (Z j).zero) =
      vecSum (Z j) (n - j + 1) (fun m => vecSum (Z j) (n - j + 1) (fun r => term r m)) := by
    apply vecSum_congr; intro m hm
    have hmn : j + m ≤ n := by
      have hmle : m ≤ n - j := Nat.le_of_lt_succ hm
      exact Nat.le_trans (Nat.add_le_add_left hmle j) (Nat.le_of_eq (Nat.add_sub_of_le hjn))
    rw [dif_pos hmn, triComp_fn]
    have hsub : j + m - j = m := Nat.add_sub_cancel_left j m
    have hsp : n - j + 1 = (m + 1) + (n - j - m) := by
      have hmle : m ≤ n - j := Nat.le_of_lt_succ hm
      rw [Nat.add_comm m 1, Nat.add_assoc, Nat.add_sub_of_le hmle, Nat.add_comm]
    rw [hsub, hsp, vecSum_extend (Z j) (m + 1) (n - j - m) _ (fun r hr => by
      dsimp [term]; rw [dif_neg (Nat.not_le_of_gt hr)])]
    apply vecSum_congr; intro r hr
    have hrm : r ≤ m := Nat.le_of_lt_succ hr
    have hjrm : j + r ≤ j + m := Nat.add_le_add_left hrm j
    rw [dif_pos hjrm]
    dsimp [term]
    rw [dif_pos hrm, dif_pos hmn]
  -- Expand RHS: `∑_{r ≤ n-j} (∑_{t ≤ n-j-r} H_{j, j+r} (G_{j+r, j+r+t} (F_{j+r+t, n} x)))`
  have hRHS :
      vecSum (Z j) (n - j + 1) (fun r =>
        if hr : j + r ≤ n then
          (H.block j (j + r) (Nat.le_add_right j r)).fn (((triComp G F).block (j + r) n hr).fn x)
        else (Z j).zero) =
      vecSum (Z j) (n - j + 1) (fun r => vecSum (Z j) (n - j + 1) (fun m => term r m)) := by
    apply vecSum_congr; intro r hr
    have hrn : j + r ≤ n := by
      have hrle : r ≤ n - j := Nat.le_of_lt_succ hr
      exact Nat.le_trans (Nat.add_le_add_left hrle j) (Nat.le_of_eq (Nat.add_sub_of_le hjn))
    rw [dif_pos hrn, triComp_fn, vecSum_map]
    -- Show `vecSum (n - (j+r) + 1) (fun t => ...) = vecSum (n - j + 1) (fun m => term r m)`
    have hshift : ∀ s, vecSum (Z j) s (fun m => term r m) =
        if r < s then vecSum (Z j) (s - r) (fun t => term r (r + t)) else (Z j).zero := by
      intro s
      induction s with
      | zero => rw [if_neg (Nat.not_lt_zero _)]; rfl
      | succ u ih =>
        dsimp [vecSum]; rw [ih]
        by_cases hru : r < u
        · have hsub : u + 1 - r = (u - r) + 1 := Nat.succ_sub (Nat.le_of_lt hru)
          rw [if_pos hru, if_pos (Nat.lt_succ_of_lt hru), hsub]
          dsimp [vecSum]
          rw [Nat.add_sub_of_le (Nat.le_of_lt hru)]
        · by_cases heq : r = u
          · subst heq
            rw [if_neg (Nat.lt_irrefl r), (Z j).zero_add, if_pos (Nat.lt_succ_self r)]
            have hsub1 : r + 1 - r = 1 := by rw [Nat.add_comm, Nat.add_sub_cancel]
            rw [hsub1]; dsimp [vecSum]; rw [(Z j).zero_add]
          · have hgt : u < r := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hru) (fun h => heq h.symm)
            rw [if_neg hru, if_neg (Nat.not_lt_of_ge hgt)]
            have hterm0 : term r u = (Z j).zero := by
              dsimp [term]; rw [dif_neg (Nat.not_le_of_gt hgt)]
            rw [hterm0, (Z j).add_zero]
    rw [hshift (n - j + 1), if_pos hr]
    have hlen : n - (j + r) + 1 = n - j + 1 - r := by
      rw [Nat.sub_add_eq, Nat.succ_sub (Nat.le_of_lt_succ hr)]
    rw [hlen]
    apply vecSum_congr; intro t ht
    have htle : t ≤ n - (j + r) := by
      have : t < n - (j + r) + 1 := by rw [hlen]; exact ht
      exact Nat.le_of_lt_succ this
    have hjm : j + (r + t) ≤ n := by
      rw [← Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left htle (j + r)) (Nat.le_of_eq (Nat.add_sub_of_le hrn))
    have hjm' : j + r + t ≤ n := by rw [Nat.add_assoc]; exact hjm
    rw [dif_pos hjm']
    dsimp [term]
    rw [dif_pos (Nat.le_add_right r t), dif_pos hjm]
    have heq_idx : j + r + t = j + (r + t) := Nat.add_assoc j r t
    have hcong : ∀ (a b : Nat) (hab : a = b) (ha1 : j + r ≤ a) (ha2 : a ≤ n)
        (hb1 : j + r ≤ b) (hb2 : b ≤ n),
        (H.block j (j + r) (Nat.le_add_right j r)).fn ((G.block (j + r) a ha1).fn ((F.block a n ha2).fn x)) =
        (H.block j (j + r) (Nat.le_add_right j r)).fn ((G.block (j + r) b hb1).fn ((F.block b n hb2).fn x)) := by
      intro a b hab _ _ _ _
      subst hab; rfl
    exact hcong (j + r + t) (j + (r + t)) heq_idx _ _ _ _
  rw [hLHS, hRHS, vecSum_swap]

/-! ## Section 3: Triangular Invertibility & All-Arity $A_\infty$-Invertibility (Parts 1 & 2) -/

/-- Structural recursion on gap bound `d` constructing the lower-triangular right inverse blocks
$G_{j, j+r} : Y_{j+r} \to X_j$ for all $r \le d$. -/
private def triInvAux {k : Type} [Field k] {X Y : LenGrVec k}
    (F : TriMap X Y 0) (inv : DiagInv F) :
    (d : Nat) → (∀ r : Nat, r ≤ d → ∀ j : Nat, GrLin (Y (j + r)) (X j) 0)
  | 0 => fun r hr j =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    hr0 ▸ inv.inv j
  | d + 1 =>
    let prev := triInvAux F inv d
    fun r hr j =>
      if hle : r ≤ d then
        prev r hle j
      else
        have hrd : r = d + 1 := Nat.le_antisymm hr (Nat.lt_of_not_ge hle)
        hrd ▸
          grLinNeg (grLinComp (inv.inv j)
            (grLinSum (d + 1) (fun m =>
              if hm : m ≤ d then
                have heq : j + (m + 1) + (d - m) = j + (d + 1) := by
                  rw [Nat.add_assoc, Nat.add_comm m 1, Nat.add_assoc 1 m (d - m),
                      Nat.add_sub_of_le hm, Nat.add_comm 1 d]
                grLinComp
                  (F.block j (j + (m + 1)) (Nat.le_add_right j (m + 1)))
                  (heq ▸ prev (d - m) (Nat.sub_le d m) (j + (m + 1)))
              else
                grLinZero (Y (j + (d + 1))) (Y j) 0)))

private theorem triInvAux_irrel {k : Type} [Field k] {X Y : LenGrVec k}
    (F : TriMap X Y 0) (inv : DiagInv F) (d₁ d₂ : Nat) (h12 : d₁ ≤ d₂)
    (r : Nat) (hr : r ≤ d₁) (j : Nat) :
    triInvAux F inv d₂ r (Nat.le_trans hr h12) j = triInvAux F inv d₁ r hr j := by
  induction h12 with
  | refl => rfl
  | @step d h1d ih =>
    dsimp [triInvAux]
    rw [dif_pos (Nat.le_trans hr h1d)]
    exact ih

private def triInvMap {k : Type} [Field k] {X Y : LenGrVec k}
    (F : TriMap X Y 0) (inv : DiagInv F) : TriMap Y X 0 where
  block := fun j n hjn =>
    have heq : j + (n - j) = n := Nat.add_sub_of_le hjn
    heq ▸ triInvAux F inv (n - j) (n - j) (Nat.le_refl (n - j)) j

private theorem triInvMap_block_diag {k : Type} [Field k] {X Y : LenGrVec k}
    (F : TriMap X Y 0) (inv : DiagInv F) (n : Nat) (y : (Y n).carrier) :
    ((triInvMap F inv).block n n (Nat.le_refl n)).fn y = (inv.inv n).fn y := by
  dsimp [triInvMap]
  have haux : ∀ (d : Nat) (hd : d = 0) (heq : n + d = n),
      (Eq.ndrec (motive := fun m => GrLin (Y m) (X n) 0)
        (triInvAux F inv d d (Nat.le_refl d) n) heq).fn y = (inv.inv n).fn y := by
    intro d hd heq
    subst hd
    rfl
  exact haux (n - n) (Nat.sub_self n) (Nat.add_sub_of_le (Nat.le_refl n))

private theorem triInvMap_right_inv {k : Type} [Field k] {X Y : LenGrVec k}
    (F : TriMap X Y 0) (inv : DiagInv F) :
    TriEq (triComp F (triInvMap F inv)) (triId Y) := by
  intro j n hjn y
  rw [triComp_fn]
  by_cases h : j = n
  · subst h
    rw [Nat.sub_self]
    dsimp [vecSum, triId]
    rw [if_pos rfl, (Y j).zero_add, dif_pos (Nat.le_refl j), triInvMap_block_diag]
    exact inv.right_inv j y
  · have hlt : j < n := Nat.lt_of_le_of_ne hjn h
    have hpos : 0 < n - j := Nat.sub_pos_of_lt hlt
    obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, (Nat.sub_add_cancel hpos).symm⟩
    have hn_eq : j + (d + 1) = n := by rw [← hd, Nat.add_sub_of_le hjn]
    -- Split off the `m = 0` term from `vecSum (d + 1 + 1)`
    rw [hd, vecSum_succ_shift]
    dsimp [triId]; rw [dif_neg h]
    -- The `m = 0` term is `F_{j,j} (G_{j, n} y)`
    have hm0 :
        (if hm : j ≤ n then (F.block j j (Nat.le_refl j)).fn (((triInvMap F inv).block j n hm).fn y) else (Y j).zero) =
        (Y j).neg (vecSum (Y j) (d + 1) (fun m =>
          if hm : j + (m + 1) ≤ n then
            (F.block j (j + (m + 1)) (Nat.le_add_right j (m + 1))).fn
              (((triInvMap F inv).block (j + (m + 1)) n hm).fn y)
          else (Y j).zero)) := by
      rw [dif_pos hjn]
      -- Evaluate `G_{j, n} y` by unfolding `triInvMap` and `triInvAux (d + 1)`
      have hG : ∀ (n' : Nat) (hn' : j + (d + 1) = n') (hjn' : j ≤ n') (y' : (Y n').carrier),
          (F.block j j (Nat.le_refl j)).fn (((triInvMap F inv).block j n' hjn').fn y') =
            (Y j).neg (vecSum (Y j) (d + 1) (fun m =>
              if hm : j + (m + 1) ≤ n' then
                (F.block j (j + (m + 1)) (Nat.le_add_right j (m + 1))).fn
                  (((triInvMap F inv).block (j + (m + 1)) n' hm).fn y')
              else (Y j).zero)) := by
        intro n' hn' hjn' y'
        subst hn'
        have hsub : j + (d + 1) - j = d + 1 := Nat.add_sub_cancel_left j (d + 1)
        have hGstep : ((triInvMap F inv).block j (j + (d + 1)) hjn').fn y' =
            (X j).neg ((inv.inv j).fn (vecSum (Y j) (d + 1) (fun m =>
              if hm : m ≤ d then
                have heq : j + (m + 1) + (d - m) = j + (d + 1) := by
                  rw [Nat.add_assoc, Nat.add_comm m 1, Nat.add_assoc 1 m (d - m),
                      Nat.add_sub_of_le hm, Nat.add_comm 1 d]
                (F.block j (j + (m + 1)) (Nat.le_add_right j (m + 1))).fn
                  ((heq ▸ triInvAux F inv d (d - m) (Nat.sub_le d m) (j + (m + 1))).fn y')
              else (Y j).zero))) := by
          dsimp [triInvMap]
          have hstepAux : ∀ (r : Nat) (hr : r = d + 1) (heq : j + r = j + (d + 1)),
              (Eq.ndrec (motive := fun m => GrLin (Y m) (X j) 0)
                (triInvAux F inv r r (Nat.le_refl r) j) heq).fn y' =
              (X j).neg ((inv.inv j).fn (vecSum (Y j) (d + 1) (fun m =>
                if hm : m ≤ d then
                  have heq' : j + (m + 1) + (d - m) = j + (d + 1) := by
                    rw [Nat.add_assoc, Nat.add_comm m 1, Nat.add_assoc 1 m (d - m),
                        Nat.add_sub_of_le hm, Nat.add_comm 1 d]
                  (F.block j (j + (m + 1)) (Nat.le_add_right j (m + 1))).fn
                    ((heq' ▸ triInvAux F inv d (d - m) (Nat.sub_le d m) (j + (m + 1))).fn y')
                else (Y j).zero))) := by
            intro r hr heq
            subst hr
            change (triInvAux F inv (d + 1) (d + 1) (Nat.le_refl (d + 1)) j).fn y' = _
            dsimp [triInvAux]
            rw [dif_neg (Nat.not_le_of_gt (Nat.lt_succ_self d))]
            dsimp [grLinNeg, grLinComp]
            rw [grLinSum_fn]
            apply congrArg (X j).neg
            apply congrArg (inv.inv j).fn
            apply vecSum_congr; intro m hm
            have hmd : m ≤ d := Nat.le_of_lt_succ hm
            rw [dif_pos hmd, dif_pos hmd]
          exact hstepAux (j + (d + 1) - j) hsub (Nat.add_sub_of_le hjn')
        rw [hGstep, grLin_map_neg, inv.right_inv]
        congr 1
        apply vecSum_congr; intro m hm
        have hmd : m ≤ d := Nat.le_of_lt_succ hm
        have hjm_le : j + (m + 1) ≤ j + (d + 1) := Nat.add_le_add_left (Nat.succ_le_succ hmd) j
        rw [dif_pos hmd, dif_pos hjm_le]
        apply congrArg (F.block j (j + (m + 1)) (Nat.le_add_right j (m + 1))).fn
        have hsub_m : j + (d + 1) - (j + (m + 1)) = d - m := by
          rw [Nat.add_sub_add_left, Nat.succ_sub_succ]
        have hirrel : triInvAux F inv d (d - m) (Nat.sub_le d m) (j + (m + 1)) =
            triInvAux F inv (d - m) (d - m) (Nat.le_refl (d - m)) (j + (m + 1)) :=
          triInvAux_irrel F inv (d - m) d (Nat.sub_le d m) (d - m) (Nat.le_refl (d - m)) (j + (m + 1))
        dsimp [triInvMap]
        have hmAux : ∀ (r : Nat) (hr : r = d - m)
            (heq1 : j + (m + 1) + (d - m) = j + (d + 1))
            (heq2 : j + (m + 1) + r = j + (d + 1)),
            (Eq.ndrec (motive := fun k' => GrLin (Y k') (X (j + (m + 1))) 0)
              (triInvAux F inv d (d - m) (Nat.sub_le d m) (j + (m + 1))) heq1).fn y' =
            (Eq.ndrec (motive := fun k' => GrLin (Y k') (X (j + (m + 1))) 0)
              (triInvAux F inv r r (Nat.le_refl r) (j + (m + 1))) heq2).fn y' := by
          intro r hr heq1 heq2
          subst hr
          rw [hirrel]
        exact hmAux (j + (d + 1) - (j + (m + 1))) hsub_m _ (Nat.add_sub_of_le hjm_le)
      exact hG n hn_eq hjn y
    rw [hm0]
    exact (Y j).neg_add_cancel _

private def triInvDiagInv {k : Type} [Field k] {X Y : LenGrVec k}
    (F : TriMap X Y 0) (inv : DiagInv F) : DiagInv (triInvMap F inv) where
  inv := fun n => F.block n n (Nat.le_refl n)
  left_inv := fun n y => by rw [triInvMap_block_diag]; exact inv.right_inv n y
  right_inv := fun n x => by rw [triInvMap_block_diag]; exact inv.left_inv n x

private theorem triInvMap_left_inv {k : Type} [Field k] {X Y : LenGrVec k}
    (F : TriMap X Y 0) (inv : DiagInv F) :
    TriEq (triComp (triInvMap F inv) F) (triId X) := by
  let G := triInvMap F inv
  let invG := triInvDiagInv F inv
  let H := triInvMap G invG
  have hFG : TriEq (triComp F G) (triId Y) := triInvMap_right_inv F inv
  have hGH : TriEq (triComp G H) (triId X) := triInvMap_right_inv G invG
  have hHF : TriEq H F :=
    triEq_trans (triEq_symm (triComp_id_left H))
      (triEq_trans (triEq_comp_congr (triEq_symm hFG) (triEq_refl H))
        (triEq_trans (triComp_assoc F G H)
          (triEq_trans (triEq_comp_congr (triEq_refl F) hGH) (triComp_id_right F))))
  exact triEq_trans (triEq_comp_congr (triEq_refl G) (triEq_symm hHF)) hGH

private theorem barAInfHom_inv {k : Type} [Field k] {X Y : LenGrVec k}
    {A : BarAInf X} {B : BarAInf Y} (F : BarAInfHom A B) (inv : DiagInv F.map) :
    ∃ G : BarAInfHom B A,
      TriEq (triComp F.map G.map) (triId Y) ∧
      TriEq (triComp G.map F.map) (triId X) ∧
      (∀ G' : BarAInfHom B A,
        TriEq (triComp F.map G'.map) (triId Y) → TriEq G'.map G.map) := by
  let Gm := triInvMap F.map inv
  have hFG : TriEq (triComp F.map Gm) (triId Y) := triInvMap_right_inv F.map inv
  have hGF : TriEq (triComp Gm F.map) (triId X) := triInvMap_left_inv F.map inv
  have hcomm : TriEq (triComp Gm B.b) (triComp A.b Gm) := by
    have s1 : TriEq (triComp Gm B.b) (triComp (triComp Gm B.b) (triComp F.map Gm)) :=
      triEq_trans (triEq_symm (triComp_id_right _))
        (triEq_comp_congr (triEq_refl _) (triEq_symm hFG))
    have s2 : TriEq (triComp (triComp Gm B.b) (triComp F.map Gm))
        (triComp (triComp Gm (triComp B.b F.map)) Gm) :=
      triEq_trans (triEq_symm (triComp_assoc (triComp Gm B.b) F.map Gm))
        (triEq_comp_congr (triComp_assoc Gm B.b F.map) (triEq_refl Gm))
    have s3 : TriEq (triComp (triComp Gm (triComp B.b F.map)) Gm)
        (triComp (triComp Gm (triComp F.map A.b)) Gm) :=
      triEq_comp_congr (triEq_comp_congr (triEq_refl Gm) (triEq_symm F.comm)) (triEq_refl Gm)
    have s4 : TriEq (triComp (triComp Gm (triComp F.map A.b)) Gm)
        (triComp (triComp (triComp Gm F.map) A.b) Gm) :=
      triEq_comp_congr (triEq_symm (triComp_assoc Gm F.map A.b)) (triEq_refl Gm)
    have s5 : TriEq (triComp (triComp (triComp Gm F.map) A.b) Gm) (triComp A.b Gm) :=
      triEq_comp_congr
        (triEq_trans (triEq_comp_congr hGF (triEq_refl A.b)) (triComp_id_left A.b))
        (triEq_refl Gm)
    exact triEq_trans s1 (triEq_trans s2 (triEq_trans s3 (triEq_trans s4 s5)))
  refine ⟨⟨Gm, hcomm⟩, hFG, hGF, fun G' hFG' => ?_⟩
  exact triEq_trans (triEq_symm (triComp_id_left G'.map))
    (triEq_trans (triEq_comp_congr (triEq_symm hGF) (triEq_refl G'.map))
      (triEq_trans (triComp_assoc Gm F.map G'.map)
        (triEq_trans (triEq_comp_congr (triEq_refl Gm) hFG') (triComp_id_right Gm))))

private def barAInfHomComp {k : Type} [Field k] {X Y Z : LenGrVec k}
    {A : BarAInf X} {B : BarAInf Y} {C : BarAInf Z}
    (G : BarAInfHom B C) (F : BarAInfHom A B) : BarAInfHom A C where
  map := triComp G.map F.map
  comm :=
    triEq_trans (triComp_assoc G.map F.map A.b)
      (triEq_trans (triEq_comp_congr (triEq_refl G.map) F.comm)
        (triEq_trans (triEq_symm (triComp_assoc G.map B.b F.map))
          (triEq_trans (triEq_comp_congr G.comm (triEq_refl F.map))
            (triComp_assoc C.b G.map F.map))))

/-! ## Section 4: Basic Perturbation Lemma (Kontsevich–Soibelman Minimal Model) & Direct Comparison -/

private def bplOpL {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) : TriMap X X 0 :=
  triAdd (triId X) (triCast (by decide) (triComp P.delta (triDiag S.h)))

private def bplOpR {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) : TriMap X X 0 :=
  triAdd (triId X) (triCast (by decide) (triComp (triDiag S.h) P.delta))

private def bplDiagInvL {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) : DiagInv (bplOpL S P) where
  inv := fun n => grLinId (X n)
  left_inv := fun n x => by
    dsimp [bplOpL, triAdd, grLinAdd, triId, triCast, grLinCast, grLinId]
    rw [if_pos rfl, triComp_block_diag, P.strict_diag n, (X n).add_zero]
  right_inv := fun n x => by
    dsimp [bplOpL, triAdd, grLinAdd, triId, triCast, grLinCast, grLinId]
    rw [if_pos rfl, triComp_block_diag, P.strict_diag n, (X n).add_zero]

private def bplDiagInvR {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) : DiagInv (bplOpR S P) where
  inv := fun n => grLinId (X n)
  left_inv := fun n x => by
    dsimp [bplOpR, triAdd, grLinAdd, triId, triCast, grLinCast, grLinId]
    rw [if_pos rfl, triComp_block_diag, P.strict_diag n, triDiag_block_eq, (S.h n).map_zero, (X n).add_zero]
  right_inv := fun n x => by
    dsimp [bplOpR, triAdd, grLinAdd, triId, triCast, grLinCast, grLinId]
    rw [if_pos rfl, triComp_block_diag, P.strict_diag n, triDiag_block_eq, (S.h n).map_zero, (X n).add_zero]

/-- The BPL perturbation kernel $\Sigma = (1 + \delta h)^{-1} \delta = \delta (1 + h \delta)^{-1}$. -/
private def bplSigma {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) : TriMap X X 1 :=
  triCast (by decide) (triComp (triInvMap (bplOpL S P) (bplDiagInvL S P)) P.delta)

private theorem bplSigma_eq_right {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (bplSigma S P) (triComp P.delta (triInvMap (bplOpR S P) (bplDiagInvR S P))) := by
  let A := triInvMap (bplOpL S P) (bplDiagInvL S P)
  let B := triInvMap (bplOpR S P) (bplDiagInvR S P)
  have hLA : TriEq (triComp A (bplOpL S P)) (triId X) := triInvMap_left_inv (bplOpL S P) (bplDiagInvL S P)
  have hRB : TriEq (triComp (bplOpR S P) B) (triId X) := triInvMap_right_inv (bplOpR S P) (bplDiagInvR S P)
  -- `δ ∘ (1 + h δ) = (1 + δ h) ∘ δ`
  have hmid : TriEq (triComp P.delta (bplOpR S P)) (triComp (bplOpL S P) P.delta) := by
    have h1 : TriEq (triComp P.delta (bplOpR S P))
        (triAdd P.delta (triComp P.delta (triComp (triDiag S.h) P.delta))) :=
      triEq_trans (triComp_add_right P.delta _ _)
        (triEq_add_congr (triComp_id_right P.delta) (triEq_comp_congr (triEq_refl P.delta) (triEq_cast _ _)))
    have h2 : TriEq (triComp (bplOpL S P) P.delta)
        (triAdd P.delta (triComp (triComp P.delta (triDiag S.h)) P.delta)) :=
      triEq_trans (triComp_add_left _ _ P.delta)
        (triEq_add_congr (triComp_id_left P.delta) (triEq_comp_congr (triEq_cast _ _) (triEq_refl P.delta)))
    exact triEq_trans h1 (triEq_trans (triEq_add_congr (triEq_refl P.delta)
      (triEq_symm (triComp_assoc P.delta (triDiag S.h) P.delta))) (triEq_symm h2))
  -- Compose on the left with `A` and on the right with `B`
  have s1 : TriEq (bplSigma S P) (triComp (triComp A P.delta) (triComp (bplOpR S P) B)) :=
    triEq_trans (triEq_cast _ _)
      (triEq_trans (triEq_symm (triComp_id_right _))
        (triEq_comp_congr (triEq_refl _) (triEq_symm hRB)))
  have s2 : TriEq (triComp (triComp A P.delta) (triComp (bplOpR S P) B))
      (triComp (triComp A (triComp P.delta (bplOpR S P))) B) :=
    triEq_trans (triEq_symm (triComp_assoc (triComp A P.delta) (bplOpR S P) B))
      (triEq_comp_congr (triComp_assoc A P.delta (bplOpR S P)) (triEq_refl B))
  have s3 : TriEq (triComp (triComp A (triComp P.delta (bplOpR S P))) B)
      (triComp (triComp A (triComp (bplOpL S P) P.delta)) B) :=
    triEq_comp_congr (triEq_comp_congr (triEq_refl A) hmid) (triEq_refl B)
  have s4 : TriEq (triComp (triComp A (triComp (bplOpL S P) P.delta)) B)
      (triComp P.delta B) :=
    triEq_comp_congr
      (triEq_trans (triEq_symm (triComp_assoc A (bplOpL S P) P.delta))
        (triEq_trans (triEq_comp_congr hLA (triEq_refl P.delta)) (triComp_id_left P.delta)))
      (triEq_refl B)
  exact triEq_trans s1 (triEq_trans s2 (triEq_trans s3 s4))

private theorem bplSigma_left_eq {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triComp (bplOpL S P) (bplSigma S P)) P.delta := by
  let A := triInvMap (bplOpL S P) (bplDiagInvL S P)
  have hRA : TriEq (triComp (bplOpL S P) A) (triId X) := triInvMap_right_inv (bplOpL S P) (bplDiagInvL S P)
  exact triEq_trans (triEq_comp_congr (triEq_refl _) (triEq_cast _ _))
    (triEq_trans (triEq_symm (triComp_assoc (bplOpL S P) A P.delta))
      (triEq_trans (triEq_comp_congr hRA (triEq_refl P.delta)) (triComp_id_left P.delta)))

private theorem bplSigma_right_eq {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triComp (bplSigma S P) (bplOpR S P)) P.delta := by
  let B := triInvMap (bplOpR S P) (bplDiagInvR S P)
  have hLB : TriEq (triComp B (bplOpR S P)) (triId X) := triInvMap_left_inv (bplOpR S P) (bplDiagInvR S P)
  exact triEq_trans (triEq_comp_congr (bplSigma_eq_right S P) (triEq_refl _))
    (triEq_trans (triComp_assoc P.delta B (bplOpR S P))
      (triEq_trans (triEq_comp_congr (triEq_refl P.delta) hLB) (triComp_id_right P.delta)))

private theorem bplSigma_diag_zero {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) (n : Nat) (x : (X n).carrier) :
    ((bplSigma S P).block n n (Nat.le_refl n)).fn x = (X n).zero := by
  dsimp [bplSigma, triCast, grLinCast]
  rw [triComp_block_diag, P.strict_diag n, (triInvMap (bplOpL S P) (bplDiagInvL S P) |>.block n n _).map_zero]

private theorem bplSigma_sub_left {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triAdd P.delta (triNeg (triCast (by decide) (triComp P.delta (triComp (triDiag S.h) (bplSigma S P))))))
      (bplSigma S P) := by
  have h := bplSigma_left_eq S P
  -- `(1 + δ h) Σ = δ`, i.e., `Σ + δ h Σ = δ`
  intro j n hjn x
  have h1 : (X j).add (((bplSigma S P).block j n hjn).fn x)
      (((triComp P.delta (triComp (triDiag S.h) (bplSigma S P))).block j n hjn).fn x) =
      (P.delta.block j n hjn).fn x := by
    have he := h j n hjn x
    have hexp : ((triComp (bplOpL S P) (bplSigma S P)).block j n hjn).fn x =
        (X j).add (((bplSigma S P).block j n hjn).fn x)
          (((triComp P.delta (triComp (triDiag S.h) (bplSigma S P))).block j n hjn).fn x) := by
      have t1 := triComp_add_left (triId X) (triCast (by decide) (triComp P.delta (triDiag S.h))) (bplSigma S P) j n hjn x
      dsimp only [bplOpL]
      rw [t1]
      dsimp [triAdd, grLinAdd]
      rw [triComp_id_left (bplSigma S P) j n hjn x,
          triEq_comp_congr (triEq_cast _ _) (triEq_refl (bplSigma S P)) j n hjn x,
          triComp_assoc P.delta (triDiag S.h) (bplSigma S P) j n hjn x]
    rw [← hexp]; exact he
  dsimp [triAdd, triNeg, triCast, grLinAdd, grLinNeg, grLinCast]
  rw [← h1, (X j).add_assoc, grVec_add_neg_cancel, (X j).add_zero]

private theorem bplSigma_sub_right {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triAdd P.delta (triNeg (triCast (by decide) (triComp (bplSigma S P) (triComp (triDiag S.h) P.delta)))))
      (bplSigma S P) := by
  have h := bplSigma_right_eq S P
  intro j n hjn x
  have h1 : (X j).add (((bplSigma S P).block j n hjn).fn x)
      (((triComp (bplSigma S P) (triComp (triDiag S.h) P.delta)).block j n hjn).fn x) =
      (P.delta.block j n hjn).fn x := by
    have he := h j n hjn x
    have hexp : ((triComp (bplSigma S P) (bplOpR S P)).block j n hjn).fn x =
        (X j).add (((bplSigma S P).block j n hjn).fn x)
          (((triComp (bplSigma S P) (triComp (triDiag S.h) P.delta)).block j n hjn).fn x) := by
      have t1 := triComp_add_right (bplSigma S P) (triId X) (triCast (by decide) (triComp (triDiag S.h) P.delta)) j n hjn x
      dsimp only [bplOpR]
      rw [t1]
      dsimp [triAdd, grLinAdd]
      rw [triComp_id_right (bplSigma S P) j n hjn x,
          triEq_comp_congr (triEq_refl (bplSigma S P)) (triEq_cast _ _) j n hjn x]
    rw [← hexp]; exact he
  dsimp [triAdd, triNeg, triCast, grLinAdd, grLinNeg, grLinCast]
  rw [← h1, (X j).add_assoc, grVec_add_neg_cancel, (X j).add_zero]

/-- The Master Identity of the Basic Perturbation Lemma:
$d_X \Sigma + \Sigma d_X + \Sigma i p \Sigma = 0$. -/
private theorem bpl_master_identity {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) :
    TriEq
      (triAdd (triAdd (triComp (triDiag S.dX) (bplSigma S P))
                      (triComp (bplSigma S P) (triDiag S.dX)))
              (triCast (by decide) (triComp (bplSigma S P) (triComp (triDiag S.i) (triComp (triDiag S.p) (bplSigma S P))))))
      (triZero X X 2) := by
  let D := triDiag S.dX
  let I := triDiag S.i
  let Pm := triDiag S.p
  let H := triDiag S.h
  let Sig := bplSigma S P
  let M : TriMap X X 2 :=
    triAdd (triAdd (triComp D Sig) (triComp Sig D))
      (triCast (by decide) (triComp Sig (triComp I (triComp Pm Sig))))
  -- Step 1: From `(D + δ)^2 = 0` and `D^2 = 0`, deduce `D δ + δ D + δ^2 = 0`
  have hpert : TriEq (triAdd (triAdd (triComp D P.delta) (triComp P.delta D)) (triComp P.delta P.delta))
      (triZero X X 2) := by
    intro j n hjn x
    have hsq := P.pert_sq j n hjn x
    rw [triComp_add_left D P.delta (triAdd D P.delta) j n hjn x] at hsq
    change (X j).add (((triComp D (triAdd D P.delta)).block j n hjn).fn x)
      (((triComp P.delta (triAdd D P.delta)).block j n hjn).fn x) = (X j).zero at hsq
    rw [triComp_add_right D D P.delta j n hjn x,
        triComp_add_right P.delta D P.delta j n hjn x] at hsq
    dsimp [triAdd, grLinAdd] at hsq ⊢
    have hD2 : ((triComp D D).block j n hjn).fn x = (X j).zero := by
      rw [triComp_diag_diag S.dX S.dX j n hjn x]
      by_cases h : j = n
      · subst h; rw [triDiag_block_eq]; exact S.dX_sq j x
      · exact triDiag_block_ne _ hjn h x
    rw [hD2, (X j).zero_add, ← (X j).add_assoc] at hsq
    exact hsq
  -- Step 2: `D H + H D + I P = id`
  have hhom : TriEq (triAdd (triAdd (triCast (by decide) (triComp D H)) (triCast (by decide) (triComp H D)))
      (triComp I Pm)) (triId X) := by
    intro j n hjn x
    dsimp [triAdd, triCast, grLinAdd, grLinCast, triId]
    rw [triComp_diag_diag S.dX S.h j n hjn x,
        triComp_diag_diag S.h S.dX j n hjn x,
        triComp_diag_diag S.i S.p j n hjn x]
    by_cases h : j = n
    · subst h
      rw [dif_pos rfl, triDiag_block_eq, triDiag_block_eq, triDiag_block_eq]
      dsimp [grLinComp, grLinId]
      rw [S.homotopy j x, (X j).add_assoc, (X j).neg_add_cancel, (X j).add_zero]
    · rw [dif_neg h, triDiag_block_ne _ hjn h, triDiag_block_ne _ hjn h,
          triDiag_block_ne _ hjn h, (X j).zero_add, (X j).zero_add]
      rfl
  -- Step 3: Show `(1 + δ H) M (1 + H δ) = 0`
  have hLM : TriEq (triComp (bplOpL S P) (triComp M (bplOpR S P))) (triZero X X 2) := by
    -- Expand `M (1 + H δ)` and `(1 + δ H) (M (1 + H δ))` term by term
    have h1 : TriEq (triComp (bplOpL S P) (triComp (triComp D Sig) (bplOpR S P)))
        (triAdd (triComp D P.delta) (triComp P.delta (triComp H (triComp D P.delta)))) := by
      have t1 : TriEq (triComp (triComp D Sig) (bplOpR S P)) (triComp D P.delta) :=
        triEq_trans (triComp_assoc D Sig (bplOpR S P))
          (triEq_comp_congr (triEq_refl D) (bplSigma_right_eq S P))
      exact triEq_trans (triEq_comp_congr (triEq_refl _) t1)
        (triEq_trans (triComp_add_left _ _ (triComp D P.delta))
          (triEq_add_congr (triComp_id_left _)
            (triEq_trans (triEq_comp_congr (triEq_cast _ _) (triEq_refl _))
              (triComp_assoc P.delta H (triComp D P.delta)))))
    have h2 : TriEq (triComp (bplOpL S P) (triComp (triComp Sig D) (bplOpR S P)))
        (triAdd (triComp P.delta D) (triComp P.delta (triComp D (triComp H P.delta)))) := by
      have t1 : TriEq (triComp (bplOpL S P) (triComp (triComp Sig D) (bplOpR S P)))
          (triComp (triComp (triComp (bplOpL S P) Sig) D) (bplOpR S P)) :=
        triEq_trans (triEq_symm (triComp_assoc (bplOpL S P) (triComp Sig D) (bplOpR S P)))
          (triEq_comp_congr (triEq_symm (triComp_assoc (bplOpL S P) Sig D)) (triEq_refl _))
      have t2 : TriEq (triComp (triComp (triComp (bplOpL S P) Sig) D) (bplOpR S P))
          (triComp (triComp P.delta D) (bplOpR S P)) :=
        triEq_comp_congr (triEq_comp_congr (bplSigma_left_eq S P) (triEq_refl D)) (triEq_refl _)
      have t3 : TriEq (triComp (triComp P.delta D) (bplOpR S P))
          (triAdd (triComp P.delta D) (triComp P.delta (triComp D (triComp H P.delta)))) :=
        triEq_trans (triComp_add_right (triComp P.delta D) _ _)
          (triEq_add_congr (triComp_id_right _)
            (triEq_trans (triEq_comp_congr (triEq_refl _) (triEq_cast _ _))
              (triComp_assoc P.delta D (triComp H P.delta))))
      exact triEq_trans t1 (triEq_trans t2 t3)
    have h3 : TriEq (triComp (bplOpL S P) (triComp (triCast (d₂ := 2) (by decide) (triComp Sig (triComp I (triComp Pm Sig)))) (bplOpR S P)))
        (triComp P.delta (triComp I (triComp Pm P.delta))) := by
      have t1 : TriEq (triComp (triCast (d₂ := 2) (by decide) (triComp Sig (triComp I (triComp Pm Sig)))) (bplOpR S P))
          (triComp Sig (triComp I (triComp Pm P.delta))) :=
        triEq_trans (triEq_comp_congr (triEq_cast _ _) (triEq_refl _))
          (triEq_trans (triComp_assoc Sig (triComp I (triComp Pm Sig)) (bplOpR S P))
            (triEq_comp_congr (triEq_refl Sig)
              (triEq_trans (triComp_assoc I (triComp Pm Sig) (bplOpR S P))
                (triEq_comp_congr (triEq_refl I)
                  (triEq_trans (triComp_assoc Pm Sig (bplOpR S P))
                    (triEq_comp_congr (triEq_refl Pm) (bplSigma_right_eq S P)))))))
      exact triEq_trans (triEq_comp_congr (triEq_refl _) t1)
        (triEq_trans (triEq_symm (triComp_assoc (bplOpL S P) Sig _))
          (triEq_comp_congr (bplSigma_left_eq S P) (triEq_refl _)))
    -- Combine `h1 + h2 + h3` pointwise
    intro j n hjn x
    have hexp :
        ((triComp (bplOpL S P) (triComp M (bplOpR S P))).block j n hjn).fn x =
        (X j).add
          ((X j).add
            (((triComp (bplOpL S P) (triComp (triComp D Sig) (bplOpR S P))).block j n hjn).fn x)
            (((triComp (bplOpL S P) (triComp (triComp Sig D) (bplOpR S P))).block j n hjn).fn x))
          (((triComp (bplOpL S P) (triComp (triCast (d₂ := 2) (by decide) (triComp Sig (triComp I (triComp Pm Sig)))) (bplOpR S P))).block j n hjn).fn x) := by
      rw [triEq_comp_congr (triEq_refl _) (triComp_add_left _ _ _) j n hjn x,
          triComp_add_right _ _ _ j n hjn x]
      change (X j).add (((triComp (bplOpL S P) (triComp (triAdd (triComp D Sig) (triComp Sig D)) (bplOpR S P))).block j n hjn).fn x) _ = _
      rw [triEq_comp_congr (triEq_refl _) (triComp_add_left _ _ _) j n hjn x,
          triComp_add_right _ _ _ j n hjn x]
      rfl
    rw [hexp, h1 j n hjn x, h2 j n hjn x, h3 j n hjn x]
    dsimp [triAdd, grLinAdd]
    -- Rearrange `(D δ + δ H D δ) + (δ D + δ D H δ) + δ I P δ = (D δ + δ D) + δ (D H + H D + I P) δ`
    have hmid :
        (X j).add
          ((X j).add
            (((triComp P.delta (triComp D (triComp H P.delta))).block j n hjn).fn x)
            (((triComp P.delta (triComp H (triComp D P.delta))).block j n hjn).fn x))
          (((triComp P.delta (triComp I (triComp Pm P.delta))).block j n hjn).fn x) =
        ((triComp P.delta P.delta).block j n hjn).fn x := by
      have c1 : TriEq (triComp P.delta (triComp D (triComp H P.delta)))
          (triComp P.delta (triComp (triCast (d₂ := 0) (by decide) (triComp D H)) P.delta)) :=
        triEq_comp_congr (triEq_refl P.delta)
          (triEq_trans (triEq_symm (triComp_assoc D H P.delta))
            (triEq_comp_congr (triEq_symm (triEq_cast _ _)) (triEq_refl P.delta)))
      have c2 : TriEq (triComp P.delta (triComp H (triComp D P.delta)))
          (triComp P.delta (triComp (triCast (d₂ := 0) (by decide) (triComp H D)) P.delta)) :=
        triEq_comp_congr (triEq_refl P.delta)
          (triEq_trans (triEq_symm (triComp_assoc H D P.delta))
            (triEq_comp_congr (triEq_symm (triEq_cast _ _)) (triEq_refl P.delta)))
      have c3 : TriEq (triComp P.delta (triComp I (triComp Pm P.delta)))
          (triComp P.delta (triComp (triComp I Pm) P.delta)) :=
        triEq_comp_congr (triEq_refl P.delta) (triEq_symm (triComp_assoc I Pm P.delta))
      rw [c1 j n hjn x, c2 j n hjn x, c3 j n hjn x]
      have hcomb :
          TriEq (triAdd (triAdd (triComp P.delta (triComp (triCast (d₂ := 0) (by decide) (triComp D H)) P.delta))
                                (triComp P.delta (triComp (triCast (d₂ := 0) (by decide) (triComp H D)) P.delta)))
                        (triComp P.delta (triComp (triComp I Pm) P.delta)))
                (triComp P.delta P.delta) :=
        triEq_trans (triEq_add_congr (triEq_symm (triComp_add_right P.delta _ _)) (triEq_refl _))
          (triEq_trans (triEq_symm (triComp_add_right P.delta _ _))
            (triEq_trans (triEq_comp_congr (triEq_refl P.delta)
              (triEq_trans (triEq_add_congr (triEq_symm (triComp_add_left _ _ P.delta)) (triEq_refl _))
                (triEq_trans (triEq_symm (triComp_add_left _ _ P.delta))
                  (triEq_trans (triEq_comp_congr hhom (triEq_refl P.delta)) (triComp_id_left P.delta)))))
              (triEq_refl _)))
      exact hcomb j n hjn x
    let a := ((triComp D P.delta).block j n hjn).fn x
    let b := ((triComp P.delta (triComp H (triComp D P.delta))).block j n hjn).fn x
    let c := ((triComp P.delta D).block j n hjn).fn x
    let e := ((triComp P.delta (triComp D (triComp H P.delta))).block j n hjn).fn x
    let f := ((triComp P.delta (triComp I (triComp Pm P.delta))).block j n hjn).fn x
    change (X j).add ((X j).add ((X j).add a b) ((X j).add c e)) f = (X j).zero
    have hrearr : (X j).add ((X j).add ((X j).add a b) ((X j).add c e)) f =
        (X j).add ((X j).add a c) ((X j).add ((X j).add e b) f) := by
      rw [(X j).add_assoc a b, ← (X j).add_assoc b c e, (X j).add_comm b c,
          (X j).add_assoc c b e, ← (X j).add_assoc a c, (X j).add_assoc ((X j).add a c),
          (X j).add_comm b e]
    rw [hrearr, hmid]
    exact hpert j n hjn x
  -- Step 4: Multiply `(1 + δ H) M (1 + H δ) = 0` on left by `A` and on right by `B`
  let A := triInvMap (bplOpL S P) (bplDiagInvL S P)
  let B := triInvMap (bplOpR S P) (bplDiagInvR S P)
  have hLA : TriEq (triComp A (bplOpL S P)) (triId X) := triInvMap_left_inv (bplOpL S P) (bplDiagInvL S P)
  have hRB : TriEq (triComp (bplOpR S P) B) (triId X) := triInvMap_right_inv (bplOpR S P) (bplDiagInvR S P)
  have s1 : TriEq M (triComp (triComp A (triComp (bplOpL S P) (triComp M (bplOpR S P)))) B) := by
    have t1 : TriEq M (triComp (triComp A (bplOpL S P)) (triComp M (triComp (bplOpR S P) B))) :=
      triEq_trans (triEq_symm (triComp_id_left M))
        (triEq_trans (triEq_comp_congr (triEq_symm hLA)
          (triEq_trans (triEq_symm (triComp_id_right M)) (triEq_comp_congr (triEq_refl M) (triEq_symm hRB))))
          (triEq_refl _))
    have t2 : TriEq (triComp (triComp A (bplOpL S P)) (triComp M (triComp (bplOpR S P) B)))
        (triComp (triComp A (triComp (bplOpL S P) (triComp M (bplOpR S P)))) B) :=
      triEq_trans (triComp_assoc A (bplOpL S P) _)
        (triEq_trans (triEq_comp_congr (triEq_refl A)
          (triEq_trans (triEq_comp_congr (triEq_refl _) (triEq_symm (triComp_assoc M (bplOpR S P) B)))
            (triEq_symm (triComp_assoc (bplOpL S P) (triComp M (bplOpR S P)) B))))
          (triEq_symm (triComp_assoc A (triComp (bplOpL S P) (triComp M (bplOpR S P))) B)))
    exact triEq_trans t1 t2
  exact triEq_trans s1
    (triEq_trans (triEq_comp_congr (triEq_trans (triEq_comp_congr (triEq_refl A) hLM) (triComp_zero_right A)) (triEq_refl B))
      (triComp_zero_left B))

/-- The Kontsevich–Soibelman / HPL minimal bar $A_\infty$-algebra $M_{KS} = (Y, p \Sigma i)$. -/
private def hplMKS {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) : BarAInf Y where
  b := triCast (by decide) (triComp (triDiag S.p) (triComp (bplSigma S P) (triDiag S.i)))
  b_sq := by
    let D := triDiag S.dX
    let I := triDiag S.i
    let Pm := triDiag S.p
    let Sig := bplSigma S P
    have hDI : TriEq (triComp D I) (triZero Y X 1) := by
      intro j n hjn y
      rw [triComp_diag_diag S.dX S.i j n hjn y]
      by_cases h : j = n
      · subst h; rw [triDiag_block_eq]; exact S.dX_i j y
      · exact triDiag_block_ne _ hjn h y
    have hPD : TriEq (triComp Pm D) (triZero X Y 1) := by
      intro j n hjn x
      rw [triComp_diag_diag S.p S.dX j n hjn x]
      by_cases h : j = n
      · subst h; rw [triDiag_block_eq]; exact S.p_dX j x
      · exact triDiag_block_ne _ hjn h x
    -- `bKS^2 = Pm (Sig I Pm Sig) I = Pm (D Sig + Sig D + Sig I Pm Sig) I = 0`
    have h1 : TriEq (triComp (triCast (d₂ := 1) (by decide) (triComp Pm (triComp Sig I)))
                             (triCast (d₂ := 1) (by decide) (triComp Pm (triComp Sig I))))
        (triComp Pm (triComp (triCast (d₂ := 2) (by decide) (triComp Sig (triComp I (triComp Pm Sig)))) I)) :=
      triEq_trans (triEq_comp_congr (triEq_cast _ _) (triEq_cast _ _))
        (triEq_trans (triComp_assoc Pm (triComp Sig I) (triComp Pm (triComp Sig I)))
          (triEq_comp_congr (triEq_refl Pm)
            (triEq_trans (triComp_assoc Sig I (triComp Pm (triComp Sig I)))
              (triEq_trans (triEq_comp_congr (triEq_refl Sig)
                (triEq_trans (triEq_comp_congr (triEq_refl I) (triEq_symm (triComp_assoc Pm Sig I)))
                  (triEq_symm (triComp_assoc I (triComp Pm Sig) I))))
                (triEq_trans (triEq_symm (triComp_assoc Sig (triComp I (triComp Pm Sig)) I))
                  (triEq_comp_congr (triEq_symm (triEq_cast _ _)) (triEq_refl I)))))))
    have hPD_Sig : TriEq (triComp Pm (triComp (triComp D Sig) I)) (triZero Y Y 2) :=
      triEq_trans (triEq_symm (triComp_assoc Pm (triComp D Sig) I))
        (triEq_trans (triEq_comp_congr
          (triEq_trans (triEq_symm (triComp_assoc Pm D Sig))
            (triEq_trans (triEq_comp_congr hPD (triEq_refl Sig)) (triComp_zero_left Sig)))
          (triEq_refl I)) (triComp_zero_left I))
    have hSig_DI : TriEq (triComp Pm (triComp (triComp Sig D) I)) (triZero Y Y 2) :=
      triEq_trans (triEq_comp_congr (triEq_refl Pm)
        (triEq_trans (triComp_assoc Sig D I)
          (triEq_trans (triEq_comp_congr (triEq_refl Sig) hDI) (triComp_zero_right Sig))))
        (triComp_zero_right Pm)
    have hmaster := bpl_master_identity S P
    intro j n hjn y
    rw [h1 j n hjn y]
    have hm := triEq_comp_congr (triEq_refl Pm) (triEq_comp_congr hmaster (triEq_refl I)) j n hjn y
    rw [triEq_comp_congr (triEq_refl Pm) (triComp_zero_left I) j n hjn y, triComp_zero_right Pm j n hjn y] at hm
    rw [triEq_comp_congr (triEq_refl Pm) (triComp_add_left _ _ I) j n hjn y,
        triComp_add_right Pm _ _ j n hjn y] at hm
    change (Y j).add (((triComp Pm (triComp (triAdd (triComp D Sig) (triComp Sig D)) I)).block j n hjn).fn y) _ = _ at hm
    rw [triEq_comp_congr (triEq_refl Pm) (triComp_add_left _ _ I) j n hjn y,
        triComp_add_right Pm _ _ j n hjn y] at hm
    dsimp [triAdd, grLinAdd] at hm
    rw [hPD_Sig j n hjn y, hSig_DI j n hjn y,
        show ((triZero Y Y 2).block j n hjn).fn y = (Y j).zero from rfl,
        (Y j).zero_add, (Y j).zero_add] at hm
    exact hm

private theorem hplMKS_minimal {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) : IsMinimal (hplMKS S P) := by
  intro n y
  dsimp [hplMKS, triCast, grLinCast]
  rw [triComp_diag_left, triComp_diag_right, bplSigma_diag_zero, (S.p n).map_zero]

/-- The Kontsevich–Soibelman / HPL inclusion $F^{KS} = i - h \Sigma i : M_{KS} \to (X, d_X + \delta)$. -/
private def hplFKS {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) : BarAInfHom (hplMKS S P) (perturbedAInf S P) where
  map := triAdd (triDiag S.i) (triNeg (triCast (by decide) (triComp (triDiag S.h) (triComp (bplSigma S P) (triDiag S.i)))))
  comm := by
    let D := triDiag S.dX
    let I := triDiag S.i
    let Pm := triDiag S.p
    let H := triDiag S.h
    let Sig := bplSigma S P
    let bKS := (hplMKS S P).b
    have hDI : TriEq (triComp D I) (triZero Y X 1) := by
      intro j n hjn y
      rw [triComp_diag_diag S.dX S.i j n hjn y]
      by_cases h : j = n
      · subst h; rw [triDiag_block_eq]; exact S.dX_i j y
      · exact triDiag_block_ne _ hjn h y
    have hHI : TriEq (triComp H I) (triZero Y X (-1)) := by
      intro j n hjn y
      rw [triComp_diag_diag S.h S.i j n hjn y]
      by_cases h : j = n
      · subst h; rw [triDiag_block_eq]; exact S.h_i j y
      · exact triDiag_block_ne _ hjn h y
    have hHH : TriEq (triComp H H) (triZero X X (-2)) := by
      intro j n hjn x
      rw [triComp_diag_diag S.h S.h j n hjn x]
      by_cases h : j = n
      · subst h; rw [triDiag_block_eq]; exact S.h_sq j x
      · exact triDiag_block_ne _ hjn h x
    -- LHS: `(I - H Σ I) bKS = I Pm Σ I - H Σ I Pm Σ I = I Pm Σ I + H D Σ I` (by master identity + `D I = 0`)
    -- RHS: `(D + δ)(I - H Σ I) = D I + δ I - D H Σ I - δ H Σ I = (δ - δ H Σ) I - D H Σ I = Σ I - (1 - I Pm - H D) Σ I = I Pm Σ I + H D Σ I`
    intro j n hjn y
    -- Evaluate LHS
    have hLHS :
        ((triComp (triAdd I (triNeg (triCast (by decide) (triComp H (triComp Sig I))))) bKS).block j n hjn).fn y =
        (X j).add (((triComp I (triComp Pm (triComp Sig I))).block j n hjn).fn y)
                  (((triComp H (triComp D (triComp Sig I))).block j n hjn).fn y) := by
      rw [triComp_add_left _ _ bKS j n hjn y]
      dsimp [triAdd, grLinAdd]
      rw [triComp_neg_left _ bKS j n hjn y]
      dsimp [triNeg, grLinNeg]
      have t1 : ((triComp I bKS).block j n hjn).fn y =
          ((triComp I (triComp Pm (triComp Sig I))).block j n hjn).fn y :=
        triEq_comp_congr (triEq_refl I) (triEq_cast _ _) j n hjn y
      have t2 : ((triComp (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I))) bKS).block j n hjn).fn y =
          ((triComp H (triComp (triCast (d₂ := 2) (by decide) (triComp Sig (triComp I (triComp Pm Sig)))) I)).block j n hjn).fn y :=
        (triEq_trans (triEq_comp_congr (triEq_cast _ _) (triEq_cast _ _))
          (triEq_trans (triComp_assoc H (triComp Sig I) (triComp Pm (triComp Sig I)))
            (triEq_comp_congr (triEq_refl H)
              (triEq_trans (triComp_assoc Sig I (triComp Pm (triComp Sig I)))
                (triEq_trans (triEq_comp_congr (triEq_refl Sig)
                  (triEq_trans (triEq_comp_congr (triEq_refl I) (triEq_symm (triComp_assoc Pm Sig I)))
                    (triEq_symm (triComp_assoc I (triComp Pm Sig) I))))
                  (triEq_trans (triEq_symm (triComp_assoc Sig (triComp I (triComp Pm Sig)) I))
                    (triEq_comp_congr (triEq_symm (triEq_cast _ _)) (triEq_refl I)))))))) j n hjn y
      rw [t1, t2]
      congr 1
      -- Use master identity: `H (D Σ + Σ D + Σ I Pm Σ) I = 0` and `D I = 0`, so `-(H (Σ I Pm Σ) I) = H D Σ I`
      have hm := triEq_comp_congr (triEq_refl H) (triEq_comp_congr (bpl_master_identity S P) (triEq_refl I)) j n hjn y
      rw [triEq_comp_congr (triEq_refl H) (triComp_zero_left I) j n hjn y, triComp_zero_right H j n hjn y] at hm
      rw [triEq_comp_congr (triEq_refl H) (triComp_add_left _ _ I) j n hjn y,
          triComp_add_right H _ _ j n hjn y] at hm
      change (X j).add (((triComp H (triComp (triAdd (triComp D Sig) (triComp Sig D)) I)).block j n hjn).fn y) _ = _ at hm
      rw [triEq_comp_congr (triEq_refl H) (triComp_add_left _ _ I) j n hjn y,
          triComp_add_right H _ _ j n hjn y] at hm
      dsimp [triAdd, grLinAdd] at hm
      have hSDI : ((triComp H (triComp (triComp Sig D) I)).block j n hjn).fn y = (X j).zero :=
        (triEq_trans (triEq_comp_congr (triEq_refl H)
          (triEq_trans (triComp_assoc Sig D I)
            (triEq_trans (triEq_comp_congr (triEq_refl Sig) hDI) (triComp_zero_right Sig))))
          (triComp_zero_right H)) j n hjn y
      rw [hSDI, (X j).add_zero] at hm
      have hHDS : ((triComp H (triComp (triComp D Sig) I)).block j n hjn).fn y =
          ((triComp H (triComp D (triComp Sig I))).block j n hjn).fn y :=
        triEq_comp_congr (triEq_refl H) (triComp_assoc D Sig I) j n hjn y
      rw [hHDS] at hm
      exact (grVec_eq_neg_of_add_eq_zero (X j) hm).symm
    -- Evaluate RHS: `(D + δ)(I - H Σ I)`
    have hRHS :
        ((triComp (perturbedAInf S P).b (triAdd I (triNeg (triCast (by decide) (triComp H (triComp Sig I)))))).block j n hjn).fn y =
        (X j).add (((triComp I (triComp Pm (triComp Sig I))).block j n hjn).fn y)
                  (((triComp H (triComp D (triComp Sig I))).block j n hjn).fn y) := by
      dsimp [perturbedAInf]
      rw [triComp_add_left D P.delta _ j n hjn y]
      change (X j).add (((triComp D (triAdd I (triNeg (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I)))))).block j n hjn).fn y)
        (((triComp P.delta (triAdd I (triNeg (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I)))))).block j n hjn).fn y) = _
      rw [triComp_add_right D I _ j n hjn y,
          triComp_add_right P.delta I _ j n hjn y]
      dsimp [triAdd, grLinAdd]
      rw [hDI j n hjn y, show ((triZero Y X 1).block j n hjn).fn y = (X j).zero from rfl, (X j).zero_add,
          triComp_neg_right D _ j n hjn y,
          triComp_neg_right P.delta _ j n hjn y]
      dsimp [triNeg, grLinNeg]
      -- `δ I - δ H Σ I = (δ - δ H Σ) I = Σ I`
      have hSub : (X j).add (((triComp P.delta I).block j n hjn).fn y)
          ((X j).neg (((triComp P.delta (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I)))).block j n hjn).fn y)) =
          ((triComp Sig I).block j n hjn).fn y := by
        have tc : ((triComp P.delta (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I)))).block j n hjn).fn y =
            ((triComp (triCast (d₂ := 1) (by decide) (triComp P.delta (triComp H Sig))) I).block j n hjn).fn y :=
          (triEq_trans (triEq_comp_congr (triEq_refl P.delta) (triEq_cast _ _))
            (triEq_trans (triEq_comp_congr (triEq_refl P.delta) (triEq_symm (triComp_assoc H Sig I)))
              (triEq_trans (triEq_symm (triComp_assoc P.delta (triComp H Sig) I))
                (triEq_comp_congr (triEq_symm (triEq_cast _ _)) (triEq_refl I))))) j n hjn y
        rw [tc]
        have hstep := triEq_comp_congr (bplSigma_sub_left S P) (triEq_refl I) j n hjn y
        rw [triComp_add_left _ _ I j n hjn y] at hstep
        dsimp [triAdd, grLinAdd] at hstep
        rw [triComp_neg_left _ I j n hjn y] at hstep
        exact hstep
      rw [hSub]
      -- Now `-(D H Σ I) + Σ I`: use `D H + H D = 1 - I Pm`, so `-(D H) (Σ I) + Σ I = I Pm (Σ I) + H D (Σ I)`
      have hDH : ((triComp D (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I)))).block j n hjn).fn y =
          (S.dX j).fn ((S.h j).fn (((triComp Sig I).block j n hjn).fn y)) := by
        rw [triEq_comp_congr (triEq_refl D) (triEq_cast _ _) j n hjn y,
            triComp_diag_left S.dX _ j n hjn y,
            triComp_diag_left S.h _ j n hjn y]
      have hIP : ((triComp I (triComp Pm (triComp Sig I))).block j n hjn).fn y =
          (S.i j).fn ((S.p j).fn (((triComp Sig I).block j n hjn).fn y)) := by
        rw [triComp_diag_left S.i _ j n hjn y,
            triComp_diag_left S.p _ j n hjn y]
      have hHD : ((triComp H (triComp D (triComp Sig I))).block j n hjn).fn y =
          (S.h j).fn ((S.dX j).fn (((triComp Sig I).block j n hjn).fn y)) := by
        rw [triComp_diag_left S.h _ j n hjn y,
            triComp_diag_left S.dX _ j n hjn y]
      rw [hDH, hIP, hHD]
      let z := ((triComp Sig I).block j n hjn).fn y
      change (X j).add ((X j).neg ((S.dX j).fn ((S.h j).fn z))) z =
        (X j).add ((S.i j).fn ((S.p j).fn z)) ((S.h j).fn ((S.dX j).fn z))
      have hh := S.homotopy j z
      -- `dX(h z) + h(dX z) = z + -(i(p z))`, so `z = dX(h z) + (i(p z) + h(dX z))`
      have hz : z = (X j).add ((S.dX j).fn ((S.h j).fn z))
          ((X j).add ((S.i j).fn ((S.p j).fn z)) ((S.h j).fn ((S.dX j).fn z))) := by
        calc z = (X j).add z (X j).zero := ((X j).add_zero z).symm
             _ = (X j).add z ((X j).add ((X j).neg ((S.i j).fn ((S.p j).fn z))) ((S.i j).fn ((S.p j).fn z))) := by
                 rw [(X j).neg_add_cancel]
             _ = (X j).add ((X j).add z ((X j).neg ((S.i j).fn ((S.p j).fn z)))) ((S.i j).fn ((S.p j).fn z)) :=
                 ((X j).add_assoc _ _ _).symm
             _ = (X j).add ((X j).add ((S.dX j).fn ((S.h j).fn z)) ((S.h j).fn ((S.dX j).fn z))) ((S.i j).fn ((S.p j).fn z)) := by
                 rw [hh]
             _ = (X j).add ((S.dX j).fn ((S.h j).fn z)) ((X j).add ((S.i j).fn ((S.p j).fn z)) ((S.h j).fn ((S.dX j).fn z))) := by
                 rw [(X j).add_assoc, (X j).add_comm ((S.h j).fn ((S.dX j).fn z))]
      calc (X j).add ((X j).neg ((S.dX j).fn ((S.h j).fn z))) z
          = (X j).add ((X j).neg ((S.dX j).fn ((S.h j).fn z)))
              ((X j).add ((S.dX j).fn ((S.h j).fn z))
                ((X j).add ((S.i j).fn ((S.p j).fn z)) ((S.h j).fn ((S.dX j).fn z)))) :=
            congrArg ((X j).add _) hz
        _ = (X j).add ((S.i j).fn ((S.p j).fn z)) ((S.h j).fn ((S.dX j).fn z)) := by
            rw [← (X j).add_assoc, (X j).neg_add_cancel, (X j).zero_add]
    rw [hLHS, hRHS]

/-- The Kontsevich–Soibelman / HPL projection $G^{KS} = p - p \Sigma h : (X, d_X + \delta) \to M_{KS}$. -/
private def hplGKS {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) : BarAInfHom (perturbedAInf S P) (hplMKS S P) where
  map := triAdd (triDiag S.p) (triNeg (triCast (by decide) (triComp (triDiag S.p) (triComp (bplSigma S P) (triDiag S.h)))))
  comm := by
    let D := triDiag S.dX
    let I := triDiag S.i
    let Pm := triDiag S.p
    let H := triDiag S.h
    let Sig := bplSigma S P
    let bKS := (hplMKS S P).b
    have hPD : TriEq (triComp Pm D) (triZero X Y 1) := by
      intro j n hjn x
      rw [triComp_diag_diag S.p S.dX j n hjn x]
      by_cases h : j = n
      · subst h; rw [triDiag_block_eq]; exact S.p_dX j x
      · exact triDiag_block_ne _ hjn h x
    intro j n hjn x
    -- Evaluate RHS: `bKS (Pm - Pm Σ H) = Pm Σ I Pm - Pm Σ I Pm Σ H = Pm Σ I Pm + Pm Σ D H`
    have hRHS :
        ((triComp bKS (triAdd Pm (triNeg (triCast (by decide) (triComp Pm (triComp Sig H)))))).block j n hjn).fn x =
        (Y j).add (((triComp Pm (triComp Sig (triComp I Pm))).block j n hjn).fn x)
                  (((triComp Pm (triComp Sig (triComp D H))).block j n hjn).fn x) := by
      rw [triComp_add_right bKS _ _ j n hjn x]
      dsimp [triAdd, grLinAdd]
      rw [triComp_neg_right bKS _ j n hjn x]
      dsimp [triNeg, grLinNeg]
      have t1 : ((triComp bKS Pm).block j n hjn).fn x =
          ((triComp Pm (triComp Sig (triComp I Pm))).block j n hjn).fn x :=
        (triEq_trans (triEq_comp_congr (triEq_cast _ _) (triEq_refl Pm))
          (triEq_trans (triComp_assoc Pm (triComp Sig I) Pm)
            (triEq_comp_congr (triEq_refl Pm) (triComp_assoc Sig I Pm)))) j n hjn x
      have t2 : ((triComp bKS (triCast (d₂ := 0) (by decide) (triComp Pm (triComp Sig H)))).block j n hjn).fn x =
          ((triComp Pm (triComp (triCast (d₂ := 2) (by decide) (triComp Sig (triComp I (triComp Pm Sig)))) H)).block j n hjn).fn x :=
        (triEq_trans (triEq_comp_congr (triEq_cast _ _) (triEq_cast _ _))
          (triEq_trans (triComp_assoc Pm (triComp Sig I) (triComp Pm (triComp Sig H)))
            (triEq_comp_congr (triEq_refl Pm)
              (triEq_trans (triComp_assoc Sig I (triComp Pm (triComp Sig H)))
                (triEq_trans (triEq_comp_congr (triEq_refl Sig)
                  (triEq_trans (triEq_comp_congr (triEq_refl I) (triEq_symm (triComp_assoc Pm Sig H)))
                    (triEq_symm (triComp_assoc I (triComp Pm Sig) H))))
                  (triEq_trans (triEq_symm (triComp_assoc Sig (triComp I (triComp Pm Sig)) H))
                    (triEq_comp_congr (triEq_symm (triEq_cast _ _)) (triEq_refl H)))))))) j n hjn x
      rw [t1, t2]
      congr 1
      have hm := triEq_comp_congr (triEq_refl Pm) (triEq_comp_congr (bpl_master_identity S P) (triEq_refl H)) j n hjn x
      rw [triEq_comp_congr (triEq_refl Pm) (triComp_zero_left H) j n hjn x, triComp_zero_right Pm j n hjn x] at hm
      rw [triEq_comp_congr (triEq_refl Pm) (triComp_add_left _ _ H) j n hjn x,
          triComp_add_right Pm _ _ j n hjn x] at hm
      change (Y j).add (((triComp Pm (triComp (triAdd (triComp D Sig) (triComp Sig D)) H)).block j n hjn).fn x) _ = _ at hm
      rw [triEq_comp_congr (triEq_refl Pm) (triComp_add_left _ _ H) j n hjn x,
          triComp_add_right Pm _ _ j n hjn x] at hm
      dsimp [triAdd, grLinAdd] at hm
      have hPDS : ((triComp Pm (triComp (triComp D Sig) H)).block j n hjn).fn x = (Y j).zero :=
        (triEq_trans (triEq_symm (triComp_assoc Pm (triComp D Sig) H))
          (triEq_trans (triEq_comp_congr
            (triEq_trans (triEq_symm (triComp_assoc Pm D Sig))
              (triEq_trans (triEq_comp_congr hPD (triEq_refl Sig)) (triComp_zero_left Sig)))
            (triEq_refl H)) (triComp_zero_left H))) j n hjn x
      rw [hPDS, (Y j).zero_add] at hm
      have hSDH : ((triComp Pm (triComp (triComp Sig D) H)).block j n hjn).fn x =
          ((triComp Pm (triComp Sig (triComp D H))).block j n hjn).fn x :=
        triEq_comp_congr (triEq_refl Pm) (triComp_assoc Sig D H) j n hjn x
      rw [hSDH] at hm
      exact (grVec_eq_neg_of_add_eq_zero (Y j) hm).symm
    -- Evaluate LHS: `(Pm - Pm Σ H)(D + δ) = Pm δ - Pm Σ H δ - Pm Σ H D = Pm Σ - Pm Σ H D = Pm Σ (I Pm + D H)`
    have hLHS :
        ((triComp (triAdd Pm (triNeg (triCast (by decide) (triComp Pm (triComp Sig H))))) (perturbedAInf S P).b).block j n hjn).fn x =
        (Y j).add (((triComp Pm (triComp Sig (triComp I Pm))).block j n hjn).fn x)
                  (((triComp Pm (triComp Sig (triComp D H))).block j n hjn).fn x) := by
      dsimp [perturbedAInf]
      rw [triComp_add_right _ D P.delta j n hjn x]
      change (Y j).add (((triComp (triAdd Pm (triNeg (triCast (d₂ := 0) (by decide) (triComp Pm (triComp Sig H))))) D).block j n hjn).fn x)
        (((triComp (triAdd Pm (triNeg (triCast (d₂ := 0) (by decide) (triComp Pm (triComp Sig H))))) P.delta).block j n hjn).fn x) = _
      rw [triComp_add_left Pm _ D j n hjn x,
          triComp_add_left Pm _ P.delta j n hjn x]
      dsimp [triAdd, grLinAdd]
      rw [hPD j n hjn x, show ((triZero X Y 1).block j n hjn).fn x = (Y j).zero from rfl, (Y j).zero_add,
          triComp_neg_left _ D j n hjn x,
          triComp_neg_left _ P.delta j n hjn x]
      dsimp [triNeg, grLinNeg]
      -- `Pm δ - Pm Σ H δ = Pm (δ - Σ H δ) = Pm Σ`
      have hSub : (Y j).add (((triComp Pm P.delta).block j n hjn).fn x)
          ((Y j).neg (((triComp (triCast (d₂ := 0) (by decide) (triComp Pm (triComp Sig H))) P.delta).block j n hjn).fn x)) =
          ((triComp Pm Sig).block j n hjn).fn x := by
        have tc : ((triComp (triCast (d₂ := 0) (by decide) (triComp Pm (triComp Sig H))) P.delta).block j n hjn).fn x =
            ((triComp Pm (triCast (d₂ := 1) (by decide) (triComp Sig (triComp H P.delta)))).block j n hjn).fn x :=
          (triEq_trans (triEq_comp_congr (triEq_cast _ _) (triEq_refl P.delta))
            (triEq_trans (triComp_assoc Pm (triComp Sig H) P.delta)
              (triEq_comp_congr (triEq_refl Pm)
                (triEq_trans (triComp_assoc Sig H P.delta) (triEq_symm (triEq_cast _ _)))))) j n hjn x
        rw [tc]
        have hstep := triEq_comp_congr (triEq_refl Pm) (bplSigma_sub_right S P) j n hjn x
        rw [triComp_add_right Pm _ _ j n hjn x] at hstep
        dsimp [triAdd, grLinAdd] at hstep
        rw [triComp_neg_right Pm _ j n hjn x] at hstep
        exact hstep
      rw [hSub]
      -- `-(Pm Σ H D) + Pm Σ = Pm Σ (1 - H D) = Pm Σ (I Pm + D H)`
      have hHD : ((triComp (triCast (d₂ := 0) (by decide) (triComp Pm (triComp Sig H))) D).block j n hjn).fn x =
          ((triComp Pm Sig).block j n hjn).fn ((S.h n).fn ((S.dX n).fn x)) := by
        rw [triEq_comp_congr (triEq_cast _ _) (triEq_refl D) j n hjn x,
            triComp_diag_right _ S.dX j n hjn x,
            triEq_symm (triComp_assoc Pm Sig H) j n hjn _,
            triComp_diag_right _ S.h j n hjn _]
      have hIP : ((triComp Pm (triComp Sig (triComp I Pm))).block j n hjn).fn x =
          ((triComp Pm Sig).block j n hjn).fn ((S.i n).fn ((S.p n).fn x)) := by
        rw [triEq_symm (triComp_assoc Pm Sig (triComp I Pm)) j n hjn x,
            triEq_comp_congr (triEq_refl _) (triComp_diag_diag S.i S.p) j n hjn x,
            triComp_diag_right _ _ j n hjn x]
        rfl
      have hDH : ((triComp Pm (triComp Sig (triComp D H))).block j n hjn).fn x =
          ((triComp Pm Sig).block j n hjn).fn ((S.dX n).fn ((S.h n).fn x)) := by
        rw [triEq_symm (triComp_assoc Pm Sig (triComp D H)) j n hjn x,
            triEq_comp_congr (triEq_refl _) (triComp_diag_diag S.dX S.h) j n hjn x,
            triComp_diag_right _ _ j n hjn x]
        rfl
      rw [hHD, hIP, hDH]
      let f := (triComp Pm Sig).block j n hjn
      change (Y j).add ((Y j).neg (f.fn ((S.h n).fn ((S.dX n).fn x)))) (f.fn x) =
        (Y j).add (f.fn ((S.i n).fn ((S.p n).fn x))) (f.fn ((S.dX n).fn ((S.h n).fn x)))
      rw [← grLin_map_neg, ← f.map_add, ← f.map_add]
      congr 1
      have hh := S.homotopy n x
      have hx : x = (X n).add ((S.h n).fn ((S.dX n).fn x))
          ((X n).add ((S.i n).fn ((S.p n).fn x)) ((S.dX n).fn ((S.h n).fn x))) := by
        calc x = (X n).add x (X n).zero := ((X n).add_zero x).symm
             _ = (X n).add x ((X n).add ((X n).neg ((S.i n).fn ((S.p n).fn x))) ((S.i n).fn ((S.p n).fn x))) := by
                 rw [(X n).neg_add_cancel]
             _ = (X n).add ((X n).add x ((X n).neg ((S.i n).fn ((S.p n).fn x)))) ((S.i n).fn ((S.p n).fn x)) :=
                 ((X n).add_assoc _ _ _).symm
             _ = (X n).add ((X n).add ((S.dX n).fn ((S.h n).fn x)) ((S.h n).fn ((S.dX n).fn x))) ((S.i n).fn ((S.p n).fn x)) := by
                 rw [hh]
             _ = (X n).add ((S.h n).fn ((S.dX n).fn x)) ((X n).add ((S.i n).fn ((S.p n).fn x)) ((S.dX n).fn ((S.h n).fn x))) := by
                 rw [(X n).add_comm ((S.dX n).fn ((S.h n).fn x)), (X n).add_assoc,
                     (X n).add_comm ((S.dX n).fn ((S.h n).fn x))]
      calc (X n).add ((X n).neg ((S.h n).fn ((S.dX n).fn x))) x
          = (X n).add ((X n).neg ((S.h n).fn ((S.dX n).fn x)))
              ((X n).add ((S.h n).fn ((S.dX n).fn x))
                ((X n).add ((S.i n).fn ((S.p n).fn x)) ((S.dX n).fn ((S.h n).fn x)))) :=
            congrArg ((X n).add _) hx
        _ = (X n).add ((S.i n).fn ((S.p n).fn x)) ((S.dX n).fn ((S.h n).fn x)) := by
            rw [← (X n).add_assoc, (X n).neg_add_cancel, (X n).zero_add]
    rw [hLHS, hRHS]

private theorem hpl_GKS_comp_FKS {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triComp (hplGKS S P).map (hplFKS S P).map) (triId Y) := by
  let I := triDiag S.i
  let Pm := triDiag S.p
  let H := triDiag S.h
  let Sig := bplSigma S P
  have hPI : TriEq (triComp Pm I) (triId Y) := by
    intro j n hjn y
    rw [triComp_diag_diag S.p S.i j n hjn y]
    dsimp [triId]
    by_cases h : j = n
    · subst h; rw [dif_pos rfl, triDiag_block_eq]; exact S.p_i j y
    · rw [dif_neg h, triDiag_block_ne _ hjn h]; rfl
  have hPH : TriEq (triComp Pm H) (triZero X Y (-1)) := by
    intro j n hjn x
    rw [triComp_diag_diag S.p S.h j n hjn x]
    by_cases h : j = n
    · subst h; rw [triDiag_block_eq]; exact S.p_h j x
    · exact triDiag_block_ne _ hjn h x
  have hHI : TriEq (triComp H I) (triZero Y X (-1)) := by
    intro j n hjn y
    rw [triComp_diag_diag S.h S.i j n hjn y]
    by_cases h : j = n
    · subst h; rw [triDiag_block_eq]; exact S.h_i j y
    · exact triDiag_block_ne _ hjn h y
  have hHH : TriEq (triComp H H) (triZero X X (-2)) := by
    intro j n hjn x
    rw [triComp_diag_diag S.h S.h j n hjn x]
    by_cases h : j = n
    · subst h; rw [triDiag_block_eq]; exact S.h_sq j x
    · exact triDiag_block_ne _ hjn h x
  intro j n hjn y
  dsimp [hplGKS, hplFKS]
  rw [triComp_add_left _ _ _ j n hjn y]
  change (Y j).add (((triComp Pm (triAdd I (triNeg (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I)))))).block j n hjn).fn y)
    (((triComp (triNeg (triCast (d₂ := 0) (by decide) (triComp Pm (triComp Sig H)))) (triAdd I (triNeg (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I)))))).block j n hjn).fn y) = _
  rw [triComp_add_right Pm _ _ j n hjn y,
      triComp_neg_left _ _ j n hjn y]
  change (Y j).add
    ((Y j).add (((triComp Pm I).block j n hjn).fn y)
      (((triComp Pm (triNeg (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I))))).block j n hjn).fn y))
    ((Y j).neg (((triComp (triCast (d₂ := 0) (by decide) (triComp Pm (triComp Sig H)))
      (triAdd I (triNeg (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I)))))).block j n hjn).fn y)) = _
  rw [triComp_add_right _ I _ j n hjn y]
  dsimp [triAdd, grLinAdd]
  rw [hPI j n hjn y, triComp_neg_right Pm _ j n hjn y, triComp_neg_right _ _ j n hjn y]
  dsimp [triNeg, grLinNeg]
  -- All three cross terms vanish by `p h = 0`, `h i = 0`, `h^2 = 0`
  have z1 : ((triComp Pm (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I)))).block j n hjn).fn y = (Y j).zero :=
    (triEq_trans (triEq_comp_congr (triEq_refl Pm) (triEq_cast _ _))
      (triEq_trans (triEq_symm (triComp_assoc Pm H (triComp Sig I)))
        (triEq_trans (triEq_comp_congr hPH (triEq_refl _)) (triComp_zero_left _)))) j n hjn y
  have z2 : ((triComp (triCast (d₂ := 0) (by decide) (triComp Pm (triComp Sig H))) I).block j n hjn).fn y = (Y j).zero :=
    (triEq_trans (triEq_comp_congr (triEq_cast _ _) (triEq_refl I))
      (triEq_trans (triComp_assoc Pm (triComp Sig H) I)
        (triEq_trans (triEq_comp_congr (triEq_refl Pm)
          (triEq_trans (triComp_assoc Sig H I)
            (triEq_trans (triEq_comp_congr (triEq_refl Sig) hHI) (triComp_zero_right Sig))))
          (triComp_zero_right Pm)))) j n hjn y
  have z3 : ((triComp (triCast (d₂ := 0) (by decide) (triComp Pm (triComp Sig H)))
                      (triCast (d₂ := 0) (by decide) (triComp H (triComp Sig I)))).block j n hjn).fn y = (Y j).zero :=
    (triEq_trans (triEq_comp_congr (triEq_cast _ _) (triEq_cast _ _))
      (triEq_trans (triComp_assoc Pm (triComp Sig H) (triComp H (triComp Sig I)))
        (triEq_trans (triEq_comp_congr (triEq_refl Pm)
          (triEq_trans (triComp_assoc Sig H (triComp H (triComp Sig I)))
            (triEq_trans (triEq_comp_congr (triEq_refl Sig)
              (triEq_trans (triEq_symm (triComp_assoc H H (triComp Sig I)))
                (triEq_trans (triEq_comp_congr hHH (triEq_refl _)) (triComp_zero_left _))))
              (triComp_zero_right Sig))))
          (triComp_zero_right Pm)))) j n hjn y
  rw [z1, z2, z3, grVec_neg_zero, (Y j).add_zero, (Y j).add_zero, grVec_neg_zero, (Y j).add_zero]

private theorem hplFKS_diag {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) (n : Nat) (y : (Y n).carrier) :
    ((hplFKS S P).map.block n n (Nat.le_refl n)).fn y = (S.i n).fn y := by
  dsimp [hplFKS, triAdd, triNeg, triCast, grLinAdd, grLinNeg, grLinCast]
  rw [triDiag_block_eq, triComp_diag_left, triComp_diag_right, bplSigma_diag_zero,
      (S.h n).map_zero, grVec_neg_zero, (X n).add_zero]

private theorem hplGKS_diag {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) (n : Nat) (x : (X n).carrier) :
    ((hplGKS S P).map.block n n (Nat.le_refl n)).fn x = (S.p n).fn x := by
  dsimp [hplGKS, triAdd, triNeg, triCast, grLinAdd, grLinNeg, grLinCast]
  rw [triDiag_block_eq, triComp_diag_left, triComp_diag_right, bplSigma_diag_zero,
      (S.p n).map_zero, grVec_neg_zero, (Y n).add_zero]

/-! ## Section 5: Explicit Non-Formal Witness ($m_2 = 0$, $m_3 \neq 0$) over Every Field `k` -/

private def zeroGrVec (k : Type) [Field k] : GrVec k where
  carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  isHom := fun _ _ => True
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  neg_add_cancel := fun _ => rfl
  add_comm := fun _ _ => rfl
  smul_zero_right := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  isHom_zero := fun _ => trivial
  isHom_add := fun _ _ _ _ _ => trivial
  isHom_neg := fun _ _ _ => trivial

private def lineGrVec (k : Type) [Field k] (deg : Int) : GrVec k where
  carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  isHom := fun n x => n = deg ∨ x = 0
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_zero_right := fun _ => mul_zero _
  smul_add := fun _ _ _ => mul_add _ _ _
  isHom_zero := fun _ => Or.inr rfl
  isHom_add := fun n x y hx hy => by
    cases hx with
    | inl h => exact Or.inl h
    | inr hx0 =>
      cases hy with
      | inl h => exact Or.inl h
      | inr hy0 => right; rw [hx0, hy0, add_zero]
  isHom_neg := fun n x hx => by
    cases hx with
    | inl h => exact Or.inl h
    | inr hx0 => right; rw [hx0, neg_zero]

/-- Contractible 2-dimensional graded vector space $k_{(0)} \oplus k_{(1)}$ with $d(u,v) = (0,u)$
and $h(u,v) = (v,0)$. -/
private def pairGrVec (k : Type) [Field k] : GrVec k where
  carrier := k × k
  zero := (0, 0)
  add := fun a b => (a.1 + b.1, a.2 + b.2)
  neg := fun a => (-a.1, -a.2)
  smul := fun c a => (c * a.1, c * a.2)
  isHom := fun n a => (n = 0 ∧ a.2 = 0) ∨ (n = 1 ∧ a.1 = 0) ∨ (a.1 = 0 ∧ a.2 = 0)
  add_assoc := fun a b c => Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add := fun a => Prod.ext (zero_add _) (zero_add _)
  add_zero := fun a => Prod.ext (add_zero _) (add_zero _)
  neg_add_cancel := fun a => Prod.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm := fun a b => Prod.ext (add_comm _ _) (add_comm _ _)
  smul_zero_right := fun c => Prod.ext (mul_zero c) (mul_zero c)
  smul_add := fun c a b => Prod.ext (mul_add c a.1 b.1) (mul_add c a.2 b.2)
  isHom_zero := fun _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
  isHom_add := fun n a b ha hb => by
    rcases ha with ⟨hn, ha2⟩ | ⟨hn, ha1⟩ | ⟨ha1, ha2⟩
    · rcases hb with ⟨_, hb2⟩ | ⟨hn', _⟩ | ⟨_, hb2⟩
      · left; exact ⟨hn, by rw [ha2, hb2, add_zero]⟩
      · exact absurd (hn.symm.trans hn') (by decide)
      · left; exact ⟨hn, by rw [ha2, hb2, add_zero]⟩
    · rcases hb with ⟨hn', _⟩ | ⟨_, hb1⟩ | ⟨hb1, _⟩
      · exact absurd (hn.symm.trans hn') (by decide)
      · right; left; exact ⟨hn, by rw [ha1, hb1, add_zero]⟩
      · right; left; exact ⟨hn, by rw [ha1, hb1, add_zero]⟩
    · rcases hb with ⟨hn, hb2⟩ | ⟨hn, hb1⟩ | ⟨hb1, hb2⟩
      · left; exact ⟨hn, by rw [ha2, hb2, zero_add]⟩
      · right; left; exact ⟨hn, by rw [ha1, hb1, zero_add]⟩
      · right; right; exact ⟨by rw [ha1, hb1, zero_add], by rw [ha2, hb2, zero_add]⟩
  isHom_neg := fun n a ha => by
    rcases ha with ⟨hn, ha2⟩ | ⟨hn, ha1⟩ | ⟨ha1, ha2⟩
    · left; exact ⟨hn, by rw [ha2, neg_zero]⟩
    · right; left; exact ⟨hn, by rw [ha1, neg_zero]⟩
    · right; right; exact ⟨by rw [ha1, neg_zero], by rw [ha2, neg_zero]⟩

private def witX (k : Type) [Field k] : LenGrVec k
  | 0 => lineGrVec k 1
  | 1 => pairGrVec k
  | 2 => lineGrVec k 0
  | _ + 3 => zeroGrVec k

private def witY (k : Type) [Field k] : LenGrVec k
  | 0 => lineGrVec k 1
  | 1 => zeroGrVec k
  | 2 => lineGrVec k 0
  | _ + 3 => zeroGrVec k

private def pairD (k : Type) [Field k] : GrLin (pairGrVec k) (pairGrVec k) 1 where
  fn := fun a => (0, a.1)
  map_zero := rfl
  map_add := fun _ _ => Prod.ext (zero_add 0).symm rfl
  map_smul := fun c _ => Prod.ext (mul_zero c).symm rfl
  map_hom := fun n a ha => by
    rcases ha with ⟨hn, _⟩ | ⟨_, ha1⟩ | ⟨ha1, _⟩
    · right; left; exact ⟨by rw [hn]; decide, rfl⟩
    · right; right; exact ⟨rfl, ha1⟩
    · right; right; exact ⟨rfl, ha1⟩

private def pairH (k : Type) [Field k] : GrLin (pairGrVec k) (pairGrVec k) (-1) where
  fn := fun a => (a.2, 0)
  map_zero := rfl
  map_add := fun _ _ => Prod.ext rfl (zero_add 0).symm
  map_smul := fun c _ => Prod.ext rfl (mul_zero c).symm
  map_hom := fun n a ha => by
    rcases ha with ⟨_, ha2⟩ | ⟨hn, _⟩ | ⟨_, ha2⟩
    · right; right; exact ⟨ha2, rfl⟩
    · left; exact ⟨by rw [hn]; decide, rfl⟩
    · right; right; exact ⟨ha2, rfl⟩

private def witSDR (k : Type) [Field k] : BarSDR (witX k) (witY k) where
  dX := fun
    | 1 => pairD k
    | n => grLinZero (witX k n) (witX k n) 1
  i := fun
    | 0 => grLinId (lineGrVec k 1)
    | 1 => grLinZero (zeroGrVec k) (pairGrVec k) 0
    | 2 => grLinId (lineGrVec k 0)
    | _ + 3 => grLinId (zeroGrVec k)
  p := fun
    | 0 => grLinId (lineGrVec k 1)
    | 1 => grLinZero (pairGrVec k) (zeroGrVec k) 0
    | 2 => grLinId (lineGrVec k 0)
    | _ + 3 => grLinId (zeroGrVec k)
  h := fun
    | 1 => pairH k
    | n => grLinZero (witX k n) (witX k n) (-1)
  dX_sq := fun n x => by
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  dX_i := fun n y => by
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  p_dX := fun n x => by
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  p_i := fun n y => by
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  homotopy := fun n x => by
    cases n with
    | zero =>
      let x' : k := x
      change (0 + 0 : k) = x' + -x'
      rw [zero_add, add_comm, neg_add_cancel]
    | succ n =>
      cases n with
      | zero =>
        let x' : k × k := x
        change ((0 : k) + x'.1, x'.2 + (0 : k)) = (x'.1 + -(0 : k), x'.2 + -(0 : k))
        exact Prod.ext
          (by change (0 : k) + x'.1 = x'.1 + -(0 : k); rw [zero_add, neg_zero, add_zero])
          (by change x'.2 + (0 : k) = x'.2 + -(0 : k); rw [add_zero, neg_zero, add_zero])
      | succ n =>
        cases n with
        | zero =>
          let x' : k := x
          change (0 + 0 : k) = x' + -x'
          rw [zero_add, add_comm, neg_add_cancel]
        | succ _ => rfl
  h_sq := fun n x => by
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  h_i := fun n y => by
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  p_h := fun n x => by
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl

private def delta12 (k : Type) [Field k] : GrLin (lineGrVec k 0) (pairGrVec k) 1 where
  fn := fun a => (0, a)
  map_zero := rfl
  map_add := fun _ _ => Prod.ext (zero_add 0).symm rfl
  map_smul := fun c _ => Prod.ext (mul_zero c).symm rfl
  map_hom := fun n a ha => by
    cases ha with
    | inl hn => right; left; exact ⟨by rw [hn]; decide, rfl⟩
    | inr ha0 => right; right; exact ⟨rfl, ha0⟩

private def delta01 (k : Type) [Field k] : GrLin (pairGrVec k) (lineGrVec k 1) 1 where
  fn := fun a => a.1
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_hom := fun n a ha => by
    rcases ha with ⟨hn, _⟩ | ⟨_, ha1⟩ | ⟨ha1, _⟩
    · left; rw [hn]; decide
    · right; exact ha1
    · right; exact ha1

private def witDelta (k : Type) [Field k] : TriMap (witX k) (witX k) 1 where
  block := fun j n _ =>
    match j, n with
    | 0, 1 => delta01 k
    | 1, 2 => delta12 k
    | j', n' => grLinZero (witX k n') (witX k j') 1

private def witPert (k : Type) [Field k] : StrictPert (witSDR k) where
  delta := witDelta k
  strict_diag := fun n x => by
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  pert_sq := by
    let Dp := triAdd (triDiag (witSDR k).dX) (witDelta k)
    have hstep : ∀ (j r n : Nat) (hjr : j ≤ r) (hrn : r ≤ n) (x : (witX k n).carrier),
        (Dp.block j r hjr).fn ((Dp.block r n hrn).fn x) = (witX k j).zero := by
      intro j r n hjr hrn x
      have h0 : ∀ (a b : Nat) (hab : a ≤ b) (v : (witX k b).carrier),
          (Dp.block a b hab).fn v =
          (witX k a).add (((triDiag (witSDR k).dX).block a b hab).fn v) ((witDelta k |>.block a b hab).fn v) :=
        fun _ _ _ _ => rfl
      cases j with
      | zero =>
        cases r with
        | zero =>
          rw [h0 0 0, triDiag_block_eq]
          change (0 : k) + (0 : k) = (0 : k); exact zero_add 0
        | succ r =>
          cases r with
          | zero =>
            rw [h0 0 1, triDiag_block_ne _ _ (by decide)]
            change (0 : k) + ((Dp.block 1 n hrn).fn x).1 = (0 : k)
            rw [h0 1 n]
            cases n with
            | zero => exact absurd hrn (by decide)
            | succ n =>
              cases n with
              | zero =>
                rw [triDiag_block_eq]
                change (0 : k) + ((0 : k) + (0 : k)) = (0 : k)
                rw [zero_add, zero_add]
              | succ n =>
                cases n with
                | zero =>
                  rw [triDiag_block_ne _ _ (by decide)]
                  change (0 : k) + ((0 : k) + (0 : k)) = (0 : k)
                  rw [zero_add, zero_add]
                | succ _ =>
                  rw [triDiag_block_ne _ _ (fun h => by injection h with h; exact Nat.noConfusion h)]
                  change (0 : k) + ((0 : k) + (0 : k)) = (0 : k)
                  rw [zero_add, zero_add]
          | succ r =>
            rw [h0 0 (r + 2), triDiag_block_ne _ _ (fun h => Nat.noConfusion h)]
            change (0 : k) + (0 : k) = (0 : k); exact zero_add 0
      | succ j =>
        cases j with
        | zero =>
          cases r with
          | zero => exact absurd hjr (by decide)
          | succ r =>
            cases r with
            | zero =>
              rw [h0 1 1, triDiag_block_eq]
              have hr1 : ((Dp.block 1 n hrn).fn x).1 = (0 : k) := by
                rw [h0 1 n]
                cases n with
                | zero => exact absurd hrn (by decide)
                | succ n =>
                  cases n with
                  | zero =>
                    rw [triDiag_block_eq]
                    change (0 : k) + (0 : k) = (0 : k); exact zero_add 0
                  | succ n =>
                    cases n with
                    | zero =>
                      rw [triDiag_block_ne _ _ (by decide)]
                      change (0 : k) + (0 : k) = (0 : k); exact zero_add 0
                    | succ _ =>
                      rw [triDiag_block_ne _ _ (fun h => by injection h with h; exact Nat.noConfusion h)]
                      change (0 : k) + (0 : k) = (0 : k); exact zero_add 0
              change ((0 : k) + (0 : k), ((Dp.block 1 n hrn).fn x).1 + (0 : k)) = ((0 : k), (0 : k))
              rw [hr1, zero_add]
            | succ r =>
              cases r with
              | zero =>
                rw [h0 1 2, triDiag_block_ne _ _ (by decide)]
                have hr2 : (Dp.block 2 n hrn).fn x = (0 : k) := by
                  rw [h0 2 n]
                  cases n with
                  | zero => exact absurd hrn (by decide)
                  | succ n =>
                    cases n with
                    | zero => exact absurd hrn (by decide)
                    | succ n =>
                      cases n with
                      | zero =>
                        rw [triDiag_block_eq]
                        change (0 : k) + (0 : k) = (0 : k); exact zero_add 0
                      | succ _ =>
                        rw [triDiag_block_ne _ _ (fun h => by injection h with h; injection h with h; exact Nat.noConfusion h)]
                        change (0 : k) + (0 : k) = (0 : k); exact zero_add 0
                let v : k := (Dp.block 2 n hrn).fn x
                change ((0 : k) + (0 : k), (0 : k) + v) = ((0 : k), (0 : k))
                have hv : v = 0 := hr2
                rw [hv, zero_add]
              | succ r =>
                rw [h0 1 (r + 3), triDiag_block_ne _ _ (fun h => by injection h with h; exact Nat.noConfusion h)]
                change ((0 : k) + (0 : k), (0 : k) + (0 : k)) = ((0 : k), (0 : k))
                rw [zero_add]
        | succ j =>
          cases j with
          | zero =>
            rw [h0 2 r]
            by_cases h2r : 2 = r
            · subst h2r; rw [triDiag_block_eq]
              change (0 : k) + (0 : k) = (0 : k); exact zero_add 0
            · rw [triDiag_block_ne _ _ h2r]
              change (0 : k) + (0 : k) = (0 : k); exact zero_add 0
          | succ _ => rfl
    intro j n hjn x
    rw [triComp_fn]
    apply vecSum_zero; intro m _
    split
    · next hle => exact hstep j (j + m) n (Nat.le_add_right j m) hle x
    · rfl

private theorem wit_massey_nonzero (k : Type) [Field k] :
    (((hplMKS (witSDR k) (witPert k)).b.block 0 2 (by decide)).fn (1 : k)) ≠ (witY k 0).zero := by
  let oneX : (witX k 2).carrier := (1 : k)
  let oneY : (witY k 2).carrier := (1 : k)
  let e01 : (witX k 1).carrier := ((0 : k), (1 : k))
  let e10 : (witX k 1).carrier := ((1 : k), (0 : k))
  let m1 : (witX k 0).carrier := (-1 : k)
  -- Use `Σ = δ - δ H Σ` at `(1, 2)` and `(0, 2)`
  have hS12 : ((bplSigma (witSDR k) (witPert k)).block 1 2 (by decide)).fn oneX = e01 := by
    have h := (bplSigma_sub_left (witSDR k) (witPert k) 1 2 (by decide) oneX).symm
    rw [h]
    dsimp [triAdd, triNeg, triCast, grLinAdd, grLinNeg, grLinCast]
    rw [triComp_fn]
    dsimp [vecSum]
    rw [(witPert k).strict_diag 1, triComp_diag_left, bplSigma_diag_zero]
    change ((0 : k) + -(((0 : k) + (0 : k)) + (0 : k)), (1 : k) + -(((0 : k) + (0 : k)) + (0 : k))) = ((0 : k), (1 : k))
    exact Prod.ext
      (by change (0 : k) + -(((0 : k) + (0 : k)) + (0 : k)) = (0 : k); rw [zero_add, zero_add, zero_add, neg_zero])
      (by change (1 : k) + -(((0 : k) + (0 : k)) + (0 : k)) = (1 : k); rw [zero_add, zero_add, neg_zero, add_zero])
  have hS02 : ((bplSigma (witSDR k) (witPert k)).block 0 2 (by decide)).fn oneX = m1 := by
    have h := (bplSigma_sub_left (witSDR k) (witPert k) 0 2 (by decide) oneX).symm
    rw [h]
    dsimp [triAdd, triNeg, triCast, grLinAdd, grLinNeg, grLinCast]
    rw [triComp_fn]
    dsimp [vecSum]
    rw [(witPert k).strict_diag 0]
    have hm1 : ((triComp (triDiag (witSDR k).h) (bplSigma (witSDR k) (witPert k))).block 1 2 (by decide)).fn oneX =
        e10 := by
      rw [triComp_diag_left, hS12]; rfl
    rw [hm1]
    have hm2 : ((triComp (triDiag (witSDR k).h) (bplSigma (witSDR k) (witPert k))).block 2 2 (by decide)).fn oneX =
        (witX k 2).zero := by
      rw [triComp_diag_left, bplSigma_diag_zero]; rfl
    rw [hm2]
    change (0 : k) + -((((0 : k) + (0 : k)) + (1 : k)) + (0 : k)) = (-1 : k)
    rw [zero_add, zero_add, add_zero, zero_add]
  have hb02 : (((hplMKS (witSDR k) (witPert k)).b.block 0 2 (by decide)).fn oneY) = (-1 : k) := by
    dsimp [hplMKS, triCast, grLinCast]
    rw [triComp_diag_left, triComp_diag_right]
    exact hS02
  change (((hplMKS (witSDR k) (witPert k)).b.block 0 2 (by decide)).fn oneY) ≠ (witY k 0).zero
  rw [hb02]
  intro hneg1
  have h10 : (1 : k) = 0 := by
    have := congrArg (fun z : k => -z) hneg1
    dsimp [witY, lineGrVec] at this
    rw [neg_neg, neg_zero] at this
    exact this
  exact field_one_ne_zero h10

end OMA.P_mo_130848

/-! ## Section 6: Main Theorem Verification -/

open OMA.S_mo_130848
open OMA.P_mo_130848

theorem OMA.solution : type_of% @OMA.S_mo_130848.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: All-arity $A_\infty$-Invertibility
    intro k _ X Y A B F inv
    exact barAInfHom_inv F inv
  · -- Part 2: Direct $A_\infty$-isomorphism between two models
    intro k _ X Y A MK MKS FK GKS inv
    let Phi := barAInfHomComp GKS FK
    obtain ⟨Psi, hRL, hLR, _⟩ := barAInfHom_inv Phi inv
    exact ⟨Phi, Psi, triEq_refl _, hRL, hLR⟩
  · -- Part 3: Homological Perturbation minimal model & direct comparison with Kadeishvili
    intro k _ X Y S P
    refine ⟨hplMKS S P, hplFKS S P, hplGKS S P,
      hplMKS_minimal S P, hpl_GKS_comp_FKS S P,
      hplFKS_diag S P, hplGKS_diag S P, ?_⟩
    intro MK FK hdiag
    let Phi := barAInfHomComp (hplGKS S P) FK
    have hPhi_diag : ∀ n y, (Phi.map.block n n (Nat.le_refl n)).fn y = y := by
      intro n y
      dsimp [Phi, barAInfHomComp]
      rw [triComp_block_diag, hplGKS_diag, hdiag n y]
    let invPhi : DiagInv Phi.map :=
      { inv := fun n => grLinId (Y n)
        left_inv := fun n y => hPhi_diag n y
        right_inv := fun n y => hPhi_diag n y }
    obtain ⟨Psi, hRL, hLR, _⟩ := barAInfHom_inv Phi invPhi
    exact ⟨Phi, Psi, triEq_refl _, hPhi_diag, hRL, hLR⟩
  · -- Part 4: Explicit non-formal witness ($m_2 = 0$, $m_3 \neq 0$) over every field `k`
    intro k _
    refine ⟨witX k, witY k, witSDR k, witPert k,
      hplMKS (witSDR k) (witPert k),
      hplFKS (witSDR k) (witPert k),
      hplGKS (witSDR k) (witPert k),
      hplMKS_minimal (witSDR k) (witPert k),
      hpl_GKS_comp_FKS (witSDR k) (witPert k),
      ?_, ⟨(1 : k), wit_massey_nonzero k⟩⟩
    intro x
    dsimp [hplMKS, triCast, grLinCast]
    rw [triComp_diag_left, triComp_diag_right]
    change ((witSDR k).p 0).fn (((bplSigma (witSDR k) (witPert k)).block 0 1 (by decide)).fn (witX k 1).zero) = (witY k 0).zero
    rw [((bplSigma (witSDR k) (witPert k)).block 0 1 (by decide)).map_zero, ((witSDR k).p 0).map_zero]
