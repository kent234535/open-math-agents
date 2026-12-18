/-
First-principles constructive proof of MathOverflow 152982:
"Commutators for quantum Lie algebras"

All helper definitions and lemmas are `private` and reachable from `OMA.solution`.
Zero `Classical.choice` and zero `Quot.sound` are used.
-/

import OMAStatements.S_mo_152982

open OMA.S_mo_152982

/-! ### Section 1: Constructive Linear Algebra on Free Z-Modules -/

private lemma linEq_refl {I : Type} [DecidableEq I] (v : LinComb I) : LinEq v v :=
  fun _ => rfl

private lemma linEq_symm {I : Type} [DecidableEq I] {v w : LinComb I}
    (h : LinEq v w) : LinEq w v :=
  fun i => (h i).symm

private lemma linEq_trans {I : Type} [DecidableEq I] {u v w : LinComb I}
    (h1 : LinEq u v) (h2 : LinEq v w) : LinEq u w :=
  fun i => (h1 i).trans (h2 i)

private lemma linMapEq_symm {I J : Type} [DecidableEq J] {f g : LinMap I J}
    (h : LinMapEq f g) : LinMapEq g f :=
  fun i => linEq_symm (h i)

private lemma linMapEq_trans {I J : Type} [DecidableEq J] {f g h : LinMap I J}
    (h1 : LinMapEq f g) (h2 : LinMapEq g h) : LinMapEq f h :=
  fun i => linEq_trans (h1 i) (h2 i)

private lemma coeffAt_nil {I : Type} [DecidableEq I] (i : I) :
    coeffAt ([] : LinComb I) i = 0 := rfl

private lemma coeffAt_cons {I : Type} [DecidableEq I] (c : Int) (x : I) (v : LinComb I) (i : I) :
    coeffAt ((c, x) :: v) i = (if x = i then c else 0) + coeffAt v i := by
  dsimp only [coeffAt, List.foldr]
  split
  · rfl
  · omega

private lemma coeffAt_basis {I : Type} [DecidableEq I] (x i : I) :
    coeffAt (basis x) i = if x = i then 1 else 0 := by
  rw [basis, coeffAt_cons, coeffAt_nil, Int.add_zero]

private lemma coeffAt_addComb {I : Type} [DecidableEq I] (v w : LinComb I) (i : I) :
    coeffAt (addComb v w) i = coeffAt v i + coeffAt w i := by
  induction v with
  | nil =>
    change coeffAt w i = 0 + coeffAt w i
    omega
  | cons p rest ih =>
    change coeffAt (p :: addComb rest w) i = coeffAt (p :: rest) i + coeffAt w i
    rw [coeffAt_cons, coeffAt_cons, ih]
    omega

private lemma coeffAt_scaleComb {I : Type} [DecidableEq I] (c : Int) (v : LinComb I) (i : I) :
    coeffAt (scaleComb c v) i = c * coeffAt v i := by
  induction v with
  | nil =>
    change 0 = c * 0
    omega
  | cons p rest ih =>
    change coeffAt ((c * p.1, p.2) :: scaleComb c rest) i = c * coeffAt (p :: rest) i
    rw [coeffAt_cons, coeffAt_cons, ih, Int.mul_add]
    split <;> simp

private lemma coeffAt_negComb {I : Type} [DecidableEq I] (v : LinComb I) (i : I) :
    coeffAt (negComb v) i = - coeffAt v i := by
  rw [negComb, coeffAt_scaleComb]
  omega

private lemma coeffAt_subComb {I : Type} [DecidableEq I] (v w : LinComb I) (i : I) :
    coeffAt (subComb v w) i = coeffAt v i - coeffAt w i := by
  rw [subComb, coeffAt_addComb, coeffAt_negComb]
  omega

private lemma linEq_add_congr {I : Type} [DecidableEq I] {v₁ v₂ w₁ w₂ : LinComb I}
    (hv : LinEq v₁ v₂) (hw : LinEq w₁ w₂) : LinEq (addComb v₁ w₁) (addComb v₂ w₂) := by
  intro i
  rw [coeffAt_addComb, coeffAt_addComb, hv i, hw i]

private lemma linEq_scale_congr {I : Type} [DecidableEq I] (c : Int) {v₁ v₂ : LinComb I}
    (hv : LinEq v₁ v₂) : LinEq (scaleComb c v₁) (scaleComb c v₂) := by
  intro i
  rw [coeffAt_scaleComb, coeffAt_scaleComb, hv i]

private lemma linEq_sub_congr {I : Type} [DecidableEq I] {v₁ v₂ w₁ w₂ : LinComb I}
    (hv : LinEq v₁ v₂) (hw : LinEq w₁ w₂) : LinEq (subComb v₁ w₁) (subComb v₂ w₂) := by
  intro i
  rw [coeffAt_subComb, coeffAt_subComb, hv i, hw i]

private lemma coeffAt_bindLin_nil {I J : Type} [DecidableEq J] (f : LinMap I J) (j : J) :
    coeffAt (bindLin [] f) j = 0 := rfl

private lemma coeffAt_bindLin_cons {I J : Type} [DecidableEq J]
    (c : Int) (x : I) (v : LinComb I) (f : LinMap I J) (j : J) :
    coeffAt (bindLin ((c, x) :: v) f) j = c * coeffAt (f x) j + coeffAt (bindLin v f) j := by
  change coeffAt (addComb (scaleComb c (f x)) (bindLin v f)) j = _
  rw [coeffAt_addComb, coeffAt_scaleComb]

private lemma coeffAt_bindLin_addComb {I J : Type} [DecidableEq J]
    (v w : LinComb I) (f : LinMap I J) (j : J) :
    coeffAt (bindLin (addComb v w) f) j = coeffAt (bindLin v f) j + coeffAt (bindLin w f) j := by
  induction v with
  | nil =>
    change coeffAt (bindLin w f) j = 0 + coeffAt (bindLin w f) j
    omega
  | cons p rest ih =>
    change coeffAt (bindLin (p :: addComb rest w) f) j = _
    rw [coeffAt_bindLin_cons, coeffAt_bindLin_cons, ih]
    omega

private lemma coeffAt_bindLin_scaleComb {I J : Type} [DecidableEq J]
    (c : Int) (v : LinComb I) (f : LinMap I J) (j : J) :
    coeffAt (bindLin (scaleComb c v) f) j = c * coeffAt (bindLin v f) j := by
  induction v with
  | nil =>
    change 0 = c * 0
    omega
  | cons p rest ih =>
    change coeffAt (bindLin ((c * p.1, p.2) :: scaleComb c rest) f) j = _
    rw [coeffAt_bindLin_cons, coeffAt_bindLin_cons, ih, Int.mul_add, Int.mul_assoc]

private lemma coeffAt_bindLin_negComb {I J : Type} [DecidableEq J]
    (v : LinComb I) (f : LinMap I J) (j : J) :
    coeffAt (bindLin (negComb v) f) j = - coeffAt (bindLin v f) j := by
  rw [negComb, coeffAt_bindLin_scaleComb]
  omega

private lemma coeffAt_bindLin_subComb {I J : Type} [DecidableEq J]
    (v w : LinComb I) (f : LinMap I J) (j : J) :
    coeffAt (bindLin (subComb v w) f) j = coeffAt (bindLin v f) j - coeffAt (bindLin w f) j := by
  rw [subComb, coeffAt_bindLin_addComb, coeffAt_bindLin_negComb]
  omega

private lemma bindLin_basis {I J : Type} [DecidableEq J] (i : I) (f : LinMap I J) :
    LinEq (bindLin (basis i) f) (f i) := by
  intro j
  rw [basis, coeffAt_bindLin_cons, coeffAt_bindLin_nil]
  omega

private lemma bindLin_id {I : Type} [DecidableEq I] (v : LinComb I) :
    LinEq (bindLin v idLin) v := by
  induction v with
  | nil => exact linEq_refl []
  | cons p rest ih =>
    intro i
    rw [coeffAt_bindLin_cons, coeffAt_cons, ih i]
    dsimp only [idLin]
    rw [coeffAt_basis]
    split <;> omega

private lemma bindLin_assoc {I J K : Type} [DecidableEq K]
    (v : LinComb I) (f : LinMap I J) (g : LinMap J K) :
    LinEq (bindLin (bindLin v f) g) (bindLin v (fun i => bindLin (f i) g)) := by
  induction v with
  | nil => exact linEq_refl []
  | cons p rest ih =>
    intro k
    change coeffAt (bindLin (addComb (scaleComb p.1 (f p.2)) (bindLin rest f)) g) k = _
    rw [coeffAt_bindLin_addComb, coeffAt_bindLin_scaleComb, coeffAt_bindLin_cons, ih k]

private lemma bindLin_congr_right {I J : Type} [DecidableEq J]
    (v : LinComb I) {f g : LinMap I J} (h : ∀ i, LinEq (f i) (g i)) :
    LinEq (bindLin v f) (bindLin v g) := by
  induction v with
  | nil => exact linEq_refl []
  | cons p rest ih =>
    intro j
    rw [coeffAt_bindLin_cons, coeffAt_bindLin_cons, h p.2 j, ih j]

/-- Duplicate-free list predicate for constructive finite-support summation. -/
private inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {a : α} {l : List α} : a ∉ l → NoDup l → NoDup (a :: l)

/-- Constructive deduplication of a list with decidable equality. -/
private def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

private lemma mem_dedup {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons a rest ih =>
    dsimp only [dedup]
    split
    · rename_i ha
      constructor
      · intro hx; exact List.mem_cons_of_mem a (ih.mp hx)
      · intro hx
        cases hx with
        | head => exact ih.mpr ha
        | tail _ h => exact ih.mpr h
    · constructor
      · intro hx
        cases hx with
        | head => exact List.Mem.head rest
        | tail _ h => exact List.mem_cons_of_mem a (ih.mp h)
      · intro hx
        cases hx with
        | head => exact List.Mem.head _
        | tail _ h => exact List.mem_cons_of_mem a (ih.mpr h)

private lemma nodup_dedup {α : Type} [DecidableEq α] (l : List α) : NoDup (dedup l) := by
  induction l with
  | nil => exact NoDup.nil
  | cons a rest ih =>
    dsimp only [dedup]
    split
    · exact ih
    · rename_i hna
      exact NoDup.cons (fun h => hna ((mem_dedup rest a).mp h)) ih

/-- Sum of an integer function over a list. -/
private def sumList {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

private lemma sumList_zero {α : Type} (l : List α) (f : α → Int) (hf : ∀ x, x ∈ l → f x = 0) :
    sumList l f = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    change f a + sumList rest f = 0
    rw [hf a (List.Mem.head rest), ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
    omega

private lemma sumList_add {α : Type} (l : List α) (f g : α → Int) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    change (f a + g a) + sumList rest (fun x => f x + g x) =
      (f a + sumList rest f) + (g a + sumList rest g)
    rw [ih]
    omega

private lemma sumList_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x, x ∈ l → f x = g x) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    change f a + sumList rest f = g a + sumList rest g
    rw [h a (List.Mem.head rest), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma sumList_ite_eq {α : Type} [DecidableEq α] (l : List α) (hnd : NoDup l)
    (a : α) (ha : a ∈ l) (val : α → Int) :
    sumList l (fun x => if a = x then val x else 0) = val a := by
  induction hnd with
  | nil => cases ha
  | @cons b rest hnb hnd' ih =>
    change (if a = b then val b else 0) + sumList rest (fun x => if a = x then val x else 0) = val a
    cases ha with
    | head =>
      rw [if_pos rfl]
      have hz : sumList rest (fun x => if a = x then val x else 0) = 0 := by
        apply sumList_zero
        intro x hx
        rw [if_neg]
        intro hax
        exact hnb (hax ▸ hx)
      rw [hz]
      omega
    | tail _ hmem =>
      have hne : a ≠ b := fun h => hnb (h ▸ hmem)
      rw [if_neg hne, ih hmem]
      omega

private lemma coeffAt_bindLin_eq_sumList {I J : Type} [DecidableEq I] [DecidableEq J]
    (L : List I) (hnd : NoDup L) (v : LinComb I) (hsupp : ∀ p, p ∈ v → p.2 ∈ L)
    (f : LinMap I J) (j : J) :
    coeffAt (bindLin v f) j = sumList L (fun i => coeffAt v i * coeffAt (f i) j) := by
  induction v with
  | nil =>
    rw [coeffAt_bindLin_nil]
    symm
    apply sumList_zero
    intro x _
    rw [coeffAt_nil]
    omega
  | cons p rest ih =>
    rw [coeffAt_bindLin_cons, ih (fun q hq => hsupp q (List.mem_cons_of_mem p hq))]
    have hmem : p.2 ∈ L := hsupp p (List.Mem.head rest)
    have hsplit : sumList L (fun i => coeffAt (p :: rest) i * coeffAt (f i) j) =
        sumList L (fun i => (if p.2 = i then p.1 * coeffAt (f i) j else 0) +
          coeffAt rest i * coeffAt (f i) j) := by
      apply sumList_congr
      intro i _
      rw [coeffAt_cons, Int.add_mul]
      split <;> simp
    rw [hsplit, sumList_add, sumList_ite_eq L hnd p.2 hmem (fun i => p.1 * coeffAt (f i) j)]

private lemma bindLin_congr_left {I J : Type} [DecidableEq I] [DecidableEq J]
    {v w : LinComb I} (h : LinEq v w) (f : LinMap I J) :
    LinEq (bindLin v f) (bindLin w f) := by
  intro j
  let L := dedup (v.map Prod.snd ++ w.map Prod.snd)
  have hnd : NoDup L := nodup_dedup _
  have hv : ∀ p, p ∈ v → p.2 ∈ L := by
    intro p hp
    exact (mem_dedup _ _).mpr (List.mem_append_left _ (List.mem_map_of_mem hp))
  have hw : ∀ p, p ∈ w → p.2 ∈ L := by
    intro p hp
    exact (mem_dedup _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
  rw [coeffAt_bindLin_eq_sumList L hnd v hv f j, coeffAt_bindLin_eq_sumList L hnd w hw f j]
  apply sumList_congr
  intro i _
  rw [h i]

private lemma bindLin_tensorPair {I J K : Type} [DecidableEq K]
    (v : LinComb I) (w : LinComb J) (f : LinMap (I × J) K) :
    LinEq (bindLin (tensorPair v w) f) (bindLin v (fun a => bindLin w (fun b => f (a, b)))) := by
  induction v with
  | nil => exact linEq_refl []
  | cons p rest ih =>
    intro k
    change coeffAt (bindLin (addComb (w.map (fun q => (p.1 * q.1, (p.2, q.2))))
      (tensorPair rest w)) f) k = _
    rw [coeffAt_bindLin_addComb, coeffAt_bindLin_cons, ih k]
    have hmap : ∀ u : LinComb J,
        coeffAt (bindLin (u.map (fun q => (p.1 * q.1, (p.2, q.2)))) f) k =
          p.1 * coeffAt (bindLin u (fun b => f (p.2, b))) k := by
      intro u
      induction u with
      | nil =>
        change 0 = p.1 * 0
        omega
      | cons q urest ihu =>
        change coeffAt (bindLin ((p.1 * q.1, (p.2, q.2)) ::
          urest.map (fun r => (p.1 * r.1, (p.2, r.2)))) f) k = _
        rw [coeffAt_bindLin_cons, coeffAt_bindLin_cons, ihu, Int.mul_add, Int.mul_assoc]
    rw [hmap w]

private lemma compLin_assoc {I J K L : Type} [DecidableEq L]
    (f : LinMap K L) (g : LinMap J K) (h : LinMap I J) :
    LinMapEq (compLin (compLin f g) h) (compLin f (compLin g h)) :=
  fun i => linEq_symm (bindLin_assoc (h i) g f)

private lemma compLin_id_left {I J : Type} [DecidableEq J] (f : LinMap I J) :
    LinMapEq (compLin idLin f) f :=
  fun i => bindLin_id (f i)

private lemma compLin_id_right {I J : Type} [DecidableEq J] (f : LinMap I J) :
    LinMapEq (compLin f idLin) f :=
  fun i => bindLin_basis i f

private lemma compLin_zero_right {I J K : Type} [DecidableEq K] (f : LinMap J K) :
    LinMapEq (compLin f (zeroLin : LinMap I J)) zeroLin :=
  fun _ => linEq_refl []

private lemma compLin_congr_left {I J K : Type} [DecidableEq K]
    {f₁ f₂ : LinMap J K} (hf : LinMapEq f₁ f₂) (g : LinMap I J) :
    LinMapEq (compLin f₁ g) (compLin f₂ g) :=
  fun i => bindLin_congr_right (g i) hf

private lemma compLin_congr_right {I J K : Type} [DecidableEq J] [DecidableEq K]
    (f : LinMap J K) {g₁ g₂ : LinMap I J} (hg : LinMapEq g₁ g₂) :
    LinMapEq (compLin f g₁) (compLin f g₂) :=
  fun i => bindLin_congr_left (hg i) f

private lemma compLin_sub_left {I J K : Type} [DecidableEq K]
    (f g : LinMap J K) (h : LinMap I J) :
    LinMapEq (compLin (subLin f g) h) (subLin (compLin f h) (compLin g h)) := by
  intro i k
  dsimp only [compLin, subLin]
  rw [coeffAt_subComb]
  induction (h i) with
  | nil => rfl
  | cons p rest ih =>
    rw [coeffAt_bindLin_cons, coeffAt_bindLin_cons, coeffAt_bindLin_cons]
    dsimp only [subLin]
    rw [coeffAt_subComb, ih, Int.mul_sub]
    omega

private lemma compLin_sub_right {I J K : Type} [DecidableEq K]
    (f : LinMap J K) (g h : LinMap I J) :
    LinMapEq (compLin f (subLin g h)) (subLin (compLin f g) (compLin f h)) := by
  intro i k
  dsimp only [compLin, subLin]
  rw [coeffAt_bindLin_subComb, coeffAt_subComb]

private lemma compLin_add_right {I J K : Type} [DecidableEq K]
    (f : LinMap J K) (g h : LinMap I J) :
    LinMapEq (compLin f (addLin g h)) (addLin (compLin f g) (compLin f h)) := by
  intro i k
  dsimp only [compLin, addLin]
  rw [coeffAt_bindLin_addComb, coeffAt_addComb]

private lemma onLeft_id {I : Type} [DecidableEq I] :
    LinMapEq (onLeft (idLin : LinMap (I × I) (I × I))) idLin := by
  intro t
  dsimp only [onLeft, idLin]
  exact bindLin_basis t.1 (fun p => basis (p, t.2))

private lemma onLeft_comp {I : Type} [DecidableEq I]
    (f g : LinMap (I × I) (I × I)) :
    LinMapEq (compLin (onLeft f) (onLeft g)) (onLeft (compLin f g)) := by
  intro t
  dsimp only [compLin, onLeft]
  refine linEq_trans (bindLin_assoc (g t.1) (fun p => basis (p, t.2)) _) ?_
  refine linEq_trans ?_ (linEq_symm (bindLin_assoc (g t.1) f (fun p => basis (p, t.2))))
  apply bindLin_congr_right
  intro p
  exact bindLin_basis (p, t.2) (fun q => bindLin (f q.1) (fun r => basis (r, q.2)))

private lemma onLeft_congr {I : Type} [DecidableEq I]
    {f g : LinMap (I × I) (I × I)} (h : LinMapEq f g) :
    LinMapEq (onLeft f) (onLeft g) := by
  intro t
  dsimp only [onLeft]
  exact bindLin_congr_left (h t.1) _

private lemma binOnLeft_braidedBracket {I : Type} [DecidableEq I] (A : BraidedAlg I) :
    LinMapEq (binOnLeft (braidedBracket A))
      (compLin (binOnLeft A.mul) (subLin idLin (psi1 A))) := by
  intro t k
  dsimp only [binOnLeft, braidedBracket, compLin, subLin, idLin, psi1, onLeft]
  rw [bindLin_assoc (subComb (basis t.1) (A.psi t.1)) A.mul (fun m => basis (m, t.2)) k,
      coeffAt_bindLin_subComb, coeffAt_bindLin_subComb]
  have h1 : coeffAt (bindLin (basis t.1) (fun i => bindLin (A.mul i) (fun m => basis (m, t.2)))) k =
      coeffAt (bindLin (basis t) (binOnLeft A.mul)) k := by
    rw [bindLin_basis t.1 _, bindLin_basis t (binOnLeft A.mul)]; rfl
  have h2 : coeffAt (bindLin (A.psi t.1) (fun i => bindLin (A.mul i) (fun m => basis (m, t.2)))) k =
      coeffAt (bindLin (bindLin (A.psi t.1) (fun p => basis (p, t.2))) (binOnLeft A.mul)) k := by
    rw [bindLin_assoc (A.psi t.1) (fun p => basis (p, t.2)) (binOnLeft A.mul) k]
    apply bindLin_congr_right
    intro p
    exact linEq_symm (bindLin_basis (p, t.2) (binOnLeft A.mul))
  rw [h1, h2]

private lemma binOnRight_braidedBracket {I : Type} [DecidableEq I] (A : BraidedAlg I) :
    LinMapEq (binOnRight (braidedBracket A))
      (compLin (binOnRight A.mul) (subLin idLin (psi2 A))) := by
  intro t k
  dsimp only [binOnRight, braidedBracket, compLin, subLin, idLin, psi2, onRight]
  rw [bindLin_assoc (subComb (basis (t.1.2, t.2)) (A.psi (t.1.2, t.2))) A.mul (fun m => basis (t.1.1, m)) k,
      coeffAt_bindLin_subComb, coeffAt_bindLin_subComb]
  have h1 : coeffAt (bindLin (basis (t.1.2, t.2)) (fun i => bindLin (A.mul i) (fun m => basis (t.1.1, m)))) k =
      coeffAt (bindLin (basis t) (binOnRight A.mul)) k := by
    rw [bindLin_basis (t.1.2, t.2) _, bindLin_basis t (binOnRight A.mul)]; rfl
  have h2 : coeffAt (bindLin (A.psi (t.1.2, t.2)) (fun i => bindLin (A.mul i) (fun m => basis (t.1.1, m)))) k =
      coeffAt (bindLin (bindLin (A.psi (t.1.2, t.2)) (fun p => basis ((t.1.1, p.1), p.2))) (binOnRight A.mul)) k := by
    rw [bindLin_assoc (A.psi (t.1.2, t.2)) (fun p => basis ((t.1.1, p.1), p.2)) (binOnRight A.mul) k]
    apply bindLin_congr_right
    intro p
    exact linEq_symm (bindLin_basis ((t.1.1, p.1), p.2) (binOnRight A.mul))
  rw [h1, h2]

/-! ### Section 2: Parts 1 & 2 — Exact Braided Defects & Involutive Sufficiency -/

private lemma antisymDefect_eq {I : Type} [DecidableEq I] (A : BraidedAlg I) :
    LinMapEq (antisymDefect A) (compLin A.mul (subLin idLin (compLin A.psi A.psi))) := by
  intro p k
  dsimp only [antisymDefect, braidedBracket]
  have hL : LinEq (compLin (compLin A.mul (subLin idLin A.psi)) (addLin idLin A.psi) p)
      (addComb
        (subComb (A.mul p) (compLin A.mul A.psi p))
        (subComb (compLin A.mul A.psi p) (compLin A.mul (compLin A.psi A.psi) p))) := by
    refine linEq_trans (compLin_add_right _ idLin A.psi p) ?_
    apply linEq_add_congr
    · refine linEq_trans (compLin_id_right _ p) ?_
      refine linEq_trans (compLin_sub_right A.mul idLin A.psi p) ?_
      exact linEq_sub_congr (compLin_id_right A.mul p) (linEq_refl _)
    · refine linEq_trans (compLin_assoc A.mul (subLin idLin A.psi) A.psi p) ?_
      refine linEq_trans (compLin_congr_right A.mul (compLin_sub_left idLin A.psi A.psi) p) ?_
      refine linEq_trans (compLin_sub_right A.mul (compLin idLin A.psi) (compLin A.psi A.psi) p) ?_
      exact linEq_sub_congr (compLin_congr_right A.mul (compLin_id_left A.psi) p) (linEq_refl _)
  have hR : LinEq (compLin A.mul (subLin idLin (compLin A.psi A.psi)) p)
      (subComb (A.mul p) (compLin A.mul (compLin A.psi A.psi) p)) := by
    refine linEq_trans (compLin_sub_right A.mul idLin (compLin A.psi A.psi) p) ?_
    exact linEq_sub_congr (compLin_id_right A.mul p) (linEq_refl _)
  rw [hL k, hR k, coeffAt_addComb, coeffAt_subComb, coeffAt_subComb, coeffAt_subComb]
  omega

private lemma jacobi_term1 {I : Type} [DecidableEq I] (A : BraidedAlg I) :
    LinMapEq
      (compLin (braidedBracket A) (binOnRight (braidedBracket A)))
      (subLin
        (subLin (mul3 A) (compLin (mul3 A) (psi2 A)))
        (subLin (compLin (mul3 A) (compLin (psi2 A) (psi1 A)))
                (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi2 A)))))) := by
  have hstep1 : LinMapEq (compLin (braidedBracket A) (binOnRight (braidedBracket A)))
      (compLin (compLin (braidedBracket A) (binOnRight A.mul)) (subLin idLin (psi2 A))) :=
    linMapEq_trans
      (compLin_congr_right (braidedBracket A) (binOnRight_braidedBracket A))
      (linMapEq_symm (compLin_assoc (braidedBracket A) (binOnRight A.mul) (subLin idLin (psi2 A))))
  have hstep2 : LinMapEq (compLin (braidedBracket A) (binOnRight A.mul))
      (subLin (mul3 A) (compLin (mul3 A) (compLin (psi2 A) (psi1 A)))) := by
    dsimp only [braidedBracket, mul3]
    refine linMapEq_trans (compLin_assoc A.mul (subLin idLin A.psi) (binOnRight A.mul)) ?_
    refine linMapEq_trans (compLin_congr_right A.mul (compLin_sub_left idLin A.psi (binOnRight A.mul))) ?_
    refine linMapEq_trans (compLin_sub_right A.mul _ _) ?_
    intro t k
    dsimp only [subLin]
    rw [coeffAt_subComb, coeffAt_subComb]
    have ha : LinEq (compLin A.mul (compLin idLin (binOnRight A.mul)) t)
        (compLin A.mul (binOnLeft A.mul) t) :=
      linEq_trans (compLin_congr_right A.mul (compLin_id_left (binOnRight A.mul)) t)
        (linEq_symm (A.mul_assoc t))
    have hb : LinEq (compLin A.mul (compLin A.psi (binOnRight A.mul)) t)
        (compLin (compLin A.mul (binOnLeft A.mul)) (compLin (psi2 A) (psi1 A)) t) := by
      refine linEq_trans (compLin_congr_right A.mul A.nat_right t) ?_
      exact linEq_symm (compLin_assoc A.mul (binOnLeft A.mul) (compLin (psi2 A) (psi1 A)) t)
    rw [ha k, hb k]
  refine linMapEq_trans hstep1 ?_
  refine linMapEq_trans (compLin_congr_left hstep2 (subLin idLin (psi2 A))) ?_
  refine linMapEq_trans (compLin_sub_left _ _ (subLin idLin (psi2 A))) ?_
  intro t k
  dsimp only [subLin]
  rw [coeffAt_subComb, coeffAt_subComb]
  have hA : LinEq (compLin (mul3 A) (subLin idLin (psi2 A)) t)
      (subComb (mul3 A t) (compLin (mul3 A) (psi2 A) t)) :=
    linEq_trans (compLin_sub_right (mul3 A) idLin (psi2 A) t)
      (linEq_sub_congr (compLin_id_right (mul3 A) t) (linEq_refl _))
  have hB : LinEq (compLin (compLin (mul3 A) (compLin (psi2 A) (psi1 A))) (subLin idLin (psi2 A)) t)
      (subComb (compLin (mul3 A) (compLin (psi2 A) (psi1 A)) t)
        (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi2 A))) t)) := by
    refine linEq_trans (compLin_sub_right _ idLin (psi2 A) t) ?_
    apply linEq_sub_congr
    · exact compLin_id_right _ t
    · refine linEq_trans (compLin_assoc (mul3 A) (compLin (psi2 A) (psi1 A)) (psi2 A) t) ?_
      exact compLin_congr_right (mul3 A) (compLin_assoc (psi2 A) (psi1 A) (psi2 A)) t
  rw [hA k, hB k, coeffAt_subComb, coeffAt_subComb]

private lemma jacobi_term2 {I : Type} [DecidableEq I] (A : BraidedAlg I) :
    LinMapEq
      (compLin (braidedBracket A) (binOnLeft (braidedBracket A)))
      (subLin
        (subLin (mul3 A) (compLin (mul3 A) (psi1 A)))
        (subLin (compLin (mul3 A) (compLin (psi1 A) (psi2 A)))
                (compLin (mul3 A) (compLin (psi1 A) (compLin (psi2 A) (psi1 A)))))) := by
  have hstep1 : LinMapEq (compLin (braidedBracket A) (binOnLeft (braidedBracket A)))
      (compLin (compLin (braidedBracket A) (binOnLeft A.mul)) (subLin idLin (psi1 A))) :=
    linMapEq_trans
      (compLin_congr_right (braidedBracket A) (binOnLeft_braidedBracket A))
      (linMapEq_symm (compLin_assoc (braidedBracket A) (binOnLeft A.mul) (subLin idLin (psi1 A))))
  have hstep2 : LinMapEq (compLin (braidedBracket A) (binOnLeft A.mul))
      (subLin (mul3 A) (compLin (mul3 A) (compLin (psi1 A) (psi2 A)))) := by
    dsimp only [braidedBracket, mul3]
    refine linMapEq_trans (compLin_assoc A.mul (subLin idLin A.psi) (binOnLeft A.mul)) ?_
    refine linMapEq_trans (compLin_congr_right A.mul (compLin_sub_left idLin A.psi (binOnLeft A.mul))) ?_
    refine linMapEq_trans (compLin_sub_right A.mul _ _) ?_
    intro t k
    dsimp only [subLin]
    rw [coeffAt_subComb, coeffAt_subComb]
    have ha : LinEq (compLin A.mul (compLin idLin (binOnLeft A.mul)) t)
        (compLin A.mul (binOnLeft A.mul) t) :=
      compLin_congr_right A.mul (compLin_id_left (binOnLeft A.mul)) t
    have hb : LinEq (compLin A.mul (compLin A.psi (binOnLeft A.mul)) t)
        (compLin (compLin A.mul (binOnLeft A.mul)) (compLin (psi1 A) (psi2 A)) t) := by
      refine linEq_trans (compLin_congr_right A.mul A.nat_left t) ?_
      refine linEq_trans (linEq_symm (compLin_assoc A.mul (binOnRight A.mul) (compLin (psi1 A) (psi2 A)) t)) ?_
      exact compLin_congr_left (linMapEq_symm A.mul_assoc) (compLin (psi1 A) (psi2 A)) t
    rw [ha k, hb k]
  refine linMapEq_trans hstep1 ?_
  refine linMapEq_trans (compLin_congr_left hstep2 (subLin idLin (psi1 A))) ?_
  refine linMapEq_trans (compLin_sub_left _ _ (subLin idLin (psi1 A))) ?_
  intro t k
  dsimp only [subLin]
  rw [coeffAt_subComb, coeffAt_subComb]
  have hA : LinEq (compLin (mul3 A) (subLin idLin (psi1 A)) t)
      (subComb (mul3 A t) (compLin (mul3 A) (psi1 A) t)) :=
    linEq_trans (compLin_sub_right (mul3 A) idLin (psi1 A) t)
      (linEq_sub_congr (compLin_id_right (mul3 A) t) (linEq_refl _))
  have hB : LinEq (compLin (compLin (mul3 A) (compLin (psi1 A) (psi2 A))) (subLin idLin (psi1 A)) t)
      (subComb (compLin (mul3 A) (compLin (psi1 A) (psi2 A)) t)
        (compLin (mul3 A) (compLin (psi1 A) (compLin (psi2 A) (psi1 A))) t)) := by
    refine linEq_trans (compLin_sub_right _ idLin (psi1 A) t) ?_
    apply linEq_sub_congr
    · exact compLin_id_right _ t
    · refine linEq_trans (compLin_assoc (mul3 A) (compLin (psi1 A) (psi2 A)) (psi1 A) t) ?_
      exact compLin_congr_right (mul3 A) (compLin_assoc (psi1 A) (psi2 A) (psi1 A)) t
  rw [hA k, hB k, coeffAt_subComb, coeffAt_subComb]

private lemma jacobiDefect_eq {I : Type} [DecidableEq I] (A : BraidedAlg I) :
    LinMapEq (jacobiDefect A)
      (compLin (mul3 A)
        (compLin (subLin idLin (psi1 A))
          (compLin (psi2 A) (subLin (compLin (psi1 A) (psi1 A)) idLin)))) := by
  intro t k
  dsimp only [jacobiDefect]
  have h1 := jacobi_term1 A t k
  have h2 := jacobi_term2 A t k
  have h3_raw := compLin_congr_left (jacobi_term1 A) (psi1 A) t k
  have h3_exp : coeffAt
      (compLin
        (subLin
          (subLin (mul3 A) (compLin (mul3 A) (psi2 A)))
          (subLin (compLin (mul3 A) (compLin (psi2 A) (psi1 A)))
                  (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi2 A))))))
        (psi1 A) t) k =
      (coeffAt (compLin (mul3 A) (psi1 A) t) k -
        coeffAt (compLin (mul3 A) (compLin (psi2 A) (psi1 A)) t) k) -
      (coeffAt (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi1 A))) t) k -
        coeffAt (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (compLin (psi2 A) (psi1 A)))) t) k) := by
    have e1 := compLin_sub_left
      (subLin (mul3 A) (compLin (mul3 A) (psi2 A)))
      (subLin (compLin (mul3 A) (compLin (psi2 A) (psi1 A)))
              (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi2 A)))))
      (psi1 A) t k
    have e2 := compLin_sub_left (mul3 A) (compLin (mul3 A) (psi2 A)) (psi1 A) t k
    have e3 := compLin_sub_left
      (compLin (mul3 A) (compLin (psi2 A) (psi1 A)))
      (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi2 A))))
      (psi1 A) t k
    have a1 := compLin_assoc (mul3 A) (psi2 A) (psi1 A) t k
    have a2 : coeffAt (compLin (compLin (mul3 A) (compLin (psi2 A) (psi1 A))) (psi1 A) t) k =
        coeffAt (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi1 A))) t) k := by
      rw [compLin_assoc (mul3 A) (compLin (psi2 A) (psi1 A)) (psi1 A) t k,
          compLin_congr_right (mul3 A) (compLin_assoc (psi2 A) (psi1 A) (psi1 A)) t k]
    have a3 : coeffAt (compLin (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi2 A)))) (psi1 A) t) k =
        coeffAt (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (compLin (psi2 A) (psi1 A)))) t) k := by
      rw [compLin_assoc (mul3 A) _ (psi1 A) t k]
      have hmid : LinMapEq (compLin (compLin (psi2 A) (compLin (psi1 A) (psi2 A))) (psi1 A))
          (compLin (psi2 A) (compLin (psi1 A) (compLin (psi2 A) (psi1 A)))) :=
        linMapEq_trans
          (compLin_assoc (psi2 A) (compLin (psi1 A) (psi2 A)) (psi1 A))
          (compLin_congr_right (psi2 A) (compLin_assoc (psi1 A) (psi2 A) (psi1 A)))
      exact compLin_congr_right (mul3 A) hmid t k
    dsimp only [subLin] at e1 e2 e3 ⊢
    rw [e1, coeffAt_subComb, e2, e3, coeffAt_subComb, coeffAt_subComb, a1, a2, a3]
  have hybe1 : coeffAt (compLin (mul3 A) (compLin (psi1 A) (compLin (psi2 A) (psi1 A))) t) k =
      coeffAt (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi2 A))) t) k :=
    compLin_congr_right (mul3 A) A.ybe t k
  have hybe2 : coeffAt (compLin (mul3 A) (compLin (psi1 A) (compLin (psi2 A) (compLin (psi1 A) (psi1 A)))) t) k =
      coeffAt (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (compLin (psi2 A) (psi1 A)))) t) k := by
    have hq : LinMapEq
        (compLin (psi1 A) (compLin (psi2 A) (compLin (psi1 A) (psi1 A))))
        (compLin (psi2 A) (compLin (psi1 A) (compLin (psi2 A) (psi1 A)))) := by
      refine linMapEq_trans
        (compLin_congr_right (psi1 A) (linMapEq_symm (compLin_assoc (psi2 A) (psi1 A) (psi1 A)))) ?_
      refine linMapEq_trans
        (linMapEq_symm (compLin_assoc (psi1 A) (compLin (psi2 A) (psi1 A)) (psi1 A))) ?_
      refine linMapEq_trans (compLin_congr_left A.ybe (psi1 A)) ?_
      refine linMapEq_trans (compLin_assoc (psi2 A) (compLin (psi1 A) (psi2 A)) (psi1 A)) ?_
      exact compLin_congr_right (psi2 A) (compLin_assoc (psi1 A) (psi2 A) (psi1 A))
    exact compLin_congr_right (mul3 A) hq t k
  have hR : coeffAt
      (compLin (mul3 A)
        (compLin (subLin idLin (psi1 A))
          (compLin (psi2 A) (subLin (compLin (psi1 A) (psi1 A)) idLin))) t) k =
      (coeffAt (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi1 A))) t) k -
        coeffAt (compLin (mul3 A) (psi2 A) t) k) -
      (coeffAt (compLin (mul3 A) (compLin (psi1 A) (compLin (psi2 A) (compLin (psi1 A) (psi1 A)))) t) k -
        coeffAt (compLin (mul3 A) (compLin (psi1 A) (psi2 A)) t) k) := by
    let Q := compLin (psi2 A) (subLin (compLin (psi1 A) (psi1 A)) idLin)
    have hQ : LinMapEq Q
        (subLin (compLin (psi2 A) (compLin (psi1 A) (psi1 A))) (psi2 A)) := by
      refine linMapEq_trans (compLin_sub_right (psi2 A) (compLin (psi1 A) (psi1 A)) idLin) ?_
      intro u j
      dsimp only [subLin]
      rw [coeffAt_subComb, coeffAt_subComb, compLin_id_right (psi2 A) u j]
    have hMQ : LinMapEq (compLin (subLin idLin (psi1 A)) Q) (subLin Q (compLin (psi1 A) Q)) := by
      refine linMapEq_trans (compLin_sub_left idLin (psi1 A) Q) ?_
      intro u j
      dsimp only [subLin]
      rw [coeffAt_subComb, coeffAt_subComb, compLin_id_left Q u j]
    have hS1 : LinEq (compLin (mul3 A) (compLin (subLin idLin (psi1 A)) Q) t)
        (subComb (compLin (mul3 A) Q t) (compLin (mul3 A) (compLin (psi1 A) Q) t)) :=
      linEq_trans (compLin_congr_right (mul3 A) hMQ t) (compLin_sub_right (mul3 A) Q (compLin (psi1 A) Q) t)
    have hS2 : LinEq (compLin (mul3 A) Q t)
        (subComb (compLin (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi1 A))) t)
          (compLin (mul3 A) (psi2 A) t)) :=
      linEq_trans (compLin_congr_right (mul3 A) hQ t)
        (compLin_sub_right (mul3 A) (compLin (psi2 A) (compLin (psi1 A) (psi1 A))) (psi2 A) t)
    have hS3 : LinEq (compLin (mul3 A) (compLin (psi1 A) Q) t)
        (subComb (compLin (mul3 A) (compLin (psi1 A) (compLin (psi2 A) (compLin (psi1 A) (psi1 A)))) t)
          (compLin (mul3 A) (compLin (psi1 A) (psi2 A)) t)) := by
      have hPQ : LinMapEq (compLin (psi1 A) Q)
          (subLin (compLin (psi1 A) (compLin (psi2 A) (compLin (psi1 A) (psi1 A))))
            (compLin (psi1 A) (psi2 A))) :=
        linMapEq_trans (compLin_congr_right (psi1 A) hQ)
          (compLin_sub_right (psi1 A) (compLin (psi2 A) (compLin (psi1 A) (psi1 A))) (psi2 A))
      exact linEq_trans (compLin_congr_right (mul3 A) hPQ t)
        (compLin_sub_right (mul3 A) _ _ t)
    rw [hS1 k, coeffAt_subComb, hS2 k, hS3 k, coeffAt_subComb, coeffAt_subComb]
  dsimp only [subLin] at h1 h2 ⊢
  rw [coeffAt_subComb, coeffAt_subComb, h1, h2, h3_raw, h3_exp, hR,
      coeffAt_subComb, coeffAt_subComb, coeffAt_subComb,
      coeffAt_subComb, coeffAt_subComb, coeffAt_subComb, hybe1, hybe2]
  omega

private lemma involutive_defects_zero {I : Type} [DecidableEq I] (A : BraidedAlg I)
    (hinv : LinMapEq (compLin A.psi A.psi) idLin) :
    LinMapEq (antisymDefect A) zeroLin ∧ LinMapEq (jacobiDefect A) zeroLin := by
  constructor
  · refine linMapEq_trans (antisymDefect_eq A) ?_
    have h0 : LinMapEq (subLin idLin (compLin A.psi A.psi)) zeroLin := by
      intro p j
      dsimp only [subLin, zeroLin, zeroComb]
      rw [coeffAt_subComb, hinv p j, coeffAt_nil]
      omega
    exact linMapEq_trans (compLin_congr_right A.mul h0) (compLin_zero_right A.mul)
  · refine linMapEq_trans (jacobiDefect_eq A) ?_
    have hpsi1_sq : LinMapEq (compLin (psi1 A) (psi1 A)) idLin :=
      linMapEq_trans (onLeft_comp A.psi A.psi)
        (linMapEq_trans (onLeft_congr hinv) onLeft_id)
    have h0 : LinMapEq (subLin (compLin (psi1 A) (psi1 A)) idLin) zeroLin := by
      intro t j
      dsimp only [subLin, zeroLin, zeroComb]
      rw [coeffAt_subComb, hpsi1_sq t j, coeffAt_nil]
      omega
    have h1 : LinMapEq (compLin (psi2 A) (subLin (compLin (psi1 A) (psi1 A)) idLin)) zeroLin :=
      linMapEq_trans (compLin_congr_right (psi2 A) h0) (compLin_zero_right (psi2 A))
    have h2 : LinMapEq (compLin (subLin idLin (psi1 A)) _) zeroLin :=
      linMapEq_trans (compLin_congr_right (subLin idLin (psi1 A)) h1) (compLin_zero_right _)
    exact linMapEq_trans (compLin_congr_right (mul3 A) h2) (compLin_zero_right (mul3 A))

/-! ### Section 3: Part 3 — Concrete Non-Involutive Counterexample on Z<x, y, z> -/

private lemma bindLin_scale_basis {I J : Type} [DecidableEq J]
    (c : Int) (x : I) (f : LinMap I J) :
    LinEq (bindLin (scaleComb c (basis x)) f) (scaleComb c (f x)) := by
  intro j
  rw [coeffAt_bindLin_scaleComb, coeffAt_scaleComb, bindLin_basis x f j]

private lemma coeffAt_scale_basis {I : Type} [DecidableEq I]
    (c : Int) (x i : I) :
    coeffAt (scaleComb c (basis x)) i = if x = i then c else 0 := by
  rw [coeffAt_scaleComb, coeffAt_basis]
  split <;> omega

private def qFreeAlg (q : Int) : BraidedAlg (List (Fin 3)) where
  mul := fun p => basis (p.1 ++ p.2)
  psi := fun p => scaleComb (q ^ (p.1.length * p.2.length)) (basis (p.2, p.1))
  mul_assoc := by
    intro ⟨⟨x, y⟩, z⟩ k
    dsimp only [compLin, binOnLeft, binOnRight]
    rw [bindLin_congr_left (bindLin_basis (x ++ y) (fun m => basis (m, z))) _ k,
        bindLin_basis (x ++ y, z) (fun p => basis (p.1 ++ p.2)) k,
        bindLin_congr_left (bindLin_basis (y ++ z) (fun m => basis (x, m))) _ k,
        bindLin_basis (x, y ++ z) (fun p => basis (p.1 ++ p.2)) k,
        List.append_assoc]
  ybe := by
    intro ⟨⟨x, y⟩, z⟩ k
    dsimp only [compLin, onLeft, onRight]
    have hL1 : LinEq
        (bindLin (scaleComb (q ^ (x.length * y.length)) (basis (y, x))) (fun p => basis (p, z)))
        (scaleComb (q ^ (x.length * y.length)) (basis ((y, x), z))) :=
      bindLin_scale_basis _ (y, x) (fun p => basis (p, z))
    have hL2 : LinEq
        (bindLin (scaleComb (q ^ (x.length * y.length)) (basis ((y, x), z)))
          (fun t => bindLin (scaleComb (q ^ (t.1.2.length * t.2.length)) (basis (t.2, t.1.2)))
            (fun p => basis ((t.1.1, p.1), p.2))))
        (scaleComb (q ^ (x.length * y.length) * q ^ (x.length * z.length)) (basis ((y, z), x))) := by
      intro j
      rw [bindLin_scale_basis _ ((y, x), z) _ j, coeffAt_scaleComb,
          bindLin_scale_basis _ (z, x) _ j, coeffAt_scaleComb, coeffAt_scaleComb, ← Int.mul_assoc]
    have hL3 : LinEq
        (bindLin (scaleComb (q ^ (x.length * y.length) * q ^ (x.length * z.length)) (basis ((y, z), x)))
          (fun t => bindLin (scaleComb (q ^ (t.1.1.length * t.1.2.length)) (basis (t.1.2, t.1.1)))
            (fun p => basis (p, t.2))))
        (scaleComb (q ^ (x.length * y.length) * q ^ (x.length * z.length) * q ^ (y.length * z.length))
          (basis ((z, y), x))) := by
      intro j
      rw [bindLin_scale_basis _ ((y, z), x) _ j, coeffAt_scaleComb,
          bindLin_scale_basis _ (z, y) _ j, coeffAt_scaleComb, coeffAt_scaleComb, ← Int.mul_assoc]
    have hL : LinEq
        (bindLin
          (bindLin (bindLin (scaleComb (q ^ (x.length * y.length)) (basis (y, x))) (fun p => basis (p, z)))
            (fun t => bindLin (scaleComb (q ^ (t.1.2.length * t.2.length)) (basis (t.2, t.1.2)))
              (fun p => basis ((t.1.1, p.1), p.2))))
          (fun t => bindLin (scaleComb (q ^ (t.1.1.length * t.1.2.length)) (basis (t.1.2, t.1.1)))
            (fun p => basis (p, t.2))))
        (scaleComb (q ^ (x.length * y.length) * q ^ (x.length * z.length) * q ^ (y.length * z.length))
          (basis ((z, y), x))) :=
      linEq_trans (bindLin_congr_left (linEq_trans (bindLin_congr_left hL1 _) hL2) _) hL3
    have hR1 : LinEq
        (bindLin (scaleComb (q ^ (y.length * z.length)) (basis (z, y))) (fun p => basis ((x, p.1), p.2)))
        (scaleComb (q ^ (y.length * z.length)) (basis ((x, z), y))) :=
      bindLin_scale_basis _ (z, y) (fun p => basis ((x, p.1), p.2))
    have hR2 : LinEq
        (bindLin (scaleComb (q ^ (y.length * z.length)) (basis ((x, z), y)))
          (fun t => bindLin (scaleComb (q ^ (t.1.1.length * t.1.2.length)) (basis (t.1.2, t.1.1)))
            (fun p => basis (p, t.2))))
        (scaleComb (q ^ (y.length * z.length) * q ^ (x.length * z.length)) (basis ((z, x), y))) := by
      intro j
      rw [bindLin_scale_basis _ ((x, z), y) _ j, coeffAt_scaleComb,
          bindLin_scale_basis _ (z, x) _ j, coeffAt_scaleComb, coeffAt_scaleComb, ← Int.mul_assoc]
    have hR3 : LinEq
        (bindLin (scaleComb (q ^ (y.length * z.length) * q ^ (x.length * z.length)) (basis ((z, x), y)))
          (fun t => bindLin (scaleComb (q ^ (t.1.2.length * t.2.length)) (basis (t.2, t.1.2)))
            (fun p => basis ((t.1.1, p.1), p.2))))
        (scaleComb (q ^ (y.length * z.length) * q ^ (x.length * z.length) * q ^ (x.length * y.length))
          (basis ((z, y), x))) := by
      intro j
      rw [bindLin_scale_basis _ ((z, x), y) _ j, coeffAt_scaleComb,
          bindLin_scale_basis _ (y, x) _ j, coeffAt_scaleComb, coeffAt_scaleComb, ← Int.mul_assoc]
    have hR : LinEq
        (bindLin
          (bindLin (bindLin (scaleComb (q ^ (y.length * z.length)) (basis (z, y))) (fun p => basis ((x, p.1), p.2)))
            (fun t => bindLin (scaleComb (q ^ (t.1.1.length * t.1.2.length)) (basis (t.1.2, t.1.1)))
              (fun p => basis (p, t.2))))
          (fun t => bindLin (scaleComb (q ^ (t.1.2.length * t.2.length)) (basis (t.2, t.1.2)))
            (fun p => basis ((t.1.1, p.1), p.2))))
        (scaleComb (q ^ (y.length * z.length) * q ^ (x.length * z.length) * q ^ (x.length * y.length))
          (basis ((z, y), x))) :=
      linEq_trans (bindLin_congr_left (linEq_trans (bindLin_congr_left hR1 _) hR2) _) hR3
    refine Eq.trans (hL k) (Eq.trans ?_ (hR k).symm)
    rw [coeffAt_scaleComb, coeffAt_scaleComb]
    congr 1
    rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
    congr 1
    omega
  nat_left := by
    intro ⟨⟨x, y⟩, z⟩ k
    dsimp only [compLin, binOnLeft, binOnRight, onLeft, onRight]
    have hL : LinEq
        (bindLin (bindLin (basis (x ++ y)) (fun m => basis (m, z)))
          (fun p => scaleComb (q ^ (p.1.length * p.2.length)) (basis (p.2, p.1))))
        (scaleComb (q ^ ((x ++ y).length * z.length)) (basis (z, x ++ y))) :=
      linEq_trans (bindLin_congr_left (bindLin_basis (x ++ y) _) _) (bindLin_basis (x ++ y, z) _)
    have hR1 : LinEq
        (bindLin (scaleComb (q ^ (y.length * z.length)) (basis (z, y))) (fun p => basis ((x, p.1), p.2)))
        (scaleComb (q ^ (y.length * z.length)) (basis ((x, z), y))) :=
      bindLin_scale_basis _ (z, y) _
    have hR2 : LinEq
        (bindLin (scaleComb (q ^ (y.length * z.length)) (basis ((x, z), y)))
          (fun t => bindLin (scaleComb (q ^ (t.1.1.length * t.1.2.length)) (basis (t.1.2, t.1.1)))
            (fun p => basis (p, t.2))))
        (scaleComb (q ^ (y.length * z.length) * q ^ (x.length * z.length)) (basis ((z, x), y))) := by
      intro j
      rw [bindLin_scale_basis _ ((x, z), y) _ j, coeffAt_scaleComb,
          bindLin_scale_basis _ (z, x) _ j, coeffAt_scaleComb, coeffAt_scaleComb, ← Int.mul_assoc]
    have hR3 : LinEq
        (bindLin (scaleComb (q ^ (y.length * z.length) * q ^ (x.length * z.length)) (basis ((z, x), y)))
          (fun t => bindLin (basis (t.1.2 ++ t.2)) (fun m => basis (t.1.1, m))))
        (scaleComb (q ^ (y.length * z.length) * q ^ (x.length * z.length)) (basis (z, x ++ y))) := by
      intro j
      rw [bindLin_scale_basis _ ((z, x), y) _ j, coeffAt_scaleComb,
          bindLin_basis (x ++ y) (fun m => basis (z, m)) j, coeffAt_scaleComb]
    have hR := linEq_trans (bindLin_congr_left (linEq_trans (bindLin_congr_left hR1 _) hR2) _) hR3
    refine Eq.trans (hL k) (Eq.trans ?_ (hR k).symm)
    rw [coeffAt_scaleComb, coeffAt_scaleComb]
    congr 1
    rw [← Int.pow_add, List.length_append, Nat.add_mul, Nat.add_comm]
  nat_right := by
    intro ⟨⟨x, y⟩, z⟩ k
    dsimp only [compLin, binOnLeft, binOnRight, onLeft, onRight]
    have hL : LinEq
        (bindLin (bindLin (basis (y ++ z)) (fun m => basis (x, m)))
          (fun p => scaleComb (q ^ (p.1.length * p.2.length)) (basis (p.2, p.1))))
        (scaleComb (q ^ (x.length * (y ++ z).length)) (basis (y ++ z, x))) :=
      linEq_trans (bindLin_congr_left (bindLin_basis (y ++ z) _) _) (bindLin_basis (x, y ++ z) _)
    have hR1 : LinEq
        (bindLin (scaleComb (q ^ (x.length * y.length)) (basis (y, x))) (fun p => basis (p, z)))
        (scaleComb (q ^ (x.length * y.length)) (basis ((y, x), z))) :=
      bindLin_scale_basis _ (y, x) _
    have hR2 : LinEq
        (bindLin (scaleComb (q ^ (x.length * y.length)) (basis ((y, x), z)))
          (fun t => bindLin (scaleComb (q ^ (t.1.2.length * t.2.length)) (basis (t.2, t.1.2)))
            (fun p => basis ((t.1.1, p.1), p.2))))
        (scaleComb (q ^ (x.length * y.length) * q ^ (x.length * z.length)) (basis ((y, z), x))) := by
      intro j
      rw [bindLin_scale_basis _ ((y, x), z) _ j, coeffAt_scaleComb,
          bindLin_scale_basis _ (z, x) _ j, coeffAt_scaleComb, coeffAt_scaleComb, ← Int.mul_assoc]
    have hR3 : LinEq
        (bindLin (scaleComb (q ^ (x.length * y.length) * q ^ (x.length * z.length)) (basis ((y, z), x)))
          (fun t => bindLin (basis (t.1.1 ++ t.1.2)) (fun m => basis (m, t.2))))
        (scaleComb (q ^ (x.length * y.length) * q ^ (x.length * z.length)) (basis (y ++ z, x))) := by
      intro j
      rw [bindLin_scale_basis _ ((y, z), x) _ j, coeffAt_scaleComb,
          bindLin_basis (y ++ z) (fun m => basis (m, x)) j, coeffAt_scaleComb]
    have hR := linEq_trans (bindLin_congr_left (linEq_trans (bindLin_congr_left hR1 _) hR2) _) hR3
    refine Eq.trans (hL k) (Eq.trans ?_ (hR k).symm)
    rw [coeffAt_scaleComb, coeffAt_scaleComb]
    congr 1
    rw [← Int.pow_add, List.length_append, Nat.mul_add]

private lemma non_involutive_obstruction (q : Int) (hq0 : q ≠ 0) (hq2 : q * q ≠ 1) :
    ∃ A : BraidedAlg (List (Fin 3)),
      (∀ u v : List (Fin 3), LinEq (A.mul (u, v)) (basis (u ++ v))) ∧
      (∀ u v : List (Fin 3), LinEq (A.psi (u, v)) (scaleComb (q ^ (u.length * v.length)) (basis (v, u)))) ∧
      ¬ LinMapEq (antisymDefect A) zeroLin ∧
      ¬ LinMapEq (jacobiDefect A) zeroLin := by
  refine ⟨qFreeAlg q, fun u v => linEq_refl _, fun u v => linEq_refl _, ?_, ?_⟩
  · intro hanti
    let x : List (Fin 3) := [⟨0, by omega⟩]
    let y : List (Fin 3) := [⟨1, by omega⟩]
    have hval := hanti (x, y) (x ++ y)
    rw [antisymDefect_eq (qFreeAlg q) (x, y) (x ++ y)] at hval
    dsimp only [compLin, subLin, idLin, zeroLin, zeroComb, qFreeAlg] at hval
    rw [coeffAt_bindLin_subComb, coeffAt_nil, bindLin_basis (x, y) _,
        bindLin_congr_left (bindLin_scale_basis _ (y, x) _) _ (x ++ y),
        coeffAt_bindLin_scaleComb, bindLin_scale_basis _ (x, y) _ (x ++ y),
        coeffAt_scale_basis, coeffAt_basis, if_pos rfl, if_pos rfl] at hval
    have hq1 : q ^ (x.length * y.length) = q := by
      change q ^ (1 * 1) = q; rw [Nat.mul_one, Int.pow_one]
    have hq1' : q ^ (y.length * x.length) = q := by
      change q ^ (1 * 1) = q; rw [Nat.mul_one, Int.pow_one]
    rw [hq1, hq1'] at hval
    omega
  · intro hjac
    let x : List (Fin 3) := [⟨0, by omega⟩]
    let y : List (Fin 3) := [⟨1, by omega⟩]
    let z : List (Fin 3) := [⟨2, by omega⟩]
    let target : List (Fin 3) := [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩]
    have hq1 : ∀ a b : List (Fin 3), a.length = 1 → b.length = 1 → q ^ (a.length * b.length) = q := by
      intro a b ha hb; rw [ha, hb, Nat.mul_one, Int.pow_one]
    have hval := hjac ((x, y), z) target
    rw [jacobiDefect_eq (qFreeAlg q) ((x, y), z) target] at hval
    have hpsi1_xy : LinEq (psi1 (qFreeAlg q) ((x, y), z)) (scaleComb q (basis ((y, x), z))) := by
      dsimp only [psi1, onLeft, qFreeAlg]
      rw [hq1 x y rfl rfl]
      exact bindLin_scale_basis q (y, x) _
    have hpsi1_sq : LinEq (compLin (psi1 (qFreeAlg q)) (psi1 (qFreeAlg q)) ((x, y), z))
        (scaleComb (q * q) (basis ((x, y), z))) := by
      dsimp only [compLin]
      refine linEq_trans (bindLin_congr_left hpsi1_xy _) ?_
      intro j
      rw [bindLin_scale_basis q ((y, x), z) _ j, coeffAt_scaleComb]
      dsimp only [psi1, onLeft, qFreeAlg]
      rw [hq1 y x rfl rfl, bindLin_scale_basis q (x, y) _ j, coeffAt_scaleComb, coeffAt_scaleComb, ← Int.mul_assoc]
    have hsub1 : LinEq (subLin (compLin (psi1 (qFreeAlg q)) (psi1 (qFreeAlg q))) idLin ((x, y), z))
        (scaleComb (q * q - 1) (basis ((x, y), z))) := by
      intro j
      dsimp only [subLin, idLin]
      rw [coeffAt_subComb, hpsi1_sq j, coeffAt_scale_basis, coeffAt_basis, coeffAt_scale_basis]
      split <;> omega
    have hpsi2 : LinEq
        (compLin (psi2 (qFreeAlg q)) (subLin (compLin (psi1 (qFreeAlg q)) (psi1 (qFreeAlg q))) idLin) ((x, y), z))
        (scaleComb ((q * q - 1) * q) (basis ((x, z), y))) := by
      dsimp only [compLin]
      refine linEq_trans (bindLin_congr_left hsub1 _) ?_
      intro j
      rw [bindLin_scale_basis _ ((x, y), z) _ j, coeffAt_scaleComb]
      dsimp only [psi2, onRight, qFreeAlg]
      rw [hq1 y z rfl rfl, bindLin_scale_basis q (z, y) _ j, coeffAt_scaleComb, coeffAt_scaleComb, ← Int.mul_assoc]
    have hsub2 : LinEq
        (compLin (subLin idLin (psi1 (qFreeAlg q)))
          (compLin (psi2 (qFreeAlg q)) (subLin (compLin (psi1 (qFreeAlg q)) (psi1 (qFreeAlg q))) idLin))
          ((x, y), z))
        (scaleComb ((q * q - 1) * q)
          (subComb (basis ((x, z), y)) (scaleComb q (basis ((z, x), y))))) := by
      dsimp only [compLin]
      refine linEq_trans (bindLin_congr_left hpsi2 _) ?_
      refine linEq_trans (bindLin_scale_basis _ ((x, z), y) _) ?_
      apply linEq_scale_congr
      dsimp only [subLin, idLin, psi1, onLeft, qFreeAlg]
      apply linEq_sub_congr (linEq_refl _)
      rw [hq1 x z rfl rfl]
      exact bindLin_scale_basis q (z, x) _
    have hmul3_eval : ∀ a b c : List (Fin 3),
        LinEq (mul3 (qFreeAlg q) ((a, b), c)) (basis ((a ++ b) ++ c)) := by
      intro a b c
      dsimp only [mul3, compLin, binOnLeft, qFreeAlg]
      exact linEq_trans (bindLin_congr_left (bindLin_basis (a ++ b) _) _) (bindLin_basis (a ++ b, c) _)
    have hfin : coeffAt (compLin (mul3 (qFreeAlg q))
        (compLin (subLin idLin (psi1 (qFreeAlg q)))
          (compLin (psi2 (qFreeAlg q)) (subLin (compLin (psi1 (qFreeAlg q)) (psi1 (qFreeAlg q))) idLin)))
        ((x, y), z)) target =
        coeffAt (bindLin (scaleComb ((q * q - 1) * q)
          (subComb (basis ((x, z), y)) (scaleComb q (basis ((z, x), y))))) (mul3 (qFreeAlg q))) target :=
      bindLin_congr_left hsub2 (mul3 (qFreeAlg q)) target
    rw [hfin] at hval
    dsimp only [zeroLin, zeroComb] at hval
    rw [coeffAt_nil, coeffAt_bindLin_scaleComb,
        coeffAt_bindLin_subComb, bindLin_basis ((x, z), y) _ target,
        bindLin_scale_basis q ((z, x), y) _ target, coeffAt_scaleComb,
        hmul3_eval x z y target, hmul3_eval z x y target, coeffAt_basis, coeffAt_basis] at hval
    have heq : (x ++ z) ++ y = target := rfl
    have hne : (z ++ x) ++ y ≠ target := by decide
    rw [if_pos heq, if_neg hne] at hval
    have hprod : (q * q - 1) * q = 0 := by omega
    rcases Int.mul_eq_zero.mp hprod with hq' | hq
    · exact hq2 (by omega)
    · exact hq0 hq

/-! ### Section 4: Part 4 — Hopf Algebra Adjoint Action & Quantum Jacobi Identity -/

private lemma evalCounit_nil {I : Type} [DecidableEq I] (H : HopfAlg I) :
    evalCounit H [] = 0 := rfl

private lemma evalCounit_cons {I : Type} [DecidableEq I] (H : HopfAlg I)
    (c : Int) (a : I) (v : LinComb I) :
    evalCounit H ((c, a) :: v) = c * H.counit a + evalCounit H v := rfl

private lemma bindLin_counit_scale {I : Type} [DecidableEq I] (H : HopfAlg I)
    (v w : LinComb I) (k : I) :
    coeffAt (bindLin v (fun a => scaleComb (H.counit a) w)) k = evalCounit H v * coeffAt w k := by
  induction v with
  | nil =>
    rw [coeffAt_bindLin_nil, evalCounit_nil]
    omega
  | cons p rest ih =>
    rw [coeffAt_bindLin_cons, coeffAt_scaleComb, ih, evalCounit_cons, Int.add_mul, Int.mul_assoc]

private lemma bindLin_swap {I J K : Type} [DecidableEq K]
    (v : LinComb I) (w : LinComb J) (f : I → J → LinComb K) :
    LinEq (bindLin v (fun a => bindLin w (fun b => f a b)))
      (bindLin w (fun b => bindLin v (fun a => f a b))) := by
  intro k
  induction v with
  | nil =>
    rw [coeffAt_bindLin_nil]
    symm
    induction w with
    | nil => rfl
    | cons q w' ihw =>
      rw [coeffAt_bindLin_cons, coeffAt_bindLin_nil, ihw]
      omega
  | cons p rest ihr =>
    rw [coeffAt_bindLin_cons, ihr]
    clear ihr
    induction w with
    | nil =>
      rw [coeffAt_bindLin_nil, coeffAt_bindLin_nil, coeffAt_bindLin_nil]
      omega
    | cons q w' ihw =>
      rw [coeffAt_bindLin_cons, coeffAt_bindLin_cons, coeffAt_bindLin_cons,
          coeffAt_bindLin_cons, Int.mul_add, Int.mul_add]
      have hcomm : p.1 * (q.1 * coeffAt (f p.2 q.2) k) = q.1 * (p.1 * coeffAt (f p.2 q.2) k) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm p.1 q.1]
      omega

private lemma mulComb_congr_left {I : Type} [DecidableEq I] (H : HopfAlg I)
    {v₁ v₂ : LinComb I} (hv : LinEq v₁ v₂) (w : LinComb I) :
    LinEq (mulComb H v₁ w) (mulComb H v₂ w) :=
  bindLin_congr_left hv _

private lemma mulComb_congr_right {I : Type} [DecidableEq I] (H : HopfAlg I)
    (v : LinComb I) {w₁ w₂ : LinComb I} (hw : LinEq w₁ w₂) :
    LinEq (mulComb H v w₁) (mulComb H v w₂) :=
  bindLin_congr_right v (fun _ => bindLin_congr_left hw _)

private lemma mulComb_basis {I : Type} [DecidableEq I] (H : HopfAlg I) (a b : I) :
    LinEq (mulComb H (basis a) (basis b)) (H.mul (a, b)) := by
  dsimp only [mulComb]
  refine linEq_trans (bindLin_basis a _) ?_
  exact bindLin_basis b (fun x => H.mul (a, x))

private lemma mulComb_assoc {I : Type} [DecidableEq I] (H : HopfAlg I)
    (u v w : LinComb I) :
    LinEq (mulComb H (mulComb H u v) w) (mulComb H u (mulComb H v w)) := by
  dsimp only [mulComb]
  refine linEq_trans (bindLin_assoc u _ _) ?_
  apply bindLin_congr_right
  intro a
  refine linEq_trans (bindLin_assoc v _ _) ?_
  refine linEq_trans ?_ (linEq_symm (bindLin_assoc v _ _))
  apply bindLin_congr_right
  intro b
  have h1 : ∀ c : I, LinEq (bindLin (H.mul (a, b)) (fun m => H.mul (m, c)))
      (bindLin (H.mul (b, c)) (fun m => H.mul (a, m))) := by
    intro c
    have ha := H.mul_assoc ((a, b), c)
    dsimp only [compLin, binOnLeft, binOnRight] at ha
    have hl : LinEq (bindLin (bindLin (H.mul (a, b)) (fun m => basis (m, c))) H.mul)
        (bindLin (H.mul (a, b)) (fun m => H.mul (m, c))) :=
      linEq_trans (bindLin_assoc (H.mul (a, b)) _ H.mul)
        (bindLin_congr_right (H.mul (a, b)) (fun m => bindLin_basis (m, c) H.mul))
    have hr : LinEq (bindLin (bindLin (H.mul (b, c)) (fun m => basis (a, m))) H.mul)
        (bindLin (H.mul (b, c)) (fun m => H.mul (a, m))) :=
      linEq_trans (bindLin_assoc (H.mul (b, c)) _ H.mul)
        (bindLin_congr_right (H.mul (b, c)) (fun m => bindLin_basis (a, m) H.mul))
    exact linEq_trans (linEq_symm hl) (linEq_trans ha hr)
  have hswap : LinEq (bindLin (H.mul (a, b)) (fun m => bindLin w (fun c => H.mul (m, c))))
      (bindLin w (fun c => bindLin (H.mul (a, b)) (fun m => H.mul (m, c)))) :=
    bindLin_swap (H.mul (a, b)) w (fun m c => H.mul (m, c))
  refine linEq_trans hswap ?_
  refine linEq_trans (bindLin_congr_right w h1) ?_
  exact linEq_symm (bindLin_assoc w (fun c => H.mul (b, c)) (fun m => H.mul (a, m)))

private lemma mulComb_bind_left {I J : Type} [DecidableEq I] (H : HopfAlg I)
    (v : LinComb J) (f : LinMap J I) (w : LinComb I) :
    LinEq (mulComb H (bindLin v f) w) (bindLin v (fun a => mulComb H (f a) w)) :=
  bindLin_assoc v f (fun a => bindLin w (fun b => H.mul (a, b)))

private lemma mulComb_bind_right {I J : Type} [DecidableEq I] (H : HopfAlg I)
    (v : LinComb I) (w : LinComb J) (f : LinMap J I) :
    LinEq (mulComb H v (bindLin w f)) (bindLin w (fun b => mulComb H v (f b))) := by
  dsimp only [mulComb]
  refine linEq_trans (bindLin_congr_right v (fun a => bindLin_assoc w f (fun c => H.mul (a, c)))) ?_
  exact bindLin_swap v w (fun a b => bindLin (f b) (fun c => H.mul (a, c)))

private lemma mulComb_unit_left {I : Type} [DecidableEq I] (H : HopfAlg I) (v : LinComb I) :
    LinEq (mulComb H H.unit v) v := by
  dsimp only [mulComb]
  refine linEq_trans (bindLin_swap H.unit v (fun u a => H.mul (u, a))) ?_
  exact linEq_trans (bindLin_congr_right v H.mul_unit_left) (bindLin_id v)

private lemma mulComb_unit_right {I : Type} [DecidableEq I] (H : HopfAlg I) (v : LinComb I) :
    LinEq (mulComb H v H.unit) v := by
  dsimp only [mulComb]
  exact linEq_trans (bindLin_congr_right v H.mul_unit_right) (bindLin_id v)

private lemma mulComb_scale_left {I : Type} [DecidableEq I] (H : HopfAlg I)
    (c : Int) (v w : LinComb I) :
    LinEq (mulComb H (scaleComb c v) w) (scaleComb c (mulComb H v w)) := by
  intro k
  dsimp only [mulComb]
  rw [coeffAt_bindLin_scaleComb, coeffAt_scaleComb]

private lemma mulComb_scale_right {I : Type} [DecidableEq I] (H : HopfAlg I)
    (c : Int) (v w : LinComb I) :
    LinEq (mulComb H v (scaleComb c w)) (scaleComb c (mulComb H v w)) := by
  intro k
  dsimp only [mulComb]
  induction v with
  | nil =>
    rw [coeffAt_bindLin_nil, coeffAt_scaleComb, coeffAt_bindLin_nil]
    omega
  | cons p rest ih =>
    rw [coeffAt_bindLin_cons, coeffAt_bindLin_scaleComb, ih, coeffAt_scaleComb,
        coeffAt_scaleComb, coeffAt_bindLin_cons, Int.mul_add]
    have hcomm : p.1 * (c * coeffAt (bindLin w (fun b => H.mul (p.2, b))) k) =
        c * (p.1 * coeffAt (bindLin w (fun b => H.mul (p.2, b))) k) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm p.1 c]
    rw [hcomm]

private lemma mulComb_neg_right {I : Type} [DecidableEq I] (H : HopfAlg I)
    (v w : LinComb I) :
    LinEq (mulComb H v (negComb w)) (negComb (mulComb H v w)) :=
  mulComb_scale_right H (-1) v w

/-- Convolution product in `Hom(H otimes H, H)` for proving `S(a * b) = S(b) * S(a)`. -/
private def conv2 {I : Type} [DecidableEq I] (H : HopfAlg I)
    (f g : LinMap (I × I) I) : LinMap (I × I) I :=
  fun p =>
    bindLin (H.comul p.1) (fun a =>
      bindLin (H.comul p.2) (fun b =>
        mulComb H (f (a.1, b.1)) (g (a.2, b.2))))

private lemma conv2_congr_left {I : Type} [DecidableEq I] (H : HopfAlg I)
    {f₁ f₂ : LinMap (I × I) I} (hf : LinMapEq f₁ f₂) (g : LinMap (I × I) I) :
    LinMapEq (conv2 H f₁ g) (conv2 H f₂ g) := by
  intro p
  dsimp only [conv2]
  apply bindLin_congr_right
  intro a
  apply bindLin_congr_right
  intro b
  exact mulComb_congr_left H (hf (a.1, b.1)) (g (a.2, b.2))

private lemma conv2_congr_right {I : Type} [DecidableEq I] (H : HopfAlg I)
    (f : LinMap (I × I) I) {g₁ g₂ : LinMap (I × I) I} (hg : LinMapEq g₁ g₂) :
    LinMapEq (conv2 H f g₁) (conv2 H f g₂) := by
  intro p
  dsimp only [conv2]
  apply bindLin_congr_right
  intro a
  apply bindLin_congr_right
  intro b
  exact mulComb_congr_right H (f (a.1, b.1)) (hg (a.2, b.2))

private lemma comul_coassoc_bind {I K : Type} [DecidableEq I] [DecidableEq K]
    (H : HopfAlg I) (a : I) (F : I → I → I → LinComb K) :
    LinEq
      (bindLin (H.comul a) (fun p => bindLin (H.comul p.1) (fun q => F q.1 q.2 p.2)))
      (bindLin (H.comul a) (fun p => bindLin (H.comul p.2) (fun q => F p.1 q.1 q.2))) := by
  let G : (I × I) × I → LinComb K := fun t => F t.1.1 t.1.2 t.2
  have h := bindLin_congr_left (H.comul_coassoc a) G
  have hL : LinEq (bindLin (bindLin (H.comul a) (fun p => bindLin (H.comul p.1) (fun q => basis ((q.1, q.2), p.2)))) G)
      (bindLin (H.comul a) (fun p => bindLin (H.comul p.1) (fun q => F q.1 q.2 p.2))) := by
    refine linEq_trans (bindLin_assoc (H.comul a) _ G) ?_
    apply bindLin_congr_right
    intro p
    refine linEq_trans (bindLin_assoc (H.comul p.1) _ G) ?_
    apply bindLin_congr_right
    intro q
    exact bindLin_basis ((q.1, q.2), p.2) G
  have hR : LinEq (bindLin (bindLin (H.comul a) (fun p => bindLin (H.comul p.2) (fun q => basis ((p.1, q.1), q.2)))) G)
      (bindLin (H.comul a) (fun p => bindLin (H.comul p.2) (fun q => F p.1 q.1 q.2))) := by
    refine linEq_trans (bindLin_assoc (H.comul a) _ G) ?_
    apply bindLin_congr_right
    intro p
    refine linEq_trans (bindLin_assoc (H.comul p.2) _ G) ?_
    apply bindLin_congr_right
    intro q
    exact bindLin_basis ((p.1, q.1), q.2) G
  exact linEq_trans (linEq_symm hL) (linEq_trans h hR)

private lemma counit_left_bind {I K : Type} [DecidableEq I] [DecidableEq K]
    (H : HopfAlg I) (a : I) (F : I → LinComb K) :
    LinEq (bindLin (H.comul a) (fun p => scaleComb (H.counit p.1) (F p.2))) (F a) := by
  have h := bindLin_congr_left (H.counit_left a) F
  have hL : LinEq (bindLin (bindLin (H.comul a) (fun p => scaleComb (H.counit p.1) (basis p.2))) F)
      (bindLin (H.comul a) (fun p => scaleComb (H.counit p.1) (F p.2))) := by
    refine linEq_trans (bindLin_assoc (H.comul a) _ F) ?_
    apply bindLin_congr_right
    intro p k
    rw [coeffAt_bindLin_scaleComb, coeffAt_scaleComb, bindLin_basis p.2 F k]
  exact linEq_trans (linEq_symm hL) (linEq_trans h (bindLin_basis a F))

private lemma counit_right_bind {I K : Type} [DecidableEq I] [DecidableEq K]
    (H : HopfAlg I) (a : I) (F : I → LinComb K) :
    LinEq (bindLin (H.comul a) (fun p => scaleComb (H.counit p.2) (F p.1))) (F a) := by
  have h := bindLin_congr_left (H.counit_right a) F
  have hL : LinEq (bindLin (bindLin (H.comul a) (fun p => scaleComb (H.counit p.2) (basis p.1))) F)
      (bindLin (H.comul a) (fun p => scaleComb (H.counit p.2) (F p.1))) := by
    refine linEq_trans (bindLin_assoc (H.comul a) _ F) ?_
    apply bindLin_congr_right
    intro p k
    rw [coeffAt_bindLin_scaleComb, coeffAt_scaleComb, bindLin_basis p.1 F k]
  exact linEq_trans (linEq_symm hL) (linEq_trans h (bindLin_basis a F))

private lemma conv2_assoc {I : Type} [DecidableEq I] (H : HopfAlg I)
    (f g h : LinMap (I × I) I) :
    LinMapEq (conv2 H (conv2 H f g) h) (conv2 H f (conv2 H g h)) := by
  intro ⟨x, y⟩
  dsimp only [conv2]
  have h1 : LinEq
      (bindLin (H.comul x) (fun a => bindLin (H.comul y) (fun b =>
        mulComb H (bindLin (H.comul a.1) (fun a' => bindLin (H.comul b.1) (fun b' =>
          mulComb H (f (a'.1, b'.1)) (g (a'.2, b'.2))))) (h (a.2, b.2)))))
      (bindLin (H.comul x) (fun a => bindLin (H.comul a.1) (fun a' =>
        bindLin (H.comul y) (fun b => bindLin (H.comul b.1) (fun b' =>
          mulComb H (mulComb H (f (a'.1, b'.1)) (g (a'.2, b'.2))) (h (a.2, b.2))))))) := by
    apply bindLin_congr_right
    intro a
    refine linEq_trans ?_ (bindLin_swap (H.comul y) (H.comul a.1) _)
    apply bindLin_congr_right
    intro b
    dsimp only [mulComb]
    refine linEq_trans (bindLin_assoc (H.comul a.1) _ _) ?_
    apply bindLin_congr_right
    intro a'
    exact bindLin_assoc (H.comul b.1) _ _
  have h2 : LinEq
      (bindLin (H.comul x) (fun a => bindLin (H.comul a.2) (fun a' =>
        bindLin (H.comul y) (fun b => bindLin (H.comul b.2) (fun b' =>
          mulComb H (f (a.1, b.1)) (mulComb H (g (a'.1, b'.1)) (h (a'.2, b'.2))))))))
      (bindLin (H.comul x) (fun a => bindLin (H.comul y) (fun b =>
        mulComb H (f (a.1, b.1)) (bindLin (H.comul a.2) (fun a' => bindLin (H.comul b.2) (fun b' =>
          mulComb H (g (a'.1, b'.1)) (h (a'.2, b'.2)))))))) := by
    apply bindLin_congr_right
    intro a
    refine linEq_trans (bindLin_swap (H.comul a.2) (H.comul y) _) ?_
    apply bindLin_congr_right
    intro b
    refine linEq_trans ?_ (linEq_symm (mulComb_bind_right H (f (a.1, b.1)) (H.comul a.2) _))
    apply bindLin_congr_right
    intro a'
    exact linEq_symm (mulComb_bind_right H (f (a.1, b.1)) (H.comul b.2) _)
  refine linEq_trans h1 ?_
  refine linEq_trans (comul_coassoc_bind H x (fun a1 a2 a3 =>
    bindLin (H.comul y) (fun b => bindLin (H.comul b.1) (fun b' =>
      mulComb H (mulComb H (f (a1, b'.1)) (g (a2, b'.2))) (h (a3, b.2)))))) ?_
  refine linEq_trans ?_ h2
  apply bindLin_congr_right
  intro a
  apply bindLin_congr_right
  intro a'
  refine linEq_trans (comul_coassoc_bind H y (fun b1 b2 b3 =>
    mulComb H (mulComb H (f (a.1, b1)) (g (a'.1, b2))) (h (a'.2, b3)))) ?_
  apply bindLin_congr_right
  intro b
  apply bindLin_congr_right
  intro b'
  exact mulComb_assoc H (f (a.1, b.1)) (g (a'.1, b'.1)) (h (a'.2, b'.2))

/-- Unit of the convolution algebra `Hom(H otimes H, H)`. -/
private def convUnit2 {I : Type} [DecidableEq I] (H : HopfAlg I) : LinMap (I × I) I :=
  fun p => scaleComb (H.counit p.1 * H.counit p.2) H.unit

private lemma conv2_unit_left {I : Type} [DecidableEq I] (H : HopfAlg I) (f : LinMap (I × I) I) :
    LinMapEq (conv2 H (convUnit2 H) f) f := by
  intro ⟨x, y⟩
  dsimp only [conv2, convUnit2]
  have h1 : LinEq
      (bindLin (H.comul x) (fun a => bindLin (H.comul y) (fun b =>
        mulComb H (scaleComb (H.counit a.1 * H.counit b.1) H.unit) (f (a.2, b.2)))))
      (bindLin (H.comul x) (fun a => scaleComb (H.counit a.1)
        (bindLin (H.comul y) (fun b => scaleComb (H.counit b.1) (f (a.2, b.2)))))) := by
    apply bindLin_congr_right
    intro a k
    rw [coeffAt_scaleComb]
    have hs : LinEq
        (bindLin (H.comul y) (fun b =>
          mulComb H (scaleComb (H.counit a.1 * H.counit b.1) H.unit) (f (a.2, b.2))))
        (bindLin (H.comul y) (fun b =>
          scaleComb (H.counit a.1) (scaleComb (H.counit b.1) (f (a.2, b.2))))) := by
      apply bindLin_congr_right
      intro b j
      rw [mulComb_scale_left H _ H.unit _ j, coeffAt_scaleComb, mulComb_unit_left H _ j,
          coeffAt_scaleComb, coeffAt_scaleComb, Int.mul_assoc]
    rw [hs k]
    induction (H.comul y) with
    | nil =>
      rw [coeffAt_bindLin_nil, coeffAt_bindLin_nil]
      omega
    | cons q rest ih =>
      rw [coeffAt_bindLin_cons, coeffAt_bindLin_cons, coeffAt_scaleComb, ih, Int.mul_add]
      have hcomm : q.1 * (H.counit a.1 * coeffAt (scaleComb (H.counit q.2.1) (f (a.2, q.2.2))) k) =
          H.counit a.1 * (q.1 * coeffAt (scaleComb (H.counit q.2.1) (f (a.2, q.2.2))) k) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm q.1 (H.counit a.1)]
      rw [hcomm]
  refine linEq_trans h1 ?_
  refine linEq_trans (counit_left_bind H x (fun a2 =>
    bindLin (H.comul y) (fun b => scaleComb (H.counit b.1) (f (a2, b.2))))) ?_
  exact counit_left_bind H y (fun b2 => f (x, b2))

private lemma conv2_unit_right {I : Type} [DecidableEq I] (H : HopfAlg I) (f : LinMap (I × I) I) :
    LinMapEq (conv2 H f (convUnit2 H)) f := by
  intro ⟨x, y⟩
  dsimp only [conv2, convUnit2]
  have h1 : LinEq
      (bindLin (H.comul x) (fun a => bindLin (H.comul y) (fun b =>
        mulComb H (f (a.1, b.1)) (scaleComb (H.counit a.2 * H.counit b.2) H.unit))))
      (bindLin (H.comul x) (fun a => scaleComb (H.counit a.2)
        (bindLin (H.comul y) (fun b => scaleComb (H.counit b.2) (f (a.1, b.1)))))) := by
    apply bindLin_congr_right
    intro a k
    rw [coeffAt_scaleComb]
    have hs : LinEq
        (bindLin (H.comul y) (fun b =>
          mulComb H (f (a.1, b.1)) (scaleComb (H.counit a.2 * H.counit b.2) H.unit)))
        (bindLin (H.comul y) (fun b =>
          scaleComb (H.counit a.2) (scaleComb (H.counit b.2) (f (a.1, b.1))))) := by
      apply bindLin_congr_right
      intro b j
      rw [mulComb_scale_right H _ _ H.unit j, coeffAt_scaleComb, mulComb_unit_right H _ j,
          coeffAt_scaleComb, coeffAt_scaleComb, Int.mul_assoc]
    rw [hs k]
    induction (H.comul y) with
    | nil =>
      rw [coeffAt_bindLin_nil, coeffAt_bindLin_nil]
      omega
    | cons q rest ih =>
      rw [coeffAt_bindLin_cons, coeffAt_bindLin_cons, coeffAt_scaleComb, ih, Int.mul_add]
      have hcomm : q.1 * (H.counit a.2 * coeffAt (scaleComb (H.counit q.2.2) (f (a.1, q.2.1))) k) =
          H.counit a.2 * (q.1 * coeffAt (scaleComb (H.counit q.2.2) (f (a.1, q.2.1))) k) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm q.1 (H.counit a.2)]
      rw [hcomm]
  refine linEq_trans h1 ?_
  refine linEq_trans (counit_right_bind H x (fun a1 =>
    bindLin (H.comul y) (fun b => scaleComb (H.counit b.2) (f (a1, b.1))))) ?_
  exact counit_right_bind H y (fun b1 => f (x, b1))

/-- Standard Hopf algebra theorem: the antipode is an algebra anti-homomorphism,
    `S(a * b) = S(b) * S(a)`. -/
private lemma antipode_antihom {I : Type} [DecidableEq I] (H : HopfAlg I) (a b : I) :
    LinEq (bindLin (H.mul (a, b)) H.antipode) (mulComb H (H.antipode b) (H.antipode a)) := by
  let L : LinMap (I × I) I := fun p => bindLin (H.mul p) H.antipode
  let R : LinMap (I × I) I := fun p => mulComb H (H.antipode p.2) (H.antipode p.1)
  have hLm : LinMapEq (conv2 H L H.mul) (convUnit2 H) := by
    intro ⟨x, y⟩
    dsimp only [conv2, L, convUnit2]
    let F : LinMap (I × I) I := fun q => bindLin (H.antipode q.1) (fun s => H.mul (s, q.2))
    have h1 : LinEq
        (bindLin (H.comul x) (fun ax => bindLin (H.comul y) (fun by_ =>
          mulComb H (bindLin (H.mul (ax.1, by_.1)) H.antipode) (H.mul (ax.2, by_.2)))))
        (bindLin (bindLin (H.mul (x, y)) H.comul) F) := by
      refine linEq_trans ?_ (linEq_symm (bindLin_congr_left (H.comul_mul x y) F))
      refine linEq_trans ?_ (linEq_symm (bindLin_assoc (H.comul x) _ F))
      apply bindLin_congr_right
      intro ax
      refine linEq_trans ?_ (linEq_symm (bindLin_assoc (H.comul y) _ F))
      apply bindLin_congr_right
      intro by_
      refine linEq_trans ?_ (linEq_symm (bindLin_tensorPair (H.mul (ax.1, by_.1)) (H.mul (ax.2, by_.2)) F))
      dsimp only [mulComb, F]
      refine linEq_trans (bindLin_assoc (H.mul (ax.1, by_.1)) H.antipode _) ?_
      apply bindLin_congr_right
      intro m
      exact bindLin_swap (H.antipode m) (H.mul (ax.2, by_.2)) (fun s n => H.mul (s, n))
    refine linEq_trans h1 ?_
    refine linEq_trans (bindLin_assoc (H.mul (x, y)) H.comul F) ?_
    refine linEq_trans (bindLin_congr_right (H.mul (x, y)) H.antipode_left) ?_
    intro k
    have hsc : ∀ v : LinComb I,
        coeffAt (bindLin v (fun m => scaleComb (H.counit m) H.unit)) k =
          evalCounit H v * coeffAt H.unit k := by
      intro v
      induction v with
      | nil =>
        rw [coeffAt_bindLin_nil, evalCounit_nil]
        omega
      | cons q rest ih =>
        rw [coeffAt_bindLin_cons, coeffAt_scaleComb, ih, evalCounit_cons, Int.add_mul, Int.mul_assoc]
    rw [hsc (H.mul (x, y)), coeffAt_scaleComb]
    have hc : evalCounit H (H.mul (x, y)) = H.counit x * H.counit y := H.counit_mul x y
    rw [hc]
  have hmR : LinMapEq (conv2 H H.mul R) (convUnit2 H) := by
    intro ⟨x, y⟩
    dsimp only [conv2, R, convUnit2]
    have h1 : LinEq
        (bindLin (H.comul x) (fun ax => bindLin (H.comul y) (fun by_ =>
          mulComb H (H.mul (ax.1, by_.1)) (mulComb H (H.antipode by_.2) (H.antipode ax.2)))))
        (bindLin (H.comul x) (fun ax =>
          mulComb H (mulComb H (basis ax.1)
            (bindLin (H.comul y) (fun by_ => bindLin (H.antipode by_.2) (fun s => H.mul (by_.1, s)))))
            (H.antipode ax.2))) := by
      apply bindLin_congr_right
      intro ax
      have hstep : LinEq
          (bindLin (H.comul y) (fun by_ =>
            mulComb H (H.mul (ax.1, by_.1)) (mulComb H (H.antipode by_.2) (H.antipode ax.2))))
          (bindLin (H.comul y) (fun by_ =>
            mulComb H (mulComb H (basis ax.1) (bindLin (H.antipode by_.2) (fun s => H.mul (by_.1, s))))
              (H.antipode ax.2))) := by
        apply bindLin_congr_right
        intro by_
        refine linEq_trans (linEq_symm (mulComb_congr_left H (mulComb_basis H ax.1 by_.1) _)) ?_
        refine linEq_trans (linEq_symm (mulComb_assoc H (mulComb H (basis ax.1) (basis by_.1)) (H.antipode by_.2) (H.antipode ax.2))) ?_
        apply mulComb_congr_left
        refine linEq_trans (mulComb_assoc H (basis ax.1) (basis by_.1) (H.antipode by_.2)) ?_
        apply mulComb_congr_right
        dsimp only [mulComb]
        exact bindLin_basis by_.1 _
      refine linEq_trans hstep ?_
      refine linEq_trans (linEq_symm (mulComb_bind_left H (H.comul y) _ (H.antipode ax.2))) ?_
      exact mulComb_congr_left H (linEq_symm (mulComb_bind_right H (basis ax.1) (H.comul y) _)) (H.antipode ax.2)
    refine linEq_trans h1 ?_
    have h2 : LinEq
        (bindLin (H.comul x) (fun ax =>
          mulComb H (mulComb H (basis ax.1)
            (bindLin (H.comul y) (fun by_ => bindLin (H.antipode by_.2) (fun s => H.mul (by_.1, s)))))
            (H.antipode ax.2)))
        (scaleComb (H.counit y)
          (bindLin (H.comul x) (fun ax => bindLin (H.antipode ax.2) (fun s => H.mul (ax.1, s))))) := by
      have h2a : LinEq
          (bindLin (H.comul x) (fun ax =>
            mulComb H (mulComb H (basis ax.1)
              (bindLin (H.comul y) (fun by_ => bindLin (H.antipode by_.2) (fun s => H.mul (by_.1, s)))))
              (H.antipode ax.2)))
          (bindLin (H.comul x) (fun ax =>
            scaleComb (H.counit y) (bindLin (H.antipode ax.2) (fun s => H.mul (ax.1, s))))) := by
        apply bindLin_congr_right
        intro ax
        refine linEq_trans (mulComb_congr_left H (mulComb_congr_right H (basis ax.1) (H.antipode_right y)) _) ?_
        refine linEq_trans (mulComb_congr_left H (mulComb_scale_right H (H.counit y) (basis ax.1) H.unit) _) ?_
        refine linEq_trans (mulComb_scale_left H (H.counit y) _ _) ?_
        apply linEq_scale_congr
        refine linEq_trans (mulComb_congr_left H (mulComb_unit_right H (basis ax.1)) _) ?_
        dsimp only [mulComb]
        exact bindLin_basis ax.1 _
      refine linEq_trans h2a ?_
      intro k
      rw [coeffAt_scaleComb]
      induction (H.comul x) with
      | nil =>
        rw [coeffAt_bindLin_nil, coeffAt_bindLin_nil]
        omega
      | cons p rest ih =>
        rw [coeffAt_bindLin_cons, coeffAt_bindLin_cons, coeffAt_scaleComb, ih, Int.mul_add]
        have hcomm : p.1 * (H.counit y * coeffAt (bindLin (H.antipode p.2.2) (fun s => H.mul (p.2.1, s))) k) =
            H.counit y * (p.1 * coeffAt (bindLin (H.antipode p.2.2) (fun s => H.mul (p.2.1, s))) k) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm p.1 (H.counit y)]
        rw [hcomm]
    refine linEq_trans h2 ?_
    refine linEq_trans (linEq_scale_congr (H.counit y) (H.antipode_right x)) ?_
    intro k
    rw [coeffAt_scaleComb, coeffAt_scaleComb, coeffAt_scaleComb, ← Int.mul_assoc, Int.mul_comm (H.counit y)]
  have hLR : LinMapEq L R :=
    linMapEq_trans (linMapEq_symm (conv2_unit_right H L))
      (linMapEq_trans (conv2_congr_right H L (linMapEq_symm hmR))
        (linMapEq_trans (linMapEq_symm (conv2_assoc H L H.mul R))
          (linMapEq_trans (conv2_congr_left H hLm R)
            (conv2_unit_left H R))))
  exact hLR (a, b)

private lemma antipode_unit {I : Type} [DecidableEq I] (H : HopfAlg I) :
    LinEq (bindLin H.unit H.antipode) H.unit := by
  have h1 : LinEq (bindLin (bindLin H.unit H.comul) (fun p => bindLin (H.antipode p.1) (fun s => H.mul (s, p.2))))
      (scaleComb (evalCounit H H.unit) H.unit) := by
    refine linEq_trans (bindLin_assoc H.unit H.comul _) ?_
    refine linEq_trans (bindLin_congr_right H.unit H.antipode_left) ?_
    intro k
    rw [bindLin_counit_scale H H.unit H.unit k, coeffAt_scaleComb]
  have h2 : LinEq (bindLin (bindLin H.unit H.comul) (fun p => bindLin (H.antipode p.1) (fun s => H.mul (s, p.2))))
      (bindLin H.unit H.antipode) := by
    refine linEq_trans (bindLin_congr_left H.comul_unit _) ?_
    refine linEq_trans (bindLin_tensorPair H.unit H.unit _) ?_
    have hsw : LinEq (bindLin H.unit (fun u => bindLin H.unit (fun v => bindLin (H.antipode u) (fun s => H.mul (s, v)))))
        (mulComb H (bindLin H.unit H.antipode) H.unit) := by
      dsimp only [mulComb]
      refine linEq_trans ?_ (linEq_symm (bindLin_assoc H.unit H.antipode _))
      apply bindLin_congr_right
      intro u
      exact bindLin_swap H.unit (H.antipode u) (fun v s => H.mul (s, v))
    exact linEq_trans hsw (mulComb_unit_right H (bindLin H.unit H.antipode))
  refine linEq_trans (linEq_symm h2) (linEq_trans h1 ?_)
  intro k
  rw [coeffAt_scaleComb]
  have hc : evalCounit H H.unit = 1 := H.counit_unit
  rw [hc]
  omega

private lemma hopfAdComb_congr_left {I : Type} [DecidableEq I] (H : HopfAlg I)
    {h₁ h₂ : LinComb I} (hh : LinEq h₁ h₂) (x : LinComb I) :
    LinEq (hopfAdComb H h₁ x) (hopfAdComb H h₂ x) :=
  bindLin_congr_left hh _

private lemma hopfAdComb_congr_right {I : Type} [DecidableEq I] (H : HopfAlg I)
    (h : LinComb I) {x₁ x₂ : LinComb I} (hx : LinEq x₁ x₂) :
    LinEq (hopfAdComb H h x₁) (hopfAdComb H h x₂) :=
  bindLin_congr_right h (fun _ => bindLin_congr_left hx _)

private lemma hopfAdComb_eq_comul {I : Type} [DecidableEq I] (H : HopfAlg I)
    (h x : LinComb I) :
    LinEq (hopfAdComb H h x)
      (bindLin (bindLin h H.comul) (fun c =>
        mulComb H (mulComb H (basis c.1) x) (H.antipode c.2))) := by
  dsimp only [hopfAdComb, hopfAd]
  refine linEq_trans ?_ (linEq_symm (bindLin_assoc h H.comul _))
  apply bindLin_congr_right
  intro a
  refine linEq_trans (bindLin_swap x (H.comul a) _) ?_
  apply bindLin_congr_right
  intro c
  refine linEq_trans (bindLin_swap x (H.antipode c.2) _) ?_
  dsimp only [mulComb]
  refine linEq_trans ?_ (linEq_symm (bindLin_swap (bindLin (basis c.1) (fun u => bindLin x (fun b => H.mul (u, b)))) (H.antipode c.2) _))
  apply bindLin_congr_right
  intro s
  refine linEq_trans ?_ (linEq_symm (bindLin_congr_left (bindLin_basis c.1 _) _))
  exact linEq_symm (bindLin_assoc x (fun b => H.mul (c.1, b)) (fun m => H.mul (m, s)))

private lemma hopfAdComb_unit {I : Type} [DecidableEq I] (H : HopfAlg I) (x : LinComb I) :
    LinEq (hopfAdComb H H.unit x) x := by
  refine linEq_trans (hopfAdComb_eq_comul H H.unit x) ?_
  refine linEq_trans (bindLin_congr_left H.comul_unit _) ?_
  refine linEq_trans (bindLin_tensorPair H.unit H.unit _) ?_
  have h1 : LinEq (bindLin H.unit (fun u => bindLin H.unit (fun v =>
        mulComb H (mulComb H (basis u) x) (H.antipode v))))
      (mulComb H (mulComb H H.unit x) (bindLin H.unit H.antipode)) := by
    have hstep1 : LinEq (bindLin H.unit (fun u => bindLin H.unit (fun v =>
          mulComb H (mulComb H (basis u) x) (H.antipode v))))
        (bindLin H.unit (fun u => mulComb H (mulComb H (basis u) x) (bindLin H.unit H.antipode))) :=
      bindLin_congr_right H.unit (fun u => linEq_symm (mulComb_bind_right H (mulComb H (basis u) x) H.unit H.antipode))
    refine linEq_trans hstep1 ?_
    refine linEq_trans (linEq_symm (mulComb_bind_left H H.unit (fun u => mulComb H (basis u) x) (bindLin H.unit H.antipode))) ?_
    apply mulComb_congr_left
    exact bindLin_congr_right H.unit (fun u => bindLin_basis u _)
  refine linEq_trans h1 ?_
  refine linEq_trans (mulComb_congr_right H _ (antipode_unit H)) ?_
  refine linEq_trans (mulComb_unit_right H _) ?_
  exact mulComb_unit_left H x

private lemma hopfAdComb_action {I : Type} [DecidableEq I] (H : HopfAlg I)
    (h k x : LinComb I) :
    LinEq (hopfAdComb H h (hopfAdComb H k x)) (hopfAdComb H (mulComb H h k) x) := by
  have hbasis : ∀ a b c : I,
      LinEq (hopfAdComb H (basis a) (hopfAdComb H (basis b) (basis c)))
        (hopfAdComb H (H.mul (a, b)) (basis c)) := by
    intro a b c
    refine linEq_trans (hopfAdComb_eq_comul H (basis a) _) ?_
    refine linEq_trans (bindLin_congr_left (bindLin_basis a H.comul) _) ?_
    refine linEq_trans ?_ (linEq_symm (hopfAdComb_eq_comul H (H.mul (a, b)) (basis c)))
    refine linEq_trans ?_ (linEq_symm (bindLin_congr_left (H.comul_mul a b) _))
    refine linEq_trans ?_ (linEq_symm (bindLin_assoc (H.comul a) _ _))
    apply bindLin_congr_right
    intro ax
    refine linEq_trans ?_ (linEq_symm (bindLin_assoc (H.comul b) _ _))
    have hinner : LinEq (hopfAdComb H (basis b) (basis c))
        (bindLin (H.comul b) (fun by_ => mulComb H (mulComb H (basis by_.1) (basis c)) (H.antipode by_.2))) :=
      linEq_trans (hopfAdComb_eq_comul H (basis b) (basis c))
        (bindLin_congr_left (bindLin_basis b H.comul) _)
    refine linEq_trans (mulComb_congr_left H (mulComb_congr_right H (basis ax.1) hinner) (H.antipode ax.2)) ?_
    have hpull : LinEq
        (mulComb H (mulComb H (basis ax.1)
          (bindLin (H.comul b) (fun by_ => mulComb H (mulComb H (basis by_.1) (basis c)) (H.antipode by_.2))))
          (H.antipode ax.2))
        (bindLin (H.comul b) (fun by_ =>
          mulComb H (mulComb H (basis ax.1) (mulComb H (mulComb H (basis by_.1) (basis c)) (H.antipode by_.2)))
            (H.antipode ax.2))) :=
      linEq_trans
        (mulComb_congr_left H (mulComb_bind_right H (basis ax.1) (H.comul b) _) (H.antipode ax.2))
        (mulComb_bind_left H (H.comul b) _ (H.antipode ax.2))
    refine linEq_trans hpull ?_
    apply bindLin_congr_right
    intro by_
    refine linEq_trans ?_ (linEq_symm (bindLin_tensorPair (H.mul (ax.1, by_.1)) (H.mul (ax.2, by_.2)) _))
    have hrhs : LinEq
        (bindLin (H.mul (ax.1, by_.1)) (fun m1 => bindLin (H.mul (ax.2, by_.2)) (fun m2 =>
          mulComb H (mulComb H (basis m1) (basis c)) (H.antipode m2))))
        (mulComb H (mulComb H (H.mul (ax.1, by_.1)) (basis c)) (bindLin (H.mul (ax.2, by_.2)) H.antipode)) := by
      have hstep : LinEq
          (bindLin (H.mul (ax.1, by_.1)) (fun m1 => bindLin (H.mul (ax.2, by_.2)) (fun m2 =>
            mulComb H (mulComb H (basis m1) (basis c)) (H.antipode m2))))
          (bindLin (H.mul (ax.1, by_.1)) (fun m1 =>
            mulComb H (mulComb H (basis m1) (basis c)) (bindLin (H.mul (ax.2, by_.2)) H.antipode))) :=
        bindLin_congr_right (H.mul (ax.1, by_.1)) (fun m1 =>
          linEq_symm (mulComb_bind_right H (mulComb H (basis m1) (basis c)) (H.mul (ax.2, by_.2)) H.antipode))
      refine linEq_trans hstep ?_
      refine linEq_trans (linEq_symm (mulComb_bind_left H (H.mul (ax.1, by_.1))
        (fun m1 => mulComb H (basis m1) (basis c)) (bindLin (H.mul (ax.2, by_.2)) H.antipode))) ?_
      apply mulComb_congr_left
      exact bindLin_congr_right (H.mul (ax.1, by_.1)) (fun m1 => bindLin_basis m1 _)
    refine linEq_trans ?_ (linEq_symm hrhs)
    refine linEq_trans ?_ (mulComb_congr_right H _ (linEq_symm (antipode_antihom H ax.2 by_.2)))
    refine linEq_trans ?_ (mulComb_congr_left H (mulComb_congr_left H (mulComb_basis H ax.1 by_.1) (basis c)) _)
    refine linEq_trans (mulComb_assoc H (basis ax.1) _ (H.antipode ax.2)) ?_
    refine linEq_trans (mulComb_congr_right H (basis ax.1)
      (mulComb_assoc H (mulComb H (basis by_.1) (basis c)) (H.antipode by_.2) (H.antipode ax.2))) ?_
    refine linEq_trans (linEq_symm (mulComb_assoc H (basis ax.1) (mulComb H (basis by_.1) (basis c))
      (mulComb H (H.antipode by_.2) (H.antipode ax.2)))) ?_
    apply mulComb_congr_left
    exact linEq_symm (mulComb_assoc H (basis ax.1) (basis by_.1) (basis c))
  dsimp only [hopfAdComb, mulComb]
  refine linEq_trans ?_ (linEq_symm (bindLin_assoc h _ _))
  apply bindLin_congr_right
  intro a
  refine linEq_trans (bindLin_assoc k _ _) ?_
  refine linEq_trans ?_ (linEq_symm (bindLin_assoc k _ _))
  apply bindLin_congr_right
  intro b
  refine linEq_trans (bindLin_assoc x _ _) ?_
  refine linEq_trans ?_ (linEq_symm (bindLin_swap (H.mul (a, b)) x _))
  apply bindLin_congr_right
  intro c
  have hb := hbasis a b c
  dsimp only [hopfAdComb] at hb
  have hL : LinEq (bindLin (basis a) (fun u => bindLin (bindLin (basis b) (fun v => bindLin (basis c) (fun w => hopfAd H (v, w)))) (fun y => hopfAd H (u, y))))
      (bindLin (hopfAd H (b, c)) (fun y => hopfAd H (a, y))) := by
    refine linEq_trans (bindLin_basis a _) ?_
    apply bindLin_congr_left
    refine linEq_trans (bindLin_basis b _) ?_
    exact bindLin_basis c (fun w => hopfAd H (b, w))
  have hR : LinEq (bindLin (H.mul (a, b)) (fun m => bindLin (basis c) (fun w => hopfAd H (m, w))))
      (bindLin (H.mul (a, b)) (fun m => hopfAd H (m, c))) :=
    bindLin_congr_right (H.mul (a, b)) (fun m => bindLin_basis c (fun w => hopfAd H (m, w)))
  exact linEq_trans (linEq_symm hL) (linEq_trans hb hR)

/-- Key Hopf algebra identity: `sum ad(h_(1), k) * h_(2) = h * k`. -/
private lemma hopfAd_mul_cancel {I : Type} [DecidableEq I] (H : HopfAlg I)
    (h k : LinComb I) :
    LinEq (bindLin (bindLin h H.comul) (fun p => mulComb H (hopfAdComb H (basis p.1) k) (basis p.2)))
      (mulComb H h k) := by
  refine linEq_trans (bindLin_assoc h H.comul _) ?_
  have hbasis : ∀ a : I,
      LinEq (bindLin (H.comul a) (fun p => mulComb H (hopfAdComb H (basis p.1) k) (basis p.2)))
        (mulComb H (basis a) k) := by
    intro a
    have h1 : LinEq
        (bindLin (H.comul a) (fun p => mulComb H (hopfAdComb H (basis p.1) k) (basis p.2)))
        (bindLin (H.comul a) (fun p => bindLin (H.comul p.1) (fun q =>
          mulComb H (mulComb H (mulComb H (basis q.1) k) (H.antipode q.2)) (basis p.2)))) := by
      apply bindLin_congr_right
      intro p
      have had : LinEq (hopfAdComb H (basis p.1) k)
          (bindLin (H.comul p.1) (fun q => mulComb H (mulComb H (basis q.1) k) (H.antipode q.2))) :=
        linEq_trans (hopfAdComb_eq_comul H (basis p.1) k)
          (bindLin_congr_left (bindLin_basis p.1 H.comul) _)
      refine linEq_trans (mulComb_congr_left H had (basis p.2)) ?_
      dsimp only [mulComb]
      exact bindLin_assoc (H.comul p.1) _ _
    refine linEq_trans h1 ?_
    refine linEq_trans (comul_coassoc_bind H a (fun a1 a2 a3 =>
      mulComb H (mulComb H (mulComb H (basis a1) k) (H.antipode a2)) (basis a3))) ?_
    have h2 : LinEq
        (bindLin (H.comul a) (fun p => bindLin (H.comul p.2) (fun q =>
          mulComb H (mulComb H (mulComb H (basis p.1) k) (H.antipode q.1)) (basis q.2))))
        (bindLin (H.comul a) (fun p =>
          mulComb H (mulComb H (basis p.1) k)
            (bindLin (H.comul p.2) (fun q => bindLin (H.antipode q.1) (fun s => H.mul (s, q.2)))))) := by
      apply bindLin_congr_right
      intro p
      have ha : LinEq
          (bindLin (H.comul p.2) (fun q =>
            mulComb H (mulComb H (mulComb H (basis p.1) k) (H.antipode q.1)) (basis q.2)))
          (bindLin (H.comul p.2) (fun q =>
            mulComb H (mulComb H (basis p.1) k) (bindLin (H.antipode q.1) (fun s => H.mul (s, q.2))))) := by
        apply bindLin_congr_right
        intro q
        refine linEq_trans (mulComb_assoc H (mulComb H (basis p.1) k) (H.antipode q.1) (basis q.2)) ?_
        apply mulComb_congr_right
        dsimp only [mulComb]
        apply bindLin_congr_right
        intro s
        exact bindLin_basis q.2 (fun u => H.mul (s, u))
      refine linEq_trans ha ?_
      exact linEq_symm (mulComb_bind_right H (mulComb H (basis p.1) k) (H.comul p.2) _)
    refine linEq_trans h2 ?_
    have h3 : LinEq
        (bindLin (H.comul a) (fun p =>
          mulComb H (mulComb H (basis p.1) k)
            (bindLin (H.comul p.2) (fun q => bindLin (H.antipode q.1) (fun s => H.mul (s, q.2))))))
        (bindLin (H.comul a) (fun p => scaleComb (H.counit p.2) (mulComb H (basis p.1) k))) := by
      apply bindLin_congr_right
      intro p
      refine linEq_trans (mulComb_congr_right H _ (H.antipode_left p.2)) ?_
      refine linEq_trans (mulComb_scale_right H (H.counit p.2) _ H.unit) ?_
      exact linEq_scale_congr (H.counit p.2) (mulComb_unit_right H _)
    refine linEq_trans h3 ?_
    exact counit_right_bind H a (fun a1 => mulComb H (basis a1) k)
  refine linEq_trans (bindLin_congr_right h hbasis) ?_
  dsimp only [mulComb]
  apply bindLin_congr_right
  intro a
  exact bindLin_basis a _

/-- Majid-Woronowicz Quantum Jacobi Identity for any Hopf algebra `H`. -/
private lemma hopfAdComb_quantum_jacobi {I : Type} [DecidableEq I] (H : HopfAlg I)
    (h k x : LinComb I) :
    LinEq
      (hopfAdComb H h (hopfAdComb H k x))
      (bindLin (bindLin h H.comul) (fun p =>
        hopfAdComb H (hopfAdComb H (basis p.1) k) (hopfAdComb H (basis p.2) x))) := by
  refine linEq_trans (hopfAdComb_action H h k x) ?_
  refine linEq_trans (hopfAdComb_congr_left H (linEq_symm (hopfAd_mul_cancel H h k)) x) ?_
  have h1 : LinEq
      (hopfAdComb H (bindLin (bindLin h H.comul) (fun p => mulComb H (hopfAdComb H (basis p.1) k) (basis p.2))) x)
      (bindLin (bindLin h H.comul) (fun p => hopfAdComb H (mulComb H (hopfAdComb H (basis p.1) k) (basis p.2)) x)) := by
    dsimp only [hopfAdComb]
    exact bindLin_assoc (bindLin h H.comul) _ _
  refine linEq_trans h1 ?_
  apply bindLin_congr_right
  intro p
  exact linEq_symm (hopfAdComb_action H (hopfAdComb H (basis p.1) k) (basis p.2) x)

/-- For a `g`-skew-primitive element `h`, `S(h) = -(S(g) * h)`. -/
private lemma skewPrimitive_antipode {I : Type} [DecidableEq I] (H : HopfAlg I)
    {g h : LinComb I} (hsp : IsSkewPrimitive H g h) :
    LinEq (bindLin h H.antipode) (negComb (mulComb H (bindLin g H.antipode) h)) := by
  let F : LinMap (I × I) I := fun p => bindLin (H.antipode p.1) (fun s => H.mul (s, p.2))
  have h1 : LinEq (bindLin (bindLin h H.comul) F) zeroComb := by
    refine linEq_trans (bindLin_assoc h H.comul F) ?_
    refine linEq_trans (bindLin_congr_right h H.antipode_left) ?_
    intro k
    have hsc : ∀ v : LinComb I,
        coeffAt (bindLin v (fun a => scaleComb (H.counit a) H.unit)) k =
          evalCounit H v * coeffAt H.unit k := by
      intro v
      induction v with
      | nil =>
        rw [coeffAt_bindLin_nil, evalCounit_nil]
        omega
      | cons p rest ih =>
        rw [coeffAt_bindLin_cons, coeffAt_scaleComb, ih, evalCounit_cons, Int.add_mul, Int.mul_assoc]
    rw [hsc h, hsp.2, zeroComb, coeffAt_nil]
    omega
  have h2 : LinEq (bindLin (bindLin h H.comul) F)
      (addComb (bindLin h H.antipode) (mulComb H (bindLin g H.antipode) h)) := by
    refine linEq_trans (bindLin_congr_left hsp.1 F) ?_
    intro k
    rw [coeffAt_bindLin_addComb, coeffAt_addComb]
    have ha : LinEq (bindLin (tensorPair h H.unit) F) (bindLin h H.antipode) := by
      refine linEq_trans (bindLin_tensorPair h H.unit F) ?_
      have hsw : LinEq (bindLin h (fun a => bindLin H.unit (fun u => F (a, u))))
          (mulComb H (bindLin h H.antipode) H.unit) := by
        dsimp only [mulComb, F]
        refine linEq_trans ?_ (linEq_symm (bindLin_assoc h H.antipode _))
        apply bindLin_congr_right
        intro a
        exact bindLin_swap H.unit (H.antipode a) (fun u s => H.mul (s, u))
      exact linEq_trans hsw (mulComb_unit_right H (bindLin h H.antipode))
    have hb : LinEq (bindLin (tensorPair g h) F) (mulComb H (bindLin g H.antipode) h) := by
      refine linEq_trans (bindLin_tensorPair g h F) ?_
      dsimp only [mulComb, F]
      refine linEq_trans ?_ (linEq_symm (bindLin_assoc g H.antipode _))
      apply bindLin_congr_right
      intro a
      exact bindLin_swap h (H.antipode a) (fun b s => H.mul (s, b))
    rw [ha k, hb k]
  intro k
  have heq := linEq_trans (linEq_symm h2) h1 k
  rw [coeffAt_addComb, zeroComb, coeffAt_nil] at heq
  rw [coeffAt_negComb]
  omega

/-- For a group-like element `g`, `ad(g, k) = (g * k) * S(g)`. -/
private lemma groupLike_hopfAd {I : Type} [DecidableEq I] (H : HopfAlg I)
    {g : LinComb I} (hgl : IsGroupLike H g) (k : LinComb I) :
    LinEq (hopfAdComb H g k) (mulComb H (mulComb H g k) (bindLin g H.antipode)) := by
  refine linEq_trans (hopfAdComb_eq_comul H g k) ?_
  refine linEq_trans (bindLin_congr_left hgl.1 _) ?_
  refine linEq_trans (bindLin_tensorPair g g _) ?_
  have h1 : LinEq
      (bindLin g (fun a => bindLin g (fun b => mulComb H (mulComb H (basis a) k) (H.antipode b))))
      (bindLin g (fun a => mulComb H (mulComb H (basis a) k) (bindLin g H.antipode))) :=
    bindLin_congr_right g (fun a => linEq_symm (mulComb_bind_right H (mulComb H (basis a) k) g H.antipode))
  refine linEq_trans h1 ?_
  refine linEq_trans (linEq_symm (mulComb_bind_left H g (fun a => mulComb H (basis a) k) (bindLin g H.antipode))) ?_
  apply mulComb_congr_left
  exact bindLin_congr_right g (fun a => bindLin_basis a _)

/-- Skew-primitive specialization: `ad(h, x) = h * x - ((g * x) * S(g)) * h` and
    the braided `q`-Jacobi identity. -/
private lemma skewPrimitive_q_commutator_and_jacobi {I : Type} [DecidableEq I] (H : HopfAlg I)
    {g h : LinComb I} (hgl : IsGroupLike H g) (hsp : IsSkewPrimitive H g h) (k x : LinComb I) :
    LinEq (hopfAdComb H h x)
      (subComb (mulComb H h x)
        (mulComb H (mulComb H (mulComb H g x) (bindLin g H.antipode)) h)) ∧
    LinEq (hopfAdComb H h (hopfAdComb H k x))
      (addComb
        (hopfAdComb H (hopfAdComb H h k) x)
        (hopfAdComb H (mulComb H (mulComb H g k) (bindLin g H.antipode)) (hopfAdComb H h x))) := by
  constructor
  · refine linEq_trans (hopfAdComb_eq_comul H h x) ?_
    refine linEq_trans (bindLin_congr_left hsp.1 _) ?_
    have hadd : LinEq
        (bindLin (addComb (tensorPair h H.unit) (tensorPair g h))
          (fun c => mulComb H (mulComb H (basis c.1) x) (H.antipode c.2)))
        (addComb
          (bindLin (tensorPair h H.unit) (fun c => mulComb H (mulComb H (basis c.1) x) (H.antipode c.2)))
          (bindLin (tensorPair g h) (fun c => mulComb H (mulComb H (basis c.1) x) (H.antipode c.2)))) := by
      intro j
      rw [coeffAt_bindLin_addComb, coeffAt_addComb]
    refine linEq_trans hadd ?_
    have hA : LinEq
        (bindLin (tensorPair h H.unit) (fun c => mulComb H (mulComb H (basis c.1) x) (H.antipode c.2)))
        (mulComb H h x) := by
      refine linEq_trans (bindLin_tensorPair h H.unit _) ?_
      have h1 : LinEq
          (bindLin h (fun a => bindLin H.unit (fun u => mulComb H (mulComb H (basis a) x) (H.antipode u))))
          (mulComb H (mulComb H h x) (bindLin H.unit H.antipode)) := by
        have hs : LinEq
            (bindLin h (fun a => bindLin H.unit (fun u => mulComb H (mulComb H (basis a) x) (H.antipode u))))
            (bindLin h (fun a => mulComb H (mulComb H (basis a) x) (bindLin H.unit H.antipode))) :=
          bindLin_congr_right h (fun a => linEq_symm (mulComb_bind_right H (mulComb H (basis a) x) H.unit H.antipode))
        refine linEq_trans hs ?_
        refine linEq_trans (linEq_symm (mulComb_bind_left H h (fun a => mulComb H (basis a) x) (bindLin H.unit H.antipode))) ?_
        apply mulComb_congr_left
        exact bindLin_congr_right h (fun a => bindLin_basis a _)
      refine linEq_trans h1 ?_
      refine linEq_trans (mulComb_congr_right H _ (antipode_unit H)) ?_
      exact mulComb_unit_right H (mulComb H h x)
    have hB : LinEq
        (bindLin (tensorPair g h) (fun c => mulComb H (mulComb H (basis c.1) x) (H.antipode c.2)))
        (negComb (mulComb H (mulComb H (mulComb H g x) (bindLin g H.antipode)) h)) := by
      refine linEq_trans (bindLin_tensorPair g h _) ?_
      have h1 : LinEq
          (bindLin g (fun a => bindLin h (fun b => mulComb H (mulComb H (basis a) x) (H.antipode b))))
          (mulComb H (mulComb H g x) (bindLin h H.antipode)) := by
        have hs : LinEq
            (bindLin g (fun a => bindLin h (fun b => mulComb H (mulComb H (basis a) x) (H.antipode b))))
            (bindLin g (fun a => mulComb H (mulComb H (basis a) x) (bindLin h H.antipode))) :=
          bindLin_congr_right g (fun a => linEq_symm (mulComb_bind_right H (mulComb H (basis a) x) h H.antipode))
        refine linEq_trans hs ?_
        refine linEq_trans (linEq_symm (mulComb_bind_left H g (fun a => mulComb H (basis a) x) (bindLin h H.antipode))) ?_
        apply mulComb_congr_left
        exact bindLin_congr_right g (fun a => bindLin_basis a _)
      refine linEq_trans h1 ?_
      refine linEq_trans (mulComb_congr_right H _ (skewPrimitive_antipode H hsp)) ?_
      refine linEq_trans (mulComb_neg_right H _ _) ?_
      exact linEq_scale_congr (-1) (linEq_symm (mulComb_assoc H (mulComb H g x) (bindLin g H.antipode) h))
    exact linEq_add_congr hA hB
  · refine linEq_trans (hopfAdComb_quantum_jacobi H h k x) ?_
    refine linEq_trans (bindLin_congr_left hsp.1 _) ?_
    have hadd : LinEq
        (bindLin (addComb (tensorPair h H.unit) (tensorPair g h))
          (fun p => hopfAdComb H (hopfAdComb H (basis p.1) k) (hopfAdComb H (basis p.2) x)))
        (addComb
          (bindLin (tensorPair h H.unit)
            (fun p => hopfAdComb H (hopfAdComb H (basis p.1) k) (hopfAdComb H (basis p.2) x)))
          (bindLin (tensorPair g h)
            (fun p => hopfAdComb H (hopfAdComb H (basis p.1) k) (hopfAdComb H (basis p.2) x)))) := by
      intro j
      rw [coeffAt_bindLin_addComb, coeffAt_addComb]
    refine linEq_trans hadd ?_
    have hbilin : ∀ u v : LinComb I,
        LinEq
          (bindLin (tensorPair u v)
            (fun p => hopfAdComb H (hopfAdComb H (basis p.1) k) (hopfAdComb H (basis p.2) x)))
          (hopfAdComb H (hopfAdComb H u k) (hopfAdComb H v x)) := by
      intro u v
      refine linEq_trans (bindLin_tensorPair u v _) ?_
      have hR : LinEq
          (bindLin u (fun a => bindLin v (fun b =>
            hopfAdComb H (hopfAdComb H (basis a) k) (hopfAdComb H (basis b) x))))
          (bindLin u (fun a => hopfAdComb H (hopfAdComb H (basis a) k) (hopfAdComb H v x))) := by
        apply bindLin_congr_right
        intro a
        have hstep : LinEq
            (hopfAdComb H (hopfAdComb H (basis a) k) (hopfAdComb H v x))
            (bindLin v (fun b => hopfAdComb H (hopfAdComb H (basis a) k) (hopfAdComb H (basis b) x))) := by
          dsimp only [hopfAdComb]
          refine linEq_trans (bindLin_congr_right _ (fun c => bindLin_assoc v _ _)) ?_
          refine linEq_trans (bindLin_swap _ v _) ?_
          apply bindLin_congr_right
          intro b
          apply bindLin_congr_right
          intro c
          exact linEq_symm (bindLin_congr_left (bindLin_basis b _) _)
        exact linEq_symm hstep
      refine linEq_trans hR ?_
      dsimp only [hopfAdComb]
      refine linEq_trans ?_ (linEq_symm (bindLin_assoc u _ _))
      apply bindLin_congr_right
      intro a
      exact bindLin_congr_left (bindLin_basis a _) _
    apply linEq_add_congr
    · refine linEq_trans (hbilin h H.unit) ?_
      exact hopfAdComb_congr_right H (hopfAdComb H h k) (hopfAdComb_unit H x)
    · refine linEq_trans (hbilin g h) ?_
      exact hopfAdComb_congr_left H (groupLike_hopfAd H hgl k) (hopfAdComb H h x)

/-! ### Final Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_152982.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I _ A
    exact ⟨antisymDefect_eq A, jacobiDefect_eq A⟩
  · intro I _ A hinv
    exact involutive_defects_zero A hinv
  · intro q hq0 hq2
    exact non_involutive_obstruction q hq0 hq2
  · intro I _ H
    refine ⟨hopfAdComb_action H, hopfAdComb_quantum_jacobi H, ?_⟩
    intro g h hgl hsp k x
    exact skewPrimitive_q_commutator_and_jacobi H hgl hsp k x
