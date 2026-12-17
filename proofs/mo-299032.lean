import OMAStatements.S_mo_299032

namespace OMA

open OMA.S_mo_299032

/-! ### Section 1: Constructive `FreeMod` Algebra Lemmas -/

private theorem listCoeff_nil {α k : Type} [DecidableEq α] [AddCommMonoid k] (a : α) :
    listCoeff ([] : List (k × α)) a = 0 := rfl

private theorem listCoeff_cons {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x : k × α) (l : List (k × α)) (a : α) :
    listCoeff (x :: l) a = (if x.2 = a then x.1 else 0) + listCoeff l a := rfl

private theorem listCoeff_append {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (l₁ l₂ : List (k × α)) (a : α) :
    listCoeff (l₁ ++ l₂) a = listCoeff l₁ a + listCoeff l₂ a := by
  simp only [listCoeff, List.map_append, List.sum_append]

private theorem listCoeff_map_neg {α k : Type} [DecidableEq α] [AddCommGroup k]
    (l : List (k × α)) (a : α) :
    listCoeff (l.map fun p => (-p.1, p.2)) a = -listCoeff l a := by
  induction l with
  | nil => simp [listCoeff]
  | cons p t ih =>
    simp only [List.map_cons, listCoeff_cons]
    by_cases hp : p.2 = a
    · simp only [hp, ↓reduceIte, neg_add]; rw [ih]
    · simp only [hp, ↓reduceIte, zero_add]; exact ih

private theorem listCoeff_map_smul {α k : Type} [DecidableEq α] [CommRing k]
    (r : k) (l : List (k × α)) (a : α) :
    listCoeff (l.map fun p => (r * p.1, p.2)) a = r * listCoeff l a := by
  induction l with
  | nil => simp [listCoeff]
  | cons p t ih =>
    simp only [List.map_cons, listCoeff_cons]
    by_cases hp : p.2 = a
    · simp only [hp, ↓reduceIte, mul_add]; rw [ih]
    · simp only [hp, ↓reduceIte, zero_add]; exact ih

private theorem listCoeff_eq_zero_of_forall {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (l : List (k × α)) (a : α) (h : ∀ x ∈ l, x.2 ≠ a) :
    listCoeff l a = 0 := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [listCoeff_cons, h p List.mem_cons_self, ↓reduceIte, zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem p hx)

private theorem fm_ind_list {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (P : FreeMod α k → Prop) (h : ∀ l : List (k × α), P (FreeMod.ofList l))
    (x : FreeMod α k) : P x :=
  Quot.inductionOn x h

private theorem fm_ext {α k : Type} [DecidableEq α] [AddCommMonoid k]
    {x y : FreeMod α k} (h : ∀ a, FreeMod.coeff x a = FreeMod.coeff y a) : x = y := by
  refine Quot.inductionOn x (fun l₁ => Quot.inductionOn y (fun l₂ h => Quot.sound h)) h

private theorem fm_coeff_ofList {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (l : List (k × α)) (a : α) :
    FreeMod.coeff (FreeMod.ofList l) a = listCoeff l a := rfl

private theorem fm_coeff_zero {α k : Type} [DecidableEq α] [AddCommMonoid k] (a : α) :
    FreeMod.coeff (FreeMod.zero : FreeMod α k) a = 0 := rfl

private theorem fm_coeff_single {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (c : k) (a b : α) :
    FreeMod.coeff (FreeMod.single c a) b = if a = b then c else 0 := by
  simp [FreeMod.single, FreeMod.ofList, FreeMod.coeff, listCoeff]

private theorem fm_coeff_add {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x y : FreeMod α k) (a : α) :
    FreeMod.coeff (FreeMod.add x y) a = FreeMod.coeff x a + FreeMod.coeff y a := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => ?_
  exact listCoeff_append l₁ l₂ a

private theorem fm_coeff_neg {α k : Type} [DecidableEq α] [AddCommGroup k]
    (x : FreeMod α k) (a : α) :
    FreeMod.coeff (FreeMod.neg x) a = -FreeMod.coeff x a := by
  refine Quot.inductionOn x fun l => ?_
  exact listCoeff_map_neg l a

private theorem fm_coeff_sub {α k : Type} [DecidableEq α] [AddCommGroup k]
    (x y : FreeMod α k) (a : α) :
    FreeMod.coeff (FreeMod.sub x y) a = FreeMod.coeff x a - FreeMod.coeff y a := by
  rw [FreeMod.sub, fm_coeff_add, fm_coeff_neg, sub_eq_add_neg]

private theorem fm_coeff_smul {α k : Type} [DecidableEq α] [CommRing k]
    (r : k) (x : FreeMod α k) (a : α) :
    FreeMod.coeff (FreeMod.smul r x) a = r * FreeMod.coeff x a := by
  refine Quot.inductionOn x fun l => ?_
  exact listCoeff_map_smul r l a

private theorem fm_add_comm {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x y : FreeMod α k) : FreeMod.add x y = FreeMod.add y x :=
  fm_ext fun a => by rw [fm_coeff_add, fm_coeff_add, add_comm]

private theorem fm_add_assoc {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x y z : FreeMod α k) :
    FreeMod.add (FreeMod.add x y) z = FreeMod.add x (FreeMod.add y z) :=
  fm_ext fun a => by simp only [fm_coeff_add, add_assoc]

private theorem fm_zero_add {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x : FreeMod α k) : FreeMod.add FreeMod.zero x = x :=
  fm_ext fun a => by simp [fm_coeff_add, fm_coeff_zero]

private theorem fm_add_zero {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x : FreeMod α k) : FreeMod.add x FreeMod.zero = x :=
  fm_ext fun a => by simp [fm_coeff_add, fm_coeff_zero]

private theorem fm_sub_zero {α k : Type} [DecidableEq α] [AddCommGroup k]
    (x : FreeMod α k) : FreeMod.sub x FreeMod.zero = x :=
  fm_ext fun a => by simp [fm_coeff_sub, fm_coeff_zero]

private theorem fm_add_sub_cancel {α k : Type} [DecidableEq α] [AddCommGroup k]
    (x y : FreeMod α k) : FreeMod.add (FreeMod.sub x y) y = x :=
  fm_ext fun a => by simp [fm_coeff_add, fm_coeff_sub]

private theorem fm_add_neg_self {α k : Type} [DecidableEq α] [AddCommGroup k]
    (x : FreeMod α k) : FreeMod.add x (FreeMod.neg x) = FreeMod.zero :=
  fm_ext fun a => by simp [fm_coeff_add, fm_coeff_neg, fm_coeff_zero]

private theorem fm_smul_add {α k : Type} [DecidableEq α] [CommRing k]
    (r : k) (x y : FreeMod α k) :
    FreeMod.smul r (FreeMod.add x y) = FreeMod.add (FreeMod.smul r x) (FreeMod.smul r y) :=
  fm_ext fun a => by simp [fm_coeff_smul, fm_coeff_add, mul_add]

private theorem fm_add_smul {α k : Type} [DecidableEq α] [CommRing k]
    (r s : k) (x : FreeMod α k) :
    FreeMod.smul (r + s) x = FreeMod.add (FreeMod.smul r x) (FreeMod.smul s x) :=
  fm_ext fun a => by simp [fm_coeff_smul, fm_coeff_add, add_mul]

private theorem fm_smul_smul {α k : Type} [DecidableEq α] [CommRing k]
    (r s : k) (x : FreeMod α k) :
    FreeMod.smul r (FreeMod.smul s x) = FreeMod.smul (r * s) x :=
  fm_ext fun a => by simp [fm_coeff_smul, mul_assoc]

private theorem fm_one_smul {α k : Type} [DecidableEq α] [CommRing k]
    (x : FreeMod α k) : FreeMod.smul (1 : k) x = x :=
  fm_ext fun a => by simp [fm_coeff_smul]

private theorem fm_zero_smul {α k : Type} [DecidableEq α] [CommRing k]
    (x : FreeMod α k) : FreeMod.smul (0 : k) x = FreeMod.zero :=
  fm_ext fun a => by simp [fm_coeff_smul, fm_coeff_zero]

private theorem fm_smul_zero {α k : Type} [DecidableEq α] [CommRing k]
    (r : k) : FreeMod.smul r (FreeMod.zero : FreeMod α k) = FreeMod.zero :=
  fm_ext fun a => by simp [fm_coeff_smul, fm_coeff_zero]

private theorem fm_neg_one_smul {α k : Type} [DecidableEq α] [CommRing k]
    (x : FreeMod α k) : FreeMod.smul (-1 : k) x = FreeMod.neg x :=
  fm_ext fun a => by simp [fm_coeff_smul, fm_coeff_neg]

private theorem fm_smul_single {α k : Type} [DecidableEq α] [CommRing k]
    (r c : k) (a : α) :
    FreeMod.smul r (FreeMod.single c a) = FreeMod.single (r * c) a :=
  fm_ext fun b => by
    simp only [fm_coeff_smul, fm_coeff_single]
    split_ifs <;> simp

private theorem fm_ofList_cons {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x : k × α) (l : List (k × α)) :
    FreeMod.ofList (x :: l) = FreeMod.add (FreeMod.single x.1 x.2) (FreeMod.ofList l) :=
  fm_ext fun a => by simp [fm_coeff_ofList, fm_coeff_add, fm_coeff_single, listCoeff_cons]

private theorem fm_ofList_append {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (l₁ l₂ : List (k × α)) :
    FreeMod.ofList (l₁ ++ l₂) = FreeMod.add (FreeMod.ofList l₁) (FreeMod.ofList l₂) :=
  fm_ext fun a => by simp [fm_coeff_ofList, fm_coeff_add, listCoeff_append]

private theorem fm_ofList_map_smul {α k : Type} [DecidableEq α] [CommRing k]
    (r : k) (l : List (k × α)) :
    FreeMod.ofList (l.map fun p => (r * p.1, p.2)) = FreeMod.smul r (FreeMod.ofList l) := rfl

private theorem fm_lift_add {α β k : Type} [DecidableEq α] [DecidableEq β] [CommRing k]
    (f : α → List (k × β)) (x y : FreeMod α k) :
    FreeMod.lift f (FreeMod.add x y) = FreeMod.add (FreeMod.lift f x) (FreeMod.lift f y) := by
  refine fm_ind_list (fun x => FreeMod.lift f (FreeMod.add x y) = FreeMod.add (FreeMod.lift f x) (FreeMod.lift f y))
    (fun l₁ => fm_ind_list (fun y => FreeMod.lift f (FreeMod.add (FreeMod.ofList l₁) y) =
      FreeMod.add (FreeMod.lift f (FreeMod.ofList l₁)) (FreeMod.lift f y))
      (fun l₂ => fm_ext fun b => ?_) y) x
  rw [fm_coeff_add]
  change listCoeff (listFlatMap f (l₁ ++ l₂)) b =
    listCoeff (listFlatMap f l₁) b + listCoeff (listFlatMap f l₂) b
  simp only [listFlatMap, List.flatMap_append, listCoeff_append]

private theorem fm_lift_smul {α β k : Type} [DecidableEq α] [DecidableEq β] [CommRing k]
    (f : α → List (k × β)) (r : k) (x : FreeMod α k) :
    FreeMod.lift f (FreeMod.smul r x) = FreeMod.smul r (FreeMod.lift f x) := by
  refine Quot.inductionOn x fun l => fm_ext fun b => ?_
  change listCoeff (listFlatMap f (l.map fun p => (r * p.1, p.2))) b =
    listCoeff ((listFlatMap f l).map fun p => (r * p.1, p.2)) b
  rw [listCoeff_map_smul]
  induction l with
  | nil => simp [listFlatMap, listCoeff]
  | cons p t ih =>
    simp only [List.map_cons, listFlatMap, List.flatMap_cons, listCoeff_append] at ih ⊢
    rw [ih, mul_add]
    congr 1
    clear ih t
    induction (f p.2) with
    | nil => simp [listCoeff]
    | cons q qs ihq =>
      simp only [List.map_cons, listCoeff_cons] at ihq ⊢
      by_cases hqb : q.2 = b
      · simp only [hqb, ↓reduceIte]; rw [mul_assoc, mul_add, ihq]
      · simp only [hqb, ↓reduceIte, zero_add]; exact ihq

private theorem fm_lift_single {α β k : Type} [DecidableEq α] [DecidableEq β] [CommRing k]
    (f : α → List (k × β)) (c : k) (a : α) :
    FreeMod.lift f (FreeMod.single c a) = FreeMod.smul c (FreeMod.ofList (f a)) := by
  refine fm_ext fun b => ?_
  change listCoeff (listFlatMap f [(c, a)]) b = listCoeff ((f a).map fun p => (c * p.1, p.2)) b
  simp [listFlatMap]

private theorem fm_lift_single_one {α β k : Type} [DecidableEq α] [DecidableEq β] [CommRing k]
    (f : α → List (k × β)) (a : α) :
    FreeMod.lift f (FreeMod.single (1 : k) a) = FreeMod.ofList (f a) := by
  rw [fm_lift_single, fm_one_smul]

private theorem fm_listSum_append {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (l₁ l₂ : List (FreeMod α k)) :
    FreeMod.listSum (l₁ ++ l₂) = FreeMod.add (FreeMod.listSum l₁) (FreeMod.listSum l₂) := by
  induction l₁ with
  | nil => exact (fm_zero_add _).symm
  | cons x xs ih =>
    simp only [List.cons_append, FreeMod.listSum, ih, fm_add_assoc]

private theorem fm_induction {α k : Type} [DecidableEq α] [CommRing k]
    (P : FreeMod α k → Prop)
    (h0 : P FreeMod.zero)
    (hsingle : ∀ a : α, P (FreeMod.single (1 : k) a))
    (hsmul : ∀ (r : k) (x : FreeMod α k), P x → P (FreeMod.smul r x))
    (hadd : ∀ x y : FreeMod α k, P x → P y → P (FreeMod.add x y))
    (x : FreeMod α k) : P x := by
  refine fm_ind_list P (fun l => ?_) x
  induction l with
  | nil => exact h0
  | cons p t ih =>
    rw [fm_ofList_cons]
    have hs : FreeMod.single p.1 p.2 = FreeMod.smul p.1 (FreeMod.single (1 : k) p.2) := by
      rw [fm_smul_single, mul_one]
    rw [hs]
    exact hadd _ _ (hsmul p.1 _ (hsingle p.2)) ih

private theorem fm_filter_homog {Q : Quiver} {k : Type} [CommRing k] (n : ℕ)
    (x : GinzburgAlg Q k) (hx : IsHomog n x) :
    ∃ l : List (k × ExtPath Q), (∀ t ∈ l, t.2.deg = n) ∧ x = FreeMod.ofList l := by
  refine fm_ind_list (fun x => IsHomog n x → ∃ l : List (k × ExtPath Q), (∀ t ∈ l, t.2.deg = n) ∧ x = FreeMod.ofList l)
    (fun l hx => ?_) x hx
  refine ⟨l.filter fun t => t.2.deg == n, ?_, fm_ext fun p => ?_⟩
  · intro t ht
    simpa [List.mem_filter] using (List.mem_filter.mp ht).2
  · rw [fm_coeff_ofList, fm_coeff_ofList]
    by_cases hp : p.deg = n
    · have hfilt : ∀ m : List (k × ExtPath Q),
          listCoeff (m.filter fun t => t.2.deg == n) p = listCoeff m p := by
        intro m
        induction m with
        | nil => rfl
        | cons t ts ih =>
          simp only [List.filter_cons, listCoeff_cons]
          by_cases htd : t.2.deg = n
          · simp only [htd, beq_self_eq_true, ↓reduceIte, listCoeff_cons, ih]
          · have htp : t.2 ≠ p := fun heq => htd (heq ▸ hp)
            simp only [beq_eq_false_iff_ne.mpr htd, Bool.false_eq_true, ↓reduceIte, htp, zero_add]
            exact ih
      exact (hfilt l).symm
    · have h0 : listCoeff l p = 0 := hx p hp
      rw [h0]
      symm
      apply listCoeff_eq_zero_of_forall
      intro t ht heq
      have htd : t.2.deg = n := by simpa using (List.mem_filter.mp ht).2
      exact hp (heq ▸ htd)

/-! ### Section 2: Path Lemmas and Part 1 (Ginzburg DG-Algebra Structure) -/

private theorem extArrowsTgt_append (Q : Quiver) (u : Fin Q.nV)
    (l₁ l₂ : List (ExtArrow Q)) :
    extArrowsTgt Q u (l₁ ++ l₂) = extArrowsTgt Q (extArrowsTgt Q u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons e es ih => exact ih e.tgt

private theorem validExtArrows_append (Q : Quiver) (u : Fin Q.nV)
    (l₁ l₂ : List (ExtArrow Q)) :
    validExtArrows Q u (l₁ ++ l₂) =
      (validExtArrows Q u l₁ && validExtArrows Q (extArrowsTgt Q u l₁) l₂) := by
  induction l₁ generalizing u with
  | nil => simp [validExtArrows, extArrowsTgt]
  | cons e es ih =>
    simp only [List.cons_append, validExtArrows, extArrowsTgt, ih, Bool.and_assoc]

private theorem deg0ArrowsTgt_append (Q : Quiver) (u : Fin Q.nV)
    (l₁ l₂ : List (Fin Q.nA)) :
    deg0ArrowsTgt Q u (l₁ ++ l₂) = deg0ArrowsTgt Q (deg0ArrowsTgt Q u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons a as ih => exact ih (Q.tgt a)

private theorem validDeg0Arrows_append (Q : Quiver) (u : Fin Q.nV)
    (l₁ l₂ : List (Fin Q.nA)) :
    validDeg0Arrows Q u (l₁ ++ l₂) =
      (validDeg0Arrows Q u l₁ && validDeg0Arrows Q (deg0ArrowsTgt Q u l₁) l₂) := by
  induction l₁ generalizing u with
  | nil => simp [validDeg0Arrows, deg0ArrowsTgt]
  | cons a as ih =>
    simp only [List.cons_append, validDeg0Arrows, deg0ArrowsTgt, ih, Bool.and_assoc]

private theorem extPath_ext {Q : Quiver} {p q : ExtPath Q}
    (hs : p.src = q.src) (ha : p.arrows = q.arrows) : p = q := by
  cases p; cases q; cases hs; cases ha; rfl

private theorem deg0Path_ext {Q : Quiver} {p q : Deg0Path Q}
    (hs : p.src = q.src) (ha : p.arrows = q.arrows) : p = q := by
  cases p; cases q; cases hs; cases ha; rfl

private theorem extPath_mul_some_iff {Q : Quiver} (p q r : ExtPath Q) :
    ExtPath.mul p q = some r ↔ p.tgt = q.src ∧ r.src = p.src ∧ r.arrows = p.arrows ++ q.arrows := by
  unfold ExtPath.mul
  split_ifs with h
  · constructor
    · intro hEq
      have hr := Option.some.inj hEq
      subst hr
      exact ⟨h, rfl, rfl⟩
    · rintro ⟨_, hs, ha⟩
      exact congrArg some (extPath_ext hs.symm ha.symm)
  · constructor
    · intro hEq; cases hEq
    · rintro ⟨heq, _⟩; exact absurd heq h

private theorem deg0Path_mul_some_iff {Q : Quiver} (p q r : Deg0Path Q) :
    Deg0Path.mul p q = some r ↔ p.tgt = q.src ∧ r.src = p.src ∧ r.arrows = p.arrows ++ q.arrows := by
  unfold Deg0Path.mul
  split_ifs with h
  · constructor
    · intro hEq
      have hr := Option.some.inj hEq
      subst hr
      exact ⟨h, rfl, rfl⟩
    · rintro ⟨_, hs, ha⟩
      exact congrArg some (deg0Path_ext hs.symm ha.symm)
  · constructor
    · intro hEq; cases hEq
    · rintro ⟨heq, _⟩; exact absurd heq h

private theorem extPath_mul_nil_left {Q : Quiver} (v : Fin Q.nV) (p : ExtPath Q) :
    ExtPath.mul (ExtPath.nil v) p = if v = p.src then some p else none := by
  unfold ExtPath.mul ExtPath.nil ExtPath.tgt extArrowsTgt
  split_ifs with h
  · congr 1; exact extPath_ext h rfl
  · rfl

private theorem extPath_mul_nil_right {Q : Quiver} (p : ExtPath Q) (v : Fin Q.nV) :
    ExtPath.mul p (ExtPath.nil v) = if p.tgt = v then some p else none := by
  unfold ExtPath.mul ExtPath.nil
  split_ifs with h
  · congr 1; exact extPath_ext rfl (List.append_nil _)
  · rfl

private theorem extPath_tgt_mul {Q : Quiver} {p q r : ExtPath Q}
    (h : ExtPath.mul p q = some r) : r.tgt = q.tgt := by
  rcases (extPath_mul_some_iff p q r).mp h with ⟨ht, hs, ha⟩
  simp only [ExtPath.tgt, hs, ha, extArrowsTgt_append]
  change extArrowsTgt Q p.tgt q.arrows = extArrowsTgt Q q.src q.arrows
  rw [ht]

private theorem extPath_deg_mul {Q : Quiver} {p q r : ExtPath Q}
    (h : ExtPath.mul p q = some r) : r.deg = p.deg + q.deg := by
  rcases (extPath_mul_some_iff p q r).mp h with ⟨_, _, ha⟩
  simp only [ExtPath.deg, ha, List.map_append, List.sum_append]

private theorem deg0Path_toExt_tgt {Q : Quiver} (p : Deg0Path Q) :
    p.toExt.tgt = p.tgt := by
  have aux : ∀ (u : Fin Q.nV) (l : List (Fin Q.nA)),
      extArrowsTgt Q u (l.map ExtArrow.orig) = deg0ArrowsTgt Q u l := by
    intro u l
    induction l generalizing u with
    | nil => rfl
    | cons a as ih => exact ih (Q.tgt a)
  exact aux p.src p.arrows

private theorem deg0Path_toExt_deg {Q : Quiver} (p : Deg0Path Q) :
    p.toExt.deg = 0 := by
  simp only [ExtPath.deg, Deg0Path.toExt, List.map_map]
  induction p.arrows with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, Function.comp_apply, ExtArrow.deg, List.sum_cons, zero_add]
    exact ih

private theorem deg0Path_toExt_inj {Q : Quiver} {p q : Deg0Path Q}
    (h : p.toExt = q.toExt) : p = q := by
  have hs : p.src = q.src := congrArg ExtPath.src h
  have ha : p.arrows.map ExtArrow.orig = q.arrows.map ExtArrow.orig :=
    congrArg ExtPath.arrows h
  have hmap : p.arrows = q.arrows := List.map_injective_iff.mpr (fun _ _ h => by cases h; rfl) ha
  exact deg0Path_ext hs hmap

private theorem gMul_zero_left {Q : Quiver} {k : Type} [CommRing k] (y : GinzburgAlg Q k) :
    gMul FreeMod.zero y = FreeMod.zero := by
  refine Quot.inductionOn y fun _ => rfl

private theorem gMul_zero_right {Q : Quiver} {k : Type} [CommRing k] (x : GinzburgAlg Q k) :
    gMul x FreeMod.zero = FreeMod.zero := by
  refine Quot.inductionOn x fun l₁ => fm_ext fun r => ?_
  change listCoeff (gMulList l₁ []) r = 0
  induction l₁ with
  | nil => rfl
  | cons _ _ ih =>
    simp only [gMulList, listFlatMap, List.flatMap_cons, List.filterMap_nil, List.map_nil,
      List.nil_append]
    exact ih

private theorem gMul_add_left {Q : Quiver} {k : Type} [CommRing k]
    (x₁ x₂ y : GinzburgAlg Q k) :
    gMul (FreeMod.add x₁ x₂) y = FreeMod.add (gMul x₁ y) (gMul x₂ y) := by
  refine Quot.inductionOn y fun _ => fm_lift_add _ x₁ x₂

private theorem gMul_smul_left {Q : Quiver} {k : Type} [CommRing k]
    (r : k) (x y : GinzburgAlg Q k) :
    gMul (FreeMod.smul r x) y = FreeMod.smul r (gMul x y) := by
  refine Quot.inductionOn y fun _ => fm_lift_smul _ r x

private theorem gMul_single_single {Q : Quiver} {k : Type} [CommRing k]
    (c₁ c₂ : k) (p q : ExtPath Q) :
    gMul (FreeMod.single c₁ p) (FreeMod.single c₂ q) =
      match ExtPath.mul p q with
      | some r => FreeMod.single (c₁ * c₂) r
      | none => FreeMod.zero := by
  cases h : ExtPath.mul p q with
  | none =>
    refine fm_ext fun r => ?_
    change listCoeff (gMulList [(c₁, p)] [(c₂, q)]) r = 0
    simp [gMulList, listFlatMap, h, listCoeff]
  | some s =>
    refine fm_ext fun r => ?_
    dsimp only
    rw [fm_coeff_single]
    change listCoeff (gMulList [(c₁, p)] [(c₂, q)]) r = if s = r then c₁ * c₂ else 0
    simp [gMulList, listFlatMap, h, listCoeff]

private theorem gMul_add_right {Q : Quiver} {k : Type} [CommRing k]
    (x y₁ y₂ : GinzburgAlg Q k) :
    gMul x (FreeMod.add y₁ y₂) = FreeMod.add (gMul x y₁) (gMul x y₂) := by
  refine fm_ind_list (fun x => gMul x (FreeMod.add y₁ y₂) = FreeMod.add (gMul x y₁) (gMul x y₂))
    (fun l₁ => fm_ind_list (fun y₁ => gMul (FreeMod.ofList l₁) (FreeMod.add y₁ y₂) =
      FreeMod.add (gMul (FreeMod.ofList l₁) y₁) (gMul (FreeMod.ofList l₁) y₂))
      (fun l₂ => fm_ind_list (fun y₂ => gMul (FreeMod.ofList l₁) (FreeMod.add (FreeMod.ofList l₂) y₂) =
        FreeMod.add (gMul (FreeMod.ofList l₁) (FreeMod.ofList l₂)) (gMul (FreeMod.ofList l₁) y₂))
        (fun l₃ => fm_ext fun r => ?_) y₂) y₁) x
  rw [fm_coeff_add]
  change listCoeff (gMulList l₁ (l₂ ++ l₃)) r =
    listCoeff (gMulList l₁ l₂) r + listCoeff (gMulList l₁ l₃) r
  induction l₁ with
  | nil => simp [gMulList, listFlatMap, listCoeff]
  | cons _ _ ih =>
    simp only [gMulList, listFlatMap, List.flatMap_cons, List.filterMap_append,
      List.map_append, listCoeff_append] at ih ⊢
    rw [ih]; ac_rfl

private theorem gMul_smul_right {Q : Quiver} {k : Type} [CommRing k]
    (r : k) (x y : GinzburgAlg Q k) :
    gMul x (FreeMod.smul r y) = FreeMod.smul r (gMul x y) := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => fm_ext fun b => ?_
  change listCoeff (gMulList l₁ (l₂.map fun q => (r * q.1, q.2))) b =
    listCoeff ((gMulList l₁ l₂).map fun q => (r * q.1, q.2)) b
  rw [listCoeff_map_smul]
  induction l₁ with
  | nil => simp [gMulList, listFlatMap, listCoeff]
  | cons p ps ih =>
    simp only [gMulList, listFlatMap, List.flatMap_cons, listCoeff_append] at ih ⊢
    rw [ih, mul_add]
    congr 1
    clear ih ps
    induction l₂ with
    | nil => simp [listCoeff]
    | cons q qs ihq =>
      simp only [List.map_cons, List.filterMap_cons] at ihq ⊢
      cases ExtPath.mul p.2 q.2 with
      | none => exact ihq
      | some s =>
        simp only [Option.map_some, List.map_cons, listCoeff_cons] at ihq ⊢
        by_cases hsb : s = b
        · simp only [hsb, ↓reduceIte, mul_add]; rw [ihq, mul_left_comm]
        · simp only [hsb, ↓reduceIte, zero_add]; exact ihq

private theorem gMul_assoc {Q : Quiver} {k : Type} [CommRing k]
    (x y z : GinzburgAlg Q k) :
    gMul (gMul x y) z = gMul x (gMul y z) := by
  refine fm_induction (fun x => gMul (gMul x y) z = gMul x (gMul y z)) ?_ ?_ ?_ ?_ x
  · simp [gMul_zero_left]
  · intro p
    refine fm_induction (fun y => gMul (gMul (FreeMod.single (1 : k) p) y) z = gMul (FreeMod.single (1 : k) p) (gMul y z)) ?_ ?_ ?_ ?_ y
    · simp [gMul_zero_left, gMul_zero_right]
    · intro q
      refine fm_induction (fun z => gMul (gMul (FreeMod.single (1 : k) p) (FreeMod.single (1 : k) q)) z = gMul (FreeMod.single (1 : k) p) (gMul (FreeMod.single (1 : k) q) z)) ?_ ?_ ?_ ?_ z
      · simp [gMul_zero_right]
      · intro r
        rw [gMul_single_single, gMul_single_single]
        cases hpq : ExtPath.mul p q with
        | none =>
          rw [gMul_zero_left]
          cases hqr : ExtPath.mul q r with
          | none => rw [gMul_zero_right]
          | some qr =>
            rw [gMul_single_single]
            have hnone : ExtPath.mul p qr = none := by
              cases h : ExtPath.mul p qr with
              | none => rfl
              | some pqr =>
                rcases (extPath_mul_some_iff p qr pqr).mp h with ⟨ht1, _⟩
                rcases (extPath_mul_some_iff q r qr).mp hqr with ⟨_, hs2, _⟩
                rw [hs2] at ht1
                have hsome : ∃ s, ExtPath.mul p q = some s := by
                  unfold ExtPath.mul; simp [ht1]
                rcases hsome with ⟨s, hs⟩; rw [hpq] at hs; cases hs
            rw [hnone]
        | some pq =>
          rw [gMul_single_single]
          cases hqr : ExtPath.mul q r with
          | none =>
            rw [gMul_zero_right]
            have hnone : ExtPath.mul pq r = none := by
              cases h : ExtPath.mul pq r with
              | none => rfl
              | some pqr =>
                rcases (extPath_mul_some_iff pq r pqr).mp h with ⟨ht1, _⟩
                rw [extPath_tgt_mul hpq] at ht1
                have hsome : ∃ s, ExtPath.mul q r = some s := by
                  unfold ExtPath.mul; simp [ht1]
                rcases hsome with ⟨s, hs⟩; rw [hqr] at hs; cases hs
            rw [hnone]
          | some qr =>
            rw [gMul_single_single]
            rcases (extPath_mul_some_iff p q pq).mp hpq with ⟨htpq, hspq, hapq⟩
            rcases (extPath_mul_some_iff q r qr).mp hqr with ⟨htqr, hsqr, haqr⟩
            have hpqt : pq.tgt = r.src := by rw [extPath_tgt_mul hpq]; exact htqr
            have hpt : p.tgt = qr.src := by rw [hsqr]; exact htpq
            have h1 : ExtPath.mul pq r =
                some ⟨p.src, (p.arrows ++ q.arrows) ++ r.arrows, by
                  rw [← hapq, ← hspq]
                  have hv := validExtArrows_append Q pq.src pq.arrows r.arrows
                  rw [hv, pq.valid]
                  have h' : extArrowsTgt Q pq.src pq.arrows = r.src := hpqt
                  simpa [h'] using r.valid⟩ := by
              rw [extPath_mul_some_iff]; exact ⟨hpqt, hspq.symm, by dsimp only; rw [hapq]⟩
            have h2 : ExtPath.mul p qr =
                some ⟨p.src, p.arrows ++ (q.arrows ++ r.arrows), by
                  have hv := validExtArrows_append Q p.src p.arrows (q.arrows ++ r.arrows)
                  rw [hv, p.valid]
                  have h' : extArrowsTgt Q p.src p.arrows = qr.src := hpt
                  rw [h', ← haqr]; simpa using qr.valid⟩ := by
              rw [extPath_mul_some_iff]; exact ⟨hpt, rfl, by dsimp only; rw [haqr]⟩
            rw [h1, h2]
            dsimp only
            congr 1
            · simp
            · exact extPath_ext rfl (List.append_assoc _ _ _)
      · intro c w ih; rw [gMul_smul_right, gMul_smul_right, gMul_smul_right, ih]
      · intro w₁ w₂ ih₁ ih₂; rw [gMul_add_right, gMul_add_right, gMul_add_right, ih₁, ih₂]
    · intro c w ih; rw [gMul_smul_right, gMul_smul_left, gMul_smul_left, gMul_smul_right, ih]
    · intro w₁ w₂ ih₁ ih₂
      rw [gMul_add_right, gMul_add_left, gMul_add_left, gMul_add_right, ih₁, ih₂]
  · intro c w ih; rw [gMul_smul_left, gMul_smul_left, gMul_smul_left, ih]
  · intro w₁ w₂ ih₁ ih₂; rw [gMul_add_left, gMul_add_left, gMul_add_left, ih₁, ih₂]

private theorem gMul_gOne_left {Q : Quiver} {k : Type} [CommRing k] (x : GinzburgAlg Q k) :
    gMul (gOne Q k) x = x := by
  refine fm_induction (fun x => gMul (gOne Q k) x = x) ?_ ?_ ?_ ?_ x
  · exact gMul_zero_right _
  · intro p
    refine fm_ext fun r => ?_
    rw [fm_coeff_single]
    change listCoeff (gMulList ((List.finRange Q.nV).map fun v => ((1 : k), ExtPath.nil v)) [((1 : k), p)]) r =
      if p = r then (1 : k) else 0
    have aux : ∀ (vs : List (Fin Q.nV)), vs.Nodup →
        listCoeff (gMulList (vs.map fun v => ((1 : k), ExtPath.nil v)) [((1 : k), p)]) r =
          if p.src ∈ vs ∧ p = r then (1 : k) else 0 := by
      intro vs hnd
      induction vs with
      | nil => simp [gMulList, listFlatMap, listCoeff]
      | cons v vt ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.map_cons, gMulList, listFlatMap, List.flatMap_cons, List.filterMap_cons,
          List.filterMap_nil, listCoeff_append] at ih ⊢
        rw [extPath_mul_nil_left, ih hnd.2]
        by_cases hv : v = p.src
        · subst hv
          simp only [↓reduceIte, Option.map_some, List.map_cons, List.map_nil, listCoeff_cons,
            listCoeff_nil, one_mul, add_zero, hnd.1, false_and, List.mem_cons_self, true_and]
        · simp only [hv, ↓reduceIte, Option.map_none, List.map_nil, listCoeff_nil, zero_add,
            List.mem_cons, eq_comm (a := p.src) (b := v), false_or]
    rw [aux (List.finRange Q.nV) (List.nodup_finRange Q.nV)]
    simp [List.mem_finRange]
  · intro c w ih; rw [gMul_smul_right, ih]
  · intro w₁ w₂ ih₁ ih₂; rw [gMul_add_right, ih₁, ih₂]

private theorem gMul_gOne_right {Q : Quiver} {k : Type} [CommRing k] (x : GinzburgAlg Q k) :
    gMul x (gOne Q k) = x := by
  refine fm_induction (fun x => gMul x (gOne Q k) = x) ?_ ?_ ?_ ?_ x
  · exact gMul_zero_left _
  · intro p
    refine fm_ext fun r => ?_
    rw [fm_coeff_single]
    change listCoeff (gMulList [((1 : k), p)] ((List.finRange Q.nV).map fun v => ((1 : k), ExtPath.nil v))) r =
      if p = r then (1 : k) else 0
    have aux : ∀ (vs : List (Fin Q.nV)), vs.Nodup →
        listCoeff (gMulList [((1 : k), p)] (vs.map fun v => ((1 : k), ExtPath.nil v))) r =
          if p.tgt ∈ vs ∧ p = r then (1 : k) else 0 := by
      intro vs hnd
      induction vs with
      | nil => simp [gMulList, listFlatMap, listCoeff]
      | cons v vt ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.map_cons, gMulList, listFlatMap, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.filterMap_cons] at ih ⊢
        rw [extPath_mul_nil_right]
        by_cases hv : p.tgt = v
        · subst hv
          simp only [↓reduceIte, Option.map_some, List.map_cons, listCoeff_cons, one_mul]
          simp only [one_mul] at ih
          rw [ih hnd.2]
          simp [hnd.1]
        · simp only [hv, ↓reduceIte, Option.map_none]
          rw [ih hnd.2]
          simp [hv]
    rw [aux (List.finRange Q.nV) (List.nodup_finRange Q.nV)]
    simp [List.mem_finRange]
  · intro c w ih; rw [gMul_smul_left, ih]
  · intro w₁ w₂ ih₁ ih₂; rw [gMul_add_left, ih₁, ih₂]

private theorem gMul_gIdem {Q : Quiver} {k : Type} [CommRing k] (u v : Fin Q.nV) :
    gMul (gIdem Q k u) (gIdem Q k v) = if u = v then gIdem Q k u else FreeMod.zero := by
  unfold gIdem
  rw [gMul_single_single, extPath_mul_nil_left]
  by_cases h : u = v
  · subst h; simp [ExtPath.nil]
  · simp [ExtPath.nil, h]

private theorem kSign_zero (k : Type) [CommRing k] : kSign k 0 = 1 := rfl

private theorem kSign_succ (k : Type) [CommRing k] (n : ℕ) :
    kSign k (n + 1) = -kSign k n := by
  unfold kSign
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem kSign_add (k : Type) [CommRing k] (m n : ℕ) :
    kSign k (m + n) = kSign k m * kSign k n := by
  induction n with
  | zero => simp [kSign_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, kSign_succ, kSign_succ, ih, mul_neg]

private theorem gDiff_add {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (x y : GinzburgAlg Q k) :
    gDiff W (FreeMod.add x y) = FreeMod.add (gDiff W x) (gDiff W y) :=
  fm_lift_add _ x y

private theorem gDiff_smul {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (r : k) (x : GinzburgAlg Q k) :
    gDiff W (FreeMod.smul r x) = FreeMod.smul r (gDiff W x) :=
  fm_lift_smul _ r x

private theorem gDiff_zero {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k) :
    gDiff W FreeMod.zero = FreeMod.zero := rfl

private theorem cyclicPath_split_valid {Q : Quiver} (c : CyclicPath Q)
    (r : Fin c.path.arrows.length) :
    let arr := c.path.arrows[r.val]'(r.isLt)
    validDeg0Arrows Q (Q.tgt arr) (c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val) = true ∧
    deg0ArrowsTgt Q (Q.tgt arr) (c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val) = Q.src arr := by
  intro arr
  have hlen : r.val < c.path.arrows.length := r.isLt
  have hsplit : c.path.arrows =
      c.path.arrows.take r.val ++ arr :: c.path.arrows.drop (r.val + 1) := by
    have h1 := List.take_append_drop r.val c.path.arrows
    have h2 := List.drop_eq_getElem_cons hlen
    rw [← h2]; exact h1.symm
  have hvalid := c.path.valid
  rw [hsplit, validDeg0Arrows_append] at hvalid
  simp only [Bool.and_eq_true, validDeg0Arrows, beq_iff_eq] at hvalid
  have hsrc_take : deg0ArrowsTgt Q c.path.src (c.path.arrows.take r.val) = Q.src arr :=
    hvalid.2.1.symm
  have htgt_drop : deg0ArrowsTgt Q (Q.tgt arr) (c.path.arrows.drop (r.val + 1)) = c.path.src := by
    have hcl := c.closed
    simp only [Deg0Path.tgt] at hcl
    rw [hsplit, deg0ArrowsTgt_append] at hcl
    simpa [deg0ArrowsTgt] using hcl
  constructor
  · rw [validDeg0Arrows_append, hvalid.2.2, htgt_drop, hvalid.1]; rfl
  · rw [deg0ArrowsTgt_append, htgt_drop, hsrc_take]

private theorem cyclicDerivTerm_tgt {Q : Quiver} (c : CyclicPath Q) (a : Fin Q.nA)
    (p : ExtPath Q) (hp : p ∈ cyclicDerivTermList Q c a) :
    p.src = Q.tgt a ∧ p.tgt = Q.src a ∧ p.deg = 0 := by
  unfold cyclicDerivTermList at hp
  rcases List.mem_filterMap.mp hp with ⟨r, _, hres⟩
  dsimp only at hres
  split_ifs at hres with harr hv
  · injection hres with hpEq
    subst hpEq
    refine ⟨rfl, ?_, deg0Path_toExt_deg _⟩
    rw [deg0Path_toExt_tgt]
    have hsp := (cyclicPath_split_valid c r).2
    simpa [Deg0Path.tgt, harr] using hsp

private theorem dArrowList_prop {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (e : ExtArrow Q) (t : k × ExtPath Q) (ht : t ∈ dArrowList W e) :
    t.2.src = e.src ∧ t.2.tgt = e.tgt ∧ t.2.deg + 1 = e.deg := by
  cases e with
  | orig a => simp [dArrowList] at ht
  | rev a =>
    simp only [dArrowList, cyclicDerivList, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨⟨coef, c⟩, _, p, hp, rfl⟩
    rcases cyclicDerivTerm_tgt c a p hp with ⟨hs, htg, hdg⟩
    exact ⟨hs, htg, by simp [ExtArrow.deg, hdg]⟩
  | loop v =>
    simp only [dArrowList, List.mem_append, List.mem_filterMap] at ht
    rcases ht with ⟨a, _, ha⟩ | ⟨a, _, ha⟩
    · split_ifs at ha with hsrc
      · injection ha with htEq; subst htEq
        exact ⟨rfl, by simp [ExtPath.tgt, extArrowsTgt, ExtArrow.tgt, hsrc], by
          simp [ExtPath.deg, ExtArrow.deg]⟩
    · split_ifs at ha with htgt
      · injection ha with htEq; subst htEq
        exact ⟨rfl, by simp [ExtPath.tgt, extArrowsTgt, ExtArrow.tgt, htgt], by
          simp [ExtPath.deg, ExtArrow.deg]⟩

private theorem mem_gMulList_prop {Q : Quiver} {k : Type} [CommRing k]
    {l₁ l₂ : List (k × ExtPath Q)} {t : k × ExtPath Q} (ht : t ∈ gMulList l₁ l₂) :
    ∃ x ∈ l₁, ∃ y ∈ l₂, ExtPath.mul x.2 y.2 = some t.2 := by
  simp only [gMulList, listFlatMap, List.mem_flatMap, List.mem_map, List.mem_filterMap] at ht
  rcases ht with ⟨x, hx, ⟨c, r⟩, ⟨y, hy, hmul⟩, htEq⟩
  cases h : ExtPath.mul x.2 y.2 with
  | none => simp [h] at hmul
  | some s =>
    simp only [h, Option.map_some, Option.some.injEq] at hmul
    cases hmul
    cases htEq
    exact ⟨x, hx, y, hy, h⟩

private theorem dArrowsList_prop {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (u : Fin Q.nV) (es : List (ExtArrow Q)) (hv : validExtArrows Q u es = true)
    (t : k × ExtPath Q) (ht : t ∈ dArrowsList W u es hv) :
    t.2.src = u ∧ t.2.tgt = extArrowsTgt Q u es ∧ t.2.deg + 1 = (es.map ExtArrow.deg).sum := by
  induction es generalizing u t with
  | nil => simp [dArrowsList] at ht
  | cons e rest ih =>
    simp only [dArrowsList, List.mem_append, List.mem_map] at ht
    have hsplit : e.src = u ∧ validExtArrows Q e.tgt rest = true := by
      simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv
    rcases ht with hhead | ⟨q, hq, rfl⟩
    · rcases mem_gMulList_prop hhead with ⟨x, hx, y, hy, hmul⟩
      simp only [List.mem_singleton] at hy; subst hy
      rcases dArrowList_prop W e x hx with ⟨hxs, hxt, hxd⟩
      rcases (extPath_mul_some_iff x.2 _ t.2).mp hmul with ⟨_, hts, _⟩
      refine ⟨hts.trans (hxs.trans hsplit.1), extPath_tgt_mul hmul, ?_⟩
      have hdeg := extPath_deg_mul hmul
      simp only [ExtPath.deg, List.map_cons, List.sum_cons] at hdeg hxd ⊢
      omega
    · rcases mem_gMulList_prop hq with ⟨x, hx, y, hy, hmul⟩
      simp only [List.mem_singleton] at hx; subst hx
      rcases ih e.tgt hsplit.2 y hy with ⟨hys, hyt, hyd⟩
      rcases (extPath_mul_some_iff _ y.2 q.2).mp hmul with ⟨_, hqs, _⟩
      refine ⟨hqs.trans hsplit.1, (extPath_tgt_mul hmul).trans hyt, ?_⟩
      have hdeg := extPath_deg_mul hmul
      simp only [ExtPath.deg, ExtPath.ofArrow, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at hdeg hyd ⊢
      omega

private theorem gDiff_single_ofArrow {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (e : ExtArrow Q) :
    gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow e)) = FreeMod.ofList (dArrowList W e) := by
  simp only [gDiff, fm_lift_single_one, ExtPath.ofArrow, dArrowsList]
  rw [fm_ofList_append]
  have htail : FreeMod.ofList ((gMulList [(1, ⟨e.src, [e], by simp [validExtArrows]⟩)] []).map
      fun p => (kSign k e.deg * p.1, p.2)) = FreeMod.zero := by
    simp [gMulList, listFlatMap, FreeMod.zero]
  rw [htail, fm_add_zero]
  change gMul (FreeMod.ofList (dArrowList W e)) (FreeMod.single (1 : k) (ExtPath.nil e.tgt)) =
    FreeMod.ofList (dArrowList W e)
  refine fm_ext fun r => ?_
  change listCoeff (gMulList (dArrowList W e) [(1, ExtPath.nil e.tgt)]) r =
    listCoeff (dArrowList W e) r
  have aux : ∀ l : List (k × ExtPath Q), (∀ t ∈ l, t.2.tgt = e.tgt) →
      listCoeff (gMulList l [(1, ExtPath.nil e.tgt)]) r = listCoeff l r := by
    intro l hl
    induction l with
    | nil => simp [gMulList, listFlatMap, listCoeff]
    | cons x xs ih =>
      have hxt : x.2.tgt = e.tgt := hl x List.mem_cons_self
      simp only [gMulList, listFlatMap, List.flatMap_cons, List.filterMap_cons,
        List.filterMap_nil, listCoeff_append] at ih ⊢
      rw [extPath_mul_nil_right, if_pos hxt]
      simp only [Option.map_some, List.map_cons, List.map_nil, listCoeff_cons, listCoeff_nil,
        mul_one, add_zero]
      rw [ih fun t ht => hl t (List.mem_cons_of_mem x ht)]
  exact aux (dArrowList W e) fun t ht => (dArrowList_prop W e t ht).2.1

private theorem gDiff_single_cons {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (u : Fin Q.nV) (e : ExtArrow Q) (es : List (ExtArrow Q))
    (hv : validExtArrows Q u (e :: es) = true) :
    have hsplit : e.src = u ∧ validExtArrows Q e.tgt es = true := by
      simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv
    gDiff W (FreeMod.single (1 : k) ⟨u, e :: es, hv⟩) =
      FreeMod.add
        (gMul (gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow e)))
              (FreeMod.single (1 : k) ⟨e.tgt, es, hsplit.2⟩))
        (FreeMod.smul (kSign k e.deg)
          (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow e))
                (gDiff W (FreeMod.single (1 : k) ⟨e.tgt, es, hsplit.2⟩)))) := by
  intro hsplit
  rw [gDiff_single_ofArrow W e]
  simp only [gDiff, fm_lift_single_one, dArrowsList]
  rw [fm_ofList_append, fm_ofList_map_smul]
  rfl

private theorem gMul_ofList_single_zero {Q : Quiver} {k : Type} [CommRing k]
    (l : List (k × ExtPath Q)) (q : ExtPath Q) (h : ∀ t ∈ l, t.2.tgt ≠ q.src) :
    gMul (FreeMod.ofList l) (FreeMod.single (1 : k) q) = FreeMod.zero := by
  refine fm_ext fun r => ?_
  change listCoeff (gMulList l [(1, q)]) r = 0
  induction l with
  | nil => simp [gMulList, listFlatMap, listCoeff]
  | cons x xs ih =>
    have hneq : x.2.tgt ≠ q.src := h x List.mem_cons_self
    simp only [gMulList, listFlatMap, List.flatMap_cons, List.filterMap_cons, List.filterMap_nil,
      listCoeff_append]
    have hnone : ExtPath.mul x.2 q = none := by unfold ExtPath.mul; simp [hneq]
    simp only [hnone, Option.map_none, List.map_nil, listCoeff_nil, zero_add]
    exact ih fun t ht => h t (List.mem_cons_of_mem x ht)

private theorem gMul_single_ofList_zero {Q : Quiver} {k : Type} [CommRing k]
    (p : ExtPath Q) (l : List (k × ExtPath Q)) (h : ∀ t ∈ l, p.tgt ≠ t.2.src) :
    gMul (FreeMod.single (1 : k) p) (FreeMod.ofList l) = FreeMod.zero := by
  refine fm_ext fun r => ?_
  change listCoeff (gMulList [(1, p)] l) r = 0
  induction l with
  | nil => simp [gMulList, listFlatMap, listCoeff]
  | cons x xs ih =>
    have hneq : p.tgt ≠ x.2.src := h x List.mem_cons_self
    simp only [gMulList, listFlatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_cons] at ih ⊢
    have hnone : ExtPath.mul p x.2 = none := by unfold ExtPath.mul; simp [hneq]
    simp only [hnone, Option.map_none]
    exact ih fun t ht => h t (List.mem_cons_of_mem x ht)

private theorem gDiff_single_mul {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (p q : ExtPath Q) :
    gDiff W (gMul (FreeMod.single (1 : k) p) (FreeMod.single (1 : k) q)) =
      FreeMod.add
        (gMul (gDiff W (FreeMod.single (1 : k) p)) (FreeMod.single (1 : k) q))
        (FreeMod.smul (kSign k p.deg)
          (gMul (FreeMod.single (1 : k) p) (gDiff W (FreeMod.single (1 : k) q)))) := by
  cases p with | mk u es hv =>
  induction es generalizing u with
  | nil =>
    have hdeg0 : (ExtPath.mk u [] hv).deg = 0 := rfl
    rw [hdeg0, kSign_zero, fm_one_smul]
    have hd0 : gDiff W (FreeMod.single (1 : k) ⟨u, [], hv⟩) = FreeMod.zero := by
      simp [gDiff, fm_lift_single_one, dArrowsList, FreeMod.zero]
    rw [hd0, gMul_zero_left, fm_zero_add]
    rw [gMul_single_single]
    change gDiff W (match (ExtPath.nil u).mul q with | some r => FreeMod.single (1 * 1) r | none => FreeMod.zero) = _
    rw [extPath_mul_nil_left]
    by_cases h : u = q.src
    · subst h
      simp only [↓reduceIte, mul_one]
      rw [gDiff, fm_lift_single_one]
      symm
      change gMul (FreeMod.single (1 : k) (ExtPath.nil q.src))
        (FreeMod.ofList (dArrowsList W q.src q.arrows q.valid)) =
        FreeMod.ofList (dArrowsList W q.src q.arrows q.valid)
      refine fm_ext fun r => ?_
      change listCoeff (gMulList [(1, ExtPath.nil q.src)] (dArrowsList W q.src q.arrows q.valid)) r =
        listCoeff (dArrowsList W q.src q.arrows q.valid) r
      have aux : ∀ l : List (k × ExtPath Q), (∀ t ∈ l, t.2.src = q.src) →
          listCoeff (gMulList [(1, ExtPath.nil q.src)] l) r = listCoeff l r := by
        intro l hl
        induction l with
        | nil => simp [gMulList, listFlatMap, listCoeff]
        | cons x xs ih =>
          have hxs : q.src = x.2.src := (hl x List.mem_cons_self).symm
          simp only [gMulList, listFlatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.filterMap_cons] at ih ⊢
          rw [extPath_mul_nil_left, if_pos hxs]
          simp only [Option.map_some, List.map_cons, listCoeff_cons, one_mul]
          simp only [one_mul] at ih
          rw [ih fun t ht => hl t (List.mem_cons_of_mem x ht)]
      exact aux _ fun t ht => (dArrowsList_prop W q.src q.arrows q.valid t ht).1
    · simp only [h, ↓reduceIte, gDiff_zero]
      rw [gDiff, fm_lift_single_one]
      symm
      exact gMul_single_ofList_zero ⟨u, [], hv⟩ (dArrowsList W q.src q.arrows q.valid) fun t ht => by
        rw [(dArrowsList_prop W q.src q.arrows q.valid t ht).1]
        exact h
  | cons e rest ih =>
    have hsplit : e.src = u ∧ validExtArrows Q e.tgt rest = true := by
      simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv
    let p' : ExtPath Q := ⟨e.tgt, rest, hsplit.2⟩
    have hfac : FreeMod.single (1 : k) ⟨u, e :: rest, hv⟩ =
        gMul (FreeMod.single (1 : k) (ExtPath.ofArrow e)) (FreeMod.single (1 : k) p') := by
      rw [gMul_single_single]
      have hmul : ExtPath.mul (ExtPath.ofArrow e) p' = some ⟨u, e :: rest, hv⟩ := by
        rw [extPath_mul_some_iff]
        exact ⟨rfl, hsplit.1.symm, rfl⟩
      rw [hmul, mul_one]
    have hdeg : (ExtPath.mk u (e :: rest) hv).deg = e.deg + p'.deg := by
      simp [ExtPath.deg, p']
    rw [hfac, gMul_assoc]
    -- Case split on whether p'.tgt = q.src
    by_cases ht : p'.tgt = q.src
    · have hmul_pq : ExtPath.mul p' q =
          some ⟨e.tgt, rest ++ q.arrows, by
            rw [validExtArrows_append, hsplit.2]
            have h' : extArrowsTgt Q e.tgt rest = q.src := ht
            simpa [h'] using q.valid⟩ := by
        rw [extPath_mul_some_iff]; exact ⟨ht, rfl, rfl⟩
      have hmul_epq : ExtPath.mul (ExtPath.ofArrow e) ⟨e.tgt, rest ++ q.arrows, by
            rw [validExtArrows_append, hsplit.2]
            have h' : extArrowsTgt Q e.tgt rest = q.src := ht
            simpa [h'] using q.valid⟩ =
          some ⟨u, e :: (rest ++ q.arrows), by
            simp only [validExtArrows, Bool.and_eq_true, beq_iff_eq, hsplit.1, true_and]
            rw [validExtArrows_append, hsplit.2]
            have h' : extArrowsTgt Q e.tgt rest = q.src := ht
            simpa [h'] using q.valid⟩ := by
        rw [extPath_mul_some_iff]; exact ⟨rfl, hsplit.1.symm, rfl⟩
      rw [gMul_single_single, hmul_pq, mul_one, gMul_single_single, hmul_epq, mul_one]
      rw [gDiff_single_cons W u e (rest ++ q.arrows) _]
      have hback : FreeMod.single (1 : k) ⟨e.tgt, rest ++ q.arrows, by
            rw [validExtArrows_append, hsplit.2]
            have h' : extArrowsTgt Q e.tgt rest = q.src := ht
            simpa [h'] using q.valid⟩ =
          gMul (FreeMod.single (1 : k) p') (FreeMod.single (1 : k) q) := by
        rw [gMul_single_single, hmul_pq, mul_one]
      rw [hback, ih e.tgt hsplit.2]
      rw [gMul_add_right, gMul_smul_right, fm_smul_add, fm_smul_smul, ← kSign_add, ← hdeg]
      rw [← gMul_assoc, ← gMul_assoc, ← gMul_assoc]
      rw [← hfac, gDiff_single_cons W u e rest hv]
      rw [gMul_add_left, gMul_smul_left, fm_add_assoc]
    · have hmul_none : ExtPath.mul p' q = none := by unfold ExtPath.mul; simp [ht]
      rw [gMul_single_single, hmul_none, gMul_zero_right, gDiff_zero]
      rw [← hfac]
      have hneq : (ExtPath.mk u (e :: rest) hv).tgt ≠ q.src := by
        simpa [ExtPath.tgt, extArrowsTgt, p'] using ht
      have h1 : gMul (gDiff W (FreeMod.single (1 : k) ⟨u, e :: rest, hv⟩))
          (FreeMod.single (1 : k) q) = FreeMod.zero := by
        rw [gDiff, fm_lift_single_one]
        exact gMul_ofList_single_zero _ q fun t hmem => by
          rw [(dArrowsList_prop W u (e :: rest) hv t hmem).2.1]; exact hneq
      have h2 : gMul (FreeMod.single (1 : k) ⟨u, e :: rest, hv⟩)
          (gDiff W (FreeMod.single (1 : k) q)) = FreeMod.zero := by
        rw [gDiff, fm_lift_single_one]
        exact gMul_single_ofList_zero _ _ fun t hmem => by
          rw [(dArrowsList_prop W q.src q.arrows q.valid t hmem).1]; exact hneq
      rw [h1, h2, fm_smul_zero, fm_add_zero]

private theorem gDiff_gMul {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (n : ℕ) (x y : GinzburgAlg Q k) (hx : IsHomog n x) :
    gDiff W (gMul x y) =
      FreeMod.add (gMul (gDiff W x) y) (FreeMod.smul (kSign k n) (gMul x (gDiff W y))) := by
  rcases fm_filter_homog n x hx with ⟨l, hl, rfl⟩
  clear hx
  induction l with
  | nil =>
    change gDiff W (gMul FreeMod.zero y) =
      FreeMod.add (gMul (gDiff W FreeMod.zero) y) (FreeMod.smul (kSign k n) (gMul FreeMod.zero (gDiff W y)))
    simp [gMul_zero_left, gDiff_zero, fm_smul_zero, fm_add_zero]
  | cons t ts ih =>
    have htd : t.2.deg = n := hl t List.mem_cons_self
    have hts : ∀ s ∈ ts, s.2.deg = n := fun s hs => hl s (List.mem_cons_of_mem t hs)
    rw [fm_ofList_cons]
    have hts_single : FreeMod.single t.1 t.2 = FreeMod.smul t.1 (FreeMod.single (1 : k) t.2) := by
      rw [fm_smul_single, mul_one]
    rw [hts_single, gMul_add_left, gDiff_add, gDiff_add, gMul_add_left, gMul_add_left, fm_smul_add]
    rw [ih hts]
    have hhead : gDiff W (gMul (FreeMod.smul t.1 (FreeMod.single (1 : k) t.2)) y) =
        FreeMod.add
          (gMul (gDiff W (FreeMod.smul t.1 (FreeMod.single (1 : k) t.2))) y)
          (FreeMod.smul (kSign k n) (gMul (FreeMod.smul t.1 (FreeMod.single (1 : k) t.2)) (gDiff W y))) := by
      rw [gMul_smul_left, gDiff_smul, gDiff_smul, gMul_smul_left, gMul_smul_left,
        fm_smul_smul, mul_comm (kSign k n) t.1, ← fm_smul_smul, ← fm_smul_add]
      congr 1
      refine fm_induction (fun y => gDiff W (gMul (FreeMod.single (1 : k) t.2) y) = FreeMod.add (gMul (gDiff W (FreeMod.single (1 : k) t.2)) y) (FreeMod.smul (kSign k n) (gMul (FreeMod.single (1 : k) t.2) (gDiff W y)))) ?_ ?_ ?_ ?_ y
      · simp [gMul_zero_right, gDiff_zero, fm_smul_zero, fm_add_zero]
      · intro q; rw [gDiff_single_mul, htd]
      · intro c w ihw
        rw [gMul_smul_right, gDiff_smul, gMul_smul_right, gDiff_smul, gMul_smul_right,
          fm_smul_smul, mul_comm (kSign k n) c, ← fm_smul_smul, ← fm_smul_add, ihw]
      · intro w₁ w₂ ih₁ ih₂
        rw [gMul_add_right, gDiff_add, gMul_add_right, gDiff_add, gMul_add_right, fm_smul_add,
          ih₁, ih₂]
        simp only [fm_add_assoc]
        congr 1
        rw [← fm_add_assoc, fm_add_comm (FreeMod.smul (kSign k n) _), fm_add_assoc]
    rw [hhead]
    simp only [fm_add_assoc]
    congr 1
    rw [← fm_add_assoc, fm_add_comm (FreeMod.smul (kSign k n) _), fm_add_assoc]

private theorem gDiff_homog {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (n : ℕ) (x : GinzburgAlg Q k) (hx : IsHomog (n + 1) x) :
    IsHomog n (gDiff W x) := by
  rcases fm_filter_homog (n + 1) x hx with ⟨l, hl, rfl⟩
  intro r hr
  change listCoeff (listFlatMap (fun p => dArrowsList W p.src p.arrows p.valid) l) r = 0
  apply listCoeff_eq_zero_of_forall
  intro t ht heq
  simp only [listFlatMap, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨p, hp, q, hq, rfl⟩
  have hpd : p.2.deg = n + 1 := hl p hp
  have hqd := (dArrowsList_prop W p.2.src p.2.arrows p.2.valid q hq).2.2
  simp only [ExtPath.deg] at hpd
  have hreq : q.2.deg = n := by omega
  exact hr (heq ▸ hreq)

private theorem gDiff_homog_zero {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (x : GinzburgAlg Q k) (hx : IsHomog 0 x) :
    gDiff W x = FreeMod.zero := by
  rcases fm_filter_homog 0 x hx with ⟨l, hl, rfl⟩
  refine fm_ext fun r => ?_
  change listCoeff (listFlatMap (fun p => dArrowsList W p.src p.arrows p.valid) l) r = 0
  apply listCoeff_eq_zero_of_forall
  intro t ht _
  simp only [listFlatMap, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨p, hp, q, hq, _⟩
  have hpd : p.2.deg = 0 := hl p hp
  have hqd := (dArrowsList_prop W p.2.src p.2.arrows p.2.valid q hq).2.2
  simp only [ExtPath.deg] at hpd
  omega

private theorem list_sum_finRange_shift {k : Type} [AddCommMonoid k] (n : ℕ) (hn : 0 < n)
    (f : Fin n → k) :
    ((List.finRange n).map fun r => f ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩).sum =
      ((List.finRange n).map f).sum := by
  cases n with
  | zero => omega
  | succ m =>
    have hsplit_r : List.finRange (m + 1) =
        (List.finRange m).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [⟨m, Nat.lt_succ_self m⟩] := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_finRange]
        by_cases hidx : idx < m
        · rw [List.getElem_append_left (by simp [hidx])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          have h0 : idx = m := by simp at h1; omega
          subst h0; simp
    have hsplit_l : List.finRange (m + 1) =
        ⟨0, Nat.succ_pos m⟩ :: (List.finRange m).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        cases idx with
        | zero => simp
        | succ j => simp
    conv_lhs => rw [hsplit_r]
    conv_rhs => rw [hsplit_l]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.map_map]
    have hlast : (⟨(m + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
        ⟨0, Nat.succ_pos m⟩ := by ext; simp
    rw [hlast, add_comm]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
    dsimp [Function.comp_def]
    congr 1
    ext; exact hmod

private theorem gDiff_gDiff_loop {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (v : Fin Q.nV) :
    gDiff W (gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow (.loop v)))) = FreeMod.zero := by
  rw [gDiff_single_ofArrow W (.loop v)]
  simp only [dArrowList, fm_ofList_append, gDiff_add]
  have hpos : gDiff W (FreeMod.ofList ((List.finRange Q.nA).filterMap fun a =>
      if h : Q.src a = v then
        some (1, ⟨v, [.orig a, .rev a], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩)
      else none)) =
    FreeMod.listSum ((List.finRange Q.nA).map fun a =>
      if Q.src a = v then
        gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a))) (FreeMod.ofList (cyclicDerivList W a))
      else FreeMod.zero) := by
    have aux : ∀ (l : List (Fin Q.nA)),
        gDiff W (FreeMod.ofList (l.filterMap fun a =>
          if h : Q.src a = v then
            some (1, ⟨v, [.orig a, .rev a], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩)
          else none)) =
        FreeMod.listSum (l.map fun a =>
          if Q.src a = v then
            gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a))) (FreeMod.ofList (cyclicDerivList W a))
          else FreeMod.zero) := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filterMap_cons, List.map_cons, FreeMod.listSum]
        by_cases h : Q.src a = v
        · simp only [h, ↓reduceDIte, ↓reduceIte, fm_ofList_cons, gDiff_add, ih]
          congr 1
          have hfac : FreeMod.single (1 : k)
              ⟨v, [.orig a, .rev a], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩ =
            gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
                 (FreeMod.single (1 : k) (ExtPath.ofArrow (.rev a))) := by
            rw [gMul_single_single]
            have hm : ExtPath.mul (ExtPath.ofArrow (.orig a)) (ExtPath.ofArrow (.rev a)) =
                some ⟨v, [.orig a, .rev a], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩ := by
              rw [extPath_mul_some_iff]
              exact ⟨rfl, h.symm, rfl⟩
            rw [hm, mul_one]
          rw [hfac, gDiff_single_mul, gDiff_single_ofArrow, gDiff_single_ofArrow]
          have hdeg0 : (ExtPath.ofArrow (.orig a)).deg = 0 := rfl
          rw [hdeg0, kSign_zero, fm_one_smul]
          change FreeMod.add (gMul FreeMod.zero _) _ = _
          rw [gMul_zero_left, fm_zero_add]
          rfl
        · simp only [h, ↓reduceDIte, ↓reduceIte, fm_zero_add]; exact ih
    exact aux (List.finRange Q.nA)
  have hneg : gDiff W (FreeMod.ofList ((List.finRange Q.nA).filterMap fun a =>
      if h : Q.tgt a = v then
        some (-1, ⟨v, [.rev a, .orig a], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩)
      else none)) =
    FreeMod.neg (FreeMod.listSum ((List.finRange Q.nA).map fun a =>
      if Q.tgt a = v then
        gMul (FreeMod.ofList (cyclicDerivList W a)) (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
      else FreeMod.zero)) := by
    have aux : ∀ (l : List (Fin Q.nA)),
        gDiff W (FreeMod.ofList (l.filterMap fun a =>
          if h : Q.tgt a = v then
            some (-1, ⟨v, [.rev a, .orig a], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩)
          else none)) =
        FreeMod.neg (FreeMod.listSum (l.map fun a =>
          if Q.tgt a = v then
            gMul (FreeMod.ofList (cyclicDerivList W a)) (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
          else FreeMod.zero)) := by
      intro l
      induction l with
      | nil =>
        change gDiff W FreeMod.zero = FreeMod.neg FreeMod.zero
        rw [gDiff_zero, ← fm_neg_one_smul, fm_smul_zero]
      | cons a as ih =>
        simp only [List.filterMap_cons, List.map_cons, FreeMod.listSum]
        by_cases h : Q.tgt a = v
        · simp only [h, ↓reduceDIte, ↓reduceIte, fm_ofList_cons, gDiff_add, ih]
          conv_rhs => rw [← fm_neg_one_smul, fm_smul_add, fm_neg_one_smul, fm_neg_one_smul]
          congr 1
          have hfac : FreeMod.single (-1 : k)
              ⟨v, [.rev a, .orig a], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩ =
            FreeMod.smul (-1 : k)
              (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.rev a)))
                    (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) := by
            rw [gMul_single_single]
            have hm : ExtPath.mul (ExtPath.ofArrow (.rev a)) (ExtPath.ofArrow (.orig a)) =
                some ⟨v, [.rev a, .orig a], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩ := by
              rw [extPath_mul_some_iff]
              exact ⟨rfl, h.symm, rfl⟩
            rw [hm, mul_one, fm_smul_single, mul_one]
          rw [hfac, gDiff_smul, gDiff_single_mul, gDiff_single_ofArrow, gDiff_single_ofArrow]
          change FreeMod.smul (-1 : k) (FreeMod.add (gMul (FreeMod.ofList (cyclicDerivList W a)) _)
            (FreeMod.smul _ (gMul _ FreeMod.zero))) = _
          rw [gMul_zero_right, fm_smul_zero, fm_add_zero, fm_neg_one_smul]
        · simp only [h, ↓reduceDIte, ↓reduceIte, fm_zero_add]; exact ih
    exact aux (List.finRange Q.nA)
  rw [hpos, hneg]
  suffices heq :
      FreeMod.listSum ((List.finRange Q.nA).map fun a =>
        if Q.src a = v then
          gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a))) (FreeMod.ofList (cyclicDerivList W a))
        else FreeMod.zero) =
      FreeMod.listSum ((List.finRange Q.nA).map fun a =>
        if Q.tgt a = v then
          gMul (FreeMod.ofList (cyclicDerivList W a)) (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
        else FreeMod.zero) by
    rw [heq, fm_add_neg_self]
  -- Prove term-by-term over W using cyclic-shift bijection!
  refine fm_ext fun p => ?_
  have hcoeff_sum : ∀ (l : List (GinzburgAlg Q k)),
      FreeMod.coeff (FreeMod.listSum l) p = (l.map fun x => FreeMod.coeff x p).sum := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [FreeMod.listSum, fm_coeff_add, ih]
  rw [hcoeff_sum, hcoeff_sum, List.map_map, List.map_map]
  clear hpos hneg
  -- Reduce to each (coef, c) ∈ W by induction on W
  induction W with
  | nil =>
    have hz : ∀ (l : List (Fin Q.nA)) (P : Fin Q.nA → Prop) [DecidablePred P]
        (F : Fin Q.nA → GinzburgAlg Q k),
        (∀ a, F a = FreeMod.zero) →
        (l.map (fun a => FreeMod.coeff (if P a then F a else FreeMod.zero) p)).sum = 0 := by
      intro l P _ F hF
      induction l with
      | nil => rfl
      | cons a as ihl =>
        simp only [List.map_cons, List.sum_cons, hF a, ite_self, fm_coeff_zero, zero_add]
        exact ihl
    have h0l : ∀ a : Fin Q.nA,
        gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a))) (FreeMod.ofList (cyclicDerivList ([] : Potential Q k) a)) =
          FreeMod.zero := fun a => gMul_zero_right _
    have h0r : ∀ a : Fin Q.nA,
        gMul (FreeMod.ofList (cyclicDerivList ([] : Potential Q k) a)) (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a))) =
          FreeMod.zero := fun a => gMul_zero_left _
    dsimp [Function.comp_def]
    rw [hz _ (fun a => Q.src a = v) _ h0l, hz _ (fun a => Q.tgt a = v) _ h0r]
  | cons term W' ihW =>
    rcases term with ⟨coef, c⟩
    have hsplit_c : ∀ a : Fin Q.nA,
        FreeMod.ofList (cyclicDerivList ((coef, c) :: W') a) =
          FreeMod.add
            (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))
            (FreeMod.ofList (cyclicDerivList W' a)) := fun a => by
      simp [cyclicDerivList, fm_ofList_append]
    have hsum_add : ∀ (l : List (Fin Q.nA)) (f g : Fin Q.nA → k),
        (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons a as ihl => simp [ihl]; ac_rfl
    have hL : (List.map ((fun x => FreeMod.coeff x p) ∘ fun a =>
        if Q.src a = v then
          gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
               (FreeMod.ofList (cyclicDerivList ((coef, c) :: W') a))
        else FreeMod.zero) (List.finRange Q.nA)).sum =
      (List.map (fun a =>
        if Q.src a = v then
          FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
            (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))) p
        else 0) (List.finRange Q.nA)).sum +
      (List.map ((fun x => FreeMod.coeff x p) ∘ fun a =>
        if Q.src a = v then
          gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
               (FreeMod.ofList (cyclicDerivList W' a))
        else FreeMod.zero) (List.finRange Q.nA)).sum := by
      rw [← hsum_add]
      congr 1; refine List.map_congr_left fun a _ => ?_
      dsimp [Function.comp_def]
      by_cases hs : Q.src a = v
      · simp [hs, hsplit_c a, gMul_add_right, fm_coeff_add]
      · simp [hs, fm_coeff_zero]
    have hR : (List.map ((fun x => FreeMod.coeff x p) ∘ fun a =>
        if Q.tgt a = v then
          gMul (FreeMod.ofList (cyclicDerivList ((coef, c) :: W') a))
               (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
        else FreeMod.zero) (List.finRange Q.nA)).sum =
      (List.map (fun a =>
        if Q.tgt a = v then
          FreeMod.coeff (gMul (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))
            (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p
        else 0) (List.finRange Q.nA)).sum +
      (List.map ((fun x => FreeMod.coeff x p) ∘ fun a =>
        if Q.tgt a = v then
          gMul (FreeMod.ofList (cyclicDerivList W' a))
               (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
        else FreeMod.zero) (List.finRange Q.nA)).sum := by
      rw [← hsum_add]
      congr 1; refine List.map_congr_left fun a _ => ?_
      dsimp [Function.comp_def]
      by_cases ht : Q.tgt a = v
      · simp [ht, hsplit_c a, gMul_add_left, fm_coeff_add]
      · simp [ht, fm_coeff_zero]
    rw [hL, hR, ihW]
    congr 1
    -- Now prove the single cyclic path identity via cyclic-shift bijection!
    let n := c.path.arrows.length
    have hn : 0 < n := List.length_pos_iff.mpr c.nonempty
    let rotL (r : Fin n) : ExtPath Q :=
      let arr := c.path.arrows[r.val]'(r.isLt)
      let hv := (cyclicPath_split_valid c r).1
      ⟨Q.src arr, (arr :: (c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val)).map ExtArrow.orig, by
        simp only [List.map_cons, validExtArrows, ExtArrow.src, ExtArrow.tgt, beq_self_eq_true,
          Bool.true_and]
        exact (Deg0Path.toExt ⟨Q.tgt arr, _, hv⟩).valid⟩
    have hL_eval : ∀ a : Fin Q.nA,
        (if Q.src a = v then
          FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
            (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))) p
        else 0) =
        ((List.finRange n).map fun r =>
          if c.path.arrows[r.val]'(r.isLt) = a ∧ Q.src a = v ∧ rotL r = p then coef else 0).sum := by
      intro a
      by_cases hsv : Q.src a = v
      · simp only [hsv, ↓reduceIte, true_and]
        change listCoeff (gMulList [(1, ExtPath.ofArrow (.orig a))]
          ((cyclicDerivTermList Q c a).map fun q => (coef, q))) p = _
        unfold cyclicDerivTermList
        have aux : ∀ (rs : List (Fin n)),
            listCoeff (gMulList [((1 : k), ExtPath.ofArrow (.orig a))]
              ((rs.filterMap fun r =>
                let arr := c.path.arrows[r.val]'(r.isLt)
                if arr = a then
                  let rot := c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val
                  if hv : validDeg0Arrows Q (Q.tgt a) rot = true then
                    some (Deg0Path.toExt ⟨Q.tgt a, rot, hv⟩)
                  else none
                else none).map fun q => (coef, q))) p =
            (rs.map fun r => if c.path.arrows[r.val]'(r.isLt) = a ∧ rotL r = p then coef else 0).sum := by
          intro rs
          induction rs with
          | nil => simp [gMulList, listFlatMap, listCoeff]
          | cons r rt ihr =>
            simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
            by_cases harr : c.path.arrows[r.val]'(r.isLt) = a
            · have hv : validDeg0Arrows Q (Q.tgt a)
                  (c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val) = true := by
                rw [← harr]; exact (cyclicPath_split_valid c r).1
              simp only [harr, ↓reduceIte, hv, ↓reduceDIte, List.map_cons, gMulList, listFlatMap,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_cons] at ihr ⊢
              have hmul : ExtPath.mul (ExtPath.ofArrow (.orig a))
                  (Deg0Path.toExt ⟨Q.tgt a, c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val, hv⟩) =
                  some (rotL r) := by
                rw [extPath_mul_some_iff]
                refine ⟨rfl, ?_, ?_⟩
                · simp [rotL, harr, ExtPath.ofArrow, ExtArrow.src]
                · simp [rotL, harr, ExtPath.ofArrow, Deg0Path.toExt]
              rw [hmul]
              simp only [Option.map_some, List.map_cons, listCoeff_cons, one_mul, true_and]
              simp only [one_mul] at ihr
              rw [ihr]
            · simp only [harr, ↓reduceIte, false_and, zero_add]
              exact ihr
        exact aux (List.finRange n)
      · simp only [hsv, ↓reduceIte, false_and, and_false]
        symm
        induction (List.finRange n) with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, zero_add]; exact ih
    have hR_eval : ∀ a : Fin Q.nA,
        (if Q.tgt a = v then
          FreeMod.coeff (gMul (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))
            (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p
        else 0) =
        ((List.finRange n).map fun r =>
          if c.path.arrows[r.val]'(r.isLt) = a ∧ Q.tgt a = v ∧
              rotL ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩ = p then coef else 0).sum := by
      intro a
      by_cases htv : Q.tgt a = v
      · simp only [htv, ↓reduceIte, true_and]
        change listCoeff (gMulList
          ((cyclicDerivTermList Q c a).map fun q => (coef, q))
          [(1, ExtPath.ofArrow (.orig a))]) p = _
        unfold cyclicDerivTermList
        have aux : ∀ (rs : List (Fin n)),
            listCoeff (gMulList
              ((rs.filterMap fun r =>
                let arr := c.path.arrows[r.val]'(r.isLt)
                if arr = a then
                  let rot := c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val
                  if hv : validDeg0Arrows Q (Q.tgt a) rot = true then
                    some (Deg0Path.toExt ⟨Q.tgt a, rot, hv⟩)
                  else none
                else none).map fun q => (coef, q))
              [(1, ExtPath.ofArrow (.orig a))]) p =
            (rs.map fun r => if c.path.arrows[r.val]'(r.isLt) = a ∧
              rotL ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩ = p then coef else 0).sum := by
          intro rs
          induction rs with
          | nil => simp [gMulList, listFlatMap, listCoeff]
          | cons r rt ihr =>
            simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
            by_cases harr : c.path.arrows[r.val]'(r.isLt) = a
            · have hsp := cyclicPath_split_valid c r
              have hv : validDeg0Arrows Q (Q.tgt a)
                  (c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val) = true := by
                rw [← harr]; exact hsp.1
              simp only [harr, ↓reduceIte, hv, ↓reduceDIte, List.map_cons, gMulList, listFlatMap,
                List.flatMap_cons, List.filterMap_cons, List.filterMap_nil, listCoeff_append] at ihr ⊢
              -- Show that rot_r ++ [a] = rotL ((r + 1) % n)!
              let r' : Fin n := ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩
              have hsrc_next : Q.src (c.path.arrows[r'.val]'(r'.isLt)) = Q.tgt a := by
                have hlen : r.val < n := r.isLt
                by_cases hlast : r.val + 1 < n
                · have hr' : r'.val = r.val + 1 := Nat.mod_eq_of_lt hlast
                  have hval := hsp.1
                  have hdrop : c.path.arrows.drop (r.val + 1) =
                      c.path.arrows[r.val + 1]'hlast :: c.path.arrows.drop (r.val + 2) :=
                    List.drop_eq_getElem_cons hlast
                  rw [hdrop, List.cons_append] at hval
                  simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at hval
                  have hget : c.path.arrows[r'.val]'(r'.isLt) = c.path.arrows[r.val + 1]'hlast := by
                    congr 1
                  rw [hget, hval.1, harr]
                · have heq_last : r.val + 1 = n := by omega
                  have hr' : r'.val = 0 := by simp [r', heq_last]
                  have hdrop_nil : c.path.arrows.drop (r.val + 1) = [] := by
                    rw [List.drop_eq_nil_iff]; omega
                  have htake_cons : c.path.arrows.take r.val =
                      match r.val with
                      | 0 => []
                      | _ => c.path.arrows[0]'hn :: (c.path.arrows.take r.val).tail := by
                    cases hm : r.val with
                    | zero => rfl
                    | succ m =>
                      have h0 : 0 < (c.path.arrows.take (m + 1)).length := by
                        rw [List.length_take]; omega
                      have hhd := List.cons_head_tail (List.ne_nil_of_length_pos h0)
                      have h0' : (c.path.arrows.take (m + 1)).head (List.ne_nil_of_length_pos h0) =
                          c.path.arrows[0]'hn := by
                        rw [← List.getElem_zero h0, List.getElem_take]
                      rw [← h0']; exact hhd.symm
                  have hget : c.path.arrows[r'.val]'(r'.isLt) = c.path.arrows[0]'hn := by
                    congr 1
                  rw [hget]
                  have hval0 := c.path.valid
                  have hcons0 : c.path.arrows = c.path.arrows[0]'hn :: c.path.arrows.tail := by
                    have hne : c.path.arrows ≠ [] := c.nonempty
                    have hhd := List.cons_head_tail hne
                    have h0' : c.path.arrows.head hne = c.path.arrows[0]'hn := by
                      rw [← List.getElem_zero hn]
                    rw [← h0']; exact hhd.symm
                  rw [hcons0] at hval0
                  simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at hval0
                  rw [hval0.1]
                  have hcl := c.closed
                  have hsplit : c.path.arrows = c.path.arrows.take r.val ++ [a] := by
                    have h1 := List.take_append_drop r.val c.path.arrows
                    have h2 := List.drop_eq_getElem_cons r.isLt
                    rw [hdrop_nil] at h2
                    rw [h2, harr] at h1; exact h1.symm
                  simp only [Deg0Path.tgt] at hcl
                  rw [hsplit, deg0ArrowsTgt_append] at hcl
                  simpa [deg0ArrowsTgt] using hcl.symm
              have hlist_eq :
                  (c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val) ++ [a] =
                  c.path.arrows[r'.val]'(r'.isLt) ::
                    (c.path.arrows.drop (r'.val + 1) ++ c.path.arrows.take r'.val) := by
                have htake_succ : c.path.arrows.take r.val ++ [a] = c.path.arrows.take (r.val + 1) := by
                  rw [List.take_add_one, List.getElem?_eq_getElem r.isLt, Option.toList_some, harr]
                rw [List.append_assoc, htake_succ]
                by_cases hlast : r.val + 1 < n
                · have hr' : r'.val = r.val + 1 := Nat.mod_eq_of_lt hlast
                  have hdrop := List.drop_eq_getElem_cons hlast
                  have hget : c.path.arrows[r'.val]'(r'.isLt) = c.path.arrows[r.val + 1]'hlast := by
                    congr 1
                  rw [hget, hr', ← List.cons_append, ← hdrop]
                · have heq_last : r.val + 1 = n := by omega
                  have hr' : r'.val = 0 := by simp [r', heq_last]
                  have hdrop_nil : c.path.arrows.drop (r.val + 1) = [] := by
                    rw [List.drop_eq_nil_iff]; omega
                  have htake_all : c.path.arrows.take (r.val + 1) = c.path.arrows := by
                    rw [List.take_of_length_le]; omega
                  have hget0 : c.path.arrows[r'.val]'(r'.isLt) = c.path.arrows[0]'hn := by congr 1
                  rw [hdrop_nil, List.nil_append, htake_all, hget0, hr']
                  simp only [List.take_zero, List.append_nil, zero_add]
                  have hdrop0 := List.drop_eq_getElem_cons hn
                  simpa [List.drop_zero] using hdrop0
              have hmul : ExtPath.mul
                  (Deg0Path.toExt ⟨Q.tgt a, c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val, hv⟩)
                  (ExtPath.ofArrow (.orig a)) = some (rotL r') := by
                rw [extPath_mul_some_iff]
                refine ⟨?_, ?_, ?_⟩
                · rw [deg0Path_toExt_tgt]
                  simpa [Deg0Path.tgt, ExtPath.ofArrow, ExtArrow.src, harr] using hsp.2
                · simp [rotL, Deg0Path.toExt, hsrc_next]
                · simp only [rotL, Deg0Path.toExt, ExtPath.ofArrow, List.map_cons]
                  rw [← List.map_cons, ← List.map_singleton, ← List.map_append, hlist_eq]
              rw [hmul]
              simp only [Option.map_some, List.map_cons, List.map_nil, listCoeff_cons,
                listCoeff_nil, mul_one, add_zero, true_and]
              rw [ihr]
            · simp only [harr, ↓reduceIte, false_and, zero_add]
              exact ihr
        exact aux (List.finRange n)
      · simp only [htv, ↓reduceIte, false_and, and_false]
        symm
        induction (List.finRange n) with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, zero_add]; exact ih
    -- Sum over a : Fin Q.nA, swap sums with r : Fin n, and use list_sum_finRange_shift!
    have hswap : ∀ (F : Fin Q.nA → Fin n → k),
        ((List.finRange Q.nA).map fun a => ((List.finRange n).map fun r => F a r).sum).sum =
        ((List.finRange n).map fun r => ((List.finRange Q.nA).map fun a => F a r).sum).sum := by
      intro F
      have aux : ∀ (la : List (Fin Q.nA)) (lr : List (Fin n)),
          (la.map fun a => (lr.map fun r => F a r).sum).sum =
          (lr.map fun r => (la.map fun a => F a r).sum).sum := by
        intro la lr
        induction la with
        | nil =>
          simp only [List.map_nil, List.sum_nil]
          induction lr with
          | nil => rfl
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, zero_add]; exact ih
        | cons a as iha =>
          simp only [List.map_cons, List.sum_cons, iha]
          clear iha
          induction lr with
          | nil => simp
          | cons r rs ihr => simp only [List.map_cons, List.sum_cons, ← ihr]; ac_rfl
      exact aux (List.finRange Q.nA) (List.finRange n)
    have hdelta : ∀ (a0 : Fin Q.nA) (val : k),
        ((List.finRange Q.nA).map fun a => if a0 = a then val else 0).sum = val := by
      intro a0 val
      have aux : ∀ (l : List (Fin Q.nA)), l.Nodup →
          (l.map fun a => if a0 = a then val else 0).sum = if a0 ∈ l then val else 0 := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons, ih hnd.2]
          by_cases h : a0 = a
          · subst h; simp [hnd.1]
          · simp [h]
      rw [aux (List.finRange Q.nA) (List.nodup_finRange Q.nA)]
      simp [List.mem_finRange]
    trans ((List.finRange Q.nA).map fun a =>
        ((List.finRange n).map fun r =>
          if c.path.arrows[r.val]'(r.isLt) = a ∧ Q.src a = v ∧ rotL r = p then coef else 0).sum).sum
    · congr 1; exact List.map_congr_left fun a _ => hL_eval a
    rw [hswap]
    have hL_simp : ((List.finRange n).map fun r =>
        ((List.finRange Q.nA).map fun a =>
          if c.path.arrows[r.val]'(r.isLt) = a ∧ Q.src a = v ∧ rotL r = p then coef else 0).sum).sum =
      ((List.finRange n).map fun r =>
        if Q.src (c.path.arrows[r.val]'(r.isLt)) = v ∧ rotL r = p then coef else 0).sum := by
      congr 1; refine List.map_congr_left fun r _ => ?_
      have hite : ∀ a : Fin Q.nA,
          (if c.path.arrows[r.val]'(r.isLt) = a ∧ Q.src a = v ∧ rotL r = p then coef else 0) =
          (if c.path.arrows[r.val]'(r.isLt) = a then
            (if Q.src (c.path.arrows[r.val]'(r.isLt)) = v ∧ rotL r = p then coef else 0) else 0) := by
        intro a; by_cases h : c.path.arrows[r.val]'(r.isLt) = a <;> simp [h]
      rw [List.map_congr_left fun a _ => hite a, hdelta]
    rw [hL_simp]
    symm
    trans ((List.finRange Q.nA).map fun a =>
        ((List.finRange n).map fun r =>
          if c.path.arrows[r.val]'(r.isLt) = a ∧ Q.tgt a = v ∧
              rotL ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩ = p then coef else 0).sum).sum
    · congr 1; exact List.map_congr_left fun a _ => hR_eval a
    rw [hswap]
    have hR_simp : ((List.finRange n).map fun r =>
        ((List.finRange Q.nA).map fun a =>
          if c.path.arrows[r.val]'(r.isLt) = a ∧ Q.tgt a = v ∧
              rotL ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩ = p then coef else 0).sum).sum =
      ((List.finRange n).map fun r =>
        if Q.src (c.path.arrows[(r.val + 1) % n]'(Nat.mod_lt _ hn)) = v ∧
            rotL ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩ = p then coef else 0).sum := by
      congr 1; refine List.map_congr_left fun r _ => ?_
      have hsrc_tgt : Q.tgt (c.path.arrows[r.val]'(r.isLt)) =
          Q.src (c.path.arrows[(r.val + 1) % n]'(Nat.mod_lt _ hn)) := by
        have hsp := cyclicPath_split_valid c r
        by_cases hlast : r.val + 1 < n
        · have hmod : (r.val + 1) % n = r.val + 1 := Nat.mod_eq_of_lt hlast
          have hval := hsp.1
          have hdrop := List.drop_eq_getElem_cons hlast
          rw [hdrop, List.cons_append] at hval
          simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at hval
          have hget : c.path.arrows[(r.val + 1) % n]'(Nat.mod_lt _ hn) = c.path.arrows[r.val + 1]'hlast := by
            congr 1
          rw [hget, hval.1]
        · have heq_last : r.val + 1 = n := by omega
          have hmod : (r.val + 1) % n = 0 := by simp [heq_last]
          have hget : c.path.arrows[(r.val + 1) % n]'(Nat.mod_lt _ hn) = c.path.arrows[0]'hn := by
            congr 1
          rw [hget]
          have hval0 := c.path.valid
          have hcons0 : c.path.arrows = c.path.arrows[0]'hn :: c.path.arrows.tail := by
            have hne : c.path.arrows ≠ [] := c.nonempty
            have hhd := List.cons_head_tail hne
            have h0' : c.path.arrows.head hne = c.path.arrows[0]'hn := by
              rw [← List.getElem_zero hn]
            rw [← h0']; exact hhd.symm
          rw [hcons0] at hval0
          simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at hval0
          rw [hval0.1]
          have hdrop_nil : c.path.arrows.drop (r.val + 1) = [] := by
            rw [List.drop_eq_nil_iff]; omega
          have hsplit : c.path.arrows = c.path.arrows.take r.val ++ [c.path.arrows[r.val]'(r.isLt)] := by
            have h1 := List.take_append_drop r.val c.path.arrows
            have h2 := List.drop_eq_getElem_cons r.isLt
            rw [hdrop_nil] at h2
            rw [h2] at h1; exact h1.symm
          have hcl := c.closed
          simp only [Deg0Path.tgt] at hcl
          rw [hsplit, deg0ArrowsTgt_append] at hcl
          simpa [deg0ArrowsTgt] using hcl
      have hite : ∀ a : Fin Q.nA,
          (if c.path.arrows[r.val]'(r.isLt) = a ∧ Q.tgt a = v ∧
              rotL ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩ = p then coef else 0) =
          (if c.path.arrows[r.val]'(r.isLt) = a then
            (if Q.src (c.path.arrows[(r.val + 1) % n]'(Nat.mod_lt _ hn)) = v ∧
                rotL ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩ = p then coef else 0) else 0) := by
        intro a; by_cases h : c.path.arrows[r.val]'(r.isLt) = a
        · subst h; simp [hsrc_tgt]
        · simp [h]
      rw [List.map_congr_left fun a _ => hite a, hdelta]
    rw [hR_simp]
    exact list_sum_finRange_shift n hn
      (fun r => if Q.src (c.path.arrows[r.val]'(r.isLt)) = v ∧ rotL r = p then coef else 0)

private theorem gDiff_gDiff_arrow {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (e : ExtArrow Q) :
    gDiff W (gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow e))) = FreeMod.zero := by
  cases e with
  | orig a =>
    rw [gDiff_single_ofArrow]
    change gDiff W FreeMod.zero = FreeMod.zero
    exact gDiff_zero W
  | rev a =>
    apply gDiff_homog_zero W
    exact gDiff_homog W 0 _ (fun p hp => by
      rw [fm_coeff_single]; split_ifs with h
      · subst h; exact absurd rfl hp
      · rfl)
  | loop v =>
    exact gDiff_gDiff_loop W v

private theorem gDiff_gDiff {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (x : GinzburgAlg Q k) :
    gDiff W (gDiff W x) = FreeMod.zero := by
  refine fm_induction (fun x => gDiff W (gDiff W x) = FreeMod.zero) ?_ ?_ ?_ ?_ x
  · simp [gDiff_zero]
  · intro p
    cases p with | mk u es hv =>
    induction es generalizing u with
    | nil =>
      have hd0 : gDiff W (FreeMod.single (1 : k) ⟨u, [], hv⟩) = FreeMod.zero := by
        simp [gDiff, fm_lift_single_one, dArrowsList, FreeMod.zero]
      rw [hd0, gDiff_zero]
    | cons e rest ih =>
      have hsplit : e.src = u ∧ validExtArrows Q e.tgt rest = true := by
        simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv
      let p' : ExtPath Q := ⟨e.tgt, rest, hsplit.2⟩
      have hfac : FreeMod.single (1 : k) ⟨u, e :: rest, hv⟩ =
          gMul (FreeMod.single (1 : k) (ExtPath.ofArrow e)) (FreeMod.single (1 : k) p') := by
        rw [gMul_single_single]
        have hm : ExtPath.mul (ExtPath.ofArrow e) p' = some ⟨u, e :: rest, hv⟩ := by
          rw [extPath_mul_some_iff]; exact ⟨rfl, hsplit.1.symm, rfl⟩
        rw [hm, mul_one]
      rw [hfac, gDiff_single_mul, gDiff_add, gDiff_smul]
      have hdeg_e : (ExtPath.ofArrow e).deg = e.deg := by simp [ExtPath.deg, ExtPath.ofArrow]
      rw [hdeg_e]
      have hhom_e : IsHomog e.deg (FreeMod.single (1 : k) (ExtPath.ofArrow e)) := by
        intro r hr; rw [fm_coeff_single]; split_ifs with h
        · subst h; exact absurd hdeg_e hr
        · rfl
      rw [gDiff_gMul W e.deg _ _ hhom_e, ih e.tgt hsplit.2, gMul_zero_right, fm_smul_zero, fm_add_zero]
      cases he : e.deg with
      | zero =>
        have hde0 : gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow e)) = FreeMod.zero :=
          gDiff_homog_zero W _ (he ▸ hhom_e)
        rw [hde0, gMul_zero_left, gMul_zero_left, gDiff_zero, fm_smul_zero, fm_add_zero]
      | succ d =>
        have hhom_de : IsHomog d (gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow e))) :=
          gDiff_homog W d _ (he ▸ hhom_e)
        rw [gDiff_gMul W d _ _ hhom_de, gDiff_gDiff_arrow W e, gMul_zero_left, fm_zero_add]
        rw [← fm_add_smul, kSign_succ, add_neg_cancel, fm_zero_smul]
  · intro c w ih; rw [gDiff_smul, gDiff_smul, ih, fm_smul_zero]
  · intro w₁ w₂ ih₁ ih₂; rw [gDiff_add, gDiff_add, ih₁, ih₂, fm_add_zero]

/-! ### Section 3: Degree-0 Path Algebra, `HH₀`, and Part 2 -/

private theorem d0Mul_single_single {Q : Quiver} {k : Type} [CommRing k]
    (c₁ c₂ : k) (p q : Deg0Path Q) :
    d0Mul (FreeMod.single c₁ p) (FreeMod.single c₂ q) =
      match Deg0Path.mul p q with
      | some r => FreeMod.single (c₁ * c₂) r
      | none => FreeMod.zero := by
  cases h : Deg0Path.mul p q with
  | none =>
    refine fm_ext fun r => ?_
    change listCoeff (listFlatMap _ [(c₁, p)]) r = 0
    simp [listFlatMap, h, listCoeff]
  | some s =>
    refine fm_ext fun r => ?_
    dsimp only
    rw [fm_coeff_single]
    change listCoeff (listFlatMap _ [(c₁, p)]) r = if s = r then c₁ * c₂ else 0
    simp [listFlatMap, h, listCoeff]

private theorem hh0Add_comm {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a b : HH0 Q W) : hh0Add a b = hh0Add b a := by
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
  change hh0Mk (FreeMod.add x y) = hh0Mk (FreeMod.add y x)
  rw [fm_add_comm]

private theorem hh0Add_assoc {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a b c : HH0 Q W) : hh0Add (hh0Add a b) c = hh0Add a (hh0Add b c) := by
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z => ?_
  change hh0Mk (FreeMod.add (FreeMod.add x y) z) = hh0Mk (FreeMod.add x (FreeMod.add y z))
  rw [fm_add_assoc]

private theorem hh0Zero_add {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a : HH0 Q W) : hh0Add hh0Zero a = a := by
  refine Quot.inductionOn a fun x => ?_
  change hh0Mk (FreeMod.add FreeMod.zero x) = hh0Mk x
  rw [fm_zero_add]

private theorem hh0Add_zero {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a : HH0 Q W) : hh0Add a hh0Zero = a := by
  rw [hh0Add_comm, hh0Zero_add]

private theorem hh0Add_neg_self {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a : HH0 Q W) : hh0Add a (hh0Neg a) = hh0Zero := by
  refine Quot.inductionOn a fun x => ?_
  change hh0Mk (FreeMod.add x (FreeMod.neg x)) = hh0Mk FreeMod.zero
  rw [fm_add_neg_self]

private theorem hh0Sub_self {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a : HH0 Q W) : hh0Sub a a = hh0Zero :=
  hh0Add_neg_self a

private theorem hh0Neg_add {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a b : HH0 Q W) : hh0Neg (hh0Add a b) = hh0Add (hh0Neg a) (hh0Neg b) := by
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
  change hh0Mk (FreeMod.neg (FreeMod.add x y)) = hh0Mk (FreeMod.add (FreeMod.neg x) (FreeMod.neg y))
  rw [← fm_neg_one_smul, ← fm_neg_one_smul, ← fm_neg_one_smul, fm_smul_add]

private theorem hh0Neg_zero {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} :
    hh0Neg (hh0Zero : HH0 Q W) = hh0Zero := by
  change hh0Mk (W := W) (FreeMod.neg (FreeMod.zero : Deg0Alg Q k)) = hh0Mk FreeMod.zero
  rw [← fm_neg_one_smul, fm_smul_zero]

private theorem hh0Smul_one {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a : HH0 Q W) : hh0Smul (1 : k) a = a := by
  refine Quot.inductionOn a fun x => ?_
  change hh0Mk (FreeMod.smul (1 : k) x) = hh0Mk x
  rw [fm_one_smul]

private theorem hh0Smul_neg_one {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a : HH0 Q W) : hh0Smul (-1 : k) a = hh0Neg a := by
  refine Quot.inductionOn a fun x => ?_
  change hh0Mk (FreeMod.smul (-1 : k) x) = hh0Mk (FreeMod.neg x)
  rw [fm_neg_one_smul]

private theorem hh0Smul_neg {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (r : k) (a : HH0 Q W) : hh0Smul (-r) a = hh0Neg (hh0Smul r a) := by
  refine Quot.inductionOn a fun x => ?_
  change hh0Mk (FreeMod.smul (-r) x) = hh0Mk (FreeMod.neg (FreeMod.smul r x))
  rw [← fm_neg_one_smul, fm_smul_smul, neg_one_mul]

private theorem hh0Mk_listSum {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (l : List (Deg0Alg Q k)) :
    hh0Mk (W := W) (FreeMod.listSum l) = hh0ListSum (l.map (hh0Mk (W := W))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [FreeMod.listSum, List.map_cons, hh0ListSum]
    change hh0Add (hh0Mk x) (hh0Mk (FreeMod.listSum xs)) = hh0Add (hh0Mk x) (hh0ListSum _)
    rw [ih]

private theorem hh0_iso_jacCocentre {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k) :
    ∃ (f : HH0 Q W → JacCocentre Q W) (g : JacCocentre Q W → HH0 Q W),
      (∀ x : Deg0Alg Q k, f (hh0Mk x) = Quot.mk (JacCocentreRel W) (jacMk x)) ∧
      (∀ a : HH0 Q W, g (f a) = a) ∧
      (∀ b : JacCocentre Q W, f (g b) = b) := by
  have hrel_to_jac : ∀ {x y : Deg0Alg Q k}, HH0Rel W x y →
      JacCocentreRel W (jacMk x) (jacMk y) := by
    intro x y h
    induction h with
    | refl x => exact JacCocentreRel.refl (jacMk x)
    | symm _ ih => exact JacCocentreRel.symm ih
    | trans _ _ ih₁ ih₂ => exact JacCocentreRel.trans ih₁ ih₂
    | add _ _ ih₁ ih₂ => exact JacCocentreRel.add ih₁ ih₂
    | smul r _ ih => exact JacCocentreRel.smul r ih
    | comm x y => exact JacCocentreRel.comm x y
    | imD1 hx =>
      have hj : jacMk (W := W) _ = jacMk (W := W) FreeMod.zero :=
        Quot.sound (by simpa [JacRel, fm_sub_zero] using hx)
      rw [hj]; exact JacCocentreRel.refl _
  let f : HH0 Q W → JacCocentre Q W :=
    Quot.lift (fun x => Quot.mk (JacCocentreRel W) (jacMk x))
      (fun _ _ h => Quot.sound (hrel_to_jac h))
  let g0 : JacAlg Q W → HH0 Q W :=
    Quot.lift (fun x => hh0Mk (W := W) x)
      (fun x y h => by
        have hsub : HH0Rel W (FreeMod.sub x y) FreeMod.zero := HH0Rel.imD1 h
        have hadd := HH0Rel.add hsub (HH0Rel.refl y)
        rw [fm_add_sub_cancel, fm_zero_add] at hadd
        exact Quot.sound hadd)
  let g : JacCocentre Q W → HH0 Q W :=
    Quot.lift g0 (fun a b h => by
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | add _ _ ih₁ ih₂ =>
        change hh0Add (g0 (jacMk _)) (g0 (jacMk _)) = hh0Add (g0 (jacMk _)) (g0 (jacMk _))
        rw [ih₁, ih₂]
      | smul r _ ih =>
        change hh0Smul r (g0 (jacMk _)) = hh0Smul r (g0 (jacMk _))
        rw [ih]
      | comm x y => exact Quot.sound (HH0Rel.comm x y))
  refine ⟨f, g, fun _ => rfl, ?_, ?_⟩
  · intro a; refine Quot.inductionOn a fun _ => rfl
  · intro b; refine Quot.inductionOn b fun j => Quot.inductionOn j fun _ => rfl

private theorem hh0_noncyclic_zero {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (p : Deg0Path Q) (hneq : p.src ≠ p.tgt) :
    hh0Mk (W := W) (FreeMod.single (1 : k) p) = hh0Zero := by
  have hL : d0Mul (d0Idem Q k p.src) (FreeMod.single (1 : k) p) = FreeMod.single (1 : k) p := by
    unfold d0Idem
    rw [d0Mul_single_single]
    have hm : Deg0Path.mul (Deg0Path.nil p.src) p = some p := by
      rw [deg0Path_mul_some_iff]; exact ⟨rfl, rfl, rfl⟩
    rw [hm, mul_one]
  have hR : d0Mul (FreeMod.single (1 : k) p) (d0Idem Q k p.src) = FreeMod.zero := by
    unfold d0Idem
    rw [d0Mul_single_single]
    have hm : Deg0Path.mul p (Deg0Path.nil p.src) = none := by
      unfold Deg0Path.mul; simp [Deg0Path.nil, Ne.symm hneq]
    rw [hm]
  rw [← hL]
  trans hh0Mk (W := W) (d0Mul (FreeMod.single (1 : k) p) (d0Idem Q k p.src))
  · exact Quot.sound (HH0Rel.comm _ _)
  · rw [hR]; rfl

private theorem embedDeg0_inj {Q : Quiver} {k : Type} [CommRing k]
    {x : Deg0Alg Q k} (h : embedDeg0 x = FreeMod.zero) : x = FreeMod.zero := by
  refine fm_ext fun p => ?_
  have hcoeff : FreeMod.coeff (embedDeg0 x) p.toExt = FreeMod.coeff x p := by
    refine Quot.inductionOn x fun l => ?_
    change listCoeff (listFlatMap (fun q : Deg0Path Q => [(1, q.toExt)]) l) p.toExt = listCoeff l p
    induction l with
    | nil => rfl
    | cons t ts ih =>
      simp only [listFlatMap, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, listCoeff_cons, mul_one] at ih ⊢
      rw [ih]
      by_cases hEq : t.2 = p
      · subst hEq; simp
      · have hne : t.2.toExt ≠ p.toExt := fun h' => hEq (deg0Path_toExt_inj h')
        simp [hEq, hne]
  rw [← hcoeff, h, fm_coeff_zero, fm_coeff_zero]

private theorem gDiff_nil_homog1_zero {Q : Quiver} {k : Type} [CommRing k]
    (y : GinzburgAlg Q k) (hy : IsHomog 1 y) :
    gDiff ([] : Potential Q k) y = FreeMod.zero := by
  rcases fm_filter_homog 1 y hy with ⟨l, hl, rfl⟩
  refine fm_ext fun r => ?_
  change listCoeff (listFlatMap (fun p => dArrowsList ([] : Potential Q k) p.src p.arrows p.valid) l) r = 0
  apply listCoeff_eq_zero_of_forall
  intro t ht _
  simp only [listFlatMap, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨p, hp, q, hq, _⟩
  have hpd : p.2.deg = 1 := hl p hp
  have hno_loop : ∀ (u : Fin Q.nV) (es : List (ExtArrow Q)) (hv : validExtArrows Q u es = true),
      (es.map ExtArrow.deg).sum = 1 → dArrowsList ([] : Potential Q k) u es hv = [] := by
    intro u es hv hsum
    induction es generalizing u with
    | nil => rfl
    | cons e rest ih =>
      have hsplit : e.src = u ∧ validExtArrows Q e.tgt rest = true := by
        simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv
      simp only [List.map_cons, List.sum_cons] at hsum
      cases e with
      | orig a =>
        simp only [ExtArrow.deg, zero_add] at hsum
        have htail_nil := ih (ExtArrow.orig a).tgt hsplit.2 hsum
        simp only [dArrowsList, htail_nil, dArrowList, gMulList, listFlatMap, List.flatMap_nil,
          List.filterMap_nil, List.map_nil, List.append_nil, List.flatMap_cons]
      | rev a =>
        simp only [ExtArrow.deg] at hsum
        have hrest0 : (rest.map ExtArrow.deg).sum = 0 := by omega
        have htail_nil : dArrowsList ([] : Potential Q k) (ExtArrow.rev a).tgt rest hsplit.2 = [] := by
          cases hdl : dArrowsList ([] : Potential Q k) (ExtArrow.rev a).tgt rest hsplit.2 with
          | nil => rfl
          | cons hd tl =>
            have hd_deg := (dArrowsList_prop ([] : Potential Q k) (ExtArrow.rev a).tgt rest hsplit.2 hd
              (hdl ▸ List.mem_cons_self)).2.2
            omega
        simp only [dArrowsList, htail_nil, dArrowList, cyclicDerivList, gMulList, listFlatMap,
          List.flatMap_nil, List.filterMap_nil, List.map_nil, List.append_nil, List.flatMap_cons]
      | loop v =>
        simp only [ExtArrow.deg] at hsum
        omega
  have hnil := hno_loop p.2.src p.2.arrows p.2.valid hpd
  rw [hnil] at hq
  cases hq

private theorem d0Mul_coeff_nil {Q : Quiver} {k : Type} [CommRing k]
    (x y : Deg0Alg Q k) (v : Fin Q.nV) :
    FreeMod.coeff (d0Mul x y) (Deg0Path.nil v) =
      FreeMod.coeff x (Deg0Path.nil v) * FreeMod.coeff y (Deg0Path.nil v) := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => ?_
  change listCoeff (listFlatMap (fun p =>
    l₂.filterMap fun y' => (Deg0Path.mul p y'.2).map fun r => (y'.1, r)) l₁) (Deg0Path.nil v) =
    listCoeff l₁ (Deg0Path.nil v) * listCoeff l₂ (Deg0Path.nil v)
  induction l₁ with
  | nil => simp [listFlatMap, listCoeff]
  | cons a as ih =>
    rcases a with ⟨ac, ap⟩
    simp only [listFlatMap, List.flatMap_cons, listCoeff_append, listCoeff_cons, add_mul] at ih ⊢
    rw [ih]
    congr 1
    clear ih as
    by_cases ha : ap = Deg0Path.nil v
    · subst ha
      simp only [↓reduceIte]
      induction l₂ with
      | nil => simp [listCoeff]
      | cons b bs ihb =>
        rcases b with ⟨bc, bp⟩
        simp only [List.filterMap_cons, listCoeff_cons, mul_add]
        by_cases hb : bp = Deg0Path.nil v
        · subst hb
          have hm : Deg0Path.mul (Deg0Path.nil v) (Deg0Path.nil v) = some (Deg0Path.nil v) := by
            rw [deg0Path_mul_some_iff]; exact ⟨rfl, rfl, rfl⟩
          simp only [hm, Option.map_some, List.map_cons, listCoeff_cons, ↓reduceIte, ihb]
        · simp only [hb, ↓reduceIte, mul_zero, zero_add]
          cases hm : Deg0Path.mul (Deg0Path.nil v) bp with
          | none => exact ihb
          | some r =>
            have hrne : r ≠ Deg0Path.nil v := by
              intro hEq; subst hEq
              rcases (deg0Path_mul_some_iff _ _ _).mp hm with ⟨ht, _, harr⟩
              have hb_nil : bp.arrows = [] := by simpa [Deg0Path.nil] using harr.symm
              exact hb (deg0Path_ext ht.symm hb_nil)
            simp only [Option.map_some, List.map_cons, listCoeff_cons, hrne, ↓reduceIte, zero_add]
            exact ihb
    · simp only [ha, ↓reduceIte, zero_mul]
      apply listCoeff_eq_zero_of_forall
      intro t ht heq
      simp only [List.mem_map, List.mem_filterMap] at ht
      rcases ht with ⟨⟨c, s⟩, ⟨b, _, hm⟩, rfl⟩
      cases hmul : Deg0Path.mul ap b.2 with
      | none => simp [hmul] at hm
      | some r =>
        simp only [hmul, Option.map_some, Option.some.injEq] at hm
        cases hm
        dsimp at heq; subst heq
        rcases (deg0Path_mul_some_iff _ _ _).mp hmul with ⟨_, hs, harr⟩
        have ha_nil : ap.arrows = [] := by
          have hnil : ap.arrows ++ b.2.arrows = [] := harr.symm
          exact (List.append_eq_nil_iff.mp hnil).1
        exact ha (deg0Path_ext hs.symm ha_nil)

private theorem hh0_acyclic_iso {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (hacyc : IsAcyclic Q) (hW : W = []) :
    ∃ (Φ : HH0 Q W → (Fin Q.nV → k)) (Ψ : (Fin Q.nV → k) → HH0 Q W),
      (∀ a b : HH0 Q W, Φ (hh0Add a b) = fun v => Φ a v + Φ b v) ∧
      (∀ (r : k) (a : HH0 Q W), Φ (hh0Smul r a) = fun v => r * Φ a v) ∧
      (∀ v w : Fin Q.nV, Φ (hh0Mk (d0Idem Q k v)) w = if v = w then 1 else 0) ∧
      (∀ a : HH0 Q W, Ψ (Φ a) = a) ∧
      (∀ f : Fin Q.nV → k, Φ (Ψ f) = f) := by
  subst hW
  let Φ : HH0 Q ([] : Potential Q k) → (Fin Q.nV → k) :=
    Quot.lift (fun x v => FreeMod.coeff x (Deg0Path.nil v)) (fun x y h => by
      funext v
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | add _ _ ih₁ ih₂ => rw [fm_coeff_add, fm_coeff_add, ih₁, ih₂]
      | smul r _ ih => rw [fm_coeff_smul, fm_coeff_smul, ih]
      | comm x y => rw [d0Mul_coeff_nil, d0Mul_coeff_nil, mul_comm]
      | imD1 hx =>
        rcases hx with ⟨y, hy1, hemb⟩
        rw [gDiff_nil_homog1_zero y hy1] at hemb
        rw [embedDeg0_inj hemb])
  let Ψ : (Fin Q.nV → k) → HH0 Q ([] : Potential Q k) :=
    fun f => hh0ListSum ((List.finRange Q.nV).map fun v =>
      hh0Smul (f v) (hh0Mk (d0Idem Q k v)))
  have hΦ_add : ∀ a b, Φ (hh0Add a b) = fun v => Φ a v + Φ b v := fun a b =>
    Quot.inductionOn a fun x => Quot.inductionOn b fun y => funext fun v => fm_coeff_add x y _
  have hΦ_smul : ∀ r a, Φ (hh0Smul r a) = fun v => r * Φ a v := fun r a =>
    Quot.inductionOn a fun x => funext fun v => fm_coeff_smul r x _
  have hΦ_idem : ∀ v w : Fin Q.nV, Φ (hh0Mk (d0Idem Q k v)) w = if v = w then 1 else 0 := by
    intro v w
    change FreeMod.coeff (FreeMod.single (1 : k) (Deg0Path.nil v)) (Deg0Path.nil w) = _
    rw [fm_coeff_single]
    by_cases h : v = w
    · subst h; simp
    · have hne : Deg0Path.nil v ≠ Deg0Path.nil w := fun hEq => h (congrArg Deg0Path.src hEq)
      simp [h, hne]
  have hΨ_add : ∀ f g : Fin Q.nV → k, Ψ (fun v => f v + g v) = hh0Add (Ψ f) (Ψ g) := by
    intro f g
    have aux : ∀ l : List (Fin Q.nV),
        hh0ListSum (l.map fun v => hh0Smul (f v + g v) (hh0Mk (W := []) (d0Idem Q k v))) =
        hh0Add (hh0ListSum (l.map fun v => hh0Smul (f v) (hh0Mk (W := []) (d0Idem Q k v))))
               (hh0ListSum (l.map fun v => hh0Smul (g v) (hh0Mk (W := []) (d0Idem Q k v)))) := by
      intro l; induction l with
      | nil => exact (hh0Zero_add _).symm
      | cons v vs ih =>
        simp only [List.map_cons, hh0ListSum, ih]
        have hsm : hh0Smul (f v + g v) (hh0Mk (W := []) (d0Idem Q k v)) =
            hh0Add (hh0Smul (f v) (hh0Mk (W := []) (d0Idem Q k v)))
                   (hh0Smul (g v) (hh0Mk (W := []) (d0Idem Q k v))) := by
          change hh0Mk (FreeMod.smul (f v + g v) _) = hh0Mk (FreeMod.add _ _)
          rw [fm_add_smul]
        rw [hsm]
        simp only [hh0Add_assoc]
        congr 1
        rw [← hh0Add_assoc, hh0Add_comm (hh0Smul (g v) _), hh0Add_assoc]
    exact aux (List.finRange Q.nV)
  have hΨ_smul : ∀ (r : k) (f : Fin Q.nV → k), Ψ (fun v => r * f v) = hh0Smul r (Ψ f) := by
    intro r f
    have aux : ∀ l : List (Fin Q.nV),
        hh0ListSum (l.map fun v => hh0Smul (r * f v) (hh0Mk (W := []) (d0Idem Q k v))) =
        hh0Smul r (hh0ListSum (l.map fun v => hh0Smul (f v) (hh0Mk (W := []) (d0Idem Q k v)))) := by
      intro l; induction l with
      | nil =>
        change hh0Zero = hh0Mk (FreeMod.smul r FreeMod.zero)
        rw [fm_smul_zero]; rfl
      | cons v vs ih =>
        simp only [List.map_cons, hh0ListSum, ih]
        have hsm1 : hh0Smul (r * f v) (hh0Mk (W := []) (d0Idem Q k v)) =
            hh0Smul r (hh0Smul (f v) (hh0Mk (W := []) (d0Idem Q k v))) := by
          change hh0Mk (FreeMod.smul (r * f v) _) = hh0Mk (FreeMod.smul r (FreeMod.smul (f v) _))
          rw [fm_smul_smul]
        have hsm_add : ∀ a b : HH0 Q ([] : Potential Q k),
            hh0Smul r (hh0Add a b) = hh0Add (hh0Smul r a) (hh0Smul r b) := fun a b =>
          Quot.inductionOn a fun x => Quot.inductionOn b fun y => by
            change hh0Mk (FreeMod.smul r (FreeMod.add x y)) = hh0Mk (FreeMod.add _ _)
            rw [fm_smul_add]
        rw [hsm1, ← hsm_add]
    exact aux (List.finRange Q.nV)
  have hΨ_zero : Ψ (fun _ => 0) = hh0Zero := by
    have aux : ∀ l : List (Fin Q.nV),
        hh0ListSum (l.map fun v => hh0Smul (0 : k) (hh0Mk (W := []) (d0Idem Q k v))) = hh0Zero := by
      intro l; induction l with
      | nil => rfl
      | cons v vs ih =>
        simp only [List.map_cons, hh0ListSum, ih]
        have h0 : hh0Smul (0 : k) (hh0Mk (W := []) (d0Idem Q k v)) = hh0Zero := by
          change hh0Mk (FreeMod.smul (0 : k) _) = hh0Mk FreeMod.zero
          rw [fm_zero_smul]
        rw [h0, hh0Zero_add]
    exact aux (List.finRange Q.nV)
  have hΨ_basis : ∀ u : Fin Q.nV, Ψ (fun w => if u = w then 1 else 0) = hh0Mk (d0Idem Q k u) := by
    intro u
    have aux : ∀ l : List (Fin Q.nV), l.Nodup →
        hh0ListSum (l.map fun v => hh0Smul (if u = v then (1 : k) else 0) (hh0Mk (W := []) (d0Idem Q k v))) =
          if u ∈ l then hh0Mk (d0Idem Q k u) else hh0Zero := by
      intro l hnd
      induction l with
      | nil => simp [hh0ListSum]
      | cons v vs ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.map_cons, hh0ListSum, ih hnd.2]
        by_cases h : u = v
        · subst h
          simp only [↓reduceIte, hnd.1, List.mem_cons_self, hh0Smul_one, hh0Add_zero]
        · have h0 : hh0Smul (0 : k) (hh0Mk (W := []) (d0Idem Q k v)) = hh0Zero := by
            change hh0Mk (FreeMod.smul (0 : k) _) = hh0Mk FreeMod.zero
            rw [fm_zero_smul]
          simp only [h, ↓reduceIte, h0, hh0Zero_add, List.mem_cons, false_or]
    dsimp only [Ψ]
    rw [aux (List.finRange Q.nV) (List.nodup_finRange Q.nV)]
    simp [List.mem_finRange]
  refine ⟨Φ, Ψ, hΦ_add, hΦ_smul, hΦ_idem, ?_, ?_⟩
  · intro a
    refine Quot.inductionOn a fun x => ?_
    refine fm_induction (fun x => Ψ (Φ (hh0Mk (W := []) x)) = hh0Mk (W := []) x) ?_ ?_ ?_ ?_ x
    · exact hΨ_zero
    · intro p
      by_cases harr : p.arrows = []
      · have hp : p = Deg0Path.nil p.src := deg0Path_ext rfl harr
        rw [hp]
        have hEq : Φ (hh0Mk (W := []) (FreeMod.single (1 : k) (Deg0Path.nil p.src))) =
            fun w => if p.src = w then 1 else 0 := funext fun w => hΦ_idem p.src w
        rw [hEq, hΨ_basis p.src]; rfl
      · have hneq : p.src ≠ p.tgt := fun heq => harr (hacyc p heq.symm)
        have hzero : hh0Mk (W := []) (FreeMod.single (1 : k) p) = hh0Zero :=
          hh0_noncyclic_zero [] p hneq
        rw [hzero]; exact hΨ_zero
    · intro r z ih
      change Ψ (Φ (hh0Smul r (hh0Mk z))) = hh0Smul r (hh0Mk z)
      rw [hΦ_smul, hΨ_smul, ih]
    · intro z₁ z₂ ih₁ ih₂
      change Ψ (Φ (hh0Add (hh0Mk z₁) (hh0Mk z₂))) = hh0Add (hh0Mk z₁) (hh0Mk z₂)
      rw [hΦ_add, hΨ_add, ih₁, ih₂]
  · intro f
    funext w
    have aux : ∀ l : List (Fin Q.nV), l.Nodup →
        Φ (hh0ListSum (l.map fun v => hh0Smul (f v) (hh0Mk (W := []) (d0Idem Q k v)))) w =
          if w ∈ l then f w else 0 := by
      intro l hnd
      induction l with
      | nil => rfl
      | cons v vs ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.map_cons, hh0ListSum]
        rw [hΦ_add]
        dsimp only
        rw [ih hnd.2]
        have hsm := congrFun (hΦ_smul (f v) (hh0Mk (W := []) (d0Idem Q k v))) w
        rw [hsm, hΦ_idem]
        by_cases h : v = w
        · subst h; simp [hnd.1]
        · simp [h, eq_comm (a := w) (b := v)]
    rw [aux (List.finRange Q.nV) (List.nodup_finRange Q.nV)]
    simp [List.mem_finRange]

/-! ### Section 4: Part 3 (Chern Character on `ProjRep` and `PerfComplex`) -/

private theorem hh0_listSum_swap {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    {α β : Type} (la : List α) (lb : List β) (F : α → β → HH0 Q W) :
    hh0ListSum (la.map fun a => hh0ListSum (lb.map fun b => F a b)) =
    hh0ListSum (lb.map fun b => hh0ListSum (la.map fun a => F a b)) := by
  induction la with
  | nil =>
    simp only [List.map_nil, hh0ListSum]
    symm
    induction lb with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, hh0ListSum, ih, hh0Zero_add]
  | cons a as iha =>
    simp only [List.map_cons, hh0ListSum, iha]
    clear iha
    induction lb with
    | nil => exact hh0Zero_add _
    | cons b bs ihb =>
      simp only [List.map_cons, hh0ListSum]
      rw [hh0Add_assoc, ← hh0Add_assoc (hh0ListSum (bs.map fun b => F a b)),
        hh0Add_comm (hh0ListSum (bs.map fun b => F a b)), hh0Add_assoc, ← ihb, ← hh0Add_assoc]

private theorem chernProj_iso {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (P₁ P₂ : ProjRep Q k) (h : ProjIso P₁ P₂) :
    chernProj W P₁ = chernProj W P₂ := by
  rcases h with ⟨U, V, hUV, hVU⟩
  unfold chernProj
  rw [← hUV, ← hVU]
  simp only [matMul, hh0Mk_listSum, List.map_map]
  have h1 : (List.finRange P₁.r).map ((hh0Mk (W := W)) ∘ fun i =>
      FreeMod.listSum ((List.finRange P₂.r).map fun j => d0Mul (U i j) (V j i))) =
    (List.finRange P₁.r).map (fun i =>
      hh0ListSum ((List.finRange P₂.r).map fun j => hh0Mk (W := W) (d0Mul (U i j) (V j i)))) := by
    refine List.map_congr_left fun i _ => ?_
    dsimp [Function.comp_def]
    rw [hh0Mk_listSum, List.map_map]
    rfl
  have h2 : (List.finRange P₂.r).map ((hh0Mk (W := W)) ∘ fun j =>
      FreeMod.listSum ((List.finRange P₁.r).map fun i => d0Mul (V j i) (U i j))) =
    (List.finRange P₂.r).map (fun j =>
      hh0ListSum ((List.finRange P₁.r).map fun i => hh0Mk (W := W) (d0Mul (V j i) (U i j)))) := by
    refine List.map_congr_left fun j _ => ?_
    dsimp [Function.comp_def]
    rw [hh0Mk_listSum, List.map_map]
    rfl
  rw [h1, h2]
  have hcomm : ∀ (i : Fin P₁.r) (j : Fin P₂.r),
      hh0Mk (W := W) (d0Mul (U i j) (V j i)) = hh0Mk (W := W) (d0Mul (V j i) (U i j)) :=
    fun i j => Quot.sound (HH0Rel.comm (U i j) (V j i))
  trans hh0ListSum ((List.finRange P₁.r).map fun i =>
      hh0ListSum ((List.finRange P₂.r).map fun j => hh0Mk (W := W) (d0Mul (V j i) (U i j))))
  · congr 1; refine List.map_congr_left fun i _ => ?_
    congr 1; refine List.map_congr_left fun j _ => hcomm i j
  · exact hh0_listSum_swap (List.finRange P₁.r) (List.finRange P₂.r)
      (fun i j => hh0Mk (W := W) (d0Mul (V j i) (U i j)))

private theorem chernProj_directSum {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (P₁ P₂ : ProjRep Q k) :
    chernProj W (P₁.directSum P₂) = hh0Add (chernProj W P₁) (chernProj W P₂) := by
  unfold chernProj
  have hfin_split : List.finRange (P₁.r + P₂.r) =
      (List.finRange P₁.r).map (fun m => ⟨m.val, Nat.lt_add_right P₂.r m.isLt⟩) ++
      (List.finRange P₂.r).map (fun m => ⟨P₁.r + m.val, Nat.add_lt_add_left m.isLt P₁.r⟩) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.getElem_finRange]
      by_cases hidx : idx < P₁.r
      · rw [List.getElem_append_left (by simp [hidx])]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
        ext; dsimp; omega
  dsimp only [ProjRep.directSum]
  rw [hfin_split, List.map_append, fm_listSum_append]
  change hh0Add (hh0Mk _) (hh0Mk _) = hh0Add (hh0Mk _) (hh0Mk _)
  congr 1
  · congr 1; congr 1
    rw [List.map_map]
    refine List.map_congr_left fun m _ => ?_
    simp [m.isLt]
  · congr 1; congr 1
    rw [List.map_map]
    refine List.map_congr_left fun m _ => ?_
    have hge : ¬ (P₁.r + m.val < P₁.r) := by omega
    simp [hge]

private theorem chernPerf_append {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (C₁ C₂ : PerfComplex Q k) :
    chernPerf W (C₁ ++ C₂) = hh0Add (chernPerf W C₁) (chernPerf W C₂) := by
  induction C₁ with
  | nil => exact (hh0Zero_add _).symm
  | cons hd tl ih =>
    rcases hd with ⟨n, P⟩
    simp only [List.cons_append, chernPerf, ih, hh0Add_assoc]

private theorem chernPerf_shift {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (C : PerfComplex Q k) :
    chernPerf W C.shift = hh0Neg (chernPerf W C) := by
  induction C with
  | nil => exact hh0Neg_zero.symm
  | cons hd tl ih =>
    rcases hd with ⟨n, P⟩
    change chernPerf W ((n + 1, P) :: PerfComplex.shift tl) = hh0Neg (chernPerf W ((n, P) :: tl))
    simp only [chernPerf, hh0Neg_add, kSign_succ, hh0Smul_neg, ih]

private theorem chernProj_vertexProj {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (v : Fin Q.nV) :
    chernProj W (vertexProj Q k v) = hh0Mk (d0Idem Q k v) := by
  unfold chernProj vertexProj
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, FreeMod.listSum,
    fm_add_zero]

private theorem chernPerf_vertexSimpleRes {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (v : Fin Q.nV) :
    chernPerf W (vertexSimpleRes Q k v) =
      hh0Sub
        (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none))
        (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none)) := by
  unfold vertexSimpleRes
  rw [chernPerf_append, chernPerf_append, chernPerf_append]
  have h0 : chernPerf W [(0, vertexProj Q k v)] = hh0Mk (d0Idem Q k v) := by
    simp [chernPerf, kSign_zero, chernProj_vertexProj, hh0Smul_one, hh0Add_zero]
  have h3 : chernPerf W [(3, vertexProj Q k v)] = hh0Neg (hh0Mk (d0Idem Q k v)) := by
    have hk3 : kSign k 3 = -1 := rfl
    simp [chernPerf, hk3, chernProj_vertexProj, hh0Smul_neg_one, hh0Add_zero]
  have h1 : chernPerf W ((List.finRange Q.nA).filterMap fun a =>
      if Q.src a = v then some (1, vertexProj Q k (Q.tgt a)) else none) =
    hh0Neg (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
      if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none)) := by
    have hk1 : kSign k 1 = -1 := rfl
    have aux : ∀ l : List (Fin Q.nA),
        chernPerf W (l.filterMap fun a =>
          if Q.src a = v then some (1, vertexProj Q k (Q.tgt a)) else none) =
        hh0Neg (hh0ListSum (l.filterMap fun a =>
          if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none)) := by
      intro l; induction l with
      | nil => exact hh0Neg_zero.symm
      | cons a as ih =>
        simp only [List.filterMap_cons]
        by_cases h : Q.src a = v
        · simp only [h, ↓reduceIte, chernPerf, hk1, chernProj_vertexProj, hh0Smul_neg_one,
            hh0ListSum, hh0Neg_add, ih]
        · simp only [h, ↓reduceIte]; exact ih
    exact aux (List.finRange Q.nA)
  have h2 : chernPerf W ((List.finRange Q.nA).filterMap fun a =>
      if Q.tgt a = v then some (2, vertexProj Q k (Q.src a)) else none) =
    hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
      if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none) := by
    have hk2 : kSign k 2 = 1 := rfl
    have aux : ∀ l : List (Fin Q.nA),
        chernPerf W (l.filterMap fun a =>
          if Q.tgt a = v then some (2, vertexProj Q k (Q.src a)) else none) =
        hh0ListSum (l.filterMap fun a =>
          if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none) := by
      intro l; induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filterMap_cons]
        by_cases h : Q.tgt a = v
        · simp only [h, ↓reduceIte, chernPerf, hk2, chernProj_vertexProj, hh0Smul_one,
            hh0ListSum, ih]
        · simp only [h, ↓reduceIte]; exact ih
    exact aux (List.finRange Q.nA)
  rw [h0, h1, h2, h3]
  unfold hh0Sub
  -- Cancel [e_v] and -[e_v]
  let A := hh0Mk (W := W) (d0Idem Q k v)
  let B := hh0Neg (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
      if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none))
  let C := hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
      if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none)
  change hh0Add (hh0Add (hh0Add A B) C) (hh0Neg A) = hh0Add C B
  rw [hh0Add_comm (hh0Add (hh0Add A B) C) (hh0Neg A), ← hh0Add_assoc, ← hh0Add_assoc,
    hh0Add_comm (hh0Neg A) A, hh0Add_neg_self, hh0Zero_add, hh0Add_comm]

private theorem chernPerf_vertexSimpleRes_symm {Q : Quiver} {k : Type} [CommRing k]
    (W : Potential Q k) (v : Fin Q.nV)
    (hsym : ∀ u : Fin Q.nV,
      ((List.finRange Q.nA).filter fun a => Q.src a == u && Q.tgt a == v).length =
      ((List.finRange Q.nA).filter fun a => Q.src a == v && Q.tgt a == u).length) :
    chernPerf W (vertexSimpleRes Q k v) = hh0Zero := by
  rw [chernPerf_vertexSimpleRes]
  -- Group both filterMap sums by vertex u : Fin Q.nV
  have hgroup : ∀ (P : Fin Q.nA → Bool) (F : Fin Q.nA → Fin Q.nV),
      hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
        if P a = true then some (hh0Mk (W := W) (d0Idem Q k (F a))) else none) =
      hh0ListSum ((List.finRange Q.nV).map fun u =>
        hh0Smul (((List.finRange Q.nA).filter fun a => F a == u && P a).length : k)
                (hh0Mk (W := W) (d0Idem Q k u))) := by
    intro P F
    have aux : ∀ (la : List (Fin Q.nA)),
        hh0ListSum (la.filterMap fun a =>
          if P a = true then some (hh0Mk (W := W) (d0Idem Q k (F a))) else none) =
        hh0ListSum ((List.finRange Q.nV).map fun u =>
          hh0Smul ((la.filter fun a => F a == u && P a).length : k)
                  (hh0Mk (W := W) (d0Idem Q k u))) := by
      intro la
      induction la with
      | nil =>
        simp only [List.filterMap_nil, hh0ListSum, List.filter_nil, List.length_nil, Nat.cast_zero]
        symm
        induction (List.finRange Q.nV) with
        | nil => rfl
        | cons u us ihu =>
          simp only [List.map_cons, hh0ListSum, ihu]
          have h0 : hh0Smul (0 : k) (hh0Mk (W := W) (d0Idem Q k u)) = hh0Zero := by
            change hh0Mk (FreeMod.smul (0 : k) _) = hh0Mk FreeMod.zero
            rw [fm_zero_smul]
          rw [h0, hh0Zero_add]
      | cons a as iha =>
        simp only [List.filterMap_cons]
        by_cases hP : P a = true
        · simp only [hP, ↓reduceIte, hh0ListSum, iha]
          have hstep : ∀ (lu : List (Fin Q.nV)), lu.Nodup →
              hh0ListSum (lu.map fun u =>
                hh0Smul (((a :: as).filter fun b => F b == u && P b).length : k)
                        (hh0Mk (W := W) (d0Idem Q k u))) =
              hh0Add
                (if F a ∈ lu then hh0Mk (W := W) (d0Idem Q k (F a)) else hh0Zero)
                (hh0ListSum (lu.map fun u =>
                  hh0Smul ((as.filter fun b => F b == u && P b).length : k)
                          (hh0Mk (W := W) (d0Idem Q k u)))) := by
            intro lu hnd
            induction lu with
            | nil => simp [hh0ListSum, hh0Zero_add]
            | cons u us ihu =>
              simp only [List.nodup_cons] at hnd
              simp only [List.map_cons, hh0ListSum]
              rw [ihu hnd.2]
              simp only [List.filter_cons, hP, Bool.and_true]
              by_cases hF : F a = u
              · subst hF
                simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, Nat.cast_succ,
                  hnd.1, List.mem_cons_self, hh0Zero_add]
                have hadd1 : hh0Smul ((((as.filter fun b => F b == F a && P b).length : k)) + 1)
                    (hh0Mk (W := W) (d0Idem Q k (F a))) =
                    hh0Add (hh0Mk (W := W) (d0Idem Q k (F a)))
                      (hh0Smul ((as.filter fun b => F b == F a && P b).length : k)
                        (hh0Mk (W := W) (d0Idem Q k (F a)))) := by
                  change hh0Mk (FreeMod.smul (_ + 1) _) = hh0Mk (FreeMod.add _ _)
                  rw [fm_add_smul, fm_one_smul, fm_add_comm]
                rw [hadd1, hh0Add_assoc]
              · simp only [beq_eq_false_iff_ne.mpr hF, Bool.false_eq_true, ↓reduceIte,
                  List.mem_cons, hF, false_or]
                rw [← hh0Add_assoc, hh0Add_comm (hh0Smul _ _), hh0Add_assoc]
          rw [hstep (List.finRange Q.nV) (List.nodup_finRange Q.nV)]
          simp [List.mem_finRange]
        · have hP' : P a = false := Bool.eq_false_iff.mpr hP
          simp only [hP', Bool.false_eq_true, ↓reduceIte]
          rw [iha]
          congr 1; refine List.map_congr_left fun u _ => ?_
          simp [hP']
    exact aux (List.finRange Q.nA)
  have h1 : hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
        if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none) =
      hh0ListSum ((List.finRange Q.nV).map fun u =>
        hh0Smul (((List.finRange Q.nA).filter fun a => Q.src a == u && Q.tgt a == v).length : k)
                (hh0Mk (W := W) (d0Idem Q k u))) := by
    have heq := hgroup (fun a => Q.tgt a == v) Q.src
    simpa [beq_iff_eq] using heq
  have h2 : hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
        if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none) =
      hh0ListSum ((List.finRange Q.nV).map fun u =>
        hh0Smul (((List.finRange Q.nA).filter fun a => Q.src a == v && Q.tgt a == u).length : k)
                (hh0Mk (W := W) (d0Idem Q k u))) := by
    have heq := hgroup (fun a => Q.src a == v) Q.tgt
    simpa [beq_iff_eq, Bool.and_comm] using heq
  rw [h1, h2]
  have hsame :
      ((List.finRange Q.nV).map fun u =>
        hh0Smul (((List.finRange Q.nA).filter fun a => Q.src a == u && Q.tgt a == v).length : k)
                (hh0Mk (W := W) (d0Idem Q k u))) =
      ((List.finRange Q.nV).map fun u =>
        hh0Smul (((List.finRange Q.nA).filter fun a => Q.src a == v && Q.tgt a == u).length : k)
                (hh0Mk (W := W) (d0Idem Q k u))) :=
    List.map_congr_left fun u _ => by rw [hsym u]
  rw [hsame, hh0Sub_self]

/-! ### Section 5: Part 4 (Concrete Witnesses over `ℤ`) -/

private theorem quiverA2_acyclic : IsAcyclic quiverA2 := by
  intro p hcl
  cases ha : p.arrows with
  | nil => rfl
  | cons a rest =>
    have hv := p.valid
    rw [ha] at hv
    simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at hv
    cases rest with
    | nil =>
      simp only [Deg0Path.tgt, ha, deg0ArrowsTgt] at hcl
      have hs : p.src = ⟨0, by decide⟩ := hv.1.symm
      have ht : quiverA2.tgt a = ⟨1, by decide⟩ := rfl
      rw [hs, ht] at hcl
      exact absurd (congrArg Fin.val hcl) (by decide)
    | cons b rest2 =>
      have hv2 := hv.2
      simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at hv2
      have h1 : quiverA2.src b = ⟨0, by decide⟩ := rfl
      have h2 : quiverA2.tgt a = ⟨1, by decide⟩ := rfl
      rw [h1, h2] at hv2
      exact absurd (congrArg Fin.val hv2.1) (by decide)

private theorem part4_A2 :
    let v0A2 : Fin quiverA2.nV := ⟨0, by decide⟩
    let v1A2 : Fin quiverA2.nV := ⟨1, by decide⟩
    let W0 : Potential quiverA2 ℤ := []
    hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) ≠ hh0Zero ∧
    hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2) ≠ hh0Zero ∧
    hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) ≠ hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2) ∧
    chernPerf W0 (vertexSimpleRes quiverA2 ℤ v0A2) =
      hh0Neg (hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2)) ∧
    chernPerf W0 (vertexSimpleRes quiverA2 ℤ v0A2) ≠ hh0Zero ∧
    chernPerf W0 (vertexSimpleRes quiverA2 ℤ v1A2) =
      hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) ∧
    chernPerf W0 (vertexSimpleRes quiverA2 ℤ v1A2) ≠ hh0Zero := by
  intro v0A2 v1A2 W0
  rcases hh0_acyclic_iso (k := ℤ) W0 quiverA2_acyclic rfl with ⟨Φ, _, hΦ_add, hΦ_smul, hΦ_idem, _, _⟩
  have hΦ0 : Φ hh0Zero = fun _ => 0 := by
    have h := hΦ_smul (0 : ℤ) hh0Zero
    have hz : hh0Smul (0 : ℤ) (hh0Zero : HH0 quiverA2 W0) = hh0Zero := by
      change hh0Mk (FreeMod.smul (0 : ℤ) FreeMod.zero) = hh0Mk FreeMod.zero
      rw [fm_smul_zero]
    rw [hz] at h
    funext w; simpa using congrFun h w
  have he0_ne : hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) ≠ hh0Zero := by
    intro h
    have hval := congrFun (congrArg Φ h) v0A2
    rw [hΦ_idem, hΦ0] at hval
    simp at hval
  have he1_ne : hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2) ≠ hh0Zero := by
    intro h
    have hval := congrFun (congrArg Φ h) v1A2
    rw [hΦ_idem, hΦ0] at hval
    simp at hval
  have he0_ne_e1 : hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) ≠
      hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2) := by
    intro h
    have hval := congrFun (congrArg Φ h) v0A2
    rw [hΦ_idem, hΦ_idem] at hval
    have hne : v1A2 ≠ v0A2 := by decide
    simp [hne] at hval
  have hS0 : chernPerf W0 (vertexSimpleRes quiverA2 ℤ v0A2) =
      hh0Neg (hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2)) := by
    rw [chernPerf_vertexSimpleRes]
    have h1 : ((List.finRange quiverA2.nA).filterMap fun a =>
        if quiverA2.tgt a = v0A2 then some (hh0Mk (W := W0) (d0Idem quiverA2 ℤ (quiverA2.src a)))
        else none) = [] := by
      have hne : quiverA2.tgt ⟨0, by decide⟩ ≠ v0A2 := by decide
      change (([⟨0, by decide⟩] : List (Fin quiverA2.nA)).filterMap fun a => _) = []
      simp [hne]
    have h2 : ((List.finRange quiverA2.nA).filterMap fun a =>
        if quiverA2.src a = v0A2 then some (hh0Mk (W := W0) (d0Idem quiverA2 ℤ (quiverA2.tgt a)))
        else none) = [hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2)] := by
      have heq : quiverA2.src ⟨0, by decide⟩ = v0A2 := rfl
      have htgt : quiverA2.tgt ⟨0, by decide⟩ = v1A2 := rfl
      change (([⟨0, by decide⟩] : List (Fin quiverA2.nA)).filterMap fun a => _) = _
      simp [heq, htgt]
    rw [h1, h2]
    dsimp only [hh0ListSum, hh0Sub]
    rw [hh0Add_zero, hh0Zero_add]
  have hS0_ne : chernPerf W0 (vertexSimpleRes quiverA2 ℤ v0A2) ≠ hh0Zero := by
    rw [hS0]
    intro h
    have hsm : hh0Neg (hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2)) =
        hh0Smul (-1 : ℤ) (hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2)) :=
      (hh0Smul_neg_one _).symm
    rw [hsm] at h
    have hval := congrFun (congrArg Φ h) v1A2
    rw [hΦ_smul] at hval
    dsimp only at hval
    rw [hΦ_idem, hΦ0] at hval
    simp at hval
  have hS1 : chernPerf W0 (vertexSimpleRes quiverA2 ℤ v1A2) =
      hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) := by
    rw [chernPerf_vertexSimpleRes]
    have h1 : ((List.finRange quiverA2.nA).filterMap fun a =>
        if quiverA2.tgt a = v1A2 then some (hh0Mk (W := W0) (d0Idem quiverA2 ℤ (quiverA2.src a)))
        else none) = [hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2)] := by
      have heq : quiverA2.tgt ⟨0, by decide⟩ = v1A2 := rfl
      have hsrc : quiverA2.src ⟨0, by decide⟩ = v0A2 := rfl
      change (([⟨0, by decide⟩] : List (Fin quiverA2.nA)).filterMap fun a => _) = _
      simp [heq, hsrc]
    have h2 : ((List.finRange quiverA2.nA).filterMap fun a =>
        if quiverA2.src a = v1A2 then some (hh0Mk (W := W0) (d0Idem quiverA2 ℤ (quiverA2.tgt a)))
        else none) = [] := by
      have hne : quiverA2.src ⟨0, by decide⟩ ≠ v1A2 := by decide
      change (([⟨0, by decide⟩] : List (Fin quiverA2.nA)).filterMap fun a => _) = []
      simp [hne]
    rw [h1, h2]
    dsimp only [hh0ListSum, hh0Sub]
    rw [hh0Add_zero, hh0Neg_zero, hh0Add_zero]
  have hS1_ne : chernPerf W0 (vertexSimpleRes quiverA2 ℤ v1A2) ≠ hh0Zero := by
    rw [hS1]; exact he0_ne
  exact ⟨he0_ne, he1_ne, he0_ne_e1, hS0, hS0_ne, hS1, hS1_ne⟩

private theorem part4_C3 :
    let v0 : Fin quiverThreeLoop.nV := ⟨0, by decide⟩
    let ax : Fin quiverThreeLoop.nA := ⟨0, by decide⟩
    let ay : Fin quiverThreeLoop.nA := ⟨1, by decide⟩
    let az : Fin quiverThreeLoop.nA := ⟨2, by decide⟩
    let p (a : Fin quiverThreeLoop.nA) : GinzburgAlg quiverThreeLoop ℤ :=
      FreeMod.single 1 (ExtPath.ofArrow (.orig a))
    let ps (a : Fin quiverThreeLoop.nA) : GinzburgAlg quiverThreeLoop ℤ :=
      FreeMod.single 1 (ExtPath.ofArrow (.rev a))
    gDiff potentialC3 (ps ax) = FreeMod.sub (gMul (p ay) (p az)) (gMul (p az) (p ay)) ∧
    gDiff potentialC3 (ps ay) = FreeMod.sub (gMul (p az) (p ax)) (gMul (p ax) (p az)) ∧
    gDiff potentialC3 (ps az) = FreeMod.sub (gMul (p ax) (p ay)) (gMul (p ay) (p ax)) ∧
    chernProj potentialC3 (vertexProj quiverThreeLoop ℤ v0) =
      hh0Mk (W := potentialC3) (d0Idem quiverThreeLoop ℤ v0) ∧
    chernPerf potentialC3 (vertexSimpleRes quiverThreeLoop ℤ v0) = hh0Zero := by
  intro v0 ax ay az p ps
  have hmul_orig : ∀ a b : Fin quiverThreeLoop.nA,
      gMul (p a) (p b) = FreeMod.single (1 : ℤ)
        ⟨v0, [.orig a, .orig b], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, quiverThreeLoop, v0]⟩ := fun a b => by
    dsimp [p]
    rw [gMul_single_single]
    have hm : ExtPath.mul (ExtPath.ofArrow (.orig a)) (ExtPath.ofArrow (.orig b)) =
        some ⟨v0, [.orig a, .orig b], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, quiverThreeLoop, v0]⟩ := by
      rw [extPath_mul_some_iff]; exact ⟨rfl, rfl, rfl⟩
    rw [hm, mul_one]
  have hdx : gDiff potentialC3 (ps ax) = FreeMod.sub (gMul (p ay) (p az)) (gMul (p az) (p ay)) := by
    rw [hmul_orig ay az, hmul_orig az ay]
    dsimp [ps]
    rw [gDiff_single_ofArrow]
    have hlist : dArrowList potentialC3 (.rev ax) =
        [(1, ⟨v0, [.orig ay, .orig az], by decide⟩),
         (-1, ⟨v0, [.orig az, .orig ay], by decide⟩)] := by decide
    rw [hlist]
    refine fm_ext fun r => ?_
    rw [fm_coeff_ofList, fm_coeff_sub, fm_coeff_single, fm_coeff_single]
    simp only [listCoeff_cons, listCoeff_nil, add_zero, sub_eq_add_neg]
    split_ifs <;> omega
  have hdy : gDiff potentialC3 (ps ay) = FreeMod.sub (gMul (p az) (p ax)) (gMul (p ax) (p az)) := by
    rw [hmul_orig az ax, hmul_orig ax az]
    dsimp [ps]
    rw [gDiff_single_ofArrow]
    have hlist : dArrowList potentialC3 (.rev ay) =
        [(1, ⟨v0, [.orig az, .orig ax], by decide⟩),
         (-1, ⟨v0, [.orig ax, .orig az], by decide⟩)] := by decide
    rw [hlist]
    refine fm_ext fun r => ?_
    rw [fm_coeff_ofList, fm_coeff_sub, fm_coeff_single, fm_coeff_single]
    simp only [listCoeff_cons, listCoeff_nil, add_zero, sub_eq_add_neg]
    split_ifs <;> omega
  have hdz : gDiff potentialC3 (ps az) = FreeMod.sub (gMul (p ax) (p ay)) (gMul (p ay) (p ax)) := by
    rw [hmul_orig ax ay, hmul_orig ay ax]
    dsimp [ps]
    rw [gDiff_single_ofArrow]
    have hlist : dArrowList potentialC3 (.rev az) =
        [(1, ⟨v0, [.orig ax, .orig ay], by decide⟩),
         (-1, ⟨v0, [.orig ay, .orig ax], by decide⟩)] := by decide
    rw [hlist]
    refine fm_ext fun r => ?_
    rw [fm_coeff_ofList, fm_coeff_sub, fm_coeff_single, fm_coeff_single]
    simp only [listCoeff_cons, listCoeff_nil, add_zero, sub_eq_add_neg]
    split_ifs <;> omega
  have hP0 : chernProj potentialC3 (vertexProj quiverThreeLoop ℤ v0) =
      hh0Mk (W := potentialC3) (d0Idem quiverThreeLoop ℤ v0) :=
    chernProj_vertexProj potentialC3 v0
  have hS0 : chernPerf potentialC3 (vertexSimpleRes quiverThreeLoop ℤ v0) = hh0Zero :=
    chernPerf_vertexSimpleRes_symm potentialC3 v0 fun u => by
      have hu : u = v0 := by ext; have := u.isLt; dsimp [quiverThreeLoop] at this; dsimp [v0]; omega
      subst hu; rfl
  exact ⟨hdx, hdy, hdz, hP0, hS0⟩

/-! ### Section 6: Final Assembly (`OMA.solution`) -/

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_299032.main := by
  open OMA.S_mo_299032 in
  refine ⟨?_, ?_, ?_, OMA.part4_A2, OMA.part4_C3⟩
  · intro Q k _ W
    exact ⟨OMA.gMul_assoc,
      fun x => ⟨OMA.gMul_gOne_left x, OMA.gMul_gOne_right x⟩,
      OMA.gMul_gIdem,
      OMA.gDiff_add W,
      OMA.gDiff_smul W,
      OMA.gDiff_gMul W,
      OMA.gDiff_homog W,
      OMA.gDiff_homog_zero W,
      OMA.gDiff_gDiff W⟩
  · intro Q k _ W
    exact ⟨OMA.hh0_iso_jacCocentre W,
      OMA.hh0_noncyclic_zero W,
      fun p q _ _ => Quot.sound (OMA.S_mo_299032.HH0Rel.comm _ _),
      OMA.hh0_acyclic_iso W⟩
  · intro Q k _ W
    exact ⟨OMA.chernProj_iso W,
      OMA.chernProj_directSum W,
      OMA.chernPerf_append W,
      OMA.chernPerf_shift W,
      OMA.chernProj_vertexProj W,
      OMA.chernPerf_vertexSimpleRes W,
      OMA.chernPerf_vertexSimpleRes_symm W⟩
