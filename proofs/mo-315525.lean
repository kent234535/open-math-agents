import OMAStatements.S_mo_315525

/-!
# Proof of MathOverflow 315525:
# Monoidal structure on left dg-modules over a brace algebra

Standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`), zero `sorry`/`admit`.
All helper definitions and lemmas are `private` inside `OMA.P_mo_315525`.
-/

namespace OMA.P_mo_315525

open OMA.S_mo_315525

/-! ## Section 1: Core Algebra of `F2Span` -/

private theorem span_add_assoc {α : Type} (x y z : F2Span α) :
    F2Span.add (F2Span.add x y) z = F2Span.add x (F2Span.add y z) :=
  (F2Span.toVec α).add_assoc x y z

private theorem span_add_comm {α : Type} (x y : F2Span α) :
    F2Span.add x y = F2Span.add y x :=
  (F2Span.toVec α).add_comm x y

private theorem span_zero_add {α : Type} (x : F2Span α) :
    F2Span.add F2Span.zero x = x :=
  (F2Span.toVec α).zero_add x

private theorem span_add_zero {α : Type} (x : F2Span α) :
    F2Span.add x F2Span.zero = x :=
  (span_add_comm x F2Span.zero).trans (span_zero_add x)

private theorem span_add_self {α : Type} (x : F2Span α) :
    F2Span.add x x = F2Span.zero :=
  (F2Span.toVec α).add_self x

private theorem span_add_eq_zero_iff {α : Type} (x y : F2Span α) :
    F2Span.add x y = F2Span.zero ↔ x = y := by
  constructor
  · intro h
    calc x = F2Span.add x F2Span.zero := (span_add_zero x).symm
      _ = F2Span.add x (F2Span.add y y) := by rw [span_add_self]
      _ = F2Span.add (F2Span.add x y) y := (span_add_assoc x y y).symm
      _ = F2Span.add F2Span.zero y := by rw [h]
      _ = y := span_zero_add y
  · intro h; rw [h]; exact span_add_self y

private theorem span_swap4 {α : Type} (a b c d : F2Span α) :
    F2Span.add (F2Span.add a b) (F2Span.add c d) =
    F2Span.add (F2Span.add a c) (F2Span.add b d) := by
  rw [span_add_assoc, ← span_add_assoc b c d, span_add_comm b c,
    span_add_assoc c b d, ← span_add_assoc]

private theorem span_ind {α : Type} {P : F2Span α → Prop}
    (x : F2Span α)
    (h0 : P F2Span.zero)
    (hs : ∀ a, P (F2Span.single a))
    (ha : ∀ u v, P u → P v → P (F2Span.add u v)) :
    P x := by
  induction x using Quot.ind with | _ e =>
  induction e with
  | zero => exact h0
  | single a => exact hs a
  | add e₁ e₂ ih₁ ih₂ => exact ha (Quot.mk _ e₁) (Quot.mk _ e₂) ih₁ ih₂

private theorem bind_zero {α β : Type} (f : α → F2Span β) :
    F2Span.bind F2Span.zero f = F2Span.zero := rfl

private theorem bind_single {α β : Type} (a : α) (f : α → F2Span β) :
    F2Span.bind (F2Span.single a) f = f a := rfl

private theorem bind_add {α β : Type} (x y : F2Span α) (f : α → F2Span β) :
    F2Span.bind (F2Span.add x y) f = F2Span.add (F2Span.bind x f) (F2Span.bind y f) :=
  (F2Span.lift (F2Span.toVec β) f).map_add x y

private theorem bind_congr {α β : Type} (s : F2Span α) {f g : α → F2Span β}
    (h : ∀ a, f a = g a) : F2Span.bind s f = F2Span.bind s g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem bind_zero_fn {α β : Type} (s : F2Span α) :
    F2Span.bind s (fun _ => (F2Span.zero : F2Span β)) = F2Span.zero := by
  refine span_ind (P := fun s => F2Span.bind s (fun _ => (F2Span.zero : F2Span β)) = F2Span.zero) s rfl (fun _ => rfl) (fun x y ihx ihy => ?_)
  rw [bind_add, ihx, ihy, span_zero_add]

private theorem bind_add_fn {α β : Type} (s : F2Span α) (f g : α → F2Span β) :
    F2Span.bind s (fun a => F2Span.add (f a) (g a)) =
    F2Span.add (F2Span.bind s f) (F2Span.bind s g) := by
  refine span_ind (P := fun s => F2Span.bind s (fun a => F2Span.add (f a) (g a)) = F2Span.add (F2Span.bind s f) (F2Span.bind s g)) s (span_zero_add F2Span.zero).symm (fun _ => rfl) (fun x y ihx ihy => ?_)
  rw [bind_add, ihx, ihy, bind_add, bind_add, span_swap4]

private theorem bind_assoc {α β γ : Type} (s : F2Span α)
    (f : α → F2Span β) (g : β → F2Span γ) :
    F2Span.bind (F2Span.bind s f) g = F2Span.bind s (fun a => F2Span.bind (f a) g) := by
  refine span_ind (P := fun s => F2Span.bind (F2Span.bind s f) g = F2Span.bind s (fun a => F2Span.bind (f a) g)) s rfl (fun _ => rfl) (fun x y ihx ihy => ?_)
  rw [bind_add, bind_add, ihx, ihy, bind_add]

private theorem bind_swap {α β γ : Type} (u : F2Span α) (v : F2Span β)
    (F : α → β → F2Span γ) :
    F2Span.bind u (fun x => F2Span.bind v (fun y => F x y)) =
    F2Span.bind v (fun y => F2Span.bind u (fun x => F x y)) := by
  refine span_ind (P := fun u => F2Span.bind u (fun x => F2Span.bind v (fun y => F x y)) = F2Span.bind v (fun y => F2Span.bind u (fun x => F x y))) u ?_ (fun _ => rfl) (fun x y ihx ihy => ?_)
  · rw [bind_zero]; exact (bind_zero_fn v).symm
  · rw [bind_add, ihx, ihy, ← bind_add_fn]
    exact bind_congr v (fun b => (bind_add x y _).symm)

private theorem sumList_nil {α : Type} : F2Span.sumList ([] : List (F2Span α)) = F2Span.zero := rfl

private theorem sumList_cons {α : Type} (x : F2Span α) (xs : List (F2Span α)) :
    F2Span.sumList (x :: xs) = F2Span.add x (F2Span.sumList xs) := rfl

private theorem sumList_append {α : Type} (l₁ l₂ : List (F2Span α)) :
    F2Span.sumList (l₁ ++ l₂) = F2Span.add (F2Span.sumList l₁) (F2Span.sumList l₂) := by
  induction l₁ with
  | nil => exact (span_zero_add _).symm
  | cons x xs ih =>
    simp only [List.cons_append, sumList_cons, ih, span_add_assoc]

private theorem sumList_map_zero {α β : Type} (l : List α) :
    F2Span.sumList (l.map fun _ => (F2Span.zero : F2Span β)) = F2Span.zero := by
  induction l with
  | nil => rfl
  | cons _ xs ih => rw [List.map_cons, sumList_cons, ih, span_zero_add]

private theorem sumList_map_add {α β : Type} (l : List α) (f g : α → F2Span β) :
    F2Span.sumList (l.map fun a => F2Span.add (f a) (g a)) =
    F2Span.add (F2Span.sumList (l.map f)) (F2Span.sumList (l.map g)) := by
  induction l with
  | nil => exact (span_zero_add F2Span.zero).symm
  | cons x xs ih =>
    rw [List.map_cons, sumList_cons, ih, List.map_cons, List.map_cons,
      sumList_cons, sumList_cons, span_swap4]

private theorem sumList_bind {α β : Type} (l : List (F2Span α)) (f : α → F2Span β) :
    F2Span.bind (F2Span.sumList l) f = F2Span.sumList (l.map fun s => F2Span.bind s f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [sumList_cons, bind_add, ih, List.map_cons, sumList_cons]

private theorem bind_sumList {α β γ : Type} (s : F2Span α) (l : List β)
    (f : α → β → F2Span γ) :
    F2Span.bind s (fun a => F2Span.sumList (l.map (f a))) =
    F2Span.sumList (l.map fun b => F2Span.bind s (fun a => f a b)) := by
  induction l with
  | nil => exact bind_zero_fn s
  | cons b bs ih =>
    simp only [List.map_cons, sumList_cons]
    rw [bind_add_fn, ih]

private theorem sumList_map_congr {α β : Type} (l : List α) {f g : α → F2Span β}
    (h : ∀ a, a ∈ l → f a = g a) :
    F2Span.sumList (l.map f) = F2Span.sumList (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.map_cons, sumList_cons, sumList_cons,
      h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private theorem sumList_bind_map {α β γ : Type} (l : List α) (g : α → F2Span β) (f : β → F2Span γ) :
    F2Span.bind (F2Span.sumList (l.map g)) f = F2Span.sumList (l.map fun a => F2Span.bind (g a) f) := by
  rw [sumList_bind, List.map_map]; rfl

private theorem sumList_map_zero_of {α β : Type} (l : List α) {f : α → F2Span β}
    (h : ∀ a ∈ l, f a = F2Span.zero) :
    F2Span.sumList (l.map f) = F2Span.zero := by
  rw [sumList_map_congr l h, sumList_map_zero]

/-- $\mathbb{F}_2$ as `Bool` with `xor`. -/
private def boolVec : F2Vec Bool where
  zero := false
  add := xor
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_self := fun a => by cases a <;> rfl

/-- Coordinate functional extracting the $\mathbb{F}_2$-coefficient of a basis element `a`. -/
private def coeff {α : Type} [DecidableEq α] (a : α) : F2Lin (F2Span.toVec α) boolVec :=
  F2Span.lift boolVec (fun b => decide (b = a))

/-! ## Section 2: `DGAlg` Span Lemmas & Bar Internal Differential -/

private theorem dOnList_dOnList {α : Type} (A : DGAlg α) (xs : List α) :
    F2Span.bind (A.dOnList xs) A.dOnList = F2Span.zero := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold DGAlg.dOnList
    rw [bind_add, bind_assoc, bind_assoc]
    simp only [bind_single]
    have h1 : F2Span.bind (A.d a) (fun a' => A.dOnList (a' :: xs)) =
        F2Span.bind (A.d a) (fun a' =>
          F2Span.bind (A.dOnList xs) (fun xs' => F2Span.single (a' :: xs'))) := by
      have heq : (fun a' => A.dOnList (a' :: xs)) =
          (fun a' => F2Span.add (F2Span.bind (A.d a') (fun a'' => F2Span.single (a'' :: xs)))
            (F2Span.bind (A.dOnList xs) (fun xs' => F2Span.single (a' :: xs')))) := rfl
      rw [heq, bind_add_fn]
      have hsq : F2Span.bind (A.d a) (fun a' =>
          F2Span.bind (A.d a') (fun a'' => F2Span.single (a'' :: xs))) = F2Span.zero := by
        rw [← bind_assoc, A.d_sq a, bind_zero]
      rw [hsq, span_zero_add]
    have h2 : F2Span.bind (A.dOnList xs) (fun xs' => A.dOnList (a :: xs')) =
        F2Span.bind (A.dOnList xs) (fun xs' =>
          F2Span.bind (A.d a) (fun a' => F2Span.single (a' :: xs'))) := by
      have heq : (fun xs' => A.dOnList (a :: xs')) =
          (fun xs' => F2Span.add (F2Span.bind (A.d a) (fun a' => F2Span.single (a' :: xs')))
            (F2Span.bind (A.dOnList xs') (fun xs'' => F2Span.single (a :: xs'')))) := rfl
      rw [heq, bind_add_fn]
      have hsq : F2Span.bind (A.dOnList xs) (fun xs' =>
          F2Span.bind (A.dOnList xs') (fun xs'' => F2Span.single (a :: xs''))) = F2Span.zero := by
        rw [← bind_assoc, ih, bind_zero]
      rw [hsq, span_add_zero]
    rw [h1, h2, bind_swap, span_add_self]

private theorem mulOnList_mulOnList {α : Type} (A : DGAlg α) (xs : List α) :
    F2Span.bind (A.mulOnList xs) A.mulOnList = F2Span.zero := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b ys =>
      have hstep : A.mulOnList (a :: b :: ys) =
          F2Span.add (F2Span.bind (A.mul a b) (fun ab => F2Span.single (ab :: ys)))
                     (F2Span.bind (A.mulOnList (b :: ys)) (fun r => F2Span.single (a :: r))) := rfl
      rw [hstep, bind_add, bind_assoc, bind_assoc]
      simp only [bind_single]
      cases ys with
      | nil =>
        have h1 : F2Span.bind (A.mul a b) (fun ab => A.mulOnList [ab]) = F2Span.zero :=
          bind_zero_fn _
        rw [h1, show A.mulOnList [b] = F2Span.zero from rfl, bind_zero, span_zero_add]
      | cons c zs =>
        have h1 : F2Span.bind (A.mul a b) (fun ab => A.mulOnList (ab :: c :: zs)) =
            F2Span.add
              (F2Span.bind (A.mul a b) (fun ab =>
                F2Span.bind (A.mul ab c) (fun abc => F2Span.single (abc :: zs))))
              (F2Span.bind (A.mul a b) (fun ab =>
                F2Span.bind (A.mulOnList (c :: zs)) (fun r => F2Span.single (ab :: r)))) :=
          bind_add_fn _ _ _
        have hstep_b : A.mulOnList (b :: c :: zs) =
            F2Span.add (F2Span.bind (A.mul b c) (fun bc => F2Span.single (bc :: zs)))
                       (F2Span.bind (A.mulOnList (c :: zs)) (fun r => F2Span.single (b :: r))) := rfl
        have h2 : F2Span.bind (A.mulOnList (b :: c :: zs)) (fun r => A.mulOnList (a :: r)) =
            F2Span.add
              (F2Span.bind (A.mul b c) (fun bc => A.mulOnList (a :: bc :: zs)))
              (F2Span.bind (A.mulOnList (c :: zs)) (fun r => A.mulOnList (a :: b :: r))) := by
          rw [hstep_b, bind_add, bind_assoc, bind_assoc]; simp only [bind_single]
        have h2a : F2Span.bind (A.mul b c) (fun bc => A.mulOnList (a :: bc :: zs)) =
            F2Span.add
              (F2Span.bind (A.mul b c) (fun bc =>
                F2Span.bind (A.mul a bc) (fun abc => F2Span.single (abc :: zs))))
              (F2Span.bind (A.mul b c) (fun bc =>
                F2Span.bind (A.mulOnList (bc :: zs)) (fun r => F2Span.single (a :: r)))) :=
          bind_add_fn _ _ _
        have h2b : F2Span.bind (A.mulOnList (c :: zs)) (fun r => A.mulOnList (a :: b :: r)) =
            F2Span.add
              (F2Span.bind (A.mulOnList (c :: zs)) (fun r =>
                F2Span.bind (A.mul a b) (fun ab => F2Span.single (ab :: r))))
              (F2Span.bind (A.mulOnList (c :: zs)) (fun r =>
                F2Span.bind (A.mulOnList (b :: r)) (fun r' => F2Span.single (a :: r')))) :=
          bind_add_fn _ _ _
        have hassoc : F2Span.bind (A.mul a b) (fun ab =>
              F2Span.bind (A.mul ab c) (fun abc => F2Span.single (abc :: zs))) =
            F2Span.bind (A.mul b c) (fun bc =>
              F2Span.bind (A.mul a bc) (fun abc => F2Span.single (abc :: zs))) := by
          rw [← bind_assoc, ← bind_assoc, A.mul_assoc a b c]
        have htail : F2Span.add
            (F2Span.bind (A.mul b c) (fun bc =>
              F2Span.bind (A.mulOnList (bc :: zs)) (fun r => F2Span.single (a :: r))))
            (F2Span.bind (A.mulOnList (c :: zs)) (fun r =>
              F2Span.bind (A.mulOnList (b :: r)) (fun r' => F2Span.single (a :: r')))) =
            F2Span.zero := by
          have hcomp : F2Span.bind (A.mulOnList (b :: c :: zs))
              (fun r => F2Span.bind (A.mulOnList r) (fun r' => F2Span.single (a :: r'))) =
              F2Span.zero := by
            rw [← bind_assoc, ih, bind_zero]
          rw [hstep_b, bind_add, bind_assoc, bind_assoc] at hcomp
          simp only [bind_single] at hcomp
          exact hcomp
        rw [h1, h2, h2a, h2b, hassoc, bind_swap (A.mul a b) (A.mulOnList (c :: zs))]
        have hcancel : ∀ X Y T1 T2 : F2Span (List α),
            F2Span.add (F2Span.add X Y) (F2Span.add (F2Span.add X T1) (F2Span.add Y T2)) =
            F2Span.add T1 T2 := by
          intro X Y T1 T2
          rw [span_swap4 X Y (F2Span.add X T1) (F2Span.add Y T2)]
          rw [← span_add_assoc X X T1, span_add_self, span_zero_add]
          rw [← span_add_assoc Y Y T2, span_add_self, span_zero_add]
        rw [hcancel]
        exact htail

private theorem d_mul_comm_onList {α : Type} (A : DGAlg α) (xs : List α) :
    F2Span.add (F2Span.bind (A.dOnList xs) A.mulOnList)
               (F2Span.bind (A.mulOnList xs) A.dOnList) = F2Span.zero := by
  induction xs with
  | nil => exact span_zero_add F2Span.zero
  | cons a rest ih =>
    cases rest with
    | nil =>
      have h1 : F2Span.bind (A.dOnList [a]) A.mulOnList = F2Span.zero := by
        have hd1 : A.dOnList [a] = F2Span.bind (A.d a) (fun a' => F2Span.single [a']) := by
          change F2Span.add _ (F2Span.bind F2Span.zero _) = _
          rw [bind_zero, span_add_zero]
        rw [hd1, bind_assoc]; simp only [bind_single]; exact bind_zero_fn _
      rw [h1]; exact span_zero_add F2Span.zero
    | cons b ys =>
      have hd_step : ∀ (x : α) (l : List α), A.dOnList (x :: l) =
          F2Span.add (F2Span.bind (A.d x) (fun x' => F2Span.single (x' :: l)))
                     (F2Span.bind (A.dOnList l) (fun l' => F2Span.single (x :: l'))) :=
        fun _ _ => rfl
      have hm_step : ∀ (x y : α) (l : List α), A.mulOnList (x :: y :: l) =
          F2Span.add (F2Span.bind (A.mul x y) (fun xy => F2Span.single (xy :: l)))
                     (F2Span.bind (A.mulOnList (y :: l)) (fun r => F2Span.single (x :: r))) :=
        fun _ _ _ => rfl
      have hd_exp : A.dOnList (a :: b :: ys) =
          F2Span.add
            (F2Span.bind (A.d a) (fun a' => F2Span.single (a' :: b :: ys)))
            (F2Span.add
              (F2Span.bind (A.d b) (fun b' => F2Span.single (a :: b' :: ys)))
              (F2Span.bind (A.dOnList ys) (fun ys' => F2Span.single (a :: b :: ys')))) := by
        rw [hd_step a (b :: ys), hd_step b ys, bind_add, bind_assoc, bind_assoc]
        simp only [bind_single]
      have hdm : F2Span.bind (A.dOnList (a :: b :: ys)) A.mulOnList =
          F2Span.add
            (F2Span.add
              (F2Span.bind (A.d a) (fun a' => F2Span.bind (A.mul a' b) (fun ab => F2Span.single (ab :: ys))))
              (F2Span.bind (A.d a) (fun a' => F2Span.bind (A.mulOnList (b :: ys)) (fun r => F2Span.single (a' :: r)))))
            (F2Span.add
              (F2Span.add
                (F2Span.bind (A.d b) (fun b' => F2Span.bind (A.mul a b') (fun ab => F2Span.single (ab :: ys))))
                (F2Span.bind (A.d b) (fun b' => F2Span.bind (A.mulOnList (b' :: ys)) (fun r => F2Span.single (a :: r)))))
              (F2Span.add
                (F2Span.bind (A.dOnList ys) (fun ys' => F2Span.bind (A.mul a b) (fun ab => F2Span.single (ab :: ys'))))
                (F2Span.bind (A.dOnList ys) (fun ys' => F2Span.bind (A.mulOnList (b :: ys')) (fun r => F2Span.single (a :: r)))))) := by
        rw [hd_exp, bind_add, bind_add, bind_assoc, bind_assoc, bind_assoc]
        simp only [bind_single]
        have f1 : (fun a' => A.mulOnList (a' :: b :: ys)) =
            (fun a' => F2Span.add (F2Span.bind (A.mul a' b) (fun ab => F2Span.single (ab :: ys)))
                       (F2Span.bind (A.mulOnList (b :: ys)) (fun r => F2Span.single (a' :: r)))) := rfl
        have f2 : (fun b' => A.mulOnList (a :: b' :: ys)) =
            (fun b' => F2Span.add (F2Span.bind (A.mul a b') (fun ab => F2Span.single (ab :: ys)))
                       (F2Span.bind (A.mulOnList (b' :: ys)) (fun r => F2Span.single (a :: r)))) := rfl
        have f3 : (fun ys' => A.mulOnList (a :: b :: ys')) =
            (fun ys' => F2Span.add (F2Span.bind (A.mul a b) (fun ab => F2Span.single (ab :: ys')))
                       (F2Span.bind (A.mulOnList (b :: ys')) (fun r => F2Span.single (a :: r)))) := rfl
        rw [f1, f2, f3, bind_add_fn, bind_add_fn, bind_add_fn]
      have hmd : F2Span.bind (A.mulOnList (a :: b :: ys)) A.dOnList =
          F2Span.add
            (F2Span.add
              (F2Span.bind (A.mul a b) (fun ab => F2Span.bind (A.d ab) (fun ab' => F2Span.single (ab' :: ys))))
              (F2Span.bind (A.mul a b) (fun ab => F2Span.bind (A.dOnList ys) (fun ys' => F2Span.single (ab :: ys')))))
            (F2Span.add
              (F2Span.bind (A.mulOnList (b :: ys)) (fun r => F2Span.bind (A.d a) (fun a' => F2Span.single (a' :: r))))
              (F2Span.bind (A.mulOnList (b :: ys)) (fun r => F2Span.bind (A.dOnList r) (fun r' => F2Span.single (a :: r'))))) := by
        rw [hm_step a b ys, bind_add, bind_assoc, bind_assoc]
        simp only [bind_single]
        have g1 : (fun ab => A.dOnList (ab :: ys)) =
            (fun ab => F2Span.add (F2Span.bind (A.d ab) (fun ab' => F2Span.single (ab' :: ys)))
                       (F2Span.bind (A.dOnList ys) (fun ys' => F2Span.single (ab :: ys')))) := rfl
        have g2 : (fun r => A.dOnList (a :: r)) =
            (fun r => F2Span.add (F2Span.bind (A.d a) (fun a' => F2Span.single (a' :: r)))
                       (F2Span.bind (A.dOnList r) (fun r' => F2Span.single (a :: r')))) := rfl
        rw [g1, g2, bind_add_fn, bind_add_fn]
      have hleib : F2Span.bind (A.mul a b) (fun ab => F2Span.bind (A.d ab) (fun ab' => F2Span.single (ab' :: ys))) =
          F2Span.add
            (F2Span.bind (A.d a) (fun a' => F2Span.bind (A.mul a' b) (fun ab => F2Span.single (ab :: ys))))
            (F2Span.bind (A.d b) (fun b' => F2Span.bind (A.mul a b') (fun ab => F2Span.single (ab :: ys)))) := by
        rw [← bind_assoc, A.leibniz a b, bind_add, bind_assoc, bind_assoc]
      have htail : F2Span.add
          (F2Span.add
            (F2Span.bind (A.d b) (fun b' => F2Span.bind (A.mulOnList (b' :: ys)) (fun r => F2Span.single (a :: r))))
            (F2Span.bind (A.dOnList ys) (fun ys' => F2Span.bind (A.mulOnList (b :: ys')) (fun r => F2Span.single (a :: r)))))
          (F2Span.bind (A.mulOnList (b :: ys)) (fun r => F2Span.bind (A.dOnList r) (fun r' => F2Span.single (a :: r')))) =
          F2Span.zero := by
        have hcomp : F2Span.bind
            (F2Span.add (F2Span.bind (A.dOnList (b :: ys)) A.mulOnList)
                        (F2Span.bind (A.mulOnList (b :: ys)) A.dOnList))
            (fun r' => F2Span.single (a :: r')) = F2Span.zero := by
          rw [ih, bind_zero]
        rw [bind_add, bind_assoc, bind_assoc, hd_step b ys, bind_add, bind_assoc, bind_assoc] at hcomp
        simp only [bind_single] at hcomp
        exact hcomp
      rw [hdm, hmd, hleib]
      rw [bind_swap (A.mul a b) (A.dOnList ys) (fun ab ys' => F2Span.single (ab :: ys'))]
      rw [bind_swap (A.mulOnList (b :: ys)) (A.d a) (fun r a' => F2Span.single (a' :: r))]
      have halg : ∀ L1 L2 P1 P2 T1 T2 T3 : F2Span (List α),
          F2Span.add (F2Span.add (F2Span.add L1 P1) (F2Span.add (F2Span.add L2 T1) (F2Span.add P2 T2)))
            (F2Span.add (F2Span.add (F2Span.add L1 L2) P2) (F2Span.add P1 T3)) =
          F2Span.add (F2Span.add T1 T2) T3 := by
        intro L1 L2 P1 P2 T1 T2 T3
        have r1 : F2Span.add (F2Span.add L1 P1) (F2Span.add (F2Span.add L2 T1) (F2Span.add P2 T2)) =
            F2Span.add (F2Span.add (F2Span.add L1 L2) (F2Span.add P1 P2)) (F2Span.add T1 T2) := by
          rw [span_swap4 L2 T1 P2 T2, ← span_add_assoc (F2Span.add L1 P1), span_swap4 L1 P1 L2 P2]
        have r2 : F2Span.add (F2Span.add (F2Span.add L1 L2) P2) (F2Span.add P1 T3) =
            F2Span.add (F2Span.add (F2Span.add L1 L2) (F2Span.add P1 P2)) T3 := by
          rw [span_add_assoc (F2Span.add L1 L2) P2, ← span_add_assoc P2 P1 T3,
            span_add_comm P2 P1, ← span_add_assoc (F2Span.add L1 L2)]
        rw [r1, r2, span_swap4, span_add_self, span_zero_add]
      rw [halg]
      exact htail

private theorem barIntDiff_sq {α : Type} (A : DGAlg α) (xs : List α) :
    F2Span.bind (A.barIntDiff xs) A.barIntDiff = F2Span.zero := by
  unfold DGAlg.barIntDiff
  rw [bind_add, bind_add_fn, bind_add_fn, dOnList_dOnList, mulOnList_mulOnList,
    span_zero_add, span_add_zero]
  exact d_mul_comm_onList A xs

/-! ## Section 3: List Split Combinatorial Identities -/

private theorem listSplits_reassoc {α β : Type} (xs : List α)
    (F : List α → List α → List α → F2Span β) :
    F2Span.sumList ((listSplits xs).map fun p =>
      F2Span.sumList ((listSplits p.1).map fun q => F q.1 q.2 p.2)) =
    F2Span.sumList ((listSplits xs).map fun p =>
      F2Span.sumList ((listSplits p.2).map fun q => F p.1 q.1 q.2)) := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons,
      List.map_nil, sumList_nil, span_add_zero]
    rw [sumList_map_add, ih (fun u v w => F (a :: u) v w), span_add_assoc]

private theorem dOnList_splits {α β : Type} (A : DGAlg α) (xs : List α)
    (F : List α → List α → F2Span β) :
    F2Span.add
      (F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (A.dOnList p.1) (fun u' => F u' p.2)))
      (F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (A.dOnList p.2) (fun v' => F p.1 v'))) =
    F2Span.bind (A.dOnList xs) (fun xs' =>
      F2Span.sumList ((listSplits xs').map fun p => F p.1 p.2)) := by
  induction xs generalizing F with
  | nil =>
    simp only [listSplits, List.map_cons, List.map_nil, DGAlg.dOnList, bind_zero,
      sumList_cons, sumList_nil, span_zero_add]
  | cons a xs ih =>
    have hd_step : ∀ (x : α) (l : List α), A.dOnList (x :: l) =
        F2Span.add (F2Span.bind (A.d x) (fun x' => F2Span.single (x' :: l)))
                   (F2Span.bind (A.dOnList l) (fun l' => F2Span.single (x :: l'))) :=
      fun _ _ => rfl
    simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
    have hnil : F2Span.bind (A.dOnList []) (fun u' => F u' (a :: xs)) = F2Span.zero := rfl
    rw [hnil, span_zero_add]
    have hL1 : F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (A.dOnList (a :: p.1)) (fun u' => F u' p.2)) =
        F2Span.add
          (F2Span.sumList ((listSplits xs).map fun p =>
            F2Span.bind (A.d a) (fun a' => F (a' :: p.1) p.2)))
          (F2Span.sumList ((listSplits xs).map fun p =>
            F2Span.bind (A.dOnList p.1) (fun u' => F (a :: u') p.2))) := by
      have hc : ∀ p : List α × List α,
          F2Span.bind (A.dOnList (a :: p.1)) (fun u' => F u' p.2) =
          F2Span.add (F2Span.bind (A.d a) (fun a' => F (a' :: p.1) p.2))
            (F2Span.bind (A.dOnList p.1) (fun u' => F (a :: u') p.2)) := by
        intro p; rw [hd_step, bind_add, bind_assoc, bind_assoc]; simp only [bind_single]
      rw [sumList_map_congr _ (fun p _ => hc p), sumList_map_add]
    have hL2 : F2Span.bind (A.dOnList (a :: xs)) (fun v' => F [] v') =
        F2Span.add (F2Span.bind (A.d a) (fun a' => F [] (a' :: xs)))
          (F2Span.bind (A.dOnList xs) (fun xs' => F [] (a :: xs'))) := by
      rw [hd_step, bind_add, bind_assoc, bind_assoc]; simp only [bind_single]
    have hR : F2Span.bind (A.dOnList (a :: xs))
          (fun xs' => F2Span.sumList ((listSplits xs').map fun p => F p.1 p.2)) =
        F2Span.add
          (F2Span.add
            (F2Span.bind (A.d a) (fun a' => F [] (a' :: xs)))
            (F2Span.sumList ((listSplits xs).map fun p =>
              F2Span.bind (A.d a) (fun a' => F (a' :: p.1) p.2))))
          (F2Span.add
            (F2Span.bind (A.dOnList xs) (fun xs' => F [] (a :: xs')))
            (F2Span.bind (A.dOnList xs) (fun xs' =>
              F2Span.sumList ((listSplits xs').map fun p => F (a :: p.1) p.2)))) := by
      rw [hd_step, bind_add, bind_assoc, bind_assoc]
      simp only [bind_single, listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
      rw [bind_add_fn, bind_add_fn, bind_sumList]
    rw [hL1, hL2, hR, ← ih (fun u v => F (a :: u) v)]
    have halg : ∀ S1 S2 S3 S4 S5 : F2Span β,
        F2Span.add (F2Span.add S1 S2) (F2Span.add (F2Span.add S3 S4) S5) =
        F2Span.add (F2Span.add S3 S1) (F2Span.add S4 (F2Span.add S2 S5)) := by
      intro S1 S2 S3 S4 S5
      rw [span_swap4 S1 S2 (F2Span.add S3 S4) S5, ← span_add_assoc S1 S3 S4,
        span_add_comm S1 S3, span_add_assoc]
    exact halg _ _ _ _ _

private theorem mulOnList_splits {α β : Type} (A : DGAlg α) (xs : List α)
    (F : List α → List α → F2Span β) :
    F2Span.add
      (F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (A.mulOnList p.1) (fun u' => F u' p.2)))
      (F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (A.mulOnList p.2) (fun v' => F p.1 v'))) =
    F2Span.bind (A.mulOnList xs) (fun xs' =>
      F2Span.sumList ((listSplits xs').map fun p => F p.1 p.2)) := by
  induction xs generalizing F with
  | nil =>
    simp only [listSplits, List.map_cons, List.map_nil, DGAlg.mulOnList, bind_zero,
      sumList_cons, sumList_nil, span_zero_add]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [listSplits, List.map_cons, List.map_nil,
        DGAlg.mulOnList, bind_zero, sumList_cons, sumList_nil, span_zero_add]
    | cons b ys =>
      have hm_step : ∀ (x y : α) (l : List α), A.mulOnList (x :: y :: l) =
          F2Span.add (F2Span.bind (A.mul x y) (fun xy => F2Span.single (xy :: l)))
                     (F2Span.bind (A.mulOnList (y :: l)) (fun r => F2Span.single (x :: r))) :=
        fun _ _ _ => rfl
      have hL1 : F2Span.sumList ((listSplits (a :: b :: ys)).map fun p =>
          F2Span.bind (A.mulOnList p.1) (fun u' => F u' p.2)) =
          F2Span.add
            (F2Span.sumList ((listSplits ys).map fun p =>
              F2Span.bind (A.mul a b) (fun ab => F (ab :: p.1) p.2)))
            (F2Span.sumList ((listSplits (b :: ys)).map fun p =>
              F2Span.bind (A.mulOnList p.1) (fun u' => F (a :: u') p.2))) := by
        simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
        have h0 : F2Span.bind (A.mulOnList []) (fun u' => F u' (a :: b :: ys)) = F2Span.zero := rfl
        have h1 : F2Span.bind (A.mulOnList [a]) (fun u' => F u' (b :: ys)) = F2Span.zero := rfl
        have h2 : F2Span.bind (A.mulOnList []) (fun u' => F (a :: u') (b :: ys)) = F2Span.zero := rfl
        rw [h0, h1, h2, span_zero_add, span_zero_add, span_zero_add]
        have hc : ∀ p : List α × List α,
            F2Span.bind (A.mulOnList (a :: b :: p.1)) (fun u' => F u' p.2) =
            F2Span.add (F2Span.bind (A.mul a b) (fun ab => F (ab :: p.1) p.2))
              (F2Span.bind (A.mulOnList (b :: p.1)) (fun r => F (a :: r) p.2)) := by
          intro p; rw [hm_step, bind_add, bind_assoc, bind_assoc]; simp only [bind_single]
        rw [sumList_map_congr _ (fun p _ => hc p), sumList_map_add]
      have hL2 : F2Span.sumList ((listSplits (a :: b :: ys)).map fun p =>
          F2Span.bind (A.mulOnList p.2) (fun v' => F p.1 v')) =
          F2Span.add
            (F2Span.add
              (F2Span.bind (A.mul a b) (fun ab => F [] (ab :: ys)))
              (F2Span.bind (A.mulOnList (b :: ys)) (fun r => F [] (a :: r))))
            (F2Span.sumList ((listSplits (b :: ys)).map fun p =>
              F2Span.bind (A.mulOnList p.2) (fun v' => F (a :: p.1) v'))) := by
        simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
        have h0 : F2Span.bind (A.mulOnList (a :: b :: ys)) (fun v' => F [] v') =
            F2Span.add (F2Span.bind (A.mul a b) (fun ab => F [] (ab :: ys)))
              (F2Span.bind (A.mulOnList (b :: ys)) (fun r => F [] (a :: r))) := by
          rw [hm_step, bind_add, bind_assoc, bind_assoc]; simp only [bind_single]
        rw [h0]
      have hR : F2Span.bind (A.mulOnList (a :: b :: ys))
            (fun xs' => F2Span.sumList ((listSplits xs').map fun p => F p.1 p.2)) =
          F2Span.add
            (F2Span.add
              (F2Span.bind (A.mul a b) (fun ab => F [] (ab :: ys)))
              (F2Span.sumList ((listSplits ys).map fun p =>
                F2Span.bind (A.mul a b) (fun ab => F (ab :: p.1) p.2))))
            (F2Span.add
              (F2Span.bind (A.mulOnList (b :: ys)) (fun r => F [] (a :: r)))
              (F2Span.bind (A.mulOnList (b :: ys)) (fun r =>
                F2Span.sumList ((listSplits r).map fun p => F (a :: p.1) p.2)))) := by
        rw [hm_step, bind_add, bind_assoc, bind_assoc]
        simp only [bind_single, listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
        rw [bind_add_fn, bind_add_fn, bind_sumList]
      rw [hL1, hL2, hR, ← ih (fun u v => F (a :: u) v)]
      have halg : ∀ S1 S2 S3 S4 S5 : F2Span β,
          F2Span.add (F2Span.add S1 S2) (F2Span.add (F2Span.add S3 S4) S5) =
          F2Span.add (F2Span.add S3 S1) (F2Span.add S4 (F2Span.add S2 S5)) := by
        intro S1 S2 S3 S4 S5
        rw [span_swap4 S1 S2 (F2Span.add S3 S4) S5, ← span_add_assoc S1 S3 S4,
          span_add_comm S1 S3, span_add_assoc]
      exact halg _ _ _ _ _

private theorem barIntDiff_splits {α β : Type} (A : DGAlg α) (xs : List α)
    (F : List α → List α → F2Span β) :
    F2Span.add
      (F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (A.barIntDiff p.1) (fun u' => F u' p.2)))
      (F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (A.barIntDiff p.2) (fun v' => F p.1 v'))) =
    F2Span.bind (A.barIntDiff xs) (fun xs' =>
      F2Span.sumList ((listSplits xs').map fun p => F p.1 p.2)) := by
  unfold DGAlg.barIntDiff
  rw [bind_add]
  have h1 : F2Span.sumList ((listSplits xs).map fun p =>
      F2Span.bind (F2Span.add (A.dOnList p.1) (A.mulOnList p.1)) (fun u' => F u' p.2)) =
      F2Span.add
        (F2Span.sumList ((listSplits xs).map fun p => F2Span.bind (A.dOnList p.1) (fun u' => F u' p.2)))
        (F2Span.sumList ((listSplits xs).map fun p => F2Span.bind (A.mulOnList p.1) (fun u' => F u' p.2))) := by
    rw [sumList_map_congr _ (fun p _ => bind_add _ _ _), sumList_map_add]
  have h2 : F2Span.sumList ((listSplits xs).map fun p =>
      F2Span.bind (F2Span.add (A.dOnList p.2) (A.mulOnList p.2)) (fun v' => F p.1 v')) =
      F2Span.add
        (F2Span.sumList ((listSplits xs).map fun p => F2Span.bind (A.dOnList p.2) (fun v' => F p.1 v')))
        (F2Span.sumList ((listSplits xs).map fun p => F2Span.bind (A.mulOnList p.2) (fun v' => F p.1 v'))) := by
    rw [sumList_map_congr _ (fun p _ => bind_add _ _ _), sumList_map_add]
  rw [h1, h2, span_swap4, dOnList_splits, mulOnList_splits]

/-! ## Section 4: Part 1B — Two-Sided Bar Differential Squares to Zero -/

private theorem barDiff_sq {α μ ν : Type} (A : DGAlg α)
    (R : RightAInfMod A μ) (N : LeftAInfMod A ν) (t : BarBasis α μ ν) :
    F2Span.bind (barDiff A R.ract N.act t) (barDiff A R.ract N.act) = F2Span.zero := by
  rcases t with ⟨m, xs, y⟩
  let dL : BarBasis α μ ν → F2Span (BarBasis α μ ν) := fun (m, xs, y) =>
    F2Span.sumList ((listSplits xs).map fun p =>
      F2Span.bind (R.ract m p.1) (fun m' => F2Span.single (m', p.2, y)))
  let dR : BarBasis α μ ν → F2Span (BarBasis α μ ν) := fun (m, xs, y) =>
    F2Span.sumList ((listSplits xs).map fun p =>
      F2Span.bind (N.act p.2 y) (fun y' => F2Span.single (m, p.1, y')))
  let dB : BarBasis α μ ν → F2Span (BarBasis α μ ν) := fun (m, xs, y) =>
    F2Span.bind (A.barIntDiff xs) (fun xs' => F2Span.single (m, xs', y))
  -- (1) dL ∘ dR = dR ∘ dL
  have hLR : F2Span.bind (dL (m, xs, y)) dR = F2Span.bind (dR (m, xs, y)) dL := by
    change F2Span.bind (F2Span.sumList ((listSplits xs).map fun p =>
      F2Span.bind (R.ract m p.1) (fun m' => F2Span.single (m', p.2, y)))) dR =
      F2Span.bind (F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (N.act p.2 y) (fun y' => F2Span.single (m, p.1, y')))) dL
    rw [sumList_bind, sumList_bind, List.map_map, List.map_map]
    simp only [Function.comp_def]
    have hL : F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (F2Span.bind (R.ract m p.1) (fun m' => F2Span.single (m', p.2, y))) dR) =
        F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.sumList ((listSplits p.2).map fun q =>
            F2Span.bind (R.ract m p.1) (fun m' =>
              F2Span.bind (N.act q.2 y) (fun y' => F2Span.single (m', q.1, y'))))) := by
      refine sumList_map_congr _ (fun p _ => ?_)
      rw [bind_assoc]; simp only [bind_single]
      exact bind_sumList _ _ (fun m' (q : List α × List α) =>
        F2Span.bind (N.act q.2 y) (fun y' => F2Span.single (m', q.1, y')))
    have hR : F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (F2Span.bind (N.act p.2 y) (fun y' => F2Span.single (m, p.1, y'))) dL) =
        F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.sumList ((listSplits p.1).map fun q =>
            F2Span.bind (N.act p.2 y) (fun y' =>
              F2Span.bind (R.ract m q.1) (fun m' => F2Span.single (m', q.2, y'))))) := by
      refine sumList_map_congr _ (fun p _ => ?_)
      rw [bind_assoc]; simp only [bind_single]
      exact bind_sumList _ _ (fun y' (q : List α × List α) =>
        F2Span.bind (R.ract m q.1) (fun m' => F2Span.single (m', q.2, y')))
    rw [hL, hR, listSplits_reassoc xs (fun u w v =>
      F2Span.bind (N.act v y) (fun y' => F2Span.bind (R.ract m u) (fun m' => F2Span.single (m', w, y'))))]
    refine sumList_map_congr _ (fun p _ => sumList_map_congr _ (fun q _ => ?_))
    exact bind_swap (R.ract m p.1) (N.act q.2 y) (fun m' y' => F2Span.single (m', q.1, y'))
  -- (2) dL² + dL∘dB + dB∘dL = 0
  have hLB : F2Span.add (F2Span.bind (dL (m, xs, y)) dL)
      (F2Span.add (F2Span.bind (dL (m, xs, y)) dB) (F2Span.bind (dB (m, xs, y)) dL)) = F2Span.zero := by
    have hLL : F2Span.bind (dL (m, xs, y)) dL =
        F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.bind (F2Span.sumList ((listSplits p.1).map fun q =>
            F2Span.bind (R.ract m q.1) (fun m' => R.ract m' q.2)))
            (fun m'' => F2Span.single (m'', p.2, y))) := by
      change F2Span.bind (F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (R.ract m p.1) (fun m' => F2Span.single (m', p.2, y)))) dL = _
      rw [sumList_bind, List.map_map]; simp only [Function.comp_def]
      have h1 : F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.bind (F2Span.bind (R.ract m p.1) (fun m' => F2Span.single (m', p.2, y))) dL) =
          F2Span.sumList ((listSplits xs).map fun p =>
            F2Span.sumList ((listSplits p.2).map fun q =>
              F2Span.bind (R.ract m p.1) (fun m' =>
                F2Span.bind (R.ract m' q.1) (fun m'' => F2Span.single (m'', q.2, y))))) := by
        refine sumList_map_congr _ (fun p _ => ?_)
        rw [bind_assoc]; simp only [bind_single]
        exact bind_sumList _ _ (fun m' (q : List α × List α) =>
          F2Span.bind (R.ract m' q.1) (fun m'' => F2Span.single (m'', q.2, y)))
      rw [h1, ← listSplits_reassoc xs (fun u w v =>
        F2Span.bind (R.ract m u) (fun m' =>
          F2Span.bind (R.ract m' w) (fun m'' => F2Span.single (m'', v, y))))]
      refine sumList_map_congr _ (fun p _ => ?_)
      rw [sumList_bind, List.map_map]; simp only [Function.comp_def]
      refine sumList_map_congr _ (fun q _ => (bind_assoc _ _ _).symm)
    have hLB_sum : F2Span.add (F2Span.bind (dL (m, xs, y)) dB) (F2Span.bind (dB (m, xs, y)) dL) =
        F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.bind (F2Span.bind (A.barIntDiff p.1) (fun u' => R.ract m u'))
            (fun m' => F2Span.single (m', p.2, y))) := by
      have h1 : F2Span.bind (dL (m, xs, y)) dB =
          F2Span.sumList ((listSplits xs).map fun p =>
            F2Span.bind (A.barIntDiff p.2) (fun v' =>
              F2Span.bind (R.ract m p.1) (fun m' => F2Span.single (m', v', y)))) := by
        change F2Span.bind (F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.bind (R.ract m p.1) (fun m' => F2Span.single (m', p.2, y)))) dB = _
        rw [sumList_bind, List.map_map]; simp only [Function.comp_def]
        refine sumList_map_congr _ (fun p _ => ?_)
        rw [bind_assoc]; simp only [bind_single]
        exact bind_swap (R.ract m p.1) (A.barIntDiff p.2) (fun m' v' => F2Span.single (m', v', y))
      have h2 : F2Span.bind (dB (m, xs, y)) dL =
          F2Span.bind (A.barIntDiff xs) (fun xs' =>
            F2Span.sumList ((listSplits xs').map fun p =>
              F2Span.bind (R.ract m p.1) (fun m' => F2Span.single (m', p.2, y)))) := by
        change F2Span.bind (F2Span.bind (A.barIntDiff xs) (fun xs' => F2Span.single (m, xs', y))) dL = _
        rw [bind_assoc]; simp only [bind_single]; rfl
      rw [h1, h2, ← barIntDiff_splits A xs (fun u v =>
        F2Span.bind (R.ract m u) (fun m' => F2Span.single (m', v, y)))]
      rw [span_add_comm, span_add_assoc, span_add_self, span_add_zero]
      refine sumList_map_congr _ (fun p _ => (bind_assoc _ _ _).symm)
    rw [hLL, hLB_sum, ← sumList_map_add]
    have hz : ∀ p : List α × List α,
        F2Span.add
          (F2Span.bind (F2Span.sumList ((listSplits p.1).map fun q =>
            F2Span.bind (R.ract m q.1) (fun m' => R.ract m' q.2)))
            (fun m'' => F2Span.single (m'', p.2, y)))
          (F2Span.bind (F2Span.bind (A.barIntDiff p.1) (fun u' => R.ract m u'))
            (fun m' => F2Span.single (m', p.2, y))) = F2Span.zero := by
      intro p
      rw [← bind_add, R.ainf_eq m p.1, bind_zero]
    rw [sumList_map_congr _ (fun p _ => hz p), sumList_map_zero]
  -- (3) dR² + dR∘dB + dB∘dR = 0
  have hRB : F2Span.add (F2Span.bind (dR (m, xs, y)) dR)
      (F2Span.add (F2Span.bind (dR (m, xs, y)) dB) (F2Span.bind (dB (m, xs, y)) dR)) = F2Span.zero := by
    have hRR : F2Span.bind (dR (m, xs, y)) dR =
        F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.bind (F2Span.sumList ((listSplits p.2).map fun q =>
            F2Span.bind (N.act q.2 y) (fun y' => N.act q.1 y')))
            (fun y'' => F2Span.single (m, p.1, y''))) := by
      change F2Span.bind (F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (N.act p.2 y) (fun y' => F2Span.single (m, p.1, y')))) dR = _
      rw [sumList_bind, List.map_map]; simp only [Function.comp_def]
      have h1 : F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.bind (F2Span.bind (N.act p.2 y) (fun y' => F2Span.single (m, p.1, y'))) dR) =
          F2Span.sumList ((listSplits xs).map fun p =>
            F2Span.sumList ((listSplits p.1).map fun q =>
              F2Span.bind (N.act p.2 y) (fun y' =>
                F2Span.bind (N.act q.2 y') (fun y'' => F2Span.single (m, q.1, y''))))) := by
        refine sumList_map_congr _ (fun p _ => ?_)
        rw [bind_assoc]; simp only [bind_single]
        exact bind_sumList _ _ (fun y' (q : List α × List α) =>
          F2Span.bind (N.act q.2 y') (fun y'' => F2Span.single (m, q.1, y'')))
      rw [h1, listSplits_reassoc xs (fun u w v =>
        F2Span.bind (N.act v y) (fun y' =>
          F2Span.bind (N.act w y') (fun y'' => F2Span.single (m, u, y''))))]
      refine sumList_map_congr _ (fun p _ => ?_)
      rw [sumList_bind, List.map_map]; simp only [Function.comp_def]
      refine sumList_map_congr _ (fun q _ => (bind_assoc _ _ _).symm)
    have hRB_sum : F2Span.add (F2Span.bind (dR (m, xs, y)) dB) (F2Span.bind (dB (m, xs, y)) dR) =
        F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.bind (F2Span.bind (A.barIntDiff p.2) (fun v' => N.act v' y))
            (fun y' => F2Span.single (m, p.1, y'))) := by
      have h1 : F2Span.bind (dR (m, xs, y)) dB =
          F2Span.sumList ((listSplits xs).map fun p =>
            F2Span.bind (A.barIntDiff p.1) (fun u' =>
              F2Span.bind (N.act p.2 y) (fun y' => F2Span.single (m, u', y')))) := by
        change F2Span.bind (F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.bind (N.act p.2 y) (fun y' => F2Span.single (m, p.1, y')))) dB = _
        rw [sumList_bind, List.map_map]; simp only [Function.comp_def]
        refine sumList_map_congr _ (fun p _ => ?_)
        rw [bind_assoc]; simp only [bind_single]
        exact bind_swap (N.act p.2 y) (A.barIntDiff p.1) (fun y' u' => F2Span.single (m, u', y'))
      have h2 : F2Span.bind (dB (m, xs, y)) dR =
          F2Span.bind (A.barIntDiff xs) (fun xs' =>
            F2Span.sumList ((listSplits xs').map fun p =>
              F2Span.bind (N.act p.2 y) (fun y' => F2Span.single (m, p.1, y')))) := by
        change F2Span.bind (F2Span.bind (A.barIntDiff xs) (fun xs' => F2Span.single (m, xs', y))) dR = _
        rw [bind_assoc]; simp only [bind_single]; rfl
      rw [h1, h2, ← barIntDiff_splits A xs (fun u v =>
        F2Span.bind (N.act v y) (fun y' => F2Span.single (m, u, y')))]
      rw [← span_add_assoc, span_add_self, span_zero_add]
      refine sumList_map_congr _ (fun p _ => (bind_assoc _ _ _).symm)
    rw [hRR, hRB_sum, ← sumList_map_add]
    have hz : ∀ p : List α × List α,
        F2Span.add
          (F2Span.bind (F2Span.sumList ((listSplits p.2).map fun q =>
            F2Span.bind (N.act q.2 y) (fun y' => N.act q.1 y')))
            (fun y'' => F2Span.single (m, p.1, y'')))
          (F2Span.bind (F2Span.bind (A.barIntDiff p.2) (fun v' => N.act v' y))
            (fun y' => F2Span.single (m, p.1, y'))) = F2Span.zero := by
      intro p
      rw [← bind_add, N.ainf_eq p.2 y, bind_zero]
    rw [sumList_map_congr _ (fun p _ => hz p), sumList_map_zero]
  -- (4) dB² = 0
  have hBB : F2Span.bind (dB (m, xs, y)) dB = F2Span.zero := by
    change F2Span.bind (F2Span.bind (A.barIntDiff xs) (fun xs' => F2Span.single (m, xs', y))) dB = _
    rw [bind_assoc]; simp only [bind_single]
    change F2Span.bind (A.barIntDiff xs) (fun xs' =>
      F2Span.bind (A.barIntDiff xs') (fun xs'' => F2Span.single (m, xs'', y))) = F2Span.zero
    rw [← bind_assoc, barIntDiff_sq, bind_zero]
  -- Combine all 9 terms: (dL + dR + dB)² = (dL² + dL∘dB + dB∘dL) + (dR² + dR∘dB + dB∘dR) + (dL∘dR + dR∘dL) + dB² = 0
  have hexp : F2Span.bind (barDiff A R.ract N.act (m, xs, y)) (barDiff A R.ract N.act) =
      F2Span.add
        (F2Span.add
          (F2Span.add (F2Span.bind (dL (m, xs, y)) dL)
            (F2Span.add (F2Span.bind (dL (m, xs, y)) dB) (F2Span.bind (dB (m, xs, y)) dL)))
          (F2Span.add (F2Span.bind (dR (m, xs, y)) dR)
            (F2Span.add (F2Span.bind (dR (m, xs, y)) dB) (F2Span.bind (dB (m, xs, y)) dR))))
        (F2Span.add
          (F2Span.add (F2Span.bind (dL (m, xs, y)) dR) (F2Span.bind (dR (m, xs, y)) dL))
          (F2Span.bind (dB (m, xs, y)) dB)) := by
    have hsplit : ∀ s : F2Span (BarBasis α μ ν),
        F2Span.bind s (barDiff A R.ract N.act) =
        F2Span.add (F2Span.add (F2Span.bind s dL) (F2Span.bind s dR)) (F2Span.bind s dB) := by
      intro s
      have hfn : barDiff A R.ract N.act = fun u => F2Span.add (F2Span.add (dL u) (dR u)) (dB u) := by
        funext ⟨_, _, _⟩; rfl
      rw [hfn, bind_add_fn, bind_add_fn]
    change F2Span.bind (F2Span.add (F2Span.add (dL (m, xs, y)) (dR (m, xs, y))) (dB (m, xs, y)))
      (barDiff A R.ract N.act) = _
    rw [bind_add, bind_add, hsplit, hsplit, hsplit]
    -- Pure abelian group rearrangement of 9 terms
    have hrearr : ∀ LL LR LB RL RR RB BL BR BB : F2Span (BarBasis α μ ν),
        F2Span.add (F2Span.add (F2Span.add (F2Span.add LL LR) LB) (F2Span.add (F2Span.add RL RR) RB))
                   (F2Span.add (F2Span.add BL BR) BB) =
        F2Span.add (F2Span.add (F2Span.add LL (F2Span.add LB BL)) (F2Span.add RR (F2Span.add RB BR)))
                   (F2Span.add (F2Span.add LR RL) BB) := by
      intro LL LR LB RL RR RB BL BR BB
      have h1 : F2Span.add (F2Span.add (F2Span.add LL LR) LB) (F2Span.add (F2Span.add RL RR) RB) =
          F2Span.add (F2Span.add (F2Span.add LL LB) (F2Span.add RR RB)) (F2Span.add LR RL) := by
        have p1 : F2Span.add (F2Span.add LL LR) LB = F2Span.add (F2Span.add LL LB) LR := by
          rw [span_add_assoc, span_add_comm LR LB, ← span_add_assoc]
        have p2 : F2Span.add (F2Span.add RL RR) RB = F2Span.add (F2Span.add RR RB) RL := by
          rw [span_add_comm RL RR, span_add_assoc, span_add_comm RL RB, ← span_add_assoc]
        rw [p1, p2, span_swap4]
      rw [h1, span_swap4 (F2Span.add (F2Span.add LL LB) (F2Span.add RR RB)) (F2Span.add LR RL)
        (F2Span.add BL BR) BB]
      rw [span_swap4 (F2Span.add LL LB) (F2Span.add RR RB) BL BR]
      rw [span_add_assoc LL LB BL, span_add_assoc RR RB BR]
    exact hrearr _ _ _ _ _ _ _ _ _
  rw [hexp, hLB, hRB, hBB, span_zero_add, span_zero_add, hLR, span_add_self, span_zero_add]

/-! ## Section 5: Part 1A — Pullback Right $A_\infty$-Module Along $f : A \to A^{\mathrm{op}}$ -/

private def partAll {α : Type} : List α → List (List (List α))
  | [] => [[]]
  | a :: xs => listNonEmptyPartitions (a :: xs)

private def consHead {α : Type} (a : α) : List (List α) → List (List α)
  | [] => [[a]]
  | h :: t => (a :: h) :: t

private theorem partAll_pullback {α μ : Type} {A : DGAlg α}
    (f : AInfOpHom A) (M : LeftAInfMod A μ) (m : μ) (xs : List α) :
    pullbackRact f M m xs =
    F2Span.sumList ((partAll xs).map fun ps =>
      F2Span.bind (expandList (ps.reverse.map f.f)) (fun as => M.act as m)) := by
  cases xs with
  | nil =>
    simp only [pullbackRact, partAll, List.map_cons, List.map_nil, List.reverse_nil,
      expandList, bind_single, sumList_cons, sumList_nil, span_add_zero]
  | cons a xs => rfl

private theorem partAll_cons_cons {α : Type} (a b : α) (xs : List α) :
    partAll (a :: b :: xs) =
    (partAll (b :: xs)).map (fun p => [a] :: p) ++
      (partAll (b :: xs)).map (consHead a) := rfl

private theorem partAll_blocks_nonempty {α : Type} (xs : List α) :
    ∀ ps ∈ partAll xs, ∀ b ∈ ps, b ≠ [] := by
  induction xs with
  | nil =>
    intro ps hps b hb
    simp only [partAll, List.mem_singleton] at hps
    subst hps; cases hb
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro ps hps b hb
      simp only [partAll, listNonEmptyPartitions, List.mem_singleton] at hps
      subst hps
      simp only [List.mem_singleton] at hb
      subst hb
      intro h; cases h
    | cons b ys =>
      intro ps hps blk hblk
      rw [partAll_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hps
      rcases hps with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · simp only [List.mem_cons] at hblk
        rcases hblk with rfl | hblk
        · intro h; cases h
        · exact ih p hp blk hblk
      · cases p with
        | nil =>
          simp only [consHead, List.mem_singleton] at hblk
          subst hblk; intro h; cases h
        | cons h t =>
          simp only [consHead, List.mem_cons] at hblk
          rcases hblk with rfl | hblk
          · intro hc; cases hc
          · exact ih (h :: t) hp blk (List.mem_cons_of_mem h hblk)

private theorem partAll_nonempty_elems {α : Type} (a : α) (xs : List α) :
    ∀ ps ∈ partAll (a :: xs), ps ≠ [] := by
  induction xs generalizing a with
  | nil =>
    intro ps hps hnil
    simp only [partAll, listNonEmptyPartitions, List.mem_singleton] at hps
    subst hps; cases hnil
  | cons b ys _ =>
    intro ps hps hnil
    rw [partAll_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hps
    rcases hps with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
    · cases hnil
    · cases p <;> cases hnil

private theorem partAll_head_cons {α : Type} (a : α) (xs : List α) :
    ∀ ps ∈ partAll (a :: xs), ∃ h' t, ps = (a :: h') :: t := by
  induction xs generalizing a with
  | nil =>
    intro ps hps
    simp only [partAll, listNonEmptyPartitions, List.mem_singleton] at hps
    exact ⟨[], [], hps⟩
  | cons b ys _ =>
    intro ps hps
    rw [partAll_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hps
    rcases hps with ⟨p, _, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨[], p, rfl⟩
    · cases p with
      | nil => exact absurd rfl (partAll_nonempty_elems b ys [] hp)
      | cons h t => exact ⟨h, t, rfl⟩

private theorem partAll_replace_head {α : Type} (a b : α) (xs : List α) :
    partAll (a :: xs) =
    (partAll (b :: xs)).map (fun ps => match ps with
      | (_ :: h') :: t => (a :: h') :: t
      | _ => ps) := by
  induction xs generalizing a b with
  | nil =>
    simp only [partAll, listNonEmptyPartitions, List.map_cons, List.map_nil]
  | cons c ys _ =>
    rw [partAll_cons_cons a c ys, partAll_cons_cons b c ys, List.map_append,
      List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left (fun p hp => ?_)
      cases p with
      | nil => exact absurd rfl (partAll_nonempty_elems c ys [] hp)
      | cons h t => rfl

private theorem partAll_splits_eq {α β : Type} (xs : List α)
    (F : List (List α) → List (List α) → F2Span β) :
    F2Span.sumList ((listSplits xs).map fun p =>
      F2Span.sumList ((partAll p.1).map fun ps1 =>
        F2Span.sumList ((partAll p.2).map fun ps2 => F ps1 ps2))) =
    F2Span.sumList ((partAll xs).map fun ps =>
      F2Span.sumList ((listSplits ps).map fun q => F q.1 q.2)) := by
  induction xs generalizing F with
  | nil =>
    simp only [listSplits, partAll, List.map_cons, List.map_nil,
      sumList_cons, sumList_nil, span_add_zero]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [listSplits, partAll, listNonEmptyPartitions, List.map_cons, List.map_nil,
        sumList_cons, sumList_nil, span_add_zero]
    | cons b ys =>
      have hL : F2Span.sumList ((listSplits (a :: b :: ys)).map fun p =>
          F2Span.sumList ((partAll p.1).map fun ps1 =>
            F2Span.sumList ((partAll p.2).map fun ps2 => F ps1 ps2))) =
          F2Span.add
            (F2Span.add
              (F2Span.sumList ((partAll (a :: b :: ys)).map fun ps2 => F [] ps2))
              (F2Span.sumList ((partAll (b :: ys)).map fun ps2 => F [[a]] ps2)))
            (F2Span.add
              (F2Span.sumList ((listSplits ys).map fun p =>
                F2Span.sumList ((partAll (b :: p.1)).map fun ps1 =>
                  F2Span.sumList ((partAll p.2).map fun ps2 => F ([a] :: ps1) ps2))))
              (F2Span.sumList ((listSplits ys).map fun p =>
                F2Span.sumList ((partAll (b :: p.1)).map fun ps1 =>
                  F2Span.sumList ((partAll p.2).map fun ps2 => F (consHead a ps1) ps2))))) := by
        have hsp : listSplits (a :: b :: ys) =
            ([], a :: b :: ys) :: ([a], b :: ys) ::
              (listSplits ys).map (fun p => (a :: b :: p.1, p.2)) := by
          simp only [listSplits, List.map_cons, List.map_map, Function.comp_def]
        rw [hsp]
        simp only [List.map_cons, sumList_cons, partAll, listNonEmptyPartitions, List.map_nil,
          sumList_nil, span_add_zero]
        rw [← span_add_assoc]
        congr 1
        simp only [List.map_map, Function.comp_def]
        have hstep : ∀ p : List α × List α,
              F2Span.sumList ((partAll (a :: b :: p.1)).map fun ps1 =>
                F2Span.sumList ((partAll p.2).map fun ps2 => F ps1 ps2)) =
              F2Span.add
                (F2Span.sumList ((partAll (b :: p.1)).map fun ps1 =>
                  F2Span.sumList ((partAll p.2).map fun ps2 => F ([a] :: ps1) ps2)))
                (F2Span.sumList ((partAll (b :: p.1)).map fun ps1 =>
                  F2Span.sumList ((partAll p.2).map fun ps2 => F (consHead a ps1) ps2))) := by
          intro p
          rw [partAll_cons_cons, List.map_append, sumList_append,
            List.map_map, List.map_map]
          rfl
        change F2Span.sumList ((listSplits ys).map fun p =>
          F2Span.sumList ((partAll (a :: b :: p.1)).map fun ps1 =>
            F2Span.sumList ((partAll p.2).map fun ps2 => F ps1 ps2))) =
          F2Span.add
            (F2Span.sumList ((listSplits ys).map fun p =>
              F2Span.sumList ((partAll (b :: p.1)).map fun ps1 =>
                F2Span.sumList ((partAll p.2).map fun ps2 => F ([a] :: ps1) ps2))))
            (F2Span.sumList ((listSplits ys).map fun p =>
              F2Span.sumList ((partAll (b :: p.1)).map fun ps1 =>
                F2Span.sumList ((partAll p.2).map fun ps2 => F (consHead a ps1) ps2))))
        rw [sumList_map_congr _ (fun p _ => hstep p), sumList_map_add]
      let G1 : List (List α) → List (List α) → F2Span β := fun ps1 ps2 =>
        match ps1 with | [] => F2Span.zero | _ :: _ => F ([a] :: ps1) ps2
      let G2 : List (List α) → List (List α) → F2Span β := fun ps1 ps2 =>
        match ps1 with | [] => F2Span.zero | h :: t => F ((a :: h) :: t) ps2
      have hG1 : F2Span.sumList ((listSplits ys).map fun p =>
          F2Span.sumList ((partAll (b :: p.1)).map fun ps1 =>
            F2Span.sumList ((partAll p.2).map fun ps2 => F ([a] :: ps1) ps2))) =
          F2Span.sumList ((partAll (b :: ys)).map fun ps =>
            F2Span.sumList ((listSplits ps).map fun q => G1 q.1 q.2)) := by
        have h := ih G1
        have h0 : F2Span.sumList ((partAll ([] : List α)).map fun ps1 =>
            F2Span.sumList ((partAll (b :: ys)).map fun ps2 => G1 ps1 ps2)) = F2Span.zero := by
          simp only [partAll, List.map_cons, List.map_nil, sumList_cons, sumList_nil, span_add_zero]
          exact sumList_map_zero_of _ (fun _ _ => rfl)
        simp only [listSplits, List.map_cons, sumList_cons] at h
        rw [h0, span_zero_add] at h
        rw [← h]
        simp only [List.map_map, Function.comp_def]
        refine sumList_map_congr _ (fun p _ => ?_)
        refine sumList_map_congr _ (fun ps1 hps1 => ?_)
        have hne : ps1 ≠ [] := partAll_nonempty_elems b p.1 ps1 hps1
        cases ps1 with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      have hG2 : F2Span.sumList ((listSplits ys).map fun p =>
          F2Span.sumList ((partAll (b :: p.1)).map fun ps1 =>
            F2Span.sumList ((partAll p.2).map fun ps2 => F (consHead a ps1) ps2))) =
          F2Span.sumList ((partAll (b :: ys)).map fun ps =>
            F2Span.sumList ((listSplits ps).map fun q => G2 q.1 q.2)) := by
        have h := ih G2
        have h0 : F2Span.sumList ((partAll ([] : List α)).map fun ps1 =>
            F2Span.sumList ((partAll (b :: ys)).map fun ps2 => G2 ps1 ps2)) = F2Span.zero := by
          simp only [partAll, List.map_cons, List.map_nil, sumList_cons, sumList_nil, span_add_zero]
          exact sumList_map_zero_of _ (fun _ _ => rfl)
        simp only [listSplits, List.map_cons, sumList_cons] at h
        rw [h0, span_zero_add] at h
        rw [← h]
        simp only [List.map_map, Function.comp_def]
        refine sumList_map_congr _ (fun p _ => ?_)
        refine sumList_map_congr _ (fun ps1 hps1 => ?_)
        have hne : ps1 ≠ [] := partAll_nonempty_elems b p.1 ps1 hps1
        cases ps1 with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      have hR : F2Span.sumList ((partAll (a :: b :: ys)).map fun ps =>
          F2Span.sumList ((listSplits ps).map fun q => F q.1 q.2)) =
          F2Span.add
            (F2Span.add
              (F2Span.sumList ((partAll (b :: ys)).map fun p => F [] ([a] :: p)))
              (F2Span.add
                (F2Span.sumList ((partAll (b :: ys)).map fun p => F [[a]] p))
                (F2Span.sumList ((partAll (b :: ys)).map fun p =>
                  F2Span.sumList ((listSplits p).map fun q => G1 q.1 q.2)))))
            (F2Span.add
              (F2Span.sumList ((partAll (b :: ys)).map fun p => F [] (consHead a p)))
              (F2Span.sumList ((partAll (b :: ys)).map fun p =>
                F2Span.sumList ((listSplits p).map fun q => G2 q.1 q.2)))) := by
        rw [partAll_cons_cons, List.map_append, sumList_append, List.map_map, List.map_map]
        simp only [Function.comp_def]
        congr 1
        · have hc1 : ∀ p ∈ partAll (b :: ys),
              F2Span.sumList ((listSplits ([a] :: p)).map fun q => F q.1 q.2) =
              F2Span.add (F [] ([a] :: p))
                (F2Span.add (F [[a]] p) (F2Span.sumList ((listSplits p).map fun q => G1 q.1 q.2))) := by
            intro p hp
            have hne : p ≠ [] := partAll_nonempty_elems b ys p hp
            cases p with
            | nil => exact absurd rfl hne
            | cons h t =>
              simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
              change F2Span.add (F [] ([a] :: h :: t))
                (F2Span.add (F [[a]] (h :: t))
                  (F2Span.sumList ((listSplits t).map fun q => F ([a] :: h :: q.1) q.2))) =
                F2Span.add (F [] ([a] :: h :: t))
                  (F2Span.add (F [[a]] (h :: t))
                    (F2Span.add F2Span.zero
                      (F2Span.sumList ((listSplits t).map fun q => F ([a] :: h :: q.1) q.2))))
              rw [span_zero_add]
          rw [sumList_map_congr _ hc1, sumList_map_add, sumList_map_add]
        · have hc2 : ∀ p ∈ partAll (b :: ys),
              F2Span.sumList ((listSplits (consHead a p)).map fun q => F q.1 q.2) =
              F2Span.add (F [] (consHead a p))
                (F2Span.sumList ((listSplits p).map fun q => G2 q.1 q.2)) := by
            intro p hp
            have hne : p ≠ [] := partAll_nonempty_elems b ys p hp
            cases p with
            | nil => exact absurd rfl hne
            | cons h t =>
              simp only [consHead, listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
              change F2Span.add (F [] ((a :: h) :: t))
                (F2Span.sumList ((listSplits t).map fun q => F ((a :: h) :: q.1) q.2)) =
                F2Span.add (F [] ((a :: h) :: t))
                  (F2Span.add F2Span.zero
                    (F2Span.sumList ((listSplits t).map fun q => F ((a :: h) :: q.1) q.2)))
              rw [span_zero_add]
          rw [sumList_map_congr _ hc2, sumList_map_add]
      rw [hL, hG1, hG2, hR]
      rw [partAll_cons_cons, List.map_append, sumList_append, List.map_map, List.map_map]
      have hrearr5 : ∀ A1 A2 B C1 C2 : F2Span β,
          F2Span.add (F2Span.add (F2Span.add A1 A2) B) (F2Span.add C1 C2) =
          F2Span.add (F2Span.add A1 (F2Span.add B C1)) (F2Span.add A2 C2) := by
        intro A1 A2 B C1 C2
        rw [span_add_assoc A1 A2 B, span_add_comm A2 B, ← span_add_assoc A1 B A2,
          span_swap4 (F2Span.add A1 B) A2 C1 C2, span_add_assoc A1 B C1]
      exact hrearr5 _ _ _ _ _

private theorem expandList_append {α : Type} (l₁ l₂ : List (F2Span α)) :
    expandList (l₁ ++ l₂) =
    F2Span.bind (expandList l₁) (fun u =>
      F2Span.bind (expandList l₂) (fun v => F2Span.single (u ++ v))) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, expandList, bind_single]
    refine span_ind (P := fun s => s = F2Span.bind s F2Span.single) (expandList l₂) rfl (fun _ => rfl) (fun x y ihx ihy => ?_)
    rw [bind_add, ← ihx, ← ihy]
  | cons s rest ih =>
    simp only [List.cons_append, expandList, ih]
    rw [bind_assoc]
    refine bind_congr s (fun a => ?_)
    rw [bind_assoc, bind_assoc]
    refine bind_congr (expandList rest) (fun u => ?_)
    rw [bind_single, bind_assoc]
    refine bind_congr (expandList l₂) (fun v => ?_)
    simp only [bind_single, List.cons_append]

private theorem expandList_splits {α β : Type} (L : List (F2Span α))
    (F : List α → List α → F2Span β) :
    F2Span.bind (expandList L) (fun as =>
      F2Span.sumList ((listSplits as).map fun r => F r.1 r.2)) =
    F2Span.sumList ((listSplits L).map fun q =>
      F2Span.bind (expandList q.1) (fun u =>
        F2Span.bind (expandList q.2) (fun v => F u v))) := by
  induction L generalizing F with
  | nil =>
    simp only [expandList, listSplits, List.map_cons, List.map_nil, bind_single,
      sumList_cons, sumList_nil, span_add_zero]
  | cons s rest ih =>
    simp only [expandList, listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
    rw [bind_assoc]
    have h1 : ∀ a : α,
        F2Span.bind (expandList rest) (fun xs =>
          F2Span.sumList ((listSplits (a :: xs)).map fun r => F r.1 r.2)) =
        F2Span.add
          (F2Span.bind (expandList rest) (fun xs => F [] (a :: xs)))
          (F2Span.sumList ((listSplits rest).map fun q =>
            F2Span.bind (expandList q.1) (fun u =>
              F2Span.bind (expandList q.2) (fun v => F (a :: u) v)))) := by
      intro a
      have hsp : ∀ xs : List α,
          F2Span.sumList ((listSplits (a :: xs)).map fun r => F r.1 r.2) =
          F2Span.add (F [] (a :: xs))
            (F2Span.sumList ((listSplits xs).map fun r => F (a :: r.1) r.2)) := by
        intro xs
        simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
      rw [bind_congr (expandList rest) hsp, bind_add_fn, ih (fun u v => F (a :: u) v)]
    have h0 : ∀ a : α,
        F2Span.bind (F2Span.bind (expandList rest) (fun xs => F2Span.single (a :: xs)))
          (fun as => F2Span.sumList ((listSplits as).map fun r => F r.1 r.2)) =
        F2Span.bind (expandList rest) (fun xs =>
          F2Span.sumList ((listSplits (a :: xs)).map fun r => F r.1 r.2)) := by
      intro a; rw [bind_assoc]; simp only [bind_single]
    rw [bind_congr s h0, bind_congr s h1, bind_add_fn, bind_sumList]
    congr 1
    · rw [bind_single, bind_assoc]
      refine bind_congr s (fun a => ?_)
      rw [bind_assoc]; simp only [bind_single]
    · refine sumList_map_congr _ (fun q _ => ?_)
      rw [bind_assoc]
      refine bind_congr s (fun a => ?_)
      rw [bind_assoc]
      refine bind_congr (expandList q.1) (fun u => ?_)
      rw [bind_single]

private theorem listSplits_append_single {α β : Type} (l : List α) (a : α)
    (F : List α → List α → F2Span β) :
    F2Span.sumList ((listSplits (l ++ [a])).map fun q => F q.1 q.2) =
    F2Span.add
      (F2Span.sumList ((listSplits l).map fun q => F q.1 (q.2 ++ [a])))
      (F (l ++ [a]) []) := by
  induction l generalizing F with
  | nil =>
    simp only [List.nil_append, listSplits, List.map_cons, List.map_nil,
      sumList_cons, sumList_nil, span_add_zero]
  | cons x xs ih =>
    simp only [List.cons_append, listSplits, List.map_cons, List.map_map, Function.comp_def,
      sumList_cons]
    rw [ih (fun u v => F (x :: u) v), span_add_assoc]

private theorem listSplits_reverse {α β : Type} (l : List α)
    (F : List α → List α → F2Span β) :
    F2Span.sumList ((listSplits l.reverse).map fun q => F q.1 q.2) =
    F2Span.sumList ((listSplits l).map fun q => F q.2.reverse q.1.reverse) := by
  induction l generalizing F with
  | nil =>
    simp only [List.reverse_nil, listSplits, List.map_cons, List.map_nil,
      sumList_cons, sumList_nil, span_add_zero]
  | cons a xs ih =>
    rw [List.reverse_cons, listSplits_append_single]
    simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
    rw [ih (fun u v => F u (v ++ [a]))]
    rw [span_add_comm]
    congr 1
    · rw [List.reverse_nil, List.reverse_cons]
    · refine sumList_map_congr _ (fun q _ => ?_)
      rw [List.reverse_cons]

private theorem listSplits_map {α γ β : Type} (g : α → γ) (l : List α)
    (F : List γ → List γ → F2Span β) :
    F2Span.sumList ((listSplits (l.map g)).map fun q => F q.1 q.2) =
    F2Span.sumList ((listSplits l).map fun q => F (q.1.map g) (q.2.map g)) := by
  induction l generalizing F with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, listSplits, List.map_map, Function.comp_def, sumList_cons, List.map_nil]
    rw [ih (fun u v => F (g a :: u) v)]

private def dOnSpanList {α : Type} (A : DGAlg α) : List (F2Span α) → F2Span (List α)
  | [] => F2Span.zero
  | s :: rest =>
    F2Span.add
      (F2Span.bind (A.dSpan s) (fun a =>
        F2Span.bind (expandList rest) (fun xs => F2Span.single (a :: xs))))
      (F2Span.bind s (fun a =>
        F2Span.bind (dOnSpanList A rest) (fun xs => F2Span.single (a :: xs))))

private def mulOnSpanList {α : Type} (A : DGAlg α) : List (F2Span α) → F2Span (List α)
  | [] => F2Span.zero
  | [_] => F2Span.zero
  | s₁ :: s₂ :: rest =>
    F2Span.add
      (F2Span.bind (A.mulSpan s₁ s₂) (fun ab =>
        F2Span.bind (expandList rest) (fun xs => F2Span.single (ab :: xs))))
      (F2Span.bind s₁ (fun a =>
        F2Span.bind (mulOnSpanList A (s₂ :: rest)) (fun xs => F2Span.single (a :: xs))))

private theorem expandList_dOnList {α : Type} (A : DGAlg α) (L : List (F2Span α)) :
    F2Span.bind (expandList L) A.dOnList = dOnSpanList A L := by
  induction L with
  | nil => rfl
  | cons s rest ih =>
    simp only [expandList, dOnSpanList]
    rw [bind_assoc]
    have h1 : ∀ a : α,
        F2Span.bind (F2Span.bind (expandList rest) (fun xs => F2Span.single (a :: xs))) A.dOnList =
        F2Span.add
          (F2Span.bind (A.d a) (fun a' =>
            F2Span.bind (expandList rest) (fun xs => F2Span.single (a' :: xs))))
          (F2Span.bind (dOnSpanList A rest) (fun xs' => F2Span.single (a :: xs'))) := by
      intro a
      rw [bind_assoc]
      simp only [bind_single, DGAlg.dOnList]
      rw [bind_add_fn, ← bind_assoc, ih, bind_swap (expandList rest) (A.d a)]
    rw [bind_congr s h1, bind_add_fn]
    congr 1
    rw [← bind_assoc]; rfl

private theorem expandList_mulOnList {α : Type} (A : DGAlg α) (L : List (F2Span α)) :
    F2Span.bind (expandList L) A.mulOnList = mulOnSpanList A L := by
  induction L with
  | nil => rfl
  | cons s₁ rest ih =>
    cases rest with
    | nil =>
      simp only [expandList, mulOnSpanList]
      rw [bind_assoc]
      have h : ∀ a : α,
          F2Span.bind (F2Span.bind (F2Span.single ([] : List α)) (fun xs => F2Span.single (a :: xs)))
            A.mulOnList = F2Span.zero := fun _ => rfl
      rw [bind_congr s₁ h, bind_zero_fn]
    | cons s₂ rest' =>
      simp only [expandList, mulOnSpanList]
      rw [bind_assoc]
      have h1 : ∀ a : α,
          F2Span.bind (F2Span.bind (F2Span.bind s₂ (fun b =>
            F2Span.bind (expandList rest') (fun xs => F2Span.single (b :: xs))))
            (fun xs => F2Span.single (a :: xs))) A.mulOnList =
          F2Span.add
            (F2Span.bind s₂ (fun b =>
              F2Span.bind (A.mul a b) (fun ab =>
                F2Span.bind (expandList rest') (fun xs => F2Span.single (ab :: xs)))))
            (F2Span.bind (mulOnSpanList A (s₂ :: rest')) (fun xs => F2Span.single (a :: xs))) := by
        intro a
        rw [bind_assoc]
        simp only [bind_single]
        rw [bind_assoc]
        have h2 : ∀ b : α,
            F2Span.bind (F2Span.bind (expandList rest') (fun xs => F2Span.single (b :: xs)))
              (fun ys => A.mulOnList (a :: ys)) =
            F2Span.add
              (F2Span.bind (A.mul a b) (fun ab =>
                F2Span.bind (expandList rest') (fun xs => F2Span.single (ab :: xs))))
              (F2Span.bind (F2Span.bind (expandList rest') (fun xs => A.mulOnList (b :: xs)))
                (fun r => F2Span.single (a :: r))) := by
          intro b
          rw [bind_assoc]
          simp only [bind_single, DGAlg.mulOnList]
          rw [bind_add_fn, ← bind_assoc, bind_swap (expandList rest') (A.mul a b)]
        rw [bind_congr s₂ h2, bind_add_fn]
        congr 1
        rw [← ih]
        simp only [expandList]
        rw [bind_assoc, bind_assoc]
        refine bind_congr s₂ (fun b => ?_)
        rw [bind_assoc, bind_assoc]
        refine bind_congr (expandList rest') (fun xs => ?_)
        simp only [bind_single]
      rw [bind_congr s₁ h1, bind_add_fn]
      congr 1
      unfold DGAlg.mulSpan
      rw [bind_assoc]
      refine bind_congr s₁ (fun a => ?_)
      rw [bind_assoc]

private theorem dOnSpanList_append_single {α : Type} (A : DGAlg α)
    (L : List (F2Span α)) (s : F2Span α) :
    dOnSpanList A (L ++ [s]) =
    F2Span.add
      (F2Span.bind (expandList L) (fun u =>
        F2Span.bind (A.dSpan s) (fun a => F2Span.single (u ++ [a]))))
      (F2Span.bind (dOnSpanList A L) (fun u =>
        F2Span.bind s (fun a => F2Span.single (u ++ [a])))) := by
  induction L with
  | nil =>
    simp only [List.nil_append, dOnSpanList, expandList, bind_zero, bind_single, bind_zero_fn, span_add_zero]
  | cons t rest ih =>
    simp only [List.cons_append, dOnSpanList, expandList, ih]
    have h1 : F2Span.bind (A.dSpan t) (fun a =>
          F2Span.bind (expandList (rest ++ [s])) (fun xs => F2Span.single (a :: xs))) =
        F2Span.bind (F2Span.bind (A.dSpan t) (fun a =>
          F2Span.bind (expandList rest) (fun xs => F2Span.single (a :: xs))))
          (fun u => F2Span.bind s (fun b => F2Span.single (u ++ [b]))) := by
      rw [bind_assoc]
      refine bind_congr (A.dSpan t) (fun a => ?_)
      rw [expandList_append, bind_assoc, bind_assoc]
      refine bind_congr (expandList rest) (fun u => ?_)
      simp only [expandList, bind_single, bind_assoc]
      refine bind_congr s (fun b => ?_)
      simp only [List.cons_append]
    have h2 : F2Span.bind t (fun a =>
          F2Span.bind (F2Span.add
            (F2Span.bind (expandList rest) (fun u =>
              F2Span.bind (A.dSpan s) (fun b => F2Span.single (u ++ [b]))))
            (F2Span.bind (dOnSpanList A rest) (fun u =>
              F2Span.bind s (fun b => F2Span.single (u ++ [b])))))
          (fun xs => F2Span.single (a :: xs))) =
        F2Span.add
          (F2Span.bind (F2Span.bind t (fun a =>
            F2Span.bind (expandList rest) (fun xs => F2Span.single (a :: xs))))
            (fun u => F2Span.bind (A.dSpan s) (fun b => F2Span.single (u ++ [b]))))
          (F2Span.bind (F2Span.bind t (fun a =>
            F2Span.bind (dOnSpanList A rest) (fun xs => F2Span.single (a :: xs))))
            (fun u => F2Span.bind s (fun b => F2Span.single (u ++ [b])))) := by
      have ha : ∀ a : α,
          F2Span.bind (F2Span.add
            (F2Span.bind (expandList rest) (fun u =>
              F2Span.bind (A.dSpan s) (fun b => F2Span.single (u ++ [b]))))
            (F2Span.bind (dOnSpanList A rest) (fun u =>
              F2Span.bind s (fun b => F2Span.single (u ++ [b])))))
            (fun xs => F2Span.single (a :: xs)) =
          F2Span.add
            (F2Span.bind (expandList rest) (fun u =>
              F2Span.bind (A.dSpan s) (fun b => F2Span.single (a :: (u ++ [b])))))
            (F2Span.bind (dOnSpanList A rest) (fun u =>
              F2Span.bind s (fun b => F2Span.single (a :: (u ++ [b]))))) := by
        intro a
        rw [bind_add, bind_assoc, bind_assoc]
        congr 1 <;> refine bind_congr _ (fun u => ?_) <;> (rw [bind_assoc]; simp only [bind_single])
      rw [bind_congr t ha, bind_add_fn]
      congr 1
      · rw [bind_assoc]; refine bind_congr t (fun a => ?_)
        rw [bind_assoc]; refine bind_congr (expandList rest) (fun u => ?_)
        rw [bind_single]; rfl
      · rw [bind_assoc]; refine bind_congr t (fun a => ?_)
        rw [bind_assoc]; refine bind_congr (dOnSpanList A rest) (fun u => ?_)
        rw [bind_single]; rfl
    rw [h1, h2, bind_add, span_add_comm]
    rw [span_add_assoc, span_add_comm (F2Span.bind (F2Span.bind t _) (fun u => F2Span.bind s _))]

private theorem mulOnSpanList_append_pair {α : Type} (A : DGAlg α)
    (L : List (F2Span α)) (t s : F2Span α) :
    mulOnSpanList A (L ++ [t, s]) =
    F2Span.add
      (F2Span.bind (mulOnSpanList A (L ++ [t])) (fun u =>
        F2Span.bind s (fun a => F2Span.single (u ++ [a]))))
      (F2Span.bind (expandList L) (fun u =>
        F2Span.bind (A.mulSpan t s) (fun ab => F2Span.single (u ++ [ab])))) := by
  induction L with
  | nil =>
    simp only [List.nil_append, mulOnSpanList, expandList, bind_zero, bind_single,
      bind_zero_fn, span_zero_add, span_add_zero]
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, mulOnSpanList, expandList]
      have h0 : F2Span.bind t (fun a => F2Span.bind F2Span.zero (fun xs => F2Span.single (a :: xs))) =
          F2Span.zero := by simp only [bind_zero, bind_zero_fn]
      have h1 : F2Span.bind x (fun a => F2Span.bind F2Span.zero (fun xs => F2Span.single (a :: xs))) =
          F2Span.zero := by simp only [bind_zero, bind_zero_fn]
      rw [h0, h1, span_add_zero, span_add_zero]
      congr 1
      · rw [bind_assoc]
        refine bind_congr (A.mulSpan x t) (fun ab => ?_)
        rw [bind_single, bind_assoc]
        refine bind_congr s (fun c => ?_)
        rw [bind_single]; rfl
      · rw [bind_assoc]
        refine bind_congr x (fun a => ?_)
        rw [bind_single, bind_assoc]
        refine bind_congr (A.mulSpan t s) (fun ab => ?_)
        rw [bind_single]; rfl
    | cons y rest' =>
      simp only [List.cons_append, mulOnSpanList]
      have hih : mulOnSpanList A (y :: (rest' ++ [t, s])) =
          F2Span.add
            (F2Span.bind (mulOnSpanList A (y :: (rest' ++ [t]))) (fun u =>
              F2Span.bind s (fun a => F2Span.single (u ++ [a]))))
            (F2Span.bind (expandList (y :: rest')) (fun u =>
              F2Span.bind (A.mulSpan t s) (fun ab => F2Span.single (u ++ [ab])))) := ih
      rw [hih]
      have hL1 : F2Span.bind (A.mulSpan x y) (fun ab =>
            F2Span.bind (expandList (rest' ++ [t, s])) (fun xs => F2Span.single (ab :: xs))) =
          F2Span.bind (F2Span.bind (A.mulSpan x y) (fun ab =>
            F2Span.bind (expandList (rest' ++ [t])) (fun xs => F2Span.single (ab :: xs))))
            (fun u => F2Span.bind s (fun c => F2Span.single (u ++ [c]))) := by
        rw [bind_assoc]
        refine bind_congr (A.mulSpan x y) (fun ab => ?_)
        have hsp : rest' ++ [t, s] = (rest' ++ [t]) ++ [s] := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hsp, expandList_append, bind_assoc, bind_assoc]
        refine bind_congr (expandList (rest' ++ [t])) (fun u => ?_)
        simp only [expandList, bind_single, bind_assoc]
        refine bind_congr s (fun c => ?_)
        simp only [List.cons_append]
      have hL2 : F2Span.bind x (fun a =>
            F2Span.bind (F2Span.add
              (F2Span.bind (mulOnSpanList A (y :: (rest' ++ [t]))) (fun u =>
                F2Span.bind s (fun c => F2Span.single (u ++ [c]))))
              (F2Span.bind (expandList (y :: rest')) (fun u =>
                F2Span.bind (A.mulSpan t s) (fun ab => F2Span.single (u ++ [ab])))))
            (fun xs => F2Span.single (a :: xs))) =
          F2Span.add
            (F2Span.bind (F2Span.bind x (fun a =>
              F2Span.bind (mulOnSpanList A (y :: (rest' ++ [t]))) (fun xs => F2Span.single (a :: xs))))
              (fun u => F2Span.bind s (fun c => F2Span.single (u ++ [c]))))
            (F2Span.bind (expandList (x :: y :: rest')) (fun u =>
              F2Span.bind (A.mulSpan t s) (fun ab => F2Span.single (u ++ [ab])))) := by
        have ha : ∀ a : α,
            F2Span.bind (F2Span.add
              (F2Span.bind (mulOnSpanList A (y :: (rest' ++ [t]))) (fun u =>
                F2Span.bind s (fun c => F2Span.single (u ++ [c]))))
              (F2Span.bind (expandList (y :: rest')) (fun u =>
                F2Span.bind (A.mulSpan t s) (fun ab => F2Span.single (u ++ [ab])))))
              (fun xs => F2Span.single (a :: xs)) =
            F2Span.add
              (F2Span.bind (mulOnSpanList A (y :: (rest' ++ [t]))) (fun u =>
                F2Span.bind s (fun c => F2Span.single (a :: (u ++ [c])))))
              (F2Span.bind (expandList (y :: rest')) (fun u =>
                F2Span.bind (A.mulSpan t s) (fun ab => F2Span.single (a :: (u ++ [ab]))))) := by
          intro a
          rw [bind_add, bind_assoc, bind_assoc]
          congr 1 <;> refine bind_congr _ (fun u => ?_) <;> (rw [bind_assoc]; simp only [bind_single])
        rw [bind_congr x ha, bind_add_fn]
        congr 1
        · rw [bind_assoc]; refine bind_congr x (fun a => ?_)
          rw [bind_assoc]; refine bind_congr (mulOnSpanList A (y :: (rest' ++ [t]))) (fun u => ?_)
          rw [bind_single]; rfl
        · change F2Span.bind x (fun a => F2Span.bind (expandList (y :: rest')) (fun u =>
              F2Span.bind (A.mulSpan t s) (fun ab => F2Span.single (a :: (u ++ [ab]))))) =
            F2Span.bind (F2Span.bind x (fun a => F2Span.bind (expandList (y :: rest')) (fun xs => F2Span.single (a :: xs))))
              (fun u => F2Span.bind (A.mulSpan t s) (fun ab => F2Span.single (u ++ [ab])))
          rw [bind_assoc]; refine bind_congr x (fun a => ?_)
          rw [bind_assoc]; refine bind_congr (expandList (y :: rest')) (fun u => ?_)
          rw [bind_single]; rfl
      rw [hL1, hL2, bind_add, span_add_assoc]

private def replaceOneSpan {α : Type} (g : List α → F2Span α) (f : List α → F2Span α) :
    List (List α) → F2Span (List α)
  | [] => F2Span.zero
  | b :: rest =>
    F2Span.add
      (F2Span.bind (expandList (rest.reverse.map f)) (fun u =>
        F2Span.bind (g b) (fun a => F2Span.single (u ++ [a]))))
      (F2Span.bind (replaceOneSpan g f rest) (fun u =>
        F2Span.bind (f b) (fun a => F2Span.single (u ++ [a]))))

private theorem replaceOneSpan_add {α : Type} (g₁ g₂ f : List α → F2Span α) (ps : List (List α)) :
    replaceOneSpan (fun b => F2Span.add (g₁ b) (g₂ b)) f ps =
    F2Span.add (replaceOneSpan g₁ f ps) (replaceOneSpan g₂ f ps) := by
  induction ps with
  | nil => exact (span_zero_add F2Span.zero).symm
  | cons b rest ih =>
    simp only [replaceOneSpan, ih]
    have h1 : F2Span.bind (expandList (rest.reverse.map f)) (fun u =>
          F2Span.bind (F2Span.add (g₁ b) (g₂ b)) (fun a => F2Span.single (u ++ [a]))) =
        F2Span.add
          (F2Span.bind (expandList (rest.reverse.map f)) (fun u =>
            F2Span.bind (g₁ b) (fun a => F2Span.single (u ++ [a]))))
          (F2Span.bind (expandList (rest.reverse.map f)) (fun u =>
            F2Span.bind (g₂ b) (fun a => F2Span.single (u ++ [a])))) := by
      rw [← bind_add_fn]
      exact bind_congr _ (fun u => bind_add (g₁ b) (g₂ b) _)
    rw [h1, bind_add, span_swap4]

private theorem replaceOneSpan_zero_on {α : Type} (g f : List α → F2Span α) (ps : List (List α))
    (h : ∀ b ∈ ps, g b = F2Span.zero) :
    replaceOneSpan g f ps = F2Span.zero := by
  induction ps with
  | nil => rfl
  | cons b rest ih =>
    simp only [replaceOneSpan]
    rw [h b (List.mem_cons_self ..), ih (fun b' hb' => h b' (List.mem_cons_of_mem b hb'))]
    simp only [bind_zero, bind_zero_fn, span_zero_add]

private theorem replaceOneSpan_dSpan {α : Type} (A : DGAlg α) (f : List α → F2Span α)
    (ps : List (List α)) :
    replaceOneSpan (fun b => A.dSpan (f b)) f ps = dOnSpanList A (ps.reverse.map f) := by
  induction ps with
  | nil => rfl
  | cons b rest ih =>
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      dOnSpanList_append_single, ← ih]
    rfl

private def expandRevHT {α : Type} (fH fT : List α → F2Span α) : List (List α) → F2Span (List α)
  | [] => F2Span.single []
  | h :: t =>
    F2Span.bind (expandList (t.reverse.map fT)) (fun u =>
      F2Span.bind (fH h) (fun a => F2Span.single (u ++ [a])))

private theorem expandRevHT_same {α : Type} (f : List α → F2Span α) (ps : List (List α)) :
    expandRevHT f f ps = expandList (ps.reverse.map f) := by
  cases ps with
  | nil => rfl
  | cons h t =>
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, expandList_append]
    simp only [expandRevHT, expandList]
    refine bind_congr (expandList (t.reverse.map f)) (fun u => ?_)
    rw [bind_assoc]
    refine bind_congr (f h) (fun a => ?_)
    rw [bind_single, bind_single]

private def mulRevHT {α : Type} (A : DGAlg α) (fH fT : List α → F2Span α) :
    List (List α) → F2Span (List α)
  | [] => F2Span.zero
  | [_] => F2Span.zero
  | h :: h2 :: t =>
    F2Span.add
      (F2Span.bind (mulOnSpanList A ((h2 :: t).reverse.map fT)) (fun u =>
        F2Span.bind (fH h) (fun a => F2Span.single (u ++ [a]))))
      (F2Span.bind (expandList (t.reverse.map fT)) (fun u =>
        F2Span.bind (A.mulSpan (fT h2) (fH h)) (fun ab => F2Span.single (u ++ [ab]))))

private theorem mulRevHT_same {α : Type} (A : DGAlg α) (f : List α → F2Span α) (ps : List (List α)) :
    mulRevHT A f f ps = mulOnSpanList A (ps.reverse.map f) := by
  cases ps with
  | nil => rfl
  | cons h rest =>
    cases rest with
    | nil => rfl
    | cons h2 t =>
      simp only [mulRevHT]
      have hrev : (h :: h2 :: t).reverse.map f = (t.reverse.map f) ++ [f h2, f h] := by
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.cons_append, List.nil_append]
      have hrev2 : (h2 :: t).reverse.map f = (t.reverse.map f) ++ [f h2] := by
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [hrev, mulOnSpanList_append_pair, hrev2]

private def replaceOneHT {α : Type} (gH gT fH fT : List α → F2Span α) :
    List (List α) → F2Span (List α)
  | [] => F2Span.zero
  | h :: t =>
    F2Span.add
      (F2Span.bind (expandList (t.reverse.map fT)) (fun u =>
        F2Span.bind (gH h) (fun a => F2Span.single (u ++ [a]))))
      (F2Span.bind (replaceOneSpan gT fT t) (fun u =>
        F2Span.bind (fH h) (fun a => F2Span.single (u ++ [a]))))

private theorem sum_mulRevHT_eq_splitMul {α : Type} (A : DGAlg α) (xs : List α)
    (fH fT : List α → F2Span α) :
    F2Span.sumList ((partAll xs).map (mulRevHT A fH fT)) =
    F2Span.sumList ((partAll xs).map (replaceOneHT
      (fun h => F2Span.sumList ((listNonEmptySplits h).map fun q => A.mulSpan (fT q.2) (fH q.1)))
      (fun b => F2Span.sumList ((listNonEmptySplits b).map fun q => A.mulSpan (fT q.2) (fT q.1)))
      fH fT)) := by
  induction xs generalizing fH fT with
  | nil =>
    simp only [partAll, List.map_cons, List.map_nil, mulRevHT, replaceOneHT,
      sumList_cons, sumList_nil]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [partAll, listNonEmptyPartitions, List.map_cons, List.map_nil,
        mulRevHT, replaceOneHT, listNonEmptySplits, sumList_cons, sumList_nil,
        replaceOneSpan, bind_zero, bind_zero_fn, span_zero_add]
    | cons b ys =>
      rw [partAll_cons_cons, List.map_append, List.map_append, sumList_append, sumList_append,
        List.map_map, List.map_map, List.map_map, List.map_map]
      simp only [Function.comp_def]
      -- Simplify Part 1 ([a] :: p) on LHS
      have hL1 : F2Span.sumList ((partAll (b :: ys)).map fun p => mulRevHT A fH fT ([a] :: p)) =
          F2Span.add
            (F2Span.sumList ((partAll (b :: ys)).map fun p =>
              F2Span.bind (mulOnSpanList A (p.reverse.map fT)) (fun u =>
                F2Span.bind (fH [a]) (fun c => F2Span.single (u ++ [c])))))
            (F2Span.sumList ((partAll (b :: ys)).map fun p =>
              match p with
              | [] => F2Span.zero
              | h :: t => F2Span.bind (expandList (t.reverse.map fT)) (fun u =>
                  F2Span.bind (A.mulSpan (fT h) (fH [a])) (fun ab => F2Span.single (u ++ [ab]))))) := by
        rw [← sumList_map_add]
        refine sumList_map_congr _ (fun p hp => ?_)
        cases p with
        | nil => exact absurd rfl (partAll_nonempty_elems b ys [] hp)
        | cons h t => rfl
      -- First piece of hL1 equals Part 1 ([a] :: p) on RHS via IH (fT, fT)
      have hL1a : F2Span.sumList ((partAll (b :: ys)).map fun p =>
            F2Span.bind (mulOnSpanList A (p.reverse.map fT)) (fun u =>
              F2Span.bind (fH [a]) (fun c => F2Span.single (u ++ [c])))) =
          F2Span.sumList ((partAll (b :: ys)).map fun p =>
            replaceOneHT
              (fun h => F2Span.sumList ((listNonEmptySplits h).map fun q => A.mulSpan (fT q.2) (fH q.1)))
              (fun blk => F2Span.sumList ((listNonEmptySplits blk).map fun q => A.mulSpan (fT q.2) (fT q.1)))
              fH fT ([a] :: p)) := by
        have hih := ih fT fT
        have hmul_same : F2Span.sumList ((partAll (b :: ys)).map (mulRevHT A fT fT)) =
            F2Span.sumList ((partAll (b :: ys)).map fun p => mulOnSpanList A (p.reverse.map fT)) :=
          sumList_map_congr _ (fun p _ => mulRevHT_same A fT p)
        have hrep_same : F2Span.sumList ((partAll (b :: ys)).map (replaceOneHT
            (fun h => F2Span.sumList ((listNonEmptySplits h).map fun q => A.mulSpan (fT q.2) (fT q.1)))
            (fun blk => F2Span.sumList ((listNonEmptySplits blk).map fun q => A.mulSpan (fT q.2) (fT q.1)))
            fT fT)) =
            F2Span.sumList ((partAll (b :: ys)).map (replaceOneSpan
              (fun blk => F2Span.sumList ((listNonEmptySplits blk).map fun q => A.mulSpan (fT q.2) (fT q.1)))
              fT)) := by
          refine sumList_map_congr _ (fun p _ => ?_)
          cases p <;> rfl
        rw [hmul_same, hrep_same] at hih
        rw [← sumList_bind_map, hih, sumList_bind_map]
        refine sumList_map_congr _ (fun p _ => ?_)
        simp only [replaceOneHT, listNonEmptySplits, List.map_nil, sumList_nil,
          bind_zero, bind_zero_fn, span_zero_add]
      -- Part 2 (consHead a p) on LHS via IH (fun l => fH (a :: l), fT)
      have hL2 : F2Span.sumList ((partAll (b :: ys)).map fun p => mulRevHT A fH fT (consHead a p)) =
          F2Span.sumList ((partAll (b :: ys)).map (replaceOneHT
            (fun h => F2Span.sumList ((listNonEmptySplits h).map fun q => A.mulSpan (fT q.2) (fH (a :: q.1))))
            (fun blk => F2Span.sumList ((listNonEmptySplits blk).map fun q => A.mulSpan (fT q.2) (fT q.1)))
            (fun l => fH (a :: l)) fT)) := by
        rw [← ih (fun l => fH (a :: l)) fT]
        refine sumList_map_congr _ (fun p hp => ?_)
        cases p with
        | nil => exact absurd rfl (partAll_nonempty_elems b ys [] hp)
        | cons h t =>
          cases t <;> rfl
      -- Combine leftover of hL1 + hL2 to get Part 2 on RHS
      have hR2 : F2Span.add
          (F2Span.sumList ((partAll (b :: ys)).map fun p =>
            match p with
            | [] => F2Span.zero
            | h :: t => F2Span.bind (expandList (t.reverse.map fT)) (fun u =>
                F2Span.bind (A.mulSpan (fT h) (fH [a])) (fun ab => F2Span.single (u ++ [ab])))))
          (F2Span.sumList ((partAll (b :: ys)).map (replaceOneHT
            (fun h => F2Span.sumList ((listNonEmptySplits h).map fun q => A.mulSpan (fT q.2) (fH (a :: q.1))))
            (fun blk => F2Span.sumList ((listNonEmptySplits blk).map fun q => A.mulSpan (fT q.2) (fT q.1)))
            (fun l => fH (a :: l)) fT))) =
          F2Span.sumList ((partAll (b :: ys)).map fun p =>
            replaceOneHT
              (fun h => F2Span.sumList ((listNonEmptySplits h).map fun q => A.mulSpan (fT q.2) (fH q.1)))
              (fun blk => F2Span.sumList ((listNonEmptySplits blk).map fun q => A.mulSpan (fT q.2) (fT q.1)))
              fH fT (consHead a p)) := by
        rw [← sumList_map_add]
        refine sumList_map_congr _ (fun p hp => ?_)
        cases p with
        | nil => exact absurd rfl (partAll_nonempty_elems b ys [] hp)
        | cons h t =>
          have hne : h ≠ [] := partAll_blocks_nonempty (b :: ys) (h :: t) hp h (List.mem_cons_self ..)
          cases h with
          | nil => exact absurd rfl hne
          | cons c cs =>
            simp only [consHead, replaceOneHT, listNonEmptySplits, List.map_cons,
              List.map_map, Function.comp_def, sumList_cons]
            rw [← span_add_assoc]
            congr 1
            rw [← bind_add_fn]
            refine bind_congr (expandList (t.reverse.map fT)) (fun u => ?_)
            rw [bind_add]
      rw [hL1, hL1a, hL2, span_add_assoc, hR2]

private theorem dOnList_nonempty {α β : Type} (A : DGAlg α) (a : α) (xs : List α)
    (F G : List α → F2Span β) (h : ∀ ys, ys ≠ [] → F ys = G ys) :
    F2Span.bind (A.dOnList (a :: xs)) F = F2Span.bind (A.dOnList (a :: xs)) G := by
  simp only [DGAlg.dOnList, bind_add, bind_assoc]
  congr 1
  · refine bind_congr (A.d a) (fun a' => ?_)
    rw [bind_single, bind_single]
    exact h (a' :: xs) (by intro hc; cases hc)
  · refine bind_congr (A.dOnList xs) (fun xs' => ?_)
    rw [bind_single, bind_single]
    exact h (a :: xs') (by intro hc; cases hc)

private theorem mulOnList_nonempty {α β : Type} (A : DGAlg α) (a b : α) (xs : List α)
    (F G : List α → F2Span β) (h : ∀ ys, ys ≠ [] → F ys = G ys) :
    F2Span.bind (A.mulOnList (a :: b :: xs)) F = F2Span.bind (A.mulOnList (a :: b :: xs)) G := by
  simp only [DGAlg.mulOnList, bind_add, bind_assoc]
  congr 1
  · refine bind_congr (A.mul a b) (fun ab => ?_)
    rw [bind_single, bind_single]
    exact h (ab :: xs) (by intro hc; cases hc)
  · refine bind_congr (A.mulOnList (b :: xs)) (fun r => ?_)
    rw [bind_single, bind_single]
    exact h (a :: r) (by intro hc; cases hc)

private theorem sum_dOnList_partAll {α : Type} (A : DGAlg α) (xs : List α)
    (fH fT : List α → F2Span α) :
    F2Span.bind (A.dOnList xs) (fun xs' =>
      F2Span.sumList ((partAll xs').map (expandRevHT fH fT))) =
    F2Span.sumList ((partAll xs).map (replaceOneHT
      (fun h => F2Span.bind (A.dOnList h) fH)
      (fun b => F2Span.bind (A.dOnList b) fT)
      fH fT)) := by
  induction xs generalizing fH fT with
  | nil =>
    simp only [DGAlg.dOnList, bind_zero, partAll, List.map_cons, List.map_nil,
      replaceOneHT, sumList_cons, sumList_nil, span_add_zero]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [DGAlg.dOnList, bind_zero, bind_assoc, bind_single, span_add_zero,
        partAll, listNonEmptyPartitions, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        expandRevHT, replaceOneHT, replaceOneSpan, List.reverse_nil, expandList]
    | cons b ys =>
      have hd_step : A.dOnList (a :: b :: ys) =
          F2Span.add
            (F2Span.bind (A.d a) (fun a' => F2Span.single (a' :: b :: ys)))
            (F2Span.bind (A.dOnList (b :: ys)) (fun zs => F2Span.single (a :: zs))) := rfl
      rw [hd_step, bind_add, bind_assoc, bind_assoc]
      simp only [bind_single]
      -- First term: a' :: b :: ys
      have hT1 : F2Span.bind (A.d a) (fun a' =>
            F2Span.sumList ((partAll (a' :: b :: ys)).map (expandRevHT fH fT))) =
          F2Span.add
            (F2Span.sumList ((partAll (b :: ys)).map fun p =>
              F2Span.bind (expandList (p.reverse.map fT)) (fun u =>
                F2Span.bind (F2Span.bind (A.d a) (fun a' => fH [a'])) (fun c => F2Span.single (u ++ [c])))))
            (F2Span.sumList ((partAll (b :: ys)).map fun p =>
              match p with
              | [] => F2Span.zero
              | h :: t => F2Span.bind (expandList (t.reverse.map fT)) (fun u =>
                  F2Span.bind (F2Span.bind (A.d a) (fun a' => fH (a' :: h))) (fun c => F2Span.single (u ++ [c]))))) := by
        have hstep1 : ∀ a' : α,
            F2Span.sumList ((partAll (a' :: b :: ys)).map (expandRevHT fH fT)) =
            F2Span.add
              (F2Span.sumList ((partAll (b :: ys)).map fun p => expandRevHT fH fT ([a'] :: p)))
              (F2Span.sumList ((partAll (b :: ys)).map fun p => expandRevHT fH fT (consHead a' p))) := by
          intro a'
          rw [partAll_cons_cons, List.map_append, sumList_append, List.map_map, List.map_map]
          rfl
        rw [bind_congr (A.d a) hstep1, bind_add_fn, bind_sumList, bind_sumList]
        congr 1
        · refine sumList_map_congr _ (fun p _ => ?_)
          simp only [expandRevHT]
          rw [bind_swap (A.d a) (expandList (p.reverse.map fT))]
          refine bind_congr (expandList (p.reverse.map fT)) (fun u => ?_)
          rw [bind_assoc]
        · refine sumList_map_congr _ (fun p hp => ?_)
          cases p with
          | nil => exact absurd rfl (partAll_nonempty_elems b ys [] hp)
          | cons h t =>
            simp only [consHead, expandRevHT]
            rw [bind_swap (A.d a) (expandList (t.reverse.map fT))]
            refine bind_congr (expandList (t.reverse.map fT)) (fun u => ?_)
            rw [bind_assoc]
      -- Second term: a :: zs (where zs comes from dOnList (b :: ys), hence zs ≠ [])
      have hT2 : F2Span.bind (A.dOnList (b :: ys)) (fun zs =>
            F2Span.sumList ((partAll (a :: zs)).map (expandRevHT fH fT))) =
          F2Span.add
            (F2Span.sumList ((partAll (b :: ys)).map fun p =>
              F2Span.bind (replaceOneSpan (fun blk => F2Span.bind (A.dOnList blk) fT) fT p)
                (fun u => F2Span.bind (fH [a]) (fun c => F2Span.single (u ++ [c])))))
            (F2Span.sumList ((partAll (b :: ys)).map (replaceOneHT
              (fun h => F2Span.bind (A.dOnList h) (fun l => fH (a :: l)))
              (fun blk => F2Span.bind (A.dOnList blk) fT)
              (fun l => fH (a :: l)) fT))) := by
        have hstep2 : ∀ zs : List α, zs ≠ [] →
            F2Span.sumList ((partAll (a :: zs)).map (expandRevHT fH fT)) =
            F2Span.add
              (F2Span.bind (F2Span.sumList ((partAll zs).map (expandRevHT fT fT)))
                (fun u => F2Span.bind (fH [a]) (fun c => F2Span.single (u ++ [c]))))
              (F2Span.sumList ((partAll zs).map (expandRevHT (fun l => fH (a :: l)) fT))) := by
          intro zs hne
          cases zs with
          | nil => exact absurd rfl hne
          | cons z zs' =>
            rw [partAll_cons_cons, List.map_append, sumList_append, List.map_map, List.map_map]
            congr 1
            · rw [sumList_bind_map]
              refine sumList_map_congr _ (fun p _ => ?_)
              rw [expandRevHT_same]; rfl
            · refine sumList_map_congr _ (fun p hp => ?_)
              cases p with
              | nil => exact absurd rfl (partAll_nonempty_elems z zs' [] hp)
              | cons h t => rfl
        rw [dOnList_nonempty A b ys _ _ hstep2, bind_add_fn]
        congr 1
        · rw [← bind_assoc, ih fT fT, sumList_bind_map]
          refine sumList_map_congr _ (fun p _ => ?_)
          cases p <;> rfl
        · exact ih (fun l => fH (a :: l)) fT
      -- Assemble RHS
      rw [hT1, hT2, partAll_cons_cons, List.map_append, sumList_append, List.map_map, List.map_map]
      simp only [Function.comp_def]
      rw [span_swap4]
      congr 1
      · rw [← sumList_map_add]
        refine sumList_map_congr _ (fun p _ => ?_)
        simp only [replaceOneHT, DGAlg.dOnList, bind_zero, bind_assoc, bind_single, span_add_zero]
      · rw [← sumList_map_add]
        refine sumList_map_congr _ (fun p hp => ?_)
        cases p with
        | nil => exact absurd rfl (partAll_nonempty_elems b ys [] hp)
        | cons h t =>
          simp only [consHead, replaceOneHT]
          rw [← span_add_assoc]
          congr 1
          rw [← bind_add_fn]
          refine bind_congr (expandList (t.reverse.map fT)) (fun u => ?_)
          simp only [DGAlg.dOnList, bind_add, bind_assoc, bind_single]

private theorem sum_mulOnList_partAll {α : Type} (A : DGAlg α) (xs : List α)
    (fH fT : List α → F2Span α) :
    F2Span.bind (A.mulOnList xs) (fun xs' =>
      F2Span.sumList ((partAll xs').map (expandRevHT fH fT))) =
    F2Span.sumList ((partAll xs).map (replaceOneHT
      (fun h => F2Span.bind (A.mulOnList h) fH)
      (fun b => F2Span.bind (A.mulOnList b) fT)
      fH fT)) := by
  induction xs generalizing fH fT with
  | nil =>
    simp only [DGAlg.mulOnList, bind_zero, partAll, List.map_cons, List.map_nil,
      replaceOneHT, sumList_cons, sumList_nil, span_add_zero]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [DGAlg.mulOnList, bind_zero, partAll, listNonEmptyPartitions, List.map_cons,
        List.map_nil, sumList_cons, sumList_nil, replaceOneHT, replaceOneSpan,
        bind_zero_fn, span_zero_add]
    | cons b ys =>
      have hm_step : A.mulOnList (a :: b :: ys) =
          F2Span.add
            (F2Span.bind (A.mul a b) (fun ab => F2Span.single (ab :: ys)))
            (F2Span.bind (A.mulOnList (b :: ys)) (fun zs => F2Span.single (a :: zs))) := rfl
      rw [hm_step, bind_add, bind_assoc, bind_assoc]
      simp only [bind_single]
      -- First term: ab :: ys -> rewrite partAll (ab :: ys) via partAll_replace_head ab b ys
      have hT1 : F2Span.bind (A.mul a b) (fun ab =>
            F2Span.sumList ((partAll (ab :: ys)).map (expandRevHT fH fT))) =
          F2Span.sumList ((partAll (b :: ys)).map fun p =>
            match p with
            | (_ :: h') :: t => F2Span.bind (expandList (t.reverse.map fT)) (fun u =>
                F2Span.bind (F2Span.bind (A.mul a b) (fun ab => fH (ab :: h')))
                  (fun c => F2Span.single (u ++ [c])))
            | _ => F2Span.zero) := by
        have hstep1 : ∀ ab : α,
            F2Span.sumList ((partAll (ab :: ys)).map (expandRevHT fH fT)) =
            F2Span.sumList ((partAll (b :: ys)).map fun p =>
              match p with
              | (_ :: h') :: t => F2Span.bind (expandList (t.reverse.map fT)) (fun u =>
                  F2Span.bind (fH (ab :: h')) (fun c => F2Span.single (u ++ [c])))
              | _ => F2Span.zero) := by
          intro ab
          rw [partAll_replace_head ab b ys, List.map_map]
          refine sumList_map_congr _ (fun p hp => ?_)
          rcases partAll_head_cons b ys p hp with ⟨h', t, rfl⟩
          rfl
        rw [bind_congr (A.mul a b) hstep1, bind_sumList]
        refine sumList_map_congr _ (fun p hp => ?_)
        rcases partAll_head_cons b ys p hp with ⟨h', t, rfl⟩
        rw [bind_swap (A.mul a b) (expandList (t.reverse.map fT))]
        refine bind_congr (expandList (t.reverse.map fT)) (fun u => ?_)
        rw [bind_assoc]
      -- Second term: a :: zs (zs from A.mulOnList (b :: ys))
      have hT2 : F2Span.bind (A.mulOnList (b :: ys)) (fun zs =>
            F2Span.sumList ((partAll (a :: zs)).map (expandRevHT fH fT))) =
          F2Span.add
            (F2Span.sumList ((partAll (b :: ys)).map fun p =>
              F2Span.bind (replaceOneSpan (fun blk => F2Span.bind (A.mulOnList blk) fT) fT p)
                (fun u => F2Span.bind (fH [a]) (fun c => F2Span.single (u ++ [c])))))
            (F2Span.sumList ((partAll (b :: ys)).map (replaceOneHT
              (fun h => F2Span.bind (A.mulOnList h) (fun l => fH (a :: l)))
              (fun blk => F2Span.bind (A.mulOnList blk) fT)
              (fun l => fH (a :: l)) fT))) := by
        cases ys with
        | nil =>
          simp only [DGAlg.mulOnList, bind_zero, partAll, listNonEmptyPartitions,
            List.map_cons, List.map_nil, sumList_cons, sumList_nil, replaceOneSpan,
            replaceOneHT, bind_zero_fn, span_zero_add]
        | cons c zs' =>
          have hstep2 : ∀ zs : List α, zs ≠ [] →
              F2Span.sumList ((partAll (a :: zs)).map (expandRevHT fH fT)) =
              F2Span.add
                (F2Span.bind (F2Span.sumList ((partAll zs).map (expandRevHT fT fT)))
                  (fun u => F2Span.bind (fH [a]) (fun d => F2Span.single (u ++ [d]))))
                (F2Span.sumList ((partAll zs).map (expandRevHT (fun l => fH (a :: l)) fT))) := by
            intro zs hne
            cases zs with
            | nil => exact absurd rfl hne
            | cons z zs'' =>
              rw [partAll_cons_cons, List.map_append, sumList_append, List.map_map, List.map_map]
              congr 1
              · rw [sumList_bind_map]
                refine sumList_map_congr _ (fun p _ => ?_)
                rw [expandRevHT_same]; rfl
              · refine sumList_map_congr _ (fun p hp => ?_)
                cases p with
                | nil => exact absurd rfl (partAll_nonempty_elems z zs'' [] hp)
                | cons h t => rfl
          rw [mulOnList_nonempty A b c zs' _ _ hstep2, bind_add_fn]
          congr 1
          · rw [← bind_assoc, ih fT fT, sumList_bind_map]
            refine sumList_map_congr _ (fun p _ => ?_)
            cases p <;> rfl
          · exact ih (fun l => fH (a :: l)) fT
      -- Assemble RHS
      rw [hT1, hT2, partAll_cons_cons, List.map_append, sumList_append, List.map_map, List.map_map]
      simp only [Function.comp_def]
      have hrearr3 : ∀ X Y Z : F2Span (List α),
          F2Span.add X (F2Span.add Y Z) = F2Span.add Y (F2Span.add X Z) := by
        intro X Y Z; rw [← span_add_assoc, span_add_comm X Y, span_add_assoc]
      rw [hrearr3]
      congr 1
      · refine sumList_map_congr _ (fun p _ => ?_)
        simp only [replaceOneHT, DGAlg.mulOnList, bind_zero, bind_zero_fn, span_zero_add]
      · rw [← sumList_map_add]
        refine sumList_map_congr _ (fun p hp => ?_)
        rcases partAll_head_cons b ys p hp with ⟨h', t, rfl⟩
        simp only [consHead, replaceOneHT]
        rw [← span_add_assoc]
        congr 1
        rw [← bind_add_fn]
        refine bind_congr (expandList (t.reverse.map fT)) (fun u => ?_)
        simp only [DGAlg.mulOnList, bind_add, bind_assoc, bind_single]

private theorem pullback_isRightAInfMod {α μ : Type} {A : DGAlg α}
    (f : AInfOpHom A) (M : LeftAInfMod A μ) :
    IsRightAInfMod A (pullbackRact f M) := by
  intro m xs
  -- Rewrite the split sum using partAll_splits_eq
  have h1 : F2Span.sumList ((listSplits xs).map fun p =>
      F2Span.bind (pullbackRact f M m p.1) (fun m' => pullbackRact f M m' p.2)) =
      F2Span.sumList ((partAll xs).map fun ps =>
        F2Span.bind (expandList (ps.reverse.map f.f)) (fun as =>
          F2Span.sumList ((listSplits as).map fun r =>
            F2Span.bind (M.act r.2 m) (fun m' => M.act r.1 m')))) := by
    have hL : ∀ p : List α × List α,
        F2Span.bind (pullbackRact f M m p.1) (fun m' => pullbackRact f M m' p.2) =
        F2Span.sumList ((partAll p.1).map fun ps1 =>
          F2Span.sumList ((partAll p.2).map fun ps2 =>
            F2Span.bind (expandList (ps1.reverse.map f.f)) (fun as1 =>
              F2Span.bind (expandList (ps2.reverse.map f.f)) (fun as2 =>
                F2Span.bind (M.act as1 m) (fun m' => M.act as2 m'))))) := by
      intro p
      rw [partAll_pullback f M m p.1, sumList_bind_map]
      refine sumList_map_congr _ (fun ps1 _ => ?_)
      have hinner : ∀ as1 : List α,
          F2Span.bind (M.act as1 m) (fun m' => pullbackRact f M m' p.2) =
          F2Span.sumList ((partAll p.2).map fun ps2 =>
            F2Span.bind (expandList (ps2.reverse.map f.f)) (fun as2 =>
              F2Span.bind (M.act as1 m) (fun m' => M.act as2 m'))) := by
        intro as1
        have hfn : (fun m' => pullbackRact f M m' p.2) =
            (fun m' => F2Span.sumList ((partAll p.2).map fun ps2 =>
              F2Span.bind (expandList (ps2.reverse.map f.f)) (fun as2 => M.act as2 m'))) := by
          funext m'; exact partAll_pullback f M m' p.2
        rw [hfn, bind_sumList]
        refine sumList_map_congr _ (fun ps2 _ => ?_)
        rw [bind_swap (M.act as1 m) (expandList (ps2.reverse.map f.f))]
      rw [bind_assoc, bind_congr (expandList (ps1.reverse.map f.f)) hinner, bind_sumList]
    rw [sumList_map_congr _ (fun p _ => hL p), partAll_splits_eq]
    refine sumList_map_congr _ (fun ps _ => ?_)
    rw [expandList_splits (ps.reverse.map f.f) (fun u v => F2Span.bind (M.act v m) (fun m' => M.act u m'))]
    rw [listSplits_map f.f ps.reverse (fun u v => F2Span.bind (expandList u) (fun as1 =>
      F2Span.bind (expandList v) (fun as2 => F2Span.bind (M.act as2 m) (fun m' => M.act as1 m'))))]
    rw [listSplits_reverse ps (fun u v => F2Span.bind (expandList (u.map f.f)) (fun as1 =>
      F2Span.bind (expandList (v.map f.f)) (fun as2 => F2Span.bind (M.act as2 m) (fun m' => M.act as1 m'))))]
    refine sumList_map_congr _ (fun q _ => ?_)
    rw [bind_swap (expandList (q.1.reverse.map f.f)) (expandList (q.2.reverse.map f.f))]
  -- Use M.ainf_eq on each as to convert h1 into bind (barIntDiff as) (M.act · m)
  have h2 : F2Span.sumList ((partAll xs).map fun ps =>
      F2Span.bind (expandList (ps.reverse.map f.f)) (fun as =>
        F2Span.sumList ((listSplits as).map fun r =>
          F2Span.bind (M.act r.2 m) (fun m' => M.act r.1 m')))) =
      F2Span.sumList ((partAll xs).map fun ps =>
        F2Span.bind (F2Span.bind (expandList (ps.reverse.map f.f)) A.barIntDiff)
          (fun as' => M.act as' m)) := by
    refine sumList_map_congr _ (fun ps _ => ?_)
    rw [bind_assoc]
    refine bind_congr (expandList (ps.reverse.map f.f)) (fun as => ?_)
    exact (span_add_eq_zero_iff _ _).mp (M.ainf_eq as m)
  -- Expand bind (expandList (ps.reverse.map f.f)) A.barIntDiff into dOnSpanList + mulOnSpanList
  have h3 : F2Span.sumList ((partAll xs).map fun ps =>
      F2Span.bind (expandList (ps.reverse.map f.f)) A.barIntDiff) =
      F2Span.add
        (F2Span.sumList ((partAll xs).map (replaceOneSpan (fun b => A.dSpan (f.f b)) f.f)))
        (F2Span.sumList ((partAll xs).map (replaceOneSpan
          (fun b => F2Span.sumList ((listNonEmptySplits b).map fun q => A.mulSpan (f.f q.2) (f.f q.1)))
          f.f))) := by
    have hstep : ∀ ps : List (List α),
        F2Span.bind (expandList (ps.reverse.map f.f)) A.barIntDiff =
        F2Span.add (replaceOneSpan (fun b => A.dSpan (f.f b)) f.f ps)
                   (mulRevHT A f.f f.f ps) := by
      intro ps
      change F2Span.bind (expandList (ps.reverse.map f.f))
        (fun as => F2Span.add (A.dOnList as) (A.mulOnList as)) = _
      rw [bind_add_fn, expandList_dOnList, expandList_mulOnList,
        replaceOneSpan_dSpan, mulRevHT_same]
    rw [sumList_map_congr _ (fun ps _ => hstep ps), sumList_map_add, sum_mulRevHT_eq_splitMul]
    congr 1
    refine sumList_map_congr _ (fun ps _ => ?_)
    cases ps <;> rfl
  -- Expand bind (A.barIntDiff xs) (pullbackRact f M m) via sum_dOnList_partAll + sum_mulOnList_partAll
  have h4 : F2Span.bind (A.barIntDiff xs) (fun xs' =>
      F2Span.sumList ((partAll xs').map fun ps => expandList (ps.reverse.map f.f))) =
      F2Span.sumList ((partAll xs).map (replaceOneSpan (fun b => F2Span.bind (A.barIntDiff b) f.f) f.f)) := by
    have hsame : ∀ xs' : List α,
        F2Span.sumList ((partAll xs').map fun ps => expandList (ps.reverse.map f.f)) =
        F2Span.sumList ((partAll xs').map (expandRevHT f.f f.f)) :=
      fun xs' => sumList_map_congr _ (fun ps _ => (expandRevHT_same f.f ps).symm)
    rw [bind_congr (A.barIntDiff xs) hsame]
    unfold DGAlg.barIntDiff
    rw [bind_add, sum_dOnList_partAll, sum_mulOnList_partAll]
    have hd_same : F2Span.sumList ((partAll xs).map (replaceOneHT
        (fun h => F2Span.bind (A.dOnList h) f.f) (fun b => F2Span.bind (A.dOnList b) f.f) f.f f.f)) =
        F2Span.sumList ((partAll xs).map (replaceOneSpan (fun b => F2Span.bind (A.dOnList b) f.f) f.f)) :=
      sumList_map_congr _ (fun ps _ => by cases ps <;> rfl)
    have hm_same : F2Span.sumList ((partAll xs).map (replaceOneHT
        (fun h => F2Span.bind (A.mulOnList h) f.f) (fun b => F2Span.bind (A.mulOnList b) f.f) f.f f.f)) =
        F2Span.sumList ((partAll xs).map (replaceOneSpan (fun b => F2Span.bind (A.mulOnList b) f.f) f.f)) :=
      sumList_map_congr _ (fun ps _ => by cases ps <;> rfl)
    rw [hd_same, hm_same, ← sumList_map_add]
    refine sumList_map_congr _ (fun ps _ => ?_)
    rw [← replaceOneSpan_add]
    have hfn : (fun b => F2Span.add (F2Span.bind (A.dOnList b) f.f) (F2Span.bind (A.mulOnList b) f.f)) =
        (fun b => F2Span.bind (A.barIntDiff b) f.f) := by
      funext b; unfold DGAlg.barIntDiff; exact (bind_add _ _ _).symm
    rw [hfn]; rfl
  -- Combine h3 + h4 = 0 via f.ainf_eq on every block of every ps ∈ partAll xs
  have hsum_zero : F2Span.add
      (F2Span.sumList ((partAll xs).map fun ps =>
        F2Span.bind (expandList (ps.reverse.map f.f)) A.barIntDiff))
      (F2Span.bind (A.barIntDiff xs) (fun xs' =>
        F2Span.sumList ((partAll xs').map fun ps => expandList (ps.reverse.map f.f)))) =
      F2Span.zero := by
    rw [h3, h4]
    rw [span_add_comm (F2Span.sumList ((partAll xs).map (replaceOneSpan (fun b => A.dSpan (f.f b)) f.f)))]
    rw [span_add_assoc]
    rw [span_add_comm (F2Span.sumList ((partAll xs).map (replaceOneSpan (fun b => A.dSpan (f.f b)) f.f)))]
    rw [← span_add_assoc, ← sumList_map_add, ← sumList_map_add]
    refine sumList_map_zero_of _ (fun ps hps => ?_)
    rw [← replaceOneSpan_add, ← replaceOneSpan_add]
    refine replaceOneSpan_zero_on _ _ ps (fun b hb => ?_)
    have hne : b ≠ [] := partAll_blocks_nonempty xs ps hps b hb
    have hf := f.ainf_eq b hne
    have hrot : ∀ X Y Z : F2Span α, F2Span.add (F2Span.add X Y) Z = F2Span.zero →
        F2Span.add (F2Span.add Z Y) X = F2Span.zero := by
      intro X Y Z h
      rw [span_add_comm Z Y, span_add_assoc, span_add_comm Z X, ← span_add_assoc, span_add_comm Y X]
      exact h
    exact hrot _ _ _ hf
  -- Bind hsum_zero with (fun as => M.act as m)
  rw [h1, h2]
  have hR : F2Span.bind (A.barIntDiff xs) (fun xs' => pullbackRact f M m xs') =
      F2Span.bind (F2Span.bind (A.barIntDiff xs) (fun xs' =>
        F2Span.sumList ((partAll xs').map fun ps => expandList (ps.reverse.map f.f))))
        (fun as => M.act as m) := by
    rw [bind_assoc]
    refine bind_congr (A.barIntDiff xs) (fun xs' => ?_)
    rw [partAll_pullback, sumList_bind_map]
  rw [hR, ← sumList_bind_map, ← bind_add, hsum_zero, bind_zero]

private theorem pullback_strict_dg {α μ : Type} {A : DGAlg α}
    (f : AInfOpHom A) (M : LeftAInfMod A μ) (hstrict : M.IsStrictDG)
    (m : μ) (xs : List α) (hne : xs ≠ []) :
    pullbackRact f M m xs = F2Span.bind (f.f xs) (fun a => M.act [a] m) := by
  -- For any partition ps of xs with length >= 2, expandList (ps.reverse.map f.f) produces lists of length >= 2,
  -- on which M.act vanishes by hstrict. Only the single-block partition [xs] survives.
  have hlen : ∀ (L : List (F2Span α)), L.length ≥ 2 →
      F2Span.bind (expandList L) (fun as => M.act as m) = F2Span.zero := by
    intro L hL
    cases L with
    | nil => cases hL
    | cons s₁ rest =>
      cases rest with
      | nil => cases hL with | step h' => cases h' 
      | cons s₂ rest' =>
        simp only [expandList]
        rw [bind_assoc]
        have h1 : ∀ a : α, F2Span.bind (F2Span.bind (F2Span.bind s₂ (fun b =>
            F2Span.bind (expandList rest') (fun zs => F2Span.single (b :: zs))))
            (fun ys => F2Span.single (a :: ys))) (fun as => M.act as m) = F2Span.zero := by
          intro a
          rw [bind_assoc]; simp only [bind_single]
          rw [bind_assoc]
          have h2 : ∀ b : α, F2Span.bind (F2Span.bind (expandList rest') (fun zs => F2Span.single (b :: zs)))
              (fun ys => M.act (a :: ys) m) = F2Span.zero := by
            intro b
            rw [bind_assoc]; simp only [bind_single]
            have h3 : ∀ zs : List α, M.act (a :: b :: zs) m = F2Span.zero := fun zs => hstrict a b zs m
            rw [bind_congr (expandList rest') h3, bind_zero_fn]
          rw [bind_congr s₂ h2, bind_zero_fn]
        rw [bind_congr s₁ h1, bind_zero_fn]
  -- By induction on xs ≠ [], show sumList ((partAll xs).map ...) = bind (f.f xs) (fun a => M.act [a] m)
  have hmain : ∀ (a : α) (ys : List α),
      F2Span.sumList ((partAll (a :: ys)).map fun ps =>
        F2Span.bind (expandList (ps.reverse.map f.f)) (fun as => M.act as m)) =
      F2Span.bind (f.f (a :: ys)) (fun x => M.act [x] m) := by
    intro a ys
    induction ys generalizing a with
    | nil =>
      simp only [partAll, listNonEmptyPartitions, List.map_cons, List.map_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, expandList,
        sumList_cons, sumList_nil, span_add_zero]
      rw [bind_assoc]
      refine bind_congr (f.f [a]) (fun x => ?_)
      rw [bind_single, bind_single]
    | cons b zs ih =>
      rw [partAll_cons_cons, List.map_append, sumList_append, List.map_map, List.map_map]
      simp only [Function.comp_def]
      have h1 : F2Span.sumList ((partAll (b :: zs)).map fun p =>
          F2Span.bind (expandList (([a] :: p).reverse.map f.f)) (fun as => M.act as m)) = F2Span.zero := by
        refine sumList_map_zero_of _ (fun p hp => ?_)
        apply hlen
        have hne_p : p ≠ [] := partAll_nonempty_elems b zs p hp
        cases p with
        | nil => exact absurd rfl hne_p
        | cons h t =>
          simp only [List.length_map, List.length_reverse, List.length_cons]
          exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      rw [h1, span_zero_add]
      -- For consHead a p: only single-block p = [b :: zs] has length 1; all others have length >= 2
      have h2 : ∀ (l : List (List (List α))),
          (∀ p ∈ l, p ≠ []) →
          F2Span.sumList (l.map fun p =>
            F2Span.bind (expandList ((consHead a p).reverse.map f.f)) (fun as => M.act as m)) =
          F2Span.sumList (l.map fun p =>
            match p with
            | [h] => F2Span.bind (f.f (a :: h)) (fun x => M.act [x] m)
            | _ => F2Span.zero) := by
        intro l hl
        refine sumList_map_congr l (fun p hp => ?_)
        cases p with
        | nil => exact absurd rfl (hl [] hp)
        | cons h t =>
          cases t with
          | nil =>
            simp only [consHead, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.map_cons, List.map_nil, expandList]
            rw [bind_assoc]
            refine bind_congr (f.f (a :: h)) (fun x => ?_)
            rw [bind_single, bind_single]
          | cons h2 t' =>
            apply hlen
            simp only [consHead, List.length_map, List.length_reverse, List.length_cons]
            exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      rw [h2 _ (partAll_nonempty_elems b zs)]
      -- Now show only p = [b :: zs] has length 1 in partAll (b :: zs), by a tiny induction
      have hone : ∀ (c : α) (ws : List α) (g : List α → F2Span μ),
          F2Span.sumList ((partAll (c :: ws)).map fun p =>
            match p with | [h] => g h | _ => F2Span.zero) = g (c :: ws) := by
        intro c ws g
        induction ws generalizing c g with
        | nil =>
          simp only [partAll, listNonEmptyPartitions, List.map_cons, List.map_nil,
            sumList_cons, sumList_nil, span_add_zero]
        | cons d ws' ihw =>
          rw [partAll_cons_cons, List.map_append, sumList_append, List.map_map, List.map_map]
          simp only [Function.comp_def]
          have hz : F2Span.sumList ((partAll (d :: ws')).map fun p =>
              match [c] :: p with | [h] => g h | _ => F2Span.zero) = F2Span.zero := by
            refine sumList_map_zero_of _ (fun p hp => ?_)
            cases p with
            | nil => exact absurd rfl (partAll_nonempty_elems d ws' [] hp)
            | cons _ _ => rfl
          rw [hz, span_zero_add]
          have hc : F2Span.sumList ((partAll (d :: ws')).map fun p =>
              match consHead c p with | [h] => g h | _ => F2Span.zero) =
              F2Span.sumList ((partAll (d :: ws')).map fun p =>
                match p with | [h] => g (c :: h) | _ => F2Span.zero) := by
            refine sumList_map_congr _ (fun p hp => ?_)
            cases p with
            | nil => exact absurd rfl (partAll_nonempty_elems d ws' [] hp)
            | cons h t => cases t <;> rfl
          rw [hc]
          exact ihw d (fun h => g (c :: h))
      exact hone b zs (fun h => F2Span.bind (f.f (a :: h)) (fun x => M.act [x] m))
  cases xs with
  | nil => exact absurd rfl hne
  | cons a ys =>
    rw [partAll_pullback]
    exact hmain a ys

/-! ## Section 6: Part 2 — $C^*(\Delta^1; \mathbb{F}_2)$ Witness and Naive Left Action Obstruction -/

private def delta1Alg : DGAlg Delta1Basis where
  d := delta1Diff
  mul := delta1Mul
  d_sq := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> rfl
  leibniz := fun a b => by
    cases a <;> cases b <;>
      simp only [delta1Diff, delta1Mul, bind_zero, bind_single, span_zero_add, span_add_zero, span_add_self]

private def delta1OpHom : AInfOpHom delta1Alg where
  f := delta1OpHomFun
  f_nil := rfl
  ainf_eq := fun xs hne => by
    cases xs with
    | nil => exact absurd rfl hne
    | cons a rest =>
      cases rest with
      | nil =>
        cases a <;>
          simp only [delta1OpHomFun, delta1Alg, delta1Diff, delta1Tau, DGAlg.dSpan, DGAlg.barIntDiff,
            DGAlg.dOnList, DGAlg.mulOnList, listNonEmptySplits, List.map_nil, sumList_nil,
            bind_zero, bind_single, span_add_zero, span_add_self]
      | cons b rest' =>
        cases rest' with
        | nil =>
          cases a <;> cases b <;>
            simp only [delta1OpHomFun, delta1Alg, delta1Diff, delta1Mul, delta1Tau, DGAlg.dSpan,
              DGAlg.mulSpan, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList,
              listNonEmptySplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
              bind_zero, bind_add, bind_single, span_zero_add, span_add_zero, span_add_self]
        | cons c rest'' =>
          have hf0 : delta1OpHomFun (a :: b :: c :: rest'') = F2Span.zero := rfl
          have hd_zero : F2Span.bind (delta1Alg.dOnList (a :: b :: c :: rest'')) delta1OpHomFun = F2Span.zero := by
            simp only [DGAlg.dOnList, bind_add, bind_assoc, bind_single, delta1OpHomFun, bind_zero_fn, span_zero_add]
          have hm_zero : F2Span.bind (delta1Alg.mulOnList (a :: b :: c :: rest'')) delta1OpHomFun = F2Span.zero := by
            simp only [DGAlg.mulOnList, bind_add, bind_assoc, bind_single, delta1OpHomFun, bind_zero_fn, span_zero_add]
          have hbar0 : F2Span.bind (delta1Alg.barIntDiff (a :: b :: c :: rest'')) delta1OpHomFun = F2Span.zero := by
            unfold DGAlg.barIntDiff; rw [bind_add, hd_zero, hm_zero, span_zero_add]
          have hsp_zero : F2Span.sumList ((listNonEmptySplits (a :: b :: c :: rest'')).map fun p =>
              delta1Alg.mulSpan (delta1OpHomFun p.2) (delta1OpHomFun p.1)) = F2Span.zero := by
            have hmul0_r : ∀ u, delta1Alg.mulSpan u F2Span.zero = F2Span.zero := fun u => by
              unfold DGAlg.mulSpan; simp only [bind_zero, bind_zero_fn]
            have hne_sp : ∀ (l : List Delta1Basis) (q : List Delta1Basis × List Delta1Basis),
                q ∈ listNonEmptySplits l → q.1 ≠ [] := by
              intro l
              induction l with
              | nil => intro q hq; cases hq
              | cons x xs _ =>
                cases xs with
                | nil => intro q hq; cases hq
                | cons y ys =>
                  intro q hq
                  simp only [listNonEmptySplits, List.mem_cons, List.mem_map] at hq
                  rcases hq with rfl | ⟨q', _, rfl⟩ <;> (intro hc; cases hc)
            refine sumList_map_zero_of _ (fun p hp => ?_)
            change p ∈ ([a], b :: c :: rest'') :: (listNonEmptySplits (b :: c :: rest'')).map (fun q => (a :: q.1, q.2)) at hp
            rw [List.mem_cons, List.mem_map] at hp
            rcases hp with rfl | ⟨q, hq, rfl⟩
            · rfl
            · have hq1 : q.1 ≠ [] := hne_sp (b :: c :: rest'') q hq
              cases h : q.1 with
              | nil => exact absurd h hq1
              | cons _ _ => exact hmul0_r _
          rw [hf0, hbar0, hsp_zero]
          change F2Span.add (F2Span.add F2Span.zero F2Span.zero) F2Span.zero = F2Span.zero
          rw [span_zero_add, span_zero_add]

private def regularLeftMod {α : Type} (A : DGAlg α) : LeftAInfMod A α where
  act := regularLeftAct A
  ainf_eq := fun xs y => by
    cases xs with
    | nil =>
      simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        regularLeftAct, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList,
        bind_zero, span_add_zero, A.d_sq]
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
          regularLeftAct, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList,
          bind_zero, bind_assoc, bind_single, span_add_zero]
        rw [A.leibniz a y, span_add_comm (F2Span.bind (A.d a) (fun a' => A.mul a' y)),
          span_add_assoc, span_add_self]
      | cons b rest' =>
        cases rest' with
        | nil =>
          simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
            regularLeftAct, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList,
            bind_zero, bind_add, bind_assoc, bind_single, bind_zero_fn,
            span_add_zero, span_zero_add]
          rw [A.mul_assoc a b y, span_add_self]
        | cons c rest'' =>
          have hsp0 : F2Span.sumList ((listSplits (a :: b :: c :: rest'')).map fun p =>
              F2Span.bind (regularLeftAct A p.2 y) (fun y' => regularLeftAct A p.1 y')) = F2Span.zero := by
            simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons,
              regularLeftAct, bind_zero, bind_zero_fn, span_zero_add]
            exact sumList_map_zero _
          have hd0 : F2Span.bind (A.dOnList (a :: b :: c :: rest'')) (fun xs' => regularLeftAct A xs' y) = F2Span.zero := by
            simp only [DGAlg.dOnList, bind_add, bind_assoc, bind_single, regularLeftAct, bind_zero_fn, span_zero_add]
          have hm0 : F2Span.bind (A.mulOnList (a :: b :: c :: rest'')) (fun xs' => regularLeftAct A xs' y) = F2Span.zero := by
            simp only [DGAlg.mulOnList, bind_add, bind_assoc, bind_single, regularLeftAct, bind_zero_fn, span_zero_add]
          have hbar0 : F2Span.bind (A.barIntDiff (a :: b :: c :: rest'')) (fun xs' => regularLeftAct A xs' y) = F2Span.zero := by
            unfold DGAlg.barIntDiff; rw [bind_add, hd0, hm0, span_zero_add]
          rw [hsp0, hbar0, span_zero_add]

private theorem part2_delta1 :
    ∃ (A : DGAlg Delta1Basis) (f : AInfOpHom A) (M : LeftAInfMod A Delta1Basis),
      A.d = delta1Diff ∧ A.mul = delta1Mul ∧ f.f = delta1OpHomFun ∧
      M.act = regularLeftAct A ∧ M.IsStrictDG ∧
      ¬ A.IsStrictlyCommutative ∧
      (∀ a b : Delta1Basis,
        F2Span.add (A.mul a b) (A.mul b a) =
        F2Span.add (A.dSpan (delta1Cup1 a b))
          (F2Span.add
            (F2Span.bind (A.d a) (fun a' => delta1Cup1 a' b))
            (F2Span.bind (A.d b) (fun b' => delta1Cup1 a b')))) ∧
      (∃ (a : Delta1Basis) (t : BarBasis Delta1Basis Delta1Basis Delta1Basis),
        F2Span.bind (naiveLeftAct M a t) (barDiff A (pullbackRact f M) M.act) ≠
        F2Span.bind (barDiff A (pullbackRact f M) M.act t) (naiveLeftAct M a)) := by
  refine ⟨delta1Alg, delta1OpHom, regularLeftMod delta1Alg, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro a b xs m; rfl
  · intro hcomm
    have hve := congrArg (coeff Delta1Basis.e).toFun (hcomm .v0 .e)
    exact Bool.noConfusion hve
  · intro a b
    cases a <;> cases b <;>
      simp only [delta1Alg, delta1Diff, delta1Mul, delta1Cup1, DGAlg.dSpan,
        bind_zero, bind_single, span_zero_add, span_add_zero, span_add_self]
  · refine ⟨.e, (.v1, [.v1], .v1), ?_⟩
    intro heq
    have hcoeff := congrArg (coeff ((.e, ([] : List Delta1Basis), .v1) :
        BarBasis Delta1Basis Delta1Basis Delta1Basis)).toFun heq
    have hL : (coeff ((.e, ([] : List Delta1Basis), .v1) :
        BarBasis Delta1Basis Delta1Basis Delta1Basis)).toFun
        (F2Span.bind (naiveLeftAct (regularLeftMod delta1Alg) .e (.v1, [.v1], .v1))
          (barDiff delta1Alg (pullbackRact delta1OpHom (regularLeftMod delta1Alg))
            (regularLeftMod delta1Alg).act)) = false := by
      simp only [naiveLeftAct, regularLeftMod, regularLeftAct, delta1Alg, delta1Mul,
        barDiff, listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        pullbackRact, listNonEmptyPartitions, List.reverse_cons, List.reverse_nil, List.nil_append,
        delta1OpHom, delta1OpHomFun, delta1Tau, expandList, DGAlg.barIntDiff, DGAlg.dOnList,
        DGAlg.mulOnList, delta1Diff, bind_zero, bind_single,
        span_zero_add, span_add_zero]
      rfl
    have hR : (coeff ((.e, ([] : List Delta1Basis), .v1) :
        BarBasis Delta1Basis Delta1Basis Delta1Basis)).toFun
        (F2Span.bind (barDiff delta1Alg (pullbackRact delta1OpHom (regularLeftMod delta1Alg))
            (regularLeftMod delta1Alg).act (.v1, [.v1], .v1))
          (naiveLeftAct (regularLeftMod delta1Alg) .e)) = true := by
      simp only [naiveLeftAct, regularLeftMod, regularLeftAct, delta1Alg, delta1Mul,
        barDiff, listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        pullbackRact, listNonEmptyPartitions, List.reverse_cons, List.reverse_nil, List.nil_append,
        delta1OpHom, delta1OpHomFun, delta1Tau, expandList, DGAlg.barIntDiff, DGAlg.dOnList,
        DGAlg.mulOnList, delta1Diff, bind_zero, bind_add, bind_single,
        span_zero_add, span_add_zero, span_add_self]
      rfl
    rw [hL, hR] at hcoeff
    exact Bool.noConfusion hcoeff

/-! ## Section 7: Part 3 — Left $A_\infty$-Module on $B \otimes \mathfrak{B}(A) \otimes N$ and Commutative Reduction -/

private theorem sumList_map_comm {α β γ : Type} (l₁ : List α) (l₂ : List β) (F : α → β → F2Span γ) :
    F2Span.sumList (l₁.map fun x => F2Span.sumList (l₂.map fun y => F x y)) =
    F2Span.sumList (l₂.map fun y => F2Span.sumList (l₁.map fun x => F x y)) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, sumList_nil]
    exact (sumList_map_zero l₂).symm
  | cons a as ih =>
    simp only [List.map_cons, sumList_cons, ih]
    exact (sumList_map_add l₂ (fun y => F a y) (fun y => F2Span.sumList (as.map fun x => F x y))).symm

private theorem sumList_flatMap_eq {α β γ : Type} (l : List α) (g : α → List β) (F : β → F2Span γ) :
    F2Span.sumList ((l.flatMap g).map F) =
    F2Span.sumList (l.map fun x => F2Span.sumList ((g x).map F)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, sumList_append, List.map_cons, sumList_cons, ih]

private theorem sumList_flatMap_id {α β : Type} (l : List α) (g : α → List (F2Span β)) :
    F2Span.sumList (l.flatMap g) =
    F2Span.sumList (l.map fun x => F2Span.sumList (g x)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, sumList_append, List.map_cons, sumList_cons, ih]

private theorem listSplits_eq_ends_add_nonEmpty {α β : Type} (a : α) (l : List α)
    (F : List α → List α → F2Span β) :
    F2Span.sumList ((listSplits (a :: l)).map fun p => F p.1 p.2) =
    F2Span.add (F [] (a :: l))
      (F2Span.add (F (a :: l) [])
        (F2Span.sumList ((listNonEmptySplits (a :: l)).map fun p => F p.1 p.2))) := by
  induction l generalizing a F with
  | nil =>
    simp only [listSplits, listNonEmptySplits, List.map_cons, List.map_nil,
      sumList_cons, sumList_nil, span_add_zero]
  | cons b bs ih =>
    simp only [listSplits, listNonEmptySplits, List.map_cons, List.map_map, Function.comp_def,
      sumList_cons]
    congr 1
    have h := ih b (fun u v => F (a :: u) v)
    simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons] at h
    rw [h, ← span_add_assoc, span_add_comm (F [a] (b :: bs)), span_add_assoc]

private theorem listNonEmptySplits_both_nonempty {α : Type} (l : List α)
    (p : List α × List α) (hp : p ∈ listNonEmptySplits l) :
    p.1 ≠ [] ∧ p.2 ≠ [] := by
  induction l generalizing p with
  | nil => cases hp
  | cons a rest ih =>
    cases rest with
    | nil => cases hp
    | cons b ys =>
      simp only [listNonEmptySplits, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (ih q hq).2⟩

private def bimodToRight {α μ : Type} {A : DGAlg α} (B : AInfBimod A μ) : RightAInfMod A μ where
  ract := B.toRightRact
  ainf_eq := fun m ys => by
    have h := B.ainf_eq [] m ys
    simp only [listSplits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero, span_add_zero] at h
    exact h

private theorem barIntDiff_nonempty {α β : Type} (A : DGAlg α) (a : α) (zs : List α)
    (F G : List α → F2Span β) (h : ∀ ys, ys ≠ [] → F ys = G ys) :
    F2Span.bind (A.barIntDiff (a :: zs)) F = F2Span.bind (A.barIntDiff (a :: zs)) G := by
  unfold DGAlg.barIntDiff
  rw [bind_add, bind_add, dOnList_nonempty A a zs F G h]
  congr 1
  cases zs with
  | nil => rfl
  | cons b zs' => exact mulOnList_nonempty A a b zs' F G h

private def bimodBarLeftMod {α μ ν : Type} {A : DGAlg α}
    (B : AInfBimod A μ) (N : LeftAInfMod A ν) : LeftAInfMod A (BarBasis α μ ν) where
  act := bimodBarAct B N
  ainf_eq := fun zs t => by
    rcases t with ⟨m, xs, y⟩
    cases zs with
    | nil =>
      simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        bimodBarAct, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList,
        bind_zero, span_add_zero]
      exact barDiff_sq A (bimodToRight B) N (m, xs, y)
    | cons a zs' =>
      let bAct : List α → BarBasis α μ ν → F2Span (BarBasis α μ ν) := fun u ⟨m0, xs0, y0⟩ =>
        F2Span.sumList ((listSplits xs0).map fun p =>
          F2Span.bind (B.b u m0 p.1) (fun m' => F2Span.single (m', p.2, y0)))
      let dR : BarBasis α μ ν → F2Span (BarBasis α μ ν) := fun ⟨m0, xs0, y0⟩ =>
        F2Span.sumList ((listSplits xs0).map fun p =>
          F2Span.bind (N.act p.2 y0) (fun y' => F2Span.single (m0, p.1, y')))
      let dB : BarBasis α μ ν → F2Span (BarBasis α μ ν) := fun ⟨m0, xs0, y0⟩ =>
        F2Span.bind (A.barIntDiff xs0) (fun xs' => F2Span.single (m0, xs', y0))
      have hbar_split : ∀ s : F2Span (BarBasis α μ ν),
          F2Span.bind s (bimodBarAct B N []) =
          F2Span.add (F2Span.add (F2Span.bind s (bAct [])) (F2Span.bind s dR)) (F2Span.bind s dB) := by
        intro s
        have hfn : bimodBarAct B N [] = fun t0 => F2Span.add (F2Span.add (bAct [] t0) (dR t0)) (dB t0) := by
          funext ⟨_, _, _⟩; rfl
        rw [hfn, bind_add_fn, bind_add_fn]
      have hnonempty_act : ∀ (u : List α) (t0 : BarBasis α μ ν), u ≠ [] →
          bimodBarAct B N u t0 = bAct u t0 := by
        intro u ⟨m0, xs0, y0⟩ hu
        cases u with | nil => exact absurd rfl hu | cons _ _ => rfl
      have hb_comp : ∀ u v : List α,
          F2Span.bind (bAct v (m, xs, y)) (bAct u) =
          F2Span.sumList ((listSplits xs).map fun p =>
            F2Span.sumList ((listSplits p.1).map fun q =>
              F2Span.bind (B.b v m q.1) (fun m' =>
                F2Span.bind (B.b u m' q.2) (fun m'' => F2Span.single (m'', p.2, y))))) := by
        intro u v
        simp only [bAct]
        rw [sumList_bind_map]
        have h1 : ∀ p : List α × List α,
            F2Span.bind (F2Span.bind (B.b v m p.1) (fun m' => F2Span.single (m', p.2, y)))
              (fun t0 => F2Span.sumList ((listSplits t0.2.1).map fun q =>
                F2Span.bind (B.b u t0.1 q.1) (fun m'' => F2Span.single (m'', q.2, t0.2.2)))) =
            F2Span.sumList ((listSplits p.2).map fun q =>
              F2Span.bind (B.b v m p.1) (fun m' =>
                F2Span.bind (B.b u m' q.1) (fun m'' => F2Span.single (m'', q.2, y)))) := by
          intro p
          rw [bind_assoc]; simp only [bind_single]
          exact bind_sumList _ _ _
        rw [sumList_map_congr _ (fun p _ => h1 p)]
        exact (listSplits_reassoc xs (fun a1 a2 a3 =>
          F2Span.bind (B.b v m a1) (fun m' =>
            F2Span.bind (B.b u m' a2) (fun m'' => F2Span.single (m'', a3, y))))).symm
      have hb_dR : F2Span.bind (bAct (a :: zs') (m, xs, y)) dR =
          F2Span.bind (dR (m, xs, y)) (bAct (a :: zs')) := by
        simp only [bAct, dR]
        rw [sumList_bind_map, sumList_bind_map]
        have h1 : ∀ p : List α × List α,
            F2Span.bind (F2Span.bind (B.b (a :: zs') m p.1) (fun m' => F2Span.single (m', p.2, y)))
              (fun t0 => F2Span.sumList ((listSplits t0.2.1).map fun q =>
                F2Span.bind (N.act q.2 t0.2.2) (fun y' => F2Span.single (t0.1, q.1, y')))) =
            F2Span.sumList ((listSplits p.2).map fun q =>
              F2Span.bind (B.b (a :: zs') m p.1) (fun m' =>
                F2Span.bind (N.act q.2 y) (fun y' => F2Span.single (m', q.1, y')))) := by
          intro p; rw [bind_assoc]; simp only [bind_single]; exact bind_sumList _ _ _
        have h2 : ∀ p : List α × List α,
            F2Span.bind (F2Span.bind (N.act p.2 y) (fun y' => F2Span.single (m, p.1, y')))
              (fun t0 => F2Span.sumList ((listSplits t0.2.1).map fun q =>
                F2Span.bind (B.b (a :: zs') t0.1 q.1) (fun m' => F2Span.single (m', q.2, t0.2.2)))) =
            F2Span.sumList ((listSplits p.1).map fun q =>
              F2Span.bind (B.b (a :: zs') m q.1) (fun m' =>
                F2Span.bind (N.act p.2 y) (fun y' => F2Span.single (m', q.2, y')))) := by
          intro p
          rw [bind_assoc]; simp only [bind_single]; rw [bind_sumList]
          refine sumList_map_congr _ (fun q _ => ?_)
          exact bind_swap (N.act p.2 y) (B.b (a :: zs') m q.1) _
        rw [sumList_map_congr _ (fun p _ => h1 p), sumList_map_congr _ (fun p _ => h2 p)]
        exact (listSplits_reassoc xs (fun a1 a2 a3 =>
          F2Span.bind (B.b (a :: zs') m a1) (fun m' =>
            F2Span.bind (N.act a3 y) (fun y' => F2Span.single (m', a2, y'))))).symm
      have hb_dB : F2Span.add
          (F2Span.bind (bAct (a :: zs') (m, xs, y)) dB)
          (F2Span.bind (dB (m, xs, y)) (bAct (a :: zs'))) =
          F2Span.sumList ((listSplits xs).map fun p =>
            F2Span.bind (A.barIntDiff p.1) (fun u' =>
              F2Span.bind (B.b (a :: zs') m u') (fun m' => F2Span.single (m', p.2, y)))) := by
        have h1 : F2Span.bind (bAct (a :: zs') (m, xs, y)) dB =
            F2Span.sumList ((listSplits xs).map fun p =>
              F2Span.bind (A.barIntDiff p.2) (fun v' =>
                F2Span.bind (B.b (a :: zs') m p.1) (fun m' => F2Span.single (m', v', y)))) := by
          simp only [bAct, dB]
          rw [sumList_bind_map]
          refine sumList_map_congr _ (fun p _ => ?_)
          rw [bind_assoc]; simp only [bind_single]
          exact bind_swap (B.b (a :: zs') m p.1) (A.barIntDiff p.2) _
        have h2 : F2Span.bind (dB (m, xs, y)) (bAct (a :: zs')) =
            F2Span.bind (A.barIntDiff xs) (fun xs' =>
              F2Span.sumList ((listSplits xs').map fun p =>
                F2Span.bind (B.b (a :: zs') m p.1) (fun m' => F2Span.single (m', p.2, y)))) := by
          simp only [dB, bAct]; rw [bind_assoc]; simp only [bind_single]
        rw [h1, h2]
        have hsp := barIntDiff_splits A xs (fun u v =>
          F2Span.bind (B.b (a :: zs') m u) (fun m' => F2Span.single (m', v, y)))
        rw [← hsp, span_add_comm (F2Span.sumList ((listSplits xs).map fun p => F2Span.bind (A.barIntDiff p.2) _)), span_add_assoc, span_add_self, span_add_zero]
      -- Simplify the sum over listSplits (a :: zs')
      have hsplit_sum : F2Span.sumList ((listSplits (a :: zs')).map fun p =>
          F2Span.bind (bimodBarAct B N p.2 (m, xs, y)) (bimodBarAct B N p.1)) =
          F2Span.add
            (F2Span.sumList ((listSplits (a :: zs')).map fun p =>
              F2Span.bind (bAct p.2 (m, xs, y)) (bAct p.1)))
            (F2Span.sumList ((listSplits xs).map fun p =>
              F2Span.bind (A.barIntDiff p.1) (fun u' =>
                F2Span.bind (B.b (a :: zs') m u') (fun m' => F2Span.single (m', p.2, y))))) := by
        rw [listSplits_eq_ends_add_nonEmpty a zs' (fun u v =>
          F2Span.bind (bimodBarAct B N v (m, xs, y)) (bimodBarAct B N u))]
        rw [listSplits_eq_ends_add_nonEmpty a zs' (fun u v =>
          F2Span.bind (bAct v (m, xs, y)) (bAct u))]
        -- Non-empty splits match bAct directly
        have hmid : F2Span.sumList ((listNonEmptySplits (a :: zs')).map fun p =>
            F2Span.bind (bimodBarAct B N p.2 (m, xs, y)) (bimodBarAct B N p.1)) =
            F2Span.sumList ((listNonEmptySplits (a :: zs')).map fun p =>
              F2Span.bind (bAct p.2 (m, xs, y)) (bAct p.1)) := by
          refine sumList_map_congr _ (fun p hp => ?_)
          rcases listNonEmptySplits_both_nonempty (a :: zs') p hp with ⟨hp1, hp2⟩
          rw [hnonempty_act p.2 _ hp2]
          refine bind_congr _ (fun t0 => hnonempty_act p.1 t0 hp1)
        -- End 1: u = [], v = a :: zs'
        have hend1 : F2Span.bind (bimodBarAct B N (a :: zs') (m, xs, y)) (bimodBarAct B N []) =
            F2Span.add
              (F2Span.add (F2Span.bind (bAct (a :: zs') (m, xs, y)) (bAct []))
                          (F2Span.bind (bAct (a :: zs') (m, xs, y)) dR))
              (F2Span.bind (bAct (a :: zs') (m, xs, y)) dB) := by
          rw [hbar_split]; rfl
        -- End 2: u = a :: zs', v = []
        have hend2 : F2Span.bind (bimodBarAct B N [] (m, xs, y)) (bimodBarAct B N (a :: zs')) =
            F2Span.add
              (F2Span.add (F2Span.bind (bAct [] (m, xs, y)) (bAct (a :: zs')))
                          (F2Span.bind (dR (m, xs, y)) (bAct (a :: zs'))))
              (F2Span.bind (dB (m, xs, y)) (bAct (a :: zs'))) := by
          have hfn : bimodBarAct B N (a :: zs') = bAct (a :: zs') := by
            funext ⟨_, _, _⟩; rfl
          change F2Span.bind (F2Span.add (F2Span.add (bAct [] (m, xs, y)) (dR (m, xs, y))) (dB (m, xs, y))) _ = _
          rw [hfn, bind_add, bind_add]
        -- Combine hend1 + hend2 using hb_dR and hb_dB
        have hends : F2Span.add
            (F2Span.bind (bimodBarAct B N (a :: zs') (m, xs, y)) (bimodBarAct B N []))
            (F2Span.bind (bimodBarAct B N [] (m, xs, y)) (bimodBarAct B N (a :: zs'))) =
            F2Span.add
              (F2Span.add (F2Span.bind (bAct (a :: zs') (m, xs, y)) (bAct []))
                          (F2Span.bind (bAct [] (m, xs, y)) (bAct (a :: zs'))))
              (F2Span.sumList ((listSplits xs).map fun p =>
                F2Span.bind (A.barIntDiff p.1) (fun u' =>
                  F2Span.bind (B.b (a :: zs') m u') (fun m' => F2Span.single (m', p.2, y))))) := by
          have hcancelR : ∀ A1 R1 B1 A2 B2 : F2Span (BarBasis α μ ν),
              F2Span.add (F2Span.add (F2Span.add A1 R1) B1) (F2Span.add (F2Span.add A2 R1) B2) =
              F2Span.add (F2Span.add A1 A2) (F2Span.add B1 B2) := by
            intro A1 R1 B1 A2 B2
            rw [span_swap4 (F2Span.add A1 R1) B1 (F2Span.add A2 R1) B2,
              span_swap4 A1 R1 A2 R1, span_add_self, span_add_zero]
          rw [hend1, hend2, hb_dR, hcancelR, hb_dB]
        rw [hmid, ← span_add_assoc, hends]
        have hre3 : ∀ A1 A2 A3 A4 : F2Span (BarBasis α μ ν),
            F2Span.add (F2Span.add (F2Span.add A1 A2) A3) A4 =
            F2Span.add (F2Span.add A1 (F2Span.add A2 A4)) A3 := by
          intro A1 A2 A3 A4
          rw [span_add_assoc (F2Span.add A1 A2) A3 A4, span_add_comm A3 A4,
            ← span_add_assoc (F2Span.add A1 A2) A4 A3, span_add_assoc A1 A2 A4]
        exact hre3 _ _ _ _
      -- Simplify the barIntDiff (a :: zs') term
      have hbar_zs : F2Span.bind (A.barIntDiff (a :: zs')) (fun zs'' => bimodBarAct B N zs'' (m, xs, y)) =
          F2Span.sumList ((listSplits xs).map fun p =>
            F2Span.bind (A.barIntDiff (a :: zs')) (fun zs'' =>
              F2Span.bind (B.b zs'' m p.1) (fun m' => F2Span.single (m', p.2, y)))) := by
        rw [barIntDiff_nonempty A a zs' _ (fun zs'' => bAct zs'' (m, xs, y)) (fun ys hys => hnonempty_act ys _ hys)]
        exact bind_sumList _ _ _
      -- Put everything together as a sum over p ∈ listSplits xs, where each summand is B.ainf_eq (a :: zs') m p.1!
      rw [hsplit_sum, hbar_zs]
      have hcomp_sum : F2Span.sumList ((listSplits (a :: zs')).map fun p =>
          F2Span.bind (bAct p.2 (m, xs, y)) (bAct p.1)) =
          F2Span.sumList ((listSplits xs).map fun py =>
            F2Span.sumList ((listSplits (a :: zs')).map fun px =>
              F2Span.sumList ((listSplits py.1).map fun q =>
                F2Span.bind (B.b px.2 m q.1) (fun m' =>
                  F2Span.bind (B.b px.1 m' q.2) (fun m'' => F2Span.single (m'', py.2, y)))))) := by
        rw [sumList_map_congr _ (fun p _ => hb_comp p.1 p.2), sumList_map_comm]
      rw [hcomp_sum, span_add_assoc, span_add_comm (F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (A.barIntDiff p.1) _)), ← span_add_assoc]
      rw [← sumList_map_add, ← sumList_map_add]
      refine sumList_map_zero_of _ (fun py _ => ?_)
      have hb_eq := B.ainf_eq (a :: zs') m py.1
      have hbind := congrArg (fun s => F2Span.bind s (fun m'' => F2Span.single (m'', py.2, y))) hb_eq
      rw [bind_zero, bind_add, bind_add, bind_assoc, bind_assoc] at hbind
      have hflat : F2Span.bind (F2Span.sumList ((listSplits (a :: zs')).flatMap fun px =>
          (listSplits py.1).map fun q => F2Span.bind (B.b px.2 m q.1) (fun m' => B.b px.1 m' q.2)))
          (fun m'' => F2Span.single (m'', py.2, y)) =
          F2Span.sumList ((listSplits (a :: zs')).map fun px =>
            F2Span.sumList ((listSplits py.1).map fun q =>
              F2Span.bind (B.b px.2 m q.1) (fun m' =>
                F2Span.bind (B.b px.1 m' q.2) (fun m'' => F2Span.single (m'', py.2, y))))) := by
        rw [sumList_bind, sumList_flatMap_eq]
        refine sumList_map_congr _ (fun px _ => ?_)
        rw [List.map_map]
        refine sumList_map_congr _ (fun q _ => ?_)
        exact bind_assoc _ _ _
      rw [hflat] at hbind
      exact hbind

private def commLeftBimod {α μ : Type} {A : DGAlg α} (hcomm : A.IsStrictlyCommutative)
    (M : LeftAInfMod A μ) (hstrict : M.IsStrictDG) : AInfBimod A μ where
  b := commLeftBimodAct M
  ainf_eq := fun xs m ys => by
    have hdM : ∀ m0 : μ, F2Span.bind (M.act [] m0) (M.act []) = F2Span.zero := by
      intro m0
      have h := M.ainf_eq [] m0
      simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero, span_add_zero] at h
      exact h
    have hleibM : ∀ (a : α) (m0 : μ),
        F2Span.add (F2Span.add (F2Span.bind (M.act [a] m0) (M.act []))
                               (F2Span.bind (M.act [] m0) (M.act [a])))
                   (F2Span.bind (A.d a) (fun a' => M.act [a'] m0)) = F2Span.zero := by
      intro a m0
      have h := M.ainf_eq [a] m0
      simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero, bind_assoc,
        bind_single, span_add_zero] at h
      exact h
    have hmulM : ∀ (a b : α) (m0 : μ),
        F2Span.add (F2Span.bind (M.act [b] m0) (M.act [a]))
                   (F2Span.bind (A.mul a b) (fun ab => M.act [ab] m0)) = F2Span.zero := by
      intro a b m0
      have h := M.ainf_eq [a, b] m0
      simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        hstrict a b [] m0, bind_zero, span_zero_add, span_add_zero] at h
      have h0 : F2Span.bind (M.act [] m0) (fun y' => M.act [a, b] y') = F2Span.zero := by
        rw [bind_congr _ (fun y' => hstrict a b [] y'), bind_zero_fn]
      rw [h0, span_add_zero] at h
      have hbar : F2Span.bind (A.barIntDiff [a, b]) (fun xs' => M.act xs' m0) =
          F2Span.bind (A.mul a b) (fun ab => M.act [ab] m0) := by
        unfold DGAlg.barIntDiff
        rw [bind_add]
        have hd0 : F2Span.bind (A.dOnList [a, b]) (fun xs' => M.act xs' m0) = F2Span.zero := by
          simp only [DGAlg.dOnList, bind_zero, bind_add, bind_assoc, bind_single, span_add_zero]
          rw [bind_congr _ (fun a' => hstrict a' b [] m0), bind_congr _ (fun b' => hstrict a b' [] m0),
            bind_zero_fn, bind_zero_fn, span_zero_add]
        have hm : F2Span.bind (A.mulOnList [a, b]) (fun xs' => M.act xs' m0) =
            F2Span.bind (A.mul a b) (fun ab => M.act [ab] m0) := by
          simp only [DGAlg.mulOnList, bind_zero, bind_assoc, bind_single, span_add_zero]
        rw [hd0, hm, span_zero_add]
      rw [hbar] at h; exact h
    have hact_comm : ∀ a b : α, ∀ m0 : μ,
        F2Span.add (F2Span.bind (M.act [b] m0) (M.act [a]))
                   (F2Span.bind (M.act [a] m0) (M.act [b])) = F2Span.zero := by
      intro a b m0
      have e1 := (span_add_eq_zero_iff _ _).mp (hmulM a b m0)
      have e2 := (span_add_eq_zero_iff _ _).mp (hmulM b a m0)
      rw [e1, e2, hcomm a b, span_add_self]
    have hzero_ge2 : ∀ (u v : List α) (m0 : μ), u.length + v.length ≥ 2 →
        commLeftBimodAct M u m0 v = F2Span.zero := by
      intro u v m0 hlen
      cases u with
      | nil =>
        cases v with
        | nil => cases hlen
        | cons _ vr =>
          cases vr with
          | nil => cases hlen with | step h' => cases h'
          | cons _ _ => rfl
      | cons _ ur =>
        cases ur with
        | nil =>
          cases v with
          | nil => cases hlen with | step h' => cases h'
          | cons _ _ => rfl
        | cons _ _ => rfl
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        simp only [listSplits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_cons, List.map_nil, sumList_cons, sumList_nil, commLeftBimodAct,
          DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero, span_add_zero, hdM]
      | cons b ys1 =>
        cases ys1 with
        | nil =>
          simp only [listSplits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.map_cons, List.map_nil, sumList_cons, sumList_nil, commLeftBimodAct,
            DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero, bind_assoc,
            bind_single, span_add_zero]
          rw [span_add_comm (F2Span.bind (M.act [] m) (M.act [b]))]
          exact hleibM b m
        | cons c ys2 =>
          cases ys2 with
          | nil =>
            simp only [listSplits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.map_cons, List.map_nil, sumList_cons, sumList_nil, commLeftBimodAct,
              DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero, bind_add, bind_assoc,
              bind_single, bind_zero_fn, span_add_zero, span_zero_add]
            rw [hcomm b c]
            exact hmulM c b m
          | cons d ys3 =>
            have h1 : F2Span.sumList ((listSplits ([] : List α)).flatMap fun px =>
                (listSplits (b :: c :: d :: ys3)).map fun py =>
                  F2Span.bind (commLeftBimodAct M px.2 m py.1) (fun m' => commLeftBimodAct M px.1 m' py.2)) = F2Span.zero := by
              simp only [listSplits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.map_cons, List.map_map, Function.comp_def, sumList_cons,
                commLeftBimodAct, bind_zero, bind_zero_fn, span_zero_add]
              exact sumList_map_zero _
            have hd0 : F2Span.bind (A.dOnList (b :: c :: d :: ys3)) (fun ys' => commLeftBimodAct M [] m ys') = F2Span.zero := by
              simp only [DGAlg.dOnList, bind_add, bind_assoc, bind_single, commLeftBimodAct, bind_zero_fn, span_zero_add]
            have hm0 : F2Span.bind (A.mulOnList (b :: c :: d :: ys3)) (fun ys' => commLeftBimodAct M [] m ys') = F2Span.zero := by
              simp only [DGAlg.mulOnList, bind_add, bind_assoc, bind_single, commLeftBimodAct, bind_zero_fn, span_zero_add]
            have hbar0 : F2Span.bind (A.barIntDiff (b :: c :: d :: ys3)) (fun ys' => commLeftBimodAct M [] m ys') = F2Span.zero := by
              unfold DGAlg.barIntDiff; rw [bind_add, hd0, hm0, span_zero_add]
            have hnil0 : F2Span.bind (A.barIntDiff []) (fun xs' => commLeftBimodAct M xs' m (b :: c :: d :: ys3)) = F2Span.zero := by
              simp only [DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, span_zero_add, bind_zero]
            rw [h1, hnil0, hbar0, span_zero_add, span_zero_add]
    | cons a xs1 =>
      cases xs1 with
      | nil =>
        cases ys with
        | nil =>
          simp only [listSplits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.cons_append, List.nil_append, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
            commLeftBimodAct, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero,
            bind_assoc, bind_single, span_add_zero]
          exact hleibM a m
        | cons b ys1 =>
          cases ys1 with
          | nil =>
            simp only [listSplits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.cons_append, List.nil_append, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
              commLeftBimodAct, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero,
              bind_assoc, bind_single, bind_zero_fn, span_add_zero, span_zero_add]
            rw [span_add_comm]
            exact hact_comm a b m
          | cons c ys2 =>
            have h1 : F2Span.sumList ((listSplits [a]).flatMap fun px =>
                (listSplits (b :: c :: ys2)).map fun py =>
                  F2Span.bind (commLeftBimodAct M px.2 m py.1) (fun m' => commLeftBimodAct M px.1 m' py.2)) = F2Span.zero := by
              simp only [listSplits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.map_cons, List.map_nil, List.map_map, Function.comp_def, sumList_append,
                sumList_cons, commLeftBimodAct, bind_zero, bind_zero_fn, span_zero_add]
              rw [sumList_map_zero, span_zero_add]
            have h2 : F2Span.bind (A.barIntDiff [a]) (fun xs' => commLeftBimodAct M xs' m (b :: c :: ys2)) = F2Span.zero := by
              simp only [DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero,
                span_add_zero, commLeftBimodAct, bind_zero_fn]
            have h3 : F2Span.bind (A.barIntDiff (b :: c :: ys2)) (fun ys' => commLeftBimodAct M [a] m ys') = F2Span.zero := by
              have hne : ∀ ys', ys' ≠ [] → commLeftBimodAct M [a] m ys' = F2Span.zero := by
                intro ys' hys'; cases ys' with | nil => exact absurd rfl hys' | cons _ _ => rfl
              rw [barIntDiff_nonempty A b (c :: ys2) _ (fun _ => F2Span.zero) hne, bind_zero_fn]
            rw [h1, h2, h3, span_zero_add, span_zero_add]
      | cons b xs2 =>
        cases ys with
        | nil =>
          cases xs2 with
          | nil =>
            simp only [listSplits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.cons_append, List.nil_append, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
              commLeftBimodAct, DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero, bind_add,
              bind_assoc, bind_single, bind_zero_fn, span_add_zero, span_zero_add]
            exact hmulM a b m
          | cons c xs3 =>
            have h1 : F2Span.sumList ((listSplits (a :: b :: c :: xs3)).flatMap fun px =>
                (listSplits ([] : List α)).map fun py =>
                  F2Span.bind (commLeftBimodAct M px.2 m py.1) (fun m' => commLeftBimodAct M px.1 m' py.2)) = F2Span.zero := by
              rw [sumList_flatMap_id]
              simp only [listSplits, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
                sumList_cons, sumList_nil, commLeftBimodAct, bind_zero, bind_zero_fn,
                span_zero_add, span_add_zero]
              exact sumList_map_zero _
            have hd0 : F2Span.bind (A.dOnList (a :: b :: c :: xs3)) (fun xs' => commLeftBimodAct M xs' m []) = F2Span.zero := by
              simp only [DGAlg.dOnList, bind_add, bind_assoc, bind_single, commLeftBimodAct, bind_zero_fn, span_zero_add]
            have hm0 : F2Span.bind (A.mulOnList (a :: b :: c :: xs3)) (fun xs' => commLeftBimodAct M xs' m []) = F2Span.zero := by
              simp only [DGAlg.mulOnList, bind_add, bind_assoc, bind_single, commLeftBimodAct, bind_zero_fn, span_zero_add]
            have hbar0 : F2Span.bind (A.barIntDiff (a :: b :: c :: xs3)) (fun xs' => commLeftBimodAct M xs' m []) = F2Span.zero := by
              unfold DGAlg.barIntDiff; rw [bind_add, hd0, hm0, span_zero_add]
            have hnil0 : F2Span.bind (A.barIntDiff []) (fun ys' => commLeftBimodAct M (a :: b :: c :: xs3) m ys') = F2Span.zero := by
              simp only [DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, span_zero_add, bind_zero]
            rw [h1, hbar0, hnil0, span_zero_add, span_zero_add]
        | cons c ys1 =>
          have h1 : F2Span.sumList ((listSplits (a :: b :: xs2)).flatMap fun px =>
              (listSplits (c :: ys1)).map fun py =>
                F2Span.bind (commLeftBimodAct M px.2 m py.1) (fun m' => commLeftBimodAct M px.1 m' py.2)) = F2Span.zero := by
            have hlen_sp : ∀ (l : List α) (p : List α × List α), p ∈ listSplits l → p.1.length + p.2.length = l.length := by
              intro l
              induction l with
              | nil => intro p hp; simp only [listSplits, List.mem_singleton] at hp; subst hp; rfl
              | cons z zs ihz =>
                intro p hp
                simp only [listSplits, List.mem_cons, List.mem_map] at hp
                rcases hp with rfl | ⟨q, hq, rfl⟩
                · simp only [List.length_nil, Nat.zero_add]
                · simp only [List.length_cons, Nat.succ_add, ihz q hq]
            rw [sumList_flatMap_id]
            refine sumList_map_zero_of _ (fun px hpx => ?_)
            refine sumList_map_zero_of _ (fun py hpy => ?_)
            have htot : (px.2.length + py.1.length) + (px.1.length + py.2.length) ≥ 3 := by
              have hx := hlen_sp (a :: b :: xs2) px hpx
              have hy := hlen_sp (c :: ys1) py hpy
              simp only [List.length_cons] at hx hy
              omega
            match Nat.decLe 2 (px.2.length + py.1.length) with
            | isTrue hA => rw [hzero_ge2 px.2 py.1 m hA, bind_zero]
            | isFalse hA =>
              have hB : px.1.length + py.2.length ≥ 2 := by omega
              rw [bind_congr _ (fun m' => hzero_ge2 px.1 py.2 m' hB), bind_zero_fn]
          have h2 : F2Span.bind (A.barIntDiff (a :: b :: xs2)) (fun xs' => commLeftBimodAct M xs' m (c :: ys1)) = F2Span.zero := by
            have hne : ∀ xs', xs' ≠ [] → commLeftBimodAct M xs' m (c :: ys1) = F2Span.zero := by
              intro xs' hxs'
              cases xs' with
              | nil => exact absurd rfl hxs'
              | cons _ xs'' => cases xs'' <;> rfl
            rw [barIntDiff_nonempty A a (b :: xs2) _ (fun _ => F2Span.zero) hne, bind_zero_fn]
          have h3 : F2Span.bind (A.barIntDiff (c :: ys1)) (fun ys' => commLeftBimodAct M (a :: b :: xs2) m ys') = F2Span.zero :=
            bind_zero_fn _
          rw [h1, h2, h3, span_zero_add, span_zero_add]

private theorem part3_comm {α μ ν : Type} (A : DGAlg α) (hcomm : A.IsStrictlyCommutative)
    (M : LeftAInfMod A μ) (hstrict : M.IsStrictDG) (N : LeftAInfMod A ν) :
    ∃ B : AInfBimod A μ,
      B.b = commLeftBimodAct M ∧
      (∀ a t, bimodBarAct B N [a] t = naiveLeftAct M a t) ∧
      (∀ a b zs t, bimodBarAct B N (a :: b :: zs) t = F2Span.zero) := by
  refine ⟨commLeftBimod hcomm M hstrict, rfl, ?_, ?_⟩
  · intro a ⟨m, xs, y⟩
    simp only [bimodBarAct, commLeftBimod, naiveLeftAct]
    cases xs with
    | nil =>
      simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        commLeftBimodAct, span_add_zero]
    | cons x xs' =>
      simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons,
        commLeftBimodAct, bind_zero, sumList_map_zero, span_add_zero]
  · intro a b zs ⟨m, xs, y⟩
    simp only [bimodBarAct, commLeftBimod, commLeftBimodAct]
    exact sumList_map_zero_of _ (fun _ _ => rfl)

/-! ## Section 8: Part 4 — Cohomology Commutativity, Induced $H^*(A)$-Module, and Bar $\mathrm{Tor}$ -/

private theorem homMul_comm_of_opHom {α : Type} (A : DGAlg α) (f : AInfOpHom A)
    (hf1 : ∀ a, f.f [a] = F2Span.single a) (x y : Homology A.toChain) :
    homMul A x y = homMul A y x := by
  induction x using Quot.ind with | _ cx =>
  induction y using Quot.ind with | _ cy =>
  -- Witness homotopy b = sum f_2(a, c) for a ∈ cx.1, c ∈ cy.1
  let b : F2Span α := F2Span.bind cx.1 (fun a => F2Span.bind cy.1 (fun c => f.f [a, c]))
  refine Quot.sound ⟨b, ?_⟩
  show F2Span.add (A.mulSpan cx.1 cy.1) (A.mulSpan cy.1 cx.1) = A.dSpan b
  have hpair : ∀ a c : α,
      F2Span.add (A.mul a c) (A.mul c a) =
      F2Span.add (A.dSpan (f.f [a, c]))
        (F2Span.add (F2Span.bind (A.d a) (fun a' => f.f [a', c]))
                    (F2Span.bind (A.d c) (fun c' => f.f [a, c']))) := by
    intro a c
    have hf := f.ainf_eq [a, c] (by intro h; cases h)
    have hsp : F2Span.sumList ((listNonEmptySplits [a, c]).map fun p => A.mulSpan (f.f p.2) (f.f p.1)) =
        A.mul c a := by
      simp only [listNonEmptySplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        hf1, DGAlg.mulSpan, bind_single, span_add_zero]
    have hbar : F2Span.bind (A.barIntDiff [a, c]) f.f =
        F2Span.add
          (F2Span.add (F2Span.bind (A.d a) (fun a' => f.f [a', c]))
                      (F2Span.bind (A.d c) (fun c' => f.f [a, c'])))
          (A.mul a c) := by
      unfold DGAlg.barIntDiff
      rw [bind_add]
      congr 1
      · simp only [DGAlg.dOnList, bind_zero, bind_add, bind_assoc, bind_single, span_add_zero]
      · simp only [DGAlg.mulOnList, bind_zero, bind_assoc, bind_single, span_add_zero]
        rw [bind_congr (A.mul a c) hf1]
        refine span_ind (P := fun s => F2Span.bind s F2Span.single = s) (A.mul a c) rfl (fun _ => rfl)
          (fun u v ihu ihv => by rw [bind_add, ihu, ihv])
    rw [hsp, hbar] at hf
    have hre : ∀ D B1 B2 M1 M2 : F2Span α,
        F2Span.add (F2Span.add D (F2Span.add (F2Span.add B1 B2) M1)) M2 = F2Span.zero →
        F2Span.add M1 M2 = F2Span.add D (F2Span.add B1 B2) := by
      intro D B1 B2 M1 M2 h
      have h' : F2Span.add (F2Span.add M1 M2) (F2Span.add D (F2Span.add B1 B2)) = F2Span.zero := by
        rw [span_add_comm (F2Span.add M1 M2)]
        rw [span_add_comm (F2Span.add B1 B2) M1, ← span_add_assoc D M1 (F2Span.add B1 B2),
          span_add_assoc (F2Span.add D M1) (F2Span.add B1 B2) M2,
          span_swap4 D M1 (F2Span.add B1 B2) M2] at h
        exact h
      exact (span_add_eq_zero_iff _ _).mp h'
    exact hre _ _ _ _ _ hf
  have h1 : F2Span.add (A.mulSpan cx.1 cy.1) (A.mulSpan cy.1 cx.1) =
      F2Span.bind cx.1 (fun a => F2Span.bind cy.1 (fun c => F2Span.add (A.mul a c) (A.mul c a))) := by
    unfold DGAlg.mulSpan
    rw [bind_swap cy.1 cx.1 (fun c a => A.mul c a), ← bind_add_fn]
    refine bind_congr cx.1 (fun a => (bind_add_fn cy.1 _ _).symm)
  rw [h1]
  have h2 : F2Span.bind cx.1 (fun a => F2Span.bind cy.1 (fun c => F2Span.add (A.mul a c) (A.mul c a))) =
      F2Span.add (A.dSpan b)
        (F2Span.add
          (F2Span.bind (A.dSpan cx.1) (fun a' => F2Span.bind cy.1 (fun c => f.f [a', c])))
          (F2Span.bind cx.1 (fun a => F2Span.bind (A.dSpan cy.1) (fun c' => f.f [a, c'])))) := by
    have hfn : ∀ a : α, F2Span.bind cy.1 (fun c => F2Span.add (A.mul a c) (A.mul c a)) =
        F2Span.add
          (A.dSpan (F2Span.bind cy.1 (fun c => f.f [a, c])))
          (F2Span.add
            (F2Span.bind (A.d a) (fun a' => F2Span.bind cy.1 (fun c => f.f [a', c])))
            (F2Span.bind (A.dSpan cy.1) (fun c' => f.f [a, c']))) := by
      intro a
      rw [bind_congr cy.1 (fun c => hpair a c), bind_add_fn, bind_add_fn]
      congr 1
      · unfold DGAlg.dSpan; exact (bind_assoc _ _ _).symm
      · congr 1
        · exact bind_swap cy.1 (A.d a) (fun c a' => f.f [a', c])
        · unfold DGAlg.dSpan; exact (bind_assoc _ _ _).symm
    rw [bind_congr cx.1 hfn, bind_add_fn, bind_add_fn]
    congr 1
    · unfold DGAlg.dSpan; exact (bind_assoc _ _ _).symm
    · congr 1
      · unfold DGAlg.dSpan; exact (bind_assoc _ _ _).symm
  rw [h2]
  have hcx : A.dSpan cx.1 = F2Span.zero := cx.2
  have hcy : A.dSpan cy.1 = F2Span.zero := cy.2
  rw [hcx, hcy, bind_zero]
  simp only [bind_zero, bind_zero_fn, span_add_zero]

private theorem exists_inducedHomologyLeftMod {α ν : Type} (A : DGAlg α) (L : LeftAInfMod A ν) :
    ∃ actH : Homology A.toChain → Homology L.toChain → Homology L.toChain,
      IsInducedHomologyLeftMod L actH := by
  let dL : F2Span ν → F2Span ν := fun z => F2Span.bind z (L.act [])
  let actS : F2Span α → F2Span ν → F2Span ν := fun u z => F2Span.bind u (fun a => F2Span.bind z (L.act [a]))
  have hactS_add_l : ∀ u₁ u₂ z, actS (F2Span.add u₁ u₂) z = F2Span.add (actS u₁ z) (actS u₂ z) :=
    fun u₁ u₂ z => bind_add u₁ u₂ _
  have hactS_add_r : ∀ u z₁ z₂, actS u (F2Span.add z₁ z₂) = F2Span.add (actS u z₁) (actS u z₂) := by
    intro u z₁ z₂
    simp only [actS]
    rw [← bind_add_fn]
    exact bind_congr u (fun a => bind_add z₁ z₂ _)
  have hactS_zero_l : ∀ z, actS F2Span.zero z = F2Span.zero := fun _ => rfl
  have hactS_zero_r : ∀ u, actS u F2Span.zero = F2Span.zero := fun u => bind_zero_fn u
  have hdL_actS : ∀ u z, dL (actS u z) = F2Span.add (actS u (dL z)) (actS (A.dSpan u) z) := by
    intro u z
    have hbase : ∀ (a : α) (y : ν),
        F2Span.bind (L.act [a] y) (L.act []) =
        F2Span.add (F2Span.bind (L.act [] y) (L.act [a])) (F2Span.bind (A.d a) (fun a' => L.act [a'] y)) := by
      intro a y
      have h := L.ainf_eq [a] y
      simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero, bind_assoc, bind_single,
        span_add_zero] at h
      rw [span_add_assoc] at h
      exact (span_add_eq_zero_iff _ _).mp h
    simp only [dL, actS, DGAlg.dSpan]
    rw [bind_assoc, bind_assoc]
    have h1 : ∀ a : α,
        F2Span.bind (F2Span.bind z (L.act [a])) (L.act []) =
        F2Span.add
          (F2Span.bind (F2Span.bind z (L.act [])) (L.act [a]))
          (F2Span.bind (A.d a) (fun a' => F2Span.bind z (L.act [a']))) := by
      intro a
      rw [bind_assoc, bind_assoc, bind_congr z (hbase a), bind_add_fn]
      congr 1
      exact bind_swap z (A.d a) (fun y a' => L.act [a'] y)
    rw [bind_congr u h1, bind_add_fn]
  have hcyc : ∀ (ca : Cycle A.toChain) (cz : Cycle L.toChain),
      L.toChain.d.toFun (actS ca.1 cz.1) = F2Span.zero := by
    intro ca cz
    change dL (actS ca.1 cz.1) = F2Span.zero
    have hca : A.dSpan ca.1 = F2Span.zero := ca.2
    have hcz : dL cz.1 = F2Span.zero := cz.2
    rw [hdL_actS, hca, hcz, hactS_zero_l, hactS_zero_r, span_zero_add]
  let actH : Homology A.toChain → Homology L.toChain → Homology L.toChain := fun x z =>
    Quot.lift (fun ca =>
      Quot.lift (fun cz => homologyClass ⟨actS ca.1 cz.1, hcyc ca cz⟩)
        (fun cz₁ cz₂ ⟨b, hb⟩ => Quot.sound ⟨actS ca.1 b, by
          show F2Span.add (actS ca.1 cz₁.1) (actS ca.1 cz₂.1) = dL (actS ca.1 b)
          have hca : A.dSpan ca.1 = F2Span.zero := ca.2
          have hb' : F2Span.add cz₁.1 cz₂.1 = dL b := hb
          rw [← hactS_add_r, hb', hdL_actS, hca, hactS_zero_l, span_add_zero]⟩) z)
      (fun ca₁ ca₂ ⟨b, hb⟩ => by
        induction z using Quot.ind with | _ cz =>
        refine Quot.sound ⟨actS b cz.1, ?_⟩
        show F2Span.add (actS ca₁.1 cz.1) (actS ca₂.1 cz.1) = dL (actS b cz.1)
        have hcz : dL cz.1 = F2Span.zero := cz.2
        have hb' : F2Span.add ca₁.1 ca₂.1 = A.dSpan b := hb
        rw [← hactS_add_l, hb', hdL_actS, hcz, hactS_zero_r, span_zero_add]) x
  refine ⟨actH, ?_, ?_, ?_, ?_⟩
  · intro ca cz
    exact ⟨hcyc ca cz, rfl⟩
  · intro x y z
    induction x using Quot.ind with | _ cx =>
    induction y using Quot.ind with | _ cy =>
    induction z using Quot.ind with | _ cz =>
    refine Quot.sound ⟨F2Span.zero, ?_⟩
    show F2Span.add (actS (F2Span.add cx.1 cy.1) cz.1) (F2Span.add (actS cx.1 cz.1) (actS cy.1 cz.1)) = dL F2Span.zero
    rw [hactS_add_l, span_add_self]; rfl
  · intro x z₁ z₂
    induction x using Quot.ind with | _ cx =>
    induction z₁ using Quot.ind with | _ cz₁ =>
    induction z₂ using Quot.ind with | _ cz₂ =>
    refine Quot.sound ⟨F2Span.zero, ?_⟩
    show F2Span.add (actS cx.1 (F2Span.add cz₁.1 cz₂.1)) (F2Span.add (actS cx.1 cz₁.1) (actS cx.1 cz₂.1)) = dL F2Span.zero
    rw [hactS_add_r, span_add_self]; rfl
  · intro x y z
    induction x using Quot.ind with | _ cx =>
    induction y using Quot.ind with | _ cy =>
    induction z using Quot.ind with | _ cz =>
    let b : F2Span ν := F2Span.bind cx.1 (fun a => F2Span.bind cy.1 (fun c => F2Span.bind cz.1 (L.act [a, c])))
    refine Quot.sound ⟨b, ?_⟩
    show F2Span.add (actS (A.mulSpan cx.1 cy.1) cz.1) (actS cx.1 (actS cy.1 cz.1)) = dL b
    have hbase2 : ∀ (a c : α) (m : ν),
        F2Span.add (F2Span.bind (A.mul a c) (fun ac => L.act [ac] m)) (F2Span.bind (L.act [c] m) (L.act [a])) =
        F2Span.add
          (F2Span.bind (L.act [a, c] m) (L.act []))
          (F2Span.add
            (F2Span.bind (L.act [] m) (L.act [a, c]))
            (F2Span.add
              (F2Span.bind (A.d a) (fun a' => L.act [a', c] m))
              (F2Span.bind (A.d c) (fun c' => L.act [a, c'] m)))) := by
      intro a c m
      have h := L.ainf_eq [a, c] m
      simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
        DGAlg.barIntDiff, DGAlg.dOnList, DGAlg.mulOnList, bind_zero, bind_add, bind_assoc,
        bind_single, span_add_zero] at h
      have hre : ∀ D1 M2 D2 B1 B2 M1 : F2Span ν,
          F2Span.add (F2Span.add D1 (F2Span.add M2 D2)) (F2Span.add (F2Span.add B1 B2) M1) = F2Span.zero →
          F2Span.add M1 M2 = F2Span.add D1 (F2Span.add D2 (F2Span.add B1 B2)) := by
        intro D1 M2 D2 B1 B2 M1 heq
        have h' : F2Span.add (F2Span.add M1 M2) (F2Span.add D1 (F2Span.add D2 (F2Span.add B1 B2))) = F2Span.zero := by
          rw [span_add_comm M1 M2, span_add_comm (F2Span.add M2 M1)]
          have hstep1 : F2Span.add (F2Span.add D1 (F2Span.add M2 D2)) (F2Span.add (F2Span.add B1 B2) M1) =
              F2Span.add (F2Span.add D1 (F2Span.add D2 (F2Span.add B1 B2))) (F2Span.add M2 M1) := by
            rw [span_add_comm M2 D2, ← span_add_assoc D1 D2 M2,
              span_swap4 (F2Span.add D1 D2) M2 (F2Span.add B1 B2) M1,
              span_add_assoc D1 D2 (F2Span.add B1 B2)]
          rw [← hstep1]; exact heq
        exact (span_add_eq_zero_iff _ _).mp h'
      exact hre _ _ _ _ _ _ h
    have hL : F2Span.add (actS (A.mulSpan cx.1 cy.1) cz.1) (actS cx.1 (actS cy.1 cz.1)) =
        F2Span.bind cx.1 (fun a => F2Span.bind cy.1 (fun c => F2Span.bind cz.1 (fun m =>
          F2Span.add (F2Span.bind (A.mul a c) (fun ac => L.act [ac] m))
                     (F2Span.bind (L.act [c] m) (L.act [a]))))) := by
      have h1 : actS (A.mulSpan cx.1 cy.1) cz.1 =
          F2Span.bind cx.1 (fun a => F2Span.bind cy.1 (fun c => F2Span.bind cz.1 (fun m =>
            F2Span.bind (A.mul a c) (fun ac => L.act [ac] m)))) := by
        simp only [actS, DGAlg.mulSpan]
        rw [bind_assoc]
        refine bind_congr cx.1 (fun a => ?_)
        rw [bind_assoc]
        refine bind_congr cy.1 (fun c => ?_)
        exact bind_swap (A.mul a c) cz.1 (fun ac m => L.act [ac] m)
      have h2 : actS cx.1 (actS cy.1 cz.1) =
          F2Span.bind cx.1 (fun a => F2Span.bind cy.1 (fun c => F2Span.bind cz.1 (fun m =>
            F2Span.bind (L.act [c] m) (L.act [a])))) := by
        simp only [actS]
        refine bind_congr cx.1 (fun a => ?_)
        rw [bind_assoc]
        refine bind_congr cy.1 (fun c => ?_)
        exact bind_assoc _ _ _
      rw [h1, h2, ← bind_add_fn]
      refine bind_congr cx.1 (fun a => ?_)
      rw [← bind_add_fn]
      refine bind_congr cy.1 (fun c => ?_)
      exact (bind_add_fn cz.1 _ _).symm
    rw [hL]
    have hsub : ∀ a c : α,
        F2Span.bind cz.1 (fun m =>
          F2Span.add (F2Span.bind (A.mul a c) (fun ac => L.act [ac] m))
                     (F2Span.bind (L.act [c] m) (L.act [a]))) =
        F2Span.add
          (dL (F2Span.bind cz.1 (L.act [a, c])))
          (F2Span.add
            (F2Span.bind (dL cz.1) (L.act [a, c]))
            (F2Span.add
              (F2Span.bind (A.d a) (fun a' => F2Span.bind cz.1 (L.act [a', c])))
              (F2Span.bind (A.d c) (fun c' => F2Span.bind cz.1 (L.act [a, c']))))) := by
      intro a c
      rw [bind_congr cz.1 (hbase2 a c), bind_add_fn, bind_add_fn, bind_add_fn]
      congr 1
      · exact (bind_assoc _ _ _).symm
      · congr 1
        · exact (bind_assoc _ _ _).symm
        · congr 1
          · exact bind_swap cz.1 (A.d a) (fun m a' => L.act [a', c] m)
          · exact bind_swap cz.1 (A.d c) (fun m c' => L.act [a, c'] m)
    have hcz : dL cz.1 = F2Span.zero := cz.2
    have hca : A.dSpan cx.1 = F2Span.zero := cx.2
    have hcb : A.dSpan cy.1 = F2Span.zero := cy.2
    have hsub2 : ∀ a c : α,
        F2Span.bind cz.1 (fun m =>
          F2Span.add (F2Span.bind (A.mul a c) (fun ac => L.act [ac] m))
                     (F2Span.bind (L.act [c] m) (L.act [a]))) =
        F2Span.add
          (dL (F2Span.bind cz.1 (L.act [a, c])))
          (F2Span.add
            (F2Span.bind (A.d a) (fun a' => F2Span.bind cz.1 (L.act [a', c])))
            (F2Span.bind (A.d c) (fun c' => F2Span.bind cz.1 (L.act [a, c'])))) := by
      intro a c; rw [hsub a c, hcz, bind_zero, span_zero_add]
    have hsub3 : ∀ a : α,
        F2Span.bind cy.1 (fun c => F2Span.bind cz.1 (fun m =>
          F2Span.add (F2Span.bind (A.mul a c) (fun ac => L.act [ac] m))
                     (F2Span.bind (L.act [c] m) (L.act [a])))) =
        F2Span.add
          (dL (F2Span.bind cy.1 (fun c => F2Span.bind cz.1 (L.act [a, c]))))
          (F2Span.bind (A.d a) (fun a' => F2Span.bind cy.1 (fun c => F2Span.bind cz.1 (L.act [a', c])))) := by
      intro a
      rw [bind_congr cy.1 (hsub2 a), bind_add_fn, bind_add_fn]
      have hcy0 : F2Span.bind cy.1 (fun c => F2Span.bind (A.d c) (fun c' => F2Span.bind cz.1 (L.act [a, c']))) = F2Span.zero := by
        rw [← bind_assoc]; change F2Span.bind (A.dSpan cy.1) _ = F2Span.zero; rw [hcb, bind_zero]
      rw [hcy0, span_add_zero]
      congr 1
      · exact (bind_assoc _ _ _).symm
      · exact bind_swap cy.1 (A.d a) (fun c a' => F2Span.bind cz.1 (L.act [a', c]))
    rw [bind_congr cx.1 hsub3, bind_add_fn]
    have hcx0 : F2Span.bind cx.1 (fun a => F2Span.bind (A.d a) (fun a' =>
        F2Span.bind cy.1 (fun c => F2Span.bind cz.1 (L.act [a', c])))) = F2Span.zero := by
      rw [← bind_assoc]; change F2Span.bind (A.dSpan cx.1) _ = F2Span.zero; rw [hca, bind_zero]
    rw [hcx0, span_add_zero]
    exact (bind_assoc _ _ _).symm

private theorem dualNum_barIntDiff_zero (xs : List Unit) :
    dualNumAlg.barIntDiff xs = F2Span.zero := by
  have hd : ∀ l : List Unit, dualNumAlg.dOnList l = F2Span.zero := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => unfold DGAlg.dOnList; rw [ih]; exact span_zero_add F2Span.zero
  have hm : ∀ l : List Unit, dualNumAlg.mulOnList l = F2Span.zero := by
    intro l; induction l with
    | nil => rfl
    | cons _ t ih =>
      cases t with
      | nil => rfl
      | cons _ _ => unfold DGAlg.mulOnList; rw [ih]; exact span_zero_add F2Span.zero
  unfold DGAlg.barIntDiff
  rw [hd, hm, span_zero_add]

private theorem part4_dualNum_tor
    (hd2 : ∀ t, F2Span.bind
      (barDiff dualNumAlg (pullbackRact dualNumIdOpHom dualNumTrivMod) dualNumTrivMod.act t)
      (barDiff dualNumAlg (pullbackRact dualNumIdOpHom dualNumTrivMod) dualNumTrivMod.act) =
      F2Span.zero) :
    let C : F2Chain (F2Span (BarBasis Unit Unit Unit)) :=
      spanChain (barDiff dualNumAlg (pullbackRact dualNumIdOpHom dualNumTrivMod) dualNumTrivMod.act) hd2
    ∀ n : Nat, ∃ (hc : C.d.toFun (F2Span.single ((), List.replicate n (), ())) = F2Span.zero),
      homologyClass (C := C) ⟨F2Span.single ((), List.replicate n (), ()), hc⟩ ≠
      homologyZero C := by
  intro C n
  have hdiff0 : ∀ t : BarBasis Unit Unit Unit,
      barDiff dualNumAlg (pullbackRact dualNumIdOpHom dualNumTrivMod) dualNumTrivMod.act t = F2Span.zero := by
    intro ⟨m, xs, y⟩
    have hpb0 : ∀ l : List Unit, pullbackRact dualNumIdOpHom dualNumTrivMod m l = F2Span.zero := by
      intro l
      rw [partAll_pullback]
      exact sumList_map_zero_of _ (fun _ _ => bind_zero_fn _)
    unfold barDiff; dsimp only
    have hs1 : F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (pullbackRact dualNumIdOpHom dualNumTrivMod m p.1)
          (fun m' => F2Span.single (m', p.2, y))) = F2Span.zero :=
      sumList_map_zero_of _ (fun p _ => by rw [hpb0, bind_zero])
    have hs2 : F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (dualNumTrivMod.act p.2 y)
          (fun y' => F2Span.single (m, p.1, y'))) = F2Span.zero :=
      sumList_map_zero_of _ (fun _ _ => rfl)
    rw [hs1, dualNum_barIntDiff_zero, bind_zero, hs2, span_zero_add, span_zero_add]
  have hd_all : ∀ s : F2Span (BarBasis Unit Unit Unit), C.d.toFun s = F2Span.zero := by
    intro s
    change F2Span.bind s (barDiff dualNumAlg (pullbackRact dualNumIdOpHom dualNumTrivMod) dualNumTrivMod.act) = F2Span.zero
    rw [bind_congr s hdiff0, bind_zero_fn]
  have hc : C.d.toFun (F2Span.single ((), List.replicate n (), ())) = F2Span.zero := hd_all _
  refine ⟨hc, ?_⟩
  intro heq
  let ev : Homology C → Bool := Quot.lift
    (fun c => (coeff (((), List.replicate n (), ()) : BarBasis Unit Unit Unit)).toFun c.1)
    (fun c₁ c₂ ⟨b, hb⟩ => by
      have h0 : F2Span.add c₁.1 c₂.1 = F2Span.zero := hb.trans (hd_all b)
      have heq12 : c₁.1 = c₂.1 := (span_add_eq_zero_iff c₁.1 c₂.1).mp h0
      rw [heq12])
  have hv := congrArg ev heq
  have hL : ev (homologyClass (C := C) ⟨F2Span.single ((), List.replicate n (), ()), hc⟩) = true := by
    change decide (((), List.replicate n (), ()) = ((), List.replicate n (), ())) = true
    exact decide_eq_true rfl
  have hR : ev (homologyZero C) = false := rfl
  rw [hL, hR] at hv
  exact Bool.noConfusion hv

/-! ## Section 9: Part 5 — Strict Separation Beyond Classical Commutative Algebra -/

private def sepMod1 : LeftAInfMod dualNumAlg Bool where
  act := sepMod1Act
  ainf_eq := fun xs y => by
    have h1 : F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (sepMod1Act p.2 y) (fun y' => sepMod1Act p.1 y')) = F2Span.zero :=
      sumList_map_zero_of _ (fun _ _ => rfl)
    rw [h1, dualNum_barIntDiff_zero, bind_zero, span_zero_add]

private def sepMod2 : LeftAInfMod dualNumAlg Bool where
  act := sepMod2Act
  ainf_eq := fun xs y => by
    have htrue : ∀ (l : List Unit), sepMod2Act l true = F2Span.zero := by
      intro l; cases l with
      | nil => rfl
      | cons _ r => cases r with | nil => rfl | cons _ r' => cases r' <;> rfl
    have hpair : ∀ (u v : List Unit),
        F2Span.bind (sepMod2Act v y) (fun y' => sepMod2Act u y') = F2Span.zero := by
      intro u v
      cases v with
      | nil => rfl
      | cons _ vr =>
        cases vr with
        | nil => rfl
        | cons _ vr' =>
          cases vr' with
          | nil =>
            cases y with
            | false => simp only [sepMod2Act, bind_single]
            | true => rfl
          | cons _ _ => rfl
    have h1 : F2Span.sumList ((listSplits xs).map fun p =>
        F2Span.bind (sepMod2Act p.2 y) (fun y' => sepMod2Act p.1 y')) = F2Span.zero :=
      sumList_map_zero_of _ (fun p _ => hpair p.1 p.2)
    rw [h1, dualNum_barIntDiff_zero, bind_zero, span_zero_add]

private theorem part5_separation :
    ∃ (M1 M2 : LeftAInfMod dualNumAlg Bool)
      (hd1 : ∀ t, F2Span.bind
        (barDiff dualNumAlg (pullbackRact dualNumIdOpHom M1) dualNumTrivMod.act t)
        (barDiff dualNumAlg (pullbackRact dualNumIdOpHom M1) dualNumTrivMod.act) = F2Span.zero)
      (hd2 : ∀ t, F2Span.bind
        (barDiff dualNumAlg (pullbackRact dualNumIdOpHom M2) dualNumTrivMod.act t)
        (barDiff dualNumAlg (pullbackRact dualNumIdOpHom M2) dualNumTrivMod.act) = F2Span.zero),
      M1.act = sepMod1Act ∧ M2.act = sepMod2Act ∧
      (∃ (e : F2Iso (homologyVec M1.toChain) (homologyVec M2.toChain))
        (act1 : Homology dualNumAlg.toChain → Homology M1.toChain → Homology M1.toChain)
        (act2 : Homology dualNumAlg.toChain → Homology M2.toChain → Homology M2.toChain),
        IsInducedHomologyLeftMod M1 act1 ∧
        IsInducedHomologyLeftMod M2 act2 ∧
        ∀ x z, e.toLin.toFun (act1 x z) = act2 x (e.toLin.toFun z)) ∧
      let C1 : F2Chain (F2Span (BarBasis Unit Bool Unit)) :=
        spanChain (barDiff dualNumAlg (pullbackRact dualNumIdOpHom M1) dualNumTrivMod.act) hd1
      let C2 : F2Chain (F2Span (BarBasis Unit Bool Unit)) :=
        spanChain (barDiff dualNumAlg (pullbackRact dualNumIdOpHom M2) dualNumTrivMod.act) hd2
      ¬ Nonempty (F2Iso (homologyVec C1) (homologyVec C2)) := by
  let R1 : RightAInfMod dualNumAlg Bool := ⟨pullbackRact dualNumIdOpHom sepMod1, pullback_isRightAInfMod dualNumIdOpHom sepMod1⟩
  let R2 : RightAInfMod dualNumAlg Bool := ⟨pullbackRact dualNumIdOpHom sepMod2, pullback_isRightAInfMod dualNumIdOpHom sepMod2⟩
  let hd1 := barDiff_sq dualNumAlg R1 dualNumTrivMod
  let hd2 := barDiff_sq dualNumAlg R2 dualNumTrivMod
  refine ⟨sepMod1, sepMod2, hd1, hd2, rfl, rfl, ?_, ?_⟩
  · -- Part 5A: Isomorphism of H^*(A)-modules H^*(sepMod1) ≅ H^*(sepMod2)
    have hzero_d1 : ∀ s : F2Span Bool, sepMod1.toChain.d.toFun s = F2Span.zero := fun s => bind_zero_fn s
    have hzero_d2 : ∀ s : F2Span Bool, sepMod2.toChain.d.toFun s = F2Span.zero := fun s => bind_zero_fn s
    let toF : Homology sepMod1.toChain → Homology sepMod2.toChain :=
      Quot.lift (fun c => homologyClass (C := sepMod2.toChain) ⟨c.1, hzero_d2 c.1⟩)
        (fun c₁ c₂ ⟨b, hb⟩ => Quot.sound ⟨b, hb.trans (hzero_d1 b) |>.trans (hzero_d2 b).symm⟩)
    let invF : Homology sepMod2.toChain → Homology sepMod1.toChain :=
      Quot.lift (fun c => homologyClass (C := sepMod1.toChain) ⟨c.1, hzero_d1 c.1⟩)
        (fun c₁ c₂ ⟨b, hb⟩ => Quot.sound ⟨b, hb.trans (hzero_d2 b) |>.trans (hzero_d1 b).symm⟩)
    let e : F2Iso (homologyVec sepMod1.toChain) (homologyVec sepMod2.toChain) := {
      toLin := {
        toFun := toF
        map_zero := rfl
        map_add := fun x y => by
          induction x using Quot.ind with | _ cx =>
          induction y using Quot.ind with | _ cy =>
          rfl
      }
      invLin := {
        toFun := invF
        map_zero := rfl
        map_add := fun x y => by
          induction x using Quot.ind with | _ cx =>
          induction y using Quot.ind with | _ cy =>
          rfl
      }
      left_inv := fun x => by induction x using Quot.ind with | _ cx => rfl
      right_inv := fun y => by induction y using Quot.ind with | _ cy => rfl
    }
    rcases exists_inducedHomologyLeftMod dualNumAlg sepMod1 with ⟨act1, hact1⟩
    rcases exists_inducedHomologyLeftMod dualNumAlg sepMod2 with ⟨act2, hact2⟩
    refine ⟨e, act1, act2, hact1, hact2, ?_⟩
    intro x z
    induction x using Quot.ind with | _ ca =>
    induction z using Quot.ind with | _ cz =>
    rcases hact1.1 ca cz with ⟨hc1, heq1⟩
    rcases hact2.1 ca ⟨cz.1, hzero_d2 cz.1⟩ with ⟨hc2, heq2⟩
    change toF (act1 (homologyClass ca) (homologyClass cz)) = act2 (homologyClass ca) (toF (homologyClass cz))
    rw [heq1]
    change toF (homologyClass ⟨F2Span.bind ca.1 (fun a => F2Span.bind cz.1 (sepMod1.act [a])), hc1⟩) =
      act2 (homologyClass ca) (homologyClass ⟨cz.1, hzero_d2 cz.1⟩)
    rw [heq2]
    have ha1 : F2Span.bind ca.1 (fun a => F2Span.bind cz.1 (sepMod1.act [a])) = F2Span.zero := by
      have h0 : ∀ a : Unit, F2Span.bind cz.1 (sepMod1.act [a]) = F2Span.zero := fun _ => bind_zero_fn cz.1
      rw [bind_congr ca.1 h0, bind_zero_fn]
    have ha2 : F2Span.bind ca.1 (fun a => F2Span.bind cz.1 (sepMod2.act [a])) = F2Span.zero := by
      have h0 : ∀ a : Unit, F2Span.bind cz.1 (sepMod2.act [a]) = F2Span.zero := fun _ => by
        have h' : ∀ b : Bool, sepMod2.act [()] b = F2Span.zero := fun b => by cases b <;> rfl
        rw [bind_congr cz.1 h', bind_zero_fn]
      rw [bind_congr ca.1 h0, bind_zero_fn]
    refine Quot.sound ⟨F2Span.zero, ?_⟩
    show F2Span.add (F2Span.bind ca.1 (fun a => F2Span.bind cz.1 (sepMod1.act [a])))
                    (F2Span.bind ca.1 (fun a => F2Span.bind cz.1 (sepMod2.act [a]))) =
         sepMod2.toChain.d.toFun F2Span.zero
    rw [ha1, ha2, hzero_d2, span_zero_add]
  · -- Part 5B: Non-isomorphism of bar cohomologies (Homology C1 has >= 5 elements, Homology C2 has <= 4)
    dsimp only
    intro ⟨iso⟩
    let C1 : F2Chain (F2Span (BarBasis Unit Bool Unit)) :=
      spanChain (barDiff dualNumAlg (pullbackRact dualNumIdOpHom sepMod1) dualNumTrivMod.act) hd1
    let C2 : F2Chain (F2Span (BarBasis Unit Bool Unit)) :=
      spanChain (barDiff dualNumAlg (pullbackRact dualNumIdOpHom sepMod2) dualNumTrivMod.act) hd2
    -- Step 1: C1 has zero differential, hence 5 pairwise distinct homology classes
    have hdiff1 : ∀ t : BarBasis Unit Bool Unit,
        barDiff dualNumAlg (pullbackRact dualNumIdOpHom sepMod1) dualNumTrivMod.act t = F2Span.zero := by
      intro ⟨m, xs, y⟩
      have hpb0 : ∀ l : List Unit, pullbackRact dualNumIdOpHom sepMod1 m l = F2Span.zero := by
        intro l; rw [partAll_pullback]; exact sumList_map_zero_of _ (fun _ _ => bind_zero_fn _)
      unfold barDiff; dsimp only
      have hs1 : F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.bind (pullbackRact dualNumIdOpHom sepMod1 m p.1)
            (fun m' => F2Span.single (m', p.2, y))) = F2Span.zero :=
        sumList_map_zero_of _ (fun p _ => by rw [hpb0, bind_zero])
      have hs2 : F2Span.sumList ((listSplits xs).map fun p =>
          F2Span.bind (dualNumTrivMod.act p.2 y)
            (fun y' => F2Span.single (m, p.1, y'))) = F2Span.zero :=
        sumList_map_zero_of _ (fun _ _ => rfl)
      rw [hs1, dualNum_barIntDiff_zero, bind_zero, hs2, span_zero_add, span_zero_add]
    have hd1_all : ∀ s : F2Span (BarBasis Unit Bool Unit), C1.d.toFun s = F2Span.zero := by
      intro s
      change F2Span.bind s (barDiff dualNumAlg (pullbackRact dualNumIdOpHom sepMod1) dualNumTrivMod.act) = F2Span.zero
      rw [bind_congr s hdiff1, bind_zero_fn]
    let cls1 : Nat → Homology C1 := fun n =>
      homologyClass (C := C1) ⟨F2Span.single (false, List.replicate n (), ()), hd1_all _⟩
    have hcls1_ne : ∀ i j : Nat, i ≠ j → cls1 i ≠ cls1 j := by
      intro i j hij heq
      let ev : Homology C1 → Bool := Quot.lift
        (fun c => (coeff ((false, List.replicate i (), ()) : BarBasis Unit Bool Unit)).toFun c.1)
        (fun c₁ c₂ ⟨b, hb⟩ => by
          have h0 : F2Span.add c₁.1 c₂.1 = F2Span.zero := hb.trans (hd1_all b)
          rw [(span_add_eq_zero_iff c₁.1 c₂.1).mp h0])
      have hv := congrArg ev heq
      have hL : ev (cls1 i) = true := by
        change decide ((false, List.replicate i (), ()) = (false, List.replicate i (), ())) = true
        exact decide_eq_true rfl
      have hR : ev (cls1 j) = false := by
        change decide ((false, List.replicate j (), ()) = (false, List.replicate i (), ())) = false
        have hne_rep : List.replicate j () ≠ List.replicate i () := by
          intro hr
          have hlen := congrArg List.length hr
          simp only [List.length_replicate] at hlen
          exact hij hlen.symm
        have hne_t : ((false, List.replicate j (), ()) : BarBasis Unit Bool Unit) ≠
            (false, List.replicate i (), ()) :=
          fun ht => hne_rep (congrArg (fun t => t.2.1) ht)
        exact decide_eq_false hne_t
      rw [hL, hR] at hv
      exact Bool.noConfusion hv
    -- Step 2: Compute pullbackRact for sepMod2 explicitly
    have hpb2_true : ∀ xs : List Unit, pullbackRact dualNumIdOpHom sepMod2 true xs = F2Span.zero := by
      intro xs; rw [partAll_pullback]
      refine sumList_map_zero_of _ (fun ps _ => ?_)
      have htr : ∀ as : List Unit, sepMod2.act as true = F2Span.zero := by
        intro as; cases as with
        | nil => rfl
        | cons _ r => cases r with | nil => rfl | cons _ r' => cases r' <;> rfl
      rw [bind_congr _ htr, bind_zero_fn]
    have hpb2_false : ∀ xs : List Unit,
        pullbackRact dualNumIdOpHom sepMod2 false xs =
        match xs with
        | [(), ()] => F2Span.single true
        | _ => F2Span.zero := by
      intro xs
      cases xs with
      | nil => rfl
      | cons a1 r1 =>
        cases a1
        cases r1 with
        | nil =>
          simp only [pullbackRact, listNonEmptyPartitions, List.map_cons, List.map_nil,
            List.reverse_cons, List.reverse_nil, List.nil_append, dualNumIdOpHom, expandList,
            bind_single, sepMod2, sepMod2Act, sumList_cons, sumList_nil, span_zero_add]
        | cons a2 r2 =>
          cases a2
          cases r2 with
          | nil =>
            have hparts : listNonEmptyPartitions [(), ()] = [[[()], [()]], [[(), ()]]] := rfl
            unfold pullbackRact; dsimp only
            rw [hparts]
            dsimp only [List.map, List.reverse, List.reverseAux, dualNumIdOpHom, expandList, sepMod2, sepMod2Act]
            simp only [bind_zero, bind_single, sumList_cons, sumList_nil, span_add_zero]
          | cons a3 r3 =>
            -- xs has length >= 3: every partition ps either has >= 3 blocks (so sepMod2Act vanishes)
            -- or has a block of length >= 2 (so dualNumIdOpHom.f vanishes on that block!)
            rw [partAll_pullback]
            refine sumList_map_zero_of _ (fun ps hps => ?_)
            -- Helper: if some block in ps has length >= 2, expandList (ps.reverse.map f) = 0
            have hexp_zero_of_mem : ∀ (L : List (F2Span Unit)), F2Span.zero ∈ L → expandList L = F2Span.zero := by
              intro L hmem
              induction L with
              | nil => cases hmem
              | cons s rest ihl =>
                simp only [List.mem_cons] at hmem
                rcases hmem with rfl | hmem
                · rfl
                · simp only [expandList, ihl hmem, bind_zero, bind_zero_fn]
            -- Helper: if ps.length >= 3, bind (expandList (ps.reverse.map f)) (fun as => sepMod2Act as false) = 0
            have hge3_zero : ∀ (L : List (F2Span Unit)), L.length ≥ 3 →
                F2Span.bind (expandList L) (fun as => sepMod2Act as false) = F2Span.zero := by
              intro L hL
              cases L with
              | nil => cases hL
              | cons s1 L1 =>
                cases L1 with
                | nil => cases hL with | step h' => cases h'
                | cons s2 L2 =>
                  cases L2 with
                  | nil => cases hL with | step h' => cases h' with | step h'' => cases h''
                  | cons s3 L3 =>
                    simp only [expandList]
                    rw [bind_assoc]
                    have h1 : ∀ x1, F2Span.bind (F2Span.bind (F2Span.bind s2 (fun x2 =>
                        F2Span.bind (F2Span.bind s3 (fun x3 =>
                          F2Span.bind (expandList L3) (fun xs' => F2Span.single (x3 :: xs'))))
                        (fun xs' => F2Span.single (x2 :: xs'))))
                        (fun xs' => F2Span.single (x1 :: xs'))) (fun as => sepMod2Act as false) = F2Span.zero := by
                      intro x1
                      rw [bind_assoc]; simp only [bind_single]; rw [bind_assoc]
                      have h2 : ∀ x2, F2Span.bind (F2Span.bind (F2Span.bind s3 (fun x3 =>
                          F2Span.bind (expandList L3) (fun xs' => F2Span.single (x3 :: xs'))))
                          (fun xs' => F2Span.single (x2 :: xs'))) (fun ys => sepMod2Act (x1 :: ys) false) = F2Span.zero := by
                        intro x2
                        rw [bind_assoc]; simp only [bind_single]; rw [bind_assoc]
                        have h3 : ∀ x3, F2Span.bind (F2Span.bind (expandList L3) (fun xs' => F2Span.single (x3 :: xs')))
                            (fun ys => sepMod2Act (x1 :: x2 :: ys) false) = F2Span.zero := by
                          intro x3
                          rw [bind_assoc]; simp only [bind_single]
                          have h4 : ∀ xs', sepMod2Act (x1 :: x2 :: x3 :: xs') false = F2Span.zero := fun _ => rfl
                          rw [bind_congr _ h4, bind_zero_fn]
                        rw [bind_congr s3 h3, bind_zero_fn]
                      rw [bind_congr s2 h2, bind_zero_fn]
                    rw [bind_congr s1 h1, bind_zero_fn]
            -- Sum of lengths of blocks in ps equals (() :: () :: a3 :: r3).length >= 3
            have hsum_len : ∀ (l : List Unit) (q : List (List Unit)),
                q ∈ partAll l → q.flatten.length = l.length := by
              intro l
              induction l with
              | nil =>
                intro q hq; simp only [partAll, List.mem_singleton] at hq; subst hq; rfl
              | cons u rest ihl =>
                cases rest with
                | nil =>
                  intro q hq; simp only [partAll, listNonEmptyPartitions, List.mem_singleton] at hq
                  subst hq; rfl
                | cons v ys =>
                  intro q hq
                  rw [partAll_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hq
                  rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
                  · simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
                    rw [ihl p hp]; simp only [List.length_cons]; omega
                  · cases p with
                    | nil => exact absurd rfl (partAll_nonempty_elems v ys [] hp)
                    | cons h t =>
                      simp only [consHead, List.flatten_cons, List.length_append, List.length_cons]
                      have hih := ihl (h :: t) hp
                      simp only [List.flatten_cons, List.length_append, List.length_cons] at hih
                      omega
            match Nat.decLe 3 ps.length with
            | isTrue hlen3 =>
              apply hge3_zero
              simp only [List.length_map, List.length_reverse]
              exact hlen3
            | isFalse hlen3 =>
              -- Since ps.length ≤ 2 and ps.flatten.length ≥ 3, some block b ∈ ps has length ≥ 2
              have hflat := hsum_len (() :: () :: a3 :: r3) ps hps
              simp only [List.length_cons] at hflat
              have hex_blk : ∃ b ∈ ps, b.length ≥ 2 := by
                cases ps with
                | nil => simp only [List.flatten_nil, List.length_nil] at hflat; omega
                | cons b1 ps1 =>
                  cases ps1 with
                  | nil =>
                    refine ⟨b1, List.mem_cons_self .., ?_⟩
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hflat
                    omega
                  | cons b2 ps2 =>
                    cases ps2 with
                    | nil =>
                      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append] at hflat
                      match Nat.decLe 2 b1.length with
                      | isTrue hb1 => exact ⟨b1, List.mem_cons_self .., hb1⟩
                      | isFalse hb1 => exact ⟨b2, List.mem_cons_of_mem b1 (List.mem_cons_self ..), by omega⟩
                    | cons b3 ps3 =>
                      simp only [List.length_cons] at hlen3; omega
              rcases hex_blk with ⟨b, hb_mem, hb_len⟩
              have hfb : dualNumIdOpHom.f b = F2Span.zero := by
                cases b with
                | nil => rfl
                | cons _ br =>
                  cases br with
                  | nil => simp only [List.length_cons, List.length_nil] at hb_len; omega
                  | cons _ _ => rfl
              have hzero_mem : F2Span.zero ∈ ps.reverse.map dualNumIdOpHom.f := by
                rw [List.mem_map]
                exact ⟨b, List.mem_reverse.mpr hb_mem, hfb⟩
              rw [hexp_zero_of_mem _ hzero_mem, bind_zero]
    -- Step 3: Explicit formula for barDiff on C2
    have hdiff2 : ∀ t : BarBasis Unit Bool Unit,
        barDiff dualNumAlg (pullbackRact dualNumIdOpHom sepMod2) dualNumTrivMod.act t =
        match t with
        | (false, () :: () :: rest, ()) => F2Span.single (true, rest, ())
        | _ => F2Span.zero := by
      intro ⟨m, xs, y⟩
      cases y
      simp only [barDiff, dualNumTrivMod, dualNum_barIntDiff_zero, bind_zero,
        sumList_map_zero, span_add_zero]
      cases m with
      | true =>
        exact sumList_map_zero_of _ (fun p _ => by rw [hpb2_true, bind_zero])
      | false =>
        cases xs with
        | nil =>
          simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
            hpb2_false, bind_zero, span_zero_add]
        | cons u1 r1 =>
          cases u1
          cases r1 with
          | nil =>
            simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
              hpb2_false, bind_zero, span_zero_add]
          | cons u2 rest =>
            cases u2
            simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
            have h0 : pullbackRact dualNumIdOpHom sepMod2 false [] = F2Span.zero := hpb2_false []
            have h1 : pullbackRact dualNumIdOpHom sepMod2 false [()] = F2Span.zero := hpb2_false [()]
            rw [h0, h1, bind_zero, bind_zero, span_zero_add, span_zero_add]
            cases rest with
            | nil =>
              simp only [listSplits, List.map_cons, List.map_nil, sumList_cons, sumList_nil,
                hpb2_false, bind_single, span_add_zero]
            | cons u3 rest' =>
              simp only [listSplits, List.map_cons, List.map_map, Function.comp_def, sumList_cons]
              have h2 : pullbackRact dualNumIdOpHom sepMod2 false [(), ()] = F2Span.single true := hpb2_false [(), ()]
              rw [h2, bind_single]
              have htail0 : F2Span.sumList ((listSplits rest').map fun p =>
                  F2Span.bind (pullbackRact dualNumIdOpHom sepMod2 false (() :: () :: u3 :: p.1))
                    (fun m' => F2Span.single (m', p.2, ()))) = F2Span.zero :=
                sumList_map_zero_of _ (fun p _ => by rw [hpb2_false]; rfl)
              rw [htail0, span_add_zero]
    -- Step 4: Every element of Homology C2 is one of 4 canonical classes!
    let canon : Bool → Bool → F2Span (BarBasis Unit Bool Unit) := fun b0 b1 =>
      F2Span.add
        (match b0 with | true => F2Span.single (false, [], ()) | false => F2Span.zero)
        (match b1 with | true => F2Span.single (false, [()], ()) | false => F2Span.zero)
    have hcanon_cyc : ∀ b0 b1 : Bool, C2.d.toFun (canon b0 b1) = F2Span.zero := by
      intro b0 b1
      change F2Span.bind (canon b0 b1) (barDiff dualNumAlg (pullbackRact dualNumIdOpHom sepMod2) dualNumTrivMod.act) = F2Span.zero
      cases b0 <;> cases b1 <;>
        (dsimp only [canon]; rw [bind_add]; simp only [bind_zero, bind_single, hdiff2, span_zero_add])
    let canonCls : Bool → Bool → Homology C2 := fun b0 b1 =>
      homologyClass (C := C2) ⟨canon b0 b1, hcanon_cyc b0 b1⟩
    let liftTrue : F2Span (BarBasis Unit Bool Unit) → F2Span (BarBasis Unit Bool Unit) := fun s =>
      F2Span.bind s (fun t => match t with
        | (true, rest, ()) => F2Span.single (false, () :: () :: rest, ())
        | (false, _, ()) => F2Span.zero)
    let c0Fun : F2Span (BarBasis Unit Bool Unit) → Bool :=
      (coeff ((false, ([] : List Unit), ()) : BarBasis Unit Bool Unit)).toFun
    let c1Fun : F2Span (BarBasis Unit Bool Unit) → Bool :=
      (coeff ((false, [()], ()) : BarBasis Unit Bool Unit)).toFun
    have hdecomp : ∀ s : F2Span (BarBasis Unit Bool Unit),
        F2Span.add s (canon (c0Fun s) (c1Fun s)) =
        F2Span.add (liftTrue (C2.d.toFun s)) (C2.d.toFun (liftTrue s)) := by
      intro s
      refine span_ind (P := fun s =>
          F2Span.add s (canon (c0Fun s) (c1Fun s)) =
          F2Span.add (liftTrue (C2.d.toFun s)) (C2.d.toFun (liftTrue s))) s ?_ ?_ ?_
      · have hc0 : c0Fun F2Span.zero = false := rfl
        have hc1 : c1Fun F2Span.zero = false := rfl
        rw [hc0, hc1]
        change F2Span.add F2Span.zero (F2Span.add F2Span.zero F2Span.zero) =
          F2Span.add F2Span.zero F2Span.zero
        rw [span_zero_add, span_zero_add]
      · intro ⟨m, xs, y⟩
        cases y
        cases m with
        | true =>
          have hc0 : c0Fun (F2Span.single (true, xs, ())) = false := rfl
          have hc1 : c1Fun (F2Span.single (true, xs, ())) = false := rfl
          rw [hc0, hc1]
          change F2Span.add (F2Span.single (true, xs, ())) (F2Span.add F2Span.zero F2Span.zero) =
            F2Span.add (liftTrue (barDiff dualNumAlg (pullbackRact dualNumIdOpHom sepMod2) dualNumTrivMod.act (true, xs, ())))
                       (F2Span.bind (F2Span.single (false, () :: () :: xs, ()))
                         (barDiff dualNumAlg (pullbackRact dualNumIdOpHom sepMod2) dualNumTrivMod.act))
          rw [hdiff2, bind_single, hdiff2, span_zero_add, span_add_zero]
          change F2Span.single (true, xs, ()) = F2Span.add F2Span.zero (F2Span.single (true, xs, ()))
          exact (span_zero_add _).symm
        | false =>
          cases xs with
          | nil =>
            have hc0 : c0Fun (F2Span.single (false, [], ())) = true := rfl
            have hc1 : c1Fun (F2Span.single (false, [], ())) = false := rfl
            rw [hc0, hc1]
            change F2Span.add (F2Span.single (false, [], ())) (F2Span.add (F2Span.single (false, [], ())) F2Span.zero) =
              F2Span.add (liftTrue (barDiff dualNumAlg (pullbackRact dualNumIdOpHom sepMod2) dualNumTrivMod.act (false, [], ())))
                         (C2.d.toFun F2Span.zero)
            rw [hdiff2, span_add_zero, span_add_self]
            exact (span_zero_add F2Span.zero).symm
          | cons u1 r1 =>
            cases u1
            cases r1 with
            | nil =>
              have hc0 : c0Fun (F2Span.single (false, [()], ())) = false := rfl
              have hc1 : c1Fun (F2Span.single (false, [()], ())) = true := rfl
              rw [hc0, hc1]
              change F2Span.add (F2Span.single (false, [()], ())) (F2Span.add F2Span.zero (F2Span.single (false, [()], ()))) =
                F2Span.add (liftTrue (barDiff dualNumAlg (pullbackRact dualNumIdOpHom sepMod2) dualNumTrivMod.act (false, [()], ())))
                           (C2.d.toFun F2Span.zero)
              rw [hdiff2, span_zero_add, span_add_self]
              exact (span_zero_add F2Span.zero).symm
            | cons u2 rest =>
              cases u2
              have hc0 : c0Fun (F2Span.single (false, () :: () :: rest, ())) = false := rfl
              have hc1 : c1Fun (F2Span.single (false, () :: () :: rest, ())) = false := rfl
              rw [hc0, hc1]
              change F2Span.add (F2Span.single (false, () :: () :: rest, ())) (F2Span.add F2Span.zero F2Span.zero) =
                F2Span.add (liftTrue (barDiff dualNumAlg (pullbackRact dualNumIdOpHom sepMod2) dualNumTrivMod.act (false, () :: () :: rest, ())))
                           (C2.d.toFun F2Span.zero)
              rw [hdiff2, span_zero_add, span_add_zero]
              change F2Span.single (false, () :: () :: rest, ()) =
                F2Span.add (F2Span.single (false, () :: () :: rest, ())) F2Span.zero
              exact (span_add_zero _).symm
      · intro u v ihu ihv
        have hcanon_add : ∀ a0 a1 b0 b1 : Bool,
            canon (xor a0 b0) (xor a1 b1) = F2Span.add (canon a0 a1) (canon b0 b1) := by
          have hbit : ∀ (x : F2Span (BarBasis Unit Bool Unit)) (a b : Bool),
              (match xor a b with | true => x | false => F2Span.zero) =
              F2Span.add (match a with | true => x | false => F2Span.zero)
                         (match b with | true => x | false => F2Span.zero) := by
            intro x a b
            cases a <;> cases b <;>
              simp only [Bool.xor_false, Bool.xor_true,
                Bool.not_false, Bool.not_true, span_zero_add, span_add_zero, span_add_self]
          intro a0 a1 b0 b1
          dsimp only [canon]
          rw [span_swap4, hbit _ a0 b0, hbit _ a1 b1]
        have hc0_add : c0Fun (F2Span.add u v) = xor (c0Fun u) (c0Fun v) :=
          (coeff ((false, ([] : List Unit), ()) : BarBasis Unit Bool Unit)).map_add u v
        have hc1_add : c1Fun (F2Span.add u v) = xor (c1Fun u) (c1Fun v) :=
          (coeff ((false, [()], ()) : BarBasis Unit Bool Unit)).map_add u v
        have hlt_add : ∀ x y, liftTrue (F2Span.add x y) = F2Span.add (liftTrue x) (liftTrue y) :=
          fun x y => bind_add x y _
        have hd2_add : ∀ x y, C2.d.toFun (F2Span.add x y) = F2Span.add (C2.d.toFun x) (C2.d.toFun y) :=
          fun x y => bind_add x y _
        rw [hc0_add, hc1_add, hcanon_add, span_swap4, ihu, ihv,
          hd2_add, hlt_add, hlt_add, hd2_add, span_swap4]
    have hC2_4 : ∀ h : Homology C2,
        h = canonCls false false ∨ h = canonCls false true ∨
        h = canonCls true false ∨ h = canonCls true true := by
      intro h
      induction h using Quot.ind with | _ cz =>
      have hcy : C2.d.toFun cz.1 = F2Span.zero := cz.2
      have hdec := hdecomp cz.1
      rw [hcy] at hdec
      have hlt0 : liftTrue F2Span.zero = F2Span.zero := rfl
      rw [hlt0, span_zero_add] at hdec
      have heq : homologyClass (C := C2) cz = canonCls (c0Fun cz.1) (c1Fun cz.1) :=
        Quot.sound ⟨liftTrue cz.1, hdec⟩
      change homologyClass (C := C2) cz = canonCls false false ∨
        homologyClass (C := C2) cz = canonCls false true ∨
        homologyClass (C := C2) cz = canonCls true false ∨
        homologyClass (C := C2) cz = canonCls true true
      rw [heq]
      cases c0Fun cz.1 <;> cases c1Fun cz.1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    -- Step 5: Pigeonhole on 5 distinct elements of Homology C1 mapped into 4 elements of Homology C2!
    have hinj : ∀ i j : Nat, iso.toLin.toFun (cls1 i) = iso.toLin.toFun (cls1 j) → i = j := by
      intro i j hij
      have hcl : cls1 i = cls1 j := by
        have h1 := congrArg iso.invLin.toFun hij
        rw [iso.left_inv, iso.left_inv] at h1
        exact h1
      match Nat.decEq i j with
      | isTrue h => exact h
      | isFalse h => exact absurd hcl (hcls1_ne i j h)
    have hpig2 : ∀ (y0 y1 y2 c d : Homology C2),
        (y0 = c ∨ y0 = d) → (y1 = c ∨ y1 = d) → (y2 = c ∨ y2 = d) →
        y0 = y1 ∨ y0 = y2 ∨ y1 = y2 := by
      intro y0 y1 y2 c d h0 h1 h2
      rcases h0 with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inl h1.symm
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl h2.symm)
      · exact Or.inr (Or.inr (h1.trans h2.symm))
      · exact Or.inr (Or.inr (h1.trans h2.symm))
      · exact Or.inr (Or.inl h2.symm)
      · exact Or.inl h1.symm
      · exact Or.inl h1.symm
    have hpig3 : ∀ (y0 y1 y2 y3 b c d : Homology C2),
        (y0 = b ∨ y0 = c ∨ y0 = d) → (y1 = b ∨ y1 = c ∨ y1 = d) →
        (y2 = b ∨ y2 = c ∨ y2 = d) → (y3 = b ∨ y3 = c ∨ y3 = d) →
        y0 = y1 ∨ y0 = y2 ∨ y0 = y3 ∨ y1 = y2 ∨ y1 = y3 ∨ y2 = y3 := by
      intro y0 y1 y2 y3 b c d h0 h1 h2 h3
      rcases h0 with rfl | h0'
      · rcases h1 with h1 | h1'
        · exact Or.inl h1.symm
        · rcases h2 with h2 | h2'
          · exact Or.inr (Or.inl h2.symm)
          · rcases h3 with h3 | h3'
            · exact Or.inr (Or.inr (Or.inl h3.symm))
            · rcases hpig2 y1 y2 y3 c d h1' h2' h3' with h | h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · rcases h1 with rfl | h1'
        · rcases h2 with h2 | h2'
          · exact Or.inr (Or.inr (Or.inr (Or.inl h2.symm)))
          · rcases h3 with h3 | h3'
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3.symm))))
            · rcases hpig2 y0 y2 y3 c d h0' h2' h3' with h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · rcases h2 with rfl | h2'
          · rcases h3 with h3 | h3'
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3.symm))))
            · rcases hpig2 y0 y1 y3 c d h0' h1' h3' with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rcases hpig2 y0 y1 y2 c d h0' h1' h2' with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    have h4 : ∀ (x0 x1 x2 x3 x4 : Homology C2)
        (a b c d : Homology C2),
        (x0 = a ∨ x0 = b ∨ x0 = c ∨ x0 = d) →
        (x1 = a ∨ x1 = b ∨ x1 = c ∨ x1 = d) →
        (x2 = a ∨ x2 = b ∨ x2 = c ∨ x2 = d) →
        (x3 = a ∨ x3 = b ∨ x3 = c ∨ x3 = d) →
        (x4 = a ∨ x4 = b ∨ x4 = c ∨ x4 = d) →
        x0 = x1 ∨ x0 = x2 ∨ x0 = x3 ∨ x0 = x4 ∨
        x1 = x2 ∨ x1 = x3 ∨ x1 = x4 ∨
        x2 = x3 ∨ x2 = x4 ∨ x3 = x4 := by
      intro x0 x1 x2 x3 x4 a b c d h0 h1 h2 h3 h4'
      rcases h0 with rfl | h0'
      · rcases h1 with h1 | h1'
        · exact Or.inl h1.symm
        · rcases h2 with h2 | h2'
          · exact Or.inr (Or.inl h2.symm)
          · rcases h3 with h3 | h3'
            · exact Or.inr (Or.inr (Or.inl h3.symm))
            · rcases h4' with h4' | h4''
              · exact Or.inr (Or.inr (Or.inr (Or.inl h4'.symm)))
              · rcases hpig3 x1 x2 x3 x4 b c d h1' h2' h3' h4'' with h | h | h | h | h | h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
      · rcases h1 with rfl | h1'
        · rcases h2 with h2 | h2'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2.symm))))
          · rcases h3 with h3 | h3'
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3.symm)))))
            · rcases h4' with h4' | h4''
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4'.symm))))))
              · rcases hpig3 x0 x2 x3 x4 b c d h0' h2' h3' h4'' with h | h | h | h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
        · rcases h2 with rfl | h2'
          · rcases h3 with h3 | h3'
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3.symm)))))))
            · rcases h4' with h4' | h4''
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4'.symm))))))))
              · rcases hpig3 x0 x1 x3 x4 b c d h0' h1' h3' h4'' with h | h | h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
          · rcases h3 with rfl | h3'
            · rcases h4' with h4' | h4''
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4'.symm))))))))
              · rcases hpig3 x0 x1 x2 x4 b c d h0' h1' h2' h4'' with h | h | h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
            · rcases hpig3 x0 x1 x2 x3 b c d h0' h1' h2' h3' with h | h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have hpig := h4
      (iso.toLin.toFun (cls1 0)) (iso.toLin.toFun (cls1 1))
      (iso.toLin.toFun (cls1 2)) (iso.toLin.toFun (cls1 3)) (iso.toLin.toFun (cls1 4))
      (canonCls false false) (canonCls false true) (canonCls true false) (canonCls true true)
      (hC2_4 _) (hC2_4 _) (hC2_4 _) (hC2_4 _) (hC2_4 _)
    rcases hpig with h | h | h | h | h | h | h | h | h | h
    · exact absurd (hinj 0 1 h) (by decide)
    · exact absurd (hinj 0 2 h) (by decide)
    · exact absurd (hinj 0 3 h) (by decide)
    · exact absurd (hinj 0 4 h) (by decide)
    · exact absurd (hinj 1 2 h) (by decide)
    · exact absurd (hinj 1 3 h) (by decide)
    · exact absurd (hinj 1 4 h) (by decide)
    · exact absurd (hinj 2 3 h) (by decide)
    · exact absurd (hinj 2 4 h) (by decide)
    · exact absurd (hinj 3 4 h) (by decide)

end OMA.P_mo_315525

/-! ## Section 10: Final Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_315525.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α μ A f M
    exact ⟨OMA.P_mo_315525.pullback_isRightAInfMod f M,
      OMA.P_mo_315525.pullback_strict_dg f M⟩
  · intro α μ ν A R N t
    exact OMA.P_mo_315525.barDiff_sq A R N t
  · exact OMA.P_mo_315525.part2_delta1
  · intro α μ ν A B N
    exact ⟨OMA.P_mo_315525.bimodBarLeftMod B N, rfl⟩
  · intro α μ ν A hcomm M hstrict N
    exact OMA.P_mo_315525.part3_comm A hcomm M hstrict N
  · intro α A f hf1 x y
    exact OMA.P_mo_315525.homMul_comm_of_opHom A f hf1 x y
  · intro α ν A L
    exact OMA.P_mo_315525.exists_inducedHomologyLeftMod A L
  · intro hd2
    exact OMA.P_mo_315525.part4_dualNum_tor hd2
  · exact OMA.P_mo_315525.part5_separation

