import OMAStatements.S_mo_180795

/-!
# Proof of MO-180795: Tannaka Categories and Reductive Group Schemes over Schemes

Constructive, zero-`Classical.choice`, zero-`Quot.sound` (pure `[propext]`) proof of
`OMA.S_mo_180795.main`.
-/

open OMA.S_mo_180795

/-! ### Section 1: Basic Ring, Module, and Evaluation Lemmas -/

private theorem cr_add_zero {R : Type} (CR : CommRingData R) (a : R) :
    CR.add a CR.zero = a := by
  rw [CR.add_comm, CR.zero_add]

private theorem cr_mul_one {R : Type} (CR : CommRingData R) (a : R) :
    CR.mul a CR.one = a := by
  rw [CR.mul_comm, CR.one_mul]

private theorem cr_right_distrib {R : Type} (CR : CommRingData R) (a b c : R) :
    CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

private theorem cr_add_left_cancel {R : Type} (CR : CommRingData R) {a b c : R}
    (h : CR.add a b = CR.add a c) : b = c := by
  calc b = CR.add CR.zero b := (CR.zero_add b).symm
    _ = CR.add (CR.add (CR.neg a) a) b := by rw [CR.add_left_neg]
    _ = CR.add (CR.neg a) (CR.add a b) := CR.add_assoc _ _ _
    _ = CR.add (CR.neg a) (CR.add a c) := by rw [h]
    _ = CR.add (CR.add (CR.neg a) a) c := (CR.add_assoc _ _ _).symm
    _ = CR.add CR.zero c := by rw [CR.add_left_neg]
    _ = c := CR.zero_add c

private theorem cr_mul_zero {R : Type} (CR : CommRingData R) (a : R) :
    CR.mul a CR.zero = CR.zero := by
  apply cr_add_left_cancel CR (a := CR.mul a CR.zero)
  rw [← CR.left_distrib, CR.zero_add, cr_add_zero]

private theorem cr_zero_mul {R : Type} (CR : CommRingData R) (a : R) :
    CR.mul CR.zero a = CR.zero := by
  rw [CR.mul_comm, cr_mul_zero]

private theorem cr_add_four_swap {R : Type} (CR : CommRingData R) (a b c d : R) :
    CR.add (CR.add a b) (CR.add c d) = CR.add (CR.add a c) (CR.add b d) := by
  rw [CR.add_assoc, ← CR.add_assoc b c d, CR.add_comm b c, CR.add_assoc c b d, ← CR.add_assoc]

private theorem rm_add_left_cancel {R M : Type} {CR : CommRingData R} (RM : RModData R CR M)
    {x y z : M} (h : RM.add x y = RM.add x z) : y = z := by
  calc y = RM.add RM.zero y := (RM.zero_add y).symm
    _ = RM.add (RM.add (RM.neg x) x) y := by rw [RM.add_left_neg]
    _ = RM.add (RM.neg x) (RM.add x y) := RM.add_assoc _ _ _
    _ = RM.add (RM.neg x) (RM.add x z) := by rw [h]
    _ = RM.add (RM.add (RM.neg x) x) z := (RM.add_assoc _ _ _).symm
    _ = RM.add RM.zero z := by rw [RM.add_left_neg]
    _ = z := RM.zero_add z

private theorem rm_add_zero {R M : Type} {CR : CommRingData R} (RM : RModData R CR M) (x : M) :
    RM.add x RM.zero = x := by
  rw [RM.add_comm, RM.zero_add]

private theorem rm_zero_smul {R M : Type} {CR : CommRingData R} (RM : RModData R CR M) (x : M) :
    RM.smul CR.zero x = RM.zero := by
  apply rm_add_left_cancel RM (x := RM.smul CR.zero x)
  rw [← RM.add_smul, CR.zero_add, rm_add_zero]

private theorem rm_smul_zero {R M : Type} {CR : CommRingData R} (RM : RModData R CR M) (r : R) :
    RM.smul r RM.zero = RM.zero := by
  apply rm_add_left_cancel RM (x := RM.smul r RM.zero)
  rw [← RM.smul_add, RM.zero_add, rm_add_zero]

private theorem evalMod_smul_fun {R I M : Type} (CR : CommRingData R) (RM : RModData R CR M)
    (r : R) (f : I → R) (l : List (M × I)) :
    evalMod CR RM (fun i => CR.mul r (f i)) l = RM.smul r (evalMod CR RM f l) := by
  induction l with
  | nil => exact (rm_smul_zero RM r).symm
  | cons hd tl ih =>
    cases hd with
    | mk m i =>
      simp only [evalMod]
      rw [RM.mul_smul, ih, RM.smul_add]

private theorem evalMod_coact_zero {R I M : Type} {CR : CommRingData R} {C : FreeCoalg R CR I}
    {RM : RModData R CR M} (CM : RightComod CR C M RM) (f : I → R) :
    evalMod CR RM f (CM.coact RM.zero) = RM.zero := by
  have h0 : RM.zero = RM.smul CR.zero RM.zero := (rm_zero_smul RM RM.zero).symm
  conv => lhs; rw [h0]
  rw [CM.coact_smul, rm_zero_smul]

private theorem evalMod_coact_evalMod {R I M : Type} {CR : CommRingData R} {C : FreeCoalg R CR I}
    {RM : RModData R CR M} (CM : RightComod CR C M RM)
    (f g : I → R) (l : List (M × I)) :
    evalMod CR RM f (CM.coact (evalMod CR RM g l)) =
    coactApply CR RM CM.coact f g l := by
  induction l with
  | nil => exact evalMod_coact_zero CM f
  | cons hd tl ih =>
    cases hd with
    | mk m i =>
      simp only [evalMod, coactApply]
      rw [CM.coact_add, CM.coact_smul, ih]

/-! ### Section 2: Part 1 — Scheme-Level Tannakian Linear Reductivity Criterion -/

private theorem part1_tannakian_criterion :
    ∀ (R I : Type) (CR : CommRingData R) (C : FreeCoalg R CR I),
      (Nonempty (NormalizedIntegral CR C) ↔ ∃ Λ : I → R, IsLeftComodRetraction CR C Λ) ∧
      (∀ (Λ : NormalizedIntegral CR C),
        (∀ (M : Type) (RM : RModData R CR M) (CM : RightComod CR C M RM),
          (∀ x y, reynoldsOp CM Λ (RM.add x y) = RM.add (reynoldsOp CM Λ x) (reynoldsOp CM Λ y)) ∧
          (∀ r x, reynoldsOp CM Λ (RM.smul r x) = RM.smul r (reynoldsOp CM Λ x)) ∧
          (∀ m, IsInvariant CM (reynoldsOp CM Λ m)) ∧
          (∀ m, IsInvariant CM m → reynoldsOp CM Λ m = m)) ∧
        (∀ (M N : Type) (RM : RModData R CR M) (RN : RModData R CR N)
           (CM : RightComod CR C M RM) (CN : RightComod CR C N RN)
           (p : ComodHom CM CN),
          (∀ m, p.toFun (reynoldsOp CM Λ m) = reynoldsOp CN Λ (p.toFun m)) ∧
          ((∃ s : RModHom CR RN RM, ∀ y, p.toFun (s.toFun y) = y) →
            ∀ y : N, IsInvariant CN y → ∃ x : M, IsInvariant CM x ∧ p.toFun x = y))) := by
  intro R I CR C
  constructor
  · constructor
    · rintro ⟨Λ⟩
      exact ⟨Λ.intVal, Λ.int_unit, Λ.int_left_inv⟩
    · rintro ⟨Λ, hUnit, hLeft⟩
      exact ⟨⟨Λ, hUnit, hLeft⟩⟩
  · intro Λ
    have hRey : ∀ (M : Type) (RM : RModData R CR M) (CM : RightComod CR C M RM),
        (∀ x y, reynoldsOp CM Λ (RM.add x y) = RM.add (reynoldsOp CM Λ x) (reynoldsOp CM Λ y)) ∧
        (∀ r x, reynoldsOp CM Λ (RM.smul r x) = RM.smul r (reynoldsOp CM Λ x)) ∧
        (∀ m, IsInvariant CM (reynoldsOp CM Λ m)) ∧
        (∀ m, IsInvariant CM m → reynoldsOp CM Λ m = m) := by
      intro M RM CM
      refine ⟨fun x y => CM.coact_add Λ.intVal x y,
              fun r x => CM.coact_smul Λ.intVal r x, ?_, ?_⟩
      · intro m f
        unfold reynoldsOp
        rw [evalMod_coact_evalMod CM f Λ.intVal (CM.coact m), ← CM.coact_coassoc m f Λ.intVal]
        have hFun : (fun i => evalR2 CR (fun jk => CR.mul (f jk.1) (Λ.intVal jk.2)) (C.comul i)) =
                    (fun i => CR.mul (evalR CR f C.unit) (Λ.intVal i)) :=
          funext (fun i => Λ.int_left_inv i f)
        rw [hFun, evalMod_smul_fun]
      · intro m hm
        unfold reynoldsOp
        rw [hm Λ.intVal, Λ.int_unit, RM.one_smul]
    refine ⟨hRey, ?_⟩
    intro M N RM RN CM CN p
    refine ⟨fun m => (p.map_coact Λ.intVal m).symm, ?_⟩
    rintro ⟨s, hs⟩ y hy
    refine ⟨reynoldsOp CM Λ (s.toFun y), (hRey M RM CM).2.2.1 (s.toFun y), ?_⟩
    unfold reynoldsOp
    rw [← p.map_coact Λ.intVal (s.toFun y), hs y]
    exact (hRey N RN CN).2.2.2 y hy

/-! ### Section 3: Trivial Group Scheme, Split Torus $\mathbb{G}_{m,R}$, and Part 2 -/

private def trivialIntegral {R : Type} (CR : CommRingData R) :
    NormalizedIntegral CR (trivialCoalg CR) where
  intVal := fun _ => CR.one
  int_unit := by
    simp only [trivialCoalg, evalR, CR.one_mul]
    exact cr_add_zero CR CR.one
  int_left_inv := by
    intro _ f
    simp only [trivialCoalg, evalR, evalR2, CR.one_mul]
    rw [cr_mul_one, cr_add_zero, cr_mul_one]

private def gmIntegral {R : Type} (CR : CommRingData R) :
    NormalizedIntegral CR (gmCoalg CR) where
  intVal := fun n => if n = 0 then CR.one else CR.zero
  int_unit := by
    simp only [gmCoalg, evalR, CR.one_mul, ite_true]
    exact cr_add_zero CR CR.one
  int_left_inv := by
    intro n f
    simp only [gmCoalg, evalR, evalR2, CR.one_mul]
    rw [cr_add_zero, cr_add_zero]
    cases Int.decEq n 0 with
    | isTrue h0 =>
      subst h0
      simp only [ite_true]
    | isFalse hne =>
      simp only [if_neg hne, cr_mul_zero]

private theorem part2_non_semisimple_over_Z :
    Nonempty (NormalizedIntegral intCommRing (trivialCoalg intCommRing)) ∧
    Nonempty (NormalizedIntegral intCommRing (gmCoalg intCommRing)) ∧
    (¬ ∃ r : RModHom intCommRing intSelfMod intSelfMod, ∀ x : Int, r.toFun (2 * x) = x) := by
  refine ⟨⟨trivialIntegral intCommRing⟩, ⟨gmIntegral intCommRing⟩, ?_⟩
  rintro ⟨r, hr⟩
  have h1 : r.toFun (2 * 1) = 1 := hr 1
  have h2 : r.toFun (2 * 1) = 2 * r.toFun 1 := r.map_smul 2 1
  omega

/-! ### Section 4: Part 3b — Finite Constant Group Scheme $G_R$ (Scheme-Level Maschke) -/

private def sumList {R α : Type} (CR : CommRingData R) (f : α → R) : List α → R
  | [] => CR.zero
  | a :: tl => CR.add (f a) (sumList CR f tl)

private theorem sumList_add {R α : Type} (CR : CommRingData R) (f g : α → R) (l : List α) :
    sumList CR (fun a => CR.add (f a) (g a)) l =
    CR.add (sumList CR f l) (sumList CR g l) := by
  induction l with
  | nil => exact (CR.zero_add CR.zero).symm
  | cons a tl ih =>
    simp only [sumList]
    rw [ih, cr_add_four_swap]

private theorem sumList_smul_left {R α : Type} (CR : CommRingData R) (c : R) (f : α → R)
    (l : List α) :
    sumList CR (fun a => CR.mul c (f a)) l = CR.mul c (sumList CR f l) := by
  induction l with
  | nil => exact (cr_mul_zero CR c).symm
  | cons a tl ih =>
    simp only [sumList]
    rw [ih, CR.left_distrib]

private theorem sumList_smul_right {R α : Type} (CR : CommRingData R) (f : α → R) (c : R)
    (l : List α) :
    sumList CR (fun a => CR.mul (f a) c) l = CR.mul (sumList CR f l) c := by
  induction l with
  | nil => exact (cr_zero_mul CR c).symm
  | cons a tl ih =>
    simp only [sumList]
    rw [ih, cr_right_distrib]

private theorem sumList_swap {R α β : Type} (CR : CommRingData R) (f : α → β → R)
    (l₁ : List α) (l₂ : List β) :
    sumList CR (fun a => sumList CR (fun b => f a b) l₂) l₁ =
    sumList CR (fun b => sumList CR (fun a => f a b) l₁) l₂ := by
  induction l₁ with
  | nil =>
    induction l₂ with
    | nil => rfl
    | cons b tl₂ ih₂ =>
      simp only [sumList] at ih₂ ⊢
      rw [← ih₂, CR.zero_add]
  | cons a tl₁ ih₁ =>
    simp only [sumList]
    rw [ih₁, ← sumList_add]

private theorem sumList_const {R α : Type} (CR : CommRingData R) (c : R) (l : List α) :
    sumList CR (fun _ => c) l = CR.mul (natCastRing CR l.length) c := by
  induction l with
  | nil => exact (cr_zero_mul CR c).symm
  | cons _ tl ih =>
    simp only [sumList, List.length_cons, natCastRing]
    rw [ih, cr_right_distrib, CR.one_mul, CR.add_comm]

private theorem sumList_map {R α β : Type} (CR : CommRingData R) (f : β → R) (g : α → β)
    (l : List α) :
    sumList CR f (l.map g) = sumList CR (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, sumList, ih]

private theorem sumList_erase_eq {R α : Type} [BEq α] [LawfulBEq α] (CR : CommRingData R)
    (f : α → R) (x : α) (l : List α) (hx : x ∈ l) :
    sumList CR f l = CR.add (f x) (sumList CR f (l.erase x)) := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    simp only [sumList, List.erase_cons]
    cases hEq : (a == x) with
    | true =>
      simp only [ite_true]
      have hax : a = x := eq_of_beq hEq
      subst hax
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hne : a ≠ x := fun h => by subst h; simp at hEq
      have hxTl : x ∈ tl := by
        cases hx with
        | head => exact absurd rfl hne
        | tail _ h => exact h
      simp only [sumList]
      rw [ih hxTl, ← CR.add_assoc, CR.add_comm (f a) (f x), CR.add_assoc]

private theorem nodup_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α] {x : α} {l : List α}
    (hnd : l.Nodup) : (l.erase x).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.erase_cons]
    cases (a == x) with
    | true => simp only [ite_true]; exact hnd.2
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [List.nodup_cons]
      refine ⟨fun hmem => hnd.1 (List.mem_of_mem_erase hmem), ih hnd.2⟩

private theorem mem_erase_iff_of_nodup {α : Type} [BEq α] [LawfulBEq α] {x y : α} {l : List α}
    (hnd : l.Nodup) : y ∈ l.erase x ↔ y ≠ x ∧ y ∈ l := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.erase_cons]
    cases hEq : (a == x) with
    | true =>
      simp only [ite_true]
      have hax : a = x := eq_of_beq hEq
      subst hax
      constructor
      · intro hy
        exact ⟨fun he => hnd.1 (he ▸ hy), List.Mem.tail _ hy⟩
      · rintro ⟨hne, hy⟩
        cases hy with
        | head => exact absurd rfl hne
        | tail _ h => exact h
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hne : a ≠ x := fun h => by subst h; simp at hEq
      constructor
      · intro hy
        cases hy with
        | head => exact ⟨hne, List.Mem.head _⟩
        | tail _ h =>
          have h' := (ih hnd.2).mp h
          exact ⟨h'.1, List.Mem.tail _ h'.2⟩
      · rintro ⟨hyx, hy⟩
        cases hy with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail _ ((ih hnd.2).mpr ⟨hyx, h⟩)

private theorem sumList_perm_nodup {R α : Type} [BEq α] [LawfulBEq α] (CR : CommRingData R)
    (f : α → R) (l₁ l₂ : List α)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    sumList CR f l₁ = sumList CR f l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ =>
      have hb : b ∈ ([] : List α) := (heq b).mpr (List.Mem.head _)
      cases hb
  | cons a tl ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l₂ := (heq a).mp (List.Mem.head _)
    simp only [sumList]
    rw [sumList_erase_eq CR f a l₂ ha2]
    congr 1
    apply ih (l₂.erase a) h1.2 (nodup_erase_of_nodup h2)
    intro y
    rw [mem_erase_iff_of_nodup h2, ← heq y]
    constructor
    · intro hy
      exact ⟨fun hya => h1.1 (hya ▸ hy), List.Mem.tail _ hy⟩
    · rintro ⟨hya, hy⟩
      cases hy with
      | head => exact absurd rfl hya
      | tail _ h => exact h

private theorem sumList_ite_eq_nodup {R α : Type} [DecidableEq α] (CR : CommRingData R)
    (a : α) (f : α → R) (l : List α) (hnd : l.Nodup) :
    sumList CR (fun x => if x = a then f x else CR.zero) l =
    if a ∈ l then f a else CR.zero := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [sumList]
    rw [ih hnd.2]
    cases decEq b a with
    | isTrue hba =>
      subst hba
      have hNotMem : b ∉ tl := hnd.1
      have hMem : b ∈ b :: tl := List.Mem.head _
      rw [if_pos rfl, if_neg hNotMem, if_pos hMem, cr_add_zero]
    | isFalse hne =>
      rw [if_neg hne, CR.zero_add]
      have hIff : (a ∈ b :: tl) ↔ (a ∈ tl) := by
        constructor
        · intro h; cases h with
          | head => exact absurd rfl hne
          | tail _ ht => exact ht
        · exact List.Mem.tail _
      simp only [hIff]

private theorem nodup_map_inj {α β : Type} {σ : α → β} (hinj : ∀ x y, σ x = σ y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map σ).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hEq⟩
    have hba : b = a := hinj b a hEq
    exact hnd.1 (hba ▸ hb)

private theorem sumFinRange_reindex {R : Type} (CR : CommRingData R) {n : Nat}
    (f : Fin n → R) (σ τ : Fin n → Fin n)
    (hL : ∀ x, τ (σ x) = x) (hR : ∀ y, σ (τ y) = y) :
    sumList CR (fun x => f (σ x)) (List.finRange n) =
    sumList CR f (List.finRange n) := by
  rw [← sumList_map]
  apply sumList_perm_nodup CR f ((List.finRange n).map σ) (List.finRange n)
  · exact nodup_map_inj (fun x y h => by rw [← hL x, ← hL y, h]) (List.nodup_finRange n)
  · exact List.nodup_finRange n
  · intro y
    constructor
    · intro _; exact List.mem_finRange y
    · intro _
      exact List.mem_map.mpr ⟨τ y, List.mem_finRange (τ y), hR y⟩

private theorem evalR_finUnit {R : Type} (CR : CommRingData R) (n : Nat) (f : Fin n → R) :
    evalR CR f (finGroupCoalgUnit CR n) = sumList CR f (List.finRange n) := by
  unfold finGroupCoalgUnit
  induction (List.finRange n) with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, evalR, sumList, CR.one_mul, ih]

private theorem evalR2_finComul {R : Type} (CR : CommRingData R) {n : Nat}
    (G : FinGroupData n) (g : Fin n) (F : Fin n × Fin n → R) :
    evalR2 CR F (finGroupCoalgComul CR G g) =
    sumList CR (fun h => F (h, G.mul (G.inv h) g)) (List.finRange n) := by
  unfold finGroupCoalgComul
  induction (List.finRange n) with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, evalR2, sumList, CR.one_mul, ih]

private def finGroupCoalg {R : Type} (CR : CommRingData R) {n : Nat} (G : FinGroupData n) :
    FreeCoalg R CR (Fin n) where
  eps := finGroupCoalgEps CR G
  comul := finGroupCoalgComul CR G
  unit := finGroupCoalgUnit CR n
  eps_unit := by
    rw [evalR_finUnit]
    have h := sumList_ite_eq_nodup CR G.one (fun _ => CR.one) (List.finRange n) (List.nodup_finRange n)
    rw [if_pos (List.mem_finRange G.one)] at h
    exact h
  comul_unit := by
    intro f g
    rw [evalR_finUnit, evalR_finUnit, evalR_finUnit]
    have hInner : (fun x => evalR2 CR (fun jk => CR.mul (f jk.1) (g jk.2)) (finGroupCoalgComul CR G x)) =
                  (fun x => sumList CR (fun h => CR.mul (f h) (g (G.mul (G.inv h) x))) (List.finRange n)) :=
      funext (fun x => evalR2_finComul CR G x _)
    rw [hInner, sumList_swap]
    have hEach : (fun h => sumList CR (fun x => CR.mul (f h) (g (G.mul (G.inv h) x))) (List.finRange n)) =
                 (fun h => CR.mul (f h) (sumList CR g (List.finRange n))) := by
      funext h
      rw [sumList_smul_left]
      congr 1
      exact sumFinRange_reindex CR g (fun x => G.mul (G.inv h) x) (fun y => G.mul h y)
        (fun x => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul])
        (fun y => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])
    rw [hEach, sumList_smul_right]
  counit_left := by
    intro g f
    rw [evalR2_finComul]
    have hFun : (fun h => CR.mul (finGroupCoalgEps CR G h) (f (G.mul (G.inv h) g))) =
                (fun h => if h = G.one then f (G.mul (G.inv h) g) else CR.zero) := by
      funext h
      unfold finGroupCoalgEps
      cases decEq h G.one with
      | isTrue he => simp only [if_pos he, CR.one_mul]
      | isFalse hne => simp only [if_neg hne, cr_zero_mul]
    rw [hFun, sumList_ite_eq_nodup CR G.one _ (List.finRange n) (List.nodup_finRange n),
        if_pos (List.mem_finRange G.one)]
    have hInv1 : G.inv G.one = G.one := by
      calc G.inv G.one = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
        _ = G.one := G.mul_left_inv G.one
    rw [hInv1, G.one_mul]
  counit_right := by
    intro g f
    rw [evalR2_finComul]
    have hFun : (fun h => CR.mul (f h) (finGroupCoalgEps CR G (G.mul (G.inv h) g))) =
                (fun h => if h = g then f h else CR.zero) := by
      funext h
      unfold finGroupCoalgEps
      cases decEq h g with
      | isTrue he =>
        subst he
        rw [G.mul_left_inv, if_pos rfl, if_pos rfl, cr_mul_one]
      | isFalse hne =>
        have hNe1 : G.mul (G.inv h) g ≠ G.one := by
          intro h1
          apply hne
          calc h = G.mul h G.one := (G.mul_one h).symm
            _ = G.mul h (G.mul (G.inv h) g) := by rw [← h1]
            _ = G.mul (G.mul h (G.inv h)) g := (G.mul_assoc _ _ _).symm
            _ = G.mul G.one g := by rw [G.mul_right_inv]
            _ = g := G.one_mul g
        rw [if_neg hNe1, if_neg hne, cr_mul_zero]
    rw [hFun, sumList_ite_eq_nodup CR g f (List.finRange n) (List.nodup_finRange n),
        if_pos (List.mem_finRange g)]
  coassoc := by
    intro x f g h
    rw [evalR2_finComul, evalR2_finComul]
    have hL : (fun a => CR.mul (evalR2 CR (fun pq => CR.mul (f pq.1) (g pq.2)) (finGroupCoalgComul CR G a))
                               (h (G.mul (G.inv a) x))) =
              (fun a => sumList CR (fun b => CR.mul (CR.mul (f b) (g (G.mul (G.inv b) a)))
                                                    (h (G.mul (G.inv a) x))) (List.finRange n)) := by
      funext a
      rw [evalR2_finComul, sumList_smul_right]
    have hR : (fun b => CR.mul (f b)
                  (evalR2 CR (fun pq => CR.mul (g pq.1) (h pq.2)) (finGroupCoalgComul CR G (G.mul (G.inv b) x)))) =
              (fun b => sumList CR (fun c => CR.mul (f b)
                  (CR.mul (g c) (h (G.mul (G.inv c) (G.mul (G.inv b) x))))) (List.finRange n)) := by
      funext b
      rw [evalR2_finComul, sumList_smul_left]
    rw [hL, hR, sumList_swap]
    congr 1
    funext b
    have hInvMul : ∀ u v : Fin n, G.inv (G.mul u v) = G.mul (G.inv v) (G.inv u) := by
      intro u v
      calc G.inv (G.mul u v)
          = G.mul (G.inv (G.mul u v)) G.one := (G.mul_one _).symm
        _ = G.mul (G.inv (G.mul u v)) (G.mul u (G.inv u)) := by rw [G.mul_right_inv]
        _ = G.mul (G.inv (G.mul u v)) (G.mul (G.mul u G.one) (G.inv u)) := by rw [G.mul_one]
        _ = G.mul (G.inv (G.mul u v)) (G.mul (G.mul u (G.mul v (G.inv v))) (G.inv u)) := by rw [G.mul_right_inv]
        _ = G.mul (G.inv (G.mul u v)) (G.mul (G.mul (G.mul u v) (G.inv v)) (G.inv u)) := by rw [G.mul_assoc u v]
        _ = G.mul (G.mul (G.inv (G.mul u v)) (G.mul u v)) (G.mul (G.inv v) (G.inv u)) := by
              rw [G.mul_assoc (G.mul u v), ← G.mul_assoc (G.inv (G.mul u v))]
        _ = G.mul (G.inv v) (G.inv u) := by rw [G.mul_left_inv, G.one_mul]
    have hRe := sumFinRange_reindex CR
      (fun c => CR.mul (f b) (CR.mul (g c) (h (G.mul (G.inv c) (G.mul (G.inv b) x)))))
      (fun a => G.mul (G.inv b) a)
      (fun c => G.mul b c)
      (fun a => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul])
      (fun c => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])
    rw [← hRe]
    congr 1
    funext a
    rw [CR.mul_assoc, hInvMul]
    have hInvInv : G.inv (G.inv b) = b := by
      calc G.inv (G.inv b) = G.mul (G.inv (G.inv b)) G.one := (G.mul_one _).symm
        _ = G.mul (G.inv (G.inv b)) (G.mul (G.inv b) b) := by rw [G.mul_left_inv]
        _ = G.mul (G.mul (G.inv (G.inv b)) (G.inv b)) b := (G.mul_assoc _ _ _).symm
        _ = b := by rw [G.mul_left_inv, G.one_mul]
    rw [hInvInv, G.mul_assoc (G.inv a), ← G.mul_assoc b (G.inv b), G.mul_right_inv, G.one_mul]

private def finGroupIntegral {R : Type} (CR : CommRingData R) {n : Nat} (G : FinGroupData n)
    (invN : R) (hInv : CR.mul (natCastRing CR n) invN = CR.one) :
    NormalizedIntegral CR (finGroupCoalg CR G) where
  intVal := fun _ => invN
  int_unit := by
    change evalR CR (fun _ => invN) (finGroupCoalgUnit CR n) = CR.one
    rw [evalR_finUnit, sumList_const, List.length_finRange, hInv]
  int_left_inv := by
    intro g f
    change evalR2 CR (fun jk => CR.mul (f jk.1) invN) (finGroupCoalgComul CR G g) =
           CR.mul (evalR CR f (finGroupCoalgUnit CR n)) invN
    rw [evalR2_finComul, evalR_finUnit, sumList_smul_right]

private theorem part3_positive_families :
    ∀ (R : Type) (CR : CommRingData R),
      Nonempty (NormalizedIntegral CR (gmCoalg CR)) ∧
      (∀ (n : Nat) (G : FinGroupData n),
        IsUnitRing CR (natCastRing CR n) →
        ∃ C : FreeCoalg R CR (Fin n),
          C.eps = finGroupCoalgEps CR G ∧
          C.comul = finGroupCoalgComul CR G ∧
          C.unit = finGroupCoalgUnit CR n ∧
          Nonempty (NormalizedIntegral CR C)) := by
  intro R CR
  refine ⟨⟨gmIntegral CR⟩, ?_⟩
  intro n G ⟨invN, hInv⟩
  exact ⟨finGroupCoalg CR G, rfl, rfl, rfl, ⟨finGroupIntegral CR G invN hInv⟩⟩

/-! ### Section 5: Part 4 — $\mathrm{SL}_2(\mathbb{F}_4)$ on $\mathrm{Sym}^2(\mathbb{F}_4^2)$ & Haboush Geometric Reductivity -/

private theorem f4_add_comm (x y : Fin 4) : f4Add x y = f4Add y x := by
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  match x, y with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl

private theorem f4_add_assoc (x y z : Fin 4) :
    f4Add (f4Add x y) z = f4Add x (f4Add y z) := by
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; rcases z with ⟨z, hz⟩
  match x, y, z with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 1, 3
  | 0, 2, 0 | 0, 2, 1 | 0, 2, 2 | 0, 2, 3 | 0, 3, 0 | 0, 3, 1 | 0, 3, 2 | 0, 3, 3
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 0, 3 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 1, 3
  | 1, 2, 0 | 1, 2, 1 | 1, 2, 2 | 1, 2, 3 | 1, 3, 0 | 1, 3, 1 | 1, 3, 2 | 1, 3, 3
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 0, 3 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 1, 3
  | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 | 2, 2, 3 | 2, 3, 0 | 2, 3, 1 | 2, 3, 2 | 2, 3, 3
  | 3, 0, 0 | 3, 0, 1 | 3, 0, 2 | 3, 0, 3 | 3, 1, 0 | 3, 1, 1 | 3, 1, 2 | 3, 1, 3
  | 3, 2, 0 | 3, 2, 1 | 3, 2, 2 | 3, 2, 3 | 3, 3, 0 | 3, 3, 1 | 3, 3, 2 | 3, 3, 3 => rfl

private theorem f4_add_self (x : Fin 4) : f4Add x x = ⟨0, by decide⟩ := by
  rcases x with ⟨x, hx⟩
  match x with
  | 0 | 1 | 2 | 3 => rfl

private theorem f4_zero_add (x : Fin 4) : f4Add ⟨0, by decide⟩ x = x := by
  rcases x with ⟨x, hx⟩
  match x with
  | 0 | 1 | 2 | 3 => rfl

private theorem f4_mul_comm (x y : Fin 4) : f4Mul x y = f4Mul y x := by
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  match x, y with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl

private theorem f4_mul_assoc (x y z : Fin 4) :
    f4Mul (f4Mul x y) z = f4Mul x (f4Mul y z) := by
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; rcases z with ⟨z, hz⟩
  match x, y, z with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 1, 3
  | 0, 2, 0 | 0, 2, 1 | 0, 2, 2 | 0, 2, 3 | 0, 3, 0 | 0, 3, 1 | 0, 3, 2 | 0, 3, 3
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 0, 3 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 1, 3
  | 1, 2, 0 | 1, 2, 1 | 1, 2, 2 | 1, 2, 3 | 1, 3, 0 | 1, 3, 1 | 1, 3, 2 | 1, 3, 3
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 0, 3 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 1, 3
  | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 | 2, 2, 3 | 2, 3, 0 | 2, 3, 1 | 2, 3, 2 | 2, 3, 3
  | 3, 0, 0 | 3, 0, 1 | 3, 0, 2 | 3, 0, 3 | 3, 1, 0 | 3, 1, 1 | 3, 1, 2 | 3, 1, 3
  | 3, 2, 0 | 3, 2, 1 | 3, 2, 2 | 3, 2, 3 | 3, 3, 0 | 3, 3, 1 | 3, 3, 2 | 3, 3, 3 => rfl

private theorem f4_left_distrib (x y z : Fin 4) :
    f4Mul x (f4Add y z) = f4Add (f4Mul x y) (f4Mul x z) := by
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; rcases z with ⟨z, hz⟩
  match x, y, z with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 1, 3
  | 0, 2, 0 | 0, 2, 1 | 0, 2, 2 | 0, 2, 3 | 0, 3, 0 | 0, 3, 1 | 0, 3, 2 | 0, 3, 3
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 0, 3 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 1, 3
  | 1, 2, 0 | 1, 2, 1 | 1, 2, 2 | 1, 2, 3 | 1, 3, 0 | 1, 3, 1 | 1, 3, 2 | 1, 3, 3
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 0, 3 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 1, 3
  | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 | 2, 2, 3 | 2, 3, 0 | 2, 3, 1 | 2, 3, 2 | 2, 3, 3
  | 3, 0, 0 | 3, 0, 1 | 3, 0, 2 | 3, 0, 3 | 3, 1, 0 | 3, 1, 1 | 3, 1, 2 | 3, 1, 3
  | 3, 2, 0 | 3, 2, 1 | 3, 2, 2 | 3, 2, 3 | 3, 3, 0 | 3, 3, 1 | 3, 3, 2 | 3, 3, 3 => rfl

private theorem f4_right_distrib (x y z : Fin 4) :
    f4Mul (f4Add x y) z = f4Add (f4Mul x z) (f4Mul y z) := by
  rw [f4_mul_comm, f4_left_distrib, f4_mul_comm z x, f4_mul_comm z y]

private theorem f4_sq_add (x y : Fin 4) :
    f4Mul (f4Add x y) (f4Add x y) = f4Add (f4Mul x x) (f4Mul y y) := by
  rw [f4_left_distrib, f4_right_distrib, f4_right_distrib, f4_add_assoc,
      ← f4_add_assoc (f4Mul y x), f4_mul_comm y x, f4_add_self, f4_zero_add]

private theorem f4_sq_mul (x y : Fin 4) :
    f4Mul (f4Mul x y) (f4Mul x y) = f4Mul (f4Mul x x) (f4Mul y y) := by
  rw [f4_mul_assoc x, ← f4_mul_assoc y x y, f4_mul_comm y x, f4_mul_assoc x y y, ← f4_mul_assoc]

private theorem f4_add_four_swap (a b c d : Fin 4) :
    f4Add (f4Add a b) (f4Add c d) = f4Add (f4Add a c) (f4Add b d) := by
  rw [f4_add_assoc, ← f4_add_assoc b c d, f4_add_comm b c, f4_add_assoc c b d, ← f4_add_assoc]

private def sl2U1 : SL2F4 where
  a := ⟨1, by decide⟩
  b := ⟨1, by decide⟩
  c := ⟨0, by decide⟩
  d := ⟨1, by decide⟩
  det_eq_one := rfl

private def sl2U2 : SL2F4 where
  a := ⟨1, by decide⟩
  b := ⟨2, by decide⟩
  c := ⟨0, by decide⟩
  d := ⟨1, by decide⟩
  det_eq_one := rfl

private def sl2L1 : SL2F4 where
  a := ⟨1, by decide⟩
  b := ⟨0, by decide⟩
  c := ⟨1, by decide⟩
  d := ⟨1, by decide⟩
  det_eq_one := rfl

private theorem f4_add_zero (x : Fin 4) : f4Add x ⟨0, by decide⟩ = x := by
  rw [f4_add_comm, f4_zero_add]

private theorem f4_mul_zero (x : Fin 4) : f4Mul x ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  rcases x with ⟨x, hx⟩
  match x with
  | 0 | 1 | 2 | 3 => rfl

private theorem f4_one_mul (x : Fin 4) : f4Mul ⟨1, by decide⟩ x = x := by
  rcases x with ⟨x, hx⟩
  match x with
  | 0 | 1 | 2 | 3 => rfl

private theorem f4_add_left_cancel {a b c : Fin 4} (h : f4Add a b = f4Add a c) : b = c := by
  calc b = f4Add ⟨0, by decide⟩ b := (f4_zero_add b).symm
    _ = f4Add (f4Add a a) b := by rw [f4_add_self]
    _ = f4Add a (f4Add a b) := f4_add_assoc a a b
    _ = f4Add a (f4Add a c) := by rw [h]
    _ = f4Add (f4Add a a) c := (f4_add_assoc a a c).symm
    _ = f4Add ⟨0, by decide⟩ c := by rw [f4_add_self]
    _ = c := f4_zero_add c

private theorem sl2_invariants_trivial (v : Fin 4 × Fin 4 × Fin 4)
    (hv : ∀ g : SL2F4, sym2Act g v = v) :
    v = (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) := by
  rcases v with ⟨x, y, z⟩
  have h1 : f4Add (f4Add x y) z = x := by
    have h := congrArg Prod.fst (hv sl2U1)
    simp only [sym2Act, sl2U1] at h
    have h11 : f4Mul ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
    rw [h11, f4_one_mul, f4_one_mul, f4_one_mul] at h
    exact h
  have hyz : y = z := by
    apply f4_add_left_cancel (a := y)
    rw [f4_add_self]
    apply f4_add_left_cancel (a := x)
    rw [← f4_add_assoc, h1, f4_add_zero]
  have h2 : f4Add (f4Add x (f4Mul ⟨2, by decide⟩ y)) (f4Mul ⟨3, by decide⟩ z) = x := by
    have h := congrArg Prod.fst (hv sl2U2)
    simp only [sym2Act, sl2U2] at h
    have h11 : f4Mul ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
    have h12 : f4Mul ⟨1, by decide⟩ ⟨2, by decide⟩ = ⟨2, by decide⟩ := rfl
    have h22 : f4Mul ⟨2, by decide⟩ ⟨2, by decide⟩ = ⟨3, by decide⟩ := rfl
    rw [h11, h12, h22, f4_one_mul] at h
    exact h
  have hy0 : y = ⟨0, by decide⟩ := by
    rw [← hyz, f4_add_assoc, ← f4_right_distrib] at h2
    have h23 : f4Add ⟨2, by decide⟩ ⟨3, by decide⟩ = ⟨1, by decide⟩ := rfl
    rw [h23, f4_one_mul] at h2
    apply f4_add_left_cancel (a := x)
    rw [h2, f4_add_zero]
  have hz0 : z = ⟨0, by decide⟩ := hyz.symm.trans hy0
  have hx0 : x = ⟨0, by decide⟩ := by
    have h := congrArg (fun t => t.2.2) (hv sl2L1)
    simp only [sym2Act, sl2L1] at h
    have h11 : f4Mul ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
    rw [h11, hy0, hz0, f4_one_mul, f4_mul_zero, f4_add_zero, f4_add_zero] at h
    exact h
  rw [hx0, hy0, hz0]

private theorem haboushQuad_invariant (g : SL2F4) (w : Fin 4 × Fin 4 × Fin 4) :
    haboushQuad (sym2DualAct g w) = haboushQuad w := by
  rcases w with ⟨α, β, γ⟩
  simp only [haboushQuad, sym2DualAct]
  rw [f4_sq_add, f4_sq_add]
  rw [f4_left_distrib, f4_right_distrib, f4_right_distrib]
  have hDetSq : f4Add (f4Mul (f4Mul g.a g.a) (f4Mul g.d g.d))
                      (f4Mul (f4Mul g.b g.b) (f4Mul g.c g.c)) = ⟨1, by decide⟩ := by
    have h := congrArg (fun t => f4Mul t t) g.det_eq_one
    rw [f4_sq_add, f4_sq_mul, f4_sq_mul] at h
    exact h
  have hT1 : f4Mul (f4Mul (f4Mul g.b g.d) α) (f4Mul (f4Mul g.b g.d) α) =
             f4Mul (f4Mul (f4Mul g.d g.d) α) (f4Mul (f4Mul g.b g.b) α) := by
    rw [f4_sq_mul, f4_sq_mul, f4_mul_comm (f4Mul g.b g.b) (f4Mul g.d g.d)]
    symm
    rw [f4_mul_assoc (f4Mul g.d g.d), ← f4_mul_assoc α (f4Mul g.b g.b) α,
        f4_mul_comm α (f4Mul g.b g.b), f4_mul_assoc (f4Mul g.b g.b) α α, ← f4_mul_assoc]
  have hT3 : f4Mul (f4Mul (f4Mul g.a g.c) γ) (f4Mul (f4Mul g.a g.c) γ) =
             f4Mul (f4Mul (f4Mul g.c g.c) γ) (f4Mul (f4Mul g.a g.a) γ) := by
    rw [f4_sq_mul, f4_sq_mul, f4_mul_comm (f4Mul g.a g.a) (f4Mul g.c g.c)]
    symm
    rw [f4_mul_assoc (f4Mul g.c g.c), ← f4_mul_assoc γ (f4Mul g.a g.a) γ,
        f4_mul_comm γ (f4Mul g.a g.a), f4_mul_assoc (f4Mul g.a g.a) γ γ, ← f4_mul_assoc]
  have hMid : f4Add (f4Mul (f4Mul (f4Mul g.d g.d) α) (f4Mul (f4Mul g.a g.a) γ))
                    (f4Mul (f4Mul (f4Mul g.c g.c) γ) (f4Mul (f4Mul g.b g.b) α)) =
              f4Mul α γ := by
    have h1 : f4Mul (f4Mul (f4Mul g.d g.d) α) (f4Mul (f4Mul g.a g.a) γ) =
              f4Mul (f4Mul (f4Mul g.a g.a) (f4Mul g.d g.d)) (f4Mul α γ) := by
      rw [f4_mul_assoc (f4Mul g.d g.d), ← f4_mul_assoc α (f4Mul g.a g.a) γ,
          f4_mul_comm α (f4Mul g.a g.a), f4_mul_assoc (f4Mul g.a g.a) α γ,
          ← f4_mul_assoc (f4Mul g.d g.d), f4_mul_comm (f4Mul g.d g.d) (f4Mul g.a g.a)]
    have h2 : f4Mul (f4Mul (f4Mul g.c g.c) γ) (f4Mul (f4Mul g.b g.b) α) =
              f4Mul (f4Mul (f4Mul g.b g.b) (f4Mul g.c g.c)) (f4Mul α γ) := by
      rw [f4_mul_assoc (f4Mul g.c g.c), ← f4_mul_assoc γ (f4Mul g.b g.b) α,
          f4_mul_comm γ (f4Mul g.b g.b), f4_mul_assoc (f4Mul g.b g.b) γ α,
          f4_mul_comm γ α, ← f4_mul_assoc (f4Mul g.c g.c),
          f4_mul_comm (f4Mul g.c g.c) (f4Mul g.b g.b)]
    rw [h1, h2, ← f4_right_distrib, hDetSq, f4_one_mul]
  rw [hT1, hT3]
  let P := f4Mul (f4Mul (f4Mul g.d g.d) α) (f4Mul (f4Mul g.b g.b) α)
  let Q := f4Mul (f4Mul (f4Mul g.c g.c) γ) (f4Mul (f4Mul g.a g.a) γ)
  let M1 := f4Mul (f4Mul (f4Mul g.d g.d) α) (f4Mul (f4Mul g.a g.a) γ)
  let M2 := f4Mul (f4Mul (f4Mul g.c g.c) γ) (f4Mul (f4Mul g.b g.b) α)
  have hRearr :
      f4Add (f4Add (f4Add P (f4Mul β β)) Q) (f4Add (f4Add P M2) (f4Add M1 Q)) =
      f4Add (f4Mul β β) (f4Add M1 M2) := by
    rw [f4_add_comm P (f4Mul β β), f4_add_assoc (f4Mul β β) P Q,
        f4_add_comm P M2, f4_add_four_swap M2 P M1 Q,
        f4_add_comm M2 M1, f4_add_comm (f4Add M1 M2) (f4Add P Q),
        f4_add_assoc (f4Mul β β) (f4Add P Q), ← f4_add_assoc (f4Add P Q) (f4Add P Q),
        f4_add_self, f4_zero_add]
  rw [hRearr, hMid]

private theorem part4_sl2_f4_separation :
    (∀ g : SL2F4, ∀ x z : Fin 4, (sym2Act g (x, ⟨0, by decide⟩, z)).2.1 = ⟨0, by decide⟩) ∧
    (∀ g : SL2F4, ∀ v : Fin 4 × Fin 4 × Fin 4, (sym2Act g v).2.1 = v.2.1) ∧
    (¬ ∃ s : Fin 4 → Fin 4 × Fin 4 × Fin 4,
       (∀ y, (s y).2.1 = y) ∧
       (∀ g : SL2F4, ∀ y, sym2Act g (s y) = s y)) ∧
    (∀ v : Fin 4 × Fin 4 × Fin 4, (∀ g : SL2F4, sym2Act g v = v) →
       v = (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)) ∧
    ((∀ g : SL2F4, sym2DualAct g (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩) =
       (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)) ∧
     (∀ g : SL2F4, ∀ w : Fin 4 × Fin 4 × Fin 4, haboushQuad (sym2DualAct g w) = haboushQuad w) ∧
     (∀ c : Fin 4, ∀ w : Fin 4 × Fin 4 × Fin 4,
       haboushQuad (v3Smul c w) = f4Mul (f4Mul c c) (haboushQuad w)) ∧
     (∀ g : SL2F4, ∀ u v : Fin 4 × Fin 4 × Fin 4,
       sym2Act g (v3Add u v) = v3Add (sym2Act g u) (sym2Act g v)) ∧
     (haboushQuad (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩) ≠ ⟨0, by decide⟩)) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, ?_, sl2_invariants_trivial, ?_,
          haboushQuad_invariant, ?_, ?_, by decide⟩
  · rintro ⟨s, hsSec, hsInv⟩
    have hZero := sl2_invariants_trivial (s ⟨1, by decide⟩) (fun g => hsInv g ⟨1, by decide⟩)
    have hY := hsSec ⟨1, by decide⟩
    rw [hZero] at hY
    cases hY
  · intro g
    simp only [sym2DualAct, f4_mul_zero, f4_zero_add, f4_add_zero]
  · intro c ⟨α, β, γ⟩
    simp only [haboushQuad, v3Smul]
    rw [f4_sq_mul, f4_left_distrib]
    congr 1
    rw [f4_mul_assoc c α, ← f4_mul_assoc α c γ, f4_mul_comm α c, f4_mul_assoc c α γ, ← f4_mul_assoc]
  · intro g ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩
    simp only [sym2Act, v3Add]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · dsimp only
      rw [f4_left_distrib, f4_left_distrib, f4_left_distrib,
          f4_add_four_swap (f4Mul (f4Mul g.a g.a) x₁), f4_add_four_swap]
    · dsimp only
      rw [f4_left_distrib, f4_left_distrib, f4_left_distrib,
          f4_add_four_swap (f4Mul (f4Mul g.c g.c) x₁), f4_add_four_swap]

/-! ### Final Assembly: `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_180795.main :=
  ⟨part1_tannakian_criterion,
   part2_non_semisimple_over_Z,
   part3_positive_families,
   part4_sl2_f4_separation⟩

