import OMAStatements.S_mo_233006

namespace OMA.S_mo_233006

/-!
# Proof of mo-233006: Fully dualizability of dg-algebras

Self-contained first-principles proof with zero `Classical.choice` (`[propext, Quot.sound]`):
- Section 1: Commutative ring, R-module, `listSum`, and `finSum` algebraic helpers.
- Section 2: Part 1 — Koszul opposite dg-algebra A^op, involution (A^op)^op = A, and
  enveloping dg-module action A^e on A with exact Koszul sign associativity and Leibniz rule.
- Section 3: Part 2 — Properness (dual basis snake identities & Hom_R(A,M) ~= A^v tensor_R M)
  and Smoothness (separability idempotent => inner derivations, HH^1(A,M) = 0).
- Section 4: Part 3 — Concrete trichotomy over any nontrivial commutative ring R:
  M_n(R) (proper & smooth), R[eps]/(eps^2) (proper & not smooth), and
  R[x] (homologically smooth via exact 2-term free R[x,y]-resolution & not proper).
-/

-- ============================================================================
-- Section 1: Commutative Ring, R-Module, listSum & finSum Helpers
-- ============================================================================

private theorem cr_add_zero {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (a : R) :
    addR a z = a := by
  rw [hR.2.1, hR.2.2.1]

private theorem cr_add_neg {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (a : R) :
    addR a (negR a) = z := by
  rw [hR.2.1, hR.2.2.2.1]

private theorem cr_add_left_cancel {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) {a b c : R}
    (h : addR a b = addR a c) : b = c := by
  have h1 := congrArg (addR (negR a)) h
  rw [← hR.1, ← hR.1, hR.2.2.2.1, hR.2.2.1, hR.2.2.1] at h1
  exact h1

private theorem cr_neg_zero {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) : negR z = z := by
  apply cr_add_left_cancel hR (a := z)
  rw [cr_add_neg hR, hR.2.2.1]

private theorem cr_neg_neg {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (a : R) :
    negR (negR a) = a := by
  apply cr_add_left_cancel hR (a := negR a)
  rw [cr_add_neg hR, hR.2.2.2.1]

private theorem cr_mul_one {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (a : R) :
    mulR a o = a := by
  rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1]

private theorem cr_mul_zero {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (a : R) :
    mulR a z = z := by
  apply cr_add_left_cancel hR (a := mulR a z)
  rw [← hR.2.2.2.2.2.2.2, hR.2.2.1, cr_add_zero hR]

private theorem cr_zero_mul {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (a : R) :
    mulR z a = z := by
  rw [hR.2.2.2.2.2.1, cr_mul_zero hR]

private theorem cr_add_mul {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (a b c : R) :
    mulR (addR a b) c = addR (mulR a c) (mulR b c) := by
  rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.2, hR.2.2.2.2.2.1 c a, hR.2.2.2.2.2.1 c b]

private theorem cr_add4 {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (a b c d : R) :
    addR (addR a b) (addR c d) = addR (addR a c) (addR b d) := by
  rw [hR.1, ← hR.1 b c d, hR.2.1 b c, hR.1 c b d, ← hR.1]

private theorem cr_mul_left_comm {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (a b c : R) :
    mulR a (mulR b c) = mulR b (mulR a c) := by
  rw [← hR.2.2.2.2.1, hR.2.2.2.2.2.1 a b, hR.2.2.2.2.1]

private theorem cr_isRModule {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) :
    IsRModule R o addR mulR R z addR negR mulR :=
  ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.2.2.2,
   cr_add_mul hR, hR.2.2.2.2.1, hR.2.2.2.2.2.2.1⟩

private theorem rm_add_zero {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (u : M) :
    addM u zM = u := by
  rw [hM.2.1, hM.2.2.1]

private theorem rm_add_neg {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (u : M) :
    addM u (negM u) = zM := by
  rw [hM.2.1, hM.2.2.2.1]

private theorem rm_add_left_cancel {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) {u v w : M}
    (h : addM u v = addM u w) : v = w := by
  have h1 := congrArg (addM (negM u)) h
  rw [← hM.1, ← hM.1, hM.2.2.2.1, hM.2.2.1, hM.2.2.1] at h1
  exact h1

private theorem rm_neg_zero {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) : negM zM = zM := by
  apply rm_add_left_cancel hM (u := zM)
  rw [rm_add_neg hM, hM.2.2.1]

private theorem rm_neg_neg {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (u : M) :
    negM (negM u) = u := by
  apply rm_add_left_cancel hM (u := negM u)
  rw [rm_add_neg hM, hM.2.2.2.1]

private theorem rm_neg_add {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (u v : M) :
    negM (addM u v) = addM (negM u) (negM v) := by
  apply rm_add_left_cancel hM (u := addM u v)
  rw [rm_add_neg hM, hM.1, ← hM.1 v (negM u), hM.2.1 v (negM u), hM.1 (negM u) v,
      rm_add_neg hM, rm_add_zero hM, rm_add_neg hM]

private theorem rm_zero_smul {R M : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hR : IsCommRing R z o addR negR mulR)
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (u : M) :
    smulM z u = zM := by
  apply rm_add_left_cancel hM (u := smulM z u)
  rw [← hM.2.2.2.2.2.1, hR.2.2.1, rm_add_zero hM]

private theorem rm_neg_one_smul {R M : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hR : IsCommRing R z o addR negR mulR)
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (u : M) :
    smulM (negR o) u = negM u := by
  apply rm_add_left_cancel hM (u := u)
  rw [rm_add_neg hM]
  have h1 : addM u (smulM (negR o) u) = addM (smulM o u) (smulM (negR o) u) := by
    rw [hM.2.2.2.2.2.2.2 u]
  rw [h1, ← hM.2.2.2.2.2.1 o (negR o) u, cr_add_neg hR, rm_zero_smul hR hM]

private theorem rm_add4 {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (a b c d : M) :
    addM (addM a b) (addM c d) = addM (addM a c) (addM b d) := by
  rw [hM.1, ← hM.1 b c d, hM.2.1 b c, hM.1 c b d, ← hM.1]

private theorem lin_map_zero {R M N : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    {zN : N} {addN : N → N → N} {negN : N → N} {smulN : R → N → N} {f : M → N}
    (hR : IsCommRing R z o addR negR mulR)
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    (hN : IsRModule R o addR mulR N zN addN negN smulN)
    (hf : IsRLinear addM smulM addN smulN f) : f zM = zN := by
  have h := hf.2 z zM
  rw [rm_zero_smul hR hM, rm_zero_smul hR hN] at h
  exact h

private theorem lin_map_neg {R M N : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    {zN : N} {addN : N → N → N} {negN : N → N} {smulN : R → N → N} {f : M → N}
    (hR : IsCommRing R z o addR negR mulR)
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    (hN : IsRModule R o addR mulR N zN addN negN smulN)
    (hf : IsRLinear addM smulM addN smulN f) (u : M) :
    f (negM u) = negN (f u) := by
  apply rm_add_left_cancel hN (u := f u)
  rw [← hf.1, rm_add_neg hM, rm_add_neg hN, lin_map_zero hR hM hN hf]

private theorem listSum_map_linear {R M N α : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    {zN : N} {addN : N → N → N} {negN : N → N} {smulN : R → N → N} {f : M → N}
    (hR : IsCommRing R z o addR negR mulR)
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    (hN : IsRModule R o addR mulR N zN addN negN smulN)
    (hf : IsRLinear addM smulM addN smulN f) (xs : List α) (g : α → M) :
    f (listSum zM addM (xs.map g)) = listSum zN addN (xs.map (fun a => f (g a))) := by
  induction xs with
  | nil => exact lin_map_zero hR hM hN hf
  | cons a tl ih => simp only [List.map, listSum, hf.1, ih]

private theorem listSum_map_add {R M α : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    (xs : List α) (f g : α → M) :
    listSum zM addM (xs.map (fun a => addM (f a) (g a))) =
    addM (listSum zM addM (xs.map f)) (listSum zM addM (xs.map g)) := by
  induction xs with
  | nil => simp only [List.map, listSum, hM.2.2.1]
  | cons a tl ih =>
    simp only [List.map, listSum, ih]
    exact rm_add4 hM _ _ _ _

private theorem listSum_append {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (xs ys : List M) :
    listSum zM addM (xs ++ ys) = addM (listSum zM addM xs) (listSum zM addM ys) := by
  induction xs with
  | nil => simp only [List.nil_append, listSum, hM.2.2.1]
  | cons a tl ih => simp only [List.cons_append, listSum, ih, hM.1]

private theorem listSum_flatMap {R M α β : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    (xs : List α) (f : α → List β) (g : β → M) :
    listSum zM addM ((xs.flatMap f).map g) =
    listSum zM addM (xs.map (fun a => listSum zM addM ((f a).map g))) := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_append, listSum_append hM, List.map, listSum, ih]

private def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | k + 1 => ⟨0, Nat.zero_lt_succ k⟩ :: (finList k).map (fun i => ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

private theorem listSum_finList {M : Type} (zM : M) (addM : M → M → M) :
    ∀ {n : Nat} (f : Fin n → M), listSum zM addM ((finList n).map f) = finSum zM addM f
  | 0, _ => rfl
  | k + 1, f => by
    simp only [finList, List.map, listSum, finSum, List.map_map]
    exact congrArg (addM (f ⟨0, Nat.zero_lt_succ k⟩))
      (listSum_finList zM addM (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

private theorem finSum_zero {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) :
    ∀ {n : Nat}, finSum zM addM (fun _ : Fin n => zM) = zM
  | 0 => rfl
  | k + 1 => by simp only [finSum, finSum_zero hM (n := k), hM.2.2.1]

private theorem finSum_congr {M : Type} {zM : M} {addM : M → M → M} :
    ∀ {n : Nat} {f g : Fin n → M}, (∀ i, f i = g i) →
    finSum zM addM f = finSum zM addM g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [finSum, h ⟨0, Nat.zero_lt_succ k⟩]
    exact congrArg (addM _) (finSum_congr (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

private theorem finSum_add {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) :
    ∀ {n : Nat} (f g : Fin n → M),
      finSum zM addM (fun k => addM (f k) (g k)) =
      addM (finSum zM addM f) (finSum zM addM g)
  | 0, _, _ => (hM.2.2.1 zM).symm
  | k + 1, f, g => by
    simp only [finSum, finSum_add hM (n := k)]
    exact rm_add4 hM _ _ _ _

private theorem finSum_linear {R M N : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    {zN : N} {addN : N → N → N} {negN : N → N} {smulN : R → N → N} {f : M → N}
    (hR : IsCommRing R z o addR negR mulR)
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    (hN : IsRModule R o addR mulR N zN addN negN smulN)
    (hf : IsRLinear addM smulM addN smulN f) :
    ∀ {n : Nat} (g : Fin n → M),
      f (finSum zM addM g) = finSum zN addN (fun k => f (g k))
  | 0, _ => lin_map_zero hR hM hN hf
  | k + 1, g => by
    simp only [finSum, hf.1, finSum_linear hR hM hN hf (n := k)]

private theorem finSum_comm {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) :
    ∀ {m n : Nat} (F : Fin m → Fin n → M),
      finSum zM addM (fun i => finSum zM addM (fun j => F i j)) =
      finSum zM addM (fun j => finSum zM addM (fun i => F i j))
  | 0, _, _ => (finSum_zero hM).symm
  | k + 1, n, F => by
    simp only [finSum, finSum_comm hM (m := k) (n := n)]
    exact (finSum_add hM (n := n) _ _).symm

private theorem finSum_single {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) :
    ∀ {n : Nat} (p : Fin n) (f : Fin n → M),
      finSum zM addM (fun k => if k.1 == p.1 then f k else zM) = f p
  | 0, p, _ => nomatch p.2
  | k + 1, ⟨0, _⟩, f => by
    simp only [finSum, beq_self_eq_true, ite_true]
    have hrest : finSum zM addM (fun i : Fin k => if (i.1 + 1 == 0) = true then f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ else zM) = zM := by
      have hc : finSum zM addM (fun i : Fin k => if (i.1 + 1 == 0) = true then f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ else zM) =
                finSum zM addM (fun _ : Fin k => zM) :=
        finSum_congr (fun i => by simp only [Nat.add_one_ne_zero, beq_iff_eq, ite_false])
      rw [hc, finSum_zero hM]
    rw [hrest, rm_add_zero hM]
  | k + 1, ⟨p + 1, hp⟩, f => by
    simp only [finSum]
    have h0 : (0 == p + 1) = false := by simp only [beq_eq_false_iff_ne, ne_eq, Nat.zero_ne_add_one, not_false_eq_true]
    simp only [h0, Bool.false_eq_true, ite_false, hM.2.2.1]
    have hc : finSum zM addM (fun i : Fin k => if (i.1 + 1 == p + 1) = true then f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ else zM) =
              finSum zM addM (fun i : Fin k => if (i.1 == p) = true then f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ else zM) :=
      finSum_congr (fun i => by
        rcases Decidable.em (i.1 = p) with h | h
        · subst h; simp only [beq_self_eq_true, ite_true]
        · have h1 : (i.1 + 1 == p + 1) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; omega
          have h2 : (i.1 == p) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; exact h
          simp only [h1, h2, Bool.false_eq_true, ite_false])
    rw [hc]
    exact finSum_single hM ⟨p, Nat.lt_of_succ_lt_succ hp⟩ (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

-- ============================================================================
-- Section 2: Part 1 — Koszul Opposite DG-Algebra A^op & Enveloping Action A^e
-- ============================================================================

private theorem int_natAbs_add_mod2 (m n : Int) :
    (m + n).natAbs % 2 = (m.natAbs + n.natAbs) % 2 := by
  omega

private theorem koszulSign_eval {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR)
    {A : Type} {zA : A} {addA : A → A → A} {negA : A → A} {smulA : R → A → A}
    (hMod : IsRModule R o addR mulR A zA addA negA smulA) (m n : Int) (u : A) :
    smulA (koszulSign o negR m n) u =
      if m.natAbs % 2 == 1 && n.natAbs % 2 == 1 then negA u else u := by
  simp only [koszulSign]
  rcases Decidable.em ((m.natAbs % 2 == 1 && n.natAbs % 2 == 1) = true) with h | h
  · simp only [h, ite_true, rm_neg_one_smul hR hMod]
  · simp only [h, Bool.false_eq_true, ite_false, hMod.2.2.2.2.2.2.2]

private theorem alg_mul_zeroL {R A : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zA oA : A} {addA : A → A → A} {negA : A → A}
    {smulA : R → A → A} {mulA : A → A → A}
    (hR : IsCommRing R z o addR negR mulR)
    (hA : IsRAlgebra R o addR mulR A zA oA addA negA smulA mulA) (y : A) :
    mulA zA y = zA :=
  lin_map_zero (f := fun x => mulA x y) hR hA.1 hA.1 (hA.2.1.2 y)

private theorem alg_mul_zeroR {R A : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zA oA : A} {addA : A → A → A} {negA : A → A}
    {smulA : R → A → A} {mulA : A → A → A}
    (hR : IsCommRing R z o addR negR mulR)
    (hA : IsRAlgebra R o addR mulR A zA oA addA negA smulA mulA) (x : A) :
    mulA x zA = zA :=
  lin_map_zero hR hA.1 hA.1 (hA.2.1.1 x)

private theorem alg_mul_negL {R A : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zA oA : A} {addA : A → A → A} {negA : A → A}
    {smulA : R → A → A} {mulA : A → A → A}
    (hR : IsCommRing R z o addR negR mulR)
    (hA : IsRAlgebra R o addR mulR A zA oA addA negA smulA mulA) (x y : A) :
    mulA (negA x) y = negA (mulA x y) :=
  lin_map_neg hR hA.1 hA.1 (hA.2.1.2 y) x

private theorem alg_mul_negR {R A : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zA oA : A} {addA : A → A → A} {negA : A → A}
    {smulA : R → A → A} {mulA : A → A → A}
    (hR : IsCommRing R z o addR negR mulR)
    (hA : IsRAlgebra R o addR mulR A zA oA addA negA smulA mulA) (x y : A) :
    mulA x (negA y) = negA (mulA x y) :=
  lin_map_neg hR hA.1 hA.1 (hA.2.1.1 x) y

private theorem part1_dg_opposite_and_morita_1dual :
    ∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
      (A : Type) (zA oA : A) (addA : A → A → A) (negA : A → A)
      (smulA : R → A → A) (mulA : A → A → A) (dA : A → A)
      (isHomog : Int → A → Prop) (evenP oddP : A → A),
      IsCommRing R z o addR negR mulR →
      IsDGAlgebra R o addR negR mulR A zA oA addA negA smulA mulA dA isHomog evenP oddP →
      let mulOp := dgOpMul addA negA mulA evenP oddP
      let envAct := dgEnvAct addA negA mulA evenP oddP
      IsDGAlgebra R o addR negR mulR A zA oA addA negA smulA mulOp dA isHomog evenP oddP ∧
      (∀ x y, dgOpMul addA negA mulOp evenP oddP x y = mulA x y) ∧
      (∀ m n x y, isHomog m x → isHomog n y →
        mulOp x y = smulA (koszulSign o negR m n) (mulA y x)) ∧
      (∀ x, envAct oA oA x = x) ∧
      (∀ p1 q1 p2 q2 r a1 b1 a2 b2 x,
        isHomog p1 a1 → isHomog q1 b1 → isHomog p2 a2 → isHomog q2 b2 → isHomog r x →
        envAct a1 b1 (envAct a2 b2 x) =
          smulA (koszulSign o negR q1 p2) (envAct (mulA a1 a2) (mulOp b1 b2) x)) ∧
      (∀ p q r a b x,
        isHomog p a → isHomog q b → isHomog r x →
        dA (envAct a b x) =
          addA (addA (envAct (dA a) b x)
                     (smulA (koszulSign o negR p 1) (envAct a (dA b) x)))
               (smulA (koszulSign o negR (p + q) 1) (envAct a b (dA x)))) := by
  intro R z o addR negR mulR A zA oA addA negA smulA mulA dA isHomog evenP oddP hR hDG
  rcases hDG with ⟨hAlg, hdLin, hd2, hHz, hHadd, hHsmul, hH1, hHd, hHmul, hLeibH,
                   hEvLin, hOdLin, hSplit, hProjIdem, hHEv, hHOd, hMulPar, hdPar, hLeibP⟩
  have hMod := hAlg.1
  have hBil := hAlg.2.1
  have hAssoc := hAlg.2.2.1
  have hOneL := hAlg.2.2.2.1
  have hOneR := hAlg.2.2.2.2
  have hOdEv : ∀ x, oddP (evenP x) = zA := fun x => by
    apply rm_add_left_cancel hMod (u := evenP x)
    rw [rm_add_zero hMod]
    have h1 : addA (evenP x) (oddP (evenP x)) = addA (evenP (evenP x)) (oddP (evenP x)) := by
      rw [(hProjIdem x).1]
    rw [h1, hSplit (evenP x)]
  have hOdOd : ∀ x, oddP (oddP x) = oddP x := fun x => by
    have h := hSplit (oddP x)
    rw [(hProjIdem x).2, hMod.2.2.1] at h
    exact h
  have hOnePar : evenP oA = oA ∧ oddP oA = zA := hHEv 0 oA hH1 rfl
  let mulOp := dgOpMul addA negA mulA evenP oddP
  let envAct := dgEnvAct addA negA mulA evenP oddP
  have hOpHomog : ∀ m n x y, isHomog m x → isHomog n y →
      mulOp x y = smulA (koszulSign o negR m n) (mulA y x) := by
    intro m n x y hx hy
    rw [koszulSign_eval hR hMod m n]
    simp only [mulOp, dgOpMul]
    rcases Nat.mod_two_eq_zero_or_one m.natAbs with hm0 | hm1 <;>
    rcases Nat.mod_two_eq_zero_or_one n.natAbs with hn0 | hn1
    · rcases hHEv m x hx hm0 with ⟨hx0, hx1⟩
      rcases hHEv n y hy hn0 with ⟨hy0, hy1⟩
      simp only [hm0, hn0, hx0, hx1, hy0, hy1, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg,
                 rm_neg_zero hMod, rm_add_zero hMod]
      rfl
    · rcases hHEv m x hx hm0 with ⟨hx0, hx1⟩
      rcases hHOd n y hy hn1 with ⟨hy0, hy1⟩
      simp only [hm0, hn1, hx0, hx1, hy0, hy1, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg,
                 rm_neg_zero hMod, hMod.2.2.1, rm_add_zero hMod]
      rfl
    · rcases hHOd m x hx hm1 with ⟨hx0, hx1⟩
      rcases hHEv n y hy hn0 with ⟨hy0, hy1⟩
      simp only [hm1, hn0, hx0, hx1, hy0, hy1, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg,
                 rm_neg_zero hMod, hMod.2.2.1, rm_add_zero hMod]
      rfl
    · rcases hHOd m x hx hm1 with ⟨hx0, hx1⟩
      rcases hHOd n y hy hn1 with ⟨hy0, hy1⟩
      simp only [hm1, hn1, hx0, hx1, hy0, hy1, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg,
                 hMod.2.2.1]
      rfl
  have hOpPar : ∀ x y,
      evenP (mulOp x y) = addA (mulA (evenP y) (evenP x)) (negA (mulA (oddP y) (oddP x))) ∧
      oddP (mulOp x y) = addA (mulA (oddP y) (evenP x)) (mulA (evenP y) (oddP x)) := by
    intro x y
    have hNegEv : ∀ u, evenP (negA u) = negA (evenP u) := lin_map_neg hR hMod hMod hEvLin
    have hNegOd : ∀ u, oddP (negA u) = negA (oddP u) := lin_map_neg hR hMod hMod hOdLin
    constructor
    · simp only [mulOp, dgOpMul, hEvLin.1, hNegEv, (hMulPar _ _).1, (hProjIdem _).1,
                 (hProjIdem _).2, hOdEv, hOdOd, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg,
                 rm_add_zero hMod, hMod.2.2.1]
    · simp only [mulOp, dgOpMul, hOdLin.1, hNegOd, (hMulPar _ _).2, (hProjIdem _).1,
                 (hProjIdem _).2, hOdEv, hOdOd, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg,
                 rm_neg_zero hMod, rm_add_zero hMod, hMod.2.2.1]
  have hOpParOp : ∀ x y,
      evenP (mulOp x y) = addA (mulOp (evenP x) (evenP y)) (mulOp (oddP x) (oddP y)) ∧
      oddP (mulOp x y) = addA (mulOp (evenP x) (oddP y)) (mulOp (oddP x) (evenP y)) := by
    intro x y
    rcases hOpPar x y with ⟨hE, hO⟩
    constructor
    · rw [hE]
      simp only [mulOp, dgOpMul, (hProjIdem _).1, (hProjIdem _).2, hOdEv, hOdOd,
                 alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg, rm_neg_zero hMod,
                 rm_add_zero hMod, hMod.2.2.1]
    · rw [hO]
      simp only [mulOp, dgOpMul, (hProjIdem _).1, (hProjIdem _).2, hOdEv, hOdOd,
                 alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg, rm_neg_zero hMod,
                 rm_add_zero hMod, hMod.2.2.1]
  have hOpBil : IsRBilinear addA smulA addA smulA addA smulA mulOp := by
    refine ⟨fun x => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩
    · intro u v
      simp only [mulOp, dgOpMul, hEvLin.1, hOdLin.1, (hBil.2 _).1, rm_neg_add hMod]
      rw [rm_add4 hMod (mulA (evenP u) (evenP x)), rm_add4 hMod (mulA (evenP u) (oddP x))]
      exact rm_add4 hMod _ _ _ _
    · intro a u
      simp only [mulOp, dgOpMul, hEvLin.2, hOdLin.2, (hBil.2 _).2, hMod.2.2.2.2.1,
                 lin_map_neg hR hMod hMod ⟨hMod.2.2.2.2.1 a, fun b w => by
                   rw [← hMod.2.2.2.2.2.2.1, hR.2.2.2.2.2.1 a b, hMod.2.2.2.2.2.2.1]⟩]
    · intro u v
      simp only [mulOp, dgOpMul, hEvLin.1, hOdLin.1, (hBil.1 _).1, rm_neg_add hMod]
      rw [rm_add4 hMod (mulA (evenP y) (evenP u)), rm_add4 hMod (mulA (evenP y) (oddP u))]
      exact rm_add4 hMod _ _ _ _
    · intro a u
      simp only [mulOp, dgOpMul, hEvLin.2, hOdLin.2, (hBil.1 _).2, hMod.2.2.2.2.1,
                 lin_map_neg hR hMod hMod ⟨hMod.2.2.2.2.1 a, fun b w => by
                   rw [← hMod.2.2.2.2.2.2.1, hR.2.2.2.2.2.1 a b, hMod.2.2.2.2.2.2.1]⟩]
  have hOpAssoc : ∀ x y w, mulOp (mulOp x y) w = mulOp x (mulOp y w) := by
    intro x y w
    have hL : mulOp (mulOp x y) w =
      addA (addA (addA (mulA (mulA (evenP w) (evenP y)) (evenP x))
                       (negA (mulA (mulA (evenP w) (oddP y)) (oddP x))))
                 (addA (mulA (mulA (oddP w) (evenP y)) (evenP x))
                       (negA (mulA (mulA (oddP w) (oddP y)) (oddP x)))))
           (addA (addA (mulA (mulA (evenP w) (oddP y)) (evenP x))
                       (mulA (mulA (evenP w) (evenP y)) (oddP x)))
                 (addA (negA (mulA (mulA (oddP w) (oddP y)) (evenP x)))
                       (negA (mulA (mulA (oddP w) (evenP y)) (oddP x))))) := by
      change dgOpMul addA negA mulA evenP oddP (mulOp x y) w = _
      rw [dgOpMul, (hOpPar x y).1, (hOpPar x y).2]
      simp only [(hBil.1 _).1, alg_mul_negR hR hAlg, rm_neg_add hMod, hAssoc]
    have hR' : mulOp x (mulOp y w) =
      addA (addA (addA (mulA (mulA (evenP w) (evenP y)) (evenP x))
                       (negA (mulA (mulA (oddP w) (oddP y)) (evenP x))))
                 (addA (mulA (mulA (oddP w) (evenP y)) (evenP x))
                       (mulA (mulA (evenP w) (oddP y)) (evenP x))))
           (addA (addA (mulA (mulA (evenP w) (evenP y)) (oddP x))
                       (negA (mulA (mulA (oddP w) (oddP y)) (oddP x))))
                 (addA (negA (mulA (mulA (oddP w) (evenP y)) (oddP x)))
                       (negA (mulA (mulA (evenP w) (oddP y)) (oddP x))))) := by
      change dgOpMul addA negA mulA evenP oddP x (mulOp y w) = _
      rw [dgOpMul, (hOpPar y w).1, (hOpPar y w).2]
      simp only [(hBil.2 _).1, alg_mul_negL hR hAlg, rm_neg_add hMod]
    rw [hL, hR']
    let t1 := mulA (mulA (evenP w) (evenP y)) (evenP x)
    let t2 := negA (mulA (mulA (evenP w) (oddP y)) (oddP x))
    let t3 := mulA (mulA (oddP w) (evenP y)) (evenP x)
    let t4 := negA (mulA (mulA (oddP w) (oddP y)) (oddP x))
    let t5 := mulA (mulA (evenP w) (oddP y)) (evenP x)
    let t6 := mulA (mulA (evenP w) (evenP y)) (oddP x)
    let t7 := negA (mulA (mulA (oddP w) (oddP y)) (evenP x))
    let t8 := negA (mulA (mulA (oddP w) (evenP y)) (oddP x))
    change addA (addA (addA t1 t2) (addA t3 t4)) (addA (addA t5 t6) (addA t7 t8)) =
           addA (addA (addA t1 t7) (addA t3 t5)) (addA (addA t6 t4) (addA t8 t2))
    rw [rm_add4 hMod (addA t1 t2) (addA t3 t4) (addA t5 t6) (addA t7 t8),
        rm_add4 hMod t1 t2 t5 t6, rm_add4 hMod t3 t4 t7 t8,
        rm_add4 hMod (addA t1 t5) (addA t2 t6) (addA t3 t7) (addA t4 t8),
        rm_add4 hMod t1 t5 t3 t7, rm_add4 hMod t2 t6 t4 t8,
        rm_add4 hMod t1 t7 t3 t5, rm_add4 hMod t6 t4 t8 t2,
        hMod.2.1 t5 t7, hMod.2.1 (addA t2 t4) (addA t6 t8), hMod.2.1 t2 t4]
  have hOpOneL : ∀ x, mulOp oA x = x := by
    intro x
    simp only [mulOp, dgOpMul, hOnePar.1, hOnePar.2, hOneR, alg_mul_zeroR hR hAlg,
               rm_neg_zero hMod, rm_add_zero hMod]
    exact hSplit x
  have hOpOneR : ∀ x, mulOp x oA = x := by
    intro x
    simp only [mulOp, dgOpMul, hOnePar.1, hOnePar.2, hOneL, alg_mul_zeroL hR hAlg,
               rm_neg_zero hMod, rm_add_zero hMod]
    exact hSplit x
  have hOpInvol : ∀ x y, dgOpMul addA negA mulOp evenP oddP x y = mulA x y := by
    intro x y
    simp only [dgOpMul, mulOp, (hProjIdem _).1, (hProjIdem _).2, hOdEv, hOdOd,
               alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg, rm_neg_zero hMod,
               rm_neg_neg hMod, rm_add_zero hMod, hMod.2.2.1]
    rw [← (hBil.1 (evenP x)).1, ← (hBil.1 (oddP x)).1, hSplit y, ← (hBil.2 y).1, hSplit x]
  have hOpLeibP : ∀ x y,
      dA (mulOp x y) =
        addA (mulOp (dA x) y) (addA (mulOp (evenP x) (dA y)) (negA (mulOp (oddP x) (dA y)))) := by
    intro x y
    have hL : dA (mulOp x y) =
      addA (addA (addA (mulA (dA (evenP y)) (evenP x)) (mulA (evenP y) (dA (evenP x))))
                 (addA (mulA (dA (oddP y)) (evenP x)) (negA (mulA (oddP y) (dA (evenP x))))))
           (addA (addA (mulA (dA (evenP y)) (oddP x)) (mulA (evenP y) (dA (oddP x))))
                 (addA (negA (mulA (dA (oddP y)) (oddP x))) (mulA (oddP y) (dA (oddP x))))) := by
      simp only [mulOp, dgOpMul, hdLin.1, lin_map_neg hR hMod hMod hdLin, hLeibP,
                 (hProjIdem _).1, (hProjIdem _).2, hOdEv, hOdOd,
                 alg_mul_zeroL hR hAlg, rm_neg_zero hMod, rm_add_zero hMod, hMod.2.2.1,
                 rm_neg_add hMod, rm_neg_neg hMod]
    have hR' : addA (mulOp (dA x) y)
                    (addA (mulOp (evenP x) (dA y)) (negA (mulOp (oddP x) (dA y)))) =
      addA (addA (addA (mulA (evenP y) (dA (oddP x))) (mulA (oddP y) (dA (oddP x))))
                 (addA (mulA (evenP y) (dA (evenP x))) (negA (mulA (oddP y) (dA (evenP x))))))
           (addA (addA (mulA (dA (oddP y)) (evenP x)) (mulA (dA (evenP y)) (evenP x)))
                 (addA (negA (mulA (dA (oddP y)) (oddP x))) (mulA (dA (evenP y)) (oddP x)))) := by
      simp only [mulOp, dgOpMul, (hdPar _).1, (hdPar _).2, (hProjIdem _).1, (hProjIdem _).2,
                 hOdEv, hOdOd, alg_mul_zeroR hR hAlg,
                 rm_neg_zero hMod, rm_add_zero hMod, hMod.2.2.1, rm_neg_add hMod, rm_neg_neg hMod]
    rw [hL, hR']
    let a1 := mulA (dA (evenP y)) (evenP x)
    let a2 := mulA (evenP y) (dA (evenP x))
    let a3 := mulA (dA (oddP y)) (evenP x)
    let a4 := negA (mulA (oddP y) (dA (evenP x)))
    let a5 := mulA (dA (evenP y)) (oddP x)
    let a6 := mulA (evenP y) (dA (oddP x))
    let a7 := negA (mulA (dA (oddP y)) (oddP x))
    let a8 := mulA (oddP y) (dA (oddP x))
    change addA (addA (addA a1 a2) (addA a3 a4)) (addA (addA a5 a6) (addA a7 a8)) =
           addA (addA (addA a6 a8) (addA a2 a4)) (addA (addA a3 a1) (addA a7 a5))
    rw [rm_add4 hMod a1 a2 a3 a4, rm_add4 hMod a5 a6 a7 a8,
        rm_add4 hMod (addA a1 a3) (addA a2 a4) (addA a5 a7) (addA a6 a8),
        hMod.2.1 (addA (addA a1 a3) (addA a5 a7)),
        hMod.2.1 (addA a2 a4) (addA a6 a8),
        hMod.2.1 a1 a3, hMod.2.1 a5 a7]
  have hOpLeibH : ∀ m x y, isHomog m x →
      dA (mulOp x y) = addA (mulOp (dA x) y) (smulA (koszulSign o negR m 1) (mulOp x (dA y))) := by
    intro m x y hx
    rw [hOpLeibP x y, koszulSign_eval hR hMod m 1]
    rcases Nat.mod_two_eq_zero_or_one m.natAbs with hm0 | hm1
    · rcases hHEv m x hx hm0 with ⟨hx0, hx1⟩
      simp only [hm0, hx0, hx1, lin_map_zero hR hMod hMod (hOpBil.2 _), rm_neg_zero hMod,
                 rm_add_zero hMod]
      rfl
    · rcases hHOd m x hx hm1 with ⟨hx0, hx1⟩
      simp only [hm1, hx0, hx1, lin_map_zero hR hMod hMod (hOpBil.2 _), hMod.2.2.1]
      rfl
  have hOpHomogMul : ∀ m n x y, isHomog m x → isHomog n y → isHomog (m + n) (mulOp x y) := by
    intro m n x y hx hy
    rw [hOpHomog m n x y hx hy, Int.add_comm]
    exact hHsmul (n + m) _ _ (hHmul n m y x hy hx)
  have hDG_op : IsDGAlgebra R o addR negR mulR A zA oA addA negA smulA mulOp dA isHomog evenP oddP :=
    ⟨⟨hMod, hOpBil, hOpAssoc, hOpOneL, hOpOneR⟩,
     hdLin, hd2, hHz, hHadd, hHsmul, hH1, hHd, hOpHomogMul, hOpLeibH,
     hEvLin, hOdLin, hSplit, hProjIdem, hHEv, hHOd, hOpParOp, hdPar, hOpLeibP⟩
  have hEnvOne : ∀ x, envAct oA oA x = x := by
    intro x
    simp only [envAct, dgEnvAct, hOnePar.1, hOnePar.2, hOneL, hOneR,
               alg_mul_zeroR hR hAlg, rm_neg_zero hMod, rm_add_zero hMod, hSplit x]
  have hEnvHomog : ∀ q r a b x, isHomog q b → isHomog r x →
      envAct a b x = smulA (koszulSign o negR q r) (mulA a (mulA x b)) := by
    intro q r a b x hb hx
    rw [koszulSign_eval hR hMod q r]
    simp only [envAct, dgEnvAct]
    rcases Nat.mod_two_eq_zero_or_one q.natAbs with hq0 | hq1 <;>
    rcases Nat.mod_two_eq_zero_or_one r.natAbs with hr0 | hr1
    · rcases hHEv q b hb hq0 with ⟨hb0, hb1⟩
      rcases hHEv r x hx hr0 with ⟨hx0, hx1⟩
      simp only [hq0, hr0, hb0, hb1, hx0, hx1, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg,
                 rm_neg_zero hMod, rm_add_zero hMod]
      rfl
    · rcases hHEv q b hb hq0 with ⟨hb0, hb1⟩
      rcases hHOd r x hx hr1 with ⟨hx0, hx1⟩
      simp only [hq0, hr1, hb0, hb1, hx0, hx1, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg,
                 rm_neg_zero hMod, hMod.2.2.1, rm_add_zero hMod]
      rfl
    · rcases hHOd q b hb hq1 with ⟨hb0, hb1⟩
      rcases hHEv r x hx hr0 with ⟨hx0, hx1⟩
      simp only [hq1, hr0, hb0, hb1, hx0, hx1, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg,
                 rm_neg_zero hMod, hMod.2.2.1, rm_add_zero hMod]
      rfl
    · rcases hHOd q b hb hq1 with ⟨hb0, hb1⟩
      rcases hHOd r x hx hr1 with ⟨hx0, hx1⟩
      simp only [hq1, hr1, hb0, hb1, hx0, hx1, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg,
                 hMod.2.2.1, alg_mul_negR hR hAlg]
      rfl
  have hNeg1Sq : mulR (negR o) (negR o) = o := by
    rw [show mulR (negR o) (negR o) = negR (negR o) from rm_neg_one_smul hR (cr_isRModule hR) (negR o),
        cr_neg_neg hR]
  have hEnvAssoc : ∀ p1 q1 p2 q2 r a1 b1 a2 b2 x,
      isHomog p1 a1 → isHomog q1 b1 → isHomog p2 a2 → isHomog q2 b2 → isHomog r x →
      envAct a1 b1 (envAct a2 b2 x) =
        smulA (koszulSign o negR q1 p2) (envAct (mulA a1 a2) (mulOp b1 b2) x) := by
    intro p1 q1 p2 q2 r a1 b1 a2 b2 x _ hb1 ha2 hb2 hx
    have h2 : isHomog (p2 + (r + q2)) (mulA a2 (mulA x b2)) :=
      hHmul p2 (r + q2) a2 (mulA x b2) ha2 (hHmul r q2 x b2 hx hb2)
    rw [hEnvHomog q2 r a2 b2 x hb2 hx]
    have hsmulEnv : ∀ c u, envAct a1 b1 (smulA c u) = smulA c (envAct a1 b1 u) := fun c u => by
      have hSmulNeg : ∀ w : A, smulA c (negA w) = negA (smulA c w) := fun w =>
        lin_map_neg hR hMod hMod ⟨hMod.2.2.2.2.1 c, fun d v => by
          rw [← hMod.2.2.2.2.2.2.1, hR.2.2.2.2.2.1 c d, hMod.2.2.2.2.2.2.1]⟩ w
      simp only [envAct, dgEnvAct, hEvLin.2, hOdLin.2, (hBil.2 _).2,
                 ← hSmulNeg, ← hMod.2.2.2.2.1, (hBil.1 a1).2]
    rw [hsmulEnv, hEnvHomog q1 (p2 + (r + q2)) a1 b1 _ hb1 h2,
        hEnvHomog (q1 + q2) r (mulA a1 a2) (mulOp b1 b2) x (hOpHomogMul q1 q2 b1 b2 hb1 hb2) hx,
        hOpHomog q1 q2 b1 b2 hb1 hb2, (hBil.1 _).2, (hBil.1 _).2,
        ← hMod.2.2.2.2.2.2.1, ← hMod.2.2.2.2.2.2.1, ← hMod.2.2.2.2.2.2.1]
    have hProd : mulA a1 (mulA (mulA a2 (mulA x b2)) b1) =
        mulA (mulA a1 a2) (mulA x (mulA b2 b1)) := by
      simp only [hAssoc]
    rw [hProd]
    have hSignEq :
        mulR (koszulSign o negR q2 r) (koszulSign o negR q1 (p2 + (r + q2))) =
        mulR (mulR (koszulSign o negR q1 p2) (koszulSign o negR (q1 + q2) r))
             (koszulSign o negR q1 q2) := by
      have hAdd2 : ∀ u v : Int, (u + v).natAbs % 2 = (u.natAbs % 2 + v.natAbs % 2) % 2 :=
        fun u v => by rw [int_natAbs_add_mod2, Nat.add_mod]
      simp only [koszulSign, hAdd2]
      rcases Nat.mod_two_eq_zero_or_one q1.natAbs with hq1 | hq1 <;>
      rcases Nat.mod_two_eq_zero_or_one p2.natAbs with hp2 | hp2 <;>
      rcases Nat.mod_two_eq_zero_or_one q2.natAbs with hq2 | hq2 <;>
      rcases Nat.mod_two_eq_zero_or_one r.natAbs with hr | hr <;>
      simp [hq1, hp2, hq2, hr, hR.2.2.2.2.2.2.1, cr_mul_one hR, hNeg1Sq]
    rw [hSignEq]
  have hEnvLeib : ∀ p q r a b x,
      isHomog p a → isHomog q b → isHomog r x →
      dA (envAct a b x) =
        addA (addA (envAct (dA a) b x)
                   (smulA (koszulSign o negR p 1) (envAct a (dA b) x)))
             (smulA (koszulSign o negR (p + q) 1) (envAct a b (dA x))) := by
    intro p q r a b x ha hb hx
    rw [hEnvHomog q r a b x hb hx, hdLin.2, hLeibH p a (mulA x b) ha,
        hLeibH r x b hx, (hBil.1 a).1, (hBil.1 a).2, hMod.2.2.2.2.1,
        hEnvHomog q r (dA a) b x hb hx,
        hEnvHomog (q + 1) r a (dA b) x (hHd q b hb) hx,
        hEnvHomog q (r + 1) a b (dA x) hb (hHd r x hx),
        ← hMod.2.2.2.2.2.2.1, ← hMod.2.2.2.2.2.2.1, ← hMod.2.2.2.2.2.2.1,
        hMod.2.2.2.2.1, ← hMod.2.2.2.2.2.2.1, hMod.1,
        hMod.2.1 (smulA (mulR (koszulSign o negR q r) (koszulSign o negR p 1)) (mulA a (mulA (dA x) b)))]
    have hAdd2 : ∀ u v : Int, (u + v).natAbs % 2 = (u.natAbs % 2 + v.natAbs % 2) % 2 :=
      fun u v => by rw [int_natAbs_add_mod2, Nat.add_mod]
    have hS1 :
        mulR (mulR (koszulSign o negR q r) (koszulSign o negR p 1)) (koszulSign o negR r 1) =
        mulR (koszulSign o negR p 1) (koszulSign o negR (q + 1) r) := by
      simp only [koszulSign, hAdd2]
      rcases Nat.mod_two_eq_zero_or_one p.natAbs with hp | hp <;>
      rcases Nat.mod_two_eq_zero_or_one q.natAbs with hq | hq <;>
      rcases Nat.mod_two_eq_zero_or_one r.natAbs with hr | hr <;>
      simp [hp, hq, hr, hR.2.2.2.2.2.2.1, cr_mul_one hR, hNeg1Sq]
    have hS2 :
        mulR (koszulSign o negR q r) (koszulSign o negR p 1) =
        mulR (koszulSign o negR (p + q) 1) (koszulSign o negR q (r + 1)) := by
      simp only [koszulSign, hAdd2]
      rcases Nat.mod_two_eq_zero_or_one p.natAbs with hp | hp <;>
      rcases Nat.mod_two_eq_zero_or_one q.natAbs with hq | hq <;>
      rcases Nat.mod_two_eq_zero_or_one r.natAbs with hr | hr <;>
      simp [hp, hq, hr, hR.2.2.2.2.2.2.1, cr_mul_one hR, hNeg1Sq]
    rw [hS1, hS2]
  exact ⟨hDG_op, hOpInvol, hOpHomog, hEnvOne, hEnvAssoc, hEnvLeib⟩

-- ============================================================================
-- Section 3: Part 2 — Properness (Dual Basis) & Smoothness (Separability)
-- ============================================================================

private theorem part2_proper_and_smooth_dualizability :
    ∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
      (A : Type) (zA oA : A) (addA : A → A → A) (negA : A → A)
      (smulA : R → A → A) (mulA : A → A → A),
      IsCommRing R z o addR negR mulR →
      IsRAlgebra R o addR mulR A zA oA addA negA smulA mulA →
      (∀ (basis : List (A × (A → R))),
        HasFiniteDualBasis zA addA smulA addR mulR basis →
        (∀ (alpha : A → R), IsRLinear addA smulA addR mulR alpha →
          ∀ x : A, listSum z addR (basis.map (fun p => mulR (alpha p.1) (p.2 x))) = alpha x) ∧
        (∀ (M : Type) (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M),
          IsRModule R o addR mulR M zM addM negM smulM →
          ∀ (f : A → M), IsRLinear addA smulA addM smulM f →
            ∀ x : A, listSum zM addM (basis.map (fun p => smulM (p.2 x) (f p.1))) = f x)) ∧
      (∀ (sep : List (A × A)),
        HasSeparabilityIdempotent o addR mulR zA oA addA smulA mulA sep →
        ∀ (M : Type) (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
          (lAct : A → M → M) (rAct : M → A → M) (D : A → M),
          IsABimodule o addR mulR oA addA smulA mulA zM addM negM smulM lAct rAct →
          IsDerivation addA smulA mulA addM smulM lAct rAct D →
          ∃ m : M, ∀ a : A, D a = addM (lAct a m) (negM (rAct m a))) := by
  intro R z o addR negR mulR A zA oA addA negA smulA mulA hR hAlg
  have hModA := hAlg.1
  constructor
  · intro basis hBasis
    constructor
    · intro alpha hAlpha x
      have h1 := congrArg alpha (hBasis.2 x)
      rw [listSum_map_linear hR hModA (cr_isRModule hR) hAlpha basis
            (fun p => smulA (p.2 x) p.1)] at h1
      have hmap : ∀ l : List (A × (A → R)),
          l.map (fun p => alpha (smulA (p.2 x) p.1)) =
          l.map (fun p => mulR (alpha p.1) (p.2 x)) := by
        intro l
        induction l with
        | nil => rfl
        | cons p tl ih =>
          rw [List.map_cons, List.map_cons, hAlpha.2, hR.2.2.2.2.2.1 (p.2 x) (alpha p.1), ih]
      rw [hmap basis] at h1
      exact h1
    · intro M zM addM negM smulM hModM f hf x
      have h1 := congrArg f (hBasis.2 x)
      rw [listSum_map_linear hR hModA hModM hf basis (fun p => smulA (p.2 x) p.1)] at h1
      have hmap : ∀ l : List (A × (A → R)),
          l.map (fun p => f (smulA (p.2 x) p.1)) =
          l.map (fun p => smulM (p.2 x) (f p.1)) := by
        intro l
        induction l with
        | nil => rfl
        | cons p tl ih => rw [List.map_cons, List.map_cons, hf.2, ih]
      rw [hmap basis] at h1
      exact h1
  · intro sep hSep M zM addM negM smulM lAct rAct D hBim hDer
    rcases hBim with ⟨hModM, hlBil, hrBil, hlMul, hlOne, _, _, hlrComm⟩
    let m0 : M := listSum zM addM (sep.map (fun p => lAct p.1 (D p.2)))
    refine ⟨m0, ?_⟩
    intro a
    let B : A → A → M := fun u v => lAct u (D v)
    have hB : IsRBilinear addA smulA addA smulA addM smulM B := by
      refine ⟨fun u => ⟨fun v1 v2 => by simp only [B, hDer.1.1, (hlBil.1 u).1],
                         fun c v => by simp only [B, hDer.1.2, (hlBil.1 u).2]⟩,
              fun v => ⟨fun u1 u2 => by simp only [B, (hlBil.2 (D v)).1],
                         fun c u => by simp only [B, (hlBil.2 (D v)).2]⟩⟩
    have hEq := hSep.2 M zM addM negM smulM B hModM hB a
    have hLHS : listSum zM addM (sep.map (fun p => B (mulA a p.1) p.2)) = lAct a m0 := by
      simp only [m0]
      rw [listSum_map_linear hR hModM hModM (hlBil.1 a) sep (fun p => lAct p.1 (D p.2))]
      congr 1
      have hmap : ∀ l : List (A × A),
          l.map (fun p => B (mulA a p.1) p.2) =
          l.map (fun p => lAct a (lAct p.1 (D p.2))) := by
        intro l
        induction l with
        | nil => rfl
        | cons p tl ih => rw [List.map_cons, List.map_cons, ih]; simp only [B, hlMul]
      exact hmap sep
    have hRHS : listSum zM addM (sep.map (fun p => B p.1 (mulA p.2 a))) =
        addM (D a) (rAct m0 a) := by
      have hStep : ∀ l : List (A × A),
          l.map (fun p => B p.1 (mulA p.2 a)) =
          l.map (fun p => addM (lAct (mulA p.1 p.2) (D a)) (rAct (lAct p.1 (D p.2)) a)) := by
        intro l
        induction l with
        | nil => rfl
        | cons p tl ih =>
          rw [List.map_cons, List.map_cons, ih]
          simp only [B, hDer.2, (hlBil.1 p.1).1, hlMul, hlrComm]
      rw [hStep sep, listSum_map_add hModM]
      have hFirst : listSum zM addM (sep.map (fun p => lAct (mulA p.1 p.2) (D a))) = D a := by
        have hlin := listSum_map_linear hR hModA hModM (hlBil.2 (D a)) sep (fun p => mulA p.1 p.2)
        rw [hSep.1, hlOne] at hlin
        exact hlin.symm
      have hSecond : listSum zM addM (sep.map (fun p => rAct (lAct p.1 (D p.2)) a)) = rAct m0 a := by
        exact (listSum_map_linear hR hModM hModM (hrBil.2 a) sep (fun p => lAct p.1 (D p.2))).symm
      rw [hFirst, hSecond]
    rw [hLHS, hRHS] at hEq
    have hSub := congrArg (fun t => addM t (negM (rAct m0 a))) hEq
    rw [hModM.1, rm_add_neg hModM, rm_add_zero hModM] at hSub
    exact hSub.symm

-- ============================================================================
-- Section 4: Part 3 — Exact Trichotomy (M_n(R), R[eps]/(eps^2), R[x])
-- ============================================================================

private def matUnit {R : Type} (z o : R) {n : Nat} (p q : Fin n) : Mat R n :=
  fun i j => if i.1 == p.1 && j.1 == q.1 then o else z

private theorem deg0_isDGAlgebra {R A : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} {zA oA : A} {addA : A → A → A} {negA : A → A}
    {smulA : R → A → A} {mulA : A → A → A}
    (hR : IsCommRing R z o addR negR mulR)
    (hAlg : IsRAlgebra R o addR mulR A zA oA addA negA smulA mulA) :
    IsDGAlgebra R o addR negR mulR A zA oA addA negA smulA mulA
      (fun _ => zA) (fun k x => k = 0 ∨ x = zA) id (fun _ => zA) := by
  have hMod := hAlg.1
  have hZeroLin : IsRLinear addA smulA addA smulA (fun _ => zA) :=
    ⟨fun _ _ => (hMod.2.2.1 zA).symm, fun a _ => by
      apply rm_add_left_cancel hMod (u := smulA a zA)
      rw [← hMod.2.2.2.2.1, hMod.2.2.1, rm_add_zero hMod]⟩
  refine ⟨hAlg, hZeroLin, fun _ => rfl, fun _ => Or.inr rfl, ?_, ?_, Or.inl rfl,
          fun _ _ _ => Or.inr rfl, ?_, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
          hZeroLin, fun x => rm_add_zero hMod x, fun _ => ⟨rfl, rfl⟩,
          fun _ _ _ _ => ⟨rfl, rfl⟩, ?_, ?_, fun _ => ⟨rfl, rfl⟩, ?_⟩
  · intro n x y hx hy
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (hMod.2.2.1 _)
  · intro n a x hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (lin_map_zero hR hMod hMod ⟨hMod.2.2.2.2.1 a, fun b w => by
        rw [← hMod.2.2.2.2.2.2.1, hR.2.2.2.2.2.1 a b, hMod.2.2.2.2.2.2.1]⟩)
  · intro m n x y hx hy
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (alg_mul_zeroR hR hAlg x)
    · exact Or.inr (alg_mul_zeroL hR hAlg y)
  · intro m x y _
    rw [alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg, hMod.2.2.1]
    exact (lin_map_zero hR hMod hMod ⟨hMod.2.2.2.2.1 _, fun b w => by
      rw [← hMod.2.2.2.2.2.2.1, hR.2.2.2.2.2.1 _ b, hMod.2.2.2.2.2.2.1]⟩).symm
  · intro n x hx hn1
    rcases hx with rfl | rfl
    · exact nomatch hn1
    · exact ⟨rfl, rfl⟩
  · intro x y
    constructor
    · simp only [id, alg_mul_zeroL hR hAlg, rm_add_zero hMod]
    · simp only [id, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg, hMod.2.2.1]
  · intro x y
    simp only [id, alg_mul_zeroL hR hAlg, alg_mul_zeroR hR hAlg, rm_neg_zero hMod, hMod.2.2.1]

private theorem mat_isRAlgebra {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (n : Nat) :
    IsRAlgebra R o addR mulR (Mat R n) (matZero z n) (matOne z o n)
      (matAdd addR) (matNeg negR) (matSmul mulR) (matMul z addR mulR) := by
  have hModR := cr_isRModule hR
  have hModMat : IsRModule R o addR mulR (Mat R n) (matZero z n)
      (matAdd addR) (matNeg negR) (matSmul mulR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B C; funext i j; exact hR.1 _ _ _
    · intro A B; funext i j; exact hR.2.1 _ _
    · intro A; funext i j; exact hR.2.2.1 _
    · intro A; funext i j; exact hR.2.2.2.1 _
    · intro a A B; funext i j; exact hR.2.2.2.2.2.2.2 _ _ _
    · intro a b A; funext i j; exact cr_add_mul hR _ _ _
    · intro a b A; funext i j; exact hR.2.2.2.2.1 _ _ _
    · intro A; funext i j; exact hR.2.2.2.2.2.2.1 _
  have hMulLinL : ∀ c : R, IsRLinear addR mulR addR mulR (fun r => mulR c r) := fun c =>
    ⟨hR.2.2.2.2.2.2.2 c, fun a r => cr_mul_left_comm hR c a r⟩
  have hMulLinR : ∀ c : R, IsRLinear addR mulR addR mulR (fun r => mulR r c) := fun c =>
    ⟨fun a b => cr_add_mul hR a b c, fun a r => hR.2.2.2.2.1 a r c⟩
  refine ⟨hModMat, ⟨fun A => ⟨?_, ?_⟩, fun B => ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · intro B C; funext i j
    simp only [matMul, matAdd]
    rw [← finSum_add hModR]
    exact finSum_congr (fun k => hR.2.2.2.2.2.2.2 _ _ _)
  · intro c B; funext i j
    simp only [matMul, matSmul]
    rw [finSum_linear hR hModR hModR (hMulLinL c)]
    exact finSum_congr (fun k => cr_mul_left_comm hR (A i k) c (B k j))
  · intro A C; funext i j
    simp only [matMul, matAdd]
    rw [← finSum_add hModR]
    exact finSum_congr (fun k => cr_add_mul hR _ _ _)
  · intro c A; funext i j
    simp only [matMul, matSmul]
    rw [finSum_linear hR hModR hModR (hMulLinL c)]
    exact finSum_congr (fun k => hR.2.2.2.2.1 c (A i k) (B k j))
  · intro A B C; funext i j
    simp only [matMul]
    have hL : finSum z addR (fun k => mulR (finSum z addR (fun r => mulR (A i r) (B r k))) (C k j)) =
              finSum z addR (fun k => finSum z addR (fun r => mulR (A i r) (mulR (B r k) (C k j)))) :=
      finSum_congr (fun k => by
        rw [finSum_linear hR hModR hModR (hMulLinR (C k j))]
        exact finSum_congr (fun r => hR.2.2.2.2.1 _ _ _))
    have hR' : finSum z addR (fun r => mulR (A i r) (finSum z addR (fun k => mulR (B r k) (C k j)))) =
               finSum z addR (fun r => finSum z addR (fun k => mulR (A i r) (mulR (B r k) (C k j)))) :=
      finSum_congr (fun r => finSum_linear hR hModR hModR (hMulLinL (A i r)) _)
    rw [hL, hR', finSum_comm hModR]
  · intro A; funext i j
    simp only [matMul, matOne]
    have h1 : finSum z addR (fun k => mulR (if (i.1 == k.1) = true then o else z) (A k j)) =
              finSum z addR (fun k => if (k.1 == i.1) = true then A k j else z) :=
      finSum_congr (fun k => by
        rcases Decidable.em (k.1 = i.1) with h | h
        · rw [h]; simp only [beq_self_eq_true, ite_true, hR.2.2.2.2.2.2.1]
        · have h1 : (i.1 == k.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => h e.symm
          have h2 : (k.1 == i.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact h
          simp only [h1, h2, Bool.false_eq_true, ite_false, cr_zero_mul hR])
    rw [h1, finSum_single hModR i (fun k => A k j)]
  · intro A; funext i j
    simp only [matMul, matOne]
    have h1 : finSum z addR (fun k => mulR (A i k) (if (k.1 == j.1) = true then o else z)) =
              finSum z addR (fun k => if (k.1 == j.1) = true then A i k else z) :=
      finSum_congr (fun k => by
        rcases Decidable.em (k.1 = j.1) with h | h
        · rw [h]; simp only [beq_self_eq_true, ite_true, cr_mul_one hR]
        · have h2 : (k.1 == j.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact h
          simp only [h2, Bool.false_eq_true, ite_false, cr_mul_zero hR])
    rw [h1, finSum_single hModR j (fun k => A i k)]

private theorem mat_eval_finSum {R : Type} {z : R} {addR : R → R → R} {n : Nat} :
    ∀ {m : Nat} (F : Fin m → Mat R n) (i j : Fin n),
      finSum (matZero z n) (matAdd addR) F i j = finSum z addR (fun k => F k i j)
  | 0, _, _, _ => rfl
  | k + 1, F, i, j => by
    simp only [finSum, matAdd]
    exact congrArg (addR (F ⟨0, Nat.zero_lt_succ k⟩ i j))
      (mat_eval_finSum (fun r => F ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩) i j)

private theorem mat_proper_and_smooth {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (n : Nat) (hn : 0 < n) :
    (∃ basis : List (Mat R n × (Mat R n → R)),
      HasFiniteDualBasis (matZero z n) (matAdd addR) (matSmul mulR) addR mulR basis) ∧
    (∃ sep : List (Mat R n × Mat R n),
      HasSeparabilityIdempotent o addR mulR (matZero z n) (matOne z o n) (matAdd addR)
        (matSmul mulR) (matMul z addR mulR) sep) := by
  have hModR := cr_isRModule hR
  have hAlg := mat_isRAlgebra hR n
  have hModMat := hAlg.1
  constructor
  · -- Properness: explicit n^2 dual basis
    let basis : List (Mat R n × (Mat R n → R)) :=
      (finList n).flatMap (fun p => (finList n).map (fun q => (matUnit z o p q, fun M => M p q)))
    refine ⟨basis, ?_, ?_⟩
    · intro p hp
      simp only [basis, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨r, _, q, _, rfl⟩
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · intro M
      simp only [basis, listSum_flatMap hModMat, List.map_map, Function.comp_def, listSum_finList]
      funext i j
      rw [mat_eval_finSum]
      have hInner : ∀ p : Fin n,
          finSum (matZero z n) (matAdd addR) (fun q => matSmul mulR (M p q) (matUnit z o p q)) i j =
          if p.1 == i.1 then M p j else z := by
        intro p
        rw [mat_eval_finSum]
        rcases Decidable.em (p.1 = i.1) with hp | hp
        · have hpeq : p = i := Fin.ext hp
          subst hpeq
          simp only [beq_self_eq_true, ite_true]
          have hc : finSum z addR (fun q => matSmul mulR (M p q) (matUnit z o p q) p j) =
                    finSum z addR (fun q => if (q.1 == j.1) = true then M p q else z) :=
            finSum_congr (fun q => by
              simp only [matSmul, matUnit, beq_self_eq_true, Bool.true_and]
              rcases Decidable.em (q.1 = j.1) with hq | hq
              · rw [hq]; simp only [beq_self_eq_true, ite_true, cr_mul_one hR]
              · have h1 : (j.1 == q.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hq e.symm
                have h2 : (q.1 == j.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hq
                simp only [h1, h2, Bool.false_eq_true, ite_false, cr_mul_zero hR])
          rw [hc, finSum_single hModR j (fun q => M p q)]
        · have h1 : (p.1 == i.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hp
          have h2 : (i.1 == p.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hp e.symm
          simp only [h1, Bool.false_eq_true, ite_false]
          have hc : finSum z addR (fun q => matSmul mulR (M p q) (matUnit z o p q) i j) =
                    finSum z addR (fun _ : Fin n => z) :=
            finSum_congr (fun q => by
              simp only [matSmul, matUnit, h2, Bool.false_and, Bool.false_eq_true, ite_false, cr_mul_zero hR])
          rw [hc, finSum_zero hModR]
      rw [finSum_congr hInner, finSum_single hModR i (fun p => M p j)]
  · -- Smoothness: explicit separability idempotent sum_j E_{j, k0} tensor E_{k0, j}
    let k0 : Fin n := ⟨0, hn⟩
    let sep : List (Mat R n × Mat R n) :=
      (finList n).map (fun j => (matUnit z o j k0, matUnit z o k0 j))
    refine ⟨sep, ?_, ?_⟩
    · simp only [sep, List.map_map, Function.comp_def, listSum_finList]
      funext i l
      rw [mat_eval_finSum]
      have hEntry : ∀ j : Fin n,
          matMul z addR mulR (matUnit z o j k0) (matUnit z o k0 j) i l =
          if j.1 == i.1 then (if i.1 == l.1 then o else z) else z := by
        intro j
        simp only [matMul, matUnit]
        have h1 : finSum z addR (fun r => mulR (if (i.1 == j.1 && r.1 == k0.1) = true then o else z)
                                                (if (r.1 == k0.1 && l.1 == j.1) = true then o else z)) =
                  finSum z addR (fun r => if (r.1 == k0.1) = true then
                    (if (j.1 == i.1) = true then (if (i.1 == l.1) = true then o else z) else z) else z) :=
          finSum_congr (fun r : Fin n => by
            rcases Decidable.em (r.1 = k0.1) with hr | hr
            · rw [hr]
              simp only [beq_self_eq_true, Bool.and_true, Bool.true_and, ite_true]
              rcases Decidable.em (j.1 = i.1) with hj | hj
              · rw [hj]
                simp only [beq_self_eq_true, ite_true]
                rcases Decidable.em (i.1 = l.1) with hl | hl
                · rw [hl]; simp only [beq_self_eq_true, ite_true, hR.2.2.2.2.2.2.1]
                · have hl1 : (l.1 == i.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hl e.symm
                  have hl2 : (i.1 == l.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hl
                  simp only [hl1, hl2, Bool.false_eq_true, ite_false, cr_mul_zero hR]
              · have hj1 : (i.1 == j.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hj e.symm
                have hj2 : (j.1 == i.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hj
                simp only [hj1, hj2, Bool.false_eq_true, ite_false, cr_zero_mul hR]
            · have hr1 : (r.1 == k0.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hr
              simp only [hr1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, cr_zero_mul hR])
        rw [h1, finSum_single hModR k0]
      rw [finSum_congr hEntry, finSum_single hModR i (fun _ => if i.1 == l.1 then o else z)]
      rfl
    · intro M zM addM negM smulM B hModM hB A
      simp only [sep, List.map_map, Function.comp_def, listSum_finList]
      have hLeftMul : ∀ j : Fin n,
          matMul z addR mulR A (matUnit z o j k0) =
          finSum (matZero z n) (matAdd addR) (fun p => matSmul mulR (A p j) (matUnit z o p k0)) := by
        intro j; funext i l
        rw [mat_eval_finSum]
        simp only [matMul, matSmul, matUnit]
        rcases Decidable.em (l.1 = k0.1) with hl | hl
        · rw [hl]
          simp only [beq_self_eq_true, Bool.and_true]
          have hL : finSum z addR (fun r => mulR (A i r) (if (r.1 == j.1) = true then o else z)) =
                    finSum z addR (fun r => if (r.1 == j.1) = true then A i r else z) :=
            finSum_congr (fun r => by
              rcases Decidable.em (r.1 = j.1) with hr | hr
              · rw [hr]; simp only [beq_self_eq_true, ite_true, cr_mul_one hR]
              · have h1 : (r.1 == j.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hr
                simp only [h1, Bool.false_eq_true, ite_false, cr_mul_zero hR])
          have hR' : finSum z addR (fun p => mulR (A p j) (if (i.1 == p.1) = true then o else z)) =
                     finSum z addR (fun p => if (p.1 == i.1) = true then A p j else z) :=
            finSum_congr (fun p => by
              rcases Decidable.em (p.1 = i.1) with hp | hp
              · rw [hp]; simp only [beq_self_eq_true, ite_true, cr_mul_one hR]
              · have h1 : (i.1 == p.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hp e.symm
                have h2 : (p.1 == i.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hp
                simp only [h1, h2, Bool.false_eq_true, ite_false, cr_mul_zero hR])
          rw [hL, finSum_single hModR j (fun r => A i r), hR', finSum_single hModR i (fun p => A p j)]
        · have hl1 : (l.1 == k0.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hl
          simp only [hl1, Bool.and_false, Bool.false_eq_true, ite_false, cr_mul_zero hR]
      have hRightMul : ∀ p : Fin n,
          matMul z addR mulR (matUnit z o k0 p) A =
          finSum (matZero z n) (matAdd addR) (fun j => matSmul mulR (A p j) (matUnit z o k0 j)) := by
        intro p; funext i l
        rw [mat_eval_finSum]
        simp only [matMul, matSmul, matUnit]
        rcases Decidable.em (i.1 = k0.1) with hi | hi
        · rw [hi]
          simp only [beq_self_eq_true, Bool.true_and]
          have hL : finSum z addR (fun r => mulR (if (r.1 == p.1) = true then o else z) (A r l)) =
                    finSum z addR (fun r => if (r.1 == p.1) = true then A r l else z) :=
            finSum_congr (fun r => by
              rcases Decidable.em (r.1 = p.1) with hr | hr
              · rw [hr]; simp only [beq_self_eq_true, ite_true, hR.2.2.2.2.2.2.1]
              · have h1 : (r.1 == p.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hr
                simp only [h1, Bool.false_eq_true, ite_false, cr_zero_mul hR])
          have hR' : finSum z addR (fun j => mulR (A p j) (if (l.1 == j.1) = true then o else z)) =
                     finSum z addR (fun j => if (j.1 == l.1) = true then A p j else z) :=
            finSum_congr (fun j => by
              rcases Decidable.em (j.1 = l.1) with hj | hj
              · rw [hj]; simp only [beq_self_eq_true, ite_true, cr_mul_one hR]
              · have h1 : (l.1 == j.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hj e.symm
                have h2 : (j.1 == l.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hj
                simp only [h1, h2, Bool.false_eq_true, ite_false, cr_mul_zero hR])
          rw [hL, finSum_single hModR p (fun r => A r l), hR', finSum_single hModR l (fun j => A p j)]
        · have hi1 : (i.1 == k0.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hi
          simp only [hi1, Bool.false_and, Bool.false_eq_true, ite_false, cr_zero_mul hR, cr_mul_zero hR]
      have hLHS : finSum zM addM (fun j => B (matMul z addR mulR A (matUnit z o j k0)) (matUnit z o k0 j)) =
                  finSum zM addM (fun j => finSum zM addM (fun p => smulM (A p j) (B (matUnit z o p k0) (matUnit z o k0 j)))) :=
        finSum_congr (fun j => by
          rw [hLeftMul j, finSum_linear hR hModMat hModM (hB.2 (matUnit z o k0 j))]
          exact finSum_congr (fun p => (hB.2 (matUnit z o k0 j)).2 (A p j) (matUnit z o p k0)))
      have hRHS : finSum zM addM (fun p => B (matUnit z o p k0) (matMul z addR mulR (matUnit z o k0 p) A)) =
                  finSum zM addM (fun p => finSum zM addM (fun j => smulM (A p j) (B (matUnit z o p k0) (matUnit z o k0 j)))) :=
        finSum_congr (fun p => by
          rw [hRightMul p, finSum_linear hR hModMat hModM (hB.1 (matUnit z o p k0))]
          exact finSum_congr (fun j => (hB.1 (matUnit z o p k0)).2 (A p j) (matUnit z o k0 j)))
      rw [hLHS, hRHS, finSum_comm hModM]

private theorem dualNum_trichotomy {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (h10 : o ≠ z) :
    IsDGAlgebra R o addR negR mulR (DualNum R) (dnZero z) (dnOne z o)
      (dnAdd addR) (dnNeg negR) (dnSmul mulR) (dnMul addR mulR)
      (fun _ => dnZero z) (fun k u => k = 0 ∨ u = dnZero z) id (fun _ => dnZero z) ∧
    (∃ basis : List (DualNum R × (DualNum R → R)),
      HasFiniteDualBasis (dnZero z) (dnAdd addR) (dnSmul mulR) addR mulR basis) ∧
    (∀ sep : List (DualNum R × DualNum R),
      ¬ HasSeparabilityIdempotent o addR mulR (dnZero z) (dnOne z o) (dnAdd addR)
          (dnSmul mulR) (dnMul addR mulR) sep) := by
  have hAlg : IsRAlgebra R o addR mulR (DualNum R) (dnZero z) (dnOne z o)
      (dnAdd addR) (dnNeg negR) (dnSmul mulR) (dnMul addR mulR) := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨fun u => ⟨?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
    · intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; exact Prod.ext (hR.1 _ _ _) (hR.1 _ _ _)
    · intro ⟨a1, a2⟩ ⟨b1, b2⟩; exact Prod.ext (hR.2.1 _ _) (hR.2.1 _ _)
    · intro ⟨a1, a2⟩; exact Prod.ext (hR.2.2.1 _) (hR.2.2.1 _)
    · intro ⟨a1, a2⟩; exact Prod.ext (hR.2.2.2.1 _) (hR.2.2.2.1 _)
    · intro c ⟨a1, a2⟩ ⟨b1, b2⟩; exact Prod.ext (hR.2.2.2.2.2.2.2 _ _ _) (hR.2.2.2.2.2.2.2 _ _ _)
    · intro a b ⟨c1, c2⟩; exact Prod.ext (cr_add_mul hR _ _ _) (cr_add_mul hR _ _ _)
    · intro a b ⟨c1, c2⟩; exact Prod.ext (hR.2.2.2.2.1 _ _ _) (hR.2.2.2.2.1 _ _ _)
    · intro ⟨a1, a2⟩; exact Prod.ext (hR.2.2.2.2.2.2.1 _) (hR.2.2.2.2.2.2.1 _)
    · intro ⟨b1, b2⟩ ⟨c1, c2⟩
      refine Prod.ext (hR.2.2.2.2.2.2.2 _ _ _) ?_
      simp only [dnMul, dnAdd, hR.2.2.2.2.2.2.2]
      exact cr_add4 hR _ _ _ _
    · intro c ⟨b1, b2⟩
      refine Prod.ext (cr_mul_left_comm hR _ _ _) ?_
      simp only [dnMul, dnSmul, hR.2.2.2.2.2.2.2, cr_mul_left_comm hR _ c]
    · intro ⟨a1, a2⟩ ⟨b1, b2⟩
      refine Prod.ext (cr_add_mul hR _ _ _) ?_
      simp only [dnMul, dnAdd, cr_add_mul hR]
      exact cr_add4 hR _ _ _ _
    · intro c ⟨a1, a2⟩
      refine Prod.ext (hR.2.2.2.2.1 _ _ _) ?_
      simp only [dnMul, dnSmul, hR.2.2.2.2.2.2.2, hR.2.2.2.2.1]
    · intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
      refine Prod.ext (hR.2.2.2.2.1 _ _ _) ?_
      simp only [dnMul, hR.2.2.2.2.2.2.2, cr_add_mul hR, hR.2.2.2.2.1, hR.1]
    · intro ⟨a1, a2⟩
      simp only [dnMul, dnOne, hR.2.2.2.2.2.2.1, cr_zero_mul hR, cr_add_zero hR]; rfl
    · intro ⟨a1, a2⟩
      simp only [dnMul, dnOne, cr_mul_one hR, cr_mul_zero hR, hR.2.2.1]; rfl
  refine ⟨deg0_isDGAlgebra hR hAlg, ?_, ?_⟩
  · -- Proper: explicit 2-element dual basis {(1,0), (0,1)}
    refine ⟨[((o, z), Prod.fst), ((z, o), Prod.snd)], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · intro ⟨a, b⟩
      simp only [List.map, listSum, dnSmul, dnAdd, dnZero, cr_mul_one hR, cr_mul_zero hR,
                 hR.2.2.1, cr_add_zero hR]; rfl
  · -- NOT Smooth: evaluate universal bilinear condition on B((a,b),(c,d)) = a * d at eps = (0, 1)
    intro sep hSep
    let B : DualNum R → DualNum R → R := fun u v => mulR u.1 v.2
    have hB : IsRBilinear (dnAdd addR) (dnSmul mulR) (dnAdd addR) (dnSmul mulR) addR mulR B :=
      ⟨fun u => ⟨fun v1 v2 => hR.2.2.2.2.2.2.2 u.1 v1.2 v2.2,
                 fun c v => cr_mul_left_comm hR u.1 c v.2⟩,
       fun v => ⟨fun u1 u2 => cr_add_mul hR u1.1 u2.1 v.2,
                 fun c u => hR.2.2.2.2.1 c u.1 v.2⟩⟩
    have hEq := hSep.2 R z addR negR mulR B (cr_isRModule hR) hB (z, o)
    have hLHS : ∀ l : List (DualNum R × DualNum R),
        listSum z addR (l.map (fun p => B (dnMul addR mulR (z, o) p.1) p.2)) = z := by
      intro l
      induction l with
      | nil => rfl
      | cons p tl ih =>
        rw [List.map_cons, listSum, ih]
        simp only [B, dnMul, cr_zero_mul hR, hR.2.2.1]
    have hRHS : ∀ l : List (DualNum R × DualNum R),
        listSum z addR (l.map (fun p => B p.1 (dnMul addR mulR p.2 (z, o)))) =
        (listSum (dnZero z) (dnAdd addR) (l.map (fun p => dnMul addR mulR p.1 p.2))).1 := by
      intro l
      induction l with
      | nil => rfl
      | cons p tl ih =>
        rw [List.map_cons, List.map_cons, listSum, listSum, ih]
        simp only [B, dnMul, dnAdd, cr_mul_one hR, cr_mul_zero hR, cr_add_zero hR]
    rw [hLHS sep, hRHS sep, hSep.1] at hEq
    exact h10 hEq.symm

-- ============================================================================
-- Section 4c: Polynomials R[x] — Exact 2-Term Free Resolution & Non-Properness
-- ============================================================================

private theorem natSum_zero {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (f : Nat → R) :
    ∀ k : Nat, (∀ r, r ≤ k → f r = z) → natSum z addR f k = z
  | 0, hf => hf 0 (Nat.le_refl 0)
  | k + 1, hf => by
    simp only [natSum, natSum_zero hR f k (fun r hr => hf r (Nat.le_succ_of_le hr)),
               hf (k + 1) (Nat.le_refl _), hR.2.2.1]

private theorem natSum_split_head {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (f : Nat → R) :
    ∀ k : Nat, natSum z addR f (k + 1) = addR (f 0) (natSum z addR (fun r => f (r + 1)) k)
  | 0 => rfl
  | k + 1 => by
    rw [natSum, natSum_split_head hR f k, hR.1]
    rfl

private theorem biPoly_exact_resolution {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) :
    (∀ (P : BiPoly R z),
      (∀ i j, biMulXSubYFn z addR negR P.1 i j = z) → ∀ i j, P.1 i j = z) ∧
    (∀ (P : BiPoly R z) (k : Nat),
      biDiagCoeff z addR (biMulXSubYFn z addR negR P.1) k = z) ∧
    (∀ (Q : BiPoly R z),
      (∀ k : Nat, biDiagCoeff z addR Q.1 k = z) →
      ∃ P : BiPoly R z, ∀ i j : Nat, biMulXSubYFn z addR negR P.1 i j = Q.1 i j) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of ·(x - y)
    intro P hZero i
    induction i with
    | zero =>
      intro j
      have h := hZero 0 (j + 1)
      simp only [biMulXSubYFn] at h
      have h2 := congrArg negR h
      rw [cr_neg_neg hR, cr_neg_zero hR] at h2
      exact h2
    | succ i ih =>
      intro j
      have h := hZero (i + 1) (j + 1)
      simp only [biMulXSubYFn, ih (j + 1), hR.2.2.1] at h
      have h2 := congrArg negR h
      rw [cr_neg_neg hR, cr_neg_zero hR] at h2
      exact h2
  · -- Composition mu ∘ (·(x - y)) = 0
    intro P k
    cases k with
    | zero => rfl
    | succ k =>
      have hTel : ∀ m, m ≤ k →
          natSum z addR (fun r => biMulXSubYFn z addR negR P.1 r (k + 1 - r)) m =
          negR (P.1 m (k - m)) := by
        intro m
        induction m with
        | zero =>
          intro _
          simp only [natSum, Nat.sub_zero, biMulXSubYFn]
        | succ m ih =>
          intro hm
          simp only [natSum, ih (Nat.le_of_succ_le hm)]
          have hSub : k + 1 - (m + 1) = k - m := by omega
          have hSub2 : k - m = (k - (m + 1)) + 1 := by omega
          rw [hSub, hSub2]
          simp only [biMulXSubYFn]
          rw [← hR.1, hR.2.2.2.1, hR.2.2.1]
      rw [biDiagCoeff, natSum, hTel k (Nat.le_refl k), Nat.sub_self, Nat.sub_self]
      simp only [biMulXSubYFn, hR.2.2.2.1]
  · -- Exactness ker(mu) = im(·(x - y))
    intro Q hDiag
    rcases Q.2 with ⟨D, hD⟩
    let Pfn : Nat → Nat → R := fun i j => natSum z addR (fun r => Q.1 (i + 1 + r) (j - r)) j
    have hPbound : ∀ i j, D < i + j → Pfn i j = z := by
      intro i j hij
      apply natSum_zero hR
      intro r hr
      apply hD
      omega
    refine ⟨⟨Pfn, ⟨D, hPbound⟩⟩, ?_⟩
    intro i j
    cases i with
    | zero =>
      cases j with
      | zero =>
        have h0 := hDiag 0
        simp only [biDiagCoeff, natSum, Nat.sub_zero] at h0
        exact h0.symm
      | succ j =>
        have hj := hDiag (j + 1)
        simp only [biDiagCoeff] at hj
        rw [natSum_split_head hR _ j] at hj
        have hEqSum : natSum z addR (fun r => Q.1 (r + 1) (j + 1 - (r + 1))) j = Pfn 0 j := by
          simp only [Pfn]
          congr 1
          funext r
          have h1 : r + 1 = 0 + 1 + r := by omega
          have h2 : j + 1 - (r + 1) = j - r := by omega
          rw [h2, h1]
        rw [Nat.sub_zero, hEqSum] at hj
        simp only [biMulXSubYFn]
        apply cr_add_left_cancel hR (a := Pfn 0 j)
        rw [cr_add_neg hR, hR.2.1, hj]
    | succ i =>
      cases j with
      | zero =>
        simp only [biMulXSubYFn, Pfn, natSum, Nat.sub_zero, Nat.add_zero]
      | succ j =>
        simp only [biMulXSubYFn, Pfn]
        rw [natSum_split_head hR (fun r => Q.1 (i + 1 + r) (j + 1 - r)) j]
        have hShift : natSum z addR (fun r => Q.1 (i + 1 + (r + 1)) (j + 1 - (r + 1))) j =
                      natSum z addR (fun r => Q.1 (i + 1 + 1 + r) (j - r)) j := by
          congr 1
          funext r
          have h1 : i + 1 + (r + 1) = i + 1 + 1 + r := by omega
          have h2 : j + 1 - (r + 1) = j - r := by omega
          rw [h1, h2]
        rw [Nat.add_zero, Nat.sub_zero, hShift, hR.1, cr_add_neg hR, cr_add_zero hR]

private theorem polyCoeff_add {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (p q : List R) (n : Nat) :
    polyCoeff z (polyAddList addR p q) n = addR (polyCoeff z p n) (polyCoeff z q n) := by
  induction p generalizing q n with
  | nil => simp only [polyAddList, polyCoeff, hR.2.2.1]
  | cons a p' ih =>
    cases q with
    | nil => simp only [polyAddList, polyCoeff, cr_add_zero hR]
    | cons b q' =>
      cases n with
      | zero => rfl
      | succ k => exact ih q' k

private theorem polyCoeff_smul {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (c : R) (p : List R) (n : Nat) :
    polyCoeff z (polySmulList mulR c p) n = mulR c (polyCoeff z p n) := by
  induction p generalizing n with
  | nil => simp only [polySmulList, polyCoeff, cr_mul_zero hR]
  | cons a p' ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

private theorem polyCoeff_ge_len {R : Type} (z : R) (p : List R) :
    ∀ n : Nat, p.length ≤ n → polyCoeff z p n = z := by
  induction p with
  | nil => intro _ _; rfl
  | cons a p' ih =>
    intro n hn
    cases n with
    | zero => simp only [List.length] at hn; omega
    | succ k => exact ih k (Nat.le_of_succ_le_succ hn)

private def monomialList {R : Type} (z o : R) : Nat → List R
  | 0 => [o]
  | k + 1 => z :: monomialList z o k

private theorem polyCoeff_monomial {R : Type} (z o : R) :
    ∀ k : Nat, polyCoeff z (monomialList z o k) k = o
  | 0 => rfl
  | k + 1 => polyCoeff_monomial z o k

private theorem poly_not_proper {R : Type} {z o : R} {addR : R → R → R} {negR : R → R}
    {mulR : R → R → R} (hR : IsCommRing R z o addR negR mulR) (h10 : o ≠ z)
    (addP : Poly R z → Poly R z → Poly R z) (smulP : R → Poly R z → Poly R z)
    (hAdd : ∀ p q, addP (Quot.mk (PolyRel z) p) (Quot.mk (PolyRel z) q) =
      Quot.mk (PolyRel z) (polyAddList addR p q))
    (hSmul : ∀ a p, smulP a (Quot.mk (PolyRel z) p) =
      Quot.mk (PolyRel z) (polySmulList mulR a p))
    (basis : List (Poly R z × (Poly R z → R))) :
    ¬ HasFiniteDualBasis (Quot.mk (PolyRel z) []) addP smulP addR mulR basis := by
  intro hBasis
  let evalC : Nat → Poly R z → R := fun n =>
    Quot.lift (fun l => polyCoeff z l n) (fun _ _ hr => hr n)
  have hEvalAdd : ∀ n u v, evalC n (addP u v) = addR (evalC n u) (evalC n v) := by
    intro n u v
    induction u using Quot.ind with | _ p =>
    induction v using Quot.ind with | _ q =>
    rw [hAdd]
    exact polyCoeff_add hR p q n
  have hEvalSmul : ∀ n a u, evalC n (smulP a u) = mulR a (evalC n u) := by
    intro n a u
    induction u using Quot.ind with | _ p =>
    rw [hSmul]
    exact polyCoeff_smul hR a p n
  have hBound : ∀ bs : List (Poly R z × (Poly R z → R)),
      ∃ D : Nat, ∀ p ∈ bs, ∀ n, D ≤ n → evalC n p.1 = z := by
    intro bs
    induction bs with
    | nil => exact ⟨0, fun _ h => nomatch h⟩
    | cons hd tl ih =>
      rcases ih with ⟨D1, hD1⟩
      rcases hd with ⟨u, phi⟩
      induction u using Quot.ind with | _ l =>
      refine ⟨max D1 l.length, ?_⟩
      intro p hp n hn
      simp only [List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact polyCoeff_ge_len z l n (Nat.le_trans (Nat.le_max_right D1 l.length) hn)
      · exact hD1 p htl n (Nat.le_trans (Nat.le_max_left D1 l.length) hn)
  rcases hBound basis with ⟨D, hD⟩
  let xD : Poly R z := Quot.mk (PolyRel z) (monomialList z o D)
  have hEq := congrArg (evalC D) (hBasis.2 xD)
  have hZero : ∀ bs : List (Poly R z × (Poly R z → R)),
      (∀ p ∈ bs, evalC D p.1 = z) →
      evalC D (listSum (Quot.mk (PolyRel z) []) addP (bs.map (fun p => smulP (p.2 xD) p.1))) = z := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro hbs
      simp only [List.map_cons, listSum, hEvalAdd, hEvalSmul,
                 hbs hd List.mem_cons_self, cr_mul_zero hR,
                 ih (fun p hp => hbs p (List.mem_cons_of_mem _ hp)), hR.2.2.1]
  have h0 : evalC D xD = z := hEq.symm.trans (hZero basis (fun p hp => hD p hp D (Nat.le_refl D)))
  have hxD : evalC D xD = o := polyCoeff_monomial z o D
  exact h10 (hxD.symm.trans h0)

private theorem part3_smooth_proper_trichotomy :
    ∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R),
      IsCommRing R z o addR negR mulR → o ≠ z →
      (∀ (n : Nat), 0 < n →
        IsDGAlgebra R o addR negR mulR (Mat R n) (matZero z n) (matOne z o n)
          (matAdd addR) (matNeg negR) (matSmul mulR) (matMul z addR mulR)
          (fun _ => matZero z n) (fun k M => k = 0 ∨ M = matZero z n) id (fun _ => matZero z n) ∧
        (∃ basis : List (Mat R n × (Mat R n → R)),
          HasFiniteDualBasis (matZero z n) (matAdd addR) (matSmul mulR) addR mulR basis) ∧
        (∃ sep : List (Mat R n × Mat R n),
          HasSeparabilityIdempotent o addR mulR (matZero z n) (matOne z o n) (matAdd addR)
            (matSmul mulR) (matMul z addR mulR) sep)) ∧
      (IsDGAlgebra R o addR negR mulR (DualNum R) (dnZero z) (dnOne z o)
         (dnAdd addR) (dnNeg negR) (dnSmul mulR) (dnMul addR mulR)
         (fun _ => dnZero z) (fun k u => k = 0 ∨ u = dnZero z) id (fun _ => dnZero z) ∧
       (∃ basis : List (DualNum R × (DualNum R → R)),
         HasFiniteDualBasis (dnZero z) (dnAdd addR) (dnSmul mulR) addR mulR basis) ∧
       (∀ sep : List (DualNum R × DualNum R),
         ¬ HasSeparabilityIdempotent o addR mulR (dnZero z) (dnOne z o) (dnAdd addR)
             (dnSmul mulR) (dnMul addR mulR) sep)) ∧
      ((∀ (P : BiPoly R z),
          (∀ i j, biMulXSubYFn z addR negR P.1 i j = z) → ∀ i j, P.1 i j = z) ∧
       (∀ (P : BiPoly R z) (k : Nat),
          biDiagCoeff z addR (biMulXSubYFn z addR negR P.1) k = z) ∧
       (∀ (Q : BiPoly R z),
          (∀ k : Nat, biDiagCoeff z addR Q.1 k = z) →
          ∃ P : BiPoly R z, ∀ i j : Nat, biMulXSubYFn z addR negR P.1 i j = Q.1 i j) ∧
       (∀ (addP : Poly R z → Poly R z → Poly R z) (smulP : R → Poly R z → Poly R z),
          (∀ p q, addP (Quot.mk (PolyRel z) p) (Quot.mk (PolyRel z) q) =
            Quot.mk (PolyRel z) (polyAddList addR p q)) →
          (∀ a p, smulP a (Quot.mk (PolyRel z) p) =
            Quot.mk (PolyRel z) (polySmulList mulR a p)) →
          ∀ (basis : List (Poly R z × (Poly R z → R))),
            ¬ HasFiniteDualBasis (Quot.mk (PolyRel z) []) addP smulP addR mulR basis)) := by
  intro R z o addR negR mulR hR h10
  refine ⟨?_, dualNum_trichotomy hR h10, ?_⟩
  · intro n hn
    rcases mat_proper_and_smooth hR n hn with ⟨hProp, hSmooth⟩
    exact ⟨deg0_isDGAlgebra hR (mat_isRAlgebra hR n), hProp, hSmooth⟩
  · rcases biPoly_exact_resolution hR with ⟨hInj, hComp, hEx⟩
    exact ⟨hInj, hComp, hEx, poly_not_proper hR h10⟩

end OMA.S_mo_233006

theorem OMA.solution : type_of% @OMA.S_mo_233006.main :=
  ⟨OMA.S_mo_233006.part1_dg_opposite_and_morita_1dual,
   OMA.S_mo_233006.part2_proper_and_smooth_dualizability,
   OMA.S_mo_233006.part3_smooth_proper_trichotomy⟩
