import OMAStatements.S_mo_229100

private lemma my_sub_zero {K : Type} [CommRing K] (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private lemma my_eq_neg_of_add_eq_zero {K : Type} [CommRing K] {a b : K} (h : a + b = 0) : b = -a := by
  calc b = 0 + b := (zero_add b).symm
    _ = (-a + a) + b := by rw [neg_add_cancel]
    _ = -a + (a + b) := add_assoc (-a) a b
    _ = -a + 0 := by rw [h]
    _ = -a := add_zero (-a)

private lemma my_neg_add {K : Type} [CommRing K] (a b : K) : -(a + b) = -a + -b := by
  symm
  apply my_eq_neg_of_add_eq_zero
  rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), add_neg_cancel, add_zero, add_neg_cancel]

private lemma my_sub_eq_zero {K : Type} [CommRing K] {a b : K} (h : a - b = 0) : a = b := by
  rw [sub_eq_add_neg] at h
  calc a = a + 0 := (add_zero a).symm
    _ = a + (-b + b) := by rw [neg_add_cancel]
    _ = (a + -b) + b := (add_assoc a (-b) b).symm
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

private lemma my_neg_eq_zero {K : Type} [CommRing K] {a : K} (h : -a = 0) : a = 0 := by
  calc a = -(-a) := (neg_neg a).symm
    _ = -0 := congrArg Neg.neg h
    _ = 0 := neg_zero

private lemma foldl_add_shift {α K : Type} [CommRing K] (l : List α) (f : α → K) (init : K) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => rw [List.foldl_nil, List.foldl_nil, add_zero]
  | cons x t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x), add_assoc]

private lemma foldl_add_distrib {α K : Type} [CommRing K] (l : List α) (f g : α → K) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp only [List.foldl_nil, add_zero]
  | cons x t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift t (fun y => f y + g y) (f x + g x), ih,
        foldl_add_shift t f (f x), foldl_add_shift t g (g x)]
    rw [add_assoc (f x), ← add_assoc (g x), add_comm (g x), add_assoc, ← add_assoc (f x)]

private lemma foldl_sub_distrib {α K : Type} [CommRing K] (l : List α) (f g : α → K) :
    l.foldl (fun acc x => acc + (f x - g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 - l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rw [List.foldl_nil, List.foldl_nil, List.foldl_nil, my_sub_zero]
  | cons x t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift t (fun y => f y - g y) (f x - g x), ih,
        foldl_add_shift t f (f x), foldl_add_shift t g (g x)]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, my_neg_add,
        add_assoc (f x), ← add_assoc (-g x), add_comm (-g x), add_assoc, ← add_assoc (f x)]

private lemma foldl_mul_left {α K : Type} [CommRing K] (c : K) (l : List α) (f : α → K) :
    c * l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + c * f x) 0 := by
  induction l with
  | nil => simp only [List.foldl_nil, mul_zero]
  | cons x t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift t f (f x), mul_add, ih, foldl_add_shift t (fun y => c * f y) (c * f x)]

private lemma foldl_swap {α β K : Type} [CommRing K] (l₁ : List α) (l₂ : List β) (f : α → β → K) :
    l₁.foldl (fun acc x => acc + l₂.foldl (fun acc' y => acc' + f x y) 0) 0 =
      l₂.foldl (fun acc' y => acc' + l₁.foldl (fun acc x => acc + f x y) 0) 0 := by
  induction l₁ with
  | nil =>
    rw [List.foldl_nil]
    induction l₂ with
    | nil => rfl
    | cons y t₂ ih₂ =>
      rw [List.foldl_cons, List.foldl_nil, add_zero]
      exact ih₂
  | cons x t₁ ih₁ =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift t₁, ih₁]
    have hstep : ∀ (y : β), f x y + t₁.foldl (fun acc a => acc + f a y) 0 =
        t₁.foldl (fun acc a => acc + f a y) (f x y) :=
      fun y => (foldl_add_shift t₁ (fun a => f a y) (f x y)).symm
    rw [← foldl_add_distrib l₂ (fun y => f x y) (fun y => t₁.foldl (fun acc a => acc + f a y) 0)]
    congr 1; funext acc y; rw [hstep y]

private lemma foldl_zero_of {α K : Type} [CommRing K] (l : List α) (f : α → K)
    (h : ∀ x ∈ l, f x = 0) : l.foldl (fun acc x => acc + f x) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [h x (List.mem_cons_self ..), add_zero]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma foldl_single_ite {α K : Type} [CommRing K] [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (a : α) (ha : a ∈ l) (f : α → K) :
    l.foldl (fun acc x => acc + if x = a then f x else 0) 0 = f a := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons] at ha
    rcases ha with rfl | hat
    · rw [if_pos rfl, zero_add, foldl_add_shift]
      have hz : t.foldl (fun acc y => acc + if y = a then f y else 0) 0 = 0 :=
        foldl_zero_of t _ (fun y hy => if_neg (fun (h : y = a) => hnd.1 (h ▸ hy)))
      rw [hz, add_zero]
    · have hne : x ≠ a := fun h => hnd.1 (h ▸ hat)
      rw [if_neg hne, add_zero]
      exact ih hnd.2 hat

theorem OMA.solution : type_of% @OMA.S_mo_229100.main := by
  refine ⟨?_, ?_⟩
  · -- ========================================================================
    -- (1) Exact Koszul dual relations R_A^⊥ for rational normal curve C_d
    -- ========================================================================
    intro K _ d b sumPairs sumDiag InRA InRAperp IsHankelSpan
    constructor
    · -- InRAperp → IsHankelSpan
      intro hperp
      have hconst : ∀ i₁ j₁ i₂ j₂ : Fin (d + 1), i₁.1 + j₁.1 = i₂.1 + j₂.1 → b i₁ j₁ = b i₂ j₂ := by
        intro i₁ j₁ i₂ j₂ hsum
        let e : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → K :=
          fun p q i j => if i = p then (if j = q then 1 else 0) else 0
        let a : Fin (d + 1) → Fin (d + 1) → K := fun i j => e i₁ j₁ i j - e i₂ j₂ i j
        have hdiag_e : ∀ (p q : Fin (d + 1)) (s : Nat),
            sumDiag (e p q) s = if p.1 + q.1 = s then 1 else 0 := by
          intro p q s
          dsimp only [sumDiag, e]
          have hinner : ∀ i : Fin (d + 1),
              (List.finRange (d + 1)).foldl
                (fun acc' j => acc' + if i.1 + j.1 = s then (if i = p then (if j = q then (1 : K) else 0) else 0) else 0) 0 =
              if i = p then (if p.1 + q.1 = s then 1 else 0) else 0 := by
            intro i
            by_cases hip : i = p
            · subst hip
              rw [if_pos rfl]
              have hcongr : (List.finRange (d + 1)).foldl
                  (fun acc' j => acc' + if i.1 + j.1 = s then (if i = i then (if j = q then (1 : K) else 0) else 0) else 0) 0 =
                (List.finRange (d + 1)).foldl
                  (fun acc' j => acc' + if j = q then (if i.1 + j.1 = s then (1 : K) else 0) else 0) 0 := by
                congr 1; funext acc' j
                by_cases hjq : j = q
                · subst hjq; simp only [ite_true]
                · simp only [if_neg hjq, ite_self]
              rw [hcongr]
              exact foldl_single_ite (List.finRange (d + 1)) (List.nodup_finRange (d + 1)) q (List.mem_finRange q)
                (fun j => if i.1 + j.1 = s then (1 : K) else 0)
            · rw [if_neg hip]
              exact foldl_zero_of (List.finRange (d + 1)) _ (fun j _ => by simp only [if_neg hip, ite_self])
          have houter : (List.finRange (d + 1)).foldl
              (fun acc i => acc + (List.finRange (d + 1)).foldl
                (fun acc' j => acc' + if i.1 + j.1 = s then (if i = p then (if j = q then (1 : K) else 0) else 0) else 0) 0) 0 =
            (List.finRange (d + 1)).foldl
              (fun acc i => acc + if i = p then (if p.1 + q.1 = s then (1 : K) else 0) else 0) 0 := by
            congr 1; funext acc i; rw [hinner i]
          rw [houter]
          exact foldl_single_ite (List.finRange (d + 1)) (List.nodup_finRange (d + 1)) p (List.mem_finRange p)
            (fun _ => if p.1 + q.1 = s then (1 : K) else 0)
        have ha_in : InRA a := by
          intro s
          dsimp only [sumDiag, a]
          have hsub_inner : ∀ i : Fin (d + 1),
              (List.finRange (d + 1)).foldl
                (fun acc' j => acc' + if i.1 + j.1 = s then e i₁ j₁ i j - e i₂ j₂ i j else 0) 0 =
              (List.finRange (d + 1)).foldl (fun acc' j => acc' + if i.1 + j.1 = s then e i₁ j₁ i j else 0) 0 -
              (List.finRange (d + 1)).foldl (fun acc' j => acc' + if i.1 + j.1 = s then e i₂ j₂ i j else 0) 0 := by
            intro i
            rw [← foldl_sub_distrib]
            congr 1; funext acc' j
            by_cases h : i.1 + j.1 = s
            · rw [if_pos h, if_pos h, if_pos h]
            · rw [if_neg h, if_neg h, if_neg h, my_sub_zero]
          have hsub_outer : (List.finRange (d + 1)).foldl
              (fun acc i => acc + (List.finRange (d + 1)).foldl
                (fun acc' j => acc' + if i.1 + j.1 = s then e i₁ j₁ i j - e i₂ j₂ i j else 0) 0) 0 =
            sumDiag (e i₁ j₁) s - sumDiag (e i₂ j₂) s := by
            dsimp only [sumDiag]
            rw [← foldl_sub_distrib]
            congr 1; funext acc i; rw [hsub_inner i]
          rw [hsub_outer, hdiag_e i₁ j₁ s, hdiag_e i₂ j₂ s, hsum, sub_self]
        have hpair_e : ∀ (p q : Fin (d + 1)), sumPairs (fun i j => b i j * e p q i j) = b p q := by
          intro p q
          dsimp only [sumPairs, e]
          have hinner : ∀ i : Fin (d + 1),
              (List.finRange (d + 1)).foldl
                (fun acc' j => acc' + b i j * (if i = p then (if j = q then (1 : K) else 0) else 0)) 0 =
              if i = p then b i q else 0 := by
            intro i
            by_cases hip : i = p
            · subst hip
              rw [if_pos rfl]
              have hcongr : (List.finRange (d + 1)).foldl
                  (fun acc' j => acc' + b i j * (if i = i then (if j = q then (1 : K) else 0) else 0)) 0 =
                (List.finRange (d + 1)).foldl (fun acc' j => acc' + if j = q then b i j else 0) 0 := by
                congr 1; funext acc' j
                by_cases hjq : j = q
                · subst hjq; simp only [ite_true, mul_one]
                · simp only [ite_true, if_neg hjq, mul_zero]
              rw [hcongr]
              exact foldl_single_ite (List.finRange (d + 1)) (List.nodup_finRange (d + 1)) q (List.mem_finRange q)
                (fun j => b i j)
            · rw [if_neg hip]
              exact foldl_zero_of (List.finRange (d + 1)) _ (fun j _ => by simp only [if_neg hip, mul_zero])
          have houter : (List.finRange (d + 1)).foldl
              (fun acc i => acc + (List.finRange (d + 1)).foldl
                (fun acc' j => acc' + b i j * (if i = p then (if j = q then (1 : K) else 0) else 0)) 0) 0 =
            (List.finRange (d + 1)).foldl (fun acc i => acc + if i = p then b i q else 0) 0 := by
            congr 1; funext acc i; rw [hinner i]
          rw [houter]
          exact foldl_single_ite (List.finRange (d + 1)) (List.nodup_finRange (d + 1)) p (List.mem_finRange p)
            (fun i => b i q)
        have hpair_a := hperp a ha_in
        have hpair_sub : sumPairs (fun i j => b i j * a i j) =
            sumPairs (fun i j => b i j * e i₁ j₁ i j) - sumPairs (fun i j => b i j * e i₂ j₂ i j) := by
          dsimp only [sumPairs, a]
          rw [← foldl_sub_distrib]
          congr 1; funext acc i; congr 1
          rw [← foldl_sub_distrib]
          congr 1; funext acc' j; congr 1
          rw [mul_sub]
        rw [hpair_sub, hpair_e i₁ j₁, hpair_e i₂ j₂] at hpair_a
        exact my_sub_eq_zero hpair_a
      refine ⟨fun s =>
        if h1 : s ≤ d then b ⟨s, Nat.lt_succ_of_le h1⟩ ⟨0, Nat.zero_lt_succ d⟩
        else if h2 : s ≤ 2 * d then b ⟨d, Nat.lt_succ_self d⟩ ⟨s - d, by omega⟩
        else 0, ?_⟩
      intro i j
      dsimp only
      by_cases h1 : i.1 + j.1 ≤ d
      · rw [dif_pos h1]
        exact hconst i j ⟨i.1 + j.1, Nat.lt_succ_of_le h1⟩ ⟨0, Nat.zero_lt_succ d⟩ (by simp)
      · have h2 : i.1 + j.1 ≤ 2 * d := by omega
        rw [dif_neg h1, dif_pos h2]
        exact hconst i j ⟨d, Nat.lt_succ_self d⟩ ⟨i.1 + j.1 - d, by omega⟩ (by dsimp; omega)
    · -- IsHankelSpan → InRAperp
      rintro ⟨c, hc⟩ a ha
      have htot : (List.range (2 * d + 1)).foldl (fun acc s => acc + c s * sumDiag a s) 0 = 0 :=
        foldl_zero_of (List.range (2 * d + 1)) _ (fun s _ => by rw [ha s, mul_zero])
      have hswap : (List.range (2 * d + 1)).foldl (fun acc s => acc + c s * sumDiag a s) 0 =
          sumPairs (fun i j => b i j * a i j) := by
        have hstep1 : (List.range (2 * d + 1)).foldl (fun acc s => acc + c s * sumDiag a s) 0 =
            (List.range (2 * d + 1)).foldl (fun acc s => acc +
              (List.finRange (d + 1)).foldl (fun acc1 i => acc1 +
                (List.finRange (d + 1)).foldl (fun acc2 j =>
                  acc2 + (if i.1 + j.1 = s then c s * a i j else 0)) 0) 0) 0 := by
          congr 1; funext acc s
          dsimp only [sumDiag]
          rw [foldl_mul_left]
          congr 1; congr 1; funext acc1 i
          rw [foldl_mul_left]
          congr 1; congr 1; funext acc2 j
          by_cases h : i.1 + j.1 = s
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h, mul_zero]
        rw [hstep1, foldl_swap]
        dsimp only [sumPairs]
        congr 1; funext acc1 i; congr 1
        rw [foldl_swap]
        congr 1; funext acc2 j; congr 1
        have hmem : i.1 + j.1 ∈ List.range (2 * d + 1) := List.mem_range.mpr (by omega)
        have hcongr : (List.range (2 * d + 1)).foldl
            (fun acc s => acc + if i.1 + j.1 = s then c s * a i j else 0) 0 =
          (List.range (2 * d + 1)).foldl
            (fun acc s => acc + if s = i.1 + j.1 then c s * a i j else 0) 0 := by
          congr 1; funext acc s
          by_cases h : s = i.1 + j.1
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (Ne.symm h)]
        rw [hcongr, foldl_single_ite (List.range (2 * d + 1)) List.nodup_range (i.1 + j.1) hmem
          (fun s => c s * a i j), hc i j]
      rw [← hswap]
      exact htot
  · -- ========================================================================
    -- (2) Concrete graded matrix realization and exact center of A^! for C_2
    -- ========================================================================
    intro K _ Mat2 zeroM idM addM negM smulM mulM powM Y0 Y1 Y2 InB
    refine ⟨?_, ?_, ?_⟩
    · -- (2a) All five Koszul dual relations of C_2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [mulM, Y0, zeroM]
        simp only [mul_zero, zero_mul, add_zero]
      · dsimp only [addM, mulM, Y0, Y1, zeroM]
        simp only [mul_zero, add_zero, zero_add, mul_one, mul_neg, add_neg_cancel]
      · dsimp only [addM, mulM, Y0, Y1, Y2, zeroM]
        simp only [mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_neg, neg_zero,
          add_neg_cancel, neg_add_cancel]
      · dsimp only [addM, mulM, Y1, Y2, zeroM]
        simp only [mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_neg, neg_zero,
          neg_add_cancel]
      · dsimp only [mulM, Y2, zeroM]
        simp only [mul_zero, zero_mul, add_zero]
    · -- (2b) Y0, Y1, Y2 generate B_1 and B_{m+2}
      constructor
      · intro M hM
        dsimp only [InB] at hM
        have hd : M.2.2 = -M.1.1 := my_eq_neg_of_add_eq_zero hM
        refine ⟨M.1.1, -M.1.2, M.2.1, ?_⟩
        dsimp only [addM, smulM, Y0, Y1, Y2]
        simp only [mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_neg]
        exact Prod.ext rfl (Prod.ext rfl hd)
      · intro m M
        have hpow : ∀ k : Nat, powM Y1 k = ((1, 0), (0, if k % 2 = 0 then (1 : K) else -1)) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            change mulM (powM Y1 k) Y1 = _
            rw [ih]
            dsimp only [mulM, Y1]
            by_cases hk : k % 2 = 0
            · have hk1 : (k + 1) % 2 ≠ 0 := by omega
              rw [if_pos hk, if_neg hk1]
              simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]
            · have hk1 : (k + 1) % 2 = 0 := by omega
              rw [if_neg hk, if_pos hk1]
              simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]
        let sgn : K := if m % 2 = 0 then 1 else -1
        have hsgn : sgn * sgn = 1 := by
          dsimp only [sgn]
          by_cases hm : m % 2 = 0
          · rw [if_pos hm, mul_one]
          · rw [if_neg hm, neg_mul, mul_neg, neg_neg, mul_one]
        refine ⟨-M.1.1, -(M.1.2 * sgn), M.2.1, -(M.2.2 * sgn), ?_⟩
        rw [hpow m]
        change M = addM (addM (smulM (-M.1.1) (mulM (mulM Y2 Y0) ((1, 0), (0, sgn))))
                              (smulM (-(M.1.2 * sgn)) (mulM (mulM Y1 Y2) ((1, 0), (0, sgn)))))
                        (addM (smulM M.2.1 (mulM (mulM Y0 Y1) ((1, 0), (0, sgn))))
                              (smulM (-(M.2.2 * sgn)) (mulM (mulM Y0 Y2) ((1, 0), (0, sgn)))))
        dsimp only [addM, smulM, mulM, Y0, Y1, Y2]
        simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg, neg_zero,
          mul_assoc, hsgn]
        rfl
    · -- (2c) Exact center Z(B) ≅ K[u^2, u^3]
      dsimp only
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · dsimp only [mulM, Y1, idM]
        simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]
      · dsimp only [addM, negM, mulM, Y0, Y1, Y2, idM]
        simp only [mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_neg, neg_zero]
      · dsimp only [addM, negM, mulM, Y0, Y1, Y2]
        simp only [mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_neg, neg_zero]
      · intro h2tors n M hM
        have hcomm_iff : (mulM M Y0 = mulM Y0 M ∧ mulM M Y1 = mulM Y1 M ∧ mulM M Y2 = mulM Y2 M) ↔
            ∃ c : K, M = smulM c idM := by
          constructor
          · rintro ⟨h0, _, h2⟩
            dsimp only [mulM, Y0, Y2] at h0 h2
            simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul] at h0 h2
            have hb : M.1.2 = 0 := congrArg (fun X => X.1.1) h0
            have hda : M.2.2 = M.1.1 := congrArg (fun X => X.2.1) h0
            have hc0 : -M.2.1 = 0 := (congrArg (fun X => X.1.1) h2).symm
            have hc : M.2.1 = 0 := my_neg_eq_zero hc0
            refine ⟨M.1.1, ?_⟩
            dsimp only [smulM, idM]
            simp only [mul_one, mul_zero]
            exact Prod.ext (Prod.ext rfl hb) (Prod.ext hc hda)
          · rintro ⟨c, rfl⟩
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [mulM, smulM, idM, Y0]
              simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
            · dsimp only [mulM, smulM, idM, Y1]
              simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_zero]
            · dsimp only [mulM, smulM, idM, Y2]
              simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_zero]
        cases n with
        | zero => exact hcomm_iff
        | succ k =>
          cases k with
          | zero =>
            rw [hcomm_iff]
            constructor
            · rintro ⟨c, rfl⟩
              dsimp only [InB, smulM, idM] at hM
              simp only [mul_one] at hM
              have hc : c = 0 := h2tors c hM
              subst hc
              dsimp only [smulM, idM, zeroM]
              simp only [zero_mul]
            · rintro rfl
              refine ⟨0, ?_⟩
              dsimp only [smulM, idM, zeroM]
              simp only [zero_mul]
          | succ m => exact hcomm_iff
