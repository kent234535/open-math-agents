import OMAStatements.S_mo_409439

open OMA.S_mo_409439

/-! ### Section 1: List and `Fin` Sum Helpers -/

private theorem sumList_map_add {α : Type} (l : List α) (f g : α → Int) :
    sumList (l.map (fun x => f x + g x)) = sumList (l.map f) + sumList (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumList, ih]
    omega

private theorem sumList_map_sub {α : Type} (l : List α) (f g : α → Int) :
    sumList (l.map (fun x => f x - g x)) = sumList (l.map f) - sumList (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumList, ih]
    omega

private theorem sumList_map_congr {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) :
    sumList (l.map f) = sumList (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumList]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sumList_map_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumList (l1.map (fun x => sumList (l2.map (fun y => f x y)))) =
    sumList (l2.map (fun y => sumList (l1.map (fun x => f x y)))) := by
  induction l1 with
  | nil =>
    have hzero : ∀ l : List β, sumList (l.map (fun _ => (0 : Int))) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ ys ihy => simp only [List.map_cons, sumList, ihy]; rfl
    exact (hzero l2).symm
  | cons x xs ih =>
    simp only [List.map_cons, sumList, ih]
    exact (sumList_map_add l2 (fun y => f x y) (fun y => sumList (xs.map (fun x' => f x' y)))).symm

private theorem sumList_finRange_telescope :
    ∀ (m : Nat) (hm : 0 < m) (a b : Fin m → Int),
      (∀ (i : Nat) (hi : i + 1 < m), b ⟨i, Nat.lt_of_succ_lt hi⟩ = a ⟨i + 1, hi⟩) →
      sumList ((List.finRange m).map (fun i => b i - a i)) =
        b ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ - a ⟨0, hm⟩
  | 0, hm, _, _, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, a, b, _ => by
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons, sumList]
    change (b ⟨0, Nat.zero_lt_one⟩ - a ⟨0, Nat.zero_lt_one⟩) + 0 =
      b ⟨0, Nat.zero_lt_one⟩ - a ⟨0, Nat.zero_lt_one⟩
    omega
  | k + 2, _, a, b, hstep => by
    rw [List.finRange_succ, List.map_cons, List.map_map, sumList]
    have ih := sumList_finRange_telescope (k + 1) (Nat.zero_lt_succ k)
      (fun i => a i.succ) (fun i => b i.succ)
      (fun i hi => hstep (i + 1) (Nat.succ_lt_succ hi))
    have hcomp : ((fun i : Fin (k + 2) => b i - a i) ∘ Fin.succ) =
        (fun i : Fin (k + 1) => b i.succ - a i.succ) := rfl
    rw [hcomp, ih]
    have h0 : b ⟨0, Nat.zero_lt_succ (k + 1)⟩ = a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩ :=
      hstep 0 (Nat.succ_lt_succ (Nat.zero_lt_succ k))
    change (b ⟨0, Nat.zero_lt_succ (k + 1)⟩ - a ⟨0, Nat.zero_lt_succ (k + 1)⟩) +
      (b ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ - a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩) =
      b ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ - a ⟨0, Nat.zero_lt_succ (k + 1)⟩
    omega

/-! ### Section 2: Part 1 — General 1D Uncollared and Collared AP Complexes -/

private theorem uncollared_word_telescope {k : Nat} (S : Sub1D k) (f : Fin k × Bool → Int)
    (hf : IsC0Uncollared S f) :
    ∀ (w : List (Fin k)) (hw : w ≠ []),
      (∀ p ∈ adjPairs w, S.adj2 p.1 p.2 = true) →
      sumList (w.map (d0Uncollared f)) = f (listLast w hw, true) - f (listHead w hw, false)
  | [], hw, _ => absurd rfl hw
  | [a], _, _ => by
    simp only [List.map_cons, List.map_nil, sumList, d0Uncollared, listLast, listHead]
    omega
  | a :: b :: rest, _, hadj => by
    rw [List.map_cons, sumList]
    have ih := uncollared_word_telescope S f hf (b :: rest) (List.cons_ne_nil b rest)
      (fun p hp => hadj p (List.mem_cons_of_mem (a, b) hp))
    rw [ih]
    have hab : f (a, true) = f (b, false) :=
      hf a b (hadj (a, b) (List.mem_cons_self ..))
    simp only [d0Uncollared, listLast, listHead]
    omega

private theorem collared_word_telescope {k : Nat} (f : Fin k → Fin k → Int) :
    ∀ (l : Fin k) (w : List (Fin k)) (hw : w ≠ []) (r : Fin k),
      sumList ((collaredTriples l w r).map (fun t => d0Collared f t.1 t.2.1 t.2.2)) =
        f (listLast w hw) r - f l (listHead w hw)
  | _, [], hw, _ => absurd rfl hw
  | l, [a], _, r => by
    simp only [collaredTriples, List.cons_append, List.nil_append, adjTriples,
      List.map_cons, List.map_nil, sumList, d0Collared, listLast, listHead]
    omega
  | l, a :: b :: rest, _, r => by
    have hstep : collaredTriples l (a :: b :: rest) r =
        (l, a, b) :: collaredTriples a (b :: rest) r := rfl
    rw [hstep, List.map_cons, sumList]
    have ih := collared_word_telescope f a (b :: rest) (List.cons_ne_nil b rest) r
    rw [ih]
    simp only [d0Collared, listLast, listHead]
    omega

private theorem collaredTriples_map_mid {α β : Type} (g : α → β) :
    ∀ (l : α) (w : List α) (r : α),
      (collaredTriples l w r).map (fun t => g t.2.1) = w.map g
  | _, [], _ => rfl
  | _, [_], _ => rfl
  | l, a :: b :: rest, r => by
    have hstep : collaredTriples l (a :: b :: rest) r =
        (l, a, b) :: collaredTriples a (b :: rest) r := rfl
    rw [hstep, List.map_cons, List.map_cons, collaredTriples_map_mid g a (b :: rest) r]

private theorem part1_general_1d (k : Nat) (S : Sub1D k) :
    (∀ f : Fin k × Bool → Int, IsC0Uncollared S f →
      IsC0Uncollared S (gamma0Uncollared S f) ∧
      d0Uncollared (gamma0Uncollared S f) = gamma1Uncollared S (d0Uncollared f)) ∧
    (∀ (f : Fin k → Fin k → Int) (a b c : Fin k), S.adj3 a b c = true →
      d0Collared (gamma0Collared S f) a b c = gamma1Collared S (d0Collared f) a b c) ∧
    (∀ (f : Fin k × Bool → Int), IsC0Uncollared S f →
      (∀ a b c : Fin k, S.adj3 a b c = true →
        d0Collared (forget0 f) a b c = forget1 (d0Uncollared f) a b c) ∧
      (∀ a b : Fin k, S.adj2 a b = true →
        gamma0Collared S (forget0 f) a b = forget0 (gamma0Uncollared S f) a b)) ∧
    (∀ (g : Fin k → Int) (a b c : Fin k), S.adj3 a b c = true →
      gamma1Collared S (forget1 g) a b c = forget1 (gamma1Uncollared S g) a b c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    constructor
    · intro a b hab
      exact hf _ _ (S.img_adj2_bdry a b hab)
    · funext a
      exact (uncollared_word_telescope S f hf (S.img a) (S.img_ne_nil a)
        (S.img_adj2_int a)).symm
  · intro f a b c _
    exact (collared_word_telescope f (listLast (S.img a) (S.img_ne_nil a))
      (S.img b) (S.img_ne_nil b) (listHead (S.img c) (S.img_ne_nil c))).symm
  · intro f hf
    constructor
    · intro a b c habc
      have hab : f (a, true) = f (b, false) := hf a b (S.adj3_left a b c habc)
      dsimp only [d0Collared, forget0, forget1, d0Uncollared]
      rw [hab]
    · intro a b _
      rfl
  · intro g a b c _
    dsimp only [gamma1Collared, forget1, gamma1Uncollared]
    rw [collaredTriples_map_mid g]

/-! ### Section 3: Part 2 — Concrete 1D Instantiations (Thue-Morse and Fibonacci) -/

private theorem part2_concrete_1d :
    (∀ f : Fin 2 × Bool → Int, IsC0Uncollared thueMorseSub f → d0Uncollared f = fun _ => 0) ∧
    gamma1Uncollared thueMorseSub (fun _ => 1) = (fun _ => 2) ∧
    gamma1Uncollared thueMorseSub (fun i => if i.val = 0 then 1 else -1) = (fun _ => 0) ∧
    (∃ u v : Fin 2 → Fin 2 → Fin 2 → Int,
      (∀ a b c : Fin 2, thueMorseSub.adj3 a b c = true →
        gamma1Collared thueMorseSub u a b c = 2 * u a b c ∧
        gamma1Collared thueMorseSub v a b c = -(v a b c)) ∧
      (∀ (c1 c2 : Int) (f : Fin 2 → Fin 2 → Int),
        (∀ a b c : Fin 2, thueMorseSub.adj3 a b c = true →
          c1 * u a b c + c2 * v a b c = d0Collared f a b c) →
        c1 = 0 ∧ c2 = 0)) ∧
    (∀ f : Fin 2 × Bool → Int, IsC0Uncollared fibonacciSub f → d0Uncollared f = fun _ => 0) ∧
    (∃ inv : (Fin 2 → Int) → (Fin 2 → Int),
      (∀ g : Fin 2 → Int, inv (gamma1Uncollared fibonacciSub g) = g) ∧
      (∀ g : Fin 2 → Int, gamma1Uncollared fibonacciSub (inv g) = g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    funext a
    have hself : f (a, true) = f (a, false) := hf a a rfl
    dsimp only [d0Uncollared]
    omega
  · funext a
    rcases a with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
  · funext a
    rcases a with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
  · let u : Fin 2 → Fin 2 → Fin 2 → Int := fun _ _ _ => 1
    let v : Fin 2 → Fin 2 → Fin 2 → Int := fun a b c =>
      if a.val = 1 ∧ b.val = 0 ∧ c.val = 1 then 1
      else if a.val = 0 ∧ b.val = 1 ∧ c.val = 1 then -1
      else 0
    refine ⟨u, v, ?_, ?_⟩
    · intro a b c h
      have hdec : ∀ (x y z : Fin 2), thueMorseSub.adj3 x y z = true →
          gamma1Collared thueMorseSub u x y z = 2 * u x y z ∧
          gamma1Collared thueMorseSub v x y z = -(v x y z) := by decide
      exact hdec a b c h
    · intro c1 c2 f h
      let i0 : Fin 2 := ⟨0, by decide⟩
      let i1 : Fin 2 := ⟨1, by decide⟩
      have h001 := h i0 i0 i1 (by decide)
      have h010 := h i0 i1 i0 (by decide)
      have h011 := h i0 i1 i1 (by decide)
      have h100 := h i1 i0 i0 (by decide)
      have h101 := h i1 i0 i1 (by decide)
      have h110 := h i1 i1 i0 (by decide)
      simp [u, v, d0Collared, i0, i1] at h001 h010 h011 h100 h101 h110
      omega
  · intro f hf
    let i0 : Fin 2 := ⟨0, by decide⟩
    let i1 : Fin 2 := ⟨1, by decide⟩
    have h00 : f (i0, true) = f (i0, false) := hf i0 i0 (by decide)
    have h01 : f (i0, true) = f (i1, false) := hf i0 i1 (by decide)
    have h10 : f (i1, true) = f (i0, false) := hf i1 i0 (by decide)
    funext a
    rcases a with ⟨av, ha⟩
    match av, ha with
    | 0, _ =>
      change f (i0, true) - f (i0, false) = 0
      omega
    | 1, _ =>
      change f (i1, true) - f (i1, false) = 0
      omega
  · let inv : (Fin 2 → Int) → (Fin 2 → Int) :=
      fun g i => if i.val = 0 then g ⟨1, by decide⟩ else g ⟨0, by decide⟩ - g ⟨1, by decide⟩
    refine ⟨inv, ?_, ?_⟩
    · intro g
      funext a
      rcases a with ⟨av, ha⟩
      match av, ha with
      | 0, _ =>
        change g ⟨0, by decide⟩ + 0 = g ⟨0, by decide⟩
        omega
      | 1, _ =>
        change g ⟨0, by decide⟩ + (g ⟨1, by decide⟩ + 0) - (g ⟨0, by decide⟩ + 0) = g ⟨1, by decide⟩
        omega
    · intro g
      funext a
      rcases a with ⟨av, ha⟩
      match av, ha with
      | 0, _ =>
        change g ⟨1, by decide⟩ + (g ⟨0, by decide⟩ - g ⟨1, by decide⟩ + 0) = g ⟨0, by decide⟩
        omega
      | 1, _ =>
        change g ⟨1, by decide⟩ + 0 = g ⟨1, by decide⟩
        omega

/-! ### Section 4: Part 3 — General 2D Anderson-Putnam CW-Complex -/

private theorem part3_general_2d (p m : Nat) (T : Sub2D p m) :
    (∀ f : Fin p → Corner → Int, IsC0_2D T f → IsC1_2D T (d0_2D f)) ∧
    (∀ f : Fin p → Corner → Int, d1_2D (d0_2D f) = fun _ => 0) ∧
    (∀ f : Fin p → Corner → Int, IsC0_2D T f →
      IsC0_2D T (gamma0_2D T f) ∧
      d0_2D (gamma0_2D T f) = gamma1_2D T (d0_2D f)) ∧
    (∀ g : Fin p → Side → Int, IsC1_2D T g →
      IsC1_2D T (gamma1_2D T g) ∧
      d1_2D (gamma1_2D T g) = gamma2_2D T (d1_2D g)) := by
  let i0 : Fin m := ⟨0, T.hm⟩
  let im : Fin m := ⟨m - 1, Nat.sub_lt T.hm Nat.zero_lt_one⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    constructor
    · intro t1 t2 h
      rcases hf.1 t1 t2 h with ⟨hse, hne⟩
      dsimp only [d0_2D]
      omega
    · intro t1 t2 h
      rcases hf.2 t1 t2 h with ⟨hnw, hne⟩
      dsimp only [d0_2D]
      omega
  · intro f
    funext t
    dsimp only [d1_2D, d0_2D]
    omega
  · intro f hf
    constructor
    · constructor
      · intro t1 t2 h
        exact ⟨(hf.1 _ _ (T.grid_adjH_bdry t1 t2 h i0)).1,
               (hf.1 _ _ (T.grid_adjH_bdry t1 t2 h im)).2⟩
      · intro t1 t2 h
        exact ⟨(hf.2 _ _ (T.grid_adjV_bdry t1 t2 h i0)).1,
               (hf.2 _ _ (T.grid_adjV_bdry t1 t2 h im)).2⟩
    · funext t s
      cases s with
      | S =>
        exact (sumList_finRange_telescope m T.hm
          (fun i => f (T.grid t i i0) Corner.SW)
          (fun i => f (T.grid t i i0) Corner.SE)
          (fun i hi => (hf.1 _ _ (T.grid_adjH_int t i hi i0)).1)).symm
      | N =>
        exact (sumList_finRange_telescope m T.hm
          (fun i => f (T.grid t i im) Corner.NW)
          (fun i => f (T.grid t i im) Corner.NE)
          (fun i hi => (hf.1 _ _ (T.grid_adjH_int t i hi im)).2)).symm
      | W =>
        exact (sumList_finRange_telescope m T.hm
          (fun j => f (T.grid t i0 j) Corner.SW)
          (fun j => f (T.grid t i0 j) Corner.NW)
          (fun j hj => (hf.2 _ _ (T.grid_adjV_int t i0 j hj)).1)).symm
      | E =>
        exact (sumList_finRange_telescope m T.hm
          (fun j => f (T.grid t im j) Corner.SE)
          (fun j => f (T.grid t im j) Corner.NE)
          (fun j hj => (hf.2 _ _ (T.grid_adjV_int t im j hj)).2)).symm
  · intro g hg
    constructor
    · constructor
      · intro t1 t2 h
        dsimp only [gamma1_2D]
        exact sumList_map_congr (List.finRange m)
          (fun j _ => hg.1 _ _ (T.grid_adjH_bdry t1 t2 h j))
      · intro t1 t2 h
        dsimp only [gamma1_2D]
        exact sumList_map_congr (List.finRange m)
          (fun i _ => hg.2 _ _ (T.grid_adjV_bdry t1 t2 h i))
    · funext t
      -- Discrete 2D Stokes theorem: interior horizontal and vertical edges cancel pairwise.
      have hsplit : ∀ i j : Fin m,
          d1_2D g (T.grid t i j) =
            (g (T.grid t i j) Side.E - g (T.grid t i j) Side.W) -
            (g (T.grid t i j) Side.N - g (T.grid t i j) Side.S) := by
        intro i j
        dsimp only [d1_2D]
        omega
      have h1 : gamma2_2D T (d1_2D g) t =
          sumList ((List.finRange m).map (fun i =>
            sumList ((List.finRange m).map (fun j =>
              g (T.grid t i j) Side.E - g (T.grid t i j) Side.W)))) -
          sumList ((List.finRange m).map (fun i =>
            sumList ((List.finRange m).map (fun j =>
              g (T.grid t i j) Side.N - g (T.grid t i j) Side.S)))) := by
        dsimp only [gamma2_2D]
        rw [← sumList_map_sub]
        apply sumList_map_congr
        intro i _
        rw [← sumList_map_sub]
        apply sumList_map_congr
        intro j _
        exact hsplit i j
      have hEW :
          sumList ((List.finRange m).map (fun i =>
            sumList ((List.finRange m).map (fun j =>
              g (T.grid t i j) Side.E - g (T.grid t i j) Side.W)))) =
          gamma1_2D T g t Side.E - gamma1_2D T g t Side.W := by
        rw [sumList_map_swap]
        dsimp only [gamma1_2D]
        rw [← sumList_map_sub]
        apply sumList_map_congr
        intro j _
        exact sumList_finRange_telescope m T.hm
          (fun i => g (T.grid t i j) Side.W)
          (fun i => g (T.grid t i j) Side.E)
          (fun i hi => hg.1 _ _ (T.grid_adjH_int t i hi j))
      have hNS :
          sumList ((List.finRange m).map (fun i =>
            sumList ((List.finRange m).map (fun j =>
              g (T.grid t i j) Side.N - g (T.grid t i j) Side.S)))) =
          gamma1_2D T g t Side.N - gamma1_2D T g t Side.S := by
        dsimp only [gamma1_2D]
        rw [← sumList_map_sub]
        apply sumList_map_congr
        intro i _
        exact sumList_finRange_telescope m T.hm
          (fun j => g (T.grid t i j) Side.S)
          (fun j => g (T.grid t i j) Side.N)
          (fun j hj => hg.2 _ _ (T.grid_adjV_int t i j hj))
      rw [h1, hEW, hNS]
      dsimp only [d1_2D]
      omega

/-! ### Section 5: Part 4 — Concrete 2D AP CW-Complexes (`tm2D` and `bip2D`) -/

private theorem part4_concrete_2d :
    (∀ f : Fin 4 → Corner → Int, IsC0_2D tm2D f → d0_2D f = fun _ _ => 0) ∧
    (∀ g : Fin 4 → Side → Int, IsC1_2D tm2D g → d1_2D g = fun _ => 0) ∧
    gamma2_2D tm2D (fun _ => 1) = (fun _ => 4) ∧
    (∃ f : Fin 9 → Corner → Int, IsC0_2D bip2D f ∧ ∃ t : Fin 9, ∃ s : Side, d0_2D f t s ≠ 0) ∧
    (∃ g : Fin 9 → Side → Int, IsC1_2D bip2D g ∧ ∃ t : Fin 9, d1_2D g t ≠ 0) ∧
    gamma2_2D bip2D (fun _ => 1) = (fun _ => 4) ∧
    (∀ (c : Int), c ≠ 0 → ∀ g : Fin 9 → Side → Int, IsC1_2D bip2D g → d1_2D g ≠ fun _ => c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    funext t s
    have hH : tm2D.adjH t t = true := by simp [tm2D]
    have hV : tm2D.adjV t t = true := by simp [tm2D]
    rcases hf.1 t t hH with ⟨hse, hne⟩
    rcases hf.2 t t hV with ⟨hnw, hne2⟩
    cases s <;> dsimp only [d0_2D] <;> omega
  · intro g hg
    funext t
    have hH : tm2D.adjH t t = true := by simp [tm2D]
    have hV : tm2D.adjV t t = true := by simp [tm2D]
    have hew : g t Side.E = g t Side.W := hg.1 t t hH
    have hns : g t Side.N = g t Side.S := hg.2 t t hV
    dsimp only [d1_2D]
    omega
  · funext t
    rfl
  · let f : Fin 9 → Corner → Int := fun t c =>
      match c with
      | Corner.SW => if t.val / 3 = 0 then 0 else 1
      | Corner.NW => if t.val / 3 = 0 then 0 else 1
      | Corner.SE => if t.val / 3 = 0 then 1 else 0
      | Corner.NE => if t.val / 3 = 0 then 1 else 0
    refine ⟨f, ⟨?_, ?_⟩, ⟨0, by decide⟩, Side.S, by decide⟩
    · intro t1 t2 h
      have hdec : ∀ x y : Fin 9, bip2D.adjH x y = true →
          f x Corner.SE = f y Corner.SW ∧ f x Corner.NE = f y Corner.NW := by decide
      exact hdec t1 t2 h
    · intro t1 t2 h
      have hdec : ∀ x y : Fin 9, bip2D.adjV x y = true →
          f x Corner.NW = f y Corner.SW ∧ f x Corner.NE = f y Corner.SE := by decide
      exact hdec t1 t2 h
  · let g : Fin 9 → Side → Int := fun t s =>
      match s with
      | Side.S => if t.val / 3 = 0 ∧ t.val % 3 = 0 then 1 else 0
      | Side.N => if t.val / 3 = 0 ∧ (t.val % 3 = 1 ∨ t.val % 3 = 2) then 1 else 0
      | Side.W => 0
      | Side.E => 0
    refine ⟨g, ⟨?_, ?_⟩, ⟨0, by decide⟩, by decide⟩
    · intro _ _ _; rfl
    · intro t1 t2 h
      have hdec : ∀ x y : Fin 9, bip2D.adjV x y = true →
          g x Side.N = g y Side.S := by decide
      exact hdec t1 t2 h
  · funext t
    rfl
  · intro c hc g hg hEq
    let t00 : Fin 9 := ⟨0, by decide⟩
    let t01 : Fin 9 := ⟨1, by decide⟩
    let t10 : Fin 9 := ⟨3, by decide⟩
    let t11 : Fin 9 := ⟨4, by decide⟩
    have hH03 : g t00 Side.E = g t10 Side.W := hg.1 t00 t10 (by decide)
    have hH30 : g t10 Side.E = g t00 Side.W := hg.1 t10 t00 (by decide)
    have hH14 : g t01 Side.E = g t11 Side.W := hg.1 t01 t11 (by decide)
    have hH41 : g t11 Side.E = g t01 Side.W := hg.1 t11 t01 (by decide)
    have hV01 : g t00 Side.N = g t01 Side.S := hg.2 t00 t01 (by decide)
    have hV10 : g t01 Side.N = g t00 Side.S := hg.2 t01 t00 (by decide)
    have hV34 : g t10 Side.N = g t11 Side.S := hg.2 t10 t11 (by decide)
    have hV43 : g t11 Side.N = g t10 Side.S := hg.2 t11 t10 (by decide)
    have hc00 : d1_2D g t00 = c := congrFun hEq t00
    have hc01 : d1_2D g t01 = c := congrFun hEq t01
    have hc10 : d1_2D g t10 = c := congrFun hEq t10
    have hc11 : d1_2D g t11 = c := congrFun hEq t11
    dsimp only [d1_2D] at hc00 hc01 hc10 hc11
    omega

/-! ### Section 6: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_409439.main :=
  ⟨part1_general_1d, part2_concrete_1d, part3_general_2d, part4_concrete_2d⟩
