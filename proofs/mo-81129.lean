import OMAStatements.S_mo_81129

/-!
# Complete First-Principles Proof for `mo-81129`
## When are the fibers of a resolution of singularities reduced?

Pure `Mathlib.Init`, zero-`Classical.choice` (`[propext, Quot.sound]`) proof of all four parts
of `OMA.S_mo_81129.main`:
1. Artin's fundamental cycle strict positivity, uniqueness, exact reduced-fiber criterion
   (`offDiagSum <= -M_ii`), and crepant degree-2 corollary.
2. Complete `ADE` crepant classification (`A_n` reduced for all `n >= 1`; `D_n` non-reduced
   for all `n >= 4` via discrete concavity; `E_6`, `E_7`, `E_8` non-reduced with max
   multiplicities `3, 4, 6`).
3. Explicit blowup fiber coordinate rings: `Z[y_1][x_1]/(x_1^2)` (`D_4`, nonzero nilpotent)
   vs `Z[z_1]` (`A_1`, integral domain proved constructively via `firstNonzero`).
4. Sharp star-graph threshold `d <= k` for non-crepant rational singularities.
-/

open OMA.S_mo_81129

/-! ### General `intSumFin` Lemmas -/

private theorem intSumFin_congr {n : Nat} (f g : Fin n → Int) (h : ∀ j, f j = g j) :
    intSumFin f = intSumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [intSumFin]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun j => f j.succ) (fun j => g j.succ) (fun j => h j.succ)]

private theorem intSumFin_zero {n : Nat} (f : Fin n → Int) (h : ∀ j, f j = 0) :
    intSumFin f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [intSumFin]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun j => f j.succ) (fun j => h j.succ)]
    omega

private theorem intSumFin_add {n : Nat} (f g : Fin n → Int) :
    intSumFin (fun j => f j + g j) = intSumFin f + intSumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [intSumFin]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    omega

private theorem intSumFin_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ j, 0 ≤ f j) :
    0 ≤ intSumFin f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    dsimp only [intSumFin]
    have h0 := h ⟨0, Nat.zero_lt_succ m⟩
    have h1 := ih (fun j => f j.succ) (fun j => h j.succ)
    omega

private theorem intSumFin_ge_term {n : Nat} (f : Fin n → Int) (h : ∀ j, 0 ≤ f j) (k : Fin n) :
    f k ≤ intSumFin f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    dsimp only [intSumFin]
    cases k with
    | mk kv hk =>
      cases kv with
      | zero =>
        have h1 := intSumFin_nonneg (fun j : Fin m => f j.succ) (fun j => h j.succ)
        omega
      | succ kv' =>
        have h0 := h ⟨0, Nat.zero_lt_succ m⟩
        have h1 := ih (fun j : Fin m => f j.succ) (fun j => h j.succ) ⟨kv', Nat.lt_of_succ_lt_succ hk⟩
        change f ⟨kv' + 1, hk⟩ ≤ intSumFin (fun j : Fin m => f j.succ) at h1
        omega

private theorem intSumFin_ite_eq {n : Nat} : ∀ (k : Nat) (f : Fin n → Int),
    intSumFin (fun j : Fin n => if j.1 = k then f j else 0) =
    if h : k < n then f ⟨k, h⟩ else 0 := by
  induction n with
  | zero =>
    intro k f
    have hk : ¬ k < 0 := by omega
    rw [dif_neg hk]; rfl
  | succ m ih =>
    intro k f
    dsimp only [intSumFin]
    cases k with
    | zero =>
      have hz : intSumFin (fun j : Fin m => if j.succ.1 = 0 then f j.succ else 0) = 0 := by
        apply intSumFin_zero; intro j
        have hne : j.succ.1 ≠ 0 := by dsimp only [Fin.succ]; omega
        rw [if_neg hne]
      rw [if_pos rfl, hz, dif_pos (Nat.zero_lt_succ m), Int.add_zero]
    | succ k' =>
      have hne : (0 : Nat) ≠ k' + 1 := by omega
      rw [if_neg hne, Int.zero_add]
      have hcongr : intSumFin (fun j : Fin m => if j.succ.1 = k' + 1 then f j.succ else 0) =
          intSumFin (fun j : Fin m => if j.1 = k' then f j.succ else 0) := by
        apply intSumFin_congr; intro j
        cases Nat.decEq j.1 k' with
        | isTrue hj =>
          have hj' : j.succ.1 = k' + 1 := by dsimp only [Fin.succ]; omega
          rw [if_pos hj', if_pos hj]
        | isFalse hj =>
          have hj' : j.succ.1 ≠ k' + 1 := by dsimp only [Fin.succ]; omega
          rw [if_neg hj', if_neg hj]
      rw [hcongr, ih k' (fun j => f j.succ)]
      cases Nat.decLt k' m with
      | isTrue hk =>
        have hk' : k' + 1 < m + 1 := by omega
        rw [dif_pos hk, dif_pos hk']; rfl
      | isFalse hk =>
        have hk' : ¬ k' + 1 < m + 1 := by omega
        rw [dif_neg hk, dif_neg hk']

private theorem intSumFin_split_at {n : Nat} (f : Fin n → Int) (k : Fin n) :
    intSumFin f = f k + intSumFin (fun j : Fin n => if j = k then 0 else f j) := by
  have h1 : intSumFin f = intSumFin (fun j : Fin n => (if j.1 = k.1 then f j else 0) +
      (if j = k then 0 else f j)) := by
    apply intSumFin_congr; intro j
    cases decEq j k with
    | isTrue heq =>
      subst heq
      rw [if_pos rfl, if_pos rfl, Int.add_zero]
    | isFalse hne =>
      have hval : j.1 ≠ k.1 := fun e => hne (Fin.ext e)
      rw [if_neg hval, if_neg hne, Int.zero_add]
  rw [h1, intSumFin_add, intSumFin_ite_eq k.1 f, dif_pos k.2]

private theorem intSumFin_const {n : Nat} (c : Int) :
    intSumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => dsimp only [intSumFin]; omega
  | succ m ih =>
    dsimp only [intSumFin]
    rw [ih]
    have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hm, Int.add_mul, Int.one_mul]
    omega

/-! ### Part 1 Proofs: Artin's Fundamental Cycle & Exact Reduced-Fiber Criterion -/

private theorem antinef_adj_pos {n : Nat} (M : IntMatrix n) (Z : Cycle n)
    (hanti : IsAntinef M Z) {w v : Fin n} (hadj : Adj M w v) (hw : 1 ≤ Z w) : 1 ≤ Z v := by
  cases Nat.decEq (Z v) 0 with
  | isFalse hne => omega
  | isTrue hz0 =>
    have hdot : cycleDot M Z v ≤ 0 := hanti v
    have hnn : ∀ j : Fin n, 0 ≤ (Z j : Int) * M.entry j v := by
      intro j
      cases decEq j v with
      | isTrue heq =>
        subst heq; rw [hz0, Int.natCast_zero, Int.zero_mul]; exact Int.le_refl 0
      | isFalse hne =>
        have hM : 0 ≤ M.entry j v := M.off_nonneg j v hne
        exact Int.mul_nonneg (by omega) hM
    have hw_ge : 1 ≤ (Z w : Int) * M.entry w v := by
      have h1 : (1 : Int) ≤ (Z w : Int) := by omega
      have h2 : (1 : Int) ≤ M.entry w v := hadj.2
      have h3 : (1 : Int) * 1 ≤ (Z w : Int) * M.entry w v :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_left h2 (by omega))
                     (Int.mul_le_mul_of_nonneg_right h1 (by omega))
      omega
    have hge := intSumFin_ge_term (fun j : Fin n => (Z j : Int) * M.entry j v) hnn w
    unfold cycleDot at hdot
    omega

private theorem antinef_reachable_pos {n : Nat} (M : IntMatrix n) (Z : Cycle n)
    (hanti : IsAntinef M Z) {u : Fin n} (hu : 1 ≤ Z u) :
    ∀ (k : Nat) (v : Fin n), ReachableIn M k u v → 1 ≤ Z v := by
  intro k
  induction k with
  | zero =>
    intro v hreach
    unfold ReachableIn at hreach
    subst hreach
    exact hu
  | succ m ih =>
    intro v hreach
    rcases hreach with hprev | ⟨w, hmw, hadj⟩
    · exact ih v hprev
    · exact antinef_adj_pos M Z hanti hadj (ih w hmw)

private theorem antinef_pos_of_connected {n : Nat} (M : IntMatrix n) (hconn : IsConnected M)
    (Z : Cycle n) (hpos : IsPosCycle Z) (hanti : IsAntinef M Z) (i : Fin n) : 1 ≤ Z i := by
  rcases hpos with ⟨u, hu⟩
  rcases hconn u i with ⟨k, hreach⟩
  exact antinef_reachable_pos M Z hanti hu k i hreach

private theorem fundamentalCycle_unique {n : Nat} (M : IntMatrix n) (Z1 Z2 : Cycle n)
    (h1 : IsFundamentalCycle M Z1) (h2 : IsFundamentalCycle M Z2) (i : Fin n) : Z1 i = Z2 i := by
  have hle1 : Z1 i ≤ Z2 i := h1.2.2 Z2 h2.1 h2.2.1 i
  have hle2 : Z2 i ≤ Z1 i := h2.2.2 Z1 h1.1 h1.2.1 i
  omega

private theorem cycleDot_ones {n : Nat} (M : IntMatrix n) (i : Fin n) :
    cycleDot M (onesCycle n) i = M.entry i i + offDiagSum M i := by
  unfold cycleDot onesCycle offDiagSum
  have h1 : intSumFin (fun j : Fin n => ((1 : Nat) : Int) * M.entry j i) =
      intSumFin (fun j : Fin n => M.entry j i) := by
    apply intSumFin_congr; intro j; exact Int.one_mul _
  rw [h1, intSumFin_split_at (fun j : Fin n => M.entry j i) i]

private theorem ones_fundamental_iff {n : Nat} (hn : 1 ≤ n) (M : IntMatrix n)
    (hconn : IsConnected M) :
    IsFundamentalCycle M (onesCycle n) ↔ ∀ i : Fin n, offDiagSum M i ≤ -M.entry i i := by
  constructor
  · intro hfund i
    have hdot := hfund.2.1 i
    rw [cycleDot_ones] at hdot
    omega
  · intro hdeg
    refine ⟨⟨⟨0, hn⟩, Nat.le_refl 1⟩, ?_, ?_⟩
    · intro i
      rw [cycleDot_ones]
      have := hdeg i
      omega
    · intro W hWpos hWanti i
      exact antinef_pos_of_connected M hconn W hWpos hWanti i

private theorem prove_part1 : Part1ArtinFundamentalCycleCriterion := by
  refine ⟨fun _ M hconn Z hpos hanti i => antinef_pos_of_connected M hconn Z hpos hanti i,
          fun _ M Z1 Z2 h1 h2 i => fundamentalCycle_unique M Z1 Z2 h1 h2 i,
          fun _ hn M hconn => ones_fundamental_iff hn M hconn, ?_⟩
  intro n hn M hconn hcrep
  rw [ones_fundamental_iff hn M hconn]
  constructor
  · intro h i
    have hi := h i
    rw [hcrep.1 i] at hi
    omega
  · intro h i
    rw [hcrep.1 i]
    have := h i
    omega

/-! ### General Graph Reachability Helpers -/

private theorem adj_symm {n : Nat} (M : IntMatrix n) {u v : Fin n} (h : Adj M u v) : Adj M v u :=
  ⟨fun e => h.1 e.symm, by rw [M.symm]; exact h.2⟩

private theorem reachableIn_trans {n : Nat} (M : IntMatrix n) {u w v : Fin n}
    {k1 k2 : Nat} (h1 : ReachableIn M k1 u w) (h2 : ReachableIn M k2 w v) :
    ReachableIn M (k1 + k2) u v := by
  induction k2 generalizing v with
  | zero =>
    unfold ReachableIn at h2
    subst h2
    exact h1
  | succ m ih =>
    rcases h2 with hprev | ⟨x, hmx, hadj⟩
    · exact Or.inl (ih hprev)
    · exact Or.inr ⟨x, ih hmx, hadj⟩

private theorem reachableIn_symm {n : Nat} (M : IntMatrix n) {u v : Fin n} {k : Nat}
    (h : ReachableIn M k u v) : ReachableIn M k v u := by
  induction k generalizing v with
  | zero =>
    unfold ReachableIn at h ⊢
    exact h.symm
  | succ m ih =>
    rcases h with hprev | ⟨w, hmw, hadj⟩
    · exact Or.inl (ih hprev)
    · have h1 : ReachableIn M 1 v w := Or.inr ⟨v, rfl, adj_symm M hadj⟩
      have h2 : ReachableIn M m w u := ih hmw
      have h3 := reachableIn_trans M h1 h2
      have heq : 1 + m = m + 1 := Nat.add_comm 1 m
      rw [heq] at h3
      exact h3

private theorem connected_of_root {n : Nat} (M : IntMatrix n) (r : Fin n)
    (h : ∀ v : Fin n, ∃ k : Nat, ReachableIn M k r v) : IsConnected M := by
  intro u v
  rcases h u with ⟨k1, h1⟩
  rcases h v with ⟨k2, h2⟩
  exact ⟨k1 + k2, reachableIn_trans M (reachableIn_symm M h1) h2⟩

/-! ### Part 2 Proofs: `A_n`, `D_n`, `E_6`, `E_7`, `E_8` Classification -/

private theorem matA_connected (n : Nat) (hn : 1 ≤ n) : IsConnected (matA n) := by
  apply connected_of_root (matA n) ⟨0, hn⟩
  intro v
  have hgo : ∀ (m : Nat) (hm : m < n), ReachableIn (matA n) m ⟨0, hn⟩ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      refine Or.inr ⟨⟨k, hk'⟩, ih hk', ?_, ?_⟩
      · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      · unfold matA; dsimp only
        have hne : (⟨k, hk'⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := fun e => by
          have := congrArg Fin.val e; dsimp only at this; omega
        rw [if_neg hne, if_pos (Or.inl rfl)]
        exact Int.le_refl 1
  exact ⟨v.1, hgo v.1 v.2⟩

private theorem matA_crepant (n : Nat) : IsCrepant (matA n) := by
  refine ⟨fun i => by unfold matA; dsimp only; rw [if_pos rfl], ?_⟩
  intro i j hne
  unfold matA; dsimp only
  rw [if_neg hne]
  cases decEq (i.1 + 1) j.1 with
  | isTrue h1 => rw [if_pos (Or.inl h1)]; exact Or.inr rfl
  | isFalse h1 =>
    cases decEq (j.1 + 1) i.1 with
    | isTrue h2 => rw [if_pos (Or.inr h2)]; exact Or.inr rfl
    | isFalse h2 =>
      have h12 : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by intro e; rcases e with a | b; exact h1 a; exact h2 b
      rw [if_neg h12]; exact Or.inl rfl

private theorem matA_offDiagSum (n : Nat) (i : Fin n) :
    offDiagSum (matA n) i = (if 0 < i.1 then 1 else 0) + (if i.1 + 1 < n then 1 else 0) := by
  unfold offDiagSum
  have hsplit : intSumFin (fun j : Fin n => if j = i then 0 else (matA n).entry j i) =
      intSumFin (fun j : Fin n =>
        (if j.1 = i.1 - 1 then (if 0 < i.1 then (1 : Int) else 0) else 0) +
        (if j.1 = i.1 + 1 then (1 : Int) else 0)) := by
    apply intSumFin_congr; intro j
    cases decEq j i with
    | isTrue heq =>
      subst heq
      rw [if_pos rfl]
      have hne2 : j.1 ≠ j.1 + 1 := by omega
      rw [if_neg hne2]
      cases Nat.decLt 0 j.1 with
      | isTrue hpos =>
        have hne1 : j.1 ≠ j.1 - 1 := by omega
        rw [if_neg hne1]; rfl
      | isFalse hzero =>
        rw [if_neg hzero]
        cases decEq j.1 (j.1 - 1) with
        | isTrue h => rw [if_pos h]; rfl
        | isFalse h => rw [if_neg h]; rfl
    | isFalse hne =>
      rw [if_neg hne]
      unfold matA; dsimp only
      rw [if_neg hne]
      have hval : j.1 ≠ i.1 := fun e => hne (Fin.ext e)
      cases decEq (j.1 + 1) i.1 with
      | isTrue h1 =>
        have hpos : 0 < i.1 := by omega
        have hj1 : j.1 = i.1 - 1 := by omega
        have hj2 : j.1 ≠ i.1 + 1 := by omega
        rw [if_pos (Or.inl h1), if_pos hj1, if_pos hpos, if_neg hj2]; rfl
      | isFalse h1 =>
        cases decEq (i.1 + 1) j.1 with
        | isTrue h2 =>
          have hj1 : j.1 ≠ i.1 - 1 := by omega
          have hj2 : j.1 = i.1 + 1 := h2.symm
          rw [if_pos (Or.inr h2), if_neg hj1, if_pos hj2]; rfl
        | isFalse h2 =>
          have h12 : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := by intro e; rcases e with a | b; exact h1 a; exact h2 b
          have hj2 : j.1 ≠ i.1 + 1 := fun e => h2 e.symm
          rw [if_neg h12, if_neg hj2]
          cases Nat.decLt 0 i.1 with
          | isTrue hpos =>
            have hj1 : j.1 ≠ i.1 - 1 := by omega
            rw [if_neg hj1]; rfl
          | isFalse hzero =>
            rw [if_neg hzero]
            cases decEq j.1 (i.1 - 1) with
            | isTrue h => rw [if_pos h]; rfl
            | isFalse h => rw [if_neg h]; rfl
  rw [hsplit, intSumFin_add, intSumFin_ite_eq, intSumFin_ite_eq]
  have hi := i.2
  have hlt1 : i.1 - 1 < n := by omega
  rw [dif_pos hlt1]
  cases Nat.decLt (i.1 + 1) n with
  | isTrue hlt2 => rw [dif_pos hlt2, if_pos hlt2]
  | isFalse hlt2 => rw [dif_neg hlt2, if_neg hlt2]

private theorem matA_selfInt (n : Nat) (hn : 1 ≤ n) :
    cycleSelfInt (matA n) (onesCycle n) = -2 := by
  unfold cycleSelfInt
  have h1 : intSumFin (fun i : Fin n => (onesCycle n i : Int) * cycleDot (matA n) (onesCycle n) i) =
      intSumFin (fun i : Fin n =>
        (if i.1 = 0 then (-1 : Int) else 0) + (if i.1 = n - 1 then (-1 : Int) else 0)) := by
    apply intSumFin_congr; intro i
    rw [cycleDot_ones, matA_offDiagSum]
    have hdiag : (matA n).entry i i = -2 := (matA_crepant n).1 i
    rw [hdiag]
    unfold onesCycle
    have hi := i.2
    cases Nat.decEq i.1 0 with
    | isTrue h0 =>
      have hnotpos : ¬ 0 < i.1 := by omega
      rw [if_pos h0, if_neg hnotpos]
      cases Nat.decEq i.1 (n - 1) with
      | isTrue hend =>
        have hnotlt : ¬ i.1 + 1 < n := by omega
        rw [if_pos hend, if_neg hnotlt]; omega
      | isFalse hend =>
        have hlt : i.1 + 1 < n := by omega
        rw [if_neg hend, if_pos hlt]; omega
    | isFalse h0 =>
      have hpos : 0 < i.1 := by omega
      rw [if_neg h0, if_pos hpos]
      cases Nat.decEq i.1 (n - 1) with
      | isTrue hend =>
        have hnotlt : ¬ i.1 + 1 < n := by omega
        rw [if_pos hend, if_neg hnotlt]; omega
      | isFalse hend =>
        have hlt : i.1 + 1 < n := by omega
        rw [if_neg hend, if_pos hlt]; omega
  rw [h1, intSumFin_add, intSumFin_ite_eq, intSumFin_ite_eq, dif_pos (by omega : 0 < n), dif_pos (by omega : n - 1 < n)]
  rfl

private theorem matD_connected (n : Nat) (hn : 4 ≤ n) : IsConnected (matD n) := by
  apply connected_of_root (matD n) ⟨0, by omega⟩
  have hchain : ∀ (m : Nat) (hm : m < n - 1), ReachableIn (matD n) m ⟨0, by omega⟩ ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      refine Or.inr ⟨⟨k, by omega⟩, ih (by omega), ?_, ?_⟩
      · intro e; have := congrArg Fin.val e; dsimp only at this; omega
      · unfold matD; dsimp only
        have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, by omega⟩ := fun e => by
          have := congrArg Fin.val e; dsimp only at this; omega
        rw [if_neg hne, if_pos (Or.inl ⟨rfl, hk⟩)]
        exact Int.le_refl 1
  intro v
  have hv := v.2
  cases Nat.decLt v.1 (n - 1) with
  | isTrue hlt => exact ⟨v.1, hchain v.1 hlt⟩
  | isFalse hge =>
    have hveq : v = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hveq]
    refine ⟨(n - 3) + 1, Or.inr ⟨⟨n - 3, by omega⟩, hchain (n - 3) (by omega), ?_, ?_⟩⟩
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · unfold matD; dsimp only
      have hne : (⟨n - 3, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun e => by
        have := congrArg Fin.val e; dsimp only at this; omega
      rw [if_neg hne, if_pos (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
      exact Int.le_refl 1

private theorem matD_crepant (n : Nat) : IsCrepant (matD n) := by
  refine ⟨fun i => by unfold matD; dsimp only; rw [if_pos rfl], ?_⟩
  intro i j hne
  unfold matD; dsimp only
  rw [if_neg hne]
  cases (inferInstance : Decidable ((i.1 + 1 = j.1 ∧ j.1 < n - 1) ∨ (j.1 + 1 = i.1 ∧ i.1 < n - 1) ∨
      (i.1 = n - 3 ∧ j.1 = n - 1) ∨ (j.1 = n - 3 ∧ i.1 = n - 1))) with
  | isTrue h => rw [if_pos h]; exact Or.inr rfl
  | isFalse h => rw [if_neg h]; exact Or.inl rfl

private theorem cycleDot_matD_zero (n : Nat) (hn : 4 ≤ n) (W : Cycle n) :
    cycleDot (matD n) W ⟨0, by omega⟩ = -2 * (W ⟨0, by omega⟩ : Int) + (W ⟨1, by omega⟩ : Int) := by
  unfold cycleDot
  have h1 : intSumFin (fun j : Fin n => (W j : Int) * (matD n).entry j ⟨0, by omega⟩) =
      intSumFin (fun j : Fin n =>
        (if j.1 = 0 then (-2 : Int) * (W j : Int) else 0) +
        (if j.1 = 1 then (W j : Int) else 0)) := by
    apply intSumFin_congr; intro j
    unfold matD; dsimp only
    cases Nat.decEq j.1 0 with
    | isTrue h0 =>
      have hj : j = ⟨0, by omega⟩ := Fin.ext h0
      rw [if_pos hj, if_pos h0, if_neg (by omega)]; omega
    | isFalse h0 =>
      have hne : j ≠ ⟨0, by omega⟩ := fun e => h0 (congrArg Fin.val e)
      rw [if_neg hne, if_neg h0]
      cases Nat.decEq j.1 1 with
      | isTrue h1 =>
        have hcond : (j.1 + 1 = 0 ∧ 0 < n - 1) ∨ (0 + 1 = j.1 ∧ j.1 < n - 1) ∨
            (j.1 = n - 3 ∧ 0 = n - 1) ∨ (0 = n - 3 ∧ j.1 = n - 1) :=
          Or.inr (Or.inl ⟨by omega, by omega⟩)
        rw [if_pos hcond, if_pos h1]; omega
      | isFalse h1 =>
        have hcond : ¬ ((j.1 + 1 = 0 ∧ 0 < n - 1) ∨ (0 + 1 = j.1 ∧ j.1 < n - 1) ∨
            (j.1 = n - 3 ∧ 0 = n - 1) ∨ (0 = n - 3 ∧ j.1 = n - 1)) := by omega
        rw [if_neg hcond, if_neg h1]; omega
  rw [h1, intSumFin_add, intSumFin_ite_eq, intSumFin_ite_eq, dif_pos (by omega), dif_pos (by omega)]

private theorem cycleDot_matD_mid (n : Nat) (hn : 4 ≤ n) (W : Cycle n)
    (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < n - 3) :
    cycleDot (matD n) W ⟨k, by omega⟩ =
      -2 * (W ⟨k, by omega⟩ : Int) + (W ⟨k - 1, by omega⟩ : Int) + (W ⟨k + 1, by omega⟩ : Int) := by
  unfold cycleDot
  have h1 : intSumFin (fun j : Fin n => (W j : Int) * (matD n).entry j ⟨k, by omega⟩) =
      intSumFin (fun j : Fin n =>
        ((if j.1 = k then (-2 : Int) * (W j : Int) else 0) +
         (if j.1 = k - 1 then (W j : Int) else 0)) +
        (if j.1 = k + 1 then (W j : Int) else 0)) := by
    apply intSumFin_congr; intro j
    unfold matD; dsimp only
    cases Nat.decEq j.1 k with
    | isTrue hk =>
      have hj : j = ⟨k, by omega⟩ := Fin.ext hk
      rw [if_pos hj, if_pos hk, if_neg (by omega), if_neg (by omega)]; omega
    | isFalse hk =>
      have hne : j ≠ ⟨k, by omega⟩ := fun e => hk (congrArg Fin.val e)
      rw [if_neg hne, if_neg hk]
      cases Nat.decEq j.1 (k - 1) with
      | isTrue hprev =>
        have hcond : (j.1 + 1 = k ∧ k < n - 1) ∨ (k + 1 = j.1 ∧ j.1 < n - 1) ∨
            (j.1 = n - 3 ∧ k = n - 1) ∨ (k = n - 3 ∧ j.1 = n - 1) :=
          Or.inl ⟨by omega, by omega⟩
        rw [if_pos hcond, if_pos hprev, if_neg (by omega)]; omega
      | isFalse hprev =>
        cases Nat.decEq j.1 (k + 1) with
        | isTrue hnext =>
          have hcond : (j.1 + 1 = k ∧ k < n - 1) ∨ (k + 1 = j.1 ∧ j.1 < n - 1) ∨
              (j.1 = n - 3 ∧ k = n - 1) ∨ (k = n - 3 ∧ j.1 = n - 1) :=
            Or.inr (Or.inl ⟨by omega, by omega⟩)
          rw [if_pos hcond, if_neg hprev, if_pos hnext]; omega
        | isFalse hnext =>
          have hcond : ¬ ((j.1 + 1 = k ∧ k < n - 1) ∨ (k + 1 = j.1 ∧ j.1 < n - 1) ∨
              (j.1 = n - 3 ∧ k = n - 1) ∨ (k = n - 3 ∧ j.1 = n - 1)) := by omega
          rw [if_neg hcond, if_neg hprev, if_neg hnext]; omega
  rw [h1, intSumFin_add, intSumFin_add, intSumFin_ite_eq, intSumFin_ite_eq, intSumFin_ite_eq,
      dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]

private theorem cycleDot_matD_branch (n : Nat) (hn : 4 ≤ n) (W : Cycle n) :
    cycleDot (matD n) W ⟨n - 3, by omega⟩ =
      -2 * (W ⟨n - 3, by omega⟩ : Int) + (W ⟨n - 4, by omega⟩ : Int) +
      (W ⟨n - 2, by omega⟩ : Int) + (W ⟨n - 1, by omega⟩ : Int) := by
  unfold cycleDot
  have h1 : intSumFin (fun j : Fin n => (W j : Int) * (matD n).entry j ⟨n - 3, by omega⟩) =
      intSumFin (fun j : Fin n =>
        (((if j.1 = n - 3 then (-2 : Int) * (W j : Int) else 0) +
          (if j.1 = n - 4 then (W j : Int) else 0)) +
         (if j.1 = n - 2 then (W j : Int) else 0)) +
        (if j.1 = n - 1 then (W j : Int) else 0)) := by
    apply intSumFin_congr; intro j
    unfold matD; dsimp only
    cases Nat.decEq j.1 (n - 3) with
    | isTrue h3 =>
      have hj : j = ⟨n - 3, by omega⟩ := Fin.ext h3
      rw [if_pos hj, if_pos h3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
    | isFalse h3 =>
      have hne : j ≠ ⟨n - 3, by omega⟩ := fun e => h3 (congrArg Fin.val e)
      rw [if_neg hne, if_neg h3]
      cases Nat.decEq j.1 (n - 4) with
      | isTrue h4 =>
        have hcond : (j.1 + 1 = n - 3 ∧ n - 3 < n - 1) ∨ (n - 3 + 1 = j.1 ∧ j.1 < n - 1) ∨
            (j.1 = n - 3 ∧ n - 3 = n - 1) ∨ (n - 3 = n - 3 ∧ j.1 = n - 1) :=
          Or.inl ⟨by omega, by omega⟩
        rw [if_pos hcond, if_pos h4, if_neg (by omega), if_neg (by omega)]; omega
      | isFalse h4 =>
        cases Nat.decEq j.1 (n - 2) with
        | isTrue h2 =>
          have hcond : (j.1 + 1 = n - 3 ∧ n - 3 < n - 1) ∨ (n - 3 + 1 = j.1 ∧ j.1 < n - 1) ∨
              (j.1 = n - 3 ∧ n - 3 = n - 1) ∨ (n - 3 = n - 3 ∧ j.1 = n - 1) :=
            Or.inr (Or.inl ⟨by omega, by omega⟩)
          rw [if_pos hcond, if_neg h4, if_pos h2, if_neg (by omega)]; omega
        | isFalse h2 =>
          cases Nat.decEq j.1 (n - 1) with
          | isTrue h1 =>
            have hcond : (j.1 + 1 = n - 3 ∧ n - 3 < n - 1) ∨ (n - 3 + 1 = j.1 ∧ j.1 < n - 1) ∨
                (j.1 = n - 3 ∧ n - 3 = n - 1) ∨ (n - 3 = n - 3 ∧ j.1 = n - 1) :=
              Or.inr (Or.inr (Or.inr ⟨rfl, h1⟩))
            rw [if_pos hcond, if_neg h4, if_neg h2, if_pos h1]; omega
          | isFalse h1 =>
            have hcond : ¬ ((j.1 + 1 = n - 3 ∧ n - 3 < n - 1) ∨ (n - 3 + 1 = j.1 ∧ j.1 < n - 1) ∨
                (j.1 = n - 3 ∧ n - 3 = n - 1) ∨ (n - 3 = n - 3 ∧ j.1 = n - 1)) := by omega
            rw [if_neg hcond, if_neg h4, if_neg h2, if_neg h1]; omega
  rw [h1, intSumFin_add, intSumFin_add, intSumFin_add,
      intSumFin_ite_eq, intSumFin_ite_eq, intSumFin_ite_eq, intSumFin_ite_eq,
      dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]

private theorem cycleDot_matD_leaf2 (n : Nat) (hn : 4 ≤ n) (W : Cycle n) :
    cycleDot (matD n) W ⟨n - 2, by omega⟩ =
      -2 * (W ⟨n - 2, by omega⟩ : Int) + (W ⟨n - 3, by omega⟩ : Int) := by
  unfold cycleDot
  have h1 : intSumFin (fun j : Fin n => (W j : Int) * (matD n).entry j ⟨n - 2, by omega⟩) =
      intSumFin (fun j : Fin n =>
        (if j.1 = n - 2 then (-2 : Int) * (W j : Int) else 0) +
        (if j.1 = n - 3 then (W j : Int) else 0)) := by
    apply intSumFin_congr; intro j
    unfold matD; dsimp only
    cases Nat.decEq j.1 (n - 2) with
    | isTrue h2 =>
      have hj : j = ⟨n - 2, by omega⟩ := Fin.ext h2
      rw [if_pos hj, if_pos h2, if_neg (by omega)]; omega
    | isFalse h2 =>
      have hne : j ≠ ⟨n - 2, by omega⟩ := fun e => h2 (congrArg Fin.val e)
      rw [if_neg hne, if_neg h2]
      cases Nat.decEq j.1 (n - 3) with
      | isTrue h3 =>
        have hcond : (j.1 + 1 = n - 2 ∧ n - 2 < n - 1) ∨ (n - 2 + 1 = j.1 ∧ j.1 < n - 1) ∨
            (j.1 = n - 3 ∧ n - 2 = n - 1) ∨ (n - 2 = n - 3 ∧ j.1 = n - 1) :=
          Or.inl ⟨by omega, by omega⟩
        rw [if_pos hcond, if_pos h3]; omega
      | isFalse h3 =>
        have hcond : ¬ ((j.1 + 1 = n - 2 ∧ n - 2 < n - 1) ∨ (n - 2 + 1 = j.1 ∧ j.1 < n - 1) ∨
            (j.1 = n - 3 ∧ n - 2 = n - 1) ∨ (n - 2 = n - 3 ∧ j.1 = n - 1)) := by omega
        rw [if_neg hcond, if_neg h3]; omega
  rw [h1, intSumFin_add, intSumFin_ite_eq, intSumFin_ite_eq, dif_pos (by omega), dif_pos (by omega)]

private theorem cycleDot_matD_leaf1 (n : Nat) (hn : 4 ≤ n) (W : Cycle n) :
    cycleDot (matD n) W ⟨n - 1, by omega⟩ =
      -2 * (W ⟨n - 1, by omega⟩ : Int) + (W ⟨n - 3, by omega⟩ : Int) := by
  unfold cycleDot
  have h1 : intSumFin (fun j : Fin n => (W j : Int) * (matD n).entry j ⟨n - 1, by omega⟩) =
      intSumFin (fun j : Fin n =>
        (if j.1 = n - 1 then (-2 : Int) * (W j : Int) else 0) +
        (if j.1 = n - 3 then (W j : Int) else 0)) := by
    apply intSumFin_congr; intro j
    unfold matD; dsimp only
    cases Nat.decEq j.1 (n - 1) with
    | isTrue h1 =>
      have hj : j = ⟨n - 1, by omega⟩ := Fin.ext h1
      rw [if_pos hj, if_pos h1, if_neg (by omega)]; omega
    | isFalse h1 =>
      have hne : j ≠ ⟨n - 1, by omega⟩ := fun e => h1 (congrArg Fin.val e)
      rw [if_neg hne, if_neg h1]
      cases Nat.decEq j.1 (n - 3) with
      | isTrue h3 =>
        have hcond : (j.1 + 1 = n - 1 ∧ n - 1 < n - 1) ∨ (n - 1 + 1 = j.1 ∧ j.1 < n - 1) ∨
            (j.1 = n - 3 ∧ n - 1 = n - 1) ∨ (n - 1 = n - 3 ∧ j.1 = n - 1) :=
          Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
        rw [if_pos hcond, if_pos h3]; omega
      | isFalse h3 =>
        have hcond : ¬ ((j.1 + 1 = n - 1 ∧ n - 1 < n - 1) ∨ (n - 1 + 1 = j.1 ∧ j.1 < n - 1) ∨
            (j.1 = n - 3 ∧ n - 1 = n - 1) ∨ (n - 1 = n - 3 ∧ j.1 = n - 1)) := by omega
        rw [if_neg hcond, if_neg h3]; omega
  rw [h1, intSumFin_add, intSumFin_ite_eq, intSumFin_ite_eq, dif_pos (by omega), dif_pos (by omega)]

private theorem cycleDot_zFundD (n : Nat) (hn : 4 ≤ n) (i : Fin n) :
    cycleDot (matD n) (zFundD n) i = if i.1 = 1 then -1 else 0 := by
  have hi := i.2
  cases Nat.decEq i.1 0 with
  | isTrue h0 =>
    have heq : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [heq, cycleDot_matD_zero n hn (zFundD n)]
    unfold zFundD; dsimp only
    rw [if_pos (Or.inl rfl), if_neg (by omega)]; rfl
  | isFalse h0 =>
    cases Nat.decLt i.1 (n - 3) with
    | isTrue hmid =>
      have heq : i = ⟨i.1, by omega⟩ := Fin.ext rfl
      rw [heq, cycleDot_matD_mid n hn (zFundD n) i.1 (by omega) hmid]
      unfold zFundD; dsimp only
      cases Nat.decEq i.1 1 with
      | isTrue h1 =>
        rw [if_pos h1, if_neg (by omega), if_pos (Or.inl (by omega)), if_neg (by omega)]; omega
      | isFalse h1 =>
        rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
    | isFalse hge =>
      cases Nat.decEq i.1 (n - 3) with
      | isTrue h3 =>
        have heq : i = ⟨n - 3, by omega⟩ := Fin.ext h3
        rw [heq, cycleDot_matD_branch n hn (zFundD n)]
        unfold zFundD; dsimp only
        cases Nat.decEq n 4 with
        | isTrue hn4 =>
          subst hn4; rfl
        | isFalse hn4 =>
          rw [if_neg (by omega), if_neg (by omega),
              if_pos (Or.inr (Or.inl rfl)), if_pos (Or.inr (Or.inr rfl)), if_neg (by omega)]; rfl
      | isFalse h3 =>
        cases Nat.decEq i.1 (n - 2) with
        | isTrue h2 =>
          have heq : i = ⟨n - 2, by omega⟩ := Fin.ext h2
          rw [heq, cycleDot_matD_leaf2 n hn (zFundD n)]
          unfold zFundD; dsimp only
          rw [if_pos (Or.inr (Or.inl rfl)), if_neg (by omega), if_neg (by omega)]; rfl
        | isFalse h2 =>
          have h1 : i.1 = n - 1 := by omega
          have heq : i = ⟨n - 1, by omega⟩ := Fin.ext h1
          rw [heq, cycleDot_matD_leaf1 n hn (zFundD n)]
          unfold zFundD; dsimp only
          rw [if_pos (Or.inr (Or.inr rfl)), if_neg (by omega), if_neg (by omega)]; rfl

/-- Discrete concavity helper: if `f(k+1) - f(k) <= f(k) - f(k-1)` for `1 <= k < M`,
    then `M * f(j) >= j * f(M) + (M - j) * f(0)` for all `1 <= j <= M`. -/
private theorem discrete_concavity_bound (f : Nat → Int) (M : Nat)
    (hconc : ∀ k : Nat, 1 ≤ k → k < M → f (k + 1) - f k ≤ f k - f (k - 1)) :
    ∀ j : Nat, 1 ≤ j → j ≤ M →
      (M : Int) * f j ≥ (j : Int) * f M + ((M - j : Nat) : Int) * f 0 := by
  have hstep_le : ∀ a b : Nat, 1 ≤ a → a ≤ b → b ≤ M →
      f b - f (b - 1) ≤ f a - f (a - 1) := by
    intro a b ha hab hbM
    have hgo : ∀ d : Nat, a + d ≤ M → f (a + d) - f (a + d - 1) ≤ f a - f (a - 1) := by
      intro d
      induction d with
      | zero => intro _; exact Int.le_refl _
      | succ d' ih =>
        intro hd
        have h1 := hconc (a + d') (by omega) (by omega)
        have h2 := ih (by omega)
        have e1 : a + (d' + 1) = (a + d') + 1 := by omega
        have e2 : a + d' + 1 - 1 = a + d' := by omega
        rw [e1, e2]
        omega
    have hb_eq : b = a + (b - a) := by omega
    rw [hb_eq]
    exact hgo (b - a) (by omega)
  intro j hj1 hjM
  let delta : Int := f j - f (j - 1)
  have hleft : (j : Int) * delta ≤ f j - f 0 := by
    have hgo : ∀ t : Nat, t ≤ j → (t : Int) * delta ≤ f t - f 0 := by
      intro t
      induction t with
      | zero => intro _; omega
      | succ t' ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 : delta ≤ f (t' + 1) - f t' := by
          have := hstep_le (t' + 1) j (by omega) ht hjM
          have e : t' + 1 - 1 = t' := by omega
          rw [e] at this
          exact this
        have ht1 : ((t' + 1 : Nat) : Int) = (t' : Int) + 1 := by omega
        rw [ht1, Int.add_mul, Int.one_mul]
        omega
    exact hgo j (Nat.le_refl j)
  have hright : f M - f j ≤ ((M - j : Nat) : Int) * delta := by
    have hgo : ∀ d : Nat, j + d ≤ M → f (j + d) - f j ≤ (d : Int) * delta := by
      intro d
      induction d with
      | zero => intro _; rw [Nat.add_zero]; omega
      | succ d' ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 : f (j + d' + 1) - f (j + d') ≤ delta := by
          have := hstep_le j (j + d' + 1) hj1 (by omega) (by omega)
          have e : j + d' + 1 - 1 = j + d' := by omega
          rw [e] at this
          exact this
        have hd1 : ((d' + 1 : Nat) : Int) = (d' : Int) + 1 := by omega
        have e2 : j + (d' + 1) = j + d' + 1 := by omega
        rw [hd1, e2, Int.add_mul, Int.one_mul]
        omega
    have hM_eq : M = j + (M - j) := by omega
    have h := hgo (M - j) (by omega)
    rw [← hM_eq] at h
    exact h
  have h1 := Int.mul_le_mul_of_nonneg_left hleft (by omega : (0 : Int) ≤ ((M - j : Nat) : Int))
  have h2 := Int.mul_le_mul_of_nonneg_left hright (by omega : (0 : Int) ≤ (j : Int))
  have hmid : (j : Int) * (((M - j : Nat) : Int) * delta) =
      ((M - j : Nat) : Int) * ((j : Int) * delta) := by
    rw [← Int.mul_assoc, Int.mul_comm (j : Int), Int.mul_assoc]
  have hcomb : (j : Int) * (f M - f j) ≤ ((M - j : Nat) : Int) * (f j - f 0) :=
    Int.le_trans h2 (by rw [hmid]; exact h1)
  rw [Int.mul_sub, Int.mul_sub] at hcomb
  have hMsum : (M : Int) = (j : Int) + ((M - j : Nat) : Int) := by omega
  rw [hMsum, Int.add_mul]
  omega

private theorem matD_fundamental (n : Nat) (hn : 4 ≤ n) :
    IsFundamentalCycle (matD n) (zFundD n) := by
  refine ⟨⟨⟨0, by omega⟩, by unfold zFundD; dsimp only; rw [if_pos (Or.inl rfl)]; omega⟩, ?_, ?_⟩
  · intro i
    rw [cycleDot_zFundD n hn i]
    cases Nat.decEq i.1 1 with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega
  · intro W hWpos hWanti i
    have hpos_all : ∀ j : Fin n, 1 ≤ W j :=
      antinef_pos_of_connected (matD n) (matD_connected n hn) W hWpos hWanti
    unfold zFundD
    cases (inferInstance : Decidable (i.1 = 0 ∨ i.1 = n - 2 ∨ i.1 = n - 1)) with
    | isTrue hleaf => rw [if_pos hleaf]; exact hpos_all i
    | isFalse hmid =>
      rw [if_neg hmid]
      have hbr : 2 ≤ W ⟨n - 3, by omega⟩ := by
        have hdot := hWanti ⟨n - 3, by omega⟩
        rw [cycleDot_matD_branch n hn W] at hdot
        have h4 := hpos_all ⟨n - 4, by omega⟩
        have h2 := hpos_all ⟨n - 2, by omega⟩
        have h1 := hpos_all ⟨n - 1, by omega⟩
        omega
      let f : Nat → Int := fun k => if h : k < n then (W ⟨k, h⟩ : Int) else 0
      have hconc : ∀ k : Nat, 1 ≤ k → k < n - 3 → f (k + 1) - f k ≤ f k - f (k - 1) := by
        intro k hk1 hk2
        have hdot := hWanti ⟨k, by omega⟩
        rw [cycleDot_matD_mid n hn W k hk1 hk2] at hdot
        dsimp only [f]
        rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
        omega
      have hbound := discrete_concavity_bound f (n - 3) hconc i.1 (by omega) (by omega)
      dsimp only [f] at hbound
      rw [dif_pos i.2, dif_pos (by omega), dif_pos (by omega)] at hbound
      have h0 : (1 : Int) ≤ (W ⟨0, by omega⟩ : Int) := by have := hpos_all ⟨0, by omega⟩; omega
      have hbr' : (2 : Int) ≤ (W ⟨n - 3, by omega⟩ : Int) := by omega
      have h1 : (i.1 : Int) * 2 ≤ (i.1 : Int) * (W ⟨n - 3, by omega⟩ : Int) :=
        Int.mul_le_mul_of_nonneg_left hbr' (by omega)
      have h2 : (((n - 3) - i.1 : Nat) : Int) * 1 ≤ (((n - 3) - i.1 : Nat) : Int) * (W ⟨0, by omega⟩ : Int) :=
        Int.mul_le_mul_of_nonneg_left h0 (by omega)
      have hW_eta : W ⟨i.1, i.2⟩ = W i := rfl
      rw [hW_eta] at hbound
      have hstrict : ((n - 3 : Nat) : Int) < ((n - 3 : Nat) : Int) * (W i : Int) := by omega
      cases Nat.decLt (W i) 2 with
      | isFalse hge2 => omega
      | isTrue hlt2 =>
        have hW1 : (W i : Int) = 1 := by have := hpos_all i; omega
        rw [hW1, Int.mul_one] at hstrict
        omega

private theorem matD_selfInt (n : Nat) (hn : 4 ≤ n) :
    cycleSelfInt (matD n) (zFundD n) = -2 := by
  unfold cycleSelfInt
  have h1 : intSumFin (fun i : Fin n => (zFundD n i : Int) * cycleDot (matD n) (zFundD n) i) =
      intSumFin (fun i : Fin n => if i.1 = 1 then (-2 : Int) else 0) := by
    apply intSumFin_congr; intro i
    rw [cycleDot_zFundD n hn i]
    cases Nat.decEq i.1 1 with
    | isTrue h1 =>
      rw [if_pos h1, if_pos h1]
      unfold zFundD; rw [if_neg (by omega)]; rfl
    | isFalse h1 =>
      rw [if_neg h1, if_neg h1, Int.mul_zero]
  rw [h1, intSumFin_ite_eq, dif_pos (by omega)]

private theorem matD_not_reduced (n : Nat) (hn : 4 ≤ n) :
    ¬ IsFundamentalCycle (matD n) (onesCycle n) := by
  intro h
  have hdot := h.2.1 ⟨n - 3, by omega⟩
  rw [cycleDot_matD_branch n hn (onesCycle n)] at hdot
  unfold onesCycle at hdot
  omega

private theorem adj_of_pair {n : Nat} {M : IntMatrix n} {a b : Fin n}
    (h : a ≠ b ∧ 1 ≤ M.entry a b) : Adj M a b := h

private theorem matE6_connected : IsConnected matE6 := by
  apply connected_of_root matE6 ⟨0, by omega⟩
  have r0 : ReachableIn matE6 0 ⟨0, by omega⟩ ⟨0, by omega⟩ := rfl
  have r1 : ReachableIn matE6 1 ⟨0, by omega⟩ ⟨1, by omega⟩ := Or.inr ⟨⟨0, by omega⟩, r0, adj_of_pair (by decide)⟩
  have r2 : ReachableIn matE6 2 ⟨0, by omega⟩ ⟨2, by omega⟩ := Or.inr ⟨⟨1, by omega⟩, r1, adj_of_pair (by decide)⟩
  have r3 : ReachableIn matE6 3 ⟨0, by omega⟩ ⟨3, by omega⟩ := Or.inr ⟨⟨2, by omega⟩, r2, adj_of_pair (by decide)⟩
  have r4 : ReachableIn matE6 4 ⟨0, by omega⟩ ⟨4, by omega⟩ := Or.inr ⟨⟨3, by omega⟩, r3, adj_of_pair (by decide)⟩
  have r5 : ReachableIn matE6 3 ⟨0, by omega⟩ ⟨5, by omega⟩ := Or.inr ⟨⟨2, by omega⟩, r2, adj_of_pair (by decide)⟩
  intro v
  match v with
  | ⟨0, _⟩ => exact ⟨0, r0⟩
  | ⟨1, _⟩ => exact ⟨1, r1⟩
  | ⟨2, _⟩ => exact ⟨2, r2⟩
  | ⟨3, _⟩ => exact ⟨3, r3⟩
  | ⟨4, _⟩ => exact ⟨4, r4⟩
  | ⟨5, _⟩ => exact ⟨3, r5⟩

private theorem matE6_fundamental : IsFundamentalCycle matE6 zFundE6 := by
  refine ⟨⟨⟨0, by omega⟩, by decide⟩, fun i => by revert i; decide, ?_⟩
  intro W hWpos hWanti i
  have hpos := antinef_pos_of_connected matE6 matE6_connected W hWpos hWanti
  have p0 := hpos ⟨0, by omega⟩; have p1 := hpos ⟨1, by omega⟩
  have p2 := hpos ⟨2, by omega⟩; have p3 := hpos ⟨3, by omega⟩
  have p4 := hpos ⟨4, by omega⟩; have p5 := hpos ⟨5, by omega⟩
  have a0 : (W ⟨0, by omega⟩ : Int) * (-2) + ((W ⟨1, by omega⟩ : Int) * 1 + ((W ⟨2, by omega⟩ : Int) * 0 + ((W ⟨3, by omega⟩ : Int) * 0 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 0 + 0))))) ≤ 0 := hWanti ⟨0, by omega⟩
  have a1 : (W ⟨0, by omega⟩ : Int) * 1 + ((W ⟨1, by omega⟩ : Int) * (-2) + ((W ⟨2, by omega⟩ : Int) * 1 + ((W ⟨3, by omega⟩ : Int) * 0 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 0 + 0))))) ≤ 0 := hWanti ⟨1, by omega⟩
  have a2 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 1 + ((W ⟨2, by omega⟩ : Int) * (-2) + ((W ⟨3, by omega⟩ : Int) * 1 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 1 + 0))))) ≤ 0 := hWanti ⟨2, by omega⟩
  have a3 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 1 + ((W ⟨3, by omega⟩ : Int) * (-2) + ((W ⟨4, by omega⟩ : Int) * 1 + ((W ⟨5, by omega⟩ : Int) * 0 + 0))))) ≤ 0 := hWanti ⟨3, by omega⟩
  have a4 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 0 + ((W ⟨3, by omega⟩ : Int) * 1 + ((W ⟨4, by omega⟩ : Int) * (-2) + ((W ⟨5, by omega⟩ : Int) * 0 + 0))))) ≤ 0 := hWanti ⟨4, by omega⟩
  have a5 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 1 + ((W ⟨3, by omega⟩ : Int) * 0 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * (-2) + 0))))) ≤ 0 := hWanti ⟨5, by omega⟩
  have hc2 : 2 ≤ W ⟨2, by omega⟩ := by omega
  have hb2 : 2 ≤ W ⟨1, by omega⟩ := by omega
  have hd2 : 2 ≤ W ⟨3, by omega⟩ := by omega
  have hc3 : 3 ≤ W ⟨2, by omega⟩ := by omega
  have hf2 : 2 ≤ W ⟨5, by omega⟩ := by omega
  rcases i with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact p0
  | 1, _ => exact hb2
  | 2, _ => exact hc3
  | 3, _ => exact hd2
  | 4, _ => exact p4
  | 5, _ => exact hf2

private theorem matE7_connected : IsConnected matE7 := by
  apply connected_of_root matE7 ⟨0, by omega⟩
  have r0 : ReachableIn matE7 0 ⟨0, by omega⟩ ⟨0, by omega⟩ := rfl
  have r1 : ReachableIn matE7 1 ⟨0, by omega⟩ ⟨1, by omega⟩ := Or.inr ⟨⟨0, by omega⟩, r0, adj_of_pair (by decide)⟩
  have r2 : ReachableIn matE7 2 ⟨0, by omega⟩ ⟨2, by omega⟩ := Or.inr ⟨⟨1, by omega⟩, r1, adj_of_pair (by decide)⟩
  have r3 : ReachableIn matE7 3 ⟨0, by omega⟩ ⟨3, by omega⟩ := Or.inr ⟨⟨2, by omega⟩, r2, adj_of_pair (by decide)⟩
  have r4 : ReachableIn matE7 4 ⟨0, by omega⟩ ⟨4, by omega⟩ := Or.inr ⟨⟨3, by omega⟩, r3, adj_of_pair (by decide)⟩
  have r5 : ReachableIn matE7 5 ⟨0, by omega⟩ ⟨5, by omega⟩ := Or.inr ⟨⟨4, by omega⟩, r4, adj_of_pair (by decide)⟩
  have r6 : ReachableIn matE7 4 ⟨0, by omega⟩ ⟨6, by omega⟩ := Or.inr ⟨⟨3, by omega⟩, r3, adj_of_pair (by decide)⟩
  intro v
  match v with
  | ⟨0, _⟩ => exact ⟨0, r0⟩
  | ⟨1, _⟩ => exact ⟨1, r1⟩
  | ⟨2, _⟩ => exact ⟨2, r2⟩
  | ⟨3, _⟩ => exact ⟨3, r3⟩
  | ⟨4, _⟩ => exact ⟨4, r4⟩
  | ⟨5, _⟩ => exact ⟨5, r5⟩
  | ⟨6, _⟩ => exact ⟨4, r6⟩

private theorem matE7_fundamental : IsFundamentalCycle matE7 zFundE7 := by
  refine ⟨⟨⟨0, by omega⟩, by decide⟩, fun i => by revert i; decide, ?_⟩
  intro W hWpos hWanti i
  have hpos := antinef_pos_of_connected matE7 matE7_connected W hWpos hWanti
  have p0 := hpos ⟨0, by omega⟩; have p1 := hpos ⟨1, by omega⟩
  have p2 := hpos ⟨2, by omega⟩; have p3 := hpos ⟨3, by omega⟩
  have p4 := hpos ⟨4, by omega⟩; have p5 := hpos ⟨5, by omega⟩
  have p6 := hpos ⟨6, by omega⟩
  have a0 : (W ⟨0, by omega⟩ : Int) * (-2) + ((W ⟨1, by omega⟩ : Int) * 1 + ((W ⟨2, by omega⟩ : Int) * 0 + ((W ⟨3, by omega⟩ : Int) * 0 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 0 + ((W ⟨6, by omega⟩ : Int) * 0 + 0)))))) ≤ 0 := hWanti ⟨0, by omega⟩
  have a1 : (W ⟨0, by omega⟩ : Int) * 1 + ((W ⟨1, by omega⟩ : Int) * (-2) + ((W ⟨2, by omega⟩ : Int) * 1 + ((W ⟨3, by omega⟩ : Int) * 0 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 0 + ((W ⟨6, by omega⟩ : Int) * 0 + 0)))))) ≤ 0 := hWanti ⟨1, by omega⟩
  have a2 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 1 + ((W ⟨2, by omega⟩ : Int) * (-2) + ((W ⟨3, by omega⟩ : Int) * 1 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 0 + ((W ⟨6, by omega⟩ : Int) * 0 + 0)))))) ≤ 0 := hWanti ⟨2, by omega⟩
  have a3 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 1 + ((W ⟨3, by omega⟩ : Int) * (-2) + ((W ⟨4, by omega⟩ : Int) * 1 + ((W ⟨5, by omega⟩ : Int) * 0 + ((W ⟨6, by omega⟩ : Int) * 1 + 0)))))) ≤ 0 := hWanti ⟨3, by omega⟩
  have a4 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 0 + ((W ⟨3, by omega⟩ : Int) * 1 + ((W ⟨4, by omega⟩ : Int) * (-2) + ((W ⟨5, by omega⟩ : Int) * 1 + ((W ⟨6, by omega⟩ : Int) * 0 + 0)))))) ≤ 0 := hWanti ⟨4, by omega⟩
  have a5 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 0 + ((W ⟨3, by omega⟩ : Int) * 0 + ((W ⟨4, by omega⟩ : Int) * 1 + ((W ⟨5, by omega⟩ : Int) * (-2) + ((W ⟨6, by omega⟩ : Int) * 0 + 0)))))) ≤ 0 := hWanti ⟨5, by omega⟩
  have a6 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 0 + ((W ⟨3, by omega⟩ : Int) * 1 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 0 + ((W ⟨6, by omega⟩ : Int) * (-2) + 0)))))) ≤ 0 := hWanti ⟨6, by omega⟩
  have hd2 : 2 ≤ W ⟨3, by omega⟩ := by omega
  have hc2 : 2 ≤ W ⟨2, by omega⟩ := by omega
  have he2 : 2 ≤ W ⟨4, by omega⟩ := by omega
  have hd3 : 3 ≤ W ⟨3, by omega⟩ := by omega
  have hg2 : 2 ≤ W ⟨6, by omega⟩ := by omega
  have hb2 : 2 ≤ W ⟨1, by omega⟩ := by omega
  have hc3 : 3 ≤ W ⟨2, by omega⟩ := by omega
  have hd4 : 4 ≤ W ⟨3, by omega⟩ := by omega
  have he3 : 3 ≤ W ⟨4, by omega⟩ := by omega
  have hf2 : 2 ≤ W ⟨5, by omega⟩ := by omega
  rcases i with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact p0
  | 1, _ => exact hb2
  | 2, _ => exact hc3
  | 3, _ => exact hd4
  | 4, _ => exact he3
  | 5, _ => exact hf2
  | 6, _ => exact hg2

private theorem matE8_connected : IsConnected matE8 := by
  apply connected_of_root matE8 ⟨0, by omega⟩
  have r0 : ReachableIn matE8 0 ⟨0, by omega⟩ ⟨0, by omega⟩ := rfl
  have r1 : ReachableIn matE8 1 ⟨0, by omega⟩ ⟨1, by omega⟩ := Or.inr ⟨⟨0, by omega⟩, r0, adj_of_pair (by decide)⟩
  have r2 : ReachableIn matE8 2 ⟨0, by omega⟩ ⟨2, by omega⟩ := Or.inr ⟨⟨1, by omega⟩, r1, adj_of_pair (by decide)⟩
  have r3 : ReachableIn matE8 3 ⟨0, by omega⟩ ⟨3, by omega⟩ := Or.inr ⟨⟨2, by omega⟩, r2, adj_of_pair (by decide)⟩
  have r4 : ReachableIn matE8 4 ⟨0, by omega⟩ ⟨4, by omega⟩ := Or.inr ⟨⟨3, by omega⟩, r3, adj_of_pair (by decide)⟩
  have r5 : ReachableIn matE8 5 ⟨0, by omega⟩ ⟨5, by omega⟩ := Or.inr ⟨⟨4, by omega⟩, r4, adj_of_pair (by decide)⟩
  have r6 : ReachableIn matE8 6 ⟨0, by omega⟩ ⟨6, by omega⟩ := Or.inr ⟨⟨5, by omega⟩, r5, adj_of_pair (by decide)⟩
  have r7 : ReachableIn matE8 3 ⟨0, by omega⟩ ⟨7, by omega⟩ := Or.inr ⟨⟨2, by omega⟩, r2, adj_of_pair (by decide)⟩
  intro v
  match v with
  | ⟨0, _⟩ => exact ⟨0, r0⟩
  | ⟨1, _⟩ => exact ⟨1, r1⟩
  | ⟨2, _⟩ => exact ⟨2, r2⟩
  | ⟨3, _⟩ => exact ⟨3, r3⟩
  | ⟨4, _⟩ => exact ⟨4, r4⟩
  | ⟨5, _⟩ => exact ⟨5, r5⟩
  | ⟨6, _⟩ => exact ⟨6, r6⟩
  | ⟨7, _⟩ => exact ⟨3, r7⟩

private theorem matE8_fundamental : IsFundamentalCycle matE8 zFundE8 := by
  refine ⟨⟨⟨0, by omega⟩, by decide⟩, fun i => by revert i; decide, ?_⟩
  intro W hWpos hWanti i
  have hpos := antinef_pos_of_connected matE8 matE8_connected W hWpos hWanti
  have p0 := hpos ⟨0, by omega⟩; have p1 := hpos ⟨1, by omega⟩
  have p2 := hpos ⟨2, by omega⟩; have p3 := hpos ⟨3, by omega⟩
  have p4 := hpos ⟨4, by omega⟩; have p5 := hpos ⟨5, by omega⟩
  have p6 := hpos ⟨6, by omega⟩; have p7 := hpos ⟨7, by omega⟩
  have a0 : (W ⟨0, by omega⟩ : Int) * (-2) + ((W ⟨1, by omega⟩ : Int) * 1 + ((W ⟨2, by omega⟩ : Int) * 0 + ((W ⟨3, by omega⟩ : Int) * 0 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 0 + ((W ⟨6, by omega⟩ : Int) * 0 + ((W ⟨7, by omega⟩ : Int) * 0 + 0))))))) ≤ 0 := hWanti ⟨0, by omega⟩
  have a1 : (W ⟨0, by omega⟩ : Int) * 1 + ((W ⟨1, by omega⟩ : Int) * (-2) + ((W ⟨2, by omega⟩ : Int) * 1 + ((W ⟨3, by omega⟩ : Int) * 0 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 0 + ((W ⟨6, by omega⟩ : Int) * 0 + ((W ⟨7, by omega⟩ : Int) * 0 + 0))))))) ≤ 0 := hWanti ⟨1, by omega⟩
  have a2 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 1 + ((W ⟨2, by omega⟩ : Int) * (-2) + ((W ⟨3, by omega⟩ : Int) * 1 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 0 + ((W ⟨6, by omega⟩ : Int) * 0 + ((W ⟨7, by omega⟩ : Int) * 1 + 0))))))) ≤ 0 := hWanti ⟨2, by omega⟩
  have a3 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 1 + ((W ⟨3, by omega⟩ : Int) * (-2) + ((W ⟨4, by omega⟩ : Int) * 1 + ((W ⟨5, by omega⟩ : Int) * 0 + ((W ⟨6, by omega⟩ : Int) * 0 + ((W ⟨7, by omega⟩ : Int) * 0 + 0))))))) ≤ 0 := hWanti ⟨3, by omega⟩
  have a4 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 0 + ((W ⟨3, by omega⟩ : Int) * 1 + ((W ⟨4, by omega⟩ : Int) * (-2) + ((W ⟨5, by omega⟩ : Int) * 1 + ((W ⟨6, by omega⟩ : Int) * 0 + ((W ⟨7, by omega⟩ : Int) * 0 + 0))))))) ≤ 0 := hWanti ⟨4, by omega⟩
  have a5 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 0 + ((W ⟨3, by omega⟩ : Int) * 0 + ((W ⟨4, by omega⟩ : Int) * 1 + ((W ⟨5, by omega⟩ : Int) * (-2) + ((W ⟨6, by omega⟩ : Int) * 1 + ((W ⟨7, by omega⟩ : Int) * 0 + 0))))))) ≤ 0 := hWanti ⟨5, by omega⟩
  have a6 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 0 + ((W ⟨3, by omega⟩ : Int) * 0 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 1 + ((W ⟨6, by omega⟩ : Int) * (-2) + ((W ⟨7, by omega⟩ : Int) * 0 + 0))))))) ≤ 0 := hWanti ⟨6, by omega⟩
  have a7 : (W ⟨0, by omega⟩ : Int) * 0 + ((W ⟨1, by omega⟩ : Int) * 0 + ((W ⟨2, by omega⟩ : Int) * 1 + ((W ⟨3, by omega⟩ : Int) * 0 + ((W ⟨4, by omega⟩ : Int) * 0 + ((W ⟨5, by omega⟩ : Int) * 0 + ((W ⟨6, by omega⟩ : Int) * 0 + ((W ⟨7, by omega⟩ : Int) * (-2) + 0))))))) ≤ 0 := hWanti ⟨7, by omega⟩
  have hc2 : 2 ≤ W ⟨2, by omega⟩ := by omega
  have hb2 : 2 ≤ W ⟨1, by omega⟩ := by omega
  have hd2 : 2 ≤ W ⟨3, by omega⟩ := by omega
  have hc3 : 3 ≤ W ⟨2, by omega⟩ := by omega
  have hh2 : 2 ≤ W ⟨7, by omega⟩ := by omega
  have he2 : 2 ≤ W ⟨4, by omega⟩ := by omega
  have hd3 : 3 ≤ W ⟨3, by omega⟩ := by omega
  have hc4 : 4 ≤ W ⟨2, by omega⟩ := by omega
  have hb3 : 3 ≤ W ⟨1, by omega⟩ := by omega
  have ha2 : 2 ≤ W ⟨0, by omega⟩ := by omega
  have hf2 : 2 ≤ W ⟨5, by omega⟩ := by omega
  have he3 : 3 ≤ W ⟨4, by omega⟩ := by omega
  have hd4 : 4 ≤ W ⟨3, by omega⟩ := by omega
  have hc5 : 5 ≤ W ⟨2, by omega⟩ := by omega
  have hh3 : 3 ≤ W ⟨7, by omega⟩ := by omega
  have hb4 : 4 ≤ W ⟨1, by omega⟩ := by omega
  have hc6 : 6 ≤ W ⟨2, by omega⟩ := by omega
  have hd5 : 5 ≤ W ⟨3, by omega⟩ := by omega
  have he4 : 4 ≤ W ⟨4, by omega⟩ := by omega
  have hf3 : 3 ≤ W ⟨5, by omega⟩ := by omega
  have hg2 : 2 ≤ W ⟨6, by omega⟩ := by omega
  rcases i with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact ha2
  | 1, _ => exact hb4
  | 2, _ => exact hc6
  | 3, _ => exact hd5
  | 4, _ => exact he4
  | 5, _ => exact hf3
  | 6, _ => exact hg2
  | 7, _ => exact hh3

private theorem prove_part2 : Part2ADECrepantClassification := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hconn := matA_connected n hn
    have hcrep := matA_crepant n
    have hfund : IsFundamentalCycle (matA n) (onesCycle n) := by
      rw [ones_fundamental_iff hn (matA n) hconn]
      intro i
      rw [hcrep.1 i, matA_offDiagSum]
      cases Nat.decLt 0 i.1 <;> cases Nat.decLt (i.1 + 1) n <;> simp_all
    exact ⟨hconn, hcrep, hfund, matA_selfInt n hn⟩
  · intro n hn
    exact ⟨matD_connected n hn, matD_crepant n, matD_fundamental n hn,
           matD_selfInt n hn, matD_not_reduced n hn⟩
  · refine ⟨matE6_connected, ⟨by decide, by decide⟩, matE6_fundamental, by decide, rfl, ?_⟩
    intro h; have h2 := h.2.1 ⟨2, by omega⟩; revert h2; decide
  · refine ⟨matE7_connected, ⟨by decide, by decide⟩, matE7_fundamental, by decide, rfl, ?_⟩
    intro h; have h3 := h.2.1 ⟨3, by omega⟩; revert h3; decide
  · refine ⟨matE8_connected, ⟨by decide, by decide⟩, matE8_fundamental, by decide, rfl, ?_⟩
    intro h; have h2 := h.2.1 ⟨2, by omega⟩; revert h2; decide

/-! ### Part 3 Proofs: Explicit Blowup Fiber Rings (`D_4` Non-Reduced vs `A_1` Integral Domain) -/

private theorem polyCoeff_add (p q : IntPoly) :
    ∀ k : Nat, polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k := by
  induction p generalizing q with
  | nil =>
    intro k; dsimp only [polyAdd, polyCoeff]; omega
  | cons a ps ih =>
    cases q with
    | nil =>
      intro k; dsimp only [polyAdd, polyCoeff]; omega
    | cons b qs =>
      intro k
      cases k with
      | zero => rfl
      | succ k' => exact ih qs k'

private theorem polyCoeff_scale (c : Int) (p : IntPoly) :
    ∀ k : Nat, polyCoeff (polyScale c p) k = c * polyCoeff p k := by
  induction p with
  | nil =>
    intro k; dsimp only [polyScale, polyCoeff]; omega
  | cons a ps ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem polyCoeff_mul (p q : IntPoly) :
    ∀ k : Nat, polyCoeff (polyMul p q) k =
      intSumFin (fun i : Fin (k + 1) => polyCoeff p i.1 * polyCoeff q (k - i.1)) := by
  induction p with
  | nil =>
    intro k
    dsimp only [polyMul, polyCoeff]
    symm
    apply intSumFin_zero; intro i
    exact Int.zero_mul _
  | cons a ps ih =>
    intro k
    dsimp only [polyMul]
    rw [polyCoeff_add, polyCoeff_scale]
    cases k with
    | zero =>
      change a * polyCoeff q 0 + 0 = a * polyCoeff q 0 + 0
      rfl
    | succ k' =>
      change a * polyCoeff q (k' + 1) + polyCoeff (polyMul ps q) k' =
        a * polyCoeff q (k' + 1 - 0) +
          intSumFin (fun i : Fin (k' + 1) => polyCoeff ps i.1 * polyCoeff q (k' + 1 - (i.1 + 1)))
      rw [ih k', Nat.sub_zero]
      congr 1
      apply intSumFin_congr; intro i
      have e : k' + 1 - (i.1 + 1) = k' - i.1 := by omega
      rw [e]

private theorem intSumFin_succ {m : Nat} (f : Fin (m + 1) → Int) :
    intSumFin f = f ⟨0, Nat.zero_lt_succ m⟩ + intSumFin (fun j : Fin m => f j.succ) := rfl

private theorem intSumFin_rev {n : Nat} (f : Fin n → Int) :
    intSumFin f = intSumFin (fun i : Fin n => f ⟨n - 1 - i.1, by have := i.2; omega⟩) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hsplit := intSumFin_split_at (fun i : Fin (m + 1) => f ⟨m - i.1, by have := i.2; omega⟩) ⟨m, Nat.lt_succ_self m⟩
    have hlast : f ⟨m - m, by omega⟩ = f ⟨0, Nat.zero_lt_succ m⟩ := by
      congr 1; apply Fin.ext; dsimp only; omega
    have hrem : intSumFin (fun j : Fin (m + 1) =>
        if j = ⟨m, Nat.lt_succ_self m⟩ then 0 else f ⟨m - j.1, by have := j.2; omega⟩) =
        intSumFin (fun j : Fin m => f ⟨m - j.1, by have := j.2; omega⟩) := by
      have hgo : ∀ (t : Nat) (g : Fin (t + 1) → Int),
          intSumFin (fun j : Fin (t + 1) => if j = ⟨t, Nat.lt_succ_self t⟩ then 0 else g j) =
          intSumFin (fun j : Fin t => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
        intro t
        induction t with
        | zero =>
          intro g; dsimp only [intSumFin]; rw [if_pos rfl]; rfl
        | succ t' iht =>
          intro g
          rw [intSumFin_succ (fun j : Fin (t' + 2) => if j = ⟨t' + 1, Nat.lt_succ_self (t' + 1)⟩ then 0 else g j)]
          rw [intSumFin_succ (fun j : Fin (t' + 1) => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)]
          have hne : (⟨0, Nat.zero_lt_succ (t' + 1)⟩ : Fin (t' + 2)) ≠ ⟨t' + 1, Nat.lt_succ_self (t' + 1)⟩ :=
            Fin.ne_of_val_ne (by dsimp only; omega)
          rw [if_neg hne]
          congr 1
          have hcongr : intSumFin (fun j : Fin (t' + 1) =>
              if j.succ = ⟨t' + 1, Nat.lt_succ_self (t' + 1)⟩ then 0 else g j.succ) =
              intSumFin (fun j : Fin (t' + 1) =>
              if j = ⟨t', Nat.lt_succ_self t'⟩ then 0 else g j.succ) := by
            apply intSumFin_congr; intro j
            cases decEq j ⟨t', Nat.lt_succ_self t'⟩ with
            | isTrue hj =>
              have hj' : j.succ = ⟨t' + 1, Nat.lt_succ_self (t' + 1)⟩ := Fin.ext (by dsimp only [Fin.succ]; rw [hj])
              rw [if_pos hj', if_pos hj]
            | isFalse hj =>
              have hj' : j.succ ≠ ⟨t' + 1, Nat.lt_succ_self (t' + 1)⟩ := fun e =>
                hj (Fin.ext (by have hval := congrArg Fin.val e; change j.1 + 1 = t' + 1 at hval; change j.1 = t'; omega))
              rw [if_neg hj', if_neg hj]
          rw [hcongr, iht (fun j => g j.succ)]
          rfl
      exact hgo m (fun j => f ⟨m - j.1, by have := j.2; omega⟩)
    have hsucc : intSumFin (fun j : Fin m => f j.succ) =
        intSumFin (fun j : Fin m => f ⟨m - j.1, by have := j.2; omega⟩) := by
      rw [ih (fun j : Fin m => f j.succ)]
      apply intSumFin_congr; intro j
      congr 1; apply Fin.ext; dsimp only [Fin.succ]; have := j.2; omega
    have hnorm : intSumFin (fun i : Fin (m + 1) => f ⟨m + 1 - 1 - i.1, by have := i.2; omega⟩) =
        intSumFin (fun i : Fin (m + 1) => f ⟨m - i.1, by have := i.2; omega⟩) := by
      apply intSumFin_congr; intro i; rfl
    dsimp only at hsplit
    rw [hnorm, hsplit, hlast, hrem, ← hsucc]
    rfl

private theorem polyMul_comm (p q : IntPoly) : polyEq (polyMul p q) (polyMul q p) := by
  intro k
  rw [polyCoeff_mul p q k, polyCoeff_mul q p k, intSumFin_rev]
  apply intSumFin_congr; intro i
  have hi := i.2
  have e1 : k + 1 - 1 - i.1 = k - i.1 := by omega
  have e2 : k - (k - i.1) = i.1 := by omega
  dsimp only
  rw [e1, e2, Int.mul_comm]

private theorem polyMul_add_left (p q r : IntPoly) :
    polyEq (polyMul p (polyAdd q r)) (polyAdd (polyMul p q) (polyMul p r)) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_add, polyCoeff_mul, polyCoeff_mul, ← intSumFin_add]
  apply intSumFin_congr; intro i
  rw [polyCoeff_add, Int.mul_add]

private theorem polyMul_add_right (p q r : IntPoly) :
    polyEq (polyMul (polyAdd p q) r) (polyAdd (polyMul p r) (polyMul q r)) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_add, polyCoeff_mul, polyCoeff_mul, ← intSumFin_add]
  apply intSumFin_congr; intro i
  rw [polyCoeff_add, Int.add_mul]

private theorem intSumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    c * intSumFin f = intSumFin (fun i => c * f i) := by
  induction n with
  | zero => dsimp only [intSumFin]; exact Int.mul_zero c
  | succ m ih =>
    dsimp only [intSumFin]
    rw [Int.mul_add, ih]

private theorem intSumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    intSumFin f * c = intSumFin (fun i => f i * c) := by
  induction n with
  | zero => dsimp only [intSumFin]; exact Int.zero_mul c
  | succ m ih =>
    dsimp only [intSumFin]
    rw [Int.add_mul, ih]

private theorem intSumFin_swap {m n : Nat} (F : Fin m → Fin n → Int) :
    intSumFin (fun i => intSumFin (fun j => F i j)) =
    intSumFin (fun j => intSumFin (fun i => F i j)) := by
  induction m with
  | zero => dsimp only [intSumFin]; exact (intSumFin_zero _ (fun _ => rfl)).symm
  | succ m' ih =>
    dsimp only [intSumFin]
    rw [ih (fun i j => F i.succ j), ← intSumFin_add]

private theorem polyMul_assoc (p q r : IntPoly) :
    polyEq (polyMul (polyMul p q) r) (polyMul p (polyMul q r)) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  have hL : intSumFin (fun s : Fin (k + 1) => polyCoeff (polyMul p q) s.1 * polyCoeff r (k - s.1)) =
      intSumFin (fun i : Fin (k + 1) => intSumFin (fun j : Fin (k + 1) =>
        if i.1 + j.1 ≤ k then polyCoeff p i.1 * polyCoeff q j.1 * polyCoeff r (k - (i.1 + j.1)) else 0)) := by
    have hstep1 : ∀ s : Fin (k + 1),
        polyCoeff (polyMul p q) s.1 * polyCoeff r (k - s.1) =
        intSumFin (fun i : Fin (k + 1) =>
          if i.1 ≤ s.1 then polyCoeff p i.1 * polyCoeff q (s.1 - i.1) * polyCoeff r (k - s.1) else 0) := by
      intro s
      rw [polyCoeff_mul, intSumFin_mul_right]
      have hpad : ∀ (a b : Nat) (h : a ≤ b) (g : Nat → Int),
          intSumFin (fun i : Fin (a + 1) => g i.1) =
          intSumFin (fun i : Fin (b + 1) => if i.1 ≤ a then g i.1 else 0) := by
        intro a b hab g
        induction a generalizing b g with
        | zero =>
          have h0 : intSumFin (fun i : Fin (b + 1) => if i.1 ≤ 0 then g i.1 else 0) =
              intSumFin (fun i : Fin (b + 1) => if i.1 = 0 then g i.1 else 0) := by
            apply intSumFin_congr; intro i
            cases Nat.decEq i.1 0 with
            | isTrue e => rw [if_pos (by omega), if_pos e]
            | isFalse e => rw [if_neg (by omega), if_neg e]
          rw [h0, intSumFin_ite_eq, dif_pos (Nat.zero_lt_succ b)]
          dsimp only [intSumFin]; omega
        | succ a' iha =>
          cases b with
          | zero => omega
          | succ b' =>
            rw [intSumFin_succ (fun i : Fin (a' + 2) => g i.1)]
            rw [intSumFin_succ (fun i : Fin (b' + 2) => if i.1 ≤ a' + 1 then g i.1 else 0)]
            rw [if_pos (Nat.zero_le _)]
            congr 1
            have hcongr : intSumFin (fun i : Fin (b' + 1) => if i.succ.1 ≤ a' + 1 then g i.succ.1 else 0) =
                intSumFin (fun i : Fin (b' + 1) => if i.1 ≤ a' then g (i.1 + 1) else 0) := by
              apply intSumFin_congr; intro i
              cases Nat.decLe i.1 a' with
              | isTrue hl => rw [if_pos (by dsimp only [Fin.succ]; omega), if_pos hl]; rfl
              | isFalse hl => rw [if_neg (by dsimp only [Fin.succ]; omega), if_neg hl]
            rw [hcongr, ← iha b' (by omega) (fun t => g (t + 1))]
            rfl
      exact hpad s.1 k (by have := s.2; omega) (fun t => polyCoeff p t * polyCoeff q (s.1 - t) * polyCoeff r (k - s.1))
    rw [intSumFin_congr _ _ hstep1, intSumFin_swap]
    apply intSumFin_congr; intro i
    have hshift : ∀ (u : Nat) (hu : u ≤ k) (g : Nat → Int),
        intSumFin (fun s : Fin (k + 1) => if u ≤ s.1 then g (s.1 - u) else 0) =
        intSumFin (fun j : Fin (k + 1) => if u + j.1 ≤ k then g j.1 else 0) := by
      intro u
      induction u with
      | zero =>
        intro _ g
        apply intSumFin_congr; intro j
        have hj := j.2
        rw [if_pos (Nat.zero_le _), if_pos (by omega), Nat.sub_zero]
      | succ u' ihu =>
        intro hu g
        have h1 : intSumFin (fun s : Fin (k + 1) => if u' + 1 ≤ s.1 then g (s.1 - (u' + 1)) else 0) =
            intSumFin (fun s : Fin (k + 1) => if u' ≤ s.1 then (if s.1 - u' = 0 then 0 else g (s.1 - u' - 1)) else 0) := by
          apply intSumFin_congr; intro s
          cases Nat.decLe (u' + 1) s.1 with
          | isTrue h =>
            rw [if_pos h, if_pos (by omega), if_neg (by omega)]
            have e : s.1 - (u' + 1) = s.1 - u' - 1 := by omega
            rw [e]
          | isFalse h =>
            rw [if_neg h]
            cases Nat.decLe u' s.1 with
            | isTrue h' => rw [if_pos h', if_pos (by omega)]
            | isFalse h' => rw [if_neg h']
        rw [h1, ihu (by omega) (fun t => if t = 0 then 0 else g (t - 1))]
        -- Compare shifted sums over Fin (k + 1)
        have hdrop : ∀ (M : Nat) (hM : M ≤ k) (hfn : Nat → Int),
            intSumFin (fun j : Fin (k + 1) => if j.1 ≤ M then (if j.1 = 0 then 0 else hfn (j.1 - 1)) else 0) =
            intSumFin (fun j : Fin (k + 1) => if j.1 + 1 ≤ M then hfn j.1 else 0) := by
          intro M hM hfn
          have hgo : ∀ (t : Nat) (ht : t ≤ k),
              intSumFin (fun j : Fin (t + 1) => if j.1 ≤ M then (if j.1 = 0 then 0 else hfn (j.1 - 1)) else 0) =
              intSumFin (fun j : Fin (t + 1) => if j.1 + 1 ≤ M ∧ j.1 < t then hfn j.1 else 0) := by
            intro t
            induction t with
            | zero =>
              intro _; dsimp only [intSumFin]
              cases Nat.decLe 0 M with
              | isTrue h => rw [if_pos h, if_pos rfl, if_neg (by omega)]
              | isFalse h => rw [if_neg h, if_neg (by omega)]
            | succ t' _ =>
              intro _
              rw [intSumFin_succ (fun j : Fin (t' + 2) => if j.1 ≤ M then (if j.1 = 0 then 0 else hfn (j.1 - 1)) else 0)]
              dsimp only
              rw [if_pos (Nat.zero_le _), if_pos rfl, Int.zero_add]
              have htailL : intSumFin (fun j : Fin (t' + 1) =>
                  if j.succ.1 ≤ M then (if j.succ.1 = 0 then 0 else hfn (j.succ.1 - 1)) else 0) =
                  intSumFin (fun j : Fin (t' + 1) => if j.1 + 1 ≤ M then hfn j.1 else 0) := by
                apply intSumFin_congr; intro j
                dsimp only [Fin.succ]
                cases Nat.decLe (j.1 + 1) M with
                | isTrue h => rw [if_pos h, if_pos h, if_neg (by omega)]; rfl
                | isFalse h => rw [if_neg h, if_neg h]
              rw [htailL]
              have hR' := intSumFin_split_at (fun j : Fin (t' + 2) => if j.1 + 1 ≤ M ∧ j.1 < t' + 1 then hfn j.1 else 0) ⟨t' + 1, Nat.lt_succ_self _⟩
              rw [hR']
              dsimp only
              rw [if_neg (by omega), Int.zero_add]
              have hgo2 : ∀ (p : Nat) (F : Fin (p + 1) → Int),
                  intSumFin (fun j : Fin (p + 1) => if j = ⟨p, Nat.lt_succ_self p⟩ then 0 else F j) =
                  intSumFin (fun j : Fin p => F ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
                intro p
                induction p with
                | zero => intro F; dsimp only [intSumFin]; rw [if_pos rfl]; rfl
                | succ p' ihp =>
                  intro F
                  rw [intSumFin_succ (fun j : Fin (p' + 2) => if j = ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩ then 0 else F j)]
                  rw [intSumFin_succ (fun j : Fin (p' + 1) => F ⟨j.1, Nat.lt_succ_of_lt j.2⟩)]
                  rw [if_neg (Fin.ne_of_val_ne (by dsimp only; omega))]
                  congr 1
                  have hc : intSumFin (fun j : Fin (p' + 1) =>
                      if j.succ = ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩ then 0 else F j.succ) =
                      intSumFin (fun j : Fin (p' + 1) =>
                      if j = ⟨p', Nat.lt_succ_self p'⟩ then 0 else F j.succ) := by
                    apply intSumFin_congr; intro j
                    cases decEq j ⟨p', Nat.lt_succ_self p'⟩ with
                    | isTrue e => rw [if_pos (Fin.ext (by dsimp only [Fin.succ]; rw [e])), if_pos e]
                    | isFalse e => rw [if_neg (fun h => e (Fin.ext (by have hval := congrArg Fin.val h; change j.1 + 1 = p' + 1 at hval; change j.1 = p'; omega))), if_neg e]
                  rw [hc, ihp (fun j => F j.succ)]
                  rfl
              rw [hgo2 (t' + 1)]
              apply intSumFin_congr; intro j
              dsimp only
              have hj := j.2
              cases Nat.decLe (j.1 + 1) M with
              | isTrue h => rw [if_pos h, if_pos ⟨h, hj⟩]
              | isFalse h => rw [if_neg h, if_neg (by omega)]
          rw [hgo k (Nat.le_refl k)]
          apply intSumFin_congr; intro j
          cases Nat.decLe (j.1 + 1) M with
          | isTrue h => rw [if_pos ⟨h, by omega⟩, if_pos h]
          | isFalse h => rw [if_neg (by omega), if_neg h]
        have hLHS_eq : intSumFin (fun j : Fin (k + 1) =>
            if u' + j.1 ≤ k then (if j.1 = 0 then 0 else g (j.1 - 1)) else 0) =
            intSumFin (fun j : Fin (k + 1) =>
            if j.1 ≤ k - u' then (if j.1 = 0 then 0 else g (j.1 - 1)) else 0) := by
          apply intSumFin_congr; intro j
          cases Nat.decLe (u' + j.1) k with
          | isTrue h => rw [if_pos h, if_pos (by omega : j.1 ≤ k - u')]
          | isFalse h => rw [if_neg h, if_neg (by omega : ¬ j.1 ≤ k - u')]
        rw [hLHS_eq, hdrop (k - u') (by omega) g]
        apply intSumFin_congr; intro j
        cases Nat.decLe (j.1 + 1) (k - u') with
        | isTrue h => rw [if_pos h, if_pos (by omega)]
        | isFalse h => rw [if_neg h, if_neg (by omega)]
    have hcongr := hshift i.1 (by have := i.2; omega) (fun t => polyCoeff p i.1 * polyCoeff q t * polyCoeff r (k - (i.1 + t)))
    have hpre : intSumFin (fun s : Fin (k + 1) =>
        if i.1 ≤ s.1 then polyCoeff p i.1 * polyCoeff q (s.1 - i.1) * polyCoeff r (k - s.1) else 0) =
        intSumFin (fun s : Fin (k + 1) =>
        if i.1 ≤ s.1 then polyCoeff p i.1 * polyCoeff q (s.1 - i.1) * polyCoeff r (k - (i.1 + (s.1 - i.1))) else 0) := by
      apply intSumFin_congr; intro s
      cases Nat.decLe i.1 s.1 with
      | isTrue h =>
        have e : i.1 + (s.1 - i.1) = s.1 := by omega
        rw [e]
      | isFalse h => rw [if_neg h, if_neg h]
    rw [hpre, hcongr]
  have hR : intSumFin (fun i : Fin (k + 1) => polyCoeff p i.1 * polyCoeff (polyMul q r) (k - i.1)) =
      intSumFin (fun i : Fin (k + 1) => intSumFin (fun j : Fin (k + 1) =>
        if i.1 + j.1 ≤ k then polyCoeff p i.1 * polyCoeff q j.1 * polyCoeff r (k - (i.1 + j.1)) else 0)) := by
    apply intSumFin_congr; intro i
    rw [polyCoeff_mul, intSumFin_mul_left]
    have hpad : ∀ (a b : Nat) (h : a ≤ b) (g : Nat → Int),
        intSumFin (fun j : Fin (a + 1) => g j.1) =
        intSumFin (fun j : Fin (b + 1) => if j.1 ≤ a then g j.1 else 0) := by
      intro a b hab g
      induction a generalizing b g with
      | zero =>
        have h0 : intSumFin (fun j : Fin (b + 1) => if j.1 ≤ 0 then g j.1 else 0) =
            intSumFin (fun j : Fin (b + 1) => if j.1 = 0 then g j.1 else 0) := by
          apply intSumFin_congr; intro j
          cases Nat.decEq j.1 0 with
          | isTrue e => rw [if_pos (by omega), if_pos e]
          | isFalse e => rw [if_neg (by omega), if_neg e]
        rw [h0, intSumFin_ite_eq, dif_pos (Nat.zero_lt_succ b)]
        dsimp only [intSumFin]; omega
      | succ a' iha =>
        cases b with
        | zero => omega
        | succ b' =>
          rw [intSumFin_succ (fun j : Fin (a' + 2) => g j.1)]
          rw [intSumFin_succ (fun j : Fin (b' + 2) => if j.1 ≤ a' + 1 then g j.1 else 0)]
          rw [if_pos (Nat.zero_le _)]
          congr 1
          have hcongr : intSumFin (fun j : Fin (b' + 1) => if j.succ.1 ≤ a' + 1 then g j.succ.1 else 0) =
              intSumFin (fun j : Fin (b' + 1) => if j.1 ≤ a' then g (j.1 + 1) else 0) := by
            apply intSumFin_congr; intro j
            cases Nat.decLe j.1 a' with
            | isTrue hl => rw [if_pos (by dsimp only [Fin.succ]; omega), if_pos hl]; rfl
            | isFalse hl => rw [if_neg (by dsimp only [Fin.succ]; omega), if_neg hl]
          rw [hcongr, ← iha b' (by omega) (fun t => g (t + 1))]
          rfl
    rw [hpad (k - i.1) k (by omega) (fun t => polyCoeff p i.1 * (polyCoeff q t * polyCoeff r (k - i.1 - t)))]
    apply intSumFin_congr; intro j
    cases Nat.decLe j.1 (k - i.1) with
    | isTrue h =>
      rw [if_pos h, if_pos (by have := i.2; omega), ← Int.mul_assoc]
      have e : k - i.1 - j.1 = k - (i.1 + j.1) := by omega
      rw [e]
    | isFalse h =>
      rw [if_neg h, if_neg (by have := i.2; omega)]
  rw [hL, hR]

private theorem polyEq_add_congr {p1 p2 q1 q2 : IntPoly}
    (hp : polyEq p1 p2) (hq : polyEq q1 q2) : polyEq (polyAdd p1 q1) (polyAdd p2 q2) := by
  intro k; rw [polyCoeff_add, polyCoeff_add, hp k, hq k]

private theorem polyAdd_comm (p q : IntPoly) : polyEq (polyAdd p q) (polyAdd q p) := by
  intro k; rw [polyCoeff_add, polyCoeff_add, Int.add_comm]

private theorem polyAdd_assoc (p q r : IntPoly) :
    polyEq (polyAdd (polyAdd p q) r) (polyAdd p (polyAdd q r)) := by
  intro k; rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add, Int.add_assoc]

private def firstNonzero : IntPoly → Option Nat
  | [] => none
  | a :: ps =>
    if a ≠ 0 then some 0
    else match firstNonzero ps with
      | none => none
      | some k => some (k + 1)

private theorem firstNonzero_none (p : IntPoly) (h : firstNonzero p = none) : polyEq p [] := by
  induction p with
  | nil => intro _; rfl
  | cons a ps ih =>
    unfold firstNonzero at h
    cases decEq a 0 with
    | isFalse hne =>
      rw [if_pos hne] at h; cases h
    | isTrue ha0 =>
      rw [if_neg (by intro e; exact e ha0)] at h
      cases hps : firstNonzero ps with
      | some m => rw [hps] at h; cases h
      | none =>
        have htail := ih hps
        intro k
        cases k with
        | zero => exact ha0
        | succ k' => exact htail k'

private theorem firstNonzero_some (p : IntPoly) :
    ∀ m : Nat, firstNonzero p = some m →
      polyCoeff p m ≠ 0 ∧ ∀ i : Nat, i < m → polyCoeff p i = 0 := by
  induction p with
  | nil => intro m h; unfold firstNonzero at h; cases h
  | cons a ps ih =>
    intro m h
    unfold firstNonzero at h
    cases decEq a 0 with
    | isFalse hne =>
      rw [if_pos hne] at h
      cases h
      exact ⟨hne, fun i hi => by omega⟩
    | isTrue ha0 =>
      rw [if_neg (by intro e; exact e ha0)] at h
      cases hps : firstNonzero ps with
      | none => rw [hps] at h; cases h
      | some k =>
        rw [hps] at h
        cases h
        have ⟨hkne, hklt⟩ := ih k hps
        refine ⟨hkne, fun i hi => ?_⟩
        cases i with
        | zero => exact ha0
        | succ i' => exact hklt i' (by omega)

private theorem poly_integral_domain (p q : IntPoly) (h : polyEq (polyMul p q) []) :
    polyEq p [] ∨ polyEq q [] := by
  cases hp : firstNonzero p with
  | none => exact Or.inl (firstNonzero_none p hp)
  | some i0 =>
    cases hq : firstNonzero q with
    | none => exact Or.inr (firstNonzero_none q hq)
    | some j0 =>
      have ⟨hpne, hplt⟩ := firstNonzero_some p i0 hp
      have ⟨hqne, hqlt⟩ := firstNonzero_some q j0 hq
      have hcoeff := h (i0 + j0)
      rw [polyCoeff_mul] at hcoeff
      dsimp only [polyCoeff] at hcoeff
      have hsingle : intSumFin (fun i : Fin (i0 + j0 + 1) => polyCoeff p i.1 * polyCoeff q (i0 + j0 - i.1)) =
          intSumFin (fun i : Fin (i0 + j0 + 1) =>
            if i.1 = i0 then polyCoeff p i.1 * polyCoeff q (i0 + j0 - i.1) else 0) := by
        apply intSumFin_congr; intro i
        cases Nat.decEq i.1 i0 with
        | isTrue heq => rw [if_pos heq]
        | isFalse hne =>
          rw [if_neg hne]
          cases Nat.decLt i.1 i0 with
          | isTrue hlt => rw [hplt i.1 hlt, Int.zero_mul]
          | isFalse hge => rw [hqlt (i0 + j0 - i.1) (by omega), Int.mul_zero]
      rw [hsingle, intSumFin_ite_eq, dif_pos (by omega)] at hcoeff
      dsimp only at hcoeff
      have esub : i0 + j0 - i0 = j0 := by omega
      rw [esub] at hcoeff
      rcases Int.mul_eq_zero.mp hcoeff with h1 | h2
      · exact False.elim (hpne h1)
      · exact False.elim (hqne h2)

private theorem prove_part3 : Part3ExplicitBlowupRings := by
  refine ⟨?_, ?_, ?_, poly_integral_domain, ?_⟩
  · intro a b
    refine ⟨polyMul_comm a.1 b.1, ?_⟩
    intro k
    have h1 := polyAdd_comm (polyMul a.1 b.2) (polyMul a.2 b.1) k
    have h2 := polyEq_add_congr (polyMul_comm a.2 b.1) (polyMul_comm a.1 b.2) k
    exact h1.trans h2
  · intro a b c
    refine ⟨polyMul_assoc a.1 b.1 c.1, ?_⟩
    intro k
    have h1 := polyEq_add_congr (polyMul_assoc a.1 b.1 c.2) (polyMul_add_right (polyMul a.1 b.2) (polyMul a.2 b.1) c.1) k
    have h2 := (polyAdd_assoc (polyMul a.1 (polyMul b.1 c.2)) (polyMul (polyMul a.1 b.2) c.1) (polyMul (polyMul a.2 b.1) c.1) k).symm
    have h3 := polyEq_add_congr (polyEq_add_congr (fun _ => rfl : polyEq (polyMul a.1 (polyMul b.1 c.2)) _) (polyMul_assoc a.1 b.2 c.1)) (polyMul_assoc a.2 b.1 c.1) k
    have h4 := polyEq_add_congr (fun t => (polyMul_add_left a.1 (polyMul b.1 c.2) (polyMul b.2 c.1) t).symm) (fun _ => rfl : polyEq (polyMul a.2 (polyMul b.1 c.1)) _) k
    exact h1.trans (h2.trans (h3.trans h4))
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have h0 := h.2 0
      dsimp only [d4X1, polyCoeff] at h0
      omega
    · intro k; dsimp only [d4Mul, d4X1, polyMul, polyCoeff]
    · intro k; dsimp only [d4Mul, d4X1, polyMul, polyAdd, polyCoeff]; cases k <;> rfl
  · intro p hp
    rcases poly_integral_domain p p hp with h | h <;> exact h

/-! ### Part 4 Proofs: Star Graph Threshold `d <= k` -/

private theorem matStar_connected (d k : Nat) (hk : 2 ≤ k) : IsConnected (matStar d k hk) := by
  apply connected_of_root (matStar d k hk) ⟨0, Nat.zero_lt_succ d⟩
  intro v
  cases Nat.decEq v.1 0 with
  | isTrue h0 => exact ⟨0, Fin.ext h0.symm⟩
  | isFalse h0 =>
    refine ⟨1, Or.inr ⟨⟨0, Nat.zero_lt_succ d⟩, rfl, ?_, ?_⟩⟩
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · unfold matStar; dsimp only
      have hne : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) ≠ v := fun e => h0 (congrArg Fin.val e).symm
      rw [if_neg hne, if_pos (Or.inl rfl)]
      exact Int.le_refl 1

private theorem matStar_offDiagSum (d k : Nat) (hk : 2 ≤ k) (i : Fin (d + 1)) :
    offDiagSum (matStar d k hk) i = if i.1 = 0 then (d : Int) else 1 := by
  unfold offDiagSum
  cases Nat.decEq i.1 0 with
  | isTrue h0 =>
    rw [if_pos h0]
    have hi : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext h0
    subst hi
    dsimp only [intSumFin]
    rw [if_pos rfl, Int.zero_add]
    have h1 : intSumFin (fun j : Fin d =>
        if j.succ = ⟨0, Nat.zero_lt_succ d⟩ then 0 else (matStar d k hk).entry j.succ ⟨0, Nat.zero_lt_succ d⟩) =
        intSumFin (fun _ : Fin d => (1 : Int)) := by
      apply intSumFin_congr; intro j
      have hne : j.succ ≠ ⟨0, Nat.zero_lt_succ d⟩ := Fin.ne_of_val_ne (by dsimp only [Fin.succ]; omega)
      rw [if_neg hne]
      unfold matStar; dsimp only
      rw [if_neg hne, if_pos (Or.inr rfl)]
    rw [h1, intSumFin_const, Int.mul_one]
  | isFalse h0 =>
    rw [if_neg h0]
    have h1 : intSumFin (fun j : Fin (d + 1) => if j = i then 0 else (matStar d k hk).entry j i) =
        intSumFin (fun j : Fin (d + 1) => if j.1 = 0 then (1 : Int) else 0) := by
      apply intSumFin_congr; intro j
      cases decEq j i with
      | isTrue heq =>
        subst heq; rw [if_pos rfl, if_neg h0]
      | isFalse hne =>
        rw [if_neg hne]
        unfold matStar; dsimp only
        rw [if_neg hne]
        cases Nat.decEq j.1 0 with
        | isTrue hj0 => rw [if_pos (Or.inl hj0), if_pos hj0]
        | isFalse hj0 =>
          have hcond : ¬ (j.1 = 0 ∨ i.1 = 0) := by intro e; rcases e with a | b; exact hj0 a; exact h0 b
          rw [if_neg hcond, if_neg hj0]
    rw [h1, intSumFin_ite_eq, dif_pos (Nat.zero_lt_succ d)]

private theorem prove_part4 : Part4StarGraphThreshold := by
  intro d k hk
  have hconn := matStar_connected d k hk
  refine ⟨hconn, ?_⟩
  rw [ones_fundamental_iff (Nat.zero_lt_succ d) (matStar d k hk) hconn]
  constructor
  · intro h
    have h0 := h ⟨0, Nat.zero_lt_succ d⟩
    rw [matStar_offDiagSum] at h0
    unfold matStar at h0; dsimp only at h0
    rw [if_pos rfl, if_pos rfl] at h0
    omega
  · intro hdk i
    rw [matStar_offDiagSum]
    unfold matStar; dsimp only
    rw [if_pos rfl]
    cases Nat.decEq i.1 0 with
    | isTrue h0 => rw [if_pos h0, if_pos h0]; omega
    | isFalse h0 => rw [if_neg h0, if_neg h0]; omega

/-! ### Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_81129.main :=
  ⟨prove_part1, prove_part2, prove_part3, prove_part4⟩
