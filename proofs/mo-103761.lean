import OMAStatements.S_mo_103761

namespace OMA.S_mo_103761

private theorem iterFn_succ_right {α : Type} (f : α → α) :
    ∀ k : Nat, ∀ x : α, iterFn f (k + 1) x = iterFn f k (f x)
  | 0, _ => rfl
  | k + 1, x => congrArg f (iterFn_succ_right f k x)

private theorem iterFn_congr {α : Type} {f g : α → α} (h : ∀ x, f x = g x) :
    ∀ k : Nat, ∀ x : α, iterFn f k x = iterFn g k x
  | 0, _ => rfl
  | k + 1, x => Eq.trans (h (iterFn f k x)) (congrArg g (iterFn_congr h k x))

private theorem iterFn_add1 :
    ∀ k m : Nat, iterFn (fun x => x + 1) k m = m + k
  | 0, _ => rfl
  | k + 1, m => congrArg Nat.succ (iterFn_add1 k m)

private theorem fgh_ord0 (n : Nat) : fgh (ordNat 0) n = n + 1 := rfl

private theorem fgh_ord1 (n : Nat) : fgh (ordNat 1) n = 2 * n := by
  change iterFn (fun x => x + 1) n n = 2 * n
  rw [iterFn_add1, Nat.two_mul]

private theorem iterFn_mul2 :
    ∀ k m : Nat, iterFn (fun x => 2 * x) k m = 2 ^ k * m
  | 0, m => by simp [iterFn]
  | k + 1, m => by
      change 2 * iterFn (fun x => 2 * x) k m = 2 ^ (k + 1) * m
      rw [iterFn_mul2 k m, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

private theorem fgh_ord2 (n : Nat) : fgh (ordNat 2) n = 2 ^ n * n := by
  change iterFn (fgh (ordNat 1)) n n = 2 ^ n * n
  rw [iterFn_congr fgh_ord1 n n, iterFn_mul2]

private theorem iterFn_le_of_lt {f : Nat → Nat} (hf : ∀ m, 1 ≤ m → m < f m) :
    ∀ k m : Nat, 1 ≤ m → m ≤ iterFn f k m
  | 0, _, _ => Nat.le_refl _
  | k + 1, m, hm =>
      have h1 : m ≤ iterFn f k m := iterFn_le_of_lt hf k m hm
      have h2 : 1 ≤ iterFn f k m := Nat.le_trans hm h1
      Nat.le_trans h1 (Nat.le_of_lt (hf (iterFn f k m) h2))

private theorem iterFn_lt_of_lt {f : Nat → Nat} (hf : ∀ m, 1 ≤ m → m < f m) :
    ∀ k m : Nat, 1 ≤ k → 1 ≤ m → m < iterFn f k m
  | 0, _, hk, _ => False.elim (Nat.not_succ_le_zero 0 hk)
  | 1, m, _, hm => hf m hm
  | k + 2, m, _, hm =>
      have h1 : m < iterFn f (k + 1) m :=
        iterFn_lt_of_lt hf (k + 1) m (Nat.succ_le_succ (Nat.zero_le k)) hm
      have h2 : 1 ≤ iterFn f (k + 1) m := Nat.le_trans hm (Nat.le_of_lt h1)
      Nat.lt_trans h1 (hf (iterFn f (k + 1) m) h2)

private theorem fgh_gt : ∀ α : TreeOrd, ∀ n : Nat, 1 ≤ n → n < fgh α n
  | .zero, n, _ => Nat.lt_succ_self n
  | .succ a, n, hn => iterFn_lt_of_lt (fgh_gt a) n n hn hn
  | .lim g, n, hn => fgh_gt (g n) n hn

private theorem fgh_succ_ge (α : TreeOrd) : ∀ n : Nat, 1 ≤ n → fgh α n ≤ fgh (.succ α) n
  | 0, hn => False.elim (Nat.not_succ_le_zero 0 hn)
  | k + 1, hn => by
      change fgh α (k + 1) ≤ iterFn (fgh α) (k + 1) (k + 1)
      rw [iterFn_succ_right]
      exact iterFn_le_of_lt (fgh_gt α) k (fgh α (k + 1))
        (Nat.le_trans hn (Nat.le_of_lt (fgh_gt α (k + 1) hn)))

private theorem fgh_succ_gt (α : TreeOrd) : ∀ n : Nat, 2 ≤ n → fgh α n < fgh (.succ α) n
  | 0, hn => False.elim (Nat.not_succ_le_zero 1 hn)
  | 1, hn => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hn))
  | k + 2, _ => by
      change fgh α (k + 2) < iterFn (fgh α) (k + 2) (k + 2)
      rw [iterFn_succ_right]
      have h1 : 1 ≤ k + 2 := Nat.succ_le_succ (Nat.zero_le (k + 1))
      have h2 : 1 ≤ fgh α (k + 2) := Nat.le_trans h1 (Nat.le_of_lt (fgh_gt α (k + 2) h1))
      exact iterFn_lt_of_lt (fgh_gt α) (k + 1) (fgh α (k + 2))
        (Nat.succ_le_succ (Nat.zero_le k)) h2

theorem proof_part1 : part1_fgh_growth :=
  ⟨fgh_ord0, fgh_ord1, fgh_ord2, fun _ => rfl, fgh_gt, fgh_succ_ge, fgh_succ_gt,
    fun n hn => ⟨fgh_gt ordEps0 n hn, fgh_gt ordGamma0 n hn⟩⟩

private theorem listOnes_replicate_true :
    ∀ n : Nat, listOnes (List.replicate n true) = n
  | 0 => rfl
  | n + 1 => by
      change listOnes (true :: List.replicate n true) = n + 1
      simp [listOnes, listOnes_replicate_true n]

private theorem listOnes_replicate_false :
    ∀ n : Nat, listOnes (List.replicate n false) = 0
  | 0 => rfl
  | n + 1 => by
      change listOnes (false :: List.replicate n false) = 0
      exact listOnes_replicate_false n

private theorem tapeOnes_moveLeft (t : Tape) : tapeOnes (moveLeft t) = tapeOnes t := by
  cases t with
  | mk l c r =>
      cases l with
      | nil =>
          cases c <;> simp [moveLeft, tapeOnes, listOnes] <;> ac_rfl
      | cons b bs =>
          cases b <;> cases c <;> simp [moveLeft, tapeOnes, listOnes] <;> ac_rfl

private theorem tapeOnes_moveRight (t : Tape) : tapeOnes (moveRight t) = tapeOnes t := by
  cases t with
  | mk l c r =>
      cases r with
      | nil =>
          cases c <;> simp [moveRight, tapeOnes, listOnes]
      | cons b bs =>
          cases b <;> cases c <;> simp [moveRight, tapeOnes, listOnes] <;> ac_rfl

private theorem tapeOnes_write_le (l r : List Bool) (c b : Bool) :
    tapeOnes ⟨l, b, r⟩ ≤ tapeOnes ⟨l, c, r⟩ + 1 := by
  cases c <;> cases b <;> simp only [tapeOnes, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  · exact Nat.le_add_right _ 1
  · rw [Nat.add_right_comm]
    exact Nat.le_refl _
  · rw [Nat.add_right_comm (listOnes l) 1 (listOnes r)]
    exact Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ 1)
  · exact Nat.le_add_right _ 1

private theorem tapeOnes_writeAndMove_le (t : Tape) (b : Bool) (d : Dir) :
    tapeOnes (writeAndMove t b d) ≤ tapeOnes t + 1 := by
  cases t with
  | mk l c r =>
      cases d
      · simp only [writeAndMove, tapeOnes_moveLeft]
        exact tapeOnes_write_le l r c b
      · simp only [writeAndMove, tapeOnes_moveRight]
        exact tapeOnes_write_le l r c b

private theorem haltsAt_tapeOnes_le (M : TM) :
    ∀ t : Nat, ∀ c : Config M, ∀ out : Tape,
      haltsAt M t c out → tapeOnes out ≤ tapeOnes c.tape + t
  | 0, c, out, h => by
      rcases h with ⟨_, rfl⟩
      exact Nat.le_refl _
  | t + 1, c, out, h => by
      simp only [haltsAt, step] at h
      cases htr : M.trans c.state c.tape.cur with
      | none =>
          rw [htr] at h
          exact False.elim h
      | some res =>
          rcases res with ⟨q', b, d⟩
          rw [htr] at h
          have ih := haltsAt_tapeOnes_le M t ⟨q', writeAndMove c.tape b d⟩ out h
          have hstep := tapeOnes_writeAndMove_le c.tape b d
          have h1 : tapeOnes out ≤ (tapeOnes c.tape + 1) + t :=
            Nat.le_trans ih (Nat.add_le_add_right hstep t)
          simpa [Nat.add_assoc, Nat.add_comm] using h1

private theorem haltsAt_blank_tapeOnes_le (M : TM) (t : Nat) (out : Tape)
    (h : haltsAt M t ⟨M.start, blankTape⟩ out) : tapeOnes out ≤ t := by
  have h1 := haltsAt_tapeOnes_le M t ⟨M.start, blankTape⟩ out h
  simpa [blankTape, tapeOnes, listOnes] using h1

private theorem lift_haltsAt (M : TM) (m : Nat) :
    ∀ t : Nat, ∀ q : Fin M.states, ∀ tape out : Tape,
      haltsAt M t ⟨q, tape⟩ out →
      haltsAt (composePrefix M m) t
        ⟨⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right M.states m)⟩, tape⟩ out
  | 0, q, tape, out, h => by
      rcases h with ⟨htr, rfl⟩
      refine ⟨?_, rfl⟩
      simp only [composePrefix, q.isLt, ↓reduceDIte]
      have hq : (⟨q.val, q.isLt⟩ : Fin M.states) = q := rfl
      rw [hq, htr]
  | t + 1, q, tape, out, h => by
      simp only [haltsAt, step] at h ⊢
      simp only [composePrefix, q.isLt, ↓reduceDIte]
      have hq : (⟨q.val, q.isLt⟩ : Fin M.states) = q := rfl
      rw [hq]
      cases htr : M.trans q tape.cur with
      | none =>
          rw [htr] at h
          exact False.elim h
      | some res =>
          rcases res with ⟨q', b, d⟩
          rw [htr] at h
          exact lift_haltsAt M m t q' (writeAndMove tape b d) out h

private theorem writeAndMove_unary_L (j : Nat) :
    writeAndMove (unaryTape j) true .L = unaryTape (j + 1) := rfl

private theorem prefix_run (M : TM) (m : Nat) :
    ∀ d j : Nat, (hjm : j + d + 1 = m) → ∀ t : Nat, ∀ out : Tape,
      haltsAt (composePrefix M m) t
        ⟨⟨M.start.val, Nat.lt_of_lt_of_le M.start.isLt (Nat.le_add_right M.states m)⟩,
          unaryTape m⟩ out →
      haltsAt (composePrefix M m) (d + 1 + t)
        ⟨⟨M.states + j, by
            have : j < m := by
              rw [← hjm]
              exact Nat.lt_of_le_of_lt (Nat.le_add_right j d) (Nat.lt_succ_self (j + d))
            exact Nat.add_lt_add_left this M.states⟩,
          unaryTape j⟩ out
  | 0, j, hjm, t, out, hhalt => by
      have hjm' : j + 1 = m := hjm
      have hnotlt : ¬ (M.states + j < M.states) := Nat.not_lt.mpr (Nat.le_add_right M.states j)
      have hnotnext : ¬ (M.states + j + 1 < M.states + m) := by
        rw [Nat.add_assoc, hjm']
        exact Nat.lt_irrefl _
      rw [Nat.zero_add, Nat.add_comm 1 t]
      simp only [haltsAt, step, composePrefix, hnotlt, hnotnext, ↓reduceDIte]
      rw [writeAndMove_unary_L, hjm']
      exact hhalt
  | d + 1, j, hjm, t, out, hhalt => by
      have hnotlt : ¬ (M.states + j < M.states) := Nat.not_lt.mpr (Nat.le_add_right M.states j)
      have hj1d : (j + 1) + d + 1 = m := by
        rw [← hjm, Nat.add_assoc j 1 d, Nat.add_comm 1 d]
      have hnext : M.states + j + 1 < M.states + m := by
        rw [← hj1d, Nat.add_assoc M.states j 1]
        have hlt : j + 1 < j + 1 + d + 1 :=
          Nat.lt_of_le_of_lt (Nat.le_add_right (j + 1) d) (Nat.lt_succ_self _)
        exact Nat.add_lt_add_left hlt M.states
      have hstep_eq : d + 1 + 1 + t = (d + 1 + t) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 t, ← Nat.add_assoc]
      rw [hstep_eq]
      simp only [haltsAt, step, composePrefix, hnotlt, hnext, ↓reduceDIte]
      rw [writeAndMove_unary_L]
      have ih := prefix_run M m d (j + 1) hj1d t out hhalt
      have hqeq :
          (⟨M.states + j + 1, hnext⟩ : Fin (M.states + m)) =
          ⟨M.states + (j + 1), by
            have : j + 1 < m := by
              rw [← hj1d]
              exact Nat.lt_of_le_of_lt (Nat.le_add_right (j + 1) d) (Nat.lt_succ_self _)
            exact Nat.add_lt_add_left this M.states⟩ := by
        apply Fin.ext
        exact Nat.add_assoc M.states j 1
      rw [hqeq]
      exact ih

private theorem composePrefix_halts (M : TM) (m t : Nat) (out : Tape)
    (h : haltsAt M t ⟨M.start, unaryTape m⟩ out) :
    haltsAt (composePrefix M m) (m + t) ⟨(composePrefix M m).start, blankTape⟩ out := by
  have hlift := lift_haltsAt M m t M.start (unaryTape m) out h
  cases m with
  | zero =>
      simp only [Nat.zero_add, composePrefix, ↓reduceDIte]
      exact hlift
  | succ d =>
      have hne : d + 1 ≠ 0 := Nat.succ_ne_zero d
      have hrun := prefix_run M (d + 1) d 0 (Nat.zero_add (d + 1)) t out hlift
      simp only [composePrefix, hne, ↓reduceDIte]
      have hq :
          (⟨M.states, Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hne)⟩ : Fin (M.states + (d + 1))) =
          ⟨M.states + 0, by
            have : 0 < d + 1 := Nat.succ_pos d
            exact Nat.add_lt_add_left this M.states⟩ := by
        apply Fin.ext
        exact (Nat.add_zero M.states).symm
      rw [hq]
      exact hrun

theorem proof_part2 : part2_tm_bb_bridge := by
  refine ⟨haltsAt_blank_tapeOnes_le, ?_⟩
  intro α M hcomp m
  rcases hcomp m with ⟨t, out, hhalt, hones⟩
  have hpref := composePrefix_halts M m t out hhalt
  have hle : fgh α m ≤ m + t := by
    rw [← hones]
    exact haltsAt_blank_tapeOnes_le (composePrefix M m) (m + t) out hpref
  refine ⟨rfl, ⟨m + t, out, hpref, hones, hle⟩, ?_, ?_⟩
  · intro B hB
    rw [← hones]
    exact hB (composePrefix M m) rfl (m + t) out hpref
  · intro B hB
    exact Nat.le_trans hle (hB (composePrefix M m) rfl (m + t) out hpref)

/-- Multi-step transition relation `stepsTo M k c1 c2`. -/
private def stepsTo (M : TM) : Nat → Config M → Config M → Prop
  | 0, c1, c2 => c1 = c2
  | k + 1, c1, c2 =>
      match step M c1 with
      | none => False
      | some c' => stepsTo M k c' c2

private theorem stepsTo_trans {M : TM} :
    ∀ k1 k2 : Nat, ∀ c1 c2 c3 : Config M,
      stepsTo M k1 c1 c2 → stepsTo M k2 c2 c3 → stepsTo M (k1 + k2) c1 c3
  | 0, _, _, _, _, rfl, h2 => by simpa using h2
  | k1 + 1, k2, c1, c2, c3, h1, h2 => by
      have heq : k1 + 1 + k2 = (k1 + k2) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 k2, ← Nat.add_assoc]
      rw [heq]
      simp only [stepsTo] at h1 ⊢
      cases hs : step M c1 with
      | none => rw [hs] at h1; exact False.elim h1
      | some c' =>
          rw [hs] at h1
          exact stepsTo_trans k1 k2 c' c2 c3 h1 h2

private theorem stepsTo_haltsAt {M : TM} :
    ∀ k t : Nat, ∀ c1 c2 : Config M, ∀ out : Tape,
      stepsTo M k c1 c2 → haltsAt M t c2 out → haltsAt M (k + t) c1 out
  | 0, _, _, _, _, rfl, h2 => by simpa using h2
  | k + 1, t, c1, c2, out, h1, h2 => by
      have heq : k + 1 + t = (k + t) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 t, ← Nat.add_assoc]
      rw [heq]
      simp only [stepsTo] at h1
      simp only [haltsAt]
      cases hs : step M c1 with
      | none => rw [hs] at h1; exact False.elim h1
      | some c' =>
          rw [hs] at h1
          exact stepsTo_haltsAt k t c' c2 out h1 h2

private theorem tmF0_computes : tmComputes tmF0 (fgh (ordNat 0)) := by
  intro n
  refine ⟨1, writeAndMove (unaryTape n) true .R, ⟨rfl, rfl⟩, ?_⟩
  have h1 : tapeOnes (writeAndMove (unaryTape n) true .R) =
      tapeOnes ⟨[], true, List.replicate n true⟩ :=
    tapeOnes_moveRight ⟨[], true, List.replicate n true⟩
  rw [h1]
  simp only [tapeOnes, listOnes, listOnes_replicate_true, fgh_ord0, ↓reduceIte, Nat.zero_add]
  exact Nat.add_comm 1 n

private def st1 (q : Nat) (h : q < 8) : Fin tmF1.states := ⟨q, h⟩

private def trail (j : Nat) : List Bool :=
  if j = 0 then [] else false :: List.replicate (2 * j) true

private theorem scanR2 :
    ∀ r : Nat, ∀ l rhs : List Bool,
      stepsTo tmF1 r
        ⟨st1 2 (by decide), ⟨l, true, List.replicate r true ++ rhs⟩⟩
        ⟨st1 2 (by decide), ⟨List.replicate r true ++ l, true, rhs⟩⟩
  | 0, _, _ => rfl
  | r + 1, l, rhs => by
      have h1 : stepsTo tmF1 1
          ⟨st1 2 (by decide), ⟨l, true, List.replicate (r + 1) true ++ rhs⟩⟩
          ⟨st1 2 (by decide), ⟨true :: l, true, List.replicate r true ++ rhs⟩⟩ := rfl
      have h2 := scanR2 r (true :: l) rhs
      have hcomb := stepsTo_trans 1 r _ _ _ h1 h2
      have hrep : List.replicate r true ++ (true :: l) = List.replicate (r + 1) true ++ l := by
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
      rw [Nat.add_comm 1 r, hrep] at hcomb
      exact hcomb

private theorem scanR3 :
    ∀ r : Nat, ∀ l rhs : List Bool,
      stepsTo tmF1 r
        ⟨st1 3 (by decide), ⟨l, true, List.replicate r true ++ rhs⟩⟩
        ⟨st1 3 (by decide), ⟨List.replicate r true ++ l, true, rhs⟩⟩
  | 0, _, _ => rfl
  | r + 1, l, rhs => by
      have h1 : stepsTo tmF1 1
          ⟨st1 3 (by decide), ⟨l, true, List.replicate (r + 1) true ++ rhs⟩⟩
          ⟨st1 3 (by decide), ⟨true :: l, true, List.replicate r true ++ rhs⟩⟩ := rfl
      have h2 := scanR3 r (true :: l) rhs
      have hcomb := stepsTo_trans 1 r _ _ _ h1 h2
      have hrep : List.replicate r true ++ (true :: l) = List.replicate (r + 1) true ++ l := by
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
      rw [Nat.add_comm 1 r, hrep] at hcomb
      exact hcomb

private theorem scanL5 :
    ∀ r : Nat, ∀ lhs r_tape : List Bool,
      stepsTo tmF1 r
        ⟨st1 5 (by decide), ⟨List.replicate r true ++ lhs, true, r_tape⟩⟩
        ⟨st1 5 (by decide), ⟨lhs, true, List.replicate r true ++ r_tape⟩⟩
  | 0, _, _ => rfl
  | r + 1, lhs, r_tape => by
      have h1 : stepsTo tmF1 1
          ⟨st1 5 (by decide), ⟨List.replicate (r + 1) true ++ lhs, true, r_tape⟩⟩
          ⟨st1 5 (by decide), ⟨List.replicate r true ++ lhs, true, true :: r_tape⟩⟩ := rfl
      have h2 := scanL5 r lhs (true :: r_tape)
      have hcomb := stepsTo_trans 1 r _ _ _ h1 h2
      have hrep : List.replicate r true ++ (true :: r_tape) = List.replicate (r + 1) true ++ r_tape := by
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
      rw [Nat.add_comm 1 r, hrep] at hcomb
      exact hcomb

private theorem scanL7 :
    ∀ r : Nat, ∀ lhs r_tape : List Bool,
      stepsTo tmF1 r
        ⟨st1 7 (by decide), ⟨List.replicate r true ++ lhs, true, r_tape⟩⟩
        ⟨st1 7 (by decide), ⟨lhs, true, List.replicate r true ++ r_tape⟩⟩
  | 0, _, _ => rfl
  | r + 1, lhs, r_tape => by
      have h1 : stepsTo tmF1 1
          ⟨st1 7 (by decide), ⟨List.replicate (r + 1) true ++ lhs, true, r_tape⟩⟩
          ⟨st1 7 (by decide), ⟨List.replicate r true ++ lhs, true, true :: r_tape⟩⟩ := rfl
      have h2 := scanL7 r lhs (true :: r_tape)
      have hcomb := stepsTo_trans 1 r _ _ _ h1 h2
      have hrep : List.replicate r true ++ (true :: r_tape) = List.replicate (r + 1) true ++ r_tape := by
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
      rw [Nat.add_comm 1 r, hrep] at hcomb
      exact hcomb

private theorem st3_zero_to_st6 (b : Bool) (l : List Bool) :
    stepsTo tmF1 4
      ⟨st1 3 (by decide), ⟨false :: b :: l, false, []⟩⟩
      ⟨st1 6 (by decide), ⟨l, b, [false, true, true]⟩⟩ := rfl

private theorem st3_doubled_to_st6 (b : Bool) (l : List Bool) (j : Nat) :
    ∃ k : Nat, stepsTo tmF1 k
      ⟨st1 3 (by decide), ⟨false :: b :: l, true, List.replicate (2 * j + 1) true⟩⟩
      ⟨st1 6 (by decide), ⟨l, b, false :: List.replicate (2 * (j + 1) + 2) true⟩⟩ := by
  have h1 : stepsTo tmF1 (2 * j + 1)
      ⟨st1 3 (by decide), ⟨false :: b :: l, true, List.replicate (2 * j + 1) true ++ []⟩⟩
      ⟨st1 3 (by decide), ⟨List.replicate (2 * j + 1) true ++ (false :: b :: l), true, []⟩⟩ :=
    scanR3 (2 * j + 1) (false :: b :: l) []
  simp only [List.append_nil] at h1
  have h2 : stepsTo tmF1 3
      ⟨st1 3 (by decide), ⟨List.replicate (2 * j + 1) true ++ (false :: b :: l), true, []⟩⟩
      ⟨st1 5 (by decide), ⟨List.replicate (2 * j + 2) true ++ (false :: b :: l), true, [true]⟩⟩ := rfl
  have h3 : stepsTo tmF1 (2 * j + 2)
      ⟨st1 5 (by decide), ⟨List.replicate (2 * j + 2) true ++ (false :: b :: l), true, [true]⟩⟩
      ⟨st1 5 (by decide), ⟨false :: b :: l, true, List.replicate (2 * j + 2) true ++ [true]⟩⟩ :=
    scanL5 (2 * j + 2) (false :: b :: l) [true]
  have h4 : stepsTo tmF1 2
      ⟨st1 5 (by decide), ⟨false :: b :: l, true, List.replicate (2 * j + 2) true ++ [true]⟩⟩
      ⟨st1 6 (by decide), ⟨l, b, false :: List.replicate (2 * (j + 1) + 2) true⟩⟩ := by
    have hrep : true :: (List.replicate (2 * j + 2) true ++ [true]) =
        List.replicate (2 * (j + 1) + 2) true := by
      have hlen : 2 * (j + 1) + 2 = ((2 * j + 2) + 1) + 1 := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hlen, ← List.replicate_succ' (n := 2 * j + 2), ← List.replicate_succ]
    rw [← hrep]
    rfl
  exact ⟨_, stepsTo_trans _ _ _ _ _ (stepsTo_trans _ _ _ _ _ (stepsTo_trans _ _ _ _ _ h1 h2) h3) h4⟩

private theorem st2_gap_to_st6 (b : Bool) (l : List Bool) (j : Nat) :
    ∃ k : Nat, stepsTo tmF1 k
      ⟨st1 2 (by decide), ⟨b :: l, false, List.replicate (2 * j) true⟩⟩
      ⟨st1 6 (by decide), ⟨l, b, false :: List.replicate (2 * (j + 1)) true⟩⟩ := by
  cases j with
  | zero =>
      have h1 : stepsTo tmF1 1
          ⟨st1 2 (by decide), ⟨b :: l, false, []⟩⟩
          ⟨st1 3 (by decide), ⟨false :: b :: l, false, []⟩⟩ := rfl
      exact ⟨1 + 4, stepsTo_trans 1 4 _ _ _ h1 (st3_zero_to_st6 b l)⟩
  | succ j' =>
      have hlen : 2 * (j' + 1) = (2 * j' + 1) + 1 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      have h1 : stepsTo tmF1 1
          ⟨st1 2 (by decide), ⟨b :: l, false, List.replicate (2 * (j' + 1)) true⟩⟩
          ⟨st1 3 (by decide), ⟨false :: b :: l, true, List.replicate (2 * j' + 1) true⟩⟩ := by
        rw [hlen, List.replicate_succ]
        rfl
      rcases st3_doubled_to_st6 b l j' with ⟨k, hk⟩
      have hlen2 : 2 * (j' + 1) + 2 = 2 * (j' + 1 + 1) :=
        (Nat.mul_add 2 (j' + 1) 1).symm
      rw [hlen2] at hk
      exact ⟨1 + k, stepsTo_trans 1 k _ _ _ h1 hk⟩

private theorem st1_to_st2_gap (l : List Bool) (r j : Nat) :
    ∃ k : Nat, stepsTo tmF1 k
      ⟨st1 1 (by decide), ⟨l, true, List.replicate r true ++ trail j⟩⟩
      ⟨st1 2 (by decide), ⟨List.replicate r true ++ (false :: l), false, List.replicate (2 * j) true⟩⟩ := by
  cases r with
  | zero =>
      cases j with
      | zero =>
          exact ⟨1, rfl⟩
      | succ j' =>
          have htr : trail (j' + 1) = false :: List.replicate (2 * (j' + 1)) true := rfl
          rw [htr]
          exact ⟨1, rfl⟩
  | succ r' =>
      have h1 : stepsTo tmF1 1
          ⟨st1 1 (by decide), ⟨l, true, List.replicate (r' + 1) true ++ trail j⟩⟩
          ⟨st1 2 (by decide), ⟨false :: l, true, List.replicate r' true ++ trail j⟩⟩ := rfl
      have h2 := scanR2 r' (false :: l) (trail j)
      have h3 : stepsTo tmF1 1
          ⟨st1 2 (by decide), ⟨List.replicate r' true ++ (false :: l), true, trail j⟩⟩
          ⟨st1 2 (by decide), ⟨List.replicate (r' + 1) true ++ (false :: l), false, List.replicate (2 * j) true⟩⟩ := by
        have hrep : true :: (List.replicate r' true ++ (false :: l)) =
            List.replicate (r' + 1) true ++ (false :: l) := rfl
        cases j with
        | zero =>
            simp [stepsTo, step, tmF1, st1, writeAndMove, moveRight, trail, hrep]
        | succ j' =>
            simp [stepsTo, step, tmF1, st1, writeAndMove, moveRight, trail, hrep]
      exact ⟨_, stepsTo_trans _ _ _ _ _ (stepsTo_trans _ _ _ _ _ h1 h2) h3⟩

private theorem st6_true_to_st1 (r z j : Nat) :
    ∃ k : Nat, stepsTo tmF1 k
      ⟨st1 6 (by decide),
        ⟨List.replicate r true ++ (false :: List.replicate (z + 1) false), true,
          false :: List.replicate (2 * (j + 1)) true⟩⟩
      ⟨st1 1 (by decide),
        ⟨List.replicate (z + 2) false, true,
          List.replicate r true ++ trail (j + 1)⟩⟩ := by
  have htr : trail (j + 1) = false :: List.replicate (2 * (j + 1)) true := rfl
  rw [htr]
  cases r with
  | zero =>
      exact ⟨2, rfl⟩
  | succ r' =>
      have h1 : stepsTo tmF1 1
          ⟨st1 6 (by decide),
            ⟨List.replicate (r' + 1) true ++ (false :: List.replicate (z + 1) false), true,
              false :: List.replicate (2 * (j + 1)) true⟩⟩
          ⟨st1 7 (by decide),
            ⟨List.replicate r' true ++ (false :: List.replicate (z + 1) false), true,
              true :: false :: List.replicate (2 * (j + 1)) true⟩⟩ := rfl
      have h2 := scanL7 r' (false :: List.replicate (z + 1) false)
        (true :: false :: List.replicate (2 * (j + 1)) true)
      have h3 : stepsTo tmF1 2
          ⟨st1 7 (by decide),
            ⟨false :: List.replicate (z + 1) false, true,
              List.replicate r' true ++ (true :: false :: List.replicate (2 * (j + 1)) true)⟩⟩
          ⟨st1 1 (by decide),
            ⟨List.replicate (z + 2) false, true,
              List.replicate (r' + 1) true ++ (false :: List.replicate (2 * (j + 1)) true)⟩⟩ := by
        have hrepR : List.replicate r' true ++ (true :: false :: List.replicate (2 * (j + 1)) true) =
            List.replicate (r' + 1) true ++ (false :: List.replicate (2 * (j + 1)) true) := by
          rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
        rw [hrepR]
        rfl
      exact ⟨_, stepsTo_trans _ _ _ _ _ (stepsTo_trans _ _ _ _ _ h1 h2) h3⟩

private theorem tmF1_loop :
    ∀ r : Nat, ∀ z j : Nat,
      ∃ t : Nat, ∃ out : Tape,
        haltsAt tmF1 t
          ⟨st1 1 (by decide), ⟨List.replicate (z + 1) false, true, List.replicate r true ++ trail j⟩⟩
          out ∧
        tapeOnes out = 2 * (r + 1 + j)
  | 0, z, j => by
      rcases st1_to_st2_gap (List.replicate (z + 1) false) 0 j with ⟨k1, hk1⟩
      rcases st2_gap_to_st6 false (List.replicate (z + 1) false) j with ⟨k2, hk2⟩
      have h61 : stepsTo tmF1 1
          ⟨st1 6 (by decide), ⟨List.replicate (z + 1) false, false, false :: List.replicate (2 * (j + 1)) true⟩⟩
          ⟨st1 1 (by decide), ⟨false :: List.replicate (z + 1) false, false, List.replicate (2 * (j + 1)) true⟩⟩ := rfl
      have hhalt : haltsAt tmF1 0
          ⟨st1 1 (by decide), ⟨false :: List.replicate (z + 1) false, false, List.replicate (2 * (j + 1)) true⟩⟩
          ⟨false :: List.replicate (z + 1) false, false, List.replicate (2 * (j + 1)) true⟩ :=
        ⟨rfl, rfl⟩
      refine ⟨k1 + k2 + 1 + 0, _,
        stepsTo_haltsAt _ 0 _ _ _ (stepsTo_trans _ _ _ _ _ (stepsTo_trans _ _ _ _ _ hk1 hk2) h61) hhalt, ?_⟩
      simp only [tapeOnes, listOnes, listOnes_replicate_false, listOnes_replicate_true]
      simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_comm 1 j]
  | r + 1, z, j => by
      rcases st1_to_st2_gap (List.replicate (z + 1) false) (r + 1) j with ⟨k1, hk1⟩
      have hcons : List.replicate (r + 1) true ++ (false :: List.replicate (z + 1) false) =
          true :: (List.replicate r true ++ (false :: List.replicate (z + 1) false)) := rfl
      rw [hcons] at hk1
      rcases st2_gap_to_st6 true (List.replicate r true ++ (false :: List.replicate (z + 1) false)) j with ⟨k2, hk2⟩
      rcases st6_true_to_st1 r z j with ⟨k3, hk3⟩
      rcases tmF1_loop r (z + 1) (j + 1) with ⟨t, out, hhalt, hones⟩
      refine ⟨(k1 + k2 + k3) + t, out,
        stepsTo_haltsAt _ t _ _ _ (stepsTo_trans _ _ _ _ _ (stepsTo_trans _ _ _ _ _ hk1 hk2) hk3) hhalt, ?_⟩
      rw [hones]
      congr 1
      rw [Nat.add_comm j 1, ← Nat.add_assoc]

private theorem tmF1_computes : tmComputes tmF1 (fgh (ordNat 1)) := by
  intro n
  rw [fgh_ord1]
  cases n with
  | zero =>
      refine ⟨1, ⟨[false], false, []⟩, ?_, rfl⟩
      simp [haltsAt, step, tmF1, unaryTape, writeAndMove, moveRight]
  | succ r =>
      have h0 : stepsTo tmF1 1
          ⟨tmF1.start, unaryTape (r + 1)⟩
          ⟨st1 1 (by decide), ⟨List.replicate 1 false, true, List.replicate r true ++ trail 0⟩⟩ := by
        simp [stepsTo, step, tmF1, st1, unaryTape, writeAndMove, moveRight, trail, List.replicate_succ]
      rcases tmF1_loop r 0 0 with ⟨t, out, hhalt, hones⟩
      refine ⟨1 + t, out, stepsTo_haltsAt 1 t _ _ _ h0 hhalt, ?_⟩
      simpa using hones

private theorem tmLoop_never_halts :
    ∀ t : Nat, ∀ c : Config tmLoop, ∀ out : Tape, ¬ haltsAt tmLoop t c out
  | 0, c, _, h => by
      have : tmLoop.trans c.state c.tape.cur = none := h.1
      simp [tmLoop] at this
  | t + 1, c, out, h => by
      simp only [haltsAt, step, tmLoop] at h
      exact tmLoop_never_halts t _ out h

theorem proof_part3 : part3_witnesses := by
  have h2 := proof_part2.2
  refine ⟨rfl, tmF0_computes, rfl, tmF1_computes, ?_, ?_, ?_, ⟨rfl, fun t out => tmLoop_never_halts t _ out⟩⟩
  · intro m hB
    have hle : fgh (ordNat 0) m ≤ m := (h2 (ordNat 0) tmF0 tmF0_computes m).2.2.2 m hB
    rw [fgh_ord0] at hle
    exact Nat.not_succ_le_self m hle
  · intro m hm hB
    have hle : fgh (ordNat 1) m ≤ 2 * m - 1 := (h2 (ordNat 1) tmF1 tmF1_computes m).2.2.2 (2 * m - 1) hB
    rw [fgh_ord1] at hle
    have hpos : 0 < 2 * m := Nat.mul_pos (by decide) hm
    have hlt : 2 * m - 1 < 2 * m := Nat.sub_lt hpos (by decide)
    exact Nat.not_le_of_gt hlt hle
  · intro m hm hB
    have hle : fgh (ordNat 1) m ≤ 2 * m - 1 := (h2 (ordNat 1) tmF1 tmF1_computes m).2.2.1 (2 * m - 1) hB
    rw [fgh_ord1] at hle
    have hpos : 0 < 2 * m := Nat.mul_pos (by decide) hm
    have hlt : 2 * m - 1 < 2 * m := Nat.sub_lt hpos (by decide)
    exact Nat.not_le_of_gt hlt hle

end OMA.S_mo_103761

theorem OMA.solution : type_of% @OMA.S_mo_103761.main :=
  ⟨OMA.S_mo_103761.proof_part1, OMA.S_mo_103761.proof_part2, OMA.S_mo_103761.proof_part3⟩
