import OMAStatements.S_mo_167906

open OMA.S_mo_167906

/-!
# Proof of mo-167906: Infinite Time Game of Life

Proves all five parts of `OMA.S_mo_167906.main`:
1. Determinism of `HasStage` and persistence of still lifes through all `ω · m + k`.
2. Finite propagation speed `c = 1` (`BoundedBy R C → BoundedBy (R + 1) (golStep C)`).
3. Exact `limsup` characterization for eventually periodic configurations.
4. Strict expansion of the `ω`-limit over at least one phase of any non-still-life cycle.
5. Exact transfinite stabilization of the 3-cell simple blinker at stage `ω · 5 + 25`
   via a bit-parallel 39×64 `BitVec 64` simulator proved sound against `golStep` on `ℤ × ℤ`.
-/

-- ============================================================================
-- Parts 1–4: General theory of Infinite Time Game of Life
-- ============================================================================

private lemma hasStage_zero_unique {C : Config} :
    ∀ {m : Nat} {D₁ D₂ : Config}, HasStage C m 0 D₁ → HasStage C m 0 D₂ → D₁ = D₂
  | 0, _, _, .zero, .zero => rfl
  | m + 1, E₁, E₂, .limit h₁ hE₁, .limit h₂ hE₂ => by
      have hD : _ = _ := hasStage_zero_unique h₁ h₂
      subst hD
      funext x y
      exact Bool.eq_iff_iff.mpr ((hE₁ x y).trans (hE₂ x y).symm)

private lemma hasStage_unique {C : Config} :
    ∀ {m k : Nat} {D₁ D₂ : Config}, HasStage C m k D₁ → HasStage C m k D₂ → D₁ = D₂
  | _, 0, _, _, h₁, h₂ => hasStage_zero_unique h₁ h₂
  | _, _ + 1, _, _, .succ h₁, .succ h₂ => congrArg golStep (hasStage_unique h₁ h₂)

private lemma golIter_add (C : Config) (a : Nat) :
    ∀ b : Nat, golIter (a + b) C = golIter b (golIter a C)
  | 0 => rfl
  | b + 1 => by
      change golStep (golIter (a + b) C) = golStep (golIter b (golIter a C))
      rw [golIter_add C a b]

private lemma golIter_stillLife {C : Config} (hS : IsStillLife C) :
    ∀ t : Nat, golIter t C = C
  | 0 => rfl
  | t + 1 => by
      change golStep (golIter t C) = C
      rw [golIter_stillLife hS t, hS]

private lemma stillLife_limSup {C : Config} (hS : IsStillLife C) (x y : Int) :
    C x y = true ↔ LimSupAlive C x y := by
  constructor
  · intro h N
    exact ⟨N, Nat.le_refl N, by rw [golIter_stillLife hS N]; exact h⟩
  · intro h
    rcases h 0 with ⟨t, _, ht⟩
    rwa [golIter_stillLife hS t] at ht

private lemma hasStage_succ_iter {C D : Config} {m : Nat} (h0 : HasStage C m 0 D) :
    ∀ k : Nat, HasStage C m k (golIter k D)
  | 0 => h0
  | k + 1 => .succ (hasStage_succ_iter h0 k)

private lemma stillLife_hasStage {C : Config} (hS : IsStillLife C) :
    ∀ m k : Nat, HasStage C m k C := by
  have h0 : ∀ m : Nat, HasStage C m 0 C := by
    intro m
    induction m with
    | zero => exact .zero
    | succ m ih => exact .limit ih (stillLife_limSup hS)
  intro m k
  have hk := hasStage_succ_iter (h0 m) k
  rwa [golIter_stillLife hS k] at hk

private lemma boundedBy_step (R : Nat) (C : Config) (hB : BoundedBy R C) :
    BoundedBy (R + 1) (golStep C) := by
  intro x y hxy
  have hzero : ∀ dx dy : Int, (-1 ≤ dx ∧ dx ≤ 1) → (-1 ≤ dy ∧ dy ≤ 1) →
      C (x + dx) (y + dy) = false := by
    intro dx dy hdx hdy
    apply hB
    cases hxy with
    | inl hx => left; omega
    | inr hy => right; omega
  have h1 : C (x - 1) (y - 1) = false := hzero (-1) (-1) (by omega) (by omega)
  have h2 : C x (y - 1) = false := by simpa [Int.sub_eq_add_neg] using hzero 0 (-1) (by omega) (by omega)
  have h3 : C (x + 1) (y - 1) = false := hzero 1 (-1) (by omega) (by omega)
  have h4 : C (x - 1) y = false := by simpa [Int.sub_eq_add_neg] using hzero (-1) 0 (by omega) (by omega)
  have h5 : C (x + 1) y = false := by simpa using hzero 1 0 (by omega) (by omega)
  have h6 : C (x - 1) (y + 1) = false := hzero (-1) 1 (by omega) (by omega)
  have h7 : C x (y + 1) = false := by simpa using hzero 0 1 (by omega) (by omega)
  have h8 : C (x + 1) (y + 1) = false := hzero 1 1 (by omega) (by omega)
  simp [golStep, neighborCount, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma golIter_periodic (C : Config) (t₀ p : Nat)
    (hper : golIter (t₀ + p) C = golIter t₀ C) :
    ∀ q r : Nat, golIter (t₀ + q * p + r) C = golIter (t₀ + r) C := by
  intro q
  induction q with
  | zero =>
    intro r
    simp
  | succ q ih =>
    intro r
    have heq : t₀ + (q + 1) * p + r = (t₀ + p) + (q * p + r) := by
      rw [Nat.succ_mul]
      omega
    rw [heq, golIter_add, hper, ← golIter_add]
    have heq2 : t₀ + (q * p + r) = t₀ + q * p + r := by omega
    rw [heq2]
    exact ih r

private lemma eventually_periodic_limSup (C : Config) (t₀ p : Nat) (hp : 1 ≤ p)
    (hper : golIter (t₀ + p) C = golIter t₀ C) (x y : Int) :
    LimSupAlive C x y ↔ ∃ r : Nat, r < p ∧ golIter (t₀ + r) C x y = true := by
  constructor
  · intro hlim
    rcases hlim t₀ with ⟨t, hle, ht⟩
    let d := t - t₀
    let q := d / p
    let r := d % p
    have hr : r < p := Nat.mod_lt d (by omega)
    have ht_eq : t = t₀ + q * p + r := by
      have hdiv : p * q + r = d := Nat.div_add_mod d p
      have hmul : p * q = q * p := Nat.mul_comm p q
      omega
    refine ⟨r, hr, ?_⟩
    rw [← golIter_periodic C t₀ p hper q r, ← ht_eq]
    exact ht
  · rintro ⟨r, _, hr⟩ N
    refine ⟨t₀ + N * p + r, ?_, ?_⟩
    · have hNp : N ≤ N * p := Nat.le_mul_of_pos_right N (by omega)
      omega
    · rw [golIter_periodic C t₀ p hper N r]
      exact hr

private lemma oscillator_strict_expand (C E : Config) (p : Nat) (hp : 1 ≤ p)
    (hper : golIter p C = C) (hnS : ¬ IsStillLife C)
    (hE : ∀ x y : Int, E x y = true ↔ LimSupAlive C x y) :
    (∀ r : Nat, ∀ x y : Int, golIter r C x y = true → E x y = true) ∧
    (∃ r : Nat, r < p ∧ ∃ x y : Int, golIter r C x y = false ∧ E x y = true) := by
  have hper0 : golIter (0 + p) C = golIter 0 C := by simpa [golIter] using hper
  have hsub : ∀ r : Nat, ∀ x y : Int, golIter r C x y = true → E x y = true := by
    intro r x y hr
    rw [hE, eventually_periodic_limSup C 0 p hp hper0]
    refine ⟨r % p, Nat.mod_lt r (by omega), ?_⟩
    have hmod : golIter (0 + (r / p) * p + r % p) C = golIter (0 + r % p) C :=
      golIter_periodic C 0 p hper0 (r / p) (r % p)
    have hreq : 0 + (r / p) * p + r % p = r := by
      have hdiv := Nat.div_add_mod r p
      have hmul : p * (r / p) = (r / p) * p := Nat.mul_comm p (r / p)
      omega
    rw [hreq] at hmod
    rw [← hmod]
    exact hr
  refine ⟨hsub, ?_⟩
  apply Classical.byContradiction
  intro hno
  have hall_eq : ∀ r : Nat, r < p → golIter r C = E := by
    intro r hr
    funext x y
    apply Bool.eq_iff_iff.mpr
    constructor
    · exact hsub r x y
    · intro hExy
      cases hval : golIter r C x y with
      | true => rfl
      | false => exact False.elim (hno ⟨r, hr, x, y, hval, hExy⟩)
  have h0 : C = E := hall_eq 0 (by omega)
  have h1 : golStep C = E := by
    by_cases hp1 : p = 1
    · subst hp1
      exact hper.trans h0
    · exact hall_eq 1 (by omega)
  exact hnS (h1.trans h0.symm)

-- ============================================================================
-- Part 5: Bit-parallel 39×64 BitVec simulator & exact blinker ω·5 + 25 proof
-- ============================================================================

private def bitStep (n0 n1 n2 n3 n4 n5 n6 n7 mid : Bool) : Bool :=
  let s1 := xor (xor n0 n1) n2
  let c1 := (n0 && n1) || (n0 && n2) || (n1 && n2)
  let s2 := xor (xor n3 n4) n5
  let c2 := (n3 && n4) || (n3 && n5) || (n4 && n5)
  let s3 := xor n6 n7
  let c3 := n6 && n7
  let b0 := xor (xor s1 s2) s3
  let d0 := (s1 && s2) || (s1 && s3) || (s2 && s3)
  let e1 := xor (xor c1 c2) c3
  let e2 := (c1 && c2) || (c1 && c3) || (c2 && c3)
  let b1 := xor e1 d0
  let d1 := e1 && d0
  let b2 := e2 || d1
  (!b2) && b1 && (b0 || mid)

private lemma bitStep_eq (n0 n1 n2 n3 n4 n5 n6 n7 mid : Bool) :
    bitStep n0 n1 n2 n3 n4 n5 n6 n7 mid =
      let c := (if n0 then 1 else 0) + (if n1 then 1 else 0) +
               (if n2 then 1 else 0) + (if n3 then 1 else 0) +
               (if n4 then 1 else 0) + (if n5 then 1 else 0) +
               (if n6 then 1 else 0) + (if n7 then 1 else 0)
      (c == 3 || (mid && c == 2)) := by
  cases n0 <;> cases n1 <;> cases n2 <;> cases n3 <;>
  cases n4 <;> cases n5 <;> cases n6 <;> cases n7 <;> cases mid <;> rfl

private def rowStep (top mid bot : BitVec 64) : BitVec 64 :=
  let n0 := top <<< 1
  let n1 := top
  let n2 := top >>> 1
  let n3 := mid <<< 1
  let n4 := mid >>> 1
  let n5 := bot <<< 1
  let n6 := bot
  let n7 := bot >>> 1
  let s1 := (n0 ^^^ n1) ^^^ n2
  let c1 := ((n0 &&& n1) ||| (n0 &&& n2)) ||| (n1 &&& n2)
  let s2 := (n3 ^^^ n4) ^^^ n5
  let c2 := ((n3 &&& n4) ||| (n3 &&& n5)) ||| (n4 &&& n5)
  let s3 := n6 ^^^ n7
  let c3 := n6 &&& n7
  let b0 := (s1 ^^^ s2) ^^^ s3
  let d0 := ((s1 &&& s2) ||| (s1 &&& s3)) ||| (s2 &&& s3)
  let e1 := (c1 ^^^ c2) ^^^ c3
  let e2 := ((c1 &&& c2) ||| (c1 &&& c3)) ||| (c2 &&& c3)
  let b1 := e1 ^^^ d0
  let d1 := e1 &&& d0
  let b2 := e2 ||| d1
  ((~~~b2) &&& b1) &&& (b0 ||| mid)

private lemma rowStep_getLsbD (top mid bot : BitVec 64) (j : Nat) (hj : j < 64) :
    (rowStep top mid bot).getLsbD j =
      bitStep
        ((top <<< 1).getLsbD j) (top.getLsbD j) ((top >>> 1).getLsbD j)
        ((mid <<< 1).getLsbD j) ((mid >>> 1).getLsbD j)
        ((bot <<< 1).getLsbD j) (bot.getLsbD j) ((bot >>> 1).getLsbD j)
        (mid.getLsbD j) := by
  simp [rowStep, bitStep, hj]

private def gridStepAux (prev : BitVec 64) : List (BitVec 64) → List (BitVec 64)
  | [] => []
  | [cur] => [rowStep prev cur 0]
  | cur :: next :: rest => rowStep prev cur next :: gridStepAux cur (next :: rest)

private def gridStep (g : List (BitVec 64)) : List (BitVec 64) :=
  gridStepAux 0 g

private def gridIter : Nat → List (BitVec 64) → List (BitVec 64)
  | 0, g => g
  | n + 1, g => gridStep (gridIter n g)

private def gridOr : List (BitVec 64) → List (BitVec 64) → List (BitVec 64)
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a ||| b) :: gridOr as bs

private def getRow (g : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  g.getD i 0

private def gridSafe (g : List (BitVec 64)) : Bool :=
  g.length == 39 &&
  getRow g 0 == 0 &&
  getRow g 38 == 0 &&
  g.all (fun r => (r &&& 1) == 0 && (r &&& ((1 : BitVec 64) <<< 63)) == 0)

private def toConfig (g : List (BitVec 64)) (x y : Int) : Bool :=
  if 0 ≤ x + 19 ∧ x + 19 < 64 ∧ 0 ≤ y + 19 ∧ y + 19 < 39 then
    (getRow g (y + 19).toNat).getLsbD (x + 19).toNat
  else
    false

private lemma getRow_gridStepAux (prev : BitVec 64) :
    ∀ (g : List (BitVec 64)) (i : Nat), i < g.length →
      getRow (gridStepAux prev g) i =
        rowStep (if i = 0 then prev else getRow g (i - 1)) (getRow g i) (getRow g (i + 1))
  | [], _, hi => nomatch hi
  | [cur], 0, _ => by simp [gridStepAux, getRow]
  | [_], i + 1, hi => by simp at hi
  | cur :: next :: rest, 0, _ => by simp [gridStepAux, getRow]
  | cur :: next :: rest, i + 1, hi => by
      have hi' : i < (next :: rest).length := by simp at hi ⊢; omega
      have ih := getRow_gridStepAux cur (next :: rest) i hi'
      change getRow (gridStepAux cur (next :: rest)) i = _
      rw [ih]
      cases i with
      | zero => simp [getRow]
      | succ k => simp [getRow]

private lemma gridSafe_row_bounds {g : List (BitVec 64)} (hs : gridSafe g = true) :
    g.length = 39 ∧ getRow g 0 = 0 ∧ getRow g 38 = 0 ∧
    (∀ i : Nat, (getRow g i).getLsbD 0 = false ∧ (getRow g i).getLsbD 63 = false) := by
  simp only [gridSafe, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hs
  rcases hs with ⟨⟨⟨hlen, h0⟩, h38⟩, hall⟩
  refine ⟨hlen, h0, h38, fun i => ?_⟩
  by_cases hi : i < g.length
  · have hmem : getRow g i ∈ g := by
      simp only [getRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have hr := hall (getRow g i) hmem
    rcases hr with ⟨hr0, hr63⟩
    constructor
    · have h := congrArg (fun v : BitVec 64 => v.getLsbD 0) hr0
      simpa using h
    · have h := congrArg (fun v : BitVec 64 => v.getLsbD 63) hr63
      simpa using h
  · have hge : g.length ≤ i := Nat.le_of_not_lt hi
    have hget : getRow g i = 0 := by
      simp [getRow, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    simp [hget]

private lemma toConfig_zero_outside {g : List (BitVec 64)} (hs : gridSafe g = true)
    (x y : Int) (hout : x + 19 ≤ 0 ∨ x + 19 ≥ 63 ∨ y + 19 ≤ 0 ∨ y + 19 ≥ 38) :
    toConfig g x y = false := by
  rcases gridSafe_row_bounds hs with ⟨_, h0, h38, hcol⟩
  unfold toConfig
  split
  · rename_i h
    rcases h with ⟨hx0, hx64, hy0, hy39⟩
    rcases hout with hxlo | hxhi | hylo | hyhi
    · have hxj : (x + 19).toNat = 0 := by omega
      rw [hxj]; exact (hcol _).1
    · have hxj : (x + 19).toNat = 63 := by omega
      rw [hxj]; exact (hcol _).2
    · have hyi : (y + 19).toNat = 0 := by omega
      rw [hyi, h0]; simp
    · have hyi : (y + 19).toNat = 38 := by omega
      rw [hyi, h38]; simp
  · rfl

private lemma toConfig_gridStep {g : List (BitVec 64)} (hs : gridSafe g = true) :
    toConfig (gridStep g) = golStep (toConfig g) := by
  rcases gridSafe_row_bounds hs with ⟨hlen, _, _, _⟩
  funext x y
  by_cases hin : 0 ≤ x + 19 ∧ x + 19 < 64 ∧ 0 ≤ y + 19 ∧ y + 19 < 39
  · rcases hin with ⟨hx0, hx64, hy0, hy39⟩
    have hj : (x + 19).toNat < 64 := by omega
    have hi : (y + 19).toNat < 39 := by omega
    have hi_len : (y + 19).toNat < g.length := by omega
    simp only [toConfig, hx0, hx64, hy0, hy39, and_self, ↓reduceIte]
    unfold gridStep
    rw [getRow_gridStepAux 0 g (y + 19).toNat hi_len]
    rw [rowStep_getLsbD _ _ _ (x + 19).toNat hj, bitStep_eq]
    have hrow_prev : ∀ x' : Int, 0 ≤ x' + 19 → x' + 19 < 64 →
        (if (y + 19).toNat = 0 then (0 : BitVec 64) else getRow g ((y + 19).toNat - 1)).getLsbD (x' + 19).toNat =
        toConfig g x' (y - 1) := by
      intro x' hx'0 hx'64
      by_cases hyz : (y + 19).toNat = 0
      · have hylt : ¬ (0 ≤ (y - 1) + 19) := by omega
        simp [hyz, toConfig, hylt]
      · have hy'0 : 0 ≤ (y - 1) + 19 := by omega
        have hy'39 : (y - 1) + 19 < 39 := by omega
        have hy'eq : ((y - 1) + 19).toNat = (y + 19).toNat - 1 := by omega
        simp [hyz, toConfig, hx'0, hx'64, hy'0, hy'39, hy'eq]
    have hrow_next : ∀ x' : Int, 0 ≤ x' + 19 → x' + 19 < 64 →
        (getRow g ((y + 19).toNat + 1)).getLsbD (x' + 19).toNat =
        toConfig g x' (y + 1) := by
      intro x' hx'0 hx'64
      by_cases hytop : (y + 19).toNat = 38
      · have hyge : ¬ ((y + 1) + 19 < 39) := by omega
        have hnone : getRow g 39 = 0 := by
          simp [getRow, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : g.length ≤ 39)]
        simp [hytop, hnone, toConfig, hyge]
      · have hy'0 : 0 ≤ (y + 1) + 19 := by omega
        have hy'39 : (y + 1) + 19 < 39 := by omega
        have hy'eq : ((y + 1) + 19).toNat = (y + 19).toNat + 1 := by omega
        simp [toConfig, hx'0, hx'64, hy'0, hy'39, hy'eq]
    have hrow_cur : ∀ x' : Int, 0 ≤ x' + 19 → x' + 19 < 64 →
        (getRow g (y + 19).toNat).getLsbD (x' + 19).toNat =
        toConfig g x' y := by
      intro x' hx'0 hx'64
      simp [toConfig, hx'0, hx'64, hy0, hy39]
    have hshl : ∀ (r : BitVec 64) (y' : Int),
        (∀ x' : Int, 0 ≤ x' + 19 → x' + 19 < 64 → r.getLsbD (x' + 19).toNat = toConfig g x' y') →
        (r <<< 1).getLsbD (x + 19).toNat = toConfig g (x - 1) y' := by
      intro r y' hr
      by_cases hxz : (x + 19).toNat = 0
      · have hxlt : ¬ (0 ≤ (x - 1) + 19) := by omega
        simp [hxz, toConfig, hxlt]
      · have hx'0 : 0 ≤ (x - 1) + 19 := by omega
        have hx'64 : (x - 1) + 19 < 64 := by omega
        have hx'eq : ((x - 1) + 19).toNat = (x + 19).toNat - 1 := by omega
        rw [BitVec.getLsbD_shiftLeft]
        simp only [hj, decide_true, Bool.true_and]
        have hlt1 : ¬ ((x + 19).toNat < 1) := by omega
        simp only [hlt1, decide_false, Bool.not_false, Bool.true_and]
        rw [← hx'eq, hr (x - 1) hx'0 hx'64]
    have hshr : ∀ (r : BitVec 64) (y' : Int),
        (∀ x' : Int, 0 ≤ x' + 19 → x' + 19 < 64 → r.getLsbD (x' + 19).toNat = toConfig g x' y') →
        (r >>> 1).getLsbD (x + 19).toNat = toConfig g (x + 1) y' := by
      intro r y' hr
      by_cases hxtop : (x + 19).toNat = 63
      · have hxge : ¬ ((x + 1) + 19 < 64) := by omega
        rw [BitVec.getLsbD_ushiftRight, hxtop]
        simp [toConfig, hxge]
      · have hx'0 : 0 ≤ (x + 1) + 19 := by omega
        have hx'64 : (x + 1) + 19 < 64 := by omega
        have hx'eq : ((x + 1) + 19).toNat = 1 + (x + 19).toNat := by omega
        rw [BitVec.getLsbD_ushiftRight, ← hx'eq, hr (x + 1) hx'0 hx'64]
    have e0 := hshl _ (y - 1) hrow_prev
    have e1 := hrow_prev x hx0 hx64
    have e2 := hshr _ (y - 1) hrow_prev
    have e3 := hshl _ y hrow_cur
    have e4 := hshr _ y hrow_cur
    have e5 := hshl _ (y + 1) hrow_next
    have e6 := hrow_next x hx0 hx64
    have e7 := hshr _ (y + 1) hrow_next
    have em := hrow_cur x hx0 hx64
    rw [e0, e1, e2, e3, e4, e5, e6, e7, em]
    rfl
  · have hout_lhs : toConfig (gridStep g) x y = false := by
      unfold toConfig; simp [hin]
    rw [hout_lhs]
    have hnb : ∀ dx dy : Int, (-1 ≤ dx ∧ dx ≤ 1) → (-1 ≤ dy ∧ dy ≤ 1) →
        toConfig g (x + dx) (y + dy) = false := by
      intro dx dy hdx hdy
      apply toConfig_zero_outside hs
      omega
    have h1 : toConfig g (x - 1) (y - 1) = false := hnb (-1) (-1) (by omega) (by omega)
    have h2 : toConfig g x (y - 1) = false := by simpa [Int.sub_eq_add_neg] using hnb 0 (-1) (by omega) (by omega)
    have h3 : toConfig g (x + 1) (y - 1) = false := hnb 1 (-1) (by omega) (by omega)
    have h4 : toConfig g (x - 1) y = false := by simpa [Int.sub_eq_add_neg] using hnb (-1) 0 (by omega) (by omega)
    have h5 : toConfig g (x + 1) y = false := by simpa using hnb 1 0 (by omega) (by omega)
    have h6 : toConfig g (x - 1) (y + 1) = false := hnb (-1) 1 (by omega) (by omega)
    have h7 : toConfig g x (y + 1) = false := by simpa using hnb 0 1 (by omega) (by omega)
    have h8 : toConfig g (x + 1) (y + 1) = false := hnb 1 1 (by omega) (by omega)
    simp [golStep, neighborCount, h1, h2, h3, h4, h5, h6, h7, h8]

private def allSafe : Nat → List (BitVec 64) → Bool
  | 0, g => gridSafe g
  | n + 1, g => gridSafe g && allSafe n (gridStep g)

private lemma toConfig_gridIter :
    ∀ (n : Nat) (g : List (BitVec 64)), allSafe n g = true →
      toConfig (gridIter n g) = golIter n (toConfig g)
  | 0, _, _ => rfl
  | n + 1, g, hs => by
      simp only [allSafe, Bool.and_eq_true] at hs
      have h1 : gridIter (n + 1) g = gridIter n (gridStep g) := by
        clear hs
        induction n with
        | zero => rfl
        | succ k ih =>
          change gridStep (gridIter (k + 1) g) = gridStep (gridIter k (gridStep g))
          rw [ih]
      have h2 : golIter (n + 1) (toConfig g) = golIter n (golStep (toConfig g)) := by
        have := golIter_add (toConfig g) 1 n
        simpa [golIter, Nat.add_comm] using this
      rw [h1, h2, ← toConfig_gridStep hs.1]
      exact toConfig_gridIter n (gridStep g) hs.2

private lemma getRow_gridOr :
    ∀ (g₁ g₂ : List (BitVec 64)) (i : Nat), g₁.length = g₂.length →
      getRow (gridOr g₁ g₂) i = getRow g₁ i ||| getRow g₂ i
  | [], [], _, _ => by simp [gridOr, getRow]
  | a :: as, b :: bs, 0, _ => by simp [gridOr, getRow]
  | a :: as, b :: bs, i + 1, hlen => by
      have hlen' : as.length = bs.length := by simpa using hlen
      exact getRow_gridOr as bs i hlen'

private lemma toConfig_gridOr {g₁ g₂ : List (BitVec 64)} (hlen : g₁.length = g₂.length)
    (x y : Int) :
    toConfig (gridOr g₁ g₂) x y = (toConfig g₁ x y || toConfig g₂ x y) := by
  unfold toConfig
  split
  · rw [getRow_gridOr g₁ g₂ _ hlen, BitVec.getLsbD_or]
  · rfl

private lemma gridOr_limSup_p2 {g : List (BitVec 64)} {t₀ : Nat}
    (hs : allSafe (t₀ + 2) g = true)
    (hper : gridIter (t₀ + 2) g = gridIter t₀ g)
    (hlen1 : (gridIter t₀ g).length = 39)
    (hlen2 : (gridIter (t₀ + 1) g).length = 39) :
    ∀ x y : Int,
      toConfig (gridOr (gridIter t₀ g) (gridIter (t₀ + 1) g)) x y = true ↔
      LimSupAlive (toConfig g) x y := by
  have hs0 : allSafe t₀ g = true := by
    have haux : ∀ a b g', allSafe (a + b) g' = true → allSafe a g' = true := by
      intro a
      induction a with
      | zero =>
        intro b g' h
        cases b with
        | zero => exact h
        | succ b' => exact (Bool.and_eq_true _ _ |>.mp h).1
      | succ a ih =>
        intro b g' h
        have h' : gridSafe g' = true ∧ allSafe (a + b) (gridStep g') = true := by
          have : a + 1 + b = (a + b) + 1 := by omega
          rw [this] at h
          exact Bool.and_eq_true _ _ |>.mp h
        exact Bool.and_eq_true _ _ |>.mpr ⟨h'.1, ih b (gridStep g') h'.2⟩
    exact haux t₀ 2 g hs
  have hs1 : allSafe (t₀ + 1) g = true := by
    have haux : ∀ a g', allSafe (a + 1) g' = true → allSafe a g' = true := by
      intro a
      induction a with
      | zero => intro g' h; exact (Bool.and_eq_true _ _ |>.mp h).1
      | succ a ih =>
        intro g' h
        have h' := Bool.and_eq_true _ _ |>.mp h
        exact Bool.and_eq_true _ _ |>.mpr ⟨h'.1, ih (gridStep g') h'.2⟩
    exact haux (t₀ + 1) g hs
  have hc0 : toConfig (gridIter t₀ g) = golIter t₀ (toConfig g) := toConfig_gridIter t₀ g hs0
  have hc1 : toConfig (gridIter (t₀ + 1) g) = golIter (t₀ + 1) (toConfig g) := toConfig_gridIter (t₀ + 1) g hs1
  have hc2 : toConfig (gridIter (t₀ + 2) g) = golIter (t₀ + 2) (toConfig g) := toConfig_gridIter (t₀ + 2) g hs
  have hperC : golIter (t₀ + 2) (toConfig g) = golIter t₀ (toConfig g) := by
    rw [← hc2, hper, hc0]
  intro x y
  rw [toConfig_gridOr (hlen1.trans hlen2.symm), hc0, hc1,
    eventually_periodic_limSup (toConfig g) t₀ 2 (by omega) hperC]
  constructor
  · intro h
    cases Bool.or_eq_true _ _ |>.mp h with
    | inl h0 => exact ⟨0, by omega, h0⟩
    | inr h1 => exact ⟨1, by omega, h1⟩
  · rintro ⟨r, hr, hval⟩
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl
    · simp only [Nat.add_zero] at hval; simp [hval]
    · simp [hval]

private def noneFixed : Nat → List (BitVec 64) → Bool
  | 0, _ => true
  | n + 1, g => (gridStep g != g) && noneFixed n (gridStep g)

private lemma toConfig_ne_of_grid_ne {g₁ g₂ : List (BitVec 64)}
    (hl1 : g₁.length = 39) (hl2 : g₂.length = 39) (hne : g₁ ≠ g₂) :
    toConfig g₁ ≠ toConfig g₂ := by
  intro heq
  apply hne
  apply List.ext_getElem (hl1.trans hl2.symm)
  intro i hi1 hi2
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hcfg := congrFun (congrFun heq ((j : Int) - 19)) ((i : Int) - 19)
  have h1 : 0 ≤ ((j : Int) - 19) + 19 ∧ ((j : Int) - 19) + 19 < 64 ∧
      0 ≤ ((i : Int) - 19) + 19 ∧ ((i : Int) - 19) + 19 < 39 := by omega
  have hjeq : (((j : Int) - 19) + 19).toNat = j := by omega
  have hieq : (((i : Int) - 19) + 19).toNat = i := by omega
  simp only [toConfig, h1, and_self, ↓reduceIte, hjeq, hieq, getRow,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.getD_some] at hcfg
  exact hcfg

private lemma gridStep_length (g : List (BitVec 64)) : (gridStep g).length = g.length := by
  have haux : ∀ prev g', (gridStepAux prev g').length = g'.length := by
    intro prev g'
    induction g' generalizing prev with
    | nil => rfl
    | cons a l ih =>
      cases l with
      | nil => rfl
      | cons b rest =>
        simp only [gridStepAux, List.length_cons]
        exact congrArg Nat.succ (ih a)
  exact haux 0 g

private lemma gridIter_length (g : List (BitVec 64)) :
    ∀ n : Nat, (gridIter n g).length = g.length
  | 0 => rfl
  | n + 1 => by
      change (gridStep (gridIter n g)).length = g.length
      rw [gridStep_length, gridIter_length g n]

private lemma noneFixed_sound :
    ∀ (n : Nat) (g : List (BitVec 64)),
      allSafe n g = true → noneFixed n g = true →
      ∀ k : Nat, k < n → ¬ IsStillLife (golIter k (toConfig g))
  | 0, _, _, _, _, hk => nomatch hk
  | n + 1, g, hs, hnf, k, hk => by
      simp only [allSafe, Bool.and_eq_true] at hs
      simp only [noneFixed, Bool.and_eq_true, bne_iff_ne] at hnf
      cases k with
      | zero =>
        have hlen : g.length = 39 := (gridSafe_row_bounds hs.1).1
        have hlen' : (gridStep g).length = 39 := by rw [gridStep_length, hlen]
        intro hS
        have hne := toConfig_ne_of_grid_ne hlen' hlen hnf.1
        rw [toConfig_gridStep hs.1] at hne
        exact hne hS
      | succ k' =>
        have h2 : golIter (k' + 1) (toConfig g) = golIter k' (golStep (toConfig g)) := by
          have := golIter_add (toConfig g) 1 k'
          simpa [golIter, Nat.add_comm] using this
        rw [h2, ← toConfig_gridStep hs.1]
        exact noneFixed_sound n (gridStep g) hs.2 hnf.2 k' (by omega)

private lemma periodic_noneFixed {g : List (BitVec 64)} {t₀ : Nat}
    (hs : allSafe (t₀ + 2) g = true)
    (hper : gridIter (t₀ + 2) g = gridIter t₀ g)
    (hnf : noneFixed (t₀ + 2) g = true) :
    ∀ k : Nat, ¬ IsStillLife (golIter k (toConfig g)) := by
  have hs0 : allSafe t₀ g = true := by
    have haux : ∀ a b g', allSafe (a + b) g' = true → allSafe a g' = true := by
      intro a
      induction a with
      | zero =>
        intro b g' h
        cases b with
        | zero => exact h
        | succ b' => exact (Bool.and_eq_true _ _ |>.mp h).1
      | succ a ih =>
        intro b g' h
        have : a + 1 + b = (a + b) + 1 := by omega
        rw [this] at h
        have h' := Bool.and_eq_true _ _ |>.mp h
        exact Bool.and_eq_true _ _ |>.mpr ⟨h'.1, ih b (gridStep g') h'.2⟩
    exact haux t₀ 2 g hs
  have hperC : golIter (t₀ + 2) (toConfig g) = golIter t₀ (toConfig g) := by
    rw [← toConfig_gridIter (t₀ + 2) g hs, hper, toConfig_gridIter t₀ g hs0]
  intro k
  by_cases hlt : k < t₀ + 2
  · exact noneFixed_sound (t₀ + 2) g hs hnf k hlt
  · let d := k - t₀
    let q := d / 2
    let r := d % 2
    have hk_eq : k = t₀ + q * 2 + r := by
      have hdiv := Nat.div_add_mod d 2
      have hmul : 2 * q = q * 2 := Nat.mul_comm 2 q
      omega
    rw [hk_eq, golIter_periodic (toConfig g) t₀ 2 hperC q r]
    exact noneFixed_sound (t₀ + 2) g hs hnf (t₀ + r) (by omega)

-- Concrete blinker initial 39×64 grid (row 19 has bits 18, 19, 20 set = 7 <<< 18)
private def blinkerRow : BitVec 64 := (7 : BitVec 64) <<< 18

private def blinkerGrid : List (BitVec 64) :=
  List.replicate 19 (0 : BitVec 64) ++ [blinkerRow] ++ List.replicate 19 (0 : BitVec 64)

private lemma toConfig_blinkerGrid : toConfig blinkerGrid = blinker := by
  funext x y
  unfold toConfig blinker
  by_cases hy : y = 0
  · subst hy
    have hrow : getRow blinkerGrid 19 = blinkerRow := by decide
    by_cases hx : 0 ≤ x + 19 ∧ x + 19 < 64
    · rcases hx with ⟨hx0, hx64⟩
      have hin : 0 ≤ x + 19 ∧ x + 19 < 64 ∧ (0 : Int) ≤ 0 + 19 ∧ (0 : Int) + 19 < 39 := by omega
      simp only [hin, and_self, ↓reduceIte]
      have h19 : ((0 : Int) + 19).toNat = 19 := by omega
      rw [h19, hrow]
      by_cases h1 : x = -1
      · subst h1; decide
      · by_cases h2 : x = 0
        · subst h2; decide
        · by_cases h3 : x = 1
          · subst h3; decide
          · have hj : (x + 19).toNat ≠ 18 ∧ (x + 19).toNat ≠ 19 ∧ (x + 19).toNat ≠ 20 := by omega
            have hfalse : (blinkerRow.getLsbD (x + 19).toNat) = false := by
              have hb : ∀ j : Nat, j < 64 → j ≠ 18 → j ≠ 19 → j ≠ 20 → blinkerRow.getLsbD j = false := by
                decide
              exact hb (x + 19).toNat (by omega) hj.1 hj.2.1 hj.2.2
            have hne : (x == -1 || x == 0 || x == 1) = false := by
              simp [h1, h2, h3]
            simp [hfalse, hne]
    · have hne : (x == -1 || x == 0 || x == 1) = false := by
        have h1 : x ≠ -1 := by omega
        have h2 : x ≠ 0 := by omega
        have h3 : x ≠ 1 := by omega
        simp [h1, h2, h3]
      have hout : ¬ (0 ≤ x + 19 ∧ x + 19 < 64 ∧ (0 : Int) ≤ 0 + 19 ∧ (0 : Int) + 19 < 39) := by omega
      simp only [hne, Bool.and_false, hout, ↓reduceIte]
  · have hyb : (y == 0) = false := beq_false_of_ne hy
    simp only [hyb, Bool.false_and]
    split
    · rename_i hin
      have hne19 : (y + 19).toNat ≠ 19 := by omega
      have hzero : ∀ i : Nat, i < 39 → i ≠ 19 → getRow blinkerGrid i = 0 := by decide
      rw [hzero (y + 19).toNat (by omega) hne19]
      simp
    · rfl

private lemma gridIter_add (a : Nat) :
    ∀ (b : Nat) (g : List (BitVec 64)), gridIter (a + b) g = gridIter b (gridIter a g)
  | 0, _ => rfl
  | b + 1, g => by
      change gridStep (gridIter (a + b) g) = gridStep (gridIter b (gridIter a g))
      rw [gridIter_add a b g]

private lemma allSafe_add :
    ∀ (a b : Nat) (g : List (BitVec 64)),
      allSafe a g = true → allSafe b (gridIter a g) = true → allSafe (a + b) g = true
  | 0, _, _, _, hb => by simpa [gridIter] using hb
  | a + 1, b, g, ha, hb => by
      simp only [allSafe, Bool.and_eq_true] at ha
      have h1 : gridIter (a + 1) g = gridIter a (gridStep g) := by
        have := gridIter_add 1 a g
        simpa [gridIter, Nat.add_comm] using this
      rw [h1] at hb
      have hrec := allSafe_add a b (gridStep g) ha.2 hb
      have heq : a + 1 + b = (a + b) + 1 := by omega
      rw [heq]
      exact Bool.and_eq_true _ _ |>.mpr ⟨ha.1, hrec⟩

private lemma noneFixed_add :
    ∀ (a b : Nat) (g : List (BitVec 64)),
      noneFixed a g = true → noneFixed b (gridIter a g) = true → noneFixed (a + b) g = true
  | 0, _, _, _, hb => by simpa [gridIter] using hb
  | a + 1, b, g, ha, hb => by
      simp only [noneFixed, Bool.and_eq_true] at ha
      have h1 : gridIter (a + 1) g = gridIter a (gridStep g) := by
        have := gridIter_add 1 a g
        simpa [gridIter, Nat.add_comm] using this
      rw [h1] at hb
      have hrec := noneFixed_add a b (gridStep g) ha.2 hb
      have heq : a + 1 + b = (a + b) + 1 := by omega
      rw [heq]
      exact Bool.and_eq_true _ _ |>.mpr ⟨ha.1, hrec⟩

-- Explicit 10-step checkpoints for all 6 ω-blocks of the blinker
private def g0 : List (BitVec 64) := blinkerGrid
private def g1 : List (BitVec 64) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524288, 1835008, 524288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def g2 : List (BitVec 64) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524288, 1835008, 524288, 4259840, 14909440, 4259840, 524288, 1835008, 524288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def g2_10 : List (BitVec 64) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524288, 1835008, 3538944, 1835008, 524288, 16793600, 59301888, 114667520, 59301888, 16793600, 524288, 1835008, 3538944, 1835008, 524288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def g2_20 : List (BitVec 64) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4259840, 15433728, 5570560, 37101568, 117469184, 41984000, 25214976, 33562624, 25214976, 41984000, 117469184, 37101568, 5570560, 15433728, 4259840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def g3 : List (BitVec 64) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524288, 1835008, 524288, 0, 0, 0, 0, 0, 134219776, 469769216, 134219776, 0, 0, 0, 0, 0, 524288, 1835008, 524288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def g4 : List (BitVec 64) := [0, 0, 0, 0, 0, 0, 0, 524288, 1835008, 524288, 4259840, 14909440, 4259840, 524288, 1835008, 134744064, 469769216, 134219776, 1090535680, 3816874880, 1090535680, 134219776, 469769216, 134744064, 1835008, 524288, 4259840, 14909440, 4259840, 524288, 1835008, 524288, 0, 0, 0, 0, 0, 0, 0]
private def g4_10 : List (BitVec 64) := [0, 0, 0, 0, 524288, 1835008, 3538944, 1835008, 524288, 58777600, 59301888, 72683520, 143165440, 805307904, 805832192, 873731584, 134219776, 4294967360, 15175026912, 29343372720, 15175026912, 4294967360, 134219776, 873731584, 805832192, 805307904, 143165440, 72683520, 59301888, 58777600, 524288, 1835008, 3538944, 1835008, 524288, 0, 0, 0, 0]
private def g4_20 : List (BitVec 64) := [0, 0, 524288, 524288, 8945664, 25214976, 37822464, 25214976, 0, 0, 1835008, 2228224, 2228224, 4297195584, 10739253408, 27917287600, 4294967360, 234895360, 285230080, 120544314396, 285230080, 234895360, 4294967360, 27917287600, 10739253408, 4297195584, 2228224, 2228224, 1835008, 0, 0, 25214976, 37822464, 25214976, 8945664, 524288, 524288, 0, 0]
private def g4_30 : List (BitVec 64) := [0, 0, 0, 67112960, 201332736, 436218880, 159434752, 119304192, 60612608, 0, 8589934624, 30069031024, 53691351192, 11815420320, 7516193216, 5370544448, 234895360, 0, 3229647232, 3229647232, 3229647232, 0, 234895360, 5370544448, 7516193216, 11815420320, 53691351192, 30069031024, 8589934624, 0, 60612608, 119304192, 159434752, 436218880, 201332736, 67112960, 0, 0, 0]
private def g4_40 : List (BitVec 64) := [0, 0, 33562624, 33562624, 1610613504, 1610613504, 524288, 1310720, 25771114544, 25770328112, 0, 4259840, 4259840, 103083474956, 0, 1835008, 234895360, 0, 3229647232, 4840260160, 3229647232, 0, 234895360, 1835008, 0, 103083474956, 4259840, 4259840, 0, 25770328112, 25771114544, 1310720, 524288, 1610613504, 1610613504, 33562624, 33562624, 0, 0]
private def g5 : List (BitVec 64) := [0, 0, 0, 0, 1610613504, 1610613504, 524288, 1310720, 25771114544, 25770328112, 0, 4259840, 14909440, 4259840, 524288, 68947968, 235419648, 67112960, 3229647232, 4861313600, 3229647232, 67112960, 235419648, 68947968, 524288, 4259840, 14909440, 4259840, 0, 25770328112, 25771114544, 1310720, 524288, 1610613504, 1610613504, 0, 0, 0, 0]
private def g5_10 : List (BitVec 64) := [0, 0, 0, 0, 1610613504, 1610613504, 0, 0, 25769803824, 25769803824, 0, 2228224, 8323072, 25214976, 46243840, 52584448, 86134784, 214013952, 67112960, 67112960, 67112960, 214013952, 86134784, 52584448, 46243840, 25214976, 8323072, 2228224, 0, 25769803824, 25769803824, 0, 0, 1610613504, 1610613504, 0, 0, 0, 0]
private def g5_20 : List (BitVec 64) := [0, 0, 0, 0, 1610613504, 1610613504, 0, 0, 25769803824, 25769803824, 0, 0, 0, 6488064, 9732096, 19021824, 33562624, 41984000, 16793600, 0, 16793600, 41984000, 33562624, 19021824, 9732096, 6488064, 0, 0, 0, 25769803824, 25769803824, 0, 0, 1610613504, 1610613504, 0, 0, 0, 0]
private def gFinal : List (BitVec 64) := [0, 0, 0, 0, 1610613504, 1610613504, 0, 0, 25769803824, 25769803824, 0, 0, 0, 0, 12681216, 21053440, 25214976, 0, 0, 0, 0, 0, 25214976, 21053440, 12681216, 0, 0, 0, 0, 25769803824, 25769803824, 0, 0, 1610613504, 1610613504, 0, 0, 0, 0]

-- Kernel-verified short-segment checks (at most 10 steps per decide)
private lemma check_w0 :
    allSafe 2 g0 = true ∧ gridIter 2 g0 = gridIter 0 g0 ∧ noneFixed 2 g0 = true ∧
    gridOr (gridIter 0 g0) (gridIter 1 g0) = g1 := by decide

private lemma check_w1 :
    allSafe 8 g1 = true ∧ gridIter 8 g1 = gridIter 6 g1 ∧ noneFixed 8 g1 = true ∧
    gridOr (gridIter 6 g1) (gridIter 7 g1) = g2 := by decide

private lemma check_w2_a :
    allSafe 10 g2 = true ∧ noneFixed 10 g2 = true ∧ gridIter 10 g2 = g2_10 := by decide
private lemma check_w2_b :
    allSafe 10 g2_10 = true ∧ noneFixed 10 g2_10 = true ∧ gridIter 10 g2_10 = g2_20 := by decide
private lemma check_w2_c :
    allSafe 7 g2_20 = true ∧ noneFixed 7 g2_20 = true ∧
    gridIter 7 g2_20 = gridIter 5 g2_20 ∧ gridOr (gridIter 5 g2_20) (gridIter 6 g2_20) = g3 := by decide

private lemma check_w2 :
    allSafe 27 g2 = true ∧ gridIter 27 g2 = gridIter 25 g2 ∧ noneFixed 27 g2 = true ∧
    gridOr (gridIter 25 g2) (gridIter 26 g2) = g3 := by
  have h20 : gridIter 20 g2 = g2_20 := by
    rw [show (20 : Nat) = 10 + 10 from rfl, gridIter_add, check_w2_a.2.2, check_w2_b.2.2]
  have hs20 : allSafe 20 g2 = true :=
    allSafe_add 10 10 g2 check_w2_a.1 (by rw [check_w2_a.2.2]; exact check_w2_b.1)
  have hnf20 : noneFixed 20 g2 = true :=
    noneFixed_add 10 10 g2 check_w2_a.2.1 (by rw [check_w2_a.2.2]; exact check_w2_b.2.1)
  refine ⟨allSafe_add 20 7 g2 hs20 (by rw [h20]; exact check_w2_c.1), ?_,
          noneFixed_add 20 7 g2 hnf20 (by rw [h20]; exact check_w2_c.2.1), ?_⟩
  · rw [show (27 : Nat) = 20 + 7 from rfl, show (25 : Nat) = 20 + 5 from rfl,
        gridIter_add, gridIter_add, h20]
    exact check_w2_c.2.2.1
  · rw [show (25 : Nat) = 20 + 5 from rfl, show (26 : Nat) = 20 + 6 from rfl,
        gridIter_add, gridIter_add, h20]
    exact check_w2_c.2.2.2

private lemma check_w3 :
    allSafe 8 g3 = true ∧ gridIter 8 g3 = gridIter 6 g3 ∧ noneFixed 8 g3 = true ∧
    gridOr (gridIter 6 g3) (gridIter 7 g3) = g4 := by decide

private lemma check_w4_a :
    allSafe 10 g4 = true ∧ noneFixed 10 g4 = true ∧ gridIter 10 g4 = g4_10 := by decide
private lemma check_w4_b :
    allSafe 10 g4_10 = true ∧ noneFixed 10 g4_10 = true ∧ gridIter 10 g4_10 = g4_20 := by decide
private lemma check_w4_c :
    allSafe 10 g4_20 = true ∧ noneFixed 10 g4_20 = true ∧ gridIter 10 g4_20 = g4_30 := by decide
private lemma check_w4_d :
    allSafe 10 g4_30 = true ∧ noneFixed 10 g4_30 = true ∧ gridIter 10 g4_30 = g4_40 := by decide
private lemma check_w4_e :
    allSafe 3 g4_40 = true ∧ noneFixed 3 g4_40 = true ∧
    gridIter 3 g4_40 = gridIter 1 g4_40 ∧ gridOr (gridIter 1 g4_40) (gridIter 2 g4_40) = g5 := by decide

private lemma check_w4 :
    allSafe 43 g4 = true ∧ gridIter 43 g4 = gridIter 41 g4 ∧ noneFixed 43 g4 = true ∧
    gridOr (gridIter 41 g4) (gridIter 42 g4) = g5 := by
  have h20 : gridIter 20 g4 = g4_20 := by
    rw [show (20 : Nat) = 10 + 10 from rfl, gridIter_add, check_w4_a.2.2, check_w4_b.2.2]
  have h30 : gridIter 30 g4 = g4_30 := by
    rw [show (30 : Nat) = 20 + 10 from rfl, gridIter_add, h20, check_w4_c.2.2]
  have h40 : gridIter 40 g4 = g4_40 := by
    rw [show (40 : Nat) = 30 + 10 from rfl, gridIter_add, h30, check_w4_d.2.2]
  have hs20 : allSafe 20 g4 = true :=
    allSafe_add 10 10 g4 check_w4_a.1 (by rw [check_w4_a.2.2]; exact check_w4_b.1)
  have hs30 : allSafe 30 g4 = true :=
    allSafe_add 20 10 g4 hs20 (by rw [h20]; exact check_w4_c.1)
  have hs40 : allSafe 40 g4 = true :=
    allSafe_add 30 10 g4 hs30 (by rw [h30]; exact check_w4_d.1)
  have hnf20 : noneFixed 20 g4 = true :=
    noneFixed_add 10 10 g4 check_w4_a.2.1 (by rw [check_w4_a.2.2]; exact check_w4_b.2.1)
  have hnf30 : noneFixed 30 g4 = true :=
    noneFixed_add 20 10 g4 hnf20 (by rw [h20]; exact check_w4_c.2.1)
  have hnf40 : noneFixed 40 g4 = true :=
    noneFixed_add 30 10 g4 hnf30 (by rw [h30]; exact check_w4_d.2.1)
  refine ⟨allSafe_add 40 3 g4 hs40 (by rw [h40]; exact check_w4_e.1), ?_,
          noneFixed_add 40 3 g4 hnf40 (by rw [h40]; exact check_w4_e.2.1), ?_⟩
  · rw [show (43 : Nat) = 40 + 3 from rfl, show (41 : Nat) = 40 + 1 from rfl,
        gridIter_add, gridIter_add, h40]
    exact check_w4_e.2.2.1
  · rw [show (41 : Nat) = 40 + 1 from rfl, show (42 : Nat) = 40 + 2 from rfl,
        gridIter_add, gridIter_add, h40]
    exact check_w4_e.2.2.2

private lemma check_w5_a :
    allSafe 10 g5 = true ∧ noneFixed 10 g5 = true ∧ gridIter 10 g5 = g5_10 := by decide
private lemma check_w5_b :
    allSafe 10 g5_10 = true ∧ noneFixed 10 g5_10 = true ∧ gridIter 10 g5_10 = g5_20 := by decide
private lemma check_w5_c :
    allSafe 6 g5_20 = true ∧ noneFixed 5 g5_20 = true ∧
    gridIter 5 g5_20 = gFinal ∧ gridStep gFinal = gFinal := by decide

private lemma check_w5 :
    allSafe 26 g5 = true ∧ gridStep gFinal = gFinal ∧ noneFixed 25 g5 = true ∧
    gridIter 25 g5 = gFinal := by
  have h20 : gridIter 20 g5 = g5_20 := by
    rw [show (20 : Nat) = 10 + 10 from rfl, gridIter_add, check_w5_a.2.2, check_w5_b.2.2]
  have hs20 : allSafe 20 g5 = true :=
    allSafe_add 10 10 g5 check_w5_a.1 (by rw [check_w5_a.2.2]; exact check_w5_b.1)
  have hnf20 : noneFixed 20 g5 = true :=
    noneFixed_add 10 10 g5 check_w5_a.2.1 (by rw [check_w5_a.2.2]; exact check_w5_b.2.1)
  refine ⟨allSafe_add 20 6 g5 hs20 (by rw [h20]; exact check_w5_c.1),
          check_w5_c.2.2.2,
          noneFixed_add 20 5 g5 hnf20 (by rw [h20]; exact check_w5_c.2.1), ?_⟩
  rw [show (25 : Nat) = 20 + 5 from rfl, gridIter_add, h20]
  exact check_w5_c.2.2.1

private lemma g_lengths :
    g0.length = 39 ∧ g1.length = 39 ∧ g2.length = 39 ∧
    g3.length = 39 ∧ g4.length = 39 ∧ g5.length = 39 := by decide

private lemma blinker_stabilization :
    ∃ S : Config,
      IsStillLife S ∧
      HasStage blinker 5 25 S ∧
      (∀ k : Nat, 25 ≤ k → HasStage blinker 5 k S) ∧
      (∀ m k : Nat, 6 ≤ m → HasStage blinker m k S) ∧
      (∀ m k : Nat, m < 5 → ∃ D : Config, HasStage blinker m k D ∧ ¬ IsStillLife D) ∧
      (∀ k : Nat, k < 25 → ∃ D : Config, HasStage blinker 5 k D ∧ ¬ IsStillLife D) := by
  have hl := g_lengths
  have hs0 : HasStage blinker 0 0 (toConfig g0) := by
    rw [g0, toConfig_blinkerGrid]; exact .zero
  have hs1 : HasStage blinker 1 0 (toConfig g1) := by
    rw [← check_w0.2.2.2]
    exact .limit hs0 (gridOr_limSup_p2 check_w0.1 check_w0.2.1
      (by rw [gridIter_length, hl.1]) (by rw [gridIter_length, hl.1]))
  have hs2 : HasStage blinker 2 0 (toConfig g2) := by
    rw [← check_w1.2.2.2]
    exact .limit hs1 (gridOr_limSup_p2 check_w1.1 check_w1.2.1
      (by rw [gridIter_length, hl.2.1]) (by rw [gridIter_length, hl.2.1]))
  have hs3 : HasStage blinker 3 0 (toConfig g3) := by
    rw [← check_w2.2.2.2]
    exact .limit hs2 (gridOr_limSup_p2 check_w2.1 check_w2.2.1
      (by rw [gridIter_length, hl.2.2.1]) (by rw [gridIter_length, hl.2.2.1]))
  have hs4 : HasStage blinker 4 0 (toConfig g4) := by
    rw [← check_w3.2.2.2]
    exact .limit hs3 (gridOr_limSup_p2 check_w3.1 check_w3.2.1
      (by rw [gridIter_length, hl.2.2.2.1]) (by rw [gridIter_length, hl.2.2.2.1]))
  have hs5 : HasStage blinker 5 0 (toConfig g5) := by
    rw [← check_w4.2.2.2]
    exact .limit hs4 (gridOr_limSup_p2 check_w4.1 check_w4.2.1
      (by rw [gridIter_length, hl.2.2.2.2.1]) (by rw [gridIter_length, hl.2.2.2.2.1]))
  have hall25 : allSafe 25 g5 = true := by
    have haux : ∀ a g', allSafe (a + 1) g' = true → allSafe a g' = true := by
      intro a
      induction a with
      | zero => intro g' h; exact (Bool.and_eq_true _ _ |>.mp h).1
      | succ a ih =>
        intro g' h
        have h' := Bool.and_eq_true _ _ |>.mp h
        exact Bool.and_eq_true _ _ |>.mpr ⟨h'.1, ih (gridStep g') h'.2⟩
    exact haux 25 g5 check_w5.1
  have h25_eq : toConfig gFinal = golIter 25 (toConfig g5) := by
    rw [← check_w5.2.2.2]
    exact toConfig_gridIter 25 g5 hall25
  have h26_eq : toConfig (gridStep gFinal) = golIter 26 (toConfig g5) := by
    rw [← check_w5.2.2.2]
    change toConfig (gridIter 26 g5) = golIter 26 (toConfig g5)
    exact toConfig_gridIter 26 g5 check_w5.1
  have hS : IsStillLife (toConfig gFinal) := by
    unfold IsStillLife
    rw [h25_eq]
    change golIter 26 (toConfig g5) = golIter 25 (toConfig g5)
    rw [← h26_eq, check_w5.2.1, h25_eq]
  have hstage525 : HasStage blinker 5 25 (toConfig gFinal) := by
    rw [h25_eq]
    exact hasStage_succ_iter hs5 25
  have hge25 : ∀ k : Nat, 25 ≤ k → HasStage blinker 5 k (toConfig gFinal) := by
    intro k hk
    have hkeq : k = 25 + (k - 25) := by omega
    have hiter : golIter k (toConfig g5) = toConfig gFinal := by
      rw [hkeq, golIter_add, ← h25_eq, golIter_stillLife hS]
    rw [← hiter]
    exact hasStage_succ_iter hs5 k
  have hlim6 : HasStage blinker 6 0 (toConfig gFinal) := by
    refine .limit hs5 (fun x y => ?_)
    have hper : golIter (25 + 1) (toConfig g5) = golIter 25 (toConfig g5) := by
      change golStep (golIter 25 (toConfig g5)) = golIter 25 (toConfig g5)
      rw [← h25_eq]
      exact hS
    rw [eventually_periodic_limSup (toConfig g5) 25 1 (by omega) hper]
    constructor
    · intro h
      exact ⟨0, by omega, by rwa [← h25_eq]⟩
    · rintro ⟨r, hr, hval⟩
      have hr0 : r = 0 := by omega
      subst hr0
      rwa [← h25_eq] at hval
  have hge6_0 : ∀ d : Nat, HasStage blinker (6 + d) 0 (toConfig gFinal) := by
    intro d
    induction d with
    | zero => exact hlim6
    | succ d ih => exact .limit ih (stillLife_limSup hS)
  have hge6 : ∀ m k : Nat, 6 ≤ m → HasStage blinker m k (toConfig gFinal) := by
    intro m k hm
    have hmeq : m = 6 + (m - 6) := by omega
    rw [hmeq]
    have hk := hasStage_succ_iter (hge6_0 (m - 6)) k
    rwa [golIter_stillLife hS k] at hk
  refine ⟨toConfig gFinal, hS, hstage525, hge25, hge6, ?_, ?_⟩
  · intro m k hm
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨golIter k (toConfig g0), hasStage_succ_iter hs0 k,
        periodic_noneFixed check_w0.1 check_w0.2.1 check_w0.2.2.1 k⟩
    · exact ⟨golIter k (toConfig g1), hasStage_succ_iter hs1 k,
        periodic_noneFixed check_w1.1 check_w1.2.1 check_w1.2.2.1 k⟩
    · exact ⟨golIter k (toConfig g2), hasStage_succ_iter hs2 k,
        periodic_noneFixed check_w2.1 check_w2.2.1 check_w2.2.2.1 k⟩
    · exact ⟨golIter k (toConfig g3), hasStage_succ_iter hs3 k,
        periodic_noneFixed check_w3.1 check_w3.2.1 check_w3.2.2.1 k⟩
    · exact ⟨golIter k (toConfig g4), hasStage_succ_iter hs4 k,
        periodic_noneFixed check_w4.1 check_w4.2.1 check_w4.2.2.1 k⟩
  · intro k hk
    exact ⟨golIter k (toConfig g5), hasStage_succ_iter hs5 k,
      noneFixed_sound 25 g5 hall25 check_w5.2.2.1 k hk⟩

theorem OMA.solution : type_of% @OMA.S_mo_167906.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C m k D₁ D₂ h₁ h₂
    exact hasStage_unique h₁ h₂
  · intro C hS m k
    exact stillLife_hasStage hS m k
  · exact boundedBy_step
  · exact eventually_periodic_limSup
  · exact oscillator_strict_expand
  · exact blinker_stabilization
