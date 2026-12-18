import OMAStatements.S_mo_270703

open OMA.S_mo_270703

namespace OMA.P_mo_270703

/-! ### Section 1: Part 1 Proof (Change-of-Generators Finite Presentability) -/

private theorem evalWord_append {G : Type} (grp : Grp G) {n : Nat} (gen : Fin n → G)
    (u v : Word n) :
    evalWord grp gen (u ++ v) = grp.mul (evalWord grp gen u) (evalWord grp gen v) := by
  induction u with
  | nil =>
    simp [evalWord, grp.one_mul]
  | cons s rest ih =>
    simp [evalWord, ih, grp.mul_assoc]

private theorem evalSigned_inv {G : Type} (grp : Grp G) {n : Nat} (gen : Fin n → G)
    (s : SignedGen n) :
    evalSigned grp gen s.inv = grp.inv (evalSigned grp gen s) := by
  cases hs : s.pos with
  | true =>
    simp [SignedGen.inv, evalSigned, hs]
  | false =>
    simp [SignedGen.inv, evalSigned, hs]
    have h1 : grp.mul (gen s.idx) (grp.inv (gen s.idx)) = grp.one := grp.mul_inv (gen s.idx)
    have h2 : grp.mul (grp.inv (gen s.idx)) (grp.inv (grp.inv (gen s.idx))) = grp.one :=
      grp.mul_inv (grp.inv (gen s.idx))
    calc gen s.idx
        = grp.mul (gen s.idx) grp.one := (grp.mul_one _).symm
      _ = grp.mul (gen s.idx) (grp.mul (grp.inv (gen s.idx)) (grp.inv (grp.inv (gen s.idx)))) := by rw [h2]
      _ = grp.mul (grp.mul (gen s.idx) (grp.inv (gen s.idx))) (grp.inv (grp.inv (gen s.idx))) := (grp.mul_assoc _ _ _).symm
      _ = grp.mul grp.one (grp.inv (grp.inv (gen s.idx))) := by rw [h1]
      _ = grp.inv (grp.inv (gen s.idx)) := grp.one_mul _

private theorem grp_inv_mul_rev {G : Type} (grp : Grp G) (x y : G) :
    grp.inv (grp.mul x y) = grp.mul (grp.inv y) (grp.inv x) := by
  have h1 : grp.mul (grp.mul (grp.inv y) (grp.inv x)) (grp.mul x y) = grp.one := by
    calc grp.mul (grp.mul (grp.inv y) (grp.inv x)) (grp.mul x y)
        = grp.mul (grp.inv y) (grp.mul (grp.inv x) (grp.mul x y)) := grp.mul_assoc _ _ _
      _ = grp.mul (grp.inv y) (grp.mul (grp.mul (grp.inv x) x) y) := by rw [grp.mul_assoc]
      _ = grp.mul (grp.inv y) (grp.mul grp.one y) := by rw [grp.inv_mul]
      _ = grp.mul (grp.inv y) y := by rw [grp.one_mul]
      _ = grp.one := grp.inv_mul y
  calc grp.inv (grp.mul x y)
      = grp.mul grp.one (grp.inv (grp.mul x y)) := (grp.one_mul _).symm
    _ = grp.mul (grp.mul (grp.mul (grp.inv y) (grp.inv x)) (grp.mul x y)) (grp.inv (grp.mul x y)) := by rw [h1]
    _ = grp.mul (grp.mul (grp.inv y) (grp.inv x)) (grp.mul (grp.mul x y) (grp.inv (grp.mul x y))) := grp.mul_assoc _ _ _
    _ = grp.mul (grp.mul (grp.inv y) (grp.inv x)) grp.one := by rw [grp.mul_inv]
    _ = grp.mul (grp.inv y) (grp.inv x) := grp.mul_one _

private theorem grp_inv_one {G : Type} (grp : Grp G) : grp.inv grp.one = grp.one := by
  calc grp.inv grp.one
      = grp.mul (grp.inv grp.one) grp.one := (grp.mul_one _).symm
    _ = grp.one := grp.inv_mul grp.one

private theorem evalWord_inv {G : Type} (grp : Grp G) {n : Nat} (gen : Fin n → G) (w : Word n) :
    evalWord grp gen (wordInv w) = grp.inv (evalWord grp gen w) := by
  induction w with
  | nil =>
    simp [wordInv, evalWord, grp_inv_one]
  | cons s rest ih =>
    simp [wordInv, evalWord, evalWord_append, ih, evalSigned_inv, grp.mul_one, grp_inv_mul_rev]

private theorem wordInv_append {n : Nat} (u v : Word n) :
    wordInv (u ++ v) = wordInv v ++ wordInv u := by
  induction u with
  | nil => simp [wordInv]
  | cons s rest ih => simp [wordInv, ih, List.append_assoc]

private theorem signedGen_inv_inv {n : Nat} (s : SignedGen n) : s.inv.inv = s := by
  cases s with | mk idx pos => cases pos <;> rfl

private theorem wordInv_inv {n : Nat} (w : Word n) : wordInv (wordInv w) = w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    simp [wordInv, wordInv_append, ih, signedGen_inv_inv]

private def substWord {m k : Nat} (f : Fin m → Word k) : Word m → Word k
  | [] => []
  | s :: rest => (if s.pos then f s.idx else wordInv (f s.idx)) ++ substWord f rest

private theorem substWord_append {m k : Nat} (f : Fin m → Word k) (u v : Word m) :
    substWord f (u ++ v) = substWord f u ++ substWord f v := by
  induction u with
  | nil => rfl
  | cons s rest ih => simp [substWord, ih, List.append_assoc]

private theorem substWord_inv {m k : Nat} (f : Fin m → Word k) (w : Word m) :
    substWord f (wordInv w) = wordInv (substWord f w) := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    simp [wordInv, substWord, substWord_append, ih, wordInv_append]
    cases hs : s.pos with
    | true => simp [SignedGen.inv, hs]
    | false => simp [SignedGen.inv, hs, wordInv_inv]

private theorem evalWord_subst {G : Type} (grp : Grp G) {m k : Nat}
    (gen1 : Fin m → G) (gen2 : Fin k → G) (f : Fin m → Word k)
    (hf : ∀ i : Fin m, evalWord grp gen2 (f i) = gen1 i) (w : Word m) :
    evalWord grp gen2 (substWord f w) = evalWord grp gen1 w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    simp [substWord, evalWord, evalWord_append, ih]
    cases hs : s.pos with
    | true => simp [evalSigned, hs, hf]
    | false => simp [evalSigned, hs, evalWord_inv, hf]

private theorem inc_insert_word_inv {n : Nat} {R : List (Word n)} (u v w : Word n)
    (h : InNormalClosure n R (u ++ v)) :
    InNormalClosure n R (u ++ w ++ wordInv w ++ v) := by
  induction w generalizing u v with
  | nil =>
    simpa [wordInv] using h
  | cons s rest ih =>
    have h1 : InNormalClosure n R ((u ++ [s]) ++ ([s.inv] ++ v)) := by
      have := InNormalClosure.insertPair u v s h
      simpa [List.append_assoc] using this
    have h2 := ih (u ++ [s]) ([s.inv] ++ v) h1
    simpa [wordInv, List.append_assoc] using h2

private theorem inc_cancel_word_inv {n : Nat} {R : List (Word n)} (u v w : Word n)
    (h : InNormalClosure n R (u ++ w ++ wordInv w ++ v)) :
    InNormalClosure n R (u ++ v) := by
  induction w generalizing u v with
  | nil =>
    simpa [wordInv] using h
  | cons s rest ih =>
    have h1 : InNormalClosure n R ((u ++ [s]) ++ rest ++ wordInv rest ++ ([s.inv] ++ v)) := by
      simpa [wordInv, List.append_assoc] using h
    have h2 : InNormalClosure n R ((u ++ [s]) ++ ([s.inv] ++ v)) := ih (u ++ [s]) ([s.inv] ++ v) h1
    have h3 : InNormalClosure n R (u ++ [s, s.inv] ++ v) := by
      simpa [List.append_assoc] using h2
    exact InNormalClosure.cancelPair u v s h3

private theorem inc_cancel_inv_word {n : Nat} {R : List (Word n)} (u v w : Word n)
    (h : InNormalClosure n R (u ++ wordInv w ++ w ++ v)) :
    InNormalClosure n R (u ++ v) := by
  have h' : InNormalClosure n R (u ++ wordInv w ++ wordInv (wordInv w) ++ v) := by
    rwa [wordInv_inv]
  exact inc_cancel_word_inv u v (wordInv w) h'

private theorem inc_subst_map {m k : Nat} {R1 : List (Word m)} {R2 : List (Word k)}
    (f : Fin m → Word k)
    (hR : ∀ r : Word m, r ∈ R1 → substWord f r ∈ R2)
    {w : Word m} (hw : InNormalClosure m R1 w) :
    InNormalClosure k R2 (substWord f w) := by
  induction hw with
  | nil => exact InNormalClosure.nil
  | mem r hr => exact InNormalClosure.mem _ (hR r hr)
  | inv w _ ih =>
    rw [substWord_inv]
    exact InNormalClosure.inv _ ih
  | mul u v _ _ ihu ihv =>
    rw [substWord_append]
    exact InNormalClosure.mul _ _ ihu ihv
  | conj u w _ ih =>
    rw [substWord_append, substWord_append, substWord_inv]
    exact InNormalClosure.conj _ _ ih
  | insertPair u v s _ ih =>
    rw [substWord_append, substWord_append]
    have hpair : substWord f [s, s.inv] = substWord f [s] ++ wordInv (substWord f [s]) := by
      have : [s, s.inv] = [s] ++ wordInv [s] := by simp [wordInv]
      rw [this, substWord_append, substWord_inv]
    rw [hpair, ← List.append_assoc]
    rw [substWord_append] at ih
    exact inc_insert_word_inv (substWord f u) (substWord f v) (substWord f [s]) ih
  | cancelPair u v s _ ih =>
    rw [substWord_append]
    rw [substWord_append, substWord_append] at ih
    have hpair : substWord f [s, s.inv] = substWord f [s] ++ wordInv (substWord f [s]) := by
      have : [s, s.inv] = [s] ++ wordInv [s] := by simp [wordInv]
      rw [this, substWord_append, substWord_inv]
    rw [hpair, ← List.append_assoc] at ih
    exact inc_cancel_word_inv (substWord f u) (substWord f v) (substWord f [s]) ih

private theorem inc_sound {G : Type} (grp : Grp G) {n : Nat} (gen : Fin n → G)
    (R : List (Word n)) (hR : ∀ r ∈ R, evalWord grp gen r = grp.one)
    {w : Word n} (hw : InNormalClosure n R w) :
    evalWord grp gen w = grp.one := by
  induction hw with
  | nil => rfl
  | mem r hr => exact hR r hr
  | inv w _ ih =>
    rw [evalWord_inv, ih, grp_inv_one]
  | mul u v _ _ ihu ihv =>
    rw [evalWord_append, ihu, ihv, grp.one_mul]
  | conj u w _ ih =>
    rw [evalWord_append, evalWord_append, ih, grp.mul_one, evalWord_inv, grp.mul_inv]
  | insertPair u v s _ ih =>
    rw [evalWord_append, evalWord_append]
    have hpair : evalWord grp gen [s, s.inv] = grp.one := by
      simp [evalWord, evalSigned_inv, grp.mul_one, grp.mul_inv]
    rw [hpair, grp.mul_one, ← evalWord_append]
    exact ih
  | cancelPair u v s _ ih =>
    rw [evalWord_append, evalWord_append] at ih
    have hpair : evalWord grp gen [s, s.inv] = grp.one := by
      simp [evalWord, evalSigned_inv, grp.mul_one, grp.mul_inv]
    rw [hpair, grp.mul_one, ← evalWord_append] at ih
    exact ih

private theorem inc_equiv_step {n : Nat} {R : List (Word n)} {a b c d : Word n}
    (hab : InNormalClosure n R (a ++ wordInv b))
    (hcd : InNormalClosure n R (c ++ wordInv d)) :
    InNormalClosure n R ((a ++ c) ++ wordInv (b ++ d)) := by
  rw [wordInv_append]
  have h1 : InNormalClosure n R (a ++ (c ++ wordInv d) ++ wordInv a) :=
    InNormalClosure.conj a (c ++ wordInv d) hcd
  have h2 : InNormalClosure n R ((a ++ (c ++ wordInv d) ++ wordInv a) ++ (a ++ wordInv b)) :=
    InNormalClosure.mul _ _ h1 hab
  have h3 : InNormalClosure n R ((a ++ c ++ wordInv d) ++ wordInv a ++ a ++ wordInv b) := by
    simpa [List.append_assoc] using h2
  have h4 : InNormalClosure n R ((a ++ c ++ wordInv d) ++ wordInv b) :=
    inc_cancel_inv_word (a ++ c ++ wordInv d) (wordInv b) a h3
  simpa [List.append_assoc] using h4

private theorem part1_proof : Part1FinitePresentationInvariance := by
  intro G grp m k gen1 gen2 w12 w21 R1 hw12 hw21 hpres1
  let rel1 : List (Word k) := R1.map (substWord w12)
  let rel2 : List (Word k) :=
    (List.finRange k).map (fun j => [⟨j, false⟩] ++ substWord w12 (w21 j))
  let R2 : List (Word k) := rel1 ++ rel2
  refine ⟨R2, ?_, ?_⟩
  · simp [R2, rel1, rel2, List.length_finRange]
  · have hR2_sound : ∀ r ∈ R2, evalWord grp gen2 r = grp.one := by
      intro r hr
      rcases List.mem_append.mp hr with hr1 | hr2
      · rcases List.mem_map.mp hr1 with ⟨r0, hr0, rfl⟩
        rw [evalWord_subst grp gen1 gen2 w12 hw12 r0]
        exact (hpres1 r0).mpr (InNormalClosure.mem r0 hr0)
      · rcases List.mem_map.mp hr2 with ⟨j, _, rfl⟩
        rw [evalWord_append, evalWord_subst grp gen1 gen2 w12 hw12 (w21 j), hw21 j]
        simp [evalWord, evalSigned, grp.mul_one, grp.inv_mul]
    intro w
    constructor
    · intro hw_one
      have hgen_diff : ∀ s : SignedGen k,
          InNormalClosure k R2 ([s] ++ wordInv (substWord w12 (substWord w21 [s]))) := by
        intro s
        rcases s with ⟨sidx, spos⟩
        have hmem : [⟨sidx, false⟩] ++ substWord w12 (w21 sidx) ∈ R2 := by
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨sidx, List.mem_finRange sidx, rfl⟩
        have hinc : InNormalClosure k R2 ([⟨sidx, false⟩] ++ substWord w12 (w21 sidx)) :=
          InNormalClosure.mem _ hmem
        cases spos with
        | true =>
          have hsub : substWord w12 (substWord w21 [⟨sidx, true⟩]) = substWord w12 (w21 sidx) := by
            simp [substWord]
          rw [hsub]
          have hinv := InNormalClosure.inv _ hinc
          rw [wordInv_append] at hinv
          have hconj := InNormalClosure.conj [⟨sidx, true⟩]
            (wordInv (substWord w12 (w21 sidx)) ++ wordInv [⟨sidx, false⟩]) hinv
          have hwi : wordInv [⟨sidx, false⟩] = [⟨sidx, true⟩] := rfl
          rw [hwi] at hconj
          have hconj' : InNormalClosure k R2
              (([⟨sidx, true⟩] ++ wordInv (substWord w12 (w21 sidx))) ++ [⟨sidx, true⟩] ++ wordInv [⟨sidx, true⟩] ++ []) := by
            simpa [List.append_assoc] using hconj
          have hc := inc_cancel_word_inv ([⟨sidx, true⟩] ++ wordInv (substWord w12 (w21 sidx))) [] [⟨sidx, true⟩] hconj'
          simpa using hc
        | false =>
          have hsub : substWord w12 (substWord w21 [⟨sidx, false⟩]) = wordInv (substWord w12 (w21 sidx)) := by
            simp [substWord, substWord_inv]
          rw [hsub, wordInv_inv]
          exact hinc
      have hw_diff : ∀ u : Word k,
          InNormalClosure k R2 (u ++ wordInv (substWord w12 (substWord w21 u))) := by
        intro u
        induction u with
        | nil => exact InNormalClosure.nil
        | cons s rest ih =>
          have h1 := hgen_diff s
          have h2 := inc_equiv_step h1 ih
          have hsub : substWord w12 (substWord w21 (s :: rest)) =
              substWord w12 (substWord w21 [s]) ++ substWord w12 (substWord w21 rest) := by
            have : s :: rest = [s] ++ rest := rfl
            rw [this, substWord_append, substWord_append]
          simpa [hsub] using h2
      have h1_eval : evalWord grp gen1 (substWord w21 w) = grp.one := by
        rw [evalWord_subst grp gen2 gen1 w21 hw21 w]
        exact hw_one
      have h1_inc : InNormalClosure m R1 (substWord w21 w) := (hpres1 (substWord w21 w)).mp h1_eval
      have h2_sub : InNormalClosure k R2 (substWord w12 (substWord w21 w)) :=
        inc_subst_map w12 (fun r hr => List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) h1_inc
      have hmul := InNormalClosure.mul _ _ (hw_diff w) h2_sub
      have hmul' : InNormalClosure k R2
          (w ++ wordInv (substWord w12 (substWord w21 w)) ++ substWord w12 (substWord w21 w) ++ []) := by
        simpa [List.append_assoc] using hmul
      have hfin := inc_cancel_inv_word w [] (substWord w12 (substWord w21 w)) hmul'
      simpa using hfin
    · exact inc_sound grp gen2 R2 hR2_sound

/-! ### Section 2: Part 2 Proof (Free Group `F₂`: Metric, `0`-Thin Triangles, 5 Cone Types) -/

private theorem gen2_inv_inv (x : Gen2) : x.inv.inv = x := by
  cases x <;> rfl

private theorem gen2_inv_inj {x y : Gen2} (h : x.inv = y.inv) : x = y := by
  have := congrArg Gen2.inv h
  simpa [gen2_inv_inv] using this

private def lcp2 : List Gen2 → List Gen2 → Nat
  | x :: xs, y :: ys => if x = y then 1 + lcp2 xs ys else 0
  | _, _ => 0

private theorem lcp2_self (u : List Gen2) : lcp2 u u = u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [lcp2, ih]; omega

private theorem lcp2_comm (u v : List Gen2) : lcp2 u v = lcp2 v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons x xs ih =>
    cases v with
    | nil => rfl
    | cons y ys =>
      unfold lcp2
      cases (inferInstance : Decidable (x = y)) with
      | isTrue h => subst h; simp [ih]
      | isFalse h =>
        have h' : y ≠ x := fun heq => h heq.symm
        simp [h, h']

private theorem lcp2_le_left (u v : List Gen2) : lcp2 u v ≤ u.length := by
  induction u generalizing v with
  | nil => simp [lcp2]
  | cons x xs ih =>
    cases v with
    | nil => simp [lcp2]
    | cons y ys =>
      unfold lcp2
      split
      · have := ih ys; simp; omega
      · simp

private theorem lcp2_le_right (u v : List Gen2) : lcp2 u v ≤ v.length := by
  rw [lcp2_comm]; exact lcp2_le_left v u

private theorem lcp2_ultrametric (u v w : List Gen2) :
    min (lcp2 u v) (lcp2 v w) ≤ lcp2 u w := by
  induction u generalizing v w with
  | nil => simp [lcp2]
  | cons x xs ih =>
    cases v with
    | nil => simp [lcp2]
    | cons y ys =>
      cases w with
      | nil => simp [lcp2]
      | cons z zs =>
        unfold lcp2
        cases (inferInstance : Decidable (x = y)) with
        | isTrue hxy =>
          subst hxy
          cases (inferInstance : Decidable (x = z)) with
          | isTrue hyz =>
            subst hyz
            simp
            have := ih ys zs
            omega
          | isFalse hyz => simp [hyz]
        | isFalse hxy => simp [hxy]

private theorem f2InvList_reverse (u : List Gen2) :
    (f2InvList u).reverse = u.map Gen2.inv := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [f2InvList, ih]

private theorem f2AppendRev_no_cancel :
    ∀ (u v : List Gen2),
      IsReduced2 u →
      (∀ (p : Gen2) (ps : List Gen2) (q : Gen2) (qs : List Gen2),
        u = p :: ps → v = q :: qs → p ≠ q.inv) →
      f2AppendRev u v = u.reverse ++ v
  | [], _, _, _ => by simp [f2AppendRev]
  | [x], v, _, hne => by
    cases v with
    | nil => simp [f2AppendRev, f2Cons]
    | cons y ys =>
      have hxy : x ≠ y.inv := hne x [] y ys rfl rfl
      simp [f2AppendRev, f2Cons, hxy]
  | x :: z :: xs, v, hred, hne => by
    have hxz : x ≠ z.inv := hred.1
    have hred_tail : IsReduced2 (z :: xs) := hred.2
    cases v with
    | nil =>
      change f2AppendRev (z :: xs) (f2Cons x []) = (x :: z :: xs).reverse ++ []
      have hcons : f2Cons x [] = [x] := rfl
      rw [hcons]
      have hih := f2AppendRev_no_cancel (z :: xs) [x] hred_tail (by
        intro p _ q _ hp hq
        injection hp with hp1 _
        injection hq with hq1 _
        subst hp1; subst hq1
        intro heq
        exact hxz (by rw [heq, gen2_inv_inv]))
      rw [hih]
      simp [List.append_assoc]
    | cons y ys =>
      have hxy : x ≠ y.inv := hne x (z :: xs) y ys rfl rfl
      change f2AppendRev (z :: xs) (f2Cons x (y :: ys)) = (x :: z :: xs).reverse ++ (y :: ys)
      have hcons : f2Cons x (y :: ys) = x :: y :: ys := by simp [f2Cons, hxy]
      rw [hcons]
      have hih := f2AppendRev_no_cancel (z :: xs) (x :: y :: ys) hred_tail (by
        intro p _ q _ hp hq
        injection hp with hp1 _
        injection hq with hq1 _
        subst hp1; subst hq1
        intro heq
        exact hxz (by rw [heq, gen2_inv_inv]))
      rw [hih]
      simp [List.append_assoc]

private theorem isReduced2_map_inv (u : List Gen2) (hu : IsReduced2 u) :
    IsReduced2 (u.map Gen2.inv) := by
  induction u with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      refine ⟨?_, ih hu.2⟩
      intro heq
      rw [gen2_inv_inv] at heq
      exact hu.1 (by rw [← heq, gen2_inv_inv])

private theorem f2Dist_eq_lcp (u v : List Gen2) (hu : IsReduced2 u) :
    f2Dist u v = u.length + v.length - 2 * lcp2 u v := by
  unfold f2Dist f2MulList
  rw [f2InvList_reverse]
  induction u generalizing v with
  | nil =>
    simp [f2AppendRev, lcp2]
  | cons x xs ih =>
    cases v with
    | nil =>
      have hnc := f2AppendRev_no_cancel (x.inv :: xs.map Gen2.inv) []
        (isReduced2_map_inv (x :: xs) hu)
        (fun _ _ _ _ _ h => by cases h)
      simp only [List.map_cons]
      rw [hnc]
      simp [lcp2]
    | cons y ys =>
      simp only [List.map_cons, f2AppendRev]
      cases (inferInstance : Decidable (x = y)) with
      | isTrue hxy =>
        subst hxy
        have hcons : f2Cons x.inv (x :: ys) = ys := by simp [f2Cons]
        rw [hcons]
        have hu_tail : IsReduced2 xs := by
          cases xs with
          | nil => trivial
          | cons _ _ => exact hu.2
        have hrec := ih ys hu_tail
        have hl : lcp2 (x :: xs) (x :: ys) = 1 + lcp2 xs ys := by simp [lcp2]
        have hle1 := lcp2_le_left xs ys
        have hle2 := lcp2_le_right xs ys
        rw [hl, hrec]
        simp
        omega
      | isFalse hxy =>
        have hneq : x.inv ≠ y.inv := fun heq => hxy (gen2_inv_inj heq)
        have hnc := f2AppendRev_no_cancel (x.inv :: xs.map Gen2.inv) (y :: ys)
          (isReduced2_map_inv (x :: xs) hu)
          (by
            intro p _ q _ hp hq
            injection hp with hp1 _
            injection hq with hq1 _
            subst hp1; subst hq1
            exact hneq)
        have hlen : (f2AppendRev (xs.map Gen2.inv) (f2Cons x.inv (y :: ys))).length =
            (x.inv :: xs.map Gen2.inv).reverse.length + (y :: ys).length := by
          have : f2AppendRev (xs.map Gen2.inv) (f2Cons x.inv (y :: ys)) =
              f2AppendRev (x.inv :: xs.map Gen2.inv) (y :: ys) := rfl
          rw [this, hnc, List.length_append]
        rw [hlen]
        have hl : lcp2 (x :: xs) (y :: ys) = 0 := by simp [lcp2, hxy]
        rw [hl]
        simp

private theorem isReduced2_reverse (u : List Gen2) (hu : IsReduced2 u) :
    IsReduced2 u.reverse := by
  induction u with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      have htail : IsReduced2 (ys.reverse ++ [y]) := by
        simpa [List.reverse_cons] using ih hu.2
      have happend : ∀ (l : List Gen2) (c : Gen2),
          IsReduced2 l →
          (∀ init d, l = init ++ [d] → d ≠ c.inv) →
          IsReduced2 (l ++ [c]) := by
        intro l c hl hlast
        induction l with
        | nil => trivial
        | cons p ps ihp =>
          cases ps with
          | nil =>
            exact ⟨hlast [] p rfl, trivial⟩
          | cons q qs =>
            exact ⟨hl.1, ihp hl.2 (fun init d heq => hlast (p :: init) d (by simp [heq]))⟩
      simp only [List.reverse_cons]
      apply happend (ys.reverse ++ [y]) x htail
      intro init d heq
      have hdy : d = y := by
        have h1 := List.append_inj_right' heq rfl
        injection h1 with h2
        exact h2.symm
      subst hdy
      intro heqx
      exact hu.1 (by rw [heqx, gen2_inv_inv])

private theorem f2Dist_from_empty (v : List Gen2) : f2Dist [] v = v.length := by
  simp [f2Dist, f2MulList, f2InvList, f2AppendRev]

private theorem f2MulList_len_eq_add_iff (g h : List Gen2) (hg : IsReduced2 g) :
    (f2MulList g h).length = g.length + h.length ↔
    (g = [] ∨ h = [] ∨ ∀ (init : List Gen2) (x : Gen2) (y : Gen2) (ys : List Gen2),
      g = init ++ [x] → h = y :: ys → x ≠ y.inv) := by
  unfold f2MulList
  cases hrev : g.reverse with
  | nil =>
    have hg0 : g = [] := by
      have := congrArg List.reverse hrev
      simpa using this
    subst hg0
    simp [f2AppendRev]
  | cons x xs =>
    have hg_eq : g = xs.reverse ++ [x] := by
      have := congrArg List.reverse hrev
      simpa using this
    cases h with
    | nil =>
      have hnc := f2AppendRev_no_cancel (x :: xs) [] (by rw [← hrev]; exact isReduced2_reverse g hg)
        (fun _ _ _ _ _ hn => by cases hn)
      rw [hnc]
      simp [hg_eq]
    | cons y ys =>
      cases (inferInstance : Decidable (x = y.inv)) with
      | isTrue hxy =>
        subst hxy
        have hlen_lt : (f2AppendRev (y.inv :: xs) (y :: ys)).length < g.length + (y :: ys).length := by
          have hstep : f2AppendRev (y.inv :: xs) (y :: ys) = f2AppendRev xs ys := by
            simp [f2AppendRev, f2Cons]
          rw [hstep]
          have hbound : ∀ (l1 l2 : List Gen2), (f2AppendRev l1 l2).length ≤ l1.length + l2.length := by
            intro l1
            induction l1 with
            | nil => intro l2; simp [f2AppendRev]
            | cons p ps ihp =>
              intro l2
              simp only [f2AppendRev]
              have h1 := ihp (f2Cons p l2)
              have h2 : (f2Cons p l2).length ≤ l2.length + 1 := by
                cases l2 with
                | nil => simp [f2Cons]
                | cons q qs =>
                  unfold f2Cons
                  cases (inferInstance : Decidable (p = q.inv)) with
                  | isTrue ht => simp [ht]; omega
                  | isFalse hf => simp [hf]
              simp at h1 ⊢
              omega
          have hb := hbound xs ys
          have hglen : g.length = xs.length + 1 := by rw [hg_eq]; simp
          rw [hglen]
          simp
          omega
        constructor
        · intro heq; omega
        · intro hor
          rcases hor with hg0 | hh0 | hne
          · rw [hg0] at hg_eq; simp at hg_eq
          · cases hh0
          · exact absurd rfl (hne xs.reverse y.inv y ys hg_eq rfl)
      | isFalse hxy =>
        have hnc := f2AppendRev_no_cancel (x :: xs) (y :: ys)
          (by rw [← hrev]; exact isReduced2_reverse g hg)
          (by
            intro p _ q _ hp hq
            injection hp with hp1 _
            injection hq with hq1 _
            subst hp1; subst hq1
            exact hxy)
        rw [hnc]
        have hlen : ((x :: xs).reverse ++ y :: ys).length = g.length + (y :: ys).length := by
          rw [hg_eq]; simp; omega
        constructor
        · intro _
          right; right
          intro init x' y' ys' h1 h2
          injection h2 with hy' _
          subst hy'
          have hx' : x' = x := by
            rw [hg_eq] at h1
            have h3 := List.append_inj_right' h1 rfl
            injection h3 with h4
            exact h4.symm
          subst hx'
          exact hxy
        · intro _; exact hlen

private theorem f2_cone_sep_nil (y : Gen2) :
    ¬ (coneType f2Dist [] f2MulList [] [y.inv] ↔ coneType f2Dist [] f2MulList [y] [y.inv]) := by
  cases y <;> (simp only [coneType]; decide)

private theorem f2_cone_sep_gen (x y : Gen2) (hne : x ≠ y) :
    ¬ (coneType f2Dist [] f2MulList [x] [x.inv] ↔ coneType f2Dist [] f2MulList [y] [x.inv]) := by
  cases x <;> cases y <;> first | exact absurd rfl hne | (simp only [coneType]; decide)

private theorem part2_proof : Part2FreeGroupHyperbolicAndFiveCones := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [f2Dist_eq_lcp u.val u.val u.property, lcp2_self]
    omega
  · intro u v
    rw [f2Dist_eq_lcp u.val v.val u.property, f2Dist_eq_lcp v.val u.val v.property, lcp2_comm]
    omega
  · intro u v w
    rw [f2Dist_eq_lcp u.val w.val u.property,
        f2Dist_eq_lcp u.val v.val u.property,
        f2Dist_eq_lcp v.val w.val v.property]
    have h1 := lcp2_ultrametric u.val v.val w.val
    have h2 := lcp2_le_left u.val v.val
    have h3 := lcp2_le_right u.val v.val
    have h4 := lcp2_le_left v.val w.val
    have h5 := lcp2_le_right v.val w.val
    have h6 := lcp2_le_left u.val w.val
    have h7 := lcp2_le_right u.val w.val
    omega
  · intro u v w x hgeo
    rw [f2Dist_eq_lcp u.val x.val u.property,
        f2Dist_eq_lcp x.val v.val x.property,
        f2Dist_eq_lcp u.val v.val u.property] at hgeo
    rw [f2Dist_eq_lcp u.val x.val u.property,
        f2Dist_eq_lcp x.val w.val x.property,
        f2Dist_eq_lcp u.val w.val u.property,
        f2Dist_eq_lcp v.val x.val v.property,
        f2Dist_eq_lcp v.val w.val v.property]
    have h_ux_l := lcp2_le_left u.val x.val
    have h_ux_r := lcp2_le_right u.val x.val
    have h_xv_l := lcp2_le_left x.val v.val
    have h_xv_r := lcp2_le_right x.val v.val
    have h_uv_l := lcp2_le_left u.val v.val
    have h_uv_r := lcp2_le_right u.val v.val
    have h_uw_l := lcp2_le_left u.val w.val
    have h_uw_r := lcp2_le_right u.val w.val
    have h_xw_l := lcp2_le_left x.val w.val
    have h_xw_r := lcp2_le_right x.val w.val
    have h_vw_l := lcp2_le_left v.val w.val
    have h_vw_r := lcp2_le_right v.val w.val
    have h_vx_eq : lcp2 v.val x.val = lcp2 x.val v.val := lcp2_comm v.val x.val
    rw [h_vx_eq]
    have h_tri_uxv := lcp2_ultrametric u.val x.val v.val
    have hx_split : lcp2 u.val x.val = x.val.length ∨ lcp2 x.val v.val = x.val.length := by
      omega
    rcases hx_split with hux | hxv
    · -- `x` is a prefix of `u`
      cases (inferInstance : Decidable (lcp2 x.val w.val = x.val.length)) with
      | isTrue hxw =>
        cases (inferInstance : Decidable (lcp2 u.val w.val = x.val.length)) with
        | isTrue huw =>
          left; omega
        | isFalse huw =>
          right
          have h1 := lcp2_ultrametric u.val x.val w.val
          have h2 := lcp2_ultrametric v.val x.val w.val
          have h3 := lcp2_ultrametric v.val w.val u.val
          have hc1 : lcp2 v.val x.val = lcp2 x.val v.val := lcp2_comm v.val x.val
          have hc2 : lcp2 w.val u.val = lcp2 u.val w.val := lcp2_comm w.val u.val
          have hc3 : lcp2 v.val u.val = lcp2 u.val v.val := lcp2_comm v.val u.val
          omega
      | isFalse hxw =>
        left
        have h1 := lcp2_ultrametric u.val x.val w.val
        have h2 := lcp2_ultrametric x.val u.val w.val
        have hc : lcp2 x.val u.val = lcp2 u.val x.val := lcp2_comm x.val u.val
        omega
    · -- `x` is a prefix of `v`
      cases (inferInstance : Decidable (lcp2 x.val w.val = x.val.length)) with
      | isTrue hxw =>
        cases (inferInstance : Decidable (lcp2 v.val w.val = x.val.length)) with
        | isTrue hvw =>
          right; omega
        | isFalse hvw =>
          left
          have h1 := lcp2_ultrametric v.val x.val w.val
          have h2 := lcp2_ultrametric u.val x.val w.val
          have h3 := lcp2_ultrametric u.val w.val v.val
          have hc1 : lcp2 v.val x.val = lcp2 x.val v.val := lcp2_comm v.val x.val
          have hc2 : lcp2 w.val v.val = lcp2 v.val w.val := lcp2_comm w.val v.val
          omega
      | isFalse hxw =>
        right
        have h1 := lcp2_ultrametric v.val x.val w.val
        have h2 := lcp2_ultrametric x.val v.val w.val
        have hc : lcp2 v.val x.val = lcp2 x.val v.val := lcp2_comm v.val x.val
        omega
  · -- Exactly 5 cone types in `F₂`
    let rep : Fin 5 → Free2
      | ⟨0, _⟩ => ⟨[], trivial⟩
      | ⟨1, _⟩ => ⟨[.a], trivial⟩
      | ⟨2, _⟩ => ⟨[.aInv], trivial⟩
      | ⟨3, _⟩ => ⟨[.b], trivial⟩
      | ⟨4, _⟩ => ⟨[.bInv], trivial⟩
    refine ⟨rep, ?_, ?_⟩
    · intro g
      cases hrev : g.val.reverse with
      | nil =>
        have hg0 : g.val = [] := by
          have := congrArg List.reverse hrev
          simpa using this
        refine ⟨⟨0, by omega⟩, fun h => ?_⟩
        simp [rep, hg0]
      | cons x xs =>
        have hg_eq : g.val = xs.reverse ++ [x] := by
          have := congrArg List.reverse hrev
          simpa using this
        let idx : Fin 5 := match x with
          | .a => ⟨1, by omega⟩
          | .aInv => ⟨2, by omega⟩
          | .b => ⟨3, by omega⟩
          | .bInv => ⟨4, by omega⟩
        refine ⟨idx, fun h => ?_⟩
        unfold coneType
        rw [f2Dist_from_empty, f2Dist_from_empty, f2Dist_from_empty,
            f2Dist_from_empty, f2Dist_from_empty,
            f2MulList_len_eq_add_iff g.val h.val g.property,
            f2MulList_len_eq_add_iff (rep idx).val h.val (rep idx).property]
        have hrep_eq : (rep idx).val = [x] := by cases x <;> rfl
        rw [hrep_eq]
        constructor
        · intro hor
          rcases hor with hg0 | hh0 | hne
          · rw [hg0] at hg_eq; simp at hg_eq
          · right; left; exact hh0
          · right; right
            intro init x' y' ys' h1 h2
            have hx' : x' = x := by
              have : [x] = [] ++ [x] := rfl
              rw [this] at h1
              have h3 := List.append_inj_right' h1 rfl
              injection h3 with h4
              exact h4.symm
            rw [hx']
            exact hne xs.reverse x y' ys' hg_eq h2
        · intro hor
          rcases hor with hr0 | hh0 | hne
          · cases hr0
          · right; left; exact hh0
          · right; right
            intro init x' y' ys' h1 h2
            have hx' : x' = x := by
              rw [hg_eq] at h1
              have h3 := List.append_inj_right' h1 rfl
              injection h3 with h4
              exact h4.symm
            rw [hx']
            exact hne [] x y' ys' rfl h2
    · intro i j hij
      let genOf : Fin 5 → Option Gen2
        | ⟨0, _⟩ => none
        | ⟨1, _⟩ => some .a
        | ⟨2, _⟩ => some .aInv
        | ⟨3, _⟩ => some .b
        | ⟨4, _⟩ => some .bInv
      have hrep_gen : ∀ k : Fin 5,
          (rep k).val = match genOf k with | none => [] | some g => [g] := by
        intro ⟨kv, hk⟩
        match kv, hk with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl
        | 4, _ => rfl
      have hgen_inj : genOf i ≠ genOf j := by
        intro heq
        rcases i with ⟨iv, hi⟩
        rcases j with ⟨jv, hj⟩
        apply hij
        apply Fin.ext
        match iv, hi, jv, hj with
        | 0, _, 0, _ => rfl
        | 1, _, 1, _ => rfl
        | 2, _, 2, _ => rfl
        | 3, _, 3, _ => rfl
        | 4, _, 4, _ => rfl
        | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
        | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
        | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _
        | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _
        | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ =>
          simp [genOf] at heq
      cases hgi : genOf i with
      | none =>
        cases hgj : genOf j with
        | none => exact absurd (hgi.trans hgj.symm) hgen_inj
        | some gy =>
          refine ⟨⟨[gy.inv], trivial⟩, ?_⟩
          rw [hrep_gen i, hrep_gen j, hgi, hgj]
          exact f2_cone_sep_nil gy
      | some gx =>
        cases hgj : genOf j with
        | none =>
          refine ⟨⟨[gx.inv], trivial⟩, ?_⟩
          rw [hrep_gen i, hrep_gen j, hgi, hgj]
          intro hiff
          exact f2_cone_sep_nil gx hiff.symm
        | some gy =>
          have hxy : gx ≠ gy := by
            intro heq; subst heq; exact hgen_inj (hgi.trans hgj.symm)
          refine ⟨⟨[gx.inv], trivial⟩, ?_⟩
          rw [hrep_gen i, hrep_gen j, hgi, hgj]
          exact f2_cone_sep_gen gx gy hxy

/-! ### Section 3: Part 3 Proof (`ℤ²`: Non-Hyperbolic Yet 9 Cone Types) -/

private def signInt (a : Int) : Fin 3 :=
  if a = 0 then ⟨0, by omega⟩
  else if 0 < a then ⟨1, by omega⟩
  else ⟨2, by omega⟩

private def signRep : Fin 3 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

private theorem signRep_vals (k : Fin 3) :
    signRep k = 0 ∨ signRep k = 1 ∨ signRep k = -1 := by
  rcases k with ⟨kv, hk⟩
  match kv, hk with
  | 0, _ => left; rfl
  | 1, _ => right; left; rfl
  | 2, _ => right; right; rfl

private theorem signRep_inj {k1 k2 : Fin 3} (h : signRep k1 = signRep k2) : k1 = k2 := by
  rcases k1 with ⟨v1, h1⟩
  rcases k2 with ⟨v2, h2⟩
  match v1, h1, v2, h2 with
  | 0, _, 0, _ => rfl
  | 1, _, 1, _ => rfl
  | 2, _, 2, _ => rfl
  | 0, _, 1, _ => simp [signRep] at h
  | 0, _, 2, _ => simp [signRep] at h
  | 1, _, 0, _ => simp [signRep] at h
  | 1, _, 2, _ => simp [signRep] at h
  | 2, _, 0, _ => simp [signRep] at h
  | 2, _, 1, _ => simp [signRep] at h

private theorem part3_proof : Part3Z2NonHyperbolicAndNineCones := by
  refine ⟨?_, ?_⟩
  · intro δ
    let L : Nat := δ + 1
    let A : Int × Int := (0, 0)
    let B : Int × Int := ((L : Int), 0)
    let C : Int × Int := ((L : Int), (L : Int))
    let γ : Nat → Int × Int := fun i =>
      if i ≤ L then (0, (i : Int)) else (((i - L : Nat) : Int), (L : Int))
    refine ⟨A, B, C, L, γ, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [γ, A]
      · have hnot : ¬ (2 * L ≤ L) := by omega
        have hsub : 2 * L - L = L := by omega
        simp [γ, hnot, hsub, C]
      · simp [z2Dist, A, C]; omega
      · intro i hi
        unfold γ z2Dist
        cases (inferInstance : Decidable (i < L)) with
        | isTrue h1 =>
          have h2 : i ≤ L := by omega
          have h3 : i + 1 ≤ L := by omega
          simp [h2, h3]; omega
        | isFalse h1 =>
          cases (inferInstance : Decidable (i = L)) with
          | isTrue h2 =>
            subst h2
            have h3 : ¬ (L + 1 ≤ L) := by omega
            simp [h3]
          | isFalse h2 =>
            have h3 : ¬ (i ≤ L) := by omega
            have h4 : ¬ (i + 1 ≤ L) := by omega
            simp [h3, h4]; omega
    · simp [z2Dist, A, B]
    · simp [z2Dist, B, C]
    · intro i hi
      unfold γ z2Dist
      cases (inferInstance : Decidable (i ≤ L)) with
      | isTrue h1 => simp [B, h1]; omega
      | isFalse h1 => simp [B, h1]; omega
  · let rep : Fin 9 → Int × Int := fun idx =>
      (signRep ⟨idx.val / 3, by omega⟩, signRep ⟨idx.val % 3, by omega⟩)
    refine ⟨rep, ?_, ?_⟩
    · intro g
      let sx := signInt g.1
      let sy := signInt g.2
      let idx : Fin 9 := ⟨sx.val * 3 + sy.val, by have := sx.isLt; have := sy.isLt; omega⟩
      refine ⟨idx, fun h => ?_⟩
      unfold coneType z2Dist z2Add
      have hdiv : (sx.val * 3 + sy.val) / 3 = sx.val := by have := sy.isLt; omega
      have hmod : (sx.val * 3 + sy.val) % 3 = sy.val := by have := sy.isLt; omega
      have hrep1 : (rep idx).1 = signRep sx := by
        show signRep ⟨(sx.val * 3 + sy.val) / 3, _⟩ = signRep sx
        congr 1; exact Fin.ext hdiv
      have hrep2 : (rep idx).2 = signRep sy := by
        show signRep ⟨(sx.val * 3 + sy.val) % 3, _⟩ = signRep sy
        congr 1; exact Fin.ext hmod
      rw [hrep1, hrep2]
      dsimp only
      have hsx : (g.1 = 0 ∧ signRep sx = 0) ∨ (0 < g.1 ∧ signRep sx = 1) ∨ (g.1 < 0 ∧ signRep sx = -1) := by
        unfold sx signInt
        cases (inferInstance : Decidable (g.1 = 0)) with
        | isTrue h0 => left; simp [h0, signRep]
        | isFalse h0 =>
          cases (inferInstance : Decidable (0 < g.1)) with
          | isTrue hp => right; left; simp [h0, hp, signRep]
          | isFalse hp => right; right; simp [h0, hp, signRep]; omega
      have hsy : (g.2 = 0 ∧ signRep sy = 0) ∨ (0 < g.2 ∧ signRep sy = 1) ∨ (g.2 < 0 ∧ signRep sy = -1) := by
        unfold sy signInt
        cases (inferInstance : Decidable (g.2 = 0)) with
        | isTrue h0 => left; simp [h0, signRep]
        | isFalse h0 =>
          cases (inferInstance : Decidable (0 < g.2)) with
          | isTrue hp => right; left; simp [h0, hp, signRep]
          | isFalse hp => right; right; simp [h0, hp, signRep]; omega
      rcases hsx with ⟨hg1, hr1⟩ | ⟨hg1, hr1⟩ | ⟨hg1, hr1⟩ <;>
        rcases hsy with ⟨hg2, hr2⟩ | ⟨hg2, hr2⟩ | ⟨hg2, hr2⟩ <;>
        rw [hr1, hr2] <;> omega
    · intro i j hij
      have hne_pair : (rep i).1 ≠ (rep j).1 ∨ (rep i).2 ≠ (rep j).2 := by
        cases (inferInstance : Decidable (i.val / 3 = j.val / 3)) with
        | isTrue hx =>
          right
          intro heq
          have hmod : i.val % 3 = j.val % 3 := congrArg Fin.val (signRep_inj heq)
          exact hij (Fin.ext (by omega))
        | isFalse hx =>
          left
          intro heq
          have hdiv : i.val / 3 = j.val / 3 := congrArg Fin.val (signRep_inj heq)
          exact hx hdiv
      have hvals_i1 := signRep_vals ⟨i.val / 3, by omega⟩
      have hvals_j1 := signRep_vals ⟨j.val / 3, by omega⟩
      have hvals_i2 := signRep_vals ⟨i.val % 3, by omega⟩
      have hvals_j2 := signRep_vals ⟨j.val % 3, by omega⟩
      rcases hne_pair with hx | hy
      · cases (inferInstance : Decidable ((rep i).1 = 1)) with
        | isTrue hi1 =>
          refine ⟨(-1, 0), ?_⟩
          unfold coneType z2Dist z2Add; rw [hi1]
          rcases hvals_j1 with h | h | h
          · rw [show (rep j).1 = 0 from h]; omega
          · exact absurd (hi1.trans h.symm) hx
          · rw [show (rep j).1 = -1 from h]; omega
        | isFalse hi1 =>
          cases (inferInstance : Decidable ((rep j).1 = 1)) with
          | isTrue hj1 =>
            refine ⟨(-1, 0), ?_⟩
            unfold coneType z2Dist z2Add; rw [hj1]
            rcases hvals_i1 with h | h | h
            · rw [show (rep i).1 = 0 from h]; omega
            · exact absurd h hi1
            · rw [show (rep i).1 = -1 from h]; omega
          | isFalse hj1 =>
            refine ⟨(1, 0), ?_⟩
            unfold coneType z2Dist z2Add
            rcases hvals_i1 with hi | hi | hi <;> rcases hvals_j1 with hj | hj | hj
            · exact absurd (hi.trans hj.symm) hx
            · exact absurd hj hj1
            · rw [show (rep i).1 = 0 from hi, show (rep j).1 = -1 from hj]; omega
            · exact absurd hi hi1
            · exact absurd hi hi1
            · exact absurd hi hi1
            · rw [show (rep i).1 = -1 from hi, show (rep j).1 = 0 from hj]; omega
            · exact absurd hj hj1
            · exact absurd (hi.trans hj.symm) hx
      · cases (inferInstance : Decidable ((rep i).2 = 1)) with
        | isTrue hi1 =>
          refine ⟨(0, -1), ?_⟩
          unfold coneType z2Dist z2Add; rw [hi1]
          rcases hvals_j2 with h | h | h
          · rw [show (rep j).2 = 0 from h]; omega
          · exact absurd (hi1.trans h.symm) hy
          · rw [show (rep j).2 = -1 from h]; omega
        | isFalse hi1 =>
          cases (inferInstance : Decidable ((rep j).2 = 1)) with
          | isTrue hj1 =>
            refine ⟨(0, -1), ?_⟩
            unfold coneType z2Dist z2Add; rw [hj1]
            rcases hvals_i2 with h | h | h
            · rw [show (rep i).2 = 0 from h]; omega
            · exact absurd h hi1
            · rw [show (rep i).2 = -1 from h]; omega
          | isFalse hj1 =>
            refine ⟨(0, 1), ?_⟩
            unfold coneType z2Dist z2Add
            rcases hvals_i2 with hi | hi | hi <;> rcases hvals_j2 with hj | hj | hj
            · exact absurd (hi.trans hj.symm) hy
            · exact absurd hj hj1
            · rw [show (rep i).2 = 0 from hi, show (rep j).2 = -1 from hj]; omega
            · exact absurd hi hi1
            · exact absurd hi hi1
            · exact absurd hi hi1
            · rw [show (rep i).2 = -1 from hi, show (rep j).2 = 0 from hj]; omega
            · exact absurd hj hj1
            · exact absurd (hi.trans hj.symm) hy

/-! ### Section 4: Part 4 Proof (Lamplighter Group `L`: Infinitely Many Cone Types) -/

private theorem toggleLamp_length_le (x : Int) (l : List Int) :
    (toggleLamp x l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [toggleLamp]
  | cons y ys ih =>
    unfold toggleLamp
    split
    · simp
    · split
      · simp; omega
      · simp; omega

private theorem mem_toggleLamp_bound (x lo hi : Int) (l : List Int)
    (hx : lo ≤ x ∧ x ≤ hi) (hl : ∀ z ∈ l, lo ≤ z ∧ z ≤ hi) :
    ∀ z ∈ toggleLamp x l, lo ≤ z ∧ z ≤ hi := by
  induction l with
  | nil =>
    intro z hz
    simp [toggleLamp] at hz
    subst hz; exact hx
  | cons y ys ih =>
    intro z hz
    unfold toggleLamp at hz
    split at hz
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx
      · exact hl z hz'
    · split at hz
      · exact hl z (List.mem_cons_of_mem y hz)
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact hl z (List.mem_cons_self ..)
        · exact ih (fun w hw => hl w (List.mem_cons_of_mem y hw)) z hz'

private theorem lampWord_trace_bound (w : List LampGen) :
    ∀ (s : LampElem) (lo hi : Int) (flips moves : Nat),
      lo ≤ 0 → 0 ≤ hi → lo ≤ s.2 → s.2 ≤ hi →
      s.1.length ≤ flips →
      (∀ z ∈ s.1, lo ≤ z ∧ z ≤ hi) →
      (min ((hi - lo) + (hi - s.2 - lo)) ((hi - lo) + (s.2 - lo + hi)) : Int) ≤ (moves : Int) →
      let s' := w.foldl lampStep s
      ∃ (lo' hi' : Int) (flips' moves' : Nat),
        lo' ≤ 0 ∧ 0 ≤ hi' ∧ lo' ≤ s'.2 ∧ s'.2 ≤ hi' ∧
        s'.1.length ≤ flips' ∧
        (∀ z ∈ s'.1, lo' ≤ z ∧ z ≤ hi') ∧
        (min ((hi' - lo') + (hi' - s'.2 - lo')) ((hi' - lo') + (s'.2 - lo' + hi')) : Int) ≤ (moves' : Int) ∧
        flips' + moves' = flips + moves + w.length := by
  induction w with
  | nil =>
    intro s lo hi flips moves hlo0 h0hi hlos hshi hlen hmem hmov
    exact ⟨lo, hi, flips, moves, hlo0, h0hi, hlos, hshi, hlen, hmem, hmov, by simp⟩
  | cons g rest ih =>
    intro s lo hi flips moves hlo0 h0hi hlos hshi hlen hmem hmov
    cases g with
    | right =>
      let hi1 : Int := max hi (s.2 + 1)
      have hres := ih (lampStep s .right) lo hi1 flips (moves + 1)
        hlo0 (by omega) (by simp [lampStep]; omega) (by simp [lampStep]; omega)
        (by simpa [lampStep] using hlen)
        (fun z hz => by have := hmem z hz; omega)
        (by simp [lampStep, hi1]; omega)
      rcases hres with ⟨lo', hi', flips', moves', h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨lo', hi', flips', moves', h1, h2, h3, h4, h5, h6, h7, by simp at h8 ⊢; omega⟩
    | left =>
      let lo1 : Int := min lo (s.2 - 1)
      have hres := ih (lampStep s .left) lo1 hi flips (moves + 1)
        (by omega) h0hi (by simp [lampStep]; omega) (by simp [lampStep]; omega)
        (by simpa [lampStep] using hlen)
        (fun z hz => by have := hmem z hz; omega)
        (by simp [lampStep, lo1]; omega)
      rcases hres with ⟨lo', hi', flips', moves', h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨lo', hi', flips', moves', h1, h2, h3, h4, h5, h6, h7, by simp at h8 ⊢; omega⟩
    | flip =>
      have hlen1 : (toggleLamp s.2 s.1).length ≤ flips + 1 := by
        have := toggleLamp_length_le s.2 s.1; omega
      have hmem1 : ∀ z ∈ toggleLamp s.2 s.1, lo ≤ z ∧ z ≤ hi :=
        mem_toggleLamp_bound s.2 lo hi s.1 ⟨hlos, hshi⟩ hmem
      have hres := ih (lampStep s .flip) lo hi (flips + 1) moves
        hlo0 h0hi (by simpa [lampStep] using hlos) (by simpa [lampStep] using hshi)
        hlen1 hmem1 (by simpa [lampStep] using hmov)
      rcases hres with ⟨lo', hi', flips', moves', h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨lo', hi', flips', moves', h1, h2, h3, h4, h5, h6, h7, by simp at h8 ⊢; omega⟩

private theorem evalLampWord_lower_bound (w : List LampGen) :
    let s := evalLampWord w
    ∃ (lo hi : Int) (flips moves : Nat),
      lo ≤ 0 ∧ 0 ≤ hi ∧ lo ≤ s.2 ∧ s.2 ≤ hi ∧
      s.1.length ≤ flips ∧
      (∀ z ∈ s.1, lo ≤ z ∧ z ≤ hi) ∧
      (min ((hi - lo) + (hi - s.2 - lo)) ((hi - lo) + (s.2 - lo + hi)) : Int) ≤ (moves : Int) ∧
      flips + moves = w.length := by
  have h := lampWord_trace_bound w lampOne 0 0 0 0
    (by omega) (by omega) (by simp [lampOne]) (by simp [lampOne])
    (by simp [lampOne]) (by intro z hz; simp [lampOne] at hz) (by simp [lampOne])
  rcases h with ⟨lo, hi, flips, moves, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨lo, hi, flips, moves, h1, h2, h3, h4, h5, h6, h7, by simpa using h8⟩

private theorem foldl_right (n : Nat) (l : List Int) (p : Int) :
    (List.replicate n LampGen.right).foldl lampStep (l, p) = (l, p + (n : Int)) := by
  induction n generalizing p with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [lampStep]
    rw [ih (p + 1)]
    congr 1; omega

private theorem foldl_left (n : Nat) (l : List Int) (p : Int) :
    (List.replicate n LampGen.left).foldl lampStep (l, p) = (l, p - (n : Int)) := by
  induction n generalizing p with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [lampStep]
    rw [ih (p - 1)]
    congr 1; omega

private theorem lampWordLen_unique {s : LampElem} {d1 d2 : Nat}
    (h1 : IsLampWordLen s d1) (h2 : IsLampWordLen s d2) : d1 = d2 := by
  rcases h1 with ⟨⟨w1, hw1, hl1⟩, hmin1⟩
  rcases h2 with ⟨⟨w2, hw2, hl2⟩, hmin2⟩
  have hle1 : d1 ≤ d2 := hl2 ▸ hmin1 w2 hw2
  have hle2 : d2 ≤ d1 := hl1 ▸ hmin2 w1 hw1
  omega

private theorem lampLen_gk (k : Nat) (hk : 1 ≤ k) :
    IsLampWordLen ([0, (k : Int)], (k : Int)) (k + 2) := by
  constructor
  · refine ⟨[.flip] ++ List.replicate k .right ++ [.flip], ?_, by simp⟩
    unfold evalLampWord lampOne
    rw [List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, lampStep, toggleLamp]
    rw [foldl_right]
    have hlt : ¬ (0 + (k : Int) < 0) := by omega
    have hne : ¬ (0 + (k : Int) = 0) := by omega
    simp only [toggleLamp, hlt, hne, ↓reduceIte]
    congr 1
    · congr 1; congr 1; omega
    · omega
  · intro w hw
    have hb := evalLampWord_lower_bound w
    dsimp only at hb
    rw [hw] at hb
    rcases hb with ⟨lo, hi, flips, moves, hlo0, h0hi, hlos, hshi, hlen, _, hmov, hsum⟩
    dsimp only at hlos hshi hmov
    have hfl : 2 ≤ flips := by simpa using hlen
    omega

private theorem lampLen_hm (m : Nat) :
    IsLampWordLen ([-(m : Int)], -(m : Int)) (m + 1) := by
  constructor
  · refine ⟨List.replicate m .left ++ [.flip], ?_, by simp⟩
    unfold evalLampWord lampOne
    rw [List.foldl_append, foldl_left]
    simp only [List.foldl_cons, List.foldl_nil, lampStep, toggleLamp]
    congr 1
    · congr 1; omega
    · omega
  · intro w hw
    have hb := evalLampWord_lower_bound w
    dsimp only at hb
    rw [hw] at hb
    rcases hb with ⟨lo, hi, flips, moves, hlo0, h0hi, hlos, hshi, hlen, _, hmov, hsum⟩
    dsimp only at hlos hshi hmov
    have hfl : 1 ≤ flips := by simpa using hlen
    omega

private theorem lampLen_mul_eq (k : Nat) :
    IsLampWordLen ([(k : Int)], 0) (2 * k + 1) := by
  constructor
  · refine ⟨List.replicate k .right ++ [.flip] ++ List.replicate k .left, ?_, by simp; omega⟩
    unfold evalLampWord lampOne
    rw [List.foldl_append, List.foldl_append, foldl_right]
    simp only [List.foldl_cons, List.foldl_nil, lampStep, toggleLamp]
    rw [foldl_left]
    congr 1
    · congr 1; omega
    · omega
  · intro w hw
    have hb := evalLampWord_lower_bound w
    dsimp only at hb
    rw [hw] at hb
    rcases hb with ⟨lo, hi, flips, moves, hlo0, h0hi, hlos, hshi, hlen, hmem, hmov, hsum⟩
    dsimp only at hlos hshi hmov
    have hfl : 1 ≤ flips := by simpa using hlen
    have hkh : (k : Int) ≤ hi := (hmem (k : Int) (List.mem_cons_self ..)).2
    omega

private theorem lampLen_mul_ne (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hne : m ≠ k) :
    IsLampWordLen (lampMul ([0, (k : Int)], (k : Int)) ([-(m : Int)], -(m : Int))) (k + m + 3) := by
  have hkm_eq : (-(m : Int) + (k : Int)) = (k : Int) - (m : Int) := by omega
  cases (inferInstance : Decidable (m < k)) with
  | isTrue hlt =>
    have hmul : lampMul ([0, (k : Int)], (k : Int)) ([-(m : Int)], -(m : Int)) =
        ([0, (k : Int) - (m : Int), (k : Int)], (k : Int) - (m : Int)) := by
      unfold lampMul toggleMany
      simp only [List.map_cons, List.map_nil, hkm_eq]
      have h1 : ¬ ((k : Int) - (m : Int) < 0) := by omega
      have h2 : ¬ ((k : Int) - (m : Int) = 0) := by omega
      have h3 : (k : Int) - (m : Int) < (k : Int) := by omega
      simp only [toggleLamp, h1, h2, h3, ↓reduceIte]
      congr 1
    rw [hmul]
    constructor
    · refine ⟨[.flip] ++ List.replicate k .right ++ [.flip] ++ List.replicate m .left ++ [.flip], ?_, by simp; omega⟩
      unfold evalLampWord lampOne
      rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, lampStep, toggleLamp]
      rw [foldl_right]
      have h0k1 : ¬ (0 + (k : Int) < 0) := by omega
      have h0k2 : ¬ (0 + (k : Int) = 0) := by omega
      simp only [toggleLamp, h0k1, h0k2, ↓reduceIte]
      rw [foldl_left]
      have h1 : ¬ (0 + (k : Int) - (m : Int) < 0) := by omega
      have h2 : ¬ (0 + (k : Int) - (m : Int) = 0) := by omega
      have h3 : 0 + (k : Int) - (m : Int) < 0 + (k : Int) := by omega
      simp only [toggleLamp, h1, h2, h3, ↓reduceIte]
      congr 1
      · congr 1; congr 1
        · omega
        · congr 1; omega
      · omega
    · intro w hw
      have hb := evalLampWord_lower_bound w
      dsimp only at hb
      rw [hw] at hb
      rcases hb with ⟨lo, hi, flips, moves, hlo0, h0hi, hlos, hshi, hlen, hmem, hmov, hsum⟩
      dsimp only at hlos hshi hmov
      have hfl : 3 ≤ flips := by simpa using hlen
      have hkh : (k : Int) ≤ hi := (hmem (k : Int) (by simp)).2
      omega
  | isFalse hlt =>
    have hgt : k < m := by omega
    have hmul : lampMul ([0, (k : Int)], (k : Int)) ([-(m : Int)], -(m : Int)) =
        ([(k : Int) - (m : Int), 0, (k : Int)], (k : Int) - (m : Int)) := by
      unfold lampMul toggleMany
      simp only [List.map_cons, List.map_nil, hkm_eq]
      have h1 : (k : Int) - (m : Int) < 0 := by omega
      simp only [toggleLamp, h1, ↓reduceIte]
      congr 1
    rw [hmul]
    constructor
    · refine ⟨[.flip] ++ List.replicate k .right ++ [.flip] ++ List.replicate m .left ++ [.flip], ?_, by simp; omega⟩
      unfold evalLampWord lampOne
      rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, lampStep, toggleLamp]
      rw [foldl_right]
      have h0k1 : ¬ (0 + (k : Int) < 0) := by omega
      have h0k2 : ¬ (0 + (k : Int) = 0) := by omega
      simp only [toggleLamp, h0k1, h0k2, ↓reduceIte]
      rw [foldl_left]
      have h1 : 0 + (k : Int) - (m : Int) < 0 := by omega
      simp only [toggleLamp, h1, ↓reduceIte]
      congr 1
      · congr 1
        · omega
        · congr 1; congr 1; omega
      · omega
    · intro w hw
      have hb := evalLampWord_lower_bound w
      dsimp only at hb
      rw [hw] at hb
      rcases hb with ⟨lo, hi, flips, moves, hlo0, h0hi, hlos, hshi, hlen, hmem, hmov, hsum⟩
      dsimp only at hlos hshi hmov
      have hfl : 3 ≤ flips := by simpa using hlen
      have hkh : (k : Int) ≤ hi := (hmem (k : Int) (by simp)).2
      omega

private theorem part4_proof : Part4LamplighterInfiniteConeTypes := by
  let g : Nat → LampElem := fun k => ([0, (k : Int)], (k : Int))
  let h : Nat → LampElem := fun m => ([-(m : Int)], -(m : Int))
  have hcone : ∀ k m : Nat, 1 ≤ k → 1 ≤ m → (InLampCone (g k) (h m) ↔ m ≠ k) := by
    intro k m hk hm
    constructor
    · intro ⟨dg, dh, hdg, hdh, hmul⟩ hmk
      subst hmk
      have hdg_eq : dg = m + 2 := lampWordLen_unique hdg (lampLen_gk m hk)
      have hdh_eq : dh = m + 1 := lampWordLen_unique hdh (lampLen_hm m)
      have hprod : lampMul (g m) (h m) = ([(m : Int)], 0) := by
        unfold g h lampMul toggleMany
        simp only [List.map_cons, List.map_nil]
        have hzero : -(m : Int) + (m : Int) = 0 := by omega
        rw [hzero]
        simp only [toggleLamp]
        have hlt0 : ¬ ((0 : Int) < 0) := by omega
        simp only [hlt0, ↓reduceIte]
        congr 1; omega
      rw [hprod] at hmul
      have hprod_eq : dg + dh = 2 * m + 1 := lampWordLen_unique hmul (lampLen_mul_eq m)
      omega
    · intro hne
      refine ⟨k + 2, m + 1, lampLen_gk k hk, lampLen_hm m, ?_⟩
      have := lampLen_mul_ne k m hk hm hne
      have heq : k + m + 3 = (k + 2) + (m + 1) := by omega
      rwa [heq] at this
  refine ⟨g, h, fun k hk => ⟨lampLen_gk k hk, lampLen_hm k⟩, hcone, ?_⟩
  intro k1 k2 hk1 hk2 hne
  refine ⟨h k1, ?_⟩
  rw [hcone k1 k1 hk1 hk1, hcone k2 k1 hk2 hk1]
  intro hiff
  exact (hiff.mpr hne) rfl

end OMA.P_mo_270703

theorem OMA.solution : type_of% @OMA.S_mo_270703.main :=
  ⟨OMA.P_mo_270703.part1_proof,
   OMA.P_mo_270703.part2_proof,
   OMA.P_mo_270703.part3_proof,
   OMA.P_mo_270703.part4_proof⟩
