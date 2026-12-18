import OMAStatements.S_mo_437231

/-!
# Proof of MO 437231: Conjugacy of cocharacters from conjugacy of labelled diagrams

First-principles Lean 4 proof for MO 437231.
-/

open OMA.S_mo_437231

/-! ### Part 1: Bilinear pairing and Weyl action algebra -/

private theorem finSum_congr {n : Nat} {f g : Fin n → Int}
    (h : ∀ i : Fin n, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    omega

private theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private theorem pair_neg_left {r : Nat} (u v : Fin r → Int) :
    pair (vecNeg u) v = -pair u v := by
  unfold pair vecNeg
  calc
    finSum (fun i => -u i * v i)
        = finSum (fun i => -(u i * v i)) := finSum_congr (fun i => Int.neg_mul (u i) (v i))
    _ = -finSum (fun i => u i * v i) := finSum_neg (fun i => u i * v i)

private theorem pair_sub_left {r : Nat} (u v w : Fin r → Int) :
    pair (vecSub u v) w = pair u w - pair v w := by
  unfold pair vecSub
  calc
    finSum (fun i => (u i - v i) * w i)
        = finSum (fun i => u i * w i - v i * w i) :=
          finSum_congr (fun i => Int.sub_mul (u i) (v i) (w i))
    _ = finSum (fun i => u i * w i) - finSum (fun i => v i * w i) :=
          finSum_sub (fun i => u i * w i) (fun i => v i * w i)

private theorem pair_sub_right {r : Nat} (u v w : Fin r → Int) :
    pair u (vecSub v w) = pair u v - pair u w := by
  unfold pair vecSub
  calc
    finSum (fun i => u i * (v i - w i))
        = finSum (fun i => u i * v i - u i * w i) :=
          finSum_congr (fun i => Int.mul_sub (u i) (v i) (w i))
    _ = finSum (fun i => u i * v i) - finSum (fun i => u i * w i) :=
          finSum_sub (fun i => u i * v i) (fun i => u i * w i)

private theorem pair_smul_left {r : Nat} (c : Int) (u v : Fin r → Int) :
    pair (vecSmul c u) v = c * pair u v := by
  unfold pair vecSmul
  calc
    finSum (fun i => c * u i * v i)
        = finSum (fun i => c * (u i * v i)) :=
          finSum_congr (fun i => Int.mul_assoc c (u i) (v i))
    _ = c * finSum (fun i => u i * v i) :=
          finSum_mul_left c (fun i => u i * v i)

private theorem pair_smul_right {r : Nat} (c : Int) (u v : Fin r → Int) :
    pair u (vecSmul c v) = c * pair u v := by
  unfold pair vecSmul
  calc
    finSum (fun i => u i * (c * v i))
        = finSum (fun i => c * (u i * v i)) :=
          finSum_congr (fun i => by
            rw [← Int.mul_assoc, Int.mul_comm (u i) c, Int.mul_assoc])
    _ = c * finSum (fun i => u i * v i) :=
          finSum_mul_left c (fun i => u i * v i)

private theorem vecNeg_vecNeg {r : Nat} (u : Fin r → Int) :
    vecNeg (vecNeg u) = u := by
  funext i
  exact Int.neg_neg (u i)

private theorem vecSub_eq_zero_iff {r : Nat} (u v : Fin r → Int) :
    vecSub u v = vecZero r ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi : u i - v i = 0 := congrFun h i
    omega
  · intro h
    subst h
    funext i
    exact Int.sub_self (u i)

private def decEqVec : {r : Nat} → (u v : Fin r → Int) → Decidable (u = v)
  | 0, _, _ => isTrue (funext (fun i => Fin.elim0 i))
  | _ + 1, u, v =>
    match decEqVec (fun i => u i.castSucc) (fun i => v i.castSucc),
          decEq (u (Fin.last _)) (v (Fin.last _)) with
    | isTrue h1, isTrue h2 =>
      isTrue (funext (fun i => Fin.lastCases h2 (fun j => congrFun h1 j) i))
    | isFalse h1, _ =>
      isFalse (fun h => h1 (funext (fun j => congrFun h j.castSucc)))
    | _, isFalse h2 =>
      isFalse (fun h => h2 (congrFun h (Fin.last _)))

private def weylDualAct {r l : Nat} (D : RootDatum r l) :
    List (Fin l) → (Fin r → Int) → (Fin r → Int)
  | [], chi => chi
  | i :: w, chi => weylDualRefl D i (weylDualAct D w chi)

private theorem weylRefl_invol {r l : Nat} (D : RootDatum r l) (i : Fin l)
    (lam : Fin r → Int) :
    weylRefl D i (weylRefl D i lam) = lam := by
  have hp : pair (D.alpha i) (weylRefl D i lam) = -pair (D.alpha i) lam := by
    unfold weylRefl
    rw [pair_sub_right, pair_smul_right, D.pair_diag i]
    omega
  funext k
  change (lam k - pair (D.alpha i) lam * D.alphaVee i k) -
      pair (D.alpha i) (weylRefl D i lam) * D.alphaVee i k = lam k
  rw [hp, Int.neg_mul]
  omega

private theorem weylDualRefl_invol {r l : Nat} (D : RootDatum r l) (i : Fin l)
    (chi : Fin r → Int) :
    weylDualRefl D i (weylDualRefl D i chi) = chi := by
  have hp : pair (weylDualRefl D i chi) (D.alphaVee i) = -pair chi (D.alphaVee i) := by
    unfold weylDualRefl
    rw [pair_sub_left, pair_smul_left, D.pair_diag i]
    omega
  funext k
  change (chi k - pair chi (D.alphaVee i) * D.alpha i k) -
      pair (weylDualRefl D i chi) (D.alphaVee i) * D.alpha i k = chi k
  rw [hp, Int.neg_mul]
  omega

private theorem weylDualRefl_neg {r l : Nat} (D : RootDatum r l) (i : Fin l)
    (chi : Fin r → Int) :
    weylDualRefl D i (vecNeg chi) = vecNeg (weylDualRefl D i chi) := by
  funext k
  change -chi k - pair (vecNeg chi) (D.alphaVee i) * D.alpha i k =
    -(chi k - pair chi (D.alphaVee i) * D.alpha i k)
  rw [pair_neg_left, Int.neg_mul]
  omega

private theorem weylDualRefl_alpha {r l : Nat} (D : RootDatum r l) (i : Fin l) :
    weylDualRefl D i (D.alpha i) = vecNeg (D.alpha i) := by
  funext k
  change D.alpha i k - pair (D.alpha i) (D.alphaVee i) * D.alpha i k = -D.alpha i k
  rw [D.pair_diag i]
  omega

private theorem weylRefl_sub {r l : Nat} (D : RootDatum r l) (i : Fin l)
    (u v : Fin r → Int) :
    weylRefl D i (vecSub u v) = vecSub (weylRefl D i u) (weylRefl D i v) := by
  funext k
  change (u k - v k) - pair (D.alpha i) (vecSub u v) * D.alphaVee i k =
    (u k - pair (D.alpha i) u * D.alphaVee i k) -
    (v k - pair (D.alpha i) v * D.alphaVee i k)
  rw [pair_sub_right, Int.sub_mul]
  omega

private theorem weylRefl_smul {r l : Nat} (D : RootDatum r l) (i : Fin l)
    (c : Int) (u : Fin r → Int) :
    weylRefl D i (vecSmul c u) = vecSmul c (weylRefl D i u) := by
  funext k
  change c * u k - pair (D.alpha i) (vecSmul c u) * D.alphaVee i k =
    c * (u k - pair (D.alpha i) u * D.alphaVee i k)
  rw [pair_smul_right, Int.mul_sub, Int.mul_assoc]

private theorem pair_weylRefl {r l : Nat} (D : RootDatum r l) (i : Fin l)
    (chi lam : Fin r → Int) :
    pair chi (weylRefl D i lam) = pair (weylDualRefl D i chi) lam := by
  unfold weylRefl weylDualRefl
  rw [pair_sub_right, pair_smul_right, pair_sub_left, pair_smul_left, Int.mul_comm]

private theorem pair_weylDualRefl_weylRefl {r l : Nat} (D : RootDatum r l) (i : Fin l)
    (chi lam : Fin r → Int) :
    pair (weylDualRefl D i chi) (weylRefl D i lam) = pair chi lam := by
  rw [pair_weylRefl, weylDualRefl_invol]

private theorem pair_weylDualAct_weylAct {r l : Nat} (D : RootDatum r l)
    (w : List (Fin l)) (chi lam : Fin r → Int) :
    pair (weylDualAct D w chi) (weylAct D w lam) = pair chi lam := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    simp only [weylDualAct, weylAct]
    rw [pair_weylDualRefl_weylRefl, ih]

private theorem weylAct_append {r l : Nat} (D : RootDatum r l)
    (u v : List (Fin l)) (lam : Fin r → Int) :
    weylAct D (u ++ v) lam = weylAct D u (weylAct D v lam) := by
  induction u with
  | nil => rfl
  | cons i t ih =>
    simp only [List.cons_append, weylAct]
    rw [ih]

private theorem weylDualAct_append {r l : Nat} (D : RootDatum r l)
    (u v : List (Fin l)) (chi : Fin r → Int) :
    weylDualAct D (u ++ v) chi = weylDualAct D u (weylDualAct D v chi) := by
  induction u with
  | nil => rfl
  | cons i t ih =>
    simp only [List.cons_append, weylDualAct]
    rw [ih]

private theorem weylAct_sub {r l : Nat} (D : RootDatum r l)
    (w : List (Fin l)) (u v : Fin r → Int) :
    weylAct D w (vecSub u v) = vecSub (weylAct D w u) (weylAct D w v) := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    simp only [weylAct]
    rw [ih, weylRefl_sub]

private theorem weylAct_smul {r l : Nat} (D : RootDatum r l)
    (w : List (Fin l)) (c : Int) (u : Fin r → Int) :
    weylAct D w (vecSmul c u) = vecSmul c (weylAct D w u) := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    simp only [weylAct]
    rw [ih, weylRefl_smul]

private theorem weylDualAct_neg {r l : Nat} (D : RootDatum r l)
    (w : List (Fin l)) (chi : Fin r → Int) :
    weylDualAct D w (vecNeg chi) = vecNeg (weylDualAct D w chi) := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    simp only [weylDualAct]
    rw [ih, weylDualRefl_neg]

/-! ### Part 2: Constructive exchange lemma and dominant uniqueness -/

private theorem isRoot_weylDualRefl {r l : Nat} {D : RootDatum r l}
    (F : FiniteRootSystem D) (i : Fin l) (beta : Fin r → Int)
    (hbeta : F.isPos beta = true ∨ F.isPos (vecNeg beta) = true) :
    F.isPos (weylDualRefl D i beta) = true ∨
      F.isPos (vecNeg (weylDualRefl D i beta)) = true := by
  cases hbeta with
  | inl hpos =>
    cases decEqVec beta (D.alpha i) with
    | isTrue heq =>
      right
      rw [heq, weylDualRefl_alpha, vecNeg_vecNeg]
      exact F.alpha_pos i
    | isFalse hne =>
      left
      exact F.refl_pos_other i beta hpos hne
  | inr hneg =>
    cases decEqVec (vecNeg beta) (D.alpha i) with
    | isTrue heq =>
      left
      have h1 : weylDualRefl D i (vecNeg beta) = vecNeg (D.alpha i) := by
        rw [heq, weylDualRefl_alpha]
      rw [weylDualRefl_neg] at h1
      have h2 : weylDualRefl D i beta = D.alpha i := by
        have h3 := congrArg vecNeg h1
        rw [vecNeg_vecNeg, vecNeg_vecNeg] at h3
        exact h3
      rw [h2]
      exact F.alpha_pos i
    | isFalse hne =>
      right
      rw [← weylDualRefl_neg]
      exact F.refl_pos_other i (vecNeg beta) hneg hne

private theorem isRoot_weylDualAct {r l : Nat} {D : RootDatum r l}
    (F : FiniteRootSystem D) (w : List (Fin l)) (beta : Fin r → Int)
    (hbeta : F.isPos beta = true ∨ F.isPos (vecNeg beta) = true) :
    F.isPos (weylDualAct D w beta) = true ∨
      F.isPos (vecNeg (weylDualAct D w beta)) = true := by
  induction w with
  | nil => exact hbeta
  | cons i t ih =>
    simp only [weylDualAct]
    exact isRoot_weylDualRefl F i (weylDualAct D t beta) ih

private theorem coroot_weylDualAct {r l : Nat} {D : RootDatum r l}
    (F : FiniteRootSystem D) (w : List (Fin l)) (beta : Fin r → Int)
    (hbeta : F.isPos beta = true ∨ F.isPos (vecNeg beta) = true) :
    F.coroot (weylDualAct D w beta) = weylAct D w (F.coroot beta) := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    simp only [weylDualAct, weylAct]
    rw [F.coroot_refl i (weylDualAct D t beta) (isRoot_weylDualAct F t beta hbeta), ih]

private theorem find_flip_step {r l : Nat} {D : RootDatum r l}
    (F : FiniteRootSystem D) (u : List (Fin l)) (beta : Fin r → Int)
    (hpos : F.isPos beta = true)
    (hneg : F.isPos (weylDualAct D u beta) = false) :
    ∃ (u1 u2 : List (Fin l)) (a : Fin l),
      u = u1 ++ a :: u2 ∧ weylDualAct D u2 beta = D.alpha a := by
  induction u with
  | nil =>
    simp only [weylDualAct] at hneg
    rw [hpos] at hneg
    cases hneg
  | cons a t ih =>
    cases ht : F.isPos (weylDualAct D t beta) with
    | true =>
      cases decEqVec (weylDualAct D t beta) (D.alpha a) with
      | isTrue heq =>
        exact ⟨[], t, a, rfl, heq⟩
      | isFalse hne =>
        have htrue := F.refl_pos_other a (weylDualAct D t beta) ht hne
        simp only [weylDualAct] at hneg
        rw [htrue] at hneg
        cases hneg
    | false =>
      rcases ih ht with ⟨u1, u2, b, hu, halpha⟩
      exact ⟨a :: u1, u2, b, by rw [hu]; rfl, halpha⟩

private theorem weylAct_exchange_cancel {r l : Nat} {D : RootDatum r l}
    (F : FiniteRootSystem D) (u2 : List (Fin l)) (a s : Fin l)
    (halpha : weylDualAct D u2 (D.alpha s) = D.alpha a) (lam : Fin r → Int) :
    weylAct D (a :: u2 ++ [s]) lam = weylAct D u2 lam := by
  have hcoroot : weylAct D u2 (D.alphaVee s) = D.alphaVee a := by
    calc
      weylAct D u2 (D.alphaVee s)
          = weylAct D u2 (F.coroot (D.alpha s)) := by rw [F.coroot_simple]
      _ = F.coroot (weylDualAct D u2 (D.alpha s)) :=
            (coroot_weylDualAct F u2 (D.alpha s) (Or.inl (F.alpha_pos s))).symm
      _ = F.coroot (D.alpha a) := by rw [halpha]
      _ = D.alphaVee a := F.coroot_simple a
  have hpair : pair (D.alpha s) lam = pair (D.alpha a) (weylAct D u2 lam) := by
    rw [← pair_weylDualAct_weylAct D u2 (D.alpha s) lam, halpha]
  have hstep : weylAct D u2 (weylRefl D s lam) = weylRefl D a (weylAct D u2 lam) := by
    unfold weylRefl
    rw [weylAct_sub, weylAct_smul, hcoroot, hpair]
  change weylRefl D a (weylAct D (u2 ++ [s]) lam) = weylAct D u2 lam
  rw [weylAct_append]
  change weylRefl D a (weylAct D u2 (weylRefl D s lam)) = weylAct D u2 lam
  rw [hstep, weylRefl_invol]

private theorem split_last {α : Type} :
    ∀ (w : List α), w ≠ [] → ∃ (u : List α) (s : α), w = u ++ [s]
  | [], h => absurd rfl h
  | [s], _ => ⟨[], s, rfl⟩
  | a :: b :: t, _ => by
    rcases split_last (b :: t) (by intro h; cases h) with ⟨u, s, hu⟩
    exact ⟨a :: u, s, by rw [hu]; rfl⟩

private theorem dom_unique_aux {r l : Nat} {D : RootDatum r l}
    (F : FiniteRootSystem D) :
    ∀ (n : Nat) (w : List (Fin l)) (lam : Fin r → Int),
      w.length ≤ n →
      IsDom D lam →
      IsDom D (weylAct D w lam) →
      weylAct D w lam = lam := by
  intro n
  induction n with
  | zero =>
    intro w lam hlen _ _
    cases w with
    | nil => rfl
    | cons _ _ =>
      simp only [List.length] at hlen
      omega
  | succ m ih =>
    intro w lam hlen hdom1 hdom2
    cases w with
    | nil => rfl
    | cons a t =>
      rcases split_last (a :: t) (by intro h; cases h) with ⟨u, s, hw⟩
      have hulen : u.length ≤ m := by
        rw [hw, List.length_append] at hlen
        simp only [List.length] at hlen
        omega
      cases hpos : F.isPos (weylDualAct D u (D.alpha s)) with
      | true =>
        have hge : 0 ≤ pair (weylDualAct D u (D.alpha s)) (weylAct D (a :: t) lam) :=
          F.pos_nonneg_dom (weylDualAct D u (D.alpha s)) (weylAct D (a :: t) lam) hpos hdom2
        have hdualw :
            weylDualAct D (a :: t) (D.alpha s) = vecNeg (weylDualAct D u (D.alpha s)) := by
          rw [hw, weylDualAct_append]
          change weylDualAct D u (weylDualRefl D s (D.alpha s)) = _
          rw [weylDualRefl_alpha, weylDualAct_neg]
        have hnegpair :
            pair (weylDualAct D u (D.alpha s)) (weylAct D (a :: t) lam) =
              -pair (D.alpha s) lam := by
          have h1 := pair_weylDualAct_weylAct D (a :: t) (D.alpha s) lam
          rw [hdualw, pair_neg_left] at h1
          omega
        have hsdom : 0 ≤ pair (D.alpha s) lam := hdom1 s
        have hzero : pair (D.alpha s) lam = 0 := by omega
        have hsfix : weylRefl D s lam = lam := by
          funext k
          change lam k - pair (D.alpha s) lam * D.alphaVee s k = lam k
          rw [hzero, Int.zero_mul, Int.sub_zero]
        have hred : weylAct D (a :: t) lam = weylAct D u lam := by
          rw [hw, weylAct_append]
          change weylAct D u (weylRefl D s lam) = weylAct D u lam
          rw [hsfix]
        rw [hred] at hdom2 ⊢
        exact ih u lam hulen hdom1 hdom2
      | false =>
        rcases find_flip_step F u (D.alpha s) (F.alpha_pos s) hpos with
          ⟨u1, u2, b, hu, halpha⟩
        have hred : weylAct D (a :: t) lam = weylAct D (u1 ++ u2) lam := by
          rw [hw, hu]
          have hlist : (u1 ++ b :: u2) ++ [s] = u1 ++ (b :: u2 ++ [s]) := by
            simp [List.append_assoc]
          rw [hlist, weylAct_append, weylAct_exchange_cancel F u2 b s halpha lam,
            ← weylAct_append]
        have hlen2 : (u1 ++ u2).length ≤ m := by
          rw [hu, List.length_append] at hulen
          simp only [List.length_append, List.length] at hulen ⊢
          omega
        rw [hred] at hdom2 ⊢
        exact ih (u1 ++ u2) lam hlen2 hdom1 hdom2

private theorem part1_general {r l : Nat} (D : RootDatum r l)
    (hF : Nonempty (FiniteRootSystem D)) :
    (∀ (w : List (Fin l)) (lam : Fin r → Int),
      IsDom D lam → IsDom D (weylAct D w lam) → weylAct D w lam = lam) ∧
    (∀ (lam mu : Fin r → Int),
      dynkinLabel D lam = dynkinLabel D mu ↔ IsCentral D (vecSub lam mu)) ∧
    (IsSemisimple D → ∀ (lam mu : Fin r → Int),
      IsDom D lam → IsDom D mu →
      (WConjugate D lam mu ↔ dynkinLabel D lam = dynkinLabel D mu)) := by
  rcases hF with ⟨F⟩
  have huniq : ∀ (w : List (Fin l)) (lam : Fin r → Int),
      IsDom D lam → IsDom D (weylAct D w lam) → weylAct D w lam = lam :=
    fun w lam h1 h2 => dom_unique_aux F w.length w lam (Nat.le_refl _) h1 h2
  have hlbl : ∀ (lam mu : Fin r → Int),
      dynkinLabel D lam = dynkinLabel D mu ↔ IsCentral D (vecSub lam mu) := by
    intro lam mu
    constructor
    · intro h i
      rw [pair_sub_right]
      have hi : pair (D.alpha i) lam = pair (D.alpha i) mu := congrFun h i
      omega
    · intro h
      funext i
      have hi : pair (D.alpha i) (vecSub lam mu) = 0 := h i
      rw [pair_sub_right] at hi
      change pair (D.alpha i) lam = pair (D.alpha i) mu
      omega
  refine ⟨huniq, hlbl, ?_⟩
  intro hss lam mu hlam hmu
  constructor
  · intro hconj
    rcases hconj with ⟨w, hw⟩
    have heq : weylAct D w lam = lam := huniq w lam hlam (by rw [hw]; exact hmu)
    rw [hw] at heq
    rw [heq]
  · intro heq
    have hcent : IsCentral D (vecSub lam mu) := (hlbl lam mu).mp heq
    have hzero : vecSub lam mu = vecZero r := hss (vecSub lam mu) hcent
    have hlm : lam = mu := (vecSub_eq_zero_iff lam mu).mp hzero
    exact ⟨[], hlm⟩

/-! ### Part 2: Concrete `GL_2` reductive center obstruction -/

private theorem vec2_eta (u : Fin 2 → Int) :
    u = vec2 (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) := by
  funext i
  cases i with
  | mk v hv =>
    cases v with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ m =>
        cases Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))

private theorem fin2_cases (i : Fin 2) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
  cases i with
  | mk v hv =>
    cases v with
    | zero => exact Or.inl rfl
    | succ k =>
      cases k with
      | zero => exact Or.inr rfl
      | succ m =>
        cases Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))

private theorem fin1_eq_zero (i : Fin 1) : i = ⟨0, by decide⟩ := by
  cases i with
  | mk v hv =>
    cases v with
    | zero => rfl
    | succ k => cases Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hv)

private theorem pair_vec2 (u v : Fin 2 → Int) :
    pair u v = u ⟨0, by decide⟩ * v ⟨0, by decide⟩ + u ⟨1, by decide⟩ * v ⟨1, by decide⟩ := by
  change (0 + u ⟨0, by decide⟩ * v ⟨0, by decide⟩) + u ⟨1, by decide⟩ * v ⟨1, by decide⟩ = _
  omega

private def gl2IsPos (v : Fin 2 → Int) : Bool :=
  decide (v ⟨0, by decide⟩ = 1 ∧ v ⟨1, by decide⟩ = -1)

private def gl2FRS : FiniteRootSystem gl2Datum where
  isPos := gl2IsPos
  coroot := fun v => v
  coroot_simple := fun _ => rfl
  coroot_refl := fun i beta _ => by
    rw [fin1_eq_zero i]
    funext k
    rcases fin2_cases k with rfl | rfl <;>
      simp [weylDualRefl, weylRefl, gl2Datum, vecSub, vecSmul, vec2, pair_vec2]
  alpha_pos := fun i => by
    rw [fin1_eq_zero i]
    decide
  pos_nonneg_dom := fun beta lam hpos hdom => by
    simp only [gl2IsPos, decide_eq_true_eq] at hpos
    have h0 := hdom ⟨0, by decide⟩
    rw [pair_vec2] at h0 ⊢
    simp only [gl2Datum, vec2] at h0
    rw [hpos.1, hpos.2]
    omega
  pos_neg_disjoint := fun beta hpos => by
    unfold gl2IsPos at hpos ⊢
    rw [decide_eq_true_eq] at hpos
    rw [decide_eq_false_iff_not]
    simp only [vecNeg]
    omega
  refl_pos_other := fun i beta hpos hne => by
    rw [fin1_eq_zero i] at hne
    simp only [gl2IsPos, decide_eq_true_eq] at hpos
    exfalso
    apply hne
    rw [vec2_eta beta, hpos.1, hpos.2]
    rfl

private theorem gl2_trace_inv (w : List (Fin 1)) (lam : Fin 2 → Int) :
    weylAct gl2Datum w lam ⟨0, by decide⟩ + weylAct gl2Datum w lam ⟨1, by decide⟩ =
      lam ⟨0, by decide⟩ + lam ⟨1, by decide⟩ := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    simp only [weylAct]
    rw [fin1_eq_zero i]
    have hstep : ∀ v : Fin 2 → Int,
        weylRefl gl2Datum ⟨0, by decide⟩ v ⟨0, by decide⟩ +
          weylRefl gl2Datum ⟨0, by decide⟩ v ⟨1, by decide⟩ =
          v ⟨0, by decide⟩ + v ⟨1, by decide⟩ := by
      intro v
      simp only [weylRefl, gl2Datum, vecSub, vecSmul, vec2, pair_vec2]
      omega
    rw [hstep, ih]

private theorem part2_gl2 :
    Nonempty (FiniteRootSystem gl2Datum) ∧
    ¬ IsSemisimple gl2Datum ∧
    IsDom gl2Datum (vec2 1 0) ∧
    IsDom gl2Datum (vec2 2 1) ∧
    dynkinLabel gl2Datum (vec2 1 0) = dynkinLabel gl2Datum (vec2 2 1) ∧
    ¬ WConjugate gl2Datum (vec2 1 0) (vec2 2 1) := by
  refine ⟨⟨gl2FRS⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hss
    have hcent : IsCentral gl2Datum (vec2 1 1) := fun i => by
      rw [fin1_eq_zero i]
      rfl
    have hz : vec2 1 1 = vecZero 2 := hss (vec2 1 1) hcent
    have h0 : (1 : Int) = 0 := congrFun hz ⟨0, by decide⟩
    omega
  · intro i
    rw [fin1_eq_zero i]
    decide
  · intro i
    rw [fin1_eq_zero i]
    decide
  · funext i
    rw [fin1_eq_zero i]
    rfl
  · intro hconj
    rcases hconj with ⟨w, hw⟩
    have htr := gl2_trace_inv w (vec2 1 0)
    rw [hw] at htr
    simp only [vec2] at htr
    omega

/-! ### Part 3: Concrete `SL_3` (type `A_2`) diagram automorphism obstruction -/

private def sl3IsPos (v : Fin 2 → Int) : Bool :=
  decide ((v ⟨0, by decide⟩ = 2 ∧ v ⟨1, by decide⟩ = -1) ∨
          (v ⟨0, by decide⟩ = -1 ∧ v ⟨1, by decide⟩ = 2) ∨
          (v ⟨0, by decide⟩ = 1 ∧ v ⟨1, by decide⟩ = 1))

private def sl3Coroot (v : Fin 2 → Int) : Fin 2 → Int :=
  vec2 ((2 * v ⟨0, by decide⟩ + v ⟨1, by decide⟩) / 3)
       ((v ⟨0, by decide⟩ + 2 * v ⟨1, by decide⟩) / 3)

private theorem sl3_root_cases (beta : Fin 2 → Int)
    (h : sl3IsPos beta = true ∨ sl3IsPos (vecNeg beta) = true) :
    beta = vec2 2 (-1) ∨ beta = vec2 (-1) 2 ∨ beta = vec2 1 1 ∨
    beta = vec2 (-2) 1 ∨ beta = vec2 1 (-2) ∨ beta = vec2 (-1) (-1) := by
  cases h with
  | inl hp =>
    simp only [sl3IsPos, decide_eq_true_eq] at hp
    rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl (by rw [vec2_eta beta, h0, h1])
    · exact Or.inr (Or.inl (by rw [vec2_eta beta, h0, h1]))
    · exact Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta, h0, h1])))
  | inr hn =>
    unfold sl3IsPos at hn
    rw [decide_eq_true_eq] at hn
    simp only [vecNeg] at hn
    rcases hn with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta]; congr 1 <;> omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta]; congr 1 <;> omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [vec2_eta beta]; congr 1 <;> omega)))))

private def sl3FRS : FiniteRootSystem sl3Datum where
  isPos := sl3IsPos
  coroot := sl3Coroot
  coroot_simple := fun i => by
    rcases fin2_cases i with rfl | rfl <;>
    · funext k; rcases fin2_cases k with rfl | rfl <;> rfl
  coroot_refl := fun i beta hroot => by
    rcases fin2_cases i with rfl | rfl <;>
    rcases sl3_root_cases beta hroot with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · funext k; rcases fin2_cases k with rfl | rfl <;> rfl
  alpha_pos := fun i => by
    rcases fin2_cases i with rfl | rfl <;> decide
  pos_nonneg_dom := fun beta lam hpos hdom => by
    have h0 := hdom ⟨0, by decide⟩
    have h1 := hdom ⟨1, by decide⟩
    rw [pair_vec2] at h0 h1 ⊢
    simp only [sl3Datum, vec2] at h0 h1
    simp only [sl3IsPos, decide_eq_true_eq] at hpos
    rcases hpos with ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩ <;> (rw [b0, b1]; omega)
  pos_neg_disjoint := fun beta hpos => by
    unfold sl3IsPos at hpos ⊢
    rw [decide_eq_true_eq] at hpos
    rw [decide_eq_false_iff_not]
    simp only [vecNeg]
    omega
  refl_pos_other := fun i beta hpos hne => by
    simp only [sl3IsPos, decide_eq_true_eq] at hpos
    rcases fin2_cases i with rfl | rfl <;>
    rcases hpos with ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩
    · exfalso; exact hne (by rw [vec2_eta beta, b0, b1]; rfl)
    · rw [vec2_eta beta, b0, b1]; decide
    · rw [vec2_eta beta, b0, b1]; decide
    · rw [vec2_eta beta, b0, b1]; decide
    · exfalso; exact hne (by rw [vec2_eta beta, b0, b1]; rfl)
    · rw [vec2_eta beta, b0, b1]; decide

private theorem sl3_dom_exists (lam : Fin 2 → Int) :
    ∃ w : List (Fin 2), IsDom sl3Datum (weylAct sl3Datum w lam) := by
  let a := lam ⟨0, by decide⟩
  let b := lam ⟨1, by decide⟩
  have hlam : lam = vec2 a b := vec2_eta lam
  rw [hlam]
  if h1 : 0 ≤ 2 * a - b ∧ 0 ≤ -a + 2 * b then
    refine ⟨[], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, sl3Datum, pair_vec2, vec2]; omega)
  else if h2 : 0 ≤ b - 2 * a ∧ 0 ≤ a + b then
    refine ⟨[⟨0, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, sl3Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h3 : 0 ≤ a + b ∧ 0 ≤ a - 2 * b then
    refine ⟨[⟨1, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, sl3Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h4 : 0 ≤ -a - b ∧ 0 ≤ 2 * a - b then
    refine ⟨[⟨0, by decide⟩, ⟨1, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, sl3Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h5 : 0 ≤ 2 * b - a ∧ 0 ≤ -a - b then
    refine ⟨[⟨1, by decide⟩, ⟨0, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, sl3Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else
    refine ⟨[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, sl3Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)

private theorem part3_sl3 :
    Nonempty (FiniteRootSystem sl3Datum) ∧
    IsSemisimple sl3Datum ∧
    (∀ lam : Fin 2 → Int, ∃ w : List (Fin 2), IsDom sl3Datum (weylAct sl3Datum w lam)) ∧
    IsDiagramAut sl3Datum sl3DiagAut ∧
    IsDom sl3Datum (vec2 2 1) ∧
    IsDom sl3Datum (vec2 1 2) ∧
    DiagramLabelConjugate sl3Datum (vec2 2 1) (vec2 1 2) ∧
    ¬ WConjugate sl3Datum (vec2 2 1) (vec2 1 2) := by
  have hss : IsSemisimple sl3Datum := by
    intro lam hcent
    have h0 := hcent ⟨0, by decide⟩
    have h1 := hcent ⟨1, by decide⟩
    rw [pair_vec2] at h0 h1
    simp only [sl3Datum, vec2] at h0 h1
    funext k
    rcases fin2_cases k with rfl | rfl <;> (simp only [vecZero]; omega)
  have haut : IsDiagramAut sl3Datum sl3DiagAut := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        first | rfl | (exfalso; exact absurd hij (by decide))
    · intro j
      rcases fin2_cases j with rfl | rfl
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨0, by decide⟩, rfl⟩
    · intro i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> rfl
  have hdom1 : IsDom sl3Datum (vec2 2 1) := fun i => by
    rcases fin2_cases i with rfl | rfl <;> decide
  have hdom2 : IsDom sl3Datum (vec2 1 2) := fun i => by
    rcases fin2_cases i with rfl | rfl <;> decide
  have hdiag : DiagramLabelConjugate sl3Datum (vec2 2 1) (vec2 1 2) := by
    refine ⟨sl3DiagAut, haut, fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;> rfl
  have hnotconj : ¬ WConjugate sl3Datum (vec2 2 1) (vec2 1 2) := by
    intro hconj
    rcases hconj with ⟨w, hw⟩
    have heq : weylAct sl3Datum w (vec2 2 1) = vec2 2 1 :=
      dom_unique_aux sl3FRS w.length w (vec2 2 1) (Nat.le_refl _) hdom1 (by rw [hw]; exact hdom2)
    rw [hw] at heq
    have h0 : (1 : Int) = 2 := congrFun heq ⟨0, by decide⟩
    omega
  exact ⟨⟨sl3FRS⟩, hss, sl3_dom_exists, haut, hdom1, hdom2, hdiag, hnotconj⟩

/-! ### Part 4: Concrete `G_2` characteristic-3 very special isogeny -/

private def g2IsPos (v : Fin 2 → Int) : Bool :=
  decide ((v ⟨0, by decide⟩ = 2 ∧ v ⟨1, by decide⟩ = -3) ∨
          (v ⟨0, by decide⟩ = -1 ∧ v ⟨1, by decide⟩ = 2) ∨
          (v ⟨0, by decide⟩ = 1 ∧ v ⟨1, by decide⟩ = -1) ∨
          (v ⟨0, by decide⟩ = 0 ∧ v ⟨1, by decide⟩ = 1) ∨
          (v ⟨0, by decide⟩ = -1 ∧ v ⟨1, by decide⟩ = 3) ∨
          (v ⟨0, by decide⟩ = 1 ∧ v ⟨1, by decide⟩ = 0))

private def g2Coroot (v : Fin 2 → Int) : Fin 2 → Int :=
  if v ⟨1, by decide⟩ % 3 = 0 then
    vec2 (2 * v ⟨0, by decide⟩ + v ⟨1, by decide⟩)
         (v ⟨0, by decide⟩ + 2 * (v ⟨1, by decide⟩ / 3))
  else
    vec2 (3 * (2 * v ⟨0, by decide⟩ + v ⟨1, by decide⟩))
         (3 * v ⟨0, by decide⟩ + 2 * v ⟨1, by decide⟩)

private theorem g2_root_cases (beta : Fin 2 → Int)
    (h : g2IsPos beta = true ∨ g2IsPos (vecNeg beta) = true) :
    beta = vec2 2 (-3) ∨ beta = vec2 (-1) 2 ∨ beta = vec2 1 (-1) ∨
    beta = vec2 0 1 ∨ beta = vec2 (-1) 3 ∨ beta = vec2 1 0 ∨
    beta = vec2 (-2) 3 ∨ beta = vec2 1 (-2) ∨ beta = vec2 (-1) 1 ∨
    beta = vec2 0 (-1) ∨ beta = vec2 1 (-3) ∨ beta = vec2 (-1) 0 := by
  cases h with
  | inl hp =>
    simp only [g2IsPos, decide_eq_true_eq] at hp
    rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl (by rw [vec2_eta beta, h0, h1])
    · exact Or.inr (Or.inl (by rw [vec2_eta beta, h0, h1]))
    · exact Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta, h0, h1])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta, h0, h1]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta, h0, h1])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta, h0, h1]))))))
  | inr hn =>
    unfold g2IsPos at hn
    rw [decide_eq_true_eq] at hn
    simp only [vecNeg] at hn
    rcases hn with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta]; congr 1 <;> omega)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta]; congr 1 <;> omega))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta]; congr 1 <;> omega)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta]; congr 1 <;> omega))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [vec2_eta beta]; congr 1 <;> omega)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [vec2_eta beta]; congr 1 <;> omega)))))))))))

private def g2FRS : FiniteRootSystem g2Datum where
  isPos := g2IsPos
  coroot := g2Coroot
  coroot_simple := fun i => by
    rcases fin2_cases i with rfl | rfl <;>
    · funext k; rcases fin2_cases k with rfl | rfl <;> rfl
  coroot_refl := fun i beta hroot => by
    rcases fin2_cases i with rfl | rfl <;>
    rcases g2_root_cases beta hroot with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · funext k; rcases fin2_cases k with rfl | rfl <;> rfl
  alpha_pos := fun i => by
    rcases fin2_cases i with rfl | rfl <;> decide
  pos_nonneg_dom := fun beta lam hpos hdom => by
    have h0 := hdom ⟨0, by decide⟩
    have h1 := hdom ⟨1, by decide⟩
    rw [pair_vec2] at h0 h1 ⊢
    simp only [g2Datum, vec2] at h0 h1
    simp only [g2IsPos, decide_eq_true_eq] at hpos
    rcases hpos with ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩ <;>
      (rw [b0, b1]; omega)
  pos_neg_disjoint := fun beta hpos => by
    unfold g2IsPos at hpos ⊢
    rw [decide_eq_true_eq] at hpos
    rw [decide_eq_false_iff_not]
    simp only [vecNeg]
    omega
  refl_pos_other := fun i beta hpos hne => by
    simp only [g2IsPos, decide_eq_true_eq] at hpos
    rcases fin2_cases i with rfl | rfl <;>
    rcases hpos with ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩
    · exfalso; exact hne (by rw [vec2_eta beta, b0, b1]; rfl)
    · rw [vec2_eta beta, b0, b1]; decide
    · rw [vec2_eta beta, b0, b1]; decide
    · rw [vec2_eta beta, b0, b1]; decide
    · rw [vec2_eta beta, b0, b1]; decide
    · rw [vec2_eta beta, b0, b1]; decide
    · rw [vec2_eta beta, b0, b1]; decide
    · exfalso; exact hne (by rw [vec2_eta beta, b0, b1]; rfl)
    · rw [vec2_eta beta, b0, b1]; decide
    · rw [vec2_eta beta, b0, b1]; decide
    · rw [vec2_eta beta, b0, b1]; decide
    · rw [vec2_eta beta, b0, b1]; decide

private theorem g2_dom_exists (lam : Fin 2 → Int) :
    ∃ w : List (Fin 2), IsDom g2Datum (weylAct g2Datum w lam) := by
  let a := lam ⟨0, by decide⟩
  let b := lam ⟨1, by decide⟩
  have hlam : lam = vec2 a b := vec2_eta lam
  rw [hlam]
  if h1 : 0 ≤ 2 * a - 3 * b ∧ 0 ≤ -a + 2 * b then
    refine ⟨[], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, g2Datum, pair_vec2, vec2]; omega)
  else if h2 : 0 ≤ -2 * a + 3 * b ∧ 0 ≤ a - b then
    refine ⟨[⟨0, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h3 : 0 ≤ -a + 3 * b ∧ 0 ≤ a - 2 * b then
    refine ⟨[⟨1, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h4 : 0 ≤ a - 3 * b ∧ 0 ≤ b then
    refine ⟨[⟨0, by decide⟩, ⟨1, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h5 : 0 ≤ a ∧ 0 ≤ -a + b then
    refine ⟨[⟨1, by decide⟩, ⟨0, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h6 : 0 ≤ -a ∧ 0 ≤ b then
    refine ⟨[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h7 : 0 ≤ a ∧ 0 ≤ -b then
    refine ⟨[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h8 : 0 ≤ -a ∧ 0 ≤ a - b then
    refine ⟨[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h9 : 0 ≤ -a + 3 * b ∧ 0 ≤ -b then
    refine ⟨[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h10 : 0 ≤ a - 3 * b ∧ 0 ≤ -a + 2 * b then
    refine ⟨[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩],
      fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else if h11 : 0 ≤ 2 * a - 3 * b ∧ 0 ≤ -a + b then
    refine ⟨[⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩],
      fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  else
    refine ⟨[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩,
      ⟨1, by decide⟩], fun i => ?_⟩
    rcases fin2_cases i with rfl | rfl <;>
      (simp only [weylAct, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)

private theorem part4_g2 :
    Nonempty (FiniteRootSystem g2Datum) ∧
    IsSemisimple g2Datum ∧
    (∀ lam : Fin 2 → Int, ∃ w : List (Fin 2), IsDom g2Datum (weylAct g2Datum w lam)) ∧
    (∀ sigma : Fin 2 → Fin 2, IsDiagramAut g2Datum sigma → ∀ i : Fin 2, sigma i = i) ∧
    (∀ lam : Fin 2 → Int, g2SpecialIsog (g2SpecialIsog lam) = vecSmul 3 lam) ∧
    (∀ lam : Fin 2 → Int,
      g2SpecialIsog (weylRefl g2Datum ⟨0, by decide⟩ lam) =
        weylRefl g2Datum ⟨1, by decide⟩ (g2SpecialIsog lam)) ∧
    (∀ lam : Fin 2 → Int,
      g2SpecialIsog (weylRefl g2Datum ⟨1, by decide⟩ lam) =
        weylRefl g2Datum ⟨0, by decide⟩ (g2SpecialIsog lam)) ∧
    IsDom g2Datum (vec2 2 1) ∧
    IsDom g2Datum (g2SpecialIsog (vec2 2 1)) ∧
    dynkinLabel g2Datum (g2SpecialIsog (vec2 2 1)) ⟨0, by decide⟩ =
      dynkinLabel g2Datum (vec2 2 1) ⟨1, by decide⟩ ∧
    dynkinLabel g2Datum (g2SpecialIsog (vec2 2 1)) ⟨1, by decide⟩ =
      dynkinLabel g2Datum (vec2 2 1) ⟨0, by decide⟩ ∧
    ¬ WConjugate g2Datum (vec2 2 1) (g2SpecialIsog (vec2 2 1)) := by
  have hss : IsSemisimple g2Datum := by
    intro lam hcent
    have h0 := hcent ⟨0, by decide⟩
    have h1 := hcent ⟨1, by decide⟩
    rw [pair_vec2] at h0 h1
    simp only [g2Datum, vec2] at h0 h1
    funext k
    rcases fin2_cases k with rfl | rfl <;> (simp only [vecZero]; omega)
  have hnoaut : ∀ sigma : Fin 2 → Fin 2, IsDiagramAut g2Datum sigma → ∀ i : Fin 2, sigma i = i := by
    intro sigma haut i
    rcases haut with ⟨hinj, _, hcart⟩
    have hc := hcart ⟨0, by decide⟩ ⟨1, by decide⟩
    rcases fin2_cases (sigma ⟨0, by decide⟩) with h0 | h0 <;>
    rcases fin2_cases (sigma ⟨1, by decide⟩) with h1 | h1
    · have heq : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := hinj _ _ (h0.trans h1.symm)
      exact absurd heq (by decide)
    · rcases fin2_cases i with rfl | rfl
      · exact h0
      · exact h1
    · rw [h0, h1] at hc
      have hbad : (-1 : Int) = -3 := hc
      omega
    · have heq : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := hinj _ _ (h0.trans h1.symm)
      exact absurd heq (by decide)
  have hisog2 : ∀ lam : Fin 2 → Int, g2SpecialIsog (g2SpecialIsog lam) = vecSmul 3 lam := by
    intro lam
    funext k
    rcases fin2_cases k with rfl | rfl <;> rfl
  have hinter0 : ∀ lam : Fin 2 → Int,
      g2SpecialIsog (weylRefl g2Datum ⟨0, by decide⟩ lam) =
        weylRefl g2Datum ⟨1, by decide⟩ (g2SpecialIsog lam) := by
    intro lam
    funext k
    rcases fin2_cases k with rfl | rfl <;>
      (simp only [g2SpecialIsog, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  have hinter1 : ∀ lam : Fin 2 → Int,
      g2SpecialIsog (weylRefl g2Datum ⟨1, by decide⟩ lam) =
        weylRefl g2Datum ⟨0, by decide⟩ (g2SpecialIsog lam) := by
    intro lam
    funext k
    rcases fin2_cases k with rfl | rfl <;>
      (simp only [g2SpecialIsog, weylRefl, g2Datum, pair_vec2, vecSub, vecSmul, vec2]; omega)
  have hdom1 : IsDom g2Datum (vec2 2 1) := fun i => by
    rcases fin2_cases i with rfl | rfl <;> decide
  have hdom2 : IsDom g2Datum (g2SpecialIsog (vec2 2 1)) := fun i => by
    rcases fin2_cases i with rfl | rfl <;> decide
  have hnotconj : ¬ WConjugate g2Datum (vec2 2 1) (g2SpecialIsog (vec2 2 1)) := by
    intro hconj
    rcases hconj with ⟨w, hw⟩
    have heq : weylAct g2Datum w (vec2 2 1) = vec2 2 1 :=
      dom_unique_aux g2FRS w.length w (vec2 2 1) (Nat.le_refl _) hdom1 (by rw [hw]; exact hdom2)
    rw [hw] at heq
    have h0 : (3 : Int) = 2 := congrFun heq ⟨0, by decide⟩
    omega
  exact ⟨⟨g2FRS⟩, hss, g2_dom_exists, hnoaut, hisog2, hinter0, hinter1,
    hdom1, hdom2, rfl, rfl, hnotconj⟩

theorem OMA.solution : type_of% @OMA.S_mo_437231.main :=
  ⟨fun D hF => part1_general D hF, part2_gl2, part3_sl3, part4_g2⟩
