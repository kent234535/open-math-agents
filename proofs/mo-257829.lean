import OMAStatements.S_mo_257829

open OMA.S_mo_257829

/-!
# Proof of MathOverflow 257829: Did Kleene constructively prove Brouwer's axioms?

All helper definitions and lemmas are `private` and proved constructively with zero
`Classical.choice`.
-/

namespace OMA.P_mo_257829

/-! ### Part 1: Coding Inversion, Determinism, and K_2 Combinators -/

private theorem tri_mono {m n : Nat} (h : m ≤ n) : tri m ≤ tri n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact Nat.le_refl 0
  | succ k ih =>
    refine if hmk : m ≤ k then ?_ else ?_
    · have hk := ih hmk
      change tri m ≤ tri k + (k + 1)
      omega
    · have hm : m = k + 1 := by omega
      subst hm; exact Nat.le_refl _

private theorem tri_ge (n : Nat) : n ≤ tri n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    change k + 1 ≤ tri k + (k + 1)
    omega

private theorem unpairStep_eq (k s b : Nat) (hb : b ≤ s) (hs : s < k) :
    unpairStep (tri s + b) k = (s - b, b) := by
  induction k with
  | zero => omega
  | succ j ih =>
    change (if tri j ≤ tri s + b ∧ tri s + b < tri (j + 1) then
        (j - (tri s + b - tri j), tri s + b - tri j)
      else
        unpairStep (tri s + b) j) = (s - b, b)
    refine if hsj : s = j then ?_ else ?_
    · subst hsj
      have hcond : tri s ≤ tri s + b ∧ tri s + b < tri (s + 1) := by
        change tri s ≤ tri s + b ∧ tri s + b < tri s + (s + 1)
        omega
      rw [if_pos hcond]
      have hsub : tri s + b - tri s = b := by omega
      rw [hsub]
    · have hlt : s < j := by omega
      have htri : tri (s + 1) ≤ tri j := tri_mono (by omega)
      have hlt2 : tri s + b < tri (s + 1) := by
        change tri s + b < tri s + (s + 1)
        omega
      have hnot : ¬ (tri j ≤ tri s + b ∧ tri s + b < tri (j + 1)) := by omega
      rw [if_neg hnot]
      exact ih hlt

private theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  unfold unpair pair
  have hge : a + b ≤ tri (a + b) := tri_ge (a + b)
  have h := unpairStep_eq (tri (a + b) + b + 1) (a + b) b (by omega) (by omega)
  have ha : a + b - b = a := by omega
  rw [ha] at h
  exact h

private theorem decodeSeqAux_codeSeq :
    ∀ (u : List Nat) (fuel : Nat), codeSeq u ≤ fuel → decodeSeqAux fuel (codeSeq u) = u
  | [], fuel, _ => by cases fuel <;> rfl
  | x :: xs, fuel, hle => by
    cases fuel with
    | zero =>
      change pair x (codeSeq xs) + 1 ≤ 0 at hle
      omega
    | succ f =>
      change (let p := unpair (pair x (codeSeq xs)); p.1 :: decodeSeqAux f p.2) = x :: xs
      rw [unpair_pair]
      dsimp only
      have hsub : codeSeq xs ≤ f := by
        change pair x (codeSeq xs) + 1 ≤ f + 1 at hle
        unfold pair at hle
        omega
      rw [decodeSeqAux_codeSeq xs f hsub]

private theorem decodeSeq_codeSeq (u : List Nat) : decodeSeq (codeSeq u) = u :=
  decodeSeqAux_codeSeq u (codeSeq u) (Nat.le_refl _)

private theorem fstBaire_pairBaire (α β : Baire) : fstBaire (pairBaire α β) = α := by
  funext n
  unfold fstBaire pairBaire
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  rw [if_pos hmod, hdiv]

private theorem sndBaire_pairBaire (α β : Baire) : sndBaire (pairBaire α β) = β := by
  funext n
  unfold sndBaire pairBaire
  have hmod : ¬ (2 * n + 1) % 2 = 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [if_neg hmod, hdiv]

private theorem kleeneVal_det {e α : Baire} {y₁ y₂ : Nat}
    (h₁ : KleeneVal e α y₁) (h₂ : KleeneVal e α y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨k₁, hk₁, hmin₁⟩
  rcases h₂ with ⟨k₂, hk₂, hmin₂⟩
  have hkeq : k₁ = k₂ := by
    refine if hlt : k₁ < k₂ then ?_ else ?_
    · have hz := hmin₂ k₁ hlt
      omega
    · refine if hgt : k₂ < k₁ then ?_ else ?_
      · have hz := hmin₁ k₂ hgt
        omega
      · omega
  subst hkeq
  omega

private theorem kleeneApplies_det {e α β₁ β₂ : Baire}
    (h₁ : KleeneApplies e α β₁) (h₂ : KleeneApplies e α β₂) : β₁ = β₂ := by
  funext n
  rcases h₁ n with ⟨k₁, hk₁, hmin₁⟩
  rcases h₂ n with ⟨k₂, hk₂, hmin₂⟩
  have hkeq : k₁ = k₂ := by
    refine if hlt : k₁ < k₂ then ?_ else ?_
    · have hz := hmin₂ k₁ hlt
      omega
    · refine if hgt : k₂ < k₁ then ?_ else ?_
      · have hz := hmin₁ k₂ hgt
        omega
      · omega
  subst hkeq
  omega

private theorem prefixList_length (α : Baire) (n : Nat) : (prefixList α n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (prefixList α k ++ [α k]).length = k + 1
    rw [List.length_append, ih]
    rfl

private theorem list_getD_append_left {l₁ l₂ : List Nat} {i : Nat} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  induction l₁ generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ h
      exact ih hj

private theorem list_getD_append_right {l₁ l₂ : List Nat} {i : Nat} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i 0 = l₂.getD (i - l₁.length) 0 := by
  induction l₁ generalizing i with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.sub_zero]
  | cons x xs ih =>
    cases i with
    | zero => cases h
    | succ j =>
      have hj : xs.length ≤ j := Nat.le_of_succ_le_succ h
      change (xs ++ l₂).getD j 0 = l₂.getD (j + 1 - (xs.length + 1)) 0
      have hsub : j + 1 - (xs.length + 1) = j - xs.length := by omega
      rw [hsub]
      exact ih hj

private theorem prefixList_getD (α : Baire) {i n : Nat} (h : i < n) :
    (prefixList α n).getD i 0 = α i := by
  induction n with
  | zero => omega
  | succ k ih =>
    change (prefixList α k ++ [α k]).getD i 0 = α i
    refine if hik : i < k then ?_ else ?_
    · have hlen : i < (prefixList α k).length := by rw [prefixList_length]; exact hik
      rw [list_getD_append_left hlen]
      exact ih hik
    · have hieq : i = k := by omega
      subst hieq
      have hlen : (prefixList α i).length ≤ i := by rw [prefixList_length]; exact Nat.le_refl _
      rw [list_getD_append_right hlen, prefixList_length]
      have h0 : i - i = 0 := by omega
      rw [h0]
      rfl

private theorem list_take_append_left {l₁ l₂ : List Nat} {j : Nat} (h : j ≤ l₁.length) :
    (l₁ ++ l₂).take j = l₁.take j := by
  induction l₁ generalizing j with
  | nil =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj; rfl
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      have hj' : j' ≤ xs.length := Nat.le_of_succ_le_succ h
      change x :: (xs ++ l₂).take j' = x :: xs.take j'
      rw [ih hj']

private theorem list_take_length (l : List Nat) : l.take l.length = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change x :: xs.take xs.length = x :: xs
    rw [ih]

private theorem prefixList_take (α : Baire) {j k : Nat} (h : j ≤ k) :
    (prefixList α k).take j = prefixList α j := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj; rfl
  | succ m ih =>
    refine if hjm : j ≤ m then ?_ else ?_
    · change (prefixList α m ++ [α m]).take j = prefixList α j
      have hlen : j ≤ (prefixList α m).length := by rw [prefixList_length]; exact hjm
      rw [list_take_append_left hlen]
      exact ih hjm
    · have hjeq : j = m + 1 := by omega
      subst hjeq
      have htake := list_take_length (prefixList α (m + 1))
      rw [prefixList_length] at htake
      exact htake

private theorem prefixList_eq_of_eqOnPrefix {α β : Baire} {m : Nat}
    (heq : EqOnPrefix α β m) : ∀ j, j ≤ m → prefixList α j = prefixList β j
  | 0, _ => rfl
  | j + 1, hj => by
    change prefixList α j ++ [α j] = prefixList β j ++ [β j]
    rw [prefixList_eq_of_eqOnPrefix heq j (by omega), heq j (by omega)]

private def idCode : Baire := fun c =>
  match decodeSeq c with
  | n :: u => if n < u.length then u.getD n 0 + 1 else 0
  | [] => 0

private theorem kleeneApplies_idCode (α : Baire) : KleeneApplies idCode α α := by
  intro n
  refine ⟨n + 1, ?_, ?_⟩
  · unfold idCode
    rw [decodeSeq_codeSeq]; dsimp only
    have hlt : n < (prefixList α (n + 1)).length := by rw [prefixList_length]; omega
    rw [if_pos hlt, prefixList_getD α (by omega)]
  · intro j hj
    unfold idCode
    rw [decodeSeq_codeSeq]; dsimp only
    have hnot : ¬ (n < (prefixList α j).length) := by rw [prefixList_length]; omega
    rw [if_neg hnot]

private def constCode (β₀ : Baire) : Baire := fun c =>
  match decodeSeq c with
  | n :: _ => β₀ n + 1
  | [] => 0

private theorem kleeneApplies_constCode (β₀ α : Baire) : KleeneApplies (constCode β₀) α β₀ := by
  intro n
  refine ⟨0, ?_, ?_⟩
  · unfold constCode
    rw [decodeSeq_codeSeq]
  · intro j hj; omega

private def fstCode : Baire := fun c =>
  match decodeSeq c with
  | n :: u => if 2 * n < u.length then u.getD (2 * n) 0 + 1 else 0
  | [] => 0

private def sndCode : Baire := fun c =>
  match decodeSeq c with
  | n :: u => if 2 * n + 1 < u.length then u.getD (2 * n + 1) 0 + 1 else 0
  | [] => 0

private theorem kleeneApplies_fstCode (α β : Baire) :
    KleeneApplies fstCode (pairBaire α β) α := by
  intro n
  refine ⟨2 * n + 1, ?_, ?_⟩
  · unfold fstCode
    rw [decodeSeq_codeSeq]; dsimp only
    have hlt : 2 * n < (prefixList (pairBaire α β) (2 * n + 1)).length := by
      rw [prefixList_length]; omega
    rw [if_pos hlt, prefixList_getD (pairBaire α β) (by omega)]
    unfold pairBaire
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    rw [if_pos hmod, hdiv]
  · intro j hj
    unfold fstCode
    rw [decodeSeq_codeSeq]; dsimp only
    have hnot : ¬ (2 * n < (prefixList (pairBaire α β) j).length) := by
      rw [prefixList_length]; omega
    rw [if_neg hnot]

private theorem kleeneApplies_sndCode (α β : Baire) :
    KleeneApplies sndCode (pairBaire α β) β := by
  intro n
  refine ⟨2 * n + 2, ?_, ?_⟩
  · unfold sndCode
    rw [decodeSeq_codeSeq]; dsimp only
    have hlt : 2 * n + 1 < (prefixList (pairBaire α β) (2 * n + 2)).length := by
      rw [prefixList_length]; omega
    rw [if_pos hlt, prefixList_getD (pairBaire α β) (by omega)]
    unfold pairBaire
    have hmod : ¬ (2 * n + 1) % 2 = 0 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [if_neg hmod, hdiv]
  · intro j hj
    unfold sndCode
    rw [decodeSeq_codeSeq]; dsimp only
    have hnot : ¬ (2 * n + 1 < (prefixList (pairBaire α β) j).length) := by
      rw [prefixList_length]; omega
    rw [if_neg hnot]

private def pairCode (e₁ e₂ : Baire) : Baire := fun c =>
  match decodeSeq c with
  | n :: u =>
    if n % 2 = 0 then e₁ (codeSeq ((n / 2) :: u))
    else e₂ (codeSeq ((n / 2) :: u))
  | [] => 0

private theorem kleeneApplies_pairCode {e₁ e₂ α β₁ β₂ : Baire}
    (h₁ : KleeneApplies e₁ α β₁) (h₂ : KleeneApplies e₂ α β₂) :
    KleeneApplies (pairCode e₁ e₂) α (pairBaire β₁ β₂) := by
  intro n
  refine if hmod : n % 2 = 0 then ?_ else ?_
  · rcases h₁ (n / 2) with ⟨k, hk, hmin⟩
    refine ⟨k, ?_, ?_⟩
    · unfold pairCode pairBaire
      rw [decodeSeq_codeSeq]; dsimp only; rw [if_pos hmod, if_pos hmod]
      exact hk
    · intro j hj
      unfold pairCode
      rw [decodeSeq_codeSeq]; dsimp only; rw [if_pos hmod]
      exact hmin j hj
  · rcases h₂ (n / 2) with ⟨k, hk, hmin⟩
    refine ⟨k, ?_, ?_⟩
    · unfold pairCode pairBaire
      rw [decodeSeq_codeSeq]; dsimp only; rw [if_neg hmod, if_neg hmod]
      exact hk
    · intro j hj
      unfold pairCode
      rw [decodeSeq_codeSeq]; dsimp only; rw [if_neg hmod]
      exact hmin j hj

private def evalOnPrefixAux (e : Baire) (n : Nat) (u : List Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | idx, rem + 1 =>
    let val := e (codeSeq (n :: u.take idx))
    if val > 0 then some (val - 1)
    else evalOnPrefixAux e n u (idx + 1) rem

private def evalOnPrefix (e : Baire) (n : Nat) (u : List Nat) : Option Nat :=
  evalOnPrefixAux e n u 0 (u.length + 1)

private theorem evalOnPrefixAux_sound_inv {e α β : Baire} (h : KleeneApplies e α β)
    (n k : Nat) : ∀ idx rem y,
    idx + rem ≤ k + 1 →
    (∀ j, j < idx → e (codeSeq (n :: prefixList α j)) = 0) →
    evalOnPrefixAux e n (prefixList α k) idx rem = some y → y = β n
  | _, 0, _, _, _, heq => by cases heq
  | idx, rem + 1, y, hle, hzero, heq => by
    unfold evalOnPrefixAux at heq
    dsimp only at heq
    have hidx : idx ≤ k := by omega
    refine if hpos : e (codeSeq (n :: (prefixList α k).take idx)) > 0 then ?_ else ?_
    · rw [if_pos hpos] at heq
      have hy : e (codeSeq (n :: (prefixList α k).take idx)) - 1 = y := Option.some.inj heq
      rw [prefixList_take α hidx] at hpos hy
      rcases h n with ⟨k₀, hk₀, hmin₀⟩
      have hkeq : idx = k₀ := by
        refine if hlt : idx < k₀ then ?_ else ?_
        · have hz := hmin₀ idx hlt
          omega
        · refine if hgt : k₀ < idx then ?_ else ?_
          · have hz := hzero k₀ hgt
            omega
          · omega
      subst hkeq; omega
    · rw [if_neg hpos] at heq
      rw [prefixList_take α hidx] at hpos
      have hzero' : ∀ j, j < idx + 1 → e (codeSeq (n :: prefixList α j)) = 0 := by
        intro j hj
        refine if hjlt : j < idx then ?_ else ?_
        · exact hzero j hjlt
        · have hjeq : j = idx := by omega
          subst hjeq; omega
      exact evalOnPrefixAux_sound_inv h n k (idx + 1) rem y (by omega) hzero' heq

private theorem evalOnPrefix_sound {e α β : Baire} (h : KleeneApplies e α β)
    (n k y : Nat) (heq : evalOnPrefix e n (prefixList α k) = some y) : y = β n := by
  unfold evalOnPrefix at heq
  rw [prefixList_length] at heq
  exact evalOnPrefixAux_sound_inv h n k 0 (k + 1) y (by omega) (fun j hj => by omega) heq

private theorem evalOnPrefixAux_complete {e α β : Baire} (n k k₀ : Nat)
    (hk₀ : e (codeSeq (n :: prefixList α k₀)) = β n + 1)
    (hmin₀ : ∀ j, j < k₀ → e (codeSeq (n :: prefixList α j)) = 0) :
    ∀ idx rem, idx ≤ k₀ → k₀ < idx + rem → idx + rem ≤ k + 1 →
    evalOnPrefixAux e n (prefixList α k) idx rem = some (β n)
  | _, 0, _, hlt, _ => by omega
  | idx, rem + 1, hle, hlt, hbound => by
    unfold evalOnPrefixAux
    dsimp only
    have hidx : idx ≤ k := by omega
    rw [prefixList_take α hidx]
    refine if heq : idx = k₀ then ?_ else ?_
    · subst heq
      rw [hk₀]
      have hpos : β n + 1 > 0 := by omega
      rw [if_pos hpos]
      have hsub : β n + 1 - 1 = β n := by omega
      rw [hsub]
    · have hjlt : idx < k₀ := by omega
      rw [hmin₀ idx hjlt]
      have hnot : ¬ (0 > 0) := by omega
      rw [if_neg hnot]
      exact evalOnPrefixAux_complete n k k₀ hk₀ hmin₀ (idx + 1) rem (by omega) (by omega) (by omega)

private theorem evalOnPrefix_complete {e α β : Baire} (h : KleeneApplies e α β) (n : Nat) :
    ∃ k₀, ∀ k, k₀ ≤ k → evalOnPrefix e n (prefixList α k) = some (β n) := by
  rcases h n with ⟨k₀, hk₀, hmin₀⟩
  refine ⟨k₀, fun k hk => ?_⟩
  unfold evalOnPrefix
  rw [prefixList_length]
  exact evalOnPrefixAux_complete n k k₀ hk₀ hmin₀ 0 (k + 1) (by omega) (by omega) (by omega)

private def buildPrefix (e₂ : Baire) (u : List Nat) : Nat → Option (List Nat)
  | 0 => some []
  | m + 1 =>
    match buildPrefix e₂ u m, evalOnPrefix e₂ m u with
    | some v, some y => some (v ++ [y])
    | _, _ => none

private theorem buildPrefix_sound {e₂ α β : Baire} (h₂ : KleeneApplies e₂ α β)
    (k : Nat) : ∀ m v, buildPrefix e₂ (prefixList α k) m = some v → v = prefixList β m
  | 0, v, heq => by
    cases heq; rfl
  | m + 1, v, heq => by
    unfold buildPrefix at heq
    cases hbp : buildPrefix e₂ (prefixList α k) m with
    | none => rw [hbp] at heq; cases heq
    | some v' =>
      rw [hbp] at heq
      cases hev : evalOnPrefix e₂ m (prefixList α k) with
      | none => rw [hev] at heq; cases heq
      | some y =>
        rw [hev] at heq
        have hv : v' ++ [y] = v := Option.some.inj heq
        have hv' := buildPrefix_sound h₂ k m v' hbp
        have hy := evalOnPrefix_sound h₂ m k y hev
        rw [← hv, hv', hy]
        rfl

private theorem buildPrefix_complete {e₂ α β : Baire} (h₂ : KleeneApplies e₂ α β) :
    ∀ m, ∃ K, ∀ k, K ≤ k → buildPrefix e₂ (prefixList α k) m = some (prefixList β m)
  | 0 => ⟨0, fun _ _ => rfl⟩
  | m + 1 => by
    rcases buildPrefix_complete h₂ m with ⟨K₁, hK₁⟩
    rcases evalOnPrefix_complete h₂ m with ⟨K₂, hK₂⟩
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hk₁ : K₁ ≤ k := Nat.le_trans (Nat.le_max_left K₁ K₂) hk
    have hk₂ : K₂ ≤ k := Nat.le_trans (Nat.le_max_right K₁ K₂) hk
    unfold buildPrefix
    rw [hK₁ k hk₁, hK₂ k hk₂]
    rfl

private def compEvalAux (e₁ e₂ : Baire) (n : Nat) (u : List Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | m, rem + 1 =>
    match buildPrefix e₂ u m with
    | none => 0
    | some v =>
      let val := e₁ (codeSeq (n :: v))
      if val > 0 then val
      else compEvalAux e₁ e₂ n u (m + 1) rem

private def compEval (e₁ e₂ : Baire) (n : Nat) (u : List Nat) : Nat :=
  compEvalAux e₁ e₂ n u 0 (u.length + 1)

private def compCode (e₁ e₂ : Baire) : Baire := fun c =>
  match decodeSeq c with
  | n :: u => compEval e₁ e₂ n u
  | [] => 0

private theorem compEvalAux_sound_inv {e₁ e₂ α β γ : Baire}
    (h₂ : KleeneApplies e₂ α β) (h₁ : KleeneApplies e₁ β γ) (n k : Nat) :
    ∀ m rem,
    (∀ j, j < m → e₁ (codeSeq (n :: prefixList β j)) = 0) →
    compEvalAux e₁ e₂ n (prefixList α k) m rem ≠ 0 →
    compEvalAux e₁ e₂ n (prefixList α k) m rem = γ n + 1
  | _, 0, _, hne => by exact absurd rfl hne
  | m, rem + 1, hzero, hne => by
    unfold compEvalAux at hne ⊢
    cases hbp : buildPrefix e₂ (prefixList α k) m with
    | none =>
      rw [hbp] at hne; exact absurd rfl hne
    | some v =>
      rw [hbp] at hne; dsimp only at hne ⊢
      have hv : v = prefixList β m := buildPrefix_sound h₂ k m v hbp
      rw [hv] at hne ⊢
      refine if hpos : e₁ (codeSeq (n :: prefixList β m)) > 0 then ?_ else ?_
      · rw [if_pos hpos]
        rcases h₁ n with ⟨m₀, hm₀, hmin₀⟩
        have hmeq : m = m₀ := by
          refine if hlt : m < m₀ then ?_ else ?_
          · have hz := hmin₀ m hlt; omega
          · refine if hgt : m₀ < m then ?_ else ?_
            · have hz := hzero m₀ hgt; omega
            · omega
        subst hmeq; exact hm₀
      · rw [if_neg hpos] at hne ⊢
        have hzero' : ∀ j, j < m + 1 → e₁ (codeSeq (n :: prefixList β j)) = 0 := by
          intro j hj
          refine if hjlt : j < m then ?_ else ?_
          · exact hzero j hjlt
          · have hjeq : j = m := by omega
            subst hjeq; omega
        exact compEvalAux_sound_inv h₂ h₁ n k (m + 1) rem hzero' hne

private theorem compEval_sound {e₁ e₂ α β γ : Baire}
    (h₂ : KleeneApplies e₂ α β) (h₁ : KleeneApplies e₁ β γ) (n k : Nat)
    (hne : compEval e₁ e₂ n (prefixList α k) ≠ 0) :
    compEval e₁ e₂ n (prefixList α k) = γ n + 1 := by
  unfold compEval at hne ⊢
  exact compEvalAux_sound_inv h₂ h₁ n k 0 ((prefixList α k).length + 1)
    (fun j hj => by omega) hne

private theorem compEvalAux_complete {e₁ e₂ α β γ : Baire}
    (n k m₀ : Nat)
    (hbp_all : ∀ m, m ≤ m₀ → buildPrefix e₂ (prefixList α k) m = some (prefixList β m))
    (hm₀ : e₁ (codeSeq (n :: prefixList β m₀)) = γ n + 1)
    (hmin₀ : ∀ j, j < m₀ → e₁ (codeSeq (n :: prefixList β j)) = 0) :
    ∀ m rem, m ≤ m₀ → m₀ < m + rem →
    compEvalAux e₁ e₂ n (prefixList α k) m rem = γ n + 1
  | _, 0, _, hlt => by omega
  | m, rem + 1, hle, hlt => by
    unfold compEvalAux
    rw [hbp_all m hle]
    dsimp only
    refine if heq : m = m₀ then ?_ else ?_
    · subst heq
      rw [hm₀]
      have hpos : γ n + 1 > 0 := by omega
      rw [if_pos hpos]
    · have hmlt : m < m₀ := by omega
      rw [hmin₀ m hmlt]
      have hnot : ¬ (0 > 0) := by omega
      rw [if_neg hnot]
      exact compEvalAux_complete n k m₀ hbp_all hm₀ hmin₀ (m + 1) rem (by omega) (by omega)

private theorem buildPrefix_all_complete {e₂ α β : Baire} (h₂ : KleeneApplies e₂ α β) :
    ∀ m₀, ∃ K, ∀ k, K ≤ k → ∀ m, m ≤ m₀ → buildPrefix e₂ (prefixList α k) m = some (prefixList β m)
  | 0 => ⟨0, fun _ _ m hm => by
      have hm0 : m = 0 := by omega
      subst hm0; rfl⟩
  | m₀ + 1 => by
    rcases buildPrefix_all_complete h₂ m₀ with ⟨K₁, hK₁⟩
    rcases buildPrefix_complete h₂ (m₀ + 1) with ⟨K₂, hK₂⟩
    refine ⟨max K₁ K₂, fun k hk m hm => ?_⟩
    refine if hle : m ≤ m₀ then ?_ else ?_
    · exact hK₁ k (Nat.le_trans (Nat.le_max_left K₁ K₂) hk) m hle
    · have hmeq : m = m₀ + 1 := by omega
      subst hmeq
      exact hK₂ k (Nat.le_trans (Nat.le_max_right K₁ K₂) hk)

private theorem leastNat (P : Nat → Bool) :
    ∀ K, P K = true → ∃ k, k ≤ K ∧ P k = true ∧ ∀ j, j < k → P j = false
  | 0, h0 => ⟨0, Nat.le_refl 0, h0, fun j hj => by omega⟩
  | K + 1, hK1 => by
    -- Search from 0 up to K + 1 via induction on K: check if any j ≤ K satisfies P
    have hscan : ∀ M, (∃ j, j ≤ M ∧ P j = true) ∨ (∀ j, j ≤ M → P j = false) := by
      intro M
      induction M with
      | zero =>
        cases hP0 : P 0 with
        | true => exact Or.inl ⟨0, Nat.le_refl 0, hP0⟩
        | false =>
          exact Or.inr fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0
            exact hP0
      | succ M' ih =>
        cases ih with
        | inl hex =>
          rcases hex with ⟨j, hj, hPj⟩
          exact Or.inl ⟨j, by omega, hPj⟩
        | inr hall =>
          cases hPM : P (M' + 1) with
          | true => exact Or.inl ⟨M' + 1, Nat.le_refl _, hPM⟩
          | false =>
            exact Or.inr fun j hj => by
              refine if hjm : j ≤ M' then ?_ else ?_
              · exact hall j hjm
              · have hjM : j = M' + 1 := by omega
                subst hjM; exact hPM
    cases hscan K with
    | inl hex =>
      rcases hex with ⟨j, hj, hPj⟩
      rcases leastNat P j hPj with ⟨k, hkj, hPk, hmin⟩
      exact ⟨k, by omega, hPk, hmin⟩
    | inr hall =>
      exact ⟨K + 1, Nat.le_refl _, hK1, fun j hj => hall j (by omega)⟩

private theorem kleeneApplies_compCode {e₁ e₂ α β γ : Baire}
    (h₂ : KleeneApplies e₂ α β) (h₁ : KleeneApplies e₁ β γ) :
    KleeneApplies (compCode e₁ e₂) α γ := by
  intro n
  rcases h₁ n with ⟨m₀, hm₀, hmin₀⟩
  rcases buildPrefix_all_complete h₂ m₀ with ⟨K₀, hK₀⟩
  let K := max K₀ m₀
  have hKval : compEval e₁ e₂ n (prefixList α K) = γ n + 1 := by
    unfold compEval
    rw [prefixList_length]
    exact compEvalAux_complete n K m₀
      (hK₀ K (Nat.le_max_left K₀ m₀)) hm₀ hmin₀ 0 (K + 1)
      (Nat.zero_le m₀) (by have : m₀ ≤ K := Nat.le_max_right K₀ m₀; omega)
  let P : Nat → Bool := fun k => !(compEval e₁ e₂ n (prefixList α k) == 0)
  have hPK : P K = true := by
    dsimp [P]
    rw [hKval]
    rfl
  rcases leastNat P K hPK with ⟨k, _, hPk, hmin⟩
  have hne : compEval e₁ e₂ n (prefixList α k) ≠ 0 := by
    intro hz
    dsimp [P] at hPk
    rw [hz] at hPk
    cases hPk
  refine ⟨k, ?_, ?_⟩
  · unfold compCode
    rw [decodeSeq_codeSeq]
    exact compEval_sound h₂ h₁ n k hne
  · intro j hj
    unfold compCode
    rw [decodeSeq_codeSeq]
    have hPj := hmin j hj
    dsimp [P] at hPj
    cases hval : compEval e₁ e₂ n (prefixList α j) with
    | zero => dsimp only; exact hval
    | succ v =>
      rw [hval] at hPj
      cases hPj

/-! ### Part 2: Uniform Kleene Realizability of AC_11, WC-N, and Non-Realizability of ⊥ -/

private def projFstCode (e : Baire) : Baire := fun c =>
  match decodeSeq c with
  | n :: u => e (codeSeq ((2 * n) :: u))
  | [] => 0

private def projSndCode (e : Baire) : Baire := fun c =>
  match decodeSeq c with
  | n :: u => e (codeSeq ((2 * n + 1) :: u))
  | [] => 0

private theorem kleeneApplies_projFst {e α β s : Baire}
    (h : KleeneApplies e α (pairBaire β s)) :
    KleeneApplies (projFstCode e) α β := by
  intro n
  rcases h (2 * n) with ⟨k, hk, hmin⟩
  refine ⟨k, ?_, ?_⟩
  · unfold projFstCode
    rw [decodeSeq_codeSeq]
    unfold pairBaire at hk
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    rw [if_pos hmod, hdiv] at hk
    exact hk
  · intro j hj
    unfold projFstCode
    rw [decodeSeq_codeSeq]
    exact hmin j hj

private theorem kleeneApplies_projSnd {e α β s : Baire}
    (h : KleeneApplies e α (pairBaire β s)) :
    KleeneApplies (projSndCode e) α s := by
  intro n
  rcases h (2 * n + 1) with ⟨k, hk, hmin⟩
  refine ⟨k, ?_, ?_⟩
  · unfold projSndCode
    rw [decodeSeq_codeSeq]
    unfold pairBaire at hk
    have hmod : ¬ (2 * n + 1) % 2 = 0 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [if_neg hmod, hdiv] at hk
    exact hk
  · intro j hj
    unfold projSndCode
    rw [decodeSeq_codeSeq]
    exact hmin j hj

private def ac11TargetIdx (c : Nat) : Option Nat :=
  if c % 2 = 0 then
    match decodeSeq (c / 2) with
    | n :: u => some (codeSeq ((2 * n) :: u))
    | [] => none
  else
    match decodeSeq (c / 2) with
    | n :: u => some (codeSeq ((2 * n + 1) :: u))
    | [] => none

private def ac11Realizer : Baire := fun code =>
  match decodeSeq code with
  | c :: w =>
    match ac11TargetIdx c with
    | none => 1
    | some idx => if idx < w.length then w.getD idx 0 + 1 else 0
  | [] => 0

private theorem ac11Realizer_applies (e : Baire) :
    KleeneApplies ac11Realizer e (pairBaire (projFstCode e) (projSndCode e)) := by
  intro c
  cases htid : ac11TargetIdx c with
  | none =>
    refine ⟨0, ?_, fun j hj => by omega⟩
    unfold ac11Realizer
    rw [decodeSeq_codeSeq]
    dsimp only
    rw [htid]
    unfold pairBaire projFstCode projSndCode
    unfold ac11TargetIdx at htid
    refine if hmod : c % 2 = 0 then ?_ else ?_
    · rw [if_pos hmod] at htid ⊢
      cases hd : decodeSeq (c / 2) with
      | nil => rfl
      | cons n u => rw [hd] at htid; cases htid
    · rw [if_neg hmod] at htid ⊢
      cases hd : decodeSeq (c / 2) with
      | nil => rfl
      | cons n u => rw [hd] at htid; cases htid
  | some idx =>
    refine ⟨idx + 1, ?_, ?_⟩
    · unfold ac11Realizer
      rw [decodeSeq_codeSeq]
      dsimp only
      rw [htid]
      dsimp only
      have hlt : idx < (prefixList e (idx + 1)).length := by rw [prefixList_length]; omega
      rw [if_pos hlt, prefixList_getD e (by omega)]
      unfold pairBaire projFstCode projSndCode
      unfold ac11TargetIdx at htid
      refine if hmod : c % 2 = 0 then ?_ else ?_
      · rw [if_pos hmod] at htid ⊢
        cases hd : decodeSeq (c / 2) with
        | nil => rw [hd] at htid; cases htid
        | cons n u =>
          rw [hd] at htid
          have hidx : codeSeq ((2 * n) :: u) = idx := Option.some.inj htid
          dsimp only; rw [hidx]
      · rw [if_neg hmod] at htid ⊢
        cases hd : decodeSeq (c / 2) with
        | nil => rw [hd] at htid; cases htid
        | cons n u =>
          rw [hd] at htid
          have hidx : codeSeq ((2 * n + 1) :: u) = idx := Option.some.inj htid
          dsimp only; rw [hidx]
    · intro j hj
      unfold ac11Realizer
      rw [decodeSeq_codeSeq]
      dsimp only
      rw [htid]
      dsimp only
      have hnot : ¬ (idx < (prefixList e j).length) := by rw [prefixList_length]; omega
      rw [if_neg hnot]

private theorem ac11_realized :
    ∃ e_AC11 : Baire,
      ∀ (R : Baire → Baire → Baire → Prop) (e : Baire),
        RealizesForallExistsBaire R e →
        ∃ out, KleeneApplies e_AC11 e out ∧ RealizesAC11Concl R out := by
  refine ⟨ac11Realizer, fun R e hR => ?_⟩
  refine ⟨pairBaire (projFstCode e) (projSndCode e), ac11Realizer_applies e, ?_⟩
  refine ⟨projFstCode e, projSndCode e, rfl, fun α => ?_⟩
  rcases hR α with ⟨β, s, happ, hRs⟩
  exact ⟨β, s, kleeneApplies_projFst happ, kleeneApplies_projSnd happ, hRs⟩

private theorem wc_n_realized (R : Baire → Baire → Nat → Prop) (e : Baire)
    (hR : RealizesForallExistsNat R e) (α : Baire) :
    ∃ n m, ∀ β, EqOnPrefix α β m →
      ∃ s, KleeneApplies e β (pairBaire (fun _ => n) s) ∧ R s β n := by
  rcases hR α with ⟨n, s₀, happ₀, _⟩
  rcases happ₀ 0 with ⟨m, hm, hmin⟩
  have hval : pairBaire (fun _ => n) s₀ 0 = n := rfl
  rw [hval] at hm
  refine ⟨n, m, fun β heq => ?_⟩
  rcases hR β with ⟨n', s', happ', hR'⟩
  rcases happ' 0 with ⟨m', hm', hmin'⟩
  have hval' : pairBaire (fun _ => n') s' 0 = n' := rfl
  rw [hval'] at hm'
  have hmeq : m = m' := by
    refine if hlt : m < m' then ?_ else ?_
    · have hpref := prefixList_eq_of_eqOnPrefix heq m (Nat.le_refl m)
      have hz := hmin' m hlt
      rw [← hpref] at hz
      omega
    · refine if hgt : m' < m then ?_ else ?_
      · have hpref := prefixList_eq_of_eqOnPrefix heq m' (by omega)
        have hz := hmin m' hgt
        rw [hpref] at hz
        omega
      · omega
  subst hmeq
  have hpref := prefixList_eq_of_eqOnPrefix heq m (Nat.le_refl m)
  rw [hpref] at hm
  have hneq : n' = n := by omega
  subst hneq
  exact ⟨s', happ', hR'⟩

/-! ### Part 3: Continuous Choice and Weak Continuity Refute LPO -/

private theorem ac11_imp_ac10 : AC_11_cont → AC_10_cont := by
  intro h11 R hR
  let R' : Baire → Baire → Prop := fun α β => R α (β 0)
  have hR' : ∀ α, ∃ β, R' α β := fun α => by
    rcases hR α with ⟨n, hn⟩
    exact ⟨fun _ => n, hn⟩
  rcases h11 R' hR' with ⟨e, he⟩
  refine ⟨fun c => e (codeSeq (0 :: decodeSeq c)), fun α => ?_⟩
  rcases he α with ⟨β, happ, hRβ⟩
  refine ⟨β 0, ?_, hRβ⟩
  rcases happ 0 with ⟨k, hk, hmin⟩
  refine ⟨k, ?_, ?_⟩
  · dsimp only; rw [decodeSeq_codeSeq]; exact hk
  · intro j hj; dsimp only; rw [decodeSeq_codeSeq]; exact hmin j hj

private theorem ac10_imp_wcN : AC_10_cont → WC_N := by
  intro h10 R hR α
  rcases h10 R hR with ⟨e, he⟩
  rcases he α with ⟨n, ⟨m, hm, hmin⟩, _⟩
  refine ⟨n, m, fun β heq => ?_⟩
  rcases he β with ⟨n', ⟨m', hm', hmin'⟩, hR'⟩
  have hmeq : m = m' := by
    refine if hlt : m < m' then ?_ else ?_
    · have hpref := prefixList_eq_of_eqOnPrefix heq m (Nat.le_refl m)
      have hz := hmin' m hlt
      rw [← hpref] at hz
      omega
    · refine if hgt : m' < m then ?_ else ?_
      · have hpref := prefixList_eq_of_eqOnPrefix heq m' (by omega)
        have hz := hmin m' hgt
        rw [hpref] at hz
        omega
      · omega
  subst hmeq
  have hpref := prefixList_eq_of_eqOnPrefix heq m (Nat.le_refl m)
  rw [hpref] at hm
  have hneq : n' = n := by omega
  subst hneq
  exact hR'

private def zeroSeq : Baire := fun _ => 0

private def bumpSeq (m : Nat) : Baire := fun k => if k = m then 1 else 0

private theorem eqOnPrefix_zero_bump (m : Nat) : EqOnPrefix zeroSeq (bumpSeq m) m := by
  intro i hi
  unfold zeroSeq bumpSeq
  have hne : i ≠ m := by omega
  rw [if_neg hne]

private theorem wcN_imp_not_lpo : WC_N → ¬ LPO := by
  intro hwc hlpo
  let R : Baire → Nat → Prop := fun α n =>
    (n = 0 ∧ ∀ k, α k = 0) ∨ (n = 1 ∧ ∃ k, α k ≠ 0)
  have hR : ∀ α, ∃ n, R α n := fun α => by
    cases hlpo α with
    | inl hex => exact ⟨1, Or.inr ⟨rfl, hex⟩⟩
    | inr hall => exact ⟨0, Or.inl ⟨rfl, hall⟩⟩
  rcases hwc R hR zeroSeq with ⟨n, m, hm⟩
  have h0 := hm zeroSeq (fun _ _ => rfl)
  have hn0 : n = 0 := by
    cases h0 with
    | inl h => exact h.1
    | inr h =>
      rcases h.2 with ⟨k, hk⟩
      exact absurd rfl hk
  subst hn0
  have hb := hm (bumpSeq m) (eqOnPrefix_zero_bump m)
  cases hb with
  | inl h =>
    have hbm := h.2 m
    unfold bumpSeq at hbm
    rw [if_pos rfl] at hbm
    omega
  | inr h => omega

/-! ### Part 4: Decidable Bar Induction, Decidable Fan Theorem, and Metatheoretic Transfer -/

private def clampBin (u : List Nat) : List Nat :=
  u.map (fun x => if x == 0 then 0 else 1)

private theorem clampBin_append (u v : List Nat) :
    clampBin (u ++ v) = clampBin u ++ clampBin v :=
  List.map_append

private theorem clampBin_prefixList (α : Baire) (n : Nat) :
    clampBin (prefixList α n) = prefixList (fun i => if α i == 0 then 0 else 1) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change clampBin (prefixList α k ++ [α k]) =
      prefixList (fun i => if α i == 0 then 0 else 1) k ++ [if α k == 0 then 0 else 1]
    rw [clampBin_append, ih]
    rfl

private theorem prefixList_shift (α : Baire) (k : Nat) :
    prefixList α (k + 1) = [α 0] ++ prefixList (fun i => α (i + 1)) k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change prefixList α (m + 1) ++ [α (m + 1)] =
      [α 0] ++ (prefixList (fun i => α (i + 1)) m ++ [α (m + 1)])
    rw [ih, List.append_assoc]

private theorem biD_imp_ftD : BI_D → FT_D := by
  intro hBI P hBin
  let P' : List Nat → Bool := fun u => P (clampBin u)
  let Q : List Nat → Prop := fun u =>
    ∃ N, ∀ α : Baire, IsBinSeq α → ∃ k, k ≤ N ∧ P (clampBin u ++ prefixList α k) = true
  have hbar' : IsDecBar P' := by
    intro α
    let α' : Baire := fun i => if α i == 0 then 0 else 1
    have hα' : IsBinSeq α' := by
      intro n
      dsimp [α']
      cases h0 : (α n == 0) with
      | true => exact Or.inl rfl
      | false => exact Or.inr rfl
    rcases hBin α' hα' with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    dsimp [P']
    rw [clampBin_prefixList]
    exact hn
  have hbase : ∀ u, P' u = true → Q u := by
    intro u hu
    refine ⟨0, fun α _ => ⟨0, Nat.le_refl 0, ?_⟩⟩
    change P (clampBin u ++ []) = true
    rw [List.append_nil]
    exact hu
  have hhered : IsHereditary Q := by
    intro u hu
    rcases hu 0 with ⟨N₀, hN₀⟩
    rcases hu 1 with ⟨N₁, hN₁⟩
    refine ⟨max N₀ N₁ + 1, fun α hα => ?_⟩
    let αTail : Baire := fun i => α (i + 1)
    have hTail : IsBinSeq αTail := fun i => hα (i + 1)
    cases hα 0 with
    | inl h0 =>
      rcases hN₀ αTail hTail with ⟨k, hk, hPk⟩
      refine ⟨k + 1, ?_, ?_⟩
      · have hle : N₀ ≤ max N₀ N₁ := Nat.le_max_left N₀ N₁
        omega
      · rw [prefixList_shift α k, h0, ← List.append_assoc]
        rw [clampBin_append] at hPk
        exact hPk
    | inr h1 =>
      rcases hN₁ αTail hTail with ⟨k, hk, hPk⟩
      refine ⟨k + 1, ?_, ?_⟩
      · have hle : N₁ ≤ max N₀ N₁ := Nat.le_max_right N₀ N₁
        omega
      · rw [prefixList_shift α k, h1, ← List.append_assoc]
        rw [clampBin_append] at hPk
        exact hPk
  rcases hBI P' Q hbar' hbase hhered with ⟨N, hN⟩
  exact ⟨N, fun α hα => hN α hα⟩

private theorem bounded_bar_ind_aux (P : List Nat → Bool) (Q : List Nat → Prop)
    (hbase : ∀ u, P u = true → Q u) (hhered : IsHereditary Q) :
    ∀ (d : Nat) (u : List Nat),
      (∀ α : Baire, ∃ k, k ≤ d ∧ P (u ++ prefixList α k) = true) → Q u
  | 0, u, h => by
    rcases h zeroSeq with ⟨k, hk, hPk⟩
    have hk0 : k = 0 := by omega
    subst hk0
    change P (u ++ []) = true at hPk
    rw [List.append_nil] at hPk
    exact hbase u hPk
  | d + 1, u, h => by
    cases hPu : P u with
    | true => exact hbase u hPu
    | false =>
      apply hhered u
      intro x
      apply bounded_bar_ind_aux P Q hbase hhered d (u ++ [x])
      intro α
      let α' : Baire := fun i => match i with | 0 => x | j + 1 => α j
      rcases h α' with ⟨k, hk, hPk⟩
      cases k with
      | zero =>
        change P (u ++ []) = true at hPk
        rw [List.append_nil] at hPk
        rw [hPu] at hPk
        cases hPk
      | succ k' =>
        refine ⟨k', by omega, ?_⟩
        have hshift : prefixList α' (k' + 1) = [x] ++ prefixList α k' :=
          prefixList_shift α' k'
        rw [hshift, ← List.append_assoc] at hPk
        exact hPk

private theorem bounded_bar_ind (P : List Nat → Bool) (Q : List Nat → Prop)
    (hB : IsBoundedDecBar P) (hbase : ∀ u, P u = true → Q u) (hhered : IsHereditary Q) :
    Q [] := by
  rcases hB with ⟨N, hN⟩
  exact bounded_bar_ind_aux P Q hbase hhered N [] hN

private theorem biD_realized_transfer (hBI : BI_D) (P : List Nat → Bool) (e_bar : Baire)
    (Q : Baire → List Nat → Prop) (hBar : IsRealizedDecBar P e_bar)
    (hbase : ∀ u, P u = true → ∃ r, Q r u)
    (hhered : ∀ u, (∀ x, ∃ r, Q r (u ++ [x])) → ∃ r, Q r u) :
    ∃ r, Q r [] := by
  have hDec : IsDecBar P := fun α => by
    rcases hBar α with ⟨n, _, hn⟩
    exact ⟨n, hn⟩
  exact hBI P (fun u => ∃ r, Q r u) hDec hbase hhered

/-! ### Part 5: Semantic Separation — No Kleene Realizer Can Realize LPO -/

private theorem not_realizesLPO (e : Baire) : ¬ RealizesLPO e := by
  intro hLPO
  let R : Baire → Baire → Nat → Prop := fun _ α b =>
    (b = 0 ∧ ∃ n, α n ≠ 0) ∨ (b ≠ 0 ∧ ∀ n, α n = 0)
  have hR : RealizesForallExistsNat R e := hLPO
  rcases wc_n_realized R e hR zeroSeq with ⟨b, m, hm⟩
  rcases hm zeroSeq (fun _ _ => rfl) with ⟨_, _, h0⟩
  have hbne : b ≠ 0 := by
    cases h0 with
    | inl h =>
      rcases h.2 with ⟨k, hk⟩
      exact absurd rfl hk
    | inr h => exact h.1
  rcases hm (bumpSeq m) (eqOnPrefix_zero_bump m) with ⟨_, _, h1⟩
  cases h1 with
  | inl h => exact hbne h.1
  | inr h =>
    have hbm := h.2 m
    unfold bumpSeq at hbm
    rw [if_pos rfl] at hbm
    omega

end OMA.P_mo_257829

theorem OMA.solution : type_of% @OMA.S_mo_257829.main :=
  ⟨⟨OMA.P_mo_257829.decodeSeq_codeSeq,
    fun α β => ⟨OMA.P_mo_257829.fstBaire_pairBaire α β, OMA.P_mo_257829.sndBaire_pairBaire α β⟩,
    fun _ _ _ _ h₁ h₂ => OMA.P_mo_257829.kleeneVal_det h₁ h₂,
    fun _ _ _ _ h₁ h₂ => OMA.P_mo_257829.kleeneApplies_det h₁ h₂,
    ⟨OMA.P_mo_257829.idCode, OMA.P_mo_257829.kleeneApplies_idCode⟩,
    fun β₀ => ⟨OMA.P_mo_257829.constCode β₀, OMA.P_mo_257829.kleeneApplies_constCode β₀⟩,
    ⟨OMA.P_mo_257829.fstCode, OMA.P_mo_257829.sndCode,
      OMA.P_mo_257829.kleeneApplies_fstCode, OMA.P_mo_257829.kleeneApplies_sndCode⟩,
    fun e₁ e₂ => ⟨OMA.P_mo_257829.pairCode e₁ e₂, fun _ _ _ h₁ h₂ =>
      OMA.P_mo_257829.kleeneApplies_pairCode h₁ h₂⟩,
    fun e₁ e₂ => ⟨OMA.P_mo_257829.compCode e₁ e₂, fun _ _ _ h₂ h₁ =>
      OMA.P_mo_257829.kleeneApplies_compCode h₂ h₁⟩⟩,
   ⟨OMA.P_mo_257829.ac11_realized,
    OMA.P_mo_257829.wc_n_realized,
    fun _ h => h⟩,
   ⟨OMA.P_mo_257829.ac11_imp_ac10,
    OMA.P_mo_257829.ac10_imp_wcN,
    OMA.P_mo_257829.wcN_imp_not_lpo,
    fun h11 => OMA.P_mo_257829.wcN_imp_not_lpo (OMA.P_mo_257829.ac10_imp_wcN
      (OMA.P_mo_257829.ac11_imp_ac10 h11))⟩,
   ⟨OMA.P_mo_257829.biD_imp_ftD,
    OMA.P_mo_257829.bounded_bar_ind,
    OMA.P_mo_257829.biD_realized_transfer⟩,
   OMA.P_mo_257829.not_realizesLPO⟩
