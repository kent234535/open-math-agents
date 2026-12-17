import OMAStatements.S_arxiv_2109_14517

open OMA.S_arxiv_2109_14517

private lemma int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by
      have := Int.add_le_add_right hx (-x)
      have hl : x + -x = 0 := by ring
      have hr : 0 + -x = -x := by ring
      rw [hl, hr] at this; exact this
    have heq : x * x = (-x) * (-x) := by ring
    rw [heq]
    exact Int.mul_nonneg hnx hnx

private lemma int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with hx | hx <;> exact hx

private lemma cartan_symm (d e : Int × Int) : cartanA2 d e = cartanA2 e d := by
  dsimp [cartanA2, eulerA2]
  ring

private lemma cartan_posdef (d : Int × Int) :
    cartanA2 d d = d.1 * d.1 + d.2 * d.2 + (d.1 - d.2) * (d.1 - d.2) ∧
    0 ≤ cartanA2 d d ∧
    (cartanA2 d d = 0 ↔ d = (0, 0)) := by
  have hform : cartanA2 d d = d.1 * d.1 + d.2 * d.2 + (d.1 - d.2) * (d.1 - d.2) := by
    dsimp [cartanA2, eulerA2]
    ring
  have h1 : 0 ≤ d.1 * d.1 := int_sq_nonneg d.1
  have h2 : 0 ≤ d.2 * d.2 := int_sq_nonneg d.2
  have h3 : 0 ≤ (d.1 - d.2) * (d.1 - d.2) := int_sq_nonneg (d.1 - d.2)
  have hnn : 0 ≤ cartanA2 d d := by
    rw [hform]
    exact Int.add_nonneg (Int.add_nonneg h1 h2) h3
  refine ⟨hform, hnn, ?_⟩
  constructor
  · intro hz
    rw [hform] at hz
    have hd1_le : d.1 * d.1 ≤ 0 := by
      have hrem : 0 ≤ d.2 * d.2 + (d.1 - d.2) * (d.1 - d.2) := Int.add_nonneg h2 h3
      have hadd := Int.add_le_add_left hrem (d.1 * d.1)
      have hl : d.1 * d.1 + 0 = d.1 * d.1 := by ring
      have hr : d.1 * d.1 + (d.2 * d.2 + (d.1 - d.2) * (d.1 - d.2)) = 0 := by
        rw [← Int.add_assoc]; exact hz
      rw [hl, hr] at hadd
      exact hadd
    have hd1 : d.1 = 0 := int_sq_eq_zero (Int.le_antisymm hd1_le h1)
    have hd2_le : d.2 * d.2 ≤ 0 := by
      have hrem : 0 ≤ d.1 * d.1 + (d.1 - d.2) * (d.1 - d.2) := Int.add_nonneg h1 h3
      have hadd := Int.add_le_add_left hrem (d.2 * d.2)
      have hl : d.2 * d.2 + 0 = d.2 * d.2 := by ring
      have hr : d.2 * d.2 + (d.1 * d.1 + (d.1 - d.2) * (d.1 - d.2)) = 0 := by
        have : d.2 * d.2 + (d.1 * d.1 + (d.1 - d.2) * (d.1 - d.2)) =
            d.1 * d.1 + d.2 * d.2 + (d.1 - d.2) * (d.1 - d.2) := by ring
        rw [this]; exact hz
      rw [hl, hr] at hadd
      exact hadd
    have hd2 : d.2 = 0 := int_sq_eq_zero (Int.le_antisymm hd2_le h2)
    cases d
    dsimp at hd1 hd2
    rw [hd1, hd2]
  · intro h0
    rw [h0]
    rfl

private lemma binom_zero : ∀ n : Nat, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private lemma binom_gt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    dsimp [binom]
    rw [binom_gt n k (Nat.lt_of_succ_lt_succ h),
        binom_gt n (k + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k))]

private lemma binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    dsimp [binom]
    rw [binom_self n, binom_gt n (n + 1) (Nat.lt_succ_self n)]

private lemma shuf_props {α : Type} :
    ∀ (u v : List α),
      (shuf u v).length = binom (u.length + v.length) u.length ∧
      ∀ w ∈ shuf u v, w.length = u.length + v.length
  | [], v => by
    rw [shuf]
    dsimp only [List.length]
    rw [binom_zero]
    refine ⟨rfl, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hnil
    · exact (Nat.zero_add _).symm
    · exact nomatch hnil
  | a :: u, [] => by
    have hsh : shuf (a :: u) [] = [a :: u] := by
      rw [shuf]
      intro h
      cases h
    rw [hsh]
    dsimp only [List.length]
    rw [Nat.add_zero, binom_self (u.length + 1)]
    refine ⟨rfl, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hnil
    · rfl
    · exact nomatch hnil
  | a :: u, b :: v => by
    have ih1 := shuf_props u (b :: v)
    have ih2 := shuf_props (a :: u) v
    rw [shuf]
    refine ⟨?_, ?_⟩
    · rw [List.length_append, List.length_map, List.length_map, ih1.1, ih2.1]
      dsimp only [List.length]
      have h1 : u.length + (v.length + 1) = (u.length + v.length) + 1 := by omega
      have h2 : (u.length + 1) + v.length = (u.length + v.length) + 1 := by omega
      have h3 : (u.length + 1) + (v.length + 1) = ((u.length + v.length) + 1) + 1 := by omega
      rw [h1, h2, h3]
      rfl
    · intro w hw
      rcases List.mem_append.mp hw with hL | hR
      · rcases List.mem_map.mp hL with ⟨w', hw', rfl⟩
        dsimp only [List.length]
        rw [ih1.2 w' hw']
        dsimp only [List.length]
        omega
      · rcases List.mem_map.mp hR with ⟨w', hw', rfl⟩
        dsimp only [List.length]
        rw [ih2.2 w' hw']
        dsimp only [List.length]
        omega

private lemma slope_seesaw (d1 d2 : Int) (n1 n2 : Nat)
    (h : slopeLe (d1, n1) (d2, n2)) :
    slopeLe (d1, n1) (d1 + d2, n1 + n2) ∧ slopeLe (d1 + d2, n1 + n2) (d2, n2) := by
  dsimp [slopeLe] at h ⊢
  refine ⟨?_, ?_⟩
  · have h1 := Int.add_le_add_left h (d1 * (n1 : Int))
    have hl : d1 * (n1 : Int) + d1 * (n2 : Int) = d1 * ((n1 : Int) + (n2 : Int)) := by ring
    have hr : d1 * (n1 : Int) + d2 * (n1 : Int) = (d1 + d2) * (n1 : Int) := by ring
    rw [hl, hr] at h1
    exact h1
  · have h2 := Int.add_le_add_right h (d2 * (n2 : Int))
    have hl : d1 * (n2 : Int) + d2 * (n2 : Int) = (d1 + d2) * (n2 : Int) := by ring
    have hr : d2 * (n1 : Int) + d2 * (n2 : Int) = d2 * ((n1 : Int) + (n2 : Int)) := by ring
    rw [hl, hr] at h2
    exact h2

private lemma slope_eq_closed (d1 d2 : Int) (n1 n2 : Nat)
    (h : slopeEq (d1, n1) (d2, n2)) :
    slopeEq (d1, n1) (d1 + d2, n1 + n2) := by
  dsimp [slopeEq] at h ⊢
  have h1 : d1 * ((n1 : Int) + (n2 : Int)) = d1 * (n1 : Int) + d1 * (n2 : Int) := by ring
  rw [h1, h]
  ring

private lemma rmatrix_factor_and_qybe (q : Int) :
    smul4 q (Rmat q) = mul4 (Rdiag q) (Rupper q) ∧
    mul8 (mul8 (R12 q) (R13 q)) (R23 q) = mul8 (mul8 (R23 q) (R13 q)) (R12 q) := by
  refine ⟨?_, ?_⟩
  · funext ⟨a, b⟩ ⟨a', b'⟩
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      dsimp [smul4, mul4, Rmat, Rdiag, Rupper]
    all_goals ring
  · funext ⟨a, b, c⟩ ⟨a', b', c'⟩
    cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
      dsimp [mul8, R12, R13, R23, Rmat]
    all_goals ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14517.main :=
  ⟨cartan_symm, cartan_posdef, shuf_props, slope_seesaw, slope_eq_closed,
   rmatrix_factor_and_qybe, rfl⟩
