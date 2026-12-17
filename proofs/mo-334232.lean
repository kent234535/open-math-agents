import OMAStatements.S_mo_334232

namespace OMA.S_mo_334232.Proof

open OMA.S_mo_334232

private lemma finSum_congr : ∀ (n : Nat) (f g : Fin n → Int),
    (∀ i, f i = g i) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr n (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
      h (Fin.last n)]

private lemma finSum_zero : ∀ (n : Nat), finSum n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero n]
    rfl

private lemma finSum_nonneg : ∀ (n : Nat) (f : Fin n → Int),
    (∀ i, 0 ≤ f i) → 0 ≤ finSum n f
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, h => by
    simp only [finSum]
    have h1 := finSum_nonneg n (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

private lemma finSum_le_finSum : ∀ (n : Nat) (f g : Fin n → Int),
    (∀ i, f i ≤ g i) → finSum n f ≤ finSum n g
  | 0, _, _, _ => Int.le_refl 0
  | n + 1, f, g, h => by
    simp only [finSum]
    have h1 := finSum_le_finSum n (fun i => f i.castSucc) (fun i => g i.castSucc)
      (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

private lemma finSum_lt_finSum : ∀ (n : Nat) (f g : Fin n → Int),
    (∀ i, f i ≤ g i) → ∀ i0 : Fin n, f i0 < g i0 → finSum n f < finSum n g
  | 0, _, _, _, i0, _ => Fin.elim0 i0
  | n + 1, f, g, hle, i0, hlt => by
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ i0 hlt
    · intro hlast
      have h1 := finSum_le_finSum n (fun i => f i.castSucc) (fun i => g i.castSucc)
        (fun i => hle i.castSucc)
      omega
    · intro i hi
      have h1 := finSum_lt_finSum n (fun j => f j.castSucc) (fun j => g j.castSucc)
        (fun j => hle j.castSucc) i hi
      have h2 := hle (Fin.last n)
      omega

private lemma finSum_ge_term : ∀ (n : Nat) (f : Fin n → Int),
    (∀ i, 0 ≤ f i) → ∀ k : Fin n, f k ≤ finSum n f
  | 0, _, _, k => Fin.elim0 k
  | n + 1, f, h, k => by
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ k
    · have h1 := finSum_nonneg n (fun i => f i.castSucc) (fun i => h i.castSucc)
      omega
    · intro i
      have h1 := finSum_ge_term n (fun j => f j.castSucc) (fun j => h j.castSucc) i
      have h2 := h (Fin.last n)
      omega

private lemma finSum_single : ∀ (n : Nat) (k : Fin n) (f : Fin n → Int),
    (∀ i, i ≠ k → f i = 0) → finSum n f = f k
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, f, h => by
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ k h
    · intro h'
      have hrest : finSum n (fun i => f i.castSucc) = 0 := by
        rw [finSum_congr n (fun i => f i.castSucc) (fun _ => 0)
          (fun i => h' i.castSucc (fun heq => by have hv := congrArg Fin.val heq; simp at hv; omega))]
        exact finSum_zero n
      rw [hrest, Int.zero_add]
    · intro i h'
      have hlast : f (Fin.last n) = 0 := h' (Fin.last n) (fun heq => by have hv := congrArg Fin.val heq; simp at hv; omega)
      have hrec := finSum_single n i (fun j => f j.castSucc)
        (fun j hj => h' j.castSucc (fun heq => hj (Fin.castSucc_inj.mp heq)))
      rw [hrec, hlast, Int.add_zero]

private lemma matMul_matId (r : Nat) (A : Fin r → Fin r → Int) (a c : Fin r) :
    matMul r A (matId r) a c = A a c := by
  unfold matMul
  rw [finSum_single r c (fun b => A a b * matId r b c)]
  · simp [matId]
  · intro b hb
    simp [matId, hb]

private lemma matMul_matId_left (r : Nat) (U : Fin r → Fin r → Int) (a c : Fin r) :
    matMul r (matId r) U a c = U a c := by
  unfold matMul
  rw [finSum_single r a (fun b => matId r a b * U b c)]
  · simp [matId]
  · intro b hb
    have hne : a ≠ b := fun h => hb h.symm
    simp [matId, hne]

private lemma spineMul_spineId_diag (r : Nat) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → Nat) (x : Fin r × Fin r × Fin r) :
    spineMul r (hypInv2 r dual N) (spineId r N) x x = hypInv2 r dual N x x := by
  unfold spineMul
  rw [finSum_single r x.1]
  · rw [finSum_single r x.2.1]
    · rw [finSum_single r x.2.2]
      · unfold hypInv2 spineId
        split
        · rename_i h
          simp [h.2]
        · simp
      · intro c hc
        have hne : (x.1, x.2.1, c) ≠ x := by
          intro heq
          apply hc
          exact congrArg (fun p => p.2.2) heq
        simp [spineId, hne]
    · intro b hb
      rw [finSum_congr r _ (fun _ => 0)]
      · exact finSum_zero r
      · intro c
        have hne : (x.1, b, c) ≠ x := by
          intro heq
          apply hb
          exact congrArg (fun p => p.2.1) heq
        simp [spineId, hne]
  · intro a ha
    rw [finSum_congr r _ (fun _ => 0)]
    · exact finSum_zero r
    · intro b
      rw [finSum_congr r _ (fun _ => 0)]
      · exact finSum_zero r
      · intro c
        have hne : (a, b, c) ≠ x := by
          intro heq
          apply ha
          exact congrArg Prod.fst heq
        simp [spineId, hne]

private lemma hypInv1_diag_nonneg (r : Nat) (dual : Fin r → Fin r) (x : Fin r) :
    0 ≤ hypInv1 r dual x x := by
  unfold hypInv1
  split <;> omega

private lemma hypInv2_diag_nonneg (r : Nat) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → Nat) (x : Fin r × Fin r × Fin r) :
    0 ≤ hypInv2 r dual N x x := by
  unfold hypInv2
  split <;> omega

private lemma hypInv2_diag_le_spineId (r : Nat) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → Nat) (x : Fin r × Fin r × Fin r) :
    hypInv2 r dual N x x ≤ spineId r N x x := by
  unfold hypInv2 spineId
  split
  · rename_i h
    simp [h.2]
  · split <;> omega

private lemma part1_non_self_dual (r : Nat) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → Nat)
    (hF : isFusionData r dual N) (hne : ∃ a : Fin r, dual a ≠ a) :
    1 ≤ wrtTrace r (matMul r (hypInv1 r dual) (matId r)) ∧
    wrtTrace r (matMul r (hypInv1 r dual) (matId r)) < wrtTrace r (matId r) ∧
    1 ≤ spineTrace r (spineMul r (hypInv2 r dual N) (spineId r N)) ∧
    spineTrace r (spineMul r (hypInv2 r dual N) (spineId r N)) <
      spineTrace r (spineId r N) := by
  rcases hF with ⟨_, ⟨e, he_dual, hNe⟩, _⟩
  rcases hne with ⟨a, ha_ne⟩
  have htr1 : wrtTrace r (matMul r (hypInv1 r dual) (matId r)) =
      finSum r (fun x => hypInv1 r dual x x) := by
    unfold wrtTrace
    exact finSum_congr r _ _ (fun x => matMul_matId r (hypInv1 r dual) x x)
  have htr2 : spineTrace r (spineMul r (hypInv2 r dual N) (spineId r N)) =
      spineTrace r (hypInv2 r dual N) := by
    unfold spineTrace
    refine finSum_congr r _ _ fun x => finSum_congr r _ _ fun y => finSum_congr r _ _ fun z => ?_
    exact spineMul_spineId_diag r dual N (x, y, z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htr1]
    have hge := finSum_ge_term r (fun x => hypInv1 r dual x x)
      (fun x => hypInv1_diag_nonneg r dual x) e
    have he1 : hypInv1 r dual e e = 1 := by simp [hypInv1, he_dual]
    omega
  · rw [htr1]
    unfold wrtTrace
    refine finSum_lt_finSum r (fun x => hypInv1 r dual x x) (fun x => matId r x x) ?_ a ?_
    · intro x
      unfold hypInv1 matId
      split <;> simp
    · simp [hypInv1, matId, ha_ne]
  · rw [htr2]
    unfold spineTrace
    have hnn1 : ∀ x y : Fin r, 0 ≤ finSum r (fun z => hypInv2 r dual N (x, y, z) (x, y, z)) :=
      fun x y => finSum_nonneg r _ (fun z => hypInv2_diag_nonneg r dual N (x, y, z))
    have hnn2 : ∀ x : Fin r,
        0 ≤ finSum r (fun y => finSum r (fun z => hypInv2 r dual N (x, y, z) (x, y, z))) :=
      fun x => finSum_nonneg r _ (fun y => hnn1 x y)
    have h1 := finSum_ge_term r _ hnn2 e
    have h2 := finSum_ge_term r _ (fun y => hnn1 e y) e
    have h3 := finSum_ge_term r _ (fun z => hypInv2_diag_nonneg r dual N (e, e, z)) e
    have heee : hypInv2 r dual N (e, e, e) (e, e, e) = 1 := by
      have hNeee : N e e e = 1 := by
        rw [hNe e e, if_pos he_dual]
      simp [hypInv2, he_dual, hNeee]
    omega
  · rw [htr2]
    unfold spineTrace
    have hle1 : ∀ x y : Fin r,
        finSum r (fun z => hypInv2 r dual N (x, y, z) (x, y, z)) ≤
        finSum r (fun z => spineId r N (x, y, z) (x, y, z)) :=
      fun x y => finSum_le_finSum r _ _ (fun z => hypInv2_diag_le_spineId r dual N (x, y, z))
    have hle2 : ∀ x : Fin r,
        finSum r (fun y => finSum r (fun z => hypInv2 r dual N (x, y, z) (x, y, z))) ≤
        finSum r (fun y => finSum r (fun z => spineId r N (x, y, z) (x, y, z))) :=
      fun x => finSum_le_finSum r _ _ (fun y => hle1 x y)
    refine finSum_lt_finSum r _ _ hle2 a ?_
    refine finSum_lt_finSum r _ _ (fun y => hle1 a y) (dual a) ?_
    refine finSum_lt_finSum r _ _
      (fun z => hypInv2_diag_le_spineId r dual N (a, dual a, z)) e ?_
    have hNa : N a (dual a) e = 1 := by
      rw [hNe a (dual a), if_pos rfl]
    have hneq : (dual a, dual (dual a), dual e) ≠ (a, dual a, e) := by
      intro heq
      exact ha_ne (congrArg Prod.fst heq)
    simp [hypInv2, spineId, hNa, hneq]

private lemma part2_self_dual (r : Nat) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → Nat)
    (_hF : isFusionData r dual N) (hself : ∀ a : Fin r, dual a = a) :
    (∀ U : Fin r → Fin r → Int,
      wrtTrace r (matMul r (hypInv1 r dual) U) = wrtTrace r U) ∧
    (∀ U : (Fin r × Fin r × Fin r) → (Fin r × Fin r × Fin r) → Int,
      spineMul r (spineId r N) U = U →
      spineTrace r (spineMul r (hypInv2 r dual N) U) = spineTrace r U) := by
  refine ⟨?_, ?_⟩
  · intro U
    have h1 : hypInv1 r dual = matId r := by
      funext a b
      simp [hypInv1, matId, hself a]
    rw [h1]
    unfold wrtTrace
    exact finSum_congr r _ _ (fun a => matMul_matId_left r U a a)
  · intro U hU
    have h2 : hypInv2 r dual N = spineId r N := by
      funext x y
      simp [hypInv2, spineId, hself x.1, hself x.2.1, hself x.2.2]
    rw [h2, hU]

private def z3Dual (x : Fin 3) : Fin 3 :=
  ⟨(3 - x.val) % 3, Nat.mod_lt _ (by decide)⟩

private def z3N (a b c : Fin 3) : Nat :=
  if (a.val + b.val) % 3 = c.val then 1 else 0

private lemma part3_z3_witness :
    ∃ (dual : Fin 3 → Fin 3) (N : Fin 3 → Fin 3 → Fin 3 → Nat),
      isFusionData 3 dual N ∧
      wrtTrace 3 (matId 3) = 3 ∧
      wrtTrace 3 (matMul 3 (hypInv1 3 dual) (matId 3)) = 1 ∧
      spineTrace 3 (spineId 3 N) = 9 ∧
      spineTrace 3 (spineMul 3 (hypInv2 3 dual N) (spineId 3 N)) = 1 := by
  refine ⟨z3Dual, z3N, ?_, by decide, by decide, by decide, by decide⟩
  refine ⟨by decide, ⟨⟨0, by decide⟩, by decide, by decide⟩, by decide⟩

end OMA.S_mo_334232.Proof

theorem OMA.solution : type_of% @OMA.S_mo_334232.main :=
  ⟨OMA.S_mo_334232.Proof.part1_non_self_dual,
   OMA.S_mo_334232.Proof.part2_self_dual,
   OMA.S_mo_334232.Proof.part3_z3_witness⟩
