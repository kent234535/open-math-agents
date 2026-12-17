import OMAStatements.S_mo_380427

/-!
# Proof of mo-380427: Berenstein-Fomin-Zelevinsky's Initial Seeds and Initial Seeds from Postnikov Diagrams

Constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) of
all three parts of `OMA.S_mo_380427.main`:
1. General Fomin-Zelevinsky mutation laws (skew-symmetry preservation,
   involution `μ_k ∘ μ_k = id`, and commutation at non-adjacent vertices).
2. `Gr(2, 5)` full `7 × 7` extended BFZ seed skew-symmetry, pentagon
   periodicity, and the 3-term Plücker identity on `ℤ²`.
3. `Gr(3, 6)` exact 1-mutation equivalence between the BFZ rectangular seed
   (with oriented 3-cycles) and the acyclic Postnikov `D₄`-star seed.
-/

namespace OMA.S_mo_380427

-- ============================================================================
-- 1. General Fomin-Zelevinsky Matrix Mutation Laws
-- ============================================================================

private theorem mutTerm_neg (a b : Int) :
    intPosPart (-a) * intPosPart (-b) - intPosPart (-(-a)) * intPosPart (-(-b)) =
    -(intPosPart a * intPosPart b - intPosPart (-a) * intPosPart (-b)) := by
  rw [Int.neg_neg, Int.neg_neg]
  omega

private theorem mutTerm_zero_left (b : Int) :
    intPosPart 0 * intPosPart b - intPosPart (-0) * intPosPart (-b) = 0 := by
  dsimp only [intPosPart]
  simp

private theorem mutTerm_zero_right (a : Int) :
    intPosPart a * intPosPart 0 - intPosPart (-a) * intPosPart (-0) = 0 := by
  dsimp only [intPosPart]
  simp

private theorem part1_fz_mutation_laws :
    (∀ (n : Nat) (B : Fin n → Fin n → Int) (k : Fin n),
      IsSkewSymm B →
      IsSkewSymm (mutate B k) ∧ mutate (mutate B k) k = B) ∧
    (∀ (n : Nat) (B : Fin n → Fin n → Int) (k1 k2 : Fin n),
      IsSkewSymm B → B k1 k2 = 0 → k1 ≠ k2 →
      mutate (mutate B k1) k2 = mutate (mutate B k2) k1) := by
  constructor
  · intro n B k hskew
    constructor
    · intro i j
      dsimp only [mutate]
      rcases Decidable.em (j = k ∨ i = k) with hji | hji
      · have hij : i = k ∨ j = k := by
          rcases hji with h | h
          · exact Or.inr h
          · exact Or.inl h
        rw [if_pos hji, if_pos hij, hskew i j]
      · have hij : ¬ (i = k ∨ j = k) := by
          intro h
          apply hji
          rcases h with h | h
          · exact Or.inr h
          · exact Or.inl h
        rw [if_neg hji, if_neg hij, hskew i j, hskew k j, hskew i k]
        have h1 : intPosPart (-B k j) * intPosPart (-B i k) =
            intPosPart (-B i k) * intPosPart (-B k j) := Int.mul_comm _ _
        have h2 : intPosPart (-(-B k j)) * intPosPart (-(-B i k)) =
            intPosPart (B i k) * intPosPart (B k j) := by
          rw [Int.neg_neg, Int.neg_neg, Int.mul_comm]
        omega
    · funext i j
      dsimp only [mutate]
      rcases Decidable.em (i = k ∨ j = k) with hij | hij
      · rw [if_pos hij, if_pos hij, Int.neg_neg]
      · rw [if_neg hij, if_neg hij, if_pos (Or.inr rfl), if_pos (Or.inl rfl), mutTerm_neg]
        omega
  · intro n B k1 k2 hskew h0 hne
    have h0' : B k2 k1 = 0 := by rw [hskew k1 k2, h0]; rfl
    funext i j
    dsimp only [mutate]
    rcases Decidable.em (i = k2 ∨ j = k2) with h2 | h2
    · rw [if_pos h2]
      rcases Decidable.em (i = k1 ∨ j = k1) with h1 | h1
      · rw [if_pos h1, if_pos h1, if_pos h2]
      · rw [if_neg h1, if_neg h1]
        rcases h2 with rfl | rfl
        · rw [if_pos (Or.inl rfl), h0', mutTerm_zero_left, Int.add_zero]
          rw [if_pos (Or.inl rfl), Int.neg_zero]
          dsimp only [intPosPart]; simp
        · rw [if_pos (Or.inr rfl), h0, mutTerm_zero_right, Int.add_zero]
          rw [if_pos (Or.inr rfl), Int.neg_zero]
          dsimp only [intPosPart]; simp
    · rw [if_neg h2]
      rcases Decidable.em (i = k1 ∨ j = k1) with h1 | h1
      · rw [if_pos h1, if_pos h1]
        rcases h1 with rfl | rfl
        · rw [if_pos (Or.inl rfl), if_neg h2, h0, Int.neg_zero]
          dsimp only [intPosPart]; simp
        · rw [if_pos (Or.inr rfl), if_neg h2, h0', Int.neg_zero]
          dsimp only [intPosPart]; simp
      · rw [if_neg h1, if_neg h1, if_neg h2]
        have hi1 : i ≠ k1 := fun h => h1 (Or.inl h)
        have hj1 : j ≠ k1 := fun h => h1 (Or.inr h)
        have hi2 : i ≠ k2 := fun h => h2 (Or.inl h)
        have hj2 : j ≠ k2 := fun h => h2 (Or.inr h)
        have hik2_n1 : ¬ (i = k1 ∨ k2 = k1) := fun h => h.elim hi1 (fun e => hne e.symm)
        have hk2j_n1 : ¬ (k2 = k1 ∨ j = k1) := fun h => h.elim (fun e => hne e.symm) hj1
        have hik1_n2 : ¬ (i = k2 ∨ k1 = k2) := fun h => h.elim hi2 hne
        have hk1j_n2 : ¬ (k1 = k2 ∨ j = k2) := fun h => h.elim hne hj2
        rw [if_neg hik2_n1, if_neg hk2j_n1, if_neg hik1_n2, if_neg hk1j_n2]
        rw [h0, h0', mutTerm_zero_right, mutTerm_zero_left, Int.add_zero, Int.add_zero]
        rw [mutTerm_zero_right, mutTerm_zero_left, Int.add_zero, Int.add_zero]
        omega

-- ============================================================================
-- 2. Grassmannian Gr(2, 5) Extended BFZ Seed & 3-Term Plücker Identity
-- ============================================================================

private theorem part2_gr25 :
    IsSkewSymm gr25BFZ ∧
    (∀ i j : Fin 7,
      mutate (mutate (mutate (mutate (mutate gr25BFZ ⟨0, by omega⟩) ⟨1, by omega⟩)
        ⟨0, by omega⟩) ⟨1, by omega⟩) ⟨0, by omega⟩ i j =
      gr25BFZ (swap01 i) (swap01 j)) ∧
    (∀ v1 v2 v3 v4 : Int × Int,
      det2 v1 v3 * det2 v2 v4 = det2 v1 v2 * det2 v3 v4 + det2 v1 v4 * det2 v2 v3) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [IsSkewSymm]; decide
  · decide
  · rintro ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨x3, y3⟩ ⟨x4, y4⟩
    dsimp only [det2]
    simp only [Int.mul_sub, Int.sub_mul]
    have h1 : x1 * y3 * (x2 * y4) = x1 * y4 * (x2 * y3) := by
      rw [← Int.mul_assoc, Int.mul_assoc x1 y3 x2, Int.mul_comm y3 x2, ← Int.mul_assoc,
          Int.mul_assoc (x1 * x2) y3 y4, Int.mul_comm y3 y4, ← Int.mul_assoc,
          Int.mul_assoc x1 x2 y4, Int.mul_comm x2 y4, ← Int.mul_assoc, Int.mul_assoc (x1 * y4)]
    have h2 : x1 * y3 * (y2 * x4) = x1 * y2 * (x4 * y3) := by
      rw [← Int.mul_assoc, Int.mul_assoc x1 y3 y2, Int.mul_comm y3 y2, ← Int.mul_assoc,
          Int.mul_assoc (x1 * y2) y3 x4, Int.mul_comm y3 x4]
    have h3 : y1 * x3 * (x2 * y4) = y1 * x2 * (x3 * y4) := by
      rw [← Int.mul_assoc, Int.mul_assoc y1 x3 x2, Int.mul_comm x3 x2, ← Int.mul_assoc,
          Int.mul_assoc (y1 * x2)]
    have h4 : y1 * x3 * (y2 * x4) = y1 * x4 * (y2 * x3) := by
      rw [← Int.mul_assoc, Int.mul_assoc y1 x3 y2, Int.mul_comm x3 y2, ← Int.mul_assoc,
          Int.mul_assoc (y1 * y2) x3 x4, Int.mul_comm x3 x4, ← Int.mul_assoc,
          Int.mul_assoc y1 y2 x4, Int.mul_comm y2 x4, ← Int.mul_assoc, Int.mul_assoc (y1 * x4)]
    have h5 : x1 * y2 * (x3 * y4) = x1 * y4 * (x3 * y2) := by
      rw [← Int.mul_assoc, Int.mul_assoc x1 y2 x3, Int.mul_comm y2 x3, ← Int.mul_assoc,
          Int.mul_assoc (x1 * x3) y2 y4, Int.mul_comm y2 y4, ← Int.mul_assoc,
          Int.mul_assoc x1 x3 y4, Int.mul_comm x3 y4, ← Int.mul_assoc, Int.mul_assoc (x1 * y4)]
    have h6 : y1 * x2 * (y3 * x4) = y1 * x4 * (x2 * y3) := by
      rw [← Int.mul_assoc, Int.mul_assoc (y1 * x2) y3 x4, Int.mul_comm y3 x4, ← Int.mul_assoc,
          Int.mul_assoc y1 x2 x4, Int.mul_comm x2 x4, ← Int.mul_assoc, Int.mul_assoc (y1 * x4)]
    have h7 : x1 * y2 * (y3 * x4) = x1 * y2 * (x4 * y3) := by rw [Int.mul_comm y3 x4]
    have h8 : x1 * y4 * (y2 * x3) = x1 * y4 * (x3 * y2) := by rw [Int.mul_comm y2 x3]
    omega

-- ============================================================================
-- 3. Grassmannian Gr(3, 6): BFZ Rectangular Seed vs. Postnikov D₄-Star Seed
-- ============================================================================

private theorem part3_gr36 :
    IsSkewSymm gr36BFZ ∧
    IsSkewSymm gr36PostnikovD4 ∧
    mutate gr36BFZ ⟨1, by omega⟩ = gr36PostnikovD4 ∧
    mutate gr36PostnikovD4 ⟨1, by omega⟩ = gr36BFZ ∧
    (gr36BFZ ⟨0, by omega⟩ ⟨2, by omega⟩ = 1 ∧
     gr36BFZ ⟨2, by omega⟩ ⟨1, by omega⟩ = 1 ∧
     gr36BFZ ⟨1, by omega⟩ ⟨0, by omega⟩ = 1) ∧
    (∀ i j : Fin 4, i ≠ ⟨1, by omega⟩ → j ≠ ⟨1, by omega⟩ → gr36PostnikovD4 i j = 0) := by
  refine ⟨by dsimp only [IsSkewSymm]; decide, by dsimp only [IsSkewSymm]; decide, ?_, ?_, ⟨rfl, rfl, rfl⟩, by decide⟩
  · funext i j
    have h : ∀ a b : Fin 4, mutate gr36BFZ ⟨1, by omega⟩ a b = gr36PostnikovD4 a b := by decide
    exact h i j
  · funext i j
    have h : ∀ a b : Fin 4, mutate gr36PostnikovD4 ⟨1, by omega⟩ a b = gr36BFZ a b := by decide
    exact h i j

end OMA.S_mo_380427

theorem OMA.solution : type_of% @OMA.S_mo_380427.main := by
  exact ⟨OMA.S_mo_380427.part1_fz_mutation_laws.1,
         OMA.S_mo_380427.part1_fz_mutation_laws.2,
         OMA.S_mo_380427.part2_gr25,
         OMA.S_mo_380427.part3_gr36⟩
