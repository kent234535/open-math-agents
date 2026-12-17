import OMAStatements.S_mo_157543

namespace OMA.P_mo_157543

open OMA.S_mo_157543

-- Abelian group helper lemmas
private lemma ab_add_zero (A : AbGroup) (a : A.Carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma ab_neg_add (A : AbGroup) (a : A.Carrier) :
    A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg_cancel]

private lemma ab_neg_zero (A : AbGroup) :
    A.neg A.zero = A.zero := by
  calc
    A.neg A.zero = A.add A.zero (A.neg A.zero) := (A.zero_add _).symm
    _ = A.zero := A.add_neg_cancel A.zero

private lemma ab_add4_swap (A : AbGroup) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private lemma ab_cancel_triple (A : AbGroup)
    (a₁ a₂ a₃ a₄ a₅ a₆ x y z : A.Carrier) :
    A.add
      (A.add
        (A.add (A.add a₁ (A.neg x)) (A.add (A.neg y) a₂))
        (A.add (A.add x a₃) (A.add (A.neg z) a₄)))
      (A.add (A.add y a₅) (A.add a₆ z)) =
    A.add (A.add (A.add a₁ a₂) (A.add a₃ a₄)) (A.add a₅ a₆) := by
  have h1 : A.add (A.add (A.add a₁ (A.neg x)) (A.add (A.neg y) a₂))
      (A.add (A.add x a₃) (A.add (A.neg z) a₄)) =
      A.add (A.add a₁ a₃) (A.add (A.add (A.neg y) a₂) (A.add (A.neg z) a₄)) := by
    rw [ab_add4_swap A (A.add a₁ (A.neg x)) (A.add (A.neg y) a₂) (A.add x a₃) (A.add (A.neg z) a₄)]
    congr 1
    rw [A.add_assoc, ← A.add_assoc (A.neg x) x a₃, ab_neg_add, A.zero_add]
  rw [h1]
  have h2 : A.add (A.add (A.neg y) a₂) (A.add (A.neg z) a₄) =
      A.add (A.add (A.neg y) (A.neg z)) (A.add a₂ a₄) :=
    ab_add4_swap A (A.neg y) a₂ (A.neg z) a₄
  rw [h2]
  have h3 : A.add (A.add y a₅) (A.add a₆ z) = A.add (A.add y z) (A.add a₅ a₆) := by
    rw [A.add_comm a₆ z, ab_add4_swap A y a₅ z a₆]
  rw [h3]
  rw [ab_add4_swap A (A.add a₁ a₃) (A.add (A.add (A.neg y) (A.neg z)) (A.add a₂ a₄))
    (A.add y z) (A.add a₅ a₆)]
  have h4 : A.add (A.add (A.add (A.neg y) (A.neg z)) (A.add a₂ a₄)) (A.add y z) =
      A.add a₂ a₄ := by
    rw [A.add_comm (A.add (A.neg y) (A.neg z)) (A.add a₂ a₄), A.add_assoc,
      ab_add4_swap A (A.neg y) (A.neg z) y z, ab_neg_add, ab_neg_add, A.zero_add, ab_add_zero]
  rw [A.add_comm (A.add a₁ a₃) (A.add y z)]
  rw [ab_add4_swap A (A.add y z) (A.add a₁ a₃) (A.add (A.add (A.neg y) (A.neg z)) (A.add a₂ a₄)) (A.add a₅ a₆)]
  rw [A.add_comm (A.add y z), h4]
  rw [← A.add_assoc (A.add a₂ a₄) (A.add a₁ a₃) (A.add a₅ a₆),
    A.add_comm (A.add a₂ a₄) (A.add a₁ a₃),
    ab_add4_swap A a₁ a₃ a₂ a₄]

-- Part 1: δ_3 ∘ δ_2 = 0 for every quandle and abelian group
private lemma coboundary2_is_cocycle (Q : Quandle) (A : AbGroup)
    (φ : Q.Carrier → Q.Carrier → A.Carrier) (hφ : ∀ x, φ x x = A.zero) :
    IsQuandle3Cocycle Q A (coboundary2 Q A φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold coboundary2
    rw [Q.idem, hφ x, hφ (Q.act x y), A.add_neg_cancel, ab_neg_zero, A.zero_add, ab_add_zero]
  · intro x y
    unfold coboundary2
    rw [Q.idem, A.add_comm (A.neg (φ x y)) (φ (Q.act x y) y),
      ab_add4_swap A (φ x y) (A.neg (φ (Q.act x y) y)) (φ (Q.act x y) y) (A.neg (φ x y)),
      A.add_comm (φ x y) (φ (Q.act x y) y),
      ab_add4_swap A (φ (Q.act x y) y) (φ x y) (A.neg (φ (Q.act x y) y)) (A.neg (φ x y)),
      A.add_neg_cancel, A.add_neg_cancel, A.zero_add]
  · intro p q r s
    unfold coboundary2
    rw [← Q.self_distrib p q r, ← Q.self_distrib p q s, ← Q.self_distrib p r s, ← Q.self_distrib q r s]
    have hL :
        A.add
          (A.add
            (A.add (A.add (φ p s) (A.neg (φ (Q.act p r) s)))
              (A.add (A.neg (φ p r)) (φ (Q.act p s) (Q.act r s))))
            (A.add (A.add (φ (Q.act p r) s) (A.neg (φ (Q.act (Q.act p q) r) s)))
              (A.add (A.neg (φ (Q.act p r) (Q.act q r))) (φ (Q.act (Q.act p r) s) (Q.act (Q.act q r) s)))))
          (A.add (A.add (φ p r) (A.neg (φ (Q.act p q) r)))
            (A.add (A.neg (φ p q)) (φ (Q.act p r) (Q.act q r)))) =
        A.add
          (A.add (A.add (φ p s) (φ (Q.act p s) (Q.act r s)))
            (A.add (A.neg (φ (Q.act (Q.act p q) r) s)) (φ (Q.act (Q.act p r) s) (Q.act (Q.act q r) s))))
          (A.add (A.neg (φ (Q.act p q) r)) (A.neg (φ p q))) :=
      ab_cancel_triple A (φ p s) (φ (Q.act p s) (Q.act r s))
        (A.neg (φ (Q.act (Q.act p q) r) s)) (φ (Q.act (Q.act p r) s) (Q.act (Q.act q r) s))
        (A.neg (φ (Q.act p q) r)) (A.neg (φ p q))
        (φ (Q.act p r) s) (φ p r) (φ (Q.act p r) (Q.act q r))
    rw [hL]
    -- Use ab_cancel_triple on RHS directly by commuting pairs inside the 3 blocks
    have hR :
        A.add
          (A.add
            (A.add (A.add (φ (Q.act p q) s) (A.neg (φ (Q.act (Q.act p q) r) s)))
              (A.add (A.neg (φ (Q.act p q) r)) (φ (Q.act (Q.act p q) s) (Q.act r s))))
            (A.add (A.add (φ p s) (A.neg (φ (Q.act p q) s)))
              (A.add (A.neg (φ p q)) (φ (Q.act p s) (Q.act q s)))))
          (A.add (A.add (φ (Q.act p s) (Q.act r s)) (A.neg (φ (Q.act (Q.act p q) s) (Q.act r s))))
            (A.add (A.neg (φ (Q.act p s) (Q.act q s))) (φ (Q.act (Q.act p r) s) (Q.act (Q.act q r) s)))) =
        A.add
          (A.add (A.add (φ p s) (φ (Q.act p s) (Q.act r s)))
            (A.add (A.neg (φ (Q.act (Q.act p q) r) s)) (φ (Q.act (Q.act p r) s) (Q.act (Q.act q r) s))))
          (A.add (A.neg (φ (Q.act p q) r)) (A.neg (φ p q))) := by
      have hB1 :
          A.add
            (A.add (A.add (φ (Q.act p q) s) (A.neg (φ (Q.act (Q.act p q) r) s)))
              (A.add (A.neg (φ (Q.act p q) r)) (φ (Q.act (Q.act p q) s) (Q.act r s))))
            (A.add (A.add (φ p s) (A.neg (φ (Q.act p q) s)))
              (A.add (A.neg (φ p q)) (φ (Q.act p s) (Q.act q s)))) =
          A.add
            (A.add (φ p s) (A.neg (φ (Q.act (Q.act p q) r) s)))
            (A.add (A.add (A.neg (φ (Q.act p q) r)) (A.neg (φ p q)))
              (A.add (φ (Q.act (Q.act p q) s) (Q.act r s)) (φ (Q.act p s) (Q.act q s)))) := by
        rw [ab_add4_swap A
          (A.add (φ (Q.act p q) s) (A.neg (φ (Q.act (Q.act p q) r) s)))
          (A.add (A.neg (φ (Q.act p q) r)) (φ (Q.act (Q.act p q) s) (Q.act r s)))
          (A.add (φ p s) (A.neg (φ (Q.act p q) s)))
          (A.add (A.neg (φ p q)) (φ (Q.act p s) (Q.act q s)))]
        congr 1
        · rw [A.add_comm (φ p s) (A.neg (φ (Q.act p q) s)),
            ab_add4_swap A (φ (Q.act p q) s) (A.neg (φ (Q.act (Q.act p q) r) s))
              (A.neg (φ (Q.act p q) s)) (φ p s),
            A.add_neg_cancel, A.zero_add, A.add_comm]
        · exact ab_add4_swap A (A.neg (φ (Q.act p q) r)) (φ (Q.act (Q.act p q) s) (Q.act r s))
            (A.neg (φ p q)) (φ (Q.act p s) (Q.act q s))
      rw [hB1]
      have hB2 :
          A.add (A.add (φ (Q.act p s) (Q.act r s)) (A.neg (φ (Q.act (Q.act p q) s) (Q.act r s))))
            (A.add (A.neg (φ (Q.act p s) (Q.act q s))) (φ (Q.act (Q.act p r) s) (Q.act (Q.act q r) s))) =
          A.add (A.add (φ (Q.act p s) (Q.act r s)) (φ (Q.act (Q.act p r) s) (Q.act (Q.act q r) s)))
            (A.add (A.neg (φ (Q.act (Q.act p q) s) (Q.act r s))) (A.neg (φ (Q.act p s) (Q.act q s)))) := by
        rw [A.add_comm (A.neg (φ (Q.act p s) (Q.act q s))),
          ab_add4_swap A (φ (Q.act p s) (Q.act r s)) (A.neg (φ (Q.act (Q.act p q) s) (Q.act r s)))
            (φ (Q.act (Q.act p r) s) (Q.act (Q.act q r) s)) (A.neg (φ (Q.act p s) (Q.act q s)))]
      rw [hB2]
      rw [ab_add4_swap A
        (A.add (φ p s) (A.neg (φ (Q.act (Q.act p q) r) s)))
        (A.add (A.add (A.neg (φ (Q.act p q) r)) (A.neg (φ p q)))
          (A.add (φ (Q.act (Q.act p q) s) (Q.act r s)) (φ (Q.act p s) (Q.act q s))))
        (A.add (φ (Q.act p s) (Q.act r s)) (φ (Q.act (Q.act p r) s) (Q.act (Q.act q r) s)))
        (A.add (A.neg (φ (Q.act (Q.act p q) s) (Q.act r s))) (A.neg (φ (Q.act p s) (Q.act q s))))]
      congr 1
      · exact ab_add4_swap A (φ p s) (A.neg (φ (Q.act (Q.act p q) r) s))
          (φ (Q.act p s) (Q.act r s)) (φ (Q.act (Q.act p r) s) (Q.act (Q.act q r) s))
      · rw [A.add_assoc, ab_add4_swap A (φ (Q.act (Q.act p q) s) (Q.act r s))
          (φ (Q.act p s) (Q.act q s)) (A.neg (φ (Q.act (Q.act p q) s) (Q.act r s)))
          (A.neg (φ (Q.act p s) (Q.act q s))),
          A.add_neg_cancel, A.add_neg_cancel, A.zero_add, ab_add_zero]
    exact hR.symm

-- Part 2: Boltzmann weight invariance & triple-point lower bound
private lemma boltzmann_invariance (Q : Quandle) (A : AbGroup)
    (θ : Q.Carrier → Q.Carrier → Q.Carrier → A.Carrier)
    (hθ : IsQuandle3Cocycle Q A θ) :
    (∀ p q r s rest,
      boltzmannWeight Q A θ
        ((p, r, s, true) :: (Q.act p r, Q.act q r, s, true) :: (p, q, r, true) :: rest) =
      boltzmannWeight Q A θ
        ((Q.act p q, r, s, true) :: (p, q, s, true) ::
          (Q.act p s, Q.act q s, Q.act r s, true) :: rest)) ∧
    (∀ x y sgn rest,
      boltzmannWeight Q A θ ((x, x, y, sgn) :: rest) = boltzmannWeight Q A θ rest ∧
      boltzmannWeight Q A θ ((x, y, y, sgn) :: rest) = boltzmannWeight Q A θ rest) ∧
    (∀ pts, boltzmannWeight Q A θ pts ≠ A.zero → 1 ≤ pts.length) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q r s rest
    change A.add (θ p r s) (A.add (θ (Q.act p r) (Q.act q r) s) (A.add (θ p q r) (boltzmannWeight Q A θ rest))) =
      A.add (θ (Q.act p q) r s) (A.add (θ p q s) (A.add (θ (Q.act p s) (Q.act q s) (Q.act r s)) (boltzmannWeight Q A θ rest)))
    rw [← A.add_assoc (θ p r s), ← A.add_assoc (A.add (θ p r s) _),
      ← A.add_assoc (θ (Q.act p q) r s), ← A.add_assoc (A.add (θ (Q.act p q) r s) _),
      hθ.cocycle p q r s]
  · intro x y sgn rest
    constructor
    · cases sgn with
      | true =>
        change A.add (θ x x y) (boltzmannWeight Q A θ rest) = boltzmannWeight Q A θ rest
        rw [hθ.degen_left x y, A.zero_add]
      | false =>
        change A.add (A.neg (θ x x y)) (boltzmannWeight Q A θ rest) = boltzmannWeight Q A θ rest
        rw [hθ.degen_left x y, ab_neg_zero, A.zero_add]
    · cases sgn with
      | true =>
        change A.add (θ x y y) (boltzmannWeight Q A θ rest) = boltzmannWeight Q A θ rest
        rw [hθ.degen_right x y, A.zero_add]
      | false =>
        change A.add (A.neg (θ x y y)) (boltzmannWeight Q A θ rest) = boltzmannWeight Q A θ rest
        rw [hθ.degen_right x y, ab_neg_zero, A.zero_add]
  · intro pts hne
    cases pts with
    | nil => exact absurd rfl hne
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

-- Part 3: Dihedral quandle R_3 and Mochizuki's non-trivial 3-cocycle
private inductive T3 where
  | e0 : T3
  | e1 : T3
  | e2 : T3

private def r3Act : T3 → T3 → T3
  | .e0, .e0 => .e0 | .e0, .e1 => .e2 | .e0, .e2 => .e1
  | .e1, .e0 => .e2 | .e1, .e1 => .e1 | .e1, .e2 => .e0
  | .e2, .e0 => .e1 | .e2, .e1 => .e0 | .e2, .e2 => .e2

private def z3Add : T3 → T3 → T3
  | .e0, b => b
  | .e1, .e0 => .e1 | .e1, .e1 => .e2 | .e1, .e2 => .e0
  | .e2, .e0 => .e2 | .e2, .e1 => .e0 | .e2, .e2 => .e1

private def z3Neg : T3 → T3
  | .e0 => .e0
  | .e1 => .e2
  | .e2 => .e1

private def R3 : Quandle where
  Carrier := T3
  act := r3Act
  invAct := r3Act
  idem := fun x => by cases x <;> rfl
  right_inv := fun x y => by cases x <;> cases y <;> rfl
  left_inv := fun x y => by cases x <;> cases y <;> rfl
  self_distrib := fun x y z => by cases x <;> cases y <;> cases z <;> rfl

private def Z3 : AbGroup where
  Carrier := T3
  zero := .e0
  add := z3Add
  neg := z3Neg
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_neg_cancel := fun a => by cases a <;> rfl

private def thetaR3 : T3 → T3 → T3 → T3
  | .e0, .e1, .e2 => .e1
  | .e0, .e2, .e1 => .e1
  | .e1, .e0, .e1 => .e1
  | .e1, .e0, .e2 => .e2
  | .e1, .e2, .e1 => .e2
  | .e2, .e0, .e1 => .e2
  | .e2, .e0, .e2 => .e1
  | .e2, .e1, .e2 => .e2
  | _, _, _ => .e0

private lemma thetaR3_is_cocycle : IsQuandle3Cocycle R3 Z3 thetaR3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y; cases x <;> cases y <;> rfl
  · intro x y; cases x <;> cases y <;> rfl
  · intro p q r s; cases p <;> cases q <;> cases r <;> cases s <;> rfl

private lemma r3_nontrivial_h3 :
    ∃ (Q : Quandle) (A : AbGroup)
      (θ : Q.Carrier → Q.Carrier → Q.Carrier → A.Carrier)
      (cyc : List (Q.Carrier × Q.Carrier × Q.Carrier × Bool)),
      IsQuandle3Cocycle Q A θ ∧
      boltzmannWeight Q A θ cyc ≠ A.zero ∧
      (∀ φ : Q.Carrier → Q.Carrier → A.Carrier, (∀ x, φ x x = A.zero) →
        boltzmannWeight Q A (coboundary2 Q A φ) cyc = A.zero) ∧
      ¬ ∃ φ : Q.Carrier → Q.Carrier → A.Carrier,
        (∀ x, φ x x = A.zero) ∧ ∀ x y z, coboundary2 Q A φ x y z = θ x y z := by
  let cyc : List (R3.Carrier × R3.Carrier × R3.Carrier × Bool) :=
    [(T3.e0, T3.e1, T3.e0, true), (T3.e0, T3.e2, T3.e1, true)]
  have hvan : ∀ φ : R3.Carrier → R3.Carrier → Z3.Carrier, (∀ x, φ x x = Z3.zero) →
      boltzmannWeight R3 Z3 (coboundary2 R3 Z3 φ) cyc = Z3.zero := by
    intro φ hφ
    change Z3.add (coboundary2 R3 Z3 φ T3.e0 T3.e1 T3.e0)
      (Z3.add (coboundary2 R3 Z3 φ T3.e0 T3.e2 T3.e1) Z3.zero) = Z3.zero
    rw [ab_add_zero]
    unfold coboundary2
    have ha1 : R3.act T3.e0 T3.e1 = T3.e2 := rfl
    have ha2 : R3.act T3.e0 T3.e0 = T3.e0 := rfl
    have ha3 : R3.act T3.e1 T3.e0 = T3.e2 := rfl
    have ha4 : R3.act T3.e0 T3.e2 = T3.e1 := rfl
    have ha5 : R3.act T3.e2 T3.e1 = T3.e0 := rfl
    rw [ha1, ha2, ha3, ha4, ha5, hφ T3.e0, hφ T3.e1, Z3.zero_add, ab_neg_zero, ab_add_zero]
    rw [ab_add4_swap Z3 (Z3.neg (φ T3.e2 T3.e0)) (Z3.add (Z3.neg (φ T3.e0 T3.e1)) (φ T3.e0 T3.e2))
      (φ T3.e0 T3.e1) (Z3.add (Z3.neg (φ T3.e0 T3.e2)) (φ T3.e2 T3.e0))]
    rw [Z3.add_comm (Z3.neg (φ T3.e0 T3.e1)) (φ T3.e0 T3.e2),
      ab_add4_swap Z3 (φ T3.e0 T3.e2) (Z3.neg (φ T3.e0 T3.e1)) (Z3.neg (φ T3.e0 T3.e2)) (φ T3.e2 T3.e0),
      Z3.add_neg_cancel, Z3.zero_add]
    rw [ab_add4_swap Z3 (Z3.neg (φ T3.e2 T3.e0)) (φ T3.e0 T3.e1) (Z3.neg (φ T3.e0 T3.e1)) (φ T3.e2 T3.e0),
      Z3.add_comm (Z3.neg (φ T3.e2 T3.e0)) (Z3.neg (φ T3.e0 T3.e1)),
      ab_add4_swap Z3 (Z3.neg (φ T3.e0 T3.e1)) (Z3.neg (φ T3.e2 T3.e0)) (φ T3.e0 T3.e1) (φ T3.e2 T3.e0),
      ab_neg_add, ab_neg_add, Z3.zero_add]
  have hnz : boltzmannWeight R3 Z3 thetaR3 cyc ≠ Z3.zero := by
    intro h
    change T3.e1 = T3.e0 at h
    cases h
  refine ⟨R3, Z3, thetaR3, cyc, thetaR3_is_cocycle, hnz, hvan, ?_⟩
  rintro ⟨φ, hφ, heq⟩
  have hbw : boltzmannWeight R3 Z3 (coboundary2 R3 Z3 φ) cyc =
      boltzmannWeight R3 Z3 thetaR3 cyc := by
    change Z3.add (coboundary2 R3 Z3 φ T3.e0 T3.e1 T3.e0)
      (Z3.add (coboundary2 R3 Z3 φ T3.e0 T3.e2 T3.e1) Z3.zero) =
      Z3.add (thetaR3 T3.e0 T3.e1 T3.e0)
        (Z3.add (thetaR3 T3.e0 T3.e2 T3.e1) Z3.zero)
    rw [heq T3.e0 T3.e1 T3.e0, heq T3.e0 T3.e2 T3.e1]
  rw [hvan φ hφ] at hbw
  exact hnz hbw.symm

end OMA.P_mo_157543

theorem OMA.solution : type_of% @OMA.S_mo_157543.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.P_mo_157543.coboundary2_is_cocycle
  · exact OMA.P_mo_157543.boltzmann_invariance
  · exact OMA.P_mo_157543.r3_nontrivial_h3
