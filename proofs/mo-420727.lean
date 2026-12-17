import OMAStatements.S_mo_420727

open OMA.S_mo_420727

namespace OMA.P_mo_420727

-- Basic abelian group and ring lemmas in a BVAlgebra
private lemma bv_add_zero (A : BVAlgebra) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma bv_neg_add (A : BVAlgebra) (x : A.Carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg]

private lemma bv_neg_unique (A : BVAlgebra) {u v : A.Carrier} (h : A.add u v = A.zero) :
    u = A.neg v := by
  calc u = A.add A.zero u := (A.zero_add u).symm
    _ = A.add (A.add v (A.neg v)) u := by rw [A.add_neg]
    _ = A.add (A.neg v) (A.add u v) := by
        rw [A.add_comm v (A.neg v), A.add_assoc, A.add_comm v u]
    _ = A.add (A.neg v) A.zero := by rw [h]
    _ = A.neg v := bv_add_zero A (A.neg v)

private lemma bv_neg_neg (A : BVAlgebra) (x : A.Carrier) : A.neg (A.neg x) = x :=
  (bv_neg_unique A (A.add_neg x)).symm

private lemma bv_neg_add_distrib (A : BVAlgebra) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  symm
  apply bv_neg_unique A
  rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
    A.add_assoc x (A.neg y) y, bv_neg_add, bv_add_zero, bv_neg_add]

private lemma bv_add_left_cancel (A : BVAlgebra) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  calc y = A.add A.zero y := (A.zero_add y).symm
    _ = A.add (A.add (A.neg x) x) y := by rw [bv_neg_add]
    _ = A.add (A.neg x) (A.add x y) := A.add_assoc _ _ _
    _ = A.add (A.neg x) (A.add x z) := by rw [h]
    _ = A.add (A.add (A.neg x) x) z := (A.add_assoc _ _ _).symm
    _ = z := by rw [bv_neg_add, A.zero_add]

private lemma bv_add4_swap (A : BVAlgebra) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private lemma bv_mul_zero (A : BVAlgebra) (x : A.Carrier) : A.mul x A.zero = A.zero := by
  apply bv_add_left_cancel A (x := A.mul x A.zero)
  rw [← A.left_distrib, A.zero_add, bv_add_zero]

private lemma bv_zero_mul (A : BVAlgebra) (x : A.Carrier) : A.mul A.zero x = A.zero := by
  apply bv_add_left_cancel A (x := A.mul A.zero x)
  rw [← A.right_distrib, A.zero_add, bv_add_zero]

private lemma bv_mul_neg (A : BVAlgebra) (x y : A.Carrier) :
    A.mul x (A.neg y) = A.neg (A.mul x y) := by
  apply bv_neg_unique A
  rw [← A.left_distrib, bv_neg_add, bv_mul_zero]

private lemma bv_neg_mul (A : BVAlgebra) (x y : A.Carrier) :
    A.mul (A.neg x) y = A.neg (A.mul x y) := by
  apply bv_neg_unique A
  rw [← A.right_distrib, bv_neg_add, bv_zero_mul]

private lemma bv_delta_zero (A : BVAlgebra) : A.delta A.zero = A.zero := by
  apply bv_add_left_cancel A (x := A.delta A.zero)
  rw [← A.delta_add, A.zero_add, bv_add_zero]

private lemma bv_delta_neg (A : BVAlgebra) (x : A.Carrier) :
    A.delta (A.neg x) = A.neg (A.delta x) := by
  apply bv_neg_unique A
  rw [← A.delta_add, bv_neg_add, bv_delta_zero]

-- Koszul signAct lemmas
private lemma signAct_add (A : BVAlgebra) (s : Bool) (x y : A.Carrier) :
    signAct A.neg s (A.add x y) = A.add (signAct A.neg s x) (signAct A.neg s y) := by
  cases s
  · rfl
  · exact bv_neg_add_distrib A x y

private lemma signAct_neg (A : BVAlgebra) (s : Bool) (x : A.Carrier) :
    signAct A.neg s (A.neg x) = A.neg (signAct A.neg s x) := by
  cases s <;> rfl

private lemma signAct_signAct (A : BVAlgebra) (s t : Bool) (x : A.Carrier) :
    signAct A.neg s (signAct A.neg t x) = signAct A.neg (xor s t) x := by
  cases s <;> cases t
  · rfl
  · rfl
  · rfl
  · exact bv_neg_neg A x

private lemma signAct_cancel (A : BVAlgebra) (s : Bool) (x : A.Carrier) :
    signAct A.neg s (signAct A.neg s x) = x := by
  rw [signAct_signAct, Bool.xor_self]; rfl

private lemma signAct_mul_left (A : BVAlgebra) (s : Bool) (x y : A.Carrier) :
    A.mul (signAct A.neg s x) y = signAct A.neg s (A.mul x y) := by
  cases s
  · rfl
  · exact bv_neg_mul A x y

private lemma signAct_mul_right (A : BVAlgebra) (s : Bool) (x y : A.Carrier) :
    A.mul x (signAct A.neg s y) = signAct A.neg s (A.mul x y) := by
  cases s
  · rfl
  · exact bv_mul_neg A x y

private lemma signAct_delta (A : BVAlgebra) (s : Bool) (x : A.Carrier) :
    A.delta (signAct A.neg s x) = signAct A.neg s (A.delta x) := by
  cases s
  · rfl
  · exact bv_delta_neg A x

private lemma signAct_hom (A : BVAlgebra) (s p : Bool) {x : A.Carrier} (hx : A.isHom p x) :
    A.isHom p (signAct A.neg s x) := by
  cases s
  · exact hx
  · exact A.hom_neg hx


private lemma signAct_zero (A : BVAlgebra) (s : Bool) :
    signAct A.neg s A.zero = A.zero := by
  cases s
  · rfl
  · exact (bv_neg_unique A (A.zero_add A.zero)).symm

private lemma signAct_inj (A : BVAlgebra) (s : Bool) {x y : A.Carrier}
    (h : signAct A.neg s x = signAct A.neg s y) : x = y := by
  have := congrArg (signAct A.neg s) h
  rw [signAct_cancel, signAct_cancel] at this
  exact this

-- Part 1: Homogeneity of the BV bracket
private lemma bv_bracket_hom (A : BVAlgebra) {p q : Bool} {a b : A.Carrier}
    (ha : A.isHom p a) (hb : A.isHom q b) :
    A.isHom (xor (!p) q) (bvBracket A p a b) := by
  unfold bvBracket
  have h1 : A.isHom (xor (!p) q) (A.delta (A.mul a b)) := by
    have h := A.hom_delta (A.hom_mul ha hb)
    have hpar : (!(xor p q)) = xor (!p) q := by cases p <;> cases q <;> rfl
    rw [hpar] at h
    exact h
  have h2 : A.isHom (xor (!p) q) (A.mul (A.delta a) b) := A.hom_mul (A.hom_delta ha) hb
  have h3 : A.isHom (xor (!p) q) (signAct A.neg p (A.mul a (A.delta b))) := by
    have h := signAct_hom A p _ (A.hom_mul ha (A.hom_delta hb))
    have hpar : xor p (!q) = xor (!p) q := by cases p <;> cases q <;> rfl
    rw [hpar] at h
    exact h
  exact signAct_hom A p _ (A.hom_add h1 (A.hom_neg (A.hom_add h2 h3)))

-- Fundamental expansion of delta(a * b) via the BV bracket
private lemma bv_delta_mul (A : BVAlgebra) (p : Bool) (a b : A.Carrier) :
    A.delta (A.mul a b) =
      A.add (signAct A.neg p (bvBracket A p a b))
        (A.add (A.mul (A.delta a) b) (signAct A.neg p (A.mul a (A.delta b)))) := by
  unfold bvBracket
  rw [signAct_cancel, A.add_assoc, bv_neg_add, bv_add_zero]

-- Linearity of bvBracket in its second argument
private lemma bv_bracket_add_right (A : BVAlgebra) (p : Bool) (a b₁ b₂ : A.Carrier) :
    bvBracket A p a (A.add b₁ b₂) = A.add (bvBracket A p a b₁) (bvBracket A p a b₂) := by
  unfold bvBracket
  rw [← signAct_add]
  apply congrArg (signAct A.neg p)
  rw [A.left_distrib, A.delta_add, A.delta_add, A.left_distrib, A.left_distrib, signAct_add,
    bv_add4_swap A (A.mul (A.delta a) b₁) (A.mul (A.delta a) b₂),
    bv_neg_add_distrib, bv_add4_swap]

private lemma bv_bracket_signAct_right (A : BVAlgebra) (p s : Bool) (a b : A.Carrier) :
    bvBracket A p a (signAct A.neg s b) = signAct A.neg s (bvBracket A p a b) := by
  unfold bvBracket
  rw [signAct_mul_right, signAct_delta, signAct_mul_right, signAct_delta,
    signAct_mul_right, signAct_signAct, Bool.xor_comm p s, ← signAct_signAct,
    ← signAct_add, ← signAct_neg, ← signAct_add, signAct_signAct,
    Bool.xor_comm p s, ← signAct_signAct]

-- Part 2: Graded antisymmetry of the BV bracket
private lemma bv_bracket_antisymm (A : BVAlgebra) {p q : Bool} {a b : A.Carrier}
    (ha : A.isHom p a) (hb : A.isHom q b) :
    bvBracket A q b a = A.neg (signAct A.neg (!p && !q) (bvBracket A p a b)) := by
  unfold bvBracket
  rw [A.mul_comm_graded ha hb, signAct_delta,
    A.mul_comm_graded ha (A.hom_delta hb),
    A.mul_comm_graded (A.hom_delta ha) hb,
    signAct_signAct, signAct_signAct]
  cases p <;> cases q
  · simp only [signAct, Bool.and_false, Bool.and_true, Bool.not_false,
      Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv_neg_neg, A.add_comm (A.mul a (A.delta b))]
  · simp only [signAct, Bool.and_false, Bool.and_true, Bool.not_false,
      Bool.not_true, Bool.xor_false, Bool.xor_true, Bool.false_eq_true, ↓reduceIte]
    rw [bv_neg_add_distrib, bv_neg_neg, bv_neg_add_distrib, bv_neg_neg, A.add_comm (A.mul a (A.delta b))]
  · simp only [signAct, Bool.and_false, Bool.and_true, Bool.not_false,
      Bool.not_true, Bool.xor_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
    rw [bv_neg_neg, A.add_comm (A.neg (A.mul a (A.delta b)))]
  · simp only [signAct, Bool.and_false, Bool.and_true, Bool.not_true,
      Bool.xor_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
    rw [bv_neg_add_distrib, bv_neg_neg, bv_neg_neg, bv_neg_add_distrib, bv_neg_neg, A.add_comm (A.mul a (A.delta b))]; symm; rw [bv_neg_add_distrib, bv_neg_neg, bv_neg_add_distrib, bv_neg_neg]

-- Part 3: Graded Leibniz rule (Poisson identity)
private lemma bv_bracket_leibniz (A : BVAlgebra) {p q r : Bool} {a b c : A.Carrier}
    (ha : A.isHom p a) (hb : A.isHom q b) (hc : A.isHom r c) :
    bvBracket A p a (A.mul b c) =
      A.add (A.mul (bvBracket A p a b) c)
        (signAct A.neg (!p && q) (A.mul b (bvBracket A p a c))) := by
  apply signAct_inj A p
  have hso := A.delta_second_order ha hb hc
  -- Express both sides as sums by cancelling the subtracted terms via bv_add_left_cancel
  have h1 : signAct A.neg p (bvBracket A p a b) =
      A.add (A.delta (A.mul a b))
        (A.neg (A.add (A.mul (A.delta a) b) (signAct A.neg p (A.mul a (A.delta b))))) := by
    unfold bvBracket; rw [signAct_cancel]
  have h2 : signAct A.neg p (bvBracket A p a c) =
      A.add (A.delta (A.mul a c))
        (A.neg (A.add (A.mul (A.delta a) c) (signAct A.neg p (A.mul a (A.delta c))))) := by
    unfold bvBracket; rw [signAct_cancel]
  have h3 : signAct A.neg p (bvBracket A p a (A.mul b c)) =
      A.add (A.delta (A.mul (A.mul a b) c))
        (A.neg (A.add (A.mul (A.delta a) (A.mul b c))
          (signAct A.neg p (A.mul a (A.delta (A.mul b c)))))) := by
    unfold bvBracket; rw [signAct_cancel, A.mul_assoc]
  -- Move b past Δa and a in the second term
  have hb_da : A.mul b (A.mul (A.delta a) c) =
      signAct A.neg (!p && q) (A.mul (A.delta a) (A.mul b c)) := by
    rw [← A.mul_assoc, A.mul_comm_graded (A.hom_delta ha) hb, signAct_mul_left, A.mul_assoc]
  have hb_a : A.mul b (A.mul a (A.delta c)) =
      signAct A.neg (p && q) (A.mul (A.mul a b) (A.delta c)) := by
    rw [← A.mul_assoc, A.mul_comm_graded ha hb, signAct_mul_left]
  -- Simplify RHS under signAct p
  have hrhs :
      signAct A.neg p (A.add (A.mul (bvBracket A p a b) c)
        (signAct A.neg (!p && q) (A.mul b (bvBracket A p a c)))) =
      A.add
        (A.add (A.mul (A.delta (A.mul a b)) c)
          (signAct A.neg (q && !p) (A.mul b (A.delta (A.mul a c)))))
        (A.neg
          (A.add
            (A.add (A.mul (A.delta a) (A.mul b c)) (signAct A.neg p (A.mul a (A.mul (A.delta b) c))))
            (A.add (A.mul (A.delta a) (A.mul b c)) (signAct A.neg (xor p q) (A.mul (A.mul a b) (A.delta c)))))) := by
    rw [signAct_add, ← signAct_mul_left, h1, A.right_distrib, bv_neg_mul, A.right_distrib,
      A.mul_assoc, signAct_mul_left, A.mul_assoc]
    have hsec : signAct A.neg p (signAct A.neg (!p && q) (A.mul b (bvBracket A p a c))) =
        A.add (signAct A.neg (q && !p) (A.mul b (A.delta (A.mul a c))))
          (A.neg (A.add (A.mul (A.delta a) (A.mul b c))
            (signAct A.neg (xor p q) (A.mul (A.mul a b) (A.delta c))))) := by
      rw [signAct_signAct, Bool.xor_comm p (!p && q), ← signAct_signAct,
        ← signAct_mul_right, h2, A.left_distrib, bv_mul_neg, A.left_distrib,
        hb_da, signAct_mul_right, hb_a, signAct_signAct,
        signAct_add, signAct_neg, signAct_add, signAct_signAct, signAct_signAct]
      have b1 : (!p && q) = (q && !p) := Bool.and_comm (!p) q
      have b2 : xor (!p && q) (!p && q) = false := Bool.xor_self _
      have b3 : xor (!p && q) (xor p (p && q)) = xor p q := by cases p <;> cases q <;> rfl
      rw [b2, b3, b1]
      rfl
    rw [hsec, bv_add4_swap, ← bv_neg_add_distrib]
  rw [h3, hrhs]
  -- Cancel the negated denominators by adding the sum of both denominators on the right
  let D1 := A.add (A.mul (A.delta a) (A.mul b c)) (signAct A.neg p (A.mul a (A.delta (A.mul b c))))
  let D2 := A.add
    (A.add (A.mul (A.delta a) (A.mul b c)) (signAct A.neg p (A.mul a (A.mul (A.delta b) c))))
    (A.add (A.mul (A.delta a) (A.mul b c)) (signAct A.neg (xor p q) (A.mul (A.mul a b) (A.delta c))))
  apply bv_add_left_cancel A (x := A.add D1 D2)
  have hL : A.add (A.add D1 D2) (A.add (A.delta (A.mul (A.mul a b) c)) (A.neg D1)) =
      A.add D2 (A.delta (A.mul (A.mul a b) c)) := by
    rw [A.add_comm D1 D2, A.add_assoc D2 D1, A.add_comm (A.delta (A.mul (A.mul a b) c)) (A.neg D1),
      ← A.add_assoc D1 (A.neg D1), A.add_neg, A.zero_add]
  have hR : A.add (A.add D1 D2)
      (A.add (A.add (A.mul (A.delta (A.mul a b)) c)
        (signAct A.neg (q && !p) (A.mul b (A.delta (A.mul a c))))) (A.neg D2)) =
      A.add D1 (A.add (A.mul (A.delta (A.mul a b)) c)
        (signAct A.neg (q && !p) (A.mul b (A.delta (A.mul a c))))) := by
    rw [A.add_assoc D1 D2, A.add_comm (A.add (A.mul (A.delta (A.mul a b)) c) _) (A.neg D2),
      ← A.add_assoc D2 (A.neg D2), A.add_neg, A.zero_add]
  rw [hL, hR]
  -- Both sides equal (Δa)(bc) + LHS(hso) = (Δa)(bc) + RHS(hso)!
  dsimp only [D1, D2]
  have hL2 :
      A.add
        (A.add
          (A.add (A.mul (A.delta a) (A.mul b c)) (signAct A.neg p (A.mul a (A.mul (A.delta b) c))))
          (A.add (A.mul (A.delta a) (A.mul b c)) (signAct A.neg (xor p q) (A.mul (A.mul a b) (A.delta c)))))
        (A.delta (A.mul (A.mul a b) c)) =
      A.add (A.mul (A.delta a) (A.mul b c))
        (A.add (A.delta (A.mul (A.mul a b) c))
          (A.add (A.mul (A.delta a) (A.mul b c))
            (A.add (signAct A.neg p (A.mul a (A.mul (A.delta b) c)))
              (signAct A.neg (xor p q) (A.mul (A.mul a b) (A.delta c)))))) := by
    have hrearr : ∀ u v w d : A.Carrier,
        A.add (A.add (A.add u v) (A.add u w)) d = A.add u (A.add d (A.add u (A.add v w))) := by
      intro u v w d
      rw [bv_add4_swap A u v u w, A.add_assoc (A.add u u), A.add_comm (A.add v w) d,
        A.add_assoc u u, A.add_comm u (A.add d (A.add v w)),
        A.add_assoc d (A.add v w) u, A.add_comm (A.add v w) u]
    exact hrearr _ _ _ _
  have hR2 :
      A.add
        (A.add (A.mul (A.delta a) (A.mul b c)) (signAct A.neg p (A.mul a (A.delta (A.mul b c)))))
        (A.add (A.mul (A.delta (A.mul a b)) c)
          (signAct A.neg (q && !p) (A.mul b (A.delta (A.mul a c))))) =
      A.add (A.mul (A.delta a) (A.mul b c))
        (A.add (A.mul (A.delta (A.mul a b)) c)
          (A.add (signAct A.neg p (A.mul a (A.delta (A.mul b c))))
            (signAct A.neg (q && !p) (A.mul b (A.delta (A.mul a c)))))) := by
    rw [A.add_assoc, ← A.add_assoc (signAct A.neg p (A.mul a (A.delta (A.mul b c)))),
      A.add_comm (signAct A.neg p (A.mul a (A.delta (A.mul b c)))) (A.mul (A.delta (A.mul a b)) c),
      A.add_assoc (A.mul (A.delta (A.mul a b)) c)]
  rw [hL2, hR2, hso]

-- Part 4: Delta is a graded derivation of the BV bracket
private lemma bv_delta_bracket (A : BVAlgebra) {p q : Bool} {a b : A.Carrier}
    (ha : A.isHom p a) (hb : A.isHom q b) :
    A.delta (bvBracket A p a b) =
      A.add (bvBracket A (!p) (A.delta a) b)
        (signAct A.neg (!p) (bvBracket A p a (A.delta b))) := by
  unfold bvBracket
  rw [signAct_delta, A.delta_add, A.delta_sq, A.zero_add, bv_delta_neg, A.delta_add,
    signAct_delta, A.delta_sq, A.delta_sq, bv_zero_mul, bv_mul_zero,
    A.zero_add, signAct_zero, bv_add_zero]
  have _ := ha; have _ := hb
  cases p
  · simp only [signAct, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv_neg_add_distrib, bv_neg_add_distrib, bv_neg_neg, bv_neg_add_distrib,
      bv_neg_neg, A.add_assoc, A.add_comm (A.neg (A.mul (A.delta a) (A.delta b))),
      A.add_assoc (A.neg (A.delta (A.mul a (A.delta b)))), A.add_neg, bv_add_zero]
  · simp only [signAct, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [bv_neg_neg, bv_neg_add_distrib, bv_neg_neg, A.add_assoc,
      A.add_comm (A.neg (A.mul (A.delta a) (A.delta b))),
      A.add_assoc (A.neg (A.delta (A.mul a (A.delta b)))), A.add_neg, bv_add_zero]

-- Part 5: Graded Jacobi identity (Getzler 1994)
private lemma bv_bracket_jacobi (A : BVAlgebra) {p q r : Bool} {a b c : A.Carrier}
    (ha : A.isHom p a) (hb : A.isHom q b) (hc : A.isHom r c) :
    bvBracket A p a (bvBracket A q b c) =
      A.add (bvBracket A (xor (!p) q) (bvBracket A p a b) c)
        (signAct A.neg (!p && !q) (bvBracket A q b (bvBracket A p a c))) := by
  have hmain := bv_delta_bracket A ha (A.hom_mul hb hc)
  -- Expand LHS of hmain via Leibniz, then delta_mul, then delta_bracket
  have hL : A.delta (bvBracket A p a (A.mul b c)) =
      A.add
        (A.add (signAct A.neg (xor (!p) q) (bvBracket A (xor (!p) q) (bvBracket A p a b) c))
          (signAct A.neg (p && q) (bvBracket A q b (bvBracket A p a c))))
        (A.add
          (A.add (A.mul (bvBracket A (!p) (A.delta a) b) c)
            (signAct A.neg (!p) (A.mul (bvBracket A p a (A.delta b)) c)))
          (A.add
            (A.add (signAct A.neg (xor (!p) q) (A.mul (bvBracket A p a b) (A.delta c)))
              (signAct A.neg (!p && q) (A.mul (A.delta b) (bvBracket A p a c))))
            (A.add (signAct A.neg (p && q) (A.mul b (bvBracket A (!p) (A.delta a) c)))
              (signAct A.neg (xor (p && q) (!p)) (A.mul b (bvBracket A p a (A.delta c))))))) := by
    rw [bv_bracket_leibniz A ha hb hc, A.delta_add, signAct_delta,
      bv_delta_mul A (xor (!p) q) (bvBracket A p a b) c,
      bv_delta_mul A q b (bvBracket A p a c),
      bv_delta_bracket A ha hb, bv_delta_bracket A ha hc,
      A.right_distrib, signAct_mul_left,
      A.left_distrib, signAct_mul_right,
      signAct_add, signAct_add, signAct_add, signAct_add,
      signAct_signAct, signAct_signAct, signAct_signAct, signAct_signAct]
    have b1 : xor (!p && q) q = (p && q) := by cases p <;> cases q <;> rfl
    rw [b1, bv_add4_swap]
    apply congrArg (A.add _)
    have hrearr : ∀ t1 t2 t3 t4 t5 t6 : A.Carrier,
        A.add (A.add (A.add t1 t2) t3) (A.add t4 (A.add t5 t6)) =
          A.add (A.add t1 t2) (A.add (A.add t3 t4) (A.add t5 t6)) := by
      intro t1 t2 t3 t4 t5 t6
      rw [A.add_assoc (A.add t1 t2) t3, ← A.add_assoc t3 t4 (A.add t5 t6)]
    exact hrearr _ _ _ _ _ _
  -- Expand RHS of hmain via delta_mul, bracket linearity, and Leibniz
  have hR : A.add (bvBracket A (!p) (A.delta a) (A.mul b c))
        (signAct A.neg (!p) (bvBracket A p a (A.delta (A.mul b c)))) =
      A.add (signAct A.neg (xor (!p) q) (bvBracket A p a (bvBracket A q b c)))
        (A.add
          (A.add (A.mul (bvBracket A (!p) (A.delta a) b) c)
            (signAct A.neg (!p) (A.mul (bvBracket A p a (A.delta b)) c)))
          (A.add
            (A.add (signAct A.neg (xor (!p) q) (A.mul (bvBracket A p a b) (A.delta c)))
              (signAct A.neg (!p && q) (A.mul (A.delta b) (bvBracket A p a c))))
            (A.add (signAct A.neg (p && q) (A.mul b (bvBracket A (!p) (A.delta a) c)))
              (signAct A.neg (xor (p && q) (!p)) (A.mul b (bvBracket A p a (A.delta c))))))) := by
    rw [bv_delta_mul A q b c, bv_bracket_add_right, bv_bracket_add_right,
      bv_bracket_signAct_right, bv_bracket_signAct_right,
      signAct_add, signAct_add, signAct_signAct, signAct_signAct,
      bv_bracket_leibniz A (A.hom_delta ha) hb hc,
      bv_bracket_leibniz A ha (A.hom_delta hb) hc,
      bv_bracket_leibniz A ha hb (A.hom_delta hc),
      signAct_add, signAct_add, signAct_signAct, signAct_signAct]
    have b1 : (!(!p) && q) = (p && q) := by cases p <;> cases q <;> rfl
    have b2 : xor (!p) (!p && !q) = (!p && q) := by cases p <;> cases q <;> rfl
    have b3 : xor (xor (!p) q) (!p && q) = xor (p && q) (!p) := by cases p <;> cases q <;> rfl
    rw [b1, b2, b3]
    have hrearr : ∀ j t1 t2 t3 t4 t5 t6 : A.Carrier,
        A.add (A.add t1 t5) (A.add j (A.add (A.add t2 t4) (A.add t3 t6))) =
          A.add j (A.add (A.add t1 t2) (A.add (A.add t3 t4) (A.add t5 t6))) := by
      intro j t1 t2 t3 t4 t5 t6
      rw [A.add_comm (A.add t1 t5), A.add_assoc j,
        A.add_comm (A.add (A.add t2 t4) (A.add t3 t6)) (A.add t1 t5)]
      apply congrArg (A.add j)
      rw [bv_add4_swap A t2 t4 t3 t6, A.add_comm t2 t3,
        bv_add4_swap A t1 t5 (A.add t3 t2) (A.add t4 t6),
        A.add_comm t3 t2, ← A.add_assoc t1 t2 t3,
        A.add_assoc (A.add t1 t2) t3,
        A.add_comm t5 (A.add t4 t6), A.add_assoc t4 t6 t5,
        A.add_comm t6 t5, ← A.add_assoc t3 t4 (A.add t5 t6)]
    exact hrearr _ _ _ _ _ _ _
  rw [hL, hR] at hmain
  rw [A.add_comm (A.add (signAct A.neg (xor (!p) q) _) _),
    A.add_comm (signAct A.neg (xor (!p) q) (bvBracket A p a (bvBracket A q b c)))] at hmain
  have hcancel := bv_add_left_cancel A hmain
  apply signAct_inj A (xor (!p) q)
  rw [signAct_add, signAct_signAct]
  have b4 : xor (xor (!p) q) (!p && !q) = (p && q) := by cases p <;> cases q <;> rfl
  rw [b4]
  exact hcancel.symm

-- Part 6: Concrete 4-integer BV algebra witness with strictly nonzero bracket
private def truncBV : BVAlgebra where
  Carrier := Int × Int × Int × Int
  zero := (0, 0, 0, 0)
  one := (1, 0, 0, 0)
  add x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
  neg x := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)
  mul x y :=
    (x.1 * y.1,
     x.1 * y.2.1 + x.2.1 * y.1,
     x.1 * y.2.2.1 + x.2.1 * y.2.1 + x.2.2.1 * y.1,
     x.1 * y.2.2.2 + x.2.2.2 * y.1)
  delta x := (0, 0, 0, x.2.2.1)
  isHom p x := if p then (x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0) else x.2.2.2 = 0
  add_comm := by rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩; exact Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)))
  add_assoc := by rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩; exact Prod.ext (Int.add_assoc _ _ _) (Prod.ext (Int.add_assoc _ _ _) (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)))
  zero_add := by rintro ⟨a0, a1, a2, a3⟩; exact Prod.ext (Int.zero_add _) (Prod.ext (Int.zero_add _) (Prod.ext (Int.zero_add _) (Int.zero_add _)))
  add_neg := by rintro ⟨a0, a1, a2, a3⟩; exact Prod.ext (Int.add_right_neg _) (Prod.ext (Int.add_right_neg _) (Prod.ext (Int.add_right_neg _) (Int.add_right_neg _)))
  mul_assoc := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
    refine Prod.ext (Int.mul_assoc a0 b0 c0) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only; simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
    · dsimp only; simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
    · dsimp only; simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
  one_mul := by
    rintro ⟨a0, a1, a2, a3⟩
    simp only [Int.one_mul, Int.zero_mul, Int.add_zero]
  left_distrib := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
    refine Prod.ext (Int.mul_add a0 b0 c0) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only; simp only [Int.mul_add]; omega
    · dsimp only; simp only [Int.mul_add]; omega
    · dsimp only; simp only [Int.mul_add]; omega
  right_distrib := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
    refine Prod.ext (Int.add_mul a0 b0 c0) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only; simp only [Int.add_mul]; omega
    · dsimp only; simp only [Int.add_mul]; omega
    · dsimp only; simp only [Int.add_mul]; omega
  hom_zero := fun p => by cases p <;> simp
  hom_one := rfl
  hom_add := by
    rintro p ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha hb ⊢; omega
    · simp only [↓reduceIte] at ha hb ⊢; rcases ha with ⟨rfl, rfl, rfl⟩; rcases hb with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  hom_neg := by
    rintro p ⟨a0, a1, a2, a3⟩ ha
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢; omega
    · simp only [↓reduceIte] at ha ⊢; rcases ha with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  hom_mul := by
    rintro p q ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb
    cases p <;> cases q
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_self] at ha hb ⊢; rw [ha, hb]; simp
    · simp only [↓reduceIte, Bool.false_xor] at ha hb ⊢; rcases hb with ⟨rfl, rfl, rfl⟩; simp
    · simp only [↓reduceIte, Bool.xor_false] at ha hb ⊢; rcases ha with ⟨rfl, rfl, rfl⟩; simp
    · simp only [↓reduceIte, Bool.xor_self, Bool.false_eq_true] at ha hb ⊢; rcases ha with ⟨rfl, rfl, rfl⟩; rcases hb with ⟨rfl, rfl, rfl⟩; simp
  hom_delta := by
    rintro p ⟨a0, a1, a2, a3⟩ ha
    cases p
    · exact ⟨rfl, rfl, rfl⟩
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at ha ⊢; exact ha.2.2
  mul_comm_graded := by
    rintro p q ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb
    cases p <;> cases q
    · simp only [signAct, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine Prod.ext (Int.mul_comm b0 a0) (Prod.ext ?_ (Prod.ext ?_ ?_))
      · dsimp only; rw [Int.mul_comm b0 a1, Int.mul_comm b1 a0, Int.add_comm]
      · dsimp only; rw [Int.mul_comm b0 a2, Int.mul_comm b1 a1, Int.mul_comm b2 a0]; omega
      · dsimp only; rw [Int.mul_comm b0 a3, Int.mul_comm b3 a0, Int.add_comm]
    · simp only [↓reduceIte] at hb; rcases hb with ⟨rfl, rfl, rfl⟩; simp [signAct, Int.mul_comm]
    · simp only [↓reduceIte] at ha; rcases ha with ⟨rfl, rfl, rfl⟩; simp [signAct, Int.mul_comm]
    · simp only [↓reduceIte] at ha hb; rcases ha with ⟨rfl, rfl, rfl⟩; rcases hb with ⟨rfl, rfl, rfl⟩; simp [signAct]
  delta_add := by rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩; rfl
  delta_one := rfl
  delta_sq := by rintro ⟨a0, a1, a2, a3⟩; rfl
  delta_second_order := by
    rintro p q r ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩ ha hb hc
    cases p <;> cases q <;> cases r
    · simp only [signAct, Bool.false_and, Bool.not_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
      refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) ?_))
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_zero, Int.zero_mul,
        Int.add_zero, Int.zero_add]
      have h1 : b0 * (a0 * c2) = a0 * (b0 * c2) := by rw [← Int.mul_assoc, Int.mul_comm b0 a0, Int.mul_assoc]
      have h2 : b0 * (a1 * c1) = a1 * (b0 * c1) := by rw [← Int.mul_assoc, Int.mul_comm b0 a1, Int.mul_assoc]
      have h3 : b0 * (a2 * c0) = a2 * (b0 * c0) := by rw [← Int.mul_assoc, Int.mul_comm b0 a2, Int.mul_assoc]
      rw [h1, h2, h3]
      omega
    · simp only [↓reduceIte] at hc; rcases hc with ⟨rfl, rfl, rfl⟩; simp [signAct]
    · simp only [↓reduceIte] at hb; rcases hb with ⟨rfl, rfl, rfl⟩; simp [signAct]
    · simp only [↓reduceIte] at hb hc; rcases hb with ⟨rfl, rfl, rfl⟩; rcases hc with ⟨rfl, rfl, rfl⟩; simp [signAct]
    · simp only [↓reduceIte] at ha; rcases ha with ⟨rfl, rfl, rfl⟩; simp [signAct]
    · simp only [↓reduceIte] at ha hc; rcases ha with ⟨rfl, rfl, rfl⟩; rcases hc with ⟨rfl, rfl, rfl⟩; simp [signAct]
    · simp only [↓reduceIte] at ha hb; rcases ha with ⟨rfl, rfl, rfl⟩; rcases hb with ⟨rfl, rfl, rfl⟩; simp [signAct]
    · simp only [↓reduceIte] at ha hb hc; rcases ha with ⟨rfl, rfl, rfl⟩; rcases hb with ⟨rfl, rfl, rfl⟩; rcases hc with ⟨rfl, rfl, rfl⟩; simp [signAct]

private lemma nonzero_bracket_witness :
    ∃ (A : BVAlgebra) (p q : Bool) (a b : A.Carrier),
      A.isHom p a ∧ A.isHom q b ∧ bvBracket A p a b ≠ A.zero := by
  refine ⟨truncBV, false, false, (0, 1, 0, 0), (0, 1, 0, 0), rfl, rfl, ?_⟩
  intro h
  have h4 := congrArg (fun x : Int × Int × Int × Int => x.2.2.2) h
  simp [bvBracket, truncBV, signAct] at h4

end OMA.P_mo_420727

theorem OMA.solution : type_of% @OMA.S_mo_420727.main :=
  ⟨OMA.P_mo_420727.bv_bracket_hom,
   OMA.P_mo_420727.bv_bracket_antisymm,
   OMA.P_mo_420727.bv_bracket_leibniz,
   OMA.P_mo_420727.bv_delta_bracket,
   OMA.P_mo_420727.bv_bracket_jacobi,
   OMA.P_mo_420727.nonzero_bracket_witness⟩
