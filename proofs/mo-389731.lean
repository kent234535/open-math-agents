import OMAStatements.S_mo_389731

namespace OMA.P_mo_389731

open OMA.S_mo_389731

private lemma hom_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h1 : f 0 + f 0 = f 0 := by
    rw [← hf 0 0, add_zero]
  calc
    f 0 = 0 + f 0 := (zero_add (f 0)).symm
    _ = (-f 0 + f 0) + f 0 := by rw [neg_add_cancel]
    _ = -f 0 + (f 0 + f 0) := add_assoc (-f 0) (f 0) (f 0)
    _ = -f 0 + f 0 := by rw [h1]
    _ = 0 := neg_add_cancel (f 0)

private lemma hom_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  have h1 : f x + f (-x) = 0 := by
    rw [← hf x (-x), add_neg_cancel, hom_zero hf]
  calc
    f (-x) = 0 + f (-x) := (zero_add (f (-x))).symm
    _ = (-f x + f x) + f (-x) := by rw [neg_add_cancel]
    _ = -f x + (f x + f (-x)) := add_assoc (-f x) (f x) (f (-x))
    _ = -f x + 0 := by rw [h1]
    _ = -f x := add_zero (-f x)

private lemma add_self_eq_self_imp_zero {A : Type} [AddCommGroup A] {x : A}
    (h : x = x + x) : x = 0 := by
  calc
    x = 0 + x := (zero_add x).symm
    _ = (-x + x) + x := by rw [neg_add_cancel]
    _ = -x + (x + x) := add_assoc (-x) x x
    _ = -x + x := by rw [← h]
    _ = 0 := neg_add_cancel x

private lemma neg_add_comm_eq {A : Type} [AddCommGroup A] (x y : A) :
    -(x + y) = -x + -y := by
  have h1 : (x + y) + (-x + -y) = 0 := by
    calc
      (x + y) + (-x + -y) = (x + -x) + (y + -y) := by
        rw [add_assoc, ← add_assoc y (-x) (-y), add_comm y (-x),
          add_assoc (-x) y (-y), ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc
    -(x + y) = -(x + y) + 0 := (add_zero (-(x + y))).symm
    _ = -(x + y) + ((x + y) + (-x + -y)) := by rw [h1]
    _ = (-(x + y) + (x + y)) + (-x + -y) := (add_assoc (-(x + y)) (x + y) (-x + -y)).symm
    _ = 0 + (-x + -y) := by rw [neg_add_cancel]
    _ = -x + -y := zero_add (-x + -y)

private lemma eq_add_of_alt_zero {A : Type} [AddCommGroup A] {a b c d : A}
    (h : a + b = c + d) : d + -a + c + -b = 0 := by
  calc
    d + -a + c + -b = (c + d) + (-a + -b) := by
      rw [add_assoc (d + -a) c (-b), add_assoc d (-a) (c + -b),
        ← add_assoc (-a) c (-b), add_comm (-a) c, add_assoc c (-a) (-b),
        ← add_assoc d c (-a + -b), add_comm d c]
    _ = (a + b) + -(a + b) := by rw [← h, neg_add_comm_eq]
    _ = 0 := add_neg_cancel (a + b)

private lemma six_term_cancel {A : Type} [AddCommGroup A] (a b c d e : A) :
    (a + -b + c) + (d + -c + e) = (a + -b) + (d + e) := by
  calc
    (a + -b + c) + (d + -c + e)
        = (a + -b) + ((c + -c) + (d + e)) := by
          rw [add_assoc (a + -b) c (d + -c + e),
            add_assoc d (-c) e, add_comm d (-c + e),
            add_assoc (-c) e d, add_comm e d, ← add_assoc c (-c) (d + e)]
    _ = (a + -b) + (0 + (d + e)) := by rw [add_neg_cancel]
    _ = (a + -b) + (d + e) := by rw [zero_add]

private lemma six_term_cancel_rhs {A : Type} [AddCommGroup A] (a b c d e : A) :
    (c + -b + e) + (a + -c + d) = (a + -b) + (d + e) := by
  calc
    (c + -b + e) + (a + -c + d)
        = (a + -b) + ((c + -c) + (d + e)) := by
          rw [add_comm (c + -b + e) (a + -c + d)]
          rw [add_assoc (a + -c) d (c + -b + e)]
          rw [add_assoc a (-c) (d + (c + -b + e))]
          rw [add_comm d (c + -b + e), add_assoc (c + -b) e d, add_comm e d]
          rw [add_assoc c (-b) (d + e), add_comm (-b) (d + e)]
          rw [← add_assoc (-c) c ((d + e) + -b), add_comm (-c) c]
          rw [← add_assoc (c + -c) (d + e) (-b), add_comm (c + -c + (d + e)) (-b)]
          rw [← add_assoc a (-b) ((c + -c) + (d + e))]
    _ = (a + -b) + (0 + (d + e)) := by rw [add_neg_cancel]
    _ = (a + -b) + (d + e) := by rw [zero_add]

private lemma coboundary_zero_iff {A : Type} [AddCommGroup A] (a b c : A) :
    a + -b + c = 0 ↔ b = c + a := by
  constructor
  · intro h
    calc
      b = 0 + b := (zero_add b).symm
      _ = (a + -b + c) + b := by rw [h]
      _ = (c + a) + (-b + b) := by
        rw [add_assoc (a + -b) c b, add_comm c b, ← add_assoc (a + -b) b c,
          add_assoc a (-b) b, add_comm (a + (-b + b)) c, ← add_assoc c a (-b + b)]
      _ = (c + a) + 0 := by rw [neg_add_cancel]
      _ = c + a := add_zero (c + a)
  · intro h
    rw [h, neg_add_comm_eq]
    calc
      a + (-c + -a) + c = (a + -a) + (-c + c) := by
        rw [add_comm (-c) (-a), ← add_assoc a (-a) (-c), add_assoc (a + -a) (-c) c]
      _ = 0 + 0 := by rw [add_neg_cancel, neg_add_cancel]
      _ = 0 := add_zero 0

private lemma main_proof :
    ∀ (O M : Type) [AddCommGroup O] [AddCommGroup M]
      (HO : Nat → O → Prop) (idOp : O) (circ : Nat → O → O → O)
      (HM : Nat → M → Prop) (lcirc : Nat → O → M → M) (rcirc : Nat → M → O → M),
      IsNsOperad HO idOp circ →
      IsInfBimodule HO idOp circ HM lcirc rcirc →
      ((∀ k l i j f g, HO k f → HO l g → i ≤ k → j ≤ l →
          HO (k + l) (circ i f g) ∧ i + j ≤ k + l) ∧
       (∀ k l i j r f g h, HO k f → HO l g → i ≤ k → j ≤ l →
          (circ (i + j) (circ i f g) h, (i + j) + r) =
          (circ i f (circ j g h), i + (j + r))) ∧
       (∀ i f, (circ 0 idOp f, 0 + i) = (f, i)) ∧
       (∀ k i f, HO k f → i ≤ k → (circ i f idOp, i + 0) = (f, i))) ∧
      ((∀ k l i j r f g x, HO k f → HO l g → i ≤ k → j ≤ l →
          (lcirc (i + j) (circ i f g) x, (i + j) + r) =
          (lcirc i f (lcirc j g x), i + (j + r))) ∧
       (∀ k l i j r f x g, HO k f → HM l x → i ≤ k → j ≤ l →
          (rcirc (i + j) (lcirc i f x) g, (i + j) + r) =
          (lcirc i f (rcirc j x g), i + (j + r))) ∧
       (∀ k l i j r x g h, HM k x → HO l g → i ≤ k → j ≤ l →
          (rcirc (i + j) (rcirc i x g) h, (i + j) + r) =
          (rcirc i x (circ j g h), i + (j + r))) ∧
       (∀ i x, (lcirc 0 idOp x, 0 + i) = (x, i)) ∧
       (∀ k i x, HM k x → i ≤ k → (rcirc i x idOp, i + 0) = (x, i))) ∧
      (∀ D : O → M, IsOperadDerivation HO HM circ lcirc rcirc D → D idOp = 0) ∧
      ((∀ μ : Nat → O → O → M,
          IsOperad2Cocycle HO HM circ lcirc rcirc μ →
          ∀ k l m i j f g h, HO k f → HO l g → HO m h → i ≤ k → j ≤ l →
            lcirc i f (μ j g h) + -(μ (i + j) (circ i f g) h) +
            μ i f (circ j g h) + -(rcirc (i + j) (μ i f g) h) = 0) ∧
       (∀ η : O → M, (∀ k f, HO k f → HM k (η f)) →
          IsOperad2Cocycle HO HM circ lcirc rcirc (operadCoboundary circ lcirc rcirc η)) ∧
       (∀ η : O → M, (∀ k f, HO k f → HM k (η f)) →
          ((∀ k l i f g, HO k f → HO l g → i ≤ k →
              operadCoboundary circ lcirc rcirc η i f g = 0) ↔
            IsOperadDerivation HO HM circ lcirc rcirc η))) := by
  intro O M _ _ HO idOp circ HM lcirc rcirc hOp hBim
  rcases hOp with ⟨_, hidOp, _, _, hO_grad, hO_assoc, hO_lunit, hO_runit⟩
  rcases hBim with ⟨hHM_sub, _, hlcirc_addR, hrcirc_addL, _, hl_grad, hr_grad,
    hl_assoc, hmid_assoc, hr_assoc, hl_unit, hr_unit⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Infinitesimal composition monoid A(O).
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k l i j f g hf hg hi hj
      exact ⟨hO_grad k l i f g hf hg hi, Nat.add_le_add hi hj⟩
    · intro k l i j r f g h hf hg hi hj
      rw [hO_assoc k l i j f g h hf hg hi hj, Nat.add_assoc]
    · intro i f
      rw [hO_lunit f, Nat.zero_add]
    · intro k i f hf hi
      rw [hO_runit k i f hf hi, Nat.add_zero]
  · -- Part 2: Induced (A(O), A(O))-bimodule on marked elements of M.
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k l i j r f g x hf hg hi hj
      rw [hl_assoc k l i j f g x hf hg hi hj, Nat.add_assoc]
    · intro k l i j r f x g hf hx hi hj
      rw [hmid_assoc k l i j f x g hf hx hi hj, Nat.add_assoc]
    · intro k l i j r x g h hx hg hi hj
      rw [hr_assoc k l i j x g h hx hg hi hj, Nat.add_assoc]
    · intro i x
      rw [hl_unit x, Nat.zero_add]
    · intro k i x hx hi
      rw [hr_unit k i x hx hi, Nat.add_zero]
  · -- Part 3: Operadic derivations vanish on idOp.
    intro D ⟨hD_grad, hD_der⟩
    have h1 : D (circ 0 idOp idOp) = rcirc 0 (D idOp) idOp + lcirc 0 idOp (D idOp) :=
      hD_der 0 0 0 idOp idOp hidOp hidOp (Nat.le_refl 0)
    rw [hO_lunit idOp, hr_unit 0 0 (D idOp) (hD_grad 0 idOp hidOp) (Nat.le_refl 0),
      hl_unit (D idOp)] at h1
    exact add_self_eq_self_imp_zero h1
  · -- Part 4: Hochschild 2-cocycle identity, δ_op² = 0, and ker(δ_op) = Der(O, M).
    refine ⟨?_, ?_, ?_⟩
    · intro μ hμ k l m i j f g h hf hg hh hi hj
      exact eq_add_of_alt_zero (hμ.2 k l m i j f g h hf hg hh hi hj)
    · intro η hη_grad
      refine ⟨?_, ?_⟩
      · intro k l i f g hf hg hi
        have h1 : HM (k + l) (lcirc i f (η g)) := hl_grad k l i f (η g) hf (hη_grad l g hg) hi
        have h2 : HM (k + l) (-(η (circ i f g))) :=
          (hHM_sub (k + l)).2.2 _ (hη_grad (k + l) (circ i f g) (hO_grad k l i f g hf hg hi))
        have h3 : HM (k + l) (rcirc i (η f) g) := hr_grad k l i (η f) g (hη_grad k f hf) hg hi
        exact (hHM_sub (k + l)).2.1 _ _ ((hHM_sub (k + l)).2.1 _ _ h1 h2) h3
      · intro k l m i j f g h hf hg _ hi hj
        dsimp only [operadCoboundary]
        rw [hrcirc_addL, hrcirc_addL,
          hom_neg (f := fun x => rcirc (i + j) x h) (fun x1 x2 => hrcirc_addL (i + j) x1 x2 h)]
        rw [hlcirc_addR, hlcirc_addR,
          hom_neg (f := fun x => lcirc i f x) (fun x1 x2 => hlcirc_addR i f x1 x2)]
        rw [six_term_cancel, six_term_cancel_rhs]
        rw [hl_assoc k l i j f g (η h) hf hg hi hj]
        rw [hO_assoc k l i j f g h hf hg hi hj]
        rw [hmid_assoc k l i j f (η g) h hf (hη_grad l g hg) hi hj]
        rw [hr_assoc k l i j (η f) g h (hη_grad k f hf) hg hi hj]
    · intro η hη_grad
      constructor
      · intro h0
        refine ⟨hη_grad, ?_⟩
        intro k l i f g hf hg hi
        exact (coboundary_zero_iff (lcirc i f (η g)) (η (circ i f g)) (rcirc i (η f) g)).mp
          (h0 k l i f g hf hg hi)
      · intro hDer k l i f g hf hg hi
        exact (coboundary_zero_iff (lcirc i f (η g)) (η (circ i f g)) (rcirc i (η f) g)).mpr
          (hDer.2 k l i f g hf hg hi)

end OMA.P_mo_389731

theorem OMA.solution : type_of% @OMA.S_mo_389731.main :=
  OMA.P_mo_389731.main_proof
