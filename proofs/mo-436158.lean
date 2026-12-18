import OMAStatements.S_mo_436158

open OMA.S_mo_436158

/-!
# Proof of MathOverflow 436158

We prove all four parts of the theorem constructively (`[propext, Quot.sound]`):
1. Connes's SBI long exact sequence for every mixed complex `M`.
2. Positive recovery: every quasi-isomorphism `φ : MixedMor M N` induces bijections
   `mapHC φ n : HC M n → HC N n` for all `n : Nat`, via the 5-lemma and strong induction.
3. Failure of naive base-change: `HC (trivialMixed R) (2 * k) ≃ R` while
   `HH (trivialMixed R) (2 * (k + 1))` is trivial.
4. Non-recoverability from Frobenius equalizers `AlgTC`: an explicit cyclotomic pair
   `(M1, φ1)` and `(M2, φ2)` with `AlgTC M1 φ1 n ≃ AlgTC M2 φ2 n` for all `n`,
   while `HC M1 1` is trivial and `HC M2 1` is nontrivial.
-/

/-! ## Section 1: Basic Abelian Group & Quotient Exactness Lemmas -/

private theorem ab_add_right_neg (G : AbGrp) (a : G.carrier) :
    G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rw [G.add_zero] at h
  exact h

private theorem ab_neg_unique (G : AbGrp) (a b : G.carrier) (h : G.add a b = G.zero) :
    b = G.neg a := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at h1
  exact h1

private theorem ab_neg_neg (G : AbGrp) (a : G.carrier) : G.neg (G.neg a) = a :=
  (ab_neg_unique G (G.neg a) a (G.add_left_neg a)).symm

private theorem ab_neg_add (G : AbGrp) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply (ab_neg_unique G (G.add a b) (G.add (G.neg a) (G.neg b)) _).symm
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc (G.neg a),
      ab_add_right_neg, G.add_zero, ab_add_right_neg]

private theorem ab_sub_symm (G : AbGrp) (a b x : G.carrier)
    (h : G.add a (G.neg b) = x) : G.add b (G.neg a) = G.neg x := by
  rw [← h, ab_neg_add, ab_neg_neg, G.add_comm]

private theorem ab_sub_trans (G : AbGrp) (a b c x y : G.carrier)
    (h1 : G.add a (G.neg b) = x) (h2 : G.add b (G.neg c) = y) :
    G.add a (G.neg c) = G.add x y := by
  rw [← h1, ← h2, G.add_assoc, ← G.add_assoc (G.neg b), G.add_left_neg, G.zero_add]

private theorem ab_eq_of_sub_eq_zero (G : AbGrp) (a b : G.carrier)
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 := congrArg (fun z => G.add z b) h
  rw [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] at h1
  exact h1

private theorem ab_sub_zero (G : AbGrp) (a : G.carrier) :
    G.add a (G.neg G.zero) = a := by
  rw [ab_neg_zero, G.add_zero]

private theorem ab_sub_add_cancel (G : AbGrp) (a b c d : G.carrier) :
    G.add (G.add a b) (G.neg (G.add c d)) =
      G.add (G.add a (G.neg c)) (G.add b (G.neg d)) := by
  rw [ab_neg_add, G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg c),
      G.add_assoc (G.neg c), ← G.add_assoc]

private theorem quot_exact {α : Type} {r : α → α → Prop}
    (hrefl : ∀ a, r a a) (hsymm : ∀ a b, r a b → r b a)
    (htrans : ∀ a b c, r a b → r b c → r a c)
    {u v : α} (h : Quot.mk r u = Quot.mk r v) : r u v := by
  let f : Quot r → Prop :=
    Quot.lift (fun w => r u w)
      (fun a b hab => propext ⟨fun hua => htrans u a b hua hab,
        fun hub => htrans u b a hub (hsymm a b hab)⟩)
  exact (congrArg f h).mp (hrefl u)

private theorem hhRel_exact {M : MixedComplex} {n : Nat} {u v : HHCycle M n}
    (h : Quot.mk (HHRel M n) u = Quot.mk (HHRel M n) v) : HHRel M n u v :=
  quot_exact
    (fun a => ⟨(M.obj (n + 1)).zero, by rw [ab_add_right_neg, (M.d n).map_zero]⟩)
    (fun a b ⟨y, hy⟩ => ⟨(M.obj (n + 1)).neg y, by
      rw [(M.d n).map_neg]
      exact ab_sub_symm (M.obj n) (hhVal a) (hhVal b) ((M.d n).toFun y) hy⟩)
    (fun a b c ⟨y1, hy1⟩ ⟨y2, hy2⟩ => ⟨(M.obj (n + 1)).add y1 y2, by
      rw [(M.d n).map_add]
      exact ab_sub_trans (M.obj n) (hhVal a) (hhVal b) (hhVal c)
        ((M.d n).toFun y1) ((M.d n).toFun y2) hy1 hy2⟩)
    h

private theorem hcRel_exact {M : MixedComplex} {n : Nat} {u v : HCCycle M n}
    (h : Quot.mk (HCRel M n) u = Quot.mk (HCRel M n) v) : HCRel M n u v :=
  quot_exact
    (fun a => ⟨(ccGrp M (n + 1)).zero, by rw [ab_add_right_neg, (ccDHom M n).map_zero]⟩)
    (fun a b ⟨y, hy⟩ => ⟨(ccGrp M (n + 1)).neg y, by
      rw [(ccDHom M n).map_neg]
      exact ab_sub_symm (ccGrp M n) (hcVal a) (hcVal b) ((ccDHom M n).toFun y) hy⟩)
    (fun a b c ⟨y1, hy1⟩ ⟨y2, hy2⟩ => ⟨(ccGrp M (n + 1)).add y1 y2, by
      rw [(ccDHom M n).map_add]
      exact ab_sub_trans (ccGrp M n) (hcVal a) (hcVal b) (hcVal c)
        ((ccDHom M n).toFun y1) ((ccDHom M n).toFun y2) hy1 hy2⟩)
    h

private theorem hhVal_zero (M : MixedComplex) (n : Nat) :
    hhVal (hhZeroCycle M n) = (M.obj n).zero := by
  cases n with
  | zero => rfl
  | succ _ => rfl

private theorem hcVal_zero (M : MixedComplex) (n : Nat) :
    hcVal (hcZeroCycle M n) = (ccGrp M n).zero := by
  cases n with
  | zero => rfl
  | succ _ => rfl

private theorem hh_eq_zero_iff (M : MixedComplex) (n : Nat) (u : HHCycle M n) :
    Quot.mk (HHRel M n) u = hhZero M n ↔
      ∃ y : (M.obj (n + 1)).carrier, hhVal u = (M.d n).toFun y := by
  constructor
  · intro h
    rcases hhRel_exact h with ⟨y, hy⟩
    rw [hhVal_zero, ab_sub_zero] at hy
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact Quot.sound ⟨y, by rw [hhVal_zero, ab_sub_zero]; exact hy⟩

private theorem hc_eq_zero_iff (M : MixedComplex) (n : Nat) (u : HCCycle M n) :
    Quot.mk (HCRel M n) u = hcZero M n ↔
      ∃ y : (ccGrp M (n + 1)).carrier, hcVal u = (ccDHom M n).toFun y := by
  constructor
  · intro h
    rcases hcRel_exact h with ⟨y, hy⟩
    rw [hcVal_zero, ab_sub_zero] at hy
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact Quot.sound ⟨y, by rw [hcVal_zero, ab_sub_zero]; exact hy⟩

/-! ## Section 2: Part 1 — Connes SBI Long Exact Sequence -/

private theorem sbi_I0_bij (M : MixedComplex) : IsBijective (mapI M 0) := by
  constructor
  · intro x y h
    induction x using Quot.ind with
    | _ u =>
      induction y using Quot.ind with
      | _ v =>
        exact Quot.sound (hcRel_exact h)
  · intro y
    induction y using Quot.ind with
    | _ u =>
      exact ⟨Quot.mk (HHRel M 0) u, rfl⟩

private theorem sbi_I1_surj (M : MixedComplex) :
    ∀ y : HC M 1, ∃ x : HH M 1, mapI M 1 x = y := by
  intro y
  induction y using Quot.ind with
  | _ u =>
    exact ⟨Quot.mk (HHRel M 1) u, rfl⟩

private theorem sbi_exact_S_I (M : MixedComplex) (n : Nat) (y : HC M (n + 2)) :
    mapS M n y = hcZero M n ↔ ∃ x : HH M (n + 2), mapI M (n + 2) x = y := by
  induction y using Quot.ind with
  | _ u =>
    constructor
    · intro hS
      rcases (hc_eq_zero_iff M n (mapSCycle M n u)).mp hS with ⟨w, hw⟩
      let bTerm : (M.obj (n + 2)).carrier :=
        (M.B (n + 1)).toFun ((ccHeadHom M (n + 1)).toFun w)
      let x1 : (M.obj (n + 2)).carrier :=
        (M.obj (n + 2)).add u.1.1 ((M.obj (n + 2)).neg bTerm)
      have hdx1 : (M.d (n + 1)).toFun x1 = (M.obj (n + 1)).zero := by
        have hu1 : (M.obj (n + 1)).add ((M.d (n + 1)).toFun u.1.1)
            ((M.B n).toFun ((ccHeadHom M n).toFun u.1.2)) = (M.obj (n + 1)).zero := by
          cases n with
          | zero => exact u.2
          | succ _ => exact congrArg Prod.fst u.2
        have hBu2 : (M.B n).toFun ((ccHeadHom M n).toFun u.1.2) =
            (M.B n).toFun ((M.d n).toFun ((ccHeadHom M (n + 1)).toFun w)) := by
          cases n with
          | zero =>
            have hw0 : u.1.2 = (M.d 0).toFun w := hw
            exact congrArg (M.B 0).toFun hw0
          | succ m =>
            cases m with
            | zero =>
              let w1 : (M.obj 2).carrier := w.1
              let w2 : (M.obj 0).carrier := w.2
              have hw1 : u.1.2 = (M.obj 1).add ((M.d 1).toFun w1) ((M.B 0).toFun w2) := hw
              have hBsq : (M.B 1).toFun ((M.B 0).toFun w2) = (M.obj 2).zero := M.B_sq 0 w2
              change (M.B 1).toFun u.1.2 = (M.B 1).toFun ((M.d 1).toFun w1)
              rw [hw1, (M.B 1).map_add, hBsq, (M.obj 2).add_zero]
            | succ k =>
              have hw2 : (ccHeadHom M (k + 2)).toFun u.1.2 =
                  (M.obj (k + 2)).add ((M.d (k + 2)).toFun w.1)
                    ((M.B (k + 1)).toFun ((ccHeadHom M (k + 1)).toFun w.2)) :=
                congrArg Prod.fst hw
              change (M.B (k + 2)).toFun ((ccHeadHom M (k + 2)).toFun u.1.2) =
                (M.B (k + 2)).toFun ((M.d (k + 2)).toFun w.1)
              rw [hw2, (M.B (k + 2)).map_add, M.B_sq (k + 1), (M.obj (k + 3)).add_zero]
        have hd1 : (M.d (n + 1)).toFun u.1.1 =
            (M.obj (n + 1)).neg ((M.B n).toFun ((M.d n).toFun ((ccHeadHom M (n + 1)).toFun w))) := by
          rw [hBu2, (M.obj (n + 1)).add_comm] at hu1
          exact ab_neg_unique (M.obj (n + 1)) _ _ hu1
        have hdB : (M.d (n + 1)).toFun bTerm =
            (M.obj (n + 1)).neg ((M.B n).toFun ((M.d n).toFun ((ccHeadHom M (n + 1)).toFun w))) := by
          have h := M.dB_Bd n ((ccHeadHom M (n + 1)).toFun w)
          rw [(M.obj (n + 1)).add_comm] at h
          exact ab_neg_unique (M.obj (n + 1)) _ _ h
        change (M.d (n + 1)).toFun ((M.obj (n + 2)).add u.1.1 ((M.obj (n + 2)).neg bTerm)) =
          (M.obj (n + 1)).zero
        rw [(M.d (n + 1)).map_add, (M.d (n + 1)).map_neg, hd1, hdB, ab_add_right_neg]
      refine ⟨Quot.mk (HHRel M (n + 2)) ⟨x1, hdx1⟩, ?_⟩
      refine Quot.sound ⟨((M.obj (n + 3)).zero, (ccGrp M (n + 1)).neg w), ?_⟩
      apply Prod.ext
      · change (M.obj (n + 2)).add x1 ((M.obj (n + 2)).neg u.1.1) =
          (M.obj (n + 2)).add ((M.d (n + 2)).toFun (M.obj (n + 3)).zero)
            ((M.B (n + 1)).toFun ((ccHeadHom M (n + 1)).toFun ((ccGrp M (n + 1)).neg w)))
        rw [(M.d (n + 2)).map_zero, (M.obj (n + 2)).zero_add,
            (ccHeadHom M (n + 1)).map_neg, (M.B (n + 1)).map_neg]
        show (M.obj (n + 2)).add ((M.obj (n + 2)).add u.1.1 ((M.obj (n + 2)).neg bTerm))
            ((M.obj (n + 2)).neg u.1.1) = (M.obj (n + 2)).neg bTerm
        rw [(M.obj (n + 2)).add_comm u.1.1, (M.obj (n + 2)).add_assoc,
            ab_add_right_neg, (M.obj (n + 2)).add_zero]
      · have hwu : u.1.2 = (ccDHom M n).toFun w := by
          cases n with
          | zero => exact hw
          | succ _ => exact hw
        change (ccGrp M n).add (ccGrp M n).zero ((ccGrp M n).neg u.1.2) =
          (ccDHom M n).toFun ((ccGrp M (n + 1)).neg w)
        rw [(ccGrp M n).zero_add, (ccDHom M n).map_neg, hwu]
    · rintro ⟨x, hx⟩
      rw [← hx]
      induction x using Quot.ind with
      | _ v =>
        cases n with
        | zero => rfl
        | succ k =>
          change Quot.mk (HCRel M (k + 1)) ⟨(ccGrp M (k + 1)).zero, _⟩ =
            Quot.mk (HCRel M (k + 1)) ⟨(ccGrp M (k + 1)).zero, _⟩
          rfl

private theorem sbi_exact_B_S (M : MixedComplex) (n : Nat) (z : HC M n) :
    mapB M n z = hhZero M (n + 1) ↔ ∃ y : HC M (n + 2), mapS M n y = z := by
  induction z using Quot.ind with
  | _ u =>
    constructor
    · intro hB
      rcases (hh_eq_zero_iff M (n + 1) (mapBCycle M n u)).mp hB with ⟨w, hw⟩
      have hw' : (M.B n).toFun ((ccHeadHom M n).toFun (hcVal u)) = (M.d (n + 1)).toFun w := by
        cases n with
        | zero => exact hw
        | succ m =>
          cases m with
          | zero => exact hw
          | succ _ => exact hw
      have hyc : (ccDHom M (n + 1)).toFun ((M.obj (n + 2)).neg w, hcVal u) =
          (ccGrp M (n + 1)).zero := by
        cases n with
        | zero =>
          have hw0 : (M.B 0).toFun u = (M.d 1).toFun w := hw'
          change (M.obj 1).add ((M.d 1).toFun ((M.obj 2).neg w)) ((M.B 0).toFun u) = (M.obj 1).zero
          rw [(M.d 1).map_neg, hw0, (M.obj 1).add_left_neg]
        | succ m =>
          have hwm : (M.B (m + 1)).toFun ((ccHeadHom M (m + 1)).toFun u.1) =
              (M.d (m + 2)).toFun w := hw'
          apply Prod.ext
          · change (M.obj (m + 2)).add ((M.d (m + 2)).toFun ((M.obj (m + 3)).neg w))
                ((M.B (m + 1)).toFun ((ccHeadHom M (m + 1)).toFun u.1)) = (M.obj (m + 2)).zero
            rw [(M.d (m + 2)).map_neg, hwm, (M.obj (m + 2)).add_left_neg]
          · exact u.2
      refine ⟨Quot.mk (HCRel M (n + 2)) ⟨((M.obj (n + 2)).neg w, hcVal u), hyc⟩, ?_⟩
      cases n with
      | zero => rfl
      | succ _ => rfl
    · rintro ⟨y, hy⟩
      rw [← hy]
      induction y using Quot.ind with
      | _ v =>
        refine (hh_eq_zero_iff M (n + 1) (mapBCycle M n (mapSCycle M n v))).mpr ?_
        refine ⟨(M.obj (n + 2)).neg v.1.1, ?_⟩
        have hv : (M.obj (n + 1)).add ((M.d (n + 1)).toFun v.1.1)
            ((M.B n).toFun ((ccHeadHom M n).toFun v.1.2)) = (M.obj (n + 1)).zero := by
          cases n with
          | zero => exact v.2
          | succ _ => exact congrArg Prod.fst v.2
        have hval : hhVal (mapBCycle M n (mapSCycle M n v)) =
            (M.B n).toFun ((ccHeadHom M n).toFun v.1.2) := by
          cases n with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => rfl
            | succ _ => rfl
        rw [hval, (M.d (n + 1)).map_neg]
        exact ab_neg_unique (M.obj (n + 1)) _ _ hv

private theorem sbi_exact_I_B (M : MixedComplex) (n : Nat) (x : HH M (n + 1)) :
    mapI M (n + 1) x = hcZero M (n + 1) ↔ ∃ z : HC M n, mapB M n z = x := by
  induction x using Quot.ind with
  | _ u =>
    constructor
    · intro hI
      rcases (hc_eq_zero_iff M (n + 1) (mapICycle M (n + 1) u)).mp hI with ⟨y, hy⟩
      cases n with
      | zero =>
        refine ⟨Quot.mk (HCRel M 0) y.2, Quot.sound ⟨(M.obj 2).neg y.1, ?_⟩⟩
        have hy0 : u.1 = (M.obj 1).add ((M.d 1).toFun y.1) ((M.B 0).toFun y.2) := hy
        change (M.obj 1).add ((M.B 0).toFun y.2) ((M.obj 1).neg u.1) =
          (M.d 1).toFun ((M.obj 2).neg y.1)
        rw [hy0, ab_neg_add, (M.obj 1).add_comm ((M.obj 1).neg ((M.d 1).toFun y.1)),
            ← (M.obj 1).add_assoc, ab_add_right_neg, (M.obj 1).zero_add, (M.d 1).map_neg]
      | succ k =>
        have hy1 : u.1 = (M.obj (k + 2)).add ((M.d (k + 2)).toFun y.1)
            ((M.B (k + 1)).toFun ((ccHeadHom M (k + 1)).toFun y.2)) :=
          congrArg Prod.fst hy
        have hy2 : (ccDHom M k).toFun y.2 = (ccGrp M k).zero :=
          (congrArg Prod.snd hy).symm
        let zc : HCCycle M (k + 1) := ⟨y.2, hy2⟩
        refine ⟨Quot.mk (HCRel M (k + 1)) zc, Quot.sound ⟨(M.obj (k + 3)).neg y.1, ?_⟩⟩
        have hBval : hhVal (mapBCycle M (k + 1) zc) =
            (M.B (k + 1)).toFun ((ccHeadHom M (k + 1)).toFun y.2) := by
          cases k with
          | zero => rfl
          | succ _ => rfl
        change (M.obj (k + 2)).add (hhVal (mapBCycle M (k + 1) zc)) ((M.obj (k + 2)).neg u.1) =
          (M.d (k + 2)).toFun ((M.obj (k + 3)).neg y.1)
        rw [hBval, hy1, ab_neg_add, (M.obj (k + 2)).add_comm ((M.obj (k + 2)).neg ((M.d (k + 2)).toFun y.1)),
            ← (M.obj (k + 2)).add_assoc, ab_add_right_neg, (M.obj (k + 2)).zero_add,
            (M.d (k + 2)).map_neg]
    · rintro ⟨z, hz⟩
      rw [← hz]
      induction z using Quot.ind with
      | _ v =>
        refine (hc_eq_zero_iff M (n + 1) (mapICycle M (n + 1) (mapBCycle M n v))).mpr ?_
        refine ⟨((M.obj (n + 2)).zero, hcVal v), ?_⟩
        cases n with
        | zero =>
          change (M.B 0).toFun v = (M.obj 1).add ((M.d 1).toFun (M.obj 2).zero) ((M.B 0).toFun v)
          rw [(M.d 1).map_zero, (M.obj 1).zero_add]
        | succ k =>
          apply Prod.ext
          · have hBval : hhVal (mapBCycle M (k + 1) v) =
                (M.B (k + 1)).toFun ((ccHeadHom M (k + 1)).toFun v.1) := by
              cases k with
              | zero => rfl
              | succ _ => rfl
            change hhVal (mapBCycle M (k + 1) v) =
              (M.obj (k + 2)).add ((M.d (k + 2)).toFun (M.obj (k + 3)).zero)
                ((M.B (k + 1)).toFun ((ccHeadHom M (k + 1)).toFun v.1))
            rw [hBval, (M.d (k + 2)).map_zero, (M.obj (k + 2)).zero_add]
          · exact v.2.symm

/-! ## Section 3: Part 2 — Group Structure on HC, Naturality, and 5-Lemma Recovery -/

private def hcAddCycle (M : MixedComplex) : (n : Nat) → HCCycle M n → HCCycle M n → HCCycle M n
  | 0, u, v => (ccGrp M 0).add u v
  | n + 1, u, v => ⟨(ccGrp M (n + 1)).add u.1 v.1, by
      rw [(ccDHom M n).map_add, u.2, v.2, (ccGrp M n).zero_add]⟩

private def hcNegCycle (M : MixedComplex) : (n : Nat) → HCCycle M n → HCCycle M n
  | 0, u => (ccGrp M 0).neg u
  | n + 1, u => ⟨(ccGrp M (n + 1)).neg u.1, by
      rw [(ccDHom M n).map_neg, u.2, ab_neg_zero]⟩

private theorem hcVal_add (M : MixedComplex) (n : Nat) (u v : HCCycle M n) :
    hcVal (hcAddCycle M n u v) = (ccGrp M n).add (hcVal u) (hcVal v) := by
  cases n with
  | zero => rfl
  | succ _ => rfl

private theorem hcVal_neg (M : MixedComplex) (n : Nat) (u : HCCycle M n) :
    hcVal (hcNegCycle M n u) = (ccGrp M n).neg (hcVal u) := by
  cases n with
  | zero => rfl
  | succ _ => rfl

private def hcAdd (M : MixedComplex) (n : Nat) : HC M n → HC M n → HC M n :=
  Quot.lift
    (fun u => Quot.lift (fun v => Quot.mk (HCRel M n) (hcAddCycle M n u v))
      (fun v1 v2 ⟨y, hy⟩ => Quot.sound ⟨y, by
        rw [hcVal_add, hcVal_add, ab_sub_add_cancel, ab_add_right_neg, (ccGrp M n).zero_add]
        exact hy⟩))
    (fun u1 u2 ⟨y, hy⟩ => funext fun w => by
      induction w using Quot.ind with
      | _ v =>
        exact Quot.sound ⟨y, by
          rw [hcVal_add, hcVal_add, ab_sub_add_cancel, ab_add_right_neg, (ccGrp M n).add_zero]
          exact hy⟩)

private def hcNeg (M : MixedComplex) (n : Nat) : HC M n → HC M n :=
  Quot.lift (fun u => Quot.mk (HCRel M n) (hcNegCycle M n u))
    (fun u1 u2 ⟨y, hy⟩ => Quot.sound ⟨(ccGrp M (n + 1)).neg y, by
      rw [hcVal_neg, hcVal_neg, ← ab_neg_add, hy, (ccDHom M n).map_neg]⟩)

private theorem hc_add_sub_cancel (M : MixedComplex) (n : Nat) (x y : HC M n) :
    hcAdd M n y (hcAdd M n x (hcNeg M n y)) = x := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      refine Quot.sound ⟨(ccGrp M (n + 1)).zero, ?_⟩
      rw [hcVal_add, hcVal_add, hcVal_neg, (ccGrp M n).add_comm (hcVal u),
          ← (ccGrp M n).add_assoc, ab_add_right_neg, (ccGrp M n).zero_add,
          ab_add_right_neg, (ccDHom M n).map_zero]

private theorem hc_sub_eq_zero_iff (M : MixedComplex) (n : Nat) (x y : HC M n) :
    hcAdd M n x (hcNeg M n y) = hcZero M n ↔ x = y := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      constructor
      · intro h
        rcases (hc_eq_zero_iff M n (hcAddCycle M n u (hcNegCycle M n v))).mp h with ⟨w, hw⟩
        rw [hcVal_add, hcVal_neg] at hw
        exact Quot.sound ⟨w, hw⟩
      · intro h
        rcases hcRel_exact h with ⟨w, hw⟩
        exact (hc_eq_zero_iff M n (hcAddCycle M n u (hcNegCycle M n v))).mpr
          ⟨w, by rw [hcVal_add, hcVal_neg]; exact hw⟩

private theorem mapHC_map_zero {M N : MixedComplex} (φ : MixedMor M N) (n : Nat) :
    mapHC φ n (hcZero M n) = hcZero N n := by
  refine (hc_eq_zero_iff N n (mapHCCycle φ n (hcZeroCycle M n))).mpr ⟨(ccGrp N (n + 1)).zero, ?_⟩
  cases n with
  | zero => rw [(ccDHom N 0).map_zero]; exact (φ.f 0).map_zero
  | succ k => rw [(ccDHom N (k + 1)).map_zero]; exact ((mapCCMor φ).f (k + 1)).map_zero

private theorem mapHC_map_add {M N : MixedComplex} (φ : MixedMor M N) (n : Nat)
    (x y : HC M n) : mapHC φ n (hcAdd M n x y) = hcAdd N n (mapHC φ n x) (mapHC φ n y) := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      refine Quot.sound ⟨(ccGrp N (n + 1)).zero, ?_⟩
      have hval : ∀ (c : HCCycle M n), hcVal (mapHCCycle φ n c) = ((mapCCMor φ).f n).toFun (hcVal c) := by
        intro c
        cases n with
        | zero => rfl
        | succ _ => rfl
      rw [hval, hcVal_add, hcVal_add, hval, hval, ((mapCCMor φ).f n).map_add,
          ab_add_right_neg, (ccDHom N n).map_zero]

private theorem mapHC_map_neg {M N : MixedComplex} (φ : MixedMor M N) (n : Nat) (x : HC M n) :
    mapHC φ n (hcNeg M n x) = hcNeg N n (mapHC φ n x) := by
  induction x using Quot.ind with
  | _ u =>
    refine Quot.sound ⟨(ccGrp N (n + 1)).zero, ?_⟩
    have hval : ∀ (c : HCCycle M n), hcVal (mapHCCycle φ n c) = ((mapCCMor φ).f n).toFun (hcVal c) := by
      intro c
      cases n with
      | zero => rfl
      | succ _ => rfl
    rw [hval, hcVal_neg, hcVal_neg, hval, ((mapCCMor φ).f n).map_neg,
        ab_add_right_neg, (ccDHom N n).map_zero]

private theorem mapHH_map_zero {M N : MixedComplex} (φ : MixedMor M N) (n : Nat) :
    mapHH φ n (hhZero M n) = hhZero N n := by
  refine (hh_eq_zero_iff N n (mapHHCycle φ n (hhZeroCycle M n))).mpr ⟨(N.obj (n + 1)).zero, ?_⟩
  cases n with
  | zero => rw [(N.d 0).map_zero]; exact (φ.f 0).map_zero
  | succ k => rw [(N.d (k + 1)).map_zero]; exact (φ.f (k + 1)).map_zero

private theorem mapS_map_add (M : MixedComplex) (n : Nat) (x y : HC M (n + 2)) :
    mapS M n (hcAdd M (n + 2) x y) = hcAdd M n (mapS M n x) (mapS M n y) := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      refine Quot.sound ⟨(ccGrp M (n + 1)).zero, ?_⟩
      cases n with
      | zero =>
        change (M.obj 0).add ((M.obj 0).add u.1.2 v.1.2) ((M.obj 0).neg ((M.obj 0).add u.1.2 v.1.2)) =
          (M.d 0).toFun (M.obj 1).zero
        rw [ab_add_right_neg, (M.d 0).map_zero]
      | succ k =>
        change (ccGrp M (k + 1)).add ((ccGrp M (k + 1)).add u.1.2 v.1.2)
            ((ccGrp M (k + 1)).neg ((ccGrp M (k + 1)).add u.1.2 v.1.2)) =
          (ccDHom M (k + 1)).toFun (ccGrp M (k + 2)).zero
        rw [ab_add_right_neg, (ccDHom M (k + 1)).map_zero]

private theorem mapS_map_neg (M : MixedComplex) (n : Nat) (x : HC M (n + 2)) :
    mapS M n (hcNeg M (n + 2) x) = hcNeg M n (mapS M n x) := by
  induction x using Quot.ind with
  | _ u =>
    refine Quot.sound ⟨(ccGrp M (n + 1)).zero, ?_⟩
    cases n with
    | zero =>
      change (M.obj 0).add ((M.obj 0).neg u.1.2) ((M.obj 0).neg ((M.obj 0).neg u.1.2)) =
        (M.d 0).toFun (M.obj 1).zero
      rw [ab_add_right_neg, (M.d 0).map_zero]
    | succ k =>
      change (ccGrp M (k + 1)).add ((ccGrp M (k + 1)).neg u.1.2)
          ((ccGrp M (k + 1)).neg ((ccGrp M (k + 1)).neg u.1.2)) =
        (ccDHom M (k + 1)).toFun (ccGrp M (k + 2)).zero
      rw [ab_add_right_neg, (ccDHom M (k + 1)).map_zero]

private theorem mapS_map_zero (M : MixedComplex) (n : Nat) :
    mapS M n (hcZero M (n + 2)) = hcZero M n := by
  cases n with
  | zero => rfl
  | succ _ => rfl

private theorem mapHC_comm_I {M N : MixedComplex} (φ : MixedMor M N) (n : Nat) (x : HH M n) :
    mapHC φ n (mapI M n x) = mapI N n (mapHH φ n x) := by
  induction x using Quot.ind with
  | _ u =>
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
        refine Quot.sound ⟨(ccGrp N (k + 3)).zero, ?_⟩
        apply Prod.ext
        · change (N.obj (k + 2)).add ((φ.f (k + 2)).toFun u.1)
              ((N.obj (k + 2)).neg ((φ.f (k + 2)).toFun u.1)) =
            (N.obj (k + 2)).add ((N.d (k + 2)).toFun (N.obj (k + 3)).zero)
              ((N.B (k + 1)).toFun ((ccHeadHom N (k + 1)).toFun (ccGrp N (k + 1)).zero))
          rw [ab_add_right_neg, (N.d (k + 2)).map_zero, (ccHeadHom N (k + 1)).map_zero,
              (N.B (k + 1)).map_zero, (N.obj (k + 2)).zero_add]
        · change (ccGrp N k).add ((mapCCHom φ k).toFun (ccGrp M k).zero)
              ((ccGrp N k).neg (ccGrp N k).zero) = (ccDHom N k).toFun (ccGrp N (k + 1)).zero
          rw [(mapCCHom φ k).map_zero, ab_sub_zero, (ccDHom N k).map_zero]

private theorem mapHC_comm_S {M N : MixedComplex} (φ : MixedMor M N) (n : Nat)
    (y : HC M (n + 2)) : mapHC φ n (mapS M n y) = mapS N n (mapHC φ (n + 2) y) := by
  induction y using Quot.ind with
  | _ u =>
    cases n with
    | zero => rfl
    | succ _ => rfl

private theorem mapHC_comm_B {M N : MixedComplex} (φ : MixedMor M N) (n : Nat) (z : HC M n) :
    mapHH φ (n + 1) (mapB M n z) = mapB N n (mapHC φ n z) := by
  induction z using Quot.ind with
  | _ u =>
    refine Quot.sound ⟨(N.obj (n + 2)).zero, ?_⟩
    have h1 : hhVal (mapHHCycle φ (n + 1) (mapBCycle M n u)) =
        (N.B n).toFun ((ccHeadHom N n).toFun (((mapCCMor φ).f n).toFun (hcVal u))) := by
      cases n with
      | zero => exact φ.comm_B 0 u
      | succ m =>
        cases m with
        | zero => exact φ.comm_B 1 u.1
        | succ k =>
          change (φ.f (k + 3)).toFun ((M.B (k + 2)).toFun u.1.1) =
            (N.B (k + 2)).toFun ((φ.f (k + 2)).toFun u.1.1)
          exact φ.comm_B (k + 2) u.1.1
    have h2 : hhVal (mapBCycle N n (mapHCCycle φ n u)) =
        (N.B n).toFun ((ccHeadHom N n).toFun (((mapCCMor φ).f n).toFun (hcVal u))) := by
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ _ => rfl
    rw [h1, h2, ab_add_right_neg, (N.d (n + 1)).map_zero]

private theorem mapHC_inj_of_ker {M N : MixedComplex} (φ : MixedMor M N) (n : Nat)
    (hker : ∀ x : HC M n, mapHC φ n x = hcZero N n → x = hcZero M n) :
    ∀ x y : HC M n, mapHC φ n x = mapHC φ n y → x = y := by
  intro x y hxy
  have h0 : mapHC φ n (hcAdd M n x (hcNeg M n y)) = hcZero N n := by
    rw [mapHC_map_add, mapHC_map_neg, hxy]
    exact (hc_sub_eq_zero_iff N n _ _).mpr rfl
  exact (hc_sub_eq_zero_iff M n x y).mp (hker _ h0)

private theorem quasiIso_mapHC_bij {M N : MixedComplex} (φ : MixedMor M N)
    (hq : IsQuasiIso φ) : ∀ n : Nat, IsBijective (mapHC φ n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rcases sbi_I0_bij M with ⟨hIM_inj, hIM_surj⟩
      rcases sbi_I0_bij N with ⟨hIN_inj, hIN_surj⟩
      rcases hq 0 with ⟨hHH_inj, hHH_surj⟩
      constructor
      · intro x y hxy
        rcases hIM_surj x with ⟨ux, rfl⟩
        rcases hIM_surj y with ⟨uy, rfl⟩
        rw [mapHC_comm_I, mapHC_comm_I] at hxy
        exact congrArg (mapI M 0) (hHH_inj ux uy (hIN_inj _ _ hxy))
      · intro y
        rcases hIN_surj y with ⟨uy, rfl⟩
        rcases hHH_surj uy with ⟨ux, rfl⟩
        exact ⟨mapI M 0 ux, mapHC_comm_I φ 0 ux⟩
    | succ m =>
      cases m with
      | zero =>
        rcases ih 0 (Nat.lt_succ_self 0) with ⟨_, hHC0_surj⟩
        rcases hq 1 with ⟨hHH1_inj, hHH1_surj⟩
        constructor
        · apply mapHC_inj_of_ker φ 1
          intro y hy
          rcases sbi_I1_surj M y with ⟨x, rfl⟩
          rw [mapHC_comm_I] at hy
          rcases (sbi_exact_I_B N 0 (mapHH φ 1 x)).mp hy with ⟨z', hz'⟩
          rcases hHC0_surj z' with ⟨z, rfl⟩
          rw [← mapHC_comm_B] at hz'
          have hBz : mapB M 0 z = x := hHH1_inj _ _ hz'
          exact (sbi_exact_I_B M 0 x).mpr ⟨z, hBz⟩
        · intro y'
          rcases sbi_I1_surj N y' with ⟨x', rfl⟩
          rcases hHH1_surj x' with ⟨x, rfl⟩
          exact ⟨mapI M 1 x, mapHC_comm_I φ 1 x⟩
      | succ k =>
        rcases ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1))) with
          ⟨hHCk_inj, hHCk_surj⟩
        rcases ih (k + 1) (Nat.lt_succ_self (k + 1)) with ⟨_, hHCk1_surj⟩
        rcases hq (k + 1) with ⟨hHHk1_inj, _⟩
        rcases hq (k + 2) with ⟨hHHk2_inj, hHHk2_surj⟩
        constructor
        · apply mapHC_inj_of_ker φ (k + 2)
          intro y hy
          have hSy0 : mapS M k y = hcZero M k := by
            apply hHCk_inj
            rw [mapHC_comm_S, hy, mapS_map_zero, mapHC_map_zero]
          rcases (sbi_exact_S_I M k y).mp hSy0 with ⟨x, rfl⟩
          rw [mapHC_comm_I] at hy
          rcases (sbi_exact_I_B N (k + 1) (mapHH φ (k + 2) x)).mp hy with ⟨z', hz'⟩
          rcases hHCk1_surj z' with ⟨z, rfl⟩
          rw [← mapHC_comm_B] at hz'
          have hBz : mapB M (k + 1) z = x := hHHk2_inj _ _ hz'
          exact (sbi_exact_I_B M (k + 1) x).mpr ⟨z, hBz⟩
        · intro y'
          rcases hHCk_surj (mapS N k y') with ⟨z, hz⟩
          have hBz : mapB M k z = hhZero M (k + 1) := by
            apply hHHk1_inj
            rw [mapHC_comm_B, hz, mapHH_map_zero]
            exact (sbi_exact_B_S N k (mapS N k y')).mpr ⟨y', rfl⟩
          rcases (sbi_exact_B_S M k z).mp hBz with ⟨y1, hy1⟩
          let d' : HC N (k + 2) := hcAdd N (k + 2) y' (hcNeg N (k + 2) (mapHC φ (k + 2) y1))
          have hSd' : mapS N k d' = hcZero N k := by
            show mapS N k (hcAdd N (k + 2) y' (hcNeg N (k + 2) (mapHC φ (k + 2) y1))) = hcZero N k
            rw [mapS_map_add, mapS_map_neg, ← mapHC_comm_S, hy1, hz]
            exact (hc_sub_eq_zero_iff N k _ _).mpr rfl
          rcases (sbi_exact_S_I N k d').mp hSd' with ⟨x', hx'⟩
          rcases hHHk2_surj x' with ⟨x, rfl⟩
          refine ⟨hcAdd M (k + 2) y1 (mapI M (k + 2) x), ?_⟩
          rw [mapHC_map_add, mapHC_comm_I, hx']
          exact hc_add_sub_cancel N (k + 2) y' (mapHC φ (k + 2) y1)

/-! ## Section 4: Part 3 — Failure of Naive Base-Change for `trivialMixed R` -/

private theorem bij_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : IsBijective f) (hg : IsBijective g) : IsBijective (fun x => g (f x)) := by
  constructor
  · intro x y h
    exact hf.1 x y (hg.1 _ _ h)
  · intro z
    rcases hg.2 z with ⟨y, rfl⟩
    rcases hf.2 y with ⟨x, rfl⟩
    exact ⟨x, rfl⟩

private theorem trivialMixed_hh_pos (R : AbGrp) (n : Nat) (x : HH (trivialMixed R) (n + 1)) :
    x = hhZero (trivialMixed R) (n + 1) := by
  induction x using Quot.ind with
  | _ u =>
    exact Quot.sound ⟨(), rfl⟩

private theorem trivialMixed_hc0_bij (R : AbGrp) :
    ∃ e : HC (trivialMixed R) 0 → R.carrier, IsBijective e := by
  let e : HC (trivialMixed R) 0 → R.carrier :=
    Quot.lift (fun u => u) (fun u v ⟨_, hy⟩ => ab_eq_of_sub_eq_zero R u v hy)
  refine ⟨e, ?_, ?_⟩
  · intro x y h
    induction x using Quot.ind with
    | _ u =>
      induction y using Quot.ind with
      | _ v =>
        have huv : u = v := h
        rw [huv]
  · intro r
    exact ⟨Quot.mk (HCRel (trivialMixed R) 0) r, rfl⟩

private theorem mapS_bij_of_zero_B_and_HH (M : MixedComplex) (n : Nat)
    (hHH : ∀ x : HH M (n + 2), x = hhZero M (n + 2))
    (hB : ∀ z : HC M n, mapB M n z = hhZero M (n + 1)) :
    IsBijective (mapS M n) := by
  constructor
  · intro x y hxy
    have hsub : mapS M n (hcAdd M (n + 2) x (hcNeg M (n + 2) y)) = hcZero M n := by
      rw [mapS_map_add, mapS_map_neg, hxy]
      exact (hc_sub_eq_zero_iff M n _ _).mpr rfl
    rcases (sbi_exact_S_I M n _).mp hsub with ⟨u, hu⟩
    rw [hHH u] at hu
    have hI0 : mapI M (n + 2) (hhZero M (n + 2)) = hcZero M (n + 2) := by
      refine (hc_eq_zero_iff M (n + 2) _).mpr ⟨(ccGrp M (n + 3)).zero, ?_⟩
      rw [(ccDHom M (n + 2)).map_zero]
      rfl
    rw [hI0] at hu
    exact (hc_sub_eq_zero_iff M (n + 2) x y).mp hu.symm
  · intro z
    exact (sbi_exact_B_S M n z).mp (hB z)

private theorem trivialMixed_hc_even_bij (R : AbGrp) :
    ∀ k : Nat, ∃ e : HC (trivialMixed R) (2 * k) → R.carrier, IsBijective e
  | 0 => trivialMixed_hc0_bij R
  | k + 1 => by
    rcases trivialMixed_hc_even_bij R k with ⟨ek, hek⟩
    have hS : IsBijective (mapS (trivialMixed R) (2 * k)) :=
      mapS_bij_of_zero_B_and_HH (trivialMixed R) (2 * k)
        (fun x => trivialMixed_hh_pos R (2 * k + 1) x)
        (fun z => trivialMixed_hh_pos R (2 * k) (mapB (trivialMixed R) (2 * k) z))
    exact ⟨fun x => ek (mapS (trivialMixed R) (2 * k) x), bij_comp hS hek⟩

/-! ## Section 5: Part 4 — Non-Recoverability from Frobenius-Equalizer `AlgTC` -/

private def intAbGrp : AbGrp where
  carrier := Int
  zero := (0 : Int)
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

private def negAbHom (G : AbGrp) : AbHom G G where
  toFun := G.neg
  map_zero := ab_neg_zero G
  map_add := ab_neg_add G
  map_neg := fun _ => rfl

private theorem int_neg_eq_self (a : Int) (h : Int.neg a = a) : a = (0 : Int) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

private def idMixedMor (M : MixedComplex) : MixedMor M M where
  f := fun n => idAbHom (M.obj n)
  comm_d := fun _ _ => rfl
  comm_B := fun _ _ => rfl

private theorem mapHC_id (M : MixedComplex) (n : Nat) (x : HC M n) :
    mapHC (idMixedMor M) n x = x := by
  induction x using Quot.ind with
  | _ u =>
    have hcc : ∀ (r : Nat) (c : (ccGrp M r).carrier),
        ((mapCCMor (idMixedMor M)).f r).toFun c = c := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ih =>
        intro c
        cases r with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ k =>
            exact Prod.ext rfl (ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1))) c.2)
    refine Quot.sound ⟨(ccGrp M (n + 1)).zero, ?_⟩
    have hval : hcVal (mapHCCycle (idMixedMor M) n u) = hcVal u := by
      cases n with
      | zero => rfl
      | succ k => exact hcc (k + 1) u.1
    rw [hval, ab_add_right_neg, (ccDHom M n).map_zero]

private def counterM2 : MixedComplex where
  obj := fun
    | 0 => intAbGrp
    | 1 => intAbGrp
    | _ + 2 => unitAbGrp
  d := fun _ => zeroAbHom _ _
  B := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl
  B_sq := fun _ _ => rfl
  dB_Bd := fun n _ => by
    cases n with
    | zero => rfl
    | succ _ => rfl
  dB_zero := fun _ => rfl

private def counterPhi2 : MixedMor counterM2 counterM2 where
  f := fun
    | 0 => idAbHom intAbGrp
    | 1 => negAbHom intAbGrp
    | _ + 2 => idAbHom unitAbGrp
  comm_d := fun n _ => by
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ _ => rfl
  comm_B := fun n _ => by
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ _ => rfl

private theorem counterM2_mapS_bij (n : Nat) : IsBijective (mapS counterM2 n) := by
  refine mapS_bij_of_zero_B_and_HH counterM2 n ?_ ?_
  · intro x
    induction x using Quot.ind with
    | _ _ =>
      exact Quot.sound ⟨(), rfl⟩
  · intro z
    induction z using Quot.ind with
    | _ u =>
      refine (hh_eq_zero_iff counterM2 (n + 1) (mapBCycle counterM2 n u)).mpr
        ⟨(counterM2.obj (n + 2)).zero, ?_⟩
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ _ => rfl

private def algTCStep {M : MixedComplex} (φ : MixedMor M M) (n : Nat) :
    AlgTC M φ (n + 2) → AlgTC M φ n :=
  fun x => ⟨mapS M n x.1, by rw [mapHC_comm_S, x.2]⟩

private theorem algTCStep_bij {M : MixedComplex} (φ : MixedMor M M) (n : Nat)
    (hS : IsBijective (mapS M n)) : IsBijective (algTCStep φ n) := by
  constructor
  · intro x y hxy
    exact Subtype.ext (hS.1 x.1 y.1 (congrArg Subtype.val hxy))
  · rintro ⟨z, hz⟩
    rcases hS.2 z with ⟨y, hy⟩
    have hfix : mapHC φ (n + 2) y = y := by
      apply hS.1
      rw [← mapHC_comm_S, hy, hz]
    exact ⟨⟨y, hfix⟩, Subtype.ext hy⟩

private theorem algTC_counter_eq :
    ∀ n : Nat,
      ∃ e : AlgTC (trivialMixed intAbGrp) (idMixedMor (trivialMixed intAbGrp)) n →
            AlgTC counterM2 counterPhi2 n,
        IsBijective e := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      let toM2 : HC (trivialMixed intAbGrp) 0 → HC counterM2 0 :=
        Quot.lift (fun a => Quot.mk (HCRel counterM2 0) a)
          (fun _ _ ⟨_, hab⟩ => Quot.sound ⟨(0 : Int), hab⟩)
      have hfix0 : ∀ z : HC (trivialMixed intAbGrp) 0,
          mapHC counterPhi2 0 (toM2 z) = toM2 z := by
        intro z
        induction z using Quot.ind with
        | _ _ => rfl
      let e : AlgTC (trivialMixed intAbGrp) (idMixedMor (trivialMixed intAbGrp)) 0 →
              AlgTC counterM2 counterPhi2 0 :=
        fun x => ⟨toM2 x.1, hfix0 x.1⟩
      refine ⟨e, ?_, ?_⟩
      · intro x y hxy
        apply Subtype.ext
        have hval : toM2 x.1 = toM2 y.1 := congrArg Subtype.val hxy
        cases x with
        | mk x1 hx1 =>
          cases y with
          | mk y1 hy1 =>
            dsimp only at hval ⊢
            induction x1 using Quot.ind with
            | _ a =>
              induction y1 using Quot.ind with
              | _ b =>
                rcases hcRel_exact hval with ⟨_, hab⟩
                exact Quot.sound ⟨(), hab⟩
      · rintro ⟨z, hz⟩
        induction z using Quot.ind with
        | _ a =>
          exact ⟨⟨Quot.mk (HCRel (trivialMixed intAbGrp) 0) a,
            mapHC_id (trivialMixed intAbGrp) 0 _⟩, Subtype.ext rfl⟩
    | succ m =>
      cases m with
      | zero =>
        let e : AlgTC (trivialMixed intAbGrp) (idMixedMor (trivialMixed intAbGrp)) 1 →
                AlgTC counterM2 counterPhi2 1 :=
          fun _ => ⟨hcZero counterM2 1, mapHC_map_zero counterPhi2 1⟩
        refine ⟨e, ?_, ?_⟩
        · intro x y _
          apply Subtype.ext
          cases x with
          | mk x1 hx1 =>
            cases y with
            | mk y1 hy1 =>
              dsimp only
              induction x1 using Quot.ind with
              | _ _ =>
                induction y1 using Quot.ind with
                | _ _ =>
                  exact Quot.sound ⟨((), (0 : Int)), rfl⟩
        · rintro ⟨z, hz⟩
          refine ⟨⟨hcZero (trivialMixed intAbGrp) 1,
            mapHC_id (trivialMixed intAbGrp) 1 _⟩, ?_⟩
          apply Subtype.ext
          symm
          induction z using Quot.ind with
          | _ u =>
            rcases hcRel_exact hz with ⟨_, hu⟩
            have hneg : Int.neg u.1 = u.1 := ab_eq_of_sub_eq_zero intAbGrp (Int.neg u.1) u.1 hu
            have hu0 : u.1 = (0 : Int) := int_neg_eq_self u.1 hneg
            exact (hc_eq_zero_iff counterM2 1 u).mpr ⟨((), (0 : Int)), hu0⟩
      | succ k =>
        rcases ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1))) with ⟨ek, hek⟩
        have hS1 : IsBijective (algTCStep (idMixedMor (trivialMixed intAbGrp)) k) :=
          algTCStep_bij _ k
            (mapS_bij_of_zero_B_and_HH (trivialMixed intAbGrp) k
              (fun x => trivialMixed_hh_pos intAbGrp (k + 1) x)
              (fun z => trivialMixed_hh_pos intAbGrp k (mapB (trivialMixed intAbGrp) k z)))
        have hS2 : IsBijective (algTCStep counterPhi2 k) :=
          algTCStep_bij counterPhi2 k (counterM2_mapS_bij k)
        let f : AlgTC (trivialMixed intAbGrp) (idMixedMor (trivialMixed intAbGrp)) (k + 2) →
                AlgTC counterM2 counterPhi2 k :=
          fun x => ek (algTCStep (idMixedMor (trivialMixed intAbGrp)) k x)
        have hf : IsBijective f := bij_comp hS1 hek
        let lift2 : HC counterM2 k → HC counterM2 (k + 2) :=
          Quot.lift
            (fun u => Quot.mk (HCRel counterM2 (k + 2))
              ⟨((), hcVal u), by
                cases k with
                | zero => rfl
                | succ _ => exact Prod.ext rfl u.2⟩)
            (fun u v ⟨y, hy⟩ => Quot.sound ⟨((), y), by
              cases k with
              | zero => exact Prod.ext rfl hy
              | succ _ => exact Prod.ext rfl hy⟩)
        have hlift_sec : ∀ z : HC counterM2 k, mapS counterM2 k (lift2 z) = z := by
          intro z
          induction z using Quot.ind with
          | _ u =>
            cases k with
            | zero => rfl
            | succ _ => rfl
        let invS2 : AlgTC counterM2 counterPhi2 k → AlgTC counterM2 counterPhi2 (k + 2) :=
          fun z => ⟨lift2 z.1, by
            apply (counterM2_mapS_bij k).1
            rw [← mapHC_comm_S, hlift_sec, z.2]⟩
        have hinvS2_bij : IsBijective invS2 := by
          constructor
          · intro x y hxy
            have h1 := congrArg (algTCStep counterPhi2 k) hxy
            have hsec : ∀ w : AlgTC counterM2 counterPhi2 k,
                algTCStep counterPhi2 k (invS2 w) = w :=
              fun w => Subtype.ext (hlift_sec w.1)
            rw [hsec, hsec] at h1
            exact h1
          · intro y
            refine ⟨algTCStep counterPhi2 k y, ?_⟩
            apply hS2.1
            exact Subtype.ext (hlift_sec (mapS counterM2 k y.1))
        exact ⟨fun x => invS2 (f x), bij_comp hf hinvS2_bij⟩

private theorem counterM2_hc1_nontrivial : ∃ x y : HC counterM2 1, x ≠ y := by
  let x : HC counterM2 1 := Quot.mk (HCRel counterM2 1) ⟨(0 : Int), rfl⟩
  let y : HC counterM2 1 := Quot.mk (HCRel counterM2 1) ⟨(1 : Int), rfl⟩
  refine ⟨x, y, ?_⟩
  intro hxy
  rcases hcRel_exact hxy with ⟨_, h01⟩
  have heq : (0 : Int) = (1 : Int) := ab_eq_of_sub_eq_zero intAbGrp (0 : Int) (1 : Int) h01
  cases heq

private theorem counterM1_hc1_trivial : ∀ x y : HC (trivialMixed intAbGrp) 1, x = y := by
  intro x y
  induction x using Quot.ind with
  | _ _ =>
    induction y using Quot.ind with
    | _ _ =>
      exact Quot.sound ⟨((), (0 : Int)), rfl⟩

/-! ## Section 6: Final Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_436158.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    exact ⟨sbi_I0_bij M, sbi_I1_surj M, sbi_exact_I_B M 0,
      fun n => ⟨sbi_exact_S_I M n, sbi_exact_B_S M n, sbi_exact_I_B M n⟩⟩
  · intro M N φ hq
    exact quasiIso_mapHC_bij φ hq
  · intro R k
    exact ⟨trivialMixed_hc_even_bij R k,
      fun x => trivialMixed_hh_pos R (2 * k + 1) x⟩
  · exact ⟨trivialMixed intAbGrp, counterM2, idMixedMor (trivialMixed intAbGrp), counterPhi2,
      algTC_counter_eq, counterM1_hc1_trivial, counterM2_hc1_nontrivial⟩
