import OMAStatements.S_mo_396289

namespace OMA.P_mo_396289

open OMA.S_mo_396289

section QuadFormHelpers

variable {L : Type} (Q : IntQuadForm L)

private lemma q_add_zero (x : L) : Q.add x Q.zero = x := by
  rw [Q.add_comm, Q.zero_add]

private lemma q_add_neg_cancel (x : L) : Q.add x (Q.neg x) = Q.zero := by
  rw [Q.add_comm, Q.neg_add_cancel]

private lemma q_add_left_cancel {a b c : L} (h : Q.add a b = Q.add a c) : b = c := by
  have h1 := congrArg (Q.add (Q.neg a)) h
  rw [← Q.add_assoc, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, Q.zero_add] at h1
  exact h1

private lemma q_smul_zero (k : Int) : Q.smul k Q.zero = Q.zero := by
  have h : Q.add (Q.smul k Q.zero) (Q.smul k Q.zero) = Q.add (Q.smul k Q.zero) Q.zero := by
    rw [← Q.smul_add, Q.zero_add, q_add_zero]
  exact q_add_left_cancel Q h

private lemma q_zero : Q.q Q.zero = 0 := by
  have h := Q.q_smul 0 Q.zero
  rw [Q.zero_smul] at h
  simpa using h

private lemma q_add_eq (x y : L) : Q.q (Q.add x y) = Q.q x + Q.q y + bilin Q x y := by
  unfold bilin
  omega

private lemma bilin_symm (x y : L) : bilin Q x y = bilin Q y x := by
  unfold bilin
  rw [Q.add_comm]
  omega

private lemma bilin_add_left_eq (x y z : L) :
    bilin Q (Q.add x y) z = bilin Q x z + bilin Q y z :=
  Q.bilin_add_left x y z

private lemma bilin_add_right_eq (x y z : L) :
    bilin Q x (Q.add y z) = bilin Q x y + bilin Q x z := by
  rw [bilin_symm, bilin_add_left_eq, bilin_symm Q y x, bilin_symm Q z x]

private lemma bilin_smul_left_eq (k : Int) (x y : L) :
    bilin Q (Q.smul k x) y = k * bilin Q x y :=
  Q.bilin_smul_left k x y

private lemma bilin_smul_right_eq (k : Int) (x y : L) :
    bilin Q x (Q.smul k y) = k * bilin Q x y := by
  rw [bilin_symm, bilin_smul_left_eq, bilin_symm]

private lemma bilin_zero_left (y : L) : bilin Q Q.zero y = 0 := by
  unfold bilin
  rw [Q.zero_add, q_zero]
  omega

private lemma bilin_zero_right (x : L) : bilin Q x Q.zero = 0 := by
  rw [bilin_symm, bilin_zero_left]

private lemma orth_map_zero (σ : OrthIso Q) : σ.toFun Q.zero = Q.zero := by
  have h := σ.map_smul 0 Q.zero
  rw [Q.zero_smul, Q.zero_smul] at h
  exact h

private lemma orth_map_bilin (σ : OrthIso Q) (x y : L) :
    bilin Q (σ.toFun x) (σ.toFun y) = bilin Q x y := by
  unfold bilin
  rw [← σ.map_add, σ.map_q, σ.map_q, σ.map_q]

private lemma bilin_addHyp (p r : L × Int × Int) :
    bilin (addHyp Q) p r = bilin Q p.1 r.1 + p.2.1 * r.2.2 + p.2.2 * r.2.1 := by
  unfold bilin addHyp
  dsimp only
  have ea : (p.2.1 + r.2.1) * (p.2.2 + r.2.2) - p.2.1 * p.2.2 - r.2.1 * r.2.2 =
      p.2.1 * r.2.2 + p.2.2 * r.2.1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm r.2.1 p.2.2]
    omega
  omega

end QuadFormHelpers

section EichlerConstruction

variable {L : Type} (Q : IntQuadForm L)

private lemma eichlerEFun_zero (p : L × Int × Int) :
    eichlerEFun Q Q.zero p = p := by
  unfold eichlerEFun
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rw [q_smul_zero, q_add_zero]
  · dsimp only; rw [bilin_zero_right, q_zero, Int.mul_zero]; omega

private lemma eichlerEFun_comp (x y : L) (p : L × Int × Int) :
    eichlerEFun Q x (eichlerEFun Q y p) = eichlerEFun Q (Q.add x y) p := by
  unfold eichlerEFun
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rw [Q.smul_add, Q.add_assoc, Q.add_comm (Q.smul p.2.2 y) (Q.smul p.2.2 x)]
  · dsimp only; rw [bilin_add_left_eq, bilin_smul_left_eq, bilin_add_right_eq,
        q_add_eq, Int.mul_add, Int.mul_add, bilin_symm Q y x]; omega

private def eichlerE (x : L) : OrthIso (addHyp Q) where
  toFun := eichlerEFun Q x
  invFun := eichlerEFun Q (Q.neg x)
  left_inv := fun p => by
    rw [eichlerEFun_comp, Q.neg_add_cancel, eichlerEFun_zero]
  right_inv := fun p => by
    rw [eichlerEFun_comp, q_add_neg_cancel, eichlerEFun_zero]
  map_add := fun p r => by
    unfold eichlerEFun addHyp
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · rw [Q.add_smul]
      calc
        Q.add (Q.add p.1 r.1) (Q.add (Q.smul p.2.2 x) (Q.smul r.2.2 x))
            = Q.add p.1 (Q.add r.1 (Q.add (Q.smul p.2.2 x) (Q.smul r.2.2 x))) := by
                rw [Q.add_assoc]
        _ = Q.add p.1 (Q.add (Q.add r.1 (Q.smul p.2.2 x)) (Q.smul r.2.2 x)) := by
              rw [← Q.add_assoc r.1]
        _ = Q.add p.1 (Q.add (Q.add (Q.smul p.2.2 x) r.1) (Q.smul r.2.2 x)) := by
              rw [Q.add_comm r.1 (Q.smul p.2.2 x)]
        _ = Q.add p.1 (Q.add (Q.smul p.2.2 x) (Q.add r.1 (Q.smul r.2.2 x))) := by
              rw [Q.add_assoc (Q.smul p.2.2 x)]
        _ = Q.add (Q.add p.1 (Q.smul p.2.2 x)) (Q.add r.1 (Q.smul r.2.2 x)) := by
              rw [← Q.add_assoc]
    · dsimp only; rw [bilin_add_left_eq, Int.add_mul]; omega
  map_smul := fun k p => by
    unfold eichlerEFun addHyp
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · rw [Q.smul_add, Q.mul_smul]
    · rw [bilin_smul_left_eq, Int.mul_assoc, Int.mul_sub, Int.mul_sub]
  map_q := fun p => by
    unfold eichlerEFun addHyp
    dsimp only
    rw [q_add_eq, Q.q_smul, bilin_smul_right_eq,
        Int.sub_mul, Int.sub_mul, Int.mul_comm (bilin Q p.1 x) p.2.2,
        Int.mul_comm (p.2.2 * Q.q x) p.2.2, ← Int.mul_assoc p.2.2 p.2.2 (Q.q x)]
    omega

private def eichlerF (x : L) : OrthIso (addHyp Q) :=
  orthComp (hypSwap Q) (orthComp (eichlerE Q x) (hypSwap Q))

private lemma eichlerF_toFun (x : L) (p : L × Int × Int) :
    (eichlerF Q x).toFun p = eichlerFFun Q x p :=
  rfl

private lemma eichlerF_wallGen (x : L) : WallGen Q (eichlerF Q x) :=
  WallGen.of_comp WallGen.of_swap
    (WallGen.of_comp (WallGen.of_eichlerE x (eichlerE Q x) (fun _ => rfl)) WallGen.of_swap)

private lemma embed_conj_eichlerE (σ : OrthIso Q) (x : L) :
    OrthEq (orthComp (embedOrth Q σ) (orthComp (eichlerE Q x) (orthInv (embedOrth Q σ))))
           (eichlerE Q (σ.toFun x)) := by
  intro p
  change (σ.toFun (Q.add (σ.invFun p.1) (Q.smul p.2.2 x)),
          p.2.1 - bilin Q (σ.invFun p.1) x - p.2.2 * Q.q x, p.2.2) =
         (Q.add p.1 (Q.smul p.2.2 (σ.toFun x)),
          p.2.1 - bilin Q p.1 (σ.toFun x) - p.2.2 * Q.q (σ.toFun x), p.2.2)
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rw [σ.map_add, σ.right_inv, σ.map_smul]
  · have hb : bilin Q (σ.invFun p.1) x = bilin Q p.1 (σ.toFun x) := by
      have h := orth_map_bilin Q σ (σ.invFun p.1) x
      rw [σ.right_inv] at h
      exact h.symm
    rw [hb, σ.map_q]

end EichlerConstruction

section ParabolicStabilizer

variable {L : Type} (Q : IntQuadForm L)

private lemma fix_e_mu_zero (Φ : OrthIso (addHyp Q)) (hΦ : Φ.toFun (hypE Q) = hypE Q) (v : L) :
    (Φ.toFun (v, 0, 0)).2.2 = 0 := by
  have hb := orth_map_bilin (addHyp Q) Φ (v, 0, 0) (hypE Q)
  rw [hΦ, bilin_addHyp, bilin_addHyp] at hb
  dsimp only [hypE] at hb
  rw [bilin_zero_right, bilin_zero_right] at hb
  omega

private lemma fix_e_beta_one (Φ : OrthIso (addHyp Q)) (hΦ : Φ.toFun (hypE Q) = hypE Q) :
    (Φ.toFun (Q.zero, 0, 1)).2.2 = 1 := by
  have hb := orth_map_bilin (addHyp Q) Φ (Q.zero, 0, 1) (hypE Q)
  rw [hΦ, bilin_addHyp, bilin_addHyp] at hb
  dsimp only [hypE] at hb
  rw [bilin_zero_right, bilin_zero_right] at hb
  omega

private lemma fix_e_alpha (Φ : OrthIso (addHyp Q)) (hΦ : Φ.toFun (hypE Q) = hypE Q) :
    (Φ.toFun (Q.zero, 0, 1)).2.1 = -Q.q (Φ.toFun (Q.zero, 0, 1)).1 := by
  have hq := Φ.map_q (Q.zero, 0, 1)
  change Q.q (Φ.toFun (Q.zero, 0, 1)).1 +
         (Φ.toFun (Q.zero, 0, 1)).2.1 * (Φ.toFun (Q.zero, 0, 1)).2.2 =
         Q.q Q.zero + 0 * 1 at hq
  rw [fix_e_beta_one Q Φ hΦ, q_zero] at hq
  omega

private lemma fix_e_lambda (Φ : OrthIso (addHyp Q)) (hΦ : Φ.toFun (hypE Q) = hypE Q) (v : L) :
    (Φ.toFun (v, 0, 0)).2.1 = -bilin Q (Φ.toFun (v, 0, 0)).1 (Φ.toFun (Q.zero, 0, 1)).1 := by
  have hb := orth_map_bilin (addHyp Q) Φ (v, 0, 0) (Q.zero, 0, 1)
  rw [bilin_addHyp, bilin_addHyp] at hb
  dsimp only at hb
  rw [fix_e_mu_zero Q Φ hΦ v, fix_e_beta_one Q Φ hΦ, bilin_zero_right] at hb
  omega

private lemma fix_e_inv_fixes (Φ : OrthIso (addHyp Q)) (hΦ : Φ.toFun (hypE Q) = hypE Q) :
    (orthInv Φ).toFun (hypE Q) = hypE Q := by
  change Φ.invFun (hypE Q) = hypE Q
  have h := congrArg Φ.invFun hΦ
  rw [Φ.left_inv] at h
  exact h.symm

private lemma addHyp_split_vec (v : L) (a b : Int) :
    (v, a, b) = (addHyp Q).add ((addHyp Q).add (v, 0, 0) ((addHyp Q).smul a (hypE Q)))
                               ((addHyp Q).smul b (Q.zero, 0, 1)) := by
  unfold addHyp hypE
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; rw [q_smul_zero, q_smul_zero, q_add_zero, q_add_zero]
  · dsimp only; omega
  · dsimp only; omega

private def fixEInducedOrth (Φ : OrthIso (addHyp Q)) (hΦ : Φ.toFun (hypE Q) = hypE Q) :
    OrthIso Q where
  toFun := fun v => (Φ.toFun (v, 0, 0)).1
  invFun := fun v => (Φ.invFun (v, 0, 0)).1
  left_inv := fun v => by
    have hsplit : Φ.toFun (v, 0, 0) =
        (addHyp Q).add ((Φ.toFun (v, 0, 0)).1, 0, 0)
                       ((addHyp Q).smul (Φ.toFun (v, 0, 0)).2.1 (hypE Q)) := by
      unfold addHyp hypE
      dsimp only
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only; rw [q_smul_zero, q_add_zero]
      · dsimp only; omega
      · dsimp only; rw [fix_e_mu_zero Q Φ hΦ v]; omega
    have h1 := congrArg (orthInv Φ).toFun hsplit
    change Φ.invFun (Φ.toFun (v, 0, 0)) =
      (orthInv Φ).toFun ((addHyp Q).add ((Φ.toFun (v, 0, 0)).1, 0, 0)
        ((addHyp Q).smul (Φ.toFun (v, 0, 0)).2.1 (hypE Q))) at h1
    rw [Φ.left_inv, (orthInv Φ).map_add, (orthInv Φ).map_smul, fix_e_inv_fixes Q Φ hΦ] at h1
    have hfst := congrArg Prod.fst h1
    change v = Q.add (Φ.invFun ((Φ.toFun (v, 0, 0)).1, 0, 0)).1
                     (Q.smul (Φ.toFun (v, 0, 0)).2.1 Q.zero) at hfst
    rw [q_smul_zero, q_add_zero] at hfst
    exact hfst.symm
  right_inv := fun v => by
    have hΦinv := fix_e_inv_fixes Q Φ hΦ
    have hsplit : Φ.invFun (v, 0, 0) =
        (addHyp Q).add ((Φ.invFun (v, 0, 0)).1, 0, 0)
                       ((addHyp Q).smul (Φ.invFun (v, 0, 0)).2.1 (hypE Q)) := by
      unfold addHyp hypE
      dsimp only
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only; rw [q_smul_zero, q_add_zero]
      · dsimp only; omega
      · dsimp only
        have hmu := fix_e_mu_zero Q (orthInv Φ) hΦinv v
        change (Φ.invFun (v, 0, 0)).2.2 = 0 at hmu
        rw [hmu]
        omega
    have h1 := congrArg Φ.toFun hsplit
    rw [Φ.right_inv, Φ.map_add, Φ.map_smul, hΦ] at h1
    have hfst := congrArg Prod.fst h1
    change v = Q.add (Φ.toFun ((Φ.invFun (v, 0, 0)).1, 0, 0)).1
                     (Q.smul (Φ.invFun (v, 0, 0)).2.1 Q.zero) at hfst
    rw [q_smul_zero, q_add_zero] at hfst
    exact hfst.symm
  map_add := fun u v => by
    have h := congrArg Prod.fst (Φ.map_add (u, 0, 0) (v, 0, 0))
    exact h
  map_smul := fun k v => by
    have h := congrArg Prod.fst (Φ.map_smul k (v, 0, 0))
    simpa [addHyp] using h
  map_q := fun v => by
    have hq := Φ.map_q (v, 0, 0)
    change Q.q (Φ.toFun (v, 0, 0)).1 + (Φ.toFun (v, 0, 0)).2.1 * (Φ.toFun (v, 0, 0)).2.2 =
           Q.q v + 0 * 0 at hq
    rw [fix_e_mu_zero Q Φ hΦ v] at hq
    omega

private lemma parabolic_decomp (Φ : OrthIso (addHyp Q)) (hΦ : Φ.toFun (hypE Q) = hypE Q) :
    ∃ (x : L) (σ : OrthIso Q),
      OrthEq Φ (orthComp (eichlerE Q x) (embedOrth Q σ)) ∧
      WallGen Q Φ ∧
      (∀ (x' : L) (σ' : OrthIso Q),
        OrthEq Φ (orthComp (eichlerE Q x') (embedOrth Q σ')) →
        x' = x ∧ OrthEq σ' σ) := by
  let x : L := (Φ.toFun (Q.zero, 0, 1)).1
  let σ : OrthIso Q := fixEInducedOrth Q Φ hΦ
  have heq : OrthEq Φ (orthComp (eichlerE Q x) (embedOrth Q σ)) := by
    intro p
    rcases p with ⟨v, a, b⟩
    have hsp := congrArg Φ.toFun (addHyp_split_vec Q v a b)
    rw [Φ.map_add, Φ.map_add, Φ.map_smul, Φ.map_smul, hΦ] at hsp
    rw [hsp]
    unfold addHyp hypE orthComp eichlerE eichlerEFun embedOrth
    dsimp only [σ, fixEInducedOrth, x]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only; rw [q_smul_zero, q_add_zero]
    · dsimp only
      rw [fix_e_lambda Q Φ hΦ v, fix_e_alpha Q Φ hΦ]
      have hmul : b * (-Q.q (Φ.toFun (Q.zero, 0, 1)).1) = -(b * Q.q (Φ.toFun (Q.zero, 0, 1)).1) :=
        Int.mul_neg _ _
      rw [hmul]
      omega
    · dsimp only
      rw [fix_e_mu_zero Q Φ hΦ v, fix_e_beta_one Q Φ hΦ]
      omega
  have hwg : WallGen Q Φ := by
    refine WallGen.of_eq ?_ (fun p => (heq p).symm)
    exact WallGen.of_comp
      (WallGen.of_eichlerE x (eichlerE Q x) (fun _ => rfl))
      (WallGen.of_embed σ)
  refine ⟨x, σ, heq, hwg, ?_⟩
  intro x' σ' heq'
  constructor
  · have h1 := (heq' (Q.zero, 0, 1)).symm.trans (heq (Q.zero, 0, 1))
    have hfst := congrArg Prod.fst h1
    change Q.add (σ'.toFun Q.zero) (Q.smul 1 x') = Q.add (σ.toFun Q.zero) (Q.smul 1 x) at hfst
    rw [orth_map_zero Q σ', orth_map_zero Q σ, Q.zero_add, Q.zero_add,
        Q.one_smul, Q.one_smul] at hfst
    exact hfst
  · intro v
    have h1 := (heq' (v, 0, 0)).symm.trans (heq (v, 0, 0))
    have hfst := congrArg Prod.fst h1
    change Q.add (σ'.toFun v) (Q.smul 0 x') = Q.add (σ.toFun v) (Q.smul 0 x) at hfst
    rw [Q.zero_smul, Q.zero_smul, q_add_zero, q_add_zero] at hfst
    exact hfst

private lemma wallGen_inv {f : OrthIso (addHyp Q)} (hf : WallGen Q f) :
    WallGen Q (orthInv f) := by
  induction hf with
  | of_embed σ =>
    exact WallGen.of_eq (WallGen.of_embed (orthInv σ)) (fun _ => rfl)
  | of_eichlerE x e he =>
    refine WallGen.of_eq
      (WallGen.of_eichlerE (Q.neg x) (eichlerE Q (Q.neg x)) (fun _ => rfl)) ?_
    intro p
    have h1 := congrArg e.invFun (he ((eichlerE Q (Q.neg x)).toFun p))
    rw [e.left_inv] at h1
    change (eichlerE Q (Q.neg x)).toFun p =
      e.invFun (eichlerEFun Q x (eichlerEFun Q (Q.neg x) p)) at h1
    have h2 : eichlerEFun Q x (eichlerEFun Q (Q.neg x) p) = p := by
      rw [eichlerEFun_comp, q_add_neg_cancel, eichlerEFun_zero]
    rw [h2] at h1
    exact h1
  | of_swap =>
    exact WallGen.of_eq WallGen.of_swap (fun _ => rfl)
  | of_neg =>
    exact WallGen.of_eq WallGen.of_neg (fun _ => rfl)
  | of_comp _ _ ihf ihg =>
    exact WallGen.of_eq (WallGen.of_comp ihg ihf) (fun _ => rfl)
  | @of_eq f' g' _ hfg ih =>
    refine WallGen.of_eq ih ?_
    intro p
    have h1 := congrArg f'.invFun (hfg (g'.invFun p))
    rw [f'.left_inv, g'.right_inv] at h1
    exact h1.symm

private lemma wall_transitivity_equiv (Φ : OrthIso (addHyp Q)) :
    WallGen Q Φ ↔
      ∃ g : OrthIso (addHyp Q), WallGen Q g ∧ g.toFun (Φ.toFun (hypE Q)) = hypE Q := by
  constructor
  · intro hΦ
    refine ⟨orthInv Φ, wallGen_inv Q hΦ, ?_⟩
    exact Φ.left_inv (hypE Q)
  · rintro ⟨g, hg, hfix⟩
    have hcomp : (orthComp g Φ).toFun (hypE Q) = hypE Q := hfix
    rcases parabolic_decomp Q (orthComp g Φ) hcomp with ⟨_, _, _, hwg, _⟩
    refine WallGen.of_eq (WallGen.of_comp (wallGen_inv Q hg) hwg) ?_
    intro p
    exact g.left_inv (Φ.toFun p)

end ParabolicStabilizer

section HyperbolicPlaneClassification

private lemma int_mul_eq_one {a b : Int} (h : a * b = 1) :
    (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, Int.zero_mul] at h
    omega
  have hle : a ≤ 1 ∧ -1 ≤ a := by
    if hpos : 0 < a then
      have hbpos : 0 < b := by
        if hb : b ≤ 0 then
          have : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hb
          omega
        else
          omega
      have hge1 : 1 ≤ b := by omega
      have hmul : a * 1 ≤ a * b := Int.mul_le_mul_of_nonneg_left hge1 (by omega)
      omega
    else
      have haneg : a ≤ 0 := by omega
      have hbneg : b < 0 := by
        if hb : 0 ≤ b then
          have : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg haneg hb
          omega
        else
          omega
      have hle1 : b ≤ -1 := by omega
      have hmul : a * (-1) ≤ a * b := Int.mul_le_mul_of_nonpos_left haneg hle1
      have hneg : a * (-1) = -a := by rw [Int.mul_neg, Int.mul_one]
      omega
  have ha_cases : a = 1 ∨ a = -1 := by omega
  rcases ha_cases with rfl | rfl
  · left
    exact ⟨rfl, by simpa using h⟩
  · right
    have hb : -b = 1 := by simpa using h
    exact ⟨rfl, by omega⟩

private lemma hypPlane_eval (Φ : OrthIso (addHyp zeroQuadForm)) (p : Unit × Int × Int) :
    Φ.toFun p =
      ((),
       p.2.1 * (Φ.toFun ((), 1, 0)).2.1 + p.2.2 * (Φ.toFun ((), 0, 1)).2.1,
       p.2.1 * (Φ.toFun ((), 1, 0)).2.2 + p.2.2 * (Φ.toFun ((), 0, 1)).2.2) := by
  rcases p with ⟨⟨⟩, u, v⟩
  have hsp : ((), u, v) =
      (addHyp zeroQuadForm).add
        ((addHyp zeroQuadForm).smul u ((), 1, 0))
        ((addHyp zeroQuadForm).smul v ((), 0, 1)) := by
    unfold addHyp zeroQuadForm
    dsimp only
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (dsimp only; omega)
  have h1 := congrArg Φ.toFun hsp
  rw [Φ.map_add, Φ.map_smul, Φ.map_smul] at h1
  exact h1

private lemma hypPlane_classification (Φ : OrthIso (addHyp zeroQuadForm)) :
    WallGen zeroQuadForm Φ ∧
    (OrthEq Φ (orthId (addHyp zeroQuadForm)) ∨
     OrthEq Φ (hypNeg zeroQuadForm) ∨
     OrthEq Φ (hypSwap zeroQuadForm) ∨
     OrthEq Φ (orthComp (hypNeg zeroQuadForm) (hypSwap zeroQuadForm))) := by
  let a := (Φ.toFun ((), 1, 0)).2.1
  let b := (Φ.toFun ((), 1, 0)).2.2
  let c := (Φ.toFun ((), 0, 1)).2.1
  let d := (Φ.toFun ((), 0, 1)).2.2
  have hab : a * b = 0 := by
    have hq := Φ.map_q ((), 1, 0)
    change 0 + a * b = 0 + 1 * 0 at hq
    omega
  have hcd : c * d = 0 := by
    have hq := Φ.map_q ((), 0, 1)
    change 0 + c * d = 0 + 0 * 1 at hq
    omega
  have hbil : a * d + b * c = 1 := by
    have hb := orth_map_bilin (addHyp zeroQuadForm) Φ ((), 1, 0) ((), 0, 1)
    rw [bilin_addHyp, bilin_addHyp] at hb
    dsimp only [bilin, zeroQuadForm] at hb
    change 0 + a * d + b * c = 0 + 1 * 1 + 0 * 0 at hb
    omega
  have h_id_wg : WallGen zeroQuadForm (orthId (addHyp zeroQuadForm)) :=
    WallGen.of_eq (WallGen.of_embed (orthId zeroQuadForm)) (fun _ => rfl)
  rcases Int.mul_eq_zero.mp hab with ha0 | hb0
  · rcases Int.mul_eq_zero.mp hcd with hc0 | hd0
    · rw [ha0, hc0, Int.zero_mul, Int.mul_zero] at hbil
      omega
    · rw [ha0, hd0, Int.zero_mul, Int.zero_add] at hbil
      rcases int_mul_eq_one hbil with ⟨hb1, hc1⟩ | ⟨hb1, hc1⟩
      · have heq : OrthEq Φ (hypSwap zeroQuadForm) := by
          intro p
          rw [hypPlane_eval Φ p]
          change ((), p.2.1 * a + p.2.2 * c, p.2.1 * b + p.2.2 * d) = (p.1, p.2.2, p.2.1)
          rw [ha0, hb1, hc1, hd0]
          refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (dsimp only; omega)
        exact ⟨WallGen.of_eq WallGen.of_swap (fun p => (heq p).symm),
               Or.inr (Or.inr (Or.inl heq))⟩
      · have heq : OrthEq Φ (orthComp (hypNeg zeroQuadForm) (hypSwap zeroQuadForm)) := by
          intro p
          rw [hypPlane_eval Φ p]
          change ((), p.2.1 * a + p.2.2 * c, p.2.1 * b + p.2.2 * d) = (p.1, -p.2.2, -p.2.1)
          rw [ha0, hb1, hc1, hd0]
          refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (dsimp only; omega)
        exact ⟨WallGen.of_eq (WallGen.of_comp WallGen.of_neg WallGen.of_swap)
                 (fun p => (heq p).symm),
               Or.inr (Or.inr (Or.inr heq))⟩
  · rcases Int.mul_eq_zero.mp hcd with hc0 | hd0
    · rw [hb0, hc0, Int.zero_mul, Int.add_zero] at hbil
      rcases int_mul_eq_one hbil with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
      · have heq : OrthEq Φ (orthId (addHyp zeroQuadForm)) := by
          intro p
          rw [hypPlane_eval Φ p]
          change ((), p.2.1 * a + p.2.2 * c, p.2.1 * b + p.2.2 * d) = (p.1, p.2.1, p.2.2)
          rw [ha1, hb0, hc0, hd1]
          refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (dsimp only; omega)
        exact ⟨WallGen.of_eq h_id_wg (fun p => (heq p).symm), Or.inl heq⟩
      · have heq : OrthEq Φ (hypNeg zeroQuadForm) := by
          intro p
          rw [hypPlane_eval Φ p]
          change ((), p.2.1 * a + p.2.2 * c, p.2.1 * b + p.2.2 * d) = (p.1, -p.2.1, -p.2.2)
          rw [ha1, hb0, hc0, hd1]
          refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (dsimp only; omega)
        exact ⟨WallGen.of_eq WallGen.of_neg (fun p => (heq p).symm),
               Or.inr (Or.inl heq)⟩
    · rw [hb0, hd0, Int.mul_zero, Int.zero_mul] at hbil
      omega

private lemma hypPlane_four_distinct :
    ¬ OrthEq (orthId (addHyp zeroQuadForm)) (hypNeg zeroQuadForm) ∧
    ¬ OrthEq (orthId (addHyp zeroQuadForm)) (hypSwap zeroQuadForm) ∧
    ¬ OrthEq (orthId (addHyp zeroQuadForm))
             (orthComp (hypNeg zeroQuadForm) (hypSwap zeroQuadForm)) ∧
    ¬ OrthEq (hypNeg zeroQuadForm) (hypSwap zeroQuadForm) ∧
    ¬ OrthEq (hypNeg zeroQuadForm)
             (orthComp (hypNeg zeroQuadForm) (hypSwap zeroQuadForm)) ∧
    ¬ OrthEq (hypSwap zeroQuadForm)
             (orthComp (hypNeg zeroQuadForm) (hypSwap zeroQuadForm)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h1 := congrArg (fun p => p.2.1) (h ((), 1, 0)); change (1 : Int) = -1 at h1; omega
  · intro h; have h1 := congrArg (fun p => p.2.1) (h ((), 1, 0)); change (1 : Int) = 0 at h1; omega
  · intro h; have h1 := congrArg (fun p => p.2.1) (h ((), 1, 0)); change (1 : Int) = 0 at h1; omega
  · intro h; have h1 := congrArg (fun p => p.2.1) (h ((), 1, 0)); change (-1 : Int) = 0 at h1; omega
  · intro h; have h1 := congrArg (fun p => p.2.1) (h ((), 1, 0)); change (-1 : Int) = 0 at h1; omega
  · intro h; have h1 := congrArg (fun p => p.2.2) (h ((), 1, 0)); change (1 : Int) = -1 at h1; omega

end HyperbolicPlaneClassification

end OMA.P_mo_396289

theorem OMA.solution : type_of% @OMA.S_mo_396289.main := by
  refine ⟨?_, OMA.P_mo_396289.hypPlane_classification, OMA.P_mo_396289.hypPlane_four_distinct⟩
  intro L Q
  refine ⟨?_, OMA.P_mo_396289.wall_transitivity_equiv Q⟩
  exact ⟨OMA.P_mo_396289.eichlerE Q, OMA.P_mo_396289.eichlerF Q,
    fun _ _ => rfl,
    OMA.P_mo_396289.eichlerF_toFun Q,
    OMA.P_mo_396289.eichlerEFun_zero Q,
    fun x y p => OMA.P_mo_396289.eichlerEFun_comp Q x y p,
    fun _ _ => rfl,
    OMA.P_mo_396289.eichlerF_wallGen Q,
    OMA.P_mo_396289.embed_conj_eichlerE Q,
    OMA.P_mo_396289.parabolic_decomp Q⟩
