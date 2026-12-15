import OMAStatements.S_mo_135865

namespace OMA.P_mo_135865

open OMA.S_mo_135865

/-! ### Helper Ring Lemmas (Constructive) -/

private theorem cr_add_right_neg {R : Type} (CR : CommRingData R) (a : R) :
    CR.add a (CR.neg a) = CR.zero := by
  rw [CR.add_comm, CR.add_left_neg]

private theorem cr_add_right_cancel {R : Type} (CR : CommRingData R) {a b c : R}
    (h : CR.add a c = CR.add b c) : a = b := by
  have h1 := congrArg (fun x => CR.add x (CR.neg c)) h
  rw [CR.add_assoc, CR.add_assoc, cr_add_right_neg, CR.add_zero, CR.add_zero] at h1
  exact h1

private theorem cr_neg_neg {R : Type} (CR : CommRingData R) (a : R) :
    CR.neg (CR.neg a) = a := by
  apply cr_add_right_cancel CR (c := CR.neg a)
  rw [CR.add_left_neg, cr_add_right_neg]

private theorem cr_add_sub_cancel_left {R : Type} (CR : CommRingData R) (a b : R) :
    CR.sub (CR.add a b) a = b := by
  unfold CommRingData.sub
  rw [CR.add_comm a b, CR.add_assoc, cr_add_right_neg, CR.add_zero]

private theorem cr_sub_eq_zero_imp {R : Type} (CR : CommRingData R) {a b : R}
    (h : CR.sub a b = CR.zero) : a = b := by
  apply cr_add_right_cancel CR (c := CR.neg b)
  rw [cr_add_right_neg]
  exact h

private theorem cr_add_sub_add_cancel_right {R : Type} (CR : CommRingData R) (a b c : R) :
    CR.sub (CR.add a c) (CR.add b c) = CR.sub a b := by
  unfold CommRingData.sub
  apply cr_add_right_cancel CR (c := CR.add b c)
  rw [CR.add_assoc, CR.add_left_neg, CR.add_zero]
  rw [CR.add_assoc a (CR.neg b) (CR.add b c), ← CR.add_assoc (CR.neg b) b c,
      CR.add_left_neg, CR.zero_add]

/-! ### Part 1: Equivariant Projective Bundle Ring $H^*(E) = H^*(Z)[\xi]/(P(\xi))$ -/

private theorem pbPull_one_thm {G R : Type} (H : CohomRing G R) {r : Nat}
    (f : ProjBundleElem R r) : pbPull H H.grp.one f = f := by
  funext i
  exact H.pull_one (f i)

private theorem pbPull_mul_thm {G R : Type} (H : CohomRing G R) {r : Nat}
    (g h : G) (f : ProjBundleElem R r) :
    pbPull H (H.grp.mul g h) f = pbPull H h (pbPull H g f) := by
  funext i
  exact H.pull_mul g h (f i)

private theorem pbPull_inv_left_thm {G R : Type} (H : CohomRing G R) {r : Nat}
    (g : G) (f : ProjBundleElem R r) :
    pbPull H (H.grp.inv g) (pbPull H g f) = f := by
  rw [← pbPull_mul_thm, H.grp.mul_right_inv, pbPull_one_thm]

private theorem pbPull_inv_right_thm {G R : Type} (H : CohomRing G R) {r : Nat}
    (g : G) (f : ProjBundleElem R r) :
    pbPull H g (pbPull H (H.grp.inv g) f) = f := by
  rw [← pbPull_mul_thm, H.grp.mul_left_inv, pbPull_one_thm]

private theorem pbPull_zero_thm {G R : Type} (H : CohomRing G R) {r : Nat} (g : G) :
    pbPull H g (pbZero H.ring r) = pbZero H.ring r := by
  funext _
  exact H.pull_zero g

private theorem pbPull_oneRing_thm {G R : Type} (H : CohomRing G R) {r : Nat} (g : G) :
    pbPull H g (pbOne H.ring r) = pbOne H.ring r := by
  funext i
  unfold pbPull pbOne
  split
  · exact H.pull_one_ring g
  · exact H.pull_zero g

private theorem pbPull_add_thm {G R : Type} (H : CohomRing G R) {r : Nat}
    (g : G) (f₁ f₂ : ProjBundleElem R r) :
    pbPull H g (pbAdd H.ring f₁ f₂) = pbAdd H.ring (pbPull H g f₁) (pbPull H g f₂) := by
  funext i
  exact H.pull_add g (f₁ i) (f₂ i)

private theorem pbPull_smul_thm {G R : Type} (H : CohomRing G R) {r : Nat}
    (g : G) (x : R) (f : ProjBundleElem R r) :
    pbPull H g (pbSmul H.ring x f) = pbSmul H.ring (H.pull g x) (pbPull H g f) := by
  funext i
  exact H.pull_ring_mul g x (f i)

private theorem pbPull_pbFinSum_thm {G R : Type} (H : CohomRing G R) {r : Nat}
    (g : G) : ∀ {n : Nat} (F : Fin n → ProjBundleElem R r),
    pbPull H g (pbFinSum H.ring F) = pbFinSum H.ring (fun i => pbPull H g (F i))
  | 0, _ => pbPull_zero_thm H g
  | _ + 1, F => by
      simp only [pbFinSum]
      rw [pbPull_add_thm, pbPull_pbFinSum_thm H g]

private theorem pbPull_mulXi_thm {G R : Type} (H : CohomRing G R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (ha : ∀ k, IsGInvariant H (a k)) (g : G) (f : ProjBundleElem R r) :
    pbPull H g (mulXi H.ring hr a f) = mulXi H.ring hr a (pbPull H g f) := by
  funext i
  unfold pbPull mulXi
  dsimp only
  split
  · rw [H.pull_ring_mul, ha i g]
  · rw [H.pull_add, H.pull_ring_mul, ha i g]

private theorem pbPull_mulXiPow_thm {G R : Type} (H : CohomRing G R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (ha : ∀ k, IsGInvariant H (a k)) (g : G) :
    ∀ (k : Nat) (f : ProjBundleElem R r),
      pbPull H g (mulXiPow H.ring hr a k f) = mulXiPow H.ring hr a k (pbPull H g f)
  | 0, _ => rfl
  | k + 1, f => by
      simp only [mulXiPow]
      rw [pbPull_mulXi_thm H hr a ha g, pbPull_mulXiPow_thm H hr a ha g k f]

private theorem pbPull_pbMul_thm {G R : Type} (H : CohomRing G R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (ha : ∀ k, IsGInvariant H (a k))
    (g : G) (f₁ f₂ : ProjBundleElem R r) :
    pbPull H g (pbMul H.ring hr a f₁ f₂) =
      pbMul H.ring hr a (pbPull H g f₁) (pbPull H g f₂) := by
  unfold pbMul
  rw [pbPull_pbFinSum_thm]
  congr 1
  funext j
  rw [pbPull_smul_thm, pbPull_mulXiPow_thm H hr a ha g j.val f₁]
  rfl

private theorem pbPull_xiPow_thm {G R : Type} (H : CohomRing G R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (ha : ∀ k, IsGInvariant H (a k)) (g : G) (k : Nat) :
    pbPull H g (xiPow H.ring hr a k) = xiPow H.ring hr a k := by
  unfold xiPow
  rw [pbPull_mulXiPow_thm H hr a ha g k, pbPull_oneRing_thm]

private theorem pbPull_pPull_thm {G R : Type} (H : CohomRing G R) {r : Nat}
    (g : G) (x : R) :
    pbPull H g (pPull H.ring r x) = pPull H.ring r (H.pull g x) := by
  funext i
  unfold pbPull pPull
  split
  · rfl
  · exact H.pull_zero g

private theorem xiPow_lt_thm {R : Type} (CR : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) : ∀ (k : Nat), k < r →
    xiPow CR hr a k = fun i : Fin r => if i.val = k then CR.one else CR.zero
  | 0, _ => rfl
  | k + 1, hk => by
      have hk' : k < r := Nat.lt_of_succ_lt hk
      have ih := xiPow_lt_thm CR hr a k hk'
      change mulXi CR hr a (xiPow CR hr a k) = _
      rw [ih]
      funext i
      unfold mulXi
      dsimp only
      have htop_ne : r - 1 ≠ k := by omega
      rw [if_neg htop_ne, CR.mul_zero]
      split
      · rename_i hi0
        have hi_ne : i.val ≠ k + 1 := by omega
        rw [if_neg hi_ne]
      · rename_i hi0
        rw [CR.add_zero]
        by_cases hik : i.val - 1 = k
        · have hik' : i.val = k + 1 := by omega
          rw [if_pos hik, if_pos hik']
        · have hik' : i.val ≠ k + 1 := by omega
          rw [if_neg hik, if_neg hik']

private theorem xiPow_r_eq_a_thm {R : Type} (CR : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) : xiPow CR hr a r = a := by
  have hr_eq : r = (r - 1) + 1 := by omega
  have h1 : xiPow CR hr a r = mulXi CR hr a (xiPow CR hr a (r - 1)) :=
    congrArg (xiPow CR hr a) hr_eq
  rw [h1, xiPow_lt_thm CR hr a (r - 1) (Nat.sub_lt hr Nat.one_pos)]
  funext i
  unfold mulXi
  dsimp only
  rw [if_pos rfl, CR.mul_one]
  split
  · rfl
  · rename_i hi0
    have hlt : i.val - 1 ≠ r - 1 := by
      have := i.isLt
      omega
    rw [if_neg hlt, CR.zero_add]

private theorem leray_hirsch_prefix {R : Type} (CR : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (f : ProjBundleElem R r) :
    ∀ (m : Nat) (hm : m ≤ r) (i : Fin r),
      pbFinSum CR (fun k : Fin m =>
        pbSmul CR (f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩) (xiPow CR hr a k.val)) i =
      if i.val < m then f i else CR.zero
  | 0, _, i => by
      simp only [pbFinSum, pbZero, Nat.not_lt_zero, ite_false]
  | m + 1, hm, i => by
      simp only [pbFinSum, pbAdd]
      have hm' : m ≤ r := Nat.le_of_succ_le hm
      rw [leray_hirsch_prefix CR hr a f m hm' i]
      have hmlt : m < r := Nat.lt_of_succ_le hm
      rw [xiPow_lt_thm CR hr a m hmlt]
      unfold pbSmul
      dsimp only
      by_cases h1 : i.val < m
      · have hne : i.val ≠ m := Nat.ne_of_lt h1
        have hlt2 : i.val < m + 1 := Nat.lt_succ_of_lt h1
        rw [if_pos h1, if_neg hne, CR.mul_zero, CR.add_zero, if_pos hlt2]
      · by_cases h2 : i.val = m
        · have hlt2 : i.val < m + 1 := by omega
          have heq : (⟨m, hmlt⟩ : Fin r) = i := Fin.ext h2.symm
          rw [if_neg h1, if_pos h2, CR.mul_one, CR.zero_add, heq, if_pos hlt2]
        · have hlt2 : ¬ i.val < m + 1 := by omega
          rw [if_neg h1, if_neg h2, CR.mul_zero, CR.add_zero, if_neg hlt2]

private theorem leray_hirsch_decomp_thm {R : Type} (CR : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (f : ProjBundleElem R r) :
    pbFinSum CR (fun k : Fin r => pbSmul CR (f k) (xiPow CR hr a k.val)) = f := by
  funext i
  have h := leray_hirsch_prefix CR hr a f r (Nat.le_refl r) i
  rw [if_pos i.isLt] at h
  exact h

private theorem chern_relation_thm {R : Type} (CR : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) :
    xiPow CR hr a r =
      pbFinSum CR (fun k : Fin r => pbSmul CR (a k) (xiPow CR hr a k.val)) := by
  rw [xiPow_r_eq_a_thm CR hr a, leray_hirsch_decomp_thm CR hr a a]

/-! ### Part 2: Equivariant Blowup Cohomology Splitting -/

private theorem jPull_blowupPhi_pos {G RX RY RZ : Type} {r : Nat} {hr : 0 < r}
    (D : BlowupCohomData G RX RY RZ r hr) (b : BlowupComp RZ r) (k : Fin (r - 1)) :
    D.jPull (blowupPhi D b) ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = D.HZ.ring.neg (b k) := by
  unfold blowupPhi
  rw [D.self_intersection]
  unfold pbNeg mulXi embedLower
  dsimp only
  have hnotlt : ¬ (r - 1 < r - 1) := Nat.lt_irrefl _
  rw [dif_neg hnotlt, D.HZ.ring.mul_zero]
  have hne0 : k.val + 1 ≠ 0 := Nat.succ_ne_zero k.val
  rw [dif_neg hne0]
  have hksub : k.val + 1 - 1 < r - 1 := by
    have := k.isLt
    omega
  rw [dif_pos hksub, D.HZ.ring.add_zero]
  rfl

private theorem piPush_blowupTheta_thm {G RX RY RZ : Type} {r : Nat} {hr : 0 < r}
    (D : BlowupCohomData G RX RY RZ r hr) (x : RX) (b : BlowupComp RZ r) :
    D.piPush (blowupTheta D x b) = x := by
  unfold blowupTheta blowupPhi
  rw [D.piPush_add, D.piPush_piPull, D.piPush_jPush_lower, D.HX.ring.add_zero]

private theorem blowupPsi_blowupTheta_thm {G RX RY RZ : Type} {r : Nat} {hr : 0 < r}
    (D : BlowupCohomData G RX RY RZ r hr) (x : RX) (b : BlowupComp RZ r) :
    blowupPsi D (blowupTheta D x b) = b := by
  funext k
  unfold blowupPsi
  rw [piPush_blowupTheta_thm]
  unfold blowupTheta
  rw [cr_add_sub_cancel_left D.HY.ring]
  rw [jPull_blowupPhi_pos, cr_neg_neg]

private theorem blowupTheta_inverse_thm {G RX RY RZ : Type} {r : Nat} {hr : 0 < r}
    (D : BlowupCohomData G RX RY RZ r hr) (y : RY) :
    blowupTheta D (D.piPush y) (blowupPsi D y) = y := by
  let y' := blowupTheta D (D.piPush y) (blowupPsi D y)
  have hw_eq : D.HY.ring.sub y' y = D.HY.ring.zero := by
    apply D.blowup_exact
    · unfold CommRingData.sub
      rw [D.piPush_add, D.piPush_neg]
      have h1 : D.piPush y' = D.piPush y := piPush_blowupTheta_thm D (D.piPush y) (blowupPsi D y)
      rw [h1]
      exact cr_add_right_neg D.HX.ring (D.piPush y)
    · intro k
      unfold CommRingData.sub
      rw [D.jPull_add, D.jPull_neg]
      unfold pbAdd pbNeg
      have hjy' : D.jPull y' ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ =
          D.jPull (D.HY.ring.sub y (D.piPull (D.piPush y)))
            ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := by
        change D.jPull (D.HY.ring.add (D.piPull (D.piPush y)) (blowupPhi D (blowupPsi D y))) _ = _
        rw [D.jPull_add]
        unfold pbAdd
        rw [D.jPull_piPull_pos, D.HZ.ring.zero_add, jPull_blowupPhi_pos]
        unfold blowupPsi
        rw [cr_neg_neg]
      have hjy : D.jPull (D.HY.ring.sub y (D.piPull (D.piPush y)))
            ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ =
          D.jPull y ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := by
        unfold CommRingData.sub
        rw [D.jPull_add, D.jPull_neg]
        unfold pbAdd pbNeg
        rw [D.jPull_piPull_pos]
        have hnz : D.HZ.ring.neg D.HZ.ring.zero = D.HZ.ring.zero := by
          apply cr_add_right_cancel D.HZ.ring (c := D.HZ.ring.zero)
          rw [D.HZ.ring.add_left_neg, D.HZ.ring.add_zero]
        rw [hnz, D.HZ.ring.add_zero]
      rw [hjy', hjy]
      exact cr_add_right_neg D.HZ.ring _
  exact cr_sub_eq_zero_imp D.HY.ring hw_eq

private theorem pbPull_embedLower_thm {G RZ : Type} (HZ : CohomRing G RZ) {r : Nat}
    (g : G) (b : BlowupComp RZ r) :
    pbPull HZ g (embedLower HZ.ring b) = embedLower HZ.ring (compPull HZ g b) := by
  funext i
  unfold pbPull embedLower compPull
  split
  · rfl
  · exact HZ.pull_zero g

private theorem blowupPhi_equiv_thm {G RX RY RZ : Type} {r : Nat} {hr : 0 < r}
    (D : BlowupCohomData G RX RY RZ r hr) (g : G) (b : BlowupComp RZ r) :
    D.HY.pull g (blowupPhi D b) = blowupPhi D (compPull D.HZ g b) := by
  unfold blowupPhi
  rw [D.jPush_equiv, pbPull_embedLower_thm]

private theorem blowupTheta_equiv_thm {G RX RY RZ : Type} {r : Nat} {hr : 0 < r}
    (D : BlowupCohomData G RX RY RZ r hr) (g : G) (x : RX) (b : BlowupComp RZ r) :
    D.HY.pull g (blowupTheta D x b) =
      blowupTheta D (D.HX.pull g x) (compPull D.HZ g b) := by
  unfold blowupTheta
  rw [D.HY.pull_add, D.piPull_equiv, blowupPhi_equiv_thm]

private theorem blowupPsi_equiv_thm {G RX RY RZ : Type} {r : Nat} {hr : 0 < r}
    (D : BlowupCohomData G RX RY RZ r hr) (g : G) (y : RY) :
    compPull D.HZ g (blowupPsi D y) = blowupPsi D (D.HY.pull g y) := by
  funext k
  unfold compPull blowupPsi CommRingData.sub
  rw [D.HZ.pull_neg]
  congr 1
  change pbPull D.HZ g (D.jPull (D.HY.ring.add y (D.HY.ring.neg (D.piPull (D.piPush y))))) _ = _
  rw [D.jPull_equiv, D.HY.pull_add, D.HY.pull_neg, D.piPull_equiv, D.piPush_equiv]

private theorem blowup_fixed_locus_thm {G RX RY RZ : Type} {r : Nat} {hr : 0 < r}
    (D : BlowupCohomData G RX RY RZ r hr) (htriv : IsTrivialAction D.HZ) :
    (∀ g b, D.HY.pull g (blowupPhi D b) = blowupPhi D b) ∧
    (∀ g y, D.piPush y = D.HX.ring.zero → D.HY.pull g y = y) ∧
    (∀ g y, D.HY.ring.sub (D.HY.pull g y) y =
      D.piPull (D.HX.ring.sub (D.HX.pull g (D.piPush y)) (D.piPush y))) := by
  have hcomp : ∀ (g : G) (b : BlowupComp RZ r), compPull D.HZ g b = b := fun g b => by
    funext i
    exact htriv g (b i)
  have hphi : ∀ g b, D.HY.pull g (blowupPhi D b) = blowupPhi D b := fun g b => by
    rw [blowupPhi_equiv_thm, hcomp]
  refine ⟨hphi, ?_, ?_⟩
  · intro g y hker
    have hy : y = blowupTheta D (D.piPush y) (blowupPsi D y) :=
      (blowupTheta_inverse_thm D y).symm
    conv => lhs; rw [hy]
    rw [blowupTheta_equiv_thm, hcomp, hker, D.HX.pull_zero, ← hker]
    exact blowupTheta_inverse_thm D y
  · intro g y
    have hy : y = blowupTheta D (D.piPush y) (blowupPsi D y) :=
      (blowupTheta_inverse_thm D y).symm
    have hgy : D.HY.pull g y =
        blowupTheta D (D.HX.pull g (D.piPush y)) (blowupPsi D y) := by
      conv => lhs; rw [hy]
      rw [blowupTheta_equiv_thm, hcomp]
    have hsub_eq : D.HY.ring.sub (D.HY.pull g y) y =
        D.HY.ring.sub (blowupTheta D (D.HX.pull g (D.piPush y)) (blowupPsi D y))
                      (blowupTheta D (D.piPush y) (blowupPsi D y)) := by
      rw [hgy]
      exact congrArg (D.HY.ring.sub _) hy
    rw [hsub_eq]
    unfold blowupTheta
    rw [cr_add_sub_add_cancel_right D.HY.ring]
    unfold CommRingData.sub
    rw [D.piPull_add, D.piPull_neg]

/-! ### Part 3 & 4: Concrete Geometric Witnesses -/

private theorem witness_proj_equiv :
    (∀ g p q, ProjEquiv p q → ProjEquiv (z2ActNormal g p) (z2ActNormal g q)) ∧
    (∃ p : Int × Int, ¬ ProjEquiv (z2ActNormal true p) p) := by
  refine ⟨?_, ⟨(1, 1), by unfold ProjEquiv z2ActNormal; decide⟩⟩
  intro g p q h
  cases g
  · exact h
  · unfold ProjEquiv z2ActNormal at *
    simp only [ite_true]
    rw [Int.mul_neg, Int.mul_neg, h]

private theorem witness_two_pts :
    (∃ f : ProjBundleElem (Int × Int) 3, pbPull twoPtCohomZ2 true f ≠ f) ∧
    (∃ b : BlowupComp (Int × Int) 3, compPull twoPtCohomZ2 true b ≠ b) ∧
    (∀ b : BlowupComp (Int × Int) 3,
      let bPlus : BlowupComp (Int × Int) 3 := fun i => intProdRing.add (b i) (compPull twoPtCohomZ2 true b i)
      let bMinus : BlowupComp (Int × Int) 3 := fun i => intProdRing.sub (b i) (compPull twoPtCohomZ2 true b i)
      compPull twoPtCohomZ2 true bPlus = bPlus ∧
      (∀ i, compPull twoPtCohomZ2 true bMinus i = intProdRing.neg (bMinus i)) ∧
      (∀ i, intProdRing.add (bPlus i) (bMinus i) = intProdRing.add (b i) (b i))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => (1, 0), fun h => ?_⟩
    have h0 := congrFun h ⟨0, by decide⟩
    unfold pbPull twoPtCohomZ2 swapPull at h0
    dsimp only at h0
    exact absurd (congrArg Prod.fst h0) (by decide)
  · refine ⟨fun _ => (1, 0), fun h => ?_⟩
    have h0 := congrFun h ⟨0, by decide⟩
    unfold compPull twoPtCohomZ2 swapPull at h0
    dsimp only at h0
    exact absurd (congrArg Prod.fst h0) (by decide)
  · intro b
    refine ⟨?_, ?_, ?_⟩
    · funext i
      unfold compPull twoPtCohomZ2 swapPull intProdRing
      dsimp only
      exact Prod.ext (Int.add_comm (b i).2 (b i).1) (Int.add_comm (b i).1 (b i).2)
    · intro i
      unfold compPull twoPtCohomZ2 swapPull CommRingData.sub intProdRing
      simp only [ite_true]
      refine Prod.ext ?_ ?_ <;> omega
    · intro i
      unfold compPull twoPtCohomZ2 swapPull CommRingData.sub intProdRing
      simp only [ite_true]
      refine Prod.ext ?_ ?_ <;> omega

/-! ### Part 5: Equivariant Trace Formula -/

private theorem finSum_int_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSum intCommRing f = finSum intCommRing g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
             (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _),
          h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_int_append (m : Nat) :
    ∀ (n : Nat) (f : Fin (m + n) → Int),
      finSum intCommRing f =
        finSum intCommRing (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
        finSum intCommRing (fun j : Fin n => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)
  | 0, f => by
      change finSum intCommRing f = finSum intCommRing (fun i : Fin m => f ⟨i.val, i.isLt⟩) + 0
      rw [Int.add_zero]
      exact finSum_int_congr f _ (fun _ => rfl)
  | n + 1, f => by
      have ih := finSum_int_append m n (fun i : Fin (m + n) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      change finSum intCommRing (fun i : Fin (m + n) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          f ⟨m + n, Nat.lt_succ_self (m + n)⟩ =
        finSum intCommRing (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m (n + 1))⟩) +
        (finSum intCommRing (fun j : Fin n => f ⟨m + j.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.isLt m)⟩) +
          f ⟨m + n, Nat.lt_succ_self (m + n)⟩)
      rw [ih, Int.add_assoc]

private theorem matTrace_directSum {m n : Nat}
    (A : Fin m → Fin m → Int) (B : Fin n → Fin n → Int) :
    matTrace (directSumMat A B) = matTrace A + matTrace B := by
  unfold matTrace
  rw [finSum_int_append m n]
  congr 1
  · apply finSum_int_congr
    intro i
    unfold directSumMat
    rw [dif_pos i.isLt, dif_pos i.isLt]
  · apply finSum_int_congr
    intro j
    unfold directSumMat
    have hnot : ¬ (m + j.val < m) := by omega
    rw [dif_neg hnot, dif_neg hnot]
    have hsub : m + j.val - m = j.val := Nat.add_sub_cancel_left m j.val
    congr 1 <;> exact Fin.ext hsub

private theorem finSum_int_cast {a b : Nat} (h : a = b) (f : Fin a → Int) :
    finSum intCommRing f = finSum intCommRing (fun i : Fin b => f ⟨i.val, h ▸ i.isLt⟩) := by
  cases h
  rfl

private theorem matTrace_copies (n : Nat) (M : Fin n → Fin n → Int) :
    ∀ (k : Nat), matTrace (copiesMat k n M) = (k : Int) * matTrace M
  | 0 => by
      unfold matTrace
      rw [finSum_int_cast (Nat.zero_mul n)]
      change (0 : Int) = (0 : Int) * _
      rw [Int.zero_mul]
  | k + 1 => by
      have ih := matTrace_copies n M k
      unfold matTrace
      rw [finSum_int_cast (Nat.succ_mul k n), finSum_int_append (k * n) n]
      have hleft :
          finSum intCommRing (fun i : Fin (k * n) =>
            copiesMat (k + 1) n M
              ⟨i.val, Nat.succ_mul k n ▸ Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (k * n) n)⟩
              ⟨i.val, Nat.succ_mul k n ▸ Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (k * n) n)⟩) =
          matTrace (copiesMat k n M) := by
        unfold matTrace
        apply finSum_int_congr
        intro i
        unfold copiesMat
        rfl
      have hright :
          finSum intCommRing (fun j : Fin n =>
            copiesMat (k + 1) n M
              ⟨k * n + j.val, Nat.succ_mul k n ▸ Nat.add_lt_add_left j.isLt (k * n)⟩
              ⟨k * n + j.val, Nat.succ_mul k n ▸ Nat.add_lt_add_left j.isLt (k * n)⟩) =
          matTrace M := by
        unfold matTrace
        apply finSum_int_congr
        intro j
        have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
        unfold copiesMat
        rw [dif_pos hn, if_pos rfl]
        have hmod : (k * n + j.val) % n = j.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        congr 1 <;> exact Fin.ext hmod
      rw [hleft, hright, ih]
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
      rfl

private theorem matTrace_idMat : ∀ (n : Nat), matTrace (idMat n) = (n : Int)
  | 0 => rfl
  | n + 1 => by
      have ih := matTrace_idMat n
      unfold matTrace at ih ⊢
      simp only [finSum]
      have hprev :
          finSum intCommRing (fun i : Fin n =>
            idMat (n + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          finSum intCommRing (fun i : Fin n => idMat n i i) := by
        apply finSum_int_congr
        intro i
        unfold idMat
        rfl
      change finSum intCommRing (fun i : Fin n =>
            idMat (n + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          idMat (n + 1) ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ = ((n + 1 : Nat) : Int)
      rw [hprev, ih]
      unfold idMat
      rw [if_pos rfl]
      omega

end OMA.P_mo_135865

open OMA.S_mo_135865 OMA.P_mo_135865 in
theorem OMA.solution : type_of% @OMA.S_mo_135865.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G R H r hr a ha
    refine ⟨pbPull_one_thm H, pbPull_mul_thm H, pbPull_inv_left_thm H, pbPull_inv_right_thm H,
      pbPull_oneRing_thm H, pbPull_add_thm H, pbPull_pbMul_thm H hr a ha,
      fun g => pbPull_xiPow_thm H hr a ha g 1, pbPull_xiPow_thm H hr a ha, pbPull_pPull_thm H,
      chern_relation_thm H.ring hr a, leray_hirsch_decomp_thm H.ring hr a, ?_, ?_⟩
    · intro f₁ f₂ h
      rw [leray_hirsch_decomp_thm H.ring hr a f₁, leray_hirsch_decomp_thm H.ring hr a f₂] at h
      exact h
    · intro htriv g f
      funext i
      exact htriv g (f i)
  · intro G RX RY RZ r hr D
    exact ⟨piPush_blowupTheta_thm D, blowupPsi_blowupTheta_thm D, blowupTheta_inverse_thm D,
      blowupPhi_equiv_thm D, blowupTheta_equiv_thm D, blowupPsi_equiv_thm D,
      blowup_fixed_locus_thm D⟩
  · exact ⟨witness_proj_equiv.1, witness_proj_equiv.2, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact witness_two_pts
  · refine ⟨?_, ?_⟩
    · intro m n k AX AZ
      rw [matTrace_directSum, matTrace_copies]
    · intro m n k AX
      rw [matTrace_directSum, matTrace_copies, matTrace_idMat]
