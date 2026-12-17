import OMAStatements.S_mo_390387

namespace OMA.S_mo_390387

private theorem cycShift_lt {n : Nat} {i : Fin (n + 1)} (h : i.val < n) :
    (cycShift i).val = i.val + 1 :=
  Nat.mod_eq_of_lt (Nat.succ_lt_succ h)

private theorem cycShift_last {n : Nat} {i : Fin (n + 1)} (h : i.val = n) :
    (cycShift i).val = 0 := by
  unfold cycShift
  dsimp only
  rw [h, Nat.mod_self]

private theorem part1_connes_cyclic :
    ∀ (n : Nat) (a b : Nat) (i : Fin (n + 1)),
      cycIter (a + 1) i = cycShift (cycIter a i) ∧
      cycIter a (cycIter b i) = cycIter (a + b) i ∧
      cycIter (n + 1) i = i ∧
      (∀ j : Fin (n + 1),
        cycShift (coface ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i) =
        coface ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (cycShift i)) ∧
      cycShift (coface ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i) =
        coface ⟨0, Nat.zero_lt_succ (n + 1)⟩ i := by
  intro n a b i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    unfold cycIter cycShift
    dsimp only
    rw [Nat.add_mod ((i.val + a) % (n + 1)) 1 (n + 1), Nat.mod_mod,
        ← Nat.add_mod (i.val + a) 1 (n + 1), Nat.add_assoc]
  · apply Fin.ext
    unfold cycIter
    dsimp only
    rw [Nat.add_mod ((i.val + b) % (n + 1)) a (n + 1), Nat.mod_mod,
        ← Nat.add_mod (i.val + b) a (n + 1), Nat.add_assoc, Nat.add_comm b a]
  · apply Fin.ext
    unfold cycIter
    dsimp only
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · intro j
    apply Fin.ext
    refine Decidable.byCases (p := i.val = n) (fun hlast => ?_) (fun hne => ?_)
    · have hnotlt : ¬ (i.val < j.val) := by
        rw [hlast]
        exact Nat.not_lt.mpr (Nat.le_of_lt_succ j.isLt)
      have hcf : coface ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        apply Fin.ext
        unfold coface
        rw [if_neg hnotlt]
        exact congrArg (· + 1) hlast
      rw [hcf, cycShift_last rfl]
      have hcs : cycShift i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (cycShift_last hlast)
      rw [hcs]
      unfold coface
      have h0lt : (0 : Nat) < j.val + 1 := Nat.zero_lt_succ j.val
      simp only [h0lt, ite_true]
    · have hlt_n : i.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hne
      have hcs : (cycShift i).val = i.val + 1 := cycShift_lt hlt_n
      refine Decidable.byCases (p := i.val < j.val) (fun hij => ?_) (fun hij => ?_)
      · have hcfL : coface ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
          apply Fin.ext
          unfold coface
          simp only [hij, ite_true]
        rw [hcfL, cycShift_lt (Nat.lt_succ_of_lt hlt_n)]
        unfold coface
        have hij' : (cycShift i).val < j.val + 1 := by
          rw [hcs]
          exact Nat.succ_lt_succ hij
        rw [if_pos hij']
        exact hcs.symm
      · have hcfL : coface ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
          apply Fin.ext
          unfold coface
          simp only [hij, ite_false]
        rw [hcfL, cycShift_lt (Nat.succ_lt_succ hlt_n)]
        unfold coface
        have hij' : ¬ ((cycShift i).val < j.val + 1) := by
          rw [hcs]
          exact fun h => hij (Nat.lt_of_succ_lt_succ h)
        rw [if_neg hij']
        exact congrArg (· + 1) hcs.symm
  · apply Fin.ext
    have hlt : i.val < n + 1 := i.isLt
    have hcfL : coface ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
      apply Fin.ext
      unfold coface
      simp only [hlt, ite_true]
    rw [hcfL, cycShift_lt hlt]
    unfold coface
    have h0 : ¬ (i.val < 0) := Nat.not_lt_zero i.val
    simp only [h0, ite_false]

private theorem part2_dihedral :
    ∀ (n : Nat) (i : Fin (n + 1)),
      reflOp (reflOp i) = i ∧
      reflOp (cycShift (reflOp (cycShift i))) = i ∧
      (∀ j : Fin (n + 2),
        reflOp (coface j i) = coface (reflOp j) (reflOp i)) ∧
      (∀ (j : Fin (n + 1)) (k : Fin (n + 2)),
        reflOp (codeg j k) = codeg (reflOp j) (reflOp k)) := by
  intro n i
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    exact Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)
  · apply Fin.ext
    refine Decidable.byCases (p := i.val = n) (fun hlast => ?_) (fun hne => ?_)
    · have h1 : cycShift i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (cycShift_last hlast)
      have h2 : reflOp (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        exact Nat.sub_zero n
      have h3 : cycShift (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ :=
        Fin.ext (cycShift_last rfl)
      rw [h1, h2, h3, h2]
      exact hlast.symm
    · have hlt_n : i.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hne
      have h1 : cycShift i = ⟨i.val + 1, Nat.succ_lt_succ hlt_n⟩ := Fin.ext (cycShift_lt hlt_n)
      have hsub_lt : n - (i.val + 1) < n :=
        Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.val) hlt_n) (Nat.zero_lt_succ i.val)
      have h2 : (cycShift (reflOp (cycShift i))).val = (n - (i.val + 1)) + 1 := by
        rw [h1]
        exact cycShift_lt hsub_lt
      show n - (cycShift (reflOp (cycShift i))).val = i.val
      rw [h2]
      have hle1 : 1 ≤ n - i.val := Nat.le_sub_of_add_le (Nat.add_comm 1 i.val ▸ hlt_n)
      have h3 : n - (i.val + 1) + 1 = n - i.val := by
        rw [Nat.sub_add_eq, Nat.sub_add_cancel hle1]
      rw [h3]
      exact Nat.sub_sub_self (Nat.le_of_lt hlt_n)
  · intro j
    apply Fin.ext
    have hi_le : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hj_le : j.val ≤ n + 1 := Nat.le_of_lt_succ j.isLt
    refine Decidable.byCases (p := i.val < j.val) (fun hij => ?_) (fun hij => ?_)
    · have hcfL : (coface j i).val = i.val := by
        unfold coface
        simp only [hij, ite_true]
      have hnotlt : ¬ ((reflOp i).val < (reflOp j).val) := by
        unfold reflOp
        dsimp only
        apply Nat.not_lt.mpr
        have hle_j : j.val ≤ n + 1 := hj_le
        have h1 : n + 1 - j.val + j.val = n + 1 := Nat.sub_add_cancel hle_j
        have h2 : (n - i.val) + (i.val + 1) = n + 1 := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel hi_le]
        have h3 : (n + 1 - j.val) + j.val ≤ (n - i.val) + j.val := by
          rw [h1]
          exact Nat.le_trans (Nat.le_of_eq h2.symm) (Nat.add_le_add_left hij (n - i.val))
        exact Nat.le_of_add_le_add_right h3
      have hcfR : (coface (reflOp j) (reflOp i)).val = (reflOp i).val + 1 := by
        unfold coface
        simp only [hnotlt, ite_false]
      show (n + 1) - (coface j i).val = (coface (reflOp j) (reflOp i)).val
      rw [hcfL, hcfR]
      exact Nat.succ_sub hi_le
    · have hji : j.val ≤ i.val := Nat.le_of_not_lt hij
      have hcfL : (coface j i).val = i.val + 1 := by
        unfold coface
        simp only [hij, ite_false]
      have hltR : (reflOp i).val < (reflOp j).val := by
        unfold reflOp
        dsimp only
        have h1 : (n - i.val) + i.val = n := Nat.sub_add_cancel hi_le
        have h2 : (n + 1 - j.val) + j.val = n + 1 := Nat.sub_add_cancel hj_le
        have h3 : (n - i.val) + i.val < (n + 1 - j.val) + i.val := by
          rw [h1]
          have hstep : n + 1 ≤ (n + 1 - j.val) + i.val :=
            Nat.le_trans (Nat.le_of_eq h2.symm) (Nat.add_le_add_left hji (n + 1 - j.val))
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hstep
        exact Nat.lt_of_add_lt_add_right h3
      have hcfR : (coface (reflOp j) (reflOp i)).val = (reflOp i).val := by
        unfold coface
        simp only [hltR, ite_true]
      show (n + 1) - (coface j i).val = (coface (reflOp j) (reflOp i)).val
      rw [hcfL, hcfR]
      exact Nat.succ_sub_succ_eq_sub n i.val
  · intro j k
    apply Fin.ext
    have hj_le : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    have hk_le : k.val ≤ n + 1 := Nat.le_of_lt_succ k.isLt
    refine Decidable.byCases (p := k.val ≤ j.val) (fun hkj => ?_) (fun hkj => ?_)
    · have hcdL : (codeg j k).val = k.val := by
        unfold codeg
        simp only [hkj, dite_true]
      have hnotle : ¬ ((reflOp k).val ≤ (reflOp j).val) := by
        unfold reflOp
        dsimp only
        apply Nat.not_le.mpr
        have h1 : (n - j.val) + j.val = n := Nat.sub_add_cancel hj_le
        have h2 : (n + 1 - k.val) + k.val = n + 1 := Nat.sub_add_cancel hk_le
        have h3 : (n - j.val) + j.val < (n + 1 - k.val) + j.val := by
          rw [h1]
          have hstep : n + 1 ≤ (n + 1 - k.val) + j.val :=
            Nat.le_trans (Nat.le_of_eq h2.symm) (Nat.add_le_add_left hkj (n + 1 - k.val))
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hstep
        exact Nat.lt_of_add_lt_add_right h3
      have hcdR : (codeg (reflOp j) (reflOp k)).val = (reflOp k).val - 1 := by
        unfold codeg
        simp only [hnotle, dite_false]
      show n - (codeg j k).val = (codeg (reflOp j) (reflOp k)).val
      rw [hcdL, hcdR]
      unfold reflOp
      dsimp only
      have hk_le_n : k.val ≤ n := Nat.le_trans hkj hj_le
      rw [Nat.succ_sub hk_le_n]; rfl
    · have hjk : j.val < k.val := Nat.lt_of_not_ge hkj
      have hcdL : (codeg j k).val = k.val - 1 := by
        unfold codeg
        simp only [hkj, dite_false]
      have hleR : (reflOp k).val ≤ (reflOp j).val := by
        unfold reflOp
        dsimp only
        have h1 : (n + 1 - k.val) + k.val = n + 1 := Nat.sub_add_cancel hk_le
        have h2 : (n - j.val) + (j.val + 1) = n + 1 := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel hj_le]
        have h3 : (n + 1 - k.val) + k.val ≤ (n - j.val) + k.val := by
          rw [h1]
          exact Nat.le_trans (Nat.le_of_eq h2.symm) (Nat.add_le_add_left hjk (n - j.val))
        exact Nat.le_of_add_le_add_right h3
      have hcdR : (codeg (reflOp j) (reflOp k)).val = (reflOp k).val := by
        unfold codeg
        simp only [hleR, dite_true]
      show n - (codeg j k).val = (codeg (reflOp j) (reflOp k)).val
      rw [hcdL, hcdR]
      unfold reflOp
      dsimp only
      have hk_pos : 1 ≤ k.val := Nat.lt_of_le_of_lt (Nat.zero_le j.val) hjk
      have hk_eq : k.val = (k.val - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      calc n - (k.val - 1)
          = (n + 1) - ((k.val - 1) + 1) := (Nat.succ_sub_succ_eq_sub n (k.val - 1)).symm
        _ = (n + 1) - k.val := congrArg ((n + 1) - ·) hk_eq.symm

private theorem part3_zappa_szep :
    ∀ (S G : Type) (mulS : S → S → S) (eS : S) (mulG : G → G → G) (eG : G)
      (actS : G → S → S) (actG : G → S → G),
      (∀ a b c : S, mulS (mulS a b) c = mulS a (mulS b c)) →
      (∀ a : S, mulS eS a = a ∧ mulS a eS = a) →
      (∀ a b c : G, mulG (mulG a b) c = mulG a (mulG b c)) →
      (∀ a : G, mulG eG a = a ∧ mulG a eG = a) →
      (∀ g s1 s2, actS g (mulS s1 s2) = mulS (actS g s1) (actS (actG g s1) s2)) →
      (∀ g s1 s2, actG g (mulS s1 s2) = actG (actG g s1) s2) →
      (∀ g1 g2 s, actS (mulG g1 g2) s = actS g1 (actS g2 s)) →
      (∀ g1 g2 s, actG (mulG g1 g2) s = mulG (actG g1 (actS g2 s)) (actG g2 s)) →
      (∀ s, actS eG s = s ∧ actG eG s = eG) →
      (∀ g, actS g eS = eS ∧ actG g eS = g) →
      (∀ x y z : S × G,
        zsMul mulS mulG actS actG (zsMul mulS mulG actS actG x y) z =
        zsMul mulS mulG actS actG x (zsMul mulS mulG actS actG y z)) ∧
      (∀ x : S × G,
        zsMul mulS mulG actS actG (eS, eG) x = x ∧
        zsMul mulS mulG actS actG x (eS, eG) = x) := by
  intro S G mulS eS mulG eG actS actG hSass hSid hGass hGid h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_⟩
  · intro ⟨s1, g1⟩ ⟨s2, g2⟩ ⟨s3, g3⟩
    unfold zsMul
    dsimp only
    apply Prod.ext
    · rw [h3, h1, hSass]
    · rw [h4, h2, hGass]
  · intro ⟨s, g⟩
    unfold zsMul
    dsimp only
    constructor
    · apply Prod.ext
      · rw [(h5 s).1, (hSid s).1]
      · rw [(h5 s).2, (hGid g).1]
    · apply Prod.ext
      · rw [(h6 g).1, (hSid s).2]
      · rw [(h6 g).2, (hGid g).2]

private theorem part4_order_tower :
    ∀ n : Nat,
      orderDihedral n = 2 * orderCyclic n ∧
      orderCyclic n ∣ orderSym n ∧
      orderSym n ∣ orderHyperoct n ∧
      orderDihedral n ∣ orderHyperoct n := by
  intro n
  refine ⟨rfl, ?_, ?_, ?_⟩
  · cases n with
    | zero => exact ⟨1, rfl⟩
    | succ k => exact ⟨orderSym k, rfl⟩
  · exact ⟨2 ^ (n + 1), Nat.mul_comm (2 ^ (n + 1)) (orderSym n)⟩
  · cases n with
    | zero => exact ⟨1, rfl⟩
    | succ k =>
      refine ⟨2 ^ (k + 1) * orderSym k, ?_⟩
      unfold orderHyperoct orderDihedral
      change 2 ^ (k + 2) * ((k + 2) * orderSym k) = (2 * (k + 2)) * (2 ^ (k + 1) * orderSym k)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ (k + 1)) 2]
      calc 2 * 2 ^ (k + 1) * ((k + 2) * orderSym k)
          = 2 * (2 ^ (k + 1) * ((k + 2) * orderSym k)) := Nat.mul_assoc _ _ _
        _ = 2 * ((k + 2) * (2 ^ (k + 1) * orderSym k)) := by
              rw [← Nat.mul_assoc (2 ^ (k + 1)) (k + 2) (orderSym k),
                  Nat.mul_comm (2 ^ (k + 1)) (k + 2),
                  Nat.mul_assoc (k + 2) (2 ^ (k + 1)) (orderSym k)]
        _ = 2 * (k + 2) * (2 ^ (k + 1) * orderSym k) := (Nat.mul_assoc _ _ _).symm

end OMA.S_mo_390387

theorem OMA.solution : type_of% @OMA.S_mo_390387.main :=
  ⟨OMA.S_mo_390387.part1_connes_cyclic,
   OMA.S_mo_390387.part2_dihedral,
   OMA.S_mo_390387.part3_zappa_szep,
   OMA.S_mo_390387.part4_order_tower⟩
