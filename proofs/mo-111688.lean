import OMAStatements.S_mo_111688

open OMA.S_mo_111688

private lemma add_map_zero {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : ∀ x y : M, f (x + y) = f x + f y) : f 0 = 0 := by
  have h1 : f 0 + f 0 = f 0 := by
    rw [← hf 0 0, add_zero]
  have h2 : (f 0 + f 0) + -(f 0) = f 0 + -(f 0) := congrArg (· + -(f 0)) h1
  rw [add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

private lemma add_add_add_comm_pure {A : Type} [AddCommGroup A] (p q r s : A) :
    (p + q) + (r + s) = (p + r) + (q + s) := by
  rw [add_assoc p q (r + s), ← add_assoc q r s, add_comm q r, add_assoc r q s,
    ← add_assoc p r (q + s)]

private lemma mixed_sq_cancel {M : Type} [AddCommGroup M] {b B : M → M}
    (hb_add : ∀ x y : M, b (x + y) = b x + b y)
    (hB_add : ∀ x y : M, B (x + y) = B x + B y)
    (hb2 : ∀ x : M, b (b x) = 0)
    (hB2 : ∀ x : M, B (B x) = 0)
    (hbB : ∀ x : M, b (B x) + B (b x) = 0)
    (x y z : M) :
    b (b x + B y) + B (b y + B z) = 0 := by
  rw [hb_add, hB_add, hb2, hB2, zero_add, add_zero, hbB]

theorem OMA.solution : type_of% @OMA.S_mo_111688.main := by
  intro M _ HM b B hM
  rcases hM with ⟨⟨h0, hadd, _⟩, hb_add, hB_add, hb_deg, hB_deg, hb2, hB2, hbB⟩
  have hb0 : b 0 = 0 := add_map_zero hb_add
  have hB0 : B 0 = 0 := add_map_zero hB_add
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- (1) Chain complex structure for CC^-, CC^per, and CC
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n x hx k
      cases k with
      | zero =>
        have hdeg : n - 1 + 2 * Int.ofNat 0 = (n + 2 * Int.ofNat 0) - 1 := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hdeg]
        exact hb_deg _ _ (hx 0)
      | succ k =>
        change HM (n - 1 + 2 * Int.ofNat (k + 1)) (b (x (k + 1)) + B (x k))
        have h1 : n - 1 + 2 * Int.ofNat (k + 1) = (n + 2 * Int.ofNat (k + 1)) - 1 := by
          simp only [Int.ofNat_eq_natCast]; omega
        have h2 : n - 1 + 2 * Int.ofNat (k + 1) = (n + 2 * Int.ofNat k) + 1 := by
          simp only [Int.ofNat_eq_natCast]; omega
        apply hadd
        · rw [h1]
          exact hb_deg _ _ (hx (k + 1))
        · rw [h2]
          exact hB_deg _ _ (hx k)
    · intro x k
      cases k with
      | zero =>
        exact hb2 (x 0)
      | succ k =>
        cases k with
        | zero =>
          change b (b (x 1) + B (x 0)) + B (b (x 0)) = 0
          rw [hb_add, hb2, zero_add, hbB]
        | succ k =>
          change b (b (x (k + 2)) + B (x (k + 1))) + B (b (x (k + 1)) + B (x k)) = 0
          exact mixed_sq_cancel hb_add hB_add hb2 hB2 hbB (x (k + 2)) (x (k + 1)) (x k)
    · intro n x ⟨hx_deg, K, hK⟩
      refine ⟨?_, K, ?_⟩
      · intro k
        change HM (n - 1 + 2 * k) (b (x k) + B (x (k - 1)))
        have h1 : n - 1 + 2 * k = (n + 2 * k) - 1 := by omega
        have h2 : n - 1 + 2 * k = (n + 2 * (k - 1)) + 1 := by omega
        apply hadd
        · rw [h1]
          exact hb_deg _ _ (hx_deg k)
        · rw [h2]
          exact hB_deg _ _ (hx_deg (k - 1))
      · intro k hk
        change b (x k) + B (x (k - 1)) = 0
        have hk1 : k < K := by omega
        have hk2 : k - 1 < K := by omega
        rw [hK k hk1, hK (k - 1) hk2, hb0, hB0, add_zero]
    · intro x k
      change b (b (x k) + B (x (k - 1))) + B (b (x (k - 1)) + B (x (k - 1 - 1))) = 0
      exact mixed_sq_cancel hb_add hB_add hb2 hB2 hbB (x k) (x (k - 1)) (x (k - 1 - 1))
    · intro n y ⟨hy_deg, J, hJ⟩
      refine ⟨?_, J, ?_⟩
      · intro j
        change HM (n - 1 - 2 * Int.ofNat j) (b (y j) + B (y (j + 1)))
        have h1 : n - 1 - 2 * Int.ofNat j = (n - 2 * Int.ofNat j) - 1 := by
          simp only [Int.ofNat_eq_natCast]; omega
        have h2 : n - 1 - 2 * Int.ofNat j = (n - 2 * Int.ofNat (j + 1)) + 1 := by
          simp only [Int.ofNat_eq_natCast]; omega
        apply hadd
        · rw [h1]
          exact hb_deg _ _ (hy_deg j)
        · rw [h2]
          exact hB_deg _ _ (hy_deg (j + 1))
      · intro j hj
        change b (y j) + B (y (j + 1)) = 0
        have hj2 : J ≤ j + 1 := by omega
        rw [hJ j hj, hJ (j + 1) hj2, hb0, hB0, add_zero]
    · intro y j
      change b (b (y j) + B (y (j + 1))) + B (b (y (j + 1)) + B (y (j + 1 + 1))) = 0
      exact mixed_sq_cancel hb_add hB_add hb2 hB2 hbB (y j) (y (j + 1)) (y (j + 1 + 1))
  -- (2) Two-periodicity isomorphism on CC^per
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro n x ⟨hx_deg, K, hK⟩
      refine ⟨?_, K + 1, ?_⟩
      · intro k
        change HM (n - 2 + 2 * k) (x (k - 1))
        have hdeg : n - 2 + 2 * k = n + 2 * (k - 1) := by omega
        rw [hdeg]
        exact hx_deg (k - 1)
      · intro k hk
        exact hK (k - 1) (by omega)
    · intro n x ⟨hx_deg, K, hK⟩
      refine ⟨?_, K - 1, ?_⟩
      · intro k
        change HM (n + 2 * k) (x (k + 1))
        have hdeg : n + 2 * k = n - 2 + 2 * (k + 1) := by omega
        rw [hdeg]
        exact hx_deg (k + 1)
      · intro k hk
        exact hK (k + 1) (by omega)
    · intro x k
      rfl
    · intro x k
      constructor
      · change x (k + 1 - 1) = x k
        rw [Int.add_sub_cancel]
      · change x (k - 1 + 1) = x k
        rw [Int.sub_add_cancel]
  -- (3) Short exact sequence 0 -> CC^-_n(M) -> CC^per_n(M) -> CC_{n-2}(M) -> 0
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n x hx
      refine ⟨?_, 0, ?_⟩
      · intro k
        change HM (n + 2 * k) (if 0 ≤ k then x k.toNat else 0)
        rcases Decidable.em (0 ≤ k) with hk | hk
        · rw [if_pos hk]
          have hdeg : n + 2 * k = n + 2 * Int.ofNat k.toNat := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [hdeg]
          exact hx k.toNat
        · rw [if_neg hk]
          exact h0 _
      · intro k hk
        change (if 0 ≤ k then x k.toNat else 0) = 0
        have hnot : ¬ (0 ≤ k) := by omega
        rw [if_neg hnot]
    · intro x k
      change (if 0 ≤ k then diffNeg b B x k.toNat else 0) =
        b (if 0 ≤ k then x k.toNat else 0) + B (if 0 ≤ k - 1 then x (k - 1).toNat else 0)
      rcases Decidable.em (0 ≤ k) with hk | hk
      · rcases Decidable.em (k = 0) with hk0 | hk0
        · subst hk0
          have h0le : (0 : Int) ≤ 0 := by omega
          have hnot : ¬ ((0 : Int) ≤ 0 - 1) := by omega
          rw [if_pos h0le, if_pos h0le, if_neg hnot, hB0, add_zero]
          rfl
        · have hk1 : 0 ≤ k - 1 := by omega
          have hsucc : k.toNat = (k - 1).toNat + 1 := by omega
          rw [if_pos hk, if_pos hk, if_pos hk1, hsucc]
          rfl
      · have hk1 : ¬ (0 ≤ k - 1) := by omega
        rw [if_neg hk, if_neg hk, if_neg hk1, hb0, hB0, add_zero]
    · intro x₁ x₂ h k
      have hk := h (Int.ofNat k)
      change (if 0 ≤ Int.ofNat k then x₁ (Int.ofNat k).toNat else 0) =
        (if 0 ≤ Int.ofNat k then x₂ (Int.ofNat k).toNat else 0) at hk
      have hge : 0 ≤ Int.ofNat k := by simp only [Int.ofNat_eq_natCast]; omega
      rw [if_pos hge, if_pos hge] at hk
      exact hk
    · intro n x ⟨hx_deg, K, hK⟩
      refine ⟨?_, (-K).toNat, ?_⟩
      · intro j
        change HM (n - 2 - 2 * Int.ofNat j) (x (-1 - Int.ofNat j))
        have hdeg : n - 2 - 2 * Int.ofNat j = n + 2 * (-1 - Int.ofNat j) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hdeg]
        exact hx_deg (-1 - Int.ofNat j)
      · intro j hj
        exact hK (-1 - Int.ofNat j) (by simp only [Int.ofNat_eq_natCast]; omega)
    · intro x j
      change b (x (-1 - Int.ofNat j)) + B (x (-1 - Int.ofNat j - 1)) =
        b (x (-1 - Int.ofNat j)) + B (x (-1 - Int.ofNat (j + 1)))
      have hidx : (-1 - Int.ofNat j - 1 : Int) = -1 - Int.ofNat (j + 1) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hidx]
    · intro n y ⟨hy_deg, J, hJ⟩
      refine ⟨fun k => if k < 0 then y (-1 - k).toNat else 0, ⟨?_, -Int.ofNat J, ?_⟩, ?_⟩
      · intro k
        dsimp only
        rcases Decidable.em (k < 0) with hk | hk
        · rw [if_pos hk]
          have hdeg : n + 2 * k = n - 2 - 2 * Int.ofNat (-1 - k).toNat := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [hdeg]
          exact hy_deg (-1 - k).toNat
        · rw [if_neg hk]
          exact h0 _
      · intro k hk
        dsimp only
        have hlt : k < 0 := by simp only [Int.ofNat_eq_natCast] at hk; omega
        have hj : J ≤ (-1 - k).toNat := by simp only [Int.ofNat_eq_natCast] at hk; omega
        rw [if_pos hlt]
        exact hJ (-1 - k).toNat hj
      · intro j
        change (if -1 - Int.ofNat j < 0 then y (-1 - (-1 - Int.ofNat j)).toNat else 0) = y j
        have hlt : (-1 - Int.ofNat j : Int) < 0 := by simp only [Int.ofNat_eq_natCast]; omega
        have hidx : (-1 - (-1 - Int.ofNat j)).toNat = j := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [if_pos hlt, hidx]
    · intro n x ⟨hx_deg, _, _⟩
      constructor
      · intro hproj
        refine ⟨fun k => x (Int.ofNat k), ?_, ?_⟩
        · intro k
          exact hx_deg (Int.ofNat k)
        · intro k
          change (if 0 ≤ k then x (Int.ofNat k.toNat) else 0) = x k
          rcases Decidable.em (0 ≤ k) with hk | hk
          · rw [if_pos hk]
            have heq : Int.ofNat k.toNat = k := by simp only [Int.ofNat_eq_natCast]; omega
            rw [heq]
          · rw [if_neg hk]
            have heq : -1 - Int.ofNat (-1 - k).toNat = k := by
              simp only [Int.ofNat_eq_natCast]; omega
            rw [← heq]
            exact (hproj (-1 - k).toNat).symm
      · rintro ⟨z, _, hz⟩ j
        change x (-1 - Int.ofNat j) = 0
        rw [← hz (-1 - Int.ofNat j)]
        change (if 0 ≤ (-1 - Int.ofNat j : Int) then z (-1 - Int.ofNat j).toNat else 0) = 0
        have hnot : ¬ (0 ≤ (-1 - Int.ofNat j : Int)) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [if_neg hnot]
  -- (4) Exact sequences 0 -> CC^-_{n+2} -> CC^-_n -> M_n -> 0 and Connes SBI
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n x hx k
      cases k with
      | zero => exact h0 _
      | succ k =>
        change HM (n + 2 * Int.ofNat (k + 1)) (x k)
        have hdeg : n + 2 * Int.ofNat (k + 1) = n + 2 + 2 * Int.ofNat k := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hdeg]
        exact hx k
    · intro x k
      cases k with
      | zero =>
        change 0 = b 0
        exact hb0.symm
      | succ k =>
        cases k with
        | zero =>
          change b (x 0) = b (x 0) + B 0
          rw [hB0, add_zero]
        | succ k =>
          rfl
    · intro n x hx
      constructor
      · intro hx0
        refine ⟨fun k => x (k + 1), ?_, ?_⟩
        · intro k
          have hdeg : n + 2 + 2 * Int.ofNat k = n + 2 * Int.ofNat (k + 1) := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [hdeg]
          exact hx (k + 1)
        · intro k
          cases k with
          | zero => exact hx0.symm
          | succ k => rfl
      · rintro ⟨z, _, hz⟩
        rw [← hz 0]
        rfl
    · intro n m hm
      refine ⟨⟨?_, 1, ?_⟩, ?_⟩
      · intro j
        cases j with
        | zero =>
          have hdeg : n - 2 * Int.ofNat 0 = n := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [hdeg]
          exact hm
        | succ j => exact h0 _
      · intro j hj
        cases j with
        | zero => omega
        | succ j => rfl
      · intro j
        cases j with
        | zero =>
          change b m = b m + B 0
          rw [hB0, add_zero]
        | succ j =>
          change 0 = b 0 + B 0
          rw [hb0, hB0, add_zero]
    · intro n y ⟨hy_deg, J, hJ⟩
      refine ⟨⟨?_, J, ?_⟩, ?_, ?_⟩
      · intro j
        change HM (n - 2 - 2 * Int.ofNat j) (y (j + 1))
        have hdeg : n - 2 - 2 * Int.ofNat j = n - 2 * Int.ofNat (j + 1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hdeg]
        exact hy_deg (j + 1)
      · intro j hj
        exact hJ (j + 1) (by omega)
      · intro j
        rfl
      · constructor
        · intro hshift
          refine ⟨y 0, ?_, ?_⟩
          · have hdeg : n = n - 2 * Int.ofNat 0 := by
              simp only [Int.ofNat_eq_natCast]; omega
            rw [hdeg]
            exact hy_deg 0
          · intro j
            cases j with
            | zero => rfl
            | succ j => exact (hshift j).symm
        · rintro ⟨m, _, hm⟩ j
          change y (j + 1) = 0
          rw [← hm (j + 1)]
          rfl
  -- (5) Mixed-complex functoriality and Cartan-Goodwillie homotopy invariance on CC^per
  · constructor
    · intro N _ HN bN BN f ⟨hf_add, hf_deg, hf_b, hf_B⟩
      have hf0 : f 0 = 0 := add_map_zero hf_add
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro n x hx k
        exact hf_deg _ _ (hx k)
      · intro x k
        cases k with
        | zero => exact hf_b (x 0)
        | succ k =>
          change f (b (x (k + 1)) + B (x k)) = bN (f (x (k + 1))) + BN (f (x k))
          rw [hf_add, hf_b, hf_B]
      · intro n x ⟨hx_deg, K, hK⟩
        refine ⟨fun k => hf_deg _ _ (hx_deg k), K, fun k hk => ?_⟩
        change f (x k) = 0
        rw [hK k hk, hf0]
      · intro x k
        change f (b (x k) + B (x (k - 1))) = bN (f (x k)) + BN (f (x (k - 1)))
        rw [hf_add, hf_b, hf_B]
      · intro x j
        rfl
    · intro ι L ⟨hι_add, hι_deg, hι_b, hι_B⟩
      have hι0 : ι 0 = 0 := add_map_zero hι_add
      constructor
      · intro n x ⟨hx_deg, K, hK⟩
        refine ⟨?_, K - 1, ?_⟩
        · intro k
          change HM (n + 1 + 2 * k) (ι (x (k + 1)))
          have hdeg : n + 1 + 2 * k = (n + 2 * (k + 1)) - 1 := by omega
          rw [hdeg]
          exact hι_deg _ _ (hx_deg (k + 1))
        · intro k hk
          change ι (x (k + 1)) = 0
          rw [hK (k + 1) (by omega), hι0]
      · intro x k
        change (b (ι (x (k + 1))) + B (ι (x (k - 1 + 1)))) +
          ι (b (x (k + 1)) + B (x (k + 1 - 1))) = L (x k)
        rw [Int.sub_add_cancel, Int.add_sub_cancel, hι_add,
          add_add_add_comm_pure, hι_b, hι_B, zero_add]
