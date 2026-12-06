import OMAStatements.S_mo_284300

theorem OMA.solution : type_of% @OMA.S_mo_284300.main := by
  intro n d m _ _ _ H _ hrank
  classical
  let S : Finset (OMA.S_mo_284300.V n) := (Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0
  have h1 : m * ∑ k ∈ Finset.Icc m d, OMA.S_mo_284300.t H k ≤
      ∑ k ∈ Finset.Icc m d, ∑ x ∈ S.filter (fun x => OMA.S_mo_284300.mult H x = k),
        OMA.S_mo_284300.mult H x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
    have hsum : ∑ x ∈ S.filter (fun x => OMA.S_mo_284300.mult H x = k),
        OMA.S_mo_284300.mult H x = OMA.S_mo_284300.t H k * k := by
      calc
        ∑ x ∈ S.filter (fun x => OMA.S_mo_284300.mult H x = k), OMA.S_mo_284300.mult H x
            = ∑ _x ∈ S.filter (fun x => OMA.S_mo_284300.mult H x = k), k :=
              Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = (S.filter (fun x => OMA.S_mo_284300.mult H x = k)).card * k := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = OMA.S_mo_284300.t H k * k := by
              congr 1
    rw [hsum, mul_comm (OMA.S_mo_284300.t H k) k]
    exact Nat.mul_le_mul_right _ hmk
  have h2 : ∑ k ∈ Finset.Icc m d, ∑ x ∈ S.filter (fun x => OMA.S_mo_284300.mult H x = k),
      OMA.S_mo_284300.mult H x ≤ ∑ x ∈ S, OMA.S_mo_284300.mult H x := by
    have hsub : Finset.Icc m d ⊆ Finset.range (d + 1) := by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun k =>
      ∑ x ∈ S.filter (fun x => OMA.S_mo_284300.mult H x = k), OMA.S_mo_284300.mult H x)
    have hfib : ∑ k ∈ Finset.range (d + 1),
        ∑ x ∈ S.filter (fun x => OMA.S_mo_284300.mult H x = k), OMA.S_mo_284300.mult H x =
        ∑ x ∈ S, OMA.S_mo_284300.mult H x := by
      refine Finset.sum_fiberwise_of_maps_to (fun x _ => ?_) _
      rw [Finset.mem_range]
      have hcard_le : OMA.S_mo_284300.mult H x ≤ d := by
        simpa [OMA.S_mo_284300.mult, Fintype.card_fin] using
          Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun i => x ∈ H i)
      exact Nat.lt_succ_of_le hcard_le
    exact hfib ▸ hle
  have h3 : ∑ x ∈ S, OMA.S_mo_284300.mult H x = d * (2 ^ n - 1) := by
    have hswap : ∑ x ∈ S, OMA.S_mo_284300.mult H x =
        ∑ i : Fin d, (S.filter (fun x => x ∈ H i)).card := by
      have hmult : ∀ x, OMA.S_mo_284300.mult H x = ∑ i : Fin d, if x ∈ H i then 1 else 0 := by
        intro x
        rw [OMA.S_mo_284300.mult, Finset.card_filter]
      simp_rw [hmult]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter]
    rw [hswap]
    have hterm : ∀ i : Fin d, (S.filter (fun x => x ∈ H i)).card = 2 ^ n - 1 := by
      intro i
      have heq : S.filter (fun x => x ∈ H i) =
          ((Finset.univ : Finset (OMA.S_mo_284300.V n)).filter (fun x => x ∈ H i)).erase 0 := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        tauto
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, (H i).zero_mem⟩)]
      have hcard_Hi : ((Finset.univ : Finset (OMA.S_mo_284300.V n)).filter (fun x => x ∈ H i)).card =
          2 ^ n := by
        have h1 : ((Finset.univ : Finset (OMA.S_mo_284300.V n)).filter (fun x => x ∈ H i)).card =
            Fintype.card (H i) := by
          symm
          exact Fintype.card_subtype (fun x : OMA.S_mo_284300.V n => x ∈ H i)
        rw [h1, Module.card_eq_pow_finrank (K := ZMod 2), hrank i, ZMod.card]
      rw [hcard_Hi]
    simp [hterm]
  exact h1.trans (h2.trans_eq h3)
