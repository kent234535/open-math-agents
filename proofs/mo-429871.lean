import OMAStatements.S_mo_429871

/-!
# Proof of mo-429871 (Configurations with at most two live cells die out in one step)

For any cell `x : ℤ × ℤ`, `liveNeighbours C x` counts a subset of `C.erase x`, so
- if `x ∉ C`, then `liveNeighbours C x ≤ C.card ≤ 2 < 3`;
- if `x ∈ C`, then `liveNeighbours C x ≤ (C.erase x).card = C.card - 1 ≤ 1 < 2`.
Hence `IsAliveNext C x` cannot hold for any `x`.
-/

namespace OMA.P_mo_429871

theorem main_proof : type_of% @OMA.S_mo_429871.main := by
  intro C hC x h_alive
  have hle : OMA.S_mo_429871.liveNeighbours C x ≤ C.card :=
    Finset.card_filter_le _ _
  rcases h_alive with ⟨hx, h23⟩ | ⟨_, h3⟩
  · have hsub :
        C.filter (fun y => y ≠ x ∧ |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1) ⊆ C.erase x := by
      intro y hy
      rw [Finset.mem_filter] at hy
      exact Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩
    have hle1 : OMA.S_mo_429871.liveNeighbours C x ≤ (C.erase x).card :=
      Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at hle1
    omega
  · omega

end OMA.P_mo_429871

theorem OMA.solution : type_of% @OMA.S_mo_429871.main :=
  OMA.P_mo_429871.main_proof
