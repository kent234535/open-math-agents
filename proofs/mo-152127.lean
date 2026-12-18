import OMAStatements.S_mo_152127

namespace OMA.P_mo_152127

open OMA.S_mo_152127

/-! ### Part 1: Kodaira–Néron Classification & Reduction Criterion -/

private theorem nonSplit_tamagawa_bounds (f : KodairaFiber) (h : ¬ isSplitMult f) :
    1 ≤ tamagawaOf f ∧ tamagawaOf f ≤ 4 := by
  cases f with
  | good => exact ⟨by decide, by decide⟩
  | multSplit _ _ => exact False.elim (h trivial)
  | multNonsplit n _ =>
      dsimp only [tamagawaOf]
      split <;> exact ⟨by decide, by decide⟩
  | addII => exact ⟨by decide, by decide⟩
  | addIII => exact ⟨by decide, by decide⟩
  | addIV split =>
      cases split <;> exact ⟨by decide, by decide⟩
  | addI0Star roots =>
      rcases roots with ⟨v, hv⟩
      match v, hv with
      | 0, _ => dsimp only [tamagawaOf]; exact ⟨by decide, by decide⟩
      | 1, _ => dsimp only [tamagawaOf]; exact ⟨by decide, by decide⟩
      | 2, _ => dsimp only [tamagawaOf]; exact ⟨by decide, by decide⟩
  | addInStar split =>
      cases split <;> exact ⟨by decide, by decide⟩
  | addIVStar split =>
      cases split <;> exact ⟨by decide, by decide⟩
  | addIIIStar => exact ⟨by decide, by decide⟩
  | addIIStar => exact ⟨by decide, by decide⟩

private theorem not_dvd_of_le_four {p c : Nat} (hp : 5 ≤ p) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    ¬ (p ∣ c) := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => omega
  | succ k' =>
      have hge : p ≤ p * (k' + 1) := by
        rw [Nat.mul_succ]
        omega
      omega

private theorem tamagawaProd_dvd_iff (p : Nat) (fibers : List KodairaFiber)
    (hp : IsPrime p) (hp5 : 5 ≤ p) :
    p ∣ tamagawaProd fibers ↔
      ∃ (n : Nat) (hn : 1 ≤ n), InList (KodairaFiber.multSplit n hn) fibers ∧ p ∣ n := by
  induction fibers with
  | nil =>
      constructor
      · intro hdiv
        exfalso
        exact not_dvd_of_le_four hp5 (by decide) (by decide) hdiv
      · rintro ⟨_, _, hin, _⟩
        exact False.elim hin
  | cons f fs ih =>
      constructor
      · intro hdiv
        cases hp.2 (tamagawaOf f) (tamagawaProd fs) hdiv with
        | inl hf =>
            cases f with
            | multSplit n hn =>
                exact ⟨n, hn, Or.inl rfl, hf⟩
            | good =>
                exact False.elim (not_dvd_of_le_four hp5 (by decide) (by decide) hf)
            | multNonsplit m hm =>
                have hb := nonSplit_tamagawa_bounds (.multNonsplit m hm) (fun h => h)
                exact False.elim (not_dvd_of_le_four hp5 hb.1 hb.2 hf)
            | addII =>
                exact False.elim (not_dvd_of_le_four hp5 (by decide) (by decide) hf)
            | addIII =>
                exact False.elim (not_dvd_of_le_four hp5 (by decide) (by decide) hf)
            | addIV s =>
                have hb := nonSplit_tamagawa_bounds (.addIV s) (fun h => h)
                exact False.elim (not_dvd_of_le_four hp5 hb.1 hb.2 hf)
            | addI0Star r =>
                have hb := nonSplit_tamagawa_bounds (.addI0Star r) (fun h => h)
                exact False.elim (not_dvd_of_le_four hp5 hb.1 hb.2 hf)
            | addInStar s =>
                have hb := nonSplit_tamagawa_bounds (.addInStar s) (fun h => h)
                exact False.elim (not_dvd_of_le_four hp5 hb.1 hb.2 hf)
            | addIVStar s =>
                have hb := nonSplit_tamagawa_bounds (.addIVStar s) (fun h => h)
                exact False.elim (not_dvd_of_le_four hp5 hb.1 hb.2 hf)
            | addIIIStar =>
                exact False.elim (not_dvd_of_le_four hp5 (by decide) (by decide) hf)
            | addIIStar =>
                exact False.elim (not_dvd_of_le_four hp5 (by decide) (by decide) hf)
        | inr hfs =>
            rcases ih.mp hfs with ⟨n, hn, hin, hpn⟩
            exact ⟨n, hn, Or.inr hin, hpn⟩
      · rintro ⟨n, hn, hin, hpn⟩
        cases hin with
        | inl heq =>
            rw [← heq]
            exact Nat.dvd_mul_right_of_dvd hpn (tamagawaProd fs)
        | inr hin' =>
            have hfs : p ∣ tamagawaProd fs := ih.mpr ⟨n, hn, hin', hpn⟩
            exact Nat.dvd_mul_left_of_dvd hfs (tamagawaOf f)


end OMA.P_mo_152127

open OMA.S_mo_152127 OMA.P_mo_152127

theorem OMA.solution : type_of% @OMA.S_mo_152127.main := by
  intro p fs hp hp5
  have test := tamagawaProd_dvd_iff p fs hp hp5
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h n hn hmem hdiv
    exact h (test.mpr ⟨n, hn, hmem, hdiv⟩)
  · intro h hd
    obtain ⟨n, hn, hmem, hdiv⟩ := test.mp hd
    exact h n hn hmem hdiv
  · intro h hd
    obtain ⟨n, hn, hmem, hdiv⟩ := test.mp hd
    exact Nat.not_le_of_lt (h n hn hmem) (Nat.le_of_dvd hn hdiv)
  · intro h hd
    obtain ⟨n, hn, hmem, _⟩ := test.mp hd
    exact h (.multSplit n hn) hmem trivial
