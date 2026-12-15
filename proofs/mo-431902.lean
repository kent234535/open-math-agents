import OMAStatements.S_mo_431902

open OMA.S_mo_431902

private def isoRefl (A : Type) : Iso A A where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl

private def isoTrans {A B C : Type} (e₁ : Iso A B) (e₂ : Iso B C) : Iso A C where
  toFun a := e₂.toFun (e₁.toFun a)
  invFun c := e₁.invFun (e₂.invFun c)
  left_inv a := by
    show e₁.invFun (e₂.invFun (e₂.toFun (e₁.toFun a))) = a
    rw [e₂.left_inv, e₁.left_inv]
  right_inv c := by
    show e₂.toFun (e₁.toFun (e₁.invFun (e₂.invFun c))) = c
    rw [e₁.right_inv, e₂.right_inv]

private theorem diff_vanish_of_rowConcentrated
    (SS : SpectralSequence) (n r : Nat) (hr : 2 ≤ r)
    (hconc : RowConcentrated SS r (2 * (n : Int)))
    (p q : Int) (x : SS.E r p q) :
    SS.d r p q x = SS.zero r (p + (r : Int)) (q + 1 - (r : Int)) := by
  by_cases hq : q = 2 * (n : Int)
  · have htarget : q + 1 - (r : Int) ≠ 2 * (n : Int) := by omega
    exact hconc (p + (r : Int)) (q + 1 - (r : Int)) htarget (SS.d r p q x)
  · have hx : x = SS.zero r p q := hconc p q hq x
    rw [hx, SS.d_zero]

private theorem spectral_degen_step
    (SS : SpectralSequence) (n r : Nat) (hr : 2 ≤ r)
    (hconc : RowConcentrated SS r (2 * (n : Int))) :
    RowConcentrated SS (r + 1) (2 * (n : Int)) ∧
    (∀ p q, Nonempty (Iso (SS.E r p q) (SS.E (r + 1) p q))) := by
  have hiso : ∀ p q, Nonempty (Iso (SS.E r p q) (SS.E (r + 1) p q)) := by
    intro p q
    refine ⟨SS.pageStep r p q (p - (r : Int)) (q - 1 + (r : Int)) hr (by omega) (by omega) ?_ ?_⟩
    · intro a
      exact diff_vanish_of_rowConcentrated SS n r hr hconc p q a
    · intro b
      exact diff_vanish_of_rowConcentrated SS n r hr hconc (p - (r : Int)) (q - 1 + (r : Int)) b
  refine ⟨?_, hiso⟩
  intro p q hq x
  rcases hiso p q with ⟨e⟩
  have h1 : e.invFun x = SS.zero r p q := hconc p q hq (e.invFun x)
  have h2 : e.invFun (SS.zero (r + 1) p q) = SS.zero r p q :=
    hconc p q hq (e.invFun (SS.zero (r + 1) p q))
  have hinv : e.invFun x = e.invFun (SS.zero (r + 1) p q) := h1.trans h2.symm
  calc
    x = e.toFun (e.invFun x) := (e.right_inv x).symm
    _ = e.toFun (e.invFun (SS.zero (r + 1) p q)) := congrArg e.toFun hinv
    _ = SS.zero (r + 1) p q := e.right_inv (SS.zero (r + 1) p q)

private theorem spectral_degen
    (n : Nat) (SS : SpectralSequence)
    (h2 : RowConcentrated SS 2 (2 * (n : Int))) :
    ∀ k : Nat,
      RowConcentrated SS (2 + k) (2 * (n : Int)) ∧
      (∀ p q (x : SS.E (2 + k) p q),
        SS.d (2 + k) p q x = SS.zero (2 + k) (p + ((2 + k : Nat) : Int)) (q + 1 - ((2 + k : Nat) : Int))) ∧
      (∀ p q, Nonempty (Iso (SS.E 2 p q) (SS.E (2 + k) p q))) := by
  intro k
  induction k with
  | zero =>
    refine ⟨h2, ?_, fun p q => ⟨isoRefl (SS.E 2 p q)⟩⟩
    intro p q x
    exact diff_vanish_of_rowConcentrated SS n 2 (Nat.le_refl 2) h2 p q x
  | succ k ih =>
    rcases ih with ⟨hconc_k, _, hiso_k⟩
    have hk : 2 ≤ 2 + k := Nat.le_add_right 2 k
    have hstep := spectral_degen_step SS n (2 + k) hk hconc_k
    rcases hstep with ⟨hconc_succ, hiso_step⟩
    refine ⟨hconc_succ, ?_, ?_⟩
    · intro p q x
      exact diff_vanish_of_rowConcentrated SS n (2 + (k + 1)) (by omega) hconc_succ p q x
    · intro p q
      rcases hiso_k p q with ⟨e₁⟩
      rcases hiso_step p q with ⟨e₂⟩
      exact ⟨isoTrans e₁ e₂⟩

private theorem bm_duality_iso
    (n : Nat) (D : BMDualitySystem n) (p : Int) :
    (∀ c : D.HbmB p, D.sUpper p (D.fUpper p c) = c) ∧
    (∀ γ : D.HbmE (p + 2 * (n : Int)), D.fUpper p (D.sUpper p γ) = γ) := by
  refine ⟨?_, ?_⟩
  · intro c
    apply D.pairB_inj p
    intro α
    calc
      D.pairB p α (D.sUpper p (D.fUpper p c))
          = D.pairE (p + 2 * (n : Int)) (D.sStar p α) (D.fUpper p c) := (D.adj_s p α (D.fUpper p c)).symm
      _ = D.pairB p (D.fShriek p (D.sStar p α)) c := (D.adj_f p (D.sStar p α) c).symm
      _ = D.pairB p α c := by rw [D.fShriek_sStar]
  · intro γ
    apply D.pairE_inj (p + 2 * (n : Int))
    intro β
    calc
      D.pairE (p + 2 * (n : Int)) β (D.fUpper p (D.sUpper p γ))
          = D.pairB p (D.fShriek p β) (D.sUpper p γ) := (D.adj_f p β (D.sUpper p γ)).symm
      _ = D.pairE (p + 2 * (n : Int)) (D.sStar p (D.fShriek p β)) γ := (D.adj_s p (D.fShriek p β) γ).symm
      _ = D.pairE (p + 2 * (n : Int)) β γ := by rw [D.sStar_fShriek]

theorem OMA.solution : type_of% @OMA.S_mo_431902.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n SS h2 r hr
    obtain ⟨k, rfl⟩ : ∃ k, r = 2 + k := ⟨r - 2, by omega⟩
    exact spectral_degen n SS h2 k
  · exact bm_duality_iso
  · intro n hn
    have hne : 2 * (n : Int) ≠ 0 := by omega
    have hBMCn : BMCn n (2 * (n : Int)) = Int := if_pos rfl
    have hBM0 : BMPoint 0 = Int := if_pos rfl
    have hBMne : BMPoint (2 * (n : Int)) = Unit := if_neg hne
    refine ⟨?_, ?_⟩
    · rw [hBMCn, hBMne]
      intro g
      exact ⟨0, 1, by omega, rfl⟩
    · rw [hBM0, hBMCn]
      exact ⟨isoRefl Int⟩
