import OMAStatements.S_mo_102915

namespace OMA.P_mo_102915

open OMA.S_mo_102915

private lemma neg_add_cancel_ab {A : Type} (G : AbGroupData A) (hG : IsAbGroup G) (x : A) :
    G.add (G.neg x) x = G.zero := by
  rw [hG.2.2.2.1, hG.2.2.2.2]

private lemma neg_unique_ab {A : Type} (G : AbGroupData A) (hG : IsAbGroup G) (x y : A)
    (h : G.add x y = G.zero) : y = G.neg x := by
  have h1 : G.add (G.neg x) (G.add x y) = G.add (G.neg x) G.zero := congrArg (G.add (G.neg x)) h
  rw [← hG.1, neg_add_cancel_ab G hG x, hG.2.1, hG.2.2.1] at h1
  exact h1

private lemma neg_neg_ab {A : Type} (G : AbGroupData A) (hG : IsAbGroup G) (x : A) :
    G.neg (G.neg x) = x := by
  symm
  exact neg_unique_ab G hG (G.neg x) x (neg_add_cancel_ab G hG x)

private lemma neg_add_ab {A : Type} (G : AbGroupData A) (hG : IsAbGroup G) (x y : A) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply neg_unique_ab G hG (G.add x y)
  calc G.add (G.add x y) (G.add (G.neg x) (G.neg y))
      = G.add x (G.add y (G.add (G.neg x) (G.neg y))) := by rw [hG.1]
    _ = G.add x (G.add (G.neg x) (G.add y (G.neg y))) := by
        rw [← hG.1 y (G.neg x) (G.neg y), hG.2.2.2.1 y (G.neg x), hG.1]
    _ = G.add x (G.add (G.neg x) G.zero) := by rw [hG.2.2.2.2 y]
    _ = G.add x (G.neg x) := by rw [hG.2.2.1]
    _ = G.zero := hG.2.2.2.2 x

private lemma sub_eq_zero_iff_ab {A : Type} (G : AbGroupData A) (hG : IsAbGroup G) (x y : A) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    have h1 : G.add (G.add x (G.neg y)) y = G.add G.zero y := congrArg (fun t => G.add t y) h
    rw [hG.1, neg_add_cancel_ab G hG y, hG.2.2.1, hG.2.1] at h1
    exact h1
  · intro h
    rw [h, hG.2.2.2.2]

private lemma ker_constant_on_cosets {P1 P2 M : Type}
    (G2 : AbGroupData P2) (GM : AbGroupData M) (phiPush : P1 → P2)
    (hGM : IsAbGroup GM)
    (chi : P2 → M) (hchi : InDualKer G2 GM phiPush chi)
    (y1 y2 : P2) (hrel : CosetRel G2 phiPush y1 y2) :
    chi y1 = chi y2 := by
  rcases hrel with ⟨x, hx⟩
  have h1 : chi (G2.add y1 (G2.neg y2)) = GM.zero := by
    rw [hx]
    exact hchi.2 x
  rw [hchi.1.2.1, hchi.1.2.2] at h1
  exact (sub_eq_zero_iff_ab GM hGM (chi y1) (chi y2)).mp h1

private lemma cosetRel_equiv {P1 P2 : Type}
    (G1 : AbGroupData P1) (G2 : AbGroupData P2) (phiPush : P1 → P2)
    (hG2 : IsAbGroup G2) (hPhi : IsGroupHom G1 G2 phiPush) :
    (∀ y : P2, CosetRel G2 phiPush y y) ∧
    (∀ y1 y2 : P2, CosetRel G2 phiPush y1 y2 → CosetRel G2 phiPush y2 y1) ∧
    (∀ y1 y2 y3 : P2, CosetRel G2 phiPush y1 y2 → CosetRel G2 phiPush y2 y3 →
      CosetRel G2 phiPush y1 y3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    exact ⟨G1.zero, by rw [hG2.2.2.2.2, hPhi.1]⟩
  · rintro y1 y2 ⟨x, hx⟩
    refine ⟨G1.neg x, ?_⟩
    rw [hPhi.2.2, ← hx, neg_add_ab G2 hG2 y1 (G2.neg y2), neg_neg_ab G2 hG2 y2, hG2.2.2.2.1]
  · rintro y1 y2 y3 ⟨x1, hx1⟩ ⟨x2, hx2⟩
    refine ⟨G1.add x1 x2, ?_⟩
    rw [hPhi.2.1, ← hx1, ← hx2]
    calc G2.add y1 (G2.neg y3)
        = G2.add y1 (G2.add G2.zero (G2.neg y3)) := by rw [hG2.2.1]
      _ = G2.add y1 (G2.add (G2.add (G2.neg y2) y2) (G2.neg y3)) := by
          rw [neg_add_cancel_ab G2 hG2 y2]
      _ = G2.add (G2.add y1 (G2.neg y2)) (G2.add y2 (G2.neg y3)) := by
          rw [hG2.1 (G2.neg y2) y2 (G2.neg y3), ← hG2.1 y1 (G2.neg y2) (G2.add y2 (G2.neg y3))]

private lemma fin3_hom_from_one (f : Fin 3 → Fin 3)
    (hf : ∀ c1 c2 : Fin 3, f (c1 + c2) = f c1 + f c2) :
    ∀ c1 : Fin 3, evIsog3 (f 1) c1 = f c1 := by
  have h0 : f 0 = 0 := by
    have h := hf 0 0
    have h00 : (0 : Fin 3) + 0 = 0 := rfl
    rw [h00] at h
    exact (by decide : ∀ a : Fin 3, a = a + a → a = 0) (f 0) h
  have h2 : f 2 = f 1 + f 1 := hf 1 1
  intro c1
  rcases c1 with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    unfold evIsog3
    change (0 : Fin 3) * f 1 = f 0
    rw [h0]
    generalize f 1 = g
    revert g; decide
  | 1, _ =>
    unfold evIsog3
    change (1 : Fin 3) * f 1 = f 1
    generalize f 1 = g
    revert g; decide
  | 2, _ =>
    unfold evIsog3
    change (2 : Fin 3) * f 1 = f 2
    rw [h2]
    generalize f 1 = g
    revert g; decide

end OMA.P_mo_102915

open OMA.S_mo_102915 OMA.P_mo_102915 in
theorem OMA.solution : type_of% @OMA.S_mo_102915.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: general Jacobian torsion bound and kernel-cokernel duality
    constructor
    · intro J1 J2 G1 G2 phiPull phiPush d hPush hProj x hx
      rw [← hProj x, hx, hPush.1]
    · intro P1 P2 M G1 G2 GM phiPush hG2 hGM hPhi
      refine ⟨cosetRel_equiv G1 G2 phiPush hG2 hPhi, ?_, ?_, ?_, ?_⟩
      · exact fun chi hchi y1 y2 hrel =>
          ker_constant_on_cosets G2 GM phiPush hGM chi hchi y1 y2 hrel
      · intro y1 y2 chi hchi
        exact hchi.1.2.1 y1 y2
      · intro x chi hchi
        exact hchi.2 x
      · intro hsep y1 y2
        constructor
        · exact hsep y1 y2
        · intro hrel chi hchi
          exact ker_constant_on_cosets G2 GM phiPush hGM chi hchi y1 y2 hrel
  · -- Part 2: concrete geometric witnesses on (Z/3Z)^2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨c1, c2⟩
      constructor
      · intro h
        have h1 := h (0, 1)
        unfold char3Eval isog3Push at h1
        dsimp only at h1 ⊢
        exact (by decide : ∀ x y : Fin 3, x * 0 + y * 1 = 0 → y = 0) c1 c2 h1
      · intro hc2
        dsimp only at hc2
        rintro ⟨a, b⟩
        unfold char3Eval isog3Push
        dsimp only
        rw [hc2]
        revert c1 a b; decide
    · decide
    · decide
    · decide
    · intro f hf
      exact ⟨f 1, fin3_hom_from_one f hf⟩
    · rintro ⟨c1, c2⟩
      constructor
      · intro h
        have h1 := h (1, 0)
        have h2 := h (0, 1)
        unfold char3Eval at h1 h2
        dsimp only at h1 h2
        exact (by decide : ∀ x y : Fin 3, x * 1 + y * 0 = 0 → x * 0 + y * 1 = 0 →
          (x, y) = (0, 0)) c1 c2 h1 h2
      · intro hc
        rintro ⟨a, b⟩
        rw [hc]
        unfold char3Eval
        dsimp only
        revert a b; decide
  · -- Part 3: characteristic-3 cube root of unity obstruction in F_9
    rintro ⟨a, b⟩
    revert a b; decide
