import OMAStatements.S_mo_70151
import Mathlib.Tactic.Abel

open OMA.S_mo_70151

-- Part 1: General B_{1,1} / graded pre-Lie -> graded Lie, opposite duality, and dg-Lie derivations

private theorem commBracket_oppCirc {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (C : SuperCirc V₀ V₁) :
    commBracket (oppCirc C) = commBracket C := by
  cases C
  simp only [commBracket, oppCirc]
  congr 1
  · ext a b; simp [add_comm]
  · ext a b; simp [sub_eq_add_neg, add_comm]
  · ext a b; simp [sub_eq_add_neg, add_comm]
  · ext a b; simp [sub_eq_add_neg, add_comm]

private theorem isLeftPreLie_oppCirc_of_right {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (C : SuperCirc V₀ V₁) (h : IsRightPreLie C) :
    IsLeftPreLie (oppCirc C) := by
  rcases h with ⟨h000, h001, h011, h100, h101, h111⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    have h1 := h000 c b a
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply]
    calc _ = C.c10 (C.c00 c b) a - C.c01 c (C.c00 b a) := by abel
      _ = -(C.c10 (C.c00 c a) b - C.c01 c (C.c00 a b)) := h1
      _ = _ := by abel
  · intro a b c
    have h1 := h100 c b a
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_neg]
    calc _ = C.c00 (C.c10 c b) a - C.c11 c (C.c00 b a) := by abel
      _ = -(C.c00 (C.c10 c a) b - C.c11 c (C.c00 a b)) := h1
      _ = _ := by abel
  · intro a b c
    have h1 := h001 c a b
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_neg]
    calc _ = C.c00 (C.c01 c b) a - C.c00 c (C.c10 b a) := by abel
      _ = C.c11 (C.c00 c a) b - C.c00 c (C.c01 a b) := h1.symm
      _ = _ := by abel
  · intro a b c
    have h1 := h101 c a b
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_neg]
    calc _ = -(C.c10 (C.c11 c b) a - C.c10 c (C.c10 b a)) := by abel
      _ = -(C.c01 (C.c10 c a) b - C.c10 c (C.c01 a b)) := by rw [h1]
      _ = _ := by abel
  · intro a b c
    have h1 := h011 c b a
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_neg]
    calc _ = -(C.c01 (C.c01 c b) a - C.c01 c (C.c11 b a)) := by abel
      _ = -(C.c01 (C.c01 c a) b - C.c01 c (C.c11 a b)) := by rw [h1]
      _ = _ := by abel
  · intro a b c
    have h1 := h111 c b a
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_neg]
    calc _ = -(C.c11 (C.c11 c b) a - C.c11 c (C.c11 b a)) := by abel
      _ = -(C.c11 (C.c11 c a) b - C.c11 c (C.c11 a b)) := by rw [h1]
      _ = _ := by abel

private theorem isRightPreLie_oppCirc_of_left {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (C : SuperCirc V₀ V₁) (h : IsLeftPreLie C) :
    IsRightPreLie (oppCirc C) := by
  rcases h with ⟨h000, h001, h010, h011, h110, h111⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    have h1 := h000 c b a
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply]
    calc _ = C.c10 (C.c00 c b) a - C.c01 c (C.c00 b a) := by abel
      _ = -(C.c10 (C.c00 b c) a - C.c01 b (C.c00 c a)) := h1
      _ = _ := by abel
  · intro a b c
    have h1 := h010 b c a
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_neg]
    calc _ = C.c00 (C.c10 c b) a - C.c11 c (C.c00 b a) := by abel
      _ = C.c00 (C.c01 b c) a - C.c00 b (C.c10 c a) := h1.symm
      _ = _ := by abel
  · intro a b c
    have h1 := h110 c b a
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_neg]
    calc _ = -(C.c10 (C.c11 c b) a - C.c10 c (C.c10 b a)) := by abel
      _ = -(C.c10 (C.c11 b c) a - C.c10 b (C.c10 c a)) := by rw [h1]
      _ = _ := by abel
  · intro a b c
    have h1 := h001 c b a
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_neg]
    calc _ = C.c11 (C.c00 c b) a - C.c00 c (C.c01 b a) := by abel
      _ = -(C.c11 (C.c00 b c) a - C.c00 b (C.c01 c a)) := h1
      _ = _ := by abel
  · intro a b c
    have h1 := h011 b c a
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_neg]
    calc _ = -(C.c01 (C.c10 c b) a - C.c10 c (C.c01 b a)) := by abel
      _ = -(C.c01 (C.c01 b c) a - C.c01 b (C.c11 c a)) := by rw [h1]
      _ = _ := by abel
  · intro a b c
    have h1 := h111 c b a
    simp only [oppCirc, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, map_neg]
    calc _ = -(C.c11 (C.c11 c b) a - C.c11 c (C.c11 b a)) := by abel
      _ = -(C.c11 (C.c11 b c) a - C.c11 b (C.c11 c a)) := by rw [h1]
      _ = _ := by abel

private theorem isSuperLie_of_rightPreLie {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (C : SuperCirc V₀ V₁) (h : IsRightPreLie C) :
    IsSuperLie (commBracket C) := by
  rcases h with ⟨h000, h001, h011, h100, h101, h111⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    simp [commBracket, add_comm]
  · intro a b
    simp [commBracket]
  · intro a b
    simp [commBracket]
  · intro a b c
    have e1 := h000 a b c
    have e2 := h000 b c a
    have e3 := h000 c a b
    simp only [commBracket, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.flip_apply, map_add]
    have hsum :
        (C.c10 (C.c00 a b) c - C.c01 a (C.c00 b c) + (C.c10 (C.c00 a c) b - C.c01 a (C.c00 c b))) +
        (C.c10 (C.c00 b c) a - C.c01 b (C.c00 c a) + (C.c10 (C.c00 b a) c - C.c01 b (C.c00 a c))) +
        (C.c10 (C.c00 c a) b - C.c01 c (C.c00 a b) + (C.c10 (C.c00 c b) a - C.c01 c (C.c00 b a))) =
        0 := by
      rw [e1, e2, e3]; abel
    calc _ = -((C.c10 (C.c00 a b) c - C.c01 a (C.c00 b c) +
              (C.c10 (C.c00 a c) b - C.c01 a (C.c00 c b))) +
            (C.c10 (C.c00 b c) a - C.c01 b (C.c00 c a) +
              (C.c10 (C.c00 b a) c - C.c01 b (C.c00 a c))) +
            (C.c10 (C.c00 c a) b - C.c01 c (C.c00 a b) +
              (C.c10 (C.c00 c b) a - C.c01 c (C.c00 b a)))) := by abel
      _ = 0 := by rw [hsum, neg_zero]
  · intro a b c
    have e1 := h001 a b c
    have e2 := h001 b a c
    have e3 := h100 c a b
    simp only [commBracket, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.flip_apply, map_add, map_sub]
    have hsum :
        (C.c11 (C.c00 a b) c - C.c00 a (C.c01 b c) - (C.c00 (C.c01 a c) b - C.c00 a (C.c10 c b))) +
        (C.c11 (C.c00 b a) c - C.c00 b (C.c01 a c) - (C.c00 (C.c01 b c) a - C.c00 b (C.c10 c a))) +
        (C.c00 (C.c10 c a) b - C.c11 c (C.c00 a b) + (C.c00 (C.c10 c b) a - C.c11 c (C.c00 b a))) =
        0 := by
      rw [e1, e2, e3]; abel
    calc _ = -((C.c11 (C.c00 a b) c - C.c00 a (C.c01 b c) -
              (C.c00 (C.c01 a c) b - C.c00 a (C.c10 c b))) +
            (C.c11 (C.c00 b a) c - C.c00 b (C.c01 a c) -
              (C.c00 (C.c01 b c) a - C.c00 b (C.c10 c a))) +
            (C.c00 (C.c10 c a) b - C.c11 c (C.c00 a b) +
              (C.c00 (C.c10 c b) a - C.c11 c (C.c00 b a)))) := by abel
      _ = 0 := by rw [hsum, neg_zero]
  · intro a b c
    have e1 := h011 a b c
    have e2 := h101 b a c
    have e3 := h101 c a b
    simp only [commBracket, AddMonoidHom.sub_apply, AddMonoidHom.flip_apply, map_sub]
    have hsum :
        -(C.c01 (C.c01 a b) c - C.c01 a (C.c11 b c) -
          (C.c01 (C.c01 a c) b - C.c01 a (C.c11 c b))) +
        (C.c01 (C.c10 b a) c - C.c10 b (C.c01 a c) -
          (C.c10 (C.c11 b c) a - C.c10 b (C.c10 c a))) -
        (C.c01 (C.c10 c a) b - C.c10 c (C.c01 a b) -
          (C.c10 (C.c11 c b) a - C.c10 c (C.c10 b a))) =
        0 := by
      rw [e1, e2, e3]; abel
    calc _ = -(C.c01 (C.c01 a b) c - C.c01 a (C.c11 b c) -
            (C.c01 (C.c01 a c) b - C.c01 a (C.c11 c b))) +
          (C.c01 (C.c10 b a) c - C.c10 b (C.c01 a c) -
            (C.c10 (C.c11 b c) a - C.c10 b (C.c10 c a))) -
          (C.c01 (C.c10 c a) b - C.c10 c (C.c01 a b) -
            (C.c10 (C.c11 c b) a - C.c10 c (C.c10 b a))) := by abel
      _ = 0 := hsum
  · intro a b c
    have e1 := h111 a b c
    have e2 := h111 b c a
    have e3 := h111 c a b
    simp only [commBracket, AddMonoidHom.sub_apply, AddMonoidHom.flip_apply, map_sub]
    have hsum :
        (C.c11 (C.c11 a b) c - C.c11 a (C.c11 b c) -
          (C.c11 (C.c11 a c) b - C.c11 a (C.c11 c b))) +
        (C.c11 (C.c11 b c) a - C.c11 b (C.c11 c a) -
          (C.c11 (C.c11 b a) c - C.c11 b (C.c11 a c))) +
        (C.c11 (C.c11 c a) b - C.c11 c (C.c11 a b) -
          (C.c11 (C.c11 c b) a - C.c11 c (C.c11 b a))) =
        0 := by
      rw [e1, e2, e3]; abel
    calc _ = -((C.c11 (C.c11 a b) c - C.c11 a (C.c11 b c) -
              (C.c11 (C.c11 a c) b - C.c11 a (C.c11 c b))) +
            (C.c11 (C.c11 b c) a - C.c11 b (C.c11 c a) -
              (C.c11 (C.c11 b a) c - C.c11 b (C.c11 a c))) +
            (C.c11 (C.c11 c a) b - C.c11 c (C.c11 a b) -
              (C.c11 (C.c11 c b) a - C.c11 c (C.c11 b a)))) := by abel
      _ = 0 := by rw [hsum, neg_zero]

private theorem dgLieDerivation_of_superLie {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (B : SuperCirc V₀ V₁) (hL : IsSuperLie B) (m : V₀) :
    IsDgLieDerivation B m := by
  rcases hL with ⟨hs00, hs01, hs11, hj000, hj001, hj011, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    have hj := hj000 m a b
    rw [hs00 b m, hs01 b (B.c00 m a)] at hj
    calc B.c01 m (B.c00 a b)
        = B.c01 m (B.c00 a b) + B.c01 a (B.c00 m b) + -B.c10 (B.c00 m a) b +
            (B.c10 (B.c00 m a) b - B.c01 a (B.c00 m b)) := by abel
      _ = B.c10 (B.c00 m a) b - B.c01 a (B.c00 m b) := by rw [hj, zero_add]
  · intro a b
    have hj := hj001 m a b
    have hbm : B.c10 b m = -B.c01 m b := by
      have h1 := hs01 m b
      calc B.c10 b m = -(-B.c10 b m) := (neg_neg _).symm
        _ = -B.c01 m b := by rw [← h1]
    rw [hbm, map_neg, hs11 b (B.c00 m a)] at hj
    calc B.c00 m (B.c01 a b)
        = B.c00 m (B.c01 a b) - -B.c00 a (B.c01 m b) + -B.c11 (B.c00 m a) b +
            (B.c11 (B.c00 m a) b - B.c00 a (B.c01 m b)) := by abel
      _ = B.c11 (B.c00 m a) b - B.c00 a (B.c01 m b) := by rw [hj, zero_add]
  · intro a b
    have hj := hj001 b m a
    rw [hs00 b (B.c01 m a), hs00 b m] at hj
    calc B.c00 m (B.c10 a b)
        = -(B.c00 (B.c01 m a) b - B.c00 m (B.c10 a b) + B.c11 a (B.c00 m b)) +
            (B.c00 (B.c01 m a) b + B.c11 a (B.c00 m b)) := by abel
      _ = B.c00 (B.c01 m a) b + B.c11 a (B.c00 m b) := by rw [hj, neg_zero, zero_add]
  · intro a b
    have hj := hj011 m a b
    have hbm : B.c10 b m = -B.c01 m b := by
      have h1 := hs01 m b
      calc B.c10 b m = -(-B.c10 b m) := (neg_neg _).symm
        _ = -B.c01 m b := by rw [← h1]
    have hba : B.c10 b (B.c01 m a) = -B.c01 (B.c01 m a) b := by
      have h1 := hs01 (B.c01 m a) b
      calc B.c10 b (B.c01 m a) = -(-B.c10 b (B.c01 m a)) := (neg_neg _).symm
        _ = -B.c01 (B.c01 m a) b := by rw [← h1]
    rw [hbm, map_neg, hba] at hj
    calc B.c01 m (B.c11 a b)
        = B.c01 m (B.c11 a b) + -B.c10 a (B.c01 m b) + -B.c01 (B.c01 m a) b +
            (B.c01 (B.c01 m a) b + B.c10 a (B.c01 m b)) := by abel
      _ = B.c01 (B.c01 m a) b + B.c10 a (B.c01 m b) := by rw [hj, zero_add]

private theorem two_dd_eq_zero_of_mc {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (C : SuperCirc V₀ V₁) (h : IsRightPreLie C) (m : V₀) (hmc : C.c00 m m = 0) :
    (∀ a : V₀, (commBracket C).c01 m ((commBracket C).c00 m a) +
      (commBracket C).c01 m ((commBracket C).c00 m a) = 0) ∧
    (∀ a : V₁, (commBracket C).c00 m ((commBracket C).c01 m a) +
      (commBracket C).c00 m ((commBracket C).c01 m a) = 0) := by
  have hL := isSuperLie_of_rightPreLie C h
  rcases hL with ⟨hs00, hs01, _, hj000, hj001, _, _⟩
  have hBmm : (commBracket C).c00 m m = 0 := by
    simp [commBracket, hmc]
  constructor
  · intro a
    have hj := hj000 m m a
    rw [hs00 a m, hBmm, map_zero, add_zero] at hj
    exact hj
  · intro a
    have hj := hj001 m m a
    have ham : (commBracket C).c10 a m = -(commBracket C).c01 m a := by
      have h1 := hs01 m a
      calc (commBracket C).c10 a m = -(-(commBracket C).c10 a m) := (neg_neg _).symm
        _ = -(commBracket C).c01 m a := by rw [← h1]
    rw [ham, map_neg, hBmm, map_zero, add_zero, sub_neg_eq_add] at hj
    exact hj

-- Part 2: Koszul-dual Hochschild cohomology models over any CommRing R

private theorem circPoly_isLeftPreLie (R : Type) [CommRing R] :
    IsLeftPreLie (circPoly R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; simp [circPoly]
  · intro a b c; simp [circPoly]
  · intro a b c; simp [circPoly]
  · intro a b c; simp [circPoly]
  · intro a b c
    simp only [circPoly, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.derivative_mul]
    ring
  · intro a b c
    simp only [circPoly, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.derivative_mul]
    ring

private theorem circExt_isRightPreLie (R : Type) [CommRing R] :
    IsRightPreLie (circExt R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; simp [circExt]
  · intro a b c; simp [circExt]
  · intro a b c
    simp only [circExt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.derivative_mul]
    ring
  · intro a b c; simp [circExt]
  · intro a b c; simp [circExt]
  · intro a b c
    simp only [circExt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.derivative_mul]
    ring

private theorem commBracket_circPoly_leibniz (R : Type) [CommRing R] :
    IsGerstenhaberLeibniz (commBracket (circPoly R)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; simp [commBracket, circPoly]
  · intro a b c; simp [commBracket, circPoly]; ring
  · intro a b c; simp [commBracket, circPoly]; ring
  · intro a b c
    simp only [commBracket, circPoly, AddMonoidHom.sub_apply, AddMonoidHom.flip_apply,
      AddMonoidHom.zero_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_zero,
      Polynomial.derivative_mul]
    ring
  · intro a b c
    simp only [commBracket, circPoly, AddMonoidHom.sub_apply, AddMonoidHom.flip_apply,
      AddMonoidHom.zero_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_zero,
      Polynomial.derivative_mul]
    ring
  · intro a b c
    simp only [commBracket, circPoly, AddMonoidHom.sub_apply, AddMonoidHom.flip_apply,
      AddMonoidHom.zero_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_zero,
      Polynomial.derivative_mul]
    ring

private theorem commBracket_circExt_leibniz (R : Type) [CommRing R] :
    IsGerstenhaberLeibniz (commBracket (circExt R)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; simp [commBracket, circExt]
  · intro a b c; simp [commBracket, circExt]; ring
  · intro a b c; simp [commBracket, circExt]; ring
  · intro a b c; simp [commBracket, circExt, Polynomial.derivative_mul]; ring
  · intro a b c; simp [commBracket, circExt, Polynomial.derivative_mul]; ring
  · intro a b c; simp [commBracket, circExt, Polynomial.derivative_mul]; ring

theorem OMA.solution : type_of% @OMA.S_mo_70151.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V₀ V₁ _ _ C
    constructor
    · intro hR
      refine ⟨isSuperLie_of_rightPreLie C hR, isLeftPreLie_oppCirc_of_right C hR,
        commBracket_oppCirc C, fun m => ⟨dgLieDerivation_of_superLie (commBracket C)
          (isSuperLie_of_rightPreLie C hR) m, two_dd_eq_zero_of_mc C hR m⟩⟩
    · intro hL
      have hR : IsRightPreLie (oppCirc C) := isRightPreLie_oppCirc_of_left C hL
      have hLie : IsSuperLie (commBracket C) := by
        have h1 := isSuperLie_of_rightPreLie (oppCirc C) hR
        rwa [commBracket_oppCirc] at h1
      exact ⟨hLie, hR, commBracket_oppCirc C⟩
  · intro R _
    have hLPoly := circPoly_isLeftPreLie R
    have hRExt := circExt_isRightPreLie R
    have hLiePoly : IsSuperLie (commBracket (circPoly R)) := by
      have h1 := isSuperLie_of_rightPreLie (oppCirc (circPoly R))
        (isRightPreLie_oppCirc_of_left (circPoly R) hLPoly)
      rwa [commBracket_oppCirc] at h1
    refine ⟨?_, ?_, ?_, ?_, hLPoly, hLiePoly, commBracket_circPoly_leibniz R,
      hRExt, isSuperLie_of_rightPreLie (circExt R) hRExt, commBracket_circExt_leibniz R⟩
    · intro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ ⟨c₀, c₁⟩
      simp only [cupProd]
      exact Prod.ext (by ring) (by ring)
    · intro ⟨a₀, a₁⟩
      simp only [cupProd]
      exact ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring)⟩
    · intro a₀ b₀ b₁
      simp only [cupProd]
      exact Prod.ext (by ring) (by ring)
    · intro a₁ b₁
      simp [cupProd]
  · intro R _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨a₀, a₁⟩
      simp [koszulPhi]
    · simp [koszulPhi]
    · intro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩
      simp only [koszulPhi, cupProd]
      exact Prod.ext rfl (by ring)
    · intro a b
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [commBracket, circExt, circPoly]
      · simp [commBracket, circExt, circPoly, mul_comm]
      · simp [commBracket, circExt, circPoly, mul_comm]
      · simp [commBracket, circExt, circPoly]
        ring
    · intro a b
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [oppCirc, circExt, circPoly]
      · simp [oppCirc, circExt, circPoly]
      · simp [oppCirc, circExt, circPoly, mul_comm]
      · simp [oppCirc, circExt, circPoly]
        ring
  · intro R _ _ α β hα _ hdir
    have h := hdir 1 Polynomial.X
    simp only [circExt, circPoly, AddMonoidHom.zero_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Polynomial.derivative_X, mul_one] at h
    have h0 : (0 : R) = α := by
      have hc := congrArg (fun p : Polynomial R => p.coeff 0) h
      simpa using hc
    exact hα h0.symm
