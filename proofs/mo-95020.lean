import OMAStatements.S_mo_95020

theorem OMA.solution : type_of% @OMA.S_mo_95020.main := by
  intro K _ h2
  dsimp only
  -- Constructive field & ring helpers (zero Classical.choice)
  have mul_left_cancel_zero : ∀ a b : K, a ≠ 0 → a * b = 0 → b = 0 := by
    intro a b ha hab
    calc b = 1 * b := (one_mul b).symm
      _ = (a * a⁻¹) * b := by rw [DivisionRing.mul_inv_cancel a ha]
      _ = (a⁻¹ * a) * b := by rw [mul_comm a a⁻¹]
      _ = a⁻¹ * (a * b) := mul_assoc _ _ _
      _ = a⁻¹ * 0 := by rw [hab]
      _ = 0 := mul_zero _
  have mul_right_cancel_zero : ∀ a b : K, b ≠ 0 → a * b = 0 → a = 0 := by
    intro a b hb hab
    exact mul_left_cancel_zero b a hb (by rw [mul_comm]; exact hab)
  have mul_eq_zero_elim : ∀ a b : K, a * b = 0 → (a = 0 → False) → (b = 0 → False) → False := by
    intro a b hab ha hb
    exact hb (mul_left_cancel_zero a b ha hab)
  have sq_eq_zero_elim : ∀ a : K, a * a = 0 → (a = 0 → False) → False := by
    intro a ha hne
    exact mul_eq_zero_elim a a ha hne hne
  have two_eq_one_add_one : (2 : K) = 1 + 1 := one_add_one_eq_two.symm
  have zero_ne_one' : (0 : K) ≠ 1 := by
    intro h01
    exact h2 (by rw [two_eq_one_add_one, ← h01, add_zero])
  have one_ne_zero' : (1 : K) ≠ 0 := fun h => zero_ne_one' h.symm
  have sub_zero' : ∀ a : K, a - 0 = a := by
    intro a; rw [sub_eq_add_neg, neg_zero, add_zero]
  have neg_add' : ∀ a b : K, -(a + b) = -a + -b := by
    intro a b; rw [neg_add_rev, add_comm]
  have add_self_eq_two_mul : ∀ a : K, a + a = 2 * a := by
    intro a
    rw [two_eq_one_add_one, add_mul, one_mul]
  have two_mul_eq_zero : ∀ a : K, 2 * a = 0 → a = 0 := by
    intro a ha
    exact mul_left_cancel_zero 2 a h2 ha
  have add_eq : ∀ {a b c d : K}, a = b → c = d → a + c = b + d := by
    intro a b c d h1 h2; rw [h1, h2]
  have sub_eq : ∀ {a b c d : K}, a = b → c = d → a - c = b - d := by
    intro a b c d h1 h2; rw [h1, h2]
  have four_ne_zero : (2 : K) * 2 ≠ 0 := by
    intro h4
    exact h2 (two_mul_eq_zero 2 h4)
  have sub_neg_eq_add' : ∀ a b : K, a - -b = a + b := by
    intro a b; rw [sub_eq_add_neg, neg_neg]
  have add_sub_cancel_left' : ∀ a b : K, a + b - a = b := by
    intro a b; rw [add_comm, add_sub_cancel_right]
  have add_sub_add_left_eq_sub' : ∀ a b c : K, a + b - (a + c) = b - c := by
    intro a b c
    rw [sub_eq_add_neg, neg_add', add_assoc a b (-a + -c), add_comm b (-a + -c),
      add_assoc (-a) (-c) b, ← add_assoc a (-a) (-c + b), add_neg_cancel, zero_add,
      add_comm, ← sub_eq_add_neg]
  have add_sub_add_right_eq_sub' : ∀ a b c : K, a + c - (b + c) = a - b := by
    intro a b c; rw [add_comm a c, add_comm b c, add_sub_add_left_eq_sub']
  have neg_inj' : ∀ {a b : K}, -a = -b → a = b := by
    intro a b h; rw [← neg_neg a, h, neg_neg]
  have sq_add_eq : ∀ u v : K, (u + v) * (u + v) = u * u + v * v + 2 * (u * v) := by
    intro u v
    rw [add_mul, mul_add, mul_add, mul_comm v u, add_assoc (u * u),
      add_comm (u * v) (u * v + v * v), add_assoc (u * v) (v * v) (u * v),
      add_comm (v * v) (u * v), ← add_assoc (u * v) (u * v) (v * v),
      add_comm (u * v + u * v) (v * v), ← add_assoc, add_self_eq_two_mul]
  have sq_sub_eq : ∀ u v : K, (u + -v) * (u + -v) = u * u + v * v + -(2 * (u * v)) := by
    intro u v
    rw [add_mul, mul_add, mul_add, mul_neg, neg_mul, neg_mul_neg, mul_comm v u,
      add_assoc (u * u), add_comm (-(u * v)) (-(u * v) + v * v),
      add_assoc (-(u * v)) (v * v) (-(u * v)), add_comm (v * v) (-(u * v)),
      ← add_assoc (-(u * v)) (-(u * v)) (v * v),
      add_comm (-(u * v) + -(u * v)) (v * v), ← add_assoc, ← neg_add', add_self_eq_two_mul]
  have add_regrp : ∀ x1 x2 x3 y1 y2 y3 : K,
      (x1 + x2 + x3) + (y1 + y2 + y3) = (x1 + y1) + (x2 + y2) + (x3 + y3) := by
    intro x1 x2 x3 y1 y2 y3
    rw [add_assoc x1 x2 x3, add_assoc y1 y2 y3,
      add_assoc x1 (x2 + x3) (y1 + (y2 + y3)), add_comm (x2 + x3) (y1 + (y2 + y3)),
      add_assoc y1 (y2 + y3) (x2 + x3), ← add_assoc x1 y1 ((y2 + y3) + (x2 + x3)),
      add_comm (y2 + y3) (x2 + x3), add_assoc x2 x3 (y2 + y3),
      add_comm x3 (y2 + y3), add_assoc y2 y3 x3, ← add_assoc x2 y2 (y3 + x3),
      add_comm y3 x3, ← add_assoc (x1 + y1) (x2 + y2) (x3 + y3)]
  -- Helper: any rank-1 quadratic jet is never 3-jet contact equivalent to an A_n normal form
  have not_rank1_A :
      ∀ (c : K) (lam f3 g2 g3 : (K × K × K) → K),
        c ≠ 0 →
        ((∀ v w : K × K × K, lam (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = lam v + lam w) ∧
          (∀ (t : K) (v : K × K × K), lam (t * v.1, t * v.2.1, t * v.2.2) = t * lam v)) →
        g2 (1, 0, 0) = 1 → g2 (0, 1, 0) = 1 → g2 (1, 1, 0) = 2 →
        ¬ ∃ (L Linv Q : (K × K × K) → (K × K × K)) (u0 : K) (u1 : (K × K × K) → K),
            ((∀ v w, L (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((L v).1 + (L w).1, (L v).2.1 + (L w).2.1, (L v).2.2 + (L w).2.2)) ∧
              (∀ t v, L (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (L v).1, t * (L v).2.1, t * (L v).2.2))) ∧
            ((∀ v w, Linv (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((Linv v).1 + (Linv w).1, (Linv v).2.1 + (Linv w).2.1, (Linv v).2.2 + (Linv w).2.2)) ∧
              (∀ t v, Linv (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (Linv v).1, t * (Linv v).2.1, t * (Linv v).2.2))) ∧
            (∀ v, L (Linv v) = v) ∧ (∀ v, Linv (L v) = v) ∧
            (∀ t v, Q (t * v.1, t * v.2.1, t * v.2.2) =
              ((t * t) * (Q v).1, (t * t) * (Q v).2.1, (t * t) * (Q v).2.2)) ∧
            u0 ≠ 0 ∧
            ((∀ v w, u1 (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = u1 v + u1 w) ∧
              (∀ t v, u1 (t * v.1, t * v.2.1, t * v.2.2) = t * u1 v)) ∧
            (∀ v, c * (lam (L v) * lam (L v)) = u0 * g2 v) ∧
            (∀ v, (c * (lam ((L v).1 + (Q v).1, (L v).2.1 + (Q v).2.1, (L v).2.2 + (Q v).2.2) *
                  lam ((L v).1 + (Q v).1, (L v).2.1 + (Q v).2.1, (L v).2.2 + (Q v).2.2)) -
                c * (lam (L v) * lam (L v)) - c * (lam (Q v) * lam (Q v))) + f3 (L v) =
              u0 * g3 v + u1 v * g2 v) := by
    intro c lam f3 g2 g3 hc hlam hg1 hg2 hg12 hce
    rcases hce with ⟨L, _, _, u0, _, hL, _, _, _, _, hu0, _, hdeg2, _⟩
    have h1 := hdeg2 (1, 0, 0)
    have h1' := hdeg2 (0, 1, 0)
    have h12 := hdeg2 (1, 1, 0)
    rw [hg1, mul_one] at h1
    rw [hg2, mul_one] at h1'
    rw [hg12] at h12
    have hadd : L (1, 1, 0) = ((L (1, 0, 0)).1 + (L (0, 1, 0)).1,
        (L (1, 0, 0)).2.1 + (L (0, 1, 0)).2.1, (L (1, 0, 0)).2.2 + (L (0, 1, 0)).2.2) := by
      have := hL.1 (1, 0, 0) (0, 1, 0)
      rw [add_zero, zero_add, add_zero] at this
      exact this
    rw [hadd, hlam.1] at h12
    let α := lam (L (1, 0, 0))
    let β := lam (L (0, 1, 0))
    have hexp : c * ((α + β) * (α + β)) = c * (α * α) + c * (β * β) + 2 * (c * (α * β)) := by
      have hsq : (α + β) * (α + β) = α * α + β * β + (α * β + α * β) := by
        rw [add_mul, mul_add, mul_add, mul_comm β α]
        rw [add_assoc (α * α), add_comm (α * β) (α * β + β * β)]
        rw [add_assoc (α * β) (β * β) (α * β), add_comm (β * β) (α * β)]
        rw [← add_assoc (α * β) (α * β) (β * β), add_comm (α * β + α * β) (β * β)]
        rw [← add_assoc]
      rw [hsq, mul_add, mul_add, add_self_eq_two_mul, ← mul_assoc c 2 (α * β),
        mul_comm c 2, mul_assoc]
    change c * (α * α) = u0 at h1
    change c * (β * β) = u0 at h1'
    change c * ((α + β) * (α + β)) = u0 * 2 at h12
    rw [hexp, h1, h1', mul_comm u0 2, ← add_self_eq_two_mul u0] at h12
    have h2cab : 2 * (c * (α * β)) = 0 := by
      have := congrArg (fun x => x - (u0 + u0)) h12
      rw [add_sub_cancel_left', sub_self] at this
      exact this
    have hab : α * β = 0 := mul_left_cancel_zero c (α * β) hc (two_mul_eq_zero _ h2cab)
    exact mul_eq_zero_elim α β hab
      (fun hα => hu0 (by rw [← h1, hα, zero_mul, mul_zero]))
      (fun hβ => hu0 (by rw [← h1', hβ, zero_mul, mul_zero]))
  -- Helper: if f2 = c * lam^2 and f3 = lam * h2, then (f2, f3) is not contact equiv to any D/E jet
  have not_div_rank1_DE :
      ∀ (c : K) (lam f3 g2 g3 : (K × K × K) → K) (w : K × K × K),
        c ≠ 0 →
        ((∀ v w : K × K × K, lam (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = lam v + lam w) ∧
          (∀ (t : K) (v : K × K × K), lam (t * v.1, t * v.2.1, t * v.2.2) = t * lam v)) →
        g2 w = 0 → g3 w = 1 →
        (∃ h2 : (K × K × K) → K, ∀ v, f3 v = lam v * h2 v) →
        ¬ ∃ (L Linv Q : (K × K × K) → (K × K × K)) (u0 : K) (u1 : (K × K × K) → K),
            ((∀ v w, L (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((L v).1 + (L w).1, (L v).2.1 + (L w).2.1, (L v).2.2 + (L w).2.2)) ∧
              (∀ t v, L (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (L v).1, t * (L v).2.1, t * (L v).2.2))) ∧
            ((∀ v w, Linv (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((Linv v).1 + (Linv w).1, (Linv v).2.1 + (Linv w).2.1, (Linv v).2.2 + (Linv w).2.2)) ∧
              (∀ t v, Linv (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (Linv v).1, t * (Linv v).2.1, t * (Linv v).2.2))) ∧
            (∀ v, L (Linv v) = v) ∧ (∀ v, Linv (L v) = v) ∧
            (∀ t v, Q (t * v.1, t * v.2.1, t * v.2.2) =
              ((t * t) * (Q v).1, (t * t) * (Q v).2.1, (t * t) * (Q v).2.2)) ∧
            u0 ≠ 0 ∧
            ((∀ v w, u1 (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = u1 v + u1 w) ∧
              (∀ t v, u1 (t * v.1, t * v.2.1, t * v.2.2) = t * u1 v)) ∧
            (∀ v, c * (lam (L v) * lam (L v)) = u0 * g2 v) ∧
            (∀ v, (c * (lam ((L v).1 + (Q v).1, (L v).2.1 + (Q v).2.1, (L v).2.2 + (Q v).2.2) *
                  lam ((L v).1 + (Q v).1, (L v).2.1 + (Q v).2.1, (L v).2.2 + (Q v).2.2)) -
                c * (lam (L v) * lam (L v)) - c * (lam (Q v) * lam (Q v))) + f3 (L v) =
              u0 * g3 v + u1 v * g2 v) := by
    intro c lam f3 g2 g3 w hc hlam hgw2 hgw3 ⟨h2f, hf3⟩ hce
    rcases hce with ⟨L, _, Q, u0, u1, _, _, _, _, _, hu0, _, hdeg2, hdeg3⟩
    have h2w := hdeg2 w
    rw [hgw2, mul_zero] at h2w
    have hα2 : lam (L w) * lam (L w) = 0 := mul_left_cancel_zero c _ hc h2w
    refine sq_eq_zero_elim (lam (L w)) hα2 (fun hα => ?_)
    have h3w := hdeg3 w
    rw [hlam.1, hα, zero_add, zero_mul, mul_zero, sub_zero', sub_self, zero_add,
      hf3 (L w), hα, zero_mul, hgw3, mul_one, hgw2, mul_zero, add_zero] at h3w
    exact hu0 h3w.symm
  -- Helper: reduce ContactEquiv3 between (x^2, f3) and (x^2, g3) to the (y, z)-plane cubic identity
  have reduce_yz :
      ∀ (f3 g3 : (K × K × K) → K),
        (∃ (L Linv Q : (K × K × K) → (K × K × K)) (u0 : K) (u1 : (K × K × K) → K),
            ((∀ v w, L (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((L v).1 + (L w).1, (L v).2.1 + (L w).2.1, (L v).2.2 + (L w).2.2)) ∧
              (∀ t v, L (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (L v).1, t * (L v).2.1, t * (L v).2.2))) ∧
            ((∀ v w, Linv (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((Linv v).1 + (Linv w).1, (Linv v).2.1 + (Linv w).2.1, (Linv v).2.2 + (Linv w).2.2)) ∧
              (∀ t v, Linv (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (Linv v).1, t * (Linv v).2.1, t * (Linv v).2.2))) ∧
            (∀ v, L (Linv v) = v) ∧ (∀ v, Linv (L v) = v) ∧
            (∀ t v, Q (t * v.1, t * v.2.1, t * v.2.2) =
              ((t * t) * (Q v).1, (t * t) * (Q v).2.1, (t * t) * (Q v).2.2)) ∧
            u0 ≠ 0 ∧
            ((∀ v w, u1 (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = u1 v + u1 w) ∧
              (∀ t v, u1 (t * v.1, t * v.2.1, t * v.2.2) = t * u1 v)) ∧
            (∀ v, (L v).1 * (L v).1 = u0 * (v.1 * v.1)) ∧
            (∀ v, (((L v).1 + (Q v).1) * ((L v).1 + (Q v).1) -
                (L v).1 * (L v).1 - (Q v).1 * (Q v).1) + f3 (L v) =
              u0 * g3 v + u1 v * (v.1 * v.1))) →
        (∀ (a b c d u0 : K), u0 ≠ 0 → ¬ (b = 0 ∧ d = 0) →
          (∀ y z : K, f3 (0, a * y + b * z, c * y + d * z) = u0 * g3 (0, y, z)) → False) →
        False := by
    intro f3 g3 hce hcontra
    rcases hce with ⟨L, Linv, Q, u0, u1, hL, hLinv, _, hLinvL, _, hu0, _, hdeg2, hdeg3⟩
    have h01_sq : (L (0, 1, 0)).1 * (L (0, 1, 0)).1 = 0 := by
      have := hdeg2 (0, 1, 0)
      rw [zero_mul, mul_zero] at this
      exact this
    have h001_sq : (L (0, 0, 1)).1 * (L (0, 0, 1)).1 = 0 := by
      have := hdeg2 (0, 0, 1)
      rw [zero_mul, mul_zero] at this
      exact this
    refine sq_eq_zero_elim _ h01_sq (fun h01 => ?_)
    refine sq_eq_zero_elim _ h001_sq (fun h001 => ?_)
    let a := (L (0, 1, 0)).2.1
    let b := (L (0, 0, 1)).2.1
    let c := (L (0, 1, 0)).2.2
    let d := (L (0, 0, 1)).2.2
    have hLyz : ∀ y z : K, L (0, y, z) = (0, a * y + b * z, c * y + d * z) := by
      intro y z
      have h1 := hL.1 (y * 0, y * 1, y * 0) (z * 0, z * 0, z * 1)
      rw [hL.2 y (0, 1, 0), hL.2 z (0, 0, 1)] at h1
      rw [mul_zero, mul_zero, mul_one, mul_one, add_zero, add_zero, zero_add,
        h01, h001, mul_zero, mul_zero, add_zero] at h1
      rw [h1, mul_comm y a, mul_comm z b, mul_comm y c, mul_comm z d]
    have hbd : ¬ (b = 0 ∧ d = 0) := by
      intro ⟨hb, hd⟩
      have hLz : L (0, 0, 1) = (0, 0, 0) := by
        have := hLyz 0 1
        rw [mul_zero, mul_zero, zero_add, zero_add, hb, hd, zero_mul] at this
        exact this
      have hLinv0 : Linv (0, 0, 0) = (0, 0, 0) := by
        have := hLinv.2 0 (0, 0, 0)
        rw [zero_mul, zero_mul, zero_mul, zero_mul] at this
        exact this
      have hinv := hLinvL (0, 0, 1)
      rw [hLz, hLinv0] at hinv
      have h01eq : (0 : K) = 1 := congrArg (fun v => v.2.2) hinv
      exact zero_ne_one' h01eq
    apply hcontra a b c d u0 hu0 hbd
    intro y z
    have h3 := hdeg3 (0, y, z)
    rw [hLyz y z] at h3
    dsimp only at h3
    rw [zero_add, zero_mul, sub_zero', sub_self, zero_add, mul_zero, add_zero] at h3
    exact h3
  -- Prove Part (1)
  have hPart1 :
      ∀ (f2 f3 : (K × K × K) → K),
        ((∃ (L Linv Q : (K × K × K) → (K × K × K)) (u0 : K) (u1 : (K × K × K) → K),
            ((∀ v w, L (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((L v).1 + (L w).1, (L v).2.1 + (L w).2.1, (L v).2.2 + (L w).2.2)) ∧
              (∀ t v, L (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (L v).1, t * (L v).2.1, t * (L v).2.2))) ∧
            ((∀ v w, Linv (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((Linv v).1 + (Linv w).1, (Linv v).2.1 + (Linv w).2.1, (Linv v).2.2 + (Linv w).2.2)) ∧
              (∀ t v, Linv (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (Linv v).1, t * (Linv v).2.1, t * (Linv v).2.2))) ∧
            (∀ v, L (Linv v) = v) ∧ (∀ v, Linv (L v) = v) ∧
            (∀ t v, Q (t * v.1, t * v.2.1, t * v.2.2) =
              ((t * t) * (Q v).1, (t * t) * (Q v).2.1, (t * t) * (Q v).2.2)) ∧
            u0 ≠ 0 ∧
            ((∀ v w, u1 (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = u1 v + u1 w) ∧
              (∀ t v, u1 (t * v.1, t * v.2.1, t * v.2.2) = t * u1 v)) ∧
            (∀ v, f2 (L v) = u0 * (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2)) ∧
            (∀ v, (f2 ((L v).1 + (Q v).1, (L v).2.1 + (Q v).2.1, (L v).2.2 + (Q v).2.2) -
                f2 (L v) - f2 (Q v)) + f3 (L v) =
              u0 * 0 + u1 v * (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2))) ∨
         (∃ (L Linv Q : (K × K × K) → (K × K × K)) (u0 : K) (u1 : (K × K × K) → K),
            ((∀ v w, L (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((L v).1 + (L w).1, (L v).2.1 + (L w).2.1, (L v).2.2 + (L w).2.2)) ∧
              (∀ t v, L (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (L v).1, t * (L v).2.1, t * (L v).2.2))) ∧
            ((∀ v w, Linv (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((Linv v).1 + (Linv w).1, (Linv v).2.1 + (Linv w).2.1, (Linv v).2.2 + (Linv w).2.2)) ∧
              (∀ t v, Linv (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (Linv v).1, t * (Linv v).2.1, t * (Linv v).2.2))) ∧
            (∀ v, L (Linv v) = v) ∧ (∀ v, Linv (L v) = v) ∧
            (∀ t v, Q (t * v.1, t * v.2.1, t * v.2.2) =
              ((t * t) * (Q v).1, (t * t) * (Q v).2.1, (t * t) * (Q v).2.2)) ∧
            u0 ≠ 0 ∧
            ((∀ v w, u1 (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = u1 v + u1 w) ∧
              (∀ t v, u1 (t * v.1, t * v.2.1, t * v.2.2) = t * u1 v)) ∧
            (∀ v, f2 (L v) = u0 * (v.1 * v.1 + v.2.1 * v.2.1)) ∧
            (∀ v, (f2 ((L v).1 + (Q v).1, (L v).2.1 + (Q v).2.1, (L v).2.2 + (Q v).2.2) -
                f2 (L v) - f2 (Q v)) + f3 (L v) =
              u0 * (v.2.2 * v.2.2 * v.2.2) + u1 v * (v.1 * v.1 + v.2.1 * v.2.1))) ∨
         (∃ (L Linv Q : (K × K × K) → (K × K × K)) (u0 : K) (u1 : (K × K × K) → K),
            ((∀ v w, L (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((L v).1 + (L w).1, (L v).2.1 + (L w).2.1, (L v).2.2 + (L w).2.2)) ∧
              (∀ t v, L (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (L v).1, t * (L v).2.1, t * (L v).2.2))) ∧
            ((∀ v w, Linv (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((Linv v).1 + (Linv w).1, (Linv v).2.1 + (Linv w).2.1, (Linv v).2.2 + (Linv w).2.2)) ∧
              (∀ t v, Linv (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (Linv v).1, t * (Linv v).2.1, t * (Linv v).2.2))) ∧
            (∀ v, L (Linv v) = v) ∧ (∀ v, Linv (L v) = v) ∧
            (∀ t v, Q (t * v.1, t * v.2.1, t * v.2.2) =
              ((t * t) * (Q v).1, (t * t) * (Q v).2.1, (t * t) * (Q v).2.2)) ∧
            u0 ≠ 0 ∧
            ((∀ v w, u1 (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = u1 v + u1 w) ∧
              (∀ t v, u1 (t * v.1, t * v.2.1, t * v.2.2) = t * u1 v)) ∧
            (∀ v, f2 (L v) = u0 * (v.1 * v.1 + v.2.1 * v.2.1)) ∧
            (∀ v, (f2 ((L v).1 + (Q v).1, (L v).2.1 + (Q v).2.1, (L v).2.2 + (Q v).2.2) -
                f2 (L v) - f2 (Q v)) + f3 (L v) =
              u0 * 0 + u1 v * (v.1 * v.1 + v.2.1 * v.2.1))) ∨
         (∃ (L Linv Q : (K × K × K) → (K × K × K)) (u0 : K) (u1 : (K × K × K) → K),
            ((∀ v w, L (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((L v).1 + (L w).1, (L v).2.1 + (L w).2.1, (L v).2.2 + (L w).2.2)) ∧
              (∀ t v, L (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (L v).1, t * (L v).2.1, t * (L v).2.2))) ∧
            ((∀ v w, Linv (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((Linv v).1 + (Linv w).1, (Linv v).2.1 + (Linv w).2.1, (Linv v).2.2 + (Linv w).2.2)) ∧
              (∀ t v, Linv (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (Linv v).1, t * (Linv v).2.1, t * (Linv v).2.2))) ∧
            (∀ v, L (Linv v) = v) ∧ (∀ v, Linv (L v) = v) ∧
            (∀ t v, Q (t * v.1, t * v.2.1, t * v.2.2) =
              ((t * t) * (Q v).1, (t * t) * (Q v).2.1, (t * t) * (Q v).2.2)) ∧
            u0 ≠ 0 ∧
            ((∀ v w, u1 (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = u1 v + u1 w) ∧
              (∀ t v, u1 (t * v.1, t * v.2.1, t * v.2.2) = t * u1 v)) ∧
            (∀ v, f2 (L v) = u0 * (v.1 * v.1)) ∧
            (∀ v, (f2 ((L v).1 + (Q v).1, (L v).2.1 + (Q v).2.1, (L v).2.2 + (Q v).2.2) -
                f2 (L v) - f2 (Q v)) + f3 (L v) =
              u0 * (v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2) + u1 v * (v.1 * v.1))) ∨
         (∃ (L Linv Q : (K × K × K) → (K × K × K)) (u0 : K) (u1 : (K × K × K) → K),
            ((∀ v w, L (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((L v).1 + (L w).1, (L v).2.1 + (L w).2.1, (L v).2.2 + (L w).2.2)) ∧
              (∀ t v, L (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (L v).1, t * (L v).2.1, t * (L v).2.2))) ∧
            ((∀ v w, Linv (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((Linv v).1 + (Linv w).1, (Linv v).2.1 + (Linv w).2.1, (Linv v).2.2 + (Linv w).2.2)) ∧
              (∀ t v, Linv (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (Linv v).1, t * (Linv v).2.1, t * (Linv v).2.2))) ∧
            (∀ v, L (Linv v) = v) ∧ (∀ v, Linv (L v) = v) ∧
            (∀ t v, Q (t * v.1, t * v.2.1, t * v.2.2) =
              ((t * t) * (Q v).1, (t * t) * (Q v).2.1, (t * t) * (Q v).2.2)) ∧
            u0 ≠ 0 ∧
            ((∀ v w, u1 (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = u1 v + u1 w) ∧
              (∀ t v, u1 (t * v.1, t * v.2.1, t * v.2.2) = t * u1 v)) ∧
            (∀ v, f2 (L v) = u0 * (v.1 * v.1)) ∧
            (∀ v, (f2 ((L v).1 + (Q v).1, (L v).2.1 + (Q v).2.1, (L v).2.2 + (Q v).2.2) -
                f2 (L v) - f2 (Q v)) + f3 (L v) =
              u0 * (v.2.1 * v.2.1 * v.2.2) + u1 v * (v.1 * v.1))) ∨
         (∃ (L Linv Q : (K × K × K) → (K × K × K)) (u0 : K) (u1 : (K × K × K) → K),
            ((∀ v w, L (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((L v).1 + (L w).1, (L v).2.1 + (L w).2.1, (L v).2.2 + (L w).2.2)) ∧
              (∀ t v, L (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (L v).1, t * (L v).2.1, t * (L v).2.2))) ∧
            ((∀ v w, Linv (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) =
                ((Linv v).1 + (Linv w).1, (Linv v).2.1 + (Linv w).2.1, (Linv v).2.2 + (Linv w).2.2)) ∧
              (∀ t v, Linv (t * v.1, t * v.2.1, t * v.2.2) =
                (t * (Linv v).1, t * (Linv v).2.1, t * (Linv v).2.2))) ∧
            (∀ v, L (Linv v) = v) ∧ (∀ v, Linv (L v) = v) ∧
            (∀ t v, Q (t * v.1, t * v.2.1, t * v.2.2) =
              ((t * t) * (Q v).1, (t * t) * (Q v).2.1, (t * t) * (Q v).2.2)) ∧
            u0 ≠ 0 ∧
            ((∀ v w, u1 (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = u1 v + u1 w) ∧
              (∀ t v, u1 (t * v.1, t * v.2.1, t * v.2.2) = t * u1 v)) ∧
            (∀ v, f2 (L v) = u0 * (v.1 * v.1)) ∧
            (∀ v, (f2 ((L v).1 + (Q v).1, (L v).2.1 + (Q v).2.1, (L v).2.2 + (Q v).2.2) -
                f2 (L v) - f2 (Q v)) + f3 (L v) =
              u0 * (v.2.1 * v.2.1 * v.2.1) + u1 v * (v.1 * v.1)))) →
        (¬ ∀ v, f2 v = 0) ∧
        (∀ (c : K) (lam : (K × K × K) → K), c ≠ 0 →
          ((∀ v w, lam (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) = lam v + lam w) ∧
            (∀ t v, lam (t * v.1, t * v.2.1, t * v.2.2) = t * lam v)) →
          (∀ v, f2 v = c * (lam v * lam v)) →
          ¬ ∃ h2 : (K × K × K) → K, ∀ v, f3 v = lam v * h2 v) := by
    intro f2 f3 hade
    constructor
    · intro hf2zero
      rcases hade with h | h | h | h | h | h
      · rcases h with ⟨L, _, _, u0, _, _, _, _, _, _, hu0, _, hdeg2, _⟩
        have h1 := hdeg2 (1, 0, 0)
        rw [hf2zero, one_mul, zero_mul, add_zero, add_zero, mul_one] at h1
        exact hu0 h1.symm
      · rcases h with ⟨L, _, _, u0, _, _, _, _, _, _, hu0, _, hdeg2, _⟩
        have h1 := hdeg2 (1, 0, 0)
        rw [hf2zero, one_mul, zero_mul, add_zero, mul_one] at h1
        exact hu0 h1.symm
      · rcases h with ⟨L, _, _, u0, _, _, _, _, _, _, hu0, _, hdeg2, _⟩
        have h1 := hdeg2 (1, 0, 0)
        rw [hf2zero, one_mul, zero_mul, add_zero, mul_one] at h1
        exact hu0 h1.symm
      · rcases h with ⟨L, _, _, u0, _, _, _, _, _, _, hu0, _, hdeg2, _⟩
        have h1 := hdeg2 (1, 0, 0)
        rw [hf2zero, one_mul, mul_one] at h1
        exact hu0 h1.symm
      · rcases h with ⟨L, _, _, u0, _, _, _, _, _, _, hu0, _, hdeg2, _⟩
        have h1 := hdeg2 (1, 0, 0)
        rw [hf2zero, one_mul, mul_one] at h1
        exact hu0 h1.symm
      · rcases h with ⟨L, _, _, u0, _, _, _, _, _, _, hu0, _, hdeg2, _⟩
        have h1 := hdeg2 (1, 0, 0)
        rw [hf2zero, one_mul, mul_one] at h1
        exact hu0 h1.symm
    · intro c lam hc hlam hf2 hdiv
      have hf2eq : f2 = fun v => c * (lam v * lam v) := funext hf2
      subst hf2eq
      rcases hade with h | h | h | h | h | h
      · exact not_rank1_A c lam f3 _ _ hc hlam
          (by rw [one_mul, zero_mul, add_zero, add_zero])
          (by rw [zero_mul, one_mul, zero_add, add_zero])
          (by rw [one_mul, zero_mul, add_zero, one_add_one_eq_two]) h
      · exact not_rank1_A c lam f3 _ _ hc hlam
          (by rw [one_mul, zero_mul, add_zero])
          (by rw [zero_mul, one_mul, zero_add])
          (by rw [one_mul, one_add_one_eq_two]) h
      · exact not_rank1_A c lam f3 _ _ hc hlam
          (by rw [one_mul, zero_mul, add_zero])
          (by rw [zero_mul, one_mul, zero_add])
          (by rw [one_mul, one_add_one_eq_two]) h
      · exact not_div_rank1_DE c lam f3 _ _ (0, 0, 1) hc hlam
          (by rw [zero_mul])
          (by rw [zero_mul, zero_mul, zero_add, one_mul, one_mul]) hdiv h
      · exact not_div_rank1_DE c lam f3 _ _ (0, 1, 1) hc hlam
          (by rw [zero_mul])
          (by rw [one_mul, one_mul]) hdiv h
      · exact not_div_rank1_DE c lam f3 _ _ (0, 1, 0) hc hlam
          (by rw [zero_mul])
          (by rw [one_mul, one_mul]) hdiv h
  refine ⟨hPart1, ?_, ?_, ?_⟩
  · -- Part (2): Complete pairwise 3-jet separation of ADE strata
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c lam f3 hc hlam
      exact ⟨not_rank1_A c lam f3 _ _ hc hlam
          (by rw [one_mul, zero_mul, add_zero, add_zero])
          (by rw [zero_mul, one_mul, zero_add, add_zero])
          (by rw [one_mul, zero_mul, add_zero, one_add_one_eq_two]),
        not_rank1_A c lam f3 _ _ hc hlam
          (by rw [one_mul, zero_mul, add_zero])
          (by rw [zero_mul, one_mul, zero_add])
          (by rw [one_mul, one_add_one_eq_two]),
        not_rank1_A c lam f3 _ _ hc hlam
          (by rw [one_mul, zero_mul, add_zero])
          (by rw [zero_mul, one_mul, zero_add])
          (by rw [one_mul, one_add_one_eq_two])⟩
    · -- ¬ ContactEquiv3 jD4 jDge5
      intro hce
      refine reduce_yz
        (fun v => v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2)
        (fun v => v.2.1 * v.2.1 * v.2.2) hce (fun a b c d u0 hu0 _ hpoly => ?_)
      dsimp only at hpoly
      have h10 := hpoly 1 0
      rw [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero, one_mul, mul_zero, mul_zero] at h10
      have h01 := hpoly 0 1
      rw [mul_zero, mul_one, zero_add, mul_zero, mul_one, zero_add, zero_mul, zero_mul, mul_zero] at h01
      have h11 := hpoly 1 1
      rw [mul_one, mul_one, mul_one, mul_one, one_mul, one_mul, mul_one] at h11
      have h1m1 := hpoly 1 (-1)
      rw [mul_one, mul_neg_one, mul_one, mul_neg_one, one_mul, one_mul, mul_neg_one] at h1m1
      have hm11 := hpoly (-1) 1
      rw [mul_neg_one, mul_one, mul_neg_one, mul_one, neg_mul_neg, one_mul, one_mul, mul_one] at hm11
      have h01' : (b * b + d * d) * d = 0 := by
        rw [add_mul]; exact h01
      have h10' : (a * a + c * c) * c = 0 := by
        rw [add_mul]; exact h10
      refine mul_eq_zero_elim (b * b + d * d) d h01' (fun hbd2 => ?_) (fun hd => ?_)
      · -- Case: b^2 + d^2 = 0
        refine mul_eq_zero_elim (a * a + c * c) c h10' (fun hac2 => ?_) (fun hc => ?_)
        · -- Subcase: a^2 + c^2 = 0 and b^2 + d^2 = 0
          have hsum_sq : ∀ y z : K,
              (a * y + b * z) * (a * y + b * z) + (c * y + d * z) * (c * y + d * z) =
              2 * (a * b + c * d) * (y * z) := by
            intro y z
            have hq1 : (a * y + b * z) * (a * y + b * z) =
                (a * a) * (y * y) + (b * b) * (z * z) + 2 * (a * b) * (y * z) := by
              rw [add_mul, mul_add, mul_add]
              have t1 : a * y * (a * y) = a * a * (y * y) := by
                rw [mul_assoc, ← mul_assoc y a y, mul_comm y a, mul_assoc a y y, ← mul_assoc]
              have t2 : b * z * (b * z) = b * b * (z * z) := by
                rw [mul_assoc, ← mul_assoc z b z, mul_comm z b, mul_assoc b z z, ← mul_assoc]
              have t3 : a * y * (b * z) = a * b * (y * z) := by
                rw [mul_assoc, ← mul_assoc y b z, mul_comm y b, mul_assoc b y z, ← mul_assoc]
              have t4 : b * z * (a * y) = a * b * (y * z) := by
                rw [mul_comm (b * z) (a * y)]; exact t3
              rw [t1, t2, t3, t4]
              rw [add_assoc, add_comm (a * b * (y * z)) (a * b * (y * z) + b * b * (z * z))]
              rw [add_assoc, add_comm (b * b * (z * z)) (a * b * (y * z))]
              rw [← add_assoc (a * b * (y * z)), add_comm (a * b * (y * z) + a * b * (y * z)) (b * b * (z * z))]
              rw [← add_assoc, add_self_eq_two_mul, ← mul_assoc 2 (a * b) (y * z)]
            have hq2 : (c * y + d * z) * (c * y + d * z) =
                (c * c) * (y * y) + (d * d) * (z * z) + 2 * (c * d) * (y * z) := by
              rw [add_mul, mul_add, mul_add]
              have t1 : c * y * (c * y) = c * c * (y * y) := by
                rw [mul_assoc, ← mul_assoc y c y, mul_comm y c, mul_assoc c y y, ← mul_assoc]
              have t2 : d * z * (d * z) = d * d * (z * z) := by
                rw [mul_assoc, ← mul_assoc z d z, mul_comm z d, mul_assoc d z z, ← mul_assoc]
              have t3 : c * y * (d * z) = c * d * (y * z) := by
                rw [mul_assoc, ← mul_assoc y d z, mul_comm y d, mul_assoc d y z, ← mul_assoc]
              have t4 : d * z * (c * y) = c * d * (y * z) := by
                rw [mul_comm (d * z) (c * y)]; exact t3
              rw [t1, t2, t3, t4]
              rw [add_assoc, add_comm (c * d * (y * z)) (c * d * (y * z) + d * d * (z * z))]
              rw [add_assoc, add_comm (d * d * (z * z)) (c * d * (y * z))]
              rw [← add_assoc (c * d * (y * z)), add_comm (c * d * (y * z) + c * d * (y * z)) (d * d * (z * z))]
              rw [← add_assoc, add_self_eq_two_mul, ← mul_assoc 2 (c * d) (y * z)]
            rw [hq1, hq2]
            have hcomb :
                (a * a * (y * y) + b * b * (z * z) + 2 * (a * b) * (y * z)) +
                (c * c * (y * y) + d * d * (z * z) + 2 * (c * d) * (y * z)) =
                (a * a + c * c) * (y * y) + (b * b + d * d) * (z * z) +
                2 * (a * b + c * d) * (y * z) := by
              rw [add_mul, add_mul, mul_add 2, add_mul]
              exact add_regrp _ _ _ _ _ _
            rw [hcomb, hac2, hbd2, zero_mul, zero_mul, add_zero, zero_add]
          have h11s : 2 * (a * b + c * d) * (c + d) = u0 := by
            have := hpoly 1 1
            rw [← add_mul, hsum_sq 1 1, one_mul, mul_one, mul_one, mul_one, one_mul, mul_one] at this
            exact this
          have h1m1s : 2 * (a * b + c * d) * (c + -d) = u0 := by
            have := hpoly 1 (-1)
            rw [← add_mul, hsum_sq 1 (-1), one_mul, mul_one, mul_neg_one, one_mul, one_mul, mul_neg_one] at this
            have hneg : -(2 * (a * b + c * d) * (c + -d)) = -u0 := by
              rw [neg_mul, mul_neg_one] at this
              exact this
            exact neg_inj' hneg
          have hadd_cd : 2 * (a * b + c * d) * (2 * c) = 2 * u0 := by
            have := add_eq h11s h1m1s
            rw [← mul_add, add_assoc c d (c + -d), add_comm d (c + -d), add_assoc c (-d) d,
              neg_add_cancel, add_zero, add_self_eq_two_mul c, add_self_eq_two_mul u0] at this
            exact this
          have hsub_cd : 2 * (a * b + c * d) * (2 * d) = 0 := by
            have := sub_eq h11s h1m1s
            rw [← mul_sub, sub_self, sub_eq_add_neg, neg_add', neg_neg,
              add_assoc c d (-c + d), add_comm d (-c + d), add_assoc (-c) d d,
              ← add_assoc c (-c) (d + d), add_neg_cancel, zero_add, add_self_eq_two_mul d] at this
            exact this
          have hTne : a * b + c * d ≠ 0 := by
            intro hT
            rw [hT, mul_zero, zero_mul] at hadd_cd
            exact hu0 (two_mul_eq_zero u0 hadd_cd.symm)
          have hTd : (a * b + c * d) * d = 0 := by
            have h4Td : (2 * 2) * ((a * b + c * d) * d) = 0 := by
              calc (2 * 2) * ((a * b + c * d) * d)
                  = 2 * (2 * ((a * b + c * d) * d)) := mul_assoc _ _ _
                _ = 2 * ((a * b + c * d) * (2 * d)) := by
                    rw [← mul_assoc 2 (a * b + c * d) d, mul_comm 2 (a * b + c * d), mul_assoc]
                _ = 2 * (a * b + c * d) * (2 * d) := (mul_assoc _ _ _).symm
                _ = 0 := hsub_cd
            exact mul_left_cancel_zero (2 * 2) _ four_ne_zero h4Td
          have hd0 : d = 0 := mul_left_cancel_zero (a * b + c * d) d hTne hTd
          rw [hd0, mul_zero, add_zero] at hbd2
          refine sq_eq_zero_elim b hbd2 (fun hb0 => ?_)
          rw [hb0, hd0, mul_zero, mul_zero, add_zero] at hTne
          exact hTne rfl
        · -- Subcase: c = 0 and b^2 + d^2 = 0
          rw [hc, zero_add] at h11
          rw [hc, neg_zero, zero_add] at hm11
          have h11' : (a * a + 2 * (a * b)) * d = u0 := by
            have hsq : (a + b) * (a + b) + d * d = a * a + 2 * (a * b) := by
              rw [sq_add_eq a b, add_assoc (a * a) (b * b) (2 * (a * b)),
                add_comm (b * b) (2 * (a * b)), ← add_assoc (a * a),
                add_assoc (a * a + 2 * (a * b)) (b * b) (d * d), hbd2, add_zero]
            rw [← add_mul, hsq] at h11
            exact h11
          have hm11' : (a * a + -(2 * (a * b))) * d = u0 := by
            have hsq : (-a + b) * (-a + b) + d * d = a * a + -(2 * (a * b)) := by
              rw [add_comm (-a) b, sq_sub_eq b a, mul_comm b a, add_comm (b * b) (a * a),
                add_assoc (a * a) (b * b), add_comm (b * b) (-(2 * (a * b))),
                ← add_assoc (a * a), add_assoc (a * a + -(2 * (a * b))) (b * b) (d * d),
                hbd2, add_zero]
            rw [← add_mul, hsq] at hm11
            exact hm11
          have hadd_a : 2 * (a * a * d) = 2 * u0 := by
            have := add_eq h11' hm11'
            rw [← add_mul, add_assoc (a * a) (2 * (a * b)),
              add_comm (2 * (a * b)) (a * a + -(2 * (a * b))),
              add_assoc (a * a) (-(2 * (a * b))) (2 * (a * b)),
              neg_add_cancel, add_zero, add_self_eq_two_mul (a * a),
              mul_assoc, add_self_eq_two_mul u0] at this
            exact this
          have hsub_a : (2 * 2) * (a * b * d) = 0 := by
            have := sub_eq h11' hm11'
            rw [← sub_mul, sub_self, sub_eq_add_neg, neg_add', neg_neg,
              add_assoc (a * a) (2 * (a * b)),
              add_comm (2 * (a * b)) (-(a * a) + 2 * (a * b)),
              add_assoc (-(a * a)) (2 * (a * b)) (2 * (a * b)),
              ← add_assoc (a * a) (-(a * a)), add_neg_cancel, zero_add,
              add_self_eq_two_mul (2 * (a * b)), ← mul_assoc 2 2 (a * b), mul_assoc] at this
            exact this
          have ha2d : a * a * d = u0 := two_mul_eq_zero _ (by
            have := congrArg (fun x => x - 2 * u0) hadd_a
            rw [← mul_sub, sub_self] at this
            exact this) |> fun h => by
              have := congrArg (fun x => x + u0) h
              rw [sub_add_cancel, zero_add] at this
              exact this
          have habd : a * b * d = 0 := mul_left_cancel_zero (2 * 2) _ four_ne_zero hsub_a
          have ha_ne : a ≠ 0 := by
            intro ha0; rw [ha0, zero_mul, zero_mul] at ha2d; exact hu0 ha2d.symm
          have hd_ne : d ≠ 0 := by
            intro hd0; rw [hd0, mul_zero] at ha2d; exact hu0 ha2d.symm
          have hb0 : b = 0 := by
            have hab : a * b = 0 := mul_right_cancel_zero (a * b) d hd_ne habd
            exact mul_left_cancel_zero a b ha_ne hab
          rw [hb0, zero_mul, zero_add] at hbd2
          exact sq_eq_zero_elim d hbd2 hd_ne
      · -- Case: d = 0
        rw [hd, add_zero] at h11
        rw [hd, neg_zero, add_zero] at h1m1
        have hadd_b : (2 * (a * a + c * c) + 2 * (b * b)) * c = 0 := by
          have := add_eq h11 h1m1
          rw [add_neg_cancel] at this
          rw [← add_mul, ← add_mul, ← add_mul] at this
          have hsq : ((a + b) * (a + b) + c * c) + ((a + -b) * (a + -b) + c * c) =
              2 * (a * a + c * c) + 2 * (b * b) := by
            rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
              mul_neg, neg_mul, neg_mul_neg, mul_comm b a]
            have h1 : a * a + a * b + (a * b + b * b) = a * a + b * b + (a * b + a * b) := by
              rw [add_assoc (a * a), add_comm (a * b) (a * b + b * b),
                add_assoc (a * b) (b * b) (a * b), add_comm (b * b) (a * b),
                ← add_assoc (a * b) (a * b) (b * b), add_comm (a * b + a * b) (b * b),
                ← add_assoc]
            have h2' : a * a + -(a * b) + (-(a * b) + b * b) =
                a * a + b * b + -(a * b + a * b) := by
              rw [add_assoc (a * a), add_comm (-(a * b)) (-(a * b) + b * b),
                add_assoc (-(a * b)) (b * b) (-(a * b)), add_comm (b * b) (-(a * b)),
                ← add_assoc (-(a * b)) (-(a * b)) (b * b),
                add_comm (-(a * b) + -(a * b)) (b * b), ← add_assoc, ← neg_add']
            rw [h1, h2']
            let X := a * a + b * b
            let Y := a * b + a * b
            have h3 : (X + Y + c * c) + (X + -Y + c * c) = (X + X) + (c * c + c * c) := by
              rw [add_regrp X Y (c * c) X (-Y) (c * c), add_neg_cancel, add_zero]
            change (X + Y + c * c) + (X + -Y + c * c) = _
            rw [h3]
            change (a * a + b * b + (a * a + b * b)) + (c * c + c * c) = _
            rw [add_assoc (a * a) (b * b) (a * a + b * b),
              add_comm (b * b) (a * a + b * b), add_assoc (a * a) (b * b) (b * b),
              ← add_assoc (a * a) (a * a) (b * b + b * b),
              add_assoc (a * a + a * a) (b * b + b * b) (c * c + c * c),
              add_comm (b * b + b * b) (c * c + c * c),
              ← add_assoc (a * a + a * a) (c * c + c * c) (b * b + b * b),
              add_self_eq_two_mul (a * a), add_self_eq_two_mul (c * c),
              add_self_eq_two_mul (b * b), ← mul_add]
          rw [hsq] at this
          exact this
        rw [add_mul, mul_assoc 2 (a * a + c * c) c, h10', mul_zero, zero_add, mul_assoc] at hadd_b
        have hb2c : b * b * c = 0 := two_mul_eq_zero _ hadd_b
        have hsub_b : (2 * 2) * (a * b * c) = 2 * u0 := by
          have := sub_eq h11 h1m1
          rw [sub_neg_eq_add', add_self_eq_two_mul u0, ← add_mul, ← add_mul, ← sub_mul] at this
          have hsq : ((a + b) * (a + b) + c * c) - ((a + -b) * (a + -b) + c * c) =
              (2 * 2) * (a * b) := by
            rw [add_sub_add_right_eq_sub', add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
              mul_neg, neg_mul, neg_mul_neg, mul_comm b a]
            have h1 : a * a + a * b + (a * b + b * b) = a * a + b * b + (a * b + a * b) := by
              rw [add_assoc (a * a), add_comm (a * b) (a * b + b * b),
                add_assoc (a * b) (b * b) (a * b), add_comm (b * b) (a * b),
                ← add_assoc (a * b) (a * b) (b * b), add_comm (a * b + a * b) (b * b),
                ← add_assoc]
            have h2' : a * a + -(a * b) + (-(a * b) + b * b) =
                a * a + b * b + -(a * b + a * b) := by
              rw [add_assoc (a * a), add_comm (-(a * b)) (-(a * b) + b * b),
                add_assoc (-(a * b)) (b * b) (-(a * b)), add_comm (b * b) (-(a * b)),
                ← add_assoc (-(a * b)) (-(a * b)) (b * b),
                add_comm (-(a * b) + -(a * b)) (b * b), ← add_assoc, ← neg_add']
            rw [h1, h2', add_sub_add_left_eq_sub', sub_neg_eq_add',
              add_self_eq_two_mul (a * b), add_self_eq_two_mul (2 * (a * b)), ← mul_assoc]
          rw [hsq, mul_assoc] at this
          exact this
        have hc_ne : c ≠ 0 := by
          intro hc0; rw [hc0, mul_zero, mul_zero] at hsub_b
          exact hu0 (two_mul_eq_zero u0 hsub_b.symm)
        have hb_ne : b ≠ 0 := by
          intro hb0; rw [hb0, mul_zero, zero_mul, mul_zero] at hsub_b
          exact hu0 (two_mul_eq_zero u0 hsub_b.symm)
        have hb2 : b * b = 0 := mul_right_cancel_zero (b * b) c hc_ne hb2c
        exact sq_eq_zero_elim b hb2 hb_ne
    · -- ¬ ContactEquiv3 jDge5 jD4
      intro hce
      refine reduce_yz
        (fun v => v.2.1 * v.2.1 * v.2.2)
        (fun v => v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2)
        hce (fun a b c d u0 hu0 _ hpoly => ?_)
      dsimp only at hpoly
      have h10 := hpoly 1 0
      rw [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero,
        one_mul, mul_zero, zero_mul, zero_mul, add_zero, mul_zero] at h10
      have h01 := hpoly 0 1
      rw [mul_zero, mul_one, zero_add, mul_zero, mul_one, zero_add,
        zero_mul, zero_mul, one_mul, one_mul, zero_add, mul_one] at h01
      have h11 := hpoly 1 1
      rw [mul_one, mul_one, mul_one, mul_one, one_mul, one_mul,
        one_add_one_eq_two] at h11
      have hm11 := hpoly (-1) 1
      rw [mul_neg_one, mul_one, mul_neg_one, mul_one, neg_mul_neg, one_mul, one_mul,
        one_add_one_eq_two] at hm11
      have hexp1 : (a + b) * (a + b) * (c + d) =
          (a * a * d + 2 * (a * b * c) + b * b * d) +
          (a * a * c + 2 * (a * b * d) + b * b * c) := by
        have hsq : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
          rw [add_mul, mul_add, mul_add, mul_comm b a, add_assoc (a * a),
            ← add_assoc (a * b) (a * b) (b * b), add_self_eq_two_mul, ← add_assoc]
        rw [hsq, mul_add, add_mul, add_mul, add_mul, add_mul,
          mul_assoc 2 (a * b) c, mul_assoc 2 (a * b) d]
        let X1 := a * a * d
        let X2 := 2 * (a * b * c)
        let X3 := b * b * d
        let Y1 := a * a * c
        let Y2 := 2 * (a * b * d)
        let Y3 := b * b * c
        change (Y1 + X2 + Y3) + (X1 + Y2 + X3) = (X1 + X2 + X3) + (Y1 + Y2 + Y3)
        rw [add_regrp Y1 X2 Y3 X1 Y2 X3, add_comm Y1 X1, add_comm Y3 X3, ← add_regrp X1 X2 X3 Y1 Y2 Y3]
      have hexp2 : (-a + b) * (-a + b) * (-c + d) =
          (a * a * d + 2 * (a * b * c) + b * b * d) +
          -(a * a * c + 2 * (a * b * d) + b * b * c) := by
        have hsq : (-a + b) * (-a + b) = a * a + -(2 * (a * b)) + b * b := by
          rw [add_mul, mul_add, mul_add, neg_mul_neg, neg_mul, mul_neg, mul_comm b a,
            add_assoc (a * a), ← add_assoc (-(a * b)) (-(a * b)) (b * b),
            ← neg_add', add_self_eq_two_mul, ← add_assoc]
        rw [hsq, mul_add, add_mul, add_mul, add_mul, add_mul,
          mul_neg, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg,
          mul_assoc 2 (a * b) c, mul_assoc 2 (a * b) d, neg_add', neg_add']
        let X1 := a * a * d
        let X2 := 2 * (a * b * c)
        let X3 := b * b * d
        let Y1 := -(a * a * c)
        let Y2 := -(2 * (a * b * d))
        let Y3 := -(b * b * c)
        change (Y1 + X2 + Y3) + (X1 + Y2 + X3) = (X1 + X2 + X3) + (Y1 + Y2 + Y3)
        rw [add_regrp Y1 X2 Y3 X1 Y2 X3, add_comm Y1 X1, add_comm Y3 X3, ← add_regrp X1 X2 X3 Y1 Y2 Y3]
      rw [hexp1] at h11
      rw [hexp2] at hm11
      have hsum : a * a * d + 2 * (a * b * c) = u0 := by
        have h2s := add_eq h11 hm11
        let P := a * a * d + 2 * (a * b * c) + b * b * d
        let R := a * a * c + 2 * (a * b * d) + b * b * c
        have hPR : (P + R) + (P + -R) = 2 * P := by
          rw [add_assoc P R (P + -R), add_comm R (P + -R), add_assoc P (-R) R,
            neg_add_cancel, add_zero, add_self_eq_two_mul]
        change (P + R) + (P + -R) = u0 * 2 + u0 * 2 at h2s
        rw [hPR, add_self_eq_two_mul (u0 * 2)] at h2s
        have hP : P = u0 * 2 := by
          have := congrArg (fun x => x - 2 * (u0 * 2)) h2s
          rw [← mul_sub, sub_self] at this
          have h0 := two_mul_eq_zero _ this
          have := congrArg (fun x => x + u0 * 2) h0
          rw [sub_add_cancel, zero_add] at this
          exact this
        change a * a * d + 2 * (a * b * c) + b * b * d = u0 * 2 at hP
        rw [h01, mul_comm u0 2, ← add_self_eq_two_mul u0] at hP
        have := congrArg (fun x => x - u0) hP
        rw [add_sub_cancel_right, add_sub_cancel_right] at this
        exact this
      have hdiff : b * (2 * (a * d) + b * c) = 0 := by
        have h2d := sub_eq h11 hm11
        let P := a * a * d + 2 * (a * b * c) + b * b * d
        let R := a * a * c + 2 * (a * b * d) + b * b * c
        have hPR : (P + R) - (P + -R) = 2 * R := by
          rw [add_sub_add_left_eq_sub', sub_neg_eq_add', add_self_eq_two_mul]
        change (P + R) - (P + -R) = u0 * 2 - u0 * 2 at h2d
        rw [hPR, sub_self] at h2d
        have hR : R = 0 := two_mul_eq_zero _ h2d
        change a * a * c + 2 * (a * b * d) + b * b * c = 0 at hR
        rw [h10, zero_add] at hR
        have hfac : 2 * (a * b * d) + b * b * c = b * (2 * (a * d) + b * c) := by
          rw [mul_add, mul_assoc b b c]
          have ht : 2 * (a * b * d) = b * (2 * (a * d)) := by
            rw [mul_assoc a b d, mul_comm a (b * d), mul_assoc b d a,
              ← mul_assoc 2 b (d * a), mul_comm 2 b, mul_assoc b 2 (d * a), mul_comm d a]
          rw [ht]
        rw [← hfac]
        exact hR
      have hb_ne : b ≠ 0 := by
        intro hb0; rw [hb0, zero_mul, zero_mul] at h01; exact hu0 h01.symm
      have hbc : b * c = -(2 * (a * d)) := by
        have h0 := mul_left_cancel_zero b _ hb_ne hdiff
        have := congrArg (fun x => x - 2 * (a * d)) h0
        rw [add_sub_cancel_left', zero_sub] at this
        exact this
      have ha3d : a * a * (a * d) = 0 := by
        have h0 : 2 * (a * a * (a * d)) = 0 := by
          have hb0 : b * (a * a * c) = 0 := by rw [h10, mul_zero]
          have hrew : b * (a * a * c) = -(2 * (a * a * (a * d))) := by
            calc b * (a * a * c) = a * a * (b * c) := by
                    rw [← mul_assoc, mul_comm b (a * a), mul_assoc]
              _ = a * a * -(2 * (a * d)) := by rw [hbc]
              _ = -(a * a * (2 * (a * d))) := mul_neg _ _
              _ = -(2 * (a * a * (a * d))) := by
                    rw [← mul_assoc, mul_comm (a * a) 2, mul_assoc]
          rw [hrew] at hb0
          exact neg_inj' (by rw [hb0, neg_zero])
        exact two_mul_eq_zero _ h0
      have hu0_eq : u0 = a * a * d + -(2 * 2 * (a * a * d)) := by
        calc u0 = a * a * d + 2 * (a * b * c) := hsum.symm
          _ = a * a * d + 2 * (a * (b * c)) := by rw [mul_assoc a b c]
          _ = a * a * d + 2 * (a * -(2 * (a * d))) := by rw [hbc]
          _ = a * a * d + -(2 * 2 * (a * a * d)) := by
                rw [mul_neg, mul_neg]
                congr 2
                rw [← mul_assoc a 2 (a * d), mul_comm a 2, mul_assoc 2 a (a * d),
                  ← mul_assoc 2 2 (a * (a * d)), mul_assoc a a d]
      have hua : u0 * a = 0 := by
        rw [hu0_eq, add_mul, neg_mul]
        have h1 : a * a * d * a = 0 := by
          rw [mul_assoc (a * a) d a, mul_comm d a]; exact ha3d
        rw [h1, mul_assoc (2 * 2), h1, mul_zero, neg_zero, add_zero]
      have ha0 : a = 0 := mul_left_cancel_zero u0 a hu0 hua
      rw [ha0, zero_mul, zero_mul, mul_zero, neg_zero, add_zero] at hu0_eq
      exact hu0 hu0_eq
    · -- ¬ ContactEquiv3 jD4 jE
      intro hce
      refine reduce_yz
        (fun v => v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2)
        (fun v => v.2.1 * v.2.1 * v.2.1)
        hce (fun a b c d u0 hu0 hbd hpoly => ?_)
      dsimp only at hpoly
      have h10 := hpoly 1 0
      rw [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero, one_mul, one_mul, mul_one] at h10
      have h01 := hpoly 0 1
      rw [mul_zero, mul_one, zero_add, mul_zero, mul_one, zero_add, zero_mul, zero_mul, mul_zero] at h01
      have h11 := hpoly 1 1
      rw [mul_one, mul_one, mul_one, mul_one, one_mul, one_mul, mul_one] at h11
      have h1m1 := hpoly 1 (-1)
      rw [mul_one, mul_neg_one, mul_one, mul_neg_one, one_mul, one_mul, mul_one] at h1m1
      have h10' : (a * a + c * c) * c = u0 := by rw [add_mul]; exact h10
      have h01' : (b * b + d * d) * d = 0 := by rw [add_mul]; exact h01
      have hS_ne : a * a + c * c ≠ 0 := by
        intro hS; rw [hS, zero_mul] at h10'; exact hu0 h10'.symm
      have hc_ne : c ≠ 0 := by
        intro hc0; rw [hc0, mul_zero] at h10'; exact hu0 h10'.symm
      refine mul_eq_zero_elim (b * b + d * d) d h01' (fun hbd2 => ?_) (fun hd0 => ?_)
      · -- Case: b^2 + d^2 = 0
        let S := a * a + c * c
        let T := a * b + c * d
        have hsq_p : (a + b) * (a + b) + (c + d) * (c + d) = S + 2 * T := by
          rw [sq_add_eq a b, sq_add_eq c d, add_regrp, hbd2, add_zero, ← mul_add]
        have hsq_m : (a + -b) * (a + -b) + (c + -d) * (c + -d) = S + -(2 * T) := by
          rw [sq_sub_eq a b, sq_sub_eq c d, add_regrp, hbd2, add_zero, ← neg_add', ← mul_add]
        rw [← add_mul, hsq_p] at h11
        rw [← add_mul, hsq_m] at h1m1
        have hp : (S + 2 * T) * (c + d) = (S * c + 2 * (T * d)) + (S * d + 2 * (T * c)) := by
          rw [add_mul, mul_add, mul_add, mul_assoc 2 T c, mul_assoc 2 T d]
          rw [add_assoc (S * c), add_comm (S * d) (2 * (T * c) + 2 * (T * d)),
            add_assoc (2 * (T * c)) (2 * (T * d)) (S * d),
            add_comm (2 * (T * d)) (S * d),
            ← add_assoc (2 * (T * c)) (S * d) (2 * (T * d)),
            add_comm (2 * (T * c) + S * d) (2 * (T * d)),
            ← add_assoc (S * c) (2 * (T * d)), add_comm (2 * (T * c)) (S * d)]
        have hm : (S + -(2 * T)) * (c + -d) = (S * c + 2 * (T * d)) + -(S * d + 2 * (T * c)) := by
          rw [add_mul, mul_add, mul_add, mul_neg S d, neg_mul (2 * T) c, neg_mul_neg (2 * T) d,
            mul_assoc 2 T c, mul_assoc 2 T d, neg_add']
          rw [add_assoc (S * c), add_comm (-(S * d)) (-(2 * (T * c)) + 2 * (T * d)),
            add_assoc (-(2 * (T * c))) (2 * (T * d)) (-(S * d)),
            add_comm (2 * (T * d)) (-(S * d)),
            ← add_assoc (-(2 * (T * c))) (-(S * d)) (2 * (T * d)),
            add_comm (-(2 * (T * c)) + -(S * d)) (2 * (T * d)),
            ← add_assoc (S * c) (2 * (T * d)), add_comm (-(2 * (T * c))) (-(S * d))]
        rw [hp] at h11
        rw [hm] at h1m1
        have hTd : T * d = 0 := by
          have hsum := add_eq h11 h1m1
          let P := S * c + 2 * (T * d)
          let R := S * d + 2 * (T * c)
          have hPR : (P + R) + (P + -R) = 2 * P := by
            rw [add_assoc P R (P + -R), add_comm R (P + -R), add_assoc P (-R) R,
              neg_add_cancel, add_zero, add_self_eq_two_mul]
          change (P + R) + (P + -R) = u0 + u0 at hsum
          rw [hPR, add_self_eq_two_mul u0] at hsum
          have hP : P = u0 := by
            have := congrArg (fun x => x - 2 * u0) hsum
            rw [← mul_sub, sub_self] at this
            have h0 := two_mul_eq_zero _ this
            have := congrArg (fun x => x + u0) h0
            rw [sub_add_cancel, zero_add] at this
            exact this
          change S * c + 2 * (T * d) = u0 at hP
          rw [h10'] at hP
          have := congrArg (fun x => x - u0) hP
          rw [add_sub_cancel_left', sub_self] at this
          exact two_mul_eq_zero _ this
        have hSd : S * d + 2 * (T * c) = 0 := by
          have hsub := sub_eq h11 h1m1
          let P := S * c + 2 * (T * d)
          let R := S * d + 2 * (T * c)
          have hPR : (P + R) - (P + -R) = 2 * R := by
            rw [add_sub_add_left_eq_sub', sub_neg_eq_add', add_self_eq_two_mul]
          change (P + R) - (P + -R) = u0 - u0 at hsub
          rw [hPR, sub_self] at hsub
          exact two_mul_eq_zero _ hsub
        have hSd2 : S * (d * d) = 0 := by
          have := congrArg (fun x => x * d) hSd
          rw [add_mul, zero_mul, mul_assoc S d d,
            mul_assoc 2 (T * c) d, mul_assoc T c d, mul_comm c d,
            ← mul_assoc T d c, hTd, zero_mul, mul_zero, add_zero] at this
          exact this
        have hd2 : d * d = 0 := mul_left_cancel_zero S (d * d) hS_ne hSd2
        refine sq_eq_zero_elim d hd2 (fun hd0 => ?_)
        rw [hd0, mul_zero, add_zero] at hbd2
        refine sq_eq_zero_elim b hbd2 (fun hb0 => ?_)
        exact hbd ⟨hb0, hd0⟩
      · -- Case: d = 0
        rw [hd0, add_zero] at h11
        rw [hd0, neg_zero, add_zero] at h1m1
        have hadd := add_eq h11 h1m1
        rw [← add_mul, ← add_mul, ← add_mul, add_self_eq_two_mul u0] at hadd
        have hsq : ((a + b) * (a + b) + c * c) + ((a + -b) * (a + -b) + c * c) =
            2 * (a * a + c * c) + 2 * (b * b) := by
          rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
            mul_neg, neg_mul, neg_mul_neg, mul_comm b a]
          have h1 : a * a + a * b + (a * b + b * b) = a * a + b * b + (a * b + a * b) := by
            rw [add_assoc (a * a), add_comm (a * b) (a * b + b * b),
              add_assoc (a * b) (b * b) (a * b), add_comm (b * b) (a * b),
              ← add_assoc (a * b) (a * b) (b * b), add_comm (a * b + a * b) (b * b),
              ← add_assoc]
          have h2' : a * a + -(a * b) + (-(a * b) + b * b) =
              a * a + b * b + -(a * b + a * b) := by
            rw [add_assoc (a * a), add_comm (-(a * b)) (-(a * b) + b * b),
              add_assoc (-(a * b)) (b * b) (-(a * b)), add_comm (b * b) (-(a * b)),
              ← add_assoc (-(a * b)) (-(a * b)) (b * b),
              add_comm (-(a * b) + -(a * b)) (b * b), ← add_assoc, ← neg_add']
          rw [h1, h2']
          let X := a * a + b * b
          let Y := a * b + a * b
          have h3 : (X + Y + c * c) + (X + -Y + c * c) = (X + X) + (c * c + c * c) := by
            rw [add_regrp X Y (c * c) X (-Y) (c * c), add_neg_cancel, add_zero]
          change (X + Y + c * c) + (X + -Y + c * c) = _
          rw [h3]
          change (a * a + b * b + (a * a + b * b)) + (c * c + c * c) = _
          rw [add_assoc (a * a) (b * b) (a * a + b * b),
            add_comm (b * b) (a * a + b * b), add_assoc (a * a) (b * b) (b * b),
            ← add_assoc (a * a) (a * a) (b * b + b * b),
            add_assoc (a * a + a * a) (b * b + b * b) (c * c + c * c),
            add_comm (b * b + b * b) (c * c + c * c),
            ← add_assoc (a * a + a * a) (c * c + c * c) (b * b + b * b),
            add_self_eq_two_mul (a * a), add_self_eq_two_mul (c * c),
            add_self_eq_two_mul (b * b), ← mul_add]
        rw [hsq, add_mul, mul_assoc 2 (a * a + c * c) c, h10', mul_assoc 2 (b * b) c] at hadd
        have hb2c : b * b * c = 0 := by
          have := congrArg (fun x => x - 2 * u0) hadd
          rw [add_sub_cancel_left', sub_self] at this
          exact two_mul_eq_zero _ this
        have hb2 : b * b = 0 := mul_right_cancel_zero (b * b) c hc_ne hb2c
        refine sq_eq_zero_elim b hb2 (fun hb0 => ?_)
        exact hbd ⟨hb0, hd0⟩
    · -- ¬ ContactEquiv3 jE jD4
      intro hce
      refine reduce_yz
        (fun v => v.2.1 * v.2.1 * v.2.1)
        (fun v => v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2)
        hce (fun a b _ _ u0 hu0 _ hpoly => ?_)
      dsimp only at hpoly
      have h10 := hpoly 1 0
      rw [mul_one, mul_zero, add_zero, one_mul, mul_zero, zero_mul, zero_mul, add_zero, mul_zero] at h10
      have h01 := hpoly 0 1
      rw [mul_zero, mul_one, zero_add, zero_mul, zero_mul, one_mul, one_mul, zero_add, mul_one] at h01
      have h11 := hpoly 1 1
      rw [mul_one, mul_one, one_mul, one_mul, one_add_one_eq_two] at h11
      refine mul_eq_zero_elim (a * a) a h10 (fun ha2 => ?_) (fun ha0 => ?_)
      · refine sq_eq_zero_elim a ha2 (fun ha0 => ?_)
        rw [ha0, zero_add] at h11
        rw [h01, mul_comm u0 2, ← add_self_eq_two_mul u0] at h11
        have := congrArg (fun x => x - u0) h11
        rw [sub_self, add_sub_cancel_left'] at this
        exact hu0 this.symm
      · rw [ha0, zero_add] at h11
        rw [h01, mul_comm u0 2, ← add_self_eq_two_mul u0] at h11
        have := congrArg (fun x => x - u0) h11
        rw [sub_self, add_sub_cancel_left'] at this
        exact hu0 this.symm
    · -- ¬ ContactEquiv3 jDge5 jE
      intro hce
      refine reduce_yz
        (fun v => v.2.1 * v.2.1 * v.2.2)
        (fun v => v.2.1 * v.2.1 * v.2.1)
        hce (fun a b c d u0 hu0 hbd hpoly => ?_)
      dsimp only at hpoly
      have h10 := hpoly 1 0
      rw [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero, one_mul, one_mul, mul_one] at h10
      have h01 := hpoly 0 1
      rw [mul_zero, mul_one, zero_add, mul_zero, mul_one, zero_add, zero_mul, zero_mul, mul_zero] at h01
      have h11 := hpoly 1 1
      rw [mul_one, mul_one, mul_one, mul_one, one_mul, one_mul, mul_one] at h11
      have h1m1 := hpoly 1 (-1)
      rw [mul_one, mul_neg_one, mul_one, mul_neg_one, one_mul, one_mul, mul_one] at h1m1
      have ha_ne : a ≠ 0 := by
        intro ha0; rw [ha0, zero_mul, zero_mul] at h10; exact hu0 h10.symm
      have hc_ne : c ≠ 0 := by
        intro hc0; rw [hc0, mul_zero] at h10; exact hu0 h10.symm
      refine mul_eq_zero_elim (b * b) d h01 (fun hb2 => ?_) (fun hd0 => ?_)
      · refine sq_eq_zero_elim b hb2 (fun hb0 => ?_)
        rw [hb0, add_zero, mul_add, h10] at h11
        have ha2d : a * a * d = 0 := by
          have := congrArg (fun x => x - u0) h11
          rw [add_sub_cancel_left', sub_self] at this
          exact this
        have ha2_ne : a * a ≠ 0 := by
          intro h0; exact sq_eq_zero_elim a h0 ha_ne
        have hd0 : d = 0 := mul_left_cancel_zero (a * a) d ha2_ne ha2d
        exact hbd ⟨hb0, hd0⟩
      · rw [hd0, add_zero] at h11
        rw [hd0, neg_zero, add_zero] at h1m1
        have hadd := add_eq h11 h1m1
        rw [← add_mul, add_self_eq_two_mul u0] at hadd
        have hsq : (a + b) * (a + b) + (a + -b) * (a + -b) = 2 * (a * a) + 2 * (b * b) := by
          rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
            mul_neg, neg_mul, neg_mul_neg, mul_comm b a]
          have h1 : a * a + a * b + (a * b + b * b) = a * a + b * b + (a * b + a * b) := by
            rw [add_assoc (a * a), add_comm (a * b) (a * b + b * b),
              add_assoc (a * b) (b * b) (a * b), add_comm (b * b) (a * b),
              ← add_assoc (a * b) (a * b) (b * b), add_comm (a * b + a * b) (b * b),
              ← add_assoc]
          have h2' : a * a + -(a * b) + (-(a * b) + b * b) =
              a * a + b * b + -(a * b + a * b) := by
            rw [add_assoc (a * a), add_comm (-(a * b)) (-(a * b) + b * b),
              add_assoc (-(a * b)) (b * b) (-(a * b)), add_comm (b * b) (-(a * b)),
              ← add_assoc (-(a * b)) (-(a * b)) (b * b),
              add_comm (-(a * b) + -(a * b)) (b * b), ← add_assoc, ← neg_add']
          rw [h1, h2']
          let X := a * a + b * b
          let Y := a * b + a * b
          have h3 : (X + Y) + (X + -Y) = X + X := by
            rw [add_assoc X Y (X + -Y), add_comm Y (X + -Y), add_assoc X (-Y) Y,
              neg_add_cancel, add_zero]
          change (X + Y) + (X + -Y) = _
          rw [h3]
          change a * a + b * b + (a * a + b * b) = _
          rw [add_assoc (a * a) (b * b) (a * a + b * b),
            add_comm (b * b) (a * a + b * b), add_assoc (a * a) (b * b) (b * b),
            ← add_assoc (a * a) (a * a) (b * b + b * b),
            add_self_eq_two_mul (a * a), add_self_eq_two_mul (b * b)]
        rw [hsq, add_mul, mul_assoc 2 (a * a) c, h10, mul_assoc 2 (b * b) c] at hadd
        have hb2c : b * b * c = 0 := by
          have := congrArg (fun x => x - 2 * u0) hadd
          rw [add_sub_cancel_left', sub_self] at this
          exact two_mul_eq_zero _ this
        have hb2 : b * b = 0 := mul_right_cancel_zero (b * b) c hc_ne hb2c
        refine sq_eq_zero_elim b hb2 (fun hb0 => ?_)
        exact hbd ⟨hb0, hd0⟩
    · -- ¬ ContactEquiv3 jE jDge5
      intro hce
      refine reduce_yz
        (fun v => v.2.1 * v.2.1 * v.2.1)
        (fun v => v.2.1 * v.2.1 * v.2.2)
        hce (fun a b _ _ u0 hu0 _ hpoly => ?_)
      dsimp only at hpoly
      have h10 := hpoly 1 0
      rw [mul_one, mul_zero, add_zero, one_mul, mul_zero, mul_zero] at h10
      have h01 := hpoly 0 1
      rw [mul_zero, mul_one, zero_add, zero_mul, zero_mul, mul_zero] at h01
      have h11 := hpoly 1 1
      rw [mul_one, mul_one, one_mul, one_mul, mul_one] at h11
      have ha_elim : a = 0 → b = 0 → False := by
        intro ha0 hb0
        rw [ha0, hb0, add_zero, zero_mul, zero_mul] at h11
        exact hu0 h11.symm
      refine mul_eq_zero_elim (a * a) a h10 (fun ha2 => ?_) (fun ha0 => ?_)
      · refine sq_eq_zero_elim a ha2 (fun ha0 => ?_)
        refine mul_eq_zero_elim (b * b) b h01 (fun hb2 => ?_) (fun hb0 => ha_elim ha0 hb0)
        exact sq_eq_zero_elim b hb2 (fun hb0 => ha_elim ha0 hb0)
      · refine mul_eq_zero_elim (b * b) b h01 (fun hb2 => ?_) (fun hb0 => ha_elim ha0 hb0)
        exact sq_eq_zero_elim b hb2 (fun hb0 => ha_elim ha0 hb0)
  · -- Part (3): Concrete surface x^2 + x^5 + y^5 + z^5 from MO 95020
    refine ⟨?_, ?_, ?_⟩
    · have h0pow : ∀ n : Nat, (0 : K) ^ (n + 1) = 0 := by
        intro n; rw [pow_succ, mul_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h0pow 1, h0pow 4, add_zero, add_zero, add_zero]
      · rw [mul_zero, h0pow 3, mul_zero, add_zero]
      · rw [h0pow 3, mul_zero]
      · rw [h0pow 3, mul_zero]
    · intro t v
      have hpow2 : ∀ a : K, (t * a) ^ 2 = t ^ 2 * (a * a) := by
        intro a
        rw [pow_succ, pow_succ, pow_zero, one_mul, pow_succ, pow_succ, pow_zero, one_mul]
        rw [mul_assoc t a (t * a), ← mul_assoc a t a, mul_comm a t, mul_assoc t a a, ← mul_assoc]
      have hpow5 : ∀ a : K, (t * a) ^ 5 = t ^ 5 * a ^ 5 := by
        intro a
        have hm : ∀ n : Nat, (t * a) ^ n = t ^ n * a ^ n := by
          intro n
          induction n with
          | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
          | succ k ih =>
            rw [pow_succ, pow_succ, pow_succ, ih]
            rw [mul_assoc (t ^ k) (a ^ k) (t * a), ← mul_assoc (a ^ k) t a,
              mul_comm (a ^ k) t, mul_assoc t (a ^ k) a, ← mul_assoc]
        exact hm 5
      rw [hpow2, hpow5, hpow5, hpow5, mul_add, mul_add, add_assoc, add_assoc, ← add_assoc (t ^ 5 * v.1 ^ 5)]
    · intro hade
      have h1 := (hPart1 (fun v => v.1 * v.1) (fun _ => 0) hade).2
      refine h1 1 (fun v => v.1) one_ne_zero'
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        (fun v => (one_mul _).symm)
        ⟨fun _ => 0, fun v => (mul_zero _).symm⟩
  · -- Part (4): Positive nonlinear recognition via completing the square
    have hQuad : ∀ (t : K) (v : K × K × K),
        (-(t * v.2.1 * (t * v.2.1)), (0 : K), (0 : K)) =
        ((t * t) * (-(v.2.1 * v.2.1)), (t * t) * 0, (t * t) * 0) := by
      intro t v
      rw [mul_zero, mul_neg]
      congr 2
      rw [mul_assoc t v.2.1 (t * v.2.1), ← mul_assoc v.2.1 t v.2.1,
        mul_comm v.2.1 t, mul_assoc t v.2.1 v.2.1, ← mul_assoc]
    have hPolar : ∀ (v : K × K × K),
        (v.1 + -(v.2.1 * v.2.1)) * (v.1 + -(v.2.1 * v.2.1)) -
          v.1 * v.1 - -(v.2.1 * v.2.1) * -(v.2.1 * v.2.1) =
        -(2 * v.1 * (v.2.1 * v.2.1)) := by
      intro v
      let x := v.1
      let y2 := v.2.1 * v.2.1
      change (x + -y2) * (x + -y2) - x * x - -y2 * -y2 = -(2 * x * y2)
      rw [sq_sub_eq x y2, ← mul_assoc 2 x y2, add_comm (x * x) (y2 * y2),
        add_assoc (y2 * y2) (x * x), add_comm (x * x) (-(2 * x * y2)), ← add_assoc (y2 * y2),
        add_sub_cancel_right, neg_mul_neg, add_comm (y2 * y2), add_sub_cancel_right]
    constructor
    · refine ⟨fun v => v, fun v => v, fun v => (-(v.2.1 * v.2.1), 0, 0), 1, fun _ => 0,
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
        fun _ => rfl, fun _ => rfl, hQuad, one_ne_zero',
        ⟨fun _ _ => (add_zero 0).symm, fun _ _ => (mul_zero _).symm⟩,
        fun v => (one_mul _).symm, fun v => ?_⟩
      dsimp only
      rw [hPolar v, one_mul, zero_mul, add_zero, ← add_assoc, ← add_assoc,
        neg_add_cancel, zero_add]
    · refine ⟨fun v => v, fun v => v, fun v => (-(v.2.1 * v.2.1), 0, 0), 1, fun _ => 0,
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
        fun _ => rfl, fun _ => rfl, hQuad, one_ne_zero',
        ⟨fun _ _ => (add_zero 0).symm, fun _ _ => (mul_zero _).symm⟩,
        fun v => (one_mul _).symm, fun v => ?_⟩
      dsimp only
      rw [hPolar v, one_mul, zero_mul, add_zero, ← add_assoc, neg_add_cancel, zero_add]

