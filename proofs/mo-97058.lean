import OMAStatements.S_mo_97058

/-!
# Proof of MathOverflow 97058: Fixed Point Sets in Equivariant Crepant Resolutions

Constructive, zero-axiom proof for MathOverflow 97058.
-/

namespace OMA.S_mo_97058

/-! ### Section 1: Concrete field witness F_3 (non-vacuity) -/

private def f3Inv : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

private def F3 : KField where
  α := Fin 3
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv := f3Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  one_ne_zero := by decide

private theorem f3_hasNonTrivialUnit : HasNonTrivialUnit F3 :=
  ⟨⟨2, by decide⟩, ⟨(fun h => by cases h), (fun h => by cases h)⟩⟩

/-! ### Section 2: Elementary constructive field arithmetic -/

private theorem k_add_zero (K : KField) (a : K.α) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem k_add_right_neg (K : KField) (a : K.α) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem k_add_left_cancel (K : KField) {a b c : K.α}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem k_neg_zero (K : KField) : K.neg K.zero = K.zero := by
  have h : K.add K.zero (K.neg K.zero) = K.add K.zero K.zero := by
    rw [k_add_right_neg, K.zero_add]
  exact k_add_left_cancel K h

private theorem k_mul_zero (K : KField) (a : K.α) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, k_add_zero]
  exact k_add_left_cancel K h

private theorem k_zero_mul (K : KField) (a : K.α) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

private theorem k_mul_one (K : KField) (a : K.α) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem k_right_distrib (K : KField) (a b c : K.α) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem k_mul_neg (K : KField) (a b : K.α) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul a (K.neg b)) = K.add (K.mul a b) (K.neg (K.mul a b)) := by
    rw [← K.left_distrib, k_add_right_neg, k_mul_zero, k_add_right_neg]
  exact k_add_left_cancel K h

private theorem k_inv_mul_cancel (K : KField) {a : K.α} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem k_mul_ne_zero (K : KField) {a b : K.α} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  intro h
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, k_inv_mul_cancel K ha, K.one_mul, k_mul_zero] at h1
  exact hb h1

private theorem k_inv_ne_zero (K : KField) {a : K.α} (ha : a ≠ K.zero) :
    K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv_cancel a ha
  rw [h, k_mul_zero] at h1
  exact K.one_ne_zero h1.symm

private theorem k_mul_right_cancel (K : KField) {a b c : K.α} (hc : c ≠ K.zero)
    (h : K.mul a c = K.mul b c) : a = b := by
  have h1 := congrArg (fun x => K.mul x (K.inv c)) h
  rw [K.mul_assoc, K.mul_assoc, K.mul_inv_cancel c hc, k_mul_one, k_mul_one] at h1
  exact h1

private theorem k_eq_zero_of_mul_eq_self (K : KField) {lam a : K.α}
    (hne : lam ≠ K.one) (h : K.mul lam a = a) : a = K.zero := by
  have hdiff_ne : ksub K lam K.one ≠ K.zero := by
    intro h0
    have h1 := congrArg (fun x => K.add x K.one) h0
    simp only [ksub] at h1
    rw [K.add_assoc, K.add_left_neg, k_add_zero, K.zero_add] at h1
    exact hne h1
  have hprod : K.mul (ksub K lam K.one) a = K.zero := by
    simp only [ksub]
    rw [k_right_distrib, h, K.mul_comm (K.neg K.one) a, k_mul_neg, k_mul_one, k_add_right_neg]
  have h2 := congrArg (K.mul (K.inv (ksub K lam K.one))) hprod
  rw [← K.mul_assoc, k_inv_mul_cancel K hdiff_ne, K.one_mul, k_mul_zero] at h2
  exact h2

private theorem k_eq_one_of_mul_self_right (K : KField) {c a : K.α}
    (ha : a ≠ K.zero) (h : a = K.mul c a) : c = K.one := by
  have h1 : K.mul c a = K.mul K.one a := by
    rw [K.one_mul, ← h]
  exact k_mul_right_cancel K ha h1

/-! ### Section 3: Atiyah flop crepantness, smooth preimages, and fixed loci -/

private theorem flopTransitionJacDet_eq_neg_one (K : KField) (a b c : K.α) (hc : c ≠ K.zero) :
    flopTransitionJacDet K a b c = K.neg K.one := by
  simp only [flopTransitionJacDet, det3x3, ksub, k_mul_zero, k_zero_mul,
             k_neg_zero, k_add_zero, K.zero_add]
  rw [k_mul_neg, k_mul_neg, ← K.mul_assoc, K.mul_inv_cancel (K.mul c c) (k_mul_ne_zero K hc hc)]

private theorem projEq_refl (K : KField) (u v : K.α) : ProjEq K u v u v :=
  ⟨K.one, K.one_ne_zero, (K.one_mul u).symm, (K.one_mul v).symm⟩

private theorem y1_unique_over_smooth (K : KField) (p : ConifoldPt K) (hs : isSmoothPt K p) :
    ∃ q1 : Y1Pt K, q1.pt = p ∧ ∀ q1' : Y1Pt K, q1'.pt = p → Y1Eq K q1 q1' := by
  have h_xz : p.x ≠ K.zero ∨ p.z ≠ K.zero →
      ∃ q1 : Y1Pt K, q1.pt = p ∧ ∀ q1' : Y1Pt K, q1'.pt = p → Y1Eq K q1 q1' := by
    intro hxz
    let q1 : Y1Pt K := {
      pt := p
      u := p.x
      v := p.z
      uv_ne := hxz
      eq1 := K.mul_comm p.x p.z
      eq2 := by rw [K.mul_comm p.w p.z, ← p.eq_cone, K.mul_comm p.x p.y]
    }
    refine ⟨q1, rfl, fun q1' hpt => ⟨hpt.symm, ?_⟩⟩
    have heq1' : K.mul p.x q1'.v = K.mul p.z q1'.u := by
      have h := q1'.eq1; rw [hpt] at h; exact h
    cases hxz with
    | inl hx =>
      let c := K.mul q1'.u (K.inv p.x)
      have hu : q1'.u = K.mul c p.x := by
        show q1'.u = K.mul (K.mul q1'.u (K.inv p.x)) p.x
        rw [K.mul_assoc, k_inv_mul_cancel K hx, k_mul_one]
      have hv : q1'.v = K.mul c p.z := by
        apply k_mul_right_cancel K hx
        rw [K.mul_comm q1'.v p.x, heq1', hu]
        rw [K.mul_comm p.z (K.mul c p.x), K.mul_assoc, K.mul_comm p.x p.z, ← K.mul_assoc]
      have hc : c ≠ K.zero := by
        intro hc0
        rw [hc0, k_zero_mul] at hu hv
        cases q1'.uv_ne with
        | inl h => exact h hu
        | inr h => exact h hv
      exact ⟨c, hc, hu, hv⟩
    | inr hz =>
      let c := K.mul q1'.v (K.inv p.z)
      have hv : q1'.v = K.mul c p.z := by
        show q1'.v = K.mul (K.mul q1'.v (K.inv p.z)) p.z
        rw [K.mul_assoc, k_inv_mul_cancel K hz, k_mul_one]
      have hu : q1'.u = K.mul c p.x := by
        apply k_mul_right_cancel K hz
        rw [K.mul_comm q1'.u p.z, ← heq1', hv]
        rw [K.mul_comm p.x (K.mul c p.z), K.mul_assoc, K.mul_comm p.z p.x, ← K.mul_assoc]
      have hc : c ≠ K.zero := by
        intro hc0
        rw [hc0, k_zero_mul] at hu hv
        cases q1'.uv_ne with
        | inl h => exact h hu
        | inr h => exact h hv
      exact ⟨c, hc, hu, hv⟩
  have h_wy : p.w ≠ K.zero ∨ p.y ≠ K.zero →
      ∃ q1 : Y1Pt K, q1.pt = p ∧ ∀ q1' : Y1Pt K, q1'.pt = p → Y1Eq K q1 q1' := by
    intro hwy
    let q1 : Y1Pt K := {
      pt := p
      u := p.w
      v := p.y
      uv_ne := hwy
      eq1 := p.eq_cone
      eq2 := K.mul_comm p.w p.y
    }
    refine ⟨q1, rfl, fun q1' hpt => ⟨hpt.symm, ?_⟩⟩
    have heq2' : K.mul p.w q1'.v = K.mul p.y q1'.u := by
      have h := q1'.eq2; rw [hpt] at h; exact h
    cases hwy with
    | inl hw =>
      let c := K.mul q1'.u (K.inv p.w)
      have hu : q1'.u = K.mul c p.w := by
        show q1'.u = K.mul (K.mul q1'.u (K.inv p.w)) p.w
        rw [K.mul_assoc, k_inv_mul_cancel K hw, k_mul_one]
      have hv : q1'.v = K.mul c p.y := by
        apply k_mul_right_cancel K hw
        rw [K.mul_comm q1'.v p.w, heq2', hu]
        rw [K.mul_comm p.y (K.mul c p.w), K.mul_assoc, K.mul_comm p.w p.y, ← K.mul_assoc]
      have hc : c ≠ K.zero := by
        intro hc0
        rw [hc0, k_zero_mul] at hu hv
        cases q1'.uv_ne with
        | inl h => exact h hu
        | inr h => exact h hv
      exact ⟨c, hc, hu, hv⟩
    | inr hy =>
      let c := K.mul q1'.v (K.inv p.y)
      have hv : q1'.v = K.mul c p.y := by
        show q1'.v = K.mul (K.mul q1'.v (K.inv p.y)) p.y
        rw [K.mul_assoc, k_inv_mul_cancel K hy, k_mul_one]
      have hu : q1'.u = K.mul c p.w := by
        apply k_mul_right_cancel K hy
        rw [K.mul_comm q1'.u p.y, ← heq2', hv]
        rw [K.mul_comm p.w (K.mul c p.y), K.mul_assoc, K.mul_comm p.y p.w, ← K.mul_assoc]
      have hc : c ≠ K.zero := by
        intro hc0
        rw [hc0, k_zero_mul] at hu hv
        cases q1'.uv_ne with
        | inl h => exact h hu
        | inr h => exact h hv
      exact ⟨c, hc, hu, hv⟩
  rcases hs with hx | hy | hz | hw
  · exact h_xz (Or.inl hx)
  · exact h_wy (Or.inr hy)
  · exact h_xz (Or.inr hz)
  · exact h_wy (Or.inl hw)

private theorem y2_unique_over_smooth (K : KField) (p : ConifoldPt K) (hs : isSmoothPt K p) :
    ∃ q2 : Y2Pt K, q2.pt = p ∧ ∀ q2' : Y2Pt K, q2'.pt = p → Y2Eq K q2 q2' := by
  have h_xw : p.x ≠ K.zero ∨ p.w ≠ K.zero →
      ∃ q2 : Y2Pt K, q2.pt = p ∧ ∀ q2' : Y2Pt K, q2'.pt = p → Y2Eq K q2 q2' := by
    intro hxw
    let q2 : Y2Pt K := {
      pt := p
      s := p.x
      t := p.w
      st_ne := hxw
      eq1 := K.mul_comm p.x p.w
      eq2 := by rw [← p.eq_cone, K.mul_comm p.x p.y]
    }
    refine ⟨q2, rfl, fun q2' hpt => ⟨hpt.symm, ?_⟩⟩
    have heq1' : K.mul p.x q2'.t = K.mul p.w q2'.s := by
      have h := q2'.eq1; rw [hpt] at h; exact h
    cases hxw with
    | inl hx =>
      let c := K.mul q2'.s (K.inv p.x)
      have hs' : q2'.s = K.mul c p.x := by
        show q2'.s = K.mul (K.mul q2'.s (K.inv p.x)) p.x
        rw [K.mul_assoc, k_inv_mul_cancel K hx, k_mul_one]
      have ht' : q2'.t = K.mul c p.w := by
        apply k_mul_right_cancel K hx
        rw [K.mul_comm q2'.t p.x, heq1', hs']
        rw [K.mul_comm p.w (K.mul c p.x), K.mul_assoc, K.mul_comm p.x p.w, ← K.mul_assoc]
      have hc : c ≠ K.zero := by
        intro hc0
        rw [hc0, k_zero_mul] at hs' ht'
        cases q2'.st_ne with
        | inl h => exact h hs'
        | inr h => exact h ht'
      exact ⟨c, hc, hs', ht'⟩
    | inr hw =>
      let c := K.mul q2'.t (K.inv p.w)
      have ht' : q2'.t = K.mul c p.w := by
        show q2'.t = K.mul (K.mul q2'.t (K.inv p.w)) p.w
        rw [K.mul_assoc, k_inv_mul_cancel K hw, k_mul_one]
      have hs' : q2'.s = K.mul c p.x := by
        apply k_mul_right_cancel K hw
        rw [K.mul_comm q2'.s p.w, ← heq1', ht']
        rw [K.mul_comm p.x (K.mul c p.w), K.mul_assoc, K.mul_comm p.w p.x, ← K.mul_assoc]
      have hc : c ≠ K.zero := by
        intro hc0
        rw [hc0, k_zero_mul] at hs' ht'
        cases q2'.st_ne with
        | inl h => exact h hs'
        | inr h => exact h ht'
      exact ⟨c, hc, hs', ht'⟩
  have h_zy : p.z ≠ K.zero ∨ p.y ≠ K.zero →
      ∃ q2 : Y2Pt K, q2.pt = p ∧ ∀ q2' : Y2Pt K, q2'.pt = p → Y2Eq K q2 q2' := by
    intro hzy
    let q2 : Y2Pt K := {
      pt := p
      s := p.z
      t := p.y
      st_ne := hzy
      eq1 := by rw [p.eq_cone, K.mul_comm p.z p.w]
      eq2 := K.mul_comm p.z p.y
    }
    refine ⟨q2, rfl, fun q2' hpt => ⟨hpt.symm, ?_⟩⟩
    have heq2' : K.mul p.z q2'.t = K.mul p.y q2'.s := by
      have h := q2'.eq2; rw [hpt] at h; exact h
    cases hzy with
    | inl hz =>
      let c := K.mul q2'.s (K.inv p.z)
      have hs' : q2'.s = K.mul c p.z := by
        show q2'.s = K.mul (K.mul q2'.s (K.inv p.z)) p.z
        rw [K.mul_assoc, k_inv_mul_cancel K hz, k_mul_one]
      have ht' : q2'.t = K.mul c p.y := by
        apply k_mul_right_cancel K hz
        rw [K.mul_comm q2'.t p.z, heq2', hs']
        rw [K.mul_comm p.y (K.mul c p.z), K.mul_assoc, K.mul_comm p.z p.y, ← K.mul_assoc]
      have hc : c ≠ K.zero := by
        intro hc0
        rw [hc0, k_zero_mul] at hs' ht'
        cases q2'.st_ne with
        | inl h => exact h hs'
        | inr h => exact h ht'
      exact ⟨c, hc, hs', ht'⟩
    | inr hy =>
      let c := K.mul q2'.t (K.inv p.y)
      have ht' : q2'.t = K.mul c p.y := by
        show q2'.t = K.mul (K.mul q2'.t (K.inv p.y)) p.y
        rw [K.mul_assoc, k_inv_mul_cancel K hy, k_mul_one]
      have hs' : q2'.s = K.mul c p.z := by
        apply k_mul_right_cancel K hy
        rw [K.mul_comm q2'.s p.y, ← heq2', ht']
        rw [K.mul_comm p.z (K.mul c p.y), K.mul_assoc, K.mul_comm p.y p.z, ← K.mul_assoc]
      have hc : c ≠ K.zero := by
        intro hc0
        rw [hc0, k_zero_mul] at hs' ht'
        cases q2'.st_ne with
        | inl h => exact h hs'
        | inr h => exact h ht'
      exact ⟨c, hc, hs', ht'⟩
  rcases hs with hx | hy | hz | hw
  · exact h_xw (Or.inl hx)
  · exact h_zy (Or.inr hy)
  · exact h_zy (Or.inl hz)
  · exact h_xw (Or.inr hw)

private theorem conifoldPt_ext {K : KField} {p1 p2 : ConifoldPt K}
    (hx : p1.x = p2.x) (hy : p1.y = p2.y) (hz : p1.z = p2.z) (hw : p1.w = p2.w) :
    p1 = p2 := by
  cases p1; cases p2
  simp only at hx hy hz hw
  subst hx; subst hy; subst hz; subst hw
  rfl

private theorem isFixedY1_iff (K : KField) (hu : HasNonTrivialUnit K) (q : Y1Pt K) :
    isFixedY1 K q ↔ q.pt.x = K.zero ∧ q.pt.z = K.zero := by
  constructor
  · intro hfix
    rcases hu with ⟨lam, hlam0, hlam1⟩
    have hpt := (hfix lam hlam0).1
    have hx : K.mul lam q.pt.x = q.pt.x := congrArg ConifoldPt.x hpt
    have hz : K.mul lam q.pt.z = q.pt.z := congrArg ConifoldPt.z hpt
    exact ⟨k_eq_zero_of_mul_eq_self K hlam1 hx, k_eq_zero_of_mul_eq_self K hlam1 hz⟩
  · rintro ⟨hx, hz⟩ lam _
    refine ⟨?_, projEq_refl K q.u q.v⟩
    apply conifoldPt_ext
    · change K.mul lam q.pt.x = q.pt.x; rw [hx, k_mul_zero]
    · rfl
    · change K.mul lam q.pt.z = q.pt.z; rw [hz, k_mul_zero]
    · rfl

private def projOriginY1 (K : KField) (q : Y1Pt K) : Y1Pt K where
  pt := conifoldOrigin K
  u := q.u
  v := q.v
  uv_ne := q.uv_ne
  eq1 := by
    change K.mul K.zero q.v = K.mul K.zero q.u
    rw [k_zero_mul, k_zero_mul]
  eq2 := by
    change K.mul K.zero q.v = K.mul K.zero q.u
    rw [k_zero_mul, k_zero_mul]

private def midPtY1 (K : KField) : Y1Pt K where
  pt := conifoldOrigin K
  u := K.one
  v := K.one
  uv_ne := Or.inl K.one_ne_zero
  eq1 := rfl
  eq2 := rfl

private theorem f1_connected (K : KField) (χ : Y1Pt K → Bool) (hloc : IsLocallyConstF1 K χ)
    (q1 q2 : Y1Pt K) (hf1 : isFixedY1 K q1) (hf2 : isFixedY1 K q2) :
    χ q1 = χ q2 := by
  rcases hloc with ⟨_, hrad, hchartU, hchartV⟩
  have htoMid : ∀ q : Y1Pt K, isFixedY1 K q → χ q = χ (midPtY1 K) := by
    intro q hf
    have h1 : χ q = χ (projOriginY1 K q) :=
      hrad q hf (projOriginY1 K q) rfl (projEq_refl K q.u q.v)
    rw [h1]
    cases q.uv_ne with
    | inl hu => exact hchartU (projOriginY1 K q) (midPtY1 K) rfl rfl hu K.one_ne_zero
    | inr hv => exact hchartV (projOriginY1 K q) (midPtY1 K) rfl rfl hv K.one_ne_zero
  rw [htoMid q1 hf1, htoMid q2 hf2]

private theorem isFixedY2_iff (K : KField) (hu : HasNonTrivialUnit K) (q : Y2Pt K) :
    isFixedY2 K q ↔ isF2Comp0 K q ∨ isF2Comp1 K q := by
  constructor
  · intro hfix
    rcases hu with ⟨lam, hlam0, hlam1⟩
    have hstep := hfix lam hlam0
    have hx : q.pt.x = K.zero :=
      k_eq_zero_of_mul_eq_self K hlam1 (congrArg ConifoldPt.x hstep.1)
    have hz : q.pt.z = K.zero :=
      k_eq_zero_of_mul_eq_self K hlam1 (congrArg ConifoldPt.z hstep.1)
    rcases hstep.2 with ⟨c, hc0, hs_eq, ht_eq⟩
    cases q.st_ne with
    | inl hs =>
      have hclam : K.mul c lam = K.one := by
        have h1 : q.s = K.mul (K.mul c lam) q.s := by
          rw [K.mul_assoc]; exact hs_eq
        exact k_eq_one_of_mul_self_right K hs h1
      have hc_ne_one : c ≠ K.one := by
        intro hc1
        rw [hc1, K.one_mul] at hclam
        exact hlam1 hclam
      have ht0 : q.t = K.zero :=
        k_eq_zero_of_mul_eq_self K hc_ne_one ht_eq.symm
      have hw0 : q.pt.w = K.zero := by
        have h1 := q.eq1
        rw [ht0, k_mul_zero] at h1
        have h2 : K.mul q.pt.w q.s = K.mul K.zero q.s := by
          rw [k_zero_mul]; exact h1.symm
        exact k_mul_right_cancel K hs h2
      have hy0 : q.pt.y = K.zero := by
        have h1 := q.eq2
        rw [ht0, k_mul_zero] at h1
        have h2 : K.mul q.pt.y q.s = K.mul K.zero q.s := by
          rw [k_zero_mul]; exact h1.symm
        exact k_mul_right_cancel K hs h2
      left
      exact ⟨conifoldPt_ext hx hy0 hz hw0, ht0⟩
    | inr ht =>
      have hc1 : c = K.one := k_eq_one_of_mul_self_right K ht ht_eq
      rw [hc1, K.one_mul] at hs_eq
      have hs0 : q.s = K.zero := k_eq_zero_of_mul_eq_self K hlam1 hs_eq.symm
      right
      exact ⟨hx, hz, hs0⟩
  · intro hcases lam hlam0
    cases hcases with
    | inl h0 =>
      rcases h0 with ⟨hpt0, ht0⟩
      refine ⟨?_, K.inv lam, k_inv_ne_zero K hlam0, ?_, ?_⟩
      · apply conifoldPt_ext
        · change K.mul lam q.pt.x = q.pt.x
          have hx : q.pt.x = K.zero := congrArg ConifoldPt.x hpt0
          rw [hx, k_mul_zero]
        · rfl
        · change K.mul lam q.pt.z = q.pt.z
          have hz : q.pt.z = K.zero := congrArg ConifoldPt.z hpt0
          rw [hz, k_mul_zero]
        · rfl
      · change q.s = K.mul (K.inv lam) (K.mul lam q.s)
        rw [← K.mul_assoc, k_inv_mul_cancel K hlam0, K.one_mul]
      · change q.t = K.mul (K.inv lam) q.t
        rw [ht0, k_mul_zero]
    | inr h1 =>
      rcases h1 with ⟨hx, hz, hs0⟩
      refine ⟨?_, K.one, K.one_ne_zero, ?_, ?_⟩
      · apply conifoldPt_ext
        · change K.mul lam q.pt.x = q.pt.x; rw [hx, k_mul_zero]
        · rfl
        · change K.mul lam q.pt.z = q.pt.z; rw [hz, k_mul_zero]
        · rfl
      · change q.s = K.mul K.one (K.mul lam q.s)
        rw [hs0, k_mul_zero, k_mul_zero]
      · change q.t = K.mul K.one q.t
        rw [K.one_mul]

private theorem f2_comps_disjoint (K : KField) (q : Y2Pt K) :
    ¬ (isF2Comp0 K q ∧ isF2Comp1 K q) := by
  rintro ⟨⟨_, ht0⟩, ⟨_, _, hs0⟩⟩
  cases q.st_ne with
  | inl hs => exact hs hs0
  | inr ht => exact ht ht0

private def f2IsolatedPt (K : KField) : Y2Pt K where
  pt := conifoldOrigin K
  s := K.one
  t := K.zero
  st_ne := Or.inl K.one_ne_zero
  eq1 := by change K.mul K.zero K.zero = K.mul K.zero K.one; rw [k_zero_mul, k_zero_mul]
  eq2 := by change K.mul K.zero K.zero = K.mul K.zero K.one; rw [k_zero_mul, k_zero_mul]

private theorem f2_comp0_unique (K : KField) :
    ∃ q0 : Y2Pt K, isF2Comp0 K q0 ∧ ∀ q' : Y2Pt K, isF2Comp0 K q' → Y2Eq K q0 q' := by
  refine ⟨f2IsolatedPt K, ⟨rfl, rfl⟩, fun q' hq' => ?_⟩
  rcases hq' with ⟨hpt', ht'⟩
  have hs' : q'.s ≠ K.zero := by
    cases q'.st_ne with
    | inl hs => exact hs
    | inr ht => exact absurd ht' ht
  refine ⟨hpt'.symm, q'.s, hs', ?_, ?_⟩
  · change q'.s = K.mul q'.s K.one; rw [k_mul_one]
  · change q'.t = K.mul q'.s K.zero; rw [ht', k_mul_zero]

private theorem f2_comp1_plane (K : KField) (y w : K.α) :
    ∃ q1 : Y2Pt K, isF2Comp1 K q1 ∧ q1.pt.y = y ∧ q1.pt.w = w := by
  let p : ConifoldPt K := {
    x := K.zero
    y := y
    z := K.zero
    w := w
    eq_cone := by rw [k_zero_mul, k_zero_mul]
  }
  let q1 : Y2Pt K := {
    pt := p
    s := K.zero
    t := K.one
    st_ne := Or.inr K.one_ne_zero
    eq1 := by change K.mul K.zero K.one = K.mul w K.zero; rw [k_zero_mul, k_mul_zero]
    eq2 := by change K.mul K.zero K.one = K.mul y K.zero; rw [k_zero_mul, k_mul_zero]
  }
  exact ⟨q1, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem f2_comps_invariant (K : KField) (q1 q2 : Y2Pt K) (heq : Y2Eq K q1 q2) :
    (isF2Comp0 K q1 ↔ isF2Comp0 K q2) ∧ (isF2Comp1 K q1 ↔ isF2Comp1 K q2) := by
  rcases heq with ⟨hpt, c, hc0, hs_eq, ht_eq⟩
  have hmul_zero_iff : ∀ a : K.α, K.mul c a = K.zero ↔ a = K.zero := by
    intro a
    constructor
    · intro h
      have h1 := congrArg (K.mul (K.inv c)) h
      rw [← K.mul_assoc, k_inv_mul_cancel K hc0, K.one_mul, k_mul_zero] at h1
      exact h1
    · intro h; rw [h, k_mul_zero]
  constructor
  · constructor
    · rintro ⟨h1, ht1⟩; exact ⟨hpt ▸ h1, by rw [ht_eq, ht1, k_mul_zero]⟩
    · rintro ⟨h2, ht2⟩; exact ⟨hpt.symm ▸ h2, (hmul_zero_iff q1.t).mp (ht_eq ▸ ht2)⟩
  · constructor
    · rintro ⟨hx, hz, hs1⟩
      exact ⟨hpt ▸ hx, hpt ▸ hz, by rw [hs_eq, hs1, k_mul_zero]⟩
    · rintro ⟨hx, hz, hs2⟩
      exact ⟨hpt.symm ▸ hx, hpt.symm ▸ hz, (hmul_zero_iff q1.s).mp (hs_eq ▸ hs2)⟩

/-! ### Section 4: Polynomial and Bialynicki-Birula theorems -/

private theorem polyEvalNegOne_zero_of_all_zero :
    ∀ p : Poly, (∀ k : Nat, polyCoeff p k = 0) → polyEvalNegOne p = 0
  | [], _ => rfl
  | a :: p, h => by
    have ha : a = 0 := h 0
    have hp : polyEvalNegOne p = 0 :=
      polyEvalNegOne_zero_of_all_zero p (fun k => h (k + 1))
    simp only [polyEvalNegOne, ha, hp]
    rfl

private theorem polyEvalNegOne_eq_of_polyEq :
    ∀ p q : Poly, polyEq p q → polyEvalNegOne p = polyEvalNegOne q
  | [], q, h =>
    (polyEvalNegOne_zero_of_all_zero q (fun k => (h k).symm)).symm
  | p, [], h =>
    polyEvalNegOne_zero_of_all_zero p (fun k => h k)
  | a :: p, b :: q, h => by
    have hab : a = b := h 0
    have hpq : polyEvalNegOne p = polyEvalNegOne q :=
      polyEvalNegOne_eq_of_polyEq p q (fun k => h (k + 1))
    simp only [polyEvalNegOne, hab, hpq]

private theorem polyEvalNegOne_add :
    ∀ p q : Poly, polyEvalNegOne (polyAdd p q) = polyEvalNegOne p + polyEvalNegOne q
  | [], q => by simp [polyAdd, polyEvalNegOne]
  | a :: p, [] => by simp [polyAdd, polyEvalNegOne]
  | a :: p, b :: q => by
    simp only [polyAdd, polyEvalNegOne]
    rw [polyEvalNegOne_add p q]
    omega

private theorem polyEvalNegOne_shift_even :
    ∀ (d : Nat) (p : Poly), polyEvalNegOne (polyShift (2 * d) p) = polyEvalNegOne p
  | 0, p => rfl
  | d + 1, p => by
    have hstep : 2 * (d + 1) = (2 * d) + 1 + 1 := by omega
    rw [hstep]
    simp only [polyShift, polyEvalNegOne]
    rw [polyEvalNegOne_shift_even d p]
    omega

private theorem polyEvalNegOne_bbPoincare :
    ∀ D : List BBComponent, polyEvalNegOne (bbPoincare D) = fixedEuler D
  | [] => rfl
  | c :: cs => by
    simp only [bbPoincare, fixedEuler, fixedBetti]
    rw [polyEvalNegOne_add, polyEvalNegOne_add, polyEvalNegOne_shift_even,
        polyEvalNegOne_bbPoincare cs]
    rfl

private theorem polyCoeff_add :
    ∀ (p q : Poly) (k : Nat), polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k
  | [], q, k => by simp [polyAdd, polyCoeff]
  | a :: p, [], k => by simp [polyAdd, polyCoeff]
  | a :: p, b :: q, 0 => rfl
  | a :: p, b :: q, k + 1 => polyCoeff_add p q k

private theorem fixedBetti_isolated :
    ∀ D : List BBComponent, AllIsolated D →
      polyCoeff (fixedBetti D) 0 = (D.length : Int) ∧
      ∀ k : Nat, polyCoeff (fixedBetti D) (k + 1) = 0
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | c :: cs, hiso => by
    have hc : c.betti = [1] := hiso c (List.Mem.head cs)
    have hcs : AllIsolated cs := fun x hx => hiso x (List.Mem.tail c hx)
    rcases fixedBetti_isolated cs hcs with ⟨h0, hsucc⟩
    constructor
    · simp only [fixedBetti, List.length]
      rw [polyCoeff_add, hc]
      simp only [polyCoeff]
      rw [h0]
      omega
    · intro k
      simp only [fixedBetti]
      rw [polyCoeff_add, hc]
      simp only [polyCoeff]
      rw [hsucc k]
      rfl

private theorem fixedEuler_isolated :
    ∀ D : List BBComponent, AllIsolated D → fixedEuler D = (D.length : Int)
  | [], _ => rfl
  | c :: cs, hiso => by
    have hc : c.betti = [1] := hiso c (List.Mem.head cs)
    have hcs : AllIsolated cs := fun x hx => hiso x (List.Mem.tail c hx)
    simp only [fixedEuler, fixedBetti, List.length]
    rw [polyEvalNegOne_add, hc]
    have htail : polyEvalNegOne (fixedBetti cs) = (cs.length : Int) :=
      fixedEuler_isolated cs hcs
    rw [htail]
    simp only [polyEvalNegOne]
    omega

private theorem bb_flop_comparison :
    polyEq (bbPoincare bbY1) (bbPoincare bbY2) ∧
    fixedEuler bbY1 = fixedEuler bbY2 ∧
    polyCoeff (fixedBetti bbY1) 0 ≠ polyCoeff (fixedBetti bbY2) 0 ∧
    polyCoeff (fixedBetti bbY1) 2 ≠ polyCoeff (fixedBetti bbY2) 2 := by
  refine ⟨fun k => ?_, rfl, by decide, by decide⟩
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k => rfl

private theorem bb_general_theorem (D1 D2 : List BBComponent)
    (heq : polyEq (bbPoincare D1) (bbPoincare D2)) :
    fixedEuler D1 = fixedEuler D2 ∧
    (AllIsolated D1 → AllIsolated D2 →
      D1.length = D2.length ∧ polyEq (fixedBetti D1) (fixedBetti D2)) := by
  have heuler : fixedEuler D1 = fixedEuler D2 := by
    rw [← polyEvalNegOne_bbPoincare D1, ← polyEvalNegOne_bbPoincare D2]
    exact polyEvalNegOne_eq_of_polyEq (bbPoincare D1) (bbPoincare D2) heq
  refine ⟨heuler, fun hiso1 hiso2 => ?_⟩
  have hlen_int : (D1.length : Int) = (D2.length : Int) := by
    rw [← fixedEuler_isolated D1 hiso1, ← fixedEuler_isolated D2 hiso2]
    exact heuler
  have hlen : D1.length = D2.length := Int.ofNat.inj hlen_int
  refine ⟨hlen, fun k => ?_⟩
  rcases fixedBetti_isolated D1 hiso1 with ⟨h1_0, h1_s⟩
  rcases fixedBetti_isolated D2 hiso2 with ⟨h2_0, h2_s⟩
  cases k with
  | zero => rw [h1_0, h2_0, hlen]
  | succ k => rw [h1_s k, h2_s k]

end OMA.S_mo_97058

theorem OMA.solution : type_of% @OMA.S_mo_97058.main :=
  ⟨⟨OMA.S_mo_97058.F3, OMA.S_mo_97058.f3_hasNonTrivialUnit⟩,
   fun K hu =>
     ⟨OMA.S_mo_97058.flopTransitionJacDet_eq_neg_one K,
      fun p hs =>
        ⟨OMA.S_mo_97058.y1_unique_over_smooth K p hs,
         OMA.S_mo_97058.y2_unique_over_smooth K p hs⟩,
      OMA.S_mo_97058.isFixedY1_iff K hu,
      OMA.S_mo_97058.f1_connected K,
      OMA.S_mo_97058.isFixedY2_iff K hu,
      OMA.S_mo_97058.f2_comps_disjoint K,
      OMA.S_mo_97058.f2_comp0_unique K,
      OMA.S_mo_97058.f2_comp1_plane K,
      OMA.S_mo_97058.f2_comps_invariant K⟩,
   OMA.S_mo_97058.bb_flop_comparison,
   OMA.S_mo_97058.bb_general_theorem⟩
