import OMAStatements.S_mo_132502

namespace OMA.P_mo_132502

open OMA.S_mo_132502

/-! ## Basic field arithmetic lemmas -/

private theorem add_zero (K : BaseField) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem add_right_neg (K : BaseField) (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem add_left_cancel (K : BaseField) {a b c : K.carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem add_right_cancel (K : BaseField) {a b c : K.carrier}
    (h : K.add a c = K.add b c) : a = b := by
  rw [K.add_comm a c, K.add_comm b c] at h
  exact add_left_cancel K h

private theorem eq_neg_of_add_eq_zero (K : BaseField) {a b : K.carrier}
    (h : K.add a b = K.zero) : a = K.neg b := by
  apply add_right_cancel K (c := b)
  rw [h, K.add_left_neg]

private theorem neg_zero (K : BaseField) : K.neg K.zero = K.zero :=
  (eq_neg_of_add_eq_zero K (K.zero_add K.zero)).symm

private theorem neg_neg (K : BaseField) (a : K.carrier) : K.neg (K.neg a) = a :=
  (eq_neg_of_add_eq_zero K (add_right_neg K a)).symm

private theorem neg_add (K : BaseField) (a b : K.carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply eq_neg_of_add_eq_zero K
  rw [K.add_assoc (K.neg a) (K.neg b) (K.add a b), K.add_comm a b,
    ← K.add_assoc (K.neg b) b a, K.add_left_neg b, K.zero_add, K.add_left_neg a]

private theorem mul_one (K : BaseField) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem right_distrib (K : BaseField) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem mul_zero (K : BaseField) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, add_zero K]
  exact add_left_cancel K h

private theorem zero_mul (K : BaseField) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero K]

private theorem mul_neg (K : BaseField) (a b : K.carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply eq_neg_of_add_eq_zero K
  rw [← K.left_distrib, K.add_left_neg, mul_zero K]

private theorem neg_mul (K : BaseField) (a b : K.carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, mul_neg K, K.mul_comm]

private theorem neg_mul_neg (K : BaseField) (a b : K.carrier) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [neg_mul K, mul_neg K, neg_neg K]

private theorem inv_mul_cancel (K : BaseField) {a : K.carrier} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem eq_zero_of_mul_eq_zero (K : BaseField) {a b : K.carrier}
    (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, inv_mul_cancel K ha, K.one_mul, mul_zero K] at h1
    exact h1

private theorem mul_ne_zero (K : BaseField) {a b : K.carrier}
    (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro h
  rcases eq_zero_of_mul_eq_zero K h with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem neg_ne_zero (K : BaseField) {a : K.carrier} (ha : a ≠ K.zero) :
    K.neg a ≠ K.zero := by
  intro h
  apply ha
  have := congrArg K.neg h
  rw [neg_neg K, neg_zero K] at this
  exact this

private theorem inv_ne_zero (K : BaseField) {a : K.carrier} (ha : a ≠ K.zero) :
    K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv_cancel a ha
  rw [h, mul_zero K] at h1
  exact K.zero_ne_one h1

private theorem mul_left_cancel (K : BaseField) {c a b : K.carrier}
    (hc : c ≠ K.zero) (h : K.mul c a = K.mul c b) : a = b := by
  have h1 := congrArg (K.mul (K.inv c)) h
  rw [← K.mul_assoc, ← K.mul_assoc, inv_mul_cancel K hc, K.one_mul, K.one_mul] at h1
  exact h1

private theorem mul_right_cancel (K : BaseField) {c a b : K.carrier}
    (hc : c ≠ K.zero) (h : K.mul a c = K.mul b c) : a = b := by
  rw [K.mul_comm a c, K.mul_comm b c] at h
  exact mul_left_cancel K hc h

private theorem sub_eq_zero_iff (K : BaseField) (a b : K.carrier) :
    sub K a b = K.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : K.add a (K.neg b) = K.add b (K.neg b) := by
      simp only [sub] at h
      rw [h, add_right_neg K]
    exact add_right_cancel K h1
  · intro h
    subst h
    exact add_right_neg K a

private theorem sub_zero (K : BaseField) (a : K.carrier) : sub K a K.zero = a := by
  simp only [sub, neg_zero K, add_zero K]

private theorem zero_sub (K : BaseField) (a : K.carrier) : sub K K.zero a = K.neg a := by
  simp only [sub, K.zero_add]

private theorem sub_add_cancel (K : BaseField) (a b : K.carrier) :
    K.add (sub K a b) b = a := by
  simp only [sub, K.add_assoc, K.add_left_neg, add_zero K]

private theorem add_sub_cancel (K : BaseField) (a b : K.carrier) :
    sub K (K.add a b) b = a := by
  simp only [sub, K.add_assoc, add_right_neg K, add_zero K]

private theorem neg_eq_zero_iff (K : BaseField) (a : K.carrier) :
    K.neg a = K.zero ↔ a = K.zero := by
  constructor
  · intro h
    have := congrArg K.neg h
    rw [neg_neg K, neg_zero K] at this
    exact this
  · intro h; subst h; exact neg_zero K

private theorem im_ne_zero (K : BaseField) : K.im ≠ K.zero := by
  intro h
  have h1 := K.im_sq
  rw [h, mul_zero K] at h1
  have h2 := (neg_eq_zero_iff K K.one).mp h1.symm
  exact K.zero_ne_one h2.symm

private theorem two_im_ne_zero (K : BaseField) :
    K.mul (K.add K.one K.one) K.im ≠ K.zero :=
  mul_ne_zero K K.two_ne_zero (im_ne_zero K)

private theorem neg_two_im_ne_zero (K : BaseField) :
    K.neg (K.mul (K.add K.one K.one) K.im) ≠ K.zero :=
  neg_ne_zero K (two_im_ne_zero K)

private theorem two_mul_eq_add (K : BaseField) (a : K.carrier) :
    K.mul (K.add K.one K.one) a = K.add a a := by
  rw [right_distrib K, K.one_mul]

/-- Key algebraic identity: `(w + i C)(w - i C) = w^2 + C^2`. -/
private theorem uv_eq_wsq_add_csq (K : BaseField) (w c : K.carrier) :
    K.mul (K.add w (K.mul K.im c)) (sub K w (K.mul K.im c)) =
      K.add (K.mul w w) (K.mul c c) := by
  simp only [sub]
  rw [right_distrib K, K.left_distrib, K.left_distrib,
    mul_neg K, mul_neg K, K.mul_comm (K.mul K.im c) w]
  have h1 : K.mul (K.mul K.im c) (K.mul K.im c) = K.neg (K.mul c c) := by
    rw [K.mul_assoc K.im c, ← K.mul_assoc c K.im c, K.mul_comm c K.im,
      K.mul_assoc K.im c c, ← K.mul_assoc K.im K.im, K.im_sq, neg_mul K, K.one_mul]
  rw [h1, neg_neg K]
  rw [K.add_assoc, ← K.add_assoc (K.neg (K.mul w (K.mul K.im c))),
    K.add_left_neg, K.zero_add]

/-- Conifold form of `TotalPt`: `(w + i C)(w - i C) = t * B`. -/
private theorem totalPt_conifold (K : BaseField) {X : Type} {B C : X → K.carrier}
    (q : TotalPt K B C) :
    K.mul (K.add q.w (K.mul K.im (C q.base))) (sub K q.w (K.mul K.im (C q.base))) =
      K.mul q.t (B q.base) := by
  rw [uv_eq_wsq_add_csq K, q.eq_cover, sub_add_cancel K]

/-- Difference `u - v = 2 i C`. -/
private theorem u_sub_v (K : BaseField) (w c : K.carrier) :
    sub K (K.add w (K.mul K.im c)) (sub K w (K.mul K.im c)) =
      K.mul (K.mul (K.add K.one K.one) K.im) c := by
  simp only [sub, neg_add K, neg_neg K]
  rw [K.add_comm w (K.mul K.im c), K.add_assoc (K.mul K.im c) w,
    ← K.add_assoc w (K.neg w), add_right_neg K, K.zero_add,
    ← two_mul_eq_add K, ← K.mul_assoc]

/-! ## Projective line `Proj1 K = Quot (ProjEq K)` lemmas -/

private theorem projEq_refl (K : BaseField) (a : HomPair K) : ProjEq K a a := by
  simp only [ProjEq, K.mul_comm]

private theorem projEq_symm (K : BaseField) {a b : HomPair K} (h : ProjEq K a b) :
    ProjEq K b a := by
  simp only [ProjEq] at h ⊢
  rw [K.mul_comm b.s0 a.s1, K.mul_comm b.s1 a.s0, h]

private theorem projEq_trans (K : BaseField) {a b c : HomPair K}
    (h1 : ProjEq K a b) (h2 : ProjEq K b c) : ProjEq K a c := by
  simp only [ProjEq] at h1 h2 ⊢
  rcases b.nonzero with hb0 | hb1
  · apply mul_right_cancel K hb0
    rw [K.mul_assoc a.s0 c.s1 b.s0, K.mul_comm c.s1 b.s0, h2,
      ← K.mul_assoc a.s0 b.s1 c.s0, h1, K.mul_assoc a.s1 b.s0 c.s0,
      K.mul_comm b.s0 c.s0, ← K.mul_assoc a.s1 c.s0 b.s0]
  · apply mul_right_cancel K hb1
    rw [K.mul_assoc a.s0 c.s1 b.s1, K.mul_comm c.s1 b.s1, ← K.mul_assoc a.s0 b.s1 c.s1,
      h1, K.mul_assoc a.s1 b.s0 c.s1, h2, K.mul_comm b.s1 c.s0,
      ← K.mul_assoc a.s1 c.s0 b.s1]

private theorem quot_mk_eq_iff (K : BaseField) {a b : HomPair K} :
    (Quot.mk (ProjEq K) a : Proj1 K) = Quot.mk (ProjEq K) b ↔ ProjEq K a b := by
  constructor
  · intro h
    have hlift : Quot.lift (ProjEq K a)
        (fun _ _ hxy => propext ⟨fun hax => projEq_trans K hax hxy,
          fun hay => projEq_trans K hay (projEq_symm K hxy)⟩)
        (Quot.mk (ProjEq K) a) := projEq_refl K a
    rw [h] at hlift
    exact hlift
  · exact Quot.sound

private theorem projEq_scale (K : BaseField) {a b : HomPair K} (h : ProjEq K a b) :
    ∃ c : K.carrier, c ≠ K.zero ∧ b.s0 = K.mul c a.s0 ∧ b.s1 = K.mul c a.s1 := by
  simp only [ProjEq] at h
  rcases a.nonzero with ha0 | ha1
  · let c := K.mul b.s0 (K.inv a.s0)
    have hb0 : b.s0 = K.mul c a.s0 := by
      simp only [c, K.mul_assoc, inv_mul_cancel K ha0, mul_one K]
    have hb1 : b.s1 = K.mul c a.s1 := by
      apply mul_left_cancel K ha0
      rw [h, ← K.mul_assoc a.s0 c a.s1, K.mul_comm a.s0 c, ← hb0, K.mul_comm a.s1 b.s0]
    have hc : c ≠ K.zero := by
      intro hcz
      rw [hcz, zero_mul K] at hb0 hb1
      rcases b.nonzero with hb0' | hb1'
      · exact hb0' hb0
      · exact hb1' hb1
    exact ⟨c, hc, hb0, hb1⟩
  · let c := K.mul b.s1 (K.inv a.s1)
    have hb1 : b.s1 = K.mul c a.s1 := by
      simp only [c, K.mul_assoc, inv_mul_cancel K ha1, mul_one K]
    have hb0 : b.s0 = K.mul c a.s0 := by
      apply mul_left_cancel K ha1
      rw [← K.mul_assoc a.s1 c a.s0, K.mul_comm a.s1 c, ← hb1, K.mul_comm b.s1 a.s0, h]
    have hc : c ≠ K.zero := by
      intro hcz
      rw [hcz, zero_mul K] at hb0 hb1
      rcases b.nonzero with hb0' | hb1'
      · exact hb0' hb0
      · exact hb1' hb1
    exact ⟨c, hc, hb0, hb1⟩

private theorem projRel_mk_iff (K : BaseField) (p : HomPair K) (a b : K.carrier) :
    projRel K (Quot.mk (ProjEq K) p) a b ↔ K.mul p.s0 a = K.mul p.s1 b := by
  constructor
  · rintro ⟨q, hq, heq⟩
    rcases projEq_scale K ((quot_mk_eq_iff K).mp hq) with ⟨c, hc, hp0, hp1⟩
    rw [hp0, hp1, K.mul_assoc, K.mul_assoc, heq]
  · intro heq
    exact ⟨p, rfl, heq⟩

private theorem projRel_of_mk (K : BaseField) {r : Proj1 K} {p : HomPair K}
    (hp : Quot.mk (ProjEq K) p = r) {a b : K.carrier}
    (hrel : projRel K r a b) : K.mul p.s0 a = K.mul p.s1 b := by
  rw [← hp] at hrel
  exact (projRel_mk_iff K p a b).mp hrel

private theorem mk_projRel (K : BaseField) {r : Proj1 K} {p : HomPair K}
    (hp : Quot.mk (ProjEq K) p = r) {a b : K.carrier}
    (heq : K.mul p.s0 a = K.mul p.s1 b) : projRel K r a b :=
  ⟨p, hp, heq⟩

private theorem proj1_eq_of_s0_zero (K : BaseField) {r : Proj1 K}
    (h : projRel K r K.one K.zero) :
    r = Quot.mk (ProjEq K) ⟨K.zero, K.one, Or.inr K.zero_ne_one.symm⟩ := by
  rcases h with ⟨p, hp, heq⟩
  rw [← hp]
  apply Quot.sound
  simp only [ProjEq, mul_one K, mul_zero K] at heq ⊢
  exact heq

private def scaleProj1 (K : BaseField) (c : K.carrier) (hc : c ≠ K.zero) :
    Proj1 K → Proj1 K :=
  Quot.lift
    (fun p : HomPair K =>
      Quot.mk (ProjEq K) ⟨p.s0, K.mul c p.s1,
        match p.nonzero with
        | Or.inl h0 => Or.inl h0
        | Or.inr h1 => Or.inr (mul_ne_zero K hc h1)⟩)
    (fun a b hab => by
      apply Quot.sound
      simp only [ProjEq] at hab ⊢
      rw [K.mul_comm c b.s1, ← K.mul_assoc a.s0 b.s1 c, hab,
        K.mul_assoc a.s1 b.s0 c, K.mul_comm b.s0 c, ← K.mul_assoc a.s1 c b.s0,
        K.mul_comm a.s1 c])

private theorem scaleProj1_comp (K : BaseField) {c1 c2 : K.carrier}
    (h1 : c1 ≠ K.zero) (h2 : c2 ≠ K.zero) (r : Proj1 K) :
    scaleProj1 K c1 h1 (scaleProj1 K c2 h2 r) =
      scaleProj1 K (K.mul c1 c2) (mul_ne_zero K h1 h2) r := by
  rcases Quot.exists_rep r with ⟨p, rfl⟩
  apply Quot.sound
  simp only [ProjEq]
  rw [K.mul_assoc c1 c2 p.s1, K.mul_comm p.s0]

private theorem scaleProj1_inv (K : BaseField) {c : K.carrier} (hc : c ≠ K.zero) (r : Proj1 K) :
    scaleProj1 K (K.inv c) (inv_ne_zero K hc) (scaleProj1 K c hc r) = r := by
  rw [scaleProj1_comp K]
  rcases Quot.exists_rep r with ⟨p, rfl⟩
  apply Quot.sound
  simp only [ProjEq, inv_mul_cancel K hc, K.one_mul, K.mul_comm]

private theorem scaleProj1_inv' (K : BaseField) {c : K.carrier} (hc : c ≠ K.zero) (r : Proj1 K) :
    scaleProj1 K c hc (scaleProj1 K (K.inv c) (inv_ne_zero K hc) r) = r := by
  rw [scaleProj1_comp K]
  rcases Quot.exists_rep r with ⟨p, rfl⟩
  apply Quot.sound
  simp only [ProjEq, K.mul_inv_cancel c hc, K.one_mul, K.mul_comm]

private theorem projRel_scaleProj1 (K : BaseField) {c : K.carrier} (hc : c ≠ K.zero)
    (r : Proj1 K) (a b : K.carrier) :
    projRel K (scaleProj1 K c hc r) a b ↔ projRel K r a (K.mul c b) := by
  rcases Quot.exists_rep r with ⟨p, rfl⟩
  simp only [scaleProj1, projRel_mk_iff K]
  rw [K.mul_comm c p.s1, K.mul_assoc p.s1 c b]

/-! ## Ratio extraction on affine charts `U_0 (s0 ≠ 0)` and `U_1 (s1 ≠ 0)` -/

private theorem eq_ndrec_apply {α : Type} {P : α → Prop} {β : Type}
    {x y : α} (h : x = y) (f : P x → β) (hy : P y) :
    (Eq.ndrec (motive := fun z => P z → β) f h) hy = f (h ▸ hy) := by
  cases h; rfl

private theorem s0_ne_zero_of_eq (K : BaseField) {a b : HomPair K}
    (hab : ProjEq K a b) (ha : a.s0 ≠ K.zero) : b.s0 ≠ K.zero := by
  rcases projEq_scale K hab with ⟨c, hc, hb0, _⟩
  rw [hb0]
  exact mul_ne_zero K hc ha

private theorem s1_ne_zero_of_eq (K : BaseField) {a b : HomPair K}
    (hab : ProjEq K a b) (ha : a.s1 ≠ K.zero) : b.s1 ≠ K.zero := by
  rcases projEq_scale K hab with ⟨c, hc, _, hb1⟩
  rw [hb1]
  exact mul_ne_zero K hc ha

private def ratio0 (K : BaseField) :
    (r : Proj1 K) → (∃ p : HomPair K, Quot.mk (ProjEq K) p = r ∧ p.s0 ≠ K.zero) → K.carrier :=
  Quot.rec
    (motive := fun r => (∃ p : HomPair K, Quot.mk (ProjEq K) p = r ∧ p.s0 ≠ K.zero) → K.carrier)
    (fun p _ => K.mul p.s1 (K.inv p.s0))
    (fun a b hab => by
      funext hr
      rcases hr with ⟨q, hq, hq0⟩
      have hb0 : b.s0 ≠ K.zero := s0_ne_zero_of_eq K ((quot_mk_eq_iff K).mp hq) hq0
      have ha0 : a.s0 ≠ K.zero := s0_ne_zero_of_eq K (projEq_symm K hab) hb0
      have hcast := @eq_ndrec_apply (Proj1 K)
        (fun r => ∃ p : HomPair K, Quot.mk (ProjEq K) p = r ∧ p.s0 ≠ K.zero)
        K.carrier (Quot.mk (ProjEq K) a) (Quot.mk (ProjEq K) b) (Quot.sound hab)
        (fun _ => K.mul a.s1 (K.inv a.s0)) ⟨q, hq, hq0⟩
      refine Eq.trans hcast ?_
      apply mul_right_cancel K ha0
      rw [K.mul_assoc a.s1 (K.inv a.s0) a.s0, inv_mul_cancel K ha0, mul_one K]
      apply mul_right_cancel K hb0
      rw [K.mul_assoc b.s1 (K.inv b.s0) a.s0, K.mul_comm (K.inv b.s0) a.s0,
        ← K.mul_assoc b.s1 a.s0 (K.inv b.s0), K.mul_assoc (K.mul b.s1 a.s0) (K.inv b.s0) b.s0,
        inv_mul_cancel K hb0, mul_one K, K.mul_comm b.s1 a.s0]
      exact hab.symm)

private theorem ratio0_mk (K : BaseField) (p : HomPair K)
    (hr : ∃ q : HomPair K, Quot.mk (ProjEq K) q = Quot.mk (ProjEq K) p ∧ q.s0 ≠ K.zero) :
    ratio0 K (Quot.mk (ProjEq K) p) hr = K.mul p.s1 (K.inv p.s0) := rfl

private theorem proj_eq_mk_ratio0 (K : BaseField) (r : Proj1 K)
    (hr : ∃ p : HomPair K, Quot.mk (ProjEq K) p = r ∧ p.s0 ≠ K.zero) :
    r = Quot.mk (ProjEq K) ⟨K.one, ratio0 K r hr, Or.inl K.zero_ne_one.symm⟩ := by
  rcases Quot.exists_rep r with ⟨p, rfl⟩
  rw [ratio0_mk K p hr]
  apply Quot.sound
  rcases hr with ⟨q, hq, hq0⟩
  have hp0 : p.s0 ≠ K.zero := s0_ne_zero_of_eq K ((quot_mk_eq_iff K).mp hq) hq0
  simp only [ProjEq, mul_one K]
  rw [K.mul_comm p.s1 (K.inv p.s0), ← K.mul_assoc, K.mul_inv_cancel p.s0 hp0, K.one_mul]

private def ratio1 (K : BaseField) :
    (r : Proj1 K) → (∃ p : HomPair K, Quot.mk (ProjEq K) p = r ∧ p.s1 ≠ K.zero) → K.carrier :=
  Quot.rec
    (motive := fun r => (∃ p : HomPair K, Quot.mk (ProjEq K) p = r ∧ p.s1 ≠ K.zero) → K.carrier)
    (fun p _ => K.mul p.s0 (K.inv p.s1))
    (fun a b hab => by
      funext hr
      rcases hr with ⟨q, hq, hq1⟩
      have hb1 : b.s1 ≠ K.zero := s1_ne_zero_of_eq K ((quot_mk_eq_iff K).mp hq) hq1
      have ha1 : a.s1 ≠ K.zero := s1_ne_zero_of_eq K (projEq_symm K hab) hb1
      have hcast := @eq_ndrec_apply (Proj1 K)
        (fun r => ∃ p : HomPair K, Quot.mk (ProjEq K) p = r ∧ p.s1 ≠ K.zero)
        K.carrier (Quot.mk (ProjEq K) a) (Quot.mk (ProjEq K) b) (Quot.sound hab)
        (fun _ => K.mul a.s0 (K.inv a.s1)) ⟨q, hq, hq1⟩
      refine Eq.trans hcast ?_
      apply mul_right_cancel K ha1
      rw [K.mul_assoc a.s0 (K.inv a.s1) a.s1, inv_mul_cancel K ha1, mul_one K]
      apply mul_right_cancel K hb1
      rw [K.mul_assoc b.s0 (K.inv b.s1) a.s1, K.mul_comm (K.inv b.s1) a.s1,
        ← K.mul_assoc b.s0 a.s1 (K.inv b.s1), K.mul_assoc (K.mul b.s0 a.s1) (K.inv b.s1) b.s1,
        inv_mul_cancel K hb1, mul_one K, K.mul_comm b.s0 a.s1]
      exact hab)

private theorem ratio1_mk (K : BaseField) (p : HomPair K)
    (hr : ∃ q : HomPair K, Quot.mk (ProjEq K) q = Quot.mk (ProjEq K) p ∧ q.s1 ≠ K.zero) :
    ratio1 K (Quot.mk (ProjEq K) p) hr = K.mul p.s0 (K.inv p.s1) := rfl

private theorem proj_eq_mk_ratio1 (K : BaseField) (r : Proj1 K)
    (hr : ∃ p : HomPair K, Quot.mk (ProjEq K) p = r ∧ p.s1 ≠ K.zero) :
    r = Quot.mk (ProjEq K) ⟨ratio1 K r hr, K.one, Or.inr K.zero_ne_one.symm⟩ := by
  rcases Quot.exists_rep r with ⟨p, rfl⟩
  rw [ratio1_mk K p hr]
  apply Quot.sound
  rcases hr with ⟨q, hq, hq1⟩
  have hp1 : p.s1 ≠ K.zero := s1_ne_zero_of_eq K ((quot_mk_eq_iff K).mp hq) hq1
  simp only [ProjEq, mul_one K]
  rw [K.mul_comm p.s0 (K.inv p.s1), ← K.mul_assoc, K.mul_inv_cancel p.s1 hp1, K.one_mul]

/-! ## Extensionality helpers -/

private theorem totalPt_ext (K : BaseField) {X : Type} {B C : X → K.carrier}
    {q1 q2 : TotalPt K B C} (hb : q1.base = q2.base) (ht : q1.t = q2.t) (hw : q1.w = q2.w) :
    q1 = q2 := by
  cases q1; cases q2; simp only at hb ht hw; subst hb ht hw; rfl

private theorem smallResPt_ext (K : BaseField) {X : Type} {B C : X → K.carrier}
    {r1 r2 : SmallResPt K B C} (hp : r1.pt = r2.pt) (hpr : r1.proj = r2.proj) : r1 = r2 := by
  cases r1; cases r2; simp only at hp hpr; subst hp hpr; rfl

private theorem flopResPt_ext (K : BaseField) {X : Type} {B C : X → K.carrier}
    {r1 r2 : FlopResPt K B C} (hp : r1.pt = r2.pt) (hpr : r1.proj = r2.proj) : r1 = r2 := by
  cases r1; cases r2; simp only at hp hpr; subst hp hpr; rfl

private theorem blowUpPt_ext (K : BaseField) {X : Type} {B C : X → K.carrier}
    {b1 b2 : BlowUpPt K B C} (hb : b1.base = b2.base) (hp : b1.proj = b2.proj) : b1 = b2 := by
  cases b1; cases b2; simp only at hb hp; subst hb hp; rfl

/-! ## Part 1: Jacobian criterion for singularities -/

private theorem part1_jacobian (K : BaseField) (x y t w : K.carrier) :
    (K.neg t = K.zero ∧ K.mul (K.add K.one K.one) y = K.zero ∧
      K.neg x = K.zero ∧ K.mul (K.add K.one K.one) w = K.zero) ↔
    (x = K.zero ∧ y = K.zero ∧ t = K.zero ∧ w = K.zero) := by
  constructor
  · rintro ⟨ht, hy, hx, hw⟩
    refine ⟨(neg_eq_zero_iff K x).mp hx, ?_, (neg_eq_zero_iff K t).mp ht, ?_⟩
    · rcases eq_zero_of_mul_eq_zero K hy with h2 | hy0
      · exact False.elim (K.two_ne_zero h2)
      · exact hy0
    · rcases eq_zero_of_mul_eq_zero K hw with h2 | hw0
      · exact False.elim (K.two_ne_zero h2)
      · exact hw0
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨neg_zero K, mul_zero K _, neg_zero K, mul_zero K _⟩

/-! ## Part 2: Smooth affine charts `U_0 ≃ K^3` and `U_1 ≃ K^3` -/

private theorem part2_smooth_charts (K : BaseField) :
    let B_loc : K.carrier × K.carrier → K.carrier := Prod.fst
    let C_loc : K.carrier × K.carrier → K.carrier := Prod.snd
    (∀ r : SmallResPt K B_loc C_loc,
      (∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s0 ≠ K.zero) ∨
      (∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s1 ≠ K.zero)) ∧
    IsBijection
      { r : SmallResPt K B_loc C_loc //
          ∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s0 ≠ K.zero }
      (K.carrier × K.carrier × K.carrier) ∧
    IsBijection
      { r : SmallResPt K B_loc C_loc //
          ∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s1 ≠ K.zero }
      (K.carrier × K.carrier × K.carrier) := by
  let B_loc : K.carrier × K.carrier → K.carrier := Prod.fst
  let C_loc : K.carrier × K.carrier → K.carrier := Prod.snd
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rcases Quot.exists_rep r.proj with ⟨p, hp⟩
    rcases p.nonzero with h0 | h1
    · exact Or.inl ⟨p, hp, h0⟩
    · exact Or.inr ⟨p, hp, h1⟩
  · -- Chart U_0: (y, t, λ) ↔ (x = λ(λ t - 2 i y), y, t, w = λ t - i y, [1 : λ])
    let f : { r : SmallResPt K B_loc C_loc //
        ∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s0 ≠ K.zero } →
        (K.carrier × K.carrier × K.carrier) :=
      fun ⟨r, hr⟩ => (r.pt.base.2, r.pt.t, ratio0 K r.proj hr)
    let g : (K.carrier × K.carrier × K.carrier) →
        { r : SmallResPt K B_loc C_loc //
          ∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s0 ≠ K.zero } :=
      fun ⟨y, t, lam⟩ =>
        let iy := K.mul K.im y
        let u := K.mul lam t
        let w := sub K u iy
        let v := sub K w iy
        let x := K.mul lam v
        let p : HomPair K := ⟨K.one, lam, Or.inl K.zero_ne_one.symm⟩
        have hu : K.add w iy = u := sub_add_cancel K u iy
        have hcov : K.mul w w = sub K (K.mul t x) (K.mul y y) := by
          have huv := uv_eq_wsq_add_csq K w y
          have huv2 : K.mul (K.add w iy) v = K.mul t x := by
            rw [hu]
            simp only [u, x]
            rw [K.mul_comm lam t, K.mul_assoc t lam v]
          have heq : K.add (K.mul w w) (K.mul y y) = K.mul t x := by
            rw [← huv]; exact huv2
          rw [← heq, add_sub_cancel K]
        let pt : TotalPt K B_loc C_loc := ⟨(x, y), t, w, hcov⟩
        let r : SmallResPt K B_loc C_loc := {
          pt := pt
          proj := Quot.mk (ProjEq K) p
          rel1 := mk_projRel K rfl (by simp only [p, pt, C_loc]; rw [K.one_mul]; exact hu)
          rel2 := mk_projRel K rfl (by simp only [p, pt, B_loc, C_loc]; rw [K.one_mul])
        }
        ⟨r, ⟨p, rfl, K.zero_ne_one.symm⟩⟩
    refine ⟨f, g, ?_, ?_⟩
    · rintro ⟨r, hr⟩
      apply Subtype.ext
      let lam := ratio0 K r.proj hr
      have hproj : r.proj = Quot.mk (ProjEq K) ⟨K.one, lam, Or.inl K.zero_ne_one.symm⟩ :=
        proj_eq_mk_ratio0 K r.proj hr
      have hrel1 : K.add r.pt.w (K.mul K.im r.pt.base.2) = K.mul lam r.pt.t := by
        have h := projRel_of_mk K hproj.symm r.rel1
        rw [K.one_mul] at h
        exact h
      have hrel2 : r.pt.base.1 = K.mul lam (sub K r.pt.w (K.mul K.im r.pt.base.2)) := by
        have h := projRel_of_mk K hproj.symm r.rel2
        rw [K.one_mul] at h
        exact h
      have hw : r.pt.w = sub K (K.mul lam r.pt.t) (K.mul K.im r.pt.base.2) := by
        rw [← hrel1, add_sub_cancel K]
      apply smallResPt_ext K
      · apply totalPt_ext K
        · apply Prod.ext
          · simp only [g, f]; rw [← hw]; exact hrel2.symm
          · rfl
        · rfl
        · exact hw.symm
      · exact hproj.symm
    · rintro ⟨y, t, lam⟩
      simp only [f, g]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · rw [ratio0_mk K]
          have hinv1 : K.inv K.one = K.one := by
            have := K.mul_inv_cancel K.one K.zero_ne_one.symm
            rw [K.one_mul] at this
            exact this
          rw [hinv1, mul_one K]
  · -- Chart U_1: (x, y, μ) ↔ (x, y, t = μ(μ x + 2 i y), w = μ x + i y, [μ : 1])
    let f : { r : SmallResPt K B_loc C_loc //
        ∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s1 ≠ K.zero } →
        (K.carrier × K.carrier × K.carrier) :=
      fun ⟨r, hr⟩ => (r.pt.base.1, r.pt.base.2, ratio1 K r.proj hr)
    let g : (K.carrier × K.carrier × K.carrier) →
        { r : SmallResPt K B_loc C_loc //
          ∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s1 ≠ K.zero } :=
      fun ⟨x, y, mu⟩ =>
        let iy := K.mul K.im y
        let v := K.mul mu x
        let w := K.add v iy
        let u := K.add w iy
        let t := K.mul mu u
        let p : HomPair K := ⟨mu, K.one, Or.inr K.zero_ne_one.symm⟩
        have hv : sub K w iy = v := add_sub_cancel K v iy
        have hcov : K.mul w w = sub K (K.mul t x) (K.mul y y) := by
          have huv := uv_eq_wsq_add_csq K w y
          have huv2 : K.mul u (sub K w iy) = K.mul t x := by
            rw [hv]
            simp only [t, v]
            rw [K.mul_comm u (K.mul mu x), K.mul_assoc mu x u, K.mul_comm x u, ← K.mul_assoc]
          have heq : K.add (K.mul w w) (K.mul y y) = K.mul t x := by
            rw [← huv]; exact huv2
          rw [← heq, add_sub_cancel K]
        let pt : TotalPt K B_loc C_loc := ⟨(x, y), t, w, hcov⟩
        let r : SmallResPt K B_loc C_loc := {
          pt := pt
          proj := Quot.mk (ProjEq K) p
          rel1 := mk_projRel K rfl (by simp only [p, pt, C_loc]; rw [K.one_mul])
          rel2 := mk_projRel K rfl (by simp only [p, pt, B_loc, C_loc]; rw [K.one_mul]; exact hv.symm)
        }
        ⟨r, ⟨p, rfl, K.zero_ne_one.symm⟩⟩
    refine ⟨f, g, ?_, ?_⟩
    · rintro ⟨r, hr⟩
      apply Subtype.ext
      let mu := ratio1 K r.proj hr
      have hproj : r.proj = Quot.mk (ProjEq K) ⟨mu, K.one, Or.inr K.zero_ne_one.symm⟩ :=
        proj_eq_mk_ratio1 K r.proj hr
      have hrel1 : K.mul mu (K.add r.pt.w (K.mul K.im r.pt.base.2)) = r.pt.t := by
        have h := projRel_of_mk K hproj.symm r.rel1
        rw [K.one_mul] at h
        exact h
      have hrel2 : K.mul mu r.pt.base.1 = sub K r.pt.w (K.mul K.im r.pt.base.2) := by
        have h := projRel_of_mk K hproj.symm r.rel2
        rw [K.one_mul] at h
        exact h
      have hw : r.pt.w = K.add (K.mul mu r.pt.base.1) (K.mul K.im r.pt.base.2) := by
        rw [hrel2, sub_add_cancel K]
      apply smallResPt_ext K
      · apply totalPt_ext K
        · rfl
        · simp only [g, f]; rw [← hw]; exact hrel1
        · exact hw.symm
      · exact hproj.symm
    · rintro ⟨x, y, mu⟩
      simp only [f, g]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · rw [ratio1_mk K]
          have hinv1 : K.inv K.one = K.one := by
            have := K.mul_inv_cancel K.one K.zero_ne_one.symm
            rw [K.one_mul] at this
            exact this
          rw [hinv1, mul_one K]

/-! ## Part 3a: Central fiber of `T` -/

private theorem part3a_central_T (K : BaseField) (X : Type) (B C : X → K.carrier) :
    (∀ q : TotalPt K B C, q.t = K.zero →
      K.add q.w (K.mul K.im (C q.base)) = K.zero ∨
      sub K q.w (K.mul K.im (C q.base)) = K.zero) ∧
    IsBijection
      { q : TotalPt K B C // q.t = K.zero ∧ K.add q.w (K.mul K.im (C q.base)) = K.zero } X ∧
    IsBijection
      { q : TotalPt K B C // q.t = K.zero ∧ sub K q.w (K.mul K.im (C q.base)) = K.zero } X ∧
    IsBijection
      { q : TotalPt K B C // q.t = K.zero ∧
          K.add q.w (K.mul K.im (C q.base)) = K.zero ∧
          sub K q.w (K.mul K.im (C q.base)) = K.zero }
      { p : X // C p = K.zero } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q ht
    have hcon := totalPt_conifold K q
    rw [ht, zero_mul K] at hcon
    exact eq_zero_of_mul_eq_zero K hcon
  · refine ⟨fun ⟨q, _⟩ => q.base,
      fun p => ⟨⟨p, K.zero, K.neg (K.mul K.im (C p)), by
        rw [zero_mul K, zero_sub K, neg_mul_neg K, K.mul_assoc K.im (C p),
          ← K.mul_assoc (C p) K.im (C p), K.mul_comm (C p) K.im,
          K.mul_assoc K.im (C p) (C p), ← K.mul_assoc K.im K.im, K.im_sq,
          neg_mul K, K.one_mul]⟩,
        ⟨rfl, K.add_left_neg _⟩⟩, ?_, fun _ => rfl⟩
    rintro ⟨q, ht, hu⟩
    apply Subtype.ext
    exact totalPt_ext K rfl ht.symm (eq_neg_of_add_eq_zero K hu).symm
  · refine ⟨fun ⟨q, _⟩ => q.base,
      fun p => ⟨⟨p, K.zero, K.mul K.im (C p), by
        rw [zero_mul K, zero_sub K, K.mul_assoc K.im (C p),
          ← K.mul_assoc (C p) K.im (C p), K.mul_comm (C p) K.im,
          K.mul_assoc K.im (C p) (C p), ← K.mul_assoc K.im K.im, K.im_sq,
          neg_mul K, K.one_mul]⟩,
        ⟨rfl, add_right_neg K _⟩⟩, ?_, fun _ => rfl⟩
    rintro ⟨q, ht, hv⟩
    apply Subtype.ext
    exact totalPt_ext K rfl ht.symm ((sub_eq_zero_iff K _ _).mp hv).symm
  · refine ⟨fun ⟨q, _, hu, hv⟩ => ⟨q.base, by
        have hdiff := u_sub_v K q.w (C q.base)
        rw [hu, hv, sub_zero K] at hdiff
        rcases eq_zero_of_mul_eq_zero K hdiff.symm with h2i | hc
        · exact False.elim (two_im_ne_zero K h2i)
        · exact hc⟩,
      fun ⟨p, hc⟩ => ⟨⟨p, K.zero, K.zero, by
        rw [zero_mul K, zero_mul K, hc, mul_zero K, sub_zero K]⟩,
        ⟨rfl, by dsimp; rw [hc, mul_zero K, add_zero K], by dsimp; rw [hc, mul_zero K, sub_zero K]⟩⟩,
      ?_, fun ⟨_, _⟩ => rfl⟩
    rintro ⟨q, ht, hu, hv⟩
    apply Subtype.ext
    have hc : C q.base = K.zero := by
      have hdiff := u_sub_v K q.w (C q.base)
      rw [hu, hv, sub_zero K] at hdiff
      rcases eq_zero_of_mul_eq_zero K hdiff.symm with h2i | hc
      · exact False.elim (two_im_ne_zero K h2i)
      · exact hc
    have hw : q.w = K.zero := by
      rw [hc, mul_zero K, add_zero K] at hu
      exact hu
    exact totalPt_ext K rfl ht.symm hw.symm

private theorem projRel_zero_zero (K : BaseField) (r : Proj1 K) :
    projRel K r K.zero K.zero := by
  rcases Quot.exists_rep r with ⟨p, rfl⟩
  exact mk_projRel K rfl (by rw [mul_zero K, mul_zero K])

/-! ## Part 3b: Fibers of the small resolution `T̃ → T` -/

private theorem part3b_fibers (K : BaseField) (X : Type) (B C : X → K.carrier) :
    (∀ q : TotalPt K B C,
      (q.t ≠ K.zero ∨ B q.base ≠ K.zero ∨ C q.base ≠ K.zero) →
      ∃ r : SmallResPt K B C, r.pt = q ∧
        ∀ r' : SmallResPt K B C, r'.pt = q → r' = r) ∧
    (∀ q : TotalPt K B C,
      q.t = K.zero → B q.base = K.zero → C q.base = K.zero →
      IsBijection { r : SmallResPt K B C // r.pt = q } (Proj1 K)) := by
  refine ⟨?_, ?_⟩
  · intro q hns
    let u := K.add q.w (K.mul K.im (C q.base))
    let v := sub K q.w (K.mul K.im (C q.base))
    have hcon : K.mul u v = K.mul q.t (B q.base) := totalPt_conifold K q
    by_cases htu : q.t ≠ K.zero ∨ u ≠ K.zero
    · let p : HomPair K := ⟨q.t, u, htu⟩
      let r : SmallResPt K B C := {
        pt := q
        proj := Quot.mk (ProjEq K) p
        rel1 := mk_projRel K rfl (K.mul_comm q.t u)
        rel2 := mk_projRel K rfl hcon.symm
      }
      refine ⟨r, rfl, ?_⟩
      intro r' hr'
      apply smallResPt_ext K hr'
      have h1 : projRel K r'.proj (K.add q.w (K.mul K.im (C q.base))) q.t := by
        rw [← hr']; exact r'.rel1
      rcases h1 with ⟨p', hp', heq1⟩
      rw [← hp']
      exact Quot.sound heq1
    · have ht0 : q.t = K.zero := by by_cases h : q.t = K.zero; exact h; exact False.elim (htu (Or.inl h))
      have hu0 : u = K.zero := by by_cases h : u = K.zero; exact h; exact False.elim (htu (Or.inr h))
      have hvb : v ≠ K.zero ∨ B q.base ≠ K.zero := by
        rcases hns with ht | hB | hC
        · exact False.elim (ht ht0)
        · exact Or.inr hB
        · left
          intro hv0
          have hdiff := u_sub_v K q.w (C q.base)
          change sub K u v = _ at hdiff
          rw [hu0, hv0, sub_zero K] at hdiff
          rcases eq_zero_of_mul_eq_zero K hdiff.symm with h2i | hc0
          · exact two_im_ne_zero K h2i
          · exact hC hc0
      let p : HomPair K := ⟨v, B q.base, hvb⟩
      let r : SmallResPt K B C := {
        pt := q
        proj := Quot.mk (ProjEq K) p
        rel1 := mk_projRel K rfl (by change K.mul v u = K.mul (B q.base) q.t; rw [hu0, ht0, mul_zero K, mul_zero K])
        rel2 := mk_projRel K rfl (K.mul_comm v (B q.base))
      }
      refine ⟨r, rfl, ?_⟩
      intro r' hr'
      apply smallResPt_ext K hr'
      have h2 : projRel K r'.proj (B q.base) (sub K q.w (K.mul K.im (C q.base))) := by
        rw [← hr']; exact r'.rel2
      rcases h2 with ⟨p', hp', heq2⟩
      rw [← hp']
      exact Quot.sound heq2
  · intro q ht hB hC
    have hw0 : q.w = K.zero := by
      have hcov := q.eq_cover
      rw [ht, hC, zero_mul K, mul_zero K, sub_zero K] at hcov
      rcases eq_zero_of_mul_eq_zero K hcov with h | h <;> exact h
    have hu0 : K.add q.w (K.mul K.im (C q.base)) = K.zero := by
      rw [hw0, hC, mul_zero K, add_zero K]
    have hv0 : sub K q.w (K.mul K.im (C q.base)) = K.zero := by
      rw [hw0, hC, mul_zero K, sub_zero K]
    refine ⟨fun ⟨r, _⟩ => r.proj,
      fun pr => ⟨{
        pt := q
        proj := pr
        rel1 := by
          rw [hu0, ht]
          exact projRel_zero_zero K pr
        rel2 := by
          rw [hB, hv0]
          exact projRel_zero_zero K pr
      }, rfl⟩, ?_, fun _ => rfl⟩
    rintro ⟨r, hr⟩
    apply Subtype.ext
    exact smallResPt_ext K hr.symm rfl

/-! ## Part 3c: Central fiber of the small resolution `T̃_0 = P̃_- ∪_C P̃_+` -/

private theorem part3c_central_small_res (K : BaseField) (X : Type) (B C : X → K.carrier) :
    (∀ r : SmallResPt K B C, r.pt.t = K.zero →
      projRel K r.proj K.one K.zero ∨
      K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero) ∧
    IsBijection
      { r : SmallResPt K B C // r.pt.t = K.zero ∧ projRel K r.proj K.one K.zero } X ∧
    IsBijection
      { r : SmallResPt K B C // r.pt.t = K.zero ∧
          K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
      (BlowUpPt K B C) ∧
    IsBijection
      { r : SmallResPt K B C // r.pt.t = K.zero ∧
          projRel K r.proj K.one K.zero ∧
          K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
      { p : X // C p = K.zero } := by
  let pInf : HomPair K := ⟨K.zero, K.one, Or.inr K.zero_ne_one.symm⟩
  let cScale := K.neg (K.mul (K.add K.one K.one) K.im)
  have hcScale : cScale ≠ K.zero := neg_two_im_ne_zero K
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Decomposition T̃_0 = P̃_- ∪ P̃_+
    intro r ht
    rcases r.rel1 with ⟨p, hp, heq⟩
    rw [ht, mul_zero K] at heq
    rcases eq_zero_of_mul_eq_zero K heq with hs0 | hu0
    · left
      exact mk_projRel K hp (by rw [hs0, zero_mul K, mul_zero K])
    · exact Or.inr hu0
  · -- P̃_- ≃ X (unblown-up P^2)
    refine ⟨fun ⟨r, _⟩ => r.pt.base,
      fun p =>
        let q : TotalPt K B C := ⟨p, K.zero, K.mul K.im (C p), by
          rw [zero_mul K, zero_sub K, K.mul_assoc K.im (C p),
            ← K.mul_assoc (C p) K.im (C p), K.mul_comm (C p) K.im,
            K.mul_assoc K.im (C p) (C p), ← K.mul_assoc K.im K.im, K.im_sq,
            neg_mul K, K.one_mul]⟩
        ⟨{
          pt := q
          proj := Quot.mk (ProjEq K) pInf
          rel1 := mk_projRel K rfl (by simp only [pInf, q, zero_mul K, mul_zero K])
          rel2 := mk_projRel K rfl (by
            simp only [pInf, q, zero_mul K, K.one_mul, sub, add_right_neg K])
        }, ⟨rfl, mk_projRel K rfl (by simp only [pInf, zero_mul K, mul_zero K])⟩⟩,
      ?_, fun _ => rfl⟩
    rintro ⟨r, ht, hs0⟩
    apply Subtype.ext
    have hproj : r.proj = Quot.mk (ProjEq K) pInf := proj1_eq_of_s0_zero K hs0
    have hv0 : sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero := by
      have h := projRel_of_mk K hproj.symm r.rel2
      simp only [pInf, zero_mul K, K.one_mul] at h
      exact h.symm
    have hw : r.pt.w = K.mul K.im (C r.pt.base) := (sub_eq_zero_iff K _ _).mp hv0
    exact smallResPt_ext K (totalPt_ext K rfl ht.symm hw.symm) hproj.symm
  · -- P̃_+ ≃ Bl_{B ∩ C}(X) (blown-up P^2 along B ∩ C)
    let f : { r : SmallResPt K B C // r.pt.t = K.zero ∧
        K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero } → BlowUpPt K B C :=
      fun ⟨r, _, hu0⟩ => {
        base := r.pt.base
        proj := scaleProj1 K cScale hcScale r.proj
        rel := by
          rw [projRel_scaleProj1 K hcScale]
          have hv : sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.mul cScale (C r.pt.base) := by
            have hdiff := u_sub_v K r.pt.w (C r.pt.base)
            rw [hu0, zero_sub K] at hdiff
            have hneg := congrArg K.neg hdiff
            rw [neg_neg K] at hneg
            rw [hneg]
            simp only [cScale, neg_mul K]
          rw [← hv]
          exact r.rel2
      }
    let g : BlowUpPt K B C →
        { r : SmallResPt K B C // r.pt.t = K.zero ∧
          K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero } :=
      fun b =>
        let q : TotalPt K B C := ⟨b.base, K.zero, K.neg (K.mul K.im (C b.base)), by
          rw [zero_mul K, zero_sub K, neg_mul_neg K, K.mul_assoc K.im (C b.base),
            ← K.mul_assoc (C b.base) K.im (C b.base), K.mul_comm (C b.base) K.im,
            K.mul_assoc K.im (C b.base) (C b.base), ← K.mul_assoc K.im K.im, K.im_sq,
            neg_mul K, K.one_mul]⟩
        let pr := scaleProj1 K (K.inv cScale) (inv_ne_zero K hcScale) b.proj
        ⟨{
          pt := q
          proj := pr
          rel1 := by
            have hu0 : K.add q.w (K.mul K.im (C q.base)) = K.zero := K.add_left_neg _
            change projRel K pr (K.add q.w (K.mul K.im (C q.base))) K.zero
            rw [hu0]
            exact projRel_zero_zero K pr
          rel2 := by
            have hv : sub K q.w (K.mul K.im (C q.base)) = K.mul cScale (C q.base) := by
              have hdiff := u_sub_v K q.w (C q.base)
              have hu0 : K.add q.w (K.mul K.im (C q.base)) = K.zero := K.add_left_neg _
              rw [hu0, zero_sub K] at hdiff
              have hneg := congrArg K.neg hdiff
              rw [neg_neg K] at hneg
              rw [hneg]
              simp only [cScale, neg_mul K]
            rw [hv]
            simp only [pr, projRel_scaleProj1 K]
            rw [← K.mul_assoc, inv_mul_cancel K hcScale, K.one_mul]
            exact b.rel
        }, ⟨rfl, K.add_left_neg _⟩⟩
    refine ⟨f, g, ?_, ?_⟩
    · rintro ⟨r, ht, hu0⟩
      apply Subtype.ext
      apply smallResPt_ext K
      · exact totalPt_ext K rfl ht.symm (eq_neg_of_add_eq_zero K hu0).symm
      · exact scaleProj1_inv K hcScale r.proj
    · intro b
      exact blowUpPt_ext K rfl (scaleProj1_inv' K hcScale b.proj)
  · -- Intersection P̃_- ∩ P̃_+ ≃ {p ∈ X | C(p) = 0}
    refine ⟨fun ⟨r, _, hs0, hu0⟩ => ⟨r.pt.base, by
        have hproj : r.proj = Quot.mk (ProjEq K) pInf := proj1_eq_of_s0_zero K hs0
        have hv0 : sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero := by
          have h := projRel_of_mk K hproj.symm r.rel2
          simp only [pInf, zero_mul K, K.one_mul] at h
          exact h.symm
        have hdiff := u_sub_v K r.pt.w (C r.pt.base)
        rw [hu0, hv0, sub_zero K] at hdiff
        rcases eq_zero_of_mul_eq_zero K hdiff.symm with h2i | hc
        · exact False.elim (two_im_ne_zero K h2i)
        · exact hc⟩,
      fun ⟨p, hc⟩ =>
        let q : TotalPt K B C := ⟨p, K.zero, K.zero, by
          rw [zero_mul K, zero_mul K, hc, mul_zero K, sub_zero K]⟩
        ⟨{
          pt := q
          proj := Quot.mk (ProjEq K) pInf
          rel1 := mk_projRel K rfl (by simp only [pInf, q, zero_mul K, mul_zero K])
          rel2 := mk_projRel K rfl (by
            simp only [pInf, q, zero_mul K, K.one_mul, hc, mul_zero K, sub_zero K])
        }, ⟨rfl, mk_projRel K rfl (by simp only [pInf, zero_mul K, mul_zero K]),
            by simp only [q, hc, mul_zero K, add_zero K]⟩⟩,
      ?_, fun ⟨_, _⟩ => rfl⟩
    rintro ⟨r, ht, hs0, hu0⟩
    apply Subtype.ext
    have hproj : r.proj = Quot.mk (ProjEq K) pInf := proj1_eq_of_s0_zero K hs0
    have hv0 : sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero := by
      have h := projRel_of_mk K hproj.symm r.rel2
      simp only [pInf, zero_mul K, K.one_mul] at h
      exact h.symm
    have hc : C r.pt.base = K.zero := by
      have hdiff := u_sub_v K r.pt.w (C r.pt.base)
      rw [hu0, hv0, sub_zero K] at hdiff
      rcases eq_zero_of_mul_eq_zero K hdiff.symm with h2i | hc
      · exact False.elim (two_im_ne_zero K h2i)
      · exact hc
    have hw : r.pt.w = K.zero := by
      rw [hc, mul_zero K, add_zero K] at hu0
      exact hu0
    exact smallResPt_ext K (totalPt_ext K rfl ht.symm hw.symm) hproj.symm

/-! ## Part 3d: Atiyah flop symmetry `T̃'_0 = P̃'_+ ∪_C P̃'_-` -/

private theorem part3d_flop_symmetry (K : BaseField) (X : Type) (B C : X → K.carrier) :
    (∀ r : FlopResPt K B C, r.pt.t = K.zero →
      projRel K r.proj K.one K.zero ∨
      sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero) ∧
    IsBijection
      { r : FlopResPt K B C // r.pt.t = K.zero ∧ projRel K r.proj K.one K.zero } X ∧
    IsBijection
      { r : FlopResPt K B C // r.pt.t = K.zero ∧
          sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
      (BlowUpPt K B C) ∧
    IsBijection
      { r : FlopResPt K B C // r.pt.t = K.zero ∧
          projRel K r.proj K.one K.zero ∧
          sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
      { p : X // C p = K.zero } := by
  let pInf : HomPair K := ⟨K.zero, K.one, Or.inr K.zero_ne_one.symm⟩
  let cScale := K.mul (K.add K.one K.one) K.im
  have hcScale : cScale ≠ K.zero := two_im_ne_zero K
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r ht
    rcases r.rel1 with ⟨p, hp, heq⟩
    rw [ht, mul_zero K] at heq
    rcases eq_zero_of_mul_eq_zero K heq with hs0 | hv0
    · left
      exact mk_projRel K hp (by rw [hs0, zero_mul K, mul_zero K])
    · exact Or.inr hv0
  · refine ⟨fun ⟨r, _⟩ => r.pt.base,
      fun p =>
        let q : TotalPt K B C := ⟨p, K.zero, K.neg (K.mul K.im (C p)), by
          rw [zero_mul K, zero_sub K, neg_mul_neg K, K.mul_assoc K.im (C p),
            ← K.mul_assoc (C p) K.im (C p), K.mul_comm (C p) K.im,
            K.mul_assoc K.im (C p) (C p), ← K.mul_assoc K.im K.im, K.im_sq,
            neg_mul K, K.one_mul]⟩
        ⟨{
          pt := q
          proj := Quot.mk (ProjEq K) pInf
          rel1 := mk_projRel K rfl (by simp only [pInf, q, zero_mul K, mul_zero K])
          rel2 := mk_projRel K rfl (by
            simp only [pInf, q, zero_mul K, K.one_mul, K.add_left_neg])
        }, ⟨rfl, mk_projRel K rfl (by simp only [pInf, zero_mul K, mul_zero K])⟩⟩,
      ?_, fun _ => rfl⟩
    rintro ⟨r, ht, hs0⟩
    apply Subtype.ext
    have hproj : r.proj = Quot.mk (ProjEq K) pInf := proj1_eq_of_s0_zero K hs0
    have hu0 : K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero := by
      have h := projRel_of_mk K hproj.symm r.rel2
      simp only [pInf, zero_mul K, K.one_mul] at h
      exact h.symm
    have hw : r.pt.w = K.neg (K.mul K.im (C r.pt.base)) := eq_neg_of_add_eq_zero K hu0
    exact flopResPt_ext K (totalPt_ext K rfl ht.symm hw.symm) hproj.symm
  · let f : { r : FlopResPt K B C // r.pt.t = K.zero ∧
        sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero } → BlowUpPt K B C :=
      fun ⟨r, _, hv0⟩ => {
        base := r.pt.base
        proj := scaleProj1 K cScale hcScale r.proj
        rel := by
          rw [projRel_scaleProj1 K hcScale]
          have hu : K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.mul cScale (C r.pt.base) := by
            have hdiff := u_sub_v K r.pt.w (C r.pt.base)
            rw [hv0, sub_zero K] at hdiff
            exact hdiff
          rw [← hu]
          exact r.rel2
      }
    let g : BlowUpPt K B C →
        { r : FlopResPt K B C // r.pt.t = K.zero ∧
          sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero } :=
      fun b =>
        let q : TotalPt K B C := ⟨b.base, K.zero, K.mul K.im (C b.base), by
          rw [zero_mul K, zero_sub K, K.mul_assoc K.im (C b.base),
            ← K.mul_assoc (C b.base) K.im (C b.base), K.mul_comm (C b.base) K.im,
            K.mul_assoc K.im (C b.base) (C b.base), ← K.mul_assoc K.im K.im, K.im_sq,
            neg_mul K, K.one_mul]⟩
        let pr := scaleProj1 K (K.inv cScale) (inv_ne_zero K hcScale) b.proj
        ⟨{
          pt := q
          proj := pr
          rel1 := by
            have hv0 : sub K q.w (K.mul K.im (C q.base)) = K.zero := add_right_neg K _
            change projRel K pr (sub K q.w (K.mul K.im (C q.base))) K.zero
            rw [hv0]
            exact projRel_zero_zero K pr
          rel2 := by
            have hu : K.add q.w (K.mul K.im (C q.base)) = K.mul cScale (C q.base) := by
              have hdiff := u_sub_v K q.w (C q.base)
              have hv0 : sub K q.w (K.mul K.im (C q.base)) = K.zero := add_right_neg K _
              rw [hv0, sub_zero K] at hdiff
              exact hdiff
            rw [hu]
            simp only [pr, projRel_scaleProj1 K]
            rw [← K.mul_assoc, inv_mul_cancel K hcScale, K.one_mul]
            exact b.rel
        }, ⟨rfl, add_right_neg K _⟩⟩
    refine ⟨f, g, ?_, ?_⟩
    · rintro ⟨r, ht, hv0⟩
      apply Subtype.ext
      apply flopResPt_ext K
      · exact totalPt_ext K rfl ht.symm ((sub_eq_zero_iff K _ _).mp hv0).symm
      · exact scaleProj1_inv K hcScale r.proj
    · intro b
      exact blowUpPt_ext K rfl (scaleProj1_inv' K hcScale b.proj)
  · refine ⟨fun ⟨r, _, hs0, hv0⟩ => ⟨r.pt.base, by
        have hproj : r.proj = Quot.mk (ProjEq K) pInf := proj1_eq_of_s0_zero K hs0
        have hu0 : K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero := by
          have h := projRel_of_mk K hproj.symm r.rel2
          simp only [pInf, zero_mul K, K.one_mul] at h
          exact h.symm
        have hdiff := u_sub_v K r.pt.w (C r.pt.base)
        rw [hu0, hv0, sub_zero K] at hdiff
        rcases eq_zero_of_mul_eq_zero K hdiff.symm with h2i | hc
        · exact False.elim (two_im_ne_zero K h2i)
        · exact hc⟩,
      fun ⟨p, hc⟩ =>
        let q : TotalPt K B C := ⟨p, K.zero, K.zero, by
          rw [zero_mul K, zero_mul K, hc, mul_zero K, sub_zero K]⟩
        ⟨{
          pt := q
          proj := Quot.mk (ProjEq K) pInf
          rel1 := mk_projRel K rfl (by simp only [pInf, q, zero_mul K, mul_zero K])
          rel2 := mk_projRel K rfl (by
            simp only [pInf, q, zero_mul K, K.one_mul, hc, mul_zero K, add_zero K])
        }, ⟨rfl, mk_projRel K rfl (by simp only [pInf, zero_mul K, mul_zero K]),
            by simp only [q, hc, mul_zero K, sub_zero K]⟩⟩,
      ?_, fun ⟨_, _⟩ => rfl⟩
    rintro ⟨r, ht, hs0, hv0⟩
    apply Subtype.ext
    have hproj : r.proj = Quot.mk (ProjEq K) pInf := proj1_eq_of_s0_zero K hs0
    have hu0 : K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero := by
      have h := projRel_of_mk K hproj.symm r.rel2
      simp only [pInf, zero_mul K, K.one_mul] at h
      exact h.symm
    have hc : C r.pt.base = K.zero := by
      have hdiff := u_sub_v K r.pt.w (C r.pt.base)
      rw [hu0, hv0, sub_zero K] at hdiff
      rcases eq_zero_of_mul_eq_zero K hdiff.symm with h2i | hc
      · exact False.elim (two_im_ne_zero K h2i)
      · exact hc
    have hw : r.pt.w = K.zero := by
      rw [hc, mul_zero K, sub_zero K] at hv0
      exact hv0
    exact flopResPt_ext K (totalPt_ext K rfl ht.symm hw.symm) hproj.symm

end OMA.P_mo_132502

theorem OMA.solution : type_of% @OMA.S_mo_132502.main := by
  intro K
  exact ⟨OMA.P_mo_132502.part1_jacobian K,
    OMA.P_mo_132502.part2_smooth_charts K,
    fun X B C =>
      ⟨OMA.P_mo_132502.part3a_central_T K X B C,
        OMA.P_mo_132502.part3b_fibers K X B C,
        OMA.P_mo_132502.part3c_central_small_res K X B C,
        OMA.P_mo_132502.part3d_flop_symmetry K X B C⟩⟩
