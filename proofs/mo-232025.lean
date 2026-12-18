import OMAStatements.S_mo_232025

namespace OMA.S_mo_232025

/-! ### Part 1: Integral Domain Arithmetic & Universal Homeomorphism `ν_m : ℙ^1 → C_m` -/

private theorem dom_add_zero (D : IntDomainData) (a : D.carrier) : D.add a D.zero = a := by
  rw [D.add_comm, D.zero_add]

private theorem dom_neg_add (D : IntDomainData) (a : D.carrier) : D.add (D.neg a) a = D.zero := by
  rw [D.add_comm, D.add_neg]

private theorem dom_add_left_cancel (D : IntDomainData) {a b c : D.carrier}
    (h : D.add a b = D.add a c) : b = c := by
  have h1 := congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, ← D.add_assoc, dom_neg_add D a, D.zero_add, D.zero_add] at h1
  exact h1

private theorem dom_mul_one (D : IntDomainData) (a : D.carrier) : D.mul a D.one = a := by
  rw [D.mul_comm, D.one_mul]

private theorem dom_mul_zero (D : IntDomainData) (a : D.carrier) : D.mul a D.zero = D.zero := by
  have h : D.add (D.mul a D.zero) (D.mul a D.zero) = D.add (D.mul a D.zero) D.zero := by
    rw [← D.left_distrib, D.zero_add, dom_add_zero]
  exact dom_add_left_cancel D h

private theorem dom_zero_mul (D : IntDomainData) (a : D.carrier) : D.mul D.zero a = D.zero := by
  rw [D.mul_comm, dom_mul_zero]

private theorem dom_mul_neg (D : IntDomainData) (a b : D.carrier) :
    D.mul a (D.neg b) = D.neg (D.mul a b) := by
  apply dom_add_left_cancel D (a := D.mul a b)
  rw [← D.left_distrib, D.add_neg, dom_mul_zero, D.add_neg]

private theorem dom_mul_left_cancel (D : IntDomainData) {a b c : D.carrier}
    (ha : a ≠ D.zero) (h : D.mul a b = D.mul a c) : b = c := by
  have h0 : D.mul a (D.add b (D.neg c)) = D.zero := by
    rw [D.left_distrib, dom_mul_neg, h, D.add_neg]
  rcases D.no_zero_div a (D.add b (D.neg c)) h0 with ha0 | hbc
  · exact False.elim (ha ha0)
  · have h1 := congrArg (fun t => D.add t c) hbc
    rw [D.add_assoc, dom_neg_add, dom_add_zero, D.zero_add] at h1
    exact h1

private theorem dom_mul_ne_zero (D : IntDomainData) {a b : D.carrier}
    (ha : a ≠ D.zero) (hb : b ≠ D.zero) : D.mul a b ≠ D.zero := by
  intro h
  rcases D.no_zero_div a b h with ha0 | hb0
  · exact ha ha0
  · exact hb hb0

private theorem domPow_one (D : IntDomainData) : ∀ n : Nat, domPow D D.one n = D.one
  | 0 => rfl
  | n + 1 => by simp only [domPow, domPow_one D n, dom_mul_one]

private theorem domPow_zero_pos (D : IntDomainData) : ∀ n : Nat, 1 ≤ n → domPow D D.zero n = D.zero
  | 0, h => by omega
  | n + 1, _ => by simp only [domPow, dom_mul_zero]

private theorem domPow_ne_zero (D : IntDomainData) {a : D.carrier} (ha : a ≠ D.zero) :
    ∀ n : Nat, domPow D a n ≠ D.zero
  | 0 => fun h => D.zero_ne_one h.symm
  | n + 1 => dom_mul_ne_zero D (domPow_ne_zero D ha n) ha

private theorem domPow_eq_zero (D : IntDomainData) {a : D.carrier} {n : Nat}
    (h : domPow D a n = D.zero) : a = D.zero := by
  rcases Classical.em (a = D.zero) with ha | ha
  · exact ha
  · exact False.elim (domPow_ne_zero D ha n h)

private theorem domPow_mul (D : IntDomainData) (a b : D.carrier) :
    ∀ n : Nat, domPow D (D.mul a b) n = D.mul (domPow D a n) (domPow D b n)
  | 0 => by simp only [domPow, D.one_mul]
  | n + 1 => by
    simp only [domPow, domPow_mul D a b n]
    rw [D.mul_assoc (domPow D a n), ← D.mul_assoc (domPow D b n) a b,
        D.mul_comm (domPow D b n) a, D.mul_assoc a (domPow D b n) b,
        ← D.mul_assoc (domPow D a n) a]

private theorem domPow_add (D : IntDomainData) (a : D.carrier) (k : Nat) :
    ∀ n : Nat, domPow D a (k + n) = D.mul (domPow D a k) (domPow D a n)
  | 0 => by rw [Nat.add_zero]; simp only [domPow, dom_mul_one]
  | n + 1 => by
    rw [Nat.add_succ]
    simp only [domPow, domPow_add D a k n, D.mul_assoc]

private theorem domPow_mul_exp (D : IntDomainData) (a : D.carrier) (k : Nat) :
    ∀ n : Nat, domPow D (domPow D a k) n = domPow D a (k * n)
  | 0 => by rw [Nat.mul_zero]; rfl
  | n + 1 => by
    rw [Nat.mul_succ]
    simp only [domPow, domPow_mul_exp D a k n, domPow_add]

private theorem domPow_pred_mul (D : IntDomainData) (a : D.carrier) (n : Nat) (hn : 1 ≤ n) :
    domPow D a n = D.mul (domPow D a (n - 1)) a := by
  cases n with
  | zero => omega
  | succ k => rfl

private theorem nu_lands_on_Cm (D : IntDomainData) (m : Nat) (_ : 2 ≤ m) (p : P1Point D) :
    ∃ q : P2Point D, q.x = nuX D m p ∧ q.y = nuY D m p ∧ q.z = nuZ D m p ∧ OnCurveCm D m q := by
  have hnz : nuX D m p ≠ D.zero ∨ nuY D m p ≠ D.zero ∨ nuZ D m p ≠ D.zero := by
    rcases p.nz with hu | hv
    · right; left; exact domPow_ne_zero D hu m
    · right; right; exact domPow_ne_zero D hv m
  refine ⟨⟨nuX D m p, nuY D m p, nuZ D m p, hnz⟩, rfl, rfl, rfl, ?_⟩
  change D.mul (domPow D (domPow D p.u m) (m - 1)) (domPow D p.v m) =
    domPow D (D.mul (domPow D p.u (m - 1)) p.v) m
  rw [domPow_mul_exp, domPow_mul, domPow_mul_exp, Nat.mul_comm m (m - 1)]

private theorem nu_p1_iff_p2 (D : IntDomainData) (m : Nat) (hm : 2 ≤ m)
    (p1 p2 : P1Point D) (q1 q2 : P2Point D)
    (hx1 : q1.x = nuX D m p1) (hy1 : q1.y = nuY D m p1) (hz1 : q1.z = nuZ D m p1)
    (hx2 : q2.x = nuX D m p2) (hy2 : q2.y = nuY D m p2) (hz2 : q2.z = nuZ D m p2) :
    P1Eq D p1 p2 ↔ P2Eq D q1 q2 := by
  constructor
  · intro heq
    have huv : D.mul p1.u p2.v = D.mul p2.u p1.v := heq
    rcases Classical.em (p1.u = D.zero) with hu1 | hu1
    · have hv1 : p1.v ≠ D.zero := by
        rcases p1.nz with h | h
        · exact False.elim (h hu1)
        · exact h
      have hu2 : p2.u = D.zero := by
        rw [hu1, dom_zero_mul] at huv
        rcases D.no_zero_div p2.u p1.v huv.symm with h | h
        · exact h
        · exact False.elim (hv1 h)
      have hv2 : p2.v ≠ D.zero := by
        rcases p2.nz with h | h
        · exact False.elim (h hu2)
        · exact h
      refine ⟨domPow D p2.v m, domPow D p1.v m, domPow_ne_zero D hv2 m, domPow_ne_zero D hv1 m, ?_, ?_, ?_⟩
      · rw [hx1, hx2, nuX, nuX, hu1, hu2, domPow_zero_pos D (m - 1) (by omega),
            dom_zero_mul, dom_zero_mul, dom_mul_zero, dom_mul_zero]
      · rw [hy1, hy2, nuY, nuY, hu1, hu2, domPow_zero_pos D m (by omega),
            dom_mul_zero, dom_mul_zero]
      · rw [hz1, hz2, nuZ, nuZ, D.mul_comm]
    · have hu2 : p2.u ≠ D.zero := by
        intro h0
        rw [h0, dom_zero_mul] at huv
        rcases D.no_zero_div p1.u p2.v huv with h | hv2
        · exact hu1 h
        · rcases p2.nz with h | h
          · exact h h0
          · exact h hv2
      refine ⟨domPow D p2.u m, domPow D p1.u m, domPow_ne_zero D hu2 m, domPow_ne_zero D hu1 m, ?_, ?_, ?_⟩
      · rw [hx1, hx2, nuX, nuX, domPow_pred_mul D p2.u m (by omega), domPow_pred_mul D p1.u m (by omega)]
        calc D.mul (D.mul (domPow D p2.u (m - 1)) p2.u) (D.mul (domPow D p1.u (m - 1)) p1.v)
            = D.mul (D.mul (domPow D p2.u (m - 1)) (domPow D p1.u (m - 1))) (D.mul p2.u p1.v) := by
              rw [D.mul_assoc (domPow D p2.u (m - 1)), ← D.mul_assoc p2.u (domPow D p1.u (m - 1)),
                  D.mul_comm p2.u (domPow D p1.u (m - 1)), D.mul_assoc (domPow D p1.u (m - 1)),
                  ← D.mul_assoc (domPow D p2.u (m - 1))]
          _ = D.mul (D.mul (domPow D p2.u (m - 1)) (domPow D p1.u (m - 1))) (D.mul p1.u p2.v) := by
              rw [huv]
          _ = D.mul (D.mul (domPow D p1.u (m - 1)) p1.u) (D.mul (domPow D p2.u (m - 1)) p2.v) := by
              rw [D.mul_comm (domPow D p2.u (m - 1)) (domPow D p1.u (m - 1)),
                  D.mul_assoc (domPow D p1.u (m - 1)), ← D.mul_assoc (domPow D p2.u (m - 1)) p1.u,
                  D.mul_comm (domPow D p2.u (m - 1)) p1.u, D.mul_assoc p1.u (domPow D p2.u (m - 1)),
                  ← D.mul_assoc (domPow D p1.u (m - 1))]
      · rw [hy1, hy2, nuY, nuY, D.mul_comm]
      · rw [hz1, hz2, nuZ, nuZ, ← domPow_mul, ← domPow_mul, huv]
  · rintro ⟨lam, mu, hlam, hmu, hmx, hmy, _⟩
    rw [hx1, hx2, nuX, nuX] at hmx
    rw [hy1, hy2, nuY, nuY] at hmy
    rcases Classical.em (p1.u = D.zero) with hu1 | hu1
    · rw [hu1, domPow_zero_pos D m (by omega), dom_mul_zero] at hmy
      rcases D.no_zero_div mu (domPow D p2.u m) hmy.symm with h | hp2
      · exact False.elim (hmu h)
      · have hu2 : p2.u = D.zero := domPow_eq_zero D hp2
        change D.mul p1.u p2.v = D.mul p2.u p1.v
        rw [hu1, hu2, dom_zero_mul, dom_zero_mul]
    · have hu2 : p2.u ≠ D.zero := by
        intro h0
        rw [h0, domPow_zero_pos D m (by omega), dom_mul_zero] at hmy
        exact dom_mul_ne_zero D hlam (domPow_ne_zero D hu1 m) hmy
      have hcross : D.mul (D.mul lam (D.mul (domPow D p1.u (m - 1)) p1.v)) (D.mul mu (domPow D p2.u m)) =
          D.mul (D.mul mu (D.mul (domPow D p2.u (m - 1)) p2.v)) (D.mul lam (domPow D p1.u m)) := by
        rw [hmx, hmy]
      have hlm : D.mul lam mu ≠ D.zero := dom_mul_ne_zero D hlam hmu
      have hred : D.mul (D.mul (domPow D p1.u (m - 1)) p1.v) (domPow D p2.u m) =
          D.mul (D.mul (domPow D p2.u (m - 1)) p2.v) (domPow D p1.u m) := by
        apply dom_mul_left_cancel D hlm
        have hl : D.mul (D.mul lam mu) (D.mul (D.mul (domPow D p1.u (m - 1)) p1.v) (domPow D p2.u m)) =
            D.mul (D.mul lam (D.mul (domPow D p1.u (m - 1)) p1.v)) (D.mul mu (domPow D p2.u m)) := by
          rw [D.mul_assoc lam mu, ← D.mul_assoc mu (D.mul (domPow D p1.u (m - 1)) p1.v),
              D.mul_comm mu (D.mul (domPow D p1.u (m - 1)) p1.v),
              D.mul_assoc (D.mul (domPow D p1.u (m - 1)) p1.v), ← D.mul_assoc lam]
        have hr : D.mul (D.mul lam mu) (D.mul (D.mul (domPow D p2.u (m - 1)) p2.v) (domPow D p1.u m)) =
            D.mul (D.mul mu (D.mul (domPow D p2.u (m - 1)) p2.v)) (D.mul lam (domPow D p1.u m)) := by
          rw [D.mul_comm lam mu, D.mul_assoc mu lam,
              ← D.mul_assoc lam (D.mul (domPow D p2.u (m - 1)) p2.v),
              D.mul_comm lam (D.mul (domPow D p2.u (m - 1)) p2.v),
              D.mul_assoc (D.mul (domPow D p2.u (m - 1)) p2.v), ← D.mul_assoc mu]
        rw [hl, hr, hcross]
      rw [domPow_pred_mul D p2.u m (by omega), domPow_pred_mul D p1.u m (by omega)] at hred
      have hfac_nz : D.mul (domPow D p1.u (m - 1)) (domPow D p2.u (m - 1)) ≠ D.zero :=
        dom_mul_ne_zero D (domPow_ne_zero D hu1 (m - 1)) (domPow_ne_zero D hu2 (m - 1))
      have hfinal : D.mul (D.mul (domPow D p1.u (m - 1)) (domPow D p2.u (m - 1))) (D.mul p1.u p2.v) =
          D.mul (D.mul (domPow D p1.u (m - 1)) (domPow D p2.u (m - 1))) (D.mul p2.u p1.v) := by
        have hL : D.mul (D.mul (domPow D p1.u (m - 1)) (domPow D p2.u (m - 1))) (D.mul p1.u p2.v) =
            D.mul (D.mul (domPow D p2.u (m - 1)) p2.v) (D.mul (domPow D p1.u (m - 1)) p1.u) := by
          rw [D.mul_comm (domPow D p1.u (m - 1)) (domPow D p2.u (m - 1)),
              D.mul_comm p1.u p2.v, D.mul_assoc (domPow D p2.u (m - 1)),
              ← D.mul_assoc (domPow D p1.u (m - 1)) p2.v,
              D.mul_comm (domPow D p1.u (m - 1)) p2.v,
              D.mul_assoc p2.v (domPow D p1.u (m - 1)), ← D.mul_assoc (domPow D p2.u (m - 1))]
        have hR : D.mul (D.mul (domPow D p1.u (m - 1)) (domPow D p2.u (m - 1))) (D.mul p2.u p1.v) =
            D.mul (D.mul (domPow D p1.u (m - 1)) p1.v) (D.mul (domPow D p2.u (m - 1)) p2.u) := by
          rw [D.mul_comm p2.u p1.v, D.mul_assoc (domPow D p1.u (m - 1)),
              ← D.mul_assoc (domPow D p2.u (m - 1)) p1.v,
              D.mul_comm (domPow D p2.u (m - 1)) p1.v,
              D.mul_assoc p1.v (domPow D p2.u (m - 1)), ← D.mul_assoc (domPow D p1.u (m - 1))]
        rw [hL, hR, hred]
      exact dom_mul_left_cancel D hfac_nz hfinal

private theorem nu_surjective (D : IntDomainData) (m : Nat) (hm : 2 ≤ m) (q : P2Point D)
    (hq : OnCurveCm D m q) :
    ∃ (p : P1Point D) (qp : P2Point D),
      qp.x = nuX D m p ∧ qp.y = nuY D m p ∧ qp.z = nuZ D m p ∧ P2Eq D qp q := by
  have h1ne : D.one ≠ D.zero := fun h => D.zero_ne_one h.symm
  rcases Classical.em (q.z = D.zero) with hz | hz
  · have hxm : domPow D q.x m = D.zero := by
      rw [← hq, hz, dom_mul_zero]
    have hx : q.x = D.zero := domPow_eq_zero D hxm
    have hy : q.y ≠ D.zero := by
      rcases q.nz with h | h | h
      · exact False.elim (h hx)
      · exact h
      · exact False.elim (h hz)
    let p : P1Point D := ⟨D.one, D.zero, Or.inl h1ne⟩
    rcases nu_lands_on_Cm D m hm p with ⟨qp, hqx, hqy, hqz, _⟩
    refine ⟨p, qp, hqx, hqy, hqz, q.y, D.one, hy, h1ne, ?_, ?_, ?_⟩
    · rw [hqx, nuX, hx, dom_mul_zero, dom_mul_zero, dom_mul_zero]
    · rw [hqy, nuY, domPow_one, dom_mul_one, D.one_mul]
    · rw [hqz, nuZ, hz, domPow_zero_pos D m (by omega), dom_mul_zero, dom_mul_zero]
  · rcases Classical.em (q.x = D.zero) with hx | hx
    · have hym : D.mul (domPow D q.y (m - 1)) q.z = D.zero := by
        rw [hq, hx, domPow_zero_pos D m (by omega)]
      have hy : q.y = D.zero := by
        rcases D.no_zero_div (domPow D q.y (m - 1)) q.z hym with h | h
        · exact domPow_eq_zero D h
        · exact False.elim (hz h)
      let p : P1Point D := ⟨D.zero, D.one, Or.inr h1ne⟩
      rcases nu_lands_on_Cm D m hm p with ⟨qp, hqx, hqy, hqz, _⟩
      refine ⟨p, qp, hqx, hqy, hqz, q.z, D.one, hz, h1ne, ?_, ?_, ?_⟩
      · rw [hqx, nuX, hx, domPow_zero_pos D (m - 1) (by omega), dom_zero_mul, dom_mul_zero, dom_mul_zero]
      · rw [hqy, nuY, hy, domPow_zero_pos D m (by omega), dom_mul_zero, dom_mul_zero]
      · rw [hqz, nuZ, domPow_one, dom_mul_one, D.one_mul]
    · have hy : q.y ≠ D.zero := by
        intro hy0
        have hxm : domPow D q.x m = D.zero := by
          rw [← hq, hy0, domPow_zero_pos D (m - 1) (by omega), dom_zero_mul]
        exact hx (domPow_eq_zero D hxm)
      let p : P1Point D := ⟨q.y, q.x, Or.inl hy⟩
      rcases nu_lands_on_Cm D m hm p with ⟨qp, hqx, hqy, hqz, _⟩
      refine ⟨p, qp, hqx, hqy, hqz, D.one, domPow D q.y (m - 1), h1ne, domPow_ne_zero D hy (m - 1), ?_, ?_, ?_⟩
      · rw [hqx, nuX, D.one_mul]
      · rw [hqy, nuY, D.one_mul, domPow_pred_mul D q.y m (by omega)]
      · rw [hqz, nuZ, D.one_mul, ← hq]

/-! ### Part 2: Excision Diagram Chase & Künneth Shift -/

private theorem zero_of_exact_inj {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C)
    (h0 : IsExactAt (abZeroHom ZeroAb A) f) (hex : IsExactAt f g)
    (hginj : ∀ b : B.carrier, g.toFun b = C.zero → b = B.zero) : IsZeroAb A := by
  intro a
  have hgf : g.toFun (f.toFun a) = C.zero := (hex (f.toFun a)).mpr ⟨a, rfl⟩
  have hfa : f.toFun a = B.zero := hginj (f.toFun a) hgf
  rcases (h0 a).mp hfa with ⟨_, hu⟩
  exact hu.symm

private theorem zero_of_exact_surj {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C)
    (hex : IsExactAt f g) (h0 : IsExactAt g (abZeroHom C ZeroAb))
    (hfsurj : ∀ b : B.carrier, ∃ a : A.carrier, f.toFun a = b) : IsZeroAb C := by
  intro c
  rcases (h0 c).mp rfl with ⟨b, hb⟩
  rcases hfsurj b with ⟨a, ha⟩
  have hgb : g.toFun b = C.zero := (hex b).mpr ⟨a, ha⟩
  rw [← hb, hgb]

private theorem ab_add_zero (G : AbGrp) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_neg_add (G : AbGrp) (a : G.carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_add_left_cancel (G : AbGrp) {a b c : G.carrier}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, ab_neg_add G a, G.zero_add, G.zero_add] at h1
  exact h1

private theorem abHom_map_neg {G H : AbGrp} (f : AbHom G H) (x : G.carrier) :
    f.toFun (G.neg x) = H.neg (f.toFun x) := by
  apply ab_add_left_cancel H (a := f.toFun x)
  rw [← f.map_add, G.add_neg, f.map_zero, H.add_neg]

private theorem iso_of_exact_zero_zero {A B : AbGrp} (f : AbHom A B)
    (hL : IsExactAt (abZeroHom ZeroAb A) f) (hR : IsExactAt f (abZeroHom B ZeroAb)) :
    Nonempty (AbIso A B) := by
  have hinj : ∀ x y : A.carrier, f.toFun x = f.toFun y → x = y := by
    intro x y hxy
    have h0 : f.toFun (A.add x (A.neg y)) = B.zero := by
      rw [f.map_add, abHom_map_neg, hxy, B.add_neg]
    rcases (hL (A.add x (A.neg y))).mp h0 with ⟨_, hu⟩
    have hxy0 : A.add x (A.neg y) = A.zero := hu.symm
    have h1 := congrArg (fun t => A.add t y) hxy0
    rw [A.add_assoc, ab_neg_add, ab_add_zero, A.zero_add] at h1
    exact h1
  have hsurj : ∀ b : B.carrier, ∃ a : A.carrier, f.toFun a = b := fun b => (hR b).mp rfl
  let gFun : B.carrier → A.carrier := fun b => Classical.choose (hsurj b)
  have hfg : ∀ b : B.carrier, f.toFun (gFun b) = b := fun b => Classical.choose_spec (hsurj b)
  refine ⟨{
    toHom := f
    invHom :=
      { toFun := gFun
        map_zero := hinj (gFun B.zero) A.zero (by rw [hfg, f.map_zero])
        map_add := fun x y => hinj (gFun (B.add x y)) (A.add (gFun x) (gFun y)) (by
          rw [hfg, f.map_add, hfg, hfg]) }
    left_inv := fun x => hinj (gFun (f.toFun x)) x (hfg (f.toFun x))
    right_inv := hfg
  }⟩

private theorem part2_excision_kunneth (E : AbGrp) (m : Nat) (_ : 2 ≤ m)
    (hdiv : IsUniquelyDivisible E m) (D : ExcisionP2CmData E m) (d : Nat) (hd : 2 ≤ d) :
    (∀ i : Nat, i ≠ 2 * d → IsZeroAb (kunnethHc D d i)) ∧
    Nonempty (AbIso (kunnethHc D d (2 * d)) E) := by
  have hz0 : IsZeroAb (D.Hc 0) :=
    zero_of_exact_inj D.j0 (abIdHom E) D.ex_0 D.ex_0E (fun _ hb => hb)
  have hz1 : IsZeroAb (D.Hc 1) :=
    zero_of_exact_surj (abIdHom E) D.delta0 D.ex_0C D.ex_1 (fun b => ⟨b, rfl⟩)
  have hz2 : IsZeroAb (D.Hc 2) :=
    zero_of_exact_inj D.j2 (abNatMulHom E m) D.ex_2 D.ex_2E (fun b hb => by
      apply hdiv.1 b E.zero
      change abNatMul E m b = E.zero at hb
      rw [hb]
      exact (abNatMulHom E m).map_zero.symm)
  have hz3 : IsZeroAb (D.Hc 3) :=
    zero_of_exact_surj (abNatMulHom E m) D.delta2 D.ex_2C D.ex_3 hdiv.2
  have hiso4 : Nonempty (AbIso (D.Hc 4) E) :=
    iso_of_exact_zero_zero D.j4 D.ex_4L D.ex_4R
  constructor
  · intro i hne
    unfold kunnethHc
    if h1 : 2 * (d - 2) ≤ i then
      simp only [h1, ite_true]
      if h2 : i - 2 * (d - 2) < 5 then
        simp only [h2, dite_true]
        have hlt4 : i - 2 * (d - 2) < 4 := by omega
        generalize hval : i - 2 * (d - 2) = t at h2 hlt4
        match t with
        | 0 => exact hz0
        | 1 => exact hz1
        | 2 => exact hz2
        | 3 => exact hz3
        | _ + 4 => omega
      else
        simp only [h2, dite_false]
        intro x; cases x; rfl
    else
      simp only [h1, ite_false]
      intro x; cases x; rfl
  · have hge : 2 * (d - 2) ≤ 2 * d := by omega
    have hsub : 2 * d - 2 * (d - 2) = 4 := by omega
    have hlt5 : 2 * d - 2 * (d - 2) < 5 := by omega
    have heq : kunnethHc D d (2 * d) = D.Hc 4 := by
      unfold kunnethHc
      simp only [hge, ite_true, hlt5, dite_true]
      have hfin : (⟨2 * d - 2 * (d - 2), hlt5⟩ : Fin 5) = 4 := Fin.ext hsub
      rw [hfin]
    rw [heq]
    exact hiso4

/-! ### Part 3 & Part 4: Picard Group Separation & Dimension-1 Curve Criterion -/

private theorem pic_m1_trivial : Nonempty (AbIso (ZModAb 1 (Nat.le_refl 1)) ZeroAb) :=
  ⟨{ toHom := { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl }
     invHom := { toFun := fun _ => ⟨0, Nat.le_refl 1⟩, map_zero := rfl, map_add := fun _ _ => rfl }
     left_inv := fun x => Fin.ext (by omega)
     right_inv := fun y => by cases y; rfl }⟩

private theorem pic_higher_nontrivial (m : Nat) (hm : 2 ≤ m) :
    ¬ Nonempty (AbIso (ZModAb m (by omega)) ZeroAb) := by
  rintro ⟨iso⟩
  let x1 : (ZModAb m (by omega)).carrier := ⟨1, by omega⟩
  let x0 : (ZModAb m (by omega)).carrier := ⟨0, by omega⟩
  have h1 : iso.toHom.toFun x1 = () := rfl
  have h0 : iso.toHom.toFun x0 = () := rfl
  have heq : x1 = x0 := by
    rw [← iso.left_inv x1, ← iso.left_inv x0, h1, h0]
  have hval : (1 : Nat) = 0 := congrArg Fin.val heq
  omega

end OMA.S_mo_232025

theorem OMA.solution : type_of% @OMA.S_mo_232025.main := by
  refine ⟨?_, OMA.S_mo_232025.part2_excision_kunneth,
          OMA.S_mo_232025.pic_m1_trivial, OMA.S_mo_232025.pic_higher_nontrivial, ?_⟩
  · intro D m hm
    exact ⟨OMA.S_mo_232025.nu_lands_on_Cm D m hm,
           OMA.S_mo_232025.nu_p1_iff_p2 D m hm,
           OMA.S_mo_232025.nu_surjective D m hm⟩
  · intro g m
    simp only [OMA.S_mo_232025.curveB0c, OMA.S_mo_232025.curveB1c]
    constructor
    · intro ⟨h0, h1⟩
      if hm0 : m = 0 then
        simp [hm0] at h0
      else
        omega
    · rintro ⟨rfl, rfl⟩
      decide
