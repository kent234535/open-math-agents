import OMAStatements.S_mo_431226

namespace OMA.S_mo_431226

private theorem ab_neg_add (A : AbGroup) (a : A.Carrier) :
    A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_neg A.zero
  rw [A.zero_add] at h
  exact h

private theorem ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h1 : A.add (A.neg (A.neg a)) (A.add (A.neg a) a) = A.neg (A.neg a) := by
    rw [ab_neg_add, A.add_zero]
  have h2 : A.add (A.neg (A.neg a)) (A.add (A.neg a) a) = a := by
    rw [← A.add_assoc, ab_neg_add, A.zero_add]
  exact h1.symm.trans h2

private theorem ab_neg_add_dist (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h1 : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
    rw [A.add_assoc a b (A.add (A.neg a) (A.neg b)),
        ← A.add_assoc b (A.neg a) (A.neg b),
        A.add_comm b (A.neg a),
        A.add_assoc (A.neg a) b (A.neg b),
        A.add_neg, A.add_zero, A.add_neg]
  have h2 := congrArg (A.add (A.neg (A.add a b))) h1
  rw [← A.add_assoc, ab_neg_add, A.zero_add, A.add_zero] at h2
  exact h2.symm

private theorem ab_eq_of_add_neg_zero (A : AbGroup) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun z => A.add z b) h
  rw [A.add_assoc, ab_neg_add, A.add_zero, A.zero_add] at h1
  exact h1

private theorem nsmul_zero (A : AbGroup) : ∀ k : Nat, nsmul A k A.zero = A.zero
  | 0 => rfl
  | k + 1 => by show A.add (nsmul A k A.zero) A.zero = A.zero; rw [nsmul_zero A k, A.add_zero]

private theorem nsmul_add (A : AbGroup) :
    ∀ (k : Nat) (a b : A.Carrier), nsmul A k (A.add a b) = A.add (nsmul A k a) (nsmul A k b)
  | 0, _, _ => (A.add_zero A.zero).symm
  | k + 1, a, b => by
    show A.add (nsmul A k (A.add a b)) (A.add a b) =
      A.add (A.add (nsmul A k a) a) (A.add (nsmul A k b) b)
    rw [nsmul_add A k a b,
        A.add_assoc (nsmul A k a) (nsmul A k b) (A.add a b),
        ← A.add_assoc (nsmul A k b) a b,
        A.add_comm (nsmul A k b) a,
        A.add_assoc a (nsmul A k b) b,
        ← A.add_assoc (nsmul A k a) a (A.add (nsmul A k b) b)]

private theorem nsmul_neg (A : AbGroup) :
    ∀ (k : Nat) (a : A.Carrier), nsmul A k (A.neg a) = A.neg (nsmul A k a)
  | 0, _ => (ab_neg_zero A).symm
  | k + 1, a => by
    show A.add (nsmul A k (A.neg a)) (A.neg a) = A.neg (A.add (nsmul A k a) a)
    rw [nsmul_neg A k a, ab_neg_add_dist]

private theorem telescope_zero (A : AbGroup) (k : Nat) :
    ∀ m : Nat, telescopeMap A k (fun _ => A.zero) m = A.zero
  | 0 => rfl
  | _ + 1 => by
    show A.add A.zero (A.neg (nsmul A k A.zero)) = A.zero
    rw [nsmul_zero, ab_neg_zero, A.add_zero]

private theorem telescope_add (A : AbGroup) (k : Nat) (c₁ c₂ : Nat → A.Carrier) :
    ∀ m : Nat,
      telescopeMap A k (fun j => A.add (c₁ j) (c₂ j)) m =
        A.add (telescopeMap A k c₁ m) (telescopeMap A k c₂ m)
  | 0 => rfl
  | m + 1 => by
    show A.add (A.add (c₁ (m + 1)) (c₂ (m + 1))) (A.neg (nsmul A k (A.add (c₁ m) (c₂ m)))) =
      A.add (A.add (c₁ (m + 1)) (A.neg (nsmul A k (c₁ m))))
        (A.add (c₂ (m + 1)) (A.neg (nsmul A k (c₂ m))))
    rw [nsmul_add, ab_neg_add_dist,
        A.add_assoc (c₁ (m + 1)) (c₂ (m + 1)),
        ← A.add_assoc (c₂ (m + 1)) (A.neg (nsmul A k (c₁ m))),
        A.add_comm (c₂ (m + 1)) (A.neg (nsmul A k (c₁ m))),
        A.add_assoc (A.neg (nsmul A k (c₁ m))) (c₂ (m + 1)),
        ← A.add_assoc (c₁ (m + 1))]

private theorem telescope_inj (A : AbGroup) (k : Nat) (a : Nat → A.Carrier)
    (h : ∀ m, telescopeMap A k a m = A.zero) : ∀ m, a m = A.zero
  | 0 => h 0
  | m + 1 => by
    have hm := telescope_inj A k a h m
    have hstep := h (m + 1)
    show a (m + 1) = A.zero
    have hstep' : A.add (a (m + 1)) (A.neg (nsmul A k (a m))) = A.zero := hstep
    rw [hm, nsmul_zero, ab_neg_zero, A.add_zero] at hstep'
    exact hstep'

private theorem telescope_surj_aux (A : AbGroup) (k : Nat) (divK : A.Carrier → A.Carrier)
    (hright : ∀ a, nsmul A k (divK a) = a) :
    ∀ (N : Nat) (f : Nat → A.Carrier), (∀ m, N ≤ m → f m = A.zero) →
      ∃ a : A.Carrier, EqModTelescope A k f (singleZero A a)
  | 0, f, hf => by
    refine ⟨A.zero, fun _ => A.zero, ⟨0, fun _ _ => rfl⟩, fun m => ?_⟩
    rw [hf m (Nat.zero_le m), telescope_zero, A.add_zero]
    cases m <;> rfl
  | 1, f, hf => by
    refine ⟨f 0, fun _ => A.zero, ⟨0, fun _ _ => rfl⟩, fun m => ?_⟩
    rw [telescope_zero, A.add_zero]
    cases m with
    | zero => rfl
    | succ r => exact hf (r + 1) (Nat.succ_le_succ (Nat.zero_le r))
  | n + 2, f, hf => by
    let v : A.Carrier := divK (f (n + 1))
    let f' : Nat → A.Carrier := fun m =>
      if m = n then A.add (f n) v
      else if m = n + 1 then A.zero
      else f m
    have hf' : ∀ m, n + 1 ≤ m → f' m = A.zero := fun m hm => by
      have hne : m ≠ n := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hm)
      show (if m = n then A.add (f n) v else if m = n + 1 then A.zero else f m) = A.zero
      rw [if_neg hne]
      by_cases h1 : m = n + 1
      · rw [if_pos h1]
      · rw [if_neg h1]
        have h2 : n + 2 ≤ m := Nat.lt_of_le_of_ne hm (fun heq => h1 heq.symm)
        exact hf m h2
    rcases telescope_surj_aux A k divK hright (n + 1) f' hf' with ⟨a, c₁, ⟨M, hM⟩, hc₁⟩
    let c₀ : Nat → A.Carrier := fun m => if m = n then A.neg v else A.zero
    have hc₀_step : ∀ m : Nat, f m = A.add (f' m) (telescopeMap A k c₀ m) := fun m => by
      cases m with
      | zero =>
        by_cases h0 : (0 : Nat) = n
        · show f 0 = A.add (if 0 = n then A.add (f n) v else if 0 = n + 1 then A.zero else f 0)
              (if 0 = n then A.neg v else A.zero)
          rw [if_pos h0, if_pos h0, A.add_assoc, A.add_neg, A.add_zero, h0]
        · show f 0 = A.add (if 0 = n then A.add (f n) v else if 0 = n + 1 then A.zero else f 0)
              (if 0 = n then A.neg v else A.zero)
          rw [if_neg h0, if_neg (Nat.zero_ne_add_one n), if_neg h0, A.add_zero]
      | succ r =>
        show f (r + 1) = A.add
          (if r + 1 = n then A.add (f n) v else if r + 1 = n + 1 then A.zero else f (r + 1))
          (A.add (if r + 1 = n then A.neg v else A.zero)
            (A.neg (nsmul A k (if r = n then A.neg v else A.zero))))
        by_cases h1 : r + 1 = n
        · have hrne : r ≠ n := fun hr => Nat.ne_of_lt (Nat.lt_succ_self r) (hr.trans h1.symm)
          rw [if_pos h1, if_pos h1, if_neg hrne, nsmul_zero, ab_neg_zero, A.add_zero,
              A.add_assoc, A.add_neg, A.add_zero, h1]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : r = n
          · have h2' : r + 1 = n + 1 := congrArg Nat.succ h2
            rw [if_pos h2', if_pos h2, A.zero_add, A.zero_add, nsmul_neg, ab_neg_neg,
                hright (f (n + 1)), h2']
          · have h2' : r + 1 ≠ n + 1 := fun hs => h2 (Nat.succ.inj hs)
            rw [if_neg h2', if_neg h2, nsmul_zero, ab_neg_zero, A.add_zero, A.add_zero]
    refine ⟨a, fun j => A.add (c₁ j) (c₀ j), ⟨M + (n + 1), fun m hm => ?_⟩, fun m => ?_⟩
    · have hm1 : M ≤ m := Nat.le_trans (Nat.le_add_right M (n + 1)) hm
      have hm2 : n + 1 ≤ m := Nat.le_trans (Nat.le_add_left (n + 1) M) hm
      have hne : m ≠ n := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hm2)
      show A.add (c₁ m) (if m = n then A.neg v else A.zero) = A.zero
      rw [hM m hm1, if_neg hne, A.add_zero]
    · rw [telescope_add, ← A.add_assoc, ← hc₁ m, ← hc₀_step m]

private theorem cast_eq_zero {A B : AbGroup} (h : A = B) {x : A.Carrier} :
    (h ▸ x : B.Carrier) = B.zero ↔ x = A.zero := by
  cases h
  rfl

end OMA.S_mo_431226

open OMA.S_mo_431226 in
theorem OMA.solution : type_of% @OMA.S_mo_431226.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L H n
    refine ⟨L.exact_pi0 H n, L.exact_piM H n, fun w => (L.exact_pi1 H n w).symm⟩
  · intro A k a h
    exact telescope_inj A k a h
  · intro L H n hinj
    refine ⟨fun z => ?_, L.exact_pi0 H n⟩
    have hbdry0 : (L.bdry H n).toFun z = (L.pi1 H (n - 1)).zero :=
      hinj _ ((L.exact_pi1 H n ((L.bdry H n).toFun z)).mpr ⟨z, rfl⟩)
    exact (L.exact_piM H n z).mp hbdry0
  · intro L H n k h1 h2 hphi1 hphi2
    refine ⟨?_, ?_⟩
    · intro x
      have hex := L.exact_pi0 H n x
      constructor
      · intro hx
        rcases hex.mp hx with ⟨y, hy⟩
        exact ⟨y, (hphi1 y).symm.trans hy⟩
      · intro ⟨y, hy⟩
        exact hex.mpr ⟨y, (hphi1 y).trans hy⟩
    · intro w
      have hex := (L.exact_pi1 H n w).symm
      constructor
      · intro hw
        have h0 : (L.phi H (n - 1)).toFun w = (L.pi0 H (n - 1)).zero := hex.mp hw
        rw [hphi2 w] at h0
        exact (cast_eq_zero h2).mp h0
      · intro hw
        apply hex.mpr
        rw [hphi2 w]
        exact (cast_eq_zero h2).mpr hw
  · intro A k divK hright hleft
    refine ⟨?_, ?_⟩
    · intro a ⟨c, ⟨N, hN⟩, hc⟩
      have hdiv0 : divK A.zero = A.zero := by
        have h := hleft A.zero
        rw [nsmul_zero] at h
        exact h
      have hrec : ∀ m : Nat, c m = A.zero → c 0 = A.zero := by
        intro m
        induction m with
        | zero => exact fun h => h
        | succ r ih =>
          intro hcr1
          have hstep := hc (r + 1)
          have hstep' : A.zero = A.add (c (r + 1)) (A.neg (nsmul A k (c r))) := by
            rw [A.zero_add] at hstep
            exact hstep
          have hcr_eq : c (r + 1) = nsmul A k (c r) :=
            ab_eq_of_add_neg_zero A hstep'.symm
          have hmul0 : nsmul A k (c r) = A.zero := hcr_eq.symm.trans hcr1
          have hcr0 : c r = A.zero := by
            have hd := congrArg divK hmul0
            rw [hleft (c r), hdiv0] at hd
            exact hd
          exact ih hcr0
      have hc0 : c 0 = A.zero := hrec N (hN N (Nat.le_refl N))
      have ha0 := hc 0
      show a = A.zero
      have ha0' : a = c 0 := by
        have hz : singleZero A a 0 = A.add A.zero (telescopeMap A k c 0) := ha0
        rw [A.zero_add] at hz
        exact hz
      exact ha0'.trans hc0
    · intro f ⟨N, hN⟩
      exact telescope_surj_aux A k divK hright N f hN
