import OMAStatements.S_mo_422304

/-!
# Proof for Problem mo-422304
-/

namespace OMA.P_mo_422304

open OMA.S_mo_422304

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.neg_add_cancel A.zero
  rw [A.add_zero] at h
  exact h

private lemma ab_add_neg_cancel_right (A : AbGroup) (x y : A.carrier) :
    A.add (A.add x y) (A.neg y) = x := by
  rw [A.add_assoc, A.add_comm y (A.neg y), A.neg_add_cancel, A.add_zero]

private lemma cocycle_map_one {G : Grp} (M : GModule G) (c : Cocycle1 M) :
    c.toFun G.one = M.A.zero := by
  have h := c.cocycle_law G.one G.one
  rw [G.one_mul, M.act_one] at h
  have h2 := congrArg (fun z => M.A.add (M.A.neg (c.toFun G.one)) z) h
  rw [M.A.neg_add_cancel, ← M.A.add_assoc, M.A.neg_add_cancel, M.A.zero_add] at h2
  exact h2.symm

private lemma cocycle_pow_trivial {G : Grp} (M : GModule G) (c : Cocycle1 M)
    (htriv : ∀ (g : G.carrier) (m : M.A.carrier), M.act g m = m) (g : G.carrier) :
    ∀ n : Nat, c.toFun (grpPow G g n) = abNsmul M.A n (c.toFun g)
  | 0 => cocycle_map_one M c
  | n + 1 => by
      change c.toFun (G.mul g (grpPow G g n)) = M.A.add (c.toFun g) (abNsmul M.A n (c.toFun g))
      rw [c.cocycle_law g (grpPow G g n), htriv g _, cocycle_pow_trivial M c htriv g n]

private def v4Cocycle : Cocycle1 augLatticeV4 where
  toFun g :=
    ⟨fun x => (if x == g then 2 else 0) - (if x == v4Grp.one then 2 else 0), by
      unfold v4Sum
      cases g with | mk g1 g2 =>
      cases g1 <;> cases g2 <;> rfl⟩
  cocycle_law g h := by
    apply Subtype.ext
    funext x
    cases g with | mk g1 g2 =>
    cases h with | mk h1 h2 =>
    cases x with | mk x1 x2 =>
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> cases x1 <;> cases x2 <;> rfl

private def v4LocalWitness (σ : v4Grp.carrier) : augLatticeV4.A.carrier :=
  ⟨fun x => (if x == v4Grp.one then 1 else 0) - (if x == σ then 1 else 0), by
    unfold v4Sum
    cases σ with | mk s1 s2 =>
    cases s1 <;> cases s2 <;> rfl⟩

end OMA.P_mo_422304

theorem OMA.solution : type_of% @OMA.S_mo_422304.main := by
  open OMA.S_mo_422304 OMA.P_mo_422304 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G e M _ hexp htriv htors c
    refine ⟨M.A.zero, ?_⟩
    intro g
    have hpow : abNsmul M.A e (c.toFun g) = M.A.zero := by
      rw [← cocycle_pow_trivial M c htriv g e, hexp g]
      exact cocycle_map_one M c
    have hcg0 : c.toFun g = M.A.zero := htors (c.toFun g) hpow
    rw [hcg0, M.act_zero, ab_neg_zero, M.A.zero_add]
  · intro H G ι M hH1 c
    let cbar : Cocycle1 M :=
      { toFun := fun h => (c.toFun (ι.toFun h)).val G.one
        cocycle_law := fun h1 h2 => by
          have hlaw := congrArg (fun f => f.val G.one) (c.cocycle_law (ι.toFun h1) (ι.toFun h2))
          rw [ι.map_mul]
          change (c.toFun (G.mul (ι.toFun h1) (ι.toFun h2))).val G.one =
            M.A.add ((c.toFun (ι.toFun h1)).val G.one) (M.act h1 ((c.toFun (ι.toFun h2)).val G.one))
          rw [hlaw]
          change M.A.add ((c.toFun (ι.toFun h1)).val G.one)
              ((c.toFun (ι.toFun h2)).val (G.mul G.one (ι.toFun h1))) =
            M.A.add ((c.toFun (ι.toFun h1)).val G.one) (M.act h1 ((c.toFun (ι.toFun h2)).val G.one))
          have hprop := (c.toFun (ι.toFun h2)).property h1 G.one
          rw [G.mul_one] at hprop
          rw [G.one_mul, hprop] }
    rcases hH1 cbar with ⟨m, hm⟩
    let F : (coindModule ι M).A.carrier :=
      ⟨fun x => M.A.add ((c.toFun x).val G.one) m,
       fun h x => by
         have hlaw := congrArg (fun f => f.val G.one) (c.cocycle_law (ι.toFun h) x)
         change M.A.add ((c.toFun (G.mul (ι.toFun h) x)).val G.one) m =
           M.act h (M.A.add ((c.toFun x).val G.one) m)
         rw [hlaw]
         change M.A.add
             (M.A.add ((c.toFun (ι.toFun h)).val G.one) ((c.toFun x).val (G.mul G.one (ι.toFun h)))) m =
           M.act h (M.A.add ((c.toFun x).val G.one) m)
         have hbar : (c.toFun (ι.toFun h)).val G.one = M.A.add (M.act h m) (M.A.neg m) := hm h
         have hprop := (c.toFun x).property h G.one
         rw [G.mul_one] at hprop
         rw [G.one_mul, hbar, hprop, M.act_add, M.A.add_assoc,
             M.A.add_assoc (M.act h m), M.A.add_comm (M.A.neg m),
             M.A.add_assoc, M.A.add_comm m (M.A.neg m), M.A.neg_add_cancel, M.A.add_zero,
             M.A.add_comm]⟩
    refine ⟨F, ?_⟩
    intro g
    apply Subtype.ext
    funext x
    have hlaw := congrArg (fun f => f.val G.one) (c.cocycle_law x g)
    change (c.toFun g).val x =
      M.A.add (M.A.add ((c.toFun (G.mul x g)).val G.one) m)
        (M.A.neg (M.A.add ((c.toFun x).val G.one) m))
    have h1 : (c.toFun (G.mul x g)).val G.one =
        M.A.add ((c.toFun x).val G.one) ((c.toFun g).val x) := by
      have h2 : (c.toFun (G.mul x g)).val G.one =
          M.A.add ((c.toFun x).val G.one) ((c.toFun g).val (G.mul G.one x)) := hlaw
      rw [G.one_mul] at h2
      exact h2
    rw [h1, M.A.add_comm ((c.toFun x).val G.one) ((c.toFun g).val x),
        M.A.add_assoc ((c.toFun g).val x)]
    exact (ab_add_neg_cancel_right M.A ((c.toFun g).val x) (M.A.add ((c.toFun x).val G.one) m)).symm
  · intro G M1 M2 h1 h2 c
    let c1 : Cocycle1 M1 :=
      { toFun := fun g => (c.toFun g).1
        cocycle_law := fun g h => congrArg Prod.fst (c.cocycle_law g h) }
    let c2 : Cocycle1 M2 :=
      { toFun := fun g => (c.toFun g).2
        cocycle_law := fun g h => congrArg Prod.snd (c.cocycle_law g h) }
    rcases h1 c1 with ⟨m1, hm1⟩
    rcases h2 c2 with ⟨m2, hm2⟩
    refine ⟨(m1, m2), fun g => Prod.ext (hm1 g) (hm2 g)⟩
  · refine ⟨v4Cocycle, ?_, ?_⟩
    · rintro ⟨m, hm⟩
      have htf := congrArg (fun f => f.val (false, false)) (hm (true, false))
      have hft := congrArg (fun f => f.val (false, false)) (hm (false, true))
      have htt := congrArg (fun f => f.val (false, false)) (hm (true, true))
      have hsum := m.property
      unfold v4Sum at hsum
      change (-2 : Int) = m.val (true, false) + -m.val (false, false) at htf
      change (-2 : Int) = m.val (false, true) + -m.val (false, false) at hft
      change (-2 : Int) = m.val (true, true) + -m.val (false, false) at htt
      omega
    · intro σ
      refine ⟨v4LocalWitness σ, ?_⟩
      intro g hg
      apply Subtype.ext
      funext x
      rcases hg with rfl | rfl
      · cases σ with | mk s1 s2 =>
        cases x with | mk x1 x2 =>
        cases s1 <;> cases s2 <;> cases x1 <;> cases x2 <;> rfl
      · cases g with | mk s1 s2 =>
        cases x with | mk x1 x2 =>
        cases s1 <;> cases s2 <;> cases x1 <;> cases x2 <;> rfl
