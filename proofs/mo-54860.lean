import OMAStatements.S_mo_54860

open OMA.S_mo_54860

namespace OMA.P_mo_54860

/-! ### Part 1: Exact Global-vs-Local Characterization Theorem -/

private theorem quotient_no_leaves_iff
    (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp) :
    QuotientHasNoFiniteLeaves act ↔
      (∀ (g : G) (h h' : Fin Γ.numH), Γ.opp h = some h' → act.actH g h ≠ h') ∧
      (∀ u : Fin Γ.numV, HasTwoStabilizerOrbits act u) := by
  constructor
  · intro ⟨hnoinv, hglob⟩
    refine ⟨hnoinv, fun u => ?_⟩
    obtain ⟨h1, h2, ⟨g1, hg1⟩, ⟨g2, hg2⟩, hne⟩ := hglob u
    refine ⟨act.actH g1 h1, act.actH g2 h2, ?_, ?_, ?_⟩
    · rw [← act.act_anchor, hg1]
    · rw [← act.act_anchor, hg2]
    · intro g _ hmap
      apply hne
      refine ⟨grp.mul (grp.inv g2) (grp.mul g g1), ?_⟩
      rw [act.actH_mul, act.actH_mul, hmap, ← act.actH_mul, grp.inv_mul, act.actH_one]
  · intro ⟨hnoinv, hloc⟩
    refine ⟨hnoinv, fun u => ?_⟩
    obtain ⟨h1, h2, ha1, ha2, hstab⟩ := hloc u
    refine ⟨h1, h2, ⟨grp.e, by rw [act.actV_one, ha1]⟩, ⟨grp.e, by rw [act.actV_one, ha2]⟩, ?_⟩
    intro ⟨g, hg⟩
    have hfix : act.actV g u = u := by
      calc act.actV g u = act.actV g (Γ.anchor h1) := by rw [ha1]
        _ = Γ.anchor (act.actH g h1) := act.act_anchor g h1
        _ = Γ.anchor h2 := by rw [hg]
        _ = u := ha2
    exact hstab g hfix hg

/-! ### Part 2: Vertex-Free Sufficient Condition -/

private theorem vertex_free_sufficient
    (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp)
    (hfree : ∀ g u, act.actV g u = u → g = grp.e)
    (hnoinv : ∀ g h h', Γ.opp h = some h' → act.actH g h ≠ h') :
    QuotientHasNoFiniteLeaves act := by
  rw [quotient_no_leaves_iff]
  refine ⟨hnoinv, fun u => ?_⟩
  obtain ⟨h1, h2, ha1, ha2, hne⟩ := Γ.hno_leaves u
  refine ⟨h1, h2, ha1, ha2, fun g hfix hmap => ?_⟩
  have hge : g = grp.e := hfree g u hfix
  rw [hge, act.actH_one] at hmap
  exact hne hmap

/-! ### Part 3: Odd-Order Non-Folding Theorem -/

private lemma actH_pow_swap
    {Γ : TropicalCurve} {G : Type} {grp : GroupOps G} (act : CurveAction Γ grp)
    (g : G) (h h' : Fin Γ.numH)
    (hgh : act.actH g h = h') (hgh' : act.actH g h' = h) :
    ∀ n : Nat,
      (act.actH (grp.pow g (2 * n)) h = h ∧ act.actH (grp.pow g (2 * n)) h' = h') ∧
      (act.actH (grp.pow g (2 * n + 1)) h = h' ∧ act.actH (grp.pow g (2 * n + 1)) h' = h) := by
  intro n
  induction n with
  | zero =>
    refine ⟨⟨act.actH_one h, act.actH_one h'⟩, ?_⟩
    dsimp [GroupOps.pow]
    rw [grp.one_mul]
    exact ⟨hgh, hgh'⟩
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have hp1 : grp.pow g (2 * (n + 1)) = grp.mul (grp.pow g (2 * n + 1)) g := by
      rw [h2]; rfl
    have heven_h : act.actH (grp.pow g (2 * (n + 1))) h = h := by
      rw [hp1, act.actH_mul, hgh, ih.2.2]
    have heven_h' : act.actH (grp.pow g (2 * (n + 1))) h' = h' := by
      rw [hp1, act.actH_mul, hgh', ih.2.1]
    have hp2 : grp.pow g (2 * (n + 1) + 1) = grp.mul (grp.pow g (2 * (n + 1))) g := rfl
    have hodd_h : act.actH (grp.pow g (2 * (n + 1) + 1)) h = h' := by
      rw [hp2, act.actH_mul, hgh, heven_h']
    have hodd_h' : act.actH (grp.pow g (2 * (n + 1) + 1)) h' = h := by
      rw [hp2, act.actH_mul, hgh', heven_h]
    exact ⟨⟨heven_h, heven_h'⟩, ⟨hodd_h, hodd_h'⟩⟩

private theorem odd_order_no_inversion
    (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp)
    (hodd : ∀ g : G, ∃ m : Nat, grp.pow g (2 * m + 1) = grp.e) :
    (∀ g h h', Γ.opp h = some h' → act.actH g h ≠ h') ∧
    ((∀ g u, act.actV g u = u → g = grp.e) → QuotientHasNoFiniteLeaves act) := by
  have hnoinv : ∀ g h h', Γ.opp h = some h' → act.actH g h ≠ h' := by
    intro g h h' hopp hgh
    have hopp' : Γ.opp h' = some h := Γ.hopp_symm h h' hopp
    have hact_opp : Γ.opp (act.actH g h) = some (act.actH g h') := act.act_opp g h h' hopp
    rw [hgh, hopp'] at hact_opp
    have hgh' : act.actH g h' = h := (Option.some.inj hact_opp).symm
    obtain ⟨m, hm⟩ := hodd g
    have hswap := (actH_pow_swap act g h h' hgh hgh' m).2.1
    rw [hm, act.actH_one] at hswap
    exact Γ.hopp_ne h h' hopp hswap
  exact ⟨hnoinv, fun hfree => vertex_free_sufficient Γ G grp act hfree hnoinv⟩

/-! ### Part 4: Quotient Connectedness Preservation -/

private theorem quotient_connected
    (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp)
    (hconn : ∀ u v : Fin Γ.numV, PathIn Γ u v) :
    ∀ u v : Fin Γ.numV, QuotientPath act u v := by
  intro u v
  have hp : PathIn Γ u v := hconn u v
  induction hp with
  | refl x =>
    exact QuotientPath.orbit ⟨grp.e, act.actV_one x⟩
  | @step x y z hadj _ ih =>
    exact QuotientPath.step
      ⟨x, y, ⟨grp.e, act.actV_one x⟩, ⟨grp.e, act.actV_one y⟩, hadj⟩
      ih

/-! ### Part 5: Four Explicit `ℤ/2ℤ` Witnesses -/

private def cycle4Anchor (h : Fin 8) : Fin 4 :=
  ⟨h.val / 2, by omega⟩

private def cycle4Opp (h : Fin 8) : Option (Fin 8) :=
  let v := h.val / 2
  if h.val % 2 = 0 then
    some ⟨2 * ((v + 1) % 4) + 1, by omega⟩
  else
    some ⟨2 * ((v + 3) % 4), by omega⟩

private def cycle4 : TropicalCurve where
  numV := 4
  numH := 8
  anchor := cycle4Anchor
  weight := fun _ => 1
  opp := cycle4Opp
  hweight_pos := fun _ => Nat.le_refl 1
  hopp_symm := by
    have hdec : ∀ a b : Fin 8, cycle4Opp a = some b → cycle4Opp b = some a := by decide
    exact hdec
  hopp_ne := by
    have hdec : ∀ a b : Fin 8, cycle4Opp a = some b → a ≠ b := by decide
    exact hdec
  hopp_weight := fun _ _ _ => rfl
  hno_leaves := by
    intro u
    refine ⟨⟨2 * u.val, by omega⟩, ⟨2 * u.val + 1, by omega⟩, ?_, ?_, ?_⟩
    · apply Fin.ext; dsimp only [cycle4Anchor]; omega
    · apply Fin.ext; dsimp only [cycle4Anchor]; omega
    · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega

private def rotV : Bool → Fin 4 → Fin 4
  | false, u => u
  | true, u => ⟨(u.val + 2) % 4, by omega⟩

private def rotH : Bool → Fin 8 → Fin 8
  | false, h => h
  | true, h => ⟨(h.val + 4) % 8, by omega⟩

private def cycle4RotAction : CurveAction cycle4 z2Group where
  actV := rotV
  actH := rotH
  actV_one := fun _ => rfl
  actV_mul := by
    have h : ∀ g1 g2 : Bool, ∀ u : Fin 4, rotV (xor g1 g2) u = rotV g1 (rotV g2 u) := by decide
    exact h
  actH_one := fun _ => rfl
  actH_mul := by
    have h : ∀ g1 g2 : Bool, ∀ x : Fin 8, rotH (xor g1 g2) x = rotH g1 (rotH g2 x) := by decide
    exact h
  act_anchor := by
    have h : ∀ g : Bool, ∀ x : Fin 8, rotV g (cycle4Anchor x) = cycle4Anchor (rotH g x) := by
      decide
    exact h
  act_weight := fun _ _ => rfl
  act_opp := by
    have h : ∀ g : Bool, ∀ x y : Fin 8,
        cycle4Opp x = some y → cycle4Opp (rotH g x) = some (rotH g y) := by decide
    exact h

private lemma witness_genus1_rotation :
    ∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 4 ∧ (∃ u, act.actV true u ≠ u) ∧ QuotientHasNoFiniteLeaves act := by
  refine ⟨cycle4, cycle4RotAction, rfl, ⟨⟨0, Nat.zero_lt_succ 3⟩, by decide⟩, ?_⟩
  apply vertex_free_sufficient
  · have h : ∀ g : Bool, ∀ u : Fin 4, rotV g u = u → g = false := by decide
    exact h
  · have h : ∀ g : Bool, ∀ x y : Fin 8, cycle4Opp x = some y → rotH g x ≠ y := by decide
    exact h

private def star4 : TropicalCurve where
  numV := 1
  numH := 4
  anchor := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
  weight := fun _ => 1
  opp := fun _ => none
  hweight_pos := fun _ => Nat.le_refl 1
  hopp_symm := fun _ _ h => nomatch h
  hopp_ne := fun _ _ h => nomatch h
  hopp_weight := fun _ _ h => nomatch h
  hno_leaves := fun u =>
    ⟨⟨0, Nat.zero_lt_succ 3⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩,
     Fin.ext (by omega), Fin.ext (by omega), by decide⟩

private def star4H : Bool → Fin 4 → Fin 4
  | false, h => h
  | true, h => ⟨(h.val + 2) % 4, by omega⟩

private def star4Action : CurveAction star4 z2Group where
  actV := fun _ u => u
  actH := star4H
  actV_one := fun _ => rfl
  actV_mul := fun _ _ _ => rfl
  actH_one := fun _ => rfl
  actH_mul := by
    have h : ∀ g1 g2 : Bool, ∀ x : Fin 4, star4H (xor g1 g2) x = star4H g1 (star4H g2 x) := by
      decide
    exact h
  act_anchor := fun _ _ => rfl
  act_weight := fun _ _ => rfl
  act_opp := fun _ _ _ h => nomatch h

private lemma witness_genus0_star :
    ∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 1 ∧ (∃ h, act.actH true h ≠ h) ∧ QuotientHasNoFiniteLeaves act := by
  refine ⟨star4, star4Action, rfl, ⟨⟨0, Nat.zero_lt_succ 3⟩, by decide⟩, ?_⟩
  rw [quotient_no_leaves_iff]
  refine ⟨(fun _ _ _ h => nomatch h), (fun u => ?_)⟩
  have hu : u = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u.isLt))
  refine ⟨⟨0, Nat.zero_lt_succ 3⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩, hu.symm, hu.symm, ?_⟩
  have h : ∀ g : Bool, star4H g ⟨0, Nat.zero_lt_succ 3⟩ ≠ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩ := by
    decide
  exact fun g _ => h g

private def vRefV : Bool → Fin 4 → Fin 4
  | false, u => u
  | true, u => ⟨(4 - u.val) % 4, by omega⟩

private def vRefH : Bool → Fin 8 → Fin 8
  | false, h => h
  | true, h =>
    let v' := (4 - h.val / 2) % 4
    if h.val % 2 = 0 then ⟨2 * v' + 1, by omega⟩ else ⟨2 * v', by omega⟩

private def cycle4VRefAction : CurveAction cycle4 z2Group where
  actV := vRefV
  actH := vRefH
  actV_one := fun _ => rfl
  actV_mul := by
    have h : ∀ g1 g2 : Bool, ∀ u : Fin 4, vRefV (xor g1 g2) u = vRefV g1 (vRefV g2 u) := by decide
    exact h
  actH_one := fun _ => rfl
  actH_mul := by
    have h : ∀ g1 g2 : Bool, ∀ x : Fin 8, vRefH (xor g1 g2) x = vRefH g1 (vRefH g2 x) := by decide
    exact h
  act_anchor := by
    have h : ∀ g : Bool, ∀ x : Fin 8, vRefV g (cycle4Anchor x) = cycle4Anchor (vRefH g x) := by
      decide
    exact h
  act_weight := fun _ _ => rfl
  act_opp := by
    have h : ∀ g : Bool, ∀ x y : Fin 8,
        cycle4Opp x = some y → cycle4Opp (vRefH g x) = some (vRefH g y) := by decide
    exact h

private lemma witness_vertex_reflection_fails :
    ∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 4 ∧
      (∀ g h h', Γ.opp h = some h' → act.actH g h ≠ h') ∧
      ¬ QuotientHasNoFiniteLeaves act := by
  refine ⟨cycle4, cycle4VRefAction, rfl, ?_, ?_⟩
  · have h : ∀ g : Bool, ∀ x y : Fin 8, cycle4Opp x = some y → vRefH g x ≠ y := by decide
    exact h
  · intro hvalid
    rw [quotient_no_leaves_iff] at hvalid
    obtain ⟨h1, h2, ha1, ha2, hstab⟩ := hvalid.2 ⟨0, Nat.zero_lt_succ 3⟩
    have htrans : ∀ x y : Fin 8,
        cycle4Anchor x = ⟨0, Nat.zero_lt_succ 3⟩ →
        cycle4Anchor y = ⟨0, Nat.zero_lt_succ 3⟩ →
        ∃ g : Bool, vRefV g ⟨0, Nat.zero_lt_succ 3⟩ = ⟨0, Nat.zero_lt_succ 3⟩ ∧ vRefH g x = y := by
      decide
    obtain ⟨g, hfix, hmap⟩ := htrans h1 h2 ha1 ha2
    exact hstab g hfix hmap

private def eRefV : Bool → Fin 4 → Fin 4
  | false, u => u
  | true, u => ⟨(5 - u.val) % 4, by omega⟩

private def eRefH : Bool → Fin 8 → Fin 8
  | false, h => h
  | true, h =>
    let v' := (5 - h.val / 2) % 4
    if h.val % 2 = 0 then ⟨2 * v' + 1, by omega⟩ else ⟨2 * v', by omega⟩

private def cycle4ERefAction : CurveAction cycle4 z2Group where
  actV := eRefV
  actH := eRefH
  actV_one := fun _ => rfl
  actV_mul := by
    have h : ∀ g1 g2 : Bool, ∀ u : Fin 4, eRefV (xor g1 g2) u = eRefV g1 (eRefV g2 u) := by decide
    exact h
  actH_one := fun _ => rfl
  actH_mul := by
    have h : ∀ g1 g2 : Bool, ∀ x : Fin 8, eRefH (xor g1 g2) x = eRefH g1 (eRefH g2 x) := by decide
    exact h
  act_anchor := by
    have h : ∀ g : Bool, ∀ x : Fin 8, eRefV g (cycle4Anchor x) = cycle4Anchor (eRefH g x) := by
      decide
    exact h
  act_weight := fun _ _ => rfl
  act_opp := by
    have h : ∀ g : Bool, ∀ x y : Fin 8,
        cycle4Opp x = some y → cycle4Opp (eRefH g x) = some (eRefH g y) := by decide
    exact h

private lemma witness_edge_reflection_fails :
    ∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 4 ∧
      (∀ g u, act.actV g u = u → g = false) ∧
      ¬ QuotientHasNoFiniteLeaves act := by
  refine ⟨cycle4, cycle4ERefAction, rfl, ?_, ?_⟩
  · have h : ∀ g : Bool, ∀ u : Fin 4, eRefV g u = u → g = false := by decide
    exact h
  · intro hvalid
    have hinv : cycle4Opp ⟨0, Nat.zero_lt_succ 7⟩ = some ⟨3, by decide⟩ ∧
        eRefH true ⟨0, Nat.zero_lt_succ 7⟩ = ⟨3, by decide⟩ := by decide
    exact hvalid.1 true ⟨0, Nat.zero_lt_succ 7⟩ ⟨3, by decide⟩ hinv.1 hinv.2

end OMA.P_mo_54860

open OMA.P_mo_54860 in
theorem OMA.solution : type_of% @OMA.S_mo_54860.main :=
  ⟨quotient_no_leaves_iff, vertex_free_sufficient, odd_order_no_inversion,
   quotient_connected, witness_genus1_rotation, witness_genus0_star,
   witness_vertex_reflection_fails, witness_edge_reflection_fails⟩
