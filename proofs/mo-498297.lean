import OMAStatements.S_mo_498297

namespace OMA.P_mo_498297

open OMA.S_mo_498297

section DiagramAutomorphisms

theorem dynkinAut_ext {D : DynkinDiagram} {f g : DynkinAut D}
    (h : ∀ v : D.V, f.toFun v = g.toFun v) : f = g := by
  have hto : f.toFun = g.toFun := funext h
  have hinv : f.invFun = g.invFun := by
    funext v
    calc
      f.invFun v = g.invFun (g.toFun (f.invFun v)) := (g.left_inv (f.invFun v)).symm
      _ = g.invFun (f.toFun (f.invFun v)) := by rw [← h]
      _ = g.invFun v := by rw [f.right_inv]
  cases f
  cases g
  simp only [DynkinAut.mk.injEq]
  exact ⟨hto, hinv⟩

theorem satakeAut_ext {S : SatakeDiagram} {f g : SatakeAut S}
    (h : f.toDynkin = g.toDynkin) : f = g := by
  cases f
  cases g
  simp only [SatakeAut.mk.injEq]
  exact h

theorem satakeAut_ext_fun {S : SatakeDiagram} {f g : SatakeAut S}
    (h : ∀ v : S.dynkin.V, f.toDynkin.toFun v = g.toDynkin.toFun v) : f = g :=
  satakeAut_ext (dynkinAut_ext h)

-- D₄ Dynkin & Satake diagram
inductive V4 : Type where
  | c : V4
  | a : V4
  | b : V4
  | d : V4

def cartanD4 : V4 → V4 → Int
  | .c, .c => 2
  | .a, .a => 2
  | .b, .b => 2
  | .d, .d => 2
  | .c, .a => -1
  | .c, .b => -1
  | .c, .d => -1
  | .a, .c => -1
  | .b, .c => -1
  | .d, .c => -1
  | _, _ => 0

def dynkinD4 : DynkinDiagram where
  V := V4
  cartan := cartanD4

def satakeD4 : SatakeDiagram where
  dynkin := dynkinD4
  isBlack := fun
    | .d => true
    | _ => false
  tau := fun v => v
  tau_invol := fun _ => rfl
  tau_cartan := fun _ _ => rfl
  tau_black := fun _ _ => rfl

def mkD4Aut (f g : V4 → V4)
    (hl : ∀ v, g (f v) = v) (hr : ∀ v, f (g v) = v)
    (hc : ∀ u v, cartanD4 (f u) (f v) = cartanD4 u v) : DynkinAut dynkinD4 where
  toFun := f
  invFun := g
  left_inv := hl
  right_inv := hr
  map_cartan := hc

def d4_id : DynkinAut dynkinD4 := dynkinAutId dynkinD4

def d4_ab : DynkinAut dynkinD4 :=
  mkD4Aut
    (fun | .c => .c | .a => .b | .b => .a | .d => .d)
    (fun | .c => .c | .a => .b | .b => .a | .d => .d)
    (fun v => by cases v <;> rfl)
    (fun v => by cases v <;> rfl)
    (fun u v => by cases u <;> cases v <;> rfl)

def d4_ad : DynkinAut dynkinD4 :=
  mkD4Aut
    (fun | .c => .c | .a => .d | .b => .b | .d => .a)
    (fun | .c => .c | .a => .d | .b => .b | .d => .a)
    (fun v => by cases v <;> rfl)
    (fun v => by cases v <;> rfl)
    (fun u v => by cases u <;> cases v <;> rfl)

def d4_bd : DynkinAut dynkinD4 :=
  mkD4Aut
    (fun | .c => .c | .a => .a | .b => .d | .d => .b)
    (fun | .c => .c | .a => .a | .b => .d | .d => .b)
    (fun v => by cases v <;> rfl)
    (fun v => by cases v <;> rfl)
    (fun u v => by cases u <;> cases v <;> rfl)

def d4_abd : DynkinAut dynkinD4 :=
  mkD4Aut
    (fun | .c => .c | .a => .b | .b => .d | .d => .a)
    (fun | .c => .c | .a => .d | .b => .a | .d => .b)
    (fun v => by cases v <;> rfl)
    (fun v => by cases v <;> rfl)
    (fun u v => by cases u <;> cases v <;> rfl)

def d4_adb : DynkinAut dynkinD4 :=
  mkD4Aut
    (fun | .c => .c | .a => .d | .b => .a | .d => .b)
    (fun | .c => .c | .a => .b | .b => .d | .d => .a)
    (fun v => by cases v <;> rfl)
    (fun v => by cases v <;> rfl)
    (fun u v => by cases u <;> cases v <;> rfl)

theorem d4_inj (f : DynkinAut dynkinD4) {u v : V4} (h : f.toFun u = f.toFun v) : u = v := by
  have h1 := congrArg f.invFun h
  rw [f.left_inv u, f.left_inv v] at h1
  exact h1

theorem d4_fix_c (f : DynkinAut dynkinD4) : f.toFun .c = .c := by
  have ha := f.map_cartan .c .a
  have hb := f.map_cartan .c .b
  cases hc : f.toFun .c
  · rfl
  · rw [hc] at ha hb
    have hfa : f.toFun .a = .c := by
      cases h : f.toFun .a <;> simp [dynkinD4, cartanD4, h] at ha ⊢
    have hfb : f.toFun .b = .c := by
      cases h : f.toFun .b <;> simp [dynkinD4, cartanD4, h] at hb ⊢
    exact False.elim (by cases d4_inj f (hfa.trans hfb.symm))
  · rw [hc] at ha hb
    have hfa : f.toFun .a = .c := by
      cases h : f.toFun .a <;> simp [dynkinD4, cartanD4, h] at ha ⊢
    have hfb : f.toFun .b = .c := by
      cases h : f.toFun .b <;> simp [dynkinD4, cartanD4, h] at hb ⊢
    exact False.elim (by cases d4_inj f (hfa.trans hfb.symm))
  · rw [hc] at ha hb
    have hfa : f.toFun .a = .c := by
      cases h : f.toFun .a <;> simp [dynkinD4, cartanD4, h] at ha ⊢
    have hfb : f.toFun .b = .c := by
      cases h : f.toFun .b <;> simp [dynkinD4, cartanD4, h] at hb ⊢
    exact False.elim (by cases d4_inj f (hfa.trans hfb.symm))

theorem d4_classify (f : DynkinAut dynkinD4) :
    f = d4_id ∨ f = d4_ab ∨ f = d4_ad ∨ f = d4_bd ∨ f = d4_abd ∨ f = d4_adb := by
  have hc := d4_fix_c f
  cases ha : f.toFun .a
  · exact False.elim (by cases d4_inj f (ha.trans hc.symm))
  · cases hb : f.toFun .b
    · exact False.elim (by cases d4_inj f (hb.trans hc.symm))
    · exact False.elim (by cases d4_inj f (hb.trans ha.symm))
    · cases hd : f.toFun .d
      · exact False.elim (by cases d4_inj f (hd.trans hc.symm))
      · exact False.elim (by cases d4_inj f (hd.trans ha.symm))
      · exact False.elim (by cases d4_inj f (hd.trans hb.symm))
      · exact Or.inl (dynkinAut_ext (fun v => by cases v <;> assumption))
    · cases hd : f.toFun .d
      · exact False.elim (by cases d4_inj f (hd.trans hc.symm))
      · exact False.elim (by cases d4_inj f (hd.trans ha.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (dynkinAut_ext (fun v => by cases v <;> assumption)))))
      · exact False.elim (by cases d4_inj f (hd.trans hb.symm))
  · cases hb : f.toFun .b
    · exact False.elim (by cases d4_inj f (hb.trans hc.symm))
    · cases hd : f.toFun .d
      · exact False.elim (by cases d4_inj f (hd.trans hc.symm))
      · exact False.elim (by cases d4_inj f (hd.trans hb.symm))
      · exact False.elim (by cases d4_inj f (hd.trans ha.symm))
      · exact Or.inr (Or.inl (dynkinAut_ext (fun v => by cases v <;> assumption)))
    · exact False.elim (by cases d4_inj f (hb.trans ha.symm))
    · cases hd : f.toFun .d
      · exact False.elim (by cases d4_inj f (hd.trans hc.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dynkinAut_ext (fun v => by cases v <;> assumption))))))
      · exact False.elim (by cases d4_inj f (hd.trans ha.symm))
      · exact False.elim (by cases d4_inj f (hd.trans hb.symm))
  · cases hb : f.toFun .b
    · exact False.elim (by cases d4_inj f (hb.trans hc.symm))
    · cases hd : f.toFun .d
      · exact False.elim (by cases d4_inj f (hd.trans hc.symm))
      · exact False.elim (by cases d4_inj f (hd.trans hb.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dynkinAut_ext (fun v => by cases v <;> assumption))))))
      · exact False.elim (by cases d4_inj f (hd.trans ha.symm))
    · cases hd : f.toFun .d
      · exact False.elim (by cases d4_inj f (hd.trans hc.symm))
      · exact Or.inr (Or.inr (Or.inl (dynkinAut_ext (fun v => by cases v <;> assumption))))
      · exact False.elim (by cases d4_inj f (hd.trans hb.symm))
      · exact False.elim (by cases d4_inj f (hd.trans ha.symm))
    · exact False.elim (by cases d4_inj f (hb.trans ha.symm))

def sd4_id : SatakeAut satakeD4 := satakeAutId satakeD4

def sd4_ab : SatakeAut satakeD4 where
  toDynkin := d4_ab
  map_black := fun v => by cases v <;> rfl
  comm_tau := fun _ => rfl

theorem sd4_classify (s : SatakeAut satakeD4) : s = sd4_id ∨ s = sd4_ab := by
  have hblk := s.map_black .d
  rcases d4_classify s.toDynkin with h | h | h | h | h | h
  · exact Or.inl (satakeAut_ext h)
  · exact Or.inr (satakeAut_ext h)
  · rw [h] at hblk; cases hblk
  · rw [h] at hblk; cases hblk
  · rw [h] at hblk; cases hblk
  · rw [h] at hblk; cases hblk

-- A₃ Satake diagram with nontrivial involution
inductive V3 : Type where
  | l : V3
  | m : V3
  | r : V3

def cartanA3 : V3 → V3 → Int
  | .l, .l => 2
  | .m, .m => 2
  | .r, .r => 2
  | .l, .m => -1
  | .m, .l => -1
  | .m, .r => -1
  | .r, .m => -1
  | _, _ => 0

def dynkinA3 : DynkinDiagram where
  V := V3
  cartan := cartanA3

def satakeA3 : SatakeDiagram where
  dynkin := dynkinA3
  isBlack := fun
    | .m => true
    | _ => false
  tau := fun
    | .l => .r
    | .m => .m
    | .r => .l
  tau_invol := fun v => by cases v <;> rfl
  tau_cartan := fun u v => by cases u <;> cases v <;> rfl
  tau_black := fun v hv => by cases v <;> simp at hv ⊢; rfl

def sa3_id : SatakeAut satakeA3 := satakeAutId satakeA3

def sa3_flip : SatakeAut satakeA3 where
  toDynkin := {
    toFun := fun | .l => .r | .m => .m | .r => .l
    invFun := fun | .l => .r | .m => .m | .r => .l
    left_inv := fun v => by cases v <;> rfl
    right_inv := fun v => by cases v <;> rfl
    map_cartan := fun u v => by cases u <;> cases v <;> rfl
  }
  map_black := fun v => by cases v <;> rfl
  comm_tau := fun v => by cases v <;> rfl

theorem sa3_classify (s : SatakeAut satakeA3) : s = sa3_id ∨ s = sa3_flip := by
  have hm : s.toDynkin.toFun .m = .m := by
    have hblk := s.map_black .m
    cases h : s.toDynkin.toFun .m <;> simp [satakeA3, h] at hblk ⊢; rfl
  have hinj : ∀ {u v : V3}, s.toDynkin.toFun u = s.toDynkin.toFun v → u = v := by
    intro u v h
    have h1 := congrArg s.toDynkin.invFun h
    rw [s.toDynkin.left_inv u, s.toDynkin.left_inv v] at h1
    exact h1
  cases hl : s.toDynkin.toFun .l
  · have hr : s.toDynkin.toFun .r = .r := by
      have ht := s.comm_tau .l
      simp only [satakeA3, hl] at ht
      exact ht
    exact Or.inl (satakeAut_ext_fun (fun v => by cases v <;> assumption))
  · exact False.elim (by cases hinj (hl.trans hm.symm))
  · have hr : s.toDynkin.toFun .r = .l := by
      have ht := s.comm_tau .l
      simp only [satakeA3, hl] at ht
      exact ht
    exact Or.inr (satakeAut_ext_fun (fun v => by cases v <;> assumption))

-- A₁ Satake diagram
def satakeA1 : SatakeDiagram where
  dynkin := { V := Unit, cartan := fun _ _ => 2 }
  isBlack := fun _ => false
  tau := fun _ => ()
  tau_invol := fun _ => rfl
  tau_cartan := fun _ _ => rfl
  tau_black := fun _ h => by cases h

end DiagramAutomorphisms

section Sl2OuterAut

variable (R : RealLikeRing)

theorem r_add_zero (x : R.carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

theorem r_neg_add_cancel (x : R.carrier) : R.add (R.neg x) x = R.zero := by
  rw [R.add_comm, R.add_neg_cancel]

theorem r_add_left_cancel {a b c : R.carrier} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add_cancel R, R.zero_add, R.zero_add] at h1
  exact h1

theorem r_eq_neg_of_add_eq_zero {a b : R.carrier} (h : R.add a b = R.zero) : a = R.neg b := by
  have h1 := congrArg (fun x => R.add x (R.neg b)) h
  rw [R.add_assoc, R.add_neg_cancel, r_add_zero R, R.zero_add] at h1
  exact h1

theorem r_neg_zero : R.neg R.zero = R.zero := by
  symm
  exact r_eq_neg_of_add_eq_zero R (R.zero_add R.zero)

theorem r_neg_neg (x : R.carrier) : R.neg (R.neg x) = x := by
  symm
  exact r_eq_neg_of_add_eq_zero R (R.add_neg_cancel x)

theorem r_neg_add (x y : R.carrier) : R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  symm
  apply r_eq_neg_of_add_eq_zero R
  calc
    R.add (R.add (R.neg x) (R.neg y)) (R.add x y)
      = R.add (R.neg x) (R.add (R.neg y) (R.add y x)) := by
          rw [R.add_assoc, R.add_comm x y]
    _ = R.add (R.neg x) (R.add (R.add (R.neg y) y) x) := by
          rw [← R.add_assoc (R.neg y) y x]
    _ = R.add (R.neg x) x := by
          rw [r_neg_add_cancel R, R.zero_add]
    _ = R.zero := r_neg_add_cancel R x

theorem r_mul_zero (x : R.carrier) : R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, r_add_zero R]
  exact r_add_left_cancel R h

theorem r_mul_one (x : R.carrier) : R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

theorem r_mul_neg (x y : R.carrier) : R.mul x (R.neg y) = R.neg (R.mul x y) := by
  apply r_eq_neg_of_add_eq_zero R
  rw [← R.left_distrib, r_neg_add_cancel R, r_mul_zero R]

theorem r_neg_mul (x y : R.carrier) : R.mul (R.neg x) y = R.neg (R.mul x y) := by
  rw [R.mul_comm, r_mul_neg R, R.mul_comm]

theorem r_neg_mul_neg (x y : R.carrier) : R.mul (R.neg x) (R.neg y) = R.mul x y := by
  rw [r_neg_mul R, r_mul_neg R, r_neg_neg R]

theorem sl2Outer_add (x y : Sl2 R) :
    sl2Outer R (sl2Add R x y) = sl2Add R (sl2Outer R x) (sl2Outer R y) := by
  rcases x with ⟨h1, e1, f1⟩
  rcases y with ⟨h2, e2, f2⟩
  simp only [sl2Outer, sl2Add, Prod.mk.injEq]
  exact ⟨trivial, r_neg_add R e1 e2, r_neg_add R f1 f2⟩

theorem sl2Outer_bracket (x y : Sl2 R) :
    sl2Outer R (sl2Bracket R x y) = sl2Bracket R (sl2Outer R x) (sl2Outer R y) := by
  rcases x with ⟨h1, e1, f1⟩
  rcases y with ⟨h2, e2, f2⟩
  simp only [sl2Outer, sl2Bracket, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [r_neg_mul_neg R, r_neg_mul_neg R]
  · rw [r_mul_neg R, r_neg_mul R, ← r_neg_add R, r_mul_neg R]
  · rw [r_neg_mul R, r_mul_neg R, ← r_neg_add R, r_mul_neg R]

theorem sl2Outer_invol (x : Sl2 R) : sl2Outer R (sl2Outer R x) = x := by
  rcases x with ⟨h, e, f⟩
  simp only [sl2Outer, Prod.mk.injEq]
  exact ⟨trivial, r_neg_neg R e, r_neg_neg R f⟩

theorem sl2Outer_ne_id : ∃ x : Sl2 R, sl2Outer R x ≠ x := by
  refine ⟨(R.zero, R.one, R.zero), ?_⟩
  intro heq
  simp only [sl2Outer, Prod.mk.injEq] at heq
  have h1 : R.neg R.one = R.one := heq.2.1
  have h2 := congrArg (R.add R.one) h1
  rw [R.add_neg_cancel] at h2
  exact R.two_ne_zero h2.symm

theorem sl2Outer_not_inner (a b c d : R.carrier)
    (_hdet : R.add (R.mul a d) (R.neg (R.mul b c)) = R.one) :
    ∃ x : Sl2 R, sl2Ad R a b c d x ≠ sl2Outer R x := by
  refine ⟨(R.zero, R.one, R.zero), ?_⟩
  intro heq
  simp only [sl2Ad, sl2Outer, Prod.mk.injEq] at heq
  have h2 := heq.2.1
  rw [r_mul_zero R, r_mul_zero R, r_neg_zero R, R.zero_add,
    r_mul_one R, r_mul_zero R, r_neg_zero R, r_add_zero R] at h2
  exact R.sq_ne_neg_one a h2

def intRealLikeRing : RealLikeRing where
  carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  two_ne_zero := fun h => by cases h
  sq_ne_neg_one := fun a => by
    cases a with
    | ofNat n =>
      intro h
      cases h
    | negSucc n =>
      intro h
      cases h

end Sl2OuterAut

end OMA.P_mo_498297

open OMA.S_mo_498297 OMA.P_mo_498297 in
theorem OMA.solution : type_of% @OMA.S_mo_498297.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. SatakeAut S forms a group embedding injectively into DynkinAut S.dynkin
    intro S
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g h
      exact satakeAut_ext_fun (fun _ => rfl)
    · intro f
      refine ⟨satakeAut_ext_fun (fun _ => rfl), satakeAut_ext_fun (fun _ => rfl),
        satakeAut_ext_fun (fun v => f.toDynkin.right_inv v),
        satakeAut_ext_fun (fun v => f.toDynkin.left_inv v)⟩
    · intro f g
      rfl
    · intro f g h
      exact satakeAut_ext h
  · -- 2. Symmetry breaking on D₄
    refine ⟨satakeD4, d4_id, d4_ab, d4_ad, d4_bd, d4_abd, d4_adb, sd4_id, sd4_ab,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      d4_classify, ?_, sd4_classify⟩
    · intro h; have h1 := congrArg (fun f => f.toFun .a) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .a) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .b) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .a) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .a) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .a) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .a) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .b) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .a) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .a) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .a) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .b) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .a) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .a) h; cases h1
    · intro h; have h1 := congrArg (fun f => f.toFun .b) h; cases h1
    · intro h; have h1 := congrArg (fun s => s.toDynkin.toFun .a) h; cases h1
  · -- 2b. Nontrivial involution on A₃
    refine ⟨satakeA3, sa3_id, sa3_flip, ⟨.l, fun h => by cases h⟩, ?_, sa3_classify⟩
    intro h
    have h1 := congrArg (fun s => s.toDynkin.toFun .l) h
    cases h1
  · -- 3a. A₁ Satake diagram has trivial automorphism group
    refine ⟨satakeA1, ?_⟩
    intro s
    exact satakeAut_ext_fun (fun v => by cases v; cases s.toDynkin.toFun (); rfl)
  · -- 3b. Concrete real-like ring witness (ℤ)
    exact ⟨intRealLikeRing, fun h => by cases h⟩
  · -- 3c. Outer involutive automorphism of sl₂(R) not in Ad(SL₂(R))
    intro R
    exact ⟨sl2Outer_add R, sl2Outer_bracket R, sl2Outer_invol R,
      sl2Outer_ne_id R, sl2Outer_not_inner R⟩
