import OMAStatements.S_mo_319308

namespace OMA.S_mo_319308

private theorem cdga_add_left_cancel (S : CDGA) {a b c : S.carrier}
    (h : S.add a b = S.add a c) : b = c := by
  have h1 := congrArg (S.add (S.neg a)) h
  rw [← S.add_assoc, ← S.add_assoc, S.neg_add_cancel, S.zero_add, S.zero_add] at h1
  exact h1

private theorem cdga_add_neg_cancel (S : CDGA) (a : S.carrier) :
    S.add a (S.neg a) = S.zero := by
  rw [S.add_comm, S.neg_add_cancel]

private theorem cdga_mul_zero (S : CDGA) (a : S.carrier) : S.mul a S.zero = S.zero := by
  apply cdga_add_left_cancel S (a := S.mul a S.zero)
  rw [← S.left_distrib, S.add_zero, S.add_zero]

private theorem cdga_zero_mul (S : CDGA) (a : S.carrier) : S.mul S.zero a = S.zero := by
  apply cdga_add_left_cancel S (a := S.mul S.zero a)
  rw [← S.right_distrib, S.add_zero, S.add_zero]

private theorem cdga_d_zero (S : CDGA) : S.d S.zero = S.zero := by
  apply cdga_add_left_cancel S (a := S.d S.zero)
  rw [← S.d_add, S.add_zero, S.add_zero]

private theorem cdga_d_one (S : CDGA) : S.d S.one = S.zero := by
  have h := S.leibniz S.one S.one
  rw [S.one_mul, S.mul_one, S.eps_one, S.one_mul] at h
  apply cdga_add_left_cancel S (a := S.d S.one)
  rw [← h, S.add_zero]

private theorem cdga_neg_mul (S : CDGA) (a b : S.carrier) :
    S.mul (S.neg a) b = S.neg (S.mul a b) := by
  apply cdga_add_left_cancel S (a := S.mul a b)
  rw [← S.right_distrib, cdga_add_neg_cancel, cdga_zero_mul, cdga_add_neg_cancel]

private theorem cdga_eps_homog (S : CDGA) (n : Nat) (a : S.carrier) (ha : S.IsHomog n a) :
    S.IsHomog n (S.eps a) := by
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  cases hmod with
  | inl h0 =>
    rw [S.eps_homog_even n a h0 ha]
    exact ha
  | inr h1 =>
    rw [S.eps_homog_odd n a h1 ha]
    exact S.neg_homog n a ha

private theorem mod_add_left_cancel {S : CDGA} (M : DGModule S) {x y z : M.carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add_cancel, M.zero_add, M.zero_add] at h1
  exact h1

private theorem mod_add_neg_cancel {S : CDGA} (M : DGModule S) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.neg_add_cancel]

private theorem mod_smul_zero {S : CDGA} (M : DGModule S) (r : S.carrier) :
    M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel M (x := M.smul r M.zero)
  rw [← M.smul_add, M.add_zero, M.add_zero]

private theorem mod_zero_smul {S : CDGA} (M : DGModule S) (x : M.carrier) :
    M.smul S.zero x = M.zero := by
  apply mod_add_left_cancel M (x := M.smul S.zero x)
  rw [← M.add_smul, S.add_zero, M.add_zero]

private theorem mod_d_zero {S : CDGA} (M : DGModule S) : M.d M.zero = M.zero := by
  apply mod_add_left_cancel M (x := M.d M.zero)
  rw [← M.d_add, M.add_zero, M.add_zero]

private theorem mod_neg_smul {S : CDGA} (M : DGModule S) (r : S.carrier) (x : M.carrier) :
    M.smul (S.neg r) x = M.neg (M.smul r x) := by
  apply mod_add_left_cancel M (x := M.smul r x)
  rw [← M.add_smul, cdga_add_neg_cancel, mod_zero_smul, mod_add_neg_cancel]

private theorem mod_smul_neg {S : CDGA} (M : DGModule S) (r : S.carrier) (x : M.carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_add_left_cancel M (x := M.smul r x)
  rw [← M.smul_add, mod_add_neg_cancel, mod_smul_zero, mod_add_neg_cancel]

private theorem hom_map_zero {S : CDGA} {M N : DGModule S} (f : DGModHom M N) :
    f.toFun M.zero = N.zero := by
  apply mod_add_left_cancel N (x := f.toFun M.zero)
  rw [← f.map_add, M.add_zero, N.add_zero]

private theorem hom_map_neg {S : CDGA} {M N : DGModule S} (f : DGModHom M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_add_left_cancel N (x := f.toFun x)
  rw [← f.map_add, mod_add_neg_cancel, hom_map_zero, mod_add_neg_cancel]

private theorem modCoboundary_zero {S : CDGA} (M : DGModule S) (n : Nat) :
    IsModCoboundary M n M.zero := by
  refine ⟨M.zero_homog n, ?_⟩
  cases n with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ k => exact Or.inr ⟨k, rfl, M.zero, M.zero_homog k, mod_d_zero M⟩

private theorem modCoboundary_add {S : CDGA} (M : DGModule S) (n : Nat) {x y : M.carrier}
    (hx : IsModCoboundary M n x) (hy : IsModCoboundary M n y) :
    IsModCoboundary M n (M.add x y) := by
  refine ⟨M.add_homog n x y hx.1 hy.1, ?_⟩
  cases hx.2 with
  | inl hx0 =>
    cases hy.2 with
    | inl hy0 =>
      exact Or.inl ⟨hx0.1, by rw [hx0.2, hy0.2, M.add_zero]⟩
    | inr hy1 =>
      rcases hy1 with ⟨k, hk, _⟩
      rw [hx0.1] at hk
      cases hk
  | inr hx1 =>
    rcases hx1 with ⟨k, hk, u, hu, hdu⟩
    cases hy.2 with
    | inl hy0 =>
      rw [hy0.1] at hk
      cases hk
    | inr hy1 =>
      rcases hy1 with ⟨l, hl, v, hv, hdv⟩
      have hkl : k = l := Nat.succ.inj (hk.symm.trans hl)
      subst hkl
      exact Or.inr ⟨k, hk, M.add u v, M.add_homog k u v hu hv, by rw [M.d_add, hdu, hdv]⟩

private theorem twistedS1Diff_sq (S : CDGA) (e : S.carrier) (x : S.carrier × S.carrier) :
    twistedS1Diff S e (twistedS1Diff S e x) = (S.mul x.2 (S.d e), S.zero) := by
  simp only [twistedS1Diff, S.d_add, S.d_sq, S.zero_add, S.leibniz, S.d_eps, S.eps_invol,
    cdga_neg_mul]
  apply Prod.ext
  · rw [S.add_comm (S.neg (S.mul (S.eps (S.d x.2)) e)), S.add_assoc,
      S.neg_add_cancel, S.add_zero]
  · rfl

private def twistedS1Mod (S : CDGA) (e : S.carrier) (he : S.IsHomog 2 e)
    (hde : S.d e = S.zero) : DGModule S where
  carrier := S.carrier × S.carrier
  zero := (S.zero, S.zero)
  add := fun x y => (S.add x.1 y.1, S.add x.2 y.2)
  neg := fun x => (S.neg x.1, S.neg x.2)
  smul := fun r x => (S.mul r x.1, S.mul r x.2)
  d := twistedS1Diff S e
  IsHomog := twistedS1Homog S
  add_assoc := fun x y z => Prod.ext (S.add_assoc x.1 y.1 z.1) (S.add_assoc x.2 y.2 z.2)
  zero_add := fun x => Prod.ext (S.zero_add x.1) (S.zero_add x.2)
  add_zero := fun x => Prod.ext (S.add_zero x.1) (S.add_zero x.2)
  add_comm := fun x y => Prod.ext (S.add_comm x.1 y.1) (S.add_comm x.2 y.2)
  neg_add_cancel := fun x => Prod.ext (S.neg_add_cancel x.1) (S.neg_add_cancel x.2)
  smul_add := fun r x y => Prod.ext (S.left_distrib r x.1 y.1) (S.left_distrib r x.2 y.2)
  add_smul := fun r s x => Prod.ext (S.right_distrib r s x.1) (S.right_distrib r s x.2)
  mul_smul := fun r s x => Prod.ext (S.mul_assoc r s x.1) (S.mul_assoc r s x.2)
  one_smul := fun x => Prod.ext (S.one_mul x.1) (S.one_mul x.2)
  d_add := fun x y => by
    simp only [twistedS1Diff, S.d_add, S.eps_add, S.right_distrib]
    apply Prod.ext
    · rw [S.add_assoc, S.add_assoc]
      apply congrArg (S.add (S.d x.1))
      rw [← S.add_assoc (S.d y.1), S.add_comm (S.d y.1), S.add_assoc]
    · rfl
  d_sq := fun x => by
    rw [twistedS1Diff_sq, hde, cdga_mul_zero]
  leibniz := fun r x => by
    simp only [twistedS1Diff, S.leibniz, S.eps_mul, S.left_distrib, S.mul_assoc, S.add_assoc]
  zero_homog := fun n => by
    refine ⟨S.zero_homog n, ?_⟩
    cases n with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ k => exact Or.inr ⟨k, rfl, S.zero_homog k⟩
  add_homog := fun n x y hx hy => by
    refine ⟨S.add_homog n x.1 y.1 hx.1 hy.1, ?_⟩
    cases hx.2 with
    | inl hx0 =>
      cases hy.2 with
      | inl hy0 => exact Or.inl ⟨hx0.1, by rw [hx0.2, hy0.2, S.add_zero]⟩
      | inr hy1 => rcases hy1 with ⟨k, hk, _⟩; rw [hx0.1] at hk; cases hk
    | inr hx1 =>
      rcases hx1 with ⟨k, hk, hxk⟩
      cases hy.2 with
      | inl hy0 => rw [hy0.1] at hk; cases hk
      | inr hy1 =>
        rcases hy1 with ⟨l, hl, hyl⟩
        have hkl : k = l := Nat.succ.inj (hk.symm.trans hl)
        subst hkl
        exact Or.inr ⟨k, hk, S.add_homog k x.2 y.2 hxk hyl⟩
  neg_homog := fun n x hx => by
    refine ⟨S.neg_homog n x.1 hx.1, ?_⟩
    cases hx.2 with
    | inl hx0 =>
      refine Or.inl ⟨hx0.1, ?_⟩
      rw [hx0.2]
      apply cdga_add_left_cancel S (a := S.zero)
      rw [S.add_comm, S.neg_add_cancel, S.add_zero]
    | inr hx1 =>
      rcases hx1 with ⟨k, hk, hxk⟩
      exact Or.inr ⟨k, hk, S.neg_homog k x.2 hxk⟩
  smul_homog := fun p q r x hr hx => by
    refine ⟨S.mul_homog p q r x.1 hr hx.1, ?_⟩
    cases hx.2 with
    | inl hx0 =>
      rw [hx0.1, Nat.add_zero, hx0.2, cdga_mul_zero]
      cases p with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ k => exact Or.inr ⟨k, rfl, S.zero_homog k⟩
    | inr hx1 =>
      rcases hx1 with ⟨k, hk, hxk⟩
      rw [hk]
      exact Or.inr ⟨p + k, rfl, S.mul_homog p k r x.2 hr hxk⟩
  d_homog := fun n x hx => by
    refine ⟨?_, Or.inr ⟨n, rfl, ?_⟩⟩
    · apply S.add_homog (n + 1)
      · exact S.d_homog n x.1 hx.1
      · cases hx.2 with
        | inl hx0 =>
          rw [hx0.2, S.eps_zero, cdga_zero_mul]
          exact S.zero_homog (n + 1)
        | inr hx1 =>
          rcases hx1 with ⟨k, hk, hxk⟩
          have heps : S.IsHomog k (S.eps x.2) := cdga_eps_homog S k x.2 hxk
          have hmul : S.IsHomog (k + 2) (S.mul (S.eps x.2) e) :=
            S.mul_homog k 2 (S.eps x.2) e heps he
          have hdeg : k + 2 = n + 1 := by rw [hk]
          rw [← hdeg]
          exact hmul
    · dsimp only [twistedS1Diff]
      cases hx.2 with
      | inl hx0 =>
        rw [hx0.2, cdga_d_zero]
        exact S.zero_homog n
      | inr hx1 =>
        rcases hx1 with ⟨k, hk, hxk⟩
        rw [hk]
        exact S.d_homog k x.2 hxk

private def s2Homog (n : Nat) (x : Int × Int) : Prop :=
  match n with
  | 0 => x.2 = 0
  | 2 => x.1 = 0
  | _ => x.1 = 0 ∧ x.2 = 0

private theorem s2Homog_zero (n : Nat) : s2Homog n (0, 0) := by
  cases n with
  | zero => rfl
  | succ n1 =>
    cases n1 with
    | zero => exact ⟨rfl, rfl⟩
    | succ n2 =>
      cases n2 with
      | zero => rfl
      | succ _ => exact ⟨rfl, rfl⟩

private def s2CDGA : CDGA where
  carrier := Int × Int
  zero := (0, 0)
  one := (1, 0)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (-x.1, -x.2)
  mul := fun x y => (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
  d := fun _ => (0, 0)
  eps := fun x => x
  IsHomog := s2Homog
  add_assoc := fun x y z => Prod.ext (Int.add_assoc x.1 y.1 z.1) (Int.add_assoc x.2 y.2 z.2)
  zero_add := fun x => Prod.ext (Int.zero_add x.1) (Int.zero_add x.2)
  add_zero := fun x => Prod.ext (Int.add_zero x.1) (Int.add_zero x.2)
  add_comm := fun x y => Prod.ext (Int.add_comm x.1 y.1) (Int.add_comm x.2 y.2)
  neg_add_cancel := fun x => Prod.ext (Int.add_left_neg x.1) (Int.add_left_neg x.2)
  mul_assoc := fun x y z => by
    apply Prod.ext
    · exact Int.mul_assoc x.1 y.1 z.1
    · dsimp only
      rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
  one_mul := fun x => by
    apply Prod.ext
    · exact Int.one_mul x.1
    · dsimp only
      rw [Int.one_mul, Int.zero_mul, Int.add_zero]
  mul_one := fun x => by
    apply Prod.ext
    · exact Int.mul_one x.1
    · dsimp only
      rw [Int.mul_zero, Int.mul_one, Int.zero_add]
  left_distrib := fun x y z => by
    apply Prod.ext
    · exact Int.mul_add x.1 y.1 z.1
    · dsimp only
      rw [Int.mul_add, Int.mul_add, Int.add_assoc, Int.add_assoc]
      apply congrArg (Int.add (x.1 * y.2))
      rw [← Int.add_assoc (x.1 * z.2), Int.add_comm (x.1 * z.2), Int.add_assoc]
  right_distrib := fun x y z => by
    apply Prod.ext
    · exact Int.add_mul x.1 y.1 z.1
    · change (x.1 + y.1) * z.2 + (x.2 + y.2) * z.1 =
             (x.1 * z.2 + x.2 * z.1) + (y.1 * z.2 + y.2 * z.1)
      rw [Int.add_mul, Int.add_mul, Int.add_assoc, Int.add_assoc]
      apply congrArg (Int.add (x.1 * z.2))
      rw [← Int.add_assoc (y.1 * z.2), Int.add_comm (y.1 * z.2), Int.add_assoc]
  eps_zero := rfl
  eps_one := rfl
  eps_add := fun _ _ => rfl
  eps_mul := fun _ _ => rfl
  eps_invol := fun _ => rfl
  d_add := fun _ _ => rfl
  d_sq := fun _ => rfl
  d_eps := fun _ => rfl
  leibniz := fun x y => by
    apply Prod.ext <;> simp
  zero_homog := s2Homog_zero
  one_homog := rfl
  add_homog := fun n a b ha hb => by
    cases n with
    | zero =>
      change a.2 + b.2 = 0
      rw [ha, hb]
      rfl
    | succ n1 =>
      cases n1 with
      | zero =>
        exact ⟨by rw [ha.1, hb.1]; rfl, by rw [ha.2, hb.2]; rfl⟩
      | succ n2 =>
        cases n2 with
        | zero =>
          change a.1 + b.1 = 0
          rw [ha, hb]
          rfl
        | succ _ =>
          exact ⟨by rw [ha.1, hb.1]; rfl, by rw [ha.2, hb.2]; rfl⟩
  neg_homog := fun n a ha => by
    cases n with
    | zero =>
      change -a.2 = 0
      rw [ha]
      rfl
    | succ n1 =>
      cases n1 with
      | zero =>
        exact ⟨by rw [ha.1]; rfl, by rw [ha.2]; rfl⟩
      | succ n2 =>
        cases n2 with
        | zero =>
          change -a.1 = 0
          rw [ha]
          rfl
        | succ _ =>
          exact ⟨by rw [ha.1]; rfl, by rw [ha.2]; rfl⟩
  mul_homog := fun p q a b ha hb => by
    cases p with
    | zero =>
      cases q with
      | zero =>
        change a.1 * b.2 + a.2 * b.1 = 0
        rw [ha, hb, Int.mul_zero, Int.zero_mul]
        rfl
      | succ q1 =>
        cases q1 with
        | zero =>
          exact ⟨by rw [hb.1, Int.mul_zero], by rw [ha, hb.1, hb.2, Int.mul_zero, Int.zero_mul]; rfl⟩
        | succ q2 =>
          cases q2 with
          | zero =>
            change a.1 * b.1 = 0
            rw [hb, Int.mul_zero]
          | succ _ =>
            exact ⟨by rw [hb.1, Int.mul_zero], by rw [ha, hb.1, hb.2, Int.mul_zero, Int.zero_mul]; rfl⟩
    | succ p1 =>
      cases p1 with
      | zero =>
        have hmul0 : (a.1 * b.1, a.1 * b.2 + a.2 * b.1) = (0, 0) := by
          rw [ha.1, ha.2, Int.zero_mul, Int.zero_mul]; rfl
        rw [hmul0]
        exact s2Homog_zero _
      | succ p2 =>
        cases p2 with
        | zero =>
          cases q with
          | zero =>
            change a.1 * b.1 = 0
            rw [ha, Int.zero_mul]
          | succ q1 =>
            cases q1 with
            | zero =>
              have hmul0 : (a.1 * b.1, a.1 * b.2 + a.2 * b.1) = (0, 0) := by
                rw [ha, hb.1, Int.zero_mul, Int.zero_mul, Int.mul_zero]; rfl
              rw [hmul0]
              exact s2Homog_zero _
            | succ q2 =>
              cases q2 with
              | zero =>
                have hmul0 : (a.1 * b.1, a.1 * b.2 + a.2 * b.1) = (0, 0) := by
                  rw [ha, hb, Int.zero_mul, Int.zero_mul, Int.mul_zero]; rfl
                rw [hmul0]
                exact s2Homog_zero _
              | succ _ =>
                have hmul0 : (a.1 * b.1, a.1 * b.2 + a.2 * b.1) = (0, 0) := by
                  rw [ha, hb.1, Int.zero_mul, Int.zero_mul, Int.mul_zero]; rfl
                rw [hmul0]
                exact s2Homog_zero _
        | succ _ =>
          have hmul0 : (a.1 * b.1, a.1 * b.2 + a.2 * b.1) = (0, 0) := by
            rw [ha.1, ha.2, Int.zero_mul, Int.zero_mul]; rfl
          rw [hmul0]
          exact s2Homog_zero _
  d_homog := fun n _ _ => by
    cases n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n1 =>
      cases n1 with
      | zero => rfl
      | succ _ => exact ⟨rfl, rfl⟩
  eps_homog_even := fun _ _ _ _ => rfl
  eps_homog_odd := fun n a hodd ha => by
    cases n with
    | zero => cases hodd
    | succ n1 =>
      cases n1 with
      | zero =>
        apply Prod.ext
        · rw [ha.1]; rfl
        · rw [ha.2]; rfl
      | succ n2 =>
        cases n2 with
        | zero => cases hodd
        | succ _ =>
          apply Prod.ext
          · rw [ha.1]; rfl
          · rw [ha.2]; rfl
  graded_comm := fun p q a b ha hb => by
    have hcomm : (a.1 * b.1, a.1 * b.2 + a.2 * b.1) = (b.1 * a.1, b.1 * a.2 + b.2 * a.1) := by
      apply Prod.ext
      · exact Int.mul_comm a.1 b.1
      · rw [Int.mul_comm a.1 b.2, Int.mul_comm a.2 b.1, Int.add_comm]
    cases hmod : ((p * q) % 2 == 0) with
    | true => exact hcomm
    | false =>
      have hpq : p % 2 = 1 ∧ q % 2 = 1 := by
        cases Nat.mod_two_eq_zero_or_one p with
        | inl h1 =>
          have hz : (p * q) % 2 = 0 := by rw [Nat.mul_mod, h1, Nat.zero_mul]
          rw [hz] at hmod
          cases hmod
        | inr h1 =>
          cases Nat.mod_two_eq_zero_or_one q with
          | inl h2 =>
            have hz : (p * q) % 2 = 0 := by rw [Nat.mul_mod, h2, Nat.mul_zero]
            rw [hz] at hmod
            cases hmod
          | inr h2 => exact ⟨h1, h2⟩
      have ha0 : a.1 = 0 ∧ a.2 = 0 := by
        cases p with
        | zero => cases hpq.1
        | succ p1 =>
          cases p1 with
          | zero => exact ha
          | succ p2 =>
            cases p2 with
            | zero => cases hpq.1
            | succ _ => exact ha
      rw [ha0.1, ha0.2]
      apply Prod.ext <;> simp

end OMA.S_mo_319308

open OMA.S_mo_319308

theorem OMA.solution : type_of% @OMA.S_mo_319308.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S M N f n
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      refine ⟨f.map_homog n x hx.1, ?_⟩
      rw [← f.map_d, hx.2, hom_map_zero]
    · intro x hx
      refine ⟨f.map_homog n x hx.1, ?_⟩
      cases hx.2 with
      | inl hx0 => exact Or.inl ⟨hx0.1, by rw [hx0.2, hom_map_zero]⟩
      | inr hx1 =>
        rcases hx1 with ⟨k, hk, y, hy, hdy⟩
        exact Or.inr ⟨k, hk, f.toFun y, f.map_homog k y hy, by rw [← f.map_d, hdy]⟩
    · intro x y hxy
      refine ⟨⟨f.map_homog n x hxy.1.1, by rw [← f.map_d, hxy.1.2, hom_map_zero]⟩,
              ⟨f.map_homog n y hxy.2.1.1, by rw [← f.map_d, hxy.2.1.2, hom_map_zero]⟩, ?_⟩
      rw [← hom_map_neg, ← f.map_add]
      refine ⟨f.map_homog n _ hxy.2.2.1, ?_⟩
      cases hxy.2.2.2 with
      | inl h0 => exact Or.inl ⟨h0.1, by rw [h0.2, hom_map_zero]⟩
      | inr h1 =>
        rcases h1 with ⟨k, hk, u, hu, hdu⟩
        exact Or.inr ⟨k, hk, f.toFun u, f.map_homog k u hu, by rw [← f.map_d, hdu]⟩
  · intro S M p q a a' x x' ha hx
    refine ⟨⟨M.smul_homog p q a x ha.1.1 hx.1.1, ?_⟩,
            ⟨M.smul_homog p q a' x' ha.2.1.1 hx.2.1.1, ?_⟩, ?_⟩
    · rw [M.leibniz, ha.1.2, hx.1.2, mod_zero_smul, mod_smul_zero, M.add_zero]
    · rw [M.leibniz, ha.2.1.2, hx.2.1.2, mod_zero_smul, mod_smul_zero, M.add_zero]
    · have hdecomp : M.add (M.smul a x) (M.neg (M.smul a' x')) =
          M.add (M.smul (S.add a (S.neg a')) x) (M.smul a' (M.add x (M.neg x'))) := by
        rw [M.add_smul, mod_neg_smul, M.smul_add, mod_smul_neg, M.add_assoc,
          ← M.add_assoc (M.neg (M.smul a' x)), M.neg_add_cancel, M.zero_add]
      rw [hdecomp]
      apply modCoboundary_add M (p + q)
      · cases ha.2.2.2 with
        | inl ha0 =>
          rw [ha0.2, mod_zero_smul]
          exact modCoboundary_zero M (p + q)
        | inr ha1 =>
          rcases ha1 with ⟨k, hk, u, hu, hdu⟩
          refine ⟨M.smul_homog p q _ x ha.2.2.1 hx.1.1,
            Or.inr ⟨k + q, ?_, M.smul u x, M.smul_homog k q u x hu hx.1.1, ?_⟩⟩
          · rw [hk, Nat.succ_add]
          · rw [M.leibniz, hdu, hx.1.2, mod_smul_zero, M.add_zero]
      · cases hx.2.2.2 with
        | inl hx0 =>
          rw [hx0.2, mod_smul_zero]
          exact modCoboundary_zero M (p + q)
        | inr hx1 =>
          rcases hx1 with ⟨l, hl, v, hv, hdv⟩
          refine ⟨M.smul_homog p q a' _ ha.2.1.1 hx.2.2.1,
            Or.inr ⟨p + l, ?_, M.smul (S.eps a') v,
              M.smul_homog p l (S.eps a') v (cdga_eps_homog S p a' ha.2.1.1) hv, ?_⟩⟩
          · rw [hl]; rfl
          · rw [M.leibniz, S.d_eps, ha.2.1.2, S.eps_zero, S.eps_invol, hdv]
            have hneg0 : S.neg S.zero = S.zero := by
              apply cdga_add_left_cancel S (a := S.zero)
              rw [S.add_comm, S.neg_add_cancel, S.add_zero]
            rw [hneg0, mod_zero_smul, M.zero_add]
  · intro S e he
    constructor
    · constructor
      · intro hsq
        have h1 := congrArg Prod.fst (hsq (S.zero, S.one))
        rw [twistedS1Diff_sq, S.one_mul] at h1
        exact h1
      · intro hde x
        rw [twistedS1Diff_sq, hde, cdga_mul_zero]
    · intro hde
      exact ⟨twistedS1Mod S e he hde, rfl, rfl, fun _ _ => rfl, fun _ => rfl,
        fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
  · intro S e1 e2 he1 he2
    constructor
    · rintro ⟨c, hc, hcomm⟩
      refine ⟨he1, he2, S.add_homog 2 e1 (S.neg e2) he1.1 (S.neg_homog 2 e2 he2.1),
        Or.inr ⟨1, rfl, c, hc, ?_⟩⟩
      have h1 := congrArg Prod.fst (hcomm (S.zero, S.one))
      simp only [twistedS1Diff, gaugeMap, cdga_d_zero, cdga_d_one, cdga_zero_mul, S.one_mul,
        S.zero_add, S.eps_one, S.add_zero] at h1
      apply cdga_add_left_cancel S (a := e2)
      rw [S.add_comm e2 (S.d c), h1, S.add_comm e2, S.add_assoc, S.neg_add_cancel, S.add_zero]
    · intro hcoh
      cases hcoh.2.2.2 with
      | inl h0 => cases h0.1
      | inr h1 =>
        rcases h1 with ⟨k, hk, c, hc, hdc⟩
        have hk1 : k = 1 := Nat.succ.inj hk.symm
        subst hk1
        refine ⟨c, hc, fun x => ?_⟩
        have he1eq : S.add (S.d c) e2 = e1 := by
          rw [hdc, S.add_assoc, S.neg_add_cancel, S.add_zero]
        simp only [twistedS1Diff, gaugeMap, S.d_add, S.leibniz]
        apply Prod.ext
        · rw [S.add_assoc (S.d x.1), S.add_assoc (S.mul (S.d x.2) c),
            ← S.left_distrib (S.eps x.2) (S.d c) e2, he1eq,
            S.add_comm (S.mul (S.d x.2) c) (S.mul (S.eps x.2) e1), ← S.add_assoc]
        · rfl
  · have hx_hom : s2CDGA.IsHomog 2 (0, 1) := rfl
    have hx_d : s2CDGA.d (0, 1) = s2CDGA.zero := rfl
    have h0_hom : s2CDGA.IsHomog 2 s2CDGA.zero := rfl
    have h0_d : s2CDGA.d s2CDGA.zero = s2CDGA.zero := rfl
    let M0 := twistedS1Mod s2CDGA s2CDGA.zero h0_hom h0_d
    let Mx := twistedS1Mod s2CDGA (0, 1) hx_hom hx_d
    have hMx_vanish : ∀ m, IsModCocycle Mx 2 m → IsModCoboundary Mx 2 m := by
      intro m hm
      refine ⟨hm.1, Or.inr ⟨1, rfl, ((0, 0), (m.1.2, 0)), ?_, ?_⟩⟩
      · exact ⟨⟨rfl, rfl⟩, Or.inr ⟨0, rfl, rfl⟩⟩
      · have h1 : m.1.1 = 0 := hm.1.1
        have h2 : m.2.1 = 0 ∧ m.2.2 = 0 := by
          cases hm.1.2 with
          | inl h0 => cases h0.1
          | inr h1' =>
            rcases h1' with ⟨k, hk, hk2⟩
            have hk1 : k = 1 := Nat.succ.inj hk.symm
            subst hk1
            exact hk2
        apply Prod.ext
        · apply Prod.ext
          · change (0 : Int) + (m.1.2 * 0) = m.1.1
            rw [Int.mul_zero, h1]; rfl
          · change (0 : Int) + (m.1.2 * 1 + 0 * 0) = m.1.2
            rw [Int.mul_one, Int.zero_mul, Int.add_zero, Int.zero_add]
        · apply Prod.ext
          · exact h2.1.symm
          · exact h2.2.symm
    let m0 : M0.carrier := ((0, 1), (0, 0))
    have hm0_coc : IsModCocycle M0 2 m0 := by
      refine ⟨⟨rfl, Or.inr ⟨1, rfl, ⟨rfl, rfl⟩⟩⟩, ?_⟩
      apply Prod.ext <;> apply Prod.ext <;> rfl
    have hm0_not_cob : ¬ IsModCoboundary M0 2 m0 := by
      intro hcob
      cases hcob.2 with
      | inl h0 => cases h0.1
      | inr h1 =>
        rcases h1 with ⟨k, _, y, _, hdy⟩
        have hval := congrArg (fun z => z.1.2) hdy
        change (0 : Int) + (y.2.1 * 0 + y.2.2 * 0) = 1 at hval
        rw [Int.mul_zero, Int.mul_zero] at hval
        cases hval
    refine ⟨s2CDGA, (0, 1), M0, Mx, ⟨hx_hom, hx_d⟩,
      ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩,
      ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩,
      hMx_vanish, ⟨m0, hm0_coc, hm0_not_cob⟩, ?_⟩
    intro f
    refine ⟨m0, hm0_coc, hm0_not_cob, hMx_vanish (f.toFun m0) ?_⟩
    exact ⟨f.map_homog 2 m0 hm0_coc.1, by rw [← f.map_d, hm0_coc.2, hom_map_zero]⟩
