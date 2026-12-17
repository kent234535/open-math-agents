import OMAStatements.S_mo_328197

namespace OMA.S_mo_328197

/-! ### Section 1: Ordered Field, Integer Sum, and Torsion Circle Helpers -/

private theorem of_add_zero (F : OrderedField) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem of_add_left_cancel (F : OrderedField) {a b c : F.Carrier}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem of_mul_zero (F : OrderedField) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  apply of_add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, of_add_zero]

private theorem of_zero_mul (F : OrderedField) (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, of_mul_zero]

private theorem of_neg_mul_neg (F : OrderedField) (a b : F.Carrier) :
    F.mul (F.neg a) (F.neg b) = F.mul a b := by
  have h1 : F.add (F.mul a b) (F.mul a (F.neg b)) = F.zero := by
    rw [← F.left_distrib, F.add_neg, of_mul_zero]
  have h2 : F.add (F.mul (F.neg a) (F.neg b)) (F.mul a (F.neg b)) = F.zero := by
    rw [F.mul_comm (F.neg a), F.mul_comm a, ← F.left_distrib, F.add_comm (F.neg a) a, F.add_neg, of_mul_zero]
  apply of_add_left_cancel F (a := F.mul a (F.neg b))
  rw [F.add_comm _ (F.mul (F.neg a) (F.neg b)), F.add_comm _ (F.mul a b), h2, h1]

private theorem of_lt_neg_of_lt_zero (F : OrderedField) {a : F.Carrier}
    (h : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have h1 := F.add_lt_add_left (F.neg a) a F.zero h
  rw [F.add_comm (F.neg a) a, F.add_neg, of_add_zero] at h1
  exact h1

private theorem of_zero_lt_one (F : OrderedField) : F.lt F.zero F.one := by
  rcases F.lt_trichotomy F.zero F.one with h | h | h
  · exact h
  · exact absurd h F.zero_ne_one
  · have hpos := of_lt_neg_of_lt_zero F h
    have hmul := F.mul_pos (F.neg F.one) (F.neg F.one) hpos hpos
    rw [of_neg_mul_neg, F.one_mul] at hmul
    exact absurd (F.lt_trans F.zero F.one F.zero hmul h) (F.lt_irrefl F.zero)

private theorem of_ofNat_pos (F : OrderedField) : ∀ n : Nat, 0 < n → F.lt F.zero (ofNat F n)
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by
    show F.lt F.zero (F.add F.zero F.one)
    rw [F.zero_add]; exact of_zero_lt_one F
  | n + 2, _ => by
    show F.lt F.zero (F.add (ofNat F (n + 1)) F.one)
    have h1 := of_ofNat_pos F (n + 1) (Nat.succ_pos n)
    have h2 := F.add_lt_add_left (ofNat F (n + 1)) F.zero F.one (of_zero_lt_one F)
    rw [of_add_zero] at h2
    exact F.lt_trans F.zero (ofNat F (n + 1)) _ h1 h2

private theorem of_ofInt_ne_zero (F : OrderedField) (k : Int) (hk : k ≠ 0) :
    ofInt F k ≠ F.zero := by
  cases k with
  | ofNat n =>
    have hn : 0 < n := by cases n with | zero => exact absurd rfl hk | succ _ => exact Nat.succ_pos _
    have hpos := of_ofNat_pos F n hn
    intro heq
    exact F.lt_irrefl F.zero (heq ▸ hpos)
  | negSucc n =>
    have hpos := of_ofNat_pos F (n + 1) (Nat.succ_pos n)
    intro heq
    have hneg : F.neg (ofNat F (n + 1)) = F.zero := heq
    have h0 : ofNat F (n + 1) = F.zero := by
      have h1 := F.add_neg (ofNat F (n + 1))
      rw [hneg, of_add_zero] at h1
      exact h1
    exact F.lt_irrefl F.zero (h0 ▸ hpos)

private theorem of_solve_linear (F : OrderedField) {a b : F.Carrier} (ha : a ≠ F.zero) :
    F.add (F.mul a (F.mul (F.inv a) (F.neg b))) b = F.zero := by
  rw [← F.mul_assoc, F.mul_inv_cancel a ha, F.one_mul, F.add_comm, F.add_neg]

private theorem isIntRat_zero : IsIntRat ratZero := ⟨0, rfl⟩

private theorem isIntRat_add {p q : RatPair} (hp : IsIntRat p) (hq : IsIntRat q) :
    IsIntRat (ratAdd p q) := by
  rcases hp with ⟨kp, hkp⟩
  rcases hq with ⟨kq, hkq⟩
  refine ⟨kp + kq, ?_⟩
  show p.num * (q.den : Int) + q.num * (p.den : Int) = (kp + kq) * ((p.den * q.den : Nat) : Int)
  rw [hkp, hkq, Int.natCast_mul, Int.add_mul]
  have h1 : kp * (p.den : Int) * (q.den : Int) = kp * ((p.den : Int) * (q.den : Int)) := Int.mul_assoc _ _ _
  have h2 : kq * (q.den : Int) * (p.den : Int) = kq * ((p.den : Int) * (q.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (q.den : Int) (p.den : Int)]
  rw [h1, h2]

private theorem isIntRat_mulInt (c : Int) {q : RatPair} (hq : IsIntRat q) :
    IsIntRat (ratMulInt c q) := by
  rcases hq with ⟨k, hk⟩
  refine ⟨c * k, ?_⟩
  show c * q.num = (c * k) * (q.den : Int)
  rw [hk, Int.mul_assoc]

private theorem isIntRat_add_cancel_left {p q : RatPair}
    (hp : IsIntRat p) (hpq : IsIntRat (ratAdd p q)) : IsIntRat q := by
  rcases hp with ⟨kp, hkp⟩
  rcases hpq with ⟨k, hk⟩
  refine ⟨k - kp, ?_⟩
  have hpd : (p.den : Int) ≠ 0 := by have := p.den_pos; omega
  have heq : q.num * (p.den : Int) = ((k - kp) * (q.den : Int)) * (p.den : Int) := by
    have h1 : p.num * (q.den : Int) + q.num * (p.den : Int) = k * ((p.den : Int) * (q.den : Int)) := by
      simpa [ratAdd, Int.natCast_mul] using hk
    rw [hkp] at h1
    have h2 : kp * (p.den : Int) * (q.den : Int) = (kp * (q.den : Int)) * (p.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (p.den : Int) (q.den : Int), ← Int.mul_assoc]
    have h3 : k * ((p.den : Int) * (q.den : Int)) = (k * (q.den : Int)) * (p.den : Int) := by
      rw [Int.mul_comm (p.den : Int) (q.den : Int), ← Int.mul_assoc]
    rw [h2, h3] at h1
    rw [Int.sub_mul, Int.sub_mul]
    omega
  exact Int.eq_of_mul_eq_mul_right hpd heq

private theorem isIntRat_add_cancel_right {p q : RatPair}
    (hq : IsIntRat q) (hpq : IsIntRat (ratAdd p q)) : IsIntRat p := by
  have hpq' : IsIntRat (ratAdd q p) := by
    rcases hpq with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    show q.num * (p.den : Int) + p.num * (q.den : Int) = k * ((q.den * p.den : Nat) : Int)
    have h1 : p.num * (q.den : Int) + q.num * (p.den : Int) = k * ((p.den : Int) * (q.den : Int)) := by
      simpa [ratAdd, Int.natCast_mul] using hk
    rw [Int.natCast_mul, Int.mul_comm (q.den : Int) (p.den : Int), Int.add_comm]
    exact h1
  exact isIntRat_add_cancel_left hq hpq'

private theorem finSumRat_all_int : ∀ {n : Nat} (f : Fin n → RatPair),
    (∀ i, IsIntRat (f i)) → IsIntRat (finSumRat f)
  | 0, _, _ => isIntRat_zero
  | m + 1, f, hf =>
    isIntRat_add (finSumRat_all_int (fun i : Fin m => f i.castSucc) (fun i => hf i.castSucc))
      (hf ⟨m, Nat.lt_succ_self m⟩)

private theorem finSumRat_single_int : ∀ {n : Nat} (f : Fin n → RatPair) (i0 : Fin n),
    (∀ i, i ≠ i0 → IsIntRat (f i)) → (IsIntRat (finSumRat f) ↔ IsIntRat (f i0))
  | 0, _, i0, _ => Fin.elim0 i0
  | m + 1, f, i0, hf => by
    by_cases hlast : i0.val = m
    · have hi0 : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      subst hi0
      have hpre : IsIntRat (finSumRat (fun i : Fin m => f i.castSucc)) :=
        finSumRat_all_int _ (fun i => hf i.castSucc (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)))
      exact ⟨isIntRat_add_cancel_left hpre, isIntRat_add hpre⟩
    · have hlt : i0.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) hlast
      let j0 : Fin m := ⟨i0.val, hlt⟩
      have hj0 : j0.castSucc = i0 := Fin.ext rfl
      have hlast_int : IsIntRat (f ⟨m, Nat.lt_succ_self m⟩) :=
        hf ⟨m, Nat.lt_succ_self m⟩ (fun h => hlast (congrArg Fin.val h).symm)
      have hih := finSumRat_single_int (fun i : Fin m => f i.castSucc) j0
        (fun i hi => hf i.castSucc (fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))))
      rw [hj0] at hih
      exact ⟨fun h => hih.mp (isIntRat_add_cancel_right hlast_int h),
             fun h => isIntRat_add (hih.mpr h) hlast_int⟩

private theorem finSumRat_pair_int : ∀ {n : Nat} (f : Fin n → RatPair) (i0 i1 : Fin n),
    i0 ≠ i1 → (∀ i, i ≠ i0 → i ≠ i1 → IsIntRat (f i)) →
    IsIntRat (ratAdd (f i0) (f i1)) → IsIntRat (finSumRat f)
  | 0, _, i0, _, _, _, _ => Fin.elim0 i0
  | m + 1, f, i0, i1, hne, hf, hpair => by
    by_cases h0 : i0.val = m
    · have hi0 : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext h0
      subst hi0
      have h1lt : i1.val < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i1.isLt) (fun h => hne (Fin.ext h.symm))
      let j1 : Fin m := ⟨i1.val, h1lt⟩
      have hj1 : j1.castSucc = i1 := Fin.ext rfl
      -- Need finSumRat prefix + f last is int; show prefix - f i1 is int!
      -- Easier: split prefix at j1 using an auxiliary lemma
      have hsum_eq : ∀ {k : Nat} (g : Fin k → RatPair) (j : Fin k) (r : RatPair),
          (∀ x, x ≠ j → IsIntRat (g x)) → IsIntRat (ratAdd (g j) r) →
          IsIntRat (ratAdd (finSumRat g) r) := by
        intro k
        induction k with
        | zero => intro _ j; exact Fin.elim0 j
        | succ k' ih =>
          intro g j r hg hgr
          by_cases hjm : j.val = k'
          · have hj : j = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext hjm
            subst hj
            have hpre := finSumRat_all_int (fun x : Fin k' => g x.castSucc)
              (fun x => hg x.castSucc (fun h => Nat.ne_of_lt x.isLt (congrArg Fin.val h)))
            -- ratAdd (ratAdd pre (g last)) r is int because pre is int and ratAdd (g last) r is int
            rcases hpre with ⟨kp, hkp⟩
            rcases hgr with ⟨kr, hkr⟩
            refine ⟨kp + kr, ?_⟩
            show ((finSumRat (fun x : Fin k' => g x.castSucc)).num * ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) +
                  (g ⟨k', Nat.lt_succ_self k'⟩).num * ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int)) * (r.den : Int) +
                 r.num * (((finSumRat (fun x : Fin k' => g x.castSucc)).den * (g ⟨k', Nat.lt_succ_self k'⟩).den : Nat) : Int) =
                 (kp + kr) * ((((finSumRat (fun x : Fin k' => g x.castSucc)).den * (g ⟨k', Nat.lt_succ_self k'⟩).den) * r.den : Nat) : Int)
            have hgr' : (g ⟨k', Nat.lt_succ_self k'⟩).num * (r.den : Int) + r.num * ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) =
                kr * (((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) * (r.den : Int)) := by
              simpa [ratAdd, Int.natCast_mul] using hkr
            rw [hkp, Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
            have hA : kp * ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) * (r.den : Int) =
                kp * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) * (r.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
            have hB : (g ⟨k', Nat.lt_succ_self k'⟩).num *
                ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) * (r.den : Int) +
                r.num * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int)) =
                ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).num * (r.den : Int) +
                   r.num * ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int)) := by
              rw [Int.mul_add]
              have t1 : (g ⟨k', Nat.lt_succ_self k'⟩).num *
                  ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) * (r.den : Int) =
                  ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).num * (r.den : Int)) := by
                rw [Int.mul_comm (g ⟨k', Nat.lt_succ_self k'⟩).num, Int.mul_assoc]
              have t2 : r.num * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int)) =
                  ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  (r.num * ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int)) := by
                rw [← Int.mul_assoc, Int.mul_comm r.num, Int.mul_assoc]
              rw [t1, t2]
            rw [Int.add_assoc, hA, hB, hgr']
            have hC : ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                (kr * (((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) * (r.den : Int))) =
                kr * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) * (r.den : Int)) := by
              rw [Int.mul_left_comm, ← Int.mul_assoc ((finSumRat _).den : Int)]
            rw [hC, Int.natCast_mul]
          · have hjlt : j.val < k' := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjm
            have hlast_g : IsIntRat (g ⟨k', Nat.lt_succ_self k'⟩) :=
              hg ⟨k', Nat.lt_succ_self k'⟩ (fun h => hjm (congrArg Fin.val h).symm)
            have hsub := ih (fun x : Fin k' => g x.castSucc) ⟨j.val, hjlt⟩ r
              (fun x hx => hg x.castSucc (fun h => hx (Fin.ext (by simpa using congrArg Fin.val h)))) hgr
            rcases hsub with ⟨ks, hks⟩
            rcases hlast_g with ⟨kl, hkl⟩
            refine ⟨ks + kl, ?_⟩
            show ((finSumRat (fun x : Fin k' => g x.castSucc)).num * ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) +
                  (g ⟨k', Nat.lt_succ_self k'⟩).num * ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int)) * (r.den : Int) +
                 r.num * (((finSumRat (fun x : Fin k' => g x.castSucc)).den * (g ⟨k', Nat.lt_succ_self k'⟩).den : Nat) : Int) =
                 (ks + kl) * ((((finSumRat (fun x : Fin k' => g x.castSucc)).den * (g ⟨k', Nat.lt_succ_self k'⟩).den) * r.den : Nat) : Int)
            have hks' : (finSumRat (fun x : Fin k' => g x.castSucc)).num * (r.den : Int) +
                r.num * ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) =
                ks * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) * (r.den : Int)) := by
              simpa [ratAdd, Int.natCast_mul] using hks
            rw [hkl, Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
            have hS : (finSumRat (fun x : Fin k' => g x.castSucc)).num *
                ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) * (r.den : Int) +
                r.num * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int)) =
                ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) *
                  ((finSumRat (fun x : Fin k' => g x.castSucc)).num * (r.den : Int) +
                   r.num * ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int)) := by
              rw [Int.mul_add]
              have t1 : (finSumRat (fun x : Fin k' => g x.castSucc)).num *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) * (r.den : Int) =
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) *
                  ((finSumRat (fun x : Fin k' => g x.castSucc)).num * (r.den : Int)) := by
                rw [Int.mul_comm (finSumRat _).num, Int.mul_assoc]
              have t2 : r.num * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int)) =
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) *
                  (r.num * ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int)) := by
                rw [Int.mul_comm ((finSumRat _).den : Int), ← Int.mul_assoc, Int.mul_comm r.num, Int.mul_assoc]
              rw [t1, t2]
            have hL : kl * ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) *
                ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) * (r.den : Int) =
                kl * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) * (r.den : Int)) := by
              rw [Int.mul_assoc kl, Int.mul_assoc kl,
                  Int.mul_comm ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) ((finSumRat _).den : Int)]
            have hrearr :
                (finSumRat (fun x : Fin k' => g x.castSucc)).num *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) * (r.den : Int) +
                kl * ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) *
                  ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) * (r.den : Int) +
                r.num * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int)) =
                ((finSumRat (fun x : Fin k' => g x.castSucc)).num *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) * (r.den : Int) +
                 r.num * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int))) +
                kl * ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) *
                  ((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) * (r.den : Int) := by
              omega
            rw [hrearr, hS, hks', hL]
            have hC : ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) *
                (ks * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) * (r.den : Int))) =
                ks * (((finSumRat (fun x : Fin k' => g x.castSucc)).den : Int) *
                  ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) * (r.den : Int)) := by
              rw [Int.mul_left_comm ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int) ks,
                  Int.mul_left_comm ((g ⟨k', Nat.lt_succ_self k'⟩).den : Int),
                  ← Int.mul_assoc ((finSumRat _).den : Int)]
            rw [hC, Int.natCast_mul]
      have hpair' : IsIntRat (ratAdd (f i1) (f ⟨m, Nat.lt_succ_self m⟩)) := by
        rcases hpair with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have h1 : (f ⟨m, Nat.lt_succ_self m⟩).num * ((f i1).den : Int) +
            (f i1).num * ((f ⟨m, Nat.lt_succ_self m⟩).den : Int) =
            k * (((f ⟨m, Nat.lt_succ_self m⟩).den : Int) * ((f i1).den : Int)) := by
          simpa [ratAdd, Int.natCast_mul] using hk
        show (f i1).num * ((f ⟨m, Nat.lt_succ_self m⟩).den : Int) +
            (f ⟨m, Nat.lt_succ_self m⟩).num * ((f i1).den : Int) =
            k * (((f i1).den * (f ⟨m, Nat.lt_succ_self m⟩).den : Nat) : Int)
        rw [Int.natCast_mul, Int.mul_comm ((f i1).den : Int), Int.add_comm]
        exact h1
      exact hsum_eq (fun i : Fin m => f i.castSucc) j1 (f ⟨m, Nat.lt_succ_self m⟩)
        (fun i hi => hf i.castSucc
          (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h))
          (fun h => hi (Fin.ext (by simpa [j1] using congrArg Fin.val h))))
        (by rw [hj1]; exact hpair')
    · by_cases h1 : i1.val = m
      · have hpair' : IsIntRat (ratAdd (f i1) (f i0)) := by
          rcases hpair with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have h1' : (f i0).num * ((f i1).den : Int) + (f i1).num * ((f i0).den : Int) =
              k * (((f i0).den : Int) * ((f i1).den : Int)) := by
            simpa [ratAdd, Int.natCast_mul] using hk
          show (f i1).num * ((f i0).den : Int) + (f i0).num * ((f i1).den : Int) =
              k * (((f i1).den * (f i0).den : Nat) : Int)
          rw [Int.natCast_mul, Int.mul_comm ((f i1).den : Int), Int.add_comm]
          exact h1'
        exact finSumRat_pair_int f i1 i0 (Ne.symm hne) (fun i hi1 hi0 => hf i hi0 hi1) hpair'
      · have h0lt : i0.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) h0
        have h1lt : i1.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i1.isLt) h1
        have hlast_int : IsIntRat (f ⟨m, Nat.lt_succ_self m⟩) :=
          hf ⟨m, Nat.lt_succ_self m⟩
            (fun h => h0 (congrArg Fin.val h).symm)
            (fun h => h1 (congrArg Fin.val h).symm)
        have hpre := finSumRat_pair_int (fun i : Fin m => f i.castSucc) ⟨i0.val, h0lt⟩ ⟨i1.val, h1lt⟩
          (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
          (fun i hi0 hi1 => hf i.castSucc
            (fun h => hi0 (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun h => hi1 (Fin.ext (by simpa using congrArg Fin.val h))))
          hpair
        exact isIntRat_add hpre hlast_int

private theorem not_isIntRat_unit (d : Nat) (hd : 2 ≤ d) :
    ¬ IsIntRat ⟨1, d, by omega⟩ := by
  rintro ⟨k, hk⟩
  have h1 : (1 : Int) = k * (d : Int) := hk
  have hd2 : (2 : Int) ≤ (d : Int) := by omega
  by_cases hk0 : k = 0
  · rw [hk0] at h1; omega
  · by_cases hkpos : 0 < k
    · have : k * (d : Int) ≥ 1 * 2 := by
        have h1a : 1 ≤ k := by omega
        have := Int.mul_le_mul h1a hd2 (by omega) (by omega)
        exact this
      omega
    · have hkneg : k ≤ -1 := by omega
      have : (-k) * (d : Int) ≥ 1 * 2 := by
        have h1a : 1 ≤ -k := by omega
        exact Int.mul_le_mul h1a hd2 (by omega) (by omega)
      have hneg : k * (d : Int) = -((-k) * (d : Int)) := by rw [Int.neg_mul, Int.neg_neg]
      omega

private def of_decEq (F : OrderedField) (a b : F.Carrier) : Decidable (a = b) :=
  match F.decLt a b, F.decLt b a with
  | isTrue h, _ => isFalse (fun heq => F.lt_irrefl _ (heq ▸ h))
  | _, isTrue h => isFalse (fun heq => F.lt_irrefl _ (heq ▸ h))
  | isFalse h1, isFalse h2 =>
    isTrue (match F.lt_trichotomy a b with
      | Or.inl h => absurd h h1
      | Or.inr (Or.inl heq) => heq
      | Or.inr (Or.inr h) => absurd h h2)

/-! ### Section 2: Part 1 — First-Principles Smoothness Criterion -/

private theorem part1_smooth (F : OrderedField) (D : HypertoricDatum4 F) :
    IsSmooth4 D ↔
      (∀ i, D.u i = 0 → D.lam i ≠ F.zero) ∧
      (∀ i, D.u i ≠ 0 → D.u i = 1 ∨ D.u i = -1) ∧
      (∀ i j, i ≠ j → D.u i ≠ 0 → D.u j ≠ 0 →
        ∀ x, ¬ (onHyperplane D i x ∧ onHyperplane D j x)) := by
  constructor
  · intro hsm
    have hloop : ∀ i, D.u i = 0 → D.lam i ≠ F.zero := by
      intro i hui hlam
      let S : Fin D.n → Prop := fun j => j = i
      have hreal : IsRealizable D S := by
        refine ⟨F.zero, fun j hj => ?_⟩
        have hj' : j = i := hj
        subst hj'
        unfold onHyperplane
        rw [hui, hlam]
        show F.add (F.mul F.zero F.zero) F.zero = F.zero
        rw [of_mul_zero, F.zero_add]
      let half : RatPair := ⟨1, 2, by omega⟩
      let t : Fin D.n → RatPair := fun j => if j = i then half else ratZero
      have hstab : InStabilizer D S t := by
        constructor
        · intro j hj
          have hne : j ≠ i := hj
          show IsIntRat (if j = i then half else ratZero)
          rw [if_neg hne]; exact isIntRat_zero
        · apply finSumRat_all_int
          intro j
          by_cases hji : j = i
          · subst hji
            show IsIntRat (ratMulInt (D.u j) (if j = j then half else ratZero))
            rw [if_pos rfl, hui]
            exact ⟨0, rfl⟩
          · show IsIntRat (ratMulInt (D.u j) (if j = i then half else ratZero))
            rw [if_neg hji]
            exact isIntRat_mulInt _ isIntRat_zero
      have hint := hsm S hreal t hstab i
      have hti : t i = half := if_pos rfl
      rw [hti] at hint
      exact not_isIntRat_unit 2 (Nat.le_refl 2) hint
    have hunim : ∀ i, D.u i ≠ 0 → D.u i = 1 ∨ D.u i = -1 := by
      intro i hui
      by_cases h1 : D.u i = 1
      · exact Or.inl h1
      · by_cases hm1 : D.u i = -1
        · exact Or.inr hm1
        · exfalso
          let d : Nat := (D.u i).natAbs
          have hd2 : 2 ≤ d := by omega
          let S : Fin D.n → Prop := fun j => j = i
          have hreal : IsRealizable D S := by
            refine ⟨F.mul (F.inv (ofInt F (D.u i))) (F.neg (D.lam i)), fun j hj => ?_⟩
            have hj' : j = i := hj
            subst hj'
            exact of_solve_linear F (of_ofInt_ne_zero F (D.u j) hui)
          let step : RatPair := ⟨1, d, by omega⟩
          let t : Fin D.n → RatPair := fun j => if j = i then step else ratZero
          have hstab : InStabilizer D S t := by
            constructor
            · intro j hj
              show IsIntRat (if j = i then step else ratZero)
              rw [if_neg hj]; exact isIntRat_zero
            · apply (finSumRat_single_int (fun j => ratMulInt (D.u j) (t j)) i ?_).mpr
              · show IsIntRat (ratMulInt (D.u i) (if i = i then step else ratZero))
                rw [if_pos rfl]
                by_cases hpos : 0 ≤ D.u i
                · refine ⟨1, ?_⟩
                  show D.u i * 1 = 1 * (d : Int)
                  omega
                · refine ⟨-1, ?_⟩
                  show D.u i * 1 = (-1) * (d : Int)
                  omega
              · intro j hji
                show IsIntRat (ratMulInt (D.u j) (if j = i then step else ratZero))
                rw [if_neg hji]
                exact isIntRat_mulInt _ isIntRat_zero
          have hint := hsm S hreal t hstab i
          have hti : t i = step := if_pos rfl
          rw [hti] at hint
          exact not_isIntRat_unit d hd2 hint
    have hdisj : ∀ i j, i ≠ j → D.u i ≠ 0 → D.u j ≠ 0 →
        ∀ x, ¬ (onHyperplane D i x ∧ onHyperplane D j x) := by
      intro i j hne hui huj x ⟨hxi, hxj⟩
      let S : Fin D.n → Prop := fun k => k = i ∨ k = j
      have hreal : IsRealizable D S := by
        refine ⟨x, fun k hk => ?_⟩
        rcases hk with rfl | rfl
        · exact hxi
        · exact hxj
      let half : RatPair := ⟨1, 2, by omega⟩
      let t : Fin D.n → RatPair := fun k => if k = i ∨ k = j then half else ratZero
      have hstab : InStabilizer D S t := by
        constructor
        · intro k hk
          show IsIntRat (if k = i ∨ k = j then half else ratZero)
          rw [if_neg hk]; exact isIntRat_zero
        · apply finSumRat_pair_int (fun k => ratMulInt (D.u k) (t k)) i j hne
          · intro k hki hkj
            have hnot : ¬ (k = i ∨ k = j) := fun h => h.elim hki hkj
            show IsIntRat (ratMulInt (D.u k) (if k = i ∨ k = j then half else ratZero))
            rw [if_neg hnot]; exact isIntRat_mulInt _ isIntRat_zero
          · have hti : t i = half := if_pos (Or.inl rfl)
            have htj : t j = half := if_pos (Or.inr rfl)
            rw [hti, htj]
            rcases hunim i hui with hi | hi <;> rcases hunim j huj with hj | hj
            · rw [hi, hj]; exact ⟨1, rfl⟩
            · rw [hi, hj]; exact ⟨0, rfl⟩
            · rw [hi, hj]; exact ⟨0, rfl⟩
            · rw [hi, hj]; exact ⟨-1, rfl⟩
      have hint := hsm S hreal t hstab i
      have hti : t i = half := if_pos (Or.inl rfl)
      rw [hti] at hint
      exact not_isIntRat_unit 2 (Nat.le_refl 2) hint
    exact ⟨hloop, hunim, hdisj⟩
  · rintro ⟨hloop, hunim, hdisj⟩ S ⟨x, hx⟩ t ⟨htout, htsum⟩ i
    cases of_decEq F (F.add (F.mul (ofInt F (D.u i)) x) (D.lam i)) F.zero with
    | isTrue hxi =>
      have hui : D.u i ≠ 0 := by
        intro hz
        have hlam0 : D.lam i = F.zero := by
          rw [hz] at hxi
          change F.add (F.mul F.zero x) (D.lam i) = F.zero at hxi
          rw [of_zero_mul, F.zero_add] at hxi
          exact hxi
        exact hloop i hz hlam0
      have hother : ∀ j, j ≠ i → IsIntRat (ratMulInt (D.u j) (t j)) := by
        intro j hji
        have hnotSj : ¬ S j := by
          intro hSj
          have hxj : onHyperplane D j x := hx j hSj
          have huj : D.u j ≠ 0 := by
            intro hz
            have hlam0 : D.lam j = F.zero := by
              unfold onHyperplane at hxj
              rw [hz] at hxj
              change F.add (F.mul F.zero x) (D.lam j) = F.zero at hxj
              rw [of_zero_mul, F.zero_add] at hxj
              exact hxj
            exact hloop j hz hlam0
          exact hdisj i j (Ne.symm hji) hui huj x ⟨hxi, hxj⟩
        exact isIntRat_mulInt (D.u j) (htout j hnotSj)
      have hsingle := (finSumRat_single_int (fun j => ratMulInt (D.u j) (t j)) i hother).mp htsum
      rcases hunim i hui with h1 | hm1
      · rcases hsingle with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have h1' : (1 : Int) * (t i).num = k * ((t i).den : Int) := by simpa [ratMulInt, h1] using hk
        omega
      · rcases hsingle with ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        have h1' : (-1 : Int) * (t i).num = k * ((t i).den : Int) := by simpa [ratMulInt, hm1] using hk
        rw [Int.neg_mul]
        omega
    | isFalse hnxi =>
      exact htout i (fun hSi => hnxi (hx i hSi))

/-! ### Section 3: Part 2 — Reduction to Strictly Ordered `A_{m-1}` Points -/

private theorem finSumInt_zero : ∀ {n : Nat} (f : Fin n → Int),
    (∀ i, f i = 0) → finSumInt f = 0
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    show finSumInt (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩ = 0
    rw [finSumInt_zero (fun i : Fin m => f i.castSucc) (fun i => hf i.castSucc),
        hf ⟨m, Nat.lt_succ_self m⟩]
    omega

private def rootOf {F : OrderedField} (D : HypertoricDatum4 F) (i : Fin D.n) : F.Carrier :=
  F.mul (F.inv (ofInt F (D.u i))) (F.neg (D.lam i))

private def insertSorted {α : Type} (lt : α → α → Prop) (decLt : ∀ a b, Decidable (lt a b))
    (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    match decLt x y with
    | isTrue _ => x :: y :: ys
    | isFalse _ => y :: insertSorted lt decLt x ys

private def insertionSort {α : Type} (lt : α → α → Prop) (decLt : ∀ a b, Decidable (lt a b)) :
    List α → List α
  | [] => []
  | x :: xs => insertSorted lt decLt x (insertionSort lt decLt xs)

private theorem mem_insertSorted {α : Type} (lt : α → α → Prop) (decLt : ∀ a b, Decidable (lt a b))
    (x z : α) : ∀ l : List α, z ∈ insertSorted lt decLt x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertSorted]
  | y :: ys => by
    unfold insertSorted
    cases decLt x y with
    | isTrue _ => simp
    | isFalse _ =>
      simp only [List.mem_cons, mem_insertSorted lt decLt x z ys]
      exact ⟨fun h => by rcases h with rfl | rfl | h' <;> simp [*],
             fun h => by rcases h with rfl | rfl | h' <;> simp [*]⟩

private theorem mem_insertionSort {α : Type} (lt : α → α → Prop) (decLt : ∀ a b, Decidable (lt a b))
    (z : α) : ∀ l : List α, z ∈ insertionSort lt decLt l ↔ z ∈ l
  | [] => by simp [insertionSort]
  | x :: xs => by
    simp only [insertionSort, mem_insertSorted, mem_insertionSort lt decLt z xs, List.mem_cons]

private def StrictChain {α : Type} (lt : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => lt x y ∧ StrictChain lt (y :: rest)

private theorem strictChain_head_lt {α : Type} {lt : α → α → Prop}
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    ∀ {x : α} {l : List α}, StrictChain lt (x :: l) → ∀ y, y ∈ l → lt x y
  | _, [], _, _, hy => nomatch hy
  | x, z :: rest, ⟨hxz, hsc⟩, y, hy => by
    cases hy with
    | head => exact hxz
    | tail _ hmem => exact htrans x z y hxz (strictChain_head_lt htrans hsc y hmem)

private theorem strictChain_insertSorted {α : Type} (lt : α → α → Prop)
    (decLt : ∀ a b, Decidable (lt a b))
    (htot : ∀ a b, a ≠ b → lt a b ∨ lt b a) :
    ∀ (x : α) (l : List α), StrictChain lt l → (∀ y, y ∈ l → x ≠ y) →
      StrictChain lt (insertSorted lt decLt x l)
  | _, [], _, _ => trivial
  | x, y :: ys, hsc, hne => by
    unfold insertSorted
    cases hxy : decLt x y with
    | isTrue hlt => exact ⟨hlt, hsc⟩
    | isFalse hnlt =>
      have hyx : lt y x := by
        rcases htot x y (hne y (List.mem_cons_self ..)) with h | h
        · exact absurd h hnlt
        · exact h
      cases ys with
      | nil => exact ⟨hyx, trivial⟩
      | cons z zs =>
        have hrec := strictChain_insertSorted lt decLt htot x (z :: zs) hsc.2
          (fun w hw => hne w (List.mem_cons_of_mem y hw))
        unfold insertSorted
        cases hxz : decLt x z with
        | isTrue hlt =>
          show StrictChain lt (y :: x :: z :: zs)
          exact ⟨hyx, hlt, hsc.2⟩
        | isFalse _ =>
          show StrictChain lt (y :: z :: insertSorted lt decLt x zs)
          exact ⟨hsc.1, by simpa [insertSorted, hxz] using hrec⟩

private theorem strictChain_get_lt {α : Type} {lt : α → α → Prop}
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    ∀ (l : List α), StrictChain lt l →
      ∀ (i j : Fin l.length), i.val < j.val → lt (l.get i) (l.get j)
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, hsc, i, j, hij => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Nat.lt_irrefl 0)
      | succ j' =>
        exact strictChain_head_lt htrans hsc (xs.get j') (List.get_mem xs j')
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j' =>
        have hsc' : StrictChain lt xs := by
          cases xs with
          | nil => exact Fin.elim0 i'
          | cons _ _ => exact hsc.2
        exact strictChain_get_lt htrans xs hsc' i' j' (Nat.lt_of_succ_lt_succ hij)

private def allFinList : (n : Nat) → List (Fin n)
  | 0 => []
  | m + 1 => ⟨m, Nat.lt_succ_self m⟩ :: (allFinList m).map Fin.castSucc

private theorem mem_allFinList : ∀ (n : Nat) (i : Fin n), i ∈ allFinList n
  | 0, i => Fin.elim0 i
  | m + 1, i => by
    by_cases hm : i.val = m
    · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm
      rw [hi]; exact List.mem_cons_self ..
    · have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hm
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨⟨i.val, hlt⟩, mem_allFinList m ⟨i.val, hlt⟩, Fin.ext rfl⟩

private def ListNoDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ ListNoDup xs

private theorem nodup_allFinList : ∀ n : Nat, ListNoDup (allFinList n)
  | 0 => trivial
  | m + 1 => by
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
      exact Nat.ne_of_lt j.isLt (congrArg Fin.val hj)
    · have hmap : ∀ (l : List (Fin m)), ListNoDup l → ListNoDup (l.map Fin.castSucc) := by
        intro l
        induction l with
        | nil => intro _; trivial
        | cons x xs ih =>
          intro ⟨hx, hxs⟩
          constructor
          · intro hm
            rcases List.mem_map.mp hm with ⟨y, hy, hxy⟩
            have : y = x := Fin.ext (by simpa using congrArg Fin.val hxy)
            exact hx (this ▸ hy)
          · exact ih hxs
      exact hmap (allFinList m) (nodup_allFinList m)

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, ListNoDup l → ListNoDup (l.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => by
    unfold List.filter
    cases hpx : p x with
    | false => exact nodup_filter p xs hxs
    | true =>
      constructor
      · intro hm
        exact hx (List.mem_filter.mp hm).1
      · exact nodup_filter p xs hxs

private theorem strictChain_insertionSort {α : Type} (lt : α → α → Prop)
    (decLt : ∀ a b, Decidable (lt a b))
    (htot : ∀ a b, a ≠ b → lt a b ∨ lt b a) :
    ∀ l : List α, ListNoDup l → StrictChain lt (insertionSort lt decLt l)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ =>
    strictChain_insertSorted lt decLt htot x (insertionSort lt decLt xs)
      (strictChain_insertionSort lt decLt htot xs hxs)
      (fun y hy hxy => hx (hxy ▸ (mem_insertionSort lt decLt y xs).mp hy))

private theorem part2_reduction (F : OrderedField) (D : HypertoricDatum4 F)
    (hsm : IsSmooth4 D) :
    ∃ (m : Nat) (p : Fin m → F.Carrier) (toIdx : Fin m → Fin D.n),
      0 < m ∧
      (∀ j1 j2 : Fin m, j1.val < j2.val → F.lt (p j1) (p j2)) ∧
      (∀ j, D.u (toIdx j) ≠ 0) ∧
      (∀ j, onHyperplane D (toIdx j) (p j)) ∧
      (∀ j1 j2, toIdx j1 = toIdx j2 → j1 = j2) ∧
      (∀ i, D.u i ≠ 0 → ∃ j, toIdx j = i) := by
  rcases (part1_smooth F D).mp hsm with ⟨_, _, hdisj⟩
  let raw : List (Fin D.n) := (allFinList D.n).filter (fun i => decide (D.u i ≠ 0))
  have hraw_nodup : ListNoDup raw := nodup_filter _ _ (nodup_allFinList D.n)
  let ltIdx : Fin D.n → Fin D.n → Prop := fun i j => F.lt (rootOf D i) (rootOf D j)
  let decLtIdx : ∀ i j, Decidable (ltIdx i j) := fun i j => F.decLt (rootOf D i) (rootOf D j)
  -- On non-loop indices, rootOf is injective so ltIdx is total on distinct elements
  have hmem_raw : ∀ i, i ∈ raw ↔ D.u i ≠ 0 := by
    intro i
    simp [raw, mem_allFinList]
  -- Sort using a subtype of non-loop indices so totality holds globally
  let NonLoop := { i : Fin D.n // D.u i ≠ 0 }
  let ltNL : NonLoop → NonLoop → Prop := fun a b => F.lt (rootOf D a.val) (rootOf D b.val)
  let decLtNL : ∀ a b, Decidable (ltNL a b) := fun a b => F.decLt (rootOf D a.val) (rootOf D b.val)
  have htotNL : ∀ a b : NonLoop, a ≠ b → ltNL a b ∨ ltNL b a := by
    intro a b hab
    rcases F.lt_trichotomy (rootOf D a.val) (rootOf D b.val) with h | heq | h
    · exact Or.inl h
    · exfalso
      have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      have ha : onHyperplane D a.val (rootOf D a.val) :=
        of_solve_linear F (of_ofInt_ne_zero F (D.u a.val) a.property)
      have hb : onHyperplane D b.val (rootOf D a.val) := by
        rw [heq]
        exact of_solve_linear F (of_ofInt_ne_zero F (D.u b.val) b.property)
      exact hdisj a.val b.val hne a.property b.property (rootOf D a.val) ⟨ha, hb⟩
    · exact Or.inr h
  -- Build list of NonLoop from raw
  let attachNL : (l : List (Fin D.n)) → (∀ x, x ∈ l → D.u x ≠ 0) → List NonLoop :=
    fun l hl => l.pmap (fun x hx => ⟨x, hx⟩) hl
  let nlRaw : List NonLoop := attachNL raw (fun x hx => (hmem_raw x).mp hx)
  have hnl_nodup : ListNoDup nlRaw := by
    have hpmap : ∀ (l : List (Fin D.n)) (hl : ∀ x, x ∈ l → D.u x ≠ 0),
        ListNoDup l → ListNoDup (l.pmap (fun x hx => (⟨x, hx⟩ : NonLoop)) hl) := by
      intro l
      induction l with
      | nil => intro _ _; trivial
      | cons x xs ih =>
        intro hl ⟨hx, hxs⟩
        constructor
        · intro hm
          rcases List.mem_pmap.mp hm with ⟨y, hy, hyx⟩
          have : y = x := congrArg Subtype.val hyx
          exact hx (this ▸ hy)
        · exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) hxs
    exact hpmap raw (fun x hx => (hmem_raw x).mp hx) hraw_nodup
  let sorted : List NonLoop := insertionSort ltNL decLtNL nlRaw
  have hsc : StrictChain ltNL sorted := strictChain_insertionSort ltNL decLtNL htotNL nlRaw hnl_nodup
  have hne_exists : ∃ i : Fin D.n, D.u i ≠ 0 := by
    cases hraw_eq : raw with
    | cons i0 _ =>
      exact ⟨i0, (hmem_raw i0).mp (by rw [hraw_eq]; exact List.mem_cons_self ..)⟩
    | nil =>
      exfalso
      rcases D.surj with ⟨v, hv⟩
      have hall0 : ∀ i : Fin D.n, D.u i * v i = 0 := by
        intro i
        have hui : D.u i = 0 := by
          by_cases h : D.u i = 0
          · exact h
          · have hm := (hmem_raw i).mpr h
            rw [hraw_eq] at hm
            exact nomatch hm
        rw [hui, Int.zero_mul]
      rw [finSumInt_zero _ hall0] at hv
      exact absurd hv (by decide)
  have hpos : 0 < sorted.length := by
    rcases hne_exists with ⟨i0, hi0⟩
    have hmem_nl : (⟨i0, hi0⟩ : NonLoop) ∈ nlRaw :=
      List.mem_pmap.mpr ⟨i0, (hmem_raw i0).mpr hi0, rfl⟩
    have hmem_s : (⟨i0, hi0⟩ : NonLoop) ∈ sorted :=
      (mem_insertionSort ltNL decLtNL _ nlRaw).mpr hmem_nl
    cases hlen : sorted with
    | nil => rw [hlen] at hmem_s; exact nomatch hmem_s
    | cons _ _ => exact Nat.succ_pos _
  refine ⟨sorted.length, fun j => rootOf D (sorted.get j).val, fun j => (sorted.get j).val,
    hpos, ?_, ?_, ?_, ?_, ?_⟩
  · intro j1 j2 hj
    exact strictChain_get_lt (fun a b c => F.lt_trans (rootOf D a.val) (rootOf D b.val) (rootOf D c.val)) sorted hsc j1 j2 hj
  · intro j
    exact (sorted.get j).property
  · intro j
    exact of_solve_linear F (of_ofInt_ne_zero F (D.u (sorted.get j).val) (sorted.get j).property)
  · intro j1 j2 heq
    by_cases hlt : j1.val < j2.val
    · have h : F.lt (rootOf D (sorted.get j1).val) (rootOf D (sorted.get j2).val) :=
        strictChain_get_lt (fun a b c => F.lt_trans (rootOf D a.val) (rootOf D b.val) (rootOf D c.val)) sorted hsc j1 j2 hlt
      have heq' : rootOf D (sorted.get j1).val = rootOf D (sorted.get j2).val := congrArg (rootOf D) heq
      exact absurd (heq' ▸ h) (F.lt_irrefl _)
    · by_cases hgt : j2.val < j1.val
      · have h : F.lt (rootOf D (sorted.get j2).val) (rootOf D (sorted.get j1).val) :=
          strictChain_get_lt (fun a b c => F.lt_trans (rootOf D a.val) (rootOf D b.val) (rootOf D c.val)) sorted hsc j2 j1 hgt
        have heq' : rootOf D (sorted.get j1).val = rootOf D (sorted.get j2).val := congrArg (rootOf D) heq
        exact absurd (heq' ▸ h) (F.lt_irrefl _)
      · exact Fin.ext (by omega)
  · intro i hi
    have hmem_nl : (⟨i, hi⟩ : NonLoop) ∈ nlRaw :=
      List.mem_pmap.mpr ⟨i, (hmem_raw i).mpr hi, rfl⟩
    have hmem_s : (⟨i, hi⟩ : NonLoop) ∈ sorted :=
      (mem_insertionSort ltNL decLtNL _ nlRaw).mpr hmem_nl
    rcases List.get_of_mem hmem_s with ⟨j, hj⟩
    exact ⟨j, congrArg Subtype.val hj⟩

/-! ### Section 4: Part 3 — Affinization Isomorphism with `ℂ² / ℤ_m` -/

private def finSumNat : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => finSumNat (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

private theorem finSumNat_add : ∀ {m : Nat} (f g : Fin m → Nat),
    finSumNat (fun i => f i + g i) = finSumNat f + finSumNat g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    show finSumNat (fun i : Fin k => f i.castSucc + g i.castSucc) +
        (f ⟨k, Nat.lt_succ_self k⟩ + g ⟨k, Nat.lt_succ_self k⟩) = _
    rw [finSumNat_add (fun i : Fin k => f i.castSucc) (fun i : Fin k => g i.castSucc)]
    show (finSumNat (fun i : Fin k => f i.castSucc) + finSumNat (fun i : Fin k => g i.castSucc)) + _ =
        (finSumNat (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) +
        (finSumNat (fun i : Fin k => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩)
    omega

private theorem finSumNat_const : ∀ (m c : Nat), finSumNat (fun _ : Fin m => c) = c * m
  | 0, _ => rfl
  | k + 1, c => by
    show finSumNat (fun _ : Fin k => c) + c = c * (k + 1)
    rw [finSumNat_const k c, Nat.mul_succ]

private theorem finSumNat_single : ∀ {m : Nat} (i0 : Fin m) (c : Nat),
    finSumNat (fun i : Fin m => if i = i0 then c else 0) = c
  | 0, i0, _ => Fin.elim0 i0
  | k + 1, i0, c => by
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst hi0
      have hzero : finSumNat (fun i : Fin k => if i.castSucc = ⟨k, Nat.lt_succ_self k⟩ then c else 0) = 0 := by
        have : (fun i : Fin k => if i.castSucc = ⟨k, Nat.lt_succ_self k⟩ then c else 0) = (fun _ => 0) := by
          funext i; exact if_neg (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h))
        rw [this, finSumNat_const, Nat.zero_mul]
      show finSumNat (fun i : Fin k => if i.castSucc = ⟨k, Nat.lt_succ_self k⟩ then c else 0) +
          (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then c else 0) = c
      rw [hzero, if_pos rfl, Nat.zero_add]
    · have hlt : i0.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) hlast
      let j0 : Fin k := ⟨i0.val, hlt⟩
      have hpre : (fun i : Fin k => if i.castSucc = i0 then c else 0) =
          (fun i : Fin k => if i = j0 then c else 0) := by
        funext i
        by_cases h : i = j0
        · have h' : i.castSucc = i0 := Fin.ext (by simpa [j0] using congrArg Fin.val h)
          rw [if_pos h', if_pos h]
        · have h' : i.castSucc ≠ i0 := fun hc => h (Fin.ext (by simpa [j0] using congrArg Fin.val hc))
          rw [if_neg h', if_neg h]
      show finSumNat (fun i : Fin k => if i.castSucc = i0 then c else 0) +
          (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = i0 then c else 0) = c
      rw [hpre, finSumNat_single j0 c, if_neg (fun h => hlast (congrArg Fin.val h).symm), Nat.add_zero]

private theorem finSumNat_congr : ∀ {m : Nat} {f g : Fin m → Nat},
    (∀ i, f i = g i) → finSumNat f = finSumNat g
  | 0, _, _, _ => rfl
  | k + 1, _, _, h => by
    show finSumNat (fun i : Fin k => _ ) + _ = finSumNat (fun i : Fin k => _) + _
    rw [finSumNat_congr (fun i : Fin k => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSumNat_diff_const : ∀ {m : Nat} (a b : Fin m → Nat) (d : Int),
    (∀ i, (a i : Int) - (b i : Int) = d) →
    (finSumNat a : Int) - (finSumNat b : Int) = d * (m : Int)
  | 0, _, _, _, _ => by simp [finSumNat]
  | k + 1, a, b, d, h => by
    have ih := finSumNat_diff_const (fun i : Fin k => a i.castSucc) (fun i : Fin k => b i.castSucc) d
      (fun i => h i.castSucc)
    have hlast := h ⟨k, Nat.lt_succ_self k⟩
    show ((finSumNat (fun i : Fin k => a i.castSucc) + a ⟨k, Nat.lt_succ_self k⟩ : Nat) : Int) -
         ((finSumNat (fun i : Fin k => b i.castSucc) + b ⟨k, Nat.lt_succ_self k⟩ : Nat) : Int) =
         d * ((k + 1 : Nat) : Int)
    have hmul : d * ((k + 1 : Nat) : Int) = d * (k : Int) + d := by
      change d * ((k : Int) + 1) = d * (k : Int) + d
      rw [Int.mul_add, Int.mul_one]
    rw [hmul]
    omega

private theorem finSumNat_ge_elem : ∀ {m : Nat} (f : Fin m → Nat) (i0 : Fin m),
    f i0 ≤ finSumNat f
  | 0, _, i0 => Fin.elim0 i0
  | k + 1, f, i0 => by
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst hi0
      exact Nat.le_add_left _ _
    · have hlt : i0.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) hlast
      exact Nat.le_trans (finSumNat_ge_elem (fun i : Fin k => f i.castSucc) ⟨i0.val, hlt⟩)
        (Nat.le_add_right _ _)

private theorem finSumNat_eq_elem_zero : ∀ {m : Nat} (f : Fin m → Nat) (i0 : Fin m),
    finSumNat f = f i0 → ∀ j, j ≠ i0 → f j = 0
  | 0, _, i0, _, _, _ => Fin.elim0 i0
  | k + 1, f, i0, hsum, j, hji => by
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst hi0
      have hpre0 : finSumNat (fun i : Fin k => f i.castSucc) = 0 := by
        have h1 : finSumNat (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ =
            f ⟨k, Nat.lt_succ_self k⟩ := hsum
        omega
      have hjlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
        (fun h => hji (Fin.ext h))
      have hle := finSumNat_ge_elem (fun i : Fin k => f i.castSucc) ⟨j.val, hjlt⟩
      have hcastj : (⟨j.val, hjlt⟩ : Fin k).castSucc = j := Fin.ext rfl
      rw [hcastj] at hle
      omega
    · have hlt : i0.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) hlast
      have hge := finSumNat_ge_elem (fun i : Fin k => f i.castSucc) ⟨i0.val, hlt⟩
      have hcast0 : (⟨i0.val, hlt⟩ : Fin k).castSucc = i0 := Fin.ext rfl
      rw [hcast0] at hge
      have h1 : finSumNat (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ = f i0 := hsum
      have hflast : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by omega
      have hpre : finSumNat (fun i : Fin k => f i.castSucc) = (fun i : Fin k => f i.castSucc) ⟨i0.val, hlt⟩ := by
        dsimp only; rw [hcast0]; omega
      by_cases hj : j.val = k
      · have hj' : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
        rw [hj']; exact hflast
      · have hjlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
        exact finSumNat_eq_elem_zero (fun i : Fin k => f i.castSucc) ⟨i0.val, hlt⟩ hpre
          ⟨j.val, hjlt⟩ (fun h => hji (Fin.ext (by simpa using congrArg Fin.val h)))

private theorem finSumNat_gt_exists : ∀ {m : Nat} (f : Fin m → Nat) (i0 : Fin m),
    f i0 < finSumNat f → ∃ j : Fin m, j ≠ i0 ∧ 0 < f j
  | 0, _, i0, _ => Fin.elim0 i0
  | k + 1, f, i0, hlt => by
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst hi0
      have hpre : 0 < finSumNat (fun i : Fin k => f i.castSucc) := by
        have h1 : f ⟨k, Nat.lt_succ_self k⟩ <
            finSumNat (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ := hlt
        omega
      -- Find any positive element in prefix
      have hex : ∀ {r : Nat} (g : Fin r → Nat), 0 < finSumNat g → ∃ x : Fin r, 0 < g x := by
        intro r
        induction r with
        | zero => intro _ h; exact absurd h (Nat.lt_irrefl 0)
        | succ r' ih =>
          intro g hg
          by_cases h0 : 0 < g ⟨r', Nat.lt_succ_self r'⟩
          · exact ⟨⟨r', Nat.lt_succ_self r'⟩, h0⟩
          · have h1 : 0 < finSumNat (fun i : Fin r' => g i.castSucc) := by
              change 0 < finSumNat (fun i : Fin r' => g i.castSucc) + g ⟨r', Nat.lt_succ_self r'⟩ at hg
              omega
            rcases ih _ h1 with ⟨x, hx⟩
            exact ⟨x.castSucc, hx⟩
      rcases hex (fun i : Fin k => f i.castSucc) hpre with ⟨x, hx⟩
      exact ⟨x.castSucc, fun h => Nat.ne_of_lt x.isLt (congrArg Fin.val h), hx⟩
    · by_cases hpos : 0 < f ⟨k, Nat.lt_succ_self k⟩
      · exact ⟨⟨k, Nat.lt_succ_self k⟩, fun h => hlast (congrArg Fin.val h).symm, hpos⟩
      · have h0lt : i0.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) hlast
        have hcast0 : (⟨i0.val, h0lt⟩ : Fin k).castSucc = i0 := Fin.ext rfl
        have hpre : (fun i : Fin k => f i.castSucc) ⟨i0.val, h0lt⟩ < finSumNat (fun i : Fin k => f i.castSucc) := by
          dsimp only; rw [hcast0]
          have h1 : f i0 < finSumNat (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ := hlt
          omega
        rcases finSumNat_gt_exists (fun i : Fin k => f i.castSucc) ⟨i0.val, h0lt⟩ hpre with ⟨x, hne, hx⟩
        exact ⟨x.castSucc, fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)), hx⟩

private theorem momentStep_invariants {m : Nat} {p q : Monomial m} (h : MomentStep p q) :
    (∀ k, (p.a k : Int) - (p.b k : Int) = (q.a k : Int) - (q.b k : Int)) ∧
    finSumNat p.a = finSumNat q.a ∧ finSumNat p.b = finSumNat q.b := by
  rcases h with ⟨i, j, base, hpa, hpb, hqa, hqb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [hpa k, hpb k, hqa k, hqb k]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp only [hki, hkj, ↓reduceIte] <;> omega
  · rw [finSumNat_congr hpa, finSumNat_congr hqa, finSumNat_add, finSumNat_add,
        finSumNat_single i 1, finSumNat_single j 1]
  · rw [finSumNat_congr hpb, finSumNat_congr hqb, finSumNat_add, finSumNat_add,
        finSumNat_single i 1, finSumNat_single j 1]

private theorem momentEq_invariants {m : Nat} {p q : Monomial m} (h : MomentEq p q) :
    (∀ k, (p.a k : Int) - (p.b k : Int) = (q.a k : Int) - (q.b k : Int)) ∧
    finSumNat p.a = finSumNat q.a ∧ finSumNat p.b = finSumNat q.b := by
  induction h with
  | refl _ => exact ⟨fun _ => rfl, rfl, rfl⟩
  | step hs => exact momentStep_invariants hs
  | symm _ ih => exact ⟨fun k => (ih.1 k).symm, ih.2.1.symm, ih.2.2.symm⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨fun k => (ih1.1 k).trans (ih2.1 k), ih1.2.1.trans ih2.2.1, ih1.2.2.trans ih2.2.2⟩

private def toKleinian {m : Nat} (p : {p : Monomial m // IsKInv p}) : KleinianMonomial m where
  r := finSumNat p.val.a
  s := finSumNat p.val.b
  inv := by
    rcases p.property with ⟨d, hd⟩
    exact ⟨d, finSumNat_diff_const p.val.a p.val.b d hd⟩

private def fromKleinian (m : Nat) (hm : 0 < m) (u : KleinianMonomial m) :
    {p : Monomial m // IsKInv p} :=
  if hle : u.s ≤ u.r then
    let k : Nat := (u.r - u.s) / m
    ⟨{ a := fun i => k + if i = ⟨0, hm⟩ then u.s else 0
       b := fun i => if i = ⟨0, hm⟩ then u.s else 0 },
     ⟨(k : Int), fun i => by dsimp only; omega⟩⟩
  else
    let k : Nat := (u.s - u.r) / m
    ⟨{ a := fun i => if i = ⟨0, hm⟩ then u.r else 0
       b := fun i => k + if i = ⟨0, hm⟩ then u.r else 0 },
     ⟨-(k : Int), fun i => by dsimp only; omega⟩⟩

private theorem toK_fromK (m : Nat) (hm : 0 < m) (u : KleinianMonomial m) :
    toKleinian (fromKleinian m hm u) = u := by
  rcases u with ⟨r, s, d, hd⟩
  unfold toKleinian fromKleinian
  by_cases hle : s ≤ r
  · rw [dif_pos hle]
    dsimp only
    have hdiv : ((r - s) / m) * m = r - s := by
      have hd0 : 0 ≤ d := by
        by_cases h : 0 ≤ d
        · exact h
        · exfalso
          have hneg : d ≤ -1 := by omega
          have hm1 : (1 : Int) ≤ (m : Int) := by omega
          have : d * (m : Int) ≤ (-1) * 1 := by
            have := Int.mul_le_mul (show 1 ≤ -d by omega) hm1 (by omega) (by omega)
            have h2 : d * (m : Int) = -((-d) * (m : Int)) := by rw [Int.neg_mul, Int.neg_neg]
            omega
          omega
      have hnat : r - s = d.toNat * m := Int.ofNat.inj (by
        show ((r - s : Nat) : Int) = ((d.toNat * m : Nat) : Int)
        rw [Int.natCast_mul, Int.toNat_of_nonneg hd0]; omega)
      rw [hnat, Nat.mul_div_cancel _ hm]
    have hr : finSumNat (fun i : Fin m => (r - s) / m + if i = ⟨0, hm⟩ then s else 0) = r := by
      rw [finSumNat_add, finSumNat_const, finSumNat_single ⟨0, hm⟩ s, hdiv]; omega
    have hs : finSumNat (fun i : Fin m => if i = ⟨0, hm⟩ then s else 0) = s :=
      finSumNat_single ⟨0, hm⟩ s
    congr 1
  · rw [dif_neg hle]
    dsimp only
    have hdiv : ((s - r) / m) * m = s - r := by
      have hd0 : d ≤ 0 := by
        by_cases h : d ≤ 0
        · exact h
        · exfalso
          have hpos : 1 ≤ d := by omega
          have hm1 : (1 : Int) ≤ (m : Int) := by omega
          have := Int.mul_le_mul hpos hm1 (by omega) (by omega)
          omega
      have hnat : s - r = (-d).toNat * m := Int.ofNat.inj (by
        show ((s - r : Nat) : Int) = (((-d).toNat * m : Nat) : Int)
        rw [Int.natCast_mul, Int.toNat_of_nonneg (show 0 ≤ -d by omega), Int.neg_mul]; omega)
      rw [hnat, Nat.mul_div_cancel _ hm]
    have hr : finSumNat (fun i : Fin m => if i = ⟨0, hm⟩ then r else 0) = r :=
      finSumNat_single ⟨0, hm⟩ r
    have hs : finSumNat (fun i : Fin m => (s - r) / m + if i = ⟨0, hm⟩ then r else 0) = s := by
      rw [finSumNat_add, finSumNat_const, finSumNat_single ⟨0, hm⟩ r, hdiv]; omega
    congr 1

private theorem normalize_nonneg (m : Nat) (hm : 0 < m) :
    ∀ (excess : Nat) (p : Monomial m) (k : Nat),
      (∀ i, p.a i = p.b i + k) →
      finSumNat p.b - p.b ⟨0, hm⟩ = excess →
      MomentEq p { a := fun i => k + if i = ⟨0, hm⟩ then finSumNat p.b else 0
                   b := fun i => if i = ⟨0, hm⟩ then finSumNat p.b else 0 }
  | 0, p, k, hk, hex => by
    have hge := finSumNat_ge_elem p.b ⟨0, hm⟩
    have heq0 : finSumNat p.b = p.b ⟨0, hm⟩ := by omega
    have hzero := finSumNat_eq_elem_zero p.b ⟨0, hm⟩ heq0
    let sb := finSumNat p.b
    have hpeq : p = { a := fun i => k + if i = ⟨0, hm⟩ then sb else 0
                      b := fun i => if i = ⟨0, hm⟩ then sb else 0 } := by
      cases p with
      | mk pa pb =>
        dsimp only [sb] at hk heq0 hzero ⊢
        congr 1
        · funext i
          rw [hk i]
          by_cases h : i = ⟨0, hm⟩
          · subst h; rw [if_pos rfl, heq0]; omega
          · rw [if_neg h, hzero i h]; omega
        · funext i
          by_cases h : i = ⟨0, hm⟩
          · subst h; rw [if_pos rfl, heq0]
          · rw [if_neg h, hzero i h]
    change MomentEq p { a := fun i => k + if i = ⟨0, hm⟩ then sb else 0
                        b := fun i => if i = ⟨0, hm⟩ then sb else 0 }
    exact hpeq.symm ▸ MomentEq.refl _
  | e + 1, p, k, hk, hex => by
    have hlt : p.b ⟨0, hm⟩ < finSumNat p.b := by omega
    rcases finSumNat_gt_exists p.b ⟨0, hm⟩ hlt with ⟨j, hj0, hbj⟩
    let base : Monomial m :=
      { a := fun i => if i = j then p.a i - 1 else p.a i
        b := fun i => if i = j then p.b i - 1 else p.b i }
    let q : Monomial m :=
      { a := fun i => base.a i + if i = ⟨0, hm⟩ then 1 else 0
        b := fun i => base.b i + if i = ⟨0, hm⟩ then 1 else 0 }
    have hstep : MomentStep p q := by
      refine ⟨j, ⟨0, hm⟩, base, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
      · intro i
        by_cases h : i = j
        · subst h; have := hk i; show p.a i = (if i = i then p.a i - 1 else p.a i) + (if i = i then 1 else 0)
          rw [if_pos rfl, if_pos rfl]; omega
        · show p.a i = (if i = j then p.a i - 1 else p.a i) + (if i = j then 1 else 0)
          rw [if_neg h, if_neg h]; omega
      · intro i
        by_cases h : i = j
        · subst h; show p.b i = (if i = i then p.b i - 1 else p.b i) + (if i = i then 1 else 0)
          rw [if_pos rfl, if_pos rfl]; omega
        · show p.b i = (if i = j then p.b i - 1 else p.b i) + (if i = j then 1 else 0)
          rw [if_neg h, if_neg h]; omega
    have hinv := momentStep_invariants hstep
    have hkq : ∀ i, q.a i = q.b i + k := by
      intro i
      have h1 := hinv.1 i
      have h2 := hk i
      omega
    have hqb0 : q.b ⟨0, hm⟩ = p.b ⟨0, hm⟩ + 1 := by
      show (if (⟨0, hm⟩ : Fin m) = j then p.b ⟨0, hm⟩ - 1 else p.b ⟨0, hm⟩) +
           (if (⟨0, hm⟩ : Fin m) = ⟨0, hm⟩ then 1 else 0) = p.b ⟨0, hm⟩ + 1
      rw [if_neg (Ne.symm hj0), if_pos rfl]
    have hrec := normalize_nonneg m hm e q k hkq (by rw [← hinv.2.2, hqb0]; omega)
    rw [← hinv.2.2] at hrec
    exact MomentEq.trans (MomentEq.step hstep) hrec

private theorem normalize_neg (m : Nat) (hm : 0 < m) :
    ∀ (excess : Nat) (p : Monomial m) (k : Nat),
      (∀ i, p.b i = p.a i + k) →
      finSumNat p.a - p.a ⟨0, hm⟩ = excess →
      MomentEq p { a := fun i => if i = ⟨0, hm⟩ then finSumNat p.a else 0
                   b := fun i => k + if i = ⟨0, hm⟩ then finSumNat p.a else 0 }
  | 0, p, k, hk, hex => by
    have hge := finSumNat_ge_elem p.a ⟨0, hm⟩
    have heq0 : finSumNat p.a = p.a ⟨0, hm⟩ := by omega
    have hzero := finSumNat_eq_elem_zero p.a ⟨0, hm⟩ heq0
    let sa := finSumNat p.a
    have hpeq : p = { a := fun i => if i = ⟨0, hm⟩ then sa else 0
                      b := fun i => k + if i = ⟨0, hm⟩ then sa else 0 } := by
      cases p with
      | mk pa pb =>
        dsimp only [sa] at hk heq0 hzero ⊢
        congr 1
        · funext i
          by_cases h : i = ⟨0, hm⟩
          · subst h; rw [if_pos rfl, heq0]
          · rw [if_neg h, hzero i h]
        · funext i
          rw [hk i]
          by_cases h : i = ⟨0, hm⟩
          · subst h; rw [if_pos rfl, heq0]; omega
          · rw [if_neg h, hzero i h]; omega
    change MomentEq p { a := fun i => if i = ⟨0, hm⟩ then sa else 0
                        b := fun i => k + if i = ⟨0, hm⟩ then sa else 0 }
    exact hpeq.symm ▸ MomentEq.refl _
  | e + 1, p, k, hk, hex => by
    have hlt : p.a ⟨0, hm⟩ < finSumNat p.a := by omega
    rcases finSumNat_gt_exists p.a ⟨0, hm⟩ hlt with ⟨j, hj0, haj⟩
    let base : Monomial m :=
      { a := fun i => if i = j then p.a i - 1 else p.a i
        b := fun i => if i = j then p.b i - 1 else p.b i }
    let q : Monomial m :=
      { a := fun i => base.a i + if i = ⟨0, hm⟩ then 1 else 0
        b := fun i => base.b i + if i = ⟨0, hm⟩ then 1 else 0 }
    have hstep : MomentStep p q := by
      refine ⟨j, ⟨0, hm⟩, base, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
      · intro i
        by_cases h : i = j
        · subst h; show p.a i = (if i = i then p.a i - 1 else p.a i) + (if i = i then 1 else 0)
          rw [if_pos rfl, if_pos rfl]; omega
        · show p.a i = (if i = j then p.a i - 1 else p.a i) + (if i = j then 1 else 0)
          rw [if_neg h, if_neg h]; omega
      · intro i
        by_cases h : i = j
        · subst h; have := hk i; show p.b i = (if i = i then p.b i - 1 else p.b i) + (if i = i then 1 else 0)
          rw [if_pos rfl, if_pos rfl]; omega
        · show p.b i = (if i = j then p.b i - 1 else p.b i) + (if i = j then 1 else 0)
          rw [if_neg h, if_neg h]; omega
    have hinv := momentStep_invariants hstep
    have hkq : ∀ i, q.b i = q.a i + k := by
      intro i
      have h1 := hinv.1 i
      have h2 := hk i
      omega
    have hqa0 : q.a ⟨0, hm⟩ = p.a ⟨0, hm⟩ + 1 := by
      show (if (⟨0, hm⟩ : Fin m) = j then p.a ⟨0, hm⟩ - 1 else p.a ⟨0, hm⟩) +
           (if (⟨0, hm⟩ : Fin m) = ⟨0, hm⟩ then 1 else 0) = p.a ⟨0, hm⟩ + 1
      rw [if_neg (Ne.symm hj0), if_pos rfl]
    have hrec := normalize_neg m hm e q k hkq (by rw [← hinv.2.1, hqa0]; omega)
    rw [← hinv.2.1] at hrec
    exact MomentEq.trans (MomentEq.step hstep) hrec

private theorem fromK_toK_equiv (m : Nat) (hm : 0 < m) (p : {p : Monomial m // IsKInv p}) :
    MomentEq (fromKleinian m hm (toKleinian p)).val p.val := by
  apply MomentEq.symm
  rcases p with ⟨p, d, hd⟩
  have hdiff := finSumNat_diff_const p.a p.b d hd
  unfold fromKleinian toKleinian
  by_cases hle : finSumNat p.b ≤ finSumNat p.a
  · rw [dif_pos hle]
    dsimp only
    have hd0 : 0 ≤ d := by
      by_cases h : 0 ≤ d
      · exact h
      · exfalso
        have := Int.mul_le_mul (show 1 ≤ -d by omega) (show (1 : Int) ≤ (m : Int) by omega) (by omega) (by omega)
        have h2 : d * (m : Int) = -((-d) * (m : Int)) := by rw [Int.neg_mul, Int.neg_neg]
        omega
    have hdiv : (finSumNat p.a - finSumNat p.b) / m = d.toNat := by
      have hnat : finSumNat p.a - finSumNat p.b = d.toNat * m := Int.ofNat.inj (by
        show ((finSumNat p.a - finSumNat p.b : Nat) : Int) = ((d.toNat * m : Nat) : Int)
        rw [Int.natCast_mul, Int.toNat_of_nonneg hd0]; omega)
      rw [hnat, Nat.mul_div_cancel _ hm]
    rw [hdiv]
    exact normalize_nonneg m hm (finSumNat p.b - p.b ⟨0, hm⟩) p d.toNat
      (fun i => by have := hd i; omega) rfl
  · rw [dif_neg hle]
    dsimp only
    have hd0 : d ≤ 0 := by
      by_cases h : d ≤ 0
      · exact h
      · exfalso
        have := Int.mul_le_mul (show 1 ≤ d by omega) (show (1 : Int) ≤ (m : Int) by omega) (by omega) (by omega)
        omega
    have hdiv : (finSumNat p.b - finSumNat p.a) / m = (-d).toNat := by
      have hnat : finSumNat p.b - finSumNat p.a = (-d).toNat * m := Int.ofNat.inj (by
        show ((finSumNat p.b - finSumNat p.a : Nat) : Int) = (((-d).toNat * m : Nat) : Int)
        rw [Int.natCast_mul, Int.toNat_of_nonneg (show 0 ≤ -d by omega), Int.neg_mul]; omega)
      rw [hnat, Nat.mul_div_cancel _ hm]
    rw [hdiv]
    exact normalize_neg m hm (finSumNat p.a - p.a ⟨0, hm⟩) p (-d).toNat
      (fun i => by have := hd i; omega) rfl

private theorem monPow_genZ (m : Nat) (hm : 0 < m) :
    ∀ k : Nat, monPow (genZ m hm) k =
      { a := fun i => if i = ⟨0, hm⟩ then k else 0
        b := fun i => if i = ⟨0, hm⟩ then k else 0 }
  | 0 => by
    unfold monPow
    congr 1 <;> (funext i; by_cases h : i = ⟨0, hm⟩ <;> simp [h])
  | k + 1 => by
    show monMul (monPow (genZ m hm) k) (genZ m hm) = _
    rw [monPow_genZ m hm k]
    unfold monMul genZ
    congr 1 <;> (funext i; by_cases h : i = ⟨0, hm⟩ <;> simp [h])

private theorem part3_affinization (m : Nat) (hm : 0 < m) :
    MomentEq (monMul (genX m) (genY m)) (monPow (genZ m hm) m) ∧
    ∃ (toK : {p : Monomial m // IsKInv p} → KleinianMonomial m)
      (fromK : KleinianMonomial m → {p : Monomial m // IsKInv p}),
      (∀ p q, MomentEq p.val q.val ↔ toK p = toK q) ∧
      (∀ p, MomentEq (fromK (toK p)).val p.val) ∧
      (∀ u, toK (fromK u) = u) ∧
      (∀ p q hpq, toK ⟨monMul p.val q.val, hpq⟩ = kleinianMul (toK p) (toK q)) := by
  have hiff : ∀ p q : {p : Monomial m // IsKInv p}, MomentEq p.val q.val ↔ toKleinian p = toKleinian q := by
    intro p q
    constructor
    · intro heq
      have hinv := momentEq_invariants heq
      unfold toKleinian
      congr 1
      · exact hinv.2.1
      · exact hinv.2.2
    · intro htk
      have hp := fromK_toK_equiv m hm p
      have hq := fromK_toK_equiv m hm q
      rw [htk] at hp
      exact MomentEq.trans (MomentEq.symm hp) hq
  constructor
  · have hXY_inv : IsKInv (monMul (genX m) (genY m)) := ⟨0, fun _ => rfl⟩
    have hZm_inv : IsKInv (monPow (genZ m hm) m) := by
      rw [monPow_genZ m hm m]
      exact ⟨0, fun i => by by_cases h : i = ⟨0, hm⟩ <;> simp [h]⟩
    apply (hiff ⟨monMul (genX m) (genY m), hXY_inv⟩ ⟨monPow (genZ m hm) m, hZm_inv⟩).mpr
    unfold toKleinian
    have h1 : finSumNat (monMul (genX m) (genY m)).a = m := by
      show finSumNat (fun _ : Fin m => 1 + 0) = m
      rw [finSumNat_const, Nat.one_mul]
    have h2 : finSumNat (monMul (genX m) (genY m)).b = m := by
      show finSumNat (fun _ : Fin m => 0 + 1) = m
      rw [finSumNat_const, Nat.one_mul]
    have h3 : finSumNat (monPow (genZ m hm) m).a = m := by
      rw [monPow_genZ m hm m]; exact finSumNat_single ⟨0, hm⟩ m
    have h4 : finSumNat (monPow (genZ m hm) m).b = m := by
      rw [monPow_genZ m hm m]; exact finSumNat_single ⟨0, hm⟩ m
    congr 1
    · rw [h1, h3]
    · rw [h2, h4]
  · refine ⟨toKleinian, fromKleinian m hm, hiff, fromK_toK_equiv m hm, toK_fromK m hm, ?_⟩
    intro p q hpq
    unfold toKleinian kleinianMul monMul
    congr 1
    · exact finSumNat_add p.val.a q.val.a
    · exact finSumNat_add p.val.b q.val.b

/-! ### Section 5: Part 4 — Core Bounded Chambers & Negative-Definite `A_{m-1}` Form -/

private def cartanEntry {n : Nat} (k l : Fin n) : Int :=
  if k = l then -2
  else if k.val + 1 = l.val ∨ l.val + 1 = k.val then 1
  else 0

private def cartanForm (n : Nat) (v : Fin n → Int) : Int :=
  finSumInt (fun k : Fin n => finSumInt (fun l : Fin n => v k * cartanEntry k l * v l))

private def sqDiff : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | 1, v => v ⟨0, Nat.zero_lt_one⟩ * v ⟨0, Nat.zero_lt_one⟩
  | k + 2, v =>
    sqDiff (k + 1) (fun i : Fin (k + 1) => v i.castSucc) +
    (v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ - v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) *
    (v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ - v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)

private theorem finSumInt_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    show finSumInt (fun i : Fin k => f i.castSucc + g i.castSucc) +
        (f ⟨k, Nat.lt_succ_self k⟩ + g ⟨k, Nat.lt_succ_self k⟩) = _
    rw [finSumInt_add (fun i : Fin k => f i.castSucc) (fun i : Fin k => g i.castSucc)]
    show (finSumInt (fun i : Fin k => f i.castSucc) + finSumInt (fun i : Fin k => g i.castSucc)) + _ =
        (finSumInt (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) +
        (finSumInt (fun i : Fin k => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩)
    omega

private theorem finSumInt_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → finSumInt f = finSumInt g
  | 0, _, _, _ => rfl
  | k + 1, _, _, h => by
    show finSumInt (fun i : Fin k => _) + _ = finSumInt (fun i : Fin k => _) + _
    rw [finSumInt_congr (fun i : Fin k => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSumInt_single : ∀ {n : Nat} (i0 : Fin n) (f : Fin n → Int),
    (∀ i, i ≠ i0 → f i = 0) → finSumInt f = f i0
  | 0, i0, _, _ => Fin.elim0 i0
  | k + 1, i0, f, hf => by
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst hi0
      show finSumInt (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ = _
      rw [finSumInt_zero _ (fun i => hf i.castSucc (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)))]
      omega
    · have hlt : i0.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) hlast
      show finSumInt (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ = _
      rw [hf ⟨k, Nat.lt_succ_self k⟩ (fun h => hlast (congrArg Fin.val h).symm),
          finSumInt_single ⟨i0.val, hlt⟩ (fun i : Fin k => f i.castSucc)
            (fun i hi => hf i.castSucc (fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))))]
      have hcast : (⟨i0.val, hlt⟩ : Fin k).castSucc = i0 := Fin.ext rfl
      rw [hcast]
      omega

private theorem cartanForm_eq_neg_sqDiff : ∀ (k : Nat) (v : Fin (k + 1) → Int),
    -cartanForm (k + 1) v = sqDiff (k + 1) v + v ⟨k, Nat.lt_succ_self k⟩ * v ⟨k, Nat.lt_succ_self k⟩
  | 0, v => by
    change -(0 + (0 + v ⟨0, Nat.zero_lt_one⟩ * (if (⟨0, Nat.zero_lt_one⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ then (-2 : Int) else _) * v ⟨0, Nat.zero_lt_one⟩)) =
      v ⟨0, Nat.zero_lt_one⟩ * v ⟨0, Nat.zero_lt_one⟩ + v ⟨0, Nat.zero_lt_one⟩ * v ⟨0, Nat.zero_lt_one⟩
    rw [if_pos rfl]
    let x := v ⟨0, Nat.zero_lt_one⟩
    change -(0 + (0 + x * (-2) * x)) = x * x + x * x
    have hx : x * (-2) * x = -(x * x) - (x * x) := by
      have : x * (-2) = -x - x := by omega
      rw [this, Int.sub_mul, Int.neg_mul]
    rw [hx]
    omega
  | k + 1, v => by
    let v' : Fin (k + 1) → Int := fun i => v i.castSucc
    have ih := cartanForm_eq_neg_sqDiff k v'
    -- Unfold outer and inner finSumInt at last index k + 1
    have hexpand :
        cartanForm (k + 2) v =
          cartanForm (k + 1) v' +
          finSumInt (fun i : Fin (k + 1) => v i.castSucc * cartanEntry i.castSucc ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) +
          finSumInt (fun j : Fin (k + 1) => v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * cartanEntry ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j.castSucc * v j.castSucc) +
          v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * (-2) * v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
      unfold cartanForm
      show finSumInt (fun i : Fin (k + 1) =>
            finSumInt (fun j : Fin (k + 1) => v i.castSucc * cartanEntry i.castSucc j.castSucc * v j.castSucc) +
            v i.castSucc * cartanEntry i.castSucc ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) +
           (finSumInt (fun j : Fin (k + 1) => v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * cartanEntry ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j.castSucc * v j.castSucc) +
            v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * cartanEntry ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = _
      rw [finSumInt_add]
      have hcast : finSumInt (fun i : Fin (k + 1) =>
          finSumInt (fun j : Fin (k + 1) => v i.castSucc * cartanEntry i.castSucc j.castSucc * v j.castSucc)) =
          finSumInt (fun i : Fin (k + 1) =>
          finSumInt (fun j : Fin (k + 1) => v' i * cartanEntry i j * v' j)) := by
        apply finSumInt_congr; intro i
        apply finSumInt_congr; intro j
        have hce : cartanEntry i.castSucc j.castSucc = cartanEntry i j := by
          unfold cartanEntry
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
            simp [hij, hne]
        rw [hce]
      have hdiag : cartanEntry (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = -2 :=
        if_pos rfl
      rw [hcast, hdiag]
      omega
    have hrow1 :
        finSumInt (fun i : Fin (k + 1) => v i.castSucc * cartanEntry i.castSucc ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
        v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ * v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
      rw [finSumInt_single ⟨k, Nat.lt_succ_self k⟩]
      · have hce : cartanEntry (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 1 := by
          unfold cartanEntry
          have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc ≠ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          rw [if_neg hne]; simp
        rw [hce, Int.mul_one]
        rfl
      · intro i hi
        have hlt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
        have hce : cartanEntry i.castSucc ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 := by
          unfold cartanEntry
          have h1 : i.castSucc ≠ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have h2 : ¬ (i.castSucc.val + 1 = k + 1 ∨ k + 1 + 1 = i.castSucc.val) := by simp; omega
          rw [if_neg h1, if_neg h2]
        rw [hce, Int.mul_zero, Int.zero_mul]
    have hrow2 :
        finSumInt (fun j : Fin (k + 1) => v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * cartanEntry ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j.castSucc * v j.castSucc) =
        v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := by
      rw [finSumInt_single ⟨k, Nat.lt_succ_self k⟩]
      · have hce : cartanEntry ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc = 1 := by
          unfold cartanEntry
          have hne : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := by
            intro h; have := congrArg Fin.val h; simp at this
          rw [if_neg hne]; simp
        rw [hce, Int.mul_one]
        rfl
      · intro j hj
        have hlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))
        have hce : cartanEntry ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j.castSucc = 0 := by
          unfold cartanEntry
          have h1 : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) ≠ j.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have h2 : ¬ (k + 1 + 1 = j.castSucc.val ∨ j.castSucc.val + 1 = k + 1) := by simp; omega
          rw [if_neg h1, if_neg h2]
        rw [hce, Int.mul_zero, Int.zero_mul]
    rw [hexpand, hrow1, hrow2]
    show -(cartanForm (k + 1) v' +
          v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ * v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ +
          v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ +
          v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * (-2) * v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
        sqDiff (k + 1) v' +
        (v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ - v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) *
        (v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ - v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) +
        v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    let a := v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩
    let b := v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    change -(cartanForm (k + 1) v' + a * b + b * a + b * (-2) * b) =
      sqDiff (k + 1) v' + (a - b) * (a - b) + b * b
    have hsq : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hdiag2 : b * (-2) * b = -(b * b) - (b * b) := by
      have : b * (-2) = -b - b := by omega
      rw [this, Int.sub_mul, Int.neg_mul]
    have hvk : v' ⟨k, Nat.lt_succ_self k⟩ = a := rfl
    rw [hvk] at ih
    rw [hsq, hdiag2]
    omega

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at this
    exact this

private theorem sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1

private theorem sqDiff_nonneg : ∀ (n : Nat) (v : Fin n → Int), 0 ≤ sqDiff n v
  | 0, _ => Int.le_refl 0
  | 1, v => sq_nonneg (v ⟨0, Nat.zero_lt_one⟩)
  | k + 2, _ =>
    Int.add_nonneg (sqDiff_nonneg (k + 1) _) (sq_nonneg _)

private theorem sqDiff_zero_all : ∀ (k : Nat) (v : Fin (k + 1) → Int),
    sqDiff (k + 1) v = 0 → v ⟨k, Nat.lt_succ_self k⟩ = 0 → ∀ i, v i = 0
  | 0, _, _, h0, i => by
    have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    rw [this]; exact h0
  | k + 1, v, hsd, hlast, i => by
    have h1 : 0 ≤ sqDiff (k + 1) (fun j : Fin (k + 1) => v j.castSucc) := sqDiff_nonneg _ _
    have h2 : 0 ≤ (v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ - v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) *
                  (v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ - v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) :=
      sq_nonneg _
    have hsd' : sqDiff (k + 1) (fun j : Fin (k + 1) => v j.castSucc) = 0 := by
      change sqDiff (k + 1) (fun j : Fin (k + 1) => v j.castSucc) + _ = 0 at hsd
      omega
    have hdiff0 : (v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ - v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) *
                  (v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ - v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = 0 := by
      change sqDiff (k + 1) (fun j : Fin (k + 1) => v j.castSucc) + _ = 0 at hsd
      omega
    have hprev : v ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ = 0 := by
      have := sq_eq_zero hdiff0
      omega
    by_cases hi : i.val = k + 1
    · have : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hi
      rw [this]; exact hlast
    · have hilt : i.val < k + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
      exact sqDiff_zero_all k (fun j : Fin (k + 1) => v j.castSucc) hsd' hprev ⟨i.val, hilt⟩

private theorem cartanForm_neg_def : ∀ {n : Nat} (v : Fin n → Int),
    (∃ k, v k ≠ 0) → cartanForm n v < 0
  | 0, _, ⟨k0, _⟩ => Fin.elim0 k0
  | r + 1, v, ⟨k0, hk0⟩ => by
    have hneg := cartanForm_eq_neg_sqDiff r v
    have hge1 : 0 ≤ sqDiff (r + 1) v := sqDiff_nonneg (r + 1) v
    have hge2 : 0 ≤ v ⟨r, Nat.lt_succ_self r⟩ * v ⟨r, Nat.lt_succ_self r⟩ := sq_nonneg _
    have hne0 : sqDiff (r + 1) v + v ⟨r, Nat.lt_succ_self r⟩ * v ⟨r, Nat.lt_succ_self r⟩ ≠ 0 := by
      intro hz
      have hsd0 : sqDiff (r + 1) v = 0 := by omega
      have hsq0 : v ⟨r, Nat.lt_succ_self r⟩ * v ⟨r, Nat.lt_succ_self r⟩ = 0 := by omega
      have hlast0 : v ⟨r, Nat.lt_succ_self r⟩ = 0 := sq_eq_zero hsq0
      exact hk0 (sqDiff_zero_all r v hsd0 hlast0 k0)
    omega

private theorem part4_core (F : OrderedField) (m : Nat) (p : Fin m → F.Carrier)
    (hmono : ∀ j1 j2 : Fin m, j1.val < j2.val → F.lt (p j1) (p j2)) :
    (∀ k l : Fin (m - 1),
      coreInter m p k l =
        if k = l then -2
        else if k.val + 1 = l.val ∨ l.val + 1 = k.val then 1
        else 0) ∧
    (∀ v : Fin (m - 1) → Int,
      (∃ k, v k ≠ 0) →
      finSumInt (fun k => finSumInt (fun l => v k * coreInter m p k l * v l)) < 0) := by
  have hpinj : ∀ j1 j2 : Fin m, p j1 = p j2 → j1 = j2 := by
    intro j1 j2 heq
    by_cases hlt : j1.val < j2.val
    · exact absurd (heq ▸ hmono j1 j2 hlt) (F.lt_irrefl _)
    · by_cases hgt : j2.val < j1.val
      · exact absurd (heq ▸ hmono j2 j1 hgt) (F.lt_irrefl _)
      · exact Fin.ext (by omega)
  have hmat : ∀ k l : Fin (m - 1), coreInter m p k l = cartanEntry k l := by
    intro k l
    unfold coreInter cartanEntry
    by_cases hkl : k = l
    · rw [if_pos hkl, if_pos hkl]
    · rw [if_neg hkl, if_neg hkl]
      dsimp only
      have hiff :
          (p ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)⟩ = p ⟨l.val + 1, Nat.add_lt_of_lt_sub l.isLt⟩ ∨
           p ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = p ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.sub_le m 1)⟩) ↔
          (k.val + 1 = l.val ∨ l.val + 1 = k.val) := by
        constructor
        · rintro (h | h)
          · exact Or.inr (congrArg Fin.val (hpinj _ _ h)).symm
          · exact Or.inl (congrArg Fin.val (hpinj _ _ h))
        · rintro (h | h)
          · exact Or.inr (congrArg p (Fin.ext h))
          · exact Or.inl (congrArg p (Fin.ext h.symm))
      by_cases h : k.val + 1 = l.val ∨ l.val + 1 = k.val
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  refine ⟨hmat, ?_⟩
  intro v ⟨k0, hk0⟩
  have heq_form :
      finSumInt (fun k => finSumInt (fun l => v k * coreInter m p k l * v l)) =
      cartanForm (m - 1) v := by
    unfold cartanForm
    apply finSumInt_congr; intro k
    apply finSumInt_congr; intro l
    rw [hmat k l]
  rw [heq_form]
  exact cartanForm_neg_def v ⟨k0, hk0⟩

end OMA.S_mo_328197

theorem OMA.solution : type_of% @OMA.S_mo_328197.main :=
  ⟨OMA.S_mo_328197.part1_smooth,
   OMA.S_mo_328197.part2_reduction,
   OMA.S_mo_328197.part3_affinization,
   OMA.S_mo_328197.part4_core⟩
