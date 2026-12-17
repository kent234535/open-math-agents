import OMAStatements.S_mo_282926

open OMA.S_mo_282926

private lemma grp_inv_inv {G : Type} (M : GroupData G) (x : G) : M.inv (M.inv x) = x := by
  have h1 : M.mul (M.inv (M.inv x)) (M.mul (M.inv x) x) = M.inv (M.inv x) := by
    rw [M.inv_mul_cancel, M.mul_one]
  have h2 : M.mul (M.inv (M.inv x)) (M.mul (M.inv x) x) = x := by
    rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]
  exact h1.symm.trans h2

private lemma grp_inv_mul {G : Type} (M : GroupData G) (x y : G) :
    M.inv (M.mul x y) = M.mul (M.inv y) (M.inv x) := by
  have h1 : M.mul (M.inv (M.mul x y)) (M.mul (M.mul x y) (M.mul (M.inv y) (M.inv x))) =
      M.mul (M.inv y) (M.inv x) := by
    rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]
  have h2 : M.mul (M.mul x y) (M.mul (M.inv y) (M.inv x)) = M.one := by
    rw [M.mul_assoc x y (M.mul (M.inv y) (M.inv x)),
      ← M.mul_assoc y (M.inv y) (M.inv x), M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]
  rw [h2, M.mul_one] at h1
  exact h1

private lemma grp_inv_one {G : Type} (M : GroupData G) : M.inv M.one = M.one := by
  have h := M.mul_one (M.inv M.one)
  rw [M.inv_mul_cancel] at h
  exact h.symm

private lemma mul_left_step {G : Type} (M : GroupData G) (g u v : G) :
    M.mul (M.inv (M.mul g u)) (M.mul g v) = M.mul (M.inv u) v := by
  rw [grp_inv_mul, M.mul_assoc, ← M.mul_assoc (M.inv g) g v, M.inv_mul_cancel, M.one_mul]

private lemma isPath_map_mul_left {G : Type} (M : GroupData G) (S : G → Prop) (g : G) :
    ∀ p : List G, IsPath G M S p → IsPath G M S (p.map (M.mul g))
  | [], h => h
  | [_], _ => trivial
  | u :: v :: rest, ⟨hstep, hrest⟩ => by
    refine ⟨?_, isPath_map_mul_left M S g (v :: rest) hrest⟩
    rw [mul_left_step]
    exact hstep

private lemma pathBetween_map_mul_left {G : Type} (M : GroupData G) (S : G → Prop)
    (g x y : G) {p : List G} (hp : PathBetween G M S x y p) :
    PathBetween G M S (M.mul g x) (M.mul g y) (p.map (M.mul g)) := by
  rcases hp with ⟨hpath, hhead, hlast⟩
  refine ⟨isPath_map_mul_left M S g p hpath, ?_, ?_⟩
  · rw [List.head?_map, hhead]; rfl
  · rw [List.getLast?_map, hlast]; rfl

private lemma distLe_mul_left {G : Type} (M : GroupData G) (S : G → Prop)
    (g x y : G) {n : Nat} (hd : DistLe G M S x y n) :
    DistLe G M S (M.mul g x) (M.mul g y) n := by
  rcases hd with ⟨p, hp, hlen⟩
  refine ⟨p.map (M.mul g), pathBetween_map_mul_left M S g x y hp, ?_⟩
  simpa using hlen

private lemma getLast?_append_cons {α : Type} :
    ∀ (p : List α) (c : α) (cs : List α), (p ++ c :: cs).getLast? = (c :: cs).getLast?
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: y :: ys, c, cs => getLast?_append_cons (y :: ys) c cs

private lemma isPath_append_tail {G : Type} (M : GroupData G) (S : G → Prop) :
    ∀ (p q : List G) (y : G),
      IsPath G M S p → p.getLast? = some y →
      IsPath G M S q → q.head? = some y →
      IsPath G M S (p ++ q.tail)
  | [], _, _, hp, _, _, _ => False.elim hp
  | [x], q, y, _, hlast, hq, hhead => by
    cases q with
    | nil => exact False.elim hq
    | cons z zs =>
      have hxy : x = y := Option.some.inj (by simpa using hlast)
      have hzy : z = y := Option.some.inj (by simpa using hhead)
      subst hxy; subst hzy
      exact hq
  | x :: y :: rest, q, z, ⟨hstep, hrest⟩, hlast, hq, hhead => by
    have hlast' : (y :: rest).getLast? = some z := by simpa using hlast
    exact ⟨hstep, isPath_append_tail M S (y :: rest) q z hrest hlast' hq hhead⟩

private lemma getLast?_append_tail {G : Type} :
    ∀ (p q : List G) (y z : G),
      p ≠ [] → p.getLast? = some y → q.head? = some y → q.getLast? = some z →
      (p ++ q.tail).getLast? = some z
  | _, [], _, _, _, _, hhead, _ => by simp at hhead
  | p, [u], y, z, _, hlast, hhead, hqlast => by
    have huy : u = y := Option.some.inj (by simpa using hhead)
    have huz : u = z := Option.some.inj (by simpa using hqlast)
    subst huy; subst huz
    simpa using hlast
  | p, _ :: c :: cs, _, z, _, _, _, hqlast => by
    rw [List.tail_cons, getLast?_append_cons]
    simpa using hqlast

private lemma pathBetween_trans {G : Type} (M : GroupData G) (S : G → Prop)
    {x y z : G} {p q : List G}
    (hp : PathBetween G M S x y p) (hq : PathBetween G M S y z q) :
    PathBetween G M S x z (p ++ q.tail) ∧
    (p ++ q.tail).length - 1 = (p.length - 1) + (q.length - 1) := by
  rcases hp with ⟨hpPath, hpHead, hpLast⟩
  rcases hq with ⟨hqPath, hqHead, hqLast⟩
  have hpNe : p ≠ [] := by intro h; subst h; exact hpPath
  have hqNe : q ≠ [] := by intro h; subst h; exact hqPath
  refine ⟨⟨isPath_append_tail M S p q y hpPath hpLast hqPath hqHead, ?_, ?_⟩, ?_⟩
  · cases p with
    | nil => exact False.elim hpPath
    | cons _ _ => simpa using hpHead
  · exact getLast?_append_tail p q y z hpNe hpLast hqHead hqLast
  · rw [List.length_append, List.length_tail]
    have h1 : 1 ≤ p.length := List.length_pos_iff.mpr hpNe
    have h2 : 1 ≤ q.length := List.length_pos_iff.mpr hqNe
    omega

private lemma distLe_trans {G : Type} (M : GroupData G) (S : G → Prop)
    {x y z : G} {m n : Nat}
    (h1 : DistLe G M S x y m) (h2 : DistLe G M S y z n) :
    DistLe G M S x z (m + n) := by
  rcases h1 with ⟨p, hp, hpm⟩
  rcases h2 with ⟨q, hq, hqn⟩
  have ⟨hpq, hlen⟩ := pathBetween_trans M S hp hq
  exact ⟨p ++ q.tail, hpq, by omega⟩

private lemma isPath_append_singleton {G : Type} (M : GroupData G) (S : G → Prop) :
    ∀ (p : List G) (y z : G),
      IsPath G M S p → p.getLast? = some y → S (M.mul (M.inv y) z) →
      IsPath G M S (p ++ [z])
  | [], _, _, hp, _, _ => False.elim hp
  | [x], y, z, _, hlast, hstep => by
    have hxy : x = y := Option.some.inj (by simpa using hlast)
    subst hxy
    exact ⟨hstep, trivial⟩
  | x :: y :: rest, u, z, ⟨hs, hrest⟩, hlast, hstep => by
    have hlast' : (y :: rest).getLast? = some u := by simpa using hlast
    exact ⟨hs, isPath_append_singleton M S (y :: rest) u z hrest hlast' hstep⟩

private lemma isPath_reverse {G : Type} (M : GroupData G) (S : G → Prop)
    (hsym : ∀ s, S s → S (M.inv s)) :
    ∀ (p : List G), IsPath G M S p → IsPath G M S p.reverse
  | [], hp => False.elim hp
  | [_], _ => trivial
  | x :: y :: rest, ⟨hstep, hrest⟩ => by
    have hrev := isPath_reverse M S hsym (y :: rest) hrest
    have hlast : (y :: rest).reverse.getLast? = some y := by
      rw [List.getLast?_reverse]; rfl
    have hinv : S (M.mul (M.inv y) x) := by
      have h := hsym _ hstep
      rw [grp_inv_mul, grp_inv_inv] at h
      exact h
    simpa [List.reverse_cons] using isPath_append_singleton M S (y :: rest).reverse y x hrev hlast hinv

private lemma distLe_symm {G : Type} (M : GroupData G) (S : G → Prop)
    (hsym : ∀ s, S s → S (M.inv s)) {x y : G} {n : Nat}
    (hd : DistLe G M S x y n) : DistLe G M S y x n := by
  rcases hd with ⟨p, ⟨hpath, hhead, hlast⟩, hlen⟩
  refine ⟨p.reverse, ⟨isPath_reverse M S hsym p hpath, ?_, ?_⟩, ?_⟩
  · rw [List.head?_reverse]; exact hlast
  · rw [List.getLast?_reverse]; exact hhead
  · simpa using hlen

private lemma distLe_refl {G : Type} (M : GroupData G) (S : G → Prop) (x : G) (n : Nat) :
    DistLe G M S x x n :=
  ⟨[x], ⟨trivial, rfl, rfl⟩, by simp⟩

private lemma distLe_edge {G : Type} (M : GroupData G) (S : G → Prop) {x y : G}
    (hstep : S (M.mul (M.inv x) y)) : DistLe G M S x y 1 :=
  ⟨[x, y], ⟨⟨hstep, trivial⟩, rfl, rfl⟩, by simp⟩

private lemma qc_build_T_path_aux {G : Type} (M : GroupData G) (S H : G → Prop) (k : Nat)
    (hsym : ∀ s, S s → S (M.inv s)) (hH : IsSubgroup G M H) :
    let T : G → Prop := fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)
    ∀ (rest : List G) (u v y hu0 : G),
      PathBetween G M S u y (u :: v :: rest) →
      H y → H hu0 → DistLe G M S u hu0 k →
      (∀ w ∈ (u :: v :: rest), ∃ h, H h ∧ DistLe G M S w h k) →
      DistLe G M T hu0 y ((u :: v :: rest).length - 1)
  | [], u, v, y, hu0, ⟨⟨hstep, _⟩, _, hlast⟩, hy, hhu0, hdu, _ => by
    have hvy : v = y := Option.some.inj (by simpa using hlast)
    subst hvy
    have hd_hu0_u : DistLe G M S hu0 u k := distLe_symm M S hsym hdu
    have hd_u_y : DistLe G M S u v 1 := distLe_edge M S hstep
    have hd_hu0_y : DistLe G M S hu0 v (k + 1) := distLe_trans M S hd_hu0_u hd_u_y
    have hd_step : DistLe G M S M.one (M.mul (M.inv hu0) v) (2 * k + 1) := by
      have h1 := distLe_mul_left M S (M.inv hu0) hu0 v hd_hu0_y
      rw [M.inv_mul_cancel] at h1
      rcases h1 with ⟨q, hq, hql⟩
      exact ⟨q, hq, by omega⟩
    have hTstep : H (M.mul (M.inv hu0) v) ∧ DistLe G M S M.one (M.mul (M.inv hu0) v) (2 * k + 1) :=
      ⟨hH.2.1 _ _ (hH.2.2 _ hhu0) hy, hd_step⟩
    exact distLe_edge M (fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)) hTstep
  | w :: rest', u, v, y, hu0, ⟨⟨hstep, hrest⟩, _, hlast⟩, hy, hhu0, hdu, hnear => by
    have ⟨hv0, hhv0, hdv⟩ := hnear v (List.mem_cons_of_mem u (List.mem_cons_self ..))
    have hd_hu0_u : DistLe G M S hu0 u k := distLe_symm M S hsym hdu
    have hd_u_v : DistLe G M S u v 1 := distLe_edge M S hstep
    have hd_hu0_hv0 : DistLe G M S hu0 hv0 (k + 1 + k) :=
      distLe_trans M S (distLe_trans M S hd_hu0_u hd_u_v) hdv
    have hd_step : DistLe G M S M.one (M.mul (M.inv hu0) hv0) (2 * k + 1) := by
      have h1 := distLe_mul_left M S (M.inv hu0) hu0 hv0 hd_hu0_hv0
      rw [M.inv_mul_cancel] at h1
      rcases h1 with ⟨q, hq, hql⟩
      exact ⟨q, hq, by omega⟩
    have hTstep : H (M.mul (M.inv hu0) hv0) ∧ DistLe G M S M.one (M.mul (M.inv hu0) hv0) (2 * k + 1) :=
      ⟨hH.2.1 _ _ (hH.2.2 _ hhu0) hhv0, hd_step⟩
    have hfirst := distLe_edge M (fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)) hTstep
    have hpath' : PathBetween G M S v y (v :: w :: rest') :=
      ⟨hrest, rfl, by simpa using hlast⟩
    have hnear' : ∀ z ∈ (v :: w :: rest'), ∃ h, H h ∧ DistLe G M S z h k :=
      fun z hz => hnear z (List.mem_cons_of_mem u hz)
    have htail := qc_build_T_path_aux M S H k hsym hH rest' v w y hv0 hpath' hy hhv0 hdv hnear'
    have hcomb := distLe_trans M (fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)) hfirst htail
    rcases hcomb with ⟨q, hq, hql⟩
    exact ⟨q, hq, by simp at hql ⊢; omega⟩

private lemma qc_T_to_S_path {G : Type} (M : GroupData G) (S H : G → Prop) (k : Nat) :
    let T : G → Prop := fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)
    ∀ (p : List G) (x y : G),
      PathBetween G M T x y p →
      DistLe G M S x y ((2 * k + 1) * (p.length - 1))
  | [], _, _, ⟨hp, _, _⟩ => False.elim hp
  | [u], x, y, ⟨_, hhead, hlast⟩ => by
    have hux : u = x := Option.some.inj (by simpa using hhead)
    have huy : u = y := Option.some.inj (by simpa using hlast)
    subst hux; subst huy
    exact distLe_refl M S u 0
  | u :: v :: rest, x, y, ⟨⟨hstep, hrest⟩, hhead, hlast⟩ => by
    have hux : u = x := Option.some.inj (by simpa using hhead)
    subst hux
    have hd_uv : DistLe G M S u v (2 * k + 1) := by
      have h1 := distLe_mul_left M S u M.one (M.mul (M.inv u) v) hstep.2
      rw [M.mul_one, ← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at h1
      exact h1
    have htail := qc_T_to_S_path M S H k (v :: rest) v y ⟨hrest, rfl, by simpa using hlast⟩
    have hcomb := distLe_trans M S hd_uv htail
    rcases hcomb with ⟨q, hq, hql⟩
    refine ⟨q, hq, ?_⟩
    have hlen : (2 * k + 1) + (2 * k + 1) * ((v :: rest).length - 1) =
        (2 * k + 1) * ((u :: v :: rest).length - 1) := by
      simp [Nat.mul_succ, Nat.add_comm]
    omega

private lemma qc_left_coset {G : Type} (M : GroupData G) (S H : G → Prop) (k : Nat)
    (hqc : IsQuasiconvex G M S H k) (g : G) :
    IsQuasiconvex G M S (fun x => H (M.mul (M.inv g) x)) k := by
  intro x y p hx hy ⟨hp, hmin⟩ v hv
  have hp' : PathBetween G M S (M.mul (M.inv g) x) (M.mul (M.inv g) y) (p.map (M.mul (M.inv g))) :=
    pathBetween_map_mul_left M S (M.inv g) x y hp
  have hgeo' : IsGeodesic G M S (M.mul (M.inv g) x) (M.mul (M.inv g) y) (p.map (M.mul (M.inv g))) := by
    refine ⟨hp', ?_⟩
    intro q hq
    have hq' := pathBetween_map_mul_left M S g _ _ hq
    rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul, ← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at hq'
    have hle := hmin (q.map (M.mul g)) hq'
    simpa using hle
  have hv' : M.mul (M.inv g) v ∈ p.map (M.mul (M.inv g)) := List.mem_map_of_mem hv
  have ⟨h, hh, hdist⟩ := hqc _ _ _ hx hy hgeo' _ hv'
  refine ⟨M.mul g h, ?_, ?_⟩
  · dsimp
    rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]
    exact hh
  · have h1 := distLe_mul_left M S g (M.mul (M.inv g) v) h hdist
    rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at h1
    exact h1

-- ============================================================
-- Free group F_2 = <a, b> as reduced words
-- ============================================================

private lemma invLetter_inv (x : Letter) : invLetter (invLetter x) = x := by
  cases x <;> rfl

private lemma isReduced_tail {x : Letter} {w : List Letter}
    (h : isReduced (x :: w) = true) : isReduced w = true := by
  cases w with
  | nil => rfl
  | cons y rest =>
    simp only [isReduced, Bool.and_eq_true] at h
    exact h.2

private lemma isReduced_consRed (x : Letter) :
    ∀ w : List Letter, isReduced w = true → isReduced (consRed x w) = true
  | [], _ => rfl
  | y :: rest, hw => by
    dsimp [consRed]
    cases hxy : (x == invLetter y)
    · dsimp
      simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, hw⟩
      intro heq
      subst heq
      have ht : (invLetter y == invLetter y) = true := beq_self_eq_true _
      rw [ht] at hxy
      cases hxy
    · exact isReduced_tail hw

private lemma isReduced_mulWord :
    ∀ u v : List Letter, isReduced v = true → isReduced (mulWord u v) = true
  | [], _, hv => hv
  | x :: u, v, hv => isReduced_consRed x _ (isReduced_mulWord u v hv)

private lemma isReduced_invWord :
    ∀ u : List Letter, isReduced (invWord u) = true
  | [] => rfl
  | x :: u => isReduced_mulWord (invWord u) [invLetter x] rfl

private lemma consRed_inv_cancel (x : Letter) :
    ∀ w : List Letter, isReduced w = true → consRed x (consRed (invLetter x) w) = w
  | [], _ => by
    dsimp [consRed]
    rw [invLetter_inv, beq_self_eq_true]
    rfl
  | y :: rest, hw => by
    dsimp [consRed]
    cases hxy : (invLetter x == invLetter y)
    · dsimp [consRed]
      rw [invLetter_inv, beq_self_eq_true]
      rfl
    · have hEq : x = y := by
        have h1 : invLetter x = invLetter y := beq_iff_eq.mp hxy
        have h2 := congrArg invLetter h1
        rw [invLetter_inv, invLetter_inv] at h2
        exact h2
      subst hEq
      cases rest with
      | nil => rfl
      | cons z zs =>
        dsimp [consRed]
        simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
        have hne : (x == invLetter z) = false := beq_false_of_ne hw.1
        rw [hne]
        rfl

private lemma mulWord_consRed :
    ∀ (x : Letter) (u v : List Letter),
      isReduced u = true → isReduced v = true →
      mulWord (consRed x u) v = consRed x (mulWord u v)
  | _, [], _, _, _ => rfl
  | x, y :: rest, v, _, hv => by
    dsimp [consRed, mulWord]
    cases hxy : (x == invLetter y)
    · rfl
    · have hEq : x = invLetter y := beq_iff_eq.mp hxy
      subst hEq
      have hred : isReduced (mulWord rest v) = true := isReduced_mulWord rest v hv
      have hcancel := consRed_inv_cancel (invLetter y) (mulWord rest v) hred
      rw [invLetter_inv] at hcancel
      exact hcancel.symm

private lemma mulWord_assoc :
    ∀ (u v w : List Letter),
      isReduced u = true → isReduced v = true → isReduced w = true →
      mulWord (mulWord u v) w = mulWord u (mulWord v w)
  | [], _, _, _, _, _ => rfl
  | x :: u, v, w, hu, hv, hw => by
    dsimp [mulWord]
    have hu' : isReduced u = true := isReduced_tail hu
    have huv : isReduced (mulWord u v) = true := isReduced_mulWord u v hv
    rw [mulWord_consRed x (mulWord u v) w huv hw, mulWord_assoc u v w hu' hv hw]

private lemma mulWord_nil_right :
    ∀ u : List Letter, isReduced u = true → mulWord u [] = u
  | [], _ => rfl
  | x :: u, hu => by
    dsimp [mulWord]
    have hu' : isReduced u = true := isReduced_tail hu
    rw [mulWord_nil_right u hu']
    cases u with
    | nil => rfl
    | cons y rest =>
      dsimp [consRed]
      simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu
      have hne : (x == invLetter y) = false := beq_false_of_ne hu.1
      rw [hne]
      rfl

private lemma mulWord_inv_right :
    ∀ u : List Letter, isReduced u = true → mulWord u (invWord u) = []
  | [], _ => rfl
  | x :: u, hu => by
    dsimp [mulWord, invWord]
    have hu' : isReduced u = true := isReduced_tail hu
    rw [← mulWord_assoc u (invWord u) [invLetter x] hu' (isReduced_invWord u) rfl,
      mulWord_inv_right u hu']
    dsimp [mulWord, consRed]
    rw [invLetter_inv]
    simp

private lemma mulWord_inv_left :
    ∀ u : List Letter, isReduced u = true → mulWord (invWord u) u = []
  | [], _ => rfl
  | x :: u, hu => by
    dsimp [invWord]
    have hu' : isReduced u = true := isReduced_tail hu
    rw [mulWord_assoc (invWord u) [invLetter x] (x :: u) (isReduced_invWord u) rfl hu]
    have hstep : mulWord [invLetter x] (x :: u) = u := by
      dsimp [mulWord, consRed]
      simp
    rw [hstep, mulWord_inv_left u hu']

private def f2Group : GroupData F2 where
  one := ⟨[], rfl⟩
  mul u v := ⟨mulWord u.val v.val, isReduced_mulWord u.val v.val v.property⟩
  inv u := ⟨invWord u.val, isReduced_invWord u.val⟩
  mul_assoc u v w := Subtype.ext (mulWord_assoc u.val v.val w.val u.property v.property w.property)
  one_mul _ := Subtype.ext rfl
  mul_one u := Subtype.ext (mulWord_nil_right u.val u.property)
  inv_mul_cancel u := Subtype.ext (mulWord_inv_left u.val u.property)
  mul_inv_cancel u := Subtype.ext (mulWord_inv_right u.val u.property)

-- ============================================================
-- Word metric and 0-hyperbolicity of F_2
-- ============================================================

private lemma length_consRed_le (x : Letter) :
    ∀ w : List Letter, (consRed x w).length ≤ w.length + 1
  | [] => by simp [consRed]
  | y :: rest => by
    dsimp [consRed]
    cases (x == invLetter y) <;> simp <;> omega

private lemma length_mulWord_singleton_le :
    ∀ (w : List Letter) (s : Letter), (mulWord w [s]).length ≤ w.length + 1
  | [], _ => by simp [mulWord]
  | x :: rest, s => by
    dsimp [mulWord]
    have h1 := length_consRed_le x (mulWord rest [s])
    have h2 := length_mulWord_singleton_le rest s
    omega

private lemma f2Dist_step_le (u v : F2) (hgen : f2Gen (f2Group.mul (f2Group.inv u) v)) :
    ∀ base : F2, f2Dist base v ≤ f2Dist base u + 1 := by
  intro base
  have heq : f2Group.mul (f2Group.inv base) v =
      f2Group.mul (f2Group.mul (f2Group.inv base) u) (f2Group.mul (f2Group.inv u) v) := by
    rw [f2Group.mul_assoc, ← f2Group.mul_assoc u (f2Group.inv u) v,
      f2Group.mul_inv_cancel, f2Group.one_mul]
  dsimp [f2Dist]
  have hval : mulWord (invWord base.val) v.val =
      mulWord (mulWord (invWord base.val) u.val) (mulWord (invWord u.val) v.val) :=
    congrArg Subtype.val heq
  rw [hval]
  dsimp [f2Gen, f2Group] at hgen
  rcases hgen with h | h | h | h <;> rw [h] <;> exact length_mulWord_singleton_le _ _

private lemma f2Dist_le_path_length (base : F2) :
    ∀ (p : List F2) (u v : F2),
      PathBetween F2 f2Group f2Gen u v p →
      f2Dist base v ≤ f2Dist base u + (p.length - 1)
  | [], _, _, ⟨hp, _, _⟩ => False.elim hp
  | [x], u, v, ⟨_, hhead, hlast⟩ => by
    have hxu : x = u := Option.some.inj (by simpa using hhead)
    have hxv : x = v := Option.some.inj (by simpa using hlast)
    subst hxu; subst hxv
    simp
  | x :: y :: rest, u, v, ⟨⟨hstep, hrest⟩, hhead, hlast⟩ => by
    have hxu : x = u := Option.some.inj (by simpa using hhead)
    subst hxu
    have h1 := f2Dist_step_le x y hstep base
    have h2 := f2Dist_le_path_length base (y :: rest) y v ⟨hrest, rfl, by simpa using hlast⟩
    simp at h2 ⊢
    omega

private lemma f2_path_from_one :
    ∀ (w : List Letter) (hw : isReduced w = true),
      DistLe F2 f2Group f2Gen f2Group.one ⟨w, hw⟩ w.length
  | [], _ => distLe_refl f2Group f2Gen f2Group.one 0
  | x :: rest, hw => by
    have hrest : isReduced rest = true := isReduced_tail hw
    have ih := f2_path_from_one rest hrest
    have hstep : f2Gen ⟨[x], rfl⟩ := by
      cases x
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have h1 : DistLe F2 f2Group f2Gen f2Group.one ⟨[x], rfl⟩ 1 := by
      apply distLe_edge
      have : f2Group.mul (f2Group.inv f2Group.one) ⟨[x], rfl⟩ = ⟨[x], rfl⟩ := by
        rw [grp_inv_one, f2Group.one_mul]
      rw [this]; exact hstep
    have h2 := distLe_mul_left f2Group f2Gen ⟨[x], rfl⟩ f2Group.one ⟨rest, hrest⟩ ih
    rw [f2Group.mul_one] at h2
    have hmul : f2Group.mul ⟨[x], rfl⟩ ⟨rest, hrest⟩ = ⟨x :: rest, hw⟩ := by
      apply Subtype.ext
      dsimp [f2Group, mulWord]
      cases rest with
      | nil => rfl
      | cons y ys =>
        dsimp [consRed]
        simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
        have hne : (x == invLetter y) = false := beq_false_of_ne hw.1
        rw [hne]
        rfl
    rw [hmul] at h2
    have hcomb := distLe_trans f2Group f2Gen h1 h2
    rcases hcomb with ⟨p, hp, hpl⟩
    exact ⟨p, hp, by simp; omega⟩

private lemma f2_distLe_iff (u v : F2) (n : Nat) :
    DistLe F2 f2Group f2Gen u v n ↔ f2Dist u v ≤ n := by
  constructor
  · rintro ⟨p, hp, hlen⟩
    have h1 := f2Dist_le_path_length u p u v hp
    have h0 : f2Dist u u = 0 := by
      dsimp [f2Dist]
      rw [mulWord_inv_left u.val u.property]; rfl
    rw [h0] at h1
    omega
  · intro hle
    have h1 := f2_path_from_one (mulWord (invWord u.val) v.val)
      (isReduced_mulWord (invWord u.val) v.val v.property)
    have h2 := distLe_mul_left f2Group f2Gen u f2Group.one
      (f2Group.mul (f2Group.inv u) v) h1
    rw [f2Group.mul_one, ← f2Group.mul_assoc, f2Group.mul_inv_cancel, f2Group.one_mul] at h2
    rcases h2 with ⟨p, hp, hpl⟩
    exact ⟨p, hp, Nat.le_trans hpl hle⟩

private def lcp : List Letter → List Letter → Nat
  | x :: xs, y :: ys => if x == y then 1 + lcp xs ys else 0
  | _, _ => 0

private lemma lcp_ultrametric :
    ∀ x y z : List Letter, min (lcp x z) (lcp y z) ≤ lcp x y
  | [], _, _ => by simp [lcp]
  | _, [], _ => by simp [lcp]
  | _, _, [] => by simp [lcp]
  | l1 :: xs, l2 :: ys, l3 :: zs => by
    dsimp [lcp]
    by_cases h13 : l1 = l3
    · subst h13
      by_cases h21 : l2 = l1
      · subst h21
        simp only [beq_self_eq_true, ↓reduceIte]
        have ih := lcp_ultrametric xs ys zs
        omega
      · have hne : (l2 == l1) = false := beq_false_of_ne h21
        simp [hne]
    · have hne : (l1 == l3) = false := beq_false_of_ne h13
      simp [hne]

private lemma invWord_append_rev :
    ∀ u : List Letter, isReduced u = true →
      invWord u = (u.map invLetter).reverse
  | [], _ => rfl
  | x :: u, hu => by
    have hu' : isReduced u = true := isReduced_tail hu
    have ih := invWord_append_rev u hu'
    dsimp [invWord]
    rw [ih, List.map_cons, List.reverse_cons]
    have hno : ∀ (w : List Letter), isReduced (w ++ [invLetter x]) = true →
        mulWord w [invLetter x] = w ++ [invLetter x] := by
      intro w
      induction w with
      | nil => intro _; rfl
      | cons l1 ws ihw =>
        intro hred
        dsimp [mulWord]
        rw [ihw (isReduced_tail hred)]
        cases ws with
        | nil =>
          dsimp [consRed]
          simp only [List.cons_append, List.nil_append, isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hred
          have hne : (l1 == invLetter (invLetter x)) = false := beq_false_of_ne hred.1
          rw [hne]; rfl
        | cons l2 bs =>
          dsimp [consRed]
          simp only [List.cons_append, isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hred
          have hne : (l1 == invLetter l2) = false := beq_false_of_ne hred.1
          rw [hne]; rfl
    apply hno
    have hrev_red : ∀ v : List Letter, isReduced v = true →
        isReduced (v.map invLetter).reverse = true := by
      intro v
      induction v with
      | nil => intro _; rfl
      | cons l1 vs ihv =>
        intro hv
        have hstep : ∀ (w : List Letter) (c : Letter),
            isReduced w = true →
            (∀ l, w.getLast? = some l → l ≠ invLetter c) →
            isReduced (w ++ [c]) = true := by
          intro w
          induction w with
          | nil => intro _ _ _; rfl
          | cons d ds ihd =>
            intro c hdw hlast
            cases ds with
            | nil =>
              have hne : d ≠ invLetter c := hlast d rfl
              simp [isReduced, hne]
            | cons e es =>
              simp only [List.cons_append, isReduced, Bool.and_eq_true] at hdw ⊢
              exact ⟨hdw.1, ihd c hdw.2 (by simpa using hlast)⟩
        rw [List.map_cons, List.reverse_cons]
        apply hstep _ _ (ihv (isReduced_tail hv))
        intro l hl
        cases vs with
        | nil => simp at hl
        | cons l2 bs =>
          rw [List.map_cons, List.reverse_cons, getLast?_append_cons] at hl
          have hl_eq : l = invLetter l2 := (Option.some.inj (by simpa using hl)).symm
          subst hl_eq
          simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hv
          rw [invLetter_inv]
          intro heq
          exact hv.1 heq.symm
    simpa [List.map_cons, List.reverse_cons] using hrev_red (x :: u) hu

private lemma mulWord_no_cancel :
    ∀ (u v : List Letter), isReduced (u ++ v) = true → mulWord u v = u ++ v
  | [], _, _ => rfl
  | x :: u, v, hred => by
    dsimp [mulWord]
    rw [mulWord_no_cancel u v (isReduced_tail hred)]
    cases huv : u ++ v with
    | nil => rfl
    | cons y ys =>
      dsimp [consRed]
      have hred' : isReduced (x :: y :: ys) = true := by simpa [huv] using hred
      simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hred'
      have hne : (x == invLetter y) = false := beq_false_of_ne hred'.1
      rw [hne]
      rfl

private lemma isReduced_append_of_compat :
    ∀ (u v : List Letter),
      isReduced u = true → isReduced v = true →
      (∀ l1 l2, u.getLast? = some l1 → v.head? = some l2 → l1 ≠ invLetter l2) →
      isReduced (u ++ v) = true
  | [], _, _, hv, _ => hv
  | [_], [], _, _, _ => rfl
  | [l1], l2 :: bs, _, hv, hcompat => by
    have hne : l1 ≠ invLetter l2 := hcompat l1 l2 rfl rfl
    simp [isReduced, hne, hv]
  | l1 :: c :: cs, v, hu, hv, hcompat => by
    simp only [List.cons_append, isReduced, Bool.and_eq_true] at hu ⊢
    refine ⟨hu.1, isReduced_append_of_compat (c :: cs) v hu.2 hv ?_⟩
    intro x y hx hy
    exact hcompat x y (by simpa using hx) hy

private lemma length_inv_mul_eq_lcp :
    ∀ (u v : List Letter),
      isReduced u = true → isReduced v = true →
      (mulWord (invWord u) v).length + 2 * lcp u v = u.length + v.length
  | [], v, _, _ => by simp [invWord, mulWord, lcp]
  | u, [], hu, _ => by
    rw [mulWord_nil_right _ (isReduced_invWord u), invWord_append_rev u hu]
    simp [lcp]
  | x :: u', y :: v', hu, hv => by
    have hu' : isReduced u' = true := isReduced_tail hu
    have hv' : isReduced v' = true := isReduced_tail hv
    have hassoc : mulWord (invWord (x :: u')) (y :: v') =
        mulWord (invWord u') (consRed (invLetter x) (y :: v')) := by
      dsimp [invWord]
      exact mulWord_assoc (invWord u') [invLetter x] (y :: v') (isReduced_invWord u') rfl hv
    rw [hassoc]
    by_cases hxy : x = y
    · subst hxy
      have hcr : consRed (invLetter x) (x :: v') = v' := by
        dsimp [consRed]; simp
      rw [hcr]
      have hlcp : lcp (x :: u') (x :: v') = 1 + lcp u' v' := by simp [lcp]
      rw [hlcp]
      have ih := length_inv_mul_eq_lcp u' v' hu' hv'
      simp only [List.length_cons]
      omega
    · have hcr : consRed (invLetter x) (y :: v') = invLetter x :: y :: v' := by
        dsimp [consRed]
        have hne : (invLetter x == invLetter y) = false := by
          apply beq_false_of_ne
          intro heq
          have := congrArg invLetter heq
          rw [invLetter_inv, invLetter_inv] at this
          exact hxy this
        rw [hne]
        rfl
      rw [hcr]
      have hlcp : lcp (x :: u') (y :: v') = 0 := by
        dsimp [lcp]; rw [beq_false_of_ne hxy]; rfl
      rw [hlcp]
      have hred_full : isReduced (invWord u' ++ (invLetter x :: y :: v')) = true := by
        have hred_rhs : isReduced (invLetter x :: y :: v') = true := by
          simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq]
          refine ⟨?_, hv⟩
          intro heq
          have := congrArg invLetter heq
          rw [invLetter_inv, invLetter_inv] at this
          exact hxy this
        apply isReduced_append_of_compat (invWord u') (invLetter x :: y :: v')
          (isReduced_invWord u') hred_rhs
        intro l1 l2 ha hb
        have hbx : l2 = invLetter x := (Option.some.inj (by simpa using hb)).symm
        subst hbx
        rw [invLetter_inv]
        rw [invWord_append_rev u' hu'] at ha
        cases u' with
        | nil => simp at ha
        | cons z zs =>
          rw [List.map_cons, List.reverse_cons, getLast?_append_cons] at ha
          have ha_eq : l1 = invLetter z := (Option.some.inj (by simpa using ha)).symm
          subst ha_eq
          simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu
          intro heq
          exact hu.1 (by rw [← invLetter_inv x, ← heq, invLetter_inv])
      rw [mulWord_no_cancel _ _ hred_full, List.length_append, invWord_append_rev u' hu']
      simp only [List.length_reverse, List.length_map, List.length_cons]
      omega

private lemma f2Dist_mul_left (g u v : F2) :
    f2Dist (f2Group.mul g u) (f2Group.mul g v) = f2Dist u v := by
  dsimp [f2Dist]
  have h : f2Group.mul (f2Group.inv (f2Group.mul g u)) (f2Group.mul g v) =
      f2Group.mul (f2Group.inv u) v := mul_left_step f2Group g u v
  exact congrArg (fun t => t.val.length) h

private lemma f2_zero_hyperbolic (x y z w : F2) :
    f2Dist x y + f2Dist z w ≤ max (f2Dist x z + f2Dist y w) (f2Dist x w + f2Dist y z) := by
  let x' := f2Group.mul (f2Group.inv w) x
  let y' := f2Group.mul (f2Group.inv w) y
  let z' := f2Group.mul (f2Group.inv w) z
  have hxy : f2Dist x y = f2Dist x' y' := (f2Dist_mul_left (f2Group.inv w) x y).symm
  have hxz : f2Dist x z = f2Dist x' z' := (f2Dist_mul_left (f2Group.inv w) x z).symm
  have hyz : f2Dist y z = f2Dist y' z' := (f2Dist_mul_left (f2Group.inv w) y z).symm
  have hzw : f2Dist z w = z'.val.length := by
    have h1 := (f2Dist_mul_left (f2Group.inv w) z w).symm
    rw [f2Group.inv_mul_cancel] at h1
    rw [h1]
    change (mulWord (invWord z'.val) []).length = z'.val.length
    rw [mulWord_nil_right _ (isReduced_invWord z'.val), invWord_append_rev z'.val z'.property]
    simp
  have hyw : f2Dist y w = y'.val.length := by
    have h1 := (f2Dist_mul_left (f2Group.inv w) y w).symm
    rw [f2Group.inv_mul_cancel] at h1
    rw [h1]
    change (mulWord (invWord y'.val) []).length = y'.val.length
    rw [mulWord_nil_right _ (isReduced_invWord y'.val), invWord_append_rev y'.val y'.property]
    simp
  have hxw : f2Dist x w = x'.val.length := by
    have h1 := (f2Dist_mul_left (f2Group.inv w) x w).symm
    rw [f2Group.inv_mul_cancel] at h1
    rw [h1]
    change (mulWord (invWord x'.val) []).length = x'.val.length
    rw [mulWord_nil_right _ (isReduced_invWord x'.val), invWord_append_rev x'.val x'.property]
    simp
  rw [hxy, hxz, hyz, hzw, hyw, hxw]
  have e1 := length_inv_mul_eq_lcp x'.val y'.val x'.property y'.property
  have e2 := length_inv_mul_eq_lcp x'.val z'.val x'.property z'.property
  have e3 := length_inv_mul_eq_lcp y'.val z'.val y'.property z'.property
  have hu := lcp_ultrametric x'.val y'.val z'.val
  dsimp [f2Dist]
  omega

-- ============================================================
-- Subgroup <a> <= F_2: 0-quasiconvex, codim-1, abelian, 2-ended
-- ============================================================

private lemma mem_consRed {x : Letter} {w : List Letter} {c : Letter}
    (hc : c ∈ consRed x w) : c = x ∨ c ∈ w := by
  cases w with
  | nil =>
    simp [consRed] at hc
    exact Or.inl hc
  | cons y rest =>
    dsimp [consRed] at hc
    cases hxy : (x == invLetter y)
    · rw [hxy] at hc
      dsimp at hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr hmem
    · rw [hxy] at hc
      dsimp at hc
      exact Or.inr (List.mem_cons_of_mem y hc)

private lemma mem_mulWord :
    ∀ {u v : List Letter} {c : Letter}, c ∈ mulWord u v → c ∈ u ∨ c ∈ v
  | [], _, _, hc => Or.inr hc
  | x :: u, v, c, hc => by
    rcases mem_consRed hc with rfl | hmem
    · exact Or.inl (List.mem_cons_self ..)
    · rcases mem_mulWord hmem with hu | hv
      · exact Or.inl (List.mem_cons_of_mem x hu)
      · exact Or.inr hv

private lemma aSubgroup_isSubgroup : IsSubgroup F2 f2Group aSubgroup := by
  refine ⟨fun c hc => by simp [f2Group] at hc, ?_, ?_⟩
  · intro u v hu hv c hc
    rcases mem_mulWord hc with h1 | h2
    · exact hu c h1
    · exact hv c h2
  · intro u hu c hc
    rw [show (f2Group.inv u).val = (u.val.map invLetter).reverse from invWord_append_rev u.val u.property] at hc
    rw [List.mem_reverse, List.mem_map] at hc
    rcases hc with ⟨d, hd, rfl⟩
    rcases hu d hd with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

private lemma lcp_le_left : ∀ u w : List Letter, lcp u w ≤ u.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | x :: xs, y :: ys => by
    dsimp [lcp]
    cases (x == y)
    · exact Nat.zero_le _
    · have ih := lcp_le_left xs ys
      dsimp
      omega

private lemma mem_of_lcp_eq_length :
    ∀ {u w : List Letter}, lcp u w = u.length → ∀ c ∈ u, c ∈ w
  | [], _, _, _, hc => by simp at hc
  | _ :: _, [], h, _, _ => by simp [lcp] at h
  | x :: xs, y :: ys, h, c, hc => by
    dsimp [lcp] at h
    cases hxy : (x == y)
    · rw [hxy] at h
      simp at h
    · have heq : x = y := beq_iff_eq.mp hxy
      subst heq
      rw [hxy] at h
      dsimp at h
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (mem_of_lcp_eq_length (by omega) c hmem)

private lemma aSubgroup_quasiconvex_zero : IsQuasiconvex F2 f2Group f2Gen aSubgroup 0 := by
  intro x y p hx hy ⟨hp, hmin⟩ v hv
  have hsplit : ∀ (q : List F2) (p1 p2 : F2),
      PathBetween F2 f2Group f2Gen p1 p2 q →
      v ∈ q →
      f2Dist p1 v + f2Dist v p2 ≤ q.length - 1 := by
    intro q
    induction q with
    | nil => intro _ _ ⟨h, _, _⟩ _; exact False.elim h
    | cons u rest ih =>
      intro p1 p2 ⟨hpath, hhead, hlast⟩ hvq
      have hup1 : u = p1 := Option.some.inj (by simpa using hhead)
      subst hup1
      rcases List.mem_cons.mp hvq with rfl | hvr
      · have h0 : f2Dist v v = 0 := by
          dsimp [f2Dist]; rw [mulWord_inv_left v.val v.property]; rfl
        have h2 := f2Dist_le_path_length v (v :: rest) v p2 ⟨hpath, rfl, hlast⟩
        rw [h0] at h2 ⊢
        omega
      · cases rest with
        | nil => simp at hvr
        | cons w ws =>
          have ⟨hstep, hrest⟩ := hpath
          have h1 := f2Dist_step_le u w hstep u
          have h0 : f2Dist u u = 0 := by
            dsimp [f2Dist]; rw [mulWord_inv_left u.val u.property]; rfl
          rw [h0] at h1
          have htri : f2Dist u v ≤ f2Dist u w + f2Dist w v := by
            have hd1 : DistLe F2 f2Group f2Gen u w (f2Dist u w) := (f2_distLe_iff u w _).mpr (Nat.le_refl _)
            have hd2 : DistLe F2 f2Group f2Gen w v (f2Dist w v) := (f2_distLe_iff w v _).mpr (Nat.le_refl _)
            exact (f2_distLe_iff u v _).mp (distLe_trans f2Group f2Gen hd1 hd2)
          have hih := ih w p2 ⟨hrest, rfl, by simpa using hlast⟩ hvr
          simp at hih ⊢
          omega
  have hsum := hsplit p x y hp hv
  have hgeo_len : p.length - 1 ≤ f2Dist x y := by
    have ⟨q, hq, hql⟩ := (f2_distLe_iff x y (f2Dist x y)).mpr (Nat.le_refl _)
    have hle := hmin q hq
    omega
  let u := f2Group.mul (f2Group.inv x) v
  let w := f2Group.mul (f2Group.inv x) y
  have hwA : aSubgroup w := aSubgroup_isSubgroup.2.1 _ _ (aSubgroup_isSubgroup.2.2 _ hx) hy
  have h1 : f2Dist x v = u.val.length := rfl
  have h2 : f2Dist v y = (mulWord (invWord u.val) w.val).length := by
    have := f2Dist_mul_left (f2Group.inv x) v y
    exact this.symm
  have h3 : f2Dist x y = w.val.length := rfl
  have hlcp := length_inv_mul_eq_lcp u.val w.val u.property w.property
  have hlcp_le := lcp_le_left u.val w.val
  have hlcp_eq : lcp u.val w.val = u.val.length := by omega
  have huA : aSubgroup u := fun c hc => hwA c (mem_of_lcp_eq_length hlcp_eq c hc)
  have hvA : aSubgroup v := by
    have hv_eq : v = f2Group.mul x u := by
      dsimp [u]
      rw [← f2Group.mul_assoc, f2Group.mul_inv_cancel, f2Group.one_mul]
    rw [hv_eq]
    exact aSubgroup_isSubgroup.2.1 _ _ hx huA
  exact ⟨v, hvA, distLe_refl f2Group f2Gen v 0⟩

private def firstNonA : List Letter → Option Bool
  | [] => none
  | .a :: rest => firstNonA rest
  | .aInv :: rest => firstNonA rest
  | .b :: _ => some true
  | .bInv :: _ => some false

private lemma firstNonA_none_iff :
    ∀ w : List Letter, firstNonA w = none ↔ ∀ c ∈ w, c = .a ∨ c = .aInv
  | [] => by simp [firstNonA]
  | .a :: rest => by
    constructor
    · intro h c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact Or.inl rfl
      · exact (firstNonA_none_iff rest).mp h c hmem
    · intro h
      exact (firstNonA_none_iff rest).mpr (fun c hc => h c (List.mem_cons_of_mem .a hc))
  | .aInv :: rest => by
    constructor
    · intro h c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact Or.inr rfl
      · exact (firstNonA_none_iff rest).mp h c hmem
    · intro h
      exact (firstNonA_none_iff rest).mpr (fun c hc => h c (List.mem_cons_of_mem .aInv hc))
  | .b :: _ => by
    constructor
    · intro h; simp [firstNonA] at h
    · intro h
      have hb := h .b (List.mem_cons_self ..)
      rcases hb with hb | hb <;> cases hb
  | .bInv :: _ => by
    constructor
    · intro h; simp [firstNonA] at h
    · intro h
      have hb := h .bInv (List.mem_cons_self ..)
      rcases hb with hb | hb <;> cases hb

private lemma firstNonA_consRed_a (x : Letter) (hx : x = .a ∨ x = .aInv) :
    ∀ w : List Letter, firstNonA (consRed x w) = firstNonA w
  | [] => by rcases hx with rfl | rfl <;> rfl
  | y :: _ => by
    dsimp [consRed]
    rcases hx with rfl | rfl <;> cases y <;> rfl

private lemma firstNonA_mulWord_left :
    ∀ (h w : List Letter), (∀ c ∈ h, c = .a ∨ c = .aInv) →
      firstNonA (mulWord h w) = firstNonA w
  | [], _, _ => rfl
  | x :: hs, w, hh => by
    dsimp [mulWord]
    have hx := hh x (List.mem_cons_self ..)
    have hrest : ∀ c ∈ hs, c = .a ∨ c = .aInv := fun c hc => hh c (List.mem_cons_of_mem x hc)
    rw [firstNonA_consRed_a x hx, firstNonA_mulWord_left hs w hrest]

private lemma mulWord_singleton_keep_head (s : Letter) :
    ∀ (u : List Letter) (l1 l2 : Letter),
      isReduced (l1 :: l2 :: u) = true →
      ∃ t, mulWord (l1 :: l2 :: u) [s] = l1 :: t
  | [], l1, l2, hred => by
    dsimp [mulWord, consRed]
    cases h2s : (l2 == invLetter s)
    · dsimp [consRed]
      simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hred
      rw [beq_false_of_ne hred.1]
      exact ⟨_, rfl⟩
    · exact ⟨[], rfl⟩
  | c :: cs, l1, l2, hred => by
    have ⟨t, ht⟩ := mulWord_singleton_keep_head s cs l2 c (isReduced_tail hred)
    change ∃ t', consRed l1 (mulWord (l2 :: c :: cs) [s]) = l1 :: t'
    rw [ht]
    dsimp [consRed]
    simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hred
    rw [beq_false_of_ne hred.1]
    exact ⟨_, rfl⟩

private lemma firstNonA_mulWord_singleton_red :
    ∀ (w : List Letter) (s : Letter),
      isReduced w = true →
      firstNonA w ≠ none →
      firstNonA (mulWord w [s]) ≠ none →
      firstNonA (mulWord w [s]) = firstNonA w
  | [], _, _, h0, _ => False.elim (h0 rfl)
  | .a :: rest, s, hw, h1, h2 => by
    dsimp [mulWord] at h2 ⊢
    rw [firstNonA_consRed_a .a (Or.inl rfl)] at h2 ⊢
    exact firstNonA_mulWord_singleton_red rest s (isReduced_tail hw) h1 h2
  | .aInv :: rest, s, hw, h1, h2 => by
    dsimp [mulWord] at h2 ⊢
    rw [firstNonA_consRed_a .aInv (Or.inr rfl)] at h2 ⊢
    exact firstNonA_mulWord_singleton_red rest s (isReduced_tail hw) h1 h2
  | .b :: rest, s, hw, _, h2 => by
    cases rest with
    | nil =>
      cases s
      · rfl
      · rfl
      · rfl
      · exact False.elim (h2 rfl)
    | cons y ys =>
      have ⟨t, ht⟩ := mulWord_singleton_keep_head s ys .b y hw
      rw [ht]
      rfl
  | .bInv :: rest, s, hw, _, h2 => by
    cases rest with
    | nil =>
      cases s
      · rfl
      · rfl
      · exact False.elim (h2 rfl)
      · rfl
    | cons y ys =>
      have ⟨t, ht⟩ := mulWord_singleton_keep_head s ys .bInv y hw
      rw [ht]
      rfl

private lemma isReduced_replicate (c : Letter) : ∀ n : Nat, isReduced (List.replicate n c) = true
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := isReduced_replicate c (n + 1)
    simp only [List.replicate_succ, isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨?_, ih⟩
    cases c <;> decide

private def powLetter (c : Letter) (n : Nat) : F2 :=
  ⟨List.replicate n c, isReduced_replicate c n⟩

private lemma powLetter_succ (c : Letter) (n : Nat) :
    f2Group.mul (powLetter c n) ⟨[c], rfl⟩ = powLetter c (n + 1) := by
  apply Subtype.ext
  dsimp [f2Group, powLetter]
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, mulWord]
    rw [ih]
    simp only [List.replicate_succ, consRed]
    have hne : (c == invLetter c) = false := by cases c <;> rfl
    rw [hne]
    rfl

private lemma aSubgroup_codimOne : IsCodimOne F2 f2Group f2Gen aSubgroup := by
  refine ⟨[f2Group.one], fun i => powLetter .b (i + 1), fun i => powLetter .bInv (i + 1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ⟨w, hw, hmem⟩
    have hw1 : w = f2Group.one := List.mem_singleton.mp hw
    subst hw1
    rw [grp_inv_one, f2Group.mul_one] at hmem
    have hb := hmem .b (by simp [powLetter])
    rcases hb with hb | hb <;> cases hb
  · intro i ⟨w, hw, hmem⟩
    have hw1 : w = f2Group.one := List.mem_singleton.mp hw
    subst hw1
    rw [grp_inv_one, f2Group.mul_one] at hmem
    have hb := hmem .bInv (by simp [powLetter])
    rcases hb with hb | hb <;> cases hb
  · intro i j hne hmem
    have hne_el : powLetter .b (i + 1) ≠ powLetter .b (j + 1) := by
      intro heq
      have := congrArg (fun t => t.val.length) heq
      simp [powLetter] at this
      exact hne this
    have honlyb : ∀ c ∈ (f2Group.mul (powLetter .b (i + 1)) (f2Group.inv (powLetter .b (j + 1)))).val,
        c = .b ∨ c = .bInv := by
      intro c hc
      rcases mem_mulWord hc with h1 | h2
      · simp [powLetter] at h1; exact Or.inl h1
      · rw [show (f2Group.inv (powLetter .b (j + 1))).val =
          ((powLetter .b (j + 1)).val.map invLetter).reverse from
          invWord_append_rev _ (powLetter .b (j + 1)).property] at h2
        rw [List.mem_reverse, List.mem_map] at h2
        rcases h2 with ⟨d, hd, rfl⟩
        simp [powLetter] at hd; subst hd; exact Or.inr rfl
    cases hval : (f2Group.mul (powLetter .b (i + 1)) (f2Group.inv (powLetter .b (j + 1)))).val with
    | nil =>
      have h1 : f2Group.mul (powLetter .b (i + 1)) (f2Group.inv (powLetter .b (j + 1))) = f2Group.one :=
        Subtype.ext hval
      have h2 := congrArg (fun t => f2Group.mul t (powLetter .b (j + 1))) h1
      rw [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at h2
      exact hne_el h2
    | cons c cs =>
      have h1 := hmem c (by rw [hval]; exact List.mem_cons_self ..)
      have h2 := honlyb c (by rw [hval]; exact List.mem_cons_self ..)
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> cases h2
  · intro i j hne hmem
    have hne_el : powLetter .bInv (i + 1) ≠ powLetter .bInv (j + 1) := by
      intro heq
      have := congrArg (fun t => t.val.length) heq
      simp [powLetter] at this
      exact hne this
    have honlyb : ∀ c ∈ (f2Group.mul (powLetter .bInv (i + 1)) (f2Group.inv (powLetter .bInv (j + 1)))).val,
        c = .b ∨ c = .bInv := by
      intro c hc
      rcases mem_mulWord hc with h1 | h2
      · simp [powLetter] at h1; exact Or.inr h1
      · rw [show (f2Group.inv (powLetter .bInv (j + 1))).val =
          ((powLetter .bInv (j + 1)).val.map invLetter).reverse from
          invWord_append_rev _ (powLetter .bInv (j + 1)).property] at h2
        rw [List.mem_reverse, List.mem_map] at h2
        rcases h2 with ⟨d, hd, rfl⟩
        simp [powLetter] at hd; subst hd; exact Or.inl rfl
    cases hval : (f2Group.mul (powLetter .bInv (i + 1)) (f2Group.inv (powLetter .bInv (j + 1)))).val with
    | nil =>
      have h1 : f2Group.mul (powLetter .bInv (i + 1)) (f2Group.inv (powLetter .bInv (j + 1))) = f2Group.one :=
        Subtype.ext hval
      have h2 := congrArg (fun t => f2Group.mul t (powLetter .bInv (j + 1))) h1
      rw [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at h2
      exact hne_el h2
    | cons c cs =>
      have h1 := hmem c (by rw [hval]; exact List.mem_cons_self ..)
      have h2 := honlyb c (by rw [hval]; exact List.mem_cons_self ..)
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> cases h2
  · intro i
    refine ⟨[powLetter .b (i + 1), powLetter .b (i + 2)], ⟨⟨?_, trivial⟩, rfl, rfl⟩, ?_⟩
    · have hstep : f2Group.mul (f2Group.inv (powLetter .b (i + 1))) (powLetter .b (i + 2)) = ⟨[.b], rfl⟩ := by
        rw [← powLetter_succ .b (i + 1), ← f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.one_mul]
      rw [hstep]; exact Or.inr (Or.inr (Or.inl rfl))
    · intro v hv ⟨w, hw, hmem⟩
      have hw1 : w = f2Group.one := List.mem_singleton.mp hw
      subst hw1
      rw [grp_inv_one, f2Group.mul_one] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · have hb := hmem .b (by simp [powLetter]); rcases hb with hb | hb <;> cases hb
      · have hb := hmem .b (by simp [powLetter]); rcases hb with hb | hb <;> cases hb
  · intro i
    refine ⟨[powLetter .bInv (i + 1), powLetter .bInv (i + 2)], ⟨⟨?_, trivial⟩, rfl, rfl⟩, ?_⟩
    · have hstep : f2Group.mul (f2Group.inv (powLetter .bInv (i + 1))) (powLetter .bInv (i + 2)) = ⟨[.bInv], rfl⟩ := by
        rw [← powLetter_succ .bInv (i + 1), ← f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.one_mul]
      rw [hstep]; exact Or.inr (Or.inr (Or.inr rfl))
    · intro v hv ⟨w, hw, hmem⟩
      have hw1 : w = f2Group.one := List.mem_singleton.mp hw
      subst hw1
      rw [grp_inv_one, f2Group.mul_one] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · have hb := hmem .bInv (by simp [powLetter]); rcases hb with hb | hb <;> cases hb
      · have hb := hmem .bInv (by simp [powLetter]); rcases hb with hb | hb <;> cases hb
  · intro x y p hx hy hp
    have hfx : firstNonA x.val = some true := by
      have hx_eq : x = f2Group.mul (f2Group.mul x (f2Group.inv (powLetter .b 1))) (powLetter .b 1) := by
        rw [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one]
      have hx' : ∀ c ∈ (f2Group.mul x (f2Group.inv (powLetter .b 1))).val, c = .a ∨ c = .aInv := hx
      rw [hx_eq]
      exact (firstNonA_mulWord_left _ _ hx').trans rfl
    have hfy : firstNonA y.val = some false := by
      have hy_eq : y = f2Group.mul (f2Group.mul y (f2Group.inv (powLetter .bInv 1))) (powLetter .bInv 1) := by
        rw [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one]
      have hy' : ∀ c ∈ (f2Group.mul y (f2Group.inv (powLetter .bInv 1))).val, c = .a ∨ c = .aInv := hy
      rw [hy_eq]
      exact (firstNonA_mulWord_left _ _ hy').trans rfl
    have hwalk : ∀ (q : List F2) (u z : F2),
        PathBetween F2 f2Group f2Gen u z q →
        firstNonA u.val = some true →
        firstNonA z.val = some false →
        ∃ v ∈ q, firstNonA v.val = none := by
      intro q
      induction q with
      | nil => intro _ _ ⟨h, _, _⟩ _ _; exact False.elim h
      | cons u rest ih =>
        intro p1 z ⟨hpath, hhead, hlast⟩ hfa hfz
        have hup1 : u = p1 := Option.some.inj (by simpa using hhead)
        subst hup1
        cases rest with
        | nil =>
          have huz : u = z := Option.some.inj (by simpa using hlast)
          subst huz
          rw [hfa] at hfz; cases hfz
        | cons w ws =>
          have ⟨hstep, hrest⟩ := hpath
          cases hfw : firstNonA w.val with
          | none => exact ⟨w, List.mem_cons_of_mem u (List.mem_cons_self ..), hfw⟩
          | some bv =>
            have hne_u : firstNonA u.val ≠ none := by rw [hfa]; intro hc; cases hc
            have hne_w : firstNonA w.val ≠ none := by rw [hfw]; intro hc; cases hc
            have hweq : w.val = mulWord u.val (f2Group.mul (f2Group.inv u) w).val := by
              have h := congrArg Subtype.val (show w = f2Group.mul u (f2Group.mul (f2Group.inv u) w) by
                rw [← f2Group.mul_assoc, f2Group.mul_inv_cancel, f2Group.one_mul])
              exact h
            have hsame : firstNonA w.val = firstNonA u.val := by
              rcases hstep with hs | hs | hs | hs <;> rw [hs] at hweq
              · rw [hweq]; exact firstNonA_mulWord_singleton_red u.val .a u.property hne_u (by rw [← hweq]; exact hne_w)
              · rw [hweq]; exact firstNonA_mulWord_singleton_red u.val .aInv u.property hne_u (by rw [← hweq]; exact hne_w)
              · rw [hweq]; exact firstNonA_mulWord_singleton_red u.val .b u.property hne_u (by rw [← hweq]; exact hne_w)
              · rw [hweq]; exact firstNonA_mulWord_singleton_red u.val .bInv u.property hne_u (by rw [← hweq]; exact hne_w)
            have hwt : firstNonA w.val = some true := hsame.trans hfa
            have ⟨v, hv, hvn⟩ := ih w z ⟨hrest, rfl, by simpa using hlast⟩ hwt hfz
            exact ⟨v, List.mem_cons_of_mem u hv, hvn⟩
    have ⟨v, hv, hvn⟩ := hwalk p x y hp hfx hfy
    refine ⟨v, hv, f2Group.one, List.mem_cons_self .., ?_⟩
    rw [grp_inv_one, f2Group.mul_one]
    exact (firstNonA_none_iff v.val).mp hvn

private lemma aSubgroup_form :
    ∀ w : List Letter, isReduced w = true → (∀ c ∈ w, c = .a ∨ c = .aInv) →
      (∃ n, w = List.replicate n .a) ∨ (∃ n, w = List.replicate n .aInv)
  | [], _, _ => Or.inl ⟨0, rfl⟩
  | x :: rest, hw, ha => by
    have hrest : ∀ c ∈ rest, c = .a ∨ c = .aInv := fun c hc => ha c (List.mem_cons_of_mem x hc)
    have ih := aSubgroup_form rest (isReduced_tail hw) hrest
    have hx := ha x (List.mem_cons_self ..)
    rcases hx with rfl | rfl
    · rcases ih with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact Or.inl ⟨n + 1, rfl⟩
      · cases n with
        | zero => exact Or.inl ⟨1, rfl⟩
        | succ m =>
          change ((Letter.a != invLetter Letter.aInv) && isReduced (List.replicate (m + 1) .aInv)) = true at hw
          simp [invLetter] at hw
    · rcases ih with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · cases n with
        | zero => exact Or.inr ⟨1, rfl⟩
        | succ m =>
          change ((Letter.aInv != invLetter Letter.a) && isReduced (List.replicate (m + 1) .a)) = true at hw
          simp [invLetter] at hw
      · exact Or.inr ⟨n + 1, rfl⟩

private lemma mulWord_rep_same (c : Letter) :
    ∀ m n : Nat, mulWord (List.replicate m c) (List.replicate n c) = List.replicate (m + n) c
  | 0, n => by simp [mulWord]
  | m + 1, n => by
    simp only [List.replicate_succ, mulWord, mulWord_rep_same c m n]
    have hadd : m + 1 + n = (m + n) + 1 := by omega
    rw [hadd]
    cases hmn : m + n with
    | zero => rfl
    | succ k =>
      simp only [List.replicate_succ, consRed]
      have hne : (c == invLetter c) = false := by cases c <;> rfl
      rw [hne]
      rfl

private lemma mulWord_rep_inv (c : Letter) :
    ∀ m n : Nat,
      mulWord (List.replicate m c) (List.replicate n (invLetter c)) =
      mulWord (List.replicate n (invLetter c)) (List.replicate m c)
  | 0, n => by
    simp only [List.replicate_zero, mulWord]
    exact (mulWord_nil_right _ (isReduced_replicate (invLetter c) n)).symm
  | m + 1, 0 => by
    simp only [List.replicate_zero, mulWord]
    exact mulWord_nil_right _ (isReduced_replicate c (m + 1))
  | m + 1, n + 1 => by
    have h1 : mulWord (List.replicate (m + 1) c) (List.replicate (n + 1) (invLetter c)) =
        mulWord (List.replicate m c) (List.replicate n (invLetter c)) := by
      have hl : List.replicate (m + 1) c = mulWord (List.replicate m c) [c] :=
        (mulWord_rep_same c m 1).symm
      rw [hl, mulWord_assoc _ [c] _ (isReduced_replicate c m) rfl (isReduced_replicate (invLetter c) (n + 1))]
      have hmid : mulWord [c] (List.replicate (n + 1) (invLetter c)) = List.replicate n (invLetter c) := by
        simp only [List.replicate_succ, mulWord, consRed, invLetter_inv, beq_self_eq_true, ↓reduceIte]
      rw [hmid]
    have h2 : mulWord (List.replicate (n + 1) (invLetter c)) (List.replicate (m + 1) c) =
        mulWord (List.replicate n (invLetter c)) (List.replicate m c) := by
      have hl : List.replicate (n + 1) (invLetter c) = mulWord (List.replicate n (invLetter c)) [invLetter c] :=
        (mulWord_rep_same (invLetter c) n 1).symm
      rw [hl, mulWord_assoc _ [invLetter c] _ (isReduced_replicate (invLetter c) n) rfl (isReduced_replicate c (m + 1))]
      have hmid : mulWord [invLetter c] (List.replicate (m + 1) c) = List.replicate m c := by
        simp only [List.replicate_succ, mulWord, consRed, beq_self_eq_true, ↓reduceIte]
      rw [hmid]
    rw [h1, h2]
    exact mulWord_rep_inv c m n

private lemma aSubgroup_abelian (x y : F2) (hx : aSubgroup x) (hy : aSubgroup y) :
    f2Group.mul x y = f2Group.mul y x := by
  apply Subtype.ext
  dsimp [f2Group]
  rcases aSubgroup_form x.val x.property hx with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
  rcases aSubgroup_form y.val y.property hy with ⟨n, hn⟩ | ⟨n, hn⟩ <;>
  rw [hm, hn]
  · rw [mulWord_rep_same, mulWord_rep_same, Nat.add_comm]
  · exact mulWord_rep_inv .a m n
  · exact (mulWord_rep_inv .a n m).symm
  · rw [mulWord_rep_same, mulWord_rep_same, Nat.add_comm]

private lemma aSubgroup_two_ended : IsCodimOne F2 f2Group aGen (fun x => x = f2Group.one) := by
  refine ⟨[f2Group.one], fun i => powLetter .a (i + 1), fun i => powLetter .aInv (i + 1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ⟨w, hw, hmem⟩
    have hw1 : w = f2Group.one := List.mem_singleton.mp hw
    subst hw1
    rw [grp_inv_one, f2Group.mul_one] at hmem
    have := congrArg (fun t => t.val.length) hmem
    simp [powLetter, f2Group] at this
  · intro i ⟨w, hw, hmem⟩
    have hw1 : w = f2Group.one := List.mem_singleton.mp hw
    subst hw1
    rw [grp_inv_one, f2Group.mul_one] at hmem
    have := congrArg (fun t => t.val.length) hmem
    simp [powLetter, f2Group] at this
  · intro i j hne hmem
    have h2 := congrArg (fun t => f2Group.mul t (powLetter .a (j + 1))) hmem
    rw [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at h2
    have := congrArg (fun t => t.val.length) h2
    simp [powLetter] at this
    exact hne this
  · intro i j hne hmem
    have h2 := congrArg (fun t => f2Group.mul t (powLetter .aInv (j + 1))) hmem
    rw [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at h2
    have := congrArg (fun t => t.val.length) h2
    simp [powLetter] at this
    exact hne this
  · intro i
    refine ⟨[powLetter .a (i + 1), powLetter .a (i + 2)], ⟨⟨?_, trivial⟩, rfl, rfl⟩, ?_⟩
    · have hstep : f2Group.mul (f2Group.inv (powLetter .a (i + 1))) (powLetter .a (i + 2)) = ⟨[.a], rfl⟩ := by
        rw [← powLetter_succ .a (i + 1), ← f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.one_mul]
      rw [hstep]; exact Or.inl rfl
    · intro v hv ⟨w, hw, hmem⟩
      have hw1 : w = f2Group.one := List.mem_singleton.mp hw
      subst hw1
      rw [grp_inv_one, f2Group.mul_one] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;>
      · have := congrArg (fun t => t.val.length) hmem; simp [powLetter, f2Group] at this
  · intro i
    refine ⟨[powLetter .aInv (i + 1), powLetter .aInv (i + 2)], ⟨⟨?_, trivial⟩, rfl, rfl⟩, ?_⟩
    · have hstep : f2Group.mul (f2Group.inv (powLetter .aInv (i + 1))) (powLetter .aInv (i + 2)) = ⟨[.aInv], rfl⟩ := by
        rw [← powLetter_succ .aInv (i + 1), ← f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.one_mul]
      rw [hstep]; exact Or.inr rfl
    · intro v hv ⟨w, hw, hmem⟩
      have hw1 : w = f2Group.one := List.mem_singleton.mp hw
      subst hw1
      rw [grp_inv_one, f2Group.mul_one] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;>
      · have := congrArg (fun t => t.val.length) hmem; simp [powLetter, f2Group] at this
  · intro x y p hx hy hp
    have hx_eq : x = powLetter .a 1 := by
      have h := congrArg (fun t => f2Group.mul t (powLetter .a 1)) hx
      rw [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at h
      exact h
    have hy_eq : y = powLetter .aInv 1 := by
      have h := congrArg (fun t => f2Group.mul t (powLetter .aInv 1)) hy
      rw [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at h
      exact h
    subst hx_eq; subst hy_eq
    have hwalk : ∀ (q : List F2) (u z : F2),
        PathBetween F2 f2Group aGen u z q →
        (∃ n, u.val = List.replicate (n + 1) .a) →
        (∃ m, z.val = List.replicate (m + 1) .aInv) →
        ∃ v ∈ q, v = f2Group.one := by
      intro q
      induction q with
      | nil => intro _ _ ⟨h, _, _⟩ _ _; exact False.elim h
      | cons u rest ih =>
        intro p1 z ⟨hpath, hhead, hlast⟩ ⟨n, hu⟩ ⟨m, hz⟩
        have hup1 : u = p1 := Option.some.inj (by simpa using hhead)
        subst hup1
        cases rest with
        | nil =>
          have huz : u = z := Option.some.inj (by simpa using hlast)
          subst huz
          rw [hu] at hz; simp at hz
        | cons w ws =>
          have ⟨hstep, hrest⟩ := hpath
          have hweq : w.val = mulWord u.val (f2Group.mul (f2Group.inv u) w).val := by
            have h := congrArg Subtype.val (show w = f2Group.mul u (f2Group.mul (f2Group.inv u) w) by
              rw [← f2Group.mul_assoc, f2Group.mul_inv_cancel, f2Group.one_mul])
            exact h
          rcases hstep with hs | hs
          · have hwval : w.val = List.replicate (n + 2) .a := by
              rw [hweq, hu, hs]
              exact mulWord_rep_same .a (n + 1) 1
            have ⟨v, hv, hv1⟩ := ih w z ⟨hrest, rfl, by simpa using hlast⟩ ⟨n + 1, hwval⟩ ⟨m, hz⟩
            exact ⟨v, List.mem_cons_of_mem u hv, hv1⟩
          · have hwval : w.val = List.replicate n .a := by
              rw [hweq, hu, hs]
              have h1 := mulWord_rep_inv .a (n + 1) 1
              change mulWord (List.replicate (n + 1) .a) (List.replicate 1 (invLetter .a)) = _
              rw [h1]
              simp only [List.replicate_succ, List.replicate_zero, mulWord, consRed, invLetter,
                beq_self_eq_true, ↓reduceIte]
            cases n with
            | zero =>
              exact ⟨w, List.mem_cons_of_mem u (List.mem_cons_self ..), Subtype.ext hwval⟩
            | succ k =>
              have ⟨v, hv, hv1⟩ := ih w z ⟨hrest, rfl, by simpa using hlast⟩ ⟨k, hwval⟩ ⟨m, hz⟩
              exact ⟨v, List.mem_cons_of_mem u hv, hv1⟩
    have ⟨v, hv, hv1⟩ := hwalk p _ _ hp ⟨0, rfl⟩ ⟨0, rfl⟩
    refine ⟨v, hv, f2Group.one, List.mem_cons_self .., ?_⟩
    rw [hv1, grp_inv_one, f2Group.mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_282926.main := by
  constructor
  · intro G M S H k hsym hH hqc
    refine ⟨?_, ?_, ?_⟩
    · intro h p hh hgeo
      cases p with
      | nil => exact False.elim hgeo.1.1
      | cons u rest =>
        cases rest with
        | nil =>
          have hu1 : u = M.one := Option.some.inj (by simpa using hgeo.1.2.1)
          have huh : u = h := Option.some.inj (by simpa using hgeo.1.2.2)
          subst hu1; subst huh
          exact distLe_refl M (fun x => H x ∧ DistLe G M S M.one x (2 * k + 1)) M.one 0
        | cons v rest' =>
          have hu1 : u = M.one := Option.some.inj (by simpa using hgeo.1.2.1)
          subst hu1
          exact qc_build_T_path_aux M S H k hsym hH rest' M.one v h M.one hgeo.1 hh hH.1
            (distLe_refl M S M.one k) (hqc M.one h (M.one :: v :: rest') hH.1 hh hgeo)
    · intro h m ⟨p, hp, hlen⟩
      have h1 := qc_T_to_S_path M S H k p M.one h hp
      rcases h1 with ⟨q, hq, hql⟩
      exact ⟨q, hq, Nat.le_trans hql (Nat.mul_le_mul_left (2 * k + 1) hlen)⟩
    · exact qc_left_coset M S H k hqc
  · refine ⟨f2Group, rfl, fun _ _ => rfl, fun _ => rfl, f2_distLe_iff, f2_zero_hyperbolic,
      aSubgroup_isSubgroup, aSubgroup_quasiconvex_zero, aSubgroup_codimOne,
      aSubgroup_abelian, aSubgroup_two_ended⟩
