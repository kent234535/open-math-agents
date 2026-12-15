import OMAStatements.S_mo_491694

open OMA.S_mo_491694

namespace OMA.P_mo_491694

/-! ### Section 1: Equivalence relation and arithmetic on `Q / Z` -/

private theorem qModZEq_refl (x : QFrac) : qModZEq x x :=
  ⟨0, by rw [Int.sub_self, Int.zero_mul]⟩

private theorem qModZEq_symm {x y : QFrac} (h : qModZEq x y) : qModZEq y x := by
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  have h1 : y.num * (x.den : Int) - x.num * (y.den : Int) =
      -(x.num * (y.den : Int) - y.num * (x.den : Int)) := by
    omega
  rw [h1, hk, Int.neg_mul, Int.mul_comm (y.den : Int) (x.den : Int)]

private theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) :
    a = b := by
  have hsub : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with hab | hc0
  · exact Int.sub_eq_zero.mp hab
  · exact False.elim (hc hc0)

private theorem qModZEq_trans {x y z : QFrac}
    (hxy : qModZEq x y) (hyz : qModZEq y z) : qModZEq x z := by
  rcases hxy with ⟨k1, hk1⟩
  rcases hyz with ⟨k2, hk2⟩
  refine ⟨k1 + k2, ?_⟩
  have hy_ne : (y.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt y.den_pos)
  apply int_mul_right_cancel hy_ne
  have hL : (x.num * (z.den : Int) - z.num * (x.den : Int)) * (y.den : Int) =
      (x.num * (y.den : Int) - y.num * (x.den : Int)) * (z.den : Int) +
      (y.num * (z.den : Int) - z.num * (y.den : Int)) * (x.den : Int) := by
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have t1 : x.num * (z.den : Int) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (z.den : Int) (y.den : Int), ← Int.mul_assoc]
    have t2 : z.num * (x.den : Int) * (y.den : Int) = z.num * (y.den : Int) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (y.den : Int), ← Int.mul_assoc]
    have t3 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    omega
  rw [hL, hk1, hk2]
  have r1 : k1 * ((x.den : Int) * (y.den : Int)) * (z.den : Int) =
      k1 * ((x.den : Int) * (z.den : Int)) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
        Int.mul_comm (y.den : Int) (z.den : Int)]
  have r2 : k2 * ((y.den : Int) * (z.den : Int)) * (x.den : Int) =
      k2 * ((x.den : Int) * (z.den : Int)) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
        Int.mul_comm (y.den : Int) ((z.den : Int) * (x.den : Int)),
        Int.mul_comm (z.den : Int) (x.den : Int), Int.mul_assoc]
  rw [r1, r2, ← Int.add_mul, ← Int.add_mul]

private theorem qModZEq_zero_iff (x : QFrac) :
    qModZEq x qZero ↔ (x.den : Int) ∣ x.num := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    dsimp [qZero] at hk
    rw [Int.mul_one, Int.zero_mul, Int.sub_zero, Int.mul_one, Int.mul_comm] at hk
    exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    dsimp [qZero]
    rw [hk, Int.mul_one, Int.zero_mul, Int.sub_zero, Int.mul_one, Int.mul_comm]

private theorem qModZEq_smul (r : Nat) {x y : QFrac} (h : qModZEq x y) :
    qModZEq (qSmul r x) (qSmul r y) := by
  rcases h with ⟨k, hk⟩
  refine ⟨(r : Int) * k, ?_⟩
  dsimp [qSmul]
  have h1 : (r : Int) * x.num * (y.den : Int) - (r : Int) * y.num * (x.den : Int) =
      (r : Int) * (x.num * (y.den : Int) - y.num * (x.den : Int)) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  rw [h1, hk, Int.mul_assoc]

private theorem qModZEq_add_congr {x1 x2 y1 y2 : QFrac}
    (hx : qModZEq x1 x2) (hy : qModZEq y1 y2) :
    qModZEq (qAdd x1 y1) (qAdd x2 y2) := by
  rcases hx with ⟨kx, hkx⟩
  rcases hy with ⟨ky, hky⟩
  refine ⟨kx + ky, ?_⟩
  dsimp [qAdd]
  have hL :
      (x1.num * (y1.den : Int) + y1.num * (x1.den : Int)) * ((x2.den : Int) * (y2.den : Int)) -
      (x2.num * (y2.den : Int) + y2.num * (x2.den : Int)) * ((x1.den : Int) * (y1.den : Int)) =
      (x1.num * (x2.den : Int) - x2.num * (x1.den : Int)) * ((y1.den : Int) * (y2.den : Int)) +
      (y1.num * (y2.den : Int) - y2.num * (y1.den : Int)) * ((x1.den : Int) * (x2.den : Int)) := by
    rw [Int.add_mul, Int.add_mul, Int.sub_mul, Int.sub_mul]
    have a1 : x1.num * (y1.den : Int) * ((x2.den : Int) * (y2.den : Int)) =
        x1.num * (x2.den : Int) * ((y1.den : Int) * (y2.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (y1.den : Int) (x2.den : Int),
          Int.mul_comm (y1.den : Int) (x2.den : Int), Int.mul_assoc (x2.den : Int)]
    have a2 : y1.num * (x1.den : Int) * ((x2.den : Int) * (y2.den : Int)) =
        y1.num * (y2.den : Int) * ((x1.den : Int) * (x2.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_assoc,
          Int.mul_comm (x1.den : Int) ((x2.den : Int) * (y2.den : Int)),
          Int.mul_assoc (x2.den : Int) (y2.den : Int) (x1.den : Int),
          Int.mul_comm (x2.den : Int) ((y2.den : Int) * (x1.den : Int)),
          Int.mul_assoc (y2.den : Int) (x1.den : Int) (x2.den : Int)]
    have a3 : x2.num * (y2.den : Int) * ((x1.den : Int) * (y1.den : Int)) =
        x2.num * (x1.den : Int) * ((y1.den : Int) * (y2.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_assoc,
          ← Int.mul_assoc (y2.den : Int) (x1.den : Int) (y1.den : Int),
          Int.mul_comm (y2.den : Int) (x1.den : Int),
          Int.mul_assoc (x1.den : Int) (y2.den : Int) (y1.den : Int),
          Int.mul_comm (y2.den : Int) (y1.den : Int)]
    have a4 : y2.num * (x2.den : Int) * ((x1.den : Int) * (y1.den : Int)) =
        y2.num * (y1.den : Int) * ((x1.den : Int) * (x2.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_assoc,
          Int.mul_comm (x2.den : Int) ((x1.den : Int) * (y1.den : Int)),
          Int.mul_assoc (x1.den : Int) (y1.den : Int) (x2.den : Int),
          Int.mul_comm (x1.den : Int) ((y1.den : Int) * (x2.den : Int)),
          Int.mul_assoc (y1.den : Int) (x2.den : Int) (x1.den : Int),
          Int.mul_comm (x2.den : Int) (x1.den : Int)]
    omega
  rw [hL, hkx, hky]
  have r1 : kx * ((x1.den : Int) * (x2.den : Int)) * ((y1.den : Int) * (y2.den : Int)) =
      kx * ((x1.den : Int) * (y1.den : Int) * ((x2.den : Int) * (y2.den : Int))) := by
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (x2.den : Int) (y1.den : Int),
        Int.mul_comm (x2.den : Int) (y1.den : Int), Int.mul_assoc (y1.den : Int),
        ← Int.mul_assoc (x1.den : Int) (y1.den : Int)]
  have r2 : ky * ((y1.den : Int) * (y2.den : Int)) * ((x1.den : Int) * (x2.den : Int)) =
      ky * ((x1.den : Int) * (y1.den : Int) * ((x2.den : Int) * (y2.den : Int))) := by
    rw [Int.mul_assoc, Int.mul_comm ((y1.den : Int) * (y2.den : Int)) ((x1.den : Int) * (x2.den : Int)),
        Int.mul_assoc, ← Int.mul_assoc (x2.den : Int) (y1.den : Int),
        Int.mul_comm (x2.den : Int) (y1.den : Int), Int.mul_assoc (y1.den : Int),
        ← Int.mul_assoc (x1.den : Int) (y1.den : Int)]
  rw [r1, r2, ← Int.add_mul]

private theorem qModZEq_add_zero_left (x : QFrac) : qModZEq (qAdd qZero x) x := by
  refine ⟨0, ?_⟩
  dsimp [qAdd, qZero]
  rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul, Int.sub_self, Int.zero_mul]

private theorem qModZEq_add_zero_right (x : QFrac) : qModZEq (qAdd x qZero) x := by
  refine ⟨0, ?_⟩
  dsimp [qAdd, qZero]
  rw [Int.zero_mul, Int.add_zero, Int.mul_one, Int.mul_one, Int.sub_self, Int.zero_mul]

private theorem qSmul_add_eq (r : Nat) (x y : QFrac) :
    qModZEq (qSmul r (qAdd x y)) (qAdd (qSmul r x) (qSmul r y)) := by
  refine ⟨0, ?_⟩
  dsimp [qSmul, qAdd]
  rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.sub_self, Int.zero_mul]

private theorem qSmul_sumQFrac (r : Nat) (L : List Nat) (f : Nat → QFrac) :
    qModZEq (qSmul r (sumQFrac L f)) (sumQFrac L (fun v => qSmul r (f v))) := by
  induction L with
  | nil =>
    refine ⟨0, ?_⟩
    dsimp [sumQFrac, qSmul, qZero]
    rw [Int.mul_zero, Int.zero_mul, Int.sub_self]
  | cons x xs ih =>
    dsimp [sumQFrac]
    exact qModZEq_trans (qSmul_add_eq r (f x) (sumQFrac xs f))
      (qModZEq_add_congr (qModZEq_refl (qSmul r (f x))) ih)

/-! ### Section 2: Part 1 — Exact order characterization in `Q / Z` -/

private theorem qOrder_pos (x : QFrac) : 0 < qOrder x := by
  dsimp [qOrder]
  have hg_pos : 0 < Nat.gcd x.num.natAbs x.den :=
    Nat.gcd_pos_of_pos_right x.num.natAbs x.den_pos
  have hg_le : Nat.gcd x.num.natAbs x.den ≤ x.den :=
    Nat.le_of_dvd x.den_pos (Nat.gcd_dvd_right x.num.natAbs x.den)
  exact Nat.div_pos hg_le hg_pos

private theorem coprime_div_gcd (a b : Nat) (hb : 0 < b) :
    Nat.Coprime (b / Nat.gcd a b) (a / Nat.gcd a b) := by
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have ha : (a / g) * g = a := Nat.div_mul_cancel hga
  have hb' : (b / g) * g = b := Nat.div_mul_cancel hgb
  change Nat.gcd (b / g) (a / g) = 1
  let d := Nat.gcd (b / g) (a / g)
  have hd_b : d ∣ b / g := Nat.gcd_dvd_left (b / g) (a / g)
  have hd_a : d ∣ a / g := Nat.gcd_dvd_right (b / g) (a / g)
  have hdg_a : d * g ∣ a := by
    rcases hd_a with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← ha, hk, Nat.mul_assoc, Nat.mul_comm k g, ← Nat.mul_assoc]
  have hdg_b : d * g ∣ b := by
    rcases hd_b with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← hb', hk, Nat.mul_assoc, Nat.mul_comm k g, ← Nat.mul_assoc]
  have hdg_g : d * g ∣ g := Nat.dvd_gcd hdg_a hdg_b
  have hdg_le : d * g ≤ g := Nat.le_of_dvd hg_pos hdg_g
  have hd_pos : 0 < d := by
    apply Nat.gcd_pos_of_pos_left
    exact Nat.div_pos (Nat.le_of_dvd hb hgb) hg_pos
  have hd_le_one : d ≤ 1 := by
    have h1 : d * g ≤ 1 * g := by rw [Nat.one_mul]; exact hdg_le
    exact Nat.le_of_mul_le_mul_right h1 hg_pos
  change d = 1
  omega

private theorem qSmul_zero_iff (x : QFrac) (r : Nat) :
    qModZEq (qSmul r x) qZero ↔ qOrder x ∣ r := by
  rw [qModZEq_zero_iff]
  dsimp [qSmul, qOrder]
  rw [Int.ofNat_dvd_left]
  have habs : ((r : Int) * x.num).natAbs = r * x.num.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [habs]
  let g := Nat.gcd x.num.natAbs x.den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.num.natAbs x.den_pos
  have hga : g ∣ x.num.natAbs := Nat.gcd_dvd_left x.num.natAbs x.den
  have hgb : g ∣ x.den := Nat.gcd_dvd_right x.num.natAbs x.den
  have ha : (x.num.natAbs / g) * g = x.num.natAbs := Nat.div_mul_cancel hga
  have hb : (x.den / g) * g = x.den := Nat.div_mul_cancel hgb
  constructor
  · intro hdvd
    have hmul : (x.den / g) * g ∣ (r * (x.num.natAbs / g)) * g := by
      rw [hb, Nat.mul_assoc, ha]
      exact hdvd
    have hcancel : x.den / g ∣ r * (x.num.natAbs / g) :=
      Nat.dvd_of_mul_dvd_mul_right hg_pos hmul
    exact (coprime_div_gcd x.num.natAbs x.den x.den_pos).dvd_of_dvd_mul_right hcancel
  · intro hdvd
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k * (x.num.natAbs / g), ?_⟩
    calc
      r * x.num.natAbs = ((x.den / g) * k) * ((x.num.natAbs / g) * g) := by
        rw [hk, ha]
      _ = ((x.den / g) * g) * (k * (x.num.natAbs / g)) := by
        rw [Nat.mul_assoc (x.den / g) k, Nat.mul_comm k ((x.num.natAbs / g) * g),
            Nat.mul_assoc (x.num.natAbs / g) g k, Nat.mul_comm (x.num.natAbs / g) (g * k),
            ← Nat.mul_assoc (x.den / g) (g * k), ← Nat.mul_assoc (x.den / g) g k,
            Nat.mul_assoc ((x.den / g) * g) k (x.num.natAbs / g)]
      _ = x.den * (k * (x.num.natAbs / g)) := by rw [hb]

private theorem qOrder_eq_of_qModZEq {x y : QFrac} (h : qModZEq x y) :
    qOrder x = qOrder y := by
  have h1 : qOrder x ∣ qOrder y := by
    rw [← qSmul_zero_iff]
    exact qModZEq_trans (qModZEq_smul (qOrder y) h)
      ((qSmul_zero_iff y (qOrder y)).mpr (Nat.dvd_refl _))
  have h2 : qOrder y ∣ qOrder x := by
    rw [← qSmul_zero_iff]
    exact qModZEq_trans (qModZEq_smul (qOrder x) (qModZEq_symm h))
      ((qSmul_zero_iff x (qOrder x)).mpr (Nat.dvd_refl _))
  exact Nat.dvd_antisymm h1 h2

private theorem prove_part1 : part1_qmodz_order_characterization :=
  ⟨qOrder_pos, qSmul_zero_iff, fun _ _ h => qOrder_eq_of_qModZEq h⟩

/-! ### Section 3: Part 2 — Hasse principle for all `SB_r(A)` -/

private theorem listLcm_dvd_iff (L : List Nat) (f : Nat → Nat) (r : Nat) :
    listLcm L f ∣ r ↔ ∀ v, v ∈ L → f v ∣ r := by
  induction L with
  | nil =>
    dsimp [listLcm]
    exact ⟨(fun _ _ h => by cases h), (fun _ => Nat.one_dvd r)⟩
  | cons x xs ih =>
    dsimp [listLcm]
    rw [Nat.lcm_dvd_iff, ih]
    constructor
    · rintro ⟨hx, hxs⟩ v hv
      cases hv with
      | head => exact hx
      | tail _ hmem => exact hxs v hmem
    · intro h
      exact ⟨h x List.mem_cons_self, fun v hv => h v (List.mem_cons_of_mem x hv)⟩

private theorem exists_not_dvd_of_not_listLcm_dvd (L : List Nat) (f : Nat → Nat) (r : Nat)
    (h : ¬ listLcm L f ∣ r) :
    ∃ v, v ∈ L ∧ ¬ f v ∣ r := by
  induction L with
  | nil =>
    dsimp [listLcm] at h
    exact False.elim (h (Nat.one_dvd r))
  | cons x xs ih =>
    dsimp [listLcm] at h
    by_cases hx : f x ∣ r
    · have hxs : ¬ listLcm xs f ∣ r := fun h' => h (Nat.lcm_dvd hx h')
      rcases ih hxs with ⟨v, hv, hvn⟩
      exact ⟨v, List.mem_cons_of_mem x hv, hvn⟩
    · exact ⟨x, List.mem_cons_self, hx⟩

private theorem localIndex_eq_one_outside (α : GlobalBrauerClass) {v : Nat}
    (hv : v ∉ α.supp) : localIndex α v = 1 := by
  dsimp [localIndex]
  rw [qOrder_eq_of_qModZEq (α.unramified_outside v hv)]
  rfl

private theorem prove_part2 : part2_hasse_principle_sb_r := by
  refine ⟨?_, ?_, ?_⟩
  · intro α r
    dsimp [SBIsotropic, globalIndex]
    rw [listLcm_dvd_iff]
    constructor
    · intro h v
      by_cases hv : v ∈ α.supp
      · exact h v hv
      · rw [localIndex_eq_one_outside α hv]
        exact Nat.one_dvd r
    · intro h v _
      exact h v
  · intro α hgt
    have hndvd : ¬ globalIndex α ∣ 2 := by
      intro hdvd
      have hle : globalIndex α ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    rcases exists_not_dvd_of_not_listLcm_dvd α.supp (localIndex α) 2 hndvd with ⟨v, _, hvn⟩
    refine ⟨v, hvn, ?_⟩
    have hpos : 0 < localIndex α v := qOrder_pos (α.inv v)
    have hne1 : localIndex α v ≠ 1 := fun h1 => hvn (h1 ▸ Nat.one_dvd 2)
    have hne2 : localIndex α v ≠ 2 := fun h2 => hvn (h2 ▸ Nat.dvd_refl 2)
    omega
  · intro α hgt
    have hndvd : ¬ globalIndex α ∣ 1 := by
      intro hdvd
      have hle : globalIndex α ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvd
      omega
    rcases exists_not_dvd_of_not_listLcm_dvd α.supp (localIndex α) 1 hndvd with ⟨v, _, hvn⟩
    refine ⟨v, hvn, ?_⟩
    have hpos : 0 < localIndex α v := qOrder_pos (α.inv v)
    have hne1 : localIndex α v ≠ 1 := fun h1 => hvn (h1 ▸ Nat.dvd_refl 1)
    omega

/-! ### Section 4: Part 3 — Concrete index-6 algebra with all local indices `< 4` -/

private def inv6 (v : Nat) : QFrac :=
  match v with
  | 2 => ⟨1, 2, by decide⟩
  | 3 => ⟨1, 2, by decide⟩
  | 5 => ⟨1, 3, by decide⟩
  | 7 => ⟨2, 3, by decide⟩
  | _ => qZero

private def alpha6 : GlobalBrauerClass where
  supp := [2, 3, 5, 7]
  supp_nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_nil⟩⟩⟩⟩
    · intro h; cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2 with | tail _ h3 => cases h3
    · intro h; cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2
    · intro h; cases h with | tail _ h1 => cases h1
    · intro h; cases h
  inv := inv6
  unramified_outside := fun v hv => by
    have h2 : v ≠ 2 := fun h => hv (h ▸ List.mem_cons_self)
    have h3 : v ≠ 3 := fun h => hv (h ▸ List.mem_cons_of_mem 2 List.mem_cons_self)
    have h5 : v ≠ 5 := fun h => hv (h ▸ List.mem_cons_of_mem 2 (List.mem_cons_of_mem 3 List.mem_cons_self))
    have h7 : v ≠ 7 := fun h => hv (h ▸ List.mem_cons_of_mem 2 (List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 List.mem_cons_self)))
    have hinv : inv6 v = qZero := by
      unfold inv6
      split
      · exact False.elim (h2 rfl)
      · exact False.elim (h3 rfl)
      · exact False.elim (h5 rfl)
      · exact False.elim (h7 rfl)
      · rfl
    rw [hinv]
    exact qModZEq_refl qZero
  reciprocity := ⟨2, by decide⟩

private theorem prove_part3 : part3_index6_all_local_lt_4 := by
  refine ⟨alpha6, by decide, ?_, ?_⟩
  · show ¬ (globalIndex alpha6 ∣ 2)
    have h6 : globalIndex alpha6 = 6 := by decide
    rw [h6]
    decide
  · intro v
    dsimp [localIndex, alpha6, inv6]
    split <;> decide

/-! ### Section 5: Part 4 — Sharpness (at least 4 distinct ramified places) -/

private theorem sumQFrac_zero_of_all_zero (L : List Nat) (f : Nat → QFrac)
    (hall : ∀ v, v ∈ L → qModZEq (f v) qZero) :
    qModZEq (sumQFrac L f) qZero := by
  induction L with
  | nil => exact qModZEq_refl qZero
  | cons x xs ih =>
    dsimp [sumQFrac]
    exact qModZEq_trans
      (qModZEq_add_congr (hall x List.mem_cons_self)
        (ih (fun v hv => hall v (List.mem_cons_of_mem x hv))))
      (qModZEq_add_zero_left qZero)

private theorem sumQFrac_eq_single_of_others_zero (L : List Nat) (f : Nat → QFrac)
    (u : Nat) (hnd : L.Nodup) (hu : u ∈ L)
    (hothers : ∀ v, v ∈ L → v ≠ u → qModZEq (f v) qZero) :
    qModZEq (sumQFrac L f) (f u) := by
  induction L with
  | nil => cases hu
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not_xs, hxs_nd⟩
    dsimp [sumQFrac]
    cases hu with
    | head =>
      have hxs_zero : qModZEq (sumQFrac xs f) qZero := by
        apply sumQFrac_zero_of_all_zero
        intro v hv
        have hne : v ≠ u := fun h => hx_not_xs (h ▸ hv)
        exact hothers v (List.mem_cons_of_mem u hv) hne
      exact qModZEq_trans (qModZEq_add_congr (qModZEq_refl (f u)) hxs_zero)
        (qModZEq_add_zero_right (f u))
    | tail _ hu_xs =>
      have hx_ne : x ≠ u := fun h => hx_not_xs (h ▸ hu_xs)
      have hx0 : qModZEq (f x) qZero := hothers x List.mem_cons_self hx_ne
      have hxs_u : qModZEq (sumQFrac xs f) (f u) :=
        ih hxs_nd hu_xs (fun v hv hne => hothers v (List.mem_cons_of_mem x hv) hne)
      exact qModZEq_trans (qModZEq_add_congr hx0 hxs_u) (qModZEq_add_zero_left (f u))

private theorem exists_mem_of_not_forall_dec (L : List Nat) (P : Nat → Prop)
    [DecidablePred P] (h : ¬ ∀ v, v ∈ L → P v) :
    ∃ v, v ∈ L ∧ ¬ P v := by
  induction L with
  | nil => exact False.elim (h (fun _ hm => by cases hm))
  | cons x xs ih =>
    by_cases hx : P x
    · have hxs : ¬ ∀ v, v ∈ xs → P v := by
        intro hall
        apply h
        intro v hv
        cases hv with
        | head => exact hx
        | tail _ hmem => exact hall v hmem
      rcases ih hxs with ⟨v, hv, hnv⟩
      exact ⟨v, List.mem_cons_of_mem x hv, hnv⟩
    · exact ⟨x, List.mem_cons_self, hx⟩

private def removeOne (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: removeOne a xs

private theorem mem_removeOne_of_ne {a x : Nat} (hne : x ≠ a) :
    ∀ L : List Nat, x ∈ L → x ∈ removeOne a L := by
  intro L hx
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    dsimp [removeOne]
    by_cases hy : y = a
    · rw [if_pos hy]
      cases hx with
      | head => exact False.elim (hne hy)
      | tail _ hxs => exact hxs
    · rw [if_neg hy]
      cases hx with
      | head => exact List.mem_cons_self
      | tail _ hxs => exact List.mem_cons_of_mem y (ih hxs)

private theorem length_removeOne_of_mem {a : Nat} :
    ∀ L : List Nat, a ∈ L → (removeOne a L).length + 1 = L.length := by
  intro L ha
  induction L with
  | nil => cases ha
  | cons y ys ih =>
    dsimp [removeOne]
    by_cases hy : y = a
    · rw [if_pos hy]
    · rw [if_neg hy]
      cases ha with
      | head => exact False.elim (hy rfl)
      | tail _ hys =>
        have hlen := ih hys
        exact congrArg (· + 1) hlen

private theorem length_ge_four_of_four_distinct (L : List Nat) (a b c d : Nat)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ L.length := by
  let L1 := removeOne a L
  have hlen1 : L1.length + 1 = L.length := length_removeOne_of_mem L ha
  have hb1 : b ∈ L1 := mem_removeOne_of_ne (Ne.symm hab) L hb
  have hc1 : c ∈ L1 := mem_removeOne_of_ne (Ne.symm hac) L hc
  have hd1 : d ∈ L1 := mem_removeOne_of_ne (Ne.symm had) L hd
  let L2 := removeOne b L1
  have hlen2 : L2.length + 1 = L1.length := length_removeOne_of_mem L1 hb1
  have hc2 : c ∈ L2 := mem_removeOne_of_ne (Ne.symm hbc) L1 hc1
  have hd2 : d ∈ L2 := mem_removeOne_of_ne (Ne.symm hbd) L1 hd1
  let L3 := removeOne c L2
  have hlen3 : L3.length + 1 = L2.length := length_removeOne_of_mem L2 hc2
  have hd3 : d ∈ L3 := mem_removeOne_of_ne (Ne.symm hcd) L2 hd2
  let L4 := removeOne d L3
  have hlen4 : L4.length + 1 = L3.length := length_removeOne_of_mem L3 hd3
  omega

private theorem prove_part4 : part4_min_four_ramified_places := by
  intro α h6 hlt4
  -- Step 1: Find u1 ∈ α.supp with localIndex α u1 = 2
  have hndvd3 : ¬ globalIndex α ∣ 3 := by rw [h6]; decide
  rcases exists_not_dvd_of_not_listLcm_dvd α.supp (localIndex α) 3 hndvd3 with ⟨u1, hu1_mem, hu1_ndvd3⟩
  have hu1_eq2 : localIndex α u1 = 2 := by
    have hpos : 0 < localIndex α u1 := qOrder_pos (α.inv u1)
    have hlt := hlt4 u1
    have hne1 : localIndex α u1 ≠ 1 := fun h => hu1_ndvd3 (h ▸ Nat.one_dvd 3)
    have hne3 : localIndex α u1 ≠ 3 := fun h => hu1_ndvd3 (h ▸ Nat.dvd_refl 3)
    omega
  -- Step 2: Find a second distinct u2 ∈ α.supp with localIndex α u2 = 2
  have hnot_all_not2 : ¬ ∀ v, v ∈ α.supp → (v = u1 ∨ localIndex α v ≠ 2) := by
    intro hall
    have hothers : ∀ v, v ∈ α.supp → v ≠ u1 → qModZEq (qSmul 3 (α.inv v)) qZero := by
      intro v hv hne
      have hv_ne2 : localIndex α v ≠ 2 := by
        rcases hall v hv with rfl | h2
        · exact False.elim (hne rfl)
        · exact h2
      have hpos : 0 < localIndex α v := qOrder_pos (α.inv v)
      have hlt := hlt4 v
      have hdvd3 : localIndex α v ∣ 3 := by
        have h13 : localIndex α v = 1 ∨ localIndex α v = 3 := by omega
        rcases h13 with h1 | h3
        · rw [h1]; exact Nat.one_dvd 3
        · rw [h3]; exact Nat.dvd_refl 3
      exact (qSmul_zero_iff (α.inv v) 3).mpr hdvd3
    have hsum3 : qModZEq (sumQFrac α.supp (fun v => qSmul 3 (α.inv v))) (qSmul 3 (α.inv u1)) :=
      sumQFrac_eq_single_of_others_zero α.supp (fun v => qSmul 3 (α.inv v)) u1
        α.supp_nodup hu1_mem hothers
    have hrec3 : qModZEq (sumQFrac α.supp (fun v => qSmul 3 (α.inv v))) qZero :=
      qModZEq_trans (qModZEq_symm (qSmul_sumQFrac 3 α.supp α.inv))
        (qModZEq_trans (qModZEq_smul 3 α.reciprocity) ⟨0, by decide⟩)
    have hu1_zero : qModZEq (qSmul 3 (α.inv u1)) qZero :=
      qModZEq_trans (qModZEq_symm hsum3) hrec3
    exact hu1_ndvd3 ((qSmul_zero_iff (α.inv u1) 3).mp hu1_zero)
  rcases exists_mem_of_not_forall_dec α.supp (fun v => v = u1 ∨ localIndex α v ≠ 2) hnot_all_not2 with
    ⟨u2, hu2_mem, hu2_prop⟩
  have hu12 : u1 ≠ u2 := fun h => hu2_prop (Or.inl h.symm)
  have hu2_eq2 : localIndex α u2 = 2 := by
    by_cases h2 : localIndex α u2 = 2
    · exact h2
    · exact False.elim (hu2_prop (Or.inr h2))
  -- Step 3: Find w1 ∈ α.supp with localIndex α w1 = 3
  have hndvd2 : ¬ globalIndex α ∣ 2 := by rw [h6]; decide
  rcases exists_not_dvd_of_not_listLcm_dvd α.supp (localIndex α) 2 hndvd2 with ⟨w1, hw1_mem, hw1_ndvd2⟩
  have hw1_eq3 : localIndex α w1 = 3 := by
    have hpos : 0 < localIndex α w1 := qOrder_pos (α.inv w1)
    have hlt := hlt4 w1
    have hne1 : localIndex α w1 ≠ 1 := fun h => hw1_ndvd2 (h ▸ Nat.one_dvd 2)
    have hne2 : localIndex α w1 ≠ 2 := fun h => hw1_ndvd2 (h ▸ Nat.dvd_refl 2)
    omega
  -- Step 4: Find a second distinct w2 ∈ α.supp with localIndex α w2 = 3
  have hnot_all_not3 : ¬ ∀ v, v ∈ α.supp → (v = w1 ∨ localIndex α v ≠ 3) := by
    intro hall
    have hothers : ∀ v, v ∈ α.supp → v ≠ w1 → qModZEq (qSmul 2 (α.inv v)) qZero := by
      intro v hv hne
      have hv_ne3 : localIndex α v ≠ 3 := by
        rcases hall v hv with rfl | h3
        · exact False.elim (hne rfl)
        · exact h3
      have hpos : 0 < localIndex α v := qOrder_pos (α.inv v)
      have hlt := hlt4 v
      have hdvd2 : localIndex α v ∣ 2 := by
        have h12 : localIndex α v = 1 ∨ localIndex α v = 2 := by omega
        rcases h12 with h1 | h2
        · rw [h1]; exact Nat.one_dvd 2
        · rw [h2]; exact Nat.dvd_refl 2
      exact (qSmul_zero_iff (α.inv v) 2).mpr hdvd2
    have hsum2 : qModZEq (sumQFrac α.supp (fun v => qSmul 2 (α.inv v))) (qSmul 2 (α.inv w1)) :=
      sumQFrac_eq_single_of_others_zero α.supp (fun v => qSmul 2 (α.inv v)) w1
        α.supp_nodup hw1_mem hothers
    have hrec2 : qModZEq (sumQFrac α.supp (fun v => qSmul 2 (α.inv v))) qZero :=
      qModZEq_trans (qModZEq_symm (qSmul_sumQFrac 2 α.supp α.inv))
        (qModZEq_trans (qModZEq_smul 2 α.reciprocity) ⟨0, by decide⟩)
    have hw1_zero : qModZEq (qSmul 2 (α.inv w1)) qZero :=
      qModZEq_trans (qModZEq_symm hsum2) hrec2
    exact hw1_ndvd2 ((qSmul_zero_iff (α.inv w1) 2).mp hw1_zero)
  rcases exists_mem_of_not_forall_dec α.supp (fun v => v = w1 ∨ localIndex α v ≠ 3) hnot_all_not3 with
    ⟨w2, hw2_mem, hw2_prop⟩
  have hw12 : w1 ≠ w2 := fun h => hw2_prop (Or.inl h.symm)
  have hw2_eq3 : localIndex α w2 = 3 := by
    by_cases h3 : localIndex α w2 = 3
    · exact h3
    · exact False.elim (hw2_prop (Or.inr h3))
  -- Step 5: Pairwise distinctness gives α.supp.length ≥ 4
  have hu1w1 : u1 ≠ w1 := fun h => by rw [h, hw1_eq3] at hu1_eq2; exact (by decide : ¬ (3 = 2)) hu1_eq2
  have hu1w2 : u1 ≠ w2 := fun h => by rw [h, hw2_eq3] at hu1_eq2; exact (by decide : ¬ (3 = 2)) hu1_eq2
  have hu2w1 : u2 ≠ w1 := fun h => by rw [h, hw1_eq3] at hu2_eq2; exact (by decide : ¬ (3 = 2)) hu2_eq2
  have hu2w2 : u2 ≠ w2 := fun h => by rw [h, hw2_eq3] at hu2_eq2; exact (by decide : ¬ (3 = 2)) hu2_eq2
  exact ⟨⟨u1, u2, hu1_mem, hu2_mem, hu12, hu1_eq2, hu2_eq2⟩,
         ⟨w1, w2, hw1_mem, hw2_mem, hw12, hw1_eq3, hw2_eq3⟩,
         length_ge_four_of_four_distinct α.supp u1 u2 w1 w2
           hu1_mem hu2_mem hw1_mem hw2_mem hu12 hu1w1 hu1w2 hu2w1 hu2w2 hw12⟩

end OMA.P_mo_491694

theorem OMA.solution : type_of% @OMA.S_mo_491694.main :=
  ⟨OMA.P_mo_491694.prove_part1,
   OMA.P_mo_491694.prove_part2,
   OMA.P_mo_491694.prove_part3,
   OMA.P_mo_491694.prove_part4⟩
