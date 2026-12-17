import OMAStatements.S_mo_272560
import Mathlib.Logic.Basic

open OMA.S_mo_272560

namespace OMA.P_mo_272560

/-! ### Section 1: Basic Commutative Group and Involution Lemmas -/

private theorem grp_mul_one {G : Type} (grp : CommGrp G) (a : G) :
    grp.mul a grp.one = a := by
  rw [grp.mul_comm, grp.one_mul]

private theorem grp_inv_mul {G : Type} (grp : CommGrp G) (a : G) :
    grp.mul (grp.inv a) a = grp.one := by
  rw [grp.mul_comm, grp.mul_inv]

private theorem grp_mul_left_cancel {G : Type} (grp : CommGrp G) {a b c : G}
    (h : grp.mul a b = grp.mul a c) : b = c := by
  have h1 := congrArg (grp.mul (grp.inv a)) h
  rw [← grp.mul_assoc, ← grp.mul_assoc, grp_inv_mul, grp.one_mul, grp.one_mul] at h1
  exact h1

private theorem grp_inv_unique {G : Type} (grp : CommGrp G) {a b : G}
    (h : grp.mul a b = grp.one) : b = grp.inv a := by
  apply grp_mul_left_cancel grp (a := a)
  rw [h, grp.mul_inv]

private theorem grp_inv_one {G : Type} (grp : CommGrp G) :
    grp.inv grp.one = grp.one := by
  symm; apply grp_inv_unique grp; exact grp.one_mul grp.one

private theorem grp_inv_inv {G : Type} (grp : CommGrp G) (a : G) :
    grp.inv (grp.inv a) = a := by
  symm; apply grp_inv_unique grp; exact grp_inv_mul grp a

private theorem grp_inv_mul_eq {G : Type} (grp : CommGrp G) (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv a) (grp.inv b) := by
  symm; apply grp_inv_unique grp
  calc grp.mul (grp.mul a b) (grp.mul (grp.inv a) (grp.inv b))
    _ = grp.mul (grp.mul a (grp.inv a)) (grp.mul b (grp.inv b)) := by
        rw [grp.mul_assoc, ← grp.mul_assoc b, grp.mul_comm b (grp.inv a),
          grp.mul_assoc (grp.inv a), ← grp.mul_assoc]
    _ = grp.one := by rw [grp.mul_inv, grp.mul_inv, grp.one_mul]

private theorem grp_mul_inv_eq_one_iff {G : Type} (grp : CommGrp G) (a b : G) :
    grp.mul a (grp.inv b) = grp.one ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => grp.mul z b) h
    rw [grp.mul_assoc, grp_inv_mul, grp_mul_one, grp.one_mul] at h1
    exact h1
  · intro h; subst h; exact grp.mul_inv a

private theorem grp_mul_inv_trans {G : Type} (grp : CommGrp G) (a b c : G) :
    grp.mul (grp.mul a (grp.inv b)) (grp.mul b (grp.inv c)) = grp.mul a (grp.inv c) := by
  rw [grp.mul_assoc, ← grp.mul_assoc (grp.inv b), grp_inv_mul, grp.one_mul]

private theorem grp_mul4 {G : Type} (grp : CommGrp G) (a b c d : G) :
    grp.mul (grp.mul a b) (grp.mul c d) = grp.mul (grp.mul a c) (grp.mul b d) := by
  rw [grp.mul_assoc a b, ← grp.mul_assoc b c, grp.mul_comm b c,
    grp.mul_assoc c b, ← grp.mul_assoc a c]

private theorem grp_hom_one {G H : Type} (gG : CommGrp G) (gH : CommGrp H) (f : G → H)
    (hmul : ∀ a b, f (gG.mul a b) = gH.mul (f a) (f b)) : f gG.one = gH.one := by
  apply grp_mul_left_cancel gH (a := f gG.one)
  rw [← hmul, gG.one_mul, grp_mul_one]

private theorem grp_hom_inv {G H : Type} (gG : CommGrp G) (gH : CommGrp H) (f : G → H)
    (hmul : ∀ a b, f (gG.mul a b) = gH.mul (f a) (f b)) (a : G) :
    f (gG.inv a) = gH.inv (f a) := by
  apply grp_inv_unique gH
  rw [← hmul, gG.mul_inv, grp_hom_one gG gH f hmul]

private theorem inv_act_one {G : Type} {grp : CommGrp G} (σ : GrpInvolution grp) :
    σ.act grp.one = grp.one :=
  grp_hom_one grp grp σ.act σ.act_mul

private theorem inv_act_inv {G : Type} {grp : CommGrp G} (σ : GrpInvolution grp) (a : G) :
    σ.act (grp.inv a) = grp.inv (σ.act a) :=
  grp_hom_inv grp grp σ.act σ.act_mul a

/-! ### Section 2: Finite Counting, Pigeonhole, and Part 1 (Involution Parity & 2-Torsion) -/

private def removeFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: l => if a = x then l else a :: removeFirst x l

private theorem removeFirst_length_lt {α : Type} [DecidableEq α] {x : α} {l : List α}
    (hx : x ∈ l) : (removeFirst x l).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    unfold removeFirst
    by_cases hax : a = x
    · simp [hax]
    · simp only [hax, ↓reduceIte, List.length_cons]
      have hx' : x ∈ l := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ hm => exact hm
      have := ih hx'
      omega

private theorem mem_removeFirst {α : Type} [DecidableEq α] {x y : α} {l : List α}
    (hy : y ∈ l) (hne : y ≠ x) : y ∈ removeFirst x l := by
  induction l with
  | nil => cases hy
  | cons a l ih =>
    unfold removeFirst
    by_cases hax : a = x
    · simp only [hax, ↓reduceIte]
      cases hy with
      | head => exact absurd hax hne
      | tail _ hm => exact hm
    · simp only [hax, ↓reduceIte]
      cases hy with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (ih hm)

private theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hnd, hsub => by
    have ha : a ∈ l2 := hsub a (List.Mem.head _)
    have hnd_cons := List.nodup_cons.mp hnd
    have hsub' : ∀ x, x ∈ l1 → x ∈ removeFirst a l2 := fun x hx =>
      mem_removeFirst (hsub x (List.Mem.tail _ hx)) (fun hxa => hnd_cons.1 (hxa ▸ hx))
    have hle := nodup_length_le l1 (removeFirst a l2) hnd_cons.2 hsub'
    have hlen := removeFirst_length_lt ha
    simp only [List.length_cons]
    omega

private theorem nodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have ⟨h1, h2⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map hinj h2⟩
    rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
    exact h1 (hinj x a hfx ▸ hx)

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have ⟨h1, h2⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p a
    · exact nodup_filter p h2
    · exact List.nodup_cons.mpr ⟨fun hm => h1 (List.mem_filter.mp hm).1, nodup_filter p h2⟩

private theorem fin_bijection_eq {a b : Nat} (f : Fin a → Fin b) (g : Fin b → Fin a)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) : a = b := by
  have finj : ∀ x y, f x = f y → x = y := fun x y h => by
    have := congrArg g h; rw [hfg, hfg] at this; exact this
  have ginj : ∀ x y, g x = g y → x = y := fun x y h => by
    have := congrArg f h; rw [hgf, hgf] at this; exact this
  have h1 : a ≤ b := by
    have hnd : ((List.finRange a).map f).Nodup :=
      nodup_map finj (List.nodup_finRange a)
    have hsub : ∀ y, y ∈ (List.finRange a).map f → y ∈ List.finRange b :=
      fun y _ => List.mem_finRange y
    have hle := nodup_length_le _ _ hnd hsub
    simp only [List.length_map, List.length_finRange] at hle
    exact hle
  have h2 : b ≤ a := by
    have hnd : ((List.finRange b).map g).Nodup :=
      nodup_map ginj (List.nodup_finRange b)
    have hsub : ∀ x, x ∈ (List.finRange b).map g → x ∈ List.finRange a :=
      fun x _ => List.mem_finRange x
    have hle := nodup_length_le _ _ hnd hsub
    simp only [List.length_map, List.length_finRange] at hle
    exact hle
  omega

private theorem fin_inj_le {a b : Nat} (f : Fin a → Fin b)
    (finj : ∀ x y, f x = f y → x = y) : a ≤ b := by
  have hnd : ((List.finRange a).map f).Nodup :=
    nodup_map finj (List.nodup_finRange a)
  have hsub : ∀ y, y ∈ (List.finRange a).map f → y ∈ List.finRange b :=
    fun y _ => List.mem_finRange y
  have hle := nodup_length_le _ _ hnd hsub
  simp only [List.length_map, List.length_finRange] at hle
  exact hle

private theorem fin_inj_surj_of_eq {a : Nat} (f : Fin a → Fin a)
    (finj : ∀ x y, f x = f y → x = y) : ∀ y : Fin a, ∃ x : Fin a, f x = y := by
  intro y
  apply Classical.byContradiction; intro hnot
  have hnotmem : y ∉ (List.finRange a).map f := by
    intro hm
    rcases List.mem_map.mp hm with ⟨x, _, hfx⟩
    exact hnot ⟨x, hfx⟩
  have hnd : (y :: (List.finRange a).map f).Nodup :=
    List.nodup_cons.mpr ⟨hnotmem, nodup_map finj (List.nodup_finRange a)⟩
  have hsub : ∀ z, z ∈ (y :: (List.finRange a).map f) → z ∈ List.finRange a :=
    fun z _ => List.mem_finRange z
  have hle := nodup_length_le _ _ hnd hsub
  simp only [List.length_cons, List.length_map, List.length_finRange] at hle
  omega

private theorem countBool_eq_filter_length :
    ∀ (n : Nat) (p : Fin n → Bool),
      countBool n p = ((List.finRange n).filter p).length
  | 0, _ => rfl
  | k + 1, p => by
    unfold countBool
    rw [countBool_eq_filter_length k, List.finRange_succ_last, List.filter_append,
      List.length_append, List.filter_map, List.length_map]
    simp only [List.filter_cons, List.filter_nil]
    have hcomp : (p ∘ Fin.castSucc) = (fun i : Fin k => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := rfl
    rw [hcomp]
    have hlast : Fin.last k = ⟨k, Nat.lt_succ_self k⟩ := rfl
    rw [hlast]
    cases hp : p ⟨k, Nat.lt_succ_self k⟩ <;> simp

private theorem countBool_bijection {n : Nat} (f : Fin n → Fin n)
    (hinv : ∀ x, f (f x) = x) (p : Fin n → Bool) :
    countBool n (fun x => p (f x)) = countBool n p := by
  rw [countBool_eq_filter_length, countBool_eq_filter_length]
  have finj : ∀ x y, f x = f y → x = y := fun x y h => by
    have := congrArg f h; rw [hinv, hinv] at this; exact this
  have h1 : (((List.finRange n).filter (fun x => p (f x))).map f).length ≤
      ((List.finRange n).filter p).length := by
    apply nodup_length_le
    · exact nodup_map finj (nodup_filter _ (List.nodup_finRange n))
    · intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hpx : p (f x) = true := (List.mem_filter.mp hx).2
      exact List.mem_filter.mpr ⟨List.mem_finRange _, hpx⟩
  have h2 : (((List.finRange n).filter p).map f).length ≤
      ((List.finRange n).filter (fun x => p (f x))).length := by
    apply nodup_length_le
    · exact nodup_map finj (nodup_filter _ (List.nodup_finRange n))
    · intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hpx : p x = true := (List.mem_filter.mp hx).2
      refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
      rw [hinv]; exact hpx
  rw [List.length_map] at h1 h2
  omega

private theorem countBool_true : ∀ n : Nat, countBool n (fun _ => true) = n
  | 0 => rfl
  | k + 1 => by unfold countBool; simp [countBool_true k]

private theorem countBool_false : ∀ n : Nat, countBool n (fun _ => false) = 0
  | 0 => rfl
  | k + 1 => by unfold countBool; simp [countBool_false k]

private theorem countBool_ext : ∀ (n : Nat) (p q : Fin n → Bool),
    (∀ x, p x = q x) → countBool n p = countBool n q
  | 0, _, _, _ => rfl
  | k + 1, p, q, h => by
    unfold countBool
    rw [countBool_ext k _ _ (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h]

private theorem countBool_partition3 :
    ∀ (n : Nat) (p a b c : Fin n → Bool),
      (∀ x, (if p x then 1 else 0) =
        (if a x then 1 else 0) + (if b x then 1 else 0) + (if c x then 1 else 0)) →
      countBool n p = countBool n a + countBool n b + countBool n c
  | 0, _, _, _, _, _ => rfl
  | k + 1, p, a, b, c, h => by
    unfold countBool
    have ih := countBool_partition3 k
      (fun i => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => a ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => b ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => c ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have hlast := h ⟨k, Nat.lt_succ_self k⟩
    omega

private theorem countBool_involution_parity {n : Nat} (f : Fin n → Fin n)
    (hinv : ∀ x, f (f x) = x) (p : Fin n → Bool) (hp : ∀ x, p (f x) = p x) :
    countBool n p % 2 = countBool n (fun x => p x && decide (f x = x)) % 2 := by
  let a : Fin n → Bool := fun x => p x && decide (f x = x)
  let b : Fin n → Bool := fun x => p x && decide (x.1 < (f x).1)
  let c : Fin n → Bool := fun x => p x && decide ((f x).1 < x.1)
  have hpart : countBool n p = countBool n a + countBool n b + countBool n c := by
    apply countBool_partition3
    intro x
    dsimp only [a, b, c]
    by_cases hpx : p x = true
    · simp only [hpx, Bool.true_and, ↓reduceIte]
      by_cases heq : f x = x
      · simp [heq]
      · have hne : x.1 ≠ (f x).1 := fun h => heq (Fin.ext h.symm)
        by_cases hlt1 : x.1 < (f x).1
        · have hlt2 : ¬ ((f x).1 < x.1) := by omega
          simp [heq, hlt1, hlt2]
        · have hlt2 : (f x).1 < x.1 := by omega
          simp [heq, hlt1, hlt2]
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp [hpf]
  have hbc : countBool n b = countBool n c := by
    rw [← countBool_bijection f hinv b]
    apply countBool_ext; intro x
    dsimp only [b, c]
    rw [hp x, hinv x]
  change countBool n p % 2 = countBool n a % 2
  rw [hpart, hbc]
  omega

private theorem countBool_pos_of_mem {n : Nat} (p : Fin n → Bool) {x : Fin n} (hx : p x = true) :
    0 < countBool n p := by
  rw [countBool_eq_filter_length]
  have hm : x ∈ (List.finRange n).filter p := List.mem_filter.mpr ⟨List.mem_finRange x, hx⟩
  cases h : (List.finRange n).filter p with
  | nil => rw [h] at hm; cases hm
  | cons _ _ => simp

private theorem exists_ne_of_countBool_ge_two {n : Nat} (p : Fin n → Bool) (x0 : Fin n)
    (hge : 2 ≤ countBool n p) : ∃ x : Fin n, x ≠ x0 ∧ p x = true := by
  rw [countBool_eq_filter_length] at hge
  have hnd : ((List.finRange n).filter p).Nodup :=
    nodup_filter _ (List.nodup_finRange n)
  cases h : (List.finRange n).filter p with
  | nil => rw [h] at hge; simp at hge
  | cons a l =>
    cases l with
    | nil => rw [h] at hge; simp at hge
    | cons b l' =>
      rw [h] at hnd
      have hab : a ≠ b := by
        intro heq; subst heq
        exact (List.nodup_cons.mp hnd).1 (List.Mem.head _)
      have ha : p a = true := (List.mem_filter.mp (h ▸ List.Mem.head _)).2
      have hb : p b = true := (List.mem_filter.mp (h ▸ List.Mem.tail _ (List.Mem.head _))).2
      by_cases hax : a = x0
      · exact ⟨b, fun hbx => hab (hax.trans hbx.symm), hb⟩
      · exact ⟨a, hax, ha⟩

private theorem part1_involution_parity :
    ∀ (n : Nat) (grp : CommGrp (Fin n)) (σ : GrpInvolution grp),
      n % 2 = fixedCount σ % 2 ∧
      fixedCount σ % 2 = twoTorsionFixedCount grp σ % 2 ∧
      (n % 2 = 0 ↔ ∃ x : Fin n, x ≠ grp.one ∧ σ.act x = x ∧ grp.mul x x = grp.one) := by
  intro n grp σ
  have h1 : n % 2 = fixedCount σ % 2 := by
    have hp := countBool_involution_parity σ.act σ.act_invol (fun _ => true) (fun _ => rfl)
    rw [countBool_true] at hp
    unfold fixedCount
    rw [hp]
    simp only [Bool.true_and]
  have h2 : fixedCount σ % 2 = twoTorsionFixedCount grp σ % 2 := by
    have hinv_inv : ∀ x, grp.inv (grp.inv x) = x := grp_inv_inv grp
    have hp_inv : ∀ x, decide (σ.act (grp.inv x) = grp.inv x) = decide (σ.act x = x) := by
      intro x
      by_cases h : σ.act x = x
      · have h' : σ.act (grp.inv x) = grp.inv x := by rw [inv_act_inv, h]
        simp [h, h']
      · have h' : σ.act (grp.inv x) ≠ grp.inv x := fun heq => by
          rw [inv_act_inv] at heq
          have := congrArg grp.inv heq
          rw [grp_inv_inv, grp_inv_inv] at this
          exact h this
        simp [h, h']
    have hp := countBool_involution_parity grp.inv hinv_inv
      (fun x => decide (σ.act x = x)) hp_inv
    unfold fixedCount twoTorsionFixedCount
    rw [hp]
    congr 1
    apply countBool_ext; intro x
    have hiff : grp.inv x = x ↔ grp.mul x x = grp.one := by
      constructor
      · intro hx; calc grp.mul x x = grp.mul x (grp.inv x) := by rw [hx]
          _ = grp.one := grp.mul_inv x
      · intro hx; exact (grp_inv_unique grp hx).symm
    by_cases hfix : σ.act x = x <;> by_cases hsq : grp.mul x x = grp.one
    · have hi : grp.inv x = x := hiff.mpr hsq
      simp [hfix, hsq, hi]
    · have hi : grp.inv x ≠ x := fun h => hsq (hiff.mp h)
      simp [hfix, hsq, hi]
    · simp [hfix]
    · simp [hfix]
  refine ⟨h1, h2, ?_⟩
  constructor
  · intro heven
    have ht_even : twoTorsionFixedCount grp σ % 2 = 0 := by omega
    have hone_mem : decide (σ.act grp.one = grp.one ∧ grp.mul grp.one grp.one = grp.one) = true := by
      simp [inv_act_one, grp.one_mul]
    have hpos : 0 < twoTorsionFixedCount grp σ :=
      countBool_pos_of_mem _ hone_mem
    have hge2 : 2 ≤ twoTorsionFixedCount grp σ := by omega
    rcases exists_ne_of_countBool_ge_two _ grp.one hge2 with ⟨x, hne, hdec⟩
    have hprop := of_decide_eq_true hdec
    exact ⟨x, hne, hprop.1, hprop.2⟩
  · rintro ⟨x, hne, _, hsq⟩
    let f : Fin n → Fin n := fun y => grp.mul x y
    have hfinv : ∀ y, f (f y) = y := fun y => by
      dsimp only [f]; rw [← grp.mul_assoc, hsq, grp.one_mul]
    have hfp := countBool_involution_parity f hfinv (fun _ => true) (fun _ => rfl)
    rw [countBool_true] at hfp
    have hzero : countBool n (fun y => true && decide (f y = y)) = 0 := by
      rw [← countBool_false n]
      apply countBool_ext; intro y
      have hne' : f y ≠ y := by
        intro heq
        dsimp only [f] at heq
        have h1' : grp.mul y x = grp.mul y grp.one := by
          rw [grp.mul_comm, heq, grp_mul_one]
        exact hne (grp_mul_left_cancel grp h1')
      simp [hne']
    rw [hzero] at hfp
    exact hfp

/-! ### Section 3: Part 2 — Hilbert's Theorem 90 for Quadratic Field Extensions -/

private theorem field_add_zero {L : Type} (F : FieldStruct L) (a : L) :
    F.add a F.zero = a := by rw [F.add_comm, F.zero_add]

private theorem field_neg_add {L : Type} (F : FieldStruct L) (a : L) :
    F.add (F.neg a) a = F.zero := by rw [F.add_comm, F.add_neg]

private theorem field_add_left_cancel {L : Type} (F : FieldStruct L) {a b c : L}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, field_neg_add, F.zero_add, F.zero_add] at h1
  exact h1

private theorem field_neg_unique {L : Type} (F : FieldStruct L) {a b : L}
    (h : F.add a b = F.zero) : b = F.neg a := by
  apply field_add_left_cancel F (a := a); rw [h, F.add_neg]

private theorem field_mul_zero {L : Type} (F : FieldStruct L) (a : L) :
    F.mul a F.zero = F.zero := by
  apply field_add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, field_add_zero]

private theorem field_mul_one {L : Type} (F : FieldStruct L) (a : L) :
    F.mul a F.one = a := by rw [F.mul_comm, F.one_mul]

private theorem field_mul_neg {L : Type} (F : FieldStruct L) (a b : L) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply field_neg_unique F
  rw [← F.left_distrib, F.add_neg, field_mul_zero]

private theorem field_neg_mul {L : Type} (F : FieldStruct L) (a b : L) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, field_mul_neg, F.mul_comm]

private theorem field_neg_neg {L : Type} (F : FieldStruct L) (a : L) :
    F.neg (F.neg a) = a := by
  symm; apply field_neg_unique F; exact field_neg_add F a

private theorem field_mul_right_cancel {L : Type} (F : FieldStruct L) {a b c : L}
    (hc : c ≠ F.zero) (h : F.mul a c = F.mul b c) : a = b := by
  have h1 := congrArg (fun z => F.mul z (F.inv c)) h
  rw [F.mul_assoc, F.mul_assoc, F.mul_inv_cancel c hc, field_mul_one, field_mul_one] at h1
  exact h1

private theorem qfi_act_zero {L : Type} {F : FieldStruct L} (σ : QuadFieldInvolution F) :
    σ.act F.zero = F.zero := by
  apply field_add_left_cancel F (a := σ.act F.zero)
  rw [← σ.act_add, F.zero_add, field_add_zero]

private theorem qfi_act_neg {L : Type} {F : FieldStruct L} (σ : QuadFieldInvolution F) (a : L) :
    σ.act (F.neg a) = F.neg (σ.act a) := by
  apply field_neg_unique F
  rw [← σ.act_add, F.add_neg, qfi_act_zero]

private theorem qfi_act_one {L : Type} {F : FieldStruct L} (σ : QuadFieldInvolution F) :
    σ.act F.one = F.one := by
  have hne : σ.act F.one ≠ F.zero := by
    intro h0
    have h1 := congrArg σ.act h0
    rw [σ.act_invol, qfi_act_zero] at h1
    exact F.one_ne_zero h1
  apply field_mul_right_cancel F hne
  rw [← σ.act_mul, F.one_mul, F.one_mul]

private theorem part2_hilbert90 :
    ∀ (L : Type) (F : FieldStruct L) (σ : QuadFieldInvolution F),
      F.add F.one F.one ≠ F.zero →
      ∀ x : L, x ≠ F.zero →
        (F.mul x (σ.act x) = F.one ↔
          ∃ y : L, y ≠ F.zero ∧ F.mul x (σ.act y) = y) := by
  intro L F σ _ x _
  constructor
  · intro hnorm
    by_cases hxp1 : F.add x F.one = F.zero
    · have hxneg : x = F.neg F.one := by
        have h' : F.add F.one x = F.zero := by rw [F.add_comm]; exact hxp1
        exact field_neg_unique F h'
      rcases σ.nontrivial with ⟨a, ha⟩
      let y := F.add a (F.neg (σ.act a))
      have hy0 : y ≠ F.zero := by
        intro h0
        have h1 := congrArg (fun z => F.add z (σ.act a)) h0
        rw [F.add_assoc, field_neg_add, field_add_zero, F.zero_add] at h1
        exact ha h1.symm
      refine ⟨y, hy0, ?_⟩
      have hsy : σ.act y = F.neg y := by
        dsimp only [y]
        rw [σ.act_add, qfi_act_neg, σ.act_invol]
        apply field_neg_unique F
        rw [F.add_assoc, ← F.add_assoc (F.neg (σ.act a)), field_neg_add, F.zero_add, F.add_neg]
      rw [hxneg, hsy, field_neg_mul, F.one_mul, field_neg_neg]
    · refine ⟨F.add x F.one, hxp1, ?_⟩
      rw [σ.act_add, qfi_act_one, F.left_distrib, hnorm, field_mul_one, F.add_comm]
  · rintro ⟨y, hy0, hxy⟩
    have h1 := congrArg σ.act hxy
    rw [σ.act_mul, σ.act_invol] at h1
    have h2 := congrArg (F.mul x) h1
    rw [← F.mul_assoc, hxy] at h2
    apply field_mul_right_cancel F hy0
    rw [h2, F.one_mul]

/-! ### Section 4: `HasIndex` Algebra & Part 3 (Chevalley Formula + Conner–Hurrelbrink) -/

private theorem hasIndex_unique {G : Type} {grp : CommGrp G} {S H : G → Prop} {a b : Nat}
    (hH_mul : ∀ u v, H u → H v → H (grp.mul u v))
    (ha : HasIndex grp S H a) (hb : HasIndex grp S H b) : a = b := by
  rcases ha with ⟨ra, hraS, hraCov, hraDisj⟩
  rcases hb with ⟨rb, hrbS, hrbCov, hrbDisj⟩
  have hf : ∀ i : Fin a, ∃ j : Fin b, H (grp.mul (ra i) (grp.inv (rb j))) :=
    fun i => hrbCov (ra i) (hraS i)
  have hg : ∀ j : Fin b, ∃ i : Fin a, H (grp.mul (rb j) (grp.inv (ra i))) :=
    fun j => hraCov (rb j) (hrbS j)
  let f : Fin a → Fin b := fun i => Classical.choose (hf i)
  let g : Fin b → Fin a := fun j => Classical.choose (hg j)
  apply fin_bijection_eq f g
  · intro i
    have h1 : H (grp.mul (ra i) (grp.inv (rb (f i)))) := Classical.choose_spec (hf i)
    have h2 : H (grp.mul (rb (f i)) (grp.inv (ra (g (f i))))) := Classical.choose_spec (hg (f i))
    have h3 : H (grp.mul (ra i) (grp.inv (ra (g (f i))))) := by
      rw [← grp_mul_inv_trans grp (ra i) (rb (f i)) (ra (g (f i)))]
      exact hH_mul _ _ h1 h2
    exact (hraDisj i (g (f i)) h3).symm
  · intro j
    have h1 : H (grp.mul (rb j) (grp.inv (ra (g j)))) := Classical.choose_spec (hg j)
    have h2 : H (grp.mul (ra (g j)) (grp.inv (rb (f (g j))))) := Classical.choose_spec (hf (g j))
    have h3 : H (grp.mul (rb j) (grp.inv (rb (f (g j))))) := by
      rw [← grp_mul_inv_trans grp (rb j) (ra (g j)) (rb (f (g j)))]
      exact hH_mul _ _ h1 h2
    exact (hrbDisj j (f (g j)) h3).symm

private theorem hasIndex_tower {G : Type} {grp : CommGrp G} {S K H : G → Prop} {a b : Nat}
    (hS_mul : ∀ u v, S u → S v → S (grp.mul u v))
    (hK_sub : ∀ u, K u → S u)
    (hK_mul : ∀ u v, K u → K v → K (grp.mul u v))
    (hK_inv : ∀ u, K u → K (grp.inv u))
    (hH_sub : ∀ u, H u → K u)
    (ha : HasIndex grp S K a) (hb : HasIndex grp K H b) :
    HasIndex grp S H (a * b) := by
  rcases ha with ⟨ra, hraS, hraCov, hraDisj⟩
  rcases hb with ⟨rb, hrbK, hrbCov, hrbDisj⟩
  by_cases hb0 : b = 0
  · subst hb0
    refine ⟨fun p => absurd p.2 (by omega), fun p => absurd p.2 (by omega), ?_, fun p => absurd p.2 (by omega)⟩
    intro x hx
    rcases hraCov x hx with ⟨i, hiK⟩
    rcases hrbCov _ hiK with ⟨j, _⟩
    exact absurd j.2 (by omega)
  · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
    let reps : Fin (a * b) → G := fun p =>
      grp.mul (ra ⟨p.1 / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 (Nat.mul_comm a b))⟩)
              (rb ⟨p.1 % b, Nat.mod_lt p.1 hbpos⟩)
    refine ⟨reps, ?_, ?_, ?_⟩
    · intro p
      exact hS_mul _ _ (hraS _) (hK_sub _ (hrbK _))
    · intro x hx
      rcases hraCov x hx with ⟨i, hiK⟩
      rcases hrbCov _ hiK with ⟨j, hjH⟩
      have hidx : i.1 * b + j.1 < a * b := by
        have hi : i.1 + 1 ≤ a := i.2
        have hj : j.1 < b := j.2
        calc i.1 * b + j.1 < i.1 * b + b := Nat.add_lt_add_left hj _
          _ = (i.1 + 1) * b := by rw [Nat.succ_mul]
          _ ≤ a * b := Nat.mul_le_mul_right b hi
      refine ⟨⟨i.1 * b + j.1, hidx⟩, ?_⟩
      have hdiv : (i.1 * b + j.1) / b = i.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt j.2, Nat.add_zero]
      have hmod : (i.1 * b + j.1) % b = j.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      have hrep : reps ⟨i.1 * b + j.1, hidx⟩ = grp.mul (ra i) (rb j) := by
        dsimp only [reps]
        congr 1
        · congr 1; exact Fin.ext hdiv
        · congr 1; exact Fin.ext hmod
      rw [hrep, grp_inv_mul_eq, ← grp.mul_assoc]
      exact hjH
    · intro p q hpq
      dsimp only [reps] at hpq
      let ip : Fin a := ⟨p.1 / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 (Nat.mul_comm a b))⟩
      let jp : Fin b := ⟨p.1 % b, Nat.mod_lt p.1 hbpos⟩
      let iq : Fin a := ⟨q.1 / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.2 (Nat.mul_comm a b))⟩
      let jq : Fin b := ⟨q.1 % b, Nat.mod_lt q.1 hbpos⟩
      have hpqK : K (grp.mul (grp.mul (ra ip) (rb jp)) (grp.inv (grp.mul (ra iq) (rb jq)))) :=
        hH_sub _ hpq
      have hreq : grp.mul (ra ip) (grp.inv (ra iq)) =
          grp.mul (grp.mul (grp.mul (ra ip) (rb jp)) (grp.inv (grp.mul (ra iq) (rb jq))))
                  (grp.mul (rb jq) (grp.inv (rb jp))) := by
        rw [grp_inv_mul_eq, grp_mul4 grp (ra ip) (rb jp) (grp.inv (ra iq)) (grp.inv (rb jq)),
          grp.mul_assoc, grp_mul4 grp (rb jp) (grp.inv (rb jq)) (rb jq) (grp.inv (rb jp)),
          grp.mul_comm (rb jp) (rb jq), grp.mul_comm (grp.inv (rb jq)) (grp.inv (rb jp)),
          grp_mul4 grp (rb jq) (rb jp) (grp.inv (rb jp)) (grp.inv (rb jq)),
          grp.mul_comm (rb jq) (grp.inv (rb jp)),
          ← grp.mul_assoc, grp.mul_assoc (grp.mul (ra ip) (grp.inv (ra iq))),
          grp.mul_comm (grp.inv (rb jp)) (rb jq),
          grp.mul_assoc (rb jq), ← grp.mul_assoc (grp.inv (rb jp)) (rb jp),
          grp_inv_mul, grp.one_mul, grp.mul_inv, grp_mul_one]
      have hiK : K (grp.mul (ra ip) (grp.inv (ra iq))) := by
        rw [hreq]
        exact hK_mul _ _ hpqK (hK_mul _ _ (hrbK jq) (hK_inv _ (hrbK jp)))
      have hipq : ip = iq := hraDisj ip iq hiK
      have hre : grp.mul (grp.mul (ra ip) (rb jp)) (grp.inv (grp.mul (ra iq) (rb jq))) =
          grp.mul (rb jp) (grp.inv (rb jq)) := by
        rw [hipq, grp_inv_mul_eq, grp.mul_assoc,
          ← grp.mul_assoc (rb jp), grp.mul_comm (rb jp) (grp.inv (ra iq)),
          grp.mul_assoc (grp.inv (ra iq)), ← grp.mul_assoc (ra iq), grp.mul_inv, grp.one_mul]
      rw [hre] at hpq
      have hjpq : jp = jq := hrbDisj jp jq hpq
      apply Fin.ext
      have hd : p.1 / b = q.1 / b := congrArg Fin.val hipq
      have hm : p.1 % b = q.1 % b := congrArg Fin.val hjpq
      have hp_eq := Nat.div_add_mod p.1 b
      have hq_eq := Nat.div_add_mod q.1 b
      rw [← hp_eq, ← hq_eq, hd, hm]

private theorem nodup_get_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ (i j : Fin l.length), l.get i = l.get j → i = j
  | [], _, i, _, _ => absurd i.2 (Nat.not_lt_zero _)
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | a :: l, hnd, ⟨0, _⟩, ⟨j + 1, hj⟩, heq => by
    have h1 := (List.nodup_cons.mp hnd).1
    have heq' : a = l.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := heq
    have hm : l.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ∈ l := List.get_mem l _
    exact absurd (heq' ▸ hm) h1
  | a :: l, hnd, ⟨i + 1, hi⟩, ⟨0, _⟩, heq => by
    have h1 := (List.nodup_cons.mp hnd).1
    have heq' : l.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩ = a := heq
    have hm : l.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ∈ l := List.get_mem l _
    exact absurd (heq' ▸ hm) h1
  | _ :: l, hnd, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, heq => by
    have h2 := (List.nodup_cons.mp hnd).2
    have hij := nodup_get_inj h2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ heq
    exact Fin.ext (congrArg (fun z : Fin l.length => z.1 + 1) hij)

private theorem hasIndex_of_fin_pred {n : Nat} (grp : CommGrp (Fin n)) (P : Fin n → Prop)
    [DecidablePred P] :
    HasIndex grp P (fun x => x = grp.one) (countBool n (fun x => decide (P x))) := by
  let L := (List.finRange n).filter (fun x => decide (P x))
  have hlen : L.length = countBool n (fun x => decide (P x)) :=
    (countBool_eq_filter_length n (fun x => decide (P x))).symm
  let reps : Fin (countBool n (fun x => decide (P x))) → Fin n :=
    fun i => L.get ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen.symm⟩
  refine ⟨reps, ?_, ?_, ?_⟩
  · intro i
    have hm : reps i ∈ L := List.get_mem L ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen.symm⟩
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  · intro x hx
    have hm : x ∈ L := List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
    rcases List.get_of_mem hm with ⟨idx, hidx⟩
    refine ⟨⟨idx.1, Nat.lt_of_lt_of_eq idx.2 hlen⟩, ?_⟩
    have hrep : reps ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 hlen⟩ = x := hidx
    rw [hrep, grp.mul_inv]
  · intro i j hij
    have heq : reps i = reps j := (grp_mul_inv_eq_one_iff grp _ _).mp hij
    have hnd : L.Nodup := nodup_filter _ (List.nodup_finRange n)
    have hget : (⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen.symm⟩ : Fin L.length) = ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen.symm⟩ :=
      nodup_get_inj hnd _ _ heq
    exact Fin.ext (congrArg (fun z : Fin L.length => z.1) hget)

private theorem hasIndex_fixedCount {n : Nat} (grp : CommGrp (Fin n)) (σ : GrpInvolution grp) :
    HasIndex grp (isFixed σ) (fun x => x = grp.one) (fixedCount σ) := by
  let _ : DecidablePred (isFixed σ) := fun x => inferInstanceAs (Decidable (σ.act x = x))
  exact hasIndex_of_fin_pred grp (isFixed σ)

/-- Ambiguous ideal classes: `C_amb = π_C(I^G) ⊆ C^G`. -/
private def isAmbClass {E M P I : Type} {hL : Nat}
    (S : QuadraticIdealSystem E M P I hL) (c : Fin hL) : Prop :=
  isFixed S.σC c ∧ ∃ a : I, isFixed S.σI a ∧ S.πC a = c

/-- Fixed principal ideals embedded in `I`: `ι_P(P^G)`. -/
private def isFixedPrincI {E M P I : Type} {hL : Nat}
    (S : QuadraticIdealSystem E M P I hL) (a : I) : Prop :=
  ∃ p : P, isFixed S.σP p ∧ a = S.ιP p

private theorem connecting1_index {E M P I : Type} {hL : Nat}
    (S : QuadraticIdealSystem E M P I hL) {h1 : Nat}
    (hh1 : HasIndex S.grpE (isCocycle S.grpE S.σE) (isCoboundary S.grpE S.σE) h1) :
    HasIndex S.grpI (isFixedPrincI S) (isBasePrincipal S) h1 := by
  rcases hh1 with ⟨ru, hruC, hruCov, hruDisj⟩
  have hlift : ∀ i : Fin h1, ∃ m : M, S.grpM.mul (S.σM.act m) (S.grpM.inv m) = S.ιE (ru i) := by
    intro i
    have hcM : isCocycle S.grpM S.σM (S.ιE (ru i)) := by
      unfold isCocycle
      rw [← S.ιE_eqv, ← S.ιE_mul, hruC i, grp_hom_one S.grpE S.grpM S.ιE S.ιE_mul]
    rcases S.h90 (S.ιE (ru i)) hcM with ⟨v, hv⟩
    refine ⟨S.grpM.inv v, ?_⟩
    rw [inv_act_inv, grp_inv_inv, S.grpM.mul_comm, ← hv]
  let rm : Fin h1 → M := fun i => Classical.choose (hlift i)
  have hrm : ∀ i, S.grpM.mul (S.σM.act (rm i)) (S.grpM.inv (rm i)) = S.ιE (ru i) :=
    fun i => Classical.choose_spec (hlift i)
  let ra : Fin h1 → I := fun i => S.ιP (S.πP (rm i))
  refine ⟨ra, ?_, ?_, ?_⟩
  · intro i
    refine ⟨S.πP (rm i), ?_, rfl⟩
    unfold isFixed
    apply (grp_mul_inv_eq_one_iff S.grpP _ _).mp
    rw [← S.πP_eqv, ← grp_hom_inv S.grpM S.grpP S.πP S.πP_mul, ← S.πP_mul, hrm i]
    exact (S.exact_EM _).mpr ⟨ru i, rfl⟩
  · rintro a ⟨p, hpfix, rfl⟩
    rcases S.πP_surj p with ⟨m, rfl⟩
    have hker : S.πP (S.grpM.mul (S.σM.act m) (S.grpM.inv m)) = S.grpP.one := by
      rw [S.πP_mul, S.πP_eqv, grp_hom_inv S.grpM S.grpP S.πP S.πP_mul, hpfix, S.grpP.mul_inv]
    rcases (S.exact_EM _).mp hker with ⟨u, hu⟩
    have huc : isCocycle S.grpE S.σE u := by
      apply S.ιE_inj
      rw [S.ιE_mul, S.ιE_eqv, hu, grp_hom_one S.grpE S.grpM S.ιE S.ιE_mul]
      rw [S.σM.act_mul, S.σM.act_invol, inv_act_inv]
      rw [S.grpM.mul_comm m (S.grpM.inv (S.σM.act m)), grp_mul4, S.grpM.mul_inv, grp_inv_mul, S.grpM.one_mul]
    rcases hruCov u huc with ⟨i, v, hv⟩
    let m0 := S.grpM.mul (S.grpM.mul m (S.grpM.inv (rm i))) (S.ιE v)
    have hm0fix : isFixed S.σM m0 := by
      unfold isFixed
      apply (grp_mul_inv_eq_one_iff S.grpM _ _).mp
      dsimp only [m0]
      rw [S.σM.act_mul, S.σM.act_mul, inv_act_inv, ← S.ιE_eqv,
        grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_inv]
      have hstep :
          S.grpM.mul
            (S.grpM.mul (S.grpM.mul (S.σM.act m) (S.grpM.inv (S.σM.act (rm i)))) (S.ιE (S.σE.act v)))
            (S.grpM.mul (S.grpM.mul (S.grpM.inv m) (rm i)) (S.grpM.inv (S.ιE v))) =
          S.grpM.mul
            (S.grpM.mul (S.grpM.mul (S.σM.act m) (S.grpM.inv m))
                        (S.grpM.inv (S.grpM.mul (S.σM.act (rm i)) (S.grpM.inv (rm i)))))
            (S.grpM.inv (S.grpM.mul (S.ιE v) (S.grpM.inv (S.ιE (S.σE.act v))))) := by
        rw [grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_inv, grp_inv_inv]
        rw [S.grpM.mul_comm (S.grpM.inv (S.ιE v)) (S.ιE (S.σE.act v))]
        -- rearrange by commutativity and associativity
        have rearrange : ∀ a1 a2 a3 b1 b2 b3 : M,
            S.grpM.mul (S.grpM.mul (S.grpM.mul a1 a2) a3) (S.grpM.mul (S.grpM.mul b1 b2) b3) =
            S.grpM.mul (S.grpM.mul (S.grpM.mul a1 b1) (S.grpM.mul a2 b2)) (S.grpM.mul a3 b3) := by
          intro a1 a2 a3 b1 b2 b3
          rw [S.grpM.mul_assoc (S.grpM.mul a1 a2) a3,
            ← S.grpM.mul_assoc a3 (S.grpM.mul b1 b2),
            S.grpM.mul_comm a3 (S.grpM.mul b1 b2),
            S.grpM.mul_assoc (S.grpM.mul b1 b2) a3,
            ← S.grpM.mul_assoc (S.grpM.mul a1 a2) (S.grpM.mul b1 b2)]
          congr 1
          rw [S.grpM.mul_assoc a1 a2, ← S.grpM.mul_assoc a2 b1,
            S.grpM.mul_comm a2 b1, S.grpM.mul_assoc b1 a2, ← S.grpM.mul_assoc a1 b1]
        exact rearrange _ _ _ _ _ _
      rw [hstep, ← hu, hrm i,
        ← grp_hom_inv S.grpE S.grpM S.ιE S.ιE_mul,
        ← S.ιE_mul,
        ← grp_hom_inv S.grpE S.grpM S.ιE S.ιE_mul,
        ← S.ιE_mul,
        ← hv, S.grpM.mul_inv]
    refine ⟨i, m0, hm0fix, ?_⟩
    dsimp only [ra, m0]
    rw [S.πP_mul, S.πP_mul, grp_hom_inv S.grpM S.grpP S.πP S.πP_mul,
      (S.exact_EM _).mpr ⟨v, rfl⟩, grp_mul_one,
      S.ιP_mul, grp_hom_inv S.grpP S.grpI S.ιP S.ιP_mul]
  · intro i j ⟨m0, hm0fix, hm0eq⟩
    dsimp only [ra] at hm0eq
    have hp_eq : S.πP (S.grpM.mul (rm i) (S.grpM.inv (rm j))) = S.πP m0 := by
      apply S.ιP_inj
      rw [S.πP_mul, grp_hom_inv S.grpM S.grpP S.πP S.πP_mul,
        S.ιP_mul, grp_hom_inv S.grpP S.grpI S.ιP S.ιP_mul]
      exact hm0eq
    have hker : S.πP (S.grpM.mul (S.grpM.mul (rm i) (S.grpM.inv (rm j))) (S.grpM.inv m0)) = S.grpP.one := by
      rw [S.πP_mul, grp_hom_inv S.grpM S.grpP S.πP S.πP_mul, hp_eq, S.grpP.mul_inv]
    rcases (S.exact_EM _).mp hker with ⟨v, hv⟩
    apply hruDisj i j
    refine ⟨S.grpE.inv v, ?_⟩
    apply S.ιE_inj
    rw [S.ιE_mul, grp_hom_inv S.grpE S.grpM S.ιE S.ιE_mul,
      S.ιE_mul, grp_hom_inv S.grpE S.grpM S.ιE S.ιE_mul,
      grp_hom_inv S.grpE S.grpM S.ιE S.ιE_mul, S.ιE_eqv,
      grp_hom_inv S.grpE S.grpM S.ιE S.ιE_mul, inv_act_inv, grp_inv_inv]
    rw [← hrm i, ← hrm j, hv]
    rw [S.σM.act_mul, S.σM.act_mul, inv_act_inv, inv_act_inv, hm0fix]
    rw [grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_inv, grp_inv_inv]
    -- Both sides equal σ(rm i) * (rm i)⁻¹ * (σ(rm j))⁻¹ * rm j
    calc S.grpM.mul (S.grpM.mul (S.σM.act (rm i)) (S.grpM.inv (rm i)))
                    (S.grpM.mul (S.grpM.inv (S.σM.act (rm j))) (rm j))
      _ = S.grpM.mul
            (S.grpM.mul (S.grpM.inv (rm i)) (rm j))
            (S.grpM.mul (S.σM.act (rm i)) (S.grpM.inv (S.σM.act (rm j)))) := by
          rw [S.grpM.mul_comm (S.grpM.mul (S.σM.act (rm i)) (S.grpM.inv (rm i))),
            S.grpM.mul_assoc, ← S.grpM.mul_assoc (rm j),
            S.grpM.mul_comm (rm j) (S.σM.act (rm i)),
            S.grpM.mul_assoc (S.σM.act (rm i)),
            ← S.grpM.mul_assoc (S.grpM.inv (S.σM.act (rm j))),
            S.grpM.mul_comm (S.grpM.inv (S.σM.act (rm j))) (S.σM.act (rm i)),
            S.grpM.mul_comm (S.grpM.mul (S.σM.act (rm i)) _),
            S.grpM.mul_comm (rm j) (S.grpM.inv (rm i))]
      _ = S.grpM.mul
            (S.grpM.mul (S.grpM.mul (S.grpM.inv (rm i)) (rm j)) m0)
            (S.grpM.mul (S.grpM.mul (S.σM.act (rm i)) (S.grpM.inv (S.σM.act (rm j)))) (S.grpM.inv m0)) := by
          rw [grp_mul4 S.grpM (S.grpM.mul (S.grpM.inv (rm i)) (rm j)) m0
                (S.grpM.mul (S.σM.act (rm i)) (S.grpM.inv (S.σM.act (rm j)))) (S.grpM.inv m0),
            S.grpM.mul_inv, grp_mul_one]

private theorem connecting2_index {E M P I : Type} {hL : Nat}
    (S : QuadraticIdealSystem E M P I hL) {k : Nat}
    (hk : HasIndex S.grpE (isUnitFieldNorm S) (isNorm S.grpE S.σE) k) :
    HasIndex S.grpC (isFixed S.σC) (isAmbClass S) k := by
  rcases hk with ⟨ru, hruUN, hruCov, hruDisj⟩
  have hlift : ∀ i : Fin k, ∃ (m : M) (a : I),
      S.ιE (ru i) = S.grpM.mul m (S.σM.act m) ∧
      S.grpI.mul (S.σI.act a) (S.grpI.inv a) = S.ιP (S.πP m) := by
    intro i
    rcases (hruUN i).2 with ⟨m, hm⟩
    have hcI : isCocycle S.grpI S.σI (S.ιP (S.πP m)) := by
      unfold isCocycle
      rw [← S.ιP_eqv, ← S.πP_eqv, ← S.ιP_mul, ← S.πP_mul, ← hm,
        (S.exact_EM _).mpr ⟨ru i, rfl⟩, grp_hom_one S.grpP S.grpI S.ιP S.ιP_mul]
    rcases S.h1I _ hcI with ⟨b, hb⟩
    refine ⟨m, S.grpI.inv b, hm, ?_⟩
    rw [inv_act_inv, grp_inv_inv, S.grpI.mul_comm, ← hb]
  let rm : Fin k → M := fun i => Classical.choose (hlift i)
  let ra : Fin k → I := fun i => Classical.choose (Classical.choose_spec (hlift i))
  have hrm : ∀ i, S.ιE (ru i) = S.grpM.mul (rm i) (S.σM.act (rm i)) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hlift i))).1
  have hra : ∀ i, S.grpI.mul (S.σI.act (ra i)) (S.grpI.inv (ra i)) = S.ιP (S.πP (rm i)) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hlift i))).2
  let rc : Fin k → Fin hL := fun i => S.πC (ra i)
  refine ⟨rc, ?_, ?_, ?_⟩
  · intro i
    unfold isFixed
    dsimp only [rc]
    apply (grp_mul_inv_eq_one_iff S.grpC _ _).mp
    rw [← S.πC_eqv, ← grp_hom_inv S.grpI S.grpC S.πC S.πC_mul, ← S.πC_mul, hra i]
    exact (S.exact_PI _).mpr ⟨S.πP (rm i), rfl⟩
  · intro c hc
    rcases S.πC_surj c with ⟨a, rfl⟩
    have hker : S.πC (S.grpI.mul (S.σI.act a) (S.grpI.inv a)) = S.grpC.one := by
      rw [S.πC_mul, S.πC_eqv, grp_hom_inv S.grpI S.grpC S.πC S.πC_mul, hc, S.grpC.mul_inv]
    rcases (S.exact_PI _).mp hker with ⟨p, hp⟩
    rcases S.πP_surj p with ⟨m, rfl⟩
    have hkerM : S.πP (S.grpM.mul m (S.σM.act m)) = S.grpP.one := by
      apply S.ιP_inj
      rw [S.πP_mul, S.πP_eqv, S.ιP_mul, S.ιP_eqv, hp,
        grp_hom_one S.grpP S.grpI S.ιP S.ιP_mul]
      rw [S.σI.act_mul, S.σI.act_invol, inv_act_inv]
      rw [S.grpI.mul_comm a (S.grpI.inv (S.σI.act a)), grp_mul4, S.grpI.mul_inv, grp_inv_mul, S.grpI.one_mul]
    rcases (S.exact_EM _).mp hkerM with ⟨u, hu⟩
    have huUN : isUnitFieldNorm S u := by
      refine ⟨?_, m, hu⟩
      apply S.ιE_inj
      rw [S.ιE_eqv, hu, S.σM.act_mul, S.σM.act_invol, S.grpM.mul_comm]
    rcases hruCov u huUN with ⟨i, v, hv⟩
    let m1 := S.grpM.mul (S.grpM.mul m (S.grpM.inv (rm i))) (S.grpM.inv (S.ιE v))
    have hm1c : isCocycle S.grpM S.σM m1 := by
      unfold isCocycle
      dsimp only [m1]
      rw [S.σM.act_mul, S.σM.act_mul, inv_act_inv, inv_act_inv, ← S.ιE_eqv]
      have hre :
          S.grpM.mul
            (S.grpM.mul (S.grpM.mul m (S.grpM.inv (rm i))) (S.grpM.inv (S.ιE v)))
            (S.grpM.mul (S.grpM.mul (S.σM.act m) (S.grpM.inv (S.σM.act (rm i)))) (S.grpM.inv (S.ιE (S.σE.act v)))) =
          S.grpM.mul
            (S.grpM.mul (S.grpM.mul m (S.σM.act m)) (S.grpM.inv (S.grpM.mul (rm i) (S.σM.act (rm i)))))
            (S.grpM.inv (S.grpM.mul (S.ιE v) (S.ιE (S.σE.act v)))) := by
        rw [grp_inv_mul_eq, grp_inv_mul_eq]
        have rearrange : ∀ a1 a2 a3 b1 b2 b3 : M,
            S.grpM.mul (S.grpM.mul (S.grpM.mul a1 a2) a3) (S.grpM.mul (S.grpM.mul b1 b2) b3) =
            S.grpM.mul (S.grpM.mul (S.grpM.mul a1 b1) (S.grpM.mul a2 b2)) (S.grpM.mul a3 b3) := by
          intro a1 a2 a3 b1 b2 b3
          rw [S.grpM.mul_assoc (S.grpM.mul a1 a2) a3,
            ← S.grpM.mul_assoc a3 (S.grpM.mul b1 b2),
            S.grpM.mul_comm a3 (S.grpM.mul b1 b2),
            S.grpM.mul_assoc (S.grpM.mul b1 b2) a3,
            ← S.grpM.mul_assoc (S.grpM.mul a1 a2) (S.grpM.mul b1 b2)]
          congr 1
          rw [S.grpM.mul_assoc a1 a2, ← S.grpM.mul_assoc a2 b1,
            S.grpM.mul_comm a2 b1, S.grpM.mul_assoc b1 a2, ← S.grpM.mul_assoc a1 b1]
        exact rearrange _ _ _ _ _ _
      rw [hre, ← hu, ← hrm i,
        ← grp_hom_inv S.grpE S.grpM S.ιE S.ιE_mul, ← S.ιE_mul,
        ← S.ιE_mul, ← hv, S.grpM.mul_inv]
    rcases S.h90 m1 hm1c with ⟨y, hy⟩
    let a0 := S.grpI.mul (S.grpI.mul a (S.grpI.inv (ra i))) (S.ιP (S.πP y))
    have ha0fix : isFixed S.σI a0 := by
      unfold isFixed
      apply (grp_mul_inv_eq_one_iff S.grpI _ _).mp
      dsimp only [a0]
      rw [S.σI.act_mul, S.σI.act_mul, inv_act_inv, ← S.ιP_eqv, ← S.πP_eqv,
        grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_inv]
      have rearrange : ∀ a1 a2 a3 b1 b2 b3 : I,
          S.grpI.mul (S.grpI.mul (S.grpI.mul a1 a2) a3) (S.grpI.mul (S.grpI.mul b1 b2) b3) =
          S.grpI.mul (S.grpI.mul (S.grpI.mul a1 b1) (S.grpI.mul a2 b2)) (S.grpI.mul a3 b3) := by
        intro a1 a2 a3 b1 b2 b3
        rw [S.grpI.mul_assoc (S.grpI.mul a1 a2) a3,
          ← S.grpI.mul_assoc a3 (S.grpI.mul b1 b2),
          S.grpI.mul_comm a3 (S.grpI.mul b1 b2),
          S.grpI.mul_assoc (S.grpI.mul b1 b2) a3,
          ← S.grpI.mul_assoc (S.grpI.mul a1 a2) (S.grpI.mul b1 b2)]
        congr 1
        rw [S.grpI.mul_assoc a1 a2, ← S.grpI.mul_assoc a2 b1,
          S.grpI.mul_comm a2 b1, S.grpI.mul_assoc b1 a2, ← S.grpI.mul_assoc a1 b1]
      rw [rearrange, ← hp]
      have hrai : S.grpI.mul (S.grpI.inv (S.σI.act (ra i))) (ra i) = S.grpI.inv (S.ιP (S.πP (rm i))) := by
        rw [← hra i, grp_inv_mul_eq, grp_inv_inv]
      rw [hrai]
      have hy' : S.grpI.mul (S.ιP (S.πP (S.σM.act y))) (S.grpI.inv (S.ιP (S.πP y))) =
          S.grpI.inv (S.ιP (S.πP m1)) := by
        rw [← grp_hom_inv S.grpP S.grpI S.ιP S.ιP_mul, ← grp_hom_inv S.grpM S.grpP S.πP S.πP_mul,
          ← S.ιP_mul, ← S.πP_mul, ← grp_hom_inv S.grpP S.grpI S.ιP S.ιP_mul,
          ← grp_hom_inv S.grpM S.grpP S.πP S.πP_mul]
        congr 2
        rw [hy, grp_inv_mul_eq, grp_inv_inv, S.grpM.mul_comm]
      rw [hy']
      have hm1p : S.ιP (S.πP m1) = S.grpI.mul (S.ιP (S.πP m)) (S.grpI.inv (S.ιP (S.πP (rm i)))) := by
        dsimp only [m1]
        rw [S.πP_mul, S.πP_mul, grp_hom_inv S.grpM S.grpP S.πP S.πP_mul,
          grp_hom_inv S.grpM S.grpP S.πP S.πP_mul,
          (S.exact_EM _).mpr ⟨v, rfl⟩, grp_inv_one, grp_mul_one,
          S.ιP_mul, grp_hom_inv S.grpP S.grpI S.ιP S.ιP_mul]
      rw [hm1p, S.grpI.mul_inv]
    refine ⟨i, ?_, a0, ha0fix, ?_⟩
    · unfold isFixed
      dsimp only [rc]
      rw [S.σC.act_mul, inv_act_inv, hc]
      have hci : S.σC.act (S.πC (ra i)) = S.πC (ra i) := by
        apply (grp_mul_inv_eq_one_iff S.grpC _ _).mp
        rw [← S.πC_eqv, ← grp_hom_inv S.grpI S.grpC S.πC S.πC_mul, ← S.πC_mul, hra i]
        exact (S.exact_PI _).mpr ⟨S.πP (rm i), rfl⟩
      rw [hci]
    · dsimp only [a0, rc]
      rw [S.πC_mul, S.πC_mul, grp_hom_inv S.grpI S.grpC S.πC S.πC_mul,
        (S.exact_PI _).mpr ⟨S.πP y, rfl⟩, grp_mul_one]
  · intro i j ⟨_, a0, ha0fix, ha0eq⟩
    dsimp only [rc] at ha0eq
    have hker : S.πC (S.grpI.mul (S.grpI.mul (ra i) (S.grpI.inv (ra j))) (S.grpI.inv a0)) = S.grpC.one := by
      rw [S.πC_mul, S.πC_mul, grp_hom_inv S.grpI S.grpC S.πC S.πC_mul,
        grp_hom_inv S.grpI S.grpC S.πC S.πC_mul, ha0eq, S.grpC.mul_inv]
    rcases (S.exact_PI _).mp hker with ⟨p, hp⟩
    rcases S.πP_surj p with ⟨y, rfl⟩
    have hpy : S.πP (S.grpM.mul (S.grpM.mul (rm i) (S.grpM.inv (rm j)))
                                (S.grpM.inv (S.grpM.mul (S.σM.act y) (S.grpM.inv y)))) = S.grpP.one := by
      apply S.ιP_inj
      rw [grp_hom_one S.grpP S.grpI S.ιP S.ιP_mul]
      rw [S.πP_mul, S.πP_mul, grp_hom_inv S.grpM S.grpP S.πP S.πP_mul,
        grp_hom_inv S.grpM S.grpP S.πP S.πP_mul,
        S.πP_mul, S.πP_eqv, grp_hom_inv S.grpM S.grpP S.πP S.πP_mul,
        S.ιP_mul, S.ιP_mul, grp_hom_inv S.grpP S.grpI S.ιP S.ιP_mul,
        grp_hom_inv S.grpP S.grpI S.ιP S.ιP_mul,
        S.ιP_mul, S.ιP_eqv, grp_hom_inv S.grpP S.grpI S.ιP S.ιP_mul]
      rw [← hra i, ← hra j, hp]
      rw [S.σI.act_mul, S.σI.act_mul, inv_act_inv, inv_act_inv, ha0fix]
      rw [grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_mul_eq,
        grp_inv_inv, grp_inv_inv, grp_inv_inv]
      -- Simplify: (σ(ra i)*(ra i)⁻¹) * (σ(ra j)⁻¹*ra j) * ((σ(ra i)⁻¹*σ(ra j)*a0) * (ra i*(ra j)⁻¹*a0⁻¹)) = 1
      have hcancel : ∀ x1 x2 x3 y1 y2 y3 : I,
          S.grpI.mul
            (S.grpI.mul (S.grpI.mul x1 (S.grpI.inv y1)) (S.grpI.mul (S.grpI.inv x2) y2))
            (S.grpI.mul (S.grpI.mul (S.grpI.mul (S.grpI.inv x1) x2) x3)
                        (S.grpI.mul (S.grpI.mul y1 (S.grpI.inv y2)) (S.grpI.inv x3))) =
          S.grpI.one := by
        intro x1 x2 x3 y1 y2 y3
        have hA : S.grpI.mul (S.grpI.mul (S.grpI.mul (S.grpI.inv x1) x2) x3)
                             (S.grpI.mul (S.grpI.mul y1 (S.grpI.inv y2)) (S.grpI.inv x3)) =
            S.grpI.mul (S.grpI.mul (S.grpI.inv x1) x2) (S.grpI.mul y1 (S.grpI.inv y2)) := by
          rw [S.grpI.mul_assoc (S.grpI.mul (S.grpI.inv x1) x2) x3,
            ← S.grpI.mul_assoc x3 (S.grpI.mul y1 (S.grpI.inv y2)),
            S.grpI.mul_comm x3 (S.grpI.mul y1 (S.grpI.inv y2)),
            S.grpI.mul_assoc (S.grpI.mul y1 (S.grpI.inv y2)) x3,
            S.grpI.mul_inv, grp_mul_one]
        rw [hA]
        have hB : S.grpI.mul (S.grpI.mul (S.grpI.inv x1) x2) (S.grpI.mul y1 (S.grpI.inv y2)) =
            S.grpI.inv (S.grpI.mul (S.grpI.mul x1 (S.grpI.inv y1)) (S.grpI.mul (S.grpI.inv x2) y2)) := by
          rw [grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_inv, grp_inv_inv]
          rw [S.grpI.mul_assoc (S.grpI.inv x1) x2,
            ← S.grpI.mul_assoc x2 y1, S.grpI.mul_comm x2 y1,
            S.grpI.mul_assoc y1 x2, ← S.grpI.mul_assoc (S.grpI.inv x1) y1]
        rw [hB, S.grpI.mul_inv]
      rw [grp_inv_mul_eq, grp_inv_inv]
      exact hcancel (S.σI.act (ra i)) (S.σI.act (ra j)) a0 (ra i) (ra j) a0
    rcases (S.exact_EM _).mp hpy with ⟨v, hv⟩
    apply hruDisj i j
    refine ⟨v, ?_⟩
    apply S.ιE_inj
    rw [S.ιE_mul, grp_hom_inv S.grpE S.grpM S.ιE S.ιE_mul,
      S.ιE_mul, S.ιE_eqv, hrm i, hrm j, hv]
    rw [S.σM.act_mul, S.σM.act_mul, inv_act_inv, inv_act_inv,
      S.σM.act_mul, S.σM.act_invol, inv_act_inv]
    rw [grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_mul_eq, grp_inv_inv, grp_inv_inv]
    have hnorm_eq : ∀ a1 a2 b1 b2 c1 c2 : M,
        S.grpM.mul (S.grpM.mul a1 b1) (S.grpM.mul (S.grpM.inv a2) (S.grpM.inv b2)) =
        S.grpM.mul
          (S.grpM.mul (S.grpM.mul a1 (S.grpM.inv a2)) (S.grpM.mul (S.grpM.inv c1) c2))
          (S.grpM.mul (S.grpM.mul b1 (S.grpM.inv b2)) (S.grpM.mul (S.grpM.inv c2) c1)) := by
      intro a1 a2 b1 b2 c1 c2
      have hc : S.grpM.mul (S.grpM.mul (S.grpM.inv c1) c2) (S.grpM.mul (S.grpM.inv c2) c1) = S.grpM.one := by
        rw [S.grpM.mul_assoc, ← S.grpM.mul_assoc c2, S.grpM.mul_inv, S.grpM.one_mul, grp_inv_mul]
      have rearrange : ∀ p1 q1 p2 q2 : M,
          S.grpM.mul (S.grpM.mul p1 q1) (S.grpM.mul p2 q2) =
          S.grpM.mul (S.grpM.mul p1 p2) (S.grpM.mul q1 q2) := by
        intro p1 q1 p2 q2
        rw [S.grpM.mul_assoc p1 q1, ← S.grpM.mul_assoc q1 p2,
          S.grpM.mul_comm q1 p2, S.grpM.mul_assoc p2 q1, ← S.grpM.mul_assoc p1 p2]
      rw [rearrange (S.grpM.mul a1 (S.grpM.inv a2)) _ (S.grpM.mul b1 (S.grpM.inv b2)) _,
        hc, grp_mul_one, rearrange a1 (S.grpM.inv a2) b1 (S.grpM.inv b2)]
    exact hnorm_eq (rm i) (rm j) (S.σM.act (rm i)) (S.σM.act (rm j)) (S.σM.act y) y

private theorem ambClass_index_from_I {E M P I : Type} {hL : Nat}
    (S : QuadraticIdealSystem E M P I hL) {aCnt : Nat}
    (ha : HasIndex S.grpC (isAmbClass S) (fun x => x = S.grpC.one) aCnt) :
    HasIndex S.grpI (isFixed S.σI) (isFixedPrincI S) aCnt := by
  rcases ha with ⟨rc, hrcAmb, hrcCov, hrcDisj⟩
  let ra : Fin aCnt → I := fun i => Classical.choose (hrcAmb i).2
  have hra_fix : ∀ i, isFixed S.σI (ra i) := fun i => (Classical.choose_spec (hrcAmb i).2).1
  have hra_pi : ∀ i, S.πC (ra i) = rc i := fun i => (Classical.choose_spec (hrcAmb i).2).2
  refine ⟨ra, hra_fix, ?_, ?_⟩
  · intro a hafix
    have hcAmb : isAmbClass S (S.πC a) := by
      refine ⟨?_, a, hafix, rfl⟩
      unfold isFixed; rw [← S.πC_eqv, hafix]
    rcases hrcCov (S.πC a) hcAmb with ⟨i, hi⟩
    have hker : S.πC (S.grpI.mul a (S.grpI.inv (ra i))) = S.grpC.one := by
      rw [S.πC_mul, grp_hom_inv S.grpI S.grpC S.πC S.πC_mul, hra_pi i]; exact hi
    rcases (S.exact_PI _).mp hker with ⟨p, hp⟩
    refine ⟨i, p, ?_, hp.symm⟩
    apply S.ιP_inj
    rw [S.ιP_eqv, hp, S.σI.act_mul, inv_act_inv, hafix, hra_fix i]
  · intro i j ⟨p, _, hp⟩
    apply hrcDisj i j
    rw [← hra_pi i, ← hra_pi j, ← grp_hom_inv S.grpI S.grpC S.πC S.πC_mul, ← S.πC_mul, hp]
    exact (S.exact_PI _).mpr ⟨p, rfl⟩

private theorem dvd_two_pow_even {d m : Nat} (hd : d ∣ 2 ^ m) (hge : 2 ≤ d) : d % 2 = 0 := by
  induction m generalizing d with
  | zero =>
    rcases hd with ⟨q, hq⟩
    simp only [Nat.pow_zero] at hq
    cases q with
    | zero => simp at hq
    | succ q' =>
      have h1 : d ≤ d * (q' + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos q')
      omega
  | succ m ih =>
    by_cases he : d % 2 = 0
    · exact he
    · rcases hd with ⟨q, hq⟩
      have hodd : d % 2 = 1 := by omega
      have hqeven : q % 2 = 0 := by
        have hpow : (2 ^ (m + 1)) % 2 = 0 := by rw [Nat.pow_succ]; omega
        rw [hq] at hpow
        have hmul := Nat.mul_mod d q 2
        rw [hodd, Nat.one_mul] at hmul
        omega
      rcases Nat.dvd_of_mod_eq_zero hqeven with ⟨q', rfl⟩
      have hd' : d ∣ 2 ^ m := ⟨q', by
        rw [Nat.pow_succ] at hq
        have h1 : d * (2 * q') = d * q' * 2 := by rw [Nat.mul_comm 2 q', Nat.mul_assoc]
        omega⟩
      exact ih hd' hge

private theorem part3_chevalley_conner_hurrelbrink :
    ∀ (E M P I : Type) (hL : Nat) (S : QuadraticIdealSystem E M P I hL)
       (h1 r k : Nat),
      HasIndex S.grpE (isCocycle S.grpE S.σE) (isCoboundary S.grpE S.σE) h1 →
      HasIndex S.grpI (isFixed S.σI) (isBasePrincipal S) r →
      HasIndex S.grpE (isUnitFieldNorm S) (isNorm S.grpE S.σE) k →
      fixedCount S.σC * h1 = r * k ∧
      (∀ (n tFin sIdx : Nat),
        0 < h1 →
        r = 2 ^ tFin →
        HasIndex S.grpE (isFixed S.σE) (isNorm S.grpE S.σE) (2 ^ (n - 1) * h1) →
        HasIndex S.grpE (isFixed S.σE) (isUnitFieldNorm S) sIdx →
        HasIndex S.grpE (isFixed S.σE) (isFixedSquare S.grpE S.σE) (2 ^ n) →
        1 ≤ n →
        fixedCount S.σC * sIdx = 2 ^ (tFin + n - 1) ∧
        (2 ≤ tFin → hL % 2 = 0) ∧
        (tFin = 1 → (hL % 2 = 0 ↔ ∃ u : E, isUnitFieldNorm S u ∧ ¬ isFixedSquare S.grpE S.σE u)) ∧
        (n = 2 → 1 ≤ tFin →
          (∀ u : E, isUnitFieldNorm S u ↔ isFixedSquare S.grpE S.σE u) →
          (hL % 2 = 0 ↔ 2 ≤ tFin))) := by
  intro E M P I hL S h1 r k hh1 hr hk
  -- Subgroup closure helpers
  have hFixI_mul : ∀ u v, isFixed S.σI u → isFixed S.σI v → isFixed S.σI (S.grpI.mul u v) :=
    fun u v hu hv => by unfold isFixed; rw [S.σI.act_mul, hu, hv]
  have hFPI_sub : ∀ u, isFixedPrincI S u → isFixed S.σI u := by
    rintro u ⟨p, hp, rfl⟩; unfold isFixed; rw [← S.ιP_eqv, hp]
  have hFPI_mul : ∀ u v, isFixedPrincI S u → isFixedPrincI S v → isFixedPrincI S (S.grpI.mul u v) := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    refine ⟨S.grpP.mul p q, ?_, (S.ιP_mul p q).symm⟩
    unfold isFixed; rw [S.σP.act_mul, hp, hq]
  have hFPI_inv : ∀ u, isFixedPrincI S u → isFixedPrincI S (S.grpI.inv u) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨S.grpP.inv p, ?_, (grp_hom_inv S.grpP S.grpI S.ιP S.ιP_mul p).symm⟩
    unfold isFixed; rw [inv_act_inv, hp]
  have hBP_sub : ∀ u, isBasePrincipal S u → isFixedPrincI S u := by
    rintro _ ⟨m, hm, rfl⟩
    refine ⟨S.πP m, ?_, rfl⟩
    unfold isFixed; rw [← S.πP_eqv, hm]
  have hBP_mul : ∀ u v, isBasePrincipal S u → isBasePrincipal S v → isBasePrincipal S (S.grpI.mul u v) := by
    rintro _ _ ⟨m1, hm1, rfl⟩ ⟨m2, hm2, rfl⟩
    refine ⟨S.grpM.mul m1 m2, ?_, ?_⟩
    · unfold isFixed; rw [S.σM.act_mul, hm1, hm2]
    · rw [S.πP_mul, S.ιP_mul]
  -- Index of C_amb in C^G and {1} in C_amb
  classical
  let aCnt := countBool hL (fun c => decide (isAmbClass S c))
  have haC : HasIndex S.grpC (isAmbClass S) (fun x => x = S.grpC.one) aCnt :=
    hasIndex_of_fin_pred S.grpC (isAmbClass S)
  have hI_FPI : HasIndex S.grpI (isFixed S.σI) (isFixedPrincI S) aCnt :=
    ambClass_index_from_I S haC
  have hFPI_BP : HasIndex S.grpI (isFixedPrincI S) (isBasePrincipal S) h1 :=
    connecting1_index S hh1
  have hr_eq : r = aCnt * h1 :=
    hasIndex_unique hBP_mul hr
      (hasIndex_tower hFixI_mul hFPI_sub hFPI_mul hFPI_inv hBP_sub hI_FPI hFPI_BP)
  have hCG_Amb : HasIndex S.grpC (isFixed S.σC) (isAmbClass S) k :=
    connecting2_index S hk
  have hFixC_mul : ∀ u v, isFixed S.σC u → isFixed S.σC v → isFixed S.σC (S.grpC.mul u v) :=
    fun u v hu hv => by unfold isFixed; rw [S.σC.act_mul, hu, hv]
  have hAmb_sub : ∀ u, isAmbClass S u → isFixed S.σC u := fun _ h => h.1
  have hAmb_mul : ∀ u v, isAmbClass S u → isAmbClass S v → isAmbClass S (S.grpC.mul u v) := by
    rintro _ _ ⟨hu, a, ha, rfl⟩ ⟨hv, b, hb, rfl⟩
    exact ⟨hFixC_mul _ _ hu hv, S.grpI.mul a b, hFixI_mul a b ha hb, S.πC_mul a b⟩
  have hAmb_inv : ∀ u, isAmbClass S u → isAmbClass S (S.grpC.inv u) := by
    rintro _ ⟨hu, a, ha, rfl⟩
    refine ⟨by unfold isFixed; rw [inv_act_inv, hu], S.grpI.inv a,
      by unfold isFixed; rw [inv_act_inv, ha], grp_hom_inv S.grpI S.grpC S.πC S.πC_mul a⟩
  have hOne_sub : ∀ u, u = S.grpC.one → isAmbClass S u := by
    rintro _ rfl
    exact ⟨inv_act_one S.σC, S.grpI.one, inv_act_one S.σI, grp_hom_one S.grpI S.grpC S.πC S.πC_mul⟩
  have hOne_mul : ∀ u v, u = S.grpC.one → v = S.grpC.one → S.grpC.mul u v = S.grpC.one := by
    rintro _ _ rfl rfl; exact S.grpC.one_mul _
  have hfixC_eq : fixedCount S.σC = k * aCnt :=
    hasIndex_unique hOne_mul (hasIndex_fixedCount S.grpC S.σC)
      (hasIndex_tower hFixC_mul hAmb_sub hAmb_mul hAmb_inv hOne_sub hCG_Amb haC)
  have hChev : fixedCount S.σC * h1 = r * k := by
    rw [hfixC_eq, hr_eq]
    rw [Nat.mul_comm k aCnt, Nat.mul_assoc aCnt k h1, Nat.mul_comm k h1, ← Nat.mul_assoc]
  refine ⟨hChev, ?_⟩
  intro n tFin sIdx hh1pos hrpow hHerbrand hsIdx hSq hn1
  -- Tower on N(E) ⊆ E^G ∩ N(M) ⊆ E^G
  have hFixE_mul : ∀ u v, isFixed S.σE u → isFixed S.σE v → isFixed S.σE (S.grpE.mul u v) :=
    fun u v hu hv => by unfold isFixed; rw [S.σE.act_mul, hu, hv]
  have hUFN_sub : ∀ u, isUnitFieldNorm S u → isFixed S.σE u := fun _ h => h.1
  have hUFN_mul : ∀ u v, isUnitFieldNorm S u → isUnitFieldNorm S v → isUnitFieldNorm S (S.grpE.mul u v) := by
    rintro u v ⟨hu, m1, hm1⟩ ⟨hv, m2, hm2⟩
    refine ⟨hFixE_mul u v hu hv, S.grpM.mul m1 m2, ?_⟩
    rw [S.ιE_mul, hm1, hm2, S.σM.act_mul]
    rw [S.grpM.mul_assoc m1 (S.σM.act m1), ← S.grpM.mul_assoc (S.σM.act m1) m2,
      S.grpM.mul_comm (S.σM.act m1) m2, S.grpM.mul_assoc m2 (S.σM.act m1), ← S.grpM.mul_assoc m1 m2]
  have hUFN_inv : ∀ u, isUnitFieldNorm S u → isUnitFieldNorm S (S.grpE.inv u) := by
    rintro u ⟨hu, m, hm⟩
    refine ⟨by unfold isFixed; rw [inv_act_inv, hu], S.grpM.inv m, ?_⟩
    rw [grp_hom_inv S.grpE S.grpM S.ιE S.ιE_mul, hm, grp_inv_mul_eq, inv_act_inv]
  have hNorm_sub : ∀ u, isNorm S.grpE S.σE u → isUnitFieldNorm S u := by
    rintro u ⟨v, rfl⟩
    refine ⟨?_, S.ιE v, ?_⟩
    · unfold isFixed; rw [S.σE.act_mul, S.σE.act_invol, S.grpE.mul_comm]
    · rw [S.ιE_mul, S.ιE_eqv]
  have hNorm_mul : ∀ u v, isNorm S.grpE S.σE u → isNorm S.grpE S.σE v →
      isNorm S.grpE S.σE (S.grpE.mul u v) := by
    rintro _ _ ⟨v1, rfl⟩ ⟨v2, rfl⟩
    refine ⟨S.grpE.mul v1 v2, ?_⟩
    rw [S.σE.act_mul]
    rw [S.grpE.mul_assoc v1 (S.σE.act v1), ← S.grpE.mul_assoc (S.σE.act v1) v2,
      S.grpE.mul_comm (S.σE.act v1) v2, S.grpE.mul_assoc v2 (S.σE.act v1), ← S.grpE.mul_assoc v1 v2]
  have hHer_eq : 2 ^ (n - 1) * h1 = sIdx * k :=
    hasIndex_unique hNorm_mul hHerbrand
      (hasIndex_tower hFixE_mul hUFN_sub hUFN_mul hUFN_inv hNorm_sub hsIdx hk)
  have hMaster : fixedCount S.σC * sIdx = 2 ^ (tFin + n - 1) := by
    have hmul : fixedCount S.σC * sIdx * h1 = 2 ^ (tFin + n - 1) * h1 := by
      calc fixedCount S.σC * sIdx * h1
        _ = (fixedCount S.σC * h1) * sIdx := by
            rw [Nat.mul_assoc, Nat.mul_comm sIdx h1, ← Nat.mul_assoc]
        _ = (2 ^ tFin * k) * sIdx := by rw [hChev, hrpow]
        _ = 2 ^ tFin * (sIdx * k) := by rw [Nat.mul_assoc, Nat.mul_comm k sIdx]
        _ = 2 ^ tFin * (2 ^ (n - 1) * h1) := by rw [← hHer_eq]
        _ = (2 ^ tFin * 2 ^ (n - 1)) * h1 := by rw [Nat.mul_assoc]
        _ = 2 ^ (tFin + (n - 1)) * h1 := by rw [Nat.pow_add]
        _ = 2 ^ (tFin + n - 1) * h1 := by congr 2; omega
    exact Nat.eq_of_mul_eq_mul_right hh1pos hmul
  -- Squares are contained in E^G ∩ N(M)
  have hSq_sub_UFN : ∀ u, isFixedSquare S.grpE S.σE u → isUnitFieldNorm S u := by
    rintro u ⟨v, hv, rfl⟩
    refine ⟨hFixE_mul v v hv hv, S.ιE v, ?_⟩
    rw [S.ιE_mul, ← S.ιE_eqv, hv]
  -- Compare sIdx and 2^n via injection Fin sIdx → Fin (2^n)
  rcases hsIdx with ⟨rs, hrsF, hrsCov, hrsDisj⟩
  rcases hSq with ⟨rq, hrqF, hrqCov, hrqDisj⟩
  have hmap_ex : ∀ i : Fin sIdx, ∃ j : Fin (2 ^ n), isFixedSquare S.grpE S.σE (S.grpE.mul (rs i) (S.grpE.inv (rq j))) :=
    fun i => hrqCov (rs i) (hrsF i)
  let φ : Fin sIdx → Fin (2 ^ n) := fun i => Classical.choose (hmap_ex i)
  have hφ_spec : ∀ i, isFixedSquare S.grpE S.σE (S.grpE.mul (rs i) (S.grpE.inv (rq (φ i)))) :=
    fun i => Classical.choose_spec (hmap_ex i)
  have hφ_inj : ∀ i1 i2, φ i1 = φ i2 → i1 = i2 := by
    intro i1 i2 heq
    have h1' := hSq_sub_UFN _ (hφ_spec i1)
    have h2' := hUFN_inv _ (hSq_sub_UFN _ (hφ_spec i2))
    rw [heq] at h1'
    have h3' := hUFN_mul _ _ h1' h2'
    rw [grp_inv_mul_eq, grp_inv_inv, S.grpE.mul_comm (S.grpE.inv (rs i2)) (rq (φ i2)),
      grp_mul_inv_trans] at h3'
    exact hrsDisj i1 i2 h3'
  have hsIdx_le : sIdx ≤ 2 ^ n := fin_inj_le φ hφ_inj
  have hsIdx_pos : 0 < sIdx := by
    rcases hrsCov S.grpE.one (inv_act_one S.σE) with ⟨i, _⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hsIdx_eq_iff : sIdx = 2 ^ n ↔ (∀ u : E, isUnitFieldNorm S u → isFixedSquare S.grpE S.σE u) := by
    constructor
    · intro heq u hu
      -- Every rq j is in the image of φ
      have hsurj : ∀ j : Fin (2 ^ n), ∃ i : Fin sIdx, φ i = j := by
        subst heq
        exact fin_inj_surj_of_eq φ hφ_inj
      rcases hrqCov u hu.1 with ⟨j, hjSq⟩
      rcases hsurj j with ⟨i, hij⟩
      rcases hrsCov S.grpE.one (inv_act_one S.σE) with ⟨i0, hi0⟩
      -- rs i0 ∈ E^G ∩ N(M), and u * (rq j)⁻¹ ∈ (E^G)² ⊆ E^G ∩ N(M),
      -- rs i * (rq j)⁻¹ ∈ (E^G)² ⊆ E^G ∩ N(M), so rs i ≡ u ≡ 1 ≡ rs i0 mod (E^G ∩ N(M))
      have hri_ufn : isUnitFieldNorm S (rs i) := by
        have hsqi : isUnitFieldNorm S (S.grpE.mul (rs i) (S.grpE.inv (rq j))) := by
          rw [← hij]; exact hSq_sub_UFN _ (hφ_spec i)
        have hq_ufn : isUnitFieldNorm S (rq j) := by
          have h1' := hUFN_mul _ _ hu (hUFN_inv _ (hSq_sub_UFN _ hjSq))
          rw [grp_inv_mul_eq, grp_inv_inv,
            S.grpE.mul_comm (S.grpE.inv u) (rq j),
            ← S.grpE.mul_assoc, S.grpE.mul_comm u (rq j),
            S.grpE.mul_assoc, S.grpE.mul_inv, grp_mul_one] at h1'
          exact h1'
        have h2' := hUFN_mul _ _ hsqi hq_ufn
        rw [S.grpE.mul_assoc, grp_inv_mul, grp_mul_one] at h2'
        exact h2'
      have hi_eq : i = i0 := by
        apply hrsDisj i i0
        have hi0' : isUnitFieldNorm S (S.grpE.inv (rs i0)) := by
          rw [S.grpE.one_mul] at hi0; exact hi0
        exact hUFN_mul _ _ hri_ufn hi0'
      -- Now u * (rs i)⁻¹ = (u * (rq j)⁻¹) * ((rs i) * (rq j)⁻¹)⁻¹ ∈ (E^G)²
      -- Wait: we also need rs i0 ∈ (E^G)²! Use 1 ∈ (E^G)²!
      rcases hrqCov S.grpE.one (inv_act_one S.σE) with ⟨j0, hj0⟩
      rcases hsurj j0 with ⟨i1, hij0⟩
      have hri1_ufn : isUnitFieldNorm S (rs i1) := by
        have hsq1 : isUnitFieldNorm S (S.grpE.mul (rs i1) (S.grpE.inv (rq j0))) := by
          rw [← hij0]; exact hSq_sub_UFN _ (hφ_spec i1)
        have hq0_ufn : isUnitFieldNorm S (rq j0) := by
          rw [S.grpE.one_mul] at hj0
          have hinv := hUFN_inv _ (hSq_sub_UFN _ hj0)
          rw [grp_inv_inv] at hinv; exact hinv
        have h2' := hUFN_mul _ _ hsq1 hq0_ufn
        rw [S.grpE.mul_assoc, grp_inv_mul, grp_mul_one] at h2'
        exact h2'
      have hi1_eq : i1 = i0 := by
        apply hrsDisj i1 i0
        rw [S.grpE.one_mul] at hi0
        exact hUFN_mul _ _ hri1_ufn hi0
      have hj_eq : j = j0 := by rw [← hij, ← hij0, hi_eq, hi1_eq]
      rw [hj_eq] at hjSq
      -- u * (rq j0)⁻¹ ∈ (E^G)² and (rq j0)⁻¹ ∈ (E^G)², so u ∈ (E^G)²!
      rw [S.grpE.one_mul] at hj0
      rcases hjSq with ⟨v1, hv1, hv1eq⟩
      rcases hj0 with ⟨v2, hv2, hv2eq⟩
      refine ⟨S.grpE.mul v1 (S.grpE.inv v2), hFixE_mul v1 _ hv1 (by unfold isFixed; rw [inv_act_inv, hv2]), ?_⟩
      have hu_eq : u = S.grpE.mul (S.grpE.mul u (S.grpE.inv (rq j0))) (S.grpE.inv (S.grpE.inv (rq j0))) := by
        rw [grp_inv_inv, S.grpE.mul_assoc, grp_inv_mul, grp_mul_one]
      rw [hu_eq, hv1eq, hv2eq, grp_inv_mul_eq]
      exact grp_mul4 S.grpE v1 v1 (S.grpE.inv v2) (S.grpE.inv v2)
    · intro hsub
      have hSq_mul : ∀ u v, isFixedSquare S.grpE S.σE u → isFixedSquare S.grpE S.σE v →
          isFixedSquare S.grpE S.σE (S.grpE.mul u v) := by
        rintro _ _ ⟨v1, hv1, rfl⟩ ⟨v2, hv2, rfl⟩
        refine ⟨S.grpE.mul v1 v2, hFixE_mul v1 v2 hv1 hv2, ?_⟩
        exact grp_mul4 S.grpE v1 v1 v2 v2
      have hsIdx_sq : HasIndex S.grpE (isFixed S.σE) (isFixedSquare S.grpE S.σE) sIdx := by
        refine ⟨rs, hrsF, ?_, ?_⟩
        · intro x hx
          rcases hrsCov x hx with ⟨i, hi⟩
          exact ⟨i, hsub _ hi⟩
        · intro i j hij
          exact hrsDisj i j (hSq_sub_UFN _ hij)
      exact hasIndex_unique hSq_mul hsIdx_sq ⟨rq, hrqF, hrqCov, hrqDisj⟩
  have hPar1 : hL % 2 = fixedCount S.σC % 2 := (part1_involution_parity hL S.grpC S.σC).1
  refine ⟨hMaster, ?_, ?_, ?_⟩
  · intro ht2
    have hpow_ge : 2 * 2 ^ n ≤ 2 ^ (tFin + n - 1) := by
      have hexp : n + 1 ≤ tFin + n - 1 := by omega
      calc 2 * 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 ^ (tFin + n - 1) := Nat.pow_le_pow_right (by omega) hexp
    have hge2 : 2 ≤ fixedCount S.σC := by
      have h1' : 2 * sIdx ≤ fixedCount S.σC * sIdx := by
        rw [hMaster]
        calc 2 * sIdx ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hsIdx_le
          _ ≤ 2 ^ (tFin + n - 1) := hpow_ge
      exact Nat.le_of_mul_le_mul_right h1' hsIdx_pos
    have hdvd : fixedCount S.σC ∣ 2 ^ (tFin + n - 1) := ⟨sIdx, hMaster.symm⟩
    rw [hPar1]
    exact dvd_two_pow_even hdvd hge2
  · intro ht1
    subst ht1
    have hM1 : fixedCount S.σC * sIdx = 2 ^ n := by
      have heq : 1 + n - 1 = n := by omega
      rw [heq] at hMaster; exact hMaster
    rw [hPar1]
    constructor
    · intro heven
      apply Classical.byContradiction; intro hnot
      have hsub : ∀ u : E, isUnitFieldNorm S u → isFixedSquare S.grpE S.σE u := by
        intro u hu
        apply Classical.byContradiction; intro hnsq
        exact hnot ⟨u, hu, hnsq⟩
      have hs_eq : sIdx = 2 ^ n := hsIdx_eq_iff.mpr hsub
      rw [hs_eq] at hM1
      have hpow_pos : 0 < 2 ^ n := Nat.pow_pos (by omega)
      have hfc1 : fixedCount S.σC = 1 :=
        Nat.eq_of_mul_eq_mul_right hpow_pos (by rw [hM1, Nat.one_mul])
      rw [hfc1] at heven; omega
    · rintro ⟨u, hu, hnsq⟩
      have hs_ne : sIdx ≠ 2 ^ n := fun heq => hnsq (hsIdx_eq_iff.mp heq u hu)
      have hs_lt : sIdx < 2 ^ n := by omega
      have hge2 : 2 ≤ fixedCount S.σC := by
        apply Classical.byContradiction; intro hlt
        have hle1 : fixedCount S.σC ≤ 1 := by omega
        have h1' : fixedCount S.σC * sIdx ≤ 1 * sIdx := Nat.mul_le_mul_right sIdx hle1
        rw [hM1, Nat.one_mul] at h1'
        omega
      exact dvd_two_pow_even ⟨sIdx, hM1.symm⟩ hge2
  · intro hn2 ht1 hiff
    subst hn2
    have hs4 : sIdx = 4 := by
      have h := hsIdx_eq_iff.mpr (fun u hu => (hiff u).mp hu)
      simpa using h
    rw [hs4] at hMaster
    have hfc_eq : fixedCount S.σC = 2 ^ (tFin - 1) := by
      have hexp : 2 ^ (tFin + 2 - 1) = 2 ^ (tFin - 1) * 4 := by
        have h1' : tFin + 2 - 1 = (tFin - 1) + 2 := by omega
        rw [h1', Nat.pow_add]
      rw [hexp] at hMaster
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 4) hMaster
    rw [hPar1, hfc_eq]
    constructor
    · intro heven
      apply Classical.byContradiction; intro hlt
      have ht_eq : tFin = 1 := by omega
      rw [ht_eq] at heven
      simp at heven
    · intro ht2
      have hexp : tFin - 1 = (tFin - 2) + 1 := by omega
      rw [hexp, Nat.pow_succ]
      omega

/-! ### Section 5: Part 4 — Explicit CM Unit Herbrand Quotient & Real Quadratic Fields -/

private theorem cmUnit_h1_eq_two (m r : Nat) (hm : 0 < m) :
    HasIndex (cmUnitGrp m r hm)
      (isCocycle (cmUnitGrp m r hm) (cmUnitInvolution m r hm))
      (isCoboundary (cmUnitGrp m r hm) (cmUnitInvolution m r hm)) 2 := by
  let reps : Fin 2 → CMUnitMod m r := fun i =>
    (⟨i.1, by omega⟩, fun _ => 0)
  refine ⟨reps, ?_, ?_, ?_⟩
  · intro i
    unfold isCocycle cmUnitGrp cmUnitInvolution
    apply Prod.ext
    · apply Fin.ext
      change (i.1 + (2 * m - i.1) % (2 * m)) % (2 * m) = 0
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_sub_of_le (by omega : i.1 ≤ 2 * m), Nat.mod_self]
    · funext _; dsimp only [reps]; simp
  · intro x hx
    unfold isCocycle cmUnitGrp cmUnitInvolution at hx
    have hv0 : ∀ j : Fin r, x.2 j = 0 := by
      intro j
      have h := congrFun (congrArg Prod.snd hx) j
      change x.2 j + x.2 j = 0 at h
      omega
    have hpar : x.1.1 % 2 = 0 ∨ x.1.1 % 2 = 1 := by omega
    rcases hpar with heven | hodd
    · refine ⟨⟨0, by omega⟩, (⟨x.1.1 / 2, by have := x.1.2; omega⟩, fun _ => 0), ?_⟩
      apply Prod.ext
      · apply Fin.ext
        change (x.1.1 + (2 * m - 0) % (2 * m)) % (2 * m) =
          (x.1.1 / 2 + (2 * m - (2 * m - x.1.1 / 2) % (2 * m)) % (2 * m)) % (2 * m)
        have hxlt : x.1.1 < 2 * m := x.1.2
        have hhalf : x.1.1 / 2 < 2 * m := by omega
        have h2 : x.1.1 / 2 + x.1.1 / 2 = x.1.1 := by omega
        rw [Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hxlt]
        by_cases h0 : x.1.1 / 2 = 0
        · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hsublt : 2 * m - x.1.1 / 2 < 2 * m := by omega
          rw [Nat.mod_eq_of_lt hsublt]
          have hsub2 : 2 * m - (2 * m - x.1.1 / 2) = x.1.1 / 2 := by omega
          rw [hsub2, Nat.mod_eq_of_lt hhalf, h2, Nat.mod_eq_of_lt hxlt]
      · funext j; change x.2 j + -0 = 0 + -0; rw [hv0 j]
    · refine ⟨⟨1, by omega⟩, (⟨(x.1.1 - 1) / 2, by have := x.1.2; omega⟩, fun _ => 0), ?_⟩
      apply Prod.ext
      · apply Fin.ext
        change (x.1.1 + (2 * m - 1) % (2 * m)) % (2 * m) =
          ((x.1.1 - 1) / 2 + (2 * m - (2 * m - (x.1.1 - 1) / 2) % (2 * m)) % (2 * m)) % (2 * m)
        have hxlt : x.1.1 < 2 * m := x.1.2
        have h1 : 2 * m - 1 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt h1]
        have hlhs : (x.1.1 + (2 * m - 1)) % (2 * m) = x.1.1 - 1 := by
          have heq : x.1.1 + (2 * m - 1) = (x.1.1 - 1) + 2 * m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hlhs]
        have hhalf : (x.1.1 - 1) / 2 < 2 * m := by omega
        have h2 : (x.1.1 - 1) / 2 + (x.1.1 - 1) / 2 = x.1.1 - 1 := by omega
        by_cases h0 : (x.1.1 - 1) / 2 = 0
        · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hsublt : 2 * m - (x.1.1 - 1) / 2 < 2 * m := by omega
          rw [Nat.mod_eq_of_lt hsublt]
          have hsub2 : 2 * m - (2 * m - (x.1.1 - 1) / 2) = (x.1.1 - 1) / 2 := by omega
          rw [hsub2, Nat.mod_eq_of_lt hhalf, h2, Nat.mod_eq_of_lt (by omega)]
      · funext j; change x.2 j + -0 = 0 + -0; rw [hv0 j]
  · intro i j ⟨v, hv⟩
    have h1 := congrArg (fun p => p.1.1) hv
    change (i.1 + (2 * m - j.1) % (2 * m)) % (2 * m) =
      (v.1.1 + (2 * m - (2 * m - v.1.1) % (2 * m)) % (2 * m)) % (2 * m) at h1
    have hrhs_even : ((v.1.1 + (2 * m - (2 * m - v.1.1) % (2 * m)) % (2 * m)) % (2 * m)) % 2 = 0 := by
      have hvlt : v.1.1 < 2 * m := v.1.2
      have heq : (v.1.1 + (2 * m - (2 * m - v.1.1) % (2 * m)) % (2 * m)) % (2 * m) = (v.1.1 + v.1.1) % (2 * m) := by
        by_cases hv0 : v.1.1 = 0
        · rw [hv0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        · have hlt : 2 * m - v.1.1 < 2 * m := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have hsub : 2 * m - (2 * m - v.1.1) = v.1.1 := by omega
          rw [hsub, Nat.mod_eq_of_lt hvlt]
      rw [heq]
      have hdiv : 2 ∣ 2 * m := ⟨m, rfl⟩
      rw [Nat.mod_mod_of_dvd _ hdiv]
      omega
    have hlhs_even : ((i.1 + (2 * m - j.1) % (2 * m)) % (2 * m)) % 2 = 0 := by
      rw [h1]; exact hrhs_even
    have hdiv : 2 ∣ 2 * m := ⟨m, rfl⟩
    rw [Nat.mod_mod_of_dvd _ hdiv] at hlhs_even
    have hi2 : i.1 < 2 := i.2
    have hj2 : j.1 < 2 := j.2
    by_cases hj0 : j.1 = 0
    · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.add_zero] at hlhs_even
      apply Fin.ext; omega
    · have hj1 : j.1 = 1 := by omega
      rw [hj1, Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)] at hlhs_even
      apply Fin.ext; omega

private def bitAt (k idx : Nat) : Nat := (k / 2 ^ idx) % 2

private theorem bitAt_eq_of_lt {r : Nat} {a b : Nat} (ha : a < 2 ^ r) (hb : b < 2 ^ r)
    (h : ∀ i : Nat, i < r → bitAt a i = bitAt b i) : a = b := by
  induction r generalizing a b with
  | zero =>
    simp at ha hb; omega
  | succ r ih =>
    have h0 : a % 2 = b % 2 := by
      have := h 0 (by omega)
      unfold bitAt at this
      simpa using this
    have hdiv : a / 2 = b / 2 := by
      apply ih (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega)
      intro i hi
      have hstep := h (i + 1) (by omega)
      unfold bitAt at hstep ⊢
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hstep
      exact hstep
    omega

private theorem exists_nat_with_bits :
    ∀ (r : Nat) (f : Nat → Bool),
      ∃ k : Nat, k < 2 ^ r ∧ ∀ i : Nat, i < r → bitAt k i = if f i then 1 else 0
  | 0, _ => ⟨0, by simp, fun _ hi => absurd hi (by omega)⟩
  | r + 1, f => by
    rcases exists_nat_with_bits r (fun i => f (i + 1)) with ⟨k, hk, hbits⟩
    let b0 : Nat := if f 0 then 1 else 0
    refine ⟨2 * k + b0, ?_, ?_⟩
    · rw [Nat.pow_succ]; dsimp only [b0]; cases f 0 <;> simp <;> omega
    · intro i hi
      cases i with
      | zero =>
        unfold bitAt; simp only [Nat.pow_zero, Nat.div_one]
        dsimp only [b0]; cases f 0 <;> simp
      | succ i =>
        unfold bitAt
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
        have hdiv : (2 * k + b0) / 2 = k := by
          dsimp only [b0]; cases f 0 <;> simp <;> omega
        rw [hdiv]
        exact hbits i (by omega)

private theorem cmUnit_h2_eq_pow (m r : Nat) (hm : 0 < m) :
    HasIndex (cmUnitGrp m r hm)
      (isFixed (cmUnitInvolution m r hm))
      (isNorm (cmUnitGrp m r hm) (cmUnitInvolution m r hm)) (2 ^ (r + 1)) := by
  let reps : Fin (2 ^ (r + 1)) → CMUnitMod m r := fun idx =>
    (⟨if bitAt idx.1 0 = 1 then m else 0, by split <;> omega⟩,
     fun i => if bitAt idx.1 (i.1 + 1) = 1 then 1 else 0)
  refine ⟨reps, ?_, ?_, ?_⟩
  · intro idx
    unfold isFixed cmUnitInvolution
    apply Prod.ext
    · apply Fin.ext
      dsimp only [reps]
      split
      · have h1 : 2 * m - m = m := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.sub_zero, Nat.mod_self]
    · rfl
  · intro x hx
    unfold isFixed cmUnitInvolution at hx
    have hx1 : (2 * m - x.1.1) % (2 * m) = x.1.1 := congrArg (fun p => p.1.1) hx
    have hx_cases : x.1.1 = 0 ∨ x.1.1 = m := by
      have hxlt : x.1.1 < 2 * m := x.1.2
      by_cases hx0 : x.1.1 = 0
      · exact Or.inl hx0
      · have hlt : 2 * m - x.1.1 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt] at hx1
        exact Or.inr (by omega)
    let f : Nat → Bool := fun j =>
      if j = 0 then decide (x.1.1 = m)
      else if hj : j - 1 < r then decide (x.2 ⟨j - 1, hj⟩ % 2 ≠ 0)
      else false
    rcases exists_nat_with_bits (r + 1) f with ⟨k, hk, hbits⟩
    refine ⟨⟨k, hk⟩, (⟨0, by omega⟩, fun i => (x.2 i - (if bitAt k (i.1 + 1) = 1 then 1 else 0)) / 2), ?_⟩
    apply Prod.ext
    · apply Fin.ext
      change (x.1.1 + (2 * m - (if bitAt k 0 = 1 then m else 0)) % (2 * m)) % (2 * m) = (0 + (2 * m - 0) % (2 * m)) % (2 * m)
      rw [Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
      have hb0 := hbits 0 (by omega)
      dsimp only [f] at hb0
      simp only [↓reduceIte] at hb0
      rcases hx_cases with hx0 | hxm
      · have hne : x.1.1 ≠ m := by omega
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte] at hb0
        rw [hb0]; simp [hx0]
      · simp only [hxm, decide_true, ↓reduceIte] at hb0
        rw [hb0]; simp only [↓reduceIte]
        have h1 : 2 * m - m = m := by omega
        have hmodm : m % (2 * m) = m := Nat.mod_eq_of_lt (by omega)
        rw [h1, hmodm, hxm]
        have h2 : m + m = 2 * m := by omega
        rw [h2, Nat.mod_self]
    · funext i
      change x.2 i + -(if bitAt k (i.1 + 1) = 1 then 1 else 0) =
        (x.2 i - (if bitAt k (i.1 + 1) = 1 then 1 else 0)) / 2 +
        (x.2 i - (if bitAt k (i.1 + 1) = 1 then 1 else 0)) / 2
      have hbi := hbits (i.1 + 1) (by omega)
      dsimp only [f] at hbi
      have hne0 : i.1 + 1 ≠ 0 := by omega
      have hlt : i.1 + 1 - 1 < r := by omega
      simp only [hne0, ↓reduceIte, hlt, dite_true] at hbi
      have hfi : (⟨i.1 + 1 - 1, hlt⟩ : Fin r) = i := Fin.ext (Nat.add_sub_cancel i.1 1)
      rw [hfi] at hbi
      by_cases hmod : x.2 i % 2 = 0
      · simp only [hmod, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hbi
        rw [hbi]; simp; omega
      · simp only [hmod, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hbi
        rw [hbi]; simp; omega
  · intro idx1 idx2 ⟨v, hv⟩
    apply Fin.ext
    apply bitAt_eq_of_lt idx1.2 idx2.2
    intro j hj
    cases j with
    | zero =>
      have h1 := congrArg (fun p => p.1.1) hv
      change ((if bitAt idx1.1 0 = 1 then m else 0) +
              (2 * m - (if bitAt idx2.1 0 = 1 then m else 0)) % (2 * m)) % (2 * m) =
             (v.1.1 + (2 * m - v.1.1) % (2 * m)) % (2 * m) at h1
      have hrhs : (v.1.1 + (2 * m - v.1.1) % (2 * m)) % (2 * m) = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (Nat.le_of_lt v.1.2), Nat.mod_self]
      rw [hrhs] at h1
      have hb1 : bitAt idx1.1 0 = 0 ∨ bitAt idx1.1 0 = 1 := by unfold bitAt; omega
      have hb2 : bitAt idx2.1 0 = 0 ∨ bitAt idx2.1 0 = 1 := by unfold bitAt; omega
      rcases hb1 with h10 | h11 <;> rcases hb2 with h20 | h21
      · omega
      · rw [h10, h21] at h1; simp only [Nat.zero_ne_one, ↓reduceIte, Nat.zero_add] at h1
        have hsub : 2 * m - m = m := by omega
        have hmodm : m % (2 * m) = m := Nat.mod_eq_of_lt (by omega)
        rw [hsub, hmodm, hmodm] at h1; omega
      · rw [h11, h20] at h1; simp only [Nat.zero_ne_one, ↓reduceIte, Nat.sub_zero, Nat.mod_self, Nat.add_zero] at h1
        rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      · omega
    | succ i =>
      have hi : i < r := by omega
      have h2 := congrFun (congrArg Prod.snd hv) ⟨i, hi⟩
      change (if bitAt idx1.1 (i + 1) = 1 then (1 : Int) else 0) +
             -(if bitAt idx2.1 (i + 1) = 1 then (1 : Int) else 0) =
             v.2 ⟨i, hi⟩ + v.2 ⟨i, hi⟩ at h2
      have hb1 : bitAt idx1.1 (i + 1) = 0 ∨ bitAt idx1.1 (i + 1) = 1 := by unfold bitAt; omega
      have hb2 : bitAt idx2.1 (i + 1) = 0 ∨ bitAt idx2.1 (i + 1) = 1 := by unfold bitAt; omega
      rcases hb1 with h10 | h11 <;> rcases hb2 with h20 | h21
      · omega
      · rw [h10, h21] at h2; simp at h2; omega
      · rw [h11, h20] at h2; simp at h2; omega
      · omega

private theorem part4_cm_and_quadratic :
    ((∀ (m r : Nat) (hm : 0 < m),
        HasIndex (cmUnitGrp m r hm)
          (isCocycle (cmUnitGrp m r hm) (cmUnitInvolution m r hm))
          (isCoboundary (cmUnitGrp m r hm) (cmUnitInvolution m r hm)) 2 ∧
        HasIndex (cmUnitGrp m r hm)
          (isFixed (cmUnitInvolution m r hm))
          (isNorm (cmUnitGrp m r hm) (cmUnitInvolution m r hm)) (2 ^ (r + 1))) ∧
     (∀ (s : Bool) (e : Int),
        isTotallyPositiveNegNorm s e ↔
          ∃ (s' : Bool) (e' : Int), s = (xor s' s') ∧ e = e' + e') ∧
     (normSqrt2 1 1 = -1 ∧ (∀ x : Int, (x * x - 2) % 3 ≠ 0)) ∧
     (normHalfInt 1 0 1 = -1 ∧ (∀ x : Int, (x * x - x - 1) % 3 ≠ 0)) ∧
     (normHalfInt 3 1 1 = -1 ∧ (∃ x y : Int, x % 3 ≠ y % 3 ∧
        (x * x - x - 3) % 3 = 0 ∧ (y * y - y - 3) % 3 = 0)) ∧
     (∀ d : Int, d % 3 ≠ 0 → ((∃ x : Int, (x * x - d) % 3 = 0) ↔ d % 3 = 1))) := by
  refine ⟨fun m r hm => ⟨cmUnit_h1_eq_two m r hm, cmUnit_h2_eq_pow m r hm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s e
    unfold isTotallyPositiveNegNorm
    constructor
    · rintro ⟨hs, he⟩
      exact ⟨false, e / 2, by simp [hs], by omega⟩
    · rintro ⟨s', e', hs, he⟩
      refine ⟨by cases s' <;> simp at hs <;> exact hs, by omega⟩
  · refine ⟨rfl, fun x => ?_⟩
    have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hsq : (x * x - 2) % 3 = ((x % 3) * (x % 3) - 2) % 3 := by
      rw [Int.sub_emod, Int.mul_emod, ← Int.sub_emod]
    rw [hsq]
    rcases hm with h | h | h <;> rw [h] <;> decide
  · refine ⟨rfl, fun x => ?_⟩
    have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hsq : (x * x - x - 1) % 3 = ((x % 3) * (x % 3) - x % 3 - 1) % 3 := by
      rw [Int.sub_emod, Int.sub_emod (x * x), Int.mul_emod,
        Int.sub_emod ((x % 3) * (x % 3) - x % 3), Int.sub_emod ((x % 3) * (x % 3))]
      simp
    rw [hsq]
    rcases hm with h | h | h <;> rw [h] <;> decide
  · refine ⟨rfl, ⟨0, 1, by decide, by decide, by decide⟩⟩
  · intro d hd
    constructor
    · rintro ⟨x, hx⟩
      have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      have hdm : d % 3 = 1 ∨ d % 3 = 2 := by omega
      have hsq : (x * x - d) % 3 = ((x % 3) * (x % 3) - d % 3) % 3 := by
        rw [Int.sub_emod, Int.mul_emod, Int.sub_emod ((x % 3) * (x % 3))]
        simp
      rw [hsq] at hx
      rcases hm with h | h | h <;> rcases hdm with hd1 | hd2
      · exact hd1
      · rw [h, hd2] at hx; simp at hx
      · exact hd1
      · rw [h, hd2] at hx; simp at hx
      · exact hd1
      · rw [h, hd2] at hx; simp at hx
    · intro hd1
      refine ⟨1, ?_⟩
      rw [Int.sub_emod, hd1]; decide

end OMA.P_mo_272560

theorem OMA.solution : type_of% @OMA.S_mo_272560.main :=
  ⟨OMA.P_mo_272560.part1_involution_parity,
   OMA.P_mo_272560.part2_hilbert90,
   OMA.P_mo_272560.part3_chevalley_conner_hurrelbrink,
   OMA.P_mo_272560.part4_cm_and_quadratic⟩
