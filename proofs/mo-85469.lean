import OMAStatements.S_mo_85469

open OMA.S_mo_85469

private lemma chi_minus_zero (g b : Nat) :
    chiMinus g b = 0 ↔ (g = 0 ∧ b ≤ 2) ∨ (g = 1 ∧ b = 0) := by
  dsimp [chiMinus]
  constructor
  · intro h
    match g, b with
    | 0, 0 => exact Or.inl ⟨rfl, by decide⟩
    | 0, 1 => exact Or.inl ⟨rfl, by decide⟩
    | 0, 2 => exact Or.inl ⟨rfl, by decide⟩
    | 0, b + 3 =>
      have hpos : 0 < 2 * 0 + (b + 3) - 2 := by
        have heq : 2 * 0 + (b + 3) - 2 = b + 1 := by
          rw [Nat.mul_zero, Nat.zero_add, Nat.add_sub_assoc (by decide : 2 ≤ 3)]
        rw [heq]
        exact Nat.succ_pos b
      rw [h] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
    | 1, 0 => exact Or.inr ⟨rfl, rfl⟩
    | 1, b + 1 =>
      have hpos : 0 < (2 * 1 + (b + 1)) - 2 := by
        have heq : 2 * 1 + (b + 1) - 2 = b + 1 := by
          rw [Nat.mul_one, Nat.add_comm 2 (b + 1), Nat.add_sub_cancel]
        rw [heq]
        exact Nat.succ_pos b
      rw [h] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
    | g + 2, b =>
      have hge : 2 * (g + 2) + b ≥ 4 := by
        have h1 : 4 ≤ 2 * (g + 2) := by
          rw [Nat.mul_add]
          exact Nat.le_add_left 4 (2 * g)
        exact Nat.le_trans h1 (Nat.le_add_right _ b)
      have hpos : 0 < 2 * (g + 2) + b - 2 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
        rw [hk, Nat.add_comm 4 k, Nat.add_sub_assoc (by decide : 2 ≤ 4)]
        exact Nat.succ_pos (k + 1)
      rw [h] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
  · intro h
    rcases h with ⟨rfl, hb⟩ | ⟨rfl, rfl⟩
    · match b with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | b + 3 => exact absurd hb (Nat.not_le_of_gt (Nat.succ_le_succ (Nat.le_add_left 2 b)))
    · rfl

private lemma dot_neg_left : ∀ {d : Nat} (u v : Fin d → Int), dot (negVec u) v = - dot u v
  | 0, _, _ => rfl
  | d + 1, u, v => by
    have ih := dot_neg_left (fun i : Fin d => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin d => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold negVec at ih
    dsimp only [dot, negVec]
    rw [ih]
    ring

private lemma dot_neg_right : ∀ {d : Nat} (u v : Fin d → Int), dot u (negVec v) = - dot u v
  | 0, _, _ => rfl
  | d + 1, u, v => by
    have ih := dot_neg_right (fun i : Fin d => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin d => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold negVec at ih
    dsimp only [dot, negVec]
    rw [ih]
    ring

private lemma dot_add_left : ∀ {d : Nat} (u w v : Fin d → Int),
    dot (addVec u w) v = dot u v + dot w v
  | 0, _, _, _ => rfl
  | d + 1, u, w, v => by
    have ih := dot_add_left (fun i : Fin d => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin d => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin d => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold addVec at ih
    dsimp only [dot, addVec]
    rw [ih]
    ring

private lemma dot_smul_left : ∀ {d : Nat} (k : Int) (u v : Fin d → Int),
    dot (smulVec k u) v = k * dot u v
  | 0, _, _, _ => by dsimp [dot]; ring
  | d + 1, k, u, v => by
    have ih := dot_smul_left k (fun i : Fin d => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin d => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold smulVec at ih
    dsimp only [dot, smulVec]
    rw [ih]
    ring

private lemma foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (L : List α) (init : Nat), init ≤ L.foldl (fun acc x => max acc (f x)) init
  | [], init => Nat.le_refl init
  | a :: t, init =>
    Nat.le_trans (Nat.le_max_left init (f a)) (foldl_max_ge_init f t (max init (f a)))

private lemma foldl_max_ge_of_mem {α : Type} (f : α → Nat) :
    ∀ (L : List α) (init : Nat) {x : α}, x ∈ L →
      f x ≤ L.foldl (fun acc y => max acc (f y)) init
  | [], _, _, h => nomatch h
  | a :: t, init, x, h => by
    cases h with
    | head =>
      exact Nat.le_trans (Nat.le_max_right init (f a)) (foldl_max_ge_init f t (max init (f a)))
    | tail _ ht =>
      exact foldl_max_ge_of_mem f t (max init (f a)) ht

private lemma foldl_max_le {α : Type} (f : α → Nat) :
    ∀ (L : List α) (init B : Nat),
      init ≤ B → (∀ x ∈ L, f x ≤ B) → L.foldl (fun acc y => max acc (f y)) init ≤ B
  | [], _, _, hinit, _ => hinit
  | a :: t, init, B, hinit, hall =>
    foldl_max_le f t (max init (f a)) B
      (Nat.max_le.mpr ⟨hinit, hall a (List.Mem.head t)⟩)
      (fun x hx => hall x (List.Mem.tail a hx))

private lemma foldl_max_congr {α : Type} (f g : α → Nat) (hfg : ∀ x, f x = g x) :
    ∀ (L : List α) (init : Nat),
      L.foldl (fun acc y => max acc (f y)) init = L.foldl (fun acc y => max acc (g y)) init
  | [], _ => rfl
  | a :: t, init => by
    dsimp [List.foldl]
    rw [hfg a]
    exact foldl_max_congr f g hfg t (max init (g a))

private lemma nat_mul_max_left (c a b : Nat) : c * max a b = max (c * a) (c * b) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left c h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.mul_le_mul_left c h)]

private lemma foldl_max_mul {α : Type} (f : α → Nat) (c : Nat) :
    ∀ (L : List α) (init : Nat),
      c * L.foldl (fun acc y => max acc (f y)) init =
        L.foldl (fun acc y => max acc (c * f y)) (c * init)
  | [], _ => rfl
  | a :: t, init => by
    dsimp [List.foldl]
    rw [foldl_max_mul f c t (max init (f a)), nat_mul_max_left]

private lemma thurston_seminorm {d : Nat} (V : List (Fin d → Int)) (u w : Fin d → Int) (k : Int) :
    thurstonNorm V (negVec u) = thurstonNorm V u ∧
    thurstonNorm V (smulVec k u) = k.natAbs * thurstonNorm V u ∧
    thurstonNorm V (addVec u w) ≤ thurstonNorm V u + thurstonNorm V w := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [thurstonNorm]
    exact foldl_max_congr _ _ (fun v => by rw [dot_neg_left, Int.natAbs_neg]) V 0
  · dsimp [thurstonNorm]
    rw [foldl_max_mul _ k.natAbs V 0, Nat.mul_zero]
    exact foldl_max_congr _ _ (fun v => by rw [dot_smul_left, Int.natAbs_mul]) V 0
  · dsimp [thurstonNorm]
    apply foldl_max_le
    · exact Nat.zero_le _
    · intro v hv
      rw [dot_add_left]
      exact Nat.le_trans (Int.natAbs_add_le (dot u v) (dot w v))
        (Nat.add_le_add
          (foldl_max_ge_of_mem (fun x => (dot u x).natAbs) V 0 hv)
          (foldl_max_ge_of_mem (fun x => (dot w x).natAbs) V 0 hv))

private lemma int_nonneg_of_neg_le {x : Int} (h : -x ≤ x) : 0 ≤ x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n =>
    have hsum : (- Int.negSucc n) + Int.negSucc n ≤ Int.negSucc n + Int.negSucc n :=
      Int.add_le_add_right h (Int.negSucc n)
    have hz : (- Int.negSucc n) + Int.negSucc n = 0 := by ring
    rw [hz] at hsum
    have hneg : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    have hneg2 : Int.negSucc n + Int.negSucc n < 0 := by
      have := Int.add_lt_add hneg hneg
      have h00 : (0 : Int) + 0 = 0 := rfl
      rw [h00] at this
      exact this
    exact absurd (Int.lt_of_le_of_lt hsum hneg2) (Int.lt_irrefl 0)

private lemma natAbs_le_of_le_of_neg_le {x y : Int} (h1 : x ≤ y) (h2 : -x ≤ y) :
    x.natAbs ≤ y.natAbs := by
  have hy : 0 ≤ y := int_nonneg_of_neg_le (by
    have hsum := Int.add_le_add h1 h2
    have h0 : x + -x = 0 := by ring
    rw [h0] at hsum
    have := Int.add_le_add_right hsum (-y)
    have hl : 0 + -y = -y := by ring
    have hr : y + y + -y = y := by ring
    rw [hl, hr] at this
    exact this)
  have hcast : (x.natAbs : Int) ≤ (y.natAbs : Int) := by
    rw [Int.natAbs_of_nonneg hy]
    rcases Int.le_total 0 x with hx | hx
    · rw [Int.natAbs_of_nonneg hx]
      exact h1
    · have hnx : 0 ≤ -x := by
        have := Int.add_le_add_right hx (-x)
        have hl : x + -x = 0 := by ring
        have hr : 0 + -x = -x := by ring
        rw [hl, hr] at this
        exact this
      rw [← Int.natAbs_neg x, Int.natAbs_of_nonneg hnx]
      exact h2
  exact Int.ofNat_le.mp hcast

private lemma face_cone_props {d : Nat} (V : List (Fin d → Int)) (v : Fin d → Int)
    (hsym : ∀ w ∈ V, negVec w ∈ V) (hv : v ∈ V) :
    (∀ u : Fin d → Int, FaceCone V v u →
      0 ≤ dot u v ∧ (thurstonNorm V u : Int) = dot u v) ∧
    (∀ u1 u2 : Fin d → Int, FaceCone V v u1 → FaceCone V v u2 →
      FaceCone V v (addVec u1 u2) ∧
      thurstonNorm V (addVec u1 u2) = thurstonNorm V u1 + thurstonNorm V u2) ∧
    (∀ (k : Int) (u : Fin d → Int), 0 ≤ k → FaceCone V v u →
      FaceCone V v (smulVec k u)) := by
  have hlin : ∀ u : Fin d → Int, FaceCone V v u →
      0 ≤ dot u v ∧ (thurstonNorm V u : Int) = dot u v := by
    intro u hu
    have hneg : - dot u v ≤ dot u v := by
      rw [← dot_neg_right]
      exact hu (negVec v) (hsym v hv)
    have hnn : 0 ≤ dot u v := int_nonneg_of_neg_le hneg
    have hle : thurstonNorm V u ≤ (dot u v).natAbs := by
      dsimp [thurstonNorm]
      apply foldl_max_le
      · exact Nat.zero_le _
      · intro w hw
        have h1 : dot u w ≤ dot u v := hu w hw
        have h2 : - dot u w ≤ dot u v := by
          rw [← dot_neg_right]
          exact hu (negVec w) (hsym w hw)
        exact natAbs_le_of_le_of_neg_le h1 h2
    have hge : (dot u v).natAbs ≤ thurstonNorm V u :=
      foldl_max_ge_of_mem (fun x => (dot u x).natAbs) V 0 hv
    have heq : thurstonNorm V u = (dot u v).natAbs := Nat.le_antisymm hle hge
    refine ⟨hnn, ?_⟩
    rw [heq, Int.natAbs_of_nonneg hnn]
  refine ⟨hlin, ?_, ?_⟩
  · intro u1 u2 hu1 hu2
    have hadd : FaceCone V v (addVec u1 u2) := by
      intro w hw
      rw [dot_add_left, dot_add_left]
      exact Int.add_le_add (hu1 w hw) (hu2 w hw)
    refine ⟨hadd, ?_⟩
    apply Int.natCast_inj.mp
    rw [Int.natCast_add, (hlin (addVec u1 u2) hadd).2, (hlin u1 hu1).2, (hlin u2 hu2).2,
      dot_add_left]
  · intro k u hk hu w hw
    rw [dot_smul_left, dot_smul_left]
    exact Int.mul_le_mul_of_nonneg_left (hu w hw) hk

private lemma open_face_cone_stable {d : Nat} (V : List (Fin d → Int)) (v u w : Fin d → Int)
    (hu : OpenFaceCone V v u) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m → OpenFaceCone V v (addVec (smulVec (m : Int) u) w) := by
  let N : Nat := V.foldl (fun acc z => max acc ((dot w z - dot w v).natAbs + 1)) 1
  refine ⟨N, ?_⟩
  intro m hm z hz hne
  rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left]
  have hdu : dot u z < dot u v := hu z hz hne
  have h1 : (1 : Int) ≤ dot u v - dot u z := by
    have hlt : 0 < dot u v - dot u z := by
      have := Int.add_lt_add_right hdu (- dot u z)
      have hl : dot u z + - dot u z = 0 := by ring
      have hr : dot u v + - dot u z = dot u v - dot u z := by ring
      rw [hl, hr] at this
      exact this
    exact hlt
  have hN_ge : (dot w z - dot w v).natAbs + 1 ≤ N :=
    foldl_max_ge_of_mem (fun z => (dot w z - dot w v).natAbs + 1) V 1 hz
  have hm_gt : ((dot w z - dot w v).natAbs : Int) < (m : Int) := by
    have hnat : (dot w z - dot w v).natAbs < m :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hN_ge hm)
    exact Int.ofNat_lt.mpr hnat
  have hdw_le : dot w z - dot w v ≤ ((dot w z - dot w v).natAbs : Int) := Int.le_natAbs
  have hdw_lt_m : dot w z - dot w v < (m : Int) := Int.lt_of_le_of_lt hdw_le hm_gt
  have hm_le_prod : (m : Int) ≤ (m : Int) * (dot u v - dot u z) := by
    have hmul := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg m)
    have hmul1 : (m : Int) * 1 = (m : Int) := by ring
    rw [hmul1] at hmul
    exact hmul
  have hstrict : dot w z - dot w v < (m : Int) * (dot u v - dot u z) :=
    Int.lt_of_lt_of_le hdw_lt_m hm_le_prod
  have hfinal := Int.add_lt_add_right hstrict ((m : Int) * dot u z + dot w v)
  have hl : dot w z - dot w v + ((m : Int) * dot u z + dot w v) =
      (m : Int) * dot u z + dot w z := by ring
  have hr : (m : Int) * (dot u v - dot u z) + ((m : Int) * dot u z + dot w v) =
      (m : Int) * dot u v + dot w v := by ring
  rw [hl, hr] at hfinal
  exact hfinal

private lemma natAbs_add_eq_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b).natAbs = a.natAbs + b.natAbs := by
  apply Int.natCast_inj.mp
  rw [Int.natCast_add, Int.natAbs_of_nonneg ha, Int.natAbs_of_nonneg hb,
    Int.natAbs_of_nonneg (Int.add_nonneg ha hb)]

private lemma int_pos_of_double_pos {x : Int} (h : 0 < x + x) : 0 < x := by
  rcases Int.lt_trichotomy 0 x with hpos | heq | hneg
  · exact hpos
  · rw [← heq] at h
    exact absurd h (Int.lt_irrefl 0)
  · have hsum : x + x < 0 := by
      have := Int.add_lt_add hneg hneg
      have h00 : (0 : Int) + 0 = 0 := rfl
      rw [h00] at this
      exact this
    exact absurd (Int.lt_trans h hsum) (Int.lt_irrefl 0)

private lemma whitehead_props (u : Fin 2 → Int) :
    thurstonNorm whiteheadVerts u = (u ⟨0, by decide⟩).natAbs + (u ⟨1, by decide⟩).natAbs ∧
    (OpenFaceCone whiteheadVerts (vec2 1 1) u ↔
      0 < u ⟨0, by decide⟩ ∧ 0 < u ⟨1, by decide⟩) := by
  let a : Int := u ⟨0, by decide⟩
  let b : Int := u ⟨1, by decide⟩
  have hdot : ∀ s1 s2 : Int, dot u (vec2 s1 s2) = b * s2 + a * s1 := by
    intro s1 s2
    dsimp [dot, vec2, a, b]
    ring
  have hnorm : thurstonNorm whiteheadVerts u = a.natAbs + b.natAbs := by
    have hle : thurstonNorm whiteheadVerts u ≤ a.natAbs + b.natAbs := by
      dsimp only [thurstonNorm]
      apply foldl_max_le
      · exact Nat.zero_le _
      · intro v hv
        dsimp [whiteheadVerts] at hv
        rcases List.mem_cons.mp hv with rfl | hv
        · rw [hdot 1 1]
          have heq : b * 1 + a * 1 = a + b := by ring
          rw [heq]; exact Int.natAbs_add_le a b
        · rcases List.mem_cons.mp hv with rfl | hv
          · rw [hdot 1 (-1)]
            have heq : b * (-1) + a * 1 = a + (-b) := by ring
            rw [heq, ← Int.natAbs_neg b]; exact Int.natAbs_add_le a (-b)
          · rcases List.mem_cons.mp hv with rfl | hv
            · rw [hdot (-1) 1]
              have heq : b * 1 + a * (-1) = (-a) + b := by ring
              rw [heq, ← Int.natAbs_neg a]; exact Int.natAbs_add_le (-a) b
            · rcases List.mem_cons.mp hv with rfl | hv
              · rw [hdot (-1) (-1)]
                have heq : b * (-1) + a * (-1) = (-a) + (-b) := by ring
                rw [heq, ← Int.natAbs_neg a, ← Int.natAbs_neg b]
                exact Int.natAbs_add_le (-a) (-b)
              · exact nomatch hv
    have hge : a.natAbs + b.natAbs ≤ thurstonNorm whiteheadVerts u := by
      rcases Int.le_total 0 a with ha | ha <;> rcases Int.le_total 0 b with hb | hb
      · have hv : vec2 1 1 ∈ whiteheadVerts := List.Mem.head _
        have h1 := foldl_max_ge_of_mem (fun v => (dot u v).natAbs) whiteheadVerts 0 hv
        rw [hdot 1 1] at h1
        have heq : b * 1 + a * 1 = a + b := by ring
        rw [heq, natAbs_add_eq_of_nonneg ha hb] at h1
        exact h1
      · have hv : vec2 1 (-1) ∈ whiteheadVerts := List.Mem.tail _ (List.Mem.head _)
        have h1 := foldl_max_ge_of_mem (fun v => (dot u v).natAbs) whiteheadVerts 0 hv
        rw [hdot 1 (-1)] at h1
        have hnb : 0 ≤ -b := by
          have := Int.add_le_add_right hb (-b)
          have hl : b + -b = 0 := by ring
          have hr : 0 + -b = -b := by ring
          rw [hl, hr] at this; exact this
        have heq : b * (-1) + a * 1 = a + (-b) := by ring
        rw [heq, natAbs_add_eq_of_nonneg ha hnb, Int.natAbs_neg] at h1
        exact h1
      · have hv : vec2 (-1) 1 ∈ whiteheadVerts := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        have h1 := foldl_max_ge_of_mem (fun v => (dot u v).natAbs) whiteheadVerts 0 hv
        rw [hdot (-1) 1] at h1
        have hna : 0 ≤ -a := by
          have := Int.add_le_add_right ha (-a)
          have hl : a + -a = 0 := by ring
          have hr : 0 + -a = -a := by ring
          rw [hl, hr] at this; exact this
        have heq : b * 1 + a * (-1) = (-a) + b := by ring
        rw [heq, natAbs_add_eq_of_nonneg hna hb, Int.natAbs_neg] at h1
        exact h1
      · have hv : vec2 (-1) (-1) ∈ whiteheadVerts :=
          List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        have h1 := foldl_max_ge_of_mem (fun v => (dot u v).natAbs) whiteheadVerts 0 hv
        rw [hdot (-1) (-1)] at h1
        have hna : 0 ≤ -a := by
          have := Int.add_le_add_right ha (-a)
          have hl : a + -a = 0 := by ring
          have hr : 0 + -a = -a := by ring
          rw [hl, hr] at this; exact this
        have hnb : 0 ≤ -b := by
          have := Int.add_le_add_right hb (-b)
          have hl : b + -b = 0 := by ring
          have hr : 0 + -b = -b := by ring
          rw [hl, hr] at this; exact this
        have heq : b * (-1) + a * (-1) = (-a) + (-b) := by ring
        rw [heq, natAbs_add_eq_of_nonneg hna hnb, Int.natAbs_neg, Int.natAbs_neg] at h1
        exact h1
    exact Nat.le_antisymm hle hge
  refine ⟨hnorm, ?_⟩
  constructor
  · intro hopen
    have hne1 : vec2 1 (-1) ≠ vec2 1 1 := by
      intro h
      have h1 : (-1 : Int) = 1 := congrFun h ⟨1, by decide⟩
      exact absurd h1 (by decide)
    have hne2 : vec2 (-1) 1 ≠ vec2 1 1 := by
      intro h
      have h0 : (-1 : Int) = 1 := congrFun h ⟨0, by decide⟩
      exact absurd h0 (by decide)
    have hb_lt := hopen (vec2 1 (-1)) (List.Mem.tail _ (List.Mem.head _)) hne1
    have ha_lt := hopen (vec2 (-1) 1) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) hne2
    rw [hdot 1 (-1), hdot 1 1] at hb_lt
    rw [hdot (-1) 1, hdot 1 1] at ha_lt
    refine ⟨int_pos_of_double_pos ?_, int_pos_of_double_pos ?_⟩
    · have := Int.add_lt_add_right ha_lt (a - b)
      have hl : b * 1 + a * (-1) + (a - b) = 0 := by ring
      have hr : b * 1 + a * 1 + (a - b) = a + a := by ring
      rw [hl, hr] at this; exact this
    · have := Int.add_lt_add_right hb_lt (b - a)
      have hl : b * (-1) + a * 1 + (b - a) = 0 := by ring
      have hr : b * 1 + a * 1 + (b - a) = b + b := by ring
      rw [hl, hr] at this; exact this
  · intro ⟨ha, hb⟩ w hw hne
    dsimp [whiteheadVerts] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact absurd rfl hne
    · rcases List.mem_cons.mp hw with rfl | hw
      · rw [hdot 1 (-1), hdot 1 1]
        have h := Int.add_lt_add_right (Int.add_lt_add hb hb) (a - b)
        have hl : 0 + 0 + (a - b) = b * (-1) + a * 1 := by ring
        have hr : b + b + (a - b) = b * 1 + a * 1 := by ring
        rw [hl, hr] at h; exact h
      · rcases List.mem_cons.mp hw with rfl | hw
        · rw [hdot (-1) 1, hdot 1 1]
          have h := Int.add_lt_add_right (Int.add_lt_add ha ha) (b - a)
          have hl : 0 + 0 + (b - a) = b * 1 + a * (-1) := by ring
          have hr : a + a + (b - a) = b * 1 + a * 1 := by ring
          rw [hl, hr] at h; exact h
        · rcases List.mem_cons.mp hw with rfl | hw
          · rw [hdot (-1) (-1), hdot 1 1]
            have h := Int.add_lt_add (Int.add_lt_add ha ha) (Int.add_lt_add hb hb)
            have h2 := Int.add_lt_add_right h (-(a + b))
            have hl : 0 + 0 + (0 + 0) + -(a + b) = b * (-1) + a * (-1) := by ring
            have hr : a + a + (b + b) + -(a + b) = b * 1 + a * 1 := by ring
            rw [hl, hr] at h2; exact h2
          · exact nomatch hw

theorem OMA.solution : type_of% @OMA.S_mo_85469.main :=
  ⟨chi_minus_zero,
   fun V u w k => thurston_seminorm V u w k,
   fun V v hsym hv => face_cone_props V v hsym hv,
   fun V v u w hu => open_face_cone_stable V v u w hu,
   whitehead_props⟩
