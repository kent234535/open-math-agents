import OMAStatements.S_mo_18338

open OMA.S_mo_18338

/-! ### Part 1: Pillar 1 — Discrete Group Semiring Convolution `SemiringOn (G → S)` -/

private theorem add_zero_s (S : Semiring) (a : S.Carrier) : S.str.add a S.str.zero = a := by
  rw [S.str.add_comm, S.str.zero_add]

private theorem listSum_map_zero {α : Type} (S : Semiring) (l : List α) :
    listSum S (l.map (fun _ => S.str.zero)) = S.str.zero := by
  induction l with
  | nil => rfl
  | cons _ t ih =>
    simp only [List.map_cons, listSum]
    rw [ih, S.str.zero_add]

private theorem listSum_map_add {α : Type} (S : Semiring) (l : List α) (f g : α → S.Carrier) :
    listSum S (l.map (fun x => S.str.add (f x) (g x))) =
      S.str.add (listSum S (l.map f)) (listSum S (l.map g)) := by
  induction l with
  | nil => exact (S.str.zero_add _).symm
  | cons a t ih =>
    simp only [List.map_cons, listSum]
    rw [ih]
    calc
      S.str.add (S.str.add (f a) (g a)) (S.str.add (listSum S (t.map f)) (listSum S (t.map g)))
          = S.str.add (f a) (S.str.add (g a) (S.str.add (listSum S (t.map f)) (listSum S (t.map g)))) :=
            S.str.add_assoc _ _ _
      _   = S.str.add (f a) (S.str.add (listSum S (t.map f)) (S.str.add (g a) (listSum S (t.map g)))) := by
            rw [← S.str.add_assoc (g a), S.str.add_comm (g a), S.str.add_assoc]
      _   = S.str.add (S.str.add (f a) (listSum S (t.map f))) (S.str.add (g a) (listSum S (t.map g))) :=
            (S.str.add_assoc _ _ _).symm

private theorem listSum_map_mul_left {α : Type} (S : Semiring) (c : S.Carrier)
    (l : List α) (f : α → S.Carrier) :
    S.str.mul c (listSum S (l.map f)) = listSum S (l.map (fun x => S.str.mul c (f x))) := by
  induction l with
  | nil => exact S.str.mul_zero c
  | cons a t ih =>
    simp only [List.map_cons, listSum]
    rw [S.str.left_distrib, ih]

private theorem listSum_map_mul_right {α : Type} (S : Semiring) (c : S.Carrier)
    (l : List α) (f : α → S.Carrier) :
    S.str.mul (listSum S (l.map f)) c = listSum S (l.map (fun x => S.str.mul (f x) c)) := by
  induction l with
  | nil => exact S.str.zero_mul c
  | cons a t ih =>
    simp only [List.map_cons, listSum]
    rw [S.str.right_distrib, ih]

private theorem listSum_swap {α β : Type} (S : Semiring) (l1 : List α) (l2 : List β)
    (F : α → β → S.Carrier) :
    listSum S (l1.map (fun a => listSum S (l2.map (fun b => F a b)))) =
      listSum S (l2.map (fun b => listSum S (l1.map (fun a => F a b)))) := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, listSum]
    exact (listSum_map_zero S l2).symm
  | cons a t ih =>
    simp only [List.map_cons, listSum]
    rw [ih, ← listSum_map_add S l2]

private theorem listSum_perm (S : Semiring) {l1 l2 : List S.Carrier} (h : l1.Perm l2) :
    listSum S l1 = listSum S l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    dsimp only [listSum]
    rw [ih]
  | swap x y l =>
    dsimp only [listSum]
    rw [← S.str.add_assoc, S.str.add_comm y x, S.str.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem listSum_map_congr {α : Type} (S : Semiring) (l : List α)
    (f g : α → S.Carrier) (h : ∀ x, f x = g x) :
    listSum S (l.map f) = listSum S (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, listSum]
    rw [h a, ih]

private theorem listSum_single {α : Type} (S : Semiring) (l : List α) (hnodup : l.Nodup)
    (a : α) (ha : a ∈ l) (f : α → S.Carrier) (hzero : ∀ y, y ≠ a → f y = S.str.zero) :
    listSum S (l.map f) = f a := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    simp only [List.map_cons, listSum]
    have hxt : x ∉ t ∧ t.Nodup := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp ha with rfl | hat
    · have htail : ∀ l' : List α, a ∉ l' → listSum S (l'.map f) = S.str.zero := by
        intro l'
        induction l' with
        | nil => intro _; rfl
        | cons b t' iht' =>
          intro hnot
          simp only [List.map_cons, listSum]
          have hne : b ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
          have hnot' : a ∉ t' := fun h => hnot (List.mem_cons_of_mem b h)
          rw [hzero b hne, S.str.zero_add, iht' hnot']
      rw [htail t hxt.1, add_zero_s]
    · have hne : x ≠ a := fun h => hxt.1 (h ▸ hat)
      rw [hzero x hne, S.str.zero_add, ih hxt.2 hat]

private theorem grp_inv_mul_cancel (G : Grp) (a b : G.Carrier) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

private theorem grp_mul_inv_cancel (G : Grp) (a b : G.Carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private theorem grp_mul_left_inj (G : Grp) (a x y : G.Carrier) (h : G.mul a x = G.mul a y) :
    x = y := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [grp_inv_mul_cancel, grp_inv_mul_cancel] at h1
  exact h1

private theorem grp_inv_mul_eq (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_mul_left_inj G (G.mul a b)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.mul_one (G.inv G.one)
  rw [G.inv_mul] at h
  exact h.symm

private theorem grp_inv_inv (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a := by
  apply grp_mul_left_inj G (G.inv a)
  rw [G.mul_inv, G.inv_mul]

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hat, ht⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hbt, hba⟩
    exact hat (hinj b a hba ▸ hbt)

private theorem finGrp_sum_shift (G : FinGrp) (S : Semiring) (a : G.Carrier)
    (F : G.Carrier → S.Carrier) :
    listSum S (G.elems.map (fun z => F (G.mul a z))) = listSum S (G.elems.map F) := by
  have hnodup : (G.elems.map (G.mul a)).Nodup :=
    nodup_map_inj (fun x y h => grp_mul_left_inj G.toGrp a x y h) G.nodup_elems
  have hperm : (G.elems.map (G.mul a)).Perm G.elems := by
    rw [List.perm_ext_iff_of_nodup hnodup G.nodup_elems]
    intro w
    constructor
    · intro _; exact G.mem_elems w
    · intro _
      exact List.mem_map.mpr ⟨G.mul (G.inv a) w, G.mem_elems _, grp_mul_inv_cancel G.toGrp a w⟩
  have hmap : (G.elems.map (G.mul a)).map F = G.elems.map (fun z => F (G.mul a z)) := by
    rw [List.map_map]; rfl
  rw [← hmap]
  exact listSum_perm S (hperm.map F)

private def convSemiringOn (G : FinGrp) (S : Semiring) : SemiringOn (G.Carrier → S.Carrier) where
  zero := fun _ => S.str.zero
  add := fun f h x => S.str.add (f x) (h x)
  one := finDelta G S
  mul := finConv G S
  add_assoc := fun f g h => funext fun x => S.str.add_assoc (f x) (g x) (h x)
  add_comm := fun f g => funext fun x => S.str.add_comm (f x) (g x)
  zero_add := fun f => funext fun x => S.str.zero_add (f x)
  mul_assoc := fun f g h => funext fun x => by
    dsimp only [finConv]
    calc
      listSum S (G.elems.map (fun z => S.str.mul
          (listSum S (G.elems.map (fun y => S.str.mul (f y) (g (G.mul (G.inv y) z)))))
          (h (G.mul (G.inv z) x))))
          = listSum S (G.elems.map (fun z =>
              listSum S (G.elems.map (fun y =>
                S.str.mul (S.str.mul (f y) (g (G.mul (G.inv y) z))) (h (G.mul (G.inv z) x)))))) := by
            apply listSum_map_congr
            intro z
            exact listSum_map_mul_right S _ G.elems _
      _   = listSum S (G.elems.map (fun y =>
              listSum S (G.elems.map (fun z =>
                S.str.mul (S.str.mul (f y) (g (G.mul (G.inv y) z))) (h (G.mul (G.inv z) x)))))) :=
            listSum_swap S G.elems G.elems _
      _   = listSum S (G.elems.map (fun y =>
              listSum S (G.elems.map (fun w =>
                S.str.mul (S.str.mul (f y) (g w)) (h (G.mul (G.inv w) (G.mul (G.inv y) x))))))) := by
            apply listSum_map_congr
            intro y
            rw [← finGrp_sum_shift G S y]
            apply listSum_map_congr
            intro w
            rw [grp_inv_mul_cancel G.toGrp y w, grp_inv_mul_eq G.toGrp y w, G.mul_assoc]
      _   = listSum S (G.elems.map (fun y =>
              S.str.mul (f y) (listSum S (G.elems.map (fun w =>
                S.str.mul (g w) (h (G.mul (G.inv w) (G.mul (G.inv y) x)))))))) := by
            apply listSum_map_congr
            intro y
            rw [listSum_map_mul_left S (f y) G.elems]
            apply listSum_map_congr
            intro w
            exact S.str.mul_assoc (f y) (g w) _
  one_mul := fun f => funext fun x => by
    dsimp only [finConv, finDelta]
    rw [listSum_single S G.elems G.nodup_elems G.one (G.mem_elems G.one)]
    · cases G.decEq G.one G.one with
      | isTrue _ => rw [S.str.one_mul, grp_inv_one G.toGrp, G.one_mul]
      | isFalse hne => exact False.elim (hne rfl)
    · intro y hy
      cases G.decEq y G.one with
      | isTrue heq => exact False.elim (hy heq)
      | isFalse _ => exact S.str.zero_mul _
  mul_one := fun f => funext fun x => by
    dsimp only [finConv, finDelta]
    rw [listSum_single S G.elems G.nodup_elems x (G.mem_elems x)]
    · cases G.decEq (G.mul (G.inv x) x) G.one with
      | isTrue _ => exact S.str.mul_one (f x)
      | isFalse hne => exact False.elim (hne (G.inv_mul x))
    · intro y hy
      cases G.decEq (G.mul (G.inv y) x) G.one with
      | isTrue heq =>
        have hxy : x = y := by
          have h1 := congrArg (G.mul y) heq
          rw [grp_mul_inv_cancel G.toGrp y x, G.mul_one] at h1
          exact h1
        exact False.elim (hy hxy.symm)
      | isFalse _ => exact S.str.mul_zero _
  zero_mul := fun f => funext fun x => by
    dsimp only [finConv]
    rw [listSum_map_congr S G.elems _ (fun _ => S.str.zero) (fun _ => S.str.zero_mul _)]
    exact listSum_map_zero S G.elems
  mul_zero := fun f => funext fun x => by
    dsimp only [finConv]
    rw [listSum_map_congr S G.elems _ (fun _ => S.str.zero) (fun _ => S.str.mul_zero _)]
    exact listSum_map_zero S G.elems
  left_distrib := fun f g h => funext fun x => by
    dsimp only [finConv]
    rw [← listSum_map_add S G.elems]
    apply listSum_map_congr
    intro y
    exact S.str.left_distrib (f y) _ _
  right_distrib := fun f g h => funext fun x => by
    dsimp only [finConv]
    rw [← listSum_map_add S G.elems]
    apply listSum_map_congr
    intro y
    exact S.str.right_distrib (f y) (g y) _

/-! ### Part 2: Pillar 2 — Positive-Characteristic & `ℤ/nℤ` Haar Measure Obstructions -/

private theorem meas_partition_torsion (G : Grp) (S : Semiring) (μ : LeftInvMeasure G S)
    (n : Nat) (htors : ∀ s : S.Carrier, nsmul S n s = S.str.zero)
    (A B : G.Carrier → Prop) (g : Fin n → G.Carrier)
    (hdisj : ∀ i j : Fin n, i ≠ j → ∀ x, ¬ (B (G.mul (G.inv (g i)) x) ∧ B (G.mul (G.inv (g j)) x)))
    (hcov : ∀ x, A x ↔ ∃ i : Fin n, B (G.mul (G.inv (g i)) x)) :
    μ.meas A = S.str.zero := by
  have hstep : ∀ k : Nat, k ≤ n →
      μ.meas (fun x => ∃ i : Fin n, i.val < k ∧ B (G.mul (G.inv (g i)) x)) =
        nsmul S k (μ.meas B) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hEq : (fun x => ∃ i : Fin n, i.val < 0 ∧ B (G.mul (G.inv (g i)) x)) =
          (fun _ => False) := by
        funext x
        apply propext
        exact ⟨fun ⟨i, hi, _⟩ => False.elim (Nat.not_lt_zero i.val hi), False.elim⟩
      rw [hEq]
      exact μ.meas_empty
    | succ k ih =>
      intro hkn
      have hlt : k < n := Nat.lt_of_succ_le hkn
      let ik : Fin n := ⟨k, hlt⟩
      have hEq : (fun x => ∃ i : Fin n, i.val < k + 1 ∧ B (G.mul (G.inv (g i)) x)) =
          (fun x => (∃ i : Fin n, i.val < k ∧ B (G.mul (G.inv (g i)) x)) ∨
            B (G.mul (G.inv (g ik)) x)) := by
        funext x
        apply propext
        constructor
        · rintro ⟨i, hi, hBi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heq
          · exact Or.inl ⟨i, hlt', hBi⟩
          · have hik : i = ik := Fin.ext heq
            exact Or.inr (hik ▸ hBi)
        · rintro (⟨i, hi, hBi⟩ | hBk)
          · exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self k), hBi⟩
          · exact ⟨ik, Nat.lt_succ_self k, hBk⟩
      rw [hEq, μ.meas_union_disj]
      · rw [ih (Nat.le_of_lt hlt), μ.meas_left_inv (g ik) B]
        rfl
      · intro x ⟨⟨i, hi, hBi⟩, hBk⟩
        have hne : i ≠ ik := fun heq => Nat.ne_of_lt hi (congrArg Fin.val heq)
        exact hdisj i ik hne x ⟨hBi, hBk⟩
  have hA : A = (fun x => ∃ i : Fin n, i.val < n ∧ B (G.mul (G.inv (g i)) x)) := by
    funext x
    apply propext
    exact ⟨fun hx => let ⟨i, hi⟩ := (hcov x).mp hx; ⟨i, i.isLt, hi⟩,
      fun ⟨i, _, hi⟩ => (hcov x).mpr ⟨i, hi⟩⟩
  rw [hA, hstep n (Nat.le_refl n), htors (μ.meas B)]

private theorem zmod_nsmul_val (n k : Nat) (s : Fin (n + 1)) :
    (nsmul (zmodSemiring n) k s).val = (k * s.val) % (n + 1) := by
  induction k with
  | zero =>
    dsimp only [nsmul, zmodSemiring, zmodSemiringOn]
    rw [Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
    change ((nsmul (zmodSemiring n) k s).val + s.val) % (n + 1) = (k + 1) * s.val % (n + 1)
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

private theorem zmod_torsion (n : Nat) (s : Fin (n + 1)) :
    nsmul (zmodSemiring n) (n + 1) s = (zmodSemiring n).str.zero := by
  apply Fin.ext
  rw [zmod_nsmul_val]
  exact Nat.mul_mod_right (n + 1) s.val

private theorem zmod_int_univ_zero (n : Nat) (μ : LeftInvMeasure intAddGrp (zmodSemiring n)) :
    μ.meas (fun _ => True) = (zmodSemiring n).str.zero := by
  let m : Int := (n + 1 : Nat)
  have hm_pos : (0 : Int) < m := by omega
  let B : Int → Prop := fun x => x % m = 0
  let g : Fin (n + 1) → Int := fun i => (i.val : Int)
  apply meas_partition_torsion intAddGrp (zmodSemiring n) μ (n + 1) (zmod_torsion n)
    (fun _ => True) B g
  · intro i j hij (x : Int) ⟨hi, hj⟩
    dsimp only [B, g, intAddGrp] at hi hj
    have hdiff : (Int.add (Int.neg (i.val : Int)) x - Int.add (Int.neg (j.val : Int)) x) % m = 0 := by
      rw [Int.sub_emod, hi, hj, Int.sub_self, Int.zero_emod]
    have hsimp : Int.add (Int.neg (i.val : Int)) x - Int.add (Int.neg (j.val : Int)) x =
        (j.val : Int) - (i.val : Int) := by
      change (-(i.val : Int) + x) - (-(j.val : Int) + x) = (j.val : Int) - (i.val : Int)
      omega
    rw [hsimp] at hdiff
    have heq_mod : (j.val : Int) % m = (i.val : Int) % m :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hdiff
    have hj_mod : (j.val : Int) % m = (j.val : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg j.val) (Int.ofNat_lt.mpr j.isLt)
    have hi_mod : (i.val : Int) % m = (i.val : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg i.val) (Int.ofNat_lt.mpr i.isLt)
    rw [hj_mod, hi_mod] at heq_mod
    exact hij (Fin.ext (Int.ofNat.inj heq_mod).symm)
  · intro (x : Int)
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    have hr_nonneg : 0 ≤ x % m := Int.emod_nonneg x (Int.ne_of_gt hm_pos)
    have hr_lt : x % m < m := Int.emod_lt_of_pos x hm_pos
    let r : Nat := (x % m).toNat
    have hr_cast : (r : Int) = x % m := Int.toNat_of_nonneg hr_nonneg
    have hr_lt_nat : r < n + 1 := Int.ofNat_lt.mp (hr_cast.symm ▸ hr_lt)
    refine ⟨⟨r, hr_lt_nat⟩, ?_⟩
    dsimp only [B, g, intAddGrp]
    have hsub : Int.add (Int.neg (r : Int)) x = x - x % m := by
      change -(r : Int) + x = x - x % m
      omega
    rw [hsub, Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]

/-! ### Part 3: Pillar 3 — Idempotent Characterization & Boolean Minkowski Convolution -/

private theorem idemp_of_indicator_measure (G : Grp) (S : Semiring) (g1 g2 : G.Carrier)
    (hne : g1 ≠ g2) (hμ : ∃ μ : LeftInvMeasure G S, ∀ A, (∃ x, A x) → μ.meas A = S.str.one) :
    S.str.add S.str.one S.str.one = S.str.one ∧ ∀ s : S.Carrier, S.str.add s s = s := by
  rcases hμ with ⟨μ, hind⟩
  let A : G.Carrier → Prop := fun x => x = g1
  let B : G.Carrier → Prop := fun x => x = g2
  have h11 : S.str.add S.str.one S.str.one = S.str.one := by
    have hdisj : ∀ x, ¬ (A x ∧ B x) := fun x ⟨h1, h2⟩ => hne (h1.symm.trans h2)
    have hU := μ.meas_union_disj A B hdisj
    rw [hind A ⟨g1, rfl⟩, hind B ⟨g2, rfl⟩, hind (fun x => A x ∨ B x) ⟨g1, Or.inl rfl⟩] at hU
    exact hU.symm
  refine ⟨h11, fun s => ?_⟩
  calc
    S.str.add s s = S.str.add (S.str.mul S.str.one s) (S.str.mul S.str.one s) := by
      rw [S.str.one_mul]
    _ = S.str.mul (S.str.add S.str.one S.str.one) s := (S.str.right_distrib _ _ _).symm
    _ = s := by rw [h11, S.str.one_mul]

private theorem indicator_measure_of_idemp (G : Grp) (S : Semiring)
    (h11 : S.str.add S.str.one S.str.one = S.str.one) :
    ∃ μ : List G.Carrier → S.Carrier,
      μ [] = S.str.zero ∧
      (∀ (x : G.Carrier) (l : List G.Carrier), μ (x :: l) = S.str.one) ∧
      (∀ (A B : List G.Carrier), μ (A ++ B) = S.str.add (μ A) (μ B)) ∧
      (∀ (g : G.Carrier) (A : List G.Carrier), μ (A.map (G.mul g)) = μ A) := by
  let μ : List G.Carrier → S.Carrier := fun l =>
    match l with
    | [] => S.str.zero
    | _ :: _ => S.str.one
  refine ⟨μ, rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro A B
    cases A with
    | nil => exact (S.str.zero_add _).symm
    | cons a t =>
      cases B with
      | nil => exact (add_zero_s S S.str.one).symm
      | cons b s => exact h11.symm
  · intro g A
    cases A <;> rfl

private theorem boolConv_minkowski (G : Grp) (X Y Z : G.Carrier → Prop) :
    (∀ z, boolConv G X Y z ↔ minkowskiProd G X Y z) ∧
    (∀ z, boolConv G (boolConv G X Y) Z z ↔ boolConv G X (boolConv G Y Z) z) ∧
    (∀ z, boolConv G (fun x => x = G.one) X z ↔ X z) ∧
    (∀ z, boolConv G X (fun x => x = G.one) z ↔ X z) ∧
    (∀ z, boolConv G (fun _ => False) X z ↔ False) ∧
    (∀ (I : Type) (F : I → G.Carrier → Prop) (z : G.Carrier),
      boolConv G X (fun y => ∃ i : I, F i y) z ↔ ∃ i : I, boolConv G X (F i) z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨y, hXy, hYz⟩
      exact ⟨y, G.mul (G.inv y) z, hXy, hYz, grp_mul_inv_cancel G y z⟩
    · rintro ⟨a, b, hXa, hYb, hab⟩
      refine ⟨a, hXa, ?_⟩
      rw [← hab, grp_inv_mul_cancel G a b]
      exact hYb
  · intro z
    constructor
    · rintro ⟨u, ⟨y, hXy, hYu⟩, hZz⟩
      refine ⟨y, hXy, G.mul (G.inv y) u, hYu, ?_⟩
      rw [grp_inv_mul_eq G (G.inv y) u, grp_inv_inv G y, G.mul_assoc, grp_mul_inv_cancel G y z]
      exact hZz
    · rintro ⟨y, hXy, w, hYw, hZw⟩
      refine ⟨G.mul y w, ⟨y, hXy, ?_⟩, ?_⟩
      · rw [grp_inv_mul_cancel G y w]; exact hYw
      · rw [grp_inv_mul_eq G y w, G.mul_assoc]; exact hZw
  · intro z
    constructor
    · rintro ⟨y, rfl, hXz⟩
      rw [grp_inv_one G, G.one_mul] at hXz
      exact hXz
    · intro hXz
      refine ⟨G.one, rfl, ?_⟩
      rw [grp_inv_one G, G.one_mul]
      exact hXz
  · intro z
    constructor
    · rintro ⟨y, hXy, hyz⟩
      have hzy : z = y := by
        have h := congrArg (G.mul y) hyz
        rw [grp_mul_inv_cancel G y z, G.mul_one] at h
        exact h
      exact hzy ▸ hXy
    · intro hXz
      exact ⟨z, hXz, G.inv_mul z⟩
  · intro z
    exact ⟨fun ⟨_, h, _⟩ => h, False.elim⟩
  · intro I F z
    constructor
    · rintro ⟨y, hXy, i, hFi⟩
      exact ⟨i, y, hXy, hFi⟩
    · rintro ⟨i, y, hXy, hFi⟩
      exact ⟨y, hXy, i, hFi⟩

/-! ### Part 4: Pillar 4 — Tropical `(max, +)` Semiring & Monotone Convolution -/

private theorem int_max_assoc (a b c : Int) : max (max a b) c = max a (max b c) := by omega

private theorem int_max_comm (a b : Int) : max a b = max b a := by omega

private theorem int_add_max (a b c : Int) : a + max b c = max (a + b) (a + c) := by omega

private theorem int_max_add (a b c : Int) : max a b + c = max (a + c) (b + c) := by omega

private def tropSemiringOn : SemiringOn (Option Int) where
  zero := none
  add := tropAdd
  one := some 0
  mul := tropMul
  add_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> dsimp only [tropAdd] <;> try rfl
    exact congrArg some (int_max_assoc _ _ _)
  add_comm := fun a b => by
    cases a <;> cases b <;> dsimp only [tropAdd] <;> try rfl
    exact congrArg some (int_max_comm _ _)
  zero_add := fun _ => rfl
  mul_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> dsimp only [tropMul] <;> try rfl
    exact congrArg some (Int.add_assoc _ _ _)
  one_mul := fun a => by
    cases a <;> dsimp only [tropMul] <;> try rfl
    exact congrArg some (Int.zero_add _)
  mul_one := fun a => by
    cases a <;> dsimp only [tropMul] <;> try rfl
    exact congrArg some (Int.add_zero _)
  zero_mul := fun _ => rfl
  mul_zero := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by
    cases a <;> cases b <;> cases c <;> dsimp only [tropAdd, tropMul] <;> try rfl
    exact congrArg some (int_add_max _ _ _)
  right_distrib := fun a b c => by
    cases a <;> cases b <;> cases c <;> dsimp only [tropAdd, tropMul] <;> try rfl
    exact congrArg some (int_max_add _ _ _)

private theorem tropLe_add {a1 a2 b1 b2 : Option Int}
    (ha : tropLe a1 a2) (hb : tropLe b1 b2) :
    tropLe (tropAdd a1 b1) (tropAdd a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    dsimp only [tropLe, tropAdd] at ha hb ⊢ <;>
    first | exact trivial | exact False.elim ha | exact False.elim hb | omega

private theorem tropLe_mul {a1 a2 b1 b2 : Option Int}
    (ha : tropLe a1 a2) (hb : tropLe b1 b2) :
    tropLe (tropMul a1 b1) (tropMul a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    dsimp only [tropLe, tropMul] at ha hb ⊢ <;>
    first | exact trivial | exact False.elim ha | exact False.elim hb | omega

private theorem tropLe_listSum {α : Type} (l : List α) (f g : α → Option Int)
    (h : ∀ x, tropLe (f x) (g x)) :
    tropLe (listSum ⟨Option Int, tropSemiringOn⟩ (l.map f))
      (listSum ⟨Option Int, tropSemiringOn⟩ (l.map g)) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    dsimp only [List.map_cons, listSum, tropSemiringOn]
    exact tropLe_add (h a) ih

private theorem trop_conv_mono (G : FinGrp) (f1 f2 h1 h2 : G.Carrier → Option Int)
    (hf : ∀ x, tropLe (f1 x) (f2 x)) (hh : ∀ x, tropLe (h1 x) (h2 x)) (x : G.Carrier) :
    tropLe (finConv G ⟨Option Int, tropSemiringOn⟩ f1 h1 x)
      (finConv G ⟨Option Int, tropSemiringOn⟩ f2 h2 x) :=
  tropLe_listSum G.elems _ _ (fun y => tropLe_mul (hf y) (hh (G.mul (G.inv y) x)))

/-! ### Final Proof of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_18338.main :=
  ⟨fun G S => ⟨convSemiringOn G S, rfl, rfl, rfl, rfl⟩,
   ⟨meas_partition_torsion, zmod_int_univ_zero⟩,
   ⟨idemp_of_indicator_measure, indicator_measure_of_idemp, boolConv_minkowski⟩,
   ⟨tropSemiringOn, rfl, rfl, rfl, rfl, rfl, trop_conv_mono⟩⟩
