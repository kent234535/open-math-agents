import OMAStatements.S_mo_409818

namespace OMA.S_mo_409818

/-! ## 1. Basic Field Algebra -/

private theorem field_add_zero (k : FieldData) (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

private theorem field_add_neg (k : FieldData) (a : k.Carrier) : k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.neg_add]

private theorem field_add_left_cancel (k : FieldData) {a b c : k.Carrier}
    (h : k.add a b = k.add a c) : b = c := by
  have h1 := congrArg (k.add (k.neg a)) h
  rw [← k.add_assoc, ← k.add_assoc, k.neg_add, k.zero_add, k.zero_add] at h1
  exact h1

private theorem field_neg_unique (k : FieldData) {a b : k.Carrier}
    (h : k.add a b = k.zero) : b = k.neg a := by
  apply field_add_left_cancel k (a := a)
  rw [h, field_add_neg]

private theorem field_neg_zero (k : FieldData) : k.neg k.zero = k.zero :=
  (field_neg_unique k (k.zero_add k.zero)).symm

private theorem field_neg_neg (k : FieldData) (a : k.Carrier) : k.neg (k.neg a) = a :=
  (field_neg_unique k (k.neg_add a)).symm

private theorem field_neg_eq_zero (k : FieldData) {a : k.Carrier}
    (h : k.neg a = k.zero) : a = k.zero := by
  have h1 := congrArg k.neg h
  rw [field_neg_neg, field_neg_zero] at h1
  exact h1

private theorem field_mul_zero (k : FieldData) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  apply field_add_left_cancel k (a := k.mul a k.zero)
  rw [← k.left_distrib, k.zero_add, field_add_zero]

private theorem field_zero_mul (k : FieldData) (a : k.Carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, field_mul_zero]

private theorem field_mul_neg (k : FieldData) (a b : k.Carrier) :
    k.mul a (k.neg b) = k.neg (k.mul a b) := by
  apply field_neg_unique k
  rw [← k.left_distrib, field_add_neg, field_mul_zero]

private theorem field_neg_mul (k : FieldData) (a b : k.Carrier) :
    k.mul (k.neg a) b = k.neg (k.mul a b) := by
  rw [k.mul_comm, field_mul_neg, k.mul_comm]

private theorem field_inv_mul (k : FieldData) {a : k.Carrier} (ha : a ≠ k.zero) :
    k.mul (k.inv a) a = k.one := by
  rw [k.mul_comm, k.mul_inv a ha]

private theorem field_linear_sol_iff (k : FieldData) {a : k.Carrier} (ha : a ≠ k.zero)
    (b x : k.Carrier) :
    k.add (k.mul a x) b = k.zero ↔ x = k.mul (k.inv a) (k.neg b) := by
  constructor
  · intro h
    have h1 : k.mul a x = k.neg b := by
      apply field_neg_unique k
      rw [k.add_comm]
      exact h
    have h2 := congrArg (k.mul (k.inv a)) h1
    rw [← k.mul_assoc, field_inv_mul k ha, k.one_mul] at h2
    exact h2
  · intro hx
    rw [hx, ← k.mul_assoc, k.mul_inv a ha, k.one_mul, k.neg_add]

/-! ## 2. Part 1 & Part 2: Homogeneity and Smoothness Over `Spec Z` -/

private theorem field_mul_scale (k : FieldData) (s a b : k.Carrier) :
    k.mul (k.mul s a) (k.mul s b) = k.mul (k.mul s s) (k.mul a b) := by
  rw [k.mul_assoc, ← k.mul_assoc a s b, k.mul_comm a s, k.mul_assoc s a b, ← k.mul_assoc]

private theorem plucker_homogeneous (k : FieldData) (s : k.Carrier) (v : Vec6 k) :
    pluckerPoly k (scaleVec6 k s v) = k.mul (k.mul s s) (pluckerPoly k v) := by
  simp only [pluckerPoly, scaleVec6]
  rw [field_mul_scale, field_mul_scale, field_mul_scale,
      k.left_distrib, k.left_distrib, field_mul_neg]

private theorem plucker_smooth (k : FieldData) (v : Vec6 k) :
    pluckerGrad k v = zeroVec6 k ↔ v = zeroVec6 k := by
  cases v with
  | mk x0 x1 x2 x3 x4 x5 =>
    simp only [pluckerGrad, zeroVec6, Vec6.mk.injEq]
    constructor
    · rintro ⟨h5, h4, h3, h2, h1, h0⟩
      exact ⟨h0, field_neg_eq_zero k h1, h2, h3, field_neg_eq_zero k h4, h5⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      rw [h0, h1, h2, h3, h4, h5, field_neg_zero]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Part 3: Exact Finite-Field Point Count of `Q_4` -/

private theorem list_length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha : (f a).length = c := h a (by simp)
    have ht : (t.flatMap f).length = t.length * c := ih (fun b hb => h b (by simp [hb]))
    rw [ha, ht, Nat.succ_mul, Nat.add_comm]

private theorem list_length_flatMap_one_special {α β : Type} (l : List α) (f : α → List β)
    (v : α) (hnodup : l.Nodup) (hv : v ∈ l) (c0 c1 : Nat)
    (h0 : (f v).length = c0) (h1 : ∀ a ∈ l, a ≠ v → (f a).length = c1) :
    (l.flatMap f).length = c0 + (l.length - 1) * c1 := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    simp only [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hat, htnodup⟩
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    simp only [List.mem_cons] at hv
    cases hv with
    | inl hav =>
      subst hav
      have ht : (t.flatMap f).length = t.length * c1 := by
        apply list_length_flatMap_const
        intro b hb
        apply h1 b (by simp [hb])
        intro hbv
        exact hat (hbv ▸ hb)
      rw [h0, ht, Nat.add_sub_cancel]
    | inr hvt =>
      have hav : a ≠ v := fun h => hat (h ▸ hvt)
      have ha : (f a).length = c1 := h1 a (by simp) hav
      have ht := ih htnodup hvt (fun b hb hbv => h1 b (by simp [hb]) hbv)
      have hpos : 1 ≤ t.length := by
        cases t with
        | nil => cases hvt
        | cons _ _ => simp
      rw [ha, ht]
      have hsub : (t.length + 1 - 1) * c1 = c1 + (t.length - 1) * c1 := by
        have hlen : t.length = (t.length - 1) + 1 := by omega
        calc
          (t.length + 1 - 1) * c1 = t.length * c1 := by rw [Nat.add_sub_cancel]
          _ = ((t.length - 1) + 1) * c1 := by rw [← hlen]
          _ = (t.length - 1) * c1 + c1 := Nat.succ_mul (t.length - 1) c1
          _ = c1 + (t.length - 1) * c1 := Nat.add_comm _ _
      rw [hsub]
      omega

private theorem list_filter_singleton {α : Type} (l : List α) (p : α → Bool) (v : α)
    (hnodup : l.Nodup) (hv : v ∈ l) (hiff : ∀ x, p x = true ↔ x = v) :
    (l.filter p).length = 1 := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    simp only [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hat, htnodup⟩
    simp only [List.mem_cons] at hv
    cases hv with
    | inl hav =>
      subst hav
      have hpa : p v = true := (hiff v).mpr rfl
      have htf : t.filter p = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb hpb
        have hba : b = v := (hiff b).mp hpb
        exact hat (hba ▸ hb)
      simp [hpa, htf]
    | inr hvt =>
      have hav : a ≠ v := fun h => hat (h ▸ hvt)
      have hpa : p a = false := by
        cases h : p a with
        | false => rfl
        | true => exact False.elim (hav ((hiff a).mp h))
      simp [hpa, ih htnodup hvt]

private theorem list_filter_true {α : Type} (l : List α) (p : α → Bool)
    (ht : ∀ x ∈ l, p x = true) : (l.filter p).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [ht a (by simp), ih (fun b hb => ht b (by simp [hb]))]

private theorem list_filter_false {α : Type} (l : List α) (p : α → Bool)
    (hf : ∀ x ∈ l, p x = false) : (l.filter p).length = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [hf a (by simp), ih (fun b hb => hf b (by simp [hb]))]

private theorem list_length_ge_two {α : Type} (l : List α) {a b : α}
    (hnodup : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  cases l with
  | nil => cases ha
  | cons x t =>
    simp only [List.nodup_cons] at hnodup
    simp only [List.mem_cons] at ha hb
    cases t with
    | nil =>
      simp only [List.not_mem_nil, or_false] at ha hb
      exact False.elim (hab (ha.trans hb.symm))
    | cons y rest =>
      simp

private theorem plucker_inner_count_x0_ne (F : FiniteFieldData)
    {x0 : F.field.Carrier} (hx0 : x0 ≠ F.field.zero) (x1 x2 : F.field.Carrier) :
    (F.elems.flatMap fun x3 =>
      F.elems.flatMap fun x4 =>
        F.elems.filter fun x5 =>
          F.beq (pluckerPoly F.field ⟨x0, x1, x2, x3, x4, x5⟩) F.field.zero).length =
      F.elems.length * F.elems.length := by
  rw [list_length_flatMap_const F.elems _ F.elems.length]
  intro x3 _
  rw [list_length_flatMap_const F.elems _ 1]
  · exact Nat.mul_one _
  · intro x4 _
    let b := F.field.add (F.field.neg (F.field.mul x1 x4)) (F.field.mul x2 x3)
    apply list_filter_singleton F.elems _ (F.field.mul (F.field.inv x0) (F.field.neg b))
      F.elems_nodup (F.elems_complete _)
    intro x5
    rw [F.beq_iff]
    simp only [pluckerPoly]
    rw [F.field.add_assoc]
    exact field_linear_sol_iff F.field hx0 b x5

private theorem plucker_inner_count_x1_ne (F : FiniteFieldData)
    {x1 : F.field.Carrier} (hx1 : x1 ≠ F.field.zero) (x2 : F.field.Carrier) :
    (F.elems.flatMap fun x3 =>
      F.elems.flatMap fun x4 =>
        F.elems.filter fun x5 =>
          F.beq (pluckerPoly F.field ⟨F.field.zero, x1, x2, x3, x4, x5⟩) F.field.zero).length =
      F.elems.length * F.elems.length := by
  rw [list_length_flatMap_const F.elems _ F.elems.length]
  intro x3 _
  let v4 := F.field.mul (F.field.inv x1) (F.field.mul x2 x3)
  have hv4_iff : ∀ x4 : F.field.Carrier,
      F.field.add (F.field.neg (F.field.mul x1 x4)) (F.field.mul x2 x3) = F.field.zero ↔ x4 = v4 := by
    intro x4
    have hneg : F.field.neg (F.field.mul x1 x4) = F.field.mul x1 (F.field.neg x4) :=
      (field_mul_neg F.field x1 x4).symm
    rw [hneg, field_linear_sol_iff F.field hx1 (F.field.mul x2 x3) (F.field.neg x4)]
    constructor
    · intro h
      have h1 := congrArg F.field.neg h
      rw [field_neg_neg, ← field_mul_neg, field_neg_neg] at h1
      exact h1
    · intro h
      rw [h, ← field_mul_neg, ← field_mul_neg]
  have hrow : (F.elems.flatMap fun x4 =>
      F.elems.filter fun x5 =>
        F.beq (pluckerPoly F.field ⟨F.field.zero, x1, x2, x3, x4, x5⟩) F.field.zero).length =
      F.elems.length + (F.elems.length - 1) * 0 := by
    apply list_length_flatMap_one_special F.elems _ v4 F.elems_nodup (F.elems_complete v4)
    · apply list_filter_true
      intro x5 _
      rw [F.beq_iff]
      simp only [pluckerPoly, field_zero_mul, F.field.zero_add]
      exact (hv4_iff v4).mpr rfl
    · intro x4 _ hx4
      apply list_filter_false
      intro x5 _
      cases h : F.beq (pluckerPoly F.field ⟨F.field.zero, x1, x2, x3, x4, x5⟩) F.field.zero with
      | false => rfl
      | true =>
        have h0 := (F.beq_iff _ _).mp h
        simp only [pluckerPoly, field_zero_mul, F.field.zero_add] at h0
        exact False.elim (hx4 ((hv4_iff x4).mp h0))
  rw [hrow, Nat.mul_zero, Nat.add_zero]

private theorem plucker_inner_count_x2_ne (F : FiniteFieldData)
    {x2 : F.field.Carrier} (hx2 : x2 ≠ F.field.zero) :
    (F.elems.flatMap fun x3 =>
      F.elems.flatMap fun x4 =>
        F.elems.filter fun x5 =>
          F.beq (pluckerPoly F.field ⟨F.field.zero, F.field.zero, x2, x3, x4, x5⟩)
            F.field.zero).length =
      F.elems.length * F.elems.length := by
  have hrow : (F.elems.flatMap fun x3 =>
      F.elems.flatMap fun x4 =>
        F.elems.filter fun x5 =>
          F.beq (pluckerPoly F.field ⟨F.field.zero, F.field.zero, x2, x3, x4, x5⟩)
            F.field.zero).length =
      F.elems.length * F.elems.length + (F.elems.length - 1) * 0 := by
    apply list_length_flatMap_one_special F.elems _ F.field.zero F.elems_nodup (F.elems_complete _)
    · rw [list_length_flatMap_const F.elems _ F.elems.length]
      intro x4 _
      apply list_filter_true
      intro x5 _
      rw [F.beq_iff]
      simp only [pluckerPoly, field_zero_mul, field_mul_zero, field_neg_zero, F.field.zero_add]
    · intro x3 _ hx3
      rw [list_length_flatMap_const F.elems _ 0]
      · exact Nat.mul_zero _
      · intro x4 _
        apply list_filter_false
        intro x5 _
        cases h : F.beq (pluckerPoly F.field ⟨F.field.zero, F.field.zero, x2, x3, x4, x5⟩)
            F.field.zero with
        | false => rfl
        | true =>
          have h0 := (F.beq_iff _ _).mp h
          simp only [pluckerPoly, field_zero_mul, field_neg_zero, F.field.zero_add] at h0
          have h1 := congrArg (F.field.mul (F.field.inv x2)) h0
          rw [← F.field.mul_assoc, field_inv_mul F.field hx2, F.field.one_mul, field_mul_zero] at h1
          exact False.elim (hx3 h1)
  rw [hrow, Nat.mul_zero, Nat.add_zero]

private theorem plucker_inner_count_zero (F : FiniteFieldData) :
    (F.elems.flatMap fun x3 =>
      F.elems.flatMap fun x4 =>
        F.elems.filter fun x5 =>
          F.beq (pluckerPoly F.field ⟨F.field.zero, F.field.zero, F.field.zero, x3, x4, x5⟩)
            F.field.zero).length =
      F.elems.length * (F.elems.length * F.elems.length) := by
  rw [list_length_flatMap_const F.elems _ (F.elems.length * F.elems.length)]
  intro x3 _
  rw [list_length_flatMap_const F.elems _ F.elems.length]
  intro x4 _
  apply list_filter_true
  intro x5 _
  rw [F.beq_iff]
  simp only [pluckerPoly, field_zero_mul, field_neg_zero, F.field.zero_add]

private theorem plucker_nat_identities (q : Nat) (hq : 2 ≤ q) :
    q * (q * q) + (q - 1) * (q * q) + (q - 1) * (q * (q * q)) +
        (q - 1) * (q * (q * (q * q))) =
      q ^ 3 + (q ^ 3 - 1) * q ^ 2 ∧
    q ^ 3 + (q ^ 3 - 1) * q ^ 2 - 1 = (q - 1) * pluckerProjPoly q := by
  have h2 : q ^ 2 = q * q := by simp [Nat.pow_succ]
  have h3 : q ^ 3 = q * (q * q) := by simp [Nat.pow_succ, Nat.mul_assoc]
  have h4 : q ^ 4 = q * (q * (q * q)) := by simp [Nat.pow_succ, Nat.mul_assoc]
  have hq3_pos : 1 ≤ q ^ 3 := by
    rw [h3]
    have hq1 : 1 ≤ q := by omega
    exact Nat.mul_pos hq1 (Nat.mul_pos hq1 hq1)
  have hgeom : (q - 1) * (1 + q + q * q) = q ^ 3 - 1 := by
    have hq1 : 1 ≤ q := by omega
    have hsub : q - 1 + 1 = q := Nat.sub_add_cancel hq1
    apply Nat.add_right_cancel (m := 1)
    rw [Nat.sub_add_cancel hq3_pos]
    have hl : (q - 1) * (1 + q + q * q) + (1 + q + q * q) = q * (1 + q + q * q) := by
      calc
        (q - 1) * (1 + q + q * q) + (1 + q + q * q)
            = (q - 1 + 1) * (1 + q + q * q) := by rw [Nat.add_mul, Nat.one_mul]
        _ = q * (1 + q + q * q) := by rw [hsub]
    have hr : q * (1 + q + q * q) = q + q * q + q ^ 3 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, h3]
    omega
  have hfactor : (q - 1) * (q * q) + (q - 1) * (q * (q * q)) +
      (q - 1) * (q * (q * (q * q))) = (q ^ 3 - 1) * q ^ 2 := by
    calc
      (q - 1) * (q * q) + (q - 1) * (q * (q * q)) + (q - 1) * (q * (q * (q * q)))
          = (q - 1) * (1 * (q * q) + q * (q * q) + (q * q) * (q * q)) := by
            rw [Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
      _ = (q - 1) * ((1 + q + q * q) * (q * q)) := by
            rw [Nat.add_mul, Nat.add_mul]
      _ = ((q - 1) * (1 + q + q * q)) * (q * q) := (Nat.mul_assoc _ _ _).symm
      _ = (q ^ 3 - 1) * q ^ 2 := by rw [hgeom, h2]
  constructor
  · rw [← hfactor, h3]; omega
  · have hpoly : (1 + q + q * q) * (1 + q * q) = pluckerProjPoly q := by
      rw [pluckerProjPoly, h4, h3, h2]
      have h1 : (1 + q + q * q) * (1 + q * q) =
          (1 + q + q * q) + (1 + q + q * q) * (q * q) := by
        rw [Nat.mul_add, Nat.mul_one]
      have h2' : (1 + q + q * q) * (q * q) =
          q * q + q * (q * q) + q * (q * (q * q)) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [h1, h2']
      omega
    calc
      q ^ 3 + (q ^ 3 - 1) * q ^ 2 - 1
          = (q ^ 3 - 1) + (q ^ 3 - 1) * q ^ 2 := by omega
      _ = (q ^ 3 - 1) * (1 + q * q) := by rw [Nat.mul_add, Nat.mul_one, h2]
      _ = ((q - 1) * (1 + q + q * q)) * (1 + q * q) := by rw [← hgeom]
      _ = (q - 1) * ((1 + q + q * q) * (1 + q * q)) := Nat.mul_assoc _ _ _
      _ = (q - 1) * pluckerProjPoly q := by rw [hpoly]

private theorem plucker_finite_field_count (F : FiniteFieldData) :
    2 ≤ F.elems.length ∧
    pluckerAffineCount F =
      F.elems.length ^ 3 + (F.elems.length ^ 3 - 1) * F.elems.length ^ 2 ∧
    pluckerAffineCount F - 1 =
      (F.elems.length - 1) * pluckerProjPoly F.elems.length := by
  have hq2 : 2 ≤ F.elems.length :=
    list_length_ge_two F.elems F.elems_nodup (F.elems_complete F.field.one)
      (F.elems_complete F.field.zero) F.field.one_ne_zero
  let q := F.elems.length
  have haff : pluckerAffineCount F =
      q * (q * q) + (q - 1) * (q * q) + (q - 1) * (q * (q * q)) +
        (q - 1) * (q * (q * (q * q))) := by
    unfold pluckerAffineCount
    rw [list_length_flatMap_one_special F.elems _ F.field.zero F.elems_nodup (F.elems_complete _)
          (q * (q * q) + (q - 1) * (q * q) + (q - 1) * (q * (q * q)))
          (q * (q * (q * q)))]
    · rw [list_length_flatMap_one_special F.elems _ F.field.zero F.elems_nodup (F.elems_complete _)
            (q * (q * q) + (q - 1) * (q * q))
            (q * (q * q))]
      · rw [list_length_flatMap_one_special F.elems _ F.field.zero F.elems_nodup (F.elems_complete _)
              (q * (q * q)) (q * q)]
        · exact plucker_inner_count_zero F
        · intro x2 _ hx2
          exact plucker_inner_count_x2_ne F hx2
      · intro x1 _ hx1
        rw [list_length_flatMap_const F.elems _ (q * q)]
        intro x2 _
        exact plucker_inner_count_x1_ne F hx1 x2
    · intro x0 _ hx0
      rw [list_length_flatMap_const F.elems _ (q * (q * q))]
      intro x1 _
      rw [list_length_flatMap_const F.elems _ (q * q)]
      intro x2 _
      exact plucker_inner_count_x0_ne F hx0 x1 x2
  rcases plucker_nat_identities q hq2 with ⟨hid1, hid2⟩
  refine ⟨hq2, ?_, ?_⟩
  · rw [haff, hid1]
  · rw [haff, hid1, hid2]

/-! ## 4. Part 4 & Part 5: Combinatorial 2-Cone Bound and Non-Toricity -/

private theorem nodup_nat_lt_length_le :
    ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, l, _, hlt => by
    cases l with
    | nil => exact Nat.le_refl 0
    | cons a _ =>
      have := hlt a (by simp)
      omega
  | n + 1, l, hnodup, hlt => by
    let lEq := l.filter (fun x => decide (x = n))
    let lLt := l.filter (fun x => decide (x ≠ n))
    have hlen : l.length = lEq.length + lLt.length := by
      clear hnodup hlt
      induction l with
      | nil => rfl
      | cons a t ih =>
        cases h : decide (a = n) with
        | true =>
          have heq : a = n := of_decide_eq_true h
          simp [lEq, lLt, heq, ih]; omega
        | false =>
          have hne : a ≠ n := of_decide_eq_false h
          simp [lEq, lLt, hne, ih]; omega
    have hEq_le : lEq.length ≤ 1 := by
      cases h : lEq with
      | nil => simp
      | cons a rest =>
        have hnodupEq : lEq.Nodup := hnodup.filter _
        rw [h, List.nodup_cons] at hnodupEq
        have ha : a = n := by
          have ham : a ∈ lEq := by rw [h]; simp
          have := (List.mem_filter.mp ham).2
          simpa using this
        cases rest with
        | nil => simp
        | cons b _ =>
          have hbm : b ∈ lEq := by rw [h]; simp
          have hb : b = n := by
            have := (List.mem_filter.mp hbm).2
            simpa using this
          exact False.elim (hnodupEq.1 (by simp [ha, hb]))
    have hLt_le : lLt.length ≤ n := by
      apply nodup_nat_lt_length_le n lLt (hnodup.filter _)
      intro x hx
      rcases List.mem_filter.mp hx with ⟨hxl, hxne⟩
      have h1 := hlt x hxl
      have h2 : x ≠ n := by simpa using hxne
      omega
    omega

private theorem nodup_map_of_inj_on {α β : Type} (f : α → β) (l : List α)
    (hnodup : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnodup.2 (fun x hx y hy hxy => hinj x (by simp [hx]) y (by simp [hy]) hxy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hbt, hfb⟩
    have hba : b = a := hinj b (by simp [hbt]) a (by simp) hfb
    exact hnodup.1 (hba ▸ hbt)

private theorem strict_pairs_length_bound :
    ∀ (n : Nat) (l : List (Fin n × Fin n)),
      l.Nodup → (∀ p ∈ l, p.1.val < p.2.val) → 2 * l.length ≤ n * (n - 1)
  | 0, l, _, hstrict => by
    cases l with
    | nil => simp
    | cons p _ => exact False.elim (Nat.not_lt_zero _ p.1.isLt)
  | n + 1, l, hnodup, hstrict => by
    let lLast := l.filter (fun p => decide (p.2.val = n))
    let lPrev := l.filter (fun p => decide (p.2.val ≠ n))
    have hlen : l.length = lLast.length + lPrev.length := by
      clear hnodup hstrict
      induction l with
      | nil => rfl
      | cons p t ih =>
        cases h : decide (p.2.val = n) with
        | true =>
          have heq : p.2.val = n := of_decide_eq_true h
          simp [lLast, lPrev, heq, ih]; omega
        | false =>
          have hne : p.2.val ≠ n := of_decide_eq_false h
          simp [lLast, lPrev, hne, ih]; omega
    have hLast_le : lLast.length ≤ n := by
      let m := lLast.map (fun p => p.1.val)
      have hm_nodup : m.Nodup := by
        apply nodup_map_of_inj_on (fun p => p.1.val) lLast (hnodup.filter _)
        intro a ha b hb hab
        have ha2 : a.2.val = n := by simpa using (List.mem_filter.mp ha).2
        have hb2 : b.2.val = n := by simpa using (List.mem_filter.mp hb).2
        exact Prod.ext (Fin.ext hab) (Fin.ext (ha2.trans hb2.symm))
      have hm_lt : ∀ x ∈ m, x < n := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        rcases List.mem_filter.mp hp with ⟨hpl, hp2⟩
        have h2 : p.2.val = n := by simpa using hp2
        have h1 := hstrict p hpl
        omega
      have := nodup_nat_lt_length_le n m hm_nodup hm_lt
      simpa [m] using this
    have hPrev_le : 2 * lPrev.length ≤ n * (n - 1) := by
      let shrink : (Fin (n + 1) × Fin (n + 1)) → Option (Fin n × Fin n) := fun p =>
        if h1 : p.1.val < n then
          if h2 : p.2.val < n then some (⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩)
          else none
        else none
      let l' : List (Fin n × Fin n) := lPrev.filterMap shrink
      have hl'_len : l'.length = lPrev.length := by
        have hgen : ∀ (xs : List (Fin (n + 1) × Fin (n + 1))),
            (∀ p ∈ xs, ∃ q, shrink p = some q) → (xs.filterMap shrink).length = xs.length := by
          intro xs hsome
          induction xs with
          | nil => rfl
          | cons p t ih =>
            rcases hsome p (by simp) with ⟨q, hq⟩
            simp [hq, ih (fun r hr => hsome r (by simp [hr]))]
        apply hgen lPrev
        intro p hp
        rcases List.mem_filter.mp hp with ⟨hpl, hp2ne⟩
        have h2ne : p.2.val ≠ n := by simpa using hp2ne
        have h2lt : p.2.val < n := by have := p.2.isLt; omega
        have h1lt : p.1.val < n := Nat.lt_trans (hstrict p hpl) h2lt
        exact ⟨(⟨p.1.val, h1lt⟩, ⟨p.2.val, h2lt⟩), by simp [shrink, h1lt, h2lt]⟩
      have hl'_nodup : l'.Nodup := by
        have hinj : ∀ a b q, shrink a = some q → shrink b = some q → a = b := by
          intro a b q ha hb
          dsimp only [shrink] at ha hb
          split at ha
          · split at ha
            · split at hb
              · split at hb
                · injection ha with ha'
                  injection hb with hb'
                  have heq := ha'.trans hb'.symm
                  have h1 : a.1.val = b.1.val := congrArg (fun r => r.1.val) heq
                  have h2 : a.2.val = b.2.val := congrArg (fun r => r.2.val) heq
                  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
                · cases hb
              · cases hb
            · cases ha
          · cases ha
        have hgen : ∀ (xs : List (Fin (n + 1) × Fin (n + 1))),
            xs.Nodup → (xs.filterMap shrink).Nodup := by
          intro xs hnd
          induction xs with
          | nil => simp
          | cons a t ih =>
            simp only [List.nodup_cons] at hnd
            rw [List.filterMap_cons]
            cases ha : shrink a with
            | none => exact ih hnd.2
            | some q =>
              rw [List.nodup_cons]
              refine ⟨?_, ih hnd.2⟩
              intro hmem
              rcases List.mem_filterMap.mp hmem with ⟨b, hbt, hb⟩
              have hba : b = a := hinj b a q hb ha
              exact hnd.1 (hba ▸ hbt)
        exact hgen lPrev (hnodup.filter _)
      have hl'_strict : ∀ q ∈ l', q.1.val < q.2.val := by
        intro q hq
        rcases List.mem_filterMap.mp hq with ⟨p, hp, hsh⟩
        rcases List.mem_filter.mp hp with ⟨hpl, _⟩
        dsimp only [shrink] at hsh
        split at hsh
        · split at hsh
          · injection hsh with hqeq
            rw [← hqeq]
            exact hstrict p hpl
          · cases hsh
        · cases hsh
      rw [← hl'_len]
      exact strict_pairs_length_bound n l' hl'_nodup hl'_strict
    have harith : 2 * n + n * (n - 1) = (n + 1) * n := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul]
        omega
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]
    omega

private theorem fan_cones2_bound (fan : SmoothCompleteFan4) :
    2 * fan.cones2.length ≤ fan.f1 * (fan.f1 - 1) :=
  strict_pairs_length_bound fan.f1 fan.cones2 fan.cones2_nodup fan.cones2_strict

private theorem plucker_not_toric (fan : SmoothCompleteFan4) :
    ¬ (toricPointCount fan 2 = pluckerProjPoly 2 ∧
       toricPointCount fan 3 = pluckerProjPoly 3 ∧
       toricPointCount fan 4 = pluckerProjPoly 4 ∧
       toricPointCount fan 5 = pluckerProjPoly 5 ∧
       toricPointCount fan 7 = pluckerProjPoly 7) := by
  rintro ⟨h2, h3, h4, h5, h7⟩
  simp only [toricPointCount, pluckerProjPoly] at h2 h3 h4 h5 h7
  have hvals : fan.f1 = 5 ∧ fan.cones2.length = 11 := by omega
  have hbound := fan_cones2_bound fan
  have hrhs : fan.f1 * (fan.f1 - 1) = 20 := by
    rw [hvals.1]
  rw [hvals.2, hrhs] at hbound
  omega

/-! ## 5. Main Proof Assembly -/

theorem main_proof :
    (∀ (k : FieldData) (s : k.Carrier) (v : Vec6 k),
      pluckerPoly k (scaleVec6 k s v) = k.mul (k.mul s s) (pluckerPoly k v)) ∧
    (∀ (k : FieldData) (v : Vec6 k),
      pluckerGrad k v = zeroVec6 k ↔ v = zeroVec6 k) ∧
    (∀ (F : FiniteFieldData),
      2 ≤ F.elems.length ∧
      pluckerAffineCount F =
        F.elems.length ^ 3 + (F.elems.length ^ 3 - 1) * F.elems.length ^ 2 ∧
      pluckerAffineCount F - 1 =
        (F.elems.length - 1) * pluckerProjPoly F.elems.length) ∧
    (∀ (fan : SmoothCompleteFan4),
      2 * fan.cones2.length ≤ fan.f1 * (fan.f1 - 1)) ∧
    (∀ (fan : SmoothCompleteFan4),
      ¬ (toricPointCount fan 2 = pluckerProjPoly 2 ∧
         toricPointCount fan 3 = pluckerProjPoly 3 ∧
         toricPointCount fan 4 = pluckerProjPoly 4 ∧
         toricPointCount fan 5 = pluckerProjPoly 5 ∧
         toricPointCount fan 7 = pluckerProjPoly 7)) :=
  ⟨plucker_homogeneous, plucker_smooth, plucker_finite_field_count, fan_cones2_bound,
    plucker_not_toric⟩

end OMA.S_mo_409818

theorem OMA.solution : type_of% @OMA.S_mo_409818.main := OMA.S_mo_409818.main_proof
