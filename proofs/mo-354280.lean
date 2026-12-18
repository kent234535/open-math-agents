import OMAStatements.S_mo_354280

open OMA.S_mo_354280

private theorem int_sq_pos {a : Int} (ha : a ≠ 0) : 0 < a * a := by
  if h : 0 < a then
    exact Int.mul_pos h h
  else
    have hneg : a < 0 := by omega
    exact Int.mul_pos_of_neg_of_neg hneg hneg

private theorem int_two_mul_sq_pos {a : Int} (ha : a ≠ 0) : 0 < a * 2 * a := by
  have hsq : 0 < a * a := int_sq_pos ha
  have heq : a * 2 * a = 2 * (a * a) := by
    rw [Int.mul_comm a 2, Int.mul_assoc]
  rw [heq]
  omega

private theorem finiteType_iff_proper (J : Fin 2 → Bool) :
    IsFiniteTypeSubset affineSl2Datum J ↔ ¬ (J 0 = true ∧ J 1 = true) := by
  constructor
  · intro hfin hboth
    have h0 : J 0 = true := hboth.1
    have h1 : J 1 = true := hboth.2
    have hpos := hfin (fun _ => 1)
      (fun i hi => by
        match i with
        | ⟨0, _⟩ =>
          have h0' : J ⟨0, by decide⟩ = true := h0
          rw [h0'] at hi
          cases hi
        | ⟨1, _⟩ =>
          have h1' : J ⟨1, by decide⟩ = true := h1
          rw [h1'] at hi
          cases hi)
      ⟨0, by decide⟩
    simp [rank2QuadForm, affineSl2Datum, affineSl2Cartan] at hpos
  · intro hnot v hsupp hnez
    cases h0 : J 0 <;> cases h1 : J 1
    · have hv0 : v 0 = 0 := hsupp 0 h0
      have hv1 : v 1 = 0 := hsupp 1 h1
      rcases hnez with ⟨i, hi⟩
      match i with
      | ⟨0, _⟩ => exact False.elim (hi hv0)
      | ⟨1, _⟩ => exact False.elim (hi hv1)
    · have hv0 : v 0 = 0 := hsupp 0 h0
      have hv1 : v 1 ≠ 0 := by
        rcases hnez with ⟨i, hi⟩
        match i with
        | ⟨0, _⟩ => exact False.elim (hi hv0)
        | ⟨1, _⟩ => exact hi
      have hpos : 0 < v 1 * 2 * v 1 := int_two_mul_sq_pos hv1
      simpa [rank2QuadForm, affineSl2Datum, affineSl2Cartan, hv0] using hpos
    · have hv1 : v 1 = 0 := hsupp 1 h1
      have hv0 : v 0 ≠ 0 := by
        rcases hnez with ⟨i, hi⟩
        match i with
        | ⟨0, _⟩ => exact hi
        | ⟨1, _⟩ => exact False.elim (hi hv1)
      have hpos : 0 < v 0 * 2 * v 0 := int_two_mul_sq_pos hv0
      simpa [rank2QuadForm, affineSl2Datum, affineSl2Cartan, hv1] using hpos
    · exact False.elim (hnot ⟨h0, h1⟩)

private theorem iterOp_add {α : Type} (op : α → Option α) (k m : Nat) (x : α) :
    iterOp op (k + m) x =
      match iterOp op k x with
      | none => none
      | some y => iterOp op m y := by
  induction k generalizing x with
  | zero => simp [iterOp]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [iterOp]
    cases op x with
    | none => rfl
    | some y => exact ih y

private theorem iterOp_map {α β : Type} (op₁ : α → Option α) (op₂ : β → Option β)
    (g : α → β) (hcomm : ∀ a, op₂ (g a) = (op₁ a).map g) (k : Nat) (a : α) :
    iterOp op₂ k (g a) = (iterOp op₁ k a).map g := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [iterOp, hcomm]
    cases op₁ a with
    | none => rfl
    | some y => exact ih y

private theorem sigma_fin_ext {C : Type} {len : C → Nat}
    {c₁ c₂ : C} {k₁ : Fin (len c₁ + 1)} {k₂ : Fin (len c₂ + 1)}
    (hc : c₁ = c₂) (hk : k₁.val = k₂.val) :
    (⟨c₁, k₁⟩ : (c : C) × Fin (len c + 1)) = ⟨c₂, k₂⟩ := by
  subst hc
  congr 1
  exact Fin.ext hk

private theorem sl2DirectSumE_zero {C : Type} {len : C → Nat}
    {x : (c : C) × Fin (len c + 1)} (hx : x.2.val = 0) :
    sl2DirectSumE x = none := by
  rcases x with ⟨c, ⟨k, hk⟩⟩
  simp only at hx
  subst hx
  rfl

private theorem sl2DirectSumE_succ {C : Type} {len : C → Nat}
    {x : (c : C) × Fin (len c + 1)} {m : Nat} (hx : x.2.val = m + 1) :
    sl2DirectSumE x = some ⟨x.1, ⟨m, by have := x.2.isLt; omega⟩⟩ := by
  rcases x with ⟨c, ⟨k, hk⟩⟩
  simp only at hx
  subst hx
  rfl

private theorem iterOp_sl2E_le {C : Type} {len : C → Nat} (c : C) (m k : Nat)
    (hk : k < len c + 1) (hmk : m ≤ k) :
    iterOp (@sl2DirectSumE C len) m ⟨c, ⟨k, hk⟩⟩ =
      some ⟨c, ⟨k - m, Nat.lt_of_le_of_lt (Nat.sub_le k m) hk⟩⟩ := by
  induction m generalizing k hk with
  | zero => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [iterOp, sl2DirectSumE]
      have h1 : m ≤ k' := Nat.le_of_succ_le_succ hmk
      have h2 := ih k' (Nat.lt_of_succ_lt hk) h1
      simpa [Nat.succ_sub_succ_eq_sub] using h2

private theorem iterOp_sl2F_le {C : Type} {len : C → Nat} (c : C) (m k : Nat)
    (hmk : k + m < len c + 1) :
    iterOp (@sl2DirectSumF C len) m ⟨c, ⟨k, Nat.lt_of_le_of_lt (Nat.le_add_right k m) hmk⟩⟩ =
      some ⟨c, ⟨k + m, hmk⟩⟩ := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    have hk1 : k + 1 < len c + 1 := by omega
    simp only [iterOp, sl2DirectSumF, dif_pos hk1]
    have hnext : (k + 1) + m < len c + 1 := by omega
    have h2 := ih (k + 1) hnext
    have heq : k + 1 + m = k + (m + 1) := by omega
    simpa [heq] using h2

private theorem seminormal_of_integrableSl2 {B : AbstractCrystal affineSl2Datum}
    {i : Fin 2} (h : IsIntegrableSl2At B i) (b : B.Carrier) :
    0 ≤ B.eps i b ∧
    0 ≤ B.phi i b ∧
    (iterOp (B.e i) (B.eps i b).toNat b).isSome = true ∧
    iterOp (B.e i) ((B.eps i b).toNat + 1) b = none ∧
    (iterOp (B.f i) (B.phi i b).toNat b).isSome = true ∧
    iterOp (B.f i) ((B.phi i b).toNat + 1) b = none := by
  rcases h with ⟨C, len, toComp, _fromComp, _hleft, _hright, he, hf, heps, hphi⟩
  have heps_val : B.eps i b = Int.ofNat (toComp b).2.val := heps b
  have hphi_val : B.phi i b = Int.ofNat (len (toComp b).1 - (toComp b).2.val) := hphi b
  have h0e : 0 ≤ B.eps i b := by rw [heps_val]; exact Int.natCast_nonneg _
  have h0f : 0 ≤ B.phi i b := by rw [hphi_val]; exact Int.natCast_nonneg _
  have htoE : (B.eps i b).toNat = (toComp b).2.val := by rw [heps_val]; rfl
  have htoF : (B.phi i b).toNat = len (toComp b).1 - (toComp b).2.val := by rw [hphi_val]; rfl
  rcases htc : toComp b with ⟨c, ⟨k, hk⟩⟩
  rw [htc] at htoE htoF
  simp only at htoE htoF
  have hmapE : ∀ m, (iterOp (B.e i) m b).map toComp =
      iterOp (@sl2DirectSumE C len) m ⟨c, ⟨k, hk⟩⟩ := by
    intro m
    rw [← htc]
    exact (iterOp_map (B.e i) (@sl2DirectSumE C len) toComp he m b).symm
  have hmapF : ∀ m, (iterOp (B.f i) m b).map toComp =
      iterOp (@sl2DirectSumF C len) m ⟨c, ⟨k, hk⟩⟩ := by
    intro m
    rw [← htc]
    exact (iterOp_map (B.f i) (@sl2DirectSumF C len) toComp hf m b).symm
  refine ⟨h0e, h0f, ?_, ?_, ?_, ?_⟩
  · rw [htoE]
    have h1 := hmapE k
    rw [iterOp_sl2E_le c k k hk (Nat.le_refl k)] at h1
    cases hopt : iterOp (B.e i) k b with
    | none => rw [hopt] at h1; cases h1
    | some _ => rfl
  · rw [htoE]
    have h1 := hmapE (k + 1)
    have h2 : iterOp (@sl2DirectSumE C len) (k + 1) ⟨c, ⟨k, hk⟩⟩ = none := by
      rw [iterOp_add, iterOp_sl2E_le c k k hk (Nat.le_refl k)]
      simp only [iterOp]
      rw [sl2DirectSumE_zero (Nat.sub_self k)]
    rw [h2] at h1
    cases hopt : iterOp (B.e i) (k + 1) b with
    | none => rfl
    | some _ => rw [hopt] at h1; cases h1
  · rw [htoF]
    have h1 := hmapF (len c - k)
    have hkm : k + (len c - k) < len c + 1 := by omega
    rw [iterOp_sl2F_le c (len c - k) k hkm] at h1
    cases hopt : iterOp (B.f i) (len c - k) b with
    | none => rw [hopt] at h1; cases h1
    | some _ => rfl
  · rw [htoF]
    have h1 := hmapF ((len c - k) + 1)
    have hkm : k + (len c - k) < len c + 1 := by omega
    have h2 : iterOp (@sl2DirectSumF C len) ((len c - k) + 1) ⟨c, ⟨k, hk⟩⟩ = none := by
      rw [iterOp_add, iterOp_sl2F_le c (len c - k) k hkm]
      have hnotlt : ¬ (k + (len c - k) + 1 < len c + 1) := by omega
      simp only [iterOp, sl2DirectSumF, dif_neg hnotlt]
    rw [h2] at h1
    cases hopt : iterOp (B.f i) ((len c - k) + 1) b with
    | none => rfl
    | some _ => rw [hopt] at h1; cases h1

private theorem iterOp_e_eps_phi {B : AbstractCrystal affineSl2Datum} {i : Fin 2}
    (k : Nat) (b b' : B.Carrier) (h : iterOp (B.e i) k b = some b') :
    B.eps i b' = B.eps i b - (k : Int) ∧ B.phi i b' = B.phi i b + (k : Int) := by
  induction k generalizing b with
  | zero =>
    simp only [iterOp, Option.some.injEq] at h
    subst h
    omega
  | succ k ih =>
    simp only [iterOp] at h
    cases he : B.e i b with
    | none => rw [he] at h; cases h
    | some y =>
      rw [he] at h
      have h1 := ih y h
      have h2 := B.e_eps i b y he
      have h3 := B.e_phi i b y he
      omega

private theorem iterOp_f_eps_phi {B : AbstractCrystal affineSl2Datum} {i : Fin 2}
    (k : Nat) (b b' : B.Carrier) (h : iterOp (B.f i) k b = some b') :
    B.eps i b' = B.eps i b + (k : Int) ∧ B.phi i b' = B.phi i b - (k : Int) := by
  induction k generalizing b with
  | zero =>
    simp only [iterOp, Option.some.injEq] at h
    subst h
    omega
  | succ k ih =>
    simp only [iterOp] at h
    cases hf : B.f i b with
    | none => rw [hf] at h; cases h
    | some y =>
      rw [hf] at h
      have h1 := ih y h
      have h2 := B.f_eps i b y hf
      have h3 := B.f_phi i b y hf
      omega

private theorem iterOp_f_iff_e {B : AbstractCrystal affineSl2Datum} {i : Fin 2}
    (k : Nat) (b b' : B.Carrier) :
    iterOp (B.f i) k b = some b' ↔ iterOp (B.e i) k b' = some b := by
  induction k generalizing b b' with
  | zero =>
    simp only [iterOp, Option.some.injEq]
    exact eq_comm
  | succ k ih =>
    constructor
    · intro h
      simp only [iterOp] at h
      cases hf : B.f i b with
      | none => rw [hf] at h; cases h
      | some y =>
        rw [hf] at h
        have hy : iterOp (B.e i) k b' = some y := (ih y b').mp h
        have he : B.e i y = some b := (B.f_iff_e i b y).mp hf
        rw [iterOp_add, hy]
        simp [iterOp, he]
    · intro h
      rw [iterOp_add] at h
      cases hek : iterOp (B.e i) k b' with
      | none => rw [hek] at h; cases h
      | some y =>
        rw [hek] at h
        simp only [iterOp] at h
        cases hey : B.e i y with
        | none => rw [hey] at h; cases h
        | some z =>
          rw [hey] at h
          simp only [Option.some.injEq] at h
          subst h
          have hf : B.f i z = some y := (B.f_iff_e i z y).mpr hey
          have hy : iterOp (B.f i) k y = some b' := (ih y b').mpr hek
          simp [iterOp, hf, hy]

private theorem e_none_iff_eps_zero {B : AbstractCrystal affineSl2Datum}
    (hsemi : IsSeminormalCrystal B) (i : Fin 2) (b : B.Carrier) :
    B.e i b = none ↔ B.eps i b = 0 := by
  rcases hsemi i b with ⟨h0e, _, hsome, hnone, _, _⟩
  constructor
  · intro he
    if hz : (B.eps i b).toNat = 0 then
      omega
    else
      obtain ⟨m, hm⟩ : ∃ m, (B.eps i b).toNat = m + 1 :=
        ⟨(B.eps i b).toNat - 1, by omega⟩
      rw [hm] at hsome
      simp [iterOp, he] at hsome
  · intro hz
    have hto : (B.eps i b).toNat = 0 := by omega
    rw [hto] at hnone
    simp only [iterOp] at hnone
    cases he : B.e i b with
    | none => rfl
    | some y => rw [he] at hnone; cases hnone

private theorem f_none_iff_phi_zero {B : AbstractCrystal affineSl2Datum}
    (hsemi : IsSeminormalCrystal B) (i : Fin 2) (b : B.Carrier) :
    B.f i b = none ↔ B.phi i b = 0 := by
  rcases hsemi i b with ⟨_, h0f, _, _, hsome, hnone⟩
  constructor
  · intro hf
    if hz : (B.phi i b).toNat = 0 then
      omega
    else
      obtain ⟨m, hm⟩ : ∃ m, (B.phi i b).toNat = m + 1 :=
        ⟨(B.phi i b).toNat - 1, by omega⟩
      rw [hm] at hsome
      simp [iterOp, hf] at hsome
  · intro hz
    have hto : (B.phi i b).toNat = 0 := by omega
    rw [hto] at hnone
    simp only [iterOp] at hnone
    cases hf : B.f i b with
    | none => rfl
    | some y => rw [hf] at hnone; cases hnone

private theorem iterOp_isSome_le {α : Type} (op : α → Option α) {m k : Nat} {x : α}
    (hkm : k ≤ m) (hs : (iterOp op m x).isSome = true) :
    (iterOp op k x).isSome = true := by
  have heq : m = k + (m - k) := by omega
  rw [heq, iterOp_add] at hs
  cases h : iterOp op k x with
  | none => rw [h] at hs; cases hs
  | some _ => rfl

private theorem integrableSl2_of_seminormal {B : AbstractCrystal affineSl2Datum}
    (hsemi : IsSeminormalCrystal B) (i : Fin 2) :
    IsIntegrableSl2At B i := by
  let C : Type := { b : B.Carrier // B.e i b = none }
  let len : C → Nat := fun c => (B.phi i c.val).toNat
  let topOf : B.Carrier → B.Carrier := fun b =>
    (iterOp (B.e i) (B.eps i b).toNat b).get (hsemi i b).2.2.1
  have htop_eq : ∀ b, iterOp (B.e i) (B.eps i b).toNat b = some (topOf b) := fun b => by
    simp only [topOf]
    exact (Option.some_get _).symm
  have htop_e : ∀ b, B.e i (topOf b) = none := fun b => by
    have h0e := (hsemi i b).1
    have h1 := (iterOp_e_eps_phi (B.eps i b).toNat b (topOf b) (htop_eq b)).1
    exact (e_none_iff_eps_zero hsemi i (topOf b)).mpr (by omega)
  have htop_phi : ∀ b, B.phi i (topOf b) = B.phi i b + ((B.eps i b).toNat : Int) := fun b =>
    (iterOp_e_eps_phi (B.eps i b).toNat b (topOf b) (htop_eq b)).2
  let toComp : B.Carrier → (c : C) × Fin (len c + 1) := fun b =>
    ⟨⟨topOf b, htop_e b⟩, ⟨(B.eps i b).toNat, by
      have h0f := (hsemi i b).2.1
      have hp := htop_phi b
      dsimp only [len]
      omega⟩⟩
  let fromComp : ((c : C) × Fin (len c + 1)) → B.Carrier := fun x =>
    (iterOp (B.f i) x.2.val x.1.val).get
      (iterOp_isSome_le (B.f i) (Nat.le_of_lt_succ x.2.isLt) (hsemi i x.1.val).2.2.2.2.1)
  have hfrom_eq : ∀ x, iterOp (B.f i) x.2.val x.1.val = some (fromComp x) := fun x => by
    simp only [fromComp]
    exact (Option.some_get _).symm
  refine ⟨C, len, toComp, fromComp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    have hf : iterOp (B.f i) (B.eps i b).toNat (topOf b) = some b :=
      (iterOp_f_iff_e (B.eps i b).toNat (topOf b) b).mpr (htop_eq b)
    have h2 : iterOp (B.f i) (B.eps i b).toNat (topOf b) = some (fromComp (toComp b)) :=
      hfrom_eq (toComp b)
    rw [hf] at h2
    exact Option.some.inj h2.symm
  · rintro ⟨c, ⟨k, hk⟩⟩
    let b := fromComp ⟨c, ⟨k, hk⟩⟩
    have hf : iterOp (B.f i) k c.val = some b := hfrom_eq ⟨c, ⟨k, hk⟩⟩
    have hceps : B.eps i c.val = 0 := (e_none_iff_eps_zero hsemi i c.val).mp c.property
    have hbeps : B.eps i b = (k : Int) := by
      have h1 := (iterOp_f_eps_phi k c.val b hf).1
      omega
    have hto : (B.eps i b).toNat = k := by omega
    have hek : iterOp (B.e i) k b = some c.val := (iterOp_f_iff_e k c.val b).mp hf
    have htop : topOf b = c.val := by
      have h1 := htop_eq b
      rw [hto] at h1
      rw [hek] at h1
      exact Option.some.inj h1.symm
    exact sigma_fin_ext (Subtype.ext htop) hto
  · intro b
    cases he : B.e i b with
    | none =>
      have hz : B.eps i b = 0 := (e_none_iff_eps_zero hsemi i b).mp he
      have hto : (toComp b).2.val = 0 := by
        dsimp only [toComp]
        omega
      exact sl2DirectSumE_zero hto
    | some b' =>
      have h0e' := (hsemi i b').1
      have hstep := B.e_eps i b b' he
      have hsucc : (B.eps i b).toNat = (B.eps i b').toNat + 1 := by omega
      have htop_same : topOf b = topOf b' := by
        have h1 := htop_eq b
        rw [hsucc] at h1
        simp only [iterOp, he] at h1
        rw [htop_eq b'] at h1
        exact Option.some.inj h1.symm
      rw [sl2DirectSumE_succ (m := (B.eps i b').toNat) hsucc]
      simp only [Option.map]
      congr 1
      exact sigma_fin_ext (Subtype.ext htop_same) rfl
  · intro b
    cases hf : B.f i b with
    | none =>
      have hz : B.phi i b = 0 := (f_none_iff_phi_zero hsemi i b).mp hf
      have hp := htop_phi b
      have hnotlt : ¬ ((B.eps i b).toNat + 1 < len ⟨topOf b, htop_e b⟩ + 1) := by
        dsimp only [len]
        omega
      dsimp only [toComp, sl2DirectSumF, Option.map]
      rw [dif_neg hnotlt]
    | some b' =>
      have h0e := (hsemi i b).1
      have h0f' := (hsemi i b').2.1
      have hfeps := B.f_eps i b b' hf
      have hfphi := B.f_phi i b b' hf
      have hp := htop_phi b
      have hlt : (B.eps i b).toNat + 1 < len ⟨topOf b, htop_e b⟩ + 1 := by
        dsimp only [len]
        omega
      have hsucc : (B.eps i b').toNat = (B.eps i b).toNat + 1 := by omega
      have heb' : B.e i b' = some b := (B.f_iff_e i b b').mp hf
      have htop_same : topOf b = topOf b' := by
        have h1 := htop_eq b'
        rw [hsucc] at h1
        simp only [iterOp, heb'] at h1
        rw [htop_eq b] at h1
        exact Option.some.inj h1
      dsimp only [toComp, sl2DirectSumF, Option.map]
      rw [dif_pos hlt]
      congr 1
      exact sigma_fin_ext (Subtype.ext htop_same) hsucc.symm
  · intro b
    have h0e := (hsemi i b).1
    dsimp only [toComp]
    rw [Int.ofNat_eq_natCast]
    omega
  · intro b
    have h0f := (hsemi i b).2.1
    have hp := htop_phi b
    dsimp only [toComp, len]
    rw [Int.ofNat_eq_natCast]
    omega

private theorem kashiwaraNormal_iff_seminormal (B : AbstractCrystal affineSl2Datum) :
    IsKashiwaraNormal B ↔ IsSeminormalCrystal B := by
  constructor
  · intro hnorm i b
    let Ji : Fin 2 → Bool := fun j => decide (j = i)
    have hprop : ¬ (Ji 0 = true ∧ Ji 1 = true) := by
      rintro ⟨h0, h1⟩
      simp only [Ji, decide_eq_true_eq] at h0 h1
      exact absurd (h0.trans h1.symm) (by decide)
    have hfin : IsFiniteTypeSubset affineSl2Datum Ji :=
      (finiteType_iff_proper Ji).mpr hprop
    have hmem : Ji i = true := by simp [Ji]
    exact seminormal_of_integrableSl2 (hnorm Ji hfin i hmem) b
  · intro hsemi _J _hfin i _hi
    exact integrableSl2_of_seminormal hsemi i

private def affCrystal : AbstractCrystal affineSl2Datum where
  Carrier := Int × Bool
  wt := fun ⟨n, s⟩ => if s then (-1, 1, n) else (1, -1, n)
  e := fun i ⟨n, s⟩ =>
    if i.val = 0 then
      if s then some (n + 1, false) else none
    else
      if s then none else some (n, true)
  f := fun i ⟨n, s⟩ =>
    if i.val = 0 then
      if s then none else some (n - 1, true)
    else
      if s then some (n, false) else none
  eps := fun i ⟨_, s⟩ =>
    if i.val = 0 then
      if s then 1 else 0
    else
      if s then 0 else 1
  phi := fun i ⟨_, s⟩ =>
    if i.val = 0 then
      if s then 0 else 1
    else
      if s then 1 else 0
  phi_sub_eps := fun i ⟨n, s⟩ => by
    match i, s with
    | ⟨0, _⟩, true => rfl
    | ⟨0, _⟩, false => rfl
    | ⟨1, _⟩, true => rfl
    | ⟨1, _⟩, false => rfl
  e_wt := fun i ⟨n, s⟩ ⟨n', s'⟩ h => by
    match i, s with
    | ⟨0, _⟩, true =>
      simp only [Option.some.injEq, Prod.mk.injEq, ite_true] at h
      rcases h with ⟨rfl, rfl⟩
      simp [affineSl2Datum, affineSl2Root]
    | ⟨0, _⟩, false => simp at h
    | ⟨1, _⟩, true => simp at h
    | ⟨1, _⟩, false =>
      simp only [Nat.one_ne_zero, Bool.false_eq_true, ite_false,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [affineSl2Datum, affineSl2Root]
  e_eps := fun i ⟨n, s⟩ ⟨n', s'⟩ h => by
    match i, s with
    | ⟨0, _⟩, true =>
      simp only [Option.some.injEq, Prod.mk.injEq, ite_true] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | ⟨0, _⟩, false => simp at h
    | ⟨1, _⟩, true => simp at h
    | ⟨1, _⟩, false =>
      simp only [Nat.one_ne_zero, Bool.false_eq_true, ite_false,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  e_phi := fun i ⟨n, s⟩ ⟨n', s'⟩ h => by
    match i, s with
    | ⟨0, _⟩, true =>
      simp only [Option.some.injEq, Prod.mk.injEq, ite_true] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | ⟨0, _⟩, false => simp at h
    | ⟨1, _⟩, true => simp at h
    | ⟨1, _⟩, false =>
      simp only [Nat.one_ne_zero, Bool.false_eq_true, ite_false,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  f_wt := fun i ⟨n, s⟩ ⟨n', s'⟩ h => by
    match i, s with
    | ⟨0, _⟩, true => simp at h
    | ⟨0, _⟩, false =>
      simp only [Option.some.injEq, Prod.mk.injEq, ite_true, Bool.false_eq_true, ite_false] at h
      rcases h with ⟨rfl, rfl⟩
      simp [affineSl2Datum, affineSl2Root]
    | ⟨1, _⟩, true =>
      simp only [Option.some.injEq, Prod.mk.injEq, Nat.one_ne_zero, ite_false, ite_true] at h
      rcases h with ⟨rfl, rfl⟩
      simp [affineSl2Datum, affineSl2Root]
    | ⟨1, _⟩, false => simp at h
  f_eps := fun i ⟨n, s⟩ ⟨n', s'⟩ h => by
    match i, s with
    | ⟨0, _⟩, true => simp at h
    | ⟨0, _⟩, false =>
      simp only [Option.some.injEq, Prod.mk.injEq, ite_true, Bool.false_eq_true, ite_false] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | ⟨1, _⟩, true =>
      simp only [Option.some.injEq, Prod.mk.injEq, Nat.one_ne_zero, ite_false, ite_true] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | ⟨1, _⟩, false => simp at h
  f_phi := fun i ⟨n, s⟩ ⟨n', s'⟩ h => by
    match i, s with
    | ⟨0, _⟩, true => simp at h
    | ⟨0, _⟩, false =>
      simp only [Option.some.injEq, Prod.mk.injEq, ite_true, Bool.false_eq_true, ite_false] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | ⟨1, _⟩, true =>
      simp only [Option.some.injEq, Prod.mk.injEq, Nat.one_ne_zero, ite_false, ite_true] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | ⟨1, _⟩, false => simp at h
  f_iff_e := fun i ⟨n, s⟩ ⟨n', s'⟩ => by
    match i, s, s' with
    | ⟨0, _⟩, true, true => simp
    | ⟨0, _⟩, true, false => simp
    | ⟨0, _⟩, false, true =>
      simp only [ite_true, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq, and_true]
      omega
    | ⟨0, _⟩, false, false => simp
    | ⟨1, _⟩, true, true => simp
    | ⟨1, _⟩, true, false =>
      simp only [Nat.one_ne_zero, ite_false, ite_true, Bool.false_eq_true, Option.some.injEq,
        Prod.mk.injEq, and_true]
      exact eq_comm
    | ⟨1, _⟩, false, true => simp
    | ⟨1, _⟩, false, false => simp

private theorem crystalReach_trans {B : AbstractCrystal affineSl2Datum}
    {a b c : B.Carrier} (h1 : CrystalReach B a b) (h2 : CrystalReach B b c) :
    CrystalReach B a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact CrystalReach.step hs (ih h2)

private theorem aff_reach_add_nat (n : Int) (k : Nat) :
    CrystalReach affCrystal (n, true) (n + (k : Int), true) := by
  induction k with
  | zero =>
    simpa using CrystalReach.refl (B := affCrystal) (n, true)
  | succ k ih =>
    have hstep1 : CrystalStep affCrystal (n + (k : Int), true) (n + (k : Int) + 1, false) :=
      ⟨0, Or.inl rfl⟩
    have hstep2 : CrystalStep affCrystal (n + (k : Int) + 1, false) (n + (k : Int) + 1, true) :=
      ⟨1, Or.inl rfl⟩
    have hup : CrystalReach affCrystal (n + (k : Int), true) (n + ((k + 1 : Nat) : Int), true) := by
      have heq : n + (k : Int) + 1 = n + ((k + 1 : Nat) : Int) := by omega
      rw [← heq]
      exact CrystalReach.step hstep1 (CrystalReach.step hstep2 (CrystalReach.refl _))
    exact crystalReach_trans ih hup

private theorem aff_reach_sub_nat (n : Int) (k : Nat) :
    CrystalReach affCrystal (n, true) (n - (k : Int), true) := by
  induction k with
  | zero =>
    simpa using CrystalReach.refl (B := affCrystal) (n, true)
  | succ k ih =>
    have hstep1 : CrystalStep affCrystal (n - (k : Int), true) (n - (k : Int), false) :=
      ⟨1, Or.inr rfl⟩
    have hstep2 : CrystalStep affCrystal (n - (k : Int), false) (n - (k : Int) - 1, true) :=
      ⟨0, Or.inr rfl⟩
    have hdn : CrystalReach affCrystal (n - (k : Int), true) (n - ((k + 1 : Nat) : Int), true) := by
      have heq : n - (k : Int) - 1 = n - ((k + 1 : Nat) : Int) := by omega
      rw [← heq]
      exact CrystalReach.step hstep1 (CrystalReach.step hstep2 (CrystalReach.refl _))
    exact crystalReach_trans ih hdn

private theorem affCrystal_connected : IsConnectedCrystal affCrystal := by
  rintro ⟨n₁, s₁⟩ ⟨n₂, s₂⟩
  have h1 : CrystalReach affCrystal (n₁, s₁) (n₁, true) := by
    cases s₁ with
    | true => exact CrystalReach.refl _
    | false => exact CrystalReach.step ⟨1, Or.inl rfl⟩ (CrystalReach.refl _)
  have h2 : CrystalReach affCrystal (n₁, true) (n₂, true) := by
    if hle : n₁ ≤ n₂ then
      have heq : n₁ + ((n₂ - n₁).toNat : Int) = n₂ := by omega
      rw [← heq]
      exact aff_reach_add_nat n₁ (n₂ - n₁).toNat
    else
      have heq : n₁ - ((n₁ - n₂).toNat : Int) = n₂ := by omega
      rw [← heq]
      exact aff_reach_sub_nat n₁ (n₁ - n₂).toNat
  have h3 : CrystalReach affCrystal (n₂, true) (n₂, s₂) := by
    cases s₂ with
    | true => exact CrystalReach.refl _
    | false => exact CrystalReach.step ⟨1, Or.inr rfl⟩ (CrystalReach.refl _)
  exact crystalReach_trans h1 (crystalReach_trans h2 h3)

private theorem affCrystal_seminormal : IsSeminormalCrystal affCrystal := by
  intro i ⟨n, s⟩
  match i, s with
  | ⟨0, _⟩, true =>
    refine ⟨by simp [affCrystal], by simp [affCrystal], ?_, ?_, ?_, ?_⟩ <;> simp [affCrystal, iterOp]
  | ⟨0, _⟩, false =>
    refine ⟨by simp [affCrystal], by simp [affCrystal], ?_, ?_, ?_, ?_⟩ <;> simp [affCrystal, iterOp]
  | ⟨1, _⟩, true =>
    refine ⟨by simp [affCrystal], by simp [affCrystal], ?_, ?_, ?_, ?_⟩ <;> simp [affCrystal, iterOp]
  | ⟨1, _⟩, false =>
    refine ⟨by simp [affCrystal], by simp [affCrystal], ?_, ?_, ?_, ?_⟩ <;> simp [affCrystal, iterOp]

private theorem affCrystal_no_hw : ∀ b : affCrystal.Carrier, ¬ IsHighestWeight affCrystal b := by
  rintro ⟨n, s⟩ hhw
  cases s with
  | true =>
    have h0 := hhw 0
    simp [affCrystal] at h0
  | false =>
    have h1 := hhw 1
    simp [affCrystal] at h1

theorem OMA.solution : type_of% @OMA.S_mo_354280.main := by
  refine ⟨finiteType_iff_proper, kashiwaraNormal_iff_seminormal, ?_⟩
  refine ⟨affCrystal, ⟨(0, true)⟩, affCrystal_connected,
    (kashiwaraNormal_iff_seminormal affCrystal).mpr affCrystal_seminormal,
    affCrystal_no_hw, ?_⟩
  rintro B' ⟨b', hhw'⟩ ⟨iso⟩
  refine affCrystal_no_hw (iso.invFun b') ?_
  intro i
  have hmap := iso.map_e i (iso.invFun b')
  rw [iso.right_inv b', hhw' i] at hmap
  cases he : affCrystal.e i (iso.invFun b') with
  | none => rfl
  | some y => rw [he] at hmap; cases hmap
