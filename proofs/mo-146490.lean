import OMAStatements.S_mo_146490
import Mathlib.Init

open OMA.S_mo_146490

namespace OMA.P_mo_146490

/-! ### Section 1: Basic Abelian Group & nsmul Lemmas -/

private theorem add_zero {A : Type} (GA : AbGrp A) (x : A) : GA.add x GA.zero = x := by
  rw [GA.add_comm, GA.zero_add]

private theorem add_right_neg {A : Type} (GA : AbGrp A) (x : A) : GA.add x (GA.neg x) = GA.zero := by
  rw [GA.add_comm, GA.add_left_neg]

private theorem add_left_cancel {A : Type} (GA : AbGrp A) {a x y : A}
    (h : GA.add a x = GA.add a y) : x = y := by
  have h1 := congrArg (GA.add (GA.neg a)) h
  rw [← GA.add_assoc, ← GA.add_assoc, GA.add_left_neg, GA.zero_add, GA.zero_add] at h1
  exact h1

private theorem neg_unique {A : Type} (GA : AbGrp A) {a b : A}
    (h : GA.add a b = GA.zero) : b = GA.neg a := by
  apply add_left_cancel GA (a := a)
  rw [h, add_right_neg]

private theorem neg_zero {A : Type} (GA : AbGrp A) : GA.neg GA.zero = GA.zero := by
  symm
  exact neg_unique GA (GA.zero_add GA.zero)

private theorem abHom_zero {A B : Type} {GA : AbGrp A} {GB : AbGrp B} {f : A → B}
    (hf : IsAbHom GA GB f) : f GA.zero = GB.zero := by
  apply add_left_cancel GB (a := f GA.zero)
  rw [← hf, GA.zero_add, add_zero GB]

private theorem abHom_neg {A B : Type} {GA : AbGrp A} {GB : AbGrp B} {f : A → B}
    (hf : IsAbHom GA GB f) (x : A) : f (GA.neg x) = GB.neg (f x) := by
  apply add_left_cancel GB (a := f x)
  rw [← hf, add_right_neg GA, add_right_neg GB, abHom_zero hf]

private theorem nsmul_zero {A : Type} (GA : AbGrp A) :
    ∀ n : Nat, nsmul GA n GA.zero = GA.zero
  | 0 => rfl
  | n + 1 => by
    simp only [nsmul]
    rw [nsmul_zero GA n, GA.zero_add]

private theorem nsmul_add_nat {A : Type} (GA : AbGrp A) (m n : Nat) (x : A) :
    nsmul GA (m + n) x = GA.add (nsmul GA m x) (nsmul GA n x) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, nsmul]
    exact (add_zero GA _).symm
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [nsmul]
    rw [ih, GA.add_assoc]

private theorem nsmul_mul {A : Type} (GA : AbGrp A) (m n : Nat) (x : A) :
    nsmul GA (m * n) x = nsmul GA m (nsmul GA n x) := by
  induction m with
  | zero => simp [nsmul]
  | succ m ih =>
    rw [Nat.succ_mul, nsmul_add_nat GA]
    simp only [nsmul]
    rw [ih]

private theorem nsmul_add {A : Type} (GA : AbGrp A) (n : Nat) (x y : A) :
    nsmul GA n (GA.add x y) = GA.add (nsmul GA n x) (nsmul GA n y) := by
  induction n with
  | zero =>
    simp only [nsmul]
    exact (GA.zero_add GA.zero).symm
  | succ n ih =>
    simp only [nsmul]
    rw [ih, GA.add_assoc, ← GA.add_assoc (nsmul GA n y) x y,
        GA.add_comm (nsmul GA n y) x, GA.add_assoc x (nsmul GA n y) y, ← GA.add_assoc]

private theorem nsmul_neg {A : Type} (GA : AbGrp A) (n : Nat) (x : A) :
    nsmul GA n (GA.neg x) = GA.neg (nsmul GA n x) := by
  induction n with
  | zero =>
    simp only [nsmul]
    exact (neg_zero GA).symm
  | succ n ih =>
    simp only [nsmul]
    rw [ih]
    apply neg_unique GA
    rw [GA.add_assoc, ← GA.add_assoc x (GA.neg (nsmul GA n x)) (GA.neg x),
        GA.add_comm x (GA.neg (nsmul GA n x)), GA.add_assoc (GA.neg (nsmul GA n x)) x (GA.neg x),
        add_right_neg GA, add_zero GA, add_right_neg GA]

private theorem abHom_nsmul {A B : Type} {GA : AbGrp A} {GB : AbGrp B} {f : A → B}
    (hf : IsAbHom GA GB f) (n : Nat) (x : A) :
    f (nsmul GA n x) = nsmul GB n (f x) := by
  induction n with
  | zero => exact abHom_zero hf
  | succ n ih =>
    simp only [nsmul]
    rw [hf, ih]

private theorem qVecSpace_torsionFree {V : Type} (QV : QVecSpace V) :
    IsTorsionFree QV.toAbGrp := by
  intro v ⟨n, hn, h0⟩
  have h1 := congrArg (QV.divNat n hn) h0
  rw [QV.divNat_nsmul n hn v] at h1
  have h2 : QV.divNat n hn QV.zero = QV.zero := by
    have h3 : nsmul QV.toAbGrp n QV.zero = QV.zero := nsmul_zero QV.toAbGrp n
    have h4 := congrArg (QV.divNat n hn) h3
    rw [QV.divNat_nsmul n hn QV.zero] at h4
    exact h4.symm
  rw [h2] at h1
  exact h1

/-! ### Section 2: Part 1 (Exact Torsion Characterization of TensorQ) -/

private theorem quot_exact_of_equiv {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x : α, r x x)
    (hsym : ∀ x y : α, r x y → r y x)
    (htrans : ∀ x y z : α, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop :=
    Quot.lift (fun x => r a x) (fun x y hxy =>
      propext ⟨fun hax => htrans a x y hax hxy,
               fun hay => htrans a y x hay (hsym x y hxy)⟩)
  have hPa : P (Quot.mk r a) := hrefl a
  rw [h] at hPa
  exact hPa

private theorem tensorQRel_refl {A : Type} (GA : AbGrp A)
    (p : A × { d : Nat // 0 < d }) : TensorQRel GA p p :=
  ⟨1, Nat.zero_lt_one, rfl⟩

private theorem tensorQRel_symm {A : Type} (GA : AbGrp A)
    (p q : A × { d : Nat // 0 < d }) (h : TensorQRel GA p q) : TensorQRel GA q p := by
  rcases h with ⟨k, hk, heq⟩
  exact ⟨k, hk, heq.symm⟩

private theorem tensorQRel_trans {A : Type} (GA : AbGrp A)
    (p q s : A × { d : Nat // 0 < d })
    (h1 : TensorQRel GA p q) (h2 : TensorQRel GA q s) : TensorQRel GA p s := by
  rcases h1 with ⟨k1, hk1, heq1⟩
  rcases h2 with ⟨k2, hk2, heq2⟩
  refine ⟨k1 * k2 * q.2.val, Nat.mul_pos (Nat.mul_pos hk1 hk2) q.2.property, ?_⟩
  have e1 : k1 * k2 * q.2.val * s.2.val = (k2 * s.2.val) * (k1 * q.2.val) := by
    simp only [Nat.mul_assoc]; ac_rfl
  have e2 : (k2 * s.2.val) * (k1 * p.2.val) = (k1 * p.2.val) * (k2 * s.2.val) := Nat.mul_comm _ _
  have e3 : (k1 * p.2.val) * (k2 * q.2.val) = k1 * k2 * q.2.val * p.2.val := by
    simp only [Nat.mul_assoc]; ac_rfl
  rw [e1, nsmul_mul GA, heq1, ← nsmul_mul GA, e2, nsmul_mul GA, heq2, ← nsmul_mul GA, e3]

private theorem toTensorQ_eq_zero_iff {A : Type} (GA : AbGrp A) (a : A) :
    toTensorQ GA a = tensorQZero GA ↔ IsTorsion GA a := by
  constructor
  · intro h
    have hr := quot_exact_of_equiv (tensorQRel_refl GA) (tensorQRel_symm GA)
      (tensorQRel_trans GA) h
    rcases hr with ⟨k, hk, heq⟩
    refine ⟨k, hk, ?_⟩
    rw [Nat.mul_one] at heq
    rw [heq, nsmul_zero GA]
  · rintro ⟨n, hn, h0⟩
    apply Quot.sound
    refine ⟨n, hn, ?_⟩
    rw [Nat.mul_one, h0, nsmul_zero GA]

private theorem part1_proof :
    ∀ {A : Type} (GA : AbGrp A),
      (∀ a : A, toTensorQ GA a = tensorQZero GA ↔ IsTorsion GA a) ∧
      ((∀ q : TensorQ GA, q = tensorQZero GA) ↔ (∀ a : A, IsTorsion GA a)) := by
  intro A GA
  refine ⟨toTensorQ_eq_zero_iff GA, ?_⟩
  constructor
  · intro hAll a
    exact (toTensorQ_eq_zero_iff GA a).mp (hAll (toTensorQ GA a))
  · intro hTors q
    induction q using Quot.ind with
    | _ p =>
      rcases p with ⟨a, ⟨d, hd⟩⟩
      rcases hTors a with ⟨n, hn, h0⟩
      apply Quot.sound
      refine ⟨n, hn, ?_⟩
      rw [Nat.mul_one, h0, nsmul_zero GA]

/-! ### Section 3: Part 2 (Vanishing of Jac^1(X), Injectivity of c_1, Vanishing of Pic^0(X)) -/

private theorem part2_proof :
    ∀ D : ExpHodgeData, H1CVanishes D →
      (∀ z : Jac1 D, z = cokerZero D.gH1O.toAbGrp D.iota) ∧
      (∀ L1 L2 : D.Pic, D.c1 L1 = D.c1 L2 → L1 = L2) ∧
      (∀ L : D.Pic, IsPic0 D L → L = D.gPic.zero) := by
  intro D ⟨_, hH1O⟩
  have hJac : ∀ z : Jac1 D, z = cokerZero D.gH1O.toAbGrp D.iota := by
    intro z
    induction z using Quot.ind with
    | _ x =>
      have hx : x = D.gH1O.zero := hH1O x
      rw [hx]
      rfl
  have hInj : ∀ L1 L2 : D.Pic, D.c1 L1 = D.c1 L2 → L1 = L2 := by
    intro L1 L2 heq
    have hdiff : D.c1 (D.gPic.add L1 (D.gPic.neg L2)) = D.gH2Z.zero := by
      rw [D.c1_hom, abHom_neg D.c1_hom, heq, add_right_neg D.gH2Z]
    rcases (D.exact_Pic _).mp hdiff with ⟨u, hu⟩
    rw [hH1O u, abHom_zero D.exp_hom] at hu
    have h1 := congrArg (fun z => D.gPic.add z L2) hu.symm
    rw [D.gPic.add_assoc, D.gPic.add_left_neg, add_zero D.gPic, D.gPic.zero_add] at h1
    exact h1
  have hPic0 : ∀ L : D.Pic, IsPic0 D L → L = D.gPic.zero := by
    intro L hL
    apply hInj L D.gPic.zero
    rw [hL, abHom_zero D.c1_hom]
  exact ⟨hJac, hInj, hPic0⟩

/-! ### Section 4: Parts 3 & 4 (CH^1_0(X) ~= H^2(X, Z)_tors & CH^1_0(X) tensor Q = 0) -/

private theorem isCH1Zero_iff_c1_torsion (D : ExpHodgeData) (L : D.Pic) :
    IsCH1Zero D L ↔ IsTorsion D.gH2Z (D.c1 L) :=
  toTensorQ_eq_zero_iff D.gH2Z (D.c1 L)

private def ch1ZeroAbGrp (D : ExpHodgeData) : AbGrp (CH1Zero D) where
  zero := ⟨D.gPic.zero, by
    rw [isCH1Zero_iff_c1_torsion, abHom_zero D.c1_hom]
    exact ⟨1, Nat.zero_lt_one, nsmul_zero D.gH2Z 1⟩⟩
  add := fun x y => ⟨D.gPic.add x.val y.val, by
    rw [isCH1Zero_iff_c1_torsion, D.c1_hom]
    rcases (isCH1Zero_iff_c1_torsion D x.val).mp x.property with ⟨m, hm, hmx⟩
    rcases (isCH1Zero_iff_c1_torsion D y.val).mp y.property with ⟨n, hn, hny⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [nsmul_add D.gH2Z, Nat.mul_comm m n, nsmul_mul D.gH2Z n m, hmx, nsmul_zero D.gH2Z,
        Nat.mul_comm n m, nsmul_mul D.gH2Z m n, hny, nsmul_zero D.gH2Z, D.gH2Z.zero_add]⟩
  neg := fun x => ⟨D.gPic.neg x.val, by
    rw [isCH1Zero_iff_c1_torsion, abHom_neg D.c1_hom]
    rcases (isCH1Zero_iff_c1_torsion D x.val).mp x.property with ⟨m, hm, hmx⟩
    refine ⟨m, hm, ?_⟩
    rw [nsmul_neg D.gH2Z, hmx, neg_zero D.gH2Z]⟩
  add_assoc := fun x y z => Subtype.ext (D.gPic.add_assoc x.val y.val z.val)
  add_comm := fun x y => Subtype.ext (D.gPic.add_comm x.val y.val)
  zero_add := fun x => Subtype.ext (D.gPic.zero_add x.val)
  add_left_neg := fun x => Subtype.ext (D.gPic.add_left_neg x.val)

private theorem nsmul_ch1Zero_val (D : ExpHodgeData) (n : Nat) (x : CH1Zero D) :
    (nsmul (ch1ZeroAbGrp D) n x).val = nsmul D.gPic n x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show D.gPic.add (nsmul (ch1ZeroAbGrp D) n x).val x.val = D.gPic.add (nsmul D.gPic n x.val) x.val
    rw [ih]

private theorem part3_proof :
    ∀ D : ExpHodgeData, H1CVanishes D →
      ∃ (GCH : AbGrp (CH1Zero D)) (phi : CH1Zero D → H2ZTors D),
        IsCH1ZeroGrp D GCH ∧
        (∀ x : CH1Zero D, (phi x).val = D.c1 x.val) ∧
        (∀ x y : CH1Zero D, phi x = phi y → x = y) ∧
        (∀ y : H2ZTors D, ∃ x : CH1Zero D, phi x = y) ∧
        (∀ x : CH1Zero D, IsTorsion GCH x) ∧
        (∀ q : TensorQ GCH, q = tensorQZero GCH) := by
  intro D hH1
  have hInj := (part2_proof D hH1).2.1
  let GCH := ch1ZeroAbGrp D
  let phi : CH1Zero D → H2ZTors D := fun x =>
    ⟨D.c1 x.val, (isCH1Zero_iff_c1_torsion D x.val).mp x.property⟩
  have hTorsAll : ∀ x : CH1Zero D, IsTorsion GCH x := by
    intro x
    rcases (isCH1Zero_iff_c1_torsion D x.val).mp x.property with ⟨n, hn, hnx⟩
    refine ⟨n, hn, ?_⟩
    apply Subtype.ext
    rw [nsmul_ch1Zero_val D n x]
    apply hInj _ D.gPic.zero
    rw [abHom_nsmul D.c1_hom, hnx, abHom_zero D.c1_hom]
  refine ⟨GCH, phi, ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩, fun _ => rfl, ?_, ?_, hTorsAll, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    exact hInj x.val y.val (congrArg Subtype.val hxy)
  · rintro ⟨y, hy⟩
    have hj0 : D.jMap y = D.gH2O.zero := by
      apply qVecSpace_torsionFree D.gH2O
      rcases hy with ⟨n, hn, hny⟩
      exact ⟨n, hn, by rw [← abHom_nsmul D.j_hom, hny, abHom_zero D.j_hom]⟩
    rcases (D.exact_H2Z y).mp hj0 with ⟨L, hL⟩
    have hLch : IsCH1Zero D L := by
      rw [isCH1Zero_iff_c1_torsion, hL]
      exact hy
    exact ⟨⟨L, hLch⟩, Subtype.ext hL⟩
  · exact (part1_proof GCH).2.mpr hTorsAll

private theorem part4_proof :
    ∀ D : ExpHodgeData, H1CVanishes D →
      ((∀ L : D.Pic, IsCH1Zero D L → L = D.gPic.zero) ↔ IsTorsionFree D.gH2Z) := by
  intro D hH1
  rcases part3_proof D hH1 with ⟨_, phi, _, hphiVal, _, hSurj, _, _⟩
  constructor
  · intro hCH0 y hy
    rcases hSurj ⟨y, hy⟩ with ⟨x, hx⟩
    have hx0 : x.val = D.gPic.zero := hCH0 x.val x.property
    have hyEq : y = D.c1 x.val := by
      have h1 := congrArg Subtype.val hx
      rw [hphiVal x] at h1
      exact h1.symm
    rw [hyEq, hx0, abHom_zero D.c1_hom]
  · intro hTF L hL
    have hInj := (part2_proof D hH1).2.1
    have hc10 : D.c1 L = D.gH2Z.zero :=
      hTF (D.c1 L) ((isCH1Zero_iff_c1_torsion D L).mp hL)
    apply hInj L D.gPic.zero
    rw [hc10, abHom_zero D.c1_hom]

/-! ### Section 5: Part 5 (Explicit m-Torsion Counterexample Family for Every m >= 2) -/

private def unitQVecSpace : QVecSpace Unit where
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl
  divNat := fun _ _ _ => ()
  nsmul_divNat := fun _ _ _ => rfl
  divNat_nsmul := fun _ _ _ => rfl

private def finAbGrp (m : Nat) (hm : 0 < m) : AbGrp (Fin m) where
  zero := ⟨0, hm⟩
  add := fun x y => ⟨(x.val + y.val) % m, Nat.mod_lt _ hm⟩
  neg := fun x => ⟨(m - x.val) % m, Nat.mod_lt _ hm⟩
  add_assoc := fun x y z => by
    apply Fin.ext
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := fun x y => by
    apply Fin.ext
    simp only [Nat.add_comm]
  zero_add := fun x => by
    apply Fin.ext
    simp only [Nat.zero_add]
    exact Nat.mod_eq_of_lt x.isLt
  add_left_neg := fun x => by
    apply Fin.ext
    simp only [Nat.mod_add_mod]
    have hle : x.val ≤ m := Nat.le_of_lt x.isLt
    rw [Nat.sub_add_cancel hle, Nat.mod_self]

private def intTimesFinAbGrp (m : Nat) (hm : 0 < m) : AbGrp (Int × Fin m) where
  zero := (0, (finAbGrp m hm).zero)
  add := fun x y => (x.1 + y.1, (finAbGrp m hm).add x.2 y.2)
  neg := fun x => (-x.1, (finAbGrp m hm).neg x.2)
  add_assoc := fun x y z => Prod.ext (Int.add_assoc x.1 y.1 z.1) ((finAbGrp m hm).add_assoc x.2 y.2 z.2)
  add_comm := fun x y => Prod.ext (Int.add_comm x.1 y.1) ((finAbGrp m hm).add_comm x.2 y.2)
  zero_add := fun x => Prod.ext (Int.zero_add x.1) ((finAbGrp m hm).zero_add x.2)
  add_left_neg := fun x => Prod.ext (Int.add_left_neg x.1) ((finAbGrp m hm).add_left_neg x.2)

private theorem nsmul_intTimesFin (m : Nat) (hm : 0 < m) (k : Nat) (b : Fin m) :
    nsmul (intTimesFinAbGrp m hm) k (0, b) =
      (0, ⟨(k * b.val) % m, Nat.mod_lt _ hm⟩) := by
  induction k with
  | zero =>
    simp only [nsmul, intTimesFinAbGrp, finAbGrp]
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp
  | succ k ih =>
    simp only [nsmul]
    rw [ih]
    apply Prod.ext (Int.zero_add 0)
    apply Fin.ext
    simp only [intTimesFinAbGrp, finAbGrp, Nat.mod_add_mod, Nat.succ_mul]

private def torsionSurfaceData (m : Nat) (hm : 0 < m) : ExpHodgeData where
  H10 := Unit
  H1O := Unit
  H1Z := Unit
  Pic := Int × Fin m
  H2Z := Int × Fin m
  H2O := Unit
  gH10 := unitQVecSpace
  gH1O := unitQVecSpace
  gH1Z := unitQVecSpace.toAbGrp
  gPic := intTimesFinAbGrp m hm
  gH2Z := intTimesFinAbGrp m hm
  gH2O := unitQVecSpace
  iota := fun _ => ()
  expMap := fun _ => (intTimesFinAbGrp m hm).zero
  c1 := fun x => x
  jMap := fun _ => ()
  iota_hom := fun _ _ => rfl
  exp_hom := fun _ _ => (Prod.ext (Int.zero_add 0) (Fin.ext (Nat.zero_mod m))).symm
  c1_hom := fun _ _ => rfl
  j_hom := fun _ _ => rfl
  exact_Pic := fun _ => ⟨fun hb => ⟨(), hb.symm⟩, fun ⟨_, hu⟩ => hu.symm⟩
  exact_H2Z := fun b => ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩

private theorem part5_proof :
    ∀ m : Nat, 2 ≤ m →
      ∃ (D : ExpHodgeData) (GCH : AbGrp (CH1Zero D)) (L : CH1Zero D),
        H1CVanishes D ∧
        IsCH1ZeroGrp D GCH ∧
        L.val ≠ D.gPic.zero ∧
        nsmul GCH m L = GCH.zero ∧
        (∀ k : Nat, 0 < k → k < m → nsmul GCH k L ≠ GCH.zero) ∧
        (∀ q : TensorQ GCH, q = tensorQZero GCH) := by
  intro m hm
  have hm0 : 0 < m := by omega
  let D := torsionSurfaceData m hm0
  have hH1 : H1CVanishes D := ⟨fun _ => rfl, fun _ => rfl⟩
  let Lval : D.Pic := (0, ⟨1, by omega⟩)
  have hLtors : IsTorsion D.gH2Z (D.c1 Lval) := by
    refine ⟨m, hm0, ?_⟩
    change nsmul (intTimesFinAbGrp m hm0) m (0, ⟨1, by omega⟩) = (0, ⟨0, hm0⟩)
    rw [nsmul_intTimesFin m hm0 m ⟨1, by omega⟩]
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [Nat.mul_one, Nat.mod_self]
  let L : CH1Zero D := ⟨Lval, (isCH1Zero_iff_c1_torsion D Lval).mpr hLtors⟩
  let GCH := ch1ZeroAbGrp D
  have hQ0 : ∀ q : TensorQ GCH, q = tensorQZero GCH := by
    apply (part1_proof GCH).2.mpr
    intro x
    rcases (isCH1Zero_iff_c1_torsion D x.val).mp x.property with ⟨n, hn, hnx⟩
    refine ⟨n, hn, ?_⟩
    apply Subtype.ext
    rw [nsmul_ch1Zero_val D n x]
    exact hnx
  refine ⟨D, GCH, L, hH1, ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩, ?_, ?_, ?_, hQ0⟩
  · intro h0
    have h2 := congrArg (fun p : Int × Fin m => p.2.val) h0
    exact Nat.one_ne_zero h2
  · apply Subtype.ext
    rw [nsmul_ch1Zero_val D m L]
    change nsmul (intTimesFinAbGrp m hm0) m (0, ⟨1, by omega⟩) = (0, ⟨0, hm0⟩)
    rw [nsmul_intTimesFin m hm0 m ⟨1, by omega⟩]
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [Nat.mul_one, Nat.mod_self]
  · intro k hk0 hkm hEq
    have hval := congrArg Subtype.val hEq
    rw [nsmul_ch1Zero_val D k L] at hval
    change nsmul (intTimesFinAbGrp m hm0) k (0, ⟨1, by omega⟩) = (0, ⟨0, hm0⟩) at hval
    rw [nsmul_intTimesFin m hm0 k ⟨1, by omega⟩] at hval
    have h2 := congrArg (fun p : Int × Fin m => p.2.val) hval
    simp only [Nat.mul_one, Nat.mod_eq_of_lt hkm] at h2
    omega

end OMA.P_mo_146490

theorem OMA.solution : type_of% @OMA.S_mo_146490.main :=
  ⟨OMA.P_mo_146490.part1_proof,
   OMA.P_mo_146490.part2_proof,
   OMA.P_mo_146490.part3_proof,
   OMA.P_mo_146490.part4_proof,
   OMA.P_mo_146490.part5_proof⟩
