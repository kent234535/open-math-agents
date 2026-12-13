import OMAStatements.S_mo_461425

/-!
# Proof of MathOverflow 461425: Is the Weil restriction of an elliptic curve self-dual?

We prove `OMA.S_mo_461425.main` completely constructively (zero `Classical.choice`):
1. Arithmetic in `K = ℚ(√(-3))` and `O_K = ℤ[(1 + √(-3))/2]`: prove `ω²/4 ≠ 0`, `ω̄²/4 ≠ 0`,
   and `(ω²/4).conj = ω̄²/4`.
2. Categorical product, conjugation, and duality utilities in `AVTheory`, including naturality
   and commutation of `(X × Y)ᵛ ≅ Xᵛ × Yᵛ` with `swap` and `σ*`.
3. Effective Galois descent utilities on `QAbelianVar`, Yoneda uniqueness of Weil restriction
   and dual abelian varieties.
4. Explicit construction of `weilResObj T E = Res_{K/ℚ}(E)` and `dualQObj T A = Aᵛ`, proof of
   the canonical duality isomorphism `(Res_{K/ℚ} B)ᵛ ≅ Res_{K/ℚ}(Bᵛ)` over `ℚ`, and
   `Res_{K/ℚ}(E) ≅ Res_{K/ℚ}(σ* E)`.
5. Assembly of `OMA.solution` from the canonical self-duality `E ≅ Eᵛ` of the elliptic curve `E`.
-/

namespace OMA.P_mo_461425

open OMA.S_mo_461425

universe u

/-! ## Section 1: Arithmetic in `K = ℚ(√(-3))` and `O_K` -/

private lemma rat_mul_eq_zero {x y : Rat} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have h1 : x⁻¹ * (x * y) = x⁻¹ * 0 := congrArg (fun t => x⁻¹ * t) h
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel x hx, Rat.one_mul, Rat.mul_zero] at h1
    exact h1

private lemma rat_two_ne_zero : (2 : Rat) ≠ 0 := by decide
private lemma rat_three_ne_zero : (3 : Rat) ≠ 0 := by decide
private lemma rat_four_ne_zero : (4 : Rat) ≠ 0 := by decide

private lemma rat_one_add_one : (1 : Rat) + 1 = 2 := by
  change ((1 : Int) : Rat) + ((1 : Int) : Rat) = ((2 : Int) : Rat)
  rw [← Rat.intCast_add]
  rfl

private lemma rat_half_add_half : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
  have h1 : ((2 : Rat)⁻¹ + (2 : Rat)⁻¹) * 2 = 1 * 2 := by
    rw [Rat.add_mul, Rat.inv_mul_cancel (2 : Rat) rat_two_ne_zero, Rat.one_mul, rat_one_add_one]
  have h2 := congrArg (fun t => t * (2 : Rat)⁻¹) h1
  rw [Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero, Rat.mul_one,
    Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero, Rat.mul_one] at h2
  exact h2

private lemma rat_div_four_eq_zero {x : Rat} (h : x / 4 = 0) : x = 0 := by
  have h1 : (x / 4) * 4 = 0 * 4 := congrArg (fun t => t * 4) h
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel (4 : Rat) rat_four_ne_zero,
    Rat.mul_one, Rat.zero_mul] at h1
  exact h1

private lemma rat_div_two_eq_zero {x : Rat} (h : x / 2 = 0) : x = 0 := by
  have h1 : (x / 2) * 2 = 0 * 2 := congrArg (fun t => t * 2) h
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel (2 : Rat) rat_two_ne_zero,
    Rat.mul_one, Rat.zero_mul] at h1
  exact h1

private lemma rat_intCast_eq_zero {n : Int} (h : (n : Rat) = 0) : n = 0 :=
  congrArg Rat.num h

private lemma qSqrtNeg3_mul_conj (x y : QSqrtNeg3) :
    (x.mul y).conj = x.conj.mul y.conj := by
  cases x with | mk xr xi =>
  cases y with | mk yr yi =>
  simp only [QSqrtNeg3.mul, QSqrtNeg3.conj]
  congr 1
  · rw [Rat.mul_neg, Rat.mul_neg, Rat.neg_mul, Rat.neg_neg]
  · rw [Rat.mul_neg, Rat.neg_mul, Rat.neg_add]

private lemma qSqrtNeg3_div4_conj (x : QSqrtNeg3) :
    x.div4.conj = x.conj.div4 := by
  cases x with | mk xr xi =>
  simp only [QSqrtNeg3.div4, QSqrtNeg3.conj]
  congr 1
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul]

private lemma eisenstein_toK_conj (z : EisensteinInt) :
    z.toK.conj = z.conj.toK := by
  cases z with | mk a b =>
  simp only [EisensteinInt.toK, EisensteinInt.conj, QSqrtNeg3.conj]
  have hneg : ((-b : Int) : Rat) / 2 = -((b : Rat) / 2) := by
    rw [Rat.intCast_neg, Rat.div_def, Rat.div_def, Rat.neg_mul]
  congr 1
  · rw [Rat.intCast_add, hneg, Rat.add_assoc]
    have hb : (b : Rat) + -((b : Rat) / 2) = (b : Rat) / 2 := by
      have h2 : (b : Rat) = (b : Rat) / 2 + (b : Rat) / 2 := by
        rw [Rat.div_def, ← Rat.mul_add, rat_half_add_half, Rat.mul_one]
      have h3 : (b : Rat) / 2 + (b : Rat) / 2 + -((b : Rat) / 2) = (b : Rat) / 2 := by
        rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rw [← h2] at h3
      exact h3
    rw [hb]
  · exact hneg.symm

private lemma curveParam_conj (d : SplitPrimeData) :
    d.curveParam.conj = d.conjCurveParam := by
  simp only [SplitPrimeData.curveParam, SplitPrimeData.conjCurveParam]
  rw [qSqrtNeg3_div4_conj, qSqrtNeg3_mul_conj, eisenstein_toK_conj]

private lemma qSqrtNeg3_sq_eq_zero {x : QSqrtNeg3} (h : x.mul x = QSqrtNeg3.zero) :
    x = QSqrtNeg3.zero := by
  cases x with | mk r i =>
  have hre : r * r - 3 * i * i = 0 := congrArg QSqrtNeg3.re h
  have him : r * i + i * r = 0 := congrArg QSqrtNeg3.im h
  have h2ri : (2 : Rat) * (r * i) = 0 := by
    rw [← rat_one_add_one, Rat.add_mul, Rat.one_mul]
    rw [Rat.mul_comm i r] at him
    exact him
  have hri : r * i = 0 := by
    cases rat_mul_eq_zero h2ri with
    | inl h2 => exact absurd h2 rat_two_ne_zero
    | inr h0 => exact h0
  cases rat_mul_eq_zero hri with
  | inl hr =>
    subst hr
    rw [Rat.zero_mul, Rat.sub_eq_add_neg, Rat.zero_add] at hre
    have h3ii : (3 : Rat) * (i * i) = 0 := by
      rw [← Rat.mul_assoc]
      have hneg := congrArg Neg.neg hre
      rw [Rat.neg_neg, Rat.neg_zero] at hneg
      exact hneg
    have hii : i * i = 0 := by
      cases rat_mul_eq_zero h3ii with
      | inl h3 => exact absurd h3 rat_three_ne_zero
      | inr h0 => exact h0
    have hi : i = 0 := by
      cases rat_mul_eq_zero hii with
      | inl h0 => exact h0
      | inr h0 => exact h0
    subst hi
    rfl
  | inr hi =>
    subst hi
    rw [Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] at hre
    have hr : r = 0 := by
      cases rat_mul_eq_zero hre with
      | inl h0 => exact h0
      | inr h0 => exact h0
    subst hr
    rfl

private lemma curveParam_ne_zero (d : SplitPrimeData) :
    d.curveParam ≠ QSqrtNeg3.zero := by
  intro h
  have hre : (d.ω.toK.mul d.ω.toK).re / 4 = 0 := congrArg QSqrtNeg3.re h
  have him : (d.ω.toK.mul d.ω.toK).im / 4 = 0 := congrArg QSqrtNeg3.im h
  have hsq : d.ω.toK.mul d.ω.toK = QSqrtNeg3.zero := by
    cases hmul : d.ω.toK.mul d.ω.toK with | mk r i =>
    rw [hmul] at hre him
    have hr := rat_div_four_eq_zero hre
    have hi := rat_div_four_eq_zero him
    subst hr; subst hi; rfl
  have hω0 : d.ω.toK = QSqrtNeg3.zero := qSqrtNeg3_sq_eq_zero hsq
  have hb0_rat : (d.ω.b : Rat) / 2 = 0 := congrArg QSqrtNeg3.im hω0
  have hb0 : d.ω.b = 0 := rat_intCast_eq_zero (rat_div_two_eq_zero hb0_rat)
  have ha0_rat : (d.ω.a : Rat) + (d.ω.b : Rat) / 2 = 0 := congrArg QSqrtNeg3.re hω0
  rw [hb0_rat, Rat.add_zero] at ha0_rat
  have ha0 : d.ω.a = 0 := rat_intCast_eq_zero ha0_rat
  have hnorm0 : d.ω.norm = 0 := by
    simp only [EisensteinInt.norm, ha0, hb0]
    rfl
  have hp0 : (d.p : Int) = 0 := d.hω_norm.symm.trans hnorm0
  have hp_nat : d.p = 0 := Int.ofNat.inj hp0
  have hge2 : 2 ≤ d.p := d.hp_prime.1
  rw [hp_nat] at hge2
  exact Nat.not_succ_le_zero 1 hge2

private lemma conjCurveParam_ne_zero (d : SplitPrimeData) :
    d.conjCurveParam ≠ QSqrtNeg3.zero := by
  intro h
  rw [← curveParam_conj d] at h
  apply curveParam_ne_zero d
  cases hc : d.curveParam with | mk r i =>
  rw [hc] at h
  have hr : r = 0 := congrArg QSqrtNeg3.re h
  have hni : -i = 0 := congrArg QSqrtNeg3.im h
  have hi : i = 0 := by
    have h1 := congrArg Neg.neg hni
    rw [Rat.neg_neg, Rat.neg_zero] at h1
    exact h1
  subst hr; subst hi; rfl

/-! ## Section 2: Categorical product, conjugation, and duality utilities in `AVTheory` -/

private def Iso.refl (T : AVTheory.{u}) (X : T.Obj) : Iso T X X where
  hom := T.id X
  inv := T.id X
  hom_inv := T.id_comp (T.id X)
  inv_hom := T.id_comp (T.id X)

private def Iso.symm {T : AVTheory.{u}} {X Y : T.Obj} (e : Iso T X Y) : Iso T Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def Iso.trans {T : AVTheory.{u}} {X Y Z : T.Obj}
    (e₁ : Iso T X Y) (e₂ : Iso T Y Z) : Iso T X Z where
  hom := T.comp e₂.hom e₁.hom
  inv := T.comp e₁.inv e₂.inv
  hom_inv := by
    rw [T.comp_assoc, ← T.comp_assoc e₁.hom, e₁.hom_inv, T.id_comp, e₂.hom_inv]
  inv_hom := by
    rw [T.comp_assoc, ← T.comp_assoc e₂.inv, e₂.inv_hom, T.id_comp, e₁.inv_hom]

private def Iso.mapConj {T : AVTheory.{u}} {X Y : T.Obj} (e : Iso T X Y) :
    Iso T (T.conjObj X) (T.conjObj Y) where
  hom := T.conjMap e.hom
  inv := T.conjMap e.inv
  hom_inv := by rw [← T.conj_comp, e.hom_inv, T.conj_id]
  inv_hom := by rw [← T.conj_comp, e.inv_hom, T.conj_id]

private def Iso.mapDual {T : AVTheory.{u}} {X Y : T.Obj} (e : Iso T X Y) :
    Iso T (T.dualObj X) (T.dualObj Y) where
  hom := T.dualMap e.inv
  inv := T.dualMap e.hom
  hom_inv := by rw [← T.dual_comp, e.hom_inv, T.dual_id]
  inv_hom := by rw [← T.dual_comp, e.inv_hom, T.dual_id]

private lemma pair_ext {T : AVTheory.{u}} {W X Y : T.Obj} {h₁ h₂ : T.Hom W (T.prod X Y)}
    (hf : T.comp T.fst h₁ = T.comp T.fst h₂)
    (hs : T.comp T.snd h₁ = T.comp T.snd h₂) : h₁ = h₂ := by
  rw [← T.pair_eta h₁, ← T.pair_eta h₂, hf, hs]

private def prodMap {T : AVTheory.{u}} {X₁ X₂ Y₁ Y₂ : T.Obj}
    (f : T.Hom X₁ Y₁) (g : T.Hom X₂ Y₂) : T.Hom (T.prod X₁ X₂) (T.prod Y₁ Y₂) :=
  T.pair (T.comp f T.fst) (T.comp g T.snd)

private lemma fst_prodMap {T : AVTheory.{u}} {X₁ X₂ Y₁ Y₂ : T.Obj}
    (f : T.Hom X₁ Y₁) (g : T.Hom X₂ Y₂) :
    T.comp T.fst (prodMap f g) = T.comp f T.fst :=
  T.fst_pair _ _

private lemma snd_prodMap {T : AVTheory.{u}} {X₁ X₂ Y₁ Y₂ : T.Obj}
    (f : T.Hom X₁ Y₁) (g : T.Hom X₂ Y₂) :
    T.comp T.snd (prodMap f g) = T.comp g T.snd :=
  T.snd_pair _ _

private def prodIso {T : AVTheory.{u}} {X₁ X₂ Y₁ Y₂ : T.Obj}
    (e₁ : Iso T X₁ Y₁) (e₂ : Iso T X₂ Y₂) : Iso T (T.prod X₁ X₂) (T.prod Y₁ Y₂) where
  hom := prodMap e₁.hom e₂.hom
  inv := prodMap e₁.inv e₂.inv
  hom_inv := by
    apply pair_ext
    · rw [← T.comp_assoc, fst_prodMap, T.comp_assoc, fst_prodMap, ← T.comp_assoc,
        e₁.hom_inv, T.id_comp, T.comp_id]
    · rw [← T.comp_assoc, snd_prodMap, T.comp_assoc, snd_prodMap, ← T.comp_assoc,
        e₂.hom_inv, T.id_comp, T.comp_id]
  inv_hom := by
    apply pair_ext
    · rw [← T.comp_assoc, fst_prodMap, T.comp_assoc, fst_prodMap, ← T.comp_assoc,
        e₁.inv_hom, T.id_comp, T.comp_id]
    · rw [← T.comp_assoc, snd_prodMap, T.comp_assoc, snd_prodMap, ← T.comp_assoc,
        e₂.inv_hom, T.id_comp, T.comp_id]

private def swapHom (T : AVTheory.{u}) (X Y : T.Obj) : T.Hom (T.prod X Y) (T.prod Y X) :=
  T.pair T.snd T.fst

private lemma fst_swap (T : AVTheory.{u}) (X Y : T.Obj) :
    T.comp T.fst (swapHom T X Y) = T.snd :=
  T.fst_pair _ _

private lemma snd_swap (T : AVTheory.{u}) (X Y : T.Obj) :
    T.comp T.snd (swapHom T X Y) = T.fst :=
  T.snd_pair _ _

private def swapIso (T : AVTheory.{u}) (X Y : T.Obj) : Iso T (T.prod X Y) (T.prod Y X) where
  hom := swapHom T X Y
  inv := swapHom T Y X
  hom_inv := by
    apply pair_ext
    · rw [← T.comp_assoc, fst_swap, snd_swap, T.comp_id]
    · rw [← T.comp_assoc, snd_swap, fst_swap, T.comp_id]
  inv_hom := by
    apply pair_ext
    · rw [← T.comp_assoc, fst_swap, snd_swap, T.comp_id]
    · rw [← T.comp_assoc, snd_swap, fst_swap, T.comp_id]

private def conjInvIso (T : AVTheory.{u}) (X : T.Obj) : Iso T (T.conjObj (T.conjObj X)) X where
  hom := T.conjInvHom X
  inv := T.conjInvInv X
  hom_inv := T.conjInv_hom_inv X
  inv_hom := T.conjInv_inv_hom X

private def conjProdIso (T : AVTheory.{u}) (X Y : T.Obj) :
    Iso T (T.conjObj (T.prod X Y)) (T.prod (T.conjObj X) (T.conjObj Y)) where
  hom := T.conjProdHom X Y
  inv := T.conjProdInv X Y
  hom_inv := T.conjProd_hom_inv X Y
  inv_hom := T.conjProd_inv_hom X Y

private def dualProdIso (T : AVTheory.{u}) (X Y : T.Obj) :
    Iso T (T.dualObj (T.prod X Y)) (T.prod (T.dualObj X) (T.dualObj Y)) where
  hom := T.dualProdHom X Y
  inv := T.dualProdInv X Y
  hom_inv := T.dualProd_hom_inv X Y
  inv_hom := T.dualProd_inv_hom X Y

private def dualConjIso (T : AVTheory.{u}) (X : T.Obj) :
    Iso T (T.conjObj (T.dualObj X)) (T.dualObj (T.conjObj X)) where
  hom := T.dualConjHom X
  inv := T.dualConjInv X
  hom_inv := T.dualConj_hom_inv X
  inv_hom := T.dualConj_inv_hom X

private lemma conjProd_inl (T : AVTheory.{u}) (X Y : T.Obj) :
    T.comp (T.conjProdHom X Y) (T.conjMap (T.pair (T.id X) (T.zero X Y))) =
      T.pair (T.id (T.conjObj X)) (T.zero (T.conjObj X) (T.conjObj Y)) := by
  apply pair_ext
  · rw [← T.comp_assoc, T.conjProd_fst, ← T.conj_comp, T.fst_pair, T.conj_id, T.fst_pair]
  · rw [← T.comp_assoc, T.conjProd_snd, ← T.conj_comp, T.snd_pair, T.conj_zero, T.snd_pair]

private lemma conjProd_inr (T : AVTheory.{u}) (X Y : T.Obj) :
    T.comp (T.conjProdHom X Y) (T.conjMap (T.pair (T.zero Y X) (T.id Y))) =
      T.pair (T.zero (T.conjObj Y) (T.conjObj X)) (T.id (T.conjObj Y)) := by
  apply pair_ext
  · rw [← T.comp_assoc, T.conjProd_fst, ← T.conj_comp, T.fst_pair, T.conj_zero, T.fst_pair]
  · rw [← T.comp_assoc, T.conjProd_snd, ← T.conj_comp, T.snd_pair, T.conj_id, T.snd_pair]

private lemma conjProd_inv_inl (T : AVTheory.{u}) (X Y : T.Obj) :
    T.comp (T.conjProdInv X Y) (T.pair (T.id (T.conjObj X)) (T.zero (T.conjObj X) (T.conjObj Y))) =
      T.conjMap (T.pair (T.id X) (T.zero X Y)) := by
  rw [← conjProd_inl, ← T.comp_assoc, T.conjProd_inv_hom, T.id_comp]

private lemma conjProd_inv_inr (T : AVTheory.{u}) (X Y : T.Obj) :
    T.comp (T.conjProdInv X Y) (T.pair (T.zero (T.conjObj Y) (T.conjObj X)) (T.id (T.conjObj Y))) =
      T.conjMap (T.pair (T.zero Y X) (T.id Y)) := by
  rw [← conjProd_inr, ← T.comp_assoc, T.conjProd_inv_hom, T.id_comp]

private lemma dualProd_prodMap {T : AVTheory.{u}} {X₁ X₂ Y₁ Y₂ : T.Obj}
    (f : T.Hom X₁ Y₁) (g : T.Hom X₂ Y₂) :
    T.comp (T.dualProdHom X₁ X₂) (T.dualMap (prodMap f g)) =
      T.comp (prodMap (T.dualMap f) (T.dualMap g)) (T.dualProdHom Y₁ Y₂) := by
  apply pair_ext
  · rw [← T.comp_assoc, T.dualProd_fst, ← T.dual_comp, ← T.comp_assoc, fst_prodMap,
      T.comp_assoc, T.dualProd_fst, ← T.dual_comp]
    congr 1
    apply pair_ext
    · rw [← T.comp_assoc, fst_prodMap, T.comp_assoc, T.fst_pair, T.comp_id,
        ← T.comp_assoc, T.fst_pair, T.id_comp]
    · rw [← T.comp_assoc, snd_prodMap, T.comp_assoc, T.snd_pair, T.comp_zero,
        ← T.comp_assoc, T.snd_pair, T.zero_comp]
  · rw [← T.comp_assoc, T.dualProd_snd, ← T.dual_comp, ← T.comp_assoc, snd_prodMap,
      T.comp_assoc, T.dualProd_snd, ← T.dual_comp]
    congr 1
    apply pair_ext
    · rw [← T.comp_assoc, fst_prodMap, T.comp_assoc, T.fst_pair, T.comp_zero,
        ← T.comp_assoc, T.fst_pair, T.zero_comp]
    · rw [← T.comp_assoc, snd_prodMap, T.comp_assoc, T.snd_pair, T.comp_id,
        ← T.comp_assoc, T.snd_pair, T.id_comp]

private lemma dualProd_swap (T : AVTheory.{u}) (X Y : T.Obj) :
    T.comp (T.dualProdHom X Y) (T.dualMap (swapHom T X Y)) =
      T.comp (swapHom T (T.dualObj Y) (T.dualObj X)) (T.dualProdHom Y X) := by
  apply pair_ext
  · rw [← T.comp_assoc, T.dualProd_fst, ← T.dual_comp, ← T.comp_assoc,
      fst_swap, T.dualProd_snd]
    congr 1
    apply pair_ext
    · rw [← T.comp_assoc, fst_swap, T.snd_pair, T.fst_pair]
    · rw [← T.comp_assoc, snd_swap, T.fst_pair, T.snd_pair]
  · rw [← T.comp_assoc, T.dualProd_snd, ← T.dual_comp, ← T.comp_assoc,
      snd_swap, T.dualProd_fst]
    congr 1
    apply pair_ext
    · rw [← T.comp_assoc, fst_swap, T.snd_pair, T.fst_pair]
    · rw [← T.comp_assoc, snd_swap, T.fst_pair, T.snd_pair]

private lemma dualProd_conj (T : AVTheory.{u}) (X Y : T.Obj) :
    T.comp (prodMap (T.dualConjHom X) (T.dualConjHom Y))
      (T.comp (T.conjProdHom (T.dualObj X) (T.dualObj Y)) (T.conjMap (T.dualProdHom X Y))) =
    T.comp (T.dualProdHom (T.conjObj X) (T.conjObj Y))
      (T.comp (T.dualMap (T.conjProdInv X Y)) (T.dualConjHom (T.prod X Y))) := by
  apply pair_ext
  · rw [← T.comp_assoc, fst_prodMap, T.comp_assoc, ← T.comp_assoc T.fst, T.conjProd_fst,
      ← T.conj_comp, T.dualProd_fst, T.dualConj_nat,
      ← T.comp_assoc, T.dualProd_fst, ← T.comp_assoc, ← T.dual_comp, conjProd_inv_inl]
  · rw [← T.comp_assoc, snd_prodMap, T.comp_assoc, ← T.comp_assoc T.snd, T.conjProd_snd,
      ← T.conj_comp, T.dualProd_snd, T.dualConj_nat,
      ← T.comp_assoc, T.dualProd_snd, ← T.comp_assoc, ← T.dual_comp, conjProd_inv_inr]

private lemma conjInv_inv_eq_of_cocycle {T : AVTheory.{u}} (A : QAbelianVar T) :
    T.comp (T.conjMap A.descent.inv) A.descent.inv = T.conjInvInv A.base := by
  have h1 : T.comp (T.conjInvHom A.base) (T.comp (T.conjMap A.descent.inv) A.descent.inv) =
      T.id A.base := by
    rw [← A.cocycle, T.comp_assoc, ← T.comp_assoc (T.conjMap A.descent.hom),
      ← T.conj_comp, A.descent.hom_inv, T.conj_id, T.id_comp, A.descent.hom_inv]
  have h2 := congrArg (T.comp (T.conjInvInv A.base)) h1
  rw [← T.comp_assoc, T.conjInv_inv_hom, T.id_comp, T.comp_id] at h2
  exact h2

private lemma conjInv_comp_conjDescentInv {T : AVTheory.{u}} (A : QAbelianVar T) :
    T.comp (T.conjInvHom A.base) (T.conjMap A.descent.inv) = A.descent.hom := by
  rw [← A.cocycle, T.comp_assoc, ← T.conj_comp, A.descent.hom_inv, T.conj_id, T.comp_id]

/-! ## Section 3: `ℚ`-abelian variety morphisms, isomorphisms, and uniqueness -/

private def QAbelianVarHom.id {T : AVTheory.{u}} (A : QAbelianVar T) :
    QAbelianVarHom T A A where
  hom := T.id A.base
  comm := by rw [T.id_comp, T.conj_id, T.comp_id]

private def QAbelianVarHom.comp {T : AVTheory.{u}} {A B C : QAbelianVar T}
    (g : QAbelianVarHom T B C) (f : QAbelianVarHom T A B) :
    QAbelianVarHom T A C where
  hom := T.comp g.hom f.hom
  comm := by
    rw [T.comp_assoc, f.comm, ← T.comp_assoc, g.comm, T.comp_assoc, ← T.conj_comp]

private lemma toK_comp {T : AVTheory.{u}} {E : T.Obj} {A B₁ B₂ : QAbelianVar T}
    (h : IsWeilRestriction T E A) (g : QAbelianVarHom T B₂ A) (f : QAbelianVarHom T B₁ B₂) :
    h.toK (QAbelianVarHom.comp g f) = T.comp (h.toK g) f.hom :=
  h.toK_nat g f

private def QAbelianVarIso.symm {T : AVTheory.{u}} {A B : QAbelianVar T}
    (e : QAbelianVarIso T A B) : QAbelianVarIso T B A where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def QAbelianVarIso.trans {T : AVTheory.{u}} {A B C : QAbelianVar T}
    (e₁ : QAbelianVarIso T A B) (e₂ : QAbelianVarIso T B C) :
    QAbelianVarIso T A C where
  hom := QAbelianVarHom.comp e₂.hom e₁.hom
  inv := QAbelianVarHom.comp e₁.inv e₂.inv
  hom_inv := by
    change T.comp (T.comp e₂.hom.hom e₁.hom.hom) (T.comp e₁.inv.hom e₂.inv.hom) = T.id C.base
    rw [T.comp_assoc, ← T.comp_assoc e₁.hom.hom, e₁.hom_inv, T.id_comp, e₂.hom_inv]
  inv_hom := by
    change T.comp (T.comp e₁.inv.hom e₂.inv.hom) (T.comp e₂.hom.hom e₁.hom.hom) = T.id A.base
    rw [T.comp_assoc, ← T.comp_assoc e₂.inv.hom, e₂.inv_hom, T.id_comp, e₁.inv_hom]

private def qIsoToBase {T : AVTheory.{u}} {A B : QAbelianVar T}
    (e : QAbelianVarIso T A B) : Iso T A.base B.base where
  hom := e.hom.hom
  inv := e.inv.hom
  hom_inv := e.hom_inv
  inv_hom := e.inv_hom

private def qIsoOfBase {T : AVTheory.{u}} {A B : QAbelianVar T}
    (e : Iso T A.base B.base)
    (hcomm : T.comp e.hom A.descent.hom = T.comp B.descent.hom (T.conjMap e.hom)) :
    QAbelianVarIso T A B where
  hom := ⟨e.hom, hcomm⟩
  inv := ⟨e.inv, by
    have h1 := congrArg (fun k => T.comp e.inv (T.comp k (T.conjMap e.inv))) hcomm
    rw [T.comp_assoc e.hom, ← T.comp_assoc e.inv e.hom, e.inv_hom, T.id_comp,
      T.comp_assoc B.descent.hom, ← T.conj_comp, e.hom_inv, T.conj_id, T.comp_id] at h1
    exact h1.symm⟩
  hom_inv := e.hom_inv
  inv_hom := e.inv_hom

private def weilRestriction_unique {T : AVTheory.{u}} {E : T.Obj} {A₁ A₂ : QAbelianVar T}
    (h₁ : IsWeilRestriction T E A₁) (h₂ : IsWeilRestriction T E A₂) :
    QAbelianVarIso T A₁ A₂ where
  hom := h₂.fromK (h₁.toK (QAbelianVarHom.id A₁))
  inv := h₁.fromK (h₂.toK (QAbelianVarHom.id A₂))
  hom_inv := by
    have hcomp := h₂.fromK_toK (QAbelianVarHom.comp (h₂.fromK (h₁.toK (QAbelianVarHom.id A₁)))
      (h₁.fromK (h₂.toK (QAbelianVarHom.id A₂))))
    have hid := h₂.fromK_toK (QAbelianVarHom.id A₂)
    have hto : h₂.toK (QAbelianVarHom.comp (h₂.fromK (h₁.toK (QAbelianVarHom.id A₁)))
        (h₁.fromK (h₂.toK (QAbelianVarHom.id A₂)))) = h₂.toK (QAbelianVarHom.id A₂) := by
      rw [toK_comp, h₂.toK_fromK, ← toK_comp]
      have h1id : QAbelianVarHom.comp (QAbelianVarHom.id A₁)
          (h₁.fromK (h₂.toK (QAbelianVarHom.id A₂))) =
          h₁.fromK (h₂.toK (QAbelianVarHom.id A₂)) := by
        cases h₁.fromK (h₂.toK (QAbelianVarHom.id A₂)) with | mk f hf =>
        simp only [QAbelianVarHom.comp, QAbelianVarHom.id]
        congr 1
        exact T.id_comp f
      rw [h1id, h₁.toK_fromK]
    change (QAbelianVarHom.comp (h₂.fromK (h₁.toK (QAbelianVarHom.id A₁)))
      (h₁.fromK (h₂.toK (QAbelianVarHom.id A₂)))).hom = (QAbelianVarHom.id A₂).hom
    rw [← hcomp, hto, hid]
  inv_hom := by
    have hcomp := h₁.fromK_toK (QAbelianVarHom.comp (h₁.fromK (h₂.toK (QAbelianVarHom.id A₂)))
      (h₂.fromK (h₁.toK (QAbelianVarHom.id A₁))))
    have hid := h₁.fromK_toK (QAbelianVarHom.id A₁)
    have hto : h₁.toK (QAbelianVarHom.comp (h₁.fromK (h₂.toK (QAbelianVarHom.id A₂)))
        (h₂.fromK (h₁.toK (QAbelianVarHom.id A₁)))) = h₁.toK (QAbelianVarHom.id A₁) := by
      rw [toK_comp, h₁.toK_fromK, ← toK_comp]
      have h2id : QAbelianVarHom.comp (QAbelianVarHom.id A₂)
          (h₂.fromK (h₁.toK (QAbelianVarHom.id A₁))) =
          h₂.fromK (h₁.toK (QAbelianVarHom.id A₁)) := by
        cases h₂.fromK (h₁.toK (QAbelianVarHom.id A₁)) with | mk f hf =>
        simp only [QAbelianVarHom.comp, QAbelianVarHom.id]
        congr 1
        exact T.id_comp f
      rw [h2id, h₂.toK_fromK]
    change (QAbelianVarHom.comp (h₁.fromK (h₂.toK (QAbelianVarHom.id A₂)))
      (h₂.fromK (h₁.toK (QAbelianVarHom.id A₁)))).hom = (QAbelianVarHom.id A₁).hom
    rw [← hcomp, hto, hid]

private def weilRestriction_transport {T : AVTheory.{u}} {E₁ E₂ : T.Obj} {A₁ A₂ : QAbelianVar T}
    (eE : Iso T E₁ E₂) (eA : QAbelianVarIso T A₁ A₂)
    (h₁ : IsWeilRestriction T E₁ A₁) : IsWeilRestriction T E₂ A₂ where
  toK g := T.comp eE.hom (h₁.toK (QAbelianVarHom.comp eA.inv g))
  fromK f := QAbelianVarHom.comp eA.hom (h₁.fromK (T.comp eE.inv f))
  toK_fromK f := by
    have hcancel : QAbelianVarHom.comp eA.inv (QAbelianVarHom.comp eA.hom
        (h₁.fromK (T.comp eE.inv f))) = h₁.fromK (T.comp eE.inv f) := by
      cases h₁.fromK (T.comp eE.inv f) with | mk k hk =>
      simp only [QAbelianVarHom.comp]
      congr 1
      rw [← T.comp_assoc, eA.inv_hom, T.id_comp]
    rw [hcancel, h₁.toK_fromK, ← T.comp_assoc, eE.hom_inv, T.id_comp]
  fromK_toK g := by
    change T.comp eA.hom.hom
      (h₁.fromK (T.comp eE.inv (T.comp eE.hom (h₁.toK (QAbelianVarHom.comp eA.inv g))))).hom = g.hom
    rw [← T.comp_assoc, eE.inv_hom, T.id_comp, h₁.fromK_toK]
    change T.comp eA.hom.hom (T.comp eA.inv.hom g.hom) = g.hom
    rw [← T.comp_assoc, eA.hom_inv, T.id_comp]
  toK_nat g h := by
    have hassoc : QAbelianVarHom.comp eA.inv (QAbelianVarHom.comp g h) =
        QAbelianVarHom.comp (QAbelianVarHom.comp eA.inv g) h := by
      simp only [QAbelianVarHom.comp]
      congr 1
      exact (T.comp_assoc eA.inv.hom g.hom h.hom).symm
    change T.comp eE.hom (h₁.toK (QAbelianVarHom.comp eA.inv (QAbelianVarHom.comp g h))) =
      T.comp (T.comp eE.hom (h₁.toK (QAbelianVarHom.comp eA.inv g))) h.hom
    rw [hassoc, toK_comp, T.comp_assoc]

private def dualQAbelianVar_of_iso {T : AVTheory.{u}} {A B A_dual B_dual : QAbelianVar T}
    (e : QAbelianVarIso T A B)
    (hA : IsDualQAbelianVar T A A_dual) (hB : IsDualQAbelianVar T B B_dual) :
    QAbelianVarIso T A_dual B_dual := by
  let baseE : Iso T A_dual.base B_dual.base :=
    Iso.trans hA.baseIso (Iso.trans (Iso.mapDual (qIsoToBase e)) (Iso.symm hB.baseIso))
  refine qIsoOfBase baseE ?_
  dsimp only [baseE, Iso.trans, Iso.symm, Iso.mapDual, qIsoToBase]
  have hBinv : T.comp B_dual.descent.hom (T.conjMap hB.baseIso.inv) =
      T.comp hB.baseIso.inv (T.comp (T.dualMap B.descent.inv) (T.dualConjHom B.base)) := by
    have h1 := congrArg (fun k => T.comp hB.baseIso.inv (T.comp k (T.conjMap hB.baseIso.inv)))
      hB.descent_compat
    rw [T.comp_assoc hB.baseIso.hom, ← T.comp_assoc hB.baseIso.inv hB.baseIso.hom,
      hB.baseIso.inv_hom, T.id_comp, T.comp_assoc (T.dualMap B.descent.inv),
      T.comp_assoc (T.dualConjHom B.base), ← T.conj_comp, hB.baseIso.hom_inv,
      T.conj_id, T.comp_id] at h1
    exact h1
  have heinv : T.comp (T.conjMap e.inv.hom) B.descent.inv = T.comp A.descent.inv e.inv.hom := by
    have h1 := congrArg (fun k => T.comp A.descent.inv (T.comp k B.descent.inv)) e.inv.comm
    rw [T.comp_assoc e.inv.hom, B.descent.hom_inv, T.comp_id,
      T.comp_assoc A.descent.hom, ← T.comp_assoc A.descent.inv A.descent.hom,
      A.descent.inv_hom, T.id_comp] at h1
    exact h1.symm
  rw [T.comp_assoc, T.comp_assoc, hA.descent_compat]
  rw [T.conj_comp, T.conj_comp, ← T.comp_assoc B_dual.descent.hom, ← T.comp_assoc B_dual.descent.hom, hBinv]
  simp only [T.comp_assoc]
  congr 1
  rw [← T.comp_assoc (T.dualMap e.inv.hom), ← T.dual_comp, ← heinv, T.dual_comp,
    ← T.comp_assoc (T.dualConjHom B.base), T.dualConj_nat]
  simp only [T.comp_assoc]

/-! ## Section 4: Explicit constructions `weilResObj`, `dualQObj`, and duality isomorphism -/

private def weilResDescentIso (T : AVTheory.{u}) (E : T.Obj) :
    Iso T (T.conjObj (T.prod E (T.conjObj E))) (T.prod E (T.conjObj E)) :=
  Iso.trans (conjProdIso T E (T.conjObj E))
    (Iso.trans (prodIso (Iso.refl T (T.conjObj E)) (conjInvIso T E))
      (swapIso T (T.conjObj E) E))

private lemma fst_weilResDescent (T : AVTheory.{u}) (E : T.Obj) :
    T.comp T.fst (weilResDescentIso T E).hom = T.comp (T.conjInvHom E) (T.conjMap T.snd) := by
  dsimp only [weilResDescentIso, Iso.trans, swapIso, prodIso, Iso.refl, conjInvIso, conjProdIso]
  rw [← T.comp_assoc, ← T.comp_assoc, fst_swap, snd_prodMap, T.comp_assoc, T.conjProd_snd]

private lemma snd_weilResDescent (T : AVTheory.{u}) (E : T.Obj) :
    T.comp T.snd (weilResDescentIso T E).hom = T.conjMap T.fst := by
  dsimp only [weilResDescentIso, Iso.trans, swapIso, prodIso, Iso.refl, conjInvIso, conjProdIso]
  rw [← T.comp_assoc, ← T.comp_assoc, snd_swap, fst_prodMap, T.id_comp, T.conjProd_fst]

private def weilResObj (T : AVTheory.{u}) (E : T.Obj) : QAbelianVar T where
  base := T.prod E (T.conjObj E)
  descent := weilResDescentIso T E
  cocycle := by
    apply pair_ext
    · rw [← T.comp_assoc, fst_weilResDescent, T.comp_assoc, ← T.conj_comp,
        snd_weilResDescent, ← T.conjInv_nat]
    · rw [← T.comp_assoc, snd_weilResDescent, ← T.conj_comp, fst_weilResDescent,
        T.conj_comp, T.conjInv_coh, ← T.conjInv_nat]

private def weilResObj_isWeilRestriction (T : AVTheory.{u}) (E : T.Obj) :
    IsWeilRestriction T E (weilResObj T E) where
  toK g := T.comp T.fst g.hom
  fromK {B} f :=
    { hom := T.pair f (T.comp (T.conjMap f) B.descent.inv)
      comm := by
        dsimp only [weilResObj]
        apply pair_ext
        · rw [← T.comp_assoc, T.fst_pair, ← T.comp_assoc, fst_weilResDescent,
            T.comp_assoc, ← T.conj_comp, T.snd_pair, T.conj_comp, ← T.comp_assoc,
            ← T.conjInv_nat, T.comp_assoc, conjInv_comp_conjDescentInv]
        · rw [← T.comp_assoc, T.snd_pair, T.comp_assoc, B.descent.inv_hom, T.comp_id,
            ← T.comp_assoc, snd_weilResDescent, ← T.conj_comp, T.fst_pair] }
  toK_fromK f := T.fst_pair _ _
  fromK_toK {B} g := by
    have hcomm := g.comm
    dsimp only [weilResObj] at g hcomm ⊢
    apply pair_ext
    · exact T.fst_pair _ _
    · rw [T.snd_pair, T.conj_comp, ← snd_weilResDescent]
      have h1 : T.comp (T.comp T.snd (weilResDescentIso T E).hom) (T.conjMap g.hom) =
          T.comp T.snd (T.comp g.hom B.descent.hom) := by
        rw [T.comp_assoc, ← hcomm]
      rw [h1, T.comp_assoc, T.comp_assoc, B.descent.hom_inv, T.comp_id]
  toK_nat g h := (T.comp_assoc T.fst g.hom h.hom).symm

private def weilResObj_mapIso {T : AVTheory.{u}} {E₁ E₂ : T.Obj} (e : Iso T E₁ E₂) :
    QAbelianVarIso T (weilResObj T E₁) (weilResObj T E₂) := by
  refine qIsoOfBase (prodIso e (Iso.mapConj e)) ?_
  dsimp only [weilResObj, prodIso, Iso.mapConj]
  apply pair_ext
  · rw [← T.comp_assoc, fst_prodMap, T.comp_assoc, fst_weilResDescent]
    rw [← T.comp_assoc T.fst, fst_weilResDescent, T.comp_assoc, ← T.conj_comp, snd_prodMap,
      T.conj_comp, ← T.comp_assoc, T.conjInv_nat, T.comp_assoc]
  · rw [← T.comp_assoc, snd_prodMap, T.comp_assoc, snd_weilResDescent]
    rw [← T.comp_assoc T.snd, snd_weilResDescent, ← T.conj_comp T.fst, fst_prodMap, T.conj_comp]

private def weilResObj_conjIso (T : AVTheory.{u}) (E : T.Obj) :
    QAbelianVarIso T (weilResObj T E) (weilResObj T (T.conjObj E)) := by
  let baseE : Iso T (T.prod E (T.conjObj E)) (T.prod (T.conjObj E) (T.conjObj (T.conjObj E))) :=
    Iso.trans (swapIso T E (T.conjObj E))
      (prodIso (Iso.refl T (T.conjObj E)) (Iso.symm (conjInvIso T E)))
  refine qIsoOfBase baseE ?_
  dsimp only [baseE, weilResObj, Iso.trans, Iso.symm, Iso.refl, swapIso, prodIso, conjInvIso]
  apply pair_ext
  · rw [← T.comp_assoc, ← T.comp_assoc, fst_prodMap, T.id_comp, fst_swap, snd_weilResDescent]
    rw [← T.comp_assoc, fst_weilResDescent, T.comp_assoc, ← T.conj_comp, ← T.comp_assoc,
      snd_prodMap, T.comp_assoc, snd_swap, T.conj_comp, ← T.comp_assoc,
      ← T.conjInv_coh, ← T.conj_comp, T.conjInv_hom_inv, T.conj_id, T.id_comp]
  · rw [← T.comp_assoc, ← T.comp_assoc, snd_prodMap, T.comp_assoc (T.conjInvInv E),
      ← T.comp_assoc T.snd, snd_swap, T.comp_assoc (T.conjInvInv E), fst_weilResDescent,
      ← T.comp_assoc, T.conjInv_inv_hom, T.id_comp]
    rw [snd_weilResDescent, ← T.conj_comp, ← T.comp_assoc,
      fst_prodMap, T.id_comp, fst_swap]

private def dualQObj (T : AVTheory.{u}) (A : QAbelianVar T) : QAbelianVar T where
  base := T.dualObj A.base
  descent := Iso.trans (dualConjIso T A.base) (Iso.mapDual A.descent)
  cocycle := by
    dsimp only [Iso.trans, dualConjIso, Iso.mapDual]
    rw [T.conj_comp, T.comp_assoc (T.dualMap A.descent.inv),
      ← T.comp_assoc (T.dualConjHom A.base), T.dualConj_nat,
      T.comp_assoc (T.dualMap (T.conjMap A.descent.inv)),
      ← T.comp_assoc (T.dualMap A.descent.inv), ← T.dual_comp,
      conjInv_inv_eq_of_cocycle A, T.dualConj_inv_coh]

private def dualQObj_isDual (T : AVTheory.{u}) (A : QAbelianVar T) :
    IsDualQAbelianVar T A (dualQObj T A) where
  baseIso := Iso.refl T (T.dualObj A.base)
  descent_compat := by
    dsimp only [dualQObj, Iso.refl, Iso.trans, dualConjIso, Iso.mapDual]
    rw [T.id_comp, T.conj_id, T.comp_id]

/-- Canonical duality isomorphism `(Res_{K/ℚ} B)ᵛ ≅ Res_{K/ℚ}(Bᵛ)` over `ℚ`. -/
private def dual_weilRes_iso (T : AVTheory.{u}) (B : T.Obj) :
    QAbelianVarIso T (dualQObj T (weilResObj T B)) (weilResObj T (T.dualObj B)) := by
  let baseE : Iso T (T.dualObj (T.prod B (T.conjObj B)))
      (T.prod (T.dualObj B) (T.conjObj (T.dualObj B))) :=
    Iso.trans (dualProdIso T B (T.conjObj B))
      (prodIso (Iso.refl T (T.dualObj B)) (Iso.symm (dualConjIso T B)))
  refine qIsoOfBase baseE ?_
  dsimp only [baseE, dualQObj, weilResObj, Iso.trans, Iso.symm, Iso.refl, Iso.mapDual,
    dualProdIso, prodIso, dualConjIso]
  have hinv : (weilResDescentIso T B).inv =
      T.comp (T.conjProdInv B (T.conjObj B))
        (T.comp (prodMap (T.id (T.conjObj B)) (T.conjInvInv B))
          (swapHom T B (T.conjObj B))) := rfl
  rw [hinv, T.dual_comp, T.dual_comp]
  rw [T.comp_assoc (prodMap (T.id (T.dualObj B)) (T.dualConjInv B)),
    ← T.comp_assoc (T.dualProdHom B (T.conjObj B)),
    ← T.comp_assoc (T.dualProdHom B (T.conjObj B)),
    ← T.comp_assoc (T.dualProdHom B (T.conjObj B)),
    dualProd_swap,
    T.comp_assoc (swapHom T (T.dualObj (T.conjObj B)) (T.dualObj B)),
    dualProd_prodMap,
    T.dual_id]
  simp only [T.comp_assoc]
  rw [← dualProd_conj]
  apply pair_ext
  · rw [← T.comp_assoc T.fst, fst_prodMap, T.id_comp, ← T.comp_assoc T.fst, fst_swap,
      ← T.comp_assoc T.snd, snd_prodMap, T.comp_assoc, ← T.comp_assoc T.snd, snd_prodMap,
      T.comp_assoc, ← T.comp_assoc T.snd, T.conjProd_snd]
    have hr : T.comp (T.conjMap T.snd)
        (T.conjMap (T.comp (prodMap (T.id (T.dualObj B)) (T.dualConjInv B))
          (T.dualProdHom B (T.conjObj B)))) =
        T.comp (T.conjMap (T.dualConjInv B))
          (T.conjMap (T.comp T.snd (T.dualProdHom B (T.conjObj B)))) := by
      rw [← T.conj_comp, ← T.comp_assoc, snd_prodMap, T.comp_assoc, T.conj_comp]
    rw [← T.comp_assoc T.fst, fst_weilResDescent, T.comp_assoc, hr,
      ← T.comp_assoc (T.conjInvHom (T.dualObj B))]
    have hstep : T.comp (T.conjInvHom (T.dualObj B)) (T.conjMap (T.dualConjInv B)) =
        T.comp (T.dualMap (T.conjInvInv B)) (T.dualConjHom (T.conjObj B)) := by
      have h1 := congrArg (fun k => T.comp k (T.conjMap (T.dualConjInv B))) (T.dualConj_inv_coh B)
      rw [T.comp_assoc, T.comp_assoc, ← T.conj_comp, T.dualConj_hom_inv, T.conj_id, T.comp_id] at h1
      exact h1.symm
    rw [hstep, T.conj_comp]
    simp only [T.comp_assoc]
  · rw [← T.comp_assoc T.snd, snd_prodMap, T.comp_assoc, ← T.comp_assoc T.snd, snd_swap,
      ← T.comp_assoc T.fst, fst_prodMap, T.id_comp,
      ← T.comp_assoc T.fst, fst_prodMap, T.comp_assoc, ← T.comp_assoc T.fst, T.conjProd_fst,
      ← T.comp_assoc (T.dualConjInv B), T.dualConj_inv_hom, T.id_comp]
    rw [← T.comp_assoc T.snd, snd_weilResDescent]
    have hr : T.comp (T.conjMap T.fst)
        (T.conjMap (T.comp (prodMap (T.id (T.dualObj B)) (T.dualConjInv B))
          (T.dualProdHom B (T.conjObj B)))) =
        T.conjMap (T.comp T.fst (T.dualProdHom B (T.conjObj B))) := by
      rw [← T.conj_comp, ← T.comp_assoc, fst_prodMap, T.id_comp]
    rw [hr, T.conj_comp]

private def ellipticConjIso (T : AVTheory.{u}) {c₁ c₂ : QSqrtNeg3} (h : c₁.conj = c₂)
    (hc₁ : c₁ ≠ QSqrtNeg3.zero) (hc₂ : c₂ ≠ QSqrtNeg3.zero) :
    Iso T (T.conjObj (T.ellipticCurve c₁ hc₁)) (T.ellipticCurve c₂ hc₂) := by
  subst h
  exact
    { hom := T.conjEllipticHom c₁ hc₁ hc₂
      inv := T.conjEllipticInv c₁ hc₁ hc₂
      hom_inv := T.conjElliptic_hom_inv c₁ hc₁ hc₂
      inv_hom := T.conjElliptic_inv_hom c₁ hc₁ hc₂ }

end OMA.P_mo_461425

/-! ## Section 5: Main theorem assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_461425.main := by
  intro T d
  open OMA.S_mo_461425 OMA.P_mo_461425 in
  have hc : d.curveParam ≠ QSqrtNeg3.zero := curveParam_ne_zero d
  have hc_bar : d.conjCurveParam ≠ QSqrtNeg3.zero := conjCurveParam_ne_zero d
  refine ⟨hc, hc_bar, ?_, ?_⟩
  · let E := T.ellipticCurve d.curveParam hc
    let W := weilResObj T E
    exact ⟨W, ⟨weilResObj_isWeilRestriction T E⟩, dualQObj T W, ⟨dualQObj_isDual T W⟩⟩
  · intro A hA A_dual hDual
    let E := T.ellipticCurve d.curveParam hc
    let E_bar := T.ellipticCurve d.conjCurveParam hc_bar
    let W := weilResObj T E
    let isoAW : QAbelianVarIso T A W :=
      weilRestriction_unique hA (weilResObj_isWeilRestriction T E)
    let eSelf : Iso T E (T.dualObj E) :=
      ⟨T.ellipticSelfDualHom d.curveParam hc, T.ellipticSelfDualInv d.curveParam hc,
        T.ellipticSelfDual_hom_inv d.curveParam hc, T.ellipticSelfDual_inv_hom d.curveParam hc⟩
    let isoSelf : QAbelianVarIso T A A_dual :=
      QAbelianVarIso.trans isoAW
        (QAbelianVarIso.trans (weilResObj_mapIso eSelf)
          (QAbelianVarIso.trans (QAbelianVarIso.symm (dual_weilRes_iso T E))
            (dualQAbelianVar_of_iso (QAbelianVarIso.symm isoAW) (dualQObj_isDual T W) hDual)))
    let eConj : Iso T (T.conjObj E) E_bar :=
      ellipticConjIso T (curveParam_conj d) hc hc_bar
    let isoBase : Iso T A.base (T.prod E E_bar) :=
      Iso.trans (qIsoToBase isoAW) (prodIso (Iso.refl T E) eConj)
    let hResBar : IsWeilRestriction T E_bar A :=
      weilRestriction_transport eConj
        (QAbelianVarIso.trans (QAbelianVarIso.symm (weilResObj_conjIso T E))
          (QAbelianVarIso.symm isoAW))
        (weilResObj_isWeilRestriction T (T.conjObj E))
    exact ⟨⟨isoSelf⟩, ⟨isoBase⟩, ⟨hResBar⟩⟩
