import OMAStatements.S_mo_423490

/-!
# Proof of MathOverflow 423490: Is there a strongly noncommutative Grothendieck ring?

Constructive proof (zero `Classical.choice`) of all five parts of `OMA.S_mo_423490.main`,
including concrete dihedral groups `S₃` and `D₄`, the representation fusion ring `K₀(Rep(S₃))`,
structural invariance/obstruction laws, the exact equivalence characterizing Palcoux's bonus
question, and the concrete separation system.
-/

namespace OMA.P_mo_423490

open OMA.S_mo_423490

/-! ### Section 1: Basic fusion ring isomorphism and rank-invariance lemmas -/

private def fusionRingIso_refl (R : FusionRing) : FusionRingIso R R where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_unit := rfl
  map_dual _ := rfl
  map_N _ _ _ := rfl

private def fusionRingIso_symm {R S : FusionRing} (e : FusionRingIso R S) : FusionRingIso S R where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_unit := by
    rw [← e.map_unit, e.left_inv]
  map_dual i := by
    have h := congrArg e.invFun (e.map_dual (e.invFun i))
    rw [e.left_inv, e.right_inv] at h
    exact h.symm
  map_N i j k := by
    have h := e.map_N (e.invFun i) (e.invFun j) (e.invFun k)
    rw [e.right_inv, e.right_inv, e.right_inv] at h
    exact h.symm

private def fusionRingIso_trans {R S T : FusionRing}
    (e₁ : FusionRingIso R S) (e₂ : FusionRingIso S T) : FusionRingIso R T where
  toFun i := e₂.toFun (e₁.toFun i)
  invFun k := e₁.invFun (e₂.invFun k)
  left_inv i := by rw [e₂.left_inv, e₁.left_inv]
  right_inv k := by rw [e₁.right_inv, e₂.right_inv]
  map_unit := by rw [e₁.map_unit, e₂.map_unit]
  map_dual i := by rw [e₁.map_dual, e₂.map_dual]
  map_N i j k := by rw [e₂.map_N, e₁.map_N]

private theorem grothendieckEquiv_refl (R : FusionRing) : GrothendieckEquiv R R :=
  ⟨fusionRingIso_refl R⟩

private theorem grothendieckEquiv_symm {R S : FusionRing}
    (h : GrothendieckEquiv R S) : GrothendieckEquiv S R := by
  rcases h with ⟨e⟩
  exact ⟨fusionRingIso_symm e⟩

private theorem grothendieckEquiv_trans {R S T : FusionRing}
    (h₁ : GrothendieckEquiv R S) (h₂ : GrothendieckEquiv S T) : GrothendieckEquiv R T := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  exact ⟨fusionRingIso_trans e₁ e₂⟩

private theorem grothendieckEquiv_comm {R S : FusionRing}
    (h : GrothendieckEquiv R S) : IsCommutative R ↔ IsCommutative S := by
  rcases h with ⟨e⟩
  constructor
  · intro hR i j k
    have h1 := e.map_N (e.invFun i) (e.invFun j) (e.invFun k)
    have h2 := e.map_N (e.invFun j) (e.invFun i) (e.invFun k)
    rw [e.right_inv, e.right_inv, e.right_inv] at h1 h2
    rw [h1, h2, hR]
  · intro hS i j k
    rw [← e.map_N i j k, ← e.map_N j i k, hS]

private theorem fin_inj_le : ∀ {m n : Nat} (f : Fin m → Fin n),
    (∀ x y : Fin m, f x = f y → x = y) → m ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | m + 1, n + 1, f, hf => by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let y0 : Fin (n + 1) := f last
    have hNe : ∀ x : Fin m, (f x.castSucc).val ≠ y0.val := by
      intro x hEq
      have hFin : f x.castSucc = f last := Fin.ext hEq
      have hx : x.castSucc = last := hf x.castSucc last hFin
      have hVal : x.val = m := congrArg (fun z : Fin (m + 1) => z.val) hx
      exact Nat.ne_of_lt x.isLt hVal
    let g : Fin m → Fin n := fun x =>
      if hlt : (f x.castSucc).val < y0.val then
        ⟨(f x.castSucc).val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ y0.isLt)⟩
      else
        ⟨(f x.castSucc).val - 1, by
          have hpos : 0 < (f x.castSucc).val := by
            have hge : y0.val ≤ (f x.castSucc).val := Nat.le_of_not_lt hlt
            have hgt : y0.val < (f x.castSucc).val := Nat.lt_of_le_of_ne hge (Ne.symm (hNe x))
            exact Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
          omega⟩
    have hg : ∀ x y : Fin m, g x = g y → x = y := by
      intro x y hxy
      have hVal : (g x).val = (g y).val := congrArg (fun z : Fin n => z.val) hxy
      dsimp only [g] at hVal
      have hFVal : (f x.castSucc).val = (f y.castSucc).val := by
        by_cases hx : (f x.castSucc).val < y0.val
        · rw [dif_pos hx] at hVal
          by_cases hy : (f y.castSucc).val < y0.val
          · rw [dif_pos hy] at hVal
            exact hVal
          · rw [dif_neg hy] at hVal
            dsimp only at hVal
            have hyGt : y0.val < (f y.castSucc).val :=
              Nat.lt_of_le_of_ne (Nat.le_of_not_lt hy) (Ne.symm (hNe y))
            omega
        · rw [dif_neg hx] at hVal
          have hxGt : y0.val < (f x.castSucc).val :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt hx) (Ne.symm (hNe x))
          by_cases hy : (f y.castSucc).val < y0.val
          · rw [dif_pos hy] at hVal
            dsimp only at hVal
            omega
          · rw [dif_neg hy] at hVal
            dsimp only at hVal
            have hyGt : y0.val < (f y.castSucc).val :=
              Nat.lt_of_le_of_ne (Nat.le_of_not_lt hy) (Ne.symm (hNe y))
            omega
      have hEq : x.castSucc = y.castSucc := hf x.castSucc y.castSucc (Fin.ext hFVal)
      exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) hEq)
    exact Nat.succ_le_succ (fin_inj_le g hg)

private theorem grothendieckEquiv_rank {R S : FusionRing}
    (h : GrothendieckEquiv R S) : R.rank = S.rank := by
  rcases h with ⟨e⟩
  have h1 : R.rank ≤ S.rank := fin_inj_le e.toFun fun x y hxy => by
    have h' := congrArg e.invFun hxy
    rw [e.left_inv, e.left_inv] at h'
    exact h'
  have h2 : S.rank ≤ R.rank := fin_inj_le e.invFun fun x y hxy => by
    have h' := congrArg e.toFun hxy
    rw [e.right_inv, e.right_inv] at h'
    exact h'
  exact Nat.le_antisymm h1 h2

/-! ### Section 2: Pointed fusion rings, `S₃`, `D₄`, and `K₀(Rep(S₃))` -/

private theorem groupFusionRing_comm_iff (G : FinGroup) :
    IsCommutative (groupFusionRing G) ↔ IsAbelian G := by
  constructor
  · intro hComm a b
    have h := hComm a b (G.mul a b)
    dsimp only [groupFusionRing] at h
    rw [if_pos rfl] at h
    by_cases hba : G.mul b a = G.mul a b
    · exact hba.symm
    · rw [if_neg hba] at h
      cases h
  · intro hAb i j k
    dsimp only [groupFusionRing]
    rw [hAb i j]

private def s3Mul (a b : Fin 6) : Fin 6 :=
  let p1 := a.val / 3
  let k1 := a.val % 3
  let p2 := b.val / 3
  let k2 := b.val % 3
  let p := if p1 = p2 then 0 else 1
  let k := if p2 = 0 then (k1 + k2) % 3 else (2 * k1 + k2) % 3
  ⟨p * 3 + k, by
    have hp : p < 2 := by dsimp only [p]; split <;> omega
    have hk : k < 3 := by dsimp only [k]; split <;> omega
    omega⟩

private def s3Inv (a : Fin 6) : Fin 6 :=
  let p := a.val / 3
  let k := a.val % 3
  if p = 0 then
    ⟨(3 - k) % 3, by omega⟩
  else
    a

private def s3Group : FinGroup where
  order := 6
  e := ⟨0, by omega⟩
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide
  e_mul := by decide
  mul_e := by decide
  inv_mul := by decide
  mul_inv := by decide

private theorem s3Group_not_comm : ¬ IsCommutative (groupFusionRing s3Group) := by
  intro hComm
  have hAb := (groupFusionRing_comm_iff s3Group).mp hComm
  have h := hAb (⟨1, by omega⟩ : Fin 6) (⟨3, by omega⟩ : Fin 6)
  have hVal : (s3Mul ⟨1, by omega⟩ ⟨3, by omega⟩).val =
      (s3Mul ⟨3, by omega⟩ ⟨1, by omega⟩).val := congrArg Fin.val h
  cases hVal

private def d4Mul (a b : Fin 8) : Fin 8 :=
  let p1 := a.val / 4
  let k1 := a.val % 4
  let p2 := b.val / 4
  let k2 := b.val % 4
  let p := if p1 = p2 then 0 else 1
  let k := if p2 = 0 then (k1 + k2) % 4 else (3 * k1 + k2) % 4
  ⟨p * 4 + k, by
    have hp : p < 2 := by dsimp only [p]; split <;> omega
    have hk : k < 4 := by dsimp only [k]; split <;> omega
    omega⟩

private def d4Inv (a : Fin 8) : Fin 8 :=
  let p := a.val / 4
  let k := a.val % 4
  if p = 0 then
    ⟨(4 - k) % 4, by omega⟩
  else
    a

private def d4Group : FinGroup where
  order := 8
  e := ⟨0, by omega⟩
  mul := d4Mul
  inv := d4Inv
  mul_assoc := by decide
  e_mul := by decide
  mul_e := by decide
  inv_mul := by decide
  mul_inv := by decide

private theorem d4Group_not_comm : ¬ IsCommutative (groupFusionRing d4Group) := by
  intro hComm
  have hAb := (groupFusionRing_comm_iff d4Group).mp hComm
  have h := hAb (⟨1, by omega⟩ : Fin 8) (⟨4, by omega⟩ : Fin 8)
  have hVal : (d4Mul ⟨1, by omega⟩ ⟨4, by omega⟩).val =
      (d4Mul ⟨4, by omega⟩ ⟨1, by omega⟩).val := congrArg Fin.val h
  cases hVal

/-- Fusion rules for `K₀(Rep(S₃))` with basis `0 = 1`, `1 = ε`, `2 = ρ` (`ρ ⊗ ρ = 1 ⊕ ε ⊕ ρ`). -/
private def repS3N (i j k : Fin 3) : Nat :=
  match i.val, j.val, k.val with
  | 0, b, c => if b = c then 1 else 0
  | a, 0, c => if a = c then 1 else 0
  | 1, 1, c => if c = 0 then 1 else 0
  | 1, 2, c => if c = 2 then 1 else 0
  | 2, 1, c => if c = 2 then 1 else 0
  | 2, 2, _ => 1
  | _, _, _ => 0

private def repS3FusionRing : FusionRing where
  rank := 3
  unit := ⟨0, by omega⟩
  dual i := i
  N := repS3N
  dual_invol _ := rfl
  dual_unit := rfl
  mul_unit_left := by decide
  mul_unit_right := by decide
  assoc := by decide
  duality_unit := by decide
  frobenius_left := by decide
  frobenius_right := by decide

private theorem repS3FusionRing_comm : IsCommutative repS3FusionRing := by
  unfold IsCommutative repS3FusionRing
  decide

/-! ### Section 3: Invariance laws, Pointed Obstruction, and Bonus Question Equivalence -/

private theorem stronglyNoncommCat_morita_iff (S : FusionCatSystem) (C D : S.Cat)
    (h : S.MoritaEquiv C D) :
    IsStronglyNoncommCat S C ↔ IsStronglyNoncommCat S D := by
  constructor
  · intro hC E hDE
    exact hC E (S.morita_trans h hDE)
  · intro hD E hCE
    exact hD E (S.morita_trans (S.morita_symm h) hCE)

private theorem stronglyNoncommRing_equiv_iff (S : FusionCatSystem) (R₁ R₂ : FusionRing)
    (h : GrothendieckEquiv R₁ R₂) :
    IsStronglyNoncommRing S R₁ ↔ IsStronglyNoncommRing S R₂ := by
  constructor
  · rintro ⟨⟨C₀, hC₀⟩, hAll⟩
    exact ⟨⟨C₀, grothendieckEquiv_trans hC₀ h⟩,
      fun C hC => hAll C (grothendieckEquiv_trans hC (grothendieckEquiv_symm h))⟩
  · rintro ⟨⟨C₀, hC₀⟩, hAll⟩
    exact ⟨⟨C₀, grothendieckEquiv_trans hC₀ (grothendieckEquiv_symm h)⟩,
      fun C hC => hAll C (grothendieckEquiv_trans hC h)⟩

private theorem not_comm_of_stronglyNoncommRing (S : FusionCatSystem) (R : FusionRing)
    (h : IsStronglyNoncommRing S R) : ¬ IsCommutative R := by
  rcases h with ⟨⟨C, hC⟩, hAll⟩
  intro hComm
  exact hAll C hC C (S.morita_refl C) ((grothendieckEquiv_comm hC).mpr hComm)

private theorem pointed_obstruction (S : FusionCatSystem) (G : FinGroup) (Cvec Crep : S.Cat)
    (hVec : IsCategorification S Cvec (groupFusionRing G))
    (hRepComm : IsCommutative (S.grothendieck Crep))
    (hMorita : S.MoritaEquiv Cvec Crep) :
    ¬ IsStronglyNoncommRing S (groupFusionRing G) := by
  intro hSNC
  exact hSNC.2 Cvec hVec Crep hMorita hRepComm

private theorem catMoritaEquivOne_symm {S : FusionCatSystem} {R₁ R₂ : FusionRing}
    (h : CatMoritaEquivOne S R₁ R₂) : CatMoritaEquivOne S R₂ R₁ := by
  rcases h with ⟨C₁, C₂, h₁, h₂, hM⟩
  exact ⟨C₂, C₁, h₂, h₁, S.morita_symm hM⟩

private theorem catMoritaEquivTrans_symm {S : FusionCatSystem} {R₁ R₂ : FusionRing}
    (h : CatMoritaEquivTrans S R₁ R₂) : CatMoritaEquivTrans S R₂ R₁ := by
  induction h with
  | single h1 => exact CatMoritaEquivTrans.single (catMoritaEquivOne_symm h1)
  | trans _ _ ih1 ih2 => exact CatMoritaEquivTrans.trans ih2 ih1

private theorem catMoritaEquivTrans_categorifiable_right {S : FusionCatSystem}
    {R₁ R₂ : FusionRing} (h : CatMoritaEquivTrans S R₁ R₂) :
    ∃ C : S.Cat, IsCategorification S C R₂ := by
  induction h with
  | single h1 =>
    rcases h1 with ⟨_, C₂, _, h₂, _⟩
    exact ⟨C₂, h₂⟩
  | trans _ _ _ ih2 => exact ih2

private theorem transStronglyNoncommRing_invariant (S : FusionCatSystem) (R₁ R₂ : FusionRing)
    (h : CatMoritaEquivTrans S R₁ R₂) :
    IsTransStronglyNoncommRing S R₁ ↔ IsTransStronglyNoncommRing S R₂ := by
  constructor
  · intro h1
    refine ⟨catMoritaEquivTrans_categorifiable_right h, ?_⟩
    intro R' h2
    exact h1.2 R' (CatMoritaEquivTrans.trans h h2)
  · intro h2
    have hSym := catMoritaEquivTrans_symm h
    refine ⟨catMoritaEquivTrans_categorifiable_right hSym, ?_⟩
    intro R' h1
    exact h2.2 R' (CatMoritaEquivTrans.trans hSym h1)

private theorem transStronglyNoncommRing_imp_stronglyNoncommRing (S : FusionCatSystem)
    (R : FusionRing) (h : IsTransStronglyNoncommRing S R) :
    IsStronglyNoncommRing S R := by
  refine ⟨h.1, ?_⟩
  intro C hC D hCD
  have hOne : CatMoritaEquivOne S R (S.grothendieck D) :=
    ⟨C, D, hC, grothendieckEquiv_refl (S.grothendieck D), hCD⟩
  exact h.2 (S.grothendieck D) (CatMoritaEquivTrans.single hOne)

private theorem bonus_question_iff (S : FusionCatSystem) :
    (∀ R₁ R₂ : FusionRing, CatMoritaEquivOne S R₁ R₂ →
      (IsStronglyNoncommRing S R₁ ↔ IsStronglyNoncommRing S R₂)) ↔
    (∀ R : FusionRing, IsStronglyNoncommRing S R ↔ IsTransStronglyNoncommRing S R) := by
  constructor
  · intro hInv R
    constructor
    · intro hSNC
      have hTrans : ∀ {A B : FusionRing}, CatMoritaEquivTrans S A B →
          IsStronglyNoncommRing S A → IsStronglyNoncommRing S B := by
        intro A B hAB
        induction hAB with
        | single h1 => exact fun hA => (hInv _ _ h1).mp hA
        | trans _ _ ih1 ih2 => exact fun hA => ih2 (ih1 hA)
      refine ⟨hSNC.1, ?_⟩
      intro R' hRR'
      exact not_comm_of_stronglyNoncommRing S R' (hTrans hRR' hSNC)
    · exact transStronglyNoncommRing_imp_stronglyNoncommRing S R
  · intro hEq R₁ R₂ hOne
    rw [hEq R₁, hEq R₂]
    exact transStronglyNoncommRing_invariant S R₁ R₂ (CatMoritaEquivTrans.single hOne)

/-! ### Section 4: Concrete separation witness (`Rep(S₃)`, `Vec(S₃)`, `Vec(S₃)^ω`, `C_{D₄}`) -/

/-- Concrete 4-category system:
- `0`: `Rep(S₃)` (`K₀ = repS3FusionRing`, rank 3, commutative)
- `1`: `Vec(S₃)` (`K₀ = ℤ[S₃]`, rank 6, noncommutative), Morita equivalent to `0`
- `2`: `Vec(S₃)^ω` (`K₀ = ℤ[S₃]`, rank 6, noncommutative), Morita equivalent to `3`
- `3`: `C_{D₄}` (`K₀ = ℤ[D₄]`, rank 8, noncommutative), unique categorification of `ℤ[D₄]` -/
private def sepGrothendieck (c : Fin 4) : FusionRing :=
  match c.val with
  | 0 => repS3FusionRing
  | 1 => groupFusionRing s3Group
  | 2 => groupFusionRing s3Group
  | _ => groupFusionRing d4Group

private def sepSystem : FusionCatSystem where
  Cat := Fin 4
  grothendieck := sepGrothendieck
  MoritaEquiv c d := c.val / 2 = d.val / 2
  morita_refl _ := rfl
  morita_symm h := h.symm
  morita_trans h₁ h₂ := h₁.trans h₂

private theorem sep_cat_of_d4 {c : Fin 4}
    (h : IsCategorification sepSystem c (groupFusionRing d4Group)) : c = ⟨3, by omega⟩ := by
  have hRank := grothendieckEquiv_rank h
  rcases c with ⟨v, hv⟩
  match v with
  | 0 => cases hRank
  | 1 => cases hRank
  | 2 => cases hRank
  | 3 => rfl

private theorem sep_cat_of_repS3 {c : Fin 4}
    (h : IsCategorification sepSystem c repS3FusionRing) : c = ⟨0, by omega⟩ := by
  have hRank := grothendieckEquiv_rank h
  rcases c with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => cases hRank
  | 2 => cases hRank
  | 3 => cases hRank

private theorem sep_stronglyNoncomm_of_upper {c : Fin 4} (hc : c.val / 2 = 1) :
    IsStronglyNoncommCat sepSystem c := by
  intro d hd
  have hd1 : d.val / 2 = 1 := hd.symm.trans hc
  rcases d with ⟨v, hv⟩
  match v with
  | 0 => dsimp only at hd1; omega
  | 1 => dsimp only at hd1; omega
  | 2 => exact s3Group_not_comm
  | 3 => exact d4Group_not_comm

private theorem separation_witness :
    ∃ (S : FusionCatSystem) (R₁ R₂ R₃ : FusionRing) (C₂a C₂b : S.Cat),
      ¬ IsCommutative R₁ ∧ ¬ IsCommutative R₂ ∧ IsCommutative R₃ ∧
      IsCategorification S C₂a R₂ ∧ IsStronglyNoncommCat S C₂a ∧
      IsCategorification S C₂b R₂ ∧ ¬ IsStronglyNoncommCat S C₂b ∧
      IsStronglyNoncommRing S R₁ ∧ ¬ IsStronglyNoncommRing S R₂ ∧
      ¬ IsTransStronglyNoncommRing S R₁ ∧
      CatMoritaEquivOne S R₁ R₂ ∧ CatMoritaEquivOne S R₂ R₃ ∧
      ¬ CatMoritaEquivOne S R₁ R₃ := by
  let R₁ := groupFusionRing d4Group
  let R₂ := groupFusionRing s3Group
  let R₃ := repS3FusionRing
  let c0 : Fin 4 := ⟨0, by omega⟩
  let c1 : Fin 4 := ⟨1, by omega⟩
  let c2 : Fin 4 := ⟨2, by omega⟩
  let c3 : Fin 4 := ⟨3, by omega⟩
  have hCat2a : IsCategorification sepSystem c2 R₂ := grothendieckEquiv_refl R₂
  have hCat2b : IsCategorification sepSystem c1 R₂ := grothendieckEquiv_refl R₂
  have hCat3 : IsCategorification sepSystem c3 R₁ := grothendieckEquiv_refl R₁
  have hCat0 : IsCategorification sepSystem c0 R₃ := grothendieckEquiv_refl R₃
  have hM10 : sepSystem.MoritaEquiv c1 c0 := by show (1 : Nat) / 2 = 0 / 2; rfl
  have hM32 : sepSystem.MoritaEquiv c3 c2 := by show (3 : Nat) / 2 = 2 / 2; rfl
  have hSNC2a : IsStronglyNoncommCat sepSystem c2 :=
    sep_stronglyNoncomm_of_upper (by decide : c2.val / 2 = 1)
  have hNotSNC2b : ¬ IsStronglyNoncommCat sepSystem c1 := fun h =>
    h c0 hM10 repS3FusionRing_comm
  have hSNCR1 : IsStronglyNoncommRing sepSystem R₁ := by
    refine ⟨⟨c3, hCat3⟩, ?_⟩
    intro c hc
    rw [sep_cat_of_d4 hc]
    exact sep_stronglyNoncomm_of_upper (by decide : c3.val / 2 = 1)
  have hNotSNCR2 : ¬ IsStronglyNoncommRing sepSystem R₂ :=
    pointed_obstruction sepSystem s3Group c1 c0 hCat2b repS3FusionRing_comm hM10
  have hOne12 : CatMoritaEquivOne sepSystem R₁ R₂ := ⟨c3, c2, hCat3, hCat2a, hM32⟩
  have hOne23 : CatMoritaEquivOne sepSystem R₂ R₃ := ⟨c1, c0, hCat2b, hCat0, hM10⟩
  have hNotTransR1 : ¬ IsTransStronglyNoncommRing sepSystem R₁ := by
    intro hT
    have h13 : CatMoritaEquivTrans sepSystem R₁ R₃ :=
      CatMoritaEquivTrans.trans (CatMoritaEquivTrans.single hOne12)
        (CatMoritaEquivTrans.single hOne23)
    exact hT.2 R₃ h13 repS3FusionRing_comm
  have hNotOne13 : ¬ CatMoritaEquivOne sepSystem R₁ R₃ := by
    rintro ⟨ca, cb, ha, hb, hM⟩
    rw [sep_cat_of_d4 ha, sep_cat_of_repS3 hb] at hM
    cases hM
  exact ⟨sepSystem, R₁, R₂, R₃, c2, c1,
    d4Group_not_comm, s3Group_not_comm, repS3FusionRing_comm,
    hCat2a, hSNC2a, hCat2b, hNotSNC2b,
    hSNCR1, hNotSNCR2, hNotTransR1,
    hOne12, hOne23, hNotOne13⟩

/-! ### Section 5: Assembly of the main theorem -/

private theorem main_proof :
    (∀ G : FinGroup, IsCommutative (groupFusionRing G) ↔ IsAbelian G) ∧
    (∃ G : FinGroup, ¬ IsCommutative (groupFusionRing G)) ∧
    (∃ R : FusionRing, R.rank = 3 ∧ IsCommutative R ∧
      ∃ i : Fin R.rank, R.N i i R.unit = 1 ∧ R.N i i i = 1) ∧
    (∀ (S : FusionCatSystem) (C D : S.Cat),
      S.MoritaEquiv C D → (IsStronglyNoncommCat S C ↔ IsStronglyNoncommCat S D)) ∧
    (∀ (S : FusionCatSystem) (R₁ R₂ : FusionRing),
      GrothendieckEquiv R₁ R₂ → (IsStronglyNoncommRing S R₁ ↔ IsStronglyNoncommRing S R₂)) ∧
    (∀ (S : FusionCatSystem) (R : FusionRing),
      IsStronglyNoncommRing S R → ¬ IsCommutative R) ∧
    (∀ (S : FusionCatSystem) (G : FinGroup) (Cvec Crep : S.Cat),
      IsCategorification S Cvec (groupFusionRing G) →
      IsCommutative (S.grothendieck Crep) →
      S.MoritaEquiv Cvec Crep →
      ¬ IsStronglyNoncommRing S (groupFusionRing G)) ∧
    (∀ (S : FusionCatSystem) (R₁ R₂ : FusionRing),
      CatMoritaEquivTrans S R₁ R₂ →
      (IsTransStronglyNoncommRing S R₁ ↔ IsTransStronglyNoncommRing S R₂)) ∧
    (∀ (S : FusionCatSystem) (R : FusionRing),
      IsTransStronglyNoncommRing S R → IsStronglyNoncommRing S R) ∧
    (∀ S : FusionCatSystem,
      (∀ R₁ R₂ : FusionRing, CatMoritaEquivOne S R₁ R₂ →
        (IsStronglyNoncommRing S R₁ ↔ IsStronglyNoncommRing S R₂)) ↔
      (∀ R : FusionRing, IsStronglyNoncommRing S R ↔ IsTransStronglyNoncommRing S R)) ∧
    (∃ (S : FusionCatSystem) (R₁ R₂ R₃ : FusionRing) (C₂a C₂b : S.Cat),
      ¬ IsCommutative R₁ ∧ ¬ IsCommutative R₂ ∧ IsCommutative R₃ ∧
      IsCategorification S C₂a R₂ ∧ IsStronglyNoncommCat S C₂a ∧
      IsCategorification S C₂b R₂ ∧ ¬ IsStronglyNoncommCat S C₂b ∧
      IsStronglyNoncommRing S R₁ ∧ ¬ IsStronglyNoncommRing S R₂ ∧
      ¬ IsTransStronglyNoncommRing S R₁ ∧
      CatMoritaEquivOne S R₁ R₂ ∧ CatMoritaEquivOne S R₂ R₃ ∧
      ¬ CatMoritaEquivOne S R₁ R₃) :=
  ⟨groupFusionRing_comm_iff,
   ⟨s3Group, s3Group_not_comm⟩,
   ⟨repS3FusionRing, rfl, repS3FusionRing_comm, ⟨(⟨2, by omega⟩ : Fin 3), rfl, rfl⟩⟩,
   stronglyNoncommCat_morita_iff,
   stronglyNoncommRing_equiv_iff,
   not_comm_of_stronglyNoncommRing,
   pointed_obstruction,
   transStronglyNoncommRing_invariant,
   transStronglyNoncommRing_imp_stronglyNoncommRing,
   bonus_question_iff,
   separation_witness⟩

end OMA.P_mo_423490

theorem OMA.solution : type_of% @OMA.S_mo_423490.main :=
  OMA.P_mo_423490.main_proof
