import OMAStatements.S_mo_106299

namespace OMA.S_mo_106299

/-! ### Part 1: General Abelian Group, Frobenius, t-Structure & Perverse Support Lemmas -/

private theorem abHom_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have h1 := congrArg (B.add (B.neg (f.toFun A.zero))) h
  rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h1
  exact h1.symm

private def abIso_refl (A : AbGroup) : AbIso A A where
  toHom := { toFun := id, map_add := fun _ _ => rfl }
  invHom := { toFun := id, map_add := fun _ _ => rfl }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def abIso_of_eq {A B : AbGroup} (h : A = B) : AbIso A B := by
  subst h; exact abIso_refl A

private def abIso_symm {A B : AbGroup} (e : AbIso A B) : AbIso B A where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def abIso_trans {A B C : AbGroup} (e1 : AbIso A B) (e2 : AbIso B C) : AbIso A C where
  toHom :=
    { toFun := fun x => e2.toHom.toFun (e1.toHom.toFun x)
      map_add := fun x y => by rw [e1.toHom.map_add, e2.toHom.map_add] }
  invHom :=
    { toFun := fun z => e1.invHom.toFun (e2.invHom.toFun z)
      map_add := fun x y => by rw [e2.invHom.map_add, e1.invHom.map_add] }
  left_inv := fun x => by simp [e2.left_inv, e1.left_inv]
  right_inv := fun z => by simp [e1.right_inv, e2.right_inv]

private theorem isZeroAb_of_abIso {A B : AbGroup} (e : AbIso A B) (hB : IsZeroAb B) :
    IsZeroAb A := by
  intro x
  have h1 : e.toHom.toFun x = B.zero := hB (e.toHom.toFun x)
  have h2 := congrArg e.invHom.toFun h1
  rw [e.left_inv, abHom_map_zero] at h2
  exact h2

private theorem isZeroAb_frobInvariants (V : FrobModule) (hV : IsZeroAb V.base) :
    IsZeroAb (FrobInvariants V) := by
  intro x
  exact Subtype.ext (hV x.1)

private theorem isZeroAb_frobCoinvariants (V : FrobModule) (hV : IsZeroAb V.base) :
    IsZeroAb (FrobCoinvariants V) := by
  intro q
  refine Quotient.inductionOn q (fun x => ?_)
  exact congrArg (Quotient.mk (FrobCoinvSetoid V)) (hV x)

private theorem isZeroAb_mixedExt_of_unmixed_zero
    {H E1 : FrobModule} {E1_mixed : AbGroup}
    (seq : MixedExtSequence H E1 E1_mixed)
    (hH : IsZeroAb H.base) (hE1 : IsZeroAb E1.base) :
    IsZeroAb E1_mixed := by
  intro y
  have hpi : seq.pi.toFun y = (FrobInvariants E1).zero :=
    isZeroAb_frobInvariants E1 hE1 (seq.pi.toFun y)
  have ⟨x, hx⟩ := (seq.exact_mid y).mp hpi
  have hx0 : x = (FrobCoinvariants H).zero := isZeroAb_frobCoinvariants H hH x
  rw [← hx, hx0, abHom_map_zero]

private theorem inGe_shift_down (C : TStructureCat) (B : C.Obj) :
    ∀ (n : Nat) (m : Int), InGe C (m + (n : Int)) B → InGe C m B
  | 0, m, h => by simpa [InGe] using h
  | n + 1, m, h => by
    apply inGe_shift_down C B n m
    unfold InGe at h ⊢
    have h1 : C.ge0 (C.shift 1 (C.shift (m + (n : Int)) B)) := by
      rw [C.ge0_shift_add]
      have heq : m + (n : Int) + 1 = m + ((n + 1 : Nat) : Int) := by omega
      rw [heq]
      exact h
    exact C.ge0_mono _ h1

private theorem ext_vanish_of_tStructure (C : TStructureCat) (A B : C.Obj) (a b k : Int)
    (hA : InLe C a A) (hB : InGe C b B) (hord : a + k < b) :
    IsZeroAb (Ext C k A B) := by
  unfold Ext
  apply isZeroAb_of_abIso (C.shiftHomIso a A (C.shift k B))
  apply isZeroAb_of_abIso (C.shiftAddIso k a (C.shift a A) B)
  have hge : C.ge0 (C.shift 1 (C.shift (k + a) B)) := by
    rw [C.ge0_shift_add]
    have hdiff : ∃ n : Nat, (k + a + 1) + (n : Int) = b :=
      ⟨(b - (k + a + 1)).toNat, by omega⟩
    rcases hdiff with ⟨n, hn⟩
    have hB' : InGe C ((k + a + 1) + (n : Int)) B := by rw [hn]; exact hB
    exact inGe_shift_down C B n (k + a + 1) hB'
  exact C.ortho (C.shift a A) (C.shift (k + a) B) hA hge

private def intersection_reduction {S : ClosedSpace} (P : PerverseSupportSystem S)
    (Y₁ Y₂ : S.Closed)
    (h₁ : SubClosed S Y₁ S.top) (h₂ : SubClosed S Y₂ S.top)
    (k₁ : SubClosed S (S.inter Y₁ Y₂) Y₁) (k₂ : SubClosed S (S.inter Y₁ Y₂) Y₂)
    (F₁ : (P.cat Y₁).Obj) (F₂ : (P.cat Y₂).Obj) (k : Int) :
    AbIso
      (Ext (P.cat S.top) k (P.push h₁ F₁) (P.push h₂ F₂))
      (Ext (P.cat (S.inter Y₁ Y₂)) k (P.pullStar k₁ F₁) (P.pullShriek k₂ F₂)) :=
  let e1 := P.pushShiftIso h₂ k (P.push h₁ F₁) F₂
  let e2 := P.adjPushShriek h₁ F₁ (P.push h₂ ((P.cat Y₂).shift k F₂))
  let e3 := P.baseChangeIso Y₁ Y₂ h₁ h₂ k₁ k₂ F₁ ((P.cat Y₂).shift k F₂)
  let e4 := P.adjStarPush k₁ F₁ (P.pullShriek k₂ ((P.cat Y₂).shift k F₂))
  let e5 := abIso_symm (P.pullShriekShiftIso k₂ k (P.pullStar k₁ F₁) F₂)
  abIso_trans e1 (abIso_trans e2 (abIso_trans e3 (abIso_trans e4 e5)))

private theorem proper_inter_left {S : ClosedSpace} (Y₁ Y₂ : S.Closed)
    (h12 : ¬ SubClosed S Y₁ Y₂) : ProperSubClosed S (S.inter Y₁ Y₂) Y₁ := by
  refine ⟨fun x hx => ((S.mem_inter Y₁ Y₂ x).mp hx).1, fun hsub => h12 ?_⟩
  intro x hx
  exact ((S.mem_inter Y₁ Y₂ x).mp (hsub x hx)).2

private theorem proper_inter_right {S : ClosedSpace} (Y₁ Y₂ : S.Closed)
    (h21 : ¬ SubClosed S Y₂ Y₁) : ProperSubClosed S (S.inter Y₁ Y₂) Y₂ := by
  refine ⟨fun x hx => ((S.mem_inter Y₁ Y₂ x).mp hx).2, fun hsub => h21 ?_⟩
  intro x hx
  exact ((S.mem_inter Y₁ Y₂ x).mp (hsub x hx)).1

private theorem partA_general :
    ∀ (S : ClosedSpace) (P : PerverseSupportSystem S)
      (Y₁ Y₂ : S.Closed)
      (h₁ : SubClosed S Y₁ S.top) (h₂ : SubClosed S Y₂ S.top)
      (k₁ : SubClosed S (S.inter Y₁ Y₂) Y₁) (k₂ : SubClosed S (S.inter Y₁ Y₂) Y₂)
      (F₁ : (P.cat Y₁).Obj) (F₂ : (P.cat Y₂).Obj),
      (∀ k : Int, Nonempty (AbIso
        (Ext (P.cat S.top) k (P.push h₁ F₁) (P.push h₂ F₂))
        (Ext (P.cat (S.inter Y₁ Y₂)) k (P.pullStar k₁ F₁) (P.pullShriek k₂ F₂)))) ∧
      (IsIntermediateExtension P Y₁ F₁ →
       IsIntermediateExtension P Y₂ F₂ →
       ¬ SubClosed S Y₁ Y₂ → ¬ SubClosed S Y₂ Y₁ →
        (∀ k : Int, k ≤ 1 → IsZeroAb (Ext (P.cat S.top) k (P.push h₁ F₁) (P.push h₂ F₂))) ∧
        IsZeroAb ((P.cat S.top).Hom (P.push h₁ F₁) (P.push h₂ F₂)) ∧
        IsZeroAb (Ext (P.cat S.top) 1 (P.push h₁ F₁) (P.push h₂ F₂)) ∧
        (∀ (H E1 : FrobModule) (E1_mixed : AbGroup),
          H.base = (P.cat S.top).Hom (P.push h₁ F₁) (P.push h₂ F₂) →
          E1.base = Ext (P.cat S.top) 1 (P.push h₁ F₁) (P.push h₂ F₂) →
          MixedExtSequence H E1 E1_mixed →
          IsZeroAb E1_mixed)) ∧
      (IsIntermediateExtension P Y₁ F₁ →
       IsIntermediateExtension P Y₂ F₂ →
       (SubClosed S Y₁ Y₂ ∨ ¬ SubClosed S Y₁ Y₂) →
       (SubClosed S Y₂ Y₁ ∨ ¬ SubClosed S Y₂ Y₁) →
       ∀ (H E1 : FrobModule) (E1_mixed : AbGroup),
         H.base = (P.cat S.top).Hom (P.push h₁ F₁) (P.push h₂ F₂) →
         E1.base = Ext (P.cat S.top) 1 (P.push h₁ F₁) (P.push h₂ F₂) →
         MixedExtSequence H E1 E1_mixed →
         ¬ IsZeroAb E1_mixed →
         SubClosed S Y₁ Y₂ ∨ SubClosed S Y₂ Y₁) := by
  intro S P Y₁ Y₂ h₁ h₂ k₁ k₂ F₁ F₂
  have hRed : ∀ k : Int, AbIso
      (Ext (P.cat S.top) k (P.push h₁ F₁) (P.push h₂ F₂))
      (Ext (P.cat (S.inter Y₁ Y₂)) k (P.pullStar k₁ F₁) (P.pullShriek k₂ F₂)) :=
    fun k => intersection_reduction P Y₁ Y₂ h₁ h₂ k₁ k₂ F₁ F₂ k
  have hVanish :
      IsIntermediateExtension P Y₁ F₁ →
      IsIntermediateExtension P Y₂ F₂ →
      ¬ SubClosed S Y₁ Y₂ → ¬ SubClosed S Y₂ Y₁ →
      (∀ k : Int, k ≤ 1 → IsZeroAb (Ext (P.cat S.top) k (P.push h₁ F₁) (P.push h₂ F₂))) ∧
      IsZeroAb ((P.cat S.top).Hom (P.push h₁ F₁) (P.push h₂ F₂)) ∧
      IsZeroAb (Ext (P.cat S.top) 1 (P.push h₁ F₁) (P.push h₂ F₂)) ∧
      (∀ (H E1 : FrobModule) (E1_mixed : AbGroup),
        H.base = (P.cat S.top).Hom (P.push h₁ F₁) (P.push h₂ F₂) →
        E1.base = Ext (P.cat S.top) 1 (P.push h₁ F₁) (P.push h₂ F₂) →
        MixedExtSequence H E1 E1_mixed →
        IsZeroAb E1_mixed) := by
    intro hIC1 hIC2 h12 h21
    have hZ1 : InLe (P.cat (S.inter Y₁ Y₂)) (-1) (P.pullStar k₁ F₁) :=
      (hIC1.2.2 (S.inter Y₁ Y₂) k₁ (proper_inter_left Y₁ Y₂ h12)).1
    have hZ2 : InGe (P.cat (S.inter Y₁ Y₂)) 1 (P.pullShriek k₂ F₂) :=
      (hIC2.2.2 (S.inter Y₁ Y₂) k₂ (proper_inter_right Y₁ Y₂ h21)).2
    have hAllK : ∀ k : Int, k ≤ 1 →
        IsZeroAb (Ext (P.cat S.top) k (P.push h₁ F₁) (P.push h₂ F₂)) := by
      intro k hk
      apply isZeroAb_of_abIso (hRed k)
      exact ext_vanish_of_tStructure (P.cat (S.inter Y₁ Y₂))
        (P.pullStar k₁ F₁) (P.pullShriek k₂ F₂) (-1) 1 k hZ1 hZ2 (by omega)
    have hHom0 : IsZeroAb ((P.cat S.top).Hom (P.push h₁ F₁) (P.push h₂ F₂)) := by
      apply isZeroAb_of_abIso (abIso_symm ((P.cat S.top).shiftZeroRight (P.push h₁ F₁) (P.push h₂ F₂)))
      exact hAllK 0 (by omega)
    have hExt1 : IsZeroAb (Ext (P.cat S.top) 1 (P.push h₁ F₁) (P.push h₂ F₂)) :=
      hAllK 1 (by omega)
    refine ⟨hAllK, hHom0, hExt1, ?_⟩
    intro H E1 E1_mixed hHb hEb seq
    exact isZeroAb_mixedExt_of_unmixed_zero seq (by rw [hHb]; exact hHom0) (by rw [hEb]; exact hExt1)
  refine ⟨fun k => ⟨hRed k⟩, hVanish, ?_⟩
  intro hIC1 hIC2 hDec12 hDec21 H E1 E1_mixed hHb hEb seq hNeq
  cases hDec12 with
  | inl h => exact Or.inl h
  | inr hn12 =>
    cases hDec21 with
    | inl h => exact Or.inr h
    | inr hn21 =>
      exact False.elim (hNeq ((hVanish hIC1 hIC2 hn12 hn21).2.2.2 H E1 E1_mixed hHb hEb seq))

/-! ### Part 2: Concrete Cochain Complexes of ℤ-Modules via Projection Operators on `Nat → Int` -/

private abbrev Vec := Nat → Int

private def vZero : Vec := fun _ => 0
private def vAdd (u v : Vec) : Vec := fun i => u i + v i
private def vNeg (u : Vec) : Vec := fun i => -(u i)
private def vSub (u v : Vec) : Vec := fun i => u i - v i

private theorem vAdd_zero (u : Vec) : vAdd u vZero = u := by
  funext i; simp [vAdd, vZero]

private theorem vZero_add (u : Vec) : vAdd vZero u = u := by
  funext i; simp [vAdd, vZero]

private theorem vSub_self (u : Vec) : vSub u u = vZero := by
  funext i; simp [vSub, vZero]

private def vPack (a b : Vec) : Vec :=
  fun i => if i % 2 = 0 then a (i / 2) else b (i / 2)

private def vUnpackL (v : Vec) : Vec := fun i => v (2 * i)
private def vUnpackR (v : Vec) : Vec := fun i => v (2 * i + 1)

private theorem vUnpackL_pack (a b : Vec) : vUnpackL (vPack a b) = a := by
  funext i; simp [vUnpackL, vPack]

private theorem vUnpackR_pack (a b : Vec) : vUnpackR (vPack a b) = b := by
  funext i
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [vUnpackR, vPack, h1, h2]

private theorem vPack_zero : vPack vZero vZero = vZero := by
  funext i; by_cases h : i % 2 = 0 <;> simp [vPack, vZero, h]

private theorem vPack_add (a1 b1 a2 b2 : Vec) :
    vPack (vAdd a1 a2) (vAdd b1 b2) = vAdd (vPack a1 b1) (vPack a2 b2) := by
  funext i; by_cases h : i % 2 = 0 <;> simp [vPack, vAdd, h]

private theorem vPack_neg (a b : Vec) :
    vPack (vNeg a) (vNeg b) = vNeg (vPack a b) := by
  funext i; by_cases h : i % 2 = 0 <;> simp [vPack, vNeg, h]

private theorem vUnpackL_zero : vUnpackL vZero = vZero := rfl
private theorem vUnpackR_zero : vUnpackR vZero = vZero := rfl
private theorem vUnpackL_add (u v : Vec) : vUnpackL (vAdd u v) = vAdd (vUnpackL u) (vUnpackL v) := rfl
private theorem vUnpackR_add (u v : Vec) : vUnpackR (vAdd u v) = vAdd (vUnpackR u) (vUnpackR v) := rfl
private theorem vUnpackL_neg (u : Vec) : vUnpackL (vNeg u) = vNeg (vUnpackL u) := rfl
private theorem vUnpackR_neg (u : Vec) : vUnpackR (vNeg u) = vNeg (vUnpackR u) := rfl

private structure ProjComplex where
  proj : Int → Vec → Vec
  proj_zero : ∀ n, proj n vZero = vZero
  proj_add : ∀ n u v, proj n (vAdd u v) = vAdd (proj n u) (proj n v)
  proj_neg : ∀ n u, proj n (vNeg u) = vNeg (proj n u)
  proj_idem : ∀ n u, proj n (proj n u) = proj n u
  d : Int → Vec → Vec
  d_zero : ∀ n, d n vZero = vZero
  d_add : ∀ n u v, d n (vAdd u v) = vAdd (d n u) (d n v)
  d_neg : ∀ n u, d n (vNeg u) = vNeg (d n u)
  d_proj_in : ∀ n u, d n (proj n u) = d n u
  d_proj_out : ∀ n u, proj (n + 1) (d n u) = d n u
  d_comp_d : ∀ n u, d (n + 1) (d n u) = vZero

private theorem ProjComplex.proj_sub (C : ProjComplex) (n : Int) (u v : Vec) :
    C.proj n (vSub u v) = vSub (C.proj n u) (C.proj n v) := by
  have h : vSub u v = vAdd u (vNeg v) := by funext i; simp [vSub, vAdd, vNeg]; omega
  rw [h, C.proj_add, C.proj_neg]
  funext i; simp [vSub, vAdd, vNeg]; omega

private theorem ProjComplex.d_sub (C : ProjComplex) (n : Int) (u v : Vec) :
    C.d n (vSub u v) = vSub (C.d n u) (C.d n v) := by
  have h : vSub u v = vAdd u (vNeg v) := by funext i; simp [vSub, vAdd, vNeg]; omega
  rw [h, C.d_add, C.d_neg]
  funext i; simp [vSub, vAdd, vNeg]; omega

private def ZeroComplex : ProjComplex where
  proj _ _ := vZero
  proj_zero _ := rfl
  proj_add _ _ _ := by funext i; simp [vAdd, vZero]
  proj_neg _ _ := by funext i; simp [vNeg, vZero]
  proj_idem _ _ := rfl
  d _ _ := vZero
  d_zero _ := rfl
  d_add _ _ _ := by funext i; simp [vAdd, vZero]
  d_neg _ _ := by funext i; simp [vNeg, vZero]
  d_proj_in _ _ := rfl
  d_proj_out _ _ := rfl
  d_comp_d _ _ := rfl

private def IsZeroComplex (C : ProjComplex) : Prop :=
  ∀ n u, C.proj n u = vZero

private theorem isZeroComplex_zero : IsZeroComplex ZeroComplex := fun _ _ => rfl

private def ProjComplex.shift (k : Int) (C : ProjComplex) : ProjComplex where
  proj n u := C.proj (n + k) u
  proj_zero n := C.proj_zero (n + k)
  proj_add n u v := C.proj_add (n + k) u v
  proj_neg n u := C.proj_neg (n + k) u
  proj_idem n u := C.proj_idem (n + k) u
  d n u := C.d (n + k) u
  d_zero n := C.d_zero (n + k)
  d_add n u v := C.d_add (n + k) u v
  d_neg n u := C.d_neg (n + k) u
  d_proj_in n u := C.d_proj_in (n + k) u
  d_proj_out n u := by
    have heq : (n + 1) + k = (n + k) + 1 := by omega
    rw [heq]; exact C.d_proj_out (n + k) u
  d_comp_d n u := by
    have heq : (n + 1) + k = (n + k) + 1 := by omega
    rw [heq]; exact C.d_comp_d (n + k) u

private def S1Complex (C : ProjComplex) : ProjComplex where
  proj n u := vPack (C.proj n (vUnpackL u)) (C.proj (n - 1) (vUnpackR u))
  proj_zero n := by simp [vUnpackL_zero, vUnpackR_zero, C.proj_zero, vPack_zero]
  proj_add n u v := by simp [vUnpackL_add, vUnpackR_add, C.proj_add, vPack_add]
  proj_neg n u := by simp [vUnpackL_neg, vUnpackR_neg, C.proj_neg, vPack_neg]
  proj_idem n u := by simp [vUnpackL_pack, vUnpackR_pack, C.proj_idem]
  d n u := vPack (C.d n (vUnpackL u)) (C.d (n - 1) (vUnpackR u))
  d_zero n := by simp [vUnpackL_zero, vUnpackR_zero, C.d_zero, vPack_zero]
  d_add n u v := by simp [vUnpackL_add, vUnpackR_add, C.d_add, vPack_add]
  d_neg n u := by simp [vUnpackL_neg, vUnpackR_neg, C.d_neg, vPack_neg]
  d_proj_in n u := by simp [vUnpackL_pack, vUnpackR_pack, C.d_proj_in]
  d_proj_out n u := by
    have heq : (n + 1) - 1 = n := by omega
    have heq2 : (n - 1) + 1 = n := by omega
    simp [vUnpackL_pack, vUnpackR_pack, C.d_proj_out, heq]
    have h := C.d_proj_out (n - 1) (vUnpackR u)
    rw [heq2] at h; rw [h]
  d_comp_d n u := by
    have heq : (n + 1) - 1 = n := by omega
    have heq2 : (n - 1) + 1 = n := by omega
    simp [vUnpackL_pack, vUnpackR_pack, C.d_comp_d, heq]
    have h := C.d_comp_d (n - 1) (vUnpackR u)
    rw [heq2] at h; rw [h, vPack_zero]

private theorem isZeroComplex_S1 {C : ProjComplex} (h : IsZeroComplex C) :
    IsZeroComplex (S1Complex C) := by
  intro n u; dsimp [S1Complex]; rw [h, h, vPack_zero]

private structure LinMapSeq (A B : ProjComplex) (s : Int) where
  f : Int → Vec → Vec
  map_zero : ∀ n, f n vZero = vZero
  map_add : ∀ n u v, f n (vAdd u v) = vAdd (f n u) (f n v)
  map_neg : ∀ n u, f n (vNeg u) = vNeg (f n u)
  proj_in : ∀ n u, f n (A.proj n u) = f n u
  proj_out : ∀ n u, B.proj (n + s) (f n u) = f n u

private theorem LinMapSeq.ext {A B : ProjComplex} {s : Int} {φ ψ : LinMapSeq A B s}
    (h : ∀ n u, φ.f n u = ψ.f n u) : φ = ψ := by
  cases φ; cases ψ
  simp only [LinMapSeq.mk.injEq]
  funext n u; exact h n u

private theorem lin_eq_zero_of_target_zero {A B : ProjComplex} {s : Int}
    (hB : IsZeroComplex B) (φ : LinMapSeq A B s) (n : Int) (u : Vec) : φ.f n u = vZero := by
  rw [← φ.proj_out, hB]

private theorem lin_eq_zero_of_source_zero {A B : ProjComplex} {s : Int}
    (hA : IsZeroComplex A) (φ : LinMapSeq A B s) (n : Int) (u : Vec) : φ.f n u = vZero := by
  rw [← φ.proj_in, hA, φ.map_zero]

private def linZero (A B : ProjComplex) (s : Int) : LinMapSeq A B s where
  f _ _ := vZero
  map_zero _ := rfl
  map_add _ _ _ := by funext i; simp [vAdd, vZero]
  map_neg _ _ := by funext i; simp [vNeg, vZero]
  proj_in _ _ := rfl
  proj_out _ _ := B.proj_zero _

private def linAdd {A B : ProjComplex} {s : Int} (φ ψ : LinMapSeq A B s) : LinMapSeq A B s where
  f n u := vAdd (φ.f n u) (ψ.f n u)
  map_zero n := by rw [φ.map_zero, ψ.map_zero, vZero_add]
  map_add n u v := by rw [φ.map_add, ψ.map_add]; funext i; simp [vAdd]; omega
  map_neg n u := by rw [φ.map_neg, ψ.map_neg]; funext i; simp [vAdd, vNeg]; omega
  proj_in n u := by rw [φ.proj_in, ψ.proj_in]
  proj_out n u := by rw [B.proj_add, φ.proj_out, ψ.proj_out]

private def linNeg {A B : ProjComplex} {s : Int} (φ : LinMapSeq A B s) : LinMapSeq A B s where
  f n u := vNeg (φ.f n u)
  map_zero n := by rw [φ.map_zero]; funext i; simp [vNeg, vZero]
  map_add n u v := by rw [φ.map_add]; funext i; simp [vNeg, vAdd]; omega
  map_neg n u := by rw [φ.map_neg]
  proj_in n u := by rw [φ.proj_in]
  proj_out n u := by rw [B.proj_neg, φ.proj_out]

private def linS1 {A B : ProjComplex} {s : Int} (φ : LinMapSeq A B s) :
    LinMapSeq (S1Complex A) (S1Complex B) s where
  f n u := vPack (φ.f n (vUnpackL u)) (φ.f (n - 1) (vUnpackR u))
  map_zero n := by simp [vUnpackL_zero, vUnpackR_zero, φ.map_zero, vPack_zero]
  map_add n u v := by simp [vUnpackL_add, vUnpackR_add, φ.map_add, vPack_add]
  map_neg n u := by simp [vUnpackL_neg, vUnpackR_neg, φ.map_neg, vPack_neg]
  proj_in n u := by simp [S1Complex, vUnpackL_pack, vUnpackR_pack, φ.proj_in]
  proj_out n u := by
    have heq : (n + s) - 1 = (n - 1) + s := by omega
    simp [S1Complex, vUnpackL_pack, vUnpackR_pack, φ.proj_out, heq]

private structure ChainMap (A B : ProjComplex) where
  seq : LinMapSeq A B 0
  comm : ∀ n u, B.d n (seq.f n u) = seq.f (n + 1) (A.d n u)

private theorem ChainMap.ext {A B : ProjComplex} {φ ψ : ChainMap A B}
    (h : ∀ n u, φ.seq.f n u = ψ.seq.f n u) : φ = ψ := by
  cases φ; cases ψ
  simp only [ChainMap.mk.injEq]
  exact LinMapSeq.ext h

private def chainZero (A B : ProjComplex) : ChainMap A B where
  seq := linZero A B 0
  comm n _ := B.d_zero n

private def chainAdd {A B : ProjComplex} (φ ψ : ChainMap A B) : ChainMap A B where
  seq := linAdd φ.seq ψ.seq
  comm n u := by simp [linAdd, B.d_add, φ.comm, ψ.comm]

private def chainNeg {A B : ProjComplex} (φ : ChainMap A B) : ChainMap A B where
  seq := linNeg φ.seq
  comm n u := by simp [linNeg, B.d_neg, φ.comm]

private def chainS1 {A B : ProjComplex} (φ : ChainMap A B) :
    ChainMap (S1Complex A) (S1Complex B) where
  seq := linS1 φ.seq
  comm n u := by
    have heq : (n + 1) - 1 = n := by omega
    simp [S1Complex, linS1, vUnpackL_pack, vUnpackR_pack, φ.comm, heq]

private def Cocone1 {A B : ProjComplex} (r : ChainMap A B) : ProjComplex where
  proj n u := vPack (A.proj n (vUnpackL u)) (B.proj (n - 1) (vUnpackR u))
  proj_zero n := by simp [vUnpackL_zero, vUnpackR_zero, A.proj_zero, B.proj_zero, vPack_zero]
  proj_add n u v := by simp [vUnpackL_add, vUnpackR_add, A.proj_add, B.proj_add, vPack_add]
  proj_neg n u := by simp [vUnpackL_neg, vUnpackR_neg, A.proj_neg, B.proj_neg, vPack_neg]
  proj_idem n u := by simp [vUnpackL_pack, vUnpackR_pack, A.proj_idem, B.proj_idem]
  d n u := vPack (A.d n (vUnpackL u)) (vSub (r.seq.f n (vUnpackL u)) (B.d (n - 1) (vUnpackR u)))
  d_zero n := by
    simp [vUnpackL_zero, vUnpackR_zero, A.d_zero, r.seq.map_zero, B.d_zero, vSub_self, vPack_zero]
  d_add n u v := by
    have hs : ∀ a1 b1 a2 b2, vSub (vAdd a1 a2) (vAdd b1 b2) = vAdd (vSub a1 b1) (vSub a2 b2) := by
      intro a1 b1 a2 b2; funext i; simp [vSub, vAdd]; omega
    simp [vUnpackL_add, vUnpackR_add, A.d_add, r.seq.map_add, B.d_add, hs, vPack_add]
  d_neg n u := by
    have hs : ∀ a b, vSub (vNeg a) (vNeg b) = vNeg (vSub a b) := by
      intro a b; funext i; simp [vSub, vNeg]; omega
    simp [vUnpackL_neg, vUnpackR_neg, A.d_neg, r.seq.map_neg, B.d_neg, hs, vPack_neg]
  d_proj_in n u := by simp [vUnpackL_pack, vUnpackR_pack, A.d_proj_in, r.seq.proj_in, B.d_proj_in]
  d_proj_out n u := by
    have heq : (n + 1) - 1 = n := by omega
    have heq2 : (n - 1) + 1 = n := by omega
    simp [vUnpackL_pack, vUnpackR_pack, A.d_proj_out, heq, B.proj_sub]
    have h1 := r.seq.proj_out n (vUnpackL u); simp at h1
    have h2 := B.d_proj_out (n - 1) (vUnpackR u); rw [heq2] at h2
    rw [h1, h2]
  d_comp_d n u := by
    have heq : (n + 1) - 1 = n := by omega
    have heq2 : (n - 1) + 1 = n := by omega
    simp [vUnpackL_pack, vUnpackR_pack, A.d_comp_d, heq, B.d_sub]
    have h1 := r.comm n (vUnpackL u)
    have h2 := B.d_comp_d (n - 1) (vUnpackR u); rw [heq2] at h2
    have h3 : ∀ a, vSub a (vSub a vZero) = vZero := fun a => by funext i; simp [vSub, vZero]
    rw [← h1, h2, h3, vPack_zero]

private def Cocone2 {A B1 B2 : ProjComplex} (r1 : ChainMap A B1) (r2 : ChainMap A B2) : ProjComplex where
  proj n u := vPack (A.proj n (vUnpackL u))
    (vPack (B1.proj (n - 1) (vUnpackL (vUnpackR u))) (B2.proj (n - 1) (vUnpackR (vUnpackR u))))
  proj_zero n := by
    simp [vUnpackL_zero, vUnpackR_zero, A.proj_zero, B1.proj_zero, B2.proj_zero, vPack_zero]
  proj_add n u v := by
    simp [vUnpackL_add, vUnpackR_add, A.proj_add, B1.proj_add, B2.proj_add, vPack_add]
  proj_neg n u := by
    simp [vUnpackL_neg, vUnpackR_neg, A.proj_neg, B1.proj_neg, B2.proj_neg, vPack_neg]
  proj_idem n u := by
    simp [vUnpackL_pack, vUnpackR_pack, A.proj_idem, B1.proj_idem, B2.proj_idem]
  d n u := vPack (A.d n (vUnpackL u))
    (vPack
      (vSub (r1.seq.f n (vUnpackL u)) (B1.d (n - 1) (vUnpackL (vUnpackR u))))
      (vSub (r2.seq.f n (vUnpackL u)) (B2.d (n - 1) (vUnpackR (vUnpackR u)))))
  d_zero n := by
    simp [vUnpackL_zero, vUnpackR_zero, A.d_zero, r1.seq.map_zero, r2.seq.map_zero,
      B1.d_zero, B2.d_zero, vSub_self, vPack_zero]
  d_add n u v := by
    have hs : ∀ a1 b1 a2 b2, vSub (vAdd a1 a2) (vAdd b1 b2) = vAdd (vSub a1 b1) (vSub a2 b2) := by
      intro a1 b1 a2 b2; funext i; simp [vSub, vAdd]; omega
    simp [vUnpackL_add, vUnpackR_add, A.d_add, r1.seq.map_add, r2.seq.map_add,
      B1.d_add, B2.d_add, hs, vPack_add]
  d_neg n u := by
    have hs : ∀ a b, vSub (vNeg a) (vNeg b) = vNeg (vSub a b) := by
      intro a b; funext i; simp [vSub, vNeg]; omega
    simp [vUnpackL_neg, vUnpackR_neg, A.d_neg, r1.seq.map_neg, r2.seq.map_neg,
      B1.d_neg, B2.d_neg, hs, vPack_neg]
  d_proj_in n u := by
    simp [vUnpackL_pack, vUnpackR_pack, A.d_proj_in, r1.seq.proj_in, r2.seq.proj_in,
      B1.d_proj_in, B2.d_proj_in]
  d_proj_out n u := by
    have heq : (n + 1) - 1 = n := by omega
    have heq2 : (n - 1) + 1 = n := by omega
    simp [vUnpackL_pack, vUnpackR_pack, A.d_proj_out, heq, B1.proj_sub, B2.proj_sub]
    have h1 := r1.seq.proj_out n (vUnpackL u); simp at h1
    have h2 := r2.seq.proj_out n (vUnpackL u); simp at h2
    have hd1 := B1.d_proj_out (n - 1) (vUnpackL (vUnpackR u)); rw [heq2] at hd1
    have hd2 := B2.d_proj_out (n - 1) (vUnpackR (vUnpackR u)); rw [heq2] at hd2
    rw [h1, h2, hd1, hd2]
  d_comp_d n u := by
    have heq : (n + 1) - 1 = n := by omega
    have heq2 : (n - 1) + 1 = n := by omega
    simp [vUnpackL_pack, vUnpackR_pack, A.d_comp_d, heq, B1.d_sub, B2.d_sub]
    have h1 := r1.comm n (vUnpackL u)
    have h2 := r2.comm n (vUnpackL u)
    have hd1 := B1.d_comp_d (n - 1) (vUnpackL (vUnpackR u)); rw [heq2] at hd1
    have hd2 := B2.d_comp_d (n - 1) (vUnpackR (vUnpackR u)); rw [heq2] at hd2
    have h3 : ∀ a, vSub a (vSub a vZero) = vZero := fun a => by funext i; simp [vSub, vZero]
    rw [← h1, ← h2, hd1, hd2, h3, h3, vPack_zero, vPack_zero]

private def SplitAcyclicAbove (a : Int) (C : ProjComplex) : Prop :=
  ∃ s : LinMapSeq C C (-1),
    ∀ n : Int, n > a → ∀ u : Vec,
      C.proj n u = vAdd (C.d (n - 1) (s.f n u)) (s.f (n + 1) (C.d n u))

private def SplitAcyclicBelow (b : Int) (D : ProjComplex) : Prop :=
  ∃ s : LinMapSeq D D (-1),
    ∀ n : Int, n < b → ∀ u : Vec,
      D.proj n u = vAdd (D.d (n - 1) (s.f n u)) (s.f (n + 1) (D.d n u))

private theorem splitAbove_of_zero {C : ProjComplex} (h : IsZeroComplex C) (a : Int) :
    SplitAcyclicAbove a C :=
  ⟨linZero C C (-1), fun n _ u => by rw [h]; simp [linZero, C.d_zero, vZero_add]⟩

private theorem splitBelow_of_zero {D : ProjComplex} (h : IsZeroComplex D) (b : Int) :
    SplitAcyclicBelow b D :=
  ⟨linZero D D (-1), fun n _ u => by rw [h]; simp [linZero, D.d_zero, vZero_add]⟩

private theorem chainMap_nullHomotopic_of_split {C D : ProjComplex} {a b : Int}
    (hC : SplitAcyclicAbove a C) (hD : SplitAcyclicBelow b D) (hord : a < b)
    (φ : ChainMap C D) :
    ∃ H : LinMapSeq C D (-1),
      ∀ n u, φ.seq.f n u = vAdd (D.d (n - 1) (H.f n u)) (H.f (n + 1) (C.d n u)) := by
  rcases hC with ⟨sC, hsC⟩
  rcases hD with ⟨sD, hsD⟩
  let fH : Int → Vec → Vec := fun n u =>
    if n ≤ a then sD.f n (φ.seq.f n u)
    else if n = a + 1 then sD.f (a + 1) (φ.seq.f (a + 1) (C.d a (sC.f (a + 1) u)))
    else φ.seq.f (n - 1) (sC.f n u)
  have hH_zero : ∀ n, fH n vZero = vZero := by
    intro n; dsimp only [fH]
    split
    · rw [φ.seq.map_zero, sD.map_zero]
    · split
      · rw [sC.map_zero, C.d_zero, φ.seq.map_zero, sD.map_zero]
      · rw [sC.map_zero, φ.seq.map_zero]
  have hH_add : ∀ n u v, fH n (vAdd u v) = vAdd (fH n u) (fH n v) := by
    intro n u v; dsimp only [fH]
    split
    · rw [φ.seq.map_add, sD.map_add]
    · split
      · rw [sC.map_add, C.d_add, φ.seq.map_add, sD.map_add]
      · rw [sC.map_add, φ.seq.map_add]
  have hH_neg : ∀ n u, fH n (vNeg u) = vNeg (fH n u) := by
    intro n u; dsimp only [fH]
    split
    · rw [φ.seq.map_neg, sD.map_neg]
    · split
      · rw [sC.map_neg, C.d_neg, φ.seq.map_neg, sD.map_neg]
      · rw [sC.map_neg, φ.seq.map_neg]
  have hH_proj_in : ∀ n u, fH n (C.proj n u) = fH n u := by
    intro n u; dsimp only [fH]
    split
    · rw [φ.seq.proj_in]
    · split
      · next _ hEq => subst hEq; rw [sC.proj_in]
      · rw [sC.proj_in]
  have hH_proj_out : ∀ n u, D.proj (n + (-1)) (fH n u) = fH n u := by
    intro n u; dsimp only [fH]
    split
    · exact sD.proj_out n (φ.seq.f n u)
    · split
      · next _ hEq => subst hEq; exact sD.proj_out (a + 1) _
      · have h := φ.seq.proj_out (n - 1) (sC.f n u)
        have heq : n - 1 + 0 = n + -1 := by omega
        rw [heq] at h; exact h
  refine ⟨⟨fH, hH_zero, hH_add, hH_neg, hH_proj_in, hH_proj_out⟩, ?_⟩
  have hC_d_idem : ∀ u, C.d a (sC.f (a + 1) (C.d a u)) = C.d a u := by
    intro u
    have h1 := hsC (a + 1) (by omega) (C.d a u)
    have heq : (a + 1) - 1 = a := by omega
    rw [heq, C.d_proj_out, C.d_comp_d, sC.map_zero, vAdd_zero] at h1
    exact h1.symm
  have hD_d_idem : ∀ v, D.d a (sD.f (a + 1) (D.d a v)) = D.d a v := by
    intro v
    have h1 := hsD a (by omega) v
    have h2 := congrArg (D.d a) h1
    rw [D.d_proj_in, D.d_add] at h2
    have heq : (a - 1) + 1 = a := by omega
    have hdd := D.d_comp_d (a - 1) (sD.f a v)
    rw [heq] at hdd
    rw [hdd, vZero_add] at h2
    exact h2.symm
  intro n u
  by_cases hlt : n < a
  · have hle1 : n ≤ a := by omega
    have hle2 : n + 1 ≤ a := by omega
    dsimp only [fH]
    rw [if_pos hle1, if_pos hle2, ← φ.comm n u]
    have h1 := hsD n (by omega) (φ.seq.f n u)
    have hp := φ.seq.proj_out n u; simp at hp
    rw [hp] at h1; exact h1
  · by_cases heq_a : n = a
    · subst heq_a
      have hle1 : n ≤ n := by omega
      have hle2 : ¬ (n + 1 ≤ n) := by omega
      dsimp only [fH]
      rw [if_pos hle1, if_neg hle2, if_pos rfl, hC_d_idem u, ← φ.comm n u]
      have h1 := hsD n (by omega) (φ.seq.f n u)
      have hp := φ.seq.proj_out n u; simp at hp
      rw [hp] at h1; exact h1
    · by_cases heq_a1 : n = a + 1
      · subst heq_a1
        have hle1 : ¬ (a + 1 ≤ a) := by omega
        have hle2 : ¬ (a + 1 + 1 ≤ a) := by omega
        have hne2 : ¬ (a + 1 + 1 = a + 1) := by omega
        dsimp only [fH]
        rw [if_neg hle1, if_pos rfl, if_neg hle2, if_neg hne2]
        have hsub : (a + 1) - 1 = a := by omega
        have hsub2 : (a + 1 + 1) - 1 = a + 1 := by omega
        rw [hsub, hsub2, ← φ.comm a (sC.f (a + 1) u), hD_d_idem (φ.seq.f a (sC.f (a + 1) u)),
            φ.comm a (sC.f (a + 1) u), ← φ.seq.map_add]
        have h1 := hsC (a + 1) (by omega) u
        rw [hsub] at h1
        rw [← h1, φ.seq.proj_in]
      · have hle1 : ¬ (n ≤ a) := by omega
        have hle2 : ¬ (n + 1 ≤ a) := by omega
        have hne2 : ¬ (n + 1 = a + 1) := by omega
        dsimp only [fH]
        rw [if_neg hle1, if_neg heq_a1, if_neg hle2, if_neg hne2]
        have hsub2 : (n + 1) - 1 = n := by omega
        rw [hsub2, φ.comm (n - 1) (sC.f n u)]
        have heq3 : (n - 1) + 1 = n := by omega
        rw [heq3, ← φ.seq.map_add]
        have h1 := hsC n (by omega) u
        rw [← h1, φ.seq.proj_in]

/-! ### Part 3: Concrete Quiver-Complex Derived Category on `CrossSpace` -/

private structure QuiverComplex where
  Fp : ProjComplex
  F1 : ProjComplex
  F2 : ProjComplex
  r1 : ChainMap Fp (S1Complex F1)
  r2 : ChainMap Fp (S1Complex F2)

private def ZeroQuiver : QuiverComplex where
  Fp := ZeroComplex
  F1 := ZeroComplex
  F2 := ZeroComplex
  r1 := chainZero _ _
  r2 := chainZero _ _

private def SupportedOn (Y : CrossClosed) (Q : QuiverComplex) : Prop :=
  (¬ crossMem Y .p → IsZeroComplex Q.Fp) ∧
  (¬ crossMem Y .u1 → IsZeroComplex Q.F1) ∧
  (¬ crossMem Y .u2 → IsZeroComplex Q.F2)

private theorem supportedOn_mono {Z Y : CrossClosed} (h : SubClosed CrossSpace Z Y)
    {Q : QuiverComplex} (hQ : SupportedOn Z Q) : SupportedOn Y Q :=
  ⟨fun hp => hQ.1 (fun hz => hp (h .p hz)),
   fun h1 => hQ.2.1 (fun hz => h1 (h .u1 hz)),
   fun h2 => hQ.2.2 (fun hz => h2 (h .u2 hz))⟩

private def QuiverComplex.shift (k : Int) (Q : QuiverComplex) : QuiverComplex where
  Fp := Q.Fp.shift k
  F1 := Q.F1.shift k
  F2 := Q.F2.shift k
  r1 :=
    { seq :=
        { f := fun n u => Q.r1.seq.f (n + k) u
          map_zero := fun n => Q.r1.seq.map_zero (n + k)
          map_add := fun n u v => Q.r1.seq.map_add (n + k) u v
          map_neg := fun n u => Q.r1.seq.map_neg (n + k) u
          proj_in := fun n u => Q.r1.seq.proj_in (n + k) u
          proj_out := fun n u => by
            have h := Q.r1.seq.proj_out (n + k) u
            have heq : (n - 1) + k = (n + k) - 1 := by omega
            simpa [S1Complex, ProjComplex.shift, heq] using h }
      comm := fun n u => by
        have heq1 : (n + 1) + k = (n + k) + 1 := by omega
        have heq2 : (n - 1) + k = (n + k) - 1 := by omega
        have h := Q.r1.comm (n + k) u
        simpa [S1Complex, ProjComplex.shift, heq1, heq2] using h }
  r2 :=
    { seq :=
        { f := fun n u => Q.r2.seq.f (n + k) u
          map_zero := fun n => Q.r2.seq.map_zero (n + k)
          map_add := fun n u v => Q.r2.seq.map_add (n + k) u v
          map_neg := fun n u => Q.r2.seq.map_neg (n + k) u
          proj_in := fun n u => Q.r2.seq.proj_in (n + k) u
          proj_out := fun n u => by
            have h := Q.r2.seq.proj_out (n + k) u
            have heq : (n - 1) + k = (n + k) - 1 := by omega
            simpa [S1Complex, ProjComplex.shift, heq] using h }
      comm := fun n u => by
        have heq1 : (n + 1) + k = (n + k) + 1 := by omega
        have heq2 : (n - 1) + k = (n + k) - 1 := by omega
        have h := Q.r2.comm (n + k) u
        simpa [S1Complex, ProjComplex.shift, heq1, heq2] using h }

private theorem supportedOn_shift {Y : CrossClosed} {Q : QuiverComplex} (k : Int)
    (h : SupportedOn Y Q) : SupportedOn Y (Q.shift k) :=
  ⟨fun hp n u => h.1 hp (n + k) u, fun h1 n u => h.2.1 h1 (n + k) u,
   fun h2 n u => h.2.2 h2 (n + k) u⟩

private structure QuiverMap (A B : QuiverComplex) where
  fp : ChainMap A.Fp B.Fp
  f1 : ChainMap A.F1 B.F1
  f2 : ChainMap A.F2 B.F2
  h1 : LinMapSeq A.Fp (S1Complex B.F1) (-1)
  h2 : LinMapSeq A.Fp (S1Complex B.F2) (-1)
  coh1 : ∀ n u, vSub (B.r1.seq.f n (fp.seq.f n u)) ((chainS1 f1).seq.f n (A.r1.seq.f n u)) =
    vAdd ((S1Complex B.F1).d (n - 1) (h1.f n u)) (h1.f (n + 1) (A.Fp.d n u))
  coh2 : ∀ n u, vSub (B.r2.seq.f n (fp.seq.f n u)) ((chainS1 f2).seq.f n (A.r2.seq.f n u)) =
    vAdd ((S1Complex B.F2).d (n - 1) (h2.f n u)) (h2.f (n + 1) (A.Fp.d n u))

private def qMapZero (A B : QuiverComplex) : QuiverMap A B where
  fp := chainZero A.Fp B.Fp
  f1 := chainZero A.F1 B.F1
  f2 := chainZero A.F2 B.F2
  h1 := linZero A.Fp (S1Complex B.F1) (-1)
  h2 := linZero A.Fp (S1Complex B.F2) (-1)
  coh1 n _ := by
    simp [chainZero, linZero, chainS1, linS1, B.r1.seq.map_zero, vPack_zero,
      vSub_self, (S1Complex B.F1).d_zero, vZero_add]
  coh2 n _ := by
    simp [chainZero, linZero, chainS1, linS1, B.r2.seq.map_zero, vPack_zero,
      vSub_self, (S1Complex B.F2).d_zero, vZero_add]

private def qMapAdd {A B : QuiverComplex} (φ ψ : QuiverMap A B) : QuiverMap A B where
  fp := chainAdd φ.fp ψ.fp
  f1 := chainAdd φ.f1 ψ.f1
  f2 := chainAdd φ.f2 ψ.f2
  h1 := linAdd φ.h1 ψ.h1
  h2 := linAdd φ.h2 ψ.h2
  coh1 n u := by
    have hS1 : (chainS1 (chainAdd φ.f1 ψ.f1)).seq.f n (A.r1.seq.f n u) =
        vAdd ((chainS1 φ.f1).seq.f n (A.r1.seq.f n u)) ((chainS1 ψ.f1).seq.f n (A.r1.seq.f n u)) := by
      simp [chainS1, linS1, chainAdd, linAdd, vPack_add]
    have hs : ∀ a1 b1 a2 b2, vSub (vAdd a1 a2) (vAdd b1 b2) = vAdd (vSub a1 b1) (vSub a2 b2) := by
      intro a1 b1 a2 b2; funext i; simp [vSub, vAdd]; omega
    rw [hS1]
    simp only [chainAdd, linAdd, B.r1.seq.map_add, hs, (S1Complex B.F1).d_add]
    rw [φ.coh1 n u, ψ.coh1 n u]; funext i; simp [vAdd]; omega
  coh2 n u := by
    have hS1 : (chainS1 (chainAdd φ.f2 ψ.f2)).seq.f n (A.r2.seq.f n u) =
        vAdd ((chainS1 φ.f2).seq.f n (A.r2.seq.f n u)) ((chainS1 ψ.f2).seq.f n (A.r2.seq.f n u)) := by
      simp [chainS1, linS1, chainAdd, linAdd, vPack_add]
    have hs : ∀ a1 b1 a2 b2, vSub (vAdd a1 a2) (vAdd b1 b2) = vAdd (vSub a1 b1) (vSub a2 b2) := by
      intro a1 b1 a2 b2; funext i; simp [vSub, vAdd]; omega
    rw [hS1]
    simp only [chainAdd, linAdd, B.r2.seq.map_add, hs, (S1Complex B.F2).d_add]
    rw [φ.coh2 n u, ψ.coh2 n u]; funext i; simp [vAdd]; omega

private def qMapNeg {A B : QuiverComplex} (φ : QuiverMap A B) : QuiverMap A B where
  fp := chainNeg φ.fp
  f1 := chainNeg φ.f1
  f2 := chainNeg φ.f2
  h1 := linNeg φ.h1
  h2 := linNeg φ.h2
  coh1 n u := by
    have hS1 : (chainS1 (chainNeg φ.f1)).seq.f n (A.r1.seq.f n u) =
        vNeg ((chainS1 φ.f1).seq.f n (A.r1.seq.f n u)) := by
      simp [chainS1, linS1, chainNeg, linNeg, vPack_neg]
    have hs : ∀ a b, vSub (vNeg a) (vNeg b) = vNeg (vSub a b) := by
      intro a b; funext i; simp [vSub, vNeg]; omega
    rw [hS1]
    simp only [chainNeg, linNeg, B.r1.seq.map_neg, hs, (S1Complex B.F1).d_neg]
    rw [φ.coh1 n u]; funext i; simp [vAdd, vNeg]; omega
  coh2 n u := by
    have hS1 : (chainS1 (chainNeg φ.f2)).seq.f n (A.r2.seq.f n u) =
        vNeg ((chainS1 φ.f2).seq.f n (A.r2.seq.f n u)) := by
      simp [chainS1, linS1, chainNeg, linNeg, vPack_neg]
    have hs : ∀ a b, vSub (vNeg a) (vNeg b) = vNeg (vSub a b) := by
      intro a b; funext i; simp [vSub, vNeg]; omega
    rw [hS1]
    simp only [chainNeg, linNeg, B.r2.seq.map_neg, hs, (S1Complex B.F2).d_neg]
    rw [φ.coh2 n u]; funext i; simp [vAdd, vNeg]; omega

private def QuiverNullHomotopic {A B : QuiverComplex} (φ : QuiverMap A B) : Prop :=
  ∃ (sp : LinMapSeq A.Fp B.Fp (-1))
    (s1 : LinMapSeq A.F1 B.F1 (-1))
    (s2 : LinMapSeq A.F2 B.F2 (-1))
    (t1 : LinMapSeq A.Fp (S1Complex B.F1) (-2))
    (t2 : LinMapSeq A.Fp (S1Complex B.F2) (-2)),
    (∀ n u, φ.fp.seq.f n u = vAdd (B.Fp.d (n - 1) (sp.f n u)) (sp.f (n + 1) (A.Fp.d n u))) ∧
    (∀ n u, φ.f1.seq.f n u = vAdd (B.F1.d (n - 1) (s1.f n u)) (s1.f (n + 1) (A.F1.d n u))) ∧
    (∀ n u, φ.f2.seq.f n u = vAdd (B.F2.d (n - 1) (s2.f n u)) (s2.f (n + 1) (A.F2.d n u))) ∧
    (∀ n u, φ.h1.f n u =
      vAdd (vSub (B.r1.seq.f (n - 1) (sp.f n u)) ((linS1 s1).f n (A.r1.seq.f n u)))
           (vSub (t1.f (n + 1) (A.Fp.d n u)) ((S1Complex B.F1).d (n - 2) (t1.f n u)))) ∧
    (∀ n u, φ.h2.f n u =
      vAdd (vSub (B.r2.seq.f (n - 1) (sp.f n u)) ((linS1 s2).f n (A.r2.seq.f n u)))
           (vSub (t2.f (n + 1) (A.Fp.d n u)) ((S1Complex B.F2).d (n - 2) (t2.f n u))))

private def QuiverHomRel (A B : QuiverComplex) (φ ψ : QuiverMap A B) : Prop :=
  QuiverNullHomotopic (qMapAdd φ (qMapNeg ψ))

private theorem qNull_zero (A B : QuiverComplex) : QuiverNullHomotopic (qMapZero A B) := by
  refine ⟨linZero _ _ _, linZero _ _ _, linZero _ _ _, linZero _ _ _, linZero _ _ _,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n _; simp [qMapZero, chainZero, linZero, B.Fp.d_zero, vZero_add]
  · intro n _; simp [qMapZero, chainZero, linZero, B.F1.d_zero, vZero_add]
  · intro n _; simp [qMapZero, chainZero, linZero, B.F2.d_zero, vZero_add]
  · intro n _; simp [qMapZero, linZero, linS1, B.r1.seq.map_zero, vPack_zero,
      (S1Complex B.F1).d_zero, vSub_self, vZero_add]
  · intro n _; simp [qMapZero, linZero, linS1, B.r2.seq.map_zero, vPack_zero,
      (S1Complex B.F2).d_zero, vSub_self, vZero_add]

private theorem qNull_add {A B : QuiverComplex} {φ ψ : QuiverMap A B}
    (hφ : QuiverNullHomotopic φ) (hψ : QuiverNullHomotopic ψ) :
    QuiverNullHomotopic (qMapAdd φ ψ) := by
  rcases hφ with ⟨sp1, s11, s21, t11, t21, hp1, h11, h21, hh11, hh21⟩
  rcases hψ with ⟨sp2, s12, s22, t12, t22, hp2, h12, h22, hh12, hh22⟩
  refine ⟨linAdd sp1 sp2, linAdd s11 s12, linAdd s21 s22, linAdd t11 t12, linAdd t21 t22,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n u; simp only [qMapAdd, chainAdd, linAdd, B.Fp.d_add, hp1, hp2]; funext i; simp [vAdd]; omega
  · intro n u; simp only [qMapAdd, chainAdd, linAdd, B.F1.d_add, h11, h12]; funext i; simp [vAdd]; omega
  · intro n u; simp only [qMapAdd, chainAdd, linAdd, B.F2.d_add, h21, h22]; funext i; simp [vAdd]; omega
  · intro n u
    have hS : (linS1 (linAdd s11 s12)).f n (A.r1.seq.f n u) =
        vAdd ((linS1 s11).f n (A.r1.seq.f n u)) ((linS1 s12).f n (A.r1.seq.f n u)) := by
      simp [linS1, linAdd, vPack_add]
    rw [hS]
    simp only [qMapAdd, linAdd, B.r1.seq.map_add, (S1Complex B.F1).d_add, hh11, hh12]
    funext i; simp [vAdd, vSub]; omega
  · intro n u
    have hS : (linS1 (linAdd s21 s22)).f n (A.r2.seq.f n u) =
        vAdd ((linS1 s21).f n (A.r2.seq.f n u)) ((linS1 s22).f n (A.r2.seq.f n u)) := by
      simp [linS1, linAdd, vPack_add]
    rw [hS]
    simp only [qMapAdd, linAdd, B.r2.seq.map_add, (S1Complex B.F2).d_add, hh21, hh22]
    funext i; simp [vAdd, vSub]; omega

private theorem qNull_neg {A B : QuiverComplex} {φ : QuiverMap A B}
    (hφ : QuiverNullHomotopic φ) : QuiverNullHomotopic (qMapNeg φ) := by
  rcases hφ with ⟨sp, s1, s2, t1, t2, hp, h1, h2, hh1, hh2⟩
  refine ⟨linNeg sp, linNeg s1, linNeg s2, linNeg t1, linNeg t2, ?_, ?_, ?_, ?_, ?_⟩
  · intro n u; simp only [qMapNeg, chainNeg, linNeg, B.Fp.d_neg, hp]; funext i; simp [vAdd, vNeg]; omega
  · intro n u; simp only [qMapNeg, chainNeg, linNeg, B.F1.d_neg, h1]; funext i; simp [vAdd, vNeg]; omega
  · intro n u; simp only [qMapNeg, chainNeg, linNeg, B.F2.d_neg, h2]; funext i; simp [vAdd, vNeg]; omega
  · intro n u
    have hS : (linS1 (linNeg s1)).f n (A.r1.seq.f n u) = vNeg ((linS1 s1).f n (A.r1.seq.f n u)) := by
      simp [linS1, linNeg, vPack_neg]
    rw [hS]
    simp only [qMapNeg, linNeg, B.r1.seq.map_neg, (S1Complex B.F1).d_neg, hh1]
    funext i; simp [vAdd, vSub, vNeg]; omega
  · intro n u
    have hS : (linS1 (linNeg s2)).f n (A.r2.seq.f n u) = vNeg ((linS1 s2).f n (A.r2.seq.f n u)) := by
      simp [linS1, linNeg, vPack_neg]
    rw [hS]
    simp only [qMapNeg, linNeg, B.r2.seq.map_neg, (S1Complex B.F2).d_neg, hh2]
    funext i; simp [vAdd, vSub, vNeg]; omega

private theorem qMap_ext {A B : QuiverComplex} {φ ψ : QuiverMap A B}
    (hp : ∀ n u, φ.fp.seq.f n u = ψ.fp.seq.f n u)
    (h1 : ∀ n u, φ.f1.seq.f n u = ψ.f1.seq.f n u)
    (h2 : ∀ n u, φ.f2.seq.f n u = ψ.f2.seq.f n u)
    (hh1 : ∀ n u, φ.h1.f n u = ψ.h1.f n u)
    (hh2 : ∀ n u, φ.h2.f n u = ψ.h2.f n u) : φ = ψ := by
  cases φ; cases ψ
  simp only [QuiverMap.mk.injEq]
  exact ⟨ChainMap.ext hp, ChainMap.ext h1, ChainMap.ext h2, LinMapSeq.ext hh1, LinMapSeq.ext hh2⟩

private theorem qMapAdd_assoc {A B : QuiverComplex} (φ ψ χ : QuiverMap A B) :
    qMapAdd (qMapAdd φ ψ) χ = qMapAdd φ (qMapAdd ψ χ) := by
  apply qMap_ext <;> (intro n u; funext i; simp [qMapAdd, chainAdd, linAdd, vAdd]; omega)

private theorem qMapAdd_comm {A B : QuiverComplex} (φ ψ : QuiverMap A B) :
    qMapAdd φ ψ = qMapAdd ψ φ := by
  apply qMap_ext <;> (intro n u; funext i; simp [qMapAdd, chainAdd, linAdd, vAdd]; omega)

private theorem qMapZero_add {A B : QuiverComplex} (φ : QuiverMap A B) :
    qMapAdd (qMapZero A B) φ = φ := by
  apply qMap_ext <;> (intro n u; funext i; simp [qMapAdd, qMapZero, chainAdd, chainZero, linAdd, linZero, vAdd, vZero])

private theorem qMapAdd_left_neg {A B : QuiverComplex} (φ : QuiverMap A B) :
    qMapAdd (qMapNeg φ) φ = qMapZero A B := by
  apply qMap_ext <;> (intro n u; funext i; simp [qMapAdd, qMapNeg, qMapZero, chainAdd, chainNeg, chainZero, linAdd, linNeg, linZero, vAdd, vNeg, vZero]; omega)

private theorem qMapNeg_add {A B : QuiverComplex} (φ ψ : QuiverMap A B) :
    qMapNeg (qMapAdd φ ψ) = qMapAdd (qMapNeg φ) (qMapNeg ψ) := by
  apply qMap_ext <;> (intro n u; funext i; simp [qMapAdd, qMapNeg, chainAdd, chainNeg, linAdd, linNeg, vAdd, vNeg]; omega)

private theorem qMapNeg_neg {A B : QuiverComplex} (φ : QuiverMap A B) :
    qMapNeg (qMapNeg φ) = φ := by
  apply qMap_ext <;> (intro n u; funext i; simp [qMapNeg, chainNeg, linNeg, vNeg])

private def QuiverHomSetoid (A B : QuiverComplex) : Setoid (QuiverMap A B) where
  r := QuiverHomRel A B
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro φ; unfold QuiverHomRel; rw [qMapAdd_comm, qMapAdd_left_neg]; exact qNull_zero A B
    · intro φ ψ h
      unfold QuiverHomRel at h ⊢
      have heq : qMapAdd ψ (qMapNeg φ) = qMapNeg (qMapAdd φ (qMapNeg ψ)) := by
        rw [qMapNeg_add, qMapNeg_neg, qMapAdd_comm]
      rw [heq]; exact qNull_neg h
    · intro φ ψ χ h1 h2
      unfold QuiverHomRel at h1 h2 ⊢
      have heq : qMapAdd φ (qMapNeg χ) = qMapAdd (qMapAdd φ (qMapNeg ψ)) (qMapAdd ψ (qMapNeg χ)) := by
        rw [qMapAdd_assoc, ← qMapAdd_assoc (qMapNeg ψ) ψ (qMapNeg χ),
            qMapAdd_left_neg, qMapZero_add]
      rw [heq]; exact qNull_add h1 h2

private def QuiverHomAb (A B : QuiverComplex) : AbGroup where
  carrier := Quotient (QuiverHomSetoid A B)
  zero := Quotient.mk (QuiverHomSetoid A B) (qMapZero A B)
  add := Quotient.lift₂ (fun φ ψ => Quotient.mk (QuiverHomSetoid A B) (qMapAdd φ ψ)) (by
    intro φ1 ψ1 φ2 ψ2 h1 h2
    apply Quotient.sound
    change QuiverNullHomotopic (qMapAdd (qMapAdd φ1 ψ1) (qMapNeg (qMapAdd φ2 ψ2)))
    have heq : qMapAdd (qMapAdd φ1 ψ1) (qMapNeg (qMapAdd φ2 ψ2)) =
        qMapAdd (qMapAdd φ1 (qMapNeg φ2)) (qMapAdd ψ1 (qMapNeg ψ2)) := by
      rw [qMapNeg_add, qMapAdd_assoc, ← qMapAdd_assoc ψ1 (qMapNeg φ2) (qMapNeg ψ2),
          qMapAdd_comm ψ1 (qMapNeg φ2), qMapAdd_assoc (qMapNeg φ2) ψ1 (qMapNeg ψ2),
          ← qMapAdd_assoc]
    rw [heq]; exact qNull_add h1 h2)
  neg := Quotient.lift (fun φ => Quotient.mk (QuiverHomSetoid A B) (qMapNeg φ)) (by
    intro φ ψ h
    apply Quotient.sound
    change QuiverNullHomotopic (qMapAdd (qMapNeg φ) (qMapNeg (qMapNeg ψ)))
    rw [← qMapNeg_add]; exact qNull_neg h)
  add_assoc a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    congrArg (Quotient.mk (QuiverHomSetoid A B)) (qMapAdd_assoc x y z))
  add_comm a b := Quotient.inductionOn₂ a b (fun x y =>
    congrArg (Quotient.mk (QuiverHomSetoid A B)) (qMapAdd_comm x y))
  zero_add a := Quotient.inductionOn a (fun x =>
    congrArg (Quotient.mk (QuiverHomSetoid A B)) (qMapZero_add x))
  add_left_neg a := Quotient.inductionOn a (fun x =>
    congrArg (Quotient.mk (QuiverHomSetoid A B)) (qMapAdd_left_neg x))

private def mkQuiverHomIso {A1 B1 A2 B2 : QuiverComplex}
    (toF : QuiverMap A1 B1 → QuiverMap A2 B2)
    (invF : QuiverMap A2 B2 → QuiverMap A1 B1)
    (to_add : ∀ φ ψ, toF (qMapAdd φ ψ) = qMapAdd (toF φ) (toF ψ))
    (to_neg : ∀ φ, toF (qMapNeg φ) = qMapNeg (toF φ))
    (inv_add : ∀ φ ψ, invF (qMapAdd φ ψ) = qMapAdd (invF φ) (invF ψ))
    (inv_neg : ∀ φ, invF (qMapNeg φ) = qMapNeg (invF φ))
    (to_null : ∀ φ, QuiverNullHomotopic φ → QuiverNullHomotopic (toF φ))
    (inv_null : ∀ φ, QuiverNullHomotopic φ → QuiverNullHomotopic (invF φ))
    (left_inv : ∀ φ, invF (toF φ) = φ)
    (right_inv : ∀ ψ, toF (invF ψ) = ψ) :
    AbIso (QuiverHomAb A1 B1) (QuiverHomAb A2 B2) where
  toHom :=
    { toFun := Quotient.lift (fun φ => Quotient.mk (QuiverHomSetoid A2 B2) (toF φ)) (by
        intro φ ψ h
        apply Quotient.sound
        change QuiverNullHomotopic (qMapAdd (toF φ) (qMapNeg (toF ψ)))
        rw [← to_neg, ← to_add]
        exact to_null _ h)
      map_add := fun a b => Quotient.inductionOn₂ a b (fun φ ψ =>
        congrArg (Quotient.mk (QuiverHomSetoid A2 B2)) (to_add φ ψ)) }
  invHom :=
    { toFun := Quotient.lift (fun φ => Quotient.mk (QuiverHomSetoid A1 B1) (invF φ)) (by
        intro φ ψ h
        apply Quotient.sound
        change QuiverNullHomotopic (qMapAdd (invF φ) (qMapNeg (invF ψ)))
        rw [← inv_neg, ← inv_add]
        exact inv_null _ h)
      map_add := fun a b => Quotient.inductionOn₂ a b (fun φ ψ =>
        congrArg (Quotient.mk (QuiverHomSetoid A1 B1)) (inv_add φ ψ)) }
  left_inv := fun a => Quotient.inductionOn a (fun φ =>
    congrArg (Quotient.mk (QuiverHomSetoid A1 B1)) (left_inv φ))
  right_inv := fun b => Quotient.inductionOn b (fun ψ =>
    congrArg (Quotient.mk (QuiverHomSetoid A2 B2)) (right_inv ψ))

private def costalkP (Q : QuiverComplex) : ProjComplex :=
  Cocone2 Q.r1 Q.r2

private def crossLe0 (Q : QuiverComplex) : Prop :=
  SplitAcyclicAbove 0 Q.Fp ∧ SplitAcyclicAbove (-1) Q.F1 ∧ SplitAcyclicAbove (-1) Q.F2

private def crossGe0 (Q : QuiverComplex) : Prop :=
  SplitAcyclicBelow 0 (costalkP Q) ∧ SplitAcyclicBelow (-1) Q.F1 ∧ SplitAcyclicBelow (-1) Q.F2

private theorem splitAbove_shift (a k : Int) (C : ProjComplex) :
    SplitAcyclicAbove a (C.shift k) ↔ SplitAcyclicAbove (a + k) C := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨{
      f := fun n u => s.f (n - k) u
      map_zero := fun n => s.map_zero (n - k)
      map_add := fun n u v => s.map_add (n - k) u v
      map_neg := fun n u => s.map_neg (n - k) u
      proj_in := fun n u => by
        have h := s.proj_in (n - k) u
        have heq : (n - k) + k = n := by omega
        simpa [ProjComplex.shift, heq] using h
      proj_out := fun n u => by
        have h := s.proj_out (n - k) u
        have heq : (n - k + -1) + k = n + -1 := by omega
        simpa [ProjComplex.shift, heq] using h
    }, ?_⟩
    intro n hn u
    have h := hs (n - k) (by omega) u
    have e1 : (n - k) + k = n := by omega
    have e2 : (n - k - 1) + k = n - 1 := by omega
    have e3 : (n - k) + 1 = (n + 1) - k := by omega
    simpa [ProjComplex.shift, e1, e2, e3] using h
  · rintro ⟨s, hs⟩
    refine ⟨{
      f := fun n u => s.f (n + k) u
      map_zero := fun n => s.map_zero (n + k)
      map_add := fun n u v => s.map_add (n + k) u v
      map_neg := fun n u => s.map_neg (n + k) u
      proj_in := fun n u => s.proj_in (n + k) u
      proj_out := fun n u => by
        have h := s.proj_out (n + k) u
        have heq : (n + k) + -1 = (n + -1) + k := by omega
        simpa [ProjComplex.shift, heq] using h
    }, ?_⟩
    intro n hn u
    have h := hs (n + k) (by omega) u
    have e1 : (n - 1) + k = (n + k) - 1 := by omega
    have e2 : (n + 1) + k = (n + k) + 1 := by omega
    simpa [ProjComplex.shift, e1, e2] using h

private theorem splitBelow_shift (b k : Int) (D : ProjComplex) :
    SplitAcyclicBelow b (D.shift k) ↔ SplitAcyclicBelow (b + k) D := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨{
      f := fun n u => s.f (n - k) u
      map_zero := fun n => s.map_zero (n - k)
      map_add := fun n u v => s.map_add (n - k) u v
      map_neg := fun n u => s.map_neg (n - k) u
      proj_in := fun n u => by
        have h := s.proj_in (n - k) u
        have heq : (n - k) + k = n := by omega
        simpa [ProjComplex.shift, heq] using h
      proj_out := fun n u => by
        have h := s.proj_out (n - k) u
        have heq : (n - k + -1) + k = n + -1 := by omega
        simpa [ProjComplex.shift, heq] using h
    }, ?_⟩
    intro n hn u
    have h := hs (n - k) (by omega) u
    have e1 : (n - k) + k = n := by omega
    have e2 : (n - k - 1) + k = n - 1 := by omega
    have e3 : (n - k) + 1 = (n + 1) - k := by omega
    simpa [ProjComplex.shift, e1, e2, e3] using h
  · rintro ⟨s, hs⟩
    refine ⟨{
      f := fun n u => s.f (n + k) u
      map_zero := fun n => s.map_zero (n + k)
      map_add := fun n u v => s.map_add (n + k) u v
      map_neg := fun n u => s.map_neg (n + k) u
      proj_in := fun n u => s.proj_in (n + k) u
      proj_out := fun n u => by
        have h := s.proj_out (n + k) u
        have heq : (n + k) + -1 = (n + -1) + k := by omega
        simpa [ProjComplex.shift, heq] using h
    }, ?_⟩
    intro n hn u
    have h := hs (n + k) (by omega) u
    have e1 : (n - 1) + k = (n + k) - 1 := by omega
    have e2 : (n + 1) + k = (n + k) + 1 := by omega
    simpa [ProjComplex.shift, e1, e2] using h

private theorem costalkP_shift_eq (k : Int) (Q : QuiverComplex) :
    costalkP (Q.shift k) = (costalkP Q).shift k := by
  unfold costalkP Cocone2 QuiverComplex.shift ProjComplex.shift S1Complex
  congr 1
  · funext n u
    have e1 : (n - 1) + k = (n + k) - 1 := by omega
    have e2 : (n - 1) - 1 + k = (n + k) - 1 - 1 := by omega
    simp [e1, e2]
  · funext n u
    have e1 : (n - 1) + k = (n + k) - 1 := by omega
    have e2 : (n - 1) - 1 + k = (n + k) - 1 - 1 := by omega
    simp [e1, e2]

private theorem cross_ortho (A B : QuiverComplex) (hA : crossLe0 A) (hB : crossGe0 (B.shift 1)) :
    IsZeroAb (QuiverHomAb A B) := by
  intro q
  refine Quotient.inductionOn q (fun φ => ?_)
  apply Quotient.sound
  change QuiverNullHomotopic (qMapAdd φ (qMapNeg (qMapZero A B)))
  have hzero : qMapAdd φ (qMapNeg (qMapZero A B)) = φ := by
    apply qMap_ext <;> (intro n u; funext i; simp [qMapAdd, qMapNeg, qMapZero, chainAdd, chainNeg, chainZero, linAdd, linNeg, linZero, vAdd, vNeg, vZero])
  rw [hzero]
  have hB1 : SplitAcyclicBelow 0 B.F1 := (splitBelow_shift (-1) 1 B.F1).mp hB.2.1
  have hB2 : SplitAcyclicBelow 0 B.F2 := (splitBelow_shift (-1) 1 B.F2).mp hB.2.2
  have hBp : SplitAcyclicBelow 1 (costalkP B) := by
    have h := hB.1
    rw [costalkP_shift_eq] at h
    exact (splitBelow_shift 0 1 (costalkP B)).mp h
  rcases chainMap_nullHomotopic_of_split hA.2.1 hB1 (by omega) φ.f1 with ⟨s1, hs1⟩
  rcases chainMap_nullHomotopic_of_split hA.2.2 hB2 (by omega) φ.f2 with ⟨s2, hs2⟩
  have hS1_hom : ∀ (C D : ProjComplex) (f : ChainMap C D) (s : LinMapSeq C D (-1)),
      (∀ n u, f.seq.f n u = vAdd (D.d (n - 1) (s.f n u)) (s.f (n + 1) (C.d n u))) →
      ∀ n u, (chainS1 f).seq.f n u =
        vAdd ((S1Complex D).d (n - 1) ((linS1 s).f n u)) ((linS1 s).f (n + 1) ((S1Complex C).d n u)) := by
    intro C D f s hs n u
    have e1 : (n - 1) - 1 = n - 2 := by omega
    have e2 : (n + 1) - 1 = n := by omega
    simp only [chainS1, linS1, S1Complex, vUnpackL_pack, vUnpackR_pack, e1, e2]
    rw [← vPack_add]
    congr 1
    · exact hs n (vUnpackL u)
    · have h := hs (n - 1) (vUnpackR u)
      have e3 : (n - 1) + 1 = n := by omega
      rw [e1, e3] at h; exact h
  let h1' : Int → Vec → Vec := fun n u => vAdd (φ.h1.f n u) ((linS1 s1).f n (A.r1.seq.f n u))
  let h2' : Int → Vec → Vec := fun n u => vAdd (φ.h2.f n u) ((linS1 s2).f n (A.r2.seq.f n u))
  let ψ : ChainMap A.Fp (costalkP B) :=
    { seq :=
        { f := fun n u => vPack (φ.fp.seq.f n u) (vPack (h1' n u) (h2' n u))
          map_zero := fun n => by
            simp [h1', h2', φ.fp.seq.map_zero, φ.h1.map_zero, φ.h2.map_zero,
              A.r1.seq.map_zero, A.r2.seq.map_zero, (linS1 s1).map_zero, (linS1 s2).map_zero,
              vZero_add, vPack_zero]
          map_add := fun n u v => by
            simp only [h1', h2', φ.fp.seq.map_add, φ.h1.map_add, φ.h2.map_add,
              A.r1.seq.map_add, A.r2.seq.map_add, (linS1 s1).map_add, (linS1 s2).map_add]
            rw [← vPack_add, ← vPack_add]
            congr 1; congr 1 <;> (funext i; simp [vAdd]; omega)
          map_neg := fun n u => by
            simp only [h1', h2', φ.fp.seq.map_neg, φ.h1.map_neg, φ.h2.map_neg,
              A.r1.seq.map_neg, A.r2.seq.map_neg, (linS1 s1).map_neg, (linS1 s2).map_neg]
            rw [← vPack_neg, ← vPack_neg]
            congr 1; congr 1 <;> (funext i; simp [vAdd, vNeg]; omega)
          proj_in := fun n u => by
            simp [h1', h2', φ.fp.seq.proj_in, φ.h1.proj_in, φ.h2.proj_in,
              A.r1.seq.proj_in, A.r2.seq.proj_in]
          proj_out := fun n u => by
            have ep : n + 0 = n := by omega
            have em : n + -1 = n - 1 := by omega
            have hp := φ.fp.seq.proj_out n u; rw [ep] at hp
            have h1p := φ.h1.proj_out n u; rw [em] at h1p
            have h2p := φ.h2.proj_out n u; rw [em] at h2p
            have hs1p := (linS1 s1).proj_out n (A.r1.seq.f n u); rw [em] at hs1p
            have hs2p := (linS1 s2).proj_out n (A.r2.seq.f n u); rw [em] at hs2p
            simp only [costalkP, Cocone2, vUnpackL_pack, vUnpackR_pack, ep,
              (S1Complex B.F1).proj_add, (S1Complex B.F2).proj_add, h1', h2', hp, h1p, h2p, hs1p, hs2p] }
      comm := fun n u => by
        simp only [costalkP, Cocone2, vUnpackL_pack, vUnpackR_pack]
        congr 1
        · exact φ.fp.comm n u
        · congr 1
          · have hc := φ.coh1 n u
            have hs := hS1_hom A.F1 B.F1 φ.f1 s1 hs1 n (A.r1.seq.f n u)
            rw [A.r1.comm n u] at hs
            simp only [h1', (S1Complex B.F1).d_add]
            funext i
            have hc_i := congrFun hc i
            have hs_i := congrFun hs i
            simp only [vSub, vAdd] at hc_i hs_i ⊢
            omega
          · have hc := φ.coh2 n u
            have hs := hS1_hom A.F2 B.F2 φ.f2 s2 hs2 n (A.r2.seq.f n u)
            rw [A.r2.comm n u] at hs
            simp only [h2', (S1Complex B.F2).d_add]
            funext i
            have hc_i := congrFun hc i
            have hs_i := congrFun hs i
            simp only [vSub, vAdd] at hc_i hs_i ⊢
            omega }
  rcases chainMap_nullHomotopic_of_split hA.1 hBp (by omega) ψ with ⟨H, hH⟩
  let sp : LinMapSeq A.Fp B.Fp (-1) :=
    { f := fun n u => vUnpackL (H.f n u)
      map_zero := fun n => by rw [H.map_zero]; rfl
      map_add := fun n u v => by rw [H.map_add]; rfl
      map_neg := fun n u => by rw [H.map_neg]; rfl
      proj_in := fun n u => by rw [H.proj_in]
      proj_out := fun n u => by
        have h := congrArg vUnpackL (H.proj_out n u)
        simpa [costalkP, Cocone2, vUnpackL_pack] using h }
  let t1 : LinMapSeq A.Fp (S1Complex B.F1) (-2) :=
    { f := fun n u => vUnpackL (vUnpackR (H.f n u))
      map_zero := fun n => by rw [H.map_zero]; rfl
      map_add := fun n u v => by rw [H.map_add]; rfl
      map_neg := fun n u => by rw [H.map_neg]; rfl
      proj_in := fun n u => by rw [H.proj_in]
      proj_out := fun n u => by
        have h := congrArg (fun v => vUnpackL (vUnpackR v)) (H.proj_out n u)
        have heq : n + -1 - 1 = n + -2 := by omega
        simpa [costalkP, Cocone2, vUnpackL_pack, vUnpackR_pack, heq] using h }
  let t2 : LinMapSeq A.Fp (S1Complex B.F2) (-2) :=
    { f := fun n u => vUnpackR (vUnpackR (H.f n u))
      map_zero := fun n => by rw [H.map_zero]; rfl
      map_add := fun n u v => by rw [H.map_add]; rfl
      map_neg := fun n u => by rw [H.map_neg]; rfl
      proj_in := fun n u => by rw [H.proj_in]
      proj_out := fun n u => by
        have h := congrArg (fun v => vUnpackR (vUnpackR v)) (H.proj_out n u)
        have heq : n + -1 - 1 = n + -2 := by omega
        simpa [costalkP, Cocone2, vUnpackL_pack, vUnpackR_pack, heq] using h }
  refine ⟨sp, s1, s2, t1, t2, ?_, hs1, hs2, ?_, ?_⟩
  · intro n u
    have h := congrArg vUnpackL (hH n u)
    simpa [ψ, costalkP, Cocone2, sp, vUnpackL_add, vUnpackL_pack] using h
  · intro n u
    have h := congrArg (fun v => vUnpackL (vUnpackR v)) (hH n u)
    have heq : (n - 1) - 1 = n - 2 := by omega
    simp only [ψ, costalkP, Cocone2, h1', vUnpackR_add, vUnpackL_add, vUnpackL_pack, vUnpackR_pack, heq] at h
    funext i
    have hi := congrFun h i
    simp only [sp, t1, vAdd, vSub] at hi ⊢
    omega
  · intro n u
    have h := congrArg (fun v => vUnpackR (vUnpackR v)) (hH n u)
    have heq : (n - 1) - 1 = n - 2 := by omega
    simp only [ψ, costalkP, Cocone2, h2', vUnpackR_add, vUnpackR_pack, heq] at h
    funext i
    have hi := congrFun h i
    simp only [sp, t2, vAdd, vSub] at hi ⊢
    omega

private def quiverShiftHomIso (k : Int) (A B : QuiverComplex) :
    AbIso (QuiverHomAb A B) (QuiverHomAb (A.shift k) (B.shift k)) :=
  let shiftMap (φ : QuiverMap A B) : QuiverMap (A.shift k) (B.shift k) :=
    { fp :=
        { seq :=
            { f := fun n u => φ.fp.seq.f (n + k) u
              map_zero := fun n => φ.fp.seq.map_zero (n + k)
              map_add := fun n u v => φ.fp.seq.map_add (n + k) u v
              map_neg := fun n u => φ.fp.seq.map_neg (n + k) u
              proj_in := fun n u => φ.fp.seq.proj_in (n + k) u
              proj_out := fun n u => by
                have h := φ.fp.seq.proj_out (n + k) u
                simpa [QuiverComplex.shift, ProjComplex.shift] using h }
          comm := fun n u => by
            have heq : (n + 1) + k = (n + k) + 1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, heq] using φ.fp.comm (n + k) u }
      f1 :=
        { seq :=
            { f := fun n u => φ.f1.seq.f (n + k) u
              map_zero := fun n => φ.f1.seq.map_zero (n + k)
              map_add := fun n u v => φ.f1.seq.map_add (n + k) u v
              map_neg := fun n u => φ.f1.seq.map_neg (n + k) u
              proj_in := fun n u => φ.f1.seq.proj_in (n + k) u
              proj_out := fun n u => by
                have h := φ.f1.seq.proj_out (n + k) u
                simpa [QuiverComplex.shift, ProjComplex.shift] using h }
          comm := fun n u => by
            have heq : (n + 1) + k = (n + k) + 1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, heq] using φ.f1.comm (n + k) u }
      f2 :=
        { seq :=
            { f := fun n u => φ.f2.seq.f (n + k) u
              map_zero := fun n => φ.f2.seq.map_zero (n + k)
              map_add := fun n u v => φ.f2.seq.map_add (n + k) u v
              map_neg := fun n u => φ.f2.seq.map_neg (n + k) u
              proj_in := fun n u => φ.f2.seq.proj_in (n + k) u
              proj_out := fun n u => by
                have h := φ.f2.seq.proj_out (n + k) u
                simpa [QuiverComplex.shift, ProjComplex.shift] using h }
          comm := fun n u => by
            have heq : (n + 1) + k = (n + k) + 1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, heq] using φ.f2.comm (n + k) u }
      h1 :=
        { f := fun n u => φ.h1.f (n + k) u
          map_zero := fun n => φ.h1.map_zero (n + k)
          map_add := fun n u v => φ.h1.map_add (n + k) u v
          map_neg := fun n u => φ.h1.map_neg (n + k) u
          proj_in := fun n u => φ.h1.proj_in (n + k) u
          proj_out := fun n u => by
            have h := φ.h1.proj_out (n + k) u
            have e1 : (n + -1) + k = (n + k) + -1 := by omega
            have e2 : (n + -1) - 1 + k = ((n + k) + -1) - 1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2] using h }
      h2 :=
        { f := fun n u => φ.h2.f (n + k) u
          map_zero := fun n => φ.h2.map_zero (n + k)
          map_add := fun n u v => φ.h2.map_add (n + k) u v
          map_neg := fun n u => φ.h2.map_neg (n + k) u
          proj_in := fun n u => φ.h2.proj_in (n + k) u
          proj_out := fun n u => by
            have h := φ.h2.proj_out (n + k) u
            have e1 : (n + -1) + k = (n + k) + -1 := by omega
            have e2 : (n + -1) - 1 + k = ((n + k) + -1) - 1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2] using h }
      coh1 := fun n u => by
        have e1 : (n - 1) + k = (n + k) - 1 := by omega
        have e2 : (n - 1) - 1 + k = (n + k) - 1 - 1 := by omega
        have e3 : (n + 1) + k = (n + k) + 1 := by omega
        simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, chainS1, linS1, e1, e2, e3] using φ.coh1 (n + k) u
      coh2 := fun n u => by
        have e1 : (n - 1) + k = (n + k) - 1 := by omega
        have e2 : (n - 1) - 1 + k = (n + k) - 1 - 1 := by omega
        have e3 : (n + 1) + k = (n + k) + 1 := by omega
        simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, chainS1, linS1, e1, e2, e3] using φ.coh2 (n + k) u }
  let unshiftMap (ψ : QuiverMap (A.shift k) (B.shift k)) : QuiverMap A B :=
    { fp :=
        { seq :=
            { f := fun n u => ψ.fp.seq.f (n - k) u
              map_zero := fun n => ψ.fp.seq.map_zero (n - k)
              map_add := fun n u v => ψ.fp.seq.map_add (n - k) u v
              map_neg := fun n u => ψ.fp.seq.map_neg (n - k) u
              proj_in := fun n u => by
                have h := ψ.fp.seq.proj_in (n - k) u
                have e : (n - k) + k = n := by omega
                simpa [QuiverComplex.shift, ProjComplex.shift, e] using h
              proj_out := fun n u => by
                have h := ψ.fp.seq.proj_out (n - k) u
                have e : (n - k + 0) + k = n + 0 := by omega
                simpa [QuiverComplex.shift, ProjComplex.shift, e] using h }
          comm := fun n u => by
            have e1 : (n - k) + k = n := by omega
            have e2 : (n - k) + 1 = (n + 1) - k := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e1, e2] using ψ.fp.comm (n - k) u }
      f1 :=
        { seq :=
            { f := fun n u => ψ.f1.seq.f (n - k) u
              map_zero := fun n => ψ.f1.seq.map_zero (n - k)
              map_add := fun n u v => ψ.f1.seq.map_add (n - k) u v
              map_neg := fun n u => ψ.f1.seq.map_neg (n - k) u
              proj_in := fun n u => by
                have h := ψ.f1.seq.proj_in (n - k) u
                have e : (n - k) + k = n := by omega
                simpa [QuiverComplex.shift, ProjComplex.shift, e] using h
              proj_out := fun n u => by
                have h := ψ.f1.seq.proj_out (n - k) u
                have e : (n - k + 0) + k = n + 0 := by omega
                simpa [QuiverComplex.shift, ProjComplex.shift, e] using h }
          comm := fun n u => by
            have e1 : (n - k) + k = n := by omega
            have e2 : (n - k) + 1 = (n + 1) - k := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e1, e2] using ψ.f1.comm (n - k) u }
      f2 :=
        { seq :=
            { f := fun n u => ψ.f2.seq.f (n - k) u
              map_zero := fun n => ψ.f2.seq.map_zero (n - k)
              map_add := fun n u v => ψ.f2.seq.map_add (n - k) u v
              map_neg := fun n u => ψ.f2.seq.map_neg (n - k) u
              proj_in := fun n u => by
                have h := ψ.f2.seq.proj_in (n - k) u
                have e : (n - k) + k = n := by omega
                simpa [QuiverComplex.shift, ProjComplex.shift, e] using h
              proj_out := fun n u => by
                have h := ψ.f2.seq.proj_out (n - k) u
                have e : (n - k + 0) + k = n + 0 := by omega
                simpa [QuiverComplex.shift, ProjComplex.shift, e] using h }
          comm := fun n u => by
            have e1 : (n - k) + k = n := by omega
            have e2 : (n - k) + 1 = (n + 1) - k := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e1, e2] using ψ.f2.comm (n - k) u }
      h1 :=
        { f := fun n u => ψ.h1.f (n - k) u
          map_zero := fun n => ψ.h1.map_zero (n - k)
          map_add := fun n u v => ψ.h1.map_add (n - k) u v
          map_neg := fun n u => ψ.h1.map_neg (n - k) u
          proj_in := fun n u => by
            have h := ψ.h1.proj_in (n - k) u
            have e : (n - k) + k = n := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using h
          proj_out := fun n u => by
            have h := ψ.h1.proj_out (n - k) u
            have e1 : (n - k + -1) + k = n + -1 := by omega
            have e2 : (n - k + -1) - 1 + k = (n + -1) - 1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2] using h }
      h2 :=
        { f := fun n u => ψ.h2.f (n - k) u
          map_zero := fun n => ψ.h2.map_zero (n - k)
          map_add := fun n u v => ψ.h2.map_add (n - k) u v
          map_neg := fun n u => ψ.h2.map_neg (n - k) u
          proj_in := fun n u => by
            have h := ψ.h2.proj_in (n - k) u
            have e : (n - k) + k = n := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using h
          proj_out := fun n u => by
            have h := ψ.h2.proj_out (n - k) u
            have e1 : (n - k + -1) + k = n + -1 := by omega
            have e2 : (n - k + -1) - 1 + k = (n + -1) - 1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2] using h }
      coh1 := fun n u => by
        have e1 : (n - k) + k = n := by omega
        have e2 : (n - k) - 1 = (n - 1) - k := by omega
        have e3 : (n - k - 1) + k = n - 1 := by omega
        have e4 : (n - 1 - k) - 1 + k = (n - 1) - 1 := by omega
        have e5 : (n - k) + 1 = (n + 1) - k := by omega
        simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, chainS1, linS1, e1, e2, e3, e4, e5] using ψ.coh1 (n - k) u
      coh2 := fun n u => by
        have e1 : (n - k) + k = n := by omega
        have e2 : (n - k) - 1 = (n - 1) - k := by omega
        have e3 : (n - k - 1) + k = n - 1 := by omega
        have e4 : (n - 1 - k) - 1 + k = (n - 1) - 1 := by omega
        have e5 : (n - k) + 1 = (n + 1) - k := by omega
        simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, chainS1, linS1, e1, e2, e3, e4, e5] using ψ.coh2 (n - k) u }
  mkQuiverHomIso shiftMap unshiftMap
    (fun _ _ => by apply qMap_ext <;> (intro _ _; rfl))
    (fun _ => by apply qMap_ext <;> (intro _ _; rfl))
    (fun _ _ => by apply qMap_ext <;> (intro _ _; rfl))
    (fun _ => by apply qMap_ext <;> (intro _ _; rfl))
    (by
      intro φ ⟨sp, s1, s2, t1, t2, hp, h1, h2, hh1, hh2⟩
      refine ⟨
        { f := fun n u => sp.f (n + k) u
          map_zero := fun n => sp.map_zero (n + k)
          map_add := fun n u v => sp.map_add (n + k) u v
          map_neg := fun n u => sp.map_neg (n + k) u
          proj_in := fun n u => sp.proj_in (n + k) u
          proj_out := fun n u => by
            have e : (n + -1) + k = (n + k) + -1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using sp.proj_out (n + k) u },
        { f := fun n u => s1.f (n + k) u
          map_zero := fun n => s1.map_zero (n + k)
          map_add := fun n u v => s1.map_add (n + k) u v
          map_neg := fun n u => s1.map_neg (n + k) u
          proj_in := fun n u => s1.proj_in (n + k) u
          proj_out := fun n u => by
            have e : (n + -1) + k = (n + k) + -1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using s1.proj_out (n + k) u },
        { f := fun n u => s2.f (n + k) u
          map_zero := fun n => s2.map_zero (n + k)
          map_add := fun n u v => s2.map_add (n + k) u v
          map_neg := fun n u => s2.map_neg (n + k) u
          proj_in := fun n u => s2.proj_in (n + k) u
          proj_out := fun n u => by
            have e : (n + -1) + k = (n + k) + -1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using s2.proj_out (n + k) u },
        { f := fun n u => t1.f (n + k) u
          map_zero := fun n => t1.map_zero (n + k)
          map_add := fun n u v => t1.map_add (n + k) u v
          map_neg := fun n u => t1.map_neg (n + k) u
          proj_in := fun n u => t1.proj_in (n + k) u
          proj_out := fun n u => by
            have e1 : (n + -2) + k = (n + k) + -2 := by omega
            have e2 : (n + -2) - 1 + k = ((n + k) + -2) - 1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2] using t1.proj_out (n + k) u },
        { f := fun n u => t2.f (n + k) u
          map_zero := fun n => t2.map_zero (n + k)
          map_add := fun n u v => t2.map_add (n + k) u v
          map_neg := fun n u => t2.map_neg (n + k) u
          proj_in := fun n u => t2.proj_in (n + k) u
          proj_out := fun n u => by
            have e1 : (n + -2) + k = (n + k) + -2 := by omega
            have e2 : (n + -2) - 1 + k = ((n + k) + -2) - 1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2] using t2.proj_out (n + k) u },
        ?_, ?_, ?_, ?_, ?_⟩
      · intro n u
        have e1 : (n - 1) + k = (n + k) - 1 := by omega
        have e2 : (n + 1) + k = (n + k) + 1 := by omega
        simpa [shiftMap, QuiverComplex.shift, ProjComplex.shift, e1, e2] using hp (n + k) u
      · intro n u
        have e1 : (n - 1) + k = (n + k) - 1 := by omega
        have e2 : (n + 1) + k = (n + k) + 1 := by omega
        simpa [shiftMap, QuiverComplex.shift, ProjComplex.shift, e1, e2] using h1 (n + k) u
      · intro n u
        have e1 : (n - 1) + k = (n + k) - 1 := by omega
        have e2 : (n + 1) + k = (n + k) + 1 := by omega
        simpa [shiftMap, QuiverComplex.shift, ProjComplex.shift, e1, e2] using h2 (n + k) u
      · intro n u
        have e1 : (n - 1) + k = (n + k) - 1 := by omega
        have e2 : (n + 1) + k = (n + k) + 1 := by omega
        have e3 : (n - 2) + k = (n + k) - 2 := by omega
        have e4 : (n - 2) - 1 + k = (n + k) - 2 - 1 := by omega
        simpa [shiftMap, QuiverComplex.shift, ProjComplex.shift, S1Complex, linS1, e1, e2, e3, e4] using hh1 (n + k) u
      · intro n u
        have e1 : (n - 1) + k = (n + k) - 1 := by omega
        have e2 : (n + 1) + k = (n + k) + 1 := by omega
        have e3 : (n - 2) + k = (n + k) - 2 := by omega
        have e4 : (n - 2) - 1 + k = (n + k) - 2 - 1 := by omega
        simpa [shiftMap, QuiverComplex.shift, ProjComplex.shift, S1Complex, linS1, e1, e2, e3, e4] using hh2 (n + k) u)
    (by
      intro ψ ⟨sp, s1, s2, t1, t2, hp, h1, h2, hh1, hh2⟩
      refine ⟨
        { f := fun n u => sp.f (n - k) u
          map_zero := fun n => sp.map_zero (n - k)
          map_add := fun n u v => sp.map_add (n - k) u v
          map_neg := fun n u => sp.map_neg (n - k) u
          proj_in := fun n u => by
            have e : (n - k) + k = n := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using sp.proj_in (n - k) u
          proj_out := fun n u => by
            have e : (n - k + -1) + k = n + -1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using sp.proj_out (n - k) u },
        { f := fun n u => s1.f (n - k) u
          map_zero := fun n => s1.map_zero (n - k)
          map_add := fun n u v => s1.map_add (n - k) u v
          map_neg := fun n u => s1.map_neg (n - k) u
          proj_in := fun n u => by
            have e : (n - k) + k = n := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using s1.proj_in (n - k) u
          proj_out := fun n u => by
            have e : (n - k + -1) + k = n + -1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using s1.proj_out (n - k) u },
        { f := fun n u => s2.f (n - k) u
          map_zero := fun n => s2.map_zero (n - k)
          map_add := fun n u v => s2.map_add (n - k) u v
          map_neg := fun n u => s2.map_neg (n - k) u
          proj_in := fun n u => by
            have e : (n - k) + k = n := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using s2.proj_in (n - k) u
          proj_out := fun n u => by
            have e : (n - k + -1) + k = n + -1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using s2.proj_out (n - k) u },
        { f := fun n u => t1.f (n - k) u
          map_zero := fun n => t1.map_zero (n - k)
          map_add := fun n u v => t1.map_add (n - k) u v
          map_neg := fun n u => t1.map_neg (n - k) u
          proj_in := fun n u => by
            have e : (n - k) + k = n := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using t1.proj_in (n - k) u
          proj_out := fun n u => by
            have e1 : (n - k + -2) + k = n + -2 := by omega
            have e2 : (n - k + -2) - 1 + k = (n + -2) - 1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2] using t1.proj_out (n - k) u },
        { f := fun n u => t2.f (n - k) u
          map_zero := fun n => t2.map_zero (n - k)
          map_add := fun n u v => t2.map_add (n - k) u v
          map_neg := fun n u => t2.map_neg (n - k) u
          proj_in := fun n u => by
            have e : (n - k) + k = n := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, e] using t2.proj_in (n - k) u
          proj_out := fun n u => by
            have e1 : (n - k + -2) + k = n + -2 := by omega
            have e2 : (n - k + -2) - 1 + k = (n + -2) - 1 := by omega
            simpa [QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2] using t2.proj_out (n - k) u },
        ?_, ?_, ?_, ?_, ?_⟩
      · intro n u
        have e1 : (n - k - 1) + k = n - 1 := by omega
        have e2 : (n - k) + 1 = (n + 1) - k := by omega
        have e3 : (n - k) + k = n := by omega
        simpa [unshiftMap, QuiverComplex.shift, ProjComplex.shift, e1, e2, e3] using hp (n - k) u
      · intro n u
        have e1 : (n - k - 1) + k = n - 1 := by omega
        have e2 : (n - k) + 1 = (n + 1) - k := by omega
        have e3 : (n - k) + k = n := by omega
        simpa [unshiftMap, QuiverComplex.shift, ProjComplex.shift, e1, e2, e3] using h1 (n - k) u
      · intro n u
        have e1 : (n - k - 1) + k = n - 1 := by omega
        have e2 : (n - k) + 1 = (n + 1) - k := by omega
        have e3 : (n - k) + k = n := by omega
        simpa [unshiftMap, QuiverComplex.shift, ProjComplex.shift, e1, e2, e3] using h2 (n - k) u
      · intro n u
        have e1 : (n - k) + k = n := by omega
        have e2 : (n - k - 1) + k = n - 1 := by omega
        have e3 : (n - k) - 1 = (n - 1) - k := by omega
        have e4 : (n - k) + 1 = (n + 1) - k := by omega
        have e5 : (n - k - 2) + k = n - 2 := by omega
        have e6 : (n - k - 2) - 1 + k = (n - 2) - 1 := by omega
        simpa [unshiftMap, QuiverComplex.shift, ProjComplex.shift, S1Complex, linS1, e1, e2, e3, e4, e5, e6] using hh1 (n - k) u
      · intro n u
        have e1 : (n - k) + k = n := by omega
        have e2 : (n - k - 1) + k = n - 1 := by omega
        have e3 : (n - k) - 1 = (n - 1) - k := by omega
        have e4 : (n - k) + 1 = (n + 1) - k := by omega
        have e5 : (n - k - 2) + k = n - 2 := by omega
        have e6 : (n - k - 2) - 1 + k = (n - 2) - 1 := by omega
        simpa [unshiftMap, QuiverComplex.shift, ProjComplex.shift, S1Complex, linS1, e1, e2, e3, e4, e5, e6] using hh2 (n - k) u)
    (fun φ => by
      apply qMap_ext <;> (intro n u; dsimp only [shiftMap, unshiftMap]; rw [show (n - k) + k = n by omega]))
    (fun ψ => by
      apply qMap_ext <;> (intro n u; dsimp only [shiftMap, unshiftMap]; rw [show (n + k) - k = n by omega]))

private theorem projComplex_ext {C D : ProjComplex}
    (hp : C.proj = D.proj) (hd : C.d = D.d) : C = D := by
  cases C; cases D; simp only [ProjComplex.mk.injEq]; exact ⟨hp, hd⟩

private theorem quiverComplex_ext {Q1 Q2 : QuiverComplex}
    (hp : Q1.Fp = Q2.Fp) (h1 : Q1.F1 = Q2.F1) (h2 : Q1.F2 = Q2.F2)
    (hr1 : ∀ n u, Q1.r1.seq.f n u = Q2.r1.seq.f n u)
    (hr2 : ∀ n u, Q1.r2.seq.f n u = Q2.r2.seq.f n u) : Q1 = Q2 := by
  cases Q1; cases Q2
  dsimp only at hp h1 h2 hr1 hr2
  subst hp; subst h1; subst h2
  congr 1
  · exact ChainMap.ext hr1
  · exact ChainMap.ext hr2

private theorem quiverShift_add_eq (a b : Int) (Q : QuiverComplex) :
    (Q.shift a).shift b = Q.shift (a + b) := by
  apply quiverComplex_ext
  · apply projComplex_ext <;> (funext n u; dsimp only [QuiverComplex.shift, ProjComplex.shift]; rw [show (n + b) + a = n + (a + b) by omega])
  · apply projComplex_ext <;> (funext n u; dsimp only [QuiverComplex.shift, ProjComplex.shift]; rw [show (n + b) + a = n + (a + b) by omega])
  · apply projComplex_ext <;> (funext n u; dsimp only [QuiverComplex.shift, ProjComplex.shift]; rw [show (n + b) + a = n + (a + b) by omega])
  · intro n u; dsimp only [QuiverComplex.shift]; rw [show (n + b) + a = n + (a + b) by omega]
  · intro n u; dsimp only [QuiverComplex.shift]; rw [show (n + b) + a = n + (a + b) by omega]

private theorem quiverShift_zero_eq (Q : QuiverComplex) : Q.shift 0 = Q := by
  apply quiverComplex_ext
  · apply projComplex_ext <;> (funext n u; simp [QuiverComplex.shift, ProjComplex.shift])
  · apply projComplex_ext <;> (funext n u; simp [QuiverComplex.shift, ProjComplex.shift])
  · apply projComplex_ext <;> (funext n u; simp [QuiverComplex.shift, ProjComplex.shift])
  · intro n u; simp [QuiverComplex.shift]
  · intro n u; simp [QuiverComplex.shift]

private def CrossCat (Y : CrossClosed) : TStructureCat where
  Obj := { Q : QuiverComplex // SupportedOn Y Q }
  Hom A B := QuiverHomAb A.1 B.1
  shift k A := ⟨A.1.shift k, supportedOn_shift k A.2⟩
  shiftHomIso k A B := quiverShiftHomIso k A.1 B.1
  shiftAddIso a b A B :=
    abIso_of_eq (congrArg (QuiverHomAb A.1) (quiverShift_add_eq a b B.1))
  shiftZeroRight A B :=
    abIso_of_eq (congrArg (QuiverHomAb A.1) (quiverShift_zero_eq B.1))
  le0 A := crossLe0 A.1
  ge0 A := crossGe0 A.1
  le0_shift_add a b A := by
    change crossLe0 ((A.1.shift a).shift b) ↔ crossLe0 (A.1.shift (a + b))
    rw [quiverShift_add_eq a b A.1]
  ge0_shift_add a b A := by
    change crossGe0 ((A.1.shift a).shift b) ↔ crossGe0 (A.1.shift (a + b))
    rw [quiverShift_add_eq a b A.1]
  ortho A B hA hB := cross_ortho A.1 B.1 hA hB
  le0_mono A hA := by
    refine ⟨?_, ?_, ?_⟩
    · change SplitAcyclicAbove 0 (A.1.Fp.shift 1)
      rw [splitAbove_shift]; rcases hA.1 with ⟨s, hs⟩; exact ⟨s, fun n hn => hs n (by omega)⟩
    · change SplitAcyclicAbove (-1) (A.1.F1.shift 1)
      rw [splitAbove_shift]; rcases hA.2.1 with ⟨s, hs⟩; exact ⟨s, fun n hn => hs n (by omega)⟩
    · change SplitAcyclicAbove (-1) (A.1.F2.shift 1)
      rw [splitAbove_shift]; rcases hA.2.2 with ⟨s, hs⟩; exact ⟨s, fun n hn => hs n (by omega)⟩
  ge0_mono A hA := by
    refine ⟨?_, ?_, ?_⟩
    · have h := hA.1; rw [costalkP_shift_eq, splitBelow_shift] at h
      rcases h with ⟨s, hs⟩; exact ⟨s, fun n hn => hs n (by omega)⟩
    · have h := (splitBelow_shift (-1) 1 A.1.F1).mp hA.2.1
      rcases h with ⟨s, hs⟩; exact ⟨s, fun n hn => hs n (by omega)⟩
    · have h := (splitBelow_shift (-1) 1 A.1.F2).mp hA.2.2
      rcases h with ⟨s, hs⟩; exact ⟨s, fun n hn => hs n (by omega)⟩

/-! ### Part 4: Functors `push`, `pullStar`, `pullShriek`, Adjunctions & Base Change on `CrossSpace` -/

private def crossPullStarQ (Z : CrossClosed) (Q : QuiverComplex) : QuiverComplex :=
  match Z with
  | .empty => ZeroQuiver
  | .pt => ⟨Q.Fp, ZeroComplex, ZeroComplex, chainZero _ _, chainZero _ _⟩
  | .curve1 => ⟨Q.Fp, Q.F1, ZeroComplex, Q.r1, chainZero _ _⟩
  | .curve2 => ⟨Q.Fp, ZeroComplex, Q.F2, chainZero _ _, Q.r2⟩
  | .all => Q

private theorem supportedOn_pullStarQ (Z : CrossClosed) (Q : QuiverComplex) :
    SupportedOn Z (crossPullStarQ Z Q) := by
  cases Z <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> first | exact False.elim (h trivial) | exact isZeroComplex_zero

private theorem supportedOn_pullStarQ_inter (Y₁ Y₂ : CrossClosed) (A : QuiverComplex)
    (hA : SupportedOn Y₁ A) : SupportedOn (crossInter Y₁ Y₂) (crossPullStarQ Y₂ A) := by
  cases Y₁ <;> cases Y₂ <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    first
    | exact False.elim (h trivial)
    | exact isZeroComplex_zero
    | exact hA.1 (fun hc => hc)
    | exact hA.2.1 (fun hc => hc)
    | exact hA.2.2 (fun hc => hc)

private def quiverHom_pullStar_iso (Z : CrossClosed) (A B : QuiverComplex) (hB : SupportedOn Z B) :
    AbIso (QuiverHomAb A B) (QuiverHomAb (crossPullStarQ Z A) B) := by
  cases Z with
  | all => exact abIso_refl _
  | empty =>
    have hBp : IsZeroComplex B.Fp := hB.1 (fun h => h)
    have hB1 : IsZeroComplex B.F1 := hB.2.1 (fun h => h)
    have hB2 : IsZeroComplex B.F2 := hB.2.2 (fun h => h)
    refine mkQuiverHomIso (fun _ => qMapZero _ _) (fun _ => qMapZero _ _)
      (fun _ _ => (qMapZero_add _).symm)
      (fun _ => by apply qMap_ext <;> (intro _ _; funext i; simp [qMapNeg, qMapZero, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]))
      (fun _ _ => (qMapZero_add _).symm)
      (fun _ => by apply qMap_ext <;> (intro _ _; funext i; simp [qMapNeg, qMapZero, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]))
      (fun _ _ => qNull_zero _ _) (fun _ _ => qNull_zero _ _)
      (fun φ => by
        apply qMap_ext
        · intro n u; exact (lin_eq_zero_of_target_zero hBp φ.fp.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hB1 φ.f1.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hB2 φ.f2.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero (isZeroComplex_S1 hB1) φ.h1 n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero (isZeroComplex_S1 hB2) φ.h2 n u).symm)
      (fun ψ => by
        apply qMap_ext
        · intro n u; exact (lin_eq_zero_of_target_zero hBp ψ.fp.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hB1 ψ.f1.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hB2 ψ.f2.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero (isZeroComplex_S1 hB1) ψ.h1 n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero (isZeroComplex_S1 hB2) ψ.h2 n u).symm)
  | pt =>
    have hB1 : IsZeroComplex B.F1 := hB.2.1 (fun h => h)
    have hB2 : IsZeroComplex B.F2 := hB.2.2 (fun h => h)
    have hBS1 : IsZeroComplex (S1Complex B.F1) := isZeroComplex_S1 hB1
    have hBS2 : IsZeroComplex (S1Complex B.F2) := isZeroComplex_S1 hB2
    let toF (φ : QuiverMap A B) : QuiverMap (crossPullStarQ .pt A) B :=
      { fp := φ.fp, f1 := chainZero _ _, f2 := chainZero _ _,
        h1 := linZero _ _ _, h2 := linZero _ _ _,
        coh1 := fun n u => by
          simp [crossPullStarQ, lin_eq_zero_of_target_zero hBS1 B.r1.seq, chainS1, linS1, chainZero, linZero,
            vPack_zero, vSub_self, (S1Complex B.F1).d_zero, vZero_add]
        coh2 := fun n u => by
          simp [crossPullStarQ, lin_eq_zero_of_target_zero hBS2 B.r2.seq, chainS1, linS1, chainZero, linZero,
            vPack_zero, vSub_self, (S1Complex B.F2).d_zero, vZero_add] }
    let invF (ψ : QuiverMap (crossPullStarQ .pt A) B) : QuiverMap A B :=
      { fp := ψ.fp, f1 := chainZero _ _, f2 := chainZero _ _,
        h1 := linZero _ _ _, h2 := linZero _ _ _,
        coh1 := fun n u => by
          simp [lin_eq_zero_of_target_zero hBS1 B.r1.seq, chainS1, linS1, chainZero, linZero,
            vPack_zero, vSub_self, (S1Complex B.F1).d_zero, vZero_add]
        coh2 := fun n u => by
          simp [lin_eq_zero_of_target_zero hBS2 B.r2.seq, chainS1, linS1, chainZero, linZero,
            vPack_zero, vSub_self, (S1Complex B.F2).d_zero, vZero_add] }
    refine mkQuiverHomIso toF invF
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; funext i; simp [toF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; funext i; simp [toF, qMapAdd, linAdd, linZero, vAdd, vZero]
        · intro _ _; funext i; simp [toF, qMapAdd, linAdd, linZero, vAdd, vZero])
      (fun _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; funext i; simp [toF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; funext i; simp [toF, qMapNeg, linNeg, linZero, vNeg, vZero]
        · intro _ _; funext i; simp [toF, qMapNeg, linNeg, linZero, vNeg, vZero])
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; funext i; simp [invF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; funext i; simp [invF, qMapAdd, linAdd, linZero, vAdd, vZero]
        · intro _ _; funext i; simp [invF, qMapAdd, linAdd, linZero, vAdd, vZero])
      (fun _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; funext i; simp [invF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; funext i; simp [invF, qMapNeg, linNeg, linZero, vNeg, vZero]
        · intro _ _; funext i; simp [invF, qMapNeg, linNeg, linZero, vNeg, vZero])
      (fun φ ⟨sp, _, _, _, _, hp, _, _, _, _⟩ =>
        ⟨sp, linZero _ _ _, linZero _ _ _, linZero _ _ _, linZero _ _ _, hp,
         fun _ _ => by simp [toF, chainZero, linZero, B.F1.d_zero, vZero_add],
         fun _ _ => by simp [toF, chainZero, linZero, B.F2.d_zero, vZero_add],
         fun _ _ => by simp [toF, linZero, linS1, lin_eq_zero_of_target_zero hBS1 B.r1.seq, vPack_zero, (S1Complex B.F1).d_zero, vSub_self, vZero_add],
         fun _ _ => by simp [toF, linZero, linS1, lin_eq_zero_of_target_zero hBS2 B.r2.seq, vPack_zero, (S1Complex B.F2).d_zero, vSub_self, vZero_add]⟩)
      (fun ψ ⟨sp, _, _, _, _, hp, _, _, _, _⟩ =>
        ⟨sp, linZero _ _ _, linZero _ _ _, linZero _ _ _, linZero _ _ _, hp,
         fun _ _ => by simp [invF, chainZero, linZero, B.F1.d_zero, vZero_add],
         fun _ _ => by simp [invF, chainZero, linZero, B.F2.d_zero, vZero_add],
         fun _ _ => by simp [invF, linZero, linS1, lin_eq_zero_of_target_zero hBS1 B.r1.seq, vPack_zero, (S1Complex B.F1).d_zero, vSub_self, vZero_add],
         fun _ _ => by simp [invF, linZero, linS1, lin_eq_zero_of_target_zero hBS2 B.r2.seq, vPack_zero, (S1Complex B.F2).d_zero, vSub_self, vZero_add]⟩)
      (fun φ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hB1 φ.f1.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hB2 φ.f2.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hBS1 φ.h1 n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hBS2 φ.h2 n u).symm)
      (fun ψ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hB1 ψ.f1.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hB2 ψ.f2.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hBS1 ψ.h1 n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hBS2 ψ.h2 n u).symm)
  | curve1 =>
    have hB2 : IsZeroComplex B.F2 := hB.2.2 (fun h => h)
    have hBS2 : IsZeroComplex (S1Complex B.F2) := isZeroComplex_S1 hB2
    let toF (φ : QuiverMap A B) : QuiverMap (crossPullStarQ .curve1 A) B :=
      { fp := φ.fp, f1 := φ.f1, f2 := chainZero _ _, h1 := φ.h1, h2 := linZero _ _ _,
        coh1 := φ.coh1,
        coh2 := fun n u => by
          simp [crossPullStarQ, lin_eq_zero_of_target_zero hBS2 B.r2.seq, chainS1, linS1, chainZero, linZero,
            vPack_zero, vSub_self, (S1Complex B.F2).d_zero, vZero_add] }
    let invF (ψ : QuiverMap (crossPullStarQ .curve1 A) B) : QuiverMap A B :=
      { fp := ψ.fp, f1 := ψ.f1, f2 := chainZero _ _, h1 := ψ.h1, h2 := linZero _ _ _,
        coh1 := ψ.coh1,
        coh2 := fun n u => by
          simp [lin_eq_zero_of_target_zero hBS2 B.r2.seq, chainS1, linS1, chainZero, linZero,
            vPack_zero, vSub_self, (S1Complex B.F2).d_zero, vZero_add] }
    refine mkQuiverHomIso toF invF
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapAdd, linAdd, linZero, vAdd, vZero])
      (fun _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapNeg, linNeg, linZero, vNeg, vZero])
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapAdd, linAdd, linZero, vAdd, vZero])
      (fun _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapNeg, linNeg, linZero, vNeg, vZero])
      (fun φ ⟨sp, s1, _, t1, _, hp, h1, _, hh1, _⟩ =>
        ⟨sp, s1, linZero _ _ _, t1, linZero _ _ _, hp, h1,
         fun _ _ => by simp [toF, chainZero, linZero, B.F2.d_zero, vZero_add], hh1,
         fun _ _ => by simp [toF, linZero, linS1, lin_eq_zero_of_target_zero hBS2 B.r2.seq, vPack_zero, (S1Complex B.F2).d_zero, vSub_self, vZero_add]⟩)
      (fun ψ ⟨sp, s1, _, t1, _, hp, h1, _, hh1, _⟩ =>
        ⟨sp, s1, linZero _ _ _, t1, linZero _ _ _, hp, h1,
         fun _ _ => by simp [invF, chainZero, linZero, B.F2.d_zero, vZero_add], hh1,
         fun _ _ => by simp [invF, linZero, linS1, lin_eq_zero_of_target_zero hBS2 B.r2.seq, vPack_zero, (S1Complex B.F2).d_zero, vSub_self, vZero_add]⟩)
      (fun φ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hB2 φ.f2.seq n u).symm
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hBS2 φ.h2 n u).symm)
      (fun ψ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hB2 ψ.f2.seq n u).symm
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hBS2 ψ.h2 n u).symm)
  | curve2 =>
    have hB1 : IsZeroComplex B.F1 := hB.2.1 (fun h => h)
    have hBS1 : IsZeroComplex (S1Complex B.F1) := isZeroComplex_S1 hB1
    let toF (φ : QuiverMap A B) : QuiverMap (crossPullStarQ .curve2 A) B :=
      { fp := φ.fp, f1 := chainZero _ _, f2 := φ.f2, h1 := linZero _ _ _, h2 := φ.h2,
        coh1 := fun n u => by
          simp [crossPullStarQ, lin_eq_zero_of_target_zero hBS1 B.r1.seq, chainS1, linS1, chainZero, linZero,
            vPack_zero, vSub_self, (S1Complex B.F1).d_zero, vZero_add]
        coh2 := φ.coh2 }
    let invF (ψ : QuiverMap (crossPullStarQ .curve2 A) B) : QuiverMap A B :=
      { fp := ψ.fp, f1 := chainZero _ _, f2 := ψ.f2, h1 := linZero _ _ _, h2 := ψ.h2,
        coh1 := fun n u => by
          simp [lin_eq_zero_of_target_zero hBS1 B.r1.seq, chainS1, linS1, chainZero, linZero,
            vPack_zero, vSub_self, (S1Complex B.F1).d_zero, vZero_add]
        coh2 := ψ.coh2 }
    refine mkQuiverHomIso toF invF
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapAdd, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl)
      (fun _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapNeg, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl)
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapAdd, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl)
      (fun _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapNeg, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl)
      (fun φ ⟨sp, _, s2, _, t2, hp, _, h2, _, hh2⟩ =>
        ⟨sp, linZero _ _ _, s2, linZero _ _ _, t2, hp,
         fun _ _ => by simp [toF, chainZero, linZero, B.F1.d_zero, vZero_add], h2,
         fun _ _ => by simp [toF, linZero, linS1, lin_eq_zero_of_target_zero hBS1 B.r1.seq, vPack_zero, (S1Complex B.F1).d_zero, vSub_self, vZero_add], hh2⟩)
      (fun ψ ⟨sp, _, s2, _, t2, hp, _, h2, _, hh2⟩ =>
        ⟨sp, linZero _ _ _, s2, linZero _ _ _, t2, hp,
         fun _ _ => by simp [invF, chainZero, linZero, B.F1.d_zero, vZero_add], h2,
         fun _ _ => by simp [invF, linZero, linS1, lin_eq_zero_of_target_zero hBS1 B.r1.seq, vPack_zero, (S1Complex B.F1).d_zero, vSub_self, vZero_add], hh2⟩)
      (fun φ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hB1 φ.f1.seq n u).symm
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hBS1 φ.h1 n u).symm
        · intro _ _; rfl)
      (fun ψ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hB1 ψ.f1.seq n u).symm
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hBS1 ψ.h1 n u).symm
        · intro _ _; rfl)

private def cocone1CompProjL {A B C : ProjComplex} (r : ChainMap A B) (g : ChainMap A C) :
    ChainMap (Cocone1 r) C where
  seq :=
    { f := fun n u => g.seq.f n (vUnpackL u)
      map_zero := fun n => g.seq.map_zero n
      map_add := fun n u v => g.seq.map_add n (vUnpackL u) (vUnpackL v)
      map_neg := fun n u => g.seq.map_neg n (vUnpackL u)
      proj_in := fun n u => by simp [Cocone1, vUnpackL_pack, g.seq.proj_in]
      proj_out := fun n u => g.seq.proj_out n (vUnpackL u) }
  comm n u := by simp [Cocone1, vUnpackL_pack, g.comm]

private def crossPullShriekQ (Z : CrossClosed) (Q : QuiverComplex) : QuiverComplex :=
  match Z with
  | .empty => ZeroQuiver
  | .pt => ⟨Cocone2 Q.r1 Q.r2, ZeroComplex, ZeroComplex, chainZero _ _, chainZero _ _⟩
  | .curve1 => ⟨Cocone1 Q.r2, Q.F1, ZeroComplex, cocone1CompProjL Q.r2 Q.r1, chainZero _ _⟩
  | .curve2 => ⟨Cocone1 Q.r1, ZeroComplex, Q.F2, chainZero _ _, cocone1CompProjL Q.r1 Q.r2⟩
  | .all => Q

private theorem supportedOn_pullShriekQ (Z : CrossClosed) (Q : QuiverComplex) :
    SupportedOn Z (crossPullShriekQ Z Q) := by
  cases Z <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> first | exact False.elim (h trivial) | exact isZeroComplex_zero

private theorem pullShriekQ_shift_eq (Z : CrossClosed) (k : Int) (Q : QuiverComplex) :
    (crossPullShriekQ Z Q).shift k = crossPullShriekQ Z (Q.shift k) := by
  have hZ : ZeroComplex.shift k = ZeroComplex := by
    apply projComplex_ext <;> (funext _ _; rfl)
  cases Z with
  | all => rfl
  | empty =>
    apply quiverComplex_ext hZ hZ hZ <;> (intro _ _; rfl)
  | pt =>
    apply quiverComplex_ext (costalkP_shift_eq k Q).symm hZ hZ <;> (intro _ _; rfl)
  | curve1 =>
    have hc : (Cocone1 Q.r2).shift k = Cocone1 (Q.shift k).r2 := by
      apply projComplex_ext
      · funext n u
        have e1 : (n - 1) + k = (n + k) - 1 := by omega
        have e2 : (n - 1) - 1 + k = (n + k) - 1 - 1 := by omega
        simp [Cocone1, QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2]
      · funext n u
        have e1 : (n - 1) + k = (n + k) - 1 := by omega
        have e2 : (n - 1) - 1 + k = (n + k) - 1 - 1 := by omega
        simp [Cocone1, QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2]
    apply quiverComplex_ext
    · exact hc
    · rfl
    · exact hZ
    · intro _ _; rfl
    · intro _ _; rfl
  | curve2 =>
    have hc : (Cocone1 Q.r1).shift k = Cocone1 (Q.shift k).r1 := by
      apply projComplex_ext
      · funext n u
        have e1 : (n - 1) + k = (n + k) - 1 := by omega
        have e2 : (n - 1) - 1 + k = (n + k) - 1 - 1 := by omega
        simp [Cocone1, QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2]
      · funext n u
        have e1 : (n - 1) + k = (n + k) - 1 := by omega
        have e2 : (n - 1) - 1 + k = (n + k) - 1 - 1 := by omega
        simp [Cocone1, QuiverComplex.shift, ProjComplex.shift, S1Complex, e1, e2]
    apply quiverComplex_ext
    · exact hc
    · exact hZ
    · rfl
    · intro _ _; rfl
    · intro _ _; rfl

private def quiverHom_pullShriek_iso (Z : CrossClosed) (A B : QuiverComplex) (hA : SupportedOn Z A) :
    AbIso (QuiverHomAb A B) (QuiverHomAb A (crossPullShriekQ Z B)) := by
  cases Z with
  | all => exact abIso_refl _
  | empty =>
    have hAp : IsZeroComplex A.Fp := hA.1 (fun h => h)
    have hA1 : IsZeroComplex A.F1 := hA.2.1 (fun h => h)
    have hA2 : IsZeroComplex A.F2 := hA.2.2 (fun h => h)
    refine mkQuiverHomIso (fun _ => qMapZero _ _) (fun _ => qMapZero _ _)
      (fun _ _ => (qMapZero_add _).symm)
      (fun _ => by apply qMap_ext <;> (intro _ _; funext i; simp [qMapNeg, qMapZero, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]))
      (fun _ _ => (qMapZero_add _).symm)
      (fun _ => by apply qMap_ext <;> (intro _ _; funext i; simp [qMapNeg, qMapZero, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]))
      (fun _ _ => qNull_zero _ _) (fun _ _ => qNull_zero _ _)
      (fun φ => by
        apply qMap_ext
        · intro n u; exact (lin_eq_zero_of_source_zero hAp φ.fp.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_source_zero hA1 φ.f1.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_source_zero hA2 φ.f2.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_source_zero hAp φ.h1 n u).symm
        · intro n u; exact (lin_eq_zero_of_source_zero hAp φ.h2 n u).symm)
      (fun ψ => by
        apply qMap_ext
        · intro n u; exact (lin_eq_zero_of_source_zero hAp ψ.fp.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_source_zero hA1 ψ.f1.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_source_zero hA2 ψ.f2.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_source_zero hAp ψ.h1 n u).symm
        · intro n u; exact (lin_eq_zero_of_source_zero hAp ψ.h2 n u).symm)
  | pt =>
    have hA1 : IsZeroComplex A.F1 := hA.2.1 (fun h => h)
    have hA2 : IsZeroComplex A.F2 := hA.2.2 (fun h => h)
    have hAS1 : IsZeroComplex (S1Complex A.F1) := isZeroComplex_S1 hA1
    have hAS2 : IsZeroComplex (S1Complex A.F2) := isZeroComplex_S1 hA2
    have hZ1 : IsZeroComplex (S1Complex ZeroComplex) := isZeroComplex_S1 isZeroComplex_zero
    let toF (φ : QuiverMap A B) : QuiverMap A (crossPullShriekQ .pt B) :=
      { fp :=
          { seq :=
              { f := fun n u => vPack (φ.fp.seq.f n u) (vPack (φ.h1.f n u) (φ.h2.f n u))
                map_zero := fun n => by simp [φ.fp.seq.map_zero, φ.h1.map_zero, φ.h2.map_zero, vPack_zero]
                map_add := fun n u v => by simp [φ.fp.seq.map_add, φ.h1.map_add, φ.h2.map_add, vPack_add]
                map_neg := fun n u => by simp [φ.fp.seq.map_neg, φ.h1.map_neg, φ.h2.map_neg, vPack_neg]
                proj_in := fun n u => by simp [φ.fp.seq.proj_in, φ.h1.proj_in, φ.h2.proj_in]
                proj_out := fun n u => by
                  have ep : n + 0 = n := by omega
                  have em : n + -1 = n - 1 := by omega
                  have hp := φ.fp.seq.proj_out n u; rw [ep] at hp
                  have h1p := φ.h1.proj_out n u; rw [em] at h1p
                  have h2p := φ.h2.proj_out n u; rw [em] at h2p
                  simp [crossPullShriekQ, Cocone2, vUnpackL_pack, vUnpackR_pack, ep, hp, h1p, h2p] }
            comm := fun n u => by
              simp only [crossPullShriekQ, Cocone2, vUnpackL_pack, vUnpackR_pack]
              congr 1
              · exact φ.fp.comm n u
              · congr 1
                · have hc := φ.coh1 n u
                  have hz : (chainS1 φ.f1).seq.f n (A.r1.seq.f n u) = vZero := by
                    rw [lin_eq_zero_of_target_zero hAS1 A.r1.seq, (chainS1 φ.f1).seq.map_zero]
                  rw [hz] at hc
                  funext i; have hi := congrFun hc i; simp only [vSub, vAdd, vZero] at hi ⊢; omega
                · have hc := φ.coh2 n u
                  have hz : (chainS1 φ.f2).seq.f n (A.r2.seq.f n u) = vZero := by
                    rw [lin_eq_zero_of_target_zero hAS2 A.r2.seq, (chainS1 φ.f2).seq.map_zero]
                  rw [hz] at hc
                  funext i; have hi := congrFun hc i; simp only [vSub, vAdd, vZero] at hi ⊢; omega }
        f1 := chainZero _ _, f2 := chainZero _ _, h1 := linZero _ _ _, h2 := linZero _ _ _,
        coh1 := fun _ _ => by simp [crossPullShriekQ, chainZero, linZero, chainS1, linS1, vPack_zero, vSub_self, (S1Complex ZeroComplex).d_zero, vZero_add]
        coh2 := fun _ _ => by simp [crossPullShriekQ, chainZero, linZero, chainS1, linS1, vPack_zero, vSub_self, (S1Complex ZeroComplex).d_zero, vZero_add] }
    let invF (ψ : QuiverMap A (crossPullShriekQ .pt B)) : QuiverMap A B :=
      { fp :=
          { seq :=
              { f := fun n u => vUnpackL (ψ.fp.seq.f n u)
                map_zero := fun n => by rw [ψ.fp.seq.map_zero]; rfl
                map_add := fun n u v => by rw [ψ.fp.seq.map_add]; rfl
                map_neg := fun n u => by rw [ψ.fp.seq.map_neg]; rfl
                proj_in := fun n u => by rw [ψ.fp.seq.proj_in]
                proj_out := fun n u => by
                  have h := congrArg vUnpackL (ψ.fp.seq.proj_out n u)
                  simpa [crossPullShriekQ, Cocone2, vUnpackL_pack] using h }
            comm := fun n u => by
              have h := congrArg vUnpackL (ψ.fp.comm n u)
              simpa [crossPullShriekQ, Cocone2, vUnpackL_pack] using h }
        f1 := chainZero _ _, f2 := chainZero _ _,
        h1 :=
          { f := fun n u => vUnpackL (vUnpackR (ψ.fp.seq.f n u))
            map_zero := fun n => by rw [ψ.fp.seq.map_zero]; rfl
            map_add := fun n u v => by rw [ψ.fp.seq.map_add]; rfl
            map_neg := fun n u => by rw [ψ.fp.seq.map_neg]; rfl
            proj_in := fun n u => by rw [ψ.fp.seq.proj_in]
            proj_out := fun n u => by
              have h := congrArg (fun v => vUnpackL (vUnpackR v)) (ψ.fp.seq.proj_out n u)
              have e : n - 1 = n + -1 := by omega
              simpa [crossPullShriekQ, Cocone2, vUnpackL_pack, vUnpackR_pack, e] using h }
        h2 :=
          { f := fun n u => vUnpackR (vUnpackR (ψ.fp.seq.f n u))
            map_zero := fun n => by rw [ψ.fp.seq.map_zero]; rfl
            map_add := fun n u v => by rw [ψ.fp.seq.map_add]; rfl
            map_neg := fun n u => by rw [ψ.fp.seq.map_neg]; rfl
            proj_in := fun n u => by rw [ψ.fp.seq.proj_in]
            proj_out := fun n u => by
              have h := congrArg (fun v => vUnpackR (vUnpackR v)) (ψ.fp.seq.proj_out n u)
              have e : n - 1 = n + -1 := by omega
              simpa [crossPullShriekQ, Cocone2, vUnpackL_pack, vUnpackR_pack, e] using h }
        coh1 := fun n u => by
          have h := congrArg (fun v => vUnpackL (vUnpackR v)) (ψ.fp.comm n u)
          simp only [crossPullShriekQ, Cocone2, vUnpackL_pack, vUnpackR_pack] at h
          have hz : (chainS1 (chainZero A.F1 B.F1)).seq.f n (A.r1.seq.f n u) = vZero := by
            simp [chainS1, linS1, chainZero, linZero, vPack_zero]
          rw [hz]
          funext i; have hi := congrFun h i; simp only [vSub, vAdd, vZero] at hi ⊢; omega
        coh2 := fun n u => by
          have h := congrArg (fun v => vUnpackR (vUnpackR v)) (ψ.fp.comm n u)
          simp only [crossPullShriekQ, Cocone2, vUnpackR_pack] at h
          have hz : (chainS1 (chainZero A.F2 B.F2)).seq.f n (A.r2.seq.f n u) = vZero := by
            simp [chainS1, linS1, chainZero, linZero, vPack_zero]
          rw [hz]
          funext i; have hi := congrFun h i; simp only [vSub, vAdd, vZero] at hi ⊢; omega }
    refine mkQuiverHomIso toF invF
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; simp [toF, qMapAdd, chainAdd, linAdd, vPack_add]
        · intro _ _; funext i; simp [toF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; funext i; simp [toF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; funext i; simp [toF, qMapAdd, linAdd, linZero, vAdd, vZero]
        · intro _ _; funext i; simp [toF, qMapAdd, linAdd, linZero, vAdd, vZero])
      (fun _ => by
        apply qMap_ext
        · intro _ _; simp [toF, qMapNeg, chainNeg, linNeg, vPack_neg]
        · intro _ _; funext i; simp [toF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; funext i; simp [toF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; funext i; simp [toF, qMapNeg, linNeg, linZero, vNeg, vZero]
        · intro _ _; funext i; simp [toF, qMapNeg, linNeg, linZero, vNeg, vZero])
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; funext i; simp [invF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl
        · intro _ _; rfl)
      (fun _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; funext i; simp [invF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl
        · intro _ _; rfl)
      (by
        intro φ ⟨sp, s1, s2, t1, t2, hp, _, _, hh1, hh2⟩
        refine ⟨
          { f := fun n u => vPack (sp.f n u) (vPack (t1.f n u) (t2.f n u))
            map_zero := fun n => by simp [sp.map_zero, t1.map_zero, t2.map_zero, vPack_zero]
            map_add := fun n u v => by simp [sp.map_add, t1.map_add, t2.map_add, vPack_add]
            map_neg := fun n u => by simp [sp.map_neg, t1.map_neg, t2.map_neg, vPack_neg]
            proj_in := fun n u => by simp [sp.proj_in, t1.proj_in, t2.proj_in]
            proj_out := fun n u => by
              have e : n + -1 - 1 = n + -2 := by omega
              simp [crossPullShriekQ, Cocone2, vUnpackL_pack, vUnpackR_pack, sp.proj_out, e, t1.proj_out, t2.proj_out] },
          linZero _ _ _, linZero _ _ _, linZero _ _ _, linZero _ _ _,
          ?_, fun _ _ => by simp [toF, crossPullShriekQ, chainZero, linZero, ZeroComplex, vZero_add],
          fun _ _ => by simp [toF, crossPullShriekQ, chainZero, linZero, ZeroComplex, vZero_add],
          fun _ _ => by simp [toF, crossPullShriekQ, chainZero, linZero, linS1, S1Complex, ZeroComplex, vPack_zero, vSub_self, vZero_add],
          fun _ _ => by simp [toF, crossPullShriekQ, chainZero, linZero, linS1, S1Complex, ZeroComplex, vPack_zero, vSub_self, vZero_add]⟩
        intro n u
        have e : (n - 1) - 1 = n - 2 := by omega
        simp only [toF, crossPullShriekQ, Cocone2, vUnpackL_pack, vUnpackR_pack, e, ← vPack_add]
        congr 1
        · exact hp n u
        · congr 1
          · have h := hh1 n u
            have hz : (linS1 s1).f n (A.r1.seq.f n u) = vZero := by
              rw [lin_eq_zero_of_target_zero hAS1 A.r1.seq, (linS1 s1).map_zero]
            rw [hz] at h
            funext i; have hi := congrFun h i; simp only [vAdd, vSub, vZero] at hi ⊢; omega
          · have h := hh2 n u
            have hz : (linS1 s2).f n (A.r2.seq.f n u) = vZero := by
              rw [lin_eq_zero_of_target_zero hAS2 A.r2.seq, (linS1 s2).map_zero]
            rw [hz] at h
            funext i; have hi := congrFun h i; simp only [vAdd, vSub, vZero] at hi ⊢; omega)
      (by
        intro ψ ⟨sp, _, _, _, _, hp, _, _, _, _⟩
        refine ⟨
          { f := fun n u => vUnpackL (sp.f n u)
            map_zero := fun n => by rw [sp.map_zero]; rfl
            map_add := fun n u v => by rw [sp.map_add]; rfl
            map_neg := fun n u => by rw [sp.map_neg]; rfl
            proj_in := fun n u => by rw [sp.proj_in]
            proj_out := fun n u => by
              have h := congrArg vUnpackL (sp.proj_out n u)
              simpa [crossPullShriekQ, Cocone2, vUnpackL_pack] using h },
          linZero _ _ _, linZero _ _ _,
          { f := fun n u => vUnpackL (vUnpackR (sp.f n u))
            map_zero := fun n => by rw [sp.map_zero]; rfl
            map_add := fun n u v => by rw [sp.map_add]; rfl
            map_neg := fun n u => by rw [sp.map_neg]; rfl
            proj_in := fun n u => by rw [sp.proj_in]
            proj_out := fun n u => by
              have h := congrArg (fun v => vUnpackL (vUnpackR v)) (sp.proj_out n u)
              have e : n + -1 - 1 = n + -2 := by omega
              simpa [crossPullShriekQ, Cocone2, vUnpackL_pack, vUnpackR_pack, e] using h },
          { f := fun n u => vUnpackR (vUnpackR (sp.f n u))
            map_zero := fun n => by rw [sp.map_zero]; rfl
            map_add := fun n u v => by rw [sp.map_add]; rfl
            map_neg := fun n u => by rw [sp.map_neg]; rfl
            proj_in := fun n u => by rw [sp.proj_in]
            proj_out := fun n u => by
              have h := congrArg (fun v => vUnpackR (vUnpackR v)) (sp.proj_out n u)
              have e : n + -1 - 1 = n + -2 := by omega
              simpa [crossPullShriekQ, Cocone2, vUnpackL_pack, vUnpackR_pack, e] using h },
          ?_, fun _ _ => by simp [invF, chainZero, linZero, B.F1.d_zero, vZero_add],
          fun _ _ => by simp [invF, chainZero, linZero, B.F2.d_zero, vZero_add], ?_, ?_⟩
        · intro n u
          have h := congrArg vUnpackL (hp n u)
          simpa [invF, crossPullShriekQ, Cocone2, vUnpackL_add, vUnpackL_pack] using h
        · intro n u
          have h := congrArg (fun v => vUnpackL (vUnpackR v)) (hp n u)
          have e : (n - 1) - 1 = n - 2 := by omega
          simp only [crossPullShriekQ, Cocone2, vUnpackR_add, vUnpackL_add, vUnpackL_pack, vUnpackR_pack, e] at h
          have hz : (linS1 (linZero A.F1 B.F1 (-1))).f n (A.r1.seq.f n u) = vZero := by
            simp [linS1, linZero, vPack_zero]
          simp only [invF, hz]
          funext i; have hi := congrFun h i; simp only [vAdd, vSub, vZero] at hi ⊢; omega
        · intro n u
          have h := congrArg (fun v => vUnpackR (vUnpackR v)) (hp n u)
          have e : (n - 1) - 1 = n - 2 := by omega
          simp only [crossPullShriekQ, Cocone2, vUnpackR_add, vUnpackR_pack, e] at h
          have hz : (linS1 (linZero A.F2 B.F2 (-1))).f n (A.r2.seq.f n u) = vZero := by
            simp [linS1, linZero, vPack_zero]
          simp only [invF, hz]
          funext i; have hi := congrFun h i; simp only [vAdd, vSub, vZero] at hi ⊢; omega)
      (fun φ => by
        apply qMap_ext
        · intro n u; simp [toF, invF, vUnpackL_pack]
        · intro n u; exact (lin_eq_zero_of_source_zero hA1 φ.f1.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_source_zero hA2 φ.f2.seq n u).symm
        · intro n u; simp [toF, invF, vUnpackL_pack, vUnpackR_pack]
        · intro n u; simp [toF, invF, vUnpackR_pack])
      (fun ψ => by
        apply qMap_ext
        · intro n u
          have hp := ψ.fp.seq.proj_out n u
          have ep : n + 0 = n := by omega
          rw [ep] at hp
          have hL := congrArg vUnpackL hp
          have hRL := congrArg (fun v => vUnpackL (vUnpackR v)) hp
          have hRR := congrArg (fun v => vUnpackR (vUnpackR v)) hp
          simp only [crossPullShriekQ, Cocone2, vUnpackL_pack, vUnpackR_pack] at hL hRL hRR
          simp only [toF, invF]
          have hEq : vPack (vUnpackL (ψ.fp.seq.f n u))
              (vPack (vUnpackL (vUnpackR (ψ.fp.seq.f n u))) (vUnpackR (vUnpackR (ψ.fp.seq.f n u)))) =
              (crossPullShriekQ .pt B).Fp.proj n (ψ.fp.seq.f n u) := by
            simp only [crossPullShriekQ, Cocone2, hL, hRL, hRR]
          rw [hEq, hp]
        · intro n u; exact (lin_eq_zero_of_target_zero isZeroComplex_zero ψ.f1.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero isZeroComplex_zero ψ.f2.seq n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hZ1 ψ.h1 n u).symm
        · intro n u; exact (lin_eq_zero_of_target_zero hZ1 ψ.h2 n u).symm)
  | curve1 =>
    have hA2 : IsZeroComplex A.F2 := hA.2.2 (fun h => h)
    have hAS2 : IsZeroComplex (S1Complex A.F2) := isZeroComplex_S1 hA2
    have hZ1 : IsZeroComplex (S1Complex ZeroComplex) := isZeroComplex_S1 isZeroComplex_zero
    let toF (φ : QuiverMap A B) : QuiverMap A (crossPullShriekQ .curve1 B) :=
      { fp :=
          { seq :=
              { f := fun n u => vPack (φ.fp.seq.f n u) (φ.h2.f n u)
                map_zero := fun n => by simp [φ.fp.seq.map_zero, φ.h2.map_zero, vPack_zero]
                map_add := fun n u v => by simp [φ.fp.seq.map_add, φ.h2.map_add, vPack_add]
                map_neg := fun n u => by simp [φ.fp.seq.map_neg, φ.h2.map_neg, vPack_neg]
                proj_in := fun n u => by simp [φ.fp.seq.proj_in, φ.h2.proj_in]
                proj_out := fun n u => by
                  have ep : n + 0 = n := by omega
                  have em : n + -1 = n - 1 := by omega
                  have hp := φ.fp.seq.proj_out n u; rw [ep] at hp
                  have h2p := φ.h2.proj_out n u; rw [em] at h2p
                  simp [crossPullShriekQ, Cocone1, vUnpackL_pack, vUnpackR_pack, ep, hp, h2p] }
            comm := fun n u => by
              simp only [crossPullShriekQ, Cocone1, vUnpackL_pack, vUnpackR_pack]
              congr 1
              · exact φ.fp.comm n u
              · have hc := φ.coh2 n u
                have hz : (chainS1 φ.f2).seq.f n (A.r2.seq.f n u) = vZero := by
                  rw [lin_eq_zero_of_target_zero hAS2 A.r2.seq, (chainS1 φ.f2).seq.map_zero]
                rw [hz] at hc
                funext i; have hi := congrFun hc i; simp only [vSub, vAdd, vZero] at hi ⊢; omega }
        f1 := φ.f1, f2 := chainZero _ _, h1 := φ.h1, h2 := linZero _ _ _,
        coh1 := fun n u => by simpa [crossPullShriekQ, cocone1CompProjL, vUnpackL_pack] using φ.coh1 n u
        coh2 := fun _ _ => by simp [crossPullShriekQ, chainZero, linZero, chainS1, linS1, vPack_zero, vSub_self, (S1Complex ZeroComplex).d_zero, vZero_add] }
    let invF (ψ : QuiverMap A (crossPullShriekQ .curve1 B)) : QuiverMap A B :=
      { fp :=
          { seq :=
              { f := fun n u => vUnpackL (ψ.fp.seq.f n u)
                map_zero := fun n => by rw [ψ.fp.seq.map_zero]; rfl
                map_add := fun n u v => by rw [ψ.fp.seq.map_add]; rfl
                map_neg := fun n u => by rw [ψ.fp.seq.map_neg]; rfl
                proj_in := fun n u => by rw [ψ.fp.seq.proj_in]
                proj_out := fun n u => by
                  have h := congrArg vUnpackL (ψ.fp.seq.proj_out n u)
                  simpa [crossPullShriekQ, Cocone1, vUnpackL_pack] using h }
            comm := fun n u => by
              have h := congrArg vUnpackL (ψ.fp.comm n u)
              simpa [crossPullShriekQ, Cocone1, vUnpackL_pack] using h }
        f1 := ψ.f1, f2 := chainZero _ _, h1 := ψ.h1,
        h2 :=
          { f := fun n u => vUnpackR (ψ.fp.seq.f n u)
            map_zero := fun n => by rw [ψ.fp.seq.map_zero]; rfl
            map_add := fun n u v => by rw [ψ.fp.seq.map_add]; rfl
            map_neg := fun n u => by rw [ψ.fp.seq.map_neg]; rfl
            proj_in := fun n u => by rw [ψ.fp.seq.proj_in]
            proj_out := fun n u => by
              have h := congrArg vUnpackR (ψ.fp.seq.proj_out n u)
              have e : n - 1 = n + -1 := by omega
              simpa [crossPullShriekQ, Cocone1, vUnpackR_pack, e] using h }
        coh1 := fun n u => by simpa [crossPullShriekQ, cocone1CompProjL] using ψ.coh1 n u
        coh2 := fun n u => by
          have h := congrArg vUnpackR (ψ.fp.comm n u)
          simp only [crossPullShriekQ, Cocone1, vUnpackR_pack] at h
          have hz : (chainS1 (chainZero A.F2 B.F2)).seq.f n (A.r2.seq.f n u) = vZero := by
            simp [chainS1, linS1, chainZero, linZero, vPack_zero]
          rw [hz]
          funext i; have hi := congrFun h i; simp only [vSub, vAdd, vZero] at hi ⊢; omega }
    refine mkQuiverHomIso toF invF
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; simp [toF, qMapAdd, chainAdd, linAdd, vPack_add]
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapAdd, linAdd, linZero, vAdd, vZero])
      (fun _ => by
        apply qMap_ext
        · intro _ _; simp [toF, qMapNeg, chainNeg, linNeg, vPack_neg]
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapNeg, linNeg, linZero, vNeg, vZero])
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl
        · intro _ _; rfl)
      (fun _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl
        · intro _ _; rfl)
      (by
        intro φ ⟨sp, s1, s2, t1, t2, hp, h1, _, hh1, hh2⟩
        refine ⟨
          { f := fun n u => vPack (sp.f n u) (t2.f n u)
            map_zero := fun n => by simp [sp.map_zero, t2.map_zero, vPack_zero]
            map_add := fun n u v => by simp [sp.map_add, t2.map_add, vPack_add]
            map_neg := fun n u => by simp [sp.map_neg, t2.map_neg, vPack_neg]
            proj_in := fun n u => by simp [sp.proj_in, t2.proj_in]
            proj_out := fun n u => by
              have e : n + -1 - 1 = n + -2 := by omega
              simp [crossPullShriekQ, Cocone1, vUnpackL_pack, vUnpackR_pack, sp.proj_out, e, t2.proj_out] },
          s1, linZero _ _ _, t1, linZero _ _ _,
          ?_, h1, fun _ _ => by simp [toF, crossPullShriekQ, chainZero, linZero, ZeroComplex, vZero_add],
          fun n u => by simpa [toF, crossPullShriekQ, cocone1CompProjL, vUnpackL_pack] using hh1 n u,
          fun _ _ => by simp [toF, crossPullShriekQ, chainZero, linZero, linS1, S1Complex, ZeroComplex, vPack_zero, vSub_self, vZero_add]⟩
        intro n u
        have e : (n - 1) - 1 = n - 2 := by omega
        simp only [toF, crossPullShriekQ, Cocone1, vUnpackL_pack, vUnpackR_pack, e, ← vPack_add]
        congr 1
        · exact hp n u
        · have h := hh2 n u
          have hz : (linS1 s2).f n (A.r2.seq.f n u) = vZero := by
            rw [lin_eq_zero_of_target_zero hAS2 A.r2.seq, (linS1 s2).map_zero]
          rw [hz] at h
          funext i; have hi := congrFun h i; simp only [vAdd, vSub, vZero] at hi ⊢; omega)
      (by
        intro ψ ⟨sp, s1, _, t1, _, hp, h1, _, hh1, _⟩
        refine ⟨
          { f := fun n u => vUnpackL (sp.f n u)
            map_zero := fun n => by rw [sp.map_zero]; rfl
            map_add := fun n u v => by rw [sp.map_add]; rfl
            map_neg := fun n u => by rw [sp.map_neg]; rfl
            proj_in := fun n u => by rw [sp.proj_in]
            proj_out := fun n u => by
              have h := congrArg vUnpackL (sp.proj_out n u)
              simpa [crossPullShriekQ, Cocone1, vUnpackL_pack] using h },
          s1, linZero _ _ _, t1,
          { f := fun n u => vUnpackR (sp.f n u)
            map_zero := fun n => by rw [sp.map_zero]; rfl
            map_add := fun n u v => by rw [sp.map_add]; rfl
            map_neg := fun n u => by rw [sp.map_neg]; rfl
            proj_in := fun n u => by rw [sp.proj_in]
            proj_out := fun n u => by
              have h := congrArg vUnpackR (sp.proj_out n u)
              have e : n + -1 - 1 = n + -2 := by omega
              simpa [crossPullShriekQ, Cocone1, vUnpackR_pack, e] using h },
          ?_, h1, fun _ _ => by simp [invF, chainZero, linZero, B.F2.d_zero, vZero_add],
          fun n u => by simpa [invF, crossPullShriekQ, cocone1CompProjL] using hh1 n u, ?_⟩
        · intro n u
          have h := congrArg vUnpackL (hp n u)
          simpa [invF, crossPullShriekQ, Cocone1, vUnpackL_add, vUnpackL_pack] using h
        · intro n u
          have h := congrArg vUnpackR (hp n u)
          have e : (n - 1) - 1 = n - 2 := by omega
          simp only [crossPullShriekQ, Cocone1, vUnpackR_add, vUnpackR_pack, e] at h
          have hz : (linS1 (linZero A.F2 B.F2 (-1))).f n (A.r2.seq.f n u) = vZero := by
            simp [linS1, linZero, vPack_zero]
          simp only [invF, hz]
          funext i; have hi := congrFun h i; simp only [vAdd, vSub, vZero] at hi ⊢; omega)
      (fun φ => by
        apply qMap_ext
        · intro n u; simp [toF, invF, vUnpackL_pack]
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_source_zero hA2 φ.f2.seq n u).symm
        · intro _ _; rfl
        · intro n u; simp [toF, invF, vUnpackR_pack])
      (fun ψ => by
        apply qMap_ext
        · intro n u
          have hp := ψ.fp.seq.proj_out n u
          have ep : n + 0 = n := by omega
          rw [ep] at hp
          have hL := congrArg vUnpackL hp
          have hR := congrArg vUnpackR hp
          simp only [crossPullShriekQ, Cocone1, vUnpackL_pack, vUnpackR_pack] at hL hR
          simp only [toF, invF]
          have hEq : vPack (vUnpackL (ψ.fp.seq.f n u)) (vUnpackR (ψ.fp.seq.f n u)) =
              (crossPullShriekQ .curve1 B).Fp.proj n (ψ.fp.seq.f n u) := by
            simp only [crossPullShriekQ, Cocone1, hL, hR]
          rw [hEq, hp]
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero isZeroComplex_zero ψ.f2.seq n u).symm
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hZ1 ψ.h2 n u).symm)
  | curve2 =>
    have hA1 : IsZeroComplex A.F1 := hA.2.1 (fun h => h)
    have hAS1 : IsZeroComplex (S1Complex A.F1) := isZeroComplex_S1 hA1
    have hZ1 : IsZeroComplex (S1Complex ZeroComplex) := isZeroComplex_S1 isZeroComplex_zero
    let toF (φ : QuiverMap A B) : QuiverMap A (crossPullShriekQ .curve2 B) :=
      { fp :=
          { seq :=
              { f := fun n u => vPack (φ.fp.seq.f n u) (φ.h1.f n u)
                map_zero := fun n => by simp [φ.fp.seq.map_zero, φ.h1.map_zero, vPack_zero]
                map_add := fun n u v => by simp [φ.fp.seq.map_add, φ.h1.map_add, vPack_add]
                map_neg := fun n u => by simp [φ.fp.seq.map_neg, φ.h1.map_neg, vPack_neg]
                proj_in := fun n u => by simp [φ.fp.seq.proj_in, φ.h1.proj_in]
                proj_out := fun n u => by
                  have ep : n + 0 = n := by omega
                  have em : n + -1 = n - 1 := by omega
                  have hp := φ.fp.seq.proj_out n u; rw [ep] at hp
                  have h1p := φ.h1.proj_out n u; rw [em] at h1p
                  simp [crossPullShriekQ, Cocone1, vUnpackL_pack, vUnpackR_pack, ep, hp, h1p] }
            comm := fun n u => by
              simp only [crossPullShriekQ, Cocone1, vUnpackL_pack, vUnpackR_pack]
              congr 1
              · exact φ.fp.comm n u
              · have hc := φ.coh1 n u
                have hz : (chainS1 φ.f1).seq.f n (A.r1.seq.f n u) = vZero := by
                  rw [lin_eq_zero_of_target_zero hAS1 A.r1.seq, (chainS1 φ.f1).seq.map_zero]
                rw [hz] at hc
                funext i; have hi := congrFun hc i; simp only [vSub, vAdd, vZero] at hi ⊢; omega }
        f1 := chainZero _ _, f2 := φ.f2, h1 := linZero _ _ _, h2 := φ.h2,
        coh1 := fun _ _ => by simp [crossPullShriekQ, chainZero, linZero, chainS1, linS1, vPack_zero, vSub_self, (S1Complex ZeroComplex).d_zero, vZero_add]
        coh2 := fun n u => by simpa [crossPullShriekQ, cocone1CompProjL, vUnpackL_pack] using φ.coh2 n u }
    let invF (ψ : QuiverMap A (crossPullShriekQ .curve2 B)) : QuiverMap A B :=
      { fp :=
          { seq :=
              { f := fun n u => vUnpackL (ψ.fp.seq.f n u)
                map_zero := fun n => by rw [ψ.fp.seq.map_zero]; rfl
                map_add := fun n u v => by rw [ψ.fp.seq.map_add]; rfl
                map_neg := fun n u => by rw [ψ.fp.seq.map_neg]; rfl
                proj_in := fun n u => by rw [ψ.fp.seq.proj_in]
                proj_out := fun n u => by
                  have h := congrArg vUnpackL (ψ.fp.seq.proj_out n u)
                  simpa [crossPullShriekQ, Cocone1, vUnpackL_pack] using h }
            comm := fun n u => by
              have h := congrArg vUnpackL (ψ.fp.comm n u)
              simpa [crossPullShriekQ, Cocone1, vUnpackL_pack] using h }
        f1 := chainZero _ _, f2 := ψ.f2,
        h1 :=
          { f := fun n u => vUnpackR (ψ.fp.seq.f n u)
            map_zero := fun n => by rw [ψ.fp.seq.map_zero]; rfl
            map_add := fun n u v => by rw [ψ.fp.seq.map_add]; rfl
            map_neg := fun n u => by rw [ψ.fp.seq.map_neg]; rfl
            proj_in := fun n u => by rw [ψ.fp.seq.proj_in]
            proj_out := fun n u => by
              have h := congrArg vUnpackR (ψ.fp.seq.proj_out n u)
              have e : n - 1 = n + -1 := by omega
              simpa [crossPullShriekQ, Cocone1, vUnpackR_pack, e] using h }
        h2 := ψ.h2,
        coh1 := fun n u => by
          have h := congrArg vUnpackR (ψ.fp.comm n u)
          simp only [crossPullShriekQ, Cocone1, vUnpackR_pack] at h
          have hz : (chainS1 (chainZero A.F1 B.F1)).seq.f n (A.r1.seq.f n u) = vZero := by
            simp [chainS1, linS1, chainZero, linZero, vPack_zero]
          rw [hz]
          funext i; have hi := congrFun h i; simp only [vSub, vAdd, vZero] at hi ⊢; omega
        coh2 := fun n u => by simpa [crossPullShriekQ, cocone1CompProjL] using ψ.coh2 n u }
    refine mkQuiverHomIso toF invF
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; simp [toF, qMapAdd, chainAdd, linAdd, vPack_add]
        · intro _ _; funext i; simp [toF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapAdd, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl)
      (fun _ => by
        apply qMap_ext
        · intro _ _; simp [toF, qMapNeg, chainNeg, linNeg, vPack_neg]
        · intro _ _; funext i; simp [toF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl
        · intro _ _; funext i; simp [toF, qMapNeg, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl)
      (fun _ _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapAdd, chainAdd, chainZero, linAdd, linZero, vAdd, vZero]
        · intro _ _; rfl
        · intro _ _; rfl
        · intro _ _; rfl)
      (fun _ => by
        apply qMap_ext
        · intro _ _; rfl
        · intro _ _; funext i; simp [invF, qMapNeg, chainNeg, chainZero, linNeg, linZero, vNeg, vZero]
        · intro _ _; rfl
        · intro _ _; rfl
        · intro _ _; rfl)
      (by
        intro φ ⟨sp, s1, s2, t1, t2, hp, _, h2, hh1, hh2⟩
        refine ⟨
          { f := fun n u => vPack (sp.f n u) (t1.f n u)
            map_zero := fun n => by simp [sp.map_zero, t1.map_zero, vPack_zero]
            map_add := fun n u v => by simp [sp.map_add, t1.map_add, vPack_add]
            map_neg := fun n u => by simp [sp.map_neg, t1.map_neg, vPack_neg]
            proj_in := fun n u => by simp [sp.proj_in, t1.proj_in]
            proj_out := fun n u => by
              have e : n + -1 - 1 = n + -2 := by omega
              simp [crossPullShriekQ, Cocone1, vUnpackL_pack, vUnpackR_pack, sp.proj_out, e, t1.proj_out] },
          linZero _ _ _, s2, linZero _ _ _, t2,
          ?_, fun _ _ => by simp [toF, crossPullShriekQ, chainZero, linZero, ZeroComplex, vZero_add], h2,
          fun _ _ => by simp [toF, crossPullShriekQ, chainZero, linZero, linS1, S1Complex, ZeroComplex, vPack_zero, vSub_self, vZero_add],
          fun n u => by simpa [toF, crossPullShriekQ, cocone1CompProjL, vUnpackL_pack] using hh2 n u⟩
        intro n u
        have e : (n - 1) - 1 = n - 2 := by omega
        simp only [toF, crossPullShriekQ, Cocone1, vUnpackL_pack, vUnpackR_pack, e, ← vPack_add]
        congr 1
        · exact hp n u
        · have h := hh1 n u
          have hz : (linS1 s1).f n (A.r1.seq.f n u) = vZero := by
            rw [lin_eq_zero_of_target_zero hAS1 A.r1.seq, (linS1 s1).map_zero]
          rw [hz] at h
          funext i; have hi := congrFun h i; simp only [vAdd, vSub, vZero] at hi ⊢; omega)
      (by
        intro ψ ⟨sp, _, s2, _, t2, hp, _, h2, _, hh2⟩
        refine ⟨
          { f := fun n u => vUnpackL (sp.f n u)
            map_zero := fun n => by rw [sp.map_zero]; rfl
            map_add := fun n u v => by rw [sp.map_add]; rfl
            map_neg := fun n u => by rw [sp.map_neg]; rfl
            proj_in := fun n u => by rw [sp.proj_in]
            proj_out := fun n u => by
              have h := congrArg vUnpackL (sp.proj_out n u)
              simpa [crossPullShriekQ, Cocone1, vUnpackL_pack] using h },
          linZero _ _ _, s2,
          { f := fun n u => vUnpackR (sp.f n u)
            map_zero := fun n => by rw [sp.map_zero]; rfl
            map_add := fun n u v => by rw [sp.map_add]; rfl
            map_neg := fun n u => by rw [sp.map_neg]; rfl
            proj_in := fun n u => by rw [sp.proj_in]
            proj_out := fun n u => by
              have h := congrArg vUnpackR (sp.proj_out n u)
              have e : n + -1 - 1 = n + -2 := by omega
              simpa [crossPullShriekQ, Cocone1, vUnpackR_pack, e] using h },
          t2,
          ?_, fun _ _ => by simp [invF, chainZero, linZero, B.F1.d_zero, vZero_add], h2, ?_,
          fun n u => by simpa [invF, crossPullShriekQ, cocone1CompProjL] using hh2 n u⟩
        · intro n u
          have h := congrArg vUnpackL (hp n u)
          simpa [invF, crossPullShriekQ, Cocone1, vUnpackL_add, vUnpackL_pack] using h
        · intro n u
          have h := congrArg vUnpackR (hp n u)
          have e : (n - 1) - 1 = n - 2 := by omega
          simp only [crossPullShriekQ, Cocone1, vUnpackR_add, vUnpackR_pack, e] at h
          have hz : (linS1 (linZero A.F1 B.F1 (-1))).f n (A.r1.seq.f n u) = vZero := by
            simp [linS1, linZero, vPack_zero]
          simp only [invF, hz]
          funext i; have hi := congrFun h i; simp only [vAdd, vSub, vZero] at hi ⊢; omega)
      (fun φ => by
        apply qMap_ext
        · intro n u; simp [toF, invF, vUnpackL_pack]
        · intro n u; exact (lin_eq_zero_of_source_zero hA1 φ.f1.seq n u).symm
        · intro _ _; rfl
        · intro n u; simp [toF, invF, vUnpackR_pack]
        · intro _ _; rfl)
      (fun ψ => by
        apply qMap_ext
        · intro n u
          have hp := ψ.fp.seq.proj_out n u
          have ep : n + 0 = n := by omega
          rw [ep] at hp
          have hL := congrArg vUnpackL hp
          have hR := congrArg vUnpackR hp
          simp only [crossPullShriekQ, Cocone1, vUnpackL_pack, vUnpackR_pack] at hL hR
          simp only [toF, invF]
          have hEq : vPack (vUnpackL (ψ.fp.seq.f n u)) (vUnpackR (ψ.fp.seq.f n u)) =
              (crossPullShriekQ .curve2 B).Fp.proj n (ψ.fp.seq.f n u) := by
            simp only [crossPullShriekQ, Cocone1, hL, hR]
          rw [hEq, hp]
        · intro n u; exact (lin_eq_zero_of_target_zero isZeroComplex_zero ψ.f1.seq n u).symm
        · intro _ _; rfl
        · intro n u; exact (lin_eq_zero_of_target_zero hZ1 ψ.h1 n u).symm
        · intro _ _; rfl)

private def CrossSystem : PerverseSupportSystem CrossSpace where
  cat := CrossCat
  push h A := ⟨A.1, supportedOn_mono h A.2⟩
  pullStar {Z _} _ A := ⟨crossPullStarQ Z A.1, supportedOn_pullStarQ Z A.1⟩
  pullShriek {Z _} _ A := ⟨crossPullShriekQ Z A.1, supportedOn_pullShriekQ Z A.1⟩
  adjStarPush {Z _} _ A B := quiverHom_pullStar_iso Z A.1 B.1 B.2
  adjPushShriek {Z _} _ A B := quiverHom_pullShriek_iso Z A.1 B.1 A.2
  pushShiftIso _ _ _ _ := abIso_refl _
  pullShriekShiftIso {Z _} _ k A B :=
    abIso_of_eq (congrArg (QuiverHomAb A.1) (pullShriekQ_shift_eq Z k B.1))
  baseChangeIso Y₁ Y₂ _ _ _ k₂ A F₂ :=
    let e1 := abIso_symm (quiverHom_pullShriek_iso Y₁ A.1 F₂.1 A.2)
    let e2 := quiverHom_pullStar_iso Y₂ A.1 F₂.1 F₂.2
    let e3 := quiverHom_pullShriek_iso (crossInter Y₁ Y₂) (crossPullStarQ Y₂ A.1) F₂.1
      (supportedOn_pullStarQ_inter Y₁ Y₂ A.1 A.2)
    let e4 := abIso_symm (quiverHom_pullStar_iso Y₂ A.1 (crossPullShriekQ (crossInter Y₁ Y₂) F₂.1)
      (supportedOn_mono k₂ (supportedOn_pullShriekQ (crossInter Y₁ Y₂) F₂.1)))
    abIso_trans e1 (abIso_trans e2 (abIso_trans e3 e4))

/-! ### Part 5: Concrete Intermediate Extensions `IC_Y1`, `IC_Y2`, `IC_pt` & Sharpness Witnesses -/

private def e0 : Vec := fun i => if i = 0 then 1 else 0

private def ZAt (m : Int) : ProjComplex where
  proj n u := if n = m then (fun i => if i = 0 then u 0 else 0) else vZero
  proj_zero n := by split <;> (funext i; simp [vZero])
  proj_add n u v := by split <;> (funext i; by_cases hi : i = 0 <;> simp [vAdd, vZero, hi])
  proj_neg n u := by split <;> (funext i; by_cases hi : i = 0 <;> simp [vNeg, vZero, hi])
  proj_idem n u := by split <;> (funext i; by_cases hi : i = 0 <;> simp [vZero, hi])
  d _ _ := vZero
  d_zero _ := rfl
  d_add _ _ _ := by funext i; simp [vAdd, vZero]
  d_neg _ _ := by funext i; simp [vNeg, vZero]
  d_proj_in _ _ := rfl
  d_proj_out _ _ := by split <;> (funext i; simp [vZero])
  d_comp_d _ _ := rfl

private theorem splitAbove_ZAt (m a : Int) (h : m ≤ a) : SplitAcyclicAbove a (ZAt m) := by
  refine ⟨linZero _ _ _, fun n hn u => ?_⟩
  have hne : n ≠ m := by omega
  simp [ZAt, hne, linZero, vZero_add]

private theorem splitBelow_ZAt (m b : Int) (h : b ≤ m) : SplitAcyclicBelow b (ZAt m) := by
  refine ⟨linZero _ _ _, fun n hn u => ?_⟩
  have hne : n ≠ m := by omega
  simp [ZAt, hne, linZero, vZero_add]

private def inlS1 (C : ProjComplex) : ChainMap C (S1Complex C) where
  seq :=
    { f := fun n u => vPack (C.proj n u) vZero
      map_zero := fun n => by rw [C.proj_zero, vPack_zero]
      map_add := fun n u v => by rw [C.proj_add, ← vPack_add, vZero_add]
      map_neg := fun n u => by
        have h0 : vNeg vZero = vZero := by funext i; simp [vNeg, vZero]
        rw [C.proj_neg, ← vPack_neg, h0]
      proj_in := fun n u => by rw [C.proj_idem]
      proj_out := fun n u => by simp [S1Complex, vUnpackL_pack, vUnpackR_pack, C.proj_idem, C.proj_zero] }
  comm n u := by simp [S1Complex, vUnpackL_pack, vUnpackR_pack, C.d_proj_in, C.d_proj_out, C.d_zero]

private def IC_Y1_Q : QuiverComplex :=
  ⟨ZAt (-1), ZAt (-1), ZeroComplex, inlS1 (ZAt (-1)), chainZero _ _⟩

private def IC_Y2_Q : QuiverComplex :=
  ⟨ZAt (-1), ZeroComplex, ZAt (-1), chainZero _ _, inlS1 (ZAt (-1))⟩

private def IC_pt_Q : QuiverComplex :=
  ⟨ZAt 0, ZeroComplex, ZeroComplex, chainZero _ _, chainZero _ _⟩

private def IC_Y1 : (CrossSystem.cat .curve1).Obj :=
  ⟨IC_Y1_Q, ⟨fun h => False.elim (h trivial), fun h => False.elim (h trivial), fun _ => isZeroComplex_zero⟩⟩

private def IC_Y2 : (CrossSystem.cat .curve2).Obj :=
  ⟨IC_Y2_Q, ⟨fun h => False.elim (h trivial), fun _ => isZeroComplex_zero, fun h => False.elim (h trivial)⟩⟩

private def IC_pt : (CrossSystem.cat .pt).Obj :=
  ⟨IC_pt_Q, ⟨fun h => False.elim (h trivial), fun _ => isZeroComplex_zero, fun _ => isZeroComplex_zero⟩⟩

/-- Key contracting homotopy: `costalkP IC_Y1_Q` is split-acyclic in all degrees `< 1`
    (its cohomology is concentrated in degree `+1`, matching `k₁^!(ℤ_{Y₁}[1]) ≅ ℤ_p[-1]`). -/
private theorem costalkP_IC_Y1_below1 : SplitAcyclicBelow 1 (costalkP IC_Y1_Q) := by
  let s : LinMapSeq (costalkP IC_Y1_Q) (costalkP IC_Y1_Q) (-1) :=
    { f := fun n u =>
        if n = 0 then vPack ((ZAt (-1)).proj (-1) (vUnpackL (vUnpackL (vUnpackR u)))) vZero
        else vZero
      map_zero := fun n => by
        split
        · simp [vUnpackL_zero, vUnpackR_zero, (ZAt (-1)).proj_zero, vPack_zero]
        · rfl
      map_add := fun n u v => by
        split
        · simp [vUnpackL_add, vUnpackR_add, (ZAt (-1)).proj_add, ← vPack_add, vZero_add]
        · exact (vZero_add vZero).symm
      map_neg := fun n u => by
        split
        · have h0 : vNeg vZero = vZero := by funext i; simp [vNeg, vZero]
          rw [vUnpackR_neg, vUnpackL_neg, vUnpackL_neg, (ZAt (-1)).proj_neg, ← vPack_neg, h0]
        · funext i; simp [vNeg, vZero]
      proj_in := fun n u => by
        split
        · next hn =>
          subst hn
          simp [costalkP, Cocone2, IC_Y1_Q, S1Complex, vUnpackL_pack, vUnpackR_pack, (ZAt (-1)).proj_idem]
        · rfl
      proj_out := fun n u => by
        split
        · next hn =>
          subst hn
          simp [costalkP, Cocone2, IC_Y1_Q, S1Complex, ZeroComplex, vUnpackL_pack, vUnpackR_pack,
            vUnpackL_zero, vUnpackR_zero, (ZAt (-1)).proj_idem, (ZAt (-1)).proj_zero, vPack_zero]
        · exact (costalkP IC_Y1_Q).proj_zero _ }
  refine ⟨s, fun n hn u => ?_⟩
  by_cases h0 : n = 0
  · subst h0
    have hne1 : (0 : Int) ≠ -1 := by omega
    have hne2 : (-1 : Int) - 1 ≠ -1 := by omega
    have heq1 : (0 : Int) - 1 = -1 := by omega
    have hsub0 : ∀ a, vSub a vZero = a := fun a => by funext i; simp [vSub, vZero]
    simp only [s, costalkP, Cocone2, IC_Y1_Q, S1Complex, inlS1, chainZero, linZero, ZeroComplex,
      ZAt, vUnpackL_pack, vUnpackL_zero, vUnpackR_zero,
      show ¬ ((0 : Int) + 1 = 0) by omega, hne1, heq1, hne2,
      if_neg, not_false_eq_true, if_true, hsub0, vPack_zero, vAdd_zero]
  · by_cases hm1 : n = -1
    · subst hm1
      have hne1 : (-1 : Int) - 1 ≠ -1 := by omega
      have hne2 : (-1 : Int) - 1 - 1 ≠ -1 := by omega
      have hsub0 : ∀ a, vSub a vZero = a := fun a => by funext i; simp [vSub, vZero]
      simp only [s, costalkP, Cocone2, IC_Y1_Q, S1Complex, inlS1, chainZero, linZero, ZeroComplex,
        ZAt, vUnpackL_pack, vUnpackR_pack, vUnpackL_zero,
        show ¬ ((-1 : Int) = 0) by omega, show (-1 : Int) + 1 = 0 by omega, hne1, hne2,
        if_neg, if_pos, not_false_eq_true, hsub0, vPack_zero, vZero_add]
    · have hne0 : n ≠ 0 := h0
      have hne1 : n + 1 ≠ 0 := by omega
      have hne_a : n ≠ -1 := hm1
      have hne_b : n - 1 ≠ -1 := by omega
      have hne_c : n - 1 - 1 ≠ -1 := by omega
      simp only [s, costalkP, Cocone2, IC_Y1_Q, S1Complex, inlS1, chainZero, linZero, ZeroComplex, ZAt,
        hne0, hne1, hne_a, hne_b, hne_c, if_false, vUnpackL_zero, vUnpackR_zero,
        vSub_self, vPack_zero, vZero_add]

private theorem costalkP_IC_Y2_below1 : SplitAcyclicBelow 1 (costalkP IC_Y2_Q) := by
  let s : LinMapSeq (costalkP IC_Y2_Q) (costalkP IC_Y2_Q) (-1) :=
    { f := fun n u =>
        if n = 0 then vPack ((ZAt (-1)).proj (-1) (vUnpackL (vUnpackR (vUnpackR u)))) vZero
        else vZero
      map_zero := fun n => by
        split
        · simp [vUnpackL_zero, vUnpackR_zero, (ZAt (-1)).proj_zero, vPack_zero]
        · rfl
      map_add := fun n u v => by
        split
        · simp [vUnpackL_add, vUnpackR_add, (ZAt (-1)).proj_add, ← vPack_add, vZero_add]
        · exact (vZero_add vZero).symm
      map_neg := fun n u => by
        split
        · have h0 : vNeg vZero = vZero := by funext i; simp [vNeg, vZero]
          rw [vUnpackR_neg, vUnpackR_neg, vUnpackL_neg, (ZAt (-1)).proj_neg, ← vPack_neg, h0]
        · funext i; simp [vNeg, vZero]
      proj_in := fun n u => by
        split
        · next hn =>
          subst hn
          simp [costalkP, Cocone2, IC_Y2_Q, S1Complex, vUnpackL_pack, vUnpackR_pack, (ZAt (-1)).proj_idem]
        · rfl
      proj_out := fun n u => by
        split
        · next hn =>
          subst hn
          simp [costalkP, Cocone2, IC_Y2_Q, S1Complex, ZeroComplex, vUnpackL_pack, vUnpackR_pack,
            vUnpackL_zero, vUnpackR_zero, (ZAt (-1)).proj_idem, (ZAt (-1)).proj_zero, vPack_zero]
        · exact (costalkP IC_Y2_Q).proj_zero _ }
  refine ⟨s, fun n hn u => ?_⟩
  by_cases h0 : n = 0
  · subst h0
    have hne1 : (0 : Int) ≠ -1 := by omega
    have hne2 : (-1 : Int) - 1 ≠ -1 := by omega
    have heq1 : (0 : Int) - 1 = -1 := by omega
    have hsub0 : ∀ a, vSub a vZero = a := fun a => by funext i; simp [vSub, vZero]
    simp only [s, costalkP, Cocone2, IC_Y2_Q, S1Complex, inlS1, chainZero, linZero, ZeroComplex,
      ZAt, vUnpackL_pack, vUnpackL_zero, vUnpackR_zero,
      show ¬ ((0 : Int) + 1 = 0) by omega, hne1, heq1, hne2,
      if_neg, not_false_eq_true, if_true, hsub0, vPack_zero, vAdd_zero]
  · by_cases hm1 : n = -1
    · subst hm1
      have hne1 : (-1 : Int) - 1 ≠ -1 := by omega
      have hne2 : (-1 : Int) - 1 - 1 ≠ -1 := by omega
      have hsub0 : ∀ a, vSub a vZero = a := fun a => by funext i; simp [vSub, vZero]
      simp only [s, costalkP, Cocone2, IC_Y2_Q, S1Complex, inlS1, chainZero, linZero, ZeroComplex,
        ZAt, vUnpackL_pack, vUnpackR_pack, vUnpackL_zero,
        show ¬ ((-1 : Int) = 0) by omega, show (-1 : Int) + 1 = 0 by omega, hne1, hne2,
        if_neg, if_pos, not_false_eq_true, hsub0, vPack_zero, vZero_add]
    · have hne0 : n ≠ 0 := h0
      have hne1 : n + 1 ≠ 0 := by omega
      have hne_a : n ≠ -1 := hm1
      have hne_b : n - 1 ≠ -1 := by omega
      have hne_c : n - 1 - 1 ≠ -1 := by omega
      simp only [s, costalkP, Cocone2, IC_Y2_Q, S1Complex, inlS1, chainZero, linZero, ZeroComplex, ZAt,
        hne0, hne1, hne_a, hne_b, hne_c, if_false, vUnpackL_zero, vUnpackR_zero,
        vSub_self, vPack_zero, vZero_add]

private theorem splitBelow_cocone2_zero {C : ProjComplex} {b : Int} (h : SplitAcyclicBelow b C) :
    SplitAcyclicBelow b (Cocone2 (chainZero C (S1Complex ZeroComplex)) (chainZero C (S1Complex ZeroComplex))) := by
  rcases h with ⟨s, hs⟩
  refine ⟨{
    f := fun n u => vPack (s.f n (vUnpackL u)) vZero
    map_zero := fun n => by rw [vUnpackL_zero, s.map_zero, vPack_zero]
    map_add := fun n u v => by rw [vUnpackL_add, s.map_add, ← vPack_add, vZero_add]
    map_neg := fun n u => by
      have h0 : vNeg vZero = vZero := by funext i; simp [vNeg, vZero]
      rw [vUnpackL_neg, s.map_neg, ← vPack_neg, h0]
    proj_in := fun n u => by simp [Cocone2, vUnpackL_pack, s.proj_in]
    proj_out := fun n u => by
      simp [Cocone2, S1Complex, ZeroComplex, vUnpackL_pack, s.proj_out, vPack_zero]
  }, fun n hn u => ?_⟩
  simp only [Cocone2, chainZero, linZero, S1Complex, ZeroComplex, vUnpackL_pack,
    vSub_self, vPack_zero, ← vPack_add, vZero_add]
  rw [hs n hn (vUnpackL u)]

private theorem isIC_Y1 : IsIntermediateExtension CrossSystem .curve1 IC_Y1 := by
  refine ⟨?_, ?_, ?_⟩
  · change crossLe0 (IC_Y1_Q.shift 0)
    rw [quiverShift_zero_eq]
    exact ⟨splitAbove_ZAt (-1) 0 (by omega), splitAbove_ZAt (-1) (-1) (by omega),
      splitAbove_of_zero isZeroComplex_zero (-1)⟩
  · change crossGe0 (IC_Y1_Q.shift 0)
    rw [quiverShift_zero_eq]
    refine ⟨?_, splitBelow_ZAt (-1) (-1) (by omega), splitBelow_of_zero isZeroComplex_zero (-1)⟩
    rcases costalkP_IC_Y1_below1 with ⟨s, hs⟩
    exact ⟨s, fun n hn => hs n (by omega)⟩
  · intro Z h hProp
    cases Z with
    | empty =>
      refine ⟨?_, ?_⟩
      · change crossLe0 (ZeroQuiver.shift (-1))
        refine ⟨splitAbove_of_zero (fun _ _ => rfl) 0, splitAbove_of_zero (fun _ _ => rfl) (-1),
          splitAbove_of_zero (fun _ _ => rfl) (-1)⟩
      · change crossGe0 (ZeroQuiver.shift 1)
        refine ⟨?_, splitBelow_of_zero (fun _ _ => rfl) (-1), splitBelow_of_zero (fun _ _ => rfl) (-1)⟩
        rw [costalkP_shift_eq, splitBelow_shift]
        exact splitBelow_of_zero (fun n u => by simp [costalkP, Cocone2, ZeroQuiver, S1Complex, ZeroComplex, vPack_zero]) 1
    | pt =>
      refine ⟨?_, ?_⟩
      · change crossLe0 ((crossPullStarQ .pt IC_Y1_Q).shift (-1))
        refine ⟨?_, splitAbove_of_zero (fun _ _ => rfl) (-1), splitAbove_of_zero (fun _ _ => rfl) (-1)⟩
        change SplitAcyclicAbove 0 ((ZAt (-1)).shift (-1))
        rw [splitAbove_shift]
        exact splitAbove_ZAt (-1) (-1) (by omega)
      · change crossGe0 ((crossPullShriekQ .pt IC_Y1_Q).shift 1)
        refine ⟨?_, splitBelow_of_zero (fun _ _ => rfl) (-1), splitBelow_of_zero (fun _ _ => rfl) (-1)⟩
        rw [costalkP_shift_eq, splitBelow_shift]
        exact splitBelow_cocone2_zero costalkP_IC_Y1_below1
    | curve1 => exact False.elim (hProp.2 (fun _ hx => hx))
    | curve2 => exact False.elim (h .u2 trivial)
    | all => exact False.elim (h .u2 trivial)

private theorem isIC_Y2 : IsIntermediateExtension CrossSystem .curve2 IC_Y2 := by
  refine ⟨?_, ?_, ?_⟩
  · change crossLe0 (IC_Y2_Q.shift 0)
    rw [quiverShift_zero_eq]
    exact ⟨splitAbove_ZAt (-1) 0 (by omega), splitAbove_of_zero isZeroComplex_zero (-1),
      splitAbove_ZAt (-1) (-1) (by omega)⟩
  · change crossGe0 (IC_Y2_Q.shift 0)
    rw [quiverShift_zero_eq]
    refine ⟨?_, splitBelow_of_zero isZeroComplex_zero (-1), splitBelow_ZAt (-1) (-1) (by omega)⟩
    rcases costalkP_IC_Y2_below1 with ⟨s, hs⟩
    exact ⟨s, fun n hn => hs n (by omega)⟩
  · intro Z h hProp
    cases Z with
    | empty =>
      refine ⟨?_, ?_⟩
      · change crossLe0 (ZeroQuiver.shift (-1))
        refine ⟨splitAbove_of_zero (fun _ _ => rfl) 0, splitAbove_of_zero (fun _ _ => rfl) (-1),
          splitAbove_of_zero (fun _ _ => rfl) (-1)⟩
      · change crossGe0 (ZeroQuiver.shift 1)
        refine ⟨?_, splitBelow_of_zero (fun _ _ => rfl) (-1), splitBelow_of_zero (fun _ _ => rfl) (-1)⟩
        rw [costalkP_shift_eq, splitBelow_shift]
        exact splitBelow_of_zero (fun n u => by simp [costalkP, Cocone2, ZeroQuiver, S1Complex, ZeroComplex, vPack_zero]) 1
    | pt =>
      refine ⟨?_, ?_⟩
      · change crossLe0 ((crossPullStarQ .pt IC_Y2_Q).shift (-1))
        refine ⟨?_, splitAbove_of_zero (fun _ _ => rfl) (-1), splitAbove_of_zero (fun _ _ => rfl) (-1)⟩
        change SplitAcyclicAbove 0 ((ZAt (-1)).shift (-1))
        rw [splitAbove_shift]
        exact splitAbove_ZAt (-1) (-1) (by omega)
      · change crossGe0 ((crossPullShriekQ .pt IC_Y2_Q).shift 1)
        refine ⟨?_, splitBelow_of_zero (fun _ _ => rfl) (-1), splitBelow_of_zero (fun _ _ => rfl) (-1)⟩
        rw [costalkP_shift_eq, splitBelow_shift]
        exact splitBelow_cocone2_zero costalkP_IC_Y2_below1
    | curve1 => exact False.elim (h .u1 trivial)
    | curve2 => exact False.elim (hProp.2 (fun _ hx => hx))
    | all => exact False.elim (h .u1 trivial)

private theorem isIC_pt : IsIntermediateExtension CrossSystem .pt IC_pt := by
  refine ⟨?_, ?_, ?_⟩
  · change crossLe0 (IC_pt_Q.shift 0)
    rw [quiverShift_zero_eq]
    exact ⟨splitAbove_ZAt 0 0 (by omega), splitAbove_of_zero isZeroComplex_zero (-1),
      splitAbove_of_zero isZeroComplex_zero (-1)⟩
  · change crossGe0 (IC_pt_Q.shift 0)
    rw [quiverShift_zero_eq]
    exact ⟨splitBelow_cocone2_zero (splitBelow_ZAt 0 0 (by omega)),
      splitBelow_of_zero isZeroComplex_zero (-1), splitBelow_of_zero isZeroComplex_zero (-1)⟩
  · intro Z h hProp
    cases Z with
    | empty =>
      refine ⟨?_, ?_⟩
      · change crossLe0 (ZeroQuiver.shift (-1))
        refine ⟨splitAbove_of_zero (fun _ _ => rfl) 0, splitAbove_of_zero (fun _ _ => rfl) (-1),
          splitAbove_of_zero (fun _ _ => rfl) (-1)⟩
      · change crossGe0 (ZeroQuiver.shift 1)
        refine ⟨?_, splitBelow_of_zero (fun _ _ => rfl) (-1), splitBelow_of_zero (fun _ _ => rfl) (-1)⟩
        rw [costalkP_shift_eq, splitBelow_shift]
        exact splitBelow_of_zero (fun n u => by simp [costalkP, Cocone2, ZeroQuiver, S1Complex, ZeroComplex, vPack_zero]) 1
    | pt => exact False.elim (hProp.2 (fun _ hx => hx))
    | curve1 => exact False.elim (h .u1 trivial)
    | curve2 => exact False.elim (h .u2 trivial)
    | all => exact False.elim (h .u1 trivial)

/-- Sharpness witness 1: `Ext²(M₁, M₂) ≠ 0` on `CrossSpace`. -/
private theorem ext2_IC1_IC2_nonzero :
    ¬ IsZeroAb (QuiverHomAb IC_Y1_Q (IC_Y2_Q.shift 2)) := by
  let φ : QuiverMap IC_Y1_Q (IC_Y2_Q.shift 2) :=
    { fp := chainZero _ _, f1 := chainZero _ _, f2 := chainZero _ _,
      h1 := linZero _ _ _,
      h2 :=
        { f := fun n u => if n = -1 then vPack vZero (fun i => if i = 0 then u 0 else 0) else vZero
          map_zero := fun n => by
            split
            · have h0 : (fun i : Nat => if i = 0 then vZero 0 else 0) = vZero := by
                funext i; split <;> rfl
              rw [h0, vPack_zero]
            · rfl
          map_add := fun n u v => by
            split
            · rw [← vPack_add, vZero_add]; congr 1; funext i; by_cases hi : i = 0 <;> simp [vAdd, hi]
            · exact (vZero_add vZero).symm
          map_neg := fun n u => by
            split
            · have h0 : vNeg vZero = vZero := by funext i; simp [vNeg, vZero]
              rw [← h0, ← vPack_neg]; congr 1; funext i; by_cases hi : i = 0 <;> simp [vNeg, hi]
            · funext i; simp [vNeg, vZero]
          proj_in := fun n u => by
            split
            · next hn => subst hn; simp [IC_Y1_Q, ZAt]
            · rfl
          proj_out := fun n u => by
            split
            · next hn =>
              subst hn
              simp [IC_Y2_Q, QuiverComplex.shift, ProjComplex.shift, S1Complex, ZAt, vUnpackR_pack]
            · exact (S1Complex (IC_Y2_Q.shift 2).F2).proj_zero _ }
      coh1 := fun _ _ => by
        simp [IC_Y1_Q, IC_Y2_Q, QuiverComplex.shift, ProjComplex.shift, S1Complex, ZAt, ZeroComplex,
          chainZero, linZero, chainS1, linS1, vPack_zero, vSub_self, vZero_add]
      coh2 := fun _ _ => by
        have h0 : (fun i : Nat => if i = 0 then vZero 0 else 0) = vZero := by funext i; split <;> rfl
        simp [IC_Y1_Q, IC_Y2_Q, QuiverComplex.shift, ProjComplex.shift, S1Complex, ZAt, ZeroComplex,
          inlS1, chainZero, linZero, chainS1, linS1, h0, vPack_zero, vSub_self, vZero_add] }
  intro hZero
  have hq : Quotient.mk (QuiverHomSetoid IC_Y1_Q (IC_Y2_Q.shift 2)) φ =
      Quotient.mk (QuiverHomSetoid IC_Y1_Q (IC_Y2_Q.shift 2)) (qMapZero IC_Y1_Q (IC_Y2_Q.shift 2)) :=
    hZero _
  have hRel : QuiverNullHomotopic (qMapAdd φ (qMapNeg (qMapZero IC_Y1_Q (IC_Y2_Q.shift 2)))) :=
    Quotient.exact hq
  rcases hRel with ⟨sp, _, s2, _, t2, _, _, _, _, hh2⟩
  have hEval := hh2 (-1) e0
  have hR := congrArg (fun v => vUnpackR v 0) hEval
  simp [qMapAdd, qMapNeg, qMapZero, φ, linAdd, linNeg, linZero, IC_Y1_Q, IC_Y2_Q,
    QuiverComplex.shift, ProjComplex.shift, S1Complex, ZAt, ZeroComplex, inlS1,
    chainZero, linS1, s2.map_zero, t2.map_zero, vPack_zero, vUnpackR_zero,
    vUnpackR, vPack, vAdd, vSub, vNeg, vZero, e0] at hR

/-- Sharpness witness 2: `Ext¹(M₀, M₂) ≠ 0` when `{p} ⊂ Y₂`. -/
private theorem ext1_ICpt_IC2_nonzero :
    ¬ IsZeroAb (QuiverHomAb IC_pt_Q (IC_Y2_Q.shift 1)) := by
  let φ : QuiverMap IC_pt_Q (IC_Y2_Q.shift 1) :=
    { fp := chainZero _ _, f1 := chainZero _ _, f2 := chainZero _ _,
      h1 := linZero _ _ _,
      h2 :=
        { f := fun n u => if n = 0 then vPack vZero (fun i => if i = 0 then u 0 else 0) else vZero
          map_zero := fun n => by
            split
            · have h0 : (fun i : Nat => if i = 0 then vZero 0 else 0) = vZero := by
                funext i; split <;> rfl
              rw [h0, vPack_zero]
            · rfl
          map_add := fun n u v => by
            split
            · rw [← vPack_add, vZero_add]; congr 1; funext i; by_cases hi : i = 0 <;> simp [vAdd, hi]
            · exact (vZero_add vZero).symm
          map_neg := fun n u => by
            split
            · have h0 : vNeg vZero = vZero := by funext i; simp [vNeg, vZero]
              rw [← h0, ← vPack_neg]; congr 1; funext i; by_cases hi : i = 0 <;> simp [vNeg, hi]
            · funext i; simp [vNeg, vZero]
          proj_in := fun n u => by
            split
            · next hn => subst hn; simp [IC_pt_Q, ZAt]
            · rfl
          proj_out := fun n u => by
            split
            · next hn =>
              subst hn
              simp [IC_Y2_Q, QuiverComplex.shift, ProjComplex.shift, S1Complex, ZAt, vUnpackR_pack]
            · exact (S1Complex (IC_Y2_Q.shift 1).F2).proj_zero _ }
      coh1 := fun _ _ => by
        simp [IC_pt_Q, IC_Y2_Q, QuiverComplex.shift, ProjComplex.shift, S1Complex, ZAt, ZeroComplex,
          chainZero, linZero, chainS1, linS1, vPack_zero, vSub_self, vZero_add]
      coh2 := fun _ _ => by
        have h0 : (fun i : Nat => if i = 0 then vZero 0 else 0) = vZero := by funext i; split <;> rfl
        simp [IC_pt_Q, IC_Y2_Q, QuiverComplex.shift, ProjComplex.shift, S1Complex, ZAt, ZeroComplex,
          inlS1, chainZero, linZero, chainS1, linS1, h0, vPack_zero, vSub_self, vZero_add] }
  intro hZero
  have hq : Quotient.mk (QuiverHomSetoid IC_pt_Q (IC_Y2_Q.shift 1)) φ =
      Quotient.mk (QuiverHomSetoid IC_pt_Q (IC_Y2_Q.shift 1)) (qMapZero IC_pt_Q (IC_Y2_Q.shift 1)) :=
    hZero _
  have hRel : QuiverNullHomotopic (qMapAdd φ (qMapNeg (qMapZero IC_pt_Q (IC_Y2_Q.shift 1)))) :=
    Quotient.exact hq
  rcases hRel with ⟨sp, _, s2, _, t2, _, _, _, _, hh2⟩
  have hEval := hh2 0 e0
  have hR := congrArg (fun v => vUnpackR v 0) hEval
  simp [qMapAdd, qMapNeg, qMapZero, φ, linAdd, linNeg, linZero, IC_pt_Q, IC_Y2_Q,
    QuiverComplex.shift, ProjComplex.shift, S1Complex, ZAt, ZeroComplex, inlS1,
    chainZero, linS1, s2.map_zero, t2.map_zero, vPack_zero, vUnpackR_zero,
    vUnpackR, vPack, vAdd, vSub, vNeg, vZero, e0] at hR

/-! ### Part 6: Concrete Frobenius Modules, Split Mixed Ext¹ Sequences & Necessity of Unmixed `Hom = 0` -/

private def ProdAb (A B : AbGroup) : AbGroup where
  carrier := A.carrier × B.carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc a b c := Prod.ext (A.add_assoc a.1 b.1 c.1) (B.add_assoc a.2 b.2 c.2)
  add_comm a b := Prod.ext (A.add_comm a.1 b.1) (B.add_comm a.2 b.2)
  zero_add a := Prod.ext (A.zero_add a.1) (B.zero_add a.2)
  add_left_neg a := Prod.ext (A.add_left_neg a.1) (B.add_left_neg a.2)

private def trivFrob (A : AbGroup) : FrobModule where
  base := A
  frob := { toFun := id, map_add := fun _ _ => rfl }

private def splitMixedSeq (H E1 : FrobModule) :
    MixedExtSequence H E1 (ProdAb (FrobCoinvariants H) (FrobInvariants E1)) where
  iota :=
    { toFun := fun x => (x, (FrobInvariants E1).zero)
      map_add := fun _ _ => Prod.ext rfl ((FrobInvariants E1).zero_add _).symm }
  pi :=
    { toFun := fun y => y.2
      map_add := fun _ _ => rfl }
  exact_mid y :=
    ⟨fun h => ⟨y.1, Prod.ext rfl h.symm⟩,
     fun ⟨_, hx⟩ => (congrArg Prod.snd hx).symm⟩
  iota_inj _ h := congrArg Prod.fst h
  pi_surj z := ⟨((FrobCoinvariants H).zero, z), rfl⟩

private def ZAb : AbGroup where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg

private def ZeroAb : AbGroup where
  carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl

private theorem partB_crossSpace :
    ∃ (P : PerverseSupportSystem CrossSpace)
      (h1 : SubClosed CrossSpace .curve1 .all)
      (h2 : SubClosed CrossSpace .curve2 .all)
      (h0 : SubClosed CrossSpace .pt .all)
      (F1 : (P.cat .curve1).Obj)
      (F2 : (P.cat .curve2).Obj)
      (F0 : (P.cat .pt).Obj)
      (H12 E12 : FrobModule) (Emix12 : AbGroup)
      (H02 E02 : FrobModule) (Emix02 : AbGroup),
      IsIntermediateExtension P .curve1 F1 ∧
      IsIntermediateExtension P .curve2 F2 ∧
      IsIntermediateExtension P .pt F0 ∧
      ¬ SubClosed CrossSpace .curve1 .curve2 ∧
      ¬ SubClosed CrossSpace .curve2 .curve1 ∧
      H12.base = (P.cat .all).Hom (P.push h1 F1) (P.push h2 F2) ∧
      E12.base = Ext (P.cat .all) 1 (P.push h1 F1) (P.push h2 F2) ∧
      Nonempty (MixedExtSequence H12 E12 Emix12) ∧
      IsZeroAb ((P.cat .all).Hom (P.push h1 F1) (P.push h2 F2)) ∧
      IsZeroAb (Ext (P.cat .all) 1 (P.push h1 F1) (P.push h2 F2)) ∧
      IsZeroAb Emix12 ∧
      ¬ IsZeroAb (Ext (P.cat .all) 2 (P.push h1 F1) (P.push h2 F2)) ∧
      H02.base = (P.cat .all).Hom (P.push h0 F0) (P.push h2 F2) ∧
      E02.base = Ext (P.cat .all) 1 (P.push h0 F0) (P.push h2 F2) ∧
      Nonempty (MixedExtSequence H02 E02 Emix02) ∧
      ¬ IsZeroAb (Ext (P.cat .all) 1 (P.push h0 F0) (P.push h2 F2)) ∧
      ¬ IsZeroAb Emix02 := by
  let h1 : SubClosed CrossSpace .curve1 .all := fun x _ => CrossSpace.mem_top x
  let h2 : SubClosed CrossSpace .curve2 .all := fun x _ => CrossSpace.mem_top x
  let h0 : SubClosed CrossSpace .pt .all := fun x _ => CrossSpace.mem_top x
  let k1 : SubClosed CrossSpace (CrossSpace.inter .curve1 .curve2) .curve1 :=
    fun x hx => ((CrossSpace.mem_inter .curve1 .curve2 x).mp hx).1
  let k2 : SubClosed CrossSpace (CrossSpace.inter .curve1 .curve2) .curve2 :=
    fun x hx => ((CrossSpace.mem_inter .curve1 .curve2 x).mp hx).2
  let H12 := trivFrob ((CrossSystem.cat .all).Hom (CrossSystem.push h1 IC_Y1) (CrossSystem.push h2 IC_Y2))
  let E12 := trivFrob (Ext (CrossSystem.cat .all) 1 (CrossSystem.push h1 IC_Y1) (CrossSystem.push h2 IC_Y2))
  let Emix12 := ProdAb (FrobCoinvariants H12) (FrobInvariants E12)
  let H02 := trivFrob ((CrossSystem.cat .all).Hom (CrossSystem.push h0 IC_pt) (CrossSystem.push h2 IC_Y2))
  let E02 := trivFrob (Ext (CrossSystem.cat .all) 1 (CrossSystem.push h0 IC_pt) (CrossSystem.push h2 IC_Y2))
  let Emix02 := ProdAb (FrobCoinvariants H02) (FrobInvariants E02)
  have hnot12 : ¬ SubClosed CrossSpace .curve1 .curve2 := fun h => h .u1 trivial
  have hnot21 : ¬ SubClosed CrossSpace .curve2 .curve1 := fun h => h .u2 trivial
  have hA := (partA_general CrossSpace CrossSystem .curve1 .curve2 h1 h2 k1 k2 IC_Y1 IC_Y2).2.1
    isIC_Y1 isIC_Y2 hnot12 hnot21
  have hHom12 : IsZeroAb ((CrossSystem.cat .all).Hom (CrossSystem.push h1 IC_Y1) (CrossSystem.push h2 IC_Y2)) :=
    hA.2.1
  have hExt12 : IsZeroAb (Ext (CrossSystem.cat .all) 1 (CrossSystem.push h1 IC_Y1) (CrossSystem.push h2 IC_Y2)) :=
    hA.2.2.1
  have hMix12 : IsZeroAb Emix12 := hA.2.2.2 H12 E12 Emix12 rfl rfl (splitMixedSeq H12 E12)
  have hMix02 : ¬ IsZeroAb Emix02 := by
    intro hZ
    apply ext1_ICpt_IC2_nonzero
    intro x
    have hEq := hZ ((FrobCoinvariants H02).zero, ⟨x, rfl⟩)
    exact congrArg (fun p => p.2.1) hEq
  refine ⟨CrossSystem, h1, h2, h0, IC_Y1, IC_Y2, IC_pt, H12, E12, Emix12, H02, E02, Emix02,
    isIC_Y1, isIC_Y2, isIC_pt, hnot12, hnot21,
    rfl, rfl, ⟨splitMixedSeq H12 E12⟩, hHom12, hExt12, hMix12, ext2_IC1_IC2_nonzero,
    rfl, rfl, ⟨splitMixedSeq H02 E02⟩, ext1_ICpt_IC2_nonzero, hMix02⟩

private theorem partC_hom_necessity :
    ∃ (H E1 : FrobModule) (E1_mixed : AbGroup),
      Nonempty (MixedExtSequence H E1 E1_mixed) ∧
      IsZeroAb E1.base ∧ ¬ IsZeroAb H.base ∧ ¬ IsZeroAb E1_mixed := by
  let H := trivFrob ZAb
  let E1 := trivFrob ZeroAb
  let Emix := ProdAb (FrobCoinvariants H) (FrobInvariants E1)
  refine ⟨H, E1, Emix, ⟨splitMixedSeq H E1⟩, fun _ => rfl, ?_, ?_⟩
  · intro hZ; have h10 : (1 : Int) = 0 := hZ (1 : Int); omega
  · intro hZ
    have hEq : (Quotient.mk (FrobCoinvSetoid H) (1 : Int), (FrobInvariants E1).zero) = Emix.zero :=
      hZ (Quotient.mk (FrobCoinvSetoid H) (1 : Int), (FrobInvariants E1).zero)
    have hQ : Quotient.mk (FrobCoinvSetoid H) (1 : Int) = Quotient.mk (FrobCoinvSetoid H) (0 : Int) :=
      congrArg Prod.fst hEq
    have ⟨w, hw⟩ := Quotient.exact hQ
    let w' : Int := w
    have hw' : (1 : Int) + -(0 : Int) = w' + -w' := hw
    omega

end OMA.S_mo_106299

theorem OMA.solution : type_of% @OMA.S_mo_106299.main :=
  ⟨OMA.S_mo_106299.partA_general,
   OMA.S_mo_106299.partB_crossSpace,
   OMA.S_mo_106299.partC_hom_necessity⟩
