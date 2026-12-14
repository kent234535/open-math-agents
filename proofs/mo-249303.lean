import OMAStatements.S_mo_249303

namespace OMA.P_mo_249303

open OMA.S_mo_249303

/-! ### Section 1: Abelian group and Koszul sign arithmetic -/

private theorem neg_add_cancel_left (G : AbGroup) (a : G.Carrier) :
    G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem add_left_cancel (G : AbGroup) {a b c : G.Carrier}
    (h : G.add a b = G.add a c) : b = c := by
  calc b = G.add G.zero b := (G.zero_add b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [neg_add_cancel_left]
    _ = G.add (G.neg a) (G.add a b) := G.add_assoc _ _ _
    _ = G.add (G.neg a) (G.add a c) := by rw [h]
    _ = G.add (G.add (G.neg a) a) c := (G.add_assoc _ _ _).symm
    _ = G.add G.zero c := by rw [neg_add_cancel_left]
    _ = c := G.zero_add c

private theorem eq_neg_of_add_eq_zero (G : AbGroup) {a b : G.Carrier}
    (h : G.add a b = G.zero) : b = G.neg a :=
  add_left_cancel G (h.trans (G.add_neg a).symm)

private theorem neg_zero (G : AbGroup) : G.neg G.zero = G.zero :=
  (eq_neg_of_add_eq_zero G (G.zero_add G.zero)).symm

private theorem neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a :=
  (eq_neg_of_add_eq_zero G (neg_add_cancel_left G a)).symm

private theorem neg_add (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm
  apply eq_neg_of_add_eq_zero
  calc G.add (G.add a b) (G.add (G.neg a) (G.neg b))
      = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
        rw [← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc]
    _ = G.add a (G.add (G.neg a) G.zero) := by rw [G.add_neg]
    _ = G.add a (G.neg a) := by rw [G.add_zero]
    _ = G.zero := G.add_neg a

private theorem add_four_swap (G : AbGroup) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  calc G.add (G.add a b) (G.add c d)
      = G.add a (G.add b (G.add c d)) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.add b c) d) := by rw [G.add_assoc b c d]
    _ = G.add a (G.add (G.add c b) d) := by rw [G.add_comm b c]
    _ = G.add a (G.add c (G.add b d)) := by rw [G.add_assoc c b d]
    _ = G.add (G.add a c) (G.add b d) := (G.add_assoc a c _).symm

private theorem add_eq_iff_add_neg_eq_zero (G : AbGroup) (a b : G.Carrier) :
    a = b ↔ G.add a (G.neg b) = G.zero := by
  constructor
  · intro h; rw [h, G.add_neg]
  · intro h
    calc a = G.add a G.zero := (G.add_zero a).symm
      _ = G.add a (G.add (G.neg b) b) := by rw [neg_add_cancel_left]
      _ = G.add (G.add a (G.neg b)) b := (G.add_assoc _ _ _).symm
      _ = G.add G.zero b := by rw [h]
      _ = b := G.zero_add b

private theorem sgnMul_mod_eq {d₁ d₂ : Int} (h : d₁ % 2 = d₂ % 2) (G : AbGroup) (x : G.Carrier) :
    sgnMul d₁ G x = sgnMul d₂ G x := by
  unfold sgnMul; rw [h]

private theorem sgnMul_zero (G : AbGroup) (x : G.Carrier) : sgnMul 0 G x = x := rfl

private theorem sgnMul_one (G : AbGroup) (x : G.Carrier) : sgnMul 1 G x = G.neg x := rfl

private theorem sgnMul_neg_one (G : AbGroup) (x : G.Carrier) : sgnMul (-1) G x = G.neg x := rfl

private theorem sgnMul_zero_val (d : Int) (G : AbGroup) : sgnMul d G G.zero = G.zero := by
  unfold sgnMul; split
  · rfl
  · exact neg_zero G

private theorem sgnMul_add_val (d : Int) (G : AbGroup) (x y : G.Carrier) :
    sgnMul d G (G.add x y) = G.add (sgnMul d G x) (sgnMul d G y) := by
  unfold sgnMul; split
  · rfl
  · exact neg_add G x y

private theorem sgnMul_neg_val (d : Int) (G : AbGroup) (x : G.Carrier) :
    sgnMul d G (G.neg x) = G.neg (sgnMul d G x) := by
  unfold sgnMul; split <;> rfl

private theorem sgnMul_add_one (d : Int) (G : AbGroup) (x : G.Carrier) :
    sgnMul (d + 1) G x = G.neg (sgnMul d G x) := by
  unfold sgnMul
  split <;> split
  · omega
  · exact (neg_neg G x).symm
  · rfl
  · omega

private theorem sgnMul_add (d₁ d₂ : Int) (G : AbGroup) (x : G.Carrier) :
    sgnMul (d₁ + d₂) G x = sgnMul d₁ G (sgnMul d₂ G x) := by
  unfold sgnMul
  split <;> split <;> split
  · rfl
  · omega
  · omega
  · exact (neg_neg G x).symm
  · omega
  · rfl
  · rfl
  · omega

private theorem sgnMul_self (d : Int) (G : AbGroup) (x : G.Carrier) :
    sgnMul d G (sgnMul d G x) = x := by
  rw [← sgnMul_add, sgnMul_mod_eq (d₂ := 0) (by omega), sgnMul_zero]

/-! ### Section 2: `Chain`, `OptChain`, and `IsSlotAdd` lemmas -/

private theorem chainAppend_assoc {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {W X Y Z : Obj} (γ₁ : Chain Hom W X) (γ₂ : Chain Hom X Y) (γ₃ : Chain Hom Y Z),
      chainAppend (chainAppend γ₁ γ₂) γ₃ = chainAppend γ₁ (chainAppend γ₂ γ₃)
  | _, _, _, _, .one _ _, _, _ => rfl
  | _, _, _, _, .cons d f rest, γ₂, γ₃ =>
    congrArg (Chain.cons d f) (chainAppend_assoc rest γ₂ γ₃)

private theorem chainDeg_append {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y Z : Obj} (γ₁ : Chain Hom X Y) (γ₂ : Chain Hom Y Z),
      chainDeg (chainAppend γ₁ γ₂) = chainDeg γ₁ + chainDeg γ₂
  | _, _, _, .one _ _, _ => rfl
  | _, _, _, .cons d _ rest, γ₂ => by
    simp only [chainAppend, chainDeg, chainDeg_append rest γ₂]
    omega

private theorem chainLen_append {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y Z : Obj} (γ₁ : Chain Hom X Y) (γ₂ : Chain Hom Y Z),
      chainLen (chainAppend γ₁ γ₂) = chainLen γ₁ + chainLen γ₂
  | _, _, _, .one _ _, γ₂ => by simp [chainAppend, chainLen, Nat.add_comm]
  | _, _, _, .cons _ _ rest, γ₂ => by
    simp only [chainAppend, chainLen, chainLen_append rest γ₂]
    omega

private def optCons {Obj : Type} {Hom : Obj → Obj → AbGroup} {W A B : Obj}
    (d : Int) (f : (Hom W A).Carrier) : OptChain Hom A B → OptChain Hom W B
  | .nil _ => .some (.one d f)
  | .some p => .some (.cons d f p)

private def optAppendChain {Obj : Type} {Hom : Obj → Obj → AbGroup} {B C D : Obj} :
    OptChain Hom B C → Chain Hom C D → OptChain Hom B D
  | .nil _, γ₂ => .some γ₂
  | .some p, γ₂ => .some (chainAppend p γ₂)

private theorem prependOpt_cons {Obj : Type} {Hom : Obj → Obj → AbGroup}
    {W A B C : Obj} (d : Int) (f : (Hom W A).Carrier)
    (pre : OptChain Hom A B) (γ : Chain Hom B C) :
    Chain.cons d f (prependOpt pre γ) = prependOpt (optCons d f pre) γ := by
  cases pre <;> rfl

private theorem appendOpt_append {Obj : Type} {Hom : Obj → Obj → AbGroup}
    {A B C D : Obj} (γ₁ : Chain Hom A B) (post : OptChain Hom B C) (γ₂ : Chain Hom C D) :
    chainAppend (appendOpt γ₁ post) γ₂ = appendOpt γ₁ (optAppendChain post γ₂) := by
  cases post with
  | nil => rfl
  | some p => exact chainAppend_assoc γ₁ p γ₂

private theorem prependOpt_append {Obj : Type} {Hom : Obj → Obj → AbGroup}
    {A B C D : Obj} (pre : OptChain Hom A B) (γ₁ : Chain Hom B C) (γ₂ : Chain Hom C D) :
    chainAppend (prependOpt pre γ₁) γ₂ = prependOpt pre (chainAppend γ₁ γ₂) := by
  cases pre with
  | nil => rfl
  | some p => exact chainAppend_assoc p γ₁ γ₂

private def IsSlotAdd {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Z : Obj} {G : AbGroup}
    (K : Chain Hom W Z → G.Carrier) : Prop :=
  (∀ {A B : Obj} (pre : OptChain Hom W A) (d : Int)
      (x y : (Hom A B).Carrier) (post : OptChain Hom B Z),
    K (prependOpt pre (appendOpt (.one d ((Hom A B).add x y)) post)) =
      G.add (K (prependOpt pre (appendOpt (.one d x) post)))
            (K (prependOpt pre (appendOpt (.one d y) post)))) ∧
  (∀ {A B : Obj} (pre : OptChain Hom W A) (d : Int) (post : OptChain Hom B Z),
    K (prependOpt pre (appendOpt (.one d (Hom A B).zero) post)) = G.zero)

private theorem isMultiAdd_to_slotAdd {Obj : Type} {Hom : Obj → Obj → AbGroup} {Z : Obj}
    {G : Obj → AbGroup} {F : ∀ {W : Obj}, Chain Hom W Z → (G W).Carrier}
    (hF : IsMultiAdd F) (W : Obj) : IsSlotAdd (fun γ : Chain Hom W Z => F γ) :=
  ⟨fun pre d x y post => hF.1 pre d x y post, fun pre d post => hF.2 pre d post⟩

private theorem slotAdd_neg {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Z : Obj} {G : AbGroup}
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K)
    {A B : Obj} (pre : OptChain Hom W A) (d : Int) (x : (Hom A B).Carrier)
    (post : OptChain Hom B Z) :
    K (prependOpt pre (appendOpt (.one d ((Hom A B).neg x)) post)) =
      G.neg (K (prependOpt pre (appendOpt (.one d x) post))) := by
  apply eq_neg_of_add_eq_zero G
  rw [← hK.1 pre d x ((Hom A B).neg x) post, (Hom A B).add_neg, hK.2 pre d post]

private theorem slotAdd_sgnMul {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Z : Obj} {G : AbGroup}
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K)
    {A B : Obj} (k : Int) (pre : OptChain Hom W A) (d : Int) (x : (Hom A B).Carrier)
    (post : OptChain Hom B Z) :
    K (prependOpt pre (appendOpt (.one d (sgnMul k (Hom A B) x)) post)) =
      sgnMul k G (K (prependOpt pre (appendOpt (.one d x) post))) := by
  unfold sgnMul; split
  · rfl
  · exact slotAdd_neg hK pre d x post

private theorem slotAdd_cons {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Y Z : Obj} {G : AbGroup}
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K)
    (d : Int) (f : (Hom W Y).Carrier) :
    IsSlotAdd (fun σ : Chain Hom Y Z => K (.cons d f σ)) := by
  constructor
  · intro A B pre d' x y post
    dsimp only
    rw [prependOpt_cons, prependOpt_cons, prependOpt_cons]
    exact hK.1 _ d' x y post
  · intro A B pre d' post
    dsimp only
    rw [prependOpt_cons]
    exact hK.2 _ d' post

private theorem slotAdd_append_right {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Y Z : Obj} {G : AbGroup}
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K) (γ₂ : Chain Hom Y Z) :
    IsSlotAdd (fun σ : Chain Hom W Y => K (chainAppend σ γ₂)) := by
  constructor
  · intro A B pre d x y post
    dsimp only
    rw [prependOpt_append, prependOpt_append, prependOpt_append,
      appendOpt_append, appendOpt_append, appendOpt_append]
    exact hK.1 pre d x y _
  · intro A B pre d post
    dsimp only
    rw [prependOpt_append, appendOpt_append]
    exact hK.2 pre d _

private theorem slotAdd_one_add {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Z : Obj} {G : AbGroup}
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K) (d : Int) (x y : (Hom W Z).Carrier) :
    K (.one d ((Hom W Z).add x y)) = G.add (K (.one d x)) (K (.one d y)) :=
  hK.1 (.nil W) d x y (.nil Z)

private theorem slotAdd_one_zero {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Z : Obj} {G : AbGroup}
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K) (d : Int) :
    K (.one d (Hom W Z).zero) = G.zero :=
  hK.2 (.nil W) d (.nil Z)

private theorem slotAdd_one_neg {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Z : Obj} {G : AbGroup}
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K) (d : Int) (x : (Hom W Z).Carrier) :
    K (.one d ((Hom W Z).neg x)) = G.neg (K (.one d x)) :=
  slotAdd_neg hK (.nil W) d x (.nil Z)

private theorem slotAdd_one_sgnMul {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Z : Obj} {G : AbGroup}
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K) (k d : Int) (x : (Hom W Z).Carrier) :
    K (.one d (sgnMul k (Hom W Z) x)) = sgnMul k G (K (.one d x)) :=
  slotAdd_sgnMul hK k (.nil W) d x (.nil Z)

private theorem slotAdd_cons_head_add {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Y Z : Obj} {G : AbGroup}
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K)
    (d : Int) (x y : (Hom W Y).Carrier) (rest : Chain Hom Y Z) :
    K (.cons d ((Hom W Y).add x y) rest) = G.add (K (.cons d x rest)) (K (.cons d y rest)) :=
  hK.1 (.nil W) d x y (.some rest)

private theorem slotAdd_cons_head_zero {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Y Z : Obj} {G : AbGroup}
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K) (d : Int) (rest : Chain Hom Y Z) :
    K (.cons d (Hom W Y).zero rest) = G.zero :=
  hK.2 (.nil W) d (.some rest)

private theorem slotAdd_cons_head_sgnMul {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Y Z : Obj} {G : AbGroup}
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K) (k d : Int) (x : (Hom W Y).Carrier)
    (rest : Chain Hom Y Z) :
    K (.cons d (sgnMul k (Hom W Y) x) rest) = sgnMul k G (K (.cons d x rest)) :=
  slotAdd_sgnMul hK k (.nil W) d x (.some rest)

/-! ### Section 3: `sumSuffix`, `sumPrefixShift`, and linearity lemmas -/

private def sumSuffix {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int)
    (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj}, (Chain Hom W Y → G.Carrier) → Chain Hom W X → G.Carrier
  | _, K, .one d x => K (.one (d + k) (f (.one d x)))
  | _, K, .cons d x rest =>
    G.add
      (K (.one (d + chainDeg rest + k) (f (.cons d x rest))))
      (sgnMul (k * d) G (sumSuffix k f (fun σ => K (.cons d x σ)) rest))

private def sumPrefixShift {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc sh : Int)
    (K : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj}, (∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) →
      Chain Hom W X → G.Carrier
  | _, bL, .one d x => K (.one (dAcc + d + sh) (bL (.one d x)))
  | _, bL, .cons d x rest =>
    G.add
      (K (.cons (dAcc + d + sh) (bL (.one d x)) rest))
      (sumPrefixShift (dAcc + d) sh K (fun σ => bL (.cons d x σ)) rest)

private theorem sumPrefixShift_add_bL {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc sh : Int) {K : Chain Hom W₀ X → G.Carrier} (hK : IsSlotAdd K) :
    ∀ {W : Obj} (b1 b2 : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefixShift dAcc sh K (fun {B} σ => (Hom W₀ B).add (b1 σ) (b2 σ)) γ =
        G.add (sumPrefixShift dAcc sh K b1 γ) (sumPrefixShift dAcc sh K b2 γ)
  | _, _, _, .one _ _ => slotAdd_one_add hK _ _ _
  | _, b1, b2, .cons d x rest => by
    simp only [sumPrefixShift, slotAdd_cons_head_add hK,
      sumPrefixShift_add_bL (dAcc + d) sh hK (fun σ => b1 (.cons d x σ)) (fun σ => b2 (.cons d x σ)) rest]
    exact add_four_swap G _ _ _ _

private theorem sumPrefixShift_zero_bL {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc sh : Int) {K : Chain Hom W₀ X → G.Carrier} (hK : IsSlotAdd K) :
    ∀ {W : Obj} (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier),
      (∀ {B : Obj} (σ : Chain Hom W B), bL σ = (Hom W₀ B).zero) →
      ∀ (γ : Chain Hom W X), sumPrefixShift dAcc sh K bL γ = G.zero
  | _, _, h0, .one _ _ => by simp only [sumPrefixShift, h0]; exact slotAdd_one_zero hK _
  | _, bL, h0, .cons d x rest => by
    simp only [sumPrefixShift]
    rw [h0, slotAdd_cons_head_zero hK, G.zero_add]
    exact sumPrefixShift_zero_bL (dAcc + d) sh hK (fun σ => bL (.cons d x σ))
      (fun σ => h0 (.cons d x σ)) rest

private theorem sumPrefixShift_ext_bL {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc sh : Int) (K : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj} {b1 b2 : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier},
      (∀ {B : Obj} (σ : Chain Hom W B), b1 σ = b2 σ) →
      ∀ (γ : Chain Hom W X), sumPrefixShift dAcc sh K b1 γ = sumPrefixShift dAcc sh K b2 γ
  | _, _, _, hEq, .one _ _ => by simp only [sumPrefixShift, hEq]
  | _, b1, b2, hEq, .cons d x rest => by
    simp only [sumPrefixShift, hEq]

private theorem sumPrefixShift_sgnMul_bL {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc sh m : Int) {K : Chain Hom W₀ X → G.Carrier} (hK : IsSlotAdd K) :
    ∀ {W : Obj} (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefixShift dAcc sh K (fun {B} σ => sgnMul m (Hom W₀ B) (bL σ)) γ =
        sgnMul m G (sumPrefixShift dAcc sh K bL γ)
  | _, _, .one _ _ => slotAdd_one_sgnMul hK _ _ _
  | _, bL, .cons d x rest => by
    simp only [sumPrefixShift, slotAdd_cons_head_sgnMul hK,
      sumPrefixShift_sgnMul_bL (dAcc + d) sh m hK (fun σ => bL (.cons d x σ)) rest, sgnMul_add_val]

private theorem sumPrefix_ext {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) {K₁ K₂ : Chain Hom W₀ X → G.Carrier} (hK : ∀ σ, K₁ σ = K₂ σ) :
    ∀ {W : Obj} (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc K₁ bL γ = sumPrefix dAcc K₂ bL γ
  | _, _, .one _ _ => hK _
  | _, bL, .cons d x rest => by
    simp only [sumPrefix, hK]
    exact congrArg (G.add _) (sumPrefix_ext (dAcc + d) hK (fun σ => bL (.cons d x σ)) rest)

private theorem sumPrefix_ext_bL {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) (K : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj} {b1 b2 : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier},
      (∀ {B : Obj} (σ : Chain Hom W B), b1 σ = b2 σ) →
      ∀ (γ : Chain Hom W X), sumPrefix dAcc K b1 γ = sumPrefix dAcc K b2 γ
  | _, _, _, hEq, .one _ _ => by simp only [sumPrefix, hEq]
  | _, b1, b2, hEq, .cons d x rest => by
    simp only [sumPrefix, hEq]

private theorem sumPrefix_add_bL {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) {K : Chain Hom W₀ X → G.Carrier} (hK : IsSlotAdd K) :
    ∀ {W : Obj} (b1 b2 : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc K (fun {B} σ => (Hom W₀ B).add (b1 σ) (b2 σ)) γ =
        G.add (sumPrefix dAcc K b1 γ) (sumPrefix dAcc K b2 γ)
  | _, _, _, .one _ _ => slotAdd_one_add hK _ _ _
  | _, b1, b2, .cons d x rest => by
    simp only [sumPrefix, slotAdd_cons_head_add hK,
      sumPrefix_add_bL (dAcc + d) hK (fun σ => b1 (.cons d x σ)) (fun σ => b2 (.cons d x σ)) rest]
    exact add_four_swap G _ _ _ _

private theorem sumPrefix_zero_bL {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) {K : Chain Hom W₀ X → G.Carrier} (hK : IsSlotAdd K) :
    ∀ {W : Obj} (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier),
      (∀ {B : Obj} (σ : Chain Hom W B), bL σ = (Hom W₀ B).zero) →
      ∀ (γ : Chain Hom W X), sumPrefix dAcc K bL γ = G.zero
  | _, _, h0, .one _ _ => by simp only [sumPrefix, h0]; exact slotAdd_one_zero hK _
  | _, bL, h0, .cons d x rest => by
    simp only [sumPrefix]
    rw [h0, slotAdd_cons_head_zero hK, G.zero_add]
    exact sumPrefix_zero_bL (dAcc + d) hK (fun σ => bL (.cons d x σ))
      (fun σ => h0 (.cons d x σ)) rest

private theorem sumPrefix_add_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) (K₁ K₂ : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj} (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc (fun σ => G.add (K₁ σ) (K₂ σ)) bL γ =
        G.add (sumPrefix dAcc K₁ bL γ) (sumPrefix dAcc K₂ bL γ)
  | _, _, .one _ _ => rfl
  | _, bL, .cons d x rest => by
    simp only [sumPrefix, sumPrefix_add_K (dAcc + d) K₁ K₂ (fun σ => bL (.cons d x σ)) rest]
    exact add_four_swap G _ _ _ _

private theorem sumPrefix_zero_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) :
    ∀ {W : Obj} (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc (fun _ => G.zero) bL γ = G.zero
  | _, _, .one _ _ => rfl
  | _, bL, .cons d x rest => by
    simp only [sumPrefix, sumPrefix_zero_K (dAcc + d) (fun σ => bL (.cons d x σ)) rest, G.add_zero]

private theorem sumPrefix_sgnMul_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc m : Int) (K : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj} (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc (fun σ => sgnMul m G (K σ)) bL γ = sgnMul m G (sumPrefix dAcc K bL γ)
  | _, _, .one _ _ => rfl
  | _, bL, .cons d x rest => by
    simp only [sumPrefix, sumPrefix_sgnMul_K (dAcc + d) m K (fun σ => bL (.cons d x σ)) rest,
      sgnMul_add_val]

private theorem sumInner_ext {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) :
    ∀ {W : Obj} {K₁ K₂ : Chain Hom W X → G.Carrier}, (∀ σ, K₁ σ = K₂ σ) →
      ∀ (γ : Chain Hom W X), sumInner b K₁ γ = sumInner b K₂ γ
  | _, _, _, hK, .one _ _ => hK _
  | _, _, _, hK, .cons d x rest => by
    simp only [sumInner, sumPrefix_ext 0 hK b (.cons d x rest),
      sumInner_ext b (fun σ => hK (.cons d x σ)) rest]

private theorem sumInner_add_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) :
    ∀ {W : Obj} (K₁ K₂ : Chain Hom W X → G.Carrier) (γ : Chain Hom W X),
      sumInner b (fun σ => G.add (K₁ σ) (K₂ σ)) γ =
        G.add (sumInner b K₁ γ) (sumInner b K₂ γ)
  | _, _, _, .one _ _ => rfl
  | _, K₁, K₂, .cons d x rest => by
    simp only [sumInner, sumPrefix_add_K, sumInner_add_K b (fun σ => K₁ (.cons d x σ))
      (fun σ => K₂ (.cons d x σ)) rest, sgnMul_add_val]
    exact add_four_swap G _ _ _ _

private theorem sumInner_zero_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) :
    ∀ {W : Obj} (γ : Chain Hom W X), sumInner b (fun _ => G.zero) γ = G.zero
  | _, .one _ _ => rfl
  | _, .cons d x rest => by
    simp only [sumInner, sumPrefix_zero_K, sumInner_zero_K b rest, sgnMul_zero_val, G.add_zero]

private theorem sumInner_sgnMul_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) (m : Int) :
    ∀ {W : Obj} (K : Chain Hom W X → G.Carrier) (γ : Chain Hom W X),
      sumInner b (fun σ => sgnMul m G (K σ)) γ = sgnMul m G (sumInner b K γ)
  | _, _, .one _ _ => rfl
  | _, K, .cons d x rest => by
    simp only [sumInner, sumPrefix_sgnMul_K, sumInner_sgnMul_K b m (fun σ => K (.cons d x σ)) rest]
    rw [← sgnMul_add, Int.add_comm d m, sgnMul_add m d, sgnMul_add_val]

private theorem sumInner_neg_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) {W : Obj}
    (K : Chain Hom W X → G.Carrier) (γ : Chain Hom W X) :
    sumInner b (fun σ => G.neg (K σ)) γ = G.neg (sumInner b K γ) :=
  sumInner_sgnMul_K b 1 K γ

private theorem sumSuffix_ext {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} {K₁ K₂ : Chain Hom W Y → G.Carrier}, (∀ σ, K₁ σ = K₂ σ) →
      ∀ (γ : Chain Hom W X), sumSuffix k f K₁ γ = sumSuffix k f K₂ γ
  | _, _, _, hK, .one _ _ => hK _
  | _, _, _, hK, .cons d x rest => by
    simp only [sumSuffix]
    rw [hK, sumSuffix_ext k f (fun σ => hK (.cons d x σ)) rest]

private theorem sumSuffix_add_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} (K₁ K₂ : Chain Hom W Y → G.Carrier) (γ : Chain Hom W X),
      sumSuffix k f (fun σ => G.add (K₁ σ) (K₂ σ)) γ =
        G.add (sumSuffix k f K₁ γ) (sumSuffix k f K₂ γ)
  | _, _, _, .one _ _ => rfl
  | _, K₁, K₂, .cons d x rest => by
    simp only [sumSuffix, sumSuffix_add_K k f (fun σ => K₁ (.cons d x σ))
      (fun σ => K₂ (.cons d x σ)) rest, sgnMul_add_val]
    exact add_four_swap G _ _ _ _

private theorem sumSuffix_zero_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} (γ : Chain Hom W X), sumSuffix k f (fun _ => G.zero) γ = G.zero
  | _, .one _ _ => rfl
  | _, .cons d x rest => by
    simp only [sumSuffix, sumSuffix_zero_K k f rest, sgnMul_zero_val, G.add_zero]

private theorem sumSuffix_sgnMul_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k m : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} (K : Chain Hom W Y → G.Carrier) (γ : Chain Hom W X),
      sumSuffix k f (fun σ => sgnMul m G (K σ)) γ = sgnMul m G (sumSuffix k f K γ)
  | _, _, .one _ _ => rfl
  | _, K, .cons d x rest => by
    simp only [sumSuffix, sumSuffix_sgnMul_K k m f (fun σ => K (.cons d x σ)) rest]
    rw [← sgnMul_add, Int.add_comm (k * d) m, sgnMul_add m (k * d), sgnMul_add_val]

private theorem sumSuffix_neg_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) {W : Obj}
    (K : Chain Hom W Y → G.Carrier) (γ : Chain Hom W X) :
    sumSuffix k f (fun σ => G.neg (K σ)) γ = G.neg (sumSuffix k f K γ) :=
  sumSuffix_sgnMul_K k 1 f K γ

private theorem sumSuffix_add_f {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f₁ f₂ : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} {K : Chain Hom W Y → G.Carrier}, IsSlotAdd K →
      ∀ (γ : Chain Hom W X),
        sumSuffix k (fun {A} σ => (Hom A Y).add (f₁ σ) (f₂ σ)) K γ =
          G.add (sumSuffix k f₁ K γ) (sumSuffix k f₂ K γ)
  | _, _, hK, .one d x => slotAdd_one_add hK (d + k) (f₁ (.one d x)) (f₂ (.one d x))
  | _, K, hK, .cons d x rest => by
    simp only [sumSuffix, slotAdd_one_add hK,
      sumSuffix_add_f k f₁ f₂ (slotAdd_cons hK d x) rest, sgnMul_add_val]
    exact add_four_swap G _ _ _ _

private theorem sumSuffix_zero_f {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) :
    ∀ {W : Obj} {K : Chain Hom W Y → G.Carrier}, IsSlotAdd K →
      ∀ (γ : Chain Hom W X),
        sumSuffix k (fun {A} (_ : Chain Hom A X) => (Hom A Y).zero) K γ = G.zero
  | _, _, hK, .one d _ => slotAdd_one_zero hK (d + k)
  | _, K, hK, .cons d x rest => by
    simp only [sumSuffix, slotAdd_one_zero hK, sumSuffix_zero_f k (slotAdd_cons hK d x) rest,
      sgnMul_zero_val, G.add_zero]

/-! ### Section 4: Multi-additivity of `sumPrefix`, `sumInner`, and `sumSuffix` -/

private theorem sumPrefix_slotAdd_aux {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) {K : Chain Hom W₀ X → G.Carrier} (hK : IsSlotAdd K) :
    ∀ {W : Obj} {bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier},
      (∀ {A B C : Obj} (pre : OptChain Hom W A) (d : Int) (x y : (Hom A B).Carrier)
        (post : OptChain Hom B C),
        bL (prependOpt pre (appendOpt (.one d ((Hom A B).add x y)) post)) =
          (Hom W₀ C).add (bL (prependOpt pre (appendOpt (.one d x) post)))
                         (bL (prependOpt pre (appendOpt (.one d y) post)))) →
      (∀ {A B C : Obj} (pre : OptChain Hom W A) (d : Int) (post : OptChain Hom B C),
        bL (prependOpt pre (appendOpt (.one d (Hom A B).zero) post)) = (Hom W₀ C).zero) →
      IsSlotAdd (fun γ : Chain Hom W X => sumPrefix dAcc K bL γ) := by
  have gAdd : ∀ {W : Obj} (dA : Int) (b1 b2 b3 : ∀ {C}, Chain Hom W C → (Hom W₀ C).Carrier),
      (∀ {C} (σ : Chain Hom W C), b1 σ = (Hom W₀ C).add (b2 σ) (b3 σ)) →
      ∀ (r' : Chain Hom W X),
        sumPrefix dA K b1 r' = G.add (sumPrefix dA K b2 r') (sumPrefix dA K b3 r') := by
    intro W dA b1 b2 b3 hEq r'
    rw [sumPrefix_ext_bL dA K hEq r', sumPrefix_add_bL dA hK b2 b3 r']
  have gZero : ∀ {W : Obj} (dA : Int) (b1 : ∀ {C}, Chain Hom W C → (Hom W₀ C).Carrier),
      (∀ {C} (σ : Chain Hom W C), b1 σ = (Hom W₀ C).zero) →
      ∀ (r' : Chain Hom W X), sumPrefix dA K b1 r' = G.zero :=
    fun dA b1 hEq r' => sumPrefix_zero_bL dA hK b1 hEq r'
  have hNil : ∀ {A B : Obj} (dA : Int) (bL : ∀ {C : Obj}, Chain Hom A C → (Hom W₀ C).Carrier),
      (∀ {A' B' C : Obj} (p' : OptChain Hom A A') (d' : Int) (x y : (Hom A' B').Carrier) (q : OptChain Hom B' C),
        bL (prependOpt p' (appendOpt (.one d' ((Hom A' B').add x y)) q)) =
          (Hom W₀ C).add (bL (prependOpt p' (appendOpt (.one d' x) q)))
                         (bL (prependOpt p' (appendOpt (.one d' y) q)))) →
      (∀ {A' B' C : Obj} (p' : OptChain Hom A A') (d' : Int) (q : OptChain Hom B' C),
        bL (prependOpt p' (appendOpt (.one d' (Hom A' B').zero) q)) = (Hom W₀ C).zero) →
      ∀ (d : Int) (post : OptChain Hom B X),
        (∀ x y : (Hom A B).Carrier,
          sumPrefix dA K bL (appendOpt (.one d ((Hom A B).add x y)) post) =
            G.add (sumPrefix dA K bL (appendOpt (.one d x) post))
                  (sumPrefix dA K bL (appendOpt (.one d y) post))) ∧
        sumPrefix dA K bL (appendOpt (.one d (Hom A B).zero) post) = G.zero := by
    intro A B dA bL hba hbz d post
    cases post with
    | nil =>
      constructor
      · intro x y
        simp only [appendOpt, sumPrefix]
        have h1 := hba (.nil A) d x y (.nil X)
        simp only [prependOpt, appendOpt] at h1
        rw [h1]; exact slotAdd_one_add hK _ _ _
      · simp only [appendOpt, sumPrefix]
        have h1 := hbz (.nil A) d (.nil X)
        simp only [prependOpt, appendOpt] at h1
        rw [h1]; exact slotAdd_one_zero hK _
    | some rest =>
      constructor
      · intro x y
        simp only [appendOpt, chainAppend, sumPrefix]
        have h1 := hba (.nil A) d x y (.nil B)
        simp only [prependOpt, appendOpt] at h1
        have h2 : ∀ {C} (σ : Chain Hom B C),
            bL (.cons d ((Hom A B).add x y) σ) =
              (Hom W₀ C).add (bL (.cons d x σ)) (bL (.cons d y σ)) := by
          intro C σ; have h := hba (.nil A) d x y (.some σ); simp only [prependOpt, appendOpt, chainAppend] at h; exact h
        rw [h1, slotAdd_cons_head_add hK, gAdd (dA + d) _ _ _ h2 rest]
        exact add_four_swap G _ _ _ _
      · simp only [appendOpt, chainAppend, sumPrefix]
        have h1 := hbz (.nil A) d (.nil B)
        simp only [prependOpt, appendOpt] at h1
        have h2 : ∀ {C} (σ : Chain Hom B C), bL (.cons d (Hom A B).zero σ) = (Hom W₀ C).zero := by
          intro C σ; have h := hbz (.nil A) d (.some σ); simp only [prependOpt, appendOpt, chainAppend] at h; exact h
        rw [h1, slotAdd_cons_head_zero hK, gZero (dA + d) _ h2 rest, G.add_zero]
  have hAux : ∀ {W A B : Obj} (pre : OptChain Hom W A)
      (dA : Int) (bL : ∀ {C : Obj}, Chain Hom W C → (Hom W₀ C).Carrier),
      (∀ {A' B' C : Obj} (p : OptChain Hom W A') (d : Int) (x y : (Hom A' B').Carrier) (q : OptChain Hom B' C),
        bL (prependOpt p (appendOpt (.one d ((Hom A' B').add x y)) q)) =
          (Hom W₀ C).add (bL (prependOpt p (appendOpt (.one d x) q)))
                         (bL (prependOpt p (appendOpt (.one d y) q)))) →
      (∀ {A' B' C : Obj} (p : OptChain Hom W A') (d : Int) (q : OptChain Hom B' C),
        bL (prependOpt p (appendOpt (.one d (Hom A' B').zero) q)) = (Hom W₀ C).zero) →
      ∀ (d : Int) (post : OptChain Hom B X),
        (∀ x y : (Hom A B).Carrier,
          sumPrefix dA K bL (prependOpt pre (appendOpt (.one d ((Hom A B).add x y)) post)) =
            G.add (sumPrefix dA K bL (prependOpt pre (appendOpt (.one d x) post)))
                  (sumPrefix dA K bL (prependOpt pre (appendOpt (.one d y) post)))) ∧
        sumPrefix dA K bL (prependOpt pre (appendOpt (.one d (Hom A B).zero) post)) = G.zero := by
    intro W A B pre
    cases pre with
    | nil =>
      intro dA bL hba hbz d post
      exact hNil dA bL hba hbz d post
    | some p =>
      induction p with
      | one d₁ f₁ =>
        intro dA bL hba hbz d post
        have hConsAdd : ∀ {A' B' C : Obj} (p' : OptChain Hom _ A') (d' : Int)
            (x y : (Hom A' B').Carrier) (q : OptChain Hom B' C),
            bL (.cons d₁ f₁ (prependOpt p' (appendOpt (.one d' ((Hom A' B').add x y)) q))) =
              (Hom W₀ C).add (bL (.cons d₁ f₁ (prependOpt p' (appendOpt (.one d' x) q))))
                             (bL (.cons d₁ f₁ (prependOpt p' (appendOpt (.one d' y) q)))) := by
          intro A' B' C p' d' x y q
          rw [prependOpt_cons, prependOpt_cons, prependOpt_cons]
          exact hba _ d' x y q
        have hConsZero : ∀ {A' B' C : Obj} (p' : OptChain Hom _ A') (d' : Int) (q : OptChain Hom B' C),
            bL (.cons d₁ f₁ (prependOpt p' (appendOpt (.one d' (Hom A' B').zero) q))) = (Hom W₀ C).zero := by
          intro A' B' C p' d' q
          rw [prependOpt_cons]
          exact hbz _ d' q
        have hT := hNil (dA + d₁) (fun σ => bL (.cons d₁ f₁ σ)) hConsAdd hConsZero d post
        constructor
        · intro x y
          simp only [prependOpt, chainAppend, sumPrefix]
          have h1 := (slotAdd_cons hK (dA + d₁ + 1) (bL (.one d₁ f₁))).1 (.nil _) d x y post
          simp only [prependOpt] at h1
          rw [h1, hT.1 x y]
          exact add_four_swap G _ _ _ _
        · simp only [prependOpt, chainAppend, sumPrefix]
          have h1 := (slotAdd_cons hK (dA + d₁ + 1) (bL (.one d₁ f₁))).2 (.nil _) d post
          simp only [prependOpt] at h1
          rw [h1, hT.2, G.add_zero]
      | cons d₁ f₁ pr ihp =>
        intro dA bL hba hbz d post
        have hConsAdd : ∀ {A' B' C : Obj} (p' : OptChain Hom _ A') (d' : Int)
            (x y : (Hom A' B').Carrier) (q : OptChain Hom B' C),
            bL (.cons d₁ f₁ (prependOpt p' (appendOpt (.one d' ((Hom A' B').add x y)) q))) =
              (Hom W₀ C).add (bL (.cons d₁ f₁ (prependOpt p' (appendOpt (.one d' x) q))))
                             (bL (.cons d₁ f₁ (prependOpt p' (appendOpt (.one d' y) q)))) := by
          intro A' B' C p' d' x y q
          rw [prependOpt_cons, prependOpt_cons, prependOpt_cons]
          exact hba _ d' x y q
        have hConsZero : ∀ {A' B' C : Obj} (p' : OptChain Hom _ A') (d' : Int) (q : OptChain Hom B' C),
            bL (.cons d₁ f₁ (prependOpt p' (appendOpt (.one d' (Hom A' B').zero) q))) = (Hom W₀ C).zero := by
          intro A' B' C p' d' q
          rw [prependOpt_cons]
          exact hbz _ d' q
        have ih := ihp (dA + d₁) (fun σ => bL (.cons d₁ f₁ σ)) hConsAdd hConsZero d post
        simp only [prependOpt] at ih
        constructor
        · intro x y
          simp only [prependOpt, chainAppend, sumPrefix]
          have h1 := (slotAdd_cons hK (dA + d₁ + 1) (bL (.one d₁ f₁))).1 (.some pr) d x y post
          simp only [prependOpt] at h1
          rw [h1, ih.1 x y]
          exact add_four_swap G _ _ _ _
        · simp only [prependOpt, chainAppend, sumPrefix]
          have h1 := (slotAdd_cons hK (dA + d₁ + 1) (bL (.one d₁ f₁))).2 (.some pr) d post
          simp only [prependOpt] at h1
          rw [h1, ih.2, G.add_zero]
  intro W bL hbAdd hbZero
  exact ⟨fun pre d x y post => (hAux pre dAcc bL hbAdd hbZero d post).1 x y,
         fun pre d post => (hAux pre dAcc bL hbAdd hbZero d post).2⟩

private theorem sumInner_slotAdd {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    {b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier}
    (hb : ∀ {Y : Obj}, IsMultiAdd (G := fun W => Hom W Y) (fun {W} γ => b (A := W) (B := Y) γ))
    {W : Obj} {K : Chain Hom W X → G.Carrier} (hK : IsSlotAdd K) :
    IsSlotAdd (fun γ : Chain Hom W X => sumInner b K γ) := by
  have hNil : ∀ {A B : Obj} (K' : Chain Hom A X → G.Carrier), IsSlotAdd K' →
      ∀ (d : Int) (post : OptChain Hom B X),
        (∀ x y : (Hom A B).Carrier,
          sumInner b K' (appendOpt (.one d ((Hom A B).add x y)) post) =
            G.add (sumInner b K' (appendOpt (.one d x) post))
                  (sumInner b K' (appendOpt (.one d y) post))) ∧
        sumInner b K' (appendOpt (.one d (Hom A B).zero) post) = G.zero := by
    intro A B K' hK' d post
    cases post with
    | nil =>
      constructor
      · intro x y
        simp only [appendOpt, sumInner]
        have h1 := hb.1 (.nil A) d x y (.nil X)
        simp only [prependOpt, appendOpt] at h1
        rw [h1]; exact slotAdd_one_add hK' _ _ _
      · simp only [appendOpt, sumInner]
        have h1 := hb.2 (.nil A) d (.nil X)
        simp only [prependOpt, appendOpt] at h1
        rw [h1]; exact slotAdd_one_zero hK' _
    | some rest =>
      have hP' := sumPrefix_slotAdd_aux 0 hK' (bL := fun σ => b σ)
        (fun p' d' x y q => hb.1 p' d' x y q) (fun p' d' q => hb.2 p' d' q)
      constructor
      · intro x y
        simp only [appendOpt, chainAppend, sumInner]
        have hP1 := hP'.1 (.nil A) d x y (.some rest)
        simp only [prependOpt, appendOpt, chainAppend] at hP1
        rw [hP1]
        have hI : sumInner b (fun σ => K' (.cons d ((Hom A B).add x y) σ)) rest =
            G.add (sumInner b (fun σ => K' (.cons d x σ)) rest)
                  (sumInner b (fun σ => K' (.cons d y σ)) rest) := by
          rw [← sumInner_add_K]
          exact sumInner_ext b (fun σ => slotAdd_cons_head_add hK' d x y σ) rest
        rw [hI, sgnMul_add_val]
        exact add_four_swap G _ _ _ _
      · simp only [appendOpt, chainAppend, sumInner]
        have hP2 := hP'.2 (.nil A) d (.some rest)
        simp only [prependOpt, appendOpt, chainAppend] at hP2
        rw [hP2]
        have hI : sumInner b (fun σ => K' (.cons d (Hom A B).zero σ)) rest = G.zero := by
          rw [sumInner_ext b (fun σ => slotAdd_cons_head_zero hK' d σ) rest, sumInner_zero_K]
        rw [hI, sgnMul_zero_val, G.add_zero]
  have hAux : ∀ {W A B : Obj} (pre : OptChain Hom W A)
      {K : Chain Hom W X → G.Carrier} (_hK : IsSlotAdd K)
      (d : Int) (post : OptChain Hom B X),
      (∀ x y : (Hom A B).Carrier,
        sumInner b K (prependOpt pre (appendOpt (.one d ((Hom A B).add x y)) post)) =
          G.add (sumInner b K (prependOpt pre (appendOpt (.one d x) post)))
                (sumInner b K (prependOpt pre (appendOpt (.one d y) post)))) ∧
      sumInner b K (prependOpt pre (appendOpt (.one d (Hom A B).zero) post)) = G.zero := by
    intro W A B pre
    cases pre with
    | nil => intro K hK d post; exact hNil K hK d post
    | some p =>
      induction p with
      | one d₁ f₁ =>
        intro K hK d post
        have hP := sumPrefix_slotAdd_aux 0 hK (bL := fun σ => b σ)
          (fun p' d' x y q => hb.1 p' d' x y q) (fun p' d' q => hb.2 p' d' q)
        have hT := hNil (fun σ => K (.cons d₁ f₁ σ)) (slotAdd_cons hK d₁ f₁) d post
        constructor
        · intro x y
          simp only [prependOpt, chainAppend, sumInner]
          have hP1 := hP.1 (.some (.one d₁ f₁)) d x y post
          simp only [prependOpt, chainAppend] at hP1
          rw [hP1, hT.1 x y, sgnMul_add_val]
          exact add_four_swap G _ _ _ _
        · simp only [prependOpt, chainAppend, sumInner]
          have hP2 := hP.2 (.some (.one d₁ f₁)) d post
          simp only [prependOpt, chainAppend] at hP2
          rw [hP2, hT.2, sgnMul_zero_val, G.add_zero]
      | cons d₁ f₁ pr ihp =>
        intro K hK d post
        have hP := sumPrefix_slotAdd_aux 0 hK (bL := fun σ => b σ)
          (fun p' d' x y q => hb.1 p' d' x y q) (fun p' d' q => hb.2 p' d' q)
        have ih := ihp (slotAdd_cons hK d₁ f₁) d post
        simp only [prependOpt] at ih
        constructor
        · intro x y
          simp only [prependOpt, chainAppend, sumInner]
          have hP1 := hP.1 (.some (.cons d₁ f₁ pr)) d x y post
          simp only [prependOpt, chainAppend] at hP1
          rw [hP1, ih.1 x y, sgnMul_add_val]
          exact add_four_swap G _ _ _ _
        · simp only [prependOpt, chainAppend, sumInner]
          have hP2 := hP.2 (.some (.cons d₁ f₁ pr)) d post
          simp only [prependOpt, chainAppend] at hP2
          rw [hP2, ih.2, sgnMul_zero_val, G.add_zero]
  exact ⟨fun pre d x y post => (hAux pre hK d post).1 x y,
         fun pre d post => (hAux pre hK d post).2⟩

private theorem sumSuffix_slotAdd {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) {f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier}
    (hf : IsMultiAdd (G := fun A => Hom A Y) (fun {_A} γ => f γ))
    {W : Obj} {K : Chain Hom W Y → G.Carrier} (hK : IsSlotAdd K) :
    IsSlotAdd (fun γ : Chain Hom W X => sumSuffix k f K γ) := by
  have hNil : ∀ {A B : Obj} (K' : Chain Hom A Y → G.Carrier), IsSlotAdd K' →
      ∀ (d : Int) (post : OptChain Hom B X),
        (∀ x y : (Hom A B).Carrier,
          sumSuffix k f K' (appendOpt (.one d ((Hom A B).add x y)) post) =
            G.add (sumSuffix k f K' (appendOpt (.one d x) post))
                  (sumSuffix k f K' (appendOpt (.one d y) post))) ∧
        sumSuffix k f K' (appendOpt (.one d (Hom A B).zero) post) = G.zero := by
    intro A B K' hK' d post
    cases post with
    | nil =>
      constructor
      · intro x y
        simp only [appendOpt, sumSuffix]
        have h1 := hf.1 (.nil A) d x y (.nil X)
        simp only [prependOpt, appendOpt] at h1
        rw [h1]; exact slotAdd_one_add hK' _ _ _
      · simp only [appendOpt, sumSuffix]
        have h1 := hf.2 (.nil A) d (.nil X)
        simp only [prependOpt, appendOpt] at h1
        rw [h1]; exact slotAdd_one_zero hK' _
    | some rest =>
      constructor
      · intro x y
        simp only [appendOpt, chainAppend, sumSuffix]
        have h1 := hf.1 (.nil A) d x y (.some rest)
        simp only [prependOpt, appendOpt, chainAppend] at h1
        rw [h1, slotAdd_one_add hK']
        have hS : sumSuffix k f (fun σ => K' (.cons d ((Hom A B).add x y) σ)) rest =
            G.add (sumSuffix k f (fun σ => K' (.cons d x σ)) rest)
                  (sumSuffix k f (fun σ => K' (.cons d y σ)) rest) := by
          rw [← sumSuffix_add_K]
          exact sumSuffix_ext k f (fun σ => slotAdd_cons_head_add hK' d x y σ) rest
        rw [hS, sgnMul_add_val]
        exact add_four_swap G _ _ _ _
      · simp only [appendOpt, chainAppend, sumSuffix]
        have h1 := hf.2 (.nil A) d (.some rest)
        simp only [prependOpt, appendOpt, chainAppend] at h1
        rw [h1, slotAdd_one_zero hK']
        have hS : sumSuffix k f (fun σ => K' (.cons d (Hom A B).zero σ)) rest = G.zero := by
          rw [sumSuffix_ext k f (fun σ => slotAdd_cons_head_zero hK' d σ) rest, sumSuffix_zero_K]
        rw [hS, sgnMul_zero_val, G.add_zero]
  have hAux : ∀ {W A B : Obj} (pre : OptChain Hom W A)
      {K : Chain Hom W Y → G.Carrier} (_hK : IsSlotAdd K)
      (d : Int) (post : OptChain Hom B X),
      (∀ x y : (Hom A B).Carrier,
        sumSuffix k f K (prependOpt pre (appendOpt (.one d ((Hom A B).add x y)) post)) =
          G.add (sumSuffix k f K (prependOpt pre (appendOpt (.one d x) post)))
                (sumSuffix k f K (prependOpt pre (appendOpt (.one d y) post)))) ∧
      sumSuffix k f K (prependOpt pre (appendOpt (.one d (Hom A B).zero) post)) = G.zero := by
    intro W A B pre
    cases pre with
    | nil => intro K hK d post; exact hNil K hK d post
    | some p =>
      induction p with
      | one d₁ f₁ =>
        intro K hK d post
        have hDegEq : ∀ {A' : Obj} (u v : (Hom A' B).Carrier),
            chainDeg (appendOpt (.one d u) post) = chainDeg (appendOpt (.one d v) post) := by
          intro A' u v; cases post <;> simp only [appendOpt, chainAppend, chainDeg]
        have hT := hNil (fun σ => K (.cons d₁ f₁ σ)) (slotAdd_cons hK d₁ f₁) d post
        constructor
        · intro x y
          simp only [prependOpt, chainAppend, sumSuffix]
          have h1 := hf.1 (.some (.one d₁ f₁)) d x y post
          simp only [prependOpt, chainAppend] at h1
          rw [h1, slotAdd_one_add hK, hT.1 x y, sgnMul_add_val,
            hDegEq ((Hom _ B).add x y) x, hDegEq y x]
          exact add_four_swap G _ _ _ _
        · simp only [prependOpt, chainAppend, sumSuffix]
          have h1 := hf.2 (.some (.one d₁ f₁)) d post
          simp only [prependOpt, chainAppend] at h1
          rw [h1, slotAdd_one_zero hK, hT.2, sgnMul_zero_val, G.add_zero]
      | cons d₁ f₁ pr ihp =>
        intro K hK d post
        have hDegEq : ∀ {A' : Obj} (u v : (Hom A' B).Carrier),
            chainDeg (appendOpt (.one d u) post) = chainDeg (appendOpt (.one d v) post) := by
          intro A' u v; cases post <;> simp only [appendOpt, chainAppend, chainDeg]
        have ih := ihp (slotAdd_cons hK d₁ f₁) d post
        simp only [prependOpt] at ih
        constructor
        · intro x y
          simp only [prependOpt, chainAppend, sumSuffix]
          have h1 := hf.1 (.some (.cons d₁ f₁ pr)) d x y post
          simp only [prependOpt, chainAppend] at h1
          rw [h1, slotAdd_one_add hK, ih.1 x y, sgnMul_add_val,
            chainDeg_append pr (appendOpt (.one d ((Hom _ B).add x y)) post),
            chainDeg_append pr (appendOpt (.one d x) post),
            chainDeg_append pr (appendOpt (.one d y) post),
            hDegEq ((Hom _ B).add x y) x, hDegEq y x]
          exact add_four_swap G _ _ _ _
        · simp only [prependOpt, chainAppend, sumSuffix]
          have h1 := hf.2 (.some (.cons d₁ f₁ pr)) d post
          simp only [prependOpt, chainAppend] at h1
          rw [h1, slotAdd_one_zero hK, ih.2, sgnMul_zero_val, G.add_zero]
  exact ⟨fun pre d x y post => (hAux pre hK d post).1 x y,
         fun pre d post => (hAux pre hK d post).2⟩

/-! ### Section 5: The 4 Master Bar-Sum Identities -/

private theorem sumSuffix_one_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {W X Y Z : Obj} {G : AbGroup}
    (k₂ k₁ : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier)
    {K : Chain Hom W Z → G.Carrier} (hK : IsSlotAdd K) :
    ∀ {W'' : Obj} (d₀ : Int) (g' : Chain Hom W'' Y → (Hom W Z).Carrier) (r' : Chain Hom W'' X),
      sumSuffix k₁ f (fun τ => K (.one (d₀ + chainDeg τ + k₂) (g' τ))) r' =
        K (.one (d₀ + chainDeg r' + (k₁ + k₂)) (sumSuffix k₁ f g' r'))
  | _, d₀, g', .one d1 u => by
    simp only [sumSuffix, chainDeg]
    have h2 : d₀ + (d1 + k₁) + k₂ = d₀ + d1 + (k₁ + k₂) := by omega
    rw [h2]
  | _, d₀, g', .cons d1 u t => by
    simp only [sumSuffix, chainDeg]
    have h2 : d₀ + (d1 + chainDeg t + k₁) + k₂ = d₀ + (d1 + chainDeg t) + (k₁ + k₂) := by omega
    rw [h2, slotAdd_one_add hK, slotAdd_one_sgnMul hK]
    congr 2
    have h3 := sumSuffix_one_K k₂ k₁ f hK (d₀ + d1) (fun τ => g' (.cons d1 u τ)) t
    have h5 : d₀ + (d1 + chainDeg t) + (k₁ + k₂) = (d₀ + d1) + chainDeg t + (k₁ + k₂) := by omega
    rw [h5, ← h3]
    exact sumSuffix_ext k₁ f (fun τ => by
      have h4 : d₀ + (d1 + chainDeg τ) + k₂ = (d₀ + d1) + chainDeg τ + k₂ := by omega
      rw [h4]) t

/-- Master Lemma 1: Strict associativity of `sumSuffix`. -/
private theorem sumSuffix_comp {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y Z : Obj} {G : AbGroup}
    (k₂ k₁ : Int)
    (g : ∀ {A : Obj}, Chain Hom A Y → (Hom A Z).Carrier)
    (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} {K : Chain Hom W Z → G.Carrier}, IsSlotAdd K →
      ∀ (γ : Chain Hom W X),
        sumSuffix k₁ f (fun σ => sumSuffix k₂ g K σ) γ =
          sumSuffix (k₁ + k₂) (fun τ => sumSuffix k₁ f g τ) K γ
  | _, _, _, .one d x => by
    simp only [sumSuffix, Int.add_assoc]
  | W, K, hK, .cons d x rest => by
    simp only [sumSuffix]
    have hExp : sumSuffix k₁ f (fun σ => sumSuffix k₂ g K (.cons d x σ)) rest =
        G.add
          (sumSuffix k₁ f (fun σ => K (.one (d + chainDeg σ + k₂) (g (.cons d x σ)))) rest)
          (sgnMul (k₂ * d) G (sumSuffix k₁ f (fun σ => sumSuffix k₂ g (fun τ => K (.cons d x τ)) σ) rest)) := by
      rw [← sumSuffix_sgnMul_K, ← sumSuffix_add_K]
      exact sumSuffix_ext k₁ f (fun _ => rfl) rest
    simp only [sumSuffix] at hExp
    have hdeg1 : d + chainDeg rest + k₁ + k₂ = d + chainDeg rest + (k₁ + k₂) := by omega
    rw [hExp, sumSuffix_one_K k₂ k₁ f hK d (fun τ => g (.cons d x τ)) rest,
      sumSuffix_comp k₂ k₁ g f (slotAdd_cons hK d x) rest,
      sgnMul_add_val, ← G.add_assoc, ← slotAdd_one_sgnMul hK, hdeg1, ← slotAdd_one_add hK,
      ← sgnMul_add, ← Int.add_mul]

/-- Auxiliary tail sum for `sumInner_sumInner`. -/
private def sumPrefixTail {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (K : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj}, (∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) → Chain Hom W X → G.Carrier
  | _, _, .one _ _ => G.zero
  | _, bL, .cons d x rest =>
    G.add
      (sgnMul (dAcc + d + 1) G
        (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bL (.one d x)) σ)) rest))
      (sumPrefixTail (dAcc + d) b K (fun σ => bL (.cons d x σ)) rest)

private theorem sumPrefix_sumInner_eq {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (dAcc : Int) (K : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj} (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc (fun σ => sumInner b K σ) bL γ =
        G.add
          (sumPrefix dAcc (fun σ => sumPrefix 0 K b σ) bL γ)
          (sumPrefixTail dAcc b K bL γ)
  | _, _, .one d x => by
    simp only [sumPrefix, sumInner, sumPrefixTail, G.add_zero]
    have h : (0 : Int) + (dAcc + d + 1) + 1 = dAcc + d + 1 + 1 := by omega
    rw [h]
  | _, bL, .cons d x rest => by
    simp only [sumPrefix, sumInner, sumPrefixTail,
      sumPrefix_sumInner_eq b (dAcc + d) K (fun σ => bL (.cons d x σ)) rest]
    exact add_four_swap G _ _ _ _

private theorem sumPrefix_eq_sumPrefixShift {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup} :
    ∀ {W : Obj} (dAcc d₂ s₂ : Int), dAcc + 1 = d₂ + s₂ →
      ∀ (K : Chain Hom W₀ X → G.Carrier)
        (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
        sumPrefix dAcc K bL γ = sumPrefixShift d₂ s₂ K bL γ
  | _, dAcc, d₂, s₂, h, K, bL, .one d x => by
    simp only [sumPrefix, sumPrefixShift]
    have h' : dAcc + d + 1 = d₂ + d + s₂ := by omega
    rw [h']
  | _, dAcc, d₂, s₂, h, K, bL, .cons d x rest => by
    simp only [sumPrefix, sumPrefixShift]
    have h' : dAcc + d + 1 = d₂ + d + s₂ := by omega
    rw [h', sumPrefix_eq_sumPrefixShift (dAcc + d) (d₂ + d) s₂ (by omega) K
      (fun σ => bL (.cons d x σ)) rest]

private theorem sumPrefix_sumPrefix_eq {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) :
    ∀ {W : Obj} (dAcc : Int) {K : Chain Hom W₀ X → G.Carrier}, IsSlotAdd K →
      ∀ (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
        sumPrefix dAcc (fun σ => sumPrefix 0 K b σ) bL γ =
          sumPrefixShift dAcc 2 K (fun {_B} σ => sumPrefix dAcc b bL σ) γ := by
  intro W dAcc K hK bL γ
  induction γ generalizing dAcc with
  | one d x =>
    simp only [sumPrefix, sumPrefixShift]
    have h : (0 : Int) + (dAcc + d + 1) + 1 = dAcc + d + 2 := by omega
    rw [h]
  | cons d x rest ih =>
    simp only [sumPrefix, sumPrefixShift]
    have h0 : (0 : Int) + (dAcc + d + 1) + 1 = dAcc + d + 2 := by omega
    rw [h0, ih (dAcc + d) hK (fun σ => bL (.cons d x σ)), G.add_assoc]
    congr 1
    -- Convert `sumPrefix (0 + (dAcc + d + 1)) K (b ∘ cons _ (bL (.one d x))) rest` to `sumPrefixShift (dAcc + d) 2`
    have h1 : (0 : Int) + (dAcc + d + 1) = (dAcc + d) + 1 := by omega
    rw [h1, sumPrefix_eq_sumPrefixShift ((dAcc + d) + 1) (dAcc + d) 2 (by omega),
      ← sumPrefixShift_add_bL (dAcc + d) 2 hK]

private theorem sumPrefixShift_shift_eq {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup} :
    ∀ {W : Obj} (d₁ s₁ d₂ s₂ : Int), d₁ + s₁ = d₂ + s₂ →
      ∀ (K : Chain Hom W₀ X → G.Carrier)
        (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
        sumPrefixShift d₁ s₁ K bL γ = sumPrefixShift d₂ s₂ K bL γ
  | _, d₁, s₁, d₂, s₂, h, K, bL, .one d x => by
    simp only [sumPrefixShift]
    have h' : d₁ + d + s₁ = d₂ + d + s₂ := by omega
    rw [h']
  | _, d₁, s₁, d₂, s₂, h, K, bL, .cons d x rest => by
    simp only [sumPrefixShift]
    have h' : d₁ + d + s₁ = d₂ + d + s₂ := by omega
    rw [h', sumPrefixShift_shift_eq (d₁ + d) s₁ (d₂ + d) s₂ (by omega) K
      (fun σ => bL (.cons d x σ)) rest]

private theorem sumPrefix_sumPrefix_b_eq {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ W₁ X : Obj} {G : AbGroup} :
    ∀ {W : Obj} (dAcc d₀ : Int) {K : Chain Hom W₀ X → G.Carrier}, IsSlotAdd K →
      ∀ (bL : ∀ {B : Obj}, Chain Hom W₁ B → (Hom W₀ B).Carrier)
        (bP : ∀ {B : Obj}, Chain Hom W B → (Hom W₁ B).Carrier) (γ : Chain Hom W X),
        sumPrefix d₀ (fun σ => sumPrefix dAcc K bL σ) bP γ =
          sumPrefixShift dAcc (d₀ + 2) K (fun {_B} σ => sumPrefix d₀ bL bP σ) γ
  | _, dAcc, d₀, _, _, _, _, .one d x => by
    simp only [sumPrefix, sumPrefixShift]
    have h : dAcc + (d₀ + d + 1) + 1 = dAcc + d + (d₀ + 2) := by omega
    rw [h]
  | _, dAcc, d₀, K, hK, bL, bP, .cons d x rest => by
    simp only [sumPrefix, sumPrefixShift]
    have h0 : dAcc + (d₀ + d + 1) + 1 = dAcc + d + (d₀ + 2) := by omega
    rw [h0, sumPrefix_sumPrefix_b_eq dAcc (d₀ + d) hK bL (fun σ => bP (.cons d x σ)) rest, G.add_assoc]
    congr 1
    rw [sumPrefix_eq_sumPrefixShift (dAcc + (d₀ + d + 1)) (dAcc + d) (d₀ + 2) (by omega),
      sumPrefixShift_shift_eq dAcc (d₀ + d + 2) (dAcc + d) (d₀ + 2) (by omega),
      ← sumPrefixShift_add_bL (dAcc + d) (d₀ + 2) hK]

private theorem sumPrefixTail_add_sumInner_sumPrefix {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) :
    ∀ {W : Obj} (dAcc : Int) {K : Chain Hom W₀ X → G.Carrier}, IsSlotAdd K →
      ∀ (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
        G.add (sumPrefixTail dAcc b K bL γ)
              (sgnMul dAcc G (sumInner b (fun σ => sumPrefix dAcc K bL σ) γ)) =
          sumPrefixShift dAcc 2 K (fun {B} σ => sgnMul dAcc (Hom W₀ B) (sumInner b bL σ)) γ := by
  intro W dAcc K hK bL γ
  induction γ generalizing dAcc with
  | one d x =>
    simp only [sumPrefixTail, sumInner, sumPrefix, sumPrefixShift, G.zero_add]
    have h : dAcc + (d + 1) + 1 = dAcc + d + 2 := by omega
    rw [h, slotAdd_one_sgnMul hK]
  | cons d x rest ih =>
    simp only [sumPrefixTail, sumInner, sumPrefixShift]
    have hSplit : sumInner b (fun σ => sumPrefix dAcc K bL (.cons d x σ)) rest =
        G.add
          (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bL (.one d x)) σ)) rest)
          (sumInner b (fun σ => sumPrefix (dAcc + d) K (fun τ => bL (.cons d x τ)) σ) rest) := by
      rw [← sumInner_add_K]
      exact sumInner_ext b (fun _ => rfl) rest
    rw [hSplit, sgnMul_add_val, sgnMul_add_val, sgnMul_add_val, ← sgnMul_add, ← sgnMul_add]
    have hCancel : G.add
        (sgnMul (dAcc + d + 1) G (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bL (.one d x)) σ)) rest))
        (sgnMul (dAcc + d) G (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bL (.one d x)) σ)) rest)) = G.zero := by
      rw [sgnMul_add_one, neg_add_cancel_left]
    have hPref := sumPrefix_sumPrefix_b_eq dAcc 0 hK bL b (.cons d x rest)
    have hZeroTwo : (0 : Int) + 2 = 2 := rfl
    rw [hZeroTwo] at hPref
    rw [hPref, ← sumPrefixShift_sgnMul_bL dAcc 2 dAcc hK]
    have hRearr : ∀ (A tail P B I : G.Carrier),
        G.add (G.add A tail) (G.add P (G.add B I)) =
          G.add P (G.add (G.add A B) (G.add tail I)) := by
      intro A tail P B I
      calc G.add (G.add A tail) (G.add P (G.add B I))
          = G.add P (G.add (G.add A tail) (G.add B I)) := by
            rw [G.add_comm P (G.add B I), ← G.add_assoc, G.add_comm _ P]
        _ = G.add P (G.add (G.add A B) (G.add tail I)) := by
            rw [add_four_swap]
    rw [hRearr, hCancel, G.zero_add, ih (dAcc + d) hK (fun τ => bL (.cons d x τ))]
    simp only [sumPrefixShift, G.add_assoc]
    congr 1
    · simp only [sumPrefix]
      have h0 : (0 : Int) + d + 1 = d + 1 := by omega
      rw [h0]
    · rw [← sumPrefixShift_add_bL (dAcc + d) 2 hK]
      apply sumPrefixShift_ext_bL (dAcc + d) 2 K _ rest
      intro B σ
      simp only [sgnMul_add_val]
      rw [← sgnMul_add]

/-- Master Lemma 2: `sumInner C.b` squares to zero on any slot-additive map. -/
private theorem sumInner_sumInner {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (C : AInfCat Obj Hom) :
    ∀ {W : Obj} {K : Chain Hom W X → G.Carrier}, IsSlotAdd K →
      ∀ (γ : Chain Hom W X), sumInner C.b (fun σ => sumInner C.b K σ) γ = G.zero
  | _, _, hK, .one d x => by
    simp only [sumInner]
    have hS : C.b (.one (d + 1) (C.b (.one d x))) = (Hom _ _).zero := C.stasheff (.one d x)
    rw [hS, slotAdd_one_zero hK]
  | _, K, hK, .cons d x rest => by
    simp only [sumInner]
    rw [sumPrefix_sumInner_eq C.b 0 K C.b (.cons d x rest),
      sumPrefix_sumPrefix_eq C.b 0 hK C.b (.cons d x rest)]
    have hSplit : sumInner C.b (fun σ => sumInner C.b K (.cons d x σ)) rest =
        G.add
          (sumInner C.b (fun σ => sumPrefix 0 K C.b (.cons d x σ)) rest)
          (sgnMul d G (sumInner C.b (fun σ => sumInner C.b (fun τ => K (.cons d x τ)) σ) rest)) := by
      rw [← sumInner_sgnMul_K, ← sumInner_add_K]
      exact sumInner_ext C.b (fun _ => rfl) rest
    simp only [sumInner] at hSplit
    rw [hSplit, sumInner_sumInner C (slotAdd_cons hK d x) rest, sgnMul_zero_val, G.add_zero]
    have hSplit2 : sumInner C.b (fun σ => sumPrefix 0 K C.b (.cons d x σ)) rest =
        G.add
          (sumInner C.b (fun σ => K (.cons (0 + d + 1) (C.b (.one d x)) σ)) rest)
          (sumInner C.b (fun σ => sumPrefix (0 + d) K (fun τ => C.b (.cons d x τ)) σ) rest) := by
      rw [← sumInner_add_K]
      exact sumInner_ext C.b (fun _ => rfl) rest
    rw [hSplit2, sgnMul_add_val]
    simp only [sumPrefixTail]
    have h0d : (0 : Int) + d = d := by omega
    have hCancel : G.add
        (sgnMul (0 + d + 1) G (sumInner C.b (fun σ => K (.cons (0 + d + 1) (C.b (.one d x)) σ)) rest))
        (sgnMul d G (sumInner C.b (fun σ => K (.cons (0 + d + 1) (C.b (.one d x)) σ)) rest)) = G.zero := by
      rw [h0d, sgnMul_add_one, neg_add_cancel_left]
    have hRearr : ∀ (P A tail B I : G.Carrier),
        G.add (G.add P (G.add A tail)) (G.add B I) =
          G.add P (G.add (G.add A B) (G.add tail I)) := by
      intro P A tail B I
      calc G.add (G.add P (G.add A tail)) (G.add B I)
          = G.add P (G.add (G.add A tail) (G.add B I)) := G.add_assoc _ _ _
        _ = G.add P (G.add (G.add A B) (G.add tail I)) := by rw [add_four_swap]
    rw [hRearr, hCancel, G.zero_add]
    have hTail := sumPrefixTail_add_sumInner_sumPrefix C.b (0 + d) hK (fun τ => C.b (.cons d x τ)) rest
    have hTail' : G.add
        (sumPrefixTail (0 + d) C.b K (fun τ => C.b (.cons d x τ)) rest)
        (sgnMul d G (sumInner C.b (fun σ => sumPrefix (0 + d) K (fun τ => C.b (.cons d x τ)) σ) rest)) =
        sumPrefixShift (0 + d) 2 K (fun {B} σ => sgnMul d (Hom _ B) (sumInner C.b (fun τ => C.b (.cons d x τ)) σ)) rest := by
      rw [h0d] at hTail ⊢
      exact hTail
    rw [hTail']
    simp only [sumPrefixShift, G.add_assoc]
    have hHead : sumPrefix 0 C.b C.b (.one d x) = (Hom _ _).zero := by
      simp only [sumPrefix]
      rw [h0d]
      exact C.stasheff (.one d x)
    rw [hHead, slotAdd_cons_head_zero hK, G.zero_add, ← sumPrefixShift_add_bL (0 + d) 2 hK]
    apply sumPrefixShift_zero_bL (0 + d) 2 hK
    intro B σ
    exact C.stasheff (.cons d x σ)

private theorem sumPrefix_one_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X Y : Obj} {G : AbGroup}
    {K : Chain Hom W₀ Y → G.Carrier} (hK : IsSlotAdd K) (d₀ k : Int) :
    ∀ {W W' : Obj} (dA : Int) (f' : Chain Hom W X → (Hom W₀ Y).Carrier)
      (bL : ∀ {B : Obj}, Chain Hom W' B → (Hom W B).Carrier) (r : Chain Hom W' X),
      sumPrefix dA (fun σ => K (.one (d₀ + chainDeg σ + k) (f' σ))) bL r =
        K (.one (d₀ + (dA + chainDeg r) + (k + 1)) (sumPrefix dA f' bL r))
  | _, _, dA, f', bL, .one d' y => by
    simp only [sumPrefix, chainDeg]
    have h : d₀ + (dA + d' + 1) + k = d₀ + (dA + d') + (k + 1) := by omega
    rw [h]
  | _, _, dA, f', bL, .cons d' y t => by
    simp only [sumPrefix, chainDeg, slotAdd_one_add hK]
    have h1 : d₀ + (dA + d' + 1 + chainDeg t) + k = d₀ + (dA + (d' + chainDeg t)) + (k + 1) := by omega
    have h2 : d₀ + (dA + d' + chainDeg t) + (k + 1) = d₀ + (dA + (d' + chainDeg t)) + (k + 1) := by omega
    rw [h1, sumPrefix_one_K hK d₀ k (dA + d') f' (fun σ => bL (.cons d' y σ)) t, h2]

private theorem sumInner_one_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    {K : Chain Hom W₀ Y → G.Carrier} (hK : IsSlotAdd K) :
    ∀ {W : Obj} (d₀ k : Int) (f' : Chain Hom W X → (Hom W₀ Y).Carrier) (γ : Chain Hom W X),
      sumInner b (fun σ => K (.one (d₀ + chainDeg σ + k) (f' σ))) γ =
        K (.one (d₀ + chainDeg γ + (k + 1)) (sumInner b f' γ))
  | _, d₀, k, f', .one d x => by
    simp only [sumInner, chainDeg]
    have h : d₀ + (d + 1) + k = d₀ + d + (k + 1) := by omega
    rw [h]
  | _, d₀, k, f', .cons d x rest => by
    simp only [sumInner, chainDeg, slotAdd_one_add hK, slotAdd_one_sgnMul hK]
    congr 1
    · have hP := sumPrefix_one_K hK d₀ k 0 f' b (.cons d x rest)
      simp only [chainDeg] at hP
      have h0 : d₀ + (0 + (d + chainDeg rest)) + (k + 1) = d₀ + (d + chainDeg rest) + (k + 1) := by omega
      rw [h0] at hP
      exact hP
    · congr 1
      have hI := sumInner_one_K b hK (d₀ + d) k (fun σ => f' (.cons d x σ)) rest
      have h1 : d₀ + d + chainDeg rest + (k + 1) = d₀ + (d + chainDeg rest) + (k + 1) := by omega
      rw [h1] at hI
      rw [← hI]
      apply sumInner_ext b _ rest
      intro σ
      have h2 : d₀ + (d + chainDeg σ) + k = d₀ + d + chainDeg σ + k := by omega
      rw [h2]

private theorem sumPrefix_sumSuffix {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier)
    {K : Chain Hom W₀ Y → G.Carrier} (hK : IsSlotAdd K) :
    ∀ {W : Obj} (dAcc : Int) (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      G.add
        (sgnMul (k * dAcc) G (sumSuffix k f (fun σ => sumPrefix dAcc K bL σ) γ))
        (G.neg (sgnMul k G (sumPrefix dAcc (fun σ => sumSuffix k f K σ) bL γ))) =
      K (.one (dAcc + chainDeg γ + (k + 1))
        ((Hom W₀ Y).add
          (sgnMul (k * dAcc) (Hom W₀ Y) (sumSuffix k f bL γ))
          ((Hom W₀ Y).neg (sgnMul k (Hom W₀ Y) (sumPrefix dAcc f bL γ)))))
  | _, dAcc, bL, .one d x => by
    simp only [sumSuffix, sumPrefix, chainDeg, slotAdd_one_add hK, slotAdd_one_sgnMul hK,
      slotAdd_one_neg hK]
    have h1 : dAcc + (d + k) + 1 = dAcc + d + (k + 1) := by omega
    have h2 : dAcc + d + 1 + k = dAcc + d + (k + 1) := by omega
    rw [h1, h2]
  | _, dAcc, bL, .cons d x rest => by
    simp only [sumSuffix, sumPrefix, chainDeg]
    have hSplit : sumSuffix k f (fun σ => sumPrefix dAcc K bL (.cons d x σ)) rest =
        G.add
          (sumSuffix k f (fun σ => K (.cons (dAcc + d + 1) (bL (.one d x)) σ)) rest)
          (sumSuffix k f (fun σ => sumPrefix (dAcc + d) K (fun τ => bL (.cons d x τ)) σ) rest) := by
      rw [← sumSuffix_add_K]
      exact sumSuffix_ext k f (fun _ => rfl) rest
    simp only [sumPrefix] at hSplit
    rw [hSplit]
    simp only [sgnMul_add_val, neg_add, ← sgnMul_add]
    have hExp1 : k * dAcc + k * d = k * (dAcc + d) := by rw [Int.mul_add]
    have hExp2 : (k + k * (dAcc + d + 1)) % 2 = (k * (dAcc + d)) % 2 := by
      have heq : k + k * (dAcc + d + 1) = k * (dAcc + d) + 2 * k := by
        rw [Int.mul_add, Int.mul_one]; omega
      rw [heq]; omega
    have hCancel : G.add
        (sgnMul (k * dAcc + k * d) G (sumSuffix k f (fun σ => K (.cons (dAcc + d + 1) (bL (.one d x)) σ)) rest))
        (G.neg (sgnMul (k + k * (dAcc + d + 1)) G (sumSuffix k f (fun σ => K (.cons (dAcc + d + 1) (bL (.one d x)) σ)) rest))) = G.zero := by
      rw [hExp1, sgnMul_mod_eq hExp2, G.add_neg]
    have hRearr : ∀ (A M T B N U : G.Carrier),
        G.add (G.add A (G.add M T)) (G.add (G.add B N) U) =
          G.add (G.add A B) (G.add (G.add M N) (G.add T U)) := by
      intro A M T B N U
      calc G.add (G.add A (G.add M T)) (G.add (G.add B N) U)
          = G.add (G.add A (G.add M T)) (G.add B (G.add N U)) := by rw [G.add_assoc B N U]
        _ = G.add (G.add A B) (G.add (G.add M T) (G.add N U)) := add_four_swap G _ _ _ _
        _ = G.add (G.add A B) (G.add (G.add M N) (G.add T U)) := by rw [add_four_swap G M T N U]
    rw [hRearr, hCancel, G.zero_add, hExp1, sumPrefix_sumSuffix k f hK (dAcc + d) (fun τ => bL (.cons d x τ)) rest]
    have h1 : dAcc + (d + chainDeg rest + k) + 1 = dAcc + (d + chainDeg rest) + (k + 1) := by omega
    have h2 : dAcc + d + 1 + chainDeg rest + k = dAcc + (d + chainDeg rest) + (k + 1) := by omega
    have h3 : dAcc + d + chainDeg rest + (k + 1) = dAcc + (d + chainDeg rest) + (k + 1) := by omega
    rw [h1, h2, h3, ← slotAdd_one_sgnMul hK, ← slotAdd_one_sgnMul hK,
      ← slotAdd_one_neg hK, ← slotAdd_one_add hK, ← slotAdd_one_add hK]
    congr 2
    exact add_four_swap (Hom W₀ Y) _ _ _ _

/-- Master Lemma 3: Commutator of `sumSuffix` and `sumInner`. -/
private theorem sumSuffix_sumInner {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} {K : Chain Hom W Y → G.Carrier}, IsSlotAdd K →
      ∀ (γ : Chain Hom W X),
        G.add
          (sumSuffix k f (fun σ => sumInner b K σ) γ)
          (G.neg (sgnMul k G (sumInner b (fun σ => sumSuffix k f K σ) γ))) =
        sumSuffix (k + 1)
          (fun {A} τ => (Hom A Y).add (sumSuffix k f b τ)
            ((Hom A Y).neg (sgnMul k (Hom A Y) (sumInner b f τ)))) K γ
  | W, K, hK, .one d x => by
    simp only [sumSuffix, sumInner, slotAdd_one_add hK, slotAdd_one_neg hK,
      slotAdd_one_sgnMul hK]
    have h1 : d + k + 1 = d + (k + 1) := by omega
    have h2 : d + 1 + k = d + (k + 1) := by omega
    rw [h1, h2]
  | W, K, hK, .cons d x rest => by
    simp only [sumSuffix, sumInner]
    have hSplit1 : sumSuffix k f (fun σ => sumInner b K (.cons d x σ)) rest =
        G.add
          (sumSuffix k f (fun σ => sumPrefix 0 K b (.cons d x σ)) rest)
          (sgnMul d G (sumSuffix k f (fun σ => sumInner b (fun τ => K (.cons d x τ)) σ) rest)) := by
      rw [← sumSuffix_sgnMul_K, ← sumSuffix_add_K]
      exact sumSuffix_ext k f (fun _ => rfl) rest
    simp only [sumInner] at hSplit1
    have hSplit2 : sumInner b (fun σ => sumSuffix k f K (.cons d x σ)) rest =
        G.add
          (sumInner b (fun σ => K (.one (d + chainDeg σ + k) (f (.cons d x σ)))) rest)
          (sgnMul (k * d) G (sumInner b (fun σ => sumSuffix k f (fun τ => K (.cons d x τ)) σ) rest)) := by
      rw [← sumInner_sgnMul_K, ← sumInner_add_K]
      exact sumInner_ext b (fun _ => rfl) rest
    simp only [sumSuffix] at hSplit2
    rw [hSplit1, hSplit2]
    simp only [sgnMul_add_val, neg_add, ← sgnMul_add]
    have hRearr : ∀ (A1 A2 A3 B1 B2 B3 : G.Carrier),
        G.add (G.add A1 (G.add A2 A3)) (G.add B1 (G.add B2 B3)) =
          G.add (G.add (G.add (G.add A1 A2) B1) B2) (G.add A3 B3) := by
      intro A1 A2 A3 B1 B2 B3
      calc G.add (G.add A1 (G.add A2 A3)) (G.add B1 (G.add B2 B3))
          = G.add (G.add (G.add A1 A2) A3) (G.add (G.add B1 B2) B3) := by
            rw [G.add_assoc A1 A2 A3, G.add_assoc B1 B2 B3]
        _ = G.add (G.add (G.add A1 A2) (G.add B1 B2)) (G.add A3 B3) := add_four_swap G _ _ _ _
        _ = G.add (G.add (G.add (G.add A1 A2) B1) B2) (G.add A3 B3) := by
            rw [G.add_assoc (G.add A1 A2) B1 B2]
    rw [hRearr]
    congr 1
    · have hPS := sumPrefix_sumSuffix k f hK 0 b (.cons d x rest)
      have hMul0 : k * (0 : Int) = 0 := Int.mul_zero k
      rw [hMul0, sgnMul_zero, sgnMul_zero] at hPS
      have hA1A2 : G.add
          (K (.one (d + chainDeg rest + k + 1) (b (.one (d + chainDeg rest + k) (f (.cons d x rest))))))
          (sgnMul (k * d) G (sumSuffix k f (fun σ => sumPrefix 0 K b (.cons d x σ)) rest)) =
          sumSuffix k f (fun σ => sumPrefix 0 K b σ) (.cons d x rest) := by
        simp only [sumSuffix, sumPrefix]
        have h0 : (0 : Int) + (d + chainDeg rest + k) + 1 = d + chainDeg rest + k + 1 := by omega
        rw [h0]
      rw [hA1A2, hPS, sumInner_one_K b hK d k (fun σ => f (.cons d x σ)) rest]
      simp only [chainDeg]
      have h0 : (0 : Int) + (d + chainDeg rest) + (k + 1) = d + chainDeg rest + (k + 1) := by omega
      rw [h0, ← slotAdd_one_sgnMul hK, ← slotAdd_one_neg hK, ← slotAdd_one_add hK]
      congr 2
      simp only [sumSuffix]
      exact (Hom W Y).add_assoc _ _ _
    · have hE1 : k * d + d = (k + 1) * d := by rw [Int.add_mul, Int.one_mul]
      have hE2 : k + (d + k * d) = (k + 1) * d + k := by
        rw [Int.add_mul, Int.one_mul]; omega
      rw [hE1, hE2, sgnMul_add ((k + 1) * d) k, ← sgnMul_neg_val, ← sgnMul_add_val,
        sumSuffix_sumInner b k f (slotAdd_cons hK d x) rest]

private theorem sumPrefix_append {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X Z : Obj} {G : AbGroup} :
    ∀ {W : Obj} (dAcc : Int) (K : Chain Hom W₀ Z → G.Carrier)
      (bL : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier)
      (γ : Chain Hom W X) (α : Chain Hom X Z),
      sumPrefix dAcc K bL (chainAppend γ α) =
        G.add
          (sumPrefix dAcc (fun σ => K (chainAppend σ α)) bL γ)
          (sumPrefix (dAcc + chainDeg γ) K (fun τ => bL (chainAppend γ τ)) α)
  | _, _, _, _, .one _ _, _ => rfl
  | _, dAcc, K, bL, .cons d x rest, α => by
    simp only [chainAppend, sumPrefix, chainDeg,
      sumPrefix_append (dAcc + d) K (fun τ => bL (.cons d x τ)) rest α,
      Int.add_assoc, G.add_assoc]

private def sumStraddle {Obj : Type} {Hom : Obj → Obj → AbGroup} {Z : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) :
    ∀ {W X : Obj}, (Chain Hom W Z → G.Carrier) → Chain Hom W X → Chain Hom X Z → G.Carrier
  | _, _, K, .one d x, α => sumPrefix d K (fun τ => b (.cons d x τ)) α
  | _, _, K, .cons d x rest, α =>
    G.add
      (sumPrefix (d + chainDeg rest) K (fun τ => b (.cons d x (chainAppend rest τ))) α)
      (sgnMul d G (sumStraddle b (fun σ => K (.cons d x σ)) rest α))

/-- Master Lemma 4: Decomposition of `sumInner b K (chainAppend γ α)`. -/
private theorem sumInner_append {Obj : Type} {Hom : Obj → Obj → AbGroup} {Z : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) :
    ∀ {W X : Obj} (K : Chain Hom W Z → G.Carrier) (γ : Chain Hom W X) (α : Chain Hom X Z),
      sumInner b K (chainAppend γ α) =
        G.add
          (sumInner b (fun σ => K (chainAppend σ α)) γ)
          (G.add
            (sumStraddle b K γ α)
            (sgnMul (chainDeg γ) G (sumInner b (fun σ => K (chainAppend γ σ)) α)))
  | _, _, K, .one d x, α => by
    simp only [chainAppend, sumInner, sumPrefix, sumStraddle, chainDeg, Int.zero_add, G.add_assoc]
  | _, _, K, .cons d x rest, α => by
    simp only [chainAppend, sumInner, sumStraddle, chainDeg]
    have hP := sumPrefix_append 0 K b (.cons d x rest) α
    simp only [chainAppend, chainDeg, Int.zero_add] at hP
    rw [hP, sumInner_append b (fun σ => K (.cons d x σ)) rest α,
      sgnMul_add_val, sgnMul_add_val, ← sgnMul_add]
    calc G.add
          (G.add (sumPrefix 0 (fun σ => K (chainAppend σ α)) b (.cons d x rest))
                 (sumPrefix (d + chainDeg rest) K (fun τ => b (.cons d x (chainAppend rest τ))) α))
          (G.add (sgnMul d G (sumInner b (fun σ => K (.cons d x (chainAppend σ α))) rest))
                 (G.add (sgnMul d G (sumStraddle b (fun σ => K (.cons d x σ)) rest α))
                        (sgnMul (d + chainDeg rest) G (sumInner b (fun σ => K (.cons d x (chainAppend rest σ))) α))))
        = G.add
            (G.add (sumPrefix 0 (fun σ => K (chainAppend σ α)) b (.cons d x rest))
                   (sgnMul d G (sumInner b (fun σ => K (.cons d x (chainAppend σ α))) rest)))
            (G.add (sumPrefix (d + chainDeg rest) K (fun τ => b (.cons d x (chainAppend rest τ))) α)
                   (G.add (sgnMul d G (sumStraddle b (fun σ => K (.cons d x σ)) rest α))
                          (sgnMul (d + chainDeg rest) G (sumInner b (fun σ => K (.cons d x (chainAppend rest σ))) α)))) :=
          add_four_swap G _ _ _ _
      _ = G.add
            (G.add (sumPrefix 0 (fun σ => K (chainAppend σ α)) b (.cons d x rest))
                   (sgnMul d G (sumInner b (fun σ => K (.cons d x (chainAppend σ α))) rest)))
            (G.add (G.add (sumPrefix (d + chainDeg rest) K (fun τ => b (.cons d x (chainAppend rest τ))) α)
                          (sgnMul d G (sumStraddle b (fun σ => K (.cons d x σ)) rest α)))
                   (sgnMul (d + chainDeg rest) G (sumInner b (fun σ => K (.cons d x (chainAppend rest σ))) α))) :=
          congrArg (G.add _) (G.add_assoc _ _ _).symm

/-! ### Section 6: Explicit A-infinity Yoneda DG Model and Strong Deformation Retract -/

private structure YHom {Obj : Type} (CHom : Obj → Obj → AbGroup) (X Y : Obj) where
  fn : ∀ {W : Obj}, Chain CHom W X → (CHom W Y).Carrier
  multiAdd : IsMultiAdd (G := fun W => CHom W Y) (fun {_W} γ => fn γ)

private theorem yHom_ext {Obj : Type} {CHom : Obj → Obj → AbGroup} {X Y : Obj}
    {f g : YHom CHom X Y} (h : ∀ {W : Obj} (γ : Chain CHom W X), f.fn γ = g.fn γ) : f = g := by
  cases f; cases g; congr
  funext W γ
  exact h γ

private def yonedaHomAb {Obj : Type} (CHom : Obj → Obj → AbGroup) (X Y : Obj) : AbGroup where
  Carrier := YHom CHom X Y
  zero :=
    { fn := fun {W} _ => (CHom W Y).zero
      multiAdd := ⟨fun _ _ _ _ _ => ((CHom _ Y).add_zero _).symm, fun _ _ _ => rfl⟩ }
  add f g :=
    { fn := fun {W} γ => (CHom W Y).add (f.fn γ) (g.fn γ)
      multiAdd :=
        ⟨fun pre d x y post => by
          have hf := f.multiAdd.1 pre d x y post
          have hg := g.multiAdd.1 pre d x y post
          dsimp only at hf hg ⊢
          rw [hf, hg]
          exact add_four_swap (CHom _ Y) _ _ _ _,
         fun pre d post => by
          have hf := f.multiAdd.2 pre d post
          have hg := g.multiAdd.2 pre d post
          dsimp only at hf hg ⊢
          rw [hf, hg, (CHom _ Y).add_zero]⟩ }
  neg f :=
    { fn := fun {W} γ => (CHom W Y).neg (f.fn γ)
      multiAdd :=
        ⟨fun pre d x y post => by
          have hf := f.multiAdd.1 pre d x y post
          dsimp only at hf ⊢
          rw [hf, neg_add],
         fun pre d post => by
          have hf := f.multiAdd.2 pre d post
          dsimp only at hf ⊢
          rw [hf, neg_zero]⟩ }
  add_assoc a b c := yHom_ext (fun γ => (CHom _ Y).add_assoc (a.fn γ) (b.fn γ) (c.fn γ))
  zero_add a := yHom_ext (fun γ => (CHom _ Y).zero_add (a.fn γ))
  add_zero a := yHom_ext (fun γ => (CHom _ Y).add_zero (a.fn γ))
  add_comm a b := yHom_ext (fun γ => (CHom _ Y).add_comm (a.fn γ) (b.fn γ))
  add_neg a := yHom_ext (fun γ => (CHom _ Y).add_neg (a.fn γ))

private theorem yHom_sgnMul_fn {Obj : Type} (CHom : Obj → Obj → AbGroup) {X Y W : Obj}
    (k : Int) (f : YHom CHom X Y) (γ : Chain CHom W X) :
    (sgnMul k (yonedaHomAb CHom X Y) f).fn γ = sgnMul k (CHom W Y) (f.fn γ) := by
  unfold sgnMul
  if h : k % 2 = 0 then
    simp [h]
  else
    simp [h, yonedaHomAb]

private def yonedaDiff {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y : Obj} (k : Int) (f : YHom CHom X Y) : YHom CHom X Y where
  fn {W} γ :=
    (CHom W Y).add
      (sumSuffix k f.fn C.b γ)
      ((CHom W Y).neg (sgnMul k (CHom W Y) (sumInner C.b f.fn γ)))
  multiAdd :=
    ⟨fun {W _ _} pre d x y post => by
      have hS := (sumSuffix_slotAdd (G := CHom W Y) k f.multiAdd (isMultiAdd_to_slotAdd (C.b_multiAdd (Y := Y)) W)).1 pre d x y post
      have hI := (sumInner_slotAdd (G := CHom W Y) C.b_multiAdd (isMultiAdd_to_slotAdd f.multiAdd W)).1 pre d x y post
      dsimp only at hS hI ⊢
      rw [hS, hI, sgnMul_add_val, neg_add]
      exact add_four_swap (CHom W Y) _ _ _ _,
     fun {W _ _} pre d post => by
      have hS := (sumSuffix_slotAdd (G := CHom W Y) k f.multiAdd (isMultiAdd_to_slotAdd (C.b_multiAdd (Y := Y)) W)).2 pre d post
      have hI := (sumInner_slotAdd (G := CHom W Y) C.b_multiAdd (isMultiAdd_to_slotAdd f.multiAdd W)).2 pre d post
      dsimp only at hS hI ⊢
      rw [hS, hI, sgnMul_zero_val, neg_zero, (CHom W Y).add_zero]⟩

private def yonedaComp {Obj : Type} {CHom : Obj → Obj → AbGroup}
    {X Y Z : Obj} (_k₂ k₁ : Int) (g : YHom CHom Y Z) (f : YHom CHom X Y) : YHom CHom X Z where
  fn {_W} γ := sumSuffix k₁ f.fn g.fn γ
  multiAdd :=
    ⟨fun {W _ _} pre d x y post =>
      (sumSuffix_slotAdd k₁ f.multiAdd (isMultiAdd_to_slotAdd g.multiAdd W)).1 pre d x y post,
     fun {W _ _} pre d post =>
      (sumSuffix_slotAdd k₁ f.multiAdd (isMultiAdd_to_slotAdd g.multiAdd W)).2 pre d post⟩

private def yonedaIdFn {Obj : Type} (CHom : Obj → Obj → AbGroup) (X : Obj) :
    ∀ {W : Obj}, Chain CHom W X → (CHom W X).Carrier
  | _, .one _ x => x
  | _, .cons _ _ _ => (CHom _ X).zero

private def yonedaId {Obj : Type} (CHom : Obj → Obj → AbGroup) (X : Obj) : YHom CHom X X where
  fn := yonedaIdFn CHom X
  multiAdd := by
    constructor
    · intro W A B pre d x y post
      cases pre with
      | nil =>
        cases post with
        | nil => rfl
        | some _ => exact ((CHom W X).add_zero _).symm
      | some p =>
        cases p <;> exact ((CHom W X).add_zero _).symm
    · intro W A B pre d post
      cases pre with
      | nil =>
        cases post with
        | nil => rfl
        | some _ => rfl
      | some p =>
        cases p <;> rfl

private theorem sumSuffix_yonedaId_right {Obj : Type} {CHom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup} :
    ∀ {W : Obj} {K : Chain CHom W X → G.Carrier}, IsSlotAdd K →
      ∀ (γ : Chain CHom W X), sumSuffix 0 (yonedaIdFn CHom X) K γ = K γ
  | _, _, _, .one d x => by
    simp only [sumSuffix, yonedaIdFn, Int.add_zero]
  | _, K, hK, .cons d x rest => by
    simp only [sumSuffix, yonedaIdFn, slotAdd_one_zero hK, G.zero_add, Int.zero_mul, sgnMul_zero]
    exact sumSuffix_yonedaId_right (slotAdd_cons hK d x) rest

private theorem sumSuffix_yonedaId_left {Obj : Type} {CHom : Obj → Obj → AbGroup} {X Y : Obj}
    (k : Int) (f : YHom CHom X Y) :
    ∀ {W : Obj} (γ : Chain CHom W X), sumSuffix k f.fn (yonedaIdFn CHom Y) γ = f.fn γ
  | _, .one _ _ => rfl
  | W, .cons d x rest => by
    simp only [sumSuffix, yonedaIdFn]
    have hZ : sumSuffix k f.fn (fun _ => (CHom W Y).zero) rest = (CHom W Y).zero :=
      sumSuffix_zero_K k f.fn rest
    rw [hZ, sgnMul_zero_val, (CHom W Y).add_zero]

private theorem sumPrefix_yonedaId {Obj : Type} {CHom : Obj → Obj → AbGroup} {W₀ X : Obj} :
    ∀ {W' : Obj} (dAcc : Int) (bL : ∀ {B : Obj}, Chain CHom W' B → (CHom W₀ B).Carrier)
      (r : Chain CHom W' X),
      sumPrefix dAcc (yonedaIdFn CHom X) bL r = bL r
  | _, _, _, .one _ _ => rfl
  | _, dAcc, bL, .cons d' y t => by
    simp only [sumPrefix, yonedaIdFn, (CHom W₀ X).zero_add]
    exact sumPrefix_yonedaId (dAcc + d') (fun σ => bL (.cons d' y σ)) t

private theorem sumInner_yonedaId {Obj : Type} {CHom : Obj → Obj → AbGroup} {X : Obj}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier) :
    ∀ {W : Obj} (γ : Chain CHom W X), sumInner b (yonedaIdFn CHom X) γ = b γ
  | _, .one _ _ => rfl
  | W, .cons d x rest => by
    change (CHom W X).add
        (sumPrefix 0 (yonedaIdFn CHom X) b (.cons d x rest))
        (sgnMul d (CHom W X) (sumInner b (fun _ => (CHom W X).zero) rest)) = b (.cons d x rest)
    rw [sumPrefix_yonedaId 0 b (.cons d x rest), sumInner_zero_K b rest,
      sgnMul_zero_val, (CHom W X).add_zero]

private def yonedaDG {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom) :
    DGCategory Obj (yonedaHomAb CHom) where
  diff := yonedaDiff C
  diff_add k f g := yHom_ext fun {W} γ => by
    simp only [yonedaDiff, yonedaHomAb]
    rw [sumSuffix_add_f k f.fn g.fn (isMultiAdd_to_slotAdd C.b_multiAdd W) γ,
      sumInner_add_K C.b f.fn g.fn γ, sgnMul_add_val, neg_add]
    exact add_four_swap (CHom W _) _ _ _ _
  diff_zero k := yHom_ext fun {W} γ => by
    simp only [yonedaDiff, yonedaHomAb]
    rw [sumSuffix_zero_f k (isMultiAdd_to_slotAdd C.b_multiAdd W) γ,
      sumInner_zero_K C.b γ, sgnMul_zero_val, neg_zero, (CHom W _).add_zero]
  diff_sq k f := yHom_ext fun {W} γ => by
    simp only [yonedaDiff, yonedaHomAb]
    have hM := sumSuffix_sumInner C.b k f.fn (isMultiAdd_to_slotAdd C.b_multiAdd W) γ
    rw [← hM]
    have hSt : sumSuffix k f.fn (fun σ => sumInner C.b C.b σ) γ = (CHom W _).zero := by
      rw [sumSuffix_ext k f.fn (fun σ => C.stasheff σ) γ, sumSuffix_zero_K]
    rw [hSt, (CHom W _).zero_add, sumInner_add_K, sumInner_neg_K, sumInner_sgnMul_K,
      sumInner_sumInner C (isMultiAdd_to_slotAdd f.multiAdd W) γ, sgnMul_zero_val, neg_zero,
      (CHom W _).add_zero, sgnMul_add_one, neg_neg, neg_add_cancel_left]
  comp := yonedaComp
  comp_add_left _ k₁ g₁ g₂ f := yHom_ext fun γ => by
    dsimp only [yonedaComp, yonedaHomAb]
    exact sumSuffix_add_K k₁ f.fn g₁.fn g₂.fn γ
  comp_add_right _ k₁ g f₁ f₂ := yHom_ext fun {W} γ => by
    dsimp only [yonedaComp, yonedaHomAb]
    exact sumSuffix_add_f k₁ f₁.fn f₂.fn (isMultiAdd_to_slotAdd g.multiAdd W) γ
  comp_zero_left _ k₁ f := yHom_ext fun γ => by
    dsimp only [yonedaComp, yonedaHomAb]
    exact sumSuffix_zero_K k₁ f.fn γ
  comp_zero_right _ k₁ g := yHom_ext fun {W} γ => by
    dsimp only [yonedaComp, yonedaHomAb]
    exact sumSuffix_zero_f k₁ (isMultiAdd_to_slotAdd g.multiAdd W) γ
  comp_assoc k₃ k₂ k₁ h g f := yHom_ext fun {W} γ => by
    dsimp only [yonedaComp]
    exact sumSuffix_comp k₂ k₁ g.fn f.fn (isMultiAdd_to_slotAdd h.multiAdd W) γ
  id := yonedaId CHom
  diff_id X := yHom_ext fun {W} γ => by
    simp only [yonedaDiff, yonedaHomAb, yonedaId]
    rw [sumSuffix_yonedaId_right (isMultiAdd_to_slotAdd C.b_multiAdd W) γ,
      sumInner_yonedaId C.b γ, sgnMul_zero, (CHom W X).add_neg]
  comp_id_left k f := yHom_ext fun γ => by
    dsimp only [yonedaComp, yonedaId]
    exact sumSuffix_yonedaId_left k f γ
  comp_id_right k f := yHom_ext fun {W} γ => by
    dsimp only [yonedaComp, yonedaId]
    exact sumSuffix_yonedaId_right (isMultiAdd_to_slotAdd f.multiAdd W) γ
  leibniz k₂ k₁ g f := yHom_ext fun {W} γ => by
    have hSgn : (sgnMul k₂ (yonedaHomAb CHom _ _) (yonedaComp k₂ (k₁ + 1) g (yonedaDiff C k₁ f))).fn γ =
        sgnMul k₂ (CHom W _) ((yonedaComp k₂ (k₁ + 1) g (yonedaDiff C k₁ f)).fn γ) :=
      yHom_sgnMul_fn CHom k₂ _ γ
    change (yonedaDiff C (k₁ + k₂) (yonedaComp k₂ k₁ g f)).fn γ =
      (CHom W _).add ((yonedaComp (k₂ + 1) k₁ (yonedaDiff C k₂ g) f).fn γ)
        ((sgnMul k₂ (yonedaHomAb CHom _ _) (yonedaComp k₂ (k₁ + 1) g (yonedaDiff C k₁ f))).fn γ)
    rw [hSgn]
    simp only [yonedaDiff, yonedaComp]
    have hM := sumSuffix_sumInner C.b k₁ f.fn (isMultiAdd_to_slotAdd g.multiAdd W) γ
    rw [← sumSuffix_comp k₂ k₁ g.fn f.fn (isMultiAdd_to_slotAdd C.b_multiAdd W) γ,
      ← hM, sumSuffix_add_K, sumSuffix_neg_K, sumSuffix_sgnMul_K,
      sgnMul_add_val, sgnMul_neg_val, ← sgnMul_add, Int.add_comm k₂ k₁, (CHom W _).add_assoc]
    congr 1
    rw [← (CHom W _).add_assoc, neg_add_cancel_left, (CHom W _).zero_add]

private def yonedaMap {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y : Obj} (α : Chain CHom X Y) : YHom CHom X Y where
  fn {W} γ := sgnMul (chainDeg α + chainDeg α * chainDeg γ) (CHom W Y) (C.b (chainAppend γ α))
  multiAdd :=
    ⟨fun {W _ _} pre d x y post => by
      have hA := (slotAdd_append_right (isMultiAdd_to_slotAdd C.b_multiAdd W) α).1 pre d x y post
      dsimp only at hA ⊢
      have hD1 : chainDeg (prependOpt pre (appendOpt (.one d ((CHom _ _).add x y)) post)) =
          chainDeg (prependOpt pre (appendOpt (.one d x) post)) := by
        cases pre <;> cases post <;> simp [prependOpt, appendOpt, chainDeg_append, chainDeg]
      have hD2 : chainDeg (prependOpt pre (appendOpt (.one d ((CHom _ _).add x y)) post)) =
          chainDeg (prependOpt pre (appendOpt (.one d y) post)) := by
        cases pre <;> cases post <;> simp [prependOpt, appendOpt, chainDeg_append, chainDeg]
      rw [hA, sgnMul_add_val, hD1]
      congr 1
      rw [← hD1, hD2],
     fun {W _ _} pre d post => by
      have hZ := (slotAdd_append_right (isMultiAdd_to_slotAdd C.b_multiAdd W) α).2 pre d post
      dsimp only at hZ ⊢
      rw [hZ, sgnMul_zero_val]⟩

private def optDeg {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y : Obj}, OptChain Hom X Y → Int
  | _, _, .nil _ => 0
  | _, _, .some p => chainDeg p

private def optAppendOne {Obj : Type} {Hom : Obj → Obj → AbGroup}
    {X Y Z : Obj} (α₀ : OptChain Hom X Y) (d : Int) (a : (Hom Y Z).Carrier) : OptChain Hom X Z :=
  match α₀ with
  | .nil _ => .some (.one d a)
  | .some p => .some (chainAppend p (.one d a))

private theorem optDeg_prepend {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y Z : Obj} (α₀ : OptChain Hom X Y) (α' : Chain Hom Y Z),
      chainDeg (prependOpt α₀ α') = optDeg α₀ + chainDeg α'
  | _, _, _, .nil _, _ => (Int.zero_add _).symm
  | _, _, _, .some p, α' => chainDeg_append p α'

private theorem prependOpt_optAppendOne {Obj : Type} {Hom : Obj → Obj → AbGroup}
    {X Y Z W : Obj} (α₀ : OptChain Hom X Y) (d : Int) (a : (Hom Y Z).Carrier) (rest : Chain Hom Z W) :
    prependOpt (optAppendOne α₀ d a) rest = prependOpt α₀ (.cons d a rest) := by
  cases α₀ with
  | nil => rfl
  | some p => exact chainAppend_assoc p (.one d a) rest

private theorem optDeg_optAppendOne {Obj : Type} {Hom : Obj → Obj → AbGroup}
    {X Y Z : Obj} (α₀ : OptChain Hom X Y) (d : Int) (a : (Hom Y Z).Carrier) :
    optDeg (optAppendOne α₀ d a) = optDeg α₀ + d := by
  cases α₀ with
  | nil => exact (Int.zero_add d).symm
  | some p => exact chainDeg_append p (.one d a)

private def sumStraddleOne {Obj : Type} {CHom : Obj → Obj → AbGroup} {Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier) :
    ∀ {W X : Obj}, (Chain CHom W Y → G.Carrier) → Chain CHom W X → Chain CHom X Y → G.Carrier
  | _, _, K, .one d x, α => K (.one (d + chainDeg α + 1) (b (.cons d x α)))
  | _, _, K, .cons d x rest, α =>
    G.add
      (K (.one (d + chainDeg rest + chainDeg α + 1) (b (.cons d x (chainAppend rest α)))))
      (sgnMul d G (sumStraddleOne b (fun σ => K (.cons d x σ)) rest α))

private theorem sumSuffix_yonedaMap {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y : Obj} {G : AbGroup} (α : Chain CHom X Y) :
    ∀ {W : Obj} {K : Chain CHom W Y → G.Carrier}, IsSlotAdd K →
      ∀ (γ : Chain CHom W X),
        sumSuffix (chainDeg α + 1) (yonedaMap C α).fn K γ =
          sgnMul (chainDeg α + chainDeg α * chainDeg γ) G (sumStraddleOne C.b K γ α)
  | _, _, hK, .one d x => by
    simp only [sumSuffix, yonedaMap, sumStraddleOne, chainDeg, chainAppend, slotAdd_one_sgnMul hK]
    have h : d + (chainDeg α + 1) = d + chainDeg α + 1 := by omega
    rw [h]
  | _, K, hK, .cons d x rest => by
    have hIH := sumSuffix_yonedaMap C α (slotAdd_cons hK d x) rest
    simp only [sumSuffix, sumStraddleOne, chainDeg]
    rw [hIH]
    simp only [yonedaMap, chainDeg, chainAppend, slotAdd_one_sgnMul hK, sgnMul_add_val, ← sgnMul_add]
    have h1 : d + chainDeg rest + (chainDeg α + 1) = d + chainDeg rest + chainDeg α + 1 := by omega
    have hE : ((chainDeg α + 1) * d + (chainDeg α + chainDeg α * chainDeg rest)) % 2 =
        (chainDeg α + chainDeg α * (d + chainDeg rest) + d) % 2 := by
      have heq : (chainDeg α + 1) * d + (chainDeg α + chainDeg α * chainDeg rest) =
          chainDeg α + chainDeg α * (d + chainDeg rest) + d := by
        rw [Int.add_mul, Int.one_mul, Int.mul_add]; omega
      rw [heq]
    rw [h1, sgnMul_mod_eq hE]

private theorem sumSuffix_deg_const {Obj : Type} {CHom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain CHom A X → (CHom A Y).Carrier) :
    ∀ {W : Obj} (K₁ K₂ : Chain CHom W Y → G.Carrier) (γ : Chain CHom W X),
      (∀ σ : Chain CHom W Y, chainDeg σ = chainDeg γ + k → K₁ σ = K₂ σ) →
      sumSuffix k f K₁ γ = sumSuffix k f K₂ γ
  | _, _, _, .one d x, h => h _ rfl
  | _, K₁, K₂, .cons d x rest, h => by
    simp only [sumSuffix]
    have h1 : K₁ (.one (d + chainDeg rest + k) (f (.cons d x rest))) =
        K₂ (.one (d + chainDeg rest + k) (f (.cons d x rest))) := h _ rfl
    have h2 : sumSuffix k f (fun σ => K₁ (.cons d x σ)) rest =
        sumSuffix k f (fun σ => K₂ (.cons d x σ)) rest :=
      sumSuffix_deg_const k f (fun σ => K₁ (.cons d x σ)) (fun σ => K₂ (.cons d x σ)) rest
        (fun σ hσ => h (.cons d x σ) (by simp only [chainDeg] at hσ ⊢; omega))
    rw [h1, h2]

private def sumStraddleOpt {Obj : Type} {CHom : Obj → Obj → AbGroup} {Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier) :
    ∀ {W X X' : Obj}, (Chain CHom W Y → G.Carrier) → Chain CHom W X →
      OptChain CHom X X' → Chain CHom X' Y → G.Carrier
  | _, _, _, K, .one d x, α₀, α' =>
    sumPrefix (d + optDeg α₀) K (fun τ => b (.cons d x (prependOpt α₀ τ))) α'
  | _, _, _, K, .cons d x rest, α₀, α' =>
    G.add
      (sumPrefix (d + chainDeg rest + optDeg α₀) K
        (fun τ => b (.cons d x (chainAppend rest (prependOpt α₀ τ)))) α')
      (sgnMul d G (sumStraddleOpt b (fun σ => K (.cons d x σ)) rest α₀ α'))

private theorem sumStraddleOpt_nil {Obj : Type} {CHom : Obj → Obj → AbGroup} {Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier) :
    ∀ {W X : Obj} (K : Chain CHom W Y → G.Carrier) (γ : Chain CHom W X) (α : Chain CHom X Y),
      sumStraddleOpt b K γ (.nil X) α = sumStraddle b K γ α
  | _, _, K, .one d x, α => by simp only [sumStraddleOpt, sumStraddle, optDeg, Int.add_zero, prependOpt]
  | _, _, K, .cons d x rest, α => by
    simp only [sumStraddleOpt, sumStraddle, optDeg, Int.add_zero, prependOpt,
      sumStraddleOpt_nil b (fun σ => K (.cons d x σ)) rest α]

private theorem sumStraddleOpt_one {Obj : Type} {CHom : Obj → Obj → AbGroup} {Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier) :
    ∀ {W X X' : Obj} (K : Chain CHom W Y → G.Carrier) (γ : Chain CHom W X)
      (α₀ : OptChain CHom X X') (d_a : Int) (a : (CHom X' Y).Carrier),
      sumStraddleOpt b K γ α₀ (.one d_a a) = sumStraddleOne b K γ (prependOpt α₀ (.one d_a a))
  | _, _, _, K, .one d x, α₀, d_a, a => by
    simp only [sumStraddleOpt, sumPrefix, sumStraddleOne, optDeg_prepend, chainDeg]
    have h : d + optDeg α₀ + d_a + 1 = d + (optDeg α₀ + d_a) + 1 := by omega
    rw [h]
  | _, _, _, K, .cons d x rest, α₀, d_a, a => by
    simp only [sumStraddleOpt, sumPrefix, sumStraddleOne, optDeg_prepend, chainDeg,
      sumStraddleOpt_one b (fun σ => K (.cons d x σ)) rest α₀ d_a a]
    have h : d + chainDeg rest + optDeg α₀ + d_a + 1 = d + chainDeg rest + (optDeg α₀ + d_a) + 1 := by omega
    rw [h]

private theorem sumStraddleOpt_cons {Obj : Type} {CHom : Obj → Obj → AbGroup} {Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier) :
    ∀ {W X X' Z : Obj} (K : Chain CHom W Y → G.Carrier) (γ : Chain CHom W X)
      (α₀ : OptChain CHom X X') (d_a : Int) (a : (CHom X' Z).Carrier) (rest : Chain CHom Z Y),
      sumStraddleOpt b K γ α₀ (.cons d_a a rest) =
        G.add
          (sumStraddleOne b (fun σ => K (chainAppend σ rest)) γ (prependOpt α₀ (.one d_a a)))
          (sumStraddleOpt b K γ (optAppendOne α₀ d_a a) rest)
  | _, _, _, _, K, .one d x, α₀, d_a, a, rest => by
    simp only [sumStraddleOpt, sumPrefix, sumStraddleOne, chainAppend,
      optDeg_prepend, optDeg_optAppendOne, chainDeg]
    have h1 : d + optDeg α₀ + d_a + 1 = d + (optDeg α₀ + d_a) + 1 := by omega
    have h2 : d + optDeg α₀ + d_a = d + (optDeg α₀ + d_a) := by omega
    rw [h1, h2]
    congr 1
    exact sumPrefix_ext_bL (d + (optDeg α₀ + d_a)) K
      (fun τ => by rw [prependOpt_optAppendOne]) rest
  | _, _, _, _, K, .cons d x r, α₀, d_a, a, rest => by
    simp only [sumStraddleOpt, sumPrefix, sumStraddleOne, chainAppend,
      optDeg_prepend, optDeg_optAppendOne, chainDeg,
      sumStraddleOpt_cons b (fun σ => K (.cons d x σ)) r α₀ d_a a rest, sgnMul_add_val]
    have h1 : d + chainDeg r + optDeg α₀ + d_a + 1 = d + chainDeg r + (optDeg α₀ + d_a) + 1 := by omega
    have h2 : d + chainDeg r + optDeg α₀ + d_a = d + chainDeg r + (optDeg α₀ + d_a) := by omega
    rw [h1, h2]
    have hP : sumPrefix (d + chainDeg r + (optDeg α₀ + d_a)) K
        (fun τ => b (.cons d x (chainAppend r (prependOpt α₀ (.cons d_a a τ))))) rest =
        sumPrefix (d + chainDeg r + (optDeg α₀ + d_a)) K
        (fun τ => b (.cons d x (chainAppend r (prependOpt (optAppendOne α₀ d_a a) τ)))) rest :=
      sumPrefix_ext_bL _ K (fun τ => by rw [prependOpt_optAppendOne]) rest
    rw [hP]
    exact add_four_swap G _ _ _ _

private theorem sumStraddleOpt_yoneda {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {W X Y : Obj} (γ : Chain CHom W X) :
    ∀ {X' : Obj} (α₀ : OptChain CHom X X') (α' : Chain CHom X' Y),
      let α := prependOpt α₀ α'
      sgnMul (chainDeg α + chainDeg α * chainDeg γ) (CHom W Y) (sumStraddleOpt C.b C.b γ α₀ α') =
        (CHom W Y).add
          (sumSuffix (chainDeg α + 1) (yonedaMap C α).fn C.b γ)
          ((sumFunctorSplits (yonedaDG C) (yonedaMap C) (optDeg α₀)
            (fun {_B} σ => yonedaMap C (prependOpt α₀ σ)) α').fn γ)
  | _, α₀, .one d_a a => by
    simp only [sumStraddleOpt_one, sumFunctorSplits, yonedaHomAb, (CHom W Y).add_zero]
    exact (sumSuffix_yonedaMap C (prependOpt α₀ (.one d_a a)) (isMultiAdd_to_slotAdd C.b_multiAdd W) γ).symm
  | _, α₀, .cons d_a a rest => by
    have hRHS : (sumFunctorSplits (yonedaDG C) (yonedaMap C) (optDeg α₀)
        (fun {_B} σ => yonedaMap C (prependOpt α₀ σ)) (.cons d_a a rest)).fn γ =
        (CHom W Y).add
          (sgnMul (chainDeg rest * (optDeg α₀ + d_a + 1)) (CHom W Y)
            (sumSuffix (optDeg α₀ + d_a + 1) (yonedaMap C (prependOpt α₀ (.one d_a a))).fn (yonedaMap C rest).fn γ))
          ((sumFunctorSplits (yonedaDG C) (yonedaMap C) (optDeg α₀ + d_a)
            (fun {_B} σ => yonedaMap C (prependOpt α₀ (.cons d_a a σ))) rest).fn γ) := by
      simp only [sumFunctorSplits]
      exact congrArg (fun t => (CHom W Y).add t _) (yHom_sgnMul_fn CHom _ _ γ)
    simp only [sumStraddleOpt_cons, sgnMul_add_val]
    rw [hRHS]
    have hIH := sumStraddleOpt_yoneda C γ (optAppendOne α₀ d_a a) rest
    simp only [prependOpt_optAppendOne, optDeg_optAppendOne] at hIH
    have hSplitEq : (sumFunctorSplits (yonedaDG C) (yonedaMap C) (optDeg α₀ + d_a)
        (fun {B} σ => yonedaMap C (prependOpt α₀ (.cons d_a a σ))) rest).fn γ =
        (sumFunctorSplits (yonedaDG C) (yonedaMap C) (optDeg α₀ + d_a)
        (fun {B} σ => yonedaMap C (prependOpt (optAppendOne α₀ d_a a) σ)) rest).fn γ := by
      have hFun : (fun {B : Obj} (σ : Chain CHom _ B) => yonedaMap C (prependOpt α₀ (.cons d_a a σ))) =
          (fun {B : Obj} (σ : Chain CHom _ B) => yonedaMap C (prependOpt (optAppendOne α₀ d_a a) σ)) := by
        funext B σ; rw [prependOpt_optAppendOne]
      rw [hFun]
    rw [hSplitEq, hIH]
    -- Match the first term: `sgn(a + a*g) • sumStraddleOne C.b (b ∘ append · rest) γ α₁`
    let α₁ := prependOpt α₀ (.one d_a a)
    let d₁ := optDeg α₀ + d_a
    let d₂ := chainDeg rest
    have hd₁ : chainDeg α₁ = d₁ := optDeg_prepend α₀ (.one d_a a)
    have hDeg : chainDeg (prependOpt α₀ (.cons d_a a rest)) = d₁ + d₂ := by
      simp only [optDeg_prepend, chainDeg]; omega
    have hTerm1 : sgnMul (chainDeg (prependOpt α₀ (.cons d_a a rest)) +
        chainDeg (prependOpt α₀ (.cons d_a a rest)) * chainDeg γ) (CHom W Y)
        (sumStraddleOne C.b (fun σ => C.b (chainAppend σ rest)) γ α₁) =
        sgnMul (d₂ * (d₁ + 1)) (CHom W Y)
          (sumSuffix (d₁ + 1) (yonedaMap C α₁).fn (yonedaMap C rest).fn γ) := by
      have hConst : sumSuffix (d₁ + 1) (yonedaMap C α₁).fn (yonedaMap C rest).fn γ =
          sumSuffix (d₁ + 1) (yonedaMap C α₁).fn
            (fun σ => sgnMul (d₂ + d₂ * (chainDeg γ + (d₁ + 1))) (CHom W Y) (C.b (chainAppend σ rest))) γ := by
        apply sumSuffix_deg_const (d₁ + 1) (yonedaMap C α₁).fn
        intro σ hσ
        have hσ' : chainDeg σ = chainDeg γ + (d₁ + 1) := by omega
        simp only [yonedaMap, hσ']
        rfl
      rw [hConst, sumSuffix_sgnMul_K, ← hd₁,
        sumSuffix_yonedaMap C α₁ (slotAdd_append_right (isMultiAdd_to_slotAdd C.b_multiAdd W) rest) γ,
        hd₁, ← sgnMul_add, ← sgnMul_add, hDeg]
      apply sgnMul_mod_eq
      have heq : d₂ * (d₁ + 1) + (d₂ + d₂ * (chainDeg γ + (d₁ + 1))) + (d₁ + d₁ * chainDeg γ) =
          (d₁ + d₂) + (d₁ + d₂) * chainDeg γ + 2 * (d₂ * (d₁ + 1)) := by
        rw [Int.mul_add d₂ (chainDeg γ) (d₁ + 1), Int.add_mul d₁ d₂ (chainDeg γ)]; omega
      rw [heq]; omega
    rw [hTerm1, ← (CHom W Y).add_assoc, (CHom W Y).add_comm (sgnMul (d₂ * (d₁ + 1)) (CHom W Y) _),
      (CHom W Y).add_assoc]
    exact congrArg (fun t => (CHom W Y).add _ ((CHom W Y).add _ t)) hSplitEq

private theorem sumPrefix_deg_const {Obj : Type} {CHom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (K₁ K₂ : Chain CHom W₀ X → G.Carrier) :
    ∀ {W' : Obj} (dAcc : Int) (bL : ∀ {B : Obj}, Chain CHom W' B → (CHom W₀ B).Carrier)
      (r : Chain CHom W' X),
      (∀ σ : Chain CHom W₀ X, chainDeg σ = dAcc + chainDeg r + 1 → K₁ σ = K₂ σ) →
      sumPrefix dAcc K₁ bL r = sumPrefix dAcc K₂ bL r
  | _, _, _, .one _ _, hr => hr _ rfl
  | _, dAcc, bL, .cons d' y t, hr => by
    simp only [sumPrefix]
    have h1 : K₁ (.cons (dAcc + d' + 1) (bL (.one d' y)) t) =
        K₂ (.cons (dAcc + d' + 1) (bL (.one d' y)) t) :=
      hr _ (by simp only [chainDeg]; omega)
    have h2 := sumPrefix_deg_const K₁ K₂ (dAcc + d') (fun σ => bL (.cons d' y σ)) t
      (fun σ hσ => hr σ (by simp only [chainDeg] at hσ ⊢; omega))
    rw [h1, h2]

private theorem sumInner_deg_const {Obj : Type} {CHom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier) :
    ∀ {W : Obj} (K₁ K₂ : Chain CHom W X → G.Carrier) (γ : Chain CHom W X),
      (∀ σ : Chain CHom W X, chainDeg σ = chainDeg γ + 1 → K₁ σ = K₂ σ) →
      sumInner b K₁ γ = sumInner b K₂ γ
  | _, _, _, .one _ _, h => h _ rfl
  | _, K₁, K₂, .cons d x rest, h => by
    simp only [sumInner]
    have hP0 := sumPrefix_deg_const K₁ K₂ 0 b (.cons d x rest)
      (fun σ hσ => h σ (by simp only [Int.zero_add] at hσ; exact hσ))
    have hI := sumInner_deg_const b (fun σ => K₁ (.cons d x σ)) (fun σ => K₂ (.cons d x σ)) rest
      (fun σ hσ => h (.cons d x σ) (by simp only [chainDeg] at hσ ⊢; omega))
    rw [hP0, hI]

private theorem sumPrefix_yHom_fn {Obj : Type} {CHom : Obj → Obj → AbGroup} {W X A₀ Y : Obj}
    (γ : Chain CHom W X) (K : Chain CHom A₀ Y → (yonedaHomAb CHom X Y).Carrier) :
    ∀ {A' : Obj} (dAcc : Int) (bL : ∀ {B : Obj}, Chain CHom A' B → (CHom A₀ B).Carrier)
      (r : Chain CHom A' Y),
      (sumPrefix (G := yonedaHomAb CHom X Y) dAcc K bL r).fn γ =
        sumPrefix (G := CHom W Y) dAcc (fun σ => (K σ).fn γ) bL r
  | _, _, _, .one _ _ => rfl
  | _, dAcc, bL, .cons d' y t =>
    congrArg ((CHom W Y).add _) (sumPrefix_yHom_fn γ K (dAcc + d') (fun σ => bL (.cons d' y σ)) t)

private theorem sumInner_yHom_fn {Obj : Type} {CHom : Obj → Obj → AbGroup} {W X Y : Obj}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier)
    (γ : Chain CHom W X) :
    ∀ {A : Obj} (K : Chain CHom A Y → (yonedaHomAb CHom X Y).Carrier) (α : Chain CHom A Y),
      (sumInner (G := yonedaHomAb CHom X Y) b K α).fn γ =
        sumInner (G := CHom W Y) b (fun σ => (K σ).fn γ) α
  | _, _, .one _ _ => rfl
  | _, K, .cons d a rest => by
    change (CHom W Y).add
        ((sumPrefix (G := yonedaHomAb CHom X Y) 0 K b (.cons d a rest)).fn γ)
        ((sgnMul d (yonedaHomAb CHom X Y) (sumInner (G := yonedaHomAb CHom X Y) b (fun σ => K (.cons d a σ)) rest)).fn γ) =
      (CHom W Y).add
        (sumPrefix (G := CHom W Y) 0 (fun σ => (K σ).fn γ) b (.cons d a rest))
        (sgnMul d (CHom W Y) (sumInner (G := CHom W Y) b (fun σ => (K (.cons d a σ)).fn γ) rest))
    exact congrArg₂ (CHom W Y).add
      (sumPrefix_yHom_fn γ K 0 b (.cons d a rest))
      ((yHom_sgnMul_fn CHom d _ γ).trans
        (congrArg (sgnMul d (CHom W Y)) (sumInner_yHom_fn b γ (fun σ => K (.cons d a σ)) rest)))

private def yonedaFunctor {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom) :
    AInfFunctorToDG C (yonedaDG C) where
  map := yonedaMap C
  map_multiAdd {Y} := by
    constructor
    · intro X A B pre d x y post
      apply yHom_ext; intro W γ
      simp only [yonedaMap, yonedaHomAb]
      have hD1 : chainDeg (prependOpt pre (appendOpt (.one d ((CHom A B).add x y)) post)) =
          chainDeg (prependOpt pre (appendOpt (.one d x) post)) := by
        cases pre <;> cases post <;> simp [prependOpt, appendOpt, chainDeg_append, chainDeg]
      have hD2 : chainDeg (prependOpt pre (appendOpt (.one d ((CHom A B).add x y)) post)) =
          chainDeg (prependOpt pre (appendOpt (.one d y) post)) := by
        cases pre <;> cases post <;> simp [prependOpt, appendOpt, chainDeg_append, chainDeg]
      have hB : C.b (chainAppend γ (prependOpt pre (appendOpt (.one d ((CHom A B).add x y)) post))) =
          (CHom W Y).add
            (C.b (chainAppend γ (prependOpt pre (appendOpt (.one d x) post))))
            (C.b (chainAppend γ (prependOpt pre (appendOpt (.one d y) post)))) := by
        cases pre with
        | nil =>
          exact C.b_multiAdd.1 (.some γ) d x y post
        | some p =>
          simp only [prependOpt]
          rw [← chainAppend_assoc, ← chainAppend_assoc, ← chainAppend_assoc]
          exact C.b_multiAdd.1 (.some (chainAppend γ p)) d x y post
      rw [hB, sgnMul_add_val, hD1]
      congr 1
      rw [← hD1, hD2]
    · intro X A B pre d post
      apply yHom_ext; intro W γ
      simp only [yonedaMap, yonedaHomAb]
      have hB : C.b (chainAppend γ (prependOpt pre (appendOpt (.one d (CHom A B).zero) post))) =
          (CHom W Y).zero := by
        cases pre with
        | nil => exact C.b_multiAdd.2 (.some γ) d post
        | some p =>
          simp only [prependOpt]
          rw [← chainAppend_assoc]
          exact C.b_multiAdd.2 (.some (chainAppend γ p)) d post
      rw [hB, sgnMul_zero_val]
  functor_eq {X Y} α := by
    apply yHom_ext; intro W γ
    refine Eq.trans ?_ (sumInner_yHom_fn C.b γ (yonedaMap C) α).symm
    change (CHom W Y).add
        ((CHom W Y).add
          (sumSuffix (chainDeg α + 1) (yonedaMap C α).fn C.b γ)
          ((CHom W Y).neg (sgnMul (chainDeg α + 1) (CHom W Y) (sumInner C.b (yonedaMap C α).fn γ))))
        ((sumFunctorSplits (yonedaDG C) (yonedaMap C) 0 (yonedaMap C) α).fn γ) =
      sumInner C.b (fun σ => (yonedaMap C σ).fn γ) α
    -- Use `C.stasheff (chainAppend γ α) = 0` multiplied by `sgn(a + a*g)`
    let a := chainDeg α
    let g := chainDeg γ
    have hSt : sgnMul (a + a * g) (CHom W Y) (sumInner C.b C.b (chainAppend γ α)) = (CHom W Y).zero := by
      rw [C.stasheff (chainAppend γ α), sgnMul_zero_val]
    rw [sumInner_append, sgnMul_add_val, sgnMul_add_val] at hSt
    -- Term 1: `sgn(a + a*g) • sumInner C.b (b ∘ append · α) γ = - sgn(a + 1) • sumInner C.b (yonedaMap C α).fn γ`
    have hT1 : sgnMul (a + a * g) (CHom W Y) (sumInner C.b (fun σ => C.b (chainAppend σ α)) γ) =
        (CHom W Y).neg (sgnMul (a + 1) (CHom W Y) (sumInner C.b (yonedaMap C α).fn γ)) := by
      have hC : sumInner C.b (yonedaMap C α).fn γ =
          sumInner C.b (fun σ => sgnMul (a + a * (g + 1)) (CHom W Y) (C.b (chainAppend σ α))) γ := by
        apply sumInner_deg_const C.b
        intro σ hσ
        simp only [yonedaMap, hσ]
        rfl
      rw [hC, sumInner_sgnMul_K, ← sgnMul_add_one, ← sgnMul_add]
      apply sgnMul_mod_eq
      have heq : (a + 1 + 1) + (a + a * (g + 1)) = a + a * g + 2 * (a + 1) := by
        rw [Int.mul_add, Int.mul_one]; omega
      rw [heq]; omega
    -- Term 2: `sgn(a + a*g) • sumStraddle C.b C.b γ α = sumSuffix (a+1) (yonedaMap C α).fn C.b γ + sumFunctorSplits ...`
    have hT2 := sumStraddleOpt_yoneda C γ (.nil X) α
    simp only [prependOpt, optDeg, sumStraddleOpt_nil] at hT2
    -- Term 3: `sgn(a + a*g) • sgn(g) • sumInner C.b (b ∘ append γ ·) α = - sumInner C.b (fun σ => (yonedaMap C σ).fn γ) α`
    have hT3 : sgnMul (a + a * g) (CHom W Y) (sgnMul g (CHom W Y) (sumInner C.b (fun σ => C.b (chainAppend γ σ)) α)) =
        (CHom W Y).neg (sumInner C.b (fun σ => (yonedaMap C σ).fn γ) α) := by
      have hC : sumInner C.b (fun σ => (yonedaMap C σ).fn γ) α =
          sumInner C.b (fun σ => sgnMul ((a + 1) + (a + 1) * g) (CHom W Y) (C.b (chainAppend γ σ))) α := by
        apply sumInner_deg_const C.b
        intro σ hσ
        simp only [yonedaMap, hσ]
        rfl
      rw [hC, sumInner_sgnMul_K, ← sgnMul_add, ← sgnMul_one, ← sgnMul_add]
      apply sgnMul_mod_eq
      have heq : 1 + (a + 1 + (a + 1) * g) = (a + a * g) + g + 2 := by
        rw [Int.add_mul, Int.one_mul]; omega
      rw [heq]; omega
    rw [hT1, hT2, hT3] at hSt
    -- Now `(-sgn(a+1) I) + ((S + F) + (-R)) = 0`, so `(S + (-sgn(a+1) I)) + F = R`
    rw [add_eq_iff_add_neg_eq_zero]
    calc (CHom W Y).add
          ((CHom W Y).add
            ((CHom W Y).add (sumSuffix (a + 1) (yonedaMap C α).fn C.b γ)
              ((CHom W Y).neg (sgnMul (a + 1) (CHom W Y) (sumInner C.b (yonedaMap C α).fn γ))))
            ((sumFunctorSplits (yonedaDG C) (yonedaMap C) 0 (yonedaMap C) α).fn γ))
          ((CHom W Y).neg (sumInner C.b (fun σ => (yonedaMap C σ).fn γ) α))
        = (CHom W Y).add
            ((CHom W Y).neg (sgnMul (a + 1) (CHom W Y) (sumInner C.b (yonedaMap C α).fn γ)))
            ((CHom W Y).add
              ((CHom W Y).add (sumSuffix (a + 1) (yonedaMap C α).fn C.b γ)
                ((sumFunctorSplits (yonedaDG C) (yonedaMap C) 0 (yonedaMap C) α).fn γ))
              ((CHom W Y).neg (sumInner C.b (fun σ => (yonedaMap C σ).fn γ) α))) := by
          rw [(CHom W Y).add_comm (sumSuffix (a + 1) (yonedaMap C α).fn C.b γ),
            (CHom W Y).add_assoc, (CHom W Y).add_assoc, ← (CHom W Y).add_assoc (sumSuffix (a + 1) (yonedaMap C α).fn C.b γ)]
      _ = (CHom W Y).zero := hSt

private def yonedaEv {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y : Obj} (f : YHom CHom X Y) : (CHom X Y).Carrier :=
  f.fn (.one (-1) (C.unit X))

private def yonedaH {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y : Obj} (k : Int) (f : YHom CHom X Y) : YHom CHom X Y where
  fn {W} γ :=
    (CHom W Y).neg (sgnMul (k + chainDeg γ) (CHom W Y) (f.fn (chainAppend γ (.one (-1) (C.unit X)))))
  multiAdd :=
    ⟨fun {W _ _} pre d x y post => by
      have hA := (slotAdd_append_right (isMultiAdd_to_slotAdd f.multiAdd W) (.one (-1) (C.unit X))).1 pre d x y post
      dsimp only at hA ⊢
      have hD1 : chainDeg (prependOpt pre (appendOpt (.one d ((CHom _ _).add x y)) post)) =
          chainDeg (prependOpt pre (appendOpt (.one d x) post)) := by
        cases pre <;> cases post <;> simp [prependOpt, appendOpt, chainDeg_append, chainDeg]
      have hD2 : chainDeg (prependOpt pre (appendOpt (.one d ((CHom _ _).add x y)) post)) =
          chainDeg (prependOpt pre (appendOpt (.one d y) post)) := by
        cases pre <;> cases post <;> simp [prependOpt, appendOpt, chainDeg_append, chainDeg]
      rw [hA, sgnMul_add_val, neg_add, hD1]
      congr 1
      rw [← hD1, hD2],
     fun {W _ _} pre d post => by
      have hZ := (slotAdd_append_right (isMultiAdd_to_slotAdd f.multiAdd W) (.one (-1) (C.unit X))).2 pre d post
      dsimp only at hZ ⊢
      rw [hZ, sgnMul_zero_val, neg_zero]⟩

private theorem sumSuffix_append_one_unit {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y : Obj} {G : AbGroup} (k : Int) (f : YHom CHom X Y) :
    ∀ {W : Obj} {K : Chain CHom W Y → G.Carrier}, IsSlotAdd K →
      ∀ (γ : Chain CHom W X),
        G.add
          (sumSuffix (k - 1) (yonedaH C k f).fn K γ)
          (sgnMul (k + chainDeg γ) G (sumSuffix k f.fn K (chainAppend γ (.one (-1) (C.unit X))))) =
        sgnMul (k + chainDeg γ + k * chainDeg γ) G
          (K (chainAppend γ (.one (k - 1) (yonedaEv C f))))
  | W, K, hK, .one d x => by
    simp only [sumSuffix, yonedaH, yonedaEv, chainAppend, chainDeg]
    have h1 : d + (k - 1) = d + (-1) + k := by omega
    have h2 : (-1 : Int) + k = k - 1 := by omega
    rw [h1, h2, slotAdd_one_neg hK, slotAdd_one_sgnMul hK,
      sgnMul_add_val, ← sgnMul_add, ← G.add_assoc, neg_add_cancel_left, G.zero_add]
  | W, K, hK, .cons d x rest => by
    simp only [sumSuffix, yonedaEv, chainAppend, chainDeg]
    have hHead : (yonedaH C k f).fn (.cons d x rest) =
        (CHom W Y).neg (sgnMul (k + (d + chainDeg rest)) (CHom W Y)
          (f.fn (.cons d x (chainAppend rest (.one (-1) (C.unit X)))))) := rfl
    have h1 : d + chainDeg rest + (k - 1) = d + (chainDeg rest + (-1)) + k := by omega
    have hDegR : chainDeg (chainAppend rest (.one (-1) (C.unit X))) = chainDeg rest + (-1) :=
      chainDeg_append rest (.one (-1) (C.unit X))
    rw [hHead, hDegR, h1, slotAdd_one_neg hK, slotAdd_one_sgnMul hK,
      sgnMul_add_val, ← sgnMul_add]
    have hIH := sumSuffix_append_one_unit C k f (slotAdd_cons hK d x) rest
    have hRearr : ∀ (A B C' D' : G.Carrier),
        G.add (G.add A B) (G.add C' D') = G.add (G.add A C') (G.add B D') :=
      add_four_swap G
    rw [hRearr, neg_add_cancel_left, G.zero_add]
    have hE1 : (k + (d + chainDeg rest) + k * d) % 2 = ((k - 1) * d + (k + chainDeg rest)) % 2 := by
      have heq : (k - 1) * d + (k + chainDeg rest) = k + (d + chainDeg rest) + k * d - 2 * d := by
        rw [Int.sub_mul, Int.one_mul]; omega
      rw [heq]; omega
    have hE2 : ((k - 1) * d + (k + chainDeg rest + k * chainDeg rest)) % 2 =
        (k + (d + chainDeg rest) + k * (d + chainDeg rest)) % 2 := by
      have heq : k + (d + chainDeg rest) + k * (d + chainDeg rest) =
          (k - 1) * d + (k + chainDeg rest + k * chainDeg rest) + 2 * d := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_add]; omega
      rw [heq]; omega
    rw [sgnMul_mod_eq hE1, sgnMul_add ((k - 1) * d) (k + chainDeg rest),
      ← sgnMul_add_val, hIH, ← sgnMul_add, sgnMul_mod_eq hE2]
    rfl

private theorem sumStraddle_one_unit {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X : Obj} {G : AbGroup} :
    ∀ {W : Obj} {K : Chain CHom W X → G.Carrier}, IsSlotAdd K →
      ∀ (γ : Chain CHom W X),
        sumStraddle C.b K γ (.one (-1) (C.unit X)) = G.neg (sgnMul (chainDeg γ) G (K γ))
  | W, K, hK, .one d x => by
    simp only [sumStraddle, sumPrefix, chainDeg, C.b_two_unit_right]
    have h0 : d + (-1) + 1 = d := by omega
    rw [h0, slotAdd_one_neg hK, slotAdd_one_sgnMul hK]
  | W, K, hK, .cons d x rest => by
    simp only [sumStraddle, sumPrefix, chainDeg]
    have hHigh : C.b (.cons d x (chainAppend rest (.one (-1) (C.unit X)))) = (CHom W X).zero := by
      have hEq : Chain.cons d x (chainAppend rest (.one (-1) (C.unit X))) =
          prependOpt (.some (.cons d x rest)) (appendOpt (.one (-1) (C.unit X)) (.nil X)) := rfl
      rw [hEq]
      apply C.b_higher_unit
      rw [← hEq]
      simp only [chainLen, chainLen_append]
      have hPos : 1 ≤ chainLen rest := by cases rest <;> simp [chainLen]
      omega
    rw [hHigh, slotAdd_one_zero hK, G.zero_add,
      sumStraddle_one_unit C (slotAdd_cons hK d x) rest, sgnMul_neg_val, ← sgnMul_add]

private theorem yoneda_retract {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom) :
    (∀ {X Y : Obj} (f g : YHom CHom X Y),
      yonedaEv C ((yonedaHomAb CHom X Y).add f g) = (CHom X Y).add (yonedaEv C f) (yonedaEv C g)) ∧
    (∀ {X Y : Obj} (d : Int) (f : YHom CHom X Y),
      yonedaEv C ((yonedaDG C).diff (d + 1) f) = C.b (.one d (yonedaEv C f))) ∧
    (∀ {X Y : Obj} (d : Int) (a : (CHom X Y).Carrier),
      yonedaEv C ((yonedaFunctor C).map (.one d a)) = a) ∧
    (∀ {X Y : Obj} (d : Int) (f : YHom CHom X Y),
      (yonedaHomAb CHom X Y).add
        ((yonedaDG C).diff d (yonedaH C (d + 1) f))
        (yonedaH C ((d + 1) + 1) ((yonedaDG C).diff (d + 1) f)) =
      (yonedaHomAb CHom X Y).add f
        ((yonedaHomAb CHom X Y).neg ((yonedaFunctor C).map (.one d (yonedaEv C f))))) := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro X Y d f
    simp only [yonedaEv, yonedaDG, yonedaDiff, sumSuffix, sumInner, C.b_one_unit]
    have h0 : (-1 : Int) + (d + 1) = d := by omega
    rw [h0, slotAdd_one_zero (isMultiAdd_to_slotAdd f.multiAdd X),
      sgnMul_zero_val, neg_zero, (CHom X Y).add_zero]
  · intro X Y d a
    simp only [yonedaEv, yonedaFunctor, yonedaMap, chainDeg, chainAppend, C.b_two_unit_left]
    have h0 : d + d * (-1) = 0 := by rw [Int.mul_neg, Int.mul_one]; omega
    rw [h0, sgnMul_zero]
  · intro X Y d f
    apply yHom_ext; intro W γ
    let k := d + 1
    have hLhs : ((yonedaHomAb CHom X Y).add
        ((yonedaDG C).diff d (yonedaH C k f))
        (yonedaH C (k + 1) ((yonedaDG C).diff k f))).fn γ =
        (CHom W Y).add
          ((CHom W Y).add
            (sumSuffix d (yonedaH C k f).fn C.b γ)
            ((CHom W Y).neg (sgnMul d (CHom W Y) (sumInner C.b (yonedaH C k f).fn γ))))
          ((CHom W Y).neg (sgnMul (k + 1 + chainDeg γ) (CHom W Y)
            ((CHom W Y).add
              (sumSuffix k f.fn C.b (chainAppend γ (.one (-1) (C.unit X))))
              ((CHom W Y).neg (sgnMul k (CHom W Y) (sumInner C.b f.fn (chainAppend γ (.one (-1) (C.unit X))))))))) := rfl
    have hRhs : ((yonedaHomAb CHom X Y).add f
        ((yonedaHomAb CHom X Y).neg ((yonedaFunctor C).map (.one d (yonedaEv C f))))).fn γ =
        (CHom W Y).add (f.fn γ)
          ((CHom W Y).neg (sgnMul (chainDeg (.one d (yonedaEv C f)) +
            chainDeg (.one d (yonedaEv C f)) * chainDeg γ) (CHom W Y)
            (C.b (chainAppend γ (.one d (yonedaEv C f)))))) := rfl
    rw [hLhs, hRhs]
    have hd : d = k - 1 := by omega
    have hk1 : k + 1 + chainDeg γ = (k + chainDeg γ) + 1 := by omega
    rw [hk1, sgnMul_add_one, neg_neg, sgnMul_add_val, sgnMul_neg_val, ← sgnMul_add]
    rw [add_four_swap (CHom W Y)]
    -- First pair: `sumSuffix d (h k f) b γ + sgn(k + deg γ) • sumSuffix k f b (γ ++ u) = - Y_1(.one d (ev f)) γ`
    have hPair1 : (CHom W Y).add
        (sumSuffix d (yonedaH C k f).fn C.b γ)
        (sgnMul (k + chainDeg γ) (CHom W Y) (sumSuffix k f.fn C.b (chainAppend γ (.one (-1) (C.unit X))))) =
        (CHom W Y).neg (sgnMul (chainDeg (.one d (yonedaEv C f)) +
          chainDeg (.one d (yonedaEv C f)) * chainDeg γ) (CHom W Y)
          (C.b (chainAppend γ (.one d (yonedaEv C f))))) := by
      rw [hd, sumSuffix_append_one_unit C k f (isMultiAdd_to_slotAdd C.b_multiAdd W) γ, ← hd]
      simp only [chainDeg]
      rw [← sgnMul_add_one]
      apply sgnMul_mod_eq
      have heq : k + chainDeg γ + k * chainDeg γ = d + d * chainDeg γ + 1 + 2 * chainDeg γ := by
        rw [Int.add_mul, Int.one_mul]; omega
      rw [heq]; omega
    -- Second pair: `- sgn(d) • sumInner b (h k f) γ - sgn(k + deg γ + k) • sumInner b f (γ ++ u) = f γ`
    have hPair2 : (CHom W Y).add
        ((CHom W Y).neg (sgnMul d (CHom W Y) (sumInner C.b (yonedaH C k f).fn γ)))
        ((CHom W Y).neg (sgnMul (k + chainDeg γ + k) (CHom W Y) (sumInner C.b f.fn (chainAppend γ (.one (-1) (C.unit X)))))) =
        f.fn γ := by
      have hH : sumInner C.b (yonedaH C k f).fn γ =
          sumInner C.b (fun σ => (CHom W Y).neg (sgnMul (k + (chainDeg γ + 1)) (CHom W Y)
            (f.fn (chainAppend σ (.one (-1) (C.unit X)))))) γ := by
        apply sumInner_deg_const C.b
        intro σ hσ
        simp only [yonedaH, hσ]
      rw [hH, sumInner_neg_K, sumInner_sgnMul_K, sgnMul_neg_val, neg_neg, ← sgnMul_add]
      have hE1 : (d + (k + (chainDeg γ + 1))) % 2 = (chainDeg γ) % 2 := by
        omega
      have hE2 : (k + chainDeg γ + k) % 2 = (chainDeg γ) % 2 := by omega
      rw [sgnMul_mod_eq hE1, sgnMul_mod_eq hE2, sumInner_append]
      have hUnitTerm : sumInner C.b (fun σ => f.fn (chainAppend γ σ)) (.one (-1) (C.unit X)) = (CHom W Y).zero := by
        simp only [sumInner, C.b_one_unit]
        exact f.multiAdd.2 (.some γ) 0 (.nil X)
      rw [hUnitTerm, sgnMul_zero_val, (CHom W Y).add_zero,
        sumStraddle_one_unit C (isMultiAdd_to_slotAdd f.multiAdd W) γ,
        sgnMul_add_val, sgnMul_neg_val, sgnMul_self, neg_add, neg_neg,
        ← (CHom W Y).add_assoc, (CHom W Y).add_neg, (CHom W Y).zero_add]
    rw [hPair1, hPair2, (CHom W Y).add_comm]

/-! ### Section 7: Canonical DG-to-A-infinity Embedding and Final Theorem -/

private def dgB {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom) :
    ∀ {X Y : Obj}, Chain Hom X Y → (Hom X Y).Carrier
  | _, _, .one d x => D.diff (d + 1) x
  | X, Z, .cons d₁ x (.one d₂ y) =>
    (Hom X Z).neg (sgnMul (d₁ + (d₁ + 1) * (d₂ + 1)) (Hom X Z) (D.comp (d₂ + 1) (d₁ + 1) y x))
  | X, Z, .cons _ _ (.cons _ _ _) => (Hom X Z).zero

private theorem dgB_len_ge_3 {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom) :
    ∀ {X Y : Obj} (γ : Chain Hom X Y), 3 ≤ chainLen γ → dgB D γ = (Hom X Y).zero
  | _, _, .one _ _, h => by simp [chainLen] at h
  | _, _, .cons _ _ (.one _ _), h => by simp [chainLen] at h
  | _, _, .cons _ _ (.cons _ _ _), _ => rfl

private theorem dgB_multiAdd {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom)
    {Z : Obj} : IsMultiAdd (G := fun W => Hom W Z) (fun {_W} γ => dgB D γ) := by
  constructor
  · intro W A B pre d x y post
    cases pre with
    | nil =>
      cases post with
      | nil => exact D.diff_add (d + 1) x y
      | some q =>
        cases q with
        | one d₂ u =>
          simp only [prependOpt, appendOpt, chainAppend, dgB, D.comp_add_right, sgnMul_add_val, neg_add]
        | cons _ _ rp => cases rp <;> exact ((Hom W Z).add_zero _).symm
    | some p =>
      cases p with
      | one d₁ u =>
        cases post with
        | nil =>
          simp only [prependOpt, appendOpt, chainAppend, dgB, D.comp_add_left, sgnMul_add_val, neg_add]
        | some _ => exact ((Hom W Z).add_zero _).symm
      | cons _ _ rp => cases rp <;> exact ((Hom W Z).add_zero _).symm
  · intro W A B pre d post
    cases pre with
    | nil =>
      cases post with
      | nil => exact D.diff_zero (d + 1)
      | some q =>
        cases q with
        | one d₂ u =>
          simp only [prependOpt, appendOpt, chainAppend, dgB, D.comp_zero_right, sgnMul_zero_val, neg_zero]
        | cons _ _ rp => cases rp <;> rfl
    | some p =>
      cases p with
      | one d₁ u =>
        cases post with
        | nil =>
          simp only [prependOpt, appendOpt, chainAppend, dgB, D.comp_zero_left, sgnMul_zero_val, neg_zero]
        | some _ => rfl
      | cons _ _ rp => cases rp <;> rfl

private theorem dgB_stasheff_ge_4 {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom) :
    ∀ {W Y : Obj} (γ : Chain Hom W Y), 4 ≤ chainLen γ → sumInner (dgB D) (dgB D) γ = (Hom W Y).zero := by
  -- Prove for general `K : Chain Hom W Y → (Hom W₀ Y).Carrier` with `IsSlotAdd K` and `∀ σ, 3 ≤ chainLen σ → K σ = 0`!
  have hMain : ∀ {W₀ W Y : Obj} (K : Chain Hom W Y → (Hom W₀ Y).Carrier),
      IsSlotAdd K →
      (∀ σ : Chain Hom W Y, 3 ≤ chainLen σ → K σ = (Hom W₀ Y).zero) →
      ∀ (γ : Chain Hom W Y), 4 ≤ chainLen γ → sumInner (dgB D) K γ = (Hom W₀ Y).zero := by
    intro W₀ W Y K hK hK3 γ hlen
    cases γ with
    | one _ _ => simp [chainLen] at hlen
    | cons d₁ x r1 =>
      cases r1 with
      | one _ _ => simp [chainLen] at hlen
      | cons d₂ y r2 =>
        cases r2 with
        | one _ _ => simp [chainLen] at hlen
        | cons d₃ z r3 =>
          have hPref : sumPrefix 0 K (dgB D) (.cons d₁ x (.cons d₂ y (.cons d₃ z r3))) = (Hom W₀ Y).zero := by
            simp only [sumPrefix]
            rw [hK3 (.cons _ _ (.cons d₂ y (.cons d₃ z r3))) (by simp [chainLen]),
              hK3 (.cons _ _ (.cons d₃ z r3)) (by cases r3 <;> simp [chainLen]),
              (Hom W₀ Y).zero_add, (Hom W₀ Y).zero_add]
            exact sumPrefix_zero_bL (0 + d₁ + d₂) hK (fun σ => dgB D (.cons d₁ x (.cons d₂ y σ))) (fun _ => rfl) (.cons d₃ z r3)
          -- For the recursive tail, `K' σ = K (.cons d₁ x σ)` vanishes on `2 ≤ chainLen σ`, and `3 ≤ chainLen (.cons d₂ y (.cons d₃ z r3))`
          have hTail : ∀ {W' : Obj} (K' : Chain Hom W' Y → (Hom W₀ Y).Carrier),
              IsSlotAdd K' →
              (∀ σ : Chain Hom W' Y, 2 ≤ chainLen σ → K' σ = (Hom W₀ Y).zero) →
              ∀ (t : Chain Hom W' Y), 3 ≤ chainLen t → sumInner (dgB D) K' t = (Hom W₀ Y).zero := by
            intro W' K' hK' hK2 t ht
            cases t with
            | one _ _ => simp [chainLen] at ht
            | cons da a ra =>
              cases ra with
              | one _ _ => simp [chainLen] at ht
              | cons db b rb =>
                have hP' : sumPrefix 0 K' (dgB D) (.cons da a (.cons db b rb)) = (Hom W₀ Y).zero := by
                  simp only [sumPrefix]
                  rw [hK2 (.cons _ _ (.cons db b rb)) (by simp [chainLen]),
                    hK2 (.cons _ _ rb) (by cases rb <;> simp [chainLen]),
                    (Hom W₀ Y).zero_add, (Hom W₀ Y).zero_add]
                  exact sumPrefix_zero_bL (0 + da + db) hK' (fun σ => dgB D (.cons da a (.cons db b σ))) (fun _ => rfl) rb
                have hI' : sumInner (dgB D) (fun σ => K' (.cons da a σ)) (.cons db b rb) = (Hom W₀ Y).zero := by
                  have hZ0 : ∀ σ : Chain Hom _ Y, K' (.cons da a σ) = (Hom W₀ Y).zero :=
                    fun σ => hK2 (.cons da a σ) (by simp [chainLen]; cases σ <;> simp [chainLen])
                  rw [sumInner_ext (dgB D) hZ0 (.cons db b rb), sumInner_zero_K]
                change (Hom W₀ Y).add
                  (sumPrefix 0 K' (dgB D) (.cons da a (.cons db b rb)))
                  (sgnMul da (Hom W₀ Y) (sumInner (dgB D) (fun σ => K' (.cons da a σ)) (.cons db b rb))) = (Hom W₀ Y).zero
                rw [hP', hI', sgnMul_zero_val, (Hom W₀ Y).add_zero]
          change (Hom W₀ Y).add
            (sumPrefix 0 K (dgB D) (.cons d₁ x (.cons d₂ y (.cons d₃ z r3))))
            (sgnMul d₁ (Hom W₀ Y) (sumInner (dgB D) (fun σ => K (.cons d₁ x σ)) (.cons d₂ y (.cons d₃ z r3)))) = (Hom W₀ Y).zero
          rw [hPref, (Hom W₀ Y).zero_add,
            hTail (fun σ => K (.cons d₁ x σ)) (slotAdd_cons hK d₁ x)
              (fun σ hσ => hK3 (.cons d₁ x σ) (by simp [chainLen]; exact hσ))
              (.cons d₂ y (.cons d₃ z r3)) (by cases r3 <;> simp [chainLen]),
            sgnMul_zero_val]
  intro W Y γ hlen
  exact hMain (dgB D) (isMultiAdd_to_slotAdd (dgB_multiAdd D) W) (fun σ hσ => dgB_len_ge_3 D σ hσ) γ hlen

private theorem dgB_stasheff {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom)
    {X Y : Obj} (γ : Chain Hom X Y) : sumInner (dgB D) (dgB D) γ = (Hom X Y).zero := by
  cases γ with
  | one d x =>
    simp only [sumInner, dgB]
    exact D.diff_sq (d + 1) x
  | cons d₁ x r1 =>
    cases r1 with
    | one d₂ y =>
      simp only [sumInner, sumPrefix, dgB]
      have h0 : (0 : Int) + d₁ + 1 = d₁ + 1 := by omega
      have h1 : (0 : Int) + d₁ + d₂ + 1 + 1 = (d₁ + 1) + (d₂ + 1) := by omega
      rw [h0, h1]
      have hDiffNeg : ∀ (k : Int) (u : (Hom X Y).Carrier), D.diff k ((Hom X Y).neg u) = (Hom X Y).neg (D.diff k u) := by
        intro k u
        apply eq_neg_of_add_eq_zero (Hom X Y)
        rw [← D.diff_add, (Hom X Y).add_neg, D.diff_zero]
      have hDiffSgn : ∀ (m k : Int) (u : (Hom X Y).Carrier),
          D.diff k (sgnMul m (Hom X Y) u) = sgnMul m (Hom X Y) (D.diff k u) := by
        intro m k u; unfold sgnMul; split
        · rfl
        · exact hDiffNeg k u
      rw [hDiffNeg, hDiffSgn, D.leibniz (d₂ + 1) (d₁ + 1) y x, sgnMul_add_val, neg_add,
        ← sgnMul_add, sgnMul_neg_val, ← sgnMul_add]
      have hE1 : ((d₁ + 1) + ((d₁ + 1) + 1) * (d₂ + 1)) % 2 = (d₁ + (d₁ + 1) * (d₂ + 1) + (d₂ + 1) + 1) % 2 := by
        have heq : (d₁ + 1) + ((d₁ + 1) + 1) * (d₂ + 1) = d₁ + (d₁ + 1) * (d₂ + 1) + (d₂ + 1) + 1 := by
          rw [Int.add_mul, Int.one_mul]; omega
        rw [heq]
      have hE2 : (d₁ + (d₁ + (d₁ + 1) * ((d₂ + 1) + 1))) % 2 = (d₁ + (d₁ + 1) * (d₂ + 1) + 1) % 2 := by
        have heq : d₁ + (d₁ + (d₁ + 1) * ((d₂ + 1) + 1)) = d₁ + (d₁ + 1) * (d₂ + 1) + 1 + 2 * d₁ := by
          rw [Int.mul_add, Int.mul_one]; omega
        rw [heq]; omega
      rw [sgnMul_mod_eq hE1, sgnMul_mod_eq hE2, sgnMul_add_one, sgnMul_add_one, neg_neg, neg_neg]
      rw [Int.add_comm (d₁ + (d₁ + 1) * (d₂ + 1)) (d₂ + 1)]
      let P := sgnMul (d₁ + (d₁ + 1) * (d₂ + 1)) (Hom X Y) (D.comp (d₂ + 1 + 1) (d₁ + 1) (D.diff (d₂ + 1) y) x)
      let Q := sgnMul (d₂ + 1 + (d₁ + (d₁ + 1) * (d₂ + 1))) (Hom X Y) (D.comp (d₂ + 1) (d₁ + 1 + 1) y (D.diff (d₁ + 1) x))
      calc (Hom X Y).add ((Hom X Y).add Q ((Hom X Y).add ((Hom X Y).neg P) ((Hom X Y).neg Q))) P
          = (Hom X Y).add ((Hom X Y).add Q ((Hom X Y).neg Q)) ((Hom X Y).add ((Hom X Y).neg P) P) := by
            rw [(Hom X Y).add_comm ((Hom X Y).neg P) ((Hom X Y).neg Q),
              ← (Hom X Y).add_assoc Q ((Hom X Y).neg Q), (Hom X Y).add_assoc]
        _ = (Hom X Y).zero := by rw [(Hom X Y).add_neg, neg_add_cancel_left, (Hom X Y).add_zero]
    | cons d₂ y r2 =>
      cases r2 with
      | one d₃ z =>
        simp only [sumInner, sumPrefix, dgB]
        have h0 : (0 : Int) + d₁ + d₂ + 1 = d₁ + d₂ + 1 := by omega
        have h1 : d₁ + d₂ + 1 + 1 = (d₁ + 1) + (d₂ + 1) := by omega
        have h2 : (0 : Int) + d₂ + d₃ + 1 + 1 = (d₂ + 1) + (d₃ + 1) := by omega
        rw [h0, h1, h2, (Hom X Y).zero_add, D.diff_zero, (Hom X Y).add_zero,
          (Hom X Y).zero_add, sgnMul_zero_val, (Hom X Y).add_zero]
        have hCompNegL : ∀ {A B C : Obj} (k₂ k₁ : Int) (g : (Hom B C).Carrier) (f : (Hom A B).Carrier),
            D.comp k₂ k₁ ((Hom B C).neg g) f = (Hom A C).neg (D.comp k₂ k₁ g f) := by
          intro A B C k₂ k₁ g f
          apply eq_neg_of_add_eq_zero (Hom A C)
          rw [← D.comp_add_left, (Hom B C).add_neg, D.comp_zero_left]
        have hCompNegR : ∀ {A B C : Obj} (k₂ k₁ : Int) (g : (Hom B C).Carrier) (f : (Hom A B).Carrier),
            D.comp k₂ k₁ g ((Hom A B).neg f) = (Hom A C).neg (D.comp k₂ k₁ g f) := by
          intro A B C k₂ k₁ g f
          apply eq_neg_of_add_eq_zero (Hom A C)
          rw [← D.comp_add_right, (Hom A B).add_neg, D.comp_zero_right]
        have hCompSgnL : ∀ {A B C : Obj} (m k₂ k₁ : Int) (g : (Hom B C).Carrier) (f : (Hom A B).Carrier),
            D.comp k₂ k₁ (sgnMul m (Hom B C) g) f = sgnMul m (Hom A C) (D.comp k₂ k₁ g f) := by
          intro A B C m k₂ k₁ g f; unfold sgnMul; split
          · rfl
          · exact hCompNegL k₂ k₁ g f
        have hCompSgnR : ∀ {A B C : Obj} (m k₂ k₁ : Int) (g : (Hom B C).Carrier) (f : (Hom A B).Carrier),
            D.comp k₂ k₁ g (sgnMul m (Hom A B) f) = sgnMul m (Hom A C) (D.comp k₂ k₁ g f) := by
          intro A B C m k₂ k₁ g f; unfold sgnMul; split
          · rfl
          · exact hCompNegR k₂ k₁ g f
        rw [hCompNegR, hCompSgnR, sgnMul_neg_val, neg_neg, ← sgnMul_add,
          hCompNegL, hCompSgnL, sgnMul_neg_val, sgnMul_neg_val, sgnMul_neg_val, neg_neg,
          ← sgnMul_add, ← sgnMul_add, D.comp_assoc (d₃ + 1) (d₂ + 1) (d₁ + 1) z y x]
        have hE : ((d₁ + d₂ + 1 + ((d₁ + 1) + (d₂ + 1)) * (d₃ + 1)) + (d₁ + (d₁ + 1) * (d₂ + 1))) % 2 =
            ((d₁ + (d₁ + (d₁ + 1) * ((d₂ + 1) + (d₃ + 1))) + (d₂ + (d₂ + 1) * (d₃ + 1))) + 1) % 2 := by
          have heq : (d₁ + d₂ + 1 + ((d₁ + 1) + (d₂ + 1)) * (d₃ + 1)) + (d₁ + (d₁ + 1) * (d₂ + 1)) =
              (d₁ + (d₁ + (d₁ + 1) * ((d₂ + 1) + (d₃ + 1))) + (d₂ + (d₂ + 1) * (d₃ + 1))) + 1 := by
            rw [Int.add_mul (d₁ + 1) (d₂ + 1) (d₃ + 1), Int.mul_add (d₁ + 1) (d₂ + 1) (d₃ + 1)]; omega
          rw [heq]
        rw [sgnMul_mod_eq hE, sgnMul_add_one, neg_add_cancel_left]
      | cons d₃ z r3 =>
        exact dgB_stasheff_ge_4 D (.cons d₁ x (.cons d₂ y (.cons d₃ z r3)))
          (by cases r3 <;> simp [chainLen])

private def dgToAInf {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom) :
    AInfCat Obj Hom where
  b := dgB D
  b_multiAdd := dgB_multiAdd D
  stasheff := dgB_stasheff D
  unit := D.id
  b_one_unit X := by
    simp only [dgB]
    have h0 : (-1 : Int) + 1 = 0 := rfl
    rw [h0]
    exact D.diff_id X
  b_two_unit_left d x := by
    simp only [dgB]
    have h0 : (-1 : Int) + 1 = 0 := rfl
    rw [h0, Int.zero_mul, Int.add_zero, D.comp_id_right, sgnMul_neg_one, neg_neg]
  b_two_unit_right d x := by
    simp only [dgB]
    have h0 : (-1 : Int) + 1 = 0 := rfl
    rw [h0, Int.mul_zero, Int.add_zero, D.comp_id_left]
  b_higher_unit pre post hlen := dgB_len_ge_3 D _ hlen

end OMA.P_mo_249303

theorem OMA.solution : type_of% @OMA.S_mo_249303.main := by
  constructor
  · intro Obj CHom C
    exact ⟨OMA.P_mo_249303.yonedaHomAb CHom, OMA.P_mo_249303.yonedaDG C,
      OMA.P_mo_249303.yonedaFunctor C, OMA.P_mo_249303.yonedaEv C,
      OMA.P_mo_249303.yonedaH C, OMA.P_mo_249303.yoneda_retract C⟩
  · intro Obj Hom D
    refine ⟨OMA.P_mo_249303.dgToAInf D, fun _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => rfl, fun _ _ γ h => OMA.P_mo_249303.dgB_len_ge_3 D γ h⟩
