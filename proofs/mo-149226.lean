import OMAStatements.S_mo_149226

open OMA.S_mo_149226
open FirstOrder Language

/-!
# Proof for mo-149226: Cardinality of Grothendieck Rings in Model Theory
-/

private lemma realize_eqVars' {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M) :
    (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) := by
  induction n with
  | zero => simp [eqVars, Fin.foldr_zero]
  | succ n ih =>
    simp only [eqVars, Fin.foldr_succ, Formula.realize_inf, Formula.realize_equal,
      Term.realize_var]
    have hih := ih (fun i => f i.succ) (fun i => g i.succ)
    change _ ∧ (eqVars (L := L) (fun i => f i.succ) (fun i => g i.succ)).Realize v ↔ _
    exact ⟨fun ⟨h0, hs⟩ => Fin.forall_fin_succ.2 ⟨h0, hih.1 hs⟩,
      fun h => ⟨h 0, hih.2 (fun i => h i.succ)⟩⟩

private lemma realize_eqTuple' {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {n : ℕ} (a x : Fin n → M) :
    (eqTuple (L := L) a).Realize (Sum.elim id x) ↔ x = a := by
  simp only [eqTuple, realize_eqVars', Function.comp_apply, Sum.elim_inr, Sum.elim_inl, id_eq]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

private lemma tagZero_ne_tagOne' {M : Type} [Nontrivial M] : (tagZero : M) ≠ tagOne :=
  Classical.choose_spec (Classical.choose_spec (exists_pair_ne M))

private def disjLeft' {m n : ℕ} {M : Type} (x : Fin (1 + (m + n)) → M) : Fin m → M :=
  fun i => x (Fin.natAdd 1 (Fin.castAdd n i))

private def disjRight' {m n : ℕ} {M : Type} (x : Fin (1 + (m + n)) → M) : Fin n → M :=
  fun j => x (Fin.natAdd 1 (Fin.natAdd m j))

private def mkDisj' {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    Fin (1 + (m + n)) → M :=
  fun i =>
    if h0 : i.1 = 0 then t
    else if h1 : i.1 - 1 < m then l ⟨i.1 - 1, h1⟩
    else r ⟨i.1 - 1 - m, by omega⟩

private lemma mkDisj'_zero {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    mkDisj' t l r 0 = t := by
  simp [mkDisj']

private lemma disjLeft'_mkDisj' {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    disjLeft' (mkDisj' t l r) = l := by
  ext i; simp [disjLeft', mkDisj']

private lemma disjRight'_mkDisj' {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    disjRight' (mkDisj' t l r) = r := by
  ext j
  have hj := j.isLt
  simp only [disjRight', mkDisj', Fin.natAdd, Fin.val_mk]
  split_ifs <;> try omega
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma mkDisj'_eta {m n : ℕ} {M : Type} (x : Fin (1 + (m + n)) → M) :
    mkDisj' (x 0) (disjLeft' x) (disjRight' x) = x := by
  ext i
  simp only [mkDisj', disjLeft', disjRight']
  split_ifs with h0 h1
  · congr 1; ext; exact h0.symm
  · congr 1; ext; simp [Fin.natAdd]; omega
  · congr 1; ext; simp [Fin.natAdd]; omega

private lemma mem_disjUnion_iff' {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) (x : Fin (1 + (A.arity + B.arity)) → M) :
    x ∈ (disjUnion A B).ext ↔
      (x 0 = tagZero ∧ disjLeft' x ∈ A.ext ∧ ∀ j, disjRight' x j = tagZero) ∨
      (x 0 = tagOne ∧ (∀ i, disjLeft' x i = tagZero) ∧ disjRight' x ∈ B.ext) := by
  change (disjUnion A B).formula.Realize (Sum.elim id x) ↔ _
  dsimp only [disjUnion]
  simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
    Term.realize_var, Formula.realize_relabel, realize_eqVars',
    Sum.elim_inr, Sum.elim_inl, id_eq]
  have hL : Sum.elim id x ∘ Sum.elim Sum.inl
      (fun i => Sum.inr (Fin.natAdd 1 (Fin.castAdd B.arity i))) = Sum.elim id (disjLeft' x) := by
    ext s; rcases s with m | i <;> rfl
  have hR : Sum.elim id x ∘ Sum.elim Sum.inl
      (fun j => Sum.inr (Fin.natAdd 1 (Fin.natAdd A.arity j))) = Sum.elim id (disjRight' x) := by
    ext s; rcases s with m | j <;> rfl
  rw [hL, hR]
  dsimp only [DefSet.ext]
  tauto

private def prodLeft' {m n : ℕ} {M : Type} (x : Fin (m + n) → M) : Fin m → M :=
  fun i => x (Fin.castAdd n i)

private def prodRight' {m n : ℕ} {M : Type} (x : Fin (m + n) → M) : Fin n → M :=
  fun j => x (Fin.natAdd m j)

private def mkProd' {m n : ℕ} {M : Type} (l : Fin m → M) (r : Fin n → M) : Fin (m + n) → M :=
  fun i => if h : i.1 < m then l ⟨i.1, h⟩ else r ⟨i.1 - m, by omega⟩

private lemma prodLeft'_mkProd' {m n : ℕ} {M : Type} (l : Fin m → M) (r : Fin n → M) :
    prodLeft' (mkProd' l r) = l := by
  ext i; simp [prodLeft', mkProd']

private lemma prodRight'_mkProd' {m n : ℕ} {M : Type} (l : Fin m → M) (r : Fin n → M) :
    prodRight' (mkProd' l r) = r := by
  ext j
  have hj := j.isLt
  simp only [prodRight', mkProd', Fin.natAdd, Fin.val_mk]
  split_ifs <;> try omega
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma mkProd'_eta {m n : ℕ} {M : Type} (x : Fin (m + n) → M) :
    mkProd' (prodLeft' x) (prodRight' x) = x := by
  ext i
  simp only [mkProd', prodLeft', prodRight']
  split_ifs with h
  · rfl
  · congr 1; ext; simp [Fin.natAdd]; omega

private lemma mem_prodSet_iff' {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A B : DefSet L M) (x : Fin (A.arity + B.arity) → M) :
    x ∈ (prodSet A B).ext ↔ prodLeft' x ∈ A.ext ∧ prodRight' x ∈ B.ext := by
  change (prodSet A B).formula.Realize (Sum.elim id x) ↔ _
  dsimp only [prodSet]
  simp only [Formula.realize_inf, Formula.realize_relabel]
  have hL : Sum.elim id x ∘ Sum.elim Sum.inl (fun i => Sum.inr (Fin.castAdd B.arity i)) =
      Sum.elim id (prodLeft' x) := by ext s; rcases s with m | i <;> rfl
  have hR : Sum.elim id x ∘ Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd A.arity j)) =
      Sum.elim id (prodRight' x) := by ext s; rcases s with m | j <;> rfl
  rw [hL, hR]
  rfl

private noncomputable def disjExtEquiv' {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) : (disjUnion A B).ext ≃ A.ext ⊕ B.ext := by
  classical
  refine
    { toFun := fun ⟨x, hx⟩ =>
        if h : x 0 = tagZero then
          Sum.inl ⟨disjLeft' x, by
            rw [mem_disjUnion_iff'] at hx
            rcases hx with ⟨_, hA, _⟩ | ⟨hx1, _⟩
            · exact hA
            · exact absurd (h.symm.trans hx1) tagZero_ne_tagOne'⟩
        else
          Sum.inr ⟨disjRight' x, by
            rw [mem_disjUnion_iff'] at hx
            rcases hx with ⟨hx0, _⟩ | ⟨_, _, hB⟩
            · exact absurd hx0 h
            · exact hB⟩
      invFun := Sum.elim
        (fun a => ⟨mkDisj' tagZero a.1 (fun _ => tagZero), by
          rw [mem_disjUnion_iff']; left
          exact ⟨mkDisj'_zero _ _ _, by simp [disjLeft'_mkDisj', a.2],
            fun j => congrFun (disjRight'_mkDisj' _ _ _) j⟩⟩)
        (fun b => ⟨mkDisj' tagOne (fun _ => tagZero) b.1, by
          rw [mem_disjUnion_iff']; right
          exact ⟨mkDisj'_zero _ _ _, fun i => congrFun (disjLeft'_mkDisj' _ _ _) i,
            by simp [disjRight'_mkDisj', b.2]⟩⟩)
      left_inv := fun ⟨x, hx⟩ => by
        rw [mem_disjUnion_iff'] at hx
        dsimp only
        split_ifs with h
        · rcases hx with ⟨_, _, hxr⟩ | ⟨hx1, _⟩
          · ext1; dsimp only; conv_rhs => rw [← mkDisj'_eta x, h, funext hxr]
            rfl
          · exact absurd (h.symm.trans hx1) tagZero_ne_tagOne'
        · rcases hx with ⟨hx0, _⟩ | ⟨hx1, hxl, _⟩
          · exact absurd hx0 h
          · ext1; dsimp only; conv_rhs => rw [← mkDisj'_eta x, hx1, funext hxl]
            rfl
      right_inv := fun s => by
        rcases s with ⟨a, ha⟩ | ⟨b, hb⟩
        · simp [mkDisj'_zero, disjLeft'_mkDisj']
        · simp [mkDisj'_zero, tagZero_ne_tagOne'.symm, disjRight'_mkDisj'] }

private def prodExtEquiv' {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A B : DefSet L M) : (prodSet A B).ext ≃ A.ext × B.ext where
  toFun x := ⟨⟨prodLeft' x.1, (mem_prodSet_iff' A B x.1).1 x.2 |>.1⟩,
    ⟨prodRight' x.1, (mem_prodSet_iff' A B x.1).1 x.2 |>.2⟩⟩
  invFun p := ⟨mkProd' p.1.1 p.2.1, (mem_prodSet_iff' A B _).2
    ⟨by simp [prodLeft'_mkProd', p.1.2], by simp [prodRight'_mkProd', p.2.2]⟩⟩
  left_inv x := by ext1; exact mkProd'_eta x.1
  right_inv p := by ext1 <;> simp [prodLeft'_mkProd', prodRight'_mkProd']

private noncomputable def defBijectionToEquiv {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {A B : DefSet L M} (f : DefBijection A B) : A.ext ≃ B.ext :=
  Equiv.ofBijective
    (fun x => ⟨Classical.choose (f.left_unique x.1 x.2).exists,
      f.graph_mem_right x.1 _ (Classical.choose_spec (f.left_unique x.1 x.2).exists)⟩)
    ⟨fun x₁ x₂ h => by
      have h1 := Classical.choose_spec (f.left_unique x₁.1 x₁.2).exists
      have h2 := Classical.choose_spec (f.left_unique x₂.1 x₂.2).exists
      have heq : Classical.choose (f.left_unique x₁.1 x₁.2).exists =
          Classical.choose (f.left_unique x₂.1 x₂.2).exists := congrArg Subtype.val h
      rw [← heq] at h2
      have hy : Classical.choose (f.left_unique x₁.1 x₁.2).exists ∈ B.ext :=
        f.graph_mem_right x₁.1 _ h1
      obtain ⟨_, _, huniq⟩ := f.right_unique _ hy
      exact Subtype.ext ((huniq _ h1).trans (huniq _ h2).symm),
    fun y => by
      obtain ⟨x, hx, _⟩ := f.right_unique y.1 y.2
      have hxA : x ∈ A.ext := f.graph_mem_left x y.1 hx
      refine ⟨⟨x, hxA⟩, Subtype.ext ?_⟩
      exact (f.left_unique x hxA).unique (Classical.choose_spec (f.left_unique x hxA).exists) hx⟩

/-! ## Basic Algebraic Lemmas in `K₀(M)` -/

private lemma classOf_eq_of_defBijection {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    {A B : DefSet L M} (h : Nonempty (DefBijection A B)) :
    classOf A = classOf B := by
  unfold classOf
  congr 1
  ext1
  · exact Quotient.sound h
  · rfl

private lemma classOf_empty {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M] :
    classOf (emptySet L M) = 0 := rfl

private lemma classOf_unit {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M] :
    classOf (unitSet L M) = 1 := rfl

private lemma classOf_disjUnion {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) :
    classOf (disjUnion A B) = classOf A + classOf B :=
  Quotient.sound ⟨0, by dsimp only; rw [add_zero, add_zero, add_zero]; rfl⟩

private lemma classOf_prodSet {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) :
    classOf (prodSet A B) = classOf A * classOf B :=
  Quotient.sound ⟨0, by
    dsimp only
    let pM : K0Monoid L M := Quotient.mk (K0Setoid L M) (prodSet A B)
    let aM : K0Monoid L M := Quotient.mk (K0Setoid L M) A
    let bM : K0Monoid L M := Quotient.mk (K0Setoid L M) B
    change pM + (aM * 0 + 0 * bM) + 0 = aM * bM + 0 * 0 + 0 + 0
    rw [mul_zero, zero_mul, mul_zero, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
    rfl⟩

private lemma k0_eq_classOf_sub {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (x : K₀ L M) : ∃ A B : DefSet L M, x = classOf A - classOf B := by
  refine Quotient.inductionOn x fun p => ?_
  rcases p with ⟨p1, p2⟩
  refine Quotient.inductionOn p1 fun A => ?_
  refine Quotient.inductionOn p2 fun B => ?_
  refine ⟨A, B, ?_⟩
  rw [sub_eq_add_neg]
  exact Quotient.sound ⟨0, by
    dsimp only
    let aM : K0Monoid L M := Quotient.mk (K0Setoid L M) A
    let bM : K0Monoid L M := Quotient.mk (K0Setoid L M) B
    change aM + (0 + bM) + 0 = aM + 0 + bM + 0
    rw [zero_add, add_zero, add_zero, add_zero]⟩

/-! ## Part 1: Universal Property of `K₀(M)` -/

private lemma part1_universal_property (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M]
    (R : Type) [CommRing R] (χ : WeakEulerChar L M R) :
    ∃! f : K₀ L M →+* R, ∀ A : DefSet L M, f (classOf A) = χ.toFun A := by
  let gMon : K0Monoid L M → R :=
    Quotient.lift χ.toFun (fun _ _ h => χ.map_bijection h)
  have hg_zero : gMon 0 = 0 := χ.map_empty
  have hg_one : gMon 1 = 1 := χ.map_unit
  have hg_add : ∀ a b : K0Monoid L M, gMon (a + b) = gMon a + gMon b := fun a b =>
    Quotient.inductionOn₂ a b fun A B => χ.map_disjUnion A B
  have hg_mul : ∀ a b : K0Monoid L M, gMon (a * b) = gMon a * gMon b := fun a b =>
    Quotient.inductionOn₂ a b fun A B => χ.map_prodSet A B
  let fFun : K₀ L M → R :=
    Quotient.lift (fun p => gMon p.1 - gMon p.2) (fun p q ⟨e, h⟩ => by
      have heq := congrArg gMon h
      simp only [hg_add] at heq
      have heq' : gMon p.1 + gMon q.2 = gMon q.1 + gMon p.2 := add_right_cancel heq
      exact sub_eq_sub_iff_add_eq_add.2 heq')
  let f : K₀ L M →+* R :=
    { toFun := fFun
      map_one' := by
        change gMon 1 - gMon 0 = 1
        rw [hg_one, hg_zero, sub_zero]
      map_mul' := fun x y => Quotient.inductionOn₂ x y fun p q => by
        change gMon (p.1 * q.1 + p.2 * q.2) - gMon (p.1 * q.2 + p.2 * q.1) =
          (gMon p.1 - gMon p.2) * (gMon q.1 - gMon q.2)
        simp only [hg_add, hg_mul, sub_mul, mul_sub]
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        ac_rfl
      map_zero' := by
        change gMon 0 - gMon 0 = 0
        rw [sub_self]
      map_add' := fun x y => Quotient.inductionOn₂ x y fun p q => by
        change gMon (p.1 + q.1) - gMon (p.2 + q.2) =
          (gMon p.1 - gMon p.2) + (gMon q.1 - gMon q.2)
        simp only [hg_add, sub_eq_add_neg, neg_add]
        ac_rfl }
  refine ⟨f, fun A => ?_, fun f' hf' => ?_⟩
  · change gMon (Quotient.mk (K0Setoid L M) A) - gMon 0 = χ.toFun A
    rw [hg_zero, sub_zero]
    rfl
  · ext x
    obtain ⟨A, B, rfl⟩ := k0_eq_classOf_sub x
    simp only [map_sub, hf', show f (classOf A) = χ.toFun A from by
      change gMon (Quotient.mk (K0Setoid L M) A) - gMon 0 = χ.toFun A
      rw [hg_zero, sub_zero]; rfl,
      show f (classOf B) = χ.toFun B from by
      change gMon (Quotient.mk (K0Setoid L M) B) - gMon 0 = χ.toFun B
      rw [hg_zero, sub_zero]; rfl]

/-! ## Part 2: Triviality (`|K₀(M)| = 1`) -/

private noncomputable def erasePoint_disjUnion_unit {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] (A : DefSet L M) {a : Fin A.arity → M} (ha : a ∈ A.ext) :
    DefBijection (disjUnion (erasePoint A a) (unitSet L M)) A := by
  classical
  have hunit : Unique (unitSet L M).ext :=
    ⟨⟨⟨Fin.elim0, Formula.realize_top.2 trivial⟩⟩,
     fun ⟨_, _⟩ => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
  let e : (disjUnion (erasePoint A a) (unitSet L M)).ext ≃ A.ext :=
    (disjExtEquiv' (erasePoint A a) (unitSet L M)).trans
      { toFun := Sum.elim (fun x => ⟨x.1, (Formula.realize_inf.1 x.2).1⟩) (fun _ => ⟨a, ha⟩)
        invFun := fun x =>
          if h : x.1 = a then Sum.inr default
          else Sum.inl ⟨x.1, Formula.realize_inf.2 ⟨x.2, by
            change (eqTuple a).not.Realize (Sum.elim id (x.1 : Fin A.arity → M))
            rw [Formula.realize_not, realize_eqTuple']
            exact h⟩⟩
        left_inv := fun s => by
          rcases s with ⟨x, hx⟩ | ⟨u, hu⟩
          · dsimp only [Sum.elim]
            let x' : Fin A.arity → M := x
            have hne : x' ≠ a := by
              have hnot : (eqTuple a).not.Realize (Sum.elim id x') := (Formula.realize_inf.1 hx).2
              rwa [Formula.realize_not, realize_eqTuple'] at hnot
            split_ifs with h
            · exact absurd h hne
            · rfl
          · dsimp only [Sum.elim]
            rw [dif_pos rfl]
            congr 1
            exact Subsingleton.elim _ _
        right_inv := fun ⟨x, hx⟩ => by
          dsimp only
          split_ifs with h
          · exact Subtype.ext h.symm
          · rfl }
  let g : L.Formula (M ⊕ (Fin (disjUnion (erasePoint A a) (unitSet L M)).arity ⊕ Fin A.arity)) :=
    (disjUnion (erasePoint A a) (unitSet L M)).formula.relabel
        (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
      (((Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagZero)) ⊓
          eqVars (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd 0 i))))
            (fun i => Sum.inr (Sum.inr i))) ⊔
        ((Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagOne)) ⊓
          eqVars (fun i => Sum.inr (Sum.inr i)) (fun i => Sum.inl (a i))))
  refine DefBijection.ofEquiv e g (fun x y => ?_)
  dsimp only [g]
  simp only [Formula.realize_inf, Formula.realize_relabel]
  have hx_comp : Sum.elim id (Sum.elim x y) ∘
      Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) = Sum.elim id x := by
    ext s; rcases s with m | i <;> rfl
  rw [hx_comp]
  constructor
  · rintro ⟨hx, h2⟩
    rw [Formula.realize_sup] at h2
    simp only [Formula.realize_inf, Formula.realize_equal, Term.realize_var,
      realize_eqVars', Sum.elim_inr, Sum.elim_inl, id_eq] at h2
    rcases h2 with ⟨hx0, hxy⟩ | ⟨hx1, hya⟩
    · refine ⟨hx, ?_⟩
      have hx' := (mem_disjUnion_iff' (erasePoint A a) (unitSet L M) x).1 hx
      rcases hx' with ⟨_, hA', _⟩ | ⟨hx1, _⟩
      · have hde : disjExtEquiv' (erasePoint A a) (unitSet L M) ⟨x, hx⟩ =
            Sum.inl ⟨disjLeft' x, hA'⟩ := by
          dsimp only [disjExtEquiv']
          rw [Equiv.coe_fn_mk, dif_pos hx0]
        dsimp only [e, Equiv.trans_apply, Equiv.coe_fn_mk]
        rw [hde, Sum.elim_inl]
        exact (funext hxy).symm
      · exact absurd (hx0.symm.trans hx1) tagZero_ne_tagOne'
    · refine ⟨hx, ?_⟩
      have hx' := (mem_disjUnion_iff' (erasePoint A a) (unitSet L M) x).1 hx
      rcases hx' with ⟨hx0, _⟩ | ⟨_, _, hB'⟩
      · exact absurd (hx0.symm.trans hx1) tagZero_ne_tagOne'
      · have hde : disjExtEquiv' (erasePoint A a) (unitSet L M) ⟨x, hx⟩ =
            Sum.inr ⟨disjRight' x, hB'⟩ := by
          dsimp only [disjExtEquiv']
          rw [Equiv.coe_fn_mk, dif_neg (fun h => tagZero_ne_tagOne' (h.symm.trans hx1))]
        dsimp only [e, Equiv.trans_apply, Equiv.coe_fn_mk]
        rw [hde, Sum.elim_inr]
        exact funext hya
  · rintro ⟨hx, rfl⟩
    refine ⟨hx, ?_⟩
    rw [Formula.realize_sup]
    simp only [Formula.realize_inf, Formula.realize_equal, Term.realize_var,
      realize_eqVars', Sum.elim_inr, Sum.elim_inl, id_eq]
    have hx' := (mem_disjUnion_iff' (erasePoint A a) (unitSet L M) x).1 hx
    rcases hx' with ⟨hx0, hA', _⟩ | ⟨hx1, _, hB'⟩
    · left
      have hde : disjExtEquiv' (erasePoint A a) (unitSet L M) ⟨x, hx⟩ =
          Sum.inl ⟨disjLeft' x, hA'⟩ := by
        dsimp only [disjExtEquiv']
        rw [Equiv.coe_fn_mk, dif_pos hx0]
      dsimp only [e, Equiv.trans_apply, Equiv.coe_fn_mk]
      rw [hde, Sum.elim_inl]
      exact ⟨hx0, fun _ => rfl⟩
    · right
      have hde : disjExtEquiv' (erasePoint A a) (unitSet L M) ⟨x, hx⟩ =
          Sum.inr ⟨disjRight' x, hB'⟩ := by
        dsimp only [disjExtEquiv']
        rw [Equiv.coe_fn_mk, dif_neg (fun h => tagZero_ne_tagOne' (h.symm.trans hx1))]
      dsimp only [e, Equiv.trans_apply, Equiv.coe_fn_mk]
      rw [hde, Sum.elim_inr]
      exact ⟨hx1, fun _ => rfl⟩

private lemma classOf_eq_classOf_erasePoint_add_one {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] (A : DefSet L M) {a : Fin A.arity → M} (ha : a ∈ A.ext) :
    classOf A = classOf (erasePoint A a) + 1 := by
  have h1 := classOf_eq_of_defBijection ⟨erasePoint_disjUnion_unit A ha⟩
  rw [classOf_disjUnion, classOf_unit] at h1
  exact h1.symm

private noncomputable def erasePoint_disjUnion_unit_left {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] (B : DefSet L M) :
    DefBijection (erasePoint (disjUnion (unitSet L M) B)
      (mkDisj' tagZero Fin.elim0 (fun _ => tagZero))) B := by
  classical
  let x0 : Fin (disjUnion (unitSet L M) B).arity → M := mkDisj' tagZero Fin.elim0 (fun _ => tagZero)
  have hx0_mem : ∀ x : Fin (disjUnion (unitSet L M) B).arity → M,
      x ∈ (erasePoint (disjUnion (unitSet L M) B) x0).ext ↔
      x 0 = tagOne ∧ (∀ i, disjLeft' x i = tagZero) ∧ disjRight' x ∈ B.ext := fun x => by
    have hmem_erase : x ∈ (erasePoint (disjUnion (unitSet L M) B) x0).ext ↔
        x ∈ (disjUnion (unitSet L M) B).ext ∧ (eqTuple (L := L) x0).not.Realize (Sum.elim id x) :=
      Formula.realize_inf
    have hnot_eq : (eqTuple (L := L) x0).not.Realize (Sum.elim id x) ↔ x ≠ x0 := by
      rw [Formula.realize_not]
      exact not_congr (realize_eqTuple' x0 x)
    rw [hmem_erase, mem_disjUnion_iff' (unitSet L M) B x, hnot_eq]
    constructor
    · rintro ⟨⟨hx0, hU, hxr⟩ | ⟨hx1, hxl, hB⟩, hne⟩
      · exfalso; apply hne
        rw [← mkDisj'_eta x, hx0, funext hxr]
        congr 1; exact funext (fun i => Fin.elim0 (Fin.cast rfl i))
      · exact ⟨hx1, hxl, hB⟩
    · rintro ⟨hx1, hxl, hB⟩
      refine ⟨Or.inr ⟨hx1, hxl, hB⟩, fun heq => ?_⟩
      have h0 : x 0 = x0 0 := congrFun heq 0
      rw [hx1] at h0
      change tagOne = tagZero at h0
      exact tagZero_ne_tagOne' h0.symm
  let e : (erasePoint (disjUnion (unitSet L M) B) x0).ext ≃ B.ext :=
    { toFun := fun ⟨x, hx⟩ => ⟨disjRight' x, ((hx0_mem x).1 hx).2.2⟩
      invFun := fun ⟨b, hb⟩ => ⟨mkDisj' tagOne (fun i => Fin.elim0 (i.cast rfl)) b, (hx0_mem _).2
        ⟨mkDisj'_zero _ _ _, fun i => Fin.elim0 (i.cast rfl), by
          rw [disjRight'_mkDisj']; exact hb⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        obtain ⟨hx1, hxl, _⟩ := (hx0_mem x).1 hx
        ext1; dsimp only
        conv_rhs => rw [← mkDisj'_eta x, hx1]
        congr 1; exact funext (fun i => Fin.elim0 (Fin.cast rfl i))
      right_inv := fun ⟨b, hb⟩ => by
        ext1; exact disjRight'_mkDisj' _ _ _ }
  let g : L.Formula (M ⊕ (Fin (erasePoint (disjUnion (unitSet L M) B) x0).arity ⊕ Fin B.arity)) :=
    (erasePoint (disjUnion (unitSet L M) B) x0).formula.relabel
        (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
      eqVars (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd (unitSet L M).arity j))))
        (fun j => Sum.inr (Sum.inr j))
  refine DefBijection.ofEquiv e g (fun x y => ?_)
  dsimp only [g]
  simp only [Formula.realize_inf, Formula.realize_relabel, realize_eqVars',
    Sum.elim_inr]
  have hx_comp : Sum.elim id (Sum.elim x y) ∘
      Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) = Sum.elim id x := by
    ext s; rcases s with m | i <;> rfl
  rw [hx_comp]
  constructor
  · rintro ⟨hx, hxy⟩
    refine ⟨hx, ?_⟩
    exact funext (fun j => (hxy j).symm)
  · rintro ⟨hx, rfl⟩
    exact ⟨hx, fun _ => rfl⟩

private lemma part2_triviality_iff (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M] :
    Subsingleton (K₀ L M) ↔
      ∃ (A : DefSet L M) (a : Fin A.arity → M),
        a ∈ A.ext ∧ Nonempty (DefBijection A (erasePoint A a)) := by
  constructor
  · intro hsub
    have h10 : (1 : K₀ L M) = (0 : K₀ L M) := Subsingleton.elim 1 0
    have hex : ∃ e : K0Monoid L M,
        (1 : K0Monoid L M) + 0 + e = 0 + 0 + e := Quotient.exact h10
    obtain ⟨e, he⟩ := hex
    refine Quotient.inductionOn e (fun B => ?_) he
    intro heq
    let bM : K0Monoid L M := Quotient.mk (K0Setoid L M) B
    have h0B : (0 : K0Monoid L M) + bM = bM := zero_add bM
    simp only [add_zero] at heq
    change (1 : K0Monoid L M) + bM = 0 + bM at heq
    rw [h0B] at heq
    change Quotient.mk (K0Setoid L M) (disjUnion (unitSet L M) B) =
      Quotient.mk (K0Setoid L M) B at heq
    have hbij : Nonempty (DefBijection (disjUnion (unitSet L M) B) B) := Quotient.exact heq
    obtain ⟨f⟩ := hbij
    let x0 : Fin (disjUnion (unitSet L M) B).arity → M :=
      mkDisj' tagZero Fin.elim0 (fun _ => tagZero)
    have hx0 : x0 ∈ (disjUnion (unitSet L M) B).ext := by
      rw [mem_disjUnion_iff']; left
      exact ⟨mkDisj'_zero _ _ _, Formula.realize_top.2 trivial,
        fun j => congrFun (disjRight'_mkDisj' _ _ _) j⟩
    exact ⟨disjUnion (unitSet L M) B, x0, hx0,
      ⟨f.trans (erasePoint_disjUnion_unit_left B).symm⟩⟩
  · rintro ⟨A, a, ha, ⟨f⟩⟩
    have hA : classOf A = classOf (erasePoint A a) := classOf_eq_of_defBijection ⟨f⟩
    have hA1 : classOf A = classOf (erasePoint A a) + 1 := classOf_eq_classOf_erasePoint_add_one A ha
    have h01 : (0 : K₀ L M) = 1 := by
      have : classOf A + 0 = classOf A + 1 := by
        calc classOf A + 0 = classOf A := add_zero _
          _ = classOf (erasePoint A a) + 1 := hA1
          _ = classOf A + 1 := by rw [← hA]
      exact add_left_cancel this
    exact ⟨fun x y => by rw [← mul_one x, ← mul_one y, ← h01, mul_zero, mul_zero]⟩

/-! ## Part 3: The Infinite Successor Structure `(ℕ, S)` -/

private lemma part3_succ_nat_trivial : Subsingleton (K₀ succLang ℕ) := by
  rw [part2_triviality_iff]
  let a : Fin (univSet succLang ℕ).arity → ℕ := fun _ => 0
  let zeroU : Fin (univSet succLang ℕ).arity := Fin.cast rfl (0 : Fin 1)
  let zeroE : Fin (erasePoint (univSet succLang ℕ) a).arity := Fin.cast rfl (0 : Fin 1)
  refine ⟨univSet succLang ℕ, a, Formula.realize_top.2 trivial, ?_⟩
  let sSym : succLang.Functions 1 := by simp [succLang]; exact ()
  let e : (univSet succLang ℕ).ext ≃ (erasePoint (univSet succLang ℕ) a).ext :=
    { toFun := fun ⟨x, _⟩ => ⟨fun _ => Nat.succ (x zeroU),
        Formula.realize_inf.2 ⟨Formula.realize_top.2 trivial, by
          change (eqTuple a).not.Realize (Sum.elim id (fun _ : Fin (univSet succLang ℕ).arity => Nat.succ (x zeroU)))
          rw [Formula.realize_not, realize_eqTuple']
          intro h
          have h0 := congrFun h zeroU
          exact Nat.succ_ne_zero (x zeroU) h0⟩⟩
      invFun := fun ⟨y, _⟩ => ⟨fun _ => Nat.pred (y zeroE), Formula.realize_top.2 trivial⟩
      left_inv := fun ⟨x, _⟩ => by
        ext i
        have hi : i = zeroU := by
          dsimp [univSet] at i zeroU
          cases i; cases zeroU; congr 1; omega
        change Nat.pred (Nat.succ (x zeroU)) = x i
        rw [Nat.pred_succ]; exact congrArg x hi.symm
      right_inv := fun ⟨y, hy⟩ => by
        ext i
        have hi : i = zeroE := by
          dsimp [erasePoint, univSet] at i zeroE
          cases i; cases zeroE; congr 1; omega
        let y' : Fin (univSet succLang ℕ).arity → ℕ := y
        have hne : y' ≠ a := by
          have hnot : (eqTuple a).not.Realize (Sum.elim id y') := (Formula.realize_inf.1 hy).2
          rwa [Formula.realize_not, realize_eqTuple'] at hnot
        have hy0 : y zeroE ≠ 0 := fun h0 =>
          hne (funext (fun j => by
            have hj : j = zeroU := by
              dsimp [univSet] at j zeroU
              cases j; cases zeroU; congr 1; omega
            rw [hj]; exact h0))
        change Nat.succ (Nat.pred (y zeroE)) = y i
        rw [Nat.succ_pred_eq_of_ne_zero hy0]; exact congrArg y hi.symm }
  let g : succLang.Formula (ℕ ⊕ (Fin (univSet succLang ℕ).arity ⊕
      Fin (erasePoint (univSet succLang ℕ) a).arity)) :=
    (Term.var (Sum.inr (Sum.inr zeroE))).equal
      (Term.func sSym ![Term.var (Sum.inr (Sum.inl zeroU))])
  refine ⟨DefBijection.ofEquiv e g (fun x y => ?_)⟩
  dsimp only [g]
  simp only [Formula.realize_equal, Term.realize_var, Term.realize_func,
    Sum.elim_inr]
  have hvec : (fun i => @Term.realize succLang ℕ _ _ (Sum.elim id (Sum.elim x y))
      (![Term.var (Sum.inr (Sum.inl zeroU))] i)) = ![x zeroU] := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi]; rfl
  have hs : Structure.funMap sSym ![x zeroU] = Nat.succ (x zeroU) := by
    change (if h : 1 = 1 then fun v : Fin 1 → ℕ => Nat.succ (v (Fin.cast h.symm 0))
      else Empty.elim _) ![x zeroU] = Nat.succ (x zeroU)
    rw [dif_pos rfl]
    rfl
  rw [hvec, hs]
  constructor
  · intro hxy
    refine ⟨Formula.realize_top.2 trivial, ?_⟩
    ext i
    have hi : i = zeroE := by
      dsimp [erasePoint, univSet] at i zeroE
      cases i; cases zeroE; congr 1; omega
    change y i = Nat.succ (x zeroU)
    rw [← hxy]; exact congrArg y hi
  · rintro ⟨_, rfl⟩
    rfl

/-! ## Part 4: Finite Structures Have `K₀(M) ≃+* ℤ` -/

private lemma card_erasePoint {L : Language.{0, 0}} {M : Type} [L.Structure M] [Fintype M]
    (A : DefSet L M) {a : Fin A.arity → M} (ha : a ∈ A.ext) :
    letI : Fintype A.ext := Fintype.ofFinite _
    letI : Fintype (erasePoint A a).ext := Fintype.ofFinite _
    Fintype.card A.ext = Fintype.card (erasePoint A a).ext + 1 := by
  classical
  let : Fintype A.ext := Fintype.ofFinite _
  let : Fintype (erasePoint A a).ext := Fintype.ofFinite _
  let e : A.ext ≃ (erasePoint A a).ext ⊕ Unit :=
    { toFun := fun x =>
        if h : x.1 = a then Sum.inr ()
        else Sum.inl ⟨x.1, Formula.realize_inf.2 ⟨x.2, by
          change (eqTuple a).not.Realize (Sum.elim id (x.1 : Fin A.arity → M))
          rw [Formula.realize_not, realize_eqTuple']; exact h⟩⟩
      invFun := Sum.elim (fun x => ⟨x.1, (Formula.realize_inf.1 x.2).1⟩) (fun _ => ⟨a, ha⟩)
      left_inv := fun ⟨x, hx⟩ => by
        dsimp only
        split_ifs with h
        · exact Subtype.ext h.symm
        · rfl
      right_inv := fun s => by
        rcases s with ⟨x, hx⟩ | ⟨⟩
        · dsimp only [Sum.elim]
          let x' : Fin A.arity → M := x
          have hne : x' ≠ a := by
            have hnot : (eqTuple a).not.Realize (Sum.elim id x') := (Formula.realize_inf.1 hx).2
            rwa [Formula.realize_not, realize_eqTuple'] at hnot
          split_ifs with h
          · exact absurd h hne
          · rfl
        · dsimp only [Sum.elim]
          rw [dif_pos rfl] }
  simpa [Fintype.card_sum] using Fintype.card_congr e

private lemma classOf_eq_natCard {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    [Fintype M] (n : ℕ) :
    ∀ A : DefSet L M,
      letI : Fintype A.ext := Fintype.ofFinite _
      Fintype.card A.ext = n → classOf A = (n : K₀ L M) := by
  induction n with
  | zero =>
    intro A hA
    let : Fintype A.ext := Fintype.ofFinite _
    have hempty : IsEmpty A.ext := Fintype.card_eq_zero_iff.1 hA
    have hbij : DefBijection A (emptySet L M) :=
      { graph := ⊥
        graph_mem_left := fun _ _ h => False.elim h
        graph_mem_right := fun _ _ h => False.elim h
        left_unique := fun x hx => False.elim (hempty.false ⟨x, hx⟩)
        right_unique := fun _ hy => False.elim hy }
    rw [classOf_eq_of_defBijection ⟨hbij⟩, classOf_empty, Nat.cast_zero]
  | succ n ih =>
    intro A hA
    let : Fintype A.ext := Fintype.ofFinite _
    have hpos : 0 < Fintype.card A.ext := by omega
    obtain ⟨⟨a, ha⟩⟩ := Fintype.card_pos_iff.1 hpos
    let : Fintype (erasePoint A a).ext := Fintype.ofFinite _
    have hcard : Fintype.card (erasePoint A a).ext = n := by
      have := card_erasePoint A ha
      omega
    rw [classOf_eq_classOf_erasePoint_add_one A ha, ih (erasePoint A a) hcard, Nat.cast_succ]

private lemma part4_finite_structure (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M]
    [Finite M] : Nonempty (K₀ L M ≃+* ℤ) ∧ Infinite (K₀ L M) := by
  classical
  let : Fintype M := Fintype.ofFinite M
  let : ∀ A : DefSet L M, Fintype A.ext := fun _ => Fintype.ofFinite _
  let χ : WeakEulerChar L M ℤ :=
    { toFun := fun A => (Fintype.card A.ext : ℤ)
      map_empty := by
        have : IsEmpty (emptySet L M).ext := ⟨fun ⟨_, h⟩ => h⟩
        simp [Fintype.card_eq_zero]
      map_unit := by
        have : Unique (unitSet L M).ext :=
          ⟨⟨⟨Fin.elim0, Formula.realize_top.2 trivial⟩⟩,
           fun ⟨_, _⟩ => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
        simp [Fintype.card_unique]
      map_bijection := fun {A B} ⟨f⟩ => by
        have e := defBijectionToEquiv f
        rw [Fintype.card_congr e]
      map_disjUnion := fun A B => by
        rw [Fintype.card_congr (disjExtEquiv' A B), Fintype.card_sum, Nat.cast_add]
      map_prodSet := fun A B => by
        rw [Fintype.card_congr (prodExtEquiv' A B), Fintype.card_prod, Nat.cast_mul] }
  obtain ⟨φ, hφ, _⟩ := part1_universal_property L M ℤ χ
  let ψ : ℤ →+* K₀ L M :=
    { toFun := Int.cast
      map_one' := Int.cast_one
      map_mul' := Int.cast_mul
      map_zero' := Int.cast_zero
      map_add' := Int.cast_add }
  let e : K₀ L M ≃+* ℤ :=
    { toFun := φ
      invFun := ψ
      left_inv := fun x => by
        obtain ⟨A, B, rfl⟩ := k0_eq_classOf_sub x
        simp only [map_sub, ψ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hφ]
        change ((Fintype.card A.ext : ℕ) : K₀ L M) - ((Fintype.card B.ext : ℕ) : K₀ L M) =
          classOf A - classOf B
        rw [← classOf_eq_natCard (Fintype.card A.ext) A rfl,
            ← classOf_eq_natCard (Fintype.card B.ext) B rfl]
      right_inv := fun n => by
        change φ (n : K₀ L M) = n
        induction n using Int.induction_on with
        | zero => simp
        | succ k ih => simp [Int.cast_add, Int.cast_one, map_add, map_one]
        | pred k ih => simp [Int.cast_sub, Int.cast_one, map_sub, map_one]
      map_mul' := φ.map_mul
      map_add' := φ.map_add }
  exact ⟨⟨e⟩, Equiv.infinite_iff e.toEquiv |>.2 Int.infinite⟩

/-! ## Part 5: Emil Jeřábek's Criterion for `|K₀(M)| = 2` -/

private lemma part5_zmod2_iff (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M] :
    Nonempty (K₀ L M ≃+* ZMod 2) ↔
      (¬ ∃ (A : DefSet L M) (a : Fin A.arity → M),
        a ∈ A.ext ∧ Nonempty (DefBijection A (erasePoint A a))) ∧
      ((2 : K₀ L M) = 0) ∧
      (∀ A : DefSet L M, classOf A = 0 ∨ classOf A = 1) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← part2_triviality_iff]
      intro hsub
      have h01 : (0 : ZMod 2) = 1 := by
        have h : (0 : K₀ L M) = 1 := Subsingleton.elim 0 1
        simpa using congrArg e h
      exact absurd h01 (by decide)
    · apply e.injective
      rw [map_ofNat, map_zero]
      decide
    · intro A
      have hz : e (classOf A) = 0 ∨ e (classOf A) = 1 := by
        have hlt : (e (classOf A)).val < 2 := (e (classOf A)).isLt
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt1 | h1
        · left; exact Fin.ext (Nat.lt_one_iff.1 hlt1)
        · right; exact Fin.ext h1
      rcases hz with hz | hz
      · left; exact e.injective (hz.trans (map_zero e).symm)
      · right; exact e.injective (hz.trans (map_one e).symm)
  · rintro ⟨hnot, h2, hcls⟩
    have hnt : Nontrivial (K₀ L M) := by
      rw [← not_subsingleton_iff_nontrivial, part2_triviality_iff]
      exact hnot
    have h01 : (0 : K₀ L M) ≠ 1 := zero_ne_one
    have hneg1 : (-1 : K₀ L M) = 1 := by
      have : (1 : K₀ L M) + 1 = 0 := by
        simpa [one_add_one_eq_two] using h2
      exact neg_eq_iff_add_eq_zero.2 this
    have hall : ∀ x : K₀ L M, x = 0 ∨ x = 1 := fun x => by
      obtain ⟨A, B, rfl⟩ := k0_eq_classOf_sub x
      rcases hcls A with hA | hA <;> rcases hcls B with hB | hB
      · left; rw [hA, hB, sub_self]
      · right; rw [hA, hB, zero_sub, hneg1]
      · right; rw [hA, hB, sub_zero]
      · left; rw [hA, hB, sub_self]
    classical
    let toF : K₀ L M → ZMod 2 := fun x => if x = 0 then 0 else 1
    let invF : ZMod 2 → K₀ L M := fun z => if z = 0 then 0 else 1
    have hto0 : toF 0 = 0 := by simp [toF]
    have hto1 : toF 1 = 1 := by simp [toF, h01.symm]
    have hinv0 : invF 0 = 0 := by simp [invF]
    have hinv1 : invF 1 = 1 := by simp [invF, (by decide : (1 : ZMod 2) ≠ 0)]
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun x => by
        rcases hall x with rfl | rfl
        · rw [hto0, hinv0]
        · rw [hto1, hinv1]
      right_inv := fun z => by
        have hlt : z.val < 2 := z.isLt
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt1 | h1
        · have hz0 : z = 0 := Fin.ext (Nat.lt_one_iff.1 hlt1)
          rw [hz0, hinv0, hto0]
        · have hz1 : z = 1 := Fin.ext h1
          rw [hz1, hinv1, hto1]
      map_mul' := fun x y => by
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
        · simp [hto0]
        · simp [hto0, hto1]
        · simp [hto0, hto1]
        · simp [hto1]
      map_add' := fun x y => by
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
        · simp [hto0]
        · simp [hto0, hto1]
        · simp [hto0, hto1]
        · have h11 : (1 : K₀ L M) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
          rw [h11, hto0, hto1]
          decide }⟩

/-! ## Part 6: Analysis of the Two Conditions in mo-149226 -/

private noncomputable def eraseTwoPoints_disjUnion_two {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] (A : DefSet L M) {a b : Fin A.arity → M}
    (ha : a ∈ A.ext) (hb : b ∈ A.ext) (hab : a ≠ b) :
    DefBijection (disjUnion (eraseTwoPoints A a b) (disjUnion (unitSet L M) (unitSet L M))) A := by
  classical
  have hunit : Unique (unitSet L M).ext :=
    ⟨⟨⟨Fin.elim0, Formula.realize_top.2 trivial⟩⟩,
     fun ⟨_, _⟩ => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
  let e2 : (disjUnion (unitSet L M) (unitSet L M)).ext ≃ Bool :=
    (disjExtEquiv' (unitSet L M) (unitSet L M)).trans
      { toFun := Sum.elim (fun _ => false) (fun _ => true)
        invFun := fun b => if b then Sum.inr default else Sum.inl default
        left_inv := fun s => by rcases s with u | u <;> simp [Subsingleton.elim u default]
        right_inv := fun b => by cases b <;> rfl }
  let e : (disjUnion (eraseTwoPoints A a b) (disjUnion (unitSet L M) (unitSet L M))).ext ≃ A.ext :=
    (disjExtEquiv' (eraseTwoPoints A a b) (disjUnion (unitSet L M) (unitSet L M))).trans
      ((Equiv.sumCongr (Equiv.refl _) e2).trans
      { toFun := Sum.elim
          (fun x => ⟨x.1, (Formula.realize_inf.1 (Formula.realize_inf.1 x.2).1).1⟩)
          (fun flag => if flag then ⟨b, hb⟩ else ⟨a, ha⟩)
        invFun := fun x =>
          if hxa : x.1 = a then Sum.inr false
          else if hxb : x.1 = b then Sum.inr true
          else Sum.inl ⟨x.1, by
            change (A.formula ⊓ (eqTuple a).not ⊓ (eqTuple b).not).Realize (Sum.elim id x.1)
            refine Formula.realize_inf.2 ⟨Formula.realize_inf.2 ⟨x.2, ?_⟩, ?_⟩
            · rw [Formula.realize_not, realize_eqTuple']; exact hxa
            · rw [Formula.realize_not, realize_eqTuple']; exact hxb⟩
        left_inv := fun s => by
          rcases s with ⟨x, hx⟩ | flag
          · dsimp only [Sum.elim]
            let x' : Fin A.arity → M := x
            have hx' : (A.formula ⊓ (eqTuple a).not ⊓ (eqTuple b).not).Realize (Sum.elim id x') := hx
            have hx1 := (Formula.realize_inf.1 hx').1
            have hne_a : x' ≠ a := by
              have hnot := (Formula.realize_inf.1 hx1).2
              rwa [Formula.realize_not, realize_eqTuple'] at hnot
            have hne_b : x' ≠ b := by
              have hnot := (Formula.realize_inf.1 hx').2
              rwa [Formula.realize_not, realize_eqTuple'] at hnot
            by_cases hxa : x' = a
            · exact absurd hxa hne_a
            · by_cases hxb : x' = b
              · exact absurd hxb hne_b
              · exact Eq.trans (dif_neg hxa) (dif_neg hxb)
          · cases flag
            · dsimp only [Sum.elim]
              rw [if_neg Bool.false_ne_true]
              exact dif_pos rfl
            · dsimp only [Sum.elim]
              rw [if_pos rfl]
              dsimp only
              rw [dif_neg hab.symm, dif_pos rfl]
        right_inv := fun ⟨x, hx⟩ => by
          dsimp only
          split_ifs with hxa hxb
          · exact Subtype.ext hxa.symm
          · exact Subtype.ext hxb.symm
          · rfl })
  let tag0Formula : L.Formula (M ⊕ (Fin (disjUnion (eraseTwoPoints A a b)
      (disjUnion (unitSet L M) (unitSet L M))).arity ⊕ Fin A.arity)) :=
    (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagZero)) ⊓
      eqVars (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd (disjUnion (unitSet L M) (unitSet L M)).arity i))))
        (fun i => Sum.inr (Sum.inr i))
  let tag10Formula : L.Formula (M ⊕ (Fin (disjUnion (eraseTwoPoints A a b)
      (disjUnion (unitSet L M) (unitSet L M))).arity ⊕ Fin A.arity)) :=
    (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagOne)) ⊓
      (Term.var (Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd (eraseTwoPoints A a b).arity 0))))).equal
        (Term.var (Sum.inl tagZero)) ⊓
      eqVars (fun i => Sum.inr (Sum.inr i)) (fun i => Sum.inl (a i))
  let tag11Formula : L.Formula (M ⊕ (Fin (disjUnion (eraseTwoPoints A a b)
      (disjUnion (unitSet L M) (unitSet L M))).arity ⊕ Fin A.arity)) :=
    (Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagOne)) ⊓
      (Term.var (Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd (eraseTwoPoints A a b).arity 0))))).equal
        (Term.var (Sum.inl tagOne)) ⊓
      eqVars (fun i => Sum.inr (Sum.inr i)) (fun i => Sum.inl (b i))
  let g :=
    (disjUnion (eraseTwoPoints A a b) (disjUnion (unitSet L M) (unitSet L M))).formula.relabel
        (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
      (tag0Formula ⊔ tag10Formula ⊔ tag11Formula)
  refine DefBijection.ofEquiv e g (fun x y => ?_)
  dsimp only [g]
  rw [Formula.realize_inf, Formula.realize_relabel]
  have hx_comp : Sum.elim id (Sum.elim x y) ∘
      Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) = Sum.elim id x := by
    ext s; rcases s with m | i <;> rfl
  rw [hx_comp]
  change x ∈ (disjUnion (eraseTwoPoints A a b) (disjUnion (unitSet L M) (unitSet L M))).ext ∧ _ ↔ _
  dsimp only [tag0Formula, tag10Formula, tag11Formula]
  simp only [Formula.realize_inf, Formula.realize_sup, Formula.realize_equal,
    Term.realize_var, realize_eqVars', Sum.elim_inr, Sum.elim_inl, id_eq]
  constructor
  · rintro ⟨hx, (⟨hx0, hxy⟩ | ⟨⟨hx1, hsub0⟩, hya⟩) | ⟨⟨hx1, hsub1⟩, hyb⟩⟩
    · refine ⟨hx, ?_⟩
      rcases (mem_disjUnion_iff' _ _ x).1 hx with ⟨_, hA', _⟩ | ⟨hx1, _⟩
      · have hde : disjExtEquiv' _ _ ⟨x, hx⟩ = Sum.inl ⟨disjLeft' x, hA'⟩ := by
          dsimp only [disjExtEquiv']; rw [Equiv.coe_fn_mk, dif_pos hx0]
        have he_val : (e ⟨x, hx⟩ : Fin A.arity → M) = disjLeft' x := by
          dsimp only [e]; rw [Equiv.trans_apply, Equiv.trans_apply, hde]; rfl
        rw [he_val]
        exact (funext hxy).symm
      · exact absurd (hx0.symm.trans hx1) tagZero_ne_tagOne'
    · refine ⟨hx, ?_⟩
      rcases (mem_disjUnion_iff' _ _ x).1 hx with ⟨hx0, _⟩ | ⟨_, _, hB'⟩
      · exact absurd (hx0.symm.trans hx1) tagZero_ne_tagOne'
      · have hde : disjExtEquiv' _ _ ⟨x, hx⟩ = Sum.inr ⟨disjRight' x, hB'⟩ := by
          dsimp only [disjExtEquiv']
          rw [Equiv.coe_fn_mk, dif_neg (fun h => tagZero_ne_tagOne' (h.symm.trans hx1))]
        rcases (mem_disjUnion_iff' _ _ (disjRight' x)).1 hB' with ⟨hsub0', hU', _⟩ | ⟨hsub1, _⟩
        · have he2 : e2 ⟨disjRight' x, hB'⟩ = false := by
            dsimp only [e2, Equiv.trans_apply]
            have : disjExtEquiv' (unitSet L M) (unitSet L M) ⟨disjRight' x, hB'⟩ =
                Sum.inl ⟨disjLeft' (disjRight' x), hU'⟩ := by
              dsimp only [disjExtEquiv']; rw [Equiv.coe_fn_mk]; dsimp only; rw [dif_pos hsub0']
            rw [this]; rfl
          have he_val : (e ⟨x, hx⟩ : Fin A.arity → M) = a := by
            dsimp only [e]; rw [Equiv.trans_apply, Equiv.trans_apply, hde]
            change ((Sum.elim (fun (x : (eraseTwoPoints A a b).ext) => (⟨x.1, (Formula.realize_inf.1 (Formula.realize_inf.1 x.2).1).1⟩ : A.ext))
              (fun flag => if flag then ⟨b, hb⟩ else ⟨a, ha⟩) (Sum.inr (e2 ⟨disjRight' x, hB'⟩)) : A.ext) : Fin A.arity → M) = a
            rw [he2]; rfl
          rw [he_val]
          exact funext hya
        · exact absurd (hsub0.symm.trans hsub1) tagZero_ne_tagOne'
    · refine ⟨hx, ?_⟩
      rcases (mem_disjUnion_iff' _ _ x).1 hx with ⟨hx0, _⟩ | ⟨_, _, hB'⟩
      · exact absurd (hx0.symm.trans hx1) tagZero_ne_tagOne'
      · have hde : disjExtEquiv' _ _ ⟨x, hx⟩ = Sum.inr ⟨disjRight' x, hB'⟩ := by
          dsimp only [disjExtEquiv']
          rw [Equiv.coe_fn_mk, dif_neg (fun h => tagZero_ne_tagOne' (h.symm.trans hx1))]
        rcases (mem_disjUnion_iff' _ _ (disjRight' x)).1 hB' with ⟨hsub0, _⟩ | ⟨_, _, hU'⟩
        · exact absurd (hsub0.symm.trans hsub1) tagZero_ne_tagOne'
        · have he2 : e2 ⟨disjRight' x, hB'⟩ = true := by
            dsimp only [e2, Equiv.trans_apply]
            have : disjExtEquiv' (unitSet L M) (unitSet L M) ⟨disjRight' x, hB'⟩ =
                Sum.inr ⟨disjRight' (disjRight' x), hU'⟩ := by
              dsimp only [disjExtEquiv']
              rw [Equiv.coe_fn_mk]; dsimp only
              rw [dif_neg (fun h => tagZero_ne_tagOne' (h.symm.trans hsub1))]
            rw [this]; rfl
          have he_val : (e ⟨x, hx⟩ : Fin A.arity → M) = b := by
            dsimp only [e]; rw [Equiv.trans_apply, Equiv.trans_apply, hde]
            change ((Sum.elim (fun (x : (eraseTwoPoints A a b).ext) => (⟨x.1, (Formula.realize_inf.1 (Formula.realize_inf.1 x.2).1).1⟩ : A.ext))
              (fun flag => if flag then ⟨b, hb⟩ else ⟨a, ha⟩) (Sum.inr (e2 ⟨disjRight' x, hB'⟩)) : A.ext) : Fin A.arity → M) = b
            rw [he2]; rfl
          rw [he_val]
          exact funext hyb
  · rintro ⟨hx, rfl⟩
    change x ∈ (disjUnion (eraseTwoPoints A a b) (disjUnion (unitSet L M) (unitSet L M))).ext ∧ _
    refine ⟨hx, ?_⟩
    rcases (mem_disjUnion_iff' _ _ x).1 hx with ⟨hx0, hA', _⟩ | ⟨hx1, _, hB'⟩
    · left; left
      have hde : disjExtEquiv' _ _ ⟨x, hx⟩ = Sum.inl ⟨disjLeft' x, hA'⟩ := by
        dsimp only [disjExtEquiv']; rw [Equiv.coe_fn_mk, dif_pos hx0]
      have he_val : (e ⟨x, hx⟩ : Fin A.arity → M) = disjLeft' x := by
        dsimp only [e]; rw [Equiv.trans_apply, Equiv.trans_apply, hde]; rfl
      rw [he_val]
      exact ⟨hx0, fun _ => rfl⟩
    · have hde : disjExtEquiv' _ _ ⟨x, hx⟩ = Sum.inr ⟨disjRight' x, hB'⟩ := by
        dsimp only [disjExtEquiv']
        rw [Equiv.coe_fn_mk, dif_neg (fun h => tagZero_ne_tagOne' (h.symm.trans hx1))]
      rcases (mem_disjUnion_iff' _ _ (disjRight' x)).1 hB' with ⟨hsub0, hU', _⟩ | ⟨hsub1, _, hU'⟩
      · left; right
        have he2 : e2 ⟨disjRight' x, hB'⟩ = false := by
          dsimp only [e2, Equiv.trans_apply]
          have : disjExtEquiv' (unitSet L M) (unitSet L M) ⟨disjRight' x, hB'⟩ =
              Sum.inl ⟨disjLeft' (disjRight' x), hU'⟩ := by
            dsimp only [disjExtEquiv']; rw [Equiv.coe_fn_mk]; dsimp only; rw [dif_pos hsub0]
          rw [this]; rfl
        have he_val : (e ⟨x, hx⟩ : Fin A.arity → M) = a := by
          dsimp only [e]; rw [Equiv.trans_apply, Equiv.trans_apply, hde]
          change ((Sum.elim (fun (x : (eraseTwoPoints A a b).ext) => (⟨x.1, (Formula.realize_inf.1 (Formula.realize_inf.1 x.2).1).1⟩ : A.ext))
            (fun flag => if flag then ⟨b, hb⟩ else ⟨a, ha⟩) (Sum.inr (e2 ⟨disjRight' x, hB'⟩)) : A.ext) : Fin A.arity → M) = a
          rw [he2]; rfl
        rw [he_val]
        exact ⟨⟨hx1, hsub0⟩, fun _ => rfl⟩
      · right
        have he2 : e2 ⟨disjRight' x, hB'⟩ = true := by
          dsimp only [e2, Equiv.trans_apply]
          have : disjExtEquiv' (unitSet L M) (unitSet L M) ⟨disjRight' x, hB'⟩ =
              Sum.inr ⟨disjRight' (disjRight' x), hU'⟩ := by
            dsimp only [disjExtEquiv']
            rw [Equiv.coe_fn_mk]; dsimp only
            rw [dif_neg (fun h => tagZero_ne_tagOne' (h.symm.trans hsub1))]
          rw [this]; rfl
        have he_val : (e ⟨x, hx⟩ : Fin A.arity → M) = b := by
          dsimp only [e]; rw [Equiv.trans_apply, Equiv.trans_apply, hde]
          change ((Sum.elim (fun (x : (eraseTwoPoints A a b).ext) => (⟨x.1, (Formula.realize_inf.1 (Formula.realize_inf.1 x.2).1).1⟩ : A.ext))
            (fun flag => if flag then ⟨b, hb⟩ else ⟨a, ha⟩) (Sum.inr (e2 ⟨disjRight' x, hB'⟩)) : A.ext) : Fin A.arity → M) = b
          rw [he2]; rfl
        rw [he_val]
        exact ⟨⟨hx1, hsub1⟩, fun _ => rfl⟩

private lemma natCast_zero_or_one_of_two_eq_zero {R : Type} [CommRing R] (h2 : (2 : R) = 0)
    (n : ℕ) : (n : R) = 0 ∨ (n : R) = 1 := by
  induction n with
  | zero => left; simp
  | succ n ih =>
    rcases ih with h | h
    · right; simp [h]
    · left
      have h11 : (1 : R) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
      simp [h, h11]

private lemma intCast_zero_or_one_of_two_eq_zero {R : Type} [CommRing R] (h2 : (2 : R) = 0)
    (k : ℤ) : (k : R) = 0 ∨ (k : R) = 1 := by
  have hneg1 : (-1 : R) = 1 := by
    have h11 : (1 : R) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
    exact neg_eq_iff_add_eq_zero.2 h11
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using natCast_zero_or_one_of_two_eq_zero h2 n
  · rcases natCast_zero_or_one_of_two_eq_zero h2 n with h | h
    · left; simp [h]
    · right; simp [h, hneg1]

private lemma part6_mo149226 (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M]
    (a b : Fin 1 → M) (hab : a ≠ b)
    (h_erase2 : Nonempty (DefBijection (univSet L M) (eraseTwoPoints (univSet L M) a b)))
    (h_sq : Nonempty (DefBijection (univSet L M) (prodSet (univSet L M) (univSet L M)))) :
    ((2 : K₀ L M) = 0) ∧
    ((classOf (univSet L M)) ^ 2 = classOf (univSet L M)) ∧
    (((∀ A : DefSet L M, ∃ c d : ℤ, classOf A = (c : K₀ L M) + (d : K₀ L M) * classOf (univSet L M)) ∧
        (classOf (univSet L M) = 0 ∨ classOf (univSet L M) = 1)) →
      Subsingleton (K₀ L M) ∨ Nonempty (K₀ L M ≃+* ZMod 2)) := by
  have h2 : (2 : K₀ L M) = 0 := by
    have h1 := classOf_eq_of_defBijection
      ⟨eraseTwoPoints_disjUnion_two (univSet L M) (Formula.realize_top.2 trivial)
        (Formula.realize_top.2 trivial) hab⟩
    rw [classOf_disjUnion, classOf_disjUnion, classOf_unit, one_add_one_eq_two] at h1
    have h_eq : classOf (univSet L M) = classOf (eraseTwoPoints (univSet L M) a b) :=
      classOf_eq_of_defBijection h_erase2
    have h_cancel : classOf (univSet L M) + 2 = classOf (univSet L M) + 0 := by
      calc classOf (univSet L M) + 2
        _ = classOf (eraseTwoPoints (univSet L M) a b) + 2 := by rw [h_eq]
        _ = classOf (univSet L M) := h1
        _ = classOf (univSet L M) + 0 := (add_zero _).symm
    exact add_left_cancel h_cancel
  have hsq : (classOf (univSet L M)) ^ 2 = classOf (univSet L M) := by
    have h_eq := classOf_eq_of_defBijection h_sq
    rw [classOf_prodSet, ← sq] at h_eq
    exact h_eq.symm
  refine ⟨h2, hsq, fun ⟨hgen, hm01⟩ => ?_⟩
  by_cases hsub : Subsingleton (K₀ L M)
  · exact Or.inl hsub
  · right
    rw [part5_zmod2_iff]
    refine ⟨?_, h2, ?_⟩
    · rwa [← part2_triviality_iff]
    · intro A
      obtain ⟨c, d, hc⟩ := hgen A
      rw [hc]
      rcases intCast_zero_or_one_of_two_eq_zero h2 c with hc0 | hc1 <;>
        rcases intCast_zero_or_one_of_two_eq_zero h2 d with hd0 | hd1 <;>
        rcases hm01 with hm0 | hm1
      · left; simp [hc0, hd0, hm0]
      · left; simp [hc0, hd0, hm1]
      · left; simp [hc0, hd1, hm0]
      · right; simp [hc0, hd1, hm1]
      · right; simp [hc1, hd0, hm0]
      · right; simp [hc1, hd0, hm1]
      · right; simp [hc1, hd1, hm0]
      · left
        have h11 : (1 : K₀ L M) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
        simp [hc1, hd1, hm1, h11]

theorem OMA.solution : type_of% @OMA.S_mo_149226.main := by
  refine ⟨part1_universal_property, part2_triviality_iff, part3_succ_nat_trivial,
    part4_finite_structure, part5_zmod2_iff, part6_mo149226⟩
