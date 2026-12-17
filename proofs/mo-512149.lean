import OMAStatements.S_mo_512149

namespace OMA.S_mo_512149

/-! ### Section 1: Elementary Abelian Group, Koszul Sign, and Cast Helpers -/

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_neg_add (A : AbGrp) (a : A.Carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem ab_add_left_cancel (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, ab_neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_eq_of_add_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a b = A.zero) : b = A.neg a := by
  apply ab_add_left_cancel A (a := a)
  rw [h, A.add_neg]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero :=
  (ab_neg_eq_of_add_eq_zero A (A.zero_add A.zero)).symm

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a :=
  (ab_neg_eq_of_add_eq_zero A (ab_neg_add A a)).symm

private theorem ab_add_four (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem ab_neg_add_distrib (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_eq_of_add_eq_zero A
  rw [ab_add_four, A.add_neg, A.add_neg, A.zero_add]

private theorem ab_add_eq_zero_iff (A : AbGrp) (a b : A.Carrier) :
    A.add (A.neg a) b = A.zero ↔ b = a := by
  constructor
  · intro h
    have h1 := ab_neg_eq_of_add_eq_zero A h
    rw [ab_neg_neg] at h1
    exact h1
  · intro h
    rw [h, ab_neg_add]

private theorem ab_sub_add_cancel (A : AbGrp) (a b : A.Carrier) :
    A.add (A.add a (A.neg b)) b = a := by
  rw [A.add_assoc, ab_neg_add, ab_add_zero]

private theorem ab_sub_eq_zero_iff (A : AbGrp) (a b : A.Carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  rw [A.add_comm]
  exact ab_add_eq_zero_iff A b a


private theorem ab_leibniz_rearrange (A : AbGrp) (t1 t2 t3 t4 t5 t6 c : A.Carrier) :
    A.add (A.add (A.add t1 t2) (A.add t3 t4)) (A.add t5 t6) =
    A.add (A.add (A.add t1 (A.add t5 (A.neg c))) t3)
          (A.add t2 (A.add t4 (A.add c t6))) := by
  have h1 : A.add (A.add t1 (A.add t5 (A.neg c))) t3 =
            A.add (A.add (A.add t1 t3) t5) (A.neg c) := by
    rw [← A.add_assoc t1 t5 (A.neg c), A.add_comm (A.add t1 t5) (A.neg c),
        A.add_assoc (A.neg c), A.add_comm (A.neg c),
        A.add_assoc t1 t5 t3, A.add_comm t5 t3, ← A.add_assoc t1 t3 t5]
  have h2 : A.add t2 (A.add t4 (A.add c t6)) =
            A.add c (A.add (A.add t2 t4) t6) := by
    rw [A.add_comm c t6, ← A.add_assoc t4 t6 c, A.add_comm (A.add t4 t6) c,
        ← A.add_assoc t2 c, A.add_comm t2 c, A.add_assoc c t2, ← A.add_assoc t2 t4 t6]
  rw [h1, h2, A.add_assoc (A.add (A.add t1 t3) t5) (A.neg c),
      ← A.add_assoc (A.neg c) c, ab_neg_add, A.zero_add]
  rw [ab_add_four A t1 t2 t3 t4, ab_add_four A (A.add t1 t3) (A.add t2 t4) t5 t6]

private theorem abHom_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_neg_eq_of_add_eq_zero B
  rw [← f.map_add, A.add_neg, f.map_zero]

private theorem dg_diff_neg (D : DgCat) {X Y : D.Obj} (i : Int) (f : (D.Hom X Y i).Carrier) :
    D.diff i ((D.Hom X Y i).neg f) = (D.Hom X Y (i + 1)).neg (D.diff i f) := by
  apply ab_neg_eq_of_add_eq_zero
  rw [← D.diff_add, (D.Hom X Y i).add_neg, D.diff_zero]

private theorem dg_comp_neg_left (D : DgCat) {X Y Z : D.Obj} {j i : Int}
    (g : (D.Hom Y Z j).Carrier) (f : (D.Hom X Y i).Carrier) :
    D.comp ((D.Hom Y Z j).neg g) f = (D.Hom X Z (j + i)).neg (D.comp g f) := by
  apply ab_neg_eq_of_add_eq_zero
  rw [← D.comp_add_left, (D.Hom Y Z j).add_neg, D.comp_zero_left]

private theorem dg_comp_neg_right (D : DgCat) {X Y Z : D.Obj} {j i : Int}
    (g : (D.Hom Y Z j).Carrier) (f : (D.Hom X Y i).Carrier) :
    D.comp g ((D.Hom X Y i).neg f) = (D.Hom X Z (j + i)).neg (D.comp g f) := by
  apply ab_neg_eq_of_add_eq_zero
  rw [← D.comp_add_right, (D.Hom X Y i).add_neg, D.comp_zero_right]

private theorem zsign_zero (A : AbGrp) (a : A.Carrier) : zsign A 0 a = a := rfl

private theorem zsign_of_zero (A : AbGrp) (i : Int) : zsign A i A.zero = A.zero := by
  unfold zsign
  split
  · rfl
  · exact ab_neg_zero A

private theorem zsign_add (A : AbGrp) (i : Int) (a b : A.Carrier) :
    zsign A i (A.add a b) = A.add (zsign A i a) (zsign A i b) := by
  unfold zsign
  split
  · rfl
  · exact ab_neg_add_distrib A a b

private theorem zsign_neg (A : AbGrp) (i : Int) (a : A.Carrier) :
    zsign A i (A.neg a) = A.neg (zsign A i a) := by
  unfold zsign
  split
  · rfl
  · rfl

private theorem zsign_succ (A : AbGrp) (i : Int) (a : A.Carrier) :
    zsign A (i + 1) a = A.neg (zsign A i a) := by
  unfold zsign
  have hi := Int.emod_two_eq i
  rw [Int.add_emod]
  rcases hi with hi | hi <;> simp [hi, ab_neg_neg]

private theorem zsign_pred (A : AbGrp) (i : Int) (a : A.Carrier) :
    zsign A (i - 1) a = A.neg (zsign A i a) := by
  have h : i - 1 + 1 = i := Int.sub_add_cancel i 1
  have hs := zsign_succ A (i - 1) a
  rw [h] at hs
  have hs' := congrArg A.neg hs
  rw [ab_neg_neg] at hs'
  exact hs'.symm

private theorem zsign_add_deg (A : AbGrp) (k j : Int) (a : A.Carrier) :
    zsign A (k + j) a = zsign A k (zsign A j a) := by
  unfold zsign
  have hk := Int.emod_two_eq k
  have hj := Int.emod_two_eq j
  rw [Int.add_emod]
  rcases hk with hk | hk <;> rcases hj with hj | hj <;> simp [hk, hj, ab_neg_neg]

private theorem zsign_zsign (A : AbGrp) (i : Int) (a : A.Carrier) :
    zsign A i (zsign A i a) = a := by
  unfold zsign
  split
  · rfl
  · exact ab_neg_neg A a

private theorem zsign_comp_left (D : DgCat) {X Y Z : D.Obj} {j i : Int} (k : Int)
    (g : (D.Hom Y Z j).Carrier) (f : (D.Hom X Y i).Carrier) :
    D.comp (zsign (D.Hom Y Z j) k g) f = zsign (D.Hom X Z (j + i)) k (D.comp g f) := by
  unfold zsign
  split
  · rfl
  · exact dg_comp_neg_left D g f

private theorem zsign_comp_right (D : DgCat) {X Y Z : D.Obj} {j i : Int} (k : Int)
    (g : (D.Hom Y Z j).Carrier) (f : (D.Hom X Y i).Carrier) :
    D.comp g (zsign (D.Hom X Y i) k f) = zsign (D.Hom X Z (j + i)) k (D.comp g f) := by
  unfold zsign
  split
  · rfl
  · exact dg_comp_neg_right D g f

private theorem zsign_diff (D : DgCat) {X Y : D.Obj} (i k : Int) (f : (D.Hom X Y i).Carrier) :
    D.diff i (zsign (D.Hom X Y i) k f) = zsign (D.Hom X Y (i + 1)) k (D.diff i f) := by
  unfold zsign
  split
  · rfl
  · exact dg_diff_neg D i f

private theorem cast_cast_eq {α β γ : Type} {h1 : α = β} {h2 : β = γ} (f : α) :
    cast h2 (cast h1 f) = cast (h1.trans h2) f := by
  cases h1; cases h2; rfl

private theorem cast_hom_zero {D : DgCat} {X Y : D.Obj} {i j : Int}
    {h : (D.Hom X Y i).Carrier = (D.Hom X Y j).Carrier} (hij : i = j) :
    cast h (D.Hom X Y i).zero = (D.Hom X Y j).zero := by
  subst hij; rfl

private theorem cast_hom_add {D : DgCat} {X Y : D.Obj} {i j : Int}
    {h : (D.Hom X Y i).Carrier = (D.Hom X Y j).Carrier} (hij : i = j)
    (a b : (D.Hom X Y i).Carrier) :
    cast h ((D.Hom X Y i).add a b) = (D.Hom X Y j).add (cast h a) (cast h b) := by
  subst hij; rfl

private theorem cast_hom_neg {D : DgCat} {X Y : D.Obj} {i j : Int}
    {h : (D.Hom X Y i).Carrier = (D.Hom X Y j).Carrier} (hij : i = j)
    (a : (D.Hom X Y i).Carrier) :
    cast h ((D.Hom X Y i).neg a) = (D.Hom X Y j).neg (cast h a) := by
  subst hij; rfl

private theorem cast_hom_zsign {D : DgCat} {X Y : D.Obj} {i j : Int} (k : Int)
    {h : (D.Hom X Y i).Carrier = (D.Hom X Y j).Carrier} (hij : i = j)
    (a : (D.Hom X Y i).Carrier) :
    cast h (zsign (D.Hom X Y i) k a) = zsign (D.Hom X Y j) k (cast h a) := by
  subst hij; rfl

private theorem cast_hom_diff {D : DgCat} {X Y : D.Obj} {i j : Int}
    {h : (D.Hom X Y i).Carrier = (D.Hom X Y j).Carrier} (hij : i = j)
    (a : (D.Hom X Y i).Carrier) :
    D.diff j (cast h a) =
    cast (congrArg (fun m => (D.Hom X Y m).Carrier) (congrArg (· + 1) hij)) (D.diff i a) := by
  subst hij; rfl

private theorem cast_hom_comp_left {D : DgCat} {X Y Z : D.Obj} {j₁ j₂ i : Int}
    {h : (D.Hom Y Z j₁).Carrier = (D.Hom Y Z j₂).Carrier} (hj : j₁ = j₂)
    (g : (D.Hom Y Z j₁).Carrier) (f : (D.Hom X Y i).Carrier) :
    D.comp (cast h g) f =
    cast (congrArg (fun m => (D.Hom X Z m).Carrier) (congrArg (· + i) hj)) (D.comp g f) := by
  subst hj; rfl

private theorem cast_hom_comp_right {D : DgCat} {X Y Z : D.Obj} {j i₁ i₂ : Int}
    {h : (D.Hom X Y i₁).Carrier = (D.Hom X Y i₂).Carrier} (hi : i₁ = i₂)
    (g : (D.Hom Y Z j).Carrier) (f : (D.Hom X Y i₁).Carrier) :
    D.comp g (cast h f) =
    cast (congrArg (fun m => (D.Hom X Z m).Carrier) (congrArg (j + ·) hi)) (D.comp g f) := by
  subst hi; rfl

/-! ### Section 2: Homotopy Fiber Product dg-Category & Mapping Cone (Parts 1 & 2) -/

private theorem hfpHom_ext {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    {E₁ E₂ : HfpObj G L} {i : Int} {x y : HfpHom E₁ E₂ i}
    (hmu : x.mu = y.mu) (hnu : x.nu = y.nu) (hgamma : x.gamma = y.gamma) : x = y := by
  cases x; cases y
  simp only [HfpHom.mk.injEq]
  exact ⟨hmu, hnu, hgamma⟩

private theorem cast_hfpHom_mu {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    {E₁ E₂ : HfpObj G L} {i j : Int} {h : HfpHom E₁ E₂ i = HfpHom E₁ E₂ j} (hij : i = j)
    (x : HfpHom E₁ E₂ i) :
    (cast h x).mu = cast (congrArg (fun m => (B.Hom E₁.objB E₂.objB m).Carrier) hij) x.mu := by
  subst hij; rfl

private theorem cast_hfpHom_nu {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    {E₁ E₂ : HfpObj G L} {i j : Int} {h : HfpHom E₁ E₂ i = HfpHom E₁ E₂ j} (hij : i = j)
    (x : HfpHom E₁ E₂ i) :
    (cast h x).nu = cast (congrArg (fun m => (C.Hom E₁.objC E₂.objC m).Carrier) hij) x.nu := by
  subst hij; rfl

private theorem cast_hfpHom_gamma {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    {E₁ E₂ : HfpObj G L} {i j : Int} {h : HfpHom E₁ E₂ i = HfpHom E₁ E₂ j} (hij : i = j)
    (x : HfpHom E₁ E₂ i) :
    (cast h x).gamma =
    cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
      (congrArg (· - 1) hij)) x.gamma := by
  subst hij; rfl

private theorem hfpPhi_diff {B C D : DgCat} (G : DgFunctor B D) (L : DgFunctor C D)
    (E₁ E₂ : HfpObj G L) (i : Int)
    (mu : (B.Hom E₁.objB E₂.objB i).Carrier)
    (nu : (C.Hom E₁.objC E₂.objC i).Carrier) :
    D.diff i (hfpPhi E₁ E₂ i mu nu) =
    hfpPhi E₁ E₂ (i + 1) (B.diff i mu) (C.diff i nu) := by
  unfold hfpPhi
  have h1 : D.comp (D.diff 0 E₂.gluing) (G.map mu) =
      (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) ((0 + 1) + i)).zero := by
    rw [E₂.isEquiv.1]
    exact D.comp_zero_left (j := 1) (G.map mu)
  have h2 : D.comp (L.map nu) (D.diff 0 E₁.gluing) =
      (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) (i + (0 + 1))).zero := by
    rw [E₁.isEquiv.1]
    exact D.comp_zero_right (i := 1) (L.map nu)
  simp (discharger := omega) only [D.diff_add, dg_diff_neg, cast_hom_diff,
      D.leibniz E₂.gluing (G.map mu), D.leibniz (L.map nu) E₁.gluing,
      h1, h2, cast_hom_zero, zsign_zero, zsign_of_zero,
      (D.Hom _ _ _).zero_add, ab_add_zero, cast_cast_eq, G.map_diff, L.map_diff]

private theorem part1_hfp_dgcat (B C D : DgCat) (G : DgFunctor B D) (L : DgFunctor C D) :
    (∀ (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i),
      hfpDiff (i + 1) (hfpDiff i x) = hfpZero E₁ E₂ (i + 1 + 1)) ∧
    (∀ (E : HfpObj G L), hfpDiff 0 (hfpId E) = hfpZero E E 1) ∧
    (∀ (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i),
      hfpComp (hfpId E₂) x =
        cast (congrArg (fun k => HfpHom E₁ E₂ k) (Int.zero_add i).symm) x) ∧
    (∀ (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i),
      hfpComp x (hfpId E₁) =
        cast (congrArg (fun k => HfpHom E₁ E₂ k) (Int.add_zero i).symm) x) ∧
    (∀ (E₁ E₂ E₃ E₄ : HfpObj G L) (k j i : Int)
       (z : HfpHom E₃ E₄ k) (y : HfpHom E₂ E₃ j) (x : HfpHom E₁ E₂ i),
      hfpComp z (hfpComp y x) =
        cast (congrArg (fun m => HfpHom E₁ E₄ m) (Int.add_assoc k j i))
          (hfpComp (hfpComp z y) x)) ∧
    (∀ (E₁ E₂ E₃ : HfpObj G L) (j i : Int)
       (y : HfpHom E₂ E₃ j) (x : HfpHom E₁ E₂ i),
      hfpDiff (j + i) (hfpComp y x) =
        hfpAdd
          (cast (congrArg (fun m => HfpHom E₁ E₃ m)
              (by rw [Int.add_assoc, Int.add_comm 1 i, ← Int.add_assoc]))
            (hfpComp (hfpDiff j y) x))
          (let term := cast (congrArg (fun m => HfpHom E₁ E₃ m) (Int.add_assoc j i 1).symm)
                         (hfpComp y (hfpDiff i x))
           if j % 2 = 0 then term else hfpNeg term)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- d² = 0
    intro E₁ E₂ i x
    apply hfpHom_ext
    · exact B.diff_diff i x.mu
    · exact C.diff_diff i x.nu
    · simp (discharger := omega) only [hfpDiff, hfpZero,
          D.diff_add, dg_diff_neg, cast_hom_diff, D.diff_diff, hfpPhi_diff,
          cast_cast_eq, cast_hom_zero,
          ab_neg_zero, (D.Hom _ _ _).zero_add, ab_neg_add]
  · -- d(id) = 0
    intro E
    apply hfpHom_ext
    · exact B.diff_id E.objB
    · exact C.diff_id E.objC
    · simp (discharger := omega) only [hfpDiff, hfpId, hfpZero, hfpPhi,
          D.diff_zero, cast_hom_zero,
          G.map_id, L.map_id, D.comp_id, D.id_comp, cast_cast_eq,
          (D.Hom _ _ _).add_neg]
      show (D.Hom (G.obj E.objB) (L.obj E.objC) 0).add
             ((D.Hom (G.obj E.objB) (L.obj E.objC) 0).neg
               (D.Hom (G.obj E.objB) (L.obj E.objC) 0).zero)
             (D.Hom (G.obj E.objB) (L.obj E.objC) 0).zero =
           (D.Hom (G.obj E.objB) (L.obj E.objC) 0).zero
      rw [ab_neg_zero, (D.Hom (G.obj E.objB) (L.obj E.objC) 0).zero_add]
  · -- id ∘ x = x
    intro E₁ E₂ i x
    apply hfpHom_ext
    · rw [cast_hfpHom_mu (Int.zero_add i).symm]; exact B.id_comp x.mu
    · rw [cast_hfpHom_nu (Int.zero_add i).symm]; exact C.id_comp x.nu
    · rw [cast_hfpHom_gamma (Int.zero_add i).symm]
      simp (discharger := omega) only [hfpComp, hfpId, D.comp_zero_left, cast_hom_zero,
          (D.Hom _ _ _).zero_add, L.map_id, D.id_comp, zsign_zero, cast_cast_eq]
  · -- x ∘ id = x
    intro E₁ E₂ i x
    apply hfpHom_ext
    · rw [cast_hfpHom_mu (Int.add_zero i).symm]; exact B.comp_id x.mu
    · rw [cast_hfpHom_nu (Int.add_zero i).symm]; exact C.comp_id x.nu
    · rw [cast_hfpHom_gamma (Int.add_zero i).symm]
      simp (discharger := omega) only [hfpComp, hfpId, D.comp_zero_right, cast_hom_zero,
          zsign_of_zero, ab_add_zero, G.map_id, D.comp_id, cast_cast_eq]
  · -- associativity
    intro E₁ E₂ E₃ E₄ k j i z y x
    apply hfpHom_ext
    · rw [cast_hfpHom_mu (Int.add_assoc k j i)]; exact B.comp_assoc z.mu y.mu x.mu
    · rw [cast_hfpHom_nu (Int.add_assoc k j i)]; exact C.comp_assoc z.nu y.nu x.nu
    · rw [cast_hfpHom_gamma (Int.add_assoc k j i)]
      simp (discharger := omega) only [hfpComp, G.map_comp, L.map_comp,
          D.comp_add_right, D.comp_add_left,
          cast_hom_add, cast_hom_zsign, cast_hom_comp_right, cast_hom_comp_left,
          zsign_comp_right, zsign_comp_left, zsign_add_deg, zsign_add,
          D.comp_assoc, cast_cast_eq, (D.Hom _ _ _).add_assoc]
  · -- graded Leibniz rule
    intro E₁ E₂ E₃ j i y x
    have h1eq : j + 1 + i = j + i + 1 := by omega
    have h2eq : j + (i + 1) = j + i + 1 := by omega
    apply hfpHom_ext
    · show B.diff (j + i) (B.comp y.mu x.mu) = _
      rw [B.leibniz y.mu x.mu]
      dsimp only
      unfold zsign
      split <;> simp (discharger := omega) only [hfpAdd, hfpNeg, cast_hfpHom_mu, hfpDiff, hfpComp]
    · show C.diff (j + i) (C.comp y.nu x.nu) = _
      rw [C.leibniz y.nu x.nu]
      dsimp only
      unfold zsign
      split <;> simp (discharger := omega) only [hfpAdd, hfpNeg, cast_hfpHom_nu, hfpDiff, hfpComp]
    · have hrhs :
          (hfpAdd
            (cast (congrArg (fun m => HfpHom E₁ E₃ m) h1eq) (hfpComp (hfpDiff j y) x))
            (let term := cast (congrArg (fun m => HfpHom E₁ E₃ m) h2eq) (hfpComp y (hfpDiff i x))
             if j % 2 = 0 then term else hfpNeg term)).gamma =
          (D.Hom (G.obj E₁.objB) (L.obj E₃.objC) (j + i + 1 - 1)).add
            (cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₃.objC) m).Carrier)
                (congrArg (· - 1) h1eq))
              (hfpComp (hfpDiff j y) x).gamma)
            (zsign (D.Hom (G.obj E₁.objB) (L.obj E₃.objC) (j + i + 1 - 1)) j
              (cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₃.objC) m).Carrier)
                  (congrArg (· - 1) h2eq))
                (hfpComp y (hfpDiff i x)).gamma)) := by
        dsimp only
        split
        · simp (discharger := omega) only [hfpAdd, cast_hfpHom_gamma, zsign, ite_true, *]
        · simp (discharger := omega) only [hfpAdd, hfpNeg, cast_hfpHom_gamma, zsign, ite_false, *]
      rw [hrhs]
      simp (discharger := omega) only [hfpDiff, hfpComp, hfpPhi,
          D.diff_add, zsign_diff, cast_hom_diff,
          D.leibniz y.gamma (G.map x.mu), D.leibniz (L.map y.nu) x.gamma,
          G.map_comp, L.map_comp, G.map_diff, L.map_diff,
          D.comp_add_left, D.comp_add_right,
          dg_comp_neg_left, dg_comp_neg_right,
          cast_hom_add, cast_hom_neg, cast_hom_zsign,
          cast_hom_comp_left, cast_hom_comp_right,
          zsign_add, zsign_neg, zsign_zsign, zsign_pred, zsign_succ,
          ab_neg_add_distrib, ab_neg_neg,
          D.comp_assoc, cast_cast_eq]
      exact ab_leibniz_rearrange (D.Hom (G.obj E₁.objB) (L.obj E₃.objC) (j + i + 1 - 1)) _ _ _ _ _ _ _
private theorem part2_mapping_cone (B C D : DgCat) (G : DgFunctor B D) (L : DgFunctor C D)
    (E₁ E₂ : HfpObj G L) (i : Int) :
    (∀ (mu : (B.Hom E₁.objB E₂.objB i).Carrier) (nu : (C.Hom E₁.objC E₂.objC i).Carrier),
      D.diff i (hfpPhi E₁ E₂ i mu nu) = hfpPhi E₁ E₂ (i + 1) (B.diff i mu) (C.diff i nu)) ∧
    (∀ (x : HfpHom E₁ E₂ i),
      hfpDiff i x = hfpZero E₁ E₂ (i + 1) ↔
      B.diff i x.mu = (B.Hom E₁.objB E₂.objB (i + 1)).zero ∧
      C.diff i x.nu = (C.Hom E₁.objC E₂.objC (i + 1)).zero ∧
      cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
          (Int.add_sub_cancel i 1).symm) (hfpPhi E₁ E₂ i x.mu x.nu) =
      cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
          (by rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
                  Int.add_comm (-1) 1, ← Int.add_assoc]))
        (D.diff (i - 1) x.gamma)) := by
  refine ⟨fun mu nu => hfpPhi_diff G L E₁ E₂ i mu nu, ?_⟩
  intro x
  constructor
  · intro h
    refine ⟨congrArg HfpHom.mu h, congrArg HfpHom.nu h, ?_⟩
    have hg := congrArg HfpHom.gamma h
    exact (ab_add_eq_zero_iff (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) (i + 1 - 1)) _ _).mp hg
  · rintro ⟨hmu, hnu, hgamma⟩
    apply hfpHom_ext hmu hnu
    exact (ab_add_eq_zero_iff (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) (i + 1 - 1)) _ _).mpr hgamma

/-! ### Section 3: Full Simplicial Čech Complex Quasi-Isomorphism (Part 3) -/

private theorem cechCochain_ext {B C D : AbGrp} {p : Nat} {x y : CechCochain B C D p}
    (hU : x.valU = y.valU) (hV : x.valV = y.valV) (hM : ∀ σ, x.valMix σ = y.valMix σ) :
    x = y := by
  cases x; cases y
  simp only [CechCochain.mk.injEq]
  exact ⟨hU, hV, funext hM⟩

private theorem allFalse_iff : ∀ (n : Nat) (σ : Fin n → Bool),
    allFalse n σ = true ↔ ∀ i : Fin n, σ i = false
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, σ => by
    simp only [allFalse, Bool.and_eq_true, Bool.not_eq_true', allFalse_iff n]
    constructor
    · rintro ⟨h0, hs⟩ i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact hs j
    · intro h
      exact ⟨h ⟨0, Nat.zero_lt_succ n⟩, fun j => h j.succ⟩

private theorem allTrue_iff : ∀ (n : Nat) (σ : Fin n → Bool),
    allTrue n σ = true ↔ ∀ i : Fin n, σ i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, σ => by
    simp only [allTrue, Bool.and_eq_true, allTrue_iff n]
    constructor
    · rintro ⟨h0, hs⟩ i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact hs j
    · intro h
      exact ⟨h ⟨0, Nat.zero_lt_succ n⟩, fun j => h j.succ⟩

private theorem allFalse_const (n : Nat) : allFalse n (fun _ => false) = true :=
  (allFalse_iff n _).mpr (fun _ => rfl)

private theorem allTrue_const (n : Nat) : allTrue n (fun _ => true) = true :=
  (allTrue_iff n _).mpr (fun _ => rfl)

private theorem allFalse_not_allTrue (n : Nat) (σ : Fin (n + 1) → Bool)
    (h : allFalse (n + 1) σ = true) : allTrue (n + 1) σ = false := by
  cases ht : allTrue (n + 1) σ
  · rfl
  · exfalso
    have h1 := (allFalse_iff _ σ).mp h ⟨0, Nat.zero_lt_succ n⟩
    have h2 := (allTrue_iff _ σ).mp ht ⟨0, Nat.zero_lt_succ n⟩
    rw [h1] at h2
    exact Bool.noConfusion h2

private theorem allTrue_not_allFalse (n : Nat) (σ : Fin (n + 1) → Bool)
    (h : allTrue (n + 1) σ = true) : allFalse (n + 1) σ = false := by
  cases hf : allFalse (n + 1) σ
  · rfl
  · exfalso
    have h1 := (allFalse_iff _ σ).mp hf ⟨0, Nat.zero_lt_succ n⟩
    have h2 := (allTrue_iff _ σ).mp h ⟨0, Nat.zero_lt_succ n⟩
    rw [h1] at h2
    exact Bool.noConfusion h2

private theorem allFalse_face {p : Nat} (k : Fin (p + 2)) (σ : Fin (p + 2) → Bool)
    (h : allFalse (p + 2) σ = true) : allFalse (p + 1) (face k σ) = true := by
  rw [allFalse_iff] at h ⊢
  intro i
  unfold face
  split <;> exact h _

private theorem allTrue_face {p : Nat} (k : Fin (p + 2)) (σ : Fin (p + 2) → Bool)
    (h : allTrue (p + 2) σ = true) : allTrue (p + 1) (face k σ) = true := by
  rw [allTrue_iff] at h ⊢
  intro i
  unfold face
  split <;> exact h _

private theorem altSum_succ (A : AbGrp) (n : Nat) (f : Fin (n + 1) → A.Carrier) :
    altSum A (n + 1) f = A.add (f ⟨0, Nat.zero_lt_succ n⟩) (A.neg (altSum A n (fun i => f i.succ))) :=
  rfl

private theorem altSum_zero (A : AbGrp) : ∀ (n : Nat),
    altSum A n (fun _ => A.zero) = A.zero
  | 0 => rfl
  | n + 1 => by
    rw [altSum_succ, altSum_zero A n, ab_neg_zero, A.zero_add]

private theorem altSum_congr (A : AbGrp) : ∀ (n : Nat) (f g : Fin n → A.Carrier),
    (∀ i, f i = g i) → altSum A n f = altSum A n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [altSum_succ, altSum_succ, h ⟨0, Nat.zero_lt_succ n⟩,
        altSum_congr A n _ _ (fun i => h i.succ)]

private theorem altSum_add (A : AbGrp) : ∀ (n : Nat) (f g : Fin n → A.Carrier),
    altSum A n (fun i => A.add (f i) (g i)) = A.add (altSum A n f) (altSum A n g)
  | 0, _, _ => (A.zero_add A.zero).symm
  | n + 1, f, g => by
    rw [altSum_succ, altSum_succ, altSum_succ, altSum_add A n, ab_neg_add_distrib]
    exact ab_add_four A _ _ _ _

private theorem altSum_neg (A : AbGrp) : ∀ (n : Nat) (f : Fin n → A.Carrier),
    altSum A n (fun i => A.neg (f i)) = A.neg (altSum A n f)
  | 0, _ => (ab_neg_zero A).symm
  | n + 1, f => by
    rw [altSum_succ, altSum_succ, altSum_neg A n, ab_neg_add_distrib]

private theorem altSum_hom {B D : AbGrp} (G : AbHom B D) : ∀ (n : Nat) (f : Fin n → B.Carrier),
    G.toFun (altSum B n f) = altSum D n (fun i => G.toFun (f i))
  | 0, _ => G.map_zero
  | n + 1, f => by
    rw [altSum_succ, altSum_succ, G.map_add, abHom_neg, altSum_hom G n]

private theorem altSum_const_succ_succ (A : AbGrp) (n : Nat) (a : A.Carrier) :
    altSum A (n + 2) (fun _ => a) = altSum A n (fun _ => a) := by
  rw [altSum_succ, altSum_succ, ab_neg_add_distrib, ab_neg_neg, ← A.add_assoc, A.add_neg, A.zero_add]

private theorem altSum_const_even (A : AbGrp) : ∀ (n : Nat), n % 2 = 0 → ∀ (a : A.Carrier),
    altSum A n (fun _ => a) = A.zero
  | 0, _, _ => rfl
  | 1, h, _ => by omega
  | n + 2, h, a => by
    rw [altSum_const_succ_succ]
    exact altSum_const_even A n (by omega) a

private theorem altSum_const_odd (A : AbGrp) : ∀ (n : Nat), n % 2 = 1 → ∀ (a : A.Carrier),
    altSum A n (fun _ => a) = a
  | 0, h, _ => by omega
  | 1, _, a => by rw [altSum_succ]; simp only [altSum, ab_neg_zero, ab_add_zero]
  | n + 2, h, a => by
    rw [altSum_const_succ_succ]
    exact altSum_const_odd A n (by omega) a

private theorem face_comm_succ {p : Nat} (i j : Fin (p + 2))
    (σ : Fin (p + 3) → Bool) (hij : i.val ≤ j.val) :
    face i (face j.succ σ) = face j (face i.castSucc σ) := by
  funext m
  unfold face
  simp only [Fin.val_castSucc, Fin.val_succ]
  cases (inferInstance : Decidable (m.val < i.val)) with
  | isTrue hm1 =>
    have hm2 : m.val < j.val := Nat.lt_of_lt_of_le hm1 hij
    have hm3 : m.val < j.val + 1 := Nat.lt_succ_of_lt hm2
    simp only [hm1, hm2, hm3, ite_true]
  | isFalse hm1 =>
    cases (inferInstance : Decidable (m.val < j.val)) with
    | isTrue hm2 =>
      have hm3 : m.val + 1 < j.val + 1 := Nat.succ_lt_succ hm2
      simp only [hm1, hm2, hm3, ite_true, ite_false]
    | isFalse hm2 =>
      have hm3 : ¬ (m.val + 1 < j.val + 1) := fun h => hm2 (Nat.lt_of_succ_lt_succ h)
      have hm4 : ¬ (m.val + 1 < i.val) := fun h => hm1 (Nat.lt_of_succ_lt h)
      simp only [hm1, hm2, hm3, hm4, ite_false]

private theorem altSum_symm_zero (A : AbGrp) : ∀ (n : Nat) (F : Fin (n + 1) → Fin n → A.Carrier),
    (∀ (i j : Fin n), i.val ≤ j.val → F i.castSucc j = F j.succ i) →
    altSum A (n + 1) (fun j => altSum A n (F j)) = A.zero
  | 0, _, _ => by rw [altSum_succ]; simp only [altSum, ab_neg_zero, ab_add_zero]
  | n + 1, F, hsymm => by
    rw [altSum_succ]
    have hinner : (fun j : Fin (n + 1) => altSum A (n + 1) (F j.succ)) =
                  (fun j : Fin (n + 1) => A.add (F j.succ ⟨0, Nat.zero_lt_succ n⟩)
                    (A.neg (altSum A n (fun i => F j.succ i.succ)))) :=
      funext (fun j => altSum_succ A n (F j.succ))
    rw [hinner, altSum_add, altSum_neg]
    have hdiag : altSum A (n + 1) (fun j : Fin (n + 1) => F j.succ ⟨0, Nat.zero_lt_succ n⟩) =
                 altSum A (n + 1) (F ⟨0, Nat.zero_lt_succ (n + 1)⟩) := by
      apply altSum_congr
      intro j
      exact (hsymm ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _)).symm
    have hih : altSum A (n + 1) (fun j : Fin (n + 1) => altSum A n (fun i => F j.succ i.succ)) = A.zero := by
      apply altSum_symm_zero A n (fun j i => F j.succ i.succ)
      intro i j hij
      exact hsymm i.succ j.succ (Nat.succ_le_succ hij)
    rw [hdiag, hih, ab_neg_zero, ab_add_zero, A.add_neg]

private theorem evalInD_cechDiff {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D) (p : Nat)
    (x : CechCochain B C D p) (σ : Fin (p + 2) → Bool) :
    evalInD G L (cechDiff G L p x) σ =
    altSum D (p + 2) (fun k => evalInD G L x (face k σ)) := by
  dsimp only [evalInD, cechDiff]
  cases hU : allFalse (p + 2) σ
  · cases hV : allTrue (p + 2) σ
    · rfl
    · rw [if_neg (by decide), if_pos rfl, altSum_hom]
      apply altSum_congr
      intro k
      have hfV := allTrue_face k σ hV
      have hfU := allTrue_not_allFalse p (face k σ) hfV
      rw [hfU, hfV, if_neg (by decide), if_pos rfl]
  · rw [if_pos rfl, altSum_hom]
    apply altSum_congr
    intro k
    have hfU := allFalse_face k σ hU
    rw [hfU, if_pos rfl]

private theorem part3a_diff_sq {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D)
    (p : Nat) (x : CechCochain B C D p) :
    cechDiff G L (p + 1) (cechDiff G L p x) = cechZero B C D (p + 2) := by
  apply cechCochain_ext
  · show altSum B (p + 3) (fun _ => altSum B (p + 2) (fun _ => x.valU)) = B.zero
    cases (inferInstance : Decidable (p % 2 = 0)) with
    | isTrue hp => rw [altSum_const_even B (p + 2) (by omega), altSum_zero]
    | isFalse hp => exact altSum_const_even B (p + 3) (by omega) _
  · show altSum C (p + 3) (fun _ => altSum C (p + 2) (fun _ => x.valV)) = C.zero
    cases (inferInstance : Decidable (p % 2 = 0)) with
    | isTrue hp => rw [altSum_const_even C (p + 2) (by omega), altSum_zero]
    | isFalse hp => exact altSum_const_even C (p + 3) (by omega) _
  · intro σ
    show (if (allFalse (p + 3) σ || allTrue (p + 3) σ) = true then D.zero
          else altSum D (p + 3) (fun j => evalInD G L (cechDiff G L p x) (face j σ))) = D.zero
    split
    · rfl
    · rw [altSum_congr D (p + 3) _ _ (fun j => evalInD_cechDiff G L p x (face j σ))]
      apply altSum_symm_zero D (p + 2) (fun j i => evalInD G L x (face i (face j σ)))
      intro i j hij
      exact congrArg (evalInD G L x) (face_comm_succ i j σ hij).symm

private theorem eval_cechDiff0_VU {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D)
    (x : CechCochain B C D 0) :
    (cechDiff G L 0 x).valMix simplexVU = twoTermDiff G L (descentProj0 x) := by
  show (if (allFalse 2 simplexVU || allTrue 2 simplexVU) = true then D.zero
        else altSum D 2 (fun k => evalInD G L x (face k simplexVU))) = _
  have hp : (allFalse 2 simplexVU || allTrue 2 simplexVU) = false := rfl
  rw [hp, if_neg (by decide), altSum_succ, altSum_succ]
  have hf0 : evalInD G L x (face ⟨0, by decide⟩ simplexVU) = G.toFun x.valU := rfl
  have hf1 : evalInD G L x (face (Fin.succ ⟨0, by decide⟩) simplexVU) = L.toFun x.valV := rfl
  rw [hf0, hf1]
  simp only [altSum, ab_neg_zero, ab_add_zero]
  rfl

private theorem eval_cechDiff0_UV {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D)
    (x : CechCochain B C D 0) :
    (cechDiff G L 0 x).valMix (fun i => if i.val = 0 then false else true) =
    D.neg (twoTermDiff G L (descentProj0 x)) := by
  let sUV : Fin 2 → Bool := fun i => if i.val = 0 then false else true
  show (if (allFalse 2 sUV || allTrue 2 sUV) = true then D.zero
        else altSum D 2 (fun k => evalInD G L x (face k sUV))) = _
  have hp : (allFalse 2 sUV || allTrue 2 sUV) = false := rfl
  rw [hp, if_neg (by decide), altSum_succ, altSum_succ]
  have hf0 : evalInD G L x (face ⟨0, by decide⟩ sUV) = L.toFun x.valV := rfl
  have hf1 : evalInD G L x (face (Fin.succ ⟨0, by decide⟩) sUV) = G.toFun x.valU := rfl
  rw [hf0, hf1]
  simp only [altSum, ab_neg_zero, ab_add_zero]
  unfold twoTermDiff descentProj0
  rw [ab_neg_add_distrib, ab_neg_neg, D.add_comm]

private theorem fin2_cases (σ : Fin 2 → Bool) :
    σ = (fun _ => false) ∨ σ = (fun _ => true) ∨
    σ = simplexVU ∨ σ = (fun i => if i.val = 0 then false else true) := by
  cases h0 : σ ⟨0, by decide⟩ <;> cases h1 : σ ⟨1, by decide⟩
  · left; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
  · right; right; right; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
  · right; right; left; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
  · right; left; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1

private theorem part3b_chain_maps {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D) :
    (∀ (x : CechCochain B C D 0),
      descentProj1 (cechDiff G L 0 x) = twoTermDiff G L (descentProj0 x)) ∧
    (∀ (bc : B.Carrier × C.Carrier),
      descentProj0 (altIncl0 (D := D) bc) = bc ∧
      cechDiff G L 0 (altIncl0 (D := D) bc) = altIncl1 (twoTermDiff G L bc)) ∧
    (∀ (d : D.Carrier),
      descentProj1 (altIncl1 (B := B) (C := C) d) = d ∧
      cechDiff G L 1 (altIncl1 (B := B) (C := C) d) = cechZero B C D 2) := by
  refine ⟨fun x => eval_cechDiff0_VU G L x, ?_, ?_⟩
  · intro bc
    refine ⟨rfl, ?_⟩
    apply cechCochain_ext
    · exact altSum_const_even B 2 rfl bc.1
    · exact altSum_const_even C 2 rfl bc.2
    · intro σ
      rcases fin2_cases σ with rfl | rfl | rfl | rfl
      · exact (cechDiff G L 0 (altIncl0 (D := D) bc)).mix_pureU
      · exact (cechDiff G L 0 (altIncl0 (D := D) bc)).mix_pureV
      · exact eval_cechDiff0_VU G L (altIncl0 (D := D) bc)
      · exact eval_cechDiff0_UV G L (altIncl0 (D := D) bc)
  · intro d
    refine ⟨rfl, ?_⟩
    apply cechCochain_ext
    · exact altSum_zero B 3
    · exact altSum_zero C 3
    · intro σ
      show (if (allFalse 3 σ || allTrue 3 σ) = true then D.zero
            else altSum D 3 (fun k => evalInD G L (altIncl1 (B := B) (C := C) d) (face k σ))) = D.zero
      split
      · rfl
      · have hval : ∀ τ : Fin 2 → Bool, evalInD G L (altIncl1 (B := B) (C := C) d) τ =
            if τ ⟨0, by decide⟩ && !(τ ⟨1, by decide⟩) then d
            else if !(τ ⟨0, by decide⟩) && τ ⟨1, by decide⟩ then D.neg d
            else D.zero := by
          intro τ
          rcases fin2_cases τ with rfl | rfl | rfl | rfl
          · exact G.map_zero
          · exact L.map_zero
          · rfl
          · rfl
        rw [altSum_congr D 3 _ _ (fun k => hval (face k σ))]
        rw [altSum_succ, altSum_succ, altSum_succ]
        simp only [altSum, ab_neg_zero, ab_add_zero]
        have hf00 : (face ⟨0, by decide⟩ σ) ⟨0, by decide⟩ = σ ⟨1, by decide⟩ := rfl
        have hf01 : (face ⟨0, by decide⟩ σ) ⟨1, by decide⟩ = σ ⟨2, by decide⟩ := rfl
        have hf10 : (face (Fin.succ ⟨0, by decide⟩) σ) ⟨0, by decide⟩ = σ ⟨0, by decide⟩ := rfl
        have hf11 : (face (Fin.succ ⟨0, by decide⟩) σ) ⟨1, by decide⟩ = σ ⟨2, by decide⟩ := rfl
        have hf20 : (face (Fin.succ (Fin.succ ⟨0, by decide⟩)) σ) ⟨0, by decide⟩ = σ ⟨0, by decide⟩ := rfl
        have hf21 : (face (Fin.succ (Fin.succ ⟨0, by decide⟩)) σ) ⟨1, by decide⟩ = σ ⟨1, by decide⟩ := rfl
        rw [hf00, hf01, hf10, hf11, hf20, hf21]
        cases σ ⟨0, by decide⟩ <;> cases σ ⟨1, by decide⟩ <;> cases σ ⟨2, by decide⟩ <;>
          simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
                     Bool.false_eq_true, ite_true, ite_false,
                     ab_neg_zero, ab_neg_neg, D.zero_add, ab_add_zero, D.add_neg, ab_neg_add]

private theorem part3c_H0 {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D)
    (x : CechCochain B C D 0) :
    cechDiff G L 0 x = cechZero B C D 1 ↔ twoTermDiff G L (descentProj0 x) = D.zero := by
  constructor
  · intro h
    have h1 := eval_cechDiff0_VU G L x
    rw [h] at h1
    exact h1.symm
  · intro h
    apply cechCochain_ext
    · exact altSum_const_even B 2 rfl x.valU
    · exact altSum_const_even C 2 rfl x.valV
    · intro σ
      rcases fin2_cases σ with rfl | rfl | rfl | rfl
      · exact (cechDiff G L 0 x).mix_pureU
      · exact (cechDiff G L 0 x).mix_pureV
      · rw [eval_cechDiff0_VU, h]; rfl
      · rw [eval_cechDiff0_UV, h, ab_neg_zero]; rfl

private theorem part3d_H1 {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D)
    (x : CechCochain B C D 1) (hx : cechDiff G L 1 x = cechZero B C D 2) :
    x = altIncl1 (descentProj1 x) ∧
    ((∃ bc : B.Carrier × C.Carrier, twoTermDiff G L bc = descentProj1 x) ↔
     (∃ y : CechCochain B C D 0, cechDiff G L 0 y = x)) := by
  have hU : x.valU = B.zero := by
    have h1 : altSum B 3 (fun _ => x.valU) = B.zero := congrArg CechCochain.valU hx
    rw [altSum_const_odd B 3 rfl x.valU] at h1
    exact h1
  have hV : x.valV = C.zero := by
    have h1 : altSum C 3 (fun _ => x.valV) = C.zero := congrArg CechCochain.valV hx
    rw [altSum_const_odd C 3 rfl x.valV] at h1
    exact h1
  have hUV : x.valMix (fun i => if i.val = 0 then false else true) = D.neg (x.valMix simplexVU) := by
    let sUVU : Fin 3 → Bool := fun i => if i.val = 1 then true else false
    have h1 : (cechDiff G L 1 x).valMix sUVU = D.zero := congrArg (fun c => c.valMix sUVU) hx
    change (if (allFalse 3 sUVU || allTrue 3 sUVU) = true then D.zero
            else altSum D 3 (fun k => evalInD G L x (face k sUVU))) = D.zero at h1
    have hp : (allFalse 3 sUVU || allTrue 3 sUVU) = false := rfl
    rw [hp, if_neg (by decide), altSum_succ, altSum_succ, altSum_succ] at h1
    simp only [altSum, ab_neg_zero, ab_add_zero] at h1
    have hf0 : face ⟨0, by decide⟩ sUVU = simplexVU := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hf1 : face (Fin.succ ⟨0, by decide⟩) sUVU = (fun _ => false) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hf2 : face (Fin.succ (Fin.succ ⟨0, by decide⟩)) sUVU =
               (fun i => if i.val = 0 then false else true) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hf0, hf1, hf2] at h1
    have he0 : evalInD G L x simplexVU = x.valMix simplexVU := rfl
    have he1 : evalInD G L x (fun _ => false) = D.zero := by
      dsimp only [evalInD]
      rw [allFalse_const, if_pos rfl, hU, G.map_zero]
    have he2 : evalInD G L x (fun i => if i.val = 0 then false else true) =
               x.valMix (fun i => if i.val = 0 then false else true) := rfl
    rw [he0, he1, he2, D.zero_add, ab_neg_neg] at h1
    exact ab_neg_eq_of_add_eq_zero D h1
  have hxeq : x = altIncl1 (descentProj1 x) := by
    apply cechCochain_ext hU hV
    intro σ
    rcases fin2_cases σ with rfl | rfl | rfl | rfl
    · exact x.mix_pureU
    · exact x.mix_pureV
    · rfl
    · exact hUV
  refine ⟨hxeq, ?_⟩
  constructor
  · rintro ⟨bc, hbc⟩
    refine ⟨altIncl0 (D := D) bc, ?_⟩
    rw [(part3b_chain_maps G L).2.1 bc |>.2, hbc, ← hxeq]
  · rintro ⟨y, hy⟩
    refine ⟨descentProj0 y, ?_⟩
    rw [← eval_cechDiff0_VU G L y, hy]
    rfl

private def prependBool {n : Nat} (b : Bool) (σ : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val = 0 then b else σ ⟨i.val - 1, by omega⟩

private theorem face_zero_prependBool {p : Nat} (b : Bool) (σ : Fin (p + 1) → Bool) :
    face ⟨0, Nat.zero_lt_succ (p + 1)⟩ (prependBool b σ) = σ := by
  funext i
  unfold face prependBool
  have h1 : ¬ (i.val < 0) := Nat.not_lt_zero _
  simp only [h1, ite_false, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, dite_false]
  rfl

private theorem face_succ_prependBool {p : Nat} (b : Bool) (k : Fin (p + 2))
    (σ : Fin (p + 2) → Bool) :
    face k.succ (prependBool b σ) = prependBool b (face k σ) := by
  funext i
  unfold face prependBool
  cases i using Fin.cases with
  | zero =>
    have h1 : 0 < k.val + 1 := Nat.zero_lt_succ _
    simp only [Fin.val_zero, Fin.val_succ, h1, ite_true]
    rfl
  | succ j =>
    have hne : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
    cases (inferInstance : Decidable (j.val < k.val)) with
    | isTrue hjk =>
      have h1 : j.val + 1 < k.val + 1 := Nat.succ_lt_succ hjk
      simp only [Fin.val_succ, h1, hjk, ite_true, hne, dite_false, Nat.add_sub_cancel]
    | isFalse hjk =>
      have h1 : ¬ (j.val + 1 < k.val + 1) := fun h => hjk (Nat.lt_of_succ_lt_succ h)
      have hne2 : j.val + 1 + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [Fin.val_succ, h1, hjk, ite_false, hne, hne2, dite_false, Nat.add_sub_cancel]

private theorem prependBool_false_const (n : Nat) :
    prependBool false (fun _ : Fin n => false) = (fun _ : Fin (n + 1) => false) := by
  funext i; unfold prependBool; split <;> rfl

private theorem altSum_prepend_cancel (D : AbGrp) (p : Nat)
    (g : (Fin (p + 2) → Bool) → D.Carrier)
    (hclosed : ∀ τ : Fin (p + 3) → Bool, altSum D (p + 3) (fun k => g (face k τ)) = D.zero)
    (σ : Fin (p + 2) → Bool) :
    altSum D (p + 2) (fun k => g (prependBool false (face k σ))) = g σ := by
  have h0 := hclosed (prependBool false σ)
  rw [altSum_succ] at h0
  rw [face_zero_prependBool] at h0
  have hs : altSum D (p + 2) (fun k : Fin (p + 2) => g (face k.succ (prependBool false σ))) =
            altSum D (p + 2) (fun k : Fin (p + 2) => g (prependBool false (face k σ))) :=
    altSum_congr D (p + 2) _ _ (fun k => congrArg g (face_succ_prependBool false k σ))
  rw [hs] at h0
  exact ((ab_sub_eq_zero_iff D _ _).mp h0).symm

private def cechSub {B C D : AbGrp} {p : Nat} (x y : CechCochain B C D p) : CechCochain B C D p where
  valU := B.add x.valU (B.neg y.valU)
  valV := C.add x.valV (C.neg y.valV)
  valMix σ := D.add (x.valMix σ) (D.neg (y.valMix σ))
  mix_pureU := by rw [x.mix_pureU, y.mix_pureU, ab_neg_zero, D.zero_add]
  mix_pureV := by rw [x.mix_pureV, y.mix_pureV, ab_neg_zero, D.zero_add]

private def cechAdd {B C D : AbGrp} {p : Nat} (x y : CechCochain B C D p) : CechCochain B C D p where
  valU := B.add x.valU y.valU
  valV := C.add x.valV y.valV
  valMix σ := D.add (x.valMix σ) (y.valMix σ)
  mix_pureU := by rw [x.mix_pureU, y.mix_pureU, D.zero_add]
  mix_pureV := by rw [x.mix_pureV, y.mix_pureV, D.zero_add]

private theorem evalInD_sub {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D) {p : Nat}
    (x y : CechCochain B C D p) (τ : Fin (p + 1) → Bool) :
    evalInD G L (cechSub x y) τ = D.add (evalInD G L x τ) (D.neg (evalInD G L y τ)) := by
  dsimp only [evalInD, cechSub]
  split
  · rw [G.map_add, abHom_neg]
  · split
    · rw [L.map_add, abHom_neg]
    · rfl

private theorem evalInD_add {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D) {p : Nat}
    (x y : CechCochain B C D p) (τ : Fin (p + 1) → Bool) :
    evalInD G L (cechAdd x y) τ = D.add (evalInD G L x τ) (evalInD G L y τ) := by
  dsimp only [evalInD, cechAdd]
  split
  · rw [G.map_add]
  · split
    · rw [L.map_add]
    · rfl

private theorem cechDiff_sub {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D) (p : Nat)
    (x y : CechCochain B C D p) :
    cechDiff G L p (cechSub x y) = cechSub (cechDiff G L p x) (cechDiff G L p y) := by
  apply cechCochain_ext
  · show altSum B (p + 2) (fun _ => B.add x.valU (B.neg y.valU)) =
         B.add (altSum B (p + 2) (fun _ => x.valU)) (B.neg (altSum B (p + 2) (fun _ => y.valU)))
    rw [altSum_add, altSum_neg]
  · show altSum C (p + 2) (fun _ => C.add x.valV (C.neg y.valV)) =
         C.add (altSum C (p + 2) (fun _ => x.valV)) (C.neg (altSum C (p + 2) (fun _ => y.valV)))
    rw [altSum_add, altSum_neg]
  · intro σ
    show (if (allFalse (p + 2) σ || allTrue (p + 2) σ) = true then D.zero
          else altSum D (p + 2) (fun k => evalInD G L (cechSub x y) (face k σ))) =
         D.add (if (allFalse (p + 2) σ || allTrue (p + 2) σ) = true then D.zero
                else altSum D (p + 2) (fun k => evalInD G L x (face k σ)))
               (D.neg (if (allFalse (p + 2) σ || allTrue (p + 2) σ) = true then D.zero
                       else altSum D (p + 2) (fun k => evalInD G L y (face k σ))))
    split
    · rw [ab_neg_zero, D.zero_add]
    · rw [altSum_congr D (p + 2) _ _ (fun k => evalInD_sub G L x y (face k σ)),
          altSum_add, altSum_neg]

private theorem cechDiff_add {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D) (p : Nat)
    (x y : CechCochain B C D p) :
    cechDiff G L p (cechAdd x y) = cechAdd (cechDiff G L p x) (cechDiff G L p y) := by
  apply cechCochain_ext
  · show altSum B (p + 2) (fun _ => B.add x.valU y.valU) =
         B.add (altSum B (p + 2) (fun _ => x.valU)) (altSum B (p + 2) (fun _ => y.valU))
    rw [altSum_add]
  · show altSum C (p + 2) (fun _ => C.add x.valV y.valV) =
         C.add (altSum C (p + 2) (fun _ => x.valV)) (altSum C (p + 2) (fun _ => y.valV))
    rw [altSum_add]
  · intro σ
    show (if (allFalse (p + 2) σ || allTrue (p + 2) σ) = true then D.zero
          else altSum D (p + 2) (fun k => evalInD G L (cechAdd x y) (face k σ))) =
         D.add (if (allFalse (p + 2) σ || allTrue (p + 2) σ) = true then D.zero
                else altSum D (p + 2) (fun k => evalInD G L x (face k σ)))
               (if (allFalse (p + 2) σ || allTrue (p + 2) σ) = true then D.zero
                else altSum D (p + 2) (fun k => evalInD G L y (face k σ)))
    split
    · rw [D.zero_add]
    · rw [altSum_congr D (p + 2) _ _ (fun k => evalInD_add G L x y (face k σ)), altSum_add]

private theorem part3e_higher_vanishing {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D)
    (p : Nat) (x : CechCochain B C D (p + 2))
    (hx : cechDiff G L (p + 2) x = cechZero B C D (p + 3)) :
    ∃ y : CechCochain B C D (p + 1), cechDiff G L (p + 1) y = x := by
  let yPure : CechCochain B C D (p + 1) :=
    { valU := if p % 2 = 0 then x.valU else B.zero
      valV := if p % 2 = 0 then x.valV else C.zero
      valMix := fun _ => D.zero
      mix_pureU := rfl
      mix_pureV := rfl }
  let x1 : CechCochain B C D (p + 2) := cechSub x (cechDiff G L (p + 1) yPure)
  have hx1_closed : cechDiff G L (p + 2) x1 = cechZero B C D (p + 3) := by
    rw [cechDiff_sub, hx, part3a_diff_sq]
    apply cechCochain_ext
    · show B.add B.zero (B.neg B.zero) = B.zero; rw [ab_neg_zero, B.zero_add]
    · show C.add C.zero (C.neg C.zero) = C.zero; rw [ab_neg_zero, C.zero_add]
    · intro _; show D.add D.zero (D.neg D.zero) = D.zero; rw [ab_neg_zero, D.zero_add]
  have hx1_U : x1.valU = B.zero := by
    show B.add x.valU (B.neg (altSum B (p + 3) (fun _ => if p % 2 = 0 then x.valU else B.zero))) = B.zero
    cases (inferInstance : Decidable (p % 2 = 0)) with
    | isTrue hp => rw [if_pos hp, altSum_const_odd B (p + 3) (by omega), B.add_neg]
    | isFalse hp =>
      have hU0 : x.valU = B.zero := by
        have h := congrArg CechCochain.valU hx
        change altSum B (p + 4) (fun _ => x.valU) = B.zero at h
        rw [altSum_const_odd B (p + 4) (by omega)] at h
        exact h
      rw [if_neg hp, altSum_zero, ab_neg_zero, ab_add_zero, hU0]
  have hx1_V : x1.valV = C.zero := by
    show C.add x.valV (C.neg (altSum C (p + 3) (fun _ => if p % 2 = 0 then x.valV else C.zero))) = C.zero
    cases (inferInstance : Decidable (p % 2 = 0)) with
    | isTrue hp => rw [if_pos hp, altSum_const_odd C (p + 3) (by omega), C.add_neg]
    | isFalse hp =>
      have hV0 : x.valV = C.zero := by
        have h := congrArg CechCochain.valV hx
        change altSum C (p + 4) (fun _ => x.valV) = C.zero at h
        rw [altSum_const_odd C (p + 4) (by omega)] at h
        exact h
      rw [if_neg hp, altSum_zero, ab_neg_zero, ab_add_zero, hV0]
  have hx1_eval : ∀ τ : Fin (p + 3) → Bool, evalInD G L x1 τ = x1.valMix τ := by
    intro τ
    dsimp only [evalInD]
    cases hU : allFalse (p + 3) τ
    · cases hV : allTrue (p + 3) τ
      · rfl
      · have hτ : τ = (fun _ => true) := funext ((allTrue_iff _ τ).mp hV)
        rw [hτ, if_neg (by decide), if_pos rfl, hx1_V, L.map_zero, x1.mix_pureV]
    · have hτ : τ = (fun _ => false) := funext ((allFalse_iff _ τ).mp hU)
      rw [hτ, if_pos rfl, hx1_U, G.map_zero, x1.mix_pureU]
  have hx1_Eclosed : ∀ τ : Fin (p + 4) → Bool,
      altSum D (p + 4) (fun k => x1.valMix (face k τ)) = D.zero := by
    intro τ
    have h0 := congrArg (fun c => evalInD G L c τ) hx1_closed
    rw [evalInD_cechDiff] at h0
    have hzero : evalInD G L (cechZero B C D (p + 3)) τ = D.zero := by
      dsimp only [evalInD, cechZero]
      split
      · exact G.map_zero
      · split
        · exact L.map_zero
        · rfl
    rw [hzero] at h0
    rw [← altSum_congr D (p + 4) _ _ (fun k => hx1_eval (face k τ))]
    exact h0
  let z0 : (Fin (p + 2) → Bool) → D.Carrier := fun σ => x1.valMix (prependBool false σ)
  have hz0_U : z0 (fun _ => false) = D.zero := by
    show x1.valMix (prependBool false (fun _ => false)) = D.zero
    rw [prependBool_false_const, x1.mix_pureU]
  have hz0_bound : ∀ σ : Fin (p + 3) → Bool,
      altSum D (p + 3) (fun k => z0 (face k σ)) = x1.valMix σ :=
    fun σ => altSum_prepend_cancel D (p + 1) x1.valMix hx1_Eclosed σ
  let w : (Fin (p + 1) → Bool) → D.Carrier :=
    fun τ => if p % 2 = 1 && allTrue (p + 1) τ then z0 (fun _ => true) else D.zero
  let dw : (Fin (p + 2) → Bool) → D.Carrier :=
    fun σ => altSum D (p + 2) (fun k => w (face k σ))
  let zFun : (Fin (p + 2) → Bool) → D.Carrier := fun σ => D.add (z0 σ) (D.neg (dw σ))
  have hdw_U : dw (fun _ => false) = D.zero := by
    show altSum D (p + 2) (fun k => w (face k (fun _ => false))) = D.zero
    have hw0 : ∀ k : Fin (p + 2), w (face k (fun _ => false)) = D.zero := by
      intro k
      have hf := allFalse_face k (fun _ => false) (allFalse_const (p + 2))
      have hnt := allFalse_not_allTrue p _ hf
      dsimp only [w]
      rw [hnt, Bool.and_false]
      rfl
    rw [altSum_congr D (p + 2) _ _ hw0, altSum_zero]
  have hzFun_U : zFun (fun _ => false) = D.zero := by
    show D.add (z0 (fun _ => false)) (D.neg (dw (fun _ => false))) = D.zero
    rw [hz0_U, hdw_U, ab_neg_zero, D.zero_add]
  have hzFun_V : zFun (fun _ => true) = D.zero := by
    show D.add (z0 (fun _ => true)) (D.neg (dw (fun _ => true))) = D.zero
    cases (inferInstance : Decidable (p % 2 = 0)) with
    | isTrue hp =>
      have hdw0 : dw (fun _ => true) = D.zero := by
        show altSum D (p + 2) (fun k => w (face k (fun _ => true))) = D.zero
        have hw0 : ∀ k, w (face k (fun _ => true)) = D.zero := by
          intro k
          have hne : decide (p % 2 = 1) = false := by
            cases hdec : decide (p % 2 = 1)
            · rfl
            · exfalso; have := of_decide_eq_true hdec; omega
          dsimp only [w]
          rw [hne, Bool.false_and]
          rfl
        rw [altSum_congr D (p + 2) _ _ hw0, altSum_zero]
      have hzV0 : z0 (fun _ => true) = D.zero := by
        have h := hz0_bound (fun _ => true)
        rw [x1.mix_pureV] at h
        have hf : ∀ k, z0 (face k (fun _ => true)) = z0 (fun _ => true) := by
          intro k; apply congrArg z0; funext i; unfold face; split <;> rfl
        rw [altSum_congr D (p + 3) _ _ hf, altSum_const_odd D (p + 3) (by omega)] at h
        exact h
      rw [hzV0, hdw0, ab_neg_zero, D.zero_add]
    | isFalse hp =>
      have hdwV : dw (fun _ => true) = z0 (fun _ => true) := by
        show altSum D (p + 2) (fun k => w (face k (fun _ => true))) = z0 (fun _ => true)
        have hdec1 : decide (p % 2 = 1) = true := decide_eq_true (by omega)
        have hw1 : ∀ k, w (face k (fun _ => true)) = z0 (fun _ => true) := by
          intro k
          have hf := allTrue_face k (fun _ => true) (allTrue_const _)
          dsimp only [w]
          rw [hdec1, hf]
          rfl
        rw [altSum_congr D (p + 2) _ _ hw1]
        exact altSum_const_odd D (p + 2) (by omega) _
      rw [hdwV, D.add_neg]
  let yMix : CechCochain B C D (p + 1) :=
    { valU := B.zero
      valV := C.zero
      valMix := zFun
      mix_pureU := hzFun_U
      mix_pureV := hzFun_V }
  have hyMix_eval : ∀ τ : Fin (p + 2) → Bool, evalInD G L yMix τ = zFun τ := by
    intro τ
    dsimp only [evalInD]
    cases hU : allFalse (p + 2) τ
    · cases hV : allTrue (p + 2) τ
      · rfl
      · have hτ : τ = (fun _ => true) := funext ((allTrue_iff _ τ).mp hV)
        rw [hτ, if_neg (by decide), if_pos rfl, L.map_zero, hzFun_V]
    · have hτ : τ = (fun _ => false) := funext ((allFalse_iff _ τ).mp hU)
      rw [hτ, if_pos rfl, G.map_zero, hzFun_U]
  have hdiff_yMix : cechDiff G L (p + 1) yMix = x1 := by
    apply cechCochain_ext
    · rw [hx1_U]; exact altSum_zero B (p + 3)
    · rw [hx1_V]; exact altSum_zero C (p + 3)
    · intro σ
      show (if (allFalse (p + 3) σ || allTrue (p + 3) σ) = true then D.zero
            else altSum D (p + 3) (fun k => evalInD G L yMix (face k σ))) = x1.valMix σ
      cases hpure : (allFalse (p + 3) σ || allTrue (p + 3) σ)
      · rw [if_neg (by decide)]
        rw [altSum_congr D (p + 3) _ _ (fun k => hyMix_eval (face k σ))]
        simp only [zFun]
        rw [altSum_add, altSum_neg, hz0_bound σ]
        have hddw : altSum D (p + 3) (fun j => dw (face j σ)) = D.zero := by
          apply altSum_symm_zero D (p + 2) (fun j i => w (face i (face j σ)))
          intro i j hij
          exact congrArg w (face_comm_succ i j σ hij).symm
        rw [hddw, ab_neg_zero, ab_add_zero]
      · rw [if_pos rfl]
        rcases Bool.or_eq_true_iff.mp hpure with hU | hV
        · have hσ : σ = (fun _ => false) := funext ((allFalse_iff _ σ).mp hU)
          rw [hσ, x1.mix_pureU]
        · have hσ : σ = (fun _ => true) := funext ((allTrue_iff _ σ).mp hV)
          rw [hσ, x1.mix_pureV]
  refine ⟨cechAdd yPure yMix, ?_⟩
  rw [cechDiff_add, hdiff_yMix]
  apply cechCochain_ext
  · show B.add (cechDiff G L (p + 1) yPure).valU
               (B.add x.valU (B.neg (cechDiff G L (p + 1) yPure).valU)) = x.valU
    rw [B.add_comm]
    exact ab_sub_add_cancel B x.valU _
  · show C.add (cechDiff G L (p + 1) yPure).valV
               (C.add x.valV (C.neg (cechDiff G L (p + 1) yPure).valV)) = x.valV
    rw [C.add_comm]
    exact ab_sub_add_cancel C x.valV _
  · intro σ
    show D.add ((cechDiff G L (p + 1) yPure).valMix σ)
               (D.add (x.valMix σ) (D.neg ((cechDiff G L (p + 1) yPure).valMix σ))) = x.valMix σ
    rw [D.add_comm]
    exact ab_sub_add_cancel D (x.valMix σ) _

end OMA.S_mo_512149

theorem OMA.solution : type_of% @OMA.S_mo_512149.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.S_mo_512149.part1_hfp_dgcat
  · exact OMA.S_mo_512149.part2_mapping_cone
  · intro B C D G L
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact OMA.S_mo_512149.part3a_diff_sq G L
    · exact (OMA.S_mo_512149.part3b_chain_maps G L).1
    · exact (OMA.S_mo_512149.part3b_chain_maps G L).2.1
    · exact (OMA.S_mo_512149.part3b_chain_maps G L).2.2
    · exact OMA.S_mo_512149.part3c_H0 G L
    · exact OMA.S_mo_512149.part3d_H1 G L
    · exact OMA.S_mo_512149.part3e_higher_vanishing G L
