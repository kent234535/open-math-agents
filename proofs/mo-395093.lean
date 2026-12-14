import OMAStatements.S_mo_395093

/-!
# Proof for mo-395093: Braid 2-Groups, Symmetric 2-Groups, and the Zamolodchikov Tetrahedron Equation

Constructive (zero `Classical.choice`) proof of all four parts of `OMA.S_mo_395093.main`.
-/

namespace OMA.S_mo_395093.Proof

open OMA.S_mo_395093

/-! ## Part 1: Group arithmetic and strict 2-groups (crossed modules) -/

private theorem grp_mul_right_inv (G : Grp) (a : G.carrier) :
    G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.inv a) = G.one := G.mul_left_inv (G.inv a)
  calc G.mul a (G.inv a)
      = G.mul G.one (G.mul a (G.inv a)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by rw [h1]
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) (G.mul a (G.inv a))) := G.mul_assoc _ _ _
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.mul (G.inv a) a) (G.inv a)) := by rw [G.mul_assoc]
    _ = G.mul (G.inv (G.inv a)) (G.mul G.one (G.inv a)) := by rw [G.mul_left_inv]
    _ = G.mul (G.inv (G.inv a)) (G.inv a) := by rw [G.one_mul]
    _ = G.one := h1

private theorem grp_mul_one (G : Grp) (a : G.carrier) : G.mul a G.one = a := by
  calc G.mul a G.one
      = G.mul a (G.mul (G.inv a) a) := by rw [G.mul_left_inv]
    _ = G.mul (G.mul a (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one a := by rw [grp_mul_right_inv]
    _ = a := G.one_mul a

private theorem grp_mul_left_cancel (G : Grp) {a b c : G.carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  calc b = G.mul G.one b := (G.one_mul b).symm
    _ = G.mul (G.mul (G.inv a) a) b := by rw [G.mul_left_inv]
    _ = G.mul (G.inv a) (G.mul a b) := G.mul_assoc _ _ _
    _ = G.mul (G.inv a) (G.mul a c) := by rw [h]
    _ = G.mul (G.mul (G.inv a) a) c := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one c := by rw [G.mul_left_inv]
    _ = c := G.one_mul c

private theorem grp_inv_unique (G : Grp) {a b : G.carrier}
    (h : G.mul a b = G.one) : b = G.inv a := by
  apply grp_mul_left_cancel G (a := a)
  rw [h, grp_mul_right_inv]

private theorem grp_inv_mul (G : Grp) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm
  apply grp_inv_unique G
  calc G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))
      = G.mul a (G.mul b (G.mul (G.inv b) (G.inv a))) := G.mul_assoc _ _ _
    _ = G.mul a (G.mul (G.mul b (G.inv b)) (G.inv a)) := by rw [G.mul_assoc]
    _ = G.mul a (G.mul G.one (G.inv a)) := by rw [grp_mul_right_inv]
    _ = G.mul a (G.inv a) := by rw [G.one_mul]
    _ = G.one := grp_mul_right_inv G a

private theorem grp_hom_map_one {A B : Grp} (f : GrpHom A B) :
    f.toFun A.one = B.one := by
  apply grp_mul_left_cancel B (a := f.toFun A.one)
  rw [← f.map_mul, A.one_mul, grp_mul_one]

private theorem grp_hom_map_inv {A B : Grp} (f : GrpHom A B) (a : A.carrier) :
    f.toFun (A.inv a) = B.inv (f.toFun a) := by
  apply grp_inv_unique B
  rw [← f.map_mul, grp_mul_right_inv, grp_hom_map_one]

private theorem crossedModule_interchange (M : CrossedModule)
    (f₁ f₂ g₁ g₂ : TwoMor M) (hf : f₁.tgt = f₂.src) (hg : g₁.tgt = g₂.src) :
    (TwoMor.hcomp f₁ g₁).tgt = (TwoMor.hcomp f₂ g₂).src ∧
    TwoMor.hcomp (TwoMor.vcomp f₂ f₁) (TwoMor.vcomp g₂ g₁) =
      TwoMor.vcomp (TwoMor.hcomp f₂ g₂) (TwoMor.hcomp f₁ g₁) := by
  constructor
  · dsimp only [TwoMor.tgt, TwoMor.hcomp] at hf hg ⊢
    rw [M.bd.map_mul, M.equivariant]
    rw [← hf, ← hg]
    simp only [M.G.mul_assoc]
    rw [← M.G.mul_assoc (M.G.inv f₁.src) f₁.src g₁.src, M.G.mul_left_inv, M.G.one_mul]
  · dsimp only [TwoMor.hcomp, TwoMor.vcomp]
    congr 1
    rw [M.act_hom, ← hf]
    dsimp only [TwoMor.tgt]
    rw [M.act_mul, M.peiffer]
    simp only [M.H.mul_assoc]
    rw [← M.H.mul_assoc (M.H.inv f₁.arr) f₁.arr, M.H.mul_left_inv, M.H.one_mul]

private theorem crossedModule_ker_central (M : CrossedModule)
    (h₁ h₂ : M.H.carrier) (hker : M.bd.toFun h₁ = M.G.one) :
    M.H.mul h₁ h₂ = M.H.mul h₂ h₁ := by
  have hp : M.H.mul (M.H.mul h₁ h₂) (M.H.inv h₁) = h₂ := by
    rw [← M.peiffer, hker, M.act_one]
  calc M.H.mul h₁ h₂
      = M.H.mul (M.H.mul h₁ h₂) M.H.one := (grp_mul_one M.H _).symm
    _ = M.H.mul (M.H.mul h₁ h₂) (M.H.mul (M.H.inv h₁) h₁) := by rw [M.H.mul_left_inv]
    _ = M.H.mul (M.H.mul (M.H.mul h₁ h₂) (M.H.inv h₁)) h₁ := (M.H.mul_assoc _ _ _).symm
    _ = M.H.mul h₂ h₁ := by rw [hp]

/-! ## Part 2: Automorphism 2-group `AUT(G)`, `Sym n`, and Coxeter/braid relations -/

private structure GrpAut (G : Grp) where
  toFun : G.carrier → G.carrier
  invFun : G.carrier → G.carrier
  map_mul : ∀ x y, toFun (G.mul x y) = G.mul (toFun x) (toFun y)
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

private theorem grpAut_ext {G : Grp} {α β : GrpAut G}
    (h : ∀ x, α.toFun x = β.toFun x) : α = β := by
  have hinv : ∀ y, α.invFun y = β.invFun y := by
    intro y
    have h1 : β.toFun (α.invFun y) = y := by
      rw [← h, α.right_inv]
    calc α.invFun y = β.invFun (β.toFun (α.invFun y)) := (β.left_inv _).symm
      _ = β.invFun y := by rw [h1]
  cases α
  cases β
  congr
  · funext x; exact h x
  · funext y; exact hinv y

private def autGrp (G : Grp) : Grp where
  carrier := GrpAut G
  one := ⟨id, id, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  mul α β :=
    { toFun := fun x => α.toFun (β.toFun x)
      invFun := fun x => β.invFun (α.invFun x)
      map_mul := fun x y => by rw [β.map_mul, α.map_mul]
      left_inv := fun x => by rw [α.left_inv, β.left_inv]
      right_inv := fun x => by rw [β.right_inv, α.right_inv] }
  inv α :=
    { toFun := α.invFun
      invFun := α.toFun
      map_mul := fun x y => by
        have h : α.toFun (α.invFun (G.mul x y)) = α.toFun (G.mul (α.invFun x) (α.invFun y)) := by
          rw [α.right_inv, α.map_mul, α.right_inv, α.right_inv]
        calc α.invFun (G.mul x y)
            = α.invFun (α.toFun (α.invFun (G.mul x y))) := (α.left_inv _).symm
          _ = α.invFun (α.toFun (G.mul (α.invFun x) (α.invFun y))) := by rw [h]
          _ = G.mul (α.invFun x) (α.invFun y) := α.left_inv _
      left_inv := α.right_inv
      right_inv := α.left_inv }
  mul_assoc _ _ _ := grpAut_ext (fun _ => rfl)
  one_mul _ := grpAut_ext (fun _ => rfl)
  mul_left_inv α := grpAut_ext (fun x => α.left_inv x)

private def innerAut (G : Grp) (g : G.carrier) : GrpAut G where
  toFun x := G.mul (G.mul g x) (G.inv g)
  invFun x := G.mul (G.mul (G.inv g) x) g
  map_mul x y := by
    simp only [G.mul_assoc]
    rw [← G.mul_assoc (G.inv g) g, G.mul_left_inv, G.one_mul]
  left_inv x := by
    simp only [G.mul_assoc]
    rw [← G.mul_assoc (G.inv g) g, G.mul_left_inv, G.one_mul, grp_mul_one]
  right_inv x := by
    simp only [G.mul_assoc]
    rw [← G.mul_assoc g (G.inv g), grp_mul_right_inv, G.one_mul, grp_mul_one]

private def autCrossedModule (G : Grp) : CrossedModule where
  H := G
  G := autGrp G
  bd :=
    { toFun := innerAut G
      map_mul := fun x y => grpAut_ext (fun z => by
        change G.mul (G.mul (G.mul x y) z) (G.inv (G.mul x y)) =
          G.mul (G.mul x (G.mul (G.mul y z) (G.inv y))) (G.inv x)
        rw [grp_inv_mul]
        simp only [G.mul_assoc]) }
  act α h := α.toFun h
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_hom α h₁ h₂ := α.map_mul h₁ h₂
  equivariant α h := grpAut_ext (fun z => by
    let αHom : GrpHom G G := ⟨α.toFun, α.map_mul⟩
    have hinv : α.toFun (G.inv h) = G.inv (α.toFun h) := grp_hom_map_inv αHom h
    change G.mul (G.mul (α.toFun h) z) (G.inv (α.toFun h)) =
      α.toFun (G.mul (G.mul h (α.invFun z)) (G.inv h))
    rw [α.map_mul, α.map_mul, α.right_inv, hinv])
  peiffer _ _ := rfl

private theorem perm_ext {n : Nat} {p q : Perm n}
    (h : ∀ x : Fin n, p.toFun x = q.toFun x) : p = q := by
  have hinv : ∀ y : Fin n, p.invFun y = q.invFun y := by
    intro y
    have h1 : q.toFun (p.invFun y) = y := by rw [← h, p.right_inv]
    calc p.invFun y = q.invFun (q.toFun (p.invFun y)) := (q.left_inv _).symm
      _ = q.invFun y := by rw [h1]
  cases p
  cases q
  congr
  · funext x; exact h x
  · funext y; exact hinv y

private def Perm.inv {n : Nat} (p : Perm n) : Perm n where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

private theorem adjTrans_apply_i {n i : Nat} (hi : i + 1 < n) (x : Fin n) (hx : x.val = i) :
    (adjTrans n i).toFun x = ⟨i + 1, hi⟩ := by
  dsimp only [adjTrans]
  exact dif_pos ⟨hx, hi⟩

private theorem adjTrans_apply_succ {n i : Nat} (hi : i + 1 < n) (x : Fin n)
    (hx : x.val = i + 1) :
    (adjTrans n i).toFun x = ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  dsimp only [adjTrans]
  have h1 : ¬ (x.val = i ∧ i + 1 < n) := by omega
  rw [dif_neg h1, dif_pos ⟨hx, hi⟩]

private theorem adjTrans_apply_other {n i : Nat} (x : Fin n)
    (h1 : x.val ≠ i) (h2 : x.val ≠ i + 1) :
    (adjTrans n i).toFun x = x := by
  dsimp only [adjTrans]
  have ha : ¬ (x.val = i ∧ i + 1 < n) := fun h => h1 h.1
  have hb : ¬ (x.val = i + 1 ∧ i + 1 < n) := fun h => h2 h.1
  rw [dif_neg ha, dif_neg hb]

private theorem adjTrans_apply_oob {n i : Nat} (hi : ¬ (i + 1 < n)) (x : Fin n) :
    (adjTrans n i).toFun x = x := by
  dsimp only [adjTrans]
  have ha : ¬ (x.val = i ∧ i + 1 < n) := fun h => hi h.2
  have hb : ¬ (x.val = i + 1 ∧ i + 1 < n) := fun h => hi h.2
  rw [dif_neg ha, dif_neg hb]

private theorem adjTrans_sq (n i : Nat) :
    Perm.comp (adjTrans n i) (adjTrans n i) = Perm.id n := by
  apply perm_ext
  intro x
  exact (adjTrans n i).left_inv x

private theorem adjTrans_far (n i j : Nat) (hfar : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Perm.comp (adjTrans n i) (adjTrans n j) = Perm.comp (adjTrans n j) (adjTrans n i) := by
  apply perm_ext
  intro x
  dsimp only [Perm.comp]
  by_cases hi : i + 1 < n
  · by_cases hj : j + 1 < n
    · by_cases hxi : x.val = i
      · rw [adjTrans_apply_other x (by omega) (by omega), adjTrans_apply_i hi x hxi,
            adjTrans_apply_other ⟨i + 1, hi⟩ (by dsimp only; omega) (by dsimp only; omega)]
      · by_cases hxi1 : x.val = i + 1
        · rw [adjTrans_apply_other x (by omega) (by omega), adjTrans_apply_succ hi x hxi1,
              adjTrans_apply_other ⟨i, Nat.lt_of_succ_lt hi⟩ (by dsimp only; omega) (by dsimp only; omega)]
        · by_cases hxj : x.val = j
          · rw [adjTrans_apply_i hj x hxj,
                adjTrans_apply_other ⟨j + 1, hj⟩ (by dsimp only; omega) (by dsimp only; omega),
                adjTrans_apply_other x hxi hxi1, adjTrans_apply_i hj x hxj]
          · by_cases hxj1 : x.val = j + 1
            · rw [adjTrans_apply_succ hj x hxj1,
                  adjTrans_apply_other ⟨j, Nat.lt_of_succ_lt hj⟩ (by dsimp only; omega) (by dsimp only; omega),
                  adjTrans_apply_other x hxi hxi1, adjTrans_apply_succ hj x hxj1]
            · rw [adjTrans_apply_other x hxj hxj1, adjTrans_apply_other x hxi hxi1,
                  adjTrans_apply_other x hxj hxj1]
    · rw [adjTrans_apply_oob hj, adjTrans_apply_oob hj]
  · rw [adjTrans_apply_oob hi, adjTrans_apply_oob hi]

private theorem adjTrans_braid (n i : Nat) (hi2 : i + 2 < n) :
    Perm.comp (Perm.comp (adjTrans n i) (adjTrans n (i + 1))) (adjTrans n i) =
      Perm.comp (Perm.comp (adjTrans n (i + 1)) (adjTrans n i)) (adjTrans n (i + 1)) := by
  apply perm_ext
  intro x
  dsimp only [Perm.comp]
  have hi1 : i + 1 < n := by omega
  by_cases hx0 : x.val = i
  · rw [adjTrans_apply_i hi1 x hx0,
        adjTrans_apply_i hi2 ⟨i + 1, hi1⟩ rfl,
        adjTrans_apply_other ⟨i + 2, hi2⟩ (by dsimp only; omega) (by dsimp only; omega),
        adjTrans_apply_other x (by omega) (by omega),
        adjTrans_apply_i hi1 x hx0,
        adjTrans_apply_i hi2 ⟨i + 1, hi1⟩ rfl]
  · by_cases hx1 : x.val = i + 1
    · rw [adjTrans_apply_succ hi1 x hx1,
          adjTrans_apply_other ⟨i, Nat.lt_of_succ_lt hi1⟩ (by dsimp only; omega) (by dsimp only; omega),
          adjTrans_apply_i hi1 ⟨i, Nat.lt_of_succ_lt hi1⟩ rfl,
          adjTrans_apply_i hi2 x hx1,
          adjTrans_apply_other ⟨i + 2, hi2⟩ (by dsimp only; omega) (by dsimp only; omega),
          adjTrans_apply_succ hi2 ⟨i + 2, hi2⟩ rfl]
    · by_cases hx2 : x.val = i + 2
      · rw [adjTrans_apply_other x hx0 hx1,
            adjTrans_apply_succ hi2 x hx2,
            adjTrans_apply_succ hi1 ⟨i + 1, hi1⟩ rfl,
            adjTrans_apply_other ⟨i, Nat.lt_of_succ_lt hi1⟩ (by dsimp only; omega) (by dsimp only; omega)]
      · rw [adjTrans_apply_other x hx0 hx1,
            adjTrans_apply_other x hx1 hx2,
            adjTrans_apply_other x hx0 hx1,
            adjTrans_apply_other x hx1 hx2]

/-! ## Part 3: 2-braid rewrite soundness and Zamolodchikov permutohedron paths -/

private theorem evalWord_append (n : Nat) (u v : List Nat) :
    evalWord n (u ++ v) = Perm.comp (evalWord n v) (evalWord n u) := by
  induction u with
  | nil =>
    apply perm_ext
    intro x
    rfl
  | cons a u ih =>
    simp only [List.cons_append, evalWord, ih]
    apply perm_ext
    intro x
    rfl

private theorem evalWord_step (n : Nat) {w₁ w₂ : List Nat} (h : Braid2Step n w₁ w₂) :
    evalWord n w₁ = evalWord n w₂ := by
  cases h with
  | r3 u v i hi =>
    rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
    have h3 : evalWord n [i, i + 1, i] = evalWord n [i + 1, i, i + 1] := by
      dsimp only [evalWord]
      have hmid := adjTrans_braid n i hi
      apply perm_ext
      intro x
      have hx := congrArg (fun p => p.toFun x) hmid
      dsimp only [Perm.comp, Perm.id] at hx ⊢
      exact hx
    rw [h3]
  | far u v i j hfar =>
    rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
    have h2 : evalWord n [i, j] = evalWord n [j, i] := by
      dsimp only [evalWord]
      have hmid := adjTrans_far n i j hfar
      apply perm_ext
      intro x
      have hx := congrArg (fun p => p.toFun x) hmid
      dsimp only [Perm.comp, Perm.id] at hx ⊢
      exact hx.symm
    rw [h2]

private theorem evalWord_path (n : Nat) {w₁ w₂ : List Nat} (h : Braid2Path n w₁ w₂) :
    evalWord n w₁ = evalWord n w₂ := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => rw [evalWord_step n hs, ih]

private theorem zamolodchikov_permutohedron_paths :
    ∃ wA wB : List Nat, wA ≠ wB ∧
      Braid2Step 4 [0, 1, 0, 2, 1, 0] wA ∧ Braid2Path 4 wA [2, 1, 2, 0, 1, 2] ∧
      Braid2Step 4 [0, 1, 0, 2, 1, 0] wB ∧ Braid2Path 4 wB [2, 1, 2, 0, 1, 2] := by
  refine ⟨[1, 0, 1, 2, 1, 0], [0, 1, 2, 0, 1, 0], by decide, ?_, ?_, ?_, ?_⟩
  · exact Braid2Step.r3 [] [2, 1, 0] 0 (by decide)
  · exact Braid2Path.step (Braid2Step.r3 [1, 0] [0] 1 (by decide))
      (Braid2Path.step (Braid2Step.far [1] [1, 2, 0] 0 2 (Or.inl (by decide)))
        (Braid2Path.step (Braid2Step.far [1, 2, 0, 1] [] 2 0 (Or.inr (by decide)))
          (Braid2Path.step (Braid2Step.r3 [1, 2] [2] 0 (by decide))
            (Braid2Path.step (Braid2Step.r3 [] [0, 1, 2] 1 (by decide))
              (Braid2Path.refl _)))))
  · exact Braid2Step.far [0, 1] [1, 0] 0 2 (Or.inl (by decide))
  · exact Braid2Path.step (Braid2Step.r3 [0, 1, 2] [] 0 (by decide))
      (Braid2Path.step (Braid2Step.r3 [0] [0, 1] 1 (by decide))
        (Braid2Path.step (Braid2Step.far [] [1, 2, 0, 1] 0 2 (Or.inl (by decide)))
          (Braid2Path.step (Braid2Step.far [2, 0, 1] [1] 2 0 (Or.inr (by decide)))
            (Braid2Path.step (Braid2Step.r3 [2] [2, 1] 0 (by decide))
              (Braid2Path.step (Braid2Step.r3 [2, 1, 0] [] 1 (by decide))
                (Braid2Path.step (Braid2Step.far [2, 1] [1, 2] 0 2 (Or.inl (by decide)))
                  (Braid2Path.refl _)))))))

/-! ## Part 4: Algebraic solutions to the Zamolodchikov tetrahedron equation on `ℤ` -/

private def heisT (p : Int × Int × Int) : Int × Int × Int :=
  (p.1, p.2.1 + p.1 * p.2.2, p.2.2)

private def heisTinv (p : Int × Int × Int) : Int × Int × Int :=
  (p.1, p.2.1 - p.1 * p.2.2, p.2.2)

private theorem heisT_zte : SatisfiesZTE heisT := by
  rintro ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩
  dsimp only [apply123, apply145, apply246, apply356, heisT]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))))
  dsimp only
  rw [Int.mul_add, Int.add_mul, Int.mul_assoc]
  omega

private def hietT (p : Int × Int × Int) : Int × Int × Int :=
  (p.1 + p.2.1 - p.2.2, p.2.2, p.2.1)

private theorem hietT_zte : SatisfiesZTE hietT := by
  rintro ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩
  dsimp only [apply123, apply145, apply246, apply356, hietT]
  exact Prod.ext (by dsimp only; omega) rfl

/-! ## Assembly of `OMA.solution` -/

theorem main_proved :
    (∀ M : CrossedModule,
      (∀ f₁ f₂ g₁ g₂ : TwoMor M, f₁.tgt = f₂.src → g₁.tgt = g₂.src →
        (TwoMor.hcomp f₁ g₁).tgt = (TwoMor.hcomp f₂ g₂).src ∧
        TwoMor.hcomp (TwoMor.vcomp f₂ f₁) (TwoMor.vcomp g₂ g₁) =
          TwoMor.vcomp (TwoMor.hcomp f₂ g₂) (TwoMor.hcomp f₁ g₁)) ∧
      (∀ h₁ h₂ : M.H.carrier, M.bd.toFun h₁ = M.G.one →
        M.H.mul h₁ h₂ = M.H.mul h₂ h₁) ∧
      (∀ g : M.G.carrier, ∀ h : M.H.carrier,
        ∃ h' : M.H.carrier,
          M.bd.toFun h' = M.G.mul (M.G.mul g (M.bd.toFun h)) (M.G.inv g))) ∧
    ((∀ G : Grp, ∃ M : CrossedModule, M.H = G) ∧
      (∀ n : Nat, ∃ inv : Perm n → Perm n,
        (∀ p q r : Perm n, Perm.comp (Perm.comp p q) r = Perm.comp p (Perm.comp q r)) ∧
        (∀ p : Perm n, Perm.comp (Perm.id n) p = p) ∧
        (∀ p : Perm n, Perm.comp (inv p) p = Perm.id n)) ∧
      (∀ n i : Nat, Perm.comp (adjTrans n i) (adjTrans n i) = Perm.id n) ∧
      (∀ n i j : Nat, i + 2 ≤ j ∨ j + 2 ≤ i →
        Perm.comp (adjTrans n i) (adjTrans n j) = Perm.comp (adjTrans n j) (adjTrans n i)) ∧
      (∀ n i : Nat, i + 2 < n →
        Perm.comp (Perm.comp (adjTrans n i) (adjTrans n (i + 1))) (adjTrans n i) =
          Perm.comp (Perm.comp (adjTrans n (i + 1)) (adjTrans n i)) (adjTrans n (i + 1)))) ∧
    ((∀ n : Nat, ∀ w₁ w₂ : List Nat, Braid2Path n w₁ w₂ → evalWord n w₁ = evalWord n w₂) ∧
      (∃ wA wB : List Nat, wA ≠ wB ∧
        Braid2Step 4 [0, 1, 0, 2, 1, 0] wA ∧ Braid2Path 4 wA [2, 1, 2, 0, 1, 2] ∧
        Braid2Step 4 [0, 1, 0, 2, 1, 0] wB ∧ Braid2Path 4 wB [2, 1, 2, 0, 1, 2])) ∧
    ((∃ T Tinv : Int × Int × Int → Int × Int × Int,
        SatisfiesZTE T ∧
        (∀ p, Tinv (T p) = p) ∧ (∀ p, T (Tinv p) = p) ∧
        (∃ p, T p ≠ p) ∧ (∃ p, T (T p) ≠ p)) ∧
      (∃ T : Int × Int × Int → Int × Int × Int,
        SatisfiesZTE T ∧ (∀ p, T (T p) = p) ∧ (∃ p, T p ≠ p))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    exact ⟨crossedModule_interchange M, crossedModule_ker_central M,
      fun g h => ⟨M.act g h, M.equivariant g h⟩⟩
  · refine ⟨fun G => ⟨autCrossedModule G, rfl⟩, ?_, adjTrans_sq, adjTrans_far, adjTrans_braid⟩
    intro n
    exact ⟨Perm.inv,
      fun _ _ _ => perm_ext (fun _ => rfl),
      fun _ => perm_ext (fun _ => rfl),
      fun p => perm_ext (fun x => p.left_inv x)⟩
  · exact ⟨fun n _ _ h => evalWord_path n h, zamolodchikov_permutohedron_paths⟩
  · refine ⟨⟨heisT, heisTinv, heisT_zte, ?_, ?_, ?_, ?_⟩, ⟨hietT, hietT_zte, ?_, ?_⟩⟩
    · rintro ⟨a, b, c⟩
      dsimp only [heisT, heisTinv]
      refine Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    · rintro ⟨a, b, c⟩
      dsimp only [heisT, heisTinv]
      refine Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    · exact ⟨(1, 0, 1), by decide⟩
    · exact ⟨(1, 0, 1), by decide⟩
    · rintro ⟨a, b, c⟩
      dsimp only [hietT]
      refine Prod.ext (by dsimp only; omega) (Prod.ext rfl rfl)
    · exact ⟨(0, 1, 0), by decide⟩

end OMA.S_mo_395093.Proof

theorem OMA.solution : type_of% @OMA.S_mo_395093.main :=
  OMA.S_mo_395093.Proof.main_proved
