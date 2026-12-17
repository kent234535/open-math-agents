import OMAStatements.S_mo_38993

namespace OMA.S_mo_38993

/-! ### Section 1: Algebraic Helpers, Finite Hom-Sums & Transports -/

private theorem mod_add_zero {R : CRing} (M : DGMod R) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_neg_add {R : CRing} (M : DGMod R) (x : M.Carrier) : M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem mod_add_left_cancel {R : CRing} (M : DGMod R) {a b c : M.Carrier}
    (h : M.add a b = M.add a c) : b = c := by
  calc
    b = M.add M.zero b := (M.zero_add b).symm
    _ = M.add (M.add (M.neg a) a) b := by rw [mod_neg_add]
    _ = M.add (M.neg a) (M.add a b) := M.add_assoc _ _ _
    _ = M.add (M.neg a) (M.add a c) := by rw [h]
    _ = M.add (M.add (M.neg a) a) c := (M.add_assoc _ _ _).symm
    _ = M.add M.zero c := by rw [mod_neg_add]
    _ = c := M.zero_add c

private theorem mod_add_four {R : CRing} (M : DGMod R) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private theorem mod_d_zero {R : CRing} (M : DGMod R) : M.d M.zero = M.zero := by
  apply mod_add_left_cancel M (a := M.d M.zero)
  rw [← M.d_add, M.zero_add, mod_add_zero]

private theorem mod_eps_zero {R : CRing} (M : DGMod R) : M.eps M.zero = M.zero := by
  apply mod_add_left_cancel M (a := M.eps M.zero)
  rw [← M.eps_add, M.zero_add, mod_add_zero]

private theorem mod_smul_zero {R : CRing} (M : DGMod R) (a : R.Carrier) : M.smul a M.zero = M.zero := by
  apply mod_add_left_cancel M (a := M.smul a M.zero)
  rw [← M.smul_add, M.zero_add, mod_add_zero]

private theorem dg_comp_zero_left {R : CRing} (D : DGCat R) {X Y Z : D.Obj}
    (f : (D.Hom X Y).Carrier) : D.comp (D.Hom Y Z).zero f = (D.Hom X Z).zero := by
  apply mod_add_left_cancel (D.Hom X Z) (a := D.comp (D.Hom Y Z).zero f)
  rw [← D.comp_add_left, (D.Hom Y Z).zero_add, mod_add_zero]

private theorem dg_comp_zero_right {R : CRing} (D : DGCat R) {X Y Z : D.Obj}
    (g : (D.Hom Y Z).Carrier) : D.comp g (D.Hom X Y).zero = (D.Hom X Z).zero := by
  apply mod_add_left_cancel (D.Hom X Z) (a := D.comp g (D.Hom X Y).zero)
  rw [← D.comp_add_right, (D.Hom X Y).zero_add, mod_add_zero]

private theorem dg_functor_zero {R : CRing} {D1 D2 : DGCat R} (F : DGFunctor D1 D2)
    {X Y : D1.Obj} : F.map (D1.Hom X Y).zero = (D2.Hom (F.obj X) (F.obj Y)).zero := by
  apply mod_add_left_cancel (D2.Hom (F.obj X) (F.obj Y)) (a := F.map (D1.Hom X Y).zero)
  rw [← F.map_add, (D1.Hom X Y).zero_add, mod_add_zero]

private def decHomEq (C : LocFinCat) {X Y : C.Obj} (u v : C.Hom X Y) : Decidable (u = v) :=
  if h : C.toFin u = C.toFin v then
    isTrue (by rw [← C.ofFin_toFin u, ← C.ofFin_toFin v, h])
  else
    isFalse (fun heq => h (congrArg C.toFin heq))

private def finSumM {R : CRing} (M : DGMod R) : ∀ {n : Nat}, (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | _ + 1, f => M.add (finSumM M (fun i => f i.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

private theorem finSumM_zero {R : CRing} (M : DGMod R) :
    ∀ {n : Nat}, finSumM M (fun _ : Fin n => M.zero) = M.zero
  | 0 => rfl
  | _ + 1 => by
    show M.add (finSumM M (fun _ => M.zero)) M.zero = M.zero
    rw [finSumM_zero M, M.zero_add]

private theorem finSumM_congr {R : CRing} (M : DGMod R) :
    ∀ {n : Nat} {f g : Fin n → M.Carrier}, (∀ i, f i = g i) → finSumM M f = finSumM M g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    show M.add (finSumM M (fun i => f i.castSucc)) (f _) = M.add (finSumM M (fun i => g i.castSucc)) (g _)
    rw [finSumM_congr M (fun i => h i.castSucc), h]

private theorem finSumM_add {R : CRing} (M : DGMod R) :
    ∀ {n : Nat} (f g : Fin n → M.Carrier),
      finSumM M (fun i => M.add (f i) (g i)) = M.add (finSumM M f) (finSumM M g)
  | 0, _, _ => (M.zero_add M.zero).symm
  | _ + 1, f, g => by
    show M.add (finSumM M (fun i => M.add (f i.castSucc) (g i.castSucc))) (M.add (f _) (g _)) =
      M.add (M.add (finSumM M (fun i => f i.castSucc)) (f _))
            (M.add (finSumM M (fun i => g i.castSucc)) (g _))
    rw [finSumM_add M, mod_add_four]

private theorem finSumM_smul {R : CRing} (M : DGMod R) (a : R.Carrier) :
    ∀ {n : Nat} (f : Fin n → M.Carrier),
      finSumM M (fun i => M.smul a (f i)) = M.smul a (finSumM M f)
  | 0, _ => (mod_smul_zero M a).symm
  | _ + 1, f => by
    show M.add (finSumM M (fun i => M.smul a (f i.castSucc))) (M.smul a (f _)) =
      M.smul a (M.add (finSumM M (fun i => f i.castSucc)) (f _))
    rw [finSumM_smul M a, M.smul_add]

private theorem finSumM_d {R : CRing} (M : DGMod R) :
    ∀ {n : Nat} (f : Fin n → M.Carrier),
      M.d (finSumM M f) = finSumM M (fun i => M.d (f i))
  | 0, _ => mod_d_zero M
  | _ + 1, f => by
    show M.d (M.add (finSumM M (fun i => f i.castSucc)) (f _)) =
      M.add (finSumM M (fun i => M.d (f i.castSucc))) (M.d (f _))
    rw [M.d_add, finSumM_d M]

private theorem finSumM_eps {R : CRing} (M : DGMod R) :
    ∀ {n : Nat} (f : Fin n → M.Carrier),
      M.eps (finSumM M f) = finSumM M (fun i => M.eps (f i))
  | 0, _ => mod_eps_zero M
  | _ + 1, f => by
    show M.eps (M.add (finSumM M (fun i => f i.castSucc)) (f _)) =
      M.add (finSumM M (fun i => M.eps (f i.castSucc))) (M.eps (f _))
    rw [M.eps_add, finSumM_eps M]

private theorem finSumM_swap {R : CRing} (M : DGMod R) :
    ∀ {m n : Nat} (f : Fin m → Fin n → M.Carrier),
      finSumM M (fun i => finSumM M (fun j => f i j)) =
      finSumM M (fun j => finSumM M (fun i => f i j))
  | 0, n, _ => by
    show M.zero = finSumM M (fun _ : Fin n => M.zero)
    exact (finSumM_zero M).symm
  | _ + 1, _, f => by
    show M.add (finSumM M (fun i => finSumM M (fun j => f i.castSucc j))) (finSumM M (fun j => f _ j)) =
      finSumM M (fun j => M.add (finSumM M (fun i => f i.castSucc j)) (f _ j))
    rw [finSumM_swap M (fun i j => f i.castSucc j), ← finSumM_add M]

private theorem finSumM_single {R : CRing} (M : DGMod R) :
    ∀ {n : Nat} (i : Fin n) (f : Fin n → M.Carrier),
      (∀ j, j ≠ i → f j = M.zero) → finSumM M f = f i
  | 0, i, _, _ => Fin.elim0 i
  | n + 1, i, f, h => by
    show M.add (finSumM M (fun j : Fin n => f j.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩) = f i
    by_cases hi : i.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      rw [h ⟨n, Nat.lt_succ_self n⟩ hne, mod_add_zero]
      have hsub := finSumM_single M ⟨i.val, hi⟩ (fun j : Fin n => f j.castSucc) (by
        intro j hj
        apply h j.castSucc
        intro heq
        apply hj
        have hv := congrArg Fin.val heq
        exact Fin.ext hv)
      have heq : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [hsub, heq]
    · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (by show i.val = n; have := i.isLt; omega)
      have hinit : finSumM M (fun j : Fin n => f j.castSucc) = M.zero := by
        rw [finSumM_congr M (g := fun _ => M.zero), finSumM_zero]
        intro j
        apply h j.castSucc
        intro heq
        have hv := congrArg Fin.val heq
        have hjlt : j.val < n := j.isLt
        simp at hv
        omega
      rw [hinit, M.zero_add, hi_eq]

private theorem finSumM_comp_left {R : CRing} (D : DGCat R) {X Y Z : D.Obj}
    (g : (D.Hom Y Z).Carrier) :
    ∀ {n : Nat} (f : Fin n → (D.Hom X Y).Carrier),
      D.comp g (finSumM (D.Hom X Y) f) = finSumM (D.Hom X Z) (fun i => D.comp g (f i))
  | 0, _ => dg_comp_zero_right D g
  | _ + 1, f => by
    show D.comp g ((D.Hom X Y).add (finSumM (D.Hom X Y) (fun i => f i.castSucc)) (f _)) =
      (D.Hom X Z).add (finSumM (D.Hom X Z) (fun i => D.comp g (f i.castSucc))) (D.comp g (f _))
    rw [D.comp_add_right, finSumM_comp_left D g]

private theorem finSumM_comp_right {R : CRing} (D : DGCat R) {X Y Z : D.Obj}
    (f : (D.Hom X Y).Carrier) :
    ∀ {n : Nat} (g : Fin n → (D.Hom Y Z).Carrier),
      D.comp (finSumM (D.Hom Y Z) g) f = finSumM (D.Hom X Z) (fun i => D.comp (g i) f)
  | 0, _ => dg_comp_zero_left D f
  | _ + 1, g => by
    show D.comp ((D.Hom Y Z).add (finSumM (D.Hom Y Z) (fun i => g i.castSucc)) (g _)) f =
      (D.Hom X Z).add (finSumM (D.Hom X Z) (fun i => D.comp (g i.castSucc) f)) (D.comp (g _) f)
    rw [D.comp_add_left, finSumM_comp_right D f]

private theorem finSumM_functor {R : CRing} {D1 D2 : DGCat R} (F : DGFunctor D1 D2)
    {X Y : D1.Obj} :
    ∀ {n : Nat} (f : Fin n → (D1.Hom X Y).Carrier),
      F.map (finSumM (D1.Hom X Y) f) = finSumM (D2.Hom (F.obj X) (F.obj Y)) (fun i => F.map (f i))
  | 0, _ => dg_functor_zero F
  | _ + 1, f => by
    show F.map ((D1.Hom X Y).add (finSumM (D1.Hom X Y) (fun i => f i.castSucc)) (f _)) =
      (D2.Hom (F.obj X) (F.obj Y)).add (finSumM (D2.Hom (F.obj X) (F.obj Y)) (fun i => F.map (f i.castSucc))) (F.map (f _))
    rw [F.map_add, finSumM_functor F]

private def homSum {R : CRing} (C : LocFinCat) {X Y : C.Obj} (M : DGMod R)
    (f : C.Hom X Y → M.Carrier) : M.Carrier :=
  finSumM M (fun i => f (C.ofFin i))

private theorem homSum_zero {R : CRing} (C : LocFinCat) {X Y : C.Obj} (M : DGMod R) :
    homSum C (X := X) (Y := Y) M (fun _ => M.zero) = M.zero :=
  finSumM_zero M

private theorem homSum_congr {R : CRing} (C : LocFinCat) {X Y : C.Obj} (M : DGMod R)
    {f g : C.Hom X Y → M.Carrier} (h : ∀ u, f u = g u) :
    homSum C M f = homSum C M g :=
  finSumM_congr M (fun i => h (C.ofFin i))

private theorem homSum_add {R : CRing} (C : LocFinCat) {X Y : C.Obj} (M : DGMod R)
    (f g : C.Hom X Y → M.Carrier) :
    homSum C M (fun u => M.add (f u) (g u)) = M.add (homSum C M f) (homSum C M g) :=
  finSumM_add M _ _

private theorem homSum_smul {R : CRing} (C : LocFinCat) {X Y : C.Obj} (M : DGMod R)
    (a : R.Carrier) (f : C.Hom X Y → M.Carrier) :
    homSum C M (fun u => M.smul a (f u)) = M.smul a (homSum C M f) :=
  finSumM_smul M a _

private theorem homSum_d {R : CRing} (C : LocFinCat) {X Y : C.Obj} (M : DGMod R)
    (f : C.Hom X Y → M.Carrier) :
    M.d (homSum C M f) = homSum C M (fun u => M.d (f u)) :=
  finSumM_d M _

private theorem homSum_eps {R : CRing} (C : LocFinCat) {X Y : C.Obj} (M : DGMod R)
    (f : C.Hom X Y → M.Carrier) :
    M.eps (homSum C M f) = homSum C M (fun u => M.eps (f u)) :=
  finSumM_eps M _

private theorem homSum_swap {R : CRing} (C : LocFinCat) {X1 Y1 X2 Y2 : C.Obj} (M : DGMod R)
    (f : C.Hom X1 Y1 → C.Hom X2 Y2 → M.Carrier) :
    homSum C M (fun u => homSum C M (fun v => f u v)) =
    homSum C M (fun v => homSum C M (fun u => f u v)) :=
  finSumM_swap M _

private theorem homSum_single {R : CRing} (C : LocFinCat) {X Y : C.Obj} (M : DGMod R)
    (u0 : C.Hom X Y) (f : C.Hom X Y → M.Carrier) (h : ∀ u, u ≠ u0 → f u = M.zero) :
    homSum C M f = f u0 := by
  unfold homSum
  rw [finSumM_single M (C.toFin u0) (fun i => f (C.ofFin i))]
  · rw [C.ofFin_toFin]
  · intro j hj
    apply h (C.ofFin j)
    intro heq
    apply hj
    rw [← C.toFin_ofFin j, heq]

private theorem homSum_comp_left {R : CRing} (C : LocFinCat) {X Y : C.Obj}
    (D : DGCat R) {A B E : D.Obj} (g : (D.Hom B E).Carrier)
    (f : C.Hom X Y → (D.Hom A B).Carrier) :
    D.comp g (homSum C (D.Hom A B) f) = homSum C (D.Hom A E) (fun u => D.comp g (f u)) :=
  finSumM_comp_left D g _

private theorem homSum_comp_right {R : CRing} (C : LocFinCat) {X Y : C.Obj}
    (D : DGCat R) {A B E : D.Obj} (f : (D.Hom A B).Carrier)
    (g : C.Hom X Y → (D.Hom B E).Carrier) :
    D.comp (homSum C (D.Hom B E) g) f = homSum C (D.Hom A E) (fun u => D.comp (g u) f) :=
  finSumM_comp_right D f _

private theorem homSum_functor {R : CRing} (C : LocFinCat) {X Y : C.Obj}
    {D1 D2 : DGCat R} (F : DGFunctor D1 D2) {A B : D1.Obj}
    (f : C.Hom X Y → (D1.Hom A B).Carrier) :
    F.map (homSum C (D1.Hom A B) f) = homSum C (D2.Hom (F.obj A) (F.obj B)) (fun u => F.map (f u)) :=
  finSumM_functor F _

private theorem transportDom_zero {R : CRing} {D : DGCat R} {X X' Y : D.Obj}
    (h : X = X') : transportDom h (D.Hom X Y).zero = (D.Hom X' Y).zero := by
  cases h; rfl

private theorem transportDom_add {R : CRing} {D : DGCat R} {X X' Y : D.Obj}
    (h : X = X') (f g : (D.Hom X Y).Carrier) :
    transportDom h ((D.Hom X Y).add f g) = (D.Hom X' Y).add (transportDom h f) (transportDom h g) := by
  cases h; rfl

private theorem transportDom_smul {R : CRing} {D : DGCat R} {X X' Y : D.Obj}
    (h : X = X') (a : R.Carrier) (f : (D.Hom X Y).Carrier) :
    transportDom h ((D.Hom X Y).smul a f) = (D.Hom X' Y).smul a (transportDom h f) := by
  cases h; rfl

private theorem transportDom_d {R : CRing} {D : DGCat R} {X X' Y : D.Obj}
    (h : X = X') (f : (D.Hom X Y).Carrier) :
    (D.Hom X' Y).d (transportDom h f) = transportDom h ((D.Hom X Y).d f) := by
  cases h; rfl

private theorem transportDom_eps {R : CRing} {D : DGCat R} {X X' Y : D.Obj}
    (h : X = X') (f : (D.Hom X Y).Carrier) :
    (D.Hom X' Y).eps (transportDom h f) = transportDom h ((D.Hom X Y).eps f) := by
  cases h; rfl

private theorem transportDom_comp_left {R : CRing} {D : DGCat R} {X X' Y Z : D.Obj}
    (h : X = X') (g : (D.Hom Y Z).Carrier) (f : (D.Hom X Y).Carrier) :
    D.comp g (transportDom h f) = transportDom h (D.comp g f) := by
  cases h; rfl

private theorem transportDom_functor {R : CRing} {D1 D2 : DGCat R} (F : DGFunctor D1 D2)
    {X X' Y : D1.Obj} (h : X = X') (f : (D1.Hom X Y).Carrier) :
    F.map (transportDom h f) = transportDom (congrArg F.obj h) (F.map f) := by
  cases h; rfl

private theorem transportDom_trans {R : CRing} {D : DGCat R} {X X' X'' Y : D.Obj}
    (h1 : X = X') (h2 : X' = X'') (f : (D.Hom X Y).Carrier) :
    transportDom h2 (transportDom h1 f) = transportDom (h1.trans h2) f := by
  cases h1; cases h2; rfl

/-! ### Section 2: Part 1 — DG-Grothendieck Construction & Lax 2-Colimit Bijection -/

private abbrev grothHom {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    (p q : Σ c : C.Obj, (F.obj c).Obj) : DGMod R where
  Carrier := ∀ u : C.Hom p.1 q.1, ((F.obj q.1).Hom ((F.map u).obj p.2) q.2).Carrier
  zero := fun u => ((F.obj q.1).Hom ((F.map u).obj p.2) q.2).zero
  add := fun α β u => ((F.obj q.1).Hom ((F.map u).obj p.2) q.2).add (α u) (β u)
  neg := fun α u => ((F.obj q.1).Hom ((F.map u).obj p.2) q.2).neg (α u)
  smul := fun a α u => ((F.obj q.1).Hom ((F.map u).obj p.2) q.2).smul a (α u)
  d := fun α u => ((F.obj q.1).Hom ((F.map u).obj p.2) q.2).d (α u)
  eps := fun α u => ((F.obj q.1).Hom ((F.map u).obj p.2) q.2).eps (α u)
  add_assoc := fun _ _ _ => funext fun _ => ((F.obj q.1).Hom _ _).add_assoc _ _ _
  zero_add := fun _ => funext fun _ => ((F.obj q.1).Hom _ _).zero_add _
  add_neg := fun _ => funext fun _ => ((F.obj q.1).Hom _ _).add_neg _
  add_comm := fun _ _ => funext fun _ => ((F.obj q.1).Hom _ _).add_comm _ _
  one_smul := fun _ => funext fun _ => ((F.obj q.1).Hom _ _).one_smul _
  mul_smul := fun _ _ _ => funext fun _ => ((F.obj q.1).Hom _ _).mul_smul _ _ _
  smul_add := fun _ _ _ => funext fun _ => ((F.obj q.1).Hom _ _).smul_add _ _ _
  add_smul := fun _ _ _ => funext fun _ => ((F.obj q.1).Hom _ _).add_smul _ _ _
  d_add := fun _ _ => funext fun _ => ((F.obj q.1).Hom _ _).d_add _ _
  d_smul := fun _ _ => funext fun _ => ((F.obj q.1).Hom _ _).d_smul _ _
  d_d := fun _ => funext fun _ => ((F.obj q.1).Hom _ _).d_d _
  eps_add := fun _ _ => funext fun _ => ((F.obj q.1).Hom _ _).eps_add _ _
  eps_smul := fun _ _ => funext fun _ => ((F.obj q.1).Hom _ _).eps_smul _ _
  eps_eps := fun _ => funext fun _ => ((F.obj q.1).Hom _ _).eps_eps _
  eps_d := fun _ => funext fun _ => ((F.obj q.1).Hom _ _).eps_d _

private def grothSingle {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q : Σ c : C.Obj, (F.obj c).Obj} (u0 : C.Hom p.1 q.1)
    (f : ((F.obj q.1).Hom ((F.map u0).obj p.2) q.2).Carrier) :
    (grothHom F p q).Carrier :=
  fun u =>
    match decHomEq C u0 u with
    | isTrue h => Eq.rec (motive := fun v _ => ((F.obj q.1).Hom ((F.map v).obj p.2) q.2).Carrier) f h
    | isFalse _ => ((F.obj q.1).Hom ((F.map u).obj p.2) q.2).zero

private theorem grothSingle_self {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q : Σ c : C.Obj, (F.obj c).Obj} (u0 : C.Hom p.1 q.1)
    (f : ((F.obj q.1).Hom ((F.map u0).obj p.2) q.2).Carrier) :
    grothSingle F u0 f u0 = f := by
  unfold grothSingle
  cases h : decHomEq C u0 u0 with
  | isTrue heq => rfl
  | isFalse hne => exact absurd rfl hne

private theorem grothSingle_ne {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q : Σ c : C.Obj, (F.obj c).Obj} {u0 u : C.Hom p.1 q.1} (hne : u0 ≠ u)
    (f : ((F.obj q.1).Hom ((F.map u0).obj p.2) q.2).Carrier) :
    grothSingle F u0 f u = ((F.obj q.1).Hom ((F.map u).obj p.2) q.2).zero := by
  unfold grothSingle
  cases h : decHomEq C u0 u with
  | isTrue heq => exact absurd heq hne
  | isFalse _ => rfl

private def grothId {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    (p : Σ c : C.Obj, (F.obj c).Obj) : (grothHom F p p).Carrier :=
  grothSingle F (C.id p.1)
    (transportDom (congrArg (fun G => G.obj p.2) (F.map_id p.1).symm) ((F.obj p.1).id p.2))

private def grothCompTerm {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q r : Σ c : C.Obj, (F.obj c).Obj}
    (β : (grothHom F q r).Carrier) (α : (grothHom F p q).Carrier)
    (w : C.Hom p.1 r.1) (v : C.Hom q.1 r.1) (u : C.Hom p.1 q.1) :
    ((F.obj r.1).Hom ((F.map w).obj p.2) r.2).Carrier :=
  match decHomEq C (C.comp v u) w with
  | isTrue h =>
      transportDom
        ((congrArg (fun G => G.obj p.2) (F.map_comp v u).symm).trans
          (congrArg (fun t => (F.map t).obj p.2) h))
        ((F.obj r.1).comp (β v) ((F.map v).map (α u)))
  | isFalse _ => ((F.obj r.1).Hom ((F.map w).obj p.2) r.2).zero

private def grothComp {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q r : Σ c : C.Obj, (F.obj c).Obj}
    (β : (grothHom F q r).Carrier) (α : (grothHom F p q).Carrier) :
    (grothHom F p r).Carrier :=
  fun w => homSum C ((F.obj r.1).Hom ((F.map w).obj p.2) r.2)
    (fun v => homSum C ((F.obj r.1).Hom ((F.map w).obj p.2) r.2)
      (fun u => grothCompTerm F β α w v u))

private theorem grothCompTerm_eq {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q r : Σ c : C.Obj, (F.obj c).Obj}
    (β : (grothHom F q r).Carrier) (α : (grothHom F p q).Carrier)
    {w : C.Hom p.1 r.1} {v : C.Hom q.1 r.1} {u : C.Hom p.1 q.1} (h : C.comp v u = w) :
    grothCompTerm F β α w v u =
      transportDom
        ((congrArg (fun G => G.obj p.2) (F.map_comp v u).symm).trans
          (congrArg (fun t => (F.map t).obj p.2) h))
        ((F.obj r.1).comp (β v) ((F.map v).map (α u))) := by
  unfold grothCompTerm
  cases hd : decHomEq C (C.comp v u) w with
  | isTrue h' => rfl
  | isFalse hne => exact absurd h hne

private theorem grothCompTerm_ne {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q r : Σ c : C.Obj, (F.obj c).Obj}
    (β : (grothHom F q r).Carrier) (α : (grothHom F p q).Carrier)
    {w : C.Hom p.1 r.1} {v : C.Hom q.1 r.1} {u : C.Hom p.1 q.1} (h : C.comp v u ≠ w) :
    grothCompTerm F β α w v u = ((F.obj r.1).Hom ((F.map w).obj p.2) r.2).zero := by
  unfold grothCompTerm
  cases hd : decHomEq C (C.comp v u) w with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

private theorem grothComp_id_left {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q : Σ c : C.Obj, (F.obj c).Obj} (α : (grothHom F p q).Carrier) :
    grothComp F (grothId F q) α = α := by
  funext w
  unfold grothComp
  rw [homSum_single C _ (C.id q.1)]
  · rw [homSum_single C _ w]
    · rw [grothCompTerm_eq F (grothId F q) α (C.id_comp w)]
      unfold grothId
      rw [grothSingle_self]
      have hmap := F.map_id q.1
      have hstep :
          ∀ (G : DGFunctor (F.obj q.1) (F.obj q.1))
            (hG : G = dgFunctorId (F.obj q.1))
            (x0 : (F.obj q.1).Obj)
            (f : ((F.obj q.1).Hom x0 q.2).Carrier),
            transportDom (congrArg (fun H => H.obj x0) hG)
              ((F.obj q.1).comp
                (transportDom (congrArg (fun H => H.obj q.2) hG.symm) ((F.obj q.1).id q.2))
                (G.map f)) = f := by
        intro G hG x0 f
        cases hG
        exact (F.obj q.1).id_comp f
      have hgoal := hstep (F.map (C.id q.1)) hmap ((F.map w).obj p.2) (α w)
      exact hgoal
    · intro u hu
      apply grothCompTerm_ne
      rw [C.id_comp]; exact hu
  · intro v hv
    rw [homSum_congr C _ (g := fun _ => ((F.obj q.1).Hom _ _).zero), homSum_zero]
    intro u
    unfold grothCompTerm grothId
    cases decHomEq C (C.comp v u) w with
    | isFalse _ => rfl
    | isTrue _ =>
      dsimp only
      have h0 : grothSingle F (C.id q.1) (transportDom (congrArg (fun G => G.obj q.2) (F.map_id q.1).symm) ((F.obj q.1).id q.2)) v =
          ((F.obj q.1).Hom ((F.map v).obj q.2) q.2).zero := grothSingle_ne F (Ne.symm hv) _
      exact (congrArg (transportDom _) (by rw [h0]; exact dg_comp_zero_left _ _)).trans (transportDom_zero _)

private theorem grothComp_id_right {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q : Σ c : C.Obj, (F.obj c).Obj} (β : (grothHom F p q).Carrier) :
    grothComp F β (grothId F p) = β := by
  funext w
  unfold grothComp
  rw [homSum_swap]
  rw [homSum_single C _ (C.id p.1)]
  · rw [homSum_single C _ w]
    · rw [grothCompTerm_eq F β (grothId F p) (C.comp_id w)]
      unfold grothId
      rw [grothSingle_self]
      have hstep :
          ∀ (G : DGFunctor (F.obj p.1) (F.obj p.1)) (hG : G = dgFunctorId (F.obj p.1))
            (ht : (F.map w).obj (G.obj p.2) = (F.map w).obj p.2),
            transportDom ht
              ((F.obj q.1).comp (β w)
                ((F.map w).map (transportDom (congrArg (fun H => H.obj p.2) hG.symm) ((F.obj p.1).id p.2)))) =
            β w := by
        intro G hG ht; cases hG; dsimp only [transportDom, dgFunctorId]; rw [(F.map w).map_id, (F.obj q.1).comp_id]
      exact hstep (F.map (C.id p.1)) (F.map_id p.1) _
    · intro v hv
      apply grothCompTerm_ne
      rw [C.comp_id]; exact hv
  · intro u hu
    rw [homSum_congr C _ (g := fun _ => ((F.obj q.1).Hom _ _).zero), homSum_zero]
    intro v
    unfold grothCompTerm grothId
    cases decHomEq C (C.comp v u) w with
    | isFalse _ => rfl
    | isTrue _ =>
      dsimp only
      have h0 : (F.map v).map (grothSingle F (C.id p.1) (transportDom (congrArg (fun G => G.obj p.2) (F.map_id p.1).symm) ((F.obj p.1).id p.2)) u) =
          ((F.obj q.1).Hom ((F.map v).obj ((F.map u).obj p.2)) ((F.map v).obj p.2)).zero := by
        rw [grothSingle_ne F (Ne.symm hu), dg_functor_zero]
      exact (congrArg (transportDom _) (by rw [h0]; exact dg_comp_zero_right _ _)).trans (transportDom_zero _)

private theorem grothComp_assoc {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q r s : Σ c : C.Obj, (F.obj c).Obj}
    (γ : (grothHom F r s).Carrier) (β : (grothHom F q r).Carrier) (α : (grothHom F p q).Carrier) :
    grothComp F (grothComp F γ β) α = grothComp F γ (grothComp F β α) := by
  funext w
  change homSum C _ (fun v23 => homSum C _ (fun v1 => grothCompTerm F (grothComp F γ β) α w v23 v1)) =
    homSum C _ (fun v3 => homSum C _ (fun v12 => grothCompTerm F γ (grothComp F β α) w v3 v12))
  -- Expand LHS to triple sum over (v3, v2, v1) with v3 ∘ v2 ∘ v1 = w
  have hL :
      homSum C _ (fun v23 => homSum C _ (fun v1 => grothCompTerm F (grothComp F γ β) α w v23 v1)) =
      homSum C _ (fun v3 => homSum C _ (fun v2 => homSum C _ (fun v1 =>
        match decHomEq C (C.comp (C.comp v3 v2) v1) w with
        | isTrue h =>
            transportDom
              ((congrArg (fun G => G.obj p.2) ((F.map_comp (C.comp v3 v2) v1).trans
                  (congrArg (fun H => dgFunctorComp H (F.map v1)) (F.map_comp v3 v2))).symm).trans
                (congrArg (fun t => (F.map t).obj p.2) h))
              ((F.obj s.1).comp (γ v3)
                ((F.obj s.1).comp ((F.map v3).map (β v2)) ((F.map v3).map ((F.map v2).map (α v1)))))
        | isFalse _ => ((F.obj s.1).Hom _ _).zero))) := by
    have hstep1 :
        ∀ (v23 : C.Hom q.1 s.1) (v1 : C.Hom p.1 q.1),
          grothCompTerm F (grothComp F γ β) α w v23 v1 =
          homSum C _ (fun v3 => homSum C _ (fun v2 =>
            match decHomEq C (C.comp v23 v1) w with
            | isTrue h1 =>
              match decHomEq C (C.comp v3 v2) v23 with
              | isTrue h2 =>
                transportDom
                  ((congrArg (fun G => G.obj p.2) (F.map_comp v23 v1).symm).trans
                    (congrArg (fun t => (F.map t).obj p.2) h1))
                  ((F.obj s.1).comp
                    (transportDom
                      ((congrArg (fun G => G.obj q.2) (F.map_comp v3 v2).symm).trans
                        (congrArg (fun t => (F.map t).obj q.2) h2))
                      ((F.obj s.1).comp (γ v3) ((F.map v3).map (β v2))))
                    ((F.map v23).map (α v1)))
              | isFalse _ => ((F.obj s.1).Hom _ _).zero
            | isFalse _ => ((F.obj s.1).Hom _ _).zero)) := by
      intro v23 v1
      unfold grothCompTerm grothComp
      cases decHomEq C (C.comp v23 v1) w with
      | isFalse _ =>
        dsimp only
        symm
        rw [homSum_congr C _ (g := fun _ => ((F.obj s.1).Hom _ _).zero), homSum_zero]
        intro v3; exact homSum_zero C _
      | isTrue h1 =>
        dsimp only
        have htr : ∀ {X X' Y : (F.obj s.1).Obj} (heq : X = X')
            {A B : C.Obj} (f : C.Hom A B → ((F.obj s.1).Hom X Y).Carrier),
            transportDom heq (homSum C ((F.obj s.1).Hom X Y) f) =
            homSum C ((F.obj s.1).Hom X' Y) (fun t => transportDom heq (f t)) := by
          intro _ _ _ heq _ _ f; cases heq; rfl
        have h1s :
            transportDom
              ((congrArg (fun G => G.obj p.2) (F.map_comp v23 v1).symm).trans
                (congrArg (fun t => (F.map t).obj p.2) h1))
              ((F.obj s.1).comp
                (homSum C ((F.obj s.1).Hom ((F.map v23).obj q.snd) s.snd) fun v =>
                  homSum C ((F.obj s.1).Hom ((F.map v23).obj q.snd) s.snd) fun u => grothCompTerm F γ β v23 v u)
                ((F.map v23).map (α v1))) =
            homSum C ((F.obj s.1).Hom ((F.map w).obj p.snd) s.snd) fun v3 =>
              transportDom
                ((congrArg (fun G => G.obj p.2) (F.map_comp v23 v1).symm).trans
                  (congrArg (fun t => (F.map t).obj p.2) h1))
                ((F.obj s.1).comp
                  (homSum C ((F.obj s.1).Hom ((F.map v23).obj q.snd) s.snd) fun v2 => grothCompTerm F γ β v23 v3 v2)
                  ((F.map v23).map (α v1))) := by
          exact (congrArg (transportDom _) (by dsimp only [dgFunctorComp]; rw [homSum_comp_right])).trans (htr _ _)
        rw [h1s]
        apply homSum_congr; intro v3
        have h2s :
            transportDom
              ((congrArg (fun G => G.obj p.2) (F.map_comp v23 v1).symm).trans
                (congrArg (fun t => (F.map t).obj p.2) h1))
              ((F.obj s.1).comp
                (homSum C ((F.obj s.1).Hom ((F.map v23).obj q.snd) s.snd) fun v2 => grothCompTerm F γ β v23 v3 v2)
                ((F.map v23).map (α v1))) =
            homSum C ((F.obj s.1).Hom ((F.map w).obj p.snd) s.snd) fun v2 =>
              transportDom
                ((congrArg (fun G => G.obj p.2) (F.map_comp v23 v1).symm).trans
                  (congrArg (fun t => (F.map t).obj p.2) h1))
                ((F.obj s.1).comp (grothCompTerm F γ β v23 v3 v2) ((F.map v23).map (α v1))) := by
          exact (congrArg (transportDom _) (by dsimp only [dgFunctorComp]; rw [homSum_comp_right])).trans (htr _ _)
        rw [h2s]
        apply homSum_congr; intro v2
        unfold grothCompTerm
        cases decHomEq C (C.comp v3 v2) v23 with
        | isTrue h2 => rfl
        | isFalse _ =>
          dsimp only
          exact (congrArg (transportDom _) (by dsimp only [dgFunctorComp]; rw [dg_comp_zero_left])).trans (transportDom_zero _)
    rw [homSum_congr C _ (fun v23 => homSum_congr C _ (fun v1 => hstep1 v23 v1))]
    rw [homSum_congr C _ (fun v23 => homSum_swap C _ _)]
    rw [homSum_swap]
    apply homSum_congr; intro v3
    rw [homSum_congr C _ (fun v23 => homSum_swap C _ _)]
    rw [homSum_swap]
    apply homSum_congr; intro v2
    rw [homSum_swap]
    apply homSum_congr; intro v1
    rw [homSum_single C _ (C.comp v3 v2)]
    · cases h1 : decHomEq C (C.comp (C.comp v3 v2) v1) w with
      | isFalse _ => rfl
      | isTrue h1' =>
        cases h2 : decHomEq C (C.comp v3 v2) (C.comp v3 v2) with
        | isFalse hne => exact absurd rfl hne
        | isTrue _ =>
          have haux :
              ∀ (G23 : DGFunctor (F.obj q.1) (F.obj s.1))
                (hG : G23 = dgFunctorComp (F.map v3) (F.map v2))
                (x : (F.obj q.1).Obj)
                (f : ((F.obj q.1).Hom x q.2).Carrier)
                (g : ((F.obj s.1).Hom ((F.map v3).obj ((F.map v2).obj q.2)) s.2).Carrier),
                (F.obj s.1).comp
                  (transportDom (congrArg (fun H => H.obj q.2) hG.symm) g)
                  (G23.map f) =
                transportDom (congrArg (fun H => H.obj x) hG.symm)
                  ((F.obj s.1).comp g ((F.map v3).map ((F.map v2).map f))) := by
            intro G23 hG x f g; cases hG; rfl
          dsimp only
          have hstep := haux (F.map (C.comp v3 v2)) (F.map_comp v3 v2) ((F.map v1).obj p.2) (α v1)
              ((F.obj s.1).comp (γ v3) ((F.map v3).map (β v2)))
          exact (congrArg (transportDom _) (hstep.trans (congrArg (transportDom _) ((F.obj s.1).comp_assoc _ _ _)))).trans
            (transportDom_trans _ _ _)
    · intro v23 hv23
      cases decHomEq C (C.comp v23 v1) w with
      | isFalse _ => rfl
      | isTrue _ =>
        cases h2 : decHomEq C (C.comp v3 v2) v23 with
        | isTrue heq => exact absurd heq.symm hv23
        | isFalse _ => rfl
  -- Expand RHS to the exact same triple sum
  have hR :
      homSum C _ (fun v3 => homSum C _ (fun v12 => grothCompTerm F γ (grothComp F β α) w v3 v12)) =
      homSum C _ (fun v3 => homSum C _ (fun v2 => homSum C _ (fun v1 =>
        match decHomEq C (C.comp v3 (C.comp v2 v1)) w with
        | isTrue h =>
            transportDom
              ((congrArg (fun G => G.obj p.2) ((F.map_comp v3 (C.comp v2 v1)).trans
                  (congrArg (fun H => dgFunctorComp (F.map v3) H) (F.map_comp v2 v1))).symm).trans
                (congrArg (fun t => (F.map t).obj p.2) h))
              ((F.obj s.1).comp (γ v3)
                ((F.obj s.1).comp ((F.map v3).map (β v2)) ((F.map v3).map ((F.map v2).map (α v1)))))
        | isFalse _ => ((F.obj s.1).Hom _ _).zero))) := by
    apply homSum_congr; intro v3
    have hstep1 :
        ∀ (v12 : C.Hom p.1 r.1),
          grothCompTerm F γ (grothComp F β α) w v3 v12 =
          homSum C _ (fun v2 => homSum C _ (fun v1 =>
            match decHomEq C (C.comp v3 v12) w with
            | isTrue h1 =>
              match decHomEq C (C.comp v2 v1) v12 with
              | isTrue h2 =>
                transportDom
                  ((congrArg (fun G => G.obj p.2) (F.map_comp v3 v12).symm).trans
                    (congrArg (fun t => (F.map t).obj p.2) h1))
                  ((F.obj s.1).comp (γ v3)
                    ((F.map v3).map
                      (transportDom
                        ((congrArg (fun G => G.obj p.2) (F.map_comp v2 v1).symm).trans
                          (congrArg (fun t => (F.map t).obj p.2) h2))
                        ((F.obj r.1).comp (β v2) ((F.map v2).map (α v1))))))
              | isFalse _ => ((F.obj s.1).Hom _ _).zero
            | isFalse _ => ((F.obj s.1).Hom _ _).zero)) := by
      intro v12
      unfold grothCompTerm grothComp
      cases decHomEq C (C.comp v3 v12) w with
      | isFalse _ =>
        rw [homSum_congr C _ (g := fun _ => ((F.obj s.1).Hom _ _).zero), homSum_zero]
        intro v2; exact homSum_zero C _
      | isTrue h1 =>
        dsimp only
        have htr : ∀ {X X' Y : (F.obj s.1).Obj} (heq : X = X')
            {A B : C.Obj} (f : C.Hom A B → ((F.obj s.1).Hom X Y).Carrier),
            transportDom heq (homSum C ((F.obj s.1).Hom X Y) f) =
            homSum C ((F.obj s.1).Hom X' Y) (fun t => transportDom heq (f t)) := by
          intro _ _ _ heq _ _ f; cases heq; rfl
        have h1s :
            transportDom
              ((congrArg (fun G => G.obj p.2) (F.map_comp v3 v12).symm).trans
                (congrArg (fun t => (F.map t).obj p.2) h1))
              ((F.obj s.1).comp (γ v3)
                ((F.map v3).map
                  (homSum C ((F.obj r.1).Hom ((F.map v12).obj p.snd) r.snd) fun v =>
                    homSum C ((F.obj r.1).Hom ((F.map v12).obj p.snd) r.snd) fun u => grothCompTerm F β α v12 v u))) =
            homSum C ((F.obj s.1).Hom ((F.map w).obj p.snd) s.snd) fun v2 =>
              transportDom
                ((congrArg (fun G => G.obj p.2) (F.map_comp v3 v12).symm).trans
                  (congrArg (fun t => (F.map t).obj p.2) h1))
                ((F.obj s.1).comp (γ v3)
                  ((F.map v3).map
                    (homSum C ((F.obj r.1).Hom ((F.map v12).obj p.snd) r.snd) fun v1 => grothCompTerm F β α v12 v2 v1))) := by
          exact (congrArg (transportDom _) (by dsimp only [dgFunctorComp]; rw [homSum_functor, homSum_comp_left])).trans (htr _ _)
        rw [h1s]
        apply homSum_congr; intro v2
        have h2s :
            transportDom
              ((congrArg (fun G => G.obj p.2) (F.map_comp v3 v12).symm).trans
                (congrArg (fun t => (F.map t).obj p.2) h1))
              ((F.obj s.1).comp (γ v3)
                ((F.map v3).map
                  (homSum C ((F.obj r.1).Hom ((F.map v12).obj p.snd) r.snd) fun v1 => grothCompTerm F β α v12 v2 v1))) =
            homSum C ((F.obj s.1).Hom ((F.map w).obj p.snd) s.snd) fun v1 =>
              transportDom
                ((congrArg (fun G => G.obj p.2) (F.map_comp v3 v12).symm).trans
                  (congrArg (fun t => (F.map t).obj p.2) h1))
                ((F.obj s.1).comp (γ v3) ((F.map v3).map (grothCompTerm F β α v12 v2 v1))) := by
          exact (congrArg (transportDom _) (by dsimp only [dgFunctorComp]; rw [homSum_functor, homSum_comp_left])).trans (htr _ _)
        rw [h2s]
        apply homSum_congr; intro v1
        unfold grothCompTerm
        cases decHomEq C (C.comp v2 v1) v12 with
        | isTrue h2 => rfl
        | isFalse _ =>
          dsimp only
          exact (congrArg (transportDom _) (by dsimp only [dgFunctorComp]; rw [dg_functor_zero, dg_comp_zero_right])).trans (transportDom_zero _)
    rw [homSum_congr C _ hstep1, homSum_swap]
    apply homSum_congr; intro v2
    rw [homSum_swap]
    apply homSum_congr; intro v1
    rw [homSum_single C _ (C.comp v2 v1)]
    · cases decHomEq C (C.comp v3 (C.comp v2 v1)) w with
      | isFalse _ => rfl
      | isTrue h1' =>
        cases h2 : decHomEq C (C.comp v2 v1) (C.comp v2 v1) with
        | isFalse hne => exact absurd rfl hne
        | isTrue _ =>
          dsimp only
          have hstep :
              (F.obj s.1).comp (γ v3)
                ((F.map v3).map
                  (transportDom
                    ((congrArg (fun G => G.obj p.2) (F.map_comp v2 v1).symm).trans
                      (congrArg (fun t => (F.map t).obj p.2) (rfl : C.comp v2 v1 = C.comp v2 v1)))
                    ((F.obj r.1).comp (β v2) ((F.map v2).map (α v1))))) =
              transportDom
                (congrArg (fun Z => (F.map v3).obj Z)
                  ((congrArg (fun G => G.obj p.2) (F.map_comp v2 v1).symm).trans
                    (congrArg (fun t => (F.map t).obj p.2) (rfl : C.comp v2 v1 = C.comp v2 v1))))
                ((F.obj s.1).comp (γ v3)
                  ((F.obj s.1).comp ((F.map v3).map (β v2)) ((F.map v3).map ((F.map v2).map (α v1))))) := by
            rw [transportDom_functor, transportDom_comp_left]; dsimp only [dgFunctorComp]; rw [(F.map v3).map_comp]
          exact (congrArg (transportDom _) hstep).trans (transportDom_trans _ _ _)
    · intro v12 hv12
      cases decHomEq C (C.comp v3 v12) w with
      | isFalse _ => rfl
      | isTrue _ =>
        cases h2 : decHomEq C (C.comp v2 v1) v12 with
        | isTrue heq => exact absurd heq.symm hv12
        | isFalse _ => rfl
  rw [hL, hR]
  apply homSum_congr; intro v3
  apply homSum_congr; intro v2
  apply homSum_congr; intro v1
  have hassoc := C.comp_assoc v3 v2 v1
  cases h1 : decHomEq C (C.comp (C.comp v3 v2) v1) w with
  | isTrue h1' =>
    cases h2 : decHomEq C (C.comp v3 (C.comp v2 v1)) w with
    | isTrue h2' => rfl
    | isFalse hne => exact absurd (hassoc.symm.trans h1') hne
  | isFalse hne1 =>
    cases h2 : decHomEq C (C.comp v3 (C.comp v2 v1)) w with
    | isTrue h2' => exact absurd (hassoc.trans h2') hne1
    | isFalse _ => rfl

private abbrev grothCat {R : CRing} {C : LocFinCat} (F : DGDiagram R C) : DGCat R where
  Obj := Σ c : C.Obj, (F.obj c).Obj
  Hom := grothHom F
  id := grothId F
  comp := grothComp F
  id_comp := grothComp_id_left F
  comp_id := grothComp_id_right F
  comp_assoc := grothComp_assoc F
  comp_add_left := fun β1 β2 α => funext fun w => by
    dsimp only [grothHom, grothComp]
    rw [← homSum_add]
    apply homSum_congr; intro v
    rw [← homSum_add]
    apply homSum_congr; intro u
    unfold grothCompTerm
    cases decHomEq C (C.comp v u) w with
    | isTrue _ =>
      dsimp only
      exact (congrArg (transportDom _) ((F.obj _).comp_add_left _ _ _)).trans (transportDom_add _ _ _)
    | isFalse _ => exact ((F.obj _).Hom _ _).zero_add _ |>.symm
  comp_add_right := fun β α1 α2 => funext fun w => by
    dsimp only [grothHom, grothComp]
    rw [← homSum_add]
    apply homSum_congr; intro v
    rw [← homSum_add]
    apply homSum_congr; intro u
    unfold grothCompTerm
    cases decHomEq C (C.comp v u) w with
    | isTrue _ =>
      dsimp only
      exact (congrArg (transportDom _) (by dsimp only [dgFunctorComp]; rw [(F.map v).map_add, (F.obj _).comp_add_right])).trans
        (transportDom_add _ _ _)
    | isFalse _ => exact ((F.obj _).Hom _ _).zero_add _ |>.symm
  comp_smul_left := fun a β α => funext fun w => by
    dsimp only [grothHom, grothComp]
    rw [← homSum_smul]
    apply homSum_congr; intro v
    rw [← homSum_smul]
    apply homSum_congr; intro u
    unfold grothCompTerm
    cases decHomEq C (C.comp v u) w with
    | isTrue _ =>
      dsimp only
      exact (congrArg (transportDom _) ((F.obj _).comp_smul_left _ _ _)).trans (transportDom_smul _ _ _)
    | isFalse _ => exact (mod_smul_zero ((F.obj _).Hom _ _) a).symm
  comp_smul_right := fun a β α => funext fun w => by
    dsimp only [grothHom, grothComp]
    rw [← homSum_smul]
    apply homSum_congr; intro v
    rw [← homSum_smul]
    apply homSum_congr; intro u
    unfold grothCompTerm
    cases decHomEq C (C.comp v u) w with
    | isTrue _ =>
      dsimp only
      exact (congrArg (transportDom _) (by dsimp only [dgFunctorComp]; rw [(F.map v).map_smul, (F.obj _).comp_smul_right])).trans
        (transportDom_smul _ _ _)
    | isFalse _ => exact (mod_smul_zero ((F.obj _).Hom _ _) a).symm
  d_id := fun p => funext fun u => by
    dsimp only [grothHom, grothId, grothSingle]
    cases decHomEq C (C.id p.1) u with
    | isTrue heq =>
      cases heq
      exact (transportDom_d _ _).trans ((congrArg (transportDom _) ((F.obj p.1).d_id _)).trans (transportDom_zero _))
    | isFalse _ => exact mod_d_zero ((F.obj p.1).Hom _ _)
  eps_id := fun p => funext fun u => by
    dsimp only [grothHom, grothId, grothSingle]
    cases decHomEq C (C.id p.1) u with
    | isTrue heq =>
      cases heq
      exact (transportDom_eps _ _).trans (congrArg (transportDom _) ((F.obj p.1).eps_id _))
    | isFalse _ => exact mod_eps_zero ((F.obj p.1).Hom _ _)
  d_comp := fun β α => funext fun w => by
    unfold grothComp
    change ((F.obj _).Hom _ _).d _ = ((F.obj _).Hom _ _).add _ _
    rw [homSum_d, ← homSum_add]
    apply homSum_congr; intro v
    rw [homSum_d, ← homSum_add]
    apply homSum_congr; intro u
    unfold grothCompTerm
    cases decHomEq C (C.comp v u) w with
    | isTrue _ =>
      dsimp only
      exact (transportDom_d _ _).trans
        ((congrArg (transportDom _) (by dsimp only [dgFunctorComp]; rw [(F.obj _).d_comp, (F.map v).map_d])).trans
          (transportDom_add _ _ _))
    | isFalse _ =>
      rw [mod_d_zero, ((F.obj _).Hom _ _).zero_add]
  eps_comp := fun β α => funext fun w => by
    unfold grothComp
    change ((F.obj _).Hom _ _).eps _ = _
    rw [homSum_eps]
    apply homSum_congr; intro v
    rw [homSum_eps]
    apply homSum_congr; intro u
    unfold grothCompTerm
    cases decHomEq C (C.comp v u) w with
    | isTrue _ =>
      dsimp only
      exact (transportDom_eps _ _).trans
        (congrArg (transportDom _) (by dsimp only [dgFunctorComp]; rw [(F.obj _).eps_comp, (F.map v).map_eps]))
    | isFalse _ => exact mod_eps_zero ((F.obj _).Hom _ _)

private theorem grothSingle_comp {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q r : Σ c : C.Obj, (F.obj c).Obj}
    (v : C.Hom q.1 r.1) (g : ((F.obj r.1).Hom ((F.map v).obj q.2) r.2).Carrier)
    (u : C.Hom p.1 q.1) (f : ((F.obj q.1).Hom ((F.map u).obj p.2) q.2).Carrier) :
    grothComp F (grothSingle F v g) (grothSingle F u f) =
    grothSingle F (C.comp v u)
      (transportDom (congrArg (fun G => G.obj p.2) (F.map_comp v u).symm)
        ((F.obj r.1).comp g ((F.map v).map f))) := by
  funext w
  unfold grothComp
  rw [homSum_single C _ v]
  · rw [homSum_single C _ u]
    · unfold grothCompTerm grothSingle
      cases hd : decHomEq C (C.comp v u) w with
      | isTrue h =>
        cases h
        cases hvv : decHomEq C v v with
        | isFalse hne => exact absurd rfl hne
        | isTrue _ =>
          cases huu : decHomEq C u u with
          | isFalse hne => exact absurd rfl hne
          | isTrue _ => rfl
      | isFalse _ => rfl
    · intro u' hu'
      unfold grothCompTerm
      cases decHomEq C (C.comp v u') w with
      | isFalse _ => rfl
      | isTrue _ =>
        dsimp only
        have h0 : (F.map v).map (grothSingle F u f u') =
            ((F.obj r.1).Hom ((F.map v).obj ((F.map u').obj p.2)) ((F.map v).obj q.2)).zero := by
          rw [grothSingle_ne F (Ne.symm hu'), dg_functor_zero]
        exact (congrArg (transportDom _) (by rw [h0]; exact dg_comp_zero_right _ _)).trans (transportDom_zero _)
  · intro v' hv'
    rw [homSum_congr C _ (g := fun _ => ((F.obj r.1).Hom _ _).zero), homSum_zero]
    intro u'
    unfold grothCompTerm
    cases decHomEq C (C.comp v' u') w with
    | isFalse _ => rfl
    | isTrue _ =>
      dsimp only
      have h0 : grothSingle F v g v' = ((F.obj r.1).Hom ((F.map v').obj q.2) r.2).zero :=
        grothSingle_ne F (Ne.symm hv') g
      exact (congrArg (transportDom _) (by rw [h0]; exact dg_comp_zero_left _ _)).trans (transportDom_zero _)

private theorem groth_decomp {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {p q : Σ c : C.Obj, (F.obj c).Obj} (α : (grothHom F p q).Carrier) :
    α = homSum C (grothHom F p q) (fun u => grothSingle F u (α u)) := by
  funext w
  have heval : ∀ {n : Nat} (g : Fin n → (grothHom F p q).Carrier),
      (finSumM (grothHom F p q) g) w = finSumM ((F.obj q.1).Hom ((F.map w).obj p.2) q.2) (fun i => g i w) := by
    intro n g
    induction n with
    | zero => rfl
    | succ m ih =>
      change ((F.obj q.1).Hom ((F.map w).obj p.2) q.2).add
        ((finSumM (grothHom F p q) (fun i => g i.castSucc)) w) (g ⟨m, Nat.lt_succ_self m⟩ w) = _
      rw [ih]; rfl
  unfold homSum
  rw [heval]
  symm
  exact homSum_single C ((F.obj q.1).Hom _ _) w (fun u => grothSingle F u (α u) w)
    (fun u hu => grothSingle_ne F hu (α u)) |>.trans (grothSingle_self F w (α w))

private def grothFiberSingle {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    (c : C.Obj) {x y : (F.obj c).Obj} (f : ((F.obj c).Hom x y).Carrier) :
    (grothHom F ⟨c, x⟩ ⟨c, y⟩).Carrier :=
  grothSingle F (C.id c) (transportDom (congrArg (fun G => G.obj x) (F.map_id c).symm) f)

private def grothTransSingle {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {c c' : C.Obj} (u : C.Hom c c') (x : (F.obj c).Obj) :
    (grothHom F ⟨c, x⟩ ⟨c', (F.map u).obj x⟩).Carrier :=
  grothSingle F u ((F.obj c').id ((F.map u).obj x))

private theorem eq_rec_hom_eq_transportDom {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {c c' : C.Obj} {x : (F.obj c).Obj} {y : (F.obj c').Obj}
    {u v : C.Hom c c'} (hv : u = v)
    (m : ((F.obj c').Hom ((F.map u).obj x) y).Carrier) :
    (Eq.rec (motive := fun k _ => ((F.obj c').Hom ((F.map k).obj x) y).Carrier) m hv) =
      transportDom (congrArg (fun k => (F.map k).obj x) hv) m := by
  cases hv; rfl

private theorem grothFiberSingle_comp {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    (c : C.Obj) {x y z : (F.obj c).Obj}
    (g : ((F.obj c).Hom y z).Carrier) (f : ((F.obj c).Hom x y).Carrier) :
    grothComp F (grothFiberSingle F c g) (grothFiberSingle F c f) =
    grothFiberSingle F c ((F.obj c).comp g f) := by
  unfold grothFiberSingle
  rw [grothSingle_comp]
  have hid := F.map_id c
  have hcomp := C.id_comp (C.id c)
  have haux :
      ∀ (G : DGFunctor (F.obj c) (F.obj c)) (hG : G = dgFunctorId (F.obj c))
        (ht : G.obj (G.obj x) = G.obj x),
        transportDom ht
          ((F.obj c).comp
            (transportDom (congrArg (fun H => H.obj y) hG.symm) g)
            (G.map (transportDom (congrArg (fun H => H.obj x) hG.symm) f))) =
        transportDom (congrArg (fun H => H.obj x) hG.symm) ((F.obj c).comp g f) := by
    intro G hG ht; cases hG; rfl
  funext w
  cases h : decHomEq C (C.id c) w with
  | isFalse hne =>
    rw [grothSingle_ne F (by rw [hcomp]; exact hne), grothSingle_ne F hne]
  | isTrue heq =>
    cases heq
    rw [grothSingle_self]
    unfold grothSingle
    cases hd : decHomEq C (C.comp (C.id c) (C.id c)) (C.id c) with
    | isFalse hne => exact absurd hcomp hne
    | isTrue h' =>
      dsimp only
      rw [eq_rec_hom_eq_transportDom F h']
      exact (transportDom_trans _ _ _).trans (haux (F.map (C.id c)) hid _)

private theorem grothSingle_factor {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {c c' : C.Obj} (u : C.Hom c c') (x : (F.obj c).Obj) (y : (F.obj c').Obj)
    (f : ((F.obj c').Hom ((F.map u).obj x) y).Carrier) :
    grothSingle F (p := ⟨c, x⟩) (q := ⟨c', y⟩) u f =
    grothComp F (grothFiberSingle F c' f) (grothTransSingle F u x) := by
  unfold grothFiberSingle grothTransSingle
  rw [grothSingle_comp]
  have hid := F.map_id c'
  have hcomp := C.id_comp u
  have haux :
      ∀ (G : DGFunctor (F.obj c') (F.obj c')) (hG : G = dgFunctorId (F.obj c'))
        (z : (F.obj c').Obj) (f' : ((F.obj c').Hom z y).Carrier) (ht : G.obj z = z),
        transportDom ht
          ((F.obj c').comp
            (transportDom (congrArg (fun H => H.obj z) hG.symm) f')
            (G.map ((F.obj c').id z))) = f' := by
    intro G hG z f' ht; cases hG; exact (F.obj c').comp_id f'
  funext w
  cases h : decHomEq C u w with
  | isFalse hne =>
    rw [grothSingle_ne F hne, grothSingle_ne F (by rw [hcomp]; exact hne)]
  | isTrue heq =>
    cases heq
    rw [grothSingle_self]
    unfold grothSingle
    cases hd : decHomEq C (C.comp (C.id c') u) u with
    | isFalse hne => exact absurd hcomp hne
    | isTrue h' =>
      dsimp only
      rw [eq_rec_hom_eq_transportDom F h']
      exact ((transportDom_trans _ _ _).trans (haux (F.map (C.id c')) hid ((F.map u).obj x) f _)).symm

private def grothToCocone {R : CRing} {C : LocFinCat} {F : DGDiagram R C} {E : DGCat R}
    (Φ : DGFunctor (grothCat F) E) : LaxCocone F E where
  leg := fun c =>
    { obj := fun x => Φ.obj ⟨c, x⟩
      map := fun f => Φ.map (grothFiberSingle F c f)
      map_id := fun x => Φ.map_id ⟨c, x⟩
      map_comp := fun g f => by
        rw [← grothFiberSingle_comp, Φ.map_comp]
      map_add := fun f1 f2 => by
        rw [← Φ.map_add]
        congr 1
        funext u
        dsimp only [grothCat, grothHom, grothFiberSingle, grothSingle]
        cases decHomEq C (C.id c) u with
        | isTrue heq => cases heq; exact transportDom_add _ f1 f2
        | isFalse _ => exact ((F.obj c).Hom _ _).zero_add _ |>.symm
      map_smul := fun a f => by
        rw [← Φ.map_smul]
        congr 1
        funext u
        dsimp only [grothCat, grothHom, grothFiberSingle, grothSingle]
        cases decHomEq C (C.id c) u with
        | isTrue heq => cases heq; exact transportDom_smul _ a f
        | isFalse _ => exact (mod_smul_zero ((F.obj c).Hom _ _) a).symm
      map_d := fun f => by
        rw [← Φ.map_d]
        congr 1
        funext u
        dsimp only [grothCat, grothHom, grothFiberSingle, grothSingle]
        cases decHomEq C (C.id c) u with
        | isTrue heq => cases heq; exact (transportDom_d _ f).symm
        | isFalse _ => exact (mod_d_zero ((F.obj c).Hom _ _)).symm
      map_eps := fun f => by
        rw [← Φ.map_eps]
        congr 1
        funext u
        dsimp only [grothCat, grothHom, grothFiberSingle, grothSingle]
        cases decHomEq C (C.id c) u with
        | isTrue heq => cases heq; exact (transportDom_eps _ f).symm
        | isFalse _ => exact (mod_eps_zero ((F.obj c).Hom _ _)).symm }
  trans := fun u x => Φ.map (grothTransSingle F u x)
  trans_closed_even := fun {c c'} u x => by
    constructor
    · rw [← Φ.map_d]
      have hd : (grothHom F ⟨c, x⟩ ⟨c', (F.map u).obj x⟩).d (grothTransSingle F u x) =
          (grothHom F ⟨c, x⟩ ⟨c', (F.map u).obj x⟩).zero := by
        funext w
        dsimp only [grothCat, grothHom, grothTransSingle, grothSingle]
        cases decHomEq C u w with
        | isTrue heq => cases heq; exact (F.obj c').d_id _
        | isFalse _ => exact mod_d_zero _
      rw [hd, dg_functor_zero]
    · rw [← Φ.map_eps]
      congr 1
      funext w
      dsimp only [grothCat, grothHom, grothTransSingle, grothSingle]
      cases decHomEq C u w with
      | isTrue heq => cases heq; exact (F.obj c').eps_id _
      | isFalse _ => exact mod_eps_zero _
  trans_nat := fun {c c'} u {x y} f => by
    rw [← Φ.map_comp, ← Φ.map_comp]
    congr 1
    change grothComp F (grothTransSingle F u y) (grothFiberSingle F c f) =
      grothComp F (grothFiberSingle F c' ((F.map u).map f)) (grothTransSingle F u x)
    rw [← grothSingle_factor]
    unfold grothTransSingle grothFiberSingle
    rw [grothSingle_comp]
    have hcomp := C.comp_id u
    funext w
    cases h : decHomEq C u w with
    | isFalse hne =>
      rw [grothSingle_ne F (by rw [hcomp]; exact hne), grothSingle_ne F hne]
    | isTrue heq =>
      cases heq
      rw [grothSingle_self]
      unfold grothSingle
      cases hd : decHomEq C (C.comp u (C.id c)) u with
      | isFalse hne => exact absurd hcomp hne
      | isTrue h' =>
        dsimp only
        rw [eq_rec_hom_eq_transportDom F h']
        have haux : ∀ (G : DGFunctor (F.obj c) (F.obj c)) (hG : G = dgFunctorId (F.obj c))
            (ht : (F.map u).obj (G.obj x) = (F.map u).obj x),
            transportDom ht
              ((F.obj c').comp ((F.obj c').id ((F.map u).obj y))
                ((F.map u).map (transportDom (congrArg (fun H => H.obj x) hG.symm) f))) =
            (F.map u).map f := by
          intro G hG ht; cases hG; exact (F.obj c').id_comp _
        exact (transportDom_trans _ _ _).trans (haux (F.map (C.id c)) (F.map_id c) _)
  trans_id := fun c x => by
    have hobj : (F.map (C.id c)).obj x = x := congrArg (fun G => G.obj x) (F.map_id c)
    have hid : grothTransSingle F (C.id c) x =
        Eq.rec (motive := fun Z _ => (grothHom F ⟨c, x⟩ ⟨c, Z⟩).Carrier)
          (grothId F ⟨c, x⟩) hobj.symm := by
      have haux : ∀ (z : (F.obj c).Obj) (hz : z = x),
          grothSingle F (p := ⟨c, x⟩) (q := ⟨c, z⟩) (C.id c)
            (Eq.rec (motive := fun W _ => ((F.obj c).Hom W z).Carrier) ((F.obj c).id z)
              (show z = (F.map (C.id c)).obj x from hz.trans hobj.symm)) =
          Eq.rec (motive := fun W _ => (grothHom F ⟨c, x⟩ ⟨c, W⟩).Carrier)
            (grothId F ⟨c, x⟩) hz.symm := by
        intro z hz; cases hz; rfl
      exact haux ((F.map (C.id c)).obj x) hobj
    rw [hid]
    have hF : ∀ (z : (F.obj c).Obj) (hz : x = z) (m : (grothHom F ⟨c, x⟩ ⟨c, x⟩).Carrier),
        Φ.map (Eq.rec (motive := fun W _ => (grothHom F ⟨c, x⟩ ⟨c, W⟩).Carrier) m hz) =
        Eq.rec (motive := fun W _ => (E.Hom (Φ.obj ⟨c, x⟩) (Φ.obj ⟨c, W⟩)).Carrier) (Φ.map m) hz := by
      intro z hz m; cases hz; rfl
    rw [hF _ hobj.symm, Φ.map_id]
  trans_comp := fun {c1 c2 c3} v u x => by
    rw [← Φ.map_comp]
    have hobj : (F.map (C.comp v u)).obj x = (F.map v).obj ((F.map u).obj x) :=
      congrArg (fun G => G.obj x) (F.map_comp v u)
    have htr : grothTransSingle F (C.comp v u) x =
        Eq.rec (motive := fun Z _ => (grothHom F ⟨c1, x⟩ ⟨c3, Z⟩).Carrier)
          (grothComp F (grothTransSingle F v ((F.map u).obj x)) (grothTransSingle F u x))
          hobj.symm := by
      unfold grothTransSingle
      rw [grothSingle_comp, (F.map v).map_id, (F.obj c3).id_comp]
      have haux : ∀ (z : (F.obj c3).Obj) (hz : z = (F.map v).obj ((F.map u).obj x)),
          grothSingle F (p := ⟨c1, x⟩) (q := ⟨c3, z⟩) (C.comp v u)
            (Eq.rec (motive := fun W _ => ((F.obj c3).Hom W z).Carrier) ((F.obj c3).id z)
              (show z = (F.map (C.comp v u)).obj x from hz.trans hobj.symm)) =
          Eq.rec (motive := fun W _ => (grothHom F ⟨c1, x⟩ ⟨c3, W⟩).Carrier)
            (grothSingle F (p := ⟨c1, x⟩) (q := ⟨c3, (F.map v).obj ((F.map u).obj x)⟩) (C.comp v u)
              (transportDom hobj.symm ((F.obj c3).id ((F.map v).obj ((F.map u).obj x))))) hz.symm := by
        intro z hz; cases hz; rfl
      exact haux ((F.map (C.comp v u)).obj x) hobj
    rw [htr]
    have hF : ∀ (z : (F.obj c3).Obj) (hz : (F.map v).obj ((F.map u).obj x) = z)
        (m : (grothHom F ⟨c1, x⟩ ⟨c3, (F.map v).obj ((F.map u).obj x)⟩).Carrier),
        Φ.map (Eq.rec (motive := fun W _ => (grothHom F ⟨c1, x⟩ ⟨c3, W⟩).Carrier) m hz) =
        Eq.rec (motive := fun W _ => (E.Hom (Φ.obj ⟨c1, x⟩) (Φ.obj ⟨c3, W⟩)).Carrier) (Φ.map m) hz := by
      intro z hz m; cases hz; rfl
    exact hF _ hobj.symm _

private def coconeToGroth {R : CRing} {C : LocFinCat} {F : DGDiagram R C} {E : DGCat R}
    (κ : LaxCocone F E) : DGFunctor (grothCat F) E where
  obj := fun p => (κ.leg p.1).obj p.2
  map := fun {p q} α =>
    homSum C (E.Hom ((κ.leg p.1).obj p.2) ((κ.leg q.1).obj q.2))
      (fun u => E.comp ((κ.leg q.1).map (α u)) (κ.trans u p.2))
  map_id := fun p => by
    rw [homSum_single C _ (C.id p.1)]
    · dsimp only [grothCat]; unfold grothId
      rw [grothSingle_self, κ.trans_id]
      have haux :
          ∀ (z : (F.obj p.1).Obj) (hz : p.2 = z),
            E.comp ((κ.leg p.1).map (transportDom hz ((F.obj p.1).id p.2)))
              (Eq.rec (motive := fun W _ => (E.Hom ((κ.leg p.1).obj p.2) ((κ.leg p.1).obj W)).Carrier)
                (E.id ((κ.leg p.1).obj p.2)) hz) =
            E.id ((κ.leg p.1).obj p.2) := by
        intro z hz; cases hz; dsimp only [transportDom]; rw [(κ.leg p.1).map_id, E.id_comp]
      exact haux ((F.map (C.id p.1)).obj p.2) (congrArg (fun G => G.obj p.2) (F.map_id p.1).symm)
    · intro u hu
      dsimp only [grothCat]; unfold grothId
      rw [grothSingle_ne F (Ne.symm hu), dg_functor_zero, dg_comp_zero_left]
  map_comp := fun {p q r} β α => by
    change homSum C _ (fun w => E.comp ((κ.leg r.1).map (grothComp F β α w)) (κ.trans w p.2)) =
      E.comp (homSum C _ (fun v => E.comp ((κ.leg r.1).map (β v)) (κ.trans v q.2)))
             (homSum C _ (fun u => E.comp ((κ.leg q.1).map (α u)) (κ.trans u p.2)))
    rw [homSum_comp_right]
    have hR :
        homSum C _ (fun v => E.comp (E.comp ((κ.leg r.1).map (β v)) (κ.trans v q.2))
          (homSum C _ (fun u => E.comp ((κ.leg q.1).map (α u)) (κ.trans u p.2)))) =
        homSum C _ (fun v => homSum C _ (fun u =>
          E.comp ((κ.leg r.1).map ((F.obj r.1).comp (β v) ((F.map v).map (α u))))
            (E.comp (κ.trans v ((F.map u).obj p.2)) (κ.trans u p.2)))) := by
      apply homSum_congr; intro v
      rw [homSum_comp_left]
      apply homSum_congr; intro u
      rw [E.comp_assoc, ← E.comp_assoc (κ.trans v q.2), κ.trans_nat v (α u),
          E.comp_assoc ((κ.leg r.1).map ((F.map v).map (α u))),
          ← E.comp_assoc ((κ.leg r.1).map (β v)), ← (κ.leg r.1).map_comp]
    rw [hR]
    unfold grothComp
    rw [homSum_congr C _ (fun w => by rw [homSum_functor, homSum_comp_right])]
    rw [homSum_swap]
    apply homSum_congr; intro v
    rw [homSum_congr C _ (fun w => by rw [homSum_functor, homSum_comp_right])]
    rw [homSum_swap]
    apply homSum_congr; intro u
    rw [homSum_single C _ (C.comp v u)]
    · rw [grothCompTerm_eq F β α rfl, κ.trans_comp v u p.2]
      have haux :
          ∀ (z : (F.obj r.1).Obj) (hz : (F.map v).obj ((F.map u).obj p.2) = z)
            (m : ((F.obj r.1).Hom ((F.map v).obj ((F.map u).obj p.2)) r.2).Carrier)
            (t : (E.Hom ((κ.leg p.1).obj p.2) ((κ.leg r.1).obj ((F.map v).obj ((F.map u).obj p.2)))).Carrier),
            E.comp ((κ.leg r.1).map (transportDom hz m))
              (Eq.rec (motive := fun W _ => (E.Hom ((κ.leg p.1).obj p.2) ((κ.leg r.1).obj W)).Carrier) t hz) =
            E.comp ((κ.leg r.1).map m) t := by
        intro z hz m t; cases hz; rfl
      exact haux ((F.map (C.comp v u)).obj p.2) (congrArg (fun G => G.obj p.2) (F.map_comp v u).symm) _ _
    · intro w hw
      rw [grothCompTerm_ne F β α (Ne.symm hw), dg_functor_zero, dg_comp_zero_left]
  map_add := fun α1 α2 => by
    rw [← homSum_add]
    apply homSum_congr; intro u
    dsimp only [grothCat, grothHom]
    rw [(κ.leg _).map_add, E.comp_add_left]
  map_smul := fun a α => by
    rw [← homSum_smul]
    apply homSum_congr; intro u
    dsimp only [grothCat, grothHom]
    rw [(κ.leg _).map_smul, E.comp_smul_left]
  map_d := fun α => by
    rw [homSum_d]
    apply homSum_congr; intro u
    dsimp only [grothCat, grothHom]
    rw [E.d_comp, (κ.trans_closed_even u _).1, dg_comp_zero_right, mod_add_zero, (κ.leg _).map_d]
  map_eps := fun α => by
    rw [homSum_eps]
    apply homSum_congr; intro u
    dsimp only [grothCat, grothHom]
    rw [E.eps_comp, (κ.trans_closed_even u _).2, (κ.leg _).map_eps]

private theorem dgFunctor_ext {R : CRing} {D1 D2 : DGCat R} {F G : DGFunctor D1 D2}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {X Y : D1.Obj} (f : (D1.Hom X Y).Carrier),
      HEq (F.map f) (G.map f)) : F = G := by
  cases F; cases G
  dsimp only at hobj hmap
  subst hobj
  congr 1
  funext X Y f
  exact eq_of_heq (hmap f)

private theorem laxCocone_ext {R : CRing} {C : LocFinCat} {F : DGDiagram R C} {E : DGCat R}
    {κ1 κ2 : LaxCocone F E}
    (hleg : κ1.leg = κ2.leg)
    (htrans : ∀ {c c'} (u : C.Hom c c') (x : (F.obj c).Obj),
      HEq (κ1.trans u x) (κ2.trans u x)) : κ1 = κ2 := by
  cases κ1; cases κ2
  dsimp only at hleg htrans
  subst hleg
  congr 1
  funext c c' u x
  exact eq_of_heq (htrans u x)

private theorem groth_cocone_left_inv {R : CRing} {C : LocFinCat} {F : DGDiagram R C} {E : DGCat R}
    (Φ : DGFunctor (grothCat F) E) : coconeToGroth (grothToCocone Φ) = Φ := by
  apply dgFunctor_ext
  · rfl
  · intro p q α
    apply heq_of_eq
    change homSum C (E.Hom (Φ.obj p) (Φ.obj q))
      (fun u => E.comp (Φ.map (grothFiberSingle F q.1 (α u))) (Φ.map (grothTransSingle F u p.2))) = Φ.map α
    have hrhs : Φ.map α = Φ.map (homSum C ((grothCat F).Hom p q) (fun u => grothSingle F u (α u))) :=
      congrArg Φ.map (groth_decomp F α)
    rw [hrhs, homSum_functor]
    apply homSum_congr; intro u
    rw [← Φ.map_comp]
    exact congrArg Φ.map (grothSingle_factor F u p.2 q.2 (α u)).symm

private theorem groth_cocone_right_inv {R : CRing} {C : LocFinCat} {F : DGDiagram R C} {E : DGCat R}
    (κ : LaxCocone F E) : grothToCocone (coconeToGroth κ) = κ := by
  have hleg : (grothToCocone (coconeToGroth κ)).leg = κ.leg := by
    funext c
    apply dgFunctor_ext
    · rfl
    · intro x y f
      apply heq_of_eq
      change homSum C (E.Hom ((κ.leg c).obj x) ((κ.leg c).obj y))
        (fun u => E.comp ((κ.leg c).map (grothFiberSingle F c f u)) (κ.trans u x)) = (κ.leg c).map f
      rw [homSum_single C _ (C.id c)]
      · unfold grothFiberSingle
        rw [grothSingle_self, κ.trans_id]
        have haux :
            ∀ (z : (F.obj c).Obj) (hz : x = z),
              E.comp ((κ.leg c).map (transportDom hz f))
                (Eq.rec (motive := fun W _ => (E.Hom ((κ.leg c).obj x) ((κ.leg c).obj W)).Carrier)
                  (E.id ((κ.leg c).obj x)) hz) =
              (κ.leg c).map f := by
          intro z hz; cases hz; exact E.comp_id _
        exact haux ((F.map (C.id c)).obj x) (congrArg (fun G => G.obj x) (F.map_id c).symm)
      · intro u hu
        unfold grothFiberSingle
        rw [grothSingle_ne F (Ne.symm hu), dg_functor_zero, dg_comp_zero_left]
  apply laxCocone_ext hleg
  intro c c' u x
  apply heq_of_eq
  change homSum C (E.Hom ((κ.leg c).obj x) ((κ.leg c').obj ((F.map u).obj x)))
    (fun w => E.comp ((κ.leg c').map (grothTransSingle F u x w)) (κ.trans w x)) = κ.trans u x
  rw [homSum_single C _ u]
  · unfold grothTransSingle
    rw [grothSingle_self, (κ.leg c').map_id, E.id_comp]
  · intro w hw
    unfold grothTransSingle
    rw [grothSingle_ne F (Ne.symm hw), dg_functor_zero, dg_comp_zero_left]

private theorem part1_groth (R : CRing) (C : LocFinCat) (F : DGDiagram R C) :
    ∃ G : DGCat R,
      G.Obj = (Σ c : C.Obj, (F.obj c).Obj) ∧
      (∀ E : DGCat R,
        ∃ (toCocone : DGFunctor G E → LaxCocone F E)
          (fromCocone : LaxCocone F E → DGFunctor G E),
          (∀ Φ, fromCocone (toCocone Φ) = Φ) ∧
          (∀ κ, toCocone (fromCocone κ) = κ)) :=
  ⟨grothCat F, rfl, fun _ => ⟨grothToCocone, coconeToGroth, groth_cocone_left_inv, groth_cocone_right_inv⟩⟩

/-! ### Section 3: Part 2 — Characterization of DG-Cartesian Morphisms -/

private theorem part2_cartesian (R : CRing) (C : LocFinCat) (F : DGDiagram R C)
    {c c' : C.Obj} (u : C.Hom c c') (x : (F.obj c).Obj) (y : (F.obj c').Obj)
    (f : ((F.obj c').Hom ((F.map u).obj x) y).Carrier) :
    IsDGCartesian F u x y f ↔ IsClosedEvenIso (F.obj c') f := by
  constructor
  · rintro ⟨hf, hiso⟩
    refine ⟨hf, ?_⟩
    rcases hiso y with ⟨isoY, hY⟩
    let g := isoY.invHom.fn ((F.obj c').id y)
    refine ⟨g, ?_, ?_, ?_⟩
    · constructor
      · show ((F.obj c').Hom y ((F.map u).obj x)).d (isoY.invHom.fn ((F.obj c').id y)) = _
        rw [← isoY.invHom.fn_d, (F.obj c').d_id]
        apply mod_add_left_cancel ((F.obj c').Hom y ((F.map u).obj x)) (a := isoY.invHom.fn ((F.obj c').Hom y y).zero)
        rw [← isoY.invHom.fn_add, ((F.obj c').Hom y y).zero_add, mod_add_zero]
      · show ((F.obj c').Hom y ((F.map u).obj x)).eps (isoY.invHom.fn ((F.obj c').id y)) = _
        rw [← isoY.invHom.fn_eps, (F.obj c').eps_id]
    · rcases hiso ((F.map u).obj x) with ⟨isoX, hX⟩
      have hfg : (F.obj c').comp f g = (F.obj c').id y := by
        rw [← hY g]; exact isoY.right_inv ((F.obj c').id y)
      have heq : isoX.toHom.fn ((F.obj c').comp g f) = isoX.toHom.fn ((F.obj c').id ((F.map u).obj x)) := by
        rw [hX, hX, ← (F.obj c').comp_assoc, hfg, (F.obj c').id_comp, (F.obj c').comp_id]
      rw [← isoX.left_inv ((F.obj c').comp g f), ← isoX.left_inv ((F.obj c').id ((F.map u).obj x)), heq]
    · rw [← hY g]; exact isoY.right_inv ((F.obj c').id y)
  · rintro ⟨hf, g, hg, hgf, hfg⟩
    refine ⟨hf, fun z => ?_⟩
    refine ⟨{
      toHom :=
        { fn := fun h => (F.obj c').comp f h
          fn_add := fun h1 h2 => (F.obj c').comp_add_right f h1 h2
          fn_smul := fun a h => (F.obj c').comp_smul_right a f h
          fn_d := fun h => by
            rw [(F.obj c').d_comp, hf.1, dg_comp_zero_left, ((F.obj c').Hom z y).zero_add, hf.2]
          fn_eps := fun h => by
            rw [(F.obj c').eps_comp, hf.2] }
      invHom :=
        { fn := fun h => (F.obj c').comp g h
          fn_add := fun h1 h2 => (F.obj c').comp_add_right g h1 h2
          fn_smul := fun a h => (F.obj c').comp_smul_right a g h
          fn_d := fun h => by
            rw [(F.obj c').d_comp, hg.1, dg_comp_zero_left, ((F.obj c').Hom z _).zero_add, hg.2]
          fn_eps := fun h => by
            rw [(F.obj c').eps_comp, hg.2] }
      left_inv := fun h => by dsimp only; rw [← (F.obj c').comp_assoc, hgf, (F.obj c').id_comp]
      right_inv := fun h => by dsimp only; rw [← (F.obj c').comp_assoc, hfg, (F.obj c').id_comp]
    }, fun _ => rfl⟩

/-! ### Section 4: Part 3 — DG-Category of Cartesian Sections & Pseudo-2-Limit -/

private structure CartSectMorph {R : CRing} {C : LocFinCat} {F : DGDiagram R C}
    (s t : CartSection F) where
  comp : ∀ c : C.Obj, ((F.obj c).Hom (s.sec c) (t.sec c)).Carrier
  compat : ∀ {c c'} (u : C.Hom c c'),
    (F.obj c').comp (t.coh u) ((F.map u).map (comp c)) =
    (F.obj c').comp (comp c') (s.coh u)

private theorem cartSectMorph_ext {R : CRing} {C : LocFinCat} {F : DGDiagram R C}
    {s t : CartSection F} {η1 η2 : CartSectMorph s t}
    (h : ∀ c, η1.comp c = η2.comp c) : η1 = η2 := by
  cases η1; cases η2
  congr 1; exact funext h

private def cartSectHom {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    (s t : CartSection F) : DGMod R where
  Carrier := CartSectMorph s t
  zero :=
    { comp := fun c => ((F.obj c).Hom (s.sec c) (t.sec c)).zero
      compat := fun u => by rw [dg_functor_zero, dg_comp_zero_right, dg_comp_zero_left] }
  add := fun η1 η2 =>
    { comp := fun c => ((F.obj c).Hom _ _).add (η1.comp c) (η2.comp c)
      compat := fun u => by
        rw [(F.map u).map_add, (F.obj _).comp_add_right, (F.obj _).comp_add_left,
            η1.compat u, η2.compat u] }
  neg := fun η =>
    { comp := fun c => ((F.obj c).Hom _ _).neg (η.comp c)
      compat := fun {c c'} u => by
        apply mod_add_left_cancel ((F.obj c').Hom _ _)
          (a := (F.obj c').comp (t.coh u) ((F.map u).map (η.comp c)))
        rw [← (F.obj c').comp_add_right, ← (F.map u).map_add, ((F.obj c).Hom _ _).add_neg,
            dg_functor_zero, dg_comp_zero_right, η.compat u, ← (F.obj c').comp_add_left,
            ((F.obj c').Hom _ _).add_neg, dg_comp_zero_left] }
  smul := fun a η =>
    { comp := fun c => ((F.obj c).Hom _ _).smul a (η.comp c)
      compat := fun u => by
        rw [(F.map u).map_smul, (F.obj _).comp_smul_right, (F.obj _).comp_smul_left, η.compat u] }
  d := fun η =>
    { comp := fun c => ((F.obj c).Hom _ _).d (η.comp c)
      compat := fun {c c'} u => by
        have h1 : ((F.obj c').Hom _ _).d ((F.obj c').comp (t.coh u) ((F.map u).map (η.comp c))) =
            (F.obj c').comp (t.coh u) ((F.map u).map (((F.obj c).Hom _ _).d (η.comp c))) := by
          rw [(F.obj c').d_comp, (t.coh_iso u).1.1, dg_comp_zero_left,
              ((F.obj c').Hom _ _).zero_add, (t.coh_iso u).1.2, (F.map u).map_d]
        have h2 : ((F.obj c').Hom _ _).d ((F.obj c').comp (η.comp c') (s.coh u)) =
            (F.obj c').comp (((F.obj c').Hom _ _).d (η.comp c')) (s.coh u) := by
          rw [(F.obj c').d_comp, (s.coh_iso u).1.1, dg_comp_zero_right, mod_add_zero]
        rw [← h1, ← h2, η.compat u] }
  eps := fun η =>
    { comp := fun c => ((F.obj c).Hom _ _).eps (η.comp c)
      compat := fun {c c'} u => by
        have h1 : ((F.obj c').Hom _ _).eps ((F.obj c').comp (t.coh u) ((F.map u).map (η.comp c))) =
            (F.obj c').comp (t.coh u) ((F.map u).map (((F.obj c).Hom _ _).eps (η.comp c))) := by
          rw [(F.obj c').eps_comp, (t.coh_iso u).1.2, (F.map u).map_eps]
        have h2 : ((F.obj c').Hom _ _).eps ((F.obj c').comp (η.comp c') (s.coh u)) =
            (F.obj c').comp (((F.obj c').Hom _ _).eps (η.comp c')) (s.coh u) := by
          rw [(F.obj c').eps_comp, (s.coh_iso u).1.2]
        rw [← h1, ← h2, η.compat u] }
  add_assoc := fun _ _ _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).add_assoc _ _ _
  zero_add := fun _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).zero_add _
  add_neg := fun _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).add_neg _
  add_comm := fun _ _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).add_comm _ _
  one_smul := fun _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).one_smul _
  mul_smul := fun _ _ _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).mul_smul _ _ _
  smul_add := fun _ _ _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).smul_add _ _ _
  add_smul := fun _ _ _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).add_smul _ _ _
  d_add := fun _ _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).d_add _ _
  d_smul := fun _ _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).d_smul _ _
  d_d := fun _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).d_d _
  eps_add := fun _ _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).eps_add _ _
  eps_smul := fun _ _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).eps_smul _ _
  eps_eps := fun _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).eps_eps _
  eps_d := fun _ => cartSectMorph_ext fun c => ((F.obj c).Hom _ _).eps_d _

private def cartSectCat {R : CRing} {C : LocFinCat} (F : DGDiagram R C) : DGCat R where
  Obj := CartSection F
  Hom := cartSectHom F
  id := fun s =>
    { comp := fun c => (F.obj c).id (s.sec c)
      compat := fun u => by rw [(F.map u).map_id, (F.obj _).comp_id, (F.obj _).id_comp] }
  comp := fun {s t w} η2 η1 =>
    { comp := fun c => (F.obj c).comp (η2.comp c) (η1.comp c)
      compat := fun u => by
        rw [(F.map u).map_comp, ← (F.obj _).comp_assoc, η2.compat u,
            (F.obj _).comp_assoc, η1.compat u, ← (F.obj _).comp_assoc] }
  id_comp := fun _ => cartSectMorph_ext fun c => (F.obj c).id_comp _
  comp_id := fun _ => cartSectMorph_ext fun c => (F.obj c).comp_id _
  comp_assoc := fun _ _ _ => cartSectMorph_ext fun c => (F.obj c).comp_assoc _ _ _
  comp_add_left := fun _ _ _ => cartSectMorph_ext fun c => (F.obj c).comp_add_left _ _ _
  comp_add_right := fun _ _ _ => cartSectMorph_ext fun c => (F.obj c).comp_add_right _ _ _
  comp_smul_left := fun _ _ _ => cartSectMorph_ext fun c => (F.obj c).comp_smul_left _ _ _
  comp_smul_right := fun _ _ _ => cartSectMorph_ext fun c => (F.obj c).comp_smul_right _ _ _
  d_id := fun _ => cartSectMorph_ext fun c => (F.obj c).d_id _
  eps_id := fun _ => cartSectMorph_ext fun c => (F.obj c).eps_id _
  d_comp := fun _ _ => cartSectMorph_ext fun c => (F.obj c).d_comp _ _
  eps_comp := fun _ _ => cartSectMorph_ext fun c => (F.obj c).eps_comp _ _

private def cartToCone {R : CRing} {C : LocFinCat} {F : DGDiagram R C} {A : DGCat R}
    (Ψ : DGFunctor A (cartSectCat F)) : PseudoCone A F where
  leg := fun c =>
    { obj := fun a => (Ψ.obj a).sec c
      map := fun f => (Ψ.map f).comp c
      map_id := fun a => congrArg (fun η => η.comp c) (Ψ.map_id a)
      map_comp := fun g f => congrArg (fun η => η.comp c) (Ψ.map_comp g f)
      map_add := fun f1 f2 => congrArg (fun η => η.comp c) (Ψ.map_add f1 f2)
      map_smul := fun r f => congrArg (fun η => η.comp c) (Ψ.map_smul r f)
      map_d := fun f => congrArg (fun η => η.comp c) (Ψ.map_d f)
      map_eps := fun f => congrArg (fun η => η.comp c) (Ψ.map_eps f) }
  coh := fun u a => (Ψ.obj a).coh u
  coh_iso := fun u a => (Ψ.obj a).coh_iso u
  coh_nat := fun {_ _} u {_ _} f => (Ψ.map f).compat u
  coh_id := fun c a => (Ψ.obj a).coh_id c
  coh_comp := fun v u a => (Ψ.obj a).coh_comp v u

private def coneToCart {R : CRing} {C : LocFinCat} {F : DGDiagram R C} {A : DGCat R}
    (γ : PseudoCone A F) : DGFunctor A (cartSectCat F) where
  obj := fun a =>
    { sec := fun c => (γ.leg c).obj a
      coh := fun u => γ.coh u a
      coh_iso := fun u => γ.coh_iso u a
      coh_id := fun c => γ.coh_id c a
      coh_comp := fun v u => γ.coh_comp v u a }
  map := fun f =>
    { comp := fun c => (γ.leg c).map f
      compat := fun u => γ.coh_nat u f }
  map_id := fun a => cartSectMorph_ext fun c => (γ.leg c).map_id a
  map_comp := fun g f => cartSectMorph_ext fun c => (γ.leg c).map_comp g f
  map_add := fun f1 f2 => cartSectMorph_ext fun c => (γ.leg c).map_add f1 f2
  map_smul := fun r f => cartSectMorph_ext fun c => (γ.leg c).map_smul r f
  map_d := fun f => cartSectMorph_ext fun c => (γ.leg c).map_d f
  map_eps := fun f => cartSectMorph_ext fun c => (γ.leg c).map_eps f

private theorem part3_cartSect (R : CRing) (C : LocFinCat) (F : DGDiagram R C) :
    ∃ L : DGCat R,
      L.Obj = CartSection F ∧
      (∀ A : DGCat R,
        ∃ (toCone : DGFunctor A L → PseudoCone A F)
          (fromCone : PseudoCone A F → DGFunctor A L),
          (∀ Ψ, fromCone (toCone Ψ) = Ψ) ∧
          (∀ γ, toCone (fromCone γ) = γ)) := by
  refine ⟨cartSectCat F, rfl, fun A => ⟨cartToCone, coneToCart, ?_, ?_⟩⟩
  · intro Ψ
    apply dgFunctor_ext
    · funext a; rfl
    · intro a b f
      apply heq_of_eq
      exact cartSectMorph_ext fun _ => rfl
  · intro γ
    cases γ
    congr 1

/-! ### Section 5: Part 4 — Free Degree-0 DG-Category `R[C]` & Isomorphism with `∫_C F_R` -/

private def freeDGCat (R : CRing) (C : LocFinCat) : DGCat R where
  Obj := C.Obj
  Hom := fun c c' => grothHom (constUnitDiagram R C) ⟨c, PUnit.unit⟩ ⟨c', PUnit.unit⟩
  id := fun c => grothId (constUnitDiagram R C) ⟨c, PUnit.unit⟩
  comp := fun β α => grothComp (constUnitDiagram R C) β α
  id_comp := fun α => grothComp_id_left (constUnitDiagram R C) α
  comp_id := fun β => grothComp_id_right (constUnitDiagram R C) β
  comp_assoc := fun γ β α => grothComp_assoc (constUnitDiagram R C) γ β α
  comp_add_left := (grothCat (constUnitDiagram R C)).comp_add_left
  comp_add_right := (grothCat (constUnitDiagram R C)).comp_add_right
  comp_smul_left := (grothCat (constUnitDiagram R C)).comp_smul_left
  comp_smul_right := (grothCat (constUnitDiagram R C)).comp_smul_right
  d_id := fun c => (grothCat (constUnitDiagram R C)).d_id ⟨c, PUnit.unit⟩
  eps_id := fun c => (grothCat (constUnitDiagram R C)).eps_id ⟨c, PUnit.unit⟩
  d_comp := (grothCat (constUnitDiagram R C)).d_comp
  eps_comp := (grothCat (constUnitDiagram R C)).eps_comp

private theorem part4_freeDGCat (R : CRing) (C : LocFinCat) :
    ∃ (RC : DGCat R) (G : DGCat R),
      RC.Obj = C.Obj ∧
      (∀ (X Y : RC.Obj) (f : (RC.Hom X Y).Carrier),
        (RC.Hom X Y).d f = (RC.Hom X Y).zero ∧ (RC.Hom X Y).eps f = f) ∧
      G.Obj = (Σ c : C.Obj, ((constUnitDiagram R C).obj c).Obj) ∧
      (∀ E : DGCat R,
        ∃ (toCocone : DGFunctor G E → LaxCocone (constUnitDiagram R C) E)
          (fromCocone : LaxCocone (constUnitDiagram R C) E → DGFunctor G E),
          (∀ Φ, fromCocone (toCocone Φ) = Φ) ∧
          (∀ κ, toCocone (fromCocone κ) = κ)) ∧
      Nonempty (DGCatIso G RC) := by
  refine ⟨freeDGCat R C, grothCat (constUnitDiagram R C), rfl, ?_, rfl, ?_, ?_⟩
  · intro X Y f
    exact ⟨rfl, rfl⟩
  · intro _
    exact ⟨grothToCocone, coconeToGroth, groth_cocone_left_inv, groth_cocone_right_inv⟩
  · refine ⟨{
      toFun :=
        { obj := fun p => p.1
          map := fun f => f
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl
          map_d := fun _ => rfl
          map_eps := fun _ => rfl }
      invFun :=
        { obj := fun c => ⟨c, PUnit.unit⟩
          map := fun f => f
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl
          map_d := fun _ => rfl
          map_eps := fun _ => rfl }
      left_inv := by
        apply dgFunctor_ext
        · funext p; cases p; rfl
        · intro p q f; cases p; cases q; exact HEq.rfl
      right_inv := rfl
    }⟩

end OMA.S_mo_38993

theorem OMA.solution : type_of% @OMA.S_mo_38993.main :=
  ⟨OMA.S_mo_38993.part1_groth,
   OMA.S_mo_38993.part2_cartesian,
   OMA.S_mo_38993.part3_cartSect,
   OMA.S_mo_38993.part4_freeDGCat⟩
