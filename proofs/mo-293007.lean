import OMAStatements.S_mo_293007

open OMA.S_mo_293007

/-! ## Basic characteristic-`2` and `SteenrodDGA` lemmas -/

private lemma d_zero {A : Type} [AddCommGroup A] (D : Char2DGA A) : D.d 0 = 0 := by
  have h : D.d 0 + D.d 0 = D.d 0 + 0 := by
    rw [← D.d_add, add_zero, add_zero]
  exact add_left_cancel h

private lemma cupI_zero_left {A : Type} [AddCommGroup A] (SA : SteenrodDGA A)
    (i : ℕ) (y : A) : SA.cupI i 0 y = 0 := by
  have h : SA.cupI i 0 y + SA.cupI i 0 y = SA.cupI i 0 y + 0 := by
    rw [← SA.cupI_add_left, add_zero, add_zero]
  exact add_left_cancel h

private lemma cupI_zero_right {A : Type} [AddCommGroup A] (SA : SteenrodDGA A)
    (i : ℕ) (x : A) : SA.cupI i x 0 = 0 := by
  have h : SA.cupI i x 0 + SA.cupI i x 0 = SA.cupI i x 0 + 0 := by
    rw [← SA.cupI_add_right, add_zero, add_zero]
  exact add_left_cancel h

private lemma eq_add_of_add_eq {A : Type} [AddCommGroup A] (D : Char2DGA A)
    {x y z : A} (h : z = x + y) : y = x + z := by
  rw [h, ← add_assoc, D.char2, zero_add]

private lemma add_cancel_char2_pair {A : Type} [AddCommGroup A] (D : Char2DGA A)
    (a b c d : A) : (a + c + d) + (b + d + c) = a + b := by
  calc
    (a + c + d) + (b + d + c)
        = (a + b) + ((c + c) + (d + d)) := by
            simp only [add_assoc]
            rw [add_left_comm d b, add_left_comm c b, add_comm d c, add_left_comm d c]
    _ = a + b := by
            rw [D.char2 c, D.char2 d, add_zero, add_zero]

private lemma add_cancel_char2_single {A : Type} [AddCommGroup A] (D : Char2DGA A)
    (a c d : A) : (a + c + d) + (d + c) = a := by
  have h := add_cancel_char2_pair D a 0 c d
  rw [zero_add, add_zero] at h
  exact h

/-! ## Part 1: Steenrod operations `x ↦ x ⌣_{i+1} x` on cohomology -/

private lemma sq_cocycle {A : Type} [AddCommGroup A] (SA : SteenrodDGA A) (i : ℕ)
    {x : A} (hx : IsCocycle SA.toChar2DGA x) :
    IsCocycle SA.toChar2DGA (SA.cupI (i + 1) x x) := by
  dsimp [IsCocycle] at hx ⊢
  rw [SA.steenrod i x x, hx, cupI_zero_left, cupI_zero_right, zero_add, zero_add, SA.char2]

private lemma d_cupI_diag {A : Type} [AddCommGroup A] (SA : SteenrodDGA A) :
    ∀ (i : ℕ) (u : A), SA.d (SA.cupI i u u) = SA.cupI i (SA.d u) u + SA.cupI i u (SA.d u)
  | 0, u => by
      rw [SA.cupI_zero, SA.cupI_zero, SA.cupI_zero, SA.leibniz]
  | i + 1, u => by
      rw [SA.steenrod i u u, add_assoc, SA.char2, add_zero]

private lemma sq_cohomEq {A : Type} [AddCommGroup A] (SA : SteenrodDGA A) (i : ℕ)
    {x y : A} (hx : IsCocycle SA.toChar2DGA x) (hxy : CohomEq SA.toChar2DGA x y) :
    CohomEq SA.toChar2DGA (SA.cupI (i + 1) x x) (SA.cupI (i + 1) y y) := by
  rcases hxy with ⟨u, hu⟩
  have hy : y = x + SA.d u := eq_add_of_add_eq SA.toChar2DGA hu
  refine ⟨SA.cupI (i + 1) u x + SA.cupI (i + 1) x u +
      SA.cupI (i + 1) u (SA.d u) + SA.cupI i u u, ?_⟩
  have h1 : SA.d (SA.cupI (i + 1) u x) =
      SA.cupI (i + 1) (SA.d u) x + SA.cupI i u x + SA.cupI i x u := by
    rw [SA.steenrod i u x, hx, cupI_zero_right, add_zero]
  have h2 : SA.d (SA.cupI (i + 1) x u) =
      SA.cupI (i + 1) x (SA.d u) + SA.cupI i x u + SA.cupI i u x := by
    rw [SA.steenrod i x u, hx, cupI_zero_left, zero_add]
  have h12 : SA.d (SA.cupI (i + 1) u x + SA.cupI (i + 1) x u) =
      SA.cupI (i + 1) (SA.d u) x + SA.cupI (i + 1) x (SA.d u) := by
    rw [SA.d_add, h1, h2]
    exact add_cancel_char2_pair SA.toChar2DGA _ _ _ _
  have h3 : SA.d (SA.cupI (i + 1) u (SA.d u)) =
      SA.cupI (i + 1) (SA.d u) (SA.d u) + SA.cupI i u (SA.d u) + SA.cupI i (SA.d u) u := by
    rw [SA.steenrod i u (SA.d u), SA.d_sq u, cupI_zero_right, add_zero]
  have h34 : SA.d (SA.cupI (i + 1) u (SA.d u) + SA.cupI i u u) =
      SA.cupI (i + 1) (SA.d u) (SA.d u) := by
    rw [SA.d_add, h3, d_cupI_diag SA i u]
    exact add_cancel_char2_single SA.toChar2DGA _ _ _
  have htot : SA.d (SA.cupI (i + 1) u x + SA.cupI (i + 1) x u +
        SA.cupI (i + 1) u (SA.d u) + SA.cupI i u u) =
      SA.cupI (i + 1) (SA.d u) x + SA.cupI (i + 1) x (SA.d u) +
        SA.cupI (i + 1) (SA.d u) (SA.d u) := by
    rw [add_assoc (SA.cupI (i + 1) u x + SA.cupI (i + 1) x u), SA.d_add, h12, h34]
  rw [htot, hy, SA.cupI_add_left, SA.cupI_add_right, SA.cupI_add_right]
  calc
    SA.cupI (i + 1) (SA.d u) x + SA.cupI (i + 1) x (SA.d u) + SA.cupI (i + 1) (SA.d u) (SA.d u)
        = (SA.cupI (i + 1) x x + SA.cupI (i + 1) x x) +
            (SA.cupI (i + 1) x (SA.d u) +
              (SA.cupI (i + 1) (SA.d u) x + SA.cupI (i + 1) (SA.d u) (SA.d u))) := by
            rw [SA.char2, zero_add, add_comm (SA.cupI (i + 1) (SA.d u) x), add_assoc]
    _ = SA.cupI (i + 1) x x +
          (SA.cupI (i + 1) x x + SA.cupI (i + 1) x (SA.d u) +
            (SA.cupI (i + 1) (SA.d u) x + SA.cupI (i + 1) (SA.d u) (SA.d u))) := by
            simp only [add_assoc]

private lemma sq_add_cohomEq {A : Type} [AddCommGroup A] (SA : SteenrodDGA A) (i : ℕ)
    {x y : A} (hx : IsCocycle SA.toChar2DGA x) (hy : IsCocycle SA.toChar2DGA y) :
    CohomEq SA.toChar2DGA (SA.cupI (i + 1) (x + y) (x + y))
      (SA.cupI (i + 1) x x + SA.cupI (i + 1) y y) := by
  refine ⟨SA.cupI (i + 2) x y, ?_⟩
  rw [SA.steenrod (i + 1) x y, hx, hy, cupI_zero_left, cupI_zero_right, zero_add, zero_add]
  rw [SA.cupI_add_left, SA.cupI_add_right, SA.cupI_add_right]
  calc
    SA.cupI (i + 1) x y + SA.cupI (i + 1) y x
        = (SA.cupI (i + 1) x x + SA.cupI (i + 1) x x) +
            (SA.cupI (i + 1) x y + SA.cupI (i + 1) y x) +
            (SA.cupI (i + 1) y y + SA.cupI (i + 1) y y) := by
            rw [SA.char2, SA.char2, zero_add, add_zero]
    _ = SA.cupI (i + 1) x x + SA.cupI (i + 1) x y +
          (SA.cupI (i + 1) y x + SA.cupI (i + 1) y y) +
          (SA.cupI (i + 1) x x + SA.cupI (i + 1) y y) := by
            simp only [add_assoc]
            rw [add_left_comm (SA.cupI (i + 1) x x) (SA.cupI (i + 1) x y),
              add_left_comm (SA.cupI (i + 1) x x) (SA.cupI (i + 1) y x),
              add_left_comm (SA.cupI (i + 1) x x) (SA.cupI (i + 1) y y),
              add_left_comm (SA.cupI (i + 1) y y) (SA.cupI (i + 1) x x)]

/-! ## Part 3: General obstruction theorem -/

private lemma part3 {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (SA : SteenrodDGA A) (DB : Char2DGA B) (hB : IsStrictComm DB) (i : ℕ) (x : A)
    (hx : IsCocycle SA.toChar2DGA x)
    (hnc : ¬ IsCoboundary SA.toChar2DGA (SA.cupI (i + 1) x x)) :
    (∀ f : SteenrodDGAMor SA (strictCommSteenrodDGA DB hB), ¬ IsCohomInj f.toDGAMor) ∧
    (∀ g : DGAMor SA.toChar2DGA DB, IsCohomInj g → g.toFun (SA.cupI (i + 1) x x) ≠ 0) := by
  have hsq_coc : IsCocycle SA.toChar2DGA (SA.cupI (i + 1) x x) := sq_cocycle SA i hx
  constructor
  · intro f hinj
    have hf0 : f.toFun (SA.cupI (i + 1) x x) = 0 := f.map_cupI (i + 1) x x
    have hcobB : IsCoboundary DB (f.toFun (SA.cupI (i + 1) x x)) := by
      rw [hf0]
      exact ⟨0, d_zero DB⟩
    exact hnc (hinj (SA.cupI (i + 1) x x) hsq_coc hcobB)
  · intro g hinj hg0
    have hcobB : IsCoboundary DB (g.toFun (SA.cupI (i + 1) x x)) := by
      rw [hg0]
      exact ⟨0, d_zero DB⟩
    exact hnc (hinj (SA.cupI (i + 1) x x) hsq_coc hcobB)

/-! ## Part 4: Explicit non-contradiction witness (`𝔽₂[y]/(y²)` with `y ⌣₂ y = y`) -/

private structure F2Pair where
  fst : Bool
  snd : Bool

private instance : Zero F2Pair := ⟨⟨false, false⟩⟩
private instance : Add F2Pair := ⟨fun u v => ⟨xor u.fst v.fst, xor u.snd v.snd⟩⟩
private instance : Neg F2Pair := ⟨id⟩

private instance : AddCommGroup F2Pair where
  add_assoc u v w := by
    cases u with | mk a₁ b₁ =>
    cases v with | mk a₂ b₂ =>
    cases w with | mk a₃ b₃ =>
    cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  zero_add u := by
    cases u with | mk a b =>
    cases a <;> cases b <;> rfl
  add_zero u := by
    cases u with | mk a b =>
    cases a <;> cases b <;> rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by
    cases u with | mk a b =>
    cases a <;> cases b <;> rfl
  add_comm u v := by
    cases u with | mk a₁ b₁ =>
    cases v with | mk a₂ b₂ =>
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl

private def witnessDGA : Char2DGA F2Pair where
  char2 u := by
    cases u with | mk a b =>
    cases a <;> cases b <;> rfl
  d _ := 0
  d_add _ _ := rfl
  d_sq _ := rfl
  cup u v := ⟨u.fst && v.fst, xor (u.fst && v.snd) (u.snd && v.fst)⟩
  cup_add_left u v w := by
    cases u with | mk a₁ b₁ =>
    cases v with | mk a₂ b₂ =>
    cases w with | mk a₃ b₃ =>
    cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  cup_add_right u v w := by
    cases u with | mk a₁ b₁ =>
    cases v with | mk a₂ b₂ =>
    cases w with | mk a₃ b₃ =>
    cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  cup_assoc u v w := by
    cases u with | mk a₁ b₁ =>
    cases v with | mk a₂ b₂ =>
    cases w with | mk a₃ b₃ =>
    cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  leibniz u v := by
    cases u with | mk a₁ b₁ =>
    cases v with | mk a₂ b₂ =>
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

private lemma witnessDGA_comm : IsStrictComm witnessDGA := by
  intro u v
  cases u with | mk a₁ b₁ =>
  cases v with | mk a₂ b₂ =>
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl

private def witnessCupI : ℕ → F2Pair → F2Pair → F2Pair
  | 0, u, v => witnessDGA.cup u v
  | 1, _, _ => 0
  | 2, u, v => ⟨false, u.snd && v.snd⟩
  | _ + 3, _, _ => 0

private def witnessSteenrod : SteenrodDGA F2Pair where
  toChar2DGA := witnessDGA
  cupI := witnessCupI
  cupI_zero _ _ := rfl
  cupI_add_left
    | 0, u, v, w => witnessDGA.cup_add_left u v w
    | 1, _, _, _ => rfl
    | 2, u, v, w => by
        cases u with | mk a₁ b₁ =>
        cases v with | mk a₂ b₂ =>
        cases w with | mk a₃ b₃ =>
        cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
    | _ + 3, _, _, _ => rfl
  cupI_add_right
    | 0, u, v, w => witnessDGA.cup_add_right u v w
    | 1, _, _, _ => rfl
    | 2, u, v, w => by
        cases u with | mk a₁ b₁ =>
        cases v with | mk a₂ b₂ =>
        cases w with | mk a₃ b₃ =>
        cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
    | _ + 3, _, _, _ => rfl
  steenrod
    | 0, u, v => by
        dsimp only [witnessCupI]
        rw [d_zero witnessDGA, zero_add, zero_add, witnessDGA_comm v u, witnessDGA.char2]
    | 1, u, v => by
        dsimp only [witnessCupI, witnessDGA]
        cases u with | mk a₁ b₁ =>
        cases v with | mk a₂ b₂ =>
        cases b₁ <;> cases b₂ <;> rfl
    | 2, u, v => by
        dsimp only [witnessCupI, witnessDGA]
        cases u with | mk a₁ b₁ =>
        cases v with | mk a₂ b₂ =>
        cases b₁ <;> cases b₂ <;> rfl
    | _ + 3, _, _ => rfl

private lemma part4 :
    ∃ (A : Type) (_ : AddCommGroup A) (SA : SteenrodDGA A)
      (B : Type) (_ : AddCommGroup B) (DB : Char2DGA B) (hB : IsStrictComm DB),
      (∃ g : DGAMor SA.toChar2DGA DB, IsQuasiIso g) ∧
      (∀ f : SteenrodDGAMor SA (strictCommSteenrodDGA DB hB), ¬ IsCohomInj f.toDGAMor) := by
  refine ⟨F2Pair, inferInstance, witnessSteenrod,
    F2Pair, inferInstance, witnessDGA, witnessDGA_comm, ?_, ?_⟩
  · refine ⟨⟨id, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, ?_, ?_⟩
    · intro x _ hcob
      exact hcob
    · intro y hy
      refine ⟨y, hy, ⟨0, ?_⟩⟩
      exact (witnessDGA.char2 y).symm
  · have hy_coc : IsCocycle witnessSteenrod.toChar2DGA ⟨false, true⟩ := rfl
    have hy_nc : ¬ IsCoboundary witnessSteenrod.toChar2DGA
        (witnessSteenrod.cupI 2 ⟨false, true⟩ ⟨false, true⟩) := by
      rintro ⟨u, hu⟩
      have h : (⟨false, false⟩ : F2Pair) = ⟨false, true⟩ := hu
      have h2 := congrArg F2Pair.snd h
      exact Bool.noConfusion h2
    exact (part3 witnessSteenrod witnessDGA witnessDGA_comm 1 ⟨false, true⟩ hy_coc hy_nc).1

theorem OMA.solution : type_of% @OMA.S_mo_293007.main := by
  refine ⟨?_, ?_, ?_, part4⟩
  · intro A _ SA i
    refine ⟨fun x hx => sq_cocycle SA i hx,
      fun x y hx _ hxy => sq_cohomEq SA i hx hxy,
      fun x y hx hy => sq_add_cohomEq SA i hx hy⟩
  · intro A B _ _ SA SB f i x
    exact f.map_cupI (i + 1) x x
  · intro A B _ _ SA DB hB i x hx hnc
    exact part3 SA DB hB i x hx hnc
