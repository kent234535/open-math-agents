import OMAStatements.S_mo_242929

open OMA.S_mo_242929

private theorem ab_add_zero {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (hG : IsAbGroup A z add neg) (x : A) : add x z = x := by
  rw [hG.2.1, hG.2.2.1]

private theorem ab_add_right_neg {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (hG : IsAbGroup A z add neg) (x : A) : add x (neg x) = z := by
  rw [hG.2.1, hG.2.2.2]

private theorem ab_neg_unique {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (hG : IsAbGroup A z add neg) {x y : A} (h : add x y = z) : y = neg x := by
  calc
    y = add z y := (hG.2.2.1 y).symm
    _ = add (add (neg x) x) y := by rw [hG.2.2.2]
    _ = add (neg x) (add x y) := hG.1 (neg x) x y
    _ = add (neg x) z := by rw [h]
    _ = neg x := ab_add_zero hG (neg x)

private theorem ab_neg_zero {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (hG : IsAbGroup A z add neg) : neg z = z :=
  (ab_neg_unique hG (hG.2.2.1 z)).symm

private theorem ab_neg_neg {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (hG : IsAbGroup A z add neg) (x : A) : neg (neg x) = x :=
  (ab_neg_unique hG (hG.2.2.2 x)).symm

private theorem ab_neg_add {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (hG : IsAbGroup A z add neg) (x y : A) : neg (add x y) = add (neg x) (neg y) := by
  symm
  apply ab_neg_unique hG
  calc
    add (add x y) (add (neg x) (neg y))
      = add x (add y (add (neg x) (neg y))) := hG.1 x y _
    _ = add x (add (add y (neg y)) (neg x)) := by
      rw [hG.2.1 (neg x) (neg y), ← hG.1 y (neg y) (neg x)]
    _ = add x (add z (neg x)) := by rw [ab_add_right_neg hG y]
    _ = add x (neg x) := by rw [hG.2.2.1]
    _ = z := ab_add_right_neg hG x

private theorem hom_zero {A B : Type}
    {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    {f : A → B} (hf : IsHom addA addB f) : f zA = zB := by
  have h1 : addB (f zA) (f zA) = f zA := by
    rw [← hf zA zA, hA.2.2.1]
  calc
    f zA = addB (negB (f zA)) (addB (f zA) (f zA)) := by
      rw [← hB.1, hB.2.2.2, hB.2.2.1]
    _ = addB (negB (f zA)) (f zA) := by rw [h1]
    _ = zB := hB.2.2.2 (f zA)

private theorem hom_neg {A B : Type}
    {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    {f : A → B} (hf : IsHom addA addB f) (x : A) : f (negA x) = negB (f x) := by
  apply ab_neg_unique hB
  rw [← hf x (negA x), ab_add_right_neg hA x]
  exact hom_zero hA hB hf

private theorem ab_add_four {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (hG : IsAbGroup A z add neg) (a b c d : A) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  calc
    add (add a b) (add c d) = add a (add b (add c d)) := hG.1 a b _
    _ = add a (add (add b c) d) := by rw [hG.1 b c d]
    _ = add a (add (add c b) d) := by rw [hG.2.1 b c]
    _ = add a (add c (add b d)) := by rw [hG.1 c b d]
    _ = add (add a c) (add b d) := (hG.1 a c _).symm

private theorem prod_ab_group {A B : Type}
    {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB) :
    IsAbGroup (A × B) (zA, zB)
      (fun (x1, y1) (x2, y2) => (addA x1 x2, addB y1 y2))
      (fun (x, y) => (negA x, negB y)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
    exact Prod.ext (hA.1 a1 a2 a3) (hB.1 b1 b2 b3)
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩
    exact Prod.ext (hA.2.1 a1 a2) (hB.2.1 b1 b2)
  · intro ⟨a, b⟩
    exact Prod.ext (hA.2.2.1 a) (hB.2.2.1 b)
  · intro ⟨a, b⟩
    exact Prod.ext (hA.2.2.2 a) (hB.2.2.2 b)

private theorem part1_cofiber_triangle
    (X S : Nat → Type)
    (zX : ∀ n, X n) (addX : ∀ n, X n → X n → X n) (negX : ∀ n, X n → X n)
    (dX : ∀ n, X (n + 1) → X n)
    (zS : ∀ n, S n) (addS : ∀ n, S n → S n → S n) (negS : ∀ n, S n → S n)
    (dS : ∀ n, S (n + 1) → S n)
    (c : ∀ n, S n → X n)
    (hX : IsChainComplex X zX addX negX dX)
    (hS : IsChainComplex S zS addS negS dS)
    (hc : IsChainMap addS addX dS dX c) :
    IsChainComplex (ConeObj X S) (coneZero zX zS) (coneAdd addX addS)
      (coneNeg negX negS) (coneDiff addX negS dX dS c) ∧
    IsChainMap addX (coneAdd addX addS) dX (coneDiff addX negS dX dS c) (coneIncl zS) ∧
    IsChainMap (coneAdd addX addS) (shiftAdd addS) (coneDiff addX negS dX dS c)
      (shiftDiff negS dS) (coneProj (X := X) (S := S)) ∧
    (∀ (n : Nat) (x : X n), coneProj n (coneIncl zS n x) = shiftZero zS n) ∧
    ChainHomotopic addS (coneAdd addX addS) (coneNeg negX negS)
      dS (coneDiff addX negS dX dS c)
      (fun n s => coneIncl zS n (c n s))
      (fun n _ => coneZero zX zS n) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact hX.1 0
    | succ m => exact prod_ab_group (hX.1 (m + 1)) (hS.1 m)
  · intro n
    cases n with
    | zero =>
      intro ⟨x1, s1⟩ ⟨x2, s2⟩
      simp only [coneDiff, coneAdd]
      rw [hX.2.1 0 x1 x2, hc.1 0 s1 s2]
      exact ab_add_four (hX.1 0) _ _ _ _
    | succ m =>
      intro ⟨x1, s1⟩ ⟨x2, s2⟩
      simp only [coneDiff, coneAdd]
      apply Prod.ext
      · rw [hX.2.1 (m + 1) x1 x2, hc.1 (m + 1) s1 s2]
        exact ab_add_four (hX.1 (m + 1)) _ _ _ _
      · rw [hS.2.1 m s1 s2, ab_neg_add (hS.1 m)]
  · intro n y
    cases n with
    | zero =>
      rcases y with ⟨x, s⟩
      simp only [coneDiff, coneZero]
      rw [hX.2.1 0, hX.2.2 0 x, (hX.1 0).2.2.1, hc.2 0 s,
          hom_neg (hS.1 0) (hX.1 0) (hc.1 0) (dS 0 s)]
      exact ab_add_right_neg (hX.1 0) (c 0 (dS 0 s))
    | succ m =>
      rcases y with ⟨x, s⟩
      simp only [coneDiff, coneZero]
      apply Prod.ext
      · rw [hX.2.1 (m + 1), hX.2.2 (m + 1) x, (hX.1 (m + 1)).2.2.1, hc.2 (m + 1) s,
            hom_neg (hS.1 (m + 1)) (hX.1 (m + 1)) (hc.1 (m + 1)) (dS (m + 1) s)]
        exact ab_add_right_neg (hX.1 (m + 1)) (c (m + 1) (dS (m + 1) s))
      · rw [hom_neg (hS.1 (m + 1)) (hS.1 m) (hS.2.1 m) (dS (m + 1) s),
            hS.2.2 m s, ab_neg_zero (hS.1 m), ab_neg_zero (hS.1 m)]
  · intro n x1 x2
    cases n with
    | zero => rfl
    | succ m =>
      simp only [coneIncl, coneAdd]
      exact Prod.ext rfl ((hS.1 m).2.2.1 (zS m)).symm
  · intro n x
    cases n with
    | zero =>
      simp only [coneDiff, coneIncl]
      rw [hom_zero (hS.1 0) (hX.1 0) (hc.1 0), ab_add_zero (hX.1 0)]
    | succ m =>
      simp only [coneDiff, coneIncl]
      apply Prod.ext
      · rw [hom_zero (hS.1 (m + 1)) (hX.1 (m + 1)) (hc.1 (m + 1)), ab_add_zero (hX.1 (m + 1))]
      · rw [hom_zero (hS.1 (m + 1)) (hS.1 m) (hS.2.1 m), ab_neg_zero (hS.1 m)]
  · intro n y1 y2
    cases n with
    | zero => rfl
    | succ m =>
      rcases y1 with ⟨_, s1⟩
      rcases y2 with ⟨_, s2⟩
      rfl
  · intro n y
    cases n with
    | zero => rfl
    | succ m =>
      rcases y with ⟨_, s⟩
      rfl
  · intro n x
    cases n with
    | zero => rfl
    | succ m => rfl
  · refine ⟨fun n s => (zX (n + 1), s), ?_, ?_, ?_⟩
    · intro n s1 s2
      simp only [coneAdd]
      exact Prod.ext ((hX.1 (n + 1)).2.2.1 (zX (n + 1))).symm rfl
    · intro s
      simp only [coneAdd, coneIncl, coneNeg, coneZero, coneDiff]
      rw [ab_neg_zero (hX.1 0), ab_add_zero (hX.1 0),
          hom_zero (hX.1 1) (hX.1 0) (hX.2.1 0), (hX.1 0).2.2.1]
    · intro n s
      simp only [coneAdd, coneIncl, coneNeg, coneZero, coneDiff]
      apply Prod.ext
      · rw [ab_neg_zero (hX.1 (n + 1)), ab_add_zero (hX.1 (n + 1)),
            hom_zero (hX.1 (n + 2)) (hX.1 (n + 1)) (hX.2.1 (n + 1)),
            (hX.1 (n + 1)).2.2.1, ab_add_zero (hX.1 (n + 1))]
      · rw [ab_neg_zero (hS.1 n), (hS.1 n).2.2.1, (hS.1 n).2.2.2]

private theorem nsmul_snd {A B : Type}
    {zA : A} {addA : A → A → A}
    {zB : B} {addB : B → B → B}
    (n : Nat) (x : A) (y : B) :
    (nsmul (zA, zB) (fun (a1, b1) (a2, b2) => (addA a1 a2, addB b1 b2)) n (x, y)).2 =
    nsmul zB addB n y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [nsmul]
    exact congrArg (addB y) ih

private theorem zsmul_coneProj
    {X S : Nat → Type}
    (zX : ∀ n, X n) (addX : ∀ n, X n → X n → X n) (negX : ∀ n, X n → X n)
    (zS : ∀ n, S n) (addS : ∀ n, S n → S n → S n) (negS : ∀ n, S n → S n)
    (m : Int) (n : Nat) (y : ConeObj X S (n + 1)) :
    coneProj (n + 1)
      (zsmul (coneZero zX zS (n + 1)) (coneAdd addX addS (n + 1)) (coneNeg negX negS (n + 1)) m y) =
    zsmul (zS n) (addS n) (negS n) m (coneProj (n + 1) y) := by
  rcases y with ⟨x, s⟩
  cases m with
  | ofNat k =>
    simp only [zsmul, coneProj, coneZero]
    exact nsmul_snd k x s
  | negSucc k =>
    simp only [zsmul, coneProj, coneZero, coneNeg]
    exact congrArg (negS n) (nsmul_snd (k + 1) x s)

private theorem part2_transfer_obstruction
    (X S : Nat → Type)
    (zX : ∀ n, X n) (addX : ∀ n, X n → X n → X n) (negX : ∀ n, X n → X n)
    (dX : ∀ n, X (n + 1) → X n)
    (zS : ∀ n, S n) (addS : ∀ n, S n → S n → S n) (negS : ∀ n, S n → S n)
    (dS : ∀ n, S (n + 1) → S n)
    (c : ∀ n, S n → X n)
    (m : Int)
    (tau : ∀ n, ConeObj X S n → X n)
    (hS : IsChainComplex S zS addS negS dS)
    (hHomotopy : ChainHomotopic (coneAdd addX addS) (coneAdd addX addS) (coneNeg negX negS)
      (coneDiff addX negS dX dS c) (coneDiff addX negS dX dS c)
      (fun n y => coneIncl zS n (tau n y))
      (fun n y => zsmul (coneZero zX zS n) (coneAdd addX addS n) (coneNeg negX negS n) m y)) :
    ChainHomotopic (coneAdd addX addS) (shiftAdd addS) (shiftNeg negS)
      (coneDiff addX negS dX dS c) (shiftDiff negS dS)
      (fun n y => zsmul (shiftZero zS n) (shiftAdd addS n) (shiftNeg negS n) m (coneProj n y))
      (fun n _ => shiftZero zS n) := by
  rcases hHomotopy with ⟨h, hhHom, _, hhSucc⟩
  refine ⟨fun n y => shiftNeg negS (n + 1) (coneProj (n + 1) (h n y)), ?_, ?_, ?_⟩
  · intro n y1 y2
    simp only [shiftNeg, shiftAdd]
    have h1 := hhHom n y1 y2
    have h2 : coneProj (n + 1) (h n (coneAdd addX addS n y1 y2)) =
        addS n (coneProj (n + 1) (h n y1)) (coneProj (n + 1) (h n y2)) := by
      rw [h1]
      rfl
    rw [h2]
    exact ab_neg_add (hS.1 n) _ _
  · intro _
    rfl
  · intro n y
    have hEq := congrArg (coneProj (n + 1)) (hhSucc n y)
    have hL : coneProj (n + 1)
        (coneAdd addX addS (n + 1) (coneIncl zS (n + 1) (tau (n + 1) y))
          (coneNeg negX negS (n + 1)
            (zsmul (coneZero zX zS (n + 1)) (coneAdd addX addS (n + 1))
              (coneNeg negX negS (n + 1)) m y))) =
        negS n (zsmul (zS n) (addS n) (negS n) m (coneProj (n + 1) y)) := by
      have hz := zsmul_coneProj zX addX negX zS addS negS m n y
      have hproj_neg : ∀ u : ConeObj X S (n + 1),
          coneProj (n + 1) (coneNeg negX negS (n + 1) u) = negS n (coneProj (n + 1) u) := by
        intro ⟨_, _⟩
        rfl
      have hstep : coneProj (n + 1)
          (coneAdd addX addS (n + 1) (coneIncl zS (n + 1) (tau (n + 1) y))
            (coneNeg negX negS (n + 1)
              (zsmul (coneZero zX zS (n + 1)) (coneAdd addX addS (n + 1))
                (coneNeg negX negS (n + 1)) m y))) =
          addS n (zS n)
            (coneProj (n + 1)
              (coneNeg negX negS (n + 1)
                (zsmul (coneZero zX zS (n + 1)) (coneAdd addX addS (n + 1))
                  (coneNeg negX negS (n + 1)) m y))) := by
        generalize zsmul (coneZero zX zS (n + 1)) (coneAdd addX addS (n + 1))
          (coneNeg negX negS (n + 1)) m y = z
        rcases z with ⟨_, _⟩
        rfl
      rw [hstep, hproj_neg, hz, (hS.1 n).2.2.1]
    have hR : coneProj (n + 1)
        (coneAdd addX addS (n + 1)
          (coneDiff addX negS dX dS c (n + 1) (h (n + 1) y))
          (h n (coneDiff addX negS dX dS c n y))) =
        addS n (negS n (dS n (coneProj (n + 2) (h (n + 1) y))))
               (coneProj (n + 1) (h n (coneDiff addX negS dX dS c n y))) := by
      rcases h (n + 1) y with ⟨_, _⟩
      rcases h n (coneDiff addX negS dX dS c n y) with ⟨_, _⟩
      rfl
    rw [hL, hR] at hEq
    let sy : S n := coneProj (n + 1) y
    let sh1 : S (n + 1) := coneProj (n + 2) (h (n + 1) y)
    let sh0 : S n := coneProj (n + 1) (h n (coneDiff addX negS dX dS c n y))
    have hNegEq : negS n (negS n (zsmul (zS n) (addS n) (negS n) m sy)) =
        negS n (addS n (negS n (dS n sh1)) sh0) := congrArg (negS n) hEq
    rw [ab_neg_neg (hS.1 n), ab_neg_add (hS.1 n), ab_neg_neg (hS.1 n)] at hNegEq
    change addS n (zsmul (zS n) (addS n) (negS n) m sy) (negS n (zS n)) =
      addS n (negS n (dS n (negS (n + 1) sh1))) (negS n sh0)
    rw [ab_neg_zero (hS.1 n), ab_add_zero (hS.1 n),
        hom_neg (hS.1 (n + 1)) (hS.1 n) (hS.2.1 n), ab_neg_neg (hS.1 n)]
    exact hNegEq

private theorem nsmul_int (n : Nat) (x : Int) :
    nsmul (0 : Int) (fun a b => a + b) n x = Int.ofNat n * x := by
  induction n with
  | zero => simp [nsmul]
  | succ k ih =>
    simp only [nsmul, ih]
    have hnat : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [hnat, Int.add_mul]
    omega

private theorem hom_int_linear {f : Int → Int}
    (hf : IsHom (fun a b : Int => a + b) (fun a b : Int => a + b) f) :
    ∀ x : Int, f x = x * f 1 := by
  have hf' : ∀ a b : Int, f (a + b) = f a + f b := fun a b => hf a b
  have hf0 : f 0 = 0 := by
    have h := hf' 0 0
    rw [Int.add_zero] at h
    omega
  have hf_neg : ∀ x : Int, f (-x) = -(f x) := by
    intro x
    have h := hf' x (-x)
    have h0 : x + (-x) = 0 := by omega
    rw [h0, hf0] at h
    omega
  have hf_nat : ∀ n : Nat, f (Int.ofNat n) = Int.ofNat n * f 1 := by
    intro n
    induction n with
    | zero => simpa using hf0
    | succ k ih =>
      have hnat : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      rw [hnat, hf' (Int.ofNat k) 1, ih, Int.add_mul]
      omega
  intro x
  cases x with
  | ofNat n => exact hf_nat n
  | negSucc n =>
    have hneg : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [hneg, hf_neg, hf_nat, Int.neg_mul]

private theorem sphereObj_eq (k : Nat) : SphereObj k k = Int := by
  simp [SphereObj]

private theorem sphereObj_ne (k n : Nat) (h : n ≠ k) : SphereObj k n = Unit := by
  simp [SphereObj, h]

private theorem cast_symm_cast {α β : Type} (h : α = β) (x : α) :
    x = cast h.symm (cast h x) := by
  subst h; rfl

private theorem cast_cast_symm {α β : Type} (h : α = β) (x : β) :
    cast h (cast h.symm x) = x := by
  subst h; rfl

private theorem cast_unary {α β : Type} (h : α = β) (f : β → β) (a : β) :
    cast (congrArg (fun T => T → T) h.symm) f (cast h.symm a) = cast h.symm (f a) := by
  subst h; rfl

private theorem cast_binary {α β : Type} (h : α = β) (f : β → β → β) (a b : β) :
    cast (congrArg (fun T => T → T → T) h.symm) f (cast h.symm a) (cast h.symm b) =
    cast h.symm (f a b) := by
  subst h; rfl

private theorem eq_of_eq_unit {α : Type} (h : α = Unit) (u v : α) : u = v := by
  subst h; cases u; cases v; rfl

private theorem sphere_cast_symm (k : Nat) (x : SphereObj k k) :
    x = cast (sphereObj_eq k).symm (cast (sphereObj_eq k) x) :=
  cast_symm_cast (sphereObj_eq k) x

private theorem sphereZero_eq (k : Nat) :
    sphereZero k k = cast (sphereObj_eq k).symm (0 : Int) := by
  simp [sphereZero]

private theorem sphereAdd_eq (k : Nat) (a b : Int) :
    sphereAdd k k (cast (sphereObj_eq k).symm a) (cast (sphereObj_eq k).symm b) =
    cast (sphereObj_eq k).symm (a + b) := by
  simp only [sphereAdd, ↓reduceDIte]
  exact cast_binary (sphereObj_eq k) (fun u v => u + v) a b

private theorem sphereNeg_eq (k : Nat) (a : Int) :
    sphereNeg k k (cast (sphereObj_eq k).symm a) =
    cast (sphereObj_eq k).symm (-a) := by
  simp only [sphereNeg, ↓reduceDIte]
  exact cast_unary (sphereObj_eq k) (fun u => -u) a

private theorem sphereDegMap_eq (k : Nat) (q a : Int) :
    sphereDegMap k q k (cast (sphereObj_eq k).symm a) =
    cast (sphereObj_eq k).symm (q * a) := by
  simp only [sphereDegMap, ↓reduceDIte]
  exact cast_unary (sphereObj_eq k) (fun u => q * u) a

private theorem sphere_unit_eq (k n : Nat) (h : n ≠ k) (u v : SphereObj k n) : u = v :=
  eq_of_eq_unit (sphereObj_ne k n h) u v

private theorem sphere_zsmul_eq (k : Nat) (m a : Int) :
    zsmul (sphereZero k k) (sphereAdd k k) (sphereNeg k k) m (cast (sphereObj_eq k).symm a) =
    cast (sphereObj_eq k).symm (m * a) := by
  have hns : ∀ n : Nat,
      nsmul (sphereZero k k) (sphereAdd k k) n (cast (sphereObj_eq k).symm a) =
      cast (sphereObj_eq k).symm (nsmul (0 : Int) (fun u v => u + v) n a) := by
    intro n
    induction n with
    | zero => exact sphereZero_eq k
    | succ r ih =>
      simp only [nsmul, ih, sphereAdd_eq]
  cases m with
  | ofNat n =>
    simp only [zsmul, hns, nsmul_int]
  | negSucc n =>
    simp only [zsmul, hns, sphereNeg_eq, nsmul_int]
    have hneg : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [hneg, Int.neg_mul]

private def coneProjFst (k : Nat) : ∀ n, ConeObj (SphereObj k) (SphereObj k) n → SphereObj k n
  | 0, x => x
  | _ + 1, (x, _) => x

private def mooreHomotopy (k : Nat) (r : Int) (n : Nat)
    (y : ConeObj (SphereObj k) (SphereObj k) n) :
    ConeObj (SphereObj k) (SphereObj k) (n + 1) :=
  (sphereZero k (n + 1), sphereDegMap k (-r) n (coneProjFst k n y))

private theorem sphereDegMap_hom (k : Nat) (c : Int) (n : Nat) :
    IsHom (sphereAdd k n) (sphereAdd k n) (sphereDegMap k c n) := by
  intro x y
  if hnk : n = k then
    subst hnk
    let a : Int := cast (sphereObj_eq n) x
    let b : Int := cast (sphereObj_eq n) y
    have hx : x = cast (sphereObj_eq n).symm a := sphere_cast_symm n x
    have hy : y = cast (sphereObj_eq n).symm b := sphere_cast_symm n y
    rw [hx, hy, sphereAdd_eq, sphereDegMap_eq, sphereDegMap_eq, sphereDegMap_eq,
        sphereAdd_eq, Int.mul_add]
  else
    exact sphere_unit_eq k n hnk _ _

private theorem sphereZero_add_zero (k n : Nat) :
    sphereAdd k n (sphereZero k n) (sphereZero k n) = sphereZero k n := by
  if hnk : n = k then
    subst hnk
    simp only [sphereZero_eq, sphereAdd_eq]
    rfl
  else
    exact sphere_unit_eq k n hnk _ _

private theorem moore_zsmul_fst (k n : Nat) (m : Int)
    (x : SphereObj k (n + 1)) (s : SphereObj k n) :
    (zsmul (coneZero (sphereZero k) (sphereZero k) (n + 1))
      (coneAdd (sphereAdd k) (sphereAdd k) (n + 1))
      (coneNeg (sphereNeg k) (sphereNeg k) (n + 1)) m (x, s)).1 =
    zsmul (sphereZero k (n + 1)) (sphereAdd k (n + 1)) (sphereNeg k (n + 1)) m x := by
  have hns : ∀ t : Nat,
      (nsmul (sphereZero k (n + 1), sphereZero k n)
        (fun (a1, b1) (a2, b2) => (sphereAdd k (n + 1) a1 a2, sphereAdd k n b1 b2))
        t (x, s)).1 =
      nsmul (sphereZero k (n + 1)) (sphereAdd k (n + 1)) t x := by
    intro t
    induction t with
    | zero => rfl
    | succ r ih =>
      simp only [nsmul]
      exact congrArg (sphereAdd k (n + 1) x) ih
  cases m with
  | ofNat t => exact hns t
  | negSucc t => exact congrArg (sphereNeg k (n + 1)) (hns (t + 1))

private theorem part3_moore_transfer_iff (k : Nat) (q m : Int) :
    (∃ tau : ∀ n, ConeObj (SphereObj k) (SphereObj k) n → SphereObj k n,
      IsChainMap (coneAdd (sphereAdd k) (sphereAdd k)) (sphereAdd k)
        (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
        (sphereDiff k) tau ∧
      ChainHomotopic
        (coneAdd (sphereAdd k) (sphereAdd k))
        (coneAdd (sphereAdd k) (sphereAdd k))
        (coneNeg (sphereNeg k) (sphereNeg k))
        (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
        (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
        (fun n y => coneIncl (sphereZero k) n (tau n y))
        (fun n y => zsmul
          (coneZero (sphereZero k) (sphereZero k) n)
          (coneAdd (sphereAdd k) (sphereAdd k) n)
          (coneNeg (sphereNeg k) (sphereNeg k) n) m y)) ↔
    (q ∣ m) := by
  constructor
  · rintro ⟨tau, _, ⟨h, hhHom, _, hhSucc⟩⟩
    let e1 : SphereObj k k := cast (sphereObj_eq k).symm (1 : Int)
    let y1 : ConeObj (SphereObj k) (SphereObj k) (k + 1) := (sphereZero k (k + 1), e1)
    have hEq := congrArg (coneProj (k + 1)) (hhSucc k y1)
    have hL : coneProj (k + 1)
        (coneAdd (sphereAdd k) (sphereAdd k) (k + 1)
          (coneIncl (sphereZero k) (k + 1) (tau (k + 1) y1))
          (coneNeg (sphereNeg k) (sphereNeg k) (k + 1)
            (zsmul (coneZero (sphereZero k) (sphereZero k) (k + 1))
              (coneAdd (sphereAdd k) (sphereAdd k) (k + 1))
              (coneNeg (sphereNeg k) (sphereNeg k) (k + 1)) m y1))) =
        cast (sphereObj_eq k).symm (-m) := by
      have hz := zsmul_coneProj
        (sphereZero k) (sphereAdd k) (sphereNeg k)
        (sphereZero k) (sphereAdd k) (sphereNeg k) m k y1
      have hproj_neg : ∀ u : ConeObj (SphereObj k) (SphereObj k) (k + 1),
          coneProj (k + 1) (coneNeg (sphereNeg k) (sphereNeg k) (k + 1) u) =
          sphereNeg k k (coneProj (k + 1) u) := by
        intro ⟨_, _⟩
        rfl
      have hstep : coneProj (k + 1)
          (coneAdd (sphereAdd k) (sphereAdd k) (k + 1)
            (coneIncl (sphereZero k) (k + 1) (tau (k + 1) y1))
            (coneNeg (sphereNeg k) (sphereNeg k) (k + 1)
              (zsmul (coneZero (sphereZero k) (sphereZero k) (k + 1))
                (coneAdd (sphereAdd k) (sphereAdd k) (k + 1))
                (coneNeg (sphereNeg k) (sphereNeg k) (k + 1)) m y1))) =
          sphereAdd k k (sphereZero k k)
            (coneProj (k + 1)
              (coneNeg (sphereNeg k) (sphereNeg k) (k + 1)
                (zsmul (coneZero (sphereZero k) (sphereZero k) (k + 1))
                  (coneAdd (sphereAdd k) (sphereAdd k) (k + 1))
                  (coneNeg (sphereNeg k) (sphereNeg k) (k + 1)) m y1))) := by
        generalize zsmul (coneZero (sphereZero k) (sphereZero k) (k + 1))
          (coneAdd (sphereAdd k) (sphereAdd k) (k + 1))
          (coneNeg (sphereNeg k) (sphereNeg k) (k + 1)) m y1 = z
        rcases z with ⟨_, _⟩
        rfl
      rw [hstep, hproj_neg, hz]
      dsimp only [y1, coneProj, e1]
      rw [sphere_zsmul_eq, sphereNeg_eq, sphereZero_eq, sphereAdd_eq]
      congr 1
      omega
    have hR : coneProj (k + 1)
        (coneAdd (sphereAdd k) (sphereAdd k) (k + 1)
          (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k)
            (sphereDegMap k q) (k + 1) (h (k + 1) y1))
          (h k (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k)
            (sphereDegMap k q) k y1))) =
        coneProj (k + 1)
          (h k (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k)
            (sphereDegMap k q) k y1)) := by
      rcases h (k + 1) y1 with ⟨_, _⟩
      rcases h k (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k)
        (sphereDegMap k q) k y1) with ⟨_, sB⟩
      simp only [coneAdd, coneDiff, coneProj, sphereDiff]
      have hsz : sphereNeg k k (sphereZero k k) = sphereZero k k := by
        simp [sphereZero_eq, sphereNeg_eq]
      rw [hsz]
      let b : Int := cast (sphereObj_eq k) sB
      have hsB_eq : sB = cast (sphereObj_eq k).symm b := sphere_cast_symm k sB
      rw [hsB_eq, sphereZero_eq, sphereAdd_eq]
      congr 1
      omega
    rw [hL, hR] at hEq
    let injK : Int → ConeObj (SphereObj k) (SphereObj k) k :=
      match k with
      | 0 => fun a => cast (sphereObj_eq 0).symm a
      | r + 1 => fun a => (cast (sphereObj_eq (r + 1)).symm a, sphereZero (r + 1) r)
    let f : Int → Int := fun a => cast (sphereObj_eq k) (coneProj (k + 1) (h k (injK a)))
    have hfHom : IsHom (fun a b : Int => a + b) (fun a b : Int => a + b) f := by
      intro a b
      have hinj : injK (a + b) = coneAdd (sphereAdd k) (sphereAdd k) k (injK a) (injK b) := by
        cases k with
        | zero => exact (sphereAdd_eq 0 a b).symm
        | succ r =>
          simp only [injK, coneAdd]
          exact Prod.ext (sphereAdd_eq (r + 1) a b).symm
            (sphere_unit_eq (r + 1) r (by omega) _ _)
      have hh := hhHom k (injK a) (injK b)
      simp only [f]
      rw [hinj, hh]
      have hproj : ∀ u v : ConeObj (SphereObj k) (SphereObj k) (k + 1),
          coneProj (k + 1) (coneAdd (sphereAdd k) (sphereAdd k) (k + 1) u v) =
          sphereAdd k k (coneProj (k + 1) u) (coneProj (k + 1) v) := by
        intro ⟨_, _⟩ ⟨_, _⟩
        rfl
      rw [hproj]
      have hcast_add : ∀ u v : SphereObj k k,
          cast (sphereObj_eq k) (sphereAdd k k u v) =
          cast (sphereObj_eq k) u + cast (sphereObj_eq k) v := by
        intro u v
        let ua : Int := cast (sphereObj_eq k) u
        let va : Int := cast (sphereObj_eq k) v
        have hu : u = cast (sphereObj_eq k).symm ua := sphere_cast_symm k u
        have hv : v = cast (sphereObj_eq k).symm va := sphere_cast_symm k v
        rw [hu, hv, sphereAdd_eq, cast_cast_symm, cast_cast_symm, cast_cast_symm]
      exact hcast_add _ _
    have hdiff_y1 : coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k)
        (sphereDegMap k q) k y1 = injK q := by
      cases k with
      | zero =>
        simp only [y1, e1, injK, coneDiff, sphereDiff, sphereZero_eq, sphereDegMap_eq, sphereAdd_eq]
        congr 1
        omega
      | succ r =>
        simp only [y1, e1, injK, coneDiff, sphereDiff]
        apply Prod.ext
        · simp only [sphereZero_eq, sphereDegMap_eq, sphereAdd_eq]
          congr 1
          omega
        · exact sphere_unit_eq (r + 1) r (by omega) _ _
    rw [hdiff_y1] at hEq
    have hfq : f q = -m := by
      have h1 := congrArg (cast (sphereObj_eq k)) hEq
      have h2 : cast (sphereObj_eq k) (cast (sphereObj_eq k).symm (-m)) = -m :=
        cast_cast_symm (sphereObj_eq k) (-m)
      rw [h2] at h1
      exact h1.symm
    have hlin := hom_int_linear hfHom q
    refine ⟨-(f 1), ?_⟩
    rw [Int.mul_neg]
    omega
  · rintro ⟨r, hr⟩
    refine ⟨fun n _ => sphereZero k n, ⟨?_, ?_⟩, ⟨mooreHomotopy k r, ?_, ?_, ?_⟩⟩
    · intro n _ _
      exact (sphereZero_add_zero k n).symm
    · intro _ _
      rfl
    · intro n y1 y2
      have hfst : coneProjFst k n (coneAdd (sphereAdd k) (sphereAdd k) n y1 y2) =
          sphereAdd k n (coneProjFst k n y1) (coneProjFst k n y2) := by
        cases n with
        | zero => rfl
        | succ _ =>
          rcases y1 with ⟨_, _⟩
          rcases y2 with ⟨_, _⟩
          rfl
      apply Prod.ext
      · exact (sphereZero_add_zero k (n + 1)).symm
      · change sphereDegMap k (-r) n
            (coneProjFst k n (coneAdd (sphereAdd k) (sphereAdd k) n y1 y2)) =
          sphereAdd k n (sphereDegMap k (-r) n (coneProjFst k n y1))
            (sphereDegMap k (-r) n (coneProjFst k n y2))
        rw [hfst]
        exact sphereDegMap_hom k (-r) n _ _
    · intro x
      if hk0 : k = 0 then
        subst hk0
        let a : Int := cast (sphereObj_eq 0) x
        have hx : x = cast (sphereObj_eq 0).symm a := sphere_cast_symm 0 x
        change sphereAdd 0 0 (sphereZero 0 0)
          (sphereNeg 0 0 (zsmul (sphereZero 0 0) (sphereAdd 0 0) (sphereNeg 0 0) m x)) =
          sphereAdd 0 0 (sphereZero 0 0) (sphereDegMap 0 q 0 (sphereDegMap 0 (-r) 0 x))
        rw [hx, sphere_zsmul_eq, sphereNeg_eq, sphereDegMap_eq, sphereDegMap_eq,
            sphereZero_eq, sphereAdd_eq, sphereAdd_eq]
        congr 1
        rw [hr, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc q r]
      else
        have h0ne : (0 : Nat) ≠ k := fun hEq => hk0 hEq.symm
        exact sphere_unit_eq k 0 h0ne _ _
    · intro n y
      rcases y with ⟨x, s⟩
      apply Prod.ext
      · if h1 : n + 1 = k then
          subst h1
          let a : Int := cast (sphereObj_eq (n + 1)) x
          have hx : x = cast (sphereObj_eq (n + 1)).symm a := sphere_cast_symm (n + 1) x
          have hfst := moore_zsmul_fst (n + 1) n m x s
          have hL : (coneAdd (sphereAdd (n + 1)) (sphereAdd (n + 1)) (n + 1)
              (coneIncl (sphereZero (n + 1)) (n + 1) (sphereZero (n + 1) (n + 1)))
              (coneNeg (sphereNeg (n + 1)) (sphereNeg (n + 1)) (n + 1)
                (zsmul (coneZero (sphereZero (n + 1)) (sphereZero (n + 1)) (n + 1))
                  (coneAdd (sphereAdd (n + 1)) (sphereAdd (n + 1)) (n + 1))
                  (coneNeg (sphereNeg (n + 1)) (sphereNeg (n + 1)) (n + 1)) m (x, s)))).1 =
              cast (sphereObj_eq (n + 1)).symm (-(m * a)) := by
            have hstep : (coneAdd (sphereAdd (n + 1)) (sphereAdd (n + 1)) (n + 1)
                (coneIncl (sphereZero (n + 1)) (n + 1) (sphereZero (n + 1) (n + 1)))
                (coneNeg (sphereNeg (n + 1)) (sphereNeg (n + 1)) (n + 1)
                  (zsmul (coneZero (sphereZero (n + 1)) (sphereZero (n + 1)) (n + 1))
                    (coneAdd (sphereAdd (n + 1)) (sphereAdd (n + 1)) (n + 1))
                    (coneNeg (sphereNeg (n + 1)) (sphereNeg (n + 1)) (n + 1)) m (x, s)))).1 =
                sphereAdd (n + 1) (n + 1) (sphereZero (n + 1) (n + 1))
                  (sphereNeg (n + 1) (n + 1)
                    (zsmul (coneZero (sphereZero (n + 1)) (sphereZero (n + 1)) (n + 1))
                      (coneAdd (sphereAdd (n + 1)) (sphereAdd (n + 1)) (n + 1))
                      (coneNeg (sphereNeg (n + 1)) (sphereNeg (n + 1)) (n + 1)) m (x, s)).1) := by
              generalize zsmul (coneZero (sphereZero (n + 1)) (sphereZero (n + 1)) (n + 1))
                (coneAdd (sphereAdd (n + 1)) (sphereAdd (n + 1)) (n + 1))
                (coneNeg (sphereNeg (n + 1)) (sphereNeg (n + 1)) (n + 1)) m (x, s) = z
              rcases z with ⟨_, _⟩
              rfl
            rw [hstep, hfst, hx, sphere_zsmul_eq, sphereNeg_eq, sphereZero_eq, sphereAdd_eq]
            congr 1
            omega
          have hR : (coneAdd (sphereAdd (n + 1)) (sphereAdd (n + 1)) (n + 1)
              (coneDiff (sphereAdd (n + 1)) (sphereNeg (n + 1)) (sphereDiff (n + 1))
                (sphereDiff (n + 1)) (sphereDegMap (n + 1) q) (n + 1)
                (mooreHomotopy (n + 1) r (n + 1) (x, s)))
              (mooreHomotopy (n + 1) r n
                (coneDiff (sphereAdd (n + 1)) (sphereNeg (n + 1)) (sphereDiff (n + 1))
                  (sphereDiff (n + 1)) (sphereDegMap (n + 1) q) n (x, s)))).1 =
              cast (sphereObj_eq (n + 1)).symm (-(m * a)) := by
            change sphereAdd (n + 1) (n + 1)
              (sphereAdd (n + 1) (n + 1) (sphereZero (n + 1) (n + 1))
                (sphereDegMap (n + 1) q (n + 1) (sphereDegMap (n + 1) (-r) (n + 1) x)))
              (sphereZero (n + 1) (n + 1)) = _
            rw [hx, sphereDegMap_eq, sphereDegMap_eq, sphereZero_eq, sphereAdd_eq, sphereAdd_eq]
            congr 1
            rw [hr, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc q r]
            omega
          rw [hL, hR]
        else
          exact sphere_unit_eq k (n + 1) h1 _ _
      · if hnk : n = k then
          subst hnk
          let b : Int := cast (sphereObj_eq n) s
          have hs : s = cast (sphereObj_eq n).symm b := sphere_cast_symm n s
          have hsnd := zsmul_coneProj
            (sphereZero n) (sphereAdd n) (sphereNeg n)
            (sphereZero n) (sphereAdd n) (sphereNeg n) m n (x, s)
          have hL : (coneAdd (sphereAdd n) (sphereAdd n) (n + 1)
              (coneIncl (sphereZero n) (n + 1) (sphereZero n (n + 1)))
              (coneNeg (sphereNeg n) (sphereNeg n) (n + 1)
                (zsmul (coneZero (sphereZero n) (sphereZero n) (n + 1))
                  (coneAdd (sphereAdd n) (sphereAdd n) (n + 1))
                  (coneNeg (sphereNeg n) (sphereNeg n) (n + 1)) m (x, s)))).2 =
              cast (sphereObj_eq n).symm (-(m * b)) := by
            have hstep : (coneAdd (sphereAdd n) (sphereAdd n) (n + 1)
                (coneIncl (sphereZero n) (n + 1) (sphereZero n (n + 1)))
                (coneNeg (sphereNeg n) (sphereNeg n) (n + 1)
                  (zsmul (coneZero (sphereZero n) (sphereZero n) (n + 1))
                    (coneAdd (sphereAdd n) (sphereAdd n) (n + 1))
                    (coneNeg (sphereNeg n) (sphereNeg n) (n + 1)) m (x, s)))).2 =
                sphereAdd n n (sphereZero n n)
                  (sphereNeg n n
                    (coneProj (n + 1)
                      (zsmul (coneZero (sphereZero n) (sphereZero n) (n + 1))
                        (coneAdd (sphereAdd n) (sphereAdd n) (n + 1))
                        (coneNeg (sphereNeg n) (sphereNeg n) (n + 1)) m (x, s)))) := by
              generalize zsmul (coneZero (sphereZero n) (sphereZero n) (n + 1))
                (coneAdd (sphereAdd n) (sphereAdd n) (n + 1))
                (coneNeg (sphereNeg n) (sphereNeg n) (n + 1)) m (x, s) = z
              rcases z with ⟨_, _⟩
              rfl
            rw [hstep, hsnd]
            simp only [coneProj]
            rw [hs, sphere_zsmul_eq, sphereNeg_eq, sphereZero_eq, sphereAdd_eq]
            congr 1
            omega
          have hdiff_fst : coneProjFst n n
              (coneDiff (sphereAdd n) (sphereNeg n) (sphereDiff n) (sphereDiff n)
                (sphereDegMap n q) n (x, s)) =
              sphereAdd n n (sphereZero n n) (sphereDegMap n q n s) := by
            cases n <;> rfl
          have hR : (coneAdd (sphereAdd n) (sphereAdd n) (n + 1)
              (coneDiff (sphereAdd n) (sphereNeg n) (sphereDiff n) (sphereDiff n)
                (sphereDegMap n q) (n + 1) (mooreHomotopy n r (n + 1) (x, s)))
              (mooreHomotopy n r n
                (coneDiff (sphereAdd n) (sphereNeg n) (sphereDiff n) (sphereDiff n)
                  (sphereDegMap n q) n (x, s)))).2 =
              cast (sphereObj_eq n).symm (-(m * b)) := by
            change sphereAdd n n (sphereNeg n n (sphereZero n n))
              (sphereDegMap n (-r) n (coneProjFst n n _)) = _
            rw [hdiff_fst, hs, sphereZero_eq, sphereNeg_eq, sphereDegMap_eq,
                sphereAdd_eq, sphereDegMap_eq, sphereAdd_eq]
            congr 1
            rw [hr, Int.neg_mul, Int.mul_add, ← Int.mul_assoc r q, Int.mul_comm r q]
            omega
          rw [hL, hR]
        else
          exact sphere_unit_eq k n hnk _ _

theorem OMA.solution : type_of% @OMA.S_mo_242929.main :=
  ⟨part1_cofiber_triangle, part2_transfer_obstruction, part3_moore_transfer_iff⟩
