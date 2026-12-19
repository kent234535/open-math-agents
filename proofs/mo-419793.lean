import OMAStatements.S_mo_419793

namespace OMA.P_mo_419793

open OMA.S_mo_419793

private def ModHom.comp {A : CommRing} {L M N : Mod A} (g : ModHom M N) (f : ModHom L M) : ModHom L N where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun a b => by rw [f.map_add, g.map_add]
  map_neg := fun a => by rw [f.map_neg, g.map_neg]
  map_act := fun r x => by rw [f.map_act, g.map_act]


/-! ## Section 1: Foundational Abelian Group, Ring, Module, and Tensor Product Lemmas -/

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h1 := G.zero_add (G.neg G.zero)
  have h2 : G.add G.zero (G.neg G.zero) = G.zero := by
    rw [G.add_comm]; exact G.add_left_neg _
  exact h1.symm.trans h2

private theorem ab_add_right_neg (G : AbGroup) (x : G.Carrier) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm]; exact G.add_left_neg x

private theorem ab_eq_of_add_neg_zero (G : AbGroup) {x y : G.Carrier}
    (h : G.add x (G.neg y) = G.zero) : x = y := by
  have h1 := congrArg (fun z => G.add z y) h
  rw [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] at h1
  exact h1

private theorem ab_neg_add (G : AbGroup) (x y : G.Carrier) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  have hsum : G.add (G.add (G.neg x) (G.neg y)) (G.add x y) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc (G.neg y), G.add_comm (G.neg y) x,
        G.add_assoc x, G.add_left_neg, G.add_zero, G.add_left_neg]
  have h2 := congrArg (fun q => G.add q (G.neg (G.add x y))) hsum
  rw [G.add_assoc, ab_add_right_neg, G.add_zero, G.zero_add] at h2
  exact h2.symm

private theorem ab_neg_neg (G : AbGroup) (x : G.Carrier) : G.neg (G.neg x) = x := by
  apply ab_eq_of_add_neg_zero G
  exact G.add_left_neg (G.neg x)

private theorem applySign_zero (G : AbGroup) (i : Nat) : applySign G i G.zero = G.zero := by
  dsimp only [applySign]; cases i % 2 == 0 with
  | true => rfl
  | false => exact ab_neg_zero G

private theorem applySign_add (G : AbGroup) (i : Nat) (x y : G.Carrier) :
    applySign G i (G.add x y) = G.add (applySign G i x) (applySign G i y) := by
  dsimp only [applySign]; cases i % 2 == 0 with
  | true => rfl
  | false => exact ab_neg_add G x y

private theorem applySign_neg (G : AbGroup) (i : Nat) (x : G.Carrier) :
    applySign G i (G.neg x) = G.neg (applySign G i x) := by
  dsimp only [applySign]; cases i % 2 == 0 <;> rfl

private theorem applySign_succ (G : AbGroup) (i : Nat) (x : G.Carrier) :
    applySign G (i + 1) x = G.neg (applySign G i x) := by
  dsimp only [applySign]
  have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases h with h | h
  · have h1 : (i + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [h, h1, ab_neg_neg]

private theorem applySign_invol (G : AbGroup) (i : Nat) (x : G.Carrier) :
    applySign G i (applySign G i x) = x := by
  dsimp only [applySign]; cases i % 2 == 0 with
  | true => rfl
  | false => exact ab_neg_neg G x

private theorem applySign_map {G H : AbGroup} (f : AbHom G H) (i : Nat) (x : G.Carrier) :
    f.toFun (applySign G i x) = applySign H i (f.toFun x) := by
  dsimp only [applySign]; cases i % 2 == 0 with
  | true => rfl
  | false => exact f.map_neg x

private theorem abFinSum_congr (G : AbGroup) (k : Nat) {f g : Fin k → G.Carrier}
    (h : ∀ i, f i = g i) : abFinSum G k f = abFinSum G k g := by
  have hfun : f = g := funext h
  rw [hfun]

private theorem abFinSum_zero (G : AbGroup) (k : Nat) (f : Fin k → G.Carrier)
    (h : ∀ i, f i = G.zero) : abFinSum G k f = G.zero := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)) = G.zero
    rw [ih _ (fun i => h i.castSucc), h (Fin.last m), G.zero_add]

private theorem abFinSum_add (G : AbGroup) (k : Nat) (f g : Fin k → G.Carrier) :
    abFinSum G k (fun i => G.add (f i) (g i)) = G.add (abFinSum G k f) (abFinSum G k g) := by
  induction k with
  | zero => exact (G.zero_add G.zero).symm
  | succ m ih =>
    change G.add (abFinSum G m (fun i => G.add (f i.castSucc) (g i.castSucc)))
      (G.add (f (Fin.last m)) (g (Fin.last m))) =
      G.add (G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)))
            (G.add (abFinSum G m (fun i => g i.castSucc)) (g (Fin.last m)))
    rw [ih, G.add_assoc, ← G.add_assoc (abFinSum G m (fun i => g i.castSucc)),
        G.add_comm (abFinSum G m (fun i => g i.castSucc)) (f (Fin.last m)),
        G.add_assoc (f (Fin.last m)), ← G.add_assoc]

private theorem abFinSum_neg (G : AbGroup) (k : Nat) (f : Fin k → G.Carrier) :
    abFinSum G k (fun i => G.neg (f i)) = G.neg (abFinSum G k f) := by
  induction k with
  | zero => exact (ab_neg_zero G).symm
  | succ m ih =>
    change G.add (abFinSum G m (fun i => G.neg (f i.castSucc))) (G.neg (f (Fin.last m))) =
      G.neg (G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)))
    rw [ih, ab_neg_add]

private theorem abFinSum_map {G H : AbGroup} (φ : AbHom G H) (k : Nat) (f : Fin k → G.Carrier) :
    φ.toFun (abFinSum G k f) = abFinSum H k (fun i => φ.toFun (f i)) := by
  induction k with
  | zero => exact φ.map_zero
  | succ m ih =>
    change φ.toFun (G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m))) =
      H.add (abFinSum H m (fun i => φ.toFun (f i.castSucc))) (φ.toFun (f (Fin.last m)))
    rw [φ.map_add, ih]

private theorem abFinSum_single (G : AbGroup) {k : Nat} (j : Fin k) (f : Fin k → G.Carrier)
    (h : ∀ i, i ≠ j → f i = G.zero) : abFinSum G k f = f j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    change G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)) = f j
    by_cases hj : j.val < m
    · have hlast : Fin.last m ≠ j := by
        intro heq; have hv := congrArg Fin.val heq; dsimp [Fin.last] at hv; omega
      rw [h (Fin.last m) hlast, G.add_zero]
      have hj' : j = (⟨j.val, hj⟩ : Fin m).castSucc := Fin.ext rfl
      rw [ih ⟨j.val, hj⟩ (fun i => f i.castSucc) (fun i hi => by
        apply h i.castSucc
        intro heq; apply hi; apply Fin.ext
        have hv := congrArg Fin.val heq; exact hv), ← hj']
    · have hj_last : j = Fin.last m := Fin.ext (by have := j.isLt; dsimp [Fin.last]; omega)
      subst hj_last
      rw [abFinSum_zero G m _ (fun i => h i.castSucc (by
        intro heq; have hv := congrArg Fin.val heq; dsimp [Fin.castSucc, Fin.last] at hv; omega)),
        G.zero_add]

private theorem ring_mul_zero (A : CommRing) (a : A.Carrier) : A.mul a A.zero = A.zero := by
  have h0 : A.mul a A.zero = A.add (A.mul a A.zero) (A.mul a A.zero) := by
    conv => lhs; rw [← A.zero_add A.zero]
    exact A.left_distrib a A.zero A.zero
  have h1 := congrArg (A.add (A.neg (A.mul a A.zero))) h0
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1.symm

private theorem ringPow_add (A : CommRing) (f : A.Carrier) (m n : Nat) :
    ringPow A f (m + n) = A.mul (ringPow A f m) (ringPow A f n) := by
  induction n with
  | zero => exact (A.mul_one _).symm
  | succ k ih => change A.mul (ringPow A f (m + k)) f = _; rw [ih, A.mul_assoc]; rfl

private theorem ringPow_mul (A : CommRing) (g h : A.Carrier) (n : Nat) :
    ringPow A (A.mul g h) n = A.mul (ringPow A g n) (ringPow A h n) := by
  induction n with
  | zero => exact (A.one_mul A.one).symm
  | succ m ih =>
    change A.mul (ringPow A (A.mul g h) m) (A.mul g h) =
      A.mul (A.mul (ringPow A g m) g) (A.mul (ringPow A h m) h)
    rw [ih, A.mul_assoc, ← A.mul_assoc (ringPow A h m) g, A.mul_comm (ringPow A h m) g,
        A.mul_assoc g, ← A.mul_assoc]

private theorem mod_act_zero {A : CommRing} (M : Mod A) (a : A.Carrier) :
    M.act a M.zero = M.zero := by
  have h0 : M.act a M.zero = M.add (M.act a M.zero) (M.act a M.zero) := by
    conv => lhs; rw [← M.zero_add M.zero]
    exact M.act_add a M.zero M.zero
  have h1 := congrArg (M.add (M.neg (M.act a M.zero))) h0
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
  exact h1.symm

private theorem mod_zero_act {A : CommRing} (M : Mod A) (x : M.Carrier) :
    M.act A.zero x = M.zero := by
  have h0 : M.act A.zero x = M.add (M.act A.zero x) (M.act A.zero x) := by
    conv => lhs; rw [← A.zero_add A.zero]
    exact M.add_act A.zero A.zero x
  have h1 := congrArg (M.add (M.neg (M.act A.zero x))) h0
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
  exact h1.symm

private theorem mod_act_neg {A : CommRing} (M : Mod A) (a : A.Carrier) (x : M.Carrier) :
    M.act a (M.neg x) = M.neg (M.act a x) := by
  have h0 : M.add (M.act a (M.neg x)) (M.act a x) = M.zero := by
    rw [← M.act_add, M.add_left_neg, mod_act_zero]
  have h1 := congrArg (fun w => M.add w (M.neg (M.act a x))) h0
  rw [M.add_assoc, ab_add_right_neg M.toAbGroup, M.add_zero, M.zero_add] at h1
  exact h1

private theorem mod_neg_act {A : CommRing} (M : Mod A) (a : A.Carrier) (x : M.Carrier) :
    M.act (A.neg a) x = M.neg (M.act a x) := by
  have h0 : M.add (M.act (A.neg a) x) (M.act a x) = M.zero := by
    rw [← M.add_act, A.add_left_neg, mod_zero_act]
  have h1 := congrArg (fun w => M.add w (M.neg (M.act a x))) h0
  rw [M.add_assoc, ab_add_right_neg M.toAbGroup, M.add_zero, M.zero_add] at h1
  exact h1

private theorem abFinSum_act {A : CommRing} (M : Mod A) (a : A.Carrier) (k : Nat)
    (f : Fin k → M.Carrier) :
    M.act a (abFinSum M.toAbGroup k f) = abFinSum M.toAbGroup k (fun i => M.act a (f i)) := by
  induction k with
  | zero => exact mod_act_zero M a
  | succ m ih =>
    change M.act a (M.add (abFinSum M.toAbGroup m (fun i => f i.castSucc)) (f (Fin.last m))) =
      M.add (abFinSum M.toAbGroup m (fun i => M.act a (f i.castSucc))) (M.act a (f (Fin.last m)))
    rw [M.act_add, ih]

private theorem abFinSum_act_left {A : CommRing} (M : Mod A) (x : M.Carrier) (k : Nat)
    (f : Fin k → A.Carrier) :
    M.act (abFinSum A.toAbGroup k f) x = abFinSum M.toAbGroup k (fun i => M.act (f i) x) := by
  induction k with
  | zero => exact mod_zero_act M x
  | succ m ih =>
    change M.act (A.add (abFinSum A.toAbGroup m (fun i => f i.castSucc)) (f (Fin.last m))) x =
      M.add (abFinSum M.toAbGroup m (fun i => M.act (f i.castSucc) x)) (M.act (f (Fin.last m)) x)
    rw [M.add_act, ih]

private theorem modHom_ext {A : CommRing} {M N : Mod A} {f g : ModHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with | mk fab fact =>
  cases g with | mk gab gact =>
  cases fab with | mk ff f0 fa fn =>
  cases gab with | mk gf g0 ga gn =>
  have hfun : ff = gf := funext h
  subst hfun
  rfl

private theorem tensor_eq_of_pure_mod {A : CommRing} {M N P : Mod A}
    (f g : ModHom (ModTensor A M N) P)
    (h : ∀ m n, f.toFun (@tensorPure A M N m n) = g.toFun (@tensorPure A M N m n)) :
    ∀ x, f.toFun x = g.toFun x :=
  (tensor_eq_of_pure f.toAbHom g.toAbHom h).down

private theorem tensorPure_zero_left {A : CommRing} {M N : Mod A} (n : N.Carrier) :
    @tensorPure A M N M.zero n = (ModTensor A M N).zero := by
  let T := TensorAb A M N
  have h1 : @tensorPure A M N M.zero n = T.add (@tensorPure A M N M.zero n) (@tensorPure A M N M.zero n) := by
    have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A M N M.zero M.zero n))
    rw [M.zero_add] at hr; exact hr
  have h2 := congrArg (T.add (T.neg (@tensorPure A M N M.zero n))) h1
  rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
  exact h2.symm

private theorem tensorPure_zero_right {A : CommRing} {M N : Mod A} (m : M.Carrier) :
    @tensorPure A M N m N.zero = (ModTensor A M N).zero := by
  let T := TensorAb A M N
  have h1 : @tensorPure A M N m N.zero = T.add (@tensorPure A M N m N.zero) (@tensorPure A M N m N.zero) := by
    have hr := Quot.sound (AbCong.rel (@TensorRel.add_right A M N m N.zero N.zero))
    rw [N.zero_add] at hr; exact hr
  have h2 := congrArg (T.add (T.neg (@tensorPure A M N m N.zero))) h1
  rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
  exact h2.symm

private theorem tensorPure_add_left {A : CommRing} {M N : Mod A} (m₁ m₂ : M.Carrier) (n : N.Carrier) :
    @tensorPure A M N (M.add m₁ m₂) n =
      (ModTensor A M N).add (@tensorPure A M N m₁ n) (@tensorPure A M N m₂ n) :=
  Quot.sound (AbCong.rel (@TensorRel.add_left A M N m₁ m₂ n))

private theorem tensorPure_add_right {A : CommRing} {M N : Mod A} (m : M.Carrier) (n₁ n₂ : N.Carrier) :
    @tensorPure A M N m (N.add n₁ n₂) =
      (ModTensor A M N).add (@tensorPure A M N m n₁) (@tensorPure A M N m n₂) :=
  Quot.sound (AbCong.rel (@TensorRel.add_right A M N m n₁ n₂))

private theorem tensorPure_act_mid {A : CommRing} {M N : Mod A} (a : A.Carrier) (m : M.Carrier) (n : N.Carrier) :
    @tensorPure A M N (M.act a m) n = @tensorPure A M N m (N.act a n) :=
  Quot.sound (AbCong.rel (@TensorRel.act_mid A M N a m n))

private theorem tensorPure_neg_left {A : CommRing} {M N : Mod A} (m : M.Carrier) (n : N.Carrier) :
    @tensorPure A M N (M.neg m) n = (ModTensor A M N).neg (@tensorPure A M N m n) := by
  let T := (ModTensor A M N).toAbGroup
  have hsum : T.add (@tensorPure A M N (M.neg m) n) (@tensorPure A M N m n) = T.zero := by
    change (ModTensor A M N).add (@tensorPure A M N (M.neg m) n) (@tensorPure A M N m n) = (ModTensor A M N).zero
    rw [← tensorPure_add_left, M.add_left_neg, tensorPure_zero_left]
  have h2 := congrArg (fun q => T.add q (T.neg (@tensorPure A M N m n))) hsum
  erw [T.add_assoc, ab_add_right_neg T, T.add_zero, T.zero_add] at h2
  exact h2

private theorem tensorPure_sum_left {A : CommRing} {M N : Mod A} (k : Nat)
    (f : Fin k → M.Carrier) (n : N.Carrier) :
    @tensorPure A M N (abFinSum M.toAbGroup k f) n =
      abFinSum (ModTensor A M N).toAbGroup k (fun i => @tensorPure A M N (f i) n) := by
  induction k with
  | zero => exact tensorPure_zero_left n
  | succ m ih =>
    change @tensorPure A M N (M.add (abFinSum M.toAbGroup m (fun i => f i.castSucc)) (f (Fin.last m))) n =
      (ModTensor A M N).add (abFinSum (ModTensor A M N).toAbGroup m (fun i => @tensorPure A M N (f i.castSucc) n))
        (@tensorPure A M N (f (Fin.last m)) n)
    rw [tensorPure_add_left, ih]

private theorem tensorPure_sum_right {A : CommRing} {M N : Mod A} (m : M.Carrier) (k : Nat)
    (f : Fin k → N.Carrier) :
    @tensorPure A M N m (abFinSum N.toAbGroup k f) =
      abFinSum (ModTensor A M N).toAbGroup k (fun i => @tensorPure A M N m (f i)) := by
  induction k with
  | zero => exact tensorPure_zero_right m
  | succ l ih =>
    change @tensorPure A M N m (N.add (abFinSum N.toAbGroup l (fun i => f i.castSucc)) (f (Fin.last l))) =
      (ModTensor A M N).add (abFinSum (ModTensor A M N).toAbGroup l (fun i => @tensorPure A M N m (f i.castSucc)))
        (@tensorPure A M N m (f (Fin.last l)))
    rw [tensorPure_add_right, ih]

private theorem modTensorMap_id {A : CommRing} (M N : Mod A) :
    modTensorMap (ModHom.id M) (ModHom.id N) = ModHom.id (ModTensor A M N) := by
  apply modHom_ext
  exact tensor_eq_of_pure_mod _ _ (fun _ _ => rfl)

private theorem modTensorMap_comp {A : CommRing} {M₁ M₂ M₃ N₁ N₂ N₃ : Mod A}
    (f₂ : ModHom M₂ M₃) (f₁ : ModHom M₁ M₂) (g₂ : ModHom N₂ N₃) (g₁ : ModHom N₁ N₂) :
    ModHom.comp (modTensorMap f₂ g₂) (modTensorMap f₁ g₁) =
      modTensorMap (ModHom.comp f₂ f₁) (ModHom.comp g₂ g₁) := by
  apply modHom_ext
  exact tensor_eq_of_pure_mod _ _ (fun _ _ => rfl)

private theorem modTensorMap_zero_left {A : CommRing} {M₁ M₂ N₁ N₂ : Mod A}
    (f : ModHom M₁ M₂) (g : ModHom N₁ N₂) (hf : ∀ x, f.toFun x = M₂.zero) :
    ∀ u, (modTensorMap f g).toFun u = (ModTensor A M₂ N₂).zero := by
  let zHom : ModHom (ModTensor A M₁ N₁) (ModTensor A M₂ N₂) :=
    { toFun := fun _ => (ModTensor A M₂ N₂).zero
      map_zero := rfl
      map_add := fun _ _ => ((ModTensor A M₂ N₂).zero_add _).symm
      map_neg := fun _ => (ab_neg_zero (ModTensor A M₂ N₂).toAbGroup).symm
      map_act := fun a _ => (mod_act_zero (ModTensor A M₂ N₂) a).symm }
  exact tensor_eq_of_pure_mod (modTensorMap f g) zHom (fun m n => by
    change @tensorPure A M₂ N₂ (f.toFun m) (g.toFun n) = (ModTensor A M₂ N₂).zero
    rw [hf m, tensorPure_zero_left])

private def signModHom {A : CommRing} {M N : Mod A} (r : Nat) (f : ModHom M N) : ModHom M N where
  toFun := fun x => applySign N.toAbGroup r (f.toFun x)
  map_zero := by rw [f.map_zero, applySign_zero]
  map_add := fun x y => by rw [f.map_add, applySign_add]
  map_neg := fun x => by rw [f.map_neg, applySign_neg]
  map_act := fun a x => by
    rw [f.map_act]
    dsimp only [applySign]; cases r % 2 == 0 with
    | true => rfl
    | false => exact (mod_act_neg N a (f.toFun x)).symm

private def addModHom {A : CommRing} {M N : Mod A} (f g : ModHom M N) : ModHom M N where
  toFun := fun x => N.add (f.toFun x) (g.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero, N.zero_add]
  map_add := fun x y => by
    rw [f.map_add, g.map_add, N.add_assoc, ← N.add_assoc (f.toFun y),
        N.add_comm (f.toFun y) (g.toFun x), N.add_assoc (g.toFun x), ← N.add_assoc]
  map_neg := fun x => by rw [f.map_neg, g.map_neg, ab_neg_add N.toAbGroup]
  map_act := fun a x => by rw [f.map_act, g.map_act, N.act_add]

/-! ## Section 2: Amitsur Differential Recursion and `d ∘ d = 0` -/

private theorem amitsurDiff_zero_eq {A : CommRing} (B : Alg A) (M : Mod A) (m : M.Carrier) :
    (amitsurDiff B M 0).toFun m = @tensorPure A M B.toMod m B.one := by
  change (ModTensor A M B.toMod).add (ModTensor A M B.toMod).zero
    (@tensorPure A M B.toMod m B.one) = @tensorPure A M B.toMod m B.one
  exact (ModTensor A M B.toMod).zero_add _

private theorem amitsurDiff_succ_eq {A : CommRing} (B : Alg A) (M : Mod A) (n : Nat)
    (x : (amitsurObj B M (n + 1)).Carrier) :
    (amitsurDiff B M (n + 1)).toFun x =
      (amitsurObj B M (n + 2)).add
        ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun x)
        (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1)
          ((insertOneRight B (amitsurObj B M (n + 1))).toFun x)) := by
  let G := (amitsurObj B M (n + 2)).toAbGroup
  change G.add
    (abFinSum G (n + 1) (fun i => applySign G i.val ((amitsurCoface B M (n + 1) i.castSucc).toFun x)))
    (applySign G (n + 1) ((amitsurCoface B M (n + 1) (Fin.last (n + 1))).toFun x)) =
    G.add ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun x)
      (applySign G (n + 1) ((insertOneRight B (amitsurObj B M (n + 1))).toFun x))
  have hlast : amitsurCoface B M (n + 1) (Fin.last (n + 1)) =
      insertOneRight B (amitsurObj B M (n + 1)) := by
    unfold amitsurCoface
    exact dif_neg (Nat.lt_irrefl (n + 1))
  rw [hlast]
  congr 1
  -- Show the finite sum of (d_i ⊗ id) equals (d_n ⊗ id) on all x via tensor_eq_of_pure_mod
  let sumHom : ModHom (amitsurObj B M (n + 1)) (amitsurObj B M (n + 2)) :=
    { toFun := fun u => abFinSum G (n + 1) (fun i =>
        applySign G i.val ((amitsurCoface B M (n + 1) i.castSucc).toFun u))
      map_zero := abFinSum_zero G (n + 1) _ (fun i => by
        rw [(amitsurCoface B M (n + 1) i.castSucc).map_zero, applySign_zero])
      map_add := fun u v => by
        rw [← abFinSum_add]
        apply abFinSum_congr; intro i
        rw [(amitsurCoface B M (n + 1) i.castSucc).map_add, applySign_add]
      map_neg := fun u => by
        rw [← abFinSum_neg]
        apply abFinSum_congr; intro i
        rw [(amitsurCoface B M (n + 1) i.castSucc).map_neg, applySign_neg]
      map_act := fun a u => by
        rw [abFinSum_act]
        apply abFinSum_congr; intro i
        rw [(amitsurCoface B M (n + 1) i.castSucc).map_act]
        dsimp only [applySign]; cases i.val % 2 == 0 with
        | true => rfl
        | false => exact (mod_act_neg (amitsurObj B M (n + 2)) a _).symm }
  exact tensor_eq_of_pure_mod sumHom (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod))
    (fun u b => by
      change abFinSum G (n + 1) (fun i =>
        applySign G i.val ((amitsurCoface B M (n + 1) i.castSucc).toFun (@tensorPure A _ B.toMod u b))) =
        @tensorPure A _ B.toMod ((amitsurDiff B M n).toFun u) b
      change _ = @tensorPure A _ B.toMod (abFinSum (amitsurObj B M (n + 1)).toAbGroup (n + 1)
        (fun i => applySign (amitsurObj B M (n + 1)).toAbGroup i.val ((amitsurCoface B M n i).toFun u))) b
      rw [tensorPure_sum_left]
      apply abFinSum_congr; intro i
      have hcast : amitsurCoface B M (n + 1) i.castSucc =
          modTensorMap (amitsurCoface B M n i) (ModHom.id B.toMod) := by
        conv => lhs; unfold amitsurCoface
        exact dif_pos i.isLt
      rw [hcast]
      change applySign G i.val (@tensorPure A _ B.toMod ((amitsurCoface B M n i).toFun u) b) =
        @tensorPure A _ B.toMod (applySign (amitsurObj B M (n + 1)).toAbGroup i.val ((amitsurCoface B M n i).toFun u)) b
      dsimp only [applySign]; cases i.val % 2 == 0 with
      | true => rfl
      | false => exact (tensorPure_neg_left _ b).symm) x

private theorem amitsurDiff_comp_zero {A : CommRing} (B : Alg A) (M : Mod A) :
    ∀ (n : Nat) (x : (amitsurObj B M n).Carrier),
      (amitsurDiff B M (n + 1)).toFun ((amitsurDiff B M n).toFun x) =
        (amitsurObj B M (n + 2)).zero
  | 0, m => by
    rw [amitsurDiff_succ_eq]
    have h0 : (amitsurDiff B M 0).toFun m = @tensorPure A M B.toMod m B.one := amitsurDiff_zero_eq B M m
    erw [h0]
    change (amitsurObj B M 2).add
      (@tensorPure A _ B.toMod ((amitsurDiff B M 0).toFun m) B.one)
      (applySign (amitsurObj B M 2).toAbGroup 1 (@tensorPure A _ B.toMod (@tensorPure A M B.toMod m B.one) B.one)) = _
    erw [h0]
    dsimp only [applySign]
    exact ab_add_right_neg (amitsurObj B M 2).toAbGroup _
  | n + 1, x => by
    let P := amitsurObj B M (n + 3)
    rw [amitsurDiff_succ_eq B M (n + 1), amitsurDiff_succ_eq B M n]
    erw [(modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).map_add,
        (insertOneRight B (amitsurObj B M (n + 2))).map_add,
        applySign_add]
    have hcomp0 : (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).toFun
        ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun x) = P.zero := by
      have h1 : (ModHom.comp (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod))
          (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod))).toFun x =
          (modTensorMap (ModHom.comp (amitsurDiff B M (n + 1)) (amitsurDiff B M n)) (ModHom.id B.toMod)).toFun x := by
        rw [modTensorMap_comp]; rfl
      change (ModHom.comp (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod))
          (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod))).toFun x = P.zero
      rw [h1]
      exact modTensorMap_zero_left _ _ (amitsurDiff_comp_zero B M n) x
    erw [hcomp0, P.zero_add]
    -- Expand (d_{n+1} ⊗ id) applied to (-1)^{n+1} (x ⊗ 1)
    have h1 : (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).toFun
        (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1)
          ((insertOneRight B (amitsurObj B M (n + 1))).toFun x)) =
        applySign P.toAbGroup (n + 1)
          ((insertOneRight B (amitsurObj B M (n + 2))).toFun ((amitsurDiff B M (n + 1)).toFun x)) := by
      erw [applySign_map (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).toAbHom]
      rfl
    erw [h1, amitsurDiff_succ_eq B M n,
        (insertOneRight B (amitsurObj B M (n + 2))).map_add, applySign_add]
    let u := (insertOneRight B (amitsurObj B M (n + 2))).toFun
      ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun x)
    let v := (insertOneRight B (amitsurObj B M (n + 2))).toFun
      ((insertOneRight B (amitsurObj B M (n + 1))).toFun x)
    have hv1 : (insertOneRight B (amitsurObj B M (n + 2))).toFun
        (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1)
          ((insertOneRight B (amitsurObj B M (n + 1))).toFun x)) =
        applySign P.toAbGroup (n + 1) v :=
      applySign_map (insertOneRight B (amitsurObj B M (n + 2))).toAbHom (n + 1) _
    rw [hv1]
    rw [applySign_invol P.toAbGroup (n + 1) v]
    rw [applySign_succ P.toAbGroup (n + 1) u,
        applySign_succ P.toAbGroup (n + 1) (applySign P.toAbGroup (n + 1) v),
        applySign_invol P.toAbGroup (n + 1) v]
    -- Goal: (applySign (n+1) u + v) + (-(applySign (n+1) u) + (-v)) = 0
    erw [P.add_assoc, ← P.add_assoc v, P.add_comm v (P.neg (applySign P.toAbGroup (n + 1) u)),
        P.add_assoc (P.neg (applySign P.toAbGroup (n + 1) u)), ab_add_right_neg P.toAbGroup v,
        P.add_zero, ab_add_right_neg P.toAbGroup]

/-! ## Section 3: Part 1 — Split Amitsur Acyclicity -/

private def secContract {A : CommRing} (B : Alg A) (s : B.Carrier → A.Carrier)
    (hs_add : ∀ b₁ b₂, s (B.add b₁ b₂) = A.add (s b₁) (s b₂))
    (hs_act : ∀ a b, s (B.mul (B.algMap a) b) = A.mul a (s b))
    (N : Mod A) : ModHom (ModTensor A N B.toMod) N where
  toAbHom := @tensorLift A N B.toMod N.toAbGroup (fun x b => N.act (s b) x)
    (fun x₁ x₂ b => N.act_add (s b) x₁ x₂)
    (fun x b₁ b₂ => by rw [hs_add, N.add_act])
    (fun a x b => by change N.act (s b) (N.act a x) = N.act (s (B.mul (B.algMap a) b)) x
                     rw [hs_act, ← N.mul_act, A.mul_comm (s b) a, N.mul_act])
  map_act := fun a u => by
    let F := @tensorLift A N B.toMod N.toAbGroup (fun x b => N.act (s b) x)
      (fun x₁ x₂ b => N.act_add (s b) x₁ x₂)
      (fun x b₁ b₂ => by rw [hs_add, N.add_act])
      (fun a' x b => by change N.act (s b) (N.act a' x) = N.act (s (B.mul (B.algMap a') b)) x
                        rw [hs_act, ← N.mul_act, A.mul_comm (s b) a', N.mul_act])
    let lhsHom : AbHom (TensorAb A N B.toMod) N.toAbGroup :=
      { toFun := fun v => F.toFun ((tensorActHom N B.toMod a).toFun v)
        map_zero := by rw [(tensorActHom N B.toMod a).map_zero, F.map_zero]
        map_add := fun v₁ v₂ => by rw [(tensorActHom N B.toMod a).map_add, F.map_add]
        map_neg := fun v => by rw [(tensorActHom N B.toMod a).map_neg, F.map_neg] }
    let rhsHom : AbHom (TensorAb A N B.toMod) N.toAbGroup :=
      { toFun := fun v => N.act a (F.toFun v)
        map_zero := by rw [F.map_zero, mod_act_zero]
        map_add := fun v₁ v₂ => by rw [F.map_add, N.act_add]
        map_neg := fun v => by rw [F.map_neg, mod_act_neg] }
    exact (tensor_eq_of_pure lhsHom rhsHom (fun x b => by
      change N.act (s b) (N.act a x) = N.act a (N.act (s b) x)
      rw [← N.mul_act, A.mul_comm (s b) a, N.mul_act])).down u

private theorem secContract_natural {A : CommRing} (B : Alg A) (s : B.Carrier → A.Carrier)
    (hs_add : ∀ b₁ b₂, s (B.add b₁ b₂) = A.add (s b₁) (s b₂))
    (hs_act : ∀ a b, s (B.mul (B.algMap a) b) = A.mul a (s b))
    {N₁ N₂ : Mod A} (f : ModHom N₁ N₂) (u : (ModTensor A N₁ B.toMod).Carrier) :
    (secContract B s hs_add hs_act N₂).toFun ((modTensorMap f (ModHom.id B.toMod)).toFun u) =
      f.toFun ((secContract B s hs_add hs_act N₁).toFun u) :=
  tensor_eq_of_pure_mod
    (ModHom.comp (secContract B s hs_add hs_act N₂) (modTensorMap f (ModHom.id B.toMod)))
    (ModHom.comp f (secContract B s hs_add hs_act N₁))
    (fun x b => by
      change N₂.act (s b) (f.toFun x) = f.toFun (N₁.act (s b) x)
      exact (f.map_act (s b) x).symm) u

private theorem part1_split_amitsur (A : CommRing) (B : Alg A) (M : Mod A)
    (hsec : HasAlgSection B) :
    (∃ h : ∀ n : Nat, ModHom (amitsurObj B M (n + 1)) (amitsurObj B M n),
      (∀ m, (h 0).toFun ((amitsurDiff B M 0).toFun m) = m) ∧
      (∀ n x,
        (amitsurObj B M (n + 1)).add
          ((h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun x))
          ((amitsurDiff B M n).toFun ((h n).toFun x)) = x)) ∧
    (∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂) ∧
    (∀ n : Nat, IsModExactAt (amitsurDiff B M n) (amitsurDiff B M (n + 1))) := by
  rcases hsec with ⟨s, hs1, hs_add, hs_act⟩
  let h : ∀ n : Nat, ModHom (amitsurObj B M (n + 1)) (amitsurObj B M n) :=
    fun n => signModHom n (secContract B s hs_add hs_act (amitsurObj B M n))
  have hh0 : ∀ m, (h 0).toFun ((amitsurDiff B M 0).toFun m) = m := fun m => by
    have h0 : (amitsurDiff B M 0).toFun m = @tensorPure A M B.toMod m B.one := amitsurDiff_zero_eq B M m
    rw [h0]
    change M.act (s B.one) m = m
    rw [hs1]; exact M.one_act m
  have hhtpy : ∀ n x,
      (amitsurObj B M (n + 1)).add
        ((h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun x))
        ((amitsurDiff B M n).toFun ((h n).toFun x)) = x := by
    intro n x
    let Q := amitsurObj B M (n + 1)
    have hsucc := amitsurDiff_succ_eq B M n x
    change Q.add ((h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun x))
      ((amitsurDiff B M n).toFun ((h n).toFun x)) = x
    rw [hsucc]
    have hadd := (h (n + 1)).map_add
      ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun x)
      (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1) ((insertOneRight B Q).toFun x))
    rw [hadd]
    have hterm1 : (h (n + 1)).toFun ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun x) =
        Q.neg ((amitsurDiff B M n).toFun ((h n).toFun x)) := by
      change applySign Q.toAbGroup (n + 1)
        ((secContract B s hs_add hs_act Q).toFun ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun x)) = _
      rw [secContract_natural B s hs_add hs_act (amitsurDiff B M n) x,
          applySign_succ Q.toAbGroup n,
          ← applySign_map (amitsurDiff B M n).toAbHom n]
      rfl
    have hterm2 : (h (n + 1)).toFun (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1)
        ((insertOneRight B Q).toFun x)) = x := by
      change applySign Q.toAbGroup (n + 1)
        ((secContract B s hs_add hs_act Q).toFun
          (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1) ((insertOneRight B Q).toFun x))) = x
      erw [applySign_map (secContract B s hs_add hs_act Q).toAbHom (n + 1),
          applySign_invol Q.toAbGroup (n + 1)]
      change Q.act (s B.one) x = x
      rw [hs1, Q.one_act]
    rw [hterm1, hterm2, Q.add_comm (Q.neg _), Q.add_assoc, Q.add_left_neg, Q.add_zero]
  refine ⟨⟨h, hh0, hhtpy⟩, ?_, ?_⟩
  · intro m₁ m₂ heq
    have h1 := congrArg (h 0).toFun heq
    rw [hh0 m₁, hh0 m₂] at h1
    exact h1
  · intro n x
    constructor
    · intro hx
      refine ⟨(h n).toFun x, ?_⟩
      have h1 := hhtpy n x
      rw [hx, (h (n + 1)).map_zero, (amitsurObj B M (n + 1)).zero_add] at h1
      exact h1
    · rintro ⟨l, rfl⟩
      exact amitsurDiff_comp_zero B M n l

/-! ## Section 4: Part 2 — Faithfully Flat Descent -/

private def ZeroMod (A : CommRing) : Mod A where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl
  act := fun _ _ => PUnit.unit
  act_add := fun _ _ _ => rfl
  add_act := fun _ _ _ => rfl
  mul_act := fun _ _ _ => rfl
  one_act := fun _ => rfl

private def zeroToMod {A : CommRing} (M : Mod A) : ModHom (ZeroMod A) M where
  toFun := fun _ => M.zero
  map_zero := rfl
  map_add := fun _ _ => (M.zero_add M.zero).symm
  map_neg := fun _ => (ab_neg_zero M.toAbGroup).symm
  map_act := fun a _ => (mod_act_zero M a).symm

private def modToZero {A : CommRing} (M : Mod A) : ModHom M (ZeroMod A) where
  toFun := fun _ => PUnit.unit
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

private def KerMod {A : CommRing} {M N : Mod A} (f : ModHom M N) : Mod A where
  Carrier := { x : M.Carrier // f.toFun x = N.zero }
  zero := ⟨M.zero, f.map_zero⟩
  add := fun x y => ⟨M.add x.1 y.1, by rw [f.map_add, x.2, y.2, N.zero_add]⟩
  neg := fun x => ⟨M.neg x.1, by rw [f.map_neg, x.2, ab_neg_zero]⟩
  add_assoc := fun x y z => Subtype.ext (M.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (M.zero_add x.1)
  add_zero := fun x => Subtype.ext (M.add_zero x.1)
  add_left_neg := fun x => Subtype.ext (M.add_left_neg x.1)
  add_comm := fun x y => Subtype.ext (M.add_comm x.1 y.1)
  act := fun a x => ⟨M.act a x.1, by rw [f.map_act, x.2, mod_act_zero]⟩
  act_add := fun a x y => Subtype.ext (M.act_add a x.1 y.1)
  add_act := fun a b x => Subtype.ext (M.add_act a b x.1)
  mul_act := fun a b x => Subtype.ext (M.mul_act a b x.1)
  one_act := fun x => Subtype.ext (M.one_act x.1)

private def kerIncl {A : CommRing} {M N : Mod A} (f : ModHom M N) : ModHom (KerMod f) M where
  toFun := fun x => x.1
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

private def CokerRel {A : CommRing} {L M : Mod A} (f : ModHom L M) (x y : M.Carrier) : Prop :=
  ∃ l : L.Carrier, f.toFun l = M.add x (M.neg y)

private def CokerMod {A : CommRing} {L M : Mod A} (f : ModHom L M) : Mod A where
  Carrier := Quot (CokerRel f)
  zero := Quot.mk _ M.zero
  add := quotLift2 (fun x y => Quot.mk _ (M.add x y))
    (fun a b₁ b₂ ⟨l, hl⟩ => Quot.sound ⟨l, by
      rw [hl, ab_neg_add M.toAbGroup, M.add_assoc, ← M.add_assoc b₁,
          M.add_comm b₁ (M.neg a), ← M.add_assoc a (M.add (M.neg a) b₁),
          ← M.add_assoc a (M.neg a), ab_add_right_neg M.toAbGroup, M.zero_add]⟩)
    (fun a₁ a₂ b ⟨l, hl⟩ => Quot.sound ⟨l, by
      rw [hl, ab_neg_add M.toAbGroup, M.add_assoc, ← M.add_assoc b,
          M.add_comm b (M.neg a₂), M.add_assoc (M.neg a₂), ab_add_right_neg M.toAbGroup,
          M.add_zero]⟩)
  neg := Quot.lift (fun x => Quot.mk _ (M.neg x)) (fun x y ⟨l, hl⟩ =>
    Quot.sound ⟨L.neg l, by
      rw [f.map_neg, hl, ab_neg_add M.toAbGroup, ab_neg_neg M.toAbGroup]⟩)
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (Quot.mk _) (M.add_assoc x y z)
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.zero_add x)
  add_zero := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.add_zero x)
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.add_left_neg x)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) (M.add_comm x y)
  act := fun r => Quot.lift (fun x => Quot.mk _ (M.act r x)) (fun x y ⟨l, hl⟩ =>
    Quot.sound ⟨L.act r l, by
      rw [f.map_act, hl, M.act_add, mod_act_neg]⟩)
  act_add := fun r a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) (M.act_add r x y)
  add_act := fun r s a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.add_act r s x)
  mul_act := fun r s a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.mul_act r s x)
  one_act := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.one_act x)

private def cokerProj {A : CommRing} {L M : Mod A} (f : ModHom L M) : ModHom M (CokerMod f) where
  toFun := Quot.mk _
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

private theorem cokerProj_eq_zero_iff {A : CommRing} {L M : Mod A} (f : ModHom L M) (x : M.Carrier) :
    (cokerProj f).toFun x = (CokerMod f).zero ↔ ∃ l : L.Carrier, f.toFun l = x := by
  constructor
  · intro h
    -- Use the canonical quotient by equivalence relation: CokerRel is already an equivalence relation!
    let R : M.Carrier → M.Carrier → Prop := CokerRel f
    have hrefl : ∀ u, R u u := fun u => ⟨L.zero, by rw [f.map_zero, ab_add_right_neg M.toAbGroup]⟩
    have hsymm : ∀ u v, R u v → R v u := fun u v ⟨l, hl⟩ =>
      ⟨L.neg l, by rw [f.map_neg, hl, ab_neg_add M.toAbGroup, ab_neg_neg M.toAbGroup, M.add_comm]⟩
    have htrans : ∀ u v w, R u v → R v w → R u w := fun u v w ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ =>
      ⟨L.add l₁ l₂, by
        rw [f.map_add, hl₁, hl₂, M.add_assoc, ← M.add_assoc (M.neg v), M.add_left_neg, M.zero_add]⟩
    have hrel : R x M.zero := by
      let P : (CokerMod f).Carrier → Prop :=
        Quot.lift (fun u => R u M.zero) (fun u v huv => propext ⟨fun hu => htrans v u M.zero (hsymm u v huv) hu,
          fun hv => htrans u v M.zero huv hv⟩)
      have h0 : P (CokerMod f).zero := hrefl M.zero
      have hx : P ((cokerProj f).toFun x) := h.symm ▸ h0
      exact hx
    rcases hrel with ⟨l, hl⟩
    rw [ab_neg_zero M.toAbGroup, M.add_zero] at hl
    exact ⟨l, hl⟩
  · intro ⟨l, hl⟩
    apply Quot.sound
    exact ⟨l, by rw [ab_neg_zero M.toAbGroup, M.add_zero, hl]⟩

private theorem ff_reflect_inj {A : CommRing} (B : Alg A) (hff : IsFaithfullyFlat B)
    {M N : Mod A} (f : ModHom M N)
    (hinj : ∀ u v, (modTensorMap f (ModHom.id B.toMod)).toFun u =
                   (modTensorMap f (ModHom.id B.toMod)).toFun v → u = v) :
    ∀ x y, f.toFun x = f.toFun y → x = y := by
  intro x y hxy
  have hdiff : f.toFun (M.add x (M.neg y)) = N.zero := by
    rw [f.map_add, f.map_neg, hxy, ab_add_right_neg N.toAbGroup]
  let K := KerMod f
  have hex1 : IsModExactAt (zeroToMod K) (kerIncl f) := fun k =>
    ⟨fun hk => ⟨PUnit.unit, Subtype.ext hk.symm⟩, fun ⟨_, hl⟩ => by rw [← hl]; rfl⟩
  have hex2 : IsModExactAt (kerIncl f) f := fun m =>
    ⟨fun hm => ⟨⟨m, hm⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; exact k.2⟩
  have hex1B := hff.1 (zeroToMod K) (kerIncl f) hex1
  have hex2B := hff.1 (kerIncl f) f hex2
  have hK0 : IsZeroMod (ModTensor A K B.toMod) := by
    intro u
    have hfu : (modTensorMap f (ModHom.id B.toMod)).toFun ((modTensorMap (kerIncl f) (ModHom.id B.toMod)).toFun u) =
        (ModTensor A N B.toMod).zero := (hex2B _).2 ⟨u, rfl⟩
    have h0 := (modTensorMap f (ModHom.id B.toMod)).map_zero
    have hku : (modTensorMap (kerIncl f) (ModHom.id B.toMod)).toFun u = (ModTensor A M B.toMod).zero :=
      hinj _ _ (hfu.trans h0.symm)
    rcases (hex1B u).1 hku with ⟨z, hz⟩
    rw [← hz]
    exact modTensorMap_zero_left (zeroToMod K) (ModHom.id B.toMod) (fun _ => rfl) z
  have hKz : IsZeroMod K := hff.2 K hK0
  have hval : (⟨M.add x (M.neg y), hdiff⟩ : K.Carrier) = K.zero := hKz _
  exact ab_eq_of_add_neg_zero M.toAbGroup (congrArg Subtype.val hval)

private theorem ff_reflect_exact {A : CommRing} (B : Alg A) (hff : IsFaithfullyFlat B)
    {L M N : Mod A} (f : ModHom L M) (g : ModHom M N)
    (hcomp : ∀ l, g.toFun (f.toFun l) = N.zero)
    (hexB : IsModExactAt (modTensorMap f (ModHom.id B.toMod)) (modTensorMap g (ModHom.id B.toMod))) :
    IsModExactAt f g := by
  let K := KerMod g
  let f' : ModHom L K :=
    { toFun := fun l => ⟨f.toFun l, hcomp l⟩
      map_zero := Subtype.ext f.map_zero
      map_add := fun x y => Subtype.ext (f.map_add x y)
      map_neg := fun x => Subtype.ext (f.map_neg x)
      map_act := fun a x => Subtype.ext (f.map_act a x) }
  let H := CokerMod f'
  have hex_K_inj : IsModExactAt (zeroToMod K) (kerIncl g) := fun k =>
    ⟨fun hk => ⟨PUnit.unit, Subtype.ext hk.symm⟩, fun ⟨_, hl⟩ => by rw [← hl]; rfl⟩
  have hex_K_exact : IsModExactAt (kerIncl g) g := fun m =>
    ⟨fun hm => ⟨⟨m, hm⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; exact k.2⟩
  have hex_H_exact : IsModExactAt f' (cokerProj f') := fun k =>
    ⟨fun hk => (cokerProj_eq_zero_iff f' k).1 hk,
     fun ⟨l, hl⟩ => (cokerProj_eq_zero_iff f' k).2 ⟨l, hl⟩⟩
  have hex_H_surj : IsModExactAt (cokerProj f') (modToZero H) := fun q =>
    ⟨fun _ => by induction q using Quot.ind with | _ k => exact ⟨k, rfl⟩, fun _ => rfl⟩
  have hKB_inj := hff.1 (zeroToMod K) (kerIncl g) hex_K_inj
  have hKB_ex := hff.1 (kerIncl g) g hex_K_exact
  have hHB_ex := hff.1 f' (cokerProj f') hex_H_exact
  have hHB_surj := hff.1 (cokerProj f') (modToZero H) hex_H_surj
  have hHB0 : IsZeroMod (ModTensor A H B.toMod) := by
    intro w
    have hw0 : (modTensorMap (modToZero H) (ModHom.id B.toMod)).toFun w =
        (ModTensor A (ZeroMod A) B.toMod).zero :=
      modTensorMap_zero_left (modToZero H) (ModHom.id B.toMod) (fun _ => rfl) w
    rcases (hHB_surj w).1 hw0 with ⟨u, hu⟩
    rw [← hu]
    have hgu : (modTensorMap g (ModHom.id B.toMod)).toFun ((modTensorMap (kerIncl g) (ModHom.id B.toMod)).toFun u) =
        (ModTensor A N B.toMod).zero := (hKB_ex _).2 ⟨u, rfl⟩
    rcases (hexB _).1 hgu with ⟨v, hv⟩
    have hfact : ModHom.comp (kerIncl g) f' = f := modHom_ext (fun _ => rfl)
    have hfv : (modTensorMap (kerIncl g) (ModHom.id B.toMod)).toFun
        ((modTensorMap f' (ModHom.id B.toMod)).toFun v) =
        (modTensorMap (kerIncl g) (ModHom.id B.toMod)).toFun u := by
      have hcomp' := modTensorMap_comp (kerIncl g) f' (ModHom.id B.toMod) (ModHom.id B.toMod)
      have h1 : (ModHom.comp (modTensorMap (kerIncl g) (ModHom.id B.toMod))
          (modTensorMap f' (ModHom.id B.toMod))).toFun v =
          (modTensorMap f (ModHom.id B.toMod)).toFun v := by
        rw [hcomp', hfact]; rfl
      exact h1.trans hv
    have hdiff0 : (modTensorMap (kerIncl g) (ModHom.id B.toMod)).toFun
        ((ModTensor A K B.toMod).add u ((ModTensor A K B.toMod).neg
          ((modTensorMap f' (ModHom.id B.toMod)).toFun v))) = (ModTensor A M B.toMod).zero := by
      rw [(modTensorMap (kerIncl g) (ModHom.id B.toMod)).map_add,
          (modTensorMap (kerIncl g) (ModHom.id B.toMod)).map_neg, hfv,
          ab_add_right_neg (ModTensor A M B.toMod).toAbGroup]
    rcases (hKB_inj _).1 hdiff0 with ⟨z, hz⟩
    have hzero : (ModTensor A K B.toMod).add u ((ModTensor A K B.toMod).neg
        ((modTensorMap f' (ModHom.id B.toMod)).toFun v)) = (ModTensor A K B.toMod).zero := by
      rw [← hz]
      exact modTensorMap_zero_left (zeroToMod K) (ModHom.id B.toMod) (fun _ => rfl) z
    have hu_eq : u = (modTensorMap f' (ModHom.id B.toMod)).toFun v :=
      ab_eq_of_add_neg_zero (ModTensor A K B.toMod).toAbGroup hzero
    rw [hu_eq]
    exact (hHB_ex _).2 ⟨v, rfl⟩
  have hH0 : IsZeroMod H := hff.2 H hHB0
  intro m
  constructor
  · intro hm
    have hk0 : (cokerProj f').toFun ⟨m, hm⟩ = H.zero := hH0 _
    rcases (cokerProj_eq_zero_iff f' ⟨m, hm⟩).1 hk0 with ⟨l, hl⟩
    exact ⟨l, congrArg Subtype.val hl⟩
  · rintro ⟨l, rfl⟩
    exact hcomp l

private def mulRightB {A : CommRing} (B : Alg A) (N : Mod A) (b : B.Carrier) :
    ModHom (ModTensor A N B.toMod) (ModTensor A N B.toMod) where
  toAbHom := @tensorLift A N B.toMod (TensorAb A N B.toMod)
    (fun x b' => @tensorPure A N B.toMod x (B.mul b' b))
    (fun x₁ x₂ b' => Quot.sound (AbCong.rel (@TensorRel.add_left A N B.toMod x₁ x₂ (B.mul b' b))))
    (fun x b₁ b₂ => by
      change @tensorPure A N B.toMod x (B.mul (B.add b₁ b₂) b) = _
      rw [B.right_distrib]
      exact Quot.sound (AbCong.rel (@TensorRel.add_right A N B.toMod x (B.mul b₁ b) (B.mul b₂ b))))
    (fun a x b' => by
      change @tensorPure A N B.toMod (N.act a x) (B.mul b' b) =
        @tensorPure A N B.toMod x (B.mul (B.mul (B.algMap a) b') b)
      rw [B.mul_assoc]
      exact Quot.sound (AbCong.rel (@TensorRel.act_mid A N B.toMod a x (B.mul b' b))))
  map_act := fun a u => by
    let F := @tensorLift A N B.toMod (TensorAb A N B.toMod)
      (fun x b' => @tensorPure A N B.toMod x (B.mul b' b))
      (fun x₁ x₂ b' => Quot.sound (AbCong.rel (@TensorRel.add_left A N B.toMod x₁ x₂ (B.mul b' b))))
      (fun x b₁ b₂ => by
        change @tensorPure A N B.toMod x (B.mul (B.add b₁ b₂) b) = _
        rw [B.right_distrib]
        exact Quot.sound (AbCong.rel (@TensorRel.add_right A N B.toMod x (B.mul b₁ b) (B.mul b₂ b))))
      (fun a' x b' => by
        change @tensorPure A N B.toMod (N.act a' x) (B.mul b' b) =
          @tensorPure A N B.toMod x (B.mul (B.mul (B.algMap a') b') b)
        rw [B.mul_assoc]
        exact Quot.sound (AbCong.rel (@TensorRel.act_mid A N B.toMod a' x (B.mul b' b))))
    let lhsHom : AbHom (TensorAb A N B.toMod) (TensorAb A N B.toMod) :=
      { toFun := fun v => F.toFun ((tensorActHom N B.toMod a).toFun v)
        map_zero := by rw [(tensorActHom N B.toMod a).map_zero, F.map_zero]
        map_add := fun v₁ v₂ => by rw [(tensorActHom N B.toMod a).map_add, F.map_add]
        map_neg := fun v => by rw [(tensorActHom N B.toMod a).map_neg, F.map_neg] }
    let rhsHom : AbHom (TensorAb A N B.toMod) (TensorAb A N B.toMod) :=
      { toFun := fun v => (tensorActHom N B.toMod a).toFun (F.toFun v)
        map_zero := by rw [F.map_zero, (tensorActHom N B.toMod a).map_zero]
        map_add := fun v₁ v₂ => by rw [F.map_add, (tensorActHom N B.toMod a).map_add]
        map_neg := fun v => by rw [F.map_neg, (tensorActHom N B.toMod a).map_neg] }
    exact (tensor_eq_of_pure lhsHom rhsHom (fun _ _ => rfl)).down u

private def mulContract {A : CommRing} (B : Alg A) (N : Mod A) :
    ModHom (ModTensor A (ModTensor A N B.toMod) B.toMod) (ModTensor A N B.toMod) where
  toAbHom := @tensorLift A (ModTensor A N B.toMod) B.toMod (TensorAb A N B.toMod)
    (fun u b => (mulRightB B N b).toFun u)
    (fun u₁ u₂ b => (mulRightB B N b).map_add u₁ u₂)
    (fun u b₁ b₂ =>
      (tensor_eq_of_pure (mulRightB B N (B.add b₁ b₂)).toAbHom
        (addModHom (mulRightB B N b₁) (mulRightB B N b₂)).toAbHom (fun x b' => by
          change @tensorPure A N B.toMod x (B.mul b' (B.add b₁ b₂)) =
            (TensorAb A N B.toMod).add (@tensorPure A N B.toMod x (B.mul b' b₁))
              (@tensorPure A N B.toMod x (B.mul b' b₂))
          rw [B.left_distrib]
          exact Quot.sound (AbCong.rel (@TensorRel.add_right A N B.toMod x (B.mul b' b₁) (B.mul b' b₂))))).down u)
    (fun a u b =>
      (tensor_eq_of_pure
        { toFun := fun v => (mulRightB B N b).toFun ((tensorActHom N B.toMod a).toFun v)
          map_zero := by erw [(tensorActHom N B.toMod a).map_zero]; exact (mulRightB B N b).map_zero
          map_add := fun v₁ v₂ => by erw [(tensorActHom N B.toMod a).map_add, (mulRightB B N b).map_add]
          map_neg := fun v => by erw [(tensorActHom N B.toMod a).map_neg, (mulRightB B N b).map_neg] }
        (mulRightB B N (B.mul (B.algMap a) b)).toAbHom
        (fun x b' => by
          change @tensorPure A N B.toMod (N.act a x) (B.mul b' b) =
            @tensorPure A N B.toMod x (B.mul b' (B.mul (B.algMap a) b))
          rw [← B.mul_assoc, B.mul_comm b' (B.algMap a), B.mul_assoc]
          exact Quot.sound (AbCong.rel (@TensorRel.act_mid A N B.toMod a x (B.mul b' b))))).down u)
  map_act := fun a w => by
    let F := @tensorLift A (ModTensor A N B.toMod) B.toMod (TensorAb A N B.toMod)
      (fun u b => (mulRightB B N b).toFun u)
      (fun u₁ u₂ b => (mulRightB B N b).map_add u₁ u₂)
      (fun u b₁ b₂ =>
        (tensor_eq_of_pure (mulRightB B N (B.add b₁ b₂)).toAbHom
          (addModHom (mulRightB B N b₁) (mulRightB B N b₂)).toAbHom (fun x b' => by
            change @tensorPure A N B.toMod x (B.mul b' (B.add b₁ b₂)) =
              (TensorAb A N B.toMod).add (@tensorPure A N B.toMod x (B.mul b' b₁))
                (@tensorPure A N B.toMod x (B.mul b' b₂))
            rw [B.left_distrib]
            exact Quot.sound (AbCong.rel (@TensorRel.add_right A N B.toMod x (B.mul b' b₁) (B.mul b' b₂))))).down u)
      (fun a' u b =>
        (tensor_eq_of_pure
          { toFun := fun v => (mulRightB B N b).toFun ((tensorActHom N B.toMod a').toFun v)
            map_zero := by erw [(tensorActHom N B.toMod a').map_zero]; exact (mulRightB B N b).map_zero
            map_add := fun v₁ v₂ => by erw [(tensorActHom N B.toMod a').map_add, (mulRightB B N b).map_add]
            map_neg := fun v => by erw [(tensorActHom N B.toMod a').map_neg, (mulRightB B N b).map_neg] }
          (mulRightB B N (B.mul (B.algMap a') b)).toAbHom
          (fun x b' => by
            change @tensorPure A N B.toMod (N.act a' x) (B.mul b' b) =
              @tensorPure A N B.toMod x (B.mul b' (B.mul (B.algMap a') b))
            rw [← B.mul_assoc, B.mul_comm b' (B.algMap a'), B.mul_assoc]
            exact Quot.sound (AbCong.rel (@TensorRel.act_mid A N B.toMod a' x (B.mul b' b))))).down u)
    let lhsHom : AbHom (TensorAb A (ModTensor A N B.toMod) B.toMod) (TensorAb A N B.toMod) :=
      { toFun := fun v => F.toFun ((tensorActHom (ModTensor A N B.toMod) B.toMod a).toFun v)
        map_zero := by rw [(tensorActHom (ModTensor A N B.toMod) B.toMod a).map_zero, F.map_zero]
        map_add := fun v₁ v₂ => by rw [(tensorActHom (ModTensor A N B.toMod) B.toMod a).map_add, F.map_add]
        map_neg := fun v => by rw [(tensorActHom (ModTensor A N B.toMod) B.toMod a).map_neg, F.map_neg] }
    let rhsHom : AbHom (TensorAb A (ModTensor A N B.toMod) B.toMod) (TensorAb A N B.toMod) :=
      { toFun := fun v => (tensorActHom N B.toMod a).toFun (F.toFun v)
        map_zero := by rw [F.map_zero, (tensorActHom N B.toMod a).map_zero]
        map_add := fun v₁ v₂ => by rw [F.map_add, (tensorActHom N B.toMod a).map_add]
        map_neg := fun v => by rw [F.map_neg, (tensorActHom N B.toMod a).map_neg] }
    exact (tensor_eq_of_pure lhsHom rhsHom (fun u b => (mulRightB B N b).map_act a u)).down w

private theorem mulContract_insertOneRight_tensor {A : CommRing} (B : Alg A) (N : Mod A)
    (u : (ModTensor A N B.toMod).Carrier) :
    (mulContract B N).toFun ((modTensorMap (insertOneRight B N) (ModHom.id B.toMod)).toFun u) = u :=
  tensor_eq_of_pure_mod
    (ModHom.comp (mulContract B N) (modTensorMap (insertOneRight B N) (ModHom.id B.toMod)))
    (ModHom.id (ModTensor A N B.toMod))
    (fun x b => by
      change (mulRightB B N b).toFun (@tensorPure A N B.toMod x B.one) = @tensorPure A N B.toMod x b
      change @tensorPure A N B.toMod x (B.mul B.one b) = @tensorPure A N B.toMod x b
      rw [B.one_mul]) u

private theorem mulContract_natural {A : CommRing} (B : Alg A) {N₁ N₂ : Mod A} (f : ModHom N₁ N₂)
    (w : (ModTensor A (ModTensor A N₁ B.toMod) B.toMod).Carrier) :
    (mulContract B N₂).toFun ((modTensorMap (modTensorMap f (ModHom.id B.toMod)) (ModHom.id B.toMod)).toFun w) =
      (modTensorMap f (ModHom.id B.toMod)).toFun ((mulContract B N₁).toFun w) :=
  tensor_eq_of_pure_mod
    (ModHom.comp (mulContract B N₂) (modTensorMap (modTensorMap f (ModHom.id B.toMod)) (ModHom.id B.toMod)))
    (ModHom.comp (modTensorMap f (ModHom.id B.toMod)) (mulContract B N₁))
    (fun u b =>
      tensor_eq_of_pure_mod
        (ModHom.comp (mulRightB B N₂ b) (modTensorMap f (ModHom.id B.toMod)))
        (ModHom.comp (modTensorMap f (ModHom.id B.toMod)) (mulRightB B N₁ b))
        (fun x b' => by rfl) u) w

private theorem amitsur_tensorB_exact {A : CommRing} (B : Alg A) (M : Mod A) :
    (∀ u v, (modTensorMap (amitsurDiff B M 0) (ModHom.id B.toMod)).toFun u =
            (modTensorMap (amitsurDiff B M 0) (ModHom.id B.toMod)).toFun v → u = v) ∧
    (∀ n : Nat, IsModExactAt
      (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod))
      (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod))) := by
  let k : ∀ n : Nat, ModHom (amitsurObj B M (n + 2)) (amitsurObj B M (n + 1)) :=
    fun n => signModHom n (mulContract B (amitsurObj B M n))
  have hk0 : ∀ u, (k 0).toFun ((modTensorMap (amitsurDiff B M 0) (ModHom.id B.toMod)).toFun u) = u := by
    intro u
    have hd0 : amitsurDiff B M 0 = insertOneRight B M := modHom_ext (amitsurDiff_zero_eq B M)
    rw [hd0]
    exact mulContract_insertOneRight_tensor B M u
  have hk_htpy : ∀ n u,
      (amitsurObj B M (n + 2)).add
        ((k (n + 1)).toFun ((modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).toFun u))
        ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun ((k n).toFun u)) = u := by
    intro n u
    let Q := amitsurObj B M (n + 2)
    have hdecomp : modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod) =
        addModHom
          (modTensorMap (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)) (ModHom.id B.toMod))
          (signModHom (n + 1) (modTensorMap (insertOneRight B (amitsurObj B M (n + 1))) (ModHom.id B.toMod))) := by
      apply modHom_ext
      exact tensor_eq_of_pure_mod _ _ (fun x b => by
        have hsucc := amitsurDiff_succ_eq B M n x
        change @tensorPure A (amitsurObj B M (n + 2)) B.toMod ((amitsurDiff B M (n + 1)).toFun x) b = _
        rw [hsucc]
        have hadd := @tensorPure_add_left A (amitsurObj B M (n + 2)) B.toMod
          ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun x)
          (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1) ((insertOneRight B (amitsurObj B M (n + 1))).toFun x))
          b
        rw [hadd]
        dsimp only [addModHom, signModHom]
        congr 1
        dsimp only [applySign]; cases (n + 1) % 2 == 0 with
        | true => rfl
        | false => exact @tensorPure_neg_left A (amitsurObj B M (n + 2)) B.toMod _ b)
    rw [hdecomp]
    have hadd := (k (n + 1)).map_add
      ((modTensorMap (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)) (ModHom.id B.toMod)).toFun u)
      ((signModHom (n + 1) (modTensorMap (insertOneRight B (amitsurObj B M (n + 1))) (ModHom.id B.toMod))).toFun u)
    change Q.add ((k (n + 1)).toFun ((amitsurObj B M (n + 3)).add _ _))
      ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun ((k n).toFun u)) = u
    erw [hadd]
    have hterm1 : (k (n + 1)).toFun
        ((modTensorMap (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)) (ModHom.id B.toMod)).toFun u) =
        Q.neg ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun ((k n).toFun u)) := by
      change applySign Q.toAbGroup (n + 1)
        ((mulContract B (amitsurObj B M (n + 1))).toFun
          ((modTensorMap (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)) (ModHom.id B.toMod)).toFun u)) = _
      erw [mulContract_natural B (amitsurDiff B M n) u,
          applySign_succ Q.toAbGroup n,
          ← applySign_map (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toAbHom n]
      rfl
    have hterm2 : (k (n + 1)).toFun
        ((signModHom (n + 1) (modTensorMap (insertOneRight B (amitsurObj B M (n + 1))) (ModHom.id B.toMod))).toFun u) = u := by
      change applySign Q.toAbGroup (n + 1)
        ((mulContract B (amitsurObj B M (n + 1))).toFun
          (applySign (amitsurObj B M (n + 3)).toAbGroup (n + 1)
            ((modTensorMap (insertOneRight B (amitsurObj B M (n + 1))) (ModHom.id B.toMod)).toFun u))) = u
      erw [applySign_map (mulContract B (amitsurObj B M (n + 1))).toAbHom (n + 1),
          applySign_invol Q.toAbGroup (n + 1),
          mulContract_insertOneRight_tensor B (amitsurObj B M (n + 1)) u]
    erw [hterm1, hterm2, Q.add_comm (Q.neg _), Q.add_assoc, Q.add_left_neg, Q.add_zero]
  refine ⟨?_, ?_⟩
  · intro u v heq
    have h1 := congrArg (k 0).toFun heq
    rw [hk0 u, hk0 v] at h1
    exact h1
  · intro n u
    constructor
    · intro hu
      refine ⟨(k n).toFun u, ?_⟩
      have h1 := hk_htpy n u
      erw [hu, (k (n + 1)).map_zero, (amitsurObj B M (n + 2)).zero_add] at h1
      exact h1
    · rintro ⟨w, rfl⟩
      have h1 : (ModHom.comp (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod))
          (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod))).toFun w =
          (modTensorMap (ModHom.comp (amitsurDiff B M (n + 1)) (amitsurDiff B M n)) (ModHom.id B.toMod)).toFun w := by
        rw [modTensorMap_comp]; rfl
      change (ModHom.comp (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod))
          (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod))).toFun w = _
      rw [h1]
      exact modTensorMap_zero_left _ _ (amitsurDiff_comp_zero B M n) w

private theorem part2_ff_descent (A : CommRing) (B : Alg A) (hff : IsFaithfullyFlat B) :
    (∀ (M : Mod A),
      (∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂) ∧
      (∀ n : Nat, IsModExactAt (amitsurDiff B M n) (amitsurDiff B M (n + 1)))) ∧
    (∀ (M N : Mod A) (g : ModHom (ModTensor A M B.toMod) (ModTensor A N B.toMod)),
      IsBLinear g →
      (∀ m : M.Carrier,
        (amitsurCoface B N 1 ⟨0, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one)) =
        (amitsurCoface B N 1 ⟨1, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one))) →
      ∃ f : ModHom M N, modTensorMap f (ModHom.id B.toMod) = g ∧
        ∀ f' : ModHom M N, modTensorMap f' (ModHom.id B.toMod) = g → f' = f) := by
  have hamit : ∀ (M : Mod A),
      (∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂) ∧
      (∀ n : Nat, IsModExactAt (amitsurDiff B M n) (amitsurDiff B M (n + 1))) := fun M => by
    have hB := amitsur_tensorB_exact B M
    exact ⟨ff_reflect_inj B hff (amitsurDiff B M 0) hB.1,
           fun n => ff_reflect_exact B hff (amitsurDiff B M n) (amitsurDiff B M (n + 1))
             (amitsurDiff_comp_zero B M n) (hB.2 n)⟩
  refine ⟨hamit, ?_⟩
  intro M N g hBlin hdesc
  have hexN := (hamit N).2 0
  have hinjN := (hamit N).1
  have hexist : ∀ m : M.Carrier, ∃ n : N.Carrier,
      (amitsurDiff B N 0).toFun n = g.toFun (@tensorPure A M B.toMod m B.one) := by
    intro m
    apply (hexN _).1
    have hy := hdesc m
    let G := (amitsurObj B N 2).toAbGroup
    change G.add (G.add G.zero ((amitsurCoface B N 1 ⟨0, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one))))
      (G.neg ((amitsurCoface B N 1 ⟨1, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one)))) = G.zero
    rw [G.zero_add, hy, ab_add_right_neg G]
  let fFun : M.Carrier → N.Carrier := fun m => Classical.choose (hexist m)
  have hf_spec : ∀ m, (amitsurDiff B N 0).toFun (fFun m) = g.toFun (@tensorPure A M B.toMod m B.one) :=
    fun m => Classical.choose_spec (hexist m)
  let f : ModHom M N :=
    { toFun := fFun
      map_zero := hinjN _ _ (by
        rw [hf_spec]
        have h0 : @tensorPure A M B.toMod M.zero B.one = (ModTensor A M B.toMod).zero :=
          @tensorPure_zero_left A M B.toMod B.one
        erw [h0, g.map_zero]
        exact (amitsurDiff B N 0).map_zero.symm)
      map_add := fun m₁ m₂ => hinjN _ _ (by
        rw [hf_spec]
        have ha : @tensorPure A M B.toMod (M.add m₁ m₂) B.one =
            (ModTensor A M B.toMod).add (@tensorPure A M B.toMod m₁ B.one) (@tensorPure A M B.toMod m₂ B.one) :=
          @tensorPure_add_left A M B.toMod m₁ m₂ B.one
        erw [ha, g.map_add, ← hf_spec m₁, ← hf_spec m₂]
        exact ((amitsurDiff B N 0).map_add (fFun m₁) (fFun m₂)).symm)
      map_neg := fun m => hinjN _ _ (by
        rw [hf_spec]
        have hn : @tensorPure A M B.toMod (M.neg m) B.one =
            (ModTensor A M B.toMod).neg (@tensorPure A M B.toMod m B.one) :=
          @tensorPure_neg_left A M B.toMod m B.one
        erw [hn, g.map_neg, ← hf_spec m]
        exact ((amitsurDiff B N 0).map_neg (fFun m)).symm)
      map_act := fun a m => hinjN _ _ (by
        rw [hf_spec]
        have hact : @tensorPure A M B.toMod (M.act a m) B.one =
            (ModTensor A M B.toMod).act a (@tensorPure A M B.toMod m B.one) := rfl
        erw [hact, g.map_act, ← hf_spec m]
        exact ((amitsurDiff B N 0).map_act a (fFun m)).symm) }
  refine ⟨f, ?_, ?_⟩
  · apply modHom_ext
    exact tensor_eq_of_pure_mod (modTensorMap f (ModHom.id B.toMod)) g (fun m b => by
      have h1 := hBlin b m B.one
      rw [B.mul_one] at h1
      rw [h1, ← hf_spec m, amitsurDiff_zero_eq]
      change @tensorPure A N B.toMod (fFun m) b = @tensorPure A N B.toMod (fFun m) (B.mul b B.one)
      rw [B.mul_one])
  · intro f' hf'
    apply modHom_ext; intro m
    apply hinjN
    rw [hf_spec m, amitsurDiff_zero_eq]
    have h1 := congrArg (fun φ : ModHom (ModTensor A M B.toMod) (ModTensor A N B.toMod) =>
      φ.toFun (@tensorPure A M B.toMod m B.one)) hf'
    exact h1

/-! ## Section 5: Single Localization Tensor Isomorphism and Flatness -/

private theorem locMod_sound {A : CommRing} {g : A.Carrier} {M : Mod A}
    {p q : M.Carrier × Nat} (t : Nat)
    (h : M.act (ringPow A g t) (M.add (M.act (ringPow A g q.2) p.1) (M.neg (M.act (ringPow A g p.2) q.1))) = M.zero) :
    (Quot.mk (LocModRel A g M) p : (LocMod A g M).Carrier) = Quot.mk (LocModRel A g M) q :=
  Quot.sound ⟨t, h⟩

private theorem locMod_eq_iff {A : CommRing} (g : A.Carrier) (M : Mod A) (p q : M.Carrier × Nat) :
    (Quot.mk (LocModRel A g M) p : (LocMod A g M).Carrier) = Quot.mk (LocModRel A g M) q ↔
      LocModRel A g M p q := by
  constructor
  · intro heq
    have hrefl : ∀ x : M.Carrier × Nat, LocModRel A g M x x := fun x =>
      ⟨0, by rw [ab_add_right_neg M.toAbGroup, mod_act_zero]⟩
    have hsymm : ∀ x y, LocModRel A g M x y → LocModRel A g M y x := fun x y ⟨t, ht⟩ =>
      ⟨t, by
        have hneg := congrArg M.neg ht
        rw [ab_neg_zero M.toAbGroup, ← mod_act_neg, ab_neg_add M.toAbGroup, ab_neg_neg M.toAbGroup, M.add_comm] at hneg
        exact hneg⟩
    have htrans : ∀ x y z, LocModRel A g M x y → LocModRel A g M y z → LocModRel A g M x z :=
      fun x y z ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ => by
        refine ⟨t₁ + t₂ + y.2, ?_⟩
        have h1 : M.act (A.mul (ringPow A g (t₂ + z.2)) (ringPow A g t₁))
            (M.add (M.act (ringPow A g y.2) x.1) (M.neg (M.act (ringPow A g x.2) y.1))) = M.zero := by
          rw [M.mul_act, ht₁, mod_act_zero]
        have h2 : M.act (A.mul (ringPow A g (t₁ + x.2)) (ringPow A g t₂))
            (M.add (M.act (ringPow A g z.2) y.1) (M.neg (M.act (ringPow A g y.2) z.1))) = M.zero := by
          rw [M.mul_act, ht₂, mod_act_zero]
        have hsum : M.add
            (M.act (A.mul (ringPow A g (t₂ + z.2)) (ringPow A g t₁))
              (M.add (M.act (ringPow A g y.2) x.1) (M.neg (M.act (ringPow A g x.2) y.1))))
            (M.act (A.mul (ringPow A g (t₁ + x.2)) (ringPow A g t₂))
              (M.add (M.act (ringPow A g z.2) y.1) (M.neg (M.act (ringPow A g y.2) z.1)))) = M.zero := by
          rw [h1, h2, M.zero_add]
        have hexpand : M.add
            (M.act (A.mul (ringPow A g (t₂ + z.2)) (ringPow A g t₁))
              (M.add (M.act (ringPow A g y.2) x.1) (M.neg (M.act (ringPow A g x.2) y.1))))
            (M.act (A.mul (ringPow A g (t₁ + x.2)) (ringPow A g t₂))
              (M.add (M.act (ringPow A g z.2) y.1) (M.neg (M.act (ringPow A g y.2) z.1)))) =
            M.act (ringPow A g (t₁ + t₂ + y.2))
              (M.add (M.act (ringPow A g z.2) x.1) (M.neg (M.act (ringPow A g x.2) z.1))) := by
          rw [M.act_add, M.act_add, M.act_add, mod_act_neg, mod_act_neg, mod_act_neg,
              ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
          have hc1 : A.mul (A.mul (ringPow A g (t₂ + z.2)) (ringPow A g t₁)) (ringPow A g y.2) =
              A.mul (ringPow A g (t₁ + t₂ + y.2)) (ringPow A g z.2) := by
            rw [← ringPow_add, ← ringPow_add, ← ringPow_add]; congr 1; omega
          have hc2 : A.mul (A.mul (ringPow A g (t₂ + z.2)) (ringPow A g t₁)) (ringPow A g x.2) =
              A.mul (A.mul (ringPow A g (t₁ + x.2)) (ringPow A g t₂)) (ringPow A g z.2) := by
            rw [← ringPow_add, ← ringPow_add, ← ringPow_add, ← ringPow_add]; congr 1; omega
          have hc3 : A.mul (A.mul (ringPow A g (t₁ + x.2)) (ringPow A g t₂)) (ringPow A g y.2) =
              A.mul (ringPow A g (t₁ + t₂ + y.2)) (ringPow A g x.2) := by
            rw [← ringPow_add, ← ringPow_add, ← ringPow_add]; congr 1; omega
          rw [hc1, hc2, hc3, M.add_assoc, ← M.add_assoc (M.neg _), M.add_left_neg, M.zero_add]
        rw [← hexpand]; exact hsum
    let P : (LocMod A g M).Carrier → Prop :=
      Quot.lift (fun x => LocModRel A g M x q) (fun x y hxy =>
        propext ⟨fun hx => htrans y x q (hsymm x y hxy) hx, fun hy => htrans x y q hxy hy⟩)
    have hq : P (Quot.mk (LocModRel A g M) q) := hrefl q
    have hp : P (Quot.mk (LocModRel A g M) p) := heq.symm ▸ hq
    exact hp
  · exact Quot.sound

private theorem locMod_eq_zero_iff {A : CommRing} (g : A.Carrier) (M : Mod A) (p : M.Carrier × Nat) :
    (Quot.mk (LocModRel A g M) p : (LocMod A g M).Carrier) = (LocMod A g M).zero ↔
      ∃ t : Nat, M.act (ringPow A g t) p.1 = M.zero := by
  change (Quot.mk (LocModRel A g M) p : (LocMod A g M).Carrier) = Quot.mk (LocModRel A g M) (M.zero, 0) ↔ _
  rw [locMod_eq_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    dsimp only [ringPow] at ht
    rw [M.one_act, mod_act_zero, ab_neg_zero M.toAbGroup, M.add_zero] at ht
    exact ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    dsimp only [ringPow]
    rw [M.one_act, mod_act_zero, ab_neg_zero M.toAbGroup, M.add_zero]
    exact ht

private def locModMap (A : CommRing) (g : A.Carrier) {M N : Mod A} (φ : ModHom M N) :
    ModHom (LocMod A g M) (LocMod A g N) where
  toFun := Quot.lift (fun p => Quot.mk _ (φ.toFun p.1, p.2)) (fun p q ⟨t, ht⟩ =>
    locMod_sound t (by
      have h1 := congrArg φ.toFun ht
      rw [φ.map_act, φ.map_add, φ.map_neg, φ.map_act, φ.map_act, φ.map_zero] at h1
      exact h1))
  map_zero := congrArg (Quot.mk _) (Prod.ext φ.map_zero rfl)
  map_add := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    exact congrArg (Quot.mk _) (Prod.ext (by rw [φ.map_add, φ.map_act, φ.map_act]) rfl)
  map_neg := fun x => by
    induction x using Quot.ind with | _ p =>
    exact congrArg (Quot.mk _) (Prod.ext (φ.map_neg p.1) rfl)
  map_act := fun a x => by
    induction x using Quot.ind with | _ p =>
    exact congrArg (Quot.mk _) (Prod.ext (φ.map_act a p.1) rfl)

private theorem locModMap_exact (A : CommRing) (g : A.Carrier) {L M N : Mod A}
    (φ : ModHom L M) (ψ : ModHom M N) (hex : IsModExactAt φ ψ) :
    IsModExactAt (locModMap A g φ) (locModMap A g ψ) := by
  intro x
  induction x using Quot.ind with | _ p =>
  constructor
  · intro hx
    rcases (locMod_eq_zero_iff g N (ψ.toFun p.1, p.2)).1 hx with ⟨t, ht⟩
    rw [← ψ.map_act] at ht
    rcases (hex _).1 ht with ⟨l, hl⟩
    refine ⟨Quot.mk _ (l, p.2 + t), ?_⟩
    apply locMod_sound 0
    dsimp only [ringPow]
    rw [M.one_act, ringPow_add, M.mul_act, hl, ← M.mul_act, A.mul_comm (ringPow A g p.2), M.mul_act,
        ab_add_right_neg M.toAbGroup]
  · rintro ⟨u, hu⟩
    rw [← hu]
    induction u using Quot.ind with | _ q =>
    apply (locMod_eq_zero_iff g N _).2
    refine ⟨0, ?_⟩
    have h0 : ψ.toFun (φ.toFun q.1) = N.zero := (hex (φ.toFun q.1)).2 ⟨q.1, rfl⟩
    change N.act A.one (ψ.toFun (φ.toFun q.1)) = N.zero
    rw [h0, mod_act_zero]

private def locTensorToMod (A : CommRing) (g : A.Carrier) (M : Mod A) :
    ModHom (ModTensor A M (LocAlg A g).toMod) (LocMod A g M) where
  toAbHom := @tensorLift A M (LocAlg A g).toMod (LocMod A g M).toAbGroup
    (fun m => Quot.lift (fun p => Quot.mk _ (M.act p.1 m, p.2)) (fun p q ⟨t, ht⟩ =>
      locMod_sound t (by
        have h1 : M.act (A.mul (ringPow A g t) (A.add (A.mul (ringPow A g q.2) p.1)
            (A.neg (A.mul (ringPow A g p.2) q.1)))) m = M.zero := by
          change A.mul (ringPow A g t) (A.add (A.mul (ringPow A g q.2) p.1)
            (A.neg (A.mul (ringPow A g p.2) q.1))) = A.zero at ht
          rw [ht, mod_zero_act]
        rw [M.mul_act, M.add_act, mod_neg_act, M.mul_act, M.mul_act] at h1
        exact h1)))
    (fun m₁ m₂ b => by
      induction b using Quot.ind with | _ p =>
      apply locMod_sound 0
      dsimp only [ringPow]
      rw [M.one_act, ringPow_add, M.mul_act, M.act_add, M.act_add, M.act_add,
          ab_add_right_neg M.toAbGroup])
    (fun m b₁ b₂ => by
      induction b₁ using Quot.ind with | _ p =>
      induction b₂ using Quot.ind with | _ q =>
      change Quot.mk _ (M.act (A.add (A.mul (ringPow A g q.2) p.1) (A.mul (ringPow A g p.2) q.1)) m, p.2 + q.2) =
        Quot.mk _ (M.add (M.act (ringPow A g q.2) (M.act p.1 m)) (M.act (ringPow A g p.2) (M.act q.1 m)), p.2 + q.2)
      congr 1; apply Prod.ext
      · rw [M.add_act, M.mul_act, M.mul_act]
      · rfl)
    (fun a m b => by
      induction b using Quot.ind with | _ p =>
      change Quot.mk _ (M.act p.1 (M.act a m), p.2) = Quot.mk _ (M.act (A.mul a p.1) m, 0 + p.2)
      congr 1; apply Prod.ext
      · rw [← M.mul_act, A.mul_comm p.1 a]
      · exact (Nat.zero_add p.2).symm)
  map_act := fun a u => by
    let F := @tensorLift A M (LocAlg A g).toMod (LocMod A g M).toAbGroup
      (fun m => Quot.lift (fun p => Quot.mk _ (M.act p.1 m, p.2)) (fun p q ⟨t, ht⟩ =>
        locMod_sound t (by
          have h1 : M.act (A.mul (ringPow A g t) (A.add (A.mul (ringPow A g q.2) p.1)
              (A.neg (A.mul (ringPow A g p.2) q.1)))) m = M.zero := by
            change A.mul (ringPow A g t) (A.add (A.mul (ringPow A g q.2) p.1)
              (A.neg (A.mul (ringPow A g p.2) q.1))) = A.zero at ht
            rw [ht, mod_zero_act]
          rw [M.mul_act, M.add_act, mod_neg_act, M.mul_act, M.mul_act] at h1
          exact h1)))
      (fun m₁ m₂ b => by
        induction b using Quot.ind with | _ p =>
        apply locMod_sound 0
        dsimp only [ringPow]
        rw [M.one_act, ringPow_add, M.mul_act, M.act_add, M.act_add, M.act_add,
            ab_add_right_neg M.toAbGroup])
      (fun m b₁ b₂ => by
        induction b₁ using Quot.ind with | _ p =>
        induction b₂ using Quot.ind with | _ q =>
        change Quot.mk _ (M.act (A.add (A.mul (ringPow A g q.2) p.1) (A.mul (ringPow A g p.2) q.1)) m, p.2 + q.2) =
          Quot.mk _ (M.add (M.act (ringPow A g q.2) (M.act p.1 m)) (M.act (ringPow A g p.2) (M.act q.1 m)), p.2 + q.2)
        congr 1; apply Prod.ext
        · rw [M.add_act, M.mul_act, M.mul_act]
        · rfl)
      (fun a' m b => by
        induction b using Quot.ind with | _ p =>
        change Quot.mk _ (M.act p.1 (M.act a' m), p.2) = Quot.mk _ (M.act (A.mul a' p.1) m, 0 + p.2)
        congr 1; apply Prod.ext
        · rw [← M.mul_act, A.mul_comm p.1 a']
        · exact (Nat.zero_add p.2).symm)
    let lhsHom : AbHom (TensorAb A M (LocAlg A g).toMod) (LocMod A g M).toAbGroup :=
      { toFun := fun v => F.toFun ((tensorActHom M (LocAlg A g).toMod a).toFun v)
        map_zero := by rw [(tensorActHom M (LocAlg A g).toMod a).map_zero, F.map_zero]
        map_add := fun v₁ v₂ => by rw [(tensorActHom M (LocAlg A g).toMod a).map_add, F.map_add]
        map_neg := fun v => by rw [(tensorActHom M (LocAlg A g).toMod a).map_neg, F.map_neg] }
    let rhsHom : AbHom (TensorAb A M (LocAlg A g).toMod) (LocMod A g M).toAbGroup :=
      { toFun := fun v => (LocMod A g M).act a (F.toFun v)
        map_zero := by rw [F.map_zero, mod_act_zero]
        map_add := fun v₁ v₂ => by rw [F.map_add, (LocMod A g M).act_add]
        map_neg := fun v => by rw [F.map_neg, mod_act_neg] }
    exact (tensor_eq_of_pure lhsHom rhsHom (fun m b => by
      induction b using Quot.ind with | _ p =>
      change Quot.mk _ (M.act p.1 (M.act a m), p.2) = Quot.mk _ (M.act a (M.act p.1 m), p.2)
      congr 1; apply Prod.ext
      · rw [← M.mul_act, A.mul_comm p.1 a, M.mul_act]
      · rfl)).down u

private def locModToTensor (A : CommRing) (g : A.Carrier) (M : Mod A) :
    ModHom (LocMod A g M) (ModTensor A M (LocAlg A g).toMod) where
  toFun := Quot.lift (fun p => @tensorPure A M (LocAlg A g).toMod p.1 (Quot.mk _ (A.one, p.2)))
    (fun p q ⟨t, ht⟩ => by
      have hden : ∀ (m : M.Carrier) (e d : Nat),
          @tensorPure A M (LocAlg A g).toMod m (Quot.mk _ (A.one, e)) =
          @tensorPure A M (LocAlg A g).toMod (M.act (ringPow A g d) m) (Quot.mk _ (A.one, e + d)) := by
        intro m e d
        erw [@tensorPure_act_mid A M (LocAlg A g).toMod]
        congr 1
        apply locMod_sound 0
        dsimp only [ringPow]
        rw [A.one_mul, Nat.zero_add, A.mul_one, A.mul_one, ringPow_add, ab_add_right_neg A.toAbGroup]
      have hdiff : (ModTensor A M (LocAlg A g).toMod).add
          (@tensorPure A M (LocAlg A g).toMod p.1 (Quot.mk _ (A.one, p.2)))
          ((ModTensor A M (LocAlg A g).toMod).neg
            (@tensorPure A M (LocAlg A g).toMod q.1 (Quot.mk _ (A.one, q.2)))) =
          (ModTensor A M (LocAlg A g).toMod).zero := by
        rw [hden p.1 p.2 (q.2 + t), hden q.1 q.2 (p.2 + t)]
        have hexp : p.2 + (q.2 + t) = q.2 + (p.2 + t) := by omega
        erw [hexp, ← @tensorPure_neg_left A M (LocAlg A g).toMod, ← @tensorPure_add_left A M (LocAlg A g).toMod]
        have hzero : M.add (M.act (ringPow A g (q.2 + t)) p.1) (M.neg (M.act (ringPow A g (p.2 + t)) q.1)) = M.zero := by
          rw [ringPow_add, ringPow_add, A.mul_comm (ringPow A g q.2), A.mul_comm (ringPow A g p.2),
              M.mul_act, M.mul_act, ← mod_act_neg, ← M.act_add, ht]
        rw [hzero]
        exact @tensorPure_zero_left A M (LocAlg A g).toMod _
      exact ab_eq_of_add_neg_zero (ModTensor A M (LocAlg A g).toMod).toAbGroup hdiff)
  map_zero := @tensorPure_zero_left A M (LocAlg A g).toMod _
  map_add := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    change @tensorPure A M (LocAlg A g).toMod
      (M.add (M.act (ringPow A g q.2) p.1) (M.act (ringPow A g p.2) q.1)) (Quot.mk _ (A.one, p.2 + q.2)) =
      (ModTensor A M (LocAlg A g).toMod).add
        (@tensorPure A M (LocAlg A g).toMod p.1 (Quot.mk _ (A.one, p.2)))
        (@tensorPure A M (LocAlg A g).toMod q.1 (Quot.mk _ (A.one, q.2)))
    erw [@tensorPure_add_left A M (LocAlg A g).toMod]
    congr 1
    · erw [@tensorPure_act_mid A M (LocAlg A g).toMod]; congr 1
      apply locMod_sound 0; dsimp only [ringPow]
      rw [A.one_mul, Nat.zero_add, A.mul_one, A.mul_one, ringPow_add, ab_add_right_neg A.toAbGroup]
    · erw [@tensorPure_act_mid A M (LocAlg A g).toMod]; congr 1
      apply locMod_sound 0; dsimp only [ringPow]
      rw [A.one_mul, Nat.zero_add, A.mul_one, A.mul_one, ringPow_add, A.mul_comm (ringPow A g q.2), ab_add_right_neg A.toAbGroup]
  map_neg := fun x => by
    induction x using Quot.ind with | _ p =>
    exact @tensorPure_neg_left A M (LocAlg A g).toMod p.1 (Quot.mk _ (A.one, p.2))
  map_act := fun a x => by
    induction x using Quot.ind with | _ p => rfl

private theorem locTensor_left_inv (A : CommRing) (g : A.Carrier) (M : Mod A) (x : (LocMod A g M).Carrier) :
    (locTensorToMod A g M).toFun ((locModToTensor A g M).toFun x) = x := by
  induction x using Quot.ind with | _ p =>
  change Quot.mk _ (M.act A.one p.1, p.2) = Quot.mk _ (p.1, p.2)
  rw [M.one_act]

private theorem locTensor_right_inv (A : CommRing) (g : A.Carrier) (M : Mod A)
    (u : (ModTensor A M (LocAlg A g).toMod).Carrier) :
    (locModToTensor A g M).toFun ((locTensorToMod A g M).toFun u) = u :=
  tensor_eq_of_pure_mod
    (ModHom.comp (locModToTensor A g M) (locTensorToMod A g M))
    (ModHom.id (ModTensor A M (LocAlg A g).toMod))
    (fun m b => by
      induction b using Quot.ind with | _ p =>
      change @tensorPure A M (LocAlg A g).toMod (M.act p.1 m) (Quot.mk _ (A.one, p.2)) =
        @tensorPure A M (LocAlg A g).toMod m (Quot.mk _ (p.1, p.2))
      erw [@tensorPure_act_mid A M (LocAlg A g).toMod]
      congr 1
      change Quot.mk _ (A.mul p.1 A.one, 0 + p.2) = Quot.mk _ (p.1, p.2)
      congr 1; exact Prod.ext (A.mul_one p.1) (Nat.zero_add p.2)) u

private theorem locTensor_natural (A : CommRing) (g : A.Carrier) {M N : Mod A} (φ : ModHom M N)
    (u : (ModTensor A M (LocAlg A g).toMod).Carrier) :
    (locTensorToMod A g N).toFun ((modTensorMap φ (ModHom.id (LocAlg A g).toMod)).toFun u) =
      (locModMap A g φ).toFun ((locTensorToMod A g M).toFun u) :=
  tensor_eq_of_pure_mod
    (ModHom.comp (locTensorToMod A g N) (modTensorMap φ (ModHom.id (LocAlg A g).toMod)))
    (ModHom.comp (locModMap A g φ) (locTensorToMod A g M))
    (fun m b => by
      induction b using Quot.ind with | _ p =>
      change Quot.mk _ (N.act p.1 (φ.toFun m), p.2) = Quot.mk _ (φ.toFun (M.act p.1 m), p.2)
      rw [φ.map_act]) u

private theorem exact_transfer_iso {A : CommRing} {L₁ M₁ N₁ L₂ M₂ N₂ : Mod A}
    (f₁ : ModHom L₁ M₁) (g₁ : ModHom M₁ N₁)
    (f₂ : ModHom L₂ M₂) (g₂ : ModHom M₂ N₂)
    (eL : ModHom L₁ L₂) (eM : ModHom M₁ M₂) (eN : ModHom N₁ N₂)
    (hL : IsModIso eL) (hM : IsModIso eM) (hN : IsModIso eN)
    (hsq1 : ∀ l, eM.toFun (f₁.toFun l) = f₂.toFun (eL.toFun l))
    (hsq2 : ∀ m, eN.toFun (g₁.toFun m) = g₂.toFun (eM.toFun m))
    (hex : IsModExactAt f₂ g₂) : IsModExactAt f₁ g₁ := by
  rcases hL with ⟨iL, hLiL, hiLL⟩
  rcases hM with ⟨iM, hMiM, hiMM⟩
  rcases hN with ⟨iN, hNiN, _⟩
  intro m
  constructor
  · intro hm
    have hgm : g₂.toFun (eM.toFun m) = N₂.zero := by
      rw [← hsq2 m, hm, eN.map_zero]
    rcases (hex (eM.toFun m)).1 hgm with ⟨l₂, hl₂⟩
    refine ⟨iL.toFun l₂, ?_⟩
    have h1 : eM.toFun (f₁.toFun (iL.toFun l₂)) = eM.toFun m := by
      rw [hsq1, hiLL l₂, hl₂]
    have h2 := congrArg iM.toFun h1
    rw [hMiM, hMiM] at h2
    exact h2
  · rintro ⟨l, rfl⟩
    have h1 : eN.toFun (g₁.toFun (f₁.toFun l)) = N₂.zero := by
      rw [hsq2, hsq1]
      exact (hex _).2 ⟨eL.toFun l, rfl⟩
    have h2 := congrArg iN.toFun h1
    rw [hNiN, iN.map_zero] at h2
    exact h2

private theorem locAlg_isFlat (A : CommRing) (g : A.Carrier) : IsFlat (LocAlg A g) := by
  intro L M N f g' hex
  exact exact_transfer_iso
    (modTensorMap f (ModHom.id (LocAlg A g).toMod))
    (modTensorMap g' (ModHom.id (LocAlg A g).toMod))
    (locModMap A g f) (locModMap A g g')
    (locTensorToMod A g L) (locTensorToMod A g M) (locTensorToMod A g N)
    ⟨locModToTensor A g L, locTensor_right_inv A g L, locTensor_left_inv A g L⟩
    ⟨locModToTensor A g M, locTensor_right_inv A g M, locTensor_left_inv A g M⟩
    ⟨locModToTensor A g N, locTensor_right_inv A g N, locTensor_left_inv A g N⟩
    (locTensor_natural A g f) (locTensor_natural A g g')
    (locModMap_exact A g f g' hex)

/-! ## Section 6: Product Localization, Flatness, and Faithfulness under Unit Coverings -/

private def FinProdMod {A : CommRing} {k : Nat} (P : Fin k → Mod A) : Mod A where
  Carrier := ∀ i : Fin k, (P i).Carrier
  zero := fun i => (P i).zero
  add := fun x y i => (P i).add (x i) (y i)
  neg := fun x i => (P i).neg (x i)
  add_assoc := fun x y z => funext fun i => (P i).add_assoc (x i) (y i) (z i)
  zero_add := fun x => funext fun i => (P i).zero_add (x i)
  add_zero := fun x => funext fun i => (P i).add_zero (x i)
  add_left_neg := fun x => funext fun i => (P i).add_left_neg (x i)
  add_comm := fun x y => funext fun i => (P i).add_comm (x i) (y i)
  act := fun a x i => (P i).act a (x i)
  act_add := fun a x y => funext fun i => (P i).act_add a (x i) (y i)
  add_act := fun a b x => funext fun i => (P i).add_act a b (x i)
  mul_act := fun a b x => funext fun i => (P i).mul_act a b (x i)
  one_act := fun x => funext fun i => (P i).one_act (x i)

private def finProdProj {A : CommRing} {k : Nat} (P : Fin k → Mod A) (i : Fin k) :
    ModHom (FinProdMod P) (P i) where
  toFun := fun x => x i
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

private def finProdInj {A : CommRing} {k : Nat} (P : Fin k → Mod A) (j : Fin k) :
    ModHom (P j) (FinProdMod P) where
  toFun := fun u i => if h : i = j then h ▸ u else (P i).zero
  map_zero := funext fun i => by
    dsimp only [FinProdMod]; split
    · rename_i h; subst h; rfl
    · rfl
  map_add := fun u v => funext fun i => by
    dsimp only [FinProdMod]; split
    · rename_i h; subst h; rfl
    · exact ((P i).zero_add (P i).zero).symm
  map_neg := fun u => funext fun i => by
    dsimp only [FinProdMod]; split
    · rename_i h; subst h; rfl
    · exact (ab_neg_zero (P i).toAbGroup).symm
  map_act := fun a u => funext fun i => by
    dsimp only [FinProdMod]; split
    · rename_i h; subst h; rfl
    · exact (mod_act_zero (P i) a).symm

private def finProdMap {A : CommRing} {k : Nat} {P Q : Fin k → Mod A}
    (φ : ∀ i : Fin k, ModHom (P i) (Q i)) : ModHom (FinProdMod P) (FinProdMod Q) where
  toFun := fun x i => (φ i).toFun (x i)
  map_zero := funext fun i => (φ i).map_zero
  map_add := fun x y => funext fun i => (φ i).map_add (x i) (y i)
  map_neg := fun x => funext fun i => (φ i).map_neg (x i)
  map_act := fun a x => funext fun i => (φ i).map_act a (x i)

private theorem finProdMap_exact {A : CommRing} {k : Nat} {P Q R : Fin k → Mod A}
    (φ : ∀ i : Fin k, ModHom (P i) (Q i)) (ψ : ∀ i : Fin k, ModHom (Q i) (R i))
    (hex : ∀ i, IsModExactAt (φ i) (ψ i)) :
    IsModExactAt (finProdMap φ) (finProdMap ψ) := by
  intro y
  constructor
  · intro hy
    have hcomp : ∀ i, ∃ x, (φ i).toFun x = y i := fun i =>
      (hex i (y i)).1 (congrFun hy i)
    refine ⟨fun i => Classical.choose (hcomp i), funext fun i => Classical.choose_spec (hcomp i)⟩
  · rintro ⟨x, rfl⟩
    funext i
    exact (hex i _).2 ⟨x i, rfl⟩

private def ProdLocMod (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) : Mod A :=
  FinProdMod (fun i : Fin k => LocMod A (f i) M)

private def prodLocProjAlg (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (i : Fin k) :
    ModHom (ProdLocAlg A f).toMod (LocAlg A (f i)).toMod where
  toFun := fun b => b i
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

private def prodLocInjAlg (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (j : Fin k) :
    ModHom (LocAlg A (f j)).toMod (ProdLocAlg A f).toMod where
  toFun := fun u i => if h : i = j then h ▸ u else (LocAlg A (f i)).zero
  map_zero := funext fun i => by
    dsimp only [ProdLocAlg, Alg.toMod]; split
    · rename_i h; subst h; rfl
    · rfl
  map_add := fun u v => funext fun i => by
    dsimp only [ProdLocAlg, Alg.toMod]; split
    · rename_i h; subst h; rfl
    · exact ((LocAlg A (f i)).zero_add _).symm
  map_neg := fun u => funext fun i => by
    dsimp only [ProdLocAlg, Alg.toMod]; split
    · rename_i h; subst h; rfl
    · exact (ab_neg_zero (LocAlg A (f i)).toAbGroup).symm
  map_act := fun a u => funext fun i => by
    dsimp only [ProdLocAlg, Alg.toMod]; split
    · rename_i h; subst h; rfl
    · exact (mod_act_zero (LocAlg A (f i)).toMod a).symm

private def prodLocTensorToMod (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ModHom (ModTensor A M (ProdLocAlg A f).toMod) (ProdLocMod A f M) where
  toFun := fun u i =>
    (locTensorToMod A (f i) M).toFun ((modTensorMap (ModHom.id M) (prodLocProjAlg A f i)).toFun u)
  map_zero := funext fun i => by
    rw [(modTensorMap (ModHom.id M) (prodLocProjAlg A f i)).map_zero, (locTensorToMod A (f i) M).map_zero]; rfl
  map_add := fun u v => funext fun i => by
    rw [(modTensorMap (ModHom.id M) (prodLocProjAlg A f i)).map_add, (locTensorToMod A (f i) M).map_add]; rfl
  map_neg := fun u => funext fun i => by
    rw [(modTensorMap (ModHom.id M) (prodLocProjAlg A f i)).map_neg, (locTensorToMod A (f i) M).map_neg]; rfl
  map_act := fun a u => funext fun i => by
    rw [(modTensorMap (ModHom.id M) (prodLocProjAlg A f i)).map_act, (locTensorToMod A (f i) M).map_act]; rfl

private def prodLocModToTensor (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ModHom (ProdLocMod A f M) (ModTensor A M (ProdLocAlg A f).toMod) where
  toFun := fun x =>
    abFinSum (ModTensor A M (ProdLocAlg A f).toMod).toAbGroup k
      (fun i => (modTensorMap (ModHom.id M) (prodLocInjAlg A f i)).toFun ((locModToTensor A (f i) M).toFun (x i)))
  map_zero := abFinSum_zero _ k _ (fun i => by
    change (modTensorMap (ModHom.id M) (prodLocInjAlg A f i)).toFun ((locModToTensor A (f i) M).toFun (LocMod A (f i) M).zero) = _
    rw [(locModToTensor A (f i) M).map_zero, (modTensorMap _ _).map_zero])
  map_add := fun x y => by
    rw [← abFinSum_add]
    apply abFinSum_congr; intro i
    change (modTensorMap (ModHom.id M) (prodLocInjAlg A f i)).toFun
      ((locModToTensor A (f i) M).toFun ((LocMod A (f i) M).add (x i) (y i))) = _
    rw [(locModToTensor A (f i) M).map_add, (modTensorMap _ _).map_add]
  map_neg := fun x => by
    rw [← abFinSum_neg]
    apply abFinSum_congr; intro i
    change (modTensorMap (ModHom.id M) (prodLocInjAlg A f i)).toFun
      ((locModToTensor A (f i) M).toFun ((LocMod A (f i) M).neg (x i))) = _
    rw [(locModToTensor A (f i) M).map_neg, (modTensorMap _ _).map_neg]
  map_act := fun a x => by
    rw [abFinSum_act]
    apply abFinSum_congr; intro i
    change (modTensorMap (ModHom.id M) (prodLocInjAlg A f i)).toFun
      ((locModToTensor A (f i) M).toFun ((LocMod A (f i) M).act a (x i))) = _
    rw [(locModToTensor A (f i) M).map_act, (modTensorMap _ _).map_act]

private theorem prodLocTensor_left_inv (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A)
    (x : (ProdLocMod A f M).Carrier) :
    (prodLocTensorToMod A f M).toFun ((prodLocModToTensor A f M).toFun x) = x := by
  funext j
  change (locTensorToMod A (f j) M).toFun
    ((modTensorMap (ModHom.id M) (prodLocProjAlg A f j)).toFun
      (abFinSum (ModTensor A M (ProdLocAlg A f).toMod).toAbGroup k
        (fun i => (modTensorMap (ModHom.id M) (prodLocInjAlg A f i)).toFun
          ((locModToTensor A (f i) M).toFun (x i))))) = x j
  rw [abFinSum_map (modTensorMap (ModHom.id M) (prodLocProjAlg A f j)).toAbHom,
      abFinSum_map (locTensorToMod A (f j) M).toAbHom]
  rw [abFinSum_single (LocMod A (f j) M).toAbGroup j]
  · have hcomp : ModHom.comp (prodLocProjAlg A f j) (prodLocInjAlg A f j) = ModHom.id (LocAlg A (f j)).toMod := by
      apply modHom_ext; intro u; dsimp only [ModHom.comp, prodLocProjAlg, prodLocInjAlg, ModHom.id]
      split
      · rfl
      · contradiction
    have h1 : (modTensorMap (ModHom.id M) (prodLocProjAlg A f j)).toFun
        ((modTensorMap (ModHom.id M) (prodLocInjAlg A f j)).toFun ((locModToTensor A (f j) M).toFun (x j))) =
        (locModToTensor A (f j) M).toFun (x j) := by
      change (ModHom.comp (modTensorMap (ModHom.id M) (prodLocProjAlg A f j))
        (modTensorMap (ModHom.id M) (prodLocInjAlg A f j))).toFun _ = _
      rw [modTensorMap_comp]
      have hid : ModHom.comp (ModHom.id M) (ModHom.id M) = ModHom.id M := rfl
      rw [hid, hcomp, modTensorMap_id]; rfl
    erw [h1, locTensor_left_inv]
  · intro i hij
    have hcomp0 : ∀ u, (ModHom.comp (prodLocProjAlg A f j) (prodLocInjAlg A f i)).toFun u = (LocAlg A (f j)).zero := by
      intro u; dsimp [ModHom.comp, prodLocProjAlg, prodLocInjAlg]; rw [dif_neg hij.symm]
    have hzero : (modTensorMap (ModHom.id M) (prodLocProjAlg A f j)).toFun
        ((modTensorMap (ModHom.id M) (prodLocInjAlg A f i)).toFun ((locModToTensor A (f i) M).toFun (x i))) =
        (ModTensor A M (LocAlg A (f j)).toMod).zero := by
      change (ModHom.comp (modTensorMap (ModHom.id M) (prodLocProjAlg A f j))
        (modTensorMap (ModHom.id M) (prodLocInjAlg A f i))).toFun _ = _
      rw [modTensorMap_comp]
      let zHom : ModHom (ModTensor A M (LocAlg A (f i)).toMod) (ModTensor A M (LocAlg A (f j)).toMod) :=
        { toFun := fun _ => (ModTensor A M (LocAlg A (f j)).toMod).zero
          map_zero := rfl
          map_add := fun _ _ => ((ModTensor A M (LocAlg A (f j)).toMod).zero_add _).symm
          map_neg := fun _ => (ab_neg_zero (ModTensor A M (LocAlg A (f j)).toMod).toAbGroup).symm
          map_act := fun a _ => (mod_act_zero (ModTensor A M (LocAlg A (f j)).toMod) a).symm }
      exact tensor_eq_of_pure_mod _ zHom (fun m u => by
        change @tensorPure A M (LocAlg A (f j)).toMod m
          ((ModHom.comp (prodLocProjAlg A f j) (prodLocInjAlg A f i)).toFun u) = _
        rw [hcomp0 u]; exact @tensorPure_zero_right A M (LocAlg A (f j)).toMod m) _
    erw [hzero, (locTensorToMod A (f j) M).map_zero]

private theorem prodLocTensor_right_inv (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A)
    (u : (ModTensor A M (ProdLocAlg A f).toMod).Carrier) :
    (prodLocModToTensor A f M).toFun ((prodLocTensorToMod A f M).toFun u) = u :=
  tensor_eq_of_pure_mod
    (ModHom.comp (prodLocModToTensor A f M) (prodLocTensorToMod A f M))
    (ModHom.id (ModTensor A M (ProdLocAlg A f).toMod))
    (fun m b => by
      change abFinSum (ModTensor A M (ProdLocAlg A f).toMod).toAbGroup k
        (fun i => (modTensorMap (ModHom.id M) (prodLocInjAlg A f i)).toFun
          ((locModToTensor A (f i) M).toFun
            ((locTensorToMod A (f i) M).toFun (@tensorPure A M (LocAlg A (f i)).toMod m (b i))))) =
        @tensorPure A M (ProdLocAlg A f).toMod m b
      have hterm : ∀ i : Fin k,
          (modTensorMap (ModHom.id M) (prodLocInjAlg A f i)).toFun
            ((locModToTensor A (f i) M).toFun
              ((locTensorToMod A (f i) M).toFun (@tensorPure A M (LocAlg A (f i)).toMod m (b i)))) =
          @tensorPure A M (ProdLocAlg A f).toMod m ((prodLocInjAlg A f i).toFun (b i)) := fun i => by
        erw [locTensor_right_inv]; rfl
      rw [abFinSum_congr _ k hterm, ← @tensorPure_sum_right A M (ProdLocAlg A f).toMod m k]
      congr 1
      funext j
      -- (abFinSum (ProdLocAlg A f).toAbGroup k (fun i => prodLocInjAlg A f i (b i))) j = b j
      have heval : ∀ (l : Nat) (g : Fin l → (ProdLocAlg A f).Carrier),
          abFinSum (ProdLocAlg A f).toAbGroup l g j = abFinSum (LocAlg A (f j)).toAbGroup l (fun i => g i j) := by
        intro l; induction l with
        | zero => intro _; rfl
        | succ m ih =>
          intro g
          change (LocAlg A (f j)).add (abFinSum (ProdLocAlg A f).toAbGroup m (fun i => g i.castSucc) j)
            (g (Fin.last m) j) = _
          rw [ih]; rfl
      change abFinSum (ProdLocAlg A f).toAbGroup k (fun i => (prodLocInjAlg A f i).toFun (b i)) j = b j
      rw [heval, abFinSum_single (LocAlg A (f j)).toAbGroup j]
      · dsimp only [prodLocInjAlg]
        split
        · rfl
        · contradiction
      · intro i hij; dsimp [prodLocInjAlg]; rw [dif_neg hij.symm]) u

private theorem prodLocTensor_natural (A : CommRing) {k : Nat} (f : Fin k → A.Carrier)
    {M N : Mod A} (φ : ModHom M N) (u : (ModTensor A M (ProdLocAlg A f).toMod).Carrier) :
    (prodLocTensorToMod A f N).toFun ((modTensorMap φ (ModHom.id (ProdLocAlg A f).toMod)).toFun u) =
      (finProdMap (fun i => locModMap A (f i) φ)).toFun ((prodLocTensorToMod A f M).toFun u) := by
  funext i
  change (locTensorToMod A (f i) N).toFun
    ((ModHom.comp (modTensorMap (ModHom.id N) (prodLocProjAlg A f i))
      (modTensorMap φ (ModHom.id (ProdLocAlg A f).toMod))).toFun u) =
    (locModMap A (f i) φ).toFun
      ((locTensorToMod A (f i) M).toFun ((modTensorMap (ModHom.id M) (prodLocProjAlg A f i)).toFun u))
  rw [modTensorMap_comp]
  have h1 : ModHom.comp (ModHom.id N) φ = ModHom.comp φ (ModHom.id M) := rfl
  have h2 : ModHom.comp (prodLocProjAlg A f i) (ModHom.id (ProdLocAlg A f).toMod) =
      ModHom.comp (ModHom.id (LocAlg A (f i)).toMod) (prodLocProjAlg A f i) := rfl
  rw [h1, h2, ← modTensorMap_comp]
  exact locTensor_natural A (f i) φ _

private theorem prodLocAlg_isFlat (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) :
    IsFlat (ProdLocAlg A f) := by
  intro L M N φ ψ hex
  exact exact_transfer_iso
    (modTensorMap φ (ModHom.id (ProdLocAlg A f).toMod))
    (modTensorMap ψ (ModHom.id (ProdLocAlg A f).toMod))
    (finProdMap (fun i => locModMap A (f i) φ))
    (finProdMap (fun i => locModMap A (f i) ψ))
    (prodLocTensorToMod A f L) (prodLocTensorToMod A f M) (prodLocTensorToMod A f N)
    ⟨prodLocModToTensor A f L, prodLocTensor_right_inv A f L, prodLocTensor_left_inv A f L⟩
    ⟨prodLocModToTensor A f M, prodLocTensor_right_inv A f M, prodLocTensor_left_inv A f M⟩
    ⟨prodLocModToTensor A f N, prodLocTensor_right_inv A f N, prodLocTensor_left_inv A f N⟩
    (prodLocTensor_natural A f φ) (prodLocTensor_natural A f ψ)
    (finProdMap_exact _ _ (fun i => locModMap_exact A (f i) φ ψ hex))

private theorem unit_covering_step (A : CommRing) {k : Nat}
    (g c : Fin k → A.Carrier) (hsum : abFinSum A.toAbGroup k (fun i => A.mul (c i) (g i)) = A.one)
    (j : Fin k) :
    ∃ c' : Fin k → A.Carrier,
      abFinSum A.toAbGroup k (fun i => A.mul (c' i) (if i = j then A.mul (g i) (g i) else g i)) = A.one := by
  let y := A.mul (c j) (g j)
  let x := abFinSum A.toAbGroup k (fun i => if i = j then A.zero else A.mul (c i) (g i))
  have hxy : A.add x y = A.one := by
    have hsplit : ∀ i : Fin k, A.mul (c i) (g i) =
        A.add (if i = j then A.zero else A.mul (c i) (g i)) (if i = j then A.mul (c i) (g i) else A.zero) := by
      intro i; by_cases hi : i = j
      · subst hi; simp [A.zero_add]
      · simp [hi, A.add_zero]
    rw [← hsum, abFinSum_congr A.toAbGroup k hsplit, abFinSum_add]
    congr 1
    rw [abFinSum_single A.toAbGroup j]
    · simp [y]
    · intro i hi; simp [hi]
  let c' : Fin k → A.Carrier := fun i =>
    if i = j then A.mul (c j) (c j) else A.mul (c i) (A.add A.one y)
  refine ⟨c', ?_⟩
  have hsplit2 : ∀ i : Fin k, A.mul (c' i) (if i = j then A.mul (g i) (g i) else g i) =
      A.add (if i = j then A.zero else A.mul (A.add A.one y) (A.mul (c i) (g i)))
            (if i = j then A.mul y y else A.zero) := by
    intro i; by_cases hi : i = j
    · subst hi; simp only [c', ite_true, A.zero_add, y]
      let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩
      let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩
      ac_rfl
    · simp only [c', hi, ite_false, A.add_zero]
      let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩
      let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩
      ac_rfl
  rw [abFinSum_congr A.toAbGroup k hsplit2, abFinSum_add]
  have h1 : abFinSum A.toAbGroup k (fun i => if i = j then A.zero else A.mul (A.add A.one y) (A.mul (c i) (g i))) =
      A.mul (A.add A.one y) x := by
    have hmul : ∀ (l : Nat) (h : Fin l → A.Carrier),
        A.mul (A.add A.one y) (abFinSum A.toAbGroup l h) =
        abFinSum A.toAbGroup l (fun i => A.mul (A.add A.one y) (h i)) := by
      intro l; induction l with
      | zero => intro _; exact ring_mul_zero A _
      | succ m ih =>
        intro h
        change A.mul (A.add A.one y) (A.add (abFinSum A.toAbGroup m (fun i => h i.castSucc)) (h (Fin.last m))) = _
        rw [A.left_distrib, ih]; rfl
    rw [hmul]; apply abFinSum_congr; intro i
    by_cases hi : i = j
    · simp [hi, ring_mul_zero]
    · simp [hi]
  have h2 : abFinSum A.toAbGroup k (fun i => if i = j then A.mul y y else A.zero) = A.mul y y := by
    rw [abFinSum_single A.toAbGroup j]
    · simp
    · intro i hi; simp [hi]
  rw [h1, h2, A.right_distrib, A.one_mul, A.add_assoc, ← A.left_distrib y x y, hxy, A.mul_one, hxy]

private theorem unit_covering_pow_coord (A : CommRing) {k : Nat}
    (g : Fin k → A.Carrier) (j : Fin k) (e : Nat)
    (hcov : ∃ c : Fin k → A.Carrier, abFinSum A.toAbGroup k (fun i => A.mul (c i) (g i)) = A.one) :
    ∃ c' : Fin k → A.Carrier,
      abFinSum A.toAbGroup k (fun i => A.mul (c' i) (if i = j then ringPow A (g i) e else g i)) = A.one := by
  -- Prove for e = 2^r by induction on r, then note e ≤ 2^e so ringPow g (2^e) = ringPow g (2^e - e) * ringPow g e
  have hpow2 : ∀ r : Nat, ∃ c : Fin k → A.Carrier,
      abFinSum A.toAbGroup k (fun i => A.mul (c i) (if i = j then ringPow A (g i) (2 ^ r) else g i)) = A.one := by
    intro r; induction r with
    | zero =>
      rcases hcov with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← hc]; apply abFinSum_congr; intro i
      by_cases hi : i = j
      · subst hi; simp only [ite_true]; change A.mul (c i) (A.mul A.one (g i)) = A.mul (c i) (g i); rw [A.one_mul]
      · simp [hi]
    | succ m ih =>
      rcases ih with ⟨c, hc⟩
      rcases unit_covering_step A (fun i => if i = j then ringPow A (g i) (2 ^ m) else g i) c hc j with ⟨c', hc'⟩
      refine ⟨c', ?_⟩
      rw [← hc']; apply abFinSum_congr; intro i
      by_cases hi : i = j
      · subst hi; simp only [ite_true]
        congr 1; rw [← ringPow_add]; congr 1; omega
      · simp [hi]
  rcases hpow2 e with ⟨c, hc⟩
  have hle_all : ∀ n : Nat, n ≤ 2 ^ n := fun n => by
    induction n with
    | zero => omega
    | succ m ih =>
      have hstep : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      exact Nat.le_trans (Nat.add_le_add ih hpos) (by rw [hstep]; exact Nat.le_refl _)
  have hle : e ≤ 2 ^ e := hle_all e
  refine ⟨fun i => if i = j then A.mul (c i) (ringPow A (g i) (2 ^ e - e)) else c i, ?_⟩
  rw [← hc]; apply abFinSum_congr; intro i
  by_cases hi : i = j
  · subst hi; simp only [ite_true]
    rw [A.mul_assoc, ← ringPow_add]
    have hadd : 2 ^ e - e + e = 2 ^ e := by omega
    rw [hadd]
  · simp [hi]

private theorem unit_covering_powers (A : CommRing) {k : Nat} (f : Fin k → A.Carrier)
    (hcov : IsUnitCovering f) (e : Fin k → Nat) :
    ∃ c : Fin k → A.Carrier,
      abFinSum A.toAbGroup k (fun i => A.mul (c i) (ringPow A (f i) (e i))) = A.one := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ k),
      ∃ c : Fin k → A.Carrier,
        abFinSum A.toAbGroup k (fun i => A.mul (c i) (if i.val < m then ringPow A (f i) (e i) else f i)) = A.one := by
    intro m; induction m with
    | zero =>
      intro _; rcases hcov with ⟨c, hc⟩
      exact ⟨c, by rw [← hc]; apply abFinSum_congr; intro i; simp⟩
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      let j : Fin k := ⟨m, by omega⟩
      have hstep := unit_covering_pow_coord A
        (fun i => if i.val < m then ringPow A (f i) (e i) else f i) j (e j) hprev
      rcases hstep with ⟨c', hc'⟩
      refine ⟨c', ?_⟩
      rw [← hc']; apply abFinSum_congr; intro i
      congr 1
      by_cases hij : i = j
      · subst hij
        have hlt : ¬ (j.val < m) := by dsimp [j]; omega
        have hlt2 : j.val < m + 1 := by dsimp [j]; omega
        simp [hlt, hlt2]
      · have hne : i.val ≠ m := fun hv => hij (Fin.ext hv)
        by_cases h1 : i.val < m
        · have h2 : i.val < m + 1 := by omega
          simp [hij, h1, h2]
        · have h2 : ¬ (i.val < m + 1) := by omega
          simp [hij, h1, h2]
  rcases hprefix k (Nat.le_refl k) with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [← hc]; apply abFinSum_congr; intro i
  simp [i.isLt]

private theorem prodLocAlg_isFaithfullyFlat (A : CommRing) {k : Nat} (f : Fin k → A.Carrier)
    (hcov : IsUnitCovering f) : IsFaithfullyFlat (ProdLocAlg A f) := by
  refine ⟨prodLocAlg_isFlat A f, ?_⟩
  intro M hzero m
  have hloc0 : ∀ i : Fin k, (Quot.mk (LocModRel A (f i) M) (m, 0) : (LocMod A (f i) M).Carrier) =
      (LocMod A (f i) M).zero := fun i => by
    let x : (ProdLocMod A f M).Carrier := fun j => Quot.mk _ (m, 0)
    have hx : (prodLocModToTensor A f M).toFun x = (ModTensor A M (ProdLocAlg A f).toMod).zero := hzero _
    have h1 := congrArg (prodLocTensorToMod A f M).toFun hx
    rw [prodLocTensor_left_inv, (prodLocTensorToMod A f M).map_zero] at h1
    exact congrFun h1 i
  have hkill : ∀ i : Fin k, ∃ t : Nat, M.act (ringPow A (f i) t) m = M.zero := fun i =>
    (locMod_eq_zero_iff (f i) M (m, 0)).1 (hloc0 i)
  let e : Fin k → Nat := fun i => Classical.choose (hkill i)
  have he : ∀ i : Fin k, M.act (ringPow A (f i) (e i)) m = M.zero := fun i =>
    Classical.choose_spec (hkill i)
  rcases unit_covering_powers A f hcov e with ⟨c, hc⟩
  calc m = M.act A.one m := (M.one_act m).symm
    _ = M.act (abFinSum A.toAbGroup k (fun i => A.mul (c i) (ringPow A (f i) (e i)))) m := by rw [hc]
    _ = abFinSum M.toAbGroup k (fun i => M.act (A.mul (c i) (ringPow A (f i) (e i))) m) := abFinSum_act_left M m k _
    _ = M.zero := abFinSum_zero M.toAbGroup k _ (fun i => by rw [M.mul_act, he i, mod_act_zero])

/-! ## Section 7: Iterated Localization, Amitsur ≅ Čech Cochain Iso, and Čech Vanishing -/

private def iterLocToProd (A : CommRing) (g h : A.Carrier) (M : Mod A) :
    ModHom (LocMod A h (LocMod A g M)) (LocMod A (A.mul g h) M) where
  toFun := Quot.lift
    (fun (p : (LocMod A g M).Carrier × Nat) => Quot.lift
      (fun (q : M.Carrier × Nat) => Quot.mk (LocModRel A (A.mul g h) M) (M.act (A.mul (ringPow A h q.2) (ringPow A g p.2)) q.1, q.2 + p.2))
      (fun q₁ q₂ ⟨t, ht⟩ => locMod_sound t (by
        rw [ringPow_mul, ringPow_mul, ringPow_mul,
            ringPow_add A g q₂.2 p.2, ringPow_add A h q₂.2 p.2,
            ringPow_add A g q₁.2 p.2, ringPow_add A h q₁.2 p.2,
            ← M.mul_act, ← M.mul_act]
        have heq : M.add
            (M.act (A.mul (A.mul (A.mul (ringPow A g q₂.2) (ringPow A g p.2))
              (A.mul (ringPow A h q₂.2) (ringPow A h p.2))) (A.mul (ringPow A h q₁.2) (ringPow A g p.2))) q₁.1)
            (M.neg (M.act (A.mul (A.mul (A.mul (ringPow A g q₁.2) (ringPow A g p.2))
              (A.mul (ringPow A h q₁.2) (ringPow A h p.2))) (A.mul (ringPow A h q₂.2) (ringPow A g p.2))) q₂.1)) =
            M.act (A.mul (A.mul (ringPow A g (p.2 + p.2)) (ringPow A h (q₁.2 + q₂.2 + p.2))) A.one)
              (M.add (M.act (ringPow A g q₂.2) q₁.1) (M.neg (M.act (ringPow A g q₁.2) q₂.1))) := by
          rw [A.mul_one, M.act_add, mod_act_neg, ← M.mul_act, ← M.mul_act]
          congr 1
          · congr 1
            rw [ringPow_add A g p.2 p.2, ringPow_add A h (q₁.2 + q₂.2) p.2, ringPow_add A h q₁.2 q₂.2]
            -- Both sides are products of g^p, g^p, g^q2, h^q1, h^q2, h^p
            let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
          · congr 1; congr 1
            rw [ringPow_add A g p.2 p.2, ringPow_add A h (q₁.2 + q₂.2) p.2, ringPow_add A h q₁.2 q₂.2]
            let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
        rw [heq, ← M.mul_act, A.mul_comm (ringPow A g t) (ringPow A h t),
            A.mul_assoc (ringPow A h t), A.mul_comm (ringPow A g t), ← A.mul_assoc (ringPow A h t),
            M.mul_act, ht, mod_act_zero])) p.1)
    (fun p₁ p₂ ⟨t, ht⟩ => by
      rcases p₁ with ⟨u₁, e₁⟩
      rcases p₂ with ⟨u₂, e₂⟩
      induction u₁ using Quot.ind with | _ q₁ =>
      induction u₂ using Quot.ind with | _ q₂ =>
      change (Quot.mk (LocModRel A g M) _ : (LocMod A g M).Carrier) = (LocMod A g M).zero at ht
      rcases (locMod_eq_zero_iff g M _).1 ht with ⟨s, hs⟩
      -- hs : M.act (ringPow A g s) (M.act (ringPow A h t) (M.add (M.act (ringPow A g q₂.2) (M.act (ringPow A h p₂.2) q₁.1))
      --        (M.neg (M.act (ringPow A g q₁.2) (M.act (ringPow A h p₁.2) q₂.1))))) = M.zero
      apply locMod_sound (s + t)
      rw [ringPow_mul, ringPow_mul, ringPow_mul,
          ringPow_add A g s t, ringPow_add A h s t,
          ringPow_add A g q₂.2 e₂, ringPow_add A h q₂.2 e₂,
          ringPow_add A g q₁.2 e₁, ringPow_add A h q₁.2 e₁,
          ← M.mul_act, ← M.mul_act]
      have heq : M.add
          (M.act (A.mul (A.mul (A.mul (ringPow A g q₂.2) (ringPow A g e₂))
            (A.mul (ringPow A h q₂.2) (ringPow A h e₂))) (A.mul (ringPow A h q₁.2) (ringPow A g e₁))) q₁.1)
          (M.neg (M.act (A.mul (A.mul (A.mul (ringPow A g q₁.2) (ringPow A g e₁))
            (A.mul (ringPow A h q₁.2) (ringPow A h e₁))) (A.mul (ringPow A h q₂.2) (ringPow A g e₂))) q₂.1)) =
          M.act (A.mul (ringPow A g (e₁ + e₂)) (ringPow A h (q₁.2 + q₂.2)))
            (M.add (M.act (ringPow A g q₂.2) (M.act (ringPow A h e₂) q₁.1))
              (M.neg (M.act (ringPow A g q₁.2) (M.act (ringPow A h e₁) q₂.1)))) := by
        rw [M.act_add, mod_act_neg, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
        congr 1
        · congr 1
          rw [ringPow_add A g e₁ e₂, ringPow_add A h q₁.2 q₂.2]; let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
        · congr 1; congr 1
          rw [ringPow_add A g e₁ e₂, ringPow_add A h q₁.2 q₂.2]; let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
      rw [heq, ← M.mul_act]
      have hcomm : A.mul (A.mul (A.mul (ringPow A g s) (ringPow A g t)) (A.mul (ringPow A h s) (ringPow A h t)))
          (A.mul (ringPow A g (e₁ + e₂)) (ringPow A h (q₁.2 + q₂.2))) =
          A.mul (A.mul (A.mul (ringPow A g t) (ringPow A h s))
            (A.mul (ringPow A g (e₁ + e₂)) (ringPow A h (q₁.2 + q₂.2))))
            (A.mul (ringPow A g s) (ringPow A h t)) := by let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
      rw [hcomm, M.mul_act, M.mul_act]
      have hs' : M.act (ringPow A g s) (M.act (ringPow A h t)
          (M.add (M.act (ringPow A g q₂.2) (M.act (ringPow A h e₂) q₁.1))
            (M.neg (M.act (ringPow A g q₁.2) (M.act (ringPow A h e₁) q₂.1))))) = M.zero := by
        simpa [M.mul_act, mod_act_neg] using hs
      rw [M.mul_act (ringPow A g s) (ringPow A h t), hs', mod_act_zero, mod_act_zero])
  map_zero := congrArg (Quot.mk _) (Prod.ext (mod_act_zero M _) rfl)
  map_add := fun x y => by
    induction x using Quot.ind with | _ p₁ =>
    induction y using Quot.ind with | _ p₂ =>
    rcases p₁ with ⟨u₁, e₁⟩
    rcases p₂ with ⟨u₂, e₂⟩
    induction u₁ using Quot.ind with | _ q₁ =>
    induction u₂ using Quot.ind with | _ q₂ =>
    apply locMod_sound 0
    dsimp only [ringPow]
    rw [M.one_act, ringPow_mul, ringPow_mul, ringPow_mul, ringPow_mul,
        M.act_add, M.act_add, M.act_add, ab_neg_add M.toAbGroup]
    simp only [← M.mul_act]
    have h1 : A.mul (A.mul (ringPow A g (q₁.2 + e₁ + (q₂.2 + e₂))) (ringPow A h (q₁.2 + e₁ + (q₂.2 + e₂))))
        (A.mul (A.mul (ringPow A h (q₁.2 + q₂.2)) (ringPow A g (e₁ + e₂)))
          (A.mul (ringPow A g q₂.2) (ringPow A h e₂))) =
        A.mul (A.mul (ringPow A g (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A h (q₁.2 + q₂.2 + (e₁ + e₂))))
          (A.mul (A.mul (ringPow A g (q₂.2 + e₂)) (ringPow A h (q₂.2 + e₂)))
            (A.mul (ringPow A h q₁.2) (ringPow A g e₁))) := by
      have hga : A.mul (A.mul (ringPow A g (q₁.2 + e₁ + (q₂.2 + e₂))) (ringPow A g (e₁ + e₂))) (ringPow A g q₂.2) =
          A.mul (A.mul (ringPow A g (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A g (q₂.2 + e₂))) (ringPow A g e₁) := by
        rw [← ringPow_add, ← ringPow_add, ← ringPow_add, ← ringPow_add]; congr 1; omega
      have hha : A.mul (A.mul (ringPow A h (q₁.2 + e₁ + (q₂.2 + e₂))) (ringPow A h (q₁.2 + q₂.2))) (ringPow A h e₂) =
          A.mul (A.mul (ringPow A h (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A h (q₂.2 + e₂))) (ringPow A h q₁.2) := by
        rw [← ringPow_add, ← ringPow_add, ← ringPow_add, ← ringPow_add]; congr 1; omega
      calc _ = A.mul (A.mul (A.mul (ringPow A g (q₁.2 + e₁ + (q₂.2 + e₂))) (ringPow A g (e₁ + e₂))) (ringPow A g q₂.2))
                (A.mul (A.mul (ringPow A h (q₁.2 + e₁ + (q₂.2 + e₂))) (ringPow A h (q₁.2 + q₂.2))) (ringPow A h e₂)) := by let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
        _ = A.mul (A.mul (A.mul (ringPow A g (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A g (q₂.2 + e₂))) (ringPow A g e₁))
                (A.mul (A.mul (ringPow A h (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A h (q₂.2 + e₂))) (ringPow A h q₁.2)) := by rw [hga, hha]
        _ = _ := by let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
    have h2 : A.mul (A.mul (ringPow A g (q₁.2 + e₁ + (q₂.2 + e₂))) (ringPow A h (q₁.2 + e₁ + (q₂.2 + e₂))))
        (A.mul (A.mul (ringPow A h (q₁.2 + q₂.2)) (ringPow A g (e₁ + e₂)))
          (A.mul (ringPow A g q₁.2) (ringPow A h e₁))) =
        A.mul (A.mul (ringPow A g (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A h (q₁.2 + q₂.2 + (e₁ + e₂))))
          (A.mul (A.mul (ringPow A g (q₁.2 + e₁)) (ringPow A h (q₁.2 + e₁)))
            (A.mul (ringPow A h q₂.2) (ringPow A g e₂))) := by
      have hga : A.mul (A.mul (ringPow A g (q₁.2 + e₁ + (q₂.2 + e₂))) (ringPow A g (e₁ + e₂))) (ringPow A g q₁.2) =
          A.mul (A.mul (ringPow A g (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A g (q₁.2 + e₁))) (ringPow A g e₂) := by
        rw [← ringPow_add, ← ringPow_add, ← ringPow_add, ← ringPow_add]; congr 1; omega
      have hha : A.mul (A.mul (ringPow A h (q₁.2 + e₁ + (q₂.2 + e₂))) (ringPow A h (q₁.2 + q₂.2))) (ringPow A h e₁) =
          A.mul (A.mul (ringPow A h (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A h (q₁.2 + e₁))) (ringPow A h q₂.2) := by
        rw [← ringPow_add, ← ringPow_add, ← ringPow_add, ← ringPow_add]; congr 1; omega
      calc _ = A.mul (A.mul (A.mul (ringPow A g (q₁.2 + e₁ + (q₂.2 + e₂))) (ringPow A g (e₁ + e₂))) (ringPow A g q₁.2))
                (A.mul (A.mul (ringPow A h (q₁.2 + e₁ + (q₂.2 + e₂))) (ringPow A h (q₁.2 + q₂.2))) (ringPow A h e₁)) := by let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
        _ = A.mul (A.mul (A.mul (ringPow A g (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A g (q₁.2 + e₁))) (ringPow A g e₂))
                (A.mul (A.mul (ringPow A h (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A h (q₁.2 + e₁))) (ringPow A h q₂.2)) := by rw [hga, hha]
        _ = _ := by let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
    rw [h1, h2]
    let a1 := M.act (A.mul (A.mul (ringPow A g (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A h (q₁.2 + q₂.2 + (e₁ + e₂))))
          (A.mul (A.mul (ringPow A g (q₂.2 + e₂)) (ringPow A h (q₂.2 + e₂)))
            (A.mul (ringPow A h q₁.2) (ringPow A g e₁)))) q₁.1
    let a2 := M.act (A.mul (A.mul (ringPow A g (q₁.2 + q₂.2 + (e₁ + e₂))) (ringPow A h (q₁.2 + q₂.2 + (e₁ + e₂))))
          (A.mul (A.mul (ringPow A g (q₁.2 + e₁)) (ringPow A h (q₁.2 + e₁)))
            (A.mul (ringPow A h q₂.2) (ringPow A g e₂)))) q₂.1
    change M.add (M.add a1 a2) (M.add (M.neg a1) (M.neg a2)) = M.zero
    rw [M.add_assoc, ← M.add_assoc a2, M.add_comm a2 (M.neg a1), M.add_assoc (M.neg a1),
        ab_add_right_neg M.toAbGroup a2, M.add_zero, ab_add_right_neg M.toAbGroup a1]
  map_neg := fun x => by
    induction x using Quot.ind with | _ p =>
    rcases p with ⟨u, e⟩
    induction u using Quot.ind with | _ q =>
    change Quot.mk (LocModRel A (A.mul g h) M) _ = Quot.mk (LocModRel A (A.mul g h) M) _
    congr 1; exact Prod.ext (mod_act_neg M _ q.1) rfl
  map_act := fun a x => by
    induction x using Quot.ind with | _ p =>
    rcases p with ⟨u, e⟩
    induction u using Quot.ind with | _ q =>
    change Quot.mk (LocModRel A (A.mul g h) M) _ = Quot.mk (LocModRel A (A.mul g h) M) _
    congr 1; apply Prod.ext
    · rw [← M.mul_act, A.mul_comm _ a, M.mul_act]
    · rfl

private def prodToIterLoc (A : CommRing) (g h : A.Carrier) (M : Mod A) :
    ModHom (LocMod A (A.mul g h) M) (LocMod A h (LocMod A g M)) where
  toFun := Quot.lift (fun p => Quot.mk _ (Quot.mk _ (p.1, p.2), p.2)) (fun p q ⟨t, ht⟩ => by
    apply locMod_sound t
    apply (locMod_eq_zero_iff g M _).2
    refine ⟨t, ?_⟩
    rw [ringPow_mul, ringPow_mul, ringPow_mul] at ht
    change M.act (ringPow A g t) (M.act (ringPow A h t)
      (M.add (M.act (ringPow A g q.2) (M.act (ringPow A h q.2) p.1))
        (M.act (ringPow A g p.2) (M.neg (M.act (ringPow A h p.2) q.1))))) = M.zero
    rw [mod_act_neg, M.act_add, mod_act_neg, M.act_add, mod_act_neg,
        ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
    rw [M.act_add, mod_act_neg, ← M.mul_act, ← M.mul_act] at ht
    have h1 : A.mul (A.mul (A.mul (ringPow A g t) (ringPow A h t)) (ringPow A g q.2)) (ringPow A h q.2) =
        A.mul (A.mul (ringPow A g t) (ringPow A h t)) (A.mul (ringPow A g q.2) (ringPow A h q.2)) := by
      let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
    have h2 : A.mul (A.mul (A.mul (ringPow A g t) (ringPow A h t)) (ringPow A g p.2)) (ringPow A h p.2) =
        A.mul (A.mul (ringPow A g t) (ringPow A h t)) (A.mul (ringPow A g p.2) (ringPow A h p.2)) := by
      let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
    rw [h1, h2]; exact ht)
  map_zero := rfl
  map_add := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply locMod_sound 0
    apply (locMod_eq_zero_iff g M _).2
    refine ⟨0, ?_⟩
    dsimp only [ringPow]
    rw [mod_act_neg, M.one_act, M.one_act, ringPow_mul, ringPow_mul, M.mul_act, M.mul_act,
        ab_add_right_neg M.toAbGroup]
  map_neg := fun x => by
    induction x using Quot.ind with | _ p => rfl
  map_act := fun a x => by
    induction x using Quot.ind with | _ p => rfl

private theorem iterLoc_left_inv (A : CommRing) (g h : A.Carrier) (M : Mod A)
    (x : (LocMod A (A.mul g h) M).Carrier) :
    (iterLocToProd A g h M).toFun ((prodToIterLoc A g h M).toFun x) = x := by
  induction x using Quot.ind with | _ p =>
  apply locMod_sound 0
  dsimp only [ringPow]
  rw [M.one_act, ringPow_mul, ringPow_mul, ringPow_add A g p.2 p.2, ringPow_add A h p.2 p.2,
      ← M.mul_act]
  have heq : A.mul (A.mul (ringPow A g p.2) (ringPow A h p.2)) (A.mul (ringPow A h p.2) (ringPow A g p.2)) =
      A.mul (A.mul (ringPow A g p.2) (ringPow A g p.2)) (A.mul (ringPow A h p.2) (ringPow A h p.2)) := by let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
  rw [heq, ab_add_right_neg M.toAbGroup]

private theorem iterLoc_right_inv (A : CommRing) (g h : A.Carrier) (M : Mod A)
    (x : (LocMod A h (LocMod A g M)).Carrier) :
    (prodToIterLoc A g h M).toFun ((iterLocToProd A g h M).toFun x) = x := by
  induction x using Quot.ind with | _ p =>
  rcases p with ⟨u, e⟩
  induction u using Quot.ind with | _ q =>
  change Quot.mk (LocModRel A h (LocMod A g M)) _ = Quot.mk (LocModRel A h (LocMod A g M)) _
  apply locMod_sound 0
  apply (locMod_eq_zero_iff g M _).2
  refine ⟨0, ?_⟩
  dsimp only [ringPow]
  rw [mod_act_neg, M.one_act, M.one_act, ringPow_add A g q.2 e, ringPow_add A h q.2 e,
      ← M.mul_act, ← M.mul_act, ← M.mul_act]
  have heq : A.mul (A.mul (ringPow A g q.2) (ringPow A h e)) (A.mul (ringPow A h q.2) (ringPow A g e)) =
      A.mul (A.mul (ringPow A g q.2) (ringPow A g e)) (A.mul (ringPow A h q.2) (ringPow A h e)) := by
    let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
  rw [heq, ab_add_right_neg M.toAbGroup]

private theorem iterLoc_zero_denom (A : CommRing) (g h : A.Carrier) (M : Mod A)
    (u : (LocMod A g M).Carrier) :
    (iterLocToProd A g h M).toFun (Quot.mk _ (u, 0)) = (locResHom M g h).toFun u := by
  induction u using Quot.ind with | _ q =>
  change Quot.mk _ (M.act (A.mul (ringPow A h q.2) A.one) q.1, q.2 + 0) =
    Quot.mk _ (M.act (ringPow A h q.2) q.1, q.2)
  rw [A.mul_one, Nat.add_zero]

private theorem locModCast_mk {A : CommRing} (M : Mod A) {g₁ g₂ : A.Carrier} (h : g₁ = g₂)
    (m : M.Carrier) (e : Nat) :
    (locModCast M h).toFun (Quot.mk (LocModRel A g₁ M) (m, e)) = Quot.mk (LocModRel A g₂ M) (m, e) := by
  subst h; rfl

private theorem locResHom_iterLocToProd_comm (A : CommRing) (g h₁ h₂ : A.Carrier) (M : Mod A)
    (heq : A.mul (A.mul g h₁) h₂ = A.mul (A.mul g h₂) h₁)
    (a : A.Carrier) (e : Nat) (w : (LocMod A g M).Carrier) :
    (iterLocToProd A (A.mul g h₁) h₂ M).toFun
        (Quot.mk _ ((locResHom M g h₁).toFun ((LocMod A g M).act a w), e)) =
      (locModCast M heq.symm).toFun
        ((locResHom M (A.mul g h₂) h₁).toFun
          ((iterLocToProd A g h₂ M).toFun (Quot.mk _ ((LocMod A g M).act a w, e)))) := by
  induction w using Quot.ind with | _ q =>
  have hlhs : (iterLocToProd A (A.mul g h₁) h₂ M).toFun
      (Quot.mk _ ((locResHom M g h₁).toFun ((LocMod A g M).act a (Quot.mk _ q)), e)) =
      Quot.mk _ (M.act (A.mul (ringPow A h₂ q.2) (ringPow A (A.mul g h₁) e))
        (M.act (ringPow A h₁ q.2) (M.act a q.1)), q.2 + e) := rfl
  have hrhs : (locModCast M heq.symm).toFun
      ((locResHom M (A.mul g h₂) h₁).toFun
        ((iterLocToProd A g h₂ M).toFun (Quot.mk _ ((LocMod A g M).act a (Quot.mk _ q), e)))) =
      Quot.mk _ (M.act (ringPow A h₁ (q.2 + e))
        (M.act (A.mul (ringPow A h₂ q.2) (ringPow A g e)) (M.act a q.1)), q.2 + e) := by
    exact locModCast_mk M heq.symm _ _
  rw [hlhs, hrhs]
  congr 1; apply Prod.ext
  · rw [ringPow_mul, ringPow_add A h₁ q.2 e, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
    congr 1; let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
  · rfl

-- Localization commutes with finite products indexed by Fin k
private def locFinToProd (A : CommRing) (g : A.Carrier) {k : Nat} (P : Fin k → Mod A) :
    ModHom (LocMod A g (FinProdMod P)) (FinProdMod (fun i => LocMod A g (P i))) where
  toFun := fun x i => (locModMap A g (finProdProj P i)).toFun x
  map_zero := funext fun i => (locModMap A g (finProdProj P i)).map_zero
  map_add := fun x y => funext fun i => (locModMap A g (finProdProj P i)).map_add x y
  map_neg := fun x => funext fun i => (locModMap A g (finProdProj P i)).map_neg x
  map_act := fun a x => funext fun i => (locModMap A g (finProdProj P i)).map_act a x

private def prodToLocFin (A : CommRing) (g : A.Carrier) {k : Nat} (P : Fin k → Mod A) :
    ModHom (FinProdMod (fun i => LocMod A g (P i))) (LocMod A g (FinProdMod P)) where
  toFun := fun y =>
    abFinSum (LocMod A g (FinProdMod P)).toAbGroup k
      (fun i => (locModMap A g (finProdInj P i)).toFun (y i))
  map_zero := abFinSum_zero _ k _ (fun i => (locModMap A g (finProdInj P i)).map_zero)
  map_add := fun y₁ y₂ => by
    rw [← abFinSum_add]; apply abFinSum_congr; intro i
    exact (locModMap A g (finProdInj P i)).map_add (y₁ i) (y₂ i)
  map_neg := fun y => by
    rw [← abFinSum_neg]; apply abFinSum_congr; intro i
    exact (locModMap A g (finProdInj P i)).map_neg (y i)
  map_act := fun a y => by
    rw [abFinSum_act]; apply abFinSum_congr; intro i
    exact (locModMap A g (finProdInj P i)).map_act a (y i)

private theorem locFin_left_inv (A : CommRing) (g : A.Carrier) {k : Nat} (P : Fin k → Mod A)
    (y : (FinProdMod (fun i => LocMod A g (P i))).Carrier) :
    (locFinToProd A g P).toFun ((prodToLocFin A g P).toFun y) = y := by
  funext j
  change (locModMap A g (finProdProj P j)).toFun
    (abFinSum (LocMod A g (FinProdMod P)).toAbGroup k
      (fun i => (locModMap A g (finProdInj P i)).toFun (y i))) = y j
  rw [abFinSum_map (locModMap A g (finProdProj P j)).toAbHom,
      abFinSum_single (LocMod A g (P j)).toAbGroup j]
  · induction y j using Quot.ind with | _ p =>
    change Quot.mk _ ((if h : j = j then h ▸ p.1 else (P j).zero), p.2) = Quot.mk _ p
    rw [dif_pos rfl]
  · intro i hij
    induction y i using Quot.ind with | _ p =>
    change Quot.mk _ ((if h : j = i then h ▸ p.1 else (P j).zero), p.2) = (LocMod A g (P j)).zero
    rw [dif_neg hij.symm]
    exact (locMod_eq_zero_iff g (P j) _).2 ⟨0, mod_act_zero (P j) _⟩

private theorem locFin_right_inv (A : CommRing) (g : A.Carrier) {k : Nat} (P : Fin k → Mod A)
    (x : (LocMod A g (FinProdMod P)).Carrier) :
    (prodToLocFin A g P).toFun ((locFinToProd A g P).toFun x) = x := by
  induction x using Quot.ind with | _ p =>
  have hsum_loc : ∀ (l : Nat) (h : Fin l → (FinProdMod P).Carrier),
      abFinSum (LocMod A g (FinProdMod P)).toAbGroup l (fun i => Quot.mk _ (h i, p.2)) =
      Quot.mk _ (abFinSum (FinProdMod P).toAbGroup l h, p.2) := by
    intro l; induction l with
    | zero => intro _; exact ((locMod_eq_zero_iff g (FinProdMod P) _).2 ⟨0, mod_act_zero _ _⟩).symm
    | succ m ih =>
      intro h
      change (LocMod A g (FinProdMod P)).add
        (abFinSum (LocMod A g (FinProdMod P)).toAbGroup m (fun i => Quot.mk _ (h i.castSucc, p.2)))
        (Quot.mk _ (h (Fin.last m), p.2)) = _
      rw [ih]
      apply locMod_sound 0; dsimp only [ringPow]
      change (FinProdMod P).act A.one ((FinProdMod P).add
        ((FinProdMod P).act (ringPow A g p.2) ((FinProdMod P).add
          ((FinProdMod P).act (ringPow A g p.2) (abFinSum (FinProdMod P).toAbGroup m (fun i => h i.castSucc)))
          ((FinProdMod P).act (ringPow A g p.2) (h (Fin.last m)))))
        ((FinProdMod P).neg ((FinProdMod P).act (ringPow A g (p.2 + p.2))
          ((FinProdMod P).add (abFinSum (FinProdMod P).toAbGroup m (fun i => h i.castSucc)) (h (Fin.last m)))))) = (FinProdMod P).zero
      rw [(FinProdMod P).one_act, ringPow_add, (FinProdMod P).mul_act,
          (FinProdMod P).act_add, (FinProdMod P).act_add, (FinProdMod P).act_add, ab_add_right_neg (FinProdMod P).toAbGroup]
  change abFinSum (LocMod A g (FinProdMod P)).toAbGroup k
    (fun i => Quot.mk _ ((finProdInj P i).toFun (p.1 i), p.2)) = Quot.mk _ p
  rw [hsum_loc]
  congr 1; apply Prod.ext
  · funext j
    have heval : ∀ (l : Nat) (h : Fin l → (FinProdMod P).Carrier),
        abFinSum (FinProdMod P).toAbGroup l h j = abFinSum (P j).toAbGroup l (fun i => h i j) := by
      intro l; induction l with
      | zero => intro _; rfl
      | succ m ih =>
        intro h
        change (P j).add (abFinSum (FinProdMod P).toAbGroup m (fun i => h i.castSucc) j) (h (Fin.last m) j) = _
        rw [ih]; rfl
    dsimp only
    rw [heval, abFinSum_single (P j).toAbGroup j]
    · dsimp only [finProdInj]
      split
      · rfl
      · contradiction
    · intro i hij; dsimp [finProdInj]; rw [dif_neg hij.symm]
  · rfl

-- Localization commutes with finite products indexed by (Fin m → Fin k)
private def TupleProdMod {A : CommRing} {k : Nat} (m : Nat) (P : (Fin m → Fin k) → Mod A) : Mod A where
  Carrier := ∀ σ : Fin m → Fin k, (P σ).Carrier
  zero := fun σ => (P σ).zero
  add := fun x y σ => (P σ).add (x σ) (y σ)
  neg := fun x σ => (P σ).neg (x σ)
  add_assoc := fun x y z => funext fun σ => (P σ).add_assoc (x σ) (y σ) (z σ)
  zero_add := fun x => funext fun σ => (P σ).zero_add (x σ)
  add_zero := fun x => funext fun σ => (P σ).add_zero (x σ)
  add_left_neg := fun x => funext fun σ => (P σ).add_left_neg (x σ)
  add_comm := fun x y => funext fun σ => (P σ).add_comm (x σ) (y σ)
  act := fun a x σ => (P σ).act a (x σ)
  act_add := fun a x y => funext fun σ => (P σ).act_add a (x σ) (y σ)
  add_act := fun a b x => funext fun σ => (P σ).add_act a b (x σ)
  mul_act := fun a b x => funext fun σ => (P σ).mul_act a b (x σ)
  one_act := fun x => funext fun σ => (P σ).one_act (x σ)

private def tupleProdProj {A : CommRing} {k : Nat} (m : Nat) (P : (Fin m → Fin k) → Mod A)
    (σ : Fin m → Fin k) : ModHom (TupleProdMod m P) (P σ) where
  toFun := fun x => x σ
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

private def snocIdx {m k : Nat} (τ : Fin m → Fin k) (i : Fin k) : Fin (m + 1) → Fin k :=
  fun j => if h : j.val < m then τ ⟨j.val, h⟩ else i

private theorem snocIdx_castSucc {m k : Nat} (τ : Fin m → Fin k) (i : Fin k) :
    (fun j : Fin m => snocIdx τ i j.castSucc) = τ := by
  funext j; dsimp only [snocIdx]
  split
  · rfl
  · rename_i h; exfalso; exact h j.isLt

private theorem snocIdx_last {m k : Nat} (τ : Fin m → Fin k) (i : Fin k) :
    snocIdx τ i (Fin.last m) = i := by
  dsimp [snocIdx, Fin.last]; rw [dif_neg (Nat.lt_irrefl m)]

private theorem snocIdx_eta {m k : Nat} (σ : Fin (m + 1) → Fin k) :
    snocIdx (fun j : Fin m => σ j.castSucc) (σ (Fin.last m)) = σ := by
  funext j; dsimp only [snocIdx]; split
  · rfl
  · rename_i h; congr 1; apply Fin.ext; have := j.isLt; dsimp [Fin.last]; omega

private def locTupleToProd (A : CommRing) (g : A.Carrier) {k : Nat} (m : Nat)
    (P : (Fin m → Fin k) → Mod A) :
    ModHom (LocMod A g (TupleProdMod m P)) (TupleProdMod m (fun σ => LocMod A g (P σ))) where
  toFun := fun x σ => (locModMap A g (tupleProdProj m P σ)).toFun x
  map_zero := funext fun σ => (locModMap A g (tupleProdProj m P σ)).map_zero
  map_add := fun x y => funext fun σ => (locModMap A g (tupleProdProj m P σ)).map_add x y
  map_neg := fun x => funext fun σ => (locModMap A g (tupleProdProj m P σ)).map_neg x
  map_act := fun a x => funext fun σ => (locModMap A g (tupleProdProj m P σ)).map_act a x

private theorem locTuple_isIso (A : CommRing) (g : A.Carrier) {k : Nat} :
    ∀ (m : Nat) (P : (Fin m → Fin k) → Mod A), IsModIso (locTupleToProd A g m P)
  | 0, P => by
    let invHom : ModHom (TupleProdMod 0 (fun σ => LocMod A g (P σ))) (LocMod A g (TupleProdMod 0 P)) :=
      { toFun := fun y =>
          (locModMap A g
            { toFun := fun u σ => (show Fin.elim0 = σ from funext (fun j => Fin.elim0 j)) ▸ u
              map_zero := funext fun σ => by
                have h : Fin.elim0 = σ := funext (fun j => Fin.elim0 j)
                subst h; rfl
              map_add := fun u v => funext fun σ => by
                have h : Fin.elim0 = σ := funext (fun j => Fin.elim0 j)
                subst h; rfl
              map_neg := fun u => funext fun σ => by
                have h : Fin.elim0 = σ := funext (fun j => Fin.elim0 j)
                subst h; rfl
              map_act := fun a u => funext fun σ => by
                have h : Fin.elim0 = σ := funext (fun j => Fin.elim0 j)
                subst h; rfl }).toFun (y Fin.elim0)
        map_zero := (locModMap A g _).map_zero
        map_add := fun y₁ y₂ => (locModMap A g _).map_add (y₁ Fin.elim0) (y₂ Fin.elim0)
        map_neg := fun y => (locModMap A g _).map_neg (y Fin.elim0)
        map_act := fun a y => (locModMap A g _).map_act a (y Fin.elim0) }
    refine ⟨invHom, ?_, ?_⟩
    · intro x; induction x using Quot.ind with | _ p =>
      change Quot.mk _ _ = Quot.mk _ _
      congr 1; apply Prod.ext
      · funext σ; have h : Fin.elim0 = σ := funext (fun j => Fin.elim0 j); subst h; rfl
      · rfl
    · intro y; funext σ
      have h : Fin.elim0 = σ := funext (fun j => Fin.elim0 j); subst h
      dsimp only [locTupleToProd, invHom, locModMap, tupleProdProj]
      generalize hz : y Fin.elim0 = z
      induction z using Quot.ind with | _ p => rfl
  | m + 1, P => by
    -- Split (Fin (m+1) → Fin k) into (Fin k) × (Fin m → Fin k)
    let Q : Fin k → Mod A := fun i => TupleProdMod m (fun τ => P (snocIdx τ i))
    let splitFwd : ModHom (TupleProdMod (m + 1) P) (FinProdMod Q) :=
      { toFun := fun x i τ => x (snocIdx τ i)
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl
        map_act := fun _ _ => rfl }
    have hcast0 : ∀ (σ₁ σ₂ : Fin (m + 1) → Fin k) (e : σ₁ = σ₂), e ▸ (P σ₁).zero = (P σ₂).zero :=
      fun _ _ e => by subst e; rfl
    have hcastAdd : ∀ (σ₁ σ₂ : Fin (m + 1) → Fin k) (e : σ₁ = σ₂) (u v : (P σ₁).Carrier),
        e ▸ (P σ₁).add u v = (P σ₂).add (e ▸ u) (e ▸ v) :=
      fun _ _ e _ _ => by subst e; rfl
    have hcastNeg : ∀ (σ₁ σ₂ : Fin (m + 1) → Fin k) (e : σ₁ = σ₂) (u : (P σ₁).Carrier),
        e ▸ (P σ₁).neg u = (P σ₂).neg (e ▸ u) :=
      fun _ _ e _ => by subst e; rfl
    have hcastAct : ∀ (σ₁ σ₂ : Fin (m + 1) → Fin k) (e : σ₁ = σ₂) (a : A.Carrier) (u : (P σ₁).Carrier),
        e ▸ (P σ₁).act a u = (P σ₂).act a (e ▸ u) :=
      fun _ _ e _ _ => by subst e; rfl
    let splitBwd : ModHom (FinProdMod Q) (TupleProdMod (m + 1) P) :=
      { toFun := fun x σ => (snocIdx_eta σ) ▸ x (σ (Fin.last m)) (fun j => σ j.castSucc)
        map_zero := funext fun σ => hcast0 _ σ (snocIdx_eta σ)
        map_add := fun x y => funext fun σ => hcastAdd _ σ (snocIdx_eta σ) _ _
        map_neg := fun x => funext fun σ => hcastNeg _ σ (snocIdx_eta σ) _
        map_act := fun a x => funext fun σ => hcastAct _ σ (snocIdx_eta σ) a _ }
    have hIH : ∀ i : Fin k, IsModIso (locTupleToProd A g m (fun τ => P (snocIdx τ i))) :=
      fun i => locTuple_isIso A g m (fun τ => P (snocIdx τ i))
    let invI : ∀ i : Fin k, ModHom (TupleProdMod m (fun τ => LocMod A g (P (snocIdx τ i)))) (LocMod A g (Q i)) :=
      fun i => Classical.choose (hIH i)
    have hinvI_spec : ∀ i,
        (∀ x, (invI i).toFun ((locTupleToProd A g m (fun τ => P (snocIdx τ i))).toFun x) = x) ∧
        (∀ y, (locTupleToProd A g m (fun τ => P (snocIdx τ i))).toFun ((invI i).toFun y) = y) :=
      fun i => Classical.choose_spec (hIH i)
    let invHom : ModHom (TupleProdMod (m + 1) (fun σ => LocMod A g (P σ))) (LocMod A g (TupleProdMod (m + 1) P)) :=
      { toFun := fun y =>
          (locModMap A g splitBwd).toFun
            ((prodToLocFin A g Q).toFun (fun i => (invI i).toFun (fun τ => y (snocIdx τ i))))
        map_zero := by
          have h0 : (fun i => (invI i).toFun (fun τ => (LocMod A g (P (snocIdx τ i))).zero)) =
              (FinProdMod (fun i => LocMod A g (Q i))).zero := funext fun i => (invI i).map_zero
          change (locModMap A g splitBwd).toFun ((prodToLocFin A g Q).toFun _) = _
          erw [h0, (prodToLocFin A g Q).map_zero, (locModMap A g splitBwd).map_zero]
        map_add := fun y₁ y₂ => by
          have ha : (fun i => (invI i).toFun (fun τ => (LocMod A g (P (snocIdx τ i))).add (y₁ (snocIdx τ i)) (y₂ (snocIdx τ i)))) =
              (FinProdMod (fun i => LocMod A g (Q i))).add
                (fun i => (invI i).toFun (fun τ => y₁ (snocIdx τ i)))
                (fun i => (invI i).toFun (fun τ => y₂ (snocIdx τ i))) :=
            funext fun i => (invI i).map_add (fun τ => y₁ (snocIdx τ i)) (fun τ => y₂ (snocIdx τ i))
          change (locModMap A g splitBwd).toFun ((prodToLocFin A g Q).toFun _) = _
          erw [ha, (prodToLocFin A g Q).map_add, (locModMap A g splitBwd).map_add]
        map_neg := fun y => by
          have hn : (fun i => (invI i).toFun (fun τ => (LocMod A g (P (snocIdx τ i))).neg (y (snocIdx τ i)))) =
              (FinProdMod (fun i => LocMod A g (Q i))).neg (fun i => (invI i).toFun (fun τ => y (snocIdx τ i))) :=
            funext fun i => (invI i).map_neg (fun τ => y (snocIdx τ i))
          change (locModMap A g splitBwd).toFun ((prodToLocFin A g Q).toFun _) = _
          erw [hn, (prodToLocFin A g Q).map_neg, (locModMap A g splitBwd).map_neg]
        map_act := fun a y => by
          have hact : (fun i => (invI i).toFun (fun τ => (LocMod A g (P (snocIdx τ i))).act a (y (snocIdx τ i)))) =
              (FinProdMod (fun i => LocMod A g (Q i))).act a (fun i => (invI i).toFun (fun τ => y (snocIdx τ i))) :=
            funext fun i => (invI i).map_act a (fun τ => y (snocIdx τ i))
          change (locModMap A g splitBwd).toFun ((prodToLocFin A g Q).toFun _) = _
          erw [hact, (prodToLocFin A g Q).map_act, (locModMap A g splitBwd).map_act] }
    refine ⟨invHom, ?_, ?_⟩
    · intro x
      have hmid : (fun i => (invI i).toFun (fun τ => (locTupleToProd A g (m + 1) P).toFun x (snocIdx τ i))) =
          (locFinToProd A g Q).toFun ((locModMap A g splitFwd).toFun x) := by
        funext i
        have h1 : (fun τ => (locTupleToProd A g (m + 1) P).toFun x (snocIdx τ i)) =
            (locTupleToProd A g m (fun τ => P (snocIdx τ i))).toFun
              ((locFinToProd A g Q).toFun ((locModMap A g splitFwd).toFun x) i) := by
          induction x using Quot.ind with | _ p => rfl
        rw [h1, (hinvI_spec i).1]
      change (locModMap A g splitBwd).toFun ((prodToLocFin A g Q).toFun _) = x
      rw [hmid, locFin_right_inv]
      induction x using Quot.ind with | _ p =>
      change Quot.mk (LocModRel A g (TupleProdMod (m + 1) P)) _ = Quot.mk (LocModRel A g (TupleProdMod (m + 1) P)) _
      congr 1; apply Prod.ext
      · funext σ
        dsimp only [splitBwd, splitFwd]
        have hstep : ∀ (σ₁ σ₂ : Fin (m + 1) → Fin k) (e : σ₁ = σ₂), e ▸ p.1 σ₁ = p.1 σ₂ :=
          fun _ _ e => by subst e; rfl
        exact hstep _ σ (snocIdx_eta σ)
      · rfl
    · intro y; funext σ
      have hcomm : ∀ z : (LocMod A g (FinProdMod Q)).Carrier,
          (locTupleToProd A g (m + 1) P).toFun ((locModMap A g splitBwd).toFun z) σ =
          (snocIdx_eta σ) ▸
            (locTupleToProd A g m (fun τ => P (snocIdx τ (σ (Fin.last m))))).toFun
              ((locFinToProd A g Q).toFun z (σ (Fin.last m))) (fun j => σ j.castSucc) := by
        intro z; induction z using Quot.ind with | _ p =>
        have hstep : ∀ (σ₁ σ₂ : Fin (m + 1) → Fin k) (e : σ₁ = σ₂) (u : (P σ₁).Carrier) (n : Nat),
            (Quot.mk (LocModRel A g (P σ₂)) (e ▸ u, n) : (LocMod A g (P σ₂)).Carrier) =
            e ▸ (Quot.mk (LocModRel A g (P σ₁)) (u, n) : (LocMod A g (P σ₁)).Carrier) :=
          fun _ _ e _ _ => by subst e; rfl
        exact hstep _ σ (snocIdx_eta σ) (p.1 (σ (Fin.last m)) (fun j => σ j.castSucc)) p.2
      change (locTupleToProd A g (m + 1) P).toFun ((locModMap A g splitBwd).toFun _) σ = y σ
      rw [hcomm]
      erw [locFin_left_inv, (hinvI_spec (σ (Fin.last m))).2]
      have hstep : ∀ (σ₁ σ₂ : Fin (m + 1) → Fin k) (e : σ₁ = σ₂), e ▸ y σ₁ = y σ₂ :=
        fun _ _ e => by subst e; rfl
      exact hstep _ σ (snocIdx_eta σ)

-- Build the Amitsur ≅ Čech cochain isomorphism Φ n recursively!
private def amitsurToCech (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ n : Nat, ModHom (amitsurObj (ProdLocAlg A f) M n) (cechObj A f M n)
  | 0 => ModHom.id M
  | 1 =>
    { toFun := fun u σ =>
        (locModCast M (A.one_mul (f (σ (Fin.last 0)))).symm).toFun
          ((prodLocTensorToMod A f M).toFun u (σ (Fin.last 0)))
      map_zero := funext fun σ => by
        erw [(prodLocTensorToMod A f M).map_zero]
        exact (locModCast M _).map_zero
      map_add := fun u v => funext fun σ => by
        erw [(prodLocTensorToMod A f M).map_add]
        exact (locModCast M _).map_add _ _
      map_neg := fun u => funext fun σ => by
        erw [(prodLocTensorToMod A f M).map_neg]
        exact (locModCast M _).map_neg _
      map_act := fun a u => funext fun σ => by
        erw [(prodLocTensorToMod A f M).map_act]
        exact (locModCast M _).map_act a _ }
  | n + 2 =>
    let prev := amitsurToCech A f M (n + 1)
    let P : (Fin (n + 1) → Fin k) → Mod A := fun τ => LocMod A (tupleProd A f (n + 1) τ) M
    { toFun := fun u σ =>
        let τ : Fin (n + 1) → Fin k := fun j => σ j.castSucc
        let i : Fin k := σ (Fin.last (n + 1))
        (iterLocToProd A (tupleProd A f (n + 1) τ) (f i) M).toFun
          ((locTupleToProd A (f i) (n + 1) P).toFun
            ((prodLocTensorToMod A f (cechObj A f M (n + 1))).toFun
              ((modTensorMap prev (ModHom.id (ProdLocAlg A f).toMod)).toFun u) i) τ)
      map_zero := funext fun σ => by
        erw [(modTensorMap prev (ModHom.id (ProdLocAlg A f).toMod)).map_zero,
             (prodLocTensorToMod A f (cechObj A f M (n + 1))).map_zero]
        exact (iterLocToProd A _ _ M).map_zero
      map_add := fun u v => funext fun σ => by
        erw [(modTensorMap prev (ModHom.id (ProdLocAlg A f).toMod)).map_add,
             (prodLocTensorToMod A f (cechObj A f M (n + 1))).map_add]
        change (iterLocToProd A _ _ M).toFun
          ((locTupleToProd A (f (σ (Fin.last (n + 1)))) (n + 1) P).toFun
            ((LocMod A _ _).add _ _) _) = _
        erw [(locTupleToProd A _ (n + 1) P).map_add]
        exact (iterLocToProd A _ _ M).map_add _ _
      map_neg := fun u => funext fun σ => by
        erw [(modTensorMap prev (ModHom.id (ProdLocAlg A f).toMod)).map_neg,
             (prodLocTensorToMod A f (cechObj A f M (n + 1))).map_neg]
        change (iterLocToProd A _ _ M).toFun
          ((locTupleToProd A (f (σ (Fin.last (n + 1)))) (n + 1) P).toFun
            ((LocMod A _ _).neg _) _) = _
        erw [(locTupleToProd A _ (n + 1) P).map_neg]
        exact (iterLocToProd A _ _ M).map_neg _
      map_act := fun a u => funext fun σ => by
        erw [(modTensorMap prev (ModHom.id (ProdLocAlg A f).toMod)).map_act,
             (prodLocTensorToMod A f (cechObj A f M (n + 1))).map_act]
        change (iterLocToProd A _ _ M).toFun
          ((locTupleToProd A (f (σ (Fin.last (n + 1)))) (n + 1) P).toFun
            ((LocMod A _ _).act a _) _) = _
        erw [(locTupleToProd A _ (n + 1) P).map_act]
        exact (iterLocToProd A _ _ M).map_act a _ }

private theorem amitsurToCech_isIso (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ n : Nat, IsModIso (amitsurToCech A f M n)
  | 0 => ⟨ModHom.id M, fun _ => rfl, fun _ => rfl⟩
  | 1 => by
    let inv1 : ModHom (cechObj A f M 1) (amitsurObj (ProdLocAlg A f) M 1) :=
      { toFun := fun y =>
          (prodLocModToTensor A f M).toFun
            (fun i => (locModCast M (A.one_mul (f i))).toFun (y (fun _ => i)))
        map_zero := by
          have h0 : (fun i => (locModCast M (A.one_mul (f i))).toFun ((cechObj A f M 1).zero (fun _ => i))) =
              (ProdLocMod A f M).zero := funext fun i => (locModCast M _).map_zero
          erw [h0, (prodLocModToTensor A f M).map_zero]; rfl
        map_add := fun y₁ y₂ => by
          have ha : (fun i => (locModCast M (A.one_mul (f i))).toFun ((cechObj A f M 1).add y₁ y₂ (fun _ => i))) =
              (ProdLocMod A f M).add
                (fun i => (locModCast M (A.one_mul (f i))).toFun (y₁ (fun _ => i)))
                (fun i => (locModCast M (A.one_mul (f i))).toFun (y₂ (fun _ => i))) :=
            funext fun i => (locModCast M _).map_add _ _
          erw [ha, (prodLocModToTensor A f M).map_add]; rfl
        map_neg := fun y => by
          have hn : (fun i => (locModCast M (A.one_mul (f i))).toFun ((cechObj A f M 1).neg y (fun _ => i))) =
              (ProdLocMod A f M).neg (fun i => (locModCast M (A.one_mul (f i))).toFun (y (fun _ => i))) :=
            funext fun i => (locModCast M _).map_neg _
          erw [hn, (prodLocModToTensor A f M).map_neg]; rfl
        map_act := fun a y => by
          have hact : (fun i => (locModCast M (A.one_mul (f i))).toFun ((cechObj A f M 1).act a y (fun _ => i))) =
              (ProdLocMod A f M).act a (fun i => (locModCast M (A.one_mul (f i))).toFun (y (fun _ => i))) :=
            funext fun i => (locModCast M _).map_act a _
          erw [hact, (prodLocModToTensor A f M).map_act]; rfl }
    refine ⟨inv1, ?_, ?_⟩
    · intro u
      have hcancel : ∀ {g₁ g₂ : A.Carrier} (e : g₁ = g₂) (x : (LocMod A g₁ M).Carrier),
          (locModCast M e.symm).toFun ((locModCast M e).toFun x) = x := fun e _ => by subst e; rfl
      have hcast : (fun i => (locModCast M (A.one_mul (f i))).toFun
          ((locModCast M (A.one_mul (f i)).symm).toFun ((prodLocTensorToMod A f M).toFun u i))) =
          (prodLocTensorToMod A f M).toFun u :=
        funext fun i => hcancel (A.one_mul (f i)).symm _
      change (prodLocModToTensor A f M).toFun _ = u
      erw [hcast, prodLocTensor_right_inv]
    · intro y; funext σ
      have hcancel : ∀ {g₁ g₂ : A.Carrier} (e : g₁ = g₂) (x : (LocMod A g₁ M).Carrier),
          (locModCast M e.symm).toFun ((locModCast M e).toFun x) = x := fun e _ => by subst e; rfl
      have hσ : (fun _ : Fin 1 => σ (Fin.last 0)) = σ :=
        funext fun j => by congr 1; apply Fin.ext; have := j.isLt; dsimp [Fin.last]; omega
      change (locModCast M (A.one_mul (f (σ (Fin.last 0)))).symm).toFun
        ((prodLocTensorToMod A f M).toFun ((prodLocModToTensor A f M).toFun _) (σ (Fin.last 0))) = y σ
      erw [prodLocTensor_left_inv]
      dsimp only
      have hfin : ∀ (σ₁ σ₂ : Fin 1 → Fin k) (e : σ₁ = σ₂)
          (h1 : f (σ₂ (Fin.last 0)) = A.mul A.one (f (σ₂ (Fin.last 0))))
          (h2 : A.mul A.one (f (σ₁ (Fin.last 0))) = f (σ₂ (Fin.last 0))),
          (locModCast M h1).toFun ((locModCast M h2).toFun (y σ₁)) = y σ₂ := by
        intro σ₁ σ₂ e h1 h2; subst e; exact hcancel h2 (y σ₁)
      exact hfin _ σ hσ (A.one_mul (f (σ (Fin.last 0)))).symm (A.one_mul (f (σ (Fin.last 0))))
  | n + 2 => by
    rcases amitsurToCech_isIso A f M (n + 1) with ⟨invPrev, hPrevL, hPrevR⟩
    let P : (Fin (n + 1) → Fin k) → Mod A := fun τ => LocMod A (tupleProd A f (n + 1) τ) M
    have hTup : ∀ i : Fin k, IsModIso (locTupleToProd A (f i) (n + 1) P) :=
      fun i => locTuple_isIso A (f i) (n + 1) P
    let invTup : ∀ i : Fin k, ModHom (TupleProdMod (n + 1) (fun τ => LocMod A (f i) (P τ)))
        (LocMod A (f i) (cechObj A f M (n + 1))) :=
      fun i => Classical.choose (hTup i)
    have hTup_spec : ∀ i,
        (∀ x, (invTup i).toFun ((locTupleToProd A (f i) (n + 1) P).toFun x) = x) ∧
        (∀ y, (locTupleToProd A (f i) (n + 1) P).toFun ((invTup i).toFun y) = y) :=
      fun i => Classical.choose_spec (hTup i)
    have hsnoc : ∀ (τ : Fin (n + 1) → Fin k) (i : Fin k),
        tupleProd A f (n + 2) (snocIdx τ i) = A.mul (tupleProd A f (n + 1) τ) (f i) := fun τ i => by
      change A.mul (tupleProd A f (n + 1) (fun j => snocIdx τ i j.castSucc)) (f (snocIdx τ i (Fin.last (n + 1)))) = _
      rw [snocIdx_castSucc, snocIdx_last]
    -- Step 1: y : cechObj (n+2) -> ProdLocMod A f (cechObj (n+1))
    let toProd : ModHom (cechObj A f M (n + 2)) (ProdLocMod A f (cechObj A f M (n + 1))) :=
      { toFun := fun y i =>
          (invTup i).toFun (fun τ =>
            (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun
              ((locModCast M (hsnoc τ i)).toFun (y (snocIdx τ i))))
        map_zero := funext fun i => by
          have h0 : (fun τ => (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun
              ((locModCast M (hsnoc τ i)).toFun ((cechObj A f M (n + 2)).zero (snocIdx τ i)))) =
              (TupleProdMod (n + 1) (fun τ => LocMod A (f i) (P τ))).zero :=
            funext fun τ => by
              change (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun
                ((locModCast M (hsnoc τ i)).toFun (LocMod A _ M).zero) = _
              rw [(locModCast M (hsnoc τ i)).map_zero, (prodToIterLoc A _ _ M).map_zero]; rfl
          erw [h0, (invTup i).map_zero]; rfl
        map_add := fun y₁ y₂ => funext fun i => by
          have ha : (fun τ => (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun
              ((locModCast M (hsnoc τ i)).toFun ((cechObj A f M (n + 2)).add y₁ y₂ (snocIdx τ i)))) =
              (TupleProdMod (n + 1) (fun τ => LocMod A (f i) (P τ))).add
                (fun τ => (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun ((locModCast M (hsnoc τ i)).toFun (y₁ (snocIdx τ i))))
                (fun τ => (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun ((locModCast M (hsnoc τ i)).toFun (y₂ (snocIdx τ i)))) :=
            funext fun τ => by
              change (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun
                ((locModCast M (hsnoc τ i)).toFun ((LocMod A _ M).add _ _)) = _
              rw [(locModCast M (hsnoc τ i)).map_add, (prodToIterLoc A _ _ M).map_add]; rfl
          erw [ha, (invTup i).map_add]; rfl
        map_neg := fun y => funext fun i => by
          have hn : (fun τ => (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun
              ((locModCast M (hsnoc τ i)).toFun ((cechObj A f M (n + 2)).neg y (snocIdx τ i)))) =
              (TupleProdMod (n + 1) (fun τ => LocMod A (f i) (P τ))).neg
                (fun τ => (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun ((locModCast M (hsnoc τ i)).toFun (y (snocIdx τ i)))) :=
            funext fun τ => by
              change (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun
                ((locModCast M (hsnoc τ i)).toFun ((LocMod A _ M).neg _)) = _
              rw [(locModCast M (hsnoc τ i)).map_neg, (prodToIterLoc A _ _ M).map_neg]; rfl
          erw [hn, (invTup i).map_neg]; rfl
        map_act := fun a y => funext fun i => by
          have hact : (fun τ => (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun
              ((locModCast M (hsnoc τ i)).toFun ((cechObj A f M (n + 2)).act a y (snocIdx τ i)))) =
              (TupleProdMod (n + 1) (fun τ => LocMod A (f i) (P τ))).act a
                (fun τ => (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun ((locModCast M (hsnoc τ i)).toFun (y (snocIdx τ i)))) :=
            funext fun τ => by
              change (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun
                ((locModCast M (hsnoc τ i)).toFun ((LocMod A _ M).act a _)) = _
              rw [(locModCast M (hsnoc τ i)).map_act, (prodToIterLoc A _ _ M).map_act]; rfl
          erw [hact, (invTup i).map_act]; rfl }
    let invHom : ModHom (cechObj A f M (n + 2)) (amitsurObj (ProdLocAlg A f) M (n + 2)) :=
      ModHom.comp (modTensorMap invPrev (ModHom.id (ProdLocAlg A f).toMod))
        (ModHom.comp (prodLocModToTensor A f (cechObj A f M (n + 1))) toProd)
    refine ⟨invHom, ?_, ?_⟩
    · intro u
      have hmid : toProd.toFun ((amitsurToCech A f M (n + 2)).toFun u) =
          (prodLocTensorToMod A f (cechObj A f M (n + 1))).toFun
            ((modTensorMap (amitsurToCech A f M (n + 1)) (ModHom.id (ProdLocAlg A f).toMod)).toFun u) := by
        funext i
        have hinner : (fun τ => (prodToIterLoc A (tupleProd A f (n + 1) τ) (f i) M).toFun
            ((locModCast M (hsnoc τ i)).toFun ((amitsurToCech A f M (n + 2)).toFun u (snocIdx τ i)))) =
            (locTupleToProd A (f i) (n + 1) P).toFun
              ((prodLocTensorToMod A f (cechObj A f M (n + 1))).toFun
                ((modTensorMap (amitsurToCech A f M (n + 1)) (ModHom.id (ProdLocAlg A f).toMod)).toFun u) i) := by
          funext τ
          have hcast_eq : (locModCast M (hsnoc τ i)).toFun
              ((amitsurToCech A f M (n + 2)).toFun u (snocIdx τ i)) =
              (iterLocToProd A (tupleProd A f (n + 1) τ) (f i) M).toFun
                ((locTupleToProd A (f i) (n + 1) P).toFun
                  ((prodLocTensorToMod A f (cechObj A f M (n + 1))).toFun
                    ((modTensorMap (amitsurToCech A f M (n + 1)) (ModHom.id (ProdLocAlg A f).toMod)).toFun u) i) τ) := by
            dsimp only [amitsurToCech]
            have hstep : ∀ (τ' : Fin (n + 1) → Fin k) (i' : Fin k) (hτ : τ' = τ) (hi : i' = i)
                (heq : A.mul (tupleProd A f (n + 1) τ') (f i') = A.mul (tupleProd A f (n + 1) τ) (f i)),
                (locModCast M heq).toFun
                  ((iterLocToProd A (tupleProd A f (n + 1) τ') (f i') M).toFun
                    ((locTupleToProd A (f i') (n + 1) P).toFun
                      ((prodLocTensorToMod A f (cechObj A f M (n + 1))).toFun
                        ((modTensorMap (amitsurToCech A f M (n + 1)) (ModHom.id (ProdLocAlg A f).toMod)).toFun u) i') τ')) =
                (iterLocToProd A (tupleProd A f (n + 1) τ) (f i) M).toFun
                  ((locTupleToProd A (f i) (n + 1) P).toFun
                    ((prodLocTensorToMod A f (cechObj A f M (n + 1))).toFun
                      ((modTensorMap (amitsurToCech A f M (n + 1)) (ModHom.id (ProdLocAlg A f).toMod)).toFun u) i) τ) := by
              intro τ' i' hτ hi heq; subst hτ; subst hi; rfl
            exact hstep _ _ (snocIdx_castSucc τ i) (snocIdx_last τ i) (hsnoc τ i)
          rw [hcast_eq, iterLoc_right_inv]
        change (invTup i).toFun _ = _
        erw [hinner, (hTup_spec i).1]
      change (modTensorMap invPrev (ModHom.id (ProdLocAlg A f).toMod)).toFun
        ((prodLocModToTensor A f (cechObj A f M (n + 1))).toFun (toProd.toFun ((amitsurToCech A f M (n + 2)).toFun u))) = u
      rw [hmid, prodLocTensor_right_inv]
      have hcomp : ModHom.comp (modTensorMap invPrev (ModHom.id (ProdLocAlg A f).toMod))
          (modTensorMap (amitsurToCech A f M (n + 1)) (ModHom.id (ProdLocAlg A f).toMod)) =
          ModHom.id (amitsurObj (ProdLocAlg A f) M (n + 2)) := by
        rw [modTensorMap_comp]
        have h1 : ModHom.comp invPrev (amitsurToCech A f M (n + 1)) = ModHom.id _ := modHom_ext hPrevL
        have h2 : ModHom.comp (ModHom.id (ProdLocAlg A f).toMod) (ModHom.id (ProdLocAlg A f).toMod) = ModHom.id _ := rfl
        rw [h1, h2, modTensorMap_id]; rfl
      exact congrArg (fun φ : ModHom _ _ => φ.toFun u) hcomp
    · intro y; funext σ
      have hcomp : ModHom.comp (modTensorMap (amitsurToCech A f M (n + 1)) (ModHom.id (ProdLocAlg A f).toMod))
          (modTensorMap invPrev (ModHom.id (ProdLocAlg A f).toMod)) =
          ModHom.id (ModTensor A (cechObj A f M (n + 1)) (ProdLocAlg A f).toMod) := by
        rw [modTensorMap_comp]
        have h1 : ModHom.comp (amitsurToCech A f M (n + 1)) invPrev = ModHom.id _ := modHom_ext hPrevR
        have h2 : ModHom.comp (ModHom.id (ProdLocAlg A f).toMod) (ModHom.id (ProdLocAlg A f).toMod) = ModHom.id _ := rfl
        rw [h1, h2, modTensorMap_id]
      have hcancel : (modTensorMap (amitsurToCech A f M (n + 1)) (ModHom.id (ProdLocAlg A f).toMod)).toFun
          (invHom.toFun y) = (prodLocModToTensor A f (cechObj A f M (n + 1))).toFun (toProd.toFun y) := by
        exact congrArg (fun φ : ModHom _ _ => φ.toFun ((prodLocModToTensor A f _).toFun (toProd.toFun y))) hcomp
      dsimp only [amitsurToCech]
      rw [hcancel, prodLocTensor_left_inv]
      dsimp only [toProd]
      erw [(hTup_spec (σ (Fin.last (n + 1)))).2, iterLoc_left_inv]
      have hfin : ∀ (σ₁ σ₂ : Fin (n + 2) → Fin k) (e : σ₁ = σ₂)
          (h1 : tupleProd A f (n + 2) σ₁ = tupleProd A f (n + 2) σ₂),
          (locModCast M h1).toFun (y σ₁) = y σ₂ := by
        intro σ₁ σ₂ e h1; subst e; rfl
      exact hfin _ σ (snocIdx_eta σ) _

-- Coface commutation: Φ (n+1) ∘ amitsurCoface n r = cechCoface n r ∘ Φ n
private theorem amitsurToCech_coface (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ (n : Nat) (r : Fin (n + 1)) (x : (amitsurObj (ProdLocAlg A f) M n).Carrier),
      (amitsurToCech A f M (n + 1)).toFun ((amitsurCoface (ProdLocAlg A f) M n r).toFun x) =
        (cechCoface A f M n r).toFun ((amitsurToCech A f M n).toFun x)
  | 0, _, m => by
    funext σ
    change (locModCast M (A.one_mul (f (σ (Fin.last 0)))).symm).toFun
      (Quot.mk _ (M.act A.one m, 0)) = Quot.mk _ (m, 0)
    erw [M.one_act, locModCast_mk]; rfl
  | n + 1, r, x => by
    by_cases hlt : r.val < n + 1
    · -- r.val < n + 1: amitsurCoface (n+1) r = modTensorMap (amitsurCoface n ⟨r.val, hlt⟩) id
      have hcoface : amitsurCoface (ProdLocAlg A f) M (n + 1) r =
          modTensorMap (amitsurCoface (ProdLocAlg A f) M n ⟨r.val, hlt⟩) (ModHom.id (ProdLocAlg A f).toMod) := by
        conv => lhs; unfold amitsurCoface
        exact dif_pos hlt
      rw [hcoface]
      -- Check equality of two ModHoms out of ModTensor A (amitsurObj n) (ProdLocAlg A f).toMod on pure tensors u ⊗ b!
      exact tensor_eq_of_pure_mod
        (ModHom.comp (amitsurToCech A f M (n + 2))
          (modTensorMap (amitsurCoface (ProdLocAlg A f) M n ⟨r.val, hlt⟩) (ModHom.id (ProdLocAlg A f).toMod)))
        (ModHom.comp (cechCoface A f M (n + 1) r) (amitsurToCech A f M (n + 1)))
        (fun u b => by
          funext σ
          let τ : Fin (n + 1) → Fin k := fun j => σ j.castSucc
          let i : Fin k := σ (Fin.last (n + 1))
          have hIH := amitsurToCech_coface A f M n ⟨r.val, hlt⟩ u
          -- Unpack b i = [a / (f i)^e]
          generalize hbi : b i = bi
          induction bi using Quot.ind with | _ q =>
          cases n with
          | zero =>
            -- n = 0, r = 0, σ : Fin 2 → Fin k
            rcases r with ⟨rv, hrv⟩
            have hr0 : rv = 0 := by dsimp only at hlt; omega
            subst hr0
            have hlhs : (amitsurToCech A f M 2).toFun
                ((modTensorMap (amitsurCoface (ProdLocAlg A f) M 0 ⟨0, by omega⟩) (ModHom.id (ProdLocAlg A f).toMod)).toFun
                  (@tensorPure A M (ProdLocAlg A f).toMod u b)) σ =
                (iterLocToProd A (tupleProd A f 1 τ) (f i) M).toFun
                  (Quot.mk _ (Quot.mk _ (M.act q.1 u, 0), q.2)) := by
              dsimp only [amitsurToCech]
              change (iterLocToProd A (tupleProd A f 1 τ) (f i) M).toFun
                ((locTupleToProd A (f i) 1 _).toFun
                  ((locTensorToMod A (f i) (cechObj A f M 1)).toFun
                    (@tensorPure A (cechObj A f M 1) (LocAlg A (f i)).toMod
                      ((amitsurToCech A f M 1).toFun ((amitsurCoface (ProdLocAlg A f) M 0 ⟨0, by omega⟩).toFun u)) (b i))) τ) = _
              rw [hIH, hbi]
              rfl
            have hrhs : (cechCoface A f M 1 ⟨0, by omega⟩).toFun
                ((amitsurToCech A f M 1).toFun (@tensorPure A M (ProdLocAlg A f).toMod u b)) σ =
                (locModCast M (tupleProd_omit A f 1 ⟨0, by omega⟩ σ).down).toFun
                  ((locResHom M (tupleProd A f 1 (fun j => σ (omitIdx ⟨0, by omega⟩ j))) (f (σ ⟨0, by omega⟩))).toFun
                    (Quot.mk _ (M.act q.1 u, q.2))) := by
              dsimp only [cechCoface, amitsurToCech]
              congr 1; congr 1
              change (locModCast M _).toFun
                ((locTensorToMod A (f i) M).toFun
                  (@tensorPure A M (LocAlg A (f i)).toMod u (b i))) = _
              rw [hbi]
              exact locModCast_mk M _ _ _
            change (amitsurToCech A f M 2).toFun _ σ = (cechCoface A f M 1 ⟨0, by omega⟩).toFun _ σ
            erw [hlhs, hrhs, locModCast_mk]
            change Quot.mk _ (M.act (A.mul A.one (ringPow A (tupleProd A f 1 τ) q.2)) (M.act q.1 u), 0 + q.2) =
              Quot.mk _ (M.act (ringPow A (f (σ ⟨0, by omega⟩)) q.2) (M.act q.1 u), q.2)
            have hτ1 : tupleProd A f 1 τ = A.mul A.one (f (σ ⟨0, by omega⟩)) := rfl
            rw [A.one_mul, hτ1, A.one_mul]
            congr 1; exact Prod.ext rfl (Nat.zero_add q.2)
          | succ m =>
            -- General case n = m + 1 ≥ 1: use locResHom_iterLocToProd_comm!
            have hlhs : (amitsurToCech A f M (m + 3)).toFun
                ((modTensorMap (amitsurCoface (ProdLocAlg A f) M (m + 1) ⟨r.val, hlt⟩) (ModHom.id (ProdLocAlg A f).toMod)).toFun
                  (@tensorPure A (amitsurObj (ProdLocAlg A f) M (m + 1)) (ProdLocAlg A f).toMod u b)) σ =
                (iterLocToProd A (tupleProd A f (m + 2) τ) (f i) M).toFun
                  (Quot.mk _ ((LocMod A (tupleProd A f (m + 2) τ) M).act q.1
                    ((cechCoface A f M (m + 1) ⟨r.val, hlt⟩).toFun ((amitsurToCech A f M (m + 1)).toFun u) τ), q.2)) := by
              dsimp only [amitsurToCech]
              change (iterLocToProd A (tupleProd A f (m + 2) τ) (f i) M).toFun
                ((locTupleToProd A (f i) (m + 2) _).toFun
                  ((locTensorToMod A (f i) (cechObj A f M (m + 2))).toFun
                    (@tensorPure A (cechObj A f M (m + 2)) (LocAlg A (f i)).toMod
                      ((amitsurToCech A f M (m + 2)).toFun
                        ((amitsurCoface (ProdLocAlg A f) M (m + 1) ⟨r.val, hlt⟩).toFun u)) (b i))) τ) = _
              rw [hIH, hbi]
              rfl
            let σ' : Fin (m + 2) → Fin k := fun j => σ (omitIdx r j)
            have hσ'_cast : (fun j : Fin (m + 1) => σ' j.castSucc) = (fun j : Fin (m + 1) => τ (omitIdx ⟨r.val, hlt⟩ j)) := by
              funext j; dsimp [σ', τ, omitIdx, Fin.castSucc]
              by_cases hj : j.val < r.val <;> simp [hj]
            have hσ'_last : σ' (Fin.last (m + 1)) = i := by
              dsimp only [σ', i, omitIdx, Fin.last]
              by_cases hc : m + 1 < r.val
              · omega
              · simp only [dif_neg hc]
            have hrhs : (cechCoface A f M (m + 2) r).toFun
                ((amitsurToCech A f M (m + 2)).toFun
                  (@tensorPure A (amitsurObj (ProdLocAlg A f) M (m + 1)) (ProdLocAlg A f).toMod u b)) σ =
                (locModCast M (tupleProd_omit A f (m + 2) r σ).down).toFun
                  ((locResHom M (tupleProd A f (m + 2) σ') (f (σ r))).toFun
                    ((iterLocToProd A (tupleProd A f (m + 1) (fun j => σ' j.castSucc)) (f (σ' (Fin.last (m + 1)))) M).toFun
                      (Quot.mk _ ((LocMod A _ M).act q.1
                        ((amitsurToCech A f M (m + 1)).toFun u (fun j => σ' j.castSucc)), q.2)))) := by
              dsimp only [cechCoface, amitsurToCech]
              congr 1; congr 1
              change (iterLocToProd A _ _ M).toFun
                ((locTupleToProd A (f (σ' (Fin.last (m + 1)))) (m + 1) _).toFun
                  ((locTensorToMod A (f (σ' (Fin.last (m + 1)))) (cechObj A f M (m + 1))).toFun
                    (@tensorPure A (cechObj A f M (m + 1)) (LocAlg A (f (σ' (Fin.last (m + 1))))).toMod
                      ((amitsurToCech A f M (m + 1)).toFun u) (b (σ' (Fin.last (m + 1)))))) (fun j => σ' j.castSucc)) = _
              rw [hσ'_last, hbi]
              rfl
            change (amitsurToCech A f M (m + 3)).toFun _ σ = (cechCoface A f M (m + 2) r).toFun _ σ
            rw [hlhs, hrhs]
            -- Align tupleProd (m+2) τ = A.mul g (f (σ r)) via tupleProd_omit
            let g := tupleProd A f (m + 1) (fun j => τ (omitIdx ⟨r.val, hlt⟩ j))
            have hτ_eq : A.mul g (f (σ r)) = tupleProd A f (m + 2) τ :=
              (tupleProd_omit A f (m + 1) ⟨r.val, hlt⟩ τ).down
            have hσ'_eq : tupleProd A f (m + 2) σ' = A.mul g (f i) := by
              change A.mul (tupleProd A f (m + 1) (fun j => σ' j.castSucc)) (f (σ' (Fin.last (m + 1)))) = A.mul g (f i)
              rw [hσ'_cast, hσ'_last]
            have hcomm : A.mul (A.mul g (f (σ r))) (f i) = A.mul (A.mul g (f i)) (f (σ r)) := by let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
            -- Use locResHom_iterLocToProd_comm after rewriting hτ_eq, hσ'_cast, hσ'_last
            have hcore := locResHom_iterLocToProd_comm A g (f (σ r)) (f i) M hcomm q.1 q.2
              ((amitsurToCech A f M (m + 1)).toFun u (fun j => τ (omitIdx ⟨r.val, hlt⟩ j)))
            -- Substitute equalities cleanly via generalize + subst
            have hτ_val : τ ⟨r.val, hlt⟩ = σ r := rfl
            dsimp only [cechCoface]
            rw [← (locModCast M _).map_act, ← (locResHom M _ _).map_act]
            -- Reduce both sides to Quot.mk with explicit numerator and exponent
            generalize hw : (amitsurToCech A f M (m + 1)).toFun u (fun j => τ (omitIdx ⟨r.val, hlt⟩ j)) = w
            have hw' : (amitsurToCech A f M (m + 1)).toFun u (fun j => σ' j.castSucc) =
                (locModCast M (by rw [hσ'_cast])).toFun w := by
              rw [← hw]; generalize h1 : (fun j : Fin (m + 1) => σ' j.castSucc) = a at hσ'_cast ⊢
              subst hσ'_cast; rfl
            rw [hw']
            induction w using Quot.ind with | _ p =>
            rw [locModCast_mk]
            have hLHS_mk : (iterLocToProd A (tupleProd A f (m + 2) τ) (f i) M).toFun
                (Quot.mk _ ((locModCast M (tupleProd_omit A f (m + 1) ⟨r.val, hlt⟩ τ).down).toFun
                  ((locResHom M g (f (τ ⟨r.val, hlt⟩))).toFun ((LocMod A g M).act q.1 (Quot.mk _ p))), q.2)) =
                Quot.mk _ (M.act (A.mul (ringPow A (f i) p.2) (ringPow A (tupleProd A f (m + 2) τ) q.2))
                  (M.act (ringPow A (f (σ r)) p.2) (M.act q.1 p.1)), p.2 + q.2) := by
              change (iterLocToProd A (tupleProd A f (m + 2) τ) (f i) M).toFun
                (Quot.mk _ ((locModCast M (tupleProd_omit A f (m + 1) ⟨r.val, hlt⟩ τ).down).toFun
                  (Quot.mk _ (M.act (ringPow A (f (σ r)) p.2) (M.act q.1 p.1), p.2)), q.2)) = _
              rw [locModCast_mk]; rfl
            have hRHS_mk : (locModCast M (tupleProd_omit A f (m + 2) r σ).down).toFun
                ((locResHom M (tupleProd A f (m + 2) σ') (f (σ r))).toFun
                  ((iterLocToProd A (tupleProd A f (m + 1) (fun j => σ' j.castSucc)) (f (σ' (Fin.last (m + 1)))) M).toFun
                    (Quot.mk _ ((LocMod A _ M).act q.1 (Quot.mk _ p), q.2)))) =
                Quot.mk _ (M.act (ringPow A (f (σ r)) (p.2 + q.2))
                  (M.act (A.mul (ringPow A (f i) p.2) (ringPow A g q.2)) (M.act q.1 p.1)), p.2 + q.2) := by
              have hcast_r := locModCast_mk M (tupleProd_omit A f (m + 2) r σ).down
                (M.act (ringPow A (f (σ r)) (p.2 + q.2))
                  (M.act (A.mul (ringPow A (f (σ' (Fin.last (m + 1)))) p.2)
                    (ringPow A (tupleProd A f (m + 1) (fun j => σ' j.castSucc)) q.2)) (M.act q.1 p.1)))
                (p.2 + q.2)
              erw [hcast_r, hσ'_last, hσ'_cast]
            rw [hLHS_mk, hRHS_mk]
            congr 1; apply Prod.ext
            · rw [← hτ_eq, ringPow_mul, ringPow_add A (f (σ r)) p.2 q.2, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
              congr 1; let _ : Std.Associative A.mul := ⟨A.mul_assoc⟩; let _ : Std.Commutative A.mul := ⟨A.mul_comm⟩; ac_rfl
            · rfl) x
    · -- r = Fin.last (n + 1): amitsurCoface (n+1) (last) = insertOneRight
      have hr_last : r = Fin.last (n + 1) := Fin.ext (by have := r.isLt; dsimp [Fin.last]; omega)
      subst hr_last
      have hcoface : amitsurCoface (ProdLocAlg A f) M (n + 1) (Fin.last (n + 1)) =
          insertOneRight (ProdLocAlg A f) (amitsurObj (ProdLocAlg A f) M (n + 1)) := by
        conv => lhs; unfold amitsurCoface
        exact dif_neg (Nat.lt_irrefl (n + 1))
      rw [hcoface]
      funext σ
      let τ : Fin (n + 1) → Fin k := fun j => σ j.castSucc
      let i : Fin k := σ (Fin.last (n + 1))
      have homit : (fun j : Fin (n + 1) => σ (omitIdx (Fin.last (n + 1)) j)) = τ := by
        funext j; congr 1; apply Fin.ext
        simp only [omitIdx, Fin.castSucc, Fin.last, dif_pos j.isLt]; rfl
      dsimp only [amitsurToCech, cechCoface]
      have hlhs : (iterLocToProd A (tupleProd A f (n + 1) τ) (f i) M).toFun
          ((locTupleToProd A (f i) (n + 1) (fun τ' => LocMod A (tupleProd A f (n + 1) τ') M)).toFun
            ((prodLocTensorToMod A f (cechObj A f M (n + 1))).toFun
              ((modTensorMap (amitsurToCech A f M (n + 1)) (ModHom.id (ProdLocAlg A f).toMod)).toFun
                ((insertOneRight (ProdLocAlg A f) (amitsurObj (ProdLocAlg A f) M (n + 1))).toFun x)) i) τ) =
          (locResHom M (tupleProd A f (n + 1) τ) (f i)).toFun ((amitsurToCech A f M (n + 1)).toFun x τ) := by
        have h1 : (locTupleToProd A (f i) (n + 1) (fun τ' => LocMod A (tupleProd A f (n + 1) τ') M)).toFun
            ((prodLocTensorToMod A f (cechObj A f M (n + 1))).toFun
              ((modTensorMap (amitsurToCech A f M (n + 1)) (ModHom.id (ProdLocAlg A f).toMod)).toFun
                ((insertOneRight (ProdLocAlg A f) (amitsurObj (ProdLocAlg A f) M (n + 1))).toFun x)) i) τ =
            Quot.mk _ ((amitsurToCech A f M (n + 1)).toFun x τ, 0) := by
          change Quot.mk _ ((LocMod A (tupleProd A f (n + 1) τ) M).act A.one ((amitsurToCech A f M (n + 1)).toFun x τ), 0) = _
          rw [(LocMod A (tupleProd A f (n + 1) τ) M).one_act]
        rw [h1, iterLoc_zero_denom]
      rw [hlhs]
      have hfin : ∀ (τ' : Fin (n + 1) → Fin k) (hτ' : τ' = τ)
          (heq : A.mul (tupleProd A f (n + 1) τ') (f i) = tupleProd A f (n + 2) σ),
          (locResHom M (tupleProd A f (n + 1) τ) (f i)).toFun ((amitsurToCech A f M (n + 1)).toFun x τ) =
          (locModCast M heq).toFun ((locResHom M (tupleProd A f (n + 1) τ') (f i)).toFun ((amitsurToCech A f M (n + 1)).toFun x τ')) := by
        intro τ' hτ' heq; subst hτ'; rfl
      exact hfin _ homit (tupleProd_omit A f (n + 1) (Fin.last (n + 1)) σ).down

private theorem amitsurToCech_diff (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A)
    (n : Nat) (x : (amitsurObj (ProdLocAlg A f) M n).Carrier) :
    (amitsurToCech A f M (n + 1)).toFun ((amitsurDiff (ProdLocAlg A f) M n).toFun x) =
      (cechDiff A f M n).toFun ((amitsurToCech A f M n).toFun x) := by
  change (amitsurToCech A f M (n + 1)).toFun
    (abFinSum (amitsurObj (ProdLocAlg A f) M (n + 1)).toAbGroup (n + 1)
      (fun r => applySign (amitsurObj (ProdLocAlg A f) M (n + 1)).toAbGroup r.val
        ((amitsurCoface (ProdLocAlg A f) M n r).toFun x))) =
    abFinSum (cechObj A f M (n + 1)).toAbGroup (n + 1)
      (fun r => applySign (cechObj A f M (n + 1)).toAbGroup r.val
        ((cechCoface A f M n r).toFun ((amitsurToCech A f M n).toFun x)))
  rw [abFinSum_map (amitsurToCech A f M (n + 1)).toAbHom]
  apply abFinSum_congr; intro r
  rw [applySign_map (amitsurToCech A f M (n + 1)).toAbHom, amitsurToCech_coface]

private theorem part3_zariski_cech (A : CommRing) (k : Nat) (f : Fin k → A.Carrier)
    (hcov : IsUnitCovering f) :
    IsFaithfullyFlat (ProdLocAlg A f) ∧
    (∀ (M : Mod A),
      (∃ Φ : ∀ n : Nat, ModHom (amitsurObj (ProdLocAlg A f) M n) (cechObj A f M n),
        (∀ n, IsModIso (Φ n)) ∧
        (∀ n x, (Φ (n + 1)).toFun ((amitsurDiff (ProdLocAlg A f) M n).toFun x) =
                (cechDiff A f M n).toFun ((Φ n).toFun x))) ∧
      (∀ m₁ m₂, (cechDiff A f M 0).toFun m₁ = (cechDiff A f M 0).toFun m₂ → m₁ = m₂) ∧
      (∀ n : Nat, IsModExactAt (cechDiff A f M n) (cechDiff A f M (n + 1)))) := by
  have hff := prodLocAlg_isFaithfullyFlat A f hcov
  have hamit := (part2_ff_descent A (ProdLocAlg A f) hff).1
  refine ⟨hff, fun M => ?_⟩
  let Φ := amitsurToCech A f M
  have hIso := amitsurToCech_isIso A f M
  have hDiff := amitsurToCech_diff A f M
  refine ⟨⟨Φ, hIso, hDiff⟩, ?_, ?_⟩
  · intro m₁ m₂ heq
    rcases hIso 1 with ⟨inv1, h1L, _⟩
    have h1 : (amitsurDiff (ProdLocAlg A f) M 0).toFun m₁ = (amitsurDiff (ProdLocAlg A f) M 0).toFun m₂ := by
      have h2 := congrArg inv1.toFun heq
      erw [← hDiff 0 m₁, ← hDiff 0 m₂, h1L, h1L] at h2
      exact h2
    exact (hamit M).1 m₁ m₂ h1
  · intro n
    rcases hIso n with ⟨inN, hnL, hnR⟩
    rcases hIso (n + 1) with ⟨inN1, hn1L, hn1R⟩
    rcases hIso (n + 2) with ⟨inN2, hn2L, hn2R⟩
    exact exact_transfer_iso
      (cechDiff A f M n) (cechDiff A f M (n + 1))
      (amitsurDiff (ProdLocAlg A f) M n) (amitsurDiff (ProdLocAlg A f) M (n + 1))
      inN inN1 inN2
      ⟨Φ n, hnR, hnL⟩ ⟨Φ (n + 1), hn1R, hn1L⟩ ⟨Φ (n + 2), hn2R, hn2L⟩
      (fun x => by
        have h1 := congrArg inN1.toFun (hDiff n (inN.toFun x))
        rw [hnR, hn1L] at h1; exact h1.symm)
      (fun x => by
        have h1 := congrArg inN2.toFun (hDiff (n + 1) (inN1.toFun x))
        rw [hn1R, hn2L] at h1; exact h1.symm)
      ((hamit M).2 n)

/-! ## Section 8: Part 4 — Concrete Non-Faithful Flat Localization Witness `ℤ → ℤ[1/2]` -/

private theorem part4_nonfaithful_witness :
    IsFlat (LocAlg IntRing (2 : Int)) ∧
    ¬ IsFaithfullyFlat (LocAlg IntRing (2 : Int)) ∧
    ¬ IsZeroMod ZMod2 ∧
    IsZeroMod (ModTensor IntRing ZMod2 (LocAlg IntRing (2 : Int)).toMod) ∧
    ¬ (∀ m₁ m₂ : ZMod2.Carrier,
      (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₁ =
      (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₂ → m₁ = m₂) := by
  have hflat : IsFlat (LocAlg IntRing (2 : Int)) := locAlg_isFlat IntRing (2 : Int)
  have hnz : ¬ IsZeroMod ZMod2 := fun h => Bool.noConfusion (h true)
  have hloc0 : IsZeroMod (LocMod IntRing (2 : Int) ZMod2) := by
    intro x; induction x using Quot.ind with | _ p =>
    exact (locMod_eq_zero_iff (2 : Int) ZMod2 p).2 ⟨1, rfl⟩
  have hten0 : IsZeroMod (ModTensor IntRing ZMod2 (LocAlg IntRing (2 : Int)).toMod) := by
    intro u
    have h1 := hloc0 ((locTensorToMod IntRing (2 : Int) ZMod2).toFun u)
    have h2 := congrArg (locModToTensor IntRing (2 : Int) ZMod2).toFun h1
    rw [locTensor_right_inv, (locModToTensor IntRing (2 : Int) ZMod2).map_zero] at h2
    exact h2
  have hnff : ¬ IsFaithfullyFlat (LocAlg IntRing (2 : Int)) := fun hff => hnz (hff.2 ZMod2 hten0)
  have hninj : ¬ (∀ m₁ m₂ : ZMod2.Carrier,
      (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₁ =
      (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₂ → m₁ = m₂) := by
    intro hinj
    have h1 : (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun true =
        (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun false :=
      (hten0 _).trans (hten0 _).symm
    exact Bool.noConfusion (hinj true false h1)
  exact ⟨hflat, hnff, hnz, hten0, hninj⟩

end OMA.P_mo_419793

-- Main theorem proof
theorem OMA.solution : type_of% @OMA.S_mo_419793.main :=
  ⟨OMA.P_mo_419793.part1_split_amitsur,
   OMA.P_mo_419793.part2_ff_descent,
   OMA.P_mo_419793.part3_zariski_cech,
   OMA.P_mo_419793.part4_nonfaithful_witness⟩
