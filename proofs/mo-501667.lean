import OMAStatements.S_mo_501667

open OMA.S_mo_501667

/-! ### Part 1: Elementary Group & Field Lemmas -/

section BasicAlgebra

private theorem g_mul_left_cancel (G : Grp) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h1
  exact h1

private theorem g_mul_right_cancel (G : Grp) {a b c : G.Carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_right_inv, G.mul_one, G.mul_one] at h1
  exact h1

private theorem g_inv_one (G : Grp) : G.inv G.one = G.one := by
  apply g_mul_right_cancel G (c := G.one)
  rw [G.mul_left_inv, G.one_mul]

private theorem g_inv_mul (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply g_mul_right_cancel G (c := G.mul a b)
  rw [G.mul_left_inv, G.mul_assoc, ← G.mul_assoc (G.inv a), G.mul_left_inv,
      G.one_mul, G.mul_left_inv]

private theorem g_eq_of_mul_inv_eq_one (G : Grp) {a b : G.Carrier}
    (h : G.mul a (G.inv b) = G.one) : a = b := by
  apply g_mul_right_cancel G (c := G.inv b)
  rw [h, G.mul_right_inv]

private theorem f_add_zero (K : FieldCharNe2) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem f_add_right_neg (K : FieldCharNe2) (a : K.Carrier) :
    K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem f_add_left_cancel (K : FieldCharNe2) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem f_neg_neg (K : FieldCharNe2) (a : K.Carrier) : K.neg (K.neg a) = a := by
  apply f_add_left_cancel K (a := K.neg a)
  rw [f_add_right_neg, K.add_left_neg]

private theorem f_neg_add (K : FieldCharNe2) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  apply f_add_left_cancel K (a := K.add a b)
  rw [f_add_right_neg, K.add_assoc, ← K.add_assoc b (K.neg a), K.add_comm b (K.neg a),
      K.add_assoc (K.neg a) b, f_add_right_neg, f_add_zero, f_add_right_neg]

private theorem f_mul_one (K : FieldCharNe2) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem f_right_distrib (K : FieldCharNe2) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem f_mul_zero (K : FieldCharNe2) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, f_add_zero]
  exact f_add_left_cancel K h

private theorem f_zero_mul (K : FieldCharNe2) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

private theorem f_mul_neg (K : FieldCharNe2) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply f_add_left_cancel K (a := K.mul a b)
  rw [← K.left_distrib, f_add_right_neg, f_mul_zero, f_add_right_neg]

private theorem f_neg_mul (K : FieldCharNe2) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg, K.mul_comm]

private theorem f_neg_mul_neg (K : FieldCharNe2) (a b : K.Carrier) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

private theorem f_inv_mul_cancel (K : FieldCharNe2) (a : K.Carrier) (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem f_inv_one (K : FieldCharNe2) : K.inv K.one = K.one := by
  have h := K.mul_inv_cancel K.one (fun h => K.zero_ne_one h.symm)
  rw [K.one_mul] at h
  exact h

private theorem f_neg_one_ne_zero (K : FieldCharNe2) : K.neg K.one ≠ K.zero := by
  intro h
  have := congrArg (K.add K.one) h
  rw [f_add_right_neg, f_add_zero] at this
  exact K.zero_ne_one this

private theorem f_inv_neg_one (K : FieldCharNe2) : K.inv (K.neg K.one) = K.neg K.one := by
  have h := K.mul_inv_cancel (K.neg K.one) (f_neg_one_ne_zero K)
  have h2 := congrArg (K.mul (K.neg K.one)) h
  rw [← K.mul_assoc, f_neg_mul_neg, K.one_mul, K.one_mul, f_mul_one] at h2
  exact h2

private theorem f_inv_mul (K : FieldCharNe2) {a b : K.Carrier} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.inv (K.mul a b) = K.mul (K.inv a) (K.inv b) := by
  have hab : K.mul a b ≠ K.zero := (kUnitMul K ⟨a, ha⟩ ⟨b, hb⟩).ne_zero
  have h1 := K.mul_inv_cancel (K.mul a b) hab
  have h2 : K.mul (K.mul a b) (K.mul (K.inv a) (K.inv b)) = K.one := by
    rw [K.mul_assoc, ← K.mul_assoc b (K.inv a), K.mul_comm b (K.inv a),
        K.mul_assoc (K.inv a) b, K.mul_inv_cancel b hb, f_mul_one, K.mul_inv_cancel a ha]
  have h3 := congrArg (K.mul (K.inv (K.mul a b))) (h1.trans h2.symm)
  rw [← K.mul_assoc (K.inv (K.mul a b)) (K.mul a b), ← K.mul_assoc (K.inv (K.mul a b)) (K.mul a b), f_inv_mul_cancel K _ hab, K.one_mul, K.one_mul] at h3
  exact h3

private theorem f_half_add_half (K : FieldCharNe2) (x : K.Carrier) :
    K.add (fHalf K x) (fHalf K x) = x := by
  unfold fHalf
  have h1 : K.add (K.mul x (K.inv (K.add K.one K.one))) (K.mul x (K.inv (K.add K.one K.one))) =
      K.mul x (K.mul (K.add K.one K.one) (K.inv (K.add K.one K.one))) := by
    rw [f_right_distrib, K.one_mul, K.left_distrib]
  rw [h1, K.mul_inv_cancel (K.add K.one K.one) K.two_ne_zero, f_mul_one]

private theorem f_add_sub_comm (K : FieldCharNe2) (a b c d : K.Carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]

private theorem f_mul_sub (K : FieldCharNe2) (a b c : K.Carrier) :
    K.mul a (fSub K b c) = fSub K (K.mul a b) (K.mul a c) := by
  unfold fSub
  rw [K.left_distrib, f_mul_neg]

private theorem f_sub_mul (K : FieldCharNe2) (a b c : K.Carrier) :
    K.mul (fSub K a b) c = fSub K (K.mul a c) (K.mul b c) := by
  unfold fSub
  rw [f_right_distrib, f_neg_mul]

private theorem f_sub_sub_cancel (K : FieldCharNe2) (a b c : K.Carrier) :
    fSub K (K.add a c) (K.add b c) = fSub K a b := by
  unfold fSub
  rw [f_neg_add, f_add_sub_comm, f_add_right_neg, f_add_zero]

end BasicAlgebra

/-! ### Part 2: Construction of `SL₂(K)` -/

section SL2Construction

private theorem sl2Mat_ext {K : FieldCharNe2} {M N : SL2Mat K}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; cases ha; cases hb; cases hc; cases hd; rfl

private theorem sl2_det_mul (K : FieldCharNe2) (M N : SL2Mat K) :
    fSub K
      (K.mul (K.add (K.mul M.a N.a) (K.mul M.b N.c)) (K.add (K.mul M.c N.b) (K.mul M.d N.d)))
      (K.mul (K.add (K.mul M.a N.b) (K.mul M.b N.d)) (K.add (K.mul M.c N.a) (K.mul M.d N.c))) =
    K.one := by
  have h1 :
      K.mul (K.add (K.mul M.a N.a) (K.mul M.b N.c)) (K.add (K.mul M.c N.b) (K.mul M.d N.d)) =
      K.add
        (K.add (K.mul (K.mul M.a M.d) (K.mul N.a N.d)) (K.mul (K.mul M.b M.c) (K.mul N.b N.c)))
        (K.add (K.mul (K.mul M.a M.c) (K.mul N.a N.b)) (K.mul (K.mul M.b M.d) (K.mul N.c N.d))) := by
    rw [f_right_distrib, K.left_distrib, K.left_distrib]
    have t1 : K.mul (K.mul M.a N.a) (K.mul M.c N.b) = K.mul (K.mul M.a M.c) (K.mul N.a N.b) := by
      rw [K.mul_assoc, ← K.mul_assoc N.a M.c, K.mul_comm N.a M.c, K.mul_assoc M.c N.a, ← K.mul_assoc]
    have t2 : K.mul (K.mul M.a N.a) (K.mul M.d N.d) = K.mul (K.mul M.a M.d) (K.mul N.a N.d) := by
      rw [K.mul_assoc, ← K.mul_assoc N.a M.d, K.mul_comm N.a M.d, K.mul_assoc M.d N.a, ← K.mul_assoc]
    have t3 : K.mul (K.mul M.b N.c) (K.mul M.c N.b) = K.mul (K.mul M.b M.c) (K.mul N.b N.c) := by
      rw [K.mul_assoc, ← K.mul_assoc N.c M.c, K.mul_comm N.c M.c, K.mul_assoc M.c N.c,
          K.mul_comm N.c N.b, ← K.mul_assoc]
    have t4 : K.mul (K.mul M.b N.c) (K.mul M.d N.d) = K.mul (K.mul M.b M.d) (K.mul N.c N.d) := by
      rw [K.mul_assoc, ← K.mul_assoc N.c M.d, K.mul_comm N.c M.d, K.mul_assoc M.d N.c, ← K.mul_assoc]
    rw [t1, t2, t3, t4, K.add_comm (K.mul (K.mul M.a M.c) _) (K.mul (K.mul M.a M.d) _), f_add_sub_comm]
  have h2 :
      K.mul (K.add (K.mul M.a N.b) (K.mul M.b N.d)) (K.add (K.mul M.c N.a) (K.mul M.d N.c)) =
      K.add
        (K.add (K.mul (K.mul M.a M.d) (K.mul N.b N.c)) (K.mul (K.mul M.b M.c) (K.mul N.a N.d)))
        (K.add (K.mul (K.mul M.a M.c) (K.mul N.a N.b)) (K.mul (K.mul M.b M.d) (K.mul N.c N.d))) := by
    rw [f_right_distrib, K.left_distrib, K.left_distrib]
    have t1 : K.mul (K.mul M.a N.b) (K.mul M.c N.a) = K.mul (K.mul M.a M.c) (K.mul N.a N.b) := by
      rw [K.mul_assoc, ← K.mul_assoc N.b M.c, K.mul_comm N.b M.c, K.mul_assoc M.c N.b,
          K.mul_comm N.b N.a, ← K.mul_assoc]
    have t2 : K.mul (K.mul M.a N.b) (K.mul M.d N.c) = K.mul (K.mul M.a M.d) (K.mul N.b N.c) := by
      rw [K.mul_assoc, ← K.mul_assoc N.b M.d, K.mul_comm N.b M.d, K.mul_assoc M.d N.b, ← K.mul_assoc]
    have t3 : K.mul (K.mul M.b N.d) (K.mul M.c N.a) = K.mul (K.mul M.b M.c) (K.mul N.a N.d) := by
      rw [K.mul_assoc, ← K.mul_assoc N.d M.c, K.mul_comm N.d M.c, K.mul_assoc M.c N.d,
          K.mul_comm N.d N.a, ← K.mul_assoc]
    have t4 : K.mul (K.mul M.b N.d) (K.mul M.d N.c) = K.mul (K.mul M.b M.d) (K.mul N.c N.d) := by
      rw [K.mul_assoc, ← K.mul_assoc N.d M.d, K.mul_comm N.d M.d, K.mul_assoc M.d N.d,
          K.mul_comm N.d N.c, ← K.mul_assoc]
    rw [t1, t2, t3, t4, K.add_comm (K.mul (K.mul M.a M.c) _) (K.mul (K.mul M.a M.d) _), f_add_sub_comm]
  rw [h1, h2, f_sub_sub_cancel]
  have hfac :
      K.mul (fSub K (K.mul M.a M.d) (K.mul M.b M.c)) (fSub K (K.mul N.a N.d) (K.mul N.b N.c)) =
      fSub K
        (K.add (K.mul (K.mul M.a M.d) (K.mul N.a N.d)) (K.mul (K.mul M.b M.c) (K.mul N.b N.c)))
        (K.add (K.mul (K.mul M.a M.d) (K.mul N.b N.c)) (K.mul (K.mul M.b M.c) (K.mul N.a N.d))) := by
    rw [f_sub_mul, f_mul_sub, f_mul_sub]
    unfold fSub
    rw [f_neg_add, f_neg_neg, K.add_comm (K.neg (K.mul (K.mul M.b M.c) (K.mul N.a N.d))) (K.mul (K.mul M.b M.c) (K.mul N.b N.c)), f_add_sub_comm, ← f_neg_add]
  rw [← hfac, M.det_one, N.det_one, K.one_mul]

private def sl2Mul (K : FieldCharNe2) (M N : SL2Mat K) : SL2Mat K where
  a := K.add (K.mul M.a N.a) (K.mul M.b N.c)
  b := K.add (K.mul M.a N.b) (K.mul M.b N.d)
  c := K.add (K.mul M.c N.a) (K.mul M.d N.c)
  d := K.add (K.mul M.c N.b) (K.mul M.d N.d)
  det_one := sl2_det_mul K M N

private def sl2Inv (K : FieldCharNe2) (M : SL2Mat K) : SL2Mat K where
  a := M.d
  b := K.neg M.b
  c := K.neg M.c
  d := M.a
  det_one := by
    rw [K.mul_comm M.d M.a, f_neg_mul_neg]
    exact M.det_one

private def mkSL2Grp (K : FieldCharNe2) : Grp where
  Carrier := SL2Mat K
  one := sl2Id K
  mul := sl2Mul K
  inv := sl2Inv K
  mul_assoc M N P := by
    apply sl2Mat_ext <;> dsimp [sl2Mul] <;>
    rw [f_right_distrib, f_right_distrib, K.left_distrib, K.left_distrib,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc, f_add_sub_comm]
  one_mul M := by
    apply sl2Mat_ext <;> dsimp [sl2Mul, sl2Id]
    · rw [K.one_mul, f_zero_mul, f_add_zero]
    · rw [K.one_mul, f_zero_mul, f_add_zero]
    · rw [f_zero_mul, K.one_mul, K.zero_add]
    · rw [f_zero_mul, K.one_mul, K.zero_add]
  mul_one M := by
    apply sl2Mat_ext <;> dsimp [sl2Mul, sl2Id]
    · rw [f_mul_one, f_mul_zero, f_add_zero]
    · rw [f_mul_zero, f_mul_one, K.zero_add]
    · rw [f_mul_one, f_mul_zero, f_add_zero]
    · rw [f_mul_zero, f_mul_one, K.zero_add]
  mul_left_inv M := by
    apply sl2Mat_ext <;> dsimp [sl2Mul, sl2Inv, sl2Id]
    · rw [K.mul_comm M.d M.a, f_neg_mul]; exact M.det_one
    · rw [K.mul_comm M.d M.b, f_neg_mul, f_add_right_neg]
    · rw [f_neg_mul, K.mul_comm M.c M.a, K.add_left_neg]
    · rw [f_neg_mul, K.mul_comm M.c M.b, K.add_comm]; exact M.det_one
  mul_right_inv M := by
    apply sl2Mat_ext <;> dsimp [sl2Mul, sl2Inv, sl2Id]
    · rw [f_mul_neg]; exact M.det_one
    · rw [f_mul_neg, K.mul_comm M.b M.a, K.add_left_neg]
    · rw [f_mul_neg, K.mul_comm M.d M.c, f_add_right_neg]
    · rw [f_mul_neg, K.mul_comm M.d M.a, K.mul_comm M.c M.b, K.add_comm]; exact M.det_one

private theorem mkSL2Grp_isSL2 (K : FieldCharNe2) : IsSL2Group K (mkSL2Grp K) :=
  ⟨rfl, HEq.rfl, fun _ _ _ => rfl⟩

end SL2Construction

/-! ### Part 3: Central `μ₂`-Extensions and Unique Unipotent Splitting -/

section UnipotentSplitting

private theorem ext_iota_false {G : Grp} (ext : CentralMu2Ext G) :
    ext.iota false = ext.E.one := by
  have h := ext.iota_mul false false
  change ext.E.mul (ext.iota false) (ext.iota false) = ext.iota false at h
  apply g_mul_left_cancel ext.E (a := ext.iota false)
  rw [h, ext.E.mul_one]

private theorem ext_iota_sq {G : Grp} (ext : CentralMu2Ext G) (b : Bool) :
    ext.E.mul (ext.iota b) (ext.iota b) = ext.E.one := by
  rw [ext.iota_mul, Bool.xor_self, ext_iota_false]

private theorem ext_proj_one {G : Grp} (ext : CentralMu2Ext G) :
    ext.proj ext.E.one = G.one := by
  rw [← ext_iota_false ext, ext.proj_iota]

private theorem ext_proj_inv {G : Grp} (ext : CentralMu2Ext G) (e : ext.E.Carrier) :
    ext.proj (ext.E.inv e) = G.inv (ext.proj e) := by
  apply g_mul_right_cancel G (c := ext.proj e)
  rw [← ext.proj_mul, ext.E.mul_left_inv, ext_proj_one, G.mul_left_inv]

private theorem ext_same_proj {G : Grp} (ext : CentralMu2Ext G) {e₁ e₂ : ext.E.Carrier}
    (h : ext.proj e₁ = ext.proj e₂) :
    ∃ b : Bool, e₁ = ext.E.mul (ext.iota b) e₂ := by
  have hker : ext.proj (ext.E.mul e₁ (ext.E.inv e₂)) = G.one := by
    rw [ext.proj_mul, ext_proj_inv, h, G.mul_right_inv]
  refine ⟨ext.kerSign (ext.E.mul e₁ (ext.E.inv e₂)), ?_⟩
  have heq := ext.ker_eq_iota (ext.E.mul e₁ (ext.E.inv e₂)) hker
  have h2 := congrArg (fun x => ext.E.mul x e₂) heq
  rw [ext.E.mul_assoc, ext.E.mul_left_inv, ext.E.mul_one] at h2
  exact h2

private theorem ext_sq_eq_of_same_proj {G : Grp} (ext : CentralMu2Ext G) {e₁ e₂ : ext.E.Carrier}
    (h : ext.proj e₁ = ext.proj e₂) :
    ext.E.mul e₁ e₁ = ext.E.mul e₂ e₂ := by
  rcases ext_same_proj ext h with ⟨b, rfl⟩
  rw [ext.E.mul_assoc, ← ext.E.mul_assoc e₂ (ext.iota b), ← ext.iota_central b e₂,
      ext.E.mul_assoc (ext.iota b) e₂, ← ext.E.mul_assoc (ext.iota b) (ext.iota b),
      ext_iota_sq, ext.E.one_mul]

private theorem ext_unip_comm {K : FieldCharNe2} {G : Grp} (ext : CentralMu2Ext G)
    (u : K.Carrier → G.Carrier) (hu : ∀ x y, u (K.add x y) = G.mul (u x) (u y))
    (x y : K.Carrier) :
    ext.E.mul (ext.sec (u x)) (ext.sec (u y)) = ext.E.mul (ext.sec (u y)) (ext.sec (u x)) := by
  let h := ext.sec (u (fHalf K y))
  have hproj_hh : ext.proj (ext.E.mul h h) = ext.proj (ext.sec (u y)) := by
    rw [ext.proj_mul, ext.proj_sec, ext.proj_sec, ← hu, f_half_add_half]
  rcases ext_same_proj ext hproj_hh.symm with ⟨b, hb⟩
  have hcomm_h : ext.proj (ext.E.mul (ext.sec (u x)) h) = ext.proj (ext.E.mul h (ext.sec (u x))) := by
    rw [ext.proj_mul, ext.proj_mul, ext.proj_sec, ext.proj_sec, ← hu, ← hu, K.add_comm]
  rcases ext_same_proj ext hcomm_h with ⟨c, hc⟩
  have hsq : ext.E.mul (ext.sec (u x)) (ext.E.mul h h) = ext.E.mul (ext.E.mul h h) (ext.sec (u x)) := by
    rw [← ext.E.mul_assoc, hc, ext.E.mul_assoc (ext.iota c), ext.E.mul_assoc h (ext.sec (u x)),
        hc, ← ext.E.mul_assoc h (ext.iota c), ← ext.iota_central c h,
        ext.E.mul_assoc (ext.iota c) h, ← ext.E.mul_assoc (ext.iota c) (ext.iota c),
        ext_iota_sq, ext.E.one_mul, ext.E.mul_assoc]
  rw [hb, ← ext.E.mul_assoc (ext.sec (u x)) (ext.iota b), ← ext.iota_central b (ext.sec (u x)),
      ext.E.mul_assoc (ext.iota b), hsq, ← ext.E.mul_assoc]

private theorem canonUnipSplit_proj {K : FieldCharNe2} {G : Grp} (ext : CentralMu2Ext G)
    (u : K.Carrier → G.Carrier) (hu : ∀ x y, u (K.add x y) = G.mul (u x) (u y))
    (x : K.Carrier) : ext.proj (canonUnipSplit ext u x) = u x := by
  unfold canonUnipSplit
  rw [ext.proj_mul, ext.proj_sec, ← hu, f_half_add_half]

private theorem canonUnipSplit_hom {K : FieldCharNe2} {G : Grp} (ext : CentralMu2Ext G)
    (u : K.Carrier → G.Carrier) (hu : ∀ x y, u (K.add x y) = G.mul (u x) (u y))
    (x y : K.Carrier) :
    canonUnipSplit ext u (K.add x y) =
    ext.E.mul (canonUnipSplit ext u x) (canonUnipSplit ext u y) := by
  unfold canonUnipSplit
  have hp : ext.proj (ext.sec (u (fHalf K (K.add x y)))) =
      ext.proj (ext.E.mul (ext.sec (u (fHalf K x))) (ext.sec (u (fHalf K y)))) := by
    rw [ext.proj_sec, ext.proj_mul, ext.proj_sec, ext.proj_sec, ← hu]
    unfold fHalf
    rw [f_right_distrib]
  rw [ext_sq_eq_of_same_proj ext hp]
  rw [ext.E.mul_assoc, ← ext.E.mul_assoc (ext.sec (u (fHalf K y))) (ext.sec (u (fHalf K x))),
      ext_unip_comm ext u hu (fHalf K y) (fHalf K x),
      ext.E.mul_assoc (ext.sec (u (fHalf K x))), ← ext.E.mul_assoc]

private theorem canonUnipSplit_unique {K : FieldCharNe2} {G : Grp} (ext : CentralMu2Ext G)
    (u : K.Carrier → G.Carrier)
    (s : K.Carrier → ext.E.Carrier)
    (hs_proj : ∀ x, ext.proj (s x) = u x)
    (hs_hom : ∀ x y, s (K.add x y) = ext.E.mul (s x) (s y))
    (x : K.Carrier) : s x = canonUnipSplit ext u x := by
  unfold canonUnipSplit
  have h1 : s x = ext.E.mul (s (fHalf K x)) (s (fHalf K x)) := by
    rw [← hs_hom, f_half_add_half]
  rw [h1]
  apply ext_sq_eq_of_same_proj ext
  rw [hs_proj, ext.proj_sec]

private theorem canonUnipSplit_zero {K : FieldCharNe2} {G : Grp} (ext : CentralMu2Ext G)
    (u : K.Carrier → G.Carrier) (hu : ∀ x y, u (K.add x y) = G.mul (u x) (u y)) :
    canonUnipSplit ext u K.zero = ext.E.one := by
  have h := canonUnipSplit_hom ext u hu K.zero K.zero
  rw [K.zero_add] at h
  apply g_mul_left_cancel ext.E (a := canonUnipSplit ext u K.zero)
  rw [← h, ext.E.mul_one]

private theorem canonUnipSplit_neg {K : FieldCharNe2} {G : Grp} (ext : CentralMu2Ext G)
    (u : K.Carrier → G.Carrier) (hu : ∀ x y, u (K.add x y) = G.mul (u x) (u y))
    (x : K.Carrier) :
    canonUnipSplit ext u (K.neg x) = ext.E.inv (canonUnipSplit ext u x) := by
  apply g_mul_right_cancel ext.E (c := canonUnipSplit ext u x)
  rw [← canonUnipSplit_hom ext u hu, K.add_left_neg, canonUnipSplit_zero ext u hu,
      ext.E.mul_left_inv]

end UnipotentSplitting

/-! ### Part 4: Analytic Connectedness Impossibility Theorem -/

section AnalyticObstruction

private theorem sl2_mul_uPlus (K : FieldCharNe2) (x y : K.Carrier) :
    sl2Mul K (sl2UPlus K x) (sl2UPlus K y) = sl2UPlus K (K.add x y) := by
  apply sl2Mat_ext <;> dsimp [sl2Mul, sl2UPlus]
  · rw [K.one_mul, f_mul_zero, f_add_zero]
  · rw [K.one_mul, f_mul_one, K.add_comm]
  · rw [f_zero_mul, f_mul_zero, K.zero_add]
  · rw [f_zero_mul, K.one_mul, K.zero_add]

private theorem sl2_mul_uMinus (K : FieldCharNe2) (x y : K.Carrier) :
    sl2Mul K (sl2UMinus K x) (sl2UMinus K y) = sl2UMinus K (K.add x y) := by
  apply sl2Mat_ext <;> dsimp [sl2Mul, sl2UMinus]
  · rw [K.one_mul, f_zero_mul, f_add_zero]
  · rw [f_mul_zero, f_zero_mul, K.zero_add]
  · rw [f_mul_one, K.one_mul]
  · rw [f_mul_zero, K.one_mul, K.zero_add]

private theorem sl2_weyl_diag (K : FieldCharNe2) (t : KUnit K) :
    sl2Mul K
      (sl2Mul K (sl2Mul K (sl2UPlus K t.val) (sl2UMinus K (K.neg (K.inv t.val)))) (sl2UPlus K t.val))
      (sl2Mul K (sl2Mul K (sl2UPlus K (K.neg K.one)) (sl2UMinus K (K.neg (K.inv (K.neg K.one)))))
                (sl2UPlus K (K.neg K.one))) =
    sl2Diag K t := by
  have hWeyl : ∀ (s : KUnit K),
      (sl2Mul K (sl2Mul K (sl2UPlus K s.val) (sl2UMinus K (K.neg (K.inv s.val)))) (sl2UPlus K s.val)).a = K.zero ∧
      (sl2Mul K (sl2Mul K (sl2UPlus K s.val) (sl2UMinus K (K.neg (K.inv s.val)))) (sl2UPlus K s.val)).b = s.val ∧
      (sl2Mul K (sl2Mul K (sl2UPlus K s.val) (sl2UMinus K (K.neg (K.inv s.val)))) (sl2UPlus K s.val)).c = K.neg (K.inv s.val) ∧
      (sl2Mul K (sl2Mul K (sl2UPlus K s.val) (sl2UMinus K (K.neg (K.inv s.val)))) (sl2UPlus K s.val)).d = K.zero := by
    intro s
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [sl2Mul, sl2UPlus, sl2UMinus]
    · rw [K.one_mul, f_mul_neg, K.mul_inv_cancel s.val s.ne_zero, f_add_right_neg,
          f_zero_mul, f_mul_zero, f_add_zero]
    · rw [K.one_mul, f_mul_neg, K.mul_inv_cancel s.val s.ne_zero, f_add_right_neg,
          f_zero_mul, f_mul_zero, f_mul_one, K.zero_add, f_mul_one, K.zero_add]
    · rw [f_zero_mul, K.one_mul, K.zero_add, f_mul_one, f_mul_zero, f_add_zero]
    · rw [f_zero_mul, K.one_mul, K.zero_add, f_neg_mul, f_inv_mul_cancel K s.val s.ne_zero,
          f_zero_mul, K.one_mul, K.zero_add, f_mul_one, K.add_left_neg]
  let W1 := sl2Mul K (sl2Mul K (sl2UPlus K t.val) (sl2UMinus K (K.neg (K.inv t.val)))) (sl2UPlus K t.val)
  let W2 := sl2Mul K (sl2Mul K (sl2UPlus K (K.neg K.one)) (sl2UMinus K (K.neg (K.inv (K.neg K.one)))))
                     (sl2UPlus K (K.neg K.one))
  have ht : W1.a = K.zero ∧ W1.b = t.val ∧ W1.c = K.neg (K.inv t.val) ∧ W1.d = K.zero := hWeyl t
  have hneg1 : W2.a = K.zero ∧ W2.b = K.neg K.one ∧ W2.c = K.neg (K.inv (K.neg K.one)) ∧ W2.d = K.zero :=
    hWeyl ⟨K.neg K.one, f_neg_one_ne_zero K⟩
  change sl2Mul K W1 W2 = sl2Diag K t
  apply sl2Mat_ext <;> dsimp [sl2Mul, sl2Diag]
  · rw [ht.1, ht.2.1, hneg1.1, hneg1.2.2.1, f_inv_neg_one, f_neg_neg,
        f_zero_mul, f_mul_one, K.zero_add]
  · rw [ht.1, ht.2.1, hneg1.2.1, hneg1.2.2.2, f_zero_mul, f_mul_zero, K.zero_add]
  · rw [ht.2.2.1, ht.2.2.2, hneg1.1, hneg1.2.2.1, f_mul_zero, f_zero_mul, K.zero_add]
  · rw [ht.2.2.1, ht.2.2.2, hneg1.2.1, hneg1.2.2.2, f_neg_mul_neg, f_mul_one,
        f_zero_mul, f_add_zero]

private theorem sl2_mul_diag (K : FieldCharNe2) (a b : KUnit K) :
    sl2Mul K (sl2Diag K a) (sl2Diag K b) = sl2Diag K (kUnitMul K a b) := by
  apply sl2Mat_ext <;> dsimp [sl2Mul, sl2Diag, kUnitMul]
  · rw [f_zero_mul, f_add_zero]
  · rw [f_mul_zero, f_zero_mul, K.zero_add]
  · rw [f_zero_mul, f_mul_zero, K.zero_add]
  · rw [f_zero_mul, K.zero_add, f_inv_mul K a.ne_zero b.ne_zero]

private theorem analytic_connected_obstruction
    (K : FieldCharNe2) (G : Grp) (hSL : IsSL2Group K G) (ext : CentralMu2Ext G)
    (A : AnalyticConnectedExt K ext
      (fun x => hSL.1.symm ▸ sl2UPlus K x)
      (fun y => hSL.1.symm ▸ sl2UMinus K y)) :
    (∀ a : KUnit K,
      ext.proj (canonTorusLift ext
        (fun x => hSL.1.symm ▸ sl2UPlus K x)
        (fun y => hSL.1.symm ▸ sl2UMinus K y) a) =
      hSL.1.symm ▸ sl2Diag K a) ∧
    (∀ a b : KUnit K,
      ext.E.mul
        (canonTorusLift ext (fun x => hSL.1.symm ▸ sl2UPlus K x)
                            (fun y => hSL.1.symm ▸ sl2UMinus K y) a)
        (canonTorusLift ext (fun x => hSL.1.symm ▸ sl2UPlus K x)
                            (fun y => hSL.1.symm ▸ sl2UMinus K y) b) =
      canonTorusLift ext (fun x => hSL.1.symm ▸ sl2UPlus K x)
                         (fun y => hSL.1.symm ▸ sl2UMinus K y) (kUnitMul K a b)) := by
  rcases G with ⟨GC, Gone, Gmul, Ginv, Gassoc, Gonemul, Gmulone, Glinv, Grinv⟩
  revert ext A
  rcases hSL with ⟨hC, hOne, hMul⟩
  dsimp only at hC hOne hMul
  cases hC
  intro ext A
  have hOneEq : Gone = sl2Id K := eq_of_heq hOne
  have hMulEq : ∀ M N : SL2Mat K, Gmul M N = sl2Mul K M N := by
    intro M N
    have hm := hMul rfl M N
    dsimp [sl2MulEntry] at hm
    apply sl2Mat_ext
    · exact congrArg Prod.fst hm
    · exact congrArg (fun p => p.2.1) hm
    · exact congrArg (fun p => p.2.2.1) hm
    · exact congrArg (fun p => p.2.2.2) hm
  let G0 : Grp := ⟨SL2Mat K, Gone, Gmul, Ginv, Gassoc, Gonemul, Gmulone, Glinv, Grinv⟩
  have huPlus : ∀ x y, sl2UPlus K (K.add x y) = G0.mul (sl2UPlus K x) (sl2UPlus K y) := by
    intro x y; change sl2UPlus K (K.add x y) = Gmul _ _; rw [hMulEq, sl2_mul_uPlus]
  have huMinus : ∀ x y, sl2UMinus K (K.add x y) = G0.mul (sl2UMinus K x) (sl2UMinus K y) := by
    intro x y; change sl2UMinus K (K.add x y) = Gmul _ _; rw [hMulEq, sl2_mul_uMinus]
  let hLift : KUnit K → ext.E.Carrier := canonTorusLift ext (sl2UPlus K) (sl2UMinus K)
  have hProj : ∀ a : KUnit K, ext.proj (hLift a) = sl2Diag K a := by
    intro a
    change ext.proj (canonTorusLift ext (sl2UPlus K) (sl2UMinus K) a) = sl2Diag K a
    unfold canonTorusLift canonWeylLift
    rw [ext.proj_mul, ext.proj_mul, ext.proj_mul, ext.proj_mul, ext.proj_mul,
        canonUnipSplit_proj ext (sl2UPlus K) huPlus,
        canonUnipSplit_proj ext (sl2UMinus K) huMinus,
        canonUnipSplit_proj ext (sl2UPlus K) huPlus,
        canonUnipSplit_proj ext (sl2UMinus K) huMinus]
    change Gmul (Gmul (Gmul _ _) _) (Gmul (Gmul _ _) _) = sl2Diag K a
    rw [hMulEq, hMulEq, hMulEq, hMulEq, hMulEq]
    exact sl2_weyl_diag K a
  refine ⟨hProj, ?_⟩
  let coc : KUnit K → KUnit K → ext.E.Carrier :=
    fun a b => ext.E.mul (ext.E.mul (hLift a) (hLift b)) (ext.E.inv (hLift (kUnitMul K a b)))
  let c : KUnit K → KUnit K → Bool := fun a b => ext.kerSign (coc a b)
  have hCocKer : ∀ a b, ext.proj (coc a b) = G0.one := by
    intro a b
    dsimp [coc]
    rw [ext.proj_mul, ext.proj_mul, ext_proj_inv, hProj a, hProj b, hProj (kUnitMul K a b)]
    change Gmul (Gmul (sl2Diag K a) (sl2Diag K b)) (Ginv (sl2Diag K (kUnitMul K a b))) = Gone
    rw [hMulEq (sl2Diag K a) (sl2Diag K b), sl2_mul_diag]
    exact Grinv (sl2Diag K (kUnitMul K a b))
  have hCocEq : ∀ a b, coc a b = ext.iota (c a b) :=
    fun a b => ext.ker_eq_iota (coc a b) (hCocKer a b)
  -- Analyticity of hLift and coc
  have hWeylAn : A.IsAnalyticGm (canonWeylLift ext (sl2UPlus K) (sl2UMinus K)) :=
    A.mul_gm_analytic (A.mul_gm_analytic A.sPlus_analytic A.sMinus_neg_inv_analytic) A.sPlus_analytic
  have hLiftAn : A.IsAnalyticGm hLift :=
    A.mul_gm_analytic hWeylAn (A.const_analytic _)
  have hCocAn : A.IsAnalyticGm2 coc :=
    A.mul_gm2_analytic
      (A.mul_gm2_analytic (A.pullback_fst hLiftAn) (A.pullback_snd hLiftAn))
      (A.inv_gm2_analytic (A.pullback_mul hLiftAn))
  have hcAn : A.IsAnalyticGm2Mu2 c := A.factor_mu2 hCocAn hCocEq
  have hcConst : ∀ a b, c a b = c (kUnitOne K) (kUnitOne K) := A.gm2_connected hcAn
  -- Evaluate hLift 1 = 1
  have hLiftOne : hLift (kUnitOne K) = ext.E.one := by
    dsimp [hLift]
    unfold canonTorusLift canonWeylLift kUnitOne
    have hinv1 : K.neg (K.inv (K.neg K.one)) = K.neg (K.neg (K.inv K.one)) := by
      rw [f_inv_neg_one, f_inv_one]
    rw [hinv1,
        canonUnipSplit_neg ext (sl2UPlus K) huPlus K.one,
        canonUnipSplit_neg ext (sl2UMinus K) huMinus (K.neg (K.inv K.one))]
    have hInvW :
        ext.E.mul
          (ext.E.mul (ext.E.inv (canonUnipSplit ext (sl2UPlus K) K.one))
                     (ext.E.inv (canonUnipSplit ext (sl2UMinus K) (K.neg (K.inv K.one)))))
          (ext.E.inv (canonUnipSplit ext (sl2UPlus K) K.one)) =
        ext.E.inv
          (ext.E.mul
            (ext.E.mul (canonUnipSplit ext (sl2UPlus K) K.one)
                       (canonUnipSplit ext (sl2UMinus K) (K.neg (K.inv K.one))))
            (canonUnipSplit ext (sl2UPlus K) K.one)) := by
      rw [g_inv_mul, g_inv_mul, ext.E.mul_assoc]
    rw [hInvW, ext.E.mul_right_inv]
  have hOneMulOne : kUnitMul K (kUnitOne K) (kUnitOne K) = kUnitOne K := by
    cases h : kUnitMul K (kUnitOne K) (kUnitOne K) with
    | mk v hv =>
      have hv1 : v = K.one := by
        have := congrArg KUnit.val h
        dsimp [kUnitMul, kUnitOne] at this
        rw [K.one_mul] at this
        exact this.symm
      subst hv1; rfl
  have hc11 : c (kUnitOne K) (kUnitOne K) = false := by
    apply ext.iota_inj
    rw [← hCocEq (kUnitOne K) (kUnitOne K)]
    dsimp [coc]
    rw [hOneMulOne, hLiftOne, g_inv_one, ext.E.one_mul, ext.E.one_mul, ext_iota_false]
  intro a b
  have hcab : coc a b = ext.E.one := by
    rw [hCocEq a b, hcConst a b, hc11, ext_iota_false]
  exact g_eq_of_mul_inv_eq_one ext.E hcab

end AnalyticObstruction

/-! ### Part 5: Non-Archimedean (`Q_3`) vs. Archimedean (`R`) Hilbert Symbols & Base-Change Obstruction -/

section HilbertAndBaseChange

private theorem hilbert3_not_coboundary :
    ¬ ∃ f : Bool × Bool → Bool,
      ∀ x y, xor (f (xor x.1 y.1, xor x.2 y.2)) (xor (f x) (f y)) = hilbert3 x y := by
  rintro ⟨f, hf⟩
  have h00 := hf (false, false) (false, false)
  have h10 := hf (true, false) (true, false)
  dsimp [hilbert3] at h00 h10
  cases h : f (false, false) <;> cases h' : f (true, false) <;>
    simp [h, h'] at h00 h10

private theorem hilbertReal_not_coboundary :
    ¬ ∃ f : Bool → Bool,
      ∀ a b, xor (f (xor a b)) (xor (f a) (f b)) = hilbertReal a b := by
  rintro ⟨f, hf⟩
  have h0 := hf false false
  have h1 := hf true true
  dsimp [hilbertReal] at h0 h1
  cases h : f false <;> cases h' : f true <;>
    simp [h, h'] at h0 h1

private theorem base_change_obstruction
    (G₁ G₂ : Grp) (ext₁ : CentralMu2Ext G₁) (ext₂ : CentralMu2Ext G₂)
    (φ : G₁.Carrier → G₂.Carrier) (z : G₁.Carrier)
    (_hφ : ∀ x y, φ (G₁.mul x y) = G₂.mul (φ x) (φ y))
    (_hz : G₁.mul z z = G₁.one)
    (h1 : ∀ e₁, ext₁.proj e₁ = z → ext₁.E.mul e₁ e₁ = ext₁.iota true)
    (h2 : ∀ e₂, ext₂.proj e₂ = φ z → ext₂.E.mul e₂ e₂ = ext₂.iota false) :
    ¬ ∃ ψ : ext₁.E.Carrier → ext₂.E.Carrier,
      (∀ x y, ψ (ext₁.E.mul x y) = ext₂.E.mul (ψ x) (ψ y)) ∧
      (∀ x, ext₂.proj (ψ x) = φ (ext₁.proj x)) ∧
      (∀ b, ψ (ext₁.iota b) = ext₂.iota b) := by
  rintro ⟨ψ, hmul, hproj, hiota⟩
  let e₁ := ext₁.sec z
  have he₁ : ext₁.proj e₁ = z := ext₁.proj_sec z
  have hsq1 : ext₁.E.mul e₁ e₁ = ext₁.iota true := h1 e₁ he₁
  have hsq2 : ext₂.E.mul (ψ e₁) (ψ e₁) = ext₂.iota false := by
    apply h2 (ψ e₁)
    rw [hproj e₁, he₁]
  have hcompat : ext₂.E.mul (ψ e₁) (ψ e₁) = ext₂.iota true := by
    rw [← hmul e₁ e₁, hsq1, hiota true]
  have hcontra : true = false := ext₂.iota_inj true false (hcompat.symm.trans hsq2)
  exact Bool.noConfusion hcontra

end HilbertAndBaseChange

/-! ### Main Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_501667.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K
    exact ⟨mkSL2Grp K, mkSL2Grp_isSL2 K⟩
  · intro K G ext u hu
    exact ⟨canonUnipSplit_proj ext u hu,
           canonUnipSplit_hom ext u hu,
           canonUnipSplit_unique ext u⟩
  · intro K G hSL ext uPlus uMinus A
    exact analytic_connected_obstruction K G hSL ext A
  · refine ⟨⟨?_, ?_, by decide, by decide, hilbert3_not_coboundary⟩,
            ⟨by decide, by decide, by decide, hilbertReal_not_coboundary⟩⟩
    · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩; revert x1 x2 y1 y2 z1 z2; decide
    · rintro ⟨x1, x2⟩ ⟨y1, y2⟩; revert x1 x2 y1 y2; decide
  · exact base_change_obstruction
