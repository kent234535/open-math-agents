import OMAStatements.S_mo_327189

namespace OMA.S_mo_327189

/-! ## Section 1: Module, Sign, Finite Sum, and Cast Toolkit -/

private theorem mod_neg_add {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem mod_zero_eq_of_add_self {R : CommRingData} (M : ModData R) (x : M.Carrier)
    (h : M.add x x = x) : x = M.zero := by
  have h1 := congrArg (fun z => M.add z (M.neg x)) h
  rw [M.add_assoc, M.add_neg, M.add_zero] at h1
  exact h1

private theorem mod_add_right_cancel {R : CommRingData} (M : ModData R) {a b c : M.Carrier}
    (h : M.add a c = M.add b c) : a = b := by
  have h1 := congrArg (fun z => M.add z (M.neg c)) h
  rw [M.add_assoc, M.add_assoc, M.add_neg, M.add_zero, M.add_zero] at h1
  exact h1

private theorem mod_add_left_cancel {R : CommRingData} (M : ModData R) {a b c : M.Carrier}
    (h : M.add c a = M.add c b) : a = b := by
  rw [M.add_comm c a, M.add_comm c b] at h
  exact mod_add_right_cancel M h

private theorem mod_neg_unique {R : CommRingData} (M : ModData R) {a b : M.Carrier}
    (h : M.add a b = M.zero) : b = M.neg a := by
  apply mod_add_left_cancel M (c := a)
  rw [h, M.add_neg]

private theorem mod_neg_zero {R : CommRingData} (M : ModData R) :
    M.neg M.zero = M.zero := by
  exact (mod_neg_unique M (M.zero_add M.zero)).symm

private theorem mod_neg_neg {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.neg (M.neg x) = x := by
  exact (mod_neg_unique M (mod_neg_add M x)).symm

private theorem mod_neg_add_distrib {R : CommRingData} (M : ModData R) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  symm
  apply mod_neg_unique M
  calc M.add (M.add a b) (M.add (M.neg a) (M.neg b))
      = M.add a (M.add b (M.add (M.neg a) (M.neg b))) := M.add_assoc _ _ _
    _ = M.add a (M.add (M.add b (M.neg a)) (M.neg b)) := by rw [← M.add_assoc b]
    _ = M.add a (M.add (M.add (M.neg a) b) (M.neg b)) := by rw [M.add_comm b (M.neg a)]
    _ = M.add a (M.add (M.neg a) (M.add b (M.neg b))) := by rw [M.add_assoc (M.neg a)]
    _ = M.add a (M.add (M.neg a) M.zero) := by rw [M.add_neg]
    _ = M.add a (M.neg a) := by rw [M.add_zero]
    _ = M.zero := M.add_neg a

private theorem mod_sub_self {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.sub x x = M.zero := M.add_neg x

private theorem mod_sub_zero {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.sub x M.zero = x := by
  dsimp only [ModData.sub]
  rw [mod_neg_zero, M.add_zero]


private theorem mod_sub_eq_zero {R : CommRingData} (M : ModData R) {a b : M.Carrier}
    (h : M.sub a b = M.zero) : a = b := by
  have h1 := congrArg (fun z => M.add z b) h
  dsimp only [ModData.sub] at h1
  rw [M.add_assoc, mod_neg_add, M.add_zero, M.zero_add] at h1
  exact h1

private theorem mod_add_sub_cancel {R : CommRingData} (M : ModData R) (a b : M.Carrier) :
    M.add (M.sub a b) b = a := by
  dsimp only [ModData.sub]
  rw [M.add_assoc, mod_neg_add, M.add_zero]


private theorem mod_zero_smul {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.smul R.zero x = M.zero := by
  apply mod_zero_eq_of_add_self M
  rw [← M.add_smul, R.zero_add]

private theorem mod_smul_zero {R : CommRingData} (M : ModData R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  apply mod_zero_eq_of_add_self M
  rw [← M.smul_add, M.zero_add]

private theorem linMap_zero {R : CommRingData} {M N : ModData R} (f : LinMap M N) :
    f.toFun M.zero = N.zero := by
  apply mod_zero_eq_of_add_self N
  rw [← f.map_add, M.zero_add]

private theorem linMap_neg {R : CommRingData} {M N : ModData R} (f : LinMap M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_neg_unique N
  rw [← f.map_add, M.add_neg, linMap_zero]

private theorem linMap_sub {R : CommRingData} {M N : ModData R} (f : LinMap M N)
    (a b : M.Carrier) : f.toFun (M.sub a b) = N.sub (f.toFun a) (f.toFun b) := by
  dsimp only [ModData.sub]
  rw [f.map_add, linMap_neg]

private theorem signSmul_zero {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.signSmul 0 x = x := rfl

private theorem signSmul_one {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.signSmul 1 x = M.neg x := rfl

private theorem signSmul_succ {R : CommRingData} (M : ModData R) (k : Nat) (x : M.Carrier) :
    M.signSmul (k + 1) x = M.neg (M.signSmul k x) := by
  dsimp only [ModData.signSmul]
  have hmod : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  by_cases hk : k % 2 = 0
  · have h1 : ¬ ((k + 1) % 2 = 0) := by omega
    rw [if_pos hk, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := hmod.mpr hk
    rw [if_neg hk, if_pos h1, mod_neg_neg]

private theorem signSmul_add_two {R : CommRingData} (M : ModData R) (k : Nat) (x : M.Carrier) :
    M.signSmul (k + 2) x = M.signSmul k x := by
  rw [signSmul_succ, signSmul_succ, mod_neg_neg]

private theorem signSmul_invol {R : CommRingData} (M : ModData R) (k : Nat) (x : M.Carrier) :
    M.signSmul k (M.signSmul k x) = x := by
  dsimp only [ModData.signSmul]
  split
  · rfl
  · exact mod_neg_neg M x

private theorem signSmul_comm {R : CommRingData} (M : ModData R) (k l : Nat) (x : M.Carrier) :
    M.signSmul k (M.signSmul l x) = M.signSmul (k + l) x := by
  induction k with
  | zero =>
    rw [signSmul_zero, Nat.zero_add]
  | succ k ih =>
    rw [signSmul_succ, ih, Nat.succ_add, signSmul_succ]

private theorem signSmul_zero_el {R : CommRingData} (M : ModData R) (k : Nat) :
    M.signSmul k M.zero = M.zero := by
  dsimp only [ModData.signSmul]
  split
  · rfl
  · exact mod_neg_zero M

private theorem signSmul_add {R : CommRingData} (M : ModData R) (k : Nat) (a b : M.Carrier) :
    M.signSmul k (M.add a b) = M.add (M.signSmul k a) (M.signSmul k b) := by
  dsimp only [ModData.signSmul]
  split
  · rfl
  · exact mod_neg_add_distrib M a b

private theorem signSmul_neg {R : CommRingData} (M : ModData R) (k : Nat) (x : M.Carrier) :
    M.signSmul k (M.neg x) = M.neg (M.signSmul k x) := by
  dsimp only [ModData.signSmul]
  split
  · rfl
  · rfl

private theorem linMap_signSmul {R : CommRingData} {M N : ModData R} (f : LinMap M N)
    (k : Nat) (x : M.Carrier) : f.toFun (M.signSmul k x) = N.signSmul k (f.toFun x) := by
  dsimp only [ModData.signSmul]
  split
  · rfl
  · exact linMap_neg f x

private theorem finSum_zero {R : CommRingData} (M : ModData R) (n : Nat) :
    M.finSum (fun _ : Fin n => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [ModData.finSum]
    rw [ih, M.zero_add]

private theorem finSum_congr {R : CommRingData} (M : ModData R) {n : Nat}
    {f g : Fin n → M.Carrier} (h : ∀ i, f i = g i) : M.finSum f = M.finSum g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem finSum_add {R : CommRingData} (M : ModData R) {n : Nat}
    (f g : Fin n → M.Carrier) :
    M.finSum (fun i => M.add (f i) (g i)) = M.add (M.finSum f) (M.finSum g) := by
  induction n with
  | zero => exact (M.zero_add M.zero).symm
  | succ m ih =>
    dsimp only [ModData.finSum]
    rw [ih]
    calc M.add (M.add (M.finSum (fun i : Fin m => f i.castSucc))
            (M.finSum (fun i : Fin m => g i.castSucc)))
          (M.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩))
        = M.add (M.finSum (fun i : Fin m => f i.castSucc))
            (M.add (M.finSum (fun i : Fin m => g i.castSucc))
              (M.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩))) := M.add_assoc _ _ _
      _ = M.add (M.finSum (fun i : Fin m => f i.castSucc))
            (M.add (M.add (M.finSum (fun i : Fin m => g i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩))
              (g ⟨m, Nat.lt_succ_self m⟩)) := by rw [← M.add_assoc (M.finSum (fun i : Fin m => g i.castSucc))]
      _ = M.add (M.finSum (fun i : Fin m => f i.castSucc))
            (M.add (M.add (f ⟨m, Nat.lt_succ_self m⟩) (M.finSum (fun i : Fin m => g i.castSucc)))
              (g ⟨m, Nat.lt_succ_self m⟩)) := by rw [M.add_comm (M.finSum (fun i : Fin m => g i.castSucc))]
      _ = M.add (M.finSum (fun i : Fin m => f i.castSucc))
            (M.add (f ⟨m, Nat.lt_succ_self m⟩)
              (M.add (M.finSum (fun i : Fin m => g i.castSucc)) (g ⟨m, Nat.lt_succ_self m⟩))) := by
          rw [M.add_assoc (f ⟨m, Nat.lt_succ_self m⟩)]
      _ = M.add (M.add (M.finSum (fun i : Fin m => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩))
            (M.add (M.finSum (fun i : Fin m => g i.castSucc)) (g ⟨m, Nat.lt_succ_self m⟩)) :=
          (M.add_assoc _ _ _).symm

private theorem finSum_neg {R : CommRingData} (M : ModData R) {n : Nat}
    (f : Fin n → M.Carrier) :
    M.finSum (fun i => M.neg (f i)) = M.neg (M.finSum f) := by
  induction n with
  | zero => exact (mod_neg_zero M).symm
  | succ m ih =>
    dsimp only [ModData.finSum]
    rw [ih, mod_neg_add_distrib]

private theorem linMap_finSum {R : CommRingData} {M N : ModData R} (g : LinMap M N)
    {n : Nat} (f : Fin n → M.Carrier) :
    g.toFun (M.finSum f) = N.finSum (fun i => g.toFun (f i)) := by
  induction n with
  | zero => exact linMap_zero g
  | succ m ih =>
    dsimp only [ModData.finSum]
    rw [g.map_add, ih]

private theorem finSum_succ_first {R : CommRingData} (M : ModData R) {n : Nat}
    (f : Fin (n + 1) → M.Carrier) :
    M.finSum f = M.add (f ⟨0, Nat.zero_lt_succ n⟩) (M.finSum (fun i : Fin n => f i.succ)) := by
  induction n with
  | zero =>
    dsimp only [ModData.finSum]
    rw [M.zero_add, M.add_zero]
    rfl
  | succ m ih =>
    have hstep : M.finSum f =
        M.add (M.finSum (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) := rfl
    rw [hstep, ih (fun i : Fin (m + 1) => f i.castSucc)]
    have hlast : M.finSum (fun i : Fin (m + 1) => f i.succ) =
        M.add (M.finSum (fun i : Fin m => f i.succ.castSucc)) (f (Fin.last (m + 1))) := by
      dsimp only [ModData.finSum]
      have h1 : (fun i : Fin m => f i.castSucc.succ) = (fun i : Fin m => f i.succ.castSucc) := by
        funext i; rfl
      have h2 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      rw [h1, h2]
    rw [hlast, M.add_assoc]
    rfl

private theorem finSum_swap {R : CommRingData} (M : ModData R) {m n : Nat}
    (f : Fin m → Fin n → M.Carrier) :
    M.finSum (fun i => M.finSum (fun j => f i j)) =
      M.finSum (fun j => M.finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp only [ModData.finSum]
    exact (finSum_zero M n).symm
  | succ m' ih =>
    dsimp only [ModData.finSum]
    rw [ih, ← finSum_add]

private theorem castMod_rfl {R : CommRingData} {M : ModData R} (x : M.Carrier) :
    castMod rfl x = x := rfl

private theorem castMod_trans {R : CommRingData} {M N P : ModData R}
    (h1 : M = N) (h2 : N = P) (x : M.Carrier) :
    castMod h2 (castMod h1 x) = castMod (h1.trans h2) x := by
  cases h1; cases h2; rfl

private theorem castMod_zero {R : CommRingData} {M N : ModData R} (h : M = N) :
    castMod h M.zero = N.zero := by
  cases h; rfl

private theorem castMod_add {R : CommRingData} {M N : ModData R} (h : M = N) (a b : M.Carrier) :
    castMod h (M.add a b) = N.add (castMod h a) (castMod h b) := by
  cases h; rfl

private theorem castMod_neg {R : CommRingData} {M N : ModData R} (h : M = N) (a : M.Carrier) :
    castMod h (M.neg a) = N.neg (castMod h a) := by
  cases h; rfl

private theorem castMod_sub {R : CommRingData} {M N : ModData R} (h : M = N) (a b : M.Carrier) :
    castMod h (M.sub a b) = N.sub (castMod h a) (castMod h b) := by
  cases h; rfl

private theorem castMod_signSmul {R : CommRingData} {M N : ModData R} (h : M = N)
    (k : Nat) (a : M.Carrier) :
    castMod h (M.signSmul k a) = N.signSmul k (castMod h a) := by
  cases h; rfl

private theorem castMod_eq_iff {R : CommRingData} {M N : ModData R} (h : M = N)
    (a b : M.Carrier) : castMod h a = castMod h b ↔ a = b := by
  cases h; rfl


/-! ## Section 2 (Part 1): Alternating Cochain Differential & Split Cosimplicial Exactness -/

private theorem cosimpDiff_zero_aug {R : CommRingData} (X : AugCosimpMod R)
    (x : X.augObj.Carrier) :
    (cosimpDiff X.cosimp 0).toFun (X.aug.toFun x) = (X.cosimp.obj 1).zero := by
  dsimp only [cosimpDiff]
  rw [finSum_succ_first, finSum_succ_first]
  dsimp only [ModData.finSum]
  have h1 : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ = ⟨1, by omega⟩ := Fin.ext rfl
  rw [(X.cosimp.obj 1).add_zero, h1, signSmul_zero, signSmul_one, X.aug_eq x]
  exact (X.cosimp.obj 1).add_neg _

private theorem finSum_cancel_pairs {R : CommRingData} (M : ModData R) (n : Nat)
    (g : Fin (n + 1) → Fin (n + 2) → M.Carrier)
    (hpair : ∀ (i : Fin (n + 1)) (j : Fin (n + 2)),
      i.val < j.val →
      g ⟨j.val - 1, by omega⟩ i.castSucc = M.neg (g i j)) :
    M.finSum (fun i : Fin (n + 1) => M.finSum (fun j : Fin (n + 2) => g i j)) = M.zero := by
  -- Split each inner sum into j ≤ i and j > i using a pairing involution on Fin (n+1) × Fin (n+2)
  let lower : Fin (n + 1) → Fin (n + 2) → M.Carrier := fun i j =>
    if i.val < j.val then g i j else M.zero
  let upper : Fin (n + 1) → Fin (n + 2) → M.Carrier := fun i j =>
    if i.val < j.val then M.zero else g i j
  have hsplit : ∀ i j, g i j = M.add (lower i j) (upper i j) := by
    intro i j
    dsimp only [lower, upper]
    by_cases h : i.val < j.val
    · rw [if_pos h, if_pos h, M.add_zero]
    · rw [if_neg h, if_neg h, M.zero_add]
  have hsum_split :
      M.finSum (fun i => M.finSum (fun j => g i j)) =
      M.add (M.finSum (fun i => M.finSum (fun j => lower i j)))
            (M.finSum (fun i => M.finSum (fun j => upper i j))) := by
    rw [← finSum_add]
    apply finSum_congr; intro i
    rw [← finSum_add]
    apply finSum_congr; intro j
    exact hsplit i j
  rw [hsum_split]
  -- Show upper double sum = neg (lower double sum) by swapping indices
  have hupper_eq : M.finSum (fun i => M.finSum (fun j => upper i j)) =
      M.neg (M.finSum (fun i => M.finSum (fun j => lower i j))) := by
    rw [finSum_swap M upper]
    -- Re-index j : Fin (n+2) into j = 0 (no i < 0? Wait: upper has j ≤ i, so j = n+1 has no i ≥ n+1!)
    -- Actually, for j : Fin (n+2) and i : Fin (n+1):
    -- j.val ≤ i.val means j.val < n+1 (so j = j'.castSucc for j' : Fin (n+1)) and j'.val < i.succ.val!
    -- Therefore ∑_{j : Fin (n+2)} ∑_{i : Fin (n+1)} upper i j
    -- = ∑_{j' : Fin (n+1)} ∑_{i : Fin (n+1)} upper i j'.castSucc  (since j = n+1 gives upper i (n+1) = 0)
    -- = ∑_{j' : Fin (n+1)} ∑_{k : Fin (n+2)} (if j'.val < k.val then M.neg (g j' k) else 0)
    -- = M.neg (∑_{j' : Fin (n+1)} ∑_{k : Fin (n+2)} lower j' k)!
    have hdrop_last :
        M.finSum (fun j : Fin (n + 2) => M.finSum (fun i : Fin (n + 1) => upper i j)) =
        M.finSum (fun j' : Fin (n + 1) => M.finSum (fun i : Fin (n + 1) => upper i j'.castSucc)) := by
      change M.add (M.finSum (fun j' : Fin (n + 1) => M.finSum (fun i : Fin (n + 1) => upper i j'.castSucc)))
        (M.finSum (fun i : Fin (n + 1) => upper i (Fin.last (n + 1)))) = _
      have hlast : M.finSum (fun i : Fin (n + 1) => upper i (Fin.last (n + 1))) = M.zero := by
        rw [← finSum_zero M (n + 1)]
        apply finSum_congr; intro i
        dsimp only [upper]
        have hlt : i.val < (Fin.last (n + 1)).val := i.isLt
        rw [if_pos hlt]
      rw [hlast, M.add_zero]
    rw [hdrop_last, ← finSum_neg]
    apply finSum_congr; intro j'
    rw [← finSum_neg]
    -- Now compare ∑_{i : Fin (n+1)} upper i j'.castSucc with ∑_{k : Fin (n+2)} M.neg (lower j' k)
    -- Drop k = 0 from the RHS (since lower j' 0 = 0 because ¬ (j'.val < 0))
    rw [finSum_succ_first M (fun k : Fin (n + 2) => M.neg (lower j' k))]
    have hk0 : M.neg (lower j' ⟨0, Nat.zero_lt_succ (n + 1)⟩) = M.zero := by
      dsimp only [lower]
      have hnot : ¬ (j'.val < 0) := by omega
      rw [if_neg hnot, mod_neg_zero]
    rw [hk0, M.zero_add]
    apply finSum_congr; intro i
    dsimp only [upper, lower]
    have his : i.succ.val = i.val + 1 := rfl
    have hjc : j'.castSucc.val = j'.val := rfl
    by_cases h : j'.val < i.succ.val
    · have hnot : ¬ (i.val < j'.castSucc.val) := by omega
      rw [if_neg hnot, if_pos h]
      have hp := hpair j' i.succ h
      have hi_eq : (⟨i.succ.val - 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
      rw [hi_eq] at hp
      exact hp
    · have hlt : i.val < j'.castSucc.val := by omega
      rw [if_pos hlt, if_neg h, mod_neg_zero]
  rw [hupper_eq, M.add_neg]

private theorem cosimpDiff_comp_self {R : CommRingData} (X : CosimpMod R) (p : Nat)
    (x : (X.obj p).Carrier) :
    (cosimpDiff X (p + 1)).toFun ((cosimpDiff X p).toFun x) = (X.obj (p + 2)).zero := by
  dsimp only [cosimpDiff]
  have hexpand :
      (X.obj (p + 2)).finSum (fun j : Fin (p + 3) =>
        (X.obj (p + 2)).signSmul j.val ((X.coface (p + 1) j).toFun
          ((X.obj (p + 1)).finSum (fun i : Fin (p + 2) =>
            (X.obj (p + 1)).signSmul i.val ((X.coface p i).toFun x))))) =
      (X.obj (p + 2)).finSum (fun i : Fin (p + 2) =>
        (X.obj (p + 2)).finSum (fun j : Fin (p + 3) =>
          (X.obj (p + 2)).signSmul (j.val + i.val)
            ((X.coface (p + 1) j).toFun ((X.coface p i).toFun x)))) := by
    rw [finSum_swap]
    apply finSum_congr; intro j
    rw [linMap_finSum (X.coface (p + 1) j)]
    have hsign_sum : ∀ {n : Nat} (f : Fin n → (X.obj (p + 2)).Carrier),
        (X.obj (p + 2)).signSmul j.val ((X.obj (p + 2)).finSum f) =
          (X.obj (p + 2)).finSum (fun i => (X.obj (p + 2)).signSmul j.val (f i)) := by
      intro n f
      induction n with
      | zero => exact signSmul_zero_el _ _
      | succ m ih =>
        dsimp only [ModData.finSum]
        rw [signSmul_add, ih]
    rw [hsign_sum]
    apply finSum_congr; intro i
    rw [linMap_signSmul, signSmul_comm]
  rw [hexpand]
  apply finSum_cancel_pairs (X.obj (p + 2)) (p + 1)
  intro i j hij
  have hco := X.coface_coface p i j x hij
  rw [← hco]
  have hparity : (i.castSucc.val + (j.val - 1)) + 1 = j.val + i.val := by
    change (i.val + (j.val - 1)) + 1 = j.val + i.val; omega
  rw [← hparity, signSmul_succ, mod_neg_neg]

private theorem part1_split_exact {R : CommRingData} (X : AugCosimpMod R)
    (hsp : Nonempty (SplitAugCosimpMod X)) :
    IsExactAt (zeroLinMap (zeroMod R) X.augObj) X.aug ∧
    IsExactAt X.aug (cosimpDiff X.cosimp 0) ∧
    ∀ p : Nat, IsExactAt (cosimpDiff X.cosimp p) (cosimpDiff X.cosimp (p + 1)) := by
  rcases hsp with ⟨sp⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Exactness at `0 → X.augObj → X.cosimp.obj 0`
    refine ⟨fun _ => linMap_zero X.aug, fun y hy => ?_⟩
    refine ⟨PUnit.unit, ?_⟩
    have h1 := congrArg sp.sNeg.toFun hy
    rw [sp.sNeg_aug, linMap_zero sp.sNeg] at h1
    exact h1.symm
  · -- Exactness at `X.augObj → X.cosimp.obj 0 → X.cosimp.obj 1`
    refine ⟨cosimpDiff_zero_aug X, fun y hy => ?_⟩
    refine ⟨sp.sNeg.toFun y, ?_⟩
    have h1 := congrArg (sp.sExtra 0).toFun hy
    rw [linMap_zero (sp.sExtra 0)] at h1
    dsimp only [cosimpDiff] at h1
    rw [finSum_succ_first, finSum_succ_first] at h1
    dsimp only [ModData.finSum] at h1
    have hf1 : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ = ⟨1, by omega⟩ := Fin.ext rfl
    rw [(X.cosimp.obj 1).add_zero, hf1, signSmul_zero, signSmul_one] at h1
    rw [(sp.sExtra 0).map_add, linMap_neg (sp.sExtra 0),
        sp.sExtra_zero_coface0, sp.sExtra_zero_coface1] at h1
    exact mod_sub_eq_zero (X.cosimp.obj 0) h1
  · -- Exactness at `X.cosimp.obj p → X.cosimp.obj (p + 1) → X.cosimp.obj (p + 2)`
    intro p
    refine ⟨cosimpDiff_comp_self X.cosimp p, fun y hy => ?_⟩
    refine ⟨(sp.sExtra p).toFun y, ?_⟩
    have h1 := congrArg (sp.sExtra (p + 1)).toFun hy
    rw [linMap_zero (sp.sExtra (p + 1))] at h1
    dsimp only [cosimpDiff] at h1
    rw [finSum_succ_first (X.cosimp.obj (p + 2))] at h1
    rw [(sp.sExtra (p + 1)).map_add, linMap_finSum (sp.sExtra (p + 1))] at h1
    have h0 : (sp.sExtra (p + 1)).toFun
        ((X.cosimp.obj (p + 2)).signSmul 0 ((X.cosimp.coface (p + 1) ⟨0, Nat.zero_lt_succ (p + 2)⟩).toFun y)) = y := by
      rw [signSmul_zero, sp.sExtra_coface0]
    rw [h0] at h1
    have htail :
        (X.cosimp.obj (p + 1)).finSum (fun i : Fin (p + 2) =>
          (sp.sExtra (p + 1)).toFun ((X.cosimp.obj (p + 2)).signSmul i.succ.val
            ((X.cosimp.coface (p + 1) i.succ).toFun y))) =
        (X.cosimp.obj (p + 1)).neg ((cosimpDiff X.cosimp p).toFun ((sp.sExtra p).toFun y)) := by
      dsimp only [cosimpDiff]
      rw [← finSum_neg]
      apply finSum_congr; intro i
      have his : i.succ.val = i.val + 1 := rfl
      rw [linMap_signSmul (sp.sExtra (p + 1)), sp.sExtra_coface_succ, his, signSmul_succ]
    rw [htail] at h1
    exact (mod_sub_eq_zero (X.cosimp.obj (p + 1)) h1).symm

/-! ## Section 3 (Part 2): Faithfully Flat Descent for Augmented Cosimplicial Modules -/

private theorem baseChangeMap_finSum {R S : CommRingData} (f : RingHomData R S)
    {M N : ModData R} {n : Nat} (g : Fin n → LinMap M N) (x : (baseChange f M).Carrier) :
    (baseChange f N).finSum (fun i => (baseChangeMap f (g i)).toFun x) =
      (baseChangeMap f
        { toFun := fun m => N.finSum (fun i => (g i).toFun m)
          map_add := fun a b => by
            rw [← finSum_add]
            apply finSum_congr; intro i; exact (g i).map_add a b
          map_smul := fun r a => by
            have hsmul : ∀ {k : Nat} (h : Fin k → N.Carrier),
                N.finSum (fun i => N.smul r (h i)) = N.smul r (N.finSum h) := by
              intro k h
              induction k with
              | zero => exact (mod_smul_zero N r).symm
              | succ m ih => dsimp only [ModData.finSum]; rw [ih, N.smul_add]
            rw [← hsmul]
            apply finSum_congr; intro i; exact (g i).map_smul r a }).toFun x := by
  induction x using Quot.ind with | _ e =>
  induction e with
  | zero =>
    change (baseChange f N).finSum (fun i => (baseChangeMap f (g i)).toFun (baseChange f M).zero) = (baseChange f N).zero
    rw [← finSum_zero (baseChange f N) n]
    apply finSum_congr; intro i; exact linMap_zero (baseChangeMap f (g i))
  | pure m s =>
    induction n with
    | zero =>
      dsimp only [ModData.finSum, baseChangeMap, tensorExprMap]
      -- Quot.mk _ (.pure N.zero s) = Quot.mk _ .zero
      have h0 : (baseChange f N).add (Quot.mk (TensorRel f N) (TensorExpr.pure N.zero s))
          (Quot.mk (TensorRel f N) (TensorExpr.pure N.zero s)) =
          Quot.mk (TensorRel f N) (TensorExpr.pure N.zero s) := by
        have hp : TensorRel f N (TensorExpr.pure (N.add N.zero N.zero) s)
            (TensorExpr.add (TensorExpr.pure N.zero s) (TensorExpr.pure N.zero s)) :=
          TensorRel.pure_add_left N.zero N.zero s
        rw [N.zero_add] at hp
        exact (Quot.sound hp).symm
      exact (mod_zero_eq_of_add_self (baseChange f N) _ h0).symm
    | succ k ih =>
      dsimp only [ModData.finSum]
      rw [ih (fun i => g i.castSucc)]
      exact (Quot.sound (TensorRel.pure_add_left _ _ s)).symm
  | add u v ihu ihv =>
    have h1 : (baseChange f N).finSum (fun i => (baseChangeMap f (g i)).toFun
        ((baseChange f M).add (Quot.mk _ u) (Quot.mk _ v))) =
      (baseChange f N).add
        ((baseChange f N).finSum (fun i => (baseChangeMap f (g i)).toFun (Quot.mk _ u)))
        ((baseChange f N).finSum (fun i => (baseChangeMap f (g i)).toFun (Quot.mk _ v))) := by
      rw [← finSum_add]
      apply finSum_congr; intro i
      exact (baseChangeMap f (g i)).map_add _ _
    change (baseChange f N).finSum (fun i => (baseChangeMap f (g i)).toFun
        ((baseChange f M).add (Quot.mk _ u) (Quot.mk _ v))) = _
    rw [h1, ihu, ihv]
    rfl
  | neg u ihu =>
    have h1 : (baseChange f N).finSum (fun i => (baseChangeMap f (g i)).toFun
        ((baseChange f M).neg (Quot.mk _ u))) =
      (baseChange f N).neg ((baseChange f N).finSum (fun i => (baseChangeMap f (g i)).toFun (Quot.mk _ u))) := by
      rw [← finSum_neg]
      apply finSum_congr; intro i
      exact linMap_neg (baseChangeMap f (g i)) _
    change (baseChange f N).finSum (fun i => (baseChangeMap f (g i)).toFun
        ((baseChange f M).neg (Quot.mk _ u))) = _
    rw [h1, ihu]
    rfl

private theorem baseChangeMap_signSmul {R S : CommRingData} (f : RingHomData R S)
    {M N : ModData R} (k : Nat) (g : LinMap M N) (x : (baseChange f M).Carrier) :
    (baseChange f N).signSmul k ((baseChangeMap f g).toFun x) =
      (baseChangeMap f
        { toFun := fun m => N.signSmul k (g.toFun m)
          map_add := fun a b => by rw [g.map_add, signSmul_add]
          map_smul := fun r a => by
            rw [g.map_smul]
            dsimp only [ModData.signSmul]
            split
            · rfl
            · symm; apply mod_neg_unique N; rw [← N.smul_add, N.add_neg, mod_smul_zero] }).toFun x := by
  dsimp only [ModData.signSmul]
  split
  · rfl
  · induction x using Quot.ind with | _ e =>
    induction e with
    | zero => exact mod_neg_zero (baseChange f N)
    | pure m s =>
      symm
      apply mod_neg_unique (baseChange f N)
      change (baseChange f N).add (Quot.mk (TensorRel f N) (TensorExpr.pure (g.toFun m) s))
          (Quot.mk (TensorRel f N) (TensorExpr.pure (N.neg (g.toFun m)) s)) = (baseChange f N).zero
      have h0 : (baseChange f N).add (Quot.mk (TensorRel f N) (TensorExpr.pure (g.toFun m) s))
          (Quot.mk (TensorRel f N) (TensorExpr.pure (N.neg (g.toFun m)) s)) =
          Quot.mk (TensorRel f N) (TensorExpr.pure N.zero s) := by
        have hp := TensorRel.pure_add_left (f := f) (M := N) (g.toFun m) (N.neg (g.toFun m)) s
        rw [N.add_neg] at hp
        exact (Quot.sound hp).symm
      rw [h0]
      apply mod_zero_eq_of_add_self (baseChange f N)
      have hp := TensorRel.pure_add_left (f := f) (M := N) N.zero N.zero s
      rw [N.zero_add] at hp
      exact (Quot.sound hp).symm
    | add u v ihu ihv =>
      have hl : (baseChangeMap f g).toFun (Quot.mk (TensorRel f M) (TensorExpr.add u v)) =
          (baseChange f N).add ((baseChangeMap f g).toFun (Quot.mk _ u)) ((baseChangeMap f g).toFun (Quot.mk _ v)) := rfl
      rw [hl, mod_neg_add_distrib, ihu, ihv]
      rfl
    | neg u ihu =>
      have hl : (baseChangeMap f g).toFun (Quot.mk (TensorRel f M) (TensorExpr.neg u)) =
          (baseChange f N).neg ((baseChangeMap f g).toFun (Quot.mk _ u)) := rfl
      rw [hl, ihu]
      rfl

private theorem cosimpDiff_baseChange {R S : CommRingData} (f : RingHomData R S)
    (X : AugCosimpMod R) (p : Nat) (x : (baseChange f (X.cosimp.obj p)).Carrier) :
    (cosimpDiff (baseChangeAugCosimp f X).cosimp p).toFun x =
      (baseChangeMap f (cosimpDiff X.cosimp p)).toFun x := by
  dsimp only [cosimpDiff, baseChangeAugCosimp]
  let g : Fin (p + 2) → LinMap (X.cosimp.obj p) (X.cosimp.obj (p + 1)) := fun i =>
    { toFun := fun m => (X.cosimp.obj (p + 1)).signSmul i.val ((X.cosimp.coface p i).toFun m)
      map_add := fun a b => by rw [(X.cosimp.coface p i).map_add, signSmul_add]
      map_smul := fun r a => by
        rw [(X.cosimp.coface p i).map_smul]
        dsimp only [ModData.signSmul]
        split
        · rfl
        · symm; apply mod_neg_unique; rw [← ModData.smul_add, ModData.add_neg, mod_smul_zero] }
  have h1 : (baseChange f (X.cosimp.obj (p + 1))).finSum
      (fun i : Fin (p + 2) =>
        (baseChange f (X.cosimp.obj (p + 1))).signSmul i.val
          ((baseChangeMap f (X.cosimp.coface p i)).toFun x)) =
      (baseChange f (X.cosimp.obj (p + 1))).finSum (fun i => (baseChangeMap f (g i)).toFun x) := by
    apply finSum_congr; intro i
    exact baseChangeMap_signSmul f i.val (X.cosimp.coface p i) x
  rw [h1, baseChangeMap_finSum f g x]

private theorem baseChange_zeroMod_subsingleton {R S : CommRingData} (f : RingHomData R S)
    (x : (baseChange f (zeroMod R)).Carrier) : x = (baseChange f (zeroMod R)).zero := by
  induction x using Quot.ind with | _ e =>
  induction e with
  | zero => rfl
  | pure u s =>
    cases u
    apply mod_zero_eq_of_add_self (baseChange f (zeroMod R))
    have hp := TensorRel.pure_add_left (f := f) (M := zeroMod R) PUnit.unit PUnit.unit s
    exact (Quot.sound hp).symm
  | add u v ihu ihv =>
    have hadd : Quot.mk (TensorRel f (zeroMod R)) (TensorExpr.add u v) =
        (baseChange f (zeroMod R)).add (Quot.mk _ u) (Quot.mk _ v) := rfl
    rw [hadd, ihu, ihv, (baseChange f (zeroMod R)).zero_add]
  | neg u ihu =>
    have hneg : Quot.mk (TensorRel f (zeroMod R)) (TensorExpr.neg u) =
        (baseChange f (zeroMod R)).neg (Quot.mk _ u) := rfl
    rw [hneg, ihu, mod_neg_zero]

private theorem part2_ff_descent {R S : CommRingData} (f : RingHomData R S)
    (hff : IsFaithfullyFlat f) (X : AugCosimpMod R)
    (hsp : Nonempty (SplitAugCosimpMod (baseChangeAugCosimp f X))) :
    IsExactAt (zeroLinMap (zeroMod R) X.augObj) X.aug ∧
    IsExactAt X.aug (cosimpDiff X.cosimp 0) ∧
    ∀ p : Nat, IsExactAt (cosimpDiff X.cosimp p) (cosimpDiff X.cosimp (p + 1)) := by
  have hex := part1_split_exact (baseChangeAugCosimp f X) hsp
  refine ⟨?_, ?_, ?_⟩
  · -- Reflect exactness of `0 → X.augObj → X.cosimp.obj 0`
    apply hff.faithful (zeroLinMap (zeroMod R) X.augObj) X.aug (fun _ => linMap_zero X.aug)
    refine ⟨fun qx => ?_, fun qy hqy => ?_⟩
    · rw [baseChange_zeroMod_subsingleton f qx, linMap_zero, linMap_zero]
    · rcases hex.1.2 qy hqy with ⟨_, hu⟩
      refine ⟨(baseChange f (zeroMod R)).zero, ?_⟩
      rw [linMap_zero]
      exact hu
  · -- Reflect exactness of `X.augObj → X.cosimp.obj 0 → X.cosimp.obj 1`
    apply hff.faithful X.aug (cosimpDiff X.cosimp 0) (cosimpDiff_zero_aug X)
    refine ⟨fun qx => ?_, fun qy hqy => ?_⟩
    · rw [← cosimpDiff_baseChange f X 0]
      exact hex.2.1.1 qx
    · rw [← cosimpDiff_baseChange f X 0] at hqy
      exact hex.2.1.2 qy hqy
  · -- Reflect exactness of `X.cosimp.obj p → X.cosimp.obj (p + 1) → X.cosimp.obj (p + 2)`
    intro p
    apply hff.faithful (cosimpDiff X.cosimp p) (cosimpDiff X.cosimp (p + 1))
      (cosimpDiff_comp_self X.cosimp p)
    refine ⟨fun qx => ?_, fun qy hqy => ?_⟩
    · rw [← cosimpDiff_baseChange f X (p + 1), ← cosimpDiff_baseChange f X p]
      exact (hex.2.2 p).1 qx
    · rw [← cosimpDiff_baseChange f X (p + 1)] at hqy
      rcases (hex.2.2 p).2 qy hqy with ⟨qx, hqx⟩
      exact ⟨qx, (cosimpDiff_baseChange f X p qx).symm.trans hqx⟩

/-! ## Section 4 (Part 3): Product Totalization `Tot(C)`, Staircase Acyclicity & Augmented Descent -/

private theorem cast_dv_eq {R : CommRingData} (C : Bicomplex R) (p : Nat) {q₁ q₂ : Int}
    (hq : q₁ = q₂) (x : (C.obj p (q₁ + 1)).Carrier) :
    castMod (congrArg (C.obj p) hq) ((C.dv p q₁).toFun x) =
      (C.dv p q₂).toFun (castMod (congrArg (C.obj p) (congrArg (· + 1) hq)) x) := by
  cases hq; rfl

private theorem cast_dh_eq {R : CommRingData} (C : Bicomplex R) (p : Nat) {q₁ q₂ : Int}
    (hq : q₁ = q₂) (x : (C.obj p q₁).Carrier) :
    castMod (congrArg (C.obj (p + 1)) hq) ((C.dh p q₁).toFun x) =
      (C.dh p q₂).toFun (castMod (congrArg (C.obj p) hq) x) := by
  cases hq; rfl



private theorem tot_sub_add_cancel_apply {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (totMod C k).Carrier) (p : Nat) :
    ((by rw [Int.sub_add_cancel]; exact x : (q : Nat) → (C.obj q (((k - 1) + 1) + (q : Int))).Carrier) p) =
      castMod (congrArg (C.obj p) (by omega : k + (p : Int) = ((k - 1) + 1) + (p : Int))) (x p) := by
  have h : ∀ (k₁ k₂ : Int) (heq : k₁ = k₂) (y : (totMod C k₂).Carrier),
      ((by rw [heq]; exact y : (q : Nat) → (C.obj q (k₁ + (q : Int))).Carrier) p) =
        castMod (congrArg (C.obj p) (by rw [heq])) (y p) := by
    intro k₁ k₂ heq y; cases heq; rfl
  exact h ((k - 1) + 1) k (Int.sub_add_cancel k 1) x

private theorem tot_sub_add_cancel_apply_zero {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (totMod C k).Carrier) :
    ((by rw [Int.sub_add_cancel]; exact x : (q : Nat) → (C.obj q (((k - 1) + 1) + (q : Int))).Carrier) 0) =
      castMod (congrArg (C.obj 0) (by omega : k + (0 : Int) = ((k - 1) + 1) + (0 : Int))) (x 0) :=
  tot_sub_add_cancel_apply C k x 0

private theorem totDiffFun_zero_at {R : CommRingData} (C : Bicomplex R) (k : Int)
    (y : (p : Nat) → (C.obj p ((k + 1) + (p : Int))).Carrier) :
    totDiffFun C k y 0 =
      (C.dv 0 (k + (0 : Int))).toFun
        (castMod (congrArg (C.obj 0) (by omega : (k + 1) + (0 : Int) = (k + (0 : Int)) + 1)) (y 0)) := by
  dsimp only [totDiffFun]
  rw [signSmul_zero]
  have hrec : ∀ {a b : Int} (h : a = b) (u : (C.obj 0 b).Carrier),
      (h ▸ u : (C.obj 0 a).Carrier) = castMod (congrArg (C.obj 0) h.symm) u := by
    intro a b h u; cases h; rfl
  exact congrArg (C.dv 0 (k + (0 : Int))).toFun (hrec (by omega) (y 0))

private theorem totDiffFun_succ_at {R : CommRingData} (C : Bicomplex R) (k : Int)
    (y : (p : Nat) → (C.obj p ((k + 1) + (p : Int))).Carrier) (p : Nat) :
    totDiffFun C k y (p + 1) =
      (C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).add
        ((C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).signSmul (p + 1)
          ((C.dv (p + 1) (k + ((p + 1 : Nat) : Int))).toFun
            (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + ((p + 1 : Nat) : Int) = (k + ((p + 1 : Nat) : Int)) + 1)) (y (p + 1)))))
        (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + (p : Int) = k + ((p + 1 : Nat) : Int)))
          ((C.dh p ((k + 1) + (p : Int))).toFun (y p))) := by
  dsimp only [totDiffFun]
  have hrec : ∀ {a b : Int} (h : a = b) (u : (C.obj (p + 1) b).Carrier),
      (h ▸ u : (C.obj (p + 1) a).Carrier) = castMod (congrArg (C.obj (p + 1)) h.symm) u := by
    intro a b h u; cases h; rfl
  exact congr
    (congrArg (C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).add
      (congrArg ((C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).signSmul (p + 1))
        (congrArg (C.dv (p + 1) (k + ((p + 1 : Nat) : Int))).toFun
          (hrec (by omega) (y (p + 1))))))
    (hrec (by omega) ((C.dh p ((k + 1) + (p : Int))).toFun (y p)))

private theorem totDiffFun_add {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x y : (totMod C (k + 1)).Carrier) (p : Nat) :
    totDiffFun C k ((totMod C (k + 1)).add x y) p =
      (C.obj p (k + (p : Int))).add (totDiffFun C k x p) (totDiffFun C k y p) := by
  cases p with
  | zero =>
    rw [totDiffFun_zero_at C k ((totMod C (k + 1)).add x y), totDiffFun_zero_at C k x, totDiffFun_zero_at C k y]
    change (C.dv 0 (k + (0 : Int))).toFun (castMod _ ((C.obj 0 ((k + 1) + (0 : Int))).add (x 0) (y 0))) = (C.obj 0 (k + (0 : Int))).add _ _
    rw [castMod_add, (C.dv 0 (k + (0 : Int))).map_add]
  | succ p' =>
    rw [totDiffFun_succ_at C k ((totMod C (k + 1)).add x y) p', totDiffFun_succ_at C k x p', totDiffFun_succ_at C k y p']
    change (C.obj (p' + 1) (k + ((p' + 1 : Nat) : Int))).add
      ((C.obj (p' + 1) (k + ((p' + 1 : Nat) : Int))).signSmul (p' + 1)
        ((C.dv (p' + 1) (k + ((p' + 1 : Nat) : Int))).toFun
          (castMod _ ((C.obj (p' + 1) ((k + 1) + ((p' + 1 : Nat) : Int))).add (x (p' + 1)) (y (p' + 1))))))
      (castMod _ ((C.dh p' ((k + 1) + (p' : Int))).toFun
        ((C.obj p' ((k + 1) + (p' : Int))).add (x p') (y p')))) = _
    rw [castMod_add, (C.dv _ _).map_add, signSmul_add, (C.dh _ _).map_add, castMod_add]
    let M := C.obj (p' + 1) (k + ((p' + 1 : Nat) : Int))
    let h1 : (k + 1) + ((p' + 1 : Nat) : Int) = (k + ((p' + 1 : Nat) : Int)) + 1 := by omega
    let a := M.signSmul (p' + 1) ((C.dv (p' + 1) (k + ((p' + 1 : Nat) : Int))).toFun (castMod (congrArg (C.obj (p' + 1)) h1) (x (p' + 1))))
    let b := M.signSmul (p' + 1) ((C.dv (p' + 1) (k + ((p' + 1 : Nat) : Int))).toFun (castMod (congrArg (C.obj (p' + 1)) h1) (y (p' + 1))))
    let c := castMod (congrArg (C.obj (p' + 1)) (by omega : (k + 1) + (p' : Int) = k + ((p' + 1 : Nat) : Int))) ((C.dh p' ((k + 1) + (p' : Int))).toFun (x p'))
    let d := castMod (congrArg (C.obj (p' + 1)) (by omega : (k + 1) + (p' : Int) = k + ((p' + 1 : Nat) : Int))) ((C.dh p' ((k + 1) + (p' : Int))).toFun (y p'))
    change M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d)
    calc M.add (M.add a b) (M.add c d)
        = M.add a (M.add b (M.add c d)) := M.add_assoc _ _ _
      _ = M.add a (M.add (M.add b c) d) := by rw [← M.add_assoc b]
      _ = M.add a (M.add (M.add c b) d) := by rw [M.add_comm b c]
      _ = M.add a (M.add c (M.add b d)) := by rw [M.add_assoc c]
      _ = M.add (M.add a c) (M.add b d) := (M.add_assoc _ _ _).symm

private theorem totDiffFun_neg {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (totMod C (k + 1)).Carrier) (p : Nat) :
    totDiffFun C k ((totMod C (k + 1)).neg x) p =
      (C.obj p (k + (p : Int))).neg (totDiffFun C k x p) := by
  cases p with
  | zero =>
    rw [totDiffFun_zero_at C k ((totMod C (k + 1)).neg x), totDiffFun_zero_at C k x]
    change (C.dv 0 (k + (0 : Int))).toFun (castMod _ ((C.obj 0 ((k + 1) + (0 : Int))).neg (x 0))) = (C.obj 0 (k + (0 : Int))).neg _
    rw [castMod_neg, linMap_neg]
  | succ p' =>
    rw [totDiffFun_succ_at C k ((totMod C (k + 1)).neg x) p', totDiffFun_succ_at C k x p']
    change (C.obj (p' + 1) (k + ((p' + 1 : Nat) : Int))).add
      ((C.obj (p' + 1) (k + ((p' + 1 : Nat) : Int))).signSmul (p' + 1)
        ((C.dv (p' + 1) (k + ((p' + 1 : Nat) : Int))).toFun
          (castMod _ ((C.obj (p' + 1) ((k + 1) + ((p' + 1 : Nat) : Int))).neg (x (p' + 1))))))
      (castMod _ ((C.dh p' ((k + 1) + (p' : Int))).toFun
        ((C.obj p' ((k + 1) + (p' : Int))).neg (x p')))) = _
    rw [castMod_neg, linMap_neg, signSmul_neg, linMap_neg, castMod_neg, mod_neg_add_distrib]

private theorem totDiffFun_sub {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x y : (totMod C (k + 1)).Carrier) (p : Nat) :
    totDiffFun C k ((totMod C (k + 1)).sub x y) p =
      (C.obj p (k + (p : Int))).sub (totDiffFun C k x p) (totDiffFun C k y p) := by
  dsimp only [ModData.sub]
  rw [totDiffFun_add, totDiffFun_neg]

private theorem totDiffFun_comp {R : CommRingData} (C : Bicomplex R) (k : Int)
    (z : (totMod C ((k + 1) + 1)).Carrier) (p : Nat) :
    totDiffFun C k (totDiffFun C (k + 1) z) p = (C.obj p (k + (p : Int))).zero := by
  cases p with
  | zero =>
    rw [totDiffFun_zero_at C k (totDiffFun C (k + 1) z), totDiffFun_zero_at C (k + 1) z]
    rw [cast_dv_eq C 0 (by omega : (k + 1) + (0 : Int) = (k + (0 : Int)) + 1)]
    exact C.dv_comp 0 (k + (0 : Int)) _
  | succ p' =>
    rw [totDiffFun_succ_at C k (totDiffFun C (k + 1) z) p', totDiffFun_succ_at C (k + 1) z p']
    rw [castMod_add, (C.dv _ _).map_add, signSmul_add]
    have hdv2 : (C.dv (p' + 1) (k + ((p' + 1 : Nat) : Int))).toFun
        (castMod (congrArg (C.obj (p' + 1)) (by omega : (k + 1) + ((p' + 1 : Nat) : Int) = (k + ((p' + 1 : Nat) : Int)) + 1))
          ((C.obj (p' + 1) ((k + 1) + ((p' + 1 : Nat) : Int))).signSmul (p' + 1)
            ((C.dv (p' + 1) ((k + 1) + ((p' + 1 : Nat) : Int))).toFun
              (castMod (congrArg (C.obj (p' + 1)) (by omega : ((k + 1) + 1) + ((p' + 1 : Nat) : Int) = ((k + 1) + ((p' + 1 : Nat) : Int)) + 1)) (z (p' + 1)))))) =
        (C.obj (p' + 1) (k + ((p' + 1 : Nat) : Int))).zero := by
      rw [castMod_signSmul, linMap_signSmul]
      rw [cast_dv_eq C (p' + 1) (by omega : (k + 1) + ((p' + 1 : Nat) : Int) = (k + ((p' + 1 : Nat) : Int)) + 1)]
      rw [C.dv_comp (p' + 1) (k + ((p' + 1 : Nat) : Int)), signSmul_zero_el]
    rw [hdv2, signSmul_zero_el, (C.obj (p' + 1) (k + ((p' + 1 : Nat) : Int))).zero_add]
    -- Now compute the two remaining cross terms and show they cancel
    cases p' with
    | zero =>
      rw [totDiffFun_zero_at C (k + 1) z]
      rw [castMod_trans]
      rw [cast_dh_eq C 0 (by omega : ((k + 1) + 1) + ((0 : Nat) : Int) = (k + ((0 + 1 : Nat) : Int)) + 1)]
      rw [C.comm 0 (k + ((0 + 1 : Nat) : Int))]
      rw [cast_dh_eq C 0 (by omega : (k + 1) + ((0 : Nat) : Int) = k + ((0 + 1 : Nat) : Int))]
      rw [cast_dv_eq C 0 (by omega : (k + 1) + (0 : Int) = k + ((0 + 1 : Nat) : Int))]
      rw [castMod_trans, signSmul_one]
      exact mod_neg_add (C.obj 1 (k + ((0 + 1 : Nat) : Int))) _
    | succ q' =>
      rw [totDiffFun_succ_at C (k + 1) z q']
      rw [(C.dh (q' + 1) _).map_add, castMod_add]
      -- Second part of dh is dh ∘ dh = 0
      have hdh2 : castMod (congrArg (C.obj (q' + 1 + 1)) (by omega : (k + 1) + ((q' + 1 : Nat) : Int) = k + ((q' + 1 + 1 : Nat) : Int)))
          ((C.dh (q' + 1) ((k + 1) + ((q' + 1 : Nat) : Int))).toFun
            (castMod (congrArg (C.obj (q' + 1)) (by omega : ((k + 1) + 1) + (q' : Int) = (k + 1) + ((q' + 1 : Nat) : Int)))
              ((C.dh q' (((k + 1) + 1) + (q' : Int))).toFun (z q')))) =
          (C.obj (q' + 1 + 1) (k + ((q' + 1 + 1 : Nat) : Int))).zero := by
        rw [← cast_dh_eq C (q' + 1) (by omega : ((k + 1) + 1) + (q' : Int) = (k + 1) + ((q' + 1 : Nat) : Int))]
        rw [C.dh_comp q' (((k + 1) + 1) + (q' : Int)), castMod_zero, castMod_zero]
      rw [hdh2, (C.obj (q' + 1 + 1) (k + ((q' + 1 + 1 : Nat) : Int))).add_zero]
      -- Now match the two cross terms
      rw [castMod_trans]
      rw [cast_dh_eq C (q' + 1) (by omega : ((k + 1) + 1) + ((q' + 1 : Nat) : Int) = (k + ((q' + 1 + 1 : Nat) : Int)) + 1)]
      rw [C.comm (q' + 1) (k + ((q' + 1 + 1 : Nat) : Int))]
      rw [linMap_signSmul, castMod_signSmul]
      rw [cast_dh_eq C (q' + 1) (by omega : (k + 1) + ((q' + 1 : Nat) : Int) = k + ((q' + 1 + 1 : Nat) : Int))]
      rw [cast_dv_eq C (q' + 1) (by omega : (k + 1) + ((q' + 1 : Nat) : Int) = k + ((q' + 1 + 1 : Nat) : Int))]
      rw [castMod_trans, signSmul_succ]
      exact mod_neg_add (C.obj (q' + 1 + 1) (k + ((q' + 1 + 1 : Nat) : Int))) _

/-- Unpack the `Tot`-cycle hypothesis `totDiffFun C (k - 1) x p = 0` at `p = 0`. -/
private theorem totCycle_zero {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (totMod C k).Carrier)
    (hx : ∀ p, totDiffFun C (k - 1) (by rw [Int.sub_add_cancel]; exact x) p =
      (C.obj p ((k - 1) + (p : Int))).zero) :
    (chainPrevDiff (C.col 0) (k + (0 : Int))).toFun (x 0) = (C.obj 0 ((k + (0 : Int)) - 1)).zero := by
  have h0 := hx 0
  rw [totDiffFun_zero_at] at h0
  dsimp only [chainPrevDiff, Bicomplex.col]
  have heq : (k - 1) + (0 : Int) = (k + (0 : Int)) - 1 := by omega
  have h0' := congrArg (castMod (congrArg (C.obj 0) heq)) h0
  change castMod (congrArg (C.obj 0) heq) _ = castMod (congrArg (C.obj 0) heq) (C.obj 0 ((k - 1) + (0 : Int))).zero at h0'
  rw [castMod_zero, cast_dv_eq C 0 heq, castMod_trans] at h0'
  rw [tot_sub_add_cancel_apply C k x 0, castMod_trans] at h0'
  exact h0'

/-- Unpack the `Tot`-cycle hypothesis `totDiffFun C (k - 1) x (p + 1) = 0`:
`dh p (k + p) (x p) = dv (p + 1) (k + p) (signSmul p (x (p + 1)))`. -/
private theorem totCycle_succ {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (totMod C k).Carrier)
    (hx : ∀ p, totDiffFun C (k - 1) (by rw [Int.sub_add_cancel]; exact x) p =
      (C.obj p ((k - 1) + (p : Int))).zero)
    (p : Nat) :
    (C.dh p (k + (p : Int))).toFun (x p) =
      (C.dv (p + 1) (k + (p : Int))).toFun
        ((C.obj (p + 1) ((k + (p : Int)) + 1)).signSmul p
          (castMod (congrArg (C.obj (p + 1)) (by omega : k + ((p + 1 : Nat) : Int) = (k + (p : Int)) + 1))
            (x (p + 1)))) := by
  have hp := hx (p + 1)
  rw [totDiffFun_succ_at] at hp
  have heq : (k - 1) + ((p + 1 : Nat) : Int) = k + (p : Int) := by omega
  have hp' := congrArg (castMod (congrArg (C.obj (p + 1)) heq)) hp
  rw [castMod_zero, castMod_add, castMod_signSmul, castMod_trans] at hp'
  rw [cast_dv_eq C (p + 1) heq, castMod_trans] at hp'
  rw [tot_sub_add_cancel_apply C k x (p + 1), tot_sub_add_cancel_apply C k x p] at hp'
  rw [castMod_trans, cast_dh_eq C p (by omega : ((k - 1) + 1) + (p : Int) = k + (p : Int)),
      castMod_trans, castMod_rfl, signSmul_succ] at hp'
  have hneg : (C.obj (p + 1) (k + (p : Int))).add
      ((C.dh p (k + (p : Int))).toFun (x p))
      ((C.obj (p + 1) (k + (p : Int))).neg
        ((C.obj (p + 1) (k + (p : Int))).signSmul p
          ((C.dv (p + 1) (k + (p : Int))).toFun
            (castMod (congrArg (C.obj (p + 1)) (by omega : k + ((p + 1 : Nat) : Int) = (k + (p : Int)) + 1))
              (x (p + 1)))))) =
      (C.obj (p + 1) (k + (p : Int))).zero := by
    rw [(C.obj (p + 1) (k + (p : Int))).add_comm]
    exact hp'
  have heq_dv := mod_sub_eq_zero (C.obj (p + 1) (k + (p : Int))) hneg
  rw [heq_dv, ← linMap_signSmul (C.dv (p + 1) (k + (p : Int)))]

/-- Staircase recursion state at column `p`: a provisional element `y_p ∈ C^{p, (k+1)+p}`
such that `dh p (dv p y_p) = (-1)^p dh p (x p)`. -/
private structure StairState {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (totMod C k).Carrier) (p : Nat) where
  yp : (C.obj p ((k + 1) + (p : Int))).Carrier
  hinv : (C.dh p (k + (p : Int))).toFun
    ((C.dv p (k + (p : Int))).toFun
      (castMod (congrArg (C.obj p) (by omega : (k + 1) + (p : Int) = (k + (p : Int)) + 1)) yp)) =
    (C.obj (p + 1) (k + (p : Int))).signSmul p ((C.dh p (k + (p : Int))).toFun (x p))

/-- One staircase step `p → p + 1`: given `st : StairState C k x p`, produce a vertical
cycle `z_p` in column `p` and the next state `st' : StairState C k x (p + 1)` solving
equation `p + 1` for `y_p + z_p` and `y_{p+1}`. -/
private theorem stair_step_exists {R : CommRingData} (C : Bicomplex R)
    (hC : ∀ q : Int, HasExactHorizHomology C q)
    (k : Int) (x : (totMod C k).Carrier)
    (hx : ∀ p, totDiffFun C (k - 1) (by rw [Int.sub_add_cancel]; exact x) p =
      (C.obj p ((k - 1) + (p : Int))).zero)
    (p : Nat) (st : StairState C k x p) :
    ∃ (zp : (C.obj p ((k + 1) + (p : Int))).Carrier)
      (st' : StairState C k x (p + 1)),
      (C.dv p (k + (p : Int))).toFun
        (castMod (congrArg (C.obj p) (by omega : (k + 1) + (p : Int) = (k + (p : Int)) + 1)) zp) =
        (C.obj p (k + (p : Int))).zero ∧
      (C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).add
        ((C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).signSmul (p + 1)
          ((C.dv (p + 1) (k + ((p + 1 : Nat) : Int))).toFun
            (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + ((p + 1 : Nat) : Int) = (k + ((p + 1 : Nat) : Int)) + 1)) st'.yp)))
        (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + (p : Int) = k + ((p + 1 : Nat) : Int)))
          ((C.dh p ((k + 1) + (p : Int))).toFun ((C.obj p ((k + 1) + (p : Int))).add st.yp zp))) =
        x (p + 1) := by
  let q := k + ((p + 1 : Nat) : Int)
  let r : (C.obj (p + 1) q).Carrier :=
    (C.obj (p + 1) q).sub (x (p + 1))
      (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + (p : Int) = q))
        ((C.dh p ((k + 1) + (p : Int))).toFun st.yp))
  -- 1. Show `r` is a vertical cycle in `C.obj (p + 1) q`
  have hr_cyc : (chainPrevDiff (C.col (p + 1)) q).toFun r = (C.obj (p + 1) (q - 1)).zero := by
    dsimp only [chainPrevDiff, Bicomplex.col, r]
    rw [castMod_sub, linMap_sub]
    have heq : q - 1 = k + (p : Int) := by omega
    rw [← castMod_eq_iff (congrArg (C.obj (p + 1)) heq)]
    rw [castMod_zero, castMod_sub, cast_dv_eq C (p + 1) heq, cast_dv_eq C (p + 1) heq]
    rw [castMod_trans, castMod_trans, castMod_trans]
    -- First term: dv (p + 1) (k + p) (x (p + 1)) = signSmul p (dh p (k + p) (x p))
    have hterm1 : (C.dv (p + 1) (k + (p : Int))).toFun
        (castMod (congrArg (C.obj (p + 1)) (by omega : q = (k + (p : Int)) + 1)) (x (p + 1))) =
        (C.obj (p + 1) (k + (p : Int))).signSmul p ((C.dh p (k + (p : Int))).toFun (x p)) := by
      have hts := totCycle_succ C k x hx p
      rw [linMap_signSmul (C.dv (p + 1) (k + (p : Int)))] at hts
      have hts2 := congrArg ((C.obj (p + 1) (k + (p : Int))).signSmul p) hts
      rw [signSmul_invol] at hts2
      exact hts2.symm
    -- Second term: dv (p + 1) (k + p) (dh p (st.yp)) = dh p (dv p (st.yp)) = signSmul p (dh p (x p))
    have hterm2 : (C.dv (p + 1) (k + (p : Int))).toFun
        (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + (p : Int) = (k + (p : Int)) + 1))
          ((C.dh p ((k + 1) + (p : Int))).toFun st.yp)) =
        (C.obj (p + 1) (k + (p : Int))).signSmul p ((C.dh p (k + (p : Int))).toFun (x p)) := by
      rw [cast_dh_eq C p (by omega : (k + 1) + (p : Int) = (k + (p : Int)) + 1)]
      rw [C.comm p (k + (p : Int))]
      exact st.hinv
    rw [hterm1, hterm2, mod_sub_self]
  -- 2. Show `dh (p + 1) q r` is a vertical boundary in column `p + 2`
  have hr_bdry : ∃ w : (C.obj (p + 2) (q + 1)).Carrier,
      (C.dv (p + 2) q).toFun w = (C.dh (p + 1) q).toFun r := by
    refine ⟨(C.obj (p + 2) (q + 1)).signSmul (p + 1)
      (castMod (congrArg (C.obj (p + 2)) (by omega : k + ((p + 2 : Nat) : Int) = q + 1)) (x (p + 2))), ?_⟩
    dsimp only [r]
    rw [linMap_sub]
    have hdh0 : (C.dh (p + 1) q).toFun
        (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + (p : Int) = q))
          ((C.dh p ((k + 1) + (p : Int))).toFun st.yp)) = (C.obj (p + 2) q).zero := by
      rw [← cast_dh_eq C (p + 1) (by omega : (k + 1) + (p : Int) = q)]
      rw [C.dh_comp p ((k + 1) + (p : Int)), castMod_zero]
    rw [hdh0, mod_sub_zero]
    exact (totCycle_succ C k x hx (p + 1)).symm
  -- 3. Apply `HasExactHorizHomology C q` at column `p + 1`
  rcases (hC q).2 p r hr_cyc hr_bdry with ⟨u, b, hu_cyc, hsub⟩
  let zp : (C.obj p ((k + 1) + (p : Int))).Carrier :=
    castMod (congrArg (C.obj p) (by omega : q = (k + 1) + (p : Int))) u
  let ynext : (C.obj (p + 1) ((k + 1) + ((p + 1 : Nat) : Int))).Carrier :=
    (C.obj (p + 1) ((k + 1) + ((p + 1 : Nat) : Int))).signSmul (p + 1)
      (castMod (congrArg (C.obj (p + 1)) (by omega : q + 1 = (k + 1) + ((p + 1 : Nat) : Int))) b)
  -- Verify `zp` is a vertical cycle
  have hzp_cyc : (C.dv p (k + (p : Int))).toFun
      (castMod (congrArg (C.obj p) (by omega : (k + 1) + (p : Int) = (k + (p : Int)) + 1)) zp) =
      (C.obj p (k + (p : Int))).zero := by
    dsimp only [chainPrevDiff, Bicomplex.col] at hu_cyc
    have heq : q - 1 = k + (p : Int) := by omega
    have hu' := congrArg (castMod (congrArg (C.obj p) heq)) hu_cyc
    rw [castMod_zero, cast_dv_eq C p heq, castMod_trans] at hu'
    dsimp only [zp]
    rw [castMod_trans]
    exact hu'
  -- Verify equation `p + 1`
  have heq_p1 :
      (C.obj (p + 1) q).add
        ((C.obj (p + 1) q).signSmul (p + 1)
          ((C.dv (p + 1) q).toFun
            (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + ((p + 1 : Nat) : Int) = q + 1)) ynext)))
        (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + (p : Int) = q))
          ((C.dh p ((k + 1) + (p : Int))).toFun ((C.obj p ((k + 1) + (p : Int))).add st.yp zp))) =
      x (p + 1) := by
    dsimp only [ynext]
    rw [castMod_signSmul, castMod_trans, castMod_rfl, linMap_signSmul, signSmul_invol]
    rw [(C.dh p _).map_add, castMod_add]
    have hdh_zp : castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + (p : Int) = q))
        ((C.dh p ((k + 1) + (p : Int))).toFun zp) = (C.dh p q).toFun u := by
      dsimp only [zp]
      rw [cast_dh_eq C p (by omega : (k + 1) + (p : Int) = q), castMod_trans, castMod_rfl]
    rw [hdh_zp, ← hsub]
    dsimp only [r]
    let M := C.obj (p + 1) q
    let a := castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + (p : Int) = q))
      ((C.dh p ((k + 1) + (p : Int))).toFun st.yp)
    let c := (C.dh p q).toFun u
    change M.add (M.sub (M.sub (x (p + 1)) a) c) (M.add a c) = x (p + 1)
    calc M.add (M.sub (M.sub (x (p + 1)) a) c) (M.add a c)
        = M.add (M.sub (M.sub (x (p + 1)) a) c) (M.add c a) := by rw [M.add_comm a c]
      _ = M.add (M.add (M.sub (M.sub (x (p + 1)) a) c) c) a := (M.add_assoc _ _ _).symm
      _ = M.add (M.sub (x (p + 1)) a) a := by rw [mod_add_sub_cancel]
      _ = x (p + 1) := mod_add_sub_cancel M _ _
  -- Derive `StairState` invariant for `ynext`
  have hinv_next : (C.dh (p + 1) q).toFun
      ((C.dv (p + 1) q).toFun
        (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + ((p + 1 : Nat) : Int) = q + 1)) ynext)) =
      (C.obj (p + 2) q).signSmul (p + 1) ((C.dh (p + 1) q).toFun (x (p + 1))) := by
    have hdh_app := congrArg (C.dh (p + 1) q).toFun heq_p1
    rw [(C.dh (p + 1) q).map_add, linMap_signSmul (C.dh (p + 1) q)] at hdh_app
    have hdh_zero : (C.dh (p + 1) q).toFun
        (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + (p : Int) = q))
          ((C.dh p ((k + 1) + (p : Int))).toFun ((C.obj p ((k + 1) + (p : Int))).add st.yp zp))) =
        (C.obj (p + 2) q).zero := by
      rw [← cast_dh_eq C (p + 1) (by omega : (k + 1) + (p : Int) = q)]
      rw [C.dh_comp p ((k + 1) + (p : Int)), castMod_zero]
    rw [hdh_zero, (C.obj (p + 2) q).add_zero] at hdh_app
    have hsign := congrArg ((C.obj (p + 2) q).signSmul (p + 1)) hdh_app
    rw [signSmul_invol] at hsign
    exact hsign
  exact ⟨zp, ⟨ynext, hinv_next⟩, hzp_cyc, heq_p1⟩

private noncomputable def stairSeq {R : CommRingData} (C : Bicomplex R)
    (hC : ∀ q : Int, HasExactHorizHomology C q)
    (k : Int) (x : (totMod C k).Carrier)
    (hx : ∀ p, totDiffFun C (k - 1) (by rw [Int.sub_add_cancel]; exact x) p =
      (C.obj p ((k - 1) + (p : Int))).zero)
    (st0 : StairState C k x 0) : (p : Nat) → StairState C k x p
  | 0 => st0
  | p + 1 =>
    let prev := stairSeq C hC k x hx st0 p
    let h := stair_step_exists C hC k x hx p prev
    Classical.choose (Classical.choose_spec h)

private theorem part3a_tot_acyclic {R : CommRingData} (C : Bicomplex R)
    (hC : ∀ q : Int, HasExactHorizHomology C q) (k : Int) :
    TotHasZeroHomology C k := by
  intro x hx
  -- Base step `p = 0`: `x 0` is a vertical cycle with `dh 0 (x 0)` a vertical boundary
  have hx0_cyc : (chainPrevDiff (C.col 0) (k + (0 : Int))).toFun (x 0) =
      (C.obj 0 ((k + (0 : Int)) - 1)).zero := totCycle_zero C k x hx
  have hx0_bdry : ∃ w : (C.obj 1 ((k + (0 : Int)) + 1)).Carrier,
      (C.dv 1 (k + (0 : Int))).toFun w = (C.dh 0 (k + (0 : Int))).toFun (x 0) :=
    ⟨(C.obj 1 ((k + (0 : Int)) + 1)).signSmul 0
      (castMod (congrArg (C.obj 1) (by omega : k + ((0 + 1 : Nat) : Int) = (k + (0 : Int)) + 1)) (x 1)),
     (totCycle_succ C k x hx 0).symm⟩
  rcases (hC (k + (0 : Int))).1 (x 0) hx0_cyc hx0_bdry with ⟨b0, hb0⟩
  let y0 : (C.obj 0 ((k + 1) + (0 : Int))).Carrier :=
    castMod (congrArg (C.obj 0) (by omega : (k + (0 : Int)) + 1 = (k + 1) + (0 : Int))) b0
  have hy0_eq : (C.dv 0 (k + (0 : Int))).toFun
      (castMod (congrArg (C.obj 0) (by omega : (k + 1) + (0 : Int) = (k + (0 : Int)) + 1)) y0) = x 0 := by
    dsimp only [y0]
    rw [castMod_trans, castMod_rfl]
    exact hb0
  let st0 : StairState C k x 0 :=
    { yp := y0
      hinv := by
        change (C.dh 0 (k + (0 : Int))).toFun ((C.dv 0 (k + (0 : Int))).toFun (castMod _ y0)) =
          (C.obj 1 (k + (0 : Int))).signSmul 0 ((C.dh 0 (k + (0 : Int))).toFun (x 0))
        rw [hy0_eq, signSmul_zero] }
  let seq := stairSeq C hC k x hx st0
  let zseq : (p : Nat) → (C.obj p ((k + 1) + (p : Int))).Carrier := fun p =>
    Classical.choose (stair_step_exists C hC k x hx p (seq p))
  let yfinal : (totMod C (k + 1)).Carrier := fun p =>
    (C.obj p ((k + 1) + (p : Int))).add (seq p).yp (zseq p)
  refine ⟨yfinal, fun p => ?_⟩
  cases p with
  | zero =>
    rw [totDiffFun_zero_at]
    change (C.dv 0 (k + (0 : Int))).toFun
      (castMod _ ((C.obj 0 ((k + 1) + (0 : Int))).add (seq 0).yp (zseq 0))) = x 0
    rw [castMod_add, (C.dv 0 (k + (0 : Int))).map_add]
    have hz0 : (C.dv 0 (k + (0 : Int))).toFun
        (castMod (congrArg (C.obj 0) (by omega : (k + 1) + (0 : Int) = (k + (0 : Int)) + 1)) (zseq 0)) =
        (C.obj 0 (k + (0 : Int))).zero :=
      (Classical.choose_spec (Classical.choose_spec (stair_step_exists C hC k x hx 0 (seq 0)))).1
    rw [hz0, (C.obj 0 (k + (0 : Int))).add_zero]
    exact hy0_eq
  | succ p' =>
    rw [totDiffFun_succ_at]
    rw [castMod_add, (C.dv (p' + 1) _).map_add]
    have hznext : (C.dv (p' + 1) (k + ((p' + 1 : Nat) : Int))).toFun
        (castMod (congrArg (C.obj (p' + 1)) (by omega : (k + 1) + ((p' + 1 : Nat) : Int) = (k + ((p' + 1 : Nat) : Int)) + 1))
          (zseq (p' + 1))) =
        (C.obj (p' + 1) (k + ((p' + 1 : Nat) : Int))).zero :=
      (Classical.choose_spec (Classical.choose_spec (stair_step_exists C hC k x hx (p' + 1) (seq (p' + 1))))).1
    rw [hznext, (C.obj (p' + 1) (k + ((p' + 1 : Nat) : Int))).add_zero]
    exact (Classical.choose_spec (Classical.choose_spec (stair_step_exists C hC k x hx p' (seq p')))).2

/-- Shift an augmented bicomplex `A_• → C^{•,•}` into a bicomplex with column `0 = A_•`
and column `p + 1 = C^{p, •}`. -/
private def shiftAugBicomplex {R : CommRingData} (X : AugBicomplex R) : Bicomplex R where
  obj := fun p q => match p with
    | 0 => X.aug.obj q
    | p' + 1 => X.bi.obj p' q
  dv := fun p q => match p with
    | 0 => X.aug.d q
    | p' + 1 => X.bi.dv p' q
  dh := fun p q => match p with
    | 0 => X.eta.f q
    | p' + 1 => X.bi.dh p' q
  dv_comp := fun p q x => match p with
    | 0 => X.aug.d_comp q x
    | p' + 1 => X.bi.dv_comp p' q x
  dh_comp := fun p q x => match p with
    | 0 => X.eta_dh q x
    | p' + 1 => X.bi.dh_comp p' q x
  comm := fun p q x => match p with
    | 0 => X.eta.comm q x
    | p' + 1 => X.bi.comm p' q x

private theorem shift_totDiff_zero {R : CommRingData} (X : AugBicomplex R) (k : Int)
    (w : (p : Nat) → ((shiftAugBicomplex X).obj p ((k + 1) + (p : Int))).Carrier) :
    totDiffFun (shiftAugBicomplex X) k w 0 =
      (X.aug.d (k + (0 : Int))).toFun
        (castMod (congrArg X.aug.obj (by omega : (k + 1) + (0 : Int) = (k + (0 : Int)) + 1)) (w 0)) :=
  totDiffFun_zero_at (shiftAugBicomplex X) k w

private theorem shift_totDiff_one {R : CommRingData} (X : AugBicomplex R) (k : Int)
    (w : (p : Nat) → ((shiftAugBicomplex X).obj p ((k + 1) + (p : Int))).Carrier) :
    totDiffFun (shiftAugBicomplex X) k w 1 =
      (X.bi.obj 0 (k + ((0 + 1 : Nat) : Int))).add
        ((X.bi.obj 0 (k + ((0 + 1 : Nat) : Int))).signSmul 1
          ((X.bi.dv 0 (k + ((0 + 1 : Nat) : Int))).toFun
            (castMod (congrArg (X.bi.obj 0) (by omega : (k + 1) + ((0 + 1 : Nat) : Int) = (k + ((0 + 1 : Nat) : Int)) + 1)) (w 1))))
        (castMod (congrArg (X.bi.obj 0) (by omega : (k + 1) + (0 : Int) = k + ((0 + 1 : Nat) : Int)))
          ((X.eta.f ((k + 1) + (0 : Int))).toFun (w 0))) :=
  totDiffFun_succ_at (shiftAugBicomplex X) k w 0

private theorem shift_totDiff_succ2 {R : CommRingData} (X : AugBicomplex R) (k : Int)
    (w : (p : Nat) → ((shiftAugBicomplex X).obj p ((k + 1) + (p : Int))).Carrier) (q' : Nat) :
    totDiffFun (shiftAugBicomplex X) k w (q' + 2) =
      (X.bi.obj (q' + 1) (k + ((q' + 2 : Nat) : Int))).add
        ((X.bi.obj (q' + 1) (k + ((q' + 2 : Nat) : Int))).signSmul (q' + 2)
          ((X.bi.dv (q' + 1) (k + ((q' + 2 : Nat) : Int))).toFun
            (castMod (congrArg (X.bi.obj (q' + 1)) (by omega : (k + 1) + ((q' + 2 : Nat) : Int) = (k + ((q' + 2 : Nat) : Int)) + 1)) (w (q' + 2)))))
        (castMod (congrArg (X.bi.obj (q' + 1)) (by omega : (k + 1) + ((q' + 1 : Nat) : Int) = k + ((q' + 2 : Nat) : Int)))
          ((X.bi.dh q' ((k + 1) + ((q' + 1 : Nat) : Int))).toFun (w (q' + 1)))) :=
  totDiffFun_succ_at (shiftAugBicomplex X) k w (q' + 1)

private theorem shift_cancel_zero {R : CommRingData} (X : AugBicomplex R) (k : Int)
    (u : (totMod (shiftAugBicomplex X) k).Carrier) :
    ((by rw [Int.sub_add_cancel]; exact u : (q : Nat) → ((shiftAugBicomplex X).obj q (((k - 1) + 1) + (q : Int))).Carrier) 0) =
      castMod (congrArg X.aug.obj (by omega : k + (0 : Int) = ((k - 1) + 1) + (0 : Int))) (u 0) :=
  tot_sub_add_cancel_apply_zero (shiftAugBicomplex X) k u

private theorem shift_cancel_succ {R : CommRingData} (X : AugBicomplex R) (k : Int)
    (u : (totMod (shiftAugBicomplex X) k).Carrier) (p : Nat) :
    ((by rw [Int.sub_add_cancel]; exact u : (q : Nat) → ((shiftAugBicomplex X).obj q (((k - 1) + 1) + (q : Int))).Carrier) (p + 1)) =
      castMod (congrArg (X.bi.obj p) (by omega : k + ((p + 1 : Nat) : Int) = ((k - 1) + 1) + ((p + 1 : Nat) : Int))) (u (p + 1)) :=
  tot_sub_add_cancel_apply (shiftAugBicomplex X) k u (p + 1)

private theorem cast_chain_d_eq {R : CommRingData} (C : ChainComplex R) {q₁ q₂ : Int}
    (hq : q₁ = q₂) (x : (C.obj (q₁ + 1)).Carrier) :
    castMod (congrArg C.obj hq) ((C.d q₁).toFun x) =
      (C.d q₂).toFun (castMod (congrArg C.obj (congrArg (· + 1) hq)) x) := by
  cases hq; rfl

private theorem shiftAugBicomplex_exact {R : CommRingData} (X : AugBicomplex R) (q : Int)
    (hX : HasExactAugHorizHomology X q) :
    HasExactHorizHomology (shiftAugBicomplex X) q := by
  refine ⟨hX.1, fun p => ?_⟩
  cases p with
  | zero => exact hX.2.1
  | succ p' => exact hX.2.2 p'

private theorem part3b_aug_tot_qiso {R : CommRingData} (X : AugBicomplex R)
    (hX : ∀ q : Int, HasExactAugHorizHomology X q) (k : Int) :
    AugTotQuasiIsoAt X k := by
  have hS : ∀ k' : Int, TotHasZeroHomology (shiftAugBicomplex X) k' :=
    part3a_tot_acyclic (shiftAugBicomplex X) (fun q => shiftAugBicomplex_exact X q (hX q))
  refine ⟨?_, ?_⟩
  · -- Clause 1 (Injectivity)
    intro a ha_cyc ⟨y, hy0, hysucc⟩
    change (p : Nat) → (X.bi.obj p ((k + 1) + (p : Int))).Carrier at y
    let u : (totMod (shiftAugBicomplex X) k).Carrier := fun p =>
      match p with
      | 0 => castMod (congrArg X.aug.obj (by omega : k = k + (0 : Int))) a
      | p' + 1 =>
        (X.bi.obj p' (k + ((p' + 1 : Nat) : Int))).signSmul p'
          (castMod (congrArg (X.bi.obj p') (by omega : (k + 1) + (p' : Int) = k + ((p' + 1 : Nat) : Int))) (y p'))
    have hu_cyc : ∀ p, totDiffFun (shiftAugBicomplex X) (k - 1) (by rw [Int.sub_add_cancel]; exact u) p =
        ((shiftAugBicomplex X).obj p ((k - 1) + (p : Int))).zero := by
      intro p
      cases p with
      | zero =>
        rw [shift_totDiff_zero, shift_cancel_zero]
        change (X.aug.d ((k - 1) + (0 : Int))).toFun (castMod _ (castMod _ (castMod _ a))) =
          (X.aug.obj ((k - 1) + (0 : Int))).zero
        rw [castMod_trans, castMod_trans]
        have heq : (k - 1) + (0 : Int) = k - 1 := by omega
        rw [← castMod_eq_iff (congrArg X.aug.obj heq)]
        rw [castMod_zero, cast_chain_d_eq X.aug heq, castMod_trans]
        exact ha_cyc
      | succ p' =>
        cases p' with
        | zero =>
          rw [shift_totDiff_one, shift_cancel_succ, shift_cancel_zero]
          dsimp only [u, shiftAugBicomplex]
          rw [signSmul_zero, castMod_trans, castMod_trans]
          have heq : (k - 1) + ((0 + 1 : Nat) : Int) = k + (0 : Int) := by omega
          change _ = (X.bi.obj 0 ((k - 1) + ((0 + 1 : Nat) : Int))).zero
          rw [← castMod_eq_iff (congrArg (X.bi.obj 0) heq)]
          rw [castMod_zero, castMod_add, castMod_signSmul, castMod_trans]
          rw [cast_dv_eq X.bi 0 heq, castMod_trans]
          have h1 : (X.bi.dv 0 (k + (0 : Int))).toFun
              (castMod (congrArg (X.bi.obj 0) (by omega : (k + 1) + (0 : Int) = (k + (0 : Int)) + 1)) (y 0)) =
              castMod (congrArg (X.bi.obj 0) (Int.add_zero k).symm) ((X.eta.f k).toFun a) := by
            rw [← totDiffFun_zero_at]
            exact hy0
          rw [h1, signSmul_one]
          dsimp only [Bicomplex.col]
          rw [castMod_trans]
          have h2 : castMod (congrArg (X.bi.obj 0) (by omega : ((k - 1) + 1) + (0 : Int) = k + (0 : Int)))
              ((X.eta.f (((k - 1) + 1) + (0 : Int))).toFun
                (castMod (congrArg X.aug.obj (by omega : k = ((k - 1) + 1) + (0 : Int))) a)) =
              castMod (congrArg (X.bi.obj 0) (Int.add_zero k).symm) ((X.eta.f k).toFun a) := by
            have hgen : ∀ {q₁ q₂ q₃ : Int} (hq1 : q₁ = q₂) (hq2 : q₂ = q₃) (hq3 : q₁ = q₃)
                (z : (X.aug.obj q₁).Carrier),
                castMod (congrArg (X.bi.obj 0) hq2)
                  ((X.eta.f q₂).toFun (castMod (congrArg X.aug.obj hq1) z)) =
                castMod (congrArg (X.bi.obj 0) hq3) ((X.eta.f q₁).toFun z) := by
              intro q₁ q₂ q₃ hq1 hq2 hq3 z; cases hq1; cases hq2; rfl
            exact hgen (by omega : k = ((k - 1) + 1) + (0 : Int)) (by omega : ((k - 1) + 1) + (0 : Int) = k + (0 : Int)) (Int.add_zero k).symm a
          rw [h2]
          exact mod_neg_add (X.bi.obj 0 (k + (0 : Int))) _
        | succ q' =>
          rw [shift_totDiff_succ2, shift_cancel_succ, shift_cancel_succ]
          dsimp only [u]
          rw [castMod_signSmul, castMod_trans, castMod_signSmul, castMod_trans]
          have heq : (k - 1) + ((q' + 2 : Nat) : Int) = k + ((q' + 1 : Nat) : Int) := by omega
          change _ = (X.bi.obj (q' + 1) ((k - 1) + ((q' + 2 : Nat) : Int))).zero
          rw [← castMod_eq_iff (congrArg (X.bi.obj (q' + 1)) heq)]
          rw [castMod_zero, castMod_add, castMod_signSmul, castMod_trans]
          rw [castMod_signSmul, castMod_trans, linMap_signSmul, castMod_signSmul]
          rw [cast_dv_eq X.bi (q' + 1) heq, castMod_trans]
          rw [linMap_signSmul, castMod_signSmul, signSmul_add_two]
          rw [cast_dh_eq X.bi q' (by omega : ((k - 1) + 1) + ((q' + 1 : Nat) : Int) = k + ((q' + 1 : Nat) : Int))]
          rw [castMod_trans]
          rw [← cast_dh_eq X.bi q' (by omega : (k + 1) + (q' : Int) = k + ((q' + 1 : Nat) : Int))]
          rw [← signSmul_add]
          have hs := hysucc q'
          rw [totDiffFun_succ_at] at hs
          rw [hs, signSmul_zero_el]
    rcases hS k u hu_cyc with ⟨w, hw⟩
    change (p : Nat) → ((shiftAugBicomplex X).obj p ((k + 1) + (p : Int))).Carrier at w
    have hw0 := hw 0
    rw [shift_totDiff_zero X k w] at hw0
    dsimp only [u, shiftAugBicomplex] at hw0
    let w0 : (X.aug.obj ((k + 1) + (0 : Int))).Carrier := w 0
    have hw0_clean : (X.aug.d (k + (0 : Int))).toFun
        (castMod (congrArg X.aug.obj (by omega : (k + 1) + (0 : Int) = (k + (0 : Int)) + 1)) w0) =
        castMod (congrArg X.aug.obj (by omega : k = k + (0 : Int))) a := hw0
    have heq : k + (0 : Int) = k := Int.add_zero k
    have hw0' := congrArg (castMod (congrArg X.aug.obj heq)) hw0_clean
    rw [cast_chain_d_eq X.aug heq] at hw0'
    have hrhs : castMod (congrArg X.aug.obj heq) (castMod (congrArg X.aug.obj (by omega : k = k + (0 : Int))) a) = a := by
      rw [castMod_trans, castMod_rfl]
    rw [hrhs] at hw0'
    exact ⟨_, hw0'⟩
  · -- Clause 2 (Surjectivity)
    intro x hx
    let u : (totMod (shiftAugBicomplex X) (k - 1)).Carrier := fun p =>
      match p with
      | 0 => (X.aug.obj ((k - 1) + (0 : Int))).zero
      | p' + 1 =>
        (X.bi.obj p' ((k - 1) + ((p' + 1 : Nat) : Int))).signSmul p'
          (castMod (congrArg (X.bi.obj p') (by omega : k + (p' : Int) = (k - 1) + ((p' + 1 : Nat) : Int))) (x p'))
    have hu_cyc : ∀ p, totDiffFun (shiftAugBicomplex X) ((k - 1) - 1) (by rw [Int.sub_add_cancel]; exact u) p =
        ((shiftAugBicomplex X).obj p (((k - 1) - 1) + (p : Int))).zero := by
      intro p
      cases p with
      | zero =>
        rw [shift_totDiff_zero, shift_cancel_zero]
        change (X.aug.d (((k - 1) - 1) + (0 : Int))).toFun (castMod _ (castMod _ (X.aug.obj ((k - 1) + (0 : Int))).zero)) =
          (X.aug.obj (((k - 1) - 1) + (0 : Int))).zero
        rw [castMod_trans, castMod_zero]
        exact linMap_zero _
      | succ p' =>
        cases p' with
        | zero =>
          rw [shift_totDiff_one, shift_cancel_succ, shift_cancel_zero]
          dsimp only [u]
          rw [signSmul_zero, castMod_trans, castMod_zero, linMap_zero]
          dsimp only [Bicomplex.col]
          rw [castMod_zero, (X.bi.obj 0 (((k - 1) - 1) + ((0 + 1 : Nat) : Int))).add_zero]
          have heq : ((k - 1) - 1) + ((0 + 1 : Nat) : Int) = (k - 1) + (0 : Int) := by omega
          change _ = (X.bi.obj 0 (((k - 1) - 1) + ((0 + 1 : Nat) : Int))).zero
          rw [← castMod_eq_iff (congrArg (X.bi.obj 0) heq)]
          rw [castMod_zero, castMod_signSmul, cast_dv_eq X.bi 0 heq, castMod_trans, castMod_trans]
          have hx0 := hx 0
          rw [totDiffFun_zero_at, tot_sub_add_cancel_apply_zero X.bi k x, castMod_trans] at hx0
          rw [hx0]
          change (X.bi.obj 0 ((k - 1) + (0 : Int))).signSmul 1 (X.bi.obj 0 ((k - 1) + (0 : Int))).zero =
            (X.bi.obj 0 ((k - 1) + (0 : Int))).zero
          exact signSmul_zero_el _ _
        | succ q' =>
          rw [shift_totDiff_succ2, shift_cancel_succ, shift_cancel_succ]
          dsimp only [u]
          rw [castMod_signSmul, castMod_trans, castMod_signSmul, castMod_trans]
          have heq : ((k - 1) - 1) + ((q' + 2 : Nat) : Int) = (k - 1) + ((q' + 1 : Nat) : Int) := by omega
          change _ = (X.bi.obj (q' + 1) (((k - 1) - 1) + ((q' + 2 : Nat) : Int))).zero
          rw [← castMod_eq_iff (congrArg (X.bi.obj (q' + 1)) heq)]
          rw [castMod_zero, castMod_add, castMod_signSmul, castMod_trans]
          rw [castMod_signSmul, castMod_trans, linMap_signSmul, castMod_signSmul]
          rw [cast_dv_eq X.bi (q' + 1) heq, castMod_trans]
          rw [linMap_signSmul, castMod_signSmul, signSmul_add_two]
          rw [cast_dh_eq X.bi q' (by omega : (((k - 1) - 1) + 1) + ((q' + 1 : Nat) : Int) = (k - 1) + ((q' + 1 : Nat) : Int))]
          rw [castMod_trans]
          have hx1 := hx (q' + 1)
          rw [totDiffFun_succ_at, tot_sub_add_cancel_apply X.bi k x (q' + 1), tot_sub_add_cancel_apply X.bi k x q'] at hx1
          rw [castMod_trans, cast_dh_eq X.bi q' (by omega : ((k - 1) + 1) + (q' : Int) = (k - 1) + ((q' + 1 : Nat) : Int)), castMod_trans] at hx1
          rw [← signSmul_add, hx1, signSmul_zero_el]
    rcases hS (k - 1) u hu_cyc with ⟨w, hw⟩
    change (p : Nat) → ((shiftAugBicomplex X).obj p (((k - 1) + 1) + (p : Int))).Carrier at w
    let a : (X.aug.obj k).Carrier :=
      castMod (congrArg X.aug.obj (by omega : ((k - 1) + 1) + (0 : Int) = k)) (w 0)
    let y : (totMod X.bi (k + 1)).Carrier := fun p =>
      (X.bi.obj p ((k + 1) + (p : Int))).signSmul p
        (castMod (congrArg (X.bi.obj p) (by omega : ((k - 1) + 1) + ((p + 1 : Nat) : Int) = (k + 1) + (p : Int)))
          (w (p + 1)))
    refine ⟨a, y, ?_, ?_, ?_⟩
    · -- `chainPrevDiff X.aug k a = 0`
      have hw0 := hw 0
      rw [shift_totDiff_zero X (k - 1) w] at hw0
      dsimp only [u] at hw0
      dsimp only [chainPrevDiff, a]
      have heq : (k - 1) + (0 : Int) = k - 1 := by omega
      have hw0' := congrArg (castMod (congrArg X.aug.obj heq)) hw0
      rw [castMod_zero, cast_chain_d_eq X.aug heq] at hw0'
      have harg : castMod (congrArg X.aug.obj (Int.sub_add_cancel k 1).symm)
          (castMod (congrArg X.aug.obj (by omega : ((k - 1) + 1) + (0 : Int) = k)) (w 0)) =
          castMod (congrArg X.aug.obj (congrArg (· + 1) heq))
            (castMod (congrArg X.aug.obj (by omega : ((k - 1) + 1) + (0 : Int) = ((k - 1) + (0 : Int)) + 1)) (w 0)) := by
        have hgen : ∀ {q₁ q₂ q₃ q₄ : Int} (h1 : q₁ = q₂) (h2 : q₂ = q₄) (h3 : q₁ = q₃) (h4 : q₃ = q₄)
            (z : (X.aug.obj q₁).Carrier),
            castMod (congrArg X.aug.obj h2) (castMod (congrArg X.aug.obj h1) z) =
              castMod (congrArg X.aug.obj h4) (castMod (congrArg X.aug.obj h3) z) := by
          intro q₁ q₂ q₃ q₄ h1 h2 h3 h4 z
          cases h1; cases h2; cases h3; cases h4; rfl
        let w0 : (X.aug.obj (((k - 1) + 1) + (0 : Int))).Carrier := w 0
        exact hgen (by omega : ((k - 1) + 1) + (0 : Int) = k) (Int.sub_add_cancel k 1).symm
          (by omega : ((k - 1) + 1) + (0 : Int) = ((k - 1) + (0 : Int)) + 1) (congrArg (· + 1) heq) w0
      rw [harg]
      exact hw0'
    · -- `eta(a) - x 0 = totDiffFun X.bi k y 0`
      have hw1 := hw 1
      rw [shift_totDiff_one X (k - 1) w] at hw1
      dsimp only [u, shiftAugBicomplex] at hw1
      let w0 : (X.aug.obj (((k - 1) + 1) + (0 : Int))).Carrier := w 0
      let w1 : (X.bi.obj 0 (((k - 1) + 1) + ((0 + 1 : Nat) : Int))).Carrier := w 1
      let e0 : (X.bi.obj 0 (((k - 1) + 1) + (0 : Int))).Carrier := (X.eta.f (((k - 1) + 1) + (0 : Int))).toFun w0
      have hw1_clean :
          (X.bi.obj 0 ((k - 1) + ((0 + 1 : Nat) : Int))).add
            ((X.bi.obj 0 ((k - 1) + ((0 + 1 : Nat) : Int))).signSmul 1
              ((X.bi.dv 0 ((k - 1) + ((0 + 1 : Nat) : Int))).toFun
                (castMod (congrArg (X.bi.obj 0) (by omega : ((k - 1) + 1) + ((0 + 1 : Nat) : Int) = ((k - 1) + ((0 + 1 : Nat) : Int)) + 1)) w1)))
            (castMod (congrArg (X.bi.obj 0) (by omega : ((k - 1) + 1) + (0 : Int) = (k - 1) + ((0 + 1 : Nat) : Int))) e0) =
            (X.bi.obj 0 ((k - 1) + ((0 + 1 : Nat) : Int))).signSmul 0
              (castMod (congrArg (X.bi.obj 0) (by omega : k + (0 : Int) = (k - 1) + ((0 + 1 : Nat) : Int))) (x 0)) := hw1
      have heq : (k - 1) + ((0 + 1 : Nat) : Int) = k + (0 : Int) := by omega
      have hw1' := congrArg (castMod (congrArg (X.bi.obj 0) heq)) hw1_clean
      rw [castMod_add, castMod_signSmul, castMod_signSmul, castMod_trans, castMod_trans, signSmul_zero] at hw1'
      rw [cast_dv_eq X.bi 0 heq, castMod_trans, signSmul_one, castMod_rfl] at hw1'
      have h_eta : castMod (congrArg (X.bi.obj 0) (by omega : ((k - 1) + 1) + (0 : Int) = k + (0 : Int))) e0 =
          castMod (congrArg (X.bi.obj 0) (Int.add_zero k).symm) ((X.eta.f k).toFun a) := by
        have hgen : ∀ {q₁ q₂ q₃ : Int} (hq1 : q₁ = q₂) (hq2 : q₂ = q₃) (hq3 : q₁ = q₃)
            (z : (X.aug.obj q₁).Carrier),
            castMod (congrArg (X.bi.obj 0) hq3) ((X.eta.f q₁).toFun z) =
              castMod (congrArg (X.bi.obj 0) hq2)
                ((X.eta.f q₂).toFun (castMod (congrArg X.aug.obj hq1) z)) := by
          intro q₁ q₂ q₃ hq1 hq2 hq3 z; cases hq1; cases hq2; rfl
        exact hgen (by omega : ((k - 1) + 1) + (0 : Int) = k) (Int.add_zero k).symm
          (by omega : ((k - 1) + 1) + (0 : Int) = k + (0 : Int)) w0
      have h_tot0 : (X.bi.dv 0 (k + (0 : Int))).toFun
          (castMod (congrArg (X.bi.obj 0) (by omega : ((k - 1) + 1) + ((0 + 1 : Nat) : Int) = (k + (0 : Int)) + 1)) w1) =
          totDiffFun X.bi k y 0 := by
        rw [totDiffFun_zero_at]
        change (X.bi.dv 0 (k + (0 : Int))).toFun
            (castMod (congrArg (X.bi.obj 0) (by omega : ((k - 1) + 1) + ((0 + 1 : Nat) : Int) = (k + (0 : Int)) + 1)) w1) =
          (X.bi.dv 0 (k + (0 : Int))).toFun
            (castMod (congrArg (X.bi.obj 0) (by omega : (k + 1) + (0 : Int) = (k + (0 : Int)) + 1))
              ((X.bi.obj 0 ((k + 1) + (0 : Int))).signSmul 0
                (castMod (congrArg (X.bi.obj 0) (by omega : ((k - 1) + 1) + ((0 + 1 : Nat) : Int) = (k + 1) + (0 : Int))) w1)))
        rw [signSmul_zero, castMod_trans]
      rw [h_eta, h_tot0] at hw1'
      let M := X.bi.obj 0 (k + (0 : Int))
      let ea := castMod (congrArg (X.bi.obj 0) (Int.add_zero k).symm) ((X.eta.f k).toFun a)
      let t0 := totDiffFun X.bi k y 0
      change M.sub ea (x 0) = t0
      have hw1'' : M.add (M.neg t0) ea = x 0 := hw1'
      rw [← hw1'']
      dsimp only [ModData.sub]
      rw [mod_neg_add_distrib, mod_neg_neg, M.add_comm t0 (M.neg ea), ← M.add_assoc, M.add_neg, M.zero_add]
    · -- `- x (p + 1) = totDiffFun X.bi k y (p + 1)`
      intro p
      have hwp := hw (p + 2)
      rw [shift_totDiff_succ2 X (k - 1) w p] at hwp
      dsimp only [u, shiftAugBicomplex] at hwp
      let wp1 : (X.bi.obj p (((k - 1) + 1) + ((p + 1 : Nat) : Int))).Carrier := w (p + 1)
      let wp2 : (X.bi.obj (p + 1) (((k - 1) + 1) + ((p + 2 : Nat) : Int))).Carrier := w (p + 2)
      have hwp_clean :
          (X.bi.obj (p + 1) ((k - 1) + ((p + 2 : Nat) : Int))).add
            ((X.bi.obj (p + 1) ((k - 1) + ((p + 2 : Nat) : Int))).signSmul (p + 2)
              ((X.bi.dv (p + 1) ((k - 1) + ((p + 2 : Nat) : Int))).toFun
                (castMod (congrArg (X.bi.obj (p + 1)) (by omega : ((k - 1) + 1) + ((p + 2 : Nat) : Int) = ((k - 1) + ((p + 2 : Nat) : Int)) + 1)) wp2)))
            (castMod (congrArg (X.bi.obj (p + 1)) (by omega : ((k - 1) + 1) + ((p + 1 : Nat) : Int) = (k - 1) + ((p + 2 : Nat) : Int)))
              ((X.bi.dh p (((k - 1) + 1) + ((p + 1 : Nat) : Int))).toFun wp1)) =
            (X.bi.obj (p + 1) ((k - 1) + ((p + 2 : Nat) : Int))).signSmul (p + 1)
              (castMod (congrArg (X.bi.obj (p + 1)) (by omega : k + ((p + 1 : Nat) : Int) = (k - 1) + ((p + 2 : Nat) : Int))) (x (p + 1))) := hwp
      have heq : (k - 1) + ((p + 2 : Nat) : Int) = k + ((p + 1 : Nat) : Int) := by omega
      have hwp' := congrArg (castMod (congrArg (X.bi.obj (p + 1)) heq)) hwp_clean
      rw [castMod_add, castMod_signSmul, castMod_signSmul, castMod_trans, castMod_trans, castMod_rfl] at hwp'
      rw [cast_dv_eq X.bi (p + 1) heq, castMod_trans] at hwp'
      have hwp'' := congrArg ((X.bi.obj (p + 1) (k + ((p + 1 : Nat) : Int))).signSmul p) hwp'
      rw [signSmul_add, signSmul_comm, signSmul_comm] at hwp''
      have hpar1 : (X.bi.obj (p + 1) (k + ((p + 1 : Nat) : Int))).signSmul (p + (p + 2))
          ((X.bi.dv (p + 1) (k + ((p + 1 : Nat) : Int))).toFun
            (castMod (congrArg (X.bi.obj (p + 1)) (by omega : ((k - 1) + 1) + ((p + 2 : Nat) : Int) = (k + ((p + 1 : Nat) : Int)) + 1)) wp2)) =
          (X.bi.obj (p + 1) (k + ((p + 1 : Nat) : Int))).signSmul (p + 1)
            ((X.bi.dv (p + 1) (k + ((p + 1 : Nat) : Int))).toFun
              (castMod (congrArg (X.bi.obj (p + 1)) (by omega : (k + 1) + ((p + 1 : Nat) : Int) = (k + ((p + 1 : Nat) : Int)) + 1)) (y (p + 1)))) := by
        have hyp1 : y (p + 1) = (X.bi.obj (p + 1) ((k + 1) + ((p + 1 : Nat) : Int))).signSmul (p + 1)
            (castMod (congrArg (X.bi.obj (p + 1)) (by omega : ((k - 1) + 1) + ((p + 2 : Nat) : Int) = (k + 1) + ((p + 1 : Nat) : Int))) wp2) := rfl
        rw [hyp1, castMod_signSmul, castMod_trans, linMap_signSmul, signSmul_invol]
        have heven : (p + (p + 2)) % 2 = 0 := by omega
        dsimp only [ModData.signSmul]
        rw [if_pos heven]
      have hpar2 : (X.bi.obj (p + 1) (k + ((p + 1 : Nat) : Int))).signSmul (p + (p + 1)) (x (p + 1)) =
          (X.bi.obj (p + 1) (k + ((p + 1 : Nat) : Int))).neg (x (p + 1)) := by
        have hodd : ¬ ((p + (p + 1)) % 2 = 0) := by omega
        dsimp only [ModData.signSmul]
        rw [if_neg hodd]
      have hdh_y : (X.bi.obj (p + 1) (k + ((p + 1 : Nat) : Int))).signSmul p
          (castMod (congrArg (X.bi.obj (p + 1)) (by omega : ((k - 1) + 1) + ((p + 1 : Nat) : Int) = k + ((p + 1 : Nat) : Int)))
            ((X.bi.dh p (((k - 1) + 1) + ((p + 1 : Nat) : Int))).toFun wp1)) =
          castMod (congrArg (X.bi.obj (p + 1)) (by omega : (k + 1) + (p : Int) = k + ((p + 1 : Nat) : Int)))
            ((X.bi.dh p ((k + 1) + (p : Int))).toFun (y p)) := by
        have hyp : y p = (X.bi.obj p ((k + 1) + (p : Int))).signSmul p
            (castMod (congrArg (X.bi.obj p) (by omega : ((k - 1) + 1) + ((p + 1 : Nat) : Int) = (k + 1) + (p : Int))) wp1) := rfl
        rw [hyp, linMap_signSmul, castMod_signSmul]
        rw [cast_dh_eq X.bi p (by omega : (k + 1) + (p : Int) = k + ((p + 1 : Nat) : Int))]
        rw [cast_dh_eq X.bi p (by omega : ((k - 1) + 1) + ((p + 1 : Nat) : Int) = k + ((p + 1 : Nat) : Int))]
        rw [castMod_trans]
      rw [hpar1, hpar2, hdh_y] at hwp''
      rw [totDiffFun_succ_at]
      exact hwp''.symm

/-! ## Section 5 (Part 4): Transitivity Filtration & Cotangent Complex Descent -/

/-- Auxiliary quasi-isomorphism predicate for filtration step `s` (`0 ≤ s ≤ i`) of `D`. -/
private def FiltAugQuasiIsoAt {R A B : SimpRingStrict} {ff : FaithfullyFlatSCR R A B}
    (D : CotangentDescentData ff) (i s : Nat) (hs : s ≤ i) (k : Int) : Prop :=
  (∀ a : ((D.wedgeA i).obj k).Carrier,
    (chainPrevDiff (D.wedgeA i) k).toFun a = ((D.wedgeA i).obj (k - 1)).zero →
    (∃ y : (totMod (D.filt i s) (k + 1)).Carrier,
      totDiffFun (D.filt i s) k y 0 =
        castMod (congrArg ((D.filt i s).obj 0) (Int.add_zero k).symm)
          (((D.filt_aug i s hs).f k).toFun a) ∧
      ∀ p, totDiffFun (D.filt i s) k y (p + 1) =
        ((D.filt i s).obj (p + 1) (k + ((p + 1 : Nat) : Int))).zero) →
    ∃ b : ((D.wedgeA i).obj (k + 1)).Carrier, ((D.wedgeA i).d k).toFun b = a) ∧
  (∀ x : (totMod (D.filt i s) k).Carrier,
    (∀ p, totDiffFun (D.filt i s) (k - 1) (by rw [Int.sub_add_cancel]; exact x) p =
      ((D.filt i s).obj p ((k - 1) + (p : Int))).zero) →
    ∃ (a : ((D.wedgeA i).obj k).Carrier) (y : (totMod (D.filt i s) (k + 1)).Carrier),
      (chainPrevDiff (D.wedgeA i) k).toFun a = ((D.wedgeA i).obj (k - 1)).zero ∧
      ((D.filt i s).obj 0 (k + (0 : Int))).sub
        (castMod (congrArg ((D.filt i s).obj 0) (Int.add_zero k).symm)
          (((D.filt_aug i s hs).f k).toFun a)) (x 0) =
        totDiffFun (D.filt i s) k y 0 ∧
      ∀ p, ((D.filt i s).obj (p + 1) (k + ((p + 1 : Nat) : Int))).neg (x (p + 1)) =
        totDiffFun (D.filt i s) k y (p + 1))

private theorem ses_cast_ι {R : CommRingData} {X Y Z : Bicomplex R}
    (ses : BicomplexSES X Y Z) (p : Nat) {q₁ q₂ : Int} (hq : q₁ = q₂)
    (x : (X.obj p q₁).Carrier) :
    castMod (congrArg (Y.obj p) hq) ((ses.ι p q₁).toFun x) =
      (ses.ι p q₂).toFun (castMod (congrArg (X.obj p) hq) x) := by
  cases hq; rfl

private theorem ses_cast_π {R : CommRingData} {X Y Z : Bicomplex R}
    (ses : BicomplexSES X Y Z) (p : Nat) {q₁ q₂ : Int} (hq : q₁ = q₂)
    (y : (Y.obj p q₁).Carrier) :
    castMod (congrArg (Z.obj p) hq) ((ses.π p q₁).toFun y) =
      (ses.π p q₂).toFun (castMod (congrArg (Y.obj p) hq) y) := by
  cases hq; rfl

private theorem ses_tot_ι_comm {R : CommRingData} {X Y Z : Bicomplex R}
    (ses : BicomplexSES X Y Z) (k : Int) (x : (q : Nat) → (X.obj q ((k + 1) + (q : Int))).Carrier) (p : Nat) :
    totDiffFun Y k (fun q => (ses.ι q ((k + 1) + (q : Int))).toFun (x q)) p =
      (ses.ι p (k + (p : Int))).toFun (totDiffFun X k x p) := by
  cases p with
  | zero =>
    rw [totDiffFun_zero_at Y k (fun q => (ses.ι q ((k + 1) + (q : Int))).toFun (x q)), totDiffFun_zero_at X k x]
    rw [ses_cast_ι ses 0 (by omega : (k + 1) + ((0 : Nat) : Int) = (k + (0 : Int)) + 1), ses.ι_dv]
    rfl
  | succ p' =>
    rw [totDiffFun_succ_at Y k (fun q => (ses.ι q ((k + 1) + (q : Int))).toFun (x q)) p', totDiffFun_succ_at X k x p']
    rw [(ses.ι (p' + 1) _).map_add, linMap_signSmul, ses_cast_ι ses (p' + 1) (by omega : (k + 1) + ((p' + 1 : Nat) : Int) = (k + ((p' + 1 : Nat) : Int)) + 1), ses.ι_dv]
    rw [ses.ι_dh, ses_cast_ι ses (p' + 1) (by omega : (k + 1) + (p' : Int) = k + ((p' + 1 : Nat) : Int))]

private theorem ses_tot_π_comm {R : CommRingData} {X Y Z : Bicomplex R}
    (ses : BicomplexSES X Y Z) (k : Int) (y : (q : Nat) → (Y.obj q ((k + 1) + (q : Int))).Carrier) (p : Nat) :
    totDiffFun Z k (fun q => (ses.π q ((k + 1) + (q : Int))).toFun (y q)) p =
      (ses.π p (k + (p : Int))).toFun (totDiffFun Y k y p) := by
  cases p with
  | zero =>
    rw [totDiffFun_zero_at Z k (fun q => (ses.π q ((k + 1) + (q : Int))).toFun (y q)), totDiffFun_zero_at Y k y]
    rw [ses_cast_π ses 0 (by omega : (k + 1) + ((0 : Nat) : Int) = (k + (0 : Int)) + 1), ses.π_dv]
    rfl
  | succ p' =>
    rw [totDiffFun_succ_at Z k (fun q => (ses.π q ((k + 1) + (q : Int))).toFun (y q)) p', totDiffFun_succ_at Y k y p']
    rw [(ses.π (p' + 1) _).map_add, linMap_signSmul, ses_cast_π ses (p' + 1) (by omega : (k + 1) + ((p' + 1 : Nat) : Int) = (k + ((p' + 1 : Nat) : Int)) + 1), ses.π_dv]
    rw [ses.π_dh, ses_cast_π ses (p' + 1) (by omega : (k + 1) + (p' : Int) = k + ((p' + 1 : Nat) : Int))]

private theorem ses_step_qiso {R : CommRingData}
    {A : ChainComplex R} {X Y Z : Bicomplex R}
    (ses : BicomplexSES X Y Z)
    (eX : ChainMap A (X.col 0)) (eY : ChainMap A (Y.col 0))
    (hcompat : ∀ (q : Int) (a : (A.obj q).Carrier), (ses.ι 0 q).toFun ((eX.f q).toFun a) = (eY.f q).toFun a)
    (k : Int)
    (hZ : ∀ k' : Int, TotHasZeroHomology Z k')
    (hnext :
      (∀ a : (A.obj k).Carrier,
        (chainPrevDiff A k).toFun a = (A.obj (k - 1)).zero →
        (∃ y : (totMod X (k + 1)).Carrier,
          totDiffFun X k y 0 = castMod (congrArg (X.obj 0) (Int.add_zero k).symm) ((eX.f k).toFun a) ∧
          ∀ p, totDiffFun X k y (p + 1) = (X.obj (p + 1) (k + ((p + 1 : Nat) : Int))).zero) →
        ∃ b : (A.obj (k + 1)).Carrier, (A.d k).toFun b = a) ∧
      (∀ x : (totMod X k).Carrier,
        (∀ p, totDiffFun X (k - 1) (by rw [Int.sub_add_cancel]; exact x) p = (X.obj p ((k - 1) + (p : Int))).zero) →
        ∃ (a : (A.obj k).Carrier) (y : (totMod X (k + 1)).Carrier),
          (chainPrevDiff A k).toFun a = (A.obj (k - 1)).zero ∧
          (X.obj 0 (k + (0 : Int))).sub (castMod (congrArg (X.obj 0) (Int.add_zero k).symm) ((eX.f k).toFun a)) (x 0) =
            totDiffFun X k y 0 ∧
          ∀ p, (X.obj (p + 1) (k + ((p + 1 : Nat) : Int))).neg (x (p + 1)) = totDiffFun X k y (p + 1))) :
    (∀ a : (A.obj k).Carrier,
      (chainPrevDiff A k).toFun a = (A.obj (k - 1)).zero →
      (∃ y : (totMod Y (k + 1)).Carrier,
        totDiffFun Y k y 0 = castMod (congrArg (Y.obj 0) (Int.add_zero k).symm) ((eY.f k).toFun a) ∧
        ∀ p, totDiffFun Y k y (p + 1) = (Y.obj (p + 1) (k + ((p + 1 : Nat) : Int))).zero) →
      ∃ b : (A.obj (k + 1)).Carrier, (A.d k).toFun b = a) ∧
    (∀ x : (totMod Y k).Carrier,
      (∀ p, totDiffFun Y (k - 1) (by rw [Int.sub_add_cancel]; exact x) p = (Y.obj p ((k - 1) + (p : Int))).zero) →
      ∃ (a : (A.obj k).Carrier) (y : (totMod Y (k + 1)).Carrier),
        (chainPrevDiff A k).toFun a = (A.obj (k - 1)).zero ∧
        (Y.obj 0 (k + (0 : Int))).sub (castMod (congrArg (Y.obj 0) (Int.add_zero k).symm) ((eY.f k).toFun a)) (x 0) =
          totDiffFun Y k y 0 ∧
        ∀ p, (Y.obj (p + 1) (k + ((p + 1 : Nat) : Int))).neg (x (p + 1)) = totDiffFun Y k y (p + 1)) := by
  refine ⟨?_, ?_⟩
  · -- Clause 1 (Injectivity)
    intro a ha_cyc ⟨y, hy0, hysucc⟩
    let py : (totMod Z (k + 1)).Carrier := fun p => (ses.π p ((k + 1) + (p : Int))).toFun (y p)
    have hpy_cyc : ∀ p, totDiffFun Z ((k + 1) - 1) (by rw [Int.sub_add_cancel]; exact py) p =
        (Z.obj p (((k + 1) - 1) + (p : Int))).zero := by
      intro p
      have hcomm : ∀ (k₁ k₂ : Int) (heq : k₁ = k₂) (z : (totMod Z (k₂ + 1)).Carrier),
          totDiffFun Z k₁ (by rw [heq]; exact z) p =
            castMod (congrArg (Z.obj p) (by rw [heq])) (totDiffFun Z k₂ z p) := by
        intro k₁ k₂ heq z; cases heq; rfl
      have hcomm' : totDiffFun Z ((k + 1) - 1) (by rw [Int.sub_add_cancel]; exact py) p =
          castMod (congrArg (Z.obj p) (by omega : k + (p : Int) = ((k + 1) - 1) + (p : Int)))
            (totDiffFun Z k py p) := by
        have h1 := hcomm ((k + 1) - 1) k (by omega) py
        have heq_arg : (by rw [Int.sub_add_cancel]; exact py : (q : Nat) → (Z.obj q ((((k + 1) - 1) + 1) + (q : Int))).Carrier) =
            (by rw [(by omega : (k + 1) - 1 = k)]; exact py) := by
          funext q
          have h2 : ∀ (a b : Int) (ha : a = b) (z : (totMod Z (b + 1)).Carrier),
              ((by rw [ha]; exact z : (r : Nat) → (Z.obj r ((a + 1) + (r : Int))).Carrier) q) =
                castMod (congrArg (Z.obj q) (by rw [ha])) (z q) := by
            intro a b ha z; cases ha; rfl
          rw [h2 ((k + 1) - 1) k (by omega) py]
        rw [heq_arg]
        exact h1
      rw [hcomm', ses_tot_π_comm ses k y p]
      cases p with
      | zero =>
        rw [hy0, ← hcompat k a]
        have hi0 := ses_cast_ι ses 0 (Int.add_zero k).symm ((eX.f k).toFun a)
        have hp0 : (ses.π 0 (k + (0 : Int))).toFun (castMod (congrArg (Y.obj 0) (Int.add_zero k).symm)
            ((ses.ι 0 k).toFun ((eX.f k).toFun a))) = (Z.obj 0 (k + (0 : Int))).zero := by
          rw [hi0, (ses.exact 0 (k + (0 : Int))).1]
        change castMod _ ((ses.π 0 (k + (0 : Int))).toFun _) = _
        rw [hp0, castMod_zero]
      | succ p' =>
        rw [hysucc p', linMap_zero, castMod_zero]
    rcases hZ (k + 1) py hpy_cyc with ⟨w, hw⟩
    let u : (totMod Y ((k + 1) + 1)).Carrier := fun p =>
      Classical.choose (ses.π_surj p (((k + 1) + 1) + (p : Int)) (w p))
    have hu_spec : ∀ p, (ses.π p (((k + 1) + 1) + (p : Int))).toFun (u p) = w p := fun p =>
      Classical.choose_spec (ses.π_surj p (((k + 1) + 1) + (p : Int)) (w p))
    let y' : (totMod Y (k + 1)).Carrier := (totMod Y (k + 1)).sub y (totDiffFun Y (k + 1) u)
    have hy'_ker : ∀ p, (ses.π p ((k + 1) + (p : Int))).toFun (y' p) =
        (Z.obj p ((k + 1) + (p : Int))).zero := by
      intro p
      dsimp only [y', totMod, piMod, ModData.sub]
      rw [(ses.π p _).map_add, linMap_neg, ← ses_tot_π_comm ses (k + 1) u p]
      have hpu : (fun q => (ses.π q (((k + 1) + 1) + (q : Int))).toFun (u q)) = w :=
        funext hu_spec
      rw [hpu, hw p]
      exact (Z.obj p ((k + 1) + (p : Int))).add_neg (py p)
    let x : (totMod X (k + 1)).Carrier := fun p =>
      Classical.choose ((ses.exact p ((k + 1) + (p : Int))).2 (y' p) (hy'_ker p))
    have hx_spec : ∀ p, (ses.ι p ((k + 1) + (p : Int))).toFun (x p) = y' p := fun p =>
      Classical.choose_spec ((ses.exact p ((k + 1) + (p : Int))).2 (y' p) (hy'_ker p))
    apply hnext.1 a ha_cyc
    refine ⟨x, ?_, ?_⟩
    · apply ses.ι_inj 0 (k + (0 : Int))
      have hcomm0 : (ses.ι 0 (k + (0 : Int))).toFun (totDiffFun X k x 0) = totDiffFun Y k y' 0 := by
        have hix : (fun q => (ses.ι q ((k + 1) + (q : Int))).toFun (x q)) = y' := funext hx_spec
        rw [← hix]
        exact (ses_tot_ι_comm ses k x 0).symm
      rw [hcomm0]
      dsimp only [y']
      rw [totDiffFun_sub Y k y (totDiffFun Y (k + 1) u) 0, totDiffFun_comp, mod_sub_zero, hy0, ← hcompat k a]
      exact ses_cast_ι ses 0 (Int.add_zero k).symm ((eX.f k).toFun a)
    · intro p
      apply ses.ι_inj (p + 1) (k + ((p + 1 : Nat) : Int))
      rw [← ses_tot_ι_comm ses k x (p + 1), linMap_zero]
      have hix : (fun q => (ses.ι q ((k + 1) + (q : Int))).toFun (x q)) = y' := funext hx_spec
      rw [hix]
      dsimp only [y']
      rw [totDiffFun_sub Y k y (totDiffFun Y (k + 1) u) (p + 1), totDiffFun_comp, mod_sub_zero, hysucc p]
  · -- Clause 2 (Surjectivity)
    intro y hy_cyc
    let py : (totMod Z k).Carrier := fun p => (ses.π p (k + (p : Int))).toFun (y p)
    have hpy_cyc : ∀ p, totDiffFun Z (k - 1) (by rw [Int.sub_add_cancel]; exact py) p =
        (Z.obj p ((k - 1) + (p : Int))).zero := by
      intro p
      have h1 : (by rw [Int.sub_add_cancel]; exact py : (q : Nat) → (Z.obj q (((k - 1) + 1) + (q : Int))).Carrier) =
          fun q => (ses.π q (((k - 1) + 1) + (q : Int))).toFun
            ((by rw [Int.sub_add_cancel]; exact y : (r : Nat) → (Y.obj r (((k - 1) + 1) + (r : Int))).Carrier) q) := by
        funext q
        rw [tot_sub_add_cancel_apply Z k py q, tot_sub_add_cancel_apply Y k y q]
        exact ses_cast_π ses q (by omega : k + (q : Int) = ((k - 1) + 1) + (q : Int)) (y q)
      have hπ := ses_tot_π_comm ses (k - 1) (by rw [Int.sub_add_cancel]; exact y) p
      rw [h1, hπ, hy_cyc p, linMap_zero]
    rcases hZ k py hpy_cyc with ⟨w, hw⟩
    let u : (totMod Y (k + 1)).Carrier := fun p =>
      Classical.choose (ses.π_surj p ((k + 1) + (p : Int)) (w p))
    have hu_spec : ∀ p, (ses.π p ((k + 1) + (p : Int))).toFun (u p) = w p := fun p =>
      Classical.choose_spec (ses.π_surj p ((k + 1) + (p : Int)) (w p))
    let y' : (totMod Y k).Carrier := (totMod Y k).sub y (totDiffFun Y k u)
    have hy'_ker : ∀ p, (ses.π p (k + (p : Int))).toFun (y' p) = (Z.obj p (k + (p : Int))).zero := by
      intro p
      dsimp only [y', totMod, piMod, ModData.sub]
      rw [(ses.π p _).map_add, linMap_neg, ← ses_tot_π_comm ses k u p]
      have hpu : (fun q => (ses.π q ((k + 1) + (q : Int))).toFun (u q)) = w := funext hu_spec
      rw [hpu, hw p]
      exact (Z.obj p (k + (p : Int))).add_neg (py p)
    let x : (totMod X k).Carrier := fun p =>
      Classical.choose ((ses.exact p (k + (p : Int))).2 (y' p) (hy'_ker p))
    have hx_spec : ∀ p, (ses.ι p (k + (p : Int))).toFun (x p) = y' p := fun p =>
      Classical.choose_spec ((ses.exact p (k + (p : Int))).2 (y' p) (hy'_ker p))
    have hx_cyc : ∀ p, totDiffFun X (k - 1) (by rw [Int.sub_add_cancel]; exact x) p =
        (X.obj p ((k - 1) + (p : Int))).zero := by
      intro p
      apply ses.ι_inj p ((k - 1) + (p : Int))
      have hι := ses_tot_ι_comm ses (k - 1) (by rw [Int.sub_add_cancel]; exact x) p
      rw [← hι, linMap_zero]
      have hix : (fun q => (ses.ι q (((k - 1) + 1) + (q : Int))).toFun
            ((by rw [Int.sub_add_cancel]; exact x : (r : Nat) → (X.obj r (((k - 1) + 1) + (r : Int))).Carrier) q)) =
          (by rw [Int.sub_add_cancel]; exact y' : (r : Nat) → (Y.obj r (((k - 1) + 1) + (r : Int))).Carrier) := by
        funext q
        rw [tot_sub_add_cancel_apply X k x q, tot_sub_add_cancel_apply Y k y' q, ← ses_cast_ι ses q (by omega : k + (q : Int) = ((k - 1) + 1) + (q : Int)), hx_spec q]
      rw [hix]
      let y_k1 : (q : Nat) → (Y.obj q (((k - 1) + 1) + (q : Int))).Carrier := fun q =>
        castMod (congrArg (Y.obj q) (by omega : k + (q : Int) = ((k - 1) + 1) + (q : Int))) (y q)
      let du_k1 : (q : Nat) → (Y.obj q (((k - 1) + 1) + (q : Int))).Carrier := fun q =>
        castMod (congrArg (Y.obj q) (by omega : k + (q : Int) = ((k - 1) + 1) + (q : Int))) (totDiffFun Y k u q)
      have hsub_eq : (by rw [Int.sub_add_cancel]; exact y' : (r : Nat) → (Y.obj r (((k - 1) + 1) + (r : Int))).Carrier) =
          (totMod Y ((k - 1) + 1)).sub y_k1 du_k1 := by
        funext q
        rw [tot_sub_add_cancel_apply Y k y' q]
        exact castMod_sub (congrArg (Y.obj q) (by omega : k + (q : Int) = ((k - 1) + 1) + (q : Int))) (y q) (totDiffFun Y k u q)
      rw [hsub_eq, totDiffFun_sub Y (k - 1) y_k1 du_k1 p]
      have hy_eq : y_k1 = (by rw [Int.sub_add_cancel]; exact y : (r : Nat) → (Y.obj r (((k - 1) + 1) + (r : Int))).Carrier) := by
        funext q; exact (tot_sub_add_cancel_apply Y k y q).symm
      have hy_val : totDiffFun Y (k - 1) y_k1 p = (Y.obj p ((k - 1) + (p : Int))).zero := by
        rw [hy_eq]; exact hy_cyc p
      rw [hy_val]
      let u' : (q : Nat) → (Y.obj q ((k + 1) + (q : Int))).Carrier := u
      have hdu_eq : du_k1 =
          totDiffFun Y ((k - 1) + 1) (by rw [Int.sub_add_cancel]; exact u' : (q : Nat) → (Y.obj q ((((k - 1) + 1) + 1) + (q : Int))).Carrier) := by
        have hgen : ∀ (k₁ k₂ : Int) (heq : k₁ = k₂) (v : (totMod Y (k₂ + 1)).Carrier) (q : Nat),
            castMod (congrArg (Y.obj q) (by rw [heq])) (totDiffFun Y k₂ v q) =
              totDiffFun Y k₁ (by rw [heq]; exact v) q := by
          intro k₁ k₂ heq v q; cases heq; rfl
        funext q
        exact hgen ((k - 1) + 1) k (Int.sub_add_cancel k 1) u q
      have hdu_val : totDiffFun Y (k - 1) du_k1 p = (Y.obj p ((k - 1) + (p : Int))).zero := by
        rw [hdu_eq]
        exact totDiffFun_comp Y (k - 1) (by rw [Int.sub_add_cancel]; exact u) p
      rw [hdu_val, mod_sub_self]
    rcases hnext.2 x hx_cyc with ⟨a, v, ha_cyc, hv0, hvsucc⟩
    let iv : (totMod Y (k + 1)).Carrier := fun p => (ses.ι p ((k + 1) + (p : Int))).toFun (v p)
    refine ⟨a, (totMod Y (k + 1)).sub iv u, ha_cyc, ?_, ?_⟩
    · have h0 := congrArg (ses.ι 0 (k + (0 : Int))).toFun hv0
      have hci := (ses_cast_ι ses 0 (Int.add_zero k).symm ((eX.f k).toFun a)).symm
      have hx0 : (ses.ι 0 (k + (0 : Int))).toFun (x 0) = y' 0 := hx_spec 0
      rw [linMap_sub, hci, hcompat k a, hx0] at h0
      have ht0 : (ses.ι 0 (k + (0 : Int))).toFun (totDiffFun X k v 0) = totDiffFun Y k iv 0 :=
        (ses_tot_ι_comm ses k v 0).symm
      rw [ht0] at h0
      rw [totDiffFun_sub]
      dsimp only [y', totMod, piMod] at h0
      let M := Y.obj 0 (k + (0 : Int))
      let ea := castMod (congrArg (Y.obj 0) (Int.add_zero k).symm) ((eY.f k).toFun a)
      let du0 := totDiffFun Y k u 0
      let div0 := totDiffFun Y k iv 0
      have h0' : M.sub ea (M.sub (y 0) du0) = div0 := h0
      change M.sub ea (y 0) = M.sub div0 du0
      rw [← h0']
      dsimp only [ModData.sub]
      rw [mod_neg_add_distrib, mod_neg_neg, M.add_assoc, M.add_assoc, M.add_neg, M.add_zero]
    · intro p
      have hp := congrArg (ses.ι (p + 1) (k + ((p + 1 : Nat) : Int))).toFun (hvsucc p)
      rw [linMap_neg, hx_spec (p + 1), ← ses_tot_ι_comm ses k v (p + 1)] at hp
      rw [totDiffFun_sub]
      dsimp only [y', totMod, piMod] at hp
      let M := Y.obj (p + 1) (k + ((p + 1 : Nat) : Int))
      let dup := totDiffFun Y k u (p + 1)
      let divp := totDiffFun Y k iv (p + 1)
      have hp' : M.neg (M.sub (y (p + 1)) dup) = divp := hp
      change M.neg (y (p + 1)) = M.sub divp dup
      rw [← hp']
      dsimp only [ModData.sub]
      rw [mod_neg_add_distrib, mod_neg_neg, M.add_assoc, M.add_neg, M.add_zero]

private theorem filt_step_qiso {R A B : SimpRingStrict} {ff : FaithfullyFlatSCR R A B}
    (D : CotangentDescentData ff) (i s : Nat) (hs : s < i) (k : Int)
    (hZ : ∀ k' : Int, TotHasZeroHomology (D.relPiece s (i - s)) k')
    (hnext : FiltAugQuasiIsoAt D i (s + 1) hs k) :
    FiltAugQuasiIsoAt D i s (Nat.le_of_lt hs) k :=
  ses_step_qiso (D.filt_ses i s hs) (D.filt_aug i (s + 1) hs) (D.filt_aug i s (Nat.le_of_lt hs))
    (fun q a => D.filt_aug_compat i s hs q a) k hZ hnext

private theorem qiso_of_aug_eq {R : CommRingData}
    {A₁ A₂ : ChainComplex R} {F₁ F₂ : Bicomplex R}
    (hA : A₁ = A₂) (hF : F₁ = F₂)
    (e₁ : ChainMap A₁ (F₁.col 0)) (e₂ : ChainMap A₂ (F₂.col 0))
    (k : Int)
    (heq : ∀ a : (A₂.obj k).Carrier, (e₂.f k).toFun a = (hF ▸ (e₁.f k).toFun (hA ▸ a)))
    (h1 :
      (∀ a : (A₁.obj k).Carrier,
        (chainPrevDiff A₁ k).toFun a = (A₁.obj (k - 1)).zero →
        (∃ y : (totMod F₁ (k + 1)).Carrier,
          totDiffFun F₁ k y 0 = castMod (congrArg (F₁.obj 0) (Int.add_zero k).symm) ((e₁.f k).toFun a) ∧
          ∀ p, totDiffFun F₁ k y (p + 1) = (F₁.obj (p + 1) (k + ((p + 1 : Nat) : Int))).zero) →
        ∃ b : (A₁.obj (k + 1)).Carrier, (A₁.d k).toFun b = a) ∧
      (∀ x : (totMod F₁ k).Carrier,
        (∀ p, totDiffFun F₁ (k - 1) (by rw [Int.sub_add_cancel]; exact x) p = (F₁.obj p ((k - 1) + (p : Int))).zero) →
        ∃ (a : (A₁.obj k).Carrier) (y : (totMod F₁ (k + 1)).Carrier),
          (chainPrevDiff A₁ k).toFun a = (A₁.obj (k - 1)).zero ∧
          (F₁.obj 0 (k + (0 : Int))).sub (castMod (congrArg (F₁.obj 0) (Int.add_zero k).symm) ((e₁.f k).toFun a)) (x 0) =
            totDiffFun F₁ k y 0 ∧
          ∀ p, (F₁.obj (p + 1) (k + ((p + 1 : Nat) : Int))).neg (x (p + 1)) = totDiffFun F₁ k y (p + 1))) :
    (∀ a : (A₂.obj k).Carrier,
      (chainPrevDiff A₂ k).toFun a = (A₂.obj (k - 1)).zero →
      (∃ y : (totMod F₂ (k + 1)).Carrier,
        totDiffFun F₂ k y 0 = castMod (congrArg (F₂.obj 0) (Int.add_zero k).symm) ((e₂.f k).toFun a) ∧
        ∀ p, totDiffFun F₂ k y (p + 1) = (F₂.obj (p + 1) (k + ((p + 1 : Nat) : Int))).zero) →
      ∃ b : (A₂.obj (k + 1)).Carrier, (A₂.d k).toFun b = a) ∧
    (∀ x : (totMod F₂ k).Carrier,
      (∀ p, totDiffFun F₂ (k - 1) (by rw [Int.sub_add_cancel]; exact x) p = (F₂.obj p ((k - 1) + (p : Int))).zero) →
      ∃ (a : (A₂.obj k).Carrier) (y : (totMod F₂ (k + 1)).Carrier),
        (chainPrevDiff A₂ k).toFun a = (A₂.obj (k - 1)).zero ∧
        (F₂.obj 0 (k + (0 : Int))).sub (castMod (congrArg (F₂.obj 0) (Int.add_zero k).symm) ((e₂.f k).toFun a)) (x 0) =
          totDiffFun F₂ k y 0 ∧
        ∀ p, (F₂.obj (p + 1) (k + ((p + 1 : Nat) : Int))).neg (x (p + 1)) = totDiffFun F₂ k y (p + 1)) := by
  cases hA; cases hF
  refine ⟨fun a ha ⟨y, hy0, hysucc⟩ => ?_, fun x hx => ?_⟩
  · apply h1.1 a ha
    refine ⟨y, ?_, hysucc⟩
    rw [heq a] at hy0
    exact hy0
  · rcases h1.2 x hx with ⟨a, y, ha, h0, hsucc⟩
    refine ⟨a, y, ha, ?_, hsucc⟩
    rw [heq a]
    exact h0

private theorem filt_top_qiso {R A B : SimpRingStrict} {ff : FaithfullyFlatSCR R A B}
    (D : CotangentDescentData ff) (i : Nat) (k : Int)
    (hflat : AugTotQuasiIsoAt (D.flatPiece i) k) :
    FiltAugQuasiIsoAt D i i (Nat.le_refl i) k :=
  qiso_of_aug_eq (D.flatPiece_aug i) (D.filt_top i).symm
    (D.flatPiece i).eta (D.filt_aug i i (Nat.le_refl i)) k
    (fun a => D.filt_aug_top i k a) hflat

private theorem filt_zero_to_augWedge {R A B : SimpRingStrict} {ff : FaithfullyFlatSCR R A B}
    (D : CotangentDescentData ff) (i : Nat) (k : Int)
    (h0 : FiltAugQuasiIsoAt D i 0 (Nat.zero_le i) k) :
    AugTotQuasiIsoAt (D.augWedge i) k :=
  qiso_of_aug_eq (D.augWedge_aug i).symm ((D.filt_zero i).trans (D.augWedge_bi i).symm)
    (D.filt_aug i 0 (Nat.zero_le i)) (D.augWedge i).eta k
    (fun a => by
      have hfz : D.filt i 0 = D.wedgeB i := D.filt_zero i
      have hbi : (D.augWedge i).bi = D.wedgeB i := D.augWedge_bi i
      have haug : (D.augWedge i).aug = D.wedgeA i := D.augWedge_aug i
      have hspec := D.filt_aug_zero i k (haug.symm ▸ a)
      have hgen : ∀ (A₁ A₂ : ChainComplex ff.pi0A) (F₁ F₂ W : Bicomplex ff.pi0A)
          (ha : A₁ = A₂) (hf : F₁ = W) (hb : F₂ = W)
          (e1 : ChainMap A₂ (F₁.col 0)) (e2 : ChainMap A₁ (F₂.col 0))
          (x : (A₁.obj k).Carrier),
          (e1.f k).toFun (ha.symm ▸ x) = (hf ▸ (hb ▸ (e2.f k).toFun (ha ▸ (ha.symm ▸ x)))) →
          (e2.f k).toFun x = ((hf.trans hb.symm) ▸ (e1.f k).toFun (ha.symm ▸ x)) := by
        intro A₁ A₂ F₁ F₂ W ha hf hb e1 e2 x hx
        cases ha; cases hf; cases hb
        exact hx.symm
      exact hgen (D.augWedge i).aug (D.wedgeA i) (D.filt i 0) (D.augWedge i).bi (D.wedgeB i)
        haug hfz hbi (D.filt_aug i 0 (Nat.zero_le i)) (D.augWedge i).eta a hspec)
    h0

private theorem part4_cotangent_descent {R A B : SimpRingStrict} (ff : FaithfullyFlatSCR R A B)
    (D : CotangentDescentData ff) :
    (∀ (j m : Nat) (_ : m ≥ 1) (k : Int), TotHasZeroHomology (D.relPiece j m) k) ∧
    (∀ (k : Int), AugTotQuasiIsoAt (D.augWedge 1) k) ∧
    (∀ (i : Nat) (k : Int), AugTotQuasiIsoAt (D.augWedge i) k) := by
  have hrel : ∀ (j m : Nat) (_ : m ≥ 1) (k : Int), TotHasZeroHomology (D.relPiece j m) k := by
    intro j m hm k
    apply part3a_tot_acyclic (D.relPiece j m)
    intro q
    have hex := part2_ff_descent ff.pi0Map ff.pi0Map_ff (D.relH j m q) (D.relH_split j m q hm)
    exact D.relH_exact_imp j m q hm ⟨hex.2.1, hex.2.2⟩
  have hwedge : ∀ (i : Nat) (k : Int), AugTotQuasiIsoAt (D.augWedge i) k := by
    intro i k
    have hflat : AugTotQuasiIsoAt (D.flatPiece i) k := by
      apply part3b_aug_tot_qiso (D.flatPiece i)
      intro q
      have hex := part2_ff_descent ff.pi0Map ff.pi0Map_ff (D.flatH i q) (D.flatH_split i q)
      exact D.flatH_exact_imp i q hex
    have hdown : ∀ (d : Nat) (hd : d ≤ i), FiltAugQuasiIsoAt D i (i - d) (Nat.sub_le i d) k := by
      intro d
      induction d with
      | zero =>
        intro _
        exact filt_top_qiso D i k hflat
      | succ d' ih =>
        intro hd
        have hd' : d' ≤ i := Nat.le_of_succ_le hd
        have hs_lt : i - (d' + 1) < i := by omega
        have hstep_eq : (i - (d' + 1)) + 1 = i - d' := by omega
        have hprev : FiltAugQuasiIsoAt D i ((i - (d' + 1)) + 1) hs_lt k := by
          have htr : ∀ (s₁ s₂ : Nat) (heq : s₁ = s₂) (h1 : s₁ ≤ i) (h2 : s₂ ≤ i),
              FiltAugQuasiIsoAt D i s₂ h2 k → FiltAugQuasiIsoAt D i s₁ h1 k := by
            intro s₁ s₂ heq h1 h2 h; cases heq; exact h
          exact htr ((i - (d' + 1)) + 1) (i - d') hstep_eq hs_lt (Nat.sub_le i d') (ih hd')
        exact filt_step_qiso D i (i - (d' + 1)) hs_lt k
          (fun k' => hrel (i - (d' + 1)) (i - (i - (d' + 1))) (by omega) k') hprev
    have hzero : FiltAugQuasiIsoAt D i 0 (Nat.zero_le i) k := by
      have htr : ∀ (s₁ s₂ : Nat) (heq : s₁ = s₂) (h1 : s₁ ≤ i) (h2 : s₂ ≤ i),
          FiltAugQuasiIsoAt D i s₂ h2 k → FiltAugQuasiIsoAt D i s₁ h1 k := by
        intro s₁ s₂ heq h1 h2 h; cases heq; exact h
      exact htr 0 (i - i) (Nat.sub_self i).symm (Nat.zero_le i) (Nat.sub_le i i) (hdown i (Nat.le_refl i))
    exact filt_zero_to_augWedge D i k hzero
  exact ⟨hrel, fun k => hwedge 1 k, hwedge⟩

/-! ## Section 6 (Part 5): Concrete Non-Vacuity Witness `ℤ → ℤ × ℤ` -/

private def tensorToProd (M : ModData intRing) :
    TensorExpr M.Carrier (prodRing intRing intRing).Carrier → M.Carrier × M.Carrier
  | .zero => (M.zero, M.zero)
  | .pure m ab => (M.smul ab.1 m, M.smul ab.2 m)
  | .add u v => (M.add (tensorToProd M u).1 (tensorToProd M v).1,
                 M.add (tensorToProd M u).2 (tensorToProd M v).2)
  | .neg u => (M.neg (tensorToProd M u).1, M.neg (tensorToProd M u).2)

private theorem tensorToProd_respects (M : ModData intRing)
    {x y : TensorExpr M.Carrier (prodRing intRing intRing).Carrier}
    (h : TensorRel (diagRingHom intRing) M x y) :
    tensorToProd M x = tensorToProd M y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_cong _ _ ih1 ih2 =>
    dsimp only [tensorToProd]
    rw [ih1, ih2]
  | neg_cong _ ih =>
    dsimp only [tensorToProd]
    rw [ih]
  | add_assoc a b c =>
    exact Prod.ext (M.add_assoc _ _ _) (M.add_assoc _ _ _)
  | zero_add a =>
    exact Prod.ext (M.zero_add _) (M.zero_add _)
  | add_zero a =>
    exact Prod.ext (M.add_zero _) (M.add_zero _)
  | add_comm a b =>
    exact Prod.ext (M.add_comm _ _) (M.add_comm _ _)
  | add_neg a =>
    exact Prod.ext (M.add_neg _) (M.add_neg _)
  | pure_add_left m₁ m₂ ab =>
    exact Prod.ext (M.smul_add ab.1 m₁ m₂) (M.smul_add ab.2 m₁ m₂)
  | pure_add_right m ab₁ ab₂ =>
    exact Prod.ext (M.add_smul ab₁.1 ab₂.1 m) (M.add_smul ab₁.2 ab₂.2 m)
  | pure_smul_bal r m ab =>
    dsimp only [tensorToProd, diagRingHom, prodRing]
    exact Prod.ext
      (by dsimp only; rw [← M.mul_smul, intRing.mul_comm ab.1 r])
      (by dsimp only; rw [← M.mul_smul, intRing.mul_comm ab.2 r])

private def baseChangeToProd (M : ModData intRing) :
    (baseChange (diagRingHom intRing) M).Carrier → M.Carrier × M.Carrier :=
  Quot.lift (tensorToProd M) (fun _ _ h => tensorToProd_respects M h)

private def prodToBaseChange (M : ModData intRing) (p : M.Carrier × M.Carrier) :
    (baseChange (diagRingHom intRing) M).Carrier :=
  (baseChange (diagRingHom intRing) M).add
    (Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure p.1 (intRing.one, intRing.zero)))
    (Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure p.2 (intRing.zero, intRing.one)))

private theorem baseChangeToProd_prodToBaseChange (M : ModData intRing) (p : M.Carrier × M.Carrier) :
    baseChangeToProd M (prodToBaseChange M p) = p := by
  dsimp only [baseChangeToProd, prodToBaseChange, baseChange, tensorToProd]
  exact Prod.ext
    (by dsimp only; rw [M.one_smul, mod_zero_smul, M.add_zero])
    (by dsimp only; rw [mod_zero_smul, M.one_smul, M.zero_add])

private theorem prodToBaseChange_zero (M : ModData intRing) :
    prodToBaseChange M (M.zero, M.zero) = (baseChange (diagRingHom intRing) M).zero := by
  have hpz : ∀ s, Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure M.zero s) =
      (baseChange (diagRingHom intRing) M).zero := by
    intro s
    apply mod_zero_eq_of_add_self (baseChange (diagRingHom intRing) M)
    have hp := TensorRel.pure_add_left (f := diagRingHom intRing) (M := M) M.zero M.zero s
    rw [M.zero_add] at hp
    exact (Quot.sound hp).symm
  dsimp only [prodToBaseChange]
  rw [hpz (intRing.one, intRing.zero), hpz (intRing.zero, intRing.one), (baseChange (diagRingHom intRing) M).zero_add]

private theorem prodToBaseChange_add (M : ModData intRing) (p q : M.Carrier × M.Carrier) :
    prodToBaseChange M (M.add p.1 q.1, M.add p.2 q.2) =
      (baseChange (diagRingHom intRing) M).add (prodToBaseChange M p) (prodToBaseChange M q) := by
  dsimp only [prodToBaseChange]
  have h1 : Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure (M.add p.1 q.1) (intRing.one, intRing.zero)) =
      (baseChange (diagRingHom intRing) M).add
        (Quot.mk _ (TensorExpr.pure p.1 (intRing.one, intRing.zero)))
        (Quot.mk _ (TensorExpr.pure q.1 (intRing.one, intRing.zero))) :=
    Quot.sound (TensorRel.pure_add_left (f := diagRingHom intRing) (M := M) p.1 q.1 (intRing.one, intRing.zero))
  have h2 : Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure (M.add p.2 q.2) (intRing.zero, intRing.one)) =
      (baseChange (diagRingHom intRing) M).add
        (Quot.mk _ (TensorExpr.pure p.2 (intRing.zero, intRing.one)))
        (Quot.mk _ (TensorExpr.pure q.2 (intRing.zero, intRing.one))) :=
    Quot.sound (TensorRel.pure_add_left (f := diagRingHom intRing) (M := M) p.2 q.2 (intRing.zero, intRing.one))
  rw [h1, h2]
  let B := baseChange (diagRingHom intRing) M
  let a := Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure p.1 (intRing.one, intRing.zero))
  let b := Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure q.1 (intRing.one, intRing.zero))
  let c := Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure p.2 (intRing.zero, intRing.one))
  let d := Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure q.2 (intRing.zero, intRing.one))
  change B.add (B.add a b) (B.add c d) = B.add (B.add a c) (B.add b d)
  calc B.add (B.add a b) (B.add c d)
      = B.add a (B.add b (B.add c d)) := B.add_assoc _ _ _
    _ = B.add a (B.add (B.add b c) d) := by rw [← B.add_assoc b c d]
    _ = B.add a (B.add (B.add c b) d) := by rw [B.add_comm b c]
    _ = B.add a (B.add c (B.add b d)) := by rw [B.add_assoc c b d]
    _ = B.add (B.add a c) (B.add b d) := (B.add_assoc _ _ _).symm

private theorem prodToBaseChange_neg (M : ModData intRing) (p : M.Carrier × M.Carrier) :
    prodToBaseChange M (M.neg p.1, M.neg p.2) =
      (baseChange (diagRingHom intRing) M).neg (prodToBaseChange M p) := by
  apply mod_neg_unique (baseChange (diagRingHom intRing) M)
  rw [← prodToBaseChange_add, M.add_neg, M.add_neg, prodToBaseChange_zero]

private theorem prodToBaseChange_baseChangeToProd (M : ModData intRing)
    (qx : (baseChange (diagRingHom intRing) M).Carrier) :
    prodToBaseChange M (baseChangeToProd M qx) = qx := by
  induction qx using Quot.ind with | _ e =>
  induction e with
  | zero => exact prodToBaseChange_zero M
  | pure m ab =>
    dsimp only [baseChangeToProd, prodToBaseChange, tensorToProd]
    have h1 : Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure (M.smul ab.1 m) (intRing.one, intRing.zero)) =
        Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure m (ab.1, intRing.zero)) := by
      have hb := Quot.sound (TensorRel.pure_smul_bal (f := diagRingHom intRing) (M := M) ab.1 m (intRing.one, intRing.zero))
      have heq : (prodRing intRing intRing).mul ((diagRingHom intRing).toFun ab.1) (intRing.one, intRing.zero) = (ab.1, intRing.zero) :=
        Prod.ext (Int.mul_one ab.1) (Int.mul_zero ab.1)
      rw [heq] at hb
      exact hb
    have h2 : Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure (M.smul ab.2 m) (intRing.zero, intRing.one)) =
        Quot.mk (TensorRel (diagRingHom intRing) M) (TensorExpr.pure m (intRing.zero, ab.2)) := by
      have hb := Quot.sound (TensorRel.pure_smul_bal (f := diagRingHom intRing) (M := M) ab.2 m (intRing.zero, intRing.one))
      have heq : (prodRing intRing intRing).mul ((diagRingHom intRing).toFun ab.2) (intRing.zero, intRing.one) = (intRing.zero, ab.2) :=
        Prod.ext (Int.mul_zero ab.2) (Int.mul_one ab.2)
      rw [heq] at hb
      exact hb
    rw [h1, h2]
    have hadd := Quot.sound (TensorRel.pure_add_right (f := diagRingHom intRing) (M := M) m (ab.1, intRing.zero) (intRing.zero, ab.2))
    have hsum : (prodRing intRing intRing).add (ab.1, intRing.zero) (intRing.zero, ab.2) = ab :=
      Prod.ext (Int.add_zero ab.1) (Int.zero_add ab.2)
    rw [hsum] at hadd
    exact hadd.symm
  | add u v ihu ihv =>
    change prodToBaseChange M (M.add (baseChangeToProd M (Quot.mk _ u)).1 (baseChangeToProd M (Quot.mk _ v)).1,
      M.add (baseChangeToProd M (Quot.mk _ u)).2 (baseChangeToProd M (Quot.mk _ v)).2) = _
    rw [prodToBaseChange_add, ihu, ihv]
    rfl
  | neg u ihu =>
    change prodToBaseChange M (M.neg (baseChangeToProd M (Quot.mk _ u)).1,
      M.neg (baseChangeToProd M (Quot.mk _ u)).2) = _
    rw [prodToBaseChange_neg, ihu]
    rfl

private theorem baseChangeToProd_map {M N : ModData intRing} (g : LinMap M N)
    (qx : (baseChange (diagRingHom intRing) M).Carrier) :
    baseChangeToProd N ((baseChangeMap (diagRingHom intRing) g).toFun qx) =
      (g.toFun (baseChangeToProd M qx).1, g.toFun (baseChangeToProd M qx).2) := by
  induction qx using Quot.ind with | _ e =>
  induction e with
  | zero =>
    dsimp only [baseChangeToProd, baseChangeMap, tensorExprMap, tensorToProd]
    exact Prod.ext (linMap_zero g).symm (linMap_zero g).symm
  | pure m ab =>
    dsimp only [baseChangeToProd, baseChangeMap, tensorExprMap, tensorToProd]
    exact Prod.ext (g.map_smul ab.1 m).symm (g.map_smul ab.2 m).symm
  | add u v ihu ihv =>
    dsimp only [baseChangeToProd, baseChangeMap, tensorExprMap, tensorToProd] at ihu ihv ⊢
    have h1 := congrArg Prod.fst ihu
    have h2 := congrArg Prod.fst ihv
    have h3 := congrArg Prod.snd ihu
    have h4 := congrArg Prod.snd ihv
    exact Prod.ext (by rw [h1, h2, ← g.map_add]) (by rw [h3, h4, ← g.map_add])
  | neg u ihu =>
    dsimp only [baseChangeToProd, baseChangeMap, tensorExprMap, tensorToProd] at ihu ⊢
    have h1 := congrArg Prod.fst ihu
    have h2 := congrArg Prod.snd ihu
    exact Prod.ext (by rw [h1, ← linMap_neg g]) (by rw [h2, ← linMap_neg g])

private theorem diagInt_isFaithfullyFlat : IsFaithfullyFlat (diagRingHom intRing) where
  flat := fun α β hex => by
    refine ⟨fun qx => ?_, fun qy hqy => ?_⟩
    · rw [← prodToBaseChange_baseChangeToProd _ ((baseChangeMap _ β).toFun ((baseChangeMap _ α).toFun qx))]
      rw [baseChangeToProd_map β, baseChangeToProd_map α]
      rw [hex.1, hex.1, prodToBaseChange_zero]
    · have hqy' := congrArg (baseChangeToProd _) hqy
      rw [baseChangeToProd_map β] at hqy'
      have hb1 : β.toFun (baseChangeToProd _ qy).1 = _ := congrArg Prod.fst hqy'
      have hb2 : β.toFun (baseChangeToProd _ qy).2 = _ := congrArg Prod.snd hqy'
      rcases hex.2 _ hb1 with ⟨x1, hx1⟩
      rcases hex.2 _ hb2 with ⟨x2, hx2⟩
      refine ⟨prodToBaseChange _ (x1, x2), ?_⟩
      rw [← prodToBaseChange_baseChangeToProd _ ((baseChangeMap _ α).toFun (prodToBaseChange _ (x1, x2)))]
      rw [baseChangeToProd_map α, baseChangeToProd_prodToBaseChange, hx1, hx2]
      exact prodToBaseChange_baseChangeToProd _ qy
  faithful := fun {M N P} α β hcomp hex => by
    refine ⟨hcomp, fun y hy => ?_⟩
    have hker : (baseChangeMap (diagRingHom intRing) β).toFun (prodToBaseChange N (y, N.zero)) =
        (baseChange (diagRingHom intRing) P).zero := by
      rw [← prodToBaseChange_baseChangeToProd P ((baseChangeMap _ β).toFun (prodToBaseChange N (y, N.zero)))]
      rw [baseChangeToProd_map β, baseChangeToProd_prodToBaseChange, hy, linMap_zero β]
      exact prodToBaseChange_zero P
    rcases hex.2 _ hker with ⟨qx, hqx⟩
    have hqx' := congrArg (baseChangeToProd N) hqx
    rw [baseChangeToProd_map α, baseChangeToProd_prodToBaseChange] at hqx'
    exact ⟨(baseChangeToProd M qx).1, congrArg Prod.fst hqx'⟩

private def zeroChain (R : CommRingData) : ChainComplex R where
  obj := fun _ => zeroMod R
  d := fun _ => zeroLinMap (zeroMod R) (zeroMod R)
  d_comp := fun _ _ => rfl

private def zeroBicomplex (R : CommRingData) : Bicomplex R where
  obj := fun _ _ => zeroMod R
  dv := fun _ _ => zeroLinMap (zeroMod R) (zeroMod R)
  dh := fun _ _ => zeroLinMap (zeroMod R) (zeroMod R)
  dv_comp := fun _ _ _ => rfl
  dh_comp := fun _ _ _ => rfl
  comm := fun _ _ _ => rfl

private def zeroAugBicomplex (R : CommRingData) : AugBicomplex R where
  aug := zeroChain R
  bi := zeroBicomplex R
  eta := { f := fun _ => zeroLinMap (zeroMod R) (zeroMod R), comm := fun _ _ => rfl }
  eta_dh := fun _ _ => rfl

private def zeroBicomplexSES (R : CommRingData) :
    BicomplexSES (zeroBicomplex R) (zeroBicomplex R) (zeroBicomplex R) where
  ι := fun _ _ => zeroLinMap (zeroMod R) (zeroMod R)
  π := fun _ _ => zeroLinMap (zeroMod R) (zeroMod R)
  ι_dv := fun _ _ _ => rfl
  ι_dh := fun _ _ _ => rfl
  π_dv := fun _ _ _ => rfl
  π_dh := fun _ _ _ => rfl
  ι_inj := fun _ _ x₁ x₂ _ => by cases x₁; cases x₂; rfl
  exact := fun _ _ => ⟨fun _ => rfl, fun y _ => ⟨PUnit.unit, by cases y; rfl⟩⟩
  π_surj := fun _ _ z => ⟨PUnit.unit, by cases z; rfl⟩

private def zeroAugCosimp (R : CommRingData) : AugCosimpMod R where
  augObj := zeroMod R
  cosimp :=
    { obj := fun _ => zeroMod R
      coface := fun _ _ => zeroLinMap (zeroMod R) (zeroMod R)
      codeg := fun _ _ => zeroLinMap (zeroMod R) (zeroMod R)
      coface_coface := fun _ _ _ _ _ => rfl }
  aug := zeroLinMap (zeroMod R) (zeroMod R)
  aug_eq := fun _ => rfl

private def splitBaseChangeZeroAugCosimp {R S : CommRingData} (f : RingHomData R S) :
    SplitAugCosimpMod (baseChangeAugCosimp f (zeroAugCosimp R)) where
  sNeg := zeroLinMap (baseChange f (zeroMod R)) (baseChange f (zeroMod R))
  sExtra := fun _ => zeroLinMap (baseChange f (zeroMod R)) (baseChange f (zeroMod R))
  sNeg_aug := fun x => (baseChange_zeroMod_subsingleton f x).symm
  sExtra_zero_coface0 := fun x => by
    dsimp only [zeroLinMap, baseChangeAugCosimp, zeroAugCosimp]
    exact (linMap_zero (baseChangeMap f (zeroLinMap (zeroMod R) (zeroMod R)))).symm
  sExtra_coface0 := fun _ x => (baseChange_zeroMod_subsingleton f x).symm
  sExtra_coface_succ := fun _ _ _ => by
    dsimp only [zeroLinMap, baseChangeAugCosimp, zeroAugCosimp]
    exact (linMap_zero (baseChangeMap f (zeroLinMap (zeroMod R) (zeroMod R)))).symm
  sExtra_zero_coface1 := fun x => (baseChange_zeroMod_subsingleton f x).symm

private theorem part5_nonvacuity :
    ∃ (ff : FaithfullyFlatSCR (constSimpRing intRing) (constSimpRing intRing)
          (constSimpRing (prodRing intRing intRing))),
      (∀ n, ff.mapAB.level n = diagRingHom intRing) ∧
      ff.pi0A = intRing ∧ ff.pi0B = prodRing intRing intRing ∧
      Nonempty (CotangentDescentData ff) := by
  let ff : FaithfullyFlatSCR (constSimpRing intRing) (constSimpRing intRing)
      (constSimpRing (prodRing intRing intRing)) :=
    { fromR_A := { level := fun _ => ringHomId intRing, comm_face := fun _ _ _ => rfl, comm_deg := fun _ _ _ => rfl }
      fromR_B := { level := fun _ => diagRingHom intRing, comm_face := fun _ _ _ => rfl, comm_deg := fun _ _ _ => rfl }
      mapAB := { level := fun _ => diagRingHom intRing, comm_face := fun _ _ _ => rfl, comm_deg := fun _ _ _ => rfl }
      compat := fun _ _ => rfl
      pi0A := intRing
      pi0B := prodRing intRing intRing
      pi0Map := diagRingHom intRing
      pi0Map_ff := diagInt_isFaithfullyFlat }
  let D : CotangentDescentData ff :=
    { wedgeA := fun _ => zeroChain intRing
      wedgeB := fun _ => zeroBicomplex intRing
      augWedge := fun _ => zeroAugBicomplex intRing
      augWedge_aug := fun _ => rfl
      augWedge_bi := fun _ => rfl
      flatPiece := fun _ => zeroAugBicomplex intRing
      flatPiece_aug := fun _ => rfl
      relPiece := fun _ _ => zeroBicomplex intRing
      filt := fun _ _ => zeroBicomplex intRing
      filt_zero := fun _ => rfl
      filt_top := fun _ => rfl
      filt_ses := fun _ _ _ => zeroBicomplexSES intRing
      filt_aug := fun _ _ _ => { f := fun _ => zeroLinMap (zeroMod intRing) (zeroMod intRing), comm := fun _ _ => rfl }
      filt_aug_zero := fun _ _ _ => rfl
      filt_aug_top := fun _ _ _ => rfl
      filt_aug_compat := fun _ _ _ _ _ => rfl
      flatH := fun _ _ => zeroAugCosimp intRing
      flatH_split := fun _ _ => ⟨splitBaseChangeZeroAugCosimp (diagRingHom intRing)⟩
      flatH_exact_imp := fun _ _ _ =>
        ⟨fun a _ _ => ⟨PUnit.unit, by cases a; rfl⟩,
         fun _ _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩,
         fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩⟩
      relH := fun _ _ _ => zeroAugCosimp intRing
      relH_aug_zero := fun _ _ _ => rfl
      relH_split := fun _ _ _ _ => ⟨splitBaseChangeZeroAugCosimp (diagRingHom intRing)⟩
      relH_exact_imp := fun _ _ _ _ _ =>
        ⟨fun x _ _ => ⟨PUnit.unit, by cases x; rfl⟩,
         fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩⟩ }
  exact ⟨ff, fun _ => rfl, rfl, rfl, ⟨D⟩⟩

end OMA.S_mo_327189

/-- Top-level solution proving `OMA.S_mo_327189.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_327189.main :=
  ⟨fun _ X hsp => OMA.S_mo_327189.part1_split_exact X hsp,
   fun _ _ f hff X hsp => OMA.S_mo_327189.part2_ff_descent f hff X hsp,
   fun _ C hC k => OMA.S_mo_327189.part3a_tot_acyclic C hC k,
   fun _ X hX k => OMA.S_mo_327189.part3b_aug_tot_qiso X hX k,
   fun _ _ _ ff D => OMA.S_mo_327189.part4_cotangent_descent ff D,
   OMA.S_mo_327189.part5_nonvacuity⟩
