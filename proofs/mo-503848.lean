import OMAStatements.S_mo_503848

namespace OMA.S_mo_503848

/-! ## Section 1: Module, Finite Sum, and Simplicial Alternating-Sum Toolkit -/

private theorem mod_add_zero {k : CommRingData} (M : ModData k) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_neg_add_cancel {k : CommRingData} (M : ModData k) (x : M.Carrier) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem mod_zero_eq_add_self {k : CommRingData} (M : ModData k) (x : M.Carrier)
    (h : M.add x x = x) : x = M.zero := by
  have h1 := congrArg (fun t => M.add t (M.neg x)) h
  rw [M.add_assoc, M.add_neg, mod_add_zero] at h1
  exact h1

private theorem mod_neg_unique {k : CommRingData} (M : ModData k) (x y : M.Carrier)
    (h : M.add x y = M.zero) : y = M.neg x := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, mod_neg_add_cancel, M.zero_add, mod_add_zero] at h1
  exact h1

private theorem mod_neg_zero {k : CommRingData} (M : ModData k) :
    M.neg M.zero = M.zero :=
  (mod_neg_unique M M.zero M.zero (M.zero_add M.zero)).symm

private theorem mod_neg_neg {k : CommRingData} (M : ModData k) (x : M.Carrier) :
    M.neg (M.neg x) = x :=
  (mod_neg_unique M (M.neg x) x (mod_neg_add_cancel M x)).symm

private theorem mod_neg_add {k : CommRingData} (M : ModData k) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply mod_neg_unique
  calc
    M.add (M.add x y) (M.add (M.neg x) (M.neg y))
      = M.add x (M.add y (M.add (M.neg x) (M.neg y))) := M.add_assoc _ _ _
    _ = M.add x (M.add (M.neg x) (M.add y (M.neg y))) := by
        rw [← M.add_assoc y (M.neg x), M.add_comm y (M.neg x), M.add_assoc]
    _ = M.add x (M.add (M.neg x) M.zero) := by rw [M.add_neg]
    _ = M.add x (M.neg x) := by rw [mod_add_zero]
    _ = M.zero := M.add_neg x

private theorem mod_smul_zero {k : CommRingData} (M : ModData k) (r : k.Carrier) :
    M.smul r M.zero = M.zero := by
  apply mod_zero_eq_add_self
  rw [← M.smul_add, M.zero_add]

private theorem mod_smul_neg {k : CommRingData} (M : ModData k) (r : k.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_neg_unique
  rw [← M.smul_add, M.add_neg, mod_smul_zero]

private theorem mod_sub_self {k : CommRingData} (M : ModData k) (x : M.Carrier) :
    M.sub x x = M.zero :=
  M.add_neg x

private theorem mod_sub_zero {k : CommRingData} (M : ModData k) (x : M.Carrier) :
    M.sub x M.zero = x := by
  change M.add x (M.neg M.zero) = x
  rw [mod_neg_zero, mod_add_zero]

private theorem mod_eq_of_sub_eq_zero {k : CommRingData} (M : ModData k) (x y : M.Carrier)
    (h : M.sub x y = M.zero) : x = y := by
  have h1 := congrArg (fun t => M.add t y) h
  change M.add (M.add x (M.neg y)) y = M.add M.zero y at h1
  rw [M.add_assoc, mod_neg_add_cancel, mod_add_zero, M.zero_add] at h1
  exact h1

private theorem mod_add_sub_cancel {k : CommRingData} (M : ModData k) (x y : M.Carrier) :
    M.add (M.sub x y) y = x := by
  change M.add (M.add x (M.neg y)) y = x
  rw [M.add_assoc, mod_neg_add_cancel, mod_add_zero]

private theorem mod_add_four {k : CommRingData} (M : ModData k) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private theorem linMap_zero {k : CommRingData} {M N : ModData k} (f : LinMap M N) :
    f.toFun M.zero = N.zero := by
  apply mod_zero_eq_add_self
  rw [← f.map_add, M.zero_add]

private theorem linMap_neg {k : CommRingData} {M N : ModData k} (f : LinMap M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_neg_unique
  rw [← f.map_add, M.add_neg, linMap_zero]

private theorem linMap_sub {k : CommRingData} {M N : ModData k} (f : LinMap M N) (x y : M.Carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  change f.toFun (M.add x (M.neg y)) = N.add (f.toFun x) (N.neg (f.toFun y))
  rw [f.map_add, linMap_neg]

private theorem signSmul_zero {k : CommRingData} (M : ModData k) (n : Nat) :
    M.signSmul n M.zero = M.zero := by
  unfold ModData.signSmul
  split
  · rfl
  · exact mod_neg_zero M

private theorem signSmul_add {k : CommRingData} (M : ModData k) (n : Nat) (x y : M.Carrier) :
    M.signSmul n (M.add x y) = M.add (M.signSmul n x) (M.signSmul n y) := by
  unfold ModData.signSmul
  split
  · rfl
  · exact mod_neg_add M x y

private theorem signSmul_neg {k : CommRingData} (M : ModData k) (n : Nat) (x : M.Carrier) :
    M.signSmul n (M.neg x) = M.neg (M.signSmul n x) := by
  unfold ModData.signSmul
  split
  · rfl
  · rfl

private theorem signSmul_smul {k : CommRingData} (M : ModData k) (n : Nat) (r : k.Carrier) (x : M.Carrier) :
    M.signSmul n (M.smul r x) = M.smul r (M.signSmul n x) := by
  unfold ModData.signSmul
  split
  · rfl
  · exact (mod_smul_neg M r x).symm

private theorem signSmul_succ {k : CommRingData} (M : ModData k) (n : Nat) (x : M.Carrier) :
    M.signSmul (n + 1) x = M.neg (M.signSmul n x) := by
  unfold ModData.signSmul
  by_cases h : n % 2 = 0
  · have h1 : ¬ (n + 1) % 2 = 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, mod_neg_neg]

private theorem signSmul_add_nat {k : CommRingData} (M : ModData k) (a b : Nat) (x : M.Carrier) :
    M.signSmul (a + b) x = M.signSmul a (M.signSmul b x) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, ModData.signSmul, Nat.zero_mod, ↓reduceIte]
  | succ a ih =>
    rw [Nat.succ_add, signSmul_succ, signSmul_succ, ih]

private theorem linMap_signSmul {k : CommRingData} {M N : ModData k} (f : LinMap M N) (n : Nat) (x : M.Carrier) :
    f.toFun (M.signSmul n x) = N.signSmul n (f.toFun x) := by
  unfold ModData.signSmul
  split
  · rfl
  · exact linMap_neg f x

private theorem finSum_congr {k : CommRingData} (M : ModData k) {n : Nat}
    (f g : Fin n → M.Carrier) (h : ∀ i, f i = g i) :
    M.finSum n f = M.finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ModData.finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum_zero {k : CommRingData} (M : ModData k) (n : Nat) :
    M.finSum n (fun _ => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ModData.finSum]
    rw [ih, M.zero_add]

private theorem finSum_add {k : CommRingData} (M : ModData k) (n : Nat) (f g : Fin n → M.Carrier) :
    M.finSum n (fun i => M.add (f i) (g i)) = M.add (M.finSum n f) (M.finSum n g) := by
  induction n with
  | zero => exact (M.zero_add M.zero).symm
  | succ n ih =>
    simp only [ModData.finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), mod_add_four]

private theorem finSum_neg {k : CommRingData} (M : ModData k) (n : Nat) (f : Fin n → M.Carrier) :
    M.finSum n (fun i => M.neg (f i)) = M.neg (M.finSum n f) := by
  induction n with
  | zero => exact (mod_neg_zero M).symm
  | succ n ih =>
    simp only [ModData.finSum]
    rw [ih (fun i => f i.castSucc), mod_neg_add]

private theorem finSum_smul {k : CommRingData} (M : ModData k) (n : Nat) (r : k.Carrier) (f : Fin n → M.Carrier) :
    M.finSum n (fun i => M.smul r (f i)) = M.smul r (M.finSum n f) := by
  induction n with
  | zero => exact (mod_smul_zero M r).symm
  | succ n ih =>
    simp only [ModData.finSum]
    rw [ih (fun i => f i.castSucc), M.smul_add]

private theorem finSum_signSmul {k : CommRingData} (M : ModData k) (n m : Nat) (f : Fin n → M.Carrier) :
    M.finSum n (fun i => M.signSmul m (f i)) = M.signSmul m (M.finSum n f) := by
  unfold ModData.signSmul
  split
  · rfl
  · exact finSum_neg M n f

private theorem linMap_finSum {k : CommRingData} {M N : ModData k} (φ : LinMap M N)
    (n : Nat) (f : Fin n → M.Carrier) :
    φ.toFun (M.finSum n f) = N.finSum n (fun i => φ.toFun (f i)) := by
  induction n with
  | zero => exact linMap_zero φ
  | succ n ih =>
    simp only [ModData.finSum]
    rw [φ.map_add, ih (fun i => f i.castSucc)]

private theorem finSum_succ {k : CommRingData} (M : ModData k) (n : Nat) (f : Fin (n + 1) → M.Carrier) :
    M.finSum (n + 1) f = M.add (M.finSum n (fun i => f i.castSucc)) (f (Fin.last n)) := rfl

private theorem finSum_succ_zero {k : CommRingData} (M : ModData k) (n : Nat) (f : Fin (n + 1) → M.Carrier) :
    M.finSum (n + 1) f = M.add (f 0) (M.finSum n (fun i => f i.succ)) := by
  induction n with
  | zero =>
    simp only [ModData.finSum]
    rw [M.zero_add, mod_add_zero]
    rfl
  | succ n ih =>
    rw [finSum_succ, ih (fun i => f i.castSucc), M.add_assoc]
    rfl

private theorem finSum_swap {k : CommRingData} (M : ModData k) (m n : Nat)
    (f : Fin m → Fin n → M.Carrier) :
    M.finSum m (fun i => M.finSum n (fun j => f i j)) =
      M.finSum n (fun j => M.finSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero M n).symm
  | succ m ih =>
    simp only [ModData.finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

/-- **Simplicial Master Lemma**: if `F : Fin (N + 2) → Fin (N + 1) → M` satisfies the simplicial
    identity `F j.succ i = F i.castSucc j` for all `i ≤ j`, then
    `∑_{i : Fin (N+1)} ∑_{j : Fin (N+2)} (-1)^{i+j} F j i = 0`. -/
private theorem simplicial_double_sum_zero {k : CommRingData} (M : ModData k) (N : Nat)
    (F : Fin (N + 2) → Fin (N + 1) → M.Carrier)
    (hsimp : ∀ (i j : Fin (N + 1)), i.val ≤ j.val → F j.succ i = F i.castSucc j) :
    M.finSum (N + 1) (fun i => M.finSum (N + 2) (fun j => M.signSmul (i.val + j.val) (F j i))) = M.zero := by
  -- Split each term into upper (`i < j`) and lower (`j ≤ i`) parts.
  let U : Fin (N + 1) → Fin (N + 1) → M.Carrier := fun i j =>
    if i.val ≤ j.val then M.signSmul (i.val + j.val + 1) (F j.succ i) else M.zero
  let L : Fin (N + 1) → Fin (N + 1) → M.Carrier := fun i j =>
    if j.val ≤ i.val then M.signSmul (i.val + j.val) (F j.castSucc i) else M.zero
  have hrow : ∀ i : Fin (N + 1),
      M.finSum (N + 2) (fun j => M.signSmul (i.val + j.val) (F j i)) =
        M.add (M.finSum (N + 1) (fun j => U i j)) (M.finSum (N + 1) (fun j => L i j)) := by
    intro i
    -- Split `finSum (N + 2)` at `i`? Even simpler: prove for every `m ≤ N + 1` by induction on `m`!
    have hsplit : ∀ (m : Nat) (hm : m ≤ N + 1),
        M.finSum (m + 1) (fun j : Fin (m + 1) =>
          M.signSmul (i.val + j.val) (F ⟨j.val, by omega⟩ i)) =
        M.add
          (M.finSum m (fun j : Fin m =>
            if i.val ≤ j.val then M.signSmul (i.val + j.val + 1) (F ⟨j.val + 1, by omega⟩ i) else M.zero))
          (M.finSum (m + 1) (fun j : Fin (m + 1) =>
            if j.val ≤ i.val then M.signSmul (i.val + j.val) (F ⟨j.val, by omega⟩ i) else M.zero)) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [ModData.finSum, M.zero_add]
        have h0 : (0 : Nat) ≤ i.val := Nat.zero_le _
        simp [h0]
      | succ m ih =>
        intro hm
        have hm' : m ≤ N + 1 := by omega
        change M.add
          (M.finSum (m + 1) (fun j : Fin (m + 1) =>
            M.signSmul (i.val + j.val) (F ⟨j.val, by omega⟩ i)))
          (M.signSmul (i.val + (m + 1)) (F ⟨m + 1, by omega⟩ i)) =
          M.add
            (M.add (M.finSum m (fun j : Fin m =>
              if i.val ≤ j.val then M.signSmul (i.val + j.val + 1) (F ⟨j.val + 1, by omega⟩ i) else M.zero))
              (if i.val ≤ m then M.signSmul (i.val + m + 1) (F ⟨m + 1, by omega⟩ i) else M.zero))
            (M.add (M.finSum (m + 1) (fun j : Fin (m + 1) =>
              if j.val ≤ i.val then M.signSmul (i.val + j.val) (F ⟨j.val, by omega⟩ i) else M.zero))
              (if m + 1 ≤ i.val then M.signSmul (i.val + (m + 1)) (F ⟨m + 1, by omega⟩ i) else M.zero))
        rw [ih hm']
        by_cases hle : i.val ≤ m
        · have hnot : ¬ (m + 1 ≤ i.val) := by omega
          simp only [if_pos hle, if_neg hnot, mod_add_zero]
          rw [M.add_assoc, M.add_comm (M.finSum (m + 1) _) (M.signSmul _ _), ← M.add_assoc]
          simp only [Nat.add_assoc]
        · have hlt : m + 1 ≤ i.val := by omega
          simp only [if_neg hle, if_pos hlt, mod_add_zero]
          rw [M.add_assoc]
    have hfull := hsplit (N + 1) (Nat.le_refl _)
    rw [finSum_succ M (N + 1) (fun j : Fin (N + 2) =>
      if j.val ≤ i.val then M.signSmul (i.val + j.val) (F ⟨j.val, by omega⟩ i) else M.zero)] at hfull
    have hnot : ¬ ((Fin.last (N + 1)).val ≤ i.val) := by simp
    rw [if_neg hnot, mod_add_zero] at hfull
    have hlhs :
        M.finSum (N + 2) (fun j => M.signSmul (i.val + j.val) (F j i)) =
        M.finSum (N + 2) (fun j : Fin (N + 2) => M.signSmul (i.val + j.val) (F ⟨j.val, by omega⟩ i)) := by
      apply finSum_congr; intro j; rfl
    rw [hlhs, hfull]
    rfl
  rw [finSum_congr M _ _ hrow, finSum_add, finSum_swap M (N + 1) (N + 1) L, ← finSum_add]
  refine Eq.trans (b := M.finSum (N + 1) (fun _ => M.zero)) ?_ (finSum_zero M (N + 1))
  apply finSum_congr; intro i
  rw [← finSum_add]
  refine Eq.trans (b := M.finSum (N + 1) (fun _ => M.zero)) ?_ (finSum_zero M (N + 1))
  apply finSum_congr; intro j
  dsimp only [U, L]
  by_cases hle : i.val ≤ j.val
  · rw [if_pos hle, if_pos hle, hsimp i j hle, signSmul_succ, Nat.add_comm j.val i.val, mod_neg_add_cancel]
  · rw [if_neg hle, if_neg hle, M.zero_add]

private theorem seq_zero_left {k : CommRingData} (A : LinearCat k) {x y z : A.Obj}
    (g : (A.hom y z).Carrier) : A.seq (A.hom x y).zero g = (A.hom x z).zero := by
  apply mod_zero_eq_add_self
  rw [← A.seq_add_left, (A.hom x y).zero_add]

private theorem seq_zero_right {k : CommRingData} (A : LinearCat k) {x y z : A.Obj}
    (f : (A.hom x y).Carrier) : A.seq f (A.hom y z).zero = (A.hom x z).zero := by
  apply mod_zero_eq_add_self
  rw [← A.seq_add_right, (A.hom y z).zero_add]

private theorem actL_zero_left {k : CommRingData} {A B : LinearCat k} (φ : Bimodule A B)
    {a₁ a₂ b} (m : (φ.hom a₂ b).Carrier) :
    φ.actL (A.hom a₁ a₂).zero m = (φ.hom a₁ b).zero := by
  apply mod_zero_eq_add_self
  rw [← φ.actL_add_left, (A.hom a₁ a₂).zero_add]

private theorem actR_zero_right {k : CommRingData} {A B : LinearCat k} (φ : Bimodule A B)
    {a b₁ b₂} (m : (φ.hom a b₁).Carrier) :
    φ.actR m (B.hom b₁ b₂).zero = (φ.hom a b₂).zero := by
  apply mod_zero_eq_add_self
  rw [← φ.actR_add_right, (B.hom b₁ b₂).zero_add]

/-! ## Section 2: Part 1 — Diagonal Bimodule Short Exact Sequence -/

private def bimodIota {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    BimoduleHom (extPhi A B φ) (diagBimodule (gluedCat A B φ)) where
  toMap x y :=
    match x, y with
    | Sum.inl a, Sum.inr b =>
      { toFun := fun m => m
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
    | Sum.inl a₁, Sum.inl a₂ => zeroLinMap (zeroMod k) (A.hom a₁ a₂)
    | Sum.inr _, Sum.inl _ => zeroLinMap (zeroMod k) (zeroMod k)
    | Sum.inr b₁, Sum.inr b₂ => zeroLinMap (zeroMod k) (B.hom b₁ b₂)
  map_actL {x₁ x₂ y} f m := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact (seq_zero_right A f).symm | exact (seq_zero_right B f).symm | exact (actR_zero_right φ f).symm
  map_actR {x y₁ y₂} m g := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact (seq_zero_left A g).symm | exact (seq_zero_left B g).symm | exact (actL_zero_left φ g).symm

private def bimodPi {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    BimoduleHom (diagBimodule (gluedCat A B φ)) (prodBimodule (extDiagA A B φ) (extDiagB A B φ)) where
  toMap x y :=
    match x, y with
    | Sum.inl a₁, Sum.inl a₂ =>
      { toFun := fun f => (f, ())
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
    | Sum.inr b₁, Sum.inr b₂ =>
      { toFun := fun f => ((), f)
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
    | Sum.inl _, Sum.inr _ => zeroLinMap _ _
    | Sum.inr _, Sum.inl _ => zeroLinMap _ _
  map_actL {x₁ x₂ y} f m := by
    cases x₁ <;> cases x₂ <;> cases y <;> rfl
  map_actR {x y₁ y₂} m g := by
    cases x <;> cases y₁ <;> cases y₂ <;> rfl

private theorem part1_bimodule_ses {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    let C := gluedCat A B φ
    ∃ (ι : BimoduleHom (extPhi A B φ) (diagBimodule C))
      (π : BimoduleHom (diagBimodule C) (prodBimodule (extDiagA A B φ) (extDiagB A B φ))),
      ∀ x y,
        (∀ u₁ u₂, (ι.toMap x y).toFun u₁ = (ι.toMap x y).toFun u₂ → u₁ = u₂) ∧
        (∀ w, ∃ v, (π.toMap x y).toFun v = w) ∧
        IsExactAt (ι.toMap x y) (π.toMap x y) := by
  refine ⟨bimodIota A B φ, bimodPi A B φ, ?_⟩
  intro x y
  cases x <;> cases y
  · refine ⟨fun u₁ u₂ _ => rfl, fun ⟨w, _⟩ => ⟨w, rfl⟩, fun _ => rfl, fun v hv => ⟨(), ?_⟩⟩
    exact (congrArg Prod.fst hv).symm
  · refine ⟨fun _ _ h => h, fun ⟨_, _⟩ => ⟨(φ.hom _ _).zero, rfl⟩, fun _ => rfl, fun v _ => ⟨v, rfl⟩⟩
  · refine ⟨fun _ _ _ => rfl, fun ⟨_, _⟩ => ⟨(), rfl⟩, fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  · refine ⟨fun _ _ _ => rfl, fun ⟨_, w⟩ => ⟨w, rfl⟩, fun _ => rfl, fun v hv => ⟨(), ?_⟩⟩
    exact (congrArg Prod.snd hv).symm

/-! ## Section 3: Part 2 — Hochschild Chains, Boundary `b² = 0`, and Homology Additivity -/

private theorem updateSlot_eq {k : CommRingData} {C : LinearCat k} {n : Nat} {x : Fin (n + 1) → C.Obj}
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (j : Fin n) (v : (C.hom (x j.castSucc) (x j.succ)).Carrier) :
    updateSlot f j v j = v := by
  simp [updateSlot]

private theorem updateSlot_ne {k : CommRingData} {C : LinearCat k} {n : Nat} {x : Fin (n + 1) → C.Obj}
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (j i : Fin n) (v : (C.hom (x j.castSucc) (x j.succ)).Carrier) (hne : i ≠ j) :
    updateSlot f j v i = f i := by
  simp [updateSlot, hne]

private theorem updateSlot_self {k : CommRingData} {C : LinearCat k} {n : Nat} {x : Fin (n + 1) → C.Obj}
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n) :
    updateSlot f j (f j) = f := by
  funext i
  by_cases h : i = j
  · subst h; simp [updateSlot]
  · simp [updateSlot, h]

private theorem chain_gen_zero_m {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 1) → C.Obj)
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) :
    Quot.mk (ChainRel C M n) (ChainExpr.gen x (M.hom _ _).zero f) = (HHChain C M n).zero := by
  apply mod_zero_eq_add_self (HHChain C M n)
  have h1 : (HHChain C M n).add
      (Quot.mk (ChainRel C M n) (ChainExpr.gen x (M.hom _ _).zero f))
      (Quot.mk (ChainRel C M n) (ChainExpr.gen x (M.hom _ _).zero f)) =
      Quot.mk (ChainRel C M n) (ChainExpr.gen x ((M.hom _ _).add (M.hom _ _).zero (M.hom _ _).zero) f) :=
    (Quot.sound (ChainRel.gen_add_m x (M.hom _ _).zero (M.hom _ _).zero f)).symm
  rw [(M.hom _ _).zero_add] at h1
  exact h1

private theorem chain_gen_zero_f {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 1) → C.Obj) (m : (M.hom (x (Fin.last n)) (x 0)).Carrier)
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n) :
    Quot.mk (ChainRel C M n) (ChainExpr.gen x m (updateSlot f j (C.hom _ _).zero)) = (HHChain C M n).zero := by
  apply mod_zero_eq_add_self (HHChain C M n)
  have h1 : (HHChain C M n).add
      (Quot.mk (ChainRel C M n) (ChainExpr.gen x m (updateSlot f j (C.hom _ _).zero)))
      (Quot.mk (ChainRel C M n) (ChainExpr.gen x m (updateSlot f j (C.hom _ _).zero))) =
      Quot.mk (ChainRel C M n) (ChainExpr.gen x m (updateSlot f j ((C.hom _ _).add (C.hom _ _).zero (C.hom _ _).zero))) :=
    (Quot.sound (ChainRel.gen_add_f x m f j (C.hom _ _).zero (C.hom _ _).zero)).symm
  rw [(C.hom _ _).zero_add] at h1
  exact h1

private theorem chain_gen_zero_at {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 1) → C.Obj) (m : (M.hom (x (Fin.last n)) (x 0)).Carrier)
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (j : Fin n) (hj : f j = (C.hom _ _).zero) :
    Quot.mk (ChainRel C M n) (ChainExpr.gen x m f) = (HHChain C M n).zero := by
  have hf : f = updateSlot f j (C.hom _ _).zero := by
    rw [← hj, updateSlot_self]
  rw [hf]
  exact chain_gen_zero_f C M n x m f j

private def hhChainEval {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (N : ModData k)
    (F : (x : Fin (n + 1) → C.Obj) →
         (M.hom (x (Fin.last n)) (x 0)).Carrier →
         ((i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) → N.Carrier) :
    ChainExpr C M n → N.Carrier
  | .zero => N.zero
  | .gen x m f => F x m f
  | .add a b => N.add (hhChainEval C M n N F a) (hhChainEval C M n N F b)
  | .neg a => N.neg (hhChainEval C M n N F a)
  | .smul r a => N.smul r (hhChainEval C M n N F a)

/-- Universal property of `HHChain C M n`: any multilinear map on generators lifts to a `LinMap`. -/
private def liftHHChain {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (N : ModData k)
    (F : (x : Fin (n + 1) → C.Obj) →
         (M.hom (x (Fin.last n)) (x 0)).Carrier →
         ((i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) → N.Carrier)
    (hadd_m : ∀ x m₁ m₂ f, F x ((M.hom _ _).add m₁ m₂) f = N.add (F x m₁ f) (F x m₂ f))
    (hsmul_m : ∀ x r m f, F x ((M.hom _ _).smul r m) f = N.smul r (F x m f))
    (hadd_f : ∀ x m f j v₁ v₂,
      F x m (updateSlot f j ((C.hom _ _).add v₁ v₂)) =
        N.add (F x m (updateSlot f j v₁)) (F x m (updateSlot f j v₂)))
    (hsmul_f : ∀ x m f j r v,
      F x m (updateSlot f j ((C.hom _ _).smul r v)) =
        N.smul r (F x m (updateSlot f j v))) :
    LinMap (HHChain C M n) N :=
  have hrel : ∀ a b, ChainRel C M n a b → hhChainEval C M n N F a = hhChainEval C M n N F b := by
    intro a b h
    induction h with
    | add_assoc a b c => exact N.add_assoc _ _ _
    | add_comm a b => exact N.add_comm _ _
    | zero_add a => exact N.zero_add _
    | add_neg a => exact N.add_neg _
    | smul_add r a b => exact N.smul_add r _ _
    | add_smul r s a => exact N.add_smul r s _
    | mul_smul r s a => exact N.mul_smul r s _
    | one_smul a => exact N.one_smul _
    | cong_add_left b _ ih => exact congrArg (fun t => N.add t _) ih
    | cong_add_right a _ ih => exact congrArg (N.add _) ih
    | cong_neg _ ih => exact congrArg N.neg ih
    | cong_smul r _ ih => exact congrArg (N.smul r) ih
    | gen_add_m x m₁ m₂ f => exact hadd_m x m₁ m₂ f
    | gen_smul_m x r m f => exact hsmul_m x r m f
    | gen_add_f x m f j v₁ v₂ => exact hadd_f x m f j v₁ v₂
    | gen_smul_f x m f j r v => exact hsmul_f x m f j r v
  { toFun := Quot.lift (hhChainEval C M n N F) hrel
    map_add := fun a b => by
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b => rfl
    map_smul := fun r a => by
      induction a using Quot.ind with | _ a => rfl }

private def hhMk {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (e : ChainExpr C M n) : (HHChain C M n).Carrier :=
  Quot.mk (ChainRel C M n) e

private theorem hhChain_ind {k : CommRingData} {C : LinearCat k} {M : Bimodule C C} {n : Nat}
    {P : (HHChain C M n).Carrier → Prop}
    (hzero : P (HHChain C M n).zero)
    (hgen : ∀ x m f, P (hhMk C M n (ChainExpr.gen x m f)))
    (hadd : ∀ a b, P a → P b → P ((HHChain C M n).add a b))
    (hneg : ∀ a, P a → P ((HHChain C M n).neg a))
    (hsmul : ∀ r a, P a → P ((HHChain C M n).smul r a))
    (c : (HHChain C M n).Carrier) : P c := by
  induction c using Quot.ind with | _ e =>
  induction e with
  | zero => exact hzero
  | gen x m f => exact hgen x m f
  | add a b iha ihb => exact hadd (hhMk C M n a) (hhMk C M n b) iha ihb
  | neg a iha => exact hneg (hhMk C M n a) iha
  | smul r a iha => exact hsmul r (hhMk C M n a) iha

private theorem hom_eq_zero_of_eq {k : CommRingData} {α : Type} (H : α → α → ModData k)
    {x y x' y' : α} (hx : x = x') (hy : y = y')
    (hzero : ∀ v : (H x' y').Carrier, v = (H x' y').zero)
    (v : (H x y).Carrier) : v = (H x y).zero := by
  subst hx; subst hy; exact hzero v

private theorem castBi_add {k : CommRingData} {α : Type} (H : α → α → ModData k)
    {x₁ x₂ y₁ y₂ : α} (hx : x₁ = x₂) (hy : y₁ = y₂) (v₁ v₂ : (H x₁ y₁).Carrier) :
    castBi (fun a b => (H a b).Carrier) hx hy ((H x₁ y₁).add v₁ v₂) =
      (H x₂ y₂).add (castBi (fun a b => (H a b).Carrier) hx hy v₁)
                    (castBi (fun a b => (H a b).Carrier) hx hy v₂) := by
  subst hx; subst hy; rfl

private theorem castBi_smul {k : CommRingData} {α : Type} (H : α → α → ModData k)
    {x₁ x₂ y₁ y₂ : α} (hx : x₁ = x₂) (hy : y₁ = y₂) (r : k.Carrier) (v : (H x₁ y₁).Carrier) :
    castBi (fun a b => (H a b).Carrier) hx hy ((H x₁ y₁).smul r v) =
      (H x₂ y₂).smul r (castBi (fun a b => (H a b).Carrier) hx hy v) := by
  subst hx; subst hy; rfl

private theorem chainFace0_add_m {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (m₁ m₂ : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier) (f) :
    chainFace0 C M n x ((M.hom _ _).add m₁ m₂) f =
      (HHChain C M n).add (chainFace0 C M n x m₁ f) (chainFace0 C M n x m₂ f) := by
  simp only [chainFace0]
  rw [M.actR_add_left m₁ m₂ (f 0)]
  exact Quot.sound (ChainRel.gen_add_m _ _ _ _)

private theorem chainFace0_smul_m {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (r : k.Carrier) (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier) (f) :
    chainFace0 C M n x ((M.hom _ _).smul r m) f =
      (HHChain C M n).smul r (chainFace0 C M n x m f) := by
  simp only [chainFace0]
  rw [M.actR_smul_left r m (f 0)]
  exact Quot.sound (ChainRel.gen_smul_m _ _ _ _)

private theorem chainFace0_add_f {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (m) (f) (j : Fin (n + 1)) (v₁ v₂) :
    chainFace0 C M n x m (updateSlot f j ((C.hom _ _).add v₁ v₂)) =
      (HHChain C M n).add (chainFace0 C M n x m (updateSlot f j v₁))
                          (chainFace0 C M n x m (updateSlot f j v₂)) := by
  revert v₁ v₂
  refine Fin.cases ?_ ?_ j
  · intro v₁ v₂
    have h1 : (fun i : Fin n => updateSlot f 0 ((C.hom _ _).add v₁ v₂) i.succ) = fun (i : Fin n) => f i.succ := by
      funext i; exact updateSlot_ne f 0 i.succ _ (Fin.succ_ne_zero i)
    have h2 : (fun i : Fin n => updateSlot f 0 v₁ i.succ) = fun (i : Fin n) => f i.succ := by
      funext i; exact updateSlot_ne f 0 i.succ _ (Fin.succ_ne_zero i)
    have h3 : (fun i : Fin n => updateSlot f 0 v₂ i.succ) = fun (i : Fin n) => f i.succ := by
      funext i; exact updateSlot_ne f 0 i.succ _ (Fin.succ_ne_zero i)
    simp only [chainFace0, updateSlot_eq, h1, h2, h3]
    exact Eq.trans (congrArg (fun u => Quot.mk (ChainRel C M n) (ChainExpr.gen (fun i => x i.succ) u (fun i => f i.succ))) (M.actR_add_right m v₁ v₂))
      (Quot.sound (ChainRel.gen_add_m (fun i => x i.succ) (M.actR m v₁) (M.actR m v₂) (fun i => f i.succ)))
  · intro j' v₁ v₂
    have h0a : updateSlot f j'.succ ((C.hom _ _).add v₁ v₂) 0 = f 0 :=
      updateSlot_ne f j'.succ 0 _ (Fin.succ_ne_zero j').symm
    have h01 : updateSlot f j'.succ v₁ 0 = f 0 :=
      updateSlot_ne f j'.succ 0 _ (Fin.succ_ne_zero j').symm
    have h02 : updateSlot f j'.succ v₂ 0 = f 0 :=
      updateSlot_ne f j'.succ 0 _ (Fin.succ_ne_zero j').symm
    have htail : ∀ (w : (C.hom (x j'.succ.castSucc) (x j'.succ.succ)).Carrier),
        (fun i : Fin n => updateSlot f j'.succ w i.succ) =
        @updateSlot k C n (fun i => x i.succ) (fun i => f i.succ) j' w := by
      intro w; funext i
      by_cases h : i = j'
      · subst h; simp [updateSlot]
      · have hne : i.succ ≠ j'.succ := fun hs => h (Fin.succ_inj.mp hs)
        simp [updateSlot, h, hne]
    simp only [chainFace0, h0a, h01, h02, htail]
    exact Quot.sound (ChainRel.gen_add_f (fun i => x i.succ) (M.actR m (f 0)) (fun i => f i.succ) j' v₁ v₂)

private theorem chainFace0_smul_f {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (m) (f) (j : Fin (n + 1)) (r) (v) :
    chainFace0 C M n x m (updateSlot f j ((C.hom _ _).smul r v)) =
      (HHChain C M n).smul r (chainFace0 C M n x m (updateSlot f j v)) := by
  revert v
  refine Fin.cases ?_ ?_ j
  · intro v
    have h1 : (fun i : Fin n => updateSlot f 0 ((C.hom _ _).smul r v) i.succ) = fun (i : Fin n) => f i.succ := by
      funext i; exact updateSlot_ne f 0 i.succ _ (Fin.succ_ne_zero i)
    have h2 : (fun i : Fin n => updateSlot f 0 v i.succ) = fun (i : Fin n) => f i.succ := by
      funext i; exact updateSlot_ne f 0 i.succ _ (Fin.succ_ne_zero i)
    simp only [chainFace0, updateSlot_eq, h1, h2]
    exact Eq.trans (congrArg (fun u => Quot.mk (ChainRel C M n) (ChainExpr.gen (fun i => x i.succ) u (fun i => f i.succ))) (M.actR_smul_right r m v))
      (Quot.sound (ChainRel.gen_smul_m (fun i => x i.succ) r (M.actR m v) (fun i => f i.succ)))
  · intro j' v
    have h0a : updateSlot f j'.succ ((C.hom _ _).smul r v) 0 = f 0 :=
      updateSlot_ne f j'.succ 0 _ (Fin.succ_ne_zero j').symm
    have h01 : updateSlot f j'.succ v 0 = f 0 :=
      updateSlot_ne f j'.succ 0 _ (Fin.succ_ne_zero j').symm
    have htail : ∀ (w : (C.hom (x j'.succ.castSucc) (x j'.succ.succ)).Carrier),
        (fun i : Fin n => updateSlot f j'.succ w i.succ) =
        @updateSlot k C n (fun i => x i.succ) (fun i => f i.succ) j' w := by
      intro w; funext i
      by_cases h : i = j'
      · subst h; simp [updateSlot]
      · have hne : i.succ ≠ j'.succ := fun hs => h (Fin.succ_inj.mp hs)
        simp [updateSlot, h, hne]
    simp only [chainFace0, h0a, h01, htail]
    exact Quot.sound (ChainRel.gen_smul_f (fun i => x i.succ) (M.actR m (f 0)) (fun i => f i.succ) j' r v)

private theorem chainFaceLast_add_m {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (m₁ m₂ : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier) (f) :
    chainFaceLast C M n x ((M.hom _ _).add m₁ m₂) f =
      (HHChain C M n).add (chainFaceLast C M n x m₁ f) (chainFaceLast C M n x m₂ f) := by
  exact Eq.trans (congrArg (fun u => Quot.mk (ChainRel C M n) (ChainExpr.gen (fun i => x i.castSucc) u (fun i => f i.castSucc))) (M.actL_add_right (f (Fin.last n)) m₁ m₂))
    (Quot.sound (ChainRel.gen_add_m (fun i => x i.castSucc) (M.actL (f (Fin.last n)) m₁) (M.actL (f (Fin.last n)) m₂) (fun i => f i.castSucc)))

private theorem chainFaceLast_smul_m {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (r : k.Carrier) (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier) (f) :
    chainFaceLast C M n x ((M.hom _ _).smul r m) f =
      (HHChain C M n).smul r (chainFaceLast C M n x m f) := by
  exact Eq.trans (congrArg (fun u => Quot.mk (ChainRel C M n) (ChainExpr.gen (fun i => x i.castSucc) u (fun i => f i.castSucc))) (M.actL_smul_right r (f (Fin.last n)) m))
    (Quot.sound (ChainRel.gen_smul_m (fun i => x i.castSucc) r (M.actL (f (Fin.last n)) m) (fun i => f i.castSucc)))

private theorem chainFaceLast_add_f {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (m) (f) (j : Fin (n + 1)) (v₁ v₂) :
    chainFaceLast C M n x m (updateSlot f j ((C.hom _ _).add v₁ v₂)) =
      (HHChain C M n).add (chainFaceLast C M n x m (updateSlot f j v₁))
                          (chainFaceLast C M n x m (updateSlot f j v₂)) := by
  revert v₁ v₂
  refine Fin.lastCases ?_ ?_ j
  · intro v₁ v₂
    have h1 : (fun i : Fin n => updateSlot f (Fin.last n) ((C.hom _ _).add v₁ v₂) i.castSucc) = fun (i : Fin n) => f i.castSucc := by
      funext i; exact updateSlot_ne f (Fin.last n) i.castSucc _ (Fin.ne_of_lt i.castSucc_lt_last)
    have h2 : (fun i : Fin n => updateSlot f (Fin.last n) v₁ i.castSucc) = fun (i : Fin n) => f i.castSucc := by
      funext i; exact updateSlot_ne f (Fin.last n) i.castSucc _ (Fin.ne_of_lt i.castSucc_lt_last)
    have h3 : (fun i : Fin n => updateSlot f (Fin.last n) v₂ i.castSucc) = fun (i : Fin n) => f i.castSucc := by
      funext i; exact updateSlot_ne f (Fin.last n) i.castSucc _ (Fin.ne_of_lt i.castSucc_lt_last)
    simp only [chainFaceLast, updateSlot_eq, h1, h2, h3]
    exact Eq.trans (congrArg (fun u => Quot.mk (ChainRel C M n) (ChainExpr.gen (fun i => x i.castSucc) u (fun i => f i.castSucc))) (M.actL_add_left v₁ v₂ m))
      (Quot.sound (ChainRel.gen_add_m (fun i => x i.castSucc) (M.actL v₁ m) (M.actL v₂ m) (fun i => f i.castSucc)))
  · intro j' v₁ v₂
    have hneL : Fin.last n ≠ j'.castSucc := (Fin.ne_of_lt j'.castSucc_lt_last).symm
    have hLa : updateSlot f j'.castSucc ((C.hom _ _).add v₁ v₂) (Fin.last n) = f (Fin.last n) :=
      updateSlot_ne f j'.castSucc (Fin.last n) _ hneL
    have hL1 : updateSlot f j'.castSucc v₁ (Fin.last n) = f (Fin.last n) :=
      updateSlot_ne f j'.castSucc (Fin.last n) _ hneL
    have hL2 : updateSlot f j'.castSucc v₂ (Fin.last n) = f (Fin.last n) :=
      updateSlot_ne f j'.castSucc (Fin.last n) _ hneL
    have hinit : ∀ (w : (C.hom (x j'.castSucc.castSucc) (x j'.castSucc.succ)).Carrier),
        (fun i : Fin n => updateSlot f j'.castSucc w i.castSucc) =
        @updateSlot k C n (fun i => x i.castSucc) (fun i => f i.castSucc) j' w := by
      intro w; funext i
      by_cases h : i = j'
      · subst h; simp [updateSlot]
      · have hne : i.castSucc ≠ j'.castSucc := fun hs => h (Fin.castSucc_inj.mp hs)
        simp [updateSlot, h, hne]
    simp only [chainFaceLast, hLa, hL1, hL2, hinit]
    exact Quot.sound (ChainRel.gen_add_f (fun i => x i.castSucc) (M.actL (f (Fin.last n)) m) (fun i => f i.castSucc) j' v₁ v₂)

private theorem chainFaceLast_smul_f {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (m) (f) (j : Fin (n + 1)) (r) (v) :
    chainFaceLast C M n x m (updateSlot f j ((C.hom _ _).smul r v)) =
      (HHChain C M n).smul r (chainFaceLast C M n x m (updateSlot f j v)) := by
  revert v
  refine Fin.lastCases ?_ ?_ j
  · intro v
    have h1 : (fun i : Fin n => updateSlot f (Fin.last n) ((C.hom _ _).smul r v) i.castSucc) = fun (i : Fin n) => f i.castSucc := by
      funext i; exact updateSlot_ne f (Fin.last n) i.castSucc _ (Fin.ne_of_lt i.castSucc_lt_last)
    have h2 : (fun i : Fin n => updateSlot f (Fin.last n) v i.castSucc) = fun (i : Fin n) => f i.castSucc := by
      funext i; exact updateSlot_ne f (Fin.last n) i.castSucc _ (Fin.ne_of_lt i.castSucc_lt_last)
    simp only [chainFaceLast, updateSlot_eq, h1, h2]
    exact Eq.trans (congrArg (fun u => Quot.mk (ChainRel C M n) (ChainExpr.gen (fun i => x i.castSucc) u (fun i => f i.castSucc))) (M.actL_smul_left r v m))
      (Quot.sound (ChainRel.gen_smul_m (fun i => x i.castSucc) r (M.actL v m) (fun i => f i.castSucc)))
  · intro j' v
    have hneL : Fin.last n ≠ j'.castSucc := (Fin.ne_of_lt j'.castSucc_lt_last).symm
    have hLa : updateSlot f j'.castSucc ((C.hom _ _).smul r v) (Fin.last n) = f (Fin.last n) :=
      updateSlot_ne f j'.castSucc (Fin.last n) _ hneL
    have hL1 : updateSlot f j'.castSucc v (Fin.last n) = f (Fin.last n) :=
      updateSlot_ne f j'.castSucc (Fin.last n) _ hneL
    have hinit : ∀ (w : (C.hom (x j'.castSucc.castSucc) (x j'.castSucc.succ)).Carrier),
        (fun i : Fin n => updateSlot f j'.castSucc w i.castSucc) =
        @updateSlot k C n (fun i => x i.castSucc) (fun i => f i.castSucc) j' w := by
      intro w; funext i
      by_cases h : i = j'
      · subst h; simp [updateSlot]
      · have hne : i.castSucc ≠ j'.castSucc := fun hs => h (Fin.castSucc_inj.mp hs)
        simp [updateSlot, h, hne]
    simp only [chainFaceLast, hLa, hL1, hinit]
    exact Quot.sound (ChainRel.gen_smul_f (fun i => x i.castSucc) (M.actL (f (Fin.last n)) m) (fun i => f i.castSucc) j' r v)

/-- Helper to extract the compressed morphism tuple of `chainFaceInner` / `cochainFaceInner`. -/
private def compressMorphs {k : CommRingData} (C : LinearCat k) (n : Nat)
    (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (j : Fin n) :
    (i : Fin n) → (C.hom (dropObj x j.succ.castSucc i.castSucc) (dropObj x j.succ.castSucc i.succ)).Carrier :=
  fun i =>
    if hlt : i.val < j.val then
      have h1 : x i.castSucc.castSucc = dropObj x j.succ.castSucc i.castSucc := by
        change x i.castSucc.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]
      have h2 : x i.castSucc.succ = dropObj x j.succ.castSucc i.succ := by
        change x i.castSucc.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]; rfl
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (f i.castSucc)
    else if heq : i.val = j.val then
      have h1 : x j.castSucc.castSucc = dropObj x j.succ.castSucc i.castSucc := by
        change x j.castSucc.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]
        congr 1; exact Fin.ext heq.symm
      have h2 : x j.succ.succ = dropObj x j.succ.castSucc i.succ := by
        change x j.succ.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]
        congr 1; exact Fin.ext (by simp [heq])
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (C.seq (f j.castSucc) (f j.succ))
    else
      have h1 : x i.succ.castSucc = dropObj x j.succ.castSucc i.castSucc := by
        change x i.succ.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]; rfl
      have h2 : x i.succ.succ = dropObj x j.succ.castSucc i.succ := by
        change x i.succ.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (f i.succ)

private theorem compressMorphs_update_add {k : CommRingData} (C : LinearCat k) (n : Nat)
    (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (j : Fin n) (l : Fin (n + 1)) (v₁ v₂ : (C.hom (x l.castSucc) (x l.succ)).Carrier) :
    ∃ (l' : Fin n) (w₁ w₂ : (C.hom (dropObj x j.succ.castSucc l'.castSucc) (dropObj x j.succ.castSucc l'.succ)).Carrier),
      compressMorphs C n x (updateSlot f l ((C.hom _ _).add v₁ v₂)) j =
        updateSlot (compressMorphs C n x f j) l' ((C.hom _ _).add w₁ w₂) ∧
      compressMorphs C n x (updateSlot f l v₁) j = updateSlot (compressMorphs C n x f j) l' w₁ ∧
      compressMorphs C n x (updateSlot f l v₂) j = updateSlot (compressMorphs C n x f j) l' w₂ := by
  by_cases hlt : l.val < j.val
  · have hex : ∃ l' : Fin n, l = l'.castSucc ∧ l'.val < j.val := ⟨⟨l.val, by omega⟩, Fin.ext rfl, hlt⟩
    clear hlt
    revert v₁ v₂; rcases hex with ⟨l', rfl, hlt⟩; intro v₁ v₂
    have h1 : x l'.castSucc.castSucc = dropObj x j.succ.castSucc l'.castSucc := by
      change x l'.castSucc.castSucc = x (finSuccAbove j.succ.castSucc l'.castSucc)
      simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_pos (by omega)]
    have h2 : x l'.castSucc.succ = dropObj x j.succ.castSucc l'.succ := by
      change x l'.castSucc.succ = x (finSuccAbove j.succ.castSucc l'.succ)
      simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_pos (by omega)]; rfl
    refine ⟨l', castBi (fun a b => (C.hom a b).Carrier) h1 h2 v₁,
                castBi (fun a b => (C.hom a b).Carrier) h1 h2 v₂, ?_, ?_, ?_⟩
    · funext i
      by_cases hi : i = l'
      · subst hi
        simp only [compressMorphs, updateSlot, ↓reduceDIte, hlt, castBi_add]
      · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
        by_cases h1' : i.val < j.val
        · simp only [h1', ↓reduceDIte]
          have hne : i.castSucc ≠ l'.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
          simp [hne]
        · by_cases h2' : i.val = j.val
          · simp only [h2', ↓reduceDIte]
            have hne1 : j.castSucc ≠ l'.castSucc := fun hs => by
              have := congrArg Fin.val hs; simp at this; omega
            have hne2 : j.succ ≠ l'.castSucc := fun hs => by
              have := congrArg Fin.val hs; simp at this; omega
            simp [hne1, hne2]
          · simp only [h1', h2', ↓reduceDIte]
            have hne : i.succ ≠ l'.castSucc := fun hs => by
              have := congrArg Fin.val hs; simp at this; omega
            simp [hne]
    · funext i
      by_cases hi : i = l'
      · subst hi; simp only [compressMorphs, updateSlot, ↓reduceDIte, hlt]
      · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
        by_cases h1' : i.val < j.val
        · simp only [h1', ↓reduceDIte]
          have hne : i.castSucc ≠ l'.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
          simp [hne]
        · by_cases h2' : i.val = j.val
          · simp only [h2', ↓reduceDIte]
            have hne1 : j.castSucc ≠ l'.castSucc := fun hs => by
              have := congrArg Fin.val hs; simp at this; omega
            have hne2 : j.succ ≠ l'.castSucc := fun hs => by
              have := congrArg Fin.val hs; simp at this; omega
            simp [hne1, hne2]
          · simp only [h1', h2', ↓reduceDIte]
            have hne : i.succ ≠ l'.castSucc := fun hs => by
              have := congrArg Fin.val hs; simp at this; omega
            simp [hne]
    · funext i
      by_cases hi : i = l'
      · subst hi; simp only [compressMorphs, updateSlot, ↓reduceDIte, hlt]
      · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
        by_cases h1' : i.val < j.val
        · simp only [h1', ↓reduceDIte]
          have hne : i.castSucc ≠ l'.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
          simp [hne]
        · by_cases h2' : i.val = j.val
          · simp only [h2', ↓reduceDIte]
            have hne1 : j.castSucc ≠ l'.castSucc := fun hs => by
              have := congrArg Fin.val hs; simp at this; omega
            have hne2 : j.succ ≠ l'.castSucc := fun hs => by
              have := congrArg Fin.val hs; simp at this; omega
            simp [hne1, hne2]
          · simp only [h1', h2', ↓reduceDIte]
            have hne : i.succ ≠ l'.castSucc := fun hs => by
              have := congrArg Fin.val hs; simp at this; omega
            simp [hne]
  · by_cases heq1 : l.val = j.val
    · have hl_eq : l = j.castSucc := Fin.ext heq1
      subst hl_eq
      have h1 : x j.castSucc.castSucc = dropObj x j.succ.castSucc j.castSucc := by
        change x j.castSucc.castSucc = x (finSuccAbove j.succ.castSucc j.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_pos (by omega)]
      have h2 : x j.succ.succ = dropObj x j.succ.castSucc j.succ := by
        change x j.succ.succ = x (finSuccAbove j.succ.castSucc j.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]
      refine ⟨j, castBi (fun a b => (C.hom a b).Carrier) h1 h2 (C.seq v₁ (f j.succ)),
                 castBi (fun a b => (C.hom a b).Carrier) h1 h2 (C.seq v₂ (f j.succ)), ?_, ?_, ?_⟩
      · funext i
        by_cases hi : i = j
        · subst i
          have hne : j.succ ≠ j.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this
          simp only [compressMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl, hne, C.seq_add_left, castBi_add]
        · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
          by_cases h1' : i.val < j.val
          · simp only [h1', ↓reduceDIte]
            have hne : i.castSucc ≠ j.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
            simp [hne]
          · by_cases h2' : i.val = j.val
            · exact False.elim (hi (Fin.ext h2'))
            · simp only [h1', h2', ↓reduceDIte]
              have hne : i.succ ≠ j.castSucc := fun hs => by
                have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
      · funext i
        by_cases hi : i = j
        · subst i
          have hne : j.succ ≠ j.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this
          simp only [compressMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl, hne]
        · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
          by_cases h1' : i.val < j.val
          · simp only [h1', ↓reduceDIte]
            have hne : i.castSucc ≠ j.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
            simp [hne]
          · by_cases h2' : i.val = j.val
            · exact False.elim (hi (Fin.ext h2'))
            · simp only [h1', h2', ↓reduceDIte]
              have hne : i.succ ≠ j.castSucc := fun hs => by
                have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
      · funext i
        by_cases hi : i = j
        · subst i
          have hne : j.succ ≠ j.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this
          simp only [compressMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl, hne]
        · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
          by_cases h1' : i.val < j.val
          · simp only [h1', ↓reduceDIte]
            have hne : i.castSucc ≠ j.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
            simp [hne]
          · by_cases h2' : i.val = j.val
            · exact False.elim (hi (Fin.ext h2'))
            · simp only [h1', h2', ↓reduceDIte]
              have hne : i.succ ≠ j.castSucc := fun hs => by
                have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
    · by_cases heq2 : l.val = j.val + 1
      · have hl_eq : l = j.succ := Fin.ext heq2
        subst hl_eq
        have h1 : x j.castSucc.castSucc = dropObj x j.succ.castSucc j.castSucc := by
          change x j.castSucc.castSucc = x (finSuccAbove j.succ.castSucc j.castSucc)
          simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_pos (by omega)]
        have h2 : x j.succ.succ = dropObj x j.succ.castSucc j.succ := by
          change x j.succ.succ = x (finSuccAbove j.succ.castSucc j.succ)
          simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]
        refine ⟨j, castBi (fun a b => (C.hom a b).Carrier) h1 h2 (C.seq (f j.castSucc) v₁),
                   castBi (fun a b => (C.hom a b).Carrier) h1 h2 (C.seq (f j.castSucc) v₂), ?_, ?_, ?_⟩
        · funext i
          by_cases hi : i = j
          · subst i
            have hne : j.castSucc ≠ j.succ := fun hs => by have := congrArg Fin.val hs; simp at this
            simp only [compressMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl, hne]; exact Eq.trans (congrArg (castBi (fun a b => (C.hom a b).Carrier) _ _) (C.seq_add_right (f j.castSucc) v₁ v₂)) (castBi_add C.hom _ _ _ _)
          · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
            by_cases h1' : i.val < j.val
            · simp only [h1', ↓reduceDIte]
              have hne : i.castSucc ≠ j.succ := fun hs => by
                have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
            · by_cases h2' : i.val = j.val
              · simp only [h2', ↓reduceDIte]
                exact False.elim (hi (Fin.ext h2'))
              · simp only [h1', h2', ↓reduceDIte]
                have hne : i.succ ≠ j.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [hne]
        · funext i
          by_cases hi : i = j
          · subst i
            have hne : j.castSucc ≠ j.succ := fun hs => by have := congrArg Fin.val hs; simp at this
            simp only [compressMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl, hne]
          · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
            by_cases h1' : i.val < j.val
            · simp only [h1', ↓reduceDIte]
              have hne : i.castSucc ≠ j.succ := fun hs => by
                have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
            · by_cases h2' : i.val = j.val
              · simp only [h2', ↓reduceDIte]
                exact False.elim (hi (Fin.ext h2'))
              · simp only [h1', h2', ↓reduceDIte]
                have hne : i.succ ≠ j.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [hne]
        · funext i
          by_cases hi : i = j
          · subst i
            have hne : j.castSucc ≠ j.succ := fun hs => by have := congrArg Fin.val hs; simp at this
            simp only [compressMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl, hne]
          · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
            by_cases h1' : i.val < j.val
            · simp only [h1', ↓reduceDIte]
              have hne : i.castSucc ≠ j.succ := fun hs => by
                have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
            · by_cases h2' : i.val = j.val
              · simp only [h2', ↓reduceDIte]
                exact False.elim (hi (Fin.ext h2'))
              · simp only [h1', h2', ↓reduceDIte]
                have hne : i.succ ≠ j.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [hne]
      · have hex : ∃ l' : Fin n, l = l'.succ ∧ ¬ l'.val < j.val ∧ l'.val ≠ j.val :=
          ⟨⟨l.val - 1, by omega⟩, Fin.ext (by simp; omega), by simp; omega, by simp; omega⟩
        clear hlt heq1 heq2
        revert v₁ v₂; rcases hex with ⟨l', rfl, hgt, hne'⟩; intro v₁ v₂
        have h1 : x l'.succ.castSucc = dropObj x j.succ.castSucc l'.castSucc := by
          change x l'.succ.castSucc = x (finSuccAbove j.succ.castSucc l'.castSucc)
          simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]; rfl
        have h2 : x l'.succ.succ = dropObj x j.succ.castSucc l'.succ := by
          change x l'.succ.succ = x (finSuccAbove j.succ.castSucc l'.succ)
          simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]
        refine ⟨l', castBi (fun a b => (C.hom a b).Carrier) h1 h2 v₁,
                    castBi (fun a b => (C.hom a b).Carrier) h1 h2 v₂, ?_, ?_, ?_⟩
        · funext i
          by_cases hi : i = l'
          · subst hi
            simp only [compressMorphs, updateSlot, ↓reduceDIte, hgt, hne', castBi_add]
          · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
            by_cases h1' : i.val < j.val
            · simp only [h1', ↓reduceDIte]
              have hne : i.castSucc ≠ l'.succ := fun hs => by
                have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
            · by_cases h2' : i.val = j.val
              · simp only [h2', ↓reduceDIte]
                have hne1 : j.castSucc ≠ l'.succ := fun hs => by
                  have := congrArg Fin.val hs; simp at this; omega
                have hne2 : j.succ ≠ l'.succ := fun hs => by
                  have := congrArg Fin.val hs; simp at this; omega
                simp [hne1, hne2]
              · simp only [h1', h2', ↓reduceDIte]
                have hne : i.succ ≠ l'.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [hne]
        · funext i
          by_cases hi : i = l'
          · subst hi; simp only [compressMorphs, updateSlot, ↓reduceDIte, hgt, hne']
          · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
            by_cases h1' : i.val < j.val
            · simp only [h1', ↓reduceDIte]
              have hne : i.castSucc ≠ l'.succ := fun hs => by
                have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
            · by_cases h2' : i.val = j.val
              · simp only [h2', ↓reduceDIte]
                have hne1 : j.castSucc ≠ l'.succ := fun hs => by
                  have := congrArg Fin.val hs; simp at this; omega
                have hne2 : j.succ ≠ l'.succ := fun hs => by
                  have := congrArg Fin.val hs; simp at this; omega
                simp [hne1, hne2]
              · simp only [h1', h2', ↓reduceDIte]
                have hne : i.succ ≠ l'.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [hne]
        · funext i
          by_cases hi : i = l'
          · subst hi; simp only [compressMorphs, updateSlot, ↓reduceDIte, hgt, hne']
          · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
            by_cases h1' : i.val < j.val
            · simp only [h1', ↓reduceDIte]
              have hne : i.castSucc ≠ l'.succ := fun hs => by
                have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
            · by_cases h2' : i.val = j.val
              · simp only [h2', ↓reduceDIte]
                have hne1 : j.castSucc ≠ l'.succ := fun hs => by
                  have := congrArg Fin.val hs; simp at this; omega
                have hne2 : j.succ ≠ l'.succ := fun hs => by
                  have := congrArg Fin.val hs; simp at this; omega
                simp [hne1, hne2]
              · simp only [h1', h2', ↓reduceDIte]
                have hne : i.succ ≠ l'.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [hne]
  
private theorem compressMorphs_update_smul {k : CommRingData} (C : LinearCat k) (n : Nat)
    (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (j : Fin n) (l : Fin (n + 1)) (r : k.Carrier) (v : (C.hom (x l.castSucc) (x l.succ)).Carrier) :
    ∃ (l' : Fin n) (w : (C.hom (dropObj x j.succ.castSucc l'.castSucc) (dropObj x j.succ.castSucc l'.succ)).Carrier),
      compressMorphs C n x (updateSlot f l ((C.hom _ _).smul r v)) j =
        updateSlot (compressMorphs C n x f j) l' ((C.hom _ _).smul r w) ∧
      compressMorphs C n x (updateSlot f l v) j = updateSlot (compressMorphs C n x f j) l' w := by
  by_cases hlt : l.val < j.val
  · have hex : ∃ l' : Fin n, l = l'.castSucc ∧ l'.val < j.val := ⟨⟨l.val, by omega⟩, Fin.ext rfl, hlt⟩
    clear hlt
    revert v; rcases hex with ⟨l', rfl, hlt⟩; intro v
    have h1 : x l'.castSucc.castSucc = dropObj x j.succ.castSucc l'.castSucc := by
      change x l'.castSucc.castSucc = x (finSuccAbove j.succ.castSucc l'.castSucc)
      simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_pos (by omega)]
    have h2 : x l'.castSucc.succ = dropObj x j.succ.castSucc l'.succ := by
      change x l'.castSucc.succ = x (finSuccAbove j.succ.castSucc l'.succ)
      simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_pos (by omega)]; rfl
    refine ⟨l', castBi (fun a b => (C.hom a b).Carrier) h1 h2 v, ?_, ?_⟩
    · funext i
      by_cases hi : i = l'
      · subst hi; simp only [compressMorphs, updateSlot, ↓reduceDIte, hlt, castBi_smul]
      · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
        by_cases h1' : i.val < j.val
        · simp only [h1', ↓reduceDIte]
          have hne : i.castSucc ≠ l'.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
          simp [hne]
        · by_cases h2' : i.val = j.val
          · simp only [h2', ↓reduceDIte]
            have hne1 : j.castSucc ≠ l'.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this; omega
            have hne2 : j.succ ≠ l'.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this; omega
            simp [hne1, hne2]
          · simp only [h1', h2', ↓reduceDIte]
            have hne : i.succ ≠ l'.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this; omega
            simp [hne]
    · funext i
      by_cases hi : i = l'
      · subst hi; simp only [compressMorphs, updateSlot, ↓reduceDIte, hlt]
      · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
        by_cases h1' : i.val < j.val
        · simp only [h1', ↓reduceDIte]
          have hne : i.castSucc ≠ l'.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
          simp [hne]
        · by_cases h2' : i.val = j.val
          · simp only [h2', ↓reduceDIte]
            have hne1 : j.castSucc ≠ l'.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this; omega
            have hne2 : j.succ ≠ l'.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this; omega
            simp [hne1, hne2]
          · simp only [h1', h2', ↓reduceDIte]
            have hne : i.succ ≠ l'.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this; omega
            simp [hne]
  · by_cases heq1 : l.val = j.val
    · have hl_eq : l = j.castSucc := Fin.ext heq1
      subst hl_eq
      have h1 : x j.castSucc.castSucc = dropObj x j.succ.castSucc j.castSucc := by
        change x j.castSucc.castSucc = x (finSuccAbove j.succ.castSucc j.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_pos (by omega)]
      have h2 : x j.succ.succ = dropObj x j.succ.castSucc j.succ := by
        change x j.succ.succ = x (finSuccAbove j.succ.castSucc j.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]
      refine ⟨j, castBi (fun a b => (C.hom a b).Carrier) h1 h2 (C.seq v (f j.succ)), ?_, ?_⟩
      · funext i
        by_cases hi : i = j
        · subst i
          have hne : j.succ ≠ j.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this
          simp only [compressMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl, hne, C.seq_smul_left, castBi_smul]
        · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
          by_cases h1' : i.val < j.val
          · simp only [h1', ↓reduceDIte]
            have hne : i.castSucc ≠ j.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
            simp [hne]
          · by_cases h2' : i.val = j.val
            · exact False.elim (hi (Fin.ext h2'))
            · simp only [h1', h2', ↓reduceDIte]
              have hne : i.succ ≠ j.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
      · funext i
        by_cases hi : i = j
        · subst i
          have hne : j.succ ≠ j.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this
          simp only [compressMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl, hne]
        · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
          by_cases h1' : i.val < j.val
          · simp only [h1', ↓reduceDIte]
            have hne : i.castSucc ≠ j.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
            simp [hne]
          · by_cases h2' : i.val = j.val
            · exact False.elim (hi (Fin.ext h2'))
            · simp only [h1', h2', ↓reduceDIte]
              have hne : i.succ ≠ j.castSucc := fun hs => by have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
    · by_cases heq2 : l.val = j.val + 1
      · have hl_eq : l = j.succ := Fin.ext heq2
        subst hl_eq
        have h1 : x j.castSucc.castSucc = dropObj x j.succ.castSucc j.castSucc := by
          change x j.castSucc.castSucc = x (finSuccAbove j.succ.castSucc j.castSucc)
          simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_pos (by omega)]
        have h2 : x j.succ.succ = dropObj x j.succ.castSucc j.succ := by
          change x j.succ.succ = x (finSuccAbove j.succ.castSucc j.succ)
          simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]
        refine ⟨j, castBi (fun a b => (C.hom a b).Carrier) h1 h2 (C.seq (f j.castSucc) v), ?_, ?_⟩
        · funext i
          by_cases hi : i = j
          · subst i
            have hne : j.castSucc ≠ j.succ := fun hs => by have := congrArg Fin.val hs; simp at this
            simp only [compressMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl, hne]; exact Eq.trans (congrArg (castBi (fun a b => (C.hom a b).Carrier) _ _) (C.seq_smul_right r (f j.castSucc) v)) (castBi_smul C.hom _ _ r _)
          · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
            by_cases h1' : i.val < j.val
            · simp only [h1', ↓reduceDIte]
              have hne : i.castSucc ≠ j.succ := fun hs => by have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
            · by_cases h2' : i.val = j.val
              · simp only [h2', ↓reduceDIte]
                exact False.elim (hi (Fin.ext h2'))
              · simp only [h1', h2', ↓reduceDIte]
                have hne : i.succ ≠ j.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [hne]
        · funext i
          by_cases hi : i = j
          · subst i
            have hne : j.castSucc ≠ j.succ := fun hs => by have := congrArg Fin.val hs; simp at this
            simp only [compressMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl, hne]
          · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
            by_cases h1' : i.val < j.val
            · simp only [h1', ↓reduceDIte]
              have hne : i.castSucc ≠ j.succ := fun hs => by have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
            · by_cases h2' : i.val = j.val
              · simp only [h2', ↓reduceDIte]
                exact False.elim (hi (Fin.ext h2'))
              · simp only [h1', h2', ↓reduceDIte]
                have hne : i.succ ≠ j.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [hne]
      · have hex : ∃ l' : Fin n, l = l'.succ ∧ ¬ l'.val < j.val ∧ l'.val ≠ j.val :=
          ⟨⟨l.val - 1, by omega⟩, Fin.ext (by simp; omega), by simp; omega, by simp; omega⟩
        clear hlt heq1 heq2
        revert v; rcases hex with ⟨l', rfl, hgt, hne'⟩; intro v
        have h1 : x l'.succ.castSucc = dropObj x j.succ.castSucc l'.castSucc := by
          change x l'.succ.castSucc = x (finSuccAbove j.succ.castSucc l'.castSucc)
          simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]; rfl
        have h2 : x l'.succ.succ = dropObj x j.succ.castSucc l'.succ := by
          change x l'.succ.succ = x (finSuccAbove j.succ.castSucc l'.succ)
          simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]
        refine ⟨l', castBi (fun a b => (C.hom a b).Carrier) h1 h2 v, ?_, ?_⟩
        · funext i
          by_cases hi : i = l'
          · subst hi; simp only [compressMorphs, updateSlot, ↓reduceDIte, hgt, hne', castBi_smul]
          · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
            by_cases h1' : i.val < j.val
            · simp only [h1', ↓reduceDIte]
              have hne : i.castSucc ≠ l'.succ := fun hs => by have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
            · by_cases h2' : i.val = j.val
              · simp only [h2', ↓reduceDIte]
                have hne1 : j.castSucc ≠ l'.succ := fun hs => by have := congrArg Fin.val hs; simp at this; omega
                have hne2 : j.succ ≠ l'.succ := fun hs => by have := congrArg Fin.val hs; simp at this; omega
                simp [hne1, hne2]
              · simp only [h1', h2', ↓reduceDIte]
                have hne : i.succ ≠ l'.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [hne]
        · funext i
          by_cases hi : i = l'
          · subst hi; simp only [compressMorphs, updateSlot, ↓reduceDIte, hgt, hne']
          · simp only [compressMorphs, updateSlot, hi, ↓reduceDIte]
            by_cases h1' : i.val < j.val
            · simp only [h1', ↓reduceDIte]
              have hne : i.castSucc ≠ l'.succ := fun hs => by have := congrArg Fin.val hs; simp at this; omega
              simp [hne]
            · by_cases h2' : i.val = j.val
              · simp only [h2', ↓reduceDIte]
                have hne1 : j.castSucc ≠ l'.succ := fun hs => by have := congrArg Fin.val hs; simp at this; omega
                have hne2 : j.succ ≠ l'.succ := fun hs => by have := congrArg Fin.val hs; simp at this; omega
                simp [hne1, hne2]
              · simp only [h1', h2', ↓reduceDIte]
                have hne : i.succ ≠ l'.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [hne]
  
private theorem chainFaceInner_add_m {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (m₁ m₂ : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier) (f) (j : Fin n) :
    chainFaceInner C M n x ((M.hom _ _).add m₁ m₂) f j =
      (HHChain C M n).add (chainFaceInner C M n x m₁ f j) (chainFaceInner C M n x m₂ f j) := by
  simp only [chainFaceInner, castBi_add]
  exact Quot.sound (ChainRel.gen_add_m _ _ _ _)

private theorem chainFaceInner_smul_m {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (r : k.Carrier) (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier) (f) (j : Fin n) :
    chainFaceInner C M n x ((M.hom _ _).smul r m) f j =
      (HHChain C M n).smul r (chainFaceInner C M n x m f j) := by
  simp only [chainFaceInner, castBi_smul]
  exact Quot.sound (ChainRel.gen_smul_m _ _ _ _)

private theorem chainFaceInner_add_f {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (m) (f) (j : Fin n) (l : Fin (n + 1)) (v₁ v₂) :
    chainFaceInner C M n x m (updateSlot f l ((C.hom _ _).add v₁ v₂)) j =
      (HHChain C M n).add (chainFaceInner C M n x m (updateSlot f l v₁) j)
                          (chainFaceInner C M n x m (updateSlot f l v₂) j) := by
  rcases compressMorphs_update_add C n x f j l v₁ v₂ with ⟨l', w₁, w₂, ha, h1, h2⟩
  change Quot.mk (ChainRel C M n) (ChainExpr.gen _ _ (compressMorphs C n x (updateSlot f l ((C.hom _ _).add v₁ v₂)) j)) =
    (HHChain C M n).add
      (Quot.mk (ChainRel C M n) (ChainExpr.gen _ _ (compressMorphs C n x (updateSlot f l v₁) j)))
      (Quot.mk (ChainRel C M n) (ChainExpr.gen _ _ (compressMorphs C n x (updateSlot f l v₂) j)))
  rw [ha, h1, h2]
  exact Quot.sound (ChainRel.gen_add_f _ _ _ l' w₁ w₂)

private theorem chainFaceInner_smul_f {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (m) (f) (j : Fin n) (l : Fin (n + 1)) (r) (v) :
    chainFaceInner C M n x m (updateSlot f l ((C.hom _ _).smul r v)) j =
      (HHChain C M n).smul r (chainFaceInner C M n x m (updateSlot f l v) j) := by
  rcases compressMorphs_update_smul C n x f j l r v with ⟨l', w, ha, h1⟩
  change Quot.mk (ChainRel C M n) (ChainExpr.gen _ _ (compressMorphs C n x (updateSlot f l ((C.hom _ _).smul r v)) j)) =
    (HHChain C M n).smul r
      (Quot.mk (ChainRel C M n) (ChainExpr.gen _ _ (compressMorphs C n x (updateSlot f l v) j)))
  rw [ha, h1]
  exact Quot.sound (ChainRel.gen_smul_f _ _ _ l' r w)

/-- The Hochschild boundary map `b_{n+1} : C_{n+1}(C, M) → C_n(C, M)`. -/
private def hochschildBoundary {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat) :
    LinMap (HHChain C M (n + 1)) (HHChain C M n) :=
  liftHHChain C M (n + 1) (HHChain C M n) (chainBoundaryGen C M n)
    (fun x m₁ m₂ f => by
      let H := HHChain C M n
      change H.add (H.add (chainFace0 C M n x ((M.hom _ _).add m₁ m₂) f)
        (H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x ((M.hom _ _).add m₁ m₂) f j))))
        (H.signSmul (n + 1) (chainFaceLast C M n x ((M.hom _ _).add m₁ m₂) f)) = _
      rw [chainFace0_add_m, chainFaceLast_add_m, signSmul_add]
      have hmid : H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x ((M.hom _ _).add m₁ m₂) f j)) =
          H.add (H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x m₁ f j)))
                (H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x m₂ f j))) := by
        rw [← finSum_add]
        apply finSum_congr; intro j
        rw [chainFaceInner_add_m, signSmul_add]
      rw [hmid]; rw [mod_add_four H _ _ (H.finSum n _)]; rw [mod_add_four]; rfl)
    (fun x r m f => by
      let H := HHChain C M n
      change H.add (H.add (chainFace0 C M n x ((M.hom _ _).smul r m) f)
        (H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x ((M.hom _ _).smul r m) f j))))
        (H.signSmul (n + 1) (chainFaceLast C M n x ((M.hom _ _).smul r m) f)) = _
      rw [chainFace0_smul_m, chainFaceLast_smul_m, signSmul_smul]
      have hmid : H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x ((M.hom _ _).smul r m) f j)) =
          H.smul r (H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x m f j))) := by
        rw [← finSum_smul]
        apply finSum_congr; intro j
        rw [chainFaceInner_smul_m, signSmul_smul]
      rw [hmid, ← H.smul_add, ← H.smul_add]; rfl)
    (fun x m f l v₁ v₂ => by
      let H := HHChain C M n
      change H.add (H.add (chainFace0 C M n x m (updateSlot f l ((C.hom _ _).add v₁ v₂)))
        (H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x m (updateSlot f l ((C.hom _ _).add v₁ v₂)) j))))
        (H.signSmul (n + 1) (chainFaceLast C M n x m (updateSlot f l ((C.hom _ _).add v₁ v₂)))) = _
      rw [chainFace0_add_f, chainFaceLast_add_f, signSmul_add]
      have hmid : H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x m (updateSlot f l ((C.hom _ _).add v₁ v₂)) j)) =
          H.add (H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x m (updateSlot f l v₁) j)))
                (H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x m (updateSlot f l v₂) j))) := by
        rw [← finSum_add]
        apply finSum_congr; intro j
        rw [chainFaceInner_add_f, signSmul_add]
      rw [hmid]; rw [mod_add_four H _ _ (H.finSum n _)]; rw [mod_add_four]; rfl)
    (fun x m f l r v => by
      let H := HHChain C M n
      change H.add (H.add (chainFace0 C M n x m (updateSlot f l ((C.hom _ _).smul r v)))
        (H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x m (updateSlot f l ((C.hom _ _).smul r v)) j))))
        (H.signSmul (n + 1) (chainFaceLast C M n x m (updateSlot f l ((C.hom _ _).smul r v)))) = _
      rw [chainFace0_smul_f, chainFaceLast_smul_f, signSmul_smul]
      have hmid : H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x m (updateSlot f l ((C.hom _ _).smul r v)) j)) =
          H.smul r (H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x m (updateSlot f l v) j))) := by
        rw [← finSum_smul]
        apply finSum_congr; intro j
        rw [chainFaceInner_smul_f, signSmul_smul]
      rw [hmid, ← H.smul_add, ← H.smul_add]; rfl)

/-- Unified face map `d_j : C_{n+1}(C, M) → C_n(C, M)` for `j : Fin (n + 2)`. -/
private def chainFace {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (j : Fin (n + 2)) : LinMap (HHChain C M (n + 1)) (HHChain C M n) :=
  if h0 : j.val = 0 then
    liftHHChain C M (n + 1) (HHChain C M n) (chainFace0 C M n)
      (chainFace0_add_m C M n) (chainFace0_smul_m C M n)
      (chainFace0_add_f C M n) (chainFace0_smul_f C M n)
  else if hL : j.val = n + 1 then
    liftHHChain C M (n + 1) (HHChain C M n) (chainFaceLast C M n)
      (chainFaceLast_add_m C M n) (chainFaceLast_smul_m C M n)
      (chainFaceLast_add_f C M n) (chainFaceLast_smul_f C M n)
  else
    let j' : Fin n := ⟨j.val - 1, by omega⟩
    liftHHChain C M (n + 1) (HHChain C M n) (fun x m f => chainFaceInner C M n x m f j')
      (fun x m₁ m₂ f => chainFaceInner_add_m C M n x m₁ m₂ f j')
      (fun x r m f => chainFaceInner_smul_m C M n x r m f j')
      (fun x m f l v₁ v₂ => chainFaceInner_add_f C M n x m f j' l v₁ v₂)
      (fun x m f l r v => chainFaceInner_smul_f C M n x m f j' l r v)

private theorem hochschildBoundary_eq_finSum {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (c : (HHChain C M (n + 1)).Carrier) :
    (hochschildBoundary C M n).toFun c =
      (HHChain C M n).finSum (n + 2) (fun j => (HHChain C M n).signSmul j.val ((chainFace C M n j).toFun c)) := by
  let H := HHChain C M n
  have hgen : ∀ x m f,
      (hochschildBoundary C M n).toFun (hhMk C M (n + 1) (ChainExpr.gen x m f)) =
        H.finSum (n + 2) (fun j => H.signSmul j.val ((chainFace C M n j).toFun (hhMk C M (n + 1) (ChainExpr.gen x m f)))) := by
    intro x m f
    rw [finSum_succ, finSum_succ_zero]
    have h0 : H.signSmul (Fin.castSucc (0 : Fin (n + 1))).val ((chainFace C M n (Fin.castSucc 0)).toFun (hhMk C M (n + 1) (ChainExpr.gen x m f))) =
        chainFace0 C M n x m f := by
      simp [chainFace, ModData.signSmul, liftHHChain, hhChainEval, hhMk]
    have hL : (chainFace C M n (Fin.last (n + 1))).toFun (hhMk C M (n + 1) (ChainExpr.gen x m f)) =
        chainFaceLast C M n x m f := by
      simp [chainFace, liftHHChain, hhChainEval, hhMk]
    have hmid : H.finSum n (fun j : Fin n =>
        H.signSmul j.succ.castSucc.val ((chainFace C M n j.succ.castSucc).toFun (hhMk C M (n + 1) (ChainExpr.gen x m f)))) =
        H.finSum n (fun j : Fin n => H.signSmul (j.val + 1) (chainFaceInner C M n x m f j)) := by
      apply finSum_congr; intro j
      have hne0 : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
      have hneL : j.val + 1 ≠ n + 1 := by omega
      simp only [chainFace, Fin.val_castSucc, Fin.val_succ, hne0, hneL, ↓reduceDIte, liftHHChain, hhChainEval, hhMk]
      rfl
    change H.add (H.add (chainFace0 C M n x m f)
      (H.finSum n (fun j => H.signSmul (j.val + 1) (chainFaceInner C M n x m f j))))
      (H.signSmul (n + 1) (chainFaceLast C M n x m f)) =
      H.add (H.add (H.signSmul (Fin.castSucc (0 : Fin (n + 1))).val ((chainFace C M n (Fin.castSucc 0)).toFun (hhMk C M (n + 1) (ChainExpr.gen x m f))))
        (H.finSum n (fun j : Fin n => H.signSmul j.succ.castSucc.val ((chainFace C M n j.succ.castSucc).toFun (hhMk C M (n + 1) (ChainExpr.gen x m f))))))
        (H.signSmul (Fin.last (n + 1)).val ((chainFace C M n (Fin.last (n + 1))).toFun (hhMk C M (n + 1) (ChainExpr.gen x m f))))
    rw [h0, hL, hmid]
    rfl
  refine hhChain_ind (P := fun c => (hochschildBoundary C M n).toFun c = H.finSum (n + 2) (fun j => H.signSmul j.val ((chainFace C M n j).toFun c))) ?_ (fun x m f => hgen x m f) ?_ ?_ ?_ c
  · rw [linMap_zero]
    symm
    refine Eq.trans (b := H.finSum (n + 2) (fun _ => H.zero)) ?_ (finSum_zero H (n + 2))
    apply finSum_congr; intro j
    rw [linMap_zero, signSmul_zero]
  · intro a b iha ihb
    rw [(hochschildBoundary C M n).map_add, iha, ihb, ← finSum_add]
    apply finSum_congr; intro j
    rw [(chainFace C M n j).map_add, signSmul_add]
  · intro a iha
    rw [linMap_neg, iha, ← finSum_neg]
    apply finSum_congr; intro j
    rw [linMap_neg, signSmul_neg]
  · intro r a iha
    rw [(hochschildBoundary C M n).map_smul, iha, ← finSum_smul]
    apply finSum_congr; intro j
    rw [(chainFace C M n j).map_smul, signSmul_smul]

/-- Helper for equality of raw generators when object tuples agree propositionally. -/
private theorem chain_gen_eq {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    {x y : Fin (n + 1) → C.Obj} (hxy : x = y)
    {mx : (M.hom (x (Fin.last n)) (x 0)).Carrier}
    {my : (M.hom (y (Fin.last n)) (y 0)).Carrier}
    {fx : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier}
    {fy : (i : Fin n) → (C.hom (y i.castSucc) (y i.succ)).Carrier}
    (hm : castBi (fun a b => (M.hom a b).Carrier) (congrFun hxy (Fin.last n)) (congrFun hxy 0) mx = my)
    (hf : ∀ i : Fin n, castBi (fun a b => (C.hom a b).Carrier) (congrFun hxy i.castSucc) (congrFun hxy i.succ) (fx i) = fy i) :
    Quot.mk (ChainRel C M n) (ChainExpr.gen x mx fx) =
      Quot.mk (ChainRel C M n) (ChainExpr.gen y my fy) := by
  subst hxy
  have h1 : mx = my := hm
  have h2 : fx = fy := funext hf
  subst h1; subst h2; rfl

private theorem castBi_inl {α β : Type} (F : Sum α β → Sum α β → Type)
    {a1 a2 b1 b2 : α} (ha : (Sum.inl a1 : Sum α β) = Sum.inl a2) (hb : (Sum.inl b1 : Sum α β) = Sum.inl b2)
    (v : F (Sum.inl a1) (Sum.inl b1)) :
    castBi F ha hb v = castBi (fun x y => F (Sum.inl x) (Sum.inl y)) (Sum.inl.inj ha) (Sum.inl.inj hb) v := by
  have ha' := Sum.inl.inj ha; have hb' := Sum.inl.inj hb; subst ha'; subst hb'; rfl

private theorem castBi_inr {α β : Type} (F : Sum α β → Sum α β → Type)
    {a1 a2 b1 b2 : β} (ha : (Sum.inr a1 : Sum α β) = Sum.inr a2) (hb : (Sum.inr b1 : Sum α β) = Sum.inr b2)
    (v : F (Sum.inr a1) (Sum.inr b1)) :
    castBi F ha hb v = castBi (fun x y => F (Sum.inr x) (Sum.inr y)) (Sum.inr.inj ha) (Sum.inr.inj hb) v := by
  have ha' := Sum.inr.inj ha; have hb' := Sum.inr.inj hb; subst ha'; subst hb'; rfl

private theorem castBi_trans {α : Type} (F : α → α → Type) {x₁ x₂ x₃ y₁ y₂ y₃ : α}
    (hx1 : x₁ = x₂) (hx2 : x₂ = x₃) (hy1 : y₁ = y₂) (hy2 : y₂ = y₃) (v : F x₁ y₁) :
    castBi F hx2 hy2 (castBi F hx1 hy1 v) = castBi F (hx1.trans hx2) (hy1.trans hy2) v := by
  subst hx1; subst hx2; subst hy1; subst hy2; rfl

private theorem castBi_seq_pair {k : CommRingData} {C : LinearCat k}
    {x₀ x₁ x₂ y₀ y₁ y₂ u v : C.Obj}
    (f₁ : (C.hom x₀ x₁).Carrier) (f₂ : (C.hom x₁ x₂).Carrier)
    (g₁ : (C.hom y₀ y₁).Carrier) (g₂ : (C.hom y₁ y₂).Carrier)
    (h0 : x₀ = y₀) (h1 : x₁ = y₁) (h2 : x₂ = y₂)
    (hf1 : castBi (fun p q => (C.hom p q).Carrier) h0 h1 f₁ = g₁)
    (hf2 : castBi (fun p q => (C.hom p q).Carrier) h1 h2 f₂ = g₂)
    (hu₁ : x₀ = u) (hv₁ : x₂ = v) (hu₂ : y₀ = u) (hv₂ : y₂ = v) :
    castBi (fun p q => (C.hom p q).Carrier) hu₁ hv₁ (C.seq f₁ f₂) =
    castBi (fun p q => (C.hom p q).Carrier) hu₂ hv₂ (C.seq g₁ g₂) := by
  subst h0; subst h1; subst h2; subst hf1; subst hf2; rfl

private theorem castBi_seq_cast_pair {k : CommRingData} {C : LinearCat k}
    {x₀ x₁ x₁a x₂ y₀ y₁ y₂ u v a p₁ p₂ : C.Obj}
    (f₁ : (C.hom x₀ x₁).Carrier) (f₂ : (C.hom x₁a x₂).Carrier)
    (g₁ : (C.hom y₀ y₁).Carrier) (g₂ : (C.hom y₁ y₂).Carrier)
    (hx1a : x₁ = x₁a) (h0 : x₀ = y₀) (h1 : x₁ = y₁) (h2 : x₂ = y₂)
    (hf1 : castBi (fun p q => (C.hom p q).Carrier) h0 h1 f₁ = g₁)
    (hf2 : castBi (fun p q => (C.hom p q).Carrier) (hx1a.symm.trans h1) h2 f₂ = g₂)
    (ha1 : x₀ = u) (hb1 : x₁ = a) (hb2 : x₁a = a) (hd1 : x₂ = v)
    (hp1 : u = p₁) (hp2 : v = p₂) (hq1 : y₀ = p₁) (hq2 : y₂ = p₂) :
    castBi (fun p q => (C.hom p q).Carrier) hp1 hp2
      (C.seq (castBi (fun p q => (C.hom p q).Carrier) ha1 hb1 f₁)
             (castBi (fun p q => (C.hom p q).Carrier) hb2 hd1 f₂)) =
    castBi (fun p q => (C.hom p q).Carrier) hq1 hq2 (C.seq g₁ g₂) := by
  subst hx1a; subst h0; subst h1; subst h2; subst hf1; subst hf2
  subst hp1; subst hp2; subst ha1; subst hb1; subst hd1; rfl

private theorem castBi_eqRec {k : CommRingData} {C : LinearCat k} {m : Nat} {a : Fin (m + 1) → C.Obj}
    {i j : Fin m} (hij : i = j) {u v : C.Obj}
    (hu : a i.castSucc = u) (hv : a i.succ = v)
    (hu' : a j.castSucc = u) (hv' : a j.succ = v)
    (w : (C.hom (a j.castSucc) (a j.succ)).Carrier) :
    castBi (fun p q => (C.hom p q).Carrier) hu hv (hij ▸ w) =
    castBi (fun p q => (C.hom p q).Carrier) hu' hv' w := by
  subst hij; rfl

private theorem castBi_seq_assoc_eq {k : CommRingData} {C : LinearCat k}
    {x₀ x₁ x₁a x₂ x₃ y₀ y₁ y₂ y₂a y₃ u v a c p₁ p₂ q₁ q₂ : C.Obj}
    (f₁ : (C.hom x₀ x₁).Carrier) (f₂ : (C.hom x₁a x₂).Carrier) (f₃ : (C.hom x₂ x₃).Carrier)
    (g₁ : (C.hom y₀ y₁).Carrier) (g₂ : (C.hom y₁ y₂).Carrier) (g₃ : (C.hom y₂a y₃).Carrier)
    (hx1a : x₁ = x₁a) (hy2a : y₂ = y₂a)
    (h0 : x₀ = y₀) (h1 : x₁ = y₁) (h2 : x₂ = y₂) (h3 : x₃ = y₃)
    (hf1 : castBi (fun p q => (C.hom p q).Carrier) h0 h1 f₁ = g₁)
    (hf2 : castBi (fun p q => (C.hom p q).Carrier) (hx1a.symm.trans h1) h2 f₂ = g₂)
    (hf3 : castBi (fun p q => (C.hom p q).Carrier) (h2.trans hy2a) h3 f₃ = g₃)
    (ha1 : x₀ = u) (hb1 : x₁ = a) (hb2 : x₁a = a) (hd1 : x₃ = v)
    (hp1 : u = p₁) (hp2 : v = p₂)
    (ha2 : y₀ = q₁) (hc1 : y₂ = c) (hc2 : y₂a = c) (hd2 : y₃ = q₂)
    (hq1 : q₁ = p₁) (hq2 : q₂ = p₂) :
    castBi (fun p q => (C.hom p q).Carrier) hp1 hp2
      (C.seq (castBi (fun p q => (C.hom p q).Carrier) ha1 hb1 f₁)
        (castBi (fun p q => (C.hom p q).Carrier) hb2 hd1 (C.seq f₂ f₃))) =
    castBi (fun p q => (C.hom p q).Carrier) hq1 hq2
      (C.seq (castBi (fun p q => (C.hom p q).Carrier) ha2 hc1 (C.seq g₁ g₂))
        (castBi (fun p q => (C.hom p q).Carrier) hc2 hd2 g₃)) := by
  subst hx1a; subst hy2a
  subst h0; subst h1; subst h2; subst h3
  subst hf1; subst hf2; subst hf3
  subst hp1; subst hp2; subst ha1; subst hb1; subst hc1; subst hd1
  subst ha2; subst hd2
  exact (C.seq_assoc f₁ f₂ f₃).symm

private theorem castBi_f_eq {k : CommRingData} {C : LinearCat k} {m : Nat}
    {x : Fin (m + 1) → C.Obj} (f : (t : Fin m) → (C.hom (x t.castSucc) (x t.succ)).Carrier)
    {i j : Fin m} (hij : i = j)
    (h1 : x i.castSucc = x j.castSucc) (h2 : x i.succ = x j.succ) :
    castBi (fun p q => (C.hom p q).Carrier) h1 h2 (f i) = f j := by
  subst hij; rfl

private theorem castBi_actR {k : CommRingData} {C : LinearCat k} (M : Bimodule C C)
    {x₁ x₂ y₁ y₂ z₁ z₂ : C.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (m : (M.hom x₁ y₁).Carrier) (f : (C.hom y₁ z₁).Carrier) :
    M.actR (castBi (fun a b => (M.hom a b).Carrier) hx hy m)
           (castBi (fun a b => (C.hom a b).Carrier) hy hz f) =
      castBi (fun a b => (M.hom a b).Carrier) hx hz (M.actR m f) := by
  subst hx; subst hy; subst hz; rfl

private theorem castBi_actL {k : CommRingData} {C : LinearCat k} (M : Bimodule C C)
    {x₁ x₂ y₁ y₂ z₁ z₂ : C.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (f : (C.hom x₁ y₁).Carrier) (m : (M.hom y₁ z₁).Carrier) :
    M.actL (castBi (fun a b => (C.hom a b).Carrier) hx hy f)
           (castBi (fun a b => (M.hom a b).Carrier) hy hz m) =
      castBi (fun a b => (M.hom a b).Carrier) hx hz (M.actL f m) := by
  subst hx; subst hy; subst hz; rfl

private theorem finSuccAbove_simplicial {n : Nat} (i j : Fin (n + 2)) (hle : i.val ≤ j.val)
    (t : Fin (n + 1)) :
    finSuccAbove j.succ (finSuccAbove i t) = finSuccAbove i.castSucc (finSuccAbove j t) := by
  apply Fin.ext
  unfold finSuccAbove
  repeat (split <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> try omega)

private theorem chainFace_zero_gen {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (m) (f) :
    (chainFace C M n 0).toFun (hhMk C M (n + 1) (ChainExpr.gen x m f)) = chainFace0 C M n x m f := rfl

private theorem chainFace_last_gen {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj) (m) (f) :
    (chainFace C M n (Fin.last (n + 1))).toFun (hhMk C M (n + 1) (ChainExpr.gen x m f)) = chainFaceLast C M n x m f := by
  have hne0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  simp only [chainFace, Fin.val_last, hne0, ↓reduceDIte, liftHHChain, hhChainEval, hhMk]

private theorem chainFace_inner_gen {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (j : Fin (n + 2)) (hj0 : j.val ≠ 0) (hjL : j.val ≠ n + 1)
    (x : Fin (n + 2) → C.Obj) (m) (f) :
    (chainFace C M n j).toFun (hhMk C M (n + 1) (ChainExpr.gen x m f)) =
      chainFaceInner C M n x m f ⟨j.val - 1, by omega⟩ := by
  simp only [chainFace, hj0, hjL, ↓reduceDIte, liftHHChain, hhChainEval, hhMk]

/-- Simplicial identity `d_i ∘ d_{j+1} = d_j ∘ d_i` for `i ≤ j` on Hochschild chain generators. -/
private theorem chainFace_simplicial {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (i j : Fin (n + 2)) (hle : i.val ≤ j.val)
    (x : Fin (n + 3) → C.Obj)
    (m : (M.hom (x (Fin.last (n + 2))) (x 0)).Carrier)
    (f : (t : Fin (n + 2)) → (C.hom (x t.castSucc) (x t.succ)).Carrier) :
    (chainFace C M n i).toFun ((chainFace C M (n + 1) j.succ).toFun (hhMk C M (n + 2) (ChainExpr.gen x m f))) =
      (chainFace C M n j).toFun ((chainFace C M (n + 1) i.castSucc).toFun (hhMk C M (n + 2) (ChainExpr.gen x m f))) := by
  -- Helper: value of `chainFace` on a raw generator in terms of `finSuccAbove`.
  -- We handle the 3 boundary/inner cases for `i` and `j` cleanly!
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    by_cases hj0 : j.val = 0
    · -- i = 0, j = 0: d_0 ∘ d_1 = d_0 ∘ d_0
      have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      have h0c : (0 : Fin (n + 2)).castSucc = 0 := rfl
      rw [h0c, chainFace_inner_gen C M (n + 1) (0 : Fin (n + 2)).succ (by simp) (by simp),
          chainFace_zero_gen C M (n + 1)]
      change (chainFace C M n 0).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _)) =
        (chainFace C M n 0).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _))
      rw [chainFace_zero_gen, chainFace_zero_gen]
      dsimp only [chainFace0, chainFaceInner]
      refine chain_gen_eq C M n ?_ ?_ ?_
      · funext t; simp [dropObj, finSuccAbove]
      · simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.lt_irrefl, ↓reduceDIte]
        erw [castBi_actR, castBi_trans]
        exact M.actR_seq m (f 0) (f 1)
      · intro t
        simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.not_lt_zero, Nat.succ_ne_zero, ↓reduceDIte]
        rfl
    · by_cases hjL : j.val = n + 1
      · -- i = 0, j = n + 1: d_0 ∘ d_{n+2} = d_{n+1} ∘ d_0
        have hj_eq : j = Fin.last (n + 1) := Fin.ext hjL
        subst hj_eq
        have hLsucc : (Fin.last (n + 1)).succ = Fin.last (n + 2) := rfl
        have h0c : (0 : Fin (n + 2)).castSucc = 0 := rfl
        rw [hLsucc, h0c, chainFace_last_gen, chainFace_zero_gen]
        change (chainFace C M n 0).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _)) =
          (chainFace C M n (Fin.last (n + 1))).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _))
        rw [chainFace_zero_gen, chainFace_last_gen]
        dsimp only [chainFace0, chainFaceLast]
        refine chain_gen_eq C M n (funext fun _ => rfl) ?_ (fun _ => rfl)
        exact M.actL_actR (f (Fin.last (n + 1))) m (f 0)
      · -- i = 0, 1 ≤ j ≤ n: d_0 ∘ d_{j+1} = d_j ∘ d_0
        have hj1 : (j.succ).val ≠ 0 := by simp
        have hj2 : (j.succ).val ≠ n + 2 := by simp; omega
        have h0c : (0 : Fin (n + 2)).castSucc = 0 := rfl
        rw [h0c, chainFace_inner_gen C M (n + 1) j.succ hj1 hj2, chainFace_zero_gen C M (n + 1)]
        change (chainFace C M n 0).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _)) =
          (chainFace C M n j).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _))
        rw [chainFace_zero_gen, chainFace_inner_gen C M n j hj0 hjL]
        dsimp only [chainFace0, chainFaceInner]
        refine chain_gen_eq C M n ?_ ?_ ?_
        · funext t
          simp only [dropObj, finSuccAbove, Fin.val_succ, Fin.val_castSucc]
          split <;> split <;> (try omega) <;> rfl
        · have h0lt : (0 : Fin (n + 1)).val < (⟨j.succ.val - 1, by omega⟩ : Fin (n + 1)).val := by simp; omega
          rw [dif_pos h0lt]
          erw [castBi_actR, castBi_trans]
          rfl
        · intro t
          by_cases ht1 : t.val < j.val - 1
          · have ht1' : t.succ.val < (⟨j.succ.val - 1, by omega⟩ : Fin (n + 1)).val := by simp; omega
            simp only [ht1, ht1', ↓reduceDIte, castBi_trans]; rfl
          · by_cases ht2 : t.val = j.val - 1
            · have ht2' : ¬ t.succ.val < (⟨j.succ.val - 1, by omega⟩ : Fin (n + 1)).val := by simp; omega
              have ht2'' : t.succ.val = (⟨j.succ.val - 1, by omega⟩ : Fin (n + 1)).val := by simp; omega
              simp only [ht2, ht2'', Nat.lt_irrefl, ↓reduceDIte, castBi_trans]
              refine castBi_seq_pair _ _ _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
              · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
            · have ht3' : ¬ t.succ.val < (⟨j.succ.val - 1, by omega⟩ : Fin (n + 1)).val := by simp; omega
              have ht3'' : t.succ.val ≠ (⟨j.succ.val - 1, by omega⟩ : Fin (n + 1)).val := by simp; omega
              simp only [ht1, ht2, ht3', ht3'', ↓reduceDIte, castBi_trans]
  · by_cases hjL : j.val = n + 1
    · have hj_eq : j = Fin.last (n + 1) := Fin.ext hjL
      subst hj_eq
      by_cases hiL : i.val = n + 1
      · -- i = n + 1, j = n + 1: d_{n+1} ∘ d_{n+2} = d_{n+1} ∘ d_{n+1}
        have hi_eq : i = Fin.last (n + 1) := Fin.ext hiL
        subst hi_eq
        have hLsucc : (Fin.last (n + 1)).succ = Fin.last (n + 2) := rfl
        have h3 : (Fin.last (n + 1)).castSucc.val ≠ 0 := by simp
        have h4 : (Fin.last (n + 1)).castSucc.val ≠ n + 2 := by simp
        rw [hLsucc, chainFace_last_gen, chainFace_inner_gen C M (n + 1) (Fin.last (n + 1)).castSucc h3 h4]
        change (chainFace C M n (Fin.last (n + 1))).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _)) =
          (chainFace C M n (Fin.last (n + 1))).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _))
        rw [chainFace_last_gen, chainFace_last_gen]
        dsimp only [chainFaceLast, chainFaceInner]
        refine chain_gen_eq C M n ?_ ?_ ?_
        · funext t
          simp only [dropObj, finSuccAbove, Fin.val_castSucc, Fin.val_succ]
          rw [if_pos (by omega)]
        · simp only [Fin.val_last, Fin.val_castSucc, Nat.add_sub_cancel, Nat.lt_irrefl, ↓reduceDIte]
          erw [castBi_actL]
          exact congrArg (castBi (fun a b => (M.hom a b).Carrier) _ _)
            (M.actL_seq (f (Fin.last n).castSucc) (f (Fin.last (n + 1))) m).symm
        · intro t
          simp only [Fin.val_last, Fin.val_castSucc, Nat.add_sub_cancel, t.isLt, ↓reduceDIte]
      · -- 1 ≤ i ≤ n, j = n + 1: d_i ∘ d_{n+2} = d_{n+1} ∘ d_i
        have hLsucc : (Fin.last (n + 1)).succ = Fin.last (n + 2) := rfl
        have h3 : i.castSucc.val ≠ 0 := by simp [hi0]
        have h4 : i.castSucc.val ≠ n + 2 := by simp; have := i.isLt; omega
        rw [hLsucc, chainFace_last_gen, chainFace_inner_gen C M (n + 1) i.castSucc h3 h4]
        change (chainFace C M n i).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _)) =
          (chainFace C M n (Fin.last (n + 1))).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _))
        rw [chainFace_inner_gen C M n i hi0 hiL, chainFace_last_gen]
        dsimp only [chainFaceLast, chainFaceInner]
        refine chain_gen_eq C M n ?_ ?_ ?_
        · funext t
          simp only [dropObj, finSuccAbove, Fin.val_castSucc, Fin.val_succ]
          repeat (split <;> try rfl)
        · simp only [Fin.val_last, Fin.val_castSucc]
          have hnt1 : ¬ n < i.val - 1 := by omega
          have hnt2 : n ≠ i.val - 1 := by omega
          simp only [hnt1, hnt2, ↓reduceDIte]
          erw [castBi_actL, castBi_trans]
          rfl
        · intro t
          by_cases ht1 : t.val < i.val - 1
          · have ht1' : t.castSucc.val < (⟨i.castSucc.val - 1, by simp; omega⟩ : Fin (n + 1)).val := by simp; omega
            simp only [ht1, ht1', ↓reduceDIte, castBi_trans]
          · by_cases ht2 : t.val = i.val - 1
            · have ht2' : ¬ t.castSucc.val < (⟨i.castSucc.val - 1, by simp; omega⟩ : Fin (n + 1)).val := by simp; omega
              have ht2'' : t.castSucc.val = (⟨i.castSucc.val - 1, by simp; omega⟩ : Fin (n + 1)).val := by simp; omega
              simp only [ht2, ht2'', Nat.lt_irrefl, ↓reduceDIte, castBi_trans]
              refine castBi_seq_pair _ _ _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
              · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
            · have ht3' : ¬ t.castSucc.val < (⟨i.castSucc.val - 1, by simp; omega⟩ : Fin (n + 1)).val := by simp; omega
              have ht3'' : t.castSucc.val ≠ (⟨i.castSucc.val - 1, by simp; omega⟩ : Fin (n + 1)).val := by simp; omega
              simp only [ht1, ht2, ht3', ht3'', ↓reduceDIte, castBi_trans]; rfl
    · -- 1 ≤ i ≤ j ≤ n: both inner faces!
      have hi1 : i.castSucc.val ≠ 0 := by simp [hi0]
      have hi2 : i.castSucc.val ≠ n + 2 := by simp; have := i.isLt; omega
      have hj0 : j.val ≠ 0 := by omega
      have hj1 : j.succ.val ≠ 0 := by simp
      have hj2 : j.succ.val ≠ n + 2 := by simp; omega
      have hiL : i.val ≠ n + 1 := by omega
      rw [chainFace_inner_gen C M (n + 1) j.succ hj1 hj2,
          chainFace_inner_gen C M (n + 1) i.castSucc hi1 hi2]
      change (chainFace C M n i).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _)) =
        (chainFace C M n j).toFun (hhMk C M (n + 1) (ChainExpr.gen _ _ _))
      rw [chainFace_inner_gen C M n i hi0 hiL, chainFace_inner_gen C M n j hj0 hjL]
      dsimp only [chainFaceInner]
      refine chain_gen_eq C M n ?_ ?_ ?_
      · funext t
        have h := finSuccAbove_simplicial i j hle t
        exact congrArg x (by
          have hi'' : (⟨i.castSucc.val - 1, by simp; omega⟩ : Fin (n + 1)).succ.castSucc = i.castSucc := Fin.ext (by simp; omega)
          have hj'' : (⟨j.succ.val - 1, by simp; omega⟩ : Fin (n + 1)).succ.castSucc = j.succ := Fin.ext (by simp)
          have hi' : (⟨i.val - 1, by omega⟩ : Fin n).succ.castSucc = i := Fin.ext (by simp; omega)
          have hj' : (⟨j.val - 1, by omega⟩ : Fin n).succ.castSucc = j := Fin.ext (by simp; omega)
          change finSuccAbove _ (finSuccAbove _ t) = finSuccAbove _ (finSuccAbove _ t)
          rw [hj'', hi'', hi', hj']
          exact h)
      · simp only [castBi_trans]
      · intro t
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
        by_cases h1 : t.val < i.val - 1
        · have h1b : t.val < j.val := by omega
          have h1c : t.val < j.val - 1 := by omega
          simp only [h1, h1b, h1c, ↓reduceDIte, castBi_trans]
        · by_cases h2 : t.val = i.val - 1
          · by_cases hij : i.val = j.val
            · -- Adjacent inner faces `i = j`: `(f_{i-1} ≫ f_i) ≫ f_{i+1} = f_{i-1} ≫ (f_i ≫ f_{i+1})`!
              have hlt1 : ¬ t.val < i.val - 1 := h1
              have hlt2 : ¬ i.val - 1 < j.val - 1 := by omega
              have heq2 : i.val - 1 = j.val - 1 := by omega
              have hlt3 : i.val - 1 < j.val := by omega
              have hlt4 : ¬ (i.val - 1 + 1) < j.val := by omega
              have heq4 : i.val - 1 + 1 = j.val := by omega
              have hlt5 : ¬ (j.val - 1) < i.val - 1 := by omega
              have heq5 : j.val - 1 = i.val - 1 := by omega
              have hlt6 : ¬ (j.val - 1 + 1) < i.val - 1 := by omega
              have hne6 : j.val - 1 + 1 ≠ i.val - 1 := by omega
              have hlt3' : j.val - 1 < j.val := by omega
              have hlt4' : ¬ (j.val - 1 + 1) < j.val := by omega
              have heq4' : j.val - 1 + 1 = j.val := by omega
              have hlt6' : ¬ (j.val - 1 + 1) < j.val - 1 := by omega
              have hne6' : j.val - 1 + 1 ≠ j.val - 1 := by omega
              have hlt6'' : ¬ j.val < j.val - 1 := by omega
              have hne6'' : j.val ≠ j.val - 1 := by omega
              have hlt1' : ¬ i.val - 1 < i.val - 1 := Nat.lt_irrefl _
              simp only [h2, heq2, hlt3', heq4', hlt6'', hne6'',
                         Nat.lt_irrefl, ↓reduceDIte, castBi_trans]
              refine castBi_seq_assoc_eq _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ _ _
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
              · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
              · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
            · -- Non-adjacent inner faces `i < j`: disjoint slots!
              have hlt2 : i.val - 1 < j.val - 1 := by omega
              have hlt3 : i.val - 1 < j.val := by omega
              have hlt4 : i.val - 1 + 1 < j.val := by omega
              simp only [h2, hlt2, hlt3, hlt4, Nat.lt_irrefl, ↓reduceDIte, castBi_trans]
              refine castBi_seq_cast_pair _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
              · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
              · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
          · by_cases h3 : t.val < j.val - 1
            · have h3b : t.val + 1 < j.val := by omega
              simp only [h1, h2, h3, h3b, ↓reduceDIte, castBi_trans]; rfl
            · by_cases h4 : t.val = j.val - 1
              · have h4b : ¬ (j.val - 1 + 1) < j.val := by omega
                have h4c : j.val - 1 + 1 = j.val := by omega
                have h4d : ¬ (j.val - 1) < i.val - 1 := by omega
                have h4e : j.val - 1 ≠ i.val - 1 := by omega
                have h4f : ¬ (j.val - 1 + 1) < i.val - 1 := by omega
                have h4g : j.val - 1 + 1 ≠ i.val - 1 := by omega
                have h4f' : ¬ j.val < i.val - 1 := by omega
                have h4g' : j.val ≠ i.val - 1 := by omega
                simp only [h4, h4c, h4d, h4e, h4f', h4g',
                           Nat.lt_irrefl, ↓reduceDIte, castBi_trans]
                symm; refine castBi_seq_cast_pair _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
                · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
              · have h5b : ¬ (t.val + 1) < j.val := by omega
                have h5c : t.val + 1 ≠ j.val := by omega
                have h5d : ¬ (t.val + 1) < i.val - 1 := by omega
                have h5e : t.val + 1 ≠ i.val - 1 := by omega
                simp only [h1, h2, h3, h4, h5b, h5c, h5d, h5e,
                           ↓reduceDIte, castBi_trans]

private theorem hochschildBoundary_comp_self {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (c : (HHChain C M (n + 2)).Carrier) :
    (hochschildBoundary C M n).toFun ((hochschildBoundary C M (n + 1)).toFun c) = (HHChain C M n).zero := by
  rw [hochschildBoundary_eq_finSum C M (n + 1) c, linMap_finSum]
  let H := HHChain C M n
  have hterm : ∀ j : Fin (n + 3),
      (hochschildBoundary C M n).toFun ((HHChain C M (n + 1)).signSmul j.val ((chainFace C M (n + 1) j).toFun c)) =
        H.finSum (n + 2) (fun i => H.signSmul (i.val + j.val)
          ((chainFace C M n i).toFun ((chainFace C M (n + 1) j).toFun c))) := by
    intro j
    rw [linMap_signSmul, hochschildBoundary_eq_finSum, ← finSum_signSmul]
    apply finSum_congr; intro i
    rw [← signSmul_add_nat, Nat.add_comm]
  rw [finSum_congr H _ _ hterm, finSum_swap]
  apply simplicial_double_sum_zero H (n + 1)
    (fun j i => (chainFace C M n i).toFun ((chainFace C M (n + 1) j).toFun c))
  intro i j hle
  refine hhChain_ind (P := fun c => (chainFace C M n i).toFun ((chainFace C M (n + 1) j.succ).toFun c) = (chainFace C M n j).toFun ((chainFace C M (n + 1) i.castSucc).toFun c)) ?_ (fun x m f => chainFace_simplicial C M n i j hle x m f) ?_ ?_ ?_ c
  · rw [linMap_zero, linMap_zero, linMap_zero, linMap_zero]
  · intro a b iha ihb
    rw [(chainFace C M (n + 1) j.succ).map_add, (chainFace C M n i).map_add,
        (chainFace C M (n + 1) i.castSucc).map_add, (chainFace C M n j).map_add, iha, ihb]
  · intro a iha
    rw [linMap_neg, linMap_neg, linMap_neg, linMap_neg, iha]
  · intro r a iha
    rw [(chainFace C M (n + 1) j.succ).map_smul, (chainFace C M n i).map_smul,
        (chainFace C M (n + 1) i.castSucc).map_smul, (chainFace C M n j).map_smul, iha]

/-- Discrete intermediate value lemma: if `x 0` is `inr` and `x (Fin.last n)` is `inl`,
    then some adjacent step goes `inr → inl`. -/
private theorem exists_inr_to_inl {α β : Type} :
    ∀ (n : Nat) (x : Fin (n + 1) → Sum α β),
      (∃ b, x 0 = Sum.inr b) → (∃ a, x (Fin.last n) = Sum.inl a) →
      ∃ (i : Fin n) (b : β) (a : α), x i.castSucc = Sum.inr b ∧ x i.succ = Sum.inl a
  | 0, x, ⟨b, hb⟩, ⟨a, ha⟩ => by
    have h0 : x 0 = x (Fin.last 0) := rfl
    rw [hb, ha] at h0; cases h0
  | n + 1, x, ⟨b0, hb0⟩, ⟨al, hal⟩ => by
    cases h1 : x (Fin.last n).castSucc with
    | inl a' =>
      rcases exists_inr_to_inl n (fun i => x i.castSucc) ⟨b0, hb0⟩ ⟨a', h1⟩ with ⟨i, b, a, hL, hR⟩
      exact ⟨i.castSucc, b, a, hL, hR⟩
    | inr b' =>
      exact ⟨Fin.last n, b', al, h1, hal⟩

/-- If a cyclic tuple of objects in `A ⊕ B` is neither all-`inl` nor all-`inr`,
    then either `x (Fin.last n) = inr ∧ x 0 = inl` or some `i : Fin n` has `x i.castSucc = inr ∧ x i.succ = inl`. -/
private theorem exists_cycle_inr_to_inl {α β : Type} (n : Nat) (x : Fin (n + 1) → Sum α β)
    (h1 : ∃ i, ∃ a, x i = Sum.inl a) (h2 : ∃ j, ∃ b, x j = Sum.inr b) :
    ((∃ b, x (Fin.last n) = Sum.inr b) ∧ (∃ a, x 0 = Sum.inl a)) ∨
    (∃ (i : Fin n) (b : β) (a : α), x i.castSucc = Sum.inr b ∧ x i.succ = Sum.inl a) := by
  cases h0 : x 0 with
  | inr b0 =>
    cases hL : x (Fin.last n) with
    | inl aL =>
      exact Or.inr (exists_inr_to_inl n x ⟨b0, h0⟩ ⟨aL, hL⟩)
    | inr bL =>
      rcases h1 with ⟨i, a, hi⟩
      -- Walk from `0` (`inr`) to `i` (`inl`):
      have hsub : ∀ (m : Nat) (hm : m ≤ n), (∃ a', x ⟨m, by omega⟩ = Sum.inl a') →
          ∃ (k : Fin n) (b : β) (a : α), x k.castSucc = Sum.inr b ∧ x k.succ = Sum.inl a := by
        intro m
        induction m with
        | zero => intro _ ⟨a', ha'⟩; have h0' : x ⟨0, by omega⟩ = Sum.inr b0 := h0; rw [h0'] at ha'; cases ha'
        | succ m ih =>
          intro hm ⟨a', ha'⟩
          cases hm1 : x ⟨m, by omega⟩ with
          | inl a'' => exact ih (by omega) ⟨a'', hm1⟩
          | inr b'' => exact ⟨⟨m, by omega⟩, b'', a', hm1, ha'⟩
      exact Or.inr (hsub i.val (by omega) ⟨a, hi⟩)
  | inl a0 =>
    cases hL : x (Fin.last n) with
    | inr bL => exact Or.inl ⟨⟨bL, rfl⟩, ⟨a0, rfl⟩⟩
    | inl aL =>
      rcases h2 with ⟨j, b, hj⟩
      -- Walk from `j` (`inr`) to `Fin.last n` (`inl`):
      have hsub : ∀ (d : Nat) (k : Nat) (hk : k + d = n), (∃ b', x ⟨k, by omega⟩ = Sum.inr b') →
          ∃ (t : Fin n) (b : β) (a : α), x t.castSucc = Sum.inr b ∧ x t.succ = Sum.inl a := by
        intro d
        induction d with
        | zero =>
          intro k hk ⟨b', hb'⟩
          have heq : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
          rw [heq, hL] at hb'; cases hb'
        | succ d ih =>
          intro k hk ⟨b', hb'⟩
          cases hk1 : x ⟨k + 1, by omega⟩ with
          | inl a'' => exact ⟨⟨k, by omega⟩, b', a'', hb', hk1⟩
          | inr b'' => exact ih (k + 1) (by omega) ⟨b'', hk1⟩
      exact Or.inr (hsub (n - j.val) j.val (by omega) ⟨b, hj⟩)

private theorem hhChain_extPhi_eq_zero {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (c : (HHChain (gluedCat A B φ) (extPhi A B φ) n).Carrier) :
    c = (HHChain (gluedCat A B φ) (extPhi A B φ) n).zero := by
  let C := gluedCat A B φ
  let M := extPhi A B φ
  let H := HHChain C M n
  induction c using Quot.ind with | _ e =>
  induction e with
  | zero => rfl
  | gen x m f =>
    cases hL : x (Fin.last n) with
    | inr bL =>
      have hm : m = (M.hom (x (Fin.last n)) (x 0)).zero := by
        have h0_cases : (∃ a0, x 0 = Sum.inl a0) ∨ (∃ b0, x 0 = Sum.inr b0) := by
          cases x 0 with | inl a0 => exact Or.inl ⟨a0, rfl⟩ | inr b0 => exact Or.inr ⟨b0, rfl⟩
        rcases h0_cases with ⟨a0, h0⟩ | ⟨b0, h0⟩
        · exact hom_eq_zero_of_eq M.hom hL h0 (fun _ => rfl) m
        · exact hom_eq_zero_of_eq M.hom hL h0 (fun _ => rfl) m
      rw [hm]; exact chain_gen_zero_m C M n x f
    | inl aL =>
      cases h0 : x 0 with
      | inl a0 =>
        have hm : m = (M.hom (x (Fin.last n)) (x 0)).zero :=
          hom_eq_zero_of_eq M.hom hL h0 (fun _ => rfl) m
        rw [hm]; exact chain_gen_zero_m C M n x f
      | inr b0 =>
        rcases exists_inr_to_inl n x ⟨b0, h0⟩ ⟨aL, hL⟩ with ⟨i, bi, ai, hiL, hiR⟩
        have hfi : f i = (C.hom (x i.castSucc) (x i.succ)).zero :=
          hom_eq_zero_of_eq C.hom hiL hiR (fun _ => rfl) (f i)
        exact chain_gen_zero_at C M n x m f i hfi
  | add a b iha ihb =>
    change H.add (Quot.mk _ a) (Quot.mk _ b) = H.zero
    rw [iha, ihb, H.zero_add]
  | neg a iha =>
    change H.neg (Quot.mk _ a) = H.zero
    rw [iha, mod_neg_zero]
  | smul r a iha =>
    change H.smul r (Quot.mk _ a) = H.zero
    rw [iha, mod_smul_zero]

/-- Decidable check whether all objects in `x : Fin m → Sum α β` are `inl`, returning the extracted tuple. -/
private def extractInl {α β : Type} :
    ∀ (m : Nat), (Fin m → Sum α β) → Option (Fin m → α)
  | 0, _ => some (fun i => Fin.elim0 i)
  | m + 1, x =>
    match extractInl m (fun i => x i.castSucc), x (Fin.last m) with
    | some a, Sum.inl al =>
      some (fun i => if h : i.val < m then a ⟨i.val, h⟩ else al)
    | _, _ => none

private theorem extractInl_spec {α β : Type} :
    ∀ (m : Nat) (x : Fin m → Sum α β) (a : Fin m → α),
      extractInl m x = some a → ∀ i, x i = Sum.inl (a i)
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, x, a, h, i => by
    simp only [extractInl] at h
    cases hrec : extractInl m (fun j => x j.castSucc) with
    | none => rw [hrec] at h; cases h
    | some a' =>
      rw [hrec] at h
      cases hlast : x (Fin.last m) with
      | inr b => rw [hlast] at h; cases h
      | inl al =>
        rw [hlast] at h
        injection h with ha
        subst ha
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte]
          have := extractInl_spec m (fun j => x j.castSucc) a' hrec ⟨i.val, hi⟩
          exact this
        · simp only [hi, ↓reduceDIte]
          have heq : i = Fin.last m := Fin.ext (by simp; omega)
          rw [heq, hlast]

private theorem extractInl_none {α β : Type} :
    ∀ (m : Nat) (x : Fin m → Sum α β),
      extractInl m x = none → ∃ i b, x i = Sum.inr b
  | 0, _, h => by simp [extractInl] at h
  | m + 1, x, h => by
    simp only [extractInl] at h
    cases hrec : extractInl m (fun j => x j.castSucc) with
    | none =>
      rcases extractInl_none m (fun j => x j.castSucc) hrec with ⟨i, b, hi⟩
      exact ⟨i.castSucc, b, hi⟩
    | some a' =>
      rw [hrec] at h
      cases hlast : x (Fin.last m) with
      | inl al => rw [hlast] at h; cases h
      | inr bl => exact ⟨Fin.last m, bl, hlast⟩

private theorem extractInl_inl {α β : Type} (m : Nat) (a : Fin m → α) :
    ∃ a', extractInl m (fun i => (Sum.inl (a i) : Sum α β)) = some a' ∧ a' = a := by
  cases h : extractInl m (fun i => (Sum.inl (a i) : Sum α β)) with
  | none =>
    rcases extractInl_none m _ h with ⟨i, b, hi⟩
    cases hi
  | some a' =>
    refine ⟨a', rfl, funext (fun i => ?_)⟩
    have := extractInl_spec m _ a' h i
    injection this with heq
    exact heq.symm

/-- Decidable check whether all objects in `x : Fin m → Sum α β` are `inr`, returning the extracted tuple. -/
private def extractInr {α β : Type} :
    ∀ (m : Nat), (Fin m → Sum α β) → Option (Fin m → β)
  | 0, _ => some (fun i => Fin.elim0 i)
  | m + 1, x =>
    match extractInr m (fun i => x i.castSucc), x (Fin.last m) with
    | some b, Sum.inr bl =>
      some (fun i => if h : i.val < m then b ⟨i.val, h⟩ else bl)
    | _, _ => none

private theorem extractInr_spec {α β : Type} :
    ∀ (m : Nat) (x : Fin m → Sum α β) (b : Fin m → β),
      extractInr m x = some b → ∀ i, x i = Sum.inr (b i)
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, x, b, h, i => by
    simp only [extractInr] at h
    cases hrec : extractInr m (fun j => x j.castSucc) with
    | none => rw [hrec] at h; cases h
    | some b' =>
      rw [hrec] at h
      cases hlast : x (Fin.last m) with
      | inl a => rw [hlast] at h; cases h
      | inr bl =>
        rw [hlast] at h
        injection h with hb
        subst hb
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte]
          exact extractInr_spec m (fun j => x j.castSucc) b' hrec ⟨i.val, hi⟩
        · simp only [hi, ↓reduceDIte]
          have heq : i = Fin.last m := Fin.ext (by simp; omega)
          rw [heq, hlast]

private theorem extractInr_none {α β : Type} :
    ∀ (m : Nat) (x : Fin m → Sum α β),
      extractInr m x = none → ∃ i a, x i = Sum.inl a
  | 0, _, h => by simp [extractInr] at h
  | m + 1, x, h => by
    simp only [extractInr] at h
    cases hrec : extractInr m (fun j => x j.castSucc) with
    | none =>
      rcases extractInr_none m (fun j => x j.castSucc) hrec with ⟨i, a, hi⟩
      exact ⟨i.castSucc, a, hi⟩
    | some b' =>
      rw [hrec] at h
      cases hlast : x (Fin.last m) with
      | inr bl => rw [hlast] at h; cases h
      | inl al => exact ⟨Fin.last m, al, hlast⟩

private theorem extractInr_inr {α β : Type} (m : Nat) (b : Fin m → β) :
    ∃ b', extractInr m (fun i => (Sum.inr (b i) : Sum α β)) = some b' ∧ b' = b := by
  cases h : extractInr m (fun i => (Sum.inr (b i) : Sum α β)) with
  | none =>
    rcases extractInr_none m _ h with ⟨i, a, hi⟩
    cases hi
  | some b' =>
    refine ⟨b', rfl, funext (fun i => ?_)⟩
    have := extractInr_spec m _ b' h i
    injection this with heq
    exact heq.symm

/-- Projection `C_n(𝒞) → C_n(A) ⊕ C_n(B)`. -/
private def chainToProdGen {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (x : Fin (n + 1) → Sum A.Obj B.Obj)
    (m : ((gluedCat A B φ).hom (x (Fin.last n)) (x 0)).Carrier)
    (f : (i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) :
    (prodMod (HHChain A (diagBimodule A) n) (HHChain B (diagBimodule B) n)).Carrier :=
  match hA : extractInl (n + 1) x with
  | some a =>
    have hx : ∀ i, x i = Sum.inl (a i) := extractInl_spec (n + 1) x a hA
    let mA : (A.hom (a (Fin.last n)) (a 0)).Carrier :=
      castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx (Fin.last n)) (hx 0) m
    let fA : (i : Fin n) → (A.hom (a i.castSucc) (a i.succ)).Carrier := fun i =>
      castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)
    (hhMk A (diagBimodule A) n (ChainExpr.gen a mA fA), (HHChain B (diagBimodule B) n).zero)
  | none =>
    match hB : extractInr (n + 1) x with
    | some b =>
      have hx : ∀ i, x i = Sum.inr (b i) := extractInr_spec (n + 1) x b hB
      let mB : (B.hom (b (Fin.last n)) (b 0)).Carrier :=
        castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx (Fin.last n)) (hx 0) m
      let fB : (i : Fin n) → (B.hom (b i.castSucc) (b i.succ)).Carrier := fun i =>
        castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)
      ((HHChain A (diagBimodule A) n).zero, hhMk B (diagBimodule B) n (ChainExpr.gen b mB fB))
    | none => (prodMod (HHChain A (diagBimodule A) n) (HHChain B (diagBimodule B) n)).zero

private def chainToProd {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
           (prodMod (HHChain A (diagBimodule A) n) (HHChain B (diagBimodule B) n)) :=
  let PA := HHChain A (diagBimodule A) n
  let PB := HHChain B (diagBimodule B) n
  let P := prodMod PA PB
  liftHHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n P (chainToProdGen A B φ n)
    (fun x m₁ m₂ f => by
      dsimp only [chainToProdGen]
      split
      · rename_i a hA
        have hx := extractInl_spec (n + 1) x a hA
        apply Prod.ext
        · exact Eq.trans
            (congrArg (fun u => hhMk A (diagBimodule A) n (ChainExpr.gen a u _))
              (castBi_add (fun u v : Sum A.Obj B.Obj => (gluedCat A B φ).hom u v) (hx (Fin.last n)) (hx 0) m₁ m₂))
            (Quot.sound (ChainRel.gen_add_m a _ _ _))
        · exact (PB.zero_add PB.zero).symm
      · split
        · rename_i b hB
          have hx := extractInr_spec (n + 1) x b hB
          apply Prod.ext
          · exact (PA.zero_add PA.zero).symm
          · exact Eq.trans
              (congrArg (fun u => hhMk B (diagBimodule B) n (ChainExpr.gen b u _))
                (castBi_add (fun u v : Sum A.Obj B.Obj => (gluedCat A B φ).hom u v) (hx (Fin.last n)) (hx 0) m₁ m₂))
              (Quot.sound (ChainRel.gen_add_m b _ _ _))
        · exact (P.zero_add P.zero).symm)
    (fun x r m f => by
      dsimp only [chainToProdGen]
      split
      · rename_i a hA
        have hx := extractInl_spec (n + 1) x a hA
        apply Prod.ext
        · exact Eq.trans
            (congrArg (fun u => hhMk A (diagBimodule A) n (ChainExpr.gen a u _))
              (castBi_smul (fun u v : Sum A.Obj B.Obj => (gluedCat A B φ).hom u v) (hx (Fin.last n)) (hx 0) r m))
            (Quot.sound (ChainRel.gen_smul_m a r _ _))
        · exact (mod_smul_zero PB r).symm
      · split
        · rename_i b hB
          have hx := extractInr_spec (n + 1) x b hB
          apply Prod.ext
          · exact (mod_smul_zero PA r).symm
          · exact Eq.trans
              (congrArg (fun u => hhMk B (diagBimodule B) n (ChainExpr.gen b u _))
                (castBi_smul (fun u v : Sum A.Obj B.Obj => (gluedCat A B φ).hom u v) (hx (Fin.last n)) (hx 0) r m))
              (Quot.sound (ChainRel.gen_smul_m b r _ _))
        · exact (mod_smul_zero P r).symm)
    (fun x m f j v₁ v₂ => by
      dsimp only [chainToProdGen]
      split
      · rename_i a hA
        have hx := extractInl_spec (n + 1) x a hA
        have hupd : ∀ w,
            (fun i : Fin n => castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx i.castSucc) (hx i.succ) (updateSlot f j w i)) =
            @updateSlot k A n a (fun i : Fin n => castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)) j
              (castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx j.castSucc) (hx j.succ) w) := by
          intro w; funext i
          by_cases hi : i = j
          · subst hi; simp [updateSlot]
          · simp [updateSlot, hi]
        apply Prod.ext
        · simp only [hupd]
          exact Eq.trans
            (congrArg (fun u => hhMk A (diagBimodule A) n (ChainExpr.gen a _ (@updateSlot k A n a _ j u)))
              (castBi_add (fun u v : Sum A.Obj B.Obj => (gluedCat A B φ).hom u v) (hx j.castSucc) (hx j.succ) v₁ v₂))
            (Quot.sound (ChainRel.gen_add_f a _ _ j _ _))
        · exact (PB.zero_add PB.zero).symm
      · split
        · rename_i b hB
          have hx := extractInr_spec (n + 1) x b hB
          have hupd : ∀ w,
              (fun i : Fin n => castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx i.castSucc) (hx i.succ) (updateSlot f j w i)) =
              @updateSlot k B n b (fun i : Fin n => castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)) j
                (castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx j.castSucc) (hx j.succ) w) := by
            intro w; funext i
            by_cases hi : i = j
            · subst hi; simp [updateSlot]
            · simp [updateSlot, hi]
          apply Prod.ext
          · exact (PA.zero_add PA.zero).symm
          · simp only [hupd]
            exact Eq.trans
              (congrArg (fun u => hhMk B (diagBimodule B) n (ChainExpr.gen b _ (@updateSlot k B n b _ j u)))
                (castBi_add (fun u v : Sum A.Obj B.Obj => (gluedCat A B φ).hom u v) (hx j.castSucc) (hx j.succ) v₁ v₂))
              (Quot.sound (ChainRel.gen_add_f b _ _ j _ _))
        · exact (P.zero_add P.zero).symm)
    (fun x m f j r v => by
      dsimp only [chainToProdGen]
      split
      · rename_i a hA
        have hx := extractInl_spec (n + 1) x a hA
        have hupd : ∀ w,
            (fun i : Fin n => castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx i.castSucc) (hx i.succ) (updateSlot f j w i)) =
            @updateSlot k A n a (fun i : Fin n => castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)) j
              (castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx j.castSucc) (hx j.succ) w) := by
          intro w; funext i
          by_cases hi : i = j
          · subst hi; simp [updateSlot]
          · simp [updateSlot, hi]
        apply Prod.ext
        · simp only [hupd]
          exact Eq.trans
            (congrArg (fun u => hhMk A (diagBimodule A) n (ChainExpr.gen a _ (@updateSlot k A n a _ j u)))
              (castBi_smul (fun u v : Sum A.Obj B.Obj => (gluedCat A B φ).hom u v) (hx j.castSucc) (hx j.succ) r v))
            (Quot.sound (ChainRel.gen_smul_f a _ _ j r _))
        · exact (mod_smul_zero PB r).symm
      · split
        · rename_i b hB
          have hx := extractInr_spec (n + 1) x b hB
          have hupd : ∀ w,
              (fun i : Fin n => castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx i.castSucc) (hx i.succ) (updateSlot f j w i)) =
              @updateSlot k B n b (fun i : Fin n => castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)) j
                (castBi (fun u v : Sum A.Obj B.Obj => ((gluedCat A B φ).hom u v).Carrier) (hx j.castSucc) (hx j.succ) w) := by
            intro w; funext i
            by_cases hi : i = j
            · subst hi; simp [updateSlot]
            · simp [updateSlot, hi]
          apply Prod.ext
          · exact (mod_smul_zero PA r).symm
          · simp only [hupd]
            exact Eq.trans
              (congrArg (fun u => hhMk B (diagBimodule B) n (ChainExpr.gen b _ (@updateSlot k B n b _ j u)))
                (castBi_smul (fun u v : Sum A.Obj B.Obj => (gluedCat A B φ).hom u v) (hx j.castSucc) (hx j.succ) r v))
              (Quot.sound (ChainRel.gen_smul_f b _ _ j r _))
        · exact (mod_smul_zero P r).symm)

/-- Inclusion `C_n(A) → C_n(𝒞)`. -/
private def chainInl {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (HHChain A (diagBimodule A) n) (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) :=
  let C := gluedCat A B φ
  liftHHChain A (diagBimodule A) n (HHChain C (diagBimodule C) n)
    (fun a m f => Quot.mk (ChainRel C (diagBimodule C) n) (ChainExpr.gen (fun i => Sum.inl (a i)) m f))
    (fun _ _ _ _ => Quot.sound (ChainRel.gen_add_m _ _ _ _))
    (fun _ _ _ _ => Quot.sound (ChainRel.gen_smul_m _ _ _ _))
    (fun _ _ _ j _ _ => Quot.sound (ChainRel.gen_add_f _ _ _ j _ _))
    (fun _ _ _ j _ _ => Quot.sound (ChainRel.gen_smul_f _ _ _ j _ _))

/-- Inclusion `C_n(B) → C_n(𝒞)`. -/
private def chainInr {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (HHChain B (diagBimodule B) n) (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) :=
  let C := gluedCat A B φ
  liftHHChain B (diagBimodule B) n (HHChain C (diagBimodule C) n)
    (fun b m f => Quot.mk (ChainRel C (diagBimodule C) n) (ChainExpr.gen (fun i => Sum.inr (b i)) m f))
    (fun _ _ _ _ => Quot.sound (ChainRel.gen_add_m _ _ _ _))
    (fun _ _ _ _ => Quot.sound (ChainRel.gen_smul_m _ _ _ _))
    (fun _ _ _ j _ _ => Quot.sound (ChainRel.gen_add_f _ _ _ j _ _))
    (fun _ _ _ j _ _ => Quot.sound (ChainRel.gen_smul_f _ _ _ j _ _))

/-- Inverse `C_n(A) ⊕ C_n(B) → C_n(𝒞)`. -/
private def chainFromProd {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (prodMod (HHChain A (diagBimodule A) n) (HHChain B (diagBimodule B) n))
           (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) :=
  let C := gluedCat A B φ
  let HC := HHChain C (diagBimodule C) n
  let iA := chainInl A B φ n
  let iB := chainInr A B φ n
  { toFun := fun p => HC.add (iA.toFun p.1) (iB.toFun p.2)
    map_add := fun p q => by
      change HC.add (iA.toFun ((HHChain A _ n).add p.1 q.1)) (iB.toFun ((HHChain B _ n).add p.2 q.2)) = _
      rw [iA.map_add, iB.map_add, mod_add_four]
    map_smul := fun r p => by
      change HC.add (iA.toFun ((HHChain A _ n).smul r p.1)) (iB.toFun ((HHChain B _ n).smul r p.2)) = _
      rw [iA.map_smul, iB.map_smul, HC.smul_add] }

/-- Strict chain isomorphism `C_n(𝒞) ≅ C_n(A) ⊕ C_n(B)`. -/
private def chainSplitEquiv {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinEquiv (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
             (prodMod (HHChain A (diagBimodule A) n) (HHChain B (diagBimodule B) n)) :=
  let C := gluedCat A B φ
  let HC := HHChain C (diagBimodule C) n
  let HA := HHChain A (diagBimodule A) n
  let HB := HHChain B (diagBimodule B) n
  let P := prodMod HA HB
  { toMap := chainToProd A B φ n
    invMap := chainFromProd A B φ n
    left_inv := fun c => by
      refine hhChain_ind (P := fun c => (chainFromProd A B φ n).toFun ((chainToProd A B φ n).toFun c) = c) ?_ ?_ ?_ ?_ ?_ c
      · rw [linMap_zero, linMap_zero]
      · intro x m f
        dsimp only [hhMk, chainToProd, chainToProdGen, chainFromProd, liftHHChain, hhChainEval]
        split
        · rename_i a hA
          rw [linMap_zero (chainInr A B φ n), mod_add_zero]
          have hx : x = fun i => Sum.inl (a i) := funext (extractInl_spec (n + 1) x a hA)
          revert m f hA; rw [hx]; intro m f _
          exact (chain_gen_eq C (diagBimodule C) n rfl rfl (fun _ => rfl)).symm
        · rename_i hA
          split
          · rename_i b hB
            rw [linMap_zero (chainInl A B φ n), HC.zero_add]
            have hx : x = fun i => Sum.inr (b i) := funext (extractInr_spec (n + 1) x b hB)
            revert m f hA hB; rw [hx]; intro m f _ _
            exact (chain_gen_eq C (diagBimodule C) n rfl rfl (fun _ => rfl)).symm
          · rename_i hB
            change HC.add ((chainInl A B φ n).toFun HA.zero) ((chainInr A B φ n).toFun HB.zero) = _
            rw [linMap_zero (chainInl A B φ n), linMap_zero (chainInr A B φ n), HC.zero_add]
            rcases exists_cycle_inr_to_inl n x (extractInr_none (n + 1) x hB) (extractInl_none (n + 1) x hA) with
              ⟨⟨bL, hL⟩, ⟨a0, h0⟩⟩ | ⟨i, bi, ai, hiL, hiR⟩
            · have hm : m = (C.hom (x (Fin.last n)) (x 0)).zero :=
                hom_eq_zero_of_eq C.hom hL h0 (fun _ => rfl) m
              rw [hm]; exact (chain_gen_zero_m C (diagBimodule C) n x f).symm
            · have hfi : f i = (C.hom (x i.castSucc) (x i.succ)).zero :=
                hom_eq_zero_of_eq C.hom hiL hiR (fun _ => rfl) (f i)
              exact (chain_gen_zero_at C (diagBimodule C) n x m f i hfi).symm
      · intro a b iha ihb
        rw [(chainToProd A B φ n).map_add, (chainFromProd A B φ n).map_add, iha, ihb]
      · intro a iha
        rw [linMap_neg, linMap_neg, iha]
      · intro r a iha
        rw [(chainToProd A B φ n).map_smul, (chainFromProd A B φ n).map_smul, iha]
    right_inv := fun ⟨ca, cb⟩ => by
      have hA : ∀ c : HA.Carrier, (chainToProd A B φ n).toFun ((chainInl A B φ n).toFun c) = (c, HB.zero) := by
        intro c
        refine hhChain_ind (P := fun c => (chainToProd A B φ n).toFun ((chainInl A B φ n).toFun c) = (c, HB.zero)) ?_ ?_ ?_ ?_ ?_ c
        · rw [linMap_zero, linMap_zero]; rfl
        · intro a m f
          rcases extractInl_inl (n + 1) a with ⟨a', ha', heq⟩
          rw [heq] at ha'
          dsimp only [hhMk, chainInl, chainToProd, chainToProdGen, liftHHChain, hhChainEval]
          split
          · rename_i a'' hA
            rw [ha'] at hA; injection hA with haeq; subst haeq
            apply Prod.ext
            · exact chain_gen_eq A (diagBimodule A) n rfl rfl (fun _ => rfl)
            · rfl
          · rename_i hA; rw [ha'] at hA; cases hA
        · intro u v ihu ihv
          rw [(chainInl A B φ n).map_add, (chainToProd A B φ n).map_add, ihu, ihv]
          exact Prod.ext rfl (HB.zero_add HB.zero)
        · intro u ihu
          rw [linMap_neg, linMap_neg, ihu]
          exact Prod.ext rfl (mod_neg_zero HB)
        · intro r u ihu
          rw [(chainInl A B φ n).map_smul, (chainToProd A B φ n).map_smul, ihu]
          exact Prod.ext rfl (mod_smul_zero HB r)
      have hB : ∀ c : HB.Carrier, (chainToProd A B φ n).toFun ((chainInr A B φ n).toFun c) = (HA.zero, c) := by
        intro c
        refine hhChain_ind (P := fun c => (chainToProd A B φ n).toFun ((chainInr A B φ n).toFun c) = (HA.zero, c)) ?_ ?_ ?_ ?_ ?_ c
        · rw [linMap_zero, linMap_zero]; rfl
        · intro b m f
          rcases extractInr_inr (n + 1) b with ⟨b', hb', heq⟩
          rw [heq] at hb'
          have hnone : extractInl (n + 1) (fun i => (Sum.inr (b i) : Sum A.Obj B.Obj)) = none := by
            cases h : extractInl (n + 1) (fun i => (Sum.inr (b i) : Sum A.Obj B.Obj)) with
            | none => rfl
            | some a' => have := extractInl_spec (n + 1) _ a' h 0; cases this
          dsimp only [hhMk, chainInr, chainToProd, chainToProdGen, liftHHChain, hhChainEval]
          split
          · rename_i a' hA; rw [hnone] at hA; cases hA
          · split
            · rename_i b'' hB
              rw [hb'] at hB; injection hB with hbeq; subst hbeq
              apply Prod.ext
              · rfl
              · exact chain_gen_eq B (diagBimodule B) n rfl rfl (fun _ => rfl)
            · rename_i hB; rw [hb'] at hB; cases hB
        · intro u v ihu ihv
          rw [(chainInr A B φ n).map_add, (chainToProd A B φ n).map_add, ihu, ihv]
          exact Prod.ext (HA.zero_add HA.zero) rfl
        · intro u ihu
          rw [linMap_neg, linMap_neg, ihu]
          exact Prod.ext (mod_neg_zero HA) rfl
        · intro r u ihu
          rw [(chainInr A B φ n).map_smul, (chainToProd A B φ n).map_smul, ihu]
          exact Prod.ext (mod_smul_zero HA r) rfl
      change (chainToProd A B φ n).toFun (HC.add ((chainInl A B φ n).toFun ca) ((chainInr A B φ n).toFun cb)) = _
      rw [(chainToProd A B φ n).map_add, hA ca, hB cb]
      exact Prod.ext (mod_add_zero HA ca) (HB.zero_add cb) }

private theorem chainInl_comm_boundary {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (c : (HHChain A (diagBimodule A) (n + 1)).Carrier) :
    (hochschildBoundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n).toFun ((chainInl A B φ (n + 1)).toFun c) =
      (chainInl A B φ n).toFun ((hochschildBoundary A (diagBimodule A) n).toFun c) := by
  let C := gluedCat A B φ
  refine hhChain_ind (P := fun c => (hochschildBoundary C (diagBimodule C) n).toFun ((chainInl A B φ (n + 1)).toFun c) = (chainInl A B φ n).toFun ((hochschildBoundary A (diagBimodule A) n).toFun c)) ?_ ?_ ?_ ?_ ?_ c
  · rw [linMap_zero, linMap_zero, linMap_zero, linMap_zero]
  · intro a m f
    change (hochschildBoundary C (diagBimodule C) n).toFun (hhMk C (diagBimodule C) (n + 1) (ChainExpr.gen (fun i => Sum.inl (a i)) m f)) = (chainInl A B φ n).toFun (chainBoundaryGen A (diagBimodule A) n a m f)
    dsimp only [hhMk, hochschildBoundary, liftHHChain, hhChainEval, chainBoundaryGen]
    rw [(chainInl A B φ n).map_add, (chainInl A B φ n).map_add,
        linMap_finSum, linMap_signSmul]
    congr 1
    · congr 1
      apply finSum_congr; intro j
      rw [linMap_signSmul]
      congr 1
      dsimp only [chainFaceInner, chainInl, liftHHChain, hhChainEval]
      refine chain_gen_eq C (diagBimodule C) n (by funext i; rfl) ?_ ?_
      · erw [castBi_trans, castBi_inl (fun u v => ((diagBimodule C).hom u v).Carrier)]; rfl
      · intro i
        split
        · erw [castBi_trans, castBi_inl (fun u v => (C.hom u v).Carrier)]; rfl
        · split
          · erw [castBi_trans, castBi_inl (fun u v => (C.hom u v).Carrier)]; rfl
          · erw [castBi_trans, castBi_inl (fun u v => (C.hom u v).Carrier)]; rfl
  · intro u v ihu ihv
    rw [(chainInl A B φ (n + 1)).map_add, (hochschildBoundary C _ n).map_add,
        (hochschildBoundary A _ n).map_add, (chainInl A B φ n).map_add, ihu, ihv]
  · intro u ihu
    rw [linMap_neg, linMap_neg, linMap_neg, linMap_neg, ihu]
  · intro r u ihu
    rw [(chainInl A B φ (n + 1)).map_smul, (hochschildBoundary C _ n).map_smul,
        (hochschildBoundary A _ n).map_smul, (chainInl A B φ n).map_smul, ihu]

private theorem chainInr_comm_boundary {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (c : (HHChain B (diagBimodule B) (n + 1)).Carrier) :
    (hochschildBoundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n).toFun ((chainInr A B φ (n + 1)).toFun c) =
      (chainInr A B φ n).toFun ((hochschildBoundary B (diagBimodule B) n).toFun c) := by
  let C := gluedCat A B φ
  refine hhChain_ind (P := fun c => (hochschildBoundary C (diagBimodule C) n).toFun ((chainInr A B φ (n + 1)).toFun c) = (chainInr A B φ n).toFun ((hochschildBoundary B (diagBimodule B) n).toFun c)) ?_ ?_ ?_ ?_ ?_ c
  · rw [linMap_zero, linMap_zero, linMap_zero, linMap_zero]
  · intro b m f
    change (hochschildBoundary C (diagBimodule C) n).toFun (hhMk C (diagBimodule C) (n + 1) (ChainExpr.gen (fun i => Sum.inr (b i)) m f)) = (chainInr A B φ n).toFun (chainBoundaryGen B (diagBimodule B) n b m f)
    dsimp only [hhMk, hochschildBoundary, liftHHChain, hhChainEval, chainBoundaryGen]
    rw [(chainInr A B φ n).map_add, (chainInr A B φ n).map_add,
        linMap_finSum, linMap_signSmul]
    congr 1
    · congr 1
      apply finSum_congr; intro j
      rw [linMap_signSmul]
      congr 1
      dsimp only [chainFaceInner, chainInr, liftHHChain, hhChainEval]
      refine chain_gen_eq C (diagBimodule C) n (by funext i; rfl) ?_ ?_
      · erw [castBi_trans, castBi_inr (fun u v => ((diagBimodule C).hom u v).Carrier)]; rfl
      · intro i
        split
        · erw [castBi_trans, castBi_inr (fun u v => (C.hom u v).Carrier)]; rfl
        · split
          · erw [castBi_trans, castBi_inr (fun u v => (C.hom u v).Carrier)]; rfl
          · erw [castBi_trans, castBi_inr (fun u v => (C.hom u v).Carrier)]; rfl
  · intro u v ihu ihv
    rw [(chainInr A B φ (n + 1)).map_add, (hochschildBoundary C _ n).map_add,
        (hochschildBoundary B _ n).map_add, (chainInr A B φ n).map_add, ihu, ihv]
  · intro u ihu
    rw [linMap_neg, linMap_neg, linMap_neg, linMap_neg, ihu]
  · intro r u ihu
    rw [(chainInr A B φ (n + 1)).map_smul, (hochschildBoundary C _ n).map_smul,
        (hochschildBoundary B _ n).map_smul, (chainInr A B φ n).map_smul, ihu]

private theorem chainToProd_comm_boundary {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (c : (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 1)).Carrier) :
    (chainSplitEquiv A B φ n).toMap.toFun ((hochschildBoundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n).toFun c) =
      ((hochschildBoundary A (diagBimodule A) n).toFun ((chainSplitEquiv A B φ (n + 1)).toMap.toFun c).1,
       (hochschildBoundary B (diagBimodule B) n).toFun ((chainSplitEquiv A B φ (n + 1)).toMap.toFun c).2) := by
  let C := gluedCat A B φ
  let e1 := chainSplitEquiv A B φ (n + 1)
  let e0 := chainSplitEquiv A B φ n
  have hc : c = e1.invMap.toFun (e1.toMap.toFun c) := (e1.left_inv c).symm
  rw [hc]
  let p := e1.toMap.toFun c
  change e0.toMap.toFun ((hochschildBoundary C _ n).toFun ((HHChain C _ (n + 1)).add ((chainInl A B φ (n + 1)).toFun p.1) ((chainInr A B φ (n + 1)).toFun p.2))) = _
  rw [(hochschildBoundary C _ n).map_add, chainInl_comm_boundary, chainInr_comm_boundary]
  have hr0 := e0.right_inv ((hochschildBoundary A (diagBimodule A) n).toFun p.1, (hochschildBoundary B (diagBimodule B) n).toFun p.2)
  have hr1 := e1.right_inv p
  change e0.toMap.toFun (e0.invMap.toFun ((hochschildBoundary A (diagBimodule A) n).toFun p.1, (hochschildBoundary B (diagBimodule B) n).toFun p.2)) =
    ((hochschildBoundary A (diagBimodule A) n).toFun (e1.toMap.toFun (e1.invMap.toFun p)).1,
     (hochschildBoundary B (diagBimodule B) n).toFun (e1.toMap.toFun (e1.invMap.toFun p)).2)
  rw [hr0, hr1]

/-- General induced homology equivalence from a direct-sum equivalence of chain complexes. -/
private def homologyProdEquiv {k : CommRingData}
    {C_prev C_cur C_next A_prev A_cur A_next B_prev B_cur B_next : ModData k}
    (bC_in : LinMap C_prev C_cur) (bC_out : LinMap C_cur C_next)
    (bA_in : LinMap A_prev A_cur) (bA_out : LinMap A_cur A_next)
    (bB_in : LinMap B_prev B_cur) (bB_out : LinMap B_cur B_next)
    (e_prev : LinEquiv C_prev (prodMod A_prev B_prev))
    (e_cur : LinEquiv C_cur (prodMod A_cur B_cur))
    (e_next : LinEquiv C_next (prodMod A_next B_next))
    (hcomm_in : ∀ x, e_cur.toMap.toFun (bC_in.toFun x) =
      (bA_in.toFun (e_prev.toMap.toFun x).1, bB_in.toFun (e_prev.toMap.toFun x).2))
    (hcomm_out : ∀ x, e_next.toMap.toFun (bC_out.toFun x) =
      (bA_out.toFun (e_cur.toMap.toFun x).1, bB_out.toFun (e_cur.toMap.toFun x).2)) :
    LinEquiv (HomologyMod bC_in bC_out) (prodMod (HomologyMod bA_in bA_out) (HomologyMod bB_in bB_out)) :=
  let HC := HomologyMod bC_in bC_out
  let HA := HomologyMod bA_in bA_out
  let HB := HomologyMod bB_in bB_out
  let toF : HC.Carrier → (prodMod HA HB).Carrier :=
    Quot.lift
      (fun c =>
        have hAB : (bA_out.toFun (e_cur.toMap.toFun c.val).1, bB_out.toFun (e_cur.toMap.toFun c.val).2) =
            (A_next.zero, B_next.zero) := by
          rw [← hcomm_out c.val, c.property, linMap_zero]; rfl
        (Quot.mk (HomologyRel bA_in bA_out) ⟨(e_cur.toMap.toFun c.val).1, congrArg Prod.fst hAB⟩,
         Quot.mk (HomologyRel bB_in bB_out) ⟨(e_cur.toMap.toFun c.val).2, congrArg Prod.snd hAB⟩))
      (fun c₁ c₂ ⟨d, hd⟩ => by
        have h1 := hcomm_in d
        rw [hd, linMap_sub] at h1
        exact Prod.ext
          (Quot.sound ⟨(e_prev.toMap.toFun d).1, (congrArg Prod.fst h1).symm⟩)
          (Quot.sound ⟨(e_prev.toMap.toFun d).2, (congrArg Prod.snd h1).symm⟩))
  let invF : (prodMod HA HB).Carrier → HC.Carrier := fun ⟨qa, qb⟩ =>
    quotLift₂
      (fun a b => Quot.mk (HomologyRel bC_in bC_out)
        ⟨e_cur.invMap.toFun (a.val, b.val), by
          have h1 : e_next.toMap.toFun (bC_out.toFun (e_cur.invMap.toFun (a.val, b.val))) = (prodMod A_next B_next).zero := by
            have hr : e_cur.toMap.toFun (e_cur.invMap.toFun (a.val, b.val)) = (a.val, b.val) := e_cur.right_inv (a.val, b.val)
            rw [hcomm_out, hr, a.property, b.property]; rfl
          have h2 := congrArg e_next.invMap.toFun h1
          rw [e_next.left_inv, linMap_zero] at h2
          exact h2⟩)
      (fun a b₁ b₂ ⟨dB, hdB⟩ => Quot.sound ⟨e_prev.invMap.toFun (A_prev.zero, dB), by
        have h1 : e_cur.toMap.toFun (bC_in.toFun (e_prev.invMap.toFun (A_prev.zero, dB))) =
            e_cur.toMap.toFun (C_cur.sub (e_cur.invMap.toFun (a.val, b₁.val)) (e_cur.invMap.toFun (a.val, b₂.val))) := by
          have hrp : e_prev.toMap.toFun (e_prev.invMap.toFun (A_prev.zero, dB)) = (A_prev.zero, dB) := e_prev.right_inv (A_prev.zero, dB)
          have hr1 : e_cur.toMap.toFun (e_cur.invMap.toFun (a.val, b₁.val)) = (a.val, b₁.val) := e_cur.right_inv (a.val, b₁.val)
          have hr2 : e_cur.toMap.toFun (e_cur.invMap.toFun (a.val, b₂.val)) = (a.val, b₂.val) := e_cur.right_inv (a.val, b₂.val)
          rw [hcomm_in, hrp, linMap_zero, hdB, linMap_sub, hr1, hr2]
          exact Prod.ext (mod_sub_self A_cur a.val).symm rfl
        have h2 := congrArg e_cur.invMap.toFun h1
        rw [e_cur.left_inv, e_cur.left_inv] at h2
        exact h2⟩)
      (fun a₁ a₂ b ⟨dA, hdA⟩ => Quot.sound ⟨e_prev.invMap.toFun (dA, B_prev.zero), by
        have h1 : e_cur.toMap.toFun (bC_in.toFun (e_prev.invMap.toFun (dA, B_prev.zero))) =
            e_cur.toMap.toFun (C_cur.sub (e_cur.invMap.toFun (a₁.val, b.val)) (e_cur.invMap.toFun (a₂.val, b.val))) := by
          have hrp : e_prev.toMap.toFun (e_prev.invMap.toFun (dA, B_prev.zero)) = (dA, B_prev.zero) := e_prev.right_inv (dA, B_prev.zero)
          have hr1 : e_cur.toMap.toFun (e_cur.invMap.toFun (a₁.val, b.val)) = (a₁.val, b.val) := e_cur.right_inv (a₁.val, b.val)
          have hr2 : e_cur.toMap.toFun (e_cur.invMap.toFun (a₂.val, b.val)) = (a₂.val, b.val) := e_cur.right_inv (a₂.val, b.val)
          rw [hcomm_in, hrp, linMap_zero, hdA, linMap_sub, hr1, hr2]
          exact Prod.ext rfl (mod_sub_self B_cur b.val).symm
        have h2 := congrArg e_cur.invMap.toFun h1
        rw [e_cur.left_inv, e_cur.left_inv] at h2
        exact h2⟩)
      qa qb
  { toMap :=
      { toFun := toF
        map_add := fun x y => by
          induction x using Quot.ind with | _ x =>
          induction y using Quot.ind with | _ y =>
          apply Prod.ext
          · exact congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.fst (e_cur.toMap.map_add x.val y.val)))
          · exact congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd (e_cur.toMap.map_add x.val y.val)))
        map_smul := fun r x => by
          induction x using Quot.ind with | _ x =>
          apply Prod.ext
          · exact congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.fst (e_cur.toMap.map_smul r x.val)))
          · exact congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd (e_cur.toMap.map_smul r x.val))) }
    invMap :=
      { toFun := invF
        map_add := fun ⟨qa1, qb1⟩ ⟨qa2, qb2⟩ => by
          induction qa1 using Quot.ind with | _ a1 =>
          induction qb1 using Quot.ind with | _ b1 =>
          induction qa2 using Quot.ind with | _ a2 =>
          induction qb2 using Quot.ind with | _ b2 =>
          exact congrArg (Quot.mk _) (Subtype.ext (e_cur.invMap.map_add (a1.val, b1.val) (a2.val, b2.val)))
        map_smul := fun r ⟨qa, qb⟩ => by
          induction qa using Quot.ind with | _ a =>
          induction qb using Quot.ind with | _ b =>
          exact congrArg (Quot.mk _) (Subtype.ext (e_cur.invMap.map_smul r (a.val, b.val))) }
    left_inv := fun x => by
      induction x using Quot.ind with | _ c =>
      exact congrArg (Quot.mk _) (Subtype.ext (e_cur.left_inv c.val))
    right_inv := fun ⟨qa, qb⟩ => by
      induction qa using Quot.ind with | _ a =>
      induction qb using Quot.ind with | _ b =>
      apply Prod.ext
      · exact congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.fst (e_cur.right_inv (a.val, b.val))))
      · exact congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd (e_cur.right_inv (a.val, b.val)))) }

private def zeroModProdEquiv (k : CommRingData) :
    LinEquiv (zeroMod k) (prodMod (zeroMod k) (zeroMod k)) where
  toMap := { toFun := fun _ => ((), ()), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  invMap := { toFun := fun _ => (), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  left_inv _ := rfl
  right_inv _ := rfl

private theorem part2_homology_additivity {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    let C := gluedCat A B φ
    ∃ (bC : ∀ n, LinMap (HHChain C (diagBimodule C) (n + 1)) (HHChain C (diagBimodule C) n))
      (bA : ∀ n, LinMap (HHChain A (diagBimodule A) (n + 1)) (HHChain A (diagBimodule A) n))
      (bB : ∀ n, LinMap (HHChain B (diagBimodule B) (n + 1)) (HHChain B (diagBimodule B) n))
      (eChain : ∀ n, LinEquiv (HHChain C (diagBimodule C) n)
        (prodMod (HHChain A (diagBimodule A) n) (HHChain B (diagBimodule B) n))),
      (∀ n, IsHochschildBoundary C (diagBimodule C) n (bC n) ∧
            IsHochschildBoundary A (diagBimodule A) n (bA n) ∧
            IsHochschildBoundary B (diagBimodule B) n (bB n)) ∧
      (∀ n x, (bC n).toFun ((bC (n + 1)).toFun x) = (HHChain C (diagBimodule C) n).zero) ∧
      (∀ n x, (bA n).toFun ((bA (n + 1)).toFun x) = (HHChain A (diagBimodule A) n).zero) ∧
      (∀ n x, (bB n).toFun ((bB (n + 1)).toFun x) = (HHChain B (diagBimodule B) n).zero) ∧
      (∀ n (c : (HHChain C (extPhi A B φ) n).Carrier), c = (HHChain C (extPhi A B φ) n).zero) ∧
      (∀ n c, (eChain n).toMap.toFun ((bC n).toFun c) =
        ((bA n).toFun ((eChain (n + 1)).toMap.toFun c).1,
         (bB n).toFun ((eChain (n + 1)).toMap.toFun c).2)) ∧
      (∀ n,
        let H_C := match n with
          | 0 => HomologyMod (bC 0) (zeroLinMap _ (zeroMod k))
          | m + 1 => HomologyMod (bC (m + 1)) (bC m)
        let H_A := match n with
          | 0 => HomologyMod (bA 0) (zeroLinMap _ (zeroMod k))
          | m + 1 => HomologyMod (bA (m + 1)) (bA m)
        let H_B := match n with
          | 0 => HomologyMod (bB 0) (zeroLinMap _ (zeroMod k))
          | m + 1 => HomologyMod (bB (m + 1)) (bB m)
        Nonempty (LinEquiv H_C (prodMod H_A H_B))) := by
  let C := gluedCat A B φ
  refine ⟨fun n => hochschildBoundary C (diagBimodule C) n,
          fun n => hochschildBoundary A (diagBimodule A) n,
          fun n => hochschildBoundary B (diagBimodule B) n,
          fun n => chainSplitEquiv A B φ n,
          fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
          fun n x => hochschildBoundary_comp_self C (diagBimodule C) n x,
          fun n x => hochschildBoundary_comp_self A (diagBimodule A) n x,
          fun n x => hochschildBoundary_comp_self B (diagBimodule B) n x,
          fun n c => hhChain_extPhi_eq_zero A B φ n c,
          fun n c => chainToProd_comm_boundary A B φ n c,
          fun n => ?_⟩
  cases n with
  | zero =>
    exact ⟨homologyProdEquiv
      (hochschildBoundary C (diagBimodule C) 0) (zeroLinMap _ (zeroMod k))
      (hochschildBoundary A (diagBimodule A) 0) (zeroLinMap _ (zeroMod k))
      (hochschildBoundary B (diagBimodule B) 0) (zeroLinMap _ (zeroMod k))
      (chainSplitEquiv A B φ 1) (chainSplitEquiv A B φ 0) (zeroModProdEquiv k)
      (chainToProd_comm_boundary A B φ 0) (fun _ => rfl)⟩
  | succ m =>
    exact ⟨homologyProdEquiv
      (hochschildBoundary C (diagBimodule C) (m + 1)) (hochschildBoundary C (diagBimodule C) m)
      (hochschildBoundary A (diagBimodule A) (m + 1)) (hochschildBoundary A (diagBimodule A) m)
      (hochschildBoundary B (diagBimodule B) (m + 1)) (hochschildBoundary B (diagBimodule B) m)
      (chainSplitEquiv A B φ (m + 2)) (chainSplitEquiv A B φ (m + 1)) (chainSplitEquiv A B φ m)
      (chainToProd_comm_boundary A B φ (m + 1)) (chainToProd_comm_boundary A B φ m)⟩

/-! ## Section 4: Part 3 — Hochschild Cochains, Coboundary `d² = 0`, SES, and `BarHom` Shift Iso -/

private theorem cochain_ext {k : CommRingData} {C : LinearCat k} {M : Bimodule C C} {n : Nat}
    {α β : HHCochain C M n} (h : ∀ x f, α.val x f = β.val x f) : α = β := by
  cases α; cases β; congr; funext x f; exact h x f

private theorem cochain_zero_at {k : CommRingData} {C : LinearCat k} {M : Bimodule C C} {n : Nat}
    (α : HHCochain C M n) (x : Fin (n + 1) → C.Obj)
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (j : Fin n) (hj : f j = (C.hom _ _).zero) :
    α.val x f = (M.hom (x 0) (x (Fin.last n))).zero := by
  apply mod_zero_eq_add_self
  have hf : f = updateSlot f j (C.hom _ _).zero := by rw [← hj, updateSlot_self]
  rw [hf, ← α.map_add, (C.hom _ _).zero_add]

/-- The Hochschild coboundary `d^n : C^n(C, M) → C^{n+1}(C, M)`. -/
private def hochschildCoboundary {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat) :
    LinMap (HHCochainMod C M n) (HHCochainMod C M (n + 1)) where
  toFun α :=
    { val := fun x f => cochainCoboundaryVal C M n α x f
      map_add := fun x f l v₁ v₂ => by
        let H := M.hom (x 0) (x (Fin.last (n + 1)))
        -- Term 0 linearity:
        have ht0 :
            M.actL (updateSlot f l ((C.hom _ _).add v₁ v₂) 0)
              (α.val (fun i => x i.succ) (fun i => updateSlot f l ((C.hom _ _).add v₁ v₂) i.succ)) =
            H.add
              (M.actL (updateSlot f l v₁ 0) (α.val (fun i => x i.succ) (fun i => updateSlot f l v₁ i.succ)))
              (M.actL (updateSlot f l v₂ 0) (α.val (fun i => x i.succ) (fun i => updateSlot f l v₂ i.succ))) := by
          revert v₁ v₂
          refine Fin.cases ?_ ?_ l
          · intro v₁ v₂
            have htail : ∀ w, (fun i : Fin n => updateSlot f 0 w i.succ) = fun (i : Fin n) => f i.succ := by
              intro w; funext i; exact updateSlot_ne f 0 i.succ w (Fin.succ_ne_zero i)
            simp only [updateSlot_eq, htail]
            exact M.actL_add_left v₁ v₂ _
          · intro l' v₁ v₂
            have h0 : ∀ w, updateSlot f l'.succ w 0 = f 0 := fun w =>
              updateSlot_ne f l'.succ 0 w (Fin.succ_ne_zero l').symm
            have htail : ∀ w, (fun i : Fin n => updateSlot f l'.succ w i.succ) =
                @updateSlot k C n (fun i => x i.succ) (fun i => f i.succ) l' w := by
              intro w; funext i
              by_cases hi : i = l'
              · subst hi; simp [updateSlot]
              · have hne : i.succ ≠ l'.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [updateSlot, hi, hne]
            simp only [h0, htail]
            erw [α.map_add]
            exact M.actL_add_right (f 0) _ _
        -- Middle sum linearity:
        have htMid :
            H.finSum n (fun j => H.signSmul (j.val + 1) (cochainFaceInner C M n α x (updateSlot f l ((C.hom _ _).add v₁ v₂)) j)) =
            H.add
              (H.finSum n (fun j => H.signSmul (j.val + 1) (cochainFaceInner C M n α x (updateSlot f l v₁) j)))
              (H.finSum n (fun j => H.signSmul (j.val + 1) (cochainFaceInner C M n α x (updateSlot f l v₂) j))) := by
          rw [← finSum_add]
          apply finSum_congr; intro j
          rw [← signSmul_add]
          congr 1
          rcases compressMorphs_update_add C n x f j l v₁ v₂ with ⟨l', w₁, w₂, ha, h1, h2⟩
          let y := dropObj x j.succ.castSucc
          have hy0 : y 0 = x 0 := by change x (finSuccAbove j.succ.castSucc 0) = x 0; simp [finSuccAbove]
          have hyL : y (Fin.last n) = x (Fin.last (n + 1)) := by
            change x (finSuccAbove j.succ.castSucc (Fin.last n)) = x (Fin.last (n + 1))
            simp only [finSuccAbove, Fin.val_last, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]; rfl
          change castBi (fun a b => (M.hom a b).Carrier) hy0 hyL (α.val y (compressMorphs C n x (updateSlot f l ((C.hom _ _).add v₁ v₂)) j)) =
            H.add (castBi (fun a b => (M.hom a b).Carrier) hy0 hyL (α.val y (compressMorphs C n x (updateSlot f l v₁) j)))
                  (castBi (fun a b => (M.hom a b).Carrier) hy0 hyL (α.val y (compressMorphs C n x (updateSlot f l v₂) j)))
          rw [ha, h1, h2, α.map_add, castBi_add (fun a b => M.hom a b)]
        -- Last term linearity:
        have htLast :
            M.actR (α.val (fun i => x i.castSucc) (fun i => updateSlot f l ((C.hom _ _).add v₁ v₂) i.castSucc))
              (updateSlot f l ((C.hom _ _).add v₁ v₂) (Fin.last n)) =
            H.add
              (M.actR (α.val (fun i => x i.castSucc) (fun i => updateSlot f l v₁ i.castSucc)) (updateSlot f l v₁ (Fin.last n)))
              (M.actR (α.val (fun i => x i.castSucc) (fun i => updateSlot f l v₂ i.castSucc)) (updateSlot f l v₂ (Fin.last n))) := by
          clear ht0 htMid
          revert v₁ v₂
          refine Fin.lastCases ?_ ?_ l
          · intro v₁ v₂
            have hinit : ∀ w, (fun i : Fin n => updateSlot f (Fin.last n) w i.castSucc) = fun (i : Fin n) => f i.castSucc := by
              intro w; funext i; exact updateSlot_ne f (Fin.last n) i.castSucc w (Fin.ne_of_lt i.castSucc_lt_last)
            simp only [updateSlot_eq, hinit]
            exact M.actR_add_right (α.val (fun i => x i.castSucc) (fun i => f i.castSucc)) (g₁ := v₁) (g₂ := v₂)
          · intro l' v₁ v₂
            have hL : ∀ w, updateSlot f l'.castSucc w (Fin.last n) = f (Fin.last n) := fun w =>
              updateSlot_ne f l'.castSucc (Fin.last n) w (Fin.ne_of_lt l'.castSucc_lt_last).symm
            have hinit : ∀ w, (fun i : Fin n => updateSlot f l'.castSucc w i.castSucc) =
                @updateSlot k C n (fun i => x i.castSucc) (fun i => f i.castSucc) l' w := by
              intro w; funext i
              by_cases hi : i = l'
              · subst hi; simp [updateSlot]
              · have hne : i.castSucc ≠ l'.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
                simp [updateSlot, hi, hne]
            simp only [hL, hinit]
            erw [α.map_add]
            exact M.actR_add_left _ _ (f (Fin.last n))
        change H.add (H.add _ _) (H.signSmul (n + 1) _) =
          H.add (H.add (H.add _ _) (H.signSmul (n + 1) _)) (H.add (H.add _ _) (H.signSmul (n + 1) _))
        erw [ht0, htMid, htLast, signSmul_add]
        rw [mod_add_four H _ _ (H.finSum n _), mod_add_four]; rfl
      map_smul := fun x f l r v => by
        let H := M.hom (x 0) (x (Fin.last (n + 1)))
        have ht0 :
            M.actL (updateSlot f l ((C.hom _ _).smul r v) 0)
              (α.val (fun i => x i.succ) (fun i => updateSlot f l ((C.hom _ _).smul r v) i.succ)) =
            H.smul r (M.actL (updateSlot f l v 0) (α.val (fun i => x i.succ) (fun i => updateSlot f l v i.succ))) := by
          revert v
          refine Fin.cases ?_ ?_ l
          · intro v
            have htail : ∀ w, (fun i : Fin n => updateSlot f 0 w i.succ) = fun (i : Fin n) => f i.succ := by
              intro w; funext i; exact updateSlot_ne f 0 i.succ w (Fin.succ_ne_zero i)
            simp only [updateSlot_eq, htail]
            exact M.actL_smul_left r v _
          · intro l' v
            have h0 : ∀ w, updateSlot f l'.succ w 0 = f 0 := fun w =>
              updateSlot_ne f l'.succ 0 w (Fin.succ_ne_zero l').symm
            have htail : ∀ w, (fun i : Fin n => updateSlot f l'.succ w i.succ) =
                @updateSlot k C n (fun i => x i.succ) (fun i => f i.succ) l' w := by
              intro w; funext i
              by_cases hi : i = l'
              · subst hi; simp [updateSlot]
              · have hne : i.succ ≠ l'.succ := fun hs => hi (Fin.succ_inj.mp hs)
                simp [updateSlot, hi, hne]
            simp only [h0, htail]
            erw [α.map_smul]
            exact M.actL_smul_right r (f 0) _
        have htMid :
            H.finSum n (fun j => H.signSmul (j.val + 1) (cochainFaceInner C M n α x (updateSlot f l ((C.hom _ _).smul r v)) j)) =
            H.smul r (H.finSum n (fun j => H.signSmul (j.val + 1) (cochainFaceInner C M n α x (updateSlot f l v) j))) := by
          rw [← finSum_smul]
          apply finSum_congr; intro j
          rw [← signSmul_smul]
          congr 1
          rcases compressMorphs_update_smul C n x f j l r v with ⟨l', w, ha, h1⟩
          let y := dropObj x j.succ.castSucc
          have hy0 : y 0 = x 0 := by change x (finSuccAbove j.succ.castSucc 0) = x 0; simp [finSuccAbove]
          have hyL : y (Fin.last n) = x (Fin.last (n + 1)) := by
            change x (finSuccAbove j.succ.castSucc (Fin.last n)) = x (Fin.last (n + 1))
            simp only [finSuccAbove, Fin.val_last, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]; rfl
          change castBi (fun a b => (M.hom a b).Carrier) hy0 hyL (α.val y (compressMorphs C n x (updateSlot f l ((C.hom _ _).smul r v)) j)) =
            H.smul r (castBi (fun a b => (M.hom a b).Carrier) hy0 hyL (α.val y (compressMorphs C n x (updateSlot f l v) j)))
          rw [ha, h1, α.map_smul, castBi_smul (fun a b => M.hom a b)]
        have htLast :
            M.actR (α.val (fun i => x i.castSucc) (fun i => updateSlot f l ((C.hom _ _).smul r v) i.castSucc))
              (updateSlot f l ((C.hom _ _).smul r v) (Fin.last n)) =
            H.smul r (M.actR (α.val (fun i => x i.castSucc) (fun i => updateSlot f l v i.castSucc)) (updateSlot f l v (Fin.last n))) := by
          clear ht0 htMid
          revert v
          refine Fin.lastCases ?_ ?_ l
          · intro v
            have hinit : ∀ w, (fun i : Fin n => updateSlot f (Fin.last n) w i.castSucc) = fun (i : Fin n) => f i.castSucc := by
              intro w; funext i; exact updateSlot_ne f (Fin.last n) i.castSucc w (Fin.ne_of_lt i.castSucc_lt_last)
            simp only [updateSlot_eq, hinit]
            exact M.actR_smul_right r (α.val (fun i => x i.castSucc) (fun i => f i.castSucc)) (g := v)
          · intro l' v
            have hL : ∀ w, updateSlot f l'.castSucc w (Fin.last n) = f (Fin.last n) := fun w =>
              updateSlot_ne f l'.castSucc (Fin.last n) w (Fin.ne_of_lt l'.castSucc_lt_last).symm
            have hinit : ∀ w, (fun i : Fin n => updateSlot f l'.castSucc w i.castSucc) =
                @updateSlot k C n (fun i => x i.castSucc) (fun i => f i.castSucc) l' w := by
              intro w; funext i
              by_cases hi : i = l'
              · subst hi; simp [updateSlot]
              · have hne : i.castSucc ≠ l'.castSucc := fun hs => hi (Fin.castSucc_inj.mp hs)
                simp [updateSlot, hi, hne]
            simp only [hL, hinit]
            erw [α.map_smul]
            exact M.actR_smul_left r _ (f (Fin.last n))
        change H.add (H.add _ _) (H.signSmul (n + 1) _) =
          H.smul r (H.add (H.add _ _) (H.signSmul (n + 1) _))
        erw [ht0, htMid, htLast, signSmul_smul, ← H.smul_add, ← H.smul_add]; rfl }
  map_add α β := by
    apply cochain_ext; intro x f
    let H := M.hom (x 0) (x (Fin.last (n + 1)))
    change H.add (H.add (M.actL (f 0) ((M.hom _ _).add _ _)) _) (H.signSmul (n + 1) (M.actR ((M.hom _ _).add _ _) (f (Fin.last n)))) =
      H.add (H.add (H.add _ _) _) (H.add (H.add _ _) _)
    erw [M.actL_add_right (f 0), M.actR_add_left _ _ (f (Fin.last n)), signSmul_add]
    have hmid : H.finSum n
        (fun j => H.signSmul (j.val + 1) (cochainFaceInner C M n
          ((HHCochainMod C M n).add α β) x f j)) =
      H.add
        (H.finSum n (fun j => H.signSmul (j.val + 1) (cochainFaceInner C M n α x f j)))
        (H.finSum n (fun j => H.signSmul (j.val + 1) (cochainFaceInner C M n β x f j))) := by
      rw [← finSum_add]
      apply finSum_congr; intro j
      rw [← signSmul_add]
      congr 1
      dsimp only [cochainFaceInner, HHCochainMod]
      exact castBi_add (fun a b => M.hom a b) _ _ _ _
    rw [hmid]; erw [mod_add_four H _ _ (H.finSum n _)]; erw [mod_add_four]
  map_smul r α := by
    apply cochain_ext; intro x f
    let H := M.hom (x 0) (x (Fin.last (n + 1)))
    change H.add (H.add (M.actL (f 0) ((M.hom _ _).smul r _)) _) (H.signSmul (n + 1) (M.actR ((M.hom _ _).smul r _) (f (Fin.last n)))) =
      H.smul r (H.add (H.add _ _) _)
    erw [M.actL_smul_right r (f 0), M.actR_smul_left r _ (f (Fin.last n)), signSmul_smul]
    have hmid : H.finSum n
        (fun j => H.signSmul (j.val + 1) (cochainFaceInner C M n
          ((HHCochainMod C M n).smul r α) x f j)) =
      H.smul r
        (H.finSum n (fun j => H.signSmul (j.val + 1) (cochainFaceInner C M n α x f j))) := by
      rw [← finSum_smul]
      apply finSum_congr; intro j
      rw [← signSmul_smul]
      congr 1
      dsimp only [cochainFaceInner, HHCochainMod]
      exact castBi_smul (fun a b => M.hom a b) _ _ r _
    erw [hmid, ← H.smul_add, ← H.smul_add]

/-- Single cochain face `δ^j : C^n(C, M) → C^{n+1}(C, M)` for `j : Fin (n + 2)` (at `(x, f)`). -/
private def cochainFaceVal {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (j : Fin (n + 2)) (α : HHCochain C M n)
    (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) :
    (M.hom (x 0) (x (Fin.last (n + 1)))).Carrier :=
  if h0 : j.val = 0 then
    M.actL (f 0) (α.val (fun i => x i.succ) (fun i => f i.succ))
  else if hL : j.val = n + 1 then
    M.actR (α.val (fun i => x i.castSucc) (fun i => f i.castSucc)) (f (Fin.last n))
  else
    cochainFaceInner C M n α x f ⟨j.val - 1, by omega⟩

private theorem cochainCoboundaryVal_eq_finSum {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (α : HHCochain C M n) (x : Fin (n + 2) → C.Obj) (f) :
    cochainCoboundaryVal C M n α x f =
      (M.hom (x 0) (x (Fin.last (n + 1)))).finSum (n + 2)
        (fun j => (M.hom (x 0) (x (Fin.last (n + 1)))).signSmul j.val (cochainFaceVal C M n j α x f)) := by
  let H := M.hom (x 0) (x (Fin.last (n + 1)))
  change _ = H.finSum (n + 2) _
  rw [finSum_succ, finSum_succ_zero]
  have h0 : H.signSmul (0 : Fin (n + 2)).val (cochainFaceVal C M n 0 α x f) =
      M.actL (f 0) (α.val (fun i => x i.succ) (fun i => f i.succ)) := by
    simp [cochainFaceVal, ModData.signSmul]
  have hL : cochainFaceVal C M n (Fin.last (n + 1)) α x f =
      M.actR (α.val (fun i => x i.castSucc) (fun i => f i.castSucc)) (f (Fin.last n)) := by
    simp [cochainFaceVal]
  have hmid : H.finSum n (fun j : Fin n => H.signSmul j.succ.castSucc.val (cochainFaceVal C M n j.succ.castSucc α x f)) =
      H.finSum n (fun j : Fin n => H.signSmul (j.val + 1) (cochainFaceInner C M n α x f j)) := by
    apply finSum_congr; intro j
    have hne0 : j.succ.castSucc.val ≠ 0 := by simp
    have hneL : j.succ.castSucc.val ≠ n + 1 := by simp; omega
    have hneN : j.val ≠ n := Nat.ne_of_lt j.isLt
    simp [cochainFaceVal, hneN]
  change H.add (H.add _ _) (H.signSmul (n + 1) _) = H.add (H.add _ _) (H.signSmul (Fin.last (n + 1)).val _)
  erw [h0, hL, hmid]; rfl

private theorem cochain_val_congr {k : CommRingData} {C : LinearCat k} {M : Bimodule C C} {n : Nat}
    (α : HHCochain C M n) {x y : Fin (n + 1) → C.Obj} (hxy : x = y)
    {fx : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier}
    {fy : (i : Fin n) → (C.hom (y i.castSucc) (y i.succ)).Carrier}
    (hf : ∀ i : Fin n, castBi (fun a b => (C.hom a b).Carrier) (congrFun hxy i.castSucc) (congrFun hxy i.succ) (fx i) = fy i) :
    castBi (fun a b => (M.hom a b).Carrier) (congrFun hxy 0) (congrFun hxy (Fin.last n)) (α.val x fx) = α.val y fy := by
  subst hxy
  have h2 : fx = fy := funext hf
  subst h2; rfl

/-- Applying `cochainFaceVal` at `(i, j)` to `α` (using `cochainFaceVal` as the inner term). -/
private def cochainDoubleFace {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (α : HHCochain C M n) (x : Fin (n + 3) → C.Obj)
    (f : (t : Fin (n + 2)) → (C.hom (x t.castSucc) (x t.succ)).Carrier)
    (j : Fin (n + 3)) (i : Fin (n + 2)) : (M.hom (x 0) (x (Fin.last (n + 2)))).Carrier :=
  if h0 : j.val = 0 then
    M.actL (f 0) (cochainFaceVal C M n i α (fun t => x t.succ) (fun t => f t.succ))
  else if hL : j.val = n + 2 then
    M.actR (cochainFaceVal C M n i α (fun t => x t.castSucc) (fun t => f t.castSucc)) (f (Fin.last (n + 1)))
  else
    let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
    let y : Fin (n + 2) → C.Obj := dropObj x j'.succ.castSucc
    have hy0 : y 0 = x 0 := by
      change x (finSuccAbove j'.succ.castSucc 0) = x 0; simp [finSuccAbove]
    have hyL : y (Fin.last (n + 1)) = x (Fin.last (n + 2)) := by
      change x (finSuccAbove j'.succ.castSucc (Fin.last (n + 1))) = x (Fin.last (n + 2))
      simp only [finSuccAbove, Fin.val_last, Fin.val_castSucc, Fin.val_succ]
      rw [if_neg (by omega)]; rfl
    castBi (fun a b => (M.hom a b).Carrier) hy0 hyL
      (cochainFaceVal C M n i α y (compressMorphs C (n + 1) x f j'))

private theorem cochainDoubleFace_simplicial {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (α : HHCochain C M n) (x : Fin (n + 3) → C.Obj)
    (f : (t : Fin (n + 2)) → (C.hom (x t.castSucc) (x t.succ)).Carrier)
    (i j : Fin (n + 2)) (hle : i.val ≤ j.val) :
    cochainDoubleFace C M n α x f j.succ i = cochainDoubleFace C M n α x f i.castSucc j := by
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      have hne0 : (0 : Fin (n + 2)).succ.val ≠ 0 := by simp
      have hneL : (0 : Fin (n + 2)).succ.val ≠ n + 2 := by simp
      simp only [cochainDoubleFace, cochainFaceVal, Fin.val_zero, ↓reduceDIte, hne0, hneL]
      simp only [compressMorphs, Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.lt_irrefl, ↓reduceDIte]
      have hval := cochain_val_congr α
        (x := fun t => dropObj x (Fin.mk 0 (Nat.zero_lt_succ n)).succ.castSucc t.succ)
        (y := fun t => x t.succ.succ)
        (by funext t; simp [dropObj, finSuccAbove])
        (fx := fun t => compressMorphs C (n + 1) x f ⟨0, Nat.zero_lt_succ n⟩ t.succ)
        (fy := fun t => f t.succ.succ)
        (fun t => by
          simp only [compressMorphs]
          have h1 : ¬ t.succ.val < 0 := Nat.not_lt_zero _
          have h2 : t.succ.val ≠ 0 := Nat.succ_ne_zero _
          simp only [h1, h2, ↓reduceDIte, castBi_trans]; rfl)
      have hstep : castBi (fun a b => (M.hom a b).Carrier)
            rfl
            (congrArg x (Fin.ext (by dsimp only [dropObj, finSuccAbove]; split <;> (try simp only [Fin.val_last, Fin.val_succ, Fin.val_castSucc] at *) <;> omega)))
            (M.actL (castBi (fun a b => (C.hom a b).Carrier)
              rfl
              (congrArg x (Fin.ext (by
                dsimp only [dropObj, finSuccAbove]
                have h0s : ((0 : Fin (n + 1)).succ).val = 1 := rfl
                have h0s2 : ((Fin.mk 0 (Nat.zero_lt_succ n)).succ.castSucc).val = 1 := rfl
                rw [if_neg (by rw [h0s, h0s2]; omega)]
                rfl)))
              (C.seq (f 0) (f 1)))
              (α.val (fun t => dropObj x (Fin.mk 0 (Nat.zero_lt_succ n)).succ.castSucc t.succ)
                (fun t => compressMorphs C (n + 1) x f ⟨0, Nat.zero_lt_succ n⟩ t.succ))) =
            M.actL (C.seq (f 0) (f 1)) (α.val (fun t => x t.succ.succ) (fun t => f t.succ.succ)) := by
        erw [← hval, ← castBi_actL, castBi_trans]; rfl
      erw [hstep]
      exact M.actL_seq (f 0) (f 1) _
    · by_cases hjL : j.val = n + 1
      · have hj_eq : j = Fin.last (n + 1) := Fin.ext hjL
        subst hj_eq
        have hLsucc : (Fin.last (n + 1)).succ = Fin.last (n + 2) := rfl
        have h1 : (Fin.last (n + 2)).val ≠ 0 := by simp
        have h2 : (Fin.last (n + 1)).val ≠ 0 := by simp
        rw [hLsucc]
        simp only [cochainDoubleFace, cochainFaceVal, Fin.val_zero, ↓reduceDIte, Fin.val_last]
        exact M.actL_actR (f 0) _ (f (Fin.last (n + 1)))
      · have hj1 : j.succ.val ≠ 0 := by simp
        have hj2 : j.succ.val ≠ n + 2 := by simp; omega
        simp only [cochainDoubleFace, cochainFaceVal, Fin.val_zero, ↓reduceDIte, hj0, hjL, hj1, hj2]
        have h0lt : (0 : Fin (n + 1)).val < j.succ.val - 1 := by simp; omega
        have h0lt' : 0 < j.val := by omega
        dsimp only [compressMorphs]
        rw [dif_pos h0lt]
        have hval : castBi (fun a b => (M.hom a b).Carrier)
            (by simp [dropObj, finSuccAbove, h0lt'])
            (by simp [dropObj, finSuccAbove]; rw [if_neg (by omega)])
            (α.val (fun t => dropObj x (Fin.mk j.val (by omega)).succ.castSucc t.succ)
              (fun t => compressMorphs C (n + 1) x f ⟨j.val, by omega⟩ t.succ)) =
            cochainFaceInner C M n α (fun t => x t.succ) (fun t => f t.succ) ⟨j.val - 1, by omega⟩ := by
          dsimp only [cochainFaceInner]
          have hcongr := cochain_val_congr α
            (x := dropObj (fun t => x t.succ) (Fin.mk (j.val - 1) (by omega)).succ.castSucc)
            (y := fun t => dropObj x (Fin.mk j.val (by omega)).succ.castSucc t.succ)
            (by
              funext t
              exact congrArg x (Fin.ext (by
                dsimp only [dropObj, finSuccAbove]
                split <;> split <;> (try simp only [Fin.val_succ, Fin.val_castSucc] at *) <;> omega)))
            (fx := compressMorphs C n (fun t => x t.succ) (fun t => f t.succ) ⟨j.val - 1, by omega⟩)
            (fy := fun t => compressMorphs C (n + 1) x f ⟨j.val, by omega⟩ t.succ)
            (fun t => by
              simp only [compressMorphs]
              by_cases ht1 : t.val < j.val - 1
              · have ht1' : t.succ.val < j.val := by simp; omega
                simp only [ht1, ht1', ↓reduceDIte, castBi_trans]; rfl
              · by_cases ht2 : t.val = j.val - 1
                · have ht2' : ¬ t.succ.val < j.val := by simp; omega
                  have ht2'' : t.succ.val = j.val := by simp; omega
                  simp only [ht2, ht2'', Nat.lt_irrefl, ↓reduceDIte, castBi_trans]
                  refine castBi_seq_pair _ _ _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _
                  · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                  · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                  · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                  · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
                  · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
                · have ht3' : ¬ t.succ.val < j.val := by simp; omega
                  have ht3'' : t.succ.val ≠ j.val := by simp; omega
                  simp only [ht1, ht2, ht3', ht3'', ↓reduceDIte, castBi_trans])
          erw [← hcongr, castBi_trans]; rfl
        erw [← hval, ← castBi_actL, castBi_trans]
        rfl
  · by_cases hjL : j.val = n + 1
    · have hj_eq : j = Fin.last (n + 1) := Fin.ext hjL
      subst hj_eq
      by_cases hiL : i.val = n + 1
      · have hi_eq : i = Fin.last (n + 1) := Fin.ext hiL
        subst hi_eq
        have h1' : n + 2 ≠ 0 := Nat.succ_ne_zero _
        have h2' : n + 1 ≠ 0 := Nat.succ_ne_zero _
        have h4' : n + 1 ≠ n + 2 := by omega
        rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from rfl]
        simp only [cochainDoubleFace, cochainFaceVal, h1', h2', h4', Fin.val_last, Fin.val_castSucc, ↓reduceDIte]
        have hval := cochain_val_congr α
          (x := fun t => dropObj x (Fin.mk n (Nat.lt_succ_self n)).succ.castSucc t.castSucc)
          (y := fun t => x t.castSucc.castSucc)
          (by funext t; simp only [dropObj, finSuccAbove, Fin.val_castSucc, Fin.val_succ]; rw [if_pos (by omega)])
          (fx := fun t => compressMorphs C (n + 1) x f ⟨n, Nat.lt_succ_self n⟩ t.castSucc)
          (fy := fun t => f t.castSucc.castSucc)
          (fun t => by
            simp only [compressMorphs]
            have ht : t.val < n := t.isLt
            simp only [ht, Fin.val_castSucc, ↓reduceDIte, castBi_trans]; rfl)
        have hlast_comp : compressMorphs C (n + 1) x f ⟨n, Nat.lt_succ_self n⟩ (Fin.last n) =
            castBi (fun a b => (C.hom a b).Carrier)
              (congrArg x (Fin.ext (by dsimp only [dropObj, finSuccAbove]; rw [if_pos (by simp)])))
              (congrArg x (Fin.ext (by dsimp only [dropObj, finSuccAbove]; rw [if_neg (by simp)]; rfl)))
              (C.seq (f (Fin.last n).castSucc) (f (Fin.last (n + 1)))) := by
          simp only [compressMorphs, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]; rfl
        have hstep : castBi (fun a b => (M.hom a b).Carrier)
              (congrArg x (Fin.ext (by dsimp only [dropObj, finSuccAbove]; split <;> (try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *) <;> omega)))
              (congrArg x (Fin.ext (by dsimp only [dropObj, finSuccAbove]; rw [if_neg (by simp)]; rfl)))
              (M.actR (α.val (fun t => dropObj x (Fin.mk n (Nat.lt_succ_self n)).succ.castSucc t.castSucc)
                (fun t => compressMorphs C (n + 1) x f ⟨n, Nat.lt_succ_self n⟩ t.castSucc))
                (compressMorphs C (n + 1) x f ⟨n, Nat.lt_succ_self n⟩ (Fin.last n))) =
              M.actR (α.val (fun t => x t.castSucc.castSucc) (fun t => f t.castSucc.castSucc))
                (C.seq (f (Fin.last n).castSucc) (f (Fin.last (n + 1)))) := by
          rw [hlast_comp]
          erw [← hval, ← castBi_actR, castBi_trans]; rfl
        erw [hstep]
        exact (M.actR_seq _ (f (Fin.last n).castSucc) (f (Fin.last (n + 1)))).symm
      · have h1 : (Fin.last (n + 2)).val ≠ 0 := by simp
        have h2 : (Fin.last (n + 1)).val ≠ 0 := by simp
        have h3 : i.castSucc.val ≠ 0 := by simp [hi0]
        have h4 : i.castSucc.val ≠ n + 2 := by simp; have := i.isLt; omega
        rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from rfl]
        simp only [cochainDoubleFace, cochainFaceVal, hi0, hiL, h3, h4, Fin.val_last, ↓reduceDIte]
        have hnt1 : ¬ (Fin.last n).val < i.castSucc.val - 1 := by simp; omega
        have hnt2 : (Fin.last n).val ≠ i.castSucc.val - 1 := by simp; omega
        dsimp only [compressMorphs]
        rw [dif_neg hnt1, dif_neg hnt2]
        have hval : castBi (fun a b => (M.hom a b).Carrier)
            (congrArg x (Fin.ext (by dsimp only [dropObj, finSuccAbove]; split <;> (try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at *); try omega)))
            (congrArg x (Fin.ext (by dsimp only [dropObj, finSuccAbove]; split <;> (try simp only [Fin.val_last, Fin.val_succ, Fin.val_castSucc] at *); try omega)))
            (α.val (fun t => dropObj x (Fin.mk (i.val - 1) (by omega)).succ.castSucc t.castSucc)
              (fun t => compressMorphs C (n + 1) x f ⟨i.val - 1, by omega⟩ t.castSucc)) =
            cochainFaceInner C M n α (fun t => x t.castSucc) (fun t => f t.castSucc) ⟨i.val - 1, by omega⟩ := by
          dsimp only [cochainFaceInner]
          have hcongr := cochain_val_congr α
            (x := dropObj (fun t => x t.castSucc) (Fin.mk (i.val - 1) (by omega)).succ.castSucc)
            (y := fun t => dropObj x (Fin.mk (i.val - 1) (by omega)).succ.castSucc t.castSucc)
            (by
              funext t
              exact congrArg x (Fin.ext (by
                dsimp only [dropObj, finSuccAbove]
                split <;> split <;> (try simp only [Fin.val_castSucc, Fin.val_succ] at *) <;> omega)))
            (fx := compressMorphs C n (fun t => x t.castSucc) (fun t => f t.castSucc) ⟨i.val - 1, by omega⟩)
            (fy := fun t => compressMorphs C (n + 1) x f ⟨i.val - 1, by omega⟩ t.castSucc)
            (fun t => by
              simp only [compressMorphs]
              by_cases ht1 : t.val < i.val - 1
              · simp only [ht1, Fin.val_castSucc, ↓reduceDIte, castBi_trans]
              · by_cases ht2 : t.val = i.val - 1
                · simp only [ht2, Nat.lt_irrefl, Fin.val_castSucc, ↓reduceDIte, castBi_trans]
                  refine castBi_seq_pair _ _ _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _
                  · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                  · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                  · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                  · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
                  · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
                · simp only [ht1, ht2, Fin.val_castSucc, ↓reduceDIte, castBi_trans]
                  erw [← castBi_f_eq f (show t.succ.castSucc = t.castSucc.succ from Fin.ext rfl)
                    (congrArg x (Fin.ext rfl)) (congrArg x (Fin.ext rfl)), castBi_trans])
          erw [← hcongr, castBi_trans]; rfl
        erw [← hval, ← castBi_actR, castBi_trans]
        rfl
    · have hi1 : i.castSucc.val ≠ 0 := by simp [hi0]
      have hi2 : i.castSucc.val ≠ n + 2 := by simp; have := i.isLt; omega
      have hj0 : j.val ≠ 0 := by omega
      have hj1 : j.succ.val ≠ 0 := by simp
      have hj2 : j.succ.val ≠ n + 2 := by simp; omega
      have hiL : i.val ≠ n + 1 := by omega
      simp only [cochainDoubleFace, cochainFaceVal, hi0, hiL, hi1, hi2, hj0, hj1, hj2, hjL, ↓reduceDIte, cochainFaceInner]
      rw [castBi_trans, castBi_trans]
      have hxy : dropObj (dropObj x (Fin.mk j.val (by omega)).succ.castSucc) (Fin.mk (i.val - 1) (by omega)).succ.castSucc =
          dropObj (dropObj x (Fin.mk (i.val - 1) (by omega)).succ.castSucc) (Fin.mk (j.val - 1) (by omega)).succ.castSucc := by
        funext t
        have h := finSuccAbove_simplicial i j hle t
        exact congrArg x (by
          apply Fin.ext
          have := congrArg Fin.val h
          simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ] at this ⊢
          repeat (split at this <;> try omega); repeat (split <;> try omega))
      have hcongr := cochain_val_congr α hxy
        (fx := compressMorphs C n (dropObj x (Fin.mk j.val (by omega)).succ.castSucc)
          (compressMorphs C (n + 1) x f ⟨j.val, by omega⟩) ⟨i.val - 1, by omega⟩)
        (fy := compressMorphs C n (dropObj x (Fin.mk (i.val - 1) (by omega)).succ.castSucc)
          (compressMorphs C (n + 1) x f ⟨i.val - 1, by omega⟩) ⟨j.val - 1, by omega⟩)
        (fun t => by
          dsimp only [compressMorphs]
          by_cases h1 : t.val < i.val - 1
          · have h1b : t.val < j.val := by omega
            have h1c : t.val < j.val - 1 := by omega
            simp only [h1, h1b, h1c, Fin.val_castSucc, ↓reduceDIte, castBi_trans]
          · by_cases h2 : t.val = i.val - 1
            · by_cases hij : i.val = j.val
              · have hlt2 : ¬ i.val - 1 < j.val - 1 := by omega
                have heq2 : i.val - 1 = j.val - 1 := by omega
                have hlt3 : i.val - 1 < j.val := by omega
                have hlt4 : ¬ (i.val - 1 + 1) < j.val := by omega
                have heq4 : i.val - 1 + 1 = j.val := by omega
                have hlt5 : ¬ (j.val - 1) < i.val - 1 := by omega
                have heq5 : j.val - 1 = i.val - 1 := by omega
                have hlt6 : ¬ (j.val - 1 + 1) < i.val - 1 := by omega
                have hne6 : j.val - 1 + 1 ≠ i.val - 1 := by omega
                have hlt3' : j.val - 1 < j.val := by omega
                have hlt4' : ¬ (j.val - 1 + 1) < j.val := by omega
                have heq4' : j.val - 1 + 1 = j.val := by omega
                have hlt6' : ¬ (j.val - 1 + 1) < j.val - 1 := by omega
                have hne6' : j.val - 1 + 1 ≠ j.val - 1 := by omega
                have hlt6'' : ¬ j.val < j.val - 1 := by omega
                have hne6'' : j.val ≠ j.val - 1 := by omega
                have hlt1' : ¬ i.val - 1 < i.val - 1 := Nat.lt_irrefl _
                simp only [h2, heq2, hlt3', heq4', hlt6'', hne6'',
                           Nat.lt_irrefl, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte, castBi_trans]
                refine castBi_seq_assoc_eq _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ _ _
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
                · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
                · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
              · have hlt2 : i.val - 1 < j.val - 1 := by omega
                have hlt3 : i.val - 1 < j.val := by omega
                have hlt4 : i.val - 1 + 1 < j.val := by omega
                simp only [h2, hlt2, hlt3, hlt4, Nat.lt_irrefl, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte, castBi_trans]
                refine castBi_seq_cast_pair _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
                · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
            · by_cases h3 : t.val < j.val - 1
              · have h3b : t.val + 1 < j.val := by omega
                simp only [h1, h2, h3, h3b, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte, castBi_trans]; rfl
              · by_cases h4 : t.val = j.val - 1
                · have h4b : ¬ (j.val - 1 + 1) < j.val := by omega
                  have h4c : j.val - 1 + 1 = j.val := by omega
                  have h4d : ¬ (j.val - 1) < i.val - 1 := by omega
                  have h4e : j.val - 1 ≠ i.val - 1 := by omega
                  have h4f : ¬ (j.val - 1 + 1) < i.val - 1 := by omega
                  have h4g : j.val - 1 + 1 ≠ i.val - 1 := by omega
                  have h4f' : ¬ j.val < i.val - 1 := by omega
                  have h4g' : j.val ≠ i.val - 1 := by omega
                  simp only [h4, h4c, h4d, h4e, h4f', h4g',
                             Nat.lt_irrefl, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte, castBi_trans]
                  symm; refine castBi_seq_cast_pair _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _
                  · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                  · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                  · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                  · exact congrArg x (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega))
                  · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
                  · exact castBi_f_eq f (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; try omega)) _ _
                · have h5b : ¬ (t.val + 1) < j.val := by omega
                  have h5c : t.val + 1 ≠ j.val := by omega
                  have h5d : ¬ (t.val + 1) < i.val - 1 := by omega
                  have h5e : t.val + 1 ≠ i.val - 1 := by omega
                  simp only [h1, h2, h3, h4, h5b, h5c, h5d, h5e,
                             Fin.val_succ, ↓reduceDIte, castBi_trans])
      simp only [Fin.val_succ]
      erw [← hcongr, castBi_trans]; rfl

private theorem hochschildCoboundary_comp_self {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (α : HHCochain C M n) :
    (hochschildCoboundary C M (n + 1)).toFun ((hochschildCoboundary C M n).toFun α) =
      (HHCochainMod C M (n + 2)).zero := by
  apply cochain_ext; intro x f
  let H := M.hom (x 0) (x (Fin.last (n + 2)))
  dsimp only [hochschildCoboundary, HHCochainMod]
  rw [cochainCoboundaryVal_eq_finSum]
  have hterm : ∀ j : Fin (n + 3),
      H.signSmul j.val (cochainFaceVal C M (n + 1) j ((hochschildCoboundary C M n).toFun α) x f) =
        H.finSum (n + 2) (fun i => H.signSmul (i.val + j.val) (cochainDoubleFace C M n α x f j i)) := by
    intro j
    have hinner : cochainFaceVal C M (n + 1) j ((hochschildCoboundary C M n).toFun α) x f =
        H.finSum (n + 2) (fun i => H.signSmul i.val (cochainDoubleFace C M n α x f j i)) := by
      dsimp only [cochainFaceVal, cochainDoubleFace]
      by_cases h0 : j.val = 0
      · simp only [h0, ↓reduceDIte]
        change M.actL (f 0) (cochainCoboundaryVal C M n α (fun t => x t.succ) (fun t => f t.succ)) = _
        rw [cochainCoboundaryVal_eq_finSum]
        let actLM : LinMap (M.hom (x (Fin.succ 0)) (x (Fin.last (n + 1)).succ)) H :=
          { toFun := M.actL (f 0), map_add := M.actL_add_right (f 0), map_smul := fun r v => M.actL_smul_right r (f 0) v }
        change actLM.toFun ((M.hom (x (Fin.succ 0)) (x (Fin.last (n + 1)).succ)).finSum (n + 2) _) = _
        rw [linMap_finSum actLM]
        apply finSum_congr; intro i
        exact linMap_signSmul actLM i.val _
      · by_cases hL : j.val = n + 2
        · simp only [hL, ↓reduceDIte]
          change M.actR (cochainCoboundaryVal C M n α (fun t => x t.castSucc) (fun t => f t.castSucc)) (f (Fin.last (n + 1))) = _
          rw [cochainCoboundaryVal_eq_finSum]
          let actRM : LinMap (M.hom (x (Fin.castSucc 0)) (x (Fin.last (n + 1)).castSucc)) H :=
            { toFun := fun v => M.actR v (f (Fin.last (n + 1))),
              map_add := fun u v => M.actR_add_left u v _,
              map_smul := fun r u => M.actR_smul_left r u _ }
          change actRM.toFun ((M.hom (x (Fin.castSucc 0)) (x (Fin.last (n + 1)).castSucc)).finSum (n + 2) _) = _
          rw [linMap_finSum actRM]
          apply finSum_congr; intro i
          exact linMap_signSmul actRM i.val _
        · simp only [h0, hL, ↓reduceDIte, cochainFaceInner]
          let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
          let y := dropObj x j'.succ.castSucc
          have hy0 : y 0 = x 0 := by change x (finSuccAbove j'.succ.castSucc 0) = x 0; simp [finSuccAbove]
          have hyL : y (Fin.last (n + 1)) = x (Fin.last (n + 2)) := by
            change x (finSuccAbove j'.succ.castSucc (Fin.last (n + 1))) = x (Fin.last (n + 2))
            simp only [finSuccAbove, Fin.val_last, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]; rfl
          change castBi (fun a b => (M.hom a b).Carrier) hy0 hyL
            (cochainCoboundaryVal C M n α y (compressMorphs C (n + 1) x f j')) = _
          rw [cochainCoboundaryVal_eq_finSum]
          let castM : LinMap (M.hom (y 0) (y (Fin.last (n + 1)))) H :=
            { toFun := castBi (fun a b => (M.hom a b).Carrier) hy0 hyL,
              map_add := castBi_add (fun a b => M.hom a b) hy0 hyL,
              map_smul := castBi_smul (fun a b => M.hom a b) hy0 hyL }
          change castM.toFun ((M.hom (y 0) (y (Fin.last (n + 1)))).finSum (n + 2) _) = _
          rw [linMap_finSum castM]
          apply finSum_congr; intro i
          exact linMap_signSmul castM i.val _
    rw [hinner, ← finSum_signSmul]
    apply finSum_congr; intro i
    rw [← signSmul_add_nat, Nat.add_comm]
  change H.finSum (n + 3) (fun j => H.signSmul j.val (cochainFaceVal C M (n + 1) j ((hochschildCoboundary C M n).toFun α) x f)) = H.zero
  rw [finSum_congr H _ _ hterm, finSum_swap]
  exact simplicial_double_sum_zero H (n + 1) (cochainDoubleFace C M n α x f)
    (cochainDoubleFace_simplicial C M n α x f)

/-- Inclusion `ι_* : C^n(𝒞, φ̃) → C^n(𝒞)`. -/
private def cochainIota {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (HHCochainMod (gluedCat A B φ) (extPhi A B φ) n)
           (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) :=
  let ι := bimodIota A B φ
  { toFun := fun γ =>
      { val := fun x f => (ι.toMap (x 0) (x (Fin.last n))).toFun (γ.val x f)
        map_add := fun x f j v₁ v₂ => by rw [γ.map_add, (ι.toMap _ _).map_add]
        map_smul := fun x f j r v => by rw [γ.map_smul, (ι.toMap _ _).map_smul] }
    map_add := fun γ₁ γ₂ => by apply cochain_ext; intro x f; exact (ι.toMap _ _).map_add _ _
    map_smul := fun r γ => by apply cochain_ext; intro x f; exact (ι.toMap _ _).map_smul r _ }

/-- Retraction `retr : C^n(𝒞) → C^n(𝒞, φ̃)` projecting onto `(inl, inr)` pairs. -/
private def cochainRetrProj {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)
    (x y : (gluedCat A B φ).Obj) : LinMap ((gluedCat A B φ).hom x y) ((extPhi A B φ).hom x y) :=
  match x, y with
  | Sum.inl _, Sum.inr _ => { toFun := fun m => m, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  | Sum.inl _, Sum.inl _ => zeroLinMap _ _
  | Sum.inr _, Sum.inl _ => zeroLinMap _ _
  | Sum.inr _, Sum.inr _ => zeroLinMap _ _

private def cochainRetr {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
           (HHCochainMod (gluedCat A B φ) (extPhi A B φ) n) :=
  { toFun := fun α =>
      { val := fun x f => (cochainRetrProj A B φ (x 0) (x (Fin.last n))).toFun (α.val x f)
        map_add := fun x f j v₁ v₂ => by erw [α.map_add, (cochainRetrProj A B φ _ _).map_add]
        map_smul := fun x f j r v => by erw [α.map_smul, (cochainRetrProj A B φ _ _).map_smul] }
    map_add := fun α₁ α₂ => by apply cochain_ext; intro x f; exact (cochainRetrProj A B φ _ _).map_add _ _
    map_smul := fun r α => by apply cochain_ext; intro x f; exact (cochainRetrProj A B φ _ _).map_smul r _ }

/-- Projection `π_* : C^n(𝒞) → C^n(A) ⊕ C^n(B)`. -/
private def cochainPi {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
           (prodMod (HHCochainMod A (diagBimodule A) n) (HHCochainMod B (diagBimodule B) n)) where
  toFun α :=
    ({ val := fun a f => α.val (fun i => Sum.inl (a i)) f
       map_add := fun a f j v₁ v₂ => α.map_add (fun i => Sum.inl (a i)) f j v₁ v₂
       map_smul := fun a f j r v => α.map_smul (fun i => Sum.inl (a i)) f j r v },
     { val := fun b f => α.val (fun i => Sum.inr (b i)) f
       map_add := fun b f j v₁ v₂ => α.map_add (fun i => Sum.inr (b i)) f j v₁ v₂
       map_smul := fun b f j r v => α.map_smul (fun i => Sum.inr (b i)) f j r v })
  map_add _ _ := Prod.ext (cochain_ext (fun _ _ => rfl)) (cochain_ext (fun _ _ => rfl))
  map_smul _ _ := Prod.ext (cochain_ext (fun _ _ => rfl)) (cochain_ext (fun _ _ => rfl))

/-- Canonical linear section `lift : C^n(A) ⊕ C^n(B) → C^n(𝒞)` extending by zero on mixed tuples. -/
private def cochainLift {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (prodMod (HHCochainMod A (diagBimodule A) n) (HHCochainMod B (diagBimodule B) n))
           (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) :=
  let C := gluedCat A B φ
  { toFun := fun ⟨αA, αB⟩ =>
      { val := fun x f =>
          match hA : extractInl (n + 1) x with
          | some a =>
            have hx := extractInl_spec (n + 1) x a hA
            let fA : (i : Fin n) → (A.hom (a i.castSucc) (a i.succ)).Carrier := fun i =>
              castBi (fun u v => (C.hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)
            castBi (fun u v => (C.hom u v).Carrier) (hx 0).symm (hx (Fin.last n)).symm (αA.val a fA)
          | none =>
            match hB : extractInr (n + 1) x with
            | some b =>
              have hx := extractInr_spec (n + 1) x b hB
              let fB : (i : Fin n) → (B.hom (b i.castSucc) (b i.succ)).Carrier := fun i =>
                castBi (fun u v => (C.hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)
              castBi (fun u v => (C.hom u v).Carrier) (hx 0).symm (hx (Fin.last n)).symm (αB.val b fB)
            | none => (C.hom (x 0) (x (Fin.last n))).zero
        map_add := fun x f j v₁ v₂ => by
          dsimp only
          split
          · rename_i a hA
            have hx := extractInl_spec (n + 1) x a hA
            have hupd : ∀ w,
                (fun i : Fin n => (castBi (fun u v => (C.hom u v).Carrier) (hx i.castSucc) (hx i.succ) (updateSlot f j w i) : (A.hom (a i.castSucc) (a i.succ)).Carrier)) =
                @updateSlot k A n a (fun i : Fin n => castBi (fun u v => (C.hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)) j
                  (castBi (fun u v => (C.hom u v).Carrier) (hx j.castSucc) (hx j.succ) w) := by
              intro w; funext i
              by_cases hi : i = j
              · subst hi; simp [updateSlot]
              · simp [updateSlot, hi]
            erw [hupd ((C.hom _ _).add v₁ v₂), hupd v₁, hupd v₂, castBi_add (fun u v => C.hom u v), αA.map_add, castBi_add (fun u v => C.hom u v)]; rfl
          · split
            · rename_i b hB
              have hx := extractInr_spec (n + 1) x b hB
              have hupd : ∀ w,
                  (fun i : Fin n => (castBi (fun u v => (C.hom u v).Carrier) (hx i.castSucc) (hx i.succ) (updateSlot f j w i) : (B.hom (b i.castSucc) (b i.succ)).Carrier)) =
                  @updateSlot k B n b (fun i : Fin n => castBi (fun u v => (C.hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)) j
                    (castBi (fun u v => (C.hom u v).Carrier) (hx j.castSucc) (hx j.succ) w) := by
                intro w; funext i
                by_cases hi : i = j
                · subst hi; simp [updateSlot]
                · simp [updateSlot, hi]
              erw [hupd ((C.hom _ _).add v₁ v₂), hupd v₁, hupd v₂, castBi_add (fun u v => C.hom u v), αB.map_add, castBi_add (fun u v => C.hom u v)]; rfl
            · exact ((C.hom _ _).zero_add _).symm
        map_smul := fun x f j r v => by
          dsimp only
          split
          · rename_i a hA
            have hx := extractInl_spec (n + 1) x a hA
            have hupd : ∀ w,
                (fun i : Fin n => (castBi (fun u v => (C.hom u v).Carrier) (hx i.castSucc) (hx i.succ) (updateSlot f j w i) : (A.hom (a i.castSucc) (a i.succ)).Carrier)) =
                @updateSlot k A n a (fun i : Fin n => castBi (fun u v => (C.hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)) j
                  (castBi (fun u v => (C.hom u v).Carrier) (hx j.castSucc) (hx j.succ) w) := by
              intro w; funext i
              by_cases hi : i = j
              · subst hi; simp [updateSlot]
              · simp [updateSlot, hi]
            erw [hupd ((C.hom _ _).smul r v), hupd v, castBi_smul (fun u v => C.hom u v), αA.map_smul, castBi_smul (fun u v => C.hom u v)]; rfl
          · split
            · rename_i b hB
              have hx := extractInr_spec (n + 1) x b hB
              have hupd : ∀ w,
                  (fun i : Fin n => (castBi (fun u v => (C.hom u v).Carrier) (hx i.castSucc) (hx i.succ) (updateSlot f j w i) : (B.hom (b i.castSucc) (b i.succ)).Carrier)) =
                  @updateSlot k B n b (fun i : Fin n => castBi (fun u v => (C.hom u v).Carrier) (hx i.castSucc) (hx i.succ) (f i)) j
                    (castBi (fun u v => (C.hom u v).Carrier) (hx j.castSucc) (hx j.succ) w) := by
                intro w; funext i
                by_cases hi : i = j
                · subst hi; simp [updateSlot]
                · simp [updateSlot, hi]
              erw [hupd ((C.hom _ _).smul r v), hupd v, castBi_smul (fun u v => C.hom u v), αB.map_smul, castBi_smul (fun u v => C.hom u v)]; rfl
            · exact (mod_smul_zero (C.hom _ _) r).symm }
    map_add := fun ⟨αA1, αB1⟩ ⟨αA2, αB2⟩ => by
      apply cochain_ext; intro x f
      dsimp only [HHCochainMod, prodMod]
      split
      · exact castBi_add (fun u v => C.hom u v) _ _ _ _
      · split
        · exact castBi_add (fun u v => C.hom u v) _ _ _ _
        · exact ((C.hom _ _).zero_add _).symm
    map_smul := fun r ⟨αA, αB⟩ => by
      apply cochain_ext; intro x f
      dsimp only [HHCochainMod, prodMod]
      split
      · exact castBi_smul (fun u v => C.hom u v) _ _ r _
      · split
        · exact castBi_smul (fun u v => C.hom u v) _ _ r _
        · exact (mod_smul_zero (C.hom _ _) r).symm }

private theorem cochainRetr_iota {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (γ : HHCochain (gluedCat A B φ) (extPhi A B φ) n) :
    (cochainRetr A B φ n).toFun ((cochainIota A B φ n).toFun γ) = γ := by
  have hpt : ∀ (u v : (gluedCat A B φ).Obj) (m : ((extPhi A B φ).hom u v).Carrier),
      (cochainRetrProj A B φ u v).toFun (((bimodIota A B φ).toMap u v).toFun m) = m := by
    intro u v m; cases u <;> cases v <;> rfl
  apply cochain_ext; intro x f
  exact hpt (x 0) (x (Fin.last n)) (γ.val x f)

private theorem cochainPi_lift {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (p : HHCochain A (diagBimodule A) n × HHCochain B (diagBimodule B) n) :
    (cochainPi A B φ n).toFun ((cochainLift A B φ n).toFun p) = p := by
  rcases p with ⟨αA, αB⟩
  apply Prod.ext
  · apply cochain_ext; intro a f
    rcases extractInl_inl (n + 1) a with ⟨a', ha', heq⟩
    rw [heq] at ha'
    dsimp only [cochainPi, cochainLift]
    split
    · rename_i a'' hA
      rw [ha'] at hA; injection hA with haeq; subst haeq; rfl
    · rename_i hA; rw [ha'] at hA; cases hA
  · apply cochain_ext; intro b f
    rcases extractInr_inr (n + 1) b with ⟨b', hb', heq⟩
    rw [heq] at hb'
    have hnone : extractInl (n + 1) (fun i => (Sum.inr (b i) : Sum A.Obj B.Obj)) = none := by
      cases h : extractInl (n + 1) (fun i => (Sum.inr (b i) : Sum A.Obj B.Obj)) with
      | none => rfl
      | some a' => have := extractInl_spec (n + 1) _ a' h 0; cases this
    dsimp only [cochainPi, cochainLift]
    split
    · rename_i _ hA; rw [hnone] at hA; cases hA
    · split
      · rename_i b'' hB
        rw [hb'] at hB; injection hB with hbeq; subst hbeq; rfl
      · rename_i hB; rw [hb'] at hB; cases hB

private theorem cochainIota_retr_of_ker {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (α : HHCochain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
    (hker : (cochainPi A B φ n).toFun α =
      (prodMod (HHCochainMod A (diagBimodule A) n) (HHCochainMod B (diagBimodule B) n)).zero) :
    (cochainIota A B φ n).toFun ((cochainRetr A B φ n).toFun α) = α := by
  let C := gluedCat A B φ
  have hker' : (cochainPi A B φ n).toFun α =
      ((HHCochainMod A (diagBimodule A) n).zero, (HHCochainMod B (diagBimodule B) n).zero) := hker
  have hA0 : ∀ (a : Fin (n + 1) → A.Obj) f, α.val (fun i => Sum.inl (a i)) f = (A.hom (a 0) (a (Fin.last n))).zero := by
    intro a f
    have h1 := congrArg Prod.fst hker'
    exact congrArg (fun (q : HHCochain A (diagBimodule A) n) => q.val a f) h1
  have hB0 : ∀ (b : Fin (n + 1) → B.Obj) f, α.val (fun i => Sum.inr (b i)) f = (B.hom (b 0) (b (Fin.last n))).zero := by
    intro b f
    have h2 := congrArg Prod.snd hker'
    exact congrArg (fun (q : HHCochain B (diagBimodule B) n) => q.val b f) h2
  have hpt_id : ∀ (u v : C.Obj) (a0 : A.Obj) (bL : B.Obj), u = Sum.inl a0 → v = Sum.inr bL →
      ∀ (m : (C.hom u v).Carrier), ((bimodIota A B φ).toMap u v).toFun ((cochainRetrProj A B φ u v).toFun m) = m := by
    intro u v a0 bL hu hv m; subst hu; subst hv; rfl
  have hpt_zero_inl_inl : ∀ (u v : C.Obj) (a0 aL : A.Obj), u = Sum.inl a0 → v = Sum.inl aL →
      ∀ (m : (C.hom u v).Carrier), ((bimodIota A B φ).toMap u v).toFun ((cochainRetrProj A B φ u v).toFun m) = (C.hom u v).zero := by
    intro u v a0 aL hu hv m; subst hu; subst hv; rfl
  have hpt_zero_inr_inr : ∀ (u v : C.Obj) (b0 bL : B.Obj), u = Sum.inr b0 → v = Sum.inr bL →
      ∀ (m : (C.hom u v).Carrier), ((bimodIota A B φ).toMap u v).toFun ((cochainRetrProj A B φ u v).toFun m) = (C.hom u v).zero := by
    intro u v b0 bL hu hv m; subst hu; subst hv; rfl
  have hpt_inr_inl : ∀ (u v : C.Obj) (b0 : B.Obj) (aL : A.Obj), u = Sum.inr b0 → v = Sum.inl aL →
      ∀ (m : (C.hom u v).Carrier), ((bimodIota A B φ).toMap u v).toFun ((cochainRetrProj A B φ u v).toFun m) = m := by
    intro u v b0 aL hu hv m; subst hu; subst hv; rfl
  apply cochain_ext; intro x f
  change ((bimodIota A B φ).toMap (x 0) (x (Fin.last n))).toFun ((cochainRetrProj A B φ (x 0) (x (Fin.last n))).toFun (α.val x f)) = α.val x f
  have h0_sum : (∃ a, x 0 = Sum.inl a) ∨ (∃ b, x 0 = Sum.inr b) := by
    cases h : x 0 with | inl a => exact Or.inl ⟨a, rfl⟩ | inr b => exact Or.inr ⟨b, rfl⟩
  have hL_sum : (∃ a, x (Fin.last n) = Sum.inl a) ∨ (∃ b, x (Fin.last n) = Sum.inr b) := by
    cases h : x (Fin.last n) with | inl a => exact Or.inl ⟨a, rfl⟩ | inr b => exact Or.inr ⟨b, rfl⟩
  rcases h0_sum with ⟨a0, h0⟩ | ⟨b0, h0⟩
  · rcases hL_sum with ⟨aL, hL⟩ | ⟨bL, hL⟩
    · erw [hpt_zero_inl_inl (x 0) (x (Fin.last n)) a0 aL h0 hL]
      cases hAll : extractInl (n + 1) x with
      | some a =>
        have hx : x = fun i => Sum.inl (a i) := funext (extractInl_spec (n + 1) x a hAll)
        have hval := cochain_val_congr α hx (fy := fun i => castBi (fun u v => (C.hom u v).Carrier) (congrFun hx i.castSucc) (congrFun hx i.succ) (f i)) (fun _ => rfl)
        rw [hA0] at hval
        have hzero : ∀ (u v : C.Obj) (hu : u = Sum.inl (a 0)) (hv : v = Sum.inl (a (Fin.last n))) (w : (C.hom u v).Carrier),
            castBi (fun p q => (C.hom p q).Carrier) hu hv w = (A.hom (a 0) (a (Fin.last n))).zero → w = (C.hom u v).zero := by
          intro u v hu hv w hw; subst hu; subst hv; exact hw
        exact (hzero (x 0) (x (Fin.last n)) (congrFun hx 0) (congrFun hx (Fin.last n)) (α.val x f) hval).symm
      | none =>
        rcases extractInl_none (n + 1) x hAll with ⟨j, bj, hj⟩
        have hstep : ∃ (i : Fin n) (bi : B.Obj) (ai : A.Obj), x i.castSucc = Sum.inr bi ∧ x i.succ = Sum.inl ai := by
          have hsub : ∀ (d : Nat) (k : Nat) (hk : k + d = n), (∃ b', x ⟨k, by omega⟩ = Sum.inr b') →
              ∃ (t : Fin n) (b : B.Obj) (a : A.Obj), x t.castSucc = Sum.inr b ∧ x t.succ = Sum.inl a := by
            intro d
            induction d with
            | zero =>
              intro k hk ⟨b', hb'⟩
              have heq : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
              rw [heq, hL] at hb'; cases hb'
            | succ d ih =>
              intro k hk ⟨b', hb'⟩
              cases hk1 : x ⟨k + 1, by omega⟩ with
              | inl a'' => exact ⟨⟨k, by omega⟩, b', a'', hb', hk1⟩
              | inr b'' => exact ih (k + 1) (by omega) ⟨b'', hk1⟩
          exact hsub (n - j.val) j.val (by omega) ⟨bj, hj⟩
        rcases hstep with ⟨i, bi, ai, hiL, hiR⟩
        have hfi : f i = (C.hom (x i.castSucc) (x i.succ)).zero := by
          have h0' : ∀ (u v : C.Obj), u = Sum.inr bi → v = Sum.inl ai → ∀ (w : (C.hom u v).Carrier), w = (C.hom u v).zero := by
            intro u v hu hv w; subst hu; subst hv; rfl
          exact h0' _ _ hiL hiR (f i)
        exact (cochain_zero_at α x f i hfi).symm
    · exact hpt_id (x 0) (x (Fin.last n)) a0 bL h0 hL (α.val x f)
  · rcases hL_sum with ⟨aL, hL⟩ | ⟨bL, hL⟩
    · exact hpt_inr_inl (x 0) (x (Fin.last n)) b0 aL h0 hL (α.val x f)
    · erw [hpt_zero_inr_inr (x 0) (x (Fin.last n)) b0 bL h0 hL]
      cases hAll : extractInr (n + 1) x with
      | some b =>
        have hx : x = fun i => Sum.inr (b i) := funext (extractInr_spec (n + 1) x b hAll)
        have hval := cochain_val_congr α hx (fy := fun i => castBi (fun u v => (C.hom u v).Carrier) (congrFun hx i.castSucc) (congrFun hx i.succ) (f i)) (fun _ => rfl)
        rw [hB0] at hval
        have hzero : ∀ (u v : C.Obj) (hu : u = Sum.inr (b 0)) (hv : v = Sum.inr (b (Fin.last n))) (w : (C.hom u v).Carrier),
            castBi (fun p q => (C.hom p q).Carrier) hu hv w = (B.hom (b 0) (b (Fin.last n))).zero → w = (C.hom u v).zero := by
          intro u v hu hv w hw; subst hu; subst hv; exact hw
        exact (hzero (x 0) (x (Fin.last n)) (congrFun hx 0) (congrFun hx (Fin.last n)) (α.val x f) hval).symm
      | none =>
        rcases extractInr_none (n + 1) x hAll with ⟨j, aj, hj⟩
        have hstep : ∃ (i : Fin n) (bi : B.Obj) (ai : A.Obj), x i.castSucc = Sum.inr bi ∧ x i.succ = Sum.inl ai := by
          have hsub : ∀ (m : Nat) (hm : m ≤ n), (∃ a', x ⟨m, by omega⟩ = Sum.inl a') →
              ∃ (t : Fin n) (b : B.Obj) (a : A.Obj), x t.castSucc = Sum.inr b ∧ x t.succ = Sum.inl a := by
            intro m
            induction m with
            | zero => intro _ ⟨a', ha'⟩; have h0' : x ⟨0, by omega⟩ = Sum.inr b0 := h0; rw [h0'] at ha'; cases ha'
            | succ m ih =>
              intro hm ⟨a', ha'⟩
              cases hm1 : x ⟨m, by omega⟩ with
              | inl a'' => exact ih (by omega) ⟨a'', hm1⟩
              | inr b'' => exact ⟨⟨m, by omega⟩, b'', a', hm1, ha'⟩
          exact hsub j.val (by omega) ⟨aj, hj⟩
        rcases hstep with ⟨i, bi, ai, hiL, hiR⟩
        have hfi : f i = (C.hom (x i.castSucc) (x i.succ)).zero := by
          have h0' : ∀ (u v : C.Obj), u = Sum.inr bi → v = Sum.inl ai → ∀ (w : (C.hom u v).Carrier), w = (C.hom u v).zero := by
            intro u v hu hv w; subst hu; subst hv; rfl
          exact h0' _ _ hiL hiR (f i)
        exact (cochain_zero_at α x f i hfi).symm

private theorem cochainIota_comm_d {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (u : HHCochain (gluedCat A B φ) (extPhi A B φ) n) :
    (hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n).toFun ((cochainIota A B φ n).toFun u) =
      (cochainIota A B φ (n + 1)).toFun ((hochschildCoboundary (gluedCat A B φ) (extPhi A B φ) n).toFun u) := by
  let C := gluedCat A B φ
  let ι := bimodIota A B φ
  apply cochain_ext; intro x f
  dsimp only [hochschildCoboundary, cochainIota, cochainCoboundaryVal]
  let ιMap := ι.toMap (x 0) (x (Fin.last (n + 1)))
  let M0 := (extPhi A B φ).hom (x 0) (x (Fin.last (n + 1)))
  change _ = ιMap.toFun (M0.add (M0.add _ _) _)
  erw [ιMap.map_add, ιMap.map_add, linMap_finSum, linMap_signSmul, ι.map_actL, ι.map_actR]
  congr 1
  congr 1
  apply finSum_congr; intro j
  rw [linMap_signSmul]
  congr 1
  dsimp only [cochainFaceInner]
  have hcast : ∀ {a0 aL b0 bL : C.Obj} (h0 : a0 = b0) (hL : aL = bL) (v : ((extPhi A B φ).hom a0 aL).Carrier),
      castBi (fun a b => ((diagBimodule C).hom a b).Carrier) h0 hL ((ι.toMap a0 aL).toFun v) =
      (ι.toMap b0 bL).toFun (castBi (fun a b => ((extPhi A B φ).hom a b).Carrier) h0 hL v) := by
    intro a0 aL b0 bL h0 hL v; subst h0; subst hL; rfl
  exact hcast _ _ _

private theorem cochainPi_comm_d {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (v : HHCochain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) :
    (cochainPi A B φ (n + 1)).toFun ((hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n).toFun v) =
      ((hochschildCoboundary A (diagBimodule A) n).toFun ((cochainPi A B φ n).toFun v).1,
       (hochschildCoboundary B (diagBimodule B) n).toFun ((cochainPi A B φ n).toFun v).2) := by
  apply Prod.ext
  · apply cochain_ext; intro a f
    dsimp only [cochainPi, hochschildCoboundary, cochainCoboundaryVal]
    change (A.hom (a 0) (a (Fin.last (n + 1)))).add ((A.hom _ _).add _ _) _ =
      (A.hom (a 0) (a (Fin.last (n + 1)))).add ((A.hom _ _).add _ _) _
    congr 1; congr 1
    apply finSum_congr; intro j; congr 1
    dsimp only [cochainFaceInner]
    have hval := cochain_val_congr v
      (x := dropObj (fun i => (Sum.inl (a i) : Sum A.Obj B.Obj)) j.succ.castSucc)
      (y := fun i => Sum.inl (dropObj a j.succ.castSucc i))
      (by funext i; rfl)
      (fx := compressMorphs (gluedCat A B φ) n (fun i => Sum.inl (a i)) f j)
      (fy := compressMorphs A n a f j)
      (fun i => by
        dsimp only [compressMorphs]
        split
        · erw [castBi_trans, castBi_inl (fun u v => ((gluedCat A B φ).hom u v).Carrier)]; rfl
        · split
          · erw [castBi_trans, castBi_inl (fun u v => ((gluedCat A B φ).hom u v).Carrier)]; rfl
          · erw [castBi_trans, castBi_inl (fun u v => ((gluedCat A B φ).hom u v).Carrier)]; rfl)
    have h1 := castBi_inl (fun u v => ((diagBimodule (gluedCat A B φ)).hom u v).Carrier)
      (congrArg Sum.inl (by simp [dropObj, finSuccAbove] : dropObj a j.succ.castSucc 0 = a 0))
      (congrArg Sum.inl (by simp only [dropObj, finSuccAbove, Fin.val_last, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]; rfl : dropObj a j.succ.castSucc (Fin.last n) = a (Fin.last (n + 1))))
      (v.val (fun i => Sum.inl (dropObj a j.succ.castSucc i)) (compressMorphs A n a f j))
    erw [← h1]
    exact Eq.trans (castBi_trans _ _ _ _ _ _).symm (congrArg (castBi (fun u v => ((diagBimodule (gluedCat A B φ)).hom u v).Carrier) _ _) hval)
  · apply cochain_ext; intro b f
    dsimp only [cochainPi, hochschildCoboundary, cochainCoboundaryVal]
    change (B.hom (b 0) (b (Fin.last (n + 1)))).add ((B.hom _ _).add _ _) _ =
      (B.hom (b 0) (b (Fin.last (n + 1)))).add ((B.hom _ _).add _ _) _
    congr 1; congr 1
    apply finSum_congr; intro j; congr 1
    dsimp only [cochainFaceInner]
    have hval := cochain_val_congr v
      (x := dropObj (fun i => (Sum.inr (b i) : Sum A.Obj B.Obj)) j.succ.castSucc)
      (y := fun i => Sum.inr (dropObj b j.succ.castSucc i))
      (by funext i; rfl)
      (fx := compressMorphs (gluedCat A B φ) n (fun i => Sum.inr (b i)) f j)
      (fy := compressMorphs B n b f j)
      (fun i => by
        dsimp only [compressMorphs]
        split
        · erw [castBi_trans, castBi_inr (fun u v => ((gluedCat A B φ).hom u v).Carrier)]; rfl
        · split
          · erw [castBi_trans, castBi_inr (fun u v => ((gluedCat A B φ).hom u v).Carrier)]; rfl
          · erw [castBi_trans, castBi_inr (fun u v => ((gluedCat A B φ).hom u v).Carrier)]; rfl)
    have h1 := castBi_inr (fun u v => ((diagBimodule (gluedCat A B φ)).hom u v).Carrier)
      (congrArg Sum.inr (by simp [dropObj, finSuccAbove] : dropObj b j.succ.castSucc 0 = b 0))
      (congrArg Sum.inr (by simp only [dropObj, finSuccAbove, Fin.val_last, Fin.val_castSucc, Fin.val_succ]; rw [if_neg (by omega)]; rfl : dropObj b j.succ.castSucc (Fin.last n) = b (Fin.last (n + 1))))
      (v.val (fun i => Sum.inr (dropObj b j.succ.castSucc i)) (compressMorphs B n b f j))
    erw [← h1]
    exact Eq.trans (castBi_trans _ _ _ _ _ _).symm (congrArg (castBi (fun u v => ((diagBimodule (gluedCat A B φ)).hom u v).Carrier) _ _) hval)

/-- Combined object tuple `(inl a_0, ..., inl a_p, inr b_0, ..., inr b_q)` for `p + q = n`. -/
private def splitObj {α β : Type} {n : Nat} (p q : Nat) (hpq : p + q = n)
    (a : Fin (p + 1) → α) (b : Fin (q + 1) → β) : Fin (n + 2) → Sum α β :=
  fun i => if h : i.val ≤ p then Sum.inl (a ⟨i.val, by omega⟩) else Sum.inr (b ⟨i.val - (p + 1), by omega⟩)

/-- Combined morphism tuple `(f_0, ..., f_{p-1}, m, g_0, ..., g_{q-1})` for `p + q = n`. -/
private def splitMorphs {k : CommRingData} {A B : LinearCat k} {φ : Bimodule A B} {n : Nat}
    (p q : Nat) (hpq : p + q = n)
    (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) :
    (i : Fin (n + 1)) →
      ((gluedCat A B φ).hom (splitObj p q hpq a b i.castSucc) (splitObj p q hpq a b i.succ)).Carrier :=
  let C := gluedCat A B φ
  let x := splitObj p q hpq a b
  fun i =>
    if hlt : i.val < p then
      have h1 : Sum.inl (a ⟨i.val, by omega⟩) = x i.castSucc := by
        simp only [x, splitObj, Fin.val_castSucc, dif_pos (by omega : i.val ≤ p)]
      have h2 : Sum.inl (a ⟨i.val + 1, by omega⟩) = x i.succ := by
        simp only [x, splitObj, Fin.val_succ, dif_pos (by omega : i.val + 1 ≤ p)]
      castBi (fun u v => (C.hom u v).Carrier) h1 h2 (f ⟨i.val, hlt⟩)
    else if heq : i.val = p then
      have h1 : Sum.inl (a (Fin.last p)) = x i.castSucc := by
        simp only [x, splitObj, Fin.val_castSucc, dif_pos (by omega : i.val ≤ p)]
        congr 2; apply Fin.ext; simp; omega
      have h2 : Sum.inr (b 0) = x i.succ := by
        simp only [x, splitObj, Fin.val_succ, dif_neg (by omega : ¬ i.val + 1 ≤ p)]
        congr 2; apply Fin.ext; simp; omega
      castBi (fun u v => (C.hom u v).Carrier) h1 h2 m
    else
      have h1 : Sum.inr (b ⟨i.val - (p + 1), by omega⟩) = x i.castSucc := by
        simp only [x, splitObj, Fin.val_castSucc, dif_neg (by omega : ¬ i.val ≤ p)]
      have h2 : Sum.inr (b ⟨i.val - (p + 1) + 1, by omega⟩) = x i.succ := by
        simp only [x, splitObj, Fin.val_succ, dif_neg (by omega : ¬ i.val + 1 ≤ p)]
        congr 2; apply Fin.ext; simp; omega
      castBi (fun u v => (C.hom u v).Carrier) h1 h2 (g ⟨i.val - (p + 1), by omega⟩)

/-- Decidable split decomposition of `x : Fin (n + 2) → Sum α β` into `inl ... inl, inr ... inr`. -/
private def detectSplit {α β : Type} (n : Nat) (x : Fin (n + 2) → Sum α β) :
    Option (Σ p : Fin (n + 1), (Fin (p.val + 1) → α) × (Fin (n - p.val + 1) → β)) :=
  -- Try each `p : Fin (n + 1)` from `0` to `n`:
  let rec go : (p : Nat) → (hp : p ≤ n) → Option (Σ p' : Fin (n + 1), (Fin (p'.val + 1) → α) × (Fin (n - p'.val + 1) → β))
    | p, hp =>
      match extractInl (p + 1) (fun i => x ⟨i.val, by omega⟩),
            extractInr (n - p + 1) (fun j => x ⟨p + 1 + j.val, by omega⟩) with
      | some a, some b => some ⟨⟨p, by omega⟩, (a, b)⟩
      | _, _ =>
        match p with
        | 0 => none
        | p' + 1 => go p' (by omega)
  go n (Nat.le_refl n)

private theorem detectSplit_some_spec {α β : Type} (n : Nat) (x : Fin (n + 2) → Sum α β)
    (p : Fin (n + 1)) (a : Fin (p.val + 1) → α) (b : Fin (n - p.val + 1) → β)
    (h : detectSplit n x = some ⟨p, (a, b)⟩) :
    x = splitObj p.val (n - p.val) (by omega) a b := by
  have hgo : ∀ (m : Nat) (hm : m ≤ n),
      detectSplit.go n x m hm = some ⟨p, (a, b)⟩ →
      x = splitObj p.val (n - p.val) (by omega) a b := by
    intro m
    induction m with
    | zero =>
      intro hm hg
      unfold detectSplit.go at hg
      cases hA : extractInl 1 (fun i => x ⟨i.val, by omega⟩) with
      | none => rw [hA] at hg; cases hg
      | some a' =>
        rw [hA] at hg
        cases hB : extractInr (n - 0 + 1) (fun j => x ⟨0 + 1 + j.val, by omega⟩) with
        | none => rw [hB] at hg; cases hg
        | some b' =>
          rw [hB] at hg
          injection hg with heq
          cases heq
          funext i
          dsimp only [splitObj]
          by_cases hi : i.val ≤ 0
          · simp only [hi, ↓reduceDIte]
            exact extractInl_spec 1 _ a' hA ⟨i.val, by omega⟩
          · simp only [hi, ↓reduceDIte]
            have hspec := extractInr_spec (n - 0 + 1) _ b' hB ⟨i.val - 1, by omega⟩
            have hidx : (⟨0 + 1 + (i.val - 1), by omega⟩ : Fin (n + 2)) = i := Fin.ext (by simp; omega)
            rw [hidx] at hspec; exact hspec
    | succ m ih =>
      intro hm hg
      unfold detectSplit.go at hg
      cases hA : extractInl (m + 1 + 1) (fun i => x ⟨i.val, by omega⟩) with
      | none =>
        rw [hA] at hg; exact ih (by omega) hg
      | some a' =>
        rw [hA] at hg
        cases hB : extractInr (n - (m + 1) + 1) (fun j => x ⟨m + 1 + 1 + j.val, by omega⟩) with
        | none =>
          rw [hB] at hg; exact ih (by omega) hg
        | some b' =>
          rw [hB] at hg
          injection hg with heq
          cases heq
          funext i
          dsimp only [splitObj]
          by_cases hi : i.val ≤ m + 1
          · simp only [hi, ↓reduceDIte]
            exact extractInl_spec (m + 1 + 1) _ a' hA ⟨i.val, by omega⟩
          · simp only [hi, ↓reduceDIte]
            have hspec := extractInr_spec (n - (m + 1) + 1) _ b' hB ⟨i.val - (m + 2), by omega⟩
            have hidx : (⟨m + 1 + 1 + (i.val - (m + 2)), by omega⟩ : Fin (n + 2)) = i := Fin.ext (by simp; omega)
            rw [hidx] at hspec; exact hspec
  exact hgo n (Nat.le_refl n) h

private theorem detectSplit_none_inr_to_inl {α β : Type} (n : Nat) (x : Fin (n + 2) → Sum α β)
    (h0 : ∃ a0, x 0 = Sum.inl a0) (hL : ∃ bL, x (Fin.last (n + 1)) = Sum.inr bL)
    (hnone : detectSplit n x = none) :
    ∃ (i : Fin (n + 1)) (b : β) (a : α), x i.castSucc = Sum.inr b ∧ x i.succ = Sum.inl a := by
  -- If there were NO `inr → inl` step, then the last `inl` index `p` gives a valid split, contradicting `hnone`!
  have hgo_none : ∀ (m : Nat) (hm : m ≤ n), detectSplit.go n x m hm = none →
      ∀ (p : Nat) (hp : p ≤ m),
        extractInl (p + 1) (fun i => x ⟨i.val, by omega⟩) = none ∨
        extractInr (n - p + 1) (fun j => x ⟨p + 1 + j.val, by omega⟩) = none := by
    intro m
    induction m with
    | zero =>
      intro hm hg p hp
      have hp0 : p = 0 := by omega
      subst hp0
      unfold detectSplit.go at hg
      cases hA : extractInl 1 (fun i => x ⟨i.val, by omega⟩) with
      | none => exact Or.inl rfl
      | some a =>
        rw [hA] at hg
        cases hB : extractInr (n - 0 + 1) (fun j => x ⟨0 + 1 + j.val, by omega⟩) with
        | none => exact Or.inr rfl
        | some b => rw [hB] at hg; cases hg
    | succ m ih =>
      intro hm hg p hp
      unfold detectSplit.go at hg
      by_cases hpm : p = m + 1
      · subst hpm
        cases hA : extractInl (m + 1 + 1) (fun i => x ⟨i.val, by omega⟩) with
        | none => exact Or.inl rfl
        | some a =>
          rw [hA] at hg
          cases hB : extractInr (n - (m + 1) + 1) (fun j => x ⟨m + 1 + 1 + j.val, by omega⟩) with
          | none => exact Or.inr rfl
          | some b => rw [hB] at hg; cases hg
      · have hnext : detectSplit.go n x m (by omega) = none := by
          cases hA : extractInl (m + 1 + 1) (fun i => x ⟨i.val, by omega⟩) with
          | none => rw [hA] at hg; exact hg
          | some a =>
            rw [hA] at hg
            cases hB : extractInr (n - (m + 1) + 1) (fun j => x ⟨m + 1 + 1 + j.val, by omega⟩) with
            | none => rw [hB] at hg; exact hg
            | some b => rw [hB] at hg; cases hg
        exact ih (by omega) hnext p (by omega)
  -- Clean downward induction on `d = n + 1 - k`:
  have hwalk : ∀ (d k : Nat) (hdk : k + d = n + 1),
      (∀ (t : Nat) (_ht : t < k), ∃ a, x ⟨t, by omega⟩ = Sum.inl a) →
      ∃ (i : Fin (n + 1)) (b : β) (a : α), x i.castSucc = Sum.inr b ∧ x i.succ = Sum.inl a := by
    intro d
    induction d with
    | zero =>
      intro k hdk hpref
      have hk : k = n + 1 := by omega
      subst hk
      rcases hgo_none n (Nat.le_refl n) hnone n (Nat.le_refl n) with hA | hB
      · rcases extractInl_none (n + 1) _ hA with ⟨i, b, hi⟩
        rcases hpref i.val i.isLt with ⟨a, ha⟩
        rw [ha] at hi; cases hi
      · rcases extractInr_none (n - n + 1) _ hB with ⟨j, a, hj⟩
        rcases hL with ⟨bL, hbL⟩
        have hidx : (⟨n + 1 + j.val, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext (by simp; omega)
        rw [hidx, hbL] at hj; cases hj
    | succ d ih =>
      intro k hdk hpref
      cases hxk : x ⟨k, by omega⟩ with
      | inl ak =>
        apply ih (k + 1) (by omega)
        intro t ht
        by_cases htk : t < k
        · exact hpref t htk
        · have hteq : t = k := by omega
          subst hteq; exact ⟨ak, hxk⟩
      | inr bk =>
        -- Here `k ≥ 1` (since `x 0 = inl a0`). Check if `x k .. x (n + 1)` are all `inr`:
        have hkpos : 0 < k := by
          cases k with
          | zero => rcases h0 with ⟨a0, ha0⟩; change x ⟨0, by omega⟩ = Sum.inl a0 at ha0; rw [ha0] at hxk; cases hxk
          | succ _ => exact Nat.zero_lt_succ _
        let p := k - 1
        rcases hgo_none n (Nat.le_refl n) hnone p (by omega) with hA | hB
        · rcases extractInl_none (p + 1) _ hA with ⟨i, b, hi⟩
          have hi_lt : i.val < p + 1 := i.isLt
          rcases hpref i.val (by omega) with ⟨a, ha⟩
          rw [ha] at hi; cases hi
        · rcases extractInr_none (n - p + 1) _ hB with ⟨j, a, hj⟩
          -- `x k = inr bk` and `x (k + j) = inl a`, so there is an `inr → inl` step between `k` and `k + j`!
          have hsub : ∀ (m : Nat) (hm : k + m ≤ n + 1), (∃ a', x ⟨k + m, by omega⟩ = Sum.inl a') →
              ∃ (i : Fin (n + 1)) (b : β) (a : α), x i.castSucc = Sum.inr b ∧ x i.succ = Sum.inl a := by
            intro m
            induction m with
            | zero => intro _ ⟨a', ha'⟩; simp only [Nat.add_zero] at ha'; rw [hxk] at ha'; cases ha'
            | succ m ihm =>
              intro hm ⟨a', ha'⟩
              cases hprev : x ⟨k + m, by omega⟩ with
              | inl a'' => exact ihm (by omega) ⟨a'', hprev⟩
              | inr b'' => exact ⟨⟨k + m, by omega⟩, b'', a', hprev, ha'⟩
          have hidx : (⟨p + 1 + j.val, by omega⟩ : Fin (n + 2)) = ⟨k + j.val, by omega⟩ := Fin.ext (by simp [p]; omega)
          rw [hidx] at hj
          exact hsub j.val (by omega) ⟨a, hj⟩
  exact hwalk (n + 1) 0 (Nat.zero_add _) (fun _ ht => False.elim (Nat.not_lt_zero _ ht))

/-- Forward map `C^{n+1}(𝒞, φ̃) → BarHom^n_{A-B}(φ, φ)`. -/
private def toBarHom {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (n + 1)) (BarHomMod A B φ n) :=
  let C := gluedCat A B φ
  let M := extPhi A B φ
  { toFun := fun γ =>
      { val := fun p q hpq a b f m g =>
          let x := splitObj p q hpq a b
          have h0 : x 0 = Sum.inl (a 0) := by simp [x, splitObj]
          have hL : x (Fin.last (n + 1)) = Sum.inr (b (Fin.last q)) := by
            simp only [x, splitObj, Fin.val_last, dif_neg (by omega : ¬ n + 1 ≤ p)]
            congr 2; apply Fin.ext; simp; omega
          castBi (fun u v => (M.hom u v).Carrier) h0 hL (γ.val x (splitMorphs p q hpq a b f m g))
        map_add_f := fun p q hpq a b f m g i v₁ v₂ => by
          let x := splitObj p q hpq a b
          have hupd : ∀ w,
              splitMorphs p q hpq a b (updateSlot f i w) m g =
              updateSlot (splitMorphs p q hpq a b f m g) ⟨i.val, by omega⟩
                (castBi (fun u v => (C.hom u v).Carrier) (x₁ := Sum.inl (a i.castSucc)) (y₁ := Sum.inl (a i.succ))
                  (by simp only [splitObj, Fin.val_castSucc, dif_pos (by omega : i.val ≤ p)]; rfl)
                  (by simp only [splitObj, Fin.val_succ, dif_pos (by omega : i.val + 1 ≤ p)]; rfl) w) := by
            intro w; funext t
            by_cases ht : t.val = i.val
            · have hteq : t = ⟨i.val, by omega⟩ := Fin.ext ht
              rw [hteq]
              simp only [splitMorphs, updateSlot, ↓reduceDIte, i.isLt]; rfl
            · have htne : t ≠ ⟨i.val, by omega⟩ := fun hs => ht (congrArg Fin.val hs)
              simp only [splitMorphs, updateSlot, htne, ↓reduceDIte]
              by_cases h1 : t.val < p
              · simp only [h1, ↓reduceDIte]
                have hne' : (⟨t.val, h1⟩ : Fin p) ≠ i := fun hs => ht (congrArg Fin.val hs)
                simp [hne']
              · by_cases h2 : t.val = p
                · simp only [h2, Nat.lt_irrefl, ↓reduceDIte]
                · simp only [h1, h2, ↓reduceDIte]
          dsimp only
          erw [hupd ((A.hom _ _).add v₁ v₂), hupd v₁, hupd v₂, castBi_add (fun u v => C.hom u v), γ.map_add, castBi_add (fun u v => M.hom u v)]; rfl
        map_smul_f := fun p q hpq a b f m g i r v => by
          let x := splitObj p q hpq a b
          have hupd : ∀ w,
              splitMorphs p q hpq a b (updateSlot f i w) m g =
              updateSlot (splitMorphs p q hpq a b f m g) ⟨i.val, by omega⟩
                (castBi (fun u v => (C.hom u v).Carrier) (x₁ := Sum.inl (a i.castSucc)) (y₁ := Sum.inl (a i.succ))
                  (by simp only [splitObj, Fin.val_castSucc, dif_pos (by omega : i.val ≤ p)]; rfl)
                  (by simp only [splitObj, Fin.val_succ, dif_pos (by omega : i.val + 1 ≤ p)]; rfl) w) := by
            intro w; funext t
            by_cases ht : t.val = i.val
            · have hteq : t = ⟨i.val, by omega⟩ := Fin.ext ht
              rw [hteq]; simp only [splitMorphs, updateSlot, ↓reduceDIte, i.isLt]; rfl
            · have htne : t ≠ ⟨i.val, by omega⟩ := fun hs => ht (congrArg Fin.val hs)
              simp only [splitMorphs, updateSlot, htne, ↓reduceDIte]
              by_cases h1 : t.val < p
              · simp only [h1, ↓reduceDIte]
                have hne' : (⟨t.val, h1⟩ : Fin p) ≠ i := fun hs => ht (congrArg Fin.val hs)
                simp [hne']
              · by_cases h2 : t.val = p
                · simp only [h2, Nat.lt_irrefl, ↓reduceDIte]
                · simp only [h1, h2, ↓reduceDIte]
          dsimp only
          erw [hupd ((A.hom _ _).smul r v), hupd v, castBi_smul (fun u v => C.hom u v), γ.map_smul, castBi_smul (fun u v => M.hom u v)]; rfl
        map_add_m := fun p q hpq a b f m₁ m₂ g => by
          let x := splitObj p q hpq a b
          have hupd : ∀ w,
              splitMorphs p q hpq a b f w g =
              updateSlot (splitMorphs p q hpq a b f m₁ g) ⟨p, by omega⟩
                (castBi (fun u v => (C.hom u v).Carrier) (x₁ := Sum.inl (a (Fin.last p))) (y₁ := Sum.inr (b 0))
                  (by simp only [splitObj, Fin.val_castSucc, dif_pos (Nat.le_refl p)]; rfl)
                  (by simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p + 1 ≤ p)]; congr 2; apply Fin.ext; simp only [Fin.val_zero]; omega) w) := by
            intro w; funext t
            by_cases ht : t.val = p
            · have hteq : t = ⟨p, by omega⟩ := Fin.ext ht
              rw [hteq]; simp only [splitMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl]; rfl
            · have htne : t ≠ ⟨p, by omega⟩ := fun hs => ht (congrArg Fin.val hs)
              simp only [splitMorphs, updateSlot, htne, ↓reduceDIte]
              repeat (split <;> try rfl)
          dsimp only
          have hm12 := hupd ((φ.hom _ _).add m₁ m₂)
          have hm1 := hupd m₁
          have hm2 := hupd m₂
          erw [hm12, castBi_add (fun u v => C.hom u v), γ.map_add, castBi_add (fun u v => M.hom u v)]
          congr 1
          · exact congrArg (castBi (fun u v => (M.hom u v).Carrier) _ _) (congrArg (γ.val x) hm1.symm)
          · exact congrArg (castBi (fun u v => (M.hom u v).Carrier) _ _) (congrArg (γ.val x) hm2.symm)
        map_smul_m := fun p q hpq a b f r m g => by
          let x := splitObj p q hpq a b
          have hupd : ∀ w,
              splitMorphs p q hpq a b f w g =
              updateSlot (splitMorphs p q hpq a b f m g) ⟨p, by omega⟩
                (castBi (fun u v => (C.hom u v).Carrier) (x₁ := Sum.inl (a (Fin.last p))) (y₁ := Sum.inr (b 0))
                  (by simp only [splitObj, Fin.val_castSucc, dif_pos (Nat.le_refl p)]; rfl)
                  (by simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p + 1 ≤ p)]; congr 2; apply Fin.ext; simp only [Fin.val_zero]; omega) w) := by
            intro w; funext t
            by_cases ht : t.val = p
            · have hteq : t = ⟨p, by omega⟩ := Fin.ext ht
              rw [hteq]; simp only [splitMorphs, updateSlot, ↓reduceDIte, Nat.lt_irrefl]; rfl
            · have htne : t ≠ ⟨p, by omega⟩ := fun hs => ht (congrArg Fin.val hs)
              simp only [splitMorphs, updateSlot, htne, ↓reduceDIte]
              repeat (split <;> try rfl)
          dsimp only
          have hm1 := hupd ((φ.hom _ _).smul r m)
          have hm0 := hupd m
          erw [hm1, castBi_smul (fun u v => C.hom u v), γ.map_smul, castBi_smul (fun u v => M.hom u v)]
          exact congrArg ((M.hom _ _).smul r) (congrArg (castBi (fun u v => (M.hom u v).Carrier) _ _) (congrArg (γ.val x) hm0.symm))
        map_add_g := fun p q hpq a b f m g j v₁ v₂ => by
          let x := splitObj p q hpq a b
          have hupd : ∀ w,
              splitMorphs p q hpq a b f m (updateSlot g j w) =
              updateSlot (splitMorphs p q hpq a b f m g) ⟨p + 1 + j.val, by omega⟩
                (castBi (fun u v => (C.hom u v).Carrier) (x₁ := Sum.inr (b j.castSucc)) (y₁ := Sum.inr (b j.succ))
                  (by simp only [splitObj, Fin.val_castSucc, dif_neg (by omega : ¬ p + 1 + j.val ≤ p)]; congr 2; apply Fin.ext; simp only [Fin.val_castSucc]; omega)
                  (by simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p + 1 + j.val + 1 ≤ p)]; congr 2; apply Fin.ext; simp only [Fin.val_succ]; omega) w) := by
            intro w; funext t
            by_cases ht : t.val = p + 1 + j.val
            · have hteq : t = ⟨p + 1 + j.val, by omega⟩ := Fin.ext ht
              rw [hteq]
              have h1 : ¬ p + 1 + j.val < p := by omega
              have h2 : p + 1 + j.val ≠ p := by omega
              have hsub : (⟨p + 1 + j.val - (p + 1), by omega⟩ : Fin q) = j := Fin.ext (by simp)
              simp only [splitMorphs, updateSlot, ↓reduceDIte, h1, h2, hsub]
              exact castBi_eqRec (C := C) (a := fun k => (Sum.inr (b k) : C.Obj)) hsub _ _ _ _ w
            · have htne : t ≠ ⟨p + 1 + j.val, by omega⟩ := fun hs => ht (congrArg Fin.val hs)
              simp only [splitMorphs, updateSlot, htne, ↓reduceDIte]
              by_cases h1 : t.val < p
              · simp only [h1, ↓reduceDIte]
              · by_cases h2 : t.val = p
                · simp only [h2, ↓reduceDIte]
                · simp only [h1, h2, ↓reduceDIte]
                  have hne' : (⟨t.val - (p + 1), by omega⟩ : Fin q) ≠ j := fun hs => by
                    have := congrArg Fin.val hs; simp at this; omega
                  simp [hne']
          dsimp only
          erw [hupd ((B.hom _ _).add v₁ v₂), hupd v₁, hupd v₂, castBi_add (fun u v => C.hom u v), γ.map_add, castBi_add (fun u v => M.hom u v)]; rfl
        map_smul_g := fun p q hpq a b f m g j r v => by
          let x := splitObj p q hpq a b
          have hupd : ∀ w,
              splitMorphs p q hpq a b f m (updateSlot g j w) =
              updateSlot (splitMorphs p q hpq a b f m g) ⟨p + 1 + j.val, by omega⟩
                (castBi (fun u v => (C.hom u v).Carrier) (x₁ := Sum.inr (b j.castSucc)) (y₁ := Sum.inr (b j.succ))
                  (by simp only [splitObj, Fin.val_castSucc, dif_neg (by omega : ¬ p + 1 + j.val ≤ p)]; congr 2; apply Fin.ext; simp only [Fin.val_castSucc]; omega)
                  (by simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p + 1 + j.val + 1 ≤ p)]; congr 2; apply Fin.ext; simp only [Fin.val_succ]; omega) w) := by
            intro w; funext t
            by_cases ht : t.val = p + 1 + j.val
            · have hteq : t = ⟨p + 1 + j.val, by omega⟩ := Fin.ext ht
              rw [hteq]
              have h1 : ¬ p + 1 + j.val < p := by omega
              have h2 : p + 1 + j.val ≠ p := by omega
              have hsub : (⟨p + 1 + j.val - (p + 1), by omega⟩ : Fin q) = j := Fin.ext (by simp)
              simp only [splitMorphs, updateSlot, ↓reduceDIte, h1, h2, hsub]
              exact castBi_eqRec (C := C) (a := fun k => (Sum.inr (b k) : C.Obj)) hsub _ _ _ _ w
            · have htne : t ≠ ⟨p + 1 + j.val, by omega⟩ := fun hs => ht (congrArg Fin.val hs)
              simp only [splitMorphs, updateSlot, htne, ↓reduceDIte]
              by_cases h1 : t.val < p
              · simp only [h1, ↓reduceDIte]
              · by_cases h2 : t.val = p
                · simp only [h2, ↓reduceDIte]
                · simp only [h1, h2, ↓reduceDIte]
                  have hne' : (⟨t.val - (p + 1), by omega⟩ : Fin q) ≠ j := fun hs => by
                    have := congrArg Fin.val hs; simp at this; omega
                  simp [hne']
          dsimp only
          erw [hupd ((B.hom _ _).smul r v), hupd v, castBi_smul (fun u v => C.hom u v), γ.map_smul, castBi_smul (fun u v => M.hom u v)]; rfl }
    map_add := fun γ₁ γ₂ => by
      cases γ₁; cases γ₂; congr; funext p q hpq a b f m g
      exact castBi_add (fun u v => M.hom u v) _ _ _ _
    map_smul := fun r γ => by
      cases γ; congr; funext p q hpq a b f m g
      exact castBi_smul (fun u v => M.hom u v) _ _ r _ }

/-- Backward map `BarHom^n_{A-B}(φ, φ) → C^{n+1}(𝒞, φ̃)`. -/
private def fromBarHomVal {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (β : (BarHomMod A B φ n).Carrier) :
    (x : Fin (n + 2) → (gluedCat A B φ).Obj) →
    ((i : Fin (n + 1)) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) →
    ((extPhi A B φ).hom (x 0) (x (Fin.last (n + 1)))).Carrier :=
  let C := gluedCat A B φ
  let M := extPhi A B φ
  fun x h =>
          match hsp : detectSplit n x with
          | none => (M.hom (x 0) (x (Fin.last (n + 1)))).zero
          | some ⟨p, (a, b)⟩ =>
            have hx := detectSplit_some_spec n x p a b hsp
            let q := n - p.val
            have hpq : p.val + q = n := by omega
            have h0 : Sum.inl (a 0) = x 0 := by rw [hx]; simp [splitObj]
            have hL : Sum.inr (b (Fin.last q)) = x (Fin.last (n + 1)) := by
              rw [hx]; simp only [splitObj, Fin.val_last, dif_neg (by omega : ¬ n + 1 ≤ p.val)]
              congr 2; apply Fin.ext; simp only [Fin.val_last, q]; omega
            let f : (i : Fin p.val) → (A.hom (a i.castSucc) (a i.succ)).Carrier := fun i =>
              castBi (fun u v => (C.hom u v).Carrier)
                (show x (⟨i.val, by omega⟩ : Fin (n + 1)).castSucc = Sum.inl (a i.castSucc) by
                  rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_pos (by omega : i.val ≤ p.val)]; rfl)
                (show x (⟨i.val, by omega⟩ : Fin (n + 1)).succ = Sum.inl (a i.succ) by
                  rw [hx]; simp only [splitObj, Fin.val_succ, dif_pos (by omega : i.val + 1 ≤ p.val)]; rfl)
                (h ⟨i.val, by omega⟩)
            let m : (φ.hom (a (Fin.last p.val)) (b 0)).Carrier :=
              castBi (fun u v => (C.hom u v).Carrier)
                (show x (⟨p.val, by omega⟩ : Fin (n + 1)).castSucc = Sum.inl (a (Fin.last p.val)) by
                  rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_pos (Nat.le_refl p.val)]; rfl)
                (show x (⟨p.val, by omega⟩ : Fin (n + 1)).succ = Sum.inr (b 0) by
                  rw [hx]; simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p.val + 1 ≤ p.val)]; congr 2; apply Fin.ext; simp)
                (h ⟨p.val, by omega⟩)
            let g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier := fun j =>
              castBi (fun u v => (C.hom u v).Carrier)
                (show x (⟨p.val + 1 + j.val, by omega⟩ : Fin (n + 1)).castSucc = Sum.inr (b j.castSucc) by
                  rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_neg (by omega : ¬ p.val + 1 + j.val ≤ p.val)]; congr 2; apply Fin.ext; simp only [Fin.val_castSucc]; omega)
                (show x (⟨p.val + 1 + j.val, by omega⟩ : Fin (n + 1)).succ = Sum.inr (b j.succ) by
                  rw [hx]; simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p.val + 1 + j.val + 1 ≤ p.val)]; congr 2; apply Fin.ext; simp; omega)
                (h ⟨p.val + 1 + j.val, by omega⟩)
            castBi (fun u v => (M.hom u v).Carrier) h0 hL (β.val p.val q hpq a b f m g)

private theorem fromBarHomVal_map_add {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (β : (BarHomMod A B φ n).Carrier) :
    ∀ (x : Fin (n + 2) → (gluedCat A B φ).Obj)
      (h : (i : Fin (n + 1)) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier)
      (l : Fin (n + 1)) (v₁ v₂ : ((gluedCat A B φ).hom (x l.castSucc) (x l.succ)).Carrier),
      fromBarHomVal A B φ n β x (updateSlot h l (((gluedCat A B φ).hom _ _).add v₁ v₂)) =
        ((extPhi A B φ).hom (x 0) (x (Fin.last (n + 1)))).add
          (fromBarHomVal A B φ n β x (updateSlot h l v₁))
          (fromBarHomVal A B φ n β x (updateSlot h l v₂)) :=
  let C := gluedCat A B φ
  let M := extPhi A B φ
  fun x h l v₁ v₂ => by
          dsimp only [fromBarHomVal]
          split
          · exact ((M.hom _ _).zero_add _).symm
          · rename_i p a b hsp
            have hx := detectSplit_some_spec n x p a b hsp
            by_cases hlt : l.val < p.val
            · let l' : Fin p.val := ⟨l.val, hlt⟩
              have hf : ∀ w,
                  (fun i : Fin p.val => castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inl (a i.castSucc)) (y₂ := Sum.inl (a i.succ))
                    (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_pos (by omega : i.val ≤ p.val)]; rfl)
                    (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_pos (by omega : i.val + 1 ≤ p.val)]; rfl)
                    (updateSlot h l w ⟨i.val, by omega⟩)) =
                  updateSlot (fun i : Fin p.val => castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inl (a i.castSucc)) (y₂ := Sum.inl (a i.succ))
                    (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_pos (by omega : i.val ≤ p.val)]; rfl)
                    (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_pos (by omega : i.val + 1 ≤ p.val)]; rfl)
                    (h ⟨i.val, by omega⟩)) l'
                    (castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inl (a l'.castSucc)) (y₂ := Sum.inl (a l'.succ))
                      (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_pos (by omega : l.val ≤ p.val)]; rfl)
                      (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_pos (by omega : l.val + 1 ≤ p.val)]; rfl) w) := by
                intro w; funext i
                by_cases hi : i = l'
                · subst hi
                  have hl_eq : (⟨l'.val, by omega⟩ : Fin (n + 1)) = l := Fin.ext rfl
                  simp only [updateSlot, hl_eq, ↓reduceDIte]
                  exact castBi_eqRec (a := x) hl_eq _ _ _ _ w
                · have hl_ne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ l := fun hs => hi (Fin.ext (by simpa [l'] using congrArg Fin.val hs))
                  simp only [updateSlot, hi, hl_ne, ↓reduceDIte]
              have hm : ∀ w, updateSlot h l w ⟨p.val, by omega⟩ = h ⟨p.val, by omega⟩ := fun w =>
                updateSlot_ne h l ⟨p.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
              have hg : ∀ w (j : Fin (n - p.val)), updateSlot h l w ⟨p.val + 1 + j.val, by omega⟩ = h ⟨p.val + 1 + j.val, by omega⟩ := fun w j =>
                updateSlot_ne h l ⟨p.val + 1 + j.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
              erw [hf ((C.hom _ _).add v₁ v₂), hf v₁, hf v₂, hm, hm, hm]
              simp only [hg]
              erw [castBi_add (fun u v => C.hom u v), β.map_add_f, castBi_add (fun u v => M.hom u v)]
            · by_cases heq : l.val = p.val
              · have hp_lt : p.val < n + 1 := p.isLt
                have hl_eq : l = ⟨p.val, hp_lt⟩ := Fin.ext heq
                subst hl_eq
                have hf : ∀ (w : (C.hom (x (⟨p.val, hp_lt⟩ : Fin (n + 1)).castSucc) (x (⟨p.val, hp_lt⟩ : Fin (n + 1)).succ)).Carrier)
                    (i : Fin p.val), updateSlot h ⟨p.val, hp_lt⟩ w ⟨i.val, by omega⟩ = h ⟨i.val, by omega⟩ := fun w i =>
                  updateSlot_ne h ⟨p.val, hp_lt⟩ ⟨i.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
                have hg : ∀ (w : (C.hom (x (⟨p.val, hp_lt⟩ : Fin (n + 1)).castSucc) (x (⟨p.val, hp_lt⟩ : Fin (n + 1)).succ)).Carrier)
                    (j : Fin (n - p.val)), updateSlot h ⟨p.val, hp_lt⟩ w ⟨p.val + 1 + j.val, by omega⟩ = h ⟨p.val + 1 + j.val, by omega⟩ := fun w j =>
                  updateSlot_ne h ⟨p.val, hp_lt⟩ ⟨p.val + 1 + j.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
                simp only [hf, hg, updateSlot_eq]
                erw [castBi_add (fun u v => C.hom u v), β.map_add_m, castBi_add (fun u v => M.hom u v)]
              · let l' : Fin (n - p.val) := ⟨l.val - (p.val + 1), by omega⟩
                have hf : ∀ w (i : Fin p.val), updateSlot h l w ⟨i.val, by omega⟩ = h ⟨i.val, by omega⟩ := fun w i =>
                  updateSlot_ne h l ⟨i.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
                have hm : ∀ w, updateSlot h l w ⟨p.val, by omega⟩ = h ⟨p.val, by omega⟩ := fun w =>
                  updateSlot_ne h l ⟨p.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
                have hg : ∀ w,
                    (fun j : Fin (n - p.val) => castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inr (b j.castSucc)) (y₂ := Sum.inr (b j.succ))
                      (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_neg (by omega : ¬ p.val + 1 + j.val ≤ p.val)]; congr 2; apply Fin.ext; simp)
                      (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p.val + 1 + j.val + 1 ≤ p.val)]; congr 2; apply Fin.ext; simp only [Fin.val_succ]; omega)
                      (updateSlot h l w ⟨p.val + 1 + j.val, by omega⟩)) =
                    updateSlot (fun j : Fin (n - p.val) => castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inr (b j.castSucc)) (y₂ := Sum.inr (b j.succ))
                      (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_neg (by omega : ¬ p.val + 1 + j.val ≤ p.val)]; congr 2; apply Fin.ext; simp)
                      (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p.val + 1 + j.val + 1 ≤ p.val)]; congr 2; apply Fin.ext; simp only [Fin.val_succ]; omega)
                      (h ⟨p.val + 1 + j.val, by omega⟩)) l'
                      (castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inr (b l'.castSucc)) (y₂ := Sum.inr (b l'.succ))
                        (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_neg (by omega : ¬ l.val ≤ p.val)]; rfl)
                        (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ l.val + 1 ≤ p.val)]; congr 2; apply Fin.ext; simp only [l', Fin.val_succ]; omega) w) := by
                  intro w; funext j
                  by_cases hj : j = l'
                  · subst hj
                    have hl_eq : (⟨p.val + 1 + l'.val, by omega⟩ : Fin (n + 1)) = l := Fin.ext (by simp [l']; omega)
                    simp only [updateSlot, hl_eq, ↓reduceDIte]
                    exact castBi_eqRec (a := x) hl_eq _ _ _ _ w
                  · have hl_ne : (⟨p.val + 1 + j.val, by omega⟩ : Fin (n + 1)) ≠ l := fun hs => by
                      have := congrArg Fin.val hs; simp at this
                      exact hj (Fin.ext (by simp [l']; omega))
                    simp only [updateSlot, hj, hl_ne, ↓reduceDIte]
                erw [hg ((C.hom _ _).add v₁ v₂), hg v₁, hg v₂, hm, hm, hm]
                simp only [hf]
                erw [castBi_add (fun u v => C.hom u v), β.map_add_g, castBi_add (fun u v => M.hom u v)]

private theorem fromBarHomVal_map_smul {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (β : (BarHomMod A B φ n).Carrier) :
    ∀ (x : Fin (n + 2) → (gluedCat A B φ).Obj)
      (h : (i : Fin (n + 1)) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier)
      (l : Fin (n + 1)) (r : k.Carrier) (v : ((gluedCat A B φ).hom (x l.castSucc) (x l.succ)).Carrier),
      fromBarHomVal A B φ n β x (updateSlot h l (((gluedCat A B φ).hom _ _).smul r v)) =
        ((extPhi A B φ).hom (x 0) (x (Fin.last (n + 1)))).smul r
          (fromBarHomVal A B φ n β x (updateSlot h l v)) :=
  let C := gluedCat A B φ
  let M := extPhi A B φ
  fun x h l r v => by
          dsimp only [fromBarHomVal]
          split
          · exact (mod_smul_zero (M.hom _ _) r).symm
          · rename_i p a b hsp
            have hx := detectSplit_some_spec n x p a b hsp
            by_cases hlt : l.val < p.val
            · let l' : Fin p.val := ⟨l.val, hlt⟩
              have hf : ∀ w,
                  (fun i : Fin p.val => castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inl (a i.castSucc)) (y₂ := Sum.inl (a i.succ))
                    (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_pos (by omega : i.val ≤ p.val)]; rfl)
                    (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_pos (by omega : i.val + 1 ≤ p.val)]; rfl)
                    (updateSlot h l w ⟨i.val, by omega⟩)) =
                  updateSlot (fun i : Fin p.val => castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inl (a i.castSucc)) (y₂ := Sum.inl (a i.succ))
                    (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_pos (by omega : i.val ≤ p.val)]; rfl)
                    (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_pos (by omega : i.val + 1 ≤ p.val)]; rfl)
                    (h ⟨i.val, by omega⟩)) l'
                    (castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inl (a l'.castSucc)) (y₂ := Sum.inl (a l'.succ))
                      (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_pos (by omega : l.val ≤ p.val)]; rfl)
                      (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_pos (by omega : l.val + 1 ≤ p.val)]; rfl) w) := by
                intro w; funext i
                by_cases hi : i = l'
                · subst hi
                  have hl_eq : (⟨l'.val, by omega⟩ : Fin (n + 1)) = l := Fin.ext rfl
                  simp only [updateSlot, hl_eq, ↓reduceDIte]
                  exact castBi_eqRec (a := x) hl_eq _ _ _ _ w
                · have hl_ne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ l := fun hs => hi (Fin.ext (by simpa [l'] using congrArg Fin.val hs))
                  simp only [updateSlot, hi, hl_ne, ↓reduceDIte]
              have hm : ∀ w, updateSlot h l w ⟨p.val, by omega⟩ = h ⟨p.val, by omega⟩ := fun w =>
                updateSlot_ne h l ⟨p.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
              have hg : ∀ w (j : Fin (n - p.val)), updateSlot h l w ⟨p.val + 1 + j.val, by omega⟩ = h ⟨p.val + 1 + j.val, by omega⟩ := fun w j =>
                updateSlot_ne h l ⟨p.val + 1 + j.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
              erw [hf ((C.hom _ _).smul r v), hf v, hm, hm]
              simp only [hg]
              erw [castBi_smul (fun u v => C.hom u v), β.map_smul_f, castBi_smul (fun u v => M.hom u v)]
            · by_cases heq : l.val = p.val
              · have hp_lt : p.val < n + 1 := p.isLt
                have hl_eq : l = ⟨p.val, hp_lt⟩ := Fin.ext heq
                subst hl_eq
                have hf : ∀ (w : (C.hom (x (⟨p.val, hp_lt⟩ : Fin (n + 1)).castSucc) (x (⟨p.val, hp_lt⟩ : Fin (n + 1)).succ)).Carrier)
                    (i : Fin p.val), updateSlot h ⟨p.val, hp_lt⟩ w ⟨i.val, by omega⟩ = h ⟨i.val, by omega⟩ := fun w i =>
                  updateSlot_ne h ⟨p.val, hp_lt⟩ ⟨i.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
                have hg : ∀ (w : (C.hom (x (⟨p.val, hp_lt⟩ : Fin (n + 1)).castSucc) (x (⟨p.val, hp_lt⟩ : Fin (n + 1)).succ)).Carrier)
                    (j : Fin (n - p.val)), updateSlot h ⟨p.val, hp_lt⟩ w ⟨p.val + 1 + j.val, by omega⟩ = h ⟨p.val + 1 + j.val, by omega⟩ := fun w j =>
                  updateSlot_ne h ⟨p.val, hp_lt⟩ ⟨p.val + 1 + j.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
                simp only [hf, hg, updateSlot_eq]
                erw [castBi_smul (fun u v => C.hom u v), β.map_smul_m, castBi_smul (fun u v => M.hom u v)]
              · let l' : Fin (n - p.val) := ⟨l.val - (p.val + 1), by omega⟩
                have hf : ∀ w (i : Fin p.val), updateSlot h l w ⟨i.val, by omega⟩ = h ⟨i.val, by omega⟩ := fun w i =>
                  updateSlot_ne h l ⟨i.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
                have hm : ∀ w, updateSlot h l w ⟨p.val, by omega⟩ = h ⟨p.val, by omega⟩ := fun w =>
                  updateSlot_ne h l ⟨p.val, by omega⟩ w (fun hs => by have := congrArg Fin.val hs; simp at this; omega)
                have hg : ∀ w,
                    (fun j : Fin (n - p.val) => castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inr (b j.castSucc)) (y₂ := Sum.inr (b j.succ))
                      (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_neg (by omega : ¬ p.val + 1 + j.val ≤ p.val)]; congr 2; apply Fin.ext; simp)
                      (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p.val + 1 + j.val + 1 ≤ p.val)]; congr 2; apply Fin.ext; simp only [Fin.val_succ]; omega)
                      (updateSlot h l w ⟨p.val + 1 + j.val, by omega⟩)) =
                    updateSlot (fun j : Fin (n - p.val) => castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inr (b j.castSucc)) (y₂ := Sum.inr (b j.succ))
                      (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_neg (by omega : ¬ p.val + 1 + j.val ≤ p.val)]; congr 2; apply Fin.ext; simp)
                      (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p.val + 1 + j.val + 1 ≤ p.val)]; congr 2; apply Fin.ext; simp only [Fin.val_succ]; omega)
                      (h ⟨p.val + 1 + j.val, by omega⟩)) l'
                      (castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inr (b l'.castSucc)) (y₂ := Sum.inr (b l'.succ))
                        (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_neg (by omega : ¬ l.val ≤ p.val)]; rfl)
                        (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ l.val + 1 ≤ p.val)]; congr 2; apply Fin.ext; simp only [l', Fin.val_succ]; omega) w) := by
                  intro w; funext j
                  by_cases hj : j = l'
                  · subst hj
                    have hl_eq : (⟨p.val + 1 + l'.val, by omega⟩ : Fin (n + 1)) = l := Fin.ext (by simp [l']; omega)
                    simp only [updateSlot, hl_eq, ↓reduceDIte]
                    exact castBi_eqRec (a := x) hl_eq _ _ _ _ w
                  · have hl_ne : (⟨p.val + 1 + j.val, by omega⟩ : Fin (n + 1)) ≠ l := fun hs => by
                      have := congrArg Fin.val hs; simp at this
                      exact hj (Fin.ext (by simp [l']; omega))
                    simp only [updateSlot, hj, hl_ne, ↓reduceDIte]
                erw [hg ((C.hom _ _).smul r v), hg v, hm, hm]
                simp only [hf]
                erw [castBi_smul (fun u v => C.hom u v), β.map_smul_g, castBi_smul (fun u v => M.hom u v)]

private def fromBarHom {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (BarHomMod A B φ n) (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (n + 1)) :=
  let M := extPhi A B φ
  { toFun := fun β =>
      { val := fromBarHomVal A B φ n β
        map_add := fromBarHomVal_map_add A B φ n β
        map_smul := fromBarHomVal_map_smul A B φ n β }
    map_add := fun β₁ β₂ => by
      apply cochain_ext; intro x h
      dsimp only [fromBarHomVal, HHCochainMod, BarHomMod]
      split
      · exact ((M.hom _ _).zero_add _).symm
      · exact castBi_add (fun u v => M.hom u v) _ _ _ _
    map_smul := fun r β => by
      apply cochain_ext; intro x h
      dsimp only [fromBarHomVal, HHCochainMod, BarHomMod]
      split
      · exact (mod_smul_zero (M.hom _ _) r).symm
      · exact castBi_smul (fun u v => M.hom u v) _ _ r _ }

/-- Shifted isomorphism `C^{n+1}(𝒞, φ̃) ≅ BarHom^n_{A-B}(φ, φ)`. -/
private def barShiftEquiv {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinEquiv (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (n + 1)) (BarHomMod A B φ n) :=
  let C := gluedCat A B φ
  let M := extPhi A B φ
  { toMap := toBarHom A B φ n
    invMap := fromBarHom A B φ n
    left_inv := fun γ => by
      apply cochain_ext; intro x h
      dsimp only [fromBarHom, fromBarHomVal, toBarHom]
      split
      · rename_i hsp
        have h0_sum : (∃ a, x 0 = Sum.inl a) ∨ (∃ b, x 0 = Sum.inr b) := by
          cases h' : x 0 with | inl a => exact Or.inl ⟨a, rfl⟩ | inr b => exact Or.inr ⟨b, rfl⟩
        have hL_sum : (∃ a, x (Fin.last (n + 1)) = Sum.inl a) ∨ (∃ b, x (Fin.last (n + 1)) = Sum.inr b) := by
          cases h' : x (Fin.last (n + 1)) with | inl a => exact Or.inl ⟨a, rfl⟩ | inr b => exact Or.inr ⟨b, rfl⟩
        rcases h0_sum with ⟨a0, h0⟩ | ⟨b0, h0⟩
        · rcases hL_sum with ⟨aL, hL⟩ | ⟨bL, hL⟩
          · have h0' : ∀ (u v : C.Obj), u = Sum.inl a0 → v = Sum.inl aL → ∀ (w : (M.hom u v).Carrier), (M.hom u v).zero = w := by
              intro u v hu hv w; subst hu; subst hv; rfl
            exact h0' _ _ h0 hL (γ.val x h)
          · rcases detectSplit_none_inr_to_inl n x ⟨a0, h0⟩ ⟨bL, hL⟩ hsp with ⟨i, bi, ai, hiL, hiR⟩
            have hhi : h i = (C.hom (x i.castSucc) (x i.succ)).zero := by
              have h0' : ∀ (u v : C.Obj), u = Sum.inr bi → v = Sum.inl ai → ∀ (w : (C.hom u v).Carrier), w = (C.hom u v).zero := by
                intro u v hu hv w; subst hu; subst hv; rfl
              exact h0' _ _ hiL hiR (h i)
            exact (cochain_zero_at γ x h i hhi).symm
        · have h0' : ∀ (u v : C.Obj), u = Sum.inr b0 → ∀ (w : (M.hom u v).Carrier), (M.hom u v).zero = w := by
            intro u v hu w; subst hu; cases v <;> rfl
          exact h0' _ _ h0 (γ.val x h)
      · rename_i p a b hsp
        have hx := detectSplit_some_spec n x p a b hsp
        erw [castBi_trans]
        have hval := cochain_val_congr γ hx.symm
          (fx := splitMorphs p.val (n - p.val) (by omega) a b
            (fun i : Fin p.val => castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inl (a i.castSucc)) (y₂ := Sum.inl (a i.succ))
              (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_pos (by omega : i.val ≤ p.val)]; rfl)
              (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_pos (by omega : i.val + 1 ≤ p.val)]; rfl)
              (h ⟨i.val, by omega⟩))
            (castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inl (a (Fin.last p.val))) (y₂ := Sum.inr (b 0))
              (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_pos (Nat.le_refl p.val)]; rfl)
              (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p.val + 1 ≤ p.val)]; congr 2; apply Fin.ext; simp only [Fin.val_zero]; omega)
              (h ⟨p.val, by omega⟩))
            (fun j : Fin (n - p.val) => castBi (fun u v => (C.hom u v).Carrier) (x₂ := Sum.inr (b j.castSucc)) (y₂ := Sum.inr (b j.succ))
              (by rw [hx]; simp only [splitObj, Fin.val_castSucc, dif_neg (by omega : ¬ p.val + 1 + j.val ≤ p.val)]; congr 2; apply Fin.ext; simp)
              (by rw [hx]; simp only [splitObj, Fin.val_succ, dif_neg (by omega : ¬ p.val + 1 + j.val + 1 ≤ p.val)]; congr 2; apply Fin.ext; simp only [Fin.val_succ]; omega)
              (h ⟨p.val + 1 + j.val, by omega⟩)))
          (fy := h)
          (fun i => by
            dsimp only [C, splitMorphs]
            by_cases h1 : i.val < p.val
            · simp only [h1, ↓reduceDIte]
              erw [castBi_trans, castBi_trans]
              exact castBi_f_eq h (Fin.ext rfl) _ _
            · by_cases h2 : i.val = p.val
              · simp only [h2, Nat.lt_irrefl, ↓reduceDIte]
                erw [castBi_trans, castBi_trans]
                exact castBi_f_eq h (Fin.ext h2.symm) _ _
              · simp only [h1, h2, ↓reduceDIte]
                erw [castBi_trans, castBi_trans]
                exact castBi_f_eq h (Fin.ext (by dsimp only; omega)) _ _)
        exact hval
    right_inv := fun β => by
      have hbar_ext : ∀ (α₁ α₂ : BarHom A B φ n), α₁.val = α₂.val → α₁ = α₂ := by
        intro α₁ α₂ hv; cases α₁; cases α₂; cases hv; rfl
      apply hbar_ext
      funext p q hpq a b f m g
      let x := splitObj p q hpq a b
      dsimp only [toBarHom, fromBarHom, fromBarHomVal]
      split
      · rename_i hsp
        have h0 : ∃ a0, x 0 = Sum.inl a0 := ⟨a 0, by simp [x, splitObj]⟩
        have hL : ∃ bL, x (Fin.last (n + 1)) = Sum.inr bL :=
          ⟨b (Fin.last q), by simp only [x, splitObj, Fin.val_last, dif_neg (by omega : ¬ n + 1 ≤ p)]; congr 2; apply Fin.ext; simp; omega⟩
        rcases detectSplit_none_inr_to_inl n x h0 hL hsp with ⟨i, bi, ai, hiL, hiR⟩
        -- Contradiction: `x = splitObj p q` has no `inr → inl` step!
        dsimp only [x, splitObj] at hiL hiR
        by_cases h1 : i.castSucc.val ≤ p
        · by_cases h2 : i.succ.val ≤ p
          · simp only [h1, ↓reduceDIte] at hiL; cases hiL
          · simp only [h1, ↓reduceDIte] at hiL; cases hiL
        · by_cases h2 : i.succ.val ≤ p
          · simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
          · simp only [h2, ↓reduceDIte] at hiR; cases hiR
      · rename_i p' a' b' hsp
        have hx' := detectSplit_some_spec n x p' a' b' hsp
        have hpp : p'.val = p := by
          by_cases hlt : p'.val < p
          · have h1 := congrFun hx' ⟨p'.val + 1, by omega⟩
            simp only [x, splitObj, dif_pos (by omega : p'.val + 1 ≤ p), dif_neg (by omega : ¬ p'.val + 1 ≤ p'.val)] at h1
            cases h1
          · by_cases hgt : p < p'.val
            · have h1 := congrFun hx' ⟨p + 1, by omega⟩
              simp only [x, splitObj, dif_neg (by omega : ¬ p + 1 ≤ p), dif_pos (by omega : p + 1 ≤ p'.val)] at h1
              cases h1
            · omega
        have hqq : n - p'.val = q := by omega
        -- Substitute `p'.val = p` and `n - p'.val = q`, then `a' = a`, `b' = b`!
        subst hpp
        subst hqq
        have haeq : a' = a := funext (fun i => by
          have h1 := congrFun hx' ⟨i.val, by omega⟩
          simp only [x, splitObj, dif_pos (by omega : i.val ≤ p'.val)] at h1
          injection h1 with h2; exact h2.symm)
        subst haeq
        have hbeq : b' = b := funext (fun j => by
          have h1 := congrFun hx' ⟨p'.val + 1 + j.val, by omega⟩
          simp only [x, splitObj, dif_neg (by omega : ¬ p'.val + 1 + j.val ≤ p'.val)] at h1
          injection h1 with h2
          have hidx : (⟨p'.val + 1 + j.val - (p'.val + 1), by omega⟩ : Fin (n - p'.val + 1)) = j := Fin.ext (by dsimp only; omega)
          rw [hidx] at h2
          exact h2.symm)
        subst hbeq
        erw [castBi_trans]
        have hf_eq : ∀ (h1 : ∀ i : Fin p'.val, splitObj p'.val (n - p'.val) hpq a' b' (⟨i.val, by omega⟩ : Fin (n + 1)).castSucc = Sum.inl (a' i.castSucc))
            (h2 : ∀ i : Fin p'.val, splitObj p'.val (n - p'.val) hpq a' b' (⟨i.val, by omega⟩ : Fin (n + 1)).succ = Sum.inl (a' i.succ)),
            (fun i : Fin p'.val => castBi (fun u v => ((gluedCat A B φ).hom u v).Carrier) (h1 i) (h2 i) (splitMorphs p'.val (n - p'.val) hpq a' b' f m g ⟨i.val, by omega⟩)) = f := by
          intro h1 h2; funext i
          simp only [splitMorphs, i.isLt, ↓reduceDIte]
          erw [castBi_trans]; rfl
        have hm_eq : ∀ (h1 : splitObj p'.val (n - p'.val) hpq a' b' (⟨p'.val, by omega⟩ : Fin (n + 1)).castSucc = Sum.inl (a' (Fin.last p'.val)))
            (h2 : splitObj p'.val (n - p'.val) hpq a' b' (⟨p'.val, by omega⟩ : Fin (n + 1)).succ = Sum.inr (b' 0)),
            castBi (fun u v => ((gluedCat A B φ).hom u v).Carrier) h1 h2 (splitMorphs p'.val (n - p'.val) hpq a' b' f m g ⟨p'.val, by omega⟩) = m := by
          intro h1 h2
          simp only [splitMorphs, Nat.lt_irrefl, ↓reduceDIte]
          erw [castBi_trans]; rfl
        have hg_eq : ∀ (h1 : ∀ j : Fin (n - p'.val), splitObj p'.val (n - p'.val) hpq a' b' (⟨p'.val + 1 + j.val, by omega⟩ : Fin (n + 1)).castSucc = Sum.inr (b' j.castSucc))
            (h2 : ∀ j : Fin (n - p'.val), splitObj p'.val (n - p'.val) hpq a' b' (⟨p'.val + 1 + j.val, by omega⟩ : Fin (n + 1)).succ = Sum.inr (b' j.succ)),
            (fun j : Fin (n - p'.val) => castBi (fun u v => ((gluedCat A B φ).hom u v).Carrier) (h1 j) (h2 j) (splitMorphs p'.val (n - p'.val) hpq a' b' f m g ⟨p'.val + 1 + j.val, by omega⟩)) = g := by
          intro h1 h2; funext j
          have hk1 : ¬ p'.val + 1 + j.val < p'.val := by omega
          have hk2 : p'.val + 1 + j.val ≠ p'.val := by omega
          simp only [splitMorphs, hk1, hk2, ↓reduceDIte]
          erw [castBi_trans]
          have hidx : (⟨p'.val + 1 + j.val - (p'.val + 1), by omega⟩ : Fin (n - p'.val)) = j := Fin.ext (by dsimp only; omega)
          have hstep : ∀ (j' : Fin (n - p'.val)) (he : j' = j) (ha : Sum.inr (b' j'.castSucc) = Sum.inr (b' j.castSucc)) (hb : Sum.inr (b' j'.succ) = Sum.inr (b' j.succ)),
              castBi (fun u v => ((gluedCat A B φ).hom u v).Carrier) ha hb (g j') = g j := fun j' he _ _ => by subst he; rfl
          exact hstep _ hidx _ _
        erw [hf_eq _ _, hm_eq _ _, hg_eq _ _]
        rfl }

/-- Transported coboundary `dBar : BarHom^n_{A-B}(φ, φ) → BarHom^{n+1}_{A-B}(φ, φ)`. -/
private def barHomCoboundary {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (BarHomMod A B φ n) (BarHomMod A B φ (n + 1)) :=
  let e0 := barShiftEquiv A B φ n
  let e1 := barShiftEquiv A B φ (n + 1)
  let dP := hochschildCoboundary (gluedCat A B φ) (extPhi A B φ) (n + 1)
  { toFun := fun β => e1.toMap.toFun (dP.toFun (e0.invMap.toFun β))
    map_add := fun β₁ β₂ => by rw [e0.invMap.map_add, dP.map_add, e1.toMap.map_add]
    map_smul := fun r β => by rw [e0.invMap.map_smul, dP.map_smul, e1.toMap.map_smul] }

/-! ## Section 5: Parts 4 & 5a — Constructive Long Exact Sequence in Cohomology & Orthogonal Split -/

private theorem homology_eq_iff {k : CommRingData} {M_prev M_cur M_next : ModData k}
    (b_in : LinMap M_prev M_cur) (b_out : LinMap M_cur M_next)
    (c : { c : M_cur.Carrier // b_out.toFun c = M_next.zero }) :
    Quot.mk (HomologyRel b_in b_out) c = (HomologyMod b_in b_out).zero ↔
      ∃ d : M_prev.Carrier, b_in.toFun d = c.val := by
  constructor
  · intro h
    -- Use `Quot.lift` with a `Prop` predicate `P x := ∃ d, b_in d = x.val`!
    let P : { c : M_cur.Carrier // b_out.toFun c = M_next.zero } → Prop :=
      fun x => ∃ d : M_prev.Carrier, b_in.toFun d = x.val
    have hP : ∀ x y, HomologyRel b_in b_out x y → P x = P y := by
      intro x y ⟨d, hd⟩
      apply propext
      constructor
      · intro ⟨d₁, hd₁⟩
        refine ⟨M_prev.sub d₁ d, ?_⟩
        rw [linMap_sub, hd₁, hd]
        change M_cur.add x.val (M_cur.neg (M_cur.add x.val (M_cur.neg y.val))) = y.val
        rw [mod_neg_add, mod_neg_neg, ← M_cur.add_assoc, M_cur.add_neg, M_cur.zero_add]
      · intro ⟨d₂, hd₂⟩
        refine ⟨M_prev.add d d₂, ?_⟩
        rw [b_in.map_add, hd, hd₂, mod_add_sub_cancel]
    have hlift : Quot.lift P hP (Quot.mk (HomologyRel b_in b_out) c) =
        Quot.lift P hP (HomologyMod b_in b_out).zero := congrArg (Quot.lift P hP) h
    have hz : P ⟨M_cur.zero, linMap_zero b_out⟩ := ⟨M_prev.zero, linMap_zero b_in⟩
    exact hlift.mpr hz
  · intro ⟨d, hd⟩
    exact Quot.sound ⟨d, by rw [hd, mod_sub_zero]⟩

private theorem part5a_ortho_split {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)
    (hφ0 : ∀ a b (m : (φ.hom a b).Carrier), m = (φ.hom a b).zero) (n : Nat) :
    Nonempty (LinEquiv
      (match n with
       | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 0)
       | m + 1 => HomologyMod (hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) m)
                    (hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (m + 1)))
      (prodMod
        (match n with
         | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (hochschildCoboundary A (diagBimodule A) 0)
         | m + 1 => HomologyMod (hochschildCoboundary A (diagBimodule A) m) (hochschildCoboundary A (diagBimodule A) (m + 1)))
        (match n with
         | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (hochschildCoboundary B (diagBimodule B) 0)
         | m + 1 => HomologyMod (hochschildCoboundary B (diagBimodule B) m) (hochschildCoboundary B (diagBimodule B) (m + 1))))) := by
  let dC := fun n => hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
  let dA := fun n => hochschildCoboundary A (diagBimodule A) n
  let dB := fun n => hochschildCoboundary B (diagBimodule B) n
  let πc := fun n => cochainPi A B φ n
  let liftc := fun n => cochainLift A B φ n
  have hPzero : ∀ m (u : HHCochain (gluedCat A B φ) (extPhi A B φ) m), u = (HHCochainMod (gluedCat A B φ) (extPhi A B φ) m).zero := by
    intro m u; apply cochain_ext; intro x f
    have hzero : ∀ (p q : (gluedCat A B φ).Obj) (v : ((extPhi A B φ).hom p q).Carrier), v = ((extPhi A B φ).hom p q).zero := by
      intro p q v
      cases p <;> cases q
      · rfl
      · exact hφ0 _ _ v
      · rfl
      · rfl
    exact hzero (x 0) (x (Fin.last m)) (u.val x f)
  have hlift_π : ∀ m (v : HHCochain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) m), (liftc m).toFun ((πc m).toFun v) = v := by
    intro m v
    have hker : (πc m).toFun ((HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) m).sub ((liftc m).toFun ((πc m).toFun v)) v) =
        (prodMod (HHCochainMod A _ m) (HHCochainMod B _ m)).zero := by
      dsimp only [πc, liftc]
      erw [linMap_sub (cochainPi A B φ m), cochainPi_lift A B φ m ((cochainPi A B φ m).toFun v), mod_sub_self]
    have hιr := cochainIota_retr_of_ker A B φ m _ hker
    rw [hPzero m ((cochainRetr A B φ m).toFun _), linMap_zero] at hιr
    exact mod_eq_of_sub_eq_zero _ _ _ hιr.symm
  let eCochain : ∀ m, LinEquiv (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) m)
      (prodMod (HHCochainMod A (diagBimodule A) m) (HHCochainMod B (diagBimodule B) m)) := fun m =>
    { toMap := πc m, invMap := liftc m, left_inv := hlift_π m, right_inv := cochainPi_lift A B φ m }
  cases n with
  | zero =>
    exact ⟨homologyProdEquiv
      (zeroLinMap (zeroMod k) _) (dC 0)
      (zeroLinMap (zeroMod k) _) (dA 0)
      (zeroLinMap (zeroMod k) _) (dB 0)
      (zeroModProdEquiv k) (eCochain 0) (eCochain 1)
      (fun _ => rfl) (cochainPi_comm_d A B φ 0)⟩
  | succ m =>
    exact ⟨homologyProdEquiv
      (dC m) (dC (m + 1))
      (dA m) (dA (m + 1))
      (dB m) (dB (m + 1))
      (eCochain m) (eCochain (m + 1)) (eCochain (m + 2))
      (cochainPi_comm_d A B φ m) (cochainPi_comm_d A B φ (m + 1))⟩

private abbrev lesHHC {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) : ModData k :=
  match n with
  | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 0)
  | m + 1 => HomologyMod (hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) m)
               (hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (m + 1))

private abbrev lesHHA {k : CommRingData} (A : LinearCat k) (n : Nat) : ModData k :=
  match n with
  | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (hochschildCoboundary A (diagBimodule A) 0)
  | m + 1 => HomologyMod (hochschildCoboundary A (diagBimodule A) m) (hochschildCoboundary A (diagBimodule A) (m + 1))

private abbrev lesHHB {k : CommRingData} (B : LinearCat k) (n : Nat) : ModData k :=
  match n with
  | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (hochschildCoboundary B (diagBimodule B) 0)
  | m + 1 => HomologyMod (hochschildCoboundary B (diagBimodule B) m) (hochschildCoboundary B (diagBimodule B) (m + 1))

private abbrev lesExtPhi {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) : ModData k :=
  match n with
  | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (barHomCoboundary A B φ 0)
  | m + 1 => HomologyMod (barHomCoboundary A B φ m) (barHomCoboundary A B φ (m + 1))

private def lesPiH {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (lesHHC A B φ n) (prodMod (lesHHA A n) (lesHHB B n)) :=
  let dA := fun n => hochschildCoboundary A (diagBimodule A) n
  let dB := fun n => hochschildCoboundary B (diagBimodule B) n
  let πc := fun n => cochainPi A B φ n
  match n with
  | 0 =>
    { toFun := Quot.lift
        (fun c =>
          have hAB : ((dA 0).toFun ((πc 0).toFun c.val).1, (dB 0).toFun ((πc 0).toFun c.val).2) =
              ((HHCochainMod A _ 1).zero, (HHCochainMod B _ 1).zero) := by
            exact (cochainPi_comm_d A B φ 0 c.val).symm.trans (by rw [c.property, linMap_zero]; rfl)
          (Quot.mk _ ⟨((πc 0).toFun c.val).1, congrArg Prod.fst hAB⟩,
           Quot.mk _ ⟨((πc 0).toFun c.val).2, congrArg Prod.snd hAB⟩))
        (fun c₁ c₂ h => by
          rcases h with ⟨_, hd⟩
          have heq : c₁.val = c₂.val := mod_eq_of_sub_eq_zero _ _ _ hd.symm
          have hsub : c₁ = c₂ := Subtype.ext heq
          rw [hsub])
      map_add := fun x y => by
        induction x using Quot.ind with | _ x =>
        induction y using Quot.ind with | _ y =>
        exact Prod.ext
          (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.fst ((πc 0).map_add x.val y.val))))
          (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd ((πc 0).map_add x.val y.val))))
      map_smul := fun r x => by
        induction x using Quot.ind with | _ x =>
        exact Prod.ext
          (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.fst ((πc 0).map_smul r x.val))))
          (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd ((πc 0).map_smul r x.val)))) }
  | m + 1 =>
    { toFun := Quot.lift
        (fun c =>
          have hAB : ((dA (m + 1)).toFun ((πc (m + 1)).toFun c.val).1,
                      (dB (m + 1)).toFun ((πc (m + 1)).toFun c.val).2) =
              ((HHCochainMod A _ (m + 2)).zero, (HHCochainMod B _ (m + 2)).zero) := by
            exact (cochainPi_comm_d A B φ (m + 1) c.val).symm.trans (by rw [c.property, linMap_zero]; rfl)
          (Quot.mk _ ⟨((πc (m + 1)).toFun c.val).1, congrArg Prod.fst hAB⟩,
           Quot.mk _ ⟨((πc (m + 1)).toFun c.val).2, congrArg Prod.snd hAB⟩))
        (fun c₁ c₂ h => by
          rcases h with ⟨v, hv⟩
          have h1 := cochainPi_comm_d A B φ m v
          rw [hv, linMap_sub] at h1
          exact Prod.ext
            (Quot.sound ⟨((πc m).toFun v).1, (congrArg Prod.fst h1).symm⟩)
            (Quot.sound ⟨((πc m).toFun v).2, (congrArg Prod.snd h1).symm⟩))
      map_add := fun x y => by
        induction x using Quot.ind with | _ x =>
        induction y using Quot.ind with | _ y =>
        exact Prod.ext
          (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.fst ((πc (m + 1)).map_add x.val y.val))))
          (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd ((πc (m + 1)).map_add x.val y.val))))
      map_smul := fun r x => by
        induction x using Quot.ind with | _ x =>
        exact Prod.ext
          (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.fst ((πc (m + 1)).map_smul r x.val))))
          (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd ((πc (m + 1)).map_smul r x.val)))) }

private def lesConnRaw {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (prodMod (HHCochainMod A (diagBimodule A) n) (HHCochainMod B (diagBimodule B) n)) (BarHomMod A B φ n) :=
  let dC := fun n => hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
  let liftc := fun n => cochainLift A B φ n
  let retrc := fun n => cochainRetr A B φ n
  let shiftIso := fun n => barShiftEquiv A B φ n
  { toFun := fun p => (shiftIso n).toMap.toFun ((retrc (n + 1)).toFun ((dC n).toFun ((liftc n).toFun p)))
    map_add := fun p q => by rw [(liftc n).map_add, (dC n).map_add, (retrc (n + 1)).map_add, (shiftIso n).toMap.map_add]
    map_smul := fun r p => by rw [(liftc n).map_smul, (dC n).map_smul, (retrc (n + 1)).map_smul, (shiftIso n).toMap.map_smul] }

private theorem lesConn_cocycle {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (a : HHCochain A (diagBimodule A) n) (b : HHCochain B (diagBimodule B) n)
    (ha : (hochschildCoboundary A (diagBimodule A) n).toFun a = (HHCochainMod A (diagBimodule A) (n + 1)).zero)
    (hb : (hochschildCoboundary B (diagBimodule B) n).toFun b = (HHCochainMod B (diagBimodule B) (n + 1)).zero) :
    (barHomCoboundary A B φ n).toFun ((lesConnRaw A B φ n).toFun (a, b)) = (BarHomMod A B φ (n + 1)).zero := by
  let dC := fun n => hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
  let dP := fun n => hochschildCoboundary (gluedCat A B φ) (extPhi A B φ) n
  let dA := fun n => hochschildCoboundary A (diagBimodule A) n
  let dB := fun n => hochschildCoboundary B (diagBimodule B) n
  let dBar := fun n => barHomCoboundary A B φ n
  let ιc := fun n => cochainIota A B φ n
  let πc := fun n => cochainPi A B φ n
  let liftc := fun n => cochainLift A B φ n
  let retrc := fun n => cochainRetr A B φ n
  let shiftIso := fun n => barShiftEquiv A B φ n
  have hdC : ∀ m x, (dC (m + 1)).toFun ((dC m).toFun x) = (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (m + 2)).zero :=
    fun m x => hochschildCoboundary_comp_self (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) m x
  have hι_inj : ∀ m u₁ u₂, (ιc m).toFun u₁ = (ιc m).toFun u₂ → u₁ = u₂ := fun m u₁ u₂ h =>
    (cochainRetr_iota A B φ m u₁).symm.trans ((congrArg (retrc m).toFun h).trans (cochainRetr_iota A B φ m u₂))
  have hshift_d : ∀ m u, (shiftIso (m + 1)).toMap.toFun ((dP (m + 1)).toFun u) = (dBar m).toFun ((shiftIso m).toMap.toFun u) := by
    intro m u; dsimp only [dBar, barHomCoboundary]; rw [(shiftIso m).left_inv]
  dsimp only [lesConnRaw]
  erw [← hshift_d n]
  have hker : (πc (n + 1)).toFun ((dC n).toFun ((liftc n).toFun (a, b))) =
      (prodMod (HHCochainMod A (diagBimodule A) (n + 1)) (HHCochainMod B (diagBimodule B) (n + 1))).zero := by
    exact (cochainPi_comm_d A B φ n _).trans (by dsimp only [liftc]; erw [cochainPi_lift A B φ n (a, b), ha, hb]; rfl)
  have hιr : (ιc (n + 1)).toFun ((retrc (n + 1)).toFun ((dC n).toFun ((liftc n).toFun (a, b)))) =
      (dC n).toFun ((liftc n).toFun (a, b)) := cochainIota_retr_of_ker A B φ (n + 1) _ hker
  have hd0 : (dP (n + 1)).toFun ((retrc (n + 1)).toFun ((dC n).toFun ((liftc n).toFun (a, b)))) =
      (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (n + 2)).zero := by
    apply hι_inj (n + 2)
    exact (cochainIota_comm_d A B φ (n + 1) _).symm.trans (by rw [hιr, hdC n, linMap_zero])
  rw [hd0, linMap_zero]

private def lesDeltaH_zero {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    LinMap (prodMod (lesHHA A 0) (lesHHB B 0)) (lesExtPhi A B φ 0) :=
  { toFun := fun ⟨qa, qb⟩ =>
      @Quot.lift
        { α : (HHCochainMod A (diagBimodule A) 0).Carrier // (hochschildCoboundary A (diagBimodule A) 0).toFun α = (HHCochainMod A (diagBimodule A) 1).zero }
        (HomologyRel (zeroLinMap (zeroMod k) (HHCochainMod A (diagBimodule A) 0)) (hochschildCoboundary A (diagBimodule A) 0))
        (lesExtPhi A B φ 0).Carrier
        (fun a =>
          @Quot.lift
            { β : (HHCochainMod B (diagBimodule B) 0).Carrier // (hochschildCoboundary B (diagBimodule B) 0).toFun β = (HHCochainMod B (diagBimodule B) 1).zero }
            (HomologyRel (zeroLinMap (zeroMod k) (HHCochainMod B (diagBimodule B) 0)) (hochschildCoboundary B (diagBimodule B) 0))
            (lesExtPhi A B φ 0).Carrier
            (fun b => Quot.mk (HomologyRel (zeroLinMap (zeroMod k) (BarHomMod A B φ 0)) (barHomCoboundary A B φ 0))
              ⟨(lesConnRaw A B φ 0).toFun (a.val, b.val), lesConn_cocycle A B φ 0 a.val b.val a.property b.property⟩)
            (fun b₁ b₂ h => by
              rcases h with ⟨_, hd⟩
              have hb : b₁ = b₂ := Subtype.ext (mod_eq_of_sub_eq_zero _ _ _ hd.symm)
              rw [hb])
            qb)
        (fun a₁ a₂ h => by
          induction qb using Quot.ind with | _ b =>
          rcases h with ⟨_, hd⟩
          have ha : a₁ = a₂ := Subtype.ext (mod_eq_of_sub_eq_zero _ _ _ hd.symm)
          rw [ha])
        qa
    map_add := fun ⟨qa1, qb1⟩ ⟨qa2, qb2⟩ => by
      induction qa1 using Quot.ind with | _ a1 =>
      induction qb1 using Quot.ind with | _ b1 =>
      induction qa2 using Quot.ind with | _ a2 =>
      induction qb2 using Quot.ind with | _ b2 =>
      exact congrArg (Quot.mk _) (Subtype.ext ((lesConnRaw A B φ 0).map_add (a1.val, b1.val) (a2.val, b2.val)))
    map_smul := fun r ⟨qa, qb⟩ => by
      induction qa using Quot.ind with | _ a =>
      induction qb using Quot.ind with | _ b =>
      exact congrArg (Quot.mk _) (Subtype.ext ((lesConnRaw A B φ 0).map_smul r (a.val, b.val))) }

private theorem lesDeltaH_succ_wdR {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (m : Nat)
    (a : { α : HHCochain A (diagBimodule A) (m + 1) // (hochschildCoboundary A (diagBimodule A) (m + 1)).toFun α = (HHCochainMod A (diagBimodule A) (m + 2)).zero })
    (b₁ b₂ : { β : HHCochain B (diagBimodule B) (m + 1) // (hochschildCoboundary B (diagBimodule B) (m + 1)).toFun β = (HHCochainMod B (diagBimodule B) (m + 2)).zero })
    (h : HomologyRel (hochschildCoboundary B (diagBimodule B) m) (hochschildCoboundary B (diagBimodule B) (m + 1)) b₁ b₂) :
    Quot.mk (HomologyRel (barHomCoboundary A B φ m) (barHomCoboundary A B φ (m + 1)))
      ⟨(lesConnRaw A B φ (m + 1)).toFun (a.val, b₁.val), lesConn_cocycle A B φ (m + 1) a.val b₁.val a.property b₁.property⟩ =
    Quot.mk (HomologyRel (barHomCoboundary A B φ m) (barHomCoboundary A B φ (m + 1)))
      ⟨(lesConnRaw A B φ (m + 1)).toFun (a.val, b₂.val), lesConn_cocycle A B φ (m + 1) a.val b₂.val a.property b₂.property⟩ := by
  let dC := fun n => hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
  let dP := fun n => hochschildCoboundary (gluedCat A B φ) (extPhi A B φ) n
  let dBar := fun n => barHomCoboundary A B φ n
  let ιc := fun n => cochainIota A B φ n
  let πc := fun n => cochainPi A B φ n
  let liftc := fun n => cochainLift A B φ n
  let retrc := fun n => cochainRetr A B φ n
  let shiftIso := fun n => barShiftEquiv A B φ n
  have hdC : ∀ n x, (dC (n + 1)).toFun ((dC n).toFun x) = (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 2)).zero :=
    fun n x => hochschildCoboundary_comp_self (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n x
  have hshift_d : ∀ n u, (shiftIso (n + 1)).toMap.toFun ((dP (n + 1)).toFun u) = (dBar n).toFun ((shiftIso n).toMap.toFun u) := by
    intro n u; dsimp only [dBar, barHomCoboundary]; rw [(shiftIso n).left_inv]
  rcases h with ⟨uB, huB⟩
  let diff := (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (m + 1)).sub
    ((liftc (m + 1)).toFun ((HHCochainMod A _ (m + 1)).zero, (HHCochainMod B _ (m + 1)).sub b₁.val b₂.val))
    ((dC m).toFun ((liftc m).toFun ((HHCochainMod A _ m).zero, uB)))
  have hker : (πc (m + 1)).toFun diff =
      (prodMod (HHCochainMod A _ (m + 1)) (HHCochainMod B _ (m + 1))).zero := by
    dsimp only [diff]
    erw [linMap_sub, cochainPi_lift, cochainPi_comm_d, cochainPi_lift, linMap_zero, huB]
    exact Prod.ext (mod_sub_self (HHCochainMod A (diagBimodule A) (m + 1)) _) (mod_sub_self (HHCochainMod B (diagBimodule B) (m + 1)) _)
  have hιr := cochainIota_retr_of_ker A B φ (m + 1) diff hker
  refine Quot.sound ⟨(shiftIso m).toMap.toFun ((retrc (m + 1)).toFun diff), ?_⟩
  erw [← hshift_d m]
  have hd_eq : (dP (m + 1)).toFun ((retrc (m + 1)).toFun diff) =
      (retrc (m + 2)).toFun ((dC (m + 1)).toFun ((liftc (m + 1)).toFun
        ((HHCochainMod A _ (m + 1)).sub a.val a.val, (HHCochainMod B _ (m + 1)).sub b₁.val b₂.val))) := by
    have h1 : (dC (m + 1)).toFun diff =
        (dC (m + 1)).toFun ((liftc (m + 1)).toFun ((HHCochainMod A _ (m + 1)).zero, (HHCochainMod B _ (m + 1)).sub b₁.val b₂.val)) := by
      dsimp only [diff]
      erw [linMap_sub, hdC m, mod_sub_zero]
    have h2 : (ιc (m + 2)).toFun ((dP (m + 1)).toFun ((retrc (m + 1)).toFun diff)) =
        (dC (m + 1)).toFun diff := by erw [← cochainIota_comm_d, hιr]
    have h3 := congrArg (retrc (m + 2)).toFun h2
    erw [cochainRetr_iota, h1, ← mod_sub_self (HHCochainMod A (diagBimodule A) (m + 1)) a.val] at h3
    exact h3
  rw [hd_eq]
  exact linMap_sub (lesConnRaw A B φ (m + 1)) (a.val, b₁.val) (a.val, b₂.val)

private theorem lesDeltaH_succ_wdL {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (m : Nat)
    (a₁ a₂ : { α : HHCochain A (diagBimodule A) (m + 1) // (hochschildCoboundary A (diagBimodule A) (m + 1)).toFun α = (HHCochainMod A (diagBimodule A) (m + 2)).zero })
    (b : { β : HHCochain B (diagBimodule B) (m + 1) // (hochschildCoboundary B (diagBimodule B) (m + 1)).toFun β = (HHCochainMod B (diagBimodule B) (m + 2)).zero })
    (h : HomologyRel (hochschildCoboundary A (diagBimodule A) m) (hochschildCoboundary A (diagBimodule A) (m + 1)) a₁ a₂) :
    Quot.mk (HomologyRel (barHomCoboundary A B φ m) (barHomCoboundary A B φ (m + 1)))
      ⟨(lesConnRaw A B φ (m + 1)).toFun (a₁.val, b.val), lesConn_cocycle A B φ (m + 1) a₁.val b.val a₁.property b.property⟩ =
    Quot.mk (HomologyRel (barHomCoboundary A B φ m) (barHomCoboundary A B φ (m + 1)))
      ⟨(lesConnRaw A B φ (m + 1)).toFun (a₂.val, b.val), lesConn_cocycle A B φ (m + 1) a₂.val b.val a₂.property b.property⟩ := by
  let dC := fun n => hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
  let dP := fun n => hochschildCoboundary (gluedCat A B φ) (extPhi A B φ) n
  let dBar := fun n => barHomCoboundary A B φ n
  let ιc := fun n => cochainIota A B φ n
  let πc := fun n => cochainPi A B φ n
  let liftc := fun n => cochainLift A B φ n
  let retrc := fun n => cochainRetr A B φ n
  let shiftIso := fun n => barShiftEquiv A B φ n
  have hdC : ∀ n x, (dC (n + 1)).toFun ((dC n).toFun x) = (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 2)).zero :=
    fun n x => hochschildCoboundary_comp_self (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n x
  have hshift_d : ∀ n u, (shiftIso (n + 1)).toMap.toFun ((dP (n + 1)).toFun u) = (dBar n).toFun ((shiftIso n).toMap.toFun u) := by
    intro n u; dsimp only [dBar, barHomCoboundary]; rw [(shiftIso n).left_inv]
  rcases h with ⟨uA, huA⟩
  let diff := (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (m + 1)).sub
    ((liftc (m + 1)).toFun ((HHCochainMod A _ (m + 1)).sub a₁.val a₂.val, (HHCochainMod B _ (m + 1)).zero))
    ((dC m).toFun ((liftc m).toFun (uA, (HHCochainMod B _ m).zero)))
  have hker : (πc (m + 1)).toFun diff =
      (prodMod (HHCochainMod A _ (m + 1)) (HHCochainMod B _ (m + 1))).zero := by
    dsimp only [diff]
    erw [linMap_sub, cochainPi_lift, cochainPi_comm_d, cochainPi_lift, linMap_zero, huA]
    exact Prod.ext (mod_sub_self (HHCochainMod A (diagBimodule A) (m + 1)) _) (mod_sub_self (HHCochainMod B (diagBimodule B) (m + 1)) _)
  have hιr := cochainIota_retr_of_ker A B φ (m + 1) diff hker
  refine Quot.sound ⟨(shiftIso m).toMap.toFun ((retrc (m + 1)).toFun diff), ?_⟩
  erw [← hshift_d m]
  have hd_eq : (dP (m + 1)).toFun ((retrc (m + 1)).toFun diff) =
      (retrc (m + 2)).toFun ((dC (m + 1)).toFun ((liftc (m + 1)).toFun
        ((HHCochainMod A _ (m + 1)).sub a₁.val a₂.val, (HHCochainMod B _ (m + 1)).sub b.val b.val))) := by
    have h1 : (dC (m + 1)).toFun diff =
        (dC (m + 1)).toFun ((liftc (m + 1)).toFun ((HHCochainMod A _ (m + 1)).sub a₁.val a₂.val, (HHCochainMod B _ (m + 1)).zero)) := by
      dsimp only [diff]
      erw [linMap_sub, hdC m, mod_sub_zero]
    have h2 : (ιc (m + 2)).toFun ((dP (m + 1)).toFun ((retrc (m + 1)).toFun diff)) =
        (dC (m + 1)).toFun diff := by erw [← cochainIota_comm_d, hιr]
    have h3 := congrArg (retrc (m + 2)).toFun h2
    erw [cochainRetr_iota, h1, ← mod_sub_self (HHCochainMod B (diagBimodule B) (m + 1)) b.val] at h3
    exact h3
  rw [hd_eq]
  exact linMap_sub (lesConnRaw A B φ (m + 1)) (a₁.val, b.val) (a₂.val, b.val)

private def lesDeltaH_succ {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (m : Nat) :
    LinMap (prodMod (lesHHA A (m + 1)) (lesHHB B (m + 1))) (lesExtPhi A B φ (m + 1)) :=
  { toFun := fun ⟨qa, qb⟩ =>
      @Quot.lift
        { α : (HHCochainMod A (diagBimodule A) (m + 1)).Carrier // (hochschildCoboundary A (diagBimodule A) (m + 1)).toFun α = (HHCochainMod A (diagBimodule A) (m + 2)).zero }
        (HomologyRel (hochschildCoboundary A (diagBimodule A) m) (hochschildCoboundary A (diagBimodule A) (m + 1)))
        (lesExtPhi A B φ (m + 1)).Carrier
        (fun a =>
          @Quot.lift
            { β : (HHCochainMod B (diagBimodule B) (m + 1)).Carrier // (hochschildCoboundary B (diagBimodule B) (m + 1)).toFun β = (HHCochainMod B (diagBimodule B) (m + 2)).zero }
            (HomologyRel (hochschildCoboundary B (diagBimodule B) m) (hochschildCoboundary B (diagBimodule B) (m + 1)))
            (lesExtPhi A B φ (m + 1)).Carrier
            (fun b => Quot.mk (HomologyRel (barHomCoboundary A B φ m) (barHomCoboundary A B φ (m + 1)))
              ⟨(lesConnRaw A B φ (m + 1)).toFun (a.val, b.val), lesConn_cocycle A B φ (m + 1) a.val b.val a.property b.property⟩)
            (fun b₁ b₂ h => lesDeltaH_succ_wdR A B φ m a b₁ b₂ h)
            qb)
        (fun a₁ a₂ h => by
          induction qb using Quot.ind with | _ b =>
          exact lesDeltaH_succ_wdL A B φ m a₁ a₂ b h)
        qa
    map_add := fun ⟨qa1, qb1⟩ ⟨qa2, qb2⟩ => by
      induction qa1 using Quot.ind with | _ a1 =>
      induction qb1 using Quot.ind with | _ b1 =>
      induction qa2 using Quot.ind with | _ a2 =>
      induction qb2 using Quot.ind with | _ b2 =>
      exact congrArg (Quot.mk _) (Subtype.ext ((lesConnRaw A B φ (m + 1)).map_add (a1.val, b1.val) (a2.val, b2.val)))
    map_smul := fun r ⟨qa, qb⟩ => by
      induction qa using Quot.ind with | _ a =>
      induction qb using Quot.ind with | _ b =>
      exact congrArg (Quot.mk _) (Subtype.ext ((lesConnRaw A B φ (m + 1)).map_smul r (a.val, b.val))) }

private def lesDeltaH {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (prodMod (lesHHA A n) (lesHHB B n)) (lesExtPhi A B φ n) :=
  match n with
  | 0 => lesDeltaH_zero A B φ
  | m + 1 => lesDeltaH_succ A B φ m

private def lesJRaw {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (BarHomMod A B φ n) (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 1)) :=
  let ιc := fun n => cochainIota A B φ n
  let shiftIso := fun n => barShiftEquiv A B φ n
  { toFun := fun β => (ιc (n + 1)).toFun ((shiftIso n).invMap.toFun β)
    map_add := fun β₁ β₂ => by rw [(shiftIso n).invMap.map_add, (ιc (n + 1)).map_add]
    map_smul := fun r β => by rw [(shiftIso n).invMap.map_smul, (ιc (n + 1)).map_smul] }

private theorem lesJ_cocycle {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (β : BarHom A B φ n)
    (hβ : (barHomCoboundary A B φ n).toFun β = (BarHomMod A B φ (n + 1)).zero) :
    (hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 1)).toFun ((lesJRaw A B φ n).toFun β) =
      (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 2)).zero := by
  let dP := fun n => hochschildCoboundary (gluedCat A B φ) (extPhi A B φ) n
  let dBar := fun n => barHomCoboundary A B φ n
  let shiftIso := fun n => barShiftEquiv A B φ n
  have hshift_d : ∀ m u, (shiftIso (m + 1)).toMap.toFun ((dP (m + 1)).toFun u) = (dBar m).toFun ((shiftIso m).toMap.toFun u) := by
    intro m u; dsimp only [dBar, barHomCoboundary]; rw [(shiftIso m).left_inv]
  dsimp only [lesJRaw]
  erw [cochainIota_comm_d]
  have hdP0 : (dP (n + 1)).toFun ((shiftIso n).invMap.toFun β) = (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (n + 2)).zero := by
    have h1 : (shiftIso (n + 1)).toMap.toFun ((dP (n + 1)).toFun ((shiftIso n).invMap.toFun β)) = (BarHomMod A B φ (n + 1)).zero := by
      erw [hshift_d n, (shiftIso n).right_inv, hβ]
    have h2 := congrArg (shiftIso (n + 1)).invMap.toFun h1
    rw [(shiftIso (n + 1)).left_inv, linMap_zero] at h2
    exact h2
  rw [hdP0, linMap_zero]

private def lesJH {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) :
    LinMap (lesExtPhi A B φ n) (lesHHC A B φ (n + 1)) :=
  let dP := fun n => hochschildCoboundary (gluedCat A B φ) (extPhi A B φ) n
  let dBar := fun n => barHomCoboundary A B φ n
  let shiftIso := fun n => barShiftEquiv A B φ n
  let jRaw := lesJRaw A B φ
  have hj_cocycle := lesJ_cocycle A B φ
  have hshift_d : ∀ m u, (shiftIso (m + 1)).toMap.toFun ((dP (m + 1)).toFun u) = (dBar m).toFun ((shiftIso m).toMap.toFun u) := by
    intro m u; dsimp only [dBar, barHomCoboundary]; rw [(shiftIso m).left_inv]
  match n with
  | 0 =>
    { toFun := Quot.lift
        (fun w => Quot.mk _ ⟨(jRaw 0).toFun w.val, hj_cocycle 0 w.val w.property⟩)
        (fun w₁ w₂ h => by
          rcases h with ⟨_, hd⟩
          have hw : w₁ = w₂ := Subtype.ext (mod_eq_of_sub_eq_zero _ _ _ hd.symm)
          rw [hw])
      map_add := fun x y => by
        induction x using Quot.ind with | _ x =>
        induction y using Quot.ind with | _ y =>
        exact congrArg (Quot.mk _) (Subtype.ext ((jRaw 0).map_add x.val y.val))
      map_smul := fun r x => by
        induction x using Quot.ind with | _ x =>
        exact congrArg (Quot.mk _) (Subtype.ext ((jRaw 0).map_smul r x.val)) }
  | m + 1 =>
    { toFun := Quot.lift
        (fun w => Quot.mk _ ⟨(jRaw (m + 1)).toFun w.val, hj_cocycle (m + 1) w.val w.property⟩)
        (fun w₁ w₂ h => by
          rcases h with ⟨u, hu⟩
          refine Quot.sound ⟨(jRaw m).toFun u, ?_⟩
          dsimp only [jRaw, lesJRaw]
          erw [cochainIota_comm_d]
          have h1 : (dP (m + 1)).toFun ((shiftIso m).invMap.toFun u) =
              (shiftIso (m + 1)).invMap.toFun ((dBar m).toFun u) := by
            have h2 := hshift_d m ((shiftIso m).invMap.toFun u)
            rw [(shiftIso m).right_inv] at h2
            have h3 := congrArg (shiftIso (m + 1)).invMap.toFun h2
            rw [(shiftIso (m + 1)).left_inv] at h3
            exact h3
          rw [h1, hu, linMap_sub, linMap_sub])
      map_add := fun x y => by
        induction x using Quot.ind with | _ x =>
        induction y using Quot.ind with | _ y =>
        exact congrArg (Quot.mk _) (Subtype.ext ((jRaw (m + 1)).map_add x.val y.val))
      map_smul := fun r x => by
        induction x using Quot.ind with | _ x =>
        exact congrArg (Quot.mk _) (Subtype.ext ((jRaw (m + 1)).map_smul r x.val)) }

private theorem part4_and_5a_les {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
      (let HHC := fun n => match n with
         | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 0)
         | m + 1 => HomologyMod (hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) m) (hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (m + 1))
       let HHA := fun n => match n with
         | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (hochschildCoboundary A (diagBimodule A) 0)
         | m + 1 => HomologyMod (hochschildCoboundary A (diagBimodule A) m) (hochschildCoboundary A (diagBimodule A) (m + 1))
       let HHB := fun n => match n with
         | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (hochschildCoboundary B (diagBimodule B) 0)
         | m + 1 => HomologyMod (hochschildCoboundary B (diagBimodule B) m) (hochschildCoboundary B (diagBimodule B) (m + 1))
       let ExtPhi := fun n => match n with
         | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (barHomCoboundary A B φ 0)
         | m + 1 => HomologyMod (barHomCoboundary A B φ m) (barHomCoboundary A B φ (m + 1))
       ∃ (πH : ∀ n, LinMap (HHC n) (prodMod (HHA n) (HHB n)))
         (δH : ∀ n, LinMap (prodMod (HHA n) (HHB n)) (ExtPhi n))
         (jH : ∀ n, LinMap (ExtPhi n) (HHC (n + 1))),
         (∀ x₁ x₂, (πH 0).toFun x₁ = (πH 0).toFun x₂ → x₁ = x₂) ∧
         (∀ n, IsExactAt (πH n) (δH n) ∧
               IsExactAt (δH n) (jH n) ∧
               IsExactAt (jH n) (πH (n + 1))) ∧
         (∀ (zA : { α : HHCochain A (diagBimodule A) 0 // (hochschildCoboundary A (diagBimodule A) 0).toFun α = (HHCochainMod A (diagBimodule A) 1).zero })
            (zB : { β : HHCochain B (diagBimodule B) 0 // (hochschildCoboundary B (diagBimodule B) 0).toFun β = (HHCochainMod B (diagBimodule B) 1).zero }),
            ∃ (w : { γ : BarHom A B φ 0 // (barHomCoboundary A B φ 0).toFun γ = (BarHomMod A B φ 1).zero }),
              (δH 0).toFun (Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (hochschildCoboundary A (diagBimodule A) 0)) zA,
                            Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (hochschildCoboundary B (diagBimodule B) 0)) zB) =
                Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (barHomCoboundary A B φ 0)) w ∧
              ∀ (a : A.Obj) (b : B.Obj) (m : (φ.hom a b).Carrier),
                w.val.val 0 0 rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) =
                  (φ.hom a b).sub
                    (φ.actR m (zB.val.val (fun _ => b) (fun i => Fin.elim0 i)))
                    (φ.actL (zA.val.val (fun _ => a) (fun i => Fin.elim0 i)) m)) ∧
         ((∀ a b (m : (φ.hom a b).Carrier), m = (φ.hom a b).zero) →
           ∀ n, Nonempty (LinEquiv (HHC n) (prodMod (HHA n) (HHB n))))) := by
  let dC := fun n => hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
  let dP := fun n => hochschildCoboundary (gluedCat A B φ) (extPhi A B φ) n
  let dA := fun n => hochschildCoboundary A (diagBimodule A) n
  let dB := fun n => hochschildCoboundary B (diagBimodule B) n
  let dBar := fun n => barHomCoboundary A B φ n
  let ιc := fun n => cochainIota A B φ n
  let πc := fun n => cochainPi A B φ n
  let liftc := fun n => cochainLift A B φ n
  let retrc := fun n => cochainRetr A B φ n
  let shiftIso := fun n => barShiftEquiv A B φ n
  have hdC : ∀ n x, (dC (n + 1)).toFun ((dC n).toFun x) = (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 2)).zero :=
    fun n x => hochschildCoboundary_comp_self (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n x
  have hdP : ∀ n x, (dP (n + 1)).toFun ((dP n).toFun x) = (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (n + 2)).zero :=
    fun n x => hochschildCoboundary_comp_self (gluedCat A B φ) (extPhi A B φ) n x
  have hdA : ∀ n x, (dA (n + 1)).toFun ((dA n).toFun x) = (HHCochainMod A (diagBimodule A) (n + 2)).zero :=
    fun n x => hochschildCoboundary_comp_self A (diagBimodule A) n x
  have hdB : ∀ n x, (dB (n + 1)).toFun ((dB n).toFun x) = (HHCochainMod B (diagBimodule B) (n + 2)).zero :=
    fun n x => hochschildCoboundary_comp_self B (diagBimodule B) n x
  have hdBar : ∀ n x, (dBar (n + 1)).toFun ((dBar n).toFun x) = (BarHomMod A B φ (n + 2)).zero := by
    intro n x
    dsimp only [dBar, barHomCoboundary]
    rw [(shiftIso (n + 1)).left_inv, hdP (n + 1), linMap_zero]
  have hP0 : ∀ (α : (HHCochainMod (gluedCat A B φ) (extPhi A B φ) 0).Carrier), α = (HHCochainMod (gluedCat A B φ) (extPhi A B φ) 0).zero := by
    intro α; apply cochain_ext; intro x f
    have hdiag : ∀ (p : (gluedCat A B φ).Obj) (v : ((extPhi A B φ).hom p p).Carrier), v = ((extPhi A B φ).hom p p).zero := by
      intro p v; cases p <;> rfl
    exact hdiag (x 0) (α.val x f)
  have hι_inj : ∀ n u₁ u₂, (ιc n).toFun u₁ = (ιc n).toFun u₂ → u₁ = u₂ := by
    intro n u₁ u₂ h
    have h1 := congrArg (retrc n).toFun h
    exact (cochainRetr_iota A B φ n u₁).symm.trans (h1.trans (cochainRetr_iota A B φ n u₂))
  have hπ_ι : ∀ n u, (πc n).toFun ((ιc n).toFun u) =
      (prodMod (HHCochainMod A (diagBimodule A) n) (HHCochainMod B (diagBimodule B) n)).zero := by
    intro n u
    exact Prod.ext (cochain_ext (fun _ _ => rfl)) (cochain_ext (fun _ _ => rfl))
  have hshift_d : ∀ n u, (shiftIso (n + 1)).toMap.toFun ((dP (n + 1)).toFun u) =
      (dBar n).toFun ((shiftIso n).toMap.toFun u) := by
    intro n u
    dsimp only [dBar, barHomCoboundary]
    rw [(shiftIso n).left_inv]
  -- Construct cohomology maps `πH`, `δH`, `jH`:
  let HHC := fun n => match n with
    | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dC 0)
    | m + 1 => HomologyMod (dC m) (dC (m + 1))
  let HHA := fun n => match n with
    | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dA 0)
    | m + 1 => HomologyMod (dA m) (dA (m + 1))
  let HHB := fun n => match n with
    | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dB 0)
    | m + 1 => HomologyMod (dB m) (dB (m + 1))
  let ExtPhi := fun n => match n with
    | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dBar 0)
    | m + 1 => HomologyMod (dBar m) (dBar (m + 1))
  -- 1. `πH n : HHC n → HHA n ⊕ HHB n`
  let πH := lesPiH A B φ
  let connRaw := lesConnRaw A B φ
  have hconn_cocycle := lesConn_cocycle A B φ
  let δH := lesDeltaH A B φ
  let jRaw := lesJRaw A B φ
  let jH := lesJH A B φ
  refine ⟨πH, δH, jH, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of `πH 0`
    intro x₁ x₂ h
    induction x₁ using Quot.ind with | _ c₁ =>
    induction x₂ using Quot.ind with | _ c₂ =>
    have hdiff : (πH 0).toFun ((HHC 0).sub (Quot.mk _ c₁) (Quot.mk _ c₂)) = (prodMod (HHA 0) (HHB 0)).zero := by
      erw [linMap_sub (πH 0), h, mod_sub_self]
    have hA : (Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dA 0))
        ⟨((πc 0).toFun ((HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 0).sub c₁.val c₂.val)).1,
         by erw [linMap_sub (πc 0)]; dsimp only [prodMod]; erw [linMap_sub (dA 0)]; have h1 : (dA 0).toFun ((πc 0).toFun c₁.val).1 = (HHCochainMod A (diagBimodule A) 1).zero := (congrArg Prod.fst (cochainPi_comm_d A B φ 0 c₁.val)).symm.trans (by rw [c₁.property, linMap_zero]; rfl); have h2 : (dA 0).toFun ((πc 0).toFun c₂.val).1 = (HHCochainMod A (diagBimodule A) 1).zero := (congrArg Prod.fst (cochainPi_comm_d A B φ 0 c₂.val)).symm.trans (by rw [c₂.property, linMap_zero]; rfl); erw [h1, h2, mod_sub_self]⟩) = (HHA 0).zero := by
      exact congrArg Prod.fst hdiff
    have hB : (Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dB 0))
        ⟨((πc 0).toFun ((HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 0).sub c₁.val c₂.val)).2,
         by erw [linMap_sub (πc 0)]; dsimp only [prodMod]; erw [linMap_sub (dB 0)]; have h1 : (dB 0).toFun ((πc 0).toFun c₁.val).2 = (HHCochainMod B (diagBimodule B) 1).zero := (congrArg Prod.snd (cochainPi_comm_d A B φ 0 c₁.val)).symm.trans (by rw [c₁.property, linMap_zero]; rfl); have h2 : (dB 0).toFun ((πc 0).toFun c₂.val).2 = (HHCochainMod B (diagBimodule B) 1).zero := (congrArg Prod.snd (cochainPi_comm_d A B φ 0 c₂.val)).symm.trans (by rw [c₂.property, linMap_zero]; rfl); erw [h1, h2, mod_sub_self]⟩) = (HHB 0).zero := by
      exact congrArg Prod.snd hdiff
    rcases (homology_eq_iff _ _ _).mp hA with ⟨_, hA0⟩
    rcases (homology_eq_iff _ _ _).mp hB with ⟨_, hB0⟩
    have hker : (πc 0).toFun ((HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 0).sub c₁.val c₂.val) =
        (prodMod (HHCochainMod A _ 0) (HHCochainMod B _ 0)).zero :=
      Prod.ext hA0.symm hB0.symm
    have hιr := cochainIota_retr_of_ker A B φ 0 _ hker
    rw [hP0 ((retrc 0).toFun _), linMap_zero] at hιr
    exact congrArg (Quot.mk _) (Subtype.ext (mod_eq_of_sub_eq_zero _ _ _ hιr.symm))
  · -- Exactness at `HH^n(A) ⊕ HH^n(B)`, `Ext^n(φ, φ)`, and `HH^{n+1}(𝒞)` for all `n`
    intro n
    refine ⟨?_, ?_, ?_⟩
    · -- 1. `IsExactAt (πH n) (δH n)`
      constructor
      · intro x
        cases n with
        | zero =>
          induction x using Quot.ind with | _ c =>
          -- `c - lift(π c) ∈ ker(π_0) = im(ι_0) = 0`, so `lift(π c) = c`, hence `dC 0 (lift(π c)) = dC 0 c = 0`!
          have hker : (πc 0).toFun ((HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 0).sub ((liftc 0).toFun ((πc 0).toFun c.val)) c.val) =
              (prodMod (HHCochainMod A _ 0) (HHCochainMod B _ 0)).zero := by
            erw [linMap_sub, cochainPi_lift, mod_sub_self]
          have hιr := cochainIota_retr_of_ker A B φ 0 _ hker
          rw [hP0 ((retrc 0).toFun _), linMap_zero] at hιr
          have heq : (liftc 0).toFun ((πc 0).toFun c.val) = c.val := mod_eq_of_sub_eq_zero _ _ _ hιr.symm
          apply (homology_eq_iff _ _ _).mpr
          refine ⟨(), ?_⟩
          change (BarHomMod A B φ 0).zero = (shiftIso 0).toMap.toFun ((retrc 1).toFun ((dC 0).toFun ((liftc 0).toFun ((πc 0).toFun c.val))))
          rw [heq, c.property, linMap_zero, linMap_zero]
        | succ m =>
          induction x using Quot.ind with | _ c =>
          let diff := (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (m + 1)).sub ((liftc (m + 1)).toFun ((πc (m + 1)).toFun c.val)) c.val
          have hker : (πc (m + 1)).toFun diff =
              (prodMod (HHCochainMod A _ (m + 1)) (HHCochainMod B _ (m + 1))).zero := by
            dsimp only [diff]; erw [linMap_sub, cochainPi_lift, mod_sub_self]
          have hιr := cochainIota_retr_of_ker A B φ (m + 1) diff hker
          apply (homology_eq_iff _ _ _).mpr
          refine ⟨(shiftIso m).toMap.toFun ((retrc (m + 1)).toFun diff), ?_⟩
          erw [← hshift_d m]
          have hd_eq : (dP (m + 1)).toFun ((retrc (m + 1)).toFun diff) =
              (retrc (m + 2)).toFun ((dC (m + 1)).toFun ((liftc (m + 1)).toFun ((πc (m + 1)).toFun c.val))) := by
            have h1 : (ιc (m + 2)).toFun ((dP (m + 1)).toFun ((retrc (m + 1)).toFun diff)) =
                (dC (m + 1)).toFun ((liftc (m + 1)).toFun ((πc (m + 1)).toFun c.val)) := by
              erw [← cochainIota_comm_d, hιr]
              dsimp only [diff]
              erw [linMap_sub, c.property, mod_sub_zero]
            have h2 := congrArg (retrc (m + 2)).toFun h1
            erw [cochainRetr_iota] at h2
            exact h2
          rw [hd_eq]; rfl
      · intro ⟨qa, qb⟩ hδ
        cases n with
        | zero =>
          induction qa using Quot.ind with | _ a =>
          induction qb using Quot.ind with | _ b =>
          rcases (homology_eq_iff _ _ _).mp hδ with ⟨_, hw⟩
          -- `connRaw 0 (a, b) = 0`, so `retrc 1 (dC 0 (liftc 0 (a, b))) = 0`, hence `dC 0 (liftc 0 (a, b)) = 0`!
          have hr0 : (retrc 1).toFun ((dC 0).toFun ((liftc 0).toFun (a.val, b.val))) = (HHCochainMod (gluedCat A B φ) (extPhi A B φ) 1).zero := by
            have h1 := congrArg (shiftIso 0).invMap.toFun hw.symm
            dsimp only [lesConnRaw] at h1
            erw [(shiftIso 0).left_inv, linMap_zero] at h1
            exact h1
          have hker : (πc 1).toFun ((dC 0).toFun ((liftc 0).toFun (a.val, b.val))) =
              (prodMod (HHCochainMod A _ 1) (HHCochainMod B _ 1)).zero := by
            erw [cochainPi_comm_d, cochainPi_lift, a.property, b.property]; rfl
          have hd0 : (dC 0).toFun ((liftc 0).toFun (a.val, b.val)) = (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 1).zero := by
            have hιr := cochainIota_retr_of_ker A B φ 1 _ hker
            rw [hr0, linMap_zero] at hιr
            exact hιr.symm
          refine ⟨Quot.mk _ ⟨(liftc 0).toFun (a.val, b.val), hd0⟩, ?_⟩
          exact Prod.ext
            (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.fst (cochainPi_lift A B φ 0 (a.val, b.val)))))
            (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd (cochainPi_lift A B φ 0 (a.val, b.val)))))
        | succ m =>
          induction qa using Quot.ind with | _ a =>
          induction qb using Quot.ind with | _ b =>
          rcases (homology_eq_iff _ _ _).mp hδ with ⟨u, hu⟩
          -- `dBar m u = connRaw (m + 1) (a, b)`, so `lift (a, b) - ι (shift⁻¹ u)` is a cocycle lifting `(a, b)`!
          let c := (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (m + 1)).sub
            ((liftc (m + 1)).toFun (a.val, b.val))
            ((ιc (m + 1)).toFun ((shiftIso m).invMap.toFun u))
          have hc : (dC (m + 1)).toFun c = (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (m + 2)).zero := by
            dsimp only [c]
            erw [linMap_sub, cochainIota_comm_d]
            have hker : (πc (m + 2)).toFun ((dC (m + 1)).toFun ((liftc (m + 1)).toFun (a.val, b.val))) =
                (prodMod (HHCochainMod A _ (m + 2)) (HHCochainMod B _ (m + 2))).zero := by
              erw [cochainPi_comm_d, cochainPi_lift, a.property, b.property]; rfl
            have hιr := cochainIota_retr_of_ker A B φ (m + 2) _ hker
            have hmatch : (dP (m + 1)).toFun ((shiftIso m).invMap.toFun u) =
                (retrc (m + 2)).toFun ((dC (m + 1)).toFun ((liftc (m + 1)).toFun (a.val, b.val))) := by
              have h1 := hshift_d m ((shiftIso m).invMap.toFun u)
              rw [(shiftIso m).right_inv] at h1
              have h2 := h1.trans hu
              have h3 := congrArg (shiftIso (m + 1)).invMap.toFun h2
              dsimp only [lesConnRaw] at h3
              erw [(shiftIso (m + 1)).left_inv, (shiftIso (m + 1)).left_inv] at h3
              exact h3
            rw [hmatch, hιr, mod_sub_self]
          refine ⟨Quot.mk _ ⟨c, hc⟩, ?_⟩
          have hπc : (πc (m + 1)).toFun c = (a.val, b.val) := by
            dsimp only [c]
            erw [linMap_sub, cochainPi_lift, hπ_ι, mod_sub_zero]
          exact Prod.ext
            (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.fst hπc)))
            (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd hπc)))
    · -- 2. `IsExactAt (δH n) (jH n)`
      constructor
      · intro ⟨qa, qb⟩
        cases n with
        | zero =>
          induction qa using Quot.ind with | _ a =>
          induction qb using Quot.ind with | _ b =>
          apply (homology_eq_iff _ _ _).mpr
          refine ⟨(liftc 0).toFun (a.val, b.val), ?_⟩
          have hker : (πc 1).toFun ((dC 0).toFun ((liftc 0).toFun (a.val, b.val))) =
              (prodMod (HHCochainMod A _ 1) (HHCochainMod B _ 1)).zero := by
            erw [cochainPi_comm_d, cochainPi_lift, a.property, b.property]; rfl
          have hιr := cochainIota_retr_of_ker A B φ 1 _ hker
          change (dC 0).toFun ((liftc 0).toFun (a.val, b.val)) =
            (ιc 1).toFun ((shiftIso 0).invMap.toFun ((shiftIso 0).toMap.toFun ((retrc 1).toFun ((dC 0).toFun ((liftc 0).toFun (a.val, b.val))))))
          rw [(shiftIso 0).left_inv, hιr]
        | succ m =>
          induction qa using Quot.ind with | _ a =>
          induction qb using Quot.ind with | _ b =>
          apply (homology_eq_iff _ _ _).mpr
          refine ⟨(liftc (m + 1)).toFun (a.val, b.val), ?_⟩
          have hker : (πc (m + 2)).toFun ((dC (m + 1)).toFun ((liftc (m + 1)).toFun (a.val, b.val))) =
              (prodMod (HHCochainMod A _ (m + 2)) (HHCochainMod B _ (m + 2))).zero := by
            erw [cochainPi_comm_d, cochainPi_lift, a.property, b.property]; rfl
          have hιr := cochainIota_retr_of_ker A B φ (m + 2) _ hker
          change (dC (m + 1)).toFun ((liftc (m + 1)).toFun (a.val, b.val)) =
            (ιc (m + 2)).toFun ((shiftIso (m + 1)).invMap.toFun ((shiftIso (m + 1)).toMap.toFun ((retrc (m + 2)).toFun ((dC (m + 1)).toFun ((liftc (m + 1)).toFun (a.val, b.val))))))
          rw [(shiftIso (m + 1)).left_inv, hιr]
      · intro y hj
        cases n with
        | zero =>
          induction y using Quot.ind with | _ w =>
          rcases (homology_eq_iff _ _ _).mp hj with ⟨v, hv⟩
          have hπv : ((dA 0).toFun ((πc 0).toFun v).1, (dB 0).toFun ((πc 0).toFun v).2) =
              ((HHCochainMod A _ 1).zero, (HHCochainMod B _ 1).zero) := by
            erw [← cochainPi_comm_d A B φ 0 v, hv]
            exact hπ_ι 1 _
          let a : { α : HHCochain A (diagBimodule A) 0 // (dA 0).toFun α = (HHCochainMod A _ 1).zero } :=
            ⟨((πc 0).toFun v).1, congrArg Prod.fst hπv⟩
          let b : { β : HHCochain B (diagBimodule B) 0 // (dB 0).toFun β = (HHCochainMod B _ 1).zero } :=
            ⟨((πc 0).toFun v).2, congrArg Prod.snd hπv⟩
          let diff := (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 0).sub ((liftc 0).toFun (a.val, b.val)) v
          have hker : (πc 0).toFun diff = (prodMod (HHCochainMod A _ 0) (HHCochainMod B _ 0)).zero := by
            dsimp only [diff]; erw [linMap_sub, cochainPi_lift]; exact mod_sub_self _ _
          have hιr := cochainIota_retr_of_ker A B φ 0 diff hker
          rw [hP0 ((retrc 0).toFun diff), linMap_zero] at hιr
          have hv_eq : (liftc 0).toFun (a.val, b.val) = v := mod_eq_of_sub_eq_zero _ _ _ hιr.symm
          refine ⟨(Quot.mk _ a, Quot.mk _ b), ?_⟩
          apply congrArg (Quot.mk _)
          apply Subtype.ext
          change (shiftIso 0).toMap.toFun ((retrc 1).toFun ((dC 0).toFun ((liftc 0).toFun (a.val, b.val)))) = w.val
          erw [hv_eq, hv, cochainRetr_iota, (shiftIso 0).right_inv]
        | succ m =>
          induction y using Quot.ind with | _ w =>
          rcases (homology_eq_iff _ _ _).mp hj with ⟨v, hv⟩
          have hπv : ((dA (m + 1)).toFun ((πc (m + 1)).toFun v).1, (dB (m + 1)).toFun ((πc (m + 1)).toFun v).2) =
              ((HHCochainMod A _ (m + 2)).zero, (HHCochainMod B _ (m + 2)).zero) := by
            erw [← cochainPi_comm_d A B φ (m + 1) v, hv]
            exact hπ_ι (m + 2) _
          let a : { α : HHCochain A (diagBimodule A) (m + 1) // (dA (m + 1)).toFun α = (HHCochainMod A _ (m + 2)).zero } :=
            ⟨((πc (m + 1)).toFun v).1, congrArg Prod.fst hπv⟩
          let b : { β : HHCochain B (diagBimodule B) (m + 1) // (dB (m + 1)).toFun β = (HHCochainMod B _ (m + 2)).zero } :=
            ⟨((πc (m + 1)).toFun v).2, congrArg Prod.snd hπv⟩
          let diff := (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (m + 1)).sub ((liftc (m + 1)).toFun (a.val, b.val)) v
          have hker : (πc (m + 1)).toFun diff = (prodMod (HHCochainMod A _ (m + 1)) (HHCochainMod B _ (m + 1))).zero := by
            dsimp only [diff]; erw [linMap_sub, cochainPi_lift]; exact mod_sub_self _ _
          have hιr := cochainIota_retr_of_ker A B φ (m + 1) diff hker
          refine ⟨(Quot.mk _ a, Quot.mk _ b), ?_⟩
          refine Quot.sound ⟨(shiftIso m).toMap.toFun ((retrc (m + 1)).toFun diff), ?_⟩
          erw [← hshift_d m]
          have hd_eq : (dP (m + 1)).toFun ((retrc (m + 1)).toFun diff) =
              (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (m + 2)).sub
                ((retrc (m + 2)).toFun ((dC (m + 1)).toFun ((liftc (m + 1)).toFun (a.val, b.val))))
                ((shiftIso (m + 1)).invMap.toFun w.val) := by
            have h1 : (ιc (m + 2)).toFun ((dP (m + 1)).toFun ((retrc (m + 1)).toFun diff)) =
                (dC (m + 1)).toFun diff := by erw [← cochainIota_comm_d, hιr]
            have h2 := congrArg (retrc (m + 2)).toFun h1
            erw [cochainRetr_iota] at h2
            have h3 : (retrc (m + 2)).toFun ((dC (m + 1)).toFun diff) =
                (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (m + 2)).sub
                  ((retrc (m + 2)).toFun ((dC (m + 1)).toFun ((liftc (m + 1)).toFun (a.val, b.val))))
                  ((shiftIso (m + 1)).invMap.toFun w.val) := by
              dsimp only [diff]
              erw [linMap_sub (dC (m + 1)), linMap_sub (retrc (m + 2)), hv, cochainRetr_iota]
            exact h2.trans h3
          erw [hd_eq, linMap_sub, (shiftIso (m + 1)).right_inv]; rfl
    · -- 3. `IsExactAt (jH n) (πH (n + 1))`
      constructor
      · intro y
        cases n with
        | zero =>
          induction y using Quot.ind with | _ w =>
          have h0 : (πc 1).toFun ((jRaw 0).toFun w.val) =
              (prodMod (HHCochainMod A _ 1) (HHCochainMod B _ 1)).zero := hπ_ι 1 _
          exact Prod.ext
            (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.fst h0)))
            (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd h0)))
        | succ m =>
          induction y using Quot.ind with | _ w =>
          have h0 : (πc (m + 2)).toFun ((jRaw (m + 1)).toFun w.val) =
              (prodMod (HHCochainMod A _ (m + 2)) (HHCochainMod B _ (m + 2))).zero := hπ_ι (m + 2) _
          exact Prod.ext
            (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.fst h0)))
            (congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd h0)))
      · intro z hπz
        induction z using Quot.ind with | _ c =>
        have hA : (Quot.mk (HomologyRel (dA n) (dA (n + 1)))
            ⟨((πc (n + 1)).toFun c.val).1, by
              have h1 := cochainPi_comm_d A B φ (n + 1) c.val
              rw [c.property, linMap_zero] at h1
              exact (congrArg Prod.fst h1).symm⟩) = (HHA (n + 1)).zero :=
          congrArg Prod.fst hπz
        have hB : (Quot.mk (HomologyRel (dB n) (dB (n + 1)))
            ⟨((πc (n + 1)).toFun c.val).2, by
              have h1 := cochainPi_comm_d A B φ (n + 1) c.val
              rw [c.property, linMap_zero] at h1
              exact (congrArg Prod.snd h1).symm⟩) = (HHB (n + 1)).zero :=
          congrArg Prod.snd hπz
        rcases (homology_eq_iff _ _ _).mp hA with ⟨uA, huA⟩
        rcases (homology_eq_iff _ _ _).mp hB with ⟨uB, huB⟩
        let c' := (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 1)).sub c.val ((dC n).toFun ((liftc n).toFun (uA, uB)))
        have hker : (πc (n + 1)).toFun c' = (prodMod (HHCochainMod A _ (n + 1)) (HHCochainMod B _ (n + 1))).zero := by
          dsimp only [c']
          erw [linMap_sub, cochainPi_comm_d, cochainPi_lift, huA, huB]
          exact Prod.ext (mod_sub_self (HHCochainMod A (diagBimodule A) (n + 1)) _) (mod_sub_self (HHCochainMod B (diagBimodule B) (n + 1)) _)
        have hιr := cochainIota_retr_of_ker A B φ (n + 1) c' hker
        let wval := (shiftIso n).toMap.toFun ((retrc (n + 1)).toFun c')
        have hw : (dBar n).toFun wval = (BarHomMod A B φ (n + 1)).zero := by
          dsimp only [wval]
          erw [← hshift_d n]
          have hd0 : (dP (n + 1)).toFun ((retrc (n + 1)).toFun c') = (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (n + 2)).zero := by
            apply hι_inj (n + 2)
            erw [← cochainIota_comm_d, hιr, linMap_zero]
            dsimp only [c']
            erw [linMap_sub, c.property, hdC n, mod_sub_self]
          rw [hd0, linMap_zero]
        have hjl : (jRaw n).toFun wval = c' := by
          dsimp only [jRaw, lesJRaw, wval]; rw [(shiftIso n).left_inv, hιr]
        cases n <;> (
          refine ⟨Quot.mk _ ⟨wval, hw⟩, ?_⟩;
          refine Quot.sound ⟨(HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) _).neg ((liftc _).toFun (uA, uB)), ?_⟩;
          change (dC _).toFun ((HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) _).neg ((liftc _).toFun (uA, uB))) =
            (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) _).sub ((jRaw _).toFun wval) c.val;
          rw [hjl, linMap_neg];
          dsimp only [c'];
          change (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) _).neg ((dC _).toFun ((liftc _).toFun (uA, uB))) =
            (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) _).add
              ((HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) _).add c.val ((HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) _).neg ((dC _).toFun ((liftc _).toFun (uA, uB)))))
              ((HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) _).neg c.val);
          rw [(HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) _).add_comm c.val,
              (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) _).add_assoc,
              (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) _).add_neg, mod_add_zero])
  · -- Explicit degree-0 formula for `δH 0 (zA, zB)`
    intro zA zB
    refine ⟨⟨(connRaw 0).toFun (zA.val, zB.val), hconn_cocycle 0 zA.val zB.val zA.property zB.property⟩, rfl, ?_⟩
    intro a b m
    -- Evaluate `toBarHom 0 (retrc 1 (dC 0 (liftc 0 (zA, zB))))` at `(p=0, q=0, a, b, m)`:
    dsimp only [connRaw, lesConnRaw, shiftIso, barShiftEquiv, toBarHom, retrc, cochainRetr, dC, hochschildCoboundary,
                cochainCoboundaryVal, liftc, ModData.finSum, ModData.signSmul]
    simp only [mod_add_zero]
    -- `splitObj 0 0 rfl (fun _ => a) (fun _ => b)` has `0 ↦ inl a` and `1 ↦ inr b`.
    have hexA : extractInl 1 (fun _ : Fin 1 => (Sum.inl a : Sum A.Obj B.Obj)) = some (fun _ => a) := by
      rcases extractInl_inl 1 (fun _ : Fin 1 => a) with ⟨a', ha', heq⟩; subst heq; exact ha'
    have hexB1 : extractInl 1 (fun _ : Fin 1 => (Sum.inr b : Sum A.Obj B.Obj)) = none := by
      cases h : extractInl 1 (fun _ : Fin 1 => (Sum.inr b : Sum A.Obj B.Obj)) with
      | none => rfl
      | some a' => have := extractInl_spec 1 _ a' h 0; cases this
    have hexB2 : extractInr 1 (fun _ : Fin 1 => (Sum.inr b : Sum A.Obj B.Obj)) = some (fun _ => b) := by
      rcases extractInr_inr 1 (fun _ : Fin 1 => b) with ⟨b', hb', heq⟩; subst heq; exact hb'
    have h0' : (fun i : Fin 1 => splitObj 0 0 rfl (fun _ => a) (fun _ => b) i.castSucc) = fun _ => Sum.inl a := by
      funext i; have : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst this; simp [splitObj]
    have h1' : (fun i : Fin 1 => splitObj 0 0 rfl (fun _ => a) (fun _ => b) i.succ) = fun _ => Sum.inr b := by
      funext i; have : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst this; simp [splitObj]
    change (φ.hom a b).add
      (φ.actR m ((cochainLift A B φ 0).toFun (zA.val, zB.val) |>.val (fun i => splitObj 0 0 rfl (fun _ => a) (fun _ => b) i.succ) (fun i => splitMorphs 0 0 rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) i.succ)))
      ((φ.hom a b).neg (φ.actL ((cochainLift A B φ 0).toFun (zA.val, zB.val) |>.val (fun i => splitObj 0 0 rfl (fun _ => a) (fun _ => b) i.castSucc) (fun i => splitMorphs 0 0 rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) i.castSucc)) m)) = _
    have hvalB : ((cochainLift A B φ 0).toFun (zA.val, zB.val)).val (fun i => splitObj 0 0 rfl (fun _ => a) (fun _ => b) i.succ) (fun i => splitMorphs 0 0 rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) i.succ) =
        zB.val.val (fun _ => b) (fun i => Fin.elim0 i) := by
      have hsub := cochain_val_congr ((cochainLift A B φ 0).toFun (zA.val, zB.val)) h1' (fx := fun i => splitMorphs 0 0 rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) i.succ) (fy := fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      refine hsub.trans ?_
      dsimp only [cochainLift]
      split
      · rename_i a' ha'; rw [hexB1] at ha'; cases ha'
      · split
        · rename_i _ b' hb'
          rw [hexB2] at hb'; injection hb' with hb'; subst hb'
          rfl
        · rename_i _ hb'; rw [hexB2] at hb'; cases hb'
    have hvalA : ((cochainLift A B φ 0).toFun (zA.val, zB.val)).val (fun i => splitObj 0 0 rfl (fun _ => a) (fun _ => b) i.castSucc) (fun i => splitMorphs 0 0 rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) i.castSucc) =
        zA.val.val (fun _ => a) (fun i => Fin.elim0 i) := by
      have hsub := cochain_val_congr ((cochainLift A B φ 0).toFun (zA.val, zB.val)) h0' (fx := fun i => splitMorphs 0 0 rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) i.castSucc) (fy := fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      refine hsub.trans ?_
      dsimp only [cochainLift]
      split
      · rename_i a' ha'
        rw [hexA] at ha'; injection ha' with ha'; subst ha'
        rfl
      · rename_i ha'; rw [hexA] at ha'; cases ha'
    rw [hvalB, hvalA]
    rfl
  · exact part5a_ortho_split A B φ

private theorem part3_and_4_and_5a {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    ∃ (dC : ∀ n, LinMap (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 1)))
      (dP : ∀ n, LinMap (HHCochainMod (gluedCat A B φ) (extPhi A B φ) n) (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (n + 1)))
      (dA : ∀ n, LinMap (HHCochainMod A (diagBimodule A) n) (HHCochainMod A (diagBimodule A) (n + 1)))
      (dB : ∀ n, LinMap (HHCochainMod B (diagBimodule B) n) (HHCochainMod B (diagBimodule B) (n + 1)))
      (dBar : ∀ n, LinMap (BarHomMod A B φ n) (BarHomMod A B φ (n + 1)))
      (ιc : ∀ n, LinMap (HHCochainMod (gluedCat A B φ) (extPhi A B φ) n) (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n))
      (πc : ∀ n, LinMap (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
        (prodMod (HHCochainMod A (diagBimodule A) n) (HHCochainMod B (diagBimodule B) n)))
      (shiftIso : ∀ n, LinEquiv (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (n + 1)) (BarHomMod A B φ n)),
      (∀ n, IsHochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n (dC n) ∧
            IsHochschildCoboundary (gluedCat A B φ) (extPhi A B φ) n (dP n) ∧
            IsHochschildCoboundary A (diagBimodule A) n (dA n) ∧
            IsHochschildCoboundary B (diagBimodule B) n (dB n)) ∧
      (∀ n x, (dC (n + 1)).toFun ((dC n).toFun x) = (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 2)).zero) ∧
      (∀ n x, (dA (n + 1)).toFun ((dA n).toFun x) = (HHCochainMod A (diagBimodule A) (n + 2)).zero) ∧
      (∀ n x, (dB (n + 1)).toFun ((dB n).toFun x) = (HHCochainMod B (diagBimodule B) (n + 2)).zero) ∧
      (∀ n x, (dBar (n + 1)).toFun ((dBar n).toFun x) = (BarHomMod A B φ (n + 2)).zero) ∧
      (∀ (α : (HHCochainMod (gluedCat A B φ) (extPhi A B φ) 0).Carrier), α = (HHCochainMod (gluedCat A B φ) (extPhi A B φ) 0).zero) ∧
      (∀ n,
        (∀ u₁ u₂, (ιc n).toFun u₁ = (ιc n).toFun u₂ → u₁ = u₂) ∧
        (∀ w, ∃ v, (πc n).toFun v = w) ∧
        IsExactAt (ιc n) (πc n) ∧
        (∀ u, (dC n).toFun ((ιc n).toFun u) = (ιc (n + 1)).toFun ((dP n).toFun u)) ∧
        (∀ v, (πc (n + 1)).toFun ((dC n).toFun v) =
          ((dA n).toFun ((πc n).toFun v).1, (dB n).toFun ((πc n).toFun v).2)) ∧
        (∀ u, (shiftIso (n + 1)).toMap.toFun ((dP (n + 1)).toFun u) =
          (dBar n).toFun ((shiftIso n).toMap.toFun u))) ∧
      (let HHC := fun n => match n with
         | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dC 0)
         | m + 1 => HomologyMod (dC m) (dC (m + 1))
       let HHA := fun n => match n with
         | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dA 0)
         | m + 1 => HomologyMod (dA m) (dA (m + 1))
       let HHB := fun n => match n with
         | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dB 0)
         | m + 1 => HomologyMod (dB m) (dB (m + 1))
       let ExtPhi := fun n => match n with
         | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dBar 0)
         | m + 1 => HomologyMod (dBar m) (dBar (m + 1))
       ∃ (πH : ∀ n, LinMap (HHC n) (prodMod (HHA n) (HHB n)))
         (δH : ∀ n, LinMap (prodMod (HHA n) (HHB n)) (ExtPhi n))
         (jH : ∀ n, LinMap (ExtPhi n) (HHC (n + 1))),
         (∀ x₁ x₂, (πH 0).toFun x₁ = (πH 0).toFun x₂ → x₁ = x₂) ∧
         (∀ n, IsExactAt (πH n) (δH n) ∧
               IsExactAt (δH n) (jH n) ∧
               IsExactAt (jH n) (πH (n + 1))) ∧
         (∀ (zA : { α : HHCochain A (diagBimodule A) 0 // (dA 0).toFun α = (HHCochainMod A (diagBimodule A) 1).zero })
            (zB : { β : HHCochain B (diagBimodule B) 0 // (dB 0).toFun β = (HHCochainMod B (diagBimodule B) 1).zero }),
            ∃ (w : { γ : BarHom A B φ 0 // (dBar 0).toFun γ = (BarHomMod A B φ 1).zero }),
              (δH 0).toFun (Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dA 0)) zA,
                            Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dB 0)) zB) =
                Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dBar 0)) w ∧
              ∀ (a : A.Obj) (b : B.Obj) (m : (φ.hom a b).Carrier),
                w.val.val 0 0 rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) =
                  (φ.hom a b).sub
                    (φ.actR m (zB.val.val (fun _ => b) (fun i => Fin.elim0 i)))
                    (φ.actL (zA.val.val (fun _ => a) (fun i => Fin.elim0 i)) m)) ∧
         ((∀ a b (m : (φ.hom a b).Carrier), m = (φ.hom a b).zero) →
           ∀ n, Nonempty (LinEquiv (HHC n) (prodMod (HHA n) (HHB n))))) := by
  let dC := fun n => hochschildCoboundary (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
  let dP := fun n => hochschildCoboundary (gluedCat A B φ) (extPhi A B φ) n
  let dA := fun n => hochschildCoboundary A (diagBimodule A) n
  let dB := fun n => hochschildCoboundary B (diagBimodule B) n
  let dBar := fun n => barHomCoboundary A B φ n
  let ιc := fun n => cochainIota A B φ n
  let πc := fun n => cochainPi A B φ n
  let liftc := fun n => cochainLift A B φ n
  let retrc := fun n => cochainRetr A B φ n
  let shiftIso := fun n => barShiftEquiv A B φ n
  have hdC : ∀ n x, (dC (n + 1)).toFun ((dC n).toFun x) = (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 2)).zero :=
    fun n x => hochschildCoboundary_comp_self (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n x
  have hdP : ∀ n x, (dP (n + 1)).toFun ((dP n).toFun x) = (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (n + 2)).zero :=
    fun n x => hochschildCoboundary_comp_self (gluedCat A B φ) (extPhi A B φ) n x
  have hdA : ∀ n x, (dA (n + 1)).toFun ((dA n).toFun x) = (HHCochainMod A (diagBimodule A) (n + 2)).zero :=
    fun n x => hochschildCoboundary_comp_self A (diagBimodule A) n x
  have hdB : ∀ n x, (dB (n + 1)).toFun ((dB n).toFun x) = (HHCochainMod B (diagBimodule B) (n + 2)).zero :=
    fun n x => hochschildCoboundary_comp_self B (diagBimodule B) n x
  have hdBar : ∀ n x, (dBar (n + 1)).toFun ((dBar n).toFun x) = (BarHomMod A B φ (n + 2)).zero := by
    intro n x
    dsimp only [dBar, barHomCoboundary]
    rw [(shiftIso (n + 1)).left_inv, hdP (n + 1), linMap_zero]
  have hP0 : ∀ (α : (HHCochainMod (gluedCat A B φ) (extPhi A B φ) 0).Carrier), α = (HHCochainMod (gluedCat A B φ) (extPhi A B φ) 0).zero := by
    intro α; apply cochain_ext; intro x f
    have hdiag : ∀ (p : (gluedCat A B φ).Obj) (v : ((extPhi A B φ).hom p p).Carrier), v = ((extPhi A B φ).hom p p).zero := by
      intro p v; cases p <;> rfl
    exact hdiag (x 0) (α.val x f)
  have hι_inj : ∀ n u₁ u₂, (ιc n).toFun u₁ = (ιc n).toFun u₂ → u₁ = u₂ := by
    intro n u₁ u₂ h
    have h1 := congrArg (retrc n).toFun h
    exact (cochainRetr_iota A B φ n u₁).symm.trans (h1.trans (cochainRetr_iota A B φ n u₂))
  have hπ_ι : ∀ n u, (πc n).toFun ((ιc n).toFun u) =
      (prodMod (HHCochainMod A (diagBimodule A) n) (HHCochainMod B (diagBimodule B) n)).zero := by
    intro n u
    exact Prod.ext (cochain_ext (fun _ _ => rfl)) (cochain_ext (fun _ _ => rfl))
  have hshift_d : ∀ n u, (shiftIso (n + 1)).toMap.toFun ((dP (n + 1)).toFun u) =
      (dBar n).toFun ((shiftIso n).toMap.toFun u) := by
    intro n u
    dsimp only [dBar, barHomCoboundary]
    rw [(shiftIso n).left_inv]
  refine ⟨dC, dP, dA, dB, dBar, ιc, πc, shiftIso,
          fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
          hdC, hdA, hdB, hdBar, hP0,
          fun n => ⟨hι_inj n, fun w => ⟨(liftc n).toFun w, cochainPi_lift A B φ n w⟩,
                    ⟨hπ_ι n, fun v hv => ⟨(retrc n).toFun v, cochainIota_retr_of_ker A B φ n v hv⟩⟩,
                    cochainIota_comm_d A B φ n, cochainPi_comm_d A B φ n, hshift_d n⟩, ?_⟩
  exact part4_and_5a_les A B φ

/-! ## Section 6: Part 5b — Concrete Non-Additivity Witness `T_2(ℤ) = ⟨ℤ, ℤ⟩_ℤ` -/

private def hh0IntEquiv :
    let Z := ringCat intRing
    LinEquiv
      (HomologyMod (hochschildBoundary Z (diagBimodule Z) 0) (zeroLinMap _ (zeroMod intRing)))
      (selfMod intRing) :=
  let Z := ringCat intRing
  let C0 := HHChain Z (diagBimodule Z) 0
  let ev0 : LinMap C0 (selfMod intRing) :=
    liftHHChain Z (diagBimodule Z) 0 (selfMod intRing)
      (fun _ m _ => m)
      (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl)
      (fun _ _ _ j _ _ => Fin.elim0 j)
      (fun _ _ _ j _ _ => Fin.elim0 j)
  let mk0 : LinMap (selfMod intRing) C0 :=
    { toFun := fun m => hhMk Z (diagBimodule Z) 0 (ChainExpr.gen (fun _ => ()) m (fun i => Fin.elim0 i))
      map_add := fun m₁ m₂ => Quot.sound (@ChainRel.gen_add_m intRing Z (diagBimodule Z) 0 (fun _ => ()) m₁ m₂ (fun i => Fin.elim0 i))
      map_smul := fun r m => Quot.sound (@ChainRel.gen_smul_m intRing Z (diagBimodule Z) 0 (fun _ => ()) r m (fun i => Fin.elim0 i)) }
  have hleft : ∀ c : C0.Carrier, mk0.toFun (ev0.toFun c) = c := by
    intro c
    refine hhChain_ind (P := fun c => mk0.toFun (ev0.toFun c) = c) ?_ ?_ ?_ ?_ ?_ c
    · rw [linMap_zero, linMap_zero]
    · intro x m f
      exact chain_gen_eq Z (diagBimodule Z) 0 (funext (fun _ => rfl)) rfl (fun i => Fin.elim0 i)
    · intro a b iha ihb
      rw [ev0.map_add, mk0.map_add, iha, ihb]
    · intro a iha
      rw [linMap_neg, linMap_neg, iha]
    · intro r a iha
      rw [ev0.map_smul, mk0.map_smul, iha]
  have hb0_zero : ∀ d : (HHChain Z (diagBimodule Z) 1).Carrier,
      ev0.toFun ((hochschildBoundary Z (diagBimodule Z) 0).toFun d) = (0 : Int) := by
    intro d
    refine hhChain_ind (P := fun d => ev0.toFun ((hochschildBoundary Z (diagBimodule Z) 0).toFun d) = (0 : Int)) ?_ ?_ ?_ ?_ ?_ d
    · rw [linMap_zero, linMap_zero]; rfl
    · intro x m f
      change ev0.toFun (C0.add (C0.add (chainFace0 Z (diagBimodule Z) 0 x m f) C0.zero)
        (C0.neg (chainFaceLast Z (diagBimodule Z) 0 x m f))) = (0 : Int)
      rw [mod_add_zero, ev0.map_add, linMap_neg]
      change Int.add (Int.mul m (f 0)) (Int.neg (Int.mul (f 0) m)) = 0
      rw [show Int.mul (f 0) m = Int.mul m (f 0) from intRing.mul_comm (f 0) m]
      exact intRing.add_neg _
    · intro a b iha ihb
      rw [(hochschildBoundary Z _ 0).map_add, ev0.map_add, iha, ihb]; rfl
    · intro a iha
      rw [linMap_neg, linMap_neg, iha]; rfl
    · intro r a iha
      rw [(hochschildBoundary Z _ 0).map_smul, ev0.map_smul, iha]; exact Int.mul_zero r
  { toMap :=
      { toFun := Quot.lift (fun c => ev0.toFun c.val)
          (fun c₁ c₂ ⟨d, hd⟩ => by
            have h1 := hb0_zero d
            rw [hd, linMap_sub] at h1
            exact mod_eq_of_sub_eq_zero (selfMod intRing) _ _ h1)
        map_add := fun x y => by
          induction x using Quot.ind with | _ x =>
          induction y using Quot.ind with | _ y => exact ev0.map_add x.val y.val
        map_smul := fun r x => by
          induction x using Quot.ind with | _ x => exact ev0.map_smul r x.val }
    invMap :=
      { toFun := fun m => Quot.mk _ ⟨mk0.toFun m, rfl⟩
        map_add := fun a b => congrArg (Quot.mk _) (Subtype.ext (mk0.map_add a b))
        map_smul := fun r a => congrArg (Quot.mk _) (Subtype.ext (mk0.map_smul r a)) }
    left_inv := fun x => by
      induction x using Quot.ind with | _ c =>
      exact congrArg (Quot.mk _) (Subtype.ext (hleft c.val))
    right_inv := fun _ => rfl }

private def linEquivTrans {k : CommRingData} {M N P : ModData k}
    (e1 : LinEquiv M N) (e2 : LinEquiv N P) : LinEquiv M P where
  toMap :=
    { toFun := fun x => e2.toMap.toFun (e1.toMap.toFun x)
      map_add := fun a b => by rw [e1.toMap.map_add, e2.toMap.map_add]
      map_smul := fun r a => by rw [e1.toMap.map_smul, e2.toMap.map_smul] }
  invMap :=
    { toFun := fun z => e1.invMap.toFun (e2.invMap.toFun z)
      map_add := fun a b => by rw [e2.invMap.map_add, e1.invMap.map_add]
      map_smul := fun r a => by rw [e2.invMap.map_smul, e1.invMap.map_smul] }
  left_inv x := by dsimp only; rw [e2.left_inv, e1.left_inv]
  right_inv z := by dsimp only; rw [e1.right_inv, e2.right_inv]

private def linEquivProd {k : CommRingData} {M₁ M₂ N₁ N₂ : ModData k}
    (e1 : LinEquiv M₁ N₁) (e2 : LinEquiv M₂ N₂) : LinEquiv (prodMod M₁ M₂) (prodMod N₁ N₂) where
  toMap :=
    { toFun := fun p => (e1.toMap.toFun p.1, e2.toMap.toFun p.2)
      map_add := fun _ _ => Prod.ext (e1.toMap.map_add _ _) (e2.toMap.map_add _ _)
      map_smul := fun _ _ => Prod.ext (e1.toMap.map_smul _ _) (e2.toMap.map_smul _ _) }
  invMap :=
    { toFun := fun p => (e1.invMap.toFun p.1, e2.invMap.toFun p.2)
      map_add := fun _ _ => Prod.ext (e1.invMap.map_add _ _) (e2.invMap.map_add _ _)
      map_smul := fun _ _ => Prod.ext (e1.invMap.map_smul _ _) (e2.invMap.map_smul _ _) }
  left_inv p := Prod.ext (e1.left_inv p.1) (e2.left_inv p.2)
  right_inv p := Prod.ext (e1.right_inv p.1) (e2.right_inv p.2)

private theorem part5b_t2_witness :
    let Z := ringCat intRing
    let T2 := gluedCat Z Z (diagBimodule Z)
    (∃ (bT : ∀ n, LinMap (HHChain T2 (diagBimodule T2) (n + 1)) (HHChain T2 (diagBimodule T2) n)),
       IsHochschildBoundary T2 (diagBimodule T2) 0 (bT 0) ∧
       Nonempty (LinEquiv
         (HomologyMod (bT 0) (zeroLinMap _ (zeroMod intRing)))
         (prodMod (selfMod intRing) (selfMod intRing)))) ∧
    (∃ (dT : LinMap (HHCochainMod T2 (diagBimodule T2) 0) (HHCochainMod T2 (diagBimodule T2) 1)),
       IsHochschildCoboundary T2 (diagBimodule T2) 0 dT ∧
       Nonempty (LinEquiv
         (HomologyMod (zeroLinMap (zeroMod intRing) _) dT)
         (selfMod intRing))) := by
  let Z := ringCat intRing
  let T2 := gluedCat Z Z (diagBimodule Z)
  constructor
  · refine ⟨fun n => hochschildBoundary T2 (diagBimodule T2) n, fun _ _ _ => rfl, ?_⟩
    let eSplit := homologyProdEquiv
      (hochschildBoundary T2 (diagBimodule T2) 0) (zeroLinMap _ (zeroMod intRing))
      (hochschildBoundary Z (diagBimodule Z) 0) (zeroLinMap _ (zeroMod intRing))
      (hochschildBoundary Z (diagBimodule Z) 0) (zeroLinMap _ (zeroMod intRing))
      (chainSplitEquiv Z Z (diagBimodule Z) 1) (chainSplitEquiv Z Z (diagBimodule Z) 0) (zeroModProdEquiv intRing)
      (chainToProd_comm_boundary Z Z (diagBimodule Z) 0) (fun _ => rfl)
    exact ⟨linEquivTrans eSplit (linEquivProd hh0IntEquiv hh0IntEquiv)⟩
  · let dT := hochschildCoboundary T2 (diagBimodule T2) 0
    refine ⟨dT, fun _ _ _ => rfl, ?_⟩
    let mkCocVal : Int → (u : T2.Obj) → (T2.hom u u).Carrier := fun c u =>
      match u with
      | Sum.inl () => c
      | Sum.inr () => c
    have hmk_d : ∀ (c : Int) (u v : T2.Obj) (w : (T2.hom u v).Carrier),
        (T2.hom u v).add (T2.seq w (mkCocVal c v)) ((T2.hom u v).neg (T2.seq (mkCocVal c u) w)) = (T2.hom u v).zero := by
      intro c u v w
      cases u with
      | inl a => cases a; cases v with
        | inl b => cases b; change Int.add (Int.mul w c) (Int.neg (Int.mul c w)) = 0; rw [show Int.mul c w = Int.mul w c from intRing.mul_comm c w]; exact intRing.add_neg _
        | inr b => cases b; change Int.add (Int.mul w c) (Int.neg (Int.mul c w)) = 0; rw [show Int.mul c w = Int.mul w c from intRing.mul_comm c w]; exact intRing.add_neg _
      | inr a => cases a; cases v with
        | inl b => cases b; rfl
        | inr b => cases b; change Int.add (Int.mul w c) (Int.neg (Int.mul c w)) = 0; rw [show Int.mul c w = Int.mul w c from intRing.mul_comm c w]; exact intRing.add_neg _
    let mkCoc : Int → { α : HHCochain T2 (diagBimodule T2) 0 // dT.toFun α = (HHCochainMod T2 (diagBimodule T2) 1).zero } :=
      fun c =>
        ⟨{ val := fun x _ => mkCocVal c (x 0)
           map_add := fun _ _ j => Fin.elim0 j
           map_smul := fun _ _ j => Fin.elim0 j },
         by
           apply cochain_ext; intro x f
           dsimp only [dT, hochschildCoboundary, cochainCoboundaryVal, ModData.finSum, ModData.signSmul, HHCochainMod]
           simp only [mod_add_zero]
           exact hmk_d c (x 0) (x 1) (f 0)⟩
    have hcoc_eq : ∀ (α : HHCochain T2 (diagBimodule T2) 0),
        dT.toFun α = (HHCochainMod T2 (diagBimodule T2) 1).zero →
        α.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i) =
          α.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i) := by
      intro α hα
      let x01 : Fin 2 → Sum Unit Unit := Fin.cases (Sum.inl ()) (fun _ => Sum.inr ())
      let f01 : (i : Fin 1) → (T2.hom (x01 i.castSucc) (x01 i.succ)).Carrier := fun i =>
        match i with
        | ⟨0, _⟩ => (1 : Int)
      have hval := congrArg (fun γ => γ.val x01 f01) hα
      dsimp only [dT, hochschildCoboundary, cochainCoboundaryVal, ModData.finSum, ModData.signSmul, HHCochainMod] at hval
      have h1mod : (0 + 1) % 2 ≠ 0 := by decide
      rw [if_neg h1mod, mod_add_zero] at hval
      have hx0 : (fun i : Fin 1 => x01 i.castSucc) = fun _ => Sum.inl () := by funext i; have : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst this; rfl
      have hx1 : (fun i : Fin 1 => x01 i.succ) = fun _ => Sum.inr () := by funext i; have : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst this; rfl
      have hB : α.val (fun i => x01 i.succ) (fun i => f01 i.succ) = α.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i) :=
        cochain_val_congr α hx1 (fun i => Fin.elim0 i)
      have hA : α.val (fun i => x01 i.castSucc) (fun i => f01 i.castSucc) = α.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i) :=
        cochain_val_congr α hx0 (fun i => Fin.elim0 i)
      rw [hB, hA] at hval
      change Int.add (Int.mul (1 : Int) (α.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i)))
        (Int.neg (Int.mul (α.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i)) (1 : Int))) = (0 : Int) at hval
      rw [show Int.mul (1 : Int) (α.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i)) = α.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i) from
            intRing.one_mul (α.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i)),
          show Int.mul (α.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i)) (1 : Int) = α.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i) from
            (intRing.mul_comm (α.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i)) (1 : Int)).trans
              (intRing.one_mul (α.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i)))] at hval
      exact mod_eq_of_sub_eq_zero (selfMod intRing) _ _ hval
    have hmk_add : ∀ (a b : Int) (u : T2.Obj), mkCocVal (Int.add a b) u = (T2.hom u u).add (mkCocVal a u) (mkCocVal b u) := by
      intro a b u; cases u with | inl p => cases p; rfl | inr p => cases p; rfl
    have hmk_smul : ∀ (r a : Int) (u : T2.Obj), mkCocVal (Int.mul r a) u = (T2.hom u u).smul r (mkCocVal a u) := by
      intro r a u; cases u with | inl p => cases p; rfl | inr p => cases p; rfl
    exact ⟨{
      toMap :=
        { toFun := Quot.lift (fun c => c.val.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i))
            (fun c₁ c₂ h => by
              rcases h with ⟨_, hd⟩
              have h1 : c₁.val = c₂.val := mod_eq_of_sub_eq_zero (HHCochainMod T2 (diagBimodule T2) 0) _ _ hd.symm
              rw [h1])
          map_add := fun x y => by
            induction x using Quot.ind with | _ x =>
            induction y using Quot.ind with | _ y => rfl
          map_smul := fun r x => by
            induction x using Quot.ind with | _ x => rfl }
      invMap :=
        { toFun := fun c => Quot.mk _ (mkCoc c)
          map_add := fun a b => by
            apply congrArg (Quot.mk _); apply Subtype.ext; apply cochain_ext; intro x f
            exact hmk_add a b (x 0)
          map_smul := fun r a => by
            apply congrArg (Quot.mk _); apply Subtype.ext; apply cochain_ext; intro x f
            exact hmk_smul r a (x 0) }
      left_inv := fun x => by
        induction x using Quot.ind with | _ c =>
        apply congrArg (Quot.mk _); apply Subtype.ext; apply cochain_ext; intro x0 f0
        have heq := hcoc_eq c.val c.property
        have hfx : f0 = fun i => Fin.elim0 i := funext (fun i => Fin.elim0 i)
        subst hfx
        have hx0_cases : (x0 = fun _ => Sum.inl ()) ∨ (x0 = fun _ => Sum.inr ()) := by
          cases hx : x0 0 with
          | inl u =>
            cases u
            exact Or.inl (funext (fun i => by have : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst this; exact hx))
          | inr u =>
            cases u
            exact Or.inr (funext (fun i => by have : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst this; exact hx))
        rcases hx0_cases with rfl | rfl
        · rfl
        · exact heq.symm
      right_inv := fun _ => rfl }⟩

end OMA.S_mo_503848

/-- Top-level solution proving `OMA.S_mo_503848.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_503848.main :=
  ⟨fun _ A B φ =>
    ⟨OMA.S_mo_503848.part1_bimodule_ses A B φ,
     OMA.S_mo_503848.part2_homology_additivity A B φ,
     OMA.S_mo_503848.part3_and_4_and_5a A B φ⟩,
   OMA.S_mo_503848.part5b_t2_witness⟩
